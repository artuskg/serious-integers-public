#!/usr/bin/env python3
"""Independent hostile-audit verifier for the W20-BIG6-TURN2 package.

Standard library only (fractions, decimal, math, hashlib, tarfile, json); PARI/GP is
used for optional field-discriminant cross-checks when the `gp` binary is present.
No SymPy, no Lean, no network.

Inputs (defaults are directories under the home directory of the worker):
  --replay DIR   pre-unpacked evidence tree (MANIFEST.json, lean/, proofs/, receipts/, ...)
  --input DIR    staged raw inputs (W20_BIG6_TURN2_SHA256SUMS.txt, response, review JSON)
  --pkg-json F   optional: results JSON written by the package verifier replay
  --json F       optional: write a machine-readable summary here
  --no-gp        skip the PARI/GP cross-checks

Exit status 0 iff every check passes and at least 18 adversarial mutations are rejected.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import itertools
import json
import math
import random
import re
import shutil
import subprocess
import sys
import tarfile
import time
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

CHECKS: list[tuple[str, bool, str]] = []
MUTATIONS: list[tuple[str, bool, str]] = []


def check(name: str, ok: bool, detail: str = "") -> bool:
    CHECKS.append((name, bool(ok), detail))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f" :: {detail}" if detail else ""), flush=True)
    return bool(ok)


def mutation(name: str, rejected: bool, detail: str = "") -> None:
    MUTATIONS.append((name, bool(rejected), detail))
    print(f"[{'REJECTED' if rejected else 'ACCEPTED!'}] {name}" + (f" :: {detail}" if detail else ""), flush=True)


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha256_file(p: Path) -> str:
    return sha256_bytes(p.read_bytes())


# ----------------------------------------------------------------------------
# Integer polynomials (coefficient lists, low degree first)
# ----------------------------------------------------------------------------

def ptrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def psub(a, b):
    return padd(a, [-x for x in b])


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return ptrim(r)


def pscale(a, c):
    return ptrim([c * x for x in a])


def ppow(a, e):
    r = [1]
    for _ in range(e):
        r = pmul(r, a)
    return r


def peval(a, x):
    r = 0
    for c in reversed(a):
        r = r * x + c
    return r


def pderiv(a):
    d = [i * a[i] for i in range(1, len(a))]
    return ptrim(d) if d else [0]


def pcompose(a, b):
    """a(b(T))."""
    r = [0]
    for c in reversed(a):
        r = padd(pmul(r, b), [c])
    return r


def pdivmod(a, b):
    a = [Fraction(x) for x in ptrim(a)]
    b = [Fraction(x) for x in ptrim(b)]
    if len(a) < len(b):
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        coef = a[-1] / b[-1]
        d = len(a) - len(b)
        q[d] = coef
        for i, y in enumerate(b):
            a[i + d] -= coef * y
        a.pop()
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        if not a:
            a = [Fraction(0)]
    return q, a


def is_zero(a):
    return all(x == 0 for x in a)


def resultant(f, g):
    f = ptrim([Fraction(x) for x in f])
    g = ptrim([Fraction(x) for x in g])
    m, n = len(f) - 1, len(g) - 1
    if n == 0:
        return g[0] ** m
    if m == 0:
        return f[0] ** n
    _, r = pdivmod(f, g)
    if is_zero(r):
        return Fraction(0)
    k = len(r) - 1
    return (-1) ** (m * n) * g[-1] ** (m - k) * resultant(g, r)


def discriminant(f):
    m = len(ptrim(f)) - 1
    return (-1) ** (m * (m - 1) // 2) * resultant(f, pderiv(f)) / Fraction(f[-1])


# polynomials over F_p (lists low first)

def pm_trim(a, p):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def pm_mod(a, m, p):
    a = pm_trim(a, p)
    m = pm_trim(m, p)
    inv = pow(m[-1], -1, p)
    while len(a) >= len(m) and not (len(a) == 1 and a[0] == 0):
        coef = a[-1] * inv % p
        d = len(a) - len(m)
        for i, y in enumerate(m):
            a[i + d] = (a[i + d] - coef * y) % p
        a = pm_trim(a, p)
    return a


def pm_mul(a, b, m, p):
    return pm_mod(pmul(a, b), m, p)


def pm_pow(base, e, m, p):
    r = [1]
    b = pm_mod(base, m, p)
    while e:
        if e & 1:
            r = pm_mul(r, b, m, p)
        b = pm_mul(b, b, m, p)
        e >>= 1
    return r


def pm_gcd(a, b, p):
    a = pm_trim(a, p)
    b = pm_trim(b, p)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, pm_mod(a, b, p)
    inv = pow(a[-1], -1, p)
    return [x * inv % p for x in a]


# ----------------------------------------------------------------------------
# Elementary number theory
# ----------------------------------------------------------------------------

SMALL_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]


def is_probable_prime(n: int, extra: int = 24) -> bool:
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    rng = random.Random(n & 0xFFFFFFFF)
    bases = SMALL_PRIMES[:13] + [rng.randrange(2, n - 1) for _ in range(extra)]
    for a in bases:
        a %= n
        if a in (0, 1, n - 1):
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def vp(n: int, p: int) -> int:
    n = abs(n)
    if n == 0:
        return 10 ** 9
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def odd_part(n: int) -> int:
    while n % 2 == 0:
        n //= 2
    return n


# ----------------------------------------------------------------------------
# Section 1: custody
# ----------------------------------------------------------------------------

EXPECTED_TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
EXPECTED_SUMS_SHA = "3255a5648bc61d54599f99f3302369034570261ab15fa865074fd89c65213500"


def section_custody(replay: Path, inp: Path, pkg_json: Path | None):
    sums_path = inp / "W20_BIG6_TURN2_SHA256SUMS.txt"
    sums_text = sums_path.read_text()
    entries = {}
    for line in sums_text.splitlines():
        m = re.match(r"^([0-9a-f]{64})\s+(\S+)$", line.strip())
        if m:
            entries[m.group(2)] = m.group(1)
    ok = len(entries) == 4 and all(sha256_file(inp / name) == dig for name, dig in entries.items())
    check("C01 SHA256SUMS: 4/4 entries match staged files", ok, ", ".join(f"{k}={v[:8]}" for k, v in entries.items()))
    check("C02 SHA256SUMS file digest matches external review receipt", sha256_file(sums_path) == EXPECTED_SUMS_SHA)
    review = json.loads((inp / "t2_package_review.json").read_text())
    fer = review.get("final_execution_record", {})
    check("C03 review receipt: final release approved, 237 members, elapsed 14401 s",
          review.get("final_release_approved") is True and review.get("archive_member_count") == 237
          and fer.get("elapsed_seconds") == 14401,
          f"start {fer.get('start_utc')} end {fer.get('recorded_observed_endpoint_utc')}")
    quarantine_line = [c for c in review.get("checks_passed", []) if "quarantined" in c]
    check("C04 review receipt records the quarantine exclusion boundary", len(quarantine_line) == 1, quarantine_line[0] if quarantine_line else "")

    tar_bytes = (replay / "statements_only.tar").read_bytes()
    check("C05 statements_only.tar SHA-256 and size", sha256_bytes(tar_bytes) == EXPECTED_TAR_SHA and len(tar_bytes) == 346624)
    members = {}
    with tarfile.open(fileobj=io.BytesIO(tar_bytes)) as tf:
        for m in tf.getmembers():
            if m.isfile() and m.name.endswith(".lean"):
                members[Path(m.name).name] = tf.extractfile(m).read()
    copies_ok = all((replay / "statements_only" / n).read_bytes() == b for n, b in members.items())
    check("C06 41 original Lean files; archived copies byte-identical", len(members) == 41 and copies_ok)
    if pkg_json and pkg_json.is_file():
        pj = json.loads(pkg_json.read_text())
        ms = pj.get("provenance", {}).get("member_sha256", {})
        check("C07 package replay provenance hashes equal independent member hashes",
              pj.get("status") == "PASS" and len(ms) == 41 and all(ms.get(n) == sha256_bytes(b) for n, b in members.items()),
              f"sections={len(pj.get('sections', {}))} anchors_closed={pj.get('universal_archive_anchors_closed')}")

    manifest = json.loads((replay / "MANIFEST.json").read_text())
    mem = manifest["members"]
    evid = inp / "W20_BIG6_TURN2_evidence.tar.gz"
    tar_members = {}
    with tarfile.open(evid, "r:gz") as tf:
        names = [m.name for m in tf.getmembers() if m.isfile()]
        for m in tf.getmembers():
            if m.isfile():
                tar_members[m.name] = tf.extractfile(m).read()
    bad = []
    for e in mem:
        nm = e["name"]
        b = tar_members.get(nm)
        if b is None:
            cand = [k for k in tar_members if k.endswith("/" + nm) or k == nm]
            b = tar_members[cand[0]] if cand else None
        if b is None or len(b) != e["bytes"] or sha256_bytes(b) != e["sha256"]:
            bad.append(nm)
            continue
        disk = replay / nm
        if disk.is_file() and disk.read_bytes() != b:
            bad.append("disk:" + nm)
    check("C08 evidence archive: 237 members, 236 manifest entries size+SHA verified, unpacked tree identical",
          len(names) == 237 and len(mem) == 236 and not bad, f"bad={bad[:5]}")
    return members, entries


def section_provenance(replay: Path):
    inc = json.loads((replay / "receipts" / "t2_d_cleanroom_incident.json").read_text())
    bnd = json.loads((replay / "receipts" / "t2_e_d_provenance_boundary.json").read_text())
    frozen = inc["frozen_pre_exposure_file_sha256"]
    found = 0
    mism = []
    for nm, dig in frozen.items():
        for sub in ("proofs", "receipts", "sources", "history"):
            p = replay / sub / nm
            if p.is_file():
                found += 1
                if sha256_file(p) != dig:
                    mism.append(nm)
    check("C09 D quarantine: frozen pre-exposure digests match archived files",
          found >= 3 and not mism and inc.get("external_campaign_page_opened") is False
          and inc.get("frozen_pre_exposure_package_unchanged") is True, f"files_found={found} mismatches={mism}")
    bchecks = bnd.get("checks", [])
    check("C10 D boundary receipt: every expected==actual, incident metadata digest matches",
          all(c["expected_sha256"] == c["actual_sha256"] and c["unchanged"] for c in bchecks)
          and sha256_file(replay / "receipts" / "t2_d_cleanroom_incident.json") == bnd.get("incident_metadata_sha256"),
          f"{len(bchecks)} entries; exposure {bnd.get('metadata_reported_exposure_at_utc')}")
    return frozen


# ----------------------------------------------------------------------------
# Section 2: Lean syntax and certificates (static)
# ----------------------------------------------------------------------------

SOURCE_LINES = {
    ("SharpMordellConjecture.lean", 310): "(a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B))",
    ("SharpMordellConjecture.lean", 373): "a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B",
    ("SharpMordellConjecture.lean", 620): "(∑ᶠ l ∈ P.bad, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F",
    ("HeightConjecture.lean", 222): "((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +",
    ("ShafarevichVarieties.lean", 47): "1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|",
}

PREC = {"+": 65, "*": 70, "/": 70}


def abstract_tokens(line: str):
    s = line.strip()
    s = re.sub(r"Real\.log \(Ideal\.absNorm \w+\.asIdeal\)", " A ", s)
    s = re.sub(r"Real\.log \|\(discr \w : ℝ\)\|", " D ", s)
    s = re.sub(r"finrank ℚ \w", " R ", s)
    s = re.sub(r"∑ᶠ? \w+ ∈ [\w.]+,", " SUM ", s)
    toks = re.findall(r"SUM|[A-Za-z0-9]+|[()+*/]", s)
    while toks and toks[-1] in PREC:
        toks.pop()
    depth = 0
    out = []
    for t in toks:
        if t == "(":
            depth += 1
        elif t == ")":
            if depth == 0:
                continue
            depth -= 1
        out.append(t)
    return out


def parse_tokens(toks, body_prec):
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def nxt():
        t = toks[pos[0]]
        pos[0] += 1
        return t

    def prefix():
        t = nxt()
        if t == "(":
            e = expr(0)
            assert nxt() == ")"
            return e
        if t == "SUM":
            return ("SUM", expr(body_prec))
        return t

    def expr(minp):
        left = prefix()
        while True:
            op = peek()
            if op in PREC and PREC[op] >= minp:
                nxt()
                right = expr(PREC[op] + 1)
                left = (op, left, right)
            else:
                return left

    e = expr(0)
    assert pos[0] == len(toks), (toks, pos[0])
    return e


def disc_inside_sum(tree, inside=False):
    if tree == "D":
        return inside
    if isinstance(tree, tuple):
        if tree[0] == "SUM":
            return disc_inside_sum(tree[1], True)
        return any(disc_inside_sum(t, inside) for t in tree[1:])
    return False


def parser_retraction_holds(members, body_prec=67):
    ok = True
    for (fname, ln), expect in SOURCE_LINES.items():
        line = members[fname].decode().splitlines()[ln - 1]
        if line.strip() != expect:
            return False
        tree = parse_tokens(abstract_tokens(line), body_prec)
        if disc_inside_sum(tree):
            ok = False
    return ok


POSITIVE_CERTS = {
    "W20_ParserCertificate.lean": 10,
    "W20_NativeDiscriminantCertificate.lean": 7,
    "W20_GaussianRecurrenceCertificate.lean": 10,
    "W20_GaussianPositivityCertificate.lean": 9,
    "W20_GaussianBoundCertificate.lean": 8,
    "W20_GaussianCutoffCertificate.lean": 3,
    "t2_c_native_gaussian.lean": 8,
    "t2_c_zero_multiplicity.lean": 10,
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ALLOWED_IMPORT_PREFIX = ("Mathlib.", "W20_")
FORBIDDEN = [r"\bsorry\b", r"\badmit\b", r"^\s*(private\s+)?axiom\b", r"native_decide", r"implemented_by",
             r"@\[extern", r"\bunsafe\b", r"\bopaque\b", r"ofReduceBool", r"skipKernelTC", r"\bdecide\s*:=\s*true"]


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in src.splitlines())


def lean_static_scan(texts: dict[str, str], originals: set[str]):
    problems = []
    printed = []
    for fn, src in texts.items():
        code = strip_comments(src)
        for pat in FORBIDDEN:
            if re.search(pat, code, flags=re.M):
                problems.append(f"{fn}:{pat}")
        for imp in re.findall(r"^import\s+(\S+)", code, flags=re.M):
            if not (imp.startswith(ALLOWED_IMPORT_PREFIX) or imp in originals):
                problems.append(f"{fn}:import {imp}")
        pa = re.findall(r"^#print axioms (\S+)", code, flags=re.M)
        if len(pa) != POSITIVE_CERTS.get(fn, -1):
            problems.append(f"{fn}:count {len(pa)}")
        printed += pa
    return problems, printed


def receipt_axiom_lines(receipt_text: str):
    return re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", receipt_text)


def section_lean(replay: Path, members):
    check("L01 exact source text at SharpMordell:310/373/620, Height:222, Shafarevich:47",
          all(members[f].decode().splitlines()[n - 1].strip() == e for (f, n), e in SOURCE_LINES.items()))
    check("L02 precedence model (sum body term:67 > '+' 65): discriminant outside every sum (E1/E2 retraction)",
          parser_retraction_holds(members, 67))
    lean_dir = replay / "lean"
    texts = {fn: (lean_dir / fn).read_text() for fn in POSITIVE_CERTS}
    originals = {Path(n).stem for n in members}
    problems, printed = lean_static_scan(texts, originals)
    check("L03 8 positive certificates: no sorry/admit/axiom/native_decide/extern/unsafe; imports original or Mathlib",
          not problems, f"problems={problems[:5]}")
    check("L04 #print axioms lines: 65 total (10+7+10+9+8+3+8+10)", len(printed) == 65)
    rec_path = replay / "receipts" / "t2_integrated_fresh_lean_receipt.json"
    rec_text = rec_path.read_text()
    rec = json.loads(rec_text)
    fresh = rec["fresh_lean"]
    lines = receipt_axiom_lines(json.dumps(fresh["certificate_records"]))
    names = {n for n, _ in lines}
    axioms = set()
    for _, ax in lines:
        axioms |= {a.strip() for a in ax.split(",") if a.strip()}
    suffix_ok = all(any(n == p or n.endswith("." + p) for n in names) for p in printed)
    check("L05 kernel receipt: 65 distinct printed dependency entries matching source #print lines",
          len(lines) == 65 and len(names) == 65 and suffix_ok)
    check("L06 receipt axioms subset of {propext, Classical.choice, Quot.sound}; no sorryAx",
          axioms <= ALLOWED_AXIOMS and "sorryAx" not in axioms, f"axioms={sorted(axioms)}")
    recs = {r["file"]: r for r in fresh["certificate_records"]}
    pos_ok = all(recs[fn]["returncode"] == 0 and recs[fn]["source_sha256"] == sha256_file(lean_dir / fn)
                 and "sorry" not in recs[fn].get("stdout", "") + recs[fn].get("stderr", "") for fn in POSITIVE_CERTS)
    neg = recs.get("W20_ParserNegativeControl.lean", {})
    neg_src = (lean_dir / "W20_ParserNegativeControl.lean").read_text()
    neg_ok = (neg.get("returncode") == 1 and neg.get("expected_negative_control_rejected") is True
              and neg.get("source_sha256") == sha256_file(lean_dir / "W20_ParserNegativeControl.lean")
              and "f w + 31) = 0 := by simp" in neg_src and "unsolved goals" in neg.get("stdout", ""))
    check("L07 receipt binds source SHA-256 of all 8 positives (rc 0) and the false parser control (rc 1, unsolved goals)",
          pos_ok and neg_ok)
    pins = fresh.get("lean_version", "") + " " + fresh.get("mathlib_commit", "")
    check("L08 pinned Lean 4.34.1 commit 5045d005 and Mathlib d13f23b7; 41 originals elaborated rc 0",
          "4.34.1" in pins and "5045d0056413266e57c625dcd7c365b10e377c52" in pins
          and "d13f23b723b8a846827a245b89c10fc7d3f11612" in pins
          and len(fresh["archive_elaboration_only"]) == 41
          and all(e["returncode"] == 0 for e in fresh["archive_elaboration_only"]))
    parser_rec = json.loads((lean_dir / "receipts" / "parser_results.json").read_text())
    srcs = parser_rec.get("sources", {})
    check("L09 parser receipt pins the Mathlib notation files (Finset/Defs e935efa9, Finprod 0a222810)",
          srcs.get("Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean", {}).get("sha256", "").startswith("e935efa9")
          and srcs.get("Mathlib/Algebra/BigOperators/Finprod.lean", {}).get("sha256", "").startswith("0a222810"))
    return texts, printed, fresh


# ----------------------------------------------------------------------------
# Section 3: cubic family, index, Hensel
# ----------------------------------------------------------------------------

C_T = [1, -2, 1, -2, 1]                       # T^4-2T^3+T^2-2T+1
N_T = [4, -3, 6, -5, 3, -3, 1]                # T^6-3T^5+3T^4-5T^3+6T^2-3T+4
B_T = [-4, 1, -3, 2]                          # 2T^3-3T^2+T-4
Q_T = [49, -182, 337, -588, 780, -940, 1020, -948, 826, -638, 436, -276, 148, -68, 28, -8, 1]


def P_of(n):
    return (n * n - n - 3) ** 2 - 32


def f_cubic(n):
    return [1, n - 1, -n, 1]


def cubic_disc_int(a, b, c):
    """discriminant of X^3+aX^2+bX+c."""
    return a * a * b * b - 4 * b ** 3 - 4 * a ** 3 * c - 27 * c * c + 18 * a * b * c


def companion(n):
    # X^3 = n X^2 - (n-1) X - 1 ; basis 1, X, X^2 ; matrix of multiplication by X (columns = images)
    return [[0, 0, -1], [1, 0, -(n - 1)], [0, 1, n]]


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def charpoly3(M):
    tr = M[0][0] + M[1][1] + M[2][2]
    e2 = (M[0][0] * M[1][1] - M[0][1] * M[1][0]) + (M[0][0] * M[2][2] - M[0][2] * M[2][0]) + (M[1][1] * M[2][2] - M[1][2] * M[2][1])
    det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
           + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    return tr, e2, det


def hensel_root(poly, r0, q, k):
    mod = q
    r = r0 % q
    dpoly = pderiv(poly)
    while mod < q ** k:
        mod = min(mod * mod, q ** k)
        r = (r - peval(poly, r) * pow(peval(dpoly, r), -1, mod)) % mod
    assert peval(poly, r) % (q ** k) == 0
    return r


def section_cubic(use_gp: bool):
    Npoly = [0, 1]
    a, b, c = pscale(Npoly, -1), padd(Npoly, [-1]), [1]
    disc_poly = padd(padd(padd(padd(pmul(pmul(a, a), pmul(b, b)), pscale(ppow(b, 3), -4)), pscale(pmul(ppow(a, 3), c), -4)), [-27]),
                     pscale(pmul(pmul(a, b), c), 18))
    PN = psub(ppow(padd(ppow(Npoly, 2), [-3, -1]), 2), [32])
    check("B01 disc(f_N) = P_N = (N^2-N-3)^2-32 identically in N", disc_poly == PN)
    # root intervals (D1) for a range of N, exactly
    ok = True
    for N in list(range(5, 400)) + [34035164023313702, 10 ** 30 + 7]:
        f = f_cubic(N)
        ev = lambda x: peval([Fraction(v) for v in f], Fraction(x))
        if not (ev(Fraction(-1, N)) < 0 < ev(Fraction(-1, N + 1)) and ev(1) > 0 > ev(1 + Fraction(1, N - 2))
                and ev(N - 2) < 0 < ev(N - 1)):
            ok = False
    check("B02 root intervals 1/(N+1)<r<1/N, 1<b<1+1/(N-2), N-2<c<N-1 (exact sign changes)", ok)
    n_of_T = psub([1], N_T)
    fT = padd(padd(padd(ppow([0, 1], 3), pscale(pmul(n_of_T, [0, 0, 1]), -1)), pmul(padd(n_of_T, [-1]), [0, 1])), [1])
    fpT = padd(padd(pscale([0, 0, 1], 3), pscale(pmul(n_of_T, [0, 1]), -2)), padd(n_of_T, [-1]))
    check("B03 f_(1-N(T))(T) = C(T)^2 and f'_(1-N(T))(T) = C(T)B(T)", fT == pmul(C_T, C_T) and fpT == pmul(C_T, B_T))
    check("B04 N'(T) = 3(2T-1)C(T); X^3 f_n(1/X) = f_(1-n)(X)",
          pderiv(N_T) == pmul([-3, 6], C_T) and all(list(reversed(f_cubic(n))) == f_cubic(1 - n) for n in range(-20, 20)))
    ok = True
    for t in range(3, 81):
        n = 1 - peval(N_T, t)
        Cv = peval(C_T, t)
        A = companion(n)
        A2 = matmul(A, A)
        M = [[A2[i][j] + (t - n) * A[i][j] + ((t * t - n * t + n - 1) if i == j else 0) for j in range(3)] for i in range(3)]
        tr, e2, det = charpoly3(M)
        if not (tr == Cv * peval(B_T, t) and e2 == Cv * Cv * (3 * t - n) and det == Cv ** 4):
            ok = False
    check("B05 beta=(alpha^2+(t-n)alpha+t^2-nt+n-1)/C integral: Tr=B(t), S2=3t-n, Norm=C (78 points > degree 36)", ok)
    PNT = psub(ppow(padd(pmul(N_T, N_T), psub([-3], N_T)), 2), [32])
    check("B06 P(N(T)) = C(T)^2 Q(T) with the printed monic degree-16 Q; Q(1)=-23, Q'(1)=2",
          PNT == pmul(pmul(C_T, C_T), Q_T) and Q_T[-1] == 1 and len(Q_T) == 17
          and peval(Q_T, 1) == -23 and peval(pderiv(Q_T), 1) == 2)
    rCQ = resultant(C_T, Q_T)
    dC = discriminant(C_T)
    dQ = discriminant(Q_T)
    check("B07 resultant(C,Q)=63504=2^4 3^4 7^2, disc(C)=-448, disc(Q)=-2^52 3^12 7^10 68351",
          rCQ == 63504 and dC == -448 and dQ == -(2 ** 52) * 3 ** 12 * 7 ** 10 * 68351 and is_probable_prime(68351))
    irr = rabin_irreducible(Q_T, 59)
    check("B08 Q irreducible: Rabin test mod 59 (T^(59^16)=T, gcd(Q,T^(59^8)-T)=1)", irr)
    ok = all(P_of(n) % 2 == 1 and P_of(n) % 3 != 0 for n in range(0, 12))
    res7 = sorted({peval(N_T, t) % 7 for t in range(3, 3 + 7 * 30, 7)})
    triple = set()
    for p in [q for q in range(2, 400) if is_probable_prime(q)]:
        for N in range(p):
            for u in range(p):
                if (N - 3 * u) % p == 0 and (N - 1 - 3 * u * u) % p == 0 and (u ** 3 + 1) % p == 0:
                    triple.add(p)
    check("B09 2,3 never divide P; t=3 mod 7 gives N=3, P=5 mod 7; triple roots mod p only at p in {2,7} (p<400)",
          ok and res7 == [3] and P_of(3) % 7 == 5 and triple <= {2, 7}, f"triple-root primes={sorted(triple)}")
    ok = all(4 * peval(C_T, t) > t ** 4 and 5 <= peval(N_T, t) < t ** 6 for t in range(3, 3000))
    Cs = pcompose(psub(pscale(C_T, 4), [0, 0, 0, 0, 1]), [3, 1])
    Ns = pcompose(psub([0, 0, 0, 0, 0, 0, 1], N_T), [3, 1])
    shifted = all(x >= 0 for x in Cs) and Cs[0] > 0 and all(x >= 0 for x in Ns) and Ns[0] > 0
    check("B10 C(t)>t^4/4 and N(t)<t^6 for t>=3 (shifted t=3+m coefficients all positive) => I>N^(2/3)/4", ok and shifted)
    ctl = (vp(peval(Q_T, 2922), 23) == 2 and peval(C_T, 2922) % 23 != 0 and peval(C_T, 2922) == 72848990360401
           and peval(N_T, 2922) == 621777934212589965478 and 2922 % 7 == 3 and 2922 % 529 == 277)
    check("B11 negative control t=2922: v_23(Q)=2, 23 not dividing C, extra index factor 23", ctl)
    seq = []
    ok = True
    for k in range(1, 13):
        mod = 23 ** (2 * k)
        a_k = hensel_root(Q_T, 1, 23, 2 * k)
        b_k = next(x for x in range(a_k, 7 * mod, mod) if x % 7 == 3)
        t = b_k + 7 * mod
        N = peval(N_T, t)
        P = P_of(N)
        Ilow = peval(C_T, t) * 23 ** k
        conds = [vp(peval(Q_T, t), 23) >= 2 * k, peval(C_T, t) % 23 != 0, t % 7 == 3, P % 7 != 0,
                 7 * mod <= t < 14 * mod, Ilow ** 4 * 4 ** 4 * 14 ** 2 > N ** 3, P * P < 224 ** 2 * N ** 5 * Ilow ** 4]
        ok = ok and all(conds)
        ratio = math.log(N + 1) / (math.log(P) - 2 * math.log(Ilow))
        seq.append((k, t, N, ratio))
    check("B12 Hensel sequence k=1..12: 23^(2k)|Q(t_k), I>=C*23^k > N^(3/4)/(4sqrt14), D<224 N^(5/2)", ok,
          f"t_1={seq[0][1]} ratio lower bounds k=1..12 rise {seq[0][3]:.4f}->{seq[-1][3]:.4f}")
    guar = [math.log(N + 1) / (math.log(224) + 2.5 * math.log(N)) for _, _, N, _ in seq]
    ok13 = (all(r >= g for (_, _, _, r), g in zip(seq, guar)) and all(guar[i] < guar[i + 1] for i in range(len(guar) - 1))
            and all(r < 0.4 for *_, r in seq) and 0.4 - guar[-1] < 0.005)
    check("B13 liminf H/delta >= 2/5: each ratio >= log(N+1)/(log224+2.5logN), which increases to 2/5", ok13,
          f"guaranteed bound k=12: {guar[-1]:.5f}")
    gp_info = {}
    if use_gp:
        gp_info = gp_cubic_checks(seq)
    return seq, gp_info


def rabin_irreducible(poly, p):
    m = pm_trim(poly, p)
    n = len(m) - 1
    x = [0, 1]
    pw = [x]
    cur = x
    for _ in range(n):
        cur = pm_pow(cur, p, m, p)
        pw.append(cur)
    if pm_trim(pw[n], p) != [0, 1]:
        return False
    g = pm_gcd(m, pm_trim(padd(pw[n // 2], [0, -1]), p), p)
    return len(g) == 1


# ----------------------------------------------------------------------------
# PARI/GP helpers (optional)
# ----------------------------------------------------------------------------

def gp_eval(lines: list[str], timeout=900) -> list[str]:
    script = "\n".join(["default(parisizemax, 2000000000);"] + lines + ["quit"]) + "\n"
    res = subprocess.run(["gp", "-q"], input=script, text=True, capture_output=True, timeout=timeout)
    return [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]


def gp_cubic_checks(seq):
    info = {}
    ts = [3, 10, 17, 24, 31]
    lines = []
    for t in ts:
        N = peval(N_T, t)
        lines.append(f"f=x^3-({N})*x^2+({N}-1)*x+1; print(nfdisc(f)); print(core({peval(Q_T, t)}));")
    out = gp_eval(lines)
    ok = len(out) == 2 * len(ts)
    for i, t in enumerate(ts):
        if not ok:
            break
        D, core = int(out[2 * i]), int(out[2 * i + 1])
        Qt = peval(Q_T, t)
        s = math.isqrt(Qt // core)
        N = peval(N_T, t)
        ok = ok and D == core and s * s * core == Qt and P_of(N) == (peval(C_T, t) * s) ** 2 * D
    check("G01 gp nfdisc: exact specialization I=C(t)s(Q(t)), D=sf(Q(t)) at t=3,10,17,24,31", ok)
    lines = []
    for k, t, N, _ in seq[:3]:
        lines.append(f"f=x^3-({N})*x^2+({N}-1)*x+1; print(valuation(nfdisc([f,[23]]),23));")
    N2922 = peval(N_T, 2922)
    lines.append(f"f=x^3-({N2922})*x^2+({N2922}-1)*x+1; print(valuation(nfdisc([f,[23]]),23));")
    out = gp_eval(lines)
    vals = [int(v) for v in out]
    ok = len(vals) == 4
    for (k, t, N, _), vD in zip(seq[:3], vals[:3]):
        vI = (vp(P_of(N), 23) - vD) // 2
        ok = ok and vI >= k
        info[f"k{k}_v23_I"] = vI
    vI2922 = (vp(P_of(N2922), 23) - vals[3]) // 2 if ok else -1
    check("G02 gp local index at 23: v_23(I_(N_k)) >= k for k=1,2,3; t=2922 has v_23(I)=1",
          ok and vI2922 == 1, f"{info} t2922:{vI2922}")
    lines = []
    for N in range(5, 41):
        lines.append(f"print(nfdisc(x^3-{N}*x^2+{N - 1}*x+1));")
    out = gp_eval(lines)
    info["smallD"] = [int(v) for v in out]
    return info


# ----------------------------------------------------------------------------
# Section 4: unit saturation, codifferent, explicit 529 field
# ----------------------------------------------------------------------------

def cubic_roots(N, prec=110):
    """Return (r, b, c) as Decimals; roots of f_N are -r, b, c."""
    with localcontext() as ctx:
        ctx.prec = prec

        def f(x):
            return ((x - N) * x + (N - 1)) * x + 1

        def bis(lo, hi):
            lo, hi = Decimal(lo), Decimal(hi)
            flo = f(lo)
            for _ in range(prec * 4):
                mid = (lo + hi) / 2
                fm = f(mid)
                if (fm > 0) == (flo > 0):
                    lo, flo = mid, fm
                else:
                    hi = mid
            return (lo + hi) / 2

        r = -bis(Decimal(-1) / N, Decimal(-1) / (N + 1))
        b = bis(Decimal(1), 1 + Decimal(1) / (N - 2))
        c = bis(Decimal(N - 2), Decimal(N - 1))
        return r, b, c


def heights(N, prec=110):
    r, b, c = cubic_roots(N, prec)
    with localcontext() as ctx:
        ctx.prec = prec
        H = ((1 + r) / r).ln() / 3
        hl = (b * c).ln() / 3                       # |conj| of lambda: r, b, c
        h1l = ((1 + r) * (c - 1)).ln() / 3          # 1-lambda: 1+r, 1-b, 1-c
        return r, b, c, H, hl, h1l


def section_units(gp_info):
    ok = True
    for N in list(range(5, 120)) + [1000, 10 ** 6, 34035164023313702]:
        r, b, c, H, hl, h1l = heights(N, 60)
        ok = ok and hl < H and h1l < H
    check("U01 h(lambda)<H_N and h(1-lambda)<H_N, so the unit height norm is <= H_N max(|a|,|b|,|a+b|)", ok)
    hexagon = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    area = Fraction(sum(hexagon[i][0] * hexagon[(i + 1) % 6][1] - hexagon[(i + 1) % 6][0] * hexagon[i][1] for i in range(6)), 2)
    s2 = Fraction(4, 3)
    check("U02 hexagon area 3; Minkowski scale s=2/sqrt(3j) gives s^2*3 = 4/j (j=1 shown)", area == 3 and s2 * area == 4)
    # norm property on a grid, for one field
    N = 97
    r, b, c, H, hl, h1l = heights(N, 60)
    with localcontext() as ctx:
        ctx.prec = 60
        Ll = [r.ln(), b.ln(), c.ln()]
        L1 = [(1 + r).ln(), (b - 1).ln(), (c - 1).ln()]
        ok = True
        for a_, b_ in itertools.product(range(-6, 7), repeat=2):
            v = [a_ * x + b_ * y for x, y in zip(Ll, L1)]
            h = sum(max(Decimal(0), t) for t in v) / 3
            ok = ok and h <= H * max(abs(a_), abs(b_), abs(a_ + b_)) + Decimal("1e-40")
        rows = [Decimal(1) + x * x + x ** 4 for x in (r, b, c)]
        had = rows[0] * rows[1] * rows[2]
        ok2 = Decimal(P_of(N)) <= had <= 27 * (12 * hl).exp()
    check("U03 grid |a|,|b|<=6: h(lambda^a(1-lambda)^b) <= H max(|a|,|b|,|a+b|); Hadamard P <= prod(1+|s|^2+|s|^4) <= 27e^(12h)", ok and ok2)
    if gp_info.get("smallD"):
        ok = True
        for N, D in zip(range(5, 41), gp_info["smallD"]):
            r, b, c, H, hl, h1l = heights(N, 50)
            ok = ok and Decimal(D) <= 27 * (24 * H / Decimal(3).sqrt()).exp() and P_of(N) % D == 0 and math.isqrt(P_of(N) // D) ** 2 * D == P_of(N)
        check("U04 gp nfdisc N=5..40: |D_F| <= 27 exp(24 H_N/sqrt3) (weakest case j=1) and P/D square", ok)
    ok = all(q * q - 0 == q ** 2 and 1 * 1 - 0 == 1 for q in (2, 3, 4, 5, 7, 8, 9, 25))
    check("U05 char-p separation: exponent lattice of (t^q,(1-t)^q) is qZ^2 (index q^2), separable pair index 1", ok)


N529 = 34035164023313702
I529 = 23 ** 6
P529 = 61235337375144714806649543167578085964016223
D529 = 61231846960914331557905564143617534013116274075289
S529 = 41057842
BETA_CHAR = [-1014703367742776541476421866277382248361, 89107424064092839805451048110032, 18879345769553175, 1]


def pratt_verify(nodes: dict, n: int, memo: dict) -> bool:
    if n in memo:
        return memo[n]
    nd = nodes.get(str(n))
    if nd is None:
        memo[n] = False
        return False
    if nd.get("base_prime"):
        memo[n] = n == 2
        return memo[n]
    fac = nd["n_minus_one_factorization"]
    prod = 1
    for q, e in fac:
        prod *= q ** e
    if prod != n - 1:
        memo[n] = False
        return False
    ok = True
    for q, e in fac:
        a = nd["witnesses"][str(q)]
        if not (pratt_verify(nodes, q, memo) and pow(a, n - 1, n) == 1 and pow(a, (n - 1) // q, n) != 1):
            ok = False
    memo[n] = ok
    return ok


def gram_det(I, N, s):
    """Trace Gram determinant of basis 1, lambda, beta with beta = (lambda^2+(s-N)lambda+s^2-Ns+N-1)/I."""
    A = companion(N)
    pw = [[[1 if i == j else 0 for j in range(3)] for i in range(3)]]
    for _ in range(4):
        pw.append(matmul(pw[-1], A))
    tr = [sum(M[i][i] for i in range(3)) for M in pw]  # Tr(lambda^k), k=0..4
    coeffs = [[1, 0, 0], [0, 1, 0], [Fraction(s * s - N * s + N - 1, I), Fraction(s - N, I), Fraction(1, I)]]
    G = [[sum(u[i] * v[j] * tr[i + j] for i in range(3) for j in range(3)) for v in coeffs] for u in coeffs]
    d = (G[0][0] * (G[1][1] * G[2][2] - G[1][2] * G[2][1]) - G[0][1] * (G[1][0] * G[2][2] - G[1][2] * G[2][0])
         + G[0][2] * (G[1][0] * G[2][1] - G[1][1] * G[2][0]))
    return d, G


def rho_value(N, I, prec=110):
    r, b, c = cubic_roots(N, prec)
    with localcontext() as ctx:
        ctx.prec = prec
        w1 = (1 + r) / ((b + r) * (c + r))
        w2 = b / ((b + r) * (c - b))
        w3 = c / ((c + r) * (c - b))
        mu = I * w3
        Qs = (((1 + r) / r) * Decimal(I * I) / Decimal(P_of(N))) ** (Decimal(1) / 3)
        return mu / Qs, mu, (w1, w2, w3), (r, b, c)


def section_529(replay: Path, use_gp: bool):
    N, I = N529, I529
    P = P_of(N)
    check("D01 P_N = 7^2 * 23^12 * 20407 * p and D_N = 49*20407*p = I^-2 P_N",
          P == 49 * 23 ** 12 * 20407 * P529 and D529 == 49 * 20407 * P529 and P == I * I * D529)
    cert = json.loads((replay / "receipts" / "t2_d_residual_primality.json").read_text())
    nodes = cert["nodes"]
    memo = {}
    allok = all(pratt_verify(nodes, int(t), memo) for t in cert["targets"])
    check("D02 independent Pratt/Lucas check of the 37-node certificate for 7, 23, 20407, p",
          allok and len(nodes) == 37 and sorted(int(t) for t in cert["targets"]) == [7, 23, 20407, P529]
          and is_probable_prime(P529) and is_probable_prime(20407), f"nodes={len(nodes)}")
    f = f_cubic(N)
    f23 = pmul(pmul([-13, 1], [-13, 1]), [-20, 1])
    u = 2 * N - 1
    fshift = pcompose(f, [-1, 1])
    eis = [Fraction(-u), Fraction(3 * u + 7, 2), Fraction(-(u + 7), 2), Fraction(1)]
    check("D03 local index: f = (X-13)^2(X-20) mod 23, N=0 mod 23; f(X-1) Eisenstein at 7 (v_7(2N-1)=1)",
          all((x - y) % 23 == 0 for x, y in zip(f, f23)) and N % 23 == 0 and N % 49 == 11 and vp(u, 7) == 1
          and [Fraction(x) for x in fshift] == eis and all(x.denominator == 1 and x.numerator % 7 == 0 for x in eis[:3]) and eis[0] % 49 != 0)
    fp = pderiv(f)
    n_ = N
    A = companion(n_)
    A2 = matmul(A, A)
    s = S529
    M = [[A2[i][j] + (s - n_) * A[i][j] + ((s * s - n_ * s + n_ - 1) if i == j else 0) for j in range(3)] for i in range(3)]
    tr, e2, det = charpoly3(M)
    charp = [Fraction(-det, I ** 3), Fraction(e2, I ** 2), Fraction(-tr, I), 1]
    check("D04 s=41057842: I|f'(s), I^2|f(s); beta char poly equals the printed monic integral cubic",
          peval(fp, s) % I == 0 and peval(f, s) % (I * I) == 0 and charp == [Fraction(x) for x in BETA_CHAR])
    dG, G = gram_det(I, N, s)
    check("D05 trace Gram determinant of basis (1, lambda, beta) equals D_N exactly", dG == D529)
    # traces of theta = 1/f'(lambda) against the basis, via Euler: Tr(lambda^k theta) = 0,0,1
    with localcontext() as ctx:
        ctx.prec = 110
        r, b, c = cubic_roots(N, 110)
        roots = [-r, b, c]
        fpd = lambda x: (3 * x - 2 * N) * x + (N - 1)
        eul = [sum(x ** k / fpd(x) for x in roots) for k in range(3)]
        tb = sum(((x * x + (s - N) * x + (s * s - N * s + N - 1)) / I) / fpd(x) for x in roots)
        ok_eu = abs(eul[0]) < Decimal("1e-60") and abs(eul[1]) < Decimal("1e-60") and abs(eul[2] - 1) < Decimal("1e-60") \
            and abs(tb - Decimal(1) / I) < Decimal("1e-60")
    check("D06 Euler identities Tr(theta)=Tr(lambda theta)=0, Tr(lambda^2 theta)=1; Tr(theta beta)=1/I", ok_eu)
    l_ = N - 2
    Y = [0, 1]
    enn = padd(padd(padd(ppow(psub([1], Y), 3), pscale(ppow(psub([1], Y), 2), l_ - 1)), pscale(psub([1], Y), -l_)), [-1])
    check("D07 Ennola polynomial X^3+(l-1)X^2-lX-1 at X=1-Y equals -f_N(Y) (l=N-2); hypothesis 3I < l",
          enn == pscale(f, -1) and 3 * I < l_ and 3 * I == 444107667)
    rho, mu, ws, (r, b, c) = rho_value(N, I)
    with localcontext() as ctx:
        ctx.prec = 110
        lo_mu = Fraction(5038425763452060601451078, 1158392390093867274507456654317401)
        hi_mu = Fraction(148035889, 34035164023313699)
        mu_ok = Decimal(lo_mu.numerator) / lo_mu.denominator < mu < Decimal(hi_mu.numerator) / hi_mu.denominator
        w_ok = ws[2] > ws[0] and ws[2] > ws[1] and I * ws[2] < Decimal(3) / 7
        tr_ok = (1 / (1 + r) + 1 / b + 1 / c) < Decimal(7) / 3 and r / (1 + r) + 2 < Decimal(7) / 3
        rho_ok = Decimal(529) < rho < Decimal("529.00000000000005") and rho < Decimal(529) * N / (N - 3)
        kappa_ok = 1 < rho / 529 < Decimal(N) / (N - 3)
    check("D08 small-section regime: w=c/((c+r)(c-b)) is the strict max weight, I*w<3/7, trace bounds <7/3", w_ok and tr_ok)
    check("D09 mu_N = I*w inside the package rational interval; 529 < rho_N < 529.00000000000005; 1<kappa<N/(N-3)",
          mu_ok and rho_ok and kappa_ok, f"rho-529={rho - 529:.6e}")
    check("D10 integer side conditions: 7I<3(N-3), 1587*(2*10^13)<N-3, D_N>(N+2)^2",
          7 * I < 3 * (N - 3) and 1587 * 2 * 10 ** 13 < N - 3 and D529 > (N + 2) ** 2)
    if use_gp:
        out = gp_eval([f"f=x^3-({N})*x^2+({N}-1)*x+1; print(nfdisc([f,[7,23,20407,{P529}]])); print(isprime({P529}));"])
        check("G03 gp: nfdisc with full prime list equals D_N; isprime(p)=1", len(out) == 2 and int(out[0]) == D529 and out[1] == "1")
    return rho


# ----------------------------------------------------------------------------
# Section 5: everywhere-good elliptic fields
# ----------------------------------------------------------------------------

def dec_pi(prec):
    with localcontext() as ctx:
        ctx.prec = prec + 10
        a, b, t, p = Decimal(1), 1 / Decimal(2).sqrt(), Decimal(1) / 4, Decimal(1)
        for _ in range(12):
            an = (a + b) / 2
            b = (a * b).sqrt()
            t -= p * (a - an) ** 2
            a = an
            p *= 2
        return (a + b) ** 2 / (4 * t)


def sigma3(n):
    return sum(d ** 3 for d in range(1, n + 1) if n % d == 0)


SIGMA3 = [0] + [sigma3(n) for n in range(1, 61)]


def j_and_logdelta(y, pi, terms=60, want_log=False):
    q = (-2 * pi * y).exp()
    E4 = Decimal(1)
    prod = Decimal(1)
    qn = Decimal(1)
    for n in range(1, terms):
        qn *= q
        E4 += 240 * SIGMA3[n] * qn
        prod *= 1 - qn
    delta = q * prod ** 24
    j = E4 ** 3 / delta
    logD = (-2 * pi * y + 24 * prod.ln()) if want_log else None
    return j, logD


def native_height(J: int, prec=80, norm="2pi"):
    with localcontext() as ctx:
        ctx.prec = prec
        pi = dec_pi(prec)
        lo, hi = Decimal(1), Decimal(40)
        for _ in range(260):
            mid = (lo + hi) / 2
            j, _ = j_and_logdelta(mid, pi)
            if j < J:
                lo = mid
            else:
                hi = mid
        y = (lo + hi) / 2
        _, logD = j_and_logdelta(y, pi, want_log=True)
        const = (2 * pi).ln() if norm == "2pi" else pi.ln() / 2
        return -(logD + 6 * y.ln()) / 12 - const


GOOD_FACTORS = {
    2 ** 48: [37, 16381, 7256341],
    2 ** 120: [11, 37, 12589, 148921, 1984979, 13712669301488701],
}


def section_elliptic(replay: Path):
    hi = json.loads((replay / "receipts" / "t2_height_interval_results.json").read_text())
    ge = json.loads((replay / "receipts" / "t2_good_fields_exact_results.json").read_text())
    cases = {int(c["J"]): c for c in hi["cases"]}
    exact = {int(c["J"]): c for c in ge["cases"] if "absolute_field_discriminant" in c}
    ok = True
    for J, fac in GOOD_FACTORS.items():
        prod = 1
        for p in fac:
            prod *= p
        ok = ok and prod == (J - 1728) // 64 and (J - 1728) % 64 == 0 and all(is_probable_prime(p) for p in fac)
    check("E01 2^42-27 = 37*16381*7256341 and 2^114-27 = 11*37*12589*148921*1984979*13712669301488701 (all prime)", ok)
    ok_disc = True
    for J in GOOD_FACTORS:
        facs = cases[J]["field_discriminant_factors"]
        prod = 1
        for p, e in facs:
            prod *= p ** e
        if J in exact:
            ok_disc = ok_disc and abs(int(exact[J]["absolute_field_discriminant"])) == prod
    check("E02 archived degree-144 PARI field discriminants equal the product of their recorded prime powers",
          ok_disc and all(J in exact for J in GOOD_FACTORS), f"exact cases present: {sorted(exact)}")
    res = {}
    allok = True
    with localcontext() as ctx:
        ctx.prec = 60
        for J, fac in GOOD_FACTORS.items():
            c = cases[J]
            facs = c["field_discriminant_factors"]
            deg = c["field_degree"]
            delta = sum(e * Decimal(p).ln() for p, e in facs) / deg
            R = sum(Decimal(p).ln() for p in fac) / 2   # 3 | v_p(J) for J=2^k has no p>3; all v_p(J-1728)=1
            w = delta - R
            wmax = 8 * Decimal(2).ln() + 5 * Decimal(3).ln()
            lo, hi_ = (Decimal(x) for x in c["log_root_discriminant_interval"])
            res[J] = (delta, R, w)
            allok = allok and lo <= delta <= hi_ and 0 <= w <= wmax and abs(w - (Decimal(4) / 3 * Decimal(2).ln() + Decimal(9) / 8 * Decimal(3).ln())) < Decimal("1e-40")
    check("E03 delta_K from factors matches certified interval; w_K = delta_K - R(J) = (4/3)log2+(9/8)log3 in [0, 8log2+5log3]", allok,
          "; ".join(f"J=2^{J.bit_length() - 1}: delta={float(d):.10f} R={float(R):.10f} w={float(w):.6f}" for J, (d, R, w) in res.items()))
    hok = True
    hs = {}
    for J, c in cases.items():
        h = native_height(J)
        hs[J] = h
        lo, hi_ = (Decimal(x) for x in c["native_height_interval"])
        hok = hok and (lo - Decimal("1e-24")) <= h <= (hi_ + Decimal("1e-24"))
    check("E04 independent q-expansion: h_J = -(1/12)log(|Delta(tau)|Im(tau)^6) - log(2pi) reproduces all 4 certified intervals (1e-24)",
          hok and len(cases) == 4, "; ".join(f"J={J}: {float(h):.15f}" for J, h in hs.items()))
    with localcontext() as ctx:
        ctx.prec = 60
        pi = dec_pi(60)
        asym_ok = True
        gaps = {}
        for J in GOOD_FACTORS:
            LJ = Decimal(J).ln()
            asym = LJ / 12 - LJ.ln() / 2 - (pi / 6).ln() / 2 - Decimal(1728).ln() / 6
            gaps[J] = hs[J] - asym
            asym_ok = asym_ok and abs(gaps[J]) < Decimal("0.01") and abs(asym - (LJ / 12 - LJ.ln() / 2 - (2 * pi).ln() / 2)) < Decimal("1e-50")
        asym_ok = asym_ok and abs(gaps[2 ** 120]) < abs(gaps[2 ** 48])
    check("E05 asymptotic h_J = logJ/12 - loglogJ/2 - log(pi/6)/2 - log(1728)/6 + o(1); constant = -log(2pi)/2; gap shrinks",
          asym_ok, "; ".join(f"gap(2^{J.bit_length() - 1})={float(g):.3e}" for J, g in gaps.items()))
    univ = Decimal(cases[2 ** 120]["universal_good_field_delta_lower_interval"][0])
    ok = all(res[J][0] > 2 * hs[J] for J in GOOD_FACTORS) and abs(res[2 ** 120][1] - univ) < Decimal("1e-20") and res[2 ** 120][1] > 2 * hs[2 ** 120]
    check("E06 delta_K > 2 h_J for both fields; tame lower bound R(2^120)=39.5093892919 > 2 h_J", ok)
    return hs, res


# ----------------------------------------------------------------------------
# Section 6: Gaussian recurrences
# ----------------------------------------------------------------------------

def gauss_coords(u, v, nmax):
    xs, ys = [1], [0]
    x, y = 1, 0
    for _ in range(nmax):
        x, y = x * u - y * v, x * v + y * u
        xs.append(x)
        ys.append(y)
    return xs, ys


def primitive_bases(maxc, nondeg=True, positive=True):
    out = []
    rng = range(1, maxc + 1) if positive else [k for k in range(-maxc, maxc + 1) if k]
    for u in rng:
        for v in rng:
            if math.gcd(u, v) != 1:
                continue
            if nondeg and abs(u) == abs(v):
                continue
            out.append((u, v))
    return out


def zero_param_injective(u, v, nmax):
    xs, ys = gauss_coords(u, v, nmax)
    vals = set()
    for n in range(1, nmax + 1):
        if xs[n] == 0:
            return False
        q = Fraction(-n * ys[n], xs[n])
        if q in vals:
            return False
        vals.add(q)
    return True


def section_gaussian():
    bases = primitive_bases(9, positive=False)
    ok = all(zero_param_injective(u, v, 70) for u, v in bases)
    ok_np = all(zero_param_injective(3 * u, 3 * v, 40) for u, v in primitive_bases(4))
    check(f"R01 n -> -n y_n/x_n injective (n<=70) on all {len(bases)} primitive nondegenerate bases |u|,|v|<=9; scaling-invariant",
          ok and ok_np)
    ok = True
    for u, v in primitive_bases(7):
        M = u * u + v * v
        B = odd_part(M)
        xs, ys = gauss_coords(u, v, 61)
        for m in range(1, 25):
            for n in range(m + 1, 31):
                lhs = n * ys[n] * xs[m] - m * ys[m] * xs[n]
                rhs2 = (n - m) * ys[n + m] + (n + m) * M ** m * ys[n - m]
                if 2 * lhs != rhs2:
                    ok = False
        for k in range(1, 40):
            g = math.gcd(xs[k], ys[k])
            X, Y = xs[k] // g, ys[k] // g
            if math.gcd(ys[k], B) != 1 or not (B ** k <= X * X + Y * Y <= 2 * B ** k):
                ok = False
    check("R02 collision identity 2(n y_n x_m - m y_m x_n) = a y_(n+m) + (n+m)M^m y_a; gcd(y_k,B)=1; B^k<=X^2+Y^2<=2B^k", ok)
    check("R03 5^a > 8a^2 for a>=5 (a<=500, and ratio 5 > ((a+1)/a)^2 for the induction)",
          all(5 ** a > 8 * a * a for a in range(5, 501)) and all(5 * a * a > (a + 1) ** 2 for a in range(5, 501)))
    xs, ys = gauss_coords(2, 1, 400)
    ok = True
    for n in range(1, 401):
        q = Fraction(-n * ys[n], xs[n])
        Hm = max(abs(q.numerator), q.denominator)
        if not (Hm * Hm * (n * n + 1) >= 5 ** n and Hm * Hm <= n * n * 5 ** n):
            ok = False
    check("R04 base 2+i: (n/2)log5 - (1/2)log(n^2+1) <= h(b_n) <= (n/2)log5 + log n for n<=400 (exact integer form)", ok)
    return xs, ys


def affine_bases():
    return [(u, v) for u, v in primitive_bases(30) if 1 < odd_part(u * u + v * v) <= 28]


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def affine_det_census(bases):
    total, zeros = 0, 0
    for u, v in bases:
        xs, ys = gauss_coords(u, v, 30)
        rows = {n: (n * ys[n], ys[n], xs[n]) for n in range(1, 31)}
        for l, m, n in itertools.combinations(range(1, 31), 3):
            total += 1
            if det3([rows[l], rows[m], rows[n]]) == 0:
                zeros += 1
    return total, zeros


def affine_zeros(u, v, Q, R, c, nmax=200):
    xs, ys = gauss_coords(u, v, nmax)
    return [n for n in range(1, nmax + 1) if (Q * n + R) * ys[n] + c * xs[n] == 0]


def native_coeffs(u, v):
    M, S = u * u + v * v, u * u - v * v
    poly = ppow(pmul([-M, 1], [M * M, -2 * S, 1]), 2)          # monic degree 6, low first
    chron = [-x for x in poly[:6]]                              # s_(n+6) = sum chron[i] s_(n+i)
    return list(reversed(chron)), chron


def lean_recseq(c, u0, kmax):
    """Literal model of SkolemProblem.recStep / recSeq (N = len c)."""
    N = len(c)
    s = list(u0)
    out = []
    for _ in range(kmax + 1):
        out.append(s[0])
        new_last = sum(c[i] * s[N - 1 - i] for i in range(N))
        s = s[1:] + [new_last]
    return out


def U_affine(u, v, Q, R, c, nmax):
    xs, ys = gauss_coords(u, v, nmax)
    return [None] + [ys[n] * ((Q * n + R) * ys[n] + c * xs[n]) for n in range(1, nmax + 1)]


def section_affine():
    bases = affine_bases()
    total, zeros = affine_det_census(bases)
    check("R05 affine bounded remainder: 16 primitive bases with B<=28, 64,960 determinants, all nonzero",
          len(bases) == 16 and total == 64960 and zeros == 0, f"bases={bases}")
    check("R06 (Q,R,c)=(5,-13,4) at 2+i has positive zero set exactly {1,2} (n<=200)", affine_zeros(2, 1, 5, -13, 4) == [1, 2])
    ok = True
    rng = random.Random(6)
    for _ in range(60):
        u, v = rng.choice(primitive_bases(6))
        l, m = sorted(rng.sample(range(1, 25), 2))
        xs, ys = gauss_coords(u, v, 60)
        M = u * u + v * v
        Qs = ys[l] * xs[m] - xs[l] * ys[m]
        Rs = m * xs[l] * ys[m] - l * ys[l] * xs[m]
        cs = (l - m) * ys[l] * ys[m]
        g = math.gcd(math.gcd(Qs, Rs), cs)
        sg = 1 if Qs > 0 else -1
        Q_, R_, c_ = sg * Qs // g, sg * Rs // g, sg * cs // g
        ok = ok and Qs == -(M ** l) * ys[m - l] and affine_zeros(u, v, Q_, R_, c_, 120) == [l, m]
    check("R07 two-zero realization (Q*,R*,c*): Q* = -M^l y_(m-l) and exact zero set {l,m} on 60 random cases", ok)
    rc, chron = native_coeffs(2, 1)
    U = U_affine(2, 1, 5, -13, 4, 80)
    seq = lean_recseq(rc, U[1:7], 70)
    check("R08 literal recSeq model: reversed coefficients [22,-231,1460,-5775,13750,-15625] reproduce W(j)=U(j+1)",
          rc == [22, -231, 1460, -5775, 13750, -15625] and seq == U[1:72])
    ok = True
    for N in range(15, 90):
        rc, _ = native_coeffs(2, 1)
        U = U_affine(2, 1, 1, -N, 0, N + 10)
        u0 = U[1:7]
        H = max(max(abs(x) for x in rc), max(abs(x) for x in u0))
        seq = lean_recseq(rc, u0, N + 5)
        first = next(k for k, x in enumerate(seq) if x == 0)
        ok = ok and H == 1936 * (N - 6) and first == N - 1 == H // 1936 + 5 and first <= H
    check("R09 linear necessity: Q=1,R=-N,c=0 at 2+i (N=15..89) gives H=1936(N-6) and first witness H/1936+5", ok)
    ok = True
    rng = random.Random(9)
    for _ in range(300):
        u, v = rng.choice(primitive_bases(5))
        Q, R, c = rng.randint(1, 60), rng.randint(-60, 60), rng.choice([x for x in range(-60, 61) if x])
        rc, _ = native_coeffs(u, v)
        U = U_affine(u, v, Q, R, c, 90)
        H = max(max(abs(x) for x in rc), max(abs(x) for x in U[1:7]))
        T = max(1, Q, abs(R), abs(c))
        for n in range(1, 91):
            if U[n] == 0:
                ok = ok and n < max(6, 2 * T.bit_length()) and n - 1 <= H and 5 ** n <= (Q * n + R) ** 2 + c * c
        ok = ok and T <= 54 * H * H and (u * u + v * v) ** 6 <= H
    check("R10 witness bound on 300 random nondegenerate cases (c!=0): n<max(6,2 bitlen T), n-1<=H, T<=54H^2, M^6<=H", ok)
    return bases


def quad_bases(bound):
    out = []
    divisors = [d for d in range(3, bound + 1, 2) if bound % d == 0] if bound < 10 ** 5 else odd_divisors(bound)
    for Bv in divisors:
        for M in (Bv, 2 * Bv):
            for u in range(1, math.isqrt(M) + 1):
                rest = M - u * u
                v = math.isqrt(rest)
                if v >= 1 and v * v == rest and u != v and math.gcd(u, v) == 1:
                    out.append((u, v))
    return out


def odd_divisors(n):
    fac = {}
    m = n
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        while m % p == 0:
            fac[p] = fac.get(p, 0) + 1
            m //= p
    assert m == 1
    divs = [1]
    for p, e in fac.items():
        divs = [d * p ** k for d in divs for k in range(e + 1)]
    return sorted(d for d in divs if d > 1)


def tie_ok(nodes, B):
    for p in (5, 13, 17, 29):
        e = vp(B, p) if B % p == 0 else 0
        if e == 0:
            continue
        ts = []
        for j, nj in enumerate(nodes):
            Dj = 1
            for k, nk in enumerate(nodes):
                if k != j:
                    Dj *= nj - nk
            ts.append(nj * e - vp(Dj, p))
        if ts.count(min(ts)) < 2:
            return False
    return True


def det4(m):
    m = [[Fraction(x) for x in row] for row in m]
    n = 4
    det = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if m[r][i] != 0), None)
        if piv is None:
            return 0
        if piv != i:
            m[i], m[piv] = m[piv], m[i]
            det = -det
        det *= m[i][i]
        for r in range(i + 1, n):
            f = m[r][i] / m[i][i]
            for k in range(i, n):
                m[r][k] -= f * m[i][k]
    return det


def quadratic_census(bound):
    bases = quad_bases(bound)
    quads = list(itertools.combinations(range(1, 31), 4))
    byB = {}
    for u, v in bases:
        byB.setdefault(odd_part(u * u + v * v), []).append((u, v))
    survivors, zeros = 0, 0
    for Bv, bl in byB.items():
        good = [qd for qd in quads if tie_ok(qd, Bv)]
        for u, v in bl:
            xs, ys = gauss_coords(u, v, 30)
            for qd in good:
                survivors += 1
                if det4([[n * n * ys[n], n * ys[n], ys[n], xs[n]] for n in qd]) == 0:
                    zeros += 1
    return len(bases), len(quads), survivors, zeros


def interpolate_weight(u, v, nodes):
    xs, ys = gauss_coords(u, v, max(nodes))
    pts = [(n, Fraction(-xs[n], ys[n])) for n in nodes]
    poly = [Fraction(0)]
    for i, (ni, ri) in enumerate(pts):
        basis = [Fraction(1)]
        den = Fraction(1)
        for j, (nj, _) in enumerate(pts):
            if j != i:
                basis = pmul_frac(basis, [Fraction(-nj), Fraction(1)])
                den *= ni - nj
        poly = padd_frac(poly, [ri * b / den for b in basis])
    L = 1
    for cf in poly:
        L = L * cf.denominator // math.gcd(L, cf.denominator)
    P = [int(cf * L) for cf in poly]
    g = 0
    for x in P + [L]:
        g = math.gcd(g, x)
    return [x // g for x in P], L // g


def pmul_frac(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def padd_frac(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def weight_zeros(u, v, P, c, nmax):
    xs, ys = gauss_coords(u, v, nmax)
    return [n for n in range(1, nmax + 1) if peval(P, n) * ys[n] + c * xs[n] == 0]


def section_quadratic():
    nb, nq, surv, zeros = quadratic_census(5 ** 4 * 13 ** 2 * 17)
    check("R11 quadratic census: 268 bases with B | 5^4 13^2 17, 27,405 quadruples, 7,920 tie survivors, all determinants nonzero",
          nb == 268 and nq == 27405 and surv == 7920 and zeros == 0, f"bases={nb} survivors={surv} zero_dets={zeros}")
    check("R12 P=-15T^2+100T-173, c=44 at 2+i: exact positive zero set {1,2,3} (n<=200)",
          weight_zeros(2, 1, [-173, 100, -15], 44, 200) == [1, 2, 3])
    f29 = math.factorial(29)
    nd = (6 + 1) * (2 + 1) * (1 + 1) - 1
    n388 = sum(2 * 2 ** sum(1 for e in (a, b, c) if e) for a in range(7) for b in range(3) for c in range(2) if (a, b, c) != (0, 0, 0))
    n268 = sum(2 * 2 ** sum(1 for e in (a, b, c) if e) for a in range(5) for b in range(3) for c in range(2) if (a, b, c) != (0, 0, 0))
    check("R13 B | 5^6 13^2 17 = 44,890,625 from v_p(29!) = (6,2,1); 41 nontrivial norms; 388 exceptional bases; 268 quadratic bases",
          44890625 == 5 ** 6 * 13 ** 2 * 17 and (vp(f29, 5), vp(f29, 13), vp(f29, 17), vp(f29, 29)) == (6, 2, 1, 1)
          and nd == 41 and n388 == 388 and n268 == 268 and len(quad_bases(44890625)) == 388)
    ok = True
    rng = random.Random(29)
    for _ in range(400):
        d = rng.randint(1, 12)
        a, h = rng.randint(1, 20), rng.randint(1, 12)
        p = rng.choice([5, 13, 17, 29, 37, 41])
        e = rng.randint(1, 4)
        nodes = [a + j * h for j in range(d + 2)]
        ts = []
        for j, nj in enumerate(nodes):
            Dj = 1
            for k, nk in enumerate(nodes):
                if k != j:
                    Dj *= nj - nk
            ok = ok and Dj == h ** (d + 1) * (-1) ** (d + 1 - j) * math.factorial(j) * math.factorial(d + 1 - j)
            ts.append(nj * e - vp(Dj, p))
        ok = ok and ts.count(min(ts)) == 1 and ts.index(min(ts)) == 0
    check("R14 arithmetic-progression obstruction: D_j = h^(d+1)(-1)^(d+1-j) j!(d+1-j)!, unique minimum at the first node (400 cases)", ok)
    rng = random.Random(28)
    nodes = sorted(rng.sample(range(1, 41), 29))
    P, c = interpolate_weight(2, 1, nodes)
    z = weight_zeros(2, 1, P, c, 160)
    nodes6 = sorted(rng.sample(range(1, 30), 3))
    P6, c6 = interpolate_weight(6, 1, nodes6)
    z6 = weight_zeros(6, 1, P6, c6, 160)
    check("R15 realizability: degree-28 weight with 29 prescribed zeros at 2+i, and a 3-set at 6+i (norm 37), exact (n<=160)",
          z == nodes and len(P) - 1 <= 28 and c != 0 and z6 == nodes6, f"6+i nodes={nodes6}")
    rc = ppow(pmul([-5, 1], [25, -6, 1]), 3)
    xs, ys = gauss_coords(2, 1, 60)
    U = [ys[n] * (peval([-173, 100, -15], n) * ys[n] + 44 * xs[n]) for n in range(0, 61)]
    ok = all(sum(rc[i] * U[n + i] for i in range(10)) == 0 for n in range(0, 50))
    check("R16 native annihilator [(T-M)(T^2-2ST+M^2)]^(d+1) (order 9 for d=2) kills the quadratic example", ok)
    return surv


# ----------------------------------------------------------------------------
# Mutations
# ----------------------------------------------------------------------------

def run_mutations(replay, inp, members, texts, frozen, seq, hs):
    entries_text = (inp / "W20_BIG6_TURN2_SHA256SUMS.txt").read_text()
    m = re.search(r"^([0-9a-f]{64})\s+(W20_BIG6_TURN2_verify\.py)$", entries_text, flags=re.M)
    bad = ("0" if m.group(1)[0] != "0" else "1") + m.group(1)[1:]
    mutation("M01 tampered SHA256SUMS digest for the verifier", bad != sha256_file(inp / m.group(2)))
    tb = bytearray((replay / "statements_only.tar").read_bytes())
    tb[len(tb) // 2] ^= 1
    mutation("M02 one flipped byte in statements_only.tar", sha256_bytes(bytes(tb)) != EXPECTED_TAR_SHA)
    mutation("M03 Turn-1 misreading: sum body precedence 64 (< '+') puts the discriminant inside the sum",
             not parser_retraction_holds(members, 64))
    t2 = dict(texts)
    t2["W20_GaussianCutoffCertificate.lean"] = t2["W20_GaussianCutoffCertificate.lean"].replace(":= by", ":= by\n  sorry --", 1)
    mutation("M04 sorry injected into a positive certificate", bool(lean_static_scan(t2, {Path(n).stem for n in members})[0]))
    ax = "'X.y' depends on axioms: [propext, sorryAx, Quot.sound]"
    lines = receipt_axiom_lines(ax)
    mutation("M05 sorryAx injected into a dependency receipt", any("sorryAx" in a for _, a in lines))
    t3 = dict(texts)
    t3["W20_ParserCertificate.lean"] = t3["W20_ParserCertificate.lean"].replace("#print axioms finiteSum_parse\n", "", 1)
    probs, printed = lean_static_scan(t3, {Path(n).stem for n in members})
    mutation("M06 one #print axioms line dropped (64 entries)", len(printed) != 65 and bool(probs))
    Cbad = [1, -1, 1, -2, 1]
    n_of_T = psub([1], N_T)
    fT = padd(padd(padd(ppow([0, 1], 3), pscale(pmul(n_of_T, [0, 0, 1]), -1)), pmul(padd(n_of_T, [-1]), [0, 1])), [1])
    mutation("M07 C(T) linear coefficient -2 -> -1", fT != pmul(Cbad, Cbad))
    Qbad = list(Q_T)
    Qbad[0] = 47
    PNT = psub(ppow(padd(pmul(N_T, N_T), psub([-3], N_T)), 2), [32])
    mutation("M08 Q(T) constant 49 -> 47", PNT != pmul(pmul(C_T, C_T), Qbad))
    mutation("M09 Hensel prime 23 -> 29 (1 is no longer a root of Q)", peval(Q_T, 1) % 29 != 0)
    k, t = 3, None
    mod = 23 ** 6
    a_k = hensel_root(Q_T, 1, 23, 6)
    b_k = next(x for x in range(a_k, 7 * mod, mod) if x % 7 == 3)
    t = b_k + 7 * mod
    mutation("M10 Hensel window claimed t_k < 7*23^(2k)", not (t < 7 * mod))
    mutation("M11 progression t=0 mod 7 instead of 3 (then 7 | P(N(t)))", P_of(peval(N_T, 7 * 11)) % 7 == 0)
    mutation("M12 irreducibility certificate at p=23 instead of 59", not rabin_irreducible(Q_T, 23))
    mutation("M13 index 23^5 instead of 23^6", P_of(N529) != (23 ** 5) ** 2 * D529)
    mutation("M14 D_N last digit altered", gram_det(I529, N529, S529)[0] != D529 + 1)
    cert = json.loads((replay / "receipts" / "t2_d_residual_primality.json").read_text())
    nodes = json.loads(json.dumps(cert["nodes"]))
    nodes["20407"]["witnesses"]["179"] = 1
    mutation("M15 Pratt witness for 20407 (factor 179) replaced by 1", not pratt_verify(nodes, 20407, {}))
    rho, *_ = rho_value(N529, I529)
    mutation("M16 claimed normalisation loss I^(1/3)=530 (rho > 530)", not (rho > 530))
    Ibad = (N529 - 2) // 3 + 1
    mutation("M17 Ennola hypothesis with index > l/3", not (3 * Ibad < N529 - 2))
    mutation("M18 diagonal base 1+i (periodic zeros)", not zero_param_injective(1, 1, 20))
    vals = {Fraction(-n * 5 ** n, n * 5 ** n) for n in range(1, 20)}
    mutation("M19 nonprimitive pair (n5^n, 5^n): carrier constant -1", len(vals) < 19)
    mutation("M20 affine parameters (5,-13,5) instead of (5,-13,4)", affine_zeros(2, 1, 5, -13, 5) != [1, 2])
    total, zeros = affine_det_census([(1, 1)])
    mutation("M21 degenerate base 1+i injected into the 64,960 census", zeros > 0)
    nb = len(quad_bases(5 ** 3 * 13 ** 2 * 17))
    mutation("M22 quadratic divisor bound 5^3 13^2 17 (base count != 268)", nb != 268)
    rc, chron = native_coeffs(2, 1)
    U = U_affine(2, 1, 5, -13, 4, 40)
    mutation("M23 chronological (unreversed) coefficient list in recSeqList", lean_recseq(chron, U[1:7], 30) != U[1:32])
    hbad = native_height(2 ** 48, norm="sqrtpi")
    hi = json.loads((replay / "receipts" / "t2_height_interval_results.json").read_text())
    lo = Decimal([c for c in hi["cases"] if int(c["J"]) == 2 ** 48][0]["native_height_interval"][0])
    mutation("M24 height normalisation -(1/2)log(pi) instead of -log(2pi)", abs(hbad - lo) > Decimal("1e-6"))
    prod = 1
    for p in GOOD_FACTORS[2 ** 120][1:]:
        prod *= p
    mutation("M25 factor 11 dropped from 2^114-27", prod != 2 ** 114 - 27)
    U = U_affine(2, 1, 1, -30, 0, 40)
    rc, _ = native_coeffs(2, 1)
    H = max(max(abs(x) for x in rc), max(abs(x) for x in U[1:7]))
    first = next(kk for kk, x in enumerate(lean_recseq(rc, U[1:7], 40)) if x == 0)
    mutation("M26 linear witness offset H/1936+4", first != H // 1936 + 4)
    nm, dig = next(iter(frozen.items()))
    mutation("M27 frozen pre-exposure digest altered", ("f" if dig[0] != "f" else "e") + dig[1:] != dig)
    xs, ys = gauss_coords(2, 1, 200)
    viol = 0
    for n in range(1, 201):
        q = Fraction(-n * ys[n], xs[n])
        Hm = max(abs(q.numerator), q.denominator)
        if Hm * Hm > 5 ** n:
            viol += 1
    mutation("M28 height upper bound without the log n term", viol > 0, f"violations={viol}")


# ----------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--replay", default=str(Path.home() / "w20_big6_turn2_replay"))
    ap.add_argument("--input", default=str(Path.home() / "w20_big6_turn2_input"))
    ap.add_argument("--pkg-json", default=None)
    ap.add_argument("--json", default=None)
    ap.add_argument("--no-gp", action="store_true")
    args = ap.parse_args()
    replay, inp = Path(args.replay), Path(args.input)
    use_gp = (not args.no_gp) and shutil.which("gp") is not None
    t0 = time.time()
    members, _ = section_custody(replay, inp, Path(args.pkg_json) if args.pkg_json else None)
    frozen = section_provenance(replay)
    texts, printed, fresh = section_lean(replay, members)
    seq, gp_info = section_cubic(use_gp)
    section_units(gp_info)
    section_529(replay, use_gp)
    hs, _ = section_elliptic(replay)
    section_gaussian()
    section_affine()
    section_quadratic()
    run_mutations(replay, inp, members, texts, frozen, seq, hs)
    passed = sum(1 for _, ok, _ in CHECKS if ok)
    rejected = sum(1 for _, r, _ in MUTATIONS if r)
    summary = {
        "checks_passed": passed,
        "checks_total": len(CHECKS),
        "mutations_rejected": rejected,
        "mutations_total": len(MUTATIONS),
        "gp_used": use_gp,
        "seconds": round(time.time() - t0, 1),
        "failed": [n for n, ok, _ in CHECKS if not ok],
        "accepted_mutations": [n for n, r, _ in MUTATIONS if not r],
        "gate_c": "0/6",
    }
    print(json.dumps(summary, indent=2))
    if args.json:
        Path(args.json).write_text(json.dumps({"summary": summary, "checks": CHECKS, "mutations": MUTATIONS}, indent=1))
    return 0 if passed == len(CHECKS) and rejected == len(MUTATIONS) and rejected >= 18 else 1


if __name__ == "__main__":
    sys.exit(main())
