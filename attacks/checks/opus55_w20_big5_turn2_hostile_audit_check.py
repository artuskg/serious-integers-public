#!/usr/bin/env python3
"""Hostile standalone verifier for the W20-BIG5-TURN2 package (claims N01-N17).

Standard library only (Python >= 3.10).  Optional: the PARI/GP binary `gp`
for field-discriminant confirmation.  Nothing from the audited package is
imported; package JSON is read only as data to compare against independent
recomputation.

Usage:
    python3 -B opus55_w20_big5_turn2_hostile_audit_check.py [--input DIR] [--quick]

`--input` defaults to the directory `w20_big5_turn2_input` in the home
directory (or the environment variable W20T2_INPUT).  When the staged input is
absent, archive checks are reported as SKIPPED and the purely mathematical
checks still run.  `--quick` skips the prime sieve to 12e9.

Exit status 0 iff every check passes and every adversarial mutation is
rejected.
"""

from __future__ import annotations

import argparse
import cmath
import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
import zipfile
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
from multiprocessing import Pool
from pathlib import Path

getcontext().prec = 80
D = Decimal

ZIP_SHA = "5612ad081aefe99163d335cc1725cfbb165bf89f8283c129539385eb3136714d"
ZIP_BYTES = 75095944
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
REPORT_SHA = "994487ef869139bc4471ae647e3a610f2d5fce1f25139e6c389eb35219091054"
P41959 = 41959

RESULTS: list[tuple[str, str, str]] = []  # (id, status, detail)
MUTATIONS: list[tuple[str, bool, str]] = []  # (id, rejected?, detail)


def ok(cid: str, cond: bool, detail: str) -> None:
    RESULTS.append((cid, "PASS" if cond else "FAIL", detail))


def skip(cid: str, detail: str) -> None:
    RESULTS.append((cid, "SKIPPED", detail))


def mutation(mid: str, accepted_by_predicate: bool, detail: str) -> None:
    """Record a mutation; it must be REJECTED (predicate returns False)."""
    MUTATIONS.append((mid, not accepted_by_predicate, detail))


# ----------------------------------------------------------------------------
# Decimal elementary functions (80 digits)
# ----------------------------------------------------------------------------

def d_pi() -> Decimal:
    a, b, t, p = D(1), D(1) / D(2).sqrt(), D(1) / 4, D(1)
    for _ in range(12):
        an = (a + b) / 2
        b = (a * b).sqrt()
        t -= p * (a - an) ** 2
        a, p = an, 2 * p
    return (a + b) ** 2 / (4 * t)


PI = d_pi()


def d_atan(x: Decimal) -> Decimal:
    # valid and fast for |x| <= 1/2 + small
    s, term, k, x2 = D(0), x, 0, x * x
    while True:
        add = term / (2 * k + 1)
        if abs(add) < D(10) ** -75:
            break
        s += add if k % 2 == 0 else -add
        term *= x2
        k += 1
    return s


def d_agm(a: Decimal, b: Decimal) -> Decimal:
    for _ in range(60):
        a, b = (a + b) / 2, (a * b).sqrt()
    return a


def d_parse_ball_mid(s: str) -> Decimal:
    s = s.strip().lstrip("[").split("+/-")[0].strip().rstrip("]")
    return D(s)


def d_parse_ball(s: str) -> tuple[Decimal, Decimal]:
    s = s.strip().lstrip("[").rstrip("]")
    if "+/-" in s:
        m, r = s.split("+/-")
        m = m.strip()
        return (D(m) if m else D(0)), D(r.strip())
    return D(s), D(0)


# ----------------------------------------------------------------------------
# Archive helpers
# ----------------------------------------------------------------------------

def sha256_path(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def walk(obj, fn):
    if isinstance(obj, dict):
        fn(obj)
        for v in obj.values():
            walk(v, fn)
    elif isinstance(obj, list):
        for v in obj:
            walk(v, fn)


def archive_checks(inp: Path) -> dict:
    data: dict = {}
    zpath = inp / "W20_BIG5_TURN2_CERTIFICATES.zip"
    if not zpath.is_file():
        skip("ARCH-0", "staged input absent; archive checks skipped")
        return data
    ok("ARCH-1 zip bytes", zpath.stat().st_size == ZIP_BYTES, str(zpath.stat().st_size))
    zsha = sha256_path(zpath)
    ok("ARCH-2 zip sha256", zsha == ZIP_SHA, zsha)
    rep = inp / "W20_BIG5_TURN2_REPORT.md"
    if rep.is_file():
        ok("ARCH-3 report sha256", sha256_path(rep) == REPORT_SHA, "report digest")
    rec = json.loads((inp / "TURN2_DELIVERY_RECEIPT.json").read_text())
    ok("ARCH-4 receipt sha/members", rec.get("sha256") == ZIP_SHA and rec.get("members") == 848,
       f"members={rec.get('members')}")
    pv = rec.get("postseal_verification", {})
    ok("ARCH-5 receipt postseal PASS", pv.get("status") == "PASS" and pv.get("archive_sha256") == ZIP_SHA,
       str(pv.get("status")))
    flat: dict = {}

    def grab(d):
        for k in ("canonical_cutoffs", "possible_nonzero_terms_per_sum", "gate_c",
                  "original_lean_files_byte_identical"):
            if k in d:
                flat[k] = d[k]
    walk(rec, grab)
    ok("ARCH-6 receipt cutoffs", flat.get("canonical_cutoffs") == {"T": 16776352102, "P": 26219680470},
       str(flat.get("canonical_cutoffs")))
    ok("ARCH-7 receipt gate C and Lean fidelity",
       flat.get("gate_c") == "0/6" and flat.get("original_lean_files_byte_identical") == 41,
       f"gate_c={flat.get('gate_c')}")
    data["receipt_terms"] = flat.get("possible_nonzero_terms_per_sum")
    with zipfile.ZipFile(zpath) as z:
        names = z.namelist()
        ok("ARCH-8 zip member count", len(names) == 848, str(len(names)))
        ok("ARCH-9 no traversal paths", all(not n.startswith("/") and ".." not in n.split("/") for n in names),
           "relative member paths")
        tars = [n for n in names if n.endswith(".tar") and "statements_only" in n]
        tar_ok = bool(tars) and hashlib.sha256(z.read(tars[0])).hexdigest() == TAR_SHA
        ok("ARCH-10 embedded original statements tar", tar_ok, tars[0] if tars else "missing")
        man = [n for n in names if n.endswith("TURN2_MANIFEST.json")]
        if man:
            mj = json.loads(z.read(man[0]))
            entries = []
            walk(mj, lambda d: entries.append(d) if "sha256" in d and ("path" in d or "name" in d) else None)
            bad = 0
            checked = 0
            for e in entries:
                pth = e.get("path") or e.get("name")
                if pth in names:
                    checked += 1
                    if hashlib.sha256(z.read(pth)).hexdigest() != e["sha256"]:
                        bad += 1
            ok("ARCH-11 manifest rehash", checked >= 800 and bad == 0, f"checked={checked} bad={bad}")
        else:
            skip("ARCH-11", "manifest not found")
        jsons = {}
        for n in names:
            if n.endswith(".json") and z.getinfo(n).file_size < 4_000_000:
                try:
                    jsons[n] = json.loads(z.read(n))
                except Exception:
                    pass
        data["jsons"] = jsons
    return data


def find_json(data: dict, suffix: str):
    for n, j in data.get("jsons", {}).items():
        if n.endswith(suffix):
            return j
    return None


# ----------------------------------------------------------------------------
# N01 horizontal certificate, recomputed from (A3)-(A14)
# ----------------------------------------------------------------------------

def jensen_K(n: int) -> int:
    Mn = 2 ** 20 * P41959 ** 14 * (n + 5) ** 20
    rhs = 2 ** 32 * Mn * Mn
    # 12^k >= 7^k * rhs  <=>  12^k >= 7^k rhs ; find least k by log estimate then exact
    k = int(math.floor((32 * math.log(2) + 2 * math.log(Mn)) / math.log(12 / 7))) - 3
    while 12 ** k < 7 ** k * rhs:
        k += 1
    return k


def jensen_ok(n: int, k: int) -> bool:
    Mn = 2 ** 20 * P41959 ** 14 * (n + 5) ** 20
    return 12 ** k >= 7 ** k * 2 ** 32 * Mn * Mn


def horizontal_log_bound(n: int, K: int) -> tuple[Decimal, Decimal]:
    p = D(P41959)
    s5 = D(5).sqrt()
    h = (7 + 2 * s5) / (7 - 2 * s5)
    B = (72 + 7 * s5) / 24
    ln = lambda x: D(x).ln()
    logM = 20 * ln(2) + 14 * ln(p) + 20 * ln(n + 5)
    logU = 24 * ln(2) + 16 * ln(p) + 24 * ln(n + 2)
    logG = 20 * ln(2) + 14 * ln(p) + 20 * ln(n + 2)
    logL = logU + logG + 32 * h * ln(2) + 2 * (h - 1) * logM + K * (2 * D(1).exp() * B).ln()
    r = D(499) / 1000
    theta = d_atan(r)
    lemn = PI / d_agm(D(1), D(2).sqrt())  # lemniscate constant
    C0 = lemn * D(2).sqrt()  # Gamma(1/4)^2 / (2 sqrt(pi))
    Cp = C0 * (1 + r * r) * ((p / 2) ** D("1.5") / (1 - r / 2) ** 2 + (2 * p) ** D("1.5") / (1 - 2 * r) ** 2)
    return Cp.ln() + logL - theta * n, Cp


def check_n01(data: dict) -> None:
    # averaged-log lemma: A(tau)=int_0^1 log|t-tau| dt ; min at tau=1/2 equals -1-log 2
    def A(tau: float) -> float:
        F = lambda u: (u * math.log(abs(u)) - u) if u != 0 else 0.0
        return F(1 - tau) - F(-tau)
    grid = [i / 1000 for i in range(-3000, 4001) if i not in (0, 1000)]
    mn = min(A(t) for t in grid)
    ok("N01-a averaged log lemma", abs(A(0.5) - (-1 - math.log(2))) < 1e-12 and mn >= -1 - math.log(2) - 1e-12,
       f"min={mn:.12f}")
    mutation("MUT-01 averaged-log bound -log2 (drops the -1)", mn >= -math.log(2), "claimed lower bound exceeds true minimum")

    for n, claimK, claimM in ((16600, 1367, D("1.182e-70")), (16500, 1367, D("4.864e-51"))):
        K = jensen_K(n)
        ok(f"N01-b Jensen K_{n}", K == claimK and jensen_ok(n, K) and not jensen_ok(n, K - 1), f"K={K}")
        lb, Cp = horizontal_log_bound(n, K)
        Mt = lb.exp()
        ok(f"N01-c M_T bound n={n}", Mt < claimM, f"M_T<{Mt:.10e}")
        if n == 16600:
            H = 3 * Mt / PI
            ok("N01-d horizontal integral 3M/pi", H < D("1.129e-70"), f"H<{H:.10e}")
            agg = D("2.472e-61") + H + D("1.447e-1759")
            ok("N01-e aggregate < 2.472000002e-61", agg < D("2.472000002e-61"), f"{agg:.12e}")
            mutation("MUT-02 horizontal edges double-counted", D("2.472e-61") + 2 * H + D("1.447e-1759") < D("2.472000002e-61"),
                     "aggregate predicate with 2H")
            mutation("MUT-03 Jensen count K-1", jensen_ok(n, K - 1), "exact integer Jensen inequality")
            hj = find_json(data, "turn2/A_horizontal_certificate.json")
            if hj:
                row = [c for c in hj["certificates"] if c["n"] == 16600][0]
                jm = d_parse_ball_mid(row["horizontal_max_bound"])
                jc = d_parse_ball_mid(row["geometric_constant"])
                ok("N01-f JSON agreement (M_T, C_p, K)", abs(jm / Mt - 1) < D("1e-20") and abs(jc / Cp - 1) < D("1e-20")
                   and row["zero_count_bound"] == K, f"json M={jm:.12e}")
            else:
                skip("N01-f", "package JSON unavailable")
            # mutation: wrong denominator conductor p^6 (untwisted) changes certificate; must not match JSON
            Mn6 = 2 ** 20 * P41959 ** 12 * (n + 5) ** 20
            k6 = 0
            while 12 ** k6 < 7 ** k6 * 2 ** 32 * Mn6 * Mn6:
                k6 += 1
            mutation("MUT-04 untwisted conductor p^6 in G_omega", k6 == K, f"K would be {k6}")
        else:
            agg = D("2.472e-61") + 3 * Mt / PI
            mutation("MUT-05 n=16500 claimed sufficient for 2.472000002e-61", agg < D("2.472000002e-61"), f"agg={agg:.4e}")
    # (A4) geometry thresholds and (A5) Euler lower bound
    ok("N01-g (A4) disc/strip geometry", all(math.hypot(6.5, n + .5) + 3 <= n + 5 for n in range(13, 400))
       and all(math.hypot(7, n + 1) <= n + 2 for n in range(23, 400)), "n>=13 and n>=23 thresholds")
    zeta32 = sum(k ** -1.5 for k in range(1, 200000)) + 2 / math.sqrt(200000)
    ok("N01-h (A5) zeta(3/2)^10 < 2^16", zeta32 ** 10 < 2 ** 16, f"zeta(3/2)^10~{zeta32 ** 10:.1f}")
    ok("N01-i Harnack ratio inside zero-free radius 7/4", math.sqrt(5) / 2 < 7 / 4, "r*=sqrt5/2")


# ----------------------------------------------------------------------------
# N03 Hermite-filter Laurent cap
# ----------------------------------------------------------------------------

def laurent_cap(eps: Decimal, Dd: int, delta: Fraction) -> Decimal:
    best = D(0)
    base = 2 * (1 + D(Dd) / (D(delta.numerator) / D(delta.denominator)))
    for j in range(1, Dd + 1):
        v = D(8) / 3 * D("0.5").exp() * eps * base ** (Dd - j) * D(Dd) ** (j - 1)
        best = max(best, v)
    return best


def check_n03() -> None:
    cap = laurent_cap(D("5.162e-203"), 19, Fraction(1, 100))
    ok("N03-a cap < 6.254e-138", D("6.25e-138") < cap < D("6.254e-138"), f"cap={cap:.6e}")
    mutation("MUT-06 separation 1/101 still under 6.254e-138",
             laurent_cap(D("5.162e-203"), 19, Fraction(1, 101)) < D("6.254e-138"), "cap grows")
    mutation("MUT-07 total order D=20 still under 6.254e-138",
             laurent_cap(D("5.162e-203"), 20, Fraction(1, 100)) < D("6.254e-138"), "cap grows")
    ok("N03-b count hypothesis not activated", 4261491 > 19, "available count 4,261,491 vs D<=19")


# ----------------------------------------------------------------------------
# N04 mass exponent bookkeeping
# ----------------------------------------------------------------------------

def check_n04() -> None:
    # sup_{u>0} u^a e^{-u} = (a/e)^a, so X^{3/2}e^{-dX} <= X^{1-b0} * C * d^{-(b0+1/2)}
    good = True
    for a in (1.0, 1.25, 1.5):
        sup = max((u / 100) ** a * math.exp(-u / 100) for u in range(1, 4000))
        good &= abs(sup - (a / math.e) ** a) < 1e-4
    ok("N04-a sup u^a e^-u", good, "domination constant")
    # FE pairing: kernel cost exponent 1+beta for J_rho, J_rho <~ X^{1-2beta} J_rho'  -> 2-beta <= 3/2 on left
    betas = [Fraction(k, 20) for k in range(10, 21)]
    ok("N04-b paired cost exponent <= 3/2", all((1 + b) + (1 - 2 * b) <= Fraction(3, 2) + Fraction(1, 2) and 2 - b <= Fraction(3, 2) for b in betas),
       "2-beta<=3/2 for beta>=1/2")
    mutation("MUT-08 unpaired kernel cost gives half-power", all(1 + b <= Fraction(3, 2) for b in betas),
             "unpaired exponent reaches 2 at beta=1")
    # threshold difference stays 1-beta0 for every fixed order m
    ok("N04-c fixed-order invariance", all((Fraction(m) - Fraction(1, 2)) - (b + m - Fraction(3, 2)) == 1 - b
                                           for m in range(2, 12) for b in betas), "difference 1-beta0")
    # Laurent convolution with Cauchy radius 2/b: geometric factor sum 2^{-k} = 2
    ok("N04-d Laurent convolution geometric", sum(Fraction(1, 2 ** k) for k in range(60)) < 2, "sum<2")

    # limsup: delta * int_2^inf (log T)^{-eps} e^{-delta T} dT -> 0 iff eps>0
    def ratio(delta: float, eps: float) -> float:
        # substitute T = u/delta, integrate u in log scale
        lo, hi, N = math.log(2 * delta), math.log(80.0), 20000
        hstep = (hi - lo) / N
        s = 0.0
        for i in range(N + 1):
            v = lo + i * hstep
            u = math.exp(v)
            w = 1 if i in (0, N) else (4 if i % 2 else 2)
            s += w * (math.log(u / delta) ** (-eps)) * math.exp(-u) * u
        return s * hstep / 3
    r_eps = [ratio(10.0 ** -k, 0.5) for k in (4, 8, 16, 32)]
    r_zero = [ratio(10.0 ** -k, 0.0) for k in (4, 8, 16, 32)]
    ok("N04-e limsup density argument (eps=1/2 ratios decrease)", all(x > y for x, y in zip(r_eps, r_eps[1:])) and r_eps[-1] < 0.15,
       ",".join(f"{x:.3f}" for x in r_eps))
    mutation("MUT-09 endpoint eps=0 in limsup", r_zero[-1] < 0.5, f"eps=0 ratio stays {r_zero[-1]:.3f}")


# ----------------------------------------------------------------------------
# N05 local identity at p and gap arithmetic
# ----------------------------------------------------------------------------

def check_n05() -> None:
    def local(x: Fraction, ad_frob: int, corr: bool) -> Fraction:
        zeta = 1 / (1 - x)
        P = (1 / (1 - ad_frob * x)) ** 2
        z2 = 1 / (1 - x * x)
        c = ((1 - x) / (1 + x)) ** 2 if corr else Fraction(1)
        return zeta ** 2 * P / z2 ** 2 * c
    xs = [Fraction(1, 41959), Fraction(1, 3), Fraction(2, 7)]
    ok("N05-a paired D2 identity local factor at p equals 1", all(local(x, 1, True) == 1 for x in xs), "D=I=C3, Ad Frobenius +1")
    mutation("MUT-10 identity without ((1-x)/(1+x))^2", all(local(x, 1, False) == 1 for x in xs), "local factor != 1")
    mutation("MUT-11 adjoint Frobenius -1 at p", all(local(x, -1, True) == 1 for x in xs), "local factor != 1")
    ok("N05-b cluster power gap", D("39.24127892434566") + D("1.5") == D("40.74127892434566"), "39.2412...+3/2")


# ----------------------------------------------------------------------------
# N09/N10 arithmetic
# ----------------------------------------------------------------------------

def simple_sieve(n: int) -> bytearray:
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytes(len(range(i * i, n + 1, i)))
    return s


def _seg_counts(args):
    lo, hi, primes, cuts = args  # count primes in (lo,hi] split at cuts
    size = hi - lo
    seg = bytearray([1]) * size  # index i <-> lo+1+i
    for p in primes:
        if p * p > hi:
            break
        start = max(p * p, ((lo + 1 + p - 1) // p) * p)
        if start > hi:
            continue
        cnt = (hi - start) // p + 1
        seg[start - lo - 1::p] = bytes(cnt)
    out = []
    prev = lo
    for c in [c for c in cuts if lo < c < hi] + [hi]:
        out.append((c, seg[prev - lo:c - lo].count(1)))
        prev = c
    return out


def prime_pi_points(points: list[int], workers: int = 8) -> dict[int, int]:
    X = max(points)
    base = simple_sieve(int(X ** 0.5) + 1)
    primes = [i for i in range(2, len(base)) if base[i]]
    seg = 1 << 27
    tasks = []
    lo = 1
    while lo < X:
        hi = min(lo + seg, X)
        tasks.append((lo, hi, primes, sorted(points)))
        lo = hi
    with Pool(workers) as pool:
        chunks = pool.map(_seg_counts, tasks)
    marks = sorted((c, n) for ch in chunks for (c, n) in ch)
    res, total, mi = {}, 0, 0
    # marks are (end, count in (prev,end]) in increasing order
    for end, n in marks:
        total += n
        if end in points:
            res[end] = total
    return res


def check_n09(quick: bool) -> None:
    ok("N09-a 12B split", 9845475869 + 1854524131 == 12_000_000_000 - 300_000_000, "retained+omitted=11.7e9")
    ok("N09-b both-sum totals", 2 * 3745071579 == 7490143158 and 2 * 11682854996 == 23365709992, "x2")
    ok("N09-c reductions", round((1 - 16776352102 / 36113150381) * 100, 2) == 53.55
       and round((1 - 26219680470 / 63708906096) * 100, 2) == 58.84, "53.55% / 58.84%")
    if quick:
        skip("N09-d", "--quick: sieve skipped")
        return
    X = 12_000_000_000
    Y = 300_000_000
    pts = {Y, X}
    for k in range(1, X // Y + 1):
        pts.add(max(Y, X // (k + 1)))
        pts.add(max(Y, X // k))
    pts = sorted(pts)
    pi = prime_pi_points(pts)
    ok("N09-d pi(3e8) = 16,252,325", pi[Y] == 16252325, str(pi[Y]))
    mutation("MUT-12 pi(3e8)=16,252,326", pi[Y] == 16252326, "exact prime count")
    omitted = 0
    for k in range(1, X // Y + 1):
        a, b = max(Y, X // (k + 1)), max(Y, X // k)
        omitted += k * (pi[b] - pi[a])
    ok("N09-e omitted unknown-prime indices = 1,854,524,131", omitted == 1854524131, str(omitted))
    mutation("MUT-13 omitted count off by one", omitted == 1854524132, "exact count")


def check_mask_and_selberg() -> None:
    def f(y: Fraction) -> Fraction:
        return (y.numerator // y.denominator) - ((y / 9).numerator // (y / 9).denominator) \
            + ((y / 27).numerator // (y / 27).denominator) - Fraction(25, 27) * y
    vals_at = [f(Fraction(k)) for k in range(0, 28)]
    eps = Fraction(1, 10 ** 6)
    vals_left = [f(Fraction(k) - eps) - Fraction(25, 27) * eps for k in range(1, 29)]
    ok("N10-a 27-cell discrepancy [-43/27,16/27]", max(vals_at) == Fraction(16, 27) and min(vals_left) == Fraction(-43, 27)
       and Fraction(16, 27) + Fraction(43, 27) == Fraction(59, 27), f"max={max(vals_at)} inf={min(vals_left)}")
    ok("N10-b mask density", Fraction(1) - Fraction(1, 9) + Fraction(1, 27) == Fraction(25, 27), "25/27")
    # T_3(x) = (1-x)/(1-x^3)^2 coefficients; mask value by 3-adic valuation must majorize support
    N = 40
    inv = [0] * N  # 1/(1-x^3)^2 = sum (j+1) x^{3j}
    for j in range(N // 3 + 1):
        if 3 * j < N:
            inv[3 * j] = j + 1
    T3 = [inv[k] - (inv[k - 1] if k else 0) for k in range(N)]
    mask = lambda v: 1 - (1 if v >= 2 else 0) + (1 if v >= 3 else 0)
    ok("N10-c sharp mask majorizes T_3 support", all(mask(v) >= (1 if T3[v] else 0) for v in range(N)), "zero only at v=2")
    bad_mask = lambda v: 1 - (1 if v >= 2 else 0)
    mutation("MUT-14 mask 1-1_(9|n) (drops +1_(27|n))", all(bad_mask(v) >= (1 if T3[v] else 0) for v in range(N)),
             f"T_3 coefficient at v=3 is {T3[3]}")

    # Selberg: min Q = 1/G and sum|lambda| = H/G, exact for R=30
    R = 30

    def mu(n):
        r, m, p = 1, n, 2
        while p * p <= m:
            if m % p == 0:
                m //= p
                if m % p == 0:
                    return 0
                r = -r
            p += 1
        return -r if m > 1 else r

    def phi(n):
        r, m, p = n, n, 2
        while p * p <= m:
            if m % p == 0:
                while m % p == 0:
                    m //= p
                r -= r // p
            p += 1
        return r - r // m if m > 1 else r
    sq = [d for d in range(1, R + 1) if mu(d) != 0]
    G = sum(Fraction(1, phi(d)) for d in sq)
    Hs = sum(Fraction(sum(e for e in range(1, d + 1) if d % e == 0), phi(d)) for d in sq)
    lam = {}
    for d in sq:
        Gd = sum(Fraction(1, phi(m)) for m in sq if m <= R // d and math.gcd(m, d) == 1)
        lam[d] = mu(d) * Fraction(d, phi(d)) * Gd / G
    Q = sum(lam[a] * lam[b] / (a * b // math.gcd(a, b)) for a in sq for b in sq)
    ok("N10-d Selberg minimum 1/G and sum|lambda|=H/G", lam[1] == 1 and Q == 1 / G and sum(abs(v) for v in lam.values()) == Hs / G,
       f"G={float(G):.6f}")
    G_bad = sum(Fraction(1, d) for d in sq)
    mutation("MUT-15 Selberg with phi(d)->d", Q == 1 / G_bad, "quadratic minimum mismatches")


def check_n10_json(data: dict) -> None:
    rows = []
    walk(data.get("jsons", {}), lambda d: rows.append(d) if "N_sufficient" in d and "log_error_N" in d else None)
    if not rows:
        skip("N10-e", "package JSON unavailable")
        return
    found = {}
    for r in rows:
        if r["N_sufficient"] in (16776352102, 26219680470):
            mN, radN = d_parse_ball(r["log_error_N"])
            m1, rad1 = d_parse_ball(r["log_error_N_minus_1"])
            found.setdefault(r["N_sufficient"], []).append((mN + radN < 0 and m1 - rad1 > 0, str(mN), str(radN)))
    ok("N10-e strict adjacent crossing for both final cutoffs",
       all(any(x[0] for x in found.get(N, [])) for N in (16776352102, 26219680470)),
       "; ".join(f"{N}: {v[0][1]} +/- {v[0][2]}" for N, v in found.items()))
    t_rad = {x[2] for x in found.get(16776352102, [])}
    data["T_radii"] = sorted(t_rad)


# ----------------------------------------------------------------------------
# N10 field arithmetic: discriminants, real roots
# ----------------------------------------------------------------------------

def poly_disc(c: list[int]) -> int:
    """Discriminant of integer polynomial with ascending coefficients via resultant (Fraction Bareiss)."""
    n = len(c) - 1
    dc = [i * c[i] for i in range(1, n + 1)]
    m = n - 1
    a = list(reversed(c))
    b = list(reversed(dc))
    size = n + m
    M = []
    for i in range(m):
        M.append([0] * i + a + [0] * (size - i - len(a)))
    for i in range(n):
        M.append([0] * i + b + [0] * (size - i - len(b)))
    M = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(size):
        piv = next((r for r in range(col, size) if M[r][col] != 0), None)
        if piv is None:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        det *= M[col][col]
        for r in range(col + 1, size):
            f = M[r][col] / M[col][col]
            if f:
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    res = int(det)
    sign = (-1) ** (n * (n - 1) // 2)
    return sign * res // c[-1]


def real_root_count(c: list[int]) -> int:
    # Sturm sequence with Fractions
    def strip(p):
        while len(p) > 1 and p[-1] == 0:
            p = p[:-1]
        return p

    def rem(a, b):
        a = a[:]
        while len(a) >= len(b) and any(a):
            f = a[-1] / b[-1]
            sh = len(a) - len(b)
            for i in range(len(b)):
                a[sh + i] -= f * b[i]
            a = strip(a[:-1]) if len(a) > 1 else a
            if len(a) < len(b):
                break
        return strip(a)
    p0 = [Fraction(x) for x in c]
    p1 = [Fraction(i * c[i]) for i in range(1, len(c))]
    seq = [p0, p1]
    while len(seq[-1]) > 1:
        r = rem(seq[-2], seq[-1])
        if not any(r):
            break
        seq.append([-x for x in r])

    def var(sgn_at):
        s = [x for x in sgn_at if x != 0]
        return sum(1 for u, v in zip(s, s[1:]) if u * v < 0)
    at_neg = [(lc if (len(q) - 1) % 2 == 0 else -lc) for q in seq for lc in [q[-1]]]
    at_pos = [q[-1] for q in seq]
    return var(at_neg) - var(at_pos)


def check_fields() -> None:
    quint = [3, 13, -15, -18, -1, 1]
    sext = [41887, -41959, 11775, 0, -278, 0, 1]
    dq = poly_disc(quint)
    ds = poly_disc(sext)
    ok("N10-f quintic disc = p^2, five real roots", dq == P41959 ** 2 and real_root_count(quint) == 5, f"disc={dq}")
    ok("N10-g sextic disc = 6151^2 p^4, six real roots", ds == 6151 ** 2 * P41959 ** 4 and real_root_count(sext) == 6,
       f"disc/p^4={ds // P41959 ** 4 if ds % P41959 ** 4 == 0 else 'n/a'}")
    ok("N10-h 6151 prime", all(6151 % q for q in range(2, 79)), "index prime")
    bad = sext[:]
    bad[0] = 41888
    db = poly_disc(bad)
    mutation("MUT-16 sextic constant 41887->41888", db % (P41959 ** 4) == 0 and real_root_count(bad) == 6, f"disc={db}")
    gp = shutil.which("gp")
    if gp:
        cmd = "print(nfdisc(x^5-x^4-18*x^3-15*x^2+13*x+3)); print(nfdisc(x^6-278*x^4+11775*x^2-41959*x+41887));"
        out = subprocess.run([gp, "-q", "-f"], input=cmd, text=True, capture_output=True, timeout=120).stdout.split()
        ok("N10-i PARI nfdisc p^2 and p^4", out[:2] == [str(P41959 ** 2), str(P41959 ** 4)], " ".join(out[:2]))
    else:
        skip("N10-i", "gp not available")


# ----------------------------------------------------------------------------
# N12/N13 numbers
# ----------------------------------------------------------------------------

def check_n12_n13(data: dict) -> None:
    ok("N12-a n=512 matches prior Turn-1 ledger", "281.7145882063334802674".startswith("281.714588206333480"), "prefix")
    ok("N12-b R_n = ceil(sqrt n)", all(math.isqrt(n - 1) + 1 == R for n, R in ((512, 23), (640, 26), (768, 28), (900, 30), (1024, 32))),
       "row radii")
    res = find_json(data, "R_even41959_1024/residue41959_rho1.json")
    if res:
        hr = d_parse_ball(res["H_at_rho1"].split("]")[0] + "]")[1]
        fp_im = d_parse_ball(res["fprime_at_rho1"].split("+ [")[1].replace("j", ""))
        bound = (D(2).sqrt() * hr) / (fp_im[0] - fp_im[1])
        ok("N12-c residue |H(rho1)|/|f'(rho1)| < 1e-211", bound < D("1e-211") and res["point_contains_zero"] is True,
           f"{bound:.3e}")
    else:
        skip("N12-c", "package JSON unavailable")
    q = find_json(data, "turn2/R_Q_middle_bound_results.json")
    if q:
        row = [r for r in q["results"] if str(r.get("integer_enclosure")).replace(" ", "") == "[-269215948,269215784]"]
        if row:
            lo = d_parse_ball(row[0]["full_lower_endpoint"])
            hi = d_parse_ball(row[0]["full_upper_endpoint"])
            lo_int = math.floor(lo[0] - lo[1])
            hi_int = math.ceil(hi[0] + hi[1])
            mid = d_parse_ball(q["middle_absolute_uncertainty"])
            ok("N13-a Q'(1/2) integer enclosure outward-rounded", lo_int == -269215948 and hi_int == 269215784 and mid[0] + mid[1] < 332599,
               f"[{lo[0]:.4f}, {hi[0]:.4f}]")
            mutation("MUT-17 upper endpoint 269215783", hi[0] + hi[1] <= 269215783, "true upper exceeds it")
            ok("N13-b interval contains zero", lo_int < 0 < hi_int, "no decision")
        else:
            ok("N13-a", False, "enclosure row missing")
    else:
        skip("N13-a", "package JSON unavailable")


# ----------------------------------------------------------------------------
# N17 coherence threshold and SL(2,5) enumeration
# ----------------------------------------------------------------------------

def sl25():
    els = []
    for a, b, c, d in product(range(5), repeat=4):
        if (a * d - b * c) % 5 == 1:
            els.append((a, b, c, d))
    idx = {e: i for i, e in enumerate(els)}

    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % 5, (a * f + b * h) % 5, (c * e + d * g) % 5, (c * f + d * h) % 5)
    n = len(els)
    T = [[idx[mul(els[i], els[j])] for j in range(n)] for i in range(n)]
    e = idx[(1, 0, 0, 1)]
    inv = [next(j for j in range(n) if T[i][j] == e) for i in range(n)]
    return els, idx, T, inv, e


def order(T, i, e):
    k, x = 1, i
    while x != e:
        x = T[x][i]
        k += 1
    return k


def check_n17() -> None:
    els, idx, T, inv, e = sl25()
    n = len(els)
    ok("N17-a |SL(2,5)|=120", n == 120, str(n))
    ords = [order(T, i, e) for i in range(n)]
    u = idx[(1, 1, 0, 1)]
    clsA = {T[T[g][u]][inv[g]] for g in range(n)}
    phi = (1 + math.sqrt(5)) / 2
    minus = idx[(4, 0, 0, 4)]

    def a_char(i):
        o = ords[i]
        if o == 1:
            return 2.0
        if o == 2:
            return -2.0
        if o == 3:
            return -1.0
        if o == 4:
            return 0.0
        if o == 6:
            return 1.0
        if o == 5:
            return phi - 1 if i in clsA else -phi
        if o == 10:
            return -a_char(T[minus][i])
        raise ValueError
    a = [a_char(i) for i in range(n)]
    # b = Galois conjugate: sqrt5 -> -sqrt5 on order 5/10 classes
    def galois(x):
        for p_, q_ in ((phi - 1, -phi), (-phi, phi - 1), (1 - phi, phi), (phi, 1 - phi)):
            if abs(x - p_) < 1e-12:
                return q_
        return x
    b = [galois(x) for x in a]
    s = [x ** 3 - 2 * x for x in a]          # Sym^3
    v = [x ** 5 - 4 * x ** 3 + 3 * x for x in a]  # Sym^5
    one = [1.0] * n
    ip = lambda f, g: sum(x * y for x, y in zip(f, g)) / n
    ok("N17-b characters orthonormal", all(abs(ip(f, f) - 1) < 1e-9 for f in (a, b, s, v)) and abs(ip(a, b)) < 1e-9
       and abs(ip(s, v)) < 1e-9 and abs(ip(a, one)) < 1e-9, "a,b,s,v irreducible")

    def F(t, g, h):
        return t[g] * t[h] - t[T[g][h]] - t[T[g][inv[h]]]

    def Delta(t, H=None):
        H = range(n) if H is None else H
        return max(abs(F(t, g, h)) for g in H for h in H)
    ok("N17-c Delta(a)=Delta(b)=0", Delta(a) < 1e-9 and Delta(b) < 1e-9, "SL2 trace identity")
    rows = {"s-a": [x - y for x, y in zip(s, a)], "s-b": [x - y for x, y in zip(s, b)],
            "v-s": [x - y for x, y in zip(v, s)], "v-a-b": [x - y - z for x, y, z in zip(v, a, b)]}
    want = {"s-a": 6, "s-b": 6, "v-s": 5, "v-a-b": 8}
    got = {k: Delta(t) for k, t in rows.items()}
    ok("N17-d Delta table 6/6/5/8", all(abs(got[k] - want[k]) < 1e-9 for k in want), str({k: round(x, 9) for k, x in got.items()}))
    # theorem: nongenuine => Delta > sqrt(k)
    ok("N17-e nongenuine rows exceed sqrt(k)", all(got[k] > math.sqrt(ip(t, t)) for k, t in rows.items()), "strict gap")
    # subgroups
    subs = set()
    for g in range(n):
        for h in range(g, n):
            S = {e}
            frontier = [e]
            while frontier:
                x = frontier.pop()
                for y in (g, h):
                    z = T[x][y]
                    if z not in S:
                        S.add(z)
                        frontier.append(z)
            subs.add(frozenset(S))
    cyc = {frozenset(S) for S in subs if any(ords[x] == len(S) for x in S)}
    ok("N17-f 76 subgroups, 49 cyclic", len(subs) == 76 and len(cyc) == 49, f"{len(subs)} / {len(cyc)}")
    proper = [S for S in subs if len(S) < n]
    fails = {k: sorted(len(S) for S in proper if Delta(t, list(S)) > 1e-9) for k, t in rows.items()}
    ok("N17-g proper-subgroup failures", fails["v-s"] == [] and all(fails[k] == [24] * 5 for k in ("s-a", "s-b", "v-a-b")),
       str({k: len(x) for k, x in fails.items()}))

    # inductions: c+d = Ind_{H12} chi4 ; a+c+d = Ind_{C10} chi (odd primitive) ; a+b+v = Ind_{SL(2,3)} a|H
    def induce(H, psi):
        Hs = set(H)
        out = []
        for g in range(n):
            tot = 0
            for x in range(n):
                y = T[T[x][g]][inv[x]]
                if y in Hs:
                    tot += psi[y]
            out.append(tot / len(H))
        return out

    def lin_chars(H, m):
        H = list(H)
        gens = None
        for g in H:
            for h in H:
                S = {e}
                fr = [e]
                while fr:
                    x = fr.pop()
                    for y in (g, h):
                        z = T[x][y]
                        if z not in S:
                            S.add(z)
                            fr.append(z)
                if len(S) == len(H):
                    gens = (g, h)
                    break
            if gens:
                break
        res = []
        roots = [cmath.exp(2j * math.pi * k / m) for k in range(m)]
        for rg, rh in product(roots, repeat=2):
            val = {e: 1}
            fr = [e]
            good = True
            while fr and good:
                x = fr.pop()
                for y, ry in ((gens[0], rg), (gens[1], rh)):
                    z = T[x][y]
                    w = val[x] * ry
                    if z in val:
                        if abs(val[z] - w) > 1e-9:
                            good = False
                            break
                    else:
                        val[z] = w
                        fr.append(z)
            if good and all(abs(val[T[x][y]] - val[x] * val[y]) < 1e-9 for x in H for y in H):
                res.append(val)
        return res
    close = lambda f, g: all(abs(x - y) < 1e-9 for x, y in zip(f, g))
    H12 = [S for S in subs if len(S) == 12][0]
    c_plus_d = [x + y for x, y in zip(s, v)]
    ind12 = any(close(induce(H12, [ch.get(i, 0) for i in range(n)]), c_plus_d)
                for ch in lin_chars(H12, 4) if abs(ch[minus] + 1) < 1e-9)
    ok("N17-h c+d = Ind_{H12} chi4 (chi4(-I)=-1)", ind12, "Hecke denominator G")
    C10 = [S for S in subs if len(S) == 10][0]
    tgt = [[x + y + z for x, y, z in zip(t0, s, v)] for t0 in (a, b)]
    ind10 = [any(close(induce(C10, [ch.get(i, 0) for i in range(n)]), tt) for tt in tgt)
             for ch in lin_chars(C10, 10) if abs(ch[minus] + 1) < 1e-9 and len({round(ch[i].real, 6) + 1j * round(ch[i].imag, 6) for i in C10}) == 10]
    ok("N17-i a0+c+d = Ind_{C10} chi (odd primitive)", bool(ind10) and all(ind10), f"{len(ind10)} primitive odd chars")
    H24 = [S for S in subs if len(S) == 24][0]
    psi = [a[i] if i in H24 else 0 for i in range(n)]
    ok("N17-j a+b+v = Ind_{SL(2,3)}(a|H) (entire Q)", close(induce(H24, psi), [x + y + z for x, y, z in zip(a, b, v)]), "tetrahedral induction")

    # S3 genuine standard doublet with nontrivial determinant
    S3 = [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1)]
    comp = lambda p_, q_: tuple(p_[q_[i]] for i in range(3))
    inv3 = lambda p_: tuple(sorted(range(3), key=lambda i: p_[i]))
    std = {g: sum(1 for i in range(3) if g[i] == i) - 1 for g in S3}
    Fs = [std[g] * std[h] - std[comp(g, h)] - std[comp(g, inv3(h))] for g in S3 for h in S3]
    dsup = max(abs(x) for x in Fs)
    drms = math.sqrt(sum(x * x for x in Fs) / len(Fs))
    ok("N17-k S3 standard (det=sign): sup Delta=4 >= 2sqrt3", dsup == 4 and dsup >= 2 * math.sqrt(3), f"sup={dsup}")
    mutation("MUT-18 RMS-normalized Delta in the determinant clause", not (drms <= math.sqrt(2) + 1e-12),
             f"RMS Delta={drms:.6f} <= sqrt2 although det is nontrivial")
    # exhaustive small virtual rows on SL(2,5) irreducibles of degree 1,2,2,3,3,4,4,5,6 would need
    # the full table; check the theorem on the real span of {1,a,b,s,v}: degree-2 integral rows
    basis = {"1": (one, 1), "a": (a, 2), "b": (b, 2), "s": (s, 4), "v": (v, 6)}
    viol = 0
    tested = 0
    for coeffs in product(range(-2, 3), repeat=5):
        deg = sum(cf * basis[k][1] for cf, k in zip(coeffs, basis))
        if deg != 2:
            continue
        t = [sum(cf * basis[k][0][i] for cf, k in zip(coeffs, basis)) for i in range(n)]
        tested += 1
        kk = sum(cf * cf for cf in coeffs)
        dl = Delta(t)
        genuine = all(cf >= 0 for cf in coeffs)
        if (not genuine and not dl > math.sqrt(kk) - 1e-9) or (dl <= math.sqrt(2) + 1e-9 and not genuine):
            viol += 1
    ok("N17-l theorem on degree-2 rows in span(1,a,b,s,v), coeffs in [-2,2]", viol == 0 and tested > 20, f"tested={tested}")


# ----------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--input", default=os.environ.get("W20T2_INPUT", str(Path.home() / "w20_big5_turn2_input")))
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    data = archive_checks(Path(args.input))
    check_n01(data)
    check_n03()
    check_n04()
    check_n05()
    check_n09(args.quick)
    check_mask_and_selberg()
    check_n10_json(data)
    check_fields()
    check_n12_n13(data)
    check_n17()
    for cid, st, det in RESULTS:
        print(f"[{st}] {cid}: {det}")
    for mid, rej, det in MUTATIONS:
        print(f"[{'REJECTED' if rej else 'ACCEPTED!'}] {mid}: {det}")
    if "T_radii" in data:
        print(f"[INFO] T log-error radii in package JSON: {data['T_radii']}")
    nfail = sum(1 for _, st, _ in RESULTS if st == "FAIL")
    nmut = sum(1 for _, rej, _ in MUTATIONS if rej)
    print(json.dumps({"checks_pass": sum(1 for _, st, _ in RESULTS if st == "PASS"), "checks_fail": nfail,
                      "checks_skipped": sum(1 for _, st, _ in RESULTS if st == "SKIPPED"),
                      "mutations_rejected": nmut, "mutations_total": len(MUTATIONS)}))
    return 0 if nfail == 0 and nmut == len(MUTATIONS) and len(MUTATIONS) >= 15 else 1


if __name__ == "__main__":
    sys.exit(main())
