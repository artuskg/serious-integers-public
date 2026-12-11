#!/usr/bin/env python3
"""Cross-family audit verifier: Fable 5.2 audits the GPT-6 Pro responses W15R-6P1 (Lane D) and W15R-6P2 (Lane C).

Run from the repository root:

    uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w15r_6p1_6p2_check.py

Options: --stage NAME (repeatable), --checkpoint PATH, --resume, --facts, --self-test, --list, --quiet.
Every stage runs under signal.alarm(15) and is checkpointed atomically after it passes. --resume replays the
stages recorded in the checkpoint and runs the rest; the privacy stage is always run again because its targets
are the deliverables themselves. It also checks that the one `lean` fence in the report is the candidate source
whose size and SHA-256 are pinned below. The JSON summary on stdout is deterministic and identical for a fresh run and
a replay; timings go to stderr. --facts adds the recorded facts of every stage. --self-test runs every stage
in a temporary directory, replays it, damages the checkpoint in three ways and applies 50 mutations that the
checks must reject.

Exit 0: every requested stage passed. Exit 1: a check failed or a stage timed out. Exit 2: usage error, or a
stale, tampered or unreadable checkpoint.

The script only reads the repository. The atlas stages call tools/check_calibration_atlas.py --screen on
candidate files written to a tempfile.TemporaryDirectory(). The pin stage reads the tree of the audit pin with
git (rev-parse, ls-tree, show) and is the only stage that needs the history. Nothing is deleted by a shell
command.
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import io
import itertools
import json
import os
import random
import re
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
from collections import Counter
from fractions import Fraction as Fr
from math import comb, factorial, gcd, isqrt
from pathlib import Path

import sympy as sp

REPO = Path(__file__).resolve().parents[2]
SELF = "attacks/checks/fable_audit_w15r_6p1_6p2_check.py"
REPORT = "attacks/wave-15r/fable_audit_w15r_6p1_6p2_p0_deep.md"
ARCHIVE = "statements_only/statements_only"
R1 = "attacks/wave-15r/private-response-archive/prompt_w15r_6p1_response.md"
R2 = "attacks/wave-15r/private-response-archive/prompt_w15r_6p2_response.md"
P1 = "attacks/wave-15r/web_ui_prompts/prompt_w15r_6p1_6pro_lane_d_positivity_and_wild78.md"
P2 = "attacks/wave-15r/web_ui_prompts/prompt_w15r_6p2_6pro_lane_c_class_conservation_and_global_stepanov.md"
TAR = "attacks/wave-15r/statements_only.tar"
PREFLIGHT = "attacks/wave-15r/w15r_6pro_preflight_astra.md"
ATLAS_MD = "calibration/ATLAS.md"
ATLAS_CHECKER = "tools/check_calibration_atlas.py"
RESEARCH_PIN = "9854b62144bcb2d032233ff0bdd333c316e7e2d9"      # quoted by the prompts and the preflight
AUDIT_PIN = "8fc0467d8c49ed8857d8c6b18d1b71a166fbfab7"         # the commit this audit is pinned to

PINNED = {
    R1: (26981, "e01840ed702d04fe24e38719daa6dc98e5da256e571bdcd09aaca1f643169908"),
    R2: (26089, "84acd59ae0b3ddf211ea46468a1910373db6da3877103191b82a19c3a1d49aeb"),
    P1: (10833, "7f680f45ef846db4799a4f1f6e8e720f39bdcc4dc9411a6380f68fba2247eada"),
    P2: (11222, "d96191f35cf196ef3b40374c3ce43f6d8d59b2b205efd34d7e5757f0a3e35c07"),
    TAR: (346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"),
    PREFLIGHT: (13068, "aeb9a88e4c665b4744485684a730e434e461e543ceced3e0929b1a6ba11f5ca7"),
    # The atlas and its checker were refreshed in place after the audit pin (commit d5eb131); these are the
    # refreshed versions that the --screen runs below use. The report records the pin-time hashes as well.
    ATLAS_MD: (11814, "03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d"),
    ATLAS_CHECKER: (51120, "069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274"),
}
ATLAS_AT_PIN = {
    ATLAS_MD: (11203, "b732f93b96f928c1fc2fd92b0bfbb540a8e9eb25d8deb0fc2404d9119e805f99"),
    ATLAS_CHECKER: (49966, "9179838c051f92d7264aaa76c7cf7ca1ce857faa9afefe6b73fe72aac454a4b9"),
}
STARTERS = {
    P1: (1168, "e48d60c5981b81dbcdd388c6e5cf354e37db673fcb573cf0e5815cee088e6ff8"),
    P2: (1756, "ce1155105abe3849266ef91ec9120692d431fb97159472a48c36f36bd7f54503"),
}
# SHA-256 values the responses quote for certificate archives that are not in the repository.
CERT_QUOTED = {
    R1: "af2283616ff466ffe917ac55cd16d0b41aef64ad23561d7f5b63b0cf448fd517",
    R2: "32ca6d89aa874c8fbcbe861ce58bc60254649674deb5b879403df1c2acfcedcd",
}


class CheckFailure(Exception):
    """A mathematical or custody check did not hold."""


class StageTimeout(Exception):
    """A stage exceeded its 15 s alarm."""


def check(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def read_bytes(rel):
    return (REPO / rel).read_bytes()


def read_text(rel):
    return read_bytes(rel).decode("utf-8")


def vp(n, p):
    n, k = abs(int(n)), 0
    check(n != 0, "valuation of zero")
    while n % p == 0:
        n //= p
        k += 1
    return k


# ----------------------------------------------------------------------------------------------- custody
def st_custody(mut=None):
    facts = {"files": {}}
    for rel, (size, digest) in sorted(PINNED.items()):
        data = read_bytes(rel)
        if mut == "flip_response_byte" and rel == R1:
            data = data[:1000] + bytes([data[1000] ^ 1]) + data[1001:]
        if mut == "truncate_prompt" and rel == P2:
            data = data[:-1]
        check(len(data) == size, f"size mismatch for {rel}: {len(data)} != {size}")
        check(sha256_bytes(data) == digest, f"SHA-256 mismatch for {rel}")
        facts["files"][rel] = [size, digest]
    names, hasher = [], hashlib.sha256()
    with tarfile.open(REPO / TAR, "r") as tf:
        for member in sorted((m for m in tf.getmembers() if m.isfile()), key=lambda m: m.name):
            check(member.name.startswith("statements_only/") and member.name.endswith(".lean"),
                  f"unexpected archive member {member.name}")
            data = tf.extractfile(member).read()
            disk = read_bytes("statements_only/" + member.name)
            if mut == "archive_drift" and member.name.endswith("/SharpMordellConjecture.lean"):
                disk += b"\n"
            check(data == disk, f"archive member differs from the workspace copy: {member.name}")
            names.append(member.name.split("/", 1)[1])
            hasher.update(member.name.encode() + b"\0" + sha256_bytes(data).encode() + b"\n")
    check(len(names) == 41, f"expected 41 archive members, found {len(names)}")
    check(sorted(p.name for p in (REPO / ARCHIVE).glob("*.lean")) == sorted(names),
          "the workspace archive has extra or missing Lean files")
    facts["tar_members"] = len(names)
    facts["tar_member_digest"] = hasher.hexdigest()
    pre = read_text(PREFLIGHT)
    for rel, (size, digest) in sorted(STARTERS.items()):
        mt = re.search(r"```python\n(.*?)```", read_text(rel), re.S)
        check(mt is not None, f"no Python starter in {rel}")
        body = mt.group(1).encode("utf-8")
        check(len(body) == size and sha256_bytes(body) == digest, f"starter receipt mismatch in {rel}")
        check(digest in pre and PINNED[rel][1] in pre, f"the preflight does not quote the receipts of {rel}")
        check(RESEARCH_PIN in read_text(rel), f"research pin missing from {rel}")
    check(PINNED[TAR][1] in pre and RESEARCH_PIN in pre, "the preflight does not quote the TAR hash and the pin")
    facts["starters"] = {rel: list(v) for rel, v in sorted(STARTERS.items())}
    r1, r2 = read_text(R1), read_text(R2)
    check(PINNED[TAR][1] in r1, "6P1 does not quote the TAR hash")
    check(r1.count(CERT_QUOTED[R1]) == 2 and r2.count(CERT_QUOTED[R2]) == 2,
          "the responses do not quote their certificate hashes twice")
    present = sorted(p.name for p in (REPO / "attacks/wave-15r").rglob("*ertificate*"))
    facts["certificate_archives_in_repo"] = present
    facts["atlas_at_pin"] = {rel: list(v) for rel, v in sorted(ATLAS_AT_PIN.items())}
    facts["response_lines"] = [len(r1.splitlines()), len(r2.splitlines())]
    return facts


# ----------------------------------------------------------------------------------------------- archive
# (file, first line, last line, needles that must occur inside that inclusive range)
CITES = [
    ("SharpMordellConjecture.lean", 178, 198, ["def IsDivisorDisc", "f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * χ i a) ≤ 1",
                                               "def DivisorHeightLe", "≤ finrank F E * h", "def DivisorHeightAt",
                                               "∀ k ∈ Set.Icc (2 * g) (4 * g)"]),
    ("SharpMordellConjecture.lean", 294, 295, ["def IsExpansion", "f ∈ localRing x.centre"]),
    ("SharpMordellConjecture.lean", 326, 350, ["def HasEtaleReduction", "Smooth t ∧ IsProper t", "structure Pair",
                                               "P.C.HasEtaleReduction (insert P.x.centre P.Δ) O", "def IsPolynomial",
                                               "F⟮u⟯ = ⊤ ∧ u ∉ localRing P.x.centre ∧ f.Monic"]),
    ("SharpMordellConjecture.lean", 616, 620, ["def Pair.bad", "¬ P.IsGoodAt", "def Pair.conductor",
                                               "Real.log |(discr F : ℝ)|) / finrank ℚ F"]),
    ("SharpMordellConjecture.lean", 638, 654, ["def Pair.DiscLe", "diffHeight α ≤ finrank ℚ E * h",
                                               "DivisorHeightLe P.C.genus I (finrank ℚ F * h)", "def DiscMordell",
                                               "P.DiscLe ((1 + 1 / (s + 1)) * P.conductor + G s)"]),
    ("SharpMordellConjecture.lean", 88, 105, ["def IsPluriform", "(∀ n < 0, η.coeff n = 0)", "def IsIntegralForm",
                                              "O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m",
                                              "def FormsLe", "(η v).coeff 0 ≠ 0"]),
    ("SharpMordellConjecture.lean", 47, 60, ["def IsDisc", "def HeightLe"]),
    ("AbcInequalityRationals.lean", 15, 18, ["def naturalRadical", "def NaturalInequalityAt"]),
    ("AbcInequalityRationals.lean", 38, 47, ["tower 3 (12 * n + 90)"]),
    ("SharpMordellConjecture.lean", 9, 14, ["def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b"]),
    ("SharpMordellConjecture.lean", 72, 76, ["jump^[n] fun b => ack (4 * b + 21) (b + 5)", "nestedBound 22"]),
    ("SharpMordellConjecture.lean", 195, 203, ["nestedBound 23"]),
    ("SharpMordellConjecture.lean", 592, 594, ["nestedBound 24 s + 4 * s", "nestedBound 23 s + 4 * s"]),
    ("SharpMordellConjecture.lean", 667, 678, ["ack 16 (s + 5)", "ack 19 (s + 5)", "ack 19 (s + 5) + 4 * s"]),
    ("SharpMordellConjecture.lean", 755, 772, ["nestedBound 24", "fun s => ack 19 (s + 5)"]),
    ("AbcInequalityRelative.lean", 25, 36, ["def RelativeAt",
                                            "(2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))"]),
    ("AbcInequalityFields.lean", 55, 68, ["2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))",
                                          "2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)"]),
    ("FueterPolyaExplicit.lean", 9, 17, ["(fun x : ℕ => 2 ^ x)^[6] z ≤ n", "InjectiveFrom 421", "Odd n"]),
    ("SzpiroConjecture.lean", 79, 87, ["def szpiroIndex (m : ℕ) : ℕ := 36 * m + 40",
                                       "(6 + 1 / ((m : ℝ) + 1))", "7 * C d (szpiroIndex m) + 72"]),
    ("SzpiroConjectureSharp.lean", 211, 212, ["6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))"]),
    ("SzpiroConjectureSharp.lean", 235, 240, ["7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72"]),
    ("SzpiroConjectureSharp.lean", 242, 247, ["sizeRoot (1 / ((n + 5 : ℕ) + 1))"]),
    ("EffectiveFaltingsCosets.lean", 322, 355, [
        "def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)",
        "let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)",
        "let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)",
        "let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)",
        "let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2",
        "100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100",
        "def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k",
        "def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)",
        "def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))",
        "def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k",
        "def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2",
        "def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant"]),
    ("DedekindConjecture.lean", 10, 22, ["def Quotient", "def Compositum", "∀ s : ℂ, 1 < s.re →",
                                         "dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s"]),
    ("ArtinHolomorphy.lean", 27, 51, ["def inertiaInvariants", "def IsEulerFactor", "LinearMap.det (1 - z • A)",
                                      "def ArtinConjecture", "(∀ v, IsEulerFactor ρ v (P v)) →"]),
    ("ExtendedRiemannHypothesis.lean", 8, 12, ["Z s = (s - 1) * NumberField.dedekindZeta F s",
                                               "(∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)"]),
]
# Citation strings as they are printed in the two responses (en dashes normalised to hyphens).
RESPONSE_CITES = {
    R1: ["statements_only/SharpMordellConjecture.lean:178-198", "`:294-295`", "`:326-350`", "`:616-620`", "`:638-654`",
         "statements_only/SharpMordellConjecture.lean:88-105", "statements_only/AbcInequalityRationals.lean:15-18,38-47",
         "SharpMordellConjecture.lean:9-14,72-76,195-203,592-594,667-678,755-772", "AbcInequalityRelative.lean:25-36",
         "AbcInequalityFields.lean:55-68", "FueterPolyaExplicit.lean:9-17", "SzpiroConjecture.lean:79-87",
         "SzpiroConjectureSharp.lean:211-212,235-240", "EffectiveFaltingsCosets.lean:322-355"],
    R2: ["DedekindConjecture.lean:10-22", "ArtinHolomorphy.lean:27-51", "ExtendedRiemannHypothesis.lean:8-12"],
}


def st_archive(mut=None):
    cache, found = {}, 0
    for name, lo, hi, needles in CITES:
        if name not in cache:
            cache[name] = read_text(f"{ARCHIVE}/{name}").split("\n")
        shift = 40 if (mut == "shift" and name == "SzpiroConjecture.lean") else 0
        block = "\n".join(cache[name][lo - 1 + shift:hi + shift])
        for needle in needles:
            if mut == "needle" and needle.startswith("def szpiroIndex"):
                needle = needle.replace("+ 40", "+ 41")
            check(needle in block, f"{name}:{lo}-{hi} lacks {needle!r}")
            found += 1
    for rel, tokens in sorted(RESPONSE_CITES.items()):
        text = read_text(rel).replace("–", "-")
        for token in tokens:
            check(token in text, f"{rel} does not print the citation {token}")
    return {"cited_ranges": len(CITES), "anchors_found": found,
            "response_citations": sum(len(v) for v in RESPONSE_CITES.values())}


# ------------------------------------------------------------------------------------------------- p1_ff
def ms_counts(num, den, var):
    """Degree of lambda = num/den and the number of points of P^1 over lambda^-1{0, 1, oo}."""
    pn, pd = sp.Poly(num, var), sp.Poly(den, var)
    check(sp.gcd(pn, pd).degree() == 0, "numerator and denominator share a root")
    diff = pn - pd
    pts = sum(sp.Poly(sp.sqf_part(pl.as_expr()), var).degree() for pl in (pn, pd, diff) if pl.degree() > 0)
    at_inf = pn.degree() != pd.degree() or diff.degree() < pn.degree()
    return max(pn.degree(), pd.degree()), pts + (1 if at_inf else 0)


def ff_normalisation(mut=None):
    q, d, n_s, e = sp.symbols("q d nS e", positive=True)
    conductor = (2 * q - 2 + 2 * d + n_s) / d          # c_B(P), with deg Diff(B/P^1) = 2q - 2 + 2d
    target = e * d * conductor                          # [E:C(t)] c_B(P), with [E:C(t)] = e d
    proved = e * (2 * q - 2 + n_s)                      # response equation (3)
    slack = sp.simplify((target - proved) / (e * d))
    check(slack == (0 if mut == "slack" else 2), f"normalised slack is {slack}")
    check(-2 + 3 == 1, "deg Omega^1(log{0, 1, oo}) on P^1, the Schwarz normalisation behind (9)")
    # H^1(O((k-1)x)) = 0 on an integral fibre exactly when 2g - 2 - (k - 1) < 0, that is k >= 2g.
    for g in range(1, 7):
        for k in range(2 * g, 4 * g + 1):
            check(2 * g - 2 - (k - 1) < 0, "window order below the vanishing threshold")
        check(2 * g - 2 - (2 * g - 1 - 1) == 0, "k = 2g - 1 should sit on the boundary")
    return {"normalised_slack": 2, "first_safe_order": "2g"}


def ff_mason_stothers(mut=None):
    t = sp.Symbol("t")
    rows = []
    cases = [(t**m, sp.Integer(1), True) for m in range(1, 13)]
    cases += [(4 * t * (1 - t), sp.Integer(1), True), (t**2 + t, sp.Integer(1), False),
              (t**3 + 2, t**2 + 1, False), (t**4, t**4 - t - 1, False), (27 * t**2 * (t - 1), (3 * t - 1)**3 * 4 / 4, None)]
    for num, den, equality in cases:
        height, pts = ms_counts(num, den, t)
        check(height <= -2 + pts, f"Mason-Stothers fails for {num}/{den}")
        if equality is not None:
            check((height == -2 + pts) == equality, f"unexpected equality status for {num}/{den}")
        rows.append([height, pts])
    for m in range(1, 13):                           # the moving line (oo; 0, 1, t^m)
        finite_bad = sp.Poly(sp.sqf_part(t**m * (t**m - 1)), t).degree()
        check(finite_bad + 1 == m + 2 and rows[m - 1] == [m, m + 2], "moving line count")
        check(2 * 0 - 2 + (m + 2) == (m if mut != "line" else m + 1), "moving line is not an equality case")
    return {"cases": len(cases), "moving_lines": 12, "rows": rows}


def ff_nonsplit_cubic(mut=None):
    w, zt, t, u = sp.symbols("w zeta t u")
    red = lambda expr: sp.rem(sp.expand(expr), zt**2 + zt + 1, zt)
    # u_k = zeta^k w + zeta^-k / w and t = w^3 + w^-3; wu[k] is w * u_k.
    wu = [zt**k * w**2 + zt**(k if mut == "cubic_root" else (2 * k) % 3) for k in range(3)]
    for k in range(3):
        check(red(wu[k]**3 - 3 * w**2 * wu[k] - (w**6 + 1)) == 0, "u_k is not a root of u^3 - 3u - t")
    check(sp.expand(sp.discriminant(u**3 - 3 * u - t, u) - (108 - 27 * t**2)) == 0, "branch points are not +-2")
    n02, n01 = red(wu[0] - wu[2]), red(wu[0] - wu[1])   # lambda = n02 / n01 after cancelling 1/w
    check(red(n02 - (1 - zt**2) * (w**2 - zt)) == 0, "zeros of lambda")
    check(red(n01 - (1 - zt) * (w**2 - zt**2)) == 0, "poles of lambda")
    check(red(n02 - n01 - (zt - zt**2) * (w**2 - 1)) == 0, "points over lambda = 1")
    check(red((w**2 - zt) * (w**2 - zt**2) * (w**2 - 1) - (w**6 - 1)) == 0, "S_lambda is not the sixth roots of unity")
    check(red((zt - zt**2)**2 + 3) == 0, "zeta - zeta^2 must be a unit multiple of sqrt(-3)")
    height, s_lambda = 2, 6                              # deg lambda and #lambda^-1{0, 1, oo}
    check(sp.expand(w**3 * (w**3 + w**-3 - 2) - (w**3 - 1)**2) == 0 and sp.expand(w**3 * (w**3 + w**-3 + 2) - (w**3 + 1)**2) == 0,
          "fibres over t = +-2")
    check(sp.simplify(sp.diff(w**3 + w**-3, w) - 3 * (w**6 - 1) / w**4) == 0, "ramification divisor of w -> t")
    cover, q_base, s_base = 6, 0, 3                      # S = {2, -2, oo} on B = P^1_t
    s_prime = 3 + 3 + 2 if mut != "S_count" else 7       # reduced preimages of 2, -2, oo
    ram_over_s = (6 - 3) + (6 - 3) + (6 - 2)
    r_good = (2 * cover - 2) - ram_over_s
    check(r_good == 0, "the splitting cover ramifies outside S")
    check(-2 + s_prime == cover * (2 * q_base - 2 + s_base) + r_good, "logarithmic Riemann-Hurwitz")
    check(height <= -2 + s_lambda <= -2 + s_prime, "Mason-Stothers on the Galois closure")
    conductor = Fr(0 + s_base, 1)                        # d = 1, deg Diff = 0
    check(Fr(height, cover) <= conductor - 2, "normalised line bound")
    return {"deg_lambda": height, "S_lambda": s_lambda, "S_prime": s_prime, "cover_degree": cover,
            "normalised_height": "1/3", "conductor": 3}


def ff_base_change(mut=None):
    n, g, s, rt, rs = sp.symbols("n g s Rtot RS")
    lhs = (n * (2 * g - 2) + rt) + (n * s - rs)         # 2g' - 2 + #S' by Riemann-Hurwitz and #S' = n #S - R_S
    check(sp.expand(lhs - (n * (2 * g - 2 + s) + (rt - rs))) == 0, "K_B' + S' = pi^*(K_B + S) + R_good")
    rows = []
    for name, deg, s_base, pre_sizes in (("w^3+w^-3, S={2,-2,oo}", 6, 3, [3, 3, 2]),
                                         ("w^3+w^-3, S={2,oo}", 6, 2, [3, 2]), ("w^2, S={1,oo}", 2, 2, [2, 1])):
        s_prime = sum(pre_sizes)
        r_good = (2 * deg - 2) - sum(deg - k for k in pre_sizes)
        check(-2 + s_prime == deg * (-2 + s_base) + r_good, f"base change identity fails for {name}")
        rows.append([deg, s_base, s_prime, r_good])
    check(rows == [[6, 3, 8, 0], [6, 2, 5, 3], [2, 2, 3, 1]], "base change table")
    xs, ys, us = sp.symbols("X Y u")
    check(sp.expand((us**3 * ys)**2 - (us**2 * xs)**3 - us**6 - us**6 * (ys**2 - xs**3 - 1)) == 0, "sextic twist")
    for genus in range(2, 7):                           # diagonal of C x C: x^2 = 2 - 2g, deg psi = 2g - 2 = 2q - 2
        check(-(2 - 2 * genus) == 2 * genus - 2, "diagonal psi degree")
    return {"rows": rows, "diagonal_equality": True}


def _pmul(a, b):
    """Product of two integer polynomials given as coefficient lists (lowest degree first)."""
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def _padd(a, b):
    out = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(max(len(a), len(b)))]
    while out and out[-1] == 0:
        out.pop()
    return out


def _smul(a, b, order):
    """Product modulo z^order of two series whose coefficients are integer polynomials."""
    out = [[] for _ in range(order)]
    for i, x in enumerate(a):
        if x:
            for j in range(order - i):
                if b[j]:
                    out[i + j] = _padd(out[i + j], _pmul(x, b[j]))
    return out


def ff_genus2_witness(mut=None):
    """Explicit semistable genus-2 family y^2 = x^5 + c4 x + c5 over P^1 with the Weierstrass section at infinity."""
    t, a, b, x = sp.symbols("t a b x")
    mark = [1, 1, 0, 0, 0, 1]                            # the marked point is (0, t^5 + t + 1)
    c4 = [1, 1, 0, 0, 0, 0, 0, 0, 1] if mut == "bad_family" else [2, 0, 0, 1, 0, 0, 0, 0, 1]
    c5 = _pmul(mark, mark)
    as_expr = lambda cf: sum(v * t**k for k, v in enumerate(cf))
    check(sp.expand(sp.discriminant(x**5 + a * x + b, x) - (256 * a**5 + 3125 * b**4)) == 0, "quintic discriminant")
    c4sq, c5sq = _pmul(c4, c4), _pmul(c5, c5)
    disc = _padd([256 * v for v in _pmul(_pmul(c4sq, c4sq), c4)], [3125 * v for v in _pmul(c5sq, c5sq)])
    check(len(disc) == 41 and disc[-1] == 256 + 3125, "the fibre at infinity is singular")
    dp = sp.Poly(as_expr(disc), t, modulus=10007)
    check(dp.degree() == 40 and sp.gcd(dp, dp.diff(t)).degree() == 0, "the discriminant is not squarefree")
    check(sp.gcd(sp.Poly(as_expr(mark), t), sp.Poly(as_expr(c4), t)).degree() == 0, "the mark meets a singular point")
    order = 21
    zero = [[] for _ in range(order)]
    one = [[1]] + zero[1:]
    sadd = lambda u, v: [_padd(p, q) for p, q in zip(u, v)]
    scale = lambda u, c: [[c * v for v in p] for p in u]
    shift = lambda u, k: zero[:k] + u[:order - k]

    def series(k4, k5):
        rhs_of = lambda ser: sadd(shift(_smul([k4] + zero[1:], ser, order), 8), shift([k5] + zero[1:], 10))
        err = zero
        for _ in range(4):                               # A = 1 - err solves A^4 (1 - A) = k4 z^8 A + k5 z^10
            inverse = sadd(one, sadd(scale(err, 4), scale(_smul(err, err, order), 10)))    # (1 - err)^-4 mod z^24
            err = _smul(rhs_of(sadd(one, scale(err, -1))), inverse, order)
        ser = sadd(one, scale(err, -1))
        powers = {1: ser}
        for k in (2, 3, 4):
            powers[k] = _smul(powers[k - 1], ser, order)
        lhs = _smul(powers[4], scale(err, 1), order)
        check(sadd(lhs, scale(rhs_of(ser), -1)) == zero, "series does not solve the curve equation")
        for k in (2, 3, 4):                              # z^n times x^2, y, x^3, x y, x^4 is A^2, A^2, A^3, A^3, A^4
            check(powers[k][0] == [1], "witness is not monic")
            check(all(type(v) is int for cf in powers[k] for v in cf), "witness coefficient is not integral")
        return sum(1 for cf in ser if cf)

    terms_finite = series(c4, c5)                        # x = z^-2 A, y = z^-5 A^2, z = x^2 / y, at every finite place
    c4_inf = (c4 + [0] * 9)[:9][::-1]                    # s^8 c4(1/s): x = t^2 x', y = t^5 y' is the model at infinity
    c5_inf = (c5 + [0] * 11)[:11][::-1]                  # s^10 c5(1/s)
    mark_inf = (mark + [0] * 6)[:6][::-1]                # s^5 mark(1/s), the mark in the model at infinity
    check(c4_inf[0] == 1 and c5_inf[0] == 1 and mark_inf[0] == 1, "model at infinity")
    check(256 * c4_inf[0]**5 + 3125 * c5_inf[0]**4 != 0, "the fibre at infinity is singular")
    terms_inf = series(c4_inf, c5_inf)
    xv, yv = sp.symbols("xv yv")
    check(sp.simplify((xv / t**2)**2 / (yv / t**5) - t * xv**2 / yv) == 0, "frame change z' = t z")
    ord_inf_a = -1                                       # dz' = t dz and ord_oo(t) = -1; a_b = 1 at finite places
    sum_log_rho = ord_inf_a
    deg_psi = 1 if mut != "psi_sign" else -1             # tau = dz = s dz' vanishes to order one at infinity
    check(sum_log_rho == -deg_psi, "sum of log radii is not -deg psi")
    singular = len(disc) - 1
    check(deg_psi <= 2 * 0 - 2 + singular, "Milnor-Wood bound fails on the example")
    return {"singular_fibres": singular, "deg_psi": 1, "sum_log_rho": -1, "milnor_wood_bound": 2 * 0 - 2 + singular,
            "witness_orders": [4, 5, 6, 7, 8], "series_order": order, "series_terms": [terms_finite, terms_inf]}


FF_PARTS = [("normalisation", ff_normalisation), ("mason_stothers", ff_mason_stothers), ("nonsplit_cubic", ff_nonsplit_cubic),
            ("base_change", ff_base_change), ("genus2_witness", ff_genus2_witness)]


# --------------------------------------------------------------------------------------------- p1_dyadic
def dy_chart(mut=None):
    s, z, xs, p = sp.symbols("s z X p")
    zz = 1 + z
    uu = 1 + 2 * zz
    pp = s * z**2
    nn = zz + uu * pp
    dd = uu * (pp**2 + 2 * pp) + 2 * zz
    f = sp.expand(2 * nn**2 - uu * dd**2)
    h = sp.Poly((f + s**4 * z**8) / 2, s, z)
    check(h.domain.is_ZZ, "H is not integral")
    check(h.as_expr().subs(z, 0) == (-4 if mut == "H0" else -5), "H(s, 0) is not -5")
    check(sp.Poly(f, s, z, modulus=2) == sp.Poly(s**4 * z**8, s, z, modulus=2), "F is not s^4 z^8 modulo 2")
    fz = sp.Poly(f, z)
    check(fz.degree() == 11 and sp.expand(fz.LC() + 8 * s**4) == 0, "F does not have degree 11 with leading -8 s^4")
    check(sp.Poly(f.subs(s, 1), z).is_irreducible, "F(1, z) is reducible")
    # The chart on the curve: X = x - 1, u = X(1 + p), y = X(1 + u), X^2 = 2U, Z = (X^2 - 2)/4.
    u_of, z_of = xs**2 / 2, (xs**2 - 2) / 4
    n_of = z_of + u_of * p
    d_of = u_of * (p**2 + 2 * p) + 2 * z_of
    curve = xs * (1 + xs * (1 + p))**2 - (xs + 1) * (xs + 2)      # y^2 = x^3 - x divided by X
    check(sp.expand(curve - 2 * (xs * d_of + 2 * n_of)) == 0, "X D = -2N is not the curve equation")
    return {"H_at_z0": -5, "deg_z": 11, "leading": "-8*s^4", "irreducible_at_s1": True}


def dy_derivation(mut=None):
    xs, y = sp.symbols("X y")
    rel = y**2 - xs * (xs + 1) * (xs + 2)
    dx, dy = 2 * y, 3 * (xs + 1)**2 - 1                          # derivation dual to omega = dx / (2y)
    delta = lambda g: sp.diff(g, xs) * dx + sp.diff(g, y) * dy
    on_curve = lambda g: sp.rem(sp.numer(sp.together(g)), rel, y) == 0
    check(on_curve(delta(rel)), "delta does not preserve the curve")
    p = y / xs**2 - 1 / xs - 1
    uu, z = xs**2 / 2, (xs**2 - 6) / 4
    check(sp.simplify(delta(z) - xs * y) == 0, "delta z is not X y")
    sign = -1 if mut == "delta_p_sign" else 1
    claim = -2 * (2 + z) / uu - sign * 2 * p - 2 * xs * (1 + p)**2      # the response's formula for delta p
    check(on_curve(delta(p) - claim), "the response's delta p formula fails on the curve")
    check(on_curve(delta(p) - (2 * z / uu + 2 * p - 2 * xs / uu)), "the auditor's delta p formula fails on the curve")
    s_expr = p / z**2
    check(sp.simplify(delta(s_expr) - (delta(p) / z**2 - 2 * p * delta(z) / z**3)) == 0, "quotient rule for delta s")
    # Valuations in the DVR at (2, z): nu(z) = 1, nu(2) = 8, s and H units.
    nu2 = 7 if mut == "nu2" else 8
    nu = {"z": 1, "2": nu2, "p": 2, "U": 0, "1+p": 0}
    nu["X"] = Fr(nu["2"] + nu["U"], 2)                           # X^2 = 2U
    nu["y"] = nu["X"]                                            # y = X (1 + X(1 + p))
    nu["2+z"] = min(nu["2"], nu["z"])
    terms = [nu["2"] + nu["2+z"] - nu["U"], nu["2"] + nu["p"], nu["2"] + nu["X"] + 2 * nu["1+p"]]
    check(terms == [9, 10, 12], f"delta p term valuations are {terms}")
    nu_dz = nu["X"] + nu["y"]
    nu_dp = min(terms)
    parts = [nu_dp - 2 * nu["z"], nu["2"] + nu["p"] + nu_dz - 3 * nu["z"]]
    check(parts[0] != parts[1], "cancellation is possible in delta s")
    nu_ds = min(parts)
    check((nu_dz, nu_dp, nu_ds) == (8, 9, 7), "nu(delta z), nu(delta p), nu(delta s)")
    check(nu_dz - nu["z"] == 7 and min(nu_ds, nu_dz) == 7, "the extremal logarithmic derivative is not 7")
    return {"nu": [1, 8, 2, 4], "delta_valuations": [8, 9, 7], "slope": "7/8"}


def dy_lattice(mut=None):
    base = [Fr(7, 8), Fr(5, 4), Fr(1, 4)]
    stable = [Fr(1, 2), Fr(3, 4), Fr(1, 4)]
    ceil = lambda v: -((-v.numerator) // v.denominator)
    check([a - b for a, b in zip(base, stable)] == [Fr(3, 8), Fr(1, 2), 0], "defect table")
    swan = stable[0] + Fr(3, 12)
    check(swan == Fr(3, 4) and swan != base[0], "Swan-corrected prediction")
    first = next(m for m in range(1, 65) if ceil(m * base[0]) != ceil(m * swan))
    check(first == 4 and all(ceil(m * base[0]) >= ceil(m * swan) for m in range(1, 65)), "rounding comparison")
    check((ceil(8 * base[0]), ceil(8 * swan)) == (7, 6), "order eight differs by a full factor of two")
    k, m = 3, 4
    check(8 * k < 7 * m and ceil(m * base[0]) == 4, "2^3 omega^4 must be excluded on y^2 = x^3 - x")
    check(ceil(4 * stable[1]) == 3 and ceil(4 * base[1]) == (3 if mut == "8w4" else 5), "2^3 omega^4 on y^2 = x^3 - 2x")
    check(8 * ceil(base[0]) == 8 and ceil(8 * base[0]) == 7, "I_1^{(x)8} and I_8 have exponents 8 and 7")
    additive = [a for a in base if all(ceil((i + j) * a) == ceil(i * a) + ceil(j * a) for i in range(1, 9) for j in range(1, 9))]
    check(additive == [], "a non-integral slope gives a non-multiplicative filtration")
    z = sp.Symbol("z")
    check(sp.expand((z - 1)**3 + 1 - z * (z**2 - 3 * z + 3)) == 0, "triadic chart")
    check(sp.expand(sp.diff(z * (z**2 - 3 * z + 3), z) - 3 * (z - 1)**2) == 0, "triadic derivative")
    check(Fr(3, 4) - Fr(1, 2) == base[2], "triadic slope")
    return {"first_rounding_gap": first, "tensor8": [8, 7], "excluded": "2^3*omega^4 on both dyadic curves"}


DY_PARTS = [("chart", dy_chart), ("derivation", dy_derivation), ("lattice", dy_lattice)]


def run_parts(parts, mut=None):
    return {name: fn(mut=mut) for name, fn in parts}


def st_p1_ff(mut=None):
    return run_parts(FF_PARTS, mut)


def st_p1_dyadic(mut=None):
    return run_parts(DY_PARTS, mut)


# ---------------------------------------------------------------------------------------------- p1_forms
def vp_frac(value, p):
    return vp(value.numerator, p) - vp(value.denominator, p)


def diff_height_int(points):
    """exp(diffHeight) for rational points: the largest entry of the primitive integer vector of all differences."""
    diffs = [x - y for x in points for y in points]
    den = 1
    for v in diffs:
        den = den * v.denominator // gcd(den, v.denominator)
    ints = [int(v * den) for v in diffs]
    content = 0
    for v in ints:
        content = gcd(content, v)
    return max(abs(v) for v in ints) // content


def fo_vacuity(mut=None):
    """For A = Q[1/X], the functions on P^1 regular off infinity, and m >= 1 the only pluriform is zero."""
    xs = sp.Symbol("X")
    gen = (lambda j: xs**j) if mut == "wrong_ring" else (lambda j: xs**-j)
    tops = []
    for m in range(1, 5):
        cs = sp.symbols(f"c0:{4 * (m + 1)}")
        elems = [sum(cs[4 * i + j] * gen(j) for j in range(4)) for i in range(m + 1)]
        form = elems[m]                                  # a generic element of A times m generic derivatives
        for i in range(m):
            form = form * sp.diff(elems[i], xs)
        top = sp.Poly(sp.expand(form * xs**(4 * m + 3)), xs).degree() - (4 * m + 3)
        check(top == -2 * m, f"m = {m}: the top exponent of the span is {top}, not {-2 * m}")
        tops.append(top)
    aa, bb = sp.symbols("a b")
    other = (1 + aa * xs + bb * xs**2) / xs              # another parameter at infinity, truncated
    check(sp.Poly(sp.expand(sp.diff(other, xs) * xs**2), xs).eval(0) == -1, "a parameter at infinity has derivative of order -2")
    return {"orders": [1, 2, 3, 4], "top_exponents": tops}


def fo_marked_line(mut=None):
    expect = 8 if mut == "height" else 9
    check(diff_height_int([Fr(0), Fr(1), Fr(1, 9)]) == expect, "difference height of (oo; 0, 1, 1/9) is not log 9")
    check(diff_height_int([Fr(0), Fr(1), Fr(9)]) == 9, "difference height of (oo; 0, 1, 9) is not log 9")
    check(all(diff_height_int([Fr(0), Fr(1), Fr(1, n)]) == n for n in range(2, 200)), "the heights are not unbounded")
    pairs = 0
    for c in range(2, 81):
        primes = list(sp.primerange(2, c + 1))
        for a in range(1, c):
            b = c - a
            if gcd(a, b) != 1:
                continue
            pairs += 1
            check(diff_height_int([Fr(0), Fr(1), Fr(a, c)]) == c, "h_diff is not log c")
            lam = Fr(a, c)                               # the cross-ratio of (oo; 0, 1, a/c)
            bad = [p for p in primes if vp_frac(lam, p) != 0 or vp_frac(1 - lam, p) != 0]
            check(bad == [p for p in primes if (a * b * c) % p == 0], "bad set is not the set of primes dividing abc")
    return {"height": 9, "primitive_pairs": pairs, "c_max": 80}


def fo_signed_readout(mut=None):
    jp = sp.Matrix([[2, 1], [1, 0]])
    jm = jp if mut == "Jminus_same" else -jp
    check(jp.T == jp and jp.det() == -1 and jm.det() == -1, "J is not symmetric of determinant -1 (signature (1, 1))")
    check(jp.T * jp == sp.Matrix([[5, 2], [2, 1]]) and jm.T * jm == jp.T * jp, "J^T J differs")
    check((jp[0, 1], jm[0, 1]) == (1, -1), "J(e1, e2) is not +-1")
    check((jp.trace(), jm.trace()) == (2, -2), "tr(J A^f) with A = I is not +-2")
    g = sp.Matrix([[1, 0], [-2, -1]])
    check(g.det() == -1 and g.T * jp * g == jm, "J_+ and J_- are not GL_2(Z)-equivalent")
    signed = [sp.Matrix(2, 2, [a, 0, 0, d]) for a in (1, -1) for d in (1, -1)]
    signed += [sp.Matrix(2, 2, [0, b, c, 0]) for b in (1, -1) for c in (1, -1)]
    check(all(h.T * h == sp.eye(2) for h in signed) and len(signed) == 8, "O_2(Z)")
    check(not any(h.T * jp * h == jm for h in signed), "an isometry of the metric swaps J_+ and J_-")
    return {"det": -1, "JtJ": [[5, 2], [2, 1]], "traces": [2, -2], "gl2z_equivalent": True, "o2z_equivalent": False}


FO_PARTS = [("vacuity", fo_vacuity), ("marked_line", fo_marked_line), ("signed_readout", fo_signed_readout)]


def st_p1_forms(mut=None):
    return run_parts(FO_PARTS, mut)


# ------------------------------------------------------------------------------------------ p1_constants
def co_jump(mut=None):
    def iterate(fn, count, b):
        for _ in range(count):
            b = fn(b)
        return b

    jump = lambda fn: (lambda b: iterate(fn, iterate(fn, 99, b), b))      # the archive's jump G b = G^[G^[99] b] b
    samples = [lambda b: b + 1, lambda b: b + 2, lambda b: b + 1 + (b % 3), lambda b: b + 7 - (b % 5)]
    if mut == "not_inflationary":
        samples.append(lambda b: b // 2 + 3)
    for fn in samples:
        for b in range(0, 101, 10):
            check(jump(fn)(b) >= fn(b) >= b + 1, "jump G is not above an inflationary G")
    check(all(jump(samples[0])(b) == 2 * b + 99 for b in range(50)), "jump of the successor")
    closed = [lambda n: n + 1, lambda n: n + 2, lambda n: 2 * n + 3, lambda n: 2**(n + 3) - 3]     # ack(m, n), m <= 3
    for m in range(3):
        check(closed[m + 1](0) == closed[m](1), "ack(m + 1, 0) = ack(m, 1)")
        for n in range(40):
            check(closed[m + 1](n + 1) == closed[m](closed[m + 1](n)), "ack(m + 1, n + 1) = ack(m, ack(m + 1, n))")
            check(closed[m](n) < closed[m + 1](n) and closed[m](n) < closed[m](n + 1), "ack is not strictly increasing")
    ranks, depths = [16, 19], [22, 23, 24]
    check(all(4 * s + 21 > max(ranks) for s in range(100)), "the initial rank 4s + 21 does not exceed 19")
    return {"ranks": ranks, "depths": depths, "samples": len(samples)}


def co_factorial(mut=None):
    cases = 0
    for r in range(1, 6):
        for n in range(16):
            u = factorial(r + 3)**80 * (n + 2)
            check(u**2 == factorial(r + 3)**160 * (n + 2)**2, "U^2 identity")
            check(u**(r + 1) == factorial(r + 3)**(80 * (r + 1)) * (n + 2)**(r + 1), "U^(r+1) identity")
            check((u**(r + 1) == u**2) == ((r <= 2) if mut == "u_power" else (r == 1)), "U^(r+1) = U^2 exactly when r = 1")
            cases += 1
    return {"cases": cases}


def co_szpiro(mut=None):
    dl, mm = sp.symbols("delta m", positive=True)
    sol = sp.solve(sp.Eq(6 * (1 + dl) / (1 - 5 * dl), 6 + 1 / (mm + 1)), dl)
    check(len(sol) == 1 and sp.simplify(sol[0] - 1 / (36 * mm + 41)) == 0, "delta is not uniquely 1/(36m + 41)")
    for m in range(33):
        delta = Fr(1, 36 * m + 41)
        check(6 * (1 + delta) / (1 - 5 * delta) == 6 + Fr(1, m + 1), "slope of 12 log sizeRoot")
        index = 36 * m + (41 if mut == "szpiro_index" else 40)
        check(Fr(1, index + 1) == delta and index + 2 == 36 * m + 42, "szpiroIndex and 36m + 42")
        mult = 6 / (1 - 5 * delta)
        check(mult == 6 + Fr(5, 6 * (m + 1)) and mult <= Fr(41, 6) < 7, "multiplier slack")
        check(6 * (1 + Fr(1, 6 * m + 6)) == 6 + Fr(1, m + 1), "dropping 1 - 5 delta gives n = 6m + 5")
    for n in range(40):                                  # OverRationals uses sizeRoot(1 / ((n + 5) + 1))
        eps = Fr(1, n + 6)
        check(6 * (1 + eps) / (1 - 5 * eps) == 6 + Fr(36, n + 1), "rational exponent 6 + 36/(n + 1)")
    check(6**26 * 1000**52 < 2718**52, "26 log 6 < 52")
    return {"cases": 33, "delta": "1/(36m+41)", "index": "36m+40", "wrong_index_without_loss": "6m+5",
            "multiplier_max": "41/6", "rational_exponent": "6+36/(n+1)"}


def co_constant_zero(mut=None):
    k = sp.Symbol("k", positive=True)
    dfun, pfun, sfun = sp.Function("D"), sp.Function("P"), sp.Function("S")
    constant_m = lambda t: pfun(2 * t * dfun(20 * t**4))
    constant_c = lambda t: (constant_m(sfun(t)) + 1) * sfun(t)
    constant_h = lambda t: (10**4 * t**8 * (constant_c(1000 * t**8) + 1))**2
    aa = sfun(1000 * k**8)
    qq = pfun(2 * aa * dfun(20 * aa**4))
    claim = (10**4 * k**8 * (aa * (qq + (0 if mut == "unfold" else 1)) + 1))**2
    check(sp.expand(constant_h(k) - claim) == 0, "constantZero does not unfold to the response's formula (15)")
    exact_bits = []
    for t in (2, 3):
        b = t * t
        e = 100 * (b + 1) * t * (10**4 * b**2 * (2 * b)**b * t + 1)
        ab = 4 * t * (5 + (b + 2) * e + 2 * b)
        y = 7 * t * (3**(25 + b) * e**(b + 2))**(8 * t * t) * b * e**3 * ab**2
        d = 100 * b * t * e**3 * ab * y**(2 * b) + 100
        check(d > 2**(t * t), "D(t) > 2^(t^2)")
        check(d.bit_length() <= (t**9 if mut == "D_upper" else 404 * t**9) <= t**20, "D(t) <= 2^(404 t^9) <= 2^(t^20)")
        exact_bits.append(d.bit_length())
    for t in range(2, 65):                               # upper bounds for log2 from bit lengths
        b = t * t
        e = 100 * (b + 1) * t * (10**4 * b**2 * (2 * b)**b * t + 1)
        ab = 4 * t * (5 + (b + 2) * e + 2 * b)
        le, lab = e.bit_length(), ab.bit_length()
        lh = 8 * t * t * ((3**(25 + b)).bit_length() + (b + 2) * le)
        ly = (7 * t * b).bit_length() + lh + 3 * le + 2 * lab
        ld = (100 * b * t).bit_length() + 3 * le + lab + 2 * b * ly + 1
        check(le <= 11 * t**3 and lab <= 13 * t**3 and lh <= 192 * t**7 and ly <= 200 * t**7, "intermediate logarithms")
        check(ld <= 8 + 3 * t + 46 * t**3 + 400 * t**9 <= 404 * t**9 <= t**20, "log2 D(t) <= t^20")
        check(le - 1 > b, "E > 2^(t^2)")
    a = 3                                                # toy height: A = T_3(a) = 2^R with R = 2^(2^a)
    big_r = 2**(2**a)
    check(big_r > 183 and (2**big_r)**183 < 2**(big_r**2) and 2**(big_r**2) == 2**(2**(2**(a + 1))), "A^183 < T_3(a + 1)")
    check(20**20 < 2**100, "20^20 < 2^100")
    return {"exact_bits": exact_bits, "bit_bound_range": [2, 64], "tower_stages": [3, 1, 2]}


CO_PARTS = [("jump", co_jump), ("factorial", co_factorial), ("szpiro", co_szpiro), ("constant_zero", co_constant_zero)]


def st_p1_constants(mut=None):
    return run_parts(CO_PARTS, mut)


# ---------------------------------------------------------------------------------------------- p2_class
def int_det(mat):
    """Determinant of a square integer matrix by fraction-free (Bareiss) elimination."""
    m = [list(r) for r in mat]
    n = len(m)
    if n == 0:
        return 1
    sign, prev = 1, 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if m[i][k]), None)
            if swap is None:
                return 0
            m[k], m[swap] = m[swap], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return sign * m[n - 1][n - 1]


def mat_mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def echelon(rows, ncols):
    """Unimodular integer row reduction on the first ncols columns. Returns the reduced rows and the rank."""
    rows = [list(r) for r in rows]
    rank = 0
    for col in range(ncols):
        while True:
            live = sorted((i for i in range(rank, len(rows)) if rows[i][col]), key=lambda i: abs(rows[i][col]))
            if len(live) <= 1:
                break
            for i in live[1:]:
                quo = rows[i][col] // rows[live[0]][col]
                rows[i] = [x - quo * y for x, y in zip(rows[i], rows[live[0]])]
        if live:
            rows[rank], rows[live[0]] = rows[live[0]], rows[rank]
            rank += 1
    return rows, rank


def lattice_basis(rows):
    red, rank = echelon(rows, len(rows[0]))
    return red[:rank]


def kernel_basis(matrix):
    """Basis of the saturated lattice {x in Z^n : x M = 0} for an integer n x r matrix M."""
    n, r = len(matrix), len(matrix[0])
    red, rank = echelon([list(matrix[i]) + [int(i == j) for j in range(n)] for i in range(n)], r)
    return [row[r:] for row in red[rank:]]


def lattice_index(sub, full):
    """[full : sub] for bases of two lattices of equal rank with sub inside full, from the two covolumes."""
    check(len(sub) == len(full), "the two lattices have different ranks")
    if not sub:
        return 1
    num, den = int_det(mat_mul(sub, list(zip(*sub)))), int_det(mat_mul(full, list(zip(*full))))
    check(den > 0 and num % den == 0 and isqrt(num // den)**2 == num // den, "the covolume ratio is not an integer")
    return isqrt(num // den)


def index_triple(cmat, fmat):
    """([L:L_c], [K:K n L_c], [f(L):f(L_c)]) for L = Z^n, L_c = Z^n C and f(x) = x F."""
    image_c = mat_mul(cmat, fmat)
    kernel = kernel_basis(fmat)
    kernel_c = mat_mul(kernel_basis(image_c), cmat) if kernel else []
    return abs(int_det(cmat)), lattice_index(kernel_c, kernel), lattice_index(lattice_basis(image_c), lattice_basis(fmat))


def cl_index_conservation(mut=None):
    full, ker, img = index_triple([[2, 0], [0, 6]], [[1], [1]])        # the prompt's example
    check((full, ker, img) == ((12, 4, 2) if mut == "index" else (12, 6, 2)) and full == ker * img, "12 = 6 * 2")
    rng = random.Random(20261211)
    cases, rank_zero, rank_loss = 0, 0, 0
    while cases < 60:
        n, r = rng.choice((2, 3, 4)), rng.choice((1, 2, 3))
        cmat = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)]
        fmat = [[rng.choice((0, 0, 1, -1, 2)) for _ in range(r)] for _ in range(n)]
        if int_det(cmat) == 0:
            continue
        full, ker, img = index_triple(cmat, fmat)
        check(full == ker * img, "[L:L_c] = [K:K n L_c] [f(L):f(L_c)] fails")
        cases += 1
        rank_zero += all(v == 0 for row in fmat for v in row)
        rank_loss += ker > 1
    f_cost, kappa, eta, beta, budget, hh, alpha = sp.symbols("F kappa eta beta B H alpha")
    log_ji = f_cost - kappa                              # 0 -> K/(K n S^c) -> S/S^c -> J/I -> 0
    gain = (beta + log_ji) - eta                         # log[A:I] = beta + log[J:I], then the readout surjections
    sigma = (beta - budget) if mut == "sigma_sign" else (budget - beta)
    check(sp.expand(gain - (f_cost + budget) + kappa + eta + sigma) == 0, "identity (1)")
    check(sp.expand((gain - (f_cost + hh)).subs(beta, hh - alpha) + kappa + eta + alpha) == 0, "identity (3)")
    return {"random_cases": cases, "with_kernel_defect": rank_loss, "rank_zero_maps": rank_zero, "example": [12, 6, 2]}


def cl_counterexample(mut=None):
    for n in range(1, 31):
        v = (2**n, 3**n)
        con = (6**n * v[0], 6**n * v[1])                 # f_N of the generator of S_N^c = 6^N S_N
        check(gcd(*v) == 1 and con == (12**n, 18**n), "the generator v_N or its constrained multiple")
        g2, g3 = vp(con[0], 2), vp(con[1], 3)            # first coordinate at 2, second coordinate at 3
        check((g2, g3) == (2 * n, 2 * n), "the mixed coordinate readout is not 2N log 6")
        ratio = Fr(36**(2 * n), 36**n * (4**n + 9**n))   # exp(2 (G_N - C_N))
        check(Fr(4**n, 2) < ratio < 4**n, "the margin is not within (N log 2 - (log 2)/2, N log 2)")
        check((ratio <= 1) if mut == "counter_sign" else (ratio > 1), "sign of the margin of the mixed readout")
        check(Fr(36**(2 * n), (12**n * 18**n)**2) == Fr(1, 36**n), "charging both coordinates gives -N log 6")
        check(gcd(*con) == 6**n, "the saturated image line carries exactly the source cost")
        check(con[0] * con[1] == 6**(3 * n), "the one integer divisible by both readouts has size equal to the gain")
        check(v[0]**2 + v[1]**2 < 36**n, "alpha_N < 0 for the target lattice 6^-N Z v_N")
        check(2**g2 * 3**g3 == 6**n * 6**n, "exact conservation G_N = F_N + beta_N in the target normalisation")
    return {"scales": 30, "margin_per_N": "log 2", "both_coordinates_charged": "-N log 6", "normalised_margin": 0}


def hermite_rows(centres, m, ncols):
    """Rows f -> f^[k](b) (Hasse derivatives) on the monomials 1, T, ..., T^(ncols - 1)."""
    return [[comb(n, k) * b**(n - k) if n >= k else 0 for n in range(ncols)] for b in centres for k in range(m)]


def cl_corollaries(mut=None):
    prods = {}
    for m in range(1, 10):
        prod = 1
        for j in range(m):
            prod *= factorial(j)
        prods[m] = prod
        check(abs(int_det([[i**j for j in range(m)] for i in range(m)])) == prod, "det [i^j] is not the product of j!")
        for deg in range(m):                             # T^deg in the binomial basis: forward differences at 0
            coords = [sum((-1)**(j - i) * comb(j, i) * i**deg for i in range(j + 1)) for j in range(m)]
            check(coords[deg] == factorial(deg) and not any(coords[deg + 1:]), "monomials are not triangular with diagonal j!")
        for p in (2, 3, 5, 7):
            check(vp(prod, p) == sum(j // p**l for j in range(m) for l in range(1, 6)), "Legendre length")
    check(prods[5] == (144 if mut == "int_index" else 288) == 2**5 * 3**2, "the index at m = 5 is not 288")
    for d, m in ((3, 3), (3, 4), (2, 5), (5, 2)):        # basis T^i D^j of weight m - j in degree < dm
        check(sum(m - j for j in range(m) for _ in range(d)) == d * comb(m + 1, 2), "tube colength")
        for e in (2, 3):
            check(sum(e * (m - j) for j in range(m) for _ in range(d)) == e * d * comb(m + 1, 2), "ramified pullback")
    tube = [d * comb(4, 2) for d in (3, 1, 2)]           # centres (-1, 0, 1), m = 3, projection a_+ - a_-
    check(tube == ([18, 9, 9] if mut == "tube" else [18, 6, 12]) and tube[0] == tube[1] + tube[2], "18 = 6 + 12")
    for m in (1, 2, 3, 4):                               # the Hasse-jet map is an isomorphism at odd primes
        det = abs(int_det(hermite_rows((-1, 0, 1), m, 3 * m)))
        check(det == 2**(m * m) and det % 3 and det % 5, "the three-centre Hermite determinant is not 2^(m^2)")
    # Unramified extensions are needed in (5): T^3 - 9T satisfies the Z_3-tube of order 4 at 0 without lying in (3, T)^4.
    check(all(((3 * u)**3 - 9 * (3 * u)) % 81 == 0 for u in range(81)), "T^3 - 9T on the Z_3-tube")
    check(min(vp(c, 3) + k for k, c in ((1, -9), (3, 1))) == 3, "T^3 - 9T has weight 3 < 4")
    cube = lambda z: ((z[0]**3 - 3 * z[0] * z[1]**2) % 3, (3 * z[0]**2 * z[1] - z[1]**3) % 3)     # in F_9 = F_3[i]
    check(cube((0, 1)) != (0, 1), "u^3 - u is a unit for u = i in the unramified quadratic extension")
    rng = random.Random(7)
    for n in (3, 4):                                     # Sylvester-Franke
        while True:
            mat = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)]
            if int_det(mat):
                break
        for k in range(1, n + 1):
            subsets = list(itertools.combinations(range(n), k))
            compound = [[int_det([[mat[i][j] for j in cols] for i in rws]) for cols in subsets] for rws in subsets]
            check(int_det(compound) == int_det(mat)**comb(n - 1, k - 1), "Sylvester-Franke")
    return {"int_index_m5": 288, "tube": [18, 6, 12], "hermite_det": "2^(m^2)", "needs_unramified": "T^3-9T, p=3, m=4"}


CL_PARTS = [("index_conservation", cl_index_conservation), ("counterexample", cl_counterexample),
            ("corollaries", cl_corollaries)]


def st_p2_class(mut=None):
    return run_parts(CL_PARTS, mut)


# ----------------------------------------------------------------------------------------------- p2_weil
def polmulmod(a, b, mod, p):
    """Product in F_p[T]/(mod) for a monic modulus given as a coefficient list, lowest degree first."""
    n = len(mod) - 1
    prod = [0] * (2 * n - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                prod[i + j] = (prod[i + j] + x * y) % p
    for k in range(2 * n - 2, n - 1, -1):
        lead = prod[k]
        if lead:
            for j in range(n + 1):
                prod[k - n + j] = (prod[k - n + j] - lead * mod[j]) % p
    return prod[:n]


def polpowmod(a, e, mod, p):
    out = [1] + [0] * (len(mod) - 2)
    while e:
        if e & 1:
            out = polmulmod(out, a, mod, p)
        a = polmulmod(a, a, mod, p)
        e >>= 1
    return out


class SmallField:
    """F_Q = F_p[T]/(mod) with elements coded as base-p integers and a discrete logarithm table."""

    def __init__(self, p, mod):
        self.p, self.r = p, len(mod) - 1
        self.q = p**self.r
        dec = lambda c: [(c // p**i) % p for i in range(self.r)]
        enc = lambda v: sum(d * p**i for i, d in enumerate(v))
        for cand in range(2, self.q):
            seen, cur, base = [1], dec(1), dec(cand)
            while True:
                cur = polmulmod(cur, base, mod, p)
                code = enc(cur)
                if code == 1 or len(seen) >= self.q:
                    break
                seen.append(code)
            if len(seen) == self.q - 1:
                break
        check(len(set(seen)) == self.q - 1 and 0 not in seen, "the modulus does not define a field")
        self.exp, self.log = seen, {code: k for k, code in enumerate(seen)}
        self.neg = [enc([(-d) % p for d in dec(c)]) for c in range(self.q)]

    def add(self, a, b):
        p, out, scale = self.p, 0, 1
        for _ in range(self.r):
            out += ((a % p + b % p) % p) * scale
            a, b, scale = a // p, b // p, scale * p
        return out

    def sub(self, a, b):
        return self.add(a, self.neg[b])

    def mul(self, a, b):
        return 0 if a == 0 or b == 0 else self.exp[(self.log[a] + self.log[b]) % (self.q - 1)]

    def div(self, a, b):
        return 0 if a == 0 else self.exp[(self.log[a] - self.log[b]) % (self.q - 1)]


OMEGA_POW = [(1, 0), (0, 1), (-1, -1)]                   # 1, omega, omega^2 as a + b omega
ei_add = lambda x, y: (x[0] + y[0], x[1] + y[1])
ei_mul = lambda x, y: (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])
ei_conj = lambda x: (x[0] - x[1], -x[1])
ei_norm = lambda x: x[0]**2 - x[0] * x[1] + x[1]**2


def weil_case(mod, mut=None):
    fld = SmallField(7, mod)
    q = fld.q
    chi = lambda x: OMEGA_POW[fld.log[x] % 3]            # a primitive cubic character; chi(0) is never evaluated
    one_minus = [fld.sub(1, x) for x in range(q)]
    check(chi(fld.neg[1]) == (1, 0), "chi(-1) is not 1")
    cubes = Counter(fld.mul(fld.mul(y, y), y) for y in range(q))
    for a in range(q):                                   # 1 + chi(a) + chi-bar(a) cube roots
        expect = 1 if a == 0 else ei_add((1, 0), ei_add(chi(a), ei_conj(chi(a))))[0]
        check(cubes.get(a, 0) == expect, "cube root count")
    jac, mixed = (0, 0), (0, 0)
    for x in range(2, q):                                # codes 0 and 1 are the elements 0 and 1
        jac = ei_add(jac, ei_mul(chi(x), chi(one_minus[x])))
        mixed = ei_add(mixed, ei_mul(chi(x), ei_conj(chi(one_minus[x]))))
    check(ei_norm(jac) == (q + 1 if mut == "wrong_norm" else q), "|J(chi, chi)|^2 is not Q")
    check(mixed == (-1, 0), "J(chi, chi-bar) is not -1")
    n_aff = sum(cubes.get(u, 0) * cubes.get(one_minus[u], 0) for u in range(q))       # x^3 + y^3 = 1
    trace = 2 * jac[0] - jac[1]                          # J + J-bar
    check(n_aff == q + trace - 2, "affine count")
    n_inf = cubes.get(fld.neg[1], 0)                     # (1 : y : 0) with y^3 = -1
    check(n_inf == (1 if mut == "n_inf" else 3), "points at infinity")
    total = n_aff + n_inf
    check(total == q + 1 + trace and (total - q - 1)**2 <= 4 * q, "the Weil bound")
    if q <= 49:                                          # an independent projective point count
        cube = lambda x: fld.mul(fld.mul(x, x), x)
        direct = sum(1 for x in range(q) for y in range(q) if fld.add(cube(x), cube(y)) == 1)
        direct += sum(1 for y in range(q) if fld.add(1, cube(y)) == 0)
        check(direct == total, "direct projective count")
    off, images = (0, 0), set()
    for x in range(2, q):
        ax = fld.mul(x, one_minus[x])
        for y in range(2, q):
            if x == y:
                continue
            u, v = fld.div(x, y), fld.div(one_minus[x], one_minus[y])
            check(u > 1 and v > 1 and u != v, "(u, v) leaves the target set")
            y_back = fld.div(one_minus[v], fld.sub(u, v))
            check(y_back == y and fld.mul(u, y_back) == x, "the inverse formula fails")
            check(fld.mul(u, v) == fld.div(ax, fld.mul(y, one_minus[y])), "x(1-x)/(y(1-y)) is not uv")
            images.add(u * q + v)
            off = ei_add(off, chi(fld.mul(u, v)))
    check(len(images) == (q - 2) * (q - 3), "the substitution is not a bijection")
    check(off == ((1, 0) if mut == "offdiag" else (2, 0)), "the off-diagonal sum is not 2")
    check((q - 2) + off[0] == ei_norm(jac), "diagonal plus off-diagonal is not |J|^2")
    return {"Q": q, "J": list(jac), "points": total, "off_diagonal": 2}


def weil_contrast(mut=None):
    """Auditor's control: on the non-diagonal curve y^2 = x^3 + x + 1 the off-diagonal sum is not constant."""
    sums, offs = [], []
    for mod in ([0, 1], [1, 0, 1], [1, 1, 0, 1]):
        fld = SmallField(7, mod)
        q = fld.q
        values = [fld.add(fld.add(fld.mul(fld.mul(x, x), x), x), 1) for x in range(q)]
        eta = [0 if v == 0 else (1 if fld.log[v] % 2 == 0 else -1) for v in values]      # quadratic character of f(x)
        total = sum(eta)
        points = q + 1 + total                           # one point at infinity
        check((points - q - 1)**2 <= 4 * q, "the Hasse bound fails numerically")
        off = sum(eta[x] * eta[y] for x in range(q) for y in range(q) if x != y)
        check(off == total**2 - sum(e * e for e in eta), "diagonal plus off-diagonal")
        sums.append(total)
        offs.append(off)
    check(sums == [-3, 5, 36] and offs == [2, -24, 956], f"character sums {sums} and off-diagonal sums {offs}")
    check((len(set(offs)) == 1) == (mut == "contrast"), "the off-diagonal sum is constant on a non-diagonal curve")
    check(all(s * s != 7**(r + 1) for r, s in enumerate(sums)), "|S|^2 = Q on a non-diagonal curve")
    return {"curve": "y^2=x^3+x+1", "character_sums": sums, "off_diagonal": offs}


def st_p2_weil(mut=None):
    rows = [weil_case(mod, mut) for mod in ([0, 1], [1, 0, 1], [1, 1, 0, 1])]
    check(rows[0]["J"] == [-1, -3] and [r["points"] for r in rows] == [9, 63, 324], "control values")
    base, power = (1, 3), (1, 0)                         # -J over F_7; Hasse-Davenport is NOT used by the proof
    for row in rows:
        power = ei_mul(power, base)
        minus_j = (-row["J"][0], -row["J"][1])
        check(minus_j in (power, ei_conj(power)), "-J_r is not the r-th power of -J_1")
    return {"cases": rows, "hasse_davenport_holds": True, "frobenius_input_used": False,
            "non_diagonal_contrast": weil_contrast(mut)}


# ------------------------------------------------------------------------------------------- p2_joinmeet
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]       # the response's order 12, 13, 14, 23, 24, 34
HODGE = [[0, -1, 1, -1, 1, 3], [1, 0, -1, -1, -3, -1], [-1, 1, 0, 3, 1, -1],
         [1, 1, 3, 0, 1, 1], [-1, -3, -1, -1, 0, 1], [3, 1, 1, -1, -1, 0]]
FIVE = (1, 2, 3, 4, 0)                                   # the cycle (12345), as images of 0..4
THREE = (1, 2, 0, 3, 4)                                  # the cycle (123)


def p_mul(a, b):
    return tuple(a[b[i]] for i in range(5))              # (a b)(i) = a(b(i))


def p_inv(a):
    out = [0] * 5
    for i, v in enumerate(a):
        out[v] = i
    return tuple(out)


def p_sign(a):
    return (-1)**sum(1 for i in range(5) for j in range(i) if a[j] > a[i])


def closure(gens):
    group, frontier = {tuple(range(5))}, [tuple(range(5))]
    while frontier:
        nxt = []
        for g in frontier:
            for s in gens:
                h = p_mul(s, g)
                if h not in group:
                    group.add(h)
                    nxt.append(h)
        frontier = nxt
    return group


def rho4(perm):
    """The matrix of e_i -> e_perm(i) on the basis b_i = e_i - e_5 of the sum-zero space."""
    mat = [[0] * 4 for _ in range(4)]
    for i in range(4):
        if perm[i] < 4:
            mat[perm[i]][i] += 1
        if perm[4] < 4:
            mat[perm[4]][i] -= 1
    return mat


def wedge2(mat):
    return [[mat[i][k] * mat[j][l] - mat[i][l] * mat[j][k] for (k, l) in PAIRS] for (i, j) in PAIRS]


# Elements of Z[sqrt 5] are pairs (a, b) = a + b sqrt(5).
s5_mul = lambda x, y: (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
s5_add = lambda x, y: (x[0] + y[0], x[1] + y[1])


def s5_apply(mat, vec):
    return [(sum(m * v[0] for m, v in zip(row, vec)), sum(m * v[1] for m, v in zip(row, vec))) for row in mat]


def s5_dot(u, gram, v):
    total = (0, 0)
    for i in range(6):
        for j in range(6):
            if gram[i][j]:
                term = s5_mul(u[i], v[j])
                total = s5_add(total, (gram[i][j] * term[0], gram[i][j] * term[1]))
    return total


def unit_pivot_rank(mat):
    """Eliminate with pivots +-1 only. Returns the number of pivots and whether the remaining rows are zero."""
    mat = [list(r) for r in mat]
    used_rows, used_cols = set(), set()
    while True:
        found = next(((i, j) for i in range(len(mat)) if i not in used_rows
                      for j in range(len(mat[0])) if j not in used_cols and abs(mat[i][j]) == 1), None)
        if found is None:
            break
        i, j = found
        for k in range(len(mat)):
            if k != i and k not in used_rows and mat[k][j]:
                factor = mat[k][j] * mat[i][j]
                mat[k] = [a - factor * b for a, b in zip(mat[k], mat[i])]
        used_rows.add(i)
        used_cols.add(j)
    rest_zero = all(not any(row) for k, row in enumerate(mat) if k not in used_rows)
    return len(used_rows), rest_zero


def jm_hodge(mut=None):
    hodge = [list(r) for r in HODGE]
    if mut == "A_entry":
        hodge[0][5] = 2
    a5 = closure([FIVE, THREE])
    s5 = closure([FIVE, (1, 0, 2, 3, 4)])
    check(len(a5) == 60 and len(s5) == 120 and all(p_sign(g) == 1 for g in a5), "A_5 and S_5")
    check(mat_mul(hodge, hodge) == [[5 * int(i == j) for j in range(6)] for i in range(6)], "A^2 is not 5 I")
    check(sum(hodge[i][i] for i in range(6)) == 0, "trace A")
    gram = [[1 + int(i == j) for j in range(4)] for i in range(4)]
    gram2 = [[gram[i][k] * gram[j][l] - gram[i][l] * gram[j][k] for (k, l) in PAIRS] for (i, j) in PAIRS]
    pairing = [[0] * 6 for _ in range(6)]                # alpha ^ beta = (alpha^T pairing beta) b_1 ^ b_2 ^ b_3 ^ b_4
    for r, (i, j) in enumerate(PAIRS):
        for c, (k, l) in enumerate(PAIRS):
            if len({i, j, k, l}) == 4:
                pairing[r][c] = (-1)**sum(1 for x in range(4) for y in range(x) if (i, j, k, l)[y] > (i, j, k, l)[x])
    check(mat_mul(pairing, hodge) == gram2, "A is not the Hodge operator times sqrt 5 for the Gram matrix I + 11^T")
    for g in s5:
        lam = wedge2(rho4(g))
        left, right = mat_mul(lam, hodge), mat_mul(hodge, lam)
        check(left == [[p_sign(g) * v for v in row] for row in right], "A does not commute up to the sign character")
        check(mat_mul(mat_mul(list(zip(*rho4(g))), gram), rho4(g)) == gram, "the Gram matrix is not invariant")
    return {"A_squared": 5, "commutes_with": "even", "anticommutes_with": "odd", "hodge_sign": 1}


def jm_lines(mut=None):
    a5 = closure([FIVE, THREE])
    gram = [[1 + int(i == j) for j in range(4)] for i in range(4)]
    gram2 = [[gram[i][k] * gram[j][l] - gram[i][l] * gram[j][k] for (k, l) in PAIRS] for (i, j) in PAIRS]
    eps = {g: sum(mat_mul(wedge2(rho4(g)), HODGE)[i][i] for i in range(6)) for g in a5}
    check(all(v % 5 == 0 for v in eps.values()), "tr(Lambda^2 rho(g) A) is not divisible by 5")
    eps = {g: v // 5 for g, v in eps.items()}            # (chi_3 - chi_3')(g) / sqrt 5
    check(Counter(eps.values()) == Counter({0: 36, 1: 12, -1: 12}), "epsilon is not the signed five-cycle label")
    check(all(eps[p_mul(g, g)] == -eps[g] for g in a5 if eps[g]), "a five-cycle and its square have the same label")
    check(Fr(sum(v * v for v in eps.values()), 60) == Fr(2, 5), "the norm of epsilon is not 2/5")
    h_gen = FIVE
    hp_gen = p_mul(p_mul(THREE, FIVE), p_inv(THREE))     # (123)(12345)(123)^-1
    sub_h, sub_hp = closure([h_gen]), closure([hp_gen])
    check(len(sub_h) == 5 and len(sub_hp) == 5 and sub_h & sub_hp == {tuple(range(5))}, "H and H' meet nontrivially")
    check(closure([h_gen, hp_gen]) == a5, "H and H' do not generate A_5")
    normaliser = [g for g in a5 if {p_mul(p_mul(g, x), p_inv(g)) for x in sub_h} == sub_h
                  and {p_mul(p_mul(g, x), p_inv(g)) for x in sub_hp} == sub_hp]
    involution = (0, 4, 3, 2, 1)                         # (25)(34)
    check(sorted(normaliser) == sorted([tuple(range(5)), involution]), "the common normaliser is not {1, (25)(34)}")
    rows = []
    for s in (1, -1):
        c = (2, -s)                                      # c_s = 2 - s sqrt 5
        neg = lambda z: (-z[0], -z[1])
        one = (1, 0)
        w = [one, c, neg(c), one, c, one]
        wp = [neg(c), neg(one), one, one, neg(c), c]
        if mut == "fixed_vec":
            w = [one, c, c, one, c, one]
        check(s5_apply(HODGE, w) == [(5 * s * z[1], s * z[0]) for z in w], "w is not in W_s")
        check(s5_apply(wedge2(rho4(h_gen)), w) == w, "w is not fixed by H")
        check(s5_apply(wedge2(rho4(THREE)), w) == wp, "w' is not the transport of w by (123)")
        check(s5_apply(wedge2(rho4(hp_gen)), wp) == wp, "w' is not fixed by H'")
        minor = s5_add(s5_mul(w[0], wp[1]), neg(s5_mul(w[1], wp[0])))
        check(minor != (0, 0), "the two fixed lines coincide")
        for sub in (sub_h, sub_hp):                      # dim W_s^H from the character (tr Lambda^2 + s sqrt5 eps) / 2
            tr_sum = sum(sum(wedge2(rho4(g))[i][i] for i in range(6)) for g in sub)
            check(tr_sum == 10 and sum(eps[g] for g in sub) == 0, "the fixed line is not one-dimensional")
        lam = wedge2(rho4(involution))
        check(s5_apply(lam, w) == [neg(z) for z in w] and s5_apply(lam, wp) == [neg(z) for z in wp],
              "the involution does not act by -1 on the fixed lines")
        trace_ws = (sum(lam[i][i] for i in range(6)), s * eps[involution])       # twice the trace on W_s
        check(trace_ws == (-2, 0), "the involution does not have trace -1 on W_s")
        ip, n1, n2 = s5_dot(w, gram2, wp), s5_dot(w, gram2, w), s5_dot(wp, gram2, wp)
        check(n1 == n2 and n1[0] > 0 and s5_mul(ip, (0, 1)) == (s * n1[0], s * n1[1]), "inner product is not s / sqrt 5")
        check(tuple(5 * v for v in s5_mul(ip, ip)) == s5_mul(n1, n2), "tr(P_H P_H') is not 1/5")
        rows.append([s, list(n1), list(ip)])
    return {"normaliser": 2, "quotient_dim": 1, "involution_on_lines": -1, "involution_on_quotient": 1,
            "trace_PP": "1/5", "norms": rows, "eps_norm_squared": "2/5"}


def jm_cokernel(mut=None):
    a5 = sorted(closure([FIVE, THREE]))
    hp_gen = p_mul(p_mul(THREE, FIVE), p_inv(THREE))
    sub_h, sub_hp = closure([FIVE]), closure([hp_gen])
    chars = {}
    for g in a5:
        r4 = rho4(g)
        t4 = sum(r4[i][i] for i in range(4))
        g2 = rho4(p_mul(g, g))
        t4sq = sum(g2[i][i] for i in range(4))
        lam = wedge2(r4)
        t6 = sum(lam[i][i] for i in range(6))
        e5 = sum(mat_mul(lam, HODGE)[i][i] for i in range(6)) // 5
        # 1, 3, 3', 4, 5 as (rational part, sqrt 5 part); 5 = Sym^2 - 1 - 4
        chars[g] = [(Fr(1), Fr(0)), (Fr(t6, 2), Fr(e5, 2)), (Fr(t6, 2), Fr(-e5, 2)), (Fr(t4), Fr(0)),
                    (Fr(t4 * t4 + t4sq, 2) - 1 - t4, Fr(0))]
    ident = tuple(range(5))
    check([c[0] for c in chars[ident]] == [1, 3, 3, 4, 5], "degrees")
    for i in range(5):                                   # orthonormality, with (a + b sqrt5)(c + d sqrt5) expanded
        for j in range(5):
            rat = sum(chars[g][i][0] * chars[p_inv(g)][j][0] + 5 * chars[g][i][1] * chars[p_inv(g)][j][1] for g in a5)
            irr = sum(chars[g][i][0] * chars[p_inv(g)][j][1] + chars[g][i][1] * chars[p_inv(g)][j][0] for g in a5)
            check((rat, irr) == (60 * int(i == j), 0), "the five characters are not orthonormal")

    def fixed_dims(sub):
        dims = []
        for i in range(5):
            rat, irr = sum(chars[g][i][0] for g in sub), sum(chars[g][i][1] for g in sub)
            check(irr == 0 and rat % len(sub) == 0, "fixed dimension is not an integer")
            dims.append(int(rat // len(sub)))
        return dims

    d_h, d_hp, d_a, d_j = fixed_dims(sub_h), fixed_dims(sub_hp), fixed_dims({ident}), fixed_dims(set(a5))
    check(d_h == d_hp == [1, 1, 1, 0, 1] and d_a == [1, 3, 3, 4, 5] and d_j == [1, 0, 0, 0, 0], "fixed dimensions")
    mult = [a - x - y + z for a, x, y, z in zip(d_a, d_h, d_hp, d_j)]
    check(mult == ([0, 1, 1, 4, 4] if mut == "QG" else [0, 1, 1, 4, 3]), "Q_G is not 3 + 3' + 4^4 + 5^3")
    dim = sum(m * d for m, d in zip(mult, d_a))
    check(dim == 37 == 60 - 12 - 12 + 1, "dim Q_G is not 37")
    cos_h = sorted({tuple(sorted(p_mul(g, x) for x in sub_h)) for g in a5})
    cos_hp = sorted({tuple(sorted(p_mul(g, x) for x in sub_hp)) for g in a5})
    check(len(cos_h) == 12 and len(cos_hp) == 12, "coset counts")
    idx_h = {g: k for k, coset in enumerate(cos_h) for g in coset}
    idx_hp = {g: k for k, coset in enumerate(cos_hp) for g in coset}
    matrix = [[int(idx_h[g] == k) for k in range(12)] + [int(idx_hp[g] == k) for k in range(12)] for g in a5]
    pivots, rest_zero = unit_pivot_rank(matrix)
    check(pivots == 23 and rest_zero, "the 60 x 24 sum matrix does not have 23 unit Smith factors")
    return {"multiplicities": mult, "dim_QG": dim, "matrix": [60, 24], "rank": pivots, "kernel_rank": 24 - pivots,
            "smith_factors": "all 1"}


def jm_monomial(mut=None):
    """Auditor's control: 3, 3' and 4 are not induced from characters; 5 and the sum 3 + 3' are."""
    a5 = sorted(closure([FIVE, THREE]))
    orders = set()
    for i, g in enumerate(a5):                           # every subgroup of A_5 has at most two generators
        for h in a5[i:]:
            orders.add(len(closure([g, h])))
    expected = {1, 2, 3, 4, 5, 6, 10, 12, 60} | ({20} if mut == "monomial" else set())
    check(orders == expected, f"subgroup orders of A_5 are {sorted(orders)}")
    check(not any(60 // n in (3, 4) for n in orders), "A_5 has a subgroup of index 3 or 4")
    a4 = [g for g in a5 if g[4] == 4]
    v4 = [g for g in a4 if p_mul(g, g) == tuple(range(5))]
    check(len(a4) == 12 and len(v4) == 4, "A_4 and its Klein four-group")
    for g in a5:                                         # chi_5 = (Ind_{V_4} 1 - Ind_{A_4} 1) / 2 = Ind_{A_4} omega
        fixed_points = sum(1 for i in range(5) if g[i] == i)
        fixed_cosets = Fr(sum(1 for x in a5 if p_mul(p_mul(p_inv(x), g), x) in v4), 4)
        r4, r4sq = rho4(g), rho4(p_mul(g, g))
        t4, t4sq = sum(r4[i][i] for i in range(4)), sum(r4sq[i][i] for i in range(4))
        chi5 = Fr(t4 * t4 + t4sq, 2) - 1 - t4
        check((fixed_cosets - fixed_points) / 2 == chi5, "5 is not induced from a cubic character of A_4")
    flip = (0, 4, 3, 2, 1)                               # i -> -i mod 5, the involution (25)(34) of the response
    d5 = closure([FIVE, flip])
    check(len(d5) == 10 and d5 <= set(a5), "the normaliser of C_5 in A_5 is not dihedral of order 10")
    sign = {h: (1 if p_mul(h, h) != tuple(range(5)) or h == tuple(range(5)) else -1) for h in d5}
    values = set()
    for g in a5:                                         # chi_3 + chi_3' = wedge^2 of the standard character
        induced = Fr(sum(sign.get(p_mul(p_mul(p_inv(x), g), x), 0) for x in a5), 10)
        r4, r4sq = rho4(g), rho4(p_mul(g, g))
        t4, t4sq = sum(r4[i][i] for i in range(4)), sum(r4sq[i][i] for i in range(4))
        check(induced == Fr(t4 * t4 - t4sq, 2), "3 + 3' is not induced from the sign character of D_5")
        values.add(int(induced))
    check(values == {6, -2, 0, 1}, f"the induced character takes the values {sorted(values)}")
    power, r = {}, FIVE                                  # chi_3 - chi_3' = +-(Ind_{C_5} lambda - Ind_{C_5} lambda^2)
    for j in range(1, 5):
        power[r] = j
        r = p_mul(FIVE, r)
    ratios = set()
    for g in a5:                                         # sqrt5 (zeta^j + zeta^-j - zeta^2j - zeta^-2j) = 5 (j|5)
        hits = [0] * 5
        for x in a5:
            hits[power.get(p_mul(p_mul(p_inv(x), g), x), 0)] += 1
        check(hits[1] == hits[4] and hits[2] == hits[3], "conjugates of a 5-cycle in C_5 are not closed under inversion")
        other = hits[4] if mut == "c5_power" else hits[2]
        induced = Fr(hits[1] - other, 5)                 # (Ind lambda - Ind lambda^2)(g) / sqrt5
        w2 = wedge2(rho4(g))
        signed = Fr(sum(HODGE[i][k] * w2[k][i] for i in range(6) for k in range(6)), 5)   # (chi_+ - chi_-)(g) / sqrt5
        check(abs(signed) == abs(induced), "chi_3 - chi_3' is not a difference of characters induced from C_5")
        if induced:
            ratios.add(signed / induced)
    check(len(ratios) == 1 and ratios <= {Fr(1), Fr(-1)}, f"the sign of the comparison is not constant: {sorted(ratios)}")
    return {"subgroup_orders": sorted(orders), "index_3_or_4": False, "five_is_monomial": True,
            "sum_3_3prime_is_induced_from_d5_sign": True, "difference_3_3prime_is_induced_from_c5": True}


JM_PARTS = [("hodge", jm_hodge), ("lines", jm_lines), ("cokernel", jm_cokernel), ("monomial", jm_monomial)]


def st_p2_joinmeet(mut=None):
    return run_parts(JM_PARTS, mut)


# --------------------------------------------------------------------------------------------- p2_interp
QUINTIC = [3, 13, -15, -18, -1, 1]                       # h = T^5 - T^4 - 18T^3 - 15T^2 + 13T + 3, lowest degree first
ROOT_DISC = 41959


def frobenius_labels(p):
    """Signs of prod_{a<b} (x_a - x_b) / 41959 for the root orderings x_i = theta^(p^(j i)), j = 1..4."""
    mod = [c % p for c in QUINTIC]
    theta = [0, 1, 0, 0, 0]
    conj = [theta]
    for _ in range(5):
        conj.append(polpowmod(conj[-1], p, mod, p))
    check(conj[5] == theta and conj[1] != theta, f"h is not irreducible modulo {p}")
    labels = []
    for j in range(1, 5):
        order = [conj[(j * i) % 5] for i in range(5)]
        prod = [1, 0, 0, 0, 0]
        for a in range(5):
            for b in range(a + 1, 5):
                prod = polmulmod(prod, [(x - y) % p for x, y in zip(order[a], order[b])], mod, p)
        check(not any(prod[1:]) and (prod[0] - ROOT_DISC) % p * ((prod[0] + ROOT_DISC) % p) == 0,
              "the ordered root difference product is not +-41959")
        labels.append(1 if (prod[0] - ROOT_DISC) % p == 0 else -1)
    return labels


def minors_gcd(mat, k):
    total = 0
    for rws in itertools.combinations(range(len(mat)), k):
        for cols in itertools.combinations(range(len(mat[0])), k):
            total = gcd(total, int_det([[mat[i][j] for j in cols] for i in rws]))
    return total


def in_labels(mut=None):
    tt = sp.Symbol("T")
    hpoly = sum(c * tt**k for k, c in enumerate(QUINTIC))
    check(sp.discriminant(hpoly, tt) == ROOT_DISC**2 and sp.isprime(ROOT_DISC), "disc h is not 41959^2")
    raw = {p: frobenius_labels(p) for p in (5, 7, 11)}
    for p, lab in raw.items():
        check(lab == [lab[0], -lab[0], -lab[0], lab[0]], f"the power pattern at {p} is not (e, -e, -e, e)")
    claimed = {5: -1, 7: -1 if mut == "label7" else 1, 11: -1}        # the response's primitive signs
    orientation = raw[5][0] * claimed[5]                 # one global sign: the choice of sqrt(disc h)
    check(all(raw[p][0] == orientation * claimed[p] for p in claimed), "the primitive signs at 5, 7, 11 are not (-, +, -)")
    return {"raw_primitive": [raw[p][0] for p in (5, 7, 11)], "orientation": orientation, "claimed": [-1, 1, -1],
            "power_pattern": "(e,-e,-e,e,0)"}


def in_hermite(mut=None):
    labels = {5: [-1, 1, 1, -1, 0], 7: [1, -1, -1, 1, 0]}
    rows_out = []
    for m in (1, 2, 3):
        n = 3 * m
        herm = hermite_rows((-1, 0, 1), m, n)
        check(abs(int_det(herm)) == (3**(m * m) if mut == "hermite" else 2**(m * m)), "|det H_m| is not 2^(m^2)")
        centre_index = {-1: 0, 0: 1, 1: 2}
        sel = []
        for p in (5, 7):
            for j in range(5):
                for k in range(m):
                    row = [0] * n
                    row[centre_index[labels[p][j]] * m + k] = 1
                    sel.append(row)
        emat = mat_mul(sel, herm)                        # E = R H_m, rows (p, j, k) -> P^[k](eps(g_p^j))
        direct = [hermite_rows((labels[p][j],), m, n)[k] for p in (5, 7) for j in range(5) for k in range(m)]
        check(emat == direct, "E is not the jet evaluation matrix")
        rtr = mat_mul(list(zip(*sel)), sel)
        check(rtr == [[(4, 2, 4)[i // m] * int(i == j) for j in range(n)] for i in range(n)], "R^T R")
        check(int_det(mat_mul(list(zip(*emat)), emat)) == 2**(2 * m * m + 5 * m), "covol(E A_m)^2 is not 2^(2m^2 + 5m)")
        dmat = [[comb(c, k) * (1 - (-1)**(c - k)) if c >= k else 0 for c in range(n)] for k in range(m)]
        check(dmat == [[x - y for x, y in zip(herm[2 * m + k], herm[k])] for k in range(m)], "d_m")
        check(minors_gcd(dmat, m) != 0, "d_m does not have rank m")
        check([row[1] for row in dmat] == [2] + [0] * (m - 1), "d_m(T) is not (2, 0, ..., 0)")
        for p in (5, 7):                                 # row j = 1 minus row j = 2 at p is eps_p d_m
            block = emat[(0 if p == 5 else 5 * m):]
            delta = [[x - y for x, y in zip(block[k], block[m + k])] for k in range(m)]
            check(delta == [[labels[p][0] * v for v in row] for row in dmat], "Delta_p is not eps_p d_m")
        rows_out.append([m, m * m, 2 * m * m + 5 * m])
    d3 = [[comb(c, k) * (1 - (-1)**(c - k)) if c >= k else 0 for c in range(9)] for k in range(3)]
    divisors = [minors_gcd(d3, k) for k in (1, 2, 3)]
    smith = [divisors[0], divisors[1] // divisors[0], divisors[2] // divisors[1]]
    check(smith == ([2, 2, 2] if mut == "smith" else [2, 2, 4]), "the Smith factors of d_3 are not (2, 2, 4)")
    full, signed = vp(int_det(hermite_rows((-1, 0, 1), 3, 9)), 2), sum(vp(v, 2) for v in smith)
    check((full, signed, full - signed) == (9, 4, 5), "9 = 4 + 5")
    return {"rows": rows_out, "smith_d3": smith, "two_adic_lengths": [9, 4, 5]}


def in_mixed(mut=None):
    labels = {5: [-1, 1, 1, -1, 0], 7: [1, -1, -1, 1, 0]}
    for lab in labels.values():
        moved2 = [lab[(2 * j) % 5 - 1] for j in range(1, 6)]         # rows j -> 2j
        check(sorted((2 * j) % 5 for j in range(1, 6)) == [0, 1, 2, 3, 4], "degree two does not permute the rows")
        check(moved2[0] - moved2[1] == -(lab[0] - lab[1]), "degree two does not negate the signed difference")
        moved5 = [lab[(5 * j) % 5 - 1] for j in range(1, 6)]         # rows j -> 5j
        check(moved5 == [0] * 5, "degree five does not select the zero-label rows")
    e5, e7 = labels[5][0], labels[7][0]
    kernel = lambda x, y: 5 * x * y                      # (chi_3 - chi_3')(g) (chi_3 - chi_3')(h) = 5 eps(g) eps(h)
    check(kernel(e5, e7) == -5, "K at (5, 7) is not -5")
    check(kernel(1, 1) - kernel(1, -1) - kernel(-1, 1) + kernel(-1, -1) == 20, "mixed second difference")
    check(kernel(-e5, -e7) == kernel(e5, e7), "K is not even under the simultaneous swap")
    bil = lambda pf, qf, ep, eq: (pf(ep) - pf(-ep)) * (qf(eq) + qf(-eq) - 2 * qf(0))
    lin, quad = (lambda x: x), (lambda x: x * x)
    value = bil(lin, quad, e5, e7)
    check(value == (4 if mut == "mixed" else -4) and value == 4 * e5 * e7**2, "B_{5,7}(T, T^2) is not -4")
    check(bil(lin, quad, -e5, -e7) == -value, "B is not odd under the simultaneous swap")
    check(bil(lin, quad, 0, e7) == 0 and bil(lin, quad, e5, 0) == 0, "B does not collapse under degree five")
    p0 = ROOT_DISC
    tt = sp.Symbol("T")
    hpoly = sum(c * tt**k for k, c in enumerate(QUINTIC))
    claim = sp.Poly((tt + 12190) * (tt + 16862) * (tt + 4302)**3, tt, modulus=p0)
    check(sp.Poly(hpoly, tt, modulus=p0) == claim, "factorisation of h modulo 41959")
    check(len({(-12190) % p0, (-16862) % p0, (-4302) % p0}) == 3, "the three roots modulo 41959 are not distinct")
    value_at = int(hpoly.subs(tt, -4302))
    check(vp(value_at, p0) == (2 if mut == "ram" else 1), "v(h(-4302)) is not 1")
    # 3 and 3' restricted to the inertia group C_3: a 3-cycle has character 0, so the invariants have dimension 1
    check((3 + 0 + 0) // 3 == 1, "inertia invariants")
    return {"K_5_7": -5, "second_difference": 20, "B_5_7": -4, "ramified_prime": p0, "v_h_at_triple_root": 1}


IN_PARTS = [("labels", in_labels), ("hermite", in_hermite), ("mixed", in_mixed)]


def st_p2_interp(mut=None):
    return run_parts(IN_PARTS, mut)


# ------------------------------------------------------------------------------------------------- atlas
SLOPES = {"x3-x_p2": "7/8", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"}
TRAPS = {"ZX2": "0", "shear_quartic": "0", "8w4_Q": "0", "U2U-3U": "0", "cm_E0xE0": "0"}
MIXED_GAIN, MIXED_COST = "2*m*log(6)", "m*log(6)+log(4^m+9^m)/2"
SMUGGLED = ["UNPROVED_LOWER_BOUND_SMUGGLED"]


def atlas_spec(sid, **fields):
    spec = {"id": sid, "claim_type": "exploration", "scope": "unconditional", "prime_additive": "none",
            "jet_symbol": "m", "gain_expr": None, "cost_expr": None, "certified_symbols": {}, "invariants": None,
            "wild_slopes": None, "trap_gains": None, "offset_11a1_X1583": None, "assumed_lower_bounds": []}
    spec.update(fields)
    return spec


# (candidate, expected exit code, expected verdict, expected codes, substring of an expected note or None)
ATLAS_P1 = [
    (atlas_spec("p1-ff-disc-mw-declared", claim_type="positivity", scope="conditional",
                gain_expr="m*(2*q-2+nS+2*d)", cost_expr="m*psi", certified_symbols={"d": "residue_count_d"},
                assumed_lower_bounds=["nS >= psi+2-2*q", "q >= 0", "psi >= 0"]),
     0, "NOT_YET_REFUTED", [], "conditional on the declared lower bounds"),
    (atlas_spec("p1-ff-disc-unconditional", claim_type="positivity", gain_expr="m*(2*q-2+nS+2*d)", cost_expr="m*psi",
                certified_symbols={"d": "residue_count_d"}), 0, "CONDITIONAL_ON_LOWER_BOUND", SMUGGLED, None),
    (atlas_spec("p1-dyadic-lattice-slopes", claim_type="invariant", wild_slopes=SLOPES, trap_gains={"8w4_Q": "0"}),
     0, "NOT_YET_REFUTED", [], None),
    (atlas_spec("p1-stable-plus-swan12-mutation", claim_type="invariant", wild_slopes=dict(SLOPES, **{"x3-x_p2": "3/4"})),
     1, "KILLED", ["WILD_SLOPE_MISMATCH"], None),
    (atlas_spec("p1-stable-descent-8w4-mutation", claim_type="invariant", trap_gains={"8w4_Q": "2*log(2)"}),
     1, "KILLED", ["FALSE_POSITIVE_ON_TRAP"], None),
    (atlas_spec("p1-metric-only-invariant", claim_type="invariant", invariants={"gl2z": "Abs(a*d-b*c)"}),
     0, "NOT_YET_REFUTED", [], None),
    (atlas_spec("p1-signed-trace-readout", claim_type="invariant", invariants={"gl2z": "a+d"}),
     1, "KILLED", ["BASIS_DEPENDENT"], None),
    (atlas_spec("p1-forms-implies-disc", claim_type="positivity", gain_expr="0*m", cost_expr="m*log(9)"),
     1, "KILLED", ["CONSERVATION_COLLAPSE"], None),
    (dict(atlas_spec("p1-invalid-extra-key", claim_type="invariant", wild_slopes=SLOPES), extra=1), 2, "INVALID", [], None),
]
ATLAS_P2 = [
    (atlas_spec("p2-class-conservation", claim_type="conservation", prime_additive="valuation_linear",
                gain_expr="F+beta-kappa-eta", cost_expr="F+beta"), 0, "NOT_YET_REFUTED", [], None),
    (atlas_spec("p2-class-as-positivity", claim_type="positivity", gain_expr="m*(F+beta)", cost_expr="m*(F+beta)"),
     1, "KILLED", ["CONSERVATION_COLLAPSE"], None),
    (atlas_spec("p2-mixed-readout-vallinear", claim_type="positivity", prime_additive="valuation_linear",
                gain_expr=MIXED_GAIN, cost_expr=MIXED_COST), 1, "KILLED", ["CONSERVATION_COLLAPSE"], None),
    (atlas_spec("p2-mixed-readout-untyped", claim_type="positivity", gain_expr=MIXED_GAIN, cost_expr=MIXED_COST),
     0, "NOT_YET_REFUTED", [], None),
    (atlas_spec("p2-mixed-readout-nonlinear", claim_type="positivity", prime_additive="nonlinear",
                gain_expr=MIXED_GAIN, cost_expr=MIXED_COST), 0, "NOT_YET_REFUTED", [], "Lane C class theorem is OPEN"),
    (atlas_spec("p2-mixed-readout-fully-charged", claim_type="positivity", gain_expr=MIXED_GAIN,
                cost_expr="m*log(12)+m*log(18)"), 1, "KILLED", ["CONSERVATION_COLLAPSE"], None),
    (atlas_spec("p2-signed-tube-linear-gain", claim_type="positivity", gain_expr="m*h", cost_expr="s*m*(m+1)/2",
                certified_symbols={"s": "residue_count_d"}), 1, "KILLED", ["CONSERVATION_COLLAPSE"], None),
    (atlas_spec("p2-cp-delta-unconditional", claim_type="positivity", gain_expr="delta*m", cost_expr="0*m"),
     0, "CONDITIONAL_ON_LOWER_BOUND", SMUGGLED, None),
    (atlas_spec("p2-cp-delta-declared", claim_type="positivity", scope="conditional", gain_expr="delta*m",
                cost_expr="0*m", assumed_lower_bounds=["delta > 0"]), 0, "NOT_YET_REFUTED", [],
     "conditional on the declared lower bounds"),
    (atlas_spec("p2-jacobi-frobenius-free", claim_type="exploration", trap_gains=TRAPS), 0, "NOT_YET_REFUTED", [], None),
]


def run_atlas(candidates):
    """Screen every candidate with the atlas checker. Rows: [id, exit code, verdict, codes, notes, details]."""
    rows, procs = [], []
    with tempfile.TemporaryDirectory(prefix="fable_w15r_atlas_") as tmp:
        try:
            for spec, *_ in candidates:
                path = os.path.join(tmp, spec["id"] + ".json")
                with open(path, "w", encoding="utf-8") as handle:
                    json.dump(spec, handle, sort_keys=True)
                cmd = ["uv", "run", "--offline", "--with", "sympy", "python3", "-B", ATLAS_CHECKER, "--screen", path]
                procs.append((spec["id"], subprocess.Popen(cmd, cwd=REPO, stdout=subprocess.PIPE,
                                                           stderr=subprocess.PIPE, text=True)))
            for sid, proc in procs:
                out, _ = proc.communicate(timeout=14)
                lines = [ln for ln in out.splitlines() if ln.strip()]
                check(lines, f"the atlas checker printed nothing for {sid}")
                if proc.returncode == 2:
                    check(lines[-1].startswith("[INVALID] SpecError"), f"unexpected exit 2 output for {sid}")
                    rows.append([sid, 2, "INVALID", [], [], [lines[-1].split(":")[0]]])
                else:
                    data = json.loads(lines[-1])
                    check(data["id"] == sid, "the checker reported a different candidate")
                    rows.append([sid, proc.returncode, data["verdict"], data["codes"], data["notes"], data["details"]])
        finally:
            for _, proc in procs:
                if proc.poll() is None:
                    proc.kill()
    return rows


def compare_atlas(rows, candidates, mut=None):
    check(len(rows) == len(candidates), "a screen result is missing")
    for k, (row, (spec, code, verdict, codes, note)) in enumerate(zip(rows, candidates)):
        if mut == "expect_flip" and k == 0:
            code, verdict = 1, "KILLED"
        check(row[:4] == [spec["id"], code, verdict, codes], f"atlas screen {spec['id']} returned {row[1:4]}")
        check(note is None or any(note in text for text in row[4]), f"atlas screen {spec['id']} lacks the note {note!r}")
        check(set(spec) == set(atlas_spec("x")) or verdict == "INVALID", "a compliant candidate must have exactly 13 keys")


def st_atlas_p1(mut=None, rows=None):
    rows = run_atlas(ATLAS_P1) if rows is None else rows
    compare_atlas(rows, ATLAS_P1, mut)
    return {"screens": rows, "checker_sha256": PINNED[ATLAS_CHECKER][1]}


def st_atlas_p2(mut=None, rows=None):
    rows = run_atlas(ATLAS_P2) if rows is None else rows
    compare_atlas(rows, ATLAS_P2, mut)
    return {"screens": rows, "checker_sha256": PINNED[ATLAS_CHECKER][1]}


# ----------------------------------------------------------------------------------------------- novelty
W16_LEAN = "attacks/lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean"
AUDIT_A = "attacks/wave-15r/opus_audit_w15r_01_05_p0_reset.md"
AUDIT_B = "attacks/wave-15r/opus_audit_w15r_06_10_p0_reset.md"
TESTC_LEAN = "attacks/lean_direct/Wave10_CoreEngine_TestC_RankLoss_Analysis.lean"
THREE_PILLAR = "attacks/wave-12/astra_w12_three_pillar_common_object.md"
W15R_01 = "attacks/wave-15r/private-response-archive/prompt_w15r_01_response.md"
W15R_08 = "attacks/wave-15r/private-response-archive/prompt_w15r_08_response.md"
# Parallel-room responses of the same wave are not under version control. They are identified by size and
# SHA-256; the third entry is the committed audit whose custody table holds the same receipt.
PARALLEL = {
    W15R_01: (23463, "f3041cbea576b4041d5ce8550386667400980587f2807000f44667d31bbccd31", AUDIT_A),
    W15R_08: (21742, "28f857eaa9204ba6f390a51d90b4a62a1109bb86b6a5cf7b36204185941d2d5a", AUDIT_B),
}
# Anchor kinds, and whether the literal must be in the tree of the audit pin (checked by the pin stage):
#   corpus    committed prior art                               prompt    control supplied by an audited prompt
#   atlas     Standing Calibration Atlas, already at the pin    refresh   Atlas text added by the refresh after the pin
#   post-pin  committed after the pin                           parallel  parallel-room response, not under version control
AT_PIN = {"corpus": True, "prompt": True, "atlas": True, "refresh": False, "post-pin": False, "parallel": False}
# (kind, file, literal)
NOVELTY = [
    ("corpus", "attacks/wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md", "proves `FormsLe m A h` for every $h$"),
    ("corpus", "attacks/wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md", "$P.\\mathrm{DiscLe}(h)\\iff\\log c\\le h$"),
    ("corpus", "attacks/wave-06/josebrox_repo_recheck_astra.md", "MW1 gives $|\\sigma^2|\\le 2q-2+s$"),
    ("corpus", "attacks/lean_direct/DirectArrow_Fable_RemainingArchive.lean",
     "theorem sharpMordell_ack_le_nestedBound (m r s : ℕ) (hm : m ≤ 21) :"),
    ("corpus", "attacks/lean_direct/DirectArrow_E09Joint_Abc_To_SzpiroSharp.lean",
     "have hidx : (36 * m + 40) + 2 = 36 * m + 42 := by omega"),
    ("corpus", "attacks/wave-06/alpoge_post_reread_carbon.md", "\\frac{1}{n+1} = \\frac{1}{36m+41}"),
    ("corpus", "attacks/wave-10/fable_audit_w10_05_06.md", "This is a correct written proof of a known result."),
    ("corpus", "attacks/wave-10/astra_w10_testc_rankloss.md", "a=[L:L_c],\\quad b=[K:K\\cap L_c],\\quad c=[I:f(L_c)]."),
    ("corpus", "attacks/wave-10/astra_w10_testc_rankloss.md",
     "\\boxed{\\log D+\\log V_0-H-C=-\\log b-\\log(d_c/D)-h-e.}"),
    ("corpus", TESTC_LEAN, "theorem margin_identity (I Λ : Submodule ℤ E) [DiscreteTopology Λ] (h : I ≤ Λ)"),
    ("corpus", TESTC_LEAN, "theorem carried_product {A B : Type*} [AddCommGroup A] [AddCommGroup B]"),
    ("corpus", "attacks/checks/carbon_audit_w11_p07_p12_check.py", "(t_sym + 12190) * (t_sym + 16862) * (t_sym + 4302)**3"),
    ("corpus", "attacks/wave-10/fable_audit_w10_05_06.md", "Every permutation character is blind to $5A$ against $5B$"),
    ("corpus", THREE_PILLAR, "**Sharp obstruction to a single Cartesian unit ball.** At $m=4$, $8\\omega^4$ fails downstairs"),
    ("corpus", THREE_PILLAR, "cannot be tensor powers of a single pullback-reflecting unit ball"),
    ("corpus", "attacks/wave-11/fable_w11_full_hindsight_rereview.md", "`IsIntegralForm` is multiplicative"),
    ("corpus", "attacks/wave-13/fable_audit_w13_p01_p06_swarm.md", "The two-point Hermite determinant is $\\pm2^{m^2}$"),
    ("corpus", "attacks/wave-01/front3_fable.md",
     "$x-x'=\\sqrt5(1_{5A}-1_{5B})=\\operatorname{Ind}_{C_5}^{A_5}(\\lambda-\\lambda^2)$"),
    ("corpus", "attacks/wave-03/fable_unified_breakthrough.md", "$P=x+x'=\\operatorname{Ind}_{D_5}\\varepsilon$"),
    ("parallel", W15R_01, "## **OPEN — literal positive-genus function-field disc inequality**"),
    ("parallel", W15R_08, "then membership in the class requires"),
    ("prompt", P1, "the least $k$ admitting $p^k\\omega^{\\otimes m}$ in the base-field `IsIntegralForm` lattice is $\\lceil m\\alpha\\rceil$"),
    ("prompt", P1, "the extremal DVR has $\\nu(2)=8$ and $\\nu(\\partial u/u)\\ge7$"),
    ("prompt", P1, "Stable rate plus Swan/12 gives $3/4$ on the first curve"),
    ("prompt", P1, "$T_6(1000k^8+4)<\\mathrm{constantZero}(k)<T_6(1000k^8+5)$"),
    ("prompt", P1, "$K_{B'}+S' = \\pi^*(K_B+S)+R_{\\rm good}$"),
    ("prompt", P1, "On the moving four-pointed line $(\\infty;0,1,t^m)$"),
    ("prompt", P2, "recover $[L:L_c]=[K:K\\cap L_c]\\,[f(L):f(L_c)]$"),
    ("prompt", P2, "so the colength is $d\\binom{m+1}{2}$"),
    ("prompt", P2, "At $p=5,7,11$ the primitive signs are $-,+,-$"),
    ("prompt", P2, "Prove $J(\\chi,\\chi)\\overline{J(\\chi,\\chi)}=Q$ by two-variable orthogonality or Parseval"),
    ("prompt", P2, "indices 12 and 288, det 512, jet length 18, three power orbits, #C(F7)=9"),
    ("post-pin", W16_LEAN, "theorem holomorphic_forms_do_not_imply_disc :"),
    ("post-pin", W16_LEAN, "theorem wild_strict_ideal_power"),
    ("post-pin", AUDIT_A, "01's $\\psi$ theorem is MW1 and its abc bridge is Module #90"),
    ("post-pin", AUDIT_B, "**08 closes the OPEN Lane-C class theorem (SI-09).**"),
    ("post-pin", AUDIT_B, "i.e. it *is* Frobenius"),
    ("post-pin", AUDIT_B, "join–meet permutation traces identify $5A$ and $5B$"),
    ("post-pin", "attacks/wave-16/w16_foundational_attack_plan.md", "is a quadratic reformulation of"),
    ("post-pin", "attacks/wave-16/w16_foundational_attack_plan.md",
     "ruling out an ordinary integral line whose tensor powers generate all $I_m$"),
    ("post-pin", "attacks/wave-16/carbon_w16_bulk_coupling_5point_gate.md", "(0, 1, 1, 4, 3)\\; [(C_5, C_5'),\\,\\dim 37]"),
    ("post-pin", "attacks/wave-16/opus_w16_adelic_witness_defect_and_ectrl.md", "The graded jump survives."),
    ("post-pin", "attacks/wave-16/opus_audit_w16_6p2_and_carbon_crosscheck.md", "The wall is open but abelian."),
    ("atlas", ATLAS_MD, "is the OPEN Lane-C class theorem"),
    ("atlas", ATLAS_MD, "the full calibration without base Frobenius (W15R-09) is OPEN"),
    ("atlas", ATLAS_MD, "The Dedekind join-meet cokernel test is OPEN (Lane C)"),
    ("atlas", ATLAS_MD, "REJECT over Q (3 < 5 = `ceil(5m/4)`), ACCEPT over the good field"),
    ("atlas", ATLAS_MD, "Hermite determinant `prod(b_k - b_i)^(m^2)` = 2^16 for b = (-1, 0, 1)"),
    ("refresh", ATLAS_MD, "graded jump `I_1^8 != I_8`"),
    ("refresh", ATLAS_MD, "ordinary tensor-power line bundles"),
]


def st_novelty(mut=None):
    anchors = list(NOVELTY)
    if mut == "missing_anchor":
        anchors.append(("corpus", "attacks/wave-10/fable_audit_w10_05_06.md", "the Class Conservation Theorem of W15R-6P2"))
    rows, cache = [], {}
    for kind, rel, needle in anchors:
        check(kind in AT_PIN, f"unknown anchor kind {kind}")
        if rel not in cache:
            cache[rel] = read_text(rel).split("\n")
        hits = [n for n, line in enumerate(cache[rel], 1) if needle in line]
        check(hits, f"prior-art anchor missing in {rel}: {needle!r}")
        rows.append([kind, rel, hits[0]])
    for rel, (size, digest, audit) in sorted(PARALLEL.items()):
        data = read_bytes(rel)
        if mut == "parallel_drift" and rel == W15R_08:
            data += b"\n"
        check(len(data) == size and sha256_bytes(data) == digest, f"the parallel-room response {rel} changed")
        check(f"| {size} | `{digest}` |" in read_text(audit), f"{audit} does not hold the receipt of {rel}")
    return {"anchors": rows, "counts": dict(sorted(Counter(r[0] for r in rows).items())),
            "parallel": {rel: [size, digest] for rel, (size, digest, _) in sorted(PARALLEL.items())}}


# ---------------------------------------------------------------------------------------------- pin tree
def git(*args):
    """Run git on the repository; returns (exit code, stdout bytes)."""
    try:
        proc = subprocess.run(["git", "-C", str(REPO), *args], capture_output=True, timeout=10)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise CheckFailure(f"git is not usable here: {exc}") from exc
    return proc.returncode, proc.stdout


def blob_id(data):
    """The git object name of a file with this content (SHA-1 object format)."""
    return hashlib.sha1(b"blob %d\x00" % len(data) + data).hexdigest()


def st_pin(mut=None):
    """Compare the working tree with the tree of the audit pin: inputs identical, anchors on the recorded side."""
    code, out = git("rev-parse", "--verify", "--quiet", AUDIT_PIN + "^{commit}")
    check(code == 0 and out.decode().strip() == AUDIT_PIN, "the audit pin is not in the history of this repository")
    untracked = [R1, R2, TAR] + sorted(PARALLEL)
    paths = sorted({rel for _, rel, _ in NOVELTY} | set(PINNED) | set(untracked))
    code, out = git("ls-tree", "-r", "-z", AUDIT_PIN, "--", ARCHIVE, *paths)
    check(code == 0, "git ls-tree failed on the audit pin")
    tree = {}
    for item in out.decode("utf-8").split("\x00"):
        if item:
            meta, path = item.split("\t", 1)
            tree[path] = meta.split()[2]
    # 1. the prompts, the preflight and the 41 archive files are byte-identical to the pin tree
    identical = [P1, P2, PREFLIGHT] + sorted(f"{ARCHIVE}/{p.name}" for p in (REPO / ARCHIVE).glob("*.lean"))
    for rel in identical:
        data = read_bytes(rel)
        if mut == "input_drift" and rel == P1:
            data += b"\n"
        check(tree.get(rel) == blob_id(data), f"{rel} differs from the tree of the audit pin")
    check(sum(1 for path in tree if path.startswith(ARCHIVE + "/")) == 41, "the pin tree does not hold 41 archive files")
    # 2. the responses, the TAR and the parallel-room responses are not in the pin tree: custody is by SHA-256 only
    check(not any(rel in tree for rel in untracked), "an input recorded as not under version control is in the pin tree")
    # 3. the atlas and its checker had the recorded receipts at the pin
    for rel, (size, digest) in sorted(ATLAS_AT_PIN.items()):
        code, blob = git("show", f"{AUDIT_PIN}:{rel}")
        check(code == 0 and len(blob) == size and sha256_bytes(blob) == digest, f"pin-time receipt mismatch for {rel}")
    # 4. every prior-art literal lies on the side of the pin that its kind records
    sides, blobs = [], {}
    for kind, rel, needle in NOVELTY:
        if rel not in tree:
            at_pin = False
        elif tree[rel] == blob_id(read_bytes(rel)):
            at_pin = needle in read_text(rel)
        else:
            if rel not in blobs:
                code, blob = git("show", f"{AUDIT_PIN}:{rel}")
                check(code == 0, f"git show failed for {rel} at the audit pin")
                blobs[rel] = blob.decode("utf-8")
            at_pin = needle in blobs[rel]
        if mut == "pin_side" and needle.startswith("graded jump"):
            at_pin = not at_pin
        check(at_pin == AT_PIN[kind], f"{rel}: {needle!r} is {'in' if at_pin else 'not in'} the pin tree, but its kind is {kind}")
        sides.append(at_pin)
    return {"audit_pin": AUDIT_PIN, "identical_inputs": len(identical), "not_under_version_control": untracked,
            "changed_since_pin": sorted(blobs), "anchors_at_pin": sum(sides), "anchors_after_pin": len(sides) - sum(sides)}


# ----------------------------------------------------------------------------------------------- privacy
def privacy_patterns():
    sl = "/"
    return [sl + "Users" + sl, sl + "Volumes" + sl, sl + "tmp" + sl, sl + ".vol" + sl, "sandbox" + ":", "artus" + "@",
            "lyt" + "iq", "perci" + "vio", "operator" + "@"]


# Lines, bytes and SHA-256 of the Lean 4.34.1 candidate source that the report prints in its one `lean` fence.
LEAN_CANDIDATES = [135, 7058, "4808c06dd2ddbc11f4a6a8eec5047bc6993a40af2a71af24159b8c5e76fa8789"]


def lean_block(text):
    found = re.findall(r"^```lean\n(.*?\n)```$", text, re.S | re.M)
    check(len(found) == 1, f"expected one Lean fence, found {len(found)}")
    raw = found[0].encode("utf-8")
    return [found[0].count("\n"), len(raw), sha256_bytes(raw)]


def lean_block_control(mut=None):
    sample = "theorem t : 1 + 1 = 2 := rfl\n"
    shown = sample.replace("2", "3") if mut == "lean_block" else sample
    check(lean_block("text\n```lean\n" + shown + "```\n") == [1, len(sample), sha256_bytes(sample.encode("utf-8"))],
          "a changed Lean fence passes the comparison")
    return True


def st_privacy(mut=None):
    lean_block_control(mut)
    if (REPO / REPORT).exists():
        check(lean_block(read_text(REPORT)) == LEAN_CANDIDATES, "the Lean fence in the report is not the compiled source")
    patterns = [p.lower() for p in privacy_patterns()]
    targets = [REPO / SELF]
    if (REPO / REPORT).exists():
        targets.append(REPO / REPORT)
    targets += sorted((REPO / "wiki/inbox").glob("*_fable-w15r-6pro_lane-d-c-p0-audit_*.md"))
    hits = 0
    with tempfile.TemporaryDirectory(prefix="fable_w15r_privacy_") as tmp:
        if mut == "plant":
            planted = Path(tmp) / "planted.md"
            planted.write_text("see " + privacy_patterns()[4] + "report\n", encoding="utf-8")
            targets.append(planted)
        for path in targets:
            text = path.read_text(encoding="utf-8").lower()
            hits += sum(text.count(p) for p in patterns)
    check(hits == 0, f"privacy scan found {hits} hit(s)")
    note("privacy scan of " + ", ".join(p.name for p in targets))
    return {"patterns": len(patterns), "hits": 0, "lean_candidates": LEAN_CANDIDATES}


# ------------------------------------------------------------------------------------------------ driver
STAGES = [("custody", st_custody), ("archive", st_archive), ("p1_ff", st_p1_ff), ("p1_dyadic", st_p1_dyadic),
          ("p1_forms", st_p1_forms), ("p1_constants", st_p1_constants), ("p2_class", st_p2_class),
          ("p2_weil", st_p2_weil), ("p2_joinmeet", st_p2_joinmeet), ("p2_interp", st_p2_interp),
          ("atlas_p1", st_atlas_p1), ("atlas_p2", st_atlas_p2), ("novelty", st_novelty), ("pin", st_pin),
          ("privacy", st_privacy)]
STAGE_FN = dict(STAGES)
ALWAYS_RUN = {"privacy"}                                 # its targets are the deliverables, not pinned inputs
STAGE_SECONDS = 15
DEFAULT_CHECKPOINT = os.path.join(tempfile.gettempdir(), "fable_audit_w15r_6p1_6p2_ckpt.json")
QUIET = False


def note(text):
    if not QUIET:
        print(text, file=sys.stderr)


def inputs_digest():
    """One hash over every file the stages read: pinned inputs, the archive, the prior-art files and this script."""
    rels = set(PINNED) | {SELF} | {rel for _, rel, _ in NOVELTY}
    rels |= {f"{ARCHIVE}/{p.name}" for p in (REPO / ARCHIVE).glob("*.lean")}
    return sha256_bytes(canon({rel: sha256_bytes(read_bytes(rel)) for rel in sorted(rels)}).encode())


def atomic_write(path, payload):
    partial = str(path) + ".partial"
    with open(partial, "w", encoding="utf-8") as handle:
        handle.write(canon(payload) + "\n")
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(partial, path)


def _alarm(signum, frame):
    raise StageTimeout(f"stage exceeded {STAGE_SECONDS} s")


def timed(fn, seconds=STAGE_SECONDS):
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(seconds)
    try:
        return fn()
    finally:
        signal.alarm(0)


class Unusable(Exception):
    """The checkpoint cannot be used for --resume (exit 2)."""


def run_pipeline(names, checkpoint, resume, with_facts=False):
    """Run or replay the named stages. Returns (exit code, summary)."""
    digest = inputs_digest()
    state = {"schema": 1, "inputs_digest": digest, "stages": {}}
    if resume and os.path.exists(checkpoint):
        try:
            with open(checkpoint, encoding="utf-8") as handle:
                loaded = json.load(handle)
            stored = loaded["stages"]
        except (ValueError, KeyError, TypeError) as exc:
            raise Unusable(f"unreadable checkpoint: {exc}") from exc
        if loaded.get("inputs_digest") != digest or loaded.get("schema") != 1:
            raise Unusable("stale checkpoint: an input or the verifier changed since it was written")
        for name, entry in stored.items():
            if name not in STAGE_FN or sha256_bytes(canon(entry.get("facts")).encode()) != entry.get("facts_sha256"):
                raise Unusable(f"tampered checkpoint: stage {name}")
        state = loaded
    elif resume:
        note(f"no checkpoint at {checkpoint}; running every requested stage")
    started = time.perf_counter()
    for name in names:
        if name in state["stages"] and name not in ALWAYS_RUN:
            note(f"[replayed] {name}")
            continue
        t0 = time.perf_counter()
        try:
            facts = timed(STAGE_FN[name])
        except (CheckFailure, StageTimeout) as exc:
            note(f"[FAILED ] {name}: {exc}")
            return 1, {"verifier": SELF, "result": "FAIL", "stage": name, "error": str(exc)}
        state["stages"][name] = {"facts": facts, "facts_sha256": sha256_bytes(canon(facts).encode())}
        atomic_write(checkpoint, state)
        note(f"[ran {time.perf_counter() - t0:6.2f}s] {name}")
    note(f"total {time.perf_counter() - started:.2f}s, checkpoint {checkpoint}")
    stages = {}
    for name in names:
        entry = state["stages"][name]
        stages[name] = {"facts_sha256": entry["facts_sha256"]}
        if with_facts:
            stages[name]["facts"] = entry["facts"]
    summary = {"verifier": SELF, "inputs_digest": digest, "stage_count": len(names), "stages": stages,
               "facts_digest": sha256_bytes(canon({n: stages[n]["facts_sha256"] for n in names}).encode()),
               "result": "PASS"}
    return 0, summary


# --------------------------------------------------------------------------------------------- self-test
MUTATIONS = [
    (st_custody, "flip_response_byte"), (st_custody, "truncate_prompt"), (st_custody, "archive_drift"),
    (st_archive, "shift"), (st_archive, "needle"),
    (ff_normalisation, "slack"), (ff_mason_stothers, "line"), (ff_nonsplit_cubic, "cubic_root"),
    (ff_nonsplit_cubic, "S_count"), (ff_genus2_witness, "bad_family"), (ff_genus2_witness, "psi_sign"),
    (dy_chart, "H0"), (dy_derivation, "delta_p_sign"), (dy_derivation, "nu2"), (dy_lattice, "8w4"),
    (fo_vacuity, "wrong_ring"), (fo_marked_line, "height"), (fo_signed_readout, "Jminus_same"),
    (co_jump, "not_inflationary"), (co_factorial, "u_power"), (co_szpiro, "szpiro_index"),
    (co_constant_zero, "unfold"), (co_constant_zero, "D_upper"),
    (cl_index_conservation, "index"), (cl_index_conservation, "sigma_sign"), (cl_counterexample, "counter_sign"),
    (cl_corollaries, "int_index"), (cl_corollaries, "tube"),
    (st_p2_weil, "wrong_norm"), (st_p2_weil, "n_inf"), (st_p2_weil, "offdiag"), (weil_contrast, "contrast"),
    (jm_hodge, "A_entry"), (jm_lines, "fixed_vec"), (jm_cokernel, "QG"), (jm_monomial, "monomial"),
    (jm_monomial, "c5_power"),
    (in_labels, "label7"), (in_hermite, "hermite"), (in_hermite, "smith"), (in_mixed, "mixed"), (in_mixed, "ram"),
    (st_novelty, "missing_anchor"), (st_novelty, "parallel_drift"), (st_pin, "input_drift"), (st_pin, "pin_side"),
    (st_privacy, "plant"), (lean_block_control, "lean_block"),
]


def self_test():
    global QUIET
    QUIET = True
    names = [name for name, _ in STAGES]
    failures, controls = [], 0

    def expect(label, cond):
        nonlocal controls
        controls += 1
        if not cond:
            failures.append(label)

    with tempfile.TemporaryDirectory(prefix="fable_w15r_selftest_") as tmp:
        ckpt = os.path.join(tmp, "ckpt.json")
        code, fresh = run_pipeline(names, ckpt, resume=False)
        expect("fresh run passes", code == 0 and fresh.get("result") == "PASS")
        if code != 0:
            return {"self_test": "FAIL", "failures": failures, "detail": fresh}, 1
        code, replay = run_pipeline(names, ckpt, resume=True)
        expect("resume replays to the same summary", code == 0 and replay == fresh)
        with open(ckpt, encoding="utf-8") as handle:
            good = json.load(handle)
        partial = json.loads(canon(good))
        del partial["stages"]["p2_weil"]
        atomic_write(ckpt, partial)
        code, rerun = run_pipeline(names, ckpt, resume=True)
        expect("resume re-runs a missing stage", code == 0 and rerun == fresh)
        for label, edit in (("tampered facts", lambda s: s["stages"]["p1_constants"]["facts"]["szpiro"].update(cases=34)),
                            ("stale inputs digest", lambda s: s.update(inputs_digest="0" * 64)),
                            ("unknown stage", lambda s: s["stages"].update(extra=s["stages"]["custody"]))):
            bad = json.loads(canon(good))
            edit(bad)
            atomic_write(ckpt, bad)
            try:
                run_pipeline(names, ckpt, resume=True)
                expect(f"{label} is rejected", False)
            except Unusable:
                expect(f"{label} is rejected", True)
        atomic_write(ckpt, good)
        for fn, mut in MUTATIONS:
            label = f"{fn.__name__}:{mut}"
            try:
                with contextlib.redirect_stderr(io.StringIO()):
                    timed(lambda fn=fn, mut=mut: fn(mut=mut))
                expect(label, False)
            except CheckFailure:
                expect(label, True)
        for fn, key in ((st_atlas_p1, "atlas_p1"), (st_atlas_p2, "atlas_p2")):
            rows = good["stages"][key]["facts"]["screens"]
            expect(f"{key} replays", fn(rows=rows)["screens"] == rows)
            try:
                fn(mut="expect_flip", rows=rows)
                expect(f"{key}:expect_flip", False)
            except CheckFailure:
                expect(f"{key}:expect_flip", True)
        try:
            timed(lambda: time.sleep(3), seconds=1)
            expect("the stage alarm fires", False)
        except StageTimeout:
            expect("the stage alarm fires", True)
    result = {"self_test": "PASS" if not failures else "FAIL", "controls": controls, "mutations": len(MUTATIONS) + 2,
              "failures": failures, "facts_digest": fresh["facts_digest"]}
    return result, (0 if not failures else 1)


def main(argv=None):
    global QUIET
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--stage", action="append", choices=[name for name, _ in STAGES], help="run only this stage (repeatable)")
    parser.add_argument("--checkpoint", default=DEFAULT_CHECKPOINT, help="checkpoint file (default: in the system temp directory)")
    parser.add_argument("--resume", action="store_true", help="replay stages already recorded in the checkpoint")
    parser.add_argument("--facts", action="store_true", help="include the recorded facts of every stage in the summary")
    parser.add_argument("--self-test", "--selftest", dest="self_test", action="store_true", help="run the mutation controls")
    parser.add_argument("--list", action="store_true", help="list the stages and exit")
    parser.add_argument("--quiet", action="store_true", help="no progress lines on stderr")
    args = parser.parse_args(argv)
    QUIET = args.quiet
    if args.list:
        print("\n".join(name for name, _ in STAGES))
        return 0
    if args.self_test:
        result, code = self_test()
        print(json.dumps(result, sort_keys=True, indent=1))
        return code
    names = [name for name, _ in STAGES if not args.stage or name in args.stage]
    try:
        code, summary = run_pipeline(names, args.checkpoint, args.resume, with_facts=args.facts)
    except Unusable as exc:
        print(json.dumps({"verifier": SELF, "result": "UNUSABLE_CHECKPOINT", "error": str(exc)}, sort_keys=True))
        return 2
    print(json.dumps(summary, sort_keys=True, indent=1))
    return code


if __name__ == "__main__":
    sys.exit(main())
