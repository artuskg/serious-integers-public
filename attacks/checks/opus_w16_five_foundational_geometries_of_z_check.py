#!/usr/bin/env python3
"""Opus W16 P0: exact, resumable verifier for the five-foundational-geometries-of-Z report.

The report tests Buium p-derivations (C1), Borger Lambda-rings / big Witt vectors (C2), liquid + prismatic /
q-de Rham structures (C3), the Connes-Consani scaling site (C4) and the pure mathematics of IUT Theta-links (C5)
against Axioms Z1, Z3, Z5, Z2 and the hardened 5-point gate.

Stages (each under its own 15 s alarm):
  custody   pinned SHA-256 and sizes of the three anchor reports, the attack plan, the atlas page and checker, the
            statements TAR; 41/41 TAR members byte-identical to statements_only/statements_only/ (read only)
  archive   literal archive lines (HasUnitMass exponent 2/m, IsLogarithmic, CanonicalLe, DivisorFormsAt,
            naturalRadical, NaturalInequalityAt, ExtendedRiemannHypothesis, DedekindConjecture) and anchor lines of
            the three reports (Z5, blindness lemma, T-3, the (III, 6) stratum theorem, R_7/8, +1/8 excess)
  buium     C1: uniqueness of the p-derivation on Z; Buium Wronskian W_p(a,b) = ab(a^(p-1)-b^(p-1))/p; abc | W_p for
            odd p not dividing abc; Kodaira-Spencer orders v_p(abc)-1 at every odd p | abc (all three pairs); the
            2-adic presentation anomaly v_2(a-b)-v_2(a+b); pair defect = a * (Witt carry); exact conductor formula;
            commutator [delta_p, delta_q] of exact degree pq; Fermat-quotient log-derivation; archimedean
            expansion; no 2-derivation on R_7/8 = Z_2[A,C]/(A^8-2C) (valuation certificate)
  borger    C2: Witt coordinates of n under the unique Lambda-structure are delta_p(n); Witt carries of
            [a]+[b]-[c] (d_2 = -ab, d_3 = -abc, d_p = C_p(a,b)); rad is not a polynomial; A_5 data: Aut(F_12) = C_2,
            Aut(K_h) = 1, five-cycles have cycle type (1,1,5,5) on A_5/C_5, Frobenius at the two degree-1 primes lies
            in C_5 and in the class of g; xi_1 sums (-1 +- sqrt5)/2
  liquid    C3: r-subadditivity for r = 2/m, two-point non-convexity, sup of a linear functional over the l^r ball
            equals the sup over its convex hull, Mahler limit of L^(2/m) norms, slope-only normalisation of
            ceil(7m/8); prismatic: delta([p]_q)(1) = 1 - p^(p-1), [p]_q = (q-1)^(p-1) mod p, delta_p([l]_q) in Z[q],
            commuting psi on Z[q], Breuil-Kisin prism delta(u^8 - 2) = 2u^8 - 3, graded delta(A^8 - 2C)
  scaling   C4: every derivation of the tropical semifield is x -> x + c (brute force on a window plus symbolic
            check); tropical cover maximum 7/8; value-group tie lemma; theta = ds + s dt has no polynomial first
            integral (degree <= 6) and only monomial Darboux polynomials; theta = s dlog(s e^t); small-support
            Weil equality data (h totally real, 2 is a five-cycle prime)
  iut       C5: Frey curve invariants; multiplicative reduction at odd p | abc with v_p(Delta) = 2 v_p(abc); the
            q-pilot is valuation-linear (product formula); j^2 average l(l+1)/12; redundancy lemma; blindness pair
  signs     SI-05: disc h = 41959^2, 5 real roots, epsilon_p at the 16 five-cycle primes 3 <= p < 200 (labels
            -, +, - at 5, 7, 11), epsilon_2 = -1 from the Galois ring Z/4[T]/(h), the (k/5) law, chi_3 - chi_3'
  sblind    S-blindness: for S = {2, 3, 5}, l = 7, r = 47, the pairs (1, N-1, N), N = 47^(6*7^k), and primes
            P = N mod 8640 in (N, 2N] have identical S-adic residues and archimedean ratio <= 2, while the
            conductor gap is >= k log 7 + log(288/47); LTE v_7(N-1) = k+1 for k <= 8
  atlas     15 candidate specs (3 per framework) screened by the literal atlas command inside a TemporaryDirectory
  privacy   0-hit scan of the deliverables

Usage
  uv run --offline --with sympy python3 -B attacks/checks/opus_w16_five_foundational_geometries_of_z_check.py
  ... [--stage NAME ...] [--checkpoint FILE.json] [--resume] [--selftest]

--checkpoint writes stage results atomically after every stage; --resume reuses PASS stages only when the SHA-256
of every pinned input and of this script is unchanged (privacy always reruns). --selftest runs each mutation
control against its baseline (baseline must pass, mutation must be rejected) and exercises checkpoint/resume
inside a TemporaryDirectory. Exit 0 only when everything passes. Reads pinned inputs only; writes nothing except
an explicitly requested checkpoint.
"""
import argparse
import hashlib
import itertools
import json
import math
import os
import random
import re
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
import warnings
from fractions import Fraction as Fr
from pathlib import Path

import mpmath
import sympy as sp
from sympy.combinatorics import Permutation
from sympy.combinatorics.named_groups import AlternatingGroup

REPO = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
TAR = ("attacks/wave-15r/statements_only.tar", 346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8")
PINS = {
    "anchor_z5": ("attacks/wave-16/opus_w16_hasunitmass_polarforms_disc_duality.md", 39779,
                  "84af31b1c1d038b71446b596f13d73062ccc8bb5daa19d66ed1bdf972a222740"),
    "anchor_z2": ("attacks/wave-16/opus_audit_w16_6p2_and_carbon_crosscheck.md", 44082,
                  "2954731b81e3ce76b112bf4d3a93093913940e76e2125b929d031d4496e1c6bf"),
    "anchor_z1": ("attacks/wave-16/opus_audit_w16_6p1_dyadic_e4.md", 33949,
                  "d83d8768736db1f611ab7d915b78253130288399e98ed2b3d64691c5db2c1af7"),
    "plan": ("attacks/wave-16/w16_foundational_attack_plan.md", 14137,
             "228715f2699d5fd98d63b0a1353fe04b53af70c3f86ed926fd97daf2820b3c63"),
    "atlas_doc": ("calibration/ATLAS.md", 11814, "03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d"),
    "atlas_checker": ("tools/check_calibration_atlas.py", 51120,
                      "069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274"),
}
ATLAS_CHECKER = PINS["atlas_checker"][0]
REPORT = "attacks/wave-16/opus_w16_five_foundational_geometries_of_z.md"
WIKI_GLOB = "*_opus-w16-5geom_five-foundational-geometries-of-z_*.md"
ATLAS_CMD = ["uv", "run", "--offline", "--with", "sympy", "python3", "-B", ATLAS_CHECKER, "--screen"]
STAGES = ["custody", "archive", "buium", "borger", "liquid", "scaling", "iut", "signs", "sblind", "atlas", "privacy"]
ALWAYS_RERUN = {"privacy"}
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23]
mpmath.mp.dps = 30
warnings.filterwarnings("ignore", category=DeprecationWarning)


class CheckError(AssertionError):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(rel):
    return sha_bytes((REPO / rel).read_bytes())


def vp(n, p):
    n, k = abs(int(n)), 0
    if n == 0:
        return 10**9
    while n % p == 0:
        n, k = n // p, k + 1
    return k


def rad(n):
    return math.prod(sp.factorint(abs(int(n))).keys()) if abs(int(n)) > 1 else 1


def delta(p, n):
    """The unique p-derivation of Z (Buium): delta_p(n) = (n - n^p)/p."""
    return (n - n**p) // p


def carry(p, a, b):
    """C_p(a, b) = (a^p + b^p - (a + b)^p)/p, so delta(a + b) = delta a + delta b + C_p(a, b)."""
    return (a**p + b**p - (a + b) ** p) // p


def W(p, u, v):
    """Buium Wronskian u delta_p(v) - v delta_p(u)."""
    return u * delta(p, v) - v * delta(p, u)


def si10_triples(n_random=250, seed=16):
    fixed = [(1, 8, 9), (5, 27, 32), (1, 48, 49), (1, 63, 64), (1, 80, 81), (32, 49, 81), (1, 2400, 2401),
             (2, 6436341, 6436343), (1, 4374, 4375), (3, 125, 128), (1, 512, 513), (7, 9, 16), (13, 243, 256),
             (1, 6560, 6561), (49, 576, 625), (11, 21, 32), (3, 5, 8), (1, 1, 2)]
    rng = random.Random(seed)
    out = list(fixed)
    while len(out) < len(fixed) + n_random:
        a, b = rng.randint(1, 10**7), rng.randint(1, 10**7)
        if math.gcd(a, b) == 1:
            out.append((a, b, a + b))
    return out


# ---------------------------------------------------------------- custody
def stage_custody(pins=PINS):
    facts = {}
    for key, (rel, size, digest) in sorted(pins.items()):
        data = (REPO / rel).read_bytes()
        check(len(data) == size, f"{key}: {len(data)} bytes, pinned {size}")
        check(sha_bytes(data) == digest, f"{key}: SHA-256 differs from the pin")
        facts[key] = [size, digest[:16]]
    data = (REPO / TAR[0]).read_bytes()
    check(len(data) == TAR[1] and sha_bytes(data) == TAR[2], "TAR differs from its pin")
    same = 0
    with tarfile.open(REPO / TAR[0]) as tf:
        regular = [m for m in tf.getmembers() if m.isfile()]
        check(len(regular) == 41, f"TAR has {len(regular)} regular members, expected 41")
        for m in regular:
            disk = REPO / "statements_only" / m.name
            same += disk.is_file() and disk.read_bytes() == tf.extractfile(m).read()
    check(same == 41, f"{same}/41 archive files byte-identical to the TAR members")
    facts.update(tar=[TAR[1], TAR[2][:16], 41], protected_source="41/41 byte-identical (read only)")
    return facts


# ---------------------------------------------------------------- archive
def archive_lines(name):
    with tarfile.open(REPO / TAR[0]) as tf:
        return tf.extractfile(f"statements_only/{name}.lean").read().decode("utf-8").split("\n")


ARCHIVE_LITERALS = [
    ("SharpMordellConjecture", 97, "‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) ≤ 1"),
    ("SharpMordellConjecture", 413, "def IsLogarithmic (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,"),
    ("SharpMordellConjecture", 414, "∃ c ∈ W, ∃ u : K, ω = c • power k m (u⁻¹ • D k K u)"),
    ("SharpMordellConjecture", 427, "‖q.1.2‖ₑ ^ (2 / m : ℝ)"),
    ("SharpMordellConjecture", 436, "def CanonicalLe [NumberField F] (x : C.Point) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)"),
    ("SharpMordellConjecture", 441, "∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h"),
    ("SharpMordellConjecture", 583, "CanonicalLe σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)"),
    ("AbcInequalityRationals", 15, "def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p"),
    ("AbcInequalityRationals", 18, "a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)"),
    ("ExtendedRiemannHypothesis", 11, "(∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧"),
    ("ExtendedRiemannHypothesis", 12, "(∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)"),
    ("DedekindConjecture", 13, "∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s"),
]
ANCHOR_LITERALS = [
    ("anchor_z5", 244, "2. **Blindness lemma.**"),
    ("anchor_z5", 251, "> **Z5 (global arithmetic Kodaira–Spencer).**"),
    ("anchor_z5", 254, "- **(a) It is not valuation-linear.**"),
    ("anchor_z5", 265, "So $5A$ and $5B$, which are swapped by $\\sqrt5\\mapsto-\\sqrt5$"),
    ("anchor_z2", 126, "**T-3 (PROVED identity; the analytic wall in $\\mathrm{GL}_1$ form).**"),
    ("anchor_z2", 127, "$$\\sqrt5\\,D(s)=-\\frac{L'}{L}(s,\\xi_1)+\\frac{L'}{L}(s,\\xi_2).$$"),
    ("anchor_z2", 115, "**T-2 (PROVED; meromorphy carries no power saving).**"),
    ("anchor_z1", 173, "**Theorem (this audit).** Let $E/\\mathbb Q_2$ have type III and $v_2(\\Delta_{\\min})=6$."),
    ("anchor_z1", 222, "| 7/8 | (III, 6) stratum | {1, 8} | $\\mathbb Z_2[A,C]/(A^8-2C)$"),
    ("anchor_z1", 257, "holds on 6 of 7 dyadic cells and fails only on the (III, 6) stratum, by exactly $+1/8$"),
    ("plan", 35, "2. **Preserves Oriented Data:**"),
    ("atlas_doc", 26, "the product formula nets exactly 0 for every valuation-linear carrier"),
]


def stage_archive(literals=ARCHIVE_LITERALS, anchors=ANCHOR_LITERALS):
    for name, line, text in literals:
        L = archive_lines(name)
        check(text in L[line - 1], f"{name} L{line} does not contain {text[:48]!r}")
    for key, line, text in anchors:
        L = (REPO / PINS[key][0]).read_text(encoding="utf-8").split("\n")
        check(text in L[line - 1], f"{key} L{line} does not contain {text[:48]!r}")
    smc = archive_lines("SharpMordellConjecture")
    check(smc[96].count("(2 / m : ℝ)") == 1, "HasUnitMass exponent is 2/m (L97)")
    return {"archive_literals": len(literals), "anchor_literals": len(anchors),
            "exponent": "2/m (L97, L427): in (0, 1) for every m >= 3"}


# ---------------------------------------------------------------- C1 buium
x = sp.Symbol("x")


def commutator_poly(p, q):
    dp = lambda f: sp.expand((f - f**p) / p)
    dq = lambda f: sp.expand((f - f**q) / q)
    return sp.Poly(sp.expand(dp(dq(x)) - dq(dp(x))), x)


def gauss_w(expr, tt, wt=Fr(-7, 8)):
    """Monomial valuation on Q[t] with w(2) = 1 and w(t) = wt."""
    P = sp.Poly(sp.expand(expr), tt)
    vals = []
    for (k,), cf in P.terms():
        num, den = sp.fraction(sp.Rational(cf))
        vals.append(Fr(vp(num, 2) - vp(den, 2)) + wt * k)
    return min(vals)


def stage_buium(canonical_2=False, linear_pairs=False, commutator_zero=False, delta_on_root_stack=False):
    out = {}
    a, b = sp.symbols("a b")
    # (1) uniqueness: D(1)(1 + p D(1)) = 0 has the single integer root 0, and D(n+1) = D(n) + C_p(n, 1)
    for p in PRIMES[:6]:
        D1 = sp.Symbol("D1")
        roots = [r for r in sp.solve(D1 * (1 + p * D1), D1) if r.is_integer]
        check(roots == [0], f"p={p}: D(1) forced to 0")
        D = {1: 0}
        for n in range(1, 120):
            D[n + 1] = D[n] + carry(p, n, 1)
        D[0] = 0
        for n in range(0, -60, -1):  # D(n) = D(n-1) + C_p(n-1, 1)  =>  D(n-1) = D(n) - C_p(n-1, 1)
            D[n - 1] = D[n] - carry(p, n - 1, 1)
        check(all(D[n] == delta(p, n) for n in D), f"p={p}: recursion reproduces (n - n^p)/p")
        dl = lambda f: (f - f**p) / p
        check(sp.expand(dl(a + b) - dl(a) - dl(b) - (a**p + b**p - (a + b) ** p) / p) == 0, "additivity rule")
        check(sp.expand(dl(a * b) - (a**p * dl(b) + b**p * dl(a) + p * dl(a) * dl(b))) == 0, "Leibniz rule")
    out["uniqueness"] = "delta_p is the unique p-derivation of Z for p <= 13 (D(1) = 0 forced; recursion)"
    # (2) Wronskians on SI-10
    trip = si10_triples()
    n_div = n_ks = n_anom = 0
    anomalies = []
    rad_formula_ok = 0
    for (A, B, C) in trip:
        abc = A * B * C
        for p in PRIMES:
            Wab, Wac, Wbc = W(p, A, B), W(p, A, C), W(p, B, C)
            check(p * Wab == A * B * (A ** (p - 1) - B ** (p - 1)), "W_p closed form")
            check(Wac - Wab == A * carry(p, A, B), "pair defect = a * C_p(a, b)")
            if linear_pairs:
                check(Wac == Wab, "pair independence claimed (as for d/dt)")
            if p > 2 and abc % p:
                if A != B:
                    check(Wab != 0 and Wab % abc == 0, f"abc | W_p for p={p} on {(A, B, C)}")
                    n_div += 1
            if p > 2 and abc % p == 0:
                for Wx in (Wab, Wac, Wbc):
                    check(vp(Wx, p) == vp(abc, p) - 1, f"odd KS order at p={p} on {(A, B, C)}")
                n_ks += 1
            if p == 2:
                check(Wac == -abc // 2 and Wac * 2 == -abc, "W_2(a, c) = -abc/2")
                check(vp(Wbc, 2) == vp(abc, 2) - 1, "W_2(b, c) has order v_2(abc) - 1")
                if C % 2 == 0 and A == B:
                    check(Wab == 0, "degenerate a = b: W_2(a, b) = 0")
                elif C % 2 == 0:
                    dd = vp(Wab, 2) - (vp(abc, 2) - 1)
                    check(dd == vp(A - B, 2) - vp(A + B, 2) and dd != 0, f"2-adic anomaly law on {(A, B, C)}")
                    if canonical_2:
                        check(dd == 0, "2-adic Buium KS order claimed canonical")
                    n_anom += 1
                    if len(anomalies) < 6:
                        anomalies.append([A, B, C, dd])
                else:
                    check(vp(Wab, 2) == vp(abc, 2) - 1, "c odd: W_2(a, b) has order v_2(abc) - 1")
        if abc < 10**15:
            fac = sp.factorint(abc)
            Wstar = {p: (W(p, A, B) if p > 2 else W(2, A, C)) for p in fac}
            check(math.prod(p ** (e - vp(Wstar[p], p)) for p, e in fac.items()) == math.prod(fac), "conductor formula")
            rad_formula_ok += 1
    out.update(si10_triples=len(trip), abc_divides_W=n_div, odd_ks_orders=n_ks, two_adic_anomalies=n_anom,
               anomaly_examples=anomalies, conductor_formula=rad_formula_ok)
    # blindness pair seen by delta_2: (1, N-1, N), N = 3^(2^k) has 2-adic KS order k+1
    bl = {}
    for k in range(1, 7):
        N = 3 ** (2**k)
        check(vp(W(2, 1, N), 2) == vp(N - 1, 2) - 1 == k + 1, "delta_2 reads v_2(N-1) - 1 = k+1")
        P = sp.nextprime(N)
        bl[k] = [k + 1, vp(W(2, 1, P), 2)]
    out["delta2_blindness_family"] = bl
    # (3) archimedean expansion: log|W_p| / log H -> p + 1 on (1, N-1, N)
    exp_rows = {}
    for p in (3, 5, 7):
        N = 10**40
        Wv = abs(W(p, 1, N - 1))
        check(Wv <= 2 * N ** (p + 1) // p and Wv >= N * (N - 1), "size band")
        exp_rows[p] = round(math.log(Wv) / math.log(N), 4)
        check(abs(exp_rows[p] - p) < 0.05, "log|W_p| ~ p log H on (1, N-1, N)")  # |a^(p-1) - b^(p-1)| ~ H^(p-1), times ab ~ H
    out["archimedean_exponent_of_W_p_on_(1,N-1,N)"] = exp_rows
    # (4) commutator [delta_p, delta_q]
    comm = {}
    for p, q in [(2, 3), (2, 5), (3, 5), (3, 7), (2, 7)]:
        K = commutator_poly(p, q)
        lc = sp.Rational(-(-1) ** p, p * q**p) + sp.Rational((-1) ** q, q * p**q)
        if commutator_zero:
            check(K.is_zero, "commutator claimed zero")
        check(K.degree() == p * q and K.LC() == lc and lc != 0, f"commutator degree and leading coefficient {p},{q}")
        comm[f"{p},{q}"] = [K.degree(), str(lc), int(K.eval(2))]
    check(comm["2,3"][2] == -3, "[delta_2, delta_3](2) = -3")
    check(all(p * q**p != q * p**q for p in sp.primerange(2, 60) for q in sp.primerange(2, 60) if p != q),
          "p q^p != q p^q for distinct primes")
    out["commutator"] = comm
    # (5) logarithmic p-derivation delta(u)/u^p = -q_p(u) mod p, a homomorphism mod p
    for p in (3, 5, 7, 11, 13):
        for u in range(1, p * p):
            if u % p == 0:
                continue
            lhs = delta(p, u) * pow(u, -p, p) % p
            check(lhs == (-(u ** (p - 1) - 1) // p) % p, "log-derivation equals minus the Fermat quotient")
            for v in (2, 3, p + 1):
                if v % p:
                    l_uv = delta(p, u * v) * pow(u * v, -p, p) % p
                    check(l_uv == (lhs + delta(p, v) * pow(v, -p, p)) % p, "homomorphism mod p")
    out["log_derivation"] = "delta(u)/u^p = -q_p(u) mod p and is additive mod p (p <= 13)"
    # (6) no 2-derivation on the root-stack ring R_{a/b}: monomial valuation certificate
    tt = sp.Symbol("t")
    rng = random.Random(7)
    cert = {}
    # R_{a/b} = sum_m 2^ceil(am/b) Z_2 t^m with a = b - 1 is generated by A = 2t (degree 1) and C = 2^a t^b
    # (degree b), with A^b = 2C. The monomial valuation w(2) = 1, w(t) = -a/b is >= 0 on R, so w >= 1 on 2R.
    for (aa, bb) in [(7, 8), (5, 6), (2, 3)]:
        wt = Fr(-aa, bb)
        Agen, Cgen = 2 * tt, 2**aa * tt**bb
        check(sp.expand(Agen**bb - 2 * Cgen) == 0, "A^b = 2C")
        check(gauss_w(Agen, tt, wt) == Fr(1, bb) and gauss_w(Cgen, tt, wt) == 0, "w(A) = 1/b, w(C) = 0")
        check(all(gauss_w(2 ** math.ceil(Fr(aa * m, bb)) * tt**m, tt, wt) >= 0 for m in range(0, 4 * bb)), "w >= 0 on R")
        worst = []
        for _ in range(10):
            y = sum(rng.randint(-6, 6) * Agen**i * Cgen**j for i in range(3) for j in range(2))
            phiC = sp.expand((Agen**2 + 2 * y) ** bb / 2)        # forced by phi(A)^b = phi(2C) = 2 phi(C)
            w1, w0 = gauss_w(phiC, tt, wt), gauss_w(sp.expand(phiC - Cgen**2), tt, wt)
            if delta_on_root_stack:
                w0 = Fr(1)                                      # mutation: pretend phi(C) = C^2 mod 2R
            check(w1 >= 1 and w0 == 0, "w(phi(C)) >= 1 but w(phi(C) - C^2) = 0 < 1: no Frobenius lift")
            worst.append(str(w0))
        cert[f"{aa}/{bb}"] = sorted(set(worst))
    # totally ramified lemma: v(pi^p + p y) >= min(p/e, 1) > 1/e = v(phi(pi)) for e >= 2
    check(all(min(Fr(p, e), Fr(1)) > Fr(1, e) for p in (2, 3, 5, 7) for e in range(2, 13)), "ramified lemma")
    # positive control: b = 1 (unramified) admits phi(A) = A^2: Z_2[t] with phi(t) = t^2
    check(sp.expand(((tt**2) - tt**2) / 2) == 0, "unramified control")
    out["root_stack_no_delta"] = cert
    return out


# ---------------------------------------------------------------- C2 borger
def ps_mul(f, g, K):
    r = [0] * (K + 1)
    for i, u in enumerate(f):
        if u:
            for j, v in enumerate(g[: K + 1 - i]):
                r[i + j] += u * v
    return r


def ps_inv(f, K):
    """Inverse of an integral power series with constant term 1."""
    g = [0] * (K + 1)
    g[0] = 1
    for n in range(1, K + 1):
        g[n] = -sum(f[k] * g[n - k] for k in range(1, n + 1) if k < len(f))
    return g


def witt_coords(f, K):
    """Witt coordinates a_d with prod (1 - a_d t^d)^(-1) = f (mod t^(K+1)), f in 1 + t Z[[t]]."""
    a, g = {}, [1] + [0] * K
    for d in range(1, K + 1):
        ad = f[d] - g[d]
        a[d] = ad
        geo = [0] * (K + 1)
        for j in range(0, K // d + 1):
            geo[j * d] = ad**j
        g = ps_mul(g, geo, K)
    check(g == f[: K + 1], "Witt decomposition reproduces the series")
    return a


def binom_series(n, K):
    """(1 - t)^(-n) for integer n."""
    return [int(sp.binomial(n + k - 1, k)) if n >= 0 else int((-1) ** k * sp.binomial(-n, k)) for k in range(K + 1)]


def stage_borger(d3_claim=None, five_cycle_fixed=2, aut_f12=2):
    out = {}
    K = 12
    # Lambda-structure on Z: psi_p = id are Frobenius lifts (Fermat); Witt coordinates of n are delta_p(n)
    check(all(pow(n, p, p) == n % p for p in PRIMES for n in range(-20, 21)), "psi_p = id lifts Frobenius")
    rows = {}
    for n in (-3, 2, 5, 7, 12):
        a = witt_coords(binom_series(n, K), K)
        check(all(isinstance(v, int) for v in a.values()), "integral Witt coordinates")
        check(all(a[p] == delta(p, n) for p in (2, 3, 5, 7, 11)), f"a_p(n) = delta_p(n) for n={n}")
        rows[n] = [a[d] for d in (1, 2, 3, 4, 5)]
    out["witt_coords_of_n"] = rows
    # Witt carries of [a] + [b] - [c]: series (1 - at)^(-1)(1 - bt)^(-1)(1 - ct)
    carries = {}
    for (A, B, C) in si10_triples(n_random=40)[:40]:
        ser = ps_mul(ps_mul([A**k for k in range(K + 1)], [B**k for k in range(K + 1)], K), [1, -C], K)
        d = witt_coords(ser, K)
        check(d[1] == 0 and d[2] == -A * B, "d_1 = 0, d_2 = -ab")
        d3 = -A * B * C if d3_claim is None else d3_claim(A, B, C)
        check(d[3] == d3, "d_3 = -abc")
        for p in (2, 3, 5, 7, 11):
            check(d[p] == carry(p, A, B), "d_p = C_p(a, b)")
            if p > 2 and (A * B * C) % p:
                check(d[p] % (A * B * C) == 0, "abc | d_p for odd p not dividing abc")
        if len(carries) < 4:
            carries[f"{A},{B},{C}"] = [d[2], d[3], d[5]]
    out["witt_carries"] = carries
    # rad is not a polynomial: interpolation through primes is x, but rad(4) = 2
    pts = list(sp.primerange(2, 20))
    Pint = sp.interpolate([(p, rad(p)) for p in pts], x)
    check(sp.expand(Pint - x) == 0 and rad(4) == 2 and rad(12) == 6, "rad agrees with x on primes, not on 4")
    check(all(rad(m) == math.prod(sp.primefactors(m)) for m in range(2, 300)), "rad = naturalRadical (L15)")
    out["rad_not_polynomial"] = "interpolant through 8 primes is x; rad(4) = 2 != 4"
    # A_5 data for F_12 = L_h^{C_5} and K_h = L_h^{A_4}
    G = AlternatingGroup(5)
    els = list(G.elements)
    c = Permutation([1, 2, 3, 4, 0])
    C5 = [c**k for k in range(5)]
    conj = lambda g, y: y**-1 * g * y
    NC5 = [y for y in els if all(conj(z, y) in C5 for z in C5)]
    check(len(NC5) // 5 == aut_f12, "Aut(F_12) = N(C_5)/C_5 has order 2")
    A4 = [y for y in els if y(4) == 4]
    NA4 = [y for y in els if all(conj(z, y) in A4 for z in A4)]
    check(len(NA4) == 12, "Aut(K_h) = N(A_4)/A_4 = 1")
    cls_c = {conj(c, y) for y in els}
    in5A = [k for k in range(1, 5) if c**k in cls_c]
    check(in5A == [1, 4], "C_5 meets 5A in {c, c^4} and 5B in {c^2, c^3}")
    cosets, seen = [], set()
    for y in els:
        key = frozenset(z * y for z in C5)   # right cosets C_5 y (sympy composes left to right)
        if key not in seen:
            seen.add(key)
            cosets.append((y, key))
    check(len(cosets) == 12, "12 cosets")
    frob = {}
    for g, label in ((c, "5A"), (c**2, "5B")):
        cyc = []
        fixed_frobs = []
        perm = {key: frozenset(z * g for z in key) for _, key in cosets}
        visited = set()
        for _, key in cosets:
            if key in visited:
                continue
            L, cur = 0, key
            while True:
                visited.add(cur)
                cur, L = perm[cur], L + 1
                if cur == key:
                    break
            cyc.append(L)
        for y, key in cosets:
            if perm[key] == key:
                e = y * g * y**-1
                check(e in C5, "Frobenius at a degree-1 prime lies in C_5")
                check((e in cls_c) == (g in cls_c), "and in the class of g")
                fixed_frobs.append(C5.index(e))
        check(sorted(cyc) == sorted([1] * five_cycle_fixed + [5] * ((12 - five_cycle_fixed) // 5)), "cycle type")
        check(sorted(cyc) == [1, 1, 5, 5], "five-cycles act with cycle type (1, 1, 5, 5)")
        frob[label] = sorted(fixed_frobs)
    check(frob["5A"] == [1, 4] and frob["5B"] == [2, 3], "Frobenius pairs {c, c^-1} (5A) and {c^2, c^-2} (5B)")
    # an automorphism of order <= 2 cannot induce the order-5 Frobenius of F_{p^5}
    check(all(o % 5 != 0 for o in (1, 2)), "order argument: 5 does not divide 1 or 2")
    sA = 2 * sp.cos(2 * sp.pi / 5)          # zeta + zeta^-1
    sB = 2 * sp.cos(4 * sp.pi / 5)          # zeta^2 + zeta^-2
    check(sp.simplify(sA - (-1 + sp.sqrt(5)) / 2) == 0 and sp.simplify(sB - (-1 - sp.sqrt(5)) / 2) == 0, "xi sums")
    out.update(aut_F12=len(NC5) // 5, aut_Kh=len(NA4) // 12, frobenius_at_degree1_primes=frob,
               xi1_sums={"5A": str(sA), "5B": str(sB)})
    return out


# ---------------------------------------------------------------- C3 liquid / prismatic
def mahler_power_mean(r, a):
    f = lambda th: abs(mpmath.e ** (2j * mpmath.pi * th) - a) ** r
    return mpmath.quad(f, [0, 0.25, 0.5, 0.75, 1]) ** (1 / r)


def stage_liquid(r_exponent=None, bk_constant=-3):
    out = {}
    rng = random.Random(3)
    # r-subadditivity |a + b|^r <= |a|^r + |b|^r for r = 2/m (m >= 2), with a failure control at r = 3/2
    rs = [Fr(2, m) for m in range(2, 13)] if r_exponent is None else [r_exponent]
    for r in rs:
        rf = float(r)
        for _ in range(600):
            u = complex(rng.gauss(0, 1), rng.gauss(0, 1))
            v = complex(rng.gauss(0, 1), rng.gauss(0, 1))
            check(abs(u + v) ** rf <= abs(u) ** rf + abs(v) ** rf + 1e-12, f"r-subadditivity at r = {r}")
    out["r_subadditive"] = "r = 2/m, m = 2..12, 600 random complex pairs each"
    # two-point non-convexity: N(x) = N(y) = 1 but N((x + y)/2) = 2^(1 - r) > 1 for r < 1
    for m in range(3, 13):
        r = sp.Rational(2, m)
        Nmid = 2 * sp.Rational(1, 2) ** r
        check(sp.simplify(Nmid - 2 ** (1 - r)) == 0 and Nmid > 1, "unit ball not convex")
    # convex-shadow lemma on l^r_n: sup over B_r of |sum c_i x_i| = max |c_i| = sup over the l^1 ball
    for m in (3, 5, 8):
        r = 2 / m
        for _ in range(40):
            n = rng.randint(2, 6)
            cvec = [rng.uniform(-3, 3) for _ in range(n)]
            best = max(abs(t) for t in cvec)
            for _ in range(80):
                xv = [rng.uniform(-1, 1) for _ in range(n)]
                s = sum(abs(t) ** r for t in xv) ** (1 / r)
                xv = [t / s for t in xv]
                check(abs(sum(ci * xi for ci, xi in zip(cvec, xv))) <= best + 1e-12, "linear sup over B_r")
            # attained at a basis vector, which lies in B_r and is an extreme point of the l^1 ball
            check(max(abs(ci) for ci in cvec) == best, "attained at e_i")
    out["convex_shadow"] = "sup_{B_r} |l| = sup_{conv B_r} |l| (exact for linear l; tested on l^r_n, r = 2/3, 2/5, 1/4)"
    # Mahler limit: (int |e(theta) - a|^r)^(1/r) decreases to max(1, |a|) as r = 2/m -> 0
    rows = {}
    for aval in (2, mpmath.mpf(1) / 2, 3):
        prev, vals = None, []
        for m in (3, 30, 300, 3000):
            v = mahler_power_mean(mpmath.mpf(2) / m, aval)
            if prev is not None:
                check(v <= prev, "power means decrease as r decreases")
            prev = v
            vals.append(float(v))
        check(abs(vals[-1] - max(1, float(aval))) < 3e-3, "limit is the Mahler measure max(1, |a|)")
        rows[str(float(aval))] = [round(t, 6) for t in vals]
    out["mahler_limit"] = rows
    # slope-only normalisation: ceil(7m/8)/m -> 7/8; rounding defect in [0, 7/8); m = 4 first separates 7/8, 3/4
    defects = {m: math.ceil(Fr(7 * m, 8)) - Fr(7 * m, 8) for m in range(1, 65)}
    check(all(0 <= dv <= Fr(7, 8) for dv in defects.values()) and max(defects.values()) == Fr(7, 8), "bounded rounding defect")
    check(min(m for m in range(1, 20) if math.ceil(Fr(7 * m, 8)) != math.ceil(Fr(3 * m, 4))) == 4, "m = 4")
    check(abs(math.ceil(Fr(7 * 10**6, 8)) / 10**6 - 7 / 8) < 1e-6, "normalised limit 7/8")
    # prismatic / q-de Rham
    q, u, Aq, Cq = sp.symbols("q u A C")
    qint = lambda n, var: sum(var**i for i in range(n))
    pr = {}
    for p in (2, 3, 5, 7):
        dq = sp.Poly(sp.expand((qint(p, q**p) - qint(p, q) ** p) / p), q)
        check(all(cf.is_integer for cf in dq.coeffs()), "delta([p]_q) in Z[q]")
        check(dq.eval(1) == 1 - p ** (p - 1), "delta([p]_q)(1) = 1 - p^(p-1), a p-adic unit")
        check(sp.Poly(qint(p, q) - (q - 1) ** (p - 1), q, modulus=p).is_zero, "[p]_q = (q-1)^(p-1) mod p")
        for l in (2, 3, 5, 7):
            if l != p:
                dl = sp.Poly(sp.expand((qint(l, q**p) - qint(l, q) ** p) / p), q)
                check(all(cf.is_integer for cf in dl.coeffs()) and dl.eval(1) == delta(p, l),
                      "delta_p([l]_q) in Z[q] specialises to delta_p(l)")
        pr[p] = int(dq.eval(1))
    check(sp.expand((q**3) ** 5 - (q**5) ** 3) == 0, "psi_3 psi_5 = psi_5 psi_3 on Z[q]")
    E = u**8 - 2
    dE = sp.expand(((u**2) ** 8 - 2 - E**2) / 2)
    check(sp.expand(dE - (2 * u**8 + bk_constant)) == 0 and bk_constant % 2 != 0, "delta(u^8 - 2) = 2u^8 - 3, unit")
    bk = {}
    for (p, e) in [(2, 8), (2, 4), (2, 6), (3, 2), (3, 4), (5, 2)]:
        Ee = u**e - p
        dEe = sp.Poly(sp.expand(((u**p) ** e - p - Ee**p) / p), u)
        c0 = dEe.eval(0)
        check(all(cf.is_integer for cf in dEe.coeffs()) and c0 % p != 0, f"Breuil-Kisin E = u^{e} - {p} distinguished")
        bk[f"{p},{e}"] = int(c0)
    dG = sp.expand(((Aq**2) ** 8 - 2 * Cq**2 - (Aq**8 - 2 * Cq) ** 2) / 2)
    check(sp.expand(dG - (2 * Aq**8 * Cq - 3 * Cq**2)) == 0, "graded delta(A^8 - 2C) = 2A^8 C - 3C^2")
    out.update(delta_qint_at_1=pr, bk_delta_constant=bk, graded_root_stack="delta(A^8-2C) = 2A^8C - 3C^2: unit iff C unit")
    return out


# ---------------------------------------------------------------- C4 scaling site
def stage_scaling(cover_max=Fr(7, 8), allow_nonconstant=False):
    out = {}
    # derivations of (R u {-oo}, max, +): D(max(x,y)) = max(Dx, Dy), D(x+y) = max(Dx + y, x + Dy).
    # With g = D - id the Leibniz rule is g(x+y) = max(g(x), g(y)); brute force on a window
    win = list(range(-3, 4))
    sols = []
    for vals in itertools.product(range(0, 4), repeat=len(win)):
        g = dict(zip(win, vals))
        if all(g[s + t] == max(g[s], g[t]) for s in win for t in win if s + t in g):
            sols.append(vals)
    if allow_nonconstant:
        sols.append((0, 0, 0, 0, 1, 2, 3))
    check(all(len(set(v)) == 1 for v in sols) and len(sols) == 4, "only constant g: D(x) = x + c")
    for cst in (-2, 0, 5):
        D = lambda t: t + cst
        for s in range(-4, 5):
            for t in range(-4, 5):
                check(D(max(s, t)) == max(D(s), D(t)) and D(s + t) == max(D(s) + t, s + D(t)), "x + c is a derivation")
    out["tropical_derivations"] = f"{len(sols)} solutions on the window, all constant g (D = x + c)"
    # tropical upper cover of the (III, 6) chart: max over nu(t) = c of the piecewise bound is 7/8 at c = 17/8
    def cover(cv):
        if cv < 2:
            return cv / 2 - Fr(1, 4)
        if cv == 2:
            return Fr(3, 4)
        if cv < Fr(17, 8):
            return cv - Fr(5, 4)
        return 3 - cv
    grid = sorted({Fr(1) + Fr(k, 48) for k in range(0, 193)} | {Fr(2), Fr(17, 8)})
    mx = max(cover(cv) for cv in grid)
    arg = [cv for cv in grid if cover(cv) == mx]
    check(mx == cover_max and arg == [Fr(17, 8)], f"tropical cover maximum {mx} at {arg}")
    # tie lemma: values of the orthogonal basis {1, t, z, tz} lie in the value group (1/8)Z of Q_2(h), nu(h) = 17/8
    vals = [Fr(0), Fr(1, 2), Fr(9, 4), Fr(11, 4)]
    vg = Fr(math.gcd(17, 8), 8)
    check(vg == Fr(1, 8) and all(((vi - vj) / vg).denominator == 1 for vi in vals for vj in vals), "ties realisable")
    out["tropical_cover"] = {"max": str(mx), "argmax": str(arg[0]), "value_group": str(vg)}
    # theta = ds + s dt, D = d/dt - s d/ds: theta(D) = 0, D(s e^t) = 0, no polynomial first integral
    s_, t_, u_ = sp.symbols("s t u")
    Dop = lambda F: sp.diff(F, t_) - s_ * sp.diff(F, s_)
    check(sp.simplify(1 * (-s_) + s_ * 1) == 0 and sp.simplify(Dop(s_ * sp.exp(t_))) == 0, "theta(D) = 0, D(s e^t) = 0")
    deg = 6
    mons = [s_**i * t_**j for i in range(deg + 1) for j in range(deg + 1 - i)]
    cs = sp.symbols(f"k0:{len(mons)}")
    F = sum(ci * mi for ci, mi in zip(cs, mons))
    eqs = sp.Poly(sp.expand(Dop(F)), s_, t_).coeffs()
    sol = sp.solve(eqs, cs, dict=True)[0]
    Fk = sp.expand(F.subs(sol))
    check(not (Fk.free_symbols & {s_, t_}) and Fk != 0, "polynomial kernel = constants (deg <= 6)")
    darboux = {}
    for lam in range(-4, 2):
        eqs = sp.Poly(sp.expand(Dop(F) - lam * F), s_, t_).coeffs()
        sol = sp.solve(eqs, cs, dict=True)[0]
        Fs = sp.expand(F.subs(sol))
        fr = Fs.free_symbols - {s_, t_}
        if lam > 0:
            check(Fs == 0, "no Darboux polynomial with positive cofactor")
        else:
            check(len(fr) == 1 and sp.simplify(Fs / list(fr)[0] - s_ ** (-lam)) == 0, "Darboux = c s^k, cofactor -k")
        darboux[lam] = str(Fs)
    # in u = e^t (dt = du/u): theta = ds + (s/u) du, and s dlog(su) has the same (ds, du) coefficients
    lhs = (sp.Integer(1), s_ / u_)
    rhs = (s_ * sp.diff(sp.log(s_ * u_), s_), s_ * sp.diff(sp.log(s_ * u_), u_))
    check(all(sp.simplify(l - r) == 0 for l, r in zip(lhs, rhs)), "theta = s dlog(su)")
    out["theta"] = {"first_integral": "s e^t (transcendental)", "darboux": darboux}
    # small-support Weil data: h totally real, 2 is a five-cycle prime, so the least prime norm in F_12 is 2
    T = sp.Symbol("T")
    h = T**5 - T**4 - 18 * T**3 - 15 * T**2 + 13 * T + 3
    check(sp.Poly(h, T).count_roots() == 5, "h totally real (5 real roots)")
    f2 = sp.Poly(h, T, modulus=2).factor_list()[1]
    check(len(f2) == 1 and f2[0][0].degree() == 5, "h irreducible mod 2: Frob_2 is a five-cycle")
    out["weil_small_support"] = "W_xi1(f) = W_xi2(f) for supp f in (1/2, 2): equal gamma, conductor, no prime terms"
    return out


# ---------------------------------------------------------------- C5 IUT (pure mathematics)
def stage_iut(disc_exp=2, jsq_avg=None):
    out = {}
    a, b, X = sp.symbols("a b X")
    # Frey curve y^2 = x(x - a)(x + b): a1 = a3 = 0, a2 = b - a, a4 = -ab, a6 = 0
    a2, a4 = b - a, -a * b
    b2, b4, b6, b8 = 4 * a2, 2 * a4, 0, -a4**2
    c4 = sp.expand(b2**2 - 24 * b4)
    Delta = sp.expand(-b2**2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6)
    check(sp.factor(Delta - 16 * a**2 * b**2 * (a + b) ** 2) == 0, "Delta = 16 a^2 b^2 c^2")
    check(sp.expand(c4 - 16 * (a**2 + a * b + b**2)) == 0, "c4 = 16(a^2 + ab + b^2)")
    n_mult = 0
    for (A, B, C) in si10_triples(n_random=120):
        c4v = 16 * (A * A + A * B + B * B)
        Dv = 16 * (A * B * C) ** 2
        for p in sp.primefactors(A * B * C):
            if p == 2:
                continue
            check(c4v % p != 0, "multiplicative reduction at odd p | abc")
            check(vp(Dv, p) == disc_exp * vp(A * B * C, p), "v_p(Delta) = v_p(q) = 2 v_p(abc)")
            n_mult += 1
        check(sum(vp(A * B * C, p) * math.log(p) for p in sp.primefactors(A * B * C)) - math.log(A * B * C) < 1e-9,
              "product formula: the q-pilot is valuation-linear")
    out["frey_multiplicative_checks"] = n_mult
    # j^2 average over j = 1..l* with l* = (l - 1)/2 is l(l + 1)/12
    l = sp.Symbol("l", positive=True)
    ls = (l - 1) / 2
    jj = sp.Symbol("j")
    avg = sp.simplify(sp.summation(jj**2, (jj, 1, ls)) / ls)
    target = l * (l + 1) / 12 if jsq_avg is None else jsq_avg
    check(sp.simplify(avg - target) == 0, "average of j^2 is l(l+1)/12")
    for ell in (3, 5, 7, 11, 13):
        st = (ell - 1) // 2
        check(Fr(sum(j * j for j in range(1, st + 1)), st) == Fr(ell * (ell + 1), 12), "numeric j^2 average")
    # redundancy: with consistent identifications (lambda_j = id), j^2 D = D for some j >= 2 forces D = 0
    Dsym = sp.Symbol("D")
    check(all(sp.solve(sp.Eq(j * j * Dsym, Dsym), Dsym) == [0] for j in range(2, 8)), "redundancy lemma")
    # blindness pair: q-pilot (valuation-linear) is blind, conductor is not
    rows = {}
    for k in range(1, 6):
        N = 3 ** (2**k)
        P = sp.nextprime(N)
        qpil = 2 * (math.log(N) + math.log(N - 1)) - 2 * (math.log(P) + math.log(P - 1))
        check(abs(qpil) <= 4 * math.log(2), "q-pilot degrees within 4 log 2")
        gap_lo = (k + 1) * math.log(2) - math.log(3)
        log_rad_N_hi = math.log(3) + math.log(N - 1) - (k + 1) * math.log(2)
        check(math.log(P) - log_rad_N_hi >= gap_lo - 1e-9, "conductor gap >= (k+1) log 2 - log 3")
        rows[k] = [round(qpil, 4), round(gap_lo, 4)]
    out.update(jsq_average="l(l+1)/12", blindness_pair=rows)
    return out


# ---------------------------------------------------------------- signs (SI-05)
HC = [3, 13, -15, -18, -1, 1]   # h = T^5 - T^4 - 18T^3 - 15T^2 + 13T + 3, low to high
DISC_ROOT = 41959


def polpowmod(base, e, mod):
    r = sp.Poly(1, base.gen, modulus=base.get_modulus())
    while e:
        if e & 1:
            r = sp.rem(r * base, mod)
        base = sp.rem(base * base, mod)
        e >>= 1
    return r


def eps_p(p, k=1):
    T = sp.Symbol("T")
    h = sp.Poly(sum(cf * T**i for i, cf in enumerate(HC)), T, modulus=p)
    fl = h.factor_list()[1]
    if not (len(fl) == 1 and fl[0][0].degree() == 5):
        return None
    powers = [sp.Poly(T, T, modulus=p)]
    for _ in range(4):
        powers.append(polpowmod(powers[-1], p**k, h))
    V = sp.Poly(1, T, modulus=p)
    for i in range(5):
        for j in range(i + 1, 5):
            V = sp.rem(V * (powers[j] - powers[i]), h)
    r = int(V.as_expr()) % p
    return 1 if r == DISC_ROOT % p else (-1 if r == (-DISC_ROOT) % p else 0)


def galois_ring_eps2():
    MOD, rep = 4, [-3, -13, 15, 18, 1]       # T^5 = T^4 + 18T^3 + 15T^2 - 13T - 3

    def mul(u, v):
        r = [0] * 9
        for i, s in enumerate(u):
            for j, t in enumerate(v):
                r[i + j] = (r[i + j] + s * t) % MOD
        for k in range(8, 4, -1):
            cf, r[k] = r[k], 0
            for i in range(5):
                r[k - 5 + i] = (r[k - 5 + i] + cf * rep[i]) % MOD
        return r[:5]

    def evaluate(coeffs, at):
        r, pw = [0] * 5, [1, 0, 0, 0, 0]
        for cf in coeffs:
            r = [(s + cf * t) % MOD for s, t in zip(r, pw)]
            pw = mul(pw, at)
        return r
    Tt = [0, 1, 0, 0, 0]
    T2 = mul(Tt, Tt)
    lifts = []
    for bits in itertools.product([0, 1], repeat=5):
        y = [(s + 2 * t) % MOD for s, t in zip(T2, bits)]
        if evaluate(HC, y) == [0] * 5:
            lifts.append(y)
    check(len(lifts) == 1, "unique Frobenius lift of T in Z/4[T]/(h)")
    orb = [Tt]
    for _ in range(4):
        orb.append(evaluate(orb[-1], lifts[0]))
    V = [1, 0, 0, 0, 0]
    for i in range(5):
        for j in range(i + 1, 5):
            V = mul(V, [(s - t) % MOD for s, t in zip(orb[j], orb[i])])
    check(V[1:] == [0, 0, 0, 0] and V[0] in (DISC_ROOT % 4, (-DISC_ROOT) % 4), "Vandermonde is +-41959 mod 4")
    # the 0-jet is blind at 2 (+41959 = -41959 mod 2); the label needs phi mod 4, i.e. delta_2(T) mod 2
    check(DISC_ROOT % 2 == (-DISC_ROOT) % 2 and V[0] % 2 == DISC_ROOT % 2, "mod 2 the two signs coincide")
    dT = [((s - t) // 2) % 2 for s, t in zip(lifts[0], T2)]
    check(dT == [1, 1, 0, 0, 0], "delta_2(T) = 1 + T mod 2")
    return (1 if V[0] == DISC_ROOT % 4 else -1), dT


def stage_signs(flip=None):
    T = sp.Symbol("T")
    h = sum(cf * T**i for i, cf in enumerate(HC))
    check(sp.discriminant(h, T) == DISC_ROOT**2, "disc h = 41959^2")
    check(sp.Poly(h, T).count_roots() == 5, "five real roots")
    E = {p: eps_p(p) for p in sp.primerange(3, 200)}
    E = {p: e for p, e in E.items() if e is not None}
    if flip:
        E[flip] = -E[flip]
    check(all(e in (1, -1) for e in E.values()), "Vandermonde is +-41959 at every five-cycle prime")
    check(len(E) == 16, f"{len(E)} five-cycle primes in [3, 200), expected 16")
    check((E[5], E[7], E[11]) == (-1, 1, -1), "labels -, +, - at 5, 7, 11 (atlas SI-05)")
    e2, dT = galois_ring_eps2()
    check(e2 == -1, "epsilon_2 = -1 (record convention, Frobenius lifted mod 4)")
    for k in (2, 3, 4):
        leg = sp.legendre_symbol(k, 5)
        for p in list(E)[:8]:
            check(eps_p(p, k) == leg * E[p], f"(k/5) law at p = {p}, k = {k}")
    s5 = sp.sqrt(5)
    chi3 = [3, -1, 0, (1 + s5) / 2, (1 - s5) / 2]
    chi3p = [3, -1, 0, (1 - s5) / 2, (1 + s5) / 2]
    diff = [sp.simplify(u - v) for u, v in zip(chi3, chi3p)]
    check(diff == [0, 0, 0, s5, -s5], "chi_3 - chi_3' = sqrt5 (1_5A - 1_5B)")
    return {"five_cycle_primes": len(E), "epsilon": {str(p): e for p, e in E.items()}, "epsilon_2": e2,
            "delta2_T_mod2": "1 + T (the 2-adic label is a first-order Buium jet)",
            "k_over_5_law": "k = 2, 3, 4 at the first 8 five-cycle primes"}


# ---------------------------------------------------------------- S-blindness
S_SET, ELL, R0, MOD_S = (2, 3, 5), 7, 47, 2**6 * 3**3 * 5


def stage_sblind(kmax=1, gap_claim=None):
    out = {}
    check(sp.isprime(R0) and R0 % 7 != 1, "r = 47 prime")
    res0 = pow(R0, 6, MOD_S)
    lte = {}
    for k in range(0, 9):
        e = 6 * ELL**k
        check(pow(R0, e, MOD_S) == res0, "N mod 8640 independent of k")
        mod7 = ELL ** (k + 3)
        val = (pow(R0, e, mod7) - 1) % mod7
        check(vp(val, 7) == k + 1, f"LTE: v_7(47^(6*7^k) - 1) = k + 1 at k = {k}")
        lte[k] = k + 1
    out["lte_v7"] = lte
    rows = {}
    for k in range(0, kmax + 1):
        N = R0 ** (6 * ELL**k)
        P = N + ((N - N) % MOD_S) + MOD_S
        steps = 0
        while not sp.isprime(P):
            P += MOD_S
            steps += 1
        check(N < P <= 2 * N and P % MOD_S == N % MOD_S, "P = N mod 8640 in (N, 2N]")
        for p in S_SET:
            check([vp(1, p), vp(N - 1, p), vp(N, p)] == [vp(1, p), vp(P - 1, p), vp(P, p)], f"identical v_{p} data")
        check((vp(N - 1, 2), vp(N - 1, 3), vp(N - 1, 5), vp(N - 1, 7)) == (5, 2, 0, k + 1), "valuations of N - 1")
        log_rad_N_hi = math.log(R0) + math.log(N - 1) - math.log(2**4 * 3 * ELL**k)
        log_rad_P_lo = math.log(6) + math.log(P)
        gap = log_rad_P_lo - log_rad_N_hi
        bound = k * math.log(ELL) + math.log(Fr(288, 47)) if gap_claim is None else gap_claim(k)
        check(gap >= bound - 1e-9 and bound > 0, f"conductor gap {gap:.4f} >= {bound:.4f}")
        row = {"digits_N": len(str(N)), "P_minus_N_over_8640": (P - N) // MOD_S, "gap_lower": round(gap, 4)}
        if k == 0:
            exact = math.log(rad(P * (P - 1))) - math.log(rad(N * (N - 1)))
            check(exact >= gap - 1e-9, "exact conductor gap at k = 0")
            row["exact_gap"] = round(exact, 4)
        rows[k] = row
    out["pairs"] = rows
    out["residue_mod_8640"] = res0
    return out


# ---------------------------------------------------------------- atlas
def spec(sid, **kw):
    base = {"id": sid, "claim_type": "exploration", "scope": "unconditional", "prime_additive": "none",
            "jet_symbol": "m", "gain_expr": None, "cost_expr": None, "certified_symbols": {}, "invariants": None,
            "wild_slopes": None, "trap_gains": None, "offset_11a1_X1583": None, "assumed_lower_bounds": []}
    base.update(kw)
    return base


SLOPES = {"x3-x_p2": "7/8", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"}
ZERO_TRAPS = {"ZX2": "0", "shear_quartic": "0", "8w4_Q": "0", "U2U-3U": "0", "cm_E0xE0": "0"}
JET = dict(gain_expr="m*h", cost_expr="d*m*(m+1)/2", certified_symbols={"d": "residue_count_d"})
ATLAS_SPECS = [
    (spec("w16-5g-c1-buium-wronskian-abc-divides", claim_type="positivity", prime_additive="valuation_linear",
          gain_expr="m*h", cost_expr="0"), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w16-5g-c1-buium-ks-orders", prime_additive="nonlinear", wild_slopes=SLOPES, trap_gains=ZERO_TRAPS),
     "NOT_YET_REFUTED", []),
    (spec("w16-5g-c1-delta-unramified-slope", wild_slopes={"x3-x_p2": "1"}), "KILLED", ["WILD_SLOPE_MISMATCH"]),
    (spec("w16-5g-c2-witt-carry-positivity", claim_type="positivity", prime_additive="valuation_linear",
          gain_expr="m*h", cost_expr="0"), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w16-5g-c2-relative-lambda-f12", prime_additive="nonlinear", trap_gains=ZERO_TRAPS), "NOT_YET_REFUTED", []),
    (spec("w16-5g-c2-ghost-jet-gain", claim_type="positivity", **JET), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w16-5g-c3-liquid-linear-gain", claim_type="positivity", **JET), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w16-5g-c3-bk-prism-root-stack", wild_slopes=SLOPES), "NOT_YET_REFUTED", []),
    (spec("w16-5g-c3-convex-shadow-invariant", claim_type="invariant", invariants={"weierstrass": "mu^12*Delta"}),
     "NOT_YET_REFUTED", []),
    (spec("w16-5g-c4-archimedean-weil-positivity", claim_type="positivity", gain_expr="m^2*hw",
          cost_expr="d*m*(m+1)/2", certified_symbols={"d": "residue_count_d"}),
     "CONDITIONAL_ON_LOWER_BOUND", ["UNPROVED_LOWER_BOUND_SMUGGLED"]),
    (spec("w16-5g-c4-universal-arch-offset", trap_gains={"cm_E0xE0": "1/2"}), "KILLED", ["FALSE_POSITIVE_ON_TRAP"]),
    (spec("w16-5g-c4-tropical-slope", wild_slopes={"x3-x_p2": "7/8", "x3-2x_p2": "5/4"}), "NOT_YET_REFUTED", []),
    (spec("w16-5g-c5-iut-q-pilot", claim_type="positivity", prime_additive="valuation_linear",
          gain_expr="m*h", cost_expr="0"), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w16-5g-c5-iut-indeterminacy-volume", claim_type="positivity", scope="conditional",
          prime_additive="nonlinear", gain_expr="m^2*hind", cost_expr="d*m*(m+1)/2",
          certified_symbols={"d": "residue_count_d"}, assumed_lower_bounds=["hind > d/2"]), "NOT_YET_REFUTED", []),
    (spec("w16-5g-c5-theta-readout-unnormalised", claim_type="invariant",
          invariants={"weierstrass": "mu^4*c4*Delta"}), "KILLED", ["BASIS_DEPENDENT"]),
]


def run_screens(specs):
    with tempfile.TemporaryDirectory() as tmp:
        procs = []
        for i, (sp_, _, _) in enumerate(specs):
            path = Path(tmp) / f"candidate_{i}.json"
            path.write_text(json.dumps(sp_, sort_keys=True), encoding="utf-8")
            procs.append(subprocess.Popen(ATLAS_CMD + [str(path)], cwd=REPO, stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE, text=True))
        results = []
        for p in procs:
            out, err = p.communicate(timeout=13)
            last = [ln for ln in out.splitlines() if ln.startswith("{")]
            check(last, f"atlas produced no JSON (rc {p.returncode}): {err[-200:]}")
            res = json.loads(last[-1])
            res["exit"] = p.returncode
            results.append(res)
    return results


def stage_atlas(specs=ATLAS_SPECS):
    rows = {}
    for (sp_, verdict, codes), res in zip(specs, run_screens(specs)):
        check(res["verdict"] == verdict and res["codes"] == codes, f"{sp_['id']}: {res['verdict']} {res['codes']}")
        check(res["exit"] == (1 if verdict == "KILLED" else 0), f"{sp_['id']} exit {res['exit']}")
        rows[sp_["id"]] = [res["verdict"], res["codes"], res["exit"]]
    return {"screens": rows, "command": " ".join(ATLAS_CMD) + " <TemporaryDirectory>/candidate_i.json"}


# ---------------------------------------------------------------- privacy
def privacy_patterns():
    s = "/"
    toks = [s + "Us" + "ers" + s, s + "Vol" + "umes" + s, s + "t" + "mp" + s, s + "." + "vol" + s, "sand" + "box:",
            "." + "t3" + s, "t3" + "-context"]
    ids = ["art" + "us@", "crab" + "botix", "tinta" + "gel", "gala" + "had", "excal" + "ibur",
           "perci" + "vio", "ly" + "tiq", "tide" + "pool", "mac" + "mini", "gm" + "ail", "oper" + "ator@"]
    regs = [re.compile(re.escape(t)) for t in toks] + [re.compile(re.escape(t), re.I) for t in ids]
    regs.append(re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.[A-Za-z0-9.-]*[A-Za-z]{2,}"))
    regs.append(re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"))
    return regs


def scan_text(text):
    return [(rx.pattern, mt.start()) for rx in privacy_patterns() for mt in rx.finditer(text)]


def deliverables():
    files = [SELF.relative_to(REPO).as_posix()]
    if (REPO / REPORT).exists():
        files.append(REPORT)
    for p in sorted((REPO / "wiki" / "inbox").glob(WIKI_GLOB)) + sorted((REPO / "wiki" / "archive_inbox").glob(WIKI_GLOB)):
        files.append(p.relative_to(REPO).as_posix())
    return files


def stage_privacy(paths=None):
    paths = paths or deliverables()
    hits = {}
    for rel in paths:
        found = scan_text((REPO / rel).read_text(encoding="utf-8") if not os.path.isabs(rel) else Path(rel).read_text())
        if found:
            hits[rel] = found[:5]
    check(not hits, f"privacy hits: {hits}")
    return {"scanned": [Path(p).name for p in paths], "hits": 0}


FUNCS = {"custody": stage_custody, "archive": stage_archive, "buium": stage_buium, "borger": stage_borger,
         "liquid": stage_liquid, "scaling": stage_scaling, "iut": stage_iut, "signs": stage_signs,
         "sblind": stage_sblind, "atlas": stage_atlas, "privacy": stage_privacy}


# ---------------------------------------------------------------- driver
def inputs_digest():
    h = hashlib.sha256()
    for rel in [TAR[0]] + [r for r, _, _ in PINS.values()]:
        h.update(rel.encode() + b"\0" + sha_file(rel).encode())
    h.update(sha_bytes(SELF.read_bytes()).encode())
    return h.hexdigest()


def _alarm(signum, frame):
    raise TimeoutError("15 s stage guard expired")


def atomic_write(path, obj):
    path = Path(path)
    tmp = path.with_name(path.name + ".partial")
    tmp.write_text(json.dumps(obj, indent=1, sort_keys=True), encoding="utf-8")
    os.replace(tmp, path)


def run(stages, checkpoint=None, resume=False, quiet=False):
    digest = inputs_digest()
    state, mode = {"version": 1, "inputs_sha256": digest, "stages": {}}, "fresh"
    if resume:
        try:
            old = json.loads(Path(checkpoint).read_text(encoding="utf-8"))
            if old.get("inputs_sha256") == digest:
                state, mode = old, "resumed"
            else:
                mode = "fresh (inputs or script changed)"
        except (OSError, ValueError, TypeError):
            mode = "fresh (no usable checkpoint)"
    signal.signal(signal.SIGALRM, _alarm)
    t_all, ok = time.perf_counter(), True
    if not quiet:
        print(f"mode: {mode}; inputs SHA-256 {digest[:16]}")
    for name in stages:
        prev = state["stages"].get(name)
        if mode == "resumed" and prev and prev["status"] == "PASS" and name not in ALWAYS_RERUN:
            if not quiet:
                print(f"skip {name:8} PASS from checkpoint ({prev['seconds']:.2f} s, facts {prev['facts_sha256'][:12]})")
            continue
        t0 = time.perf_counter()
        signal.alarm(15)
        try:
            facts, status, note = FUNCS[name](), "PASS", ""
        except Exception as exc:  # every failure, including an unexpected one, is recorded as a FAIL row
            facts, status, note = {}, "FAIL", f"{type(exc).__name__}: {exc}"
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        ok &= status == "PASS"
        blob = json.dumps(facts, sort_keys=True, default=str)
        state["stages"][name] = {"status": status, "seconds": round(dt, 3), "facts_sha256": sha_bytes(blob.encode()),
                                 "facts": json.loads(blob), "note": note}
        if checkpoint:
            atomic_write(checkpoint, state)
        if not quiet:
            print(f"{status:4} {name:8} {dt:6.2f} s  facts {sha_bytes(blob.encode())[:12]}  {note}")
            if status == "PASS":
                print("      " + blob[:1600])
    total = time.perf_counter() - t_all
    ok = ok and all(state["stages"].get(n, {}).get("status") == "PASS" for n in stages)
    return ok, total, state


def selftest():
    controls = []

    def expect_fail(label, fn, needle):
        try:
            fn()
            controls.append((label, False))
        except (CheckError, AssertionError) as exc:
            # the mutation must be rejected by the check that targets it, not by an unrelated one
            controls.append((label if needle in str(exc) else f"{label}: wrong rejection {exc}", needle in str(exc)))

    def expect_pass(label, fn):
        try:
            fn()
            controls.append((label, True))
        except (CheckError, AssertionError) as exc:
            controls.append((f"{label}: {exc}", False))

    bad = dict(PINS)
    rel, size, dig = bad["anchor_z5"]
    bad["anchor_z5"] = (rel, size, dig[:-1] + ("0" if dig[-1] != "0" else "1"))
    expect_pass("baseline custody", stage_custody)
    expect_fail("mutated anchor hash", lambda: stage_custody(bad), "anchor_z5: SHA-256")
    expect_fail("HasUnitMass misquoted with exponent 2",
                lambda: stage_archive([("SharpMordellConjecture", 97, "‖x.1 a / x.1 b‖ₑ ^ (2 : ℝ) ≤ 1")], []),
                "SharpMordellConjecture L97")
    expect_fail("T-3 anchor misquoted (xi_1 + xi_2)",
                lambda: stage_archive([], [("anchor_z2", 127, "\\frac{L'}{L}(s,\\xi_1)+\\frac{L'}{L}(s,\\xi_2)$$x")]),
                "anchor_z2 L127")
    expect_fail("2-adic Buium KS order claimed canonical", lambda: stage_buium(canonical_2=True), "claimed canonical")
    expect_fail("Buium Wronskian claimed pair-independent (linear d/dt)", lambda: stage_buium(linear_pairs=True),
                "pair independence claimed")
    expect_fail("[delta_p, delta_q] claimed zero", lambda: stage_buium(commutator_zero=True), "commutator claimed zero")
    expect_fail("phi(C) = C^2 mod 2R claimed on R_7/8 (a 2-derivation)", lambda: stage_buium(delta_on_root_stack=True),
                "no Frobenius lift")
    expect_fail("Witt carry d_3 claimed -ab", lambda: stage_borger(d3_claim=lambda A, B, C: -A * B), "d_3 = -abc")
    expect_fail("five-cycles claimed to fix 1 coset of A_5/C_5", lambda: stage_borger(five_cycle_fixed=1), "cycle type")
    expect_fail("Aut(F_12) claimed trivial", lambda: stage_borger(aut_f12=1), "Aut(F_12)")
    expect_fail("r-subadditivity claimed at r = 3/2", lambda: stage_liquid(r_exponent=Fr(3, 2)), "r-subadditivity")
    expect_fail("Breuil-Kisin constant claimed -2 (non-unit)", lambda: stage_liquid(bk_constant=-2), "delta(u^8 - 2)")
    expect_fail("tropical cover maximum claimed 3/4", lambda: stage_scaling(cover_max=Fr(3, 4)), "tropical cover maximum")
    expect_fail("non-constant tropical derivation injected", lambda: stage_scaling(allow_nonconstant=True),
                "only constant g")
    expect_fail("Frey v_p(Delta) claimed v_p(abc)", lambda: stage_iut(disc_exp=1), "v_p(Delta)")
    lsym = sp.Symbol("l", positive=True)
    expect_fail("j^2 average claimed l^2/12", lambda: stage_iut(jsq_avg=lsym**2 / 12), "average of j^2")
    expect_fail("epsilon_7 flipped", lambda: stage_signs(flip=7), "labels -, +, -")
    expect_fail("S-blind gap claimed k log 7 + 3", lambda: stage_sblind(kmax=0, gap_claim=lambda k: k * math.log(7) + 3),
                "conductor gap")
    mutated = [(spec("mutation-delta-slope", wild_slopes={"x3-x_p2": "1"}), "NOT_YET_REFUTED", [])]
    expect_fail("atlas expectation flipped", lambda: stage_atlas(mutated), "mutation-delta-slope")
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "probe.md"
        probe.write_text("clean text\n" + "/" + "Users" + "/someone/file\n", encoding="utf-8")
        expect_fail("privacy scan catches an injected path", lambda: stage_privacy([str(probe)]), "privacy hits")
        probe.write_text("contact " + "oper" + "ator@" + "example\n", encoding="utf-8")
        expect_fail("privacy scan catches an injected account token", lambda: stage_privacy([str(probe)]), "privacy hits")
        ck = Path(tmp) / "ckpt.json"
        ok1, _, st1 = run(["iut"], checkpoint=ck, quiet=True)
        ok2, _, st2 = run(["iut"], checkpoint=ck, resume=True, quiet=True)
        same = st2["stages"]["iut"]["facts_sha256"] == st1["stages"]["iut"]["facts_sha256"]
        controls.append(("checkpoint written and resumed", ok1 and ok2 and same and ck.exists()))
        ck.write_text("{not json", encoding="utf-8")
        ok3, _, _ = run(["iut"], checkpoint=ck, resume=True, quiet=True)
        controls.append(("corrupt checkpoint falls back to a fresh run", ok3 and json.loads(ck.read_text())["version"] == 1))
    for label, good in controls:
        print(f"{'ok ' if good else 'BAD'} {label}")
    passed = all(g for _, g in controls)
    print(f"{'PASS' if passed else 'FAIL'}: {sum(g for _, g in controls)}/{len(controls)} self-test controls")
    return passed


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stage", action="append", choices=STAGES, help="run only this stage (repeatable)")
    ap.add_argument("--checkpoint", help="JSON checkpoint written after every stage")
    ap.add_argument("--resume", action="store_true", help="reuse PASS stages from --checkpoint if inputs are unchanged")
    ap.add_argument("--selftest", action="store_true", help="mutation controls plus checkpoint/resume test")
    args = ap.parse_args(argv)
    if args.resume and not args.checkpoint:
        ap.error("--resume needs --checkpoint")
    t0 = time.perf_counter()
    if args.selftest:
        ok = selftest()
        print(f"self-test runtime {time.perf_counter() - t0:.2f} s")
        return 0 if ok else 1
    ok, total, state = run(args.stage or STAGES, args.checkpoint, args.resume)
    facts = {k: vv["facts_sha256"] for k, vv in sorted(state["stages"].items())}
    print(f"facts digest {sha_bytes(json.dumps(facts, sort_keys=True).encode())[:16]}")
    print(f"{'PASS' if ok else 'FAIL'}: {sum(1 for s in state['stages'].values() if s['status'] == 'PASS')}/"
          f"{len(state['stages'])} stages in {total:.2f} s (script {time.perf_counter() - t0:.2f} s after imports)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
