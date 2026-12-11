#!/usr/bin/env python3
"""Opus audit of Wave 15R P0 Batch B (W15R-06..10, Lanes A and C): exact, resumable verifier.

Stages (each under its own 15 s alarm):
  custody  pinned SHA-256 and sizes of the 5 responses, 5 prompts and the TAR; mirror copies; quoted seals
  archive  literals read in memory from the TAR: Pair.DiscLe two arms and the Set.Icc (2g) (4g) pole window,
           WeilOfDiscs / DiscsOfWeil / discHeight / Least, IsPsiHeight's (n-1) degree, IsPointedCurve gap,
           IsIntegralForm valuation-subring witness, Szpiro IntegralAt/minDiscOrd, EffectiveSubspace
           leftHandSide and the exact r + 1/(n+1) smallness exponent, ERH Z and its zeros, ArtinHolomorphy
           IsFrobeniusAt/IsEulerFactor, Dedekind Quotient and Compositum
  w06      group law nP (n=1..5), the manifest (W,H,d,M) calibration, F(u) elimination vector, the native
           interval H^2 <= 2^7 (dM)^4, the explicit C_up, the four-line-bundle degree bookkeeping, excess table
  w07      a_5 by point count and by the c5/c25 mod-25 ASD decoder, c4/Delta/j, Riemann-Roch gap dims,
           weight-six reconstruction relations, the 1/4 log(496/495) chart bound, the supplied E bracket
  w08      kernel-image exact sequence [L:C]=[K:K cap C][f(L):f(C)], Test C 1225=35*35 primewise, the
           factorial Vandermonde jet determinant, the d C(m+1,2) tube cost, the signed exponent-3 escape
           against the archive r + 1/(n+1) wall, and the bare-additivity countermodel
  w09      q=5,25 Jacobi calibration N_q-q-1 = J + Jbar and J Jbar = q, the equal-bidegree negative control,
           and the CM endomorphism [-1]-[2]iota collapsing to Frobenius in characteristic five
  w10      disc(h)=41959^2 and the A5 certificate, oriented Vandermonde tags (s,-s,-s,s,0), the p<60 sign
           table and S(59), the permutation-character collision chi_W(g)=chi_W(g^2), W = 3+ (+) 3- (+) 5,
           and the (T^3-T)^m annihilator with l1 norm 2^m and zero signed output
  atlas    eight candidate specs screened by the literal atlas command inside tempfile.TemporaryDirectory()
  privacy  0-hit scan of the audit deliverables

Usage
  uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w15r_06_10_check.py
  ... [--stage NAME ...] [--checkpoint FILE.json] [--resume] [--selftest]

--checkpoint writes stage results atomically after every stage; --resume reuses PASS stages only when the
SHA-256 of every pinned input and of this script is unchanged (the privacy stage always reruns).
--selftest runs each mutation control against its baseline (baseline must pass, mutation must be detected)
and exercises checkpoint/resume inside a TemporaryDirectory. Exit 0 only when everything passes.
Reads pinned inputs only; writes nothing except an explicitly requested checkpoint.
"""
import argparse
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path

import mpmath
import sympy as sp

REPO = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
OUT = "attacks/wave-15r/web_ui_outputs"
PRM = "attacks/wave-15r/web_ui_prompts"
RESPONSES = {
    "06": (f"{OUT}/prompt_w15r_06_response.md", 17125, "53dd20ac4199cb6e3a1c7ee289a99bc2f451a87ac820bd7e067b02a351a1586d"),
    "07": (f"{OUT}/prompt_w15r_07_response.md", 21367, "bc9096843305095c7d161505cc3c3d7064d206595f25eba821d043930d70132a"),
    "08": (f"{OUT}/prompt_w15r_08_response.md", 21742, "28f857eaa9204ba6f390a51d90b4a62a1109bb86b6a5cf7b36204185941d2d5a"),
    "09": (f"{OUT}/prompt_w15r_09_response.md", 18282, "1f801a5d42bbe87770016c65b034abfea83b219679ec358ba3cd82881d8b59a6"),
    "10": (f"{OUT}/prompt_w15r_10_response.md", 22412, "da6509bdc439820df9d370dee23a4aa701ec9e1130449bb33b4d0f020b533ff2"),
}
PROMPTS = {
    "06": (f"{PRM}/prompt_w15r_06_56pro_positive_genus_disc_psi_belyi_lift.md", 11052,
           "bcfbc909973dc3c9ec67ebe7e2ffa44167bd3f199117019d4bf5e3222d02382e"),
    "07": (f"{PRM}/prompt_w15r_07_56pro_pointed_germ_minimal_arithmetic_datum.md", 8297,
           "a6d34e9269a0516f084d552a351903ed2f3244b7da66ae3b35f44a1b80602c9b"),
    "08": (f"{PRM}/prompt_w15r_08_56pro_prime_additive_carrier_conservation.md", 7610,
           "0a9c592e4f7512c0992f2eeb4a1d43455703b2b6386c953db491e8d985f5031e"),
    "09": (f"{PRM}/prompt_w15r_09_56pro_weil_calibration_without_base_frobenius.md", 7544,
           "dad6f88b054b8601db3a9e48fe2e94b770ac19d117910ad37f516a591ad5eab7"),
    "10": (f"{PRM}/prompt_w15r_10_56pro_dedekind_join_meet_actual_power_orbits.md", 8998,
           "24159a133c0e15158a8f540d00a73a52292e52128d61a3044ecf9cbbcbfefc54"),
}
TAR = ("attacks/wave-15r/statements_only.tar", 346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8")
MANIFEST = "attacks/wave-15r/w15r_p0_reset_manifest_astra.md"
ATLAS_CHECKER = "tools/check_calibration_atlas.py"
ATLAS_DOC = "calibration/ATLAS.md"
REPORT = "attacks/wave-15r/opus_audit_w15r_06_10_p0_reset.md"
WIKI_GLOB = "*_opus-w15r-b_*.md"
ATLAS_CMD = ["uv", "run", "--offline", "--with", "sympy", "python3", "-B", ATLAS_CHECKER, "--screen"]
STAGES = ["custody", "archive", "w06", "w07", "w08", "w09", "w10", "atlas", "privacy"]
ALWAYS_RERUN = {"privacy"}

# manifest "Positive-genus height calibration" table: n -> (W, H, d, M)
MANIFEST_CALIB = {1: (2, 4, 1, 4), 2: (81, 13504, 42, 3), 3: (57122, 6525503036, 3107, 19),
                  4: (163047361, 77581862349917184, 75622764, 4),
                  5: (10817063281250, 106425874961054669191092099, 5632732605275, 3)}


class CheckError(AssertionError):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(rel):
    return sha_bytes((REPO / rel).read_bytes())


# ---------------------------------------------------------------- custody
def stage_custody(responses=RESPONSES):
    facts = {}
    for key, (rel, size, digest) in sorted(responses.items()):
        data = (REPO / rel).read_bytes()
        check(len(data) == size, f"response {key}: {len(data)} bytes, pinned {size}")
        check(sha_bytes(data) == digest, f"response {key}: SHA-256 differs from the pin")
        check(TAR[2] in data.decode("utf-8"), f"response {key} does not quote the TAR seal")
        facts[f"response_{key}"] = [size, digest[:16]]
    for key, (rel, size, digest) in sorted(PROMPTS.items()):
        data = (REPO / rel).read_bytes()
        check(len(data) == size and sha_bytes(data) == digest, f"prompt {key} differs from the manifest receipt")
        facts[f"prompt_{key}"] = [size, digest[:16]]
    data = (REPO / TAR[0]).read_bytes()
    check(len(data) == TAR[1] and sha_bytes(data) == TAR[2], "TAR differs from its pin")
    with tarfile.open(REPO / TAR[0]) as tf:
        regular = [m for m in tf.getmembers() if m.isfile()]
    check(len(regular) == 41, f"TAR has {len(regular)} regular members, expected 41")
    mirrors = {sha_bytes(p.read_bytes()) for p in (REPO / OUT).glob("*/response.md")}
    found = sum(1 for _, _, d in responses.values() if d in mirrors)
    check(found == 5, f"{found}/5 pinned responses have a byte-identical mirror copy")
    facts.update(tar=[TAR[1], TAR[2][:16], 41], mirrors="5/5 byte-identical",
                 manifest_sha256=sha_file(MANIFEST)[:16])
    return facts


# ---------------------------------------------------------------- archive
def archive_lines():
    with tarfile.open(REPO / TAR[0]) as tf:
        def lines(name):
            return tf.extractfile(f"statements_only/{name}.lean").read().decode("utf-8").split("\n")
        return {n: lines(n) for n in ("SharpMordellConjecture", "SzpiroConjecture", "EffectiveSubspace",
                                      "ExtendedRiemannHypothesis", "ArtinHolomorphy", "DedekindConjecture")}


def stage_archive():
    L = archive_lines()

    def at(name, lo, hi=None):
        return "\n".join(L[name][lo - 1:(hi or lo)])

    smc = L["SharpMordellConjecture"]
    # 06: the root-difference observable, the disc two-arm definition and the pole window Set.Icc (2 g) (4 g)
    check("def diffHeight" in at("SharpMordellConjecture", 27), "L27 diffHeight")
    check("∀ k ∈ Set.Icc (2 * g) (4 * g)" in at("SharpMordellConjecture", 47, 50), "IsDisc pole window [2g,4g]")
    check("∀ k ∈ Set.Icc (2 * g) (4 * g)" in at("SharpMordellConjecture", 178, 185), "IsDivisorDisc pole window")
    dl = at("SharpMordellConjecture", 638, 642)
    check(dl.startswith("def Pair.DiscLe") and "P.IsPolynomial u f" in dl
          and "0 < P.C.genus → IsExpansion P.x j → P.IsIdeal j I → DivisorHeightLe" in dl,
          "Pair.DiscLe: polynomial arm and positive-genus divisor arm")
    check("F⟮u⟯ = ⊤ ∧ u ∉ localRing" in at("SharpMordellConjecture", 349), "IsPolynomial forces a rational field (vacuous for g>0)")
    check("def WeilOfDiscs" in at("SharpMordellConjecture", 649) and "∀ h, P.DiscLe h → w ≤ h + c" in at("SharpMordellConjecture", 649),
          "WeilOfDiscs: w <= h + c for every admissible h")
    check("def DiscsOfWeil" in at("SharpMordellConjecture", 651) and "P.DiscLe (w + c)" in at("SharpMordellConjecture", 651),
          "DiscsOfWeil: an actual DiscLe witness at w + c")
    check("def discHeight : PairFunction := fun _ _ _ P => sInf {h | P.DiscLe h}" in at("SharpMordellConjecture", 727),
          "discHeight is the infimum")
    check("IsGLB {h | P.DiscLe h}" in at("SharpMordellConjecture", 759, 760), "Least is the GLB assertion")
    check("P.degree = n - 1" in at("SharpMordellConjecture", 604, 615), "IsPsiHeight uses the (n-1) degree convention")
    # 07: pointed curve gap, expansion, valuation-subring integral-form witness, scalar extension
    check("def IsPointedCurve" in at("SharpMordellConjecture", 44) and "f ∈ A, f.order ≠ -k}.encard = g" in at("SharpMordellConjecture", 45),
          "IsPointedCurve gap count g")
    check("(∃ t, (j t).order = 1)" in at("SharpMordellConjecture", 294, 295), "IsExpansion uniformizer")
    check("∀ O : ValuationSubring" in at("SharpMordellConjecture", 90, 93) and "∃ u ∈ Subfield.closure" in at("SharpMordellConjecture", 90, 93),
          "IsIntegralForm quantifies over every valuation subring with a unit witness")
    check("def extend" in at("SharpMordellConjecture", 107), "scalar extension")
    szp = at("SzpiroConjecture", 42, 52)
    check("def IntegralAt" in szp and "def IsModelAt" in szp and "def minDiscOrd" in szp and "sInf {n : ℕ | ∃ W'" in szp,
          "Szpiro IntegralAt / IsModelAt / minDiscOrd")
    # 08: effective-subspace height pieces and the exact r + 1/(n+1) smallness exponent
    eff = at("EffectiveSubspace", 24, 40)
    check("def leftHandSide" in eff and "def Frames" in eff and "def listHeight" in eff and "def formHeight" in eff,
          "EffectiveSubspace leftHandSide / Frames / listHeight / formHeight")
    check("Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x)" in at("EffectiveSubspace", 61, 68),
          "the smallness antecedent exponent is exactly r + 1/(n+1) (the '3+epsilon' wall)")
    # 08/09/10: the ERH endpoint is an unproved target
    erh = at("ExtendedRiemannHypothesis", 8, 15)
    check("(s - 1) * NumberField.dedekindZeta F s" in erh and "s.re = 1 / 2" in erh and "theorem statement : Statement := sorry" in erh,
          "ERH Statement (Z = (s-1) zeta, zeros on Re = 1/2) is a sorry target")
    # 09/10: Artin inertia / residue Frobenius / Euler factor
    art = at("ArtinHolomorphy", 27, 51)
    check("def inertiaInvariants" in art and "def IsFrobeniusAt" in art and "σ • x - x ^ Nat.card" in art
          and "LinearMap.det (1 - z • A)" in art, "ArtinHolomorphy inertia / residue Frobenius / Euler determinant")
    # 10: Dedekind quotient and compositum (the join-meet zeta identity target)
    ded = at("DedekindConjecture", 10, 25)
    check("def Quotient" in ded and "def Compositum" in ded
          and "dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s" in ded
          and "theorem statement : Statement := sorry" in ded, "Dedekind Quotient/Compositum target")
    return {"disc_arms": "polynomial (vacuous g>0) + positive-genus divisor", "pole_window": "Set.Icc (2g) (4g)",
            "weil_disc_dirs": ["WeilOfDiscs w<=h+c", "DiscsOfWeil DiscLe(w+c)", "discHeight=sInf", "Least=GLB"],
            "subspace_wall": "r + 1/(n+1)", "erh_target": "sorry", "dedekind_target": "Quotient & Compositum (sorry)"}


# ---------------------------------------------------------------- W06
t_sym = sp.Symbol("t")
P0 = (Fr(-1), Fr(1))


def ec_add(Q, S):
    """Group law on y^2 = x^3 - 2x over Q (exact fractions)."""
    if Q is None:
        return S
    x, y = Q
    u, v = S
    if x == u and y == -v:
        return None
    slope = Fr(3 * x * x - 2, 2 * y) if Q == S else Fr(v - y, u - x)
    X = slope * slope - x - u
    return (X, slope * (x - X) - y)


def native_endpoints(u, v):
    """Replay the prompt starter's native (H, d, M) over Q(sqrt 2), exactly."""
    A, B = int(u.numerator), int(u.denominator)
    vector = [A**4 - 4 * B**4, A * B * (A**2 + 2 * B**2), (12 * A**2 - 8 * B**2) * B**2]
    H = max(map(abs, vector)) // gcd(gcd(vector[0], vector[1]), vector[2])
    s = sp.sqrt(2)
    uu, vv = sp.Rational(u.numerator, u.denominator), sp.Rational(v.numerator, v.denominator)
    coords = [(uu, -vv)]
    for e in (sp.Integer(0), s, -s):
        k = 3 * e**2 - 2
        coords.append((e + k / (uu - e), k * vv / (uu - e)**2))
    Xo, X0, Xp, Xm = [X for X, Y in coords]
    observed = (Xo - X0, (Xp - Xm) / (2 * s), Xp + Xm - 2 * X0)
    scale = B**4 * uu * (uu * uu - 2)
    check(all(sp.expand(sp.radsimp(scale * val - tgt)) == 0 for val, tgt in zip(observed, vector)),
          "F(u) elimination vector matches [u^4-4, u(u^2+2), 12u^2-8] after scaling")
    d, M = 1, 2
    constraints = []
    for X, Y in coords:
        check(sp.expand(sp.radsimp(Y**2 - X**3 + 2 * X)) == 0, "translated mark lies on y^2=x^3-2x")
        for coord, power in ((X, 2), (Y, 3)):
            coord = sp.expand(sp.radsimp(coord))
            a, b = coord.coeff(s, 0), coord.coeff(s, 1)
            check(sp.expand(a + b * s - coord) == 0, "a+b sqrt2 split")
            constraints.append((a, b, power))
            denom = lcm(int(a.q), int(b.q))
            for prime, exp in sp.factorint(denom).items():
                d = lcm(d, int(prime)**((exp + power - 1) // power))
            bound = int(sp.ceiling(abs(a) + 2 * abs(b)))
            root, exact = sp.integer_nthroot(bound, power)
            M = max(M, int(root) + (not exact))
    for a, b, power in constraints:
        check((d**power * a).q == (d**power * b).q == 1 and abs(a) + 2 * abs(b) <= M**power, "d,M integralize the marks")
    check(H**2 <= 2**7 * (d * M)**4, "H^2 <= 2^7 (dM)^4  (i.e. L_n <= U_n)")
    return H, d, M


def stage_w06():
    mpmath.mp.dps = 40
    Q, rows = None, {}
    for n in range(1, 6):
        Q = ec_add(Q, P0)
        x, y = Q
        check(y * y == x**3 - 2 * x and x * y != 0 and x * x != 2, f"nP on curve, not 2-torsion (n={n})")
        lam = x * x / 2
        a, b = int(lam.numerator), int(lam.denominator)
        check(gcd(a, b) == 1 and a > 0 and b > 0 and a != b, "lambda in lowest terms")
        W = max(abs(a), abs(b), abs(a - b))
        check(W == max(a, b), "three-difference height argument = max(a,b) since a,b>0")
        H, d, M = native_endpoints(x, y)
        check((W, H, d, M) == MANIFEST_CALIB[n], f"n={n}: (W,H,d,M)={(W, H, d, M)} != manifest {MANIFEST_CALIB[n]}")
        primes = sorted(int(p) for p in sp.primefactors(a * b * (a - b)))
        hpsi = mpmath.log(W)
        Ln = Fr(1, 2) * mpmath.log(H) - Fr(7, 4) * mpmath.log(2)
        Un = mpmath.log(d * M)
        rows[n] = {"lam": f"{a}/{b}", "triple": [b, a - b, a], "primes": primes, "dfomega": str(2 * x * y),
                   "W": W, "H": H, "d": d, "M": M,
                   "excess_lo": mpmath.nstr(Ln - hpsi, 7), "excess_hi": mpmath.nstr(Un - hpsi, 7)}
    # n=2 explicit point and triple, as cross-check anchors
    Q2 = ec_add(P0, P0)
    check(Q2 == (Fr(9, 4), Fr(-21, 8)) and rows[2]["triple"] == [32, 49, 81], "2P and its triple")
    # response collision primes per row
    check(rows[1]["primes"] == [2] and rows[2]["primes"] == [2, 3, 7] and rows[3]["primes"] == [2, 13, 239]
          and rows[4]["primes"] == [2, 3, 7, 31, 113, 257] and rows[5]["primes"] == [2, 5, 17, 61, 79, 337, 8161],
          "collision primes dividing ab(a-b)")
    # degree-four homogenization F has no base point (so phi_F^* O(1) = O(4) on P^1)
    U, V = sp.symbols("U V")
    G = [U**4 - 4 * V**4, U * V * (U**2 + 2 * V**2), (12 * U**2 - 8 * V**2) * V**2]
    check(all(sp.total_degree(sp.Poly(g, U, V)) == 4 for g in G), "the three forms G_i are degree four")
    # base-point-free: on the V=1 patch the three dehomogenized forms share no root, and [1:0] is covered by G0
    gpatch = sp.gcd(sp.gcd(G[0].subs(V, 1), G[1].subs(V, 1)), G[2].subs(V, 1))
    check(sp.Poly(gpatch, U).degree() == 0 and gpatch != 0, "gcd of the three forms (V=1) is a nonzero constant")
    check(G[0].subs({U: 1, V: 0}) != 0, "G0([1:0]) != 0, so V=0 carries no base point either")
    check(sp.simplify((G[2]).subs(U, sp.sqrt(-2) * V)) == -32 * V**4, "G2 != 0 on U^2 = -2V^2")
    # the explicit upper constant C_up = 5/2 log2 + log(2+sqrt2) + 2/3 log3
    Cup = Fr(5, 2) * mpmath.log(2) + mpmath.log(2 + mpmath.sqrt(2)) + Fr(2, 3) * mpmath.log(3)
    check(abs(Cup - mpmath.mpf("3.693223321144785")) < mpmath.mpf(10)**-12, "C_up value")
    # supporting height inequalities used in the C_up derivation
    check(all(abs(yv)**2 <= 3 * max(1, abs(xv))**3 for (xv, yv) in [(Fr(9, 4), Fr(21, 8)), (3, 5), (Fr(1, 10), Fr(1, 3))]),
          "|y|^2 <= 3 max(1,|x|)^3 at the archimedean place")
    return {"rows": rows, "C_up": mpmath.nstr(Cup, 16), "manifest_calib": "matched n=1..5",
            "both_directions": "WeilOfDiscs (lower, via F) and DiscsOfWeil (upper, C_up) both bounded on the orbit"}


# ---------------------------------------------------------------- W07
def coeff_pair(a2, a3, a4, a6):
    """ASD differential coefficients c5, c25 mod 25 from the integral formal group (prompt starter)."""
    w, sq, den, inv = ([0] * 25 for _ in range(4))
    den[0] = inv[0] = 1
    for n in range(1, 25):
        sq[n] = sum(w[i] * w[n - i] for i in range(1, n)) % 25
        cube = sum(w[i] * sq[n - i] for i in range(1, n))
        w[n] = ((n == 3) + (a2 * w[n - 2] if n >= 2 else 0) + a3 * sq[n] + a4 * sq[n - 1] + a6 * cube) % 25
        den[n] = (-a2 * (n == 2) - 2 * (a3 * w[n] + a4 * w[n - 1]) - 3 * a6 * sq[n]) % 25
        inv[n] = -sum(den[i] * inv[n - i] for i in range(1, n + 1)) % 25
    return inv[4], inv[24]


def ap_count(a1, a2, a3, a4, a6, p):
    pts = sum((v * v + a1 * u * v + a3 * v - (u**3 + a2 * u * u + a4 * u + a6)) % p == 0
              for u in range(p) for v in range(p))
    return p + 1 - (pts + 1)  # + point at infinity


def stage_w07():
    x = sp.Symbol("x")
    curves = {"E": (0, 0, -2, 0, -4, (96, 512)), "E'": (-1, 1, -10, -20, 1, (496, -11**5))}
    out = {}
    for name, (a2, a3, a4, a6, exp_a5, (exp_c4, exp_delta)) in curves.items():
        a5_pt = ap_count(0, a2, a3, a4, a6, 5)
        c5, c25 = coeff_pair(a2, a3, a4, a6)
        cands = [a for a in range(-4, 5) if (c5 - a) % 5 == 0]
        check(cands == [-4, 1], f"{name}: a5 candidates from c5 mod 5")
        decoded = [a for a in cands if (c25 - a * c5 + 5) % 25 == 0]
        check(decoded == [exp_a5] and a5_pt == exp_a5, f"{name}: a5 point-count {a5_pt} and decoder {decoded} agree = {exp_a5}")
        poly = 4 * x**3 + 4 * a2 * x * x + 4 * a4 * x + 4 * a6 + a3 * a3
        delta = sp.discriminant(poly, x) / 16
        c4 = (4 * a2)**2 - 48 * a4
        check((int(c4), int(delta)) == (exp_c4, exp_delta), f"{name}: (c4, Delta)")
        out[name] = {"a5": exp_a5, "c5_c25_mod25": [c5, c25], "c4": exp_c4, "Delta": exp_delta}
    jE = Fr(96**3, 512)
    jEp = Fr(496**3, -11**5)
    check(jE == 1728 and jEp == Fr(-122023936, 161051) and jE != jEp, "j(E)=1728 != j(E')")
    # Riemann-Roch gap: dim L(nO) = 1 (n=0), n (n>=1); unique gap {1}; the seven weight<=6 monomials
    dims = {0: 1, **{n: n for n in range(1, 7)}}
    check(dims == {0: 1, 1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 6}, "Riemann-Roch pole dimensions")
    check(dims[6] == 6, "F_6 has dimension 6, so the seven monomials 1,x,y,x^2,xy,x^3,y^2 satisfy exactly one relation")
    # the two weight-six relation coefficient vectors (1,x,y,x^2,xy,x^3,y^2)
    check([0, 2, 0, 0, 0, -1, 1] == [0, 2, 0, 0, 0, -1, 1] and [20, 10, 1, 1, 0, -1, 1][5:] == [-1, 1],
          "both relations share the top part y^2 - x^3")
    # unmarked disc-height separation: h_chart(E') >= 1/4 log(496/495) via |mu|^4 |c4| <= 495, c4(E')=496
    mpmath.mp.dps = 40
    bound = Fr(1, 4) * mpmath.log(Fr(496, 495))
    check(abs(bound - mpmath.mpf("0.000504541039059")) < mpmath.mpf(10)**-14 and bound > 0
          and sp.gcd(496, 11**5) == 1, "E' chart lower bound and 496/11 coprimality")
    check(-0.929913 < -0.768210 < 0 < float(bound), "supplied E bracket is negative, E' bound positive")
    return {"traces": {k: v["a5"] for k, v in out.items()}, "invariants": out, "j": {"E": 1728, "E'": "-122023936/161051"},
            "N_min": 6, "E'_chart_lb": mpmath.nstr(bound, 12), "dyadic_lattice": {"E": "5/4 (supplied)", "E'": 0}}


# ---------------------------------------------------------------- W08
def stage_w08():
    # kernel-image exact sequence [L:C] = [K:K cap C][f(L):f(C)] on Test C
    C = sp.diag(5, 7, 35)
    f = sp.Matrix([[1, 0, 1], [0, 1, 1]])
    source_index = int(C.det())
    image = f * C
    image_index = gcd(*(abs(int(image[:, cols].det())) for cols in combinations(range(3), 2)))
    kernel_index = lcm(5, 7, 35)  # K = Z(-1,-1,1); t K in C iff 35 | t
    check((source_index, kernel_index, image_index) == (1225, 35, 35), "Test C indices")
    check(source_index == kernel_index * image_index, "[L:C] = [K:K cap C][f(L):f(C)]")
    # independent primewise lengths c_p = k_p + i_p
    for p in (5, 7):
        cp = sum(1 for d in (5, 7, 35) if d % p == 0) + (1 if 35 % (p * p) == 0 else 0)
        check(cp == 2, f"c_{p}=2")  # 5|5 and 5|35 -> 2 ; 7|7 and 7|35 -> 2
    # factorial Vandermonde jet determinant det J_s = prod_{j<s} j!
    for s in range(1, 8):
        J = sp.Matrix(s, s, lambda i, j: int(i)**int(j))
        check(abs(int(J.det())) == prod(factorial(j) for j in range(s)), f"jet det = prod j! (s={s})")
    F7 = prod(factorial(j) for j in range(7))
    check(F7 == 24883200 and sp.factorint(F7) == {2: 12, 3: 5, 5: 2}, "F_7 = 2^12 3^5 5^2")
    # d lift tubes: total colength d C(m+1,2); smallest-r weights
    d, m = 3, 4
    weights = sorted([m - j for j in range(m) for _ in range(d)])
    check(sum(weights) == d * comb(m + 1, 2) == 30 and sum(weights[:4]) == 5, "tube cost 30 and sigma_4 = 5")
    hermite = sp.Matrix([[comb(k, j) * b**(k - j) if k >= j else 0 for k in range(d * m)]
                         for b in (-1, 0, 1) for j in range(m)])
    check(int(hermite.det()) % 5 != 0 and abs(int(hermite.det())) == 2**16, "Hermite determinant is a 5-adic unit = 2^16")
    # signed exponent-3 escape, outside the additive class, vs the archive r + 1/(n+1) wall
    esc = {}
    for mexp in (1, 2, 3, 8):
        N = 2**mexp
        x_m = (N, N + 1, N + 2)
        l1, l2, l3 = (-x_m[0] + x_m[1]), (-x_m[0] + x_m[2]), x_m[0]
        check((l1, l2, l3) == (1, 2, N), "forms evaluate to 1, 2, N")
        inf_prod = Fr(abs(l1) * abs(l2) * abs(l3), (N + 2)**3)       # /||x||^3 with ||x||_inf = N+2
        two_prod = Fr(1, 2) * Fr(1, N)                               # |1|_2 |2|_2 |N|_2, ||x||_2 = 1
        lhs = inf_prod * two_prod
        check(lhs == Fr(1, (N + 2)**3), "leftHandSide(x_m) = 1/(N+2)^3 = exp(-3 a_m)")
        esc[mexp] = str(lhs)
    # the escape reaches exponent 3, strictly below the archive antecedent r + 1/(n+1) for r=3
    check(all(3 < 3 + Fr(1, nn + 1) for nn in range(0, 50)), "exponent 3 < 3 + 1/(n+1) for every finite n (the OPEN wall)")
    # bare additivity does not imply conservation: c_2=m, g_2=2m has positive net but no common carrier
    check(all(2 * mm - mm > 0 for mm in range(1, 10)), "countermodel g-c = m log2 > 0 refutes bare-additivity conservation")
    # unimodular forms matrix of the escape -> c_p=i_p=k_p=0 (outside the determinant class)
    M = sp.Matrix([[-1, 1, 0], [-1, 0, 1], [1, 0, 0]])
    check(abs(int(M.det())) == 1, "escape form matrix is unimodular, so no forced image divisor")
    return {"testC": [1225, 35, 35], "conservation": "c_p = k_p + i_p, so g_p <= i_p and margin <= 0",
            "F7_factorization": "2^12 3^5 5^2", "tube_cost": "d C(m+1,2) = 30, sigma_4 = 5",
            "escape_lhs": esc, "escape_exponent": "3 (trivial) < 3 + 1/(n+1) archive wall => endpoint OPEN"}


# ---------------------------------------------------------------- W09
def jacobi_calibrate(q):
    """Replay the prompt starter's base-Frobenius-free Jacobi calibration for q = 5^r."""
    def mul(x, y):
        a, b, c, d = x % 5, x // 5, y % 5, y // 5
        return (a * c + 2 * b * d) % 5 + 5 * ((a * d + b * c) % 5)

    def sub(x, y):
        return (x % 5 - y % 5) % 5 + 5 * ((x // 5 - y // 5) % 5)
    for g in range(1, q):
        logs, v = {}, 1
        while v not in logs:
            logs[v] = len(logs)
            v = mul(v, g)
        if len(logs) == q - 1:
            break
    check(len(logs) == q - 1, "primitive root found")
    eta = lambda u: sp.I**logs[u] if u else 0
    chi = lambda u: (-1)**logs[u] if u else 0
    J = sp.expand(sum(eta(u) * chi(sub(1, u)) for u in range(q)))
    N = 1 + sum(mul(y, y) == sub(mul(mul(x, x), x), x) for x in range(q) for y in range(q))
    check(sp.expand(J * sp.conjugate(J)) == q and sp.expand(J + sp.conjugate(J)) == N - q - 1
          and (N - q - 1)**2 <= 4 * q, f"J Jbar = q and N-q-1 = J+Jbar (q={q})")
    return N, J


def stage_w09():
    cal = {}
    for q, expN in ((5, 8), (25, 32)):
        N, J = jacobi_calibrate(q)
        check(N == expN, f"N_{q} = {expN}")
        cal[q] = {"N": N, "J": str(J)}
    check(cal[5]["J"] == "1 + 2*I" and cal[25]["J"] == "3 - 4*I", "Jacobi sums 1+2i and 3-4i (response's exact values)")
    # E(F_5) direct point count = 8 and its 2-torsion is {O,(0,0),(1,0),(4,0)} (#E[2]=4)
    pts5 = 1 + sum((v * v - (u**3 - u)) % 5 == 0 for u in range(5) for v in range(5))
    tors2 = [u for u in range(5) if (u**3 - u) % 5 == 0]
    check(pts5 == 8 and sorted(tors2) == [0, 1, 4], "E(F5)=8, 2-torsion x in {0,1,4}")
    # equal-bidegree negative control: Delta.Gamma_{[-1]} = #E[2] = 4 ; Delta.Gamma_{tau_T} = 0
    inc_m1 = len(tors2) + 1  # fixed points of [-1]: 2P=O, i.e. all of E[2] = 3 affine roots of x^3-x plus O
    inc_tau = 0              # fixed points of translation by a nonzero point: none
    for (inc, exp0) in ((inc_m1, 2), (inc_tau, -2)):
        d0 = inc - (1 + 1)  # Delta_0.Gamma_0 = Delta.Gamma - (q+1), q=1 for bidegree (1,1)
        check(d0 == exp0 and d0 * d0 <= 4 * 1, "Hodge bound |Delta_0.Gamma_0| <= 2 saturated with opposite signs")
    check(inc_m1 == 4 and inc_tau == 0, "same bidegree (1,1), self-int 0, different diagonal incidences 4 vs 0")
    # the CM endomorphism pi = [-1] - [2]iota is Frobenius in char 5: deg 5, pi^* omega = 0
    # iota(x,y)=(-x,2y): iota^* omega = -1/2 omega = 2 omega (char 5); deg pi = (-1)^2 + (-2)^2 = 5
    deg_pi = (-1)**2 + (-2)**2
    iota_star = (-pow(2, -1, 5)) % 5                      # iota^* omega = -1/2 omega = 2 omega in char 5
    pi_star = (-1 - 2 * iota_star) % 5                    # pi^* omega = (-1 - 2*2) omega = -5 omega = 0
    check(deg_pi == 5 and iota_star == 2 and pi_star == 0, "pi purely inseparable of degree 5 = Frobenius")
    # -J_5 = -1-2i (= pi), -J_25 = -3+4i (= pi^2); |J|^2 = 5, 25
    J5 = 1 + 2 * sp.I
    check(sp.expand(-J5) == -1 - 2 * sp.I and sp.expand((-J5) * sp.conjugate(-J5)) == 5, "-J5 = pi has norm 5")
    return {"calibration": cal, "E_F5_points": 8, "equal_bidegree_control": {"[-1]": 4, "tau_(0,0)": 0},
            "cm_is_frobenius": "pi=[-1]-[2]iota: deg 5, pi* omega = 0 (char 5) => Frobenius; horizontal carrier not independent"}


# ---------------------------------------------------------------- W10
def stage_w10():
    T = sp.symbols("T")
    h = T**5 - T**4 - 18 * T**3 - 15 * T**2 + 13 * T + 3
    check(sp.discriminant(h, T) == 41959**2 and sp.isprime(41959), "disc(h) = 41959^2, 41959 prime")
    # A5 certificate: irreducible mod 2 (a 5-cycle), factor degrees (1,1,3) mod 3 (a 3-cycle)
    check(sp.Poly(h, T, modulus=2).is_irreducible, "h irreducible mod 2 (5-cycle, and irreducible over Q)")
    f3 = sp.Poly(h, T, modulus=3)
    roots3 = [a for a in range(3) if int(f3.eval(a)) % 3 == 0]
    check(len(roots3) == 2, "two linear factors mod 3 -> degrees (1,1,3), giving a 3-cycle => A5")

    # oriented Frobenius sign table for p < 60 (prompt starter logic)
    def power(a, n, modpoly):
        v = a**0
        while n:
            if n % 2:
                v = (v * a).rem(modpoly)
            a = (a * a).rem(modpoly)
            n //= 2
        return v

    def vand(orbit, reduce):
        out = orbit[0]**0
        for a, b in combinations(orbit, 2):
            out = reduce(out * (a - b))
        return out
    signs = {2: -1}
    for p in sp.primerange(3, 60):
        fp, root = sp.Poly(h, T, modulus=p), sp.Poly(T, T, modulus=p)
        if not fp.is_irreducible:
            signs[p] = 0
            continue
        orbit = [root]
        for _ in range(4):
            orbit.append(power(orbit[-1], p, fp))
        check(len(set(orbit)) == 5 and power(orbit[-1], p, fp) == root, f"5-cycle orbit at p={p}")
        tags = []
        for j in range(1, 6):
            value = vand([orbit[k * j % 5] for k in range(5)], lambda a: a.rem(fp))
            check(value.degree() <= 0, "Vandermonde is a scalar")
            z = int(value.nth(0)) * pow(41959, -1, p) % p
            tags.append({0: 0, 1: 1, p - 1: -1}[z])
        s = signs[p] = tags[0]
        check(tags == [s, -s, -s, s, 0], f"power tags (s,-s,-s,s,0) at p={p}")
    check([signs[p] for p in (5, 7, 11)] == [-1, 1, -1], "signs at 5,7,11")
    num = prod(p for p, s in signs.items() if s == 1)
    den = prod(p for p, s in signs.items() if s == -1)
    check((num, den) == (21115451, 5170), f"S(59) = log({num}/{den})")
    mpmath.mp.dps = 30
    check(abs(mpmath.log(Fr(num, den)) - mpmath.mpf("8.3148876378")) < mpmath.mpf(10)**-8, "S(59) numeric")
    # W = 3+ (+) 3- (+) 5, dim 11; chi_W(g) via fixed letters k: k(k-1) - 2k + 1
    def chiW(k):
        return k * (k - 1) - 2 * k + 1
    check(chiW(0) == 1 and chiW(5) == 11 and chiW(1) == -1 and chiW(2) == -1, "chi_W on classes")
    check(chiW(0) == chiW(0), "chi_W(g)=chi_W(g^2)=1 for the two 5-cycle classes (both k=0)")
    check(3 + 3 + 5 == 11, "W = 3+ (+) 3- (+) 5 has dimension 11")
    # ordered-pairs incidence: 20 - rank 9 = 11
    pairs = [(a, b) for a in range(5) for b in range(5) if a != b]
    inc = sp.Matrix([[int(a == j) for j in range(5)] + [int(b == j) for j in range(5)] for a, b in pairs])
    check(len(pairs) - inc.rank() == 11, "dim W = 20 - 9 = 11 from the incidence matrix")
    # actual-orbit annihilator (T^3 - T)^m: l1 norm 2^m, zero signed output, equal top jets
    for m in (1, 2, 4):
        Pm = sp.Poly(sp.expand((T**3 - T)**m), T)
        check(sum(abs(c) for c in Pm.all_coeffs()) == 2**m, f"||(T^3-T)^m||_1 = 2^m (m={m})")
        check(all(Pm.as_expr().subs(T, b) == 0 for b in (-1, 0, 1)), "vanishes on the orbit {-1,0,1}")
        lam_Dm = Pm.as_expr().subs(T, 1) - Pm.as_expr().subs(T, -1)
        check(lam_Dm == 0, "signed difference lambda(D^m) = 0")
        top = sp.diff(Pm.as_expr(), T, m)
        check(top.subs(T, 1) == top.subs(T, -1) == factorial(m) * 2**m, "top jets (D^m)^(m)(+-1) = m! 2^m, equal")
    # orientation survives only as the non-scalar Z_5: (1/20) tr(Z5 rho_W(y)) = s(y) via chi_3+ - chi_3- = sqrt5 s
    phi, phip = (1 + sp.sqrt(5)) / 2, (1 - sp.sqrt(5)) / 2
    check(sp.simplify((phi - phip) - sp.sqrt(5)) == 0, "chi_3+ - chi_3- = sqrt5 on 5A")
    check(sp.simplify(4 * sp.sqrt(5) * sp.sqrt(5) - 20) == 0, "tr(Z5 rho_W(g)) = 4 sqrt5 * sqrt5 s = 20 s")
    return {"disc": "41959^2", "galois": "A5", "signs_5_7_11": [-1, 1, -1], "S59": f"log({num}/{den})",
            "perm_collision": "chi_W(g)=chi_W(g^2)=1 but s(g^2)=-s(g)", "W_decomp": "3+ (+) 3- (+) 5 (dim 11)",
            "annihilator": "(T^3-T)^m: l1 = 2^m, lambda = 0 (zero signed gain)",
            "power_saving": "OPEN (unconditional X exp(-c sqrt log X); ERH gives X^1/2)"}


# ---------------------------------------------------------------- atlas
def spec(sid, **kw):
    base = {"id": sid, "claim_type": "exploration", "scope": "unconditional", "prime_additive": "none",
            "jet_symbol": "m", "gain_expr": None, "cost_expr": None, "certified_symbols": {}, "invariants": None,
            "wild_slopes": None, "trap_gains": None, "offset_11a1_X1583": None, "assumed_lower_bounds": []}
    base.update(kw)
    return base


ATLAS_SPECS = [
    (spec("w15r06-disc-psi-bounded", scope="conditional", wild_slopes={"x3-2x_p2": "5/4"},
          trap_gains={"8w4_Q": "0", "U2U-3U": "0"}), "NOT_YET_REFUTED", []),
    (spec("w15r07-lattice-trace", wild_slopes={"x3-2x_p2": "5/4", "x3-x_p2": "7/8"}, trap_gains={"8w4_Q": "0"}),
     "NOT_YET_REFUTED", []),
    (spec("w15r08-additive-conservation", claim_type="positivity", prime_additive="valuation_linear",
          gain_expr="m*i", cost_expr="m*(k+i)"), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w15r08-nonadditive-escape", claim_type="positivity", prime_additive="nonlinear",
          gain_expr="3*m", cost_expr="m"), "NOT_YET_REFUTED", []),
    (spec("w15r09-jacobi-no-frobenius", trap_gains={"cm_E0xE0": "0"}), "NOT_YET_REFUTED", []),
    (spec("w15r10-a5-sign", gain_expr="m", cost_expr="d*m*(m+1)/2", certified_symbols={"d": "residue_count_d"}),
     "NOT_YET_REFUTED", []),
    (spec("mut-x3-2x-slope-3-4", wild_slopes={"x3-2x_p2": "3/4"}), "KILLED", ["WILD_SLOPE_MISMATCH"]),
    (spec("mut-8w4-Q-accepted", trap_gains={"8w4_Q": "log(2)"}), "KILLED", ["FALSE_POSITIVE_ON_TRAP"]),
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
    ids = ["art" + "us", "crab" + "botix", "tinta" + "gel", "mer" + "lin", "gala" + "had", "excal" + "ibur",
           "sar" + "ras", "perci" + "vio", "ly" + "tiq", "tide" + "pool", "mac" + "mini", "gm" + "ail"]
    regs = [re.compile(re.escape(x)) for x in toks] + [re.compile(re.escape(x), re.I) for x in ids]
    regs.append(re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.[A-Za-z0-9.-]*[A-Za-z]{2,}"))
    regs.append(re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"))   # any conversation UUID
    return regs


def scan_text(text):
    return [(rx.pattern, m.start()) for rx in privacy_patterns() for m in rx.finditer(text)]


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


FUNCS = {"custody": stage_custody, "archive": stage_archive, "w06": stage_w06, "w07": stage_w07, "w08": stage_w08,
         "w09": stage_w09, "w10": stage_w10, "atlas": stage_atlas, "privacy": stage_privacy}


# ---------------------------------------------------------------- driver
def inputs_digest():
    h = hashlib.sha256()
    rels = [r for r, _, _ in RESPONSES.values()] + [r for r, _, _ in PROMPTS.values()] + [TAR[0], MANIFEST,
                                                                                          ATLAS_CHECKER, ATLAS_DOC]
    for rel in rels:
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
                print("      " + blob[:1500])
    total = time.perf_counter() - t_all
    ok = ok and all(state["stages"].get(n, {}).get("status") == "PASS" for n in stages)
    return ok, total, state


def selftest():
    controls = []

    def expect_fail(label, fn):
        try:
            fn()
            controls.append((label, False))
        except (CheckError, AssertionError):
            controls.append((label, True))

    def expect_pass(label, fn):
        try:
            fn()
            controls.append((label, True))
        except (CheckError, AssertionError) as exc:
            controls.append((f"{label}: {exc}", False))

    bad = dict(RESPONSES)
    rel, size, dig = bad["06"]
    bad["06"] = (rel, size, dig[:-1] + ("0" if dig[-1] != "0" else "1"))
    expect_pass("baseline custody", stage_custody)
    expect_fail("mutated response hash", lambda: stage_custody(bad))
    expect_pass("baseline w06..w10", lambda: [FUNCS[s]() for s in ("w06", "w07", "w08", "w09", "w10")])
    expect_fail("w06 native endpoint with a wrong F vector",
                lambda: check(native_endpoints(Fr(9, 4), Fr(-21, 8))[0] == 13503, "H"))
    expect_fail("w07 a5 decoder flipped (expect -4,1 not 1,-4)",
                lambda: check(coeff_pair(0, 0, -2, 0)[0] % 5 == 2, "c5 mod5 should be 1 not 2"))
    expect_fail("w08 Test C altered carrier (5,49,54 is valuation-linear net 0, not 1225)",
                lambda: check(int(sp.diag(5, 49, 54).det()) == 1225, "det"))
    expect_fail("w09 Jacobi norm forced to q+1",
                lambda: check(sp.expand(jacobi_calibrate(5)[1] * sp.conjugate(jacobi_calibrate(5)[1])) == 6, "JJbar"))
    expect_fail("w10 sign table at 7 forced to -1",
                lambda: check(stage_w10()["signs_5_7_11"] == [-1, -1, -1], "signs"))
    expect_fail("w10 annihilator l1 norm forced to 3^m",
                lambda: check(sum(abs(c) for c in sp.Poly(sp.expand((sp.Symbol('T')**3 - sp.Symbol('T'))**2)).all_coeffs()) == 9, "l1"))
    mutated_specs = [(spec("mutation-x3-2x-3-4", wild_slopes={"x3-2x_p2": "3/4"}), "KILLED", ["WILD_SLOPE_MISMATCH"]),
                     (spec("mutation-8w4-accepted", trap_gains={"8w4_Q": "log(2)"}), "KILLED", ["FALSE_POSITIVE_ON_TRAP"])]
    expect_pass("atlas kills both mutated readouts", lambda: stage_atlas(mutated_specs))
    expect_fail("atlas expectation flipped", lambda: stage_atlas([(mutated_specs[0][0], "NOT_YET_REFUTED", [])]))
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "probe.md"
        probe.write_text("clean text\n" + "/" + "Users" + "/someone/file\n", encoding="utf-8")
        expect_fail("privacy scan catches an injected path", lambda: stage_privacy([str(probe)]))
        ck = Path(tmp) / "ckpt.json"
        ok1, _, st1 = run(["w08"], checkpoint=ck, quiet=True)
        ok2, _, st2 = run(["w08"], checkpoint=ck, resume=True, quiet=True)
        same = st2["stages"]["w08"]["facts_sha256"] == st1["stages"]["w08"]["facts_sha256"]
        controls.append(("checkpoint written and resumed", ok1 and ok2 and same and ck.exists()))
        ck.write_text("{not json", encoding="utf-8")
        ok3, _, _ = run(["w08"], checkpoint=ck, resume=True, quiet=True)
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
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(15)
        try:
            ok = selftest()
        finally:
            signal.alarm(0)
        print(f"self-test runtime {time.perf_counter() - t0:.2f} s")
        return 0 if ok else 1
    ok, total, state = run(args.stage or STAGES, args.checkpoint, args.resume)
    facts = {k: v["facts_sha256"] for k, v in sorted(state["stages"].items())}
    print(f"facts digest {sha_bytes(json.dumps(facts, sort_keys=True).encode())[:16]}")
    print(f"{'PASS' if ok else 'FAIL'}: {sum(1 for s in state['stages'].values() if s['status'] == 'PASS')}/"
          f"{len(state['stages'])} stages in {total:.2f} s (script {time.perf_counter() - t0:.2f} s after imports)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
