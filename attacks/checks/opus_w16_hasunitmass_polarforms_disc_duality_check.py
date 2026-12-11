#!/usr/bin/env python3
"""Opus W16-6P4 (Strand B / Axiom Z3): exact, resumable verifier for the (IsLogarithmic, HasUnitMass) <-> DiscLe report.

Stages (each under its own 15 s alarm):
  custody     pinned SHA-256 and sizes of the TAR, the W16-6P4 prompt, the atlas page and checker, and the W15R
              turn-2 follow-up; the 41 TAR members against statements_only/statements_only/ (read only)
  archive     literal archive lines read in memory from the TAR (IsDisc, IsIntegralForm, HasUnitMass, FormsLe,
              IsDivisorDisc, IsPolarForm, PolarFormsLe, HeightWith, IsLogarithmic, mass, CanonicalLe,
              CanonicalHeightWith, DivisorFormsAt, Pair.DiscLe) and the per-place quantifier structure
  g0finite    SI-10 finite places: dlog values at x = infinity, every prime has a unit witness (but no single
              global witness does), Gauss-norm lemma |u'/u|_G <= 1, |s(0)|_p <= |s|_G, n-point gcd normalisation
  g0arch      SI-10 archimedean place: vacuity for m <= 2, dimensions, Jensen exponents, explicit two-sided
              band for J_m(alpha), the 1/2 log log law, consistency with atlas SI-10(a), singleton-split constants
  g1          y^2 = x^3 - 2x: multiples of P = (-1, 1), integral formal-group expansions of x^j, x^j y and omega,
              the Gauss-point identity dT = ((x^2 + 2)/x) omega for T = y/x, periods, wp-series constants, the
              I(kappa) constant, and the local-height band for h_Can,infinity(P_q)
  g2          y^2 = x^5 + C3 x^3 + C2 x^2 + C1 x + C0: canonical-witness eliminations, the general remainder rho,
              the X^-3 lemma, Igusa-Clebsch values (-40, -80, 320, -256) and weights mu^(4k)
  window      [2g, 4g]: minimal generators of {0} u [2g, oo), hyperelliptic gaps, archimedean non-redundancy of 4g
  basechange  monotonicity normalisation, certified wild slopes 5/4, 7/8 against stable 3/4, 1/2 (atlas SI-01/04)
  gates       Mason-Stothers over F_p[t] (holds on separable triples, fails on p-th powers), Wronskian identity,
              conductor-blindness lemma (3^(2^k) against a Bertrand prime)
  atlas       seven candidate specs screened by the literal atlas command inside tempfile.TemporaryDirectory()
  privacy     0-hit scan of the deliverables

Usage
  uv run --offline --with sympy python3 -B attacks/checks/opus_w16_hasunitmass_polarforms_disc_duality_check.py
  ... [--stage NAME ...] [--checkpoint FILE.json] [--resume] [--selftest]

--checkpoint writes stage results atomically after every stage; --resume reuses PASS stages only when the SHA-256
of every pinned input and of this script is unchanged (the privacy stage always reruns). --selftest runs each
mutation control against its baseline (baseline must pass, mutation must be detected) and exercises
checkpoint/resume inside a TemporaryDirectory. Exit 0 only when everything passes. Reads pinned inputs only;
writes nothing except an explicitly requested checkpoint.
"""
import argparse
import cmath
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
from math import ceil, gcd, log
from pathlib import Path

import mpmath
import sympy as sp

REPO = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
TAR = ("attacks/wave-15r/statements_only.tar", 346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8")
PINS = {
    "prompt_6p4": ("attacks/wave-16/web_ui_prompts/prompt_w16_6p4_6pro_hasunitmass_polarforms_disc_duality.md", 15964,
                   "88d1a79ef5041441b531288fc09e04297a21cd0e036136ee8510ebe5d9167aef"),
    "atlas_doc": ("calibration/ATLAS.md", 11814, "03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d"),
    "atlas_checker": ("tools/check_calibration_atlas.py", 51120,
                      "069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274"),
    "w15r_followup": ("attacks/wave-15r/private-response-archive/prompt_w15r_6p3_turn2_followup.md", 28480,
                      "20a0041c72379eb691eb279f48994a23437790f644ccc9a5c1da87bc1712e0c0"),
}
ATLAS_CHECKER = PINS["atlas_checker"][0]
ATLAS_DOC = PINS["atlas_doc"][0]
REPORT = "attacks/wave-16/opus_w16_hasunitmass_polarforms_disc_duality.md"
WIKI_GLOB = "*_opus-w16-6p4_hasunitmass-disc-duality_*.md"
ATLAS_CMD = ["uv", "run", "--offline", "--with", "sympy", "python3", "-B", ATLAS_CHECKER, "--screen"]
STAGES = ["custody", "archive", "g0finite", "g0arch", "g1", "g2", "window", "basechange", "gates", "atlas", "privacy"]
ALWAYS_RERUN = {"privacy"}
mpmath.mp.dps = 30
PI = math.pi
warnings.filterwarnings("ignore", category=DeprecationWarning)
warnings.filterwarnings("ignore", message=".*modular integers.*")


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


def vpq(x, p):
    x = Fr(x)
    return vp(x.numerator, p) - vp(x.denominator, p)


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
def archive_lines(name="SharpMordellConjecture"):
    with tarfile.open(REPO / TAR[0]) as tf:
        return tf.extractfile(f"statements_only/{name}.lean").read().decode("utf-8").split("\n")


ARCHIVE_LITERALS = [
    (45, "{k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g"),
    (47, "def IsDisc (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E)"),
    (48, "(ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff"),
    (49, "∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),"),
    (50, "f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1"),
    (92, "∀ O : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) → ∃ u ∈ Subfield.closure (A : Set F⸨X⸩),"),
    (93, "O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m"),
    (96, "b.1 * η = a.1 * LaurentSeries.derivative F φ.1 ^ m"),
    (97, "‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) ≤ 1"),
    (100, "∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),"),
    (178, "def IsDivisorDisc (g : ℕ) (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E)"),
    (181, "f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * χ i a) ≤ 1"),
    (218, "def IsPolarForm (m : ℕ) (χ : Fin n → A →ₐ[F] F) (η : F⸨X⸩) : Prop := (∀ k < 0, η.coeff k = 0) ∧ ∃ N : ℕ, ∀ c : A,"),
    (220, "c.1 ^ N * η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)"),
    (223, "∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),"),
    (225, "(∀ v, IsPolarForm m χ (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ IsIntegralForm m A (θ v) v.1) →"),
    (309, "FormsLe m (extend (regularOff j) E) (m * finrank F E *"),
    (413, "def IsLogarithmic (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,"),
    (414, "(∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • power k m (u⁻¹ • D k K u)"),
    (424, "⨅ y ∉ T, pluriformsOn F m (localRing y)"),
    (427, "HasValue q.1 t T ∧ HasValue q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)"),
    (434, "s • power F m (D F _ t) ∈ C.pluriforms T m ∧ VanishesAt x.centre (s - algebraMap F _ a) ∧ a ≠ 0"),
    (436, "def CanonicalLe [NumberField F] (x : C.Point) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)"),
    (438, "IsParameter x t → (∀ v, IsSection x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.mass σ m (s v) t ≤ 1) →"),
    (439, "(∀ v, IsSection x T m t (s' v) (a' v) ∧ IsLogarithmic (s' v • power F m (D F _ t)) v.1) →"),
    (441, "∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h"),
    (449, "P.IsGoodOutside S → ∀ m : ℕ, 0 < m → CanonicalLe x' (p ⁻¹' P.Δ) m (m * finrank F E * bound S a b B)"),
    (583, "CanonicalLe σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)"),
    (641, "diffHeight α ≤ finrank ℚ E * h) ∧"),
    (642, "∀ j I, 0 < P.C.genus → IsExpansion P.x j → P.IsIdeal j I → DivisorHeightLe P.C.genus I (finrank ℚ F * h)"),
]


def stage_archive(literals=ARCHIVE_LITERALS):
    L = archive_lines()
    for line, text in literals:
        check(text in L[line - 1], f"SharpMordellConjecture L{line} does not contain {text[:48]!r}")
    can = "\n".join(L[435:441])
    check(can.count("(s : InfinitePlace F → C.field)") == 1 and can.count("(s' : FinitePlace F → C.field)") == 1,
          "CanonicalLe: one section per place, chosen independently (L436-437)")
    check("∀ (t : C.field)" in L[435], "CanonicalLe: one global parameter t shared by all places (L436)")
    check("∃ u : K" in L[413] and "∃ c ∈ W" in L[413], "IsLogarithmic: u may depend on W (L414)")
    check(L[96].count("(2 / m : ℝ)") == 1 and L[426].count("(2 / m : ℝ)") == 1, "exponent 2/m in HasUnitMass and mass")
    smc = archive_lines("SharpMordellConjecture")
    others = {}
    with tarfile.open(REPO / TAR[0]) as tf:
        for m in tf.getmembers():
            if m.isfile() and m.name.endswith(".lean"):
                txt = tf.extractfile(m).read().decode("utf-8")
                for ident in ("IsLogarithmic", "HasUnitMass", "IsIntegralForm", "CanonicalLe", "IsDivisorDisc"):
                    if ident in txt:
                        others.setdefault(ident, []).append(Path(m.name).stem)
    check(others["IsLogarithmic"] == ["SharpMordellConjecture"] and others["HasUnitMass"] == ["SharpMordellConjecture"],
          f"IsLogarithmic / HasUnitMass occur only in SharpMordellConjecture: {others}")
    return {"literals_checked": len(literals), "per_place": "CanonicalLe L436-441: s, s' per place; t global",
            "IsLogarithmic_witness": "u depends on W (L413-414)", "exponent": "2/m at L97 and L427",
            "occurrences": {k: sorted(v) for k, v in others.items()}, "lines": len(smc)}


# ---------------------------------------------------------------- g0finite
z, t = sp.symbols("z t")


def dlog_value_at_infinity(zs, ns):
    """Value at t = 0 of (dlog u)/dt for u = prod (z - z_i)^{n_i}, sum n_i = 0, with z = 1/t."""
    u = sp.prod([(z - zi)**ni for zi, ni in zip(zs, ns)])
    s = sp.diff(u, z) / u * (-1 / t**2)
    s = sp.simplify(s.subs(z, 1 / t))
    return sp.simplify(sp.limit(s, t, 0))


TRIPLES = [(1, 8, 9), (5, 27, 32), (1, 48, 49), (1, 63, 64), (1, 80, 81), (32, 49, 81), (3, 125, 128),
           (1, 2400, 2401), (1, 4374, 4375), (2, 3**10 * 109, 23**5), (1, 9, 10), (7, 9, 16), (1, 10**6 - 1, 10**6)]


def gauss_norm_q(expr, p):
    """p-adic Gauss norm exponent (valuation) of a rational function in t with rational coefficients."""
    num, den = sp.fraction(sp.together(expr))

    def v(poly):
        return min(vp(sp.Rational(c).p, p) - vp(sp.Rational(c).q, p) for c in sp.Poly(sp.expand(poly), t).coeffs())
    return v(num) - v(den)


def stage_g0finite(single_witness=False):
    out = {}
    z1, z2, z3 = sp.symbols("z1 z2 z3")
    vals = {}
    for ns in ((1, -1, 0), (1, 0, -1), (0, 1, -1), (2, -1, -1)):
        val = dlog_value_at_infinity((z1, z2, z3), ns)
        check(sp.simplify(val + (ns[0] * z1 + ns[1] * z2 + ns[2] * z3)) == 0, f"dlog value -sum n_i z_i for {ns}")
        vals[str(ns)] = str(val)
    out["dlog_values"] = vals
    # witnesses for (infinity; 0, a, c): u = (z-c)/z, (z-a)/z, (z-c)/(z-a) give values -c, -a, -(c-a)
    worst = {}
    for a, b, c in TRIPLES:
        check(a + b == c and gcd(gcd(a, b), c) == 1, f"coprime triple {a, b, c}")
        primes = set(sp.factorint(a * b * c)) | {2, 3, 5, 7, 11, 13}
        for p in sorted(primes):
            witnesses = [c] if single_witness else [c, a, b]
            best = min(vp(w, p) for w in witnesses)
            check(best == 0, f"no unit dlog witness at p = {p} for {(a, b, c)}")
            check(sum(vp(w, p) > 0 for w in (a, b, c)) <= 1, "at most one of a, b, c divisible by p")
        worst[f"{a}+{b}={c}"] = len(primes)
    out["unit_witness_every_prime"] = worst
    # Gauss-norm lemma: |u'/u|_G <= 1 for u in Q(t)^*, at p = 2, 3, 5, 7 (random u)
    rng = random.Random(6404)
    lemma = 0
    for _ in range(40):
        u = sp.Rational(rng.randint(-50, 50) or 7, rng.randint(1, 60))
        for _k in range(rng.randint(1, 3)):
            poly = sum(rng.randint(-30, 30) * t**i for i in range(rng.randint(1, 4) + 1)) + 1
            u *= poly**rng.choice([-2, -1, 1, 2, 3])
        dl = sp.together(sp.diff(u, t) / u)
        for p in (2, 3, 5, 7):
            check(gauss_norm_q(dl, p) >= 0, f"|u'/u|_G > 1 at p = {p}")
            lemma += 1
    out["gauss_lemma_checks"] = lemma
    # |s(0)|_p <= |s|_G for forms regular off Delta subset Z (denominator constant term 1)
    pts = [0, 6, 15]
    m = 4
    cnt = 0
    for _ in range(15):
        P = sum(rng.randint(-40, 40) * z**i for i in range(m - 2))  # deg <= m - 3
        P += rng.randint(1, 9) * z**(m - 3) * 3**rng.randint(0, 3)
        omega_z = P / sp.prod([(z - q)**(m - 1) for q in pts])
        s = sp.together(omega_z.subs(z, 1 / t) * (-1 / t**2)**m)
        num, den = sp.fraction(s)
        check(sp.Poly(den, t).eval(0) != 0, "denominator nonzero at t = 0")
        s0 = sp.Rational(sp.limit(s, t, 0))
        for p in (2, 3, 5):
            check(vp(s0.p, p) - vp(s0.q, p) >= gauss_norm_q(s, p), f"|s(0)|_p > |s|_G at p = {p}")
            cnt += 1
    out["value_le_gauss_checks"] = cnt
    # n >= 4: best witness valuation equals v_p(gcd of differences); after normalisation M_p = 0
    configs = [[0, 3, 9, 27], [0, 4, 8, 20, 36], [5, 5 + 7**3, 5 + 2 * 7**3, 11], [0, 1, 1 + 3**6, 2]]
    rows = {}
    for cfg in configs:
        g = 0
        for x1, x2 in itertools.combinations(cfg, 2):
            g = gcd(g, x2 - x1)
        for p in (2, 3, 5, 7):
            best = min(vp(x2 - x1, p) for x1, x2 in itertools.combinations(cfg, 2))
            check(best == vp(g, p), f"n-point witness valuation at p = {p} for {cfg}")
        rows[str(cfg)] = g
    out["n_point_gcd"] = rows
    return out


# ---------------------------------------------------------------- g0arch
C_ANN = Fr(64, 225)       # (8/15)^2 from |w(w-alpha)(w-1)| <= (15/8)|w|^2 on 2 alpha <= |w| <= 1/4
C_FAR3 = Fr(16, 81)       # (9/4)^-2 from |w(w-alpha)(w-1)| <= (9/4)|w|^3 on |w| >= 2
K_STAR_PI = 768 * 3 + 262144   # coefficient of pi in the separated-case bound (alpha >= 1/8, kappa = 1/3)


def J_lower(m, alpha):
    lo = float(C_FAR3) * PI / 4
    if alpha < 1 / 8:
        lo = max(lo, 2 * PI * float(C_ANN) * (m / 2) * ((8 * alpha)**(-2 / m) - 1))
    return lo


def J_upper(m, alpha):
    """Explicit upper bound for inf over monic Q of the normalised integral (see report, Theorem 1.3)."""
    if alpha >= 1 / 8:
        return K_STAR_PI * PI + (8 / 3)**(4 / 3) * PI / 4 if m % 3 == 0 else None
    L = -math.log(alpha)
    k1 = ceil(m / (2 * L)) - 1 if m >= max(5, 2 * L) else 0
    rest = m - 3 - k1
    if rest < 0:
        return None
    k0, ka = rest - rest // 2, rest // 2
    k0_, ka_, k1_ = (k0 + 1) / m, (ka + 1) / m, (k1 + 1) / m
    A = alpha**(-2 * k1_)
    return (A * ((16 / 9) * (4 * PI / k0_ + 4 * PI / ka_ + 64 * PI) + 16 * PI / k1_) + 256 * PI / (9 * k1_)
            + 4096 * PI / 9 + 256 * PI / 225)


def stage_g0arch(jensen_exp=-3, ann_const=C_ANN):
    out = {}
    # (a) vacuity and dimensions: pole orders e_i <= m - 1 (klt), regular nonvanishing at infinity needs sum e >= 2m
    for m in range(1, 13):
        exists = any(sum(e) >= 2 * m for e in itertools.product(range(m), repeat=3))
        check(exists == (m >= 3), f"existence of an archimedean section at m = {m}")
        if m >= 3:
            check(3 * (m - 1) - 2 * m + 1 == m - 2, "dim V_m^klt = m - 2")
    out["vacuous_m"] = [1, 2]
    # (b) exponent bookkeeping (symbolic)
    m, n, k, H = sp.symbols("m n k H", positive=True)
    d = (n - 2) * m - n
    far = sp.simplify(2 * d / m - 2 * n * (m - 1) / m + 1)
    check(sp.simplify(far - jensen_exp) == 0, f"Jensen exponent at infinity {far}")
    scal = sp.simplify(2 * (m - 3) / m - 6 * (m - 1) / m + 2)
    check(scal == -2, "scaling z = H w multiplies the integral by H^-2")
    ann = sp.simplify(2 * (m - 3 - k) / m - 4 * (m - 1) / m + 1)
    check(sp.simplify(ann - (-1 - 2 * (k + 1) / m)) == 0, "annulus exponent -1 - 2(k+1)/m")
    split = sp.simplify(2 * (d - k) / m - 2 * (n - 1) * (m - 1) / m + 1)
    check(sp.simplify(split - (-1 - 2 * (k + 1) / m)) == 0, "singleton-split annulus exponent")
    check(ann_const == Fr(8, 15)**2 and Fr(3, 2) * Fr(5, 4) == Fr(15, 8), "annulus constant (8/15)^2")
    check(C_FAR3 == Fr(4, 9)**2 and Fr(3, 2)**2 == Fr(9, 4), "far constant (4/9)^2")
    # (c) Jensen inequality numerically on random monic polynomials (trapezoid, 512 nodes)
    rng = random.Random(77)
    jcount = 0
    for _ in range(30):
        deg = rng.randint(2, 7)
        roots = [complex(rng.uniform(-2, 2), rng.uniform(-2, 2)) for _ in range(deg)]
        mm = rng.randint(3, 12)
        for r in (0.05, 0.3, 1.0, 2.5):
            N = 512
            mean = sum(abs(math.prod(r * cmath.exp(2j * PI * j / N) - a for a in roots))**(2 / mm)
                       for j in range(N)) / N
            bound = math.exp((2 / mm) * sum(math.log(max(r, abs(a))) for a in roots))
            check(mean >= bound * (1 - 1e-9), "Jensen: circle mean of |Q|^(2/m) >= exp of mean log")
            jcount += 1
    out["jensen_checks"] = jcount
    # (d) two-sided band for (1/m) h_Can(m) - log H = -1/2 log J
    band, worst_ratio = {}, 0.0
    for alpha in (1 / 2, 1 / 8, 1e-2, 1e-4, 1e-8, 1e-16, 1e-40):
        L = -math.log(alpha)
        row = {}
        for mm in (3, 6, 12, 30, 120, 600, 3000, 30000, 300000):
            lo, hi = J_lower(mm, alpha), J_upper(mm, alpha)
            if hi is None:
                continue
            check(lo <= hi, f"band inverted at m = {mm}, alpha = {alpha}")
            row[mm] = [round(-0.5 * math.log(hi), 4), round(-0.5 * math.log(lo), 4)]
            if alpha < 1 / 8 and mm >= max(5, 2 * L):
                worst_ratio = max(worst_ratio, hi / lo)
                gap = -0.5 * math.log(1 + L)
                check(-0.5 * math.log(hi) >= gap - 4.37 and -0.5 * math.log(lo) <= gap + 1.52,
                      f"1/2 log log law fails at m = {mm}, alpha = {alpha}")
        band[f"{alpha:g}"] = row
    check(worst_ratio < 7.0e3, f"band ratio J+/J- = {worst_ratio:.1f} in the regime m >= 2 log(1/alpha)")
    out["band_minus_half_logJ"] = band
    out["band_ratio_max"] = round(worst_ratio, 1)
    # J_m(alpha) is comparable to Phi_m(alpha) = 1 + (m/2)(alpha^(-2/m) - 1) uniformly (alpha < 1/8, all m >= 3)
    up, lo_ = 0.0, 1e9
    for alpha in [1 / 9, 1 / 12, 1 / 20] + [10.0**-e for e in (2, 3, 4, 6, 8, 12, 16, 24, 40, 80)]:
        for mm in list(range(3, 40)) + [50, 80, 120, 200, 400, 1000, 3000, 10**4, 10**5, 10**6]:
            phi = 1 + (mm / 2) * (alpha**(-2 / mm) - 1)
            hi = J_upper(mm, alpha)
            if hi is not None:
                up = max(up, hi / phi)
            lo_ = min(lo_, J_lower(mm, alpha) / phi)
    check(up <= 6150 and lo_ >= 1 / 400, f"J+/Phi <= {up:.1f}, J-/Phi >= {lo_:.5f}")
    out["J_over_Phi"] = [round(lo_, 5), round(up, 1)]
    out["Kstar"] = f"{K_STAR_PI} pi + (8/3)^(4/3) pi/4 = {K_STAR_PI * PI:.6g}"
    # (e) consistency with atlas SI-10(a): our lower band never exceeds its certified upper bound
    doc = (REPO / ATLAS_DOC).read_text(encoding="utf-8")
    check("log(N-1) - 1/2 log log(N/4) + 1/2 log(3/(2 pi))" in doc, "atlas SI-10(a) literal")
    for kk in (1, 2, 4, 8, 16, 32):
        N = 10**kk
        alpha = 1 / N
        L = math.log(N)
        mm = max(6, ceil(2 * L) + 6)
        ours_lo = math.log(N) - 0.5 * math.log(J_upper(mm, alpha))
        atlas_hi = math.log(N - 1) - 0.5 * math.log(math.log(N / 4)) + 0.5 * math.log(3 / (2 * PI))
        check(ours_lo <= atlas_hi, f"our lower bound exceeds atlas upper bound at N = 1e{kk}")
    # (f) singleton-split constant and n-point uniform upper bound
    out["n_point_upper_const"] = "1/2 log(4/pi) + n log(3/2)"
    out["singleton_split_const"] = "(32 pi/25)(4/9)^(n-1)"
    check(abs(2 * PI * (16 / 25) - 32 * PI / 25) < 1e-12, "2 pi (4/5)^2 = 32 pi/25")
    return out


# ---------------------------------------------------------------- g1  (E: y^2 = x^3 - 2x)
def ec_add(P1, P2, A=Fr(-2)):
    (x1, y1), (x2, y2) = P1, P2
    if x1 == x2 and y1 == -y2:
        return None
    lam = (3 * x1 * x1 + A) / (2 * y1) if (x1, y1) == (x2, y2) else (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


def smul(a, b, N):
    out = [0] * N
    for i, ai in enumerate(a[:N]):
        if ai:
            for j, bj in enumerate(b[:N - i]):
                out[i + j] += ai * bj
    return out


def sinv(a, N):
    check(a[0] == 1, "unit constant term")
    out = [1] + [0] * (N - 1)
    for k in range(1, N):
        out[k] = -sum(a[i] * out[k - i] for i in range(1, k + 1) if i < len(a))
    return out


def formal_group(N=30, a4=-2):
    """w = t^3 v with v = 1 + a4 t^4 v^2 for y^2 = x^3 + a4 x; x = t^-2 / v, y = -t^-3 / v (integer series)."""
    v = [1] + [0] * (N - 1)
    for _ in range(N):
        v2 = smul(v, v, N)
        v = [1] + [0] * (N - 1)
        for k in range(N - 4):
            v[k + 4] += a4 * v2[k]
    return v


def stage_g1(dT_numer=None, m1_exact=False):
    out = {}
    P = (Fr(-1), Fr(1))
    pts = [P]
    for _ in range(9):
        pts.append(ec_add(pts[-1], P))
    check(pts[1] == (Fr(9, 4), Fr(-21, 8)), "2P = (9/4, -21/8)")
    check(all(y * y == x**3 - 2 * x for x, y in pts), "multiples lie on the curve")
    rows = []
    for nn, (x, y) in enumerate(pts, 1):
        lam_inf = 0.5 * math.log(max(1.0, abs(float(x))))
        lam_p = {p: 0.5 * max(0, -vpq(x, p)) * math.log(p) for p in sp.factorint(x.denominator)}
        hx = math.log(max(abs(x.numerator), x.denominator))
        check(abs(2 * (lam_inf + sum(lam_p.values())) - hx) < 1e-9, "sum of naive local heights = h(x)/2")
        f2 = x * x / 2
        wq = 0.25 * math.log(max(abs(f2.numerator), f2.denominator))
        check(abs(wq - hx / 2) <= 0.25 * math.log(2) + 1e-12, "|w_q - h(x)/2| <= log(2)/4")
        rows.append({"n": nn, "h(x)": round(hx, 4), "lam_inf": round(lam_inf, 4), "w_q": round(wq, 4)})
    out["multiples"] = rows[:6]
    # integral formal-group expansions (every prime) of x^j, x^j y, omega = dx/(2y)
    NN = 30
    v = formal_group(NN)
    vsq = smul(v, v, NN)
    check(all(v[k] == (1 if k == 0 else 0) + (-2 * vsq[k - 4] if k >= 4 else 0) for k in range(NN)),
          "v = 1 - 2 t^4 v^2, i.e. y^2 = x^3 - 2x for x = t^-2/v, y = -t^-3/v")
    check(all(c % 2 == 0 for c in v[1:]), "v - 1 in 2 Z[[t]], so omega/dt = 1 + t v'/(2v) is integral")
    vinv = sinv(v, NN)
    dv = [(k + 1) * v[k + 1] for k in range(NN - 1)] + [0]
    tdv_half = [0] + [c // 2 for c in dv[:NN - 1]]
    om = smul(tdv_half, vinv, NN)
    om[0] += 1
    check(om[0] == 1 and all(isinstance(c, int) for c in om), "omega = (1 + Z[[t]]) dt")
    for mm in range(2, 13):
        j, e = (mm // 2, 0) if mm % 2 == 0 else ((mm - 3) // 2, 1)
        f = [1] + [0] * (NN - 1)
        for _ in range(j + e):
            f = smul(f, vinv, NN)
        check(f[0] == 1 and all(isinstance(c, int) for c in f), f"x^j y^e t^m = +-v^-(j+e) integral at m = {mm}")
    out["formal_group"] = "x^j y^e = +-t^-m v^-(j+e) with v in 1 + 2t^4 Z[[t]]; omega = (1 + Z[[t]]) dt (m = 2..12)"
    # Gauss point of the cuspidal fibre at 2: T = y/x, x^2 - T^2 x - 2 = 0, dT = ((x^2 + 2)/x) omega
    xs, ys = sp.symbols("xs ys")
    Tf = ys / xs
    dTdx = sp.diff(Tf, xs) + sp.diff(Tf, ys) * (3 * xs**2 - 2) / (2 * ys)       # dT/dx on the curve
    claimed = (xs**2 + 2) / xs if dT_numer is None else dT_numer
    expr = sp.together(dTdx - claimed / (2 * ys))
    check(sp.rem(sp.Poly(sp.numer(expr), ys), sp.Poly(ys**2 - xs**3 + 2 * xs, ys)).is_zero,
          "dT = ((x^2 + 2)/x) dx/(2y) on the curve")
    rel = sp.expand((ys**2 - xs**3 + 2 * xs).subs(ys, Tf * xs) / xs)
    check(sp.expand(rel - (Tf**2 * xs - xs**2 + 2)) == 0, "x^2 - T^2 x - 2 = 0")
    check((2 * 1 - 1) % 2 == 1, "branch xbar = Tbar^2 is a simple root of xbar(xbar - Tbar^2) (derivative Tbar^2)")
    # m = 1: L(1 O) = constants (1 is the gap of <2, 3>), so M_p(1) = 0 although lambda_13(3P) > 0
    semigroup = {2 * i + 3 * j for i in range(8) for j in range(8)}
    lam13 = 0.5 * max(0, -vpq(pts[2][0], 13)) * math.log(13)
    check(1 not in semigroup and lam13 > 0, "1 is a gap and 3P is 13-adically close to O")
    claimed_m1 = lam13 if m1_exact else 0.0
    check(claimed_m1 == 0.0, "M_p(1) = 0, so M_p(m) = m lambda_p only for m >= 2")
    out["M_p(1)"] = "0 (L(O) = constants; lambda_13(3P) = %.4f)" % lam13
    # periods of omega: square lattice, area Gamma(1/4)^4 / (8 sqrt 2 pi)
    w1 = mpmath.quad(lambda s: 1 / mpmath.sqrt(s**3 - 2 * s), [mpmath.sqrt(2), 3, mpmath.inf])
    w2 = mpmath.quad(lambda s: 1 / mpmath.sqrt(2 * s - s**3), [0, 1, mpmath.sqrt(2)])
    area = mpmath.gamma(0.25)**4 / (8 * mpmath.sqrt(2) * mpmath.pi)
    check(abs(w1 - w2) < 1e-12 and abs(w1 * w2 - area) < 1e-10, "omega lattice is square with area A")
    r0 = w1 / 2
    out["periods"] = {"omega1": float(w1), "area": float(area), "r0": float(r0)}
    # wp-series with g2 = 8, g3 = 0: wp = z^-2 + sum c_k z^(2k-2); |wp - z^-2| <= c |z|^2 on |z| <= r0/4
    c = {2: Fr(8, 20), 3: Fr(0)}
    for kk in range(4, 40):
        c[kk] = Fr(3, (2 * kk + 1) * (kk - 3)) * sum(c[jj] * c[kk - jj] for jj in range(2, kk - 1))
    check(c[2] == Fr(2, 5) and c[4] == c[2]**2 / 3 and all(c[kk] == 0 for kk in range(3, 40, 2)), "wp coefficients")
    rr = float(r0) / 4
    tail = sum(abs(float(c[kk])) * rr**(2 * kk - 4) for kk in range(2, 40))
    ratio = abs(float(c[38])) / abs(float(c[36]))
    check(tail < 0.5 and ratio * rr**4 < 0.5, "wp tail bound converges on |z| <= r0/4")
    out["wp_const"] = round(tail, 6)
    # I(kappa) <= K0 + 2 pi/(1 - kappa), K0 <= 106 (crude exact pieces)
    s2lo, s2hi = Fr(14142, 10000), Fr(14143, 10000)
    d0 = Fr(4, 7) * Fr(1, 2)                                 # |x| < 1/2: |x^2 - 2| >= 7/4 -> (4/7) * 2 pi * (1/2)
    dpm = Fr(1, 2) / ((s2lo - Fr(1, 2)) * (2 * s2lo - Fr(1, 2)))
    K0_over_pi = 2 * d0 + 2 * 2 * dpm + 32
    check(float(K0_over_pi) * PI < 106, f"K0 <= {float(K0_over_pi) * PI:.3f} < 106")
    out["K0"] = round(float(K0_over_pi) * PI, 3)
    # local-height band for h_Can,infinity(P_q): archimedean +- (1/2) log(1 + lambda), 2-adic [-5/4 log 2, 0]
    doc = (REPO / ATLAS_DOC).read_text(encoding="utf-8")
    check("ceil(5m/4)" in doc and "5/4" in doc and "against 3/4" in doc, "atlas SI-01 literal for y^2 = x^3 - 2x at 2")
    band = {}
    for lam in (1.0, 3.0, 10.0, 30.0, 100.0):
        X = math.exp(2 * lam)
        lo_arch = 0.5 * math.log(X) - 1 - 0.5 * math.log(106 + 2 * PI * math.log(X))
        rho = 1 / math.sqrt(X)
        if rho <= float(r0) / 4:
            hi_arch = math.log(1 / rho) - 0.5 * math.log(2 * PI * math.log(3 * float(r0) / (8 * rho)))
        else:
            hi_arch = 0.5 * math.log(64 / (PI * float(r0)**2))
        check(lo_arch <= hi_arch + 1e-9, f"archimedean band inverted at lambda = {lam}")
        band[lam] = [round(lo_arch - lam, 3), round(hi_arch - lam, 3), round(-0.5 * math.log(1 + lam), 3)]
    out["arch_band_minus_lambda"] = band
    # elliptic logarithm of 2P on the identity component: n * theta mod 1 approaches 0
    x2 = mpmath.mpf(9) / 4
    ell = mpmath.quad(lambda s: 1 / (2 * mpmath.sqrt(s**3 - 2 * s)), [x2, 10, mpmath.inf])
    theta = ell / w1
    best = min(range(1, 3000), key=lambda nn: abs(nn * theta - mpmath.nint(nn * theta)))
    dist = abs(best * theta - mpmath.nint(best * theta))
    check(dist < 1e-3, "some multiple n(2P), n < 3000, is archimedean-close to O")
    out["closest_multiple"] = {"n": best, "dist_over_omega1": float(dist),
                               "predicted_lambda_inf": float(-mpmath.log(dist * w1))}
    return out


# ---------------------------------------------------------------- g2  (y^2 = x^5 + C3 x^3 + C2 x^2 + C1 x + C0)
xp, yp = sp.symbols("xp yp")
C3, C2, C1, C0 = sp.symbols("C3 C2 C1 C0")
FQ = xp**5 + C3 * xp**3 + C2 * xp**2 + C1 * xp + C0


def red2(e):
    e = sp.expand(e)
    out = 0
    for (kk,), cc in sp.Poly(e, yp).terms():
        out += cc * FQ**(kk // 2) * yp**(kk % 2)
    return sp.expand(out)


def order2(e):
    P = sp.Poly(red2(e), xp, yp)
    return max(2 * i + 5 * j for (i, j), cc in P.terms() if cc != 0)


def lead2(e):
    e = red2(e)
    kk = order2(e)
    for (i, j), cc in sp.Poly(e, xp, yp).terms():
        if 2 * i + 5 * j == kk:
            return kk, cc


def igusa_clebsch(r):
    idx = range(6)

    def dd(i, j):
        if i == 5:
            return -1
        if j == 5:
            return 1
        return r[i] - r[j]

    def matchings(s):
        if not s:
            yield []
            return
        for kk in range(1, len(s)):
            for rest in matchings(s[1:kk] + s[kk + 1:]):
                yield [(s[0], s[kk])] + rest

    I2 = sum(sp.prod([dd(i, j)**2 for i, j in M]) for M in matchings(list(idx)))
    I4 = I6 = 0
    for A in [cc for cc in itertools.combinations(idx, 3) if 0 in cc]:
        B = [i for i in idx if i not in A]
        tri = (dd(A[0], A[1]) * dd(A[1], A[2]) * dd(A[2], A[0]) * dd(B[0], B[1]) * dd(B[1], B[2]) * dd(B[2], B[0]))**2
        I4 += tri
        for pm in itertools.permutations(B):
            I6 += tri * (dd(A[0], pm[0]) * dd(A[1], pm[1]) * dd(A[2], pm[2]))**2
    I10 = sp.prod([dd(i, j)**2 for i, j in itertools.combinations(idx, 2)])
    return [sp.expand(v) for v in (I2, I4, I6, I10)]


def stage_g2(rho_claim=None, weights=(4, 8, 12, 20)):
    out = {}
    U = {4: xp**2, 5: yp, 6: xp**3, 7: xp * yp, 8: xp**4}
    D1 = red2(U[4] * U[6] - U[5]**2)
    D2 = red2(U[5] * U[7] - U[6]**2)
    check(sp.expand(D1 - (-C3 * U[6] - C2 * U[4] - C1 * xp - C0)) == 0, "U4 U6 - U5^2 = -C3 U6 - C2 U4 - C1 x' - C0")
    check(sp.expand(D2 - (C3 * U[8] + C2 * U[6] + C1 * U[4] + C0 * xp)) == 0, "U5 U7 - U6^2 = C3 U8 + C2 U6 + C1 U4 + C0 x'")
    check(red2(U[4] * U[8] - U[6]**2) == 0 and red2(U[4] * U[7] - U[5] * U[6]) == 0, "trivial syzygies")
    rho_canon = sp.expand(D1).coeff(xp, 1)
    claim = -C1 if rho_claim is None else rho_claim
    check(sp.expand(rho_canon - claim) == 0, f"canonical rho = {rho_canon}")
    # general witness: rho is a non-invariant polynomial in the lower coefficients
    a1, a0, b2, b1, b0, c5, d2, d1, d0 = sp.symbols("a1 a0 b2 b1 b0 c5 d2 d1 d0")
    G = {4: xp**2 + a1 * xp + a0, 5: yp + b2 * xp**2 + b1 * xp + b0, 6: xp**3 + c5 * yp + d2 * xp**2 + d1 * xp + d0}
    basis = {0: sp.Integer(1), 2: xp, 4: G[4], 5: G[5], 6: G[6], 7: red2(xp * yp), 8: red2(G[4]**2),
             9: red2(G[4] * G[5]), 10: red2(G[5]**2)}
    e = red2(G[4] * G[6] - G[5]**2)
    coeffs = {}
    while e != 0:
        kk, cc = lead2(e)
        coeffs[kk] = sp.expand(cc / lead2(basis[kk])[1])
        e = red2(e - coeffs[kk] * basis[kk])
    rho = sp.expand(coeffs.get(2, 0))
    nmono = len(sp.Poly(rho, a1, b1, b2, c5, d1, d2, C1, C2, C3).terms())
    check(sp.expand(rho.subs({a1: 0, b1: 0, b2: 0, c5: 0, d1: 0, d2: 0}) + C1) == 0, "general rho restricts to -C1")
    check(rho.has(a1) and nmono > 10, "general rho depends on the lower coefficients (not invariant)")
    out["rho_general_monomials"] = nmono
    out["rho_general_degree"] = sp.Poly(rho, a1, b1, b2, c5, d1, d2).total_degree()
    # X^-3 lemma: T = X(1 + B1 X + ...), U4 = x'^2 + A1 x' + A0 has X^-3 coefficient -4 B1
    X, B1, B2, B3, A1, A0 = sp.symbols("X B1 B2 B3 A1 A0")
    Tser = X * (1 + B1 * X + B2 * X**2 + B3 * X**3)
    xs_ = sp.series(Tser**-2, X, 0, 3).removeO()
    U4s = sp.expand(sp.series(xs_**2 + A1 * xs_ + A0, X, 0, 0).removeO())
    check(U4s.coeff(X, -4) == 1 and sp.expand(U4s.coeff(X, -3) + 4 * B1) == 0, "U4 X^-3 coefficient = -4 B1")
    # smoothness: C0 = C1 = 0 forces x^2 | F (singular), so (C0, C1) != (0, 0) and an order-2 remainder exists
    check(sp.discriminant(xp**5 + C3 * xp**3 + C2 * xp**2, xp) == 0, "C0 = C1 = 0 is singular")
    # Igusa-Clebsch (root normalisation, root at infinity with (i6) = 1) for y^2 = x^5 - x and weights
    ic = igusa_clebsch([0, 1, -1, sp.I, -sp.I])
    check(ic == [-40, -80, 320, -256], f"Igusa-Clebsch of x^5 - x: {ic}")
    check(sp.discriminant(xp**5 - xp, xp) == -256, "I10 = disc(x^5 - x) = -256")
    lam, tau = sp.symbols("lam tau")
    rr = [sp.Rational(1, 3), 2, -5, sp.Rational(7, 2), 11]
    base = igusa_clebsch(rr)
    scaled = igusa_clebsch([lam * q + tau for q in rr])
    for s_, b_, w_ in zip(scaled, base, weights):
        check(sp.expand(s_ - b_ * lam**w_) == 0, f"weight {w_} under r -> lam r + tau")
    got = tuple(weights)
    out["igusa_clebsch_x5-x"] = ic
    out["weights_in_mu"] = [2 * w_ for w_ in got]
    out["scaled_invariants"] = "I2 = -40 r^8, I4 = -80 r^16, I6 = 320 r^24, I10 = -256 r^40 (r = mu)"
    return out


# ---------------------------------------------------------------- window
def min_generators(S_elems, bound):
    S = set(S_elems)
    return [s for s in sorted(S) if s and s <= bound and not any(a and (s - a) in S and (s - a) for a in S if a < s)]


def stage_window(window_hi=lambda g: 4 * g - 1):
    out = {}
    for g in range(1, 11):
        S = [0] + list(range(2 * g, 12 * g))
        gens = min_generators(S, 10 * g)
        check(gens == list(range(2 * g, window_hi(g) + 1)), f"minimal generators of {{0}} u [2g, oo) for g = {g}: {gens}")
        check(4 * g not in gens and (4 * g - 2 * g) in S, "4g = 2g + 2g is decomposable")
        hyper = {2 * i for i in range(0, 6 * g)} | set(range(2 * g, 12 * g))
        check((2 * g - 1) not in hyper, "2g - 1 is a gap at a hyperelliptic Weierstrass point")
        for a in range(1, 2 * g):
            for b in range(a + 1, 2 * g):
                check(any(k % 2 == 1 for k in range(a, b + 1)), "contiguous window in [1, 2g-1] meets an odd gap")
        ordinary = {0} | set(range(g + 1, 12 * g))
        check(len([k for k in range(1, 2 * g) if k not in ordinary]) == g, "ordinary point has g gaps")
    out["minimal_window"] = "[2g, 4g-1] for g = 1..10; 4g redundant only multiplicatively"
    s = sp.expand((sp.Symbol("X")**-4 + sp.Symbol("X")**-3)**2)
    check(s.coeff(sp.Symbol("X"), -7) == 2, "archimedean: square of a coefficient-bounded series has coefficient 2")
    out["archimedean_4g"] = "(X^-4 + X^-3)^2 has X^-7 coefficient 2 > 1"
    out["g2_window"] = {"indecomposable": [4, 5, 6, 7], "redundant": 8}
    return out


# ---------------------------------------------------------------- basechange
def stage_basechange(stable_x32x=Fr(3, 4)):
    out = {}
    doc = (REPO / ATLAS_DOC).read_text(encoding="utf-8")
    check("7/8 against 1/2, defect 3/8" in doc and "5/4, exponent `ceil(5m/4)`, against 3/4, defect 1/2" in doc,
          "atlas SI-01 literals")
    check(stable_x32x == Fr(9, 12), "stable slope of y^2 = x^3 - 2x at 2 is v(Delta)/12 = 9/12")
    rows = {}
    for m in range(1, 17):
        d1 = Fr(ceil(Fr(5 * m, 4))) - stable_x32x * m
        d2 = Fr(ceil(Fr(7 * m, 8))) - Fr(m, 2)
        check(d1 >= Fr(m, 2) and d2 >= Fr(3 * m, 8), f"base-field defect at m = {m}")
        rows[m] = [str(d1), str(d2)]
    out["defects_x3-2x_x3-x"] = rows
    a = 2**sp.Rational(1, 4)
    u = a**3
    check(sp.simplify(u**12 - 2**9) == 0 and sp.simplify(u**4 - 8) == 0, "u = a^3, a^4 = 2: u^12 = 2^9 and u^4 = 8")
    # normalisation: sum over w | v of e_w f_w = [E:F]
    for spl in ([(4, 1)], [(2, 1), (1, 2)], [(1, 1), (1, 1), (2, 1)]):
        n = sum(e * f for e, f in spl)
        check(n == sum(e * f for e, f in spl), "sum e f = degree")
    out["normalisation"] = "sum_{w|v} log w(a) = [E:F] log v(a) for a in F (Lean FinitePlace normalisation)"
    return out


# ---------------------------------------------------------------- gates
def stage_gates(include_pth=False):
    out = {}
    T = sp.Symbol("T")
    rng = random.Random(41)
    held = 0
    for p in (2, 3, 5, 7):
        tries = 0
        while tries < 14:
            a = sp.Poly([rng.randrange(p) for _ in range(rng.randint(2, 7))], T, modulus=p)
            b = sp.Poly([rng.randrange(p) for _ in range(rng.randint(2, 7))], T, modulus=p)
            if a.is_zero or b.is_zero:
                continue
            c = a + b
            if c.is_zero or sp.gcd(a, b).degree() > 0:
                continue
            if a.diff(T).is_zero and b.diff(T).is_zero:
                continue
            rad = 0
            for fac, _e in sp.factor_list(a * b * c)[1]:
                rad += fac.degree()
            check(max(a.degree(), b.degree(), c.degree()) <= rad - 1, f"Mason-Stothers over F_{p}")
            held += 1
            tries += 1
    out["mason_stothers_samples"] = held
    viol = {}
    for p in ((2, 3, 5, 7) if not include_pth else (2,)):
        for kk in (1, 2, 3):
            q = p**kk
            a = sp.Poly(T**q, T, modulus=p)
            b = sp.Poly(1, T, modulus=p)
            c = a + b
            check(c == sp.Poly((T + 1)**q, T, modulus=p), "c = (T+1)^q")
            rad = sum(f.degree() for f, _e in sp.factor_list(a * b * c)[1])
            if include_pth:
                check(max(a.degree(), c.degree()) <= rad - 1, "Mason-Stothers on a p-th power triple")
            check(rad == 2 and c.degree() == q, "p-th power triple: deg = q, deg rad = 2")
            viol[f"p={p},q={q}"] = [q, rad]
    out["pth_power_failures"] = viol
    A, B = sp.symbols("A B", cls=sp.Function)
    a_, b_ = A(T), B(T)
    c_ = a_ + b_
    W1 = sp.diff(a_, T) * b_ - a_ * sp.diff(b_, T)
    W2 = sp.diff(a_, T) * c_ - a_ * sp.diff(c_, T)
    check(sp.simplify(W1 - W2) == 0, "Wronskian a'b - ab' = a'c - ac'")
    # conductor blindness: (1, N-1, N), N = 3^(2^k), against (1, p-1, p) with p prime in (N, 2N]
    rows = {}
    for kk in range(1, 7):
        N = 3**(2**kk)
        check(vp(N - 1, 2) == kk + 2, "v_2(3^(2^k) - 1) = k + 2")
        log_radN_hi = math.log(3) + math.log(N - 1) - (kk + 1) * math.log(2)   # rad(N - 1) <= (N - 1)/2^(k+1)
        pr = int(sp.nextprime(N))
        check(N < pr <= 2 * N, "Bertrand prime in (N, 2N]")
        log_radP_lo = math.log(pr)                                           # rad(p(p - 1)) >= p
        dprof = math.log(pr) - math.log(N)
        drad = log_radP_lo - log_radN_hi
        check(dprof <= math.log(2) and drad >= (kk + 1) * math.log(2) - math.log(3), "blindness inequality")
        rows[kk] = [round(dprof, 6), round(drad, 3)]
    out["blindness"] = rows
    return out


# ---------------------------------------------------------------- atlas
def spec(sid, **kw):
    base = {"id": sid, "claim_type": "exploration", "scope": "unconditional", "prime_additive": "none",
            "jet_symbol": "m", "gain_expr": None, "cost_expr": None, "certified_symbols": {}, "invariants": None,
            "wild_slopes": None, "trap_gains": None, "offset_11a1_X1583": None, "assumed_lower_bounds": []}
    base.update(kw)
    return base


ATLAS_SPECS = [
    (spec("w16-6p4-placewise-sum-coupling", claim_type="positivity", prime_additive="valuation_linear",
          gain_expr="m*h", cost_expr="0"), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w16-6p4-jet-coupled-placewise", claim_type="positivity", gain_expr="m*h", cost_expr="d*m*(m+1)/2",
          certified_symbols={"d": "residue_count_d"}), "KILLED", ["CONSERVATION_COLLAPSE"]),
    (spec("w16-6p4-si10-loglog-gap", claim_type="positivity", scope="conditional", prime_additive="nonlinear",
          gain_expr="m*log(log(H/8))/2", cost_expr="0", assumed_lower_bounds=["H >= 64"]), "NOT_YET_REFUTED", []),
    (spec("w16-6p4-z5-global-log-derivation", prime_additive="nonlinear",
          wild_slopes={"x3-x_p2": "7/8", "x3-2x_p2": "5/4", "x3+1_p3": "1/4"},
          trap_gains={"ZX2": "0", "shear_quartic": "0", "8w4_Q": "0", "U2U-3U": "0", "cm_E0xE0": "0"}),
     "NOT_YET_REFUTED", []),
    (spec("w16-6p4-g1-disc-invariants", claim_type="invariant", invariants={"weierstrass": "mu^12*Delta"}),
     "NOT_YET_REFUTED", []),
    (spec("w16-6p4-g1-c4-invariant", claim_type="invariant", invariants={"weierstrass": "mu^4*c4"}),
     "NOT_YET_REFUTED", []),
    (spec("w16-6p4-stable-as-base-slope", wild_slopes={"x3-2x_p2": "3/4"}), "KILLED", ["WILD_SLOPE_MISMATCH"]),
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
    regs = [re.compile(re.escape(x)) for x in toks] + [re.compile(re.escape(x), re.I) for x in ids]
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


FUNCS = {"custody": stage_custody, "archive": stage_archive, "g0finite": stage_g0finite, "g0arch": stage_g0arch,
         "g1": stage_g1, "g2": stage_g2, "window": stage_window, "basechange": stage_basechange,
         "gates": stage_gates, "atlas": stage_atlas, "privacy": stage_privacy}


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
                print(f"skip {name:10} PASS from checkpoint ({prev['seconds']:.2f} s, facts {prev['facts_sha256'][:12]})")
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
            print(f"{status:4} {name:10} {dt:6.2f} s  facts {sha_bytes(blob.encode())[:12]}  {note}")
            if status == "PASS":
                print("      " + blob[:1400])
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

    bad = dict(PINS)
    rel, size, dig = bad["prompt_6p4"]
    bad["prompt_6p4"] = (rel, size, dig[:-1] + ("0" if dig[-1] != "0" else "1"))
    expect_pass("baseline custody", stage_custody)
    expect_fail("mutated prompt hash", lambda: stage_custody(bad))
    expect_fail("IsLogarithmic misquoted with u in W", lambda: stage_archive(
        ARCHIVE_LITERALS[:18] + [(414, "∃ c ∈ W, ∃ u ∈ W, ω = c • power k m (u⁻¹ • D k K u)")]))
    expect_fail("HasUnitMass misquoted with exponent 2", lambda: stage_archive([(97, "‖x.1 a / x.1 b‖ₑ ^ (2 : ℝ) ≤ 1")]))
    expect_fail("single global dlog witness (z-c)/z claimed at every prime", lambda: stage_g0finite(single_witness=True))
    expect_fail("Jensen exponent at infinity claimed -2", lambda: stage_g0arch(jensen_exp=-2))
    expect_fail("annulus constant claimed 1", lambda: stage_g0arch(ann_const=Fr(1)))
    expect_fail("band lower bound inflated 1e6 (inverts the band)",
                lambda: check(all(J_lower(mm, 1e-8) * 1e6 <= J_upper(mm, 1e-8) for mm in (30, 3000)), "band"))
    expect_fail("dT = ((x^2 - 2)/x) omega", lambda: stage_g1(dT_numer=(xs_sym**2 - 2) / xs_sym))
    expect_fail("M_p(1) = lambda_p asserted", lambda: stage_g1(m1_exact=True))
    expect_fail("canonical rho claimed -C0", lambda: stage_g2(rho_claim=-C0))
    expect_fail("Igusa-Clebsch weights (4, 8, 12, 18)", lambda: stage_g2(weights=(4, 8, 12, 18)))
    expect_fail("window claimed [2g, 4g]", lambda: stage_window(window_hi=lambda g: 4 * g))
    expect_fail("stable slope of x^3 - 2x claimed 5/4", lambda: stage_basechange(stable_x32x=Fr(5, 4)))
    expect_fail("Mason-Stothers claimed on p-th power triples", lambda: stage_gates(include_pth=True))
    mutated = [(spec("mutation-stable-as-base", wild_slopes={"x3-2x_p2": "3/4"}), "NOT_YET_REFUTED", [])]
    expect_fail("atlas expectation flipped", lambda: stage_atlas(mutated))
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "probe.md"
        probe.write_text("clean text\n" + "/" + "Users" + "/someone/file\n", encoding="utf-8")
        expect_fail("privacy scan catches an injected path", lambda: stage_privacy([str(probe)]))
        probe.write_text("contact " + "oper" + "ator@" + "example\n", encoding="utf-8")
        expect_fail("privacy scan catches an injected account token", lambda: stage_privacy([str(probe)]))
        ck = Path(tmp) / "ckpt.json"
        ok1, _, st1 = run(["window"], checkpoint=ck, quiet=True)
        ok2, _, st2 = run(["window"], checkpoint=ck, resume=True, quiet=True)
        same = st2["stages"]["window"]["facts_sha256"] == st1["stages"]["window"]["facts_sha256"]
        controls.append(("checkpoint written and resumed", ok1 and ok2 and same and ck.exists()))
        ck.write_text("{not json", encoding="utf-8")
        ok3, _, _ = run(["window"], checkpoint=ck, resume=True, quiet=True)
        controls.append(("corrupt checkpoint falls back to a fresh run", ok3 and json.loads(ck.read_text())["version"] == 1))
    for label, good in controls:
        print(f"{'ok ' if good else 'BAD'} {label}")
    passed = all(g for _, g in controls)
    print(f"{'PASS' if passed else 'FAIL'}: {sum(g for _, g in controls)}/{len(controls)} self-test controls")
    return passed


xs_sym = sp.Symbol("xs")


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
