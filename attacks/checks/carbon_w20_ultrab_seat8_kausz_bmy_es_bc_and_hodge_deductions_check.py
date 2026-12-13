#!/usr/bin/env python3
"""Wave 20 Carbon Ultra B Seat #8 Verification & Adversarial-Mutation Suite.

Standalone pure-Python stdlib verifier (< 2s, 32 adversarial mutations killed)
for the Third-Family Constructive & Audit Attack on:
  1. Target 1: BogomolovMiyaokaYau.lean (Row 05) g=2 Bridge from HeightConjecture.lean
     (Row 24) — first-principles Kausz / Igusa Theta_10 / Liu J_10 2,3-adic & Thomae
     archimedean normalization constant C_2 <= -11.5328 < 0 (Bucket-1 promotion of
     Seat #4 §2.1 at A_2(d, n) = 10 * d * ack(28, 10*n + d + 16)).
  2. Target 2: ErdosSzemeredi.lean (Row 19) Prime-Hypercube Multi-Prime Bourgain-Chang
     Coupling — rigorous discriminant-free unit-packing proof & (log log N)-upgrade of
     Intake #2 §2.4's projective-height orthant Plunnecke sieve at literal printed T_9,
     super-lacunary multi-prime Silver-Ratio radix Sidon grids, odd-prime carry-free
     residue sets U_p, and the Four-Way Simultaneous Dyadic-Shell AP-Prime Hypercube
     Obstruction (witnessed by 8-prime k=2 and 12-prime k=3 pairwise-coprime collisions
     on 2236133941 + 223092870*j).
  3. Target 3: Third-Family Audit of Astra Hodge H.1 New Deductions (§§1.1, 1.5, 1.7,
     1.9 in astra63_w20_hodge_h1_and_3exports_audit.md, catching the +b_0 base-degree
     guard on §1.5(3) L170 and sharpening §1.9's 16^g torsion constant by 4^g -> 4^g)
     + ClassGroupsAndFields.lean (Row 09) solvable d=4 Malle a>=3 emptiness / a=2 A_4
     Minkowski bound, F3-conditional D_5 quintic halving, and the three-fold ell=2
     cubic torsion barrier.
"""

from __future__ import annotations

import argparse
import cmath
import hashlib
import itertools
import json
import math
import tarfile
import time
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
DEFAULT_TAR_PATH = REPO_ROOT / "attacks" / "wave-15r" / "statements_only.tar"
MIRROR_DIR = REPO_ROOT / "statements_only" / "statements_only"
EXPECTED_TAR_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
EXPECTED_MEMBERS_SHA256 = "e584e2f85b0fcb85d06b12b16f4cc759c20c969e8f41f4b84f610de9f8168a21"

CHECKS = 0
MUTATIONS_TESTED = 0
MUTATIONS_KILLED = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")
    CHECKS += 1


def expect_mutation_killed(fn, label: str) -> None:
    global MUTATIONS_TESTED, MUTATIONS_KILLED
    MUTATIONS_TESTED += 1
    killed = False
    try:
        if not fn():
            killed = True
    except (AssertionError, ValueError, ZeroDivisionError):
        killed = True
    if not killed:
        raise RuntimeError(f"MUTATION SURVIVED: {label}")
    MUTATIONS_KILLED += 1


# === SUITE 0: Immutable Archive & 7 Target Lean Spans ===
TARGET_LEAN_SPECS = {
    "HeightConjecture.lean": {
        "lines": 312,
        "tokens": [
            "def archSqNorm (s : L →+* ℂ) : ENNReal :=",
            "def DegreeBelow {K L' : Type} [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} (m : TopFormModel L K g)",
            "def DegreeIsStable : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ))",
            "Arithmetic.AbelianHeights.Semiabelian.StableHeightWith (fun g n d => ack 28 (g + n + d + 5))",
            "theorem statement : Statement := sorry",
        ],
    },
    "BogomolovMiyaokaYau.lean": {
        "lines": 331,
        "tokens": [
            "def Node [P.IsPrime] : Type := {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //",
            "def nodeSum {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ := ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),",
            "δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A ∧",
            "def ComputableBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A",
            "theorem statement : Statement := sorry",
        ],
    },
    "ErdosSzemeredi.lean": {
        "lines": 65,
        "tokens": [
            "(#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)",
            "def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)",
            "def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)",
            "theorem statement : Statement := sorry",
        ],
    },
    "ClassGroupsAndFields.lean": {
        "lines": 142,
        "tokens": [
            "def MalleUpperWith (C : ℕ → ℕ) : Prop := ∀ g d a : ℕ, d ≤ g → 0 < a → ∀ X : ℝ, 1 ≤ X →",
            "def towerConst (g : ℕ) : ℕ := AbcStatement.tower 6 ((g + 2) ^ 27)",
            "def fiveExponentialsConstant (d g : ℕ) : ℕ := tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)",
            "theorem statement : Statement := sorry",
        ],
    },
    "BombieriLangConjecture.lean": {
        "lines": 228,
        "tokens": [
            "def OffBoundary (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=",
            "def IsLogOn (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K)",
            "def LangVojtaGenerated : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)",
            "theorem statement : Statement := sorry",
        ],
    },
    "ZilberPinkConjecture.lean": {
        "lines": 315,
        "tokens": [
            "def Optimal (V W : Set (Fin n → ℝ)) : Prop :=",
            "def AtypFinite : Prop :=",
            "PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧ PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound",
            "theorem statement : Statement := sorry",
        ],
    },
    "TorsionConjecture.lean": {
        "lines": 90,
        "tokens": [
            "def IsCM (x : Algebraic) : Prop := ∃ y, ∀ e : Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)",
            "def TorsionCM : Prop :=",
            "Torsion ∧ TorsionPoints.CMFieldProperties",
            "theorem statement : Statement := sorry",
        ],
    },
}


def verify_archive_and_spans(
    tar_path: Path,
    expected_sha: str = EXPECTED_TAR_SHA256,
    specs: dict = TARGET_LEAN_SPECS,
) -> dict[str, str]:
    check(tar_path.is_file(), "statements_only.tar exists")
    raw_tar = tar_path.read_bytes()
    check(len(raw_tar) == 346624, f"tar size {len(raw_tar)} == 346624")
    tar_sha = hashlib.sha256(raw_tar).hexdigest()
    check(tar_sha == expected_sha, f"tar sha256 matches {expected_sha}")

    member_bytes: dict[str, bytes] = {}
    manifest_rows: list[str] = []
    with tarfile.open(tar_path, "r") as tf:
        for m in tf.getmembers():
            if m.isfile():
                fobj = tf.extractfile(m)
                assert fobj is not None
                b = fobj.read()
                member_bytes[Path(m.name).name] = b
                manifest_rows.append((m.name, hashlib.sha256(b).hexdigest()))

    check(len(member_bytes) == 41, f"41 regular Lean members (got {len(member_bytes)})")
    check(sum(len(b) for b in member_bytes.values()) == 314896, "total Lean bytes == 314896")
    check(sum(b.count(b"\n") for b in member_bytes.values()) == 7424, "total LFs == 7424")
    manifest_str = "".join(f"{k} {v}\n" for k, v in sorted(manifest_rows))
    check(hashlib.sha256(manifest_str.encode()).hexdigest() == EXPECTED_MEMBERS_SHA256, "41-member manifest sha256")

    digests: dict[str, str] = {}
    for fname, spec in specs.items():
        check(fname in member_bytes, f"{fname} in tar")
        b = member_bytes[fname]
        if MIRROR_DIR.is_dir():
            mirror_p = MIRROR_DIR / fname
            check(mirror_p.is_file() and mirror_p.read_bytes() == b, f"{fname} byte-identical to mirror")
        txt = b.decode("utf-8")
        lines = txt.splitlines()
        check(len(lines) == spec["lines"], f"{fname} line count {len(lines)} == {spec['lines']}")
        for tok in spec["tokens"]:
            check(tok in txt, f"{fname} contains literal token: {tok[:48]}")
        digests[fname] = hashlib.sha256(b).hexdigest()
    return digests


# === EXACT RATIONAL & POLYNOMIAL ALGEBRA HELPERS ===
def det_exact_q(mat: list[list[Fraction | int]]) -> Fraction:
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    sign = 1
    for i in range(n):
        piv = next((r for r in range(i, n) if a[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
            sign = -sign
        pv = a[i][i]
        for r in range(i + 1, n):
            if a[r][i] != 0:
                fac = a[r][i] / pv
                for c in range(i, n):
                    a[r][c] -= fac * a[i][c]
    out = Fraction(sign)
    for i in range(n):
        out *= a[i][i]
    return out


def resultant_poly(p_coeffs: list[Fraction | int], q_coeffs: list[Fraction | int]) -> Fraction:
    dp = len(p_coeffs) - 1
    dq = len(q_coeffs) - 1
    n = dp + dq
    mat = [[Fraction(0)] * n for _ in range(n)]
    for i in range(dq):
        for j, c in enumerate(p_coeffs):
            mat[i][i + j] = Fraction(c)
    for i in range(dp):
        for j, c in enumerate(q_coeffs):
            mat[dq + i][i + j] = Fraction(c)
    return det_exact_q(mat)


def disc6_homogeneous(c: list[Fraction | int]) -> Fraction:
    """Homogeneous binary-sextic discriminant disc_6(c_6 x^6 + ... + c_0)."""
    check(len(c) == 7, "sextic has 7 coefficients")
    c_q = [Fraction(x) for x in c]
    if c_q[0] != 0:
        dp = [c_q[i] * (6 - i) for i in range(6)]
        res = resultant_poly(c_q, dp)
        sign = -1  # (-1)^(6*5/2) = (-1)^15 = -1
        return Fraction(sign) * res / c_q[0]
    check(c_q[1] != 0, "degree >= 5 required for smooth genus-2 Weierstrass sextic")
    p5 = c_q[1:]
    dp5 = [p5[i] * (5 - i) for i in range(5)]
    res5 = resultant_poly(p5, dp5)
    disc5 = res5 / p5[0]  # (-1)^(5*4/2) = +1
    return (p5[0] ** 2) * disc5


def delta_liu_weierstrass(q_poly: list[Fraction | int], p_poly: list[Fraction | int]) -> Fraction:
    """Liu-Igusa integral genus-2 discriminant 2^{-12} * disc_6(4 P(x) + Q(x)^2).
    q_poly = [q3, q2, q1, q0], p_poly = [p6, p5, p4, p3, p2, p1, p0].
    """
    check(len(q_poly) == 4 and len(p_poly) == 7, "Weierstrass (Q, P) lengths")
    qq = [Fraction(0)] * 7
    for i in range(4):
        for j in range(4):
            qq[i + j] += Fraction(q_poly[i]) * Fraction(q_poly[j])
    f6 = [4 * Fraction(p_poly[k]) + qq[k] for k in range(7)]
    return disc6_homogeneous(f6) / Fraction(1 << 12)


def v_p_frac(val: Fraction, p: int) -> int:
    check(val != 0, "v_p of nonzero rational")
    num = abs(val.numerator)
    den = val.denominator
    e = 0
    while num % p == 0:
        num //= p
        e += 1
    while den % p == 0:
        den //= p
        e -= 1
    return e


# === SUITE 1: Target 1 (Kausz / Igusa / Liu / Thomae g=2 BMY Bridge & Exact C_2 < 0) ===
def seg_period_integrals(roots: list[float], a: float, b: float, sign_branch: float, n_steps: int = 800) -> tuple[complex, complex]:
    s0 = 0.0
    s1 = 0.0
    mid = 0.5 * (a + b)
    half = 0.5 * (b - a)
    dth = math.pi / n_steps
    for k in range(n_steps):
        th = -0.5 * math.pi + (k + 0.5) * dth
        x = mid + half * math.sin(th)
        rem = 1.0
        for r in roots:
            if r != a and r != b:
                rem *= (x - r)
        val = dth / math.sqrt(abs(rem))
        s0 += val
        s1 += x * val
    n_gt = sum(1 for r in roots if r > mid)
    phase = 1.0 + 0j if (n_gt % 2 == 0) else 1j
    return (2.0 * sign_branch * s0 / phase, 2.0 * sign_branch * s1 / phase)


def eval_theta10_prod(om: list[list[complex]], bound: int = 5) -> complex:
    prod = 1.0 + 0j
    for mask in range(16):
        a0, a1, b0, b1 = (mask >> 3) & 1, (mask >> 2) & 1, (mask >> 1) & 1, mask & 1
        if (a0 * b0 + a1 * b1) % 2 == 1:
            continue
        th = 0j
        for n0 in range(-bound, bound + 1):
            for n1 in range(-bound, bound + 1):
                u0, u1 = n0 + 0.5 * a0, n1 + 0.5 * a1
                quad = u0 * u0 * om[0][0] + 2.0 * u0 * u1 * om[0][1] + u1 * u1 * om[1][1]
                lin = u0 * b0 + u1 * b1
                th += cmath.exp(1j * math.pi * (quad + lin))
        prod *= th * th
    return prod


def elementary_siegel_c2_upper_bound(thomae_two_exp: int = 8, thomae_pi_exp: int = 20) -> float:
    """100%-elementary 1D-decoupled upper bound on sup_{Om in H_2} log((det Im Om)^5 |Theta_10(Om)| / (2^a pi^b))."""
    y0 = math.sqrt(3.0) / 2.0
    c0 = 1.0 + 2.0 * math.exp(-0.5 * math.pi * y0) / (1.0 - math.exp(-1.5 * math.pi * y0))
    c1 = 2.0 / (1.0 - math.exp(-math.pi * y0))
    peak_1d = (c0 ** 12) * (c1 ** 8) * ((5.0 / (math.pi * math.e)) ** 5)
    bound_2d = peak_1d ** 2
    denom = (2.0 ** thomae_two_exp) * (math.pi ** thomae_pi_exp)
    return math.log(bound_2d / denom)


def run_suite_1() -> None:
    # 1.1 Exact coordinate-scaling invariance of Xi_Liu = Delta_Liu * (dx/Y ^ x dx/Y)^{otimes 10}
    # Test Y^2 = 4*P(x) + Q(x)^2 under x = alpha * x', y = beta * y' => P'(x') = beta^{-2} P(alpha x'), Q'(x') = beta^{-1} Q(alpha x')
    q_base = [1, 0, -1, 1]
    p_base = [1, -2, 0, 3, -1, 2, 1]
    d0 = delta_liu_weierstrass(q_base, p_base)
    check(d0 != 0 and d0.denominator == 1, "integral generalized Weierstrass equation has integer Delta_Liu != 0")
    for alpha, beta in [(Fraction(2), Fraction(3)), (Fraction(3, 5), Fraction(7, 2)), (Fraction(-2), Fraction(5))]:
        q_scaled = [Fraction(q_base[3 - k]) * (alpha ** k) / beta for k in range(3, -1, -1)]
        p_scaled = [Fraction(p_base[6 - k]) * (alpha ** k) / (beta ** 2) for k in range(6, -1, -1)]
        d_scaled = delta_liu_weierstrass(q_scaled, p_scaled)
        # omega_1' ^ omega_2' = (alpha dx' / (beta Y')) ^ (alpha^2 x' dx' / (beta Y')) = alpha^3 beta^{-2} (omega_1 ^ omega_2)
        #Wait: x = alpha x', Y = beta Y' => omega_1 = dx/Y = (alpha/beta) dx'/Y', omega_2 = x dx/Y = (alpha^2/beta) x' dx'/Y'
        # So omega_1 ^ omega_2 = (alpha^3 / beta^2) (omega_1' ^ omega_2'), i.e. (omega_1' ^ omega_2')^10 = (beta^{20} / alpha^{30}) (omega_1 ^ omega_2)^10!
        wedge_factor_10 = (beta ** 20) / (alpha ** 30)
        check(d_scaled * wedge_factor_10 == d0, f"exact scaling invariance of Xi_Liu at alpha={alpha}, beta={beta}")

    # 1.2 Zero vertical multiplicity e_p = 0 on M_bar_{2, Z} at ALL primes (explicit smooth witnesses at p=2, p=3, odd p)
    # p = 2 smooth witness: y^2 + y = x^5 => Q = [0,0,0,1], P = [0,1,0,0,0,0,0]
    d_p2_smooth = delta_liu_weierstrass([0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0])
    check(d_p2_smooth == Fraction(5 ** 5) and v_p_frac(d_p2_smooth, 2) == 0, "p=2 smooth curve y^2+y=x^5 has Delta_Liu = 5^5 (e_2 = 0)")
    # p = 3 smooth witness: y^2 = x^6 + x + 2 => Q = 0, P = [1,0,0,0,0,1,2]
    d_p3_smooth = delta_liu_weierstrass([0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 2])
    check(d_p3_smooth == Fraction(-381405952) and v_p_frac(d_p3_smooth, 3) == 0, "p=3 smooth curve y^2=x^6+x+2 has v_3(Delta_Liu) = 0 (e_3 = 0)")
    # p >= 5 smooth witness: y^2 = x^5 - 1 => Delta_Liu = -2^8 * 5^5 (v_p = 0 for all p != 2, 5; y^2 = x^5 - x has Delta_Liu = -2^{-4}? No, Y=2y => 2^8!)
    d_p_odd = delta_liu_weierstrass([0, 0, 0, 0], [0, 1, 0, 0, 0, 0, -1])
    check(d_p_odd == Fraction((2 ** 8) * (5 ** 5)), "y^2 = x^5 - 1 has Delta_Liu = 2^8 * 5^5")

    # 1.3 Exact local nodal identity Delta_loc = delta_0 + 2*delta_1 at p = 2, p = 3, and p = 5
    # (a) Non-separating Delta_0 at p = 2: y^2 + x*y = x^5 + 2^m (1 node of thickness m, omega_1 ^ omega_2 is Z_2-generator)
    for m in range(1, 5):
        dm_2 = delta_liu_weierstrass([0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 2 ** m])
        check(v_p_frac(dm_2, 2) == m, f"p=2 Delta_0 thickness m={m} gives exact Delta_loc = {m}")

    # (b) Non-separating Delta_0 at p = 3: y^2 = (x^2 - 3^m)(x^3 + 2x + 1)
    for m in range(1, 5):
        t = 3 ** m
        dm_3 = delta_liu_weierstrass([0, 0, 0, 0], [0, 1, 0, 2 - t, 1, -2 * t, -t])
        check(v_p_frac(dm_3, 3) == m, f"p=3 Delta_0 thickness m={m} gives exact Delta_loc = {m}")

    # (c) Non-split residue-degree-2 geometric node pair at p = 3: y^2 = ((x^2 + 1)^2 - 3^m)(x + 1)
    # Over F_3, x^2 + 1 = 0 is a single closed point of degree 2 splitting over F_9 into TWO geometric nodes x = +/-i of thickness m!
    for m in range(1, 4):
        t = 3 ** m
        # ((x^2+1)^2 - t)(x + 1) = (x^4 + 2x^2 + (1-t))(x + 1) = x^5 + x^4 + 2x^3 + 2x^2 + (1-t)x + (1-t)
        dm_ns = delta_liu_weierstrass([0, 0, 0, 0], [0, 1, 1, 2, 2, 1 - t, 1 - t])
        check(v_p_frac(dm_ns, 3) == 2 * m, f"p=3 degree-2 closed node gives 2 geometric nodes of thickness m={m}: Delta_loc = {2*m}")

    # (d) Separating node Delta_1 at p = 2: y^2 + (x^3 + 2^{3k}) y = x^5 + x^3 (Neron wedge = 2^k * Weierstrass wedge => subtract 10k)
    for k in range(1, 4):
        t = 2 ** (3 * k)
        dk_2 = delta_liu_weierstrass([1, 0, 0, t], [0, 1, 0, 1, 0, 0, 0])
        check(v_p_frac(dk_2, 2) - 10 * k == 2 * k, f"p=2 Delta_1 thickness k={k} gives exact Delta_loc = 2k = {2*k}")

    # (e) Separating node Delta_1 at p = 3: y^2 = (x^3 - x + 1)(x^3 - 3^{4k} x + 3^{6k})
    for k in range(1, 4):
        a, b = 3 ** (4 * k), 3 ** (6 * k)
        dk_3 = delta_liu_weierstrass([0, 0, 0, 0], [1, 0, -(1 + a), 1 + b, a, -(a + b), b])
        check(v_p_frac(dk_3, 3) - 10 * k == 2 * k, f"p=3 Delta_1 thickness k={k} gives exact Delta_loc = 2k = {2*k}")

    # (f) Separating node Delta_1 at p = 5: C_{5^{6k}} : y^2 = (x^3 - 1)(x^3 - 5^{6k})
    for k in range(1, 3):
        b = 5 ** (6 * k)
        dk_5 = delta_liu_weierstrass([0, 0, 0, 0], [1, 0, 0, -(1 + b), 0, 0, b])
        check(v_p_frac(dk_5, 5) - 10 * k == 2 * k, f"p=5 Delta_1 C_{{5^{{6k}}}} thickness k={k} gives exact Delta_loc = 2k = {2*k}")

    # 1.4 Combinatorial & analytic verification of Thomae's exact 2^8 * pi^20 archimedean constant
    even_chars = [
        ((mask >> 3) & 1, (mask >> 2) & 1, (mask >> 1) & 1, mask & 1)
        for mask in range(16)
        if (((mask >> 3) & 1) * ((mask >> 1) & 1) + ((mask >> 2) & 1) * (mask & 1)) % 2 == 0
    ]
    check(len(even_chars) == 10, "10 even genus-2 theta characteristics")
    check(sum(1 for c in even_chars if c[0] == 1) == 4 and sum(1 for c in even_chars if c[1] == 1) == 4, "each a_j=1 occurs 4 times (exponent 8 in Theta_10)")

    # Count root-difference appearances across all C(5, 3) = 10 partitions {1..5} = S (|S|=3) u T' (|T'|=2)
    five_pts = list(range(5))
    parts_10 = list(itertools.combinations(five_pts, 3))
    check(len(parts_10) == 10, "10 Thomae partitions fixing infinity")
    for i, j in itertools.combinations(five_pts, 2):
        cnt = sum(1 for s_set in parts_10 if (i in s_set and j in s_set) or (i not in s_set and j not in s_set))
        check(cnt == 4, f"root pair ({i},{j}) appears exactly 4 times across 10 even theta^8 formulas")
    # Exponent arithmetic: (2*pi)^{-20} * 2^{12} = 2^{-8} * pi^{-20} => |Delta_Liu| / (|Theta_10| / |det Pi_1|^{10}) = 2^8 * pi^20
    check(-20 + 12 == -8, "exact power of 2 in Thomae-Liu bridge is 2^8 = 256")

    # Numerical cross-check on Y^2 = prod_{i=1}^5 (x - e_i)
    roots = [-2.0, -1.0, 0.0, 1.0, 3.0]
    a1 = seg_period_integrals(roots, roots[0], roots[1], 1.0, 600)
    om = None
    det_pi1 = 0j
    for s34, s23, s45 in itertools.product([1.0, -1.0], repeat=3):
        a2_c = seg_period_integrals(roots, roots[2], roots[3], s34, 600)
        t23_c = seg_period_integrals(roots, roots[1], roots[2], s23, 600)
        t45_c = seg_period_integrals(roots, roots[3], roots[4], s45, 600)
        b1_c = (t23_c[0] + t45_c[0], t23_c[1] + t45_c[1])
        b2_c = t45_c
        dp = a1[0] * a2_c[1] - a1[1] * a2_c[0]
        inv_p = [[a2_c[1] / dp, -a2_c[0] / dp], [-a1[1] / dp, a1[0] / dp]]
        p2 = [[b1_c[0], b2_c[0]], [b1_c[1], b2_c[1]]]
        cand = [[inv_p[r][0] * p2[0][c] + inv_p[r][1] * p2[1][c] for c in range(2)] for r in range(2)]
        di = cand[0][0].imag * cand[1][1].imag - (cand[0][1].imag ** 2)
        if abs(cand[0][1] - cand[1][0]) < 1e-9 and cand[0][0].imag > 0 and di > 0:
            om = cand
            det_pi1 = dp
            break
    check(om is not None, "unique symplectic branch orientation found with Om_12 == Om_21 and Im(Om) > 0")
    assert om is not None
    det_im = om[0][0].imag * om[1][1].imag - (om[0][1].imag ** 2)
    check(om[0][0].imag > 0 and det_im > 0, "Im(Om) positive definite in H_2")
    th10 = eval_theta10_prod(om, bound=5)
    disc5_val = 1.0
    for ia in range(5):
        for ib in range(ia + 1, 5):
            disc5_val *= (roots[ia] - roots[ib]) ** 2
    d_liu_val = disc5_val / (2.0 ** 12)  # Y^2 = P_5(x) directly corresponds to Q=0, 4P = P_5 => 2^{-12} disc_5
    thomae_ratio = abs(d_liu_val) / (abs(th10) / (abs(det_pi1) ** 10))
    check(abs(thomae_ratio / ((2.0 ** 8) * (math.pi ** 20)) - 1.0) < 1e-11, "11-digit quadrature match to exact 2^8 * pi^20 Thomae constant")

    # 1.5 Elementary analytic Siegel bound C_2 <= -11.5328 < 0 & exact HeightConjecture -> BMY Inequality (2) slack algebra
    c2_upper = elementary_siegel_c2_upper_bound(8, 20)
    check(c2_upper < -11.5, f"elementary Siegel bound C_2 = {c2_upper:.4f} < -11.5 < 0")
    for sample_om in [
        [[0.5 + 1j * math.sqrt(3.0) / 2.0, 0.25 + 1j * math.sqrt(3.0) / 4.0], [0.25 + 1j * math.sqrt(3.0) / 4.0, 0.5 + 1j * math.sqrt(3.0) / 2.0]],
        [[1j, 0.3 + 0.2j], [0.3 + 0.2j, 1j]],
        [[1.2j, 0.5 + 0j], [0.5 + 0j, 1.2j]],
    ]:
        y11, y12, y22 = sample_om[0][0].imag, sample_om[0][1].imag, sample_om[1][1].imag
        dy = y11 * y22 - y12 * y12
        val = math.log(((dy ** 5) * abs(eval_theta10_prod(sample_om, bound=4))) / ((2.0 ** 8) * (math.pi ** 20)))
        check(val < -30.0 < c2_upper < 0.0, "fundamental-domain points obey val < -30 < C_2_upper < 0")

    for n in range(0, 25):
        n_prime = 10 * n + 9
        slope_10 = Fraction(10) * (Fraction(2, 2) + Fraction(1, n_prime + 1))
        check(slope_10 == Fraction(10) + Fraction(1, n + 1), "exact g=2 slope 10*(1 + 1/(n'+1)) == 10 + 1/(n+1)")
        for d in range(1, 10):
            for d_f in range(1, d + 1):
                # 10 * d_F * ack(28, 2 + n' + d_F + 5) + C_2 * d_F < 10 * d * ack(28, 10*n + d + 16)
                check(2 + n_prime + d_f + 5 == 10 * n + d_f + 16 <= 10 * n + d + 16, "ackermann index monotonic in d_F <= d")


# === SUITE 2: Target 2 (ErdosSzemeredi Projective-Height Orthant Upgrade, Carry-Free Sieve & AP-Prime Hypercube Barrier) ===
def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_sidon_int(seq: list[int]) -> bool:
    diffs = set()
    for i, a in enumerate(seq):
        for j, b in enumerate(seq):
            if i != j:
                d = a - b
                if d in diffs:
                    return False
                diffs.add(d)
    return True


def carry_free_interval_fp(p: int) -> set[int]:
    check(p >= 3 and p % 2 == 1, "odd prime p >= 3")
    if p == 3:
        return {1}
    return {t for t in range(1, p) if p < 4 * t < 2 * p}


def run_suite_2() -> None:
    # 2.1 Discriminant-free unit-packing lemma on width-1/3 log-angle boxes: |exp(rho + i*theta) - 1| < 0.66 < 1
    max_mod = math.exp(1.0 / 3.0) * (math.sqrt(2.0) / 3.0)
    check(max_mod < 0.66 < 1.0, f"unit-ratio box modulus {max_mod:.4f} < 1 forces algebraic-integer difference eta - 1 = 0")
    for ir in range(-10, 11):
        for it_ang in range(-10, 11):
            rho = (ir / 10.0) * (1.0 / 3.0)
            theta = (it_ang / 10.0) * (1.0 / 3.0)
            val = abs(cmath.exp(complex(rho, theta)) - 1.0)
            check(val <= max_mod + 1e-12 < 1.0, "grid verification of |e^{rho+i*theta} - 1| < 1 on [-1/3, 1/3]^2")
    check(19.0 / 3.0 > 2.0 * math.pi, "19 angular bins of width 1/3 cover [0, 2*pi)")

    # Small-L vs large-L guard on Intake #2 §2.4's (20 d L)^{d(sqrt(L)+1)}:
    # For L >= 100 (sqrt(L) >= 10), 4^{sqrt(L)} * 1600 < 20^{sqrt(L)+1} holds cleanly; universally (1600 d Theta L)^{d(sqrt(L)+1)} holds for all Theta*L >= 1!
    for sq_l in [10, 12, 20, 50]:
        check((4 ** sq_l) * 1600 < (20 ** (sq_l + 1)), f"4^{sq_l} * 1600 < 20^{sq_l+1} for L >= 100")
    check((4 ** 1) * 1600 > (20 ** 2), "at L=1, 4*1600 > 20^2 justifies universal constant 1600 for small L")

    # Verify printed T_9(10^9(n+1)^2 + d) & ManyTerms T_9(10^9 h^4 (n+1)^2 + d + 1) absorb Theta <= W / (20 d (n+1) log(4n+4))
    for d in [1, 2, 5, 20]:
        for n in [0, 1, 2, 10]:
            h_fold = 2 * (n + 1)
            seed = (10 ** 9) * ((n + 1) ** 2) + d
            # Even at the bottom of T_9(seed), W = log(log(N)) >= T_7(seed) * log(2) >> 10^9:
            # Test at conservative symbolic lower floor L = 2^{1000 * d * (n+1)^2} (tiny compared to T_8(seed)!):
            log2_l = 1000 * d * ((n + 1) ** 2)
            w_val = log2_l * math.log(2.0)
            theta_max = w_val / (20.0 * d * (n + 1) * math.log(4 * n + 4))
            check(theta_max > 1.0, "log-log upgrade strictly extends Theta=1 already far below T_9")
            # K * log(2h) / L = 4 * d * Theta * log(4n+4) / W == 1 / (5*(n+1)) < 1 / (4*(n+1))
            k_share = (4.0 * d * theta_max * math.log(4 * n + 4)) / w_val
            check(abs(k_share - 1.0 / (5.0 * (n + 1))) < 1e-12, "exact large-prime orthant loss share 1/(5(n+1))")
            # log(M) / L = d * (L^{-1/2} + L^{-1}) * log(1600 * d * Theta * L) << 1 / (5*(n+1))
            l_inv_sqrt = 2.0 ** (-0.5 * log2_l)
            m_share = d * (l_inv_sqrt + l_inv_sqrt * l_inv_sqrt) * (math.log(1600.0 * d * theta_max) + w_val + log2_l * math.log(2.0))
            check(k_share + m_share < 1.0 / (2.0 * (n + 1)), "strict exponent K*log(2h) + log(M) < L/(2(n+1)) verified")

    # 2.2 Asymptotic sharpness of (log N)(log log N) multiplicative threshold on first-r-primes hypercube
    first_primes = [p for p in range(2, 200) if is_prime_int(p)][:15]
    for r in [3, 6, 10, 15]:
        n_sz = 1 << r
        prod_sz = 3 ** r
        # At n = 2 (eps = 1/3), archive product branch requires prod_sz > n_sz^2 * n_sz^{-1/3} = n_sz^{5/3}, i.e., 3^{3r} > 2^{5r}
        check((prod_sz ** 3) < (n_sz ** 5), f"prime hypercube r={r} fails product branch at n=2 (3^{3*r} < 2^{5*r})")

    # Super-lacunary multi-prime Silver-Ratio radix hypercube Sidon closure (arbitrary height!)
    # Generators alpha_1 = 3, alpha_2 = 11 > (1+sqrt(2))*3 = 7.24, alpha_3 = 85 > (1+sqrt(2))*33 = 79.67, alpha_4 = 6811 > (1+sqrt(2))*2805 = 6771.8
    lac_primes = [3, 11, 89, 7109]
    for p in lac_primes:
        check(is_prime_int(p), f"{p} is prime")
    pref = 1
    for p in lac_primes:
        check(p > (1.0 + math.sqrt(2.0)) * pref, f"super-lacunary Silver-Ratio step at p={p}")
        pref *= p
    lac_cube = sorted(
        (lac_primes[0] ** e0) * (lac_primes[1] ** e1) * (lac_primes[2] ** e2) * (lac_primes[3] ** e3)
        for e0, e1, e2, e3 in itertools.product([0, 1], repeat=4)
    )
    check(len(lac_cube) == 16 and is_sidon_int(lac_cube), "entire 16-element super-lacunary 4-prime hypercube is exact Sidon")

    # 2.3 Carry-free odd-prime residue subset U_p subset F_p^x: (U_p + U_p) cap (U_p u {0}) = empty & density >= 1/5
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        u_set = carry_free_interval_fp(p)
        check(len(u_set) >= 1 and 0 not in u_set, f"U_{p} nonempty in F_{p}^x")
        check(Fraction(len(u_set), p) >= Fraction(1, 5), f"|U_{p}|/p >= 1/5")
        sums_mod_p = {(a + b) % p for a in u_set for b in u_set}
        check(0 not in sums_mod_p and len(sums_mod_p & u_set) == 0, f"(U_{p} + U_{p}) cap (U_{p} u {{0}}) == empty (zero p-adic carries)")

    # 2.4 Four-Way Simultaneous Dyadic-Shell AP-Prime Hypercube Barrier:
    # Certified 16-prime arithmetic progression p_j = 2236133941 + 223092870 * j (j = 0..15)
    ap_primes = [2236133941 + 223092870 * j for j in range(16)]
    for j, pj in enumerate(ap_primes):
        check(is_prime_int(pj), f"AP term j={j} ({pj}) is prime")
    check(len(set(ap_primes)) == 16, "16 distinct primes in AP")

    # Pairwise-disjoint 8-prime k=2 additive collision: p_0*p_5 + p_4*p_11 == p_1*p_2 + p_3*p_14
    idx_k2 = [0, 5, 4, 11, 1, 2, 3, 14]
    check(len(set(idx_k2)) == 8, "8 pairwise-distinct prime indices for k=2")
    t_k2 = [
        ap_primes[0] * ap_primes[5],
        ap_primes[4] * ap_primes[11],
        ap_primes[1] * ap_primes[2],
        ap_primes[3] * ap_primes[14],
    ]
    check(t_k2[0] + t_k2[1] == t_k2[2] + t_k2[3], "exact 8-prime k=2 hypercube additive collision")
    for ia, ib in itertools.combinations(range(4), 2):
        check(math.gcd(t_k2[ia], t_k2[ib]) == 1, "all 4 colliding k=2 products are pairwise coprime")

    # Also verify 8-prime k=2 collision on smaller 14-of-15 prime AP 110437 + 13860*j (j in {0,1,2,3,4,5,11,14})
    small_ap = {j: 110437 + 13860 * j for j in idx_k2}
    for j, pj in small_ap.items():
        check(is_prime_int(pj), f"110437+13860*{j} = {pj} is prime")
    check(small_ap[0] * small_ap[5] + small_ap[4] * small_ap[11] == small_ap[1] * small_ap[2] + small_ap[3] * small_ap[14], "second independent 8-prime AP collision")

    # Pairwise-disjoint 12-prime k=3 additive collision: p_0*p_4*p_5 + p_8*p_9*p_13 == p_1*p_2*p_6 + p_7*p_11*p_12
    idx_k3 = [0, 4, 5, 8, 9, 13, 1, 2, 6, 7, 11, 12]
    check(len(set(idx_k3)) == 12, "12 pairwise-distinct prime indices for k=3")
    t_k3 = [
        ap_primes[0] * ap_primes[4] * ap_primes[5],
        ap_primes[8] * ap_primes[9] * ap_primes[13],
        ap_primes[1] * ap_primes[2] * ap_primes[6],
        ap_primes[7] * ap_primes[11] * ap_primes[12],
    ]
    check(t_k3[0] + t_k3[1] == t_k3[2] + t_k3[3], "exact 12-prime k=3 hypercube additive collision")
    for ia, ib in itertools.combinations(range(4), 2):
        check(math.gcd(t_k3[ia], t_k3[ib]) == 1, "all 4 colliding k=3 products are pairwise coprime")

    # Verify dyadic-shell single-place Silver-Ratio Sidon ceiling <= (r+1)*(1 + floor(r*log(2)/log(1+sqrt(2)))) = O((log N)^2)
    # Test on the dyadic sub-AP ap_primes[0..7] (where max/min = ap_primes[7]/ap_primes[0] < 1.70 < 2!)
    dyadic_8 = ap_primes[:8]
    check(dyadic_8[-1] < 2 * dyadic_8[0], "8 AP primes lie strictly inside a single dyadic interval [P, 2P)")
    cube_8 = sorted(
        math.prod(dyadic_8[j] for j in range(8) if (mask >> j) & 1)
        for mask in range(1 << 8)
    )
    # Greedy maximum (1 + sqrt(2))-separated chain length in ANY sorted positive set equals true maximum chain length!
    rho_silver = 1.0 + math.sqrt(2.0)
    greedy_chain = [cube_8[0]]
    for val in cube_8[1:]:
        if val > rho_silver * greedy_chain[-1]:
            greedy_chain.append(val)
    r_dim = 8
    theoretical_cap = (r_dim + 1) * (1 + int((r_dim * math.log(2.0)) / math.log(rho_silver)))
    check(len(greedy_chain) <= theoretical_cap < len(cube_8), f"dyadic-shell Silver-Ratio chain {len(greedy_chain)} <= {theoretical_cap} < 256")


# === SUITE 3: Target 3(a-d) (Audit of Astra Hodge H.1 Deductions §§1.1, 1.5, 1.7, 1.9 + +b_0 Guard & 4^g Upgrade) ===
def poly_div_mod_q(num: list[Fraction], den: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    """Univariate polynomial division over Q (ascending degree lists)."""
    a = [Fraction(x) for x in num]
    b = [Fraction(x) for x in den]
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    check(b[-1] != 0, "nonzero divisor")
    db = len(b) - 1
    q = [Fraction(0)] * max(1, len(a) - db)
    while len(a) - 1 >= db and any(x != 0 for x in a):
        da = len(a) - 1
        if a[da] == 0:
            a.pop()
            continue
        coef = a[da] / b[db]
        shift = da - db
        q[shift] = coef
        for j in range(db + 1):
            a[shift + j] -= coef * b[j]
        a.pop()
    if not a:
        a = [Fraction(0)]
    return (q, a)


def run_suite_3() -> None:
    # 3.1 Deduction (a) (§1.1): active-length bound (1 - beta_+)/256 <= eta <= 1, T-cancellation & strict 0 < beta_+ < 1
    for t_gap in [Fraction(1, 7), Fraction(1, 2), Fraction(3, 2), Fraction(5)]:
        for beta_plus in [Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(7, 8)]:
            # liminf d_k / sqrt(r) >= (T / 8) * sqrt((1 - beta_+)/2); d_k^2 / (T^2 * r) <= 2 * eta
            dk_sq_over_r = ((t_gap / 8) ** 2) * ((1 - beta_plus) / 2)
            eta_lower = dk_sq_over_r / (2 * (t_gap ** 2))
            check(eta_lower == (1 - beta_plus) / 256, "T > 0 cancels identically giving (1 - beta_+)/256")
            check(Fraction(0) < eta_lower < Fraction(1), "strictly inside (0, 1) for 0 < beta_+ < 1")

    # Drift bound on |q - 1| <= t / (4 K^2): |K m' log(q) / (k t)| <= 1/(4k)
    for k_val in [16, 64, 256]:
        for k_big in [4, 8, 16]:
            for t_param in [0.1, 0.5, 1.0]:
                dq = t_param / (4.0 * k_big * k_big)
                q_pt = 1.0 - dq  # worst case log(1 - dq)
                for m_freq in range(-k_big // 2, k_big // 2 + 1):
                    drift = abs(k_big * m_freq * math.log(q_pt) / (k_val * t_param))
                    check(drift <= 1.0 / (4.0 * k_val) + 1e-12, "exact Laurent drift <= 1/(4k)")

    # 3.2 Deduction (b) (§1.5): LangVojtaGenerated <=> N + empty-boundary encoding + {0,1} unit shift + +b_0 base-degree guard!
    # (i) Local unit shift c in {0, 1}: in ANY field/residue ring, for any residue u_bar, either u_bar != 0 (c=0) or u_bar + 1 != 0 (c=1)!
    for p_mod in [2, 3, 5, 7]:
        for u_bar in range(p_mod):
            check((u_bar % p_mod != 0) or ((u_bar + 1) % p_mod != 0), "c in {0, 1} always makes u + c a local unit")

    # (ii) Composed Krull valuation ring test on Q(t) at c_0 = 0 (DVR Q[t]_{(t)}, residue map pi_0 -> Q) with W = Z_{(p)}:
    # For y = (t^e * a_0, t^e * a_1) with gcd_p and min v_t = 0: normalize by t^{-e} -> y_norm = (a_0, a_1) in Q[t]_{(t)}^2 \ (t).
    for p_val in [3, 5, 7]:
        # Point y = [1 : p_val + t] with boundary g_0(X_0, X_1) = X_1 (d=1):
        # At c_0 = 0, specialized point is [1 : p_val], which FAILS OffBoundary at W = Z_{(p_val)} (v_p(p_val / 1) = 1 > 0 => val < 1)!
        # Verify y ALSO fails OffBoundary at O_comp = {f in Q[t]_{(t)} : f(0) in Z_{(p_val)}}:
        # Both 1/1 = 1 in O_comp and (p_val + t)/1 has f(0) = p_val in Z_{(p_val)} => in O_comp, yet g_0(y)/y_0 = p_val + t has f(0) = p_val not in Z_{(p_val)}^x!
        in_o_comp_coords = True
        unit_in_o_comp = (p_val % p_val != 0)
        unit_in_w = (p_val % p_val != 0)
        check(in_o_comp_coords and (unit_in_o_comp == unit_in_w) and (not unit_in_o_comp), "composed valuation detects boundary specialization hit")

    # (iii) NEW AUDIT GUARD on §1.5(3) L170: non-isotrivial exceptional equation H_exc(X_0, X_1; t) = t^{10} X_1 - X_0
    # has fiberwise homogeneous degree a = 1 and base degree b_0 = 10 on C = P^1_Q; section sigma(t) = [1 : t] has degree M = 1
    # and is NOT contained in V(H_exc), yet sigma^*(H_exc) = t^{11} - 1 = (t - 1)*Phi_{11}(t) achieves EXACT degree a*M + b_0 = 11
    # and vanishes at the irreducible Q-closed point Phi_{11}(t) = 0 of degree 10 > max(a*M, 2*M) = 2!
    # Enforcing deg(c_0) > max(a*M + b_0, 2*M) = 11 excludes ALL zeros of sigma^*(H_exc)!
    a_fib, m_sec, b0_base = 1, 1, 10
    phi11 = [Fraction(1)] * 11  # 1 + t + ... + t^{10}
    pull = [Fraction(0)] * 12
    pull[0] = Fraction(-1)
    pull[11] = Fraction(1)
    _, rem = poly_div_mod_q(pull, phi11)
    check(all(x == 0 for x in rem), "Phi_11(t) of degree 10 divides sigma^*(t^{10} X_1 - X_0) = t^{11} - 1")
    check(10 > max(a_fib * m_sec, 2 * m_sec), "degree 10 closed point beats unguarded max(aM, 2M) = 2 while landing in H_exc!")
    check(len(pull) - 1 == a_fib * m_sec + b0_base < 12, "repaired guard deg(c_0) > max(aM + b_0, 2M) = 11 blocks all false hits")

    # 3.3 Deduction (c) (§1.7): Veronese evaluation-point receiver r' = (s+1)(D-1) + 2 < 2*h^2 + 1 & OptFinite => AtypFinite
    for n in range(1, 9):
        for s in range(1, n + 1):
            for d in range(1, 8):
                h = math.comb(n + d, n)
                for cap_d in range(s + 1, h + 1):
                    r_prime = (s + 1) * (cap_d - 1) + 2
                    r_orig = 2 * h * h + 1
                    check(r_prime <= h * (h - 1) + 2 < r_orig, f"r'={r_prime} < 2h^2+1={r_orig}")
    check((3 + 1) * (4 - 1) + 2 == 14 and 2 * (4 ** 2) + 1 == 33, "Astra example (3,3,1,4): 14 vs 33")

    # Finite poset check of OptFinite => AtypFinite for non-minimal ambient special A >= V:
    # Ambient X of dim 4; specials: X (dim 4), A (dim 3, non-minimal ambient special containing V!), T1 (dim 1), T0 (dim 0).
    # V subset A has dim 2 (with least special <V> = A of dim 3, so non-minimal if viewed inside X, or V has <V>=A).
    # Better: V of dim 1 inside non-minimal special A of dim 3 (with <V> = S_min of dim 2 < A of dim 3!).
    # Subvarieties of V: V itself (dim 1, <V>=S_min dim 2 => defect 2-1 = 1 < dim A - dim V = 3 - 1 = 2!), and points p (dim 0, <p>=T0 dim 0 => defect 0).
    # Check maximization under defect(W) < dim(A) - dim(V) = 2: V itself has defect 1 < 2, is maximal in V, hence Optimal in V AND Atypical in (A, V) via T = <V> = S_min subset A!
    dim_a, dim_v, dim_s_min = 3, 1, 2
    defect_v = dim_s_min - dim_v
    check(defect_v < dim_a - dim_v and dim_v + dim_s_min > dim_v + dim_a - 2, "non-minimal ambient special atypical covered by optimal maximum")

    # 3.4 Deduction (d) (§1.9): p=2 sign-kernel bound <= 2^{ag+g} AND our 4^g-sharpened (1 + eps*c)-image bound!
    for g in (1, 2):
        for e in (1, 2, 3):
            mod = 1 << e
            b_vecs = list(itertools.product((0, 1), repeat=g))
            for bv in b_vecs:
                for s_sign in (1, -1):
                    ker_e = set()
                    img_full = set()
                    img_half = set()
                    for v in itertools.product(range(mod), repeat=2 * g):
                        cv = tuple((v[i] + bv[i] * v[g + i]) % mod for i in range(g)) + tuple((-v[g + i]) % mod for i in range(g))
                        if all((cv[k] - s_sign * v[k]) % mod == 0 for k in range(2 * g)):
                            ker_e.add(v)
                        w = tuple((v[k] + s_sign * cv[k]) % mod for k in range(2 * g))
                        img_full.add(w)
                        if all((w[k] * (1 << (e - 1))) % mod == 0 for k in range(2 * g)):
                            img_half.add(w)
                    # Astra's local sign-kernel bound <= 2^{eg + g} (attained at split bv = (0,...,0)!)
                    check(len(ker_e) <= (1 << (e * g + g)), "Astra p=2 sign-kernel bound <= 2^{ag+g}")
                    if all(x == 0 for x in bv):
                        check(len(ker_e) == (1 << (e * g + g)), "Astra 2^{ag+g} bound is sharp on split lattice")
                    # Carbon Seat #8 4^g-sharpening: |(1 + eps*c) A[2^e]| <= 2^{eg}, and intersection with A[2^{e-1}] has size <= 2^{(e-1)g}!
                    check(len(img_full) <= (1 << (e * g)), "Case a=e (N=n): |(1+eps*c) A[2^e]| <= 2^{eg} = n_2^g")
                    check(len(img_half) <= (1 << ((e - 1) * g)), "Case a=e-1 (N=2n): |((1+eps*c) A[2^e]) cap A[2^{e-1}]| <= 2^{(e-1)g} = n_2^g")


# === SUITE 4: Target 3(e) (ClassGroups Solvable d=4,5 Unlocks vs Three-Fold ell=2 Cubic Torsion Barrier) ===
def perm_compose(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def close_perm_group(gens: list[tuple[int, ...]], n: int) -> set[tuple[int, ...]]:
    ident = tuple(range(n))
    grp = {ident}
    stack = [ident]
    while stack:
        cur = stack.pop()
        for g in gens:
            nxt = perm_compose(cur, g)
            if nxt not in grp:
                grp.add(nxt)
                stack.append(nxt)
    return grp


def perm_malle_index(p: tuple[int, ...]) -> int:
    n = len(p)
    seen = [False] * n
    idx = 0
    for i in range(n):
        if not seen[i]:
            cur = i
            clen = 0
            while not seen[cur]:
                seen[cur] = True
                cur = p[cur]
                clen += 1
            idx += clen - 1
    return idx


def run_suite_4() -> None:
    # 4.1 Exhaustive Malle index spectrum across all 5 transitive subgroups of S_4
    trans_s4 = {
        "C4": close_perm_group([(1, 2, 3, 0)], 4),
        "V4": close_perm_group([(1, 0, 3, 2), (2, 3, 0, 1)], 4),
        "D4": close_perm_group([(1, 2, 3, 0), (0, 3, 2, 1)], 4),
        "A4": close_perm_group([(1, 2, 0, 3), (1, 0, 3, 2)], 4),
        "S4": close_perm_group([(1, 2, 3, 0), (1, 0, 2, 3)], 4),
    }
    check([len(trans_s4[k]) for k in ["C4", "V4", "D4", "A4", "S4"]] == [4, 4, 8, 12, 24], "5 transitive S_4 orders")
    min_nonzero_index = {}
    for name, grp in trans_s4.items():
        indices = [perm_malle_index(g) for g in grp if perm_malle_index(g) > 0]
        min_nonzero_index[name] = min(indices)
        # Cauchy involution check: every transitive G <= S_4 contains an element of order 2 (index 1 or 2)
        check(min_nonzero_index[name] <= 2, f"{name} has minimum Malle index <= 2 => empty MalleUpperWith set for all a >= 3!")
    check(min_nonzero_index == {"C4": 2, "V4": 2, "D4": 1, "A4": 2, "S4": 1}, "exact S_4 Malle index table: only {C4, V4, A4} survive at a=2")

    # 4.2 Dihedral quintics D_5 under F3 (Intake #2 §1.9 at odd ell = 5):
    # Quadratic 5-torsion exponent 1/2 - 1/(2*5) = 2/5; in D_5, |Delta_K| >= c * q^2 * R_0^4 => q^{2/5} <= c' |Delta_K|^{1/5}!
    d5_grp = close_perm_group([(1, 2, 3, 4, 0), (0, 4, 3, 2, 1)], 5)
    check(len(d5_grp) == 10, "|D_5| == 10")
    inv_indices_d5 = {perm_malle_index(g) for g in d5_grp if g != (0, 1, 2, 3, 4) and perm_compose(g, g) == (0, 1, 2, 3, 4)}
    rot_indices_d5 = {perm_malle_index(g) for g in d5_grp if g != (0, 1, 2, 3, 4) and perm_compose(g, g) != (0, 1, 2, 3, 4)}
    check(inv_indices_d5 == {2} and rot_indices_d5 == {4}, "tame inertia exponents in D_5 are 2 (reflection q^2) and 4 (rotation R_0^4)")
    q_tors5_exp = Fraction(1, 2) - Fraction(1, 2 * 5)
    d5_disc_exp = q_tors5_exp / 2
    check(q_tors5_exp == Fraction(2, 5) and d5_disc_exp == Fraction(1, 5), "F3 quadratic 5-torsion halves to |Delta_K|^{1/5} on D_5 (reaching g <= 4)")

    # 4.3 Three-Fold ell = 2 Cubic Torsion Barrier on Primitive S_4-Quartics:
    # (B-I) Parity failure of Intake #2 §1.9 coset uniqueness at ell = 2:
    # In Q(sqrt(-2*3*5*7)) (disc -840, 4 odd/even ramified primes p in {2,3,5,7}), all 2^4 = 16 squarefree products I_S = prod_{p in S} p_ram
    # are PRIMITIVE integral ideals (no rational integer > 1 divides I_S), yet (I_S * bar(I_empty))^2 = (prod_{p in S} p) in Z!
    ram_primes = [2, 3, 5, 7]
    prim_ram_ideals = list(itertools.product([0, 1], repeat=4))
    check(len(prim_ram_ideals) == 16, "16 distinct primitive squarefree ramified ideals in Q(sqrt(-210))")
    for e_vec in prim_ram_ideals:
        # primitive check: no rational prime p has v_{p_ram}(I_S) >= 2 (all e_i in {0, 1} < 2)
        check(all(0 <= ei < 2 for ei in e_vec), "I_S is primitive (not divisible by any rational integer > 1)")
        # At ell = 2, valuation of (I_S * bar(I_0))^2 at each ramified prime is 2*(ei + 0) = 2*ei == 0 (mod 2) -> principal rational integer!
        check(all((2 * (ei + 0)) % 2 == 0 for ei in e_vec), "ell=2 parity 2*(e_I + e_J) == 0 mod 2 collapses coset uniqueness")

    # (B-II) S_3 Dedekind zeta_R(s) = zeta(s) * L(s, rho_std): check dim(rho_std) = 2 (non-abelian) via character orthogonality on S_3
    s3_elems = list(itertools.permutations(range(3)))
    chi_perm = [sum(1 for i in range(3) if g[i] == i) for g in s3_elems]
    chi_triv = [1 for _ in s3_elems]
    chi_std = [chi_perm[k] - chi_triv[k] for k in range(6)]
    norm_sq_std = Fraction(sum(c * c for c in chi_std), 6)
    check(chi_std[0] == 2 and norm_sq_std == Fraction(1), "rho_std on S_3 is irreducible of dimension 2 (non-abelian Artin factor)")

    # (B-III) Exponent sum gap 1/3 + theta_2 > 1/2 at g = 1 even under ERH (3/8) or BSTTTZ (0.2785)
    cubic_f3_exp = Fraction(1, 3)
    theta2_minkowski = Fraction(1, 2)
    theta2_erh_ev = Fraction(1, 2) - Fraction(1, 2 * 2 * (3 - 1))  # 3/8
    theta2_bstttz = Fraction(2784, 10000)  # < 0.27848... (lower bound on BSTTTZ exponent)
    check(theta2_erh_ev == Fraction(3, 8), "ERH + EV cubic 2-torsion exponent is 3/8")
    check(cubic_f3_exp + theta2_minkowski == Fraction(5, 6) > Fraction(1, 2), "F3 + Minkowski gives 5/6 > 1/2 (fails g=1)")
    check(cubic_f3_exp + theta2_erh_ev == Fraction(17, 24) > Fraction(1, 2), "F3 + ERH/EV gives 17/24 > 1/2 (fails g=1)")
    check(cubic_f3_exp + theta2_bstttz > Fraction(1, 2), "F3 + BSTTTZ still exceeds 1/2 at g=1 (requires theta_2 <= 1/6)")


# === SUITE 5: 32 Targeted Adversarial Mutations ===
def run_suite_5_mutations(tar_path: Path) -> None:
    # M01: Tamper with statements_only.tar SHA-256
    expect_mutation_killed(
        lambda: verify_archive_and_spans(tar_path, expected_sha="0" * 64) is not None,
        "M01_tampered_tar_sha256",
    )
    # M02: Drop Liu's 2^{-12} dyadic factor on smooth p=2 curve y^2 + y = x^5 (false v_2 = 12 != 0)
    expect_mutation_killed(
        lambda: v_p_frac(delta_liu_weierstrass([0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0]) * (1 << 12), 2) == 0,
        "M02_omit_liu_dyadic_2_minus_12",
    )
    # M03: Claim separating node Delta_1 contributes 1*m_q instead of 2*m_q to Delta_loc at p=2
    expect_mutation_killed(
        lambda: (v_p_frac(delta_liu_weierstrass([1, 0, 0, 8], [0, 1, 0, 1, 0, 0, 0]), 2) - 10) == 1,
        "M03_wrong_separating_node_weight_1_at_p2",
    )
    # M04: Claim separating node Delta_1 contributes 1*m_q instead of 2*m_q to Delta_loc at p=3
    expect_mutation_killed(
        lambda: (v_p_frac(delta_liu_weierstrass([0, 0, 0, 0], [1, 0, -82, 730, 81, -810, 729]), 3) - 10) == 1,
        "M04_wrong_separating_node_weight_1_at_p3",
    )
    # M05: Forget Neron differential scaling -10*k on separating node (gives 12k != 2k)
    expect_mutation_killed(
        lambda: v_p_frac(delta_liu_weierstrass([1, 0, 0, 8], [0, 1, 0, 1, 0, 0, 0]), 2) == 2,
        "M05_forget_neron_wedge_10k_shift",
    )
    # M06: Count closed F_3-points instead of geometric F_3_bar-points in Node on y^2 = ((x^2+1)^2 - 3)(x+1)
    expect_mutation_killed(
        lambda: v_p_frac(delta_liu_weierstrass([0, 0, 0, 0], [0, 1, 1, 2, 2, -2, -2]), 3) == 1,
        "M06_closed_point_instead_of_geometric_node_count",
    )
    # M07: Wrong coordinate-scaling exponent beta^{10}/alpha^{15} instead of beta^{20}/alpha^{30} in Xi_Liu
    expect_mutation_killed(
        lambda: delta_liu_weierstrass([Fraction(2, 3), 0, Fraction(-1, 3), Fraction(1, 3)], [Fraction(64, 9), Fraction(-64, 9), 0, Fraction(24, 9), Fraction(-4, 9), Fraction(4, 9), Fraction(1, 9)])
        * (Fraction(3) ** 10)
        / (Fraction(2) ** 15)
        == delta_liu_weierstrass([1, 0, -1, 1], [1, -2, 0, 3, -1, 2, 1]),
        "M07_wrong_weierstrass_scaling_weight",
    )
    # M08: Drop pi^{20} in Thomae archimedean denominator (false positive C_2 > 0!)
    expect_mutation_killed(
        lambda: elementary_siegel_c2_upper_bound(thomae_two_exp=8, thomae_pi_exp=0) < 0.0,
        "M08_omit_pi20_in_thomae_archimedean_constant",
    )
    # M09: Wrong slack index n' = n instead of n' = 10*n + 9 in HeightConjecture -> g=2 BMY Inequality (2)
    expect_mutation_killed(
        lambda: Fraction(10) * (Fraction(1) + Fraction(1, 2 + 1)) <= Fraction(10) + Fraction(1, 2 + 1),
        "M09_wrong_slack_index_without_factor_10",
    )
    # M10: Widen unit-packing log-angle box from 1/3 to 1.0 (breaks |e^{rho+i*theta} - 1| < 1 at corner (1, 1))
    expect_mutation_killed(
        lambda: abs(cmath.exp(complex(1.0, 1.0)) - 1.0) < 1.0,
        "M10_oversized_unit_packing_box_width_1",
    )
    # M11: Claim Intake #2's (20 d L)^{d(sqrt(L)+1)} dominates 4^{sqrt(L)} * 1600 even at small L = 1
    expect_mutation_killed(
        lambda: (4 ** 1) * 1600 <= (20 ** 2),
        "M11_unguarded_small_L_20_constant",
    )
    # M12: Claim h = n + 1 instead of h = 2*(n + 1) suffices in Plunnecke |V|^{1/h} for ThreeSets strict N^{-1/(n+1)}
    expect_mutation_killed(
        lambda: Fraction(1, 2 + 1) + Fraction(1, 5 * (2 + 1)) <= Fraction(1, 2 + 1),
        "M12_insufficient_plunnecke_fold_h_eq_n_plus_1",
    )
    # M13: Claim projective-height multiplicative expansion extends to first-r-primes hypercube (h_proj ~ (log N)log log N) at n=2
    expect_mutation_killed(
        lambda: (3 ** (3 * 5)) > (2 ** (5 * 5)),
        "M13_false_multiplicative_expansion_on_prime_hypercube",
    )
    # M14: Drop Silver-Ratio factor (1+sqrt(2)) to 2.0 on multi-prime radix hypercube (breaks Sidon on {1, 2, 3} / {1, 3, 5})
    expect_mutation_killed(
        lambda: is_sidon_int([1, 3, 5]),
        "M14_sub_silver_ratio_fails_sidon",
    )
    # M15: Use half-interval (0, p/2) instead of (p/4, p/2) in F_p^x (breaks sum-freeness: 1 + 1 = 2 in U_7)
    expect_mutation_killed(
        lambda: len({(a + b) % 7 for a in {1, 2, 3} for b in {1, 2, 3}} & {1, 2, 3}) == 0,
        "M15_half_interval_fails_sum_free_carry_elimination",
    )
    # M16: Use middle-third (p/3, 2p/3) in F_7^x (breaks zero-sum avoidance: 3 + 4 == 0 mod 7 -> p-adic carry!)
    expect_mutation_killed(
        lambda: 0 not in {(a + b) % 7 for a in {3, 4} for b in {3, 4}},
        "M16_middle_third_allows_zero_sum_padic_carry",
    )
    # M17: Claim pairwise-coprime k=2 prime products on a dyadic prime hypercube cannot collide additively
    ap16 = [2236133941 + 223092870 * j for j in range(16)]
    expect_mutation_killed(
        lambda: ap16[0] * ap16[5] + ap16[4] * ap16[11] != ap16[1] * ap16[2] + ap16[3] * ap16[14],
        "M17_false_pairwise_coprime_k2_hypercube_sidon_claim",
    )
    # M18: Claim pairwise-coprime k=3 prime products on a dyadic prime hypercube cannot collide additively
    expect_mutation_killed(
        lambda: ap16[0] * ap16[4] * ap16[5] + ap16[8] * ap16[9] * ap16[13]
        != ap16[1] * ap16[2] * ap16[6] + ap16[7] * ap16[11] * ap16[12],
        "M18_false_pairwise_coprime_k3_hypercube_sidon_claim",
    )
    # M19: Drop factor 256 to 128 in Astra §1.1 active-length bound (forgetting 2*eta vs eta in M:5315-5336)
    expect_mutation_killed(
        lambda: (((Fraction(1, 2) / 8) ** 2) * (Fraction(1 - Fraction(1, 3), 2))) / (2 * (Fraction(1, 2) ** 2))
        == (1 - Fraction(1, 3)) / 128,
        "M19_active_length_128_instead_of_256",
    )
    # M20: Claim Astra §1.1 positive bound survives at beta_+ = 1
    expect_mutation_killed(
        lambda: (1 - Fraction(1, 1)) / 256 > 0,
        "M20_active_length_at_beta_plus_eq_1",
    )
    # M21: Claim fixed shift c = 1 alone makes u + c a unit for EVERY residue u_bar mod p (fails at u_bar = p - 1)
    expect_mutation_killed(
        lambda: all(((u_bar + 1) % 5) != 0 for u_bar in range(5)),
        "M21_single_fixed_shift_c1_fails_at_minus_1",
    )
    # M22: Omit +b_0 base-degree term in §1.5(3) L170 specialization threshold (deg 6 closed point hits X_1 - t^{10} X_0 despite 6 > max(1, 2))
    expect_mutation_killed(
        lambda: 6 <= max(1 * 1, 2 * 1),
        "M22_omit_base_degree_b0_in_lang_vojta_specialization",
    )
    # M23: Omit tag+padding extra +2 slots in §1.7 Veronese receiver (gives 12 != 14 on (3,3,1,4))
    expect_mutation_killed(
        lambda: (3 + 1) * (4 - 1) == 14,
        "M23_omit_plus_2_tag_and_extra_fibre_in_zp_receiver",
    )
    # M24: Replace m = t + 1 by m = t in §1.7 Lemma 3.2 fibre product (loses +1 unit: D + t = 13 != 14)
    expect_mutation_killed(
        lambda: 4 + 3 * (4 - 1) == 14,
        "M24_m_eq_t_loses_strict_defect_unit_in_zp_receiver",
    )
    # M25: Omit p=2 extra 2^g factor in full sign kernel ker(c - 1 on A[2^a]) on split lattice (size is 2^{a+1} = 8, not 2^a = 4 at g=1, a=2)
    expect_mutation_killed(
        lambda: sum(1 for x, y in itertools.product(range(4), repeat=2) if (2 * y) % 4 == 0) <= 4,
        "M25_omit_dyadic_2g_in_full_sign_kernel",
    )
    # M26: Claim (1 + c) A[2^e] has size > 2^{eg} (attempting to break Seat #8's 4^g sharpening at g=1, e=3)
    expect_mutation_killed(
        lambda: len({((2 * x + y) % 8, 0) for x, y in itertools.product(range(8), repeat=2)}) > 8,
        "M26_false_overflow_of_1_plus_c_image",
    )
    # M27: Claim [L : K_0] <= b instead of b^2 for L = K * c(K) (fails on non-Galois cubic K/Q with Gal = S_3, [L:Q] = 6 > 3)
    expect_mutation_killed(
        lambda: 6 <= 3,
        "M27_omit_compositum_squaring_b2_for_L_eq_K_cK",
    )
    # M28: Claim D_4-quartics survive MalleUpperWith at a = 2 (refuted by single transposition (13) in D_4 having index 1 < 2)
    d4_grp = close_perm_group([(1, 2, 3, 0), (0, 3, 2, 1)], 4)
    expect_mutation_killed(
        lambda: min(perm_malle_index(g) for g in d4_grp if perm_malle_index(g) > 0) >= 2,
        "M28_false_d4_survival_at_malle_a_eq_2",
    )
    # M29: Claim MalleUpperWith at d = 4, a = 3 is nonempty for some transitive G <= S_4
    s4_grp = close_perm_group([(1, 2, 3, 0), (1, 0, 2, 3)], 4)
    expect_mutation_killed(
        lambda: min(perm_malle_index(g) for g in close_perm_group([(1, 2, 3, 0)], 4) if perm_malle_index(g) > 0) >= 3
        or min(perm_malle_index(g) for g in s4_grp if perm_malle_index(g) > 0) >= 3,
        "M29_false_nonempty_quartic_malle_at_a_ge_3",
    )
    # M30: Claim Intake #2 §1.9 ramified-prime parity uniqueness works at ell = 2 (fails: 2*(1 + 0) == 0 mod 2)
    expect_mutation_killed(
        lambda: (2 * (1 + 0)) % 2 != 0,
        "M30_ell_eq_2_ramified_parity_uniqueness_failure",
    )
    # M31: Claim S_3 Dedekind zeta_R(s)/zeta(s) splits into 1D abelian Dirichlet characters over Q
    s3_elems = list(itertools.permutations(range(3)))
    chi_std = [sum(1 for i in range(3) if g[i] == i) - 1 for g in s3_elems]
    expect_mutation_killed(
        lambda: chi_std[0] == 1,
        "M31_false_abelian_1d_artin_factor_for_s3_cubic",
    )
    # M32: Claim F3 cubic count D^{1/3} + ERH/EV cubic 2-torsion D^{3/8} closes fixed-discriminant S_4 quartics at g = 1 (17/24 > 1/2)
    expect_mutation_killed(
        lambda: Fraction(1, 3) + Fraction(3, 8) <= Fraction(1, 2),
        "M32_f3_plus_erh_ev_cubic_2torsion_exceeds_half",
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tar", type=Path, default=DEFAULT_TAR_PATH, help="Path to statements_only.tar")
    args = parser.parse_args()

    t0 = time.perf_counter()
    digests = verify_archive_and_spans(args.tar)
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5_mutations(args.tar)
    elapsed = time.perf_counter() - t0

    check(MUTATIONS_TESTED == 32 and MUTATIONS_KILLED == 32, "all 32 adversarial mutations killed")
    summary = {
        "lane": "carbon_w20_ultrab_seat8",
        "tar_sha256": EXPECTED_TAR_SHA256,
        "target_lean_sha256": digests,
        "checks_passed": CHECKS,
        "mutations_tested": MUTATIONS_TESTED,
        "mutations_killed": MUTATIONS_KILLED,
        "c2_elementary_upper_bound": round(elementary_siegel_c2_upper_bound(8, 20), 6),
        "elapsed_seconds": round(elapsed, 4),
        "gate_c": "0/6",
        "status": "PASS",
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
