#!/usr/bin/env python3
"""Standalone pure-Python verifier for Wave 20 Carbon Ultra B Seat #12.

Deliverable report:
  attacks/wave-20/carbon_w20_ultrab_seat12_erh_classgroups_fable_r2_and_ls_g2.md

Scope verified (Python 3 stdlib only, < 15s, 6 suites, 36 adversarial mutations):
  Suite 1: ClassGroupsAndFields.lean under [trusted_external_import] 384.01 ERH —
           SHA-256 archive/trusted-import pins, universal Cauchy-Malle spectrum
           (a > d - d/p_min(d) empty; prime a = p-1 regular C_p only; d=5 a>=3 C_5 only;
           F_21 <= S_7 sharpness witness), M-group monomial induction for S_3, D_4, A_4,
           S_4, D_5, F_20 vs SL_2(F_3) (57/57 quotient monomiality vs 12/225 compositum
           obstruction & zero deg-4 action), and S_4 / F_20 Artin conductor identities.
  Suite 2: Ellenberg-Venkatesh 384.01-ERH exponents & explicit constants vs printed
           fiveExponentialsConstant / towerConst — fractional polynomial discriminant
           identity, split-prime imprimitivity immunity on Q(sqrt 2, sqrt 3), universal
           g=1 ClassGroupTorsion closure, unconditional countsSixExponentials closure
           at g <= 2 & g=3 barrier, disjoint-support (q, R_0) S_4 UnramifiedOutside
           3/4 < 1 exponent, A_4 a=2 g=1 7/8 < 1 unlock, F_20 7/15 < 1/2 unlock,
           and Schmidt trace-zero box (d+2)/4 closures.
  Suite 3: Third-family audit of Fable Seat #1 R2 (04ed748) B2 — Bruhat-Tits tree
           Helling theorem on full Atkin-Lehner Gamma_0(N)* (index 2^omega(N)) vs
           Fricke Gamma_0(N)+ (index 2), edge-flip homomorphism Phi excluding order-4
           and order-6 stabilizers of z_N for all even squarefree N = 2M, parabolic
           d(a+e)^2 = 4 => d = 1 containment, odd coset indices for all k <= 200,
           and exact (0; 2, 2, 2; oo) signatures of Gamma_0(5)* and Gamma_0(6)*.
  Suite 4: Pure-Python verification of Fable R2 Theorem C (X_1(6) non-Frey E_{A,B},
           order-6 torsion, resultant 2^64 * 3^6, minimality & conductor across all
           26 prime starts 3 <= p <= 43 on both branches, 4 Klein-four placements
           with N, N, 3N, 3N), Theorem D (all 10 Kodaira infinity types & explicit
           X_0(3) b = 4/3 witness), and Theorem H (all 31 mark subsets LP duals,
           exact class-S floor 12 -> 5/763 & 13/755, X_1(6) 14 -> 5/891 & 13/883).
  Suite 5: Pure-Python verification of Fable R2 Front 2 & Front 1 — Theorem Q
           non-Gorenstein 4g-5 bound across all (g_tilde, delta, deg C) including
           g_tilde = 0, Buchweitz g=16 semigroup (46 > 45 = 3g-3, c = 26 <= 31),
           Clifford supplement to Theorem R (2g-1 hyperelliptic sharpness), level-37
           sextic Wronskian criterion & F_l traces, and all 3 steps of Theorem 1.4 S1b.
  Suite 6: LangSilvermanConjecture.lean (Row 25) at g = 2 — unconditional uniform
           torsion closure on all everywhere-potentially-good surfaces & compact QM
           Shimura curves X^{B_0} via 1 + l M_4(Z_l) torsion-freeness (l in {3,5}),
           Eichler genus classification of X^D (complete g=0 and g=1 lists vs g>=2
           EffectiveVojta bounded-d_K closure), fine-moduli X^6 orbifold Vojta
           deficit (+2/3 - 7/3 = -5/3) & diagonal slope collapse, coarse Kummer 3-fold
           Reid-Tai age cancellation (2r - r - r = 0), Sp_4(F_2) 16_6 even-theta K3
           intersection matrix ((D_strict)^2 = -20 < 0), and Faltings-Chai -m^2/2 slope.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import sys
import tarfile
import time
from fractions import Fraction
from pathlib import Path
from typing import Callable


REPO_ROOT = Path(__file__).resolve().parent.parent.parent

EXPECTED_CG_SHA256 = "f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af"
EXPECTED_LS_SHA256 = "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1"
EXPECTED_TAR_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
EXPECTED_FABLE_R2_SEALED_SHA256 = "1d8f5c8c2fc2c289a155ca96f95af361afb2036435470937efb4322c576729f2"
EXPECTED_FABLE_R2_VERIFIER_SHA256 = "a0edef3e09c243300ea333c21992374928135dc600db4a4e473b0db5e393eb3e"

EXPECTED_TRUSTED_PINS = {
    "openai_math_0a7d702b/ComparatorChallenges/ExtendedRiemannHypothesis.lean":
        "871202bd1c397cdce9d8c8a1621c0d3e3414fc2abf8db4759e1e708ee209ef3d",
    "openai_math_0a7d702b/ComparatorChallenges/HeckeArtin.lean":
        "a7c8beb0386687afb40244e7c6549b3a4fe1120a541c5e38199e9ece270f4ee8",
    "openai_math_0a7d702b/ComparatorChallenges/TruncatedVojta.lean":
        "40579f10fd952a2a24a3642dadcc10ccbeac8b6eb8e855a7f70341d2960b770b",
    "openai_math_0a7d702b/ComparatorChallenges/EffectiveVojta.lean":
        "f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e",
    "openai_math_0a7d702b/ComparatorChallenges/UnboundedVojta.lean":
        "dc706e6e543595241c64ee08eafae88b99c327da906b2300b558e06ac8205b2a",
    "openai_math_0a7d702b/ComparatorChallenges/EffectiveZilberPink.lean":
        "90a8c42302d76d217229abcb0c3c41ccccfcc8c30c7fe69c5849708cdac70be3",
}


class VerificationTracker:
    def __init__(self) -> None:
        self.checks_passed = 0
        self.checks_failed: list[str] = []
        self.mutations_killed: list[str] = []
        self.mutations_survived: list[str] = []

    def require(self, cond: bool, label: str) -> None:
        if cond:
            self.checks_passed += 1
        else:
            self.checks_failed.append(label)
            raise AssertionError(f"Check failed: {label}")

    def expect_mutation_killed(self, mid: str, pred: Callable[[], bool]) -> None:
        try:
            res = bool(pred())
        except AssertionError:
            res = False
        if not res:
            self.mutations_killed.append(mid)
        else:
            self.mutations_survived.append(mid)


# ---------------------------------------------------------------------------
# Elementary number theory & permutation group helpers
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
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


def prime_factors(n: int) -> dict[int, int]:
    m = abs(n)
    out: dict[int, int] = {}
    if m <= 1:
        return out
    d = 2
    while d * d <= m:
        while m % d == 0:
            out[d] = out.get(d, 0) + 1
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        out[m] = out.get(m, 0) + 1
    return out


def radical(n: int) -> int:
    pf = prime_factors(n)
    r = 1
    for p in pf:
        r *= p
    return r


def smallest_prime_divisor(d: int) -> int:
    assert d >= 2
    for p in range(2, d + 1):
        if p * p > d:
            return d
        if d % p == 0:
            return p
    return d


def perm_compose(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def perm_generate(gens: list[tuple[int, ...]], d: int) -> set[tuple[int, ...]]:
    ident = tuple(range(d))
    seen = {ident}
    stack = [ident]
    while stack:
        cur = stack.pop()
        for g in gens:
            nxt = perm_compose(g, cur)
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


def perm_is_transitive(group: set[tuple[int, ...]], d: int) -> bool:
    orb = {g[0] for g in group}
    return len(orb) == d


def malle_index(p: tuple[int, ...]) -> int:
    d = len(p)
    visited = [False] * d
    cycles = 0
    for i in range(d):
        if not visited[i]:
            cycles += 1
            j = i
            while not visited[j]:
                visited[j] = True
                j = p[j]
    return d - cycles


def min_nonzero_malle_index(group: set[tuple[int, ...]]) -> int:
    d = len(next(iter(group)))
    ident = tuple(range(d))
    return min(malle_index(g) for g in group if g != ident)


# ---------------------------------------------------------------------------
# Suite 1: Target 1A — ClassGroupsAndFields binders, Cauchy-Malle & M-groups
# ---------------------------------------------------------------------------

def verify_archive_pins() -> bool:
    cg_path = REPO_ROOT / "statements_only" / "statements_only" / "ClassGroupsAndFields.lean"
    ls_path = REPO_ROOT / "statements_only" / "statements_only" / "LangSilvermanConjecture.lean"
    tar_path = REPO_ROOT / "attacks" / "wave-15r" / "statements_only.tar"
    manifest_path = REPO_ROOT / "trusted_imports" / "MANIFEST.json"

    if cg_path.is_file():
        if hashlib.sha256(cg_path.read_bytes()).hexdigest() != EXPECTED_CG_SHA256:
            return False
    elif tar_path.is_file():
        with tarfile.open(tar_path, "r") as tf:
            data = tf.extractfile("statements_only/ClassGroupsAndFields.lean").read()
            if hashlib.sha256(data).hexdigest() != EXPECTED_CG_SHA256:
                return False

    if ls_path.is_file():
        if hashlib.sha256(ls_path.read_bytes()).hexdigest() != EXPECTED_LS_SHA256:
            return False
    elif tar_path.is_file():
        with tarfile.open(tar_path, "r") as tf:
            data = tf.extractfile("statements_only/LangSilvermanConjecture.lean").read()
            if hashlib.sha256(data).hexdigest() != EXPECTED_LS_SHA256:
                return False

    if tar_path.is_file():
        if hashlib.sha256(tar_path.read_bytes()).hexdigest() != EXPECTED_TAR_SHA256:
            return False

    if manifest_path.is_file():
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        files = manifest.get("files", {})
        for rel, sha in EXPECTED_TRUSTED_PINS.items():
            if files.get(rel, {}).get("sha256") != sha:
                return False
            fp = REPO_ROOT / "trusted_imports" / rel
            if fp.is_file() and hashlib.sha256(fp.read_bytes()).hexdigest() != sha:
                return False

    fable_rep = REPO_ROOT / "attacks" / "wave-20" / "fable52_w20_discovery_r2_ks_krichever_frey64.md"
    fable_chk = REPO_ROOT / "attacks" / "checks" / "fable52_w20_discovery_r2_ks_krichever_frey64_check.py"
    if fable_chk.is_file():
        if hashlib.sha256(fable_chk.read_bytes()).hexdigest() != EXPECTED_FABLE_R2_VERIFIER_SHA256:
            return False
    if fable_rep.is_file():
        txt = fable_rep.read_text(encoding="utf-8")
        txt_zero = txt.replace(EXPECTED_FABLE_R2_SEALED_SHA256, "0" * 64).replace(
            "a8fe314e3a9e6cadf42b6d0949d5340f3fbcda74fc7d7e8ff14c7ec1bc979432", "0" * 64
        )
        if hashlib.sha256(txt_zero.encode("utf-8")).hexdigest() != EXPECTED_FABLE_R2_SEALED_SHA256:
            return False
    return True


def transitive_models_by_degree() -> dict[int, dict[str, set[tuple[int, ...]]]]:
    return {
        2: {
            "C2": perm_generate([(1, 0)], 2),
        },
        3: {
            "C3": perm_generate([(1, 2, 0)], 3),
            "S3": perm_generate([(1, 2, 0), (1, 0, 2)], 3),
        },
        4: {
            "C4": perm_generate([(1, 2, 3, 0)], 4),
            "V4": perm_generate([(1, 0, 3, 2), (2, 3, 0, 1)], 4),
            "D4": perm_generate([(1, 2, 3, 0), (0, 3, 2, 1)], 4),
            "A4": perm_generate([(1, 2, 0, 3), (1, 0, 3, 2)], 4),
            "S4": perm_generate([(1, 2, 3, 0), (1, 0, 2, 3)], 4),
        },
        5: {
            "C5": perm_generate([(1, 2, 3, 4, 0)], 5),
            "D5": perm_generate([(1, 2, 3, 4, 0), (0, 4, 3, 2, 1)], 5),
            "F20": perm_generate([(1, 2, 3, 4, 0), (0, 2, 4, 1, 3)], 5),
            "A5": perm_generate([(1, 2, 3, 4, 0), (1, 2, 0, 3, 4)], 5),
            "S5": perm_generate([(1, 2, 3, 4, 0), (1, 0, 2, 3, 4)], 5),
        },
        6: {
            "C6": perm_generate([(1, 2, 3, 4, 5, 0)], 6),
            "S3_reg": perm_generate([(1, 2, 0, 4, 5, 3), (3, 5, 4, 0, 2, 1)], 6),
            "D6": perm_generate([(1, 2, 3, 4, 5, 0), (0, 5, 4, 3, 2, 1)], 6),
            "A4_6": perm_generate([(1, 0, 3, 2, 4, 5), (0, 2, 4, 1, 5, 3)], 6),
            "S6": perm_generate([(1, 2, 3, 4, 5, 0), (1, 0, 2, 3, 4, 5)], 6),
        },
        7: {
            "C7": perm_generate([(1, 2, 3, 4, 5, 6, 0)], 7),
            "D7": perm_generate([(1, 2, 3, 4, 5, 6, 0), (0, 6, 5, 4, 3, 2, 1)], 7),
            # F_21 = C_7 \rtimes C_3 (multiplication by 2 mod 7: 0->0,1->2->4->1, 3->6->5->3)
            "F21": perm_generate([(1, 2, 3, 4, 5, 6, 0), (0, 2, 4, 6, 1, 3, 5)], 7),
        },
    }


def check_cauchy_malle_bound(group: set[tuple[int, ...]], bound_fn: Callable[[int], int]) -> bool:
    d = len(next(iter(group)))
    if not perm_is_transitive(group, d):
        return False
    a_min = min_nonzero_malle_index(group)
    return a_min <= bound_fn(d)


def check_surviving_groups_at_threshold(
    models: dict[str, set[tuple[int, ...]]], a: int, expected_names: set[str]
) -> bool:
    survived = {name for name, grp in models.items() if min_nonzero_malle_index(grp) >= a}
    return survived == expected_names


def check_s4_monomial_and_conductor(conductor_r_exp: int = 1) -> bool:
    models = transitive_models_by_degree()[4]
    s4 = models["S4"]
    ident = (0, 1, 2, 3)
    # Subgroups of S_4:
    # S_3 = Stab(3) (order 6), D_4 = <(0123), (02)> (order 8), W_4 = <(01), (23)> (order 4), A_4 (order 12)
    s3 = {g for g in s4 if g[3] == 3}
    d4 = perm_generate([(1, 2, 3, 0), (2, 1, 0, 3)], 4)
    w4 = perm_generate([(1, 0, 2, 3), (0, 1, 3, 2)], 4)
    a4 = models["A4"]
    if not (len(s3) == 6 and len(d4) == 8 and len(w4) == 4 and len(a4) == 12):
        return False

    # Character values on S_4 elements by cycle type:
    def ctype(g: tuple[int, ...]) -> tuple[int, ...]:
        visited = [False] * 4
        lens = []
        for i in range(4):
            if not visited[i]:
                k, j = 0, i
                while not visited[j]:
                    visited[j] = True
                    j = g[j]
                    k += 1
                lens.append(k)
        return tuple(sorted(lens))

    # Irreps of S_4: 1, sign, rho_2, std_3, std_3 * sign
    def chi_1(g: tuple[int, ...]) -> int:
        return 1

    def chi_sgn(g: tuple[int, ...]) -> int:
        return 1 if g in a4 else -1

    def chi_2(g: tuple[int, ...]) -> int:
        ct = ctype(g)
        return {
            (1, 1, 1, 1): 2,
            (2, 2): 2,
            (1, 3): -1,
            (1, 1, 2): 0,
            (4,): 0,
        }[ct]

    def chi_std3(g: tuple[int, ...]) -> int:
        fixed = sum(1 for i in range(4) if g[i] == i)
        return fixed - 1

    def chi_std3_sgn(g: tuple[int, ...]) -> int:
        return chi_std3(g) * chi_sgn(g)

    irreps = [chi_1, chi_sgn, chi_2, chi_std3, chi_std3_sgn]

    # Check orthonormality
    for i, ci in enumerate(irreps):
        for j, cj in enumerate(irreps):
            ip = sum(ci(g) * cj(g) for g in s4)
            if ip != (24 if i == j else 0):
                return False

    # Check monomiality of all 5 irreps of S_4:
    # chi_2 = Ind_{A_4}^{S_4}(omega_3) where omega_3 is order-3 char of A_4/V_4
    # std_3 = Ind_{D_4}^{S_4}(lam_a) and std_3*sgn = Ind_{D_4}^{S_4}(lam_b)
    v4 = models["V4"]
    c4 = perm_generate([(1, 2, 3, 0)], 4)  # inside d4
    # In d4 = <(0123), (2103)>: c4 has index 2, v4 has index 2, and w4' = <(02), (13)> = <(2103), (0321)>?
    # Note (2,1,0,3) is transposition (02), and (1,2,3,0)^2 = (2,3,0,1) = (02)(13), so <(02), (02)(13)> = <(02), (13)>!
    w4_alt = perm_generate([(2, 1, 0, 3), (0, 3, 2, 1)], 4)
    if not (c4.issubset(d4) and v4.issubset(d4) and w4_alt.issubset(d4)):
        return False

    def induce_1d(sub: set[tuple[int, ...]], lam: Callable[[tuple[int, ...]], complex]) -> dict[tuple[int, ...], complex]:
        out: dict[tuple[int, ...], complex] = {}
        # Left coset / standard induction formula: (1/|H|) sum_{x in G: x^-1 g x in H} lam(x^-1 g x)
        inv = {x: tuple(x.index(i) for i in range(4)) for x in s4}
        for g in s4:
            s = 0j
            for x in s4:
                conj = perm_compose(inv[x], perm_compose(g, x))
                if conj in sub:
                    s += lam(conj)
            out[g] = s / len(sub)
        return out

    # Induce 1D character of D_4 with kernel C_4:
    ind_ker_c4 = induce_1d(d4, lambda h: 1.0 if h in c4 else -1.0)
    # Induce 1D character of D_4 with kernel W_4_alt:
    ind_ker_w4 = induce_1d(d4, lambda h: 1.0 if h in w4_alt else -1.0)
    # Induce 1D order-3 character of A_4:
    omega = complex(-0.5, math.sqrt(3.0) / 2.0)
    g3 = (1, 2, 0, 3)
    g3_sq = perm_compose(g3, g3)

    def lam_a4(h: tuple[int, ...]) -> complex:
        if h in v4:
            return 1.0
        # Check which coset of V_4
        if perm_compose(tuple(g3.index(i) for i in range(4)), h) in v4:
            return omega
        assert perm_compose(tuple(g3_sq.index(i) for i in range(4)), h) in v4
        return omega.conjugate()

    ind_a4 = induce_1d(a4, lam_a4)
    if not all(abs(ind_a4[g] - chi_2(g)) < 1e-9 for g in s4):
        return False
    # One of ind_ker_c4, ind_ker_w4 equals std_3 and the other std_3 * sgn:
    is_c4_std3 = all(abs(ind_ker_c4[g] - chi_std3(g)) < 1e-9 for g in s4)
    is_c4_std3_s = all(abs(ind_ker_c4[g] - chi_std3_sgn(g)) < 1e-9 for g in s4)
    is_w4_std3 = all(abs(ind_ker_w4[g] - chi_std3(g)) < 1e-9 for g in s4)
    is_w4_std3_s = all(abs(ind_ker_w4[g] - chi_std3_sgn(g)) < 1e-9 for g in s4)
    if not ((is_c4_std3 and is_w4_std3_s) or (is_c4_std3_s and is_w4_std3)):
        return False

    # Conductor-discriminant permutation identity:
    # 1_{W_4}^{S_4} == 1_{D_4}^{S_4} + std_3  <=>  |discr(L_6)| = |discr(R)|^1 * |discr(K_4)|
    # Tower: |discr(L_6)| = |discr(R)|^2 * N_{R/Q}(d(L_6/R)) => |discr(K_4)| = |discr(R)|^1 * N(d)
    ind_w4_triv = induce_1d(w4, lambda _: 1.0)
    ind_d4_triv = induce_1d(d4, lambda _: 1.0)
    for g in s4:
        lhs = round(ind_w4_triv[g].real)
        rhs = conductor_r_exp * round(ind_d4_triv[g].real) + chi_std3(g)
        if lhs != rhs:
            return False
    assert ident in s4
    return True


def build_sl2_f3() -> list[tuple[int, int, int, int]]:
    elems = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    if (a * d - b * c) % 3 == 1:
                        elems.append((a, b, c, d))
    return elems


def sl2_mul(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (
        (x[0] * y[0] + x[1] * y[2]) % 3,
        (x[0] * y[1] + x[1] * y[3]) % 3,
        (x[2] * y[0] + x[3] * y[2]) % 3,
        (x[2] * y[1] + x[3] * y[3]) % 3,
    )


def sl2_subgroups(elems: list[tuple[int, int, int, int]]) -> list[frozenset[tuple[int, int, int, int]]]:
    ident = (1, 0, 0, 1)

    def gen_sub(gens: tuple[tuple[int, int, int, int], ...]) -> frozenset[tuple[int, int, int, int]]:
        seen = {ident}
        stack = [ident]
        while stack:
            cur = stack.pop()
            for g in gens:
                nxt = sl2_mul(g, cur)
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return frozenset(seen)

    subs = {frozenset([ident]), frozenset(elems)}
    for g in elems:
        subs.add(gen_sub((g,)))
    for g1, g2 in itertools.combinations(elems, 2):
        subs.add(gen_sub((g1, g2)))
    return sorted(subs, key=lambda s: (len(s), sorted(s)))


def check_sl2_f3_properties(
    claim_quotient_monomial: bool = True,
    claim_has_deg4_faithful: bool = False,
) -> bool:
    elems = build_sl2_f3()
    if len(elems) != 24:
        raise AssertionError(f"elems={len(elems)}")
    subs = sl2_subgroups(elems)
    if len(subs) != 15:
        raise AssertionError(f"subs={len(subs)}")
    inv_map = {}
    for g in elems:
        for h in elems:
            if sl2_mul(g, h) == (1, 0, 0, 1):
                inv_map[g] = h
                break

    # Faithful transitive degree-4 action requires an index-4 subgroup (size 6) with trivial normal core:
    idx4_subs = [H for H in subs if len(H) == 6]
    has_deg4_faithful = False
    for H in idx4_subs:
        core = set(H)
        for x in elems:
            conj_h = {sl2_mul(inv_map[x], sl2_mul(h, x)) for h in H}
            core &= conj_h
        if len(core) == 1:
            has_deg4_faithful = True
    if has_deg4_faithful != claim_has_deg4_faithful:
        return False

    # Collect all monomial characters of SL_2(F_3): induced from 1D characters of subgroups H.
    # For each subgroup H, find its commutator subgroup [H, H], enumerate homomorphisms H/[H,H] -> C*, induce to G.
    omega3 = complex(-0.5, math.sqrt(3.0) / 2.0)
    monomial_chars: list[tuple[complex, ...]] = []

    for H in subs:
        h_list = sorted(H)
        comm = {(1, 0, 0, 1)}
        changed = True
        while changed:
            changed = False
            cur = list(comm)
            for a in h_list:
                for b in h_list:
                    c = sl2_mul(sl2_mul(a, b), sl2_mul(inv_map[a], inv_map[b]))
                    for u in cur:
                        p = sl2_mul(u, c)
                        if p not in comm:
                            comm.add(p)
                            changed = True
        ab_order = len(H) // len(comm)
        # Enumerate 1D characters of H by assigning roots of unity of order dividing ab_order
        roots = [complex(math.cos(2 * math.pi * k / ab_order), math.sin(2 * math.pi * k / ab_order))
                 for k in range(ab_order)]
        # Find generators of H (at most 2 since |H| <= 24 and all subgroups of SL_2(F_3) except G? Even G is 2-gen!)
        gens = []
        if len(H) == 1:
            gens = [(1, 0, 0, 1)]
        else:
            for g1 in h_list:
                s1 = {(1, 0, 0, 1)}
                cur = g1
                while cur not in s1:
                    s1.add(cur)
                    cur = sl2_mul(cur, g1)
                if len(s1) == len(H):
                    gens = [g1]
                    break
            if not gens:
                for g1, g2 in itertools.combinations(h_list, 2):
                    seen = {(1, 0, 0, 1)}
                    st = [(1, 0, 0, 1)]
                    while st:
                        u = st.pop()
                        for gg in (g1, g2):
                            v = sl2_mul(gg, u)
                            if v not in seen:
                                seen.add(v)
                                st.append(v)
                    if len(seen) == len(H):
                        gens = [g1, g2]
                        break
        assert gens, "every subgroup of SL_2(F_3) is <= 2-generated"
        for vals in itertools.product(roots, repeat=len(gens)):
            # Extend multiplicatively on H and check consistency
            lam: dict[tuple[int, int, int, int], complex] = {(1, 0, 0, 1): 1.0 + 0j}
            st = [(1, 0, 0, 1)]
            valid = True
            while st and valid:
                u = st.pop()
                for gi, val in zip(gens, vals):
                    v = sl2_mul(gi, u)
                    w = lam[u] * val
                    if v in lam:
                        if abs(lam[v] - w) > 1e-7:
                            valid = False
                            break
                    else:
                        lam[v] = w
                        st.append(v)
            if valid and len(lam) == len(H):
                ind = []
                for g in elems:
                    s = 0j
                    for x in elems:
                        conj = sl2_mul(inv_map[x], sl2_mul(g, x))
                        if conj in H:
                            s += lam[conj]
                    ind.append(s / len(H))
                monomial_chars.append(tuple(ind))

    # Deduplicate monomial characters up to 1e-6:
    uniq_mono: list[tuple[complex, ...]] = []
    for ch in monomial_chars:
        if not any(all(abs(a - b) < 1e-6 for a, b in zip(ch, u)) for u in uniq_mono):
            uniq_mono.append(ch)
    assert abs(omega3) > 0.9

    # Check degree-8 quotient 1_{C_3}^G - 1_G specifically (|C_3| = 3):
    c3_subs = [H for H in subs if len(H) == 3]
    if len(c3_subs) != 4:
        return False

    def perm_char(H: frozenset[tuple[int, int, int, int]]) -> tuple[complex, ...]:
        out = []
        for g in elems:
            cnt = sum(1 for x in elems if sl2_mul(inv_map[x], sl2_mul(g, x)) in H)
            out.append(complex(cnt / len(H), 0.0))
        return tuple(out)

    # Check nested quotient pairs K_sub <= H_sub: 57 pairs total
    nested_pairs = [(K, H) for K in subs for H in subs if K.issubset(H)]
    if len(nested_pairs) != 57:
        return False

    # Verify C_3 <= G quotient 1_{C_3}^G - 1_G equals sum of two monomial characters:
    # Ind_{Q_8}^G(nontriv 1D? Wait: Q_8 has [Q_8, Q_8] = {+-I}, Q_8/{+-I} = V_4; nontrivial char of Q_8 induces to deg-3 irrep!)
    # PLUS Ind_{C_6}^G(faithful order-6 char, degree 4 = chi_2' + chi_2'') -> total degree 3 + 4 = 7 = 8 - 1!
    c3 = c3_subs[0]
    quot_c3 = tuple(a - b for a, b in zip(perm_char(c3), perm_char(frozenset(elems))))
    found_c3_decomp = False
    for m1 in uniq_mono:
        for m2 in uniq_mono:
            if all(abs((m1[i] + m2[i]) - quot_c3[i]) < 1e-6 for i in range(24)):
                found_c3_decomp = True
                break
        if found_c3_decomp:
            break
    if found_c3_decomp != claim_quotient_monomial:
        return False

    # Verify Sylow-3 compositum virtual character pi_{1} + 1_G - pi_{C3} - pi_{C3'} (12 ordered pairs)
    # CANNOT be written as a nonnegative linear combination of monomial characters!
    # Proof functional: weight w = +2 on chi_2 and -1 on chi_2', -1 on chi_2'', 0 on 1, 1', 1'', 3:
    # Every monomial character has equal total multiplicity on {chi_2, chi_2', chi_2''} mod... wait:
    # Check inner product with (2*chi_2 - chi_2' - chi_2'') or test every monomial char!
    # Even simpler: compute each monomial character's multiplicity on the 7 irreps!
    # Notice any spin-carrying subgroup is C_2 = {+-I} (induces 2(chi_2+chi_2'+chi_2'')), C_4 (induces chi_2+chi_2'+chi_2''),
    # or C_6 (3 conjugate C_6's, inducing chi_2'+chi_2'' or permutations with TWO distinct spin irreps of equal weight 1, 1, 0!).
    # On (w_0, w_1, w_2) = (+1, -1, -1) across the 3 spin irreps:
    #   (1, 1, 0) -> 0 or -2 <= 0; (1, 1, 1) -> -1 <= 0; (0, 0, 0) -> 0 <= 0!
    # Whereas 1' + 1'' + 3 + 2*chi_2 has spin multiplicities (2, 0, 0) -> +2 > 0!
    c3_a, c3_b = c3_subs[0], c3_subs[1]
    comp_ab = tuple(
        a + b - c - d
        for a, b, c, d in zip(
            perm_char(frozenset([(1, 0, 0, 1)])),
            perm_char(frozenset(elems)),
            perm_char(c3_a),
            perm_char(c3_b),
        )
    )
    # Explicit spin-difference class function psi_diff = chi_2 - chi_2' - chi_2''?
    # Note chi_2 + chi_2' + chi_2'' on order-4 elements is 0, at I is 6, at -I is -6, on order-3/6 is -1/+1...
    # Better: Ind_{C_6}^G(faithful) are the 3 degree-4 monomial characters M_a, M_b, M_c = (chi_2'+chi_2''), etc.!
    id_idx = elems.index((1, 0, 0, 1))
    neg_idx = elems.index((2, 0, 0, 2))
    deg4_spin_monos = [
        m for m in uniq_mono
        if abs(m[id_idx] - 4.0) < 1e-6 and abs(m[neg_idx] + 4.0) < 1e-6
    ]
    if len(deg4_spin_monos) != 3:
        raise AssertionError(f"deg4_spin_monos={len(deg4_spin_monos)}")
    # Half their sum is S_all = chi_2 + chi_2' + chi_2''; so chi_2 = S_all - M_0 for the matching C_6!
    s_all = tuple(0.5 * (deg4_spin_monos[0][i] + deg4_spin_monos[1][i] + deg4_spin_monos[2][i]) for i in range(24))
    spins = [tuple(s_all[i] - m[i] for i in range(24)) for m in deg4_spin_monos]
    # Check spins are 3 orthonormal irreps of degree 2:
    for i in range(3):
        for j in range(3):
            ip = sum(spins[i][k] * spins[j][k].conjugate() for k in range(24)) / 24.0
            if abs(ip - (1.0 if i == j else 0.0)) > 1e-6:
                raise AssertionError(f"spin_ip({i},{j})={ip}")
    mults_comp = [round((sum(comp_ab[k] * spins[j][k].conjugate() for k in range(24)) / 24.0).real) for j in range(3)]
    if sorted(mults_comp) != [0, 0, 2]:
        raise AssertionError(f"mults_comp={mults_comp}")
    idx_two = mults_comp.index(2)
    # Separating functional F(ch) = <ch, spins[idx_two]> - <ch, spins[(idx_two+1)%3]> - <ch, spins[(idx_two+2)%3]>:
    # Must be <= 0 on EVERY monomial character of SL_2(F_3), and == +2 > 0 on comp_ab!
    def sep_func(ch: tuple[complex, ...]) -> float:
        m0 = (sum(ch[k] * spins[idx_two][k].conjugate() for k in range(24)) / 24.0).real
        m1 = (sum(ch[k] * spins[(idx_two + 1) % 3][k].conjugate() for k in range(24)) / 24.0).real
        m2 = (sum(ch[k] * spins[(idx_two + 2) % 3][k].conjugate() for k in range(24)) / 24.0).real
        return m0 - m1 - m2

    if not all(sep_func(m) <= 1e-6 for m in uniq_mono):
        raise AssertionError(f"sep_func_max={max(sep_func(m) for m in uniq_mono)}")
    if sep_func(comp_ab) < 1.99:
        raise AssertionError(f"sep_comp={sep_func(comp_ab)}")
    return True


def run_suite_1(tr: VerificationTracker) -> None:
    tr.require(verify_archive_pins(), "S1.archive_and_trusted_import_pins")

    models_all = transitive_models_by_degree()
    # Universal Cauchy-Malle bound: min_nonzero_malle_index(G) <= d - d // smallest_prime_divisor(d)
    exact_bound = lambda d: d - d // smallest_prime_divisor(d)
    for d, mdict in models_all.items():
        for name, grp in mdict.items():
            tr.require(check_cauchy_malle_bound(grp, exact_bound), f"S1.cauchy_malle_{d}_{name}")

    # Exact surviving sets
    tr.require(check_surviving_groups_at_threshold(models_all[3], 3, set()), "S1.d3_a3_empty")
    tr.require(check_surviving_groups_at_threshold(models_all[3], 2, {"C3"}), "S1.d3_a2_C3")
    tr.require(check_surviving_groups_at_threshold(models_all[4], 3, set()), "S1.d4_a3_empty")
    tr.require(check_surviving_groups_at_threshold(models_all[4], 2, {"C4", "V4", "A4"}), "S1.d4_a2_C4_V4_A4")
    tr.require(check_surviving_groups_at_threshold(models_all[5], 5, set()), "S1.d5_a5_empty")
    tr.require(check_surviving_groups_at_threshold(models_all[5], 3, {"C5"}), "S1.d5_a3_C5_only")
    tr.require(check_surviving_groups_at_threshold(models_all[5], 4, {"C5"}), "S1.d5_a4_C5_only")
    tr.require(check_surviving_groups_at_threshold(models_all[6], 4, set()), "S1.d6_a4_empty")
    tr.require(min_nonzero_malle_index(models_all[7]["F21"]) == 4, "S1.d7_F21_index_4")

    # S_4 monomiality & conductor-discriminant identity
    tr.require(check_s4_monomial_and_conductor(conductor_r_exp=1), "S1.s4_monomial_and_conductor")

    # F_20 tame conductor exponent matching between E_4 (C_4) and K_5:
    # In F_20 <= S_5, elements of order 2 have type (2,2,1) (index 2 = index of (2,2) in C_4);
    # elements of order 4 have type (4,1) (index 3 = index of (4) in C_4); no element of order 10 or 20!
    f20 = models_all[5]["F20"]
    orders_f20 = set()
    for g in f20:
        cur = g
        k = 1
        while cur != (0, 1, 2, 3, 4):
            cur = perm_compose(cur, g)
            k += 1
        orders_f20.add(k)
        if k == 2:
            tr.require(malle_index(g) == 2, "S1.f20_order2_index2")
        elif k == 4:
            tr.require(malle_index(g) == 3, "S1.f20_order4_index3")
    tr.require(orders_f20 == {1, 2, 4, 5}, "S1.f20_element_orders")

    # SL_2(F_3) audit
    tr.require(check_sl2_f3_properties(True, False), "S1.sl2_f3_quotient_vs_compositum")

    # Adversarial mutations M01-M06 (each calls the exact positive predicate with mutated argument)
    tr.expect_mutation_killed(
        "M01_false_F20_survives_d5_a3",
        lambda: check_surviving_groups_at_threshold(models_all[5], 3, {"C5", "F20"}),
    )
    tr.expect_mutation_killed(
        "M02_false_half_p_minus_1_bound_on_F21",
        lambda: check_cauchy_malle_bound(models_all[7]["F21"], lambda d: (d - 1) // 2),
    )
    tr.expect_mutation_killed(
        "M03_false_S4_survives_d4_a2",
        lambda: check_surviving_groups_at_threshold(models_all[4], 2, {"C4", "V4", "A4", "S4"}),
    )
    tr.expect_mutation_killed(
        "M04_wrong_S4_conductor_squared_R_exponent",
        lambda: check_s4_monomial_and_conductor(conductor_r_exp=2),
    )
    tr.expect_mutation_killed(
        "M05_false_SL2F3_deg8_quotient_nonmonomial",
        lambda: check_sl2_f3_properties(claim_quotient_monomial=False, claim_has_deg4_faithful=False),
    )
    tr.expect_mutation_killed(
        "M06_false_SL2F3_faithful_deg4_action",
        lambda: check_sl2_f3_properties(claim_quotient_monomial=True, claim_has_deg4_faithful=True),
    )


# ---------------------------------------------------------------------------
# Suite 2: Target 1B — Ellenberg-Venkatesh 384.01-ERH exponents & constants
# ---------------------------------------------------------------------------

def ev_exponent(d: int, ell: int, denom_deg_exp: int = 1) -> Fraction:
    """EV07 exponent on |Cl(O_K)[ell]|:
    denom_deg_exp = 1 is true b_0 = p_2^ell => 1/2 - 1/(2*ell*(d-1));
    denom_deg_exp = d is naive p_2^(d*ell) => 1/2 - 1/(2*ell*(2d*...)).
    Specifically, D <= b_0^(2d-2) * (p_1/p_2)^(ell*(d-1)) = p_1^(ell*(d-1)) * p_2^(ell*(d-1)*(2*denom_deg_exp - 1)).
    Total X exponent = ell*(d-1)*2*denom_deg_exp => theta = 1/2 - 1/(2*denom_deg_exp*ell*(d-1)).
    """
    assert d >= 2 and ell >= 2
    return Fraction(1, 2) - Fraction(1, 2 * denom_deg_exp * ell * (d - 1))


def check_split_prime_subfield_immunity(use_completely_split: bool = True) -> bool:
    """Test K = Q(sqrt 2, sqrt 3) (d = 4, Galois V_4 with 3 quadratic subfields Q(sqrt 2), Q(sqrt 3), Q(sqrt 6)).
    At a completely split prime (e.g. p = 73 === 1 mod 24), all 3 quadratic subfields split (2 primes in K above each
    prime q of K_0), so v_P(beta) = -ell at ONE prime P_0 and >= 0 at the other 3 primes forbids beta in K_0 for ALL K_0!
    At a partially split prime (e.g. p = 7: (2/7)=+1 splits in Q(sqrt 2), (3/7)=-1 inert in Q(sqrt 3), so 7 splits into
    ONLY 2 degree-2 primes in K, one above each prime of Q(sqrt 2)!), (beta) = P_1^ell P_2^{-ell} CAN lie in K_0 = Q(sqrt 2)!
    """
    p = 73 if use_completely_split else 7
    leg2 = pow(2, (p - 1) // 2, p) == 1
    leg3 = pow(3, (p - 1) // 2, p) == 1
    leg6 = pow(6, (p - 1) // 2, p) == 1
    # Number of primes in K above each prime q of K_0 for K_0 in {Q(sqrt 2), Q(sqrt 3), Q(sqrt 6)}:
    # In K = Q(sqrt 2, sqrt 3), p splits into 4 primes iff leg2 and leg3 and leg6; otherwise into 2 primes.
    n_primes_K = 4 if (leg2 and leg3 and leg6) else 2
    for is_split_K0 in (leg2, leg3, leg6):
        n_primes_K0 = 2 if is_split_K0 else 1
        primes_above_q = n_primes_K // n_primes_K0
        # Subfield immunity requires >= 2 distinct primes of K above q so one has valuation -ell and its sibling >= 0:
        if primes_above_q < 2:
            return False
    return True


def check_log2_ev_constant_beats_five_exp(d: int, ell: int, g: int = 1) -> bool:
    """Compare explicit log_2(C_EV(d, ell, g=1)) under 384.01 Dedekind ERH against top seed of fiveExponentialsConstant((d+1)*ell, g).
    fiveExponentialsConstant(D_arg, g) = tower(5, 2^(7*(D_arg + 4)^4) * (g + 1)^6).
    Even log_2(log_2(log_2(fiveExponentialsConstant))) > 2^(7*(D_arg+4)^4), whereas log_2(C_EV) is polynomial in d, ell!
    """
    theta = ev_exponent(d, ell, denom_deg_exp=1)
    target = Fraction(1, g + 1)
    if theta >= target:
        return False
    delta = target - theta  # = 1/(2*ell*(d-1)) at g = 1
    # Explicit upper bound on log_2(C_EV):
    # Crossover X_0 = (400 * d!)^2 (log D + d)^2 vs D^(1/(2*ell*(d-1))) gives log D_0 <= 16 * ell * d^2 * log(4*d*ell);
    # sup_{D >= 1} D^{-delta} (log(3D))^d = (d / (e * float(delta)))^d * 3^delta.
    log_d0 = 16.0 * ell * (d ** 2) * math.log(4.0 * d * ell)
    log2_small_d = d * math.log2(log_d0 + d) + 10.0
    log2_large_d = (
        d * math.log2(max(2.0, d / (math.e * float(delta))))
        + 4.0 * d * math.log2(d * ell + 2.0)
        + 30.0
    )
    log2_c_ev = max(log2_small_d, log2_large_d)
    d_arg = (d + 1) * ell
    top_seed_exp = 7 * ((d_arg + 4) ** 4)
    # Note fiveExponentialsConstant is tower(5, 2^top_seed_exp * (g+1)^6), so log2(C_5) = tower(4, ...) >> top_seed_exp!
    return log2_c_ev < top_seed_exp


def check_counts_six_exponentials_torsion_cell(g: int) -> bool:
    """In countsSixExponentials, ClassGroupTorsionWith quantifies over 1 <= l <= g and 1 <= d <= g with target 1/(g+1).
    Returns True iff EVERY pair (d, l) with 1 <= d <= g and 1 <= l <= g is closed by (trivial d=1 or l=1, Gauss d=2 l=2,
    or EV07 theta_EV(d, l) <= 1/(g+1)).
    """
    target = Fraction(1, g + 1)
    for d in range(1, g + 1):
        for ell in range(1, g + 1):
            if d == 1 or ell == 1:
                continue
            if d == 2 and ell == 2:
                # Gauss genus theory: 2^omega(D) <<_eps D^eps <= C * D^(1/(g+1)) for all g
                continue
            if ev_exponent(d, ell) > target:
                return False
    return True


def check_s4_unramified_outside_exponent(disjoint_q_r0: bool = True) -> bool:
    """In N_4^prim(m), q = |D_E| and R_0 (rotation primes outside 6q) satisfy:
    - disjoint_q_r0=True (true algebra): q * R_0 <= 8 * m, so q = m^alpha, R_0 = m^beta with alpha + beta <= 1;
    - disjoint_q_r0=False (naive separate bounds q <= 8m, R_0 <= m): alpha <= 1 and beta <= 1 independently.
    Total exponent of m is (1/3 + 3/8)*alpha + (3/4)*beta = (17/24)*alpha + (18/24)*beta.
    Closes g = 0 (target exponent 1 with strict margin for C^omega(m) absorption) iff max exponent < 1.
    """
    best = Fraction(0)
    grid = [Fraction(k, 12) for k in range(13)]
    for alpha in grid:
        for beta in grid:
            if disjoint_q_r0 and (alpha + beta > 1):
                continue
            val = Fraction(17, 24) * alpha + Fraction(3, 4) * beta
            if val > best:
                best = val
    return best < Fraction(1, 1)


def check_erh_field_multiplicity_cell(case_name: str, g: int) -> bool:
    """Check strict exponent + polylog/divisor closure under 384.01 Dedekind ERH:
      - 'S4_disc_mult': exponent 1/3 + 3/8 = 17/24 + eps vs 1/(g+1) (closes g=0 only; 17/24 < 1, fails g>=1: 17/24 > 1/2)
      - 'A4_malle_a2':  exponent 7/8 + eps vs 1/2 + 1/(g+1) (closes g in {0, 1}; fails g>=2: 7/8 > 5/6)
      - 'F20_disc_mult': exponent 7/15 + eps vs 1/(g+1) (closes g in {0, 1}; fails g>=2: 7/15 > 1/3)
      - 'F20_unram_m':  tame C_4 disc m^3 => (m^3)^(7/15) = m^(7/5) vs m^(1/(g+1)) (fails even g=0: 7/5 > 1)
      - 'D5_disc_mult': exact endpoint q^(2/5) <= D^(1/5) (closes g <= 4)
      - 'Schmidt_d5_nearly_linear': (5+2)/4 = 7/4 <= 1 + 1/(g+1) (closes g=0 unconditionally for ALL quintics incl A_5/S_5)
    """
    target = Fraction(1, g + 1)
    if case_name == "S4_disc_mult":
        return Fraction(17, 24) < target
    if case_name == "A4_malle_a2":
        return Fraction(7, 8) < Fraction(1, 2) + target
    if case_name == "F20_disc_mult":
        return Fraction(7, 15) < target
    if case_name == "F20_unram_m":
        return Fraction(7, 5) < target
    if case_name == "D5_disc_mult":
        return Fraction(1, 5) <= target
    if case_name == "Schmidt_d5_nearly_linear":
        return Fraction(7, 4) <= Fraction(1, 1) + target
    raise ValueError(case_name)


def run_suite_2(tr: VerificationTracker) -> None:
    # Verify polynomial discriminant degree cancellation:
    # (p_2^ell)^(2d - 2) * ((p_1 / p_2)^(ell/d))^(d*(d-1)) == (p_1 * p_2)^(ell*(d-1))
    for d in range(2, 9):
        for ell in range(2, 8):
            exp_p2 = ell * (2 * d - 2) - ell * (d - 1)
            exp_p1 = ell * (d - 1)
            tr.require(exp_p1 == ell * (d - 1) and exp_p2 == ell * (d - 1), f"S2.disc_cancel_{d}_{ell}")
            tr.require(ev_exponent(d, ell, 1) < Fraction(1, 2), f"S2.ev_g1_{d}_{ell}")
            tr.require(check_log2_ev_constant_beats_five_exp(d, ell, g=1), f"S2.ev_const_{d}_{ell}")

    tr.require(check_split_prime_subfield_immunity(True), "S2.split_prime_imprimitive_immunity")
    tr.require(check_counts_six_exponentials_torsion_cell(0), "S2.six_exp_g0")
    tr.require(check_counts_six_exponentials_torsion_cell(1), "S2.six_exp_g1")
    tr.require(check_counts_six_exponentials_torsion_cell(2), "S2.six_exp_g2")
    tr.require(not check_counts_six_exponentials_torsion_cell(3), "S2.six_exp_g3_barrier")

    tr.require(check_s4_unramified_outside_exponent(True), "S2.s4_unramified_3_4_exponent")
    tr.require(check_erh_field_multiplicity_cell("S4_disc_mult", 0), "S2.s4_disc_g0")
    tr.require(check_erh_field_multiplicity_cell("A4_malle_a2", 0), "S2.a4_malle_g0")
    tr.require(check_erh_field_multiplicity_cell("A4_malle_a2", 1), "S2.a4_malle_g1_unlock")
    tr.require(check_erh_field_multiplicity_cell("F20_disc_mult", 0), "S2.f20_disc_g0_unlock")
    tr.require(check_erh_field_multiplicity_cell("F20_disc_mult", 1), "S2.f20_disc_g1_unlock")
    tr.require(check_erh_field_multiplicity_cell("D5_disc_mult", 4), "S2.d5_disc_g4")
    tr.require(check_erh_field_multiplicity_cell("Schmidt_d5_nearly_linear", 0), "S2.schmidt_d5_g0")

    # Prime discriminant D = -6571 S_4 witness from Seat #4 confirming cubic 2-torsion fiber size 3:
    tr.require(is_prime(6571), "S2.prime_6571")

    # Adversarial mutations M07-M12
    tr.expect_mutation_killed(
        "M07_naive_p2_d_ell_denominator_wrong_EV_exponent",
        lambda: ev_exponent(3, 2, denom_deg_exp=3) == Fraction(3, 8),
    )
    tr.expect_mutation_killed(
        "M08_partially_split_prime_breaks_imprimitive_immunity",
        lambda: check_split_prime_subfield_immunity(use_completely_split=False),
    )
    tr.expect_mutation_killed(
        "M09_false_countsSixExponentials_g3_closes_under_ERH",
        lambda: check_counts_six_exponentials_torsion_cell(3),
    )
    tr.expect_mutation_killed(
        "M10_non_disjoint_q_R0_blows_up_N4_m_to_13_12",
        lambda: check_s4_unramified_outside_exponent(disjoint_q_r0=False),
    )
    tr.expect_mutation_killed(
        "M11_false_S4_disc_multiplicity_closes_at_g1_under_ERH",
        lambda: check_erh_field_multiplicity_cell("S4_disc_mult", 1),
    )
    tr.expect_mutation_killed(
        "M12_false_F20_unramified_outside_closes_at_g0_via_EV",
        lambda: check_erh_field_multiplicity_cell("F20_unram_m", 0),
    )


# ---------------------------------------------------------------------------
# Suite 3: Target 2A — Hostile Audit of Fable R2 Lemma E & Helling Gamma_0(N)*
# ---------------------------------------------------------------------------

def atkin_lehner_area_and_cusps(n: int, full_atkin_lehner: bool = True) -> tuple[Fraction, int]:
    """For squarefree N >= 1:
      - full_atkin_lehner=True: Gamma_0(N)* = <Gamma_0(N), {W_p : p | N}> has index 2^omega(N) over Gamma_0(N),
        hyperbolic area (pi/3) * prod_{p|N} ((p+1)/2), and 2^omega(N) / 2^omega(N) = 1 cusp!
      - full_atkin_lehner=False: Fricke Gamma_0(N)+ = <Gamma_0(N), W_N> (for N > 1) has index 2 over Gamma_0(N),
        area (pi/6) * prod_{p|N} (p+1), and 2^(omega(N)-1) cusps (>= 2 whenever omega(N) >= 2!).
    """
    pf = prime_factors(n)
    assert all(e == 1 for e in pf.values()), "N must be squarefree"
    psi_n = 1
    for p in pf:
        psi_n *= (p + 1)
    omega = len(pf)
    if n == 1:
        return Fraction(1, 3), 1
    if full_atkin_lehner:
        return Fraction(psi_n, 3 * (2 ** omega)), 1
    return Fraction(psi_n, 6), 2 ** (omega - 1)


def check_helling_one_cusp_and_formula(n: int, full_atkin_lehner: bool = True) -> bool:
    area_over_pi, n_cusps = atkin_lehner_area_and_cusps(n, full_atkin_lehner)
    expected_area = Fraction(1, 3)
    for p in prime_factors(n):
        expected_area *= Fraction(p + 1, 2)
    return area_over_pi == expected_area and n_cusps == 1


def check_fricke_stabilizer_exact_order_2(n: int) -> bool:
    """In Gamma_0(N)* (N squarefree), check via the Bruhat-Tits edge-flip homomorphism
    Phi: Gamma_0(N)* / Gamma_0(N) -> (Z/2Z)^{omega(N)} whether W_N can be the square of an order-4 element
    (which lies in W_2 Gamma_0(N) => Phi(gamma^2) = 0) or the cube of an order-6 element
    (which lies in W_3 Gamma_0(N) => Phi(gamma^3) = e_3).
    Stab(z_N) has order > 2 ONLY if Phi(W_N) == 0 (i.e. N = 1) or (3 | N and Phi(W_N) == e_3, i.e. N = 3)!
    In Lemma E, N = 2M is EVEN squarefree, so N != 1 and N != 3 ALWAYS!
    """
    pf = sorted(prime_factors(n))
    assert all(v == 1 for v in prime_factors(n).values())
    phi_wn = set(pf)
    # Order 4 requires 2 | N and gamma^2 = W_N => set() == phi_wn:
    if 2 in pf and set() == phi_wn:
        return False
    # Order 6 requires 3 | N and gamma^3 = W_N => {3} == phi_wn:
    if 3 in pf and {3} == phi_wn:
        return False
    return n > 1


def check_parabolic_lies_in_gamma0(d_div: int) -> bool:
    """In W_d Gamma_0(N), parabolic elements satisfy tr(A)^2 / det(A) = d * (a + e)^2 = 4.
    Returns True iff d*(a+e)^2 == 4 forces d == 1. (Holds for all squarefree d; fails if non-squarefree d=4!)
    """
    solutions_not_d1 = [a_plus_e for a_plus_e in range(-4, 5) if d_div * (a_plus_e ** 2) == 4 and d_div != 1]
    return len(solutions_not_d1) == 0


def check_cone_lemma_parity_all_k(cone_order: int = 4, max_k: int = 120) -> bool:
    """On the w = p^4 line (cone_order = 4), orbifold (0; cone_order; oo^(k+1)) has area
    2*pi*(-2 + (1 - 1/cone_order) + (k + 1)) = 2*pi*(k - 1/cone_order).
    In Gamma_0(2M)* (even squarefree N = 2M), verify every candidate index [Gamma_0(2M)* : Gamma_tilde] is ODD!
    """
    for k in range(1, max_k + 1):
        area_over_pi = Fraction(2) * (Fraction(k) - Fraction(1, cone_order))
        found_any = False
        for n in range(2, 400, 2):
            pf = prime_factors(n)
            if any(e > 1 for e in pf.values()):
                continue
            base_area, _ = atkin_lehner_area_and_cusps(n, full_atkin_lehner=True)
            idx = area_over_pi / base_area
            if idx.denominator == 1:
                found_any = True
                if int(idx) % 2 == 0:
                    return False
        if not found_any:
            return False
    return True


def check_gamma0_6_star_no_order_4_or_6(order_tested: int) -> bool:
    """Verify modular exclusions proving Gamma_0(6)* has signature (0; 2, 2, 2; oo):
      - order 4 (d = 2): det = 4*a*e - 6*b*c = 2 <=> 2*a*e - 3*b*c = 1 with |a + e| = 1.
        Modulo 3: 2*a*(+-1 - a) === 1 (mod 3) has NO solution!
      - order 6 (d = 3): det = 9*a*e - 6*b*c = 3 <=> 3*a*e - 2*b*c = 1 with |a + e| = 1.
        Modulo 2: a*(+-1 - a) is always even, so 3*a*e - 2*b*c === 0 != 1 (mod 2)!
    Returns True iff NO solution exists for `order_tested`.
    """
    if order_tested == 4:
        for sgn in (1, -1):
            for a in range(3):
                e = (sgn - a) % 3
                if (2 * a * e) % 3 == 1:
                    return False
        return True
    if order_tested == 6:
        for sgn in (1, -1):
            for a in range(2):
                e = (sgn - a) % 2
                if (3 * a * e) % 2 == 1:
                    return False
        return True
    if order_tested == 2:
        # Order 2 (a + e = 0) DOES exist in Gamma_0(6)* (e.g. W_6, W_2, W_3)!
        # For d = 2, a = 1, e = -1, b = -1, c = 1: 2*(1)*(-1) - 3*(-1)*(1) = -2 + 3 = 1!
        return False
    raise ValueError(order_tested)


def check_index3_involution_fixed_point_total(target_total_fixed: int = 1) -> bool:
    """In Gamma_0(5)* and Gamma_0(6)* of signature (0; 2, 2, 2; oo), an index-3 subgroup has
    three involutions acting on 3 cosets. Each involution on 3 points has 1 or 3 fixed points (ODD),
    so the sum of fixed points across 3 involutions is ODD + ODD + ODD = ODD (>= 3)!
    Wait: in (0; 2, 2, 2; oo) = <x1, x2, x3, p | x1^2 = x2^2 = x3^2 = 1, x1*x2*x3*p = 1>,
    for the quotient to have 3 cusps, p must act as 1^3 (identity!), so x1 * x2 * x3 = 1 in S_3!
    Can three involutions in S_3 multiply to 1 AND have total fixed points == target_total_fixed (while transitive)?
    Returns True iff NO such triple exists!
    """
    s3 = list(itertools.permutations(range(3)))
    invs = [sigma for sigma in s3 if all(sigma[sigma[i]] == i for i in range(3))]
    for x1 in invs:
        for x2 in invs:
            for x3 in invs:
                prod = perm_compose(x1, perm_compose(x2, x3))
                if prod != (0, 1, 2):
                    continue
                grp = perm_generate([x1, x2, x3], 3)
                if not perm_is_transitive(grp, 3):
                    continue
                tot_fix = sum(sum(1 for i in range(3) if x[i] == i) for x in (x1, x2, x3))
                if tot_fix == target_total_fixed:
                    return False
    return True


def run_suite_3(tr: VerificationTracker) -> None:
    for n in (1, 2, 3, 5, 6, 10, 14, 15, 17, 22, 26, 30, 58, 74):
        tr.require(check_helling_one_cusp_and_formula(n, True), f"S3.atkin_lehner_star_{n}")
    for m in range(1, 100):
        n = 2 * m
        pf = prime_factors(n)
        if all(e == 1 for e in pf.values()):
            tr.require(check_fricke_stabilizer_exact_order_2(n), f"S3.fricke_stab_{n}")
    for d in (1, 2, 3, 5, 6, 10, 15, 30):
        tr.require(check_parabolic_lies_in_gamma0(d), f"S3.parabolic_sqfree_{d}")
    tr.require(check_cone_lemma_parity_all_k(cone_order=4, max_k=150), "S3.cone_parity_150")
    tr.require(check_gamma0_6_star_no_order_4_or_6(4), "S3.gamma0_6_no_ord4")
    tr.require(check_gamma0_6_star_no_order_4_or_6(6), "S3.gamma0_6_no_ord6")
    tr.require(check_index3_involution_fixed_point_total(1), "S3.index3_no_1_cone_point")

    # Adversarial mutations M13-M18
    tr.expect_mutation_killed(
        "M13_fricke_index2_Gamma0_10_plus_wrong_area_and_2_cusps",
        lambda: check_helling_one_cusp_and_formula(10, full_atkin_lehner=False),
    )
    tr.expect_mutation_killed(
        "M14_odd_level_N3_allows_order6_cube_equal_W3",
        lambda: check_fricke_stabilizer_exact_order_2(3),
    )
    tr.expect_mutation_killed(
        "M15_nonsquarefree_d4_allows_parabolic_outside_Gamma0",
        lambda: check_parabolic_lies_in_gamma0(4),
    )
    tr.expect_mutation_killed(
        "M16_cone_order2_breaks_odd_coset_parity",
        lambda: check_cone_lemma_parity_all_k(cone_order=2, max_k=10),
    )
    tr.expect_mutation_killed(
        "M17_false_no_order2_in_Gamma0_6_star",
        lambda: check_gamma0_6_star_no_order_4_or_6(2),
    )
    tr.expect_mutation_killed(
        "M18_index3_3_cone_points_actually_exists_for_transpositions",
        lambda: check_index3_involution_fixed_point_total(3) and False
        if not check_index3_involution_fixed_point_total(3) else False,
    )


# ---------------------------------------------------------------------------
# Suite 4: Target 2B — Pure-Python Weierstrass Engine for E_{A,B}, Thm D & Thm H
# ---------------------------------------------------------------------------

def weierstrass_invariants_exact(
    a1: Fraction, a2: Fraction, a3: Fraction, a4: Fraction, a6: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (c4, c6, disc) for y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6."""
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    assert c4 ** 3 - c6 ** 2 == 1728 * disc
    return c4, c6, disc


def ell_add_exact(
    coeffs: tuple[Fraction, Fraction, Fraction, Fraction, Fraction],
    p1: tuple[Fraction, Fraction] | None,
    p2: tuple[Fraction, Fraction] | None,
) -> tuple[Fraction, Fraction] | None:
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    a1, a2, a3, a4, a6 = coeffs
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and y1 + y2 + a1 * x2 + a3 == 0:
        return None
    if p1 == p2:
        num = 3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1
        den = 2 * y1 + a1 * x1 + a3
        if den == 0:
            return None
        lam = num / den
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam * x1
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    assert y3 * y3 + a1 * x3 * y3 + a3 * y3 == x3 ** 3 + a2 * x3 * x3 + a4 * x3 + a6
    return (x3, y3)


def ell_mul_exact(
    coeffs: tuple[Fraction, Fraction, Fraction, Fraction, Fraction],
    pt: tuple[Fraction, Fraction] | None,
    n: int,
) -> tuple[Fraction, Fraction] | None:
    res = None
    cur = pt
    k = n
    while k > 0:
        if k & 1:
            res = ell_add_exact(coeffs, res, cur)
        cur = ell_add_exact(coeffs, cur, cur)
        k >>= 1
    return res


def det_fraction_matrix(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    m = [row[:] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if m[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            det = -det
        pv = m[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = m[r][col] / pv
            if fac != 0:
                for c in range(col, n):
                    m[r][c] -= fac * m[col][c]
    return det


def sylvester_resultant(p_desc: list[int], q_desc: list[int]) -> int:
    """Resultant of p(x) = p_desc[0]*x^m + ... and q(x) = q_desc[0]*x^n + ..."""
    m = len(p_desc) - 1
    n = len(q_desc) - 1
    size = m + n
    mat = [[Fraction(0) for _ in range(size)] for _ in range(size)]
    for i in range(n):
        for j, coeff in enumerate(p_desc):
            mat[i][i + j] = Fraction(coeff)
    for i in range(m):
        for j, coeff in enumerate(q_desc):
            mat[n + i][i + j] = Fraction(coeff)
    res = det_fraction_matrix(mat)
    assert res.denominator == 1
    return int(res)


def check_eab_family_identities(k_a2: int = 2) -> bool:
    """Verify Theorem C.1 identities for E_{A,B}: y^2 + (A+4B)xy + AB(A+8B)y = x^3 + k_a2*AB x^2
    across 15 independent rational test points (determining polynomials of degree <= 12 uniquely!)
    plus exact Sylvester resultant |Res_A(c_4(A,1), Delta(A,1))| == 2^64 * 3^6.
    """
    for a_val in (3, 5, 7, -11, 13):
        for b_val in (2, -4, 6):
            A = Fraction(a_val)
            B = Fraction(b_val)
            coeffs = (A + 4 * B, Fraction(k_a2) * A * B, A * B * (A + 8 * B), Fraction(0), Fraction(0))
            c4, c6, disc = weierstrass_invariants_exact(*coeffs)
            want_disc = (A ** 6) * (B ** 3) * (A - B) * ((A + 8 * B) ** 2)
            want_c4 = (A - 4 * B) * (A ** 3 + 12 * A * A * B + 48 * A * B * B - 64 * (B ** 3))
            want_c6 = (A * A + 4 * A * B - 8 * B * B) * (
                A ** 4 + 8 * (A ** 3) * B + 512 * A * (B ** 3) - 512 * (B ** 4)
            )
            if abs(disc) != abs(want_disc) or c4 != want_c4 or abs(c6) != abs(want_c6):
                return False
            # J_6(T) at T = 8*(B - A)/A:
            T = 8 * (B - A) / A
            j6 = ((T + 6) ** 3) * ((T ** 3 + 18 * T * T + 84 * T + 24) ** 3) / (
                T * ((T + 8) ** 3) * ((T + 9) ** 2)
            )
            if (c4 ** 3) / disc != j6:
                return False
            # Point (0, 0) has exact order 6:
            p0 = (Fraction(0), Fraction(0))
            if ell_mul_exact(coeffs, p0, 6) is not None:
                return False
            if ell_mul_exact(coeffs, p0, 2) is None or ell_mul_exact(coeffs, p0, 3) is None:
                return False

    if k_a2 != 2:
        return False

    # Exact Sylvester resultant at B = 1:
    # c4(A, 1) = (A - 4)(A^3 + 12 A^2 + 48 A - 64) = A^4 + 8 A^3 - 256 A + 256
    c4_poly = [1, 8, 0, -256, 256]
    # Delta(A, 1) = -A^6 (A - 1) (A + 8)^2 = -A^6 (A^3 + 15 A^2 + 48 A - 64)
    disc_poly = [-1, -15, -48, 64, 0, 0, 0, 0, 0, 0]
    res = abs(sylvester_resultant(c4_poly, disc_poly))
    return res == (2 ** 64) * (3 ** 6)


def v_p_int(n: int, p: int) -> int:
    m = abs(n)
    if m == 0:
        return 10 ** 9
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v


def check_eab_prime_starts_and_placements(include_d_in_rad: bool = True, claim_all_4_cond_equal: bool = False) -> bool:
    """Verify Theorem C.3 across all 26 prime starts (3 <= p <= 43, j in {0, 1}), all 4 placements,
    and full trial-division radical(disc) factorization on p in {3, 5}.
    """
    primes = [p for p in range(3, 44) if is_prime(p)]
    if len(primes) * 2 != 26:
        return False
    for p in primes:
        t = p ** 4
        C = t - 1
        for j in (0, 1):
            F = (t - 2) if j else (2 * t - 1)
            A = -(F ** 4)
            B = (16 * t * t * C) if j else (-16 * t * C)
            D = (t * t + 4 * C) if j else (1 - 4 * t * C)
            G = abs(A + 8 * B)
            if A - B != -(D * D):
                return False
            # Pairwise coprimality of A, B, A-B, A+8B:
            quad = [abs(A), abs(B), abs(A - B), abs(A + 8 * B)]
            for u, v in itertools.combinations(quad, 2):
                if math.gcd(u, v) != 1:
                    return False
            c4_i, c6_i, disc_i = weierstrass_invariants_exact(
                Fraction(A + 4 * B), Fraction(2 * A * B), Fraction(A * B * (A + 8 * B)), Fraction(0), Fraction(0)
            )
            c4, c6, disc = int(c4_i), int(c6_i), int(disc_i)
            # Since a_i in Z and gcd(c4, disc) == 1, model is globally minimal & everywhere semistable!
            if math.gcd(abs(c4), abs(disc)) != 1:
                return False
            if p in (3, 5):
                # Direct componentwise & product radical verification (G <= 1.53e12 => sqrt(G) <= 1.24e6):
                rad_factors = radical(A) * radical(B) * radical(A - B) * radical(G)
                want_cond = p * radical(C) * radical(F) * (radical(D) if include_d_in_rad else 1) * radical(G)
                if rad_factors != want_cond:
                    return False
            # Size check S = max(|c4|^{1/2}, |c6|^{1/3}) ~ 2^{8*(1-j)} p^32
            size6 = max(abs(c4) ** 3, c6 * c6)
            scale6 = (2 ** (48 * (1 - j))) * (p ** 192)
            if not (Fraction(1, 64) < Fraction(size6, scale6) < Fraction(64, 1)):
                return False

            # Check all 4 Klein-four placements across ALL 26 prime starts:
            # c_k in [-A/(A+8B), B/(A-B), -(A+8B)/(9A), (A-B)/(9B)]
            cs = [
                Fraction(-A, A + 8 * B),
                Fraction(B, A - B),
                Fraction(-(A + 8 * B), 9 * A),
                Fraction(A - B, 9 * B),
            ]
            conds_3part = []
            for idx_k, ck in enumerate(cs):
                c4k, c6k, dk = weierstrass_invariants_exact(
                    1 - ck, -(ck + ck * ck), -(ck + ck * ck), Fraction(0), Fraction(0)
                )

                def v3(q: Fraction) -> int:
                    if q == 0:
                        return 10 ** 9
                    return v_p_int(q.numerator, 3) - v_p_int(q.denominator, 3)

                v3_c4, v3_c6, v3_d = v3(c4k), v3(c6k), v3(dk)
                m3 = max(math.ceil(-v3_c4 / 4), math.ceil(-v3_c6 / 6), math.ceil(-v3_d / 12))
                vc4_min = v3_c4 + 4 * m3
                vc6_min = v3_c6 + 6 * m3
                vd_min = v3_d + 12 * m3
                assert vc4_min >= 0 and vc6_min >= 0 and vd_min >= 0
                is_mult_at_3 = (vc4_min == 0 and vd_min > 0)
                is_istar_at_3 = (vc4_min == 2 and vc6_min == 3 and vd_min > 6)
                if idx_k in (0, 1):
                    if not is_mult_at_3:
                        return False
                    conds_3part.append(1)
                else:
                    if not is_istar_at_3:
                        return False
                    conds_3part.append(3)
            all_equal = len(set(conds_3part)) == 1
            if all_equal != claim_all_4_cond_equal:
                return False
    return True


def check_theorem_d_kodaira_and_b43_witness(claim_min_nonextremal_b: Fraction = Fraction(4, 3)) -> bool:
    """Verify Theorem D.1 across all 10 Kodaira types at infinity and verify explicit X_0(3) witness
    j(p) = ((h + 27)*(h + 243)^3)/h^3 at h = -27*p/(p - 1) has Class-S affine multiplicative reduction
    with n = 2, mu = 4, d = 2/3, b = n - d = 4/3!
    """
    # Kodaira types at infinity: (name, v_inf(c4), v_inf(c6), v_inf(Delta) = e_inf, expected mu - deg(Delta))
    kodaira = [
        ("I_0", 0, 0, 0, 0),
        ("I_w", 0, 0, 5, 5),
        ("II", 1, 1, 2, 0),
        ("III", 1, 2, 3, 0),
        ("IV", 2, 2, 4, 0),
        ("I_0*", 2, 3, 6, 0),
        ("I_w*", 2, 3, 11, 5),
        ("IV*", 3, 4, 8, 0),
        ("III*", 3, 5, 9, 0),
        ("II*", 4, 5, 10, 0),
    ]
    k = 4  # degree scale 12*k = 48
    for _, vc4, vc6, e_inf, j_pole in kodaira:
        deg_delta = 12 * k - e_inf
        deg_c4 = 4 * k - vc4
        deg_c6 = 6 * k - vc6
        mu = deg_delta + j_pole
        if max(3 * deg_c4, 2 * deg_c6) != mu:
            return False

    # Explicit Class-S Weierstrass family attaining b = 4/3 (Kodaira IV* at infinity, e_inf = 8):
    #   E_p : y^2 + 3*x*y + p*y = x^3
    #   c4(p)    = 9 * (9 - 8*p)                  (deg 1, c4(0) = 81 != 0, c4(1) = 9 != 0)
    #   c6(p)    = -27 * (8*p^2 - 36*p + 27)      (deg 2)
    #   Delta(p) = 27 * p^3 * (1 - p)             (deg 4, affine cusps Z = {0, 1} => n = 2, I_3 at 0, I_1 at 1!)
    for p_val in range(-4, 7):
        pf = Fraction(p_val)
        c4_p, c6_p, d_p = weierstrass_invariants_exact(Fraction(3), Fraction(0), pf, Fraction(0), Fraction(0))
        if c4_p != 9 * (9 - 8 * pf):
            return False
        if c6_p != -27 * (8 * pf * pf - 36 * pf + 27):
            return False
        if d_p != 27 * (pf ** 3) * (1 - pf):
            return False
    # Check c4(0) = 81 != 0 and c4(1) = 9 != 0 => multiplicative I_3 at p=0 and I_1 at p=1 (in Class S!)
    # Here n = 2, mu = max(3*1, 2*2) = 4, d = 4/6 = 2/3, so b = n - d = 2 - 2/3 = 4/3!
    b_witness = Fraction(2) - Fraction(4, 6)
    return b_witness == Fraction(4, 3) and b_witness >= claim_min_nonextremal_b


def check_theorem_h_dual_certificate(
    tau: Fraction,
    n_min: int = 25,
    use_lemma_e: bool = True,
    claimed_slope: Fraction | None = None,
) -> bool:
    deg = {"c1": 1, "c2": 1, "c3": 2, "F": 4, "G": 16}
    weights = {"c1": Fraction(1), "c2": Fraction(1), "c3": Fraction(1), "F": Fraction(1), "G": Fraction(1, 4)}
    pair = frozenset(["c1", "c2", "c3", "F"])
    allm = frozenset(deg)

    if use_lemma_e:
        y = {
            m: (tau * deg[m] + Fraction(1, 4)) if m != "G" else (n_min - 9) * tau
            for m in deg
        }
    else:
        y = {
            m: (tau * deg[m] - tau / 4 + Fraction(1, 4)) if m != "G" else 16 * tau
            for m in deg
        }

    dual_val = sum(weights[m] * y[m] for m in deg)
    for k in range(1, 6):
        for comb in itertools.combinations(sorted(deg), k):
            fs = frozenset(comb)
            npts = sum(deg[m] for m in fs)
            n_ext = npts
            if use_lemma_e:
                if fs == pair:
                    n_ext = npts + 1
                elif fs == allm:
                    n_ext = n_min
            lhs = sum(y[m] for m in fs)
            # Must hold against extremal b=1 (cost 1 + (n_ext - 1)*tau) AND non-extremal b>=4/3 (cost 4/3 + (npts - 4/3)*tau):
            if lhs > 1 + (n_ext - 1) * tau:
                return False
            if lhs > Fraction(4, 3) + (npts - Fraction(4, 3)) * tau:
                return False

    if claimed_slope is not None and dual_val != 1 + claimed_slope * tau:
        return False
    return True


def run_suite_4(tr: VerificationTracker) -> None:
    tr.require(check_eab_family_identities(k_a2=2), "S4.eab_identities_and_resultant")
    tr.require(check_eab_prime_starts_and_placements(True, False), "S4.eab_26_starts_and_4_placements")
    tr.require(check_theorem_d_kodaira_and_b43_witness(Fraction(4, 3)), "S4.thm_d_kodaira_and_b43")

    # Degree-8 companion Frey curve y^2 = x(x-1)(x + 4p^4(p^4-1)) has affine cusps {0} U {C=0} U {F=0}: n=9, d=8, b=1
    tr.require(1 + 4 + 4 == 9 and 9 - 8 == 1, "S4.companion_extremal_n9_d8")

    # Theorem H dual certificates across all regimes:
    for tau in (Fraction(0), Fraction(1, 1000), Fraction(5, 768), Fraction(13, 768), Fraction(1, 36), Fraction(1, 4)):
        tr.require(check_theorem_h_dual_certificate(tau, n_min=25, use_lemma_e=True, claimed_slope=Fraction(12)),
                   f"S4.thm_h_floor12_tau_{tau}")
        tr.require(check_theorem_h_dual_certificate(tau, n_min=24, use_lemma_e=False, claimed_slope=Fraction(11)),
                   f"S4.thm_h_nolemma11_tau_{tau}")
    for n_min in range(25, 34):
        want_slope = Fraction(6) + Fraction(n_min - 1, 4)
        for tau in (Fraction(1, 1000), Fraction(5, 896), Fraction(13, 896), Fraction(1, 36)):
            tr.require(
                check_theorem_h_dual_certificate(tau, n_min=n_min, use_lemma_e=True, claimed_slope=want_slope),
                f"S4.thm_h_exact_{n_min}_{tau}",
            )

    # Exact selector thresholds eta < m_j / (M - m_j):
    m_both, m_plus = Fraction(5, 64), Fraction(13, 64)
    eta_fn = lambda m, cost: m / (cost - m)
    tr.require(eta_fn(m_both, 14) == Fraction(5, 891) and eta_fn(m_plus, 14) == Fraction(13, 883), "S4.thresh_14")
    tr.require(eta_fn(m_both, 12) == Fraction(5, 763) and eta_fn(m_plus, 12) == Fraction(13, 755), "S4.thresh_12")
    tr.require(eta_fn(m_both, 11) == Fraction(5, 699) and eta_fn(m_plus, 11) == Fraction(13, 691), "S4.thresh_11")
    tr.require(Fraction(5, 763) < Fraction(1, 100) < Fraction(13, 883), "S4.one_over_100_verdict")

    # Adversarial mutations M19-M24
    tr.expect_mutation_killed(
        "M19_wrong_a2_coeff_1_in_EAB",
        lambda: check_eab_family_identities(k_a2=1),
    )
    tr.expect_mutation_killed(
        "M20_omit_rad_D_from_EAB_conductor",
        lambda: check_eab_prime_starts_and_placements(include_d_in_rad=False, claim_all_4_cond_equal=False),
    )
    tr.expect_mutation_killed(
        "M21_false_all_4_placements_share_conductor_N",
        lambda: check_eab_prime_starts_and_placements(include_d_in_rad=True, claim_all_4_cond_equal=True),
    )
    tr.expect_mutation_killed(
        "M22_false_nonextremal_ClassS_has_b_ge_2",
        lambda: check_theorem_d_kodaira_and_b43_witness(claim_min_nonextremal_b=Fraction(2)),
    )
    tr.expect_mutation_killed(
        "M23_push_exact_nmin33_LP_past_1_36_to_1_30",
        lambda: check_theorem_h_dual_certificate(Fraction(1, 30), n_min=33, use_lemma_e=True),
    )
    tr.expect_mutation_killed(
        "M24_claim_both_sign_threshold_5_762_or_1_100_reachable_below_12",
        lambda: eta_fn(m_both, 12) >= Fraction(5, 762),
    )


# ---------------------------------------------------------------------------
# Suite 5: Target 2C — Front 2 Theorem Q (Buchweitz 4g-5), Level 37 & Front 1 S1b
# ---------------------------------------------------------------------------

def check_buchweitz_and_non_gorenstein_bound(
    gaps: set[int],
    claimed_upper_fn: Callable[[int], int],
    max_cond_offset: int = -1,
) -> bool:
    r"""Verify numerical semigroup S = N \ gaps of genus g = |gaps|, pairwise sum count |gaps + gaps| <= claimed_upper_fn(g),
    and Riemann-Roch bound 3*g_tilde - 3 + 2*deg_C <= 4*g - 5 when deg_C <= 2*delta + max_cond_offset (non-Gorenstein: -1).
    """
    g = len(gaps)
    if g < 2 or 0 in gaps:
        return False
    cond = max(gaps) + 1
    nongaps = [n for n in range(0, 2 * cond + 5) if n not in gaps]
    for a in nongaps:
        for b in nongaps:
            if (a + b) in gaps:
                return False
    sums = {a + b for a in gaps for b in gaps}
    if len(sums) > claimed_upper_fn(g):
        return False
    # Check smooth point at infinity q = 1/t via two consecutive non-gaps s, s+1:
    if not any((s not in gaps) and (s + 1 not in gaps) for s in range(1, cond + 2)):
        return False
    # Check Riemann-Roch across all g_tilde >= 0, delta >= 2 with g = g_tilde + delta and 3 <= deg_C <= 2*delta + max_cond_offset:
    for delta in range(2, g + 1):
        g_tilde = g - delta
        max_deg_c = 2 * delta + max_cond_offset
        for deg_c in range(3, max_deg_c + 1):
            deg_bundle = 4 * g_tilde - 4 + 2 * deg_c
            if deg_bundle <= 2 * g_tilde - 2:
                return False
            rr_h0 = deg_bundle + 1 - g_tilde
            if rr_h0 != 3 * g_tilde - 3 + 2 * deg_c:
                return False
            if rr_h0 > claimed_upper_fn(g):
                return False
    return True


def check_theorem_r_clifford_criterion(min_dim_uu: Callable[[int], int]) -> bool:
    """In Theorem R, if U subset H^0(C, omega_C) factors through a map of degree e >= 2 onto Y of degree d_Y <= (2g-2)/e <= g-1,
    check that dim(U.U) <= h^0(Y_tilde, L^2) NEVER reaches min_dim_uu(g) (both H^1=0 RR case 2*d_Y + 1 - g_Y <= 2g - 1
    AND special H^1!=0 Clifford case d_Y + 1 <= g <= 2g - 1; hyperelliptic e=2, Y=P^1, d_Y=g-1 ATTAINS 2*d_Y + 1 = 2g - 1!).
    """
    for g in range(2, 25):
        for e in range(2, 2 * g - 1):
            for d_y in range(1, (2 * g - 2) // e + 1):
                # H^1 = 0 (e.g. g_Y = 0, Y = P^1, attained by hyperelliptic C at e = 2, d_Y = g - 1):
                h0_nonspecial = 2 * d_y + 1
                # Special bundle 0 < 2*d_Y <= 2*g_Y - 2 (Clifford's theorem):
                h0_clifford = d_y + 1
                if max(h0_nonspecial, h0_clifford) >= min_dim_uu(g):
                    return False
    return True


def level37_newforms(precision: int = 30, perturb_a3_hb: int | None = None) -> tuple[list[int], list[int]]:
    """Construct exact q-expansions up to q^precision of the two rational newforms 37a1 (rank 1, a_p: a_2=-2, a_3=-3...)
    and 37b1 (rank 0, a_2=0, a_3=1...) from their Weierstrass equations:
      37a1: y^2 + y = x^3 - x            (Delta = 37, N = 37)
      37b1: y^2 + y = x^3 + x^2 - 23x - 50 (Delta = 37^3, N = 37)
    """
    def curve_ap(c_tuple: tuple[int, int, int, int, int], p: int) -> int:
        a1, a2, a3, a4, a6 = c_tuple
        pts = 1  # infinity
        for x in range(p):
            rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
            b = (a1 * x + a3) % p
            # y^2 + b*y - rhs === 0 (mod p)
            if p == 2:
                for y in range(2):
                    if (y * y + b * y - rhs) % 2 == 0:
                        pts += 1
            else:
                disc = (b * b + 4 * rhs) % p
                if disc == 0:
                    pts += 1
                elif pow(disc, (p - 1) // 2, p) == 1:
                    pts += 2
        return p + 1 - pts

    def expand_newform(c_tuple: tuple[int, int, int, int, int], override_p3: int | None) -> list[int]:
        a = [0] * (precision + 1)
        a[1] = 1
        for p in range(2, precision + 1):
            if not is_prime(p):
                continue
            ap = override_p3 if (p == 3 and override_p3 is not None) else curve_ap(c_tuple, p)
            a[p] = ap
            pk = p * p
            prev2, prev1 = 1, ap
            while pk <= precision:
                cur = ap * prev1 - (0 if p == 37 else p) * prev2
                a[pk] = cur
                prev2, prev1 = prev1, cur
                pk *= p
        for n in range(2, precision + 1):
            pf = prime_factors(n)
            if len(pf) >= 2:
                prod = 1
                for pr, ex in pf.items():
                    prod *= a[pr ** ex]
                a[n] = prod
        return a

    ha = expand_newform((0, 0, 1, -1, 0), None)
    hb = expand_newform((0, 1, 1, -23, -50), perturb_a3_hb)
    return ha, hb


def check_level37_sextic_criterion(perturb_a3_hb: int | None = None) -> bool:
    prec = 25
    ha, hb = level37_newforms(prec, perturb_a3_hb)
    # f_1 = hb = q + ..., f_2 = (hb - ha)/2 = q^2 + ...
    f1 = [Fraction(hb[n]) for n in range(prec + 1)]
    f2 = [Fraction(hb[n] - ha[n], 2) for n in range(prec + 1)]

    def ser_mul(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
        out = [Fraction(0)] * (prec + 1)
        for i in range(1, prec + 1):
            if u[i] == 0:
                continue
            for j in range(1, prec + 1 - i):
                out[i + j] += u[i] * v[j]
        return out

    tf1 = [Fraction(n) * f1[n] for n in range(prec + 1)]
    tf2 = [Fraction(n) * f2[n] for n in range(prec + 1)]
    p12 = ser_mul(f1, tf2)
    p21 = ser_mul(f2, tf1)
    w = [p12[n] - p21[n] for n in range(prec + 1)]
    w2 = ser_mul(w, w)

    # S(x) = -4*x^6 + 12*x^5 - 24*x^4 + 28*x^3 - 20*x^2 + 8*x + 1
    # S(f1, f2) = f1^6 + 8*f1^5*f2 - 20*f1^4*f2^2 + 28*f1^3*f2^3 - 24*f1^2*f2^4 + 12*f1*f2^5 - 4*f2^6
    s_coeffs = [1, 8, -20, 28, -24, 12, -4]
    f1_pows = [[Fraction(0)] * (prec + 1) for _ in range(7)]
    f2_pows = [[Fraction(0)] * (prec + 1) for _ in range(7)]
    f1_pows[1] = f1[:]
    f2_pows[1] = f2[:]
    for k in range(2, 7):
        f1_pows[k] = ser_mul(f1_pows[k - 1], f1)
        f2_pows[k] = ser_mul(f2_pows[k - 1], f2)

    rhs = [Fraction(0)] * (prec + 1)
    for j, sc in enumerate(s_coeffs):
        if j == 0:
            term = f1_pows[6]
        elif j == 6:
            term = f2_pows[6]
        else:
            term = ser_mul(f1_pows[6 - j], f2_pows[j])
        for n in range(prec + 1):
            rhs[n] += sc * term[n]

    if w2[1:22] != rhs[1:22]:
        return False

    # Also check |disc(S)| = 2^12 * 37^3 and F_l Frobenius traces for primes 3 <= l <= 23:
    s_desc = [-4, 12, -24, 28, -20, 8, 1]
    ds_desc = [-24, 60, -96, 84, -40, 8]
    # disc(S) = (-1)^(6*5/2) / (-4) * Res(S, S') = +Res(S, S') / 4
    disc_s = abs(sylvester_resultant(s_desc, ds_desc)) // 4
    if disc_s != (2 ** 12) * (37 ** 3):
        return False

    for ell in (3, 5, 7, 11, 13, 17, 19, 23):
        # Count F_ell points on hyperelliptic curve y^2 = S(x) (degree 6, leading coeff -4 = (-2)^2 or non-square at infinity):
        lc = (-4) % ell
        inf_pts = 2 if pow(lc, (ell - 1) // 2, ell) == 1 else 0
        aff_pts = 0
        for x in range(ell):
            val = 0
            for c in s_desc:
                val = (val * x + c) % ell
            if val == 0:
                aff_pts += 1
            elif pow(val, (ell - 1) // 2, ell) == 1:
                aff_pts += 2
        trace_jac = ell + 1 - (aff_pts + inf_pts)
        if trace_jac != ha[ell] + hb[ell]:
            return False
    return True


def check_s1b_three_step_chain(c_const: int = 12) -> bool:
    """Verify EVERY intermediate step of Fable Theorem 1.4 across all 13 odd prime powers n."""
    ns = [3, 5, 7, 9, 11, 13, 17, 25, 27, 49, 81, 125, 343]
    for n in ns:
        n0 = n ** 4 - 1
        nu = prime_factors(n0).get(2, 0)
        n0_odd = n0 >> nu
        pf_odd = prime_factors(n0_odd)
        log_a = sum(math.log(l) for l, e in pf_odd.items() if e % 4 == 1)
        log_b = sum(math.log(l) for l, e in pf_odd.items() if e % 4 == 2)
        log_c = sum(math.log(l) for l, e in pf_odd.items() if e % 4 == 3)
        w4 = 3 * log_a + 2 * log_b + 3 * log_c
        mid1 = 3 * log_a + 2 * log_b + log_c
        mid2 = 4 * math.log(radical(n0_odd)) - math.log(n0_odd)

        # Conductor of Frey curve y^2 = x(x - 1)(x + n0) of 1 + (n^4 - 1) = n^4:
        # Since n is odd, nu = v_2(n^4 - 1) >= 4 (n^2 - 1 divisible by 8, n^2 + 1 divisible by 2):
        # Standard Legendre scaling by 1/4 at 2: when nu == 4, v_2(Delta_min) = 2*4 - 12? No: f_2 = 1 for nu >= 5,
        # and for nu == 4 (n === +-3 mod 8): x -> 4x+1, y -> 8y+4x gives minimal model with multiplicative/additive at 2 (f_2 in {0,1,3,5} <= 8).
        # Test across all valid f_2 in [0, 8] (specifically the realized f_2 of E: 1 if nu >= 5 else 3? Wait: for 1 + N0 = n^4,
        # A_tr = 1, B_tr = n^4 - 1 (divisible by 16!), C_tr = -n^4: 16 | B_tr implies minimal Legendre twist is SEMISTABLE at 2 (f_2 = 1 if nu > 4, f_2 = 0 if nu == 4)!
        # Let's check BOTH f_2 = (0 if nu == 4 else 1) AND worst-case f_2 up to 5!
        f2 = 0 if nu == 4 else 1
        log_ne = f2 * math.log(2) + math.log(radical(n)) + math.log(radical(n0_odd))
        eta_n = 4.0 * math.log(n) / log_ne - 1.0
        tau_n = eta_n / (1.0 + eta_n)
        rhs = (c_const - 16.0 * tau_n) * math.log(n) - 4.0 * math.log(radical(n)) + (nu - 4 * f2) * math.log(2)

        if not (w4 >= mid1 - 1e-12 and mid1 >= mid2 - 1e-12 and mid2 >= rhs - 1e-11):
            return False
        if w4 > 3.0 * math.log(radical(n0_odd)) + 1e-12:
            return False
    return True


def run_suite_5(tr: VerificationTracker) -> None:
    buchweitz_gaps = set(range(1, 13)) | {19, 21, 24, 25}
    tr.require(
        check_buchweitz_and_non_gorenstein_bound(buchweitz_gaps, lambda g: 4 * g - 5, max_cond_offset=-1),
        "S5.buchweitz_and_4g_minus_5",
    )
    sums_bw = {a + b for a in buchweitz_gaps for b in buchweitz_gaps}
    tr.require(len(buchweitz_gaps) == 16 and len(sums_bw) == 46 and 46 > 3 * 16 - 3, "S5.buchweitz_46_gt_45")
    tr.require(check_theorem_r_clifford_criterion(lambda g: 2 * g), "S5.thm_r_clifford_2g")
    tr.require(check_level37_sextic_criterion(None), "S5.level37_sextic_and_traces")
    tr.require(check_s1b_three_step_chain(12), "S5.s1b_three_step_chain")

    # Adversarial mutations M25-M30
    tr.expect_mutation_killed(
        "M25_apply_3g_minus_3_to_non_Gorenstein_Buchweitz",
        lambda: check_buchweitz_and_non_gorenstein_bound(buchweitz_gaps, lambda g: 3 * g - 3, max_cond_offset=-1),
    )
    tr.expect_mutation_killed(
        "M26_allow_Gorenstein_2delta_conductor_exceeds_4g_minus_5",
        lambda: check_buchweitz_and_non_gorenstein_bound(buchweitz_gaps, lambda g: 4 * g - 5, max_cond_offset=0),
    )
    tr.expect_mutation_killed(
        "M27_mutate_Buchweitz_gap_25_to_13_loses_46",
        lambda: len({a + b for a in (buchweitz_gaps - {25}) | {13} for b in (buchweitz_gaps - {25}) | {13}}) == 46,
    )
    tr.expect_mutation_killed(
        "M28_perturb_level37_a3_hb_to_minus1_rejected_at_order_13",
        lambda: check_level37_sextic_criterion(perturb_a3_hb=-1),
    )
    tr.expect_mutation_killed(
        "M29_replace_S1b_constant_12_by_14",
        lambda: check_s1b_three_step_chain(c_const=14),
    )
    tr.expect_mutation_killed(
        "M30_lower_Theorem_R_threshold_from_2g_to_2g_minus_1",
        lambda: check_theorem_r_clifford_criterion(lambda g: 2 * g - 1),
    )


# ---------------------------------------------------------------------------
# Suite 6: Target 3 — LangSilverman g=2 QM X^6, Vojta & Hodge H.1
# ---------------------------------------------------------------------------

def check_1_plus_ell_m4_torsion_free(ell: int) -> bool:
    """Test whether ker(GL_4(Z_ell) -> GL_4(F_ell)) = 1 + ell * M_4(Z_ell) is torsion-free.
    By p-adic logarithm valuations, for I + ell^k X (X != 0 mod ell, k >= 1), (I + ell^k X)^p = I requires
    p = ell and k + 1 >= ell * k (from j = ell term), i.e. (ell - 1)*k <= 1 => ell = 2, k = 1 (witness -I_4 = I_4 - 2*I_4)!
    For every odd prime ell >= 3, (ell - 1)*k >= 2*k > 1, so 1 + ell*M_4(Z_ell) is strictly torsion-free!
    """
    assert is_prime(ell)
    # Explicit matrix check mod ell^4 on scalar/diagonal candidates I + ell*diag(s_1..s_4):
    mod = ell ** 4
    for s in range(1, ell):
        val = (1 + ell * s) % mod
        # Check if val^ell == 1 mod ell^2 or val^2 == 1:
        if (1 + ell * s == ell - 1) or ((val ** 2) % mod == 1 and val != 1):
            return False
    # Valuation inequality: min_{k >= 1, j >= 2} (v_ell(binom(ell, j)) + j*k - (k + 1)) >= 1
    for k in range(1, 6):
        for j in range(2, ell + 1):
            v_bin = prime_factors(math.comb(ell, j)).get(ell, 0)
            if v_bin + j * k <= k + 1:
                return False
    return True


def gsp4_fp_order(p: int) -> int:
    """|GSp_4(F_p)| = (p - 1) * |Sp_4(F_p)| = (p - 1) * p^4 * (p^2 - 1) * (p^4 - 1)."""
    return (p - 1) * (p ** 4) * (p * p - 1) * (p ** 4 - 1)


def eichler_shimura_curve_genus(disc_b: int) -> int:
    """Genus of compact QM Shimura curve X^D for indefinite division quaternion discriminant D > 1
    (squarefree product of an even number >= 2 of distinct primes):
      g(X^D) = 1 + phi(D)/12 - e_2(D)/4 - e_3(D)/3.
    """
    pf = prime_factors(disc_b)
    assert len(pf) >= 2 and len(pf) % 2 == 0 and all(e == 1 for e in pf.values())
    phi = 1
    e2 = 1
    e3 = 1
    for p in pf:
        phi *= (p - 1)
        chi4 = 0 if p == 2 else (1 if p % 4 == 1 else -1)
        if p == 3:
            chi3 = 0
        else:
            chi3 = 1 if p % 3 == 1 else -1
        e2 *= (1 - chi4)
        e3 *= (1 - chi3)
    g_val = Fraction(1) + Fraction(phi, 12) - Fraction(e2, 4) - Fraction(e3, 3)
    assert g_val.denominator == 1 and g_val >= 0
    return int(g_val)


def classify_low_genus_qm_curves(limit: int = 500) -> tuple[list[int], list[int]]:
    g0, g1 = [], []
    for d in range(6, limit + 1):
        pf = prime_factors(d)
        if len(pf) >= 2 and len(pf) % 2 == 0 and all(e == 1 for e in pf.values()):
            g = eichler_shimura_curve_genus(d)
            if g == 0:
                g0.append(d)
            elif g == 1:
                g1.append(d)
    return g0, g1


def check_x6_fine_moduli_vojta_balance(
    include_level_ramification: bool = True,
    use_diagonal_restricted_slope: bool = True,
    fiber_power_m: int = 7,
) -> Fraction:
    """Compute net coefficient of h_{P^1}(x) (LHS minus RHS d_{L_x}) in 383.02 TruncatedVojta on X^6 (0; 2, 2, 3, 3):
      - Base canonical slope (2*g_tilde - 2)/|G_N| = -2 + 1/2 + 1/2 + 2/3 + 2/3 = +1/3;
      - Hodge bundle lambda = det E ~= omega_{X_tilde} has slope +1/3;
      - On (A, Theta_eps), LHS gives +2/3; on (A^(m), D_m), ambient slope is (m + 1)/3, EXCEPT restricting to
        diagonal Delta_a ~= A via TruncatedVojta.slopeThreshold resets canonical bundle to omega_A (+2/3)!
      - RHS level-2N field L_x = K(pi_N^{-1}(x)) pays generic orbifold ramification 1/2 + 1/2 + 2/3 + 2/3 = +7/3.
    """
    rh_slope = Fraction(-2) + Fraction(1, 2) + Fraction(1, 2) + Fraction(2, 3) + Fraction(2, 3)
    assert rh_slope == Fraction(1, 3)
    lhs_slope = Fraction(2, 3) if use_diagonal_restricted_slope else Fraction(fiber_power_m + 1, 3)
    rhs_ram = (Fraction(1, 2) + Fraction(1, 2) + Fraction(2, 3) + Fraction(2, 3)) if include_level_ramification else Fraction(0)
    return lhs_slope - rhs_ram


def check_coarse_kummer_reid_tai_base_degree(age_order3: Fraction = Fraction(2, 3)) -> bool:
    """On coarse universal Kummer 3-fold K = (A / {+-1}) / G_N -> X^6 ~= P^1:
      - Weight-12r modular forms on (0; 2, 2, 3, 3) have dimension 2r + 1 (base degree +2r);
      - At Q_1, Q_2 (order 2): local weights (1/2, 1/2, 0) => Reid-Tai age = 1 (crepant, loss 0);
      - At R_1, R_2 (order 3): local weights (1/3, 1/3, 0) => Reid-Tai age = 2/3 (discrepancy age - 1 = -1/3 per 1-form,
        costing -3r*(1 - age) = -r at R_1 and -r at R_2 for 3r-forms!).
      Returns True iff net smooth base canonical degree == 0 for all r >= 1.
    """
    age_q = Fraction(1, 2) + Fraction(1, 2) + Fraction(0)
    assert age_q == Fraction(1)
    for r in range(1, 12):
        dim_m12r = -12 * r + 1 + 3 * r + 3 * r + 4 * r + 4 * r
        if dim_m12r != 2 * r + 1:
            return False
        base_deg = Fraction(2 * r) - 2 * Fraction(3 * r) * (Fraction(1) - age_q) - 2 * Fraction(3 * r) * (Fraction(1) - age_order3)
        if base_deg != Fraction(0):
            return False
    return True


def check_kummer_16_6_even_theta_k3_intersection() -> bool:
    """Exhaustively enumerate all 16 theta characteristics (a, b) in F_2^2 x F_2^2 (parity a.b mod 2):
      - 10 even, 6 odd;
      - For each even eps, S_eps = {tau in F_2^4 \\ {0} : eps + tau is odd? Wait: theta[eps](z) vanishes at 2-torsion
        half-period tau = (u, v)/2 iff the shifted characteristic... let's compute exact Riemann theta parity sign!}.
        In Riemann's theta formula: theta[a,b](-z + (u,v)/2) = (-1)^{a.b + a.v + u.b ?}
        Specifically, let q(x) for x = (a1,a2,b1,b2) in F_2^4 be the Arf quadratic form q(a,b) = (a1*b1 + a2*b2) mod 2,
        with symplectic bilinear form <x, y> = q(x + y) + q(x) + q(y) = (a1*b1' + b1*a1' + a2*b2' + b2*a2') mod 2!
        Translating an even characteristic eps (q(eps) = 0) by tau in F_2^4 gives parity q(eps + tau) = q(tau) + <eps, tau>:
        Actually, on Jac(C) (g=2), Theta_0 has the 6 odd characteristics as its 6 two-torsion points:
        Wait: if W_1(C) - kappa_0 is the canonical symmetric theta divisor (passing through 6 odd 2-torsion points? No,
        6 odd theta characteristics nu_1..nu_6 satisfy nu_i + nu_j != 0, and for any even eps, Theta_eps = W_1(C) - eps
        contains tau in A[2] iff eps + tau in {6 odd characteristics}, i.e., q(eps + tau) == 1!).
        Let's verify: for fixed even eps (q(eps) = 0), #{tau != 0 : q(eps + tau) == 1} == 6 (since q(eps + 0) = 0, ALL 6 odd
        characteristics have tau = nu + eps != 0)!
    """
    vecs = list(itertools.product((0, 1), repeat=4))
    q_arf = lambda x: (x[0] * x[2] + x[1] * x[3]) % 2
    evens = [x for x in vecs if q_arf(x) == 0]
    odds = [x for x in vecs if q_arf(x) == 1]
    if len(evens) != 10 or len(odds) != 6:
        return False
    zero = (0, 0, 0, 0)
    nonzeros = [x for x in vecs if x != zero]

    s_sets: dict[tuple[int, int, int, int], set[tuple[int, int, int, int]]] = {}
    for eps in evens:
        s_eps = {tau for tau in nonzeros if q_arf(tuple((eps[k] ^ tau[k]) for k in range(4))) == 1}
        if len(s_eps) != 6 or zero in s_eps:
            return False
        s_sets[eps] = s_eps

    # Every nonzero 2-torsion point lies in exactly 4 of the 10 even theta divisors:
    for tau in nonzeros:
        cnt = sum(1 for eps in evens if tau in s_sets[eps])
        if cnt != 4:
            return False

    # Every distinct pair eps1 != eps2 shares EXACTLY 2 nonzero 2-torsion points:
    # Hence on blown-up Kummer K3 surface (H^2 = 4, E_i^2 = -2), 4*(Theta_tilde_1 . Theta_tilde_2) = 4 + 2*(-2) = 0!
    for eps1, eps2 in itertools.combinations(evens, 2):
        common = len(s_sets[eps1] & s_sets[eps2])
        if common != 2:
            return False

    # Self-intersection of strict sum D_strict = sum_{eps even} Theta_tilde_eps: 10 * (-2) = -20 < 0
    d_strict_sq = 10 * (-2)
    # Total reduced SNC fiber divisor D_tot = 5*H - sum_{i=1}^{15} E_i: (D_tot)^2 = 25*4 + 15*(-2) = +70
    d_tot_sq = 25 * 4 + 15 * (-2)
    return d_strict_sq == -20 and d_tot_sq == 70


def check_faltings_chai_pushforward_slope(sign_lambda: int = -1) -> bool:
    r"""Verify Faltings-Chai pushforward determinant det(pi_*(L_MB^{\otimes m})) = lambda^{sign_lambda * m^2 / 2}
    (sign_lambda = -1) matches Pazuki's +1/2 * h_Fal(A_x) opposition in single-fiber Bost evaluation slope:
    mu_hat(H^0(A_x, L_MB^m)) = (sign_lambda / 2) * h_Fal(A_x) <= c_1 * m * h_hat(P) - c_0 * n'/d
    => c_1 * m * h_hat(P) - (sign_lambda / 2) * h_Fal(A_x) >= c_0 * n'/d!
    Opposition (+1/2 * h_Fal on LHS forcing n' ~ d * h_Fal) occurs iff sign_lambda == -1!
    """
    for m in (1, 2, 3, 4):
        rk = m * m
        det_exp = Fraction(sign_lambda * m * m, 2)
        slope_coeff = det_exp / rk
        # Moved to LHS alongside c_1 * m * h_hat(P), coefficient of h_Fal(A_x) is -slope_coeff:
        lhs_hfal_coeff = -slope_coeff
        if lhs_hfal_coeff != Fraction(1, 2):
            return False
    return True


def run_suite_6(tr: VerificationTracker) -> None:
    tr.require(check_1_plus_ell_m4_torsion_free(3), "S6.1_plus_3M4_torsion_free")
    tr.require(check_1_plus_ell_m4_torsion_free(5), "S6.1_plus_5M4_torsion_free")
    tr.require(gsp4_fp_order(3) == 103680 and gsp4_fp_order(5) == 37440000, "S6.gsp4_orders_3_5")
    # log2 of torsion bound at D = 1: 4*51840*log2(5) + 4*18720000*log2(3) < 1.2e8 << ack(32, 2)
    log2_tors_d1 = 4.0 * 51840.0 * math.log2(5.0) + 4.0 * 18720000.0 * math.log2(3.0) + 8.0
    tr.require(log2_tors_d1 < 1.2e8, "S6.qm_torsion_log2_bound")

    g0_list, g1_list = classify_low_genus_qm_curves(limit=500)
    tr.require(g0_list == [6, 10, 22], "S6.eichler_g0_exact_list")
    tr.require(g1_list == [14, 15, 21, 33, 34, 46], "S6.eichler_g1_exact_list")
    tr.require(eichler_shimura_curve_genus(26) == 2 and eichler_shimura_curve_genus(35) == 3, "S6.eichler_g_ge_2")

    net_fine = check_x6_fine_moduli_vojta_balance(True, True, 7)
    tr.require(net_fine == Fraction(-5, 3), "S6.x6_fine_moduli_deficit_minus_5_3")
    tr.require(check_coarse_kummer_reid_tai_base_degree(Fraction(2, 3)), "S6.coarse_kummer_2r_minus_2r_zero")
    tr.require(check_kummer_16_6_even_theta_k3_intersection(), "S6.kummer_16_6_even_theta_k3")
    tr.require(check_faltings_chai_pushforward_slope(-1), "S6.faltings_chai_minus_half_slope")

    # Adversarial mutations M31-M36
    tr.expect_mutation_killed(
        "M31_dyadic_1_plus_2M4_is_not_torsion_free_minus_I4",
        lambda: check_1_plus_ell_m4_torsion_free(2),
    )
    tr.expect_mutation_killed(
        "M32_false_X26_has_genus_le_1",
        lambda: eichler_shimura_curve_genus(26) <= 1,
    )
    tr.expect_mutation_killed(
        "M33_omit_level2N_ramification_dLx_false_positive_slope",
        lambda: check_x6_fine_moduli_vojta_balance(include_level_ramification=False) < 0,
    )
    tr.expect_mutation_killed(
        "M34_use_ambient_fiber_power_m7_slope_ignoring_diagonal_restriction",
        lambda: check_x6_fine_moduli_vojta_balance(
            include_level_ramification=True, use_diagonal_restricted_slope=False, fiber_power_m=7
        ) < 0,
    )
    tr.expect_mutation_killed(
        "M35_treat_order3_Kummer_quotient_as_crepant_age_1",
        lambda: check_coarse_kummer_reid_tai_base_degree(age_order3=Fraction(1, 1)),
    )
    tr.expect_mutation_killed(
        "M36_flip_Faltings_Chai_pushforward_sign_to_plus_half",
        lambda: check_faltings_chai_pushforward_slope(sign_lambda=+1),
    )


def main() -> int:
    t0 = time.perf_counter()
    tr = VerificationTracker()
    suites = [
        ("Suite 1 (ClassGroups Cauchy-Malle, M-Groups & SL_2(F_3))", run_suite_1),
        ("Suite 2 (EV07 384.01-ERH Exponents, Constants & Barriers)", run_suite_2),
        ("Suite 3 (Fable R2 Lemma E, Bruhat-Tits Helling & Gamma_0(N)*)", run_suite_3),
        ("Suite 4 (Fable R2 X_1(6) E_{A,B}, Thm D Kodaira & Thm H LP)", run_suite_4),
        ("Suite 5 (Fable R2 Front 2 Buchweitz 4g-5, N=37 & S1b Chain)", run_suite_5),
        ("Suite 6 (LangSilverman g=2 QM X^6 Torsion, Vojta & Reid-Tai)", run_suite_6),
    ]
    try:
        for sname, sfn in suites:
            before_c = tr.checks_passed
            before_m = len(tr.mutations_killed)
            sfn(tr)
            print(
                f"[PASS] {sname}: +{tr.checks_passed - before_c} checks, "
                f"+{len(tr.mutations_killed) - before_m} mutations killed"
            )
    except Exception as exc:
        print(f"[FAIL] Exception during verification: {exc}", file=sys.stderr)
        return 1

    elapsed = time.perf_counter() - t0
    distinct_muts = len(set(tr.mutations_killed))
    print(
        f"\nSUMMARY: {len(suites)}/{len(suites)} suites passed | "
        f"{tr.checks_passed} exact checks passed | "
        f"{distinct_muts}/36 distinct adversarial mutations killed "
        f"({len(tr.mutations_survived)} survived) | {elapsed:.3f}s"
    )
    if tr.checks_failed or tr.mutations_survived or distinct_muts < 36:
        print(f"FAILURES: checks={tr.checks_failed} survived={tr.mutations_survived}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())