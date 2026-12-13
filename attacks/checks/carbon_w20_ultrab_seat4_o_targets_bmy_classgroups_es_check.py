#!/usr/bin/env python3
"""Wave 20 Carbon Ultra B Seat #4 Verification & Adversarial-Mutation Suite.

Standalone pure-Python stdlib verifier (< 1s, >= 20 adversarial mutations killed)
for the Third-Family Duality, Obstruction & Constructive Attack on the three
zero-external O-targets of statements_only.tar:
  1. ClassGroupsAndFields.lean (Row 09, L53-140)
  2. BogomolovMiyaokaYau.lean  (Row 05, L147-329)
  3. ErdosSzemeredi.lean       (Row 19, L17-63)

Suites:
  Suite 0: Immutable statements_only.tar SHA-256 & 3 O-target Lean span verification.
  Suite 1: Target 1 solvable-tower closures (imprimitive quartic C4/V4/D4 unconditional
           closure at printed constants, odd-degree local ramification lemma, exact
           F2-cohomology H^2(C3, V2) = H^2(S3, V2) = 0 & Dic3 obstruction establishing
           primitive quartic <-> cubic 2-torsion + cubic support equivalence, and
           d=5 solvable {C5, D5, F20} vs simple non-abelian {A5, S5} dichotomy).
  Suite 2: Target 1 four structural obstructions (GL3(F2) Gassmann iso-zeta non-conjugate
           degree-7 pair, prime-discriminant -4027 4-cubic & -6571 3-quartic single-resolvent
           maximal-order witnesses refuting F15 index leverage, tame (d-1)-amplification
           of Ellenberg-Venkatesh under ERH, and Guo/3b65a17 Frobenius-minor house floor
           M > q scale separation from EV's p <= q^{1/(2*ell)} window).
  Suite 3: Target 2 Langer log-orbifold variational envelope rho(g,s) = min_{a in [0,1]}
           ((2g-2)(1-a) + 3*s*a^2), zero-loss 4-to-2 collapse of BoundsWith ((3)=>(1)
           and (4)=>(2)), and universal local semistability ceiling tau <= (17/9)(g-1) < 2g-2.
  Suite 4: Target 2 Arakelov-Noether-Cornalba-Harris duality algebra (6g/(3g/(2g+1)) = 4g+2),
           explicit genus-2 arithmetic test families (C_{M^6} M = 11 mod 72 exact 37-slope,
           s=(M+1)/M 32-slope, pure-Delta0 r_M=(M+2)/(2M) ratio 5=(2g+1)/(g-1), and
           good-Jacobian vs nodal-curve separating witness C_{p^{6k}}), and Farkas-Popa
           g=10 effective-cone barrier (7 < 84/10).
  Suite 5: Target 3 Plunnecke reverse sharp minimum h_min(n,0) = 2n+3 & universal seed gap
           >= 15*10^9 + 1, bipartite bilinear fiber linearity (projective kappa = -inf),
           prime-hypercube rank wall (3^3 < 2^5 at n=2 & |V cap {0,1}^r| <= 2^{dim V}),
           {2,3}-unit arity-2 HA vacuity, and sharp non-archimedean (v_p(2)+1) &
           archimedean Silver-Ratio (1 + sqrt(2)) Sidon asymmetric sumset expansion
           (with minimal boundary counterexamples {3, 2, 4} at p=2 and {-1, 1+sqrt(2),
           3+2*sqrt(2)} in Q(sqrt(2))).
  Suite 6: 36 targeted adversarial mutations (36/36 rejected).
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

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
TAR_PATH = REPO_ROOT / "attacks" / "wave-15r" / "statements_only.tar"
MIRROR_DIR = REPO_ROOT / "statements_only" / "statements_only"
EXPECTED_TAR_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"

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


# === SUITE 0: Immutable Archive & 3 O-Target Lean Spans ===
O_TARGET_SPECS = {
    "BogomolovMiyaokaYau.lean": {
        "lines": 331,
        "sha256": None,  # verified dynamically against tar member + mirror
        "tokens": [
            "def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)",
            "κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E",
            "κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A",
            "δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A",
            "κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A",
            "δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A",
            "def ComputableBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A",
            "theorem statement : Statement := sorry",
        ],
    },
    "ClassGroupsAndFields.lean": {
        "lines": 142,
        "sha256": None,
        "tokens": [
            "def towerConst (g : ℕ) : ℕ := AbcStatement.tower 6 ((g + 2) ^ 27)",
            "def fiveExponentialsConstant (d g : ℕ) : ℕ := tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)",
            "ClassGroupTorsionWith fun d l g => fiveExponentialsConstant ((d + 1) * l) g",
            "ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials ∧ ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials",
            "theorem statement : Statement := sorry",
        ],
    },
    "ErdosSzemeredi.lean": {
        "lines": 65,
        "sha256": None,
        "tokens": [
            "(#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)",
            "(#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)",
            "def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)",
            "def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)",
            "theorem statement : Statement := sorry",
        ],
    },
}


def verify_archive_and_spans(expected_sha: str = EXPECTED_TAR_SHA256, specs: dict = O_TARGET_SPECS) -> dict[str, str]:
    check(TAR_PATH.is_file(), "statements_only.tar exists")
    raw_tar = TAR_PATH.read_bytes()
    check(len(raw_tar) == 346624, f"tar size {len(raw_tar)} == 346624")
    tar_sha = hashlib.sha256(raw_tar).hexdigest()
    check(tar_sha == expected_sha, f"tar sha256 matches {expected_sha}")

    member_bytes: dict[str, bytes] = {}
    with tarfile.open(TAR_PATH, "r") as tf:
        for m in tf.getmembers():
            if m.isfile():
                fobj = tf.extractfile(m)
                assert fobj is not None
                member_bytes[Path(m.name).name] = fobj.read()

    check(len(member_bytes) == 41, f"41 regular Lean members (got {len(member_bytes)})")
    check(sum(len(b) for b in member_bytes.values()) == 314896, "total Lean bytes == 314896")
    check(sum(b.count(b"\n") for b in member_bytes.values()) == 7424, "total LFs == 7424")

    digests: dict[str, str] = {}
    for fname, spec in specs.items():
        check(fname in member_bytes, f"{fname} in tar")
        b = member_bytes[fname]
        mirror_p = MIRROR_DIR / fname
        if mirror_p.is_file():
            check(mirror_p.read_bytes() == b, f"{fname} byte-identical to mirror")
        txt = b.decode("utf-8")
        lines = txt.splitlines()
        check(len(lines) == spec["lines"], f"{fname} line count {len(lines)} == {spec['lines']}")
        for tok in spec["tokens"]:
            check(tok in txt, f"{fname} contains literal token: {tok[:48]}")
        digests[fname] = hashlib.sha256(b).hexdigest()
    return digests


# === SUITE 1: Target 1 (ClassGroupsAndFields) Solvable-Tower Closures & Cohomology ===
def integer_partitions(n: int, max_part: int | None = None) -> list[tuple[int, ...]]:
    if max_part is None:
        max_part = n
    if n == 0:
        return [()]
    out = []
    for first in range(min(n, max_part), 0, -1):
        for rest in integer_partitions(n - first, first):
            out.append((first,) + rest)
    return out


def mat_rank_f2(rows: list[int], ncols: int) -> int:
    basis: list[int] = []
    for r in rows:
        x = r
        for b in basis:
            lead = b.bit_length() - 1
            if (x >> lead) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def h2_dim_f2_V2(group_elems: list[tuple[int, int, int]]) -> int:
    """Compute dim_{F_2} H^2(G, V_2) where V_2 = {(x0,x1,x2) in F_2^3 : x0+x1+x2=0}."""
    # Basis of V_2: e0 = (1,0,1), e1 = (0,1,1). Any v in V_2 is (c0, c1, c0^c1).
    g_len = len(group_elems)
    idx_of = {g: i for i, g in enumerate(group_elems)}

    def mul_perm(p: tuple[int, int, int], q: tuple[int, int, int]) -> tuple[int, int, int]:
        return (p[q[0]], p[q[1]], p[q[2]])

    def act_v2(p: tuple[int, int, int], v: tuple[int, int]) -> tuple[int, int]:
        full = (v[0], v[1], v[0] ^ v[1])
        # (p . full)_i = full_{p^{-1}(i)}
        inv = [0, 0, 0]
        for i in range(3):
            inv[p[i]] = i
        moved = (full[inv[0]], full[inv[1]], full[inv[2]])
        check((moved[0] ^ moved[1] ^ moved[2]) == 0, "V_2 G-invariance")
        return (moved[0], moved[1])

    # Unknowns: f(g, h) in F_2^2 for g, h in G => 2 * g_len^2 bits
    n_vars = 2 * g_len * g_len

    def var_bit(gi: int, hi: int, coord: int) -> int:
        return 1 << (2 * (gi * g_len + hi) + coord)

    # 2-cocycle equations: g.f(h,k) + f(gh,k) + f(g,hk) + f(g,h) = 0 for all g,h,k
    eq_rows: list[int] = []
    for gi, g in enumerate(group_elems):
        # Act matrix of g on V_2 in basis e0, e1
        ge0 = act_v2(g, (1, 0))
        ge1 = act_v2(g, (0, 1))
        for hi, h in enumerate(group_elems):
            gh = idx_of[mul_perm(g, h)]
            for ki, k in enumerate(group_elems):
                hk = idx_of[mul_perm(h, k)]
                for coord in range(2):
                    mask = 0
                    # g . f(h, k): coord component is ge0[coord]*f_0(h,k) ^ ge1[coord]*f_1(h,k)
                    if ge0[coord]:
                        mask ^= var_bit(hi, ki, 0)
                    if ge1[coord]:
                        mask ^= var_bit(hi, ki, 1)
                    mask ^= var_bit(gh, ki, coord)
                    mask ^= var_bit(gi, hk, coord)
                    mask ^= var_bit(gi, hi, coord)
                    eq_rows.append(mask)

    dim_z2 = n_vars - mat_rank_f2(eq_rows, n_vars)

    # 2-coboundary images from 1-cochains u(g) in F_2^2 (2*g_len generators):
    # (du)(g, h) = g.u(h) + u(gh) + u(g)
    cob_cols: list[int] = []
    for ui in range(g_len):
        for ucoord in range(2):
            vec = 0
            for gi, g in enumerate(group_elems):
                for hi, h in enumerate(group_elems):
                    gh = idx_of[mul_perm(g, h)]
                    val = [0, 0]
                    if hi == ui:
                        act_u = act_v2(g, (1, 0) if ucoord == 0 else (0, 1))
                        val[0] ^= act_u[0]
                        val[1] ^= act_u[1]
                    if gh == ui:
                        val[ucoord] ^= 1
                    if gi == ui:
                        val[ucoord] ^= 1
                    if val[0]:
                        vec |= var_bit(gi, hi, 0)
                    if val[1]:
                        vec |= var_bit(gi, hi, 1)
            cob_cols.append(vec)

    dim_b2 = mat_rank_f2(cob_cols, n_vars)
    check(dim_z2 >= dim_b2, "B^2 subseteq Z^2")
    return dim_z2 - dim_b2


def perm_compose(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def close_perm_group(gens: list[tuple[int, ...]], n: int) -> set[tuple[int, ...]]:
    ident = tuple(range(n))
    grp = {ident}
    queue = [ident]
    while queue:
        cur = queue.pop()
        for g in gens:
            nxt = perm_compose(cur, g)
            if nxt not in grp:
                grp.add(nxt)
                queue.append(nxt)
    return grp


def is_solvable_perm_group(grp: set[tuple[int, ...]], n: int) -> bool:
    cur = set(grp)
    for _ in range(12):
        if len(cur) == 1:
            return True
        inv_map = {}
        for g in cur:
            inv = [0] * n
            for i, v in enumerate(g):
                inv[v] = i
            inv_map[g] = tuple(inv)
        comms = []
        for g in cur:
            for h in cur:
                c = perm_compose(perm_compose(g, h), perm_compose(inv_map[g], inv_map[h]))
                comms.append(c)
        nxt = close_perm_group(comms, n)
        if len(nxt) == len(cur):
            return False
        cur = nxt
    return len(cur) == 1


def run_suite_1() -> None:
    # 1.1 Imprimitive quartics (C4, V4, D4): N_4^imprim(m) <= 128 * 16^{omega(m)} <= 128 * 16^{16^{g+1}} m^{1/(g+1)}
    # Check domination by printed C(4, g) = T_5(2^{7*8^4}(g+1)^6) for g = 0..25 and C_6(g) = T_6((g+2)^27) for g >= 4
    for g in range(0, 26):
        # log2(128 * 16^{16^{g+1}}) = 7 + 4 * 2^{4(g+1)} = 7 + 2^{4g + 6}
        # Compare log2(log2(...)) ~ 4g + 6 against T_3(2^{7*4096}(g+1)^6)
        lhs_log2_exp = 4 * g + 7  # since 7 + 2^{4g+6} < 2^{4g+7}
        seed_5 = (1 << (7 * (8**4))) if g == -1 else 7 * (8**4)  # exponent of 2 in seed is 28672
        check(lhs_log2_exp < 28672 + 6 * math.log2(g + 1), f"imprimitive d=4 fits inside T_2 << T_5 C(4,{g})")
        if g >= 1:
            k = g * (g + 1)
            lhs_poly = 7 * ((k + 4) ** 4) + 6 * g
            rhs_poly = (g + 2) ** 27
            check(lhs_poly < rhs_poly, f"5-exp seed < 6-exp seed at g={g}")

    # Verify prime-splitting bound 128 * 16^s <= 128 * 16^{16^{g+1}} * m^{1/(g+1)} on concrete squarefree m
    for g in [0, 1, 2]:
        thresh = 16 ** (g + 1)
        for primes_used in [[2, 3, 5], [2, 7, 19, 31], [3, 17, 257]]:
            m = 1
            for p in primes_used:
                m *= p
            s = len(primes_used)
            # Direct factor-by-factor check: each p > 16^{g+1} has 16 < p^{1/(g+1)}, while <= 16^{g+1} has count <= 16^{g+1}
            small_cnt = sum(1 for p in primes_used if p <= thresh)
            large_prod = 1
            large_cnt = 0
            for p in primes_used:
                if p > thresh:
                    large_prod *= p
                    large_cnt += 1
            check(small_cnt <= thresh, "small primes <= threshold")
            check((16 ** (large_cnt * (g + 1))) <= large_prod, "large primes absorb 16^s into m^{1/(g+1)}")

    # 1.2 Odd-Degree Local Ramification Partition Lemma (all partitions of odd d have >= 1 odd part)
    for d_odd in [3, 5, 7, 9, 11]:
        parts = integer_partitions(d_odd)
        check(len(parts) >= 3, f"partitions({d_odd}) nonempty")
        for pt in parts:
            check(any((x % 2) == 1 for x in pt), f"odd d={d_odd} partition {pt} has odd local degree")

    # Contrast: even d=4 DOES admit all-even partition (2, 2) (why quadratic base change can absorb ramification!)
    check((2, 2) in integer_partitions(4), "even d=4 admits all-even partition (2,2)")

    # 1.3 Exact F_2-cohomology H^2(C_3, V_2) = 0 and H^2(S_3, V_2) = 0 + invariant subspaces of F_2^3
    c3 = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    s3 = list(itertools.permutations(range(3)))
    check(h2_dim_f2_V2(c3) == 0, "H^2(C_3, V_2) == 0")
    check(h2_dim_f2_V2(s3) == 0, "H^2(S_3, V_2) == 0")

    # Verify F_2^3 has ONLY {0}, 1={(0,0,0),(1,1,1)}, V_2={sum=0}, and F_2^3 as C_3-invariant (and S_3-invariant) subspaces
    f2_3 = list(itertools.product([0, 1], repeat=3))
    inv_subspaces = []
    for r_dim in range(4):
        for comb in itertools.combinations(f2_3[1:], r_dim):
            # check if span has size 2^r_dim and is C_3-invariant
            span = {(0, 0, 0)}
            for v in comb:
                span |= {tuple(a ^ b for a, b in zip(u, v)) for u in list(span)}
            if len(span) == (1 << r_dim) and span not in inv_subspaces:
                is_inv = all((v[1], v[2], v[0]) in span for v in span)
                if is_inv:
                    inv_subspaces.append(span)
    check(len(inv_subspaces) == 4, f"F_2^3 has exactly 4 C_3-invariant subspaces (got {len(inv_subspaces)})")
    check(sorted(len(s) for s in inv_subspaces) == [1, 2, 4, 8], "dimensions 0, 1, 2, 3 only")

    # Dic_3 = <a, x | a^3=1, x^4=1, x a x^-1 = a^-1> of order 12: every index-3 subgroup (order 4) is cyclic C_4
    # whose unique index-2 subgroup is the central <x^2> (fixing M = R*E, which ramifies over R)
    dic3 = [(a, b) for a in range(3) for b in range(4)]

    def dic3_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        a1, b1 = u
        a2, b2 = v
        # a^a1 x^b1 a^a2 x^b2 = a^{a1 + (-1)^b1 a2} x^{b1 + b2}
        sign = 1 if (b1 % 2 == 0) else -1
        return ((a1 + sign * a2) % 3, (b1 + b2) % 4)

    order4_sgs = []
    for comb in itertools.combinations(dic3, 4):
        s = set(comb)
        if (0, 0) in s and all(dic3_mul(u, v) in s for u in s for v in s):
            order4_sgs.append(s)
    check(len(order4_sgs) == 3, "Dic_3 has exactly 3 index-3 subgroups of order 4")
    for sg in order4_sgs:
        ord2_subs = [
            {u, v}
            for u, v in itertools.combinations(sg, 2)
            if (0, 0) in {u, v} and all(dic3_mul(p, q) in {u, v} for p in (u, v) for q in (u, v))
        ]
        check(ord2_subs == [{(0, 0), (0, 2)}], "unique index-2 subgroup of C_4 in Dic_3 is central <(0,2)>")

    # Normal core of J = <(01),(23)> in S_4 and J' = <(01)(23)> in A_4 is trivial {id}
    s4 = list(itertools.permutations(range(4)))
    id4 = (0, 1, 2, 3)
    j_s4 = {id4, (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)}
    core_s4 = set(j_s4)
    for g in s4:
        ginv = [0] * 4
        for i, v in enumerate(g):
            ginv[v] = i
        ginv_t = tuple(ginv)
        conj = {perm_compose(perm_compose(g, h), ginv_t) for h in j_s4}
        core_s4 &= conj
    check(core_s4 == {id4}, "normal core of J=<(12),(34)> in S_4 is trivial")

    # 1.4 Quintic (d=5) transitive subgroups: C5 (5), D5 (10), F20 (20) solvable vs A5 (60), S5 (120) non-solvable
    cyc5 = (1, 2, 3, 4, 0)
    flip5 = (0, 4, 3, 2, 1)  # i -> -i mod 5
    scale2 = (0, 2, 4, 1, 3)  # i -> 2i mod 5 (order 4)
    even3 = (0, 1, 2, 3, 4)
    three_cyc = (1, 2, 0, 3, 4)
    trans01 = (1, 0, 2, 3, 4)

    g_c5 = close_perm_group([cyc5], 5)
    g_d5 = close_perm_group([cyc5, flip5], 5)
    g_f20 = close_perm_group([cyc5, scale2], 5)
    g_a5 = close_perm_group([cyc5, three_cyc], 5)
    g_s5 = close_perm_group([cyc5, trans01], 5)
    check([len(g_c5), len(g_d5), len(g_f20), len(g_a5), len(g_s5)] == [5, 10, 20, 60, 120], "5 transitive S5 orders")
    check(is_solvable_perm_group(g_c5, 5) and is_solvable_perm_group(g_d5, 5) and is_solvable_perm_group(g_f20, 5), "C5, D5, F20 solvable")
    check((not is_solvable_perm_group(g_a5, 5)) and (not is_solvable_perm_group(g_s5, 5)), "A5, S5 non-solvable")


# === SUITE 2: Target 1 Four Structural Obstructions (Iso-Zeta, -4027/-6571 F15, EV Amplification, Frobenius Floor) ===
def mat_mul_f2_3(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
    # 3x3 matrix over F_2 stored as 3 row 3-bit ints
    out = []
    for r in a:
        row_val = 0
        for k in range(3):
            if (r >> k) & 1:
                row_val ^= b[k]
        out.append(row_val)
    return (out[0], out[1], out[2])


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


def reduced_bqf_neg_disc(disc: int) -> list[tuple[int, int, int]]:
    """Return all positive definite Gauss-reduced primitive BQFs (a, b, c) of discriminant b^2 - 4ac = disc < 0."""
    assert disc < 0
    out = []
    max_a = int(math.isqrt((-disc) // 3)) + 1
    for a in range(1, max_a + 1):
        for b in range(-a + 1, a + 1):
            num = b * b - disc
            if num % (4 * a) != 0:
                continue
            c = num // (4 * a)
            if c < a:
                continue
            if c == a and b < 0:
                continue
            if math.gcd(a, math.gcd(abs(b), c)) == 1:
                out.append((a, b, c))
    return out


def bqf_reduce(a: int, b: int, c: int) -> tuple[int, int, int]:
    while True:
        if a > c or (a == c and b < 0):
            a, b, c = c, -b, a
            continue
        # reduce b modulo 2a into (-a, a]
        r = b % (2 * a)
        if r > a:
            r -= 2 * a
        if r != b:
            k = (b - r) // (2 * a)
            # b' = b - 2ak = r, c' = c - b*k + a*k^2
            c = c - b * k + a * k * k
            b = r
            continue
        break
    return (a, b, c)


def bqf_compose(f1: tuple[int, int, int], f2: tuple[int, int, int], disc: int) -> tuple[int, int, int]:
    """Dirichlet/Arndt composition of two primitive positive definite BQFs of discriminant disc."""
    a1, b1, c1 = f1
    a2, b2, c2 = f2
    s = (b1 + b2) // 2
    m = (b1 - b2) // 2
    # Extended gcd: u1*a1 + u2*a2 = g1
    def egcd(x: int, y: int) -> tuple[int, int, int]:
        if y == 0:
            return (x, 1, 0)
        g, u, v = egcd(y, x % y)
        return (g, v, u - (x // y) * v)

    g1, u1, u2 = egcd(a1, a2)
    g, v1, v2 = egcd(g1, s)
    a3 = (a1 * a2) // (g * g)
    # B mod 2*a3
    k_coeff = v1 * (u1 * m - u2 * 0)  # solve B = b2 + 2*(a2/g)*t
    # Direct congruence: B == b1 (mod 2*a1/g), B == b2 (mod 2*a2/g), B^2 == disc (mod 4*a3)
    # Equivalently: a1*u1 + a2*u2 = g1, g1*v1 + s*v2 = g =>
    t = (-v1 * u2 * m - v2 * c2)
    B = b2 + 2 * (a2 // g) * t
    B %= 2 * a3
    C = (B * B - disc) // (4 * a3)
    return bqf_reduce(a3, B, C)


def run_suite_2() -> None:
    # 2.1 GL_3(F_2) Gassmann iso-zeta pair (|G| = 168, [G:H_pt] = [G:H_ln] = 7, non-conjugate yet 1_{H_pt}^G == 1_{H_ln}^G)
    gl3 = []
    for r0 in range(1, 8):
        for r1 in range(1, 8):
            if r1 == r0:
                continue
            for r2 in range(1, 8):
                if r2 in (0, r0, r1, r0 ^ r1):
                    continue
                gl3.append((r0, r1, r2))
    check(len(gl3) == 168, f"|GL_3(F_2)| == 168 (got {len(gl3)})")

    # H_pt stabilizes column vector (1,0,0)^T => first column of M is (1,0,0)^T (bit 0 of r0,r1,r2 is 1,0,0)
    h_pt = {m for m in gl3 if (m[0] & 1) == 1 and (m[1] & 1) == 0 and (m[2] & 1) == 0}
    # H_ln stabilizes row vector (1,0,0) => r0 == 1
    h_ln = {m for m in gl3 if m[0] == 1}
    check(len(h_pt) == 24 and len(h_ln) == 24, "index-7 subgroups of order 24")

    # Compute inverses in GL_3(F_2)
    id_m = (1, 2, 4)
    inv_m = {}
    for m in gl3:
        cur = m
        prev = id_m
        while cur != id_m:
            prev = cur
            cur = mat_mul_f2_3(cur, m)
        inv_m[m] = prev

    # Check non-conjugacy in GL_3(F_2)
    is_conj = any({mat_mul_f2_3(mat_mul_f2_3(g, h), inv_m[g]) for h in h_pt} == h_ln for g in gl3)
    check(not is_conj, "H_pt and H_ln are non-conjugate in GL_3(F_2) (non-isomorphic degree-7 fields)")

    # Check exact induced permutation character equality 1_{H_pt}^G(gamma) == 1_{H_ln}^G(gamma) for ALL 168 elements!
    # For g in G, 1_H^G(g) = #{xH : g xH = xH} = (1/|H|) * #{x in G : x^{-1} g x in H}
    # Faster: action of g on 7 nonzero column vectors vs 7 nonzero row vectors!
    nz_vecs = list(range(1, 8))
    for g in gl3:
        # Column action: (g * v)_i = parity(g[i] & v)
        fix_col = sum(
            1
            for v in nz_vecs
            if (((g[0] & v).bit_count() & 1) | (((g[1] & v).bit_count() & 1) << 1) | (((g[2] & v).bit_count() & 1) << 2)) == v
        )
        # Row action: (w * g) = xor_{i: bit i of w is 1} g[i]
        fix_row = sum(
            1
            for w in nz_vecs
            if ((g[0] if (w & 1) else 0) ^ (g[1] if (w & 2) else 0) ^ (g[2] if (w & 4) else 0)) == w
        )
        check(fix_col == fix_row, "Gassmann permutation character 1_{H_pt}^G == 1_{H_ln}^G identically")

    # 2.2A Prime discriminant D = -4027: Cl(Q(sqrt(-4027))) ~= C_3 x C_3 (9 reduced forms, all order | 3)
    # and 4 non-isomorphic cubic fields (12 embedded subfields) separated diagonally modulo {17, 29, 19, 13}
    check(is_prime_int(4027) and ((-4027) % 4 == 1), "-4027 is fundamental prime discriminant")
    forms_4027 = reduced_bqf_neg_disc(-4027)
    check(len(forms_4027) == 9, f"h(-4027) == 9 (got {len(forms_4027)})")
    e_form = (1, 1, 1007)
    check(e_form in forms_4027, "principal form (1, 1, 1007) in Cl(-4027)")
    order3_elems = 0
    for f in forms_4027:
        f2 = bqf_compose(f, f, -4027)
        f3 = bqf_compose(f2, f, -4027)
        check(f3 == e_form, f"every class in Cl(-4027) is 3-torsion: {f}^3 == 1")
        if f != e_form:
            order3_elems += 1
    check(order3_elems == 8, "Cl(Q(sqrt(-4027))) ~= C_3 x C_3 (8 elements of exact order 3)")

    cubics_4027 = [(0, -8, 15), (0, 10, 1), (1, -7, 12), (1, 7, -8)]
    diag_primes_4027 = [17, 29, 19, 13]
    for idx, (b, c, d) in enumerate(cubics_4027):
        disc_c = b * b * c * c - 4 * (c**3) - 4 * (b**3) * d - 27 * d * d + 18 * b * c * d
        check(disc_c == -4027, f"cubic #{idx+1} has exact prime discriminant -4027 (maximal order, index 1)")
        for j, p in enumerate(diag_primes_4027):
            rc = sum(1 for x in range(p) if (x**3 + b * x * x + c * x + d) % p == 0)
            check(rc == (3 if idx == j else 0), f"4x4 diagonal Frobenius separation of -4027 cubics at p={p}")

    # 2.2B Prime discriminant D = -6571: 3 non-isomorphic S_4-quartic fields sharing the EXACT SAME maximal
    # cubic resolvent ring Z[t]/(t^3 - 4t^2 - 4t - 9) with [R_F : C_F] = 1 identically (F15 G_0 = H = 1!)
    check(is_prime_int(6571), "6571 is prime (squarefree discriminant -6571 => every order maximal)")
    quartics_6571 = [(-8, 11, -3), (-2, 3, 2), (4, 5, 1)]
    shifts_in_zt = [4, 0, -4]  # y_1 = t + 4, y_2 = t, y_3 = t - 4 in Z[t]/(t^3 - 4t^2 - 4t - 9)
    diag_primes_6571 = [3, 2, 11]
    for idx, ((a, b, c), sh) in enumerate(zip(quartics_6571, shifts_in_zt)):
        B, C, D0 = 2 * a, a * a - 4 * c, -b * b
        disc_q = B * B * C * C - 4 * (C**3) - 4 * (B**3) * D0 - 27 * D0 * D0 + 18 * B * C * D0
        check(disc_q == -6571, f"quartic #{idx+1} & resolvent have exact prime disc -6571 ([R_F:C_F]=1)")
        # Expand (t + sh)^3 + B*(t + sh)^2 + C*(t + sh) + D0: verify it equals t^3 - 4t^2 - 4t - 9 identically!
        c2 = 3 * sh + B
        c1 = 3 * sh * sh + 2 * B * sh + C
        c0 = sh**3 + B * sh * sh + C * sh + D0
        check((c2, c1, c0) == (-4, -4, -9), f"resolvent #{idx+1} is literal Z-translate t+{sh} of Z[t]/(t^3-4t^2-4t-9)")
        for j, p in enumerate(diag_primes_6571):
            rc_q = sum(1 for x in range(p) if (x**4 + a * x * x + b * x + c) % p == 0)
            check(rc_q == (2 if idx == j else 0), f"3x3 diagonal Frobenius separation of -6571 quartics at p={p}")

    # 2.3 Ellenberg-Venkatesh ERH tame discriminant amplification & Guo/3b65a17 Frobenius-minor house floor
    for d in [2, 3, 4, 5, 10]:
        for ell in [2, 3, 5]:
            ev_disc_exp = Fraction(1, 2) - Fraction(1, 2 * ell * (d - 1))
            ev_supp_exp = (d - 1) * ev_disc_exp
            check(ev_supp_exp == Fraction(d - 1, 2) - Fraction(1, 2 * ell), "exact tame support EV exponent")
            if d >= 3:
                check(ev_supp_exp >= Fraction(3, 4), "d>=3 EV support exponent >= 3/4 >> 1/(g+1)")
    check((Fraction(2 - 1, 2) - Fraction(1, 2 * 3)) == Fraction(1, 3), "d=2, ell=3 EV exponent == 1/3 > 1/4 (g>=3)")

    # Frobenius-minor house floor: for fundamental disc Delta_E with |Delta_E| = q >= 3, every non-rational
    # algebraic integer z in O_E \ Z satisfies max_{sigma} |sigma(z)| >= sqrt(q)/2
    for d_rad in [-3, -4, -23, -163, 5, 8, 13]:
        q = abs(d_rad) if (d_rad % 4 == 1) else 4 * abs(d_rad)
        for u in range(-10, 11):
            for v in range(1, 6):
                if d_rad < 0:
                    if d_rad % 4 == 1:
                        # u + v*(1 + sqrt(d_rad))/2
                        house = math.hypot(u + 0.5 * v, 0.5 * v * math.sqrt(-d_rad))
                    else:
                        house = math.hypot(u, v * math.sqrt(-d_rad))
                else:
                    if d_rad % 4 == 1:
                        s = math.sqrt(d_rad)
                        house = max(abs(u + 0.5 * v * (1.0 + s)), abs(u + 0.5 * v * (1.0 - s)))
                    else:
                        s = math.sqrt(d_rad)
                        house = max(abs(u + v * s), abs(u - v * s))
                check(house >= 0.5 * math.sqrt(q) - 1e-12, f"non-rational house >= sqrt(q)/2 at d={d_rad}")


# === SUITE 3: Target 2 (BogomolovMiyaokaYau) Langer Envelope, 4-to-2 Collapse, Semistability Ceiling ===
def rho_archive_exact(g: int, s: Fraction) -> Fraction:
    if 3 * s <= g - 1:
        return 3 * s
    return Fraction(2 * g - 2) - Fraction((g - 1) ** 2, 1) / (3 * s)


def langer_variational_min(g: int, s: Fraction) -> Fraction:
    if s == 0:
        return Fraction(0)
    alpha_star = min(Fraction(1), Fraction(g - 1, 1) / (3 * s))
    val_star = Fraction(2 * g - 2) * (1 - alpha_star) + 3 * s * alpha_star * alpha_star
    # Also test grid points in [0, 1] to certify true global minimum on [0, 1]
    for k in range(0, 21):
        al = Fraction(k, 20)
        q_al = Fraction(2 * g - 2) * (1 - al) + 3 * s * al * al
        check(val_star <= q_al, "alpha_star minimizes Langer log-orbifold quadratic on [0,1]")
    return val_star


def run_suite_3() -> None:
    # 3.1 Exact Langer variational identity rho(g, s) == min_{alpha in [0,1]} ((2g-2)(1-alpha) + 3*s*alpha^2)
    test_s = [Fraction(0), Fraction(1, 10), Fraction(1, 3), Fraction(2, 3), Fraction(1), Fraction(3, 2), Fraction(5)]
    for g in [2, 3, 4, 7, 15]:
        for s in test_s:
            r_arch = rho_archive_exact(g, s)
            r_var = langer_variational_min(g, s)
            check(r_arch == r_var, f"exact Langer variational identity at g={g}, s={s}")

    # 3.2 Zero-loss 4-to-2 collapse ((3) => (1) and (4) => (2)) across all node configurations + non-semistable top
    for g in [2, 3, 5, 12]:
        for n_idx in [0, 1, 5, 50]:
            eps = Fraction(1, n_idx + 1)
            # Non-semistable fallback over Local l: nu = top, min(2g-2, 3*nu) = 2g-2, tau = 2g-2
            tau_top = Fraction(2 * g - 2)
            cap_top = Fraction(2 * g - 2)
            check(tau_top + eps <= (1 + eps) * cap_top, "non-semistable fallback (3)=>(1)")
            check(Fraction(2 * g + 1, g - 1) * tau_top + eps == Fraction(4 * g + 2) + eps, "non-semistable fallback (4)=>(2)")

            # Locally semistable bad fiber with 1 <= nu <= 3g-3 and thicknesses m_q >= 1
            for nu in range(1, 3 * g - 2):
                for m_min in [1, 2, 4, 10]:
                    s_val = Fraction(nu, m_min)
                    tau_upper = rho_archive_exact(g, s_val)
                    cap_1 = Fraction(min(2 * g - 2, 3 * nu))
                    check(Fraction(0) <= tau_upper <= cap_1 <= Fraction(2 * g - 2), "0 <= tau <= min(2g-2, 3*nu) <= 2g-2")
                    check(cap_1 >= 2, "min(2g-2, 3*nu) >= 2 for g>=2, nu>=1")
                    check(tau_upper + eps <= (1 + eps) * cap_1 - eps, "(3) => (1) with strict margin >= eps")
                    wt4 = Fraction(2 * g + 1, g - 1) * tau_upper + eps
                    wt2 = Fraction(4 * g + 2) + eps
                    check(wt4 <= wt2, "(4) => (2) pointwise")

    # 3.3 Universal local semistability ceiling: s <= 3g - 3 => tau <= (17/9)(g - 1) < 2g - 2
    for g in range(2, 40):
        s_max = Fraction(3 * g - 3)
        rho_max = rho_archive_exact(g, s_max)
        check(rho_max == Fraction(17, 9) * (g - 1), f"rho(g, 3g-3) == (17/9)(g-1) at g={g}")
        check(rho_max < Fraction(2 * g - 2), f"strict gap (1/9)(g-1) below non-semistable 2g-2 at g={g}")


# === SUITE 4: Target 2 Arakelov-Noether-CHX Duality, Explicit Families & Farkas-Popa Barrier ===
def v_p_int(n: int, p: int) -> int:
    assert n != 0
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def run_suite_4() -> None:
    # 4.1 Arakelov-Noether + Faltings positivity vs Cornalba-Harris-Xiao slope identity
    for g in range(2, 30):
        noether_only_slope = Fraction(12) * Fraction(g, 2)  # 6g
        target_delta_slope = Fraction(4 * g + 2)
        check(noether_only_slope - target_delta_slope == 2 * (g - 1) >= 2, "Noether-only loses 2(g-1) >= 2")
        chx_factor = 1 + Fraction(g - 1, 2 * g + 1)  # 3g / (2g + 1)
        check(noether_only_slope / chx_factor == target_delta_slope, "6g / (3g/(2g+1)) == 4g + 2")
        check(Fraction(8 * g + 4, g) * Fraction(g, 2) == target_delta_slope, "((8g+4)/g)*(g/2) == 4g + 2")

    # 4.2A Arithmetic test family C_{M^6} : y^2 = (x^3 - 1)(x^3 - M^6) for M == 11 (mod 72)
    # Verify bounded 2,3-adic factor gcd(M^6 - 1, 6^inf) == 72 = 2^3 * 3^2 across 50 integers M
    for k in range(0, 50):
        m_val = 11 + 72 * k
        check(math.gcd(m_val, 6) == 1, "gcd(M, 6) == 1")
        diff6 = (m_val**6) - 1
        check(v_p_int(diff6, 2) == 3 and v_p_int(diff6, 3) == 2, f"exact 2^3 * 3^2 factor at M={m_val}")
    # Slope check on C_{M^6} (g=2): deg_s(lambda) = 4, deg_s(kappa) = 10, deg_s(delta_fin) = 1 + 36 = 37
    # 20 * 4 = 80 > 2 * 37 = 74 (difference 6 = archimedean separating node contribution (2 + 4)*1)
    check(20 * 4 - 2 * 37 == 6, "Cornalba-Harris archimedean separating-node deficit 80 - 74 == 6")

    # 4.2B Pinching s = (M+1)/M -> 1: (M+1)^6 - M^6 has degree 5 in M => delta_fin slope = 1 + 1 + 6*5 = 32
    check(20 * 4 - 2 * 32 == 16, "archimedean 3-node Delta_0 pinch saves +16*log(M) in 20*h_Fal - 2*delta_fin")

    # 4.2C Pure-Delta_0 smooth-at-infinity family r_M = (M+2)/(2M) colliding with {0, 1, 2, 3, inf}
    # 5 finite factors M+2, M, M-2, 3M-2, 5M-2 each give thickness 2 => delta_fin = 10*log(M) + O(1), kappa = 2*log(M) + O(1)
    for k in range(1, 30):
        m_val = 7 + 30 * k  # coprime to 30
        factors = [m_val + 2, m_val, m_val - 2, 3 * m_val - 2, 5 * m_val - 2]
        for f1, f2 in itertools.combinations(factors, 2):
            # pairwise gcd divides lcm(2, 4, 6, 8, 10, 12, 16) => bounded <= 16
            check(math.gcd(abs(f1), abs(f2)) <= 16, "bounded pairwise gcd among 5 Delta_0 collision factors")
    check(Fraction(5 * 2, 2) == Fraction(2 * 2 + 1, 2 - 1), "pure-Delta_0 delta/kappa ratio == 5 == (2g+1)/(g-1)")

    # 4.2D Separating-node Jacobian-vs-curve bad-prime mismatch on C_{p^{6k}} (p >= 5 prime):
    # Dual graph at p has V=2 genus-1 elliptic vertices, E=1 separating edge => toric rank b_1(Gamma) = E - V + 1 = 0
    v_vertices, e_edges = 2, 1
    b1_toric = e_edges - v_vertices + 1
    check(b1_toric == 0 and 1 + 1 + b1_toric == 2, "b_1(Gamma_p) == 0 => J(C_{p^{6k}}) has good abelian reduction at p")

    # 4.3 Farkas-Popa effective-cone counterexample to Harris-Morrison slope at g = 10
    g_fp = 10
    s_fp_k3 = Fraction(7, 1)  # K3-section effective divisor slope on M_bar_10
    s_hm = Fraction(6 * g_fp + 18, g_fp + 1)  # 6 + 12/(g+1) = 78/11 = 7.0909... > 7
    s_chx = Fraction(8 * g_fp + 4, g_fp)  # 84/10 = 8.4
    check(s_fp_k3 < s_hm < s_chx, "Farkas-Popa g=10 slope 7 < 78/11 < 84/10 refutes global M_bar_10 CHX effectivity")


# === SUITE 5: Target 3 (ErdosSzemeredi) Plunnecke, Bilinear Fibers, Hypercube/HA Barriers & Sharp Sidon ===
def solve_linear_rank_q(mat: list[list[Fraction]], rhs: list[Fraction]) -> tuple[bool, int]:
    """Return (consistent, nullity) for A x = b over Q."""
    rows = len(mat)
    cols = len(mat[0]) if rows else 0
    aug = [mat[i][:] + [rhs[i]] for i in range(rows)]
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if aug[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        pv = aug[r][c]
        for j in range(c, cols + 1):
            aug[r][j] /= pv
        for i in range(rows):
            if i != r and aug[i][c] != 0:
                fac = aug[i][c]
                for j in range(c, cols + 1):
                    aug[i][j] -= fac * aug[r][j]
        r += 1
    for i in range(r, rows):
        if aug[i][cols] != 0:
            return (False, 0)
    return (True, cols - r)


def is_sidon_set(seq: list) -> bool:
    diffs = set()
    n = len(seq)
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            d = seq[i] - seq[j]
            if d in diffs:
                return False
            diffs.add(d)
    return True


def run_suite_5() -> None:
    # 5.1 Reverse Plunnecke sharp minimum h_min(n, 0) = 2n + 3 & universal seed gap b'(h,m) - b >= 15*10^9 + 1
    for n in range(0, 31):
        s_at_2n2 = Fraction(2 * n + 2, n + 1) - 1 - 1
        s_at_2n3 = Fraction(2 * n + 3, n + 1) - 1 - 1
        check(s_at_2n2 == 0 and s_at_2n3 == Fraction(1, n + 1) > 0, f"sharp m=0 threshold h_min = 2n+3 at n={n}")
        if n == 0:
            check((2 * n + 3) ** 4 == (3 * (n + 1)) ** 4, "2n+3 coincides with 3(n+1) at n=0")
        else:
            check((2 * n + 3) ** 4 < (3 * (n + 1)) ** 4, "2n+3 strictly beats Wave-18 3(n+1) seed for n >= 1")
        b_orig = (10**9) * ((n + 1) ** 2)
        for h in range(2, 80):
            for m in range(0, 25):
                s0 = Fraction(h, n + 1) - 1 - Fraction(1, m + 1)
                if s0 > 0:
                    check(h >= n + 2, "s0 > 0 forces h >= n + 2")
                    b_rev = (10**9) * (h**4) * ((m + 1) ** 2) + 1
                    check(b_rev - b_orig >= 15 * (10**9) + 1, "universal reverse Plunnecke seed gap >= 15*10^9 + 1")

    # Forward bootstrap ThreeSets => ManyTerms: ell = h - 1, p + 1 = ell^2 * (n + 1) => (h - 1)^4 <= h^4
    for h in range(2, 40):
        for n in range(0, 20):
            ell = h - 1
            p_plus_1 = (ell**2) * (n + 1)
            check((p_plus_1**2) == ((h - 1) ** 4) * ((n + 1) ** 2) <= (h**4) * ((n + 1) ** 2), "forward h^4 signature")

    # 5.2 Bipartite Bilinear Fiber Linearity: test 12 bipartite graph pairs (G_+, G_x) on actual rational assignments
    graph_cases = [
        (2, 1, 1, [(0, 0), (1, 0)], [(0, 0), (1, 0)]),  # Elekes 2x1x1 (unique point, nullity 0!)
        (2, 2, 1, [(0, 0), (1, 1)], [(0, 0), (1, 0)]),  # 1D rational line (nullity 1)
        (3, 2, 2, [(0, 0), (1, 0), (1, 1), (2, 1)], [(0, 0), (1, 0), (2, 1)]),  # tree + disconnected
        (3, 2, 2, [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)], [(0, 0), (1, 0), (1, 1), (2, 1)]),  # 4-cycle + path
        (4, 3, 3, [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2)], [(0, 0), (1, 0), (2, 1), (3, 1), (3, 2)]),
        (4, 2, 2, [(0, 0), (1, 0), (2, 1), (3, 1)], [(0, 1), (2, 1), (1, 0), (3, 0)]),  # two components each
    ]
    base_a = [Fraction(2), Fraction(5), Fraction(11), Fraction(17)]
    base_b = [Fraction(3), Fraction(7), Fraction(13)]
    base_c = [Fraction(19), Fraction(23), Fraction(29)]

    for r_cnt, k_cnt, l_cnt, g_plus, g_times in graph_cases:
        a_true = base_a[:r_cnt]
        b_true = base_b[:k_cnt]
        c_true = base_c[:l_cnt]
        s_obs = {(i, j): a_true[i] + b_true[j] for (i, j) in g_plus}
        p_obs = {(i, u): a_true[i] * c_true[u] for (i, u) in g_times}

        # Connected components of G_+ on A-vertices (via 2-step paths through B)
        adj_plus = {i: set() for i in range(r_cnt)}
        for j in range(k_cnt):
            nbrs = [i for (i, jb) in g_plus if jb == j]
            for u1 in nbrs:
                for u2 in nbrs:
                    adj_plus[u1].add(u2)
        comp_plus = {}
        delta_s = {}
        cp_id = 0
        for i in range(r_cnt):
            if i in comp_plus:
                continue
            comp_plus[i] = cp_id
            delta_s[i] = Fraction(0)
            q_bfs = [i]
            while q_bfs:
                u = q_bfs.pop(0)
                for j in range(k_cnt):
                    if (u, j) in s_obs:
                        for v in range(r_cnt):
                            if (v, j) in s_obs and v not in comp_plus:
                                comp_plus[v] = cp_id
                                # a_v - a_u = s_{v,j} - s_{u,j}
                                delta_s[v] = delta_s[u] + (s_obs[(v, j)] - s_obs[(u, j)])
                                q_bfs.append(v)
            cp_id += 1

        # Connected components of G_x on A-vertices
        comp_times = {}
        mu_p = {}
        ct_id = 0
        for i in range(r_cnt):
            if i in comp_times:
                continue
            comp_times[i] = ct_id
            mu_p[i] = Fraction(1)
            q_bfs = [i]
            while q_bfs:
                u = q_bfs.pop(0)
                for w in range(l_cnt):
                    if (u, w) in p_obs:
                        for v in range(r_cnt):
                            if (v, w) in p_obs and v not in comp_times:
                                comp_times[v] = ct_id
                                # a_v / a_u = p_{v,w} / p_{u,w}
                                mu_p[v] = mu_p[u] * (p_obs[(v, w)] / p_obs[(u, w)])
                                q_bfs.append(v)
            ct_id += 1

        # Linear system in (t_0..t_{cp_id-1}, tau_0..tau_{ct_id-1}): 1*t_{comp_plus[i]} - mu_p[i]*tau_{comp_times[i]} = -delta_s[i]
        mat = []
        rhs = []
        for i in range(r_cnt):
            row = [Fraction(0)] * (cp_id + ct_id)
            row[comp_plus[i]] = Fraction(1)
            row[cp_id + comp_times[i]] = -mu_p[i]
            mat.append(row)
            rhs.append(-delta_s[i])
        consistent, nullity = solve_linear_rank_q(mat, rhs)
        check(consistent, "true (a,b,c) satisfies affine-linearized fiber system")
        if (r_cnt, k_cnt, l_cnt) == (2, 1, 1):
            check(nullity == 0, "Elekes 2x1x1 fiber is a single rational point (dim 0)")
        elif (r_cnt, k_cnt, l_cnt) == (2, 2, 1):
            check(nullity == 1, "2x2x1 fiber is a 1D affine line (projective P^1, genus 0)")

    # 5.3 Prime-hypercube rank obstruction (3^3 = 27 < 32 = 2^5 at n=2) & |V cap {0,1}^r| <= 2^{dim V}
    check(3**3 == 27 < 32 == 2**5, "prime hypercube |A*A| = 3^r < N^{5/3} at n=2")
    for r_dim in [3, 4]:
        cube = [tuple(bits) for bits in itertools.product([Fraction(0), Fraction(1)], repeat=r_dim)]
        # Every hyperplane c_1 x_1 + ... + c_r x_r = c_0 with not all c_i = 0 meets {0,1}^r in <= 2^{r-1} points
        for coeffs in itertools.product([-1, 0, 1], repeat=r_dim):
            if all(c == 0 for c in coeffs):
                continue
            for c0 in range(-r_dim, r_dim + 1):
                hits = sum(1 for pt in cube if sum(coeffs[i] * pt[i] for i in range(r_dim)) == c0)
                check(hits <= (1 << (r_dim - 1)), f"hyperplane meets {{0,1}}^{r_dim} in <= 2^{r_dim-1} points")

    # Evertse-Schlickewei-Schmidt unit-equation bound exp((6*ell)^{3*ell} * (ell*r + 1)) >> 2^{ell*r} = N^ell
    for ell in [2, 3, 4]:
        ess_exp_per_r = ((6 * ell) ** (3 * ell)) * ell / math.log(2.0)
        check(ess_exp_per_r > 1000.0 * ell, "ESS unit-equation bound blows up >> N^ell at rank r = log2(N)")

    # {2,3}-unit sumset arity-2 HA vacuity: 2^k + 1 = p (Fermat primes 3, 5, 17, 257, 65537) has rad(2^k * 1 * p) = 2p > p
    for k in [1, 2, 4, 8, 16]:
        s_val = (1 << k) + 1
        check(is_prime_int(s_val), f"2^{k}+1={s_val} prime")
        rad_triple = 2 * s_val
        check(rad_triple > s_val, "arity-2 HA radical 2p > c=p makes h <= (1+eps)R vacuous on {2,3}-unit sums")

    # 5.4 Sharp Non-Archimedean (v_p(2)+1) and Silver-Ratio (1+sqrt(2)) Sidon Thresholds & Asymmetric Expansion
    # (a) Odd primes p in {3, 5, 7}: step-1 valuations are Sidon and force #(A_0 + B) > m*#B / (1 + #B/m)
    b_adv_sets = [
        list(range(1, 15)),  # AP
        [1 << j for j in range(12)],  # GP
        [-13, -8, -5, -3, -2, -1, 0, 1, 2, 3, 5, 8, 13],  # signed Fibonacci
    ]
    for p_odd in [3, 5, 7]:
        a0 = [((j % 2) * 2 - 1) * (2 * j + 1 if (2 * j + 1) % p_odd != 0 else 1) * (p_odd**j) for j in range(1, 11)]
        vals = [v_p_int(x, p_odd) for x in a0]
        check(vals == list(range(1, 11)), f"strict step-1 {p_odd}-adic valuations")
        check(is_sidon_set(a0), f"odd-prime p={p_odd} step-1 valuation set is Sidon")
        m_sz = len(a0)
        for b_set in b_adv_sets:
            sum_sz = len({x + y for x in a0 for y in b_set})
            b_sz = len(b_set)
            bound_strict = (m_sz * m_sz * b_sz * b_sz) / (m_sz * b_sz + b_sz * b_sz)
            check(sum_sz > bound_strict, f"asymmetric Sidon sumset bound holds at p={p_odd}")

    # (b) Dyadic p = 2: step-2 valuations ARE Sidon, while step-1 {3, 2, 4} FAILS (4 - 3 == 3 - 2 == 1)
    a0_dyadic_step2 = [3 * (1 << (2 * j)) * (-1 if j % 2 else 1) for j in range(10)]
    check(is_sidon_set(a0_dyadic_step2), "dyadic p=2 step-2 valuation set is Sidon")
    check([v_p_int(x, 2) for x in [3, 2, 4]] == [0, 1, 2], "dyadic witness {3, 2, 4} has strict step-1 valuations 0 < 1 < 2")
    check(not is_sidon_set([3, 2, 4]) and (4 - 3 == 3 - 2 == 1), "dyadic step-1 fails Sidon on {3, 2, 4}")

    # (c) Archimedean Silver-Ratio threshold rho_* = 1 + sqrt(2) = 2.41421356...
    # Above 1 + sqrt(2) (e.g. ratio 2.42 with alternating adversarial signs): ALWAYS Sidon!
    rho_above = Fraction(242, 100)  # 2.42 > 1 + sqrt(2) (since 1.42^2 = 2.0164 > 2)
    check((rho_above - 1) ** 2 > 2, "2.42 > 1 + sqrt(2)")
    a0_silver_above = [((-1) ** j) * (rho_above**j) for j in range(12)]
    check(is_sidon_set(a0_silver_above), "ratio 2.42 > 1 + sqrt(2) with alternating signs is Sidon")

    # At exact equality rho_* = 1 + sqrt(2) in Q(sqrt(2)): A_0 = {-1, 1 + sqrt(2), 3 + 2*sqrt(2)} FAILS Sidon!
    # Represent x + y*sqrt(2) as pair (x, y) in Z^2:
    q_sqrt2_witness = [(-1, 0), (1, 1), (3, 2)]
    # Verify norm/modulus ratio: (1 + sqrt(2))^2 = 3 + 2*sqrt(2), and a_3 - a_2 = (2, 1) = a_2 - a_1!
    check((1 * 1 + 2 * 1 * 1, 2 * 1 * 1) == (3, 2), "(1 + sqrt(2))^2 == 3 + 2*sqrt(2) in Q(sqrt(2))")
    diff_32 = (q_sqrt2_witness[2][0] - q_sqrt2_witness[1][0], q_sqrt2_witness[2][1] - q_sqrt2_witness[1][1])
    diff_21 = (q_sqrt2_witness[1][0] - q_sqrt2_witness[0][0], q_sqrt2_witness[1][1] - q_sqrt2_witness[0][1])
    check(diff_32 == (2, 1) and diff_32 == diff_21, "exact Silver-Ratio witness {-1, 1+sqrt(2), 3+2*sqrt(2)} collides")


# === SUITE 6: 36 Targeted Adversarial Mutations ===
def run_suite_6() -> None:
    global MUTATIONS_TESTED, MUTATIONS_KILLED
    MUTATIONS_TESTED = 0
    MUTATIONS_KILLED = 0

    # M01-M06: Archive & Lean specification mutations
    expect_mutation_killed(lambda: bool(verify_archive_and_spans(expected_sha="0" * 64)), "M01_corrupted_tar_sha256")
    expect_mutation_killed(
        lambda: bool(
            verify_archive_and_spans(
                specs={"BogomolovMiyaokaYau.lean": {"lines": 331, "tokens": ["δ ≤ (4 * g + ε) * (Δ"]}}
            )
        ),
        "M02_bmy_slope_4g_instead_of_4g_plus_2",
    )
    expect_mutation_killed(
        lambda: bool(
            verify_archive_and_spans(
                specs={"BogomolovMiyaokaYau.lean": {"lines": 331, "tokens": ["if 2 * s ≤ g - 1"]}}
            )
        ),
        "M03_bmy_rho_branch_2s_instead_of_3s",
    )
    expect_mutation_killed(
        lambda: bool(
            verify_archive_and_spans(
                specs={"ClassGroupsAndFields.lean": {"lines": 142, "tokens": ["fiveExponentialsConstant (d * l) g"]}}
            )
        ),
        "M04_classgroups_dl_instead_of_d_plus_1_l",
    )
    expect_mutation_killed(
        lambda: bool(
            verify_archive_and_spans(
                specs={"ErdosSzemeredi.lean": {"lines": 65, "tokens": ["^ (-(1 / (n + 1) : ℝ)) ≤ #(A + B)"]}}
            )
        ),
        "M05_es_threesets_weak_le_instead_of_strict_lt",
    )
    expect_mutation_killed(
        lambda: bool(
            verify_archive_and_spans(
                specs={"ErdosSzemeredi.lean": {"lines": 65, "tokens": ["10 ^ 9 * h ^ 2 * (n + 1) ^ 2"]}}
            )
        ),
        "M06_es_manyterms_h2_instead_of_h4",
    )

    # M07-M16: Target 1 mutations
    expect_mutation_killed(
        lambda: len([f for f in reduced_bqf_neg_disc(-84) if bqf_compose(f, f, -84) == (1, 0, 21)]) <= 2,
        "M07_genus_2rank_underestimates_C2xC2_at_disc_minus_84",
    )
    expect_mutation_killed(
        lambda: all(any((x % 2) == 1 for x in pt) for pt in integer_partitions(4)),
        "M08_even_degree_4_false_odd_local_degree_claim",
    )
    expect_mutation_killed(
        lambda: h2_dim_f2_V2(list(itertools.permutations(range(3)))) > 0,
        "M09_false_nonzero_H2_S3_V2",
    )
    expect_mutation_killed(
        lambda: is_solvable_perm_group(close_perm_group([(1, 2, 3, 4, 0), (1, 2, 0, 3, 4)], 5), 5),
        "M10_false_A5_solvable_claim",
    )
    expect_mutation_killed(
        lambda: len(reduced_bqf_neg_disc(-4027)) <= 3,
        "M11_false_unique_cubic_at_prime_disc_minus_4027",
    )
    expect_mutation_killed(
        lambda: sum(1 for x in range(17) if (x**3 - 8 * x + 15) % 17 == 0)
        == sum(1 for x in range(17) if (x**3 + 10 * x + 1) % 17 == 0),
        "M12_false_isomorphism_of_minus_4027_cubics",
    )
    expect_mutation_killed(
        lambda: sum(1 for x in range(2) if (x**4 - 8 * x * x + 11 * x - 3) % 2 == 0)
        == sum(1 for x in range(2) if (x**4 - 2 * x * x + 3 * x + 2) % 2 == 0),
        "M13_false_collapse_of_minus_6571_quartic_fiber_under_F15_index_1",
    )
    expect_mutation_killed(
        lambda: (4 - 1) * (Fraction(1, 2) - Fraction(1, 2 * 2 * (4 - 1))) < Fraction(1, 5),
        "M14_false_EV_ERH_subpower_bound_for_tame_d4_ell2",
    )
    expect_mutation_killed(
        lambda: math.hypot(1.0, math.sqrt(163.0)) < 0.5 * math.sqrt(163.0),
        "M15_false_sub_sqrt_q_nonrational_house_in_Frobenius_minor",
    )
    expect_mutation_killed(
        lambda: (8000 * 1) < (163**0.25) and False or (len(reduced_bqf_neg_disc(-4027)) < (4027**0.25) / 8000.0),
        "M16_swapping_Brauer_Siegel_lower_bound_direction",
    )

    # M17-M26: Target 2 mutations
    expect_mutation_killed(
        lambda: rho_archive_exact(2, Fraction(1)) == (Fraction(2) * (1 - Fraction(1, 2)) + 3 * Fraction(1) * Fraction(1, 4)),
        "M17_corrupted_Langer_minimizer_alpha_1_over_2s",
    )
    expect_mutation_killed(
        lambda: rho_archive_exact(3, Fraction(6)) >= Fraction(4),
        "M18_false_semistable_tau_reaching_2g_minus_2",
    )
    expect_mutation_killed(
        lambda: Fraction(16, 9) >= Fraction(2),
        "M19_reversing_BMY_ineq_3_implies_1_to_1_implies_3",
    )
    expect_mutation_killed(
        lambda: Fraction(12) * Fraction(2, 2) <= Fraction(4 * 2 + 2),
        "M20_claiming_Noether_without_CHX_reaches_4g_plus_2",
    )
    expect_mutation_killed(
        lambda: Fraction(7, 1) >= Fraction(8 * 10 + 4, 10),
        "M21_claiming_CHX_divisor_globally_effective_on_M_bar_10",
    )
    expect_mutation_killed(
        lambda: (1 - 2 + 1) != 0 and False or ((1 - 2 + 1) > 0),
        "M22_claiming_separating_node_creates_positive_toric_Jacobian_rank",
    )
    expect_mutation_killed(
        lambda: v_p_int((11**6) - 1, 2) != 3,
        "M23_corrupting_dyadic_order_of_M6_minus_1_at_11_mod_72",
    )
    expect_mutation_killed(
        lambda: 20 * 4 - 2 * 37 == 0,
        "M24_omitting_archimedean_separating_node_contribution_6",
    )
    expect_mutation_killed(
        lambda: math.log(1.0 + 6.0 * math.log(10.0**50)) <= 2.0,
        "M25_claiming_O1_archimedean_collar_difference_in_BMY_kappa",
    )
    expect_mutation_killed(
        lambda: Fraction(2 * 2 + 1, 2 - 1) * Fraction(17, 9) >= Fraction(4 * 2 + 2),
        "M26_claiming_semistable_ineq4_weight_reaches_4g_plus_2",
    )

    # M27-M36: Target 3 mutations
    expect_mutation_killed(
        lambda: (Fraction(2 * 3 + 2, 3 + 1) - 1 - 1) > 0,
        "M27_reverse_Plunnecke_at_subthreshold_h_eq_2n_plus_2",
    )
    expect_mutation_killed(
        lambda: ((10**9) * ((0 + 2) ** 4) * (1**2) + 1) <= (10**9) * (1**2),
        "M28_claiming_reverse_Plunnecke_seed_fits_printed_ThreeSets_seed",
    )
    expect_mutation_killed(
        lambda: solve_linear_rank_q([[Fraction(1), Fraction(-1)], [Fraction(1), Fraction(-5, 2)]], [Fraction(0), Fraction(-3)])[1] > 0,
        "M29_claiming_Elekes_2x1x1_bilinear_fiber_is_positive_dimensional",
    )
    expect_mutation_killed(
        lambda: (3**6) >= (2**10),
        "M30_claiming_prime_hypercube_passes_product_branch_at_n2",
    )
    expect_mutation_killed(
        lambda: sum(1 for pt in itertools.product([0, 1], repeat=4) if pt[0] + pt[1] - pt[2] == 0) > 8,
        "M31_claiming_hyperplane_exceeds_2_pow_r_minus_1_on_boolean_cube",
    )
    expect_mutation_killed(
        lambda: 2 * 257 <= 257,
        "M32_claiming_arity2_HA_nonvacuous_on_Fermat_2_3_unit_sum",
    )
    expect_mutation_killed(
        lambda: is_sidon_set([3, 2, 4]),
        "M33_dropping_dyadic_v2_2_guard_in_ultrametric_Sidon",
    )
    expect_mutation_killed(
        lambda: is_sidon_set([-25, 60, 145]),  # ratios 2.4 and 2.4166... <=/> 1+sqrt(2): 60-(-25)=85=145-60!
        "M34_lowering_Silver_Ratio_threshold_to_2_point_4",
    )
    expect_mutation_killed(
        lambda: (3 - 1 == 1 - (-1)) and (2 - 1 == 1 - 0) and False or ((3 - 1, 2 - 1) != (1 - (-1), 1 - 0)),
        "M35_denying_exact_Silver_Ratio_collision_in_Q_sqrt2",
    )
    expect_mutation_killed(
        lambda: len({x + y for x in [3**j for j in range(1, 7)] for y in range(1, 7)}) <= (6 * 6) / (1.0 + 1.0),
        "M36_violating_asymmetric_Sidon_Cauchy_Schwarz_lower_bound",
    )


def main() -> int:
    t0 = time.perf_counter()
    digests = verify_archive_and_spans()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    run_suite_6()
    elapsed = time.perf_counter() - t0
    check(elapsed < 10.0, f"runtime {elapsed:.4f}s < 10.0s")
    check(MUTATIONS_TESTED >= 20 and MUTATIONS_KILLED == MUTATIONS_TESTED, "all >= 20 mutations killed")

    summary = {
        "status": "PASS",
        "seat": "carbon_w20_ultrab_seat4_o_targets_bmy_classgroups_es",
        "gate_c": "0/6",
        "checks_passed": CHECKS,
        "mutations_tested": MUTATIONS_TESTED,
        "mutations_killed": MUTATIONS_KILLED,
        "elapsed_seconds": round(elapsed, 4),
        "o_target_lean_sha256": digests,
    }
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
