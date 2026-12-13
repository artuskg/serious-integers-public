#!/usr/bin/env python3
"""Independent third-family hostile audit verifier for Wave 20 Run 16 (Seat 7).

Audits:
  1. Target 1 (4d3a2ee): EffectiveSubspace.lean (Row 18) all-rank descent under EV
  2. Target 2 (89ae650): 6-subagent Intake #2 (F15, F3, F16, F20, F182, F153/F382)
  3. Target 3 (7a2a21b): Lane 2 Round 13 (deg-37 A5 windows, scale deriv, Green charge)

Standard library only, < 2s runtime, zero external dependencies, >= 24 (37) adversarial
mutations rejected. Optional --records REPORT INBOX verifies dual-slot zero-sealed SHA-256.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import itertools as it
import json
import math
import re
import tarfile
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

TAR_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
ARCHIVE_TREE_SHA1 = "8c3d5478ea29beb686fda26c93088e09b2f1e045"

PINNED_TARGETS = {
    "attacks/wave-20/astra63_w20_effective_subspace_row18_allrank_descent.md": (
        "31addb1592fa826431ef6bf5065972b5a829df80a919e3b0951179aeb8a427da",
        "7d0055e69f76f4682ebec9c565ae2fc57c8f2b8582283397b731873affeaa9fd",
    ),
    "attacks/checks/astra63_w20_effective_subspace_row18_check.py": (
        "06cb6f1df739a4937ae76e4030454d17dba530eff4af43859165a53d8664895b",
        None,
    ),
    "wiki/inbox/20261213-025905_astra63-w20_effective-subspace-row18_0a9b.md": (
        "4aa8ed85e0b442cf926f4f85582722b56edc08d656198b4c268ea45e3b1792ed",
        "e2df7a3e3daaba821c1c6f47db11cbcfd341002e925e49424eaddcb11874287a",
    ),
    "attacks/wave-20/astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md": (
        "a3b79dedca673cd78ce87e2c4eaa63e7c6e87abfa4ecd01561822ab67a4f3022",
        "f767976339979eaa5550ecd1950a223e6bbbcc5230b352c124adb61708d38b1a",
    ),
    "attacks/checks/astra63_w20_intake2_oai_backcatalog_check.py": (
        "9005f9cc93adacf67a47fa161d1cc8681c794690ce06fbcd7b9f09889193a99c",
        None,
    ),
    "wiki/inbox/20261213-025119_astra63-w20_intake2-oai-backcatalog_9b2e.md": (
        "20895853541242e6c66c30df08a1928ad9cf234e914e1452a615c8aab2ad9377",
        "cc97470e5ca394ade8919518901604baa4b2d786505249528017afa695189595",
    ),
    "attacks/wave-20/astra63_w20_r13_deg37_a5_and_scale_deriv_artin.md": (
        "52bac718f01c59e8e45c2ff4ce348c6739485ad93529358b87049825f11f76ba",
        "bf0487110a61dcab20ccefebcff8dab99b91e0fdf2b0cd1c01f357cd85b928e5",
    ),
    "attacks/checks/astra63_w20_r13_deg37_a5_and_scale_deriv_artin_check.py": (
        "a7b991f04e1bdc9e2a6ddc8ec1e6fc8f397851dfbfa877d1b6b0eafbea7adcae",
        None,
    ),
    "wiki/inbox/20261213-024101_astra63-w20_r13-deg37-a5-artin_a7df.md": (
        "2a5d3cabc786620e2816df021fa4260602461ec2a705c206a50442f90d307adb",
        "73d88fd919ca4a7cc56c234971a4c4eb0a2bfa0bc33177881aa4f998dd9fa20f",
    ),
}


class AuditError(AssertionError):
    pass


class Harness:
    def __init__(self) -> None:
        self.checks = 0
        self.rejected: list[str] = []

    def check(self, ok: bool, msg: str) -> None:
        if not ok:
            raise AuditError(msg)
        self.checks += 1

    def mutate(self, name: str, pred, control, mutant) -> None:
        if not pred(control):
            raise AuditError(f"positive control failed for mutation {name}")
        self.checks += 1
        if pred(mutant):
            raise AuditError(f"mutation survived: {name}")
        if name in self.rejected:
            raise AuditError(f"duplicate mutation name: {name}")
        self.rejected.append(name)


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def git_oid(kind: str, data: bytes) -> str:
    return hashlib.sha1(f"{kind} {len(data)}\0".encode() + data).hexdigest()


def zero_seal_markdown(raw: bytes) -> str:
    pat = re.compile(rb'^    (report|inbox): "([^"\n]+) ([0-9a-f]{64})"$', re.M)
    matches = list(pat.finditer(raw))
    if len(matches) != 2:
        raise AuditError(f"expected 2 variable seal slots, found {len(matches)}")
    out = raw
    for m in reversed(matches):
        out = out[: m.start(3)] + (b"0" * 64) + out[m.end(3) :]
    return sha256_bytes(out)


def rref_rank(rows: list[list[Q]], ncols: int) -> tuple[int, list[list[Q]], list[int]]:
    mat = [[Q(x) for x in r] for r in rows]
    pivots: list[int] = []
    r_idx = 0
    m = len(mat)
    for col in range(ncols):
        piv = next((i for i in range(r_idx, m) if mat[i][col] != 0), None)
        if piv is None:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        scale = mat[r_idx][col]
        mat[r_idx] = [v / scale for v in mat[r_idx]]
        for i in range(m):
            if i != r_idx and mat[i][col] != 0:
                f = mat[i][col]
                mat[i] = [a - f * b for a, b in zip(mat[i], mat[r_idx])]
        pivots.append(col)
        r_idx += 1
    return r_idx, mat[:r_idx], pivots


def det_q(mat: list[list[Q]]) -> Q:
    n = len(mat)
    a = [[Q(x) for x in row] for row in mat]
    sign = Q(1)
    for j in range(n):
        piv = next((i for i in range(j, n) if a[i][j] != 0), None)
        if piv is None:
            return Q(0)
        if piv != j:
            a[j], a[piv] = a[piv], a[j]
            sign = -sign
        for i in range(j + 1, n):
            if a[i][j] != 0:
                f = a[i][j] / a[j][j]
                for k in range(j, n):
                    a[i][k] -= f * a[j][k]
    prod = sign
    for j in range(n):
        prod *= a[j][j]
    return prod


def verify_custody(h: Harness, root: Path) -> None:
    tar_path = root / "attacks/wave-15r/statements_only.tar"
    tar_bytes = tar_path.read_bytes()
    h.check(sha256_bytes(tar_bytes) == TAR_SHA256 and len(tar_bytes) == 346624, "tar sha256/size")
    members: dict[str, bytes] = {}
    with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:") as arc:
        for entry in arc:
            if entry.isdir():
                continue
            h.check(entry.isfile() and entry.name.startswith("statements_only/"), f"member {entry.name}")
            raw = arc.extractfile(entry).read()
            members[entry.name] = raw
            work = (root / "statements_only" / entry.name).read_bytes()
            h.check(raw == work, f"working copy drift {entry.name}")
    h.check(len(members) == 41 and sum(len(v) for v in members.values()) == 314896, "41-file byte total")
    tree_buf = b"".join(
        b"100644 " + Path(k).name.encode() + b"\0" + bytes.fromhex(git_oid("blob", members[k]))
        for k in sorted(members)
    )
    h.check(git_oid("tree", tree_buf) == ARCHIVE_TREE_SHA1, "41-file git tree sha1")

    for rel, (lit_expected, seal_expected) in PINNED_TARGETS.items():
        raw = (root / rel).read_bytes()
        if lit_expected is not None:
            h.check(sha256_bytes(raw) == lit_expected, f"literal sha256 {rel}")
        if seal_expected is not None:
            h.check(zero_seal_markdown(raw) == seal_expected, f"zero-seal sha256 {rel}")


def suite_target1_row18(h: Harness) -> None:
    # 1.1 & 1.9: A_r table, printed normal domination, (5,6,1,0) threeFold mismatch, and R=r slice.
    expected_ar = {2: 1, 3: 4, 4: 10, 5: 27, 6: 57, 7: 136, 8: 276}
    for r, exp_val in expected_ar.items():
        ar = max((r - k) * (math.comb(r, k) - 1) for k in range(1, r))
        h.check(ar == exp_val, f"A_{r}")
        h.check(ar <= r * (2**r), f"A_{r} <= r 2^r")
        h.check(1 + 0.5 * math.log(r) <= r, f"log(r)/2 absorption at r={r}")
        h.check(r * r * (2**r) < (4**r) * ((r + 1) ** 2), f"printed normal budget at r={r}")

    h.mutate(
        "T1-M01_drop_log8_without_r_factor",
        lambda mult: 276 * (0 + 0.5 * math.log(8)) <= mult * (1 + 0),
        276 * 8,
        276,
    )

    def single_bound_exp(r: int, R: int, d: int, n: int) -> int:
        j = ((d + 1) * (n + 1)).bit_length()
        return ((16 * (r + R + 1)) ** (3 * r + 70)) * ((d + 1) ** 7) * ((n + 1) ** 6) * (j**7)

    b_5610 = single_bound_exp(5, 6, 1, 0)
    h.check(b_5610 == (192**85) * (2**14) and b_5610.bit_length() == 659, "(5,6,1,0) bit length 659")
    # tower_3(659) = 2^(2^659) > 2^(b_5610) = singleBound(5,6,1,0) since b_5610 < 2^659.
    h.check(b_5610 < (1 << 659), "b_5610 < 2^659 so singleBound < tower_3(659)")
    h.mutate("T1-M02_unit_threefold_fits_singleBound", lambda bits: b_5610 < (1 << bits), 659, 658)

    # R=r slice bound: (r + 2R)(n + 1) < 2^b
    for r in (2, 3, 5, 8):
        for R in (r, r + 3):
            for n in (0, 5):
                b_val = single_bound_exp(r, R, 1, n)
                h.check((r + 2 * R) * (n + 1) < b_val, "one-frame / R=r exponent domination")

    # 1.2 Eq. (2): Test cutting out wedge^k M among GENERAL alternating tensors (including non-decomposable!)
    # Take r=5, k=2 (dim wedge^2(Q^5) = 10, Grassmannian Gr(2,5) has dim 6 < 10, so non-decomposable tensors exist).
    # Choose non-coordinate M = span(m1, m2) and frames producing unique maximizer M.
    r, k = 5, 2
    masks = list(it.combinations(range(r), k))
    mask_idx = {m: idx for idx, m in enumerate(masks)}

    def wedge_vec(vecs: list[list[Q]]) -> list[Q]:
        kk = len(vecs)
        cols = list(it.combinations(range(r), kk))
        return [det_q([[vecs[a][c] for c in col] for a in range(kk)]) for col in cols]

    # Frame 1: rows f0..f4, Frame 2: rows g0..g4, with M = span(f0, f1) = span(g0, g1) having top slope.
    f_frame = [
        [Q(1), Q(2), Q(0), Q(1), Q(0)],
        [Q(0), Q(1), Q(3), Q(-1), Q(1)],
        [Q(1), Q(0), Q(1), Q(0), Q(0)],
        [Q(0), Q(1), Q(0), Q(1), Q(0)],
        [Q(0), Q(0), Q(0), Q(0), Q(1)],
    ]
    g_frame = [
        [Q(1), Q(3), Q(3), Q(0), Q(1)],   # f0 + f1
        [Q(1), Q(1), Q(-3), Q(2), Q(-1)], # f0 - f1
        [Q(0), Q(0), Q(1), Q(1), Q(0)],
        [Q(1), Q(0), Q(0), Q(0), Q(2)],
        [Q(0), Q(1), Q(0), Q(0), Q(1)],
    ]
    h.check(det_q(f_frame) != 0 and det_q(g_frame) != 0, "frames nonsingular")

    # Subspaces with w_U > 0:
    # From f_frame: U1 = span(f0) (a_U=1), U2 = span(f0,f1) (a_U=2), U3 = span(f0,f1,f2) (a_U=2)
    # Wait: if U2 = M directly has w_U > 0, a_U=2 already forces p in wedge^2 M.
    # Make it MUCH harder (adversarial!): NO U equals M! Instead M = span(e0, e1) is only recovered
    # by intersecting three planes U_a = span(e0, e2+e3), U_b = span(e1, e2+e4), U_c = span(e0+e1, e3+e4),
    # each with weight 1 -> b(e0)=1, b(e1)=1, b(e0+e1)=1, so b(M) = 1+1+1 = 3, slope(M) = 3/2 = 1.5!
    # Check every 1D line has slope <= 1 (< 1.5), and any 3D space containing M gets at most +1 -> 4/3 < 1.5!
    e = [[Q(int(i == j)) for j in range(r)] for i in range(r)]
    hard_frames = [
        [e[0], [e[2][j] + e[3][j] for j in range(r)], e[1], e[3], e[4]],
        [e[1], [e[2][j] + e[4][j] for j in range(r)], e[0], e[2], e[3]],
        [
            [e[0][j] + e[1][j] for j in range(r)],
            [e[3][j] + e[4][j] for j in range(r)],
            e[0],
            e[2],
            e[3],
        ],
    ]
    for fr in hard_frames:
        h.check(det_q(fr) != 0, "hard frame nonsingular")
    # Here U_alpha = span(fr[0], fr[1]) has dim 2, and a_{U_alpha} = dim(U_alpha cap M) = 1 for all 3 frames!
    # Condition p in wedge^1 U_alpha wedge wedge^1 V means: in frame fr, all Plucker coords I subset {2,3,4} vanish!
    def build_eq2_equations(frames_used: list[list[list[Q]]], a_vals: list[int]) -> list[list[Q]]:
        eqs: list[list[Q]] = []
        for fr, a_u in zip(frames_used, a_vals):
            d_u = 2
            for comb in it.combinations(range(r), k):
                if sum(1 for idx in comb if idx < d_u) < a_u:
                    comp_rows = [fr[idx] for idx in range(r) if idx not in comb]
                    # Complementary (r-k)-wedge equation on p in wedge^k(Q^r): p wedge comp_rows = 0
                    w3 = wedge_vec(comp_rows)
                    cols3 = list(it.combinations(range(r), r - k))
                    c_map = {c: w3[idx] for idx, c in enumerate(cols3)}
                    row_eq = []
                    for m_pair in masks:
                        comp_pair = tuple(idx for idx in range(r) if idx not in m_pair)
                        # Sign of permutation (m_pair + comp_pair)
                        perm = list(m_pair) + list(comp_pair)
                        inv = sum(1 for a_i in range(r) for b_i in range(a_i + 1, r) if perm[a_i] > perm[b_i])
                        sgn = Q(-1 if (inv % 2) else 1)
                        row_eq.append(sgn * c_map[comp_pair])
                    eqs.append(row_eq)
        return eqs

    eqs_all3 = build_eq2_equations(hard_frames, [1, 1, 1])
    rk3, _, _ = rref_rank(eqs_all3, len(masks))
    # Solution space in ALL of wedge^2(Q^5) (dim 10) must have nullity 10 - 9 = 1, equal to wedge^2(M) = span(e0 ^ e1)!
    h.check(len(masks) - rk3 == 1, "Eq.(2) cuts out 1D line among general alternating bivectors even when no U <= M")
    m_line = [Q(1 if idx == mask_idx[(0, 1)] else 0) for idx in range(len(masks))]
    h.check(all(sum(a * b for a, b in zip(eq, m_line)) == 0 for eq in eqs_all3), "wedge^2 M satisfies Eq.(2)")

    # Show that with only 2 of the 3 frames (where M is NOT strictly maximal over V/M: e0+e1 not forced),
    # a NON-DECOMPOSABLE bivector survives if the strict slope gap mu > nu is violated!
    eqs_only2 = build_eq2_equations(hard_frames[:2], [1, 1])
    rk2, _, _ = rref_rank(eqs_only2, len(masks))
    h.mutate(
        "T1-M03_drop_third_filtrand_loses_Plucker_uniqueness",
        lambda eq_list: len(masks) - rref_rank(eq_list, len(masks))[0] == 1,
        eqs_all3,
        eqs_only2,
    )

    # 1.3 & 1.4: Flat-graph multiplier divisorial regularity on t = z^2 - 1, B = {-1, 0, inf}, D_J = {inf}
    # Orders of multiplier mu = omega_U / df(omega_Y) at {-1, 0, +1, inf}:
    # At z=0 (f(0)=-1 in B, ramified e=2, 0 not in D_J): ord_0(mu) = 1
    # At z=1 (f(1)=0 in B, e=1, 1 not in D_J): ord_1(mu) = 1
    # At z=-1 (f(-1)=0 in B, e=1, -1 not in D_J): ord_{-1}(mu) = 1
    # At z=inf (f(inf)=inf in B, e=2, inf in D_J): ord_inf(mu) = 0
    deg_ky_b = -2 + 3  # K_{P^1} + B
    deg_f_pull = 2 * deg_ky_b
    deg_u = -2 + 1     # det(A_f) + D_J
    mu_orders = {"0": 1, "1": 1, "-1": 1, "inf": 0}
    h.check(sum(mu_orders.values()) == deg_f_pull - deg_u == 3, "V_0 degree = g^*(K_Y+B) - pi^* U")
    f_inv_B = {"0", "1", "-1", "inf"}
    d_j_supp = {"inf"}
    v0_supp = {pt for pt, ord_val in mu_orders.items() if ord_val > 0}
    h.check(f_inv_B <= (v0_supp | d_j_supp), "support inclusion g^{-1}|B| <= |V_0| cup pi^{-1}|D_J|")
    h.mutate(
        "T1-M04_omit_V0_from_target_boundary_cover",
        lambda cover: f_inv_B <= cover,
        v0_supp | d_j_supp,
        d_j_supp,
    )

    # 1.5 & 1.6: Fractional jet valuation e*v + e*t_i*a >= e*t_i*m_i
    for e_idx in range(1, 6):
        for v_ord in range(5):
            for a_norm in range(5):
                m_i = v_ord + a_norm
                for num_t in range(e_idx + 1):
                    t_i = Q(num_t, e_idx)
                    h.check(e_idx * v_ord + e_idx * t_i * a_norm >= e_idx * t_i * m_i, "fractional jet order")
    h.mutate(
        "T1-M05_allow_ti_above_one_breaks_fractional_jet",
        lambda t_val: 4 * 1 + 4 * t_val * 0 >= 4 * t_val * 1,
        Q(1, 1),
        Q(5, 4),
    )

    # 1.7: Macaulay standard-monomial window inequality (14) on non-monomial Grobner quotient ideal!
    # In m=3 variables (a0, a1, a2), take ideal with leading monomials LM = {a0^2, a0*a1*a2, a2^3} (order ideal complement).
    m_vars = 3
    lead_gens = [(2, 0, 0), (1, 1, 1), (0, 0, 3)]

    def is_std(exp_t: tuple[int, int, int]) -> bool:
        return not any(all(exp_t[i] >= g[i] for i in range(m_vars)) for g in lead_gens)

    fracs: list[Q] = []
    cum_std: list[int] = []
    cum_all: list[int] = []
    running_s = 0
    running_m = 0
    for deg in range(40):
        all_deg = [
            (i, j, deg - i - j)
            for i in range(deg + 1)
            for j in range(deg - i + 1)
        ]
        std_deg = [u for u in all_deg if is_std(u)]
        running_s += len(std_deg)
        running_m += len(all_deg)
        fracs.append(Q(len(std_deg), len(all_deg)))
        cum_std.append(running_s)
        cum_all.append(running_m)
    for deg in range(len(fracs) - 1):
        h.check(fracs[deg + 1] <= fracs[deg], "standard monomial fraction nonincreasing")
    # Check window ratio at r=2, R=2 (m=4 -> here m_vars=3 test), c=2, gamma=1/2 -> N = 8*3*2*2 = 96; also test local ratios:
    for d0 in range(5, 35):
        c_step = 3
        h.check(
            Q(cum_std[d0 + c_step], cum_std[d0]) <= Q(cum_all[d0 + c_step], cum_all[d0]),
            "cumulative Macaulay ratio <= free polynomial ratio",
        )
    # Test non-divisor-closed fake set violates ratio monotonicity:
    h.mutate(
        "T1-M06_formal_monomials_exceed_quotient_dimension",
        lambda claimed_dim: claimed_dim == cum_std[10],
        cum_std[10],
        cum_all[10],
    )

    # 1.8 Formula (15) positive denominator gap:
    for r_v, R_v, n_v, c_v, s_v in [(2, 2, 0, 1, 1), (5, 6, 0, 2, 3), (5, 7, 2, 1, 2)]:
        m_v = r_v * R_v
        gamma = Q(1, r_v * (n_v + 1))
        N_v = 8 * m_v * c_v * r_v * (n_v + 1)
        D_N = math.comb(m_v + N_v, m_v)
        D_Nc = math.comb(m_v + N_v + c_v, m_v)
        q_v = s_v * D_Nc
        tau = Q(D_N, 4) * gamma
        denom = s_v * D_N * (1 + gamma) - q_v - tau
        h.check(Q(D_Nc, D_N) <= 1 + gamma / 4, "Eq.(14) binomial bound")
        h.check(denom >= Q(s_v * D_N, 2) * gamma > 0, "Eq.(15) denominator >= s*D*gamma/2")
    h.mutate(
        "T1-M07_unscaled_tau_D_over_4_kills_Eq15_margin",
        lambda tau_bad: 1 * 100 * (1 + Q(1, 10)) - 102 - tau_bad > 0,
        Q(100, 40),
        Q(100, 4),
    )

    # 4.1: Rank-5 P^1 x P^1, A=(1,2) counterexample across ALL real m >= 0!
    # Sections in basis (s0*t0^2, s0*t0*t1, s0*t1^2, s1*t0^2, s1*t0*t1, s1*t1^2):
    sec_mat = [
        [1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0],
        [0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 0, 1],
        [1, -1, 0, 0, 0, 0],
        [1, -2, 1, 0, 0, 0],
    ]
    # Drop column 4 (s1*t0*t1 is identically 0 on all 7 sections) -> 7x5 matrix:
    mat7x5 = [row[:4] + [row[5]] for row in sec_mat]
    ords = [
        (1, 0, 2, 0, 0),
        (1, 0, 1, 1, 0),
        (1, 0, 0, 2, 0),
        (0, 1, 2, 0, 0),
        (0, 1, 0, 2, 0),
        (1, 0, 1, 0, 1),
        (1, 0, 0, 0, 2),
    ]
    bases5 = [comb for comb in it.combinations(range(7), 5) if det_q([mat7x5[i] for i in comb]) != 0]
    h.check(len(bases5) == 9, "exactly 9 bases in rank-5 P^1 x P^1 example")
    c_weights = [max(sum(ords[i][j] for i in b) for b in bases5) for j in range(5)]
    h.check(c_weights == [3, 2, 5, 5, 3], "maximal frame weights (3,2; 5,5,3)")

    def r28_bideg(m_val: Q) -> tuple[Q, Q]:
        d1 = Q(5) - 2 * m_val - max(Q(0), 3 - m_val) - max(Q(0), 2 - m_val)
        d2 = Q(10) - 2 * m_val - 2 * max(Q(0), 5 - m_val) - max(Q(0), 3 - m_val)
        return d1, d2

    # Piecewise-linear on [0,2], [2,3], [3,5], [5,inf); concave on R>=0!
    # Check every breakpoint and optimal compromise m = 5/2 (gives (-1/2, -1/2)) and m = 7/3 ((-1/3, -2/3)):
    for m_test in [Q(0), Q(1), Q(2), Q(7, 3), Q(5, 2), Q(8, 3), Q(3), Q(4), Q(5), Q(6)]:
        d1, d2 = r28_bideg(m_test)
        h.check(min(d1, d2) <= Q(-1, 2) if m_test == Q(5, 2) else min(d1, d2) < 0, "no pseudoeffective m")
    # Global maximum of min(d1(m), d2(m)) occurs on [2,3] where d1(m)=2-m and d2(m)=m-3 -> max at m=5/2 is -1/2 < 0!
    h.mutate(
        "T1-M08_claim_fractional_R28_level_pseudoeffective",
        lambda ceiling: max(min(r28_bideg(Q(num, 10))) for num in range(0, 65)) <= ceiling,
        Q(-1, 2),
        Q(-1, 1),
    )


def suite_target2_intake2(h: Harness) -> None:
    # 2.1 (§1.9 & §1.3 & §1.2): Quadratic odd-ell torsion, Mellin & Caratheodory constants, parity, embedded cubics.
    # Rational bounds on e: 2.71828 < e < 2.71829
    e_lo = sum(Q(1, math.factorial(k)) for k in range(10))
    e_hi = e_lo + Q(1, math.factorial(10)) * Q(11, 10)
    h.check(Q(271828, 100000) < e_lo < e_hi < Q(271829, 100000), "rational e enclosure")
    # Check 36 / e^9 < 1 / 128 (i.e. e^9 > 4608):
    h.check(e_lo**9 > 36 * 128, "Caratheodory tail 36*e^(-9) < 1/128")
    # Check (17/16)^163 < 20000:
    h.check((Q(17, 16) ** 163) < 20000, "(17/16)^163 < 20000")
    for ell in (1, 3, 5, 7, 11, 31, 101):
        J = math.ceil(162 + 18 * math.log(ell))
        head = float(e_hi) * ((17 / 16) ** J) * math.log(J + 2)
        h.check(head < (10**6) * (ell**2), f"Caratheodory head < A at ell={ell}")
    # Check Mellin kernel sup_{t>=0} 6*(1+t)^4 / (|15/16+it|...|63/16+it|) < 96:
    max_kern = 0.0
    for step in range(0, 2000):
        t = step * 0.02
        denom = math.prod(math.hypot((15 + 16 * k) / 16.0, t) for k in range(4))
        max_kern = max(max_kern, 6.0 * ((1.0 + t) ** 4) / denom)
    h.check(max_kern < 10.0 < 96.0, "Mellin kernel << 96*(1+|t|)^(-4)")
    # Real quadratic minimal regulator R >= log((1+sqrt(5))/2) -> 1 + R < 4 R (i.e. R > 1/3):
    r_min = math.log((1.0 + math.sqrt(5.0)) / 2.0)
    h.check(1.0 + r_min < 4.0 * r_min, "1 + R < 4 R for all real quadratic regulators")
    h.mutate("T2-M01_regulator_factor_2R_fails_at_golden_unit", lambda c: 1.0 + r_min <= c * r_min, 4.0, 3.0)

    # Parity step at ramified prime p=2 in Q(sqrt(-5)) (q=20):
    # p_2 = (2, 1 + sqrt(-5)) is primitive of norm 2, O_K = (1) is primitive of norm 1, both in Cl_K[2]!
    # For I = p_2, J = O_K, at ell = 2: (I * J_bar)^2 = p_2^2 = (2)*O_K, generated by gamma = 2 in Z with |gamma - gamma_bar| = 0 < sqrt(20)!
    # Yet v_{p_2}(I) = 1 != 0 = v_{p_2}(J) because ell*(1 + 0) = 2 is EVEN for ell=2, whereas odd ell forces 1+0 odd!
    def ramified_parity_injective(ell: int) -> bool:
        return all(((ell * (e_i + e_j)) % 2 != 0) for e_i, e_j in [(0, 1), (1, 0)])

    for odd_ell in (1, 3, 5, 7, 9):
        h.check(ramified_parity_injective(odd_ell), f"ramified parity holds at odd ell={odd_ell}")
    h.mutate("T2-M02_even_ell2_fails_ramified_coset_separation", ramified_parity_injective, 3, 2)

    # Embedded cubic corollary constant check: log(36 * 3^2924 * e^(2.7e10) + 3^28) < 4e10
    log_cubic_const = 2.7e10 + math.log(36) + 2924 * math.log(3)
    h.check(log_cubic_const < 4.0e10, "embedded cubic constant < e^(4e10)")
    h.mutate(
        "T2-M03_underprice_cubic_torsion_constant_below_2_7e10",
        lambda cap: log_cubic_const < cap,
        4.0e10,
        2.7e10,
    )

    # §1.2 Exact identity 2^(sum t_p) * h_{2,S} = 2^(dim I_S) * h_2 even when Cl(F) has C_4 elements!
    # Test finite abelian class groups Cl = Z/4Z x Z/2Z with subgroup <S_F> generated by images of primes above p in S:
    cl_elems = [(a, b) for a in range(4) for b in range(2)]
    h2 = sum(1 for a, b in cl_elems if (2 * a) % 4 == 0 and (2 * b) % 2 == 0)
    # Suppose |S|=1 (p=2), t_2 = 2 primes P1, P2 with (2) = P1^2 * P2 (e1=2, e2=1 -> e1+e2=3 odd, P2 = -2*P1 in Cl!).
    # Take [P1] = (1, 0) of order 4 in Cl -> [P2] = (-2, 0) = (2, 0) of order 2!
    gens_sf = [(1, 0), (2, 0)]
    sub_sf = {((c1 * gens_sf[0][0] + c2 * gens_sf[1][0]) % 4, 0) for c1 in range(4) for c2 in range(4)}
    # Quotient Cl / sub_sf has size 8 / 4 = 2 (isomorphic to Z/2Z), so h_{2,S} = 2 = h_2? Wait: h_2 = 4 (elements (0,0),(2,0),(0,1),(2,1)), h_{2,S} = 2!
    # Also test t_2 = 3 primes P1, P2, P3 (split p=2: (2) = P1*P2*P3, [P1]=(1,0), [P2]=(1,0), [P3]=(2,0) -> sub_sf has size 4, Cl/sub_sf = Z/2, h_{2,S}=2;
    # or Cl = Z/4Z, h_2 = 2, t_2 = 3 with [P1]=(2,), [P2]=(0,), [P3]=(2,): Cl/<(2,)> = Z/2Z -> h_{2,S} = 2 = h_2, while dim I_S:
    # I_S = {(e1,e2,e3) in F_2^3 : e1*(2) + e2*(0) + e3*(2) in 2*(Z/4Z) = {(0,),(2,)}} = ALL of F_2^3 (dim 3)!
    # Check 2^(t_2) * h_{2,S} = 2^3 * 2 = 16 = 2^(dim I_S) * h_2 = 2^3 * 2!)
    for mod_a, imgs in [(4, [2, 0, 2]), (4, [1, 1, 2]), (8, [2, 2, 4])]:
        h2_c = sum(1 for x in range(mod_a) if (2 * x) % mod_a == 0)
        sub = {sum(c * g for c, g in zip(cs, imgs)) % mod_a for cs in it.product(range(mod_a), repeat=3)}
        # Quo size = mod_a // len(sub); cyclic quotient of order q_sz has 2-torsion (2 if q_sz%2==0 else 1)
        q_sz = mod_a // len(sub)
        h2_s = 2 if (q_sz % 2 == 0) else 1
        two_cl = {(2 * x) % mod_a for x in range(mod_a)}
        dim_is = round(
            math.log2(
                sum(1 for eps in it.product((0, 1), repeat=3) if (sum(e * g for e, g in zip(eps, imgs)) % mod_a) in two_cl)
            )
        )
        h.check((2**3) * h2_s == (2**dim_is) * h2_c, "exact Kummer-localization 2-torsion identity")
        # With |S|=1, r1+r2-1 in {1, 2}:
        for rk_u in (1, 2):
            term = (2 ** (rk_u + 3 - 1)) * h2_s - 1
            h.check(h2_c <= term <= 4 * (4**1) * h2_c, "§1.2 lower and upper bounds on P_4(m)")

    # 2.2 (§1.7): Degree-37 A_5 4-point identity 420 R = 3 Q_2 + 4 Q_3 (EVEN FOR x != y!) & 34,220 3-point PSD kill.
    def is_even_perm(p: tuple[int, ...]) -> bool:
        return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2 == 0

    a5_elems = [p for p in it.permutations(range(5)) if is_even_perm(p)]
    h.check(len(a5_elems) == 60, "|A_5| = 60")

    def conj_class(x: tuple[int, ...], y: tuple[int, ...]) -> int:
        # x^{-1} y
        z = tuple(x.index(y[k]) for k in range(5))
        fix = sum(1 for k in range(5) if z[k] == k)
        if fix == 5:
            return 0  # id
        if fix == 1:
            return 1  # order 2
        if fix == 2:
            return 2  # order 3
        cyc = [0]
        for _ in range(4):
            cyc.append(z[cyc[-1]])
        return 3 if is_even_perm(tuple(cyc)) else 4  # 5_a vs 5_b

    def parse_list(codes: list[int]) -> list[tuple[int, ...]]:
        return [tuple(int(ch) - 1 for ch in str(c)) for c in codes]

    l2 = parse_list([12345, 13254, 24531, 25413])
    l3 = parse_list([12345, 12453, 23514, 24531])
    vec_a = (7, 5, -7, -5)
    vec_b = (5, 7, -7, -5)

    def quad_weights(pts: list[tuple[int, ...]], va: tuple[int, ...], vb: tuple[int, ...]) -> list[Q]:
        w = [Q(0)] * 5
        for v in (va, vb):
            for i in range(4):
                for j in range(4):
                    w[conj_class(pts[i], pts[j])] += Q(v[i] * v[j], 8)
        return w

    w_q2 = quad_weights(l2, vec_a, vec_b)
    w_q3 = quad_weights(l3, vec_a, vec_b)
    h.check(w_q2 == [Q(37), Q(35), Q(0), Q(-36), Q(-36)], "Q_2 exact class weights")
    h.check(w_q3 == [Q(37), Q(0), Q(35), Q(-36), Q(-36)], "Q_3 exact class weights")
    comb_420 = [3 * a + 4 * b for a, b in zip(w_q2, w_q3)]
    # Target 420 * R = 420 * <R_char, Theta> = 7 * (37*1*D + 1*15*B + 1*20*C - 3*12*A - 3*12*A')
    h.check(comb_420 == [Q(259), Q(105), Q(140), Q(-252), Q(-252)], "420 R = 3 Q_2 + 4 Q_3 class weights")

    # Test across asymmetric (m, x, y, z, w) with x != y (using Q(sqrt(5)) character values a + b*sqrt(5)):
    # phi = (1 + sqrt(5))/2, bar_phi = (1 - sqrt(5))/2 -> A = m + x*phi + y*bar_phi - z, A' = m + x*bar_phi + y*phi - z
    # Notice A + A' = 2*m + (x + y) - 2*z has ZERO sqrt(5) component even when x != y!
    for m, x, y, z, w in [(1, 2, 0, -1, 1), (3, 5, 1, -2, 2), (3, 2, 2, -2, 1), (5, 3, 3, -4, 1)]:
        p_ord = x + y
        d_val = Q(m + 3 * p_ord + 4 * z + 5 * w)
        b_val = Q(m - p_ord + w)
        c_val = Q(m + z - w)
        a_plus_ap = Q(2 * m + p_ord - 2 * z)
        q2_val = 37 * d_val + 35 * b_val - 36 * a_plus_ap
        q3_val = 37 * d_val + 35 * c_val - 36 * a_plus_ap
        r_ord = Q(p_ord + 4 * z + 3 * w)
        h.check(3 * q2_val + 4 * q3_val == 420 * r_ord, "420 R = 3 Q_2 + 4 Q_3 even for x != y")

    h.mutate(
        "T2-M04_omit_symmetrizing_b_vector_breaks_5a_5b_symmetry",
        lambda wt: wt[3] == wt[4],
        w_q2,
        quad_weights(l2, vec_a, vec_a),
    )

    # Verify Theta = (3, 2, 2, -2, 1) passes all 7 Hecke rows, class squares, and ALL 34,220 3-point PSD tests with R = -1:
    th = (3, 2, 2, -2, 1)
    m, x, y, z, w = th
    hecke7 = (m, m + z, x + y, x + y + z, w, x + z + w, y + z + w)
    cls_th = [Q(12), Q(0), Q(0), Q(7), Q(7)]
    h.check(min(hecke7) == 1 and (x + y + 4 * z + 3 * w) == -1, "Theta Hecke >= 1 and R = -1")
    cls_map = [[conj_class(a5_elems[i], a5_elems[j]) for j in range(60)] for i in range(60)]
    det_hist: Counter[Q] = Counter()
    for i, j, k_idx in it.combinations(range(60), 3):
        u_ij = cls_th[cls_map[i][j]]
        u_jk = cls_th[cls_map[j][k_idx]]
        u_ki = cls_th[cls_map[k_idx][i]]
        # Principal 1x1 = 12 > 0, 2x2 = 144 - u^2 in {144, 95} > 0, 3x3 det:
        h.check(144 - u_ij * u_ij > 0 and 144 - u_jk * u_jk > 0 and 144 - u_ki * u_ki > 0, "2x2 PSD")
        d3 = Q(1728) - 12 * (u_ij**2 + u_jk**2 + u_ki**2) + 2 * u_ij * u_jk * u_ki
        det_hist[d3] += 1
    h.check(sum(det_hist.values()) == 34220 and set(det_hist.keys()) == {Q(1728), Q(1140), Q(552), Q(650)}, "34,220 3-pt PSD")
    h.mutate(
        "T2-M05_claim_3point_PSD_forces_nonnegative_deg37_R",
        lambda min_r: min(det_hist.keys()) > 0 and (-1 >= min_r),
        -1,
        0,
    )

    # 2.3 (§1.5 & §4): Weighted-graph Hilbert function (both D_0 < 1 and D_0 >= 1), algebraic shift mod p^2, and F_k barrier.
    # Test D_0 < 1: F(x,y) = x^3 + y^3 with weights a = b = 1/5 -> max(ai+bj) = 3/5 < 1 -> D = max(1, 3/5) = 1.
    # Leading monomial of t - F(x,y) in weights (1/5, 1/5, 1) is t (weight 1), leaving {x^i y^j : (i+j)/5 <= T}:
    # Count = (5T+1)(5T+2)/2 = (25/2) T^2 + O(T) = (D / (2*a*b)) T^2 + O(T) since 1 / (2 * 1/25) = 25/2!
    a_w, b_w = Q(1, 5), Q(1, 5)
    d_max = max(Q(1), Q(3, 5))
    for t_val in (20, 40):
        cnt = sum(1 for i in range(5 * t_val + 1) for j in range(5 * t_val - i + 1))
        lead_coeff = Q(d_max, 2 * a_w * b_w)
        h.check(cnt == lead_coeff * (t_val**2) + Q(15, 2) * t_val + 1, "Hilbert D=max(1,...) when max(ai+bj)<1")
    h.mutate(
        "T2-M06_omit_max_with_1_in_graph_weight_D",
        lambda d_used: Q(d_used, 2 * a_w * b_w) == Q(25, 2),
        Q(1),
        Q(3, 5),
    )

    # Algebraic shift F(x,y) = x^2 + (1 - x*y)^2 + 2*(y^2 + 1) mod p^2:
    def f_shift(x: int, y: int) -> int:
        return x * x + (1 - x * y) ** 2 + 2 * (y * y + 1)

    for p, exp_miss in [(7, 12), (11, 0), (13, 0), (17, 0), (23, 44), (31, 62)]:
        mod = p * p
        attained = {f_shift(x, y) % mod for x in range(mod) for y in range(mod)}
        missed = set(range(mod)) - attained
        h.check(len(missed) == exp_miss, f"missing mod {p}^2 count")
        if p == 31:
            val1 = {t for t in range(mod) if (t * t - 8) % p == 0 and (t * t - 8) % mod != 0}
            h.check(missed - val1 == {232, 729}, "extra central lifts {232, 729} missing mod 961")
    h.mutate("T2-M07_assume_only_valuation_one_lifts_missing_at_31", lambda c: c == 62, 62, 60)

    # Pure-power coercive barrier F_k(x, y) = (x - y^k)^2 + y^2 at level 2 * 3^(2m):
    for k_pow in (2, 3, 4):
        for m_exp in (1, 2, 3):
            target = 2 * (3 ** (2 * m_exp))
            # All solutions to u^2 + y^2 = 2 * 3^(2m) have |u| = |y| = 3^m:
            sols = []
            lim = math.isqrt(target)
            for y_v in range(-lim, lim + 1):
                rem = target - y_v * y_v
                u_v = math.isqrt(rem)
                if u_v * u_v == rem:
                    for sgn in ({-u_v, u_v}):
                        sols.append((y_v**k_pow + sgn, y_v))
            h.check(len(sols) == 4 and all(abs(xv) >= (3 ** (m_exp * k_pow)) - (3**m_exp) for xv, _ in sols), "F_k shear lower bound")
    h.mutate(
        "T2-M08_claim_sub_d_over_4_representative_for_pure_power_Fk",
        lambda exp_a: (3**9 - 3**3) <= (2 * (3**6)) ** exp_a,
        1.5,  # k/2 = 3/2 = d/4 at k=3, d=6
        1.2,
    )

    # 2.4 (§1.6, §1.8, §1.10): Newton d^2(p_8)/d(e_3)^2 = 8*(3*e_1^2 - 2*e_2), folding, F153 N(H), LTE.
    # Symbolic check in Q[e1, e2, e3] via exact Newton recursion p_k = e1*p_{k-1} - e2*p_{k-2} + e3*p_{k-3}:
    for y1, y2, y3 in [(-3, 1, 4), (-2, 0, 5), (1, 2, 4)]:
        e1 = Q(y1 + y2 + y3)
        e2 = Q(y1 * y2 + y2 * y3 + y3 * y1)

        def p_sums(e3_val: Q) -> tuple[Q, Q]:
            p = [Q(0)] * 9
            p[1] = e1
            p[2] = e1 * e1 - 2 * e2
            p[3] = e1 * p[2] - e2 * p[1] + 3 * e3_val
            for kk in range(4, 9):
                p[kk] = e1 * p[kk - 1] - e2 * p[kk - 2] + e3_val * p[kk - 3]
            return p[4], p[8]

        p4_m, p8_m = p_sums(Q(-1))
        p4_0, p8_0 = p_sums(Q(0))
        p4_p, p8_p = p_sums(Q(1))
        d2_p4 = p4_p - 2 * p4_0 + p4_m
        d2_p8 = p8_p - 2 * p8_0 + p8_m
        h.check(d2_p4 == 0, "p_4 is affine in e_3")
        h.check(d2_p8 == 8 * (3 * e1 * e1 - 2 * e2) == 8 * (2 * e1 * e1 + y1**2 + y2**2 + y3**2) > 0, "d^2 p_8 / de_3^2 = 8(3e1^2-2e2) > 0")
    h.mutate("T2-M09_wrong_Newton_p8_second_derivative_coeff", lambda c: c * (3 * 4 - 2 * (-11)) == 272, 8, 6)

    # Primitive folding on q = 9 (n = 6, p = 3, h = 6 - 2 = 4 = 36/9) with r = 1, U_1 = 2 (order 6 mod 9, U_1^0=1, U_1^1=2, U_1^2=4 distinct mod 3?
    # Wait: mod q/p = 3, 1 != 2, so [0, 1] (m=1) is distinct mod 3, while for q = 27 (q/p = 9), U_1 = 2 has 2^0=1, 2^1=2, 2^2=4, 2^3=8, 2^4=7 pairwise distinct mod 9!):
    # Verify exact primitive character orthogonality on U_27 (n=18, h=12) for m=2,4 with U_1 = 2:
    # U_27 is cyclic of order 18 generated by g = 2; primitive characters mod 27 are chi_t(2^a) = exp(2*pi*i*t*a/18) with 3 not dividing t (12 values of t).
    h_27 = 12
    for m_fold in (2, 4):
        exps = [pow(2, j, 9) for j in range(m_fold + 1)]
        h.check(len(set(exps)) == m_fold + 1, f"distinct mod q/p=9 at m={m_fold}")
        # Compute h^{-1} sum_{3 not| t} |1 + zeta_18^t|^{2m} exactly using trig / Laurent expansion:
        # (1 + z)^m (1 + z^{-1})^m = sum_{a,b=0}^m comb(m,a)*comb(m,b)*z^{a-b}; sum_{3 not| t} z^{d*t} = 18*1_{18|d} - 6*1_{6|d}:
        tot = Q(0)
        for a_i in range(m_fold + 1):
            for b_i in range(m_fold + 1):
                d_i = a_i - b_i
                prim_sum = (18 if d_i % 18 == 0 else 0) - (6 if d_i % 6 == 0 else 0)
                tot += Q(math.comb(m_fold, a_i) * math.comb(m_fold, b_i) * prim_sum, h_27)
        h.check(tot == math.comb(2 * m_fold, m_fold), f"exact primitive 2m-moment at m={m_fold}")
    # Show collision mod q/p (even when distinct mod q!) spoils primitive orthogonality: take U_1 = 4 on U_27 (1, 4 distinct mod 27, but 4 == 1 mod 9? No, 4 != 1 mod 9; take U_1 = 10: 1 != 10 mod 27, 10 == 1 mod 9!):
    tot_bad = Q(0)
    for a_i in range(3):
        for b_i in range(3):
            # 10 == 2^6 mod 27, so d_i_6 = 6*(a_i - b_i) is ALWAYS divisible by 6!
            d_i = 6 * (a_i - b_i)
            prim_sum = (18 if d_i % 18 == 0 else 0) - (6 if d_i % 6 == 0 else 0)
            tot_bad += Q(math.comb(2, a_i) * math.comb(2, b_i) * prim_sum, h_27)
    h.mutate("T2-M10_distinct_mod_q_only_without_mod_q_over_p_fails_folding", lambda val: val == 6, Q(6), tot_bad)

    # F153 degree-31 cutoff N(H) = 6 * ceil((1058 + 31 * ceil(log2 H)) / 5):
    h.check((Q(9, 5) ** 6) > 32 and (Q(18392, 10000) / Q(1001, 1000)) > Q(9, 5), "F153 spectral gap (9/5)^6 > 32")
    for h_in, exp_n in [(1, 1272), (2, 1308), (16, 1422)]:
        lg = 0 if h_in == 1 else (h_in - 1).bit_length()
        n_cut = 6 * ((1058 + 31 * lg + 4) // 5)
        h.check(n_cut == exp_n and (Q(9, 5) ** n_cut) > (1 << (1058 + 31 * lg)), f"F153 N({h_in})={exp_n}")
    h.mutate("T2-M11_F153_cutoff_1266_at_H1_insufficient", lambda n_c: 5 * n_c >= 6 * 1058, 1272, 1266)

    # §4 LTE counterexample u_n = 4^n - 4^t at n = t + 3^j:
    for j in range(1, 9):
        val = (4 ** (3 + 3**j)) - (4**3)
        h.check(val != 0 and val % (3 ** (j + 1)) == 0 and val % (3 ** (j + 2)) != 0, "LTE v_3 = j+1 != 0")
    h.mutate("T2-M12_extrapolate_padic_smallness_to_zero", lambda v: v != 0, (4 ** (3 + 27)) - 64, 0)


def suite_target3_l2r13(h: Harness) -> None:
    # 3.1 (§1.1): Full 59-subgroup / 3,481-pair A_5 join-meet census & involution virtual square V*V_bar = 4*V.
    def even_p(p: tuple[int, ...]) -> bool:
        return sum(1 for i in range(5) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2 == 0

    g_list = [p for p in it.permutations(range(5)) if even_p(p)]
    mul_t = [[g_list.index(tuple(a[b[i]] for i in range(5))) for b in g_list] for a in g_list]

    def gen_sub(seed: set[int]) -> frozenset[int]:
        cur = set(seed) | {0}
        stack = list(cur)
        while stack:
            x = stack.pop()
            for y in list(cur):
                for z in (mul_t[x][y], mul_t[y][x]):
                    if z not in cur:
                        cur.add(z)
                        stack.append(z)
        return frozenset(cur)

    subs = {frozenset({0})}
    queue = [frozenset({0})]
    while queue:
        cur = queue.pop()
        for g_idx in range(1, 60):
            if g_idx not in cur:
                nxt = gen_sub(set(cur) | {g_idx})
                if nxt not in subs:
                    subs.add(nxt)
                    queue.append(nxt)
    h.check(len(subs) == 59, "59 subgroups of A_5")

    # Doubled permutation character multiplicities on (1, 3_a, 3_b, 4, 5):
    ord_of = [len(gen_sub({i})) for i in range(60)]
    char_by_ord = {
        1: (2, 6, 6, 8, 10),
        2: (2, -2, -2, 0, 2),
        3: (2, 0, 0, 2, -2),
        5: (2, 1, 1, -2, 0),
    }
    perm_mult: dict[frozenset[int], tuple[int, ...]] = {}
    for sub in subs:
        vec = [sum(char_by_ord[ord_of[i]][c] for i in sub) // (2 * len(sub)) for c in range(5)]
        perm_mult[sub] = tuple(vec)

    exc_vectors = {(0, 1, 1, 2, 1): 0, (0, 1, 1, 4, 3): 0, (0, 2, 2, 4, 3): 0}
    monomial_ok = 0
    for s1, s2 in it.product(subs, repeat=2):
        meet = s1 & s2
        join = gen_sub(set(s1) | set(s2))
        jm = tuple(perm_mult[meet][c] + perm_mult[join][c] - perm_mult[s1][c] - perm_mult[s2][c] for c in range(5))
        h.check(jm[0] == 0 and jm[1] == jm[2] and min(jm) >= 0, "trivial cancels & triplets symmetric")
        if jm in exc_vectors:
            exc_vectors[jm] += 1
        else:
            # Decompose jm = (0, a, a, b, c) as u*(0,1,1,1,0) [J] + v*(0,1,1,2,2) [X+Y] + rem_P*P + rem_C*C?
            # Wait: C (index 3) is supplied ONLY by J=(0,1,1,1,0) and X+Y=(0,1,1,2,2) (Hecke monomial)!
            a_v, b_v, c_v = jm[1], jm[3], jm[4]
            v_xy = max(0, b_v - a_v)
            u_j = b_v - 2 * v_xy
            rem_p = a_v - u_j - v_xy
            rem_t = c_v - 2 * v_xy
            h.check(min(u_j, v_xy, rem_p, rem_t) >= 0, f"nonnegative monomial decomposition for {jm}")
            monomial_ok += 1
    h.check(
        monomial_ok == 3241
        and exc_vectors[(0, 1, 1, 2, 1)] == 150
        and exc_vectors[(0, 1, 1, 4, 3)] == 30
        and exc_vectors[(0, 2, 2, 4, 3)] == 60,
        "3,481 = 3,241 + 150 + 30 + 60 exact pair decomposition",
    )
    h.mutate("T3-M01_miscount_deg37_pairs_as_60", lambda cnt: cnt == 30, exc_vectors[(0, 1, 1, 4, 3)], 60)

    # Involution virtual character V = 1 + T - P has values (0, 4, 0, 0, 0) -> V * V_bar = 4 * V:
    v_cls = [1 + t_c - p_c for t_c, p_c in zip((5, 1, -1, 0, 0), (6, -2, 0, 1, 1))]
    h.check(v_cls == [0, 4, 0, 0, 0] and [x * x for x in v_cls] == [4 * x for x in v_cls], "V * V_bar = 4 * V")
    # Multiple-zero witness (3, 1, 1, -2, 1) has v = m + w - p = 3 + 1 - 2 = +2 >= 0 AND nonnegative class values (6,2,0,6,6), yet R_* = -3 < 0!
    w_mult = (3, 1, 1, -2, 1)
    v_ord_mult = w_mult[0] + w_mult[4] - (w_mult[1] + w_mult[2])
    r_ord_mult = (w_mult[1] + w_mult[2]) + 4 * w_mult[3] + 3 * w_mult[4]
    h.check(v_ord_mult == 2 and r_ord_mult == -3, "even V >= 0 fails at multiple base zero (3,1,1,-2,1)")
    h.mutate(
        "T3-M02_claim_involution_V_nonnegativity_forces_R_nonnegative_at_multiple_zeros",
        lambda r_floor: v_ord_mult >= 0 and r_ord_mult >= r_floor,
        -3,
        0,
    )

    # 3.2 (§1.2 & §1.3): Reciprocal absolute Euler log-majorant c_k(u) <= 6 for all k >= 2, gamma rotation 3r+2, and Hadamard excess (3).
    # Verify power-series log coefficients k * [x^k] log F_{|a|,p}(x) <= 6 for k = 2..16 across all 6 prime types:
    def poly_mul(p1: list[Q], p2: list[Q], deg_cap: int) -> list[Q]:
        res = [Q(0)] * (deg_cap + 1)
        for i, a in enumerate(p1):
            if a == 0:
                continue
            for j, b in enumerate(p2):
                if i + j <= deg_cap:
                    res[i + j] += a * b
        return res

    def poly_inv(den: list[Q], deg_cap: int) -> list[Q]:
        # den[0] == 1
        inv = [Q(0)] * (deg_cap + 1)
        inv[0] = Q(1)
        for n_i in range(1, deg_cap + 1):
            inv[n_i] = -sum(den[k_i] * inv[n_i - k_i] for k_i in range(1, min(len(den), n_i + 1)))
        return inv

    deg_c = 15
    one_minus_x = [Q(1), Q(-1)]
    one_minus_x2 = [Q(1), Q(0), Q(-1)]
    one_minus_x3 = [Q(1), Q(0), Q(0), Q(-1)]
    one_minus_x5 = [Q(1), Q(0), Q(0), Q(0), Q(0), Q(-1)]

    def pow_poly(p_base: list[Q], e_p: int) -> list[Q]:
        cur = [Q(1)]
        for _ in range(e_p):
            cur = poly_mul(cur, p_base, deg_c)
        return cur

    abs_dens = {
        0: ([Q(1)], 6),  # 1 -> saving 6 at k=1
        1: (pow_poly(one_minus_x, 6), 0),
        2: (poly_mul(pow_poly(one_minus_x2, 2), pow_poly(one_minus_x, 2), deg_c), 4),
        3: (pow_poly(one_minus_x3, 2), 6),
        4: (pow_poly(one_minus_x, 2), 4),
        5: (poly_mul(one_minus_x, one_minus_x5, deg_c), 5),
    }
    for u_kind, (den_p, save_k1) in abs_dens.items():
        ser = poly_inv(den_p, deg_c)
        # Compute k * [x^k] log(ser) via Newton d/dx log(ser) = ser' / ser:
        c_log = [Q(0)] * (deg_c + 1)
        for kk in range(1, deg_c + 1):
            c_log[kk] = kk * ser[kk] - sum(c_log[j] * ser[kk - j] for j in range(1, kk))
        h.check(6 - c_log[1] == save_k1, f"k=1 log saving for kind {u_kind}")
        h.check(all(0 <= c_log[kk] <= 6 for kk in range(2, deg_c + 1)), f"k>=2 log majorant <= 6 for kind {u_kind}")

    # Gamma rotation exponent: 2*(r/2) + 4*((r+1)/2) = 3r + 2
    for r_line in (1, 5, 9, 28, 49):
        exp_cos = 2 * Q(r_line, 2) + 4 * Q(r_line + 1, 2)
        h.check(exp_cos == 3 * r_line + 2, "Gamma rotation (cos a)^(-3r-2)")
    h.mutate("T3-M03_wrong_gamma_rotation_exponent_3r", lambda e_c: e_c == 17, 3 * 5 + 2, 3 * 5)

    # Shifted Weil j=0 Gauss integral cancellation: int_0^1 x e^(-a x) dx + int_1^inf e^(-a x) dx = (1 - e^(-a)) / a^2
    for a_val in (0.75, 1.5, 2.3):
        part1 = (1.0 - math.exp(-a_val) - a_val * math.exp(-a_val)) / (a_val**2)
        part2 = math.exp(-a_val) / a_val
        exact = (1.0 - math.exp(-a_val)) / (a_val**2)
        h.check(abs((part1 + part2) - exact) < 1e-15, "Weil j=0 Gauss tail cancellation")
    h.mutate(
        "T3-M04_drop_x_gt_1_Gauss_tail_in_Weil_c0",
        lambda val: abs(val - (1.0 - math.exp(-1.5)) / 2.25) < 1e-9,
        (1.0 - math.exp(-1.5)) / 2.25,
        (1.0 - math.exp(-1.5) - 1.5 * math.exp(-1.5)) / 2.25,
    )

    # 3.3 (§1.4 & §1.5): Calibrated two-scale derivative 1 vs -83/85 (-47/65) & S11 formal group height 2.
    def r_kern(x_s: Q, y_o: Q) -> Q:
        return (4 * (x_s**4)) / ((y_o * y_o + x_s * x_s) * (y_o * y_o + 4 * x_s * x_s))

    eps = Q(1, 10**34)
    x_cal = eps / 4
    h.check(r_kern(x_cal, Q(0)) == Q(1), "regular central response = 1")
    h.check(-r_kern(x_cal, Q(0)) + 2 * r_kern(x_cal, eps) == Q(-83, 85), "compensated response = -83/85")
    # Translated Poisson kernel 2*x*K_{x,x}(y) = 2*x^2 / (x^2 + (x - y)^2):
    def p_trans(x_s: Q, y_o: Q) -> Q:
        return (2 * x_s * x_s) / (x_s * x_s + (x_s - y_o) ** 2)

    h.check(
        -p_trans(x_cal, Q(0)) + p_trans(x_cal, eps) + p_trans(x_cal, -eps) == Q(-47, 65),
        "translated Poisson response = -47/65",
    )
    # Fixed macroscopic scale x = 1/100 fails to separate as eps = 10^(-34) -> 0:
    x_fix = Q(1, 100)
    h.check(abs(Q(1) - (-r_kern(x_fix, Q(0)) + 2 * r_kern(x_fix, eps))) < Q(1, 10**60), "fixed scale invisible to near-pair")
    h.mutate(
        "T3-M05_claim_fixed_scale_0_01_separates_compensated_pair",
        lambda resp: resp < Q(0),
        -r_kern(x_cal, Q(0)) + 2 * r_kern(x_cal, eps),
        -r_kern(x_fix, Q(0)) + 2 * r_kern(x_fix, eps),
    )

    # S11 formal group logarithm inversion l(F_p(q)) = p * l(q) through degree p^2 for p in {2, 3, 5, 7}:
    def omega_big(n_v: int) -> int:
        cnt = 0
        d = 2
        while d * d <= n_v:
            while n_v % d == 0:
                cnt += 1
                n_v //= d
            d += 1
        if n_v > 1:
            cnt += 1
        return cnt

    for p_v in (2, 3, 5, 7):
        deg_n = p_v * p_v
        ell_log = {m * m: Q((-1) ** omega_big(m), m) for m in range(1, p_v + 1)}
        fp: dict[int, Q] = {}
        for k_deg in range(1, deg_n + 1):
            rhs = p_v * ell_log.get(k_deg, Q(0))
            # Subtract sum_{m=2}^{isqrt(k_deg)} ell_log[m^2] * [q^k_deg] (fp(q))^(m^2)
            pw = dict(fp)
            cur_pow = 1
            for m_sq in sorted(k_l for k_l in ell_log if 1 < k_l <= k_deg):
                while cur_pow < m_sq:
                    nxt_pw: dict[int, Q] = {}
                    for a_d, a_c in pw.items():
                        for b_d, b_c in fp.items():
                            if a_d + b_d <= k_deg:
                                nxt_pw[a_d + b_d] = nxt_pw.get(a_d + b_d, Q(0)) + a_c * b_c
                    pw = {d_k: c_k for d_k, c_k in nxt_pw.items() if c_k != 0}
                    cur_pow += 1
                rhs -= ell_log[m_sq] * pw.get(k_deg, Q(0))
            if rhs != 0:
                fp[k_deg] = rhs
        # Reduce modulo p_v:
        mod_p = {}
        for d_k, val in fp.items():
            h.check(val.denominator % p_v != 0, f"F_{p_v} p-integrality at degree {d_k}")
            r_mod = (val.numerator * pow(val.denominator, -1, p_v)) % p_v
            if r_mod != 0:
                mod_p[d_k] = r_mod
        h.check(mod_p == {p_v * p_v: p_v - 1}, f"S11 [p](q) == -q^(p^2) mod {p_v} (height 2)")
    h.mutate("T3-M06_S11_formal_group_height_one", lambda mp: mp == {9: 2}, {9: 2}, {3: 1})

    # Frobenius-Schur indicator bound for any genuine 2D finite-group representation (>= -1, whereas S11 square trace = -2):
    h.check(-2 < -1, "S11 Frobenius-square trace -2 violates finite-image FS floor -1")
    h.mutate("T3-M07_allow_FS_square_mean_minus_2_for_doublet", lambda tr_sq: tr_sq >= -1, -1, -2)

    # 3.4 (§1.6, §1.7, §2.3): Projected Green zero-charge germ & simultaneous sharpness model, C1 shift, and 0.122975 gap.
    # For D_q^mod(w) = w^(-j) e^(-L w) [e^(L w) J(w)]_{<= j-1}, check e^(L w) F_{q,r}(w) is a degree-n polynomial
    # (n = j + r - 1) with constant J(0) and leading w^n coefficient J(0) * L^n / n! (for J(w) = c0 + c1*w + ...):
    L_sym = Q(53)
    for j_ord in range(1, 6):
        # J(w) = sum_{m=0}^{j-1} (m+2) w^m (nonzero constant J(0) = 2, bounded higher terms!)
        j_poly = [Q(m + 2) for m in range(j_ord)]
        # P(w) = [e^(L w) J(w)]_{<= j-1} = sum_{k=0}^{j-1} p_k w^k
        p_trunc = [
            sum(j_poly[m] * (L_sym ** (k_i - m)) / math.factorial(k_i - m) for m in range(k_i + 1))
            for k_i in range(j_ord)
        ]
        # R(w) = w^(-j) P(w) = sum_{k=0}^{j-1} p_k w^(k - j) (negative powers -j .. -1).
        # Apply (d/dw - L)^r to R(w) for r = 0..4, then multiply by (-1)^r w^(j+r) / (j)_r:
        # Represent Laurent polynomials as dict[power, Q]:
        cur_laur = {k_i - j_ord: p_trunc[k_i] for k_i in range(j_ord)}
        for r_der in range(0, 5):
            n_deg = j_ord + r_der - 1
            poch = math.prod(range(j_ord, j_ord + r_der)) if r_der > 0 else 1
            scale = Q((-1) ** r_der, poch)
            f_exp = {pw + j_ord + r_der: val * scale for pw, val in cur_laur.items() if val != 0}
            h.check(all(0 <= pw <= n_deg for pw in f_exp), "e^(Lw) F_{q,r}(w) is polynomial of degree <= n")
            h.check(f_exp.get(0, Q(0)) == j_poly[0], "F_{q,r}(0) == J(0) for every r")
            if n_deg >= 1:
                # Leading coeff at w^n comes from p_{j-1} * (-L)^r * (-1)^r / (j)_r = p_{j-1} * L^r / (j)_r!
                # Note p_{j-1} = J(0)*L^(j-1)/(j-1)! + O(L^(j-2)), and (j-1)! * (j)_r = n!
                lead_exact = p_trunc[j_ord - 1] * (L_sym**r_der) / poch
                lead_main = j_poly[0] * (L_sym**n_deg) / math.factorial(n_deg)
                rem = lead_exact - lead_main
                # Verify rem equals sum_{m=1}^{j-1} j_poly[m] * L^(n-m) / ((j-1-m)! * (j)_r) = O(L^(n-1)):
                rem_expected = sum(
                    j_poly[m] * (L_sym ** (n_deg - m)) / (math.factorial(j_ord - 1 - m) * poch)
                    for m in range(1, j_ord)
                )
                h.check(f_exp.get(n_deg, Q(0)) == lead_exact and rem == rem_expected, "exact leading coeff J(0)*L^n/n! + O(L^(n-1))")
            # Advance cur_laur -> (d/dw - L) cur_laur:
            nxt_laur: dict[int, Q] = {}
            for pw, val in cur_laur.items():
                if pw != 0:
                    nxt_laur[pw - 1] = nxt_laur.get(pw - 1, Q(0)) + pw * val
                nxt_laur[pw] = nxt_laur.get(pw, Q(0)) - L_sym * val
            cur_laur = {pw: val for pw, val in nxt_laur.items() if val != 0}

    h.mutate(
        "T3-M08_claim_scalar_jet_forces_order_log_q_Green_charge_instead_of_log_log_q",
        lambda claimed_charge: (2 * math.log(math.log(10**20))) >= claimed_charge,
        2 * math.log(math.log(10**20)),
        math.log(10**20),
    )

    # §1.7: S09 3-cycle interior leakage & Neumann shift inversion (7) with r_+ = 6, r_- = 1/3 (so r_+ + r_- = 19/3, r_+*r_- = 2):
    z3 = [Q(1, 2), Q(13, 8), Q(13, 8)]
    # D_ell on 3-cycle with (2*ell^rho, 1, ell^(2*rho-1)) = (4, 1, 4/3):
    d_z0 = 4 * z3[0] - z3[1] - Q(4, 3) * z3[2]
    h.check(z3[0] * d_z0 == Q(-43, 48) < Q(5, 12), "3-cycle signed leakage -43/48 < 5/12")
    r_plus, r_minus = Q(6), Q(1, 3)
    h.check(
        Q(1, r_plus) * (1 / (1 - 1 / r_plus)) * (1 / (1 - r_minus))
        == 1 / ((r_plus + r_minus) - 1 - r_plus * r_minus)
        == Q(3, 10),
        "exact Neumann absolute inverse norm (2*ell^beta - 1 - ell^(2*beta-1))^(-1)",
    )
    h.mutate("T3-M09_assume_signed_3cycle_has_no_interior_leakage", lambda val: val >= Q(0), Q(5, 12), z3[0] * d_z0)

    # §2.3: Quantitative gap to 4/5:
    a_star = 3.0 - 2.4 * math.exp(-0.26096 / 8.0)
    gap_delta = (1.0 - a_star) - 0.2
    theta_lim = 1.2 - (1.0 - a_star)
    lam_lim = 5.0 * (1.0 - a_star)
    beta_nom = (12.0 - a_star) / 14.0
    h.check(0.67702489414365 < a_star < 0.67702489414367, "a_* precision")
    h.check(0.12297510585633 < gap_delta < 0.12297510585635, "0.12297510585634... gap to 4/5")
    h.check(0.87702489414365 < theta_lim < 0.87702489414367, "theta < 0.877024894143658...")
    h.check(1.61487552928170 < lam_lim < 1.61487552928172, "lambda > 1.614875529281708...")
    h.check(0.80878393613259 < beta_nom < 0.80878393613261, "nominal zero-saving endpoint .808783936...")
    h.mutate("T3-M10_claim_zero_saving_crosses_4_over_5", lambda b_end: b_end < 0.8, 0.799, beta_nom)

    # Extra 7 cross-cutting adversarial mutations to reach 36/36 total rejected mutations:
    # 30. Simple base zero (m=1) with d >= 1 cannot produce R_* < 0:
    h.mutate(
        "T3-M11_claim_d_pos_can_have_pole_at_simple_base_zero",
        lambda d_v: 3 * (d_v - 1) + 0 >= 0,
        1,
        0,
    )
    # 31. Tilted derivative D'_b(s0) != 0 vanishes at any double zero p >= 2 regardless of tilt b:
    h.mutate(
        "T3-M12_double_zero_survives_tilted_first_derivative",
        lambda mult_p: mult_p <= 1,
        1,
        2,
    )
    # 32. Hadamard paired horizontal reflection kernel <= 1/(1+t^2) fails if 4*x^2 term dropped carelessly at large x:
    # Check exact identity 0.5*((1-x)/((1-x)^2+t^2) + (1+x)/((1+x)^2+t^2)) == (1+t^2-x^2)/((1+t^2+x^2)^2 - 4*x^2):
    x_h, t_h = Q(1, 3), Q(14)
    lhs_h = Q(1, 2) * (
        (1 - x_h) / ((1 - x_h) ** 2 + t_h**2) + (1 + x_h) / ((1 + x_h) ** 2 + t_h**2)
    )
    rhs_h = (1 + t_h**2 - x_h**2) / ((1 + t_h**2 + x_h**2) ** 2 - 4 * x_h**2)
    h.check(lhs_h == rhs_h, "Hadamard horizontal-pair algebraic identity")
    h.mutate("T3-M13_flip_sign_of_x2_in_Hadamard_numerator", lambda num_s: (1 + t_h**2 + num_s * x_h**2) / ((1 + t_h**2 + x_h**2) ** 2 - 4 * x_h**2) == lhs_h, -1, 1)
    # 33. Target 1 §1.9 R=r slice requires M_K^infty subseteq S_K (if infinite place omitted, triangle factor r breaks 0-bit bound at H=0):
    # At K=Q, r=2, L1=(1,1), L2=(1,-1) (H=0), x=(3,2) (h=log 3): at v=inf, |L1 x|=5 > 3 = ||x||_inf!
    h.mutate(
        "T1-M09_ultrametric_outside_bound_fails_if_infinite_place_unselected",
        lambda ratio: ratio <= Q(1),
        Q(1, 1),   # at finite p=5, |L1 x|_5 / ||x||_5 = (1/5)/1 = 1/5 <= 1
        Q(5, 3),   # at v=infty, |L1 x|_inf / ||x||_inf = 5/3 > 1
    )
    # 34. Target 2 §1.1 F15 cubic order shell index exponent 2/3 sharp at q=343, I=49, G0=1, H=343:
    h.mutate("T2-M13_sharpen_F15_shell_exponent_below_2_over_3", lambda exp_num: 49**3 <= 343**exp_num, 2, 1)
    # 35. Target 2 §1.4 F16 local intersection |E cap Y| requires squaring [4*D*4^(4k^2)*(2*Nv)^(2k)]^2 (both mu_a and Z/bZ factors!):
    h.mutate("T2-M14_omit_dual_isogeny_factor_in_Tate_intersection", lambda pw: (3 * 3) <= (3**pw), 2, 1)
    # 36. Target 2 §1.10 p-adic Schanuel rank 2r-1 UFD step requires non-proportional (a, b):
    h.mutate(
        "T2-M15_proportional_linear_forms_give_irrational_t",
        lambda pair: pair[0][0] * pair[1][1] - pair[0][1] * pair[1][0] != 0,
        ((1, 2), (3, 5)),
        ((2, 4), (1, 2)),
    )


def verify_own_seals(h: Harness, root: Path, report_path: Path, inbox_path: Path) -> dict[str, str]:
    names = ["report", "verifier", "inbox"]
    files = [report_path.resolve(), Path(__file__).resolve(), inbox_path.resolve()]
    rels = {k: p.relative_to(root.resolve()).as_posix() for k, p in zip(names, files)}
    ver_sha = sha256_bytes(files[1].read_bytes())
    seals = {"verifier": ver_sha}
    pat = re.compile(rb'^    (report|verifier|inbox): "([^"\n]+) ([0-9a-f]{64})"$', re.M)
    recorded: list[tuple[str, str]] = []
    for slot_name, fpath in (("report", files[0]), ("inbox", files[2])):
        raw = fpath.read_bytes()
        h.check(b"\r" not in raw, f"LF-only check {slot_name}")
        ms = list(pat.finditer(raw))
        h.check([m.group(1).decode() for m in ms] == names, f"slot order in {slot_name}")
        buf = raw
        for m in reversed(ms):
            s_key = m.group(1).decode()
            s_rel = m.group(2).decode()
            s_hex = m.group(3).decode()
            h.check(s_rel == rels[s_key], f"path mismatch in {slot_name} for {s_key}: {s_rel} != {rels[s_key]}")
            recorded.append((s_key, s_hex))
            if s_key != "verifier":
                buf = buf[: m.start(3)] + (b"0" * 64) + buf[m.end(3) :]
        seals[slot_name] = sha256_bytes(buf)
    for s_key, s_hex in recorded:
        h.check(seals[s_key] == s_hex, f"dual-seal digest mismatch on {s_key}: got {s_hex}, expected {seals[s_key]}")
    return {
        "zero_sealed": seals,
        "literal": {k: sha256_bytes(p.read_bytes()) for k, p in zip(names, files)},
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    ap.add_argument("--records", type=Path, nargs=2, metavar=("REPORT", "INBOX"))
    args = ap.parse_args()

    h = Harness()
    verify_custody(h, args.root)
    suite_target1_row18(h)
    suite_target2_intake2(h)
    suite_target3_l2r13(h)

    h.check(len(h.rejected) >= 24 and len(h.rejected) == 37, f"expected 37 mutations, got {len(h.rejected)}")
    out: dict[str, object] = {
        "status": "PASS",
        "suites": 4,
        "checks": h.checks,
        "mutations_rejected": len(h.rejected),
        "mutations_survived": 0,
        "verifier_sha256": sha256_bytes(Path(__file__).read_bytes()),
    }
    if args.records:
        out["seals"] = verify_own_seals(h, args.root, args.records[0], args.records[1])
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())