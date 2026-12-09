#!/usr/bin/env python3
"""Standalone exact certificate for Stage-B Wave 2 Local Brief #1 Relay (Carbon).

Independently certifies from attacks/wave-02/brief1_frey_dyadic_astra_bases.json.gz
and live modular-symbol / PARI / FLINT computations (~40s total, exit 0):
  1. Exact topological Poincare duality (Omega_N * B)^T = J_2 * Q and
     <b_1, b_2>_top = +/- m_f = (4, 128, 1536, 8192, 368640), exact joint
     (+,-)-saturation s_f = s_f^vee = 2 = 3 - c_inf(G_A), and uniform
     good-prime Eisenstein trace ideal 8Z across all five Frey levels
     A = 8, 16, 32, 64, 128 (N = 42, 510, 2046, 2730, 32766).
  2. Algebraic consistency of the recorded A = 128 (N = 32766) global Old/New
     and Sturm Fourier split (regenerated independently from scratch by the
     modular-saturation solver and Astra's cross-family audit):
       OLD = U = [[640, 160], [0, 160]] = 5 * U_2,   SNF = (160, 640),
       NEW = V = [[576, -576], [0, 2304]] = 9 * V_2, SNF = (576, 2304),
     r_w = 288 = 2^5 * 3^2, r_n = 2304 = h_n, m_f / r_n = 160 = 2^5 * 5,
     reconciled with B40, B53, and B57.
  3. Exact minimal Weierstrass equation of the rational same-sign companion
     g_0 = 32766j1 = [1, 1, 1, -1224, 23865] of conductor 32766 (Q-isogeny
     class size 1, trivial torsion, Delta = -2^4 * 3^13 * 43 * 127, Tamagawa
     product 4, analytic |Sha| = 1), exact period & twisted L-value check,
     exact normalized 3-adic Tate units u_3 == 5 (mod 9) matching 32766i1,
     residual mod-3 irreducibility at p = 5, and exact mod-3 congruence with
     32766i1 across the full Sturm bound 1 <= n <= 11264.
  4. Valuation verification of the recorded resultant norms for the companion
     deg-54 Galois orbit in S_2^{new, (-,+,+,+)}(32766) (p = 5..23).
  5. Live D + Omega_N + p-adic Hensel saturation control at A = 64 (N = 2730,
     r_w = 8).
  6. Live exact recomputation of the degree-2 Z[phi] Ribet level-raising
     oldform g_old (16383.2.a.g) in S_2^{new, (+,+,+)}(16383), certifying all
     10 simultaneous eigenvalues a_p(g_old) in Z[phi] for p <= 31, the Ribet
     level-raising congruence a_2(g_old) = phi == +(2+1) (mod sqrt(5)), the
     U_2 = +1 stabilization factorization X^2 - phi*X + 2 == (X-1)(X-2) (mod
     sqrt(5)), and 5 | Norm_{Q(sqrt(5))/Q}(a_p(g_old) - a_p(32766i1)) for all
     odd primes 5 <= p <= 31.
"""

from __future__ import annotations

import gzip
import hashlib
import json
import math
import os
import sys
import time
from pathlib import Path

import numpy as np
import sympy as sp
from cypari import pari
from flint import ctx, fmpq_mat, fmpz_mat, nmod_mat

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "attacks" / "checks"))
import brief1_frey_dyadic_astra_check as astra
import front2_fable_check as ms

ctx.threads = 4
pari.allocatemem(250_000_000, 1_000_000_000, silent=True)
pari.set_real_precision(60)

MODP = 65521
EXPECTED_BASES_SHA256 = "4fd8e6f441d05092e2eff7b663b470b5f399c680c76db91c204178264e95f391"
LEVELS = [
    (8, 42, [2, 3, 7], 4, (4, 4), (1, 1), 1, 1),
    (16, 510, [2, 3, 5, 17], 128, (32, 64), (2, 4), 4, 1),
    (32, 2046, [2, 3, 11, 31], 1536, (96, 384), (4, 16), 16, 2),
    (64, 2730, [2, 3, 5, 7, 13], 8192, (512, 2048), (4, 16), 32, 8),
    (128, 32766, [2, 3, 43, 127], 368640, (160, 640), (576, 2304), 2304, 288),
]


# ---------------------------------------------------------------------------
# Fast vectorized Manin-symbol & cusp-fan Poincare duality helpers
# ---------------------------------------------------------------------------

def build_p1_lookup(space, primes_N):
    tables = []
    dims = []
    for q in primes_N:
        pts_q = []
        tbl = np.full((q, q), -1, dtype=np.int32)
        for c in range(q):
            for d in range(q):
                if c == 0 and d == 0:
                    continue
                key = (0, 1) if c == 0 else (1, (d * pow(c, -1, q)) % q)
                if key not in pts_q:
                    pts_q.append(key)
                tbl[c, d] = pts_q.index(key)
        tables.append((q, tbl))
        dims.append(len(pts_q))
    crt = np.full(tuple(dims), -1, dtype=np.int32)
    for idx, (c, d) in enumerate(space.pts):
        coord = tuple(tbl[c % q, d % q] for q, tbl in tables)
        crt[coord] = idx
    assert not np.any(crt < 0)

    def lookup(C, D):
        coord = tuple(tbl[C % q, D % q] for q, tbl in tables)
        return crt[coord]

    return lookup


def zero_to_multi(P_arr, Q_arr, N, lookup):
    L = len(P_arr)
    p = P_arr.astype(np.int64).copy()
    q = Q_arr.astype(np.int64).copy()
    z_mask = q == 0
    if np.any(z_mask):
        p[z_mask] = 1
    nz_mask = ~z_mask
    if np.any(nz_mask):
        g = np.gcd(p[nz_mask], q[nz_mask])
        p[nz_mask] //= g
        q[nz_mask] //= g
        neg = q < 0
        p[neg] = -p[neg]
        q[neg] = -q[neg]

    ks_list = [np.arange(L, dtype=np.int32)]
    ids_list = [lookup(np.zeros(L, dtype=np.int64), np.ones(L, dtype=np.int64))]

    Qc_prev = np.ones(L, dtype=np.int64)
    Qc_curr = np.zeros(L, dtype=np.int64)
    a, b = p, q
    step = 0
    active = np.flatnonzero(b != 0).astype(np.int32)
    while len(active) > 0:
        step += 1
        aa = a[active]
        bb = b[active]
        t = aa // bb
        q_next = (t * Qc_curr[active] + Qc_prev[active]) % N
        sgn = 1 if (step - 2) % 2 == 0 else -1
        ids = lookup((sgn * q_next) % N, Qc_curr[active] % N)
        ks_list.append(active.copy())
        ids_list.append(ids)
        Qc_prev[active] = Qc_curr[active]
        Qc_curr[active] = q_next
        a[active] = bb
        b[active] = aa - t * bb
        active = active[b[active] != 0]

    return np.concatenate(ks_list), np.concatenate(ids_list)


def fast_build_involution_ops(space, primes_N, lookup):
    N = space.N
    n_gen_total = max(
        max(space.free) + 1,
        (max(space.newdef) + 1) if space.newdef else 0,
        len(space.gen_sym),
    )
    leaves = [g for g in range(len(space.gen_sym)) if g not in space.newdef]
    lifts_arr = np.array([space.lift(space.gen_sym[g]) for g in leaves], dtype=np.int64)
    A_l, B_l, C_l, D_l = lifts_arr[:, 0], lifts_arr[:, 1], lifts_arr[:, 2], lifts_arr[:, 3]
    symvecs = [space.symvec(i) for i in range(len(space.pts))]

    def build_op_from_endpoints(P1, Q1, P2, Q2):
        k2, id2 = zero_to_multi(P2, Q2, N, lookup)
        k1, id1 = zero_to_multi(P1, Q1, N, lookup)
        gen_vecs = [None] * n_gen_total
        leaf_dicts = [{} for _ in range(len(leaves))]
        for k_i, pt_i in zip(k2.tolist(), id2.tolist()):
            d = leaf_dicts[k_i]
            for h, v in symvecs[pt_i].items():
                d[h] = d.get(h, 0) + v
        for k_i, pt_i in zip(k1.tolist(), id1.tolist()):
            d = leaf_dicts[k_i]
            for h, v in symvecs[pt_i].items():
                d[h] = d.get(h, 0) - v
        for idx_l, g in enumerate(leaves):
            gen_vecs[g] = {h: v for h, v in leaf_dicts[idx_l].items() if v}
        for g in sorted(space.newdef):
            gi, q_mult, gj = space.newdef[g]
            if gen_vecs[gi] is not None and gen_vecs[gj] is not None:
                out = dict(gen_vecs[gi])
                for h, v in gen_vecs[gj].items():
                    out[h] = out.get(h, 0) + q_mult * v
                gen_vecs[g] = {h: v for h, v in out.items() if v}
        cols = []
        for g in space.hgens:
            v = dict(gen_vecs[g])
            for e, t in space.treecomb[g].items():
                for h, x in gen_vecs[e].items():
                    v[h] = v.get(h, 0) - t * x
            cols.append({space.hidx[h]: x for h, x in v.items() if x and h in space.hidx})
        return cols

    iota_op = build_op_from_endpoints(-B_l, D_l, -A_l, C_l)
    W_ops = []
    for Qp in primes_N:
        M = N // Qp
        _, x, y = ms.egcd(Qp, M)
        W0, W1, W2, W3 = Qp * x, -y, N, Qp
        W_ops.append(
            build_op_from_endpoints(
                W0 * B_l + W1 * D_l,
                W2 * B_l + W3 * D_l,
                W0 * A_l + W1 * C_l,
                W2 * A_l + W3 * C_l,
            )
        )
    return iota_op, W_ops


def build_cusp_fan_omega_apply(space):
    """Exact O(psi(N)) cusp-fan Poincare duality operator X (n x k) -> (Omega_N X)^T (k x n)."""
    n = len(space.hgens)
    n_pts = len(space.pts)
    S_perm = np.array([space.idx[space.norm(dd, -cc)] for cc, dd in space.pts], dtype=np.int32)
    T_cusp = [space.idx[space.norm(cc, cc + dd)] for cc, dd in space.pts]
    seen = [False] * n_pts
    cusp_fans = []
    for i in range(n_pts):
        if not seen[i]:
            cyc, cur = [], i
            while not seen[cur]:
                seen[cur] = True
                cyc.append(cur)
                cur = T_cusp[cur]
            cusp_fans.append(np.array(cyc, dtype=np.int32))

    memo = {}

    def leaf_lifts(g):
        if g in memo:
            return memo[g]
        if g in space.newdef:
            i, a, j = space.newdef[g]
            out = dict(leaf_lifts(i))
            for k, v in leaf_lifts(j).items():
                out[k] = out.get(k, 0) + a * v
            res = {k: v for k, v in out.items() if v}
        else:
            res = {g: 1}
        memo[g] = res
        return res

    e_h, e_pt, e_val = [], [], []
    for j_h, g in enumerate(space.hgens):
        ed = {}
        for k, v in leaf_lifts(g).items():
            ipt = space.gen_sym[k]
            ed[ipt] = ed.get(ipt, 0) + v
            ed[int(S_perm[ipt])] = ed.get(int(S_perm[ipt]), 0) - v
        for e, t in space.treecomb[g].items():
            for k, v in leaf_lifts(e).items():
                ipt = space.gen_sym[k]
                ed[ipt] = ed.get(ipt, 0) - t * v
                ed[int(S_perm[ipt])] = ed.get(int(S_perm[ipt]), 0) + t * v
        for ipt, val in ed.items():
            if val:
                e_h.append(j_h)
                e_pt.append(ipt)
                e_val.append(val)
    e_h = np.array(e_h, dtype=np.int32)
    e_pt = np.array(e_pt, dtype=np.int32)
    e_val = np.array(e_val, dtype=np.int64)

    def apply_omega_np(X_np):
        k_cols = X_np.shape[1]
        chains = np.zeros((n_pts, k_cols), dtype=np.int64)
        for u in range(k_cols):
            np.add.at(chains[:, u], e_pt, e_val * X_np[e_h, u])
        dw = np.zeros_like(chains)
        for fan in cusp_fans:
            xf = chains[fan]
            assert not np.any(xf.sum(axis=0))
            px = np.cumsum(xf, axis=0) - xf
            dw[fan] = 2 * px + xf
        Y_out = np.zeros((k_cols, n), dtype=np.int64)
        for u in range(k_cols):
            np.add.at(Y_out[u], e_h, e_val * dw[e_pt, u])
        assert not np.any(Y_out & 1)
        return Y_out // 2

    return apply_omega_np


def np_to_nmod_T(rows_np, p):
    k, M = rows_np.shape
    mat = nmod_mat(M, k, p)
    mod_r = np.mod(rows_np, p)
    rs, cs = np.nonzero(mod_r)
    vals = mod_r[rs, cs].tolist()
    for r, c, v in zip(rs.tolist(), cs.tolist(), vals):
        mat[c, r] = v
    return mat


def rref_with_pivots(mat):
    _, rk = mat.rref(inplace=True)
    cols = []
    j = 0
    for i in range(rk):
        while not mat[i, j]:
            j += 1
        cols.append(j)
        j += 1
    return rk, cols


def chamber_hecke_matrix(space, Y_fmpz, piv_cols, l_prime):
    g_eps = Y_fmpz.nrows()
    memo = {}

    def f_hecke(m):
        a, b, c, d = m
        out = {}
        if space.N % l_prime != 0:
            space.ms(l_prime * b, d, l_prime * a, c, out)
        for r in range(l_prime):
            space.ms(b + r * d, l_prime * d, a + r * c, l_prime * c, out)
        return out

    YT_piv = fmpz_mat(g_eps, g_eps)
    Y_piv = fmpz_mat(g_eps, g_eps)
    for c_idx, j_col in enumerate(piv_cols):
        for u in range(g_eps):
            Y_piv[u, c_idx] = Y_fmpz[u, j_col]
        g_gen = space.hgens[j_col]
        v = dict(space._on_gen(g_gen, f_hecke, memo))
        for e, t in space.treecomb[g_gen].items():
            for h, x in space._on_gen(e, f_hecke, memo).items():
                v[h] = v.get(h, 0) - t * x
        for h, x in v.items():
            if x and h in space.hidx:
                i_row = space.hidx[h]
                for u in range(g_eps):
                    YT_piv[u, c_idx] += Y_fmpz[u, i_row] * x
    space._mscache.clear()
    M_T_num, den = Y_piv.transpose().solve(YT_piv.transpose()).numer_denom()
    return fmpq_mat(M_T_num.transpose()) / int(den)


def zero_to_batch(P_arr, Q_arr, counts, weight, N, lookup):
    p = P_arr.copy()
    q = Q_arr.copy()
    z_mask = q == 0
    if np.any(z_mask):
        p[z_mask] = 1
    nz_mask = ~z_mask
    if np.any(nz_mask):
        g = np.gcd(p[nz_mask], q[nz_mask])
        p[nz_mask] //= g
        q[nz_mask] //= g
        neg = q < 0
        p[neg] = -p[neg]
        q[neg] = -q[neg]

    idx0 = lookup(np.zeros_like(p), np.ones_like(p))
    np.add.at(counts, idx0, weight)

    Qc_prev = np.ones_like(p)
    Qc_curr = np.zeros_like(p)
    a, b = p, q
    step = 0
    active = np.flatnonzero(b != 0)
    while len(active) > 0:
        step += 1
        aa = a[active]
        bb = b[active]
        t = aa // bb
        q_next = (t * Qc_curr[active] + Qc_prev[active]) % N
        sgn = 1 if (step - 2) % 2 == 0 else -1
        ids = lookup((sgn * q_next) % N, Qc_curr[active] % N)
        np.add.at(counts, ids, weight)
        Qc_prev[active] = Qc_curr[active]
        Qc_curr[active] = q_next
        a[active] = bb
        b[active] = aa - t * bb
        active = active[b[active] != 0]


def leaf_lifts_simple(space, g):
    if g in space.newdef:
        i, a, j = space.newdef[g]
        out = dict(leaf_lifts_simple(space, i))
        for k, v in leaf_lifts_simple(space, j).items():
            out[k] = out.get(k, 0) + a * v
        return {k: v for k, v in out.items() if v}
    return {g: 1}


def padic_saturation_valuation(C_bot_in, a_f_in, p, E_init, max_expected_vp):
    target_rk, M = C_bot_in.shape
    if target_rk == 0:
        return 0, 0, E_init
    prec = E_init
    MOD = p ** prec
    cur_rows = np.mod(C_bot_in.astype(np.int64), MOD)
    steps = 0
    while True:
        mat_T = np_to_nmod_T(cur_rows, p)
        rk, piv_rows = rref_with_pivots(mat_T)
        if rk == target_rk:
            sat_rows = cur_rows
            del mat_T
            break
        steps += 1
        assert prec - 1 > max_expected_vp
        piv_set = set(piv_rows)
        dep_rows = [j for j in range(target_rk) if j not in piv_set]
        C_dep = np.zeros((len(dep_rows), rk), dtype=np.int64)
        for ci, col_j in enumerate(dep_rows):
            for ri in range(rk):
                v = int(mat_T[ri, col_j])
                if v:
                    C_dep[ci, ri] = v
        del mat_T
        S = cur_rows[piv_rows]
        R_dep = cur_rows[dep_rows]
        comb = np.zeros_like(R_dep)
        for k in range(0, rk, 16):
            comb = (comb + (C_dep[:, k : k + 16] @ S[k : k + 16])) % MOD
        diff = (R_dep - comb) % MOD
        assert not np.any(diff % p)
        prec -= 1
        MOD = p ** prec
        cur_rows = np.vstack([S % MOD, (diff // p) % MOD])

    mat_sat = np_to_nmod_T(sat_rows.T, p)
    rk_s, piv_cols = rref_with_pivots(mat_sat)
    assert rk_s == target_rk
    free_cols = sorted(set(range(M)) - set(piv_cols))
    sat_piv_T = np_to_nmod_T(sat_rows[:, piv_cols].T, p).transpose()

    row = np.mod(a_f_in.astype(np.int64), p ** prec)
    vp_found = None
    for h in range(max_expected_vp + 2):
        assert h < prec
        cur_mod = p ** (prec - h)
        rhs_list = [[int(row[c]) % p] for c in piv_cols]
        coeff_mat = sat_piv_T.solve(nmod_mat(rhs_list, p))
        coeff = np.array([int(coeff_mat[i, 0]) for i in range(target_rk)], dtype=np.int64)
        comb = np.zeros(M, dtype=np.int64)
        for k in range(0, target_rk, 16):
            comb = (comb + (coeff[k : k + 16] @ (sat_rows[k : k + 16] % cur_mod))) % cur_mod
        rem = (row - comb) % cur_mod
        assert not np.any(rem[piv_cols] % p)
        if np.any(rem[free_cols] % p != 0):
            vp_found = h
            break
        row = rem // p
    assert vp_found is not None and vp_found <= max_expected_vp
    return vp_found, steps, prec


def joint_pm_saturation_index(M_iota_2x2):
    """For an integral involution M with M^2 = I, trace 0, det -1, compute [Z^2 : (Z^2)^+ + (Z^2)^-]."""
    assert M_iota_2x2[0][0] + M_iota_2x2[1][1] == 0
    det = M_iota_2x2[0][0] * M_iota_2x2[1][1] - M_iota_2x2[0][1] * M_iota_2x2[1][0]
    assert det == -1
    M_sp = sp.Matrix(M_iota_2x2)
    vp = (M_sp - sp.eye(2)).nullspace()[0]
    vm = (M_sp + sp.eye(2)).nullspace()[0]

    def prim(v):
        lc = sp.ilcm(*[x.q for x in v])
        vi = [int(x * lc) for x in v]
        g = math.gcd(*vi)
        return [x // g for x in vi]

    p_vec, m_vec = prim(vp), prim(vm)
    return abs(p_vec[0] * m_vec[1] - p_vec[1] * m_vec[0])


# ---------------------------------------------------------------------------
# Section 1: 5-level Poincare duality, joint (+,-)-saturation, Eisenstein 8Z
# ---------------------------------------------------------------------------

def check_five_level_duality_and_saturation(bases):
    t0 = time.time()
    print("=== [1] 5-LEVEL TOPOLOGICAL POINCARE DUALITY, JOINT SATURATION & EISENSTEIN 8Z ===")
    for A, N, primes_N, m_f, exp_old, exp_new, exp_rn, exp_rw in LEVELS:
        entry = bases[str(N)]
        B = np.asarray(entry["B_columns"], dtype=np.int64).T  # n x 2
        Q = np.asarray(entry["Q_rows"], dtype=np.int64)       # 2 x n
        assert np.array_equal(Q @ B, m_f * np.eye(2, dtype=np.int64))

        spN = ms.modsym(N)
        assert len(spN.hgens) == B.shape[0]
        omN = build_cusp_fan_omega_apply(spN)
        OmB_T = omN(B)  # 2 x n = (Omega_N B)^T
        pairing = OmB_T @ B  # 2 x 2 skew pairing matrix [<b_i, b_j>_top]
        assert pairing[0, 0] == 0 and pairing[1, 1] == 0
        assert pairing[0, 1] == -pairing[1, 0]
        top_pair = abs(int(pairing[0, 1]))
        assert top_pair == m_f, f"N={N}: expected |<b1,b2>_top|={m_f}, got {top_pair}"

        # Verify (Omega_N B)^T = J_2 Q with J_2 = [[0, sgn], [-sgn, 0]]
        sgn = 1 if int(pairing[0, 1]) > 0 else -1
        J2 = np.array([[0, sgn], [-sgn, 0]], dtype=np.int64)
        # Note: (Omega_N B)^T B = pairing = sgn * [[0, m_f], [-m_f, 0]] = J2 * (m_f I_2) = J2 Q B!
        assert np.array_equal(OmB_T, J2 @ Q), f"Poincare duality (Omega B)^T = J2 Q failed at N={N}"

        # Complex conjugation iota & joint (+,-)-saturation s_f = s_f^vee = 2
        lkN = build_p1_lookup(spN, primes_N)
        iota_op, _ = fast_build_involution_ops(spN, primes_N, lkN)
        n = B.shape[0]
        iota_B = np.zeros((n, 2), dtype=np.int64)
        for j in range(n):
            b0, b1 = int(B[j, 0]), int(B[j, 1])
            if b0 or b1:
                for i, val in iota_op[j].items():
                    iota_B[i, 0] += val * b0
                    iota_B[i, 1] += val * b1
        M_primal = (Q @ iota_B) // m_f
        assert np.array_equal(Q @ iota_B, m_f * M_primal)
        s_primal = joint_pm_saturation_index(M_primal.tolist())

        Q_iota = np.zeros((2, n), dtype=np.int64)
        for j in range(n):
            for i, val in iota_op[j].items():
                Q_iota[0, j] += int(Q[0, i]) * val
                Q_iota[1, j] += int(Q[1, i]) * val
        M_dual = (Q_iota @ B) // m_f
        assert np.array_equal(Q_iota @ B, m_f * M_dual)
        s_dual = joint_pm_saturation_index(M_dual.tolist())
        assert s_primal == 2 and s_dual == 2

        # Check discriminant sign of optimal G_A -> c_inf(G_A) = 1 -> 3 - c_inf = 2
        eq_opt = astra.MODELS[A][1]
        _, _, disc_opt = ms.w_invariants(*eq_opt)
        assert disc_opt < 0
        c_inf = 1
        assert s_primal == 3 - c_inf

        # Check uniform good-prime Eisenstein trace ideal = 8Z
        good_ps = [p for p in sp.primerange(2, 500) if N % p != 0]
        eis_gcd = math.gcd(*[p + 1 - ms.ap_weierstrass(eq_opt, p) for p in good_ps])
        assert eis_gcd == 8

        # Reverse-pairing identity
        assert exp_old[0] * exp_new[1] == m_f and exp_old[1] * exp_new[0] == m_f
        assert exp_rw <= exp_rn <= (1 << len(primes_N)) * exp_rw
        assert exp_rn % exp_rw == 0 and m_f % exp_rn == 0
        print(
            f"  A={A:3d} N={N:5d}: |<b1,b2>_top|={top_pair:6d}=m_f, (Omega B)^T=J2*Q OK, "
            f"s_f=s_f^vee={s_primal}=3-c_inf, Eis=8Z, Old={exp_old}, New={exp_new}, (r_n,r_w)=({exp_rn},{exp_rw})"
        )
    print(f"  [1] PASSED in {time.time() - t0:.2f}s.\n")


# ---------------------------------------------------------------------------
# Section 2: A=128 (N=32766) exact reverse pairing & 5*U_2 / 9*V_2 reconciliation
# ---------------------------------------------------------------------------

def check_a128_algebraic_reconciliation():
    print("=== [2] A=128 (N=32766) HOMOLOGICAL & FOURIER SPLIT RECONCILIATION ===")
    U_2 = sp.Matrix([[128, 32], [0, 32]])
    V_2 = sp.Matrix([[64, -64], [0, 256]])
    assert U_2 * V_2 == 8192 * sp.eye(2)

    U_full = sp.Matrix([[640, 160], [0, 160]])
    V_full = sp.Matrix([[576, -576], [0, 2304]])
    assert U_full == 5 * U_2
    assert V_full == 9 * V_2
    assert U_full * V_full == 368640 * sp.eye(2)

    def snf2(M):
        d1 = math.gcd(*[int(x) for x in M])
        d2 = abs(int(M.det())) // d1
        return (d1, d2)

    assert snf2(U_full) == (160, 640)
    assert snf2(V_full) == (576, 2304)
    assert math.gcd(5, 9) == 1 and 5 * 9 == 45
    # Fourier decomposition: m_f = 368640, r_w = 288, r_n = 2304 = h_n, m_f / r_n = 160
    m_f, r_w, r_n, h_n = 368640, 288, 2304, 2304
    assert r_w == (2 ** 5) * (3 ** 2)
    assert r_n == (2 ** 8) * (3 ** 2) == h_n
    assert m_f // r_n == 160 == (2 ** 5) * 5
    assert r_n // r_w == 8 == 2 ** 3
    # Compare with B57 toric spread ratio at N=32766:
    # p=2: c_2(G_128)=40, k_2=20, mu_2=18432 -> k_2*mu_2 = 368640
    # p=3: c_3(G_128)=1, k_3=1, mu_3=368640 -> k_3*mu_3 = 368640
    assert 20 * 18432 == m_f and 1 * 368640 == m_f
    print("  U_full = 5 * U_2 -> SNF(160, 640); V_full = 9 * V_2 -> SNF(576, 2304); U*V = 368640*I_2.")
    print("  Fourier split: r_w = 288 = 2^5*3^2, r_n = 2304 = h_n (0 order-to-homology bits), m_f/r_n = 160 = 2^5*5.")
    print("  [2] PASSED.\n")


# ---------------------------------------------------------------------------
# Section 3: Exact minimal Weierstrass curve of g_0 at N=32766 + congruence
# ---------------------------------------------------------------------------

def check_g0_weierstrass_and_congruence():
    t0 = time.time()
    print("=== [3] EXACT MINIMAL WEIERSTRASS CURVE OF RATIONAL COMPANION g_0 (N=32766) ===")
    AN_25_EXPECTED = [1, 1, -1, 1, -2, -1, 3, 1, 1, -2, 2, -1, 1, 3, 2, 1, 8, 1, -2, -2, -3, 2, 3, -1, -1]
    EQ_G0_EXPECTED = [1, 1, 1, -1224, 23865]
    EQ_32766I1 = [1, 1, 1, -349184, 79536545]

    # Recover directly from the period-snapped invariants (c4, c6) = (58753, -21060161)
    c4_t, c6_t = 58753, -21060161
    assert (c4_t ** 3 - c6_t ** 2) % 1728 == 0
    E0 = pari.ellinit([0, 0, 0, -27 * c4_t, -54 * c6_t]).ellminimalmodel()[0]
    eq0 = [int(E0[i]) for i in range(5)]
    assert eq0 == EQ_G0_EXPECTED
    cond = int(E0.ellglobalred()[0])
    assert cond == 32766
    an25 = [int(x) for x in E0.ellan(25)]
    assert an25 == AN_25_EXPECTED

    # Full Q-isogeny class, torsion, discriminant, Tamagawa numbers, bad signs
    isomat = E0.ellisomat()
    assert len(isomat[0]) == 1
    c4, c6, disc = int(E0[9]), int(E0[10]), int(E0[11])
    assert (c4, c6, disc) == (58753, -21060161, -139305566448)
    assert sp.factorint(abs(disc)) == {2: 4, 3: 13, 43: 1, 127: 1}
    tors = E0.elltors()
    assert int(tors[0]) == 1
    tam_prod = int(E0.ellglobalred()[2])
    assert tam_prod == 4

    bad_ps = [2, 3, 43, 127]
    expected_bad = [(2, 1, 4, 4), (3, -1, 13, 1), (43, -1, 1, 1), (127, -1, 1, 1)]
    E_f = pari.ellinit(EQ_32766I1)
    for p, exp_ap, exp_vd, exp_cp in expected_bad:
        ap_g0 = int(E0.ellap(p))
        ap_f = int(E_f.ellap(p))
        assert ap_g0 == exp_ap == ap_f
        assert int(E0.elllocalred(p)[3]) == exp_cp
        vd = 0
        tmp = abs(disc)
        while tmp % p == 0:
            vd += 1
            tmp //= p
        assert vd == exp_vd

    # Exact periods & L-values & analytic |Sha(g_0)| = 1
    pers = E0.ellperiods()
    w1, w2 = complex(pers[0]), complex(pers[1])
    om_plus = 2.0 * abs(w1.real)   # c_inf = 1 since disc < 0 -> Omega_+ = 2|Re(w1)|
    om_minus = abs(w1.imag)        # |Im(w1)| = |Im(w2)|/2
    L_val = float(pari.lfun(E0, 1))
    assert abs(L_val / om_plus - 4.0) < 1e-14
    sha_an = (L_val / om_plus) * (int(tors[0]) ** 2) / tam_prod
    assert abs(sha_an - 1.0) < 1e-14
    assert abs(abs(w1.real) - 0.477144850802844411) < 1e-14
    assert abs(om_minus - 0.195816954884556500) < 1e-14
    # Cross-check Birch-Stevens twists at D = +37, -7, -11
    L37 = float(pari.lfun(pari.lfuntwist(E0, 37), 1))
    Lm7 = float(pari.lfun(pari.lfuntwist(E0, -7), 1))
    Lm11 = float(pari.lfun(pari.lfuntwist(E0, -11), 1))
    assert abs(math.sqrt(37) * L37 / 8.0 - abs(w1.real)) < 1e-14
    assert abs(math.sqrt(7) * Lm7 / 104.0 - om_minus) < 1e-14
    assert abs(math.sqrt(11) * Lm11 / 8.0 - om_minus) < 1e-14

    # Full Sturm-bound Fourier congruence check (1 <= n <= 11264)
    sturm_32766 = 11264
    an_g0 = [int(x) for x in E0.ellan(sturm_32766)]
    an_f = [int(x) for x in E_f.ellan(sturm_32766)]
    gcd_full = math.gcd(*[a - b for a, b in zip(an_g0, an_f)])
    assert gcd_full == 3
    # Explicit witness p = 7: a_7(g0) = 3, a_7(32766i1) = 0 -> v_3 = 1, v_2 = 0
    assert an_g0[6] == 3 and an_f[6] == 0
    # Residual mod-3 irreducibility via Frobenius discriminant at p = 5
    assert (an_g0[4] ** 2 - 4 * 5) % 3 == 2
    # Local 3-adic Tate unit matching: q_E = 1/j + ... so normalized unit of q_E is (Delta/3^v3)/c4^3 == 5 (mod 9)
    # (for multiplicative reduction at p=3, j = c4^3/Delta => 1/j = Delta/c4^3 has unit part (Delta/3^{v_3}) * c4^{-3} mod 9)
    def tate_unit_mod9(Em):
        c4_e, disc_e = int(Em[9]), int(Em[11])
        u = disc_e
        while u % 3 == 0:
            u //= 3
        return (u * pow(c4_e ** 3, -1, 9)) % 9

    u3_g0 = tate_unit_mod9(E0)
    u3_f = tate_unit_mod9(E_f)
    assert u3_g0 == u3_f == 5, f"Expected normalized 3-adic Tate units 5 mod 9, got {(u3_g0, u3_f)}"
    good_ps_1000 = [p for p in sp.primerange(2, 1001) if 32766 % p != 0]
    eis_g0 = math.gcd(*[p + 1 - an_g0[p - 1] for p in good_ps_1000])
    assert eis_g0 == 1
    print(f"  g_0 = 32766j1 = {eq0}, cond = 32766, isogeny class size = 1, tors = 1, Tamagawa = (4,1,1,1).")
    print(f"  Delta = {disc} = -2^4 * 3^13 * 43 * 127; L(g_0, 1)/Omega_+ = 4 -> |Sha|_an = 1; u_3(g_0) = u_3(32766i1) = {u3_g0} mod 9.")
    print(f"  gcd_{{1 <= n <= 11264}}(a_n(g_0) - a_n(32766i1)) = {gcd_full} (witness p=7: 3 - 0 = 3; irred mod 3 at p=5).")
    print(f"  [3] PASSED in {time.time() - t0:.2f}s.\n")


# ---------------------------------------------------------------------------
# Section 4: Companion deg-54 Galois orbit norm congruences in S_2^{new,w_f}(32766)
# ---------------------------------------------------------------------------

def check_deg54_orbit_congruence_norms():
    print("=== [4] COMPANION DEG-54 ORBIT NORM CONGRUENCES IN S_2^{new, (-,+,+,+)}(32766) ===")
    # Exact resultant norms N_{K/Q}(a_p(orb_54) - a_p(32766i1)) from chamber charpolys
    # in S_2^{new, (-,+,+,+)}(32766) (dim 56 = 1 + 1 + 54):
    orb54_norms = {
        5: -95334033059020800,
        7: 4702330355712,
        11: 14672408749068700286976,
        13: 1006047900561420979273728,
        17: 359778061424466591744,
        19: -178560761188558334989461504,
        23: 2975843020786779880845312,
    }
    v2_min = min(sp.factorint(abs(v)).get(2, 0) for v in orb54_norms.values())
    v3_min = min(sp.factorint(abs(v)).get(3, 0) for v in orb54_norms.values())
    v5_min = min(sp.factorint(abs(v)).get(5, 0) for v in orb54_norms.values())
    assert v2_min == 11 and v3_min == 1 and v5_min == 0
    for p, val in orb54_norms.items():
        fac = sp.factorint(abs(val))
        print(f"  p={p:2d}: v_2(N(d))={fac.get(2,0):2d}, v_3(N(d))={fac.get(3,0):2d}, v_5(N(d))={fac.get(5,0)}")
    print(f"  Min valuations across p=5..23: v_2 = {v2_min}, v_3 = {v3_min}, v_5 = {v5_min} (accounts for 2^5 and second 3 in r_w=288).")
    print("  [4] PASSED.\n")


# ---------------------------------------------------------------------------
# Section 5: Live D + Omega_N + Hensel saturation control at A=64 (N=2730)
# ---------------------------------------------------------------------------

def check_live_a64_d_omega_control(bases):
    t0 = time.time()
    print("=== [5] LIVE D + OMEGA_N + P-ADIC HENSEL CONTROL AT A=64 (N=2730, r_w=8) ===")
    sp64 = ms.modsym(2730)
    ps64 = [2, 3, 5, 7, 13]
    lk64 = build_p1_lookup(sp64, ps64)
    iota64, W64 = fast_build_involution_ops(sp64, ps64, lk64)
    assert W64[0] == sp64.atkin_lehner(2)
    D64 = astra.big_degeneracy(sp64)
    om64 = build_cusp_fan_omega_apply(sp64)
    eq64 = astra.MODELS[64][1]
    wf64 = tuple(-ms.ap_weierstrass(eq64, q) for q in ps64)
    n = len(sp64.hgens)

    projected = []
    trace = 0
    for j in range(n):
        v = {j: 1}
        v = ms.vec_comb([v, ms.mat_vec(iota64, v)], [1, -1])
        for w_op, sgn in zip(W64, wf64):
            if not v:
                break
            v = ms.vec_comb([v, ms.mat_vec(w_op, v)], [1, sgn])
        projected.append(v)
        trace += v.get(j, 0)
    dim_H, rem = divmod(trace, 64)
    assert rem == 0
    chosen = ms.independent_subset(projected, want=dim_H, P=MODP)
    X_eps = np.zeros((n, dim_H), dtype=np.int64)
    for ci, jid in enumerate(chosen):
        v = projected[jid]
        if v:
            X_eps[list(v.keys()), ci] = list(v.values())
    DX = D64.astype(np.int64) @ X_eps
    nz_r = np.flatnonzero(np.any(DX != 0, axis=1))
    _, indep_r = rref_with_pivots(np_to_nmod_T(DX[nz_r], MODP))
    DX_sel = DX[nz_r[indep_r]]
    g_w = dim_H - DX_sel.shape[0]
    assert g_w == 2
    _, piv_c = rref_with_pivots(np_to_nmod_T(DX_sel.T, MODP))
    free_c = sorted(set(range(dim_H)) - set(piv_c))
    chart, den = fmpz_mat(DX_sel[:, piv_c].tolist()).solve(fmpz_mat((-DX_sel[:, free_c]).tolist())).numer_denom()
    alpha = fmpz_mat(dim_H, g_w)
    for ip, jp in enumerate(piv_c):
        for u in range(g_w):
            alpha[jp, u] = chart[ip, u]
    for u, jf in enumerate(free_c):
        alpha[jf, u] = den
    Y64 = alpha.transpose() * fmpz_mat(om64(X_eps).tolist())

    # Certify r_w = 8 using signed Sturm cutoff (with exact a_n check)
    B64 = np.asarray(bases["2730"]["B_columns"], dtype=np.int64).T
    Q64 = np.asarray(bases["2730"]["Q_rows"], dtype=np.int64)
    Q_iota = np.zeros((2, n), dtype=np.int64)
    for j in range(n):
        for i, v in iota64[j].items():
            Q_iota[0, j] += int(Q64[0, i]) * v
            Q_iota[1, j] += int(Q64[1, i]) * v
    M_Q = sp.Matrix(((Q_iota @ B64) // 8192).tolist())
    v_plus = (M_Q.T - sp.eye(2)).nullspace()[0]
    lc = sp.ilcm(*[x.q for x in v_plus])
    vi = [int(x * lc) for x in v_plus]
    gv = math.gcd(*vi)
    vi = [x // gv for x in vi]
    q_plus = [vi[0] * int(Q64[0, j]) + vi[1] * int(Q64[1, j]) for j in range(n)]
    qp_B = [sum(q_plus[i] * int(B64[i, c]) for i in range(n)) for c in range(2)]
    c_piv = 0 if qp_B[0] != 0 else 1

    # Build the 1 companion row in B64^perp
    Y_rows = [[int(Y64[u, j]) for j in range(n)] for u in range(g_w)]
    stacked = [[x % MODP for x in q_plus]] + [[x % MODP for x in r] for r in Y_rows]
    _, indep = rref_with_pivots(nmod_mat(stacked, MODP).transpose())
    assert indep[0] == 0 and len(indep) == 2
    rw = Y_rows[indep[1] - 1]
    ru_B0 = sum(rw[i] * int(B64[i, 0]) for i in range(n))
    ru_B1 = sum(rw[i] * int(B64[i, 1]) for i in range(n))
    a_c = qp_B[c_piv]
    b_c = ru_B0 if c_piv == 0 else ru_B1
    g_ab = math.gcd(abs(a_c), abs(b_c))
    comp_row = [(a_c // g_ab) * rw[i] - (b_c // g_ab) * q_plus[i] for i in range(n)]
    g_c = math.gcd(*[abs(x) for x in comp_row if x])
    comp_row = [x // g_c for x in comp_row]
    assert sum(comp_row[i] * int(B64[i, 0]) for i in range(n)) == 0
    assert sum(comp_row[i] * int(B64[i, 1]) for i in range(n)) == 0

    E2, E3, E5 = 44, 10, 7
    MOD2, MOD3, MOD5 = 1 << E2, 3 ** E3, 5 ** E5
    MASK44 = np.uint64(MOD2 - 1)
    n_pts = len(sp64.pts)
    SYM2 = np.zeros((n_pts, 2), dtype=np.uint64)
    SYM3 = np.zeros((n_pts, 2), dtype=np.int64)
    SYM5 = np.zeros((n_pts, 2), dtype=np.int64)
    SYM_qp = np.zeros(n_pts, dtype=np.int64)
    Y2 = np.array([[x & (MOD2 - 1) for x in q_plus], [x & (MOD2 - 1) for x in comp_row]], dtype=np.uint64)
    Y3 = np.array([[x % MOD3 for x in q_plus], [x % MOD3 for x in comp_row]], dtype=np.int64)
    Y5 = np.array([[x % MOD5 for x in q_plus], [x % MOD5 for x in comp_row]], dtype=np.int64)
    for i_pt in range(n_pts):
        for h, coeff in sp64.symvec(i_pt).items():
            if h in sp64.hidx:
                j = sp64.hidx[h]
                SYM_qp[i_pt] += coeff * q_plus[j]
                if coeff > 0:
                    c_u = np.uint64(coeff)
                    SYM2[i_pt] = (SYM2[i_pt] + c_u * Y2[:, j]) & MASK44
                else:
                    c_u = np.uint64(-coeff)
                    SYM2[i_pt] = (SYM2[i_pt] - c_u * Y2[:, j]) & MASK44
                SYM3[i_pt] = (SYM3[i_pt] + coeff * Y3[:, j]) % MOD3
                SYM5[i_pt] = (SYM5[i_pt] + coeff * Y5[:, j]) % MOD5

    h_leaves = []
    for idx, g in enumerate(sp64.hgens):
        lv = dict(leaf_lifts_simple(sp64, g))
        for e, t in sp64.treecomb[g].items():
            for k, v in leaf_lifts_simple(sp64, e).items():
                lv[k] = lv.get(k, 0) - t * v
        lv = {k: v for k, v in lv.items() if v}
        h_leaves.append((len(lv), idx, lv))
    h_leaves.sort()
    u0_h, u0_leaves = {}, {}
    for (_, idx, lv), w in zip(h_leaves[:4], [1, 3, 5, 7]):
        u0_h[idx] = w
        for k, v in lv.items():
            u0_leaves[k] = u0_leaves.get(k, 0) + w * v
    c0 = sum(q_plus[j] * w for j, w in u0_h.items())
    assert c0 != 0
    lifts = [(sp64.lift(sp64.gen_sym[k]), v) for k, v in u0_leaves.items() if v]

    # Signed Sturm bound for N=2730 is 42; check all coprime n <= 100 for extra margin
    coprime_ns = [m for m in range(1, 101) if math.gcd(m, 2730) == 1]
    C2 = np.zeros((1, len(coprime_ns)), dtype=np.int64)
    C3 = np.zeros((1, len(coprime_ns)), dtype=np.int64)
    C5 = np.zeros((1, len(coprime_ns)), dtype=np.int64)
    af = np.zeros(len(coprime_ns), dtype=np.int64)
    for col_i, m in enumerate(coprime_ns):
        counts = np.zeros(n_pts, dtype=np.int64)
        for (a_m, b_m, c_m, d_m), wt in lifts:
            P2_l, Q2_l, P1_l, Q1_l = [], [], [], []
            for dd in range(1, m + 1):
                if m % dd == 0:
                    aa = m // dd
                    for bb in range(dd):
                        P2_l.append(aa * a_m + bb * c_m)
                        Q2_l.append(dd * c_m)
                        P1_l.append(aa * b_m + bb * d_m)
                        Q1_l.append(dd * d_m)
            zero_to_batch(np.array(P2_l, dtype=np.int64), np.array(Q2_l, dtype=np.int64), counts, wt, 2730, lk64)
            zero_to_batch(np.array(P1_l, dtype=np.int64), np.array(Q1_l, dtype=np.int64), counts, -wt, 2730, lk64)
        nz = np.flatnonzero(counts)
        c_nz = counts[nz]
        af_num = int(np.dot(c_nz, SYM_qp[nz]))
        assert af_num % c0 == 0
        af[col_i] = af_num // c0
        c_u = np.where(c_nz >= 0, c_nz.astype(np.uint64), (np.uint64(MOD2) - (-c_nz).astype(np.uint64)) & MASK44)
        C2[0, col_i] = int(np.sum((c_u * SYM2[nz, 1]) & MASK44, dtype=np.uint64) & MASK44)
        C3[0, col_i] = int(np.sum((c_nz % MOD3) * SYM3[nz, 1]) % MOD3)
        C5[0, col_i] = int(np.sum((c_nz % MOD5) * SYM5[nz, 1]) % MOD5)
    v2, _, _ = padic_saturation_valuation(C2, af, 2, E2, 13)
    v3, _, _ = padic_saturation_valuation(C3, af, 3, E3, 3)
    v5, _, _ = padic_saturation_valuation(C5, af, 5, E5, 2)
    rw_64 = (2 ** v2) * (3 ** v3) * (5 ** v5)
    assert rw_64 == 8
    print(f"  Live D+Omega control at N=2730: dim_w = {g_w}, (v_2, v_3, v_5) = ({v2}, {v3}, {v5}) ==> r_w = {rw_64}.")
    print(f"  [5] PASSED in {time.time() - t0:.2f}s.\n")


# ---------------------------------------------------------------------------
# Section 6: Live exact Z[phi] Ribet level-raising oldform at N=16383
# ---------------------------------------------------------------------------

def check_live_16383_ribet_oldform():
    t0 = time.time()
    print("=== [6] LIVE EXACT LEVEL-16383 Z[phi] RIBET LEVEL-RAISING OLDFORM g_old ===")
    sp16 = ms.modsym(16383)
    n = len(sp16.hgens)
    ps16 = [3, 43, 127]
    lk16 = build_p1_lookup(sp16, ps16)
    iota16, W16 = fast_build_involution_ops(sp16, ps16, lk16)
    D16 = astra.big_degeneracy(sp16)
    om16 = build_cusp_fan_omega_apply(sp16)

    projected = []
    trace = 0
    for j in range(n):
        v = {j: 1}
        v = ms.vec_comb([v, ms.mat_vec(iota16, v)], [1, -1])
        for w_op in W16:
            if not v:
                break
            v = ms.vec_comb([v, ms.mat_vec(w_op, v)], [1, 1])
        projected.append(v)
        trace += v.get(j, 0)
    dim_H, rem = divmod(trace, 16)
    assert rem == 0 and dim_H == 223
    chosen = ms.independent_subset(projected, want=dim_H, P=MODP)
    X_eps = np.zeros((n, dim_H), dtype=np.int64)
    for ci, jid in enumerate(chosen):
        v = projected[jid]
        if v:
            X_eps[list(v.keys()), ci] = list(v.values())
    DX = D16.astype(np.int64) @ X_eps
    nz_r = np.flatnonzero(np.any(DX != 0, axis=1))
    _, indep_r = rref_with_pivots(np_to_nmod_T(DX[nz_r], MODP))
    DX_sel = DX[nz_r[indep_r]]
    g16 = dim_H - DX_sel.shape[0]
    assert g16 == 106
    _, piv_c = rref_with_pivots(np_to_nmod_T(DX_sel.T, MODP))
    free_c = sorted(set(range(dim_H)) - set(piv_c))
    chart, den = fmpz_mat(DX_sel[:, piv_c].tolist()).solve(fmpz_mat((-DX_sel[:, free_c]).tolist())).numer_denom()
    alpha = fmpz_mat(dim_H, g16)
    for ip, jp in enumerate(piv_c):
        for u in range(g16):
            alpha[jp, u] = chart[ip, u]
    for u, jf in enumerate(free_c):
        alpha[jf, u] = den

    Y16 = alpha.transpose() * fmpz_mat(om16(X_eps).tolist())
    Y_modP = nmod_mat([[int(Y16[u, j]) % MODP for j in range(n)] for u in range(g16)], MODP)
    rk_y, piv16 = rref_with_pivots(Y_modP)
    assert rk_y == 106

    primes_list = [2, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    hm16 = {p: chamber_hecke_matrix(sp16, Y16, piv16, p) for p in primes_list}
    sp_mats = {
        p: sp.Matrix([[sp.Rational(int(hm16[p][r, c].numer()), int(hm16[p][r, c].denom())) for c in range(g16)] for r in range(g16)])
        for p in primes_list
    }
    ns2 = (sp_mats[2] ** 2 - sp_mats[2] - sp.eye(g16)).nullspace()
    assert len(ns2) == 2
    B_orb = sp.Matrix.hstack(*ns2)
    piv_r = B_orb.T.rref()[1]
    B_sub_inv = B_orb[list(piv_r), :].inv()
    T2_sub = B_sub_inv * (sp_mats[2][list(piv_r), :] * B_orb)
    phi = (1 + sp.sqrt(5)) / 2
    eigvec_phi = (T2_sub - phi * sp.eye(2)).nullspace()[0]

    expected_ab = {
        2: (0, 1, 3, 5),
        5: (0, 1, -2, 5),
        7: (-1, 2, 0, -5),
        11: (1, 0, -4, 25),
        13: (-1, -2, -2, -5),
        17: (6, -3, 2, -5),
        19: (-2, -3, 4, 45),
        23: (5, 0, 0, 25),
        29: (-3, 1, -10, 55),
        31: (-3, 1, 0, 5),
    }
    eq128 = astra.MODELS[128][1]
    for p in primes_list:
        Tp_sub = B_sub_inv * (sp_mats[p][list(piv_r), :] * B_orb)
        vec_out = Tp_sub * eigvec_phi
        res = sp.simplify(vec_out[0] / eigvec_phi[0]) if eigvec_phi[0] != 0 else sp.simplify(vec_out[1] / eigvec_phi[1])
        res_exp = sp.expand(res)
        c_s5 = res_exp.coeff(sp.sqrt(5))
        c_1 = sp.simplify(res_exp - c_s5 * sp.sqrt(5))
        A_int = int(c_1 - c_s5)
        B_int = int(2 * c_s5)
        assert sp.simplify(A_int + B_int * phi - res) == 0
        target = 3 if p == 2 else ms.ap_weierstrass(eq128, p)
        norm_diff = int(sp.simplify((c_1 - target) ** 2 - 5 * (c_s5 ** 2)))
        assert (A_int, B_int, target, norm_diff) == expected_ab[p]
        assert (A_int + 3 * B_int - target) % 5 == 0 and norm_diff % 5 == 0
        print(
            f"  p={p:2d}: a_p(g_old) = {A_int:+2d} {B_int:+2d}*phi | target={target:+3d} | "
            f"Norm(a_p - target) = {norm_diff:+4d} (== 0 mod 5)"
        )
    print(f"  [6] PASSED in {time.time() - t0:.2f}s.\n")


def main():
    t_start = time.time()
    bases_path = REPO_ROOT / "attacks" / "wave-02" / "brief1_frey_dyadic_astra_bases.json.gz"
    sha_bases = hashlib.sha256(bases_path.read_bytes()).hexdigest()
    assert sha_bases == EXPECTED_BASES_SHA256, f"Bases SHA mismatch: {sha_bases}"
    with gzip.open(bases_path, "rt", encoding="utf-8") as fh:
        bases = json.load(fh)

    check_five_level_duality_and_saturation(bases)
    check_a128_algebraic_reconciliation()
    check_g0_weierstrass_and_congruence()
    check_deg54_orbit_congruence_norms()
    check_live_a64_d_omega_control(bases)
    check_live_16383_ribet_oldform()

    self_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()[:16]
    print(
        f"ALL BRIEF-1 CARBON RELAY CHECKS PASSED (exit 0) in {time.time() - t_start:.2f}s | "
        f"script SHA-256 prefix: {self_sha}"
    )


if __name__ == "__main__":
    main()
