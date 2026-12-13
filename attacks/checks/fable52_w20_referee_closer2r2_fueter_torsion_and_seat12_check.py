#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Standalone verifier for the Fable 5.2 hostile referee report

    attacks/wave-20/fable52_w20_referee_closer2r2_fueter_torsion_and_seat12.md

Pure Python standard library.  No network, no file writes.

    python3 -B <this file>                      # arithmetic suites only
    python3 -B <this file> --root R --v V --w W # plus custody and text pins
    python3 -B <this file> --selftest [...]     # plus adversarial mutation controls

Every check is a function of a parameter dictionary.  A mutation replaces one
parameter by a value that crosses the threshold of the claim under test, and
must make exactly that check fail.  Exit status 0 means: all checks pass and,
with --selftest, every mutation is killed.

Scope.  The verifier re-derives the numerical, combinatorial and small-case
algebraic statements that the referee report relies on.  It does not replace
the line-by-line reading of the audited proofs, and it never imports or
re-proves the pinned upstream manuscripts.
"""
import argparse
import hashlib
import itertools
import json
import math
import os
import random
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from math import comb, gcd

CHECKS = []          # (suite, id, function)
MUTATIONS = []       # (mutation id, check id, override dict, note)


def check(suite, cid):
    def deco(fn):
        CHECKS.append((suite, cid, fn))
        return fn
    return deco


def mutation(mid, cid, note, **override):
    MUTATIONS.append((mid, cid, override, note))


def lg(x):
    """Rational upper bound for log2(x), x > 0 an int or Fraction."""
    v = math.log2(x)
    return Fr(math.floor(v * 10 ** 9) + 2, 10 ** 9)


def lin_lt(alpha, beta, e, rmin):
    """alpha*r + beta < e*r for every r >= rmin (alpha, e, beta rational)."""
    return e > alpha and (e - alpha) * rmin > beta


# --------------------------------------------------------------------------
# Nominal parameters (the values used by the audited reports)
# --------------------------------------------------------------------------
P0 = dict(
    # Suite A: V lem:thresholds at fixed length s, in powers of R = 2^r
    s=8, cexp=4, eC=100, eRho=200, eZeta=200, eDelta=20, eMthr=100000,
    eB=10 ** 9, eK=5, eN=20, eQ=2, rmin=2 ** 32,
    claim_gamma=102, claim_a=304, claim_beta=305, claim_Cdim=40000,
    claim_kappa=310, claim_Cmask=310,
    # Suite B: shell count
    shell_s=8, shell_lu=64, elim_eL=26, lower_shift=0,
    # Suite C: Z/p^s model
    nil_power_shift=0, binom_cut_shift=0,
    # Suite D
    gcd_mode='pairwise',
    # Suite E
    coeff=3,
    # Suite F: towers
    h0=120, lR1=58, lu1=32, tabc_top=40,
    # Suite G
    had_factor=3, m_coeff=32, l1_const=1000, sz_shift=1,
    # Suite H
    crossing_cols=((1, 5), (5, 1)), subdiv_filter=True, j_factor=18,
    # Suite I
    gsp3=103680, seat12_const=Fr(12, 10) * 10 ** 8, ell_tf=3, poly_claim=False,
    genus_claim_26=2, d4s3=2, f20_order5_ve=0, pigeon_bound='image',
    split_claim=(2, 2), s4_disc_g=0, omega_const=Fr(27, 10), age3=Fr(2, 3),
    need_absent='langSilvermanConstant',
    # Suite K
    res_exp='10.89', cap_at_2=5, tame_exps=(0, 2), abs_factor_three=True, slice_offset=22,
    block_bound='below', tv_threshold='sInf (sSup', lead_from='pole',
)


# ==========================================================================
# Suite A.  V lem:thresholds for s = 8 with the report's parameter choices
# ==========================================================================
def _thresholds(c):
    s = c['s']
    L0, W0, Us = 4 * s * s, comb(s + 2, 3), 3 * s ** 3 * 2 ** s
    k4c = lg(4 * 10 ** c['cexp'])
    tiny = Fr(1, 10 ** 6)
    g_al, g_be = c['eC'], k4c + tiny                 # gamma^-1 = 4*10^cexp*(R^eC+4)
    a_al, a_be = c['eRho'] + c['eC'], 2 + g_be       # a^-1 = 4 rho^-1 gamma^-1
    b_al, b_be = a_al, lg(L0) + a_be                 # beta^-1 = L0 a^-1
    cd_al, cd_be = W0 * a_al, W0 * (lg(2 * L0) + a_be)
    ka_al, ka_be = b_al, lg(10 * 1000) + b_be        # kappa = 10 J / beta, J = 1000
    lam_inv = 128 * s * W0
    cm_al, cm_be = ka_al, lg(Fr(8 * s + 1, 8 * s)) + lg(lam_inv) + ka_be + tiny
    fixed = [24 * s, L0, W0, (2 * Us) ** s, 2160 * s * L0 * Us, lam_inv, 10 ** 6 + 1]
    return dict(L0=L0, W0=W0, Us=Us, g=(g_al, g_be), a=(a_al, a_be), b=(b_al, b_be),
                cd=(cd_al, cd_be), ka=(ka_al, ka_be), cm=(cm_al, cm_be), fixed=fixed)


@check('A', 'A1_constants_s8')
def a1(c):
    t = _thresholds(c)
    return (t['L0'], t['W0'], t['Us']) == (256, 120, 393216)


@check('A', 'A2_intermediate_exponents')
def a2(c):
    t, r = _thresholds(c), c['rmin']
    return all([lin_lt(*t['g'], c['claim_gamma'], r), lin_lt(*t['a'], c['claim_a'], r),
                lin_lt(*t['b'], c['claim_beta'], r), lin_lt(*t['cd'], c['claim_Cdim'], r),
                lin_lt(*t['ka'], c['claim_kappa'], r), lin_lt(*t['cm'], c['claim_Cmask'], r)])


@check('A', 'A3_Mthr_dominates')
def a3(c):
    t, r, e = _thresholds(c), c['rmin'], c['eMthr']
    ok = all(lin_lt(*t[k], e, r) for k in ('g', 'a', 'b', 'cd', 'ka', 'cm'))
    ok = ok and all(e * r > lg(x) for x in t['fixed'])
    return ok and e > c['eZeta']                    # zeta^-1 = R^eZeta


@check('A', 'A4_choice_order')
def a4(c):
    return (c['eB'] > 1000 * c['eMthr']             # B > M_thr^1000
            and c['eK'] > 4                         # k = 2^(B^eK) > 2^(B^4)
            and c['eN'] > 1                         # n = K^eN > k
            and 2 * c['eQ'] <= c['eN'] and c['eQ'] >= 1  # Q = K^eQ, Q^2 | n, Q a power of two
            and c['s'] >= 2)


@check('A', 'A5_side_condition_2rhoC_lt_delta_half')
def a5(c):
    # 2 rho C < delta/2 :  1 + (eC - eRho) r < -eDelta r - 1
    return lin_lt(c['eC'] - c['eRho'], 2, -c['eDelta'], c['rmin'])


mutation('MA1', 'A3_Mthr_dominates', 'M_thr = R^30000 is below C_dim (exponent 36000)', eMthr=30000)
mutation('MA2', 'A4_choice_order', 'B = R^(10^8) only equals M_thr^1000', eB=10 ** 8)
mutation('MA3', 'A4_choice_order', 'k = 2^(B^4) is not > 2^(B^4)', eK=4)
mutation('MA4', 'A4_choice_order', 'Q = K^11 gives Q^2 not dividing K^20', eQ=11)
mutation('MA5', 'A2_intermediate_exponents', 's = 9 gives W_0 = 165 and C_dim above R^40000', s=9)
mutation('MA6', 'A2_intermediate_exponents', 'rho = R^-210 breaks a^-1 < R^304', eRho=210)
mutation('MA7', 'A5_side_condition_2rhoC_lt_delta_half', 'C = R^185 breaks 2 rho C < delta/2', eC=185)


# ==========================================================================
# Suite B.  Shell count for the fixed-length auxiliary polynomial
# ==========================================================================
def _count(p, s, bound):
    """#{e in N^s : sum p^k e_k <= bound}, bound a Fraction."""
    w = [p ** k for k in range(s)]

    def rec(k, rem):
        if k == 0:
            return math.floor(rem) + 1
        return sum(rec(k - 1, rem - w[k] * e) for e in range(math.floor(rem / w[k]) + 1))
    return rec(s - 1, Fr(bound))


@check('B', 'B1_per_variable_count_window')
def b1(c):
    sh = c['lower_shift']
    for p, s in ((2, 2), (2, 3), (3, 2), (3, 3), (5, 2), (2, 4)):
        J = Fr(p ** (s * (s - 1) // 2), math.factorial(s))
        for t in range(1, 7):
            n = _count(p, s, t * p ** (s - 1))
            if not (J * (t + sh) ** s <= n <= J * (t + 2) ** s):
                return False
    return True


@check('B', 'B2_shell_lower_bound')
def b2(c):
    for p, s in ((2, 2), (2, 3), (3, 2), (3, 3)):
        J = Fr(p ** (s * (s - 1) // 2), math.factorial(s))
        P = p ** (s - 1)
        for A in (8, 12, 16):
            for beta in (Fr(1, 2), Fr(1, 3), Fr(1, 4)):
                if A * beta < 4:
                    continue
                shell = _count(p, s, A * P) - _count(p, s, A * (1 - beta) * P)
                if shell < J * A ** s * beta / 2:
                    return False
    return True


@check('B', 'B3_forbidden_over_shell_ratio')
def b3(c):
    s, lu = c['shell_s'], c['shell_lu']
    out = []
    for m in (2, 3):
        e_u, e_2 = 1 - 2 * s + 4 * m, s + 2 * s * (m - 1) + m
        out.append(e_u < 0 and e_2 + e_u * lu < 0)
    if s == 8:
        out.append((1 - 16 + 12, 8 + 32 + 3, 1 - 16 + 8, 8 + 16 + 2) == (-3, 43, -7, 26))
    return all(out)


@check('B', 'B4_elimination_budget')
def b4(c):
    # 21 (1 + (6A)^(2^21)) < L = u^(2^eL), A = u^12, log2 u = lu >= 64; J = m(s-1) <= 21
    lu, eL = c['shell_lu'], c['elim_eL']
    slope_ok = 2 ** 21 * 12 < 2 ** eL
    at_min = lg(21) + 1 + 2 ** 21 * (lg(6) + 12 * lu) < 2 ** eL * lu
    return slope_ok and at_min and 3 * (8 - 1) == 21 and 2 * 3 * 8 == 48


mutation('MB1', 'B3_forbidden_over_shell_ratio', 's = 6 gives u-exponent +1 at m = 3 (needs 2s-1 > 4m)', shell_s=6)
mutation('MB2', 'B3_forbidden_over_shell_ratio', 'u = 2^14 leaves 2^43/u^3 above 1', shell_lu=14)
mutation('MB3', 'B1_per_variable_count_window', 'lower bound J (t+1)^s is false (p = 3, s = 2, t = 1)', lower_shift=1)
mutation('MB4', 'B4_elimination_budget', 'L = u^(2^24) is below (6A)^(2^21)', elim_eL=24)


# ==========================================================================
# Suite C.  W_s(F_p) = Z/p^s model of the Teichmueller / nilpotent identities
# ==========================================================================
def _teich(x, p, s):
    return pow(x, p ** (s - 1), p ** s)


@check('C', 'C1_nilpotent_part_and_division_identity')
def c1(c):
    sh = c['nil_power_shift']
    for p, s in ((3, 3), (5, 3), (7, 2), (2, 8), (3, 6)):
        q = p ** s
        for x in range(q):
            t = _teich(x, p, s)
            n = (x - t) % q
            if n % p or pow(n, s - sh, q):
                return False
            w = sum(pow(t, s - 1 - j, q) * pow(-n, j, q) for j in range(s)) % q
            if (x * w - pow(t, s, q)) % q:        # ([v]+N) * W = [v]^s since N^s = 0
                return False
    return True


@check('C', 'C2_high_power_binomial_truncation')
def c2(c):
    cut = c['binom_cut_shift']
    for p, s in ((3, 4), (5, 3), (2, 8)):
        q = p ** s
        for E in (s - 1, s, 2 * s + 1, 37):
            for x in range(0, q, max(1, q // 400)):
                t = _teich(x, p, s)
                n = (x - t) % q
                rhs = sum(comb(E, j) * pow(t, E - j, q) * pow(n, j, q)
                          for j in range(min(E, s - 1 - cut) + 1)) % q
                if (pow(x, E, q) - rhs) % q:
                    return False
                if x % p == 0 and E >= s and pow(x, E, q):
                    return False
    return True


mutation('MC1', 'C1_nilpotent_part_and_division_identity', 'N^(s-1) = 0 is false', nil_power_shift=1)
mutation('MC2', 'C2_high_power_binomial_truncation', 'dropping the top binomial term breaks G^E', binom_cut_shift=1)


# ==========================================================================
# Suite D.  Moving common factor: prod n_j / lcm divides the pairwise gcds
# ==========================================================================
@check('D', 'D1_product_over_lcm_divides_pairwise_gcds')
def d1(c):
    rng = random.Random(20261213)
    primes = [2, 3, 5, 7, 11, 13]
    for trial in range(4000):
        m = rng.choice((2, 3, 4))
        ns = [math.prod(q ** rng.randint(0, 3) for q in primes) for _ in range(m)]
        if trial == 0:
            ns = [5, 5, 5]
        l = 1
        for n in ns:
            l = l * n // gcd(l, n)
        d2 = math.prod(ns) // l
        pair = [gcd(a, b) for a, b in itertools.combinations(ns, 2)]
        bound = math.prod(pair) if c['gcd_mode'] == 'pairwise' else max(pair)
        if bound % d2:
            return False
        for q in primes:                         # valuation = sum - max
            vs = [_val(n, q) for n in ns]
            if _val(d2, q) != sum(vs) - max(vs):
                return False
    return True


def _val(n, q):
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


mutation('MD1', 'D1_product_over_lcm_divides_pairwise_gcds', 'a single gcd does not bound D_2 for three terms', gcd_mode='single')


# ==========================================================================
# Suite E.  Small cases around Row 23 and the Row 22 transfer
# ==========================================================================
@check('E', 'E1_height_zero_case_injective')
def e1(c):
    k = c['coeff']
    vals = [x + k * y for x in (-1, 0, 1) for y in (-1, 0, 1)]
    return len(set(vals)) == 9


@check('E', 'E2_statement_is_false_at_n3')
def e2(c):
    # 3^3 + 3(-1)^3 = 0^3 + 3*2^3 = 24: the large-n hypothesis cannot be dropped
    return 3 ** 3 + 3 * (-1) ** 3 == 0 ** 3 + 3 * 2 ** 3 == 24


@check('E', 'E3_no_small_collisions_n5_n7_n9')
def e3(c):
    for n in (5, 7, 9):
        seen = {}
        for x in range(-40, 41):
            for y in range(-40, 41):
                v = x ** n + 3 * y ** n
                if v in seen:
                    return False
                seen[v] = (x, y)
    return True


def tower_lt(h1, v1, h2, v2):
    """T_h1(v1) < T_h2(v2) for natural numbers, T_0(v) = v, T_(h+1)(v) = 2^T_h(v)."""
    if h1 > h2:
        return not tower_le(h2, v2, h1, v1)
    k = h2 - h1
    x = v2
    for _ in range(k):
        if x >= v1.bit_length() + 1:
            return True
        x = 2 ** x
    return v1 < x


def tower_le(h1, v1, h2, v2):
    if (h1, v1) == (h2, v2):
        return True
    return tower_lt(h1, v1, h2, v2)


@check('E', 'E4_row22_threshold_transfer')
def e4(c):
    # T_6(421) < T_8(99082) <= termsConst <= 24 + 2 termsConst < n  =>  T_6(421) <= n
    return (tower_lt(6, 421, 8, 99082) and tower_lt(6, 153, 6, 421)
            and tower_lt(8, 1, 6, 421) and not tower_lt(6, 421, 8, 1))


mutation('ME1', 'E1_height_zero_case_injective', 'coefficient 2 collides on {-1,0,1}^2', coeff=2)


# ==========================================================================
# Suite F.  Exact tower arithmetic of the two priced uses
# ==========================================================================
@check('F', 'F1_scale_chain')
def f1(c):
    return 64 * 2 ** 26 == 2 ** 32 and 2 ** 32 * 2 ** 26 == 2 ** 58 and math.ceil(math.log2(6 * 10 ** 9)) == 33


@check('F', 'F2_stage1_height_below_T4_91')
def f2(c):
    lB1 = 10 ** 9 * 2 ** c['lR1']                  # log2 B_1, B_1 = R_1^(10^9), R_1 = T_2(lR1)
    # log2(X_1^3) <= 61 B_1^5 and log2(61 B_1^5) <= 6 + 5 lB1 < 2^91  =>  2^(X_1^3) < T_4(91)
    return 6 + 5 * lB1 < 2 ** 91 and 5 + 5 * lB1 < 2 ** 91


@check('F', 'F3_stage0_height_below_T6_153')
def f3(c):
    h0 = c['h0']                                   # R_0 = T_4(h0)
    # L2 <= 6 + 5e9 T_3(h0) <= 2^33 T_3(h0); L3 <= 33 + T_2(h0) <= 2 T_2(h0); L4 <= 2^h0 + 1
    return 5 * 10 ** 9 + 6 <= 2 ** 33 and h0 >= 3 and 2 ** h0 + 1 < 2 ** 153


@check('F', 'F4_stage_link_10logR0_gt_1000X1')
def f4(c):
    # 10 ln2 T_3(h0) > 1000 T_3(91) > 1000 X_1
    return 2 ** c['h0'] - 2 ** 91 >= 8 and 10 * math.log(2) * 2 ** 8 > 1000


@check('F', 'F5_abc_threshold_below_T5_50')
def f5(c):
    lu1 = 2 ** c['lu1']                            # log2 u_1, eta = u_1^-80
    # heightThreshold = T_3(log2 3 + 50*64000*u_1^80); log2 of the argument <= 22 + 80 lu1
    ok = 3200000 < 2 ** 22 and 22 + 80 * lu1 < 2 ** c['tabc_top'] and c['tabc_top'] <= 50
    n = 7
    return ok and 50 * 64000 * (n + 2) + 2 == 3200000 * n + 6400002


mutation('MF1', 'F3_stage0_height_below_T6_153', 'R_0 = T_4(153) is not below the T_6(153) budget', h0=153)
mutation('MF2', 'F2_stage1_height_below_T4_91', 'R_1 = T_2(59) overshoots T_4(91)', lR1=59)
mutation('MF3', 'F5_abc_threshold_below_T5_50', 'u_1 = T_2(34) overshoots T_2(40) in the Witt length', lu1=34)
mutation('MF4', 'F4_stage_link_10logR0_gt_1000X1', 'R_0 = T_4(91) gives no room over X_1', h0=91)


# ==========================================================================
# Suite G.  Row 35 (all-CM TorsionCM under GRH): numerical steps
# ==========================================================================
@check('G', 'G1_hadamard_term_at_most_three_times_value_at_2')
def g1(c):
    f = c['had_factor']
    for i in range(0, 51):
        a = Fr(1, 2) + Fr(i, 50)
        for j in range(0, 400):
            g2 = Fr(j, 4) ** 2
            # a/(a^2+g2) <= f * (3/2)/((9/4)+g2)
            if a * (Fr(9, 4) + g2) > f * Fr(3, 2) * (a * a + g2):
                return False
    return True


@check('G', 'G2_digamma_and_logderivative_constants')
def g2(c):
    euler = 0.5772156649015329
    psi32 = 2 - euler - 2 * math.log(2)
    n = 200000
    sieve = bytearray([1]) * (n + 1)
    tot = 0.0
    for p in range(2, n + 1):
        if sieve[p]:
            for q in range(p * p, n + 1, p):
                sieve[q] = 0
            pk, lp = p, math.log(p)
            while pk <= n:
                tot += lp / (pk * pk)
                pk *= p
    tail = (math.log(n) + 1) / n                   # sum_{m>n} log m / m^2
    return 0.036 < psi32 < 0.037 and 0.5699 < tot and tot + tail < 0.58 < 2


@check('G', 'G3_L1_lower_bound_chain')
def g3(c):
    K = c['l1_const']
    for q in list(range(3, 2000)) + [10 ** 6, 10 ** 12, 10 ** 100]:
        t = math.log(q)
        d = 1 / (2 * t + 10)
        low = math.exp(-1) * d / (1 + d)           # L(1) >= e^-1 * delta/(1+delta)
        if abs(d / (1 + d) - 1 / (2 * t + 11)) > 1e-12 or not low > 1 / (K * t):
            return False
    return 11 * math.e / (K - 2 * math.e) < math.log(3)


@check('G', 'G4_exponent_and_absorption')
def g4(c):
    m = c['m_coeff']
    ok = all(18 * M ** 3 + 12 * M ** 2 + M <= m * M ** 3 for M in range(1, 3000))
    for g in range(1, 3000):
        ok = ok and 31 + 8 * math.log2(g) + 6 * g * math.log2(2 * g) <= 64 * g * g
        ok = ok and (g > 300 or 2 ** (g + 10) >= 64 * g * g + 2)
    return ok


def _ack3(n):
    return 2 ** (n + 3) - 3


@check('G', 'G5_ackermann_small_values')
def g5(c):
    table = {}

    def ack(m, n):
        stack = [m]
        while stack:
            m = stack.pop()
            if m == 0:
                n += 1
            elif m == 1:
                n += 2
            elif m == 2:
                n = 2 * n + 3
            elif n == 0:
                stack.append(m - 1)
                n = 1
            else:
                stack.append(m - 1)
                stack.append(m)
                n -= 1
        return n
    ok = all(ack(3, n) == _ack3(n) for n in range(0, 9))
    ok = ok and ack(4, 0) == 13 and _ack3(13) == 65533 and ack(4, 1) == 65533
    return ok and ack(2, 5) == 13


@check('G', 'G6_schwartz_zippel_residue_count')
def g6(c):
    sh = c['sz_shift']
    for e in range(1, 13):
        for s in range(1, 17):
            for h in range(1, 13):
                for p in range(e + s * h + sh, e + s * h + sh + 4):
                    if p < 2:
                        continue
                    if not Fr(p) * (1 - Fr(1, p)) ** e > s * h:
                        return False
    return True


mutation('MG1', 'G1_hadamard_term_at_most_three_times_value_at_2', 'factor 1 fails at a = 1/2, gamma = 0', had_factor=1)
mutation('MG2', 'G4_exponent_and_absorption', '18M^3+12M^2+M <= 30M^3 fails at M = 1', m_coeff=30)
mutation('MG3', 'G3_L1_lower_bound_chain', 'constant 5 instead of 1000 fails at q = 3', l1_const=5)
mutation('MG4', 'G6_schwartz_zippel_residue_count', 'p = e + s h - 14 is too small', sz_shift=-14)


# ==========================================================================
# Suite H.  Row 05: the 4/9 crossing guard and the finite subdivision lemma
# ==========================================================================
def _D(g, s):
    L = 2 * g - 2
    if 3 * s <= g - 1:
        return L - 3 * s
    return Fr((g - 1) ** 2) / (3 * s)


def _rho(g, s):                                    # archive BogomolovMiyaokaYau.lean L245
    return 3 * s if 3 * s <= g - 1 else 2 * g - 2 - Fr((g - 1) ** 2) / (3 * s)


@check('H', 'H1_D_is_max_and_matches_archive_rho')
def h1(c):
    for g in range(2, 8):
        L = 2 * g - 2
        for i in range(1, 200):
            s = Fr(i, 17)
            if _D(g, s) != L - _rho(g, s):
                return False
            xs = min(Fr(1), Fr(L) / (6 * s))
            if _D(g, s) != L * xs - 3 * s * xs * xs:
                return False
            if any(L * Fr(k, 40) - 3 * s * Fr(k, 40) ** 2 > _D(g, s) for k in range(41)):
                return False
    return True


def _crossing(cols, r, g):
    d = len(cols[0])
    si = [sum(Fr(1, m) for m in col if m > 0) for col in cols]
    M = [sum(ri * col[e] for ri, col in zip(r, cols)) for e in range(d)]
    s = sum(Fr(1, m) for m in M if m > 0)
    return si, M, s, sum(ri * _D(g, x) for ri, x in zip(r, si)), _D(g, s)


@check('H', 'H2_four_ninths_crossing_guard')
def h2(c):
    si, M, s, rhs, lhs = _crossing(c['crossing_cols'], (1, 1), 2)
    return si == [Fr(6, 5), Fr(6, 5)] and s == Fr(1, 3) and lhs == 1 and rhs == Fr(5, 9) and lhs - rhs == Fr(4, 9)


def _cell_ok(cols, J):
    """One form attains the minimum on every ray, and all ratios T/M_e stay in one 1/J cell."""
    d = len(cols[0])
    e0s = [e for e in range(d) if all(col[e] == min(col) for col in cols)]
    if not e0s:
        return None
    e0 = e0s[0]
    for e in range(d):
        cand = [j for j in range(J + 1)
                if all(j * col[e] <= J * col[e0] <= (j + 1) * col[e] for col in cols)]
        if not cand:
            return None
    return e0


@check('H', 'H3_subdivision_inequality')
def h3(c):
    rng = random.Random(4097)
    valid = 0
    for _ in range(60000):
        d, k, J = rng.choice((2, 3)), rng.choice((2, 3)), rng.choice((2, 3, 4, 6))
        base = [rng.randint(1, 9) for _ in range(d)]
        cols = []
        for _i in range(k):
            lam = rng.randint(1, 6)
            cols.append(tuple(max(0, lam * b + rng.randint(-1, 1)) for b in base))
        if any(sum(col) == 0 for col in cols):
            continue
        e0 = _cell_ok(cols, J) if c['subdiv_filter'] else 0
        if e0 is None:
            continue
        r = [rng.randint(1, 4) for _ in range(k)]
        T = sum(ri * col[e0] for ri, col in zip(r, cols))
        if T < 1:
            continue
        valid += 1
        for g in (2, 3, 5):
            si, M, s, rhs, lhs = _crossing(cols, r, g)
            if rhs < lhs - Fr(3 * d, J * T):
                return False
    # the guard configuration is outside every cell and violates even the lossy bound
    cols, J = ((1, 5), (5, 1)), 90
    guard = _cell_ok(cols, J) is None
    si, M, s, rhs, lhs = _crossing(cols, (1, 1), 2)
    if not c['subdiv_filter'] and rhs < lhs - Fr(6, J * 6):
        return False
    return valid >= 300 and guard and rhs < lhs - Fr(6, J * 6)


@check('H', 'H4_loss_budget')
def h4(c):
    for g in range(2, 30):
        for n in range(0, 30):
            J = c['j_factor'] * (2 * g + 1) * (n + 1)
            loss = Fr(2 * g + 1, g - 1) * Fr(3 * (3 * g - 3), J)
            if loss > Fr(1, 2 * (n + 1)):
                return False
    return True


mutation('MH1', 'H2_four_ninths_crossing_guard', 'columns (1,2),(2,1) give a different gap', crossing_cols=((1, 2), (2, 1)))
mutation('MH2', 'H3_subdivision_inequality', 'without the cell hypotheses the guard configuration violates the bound', subdiv_filter=False)
mutation('MH3', 'H4_loss_budget', 'J = 9(2g+1)(n+1) doubles the loss', j_factor=9)


# ==========================================================================
# Suite I.  Carbon Seat #12: Theorem 1.2 and Theorems 3.1-3.3
# ==========================================================================
def _gl(n, q):
    return math.prod(q ** n - q ** i for i in range(n))


def _sp4(q):
    return q ** 4 * (q ** 2 - 1) * (q ** 4 - 1)


@check('I', 'I1_group_orders')
def i1(c):
    return (_sp4(3) == 51840 and 2 * _sp4(3) == c['gsp3'] and 4 * _sp4(5) == 37440000
            and _gl(4, 3) == 24261120 and _gl(4, 5) == 116064000000)


@check('I', 'I2_torsion_exponents')
def i2(c):
    l5, l3 = math.log2(5), math.log2(3)
    seat12 = 4 * 51840 * l5 + 4 * 18720000 * l3 + 1e-3     # as printed: w|5 with l=3, w|3 with l=5
    sharp = 4 * 51840 * (1 + l5) + 1e-3                    # w|2 and w|5, both with l=3 (GSp_4)
    general = 4 * (24261120 // 2) * (1 + l5) + 1e-3        # same places with GL_4(F_3)
    return (seat12 < c['seat12_const'] and 688835 < sharp < 688836 and 1.611e8 < general < 1.62e8
            and 4 * (116064000000 // 2) * l3 > 3.6e11)


def _matmul(a, b, q):
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n)) % q for j in range(n)] for i in range(n)]


@check('I', 'I3_congruence_kernel_torsion_free')
def i3(c):
    ell = c['ell_tf']
    if ell == 2:                                   # -1 = 1 - 2*1 has order 2
        return (-1) ** 2 != 1
    rng = random.Random(7)
    for k in (1, 2):
        q = ell ** (k + 2)
        for _ in range(300):
            X = [[rng.randrange(q) for _ in range(4)] for _ in range(4)]
            if all(x % ell == 0 for row in X for x in row):
                continue
            g = [[(int(i == j) + ell ** k * X[i][j]) % q for j in range(4)] for i in range(4)]
            h = g
            for _ in range(ell - 1):
                h = _matmul(h, g, q)
            want = [[(int(i == j) + ell ** (k + 1) * X[i][j]) % q for j in range(4)] for i in range(4)]
            if h != want:
                return False
    return True


@check('I', 'I4_exponential_bound_is_not_polynomial_in_degree')
def i4(c):
    # 2^(cD) <= (2D)^N for D <= N/c, and it fails at D = 2^k N with k = bitlength(N) + 2
    for N in (10 ** 6, 2 ** 200, 2 ** 4000 + 17):
        for cc in (11, 688831, 120000000):
            D1 = max(1, N // cc)
            if N >= cc and not cc * D1 <= N * (2 * D1).bit_length():
                return False
            k = N.bit_length() + 2
            D2 = 2 ** k * N
            holds = cc * D2 <= N * ((2 * D2).bit_length())   # log2(2D) < bit_length
            if holds != c['poly_claim']:
                return False
    return True


def _genus_shimura(primes):
    D = math.prod(primes)
    phi = math.prod(p - 1 for p in primes)

    def kron4(p):
        return 0 if p == 2 else (1 if p % 4 == 1 else -1)

    def kron3(p):
        return 0 if p == 3 else (1 if p % 3 == 1 else -1)
    e2 = math.prod(1 - kron4(p) for p in primes)
    e3 = math.prod(1 - kron3(p) for p in primes)
    g = 1 + Fr(phi, 12) - Fr(e2, 4) - Fr(e3, 3)
    return D, g


@check('I', 'I5_shimura_genus_classification')
def i5(c):
    # g <= 1 forces prod (p-1)/2 <= 7, hence every prime <= 29
    ps = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    g0, g1 = [], []
    for k in (2, 4, 6, 8, 10):
        for sub in itertools.combinations(ps, k):
            D, g = _genus_shimura(sub)
            if g.denominator != 1 or g < 0:
                return False
            if g == 0:
                g0.append(D)
            if g == 1:
                g1.append(D)
    return (sorted(g0) == [6, 10, 22] and sorted(g1) == [14, 15, 21, 33, 34, 46]
            and _genus_shimura((2, 13))[1] == c['genus_claim_26']
            and Fr(-2) + Fr(1, 2) + Fr(1, 2) + Fr(2, 3) + Fr(2, 3) == Fr(1, 3))


def _perm_mul(a, b):
    return tuple(a[i] for i in b)


def _closure(gens, n):
    e = tuple(range(n))
    seen, todo = {e}, [e]
    while todo:
        x = todo.pop()
        for g in gens:
            y = _perm_mul(g, x)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def _perm_char(G, H):
    """Permutation character of G on G/H, as a dict element -> value."""
    out = {}
    Hs = set(H)
    inv = {g: tuple(sorted(range(len(g)), key=lambda i: g[i])) for g in G}
    for g in G:
        out[g] = sum(1 for x in G if _perm_mul(_perm_mul(inv[x], g), x) in Hs) // len(Hs)
    return out


@check('I', 'I6_quartic_resolvent_characters')
def i6(c):
    t12, t34, d13 = (1, 0, 2, 3), (0, 1, 3, 2), (2, 3, 0, 1)
    S4 = _closure([(1, 0, 2, 3), (1, 2, 3, 0)], 4)
    D4 = _closure([t12, t34, d13], 4)
    S3 = {g for g in S4 if g[3] == 3}
    W = _closure([t12, t34], 4)
    V4 = _closure([(1, 0, 3, 2), d13], 4)
    A4 = {g for g in S4 if sum(1 for i in range(4) for j in range(i) if g[j] > g[i]) % 2 == 0}
    std = {g: sum(1 for i in range(4) if g[i] == i) - 1 for g in S4}
    cw, cd = _perm_char(S4, W), _perm_char(S4, D4)
    ok = all(cw[g] == cd[g] + std[g] for g in S4)
    c2 = _closure([(1, 0, 3, 2)], 4)
    ca, cv = _perm_char(A4, c2), _perm_char(A4, V4)
    ok = ok and all(ca[g] == cv[g] + std[g] for g in A4)
    return (ok and len(S4) == 24 and len(D4) == 8 and len(W) == 4 and len(A4) == 12
            and len(D4 & S3) == c['d4s3'] and len(S4) // len(D4 & S3) == 12)


@check('I', 'I7_f20_inertia_table')
def i7(c):
    table = {}
    for a in (1, 2, 3, 4):
        for b in range(5):
            perm = tuple((a * x + b) % 5 for x in range(5))
            order, y = 1, perm
            while y != tuple(range(5)):
                y = _perm_mul(perm, y)
                order += 1
            orb5 = _orbits(perm)
            orb4 = _orbits(tuple(((a * (x + 1)) % 5) - 1 for x in range(4)))
            table.setdefault(order, set()).add((5 - orb5, 4 - orb4))
    want = {1: {(0, 0)}, 2: {(2, 2)}, 4: {(3, 3)}, 5: {(4, c['f20_order5_ve'])}}
    return table == want and all(vk >= ve for vs in table.values() for vk, ve in vs)


def _orbits(perm):
    seen, n = set(), 0
    for i in range(len(perm)):
        if i not in seen:
            n += 1
            while i not in seen:
                seen.add(i)
                i = perm[i]
    return n


@check('I', 'I8_pigeonhole_runs_on_the_image_of_the_l_power_map')
def i8(c):
    # in Z/8 with l = 2 the classes 0,1,2 are three > |Cl[2]| = 2 points with no principal l-th power quotient
    def collision_free_max(n, ell):
        tors = {x for x in range(n) if (ell * x) % n == 0}
        image = {(ell * x) % n for x in range(n)}
        return len(tors), len(image)
    tors, image = collision_free_max(8, 2)
    S = [0, 1, 2]
    free = all((2 * (a - b)) % 8 != 0 for a, b in itertools.combinations(S, 2))
    bound = image if c['pigeon_bound'] == 'image' else tors
    ok = (tors, image) == (2, 4) and free and len(S) <= bound
    for n in range(2, 40):                         # the correct statement, exhaustively for cyclic groups
        for ell in (2, 3, 5):
            t, im = collision_free_max(n, ell)
            if t * im != n:
                return False
    return ok


def _factor_degrees_quartic(coeffs, p):
    """Degrees of the irreducible factors of a monic squarefree quartic mod p."""
    def ev(x):
        return sum(cf * pow(x, i, p) for i, cf in enumerate(coeffs)) % p
    roots = [x for x in range(p) if ev(x) == 0]
    if len(roots) == 4:
        return (1, 1, 1, 1)
    if len(roots) == 2:
        return (1, 1, 2)
    if len(roots) == 1:
        return (1, 3)
    for a in range(p):                             # x^4+... = (x^2+ax+b)(x^2+cx+d)
        for b in range(p):
            cc = (coeffs[3] - a) % p
            for d in range(p):
                if ((b + d + a * cc) % p == coeffs[2] % p and (a * d + b * cc) % p == coeffs[1] % p
                        and (b * d) % p == coeffs[0] % p):
                    return (2, 2)
    return (4,)


@check('I', 'I9_splitting_of_7')
def i9(c):
    biquad = _factor_degrees_quartic([1, 0, -10, 0, 1], 7)    # Q(sqrt2, sqrt3): x^4 - 10x^2 + 1
    pure = _factor_degrees_quartic([-2, 0, 0, 0, 1], 7)       # Q(2^(1/4)): x^4 - 2
    return biquad == c['split_claim'] and pure == (1, 1, 2) and (9 - 2) == 7


@check('I', 'I10_exponent_bookkeeping')
def i10(c):
    def ev(d, ell):
        return Fr(1, 2) - Fr(1, 2 * ell * (d - 1))
    ok = ev(3, 2) == Fr(3, 8) and ev(4, 5) == Fr(7, 15) and ev(2, 3) == Fr(1, 3)
    ok = ok and all(ev(d, ell) < Fr(1, 2) for d in range(2, 40) for ell in range(2, 40))
    ok = ok and Fr(1, 3) + Fr(3, 8) == Fr(17, 24) and Fr(17, 24) <= Fr(3, 4)
    ok = ok and Fr(1, 3) + 2 * Fr(3, 8) == Fr(13, 12) and Fr(1, 2) + Fr(3, 8) == Fr(7, 8)
    ok = ok and 3 * Fr(7, 15) == Fr(7, 5) and Fr(7, 15) < Fr(1, 2)
    ok = ok and Fr(1, 3) + Fr(1, 2) == Fr(5, 6) < 1          # unconditional S_4 DiscMult at g = 0
    ok = ok and Fr(17, 24) <= Fr(1, c['s4_disc_g'] + 1)      # ERH bound closes g = 0 only
    rng = random.Random(3)                                   # discriminant bound exponents
    for _ in range(200):
        d, ell = rng.randint(2, 9), rng.randint(2, 9)
        a, b = Fr(rng.randint(1, 99)), Fr(rng.randint(1, 99))
        if ell * (2 * d - 2) * b + d * (d - 1) * Fr(ell, d) * (a - b) != ell * (d - 1) * (a + b):
            return False
    return ok


@check('I', 'I11_two_to_omega_bound')
def i11(c):
    n = 100000
    om = [0] * (n + 1)
    for p in range(2, n + 1):
        if om[p] == 0:
            for q in range(p, n + 1, p):
                om[q] += 1
    worst = max(2 ** om[k] / k ** (1 / 3) for k in range(1, n + 1))
    prod = math.prod(max(1.0, 2 / p ** (1 / 3)) for p in (2, 3, 5, 7))
    return worst <= float(c['omega_const']) and prod <= float(c['omega_const']) and abs(worst - prod) < 1e-9


@check('I', 'I12_reid_tai_and_pluricanonical_forms')
def i12(c):
    ages3 = sorted([Fr(1, 3) + 0 + Fr(1, 3), Fr(2, 3) + 0 + Fr(2, 3)])
    ok = ages3[0] == c['age3'] and ages3[0] < 1 and Fr(1, 2) + 0 + Fr(1, 2) == 1
    ok = ok and min(Fr(1, 3) + Fr(1, 3) + Fr(2, 3), Fr(2, 3) + Fr(2, 3) + Fr(1, 3)) > 1
    for r in range(1, 60):
        k = 12 * r
        dim = -(k - 1) + 2 * (k // 4) + 2 * (k // 3)
        ok = ok and dim == 2 * r + 1 and 3 * r * Fr(1, 3) == r and 2 * r - r - r == 0
    ok = ok and Fr(1, 3) + Fr(3, 2) * Fr(1, 3) - Fr(1, 2) * Fr(1, 3) == Fr(2, 3)
    ok = ok and Fr(2, 3) - Fr(7, 3) == Fr(-5, 3)
    # multiplication by a primitive cube root of unity on F_4^2 minus 0 is free: 5 orbits of 3 nodes
    F4 = [(0, 0), (1, 0), (0, 1), (1, 1)]            # a + b w, w^2 = w + 1

    def mulw(x):
        a, b = x
        return (b, (a + b) % 2)
    pts = [(x, y) for x in F4 for y in F4 if (x, y) != ((0, 0), (0, 0))]
    ok = ok and len(pts) == 15 and all((mulw(x), mulw(y)) != (x, y) for x, y in pts)
    return ok and (1 + 1 + 1) ** 2 == 9 and (9 - 1) // 2 == 4   # N(1+zeta_6) = 3: nine fixed points


mutation('MI1', 'I1_group_orders', '|GSp_4(F_3)| is not |Sp_4(F_3)|', gsp3=51840)
mutation('MI2', 'I2_torsion_exponents', '1.1e8 is below the printed exponent sum 1.1916e8', seat12_const=Fr(11, 10) * 10 ** 8)
mutation('MI3', 'I3_congruence_kernel_torsion_free', 'l = 2 has the torsion element -1', ell_tf=2)
mutation('MI4', 'I4_exponential_bound_is_not_polynomial_in_degree', 'claiming 2^(cD) <= (2D)^N for all D', poly_claim=True)
mutation('MI5', 'I5_shimura_genus_classification', 'claiming g(X^26) = 1', genus_claim_26=1)
mutation('MI6', 'I6_quartic_resolvent_characters', 'claiming D_4 meets S_3 in a Klein four-group', d4s3=4)
mutation('MI7', 'I7_f20_inertia_table', 'claiming order-5 inertia ramifies the C_4 resolvent', f20_order5_ve=4)
mutation('MI8', 'I8_pigeonhole_runs_on_the_image_of_the_l_power_map', 'pigeonhole on |Cl[l]| fails for Z/8', pigeon_bound='torsion')
mutation('MI9', 'I9_splitting_of_7', 'claiming 7 has degree-one primes in Q(sqrt2, sqrt3)', split_claim=(1, 1, 2))
mutation('MI10', 'I10_exponent_bookkeeping', 'claiming D^(17/24) closes S_4 DiscMult at g = 1', s4_disc_g=1)
mutation('MI11', 'I11_two_to_omega_bound', 'constant 2.5 fails at n = 210', omega_const=Fr(25, 10))
mutation('MI12', 'I12_reid_tai_and_pluricanonical_forms', 'treating the order-3 quotient as crepant', age3=Fr(1))


# ==========================================================================
# Suite K.  Final sweep: the unchanged-residue torsion bound for Seat #12
# Theorem 3.1 and four proof-level slips in Theorem 1.2
# ==========================================================================
@check('K', 'K1_unchanged_residue_torsion_bound')
def k1(c):
    # (1+2^(D/2))^4 (1+3^(D/2))^4 <= ((1+sqrt2)(1+sqrt3))^(4D) < 2^(10.89 D), and < 2^8 6^(2D) < 2^(14D)
    getcontext().prec = 90
    r2, r3, ln2 = Decimal(2).sqrt(), Decimal(3).sqrt(), Decimal(2).ln()
    base = ((1 + r2) * (1 + r3)) ** 4
    cexp, lg6 = Decimal(c['res_exp']), Decimal(6).ln() / ln2
    for D in range(1, 301):
        b = (1 + r2 ** D) ** 4 * (1 + r3 ** D) ** 4
        lb = b.ln() / ln2
        if not (b <= base ** D * (1 + Decimal(10) ** -60) and lb < cexp * D
                and lb < 8 + 2 * D * lg6 < 14 * D):
            return False
    # the first correction of this referee (exponent 688836) was weaker by a factor above 6 * 10^4
    return 1892 < base < 1893 and Decimal(688836) / (base.ln() / ln2) > 60000


def _ec_add(P, Q, a):
    a1, a2, a3, a4, a6 = a
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if y1 + y2 + a1 * x2 + a3 == 0:
            return None
        den = 2 * y1 + a1 * x1 + a3
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / den
        nu = (-x1 ** 3 + a4 * x1 + 2 * a6 - a3 * y1) / den
    else:
        lam = (y2 - y1) / (x2 - x1)
        nu = (y1 * x2 - y2 * x1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    return (x3, -(lam + a1) * x3 - nu - a3)


def _ec_order(P, a, cap=16):
    Q, n = P, 1
    while Q is not None and n <= cap:
        Q = _ec_add(Q, P, a)
        n += 1
    return n if Q is None else 0


def _ec_j(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return None if disc == 0 else (b2 * b2 - 24 * b4) ** 3 / disc


def _integral_at(j, p):
    return j.denominator % p != 0


def _tate(N, t):
    """Tate normal form y^2 + (1-c)xy - by = x^3 - bx^2 with (0,0) of order N (order is re-checked)."""
    if N == 5:
        b = c = t
    elif N == 7:
        c = t * t - t
        b = t * c
    elif N == 8:
        b = (2 * t - 1) * (t - 1)
        c = b / t
    elif N == 9:
        c = t * t * (t - 1)
        b = c * (t * t - t + 1)
    else:
        den = t - (t - 1) ** 2
        c = (2 * t ** 3 - 3 * t * t + t) / den
        b = c * t * t / den
    return (1 - c, -b, -b, Fr(0), Fr(0))


@check('K', 'K2_local_torsion_bound_on_elliptic_curves_over_Q')
def k2(c):
    # Dimension one over Q: if j is p-integral (potentially good reduction at p), the prime-to-p
    # torsion has at most floor((1+sqrt p)^2) elements, i.e. 5 at p = 2 and 7 at p = 3.
    cap = {2: c['cap_at_2'], 3: 7}
    ts = sorted({Fr(u, v) for v in range(1, 13) for u in range(-12, 13) if gcd(u, v) == 1})
    seen = {N: [0, 0, 0] for N in (5, 7, 8, 9, 10)}
    for N in seen:
        for t in ts:
            try:
                a = _tate(N, t)
                j = _ec_j(a)
            except ZeroDivisionError:
                continue
            if j is None or _ec_order((Fr(0), Fr(0)), a) != N:
                continue
            seen[N][0] += 1
            for idx, p in ((1, 2), (2, 3)):
                if _integral_at(j, p):
                    seen[N][idx] += 1
                    part = N
                    while part % p == 0:
                        part //= p
                    if part > cap[p]:
                        return False
    pairs = 0
    for s_ in range(2, 26):                               # y^2 = x(x+r^2)(x+s^2) contains Z/2 x Z/4
        for r_ in range(1, s_):
            if gcd(r_, s_) != 1:
                continue
            a = (Fr(0), Fr(r_ * r_ + s_ * s_), Fr(0), Fr(r_ * r_ * s_ * s_), Fr(0))
            j = _ec_j(a)
            if j is None or _ec_order((Fr(r_ * s_), Fr(r_ * s_ * (r_ + s_))), a) != 4:
                return False
            if _ec_order((Fr(0), Fr(0)), a) != 2 or _ec_order((Fr(-r_ * r_), Fr(0)), a) != 2:
                return False
            pairs += 1
            if _integral_at(j, 3):                        # 8 > 7
                return False
    # the test is not vacuous: every family is sampled, and the allowed cases do occur
    return (all(v[0] >= 100 for v in seen.values()) and pairs >= 150
            and seen[5][1] >= 1 and seen[5][2] >= 1 and seen[7][2] >= 1
            and seen[7][1] == 0 and seen[9][1] == 0 and seen[8][2] == 0 and seen[10][2] == 0)


@check('K', 'K3_similitude_image_for_degenerate_reduction')
def k3(c):
    # If the Weil form of a polarization reduces to rank two modulo l, the image modulo l consists of
    # matrices [[A,0],[C,D]] with det A = det D: l^6 (l-1)(l^2-1)^2 of them, fewer than |GSp_4(F_l)|.
    for ell in (3, 5, 7, 11):
        blk = ell ** 6 * (ell - 1) * (ell * ell - 1) ** 2
        gsp = (ell - 1) * _sp4(ell)
        if blk * (ell * ell + 1) != gsp * ell * ell:
            return False
        if (blk < gsp) != (c['block_bound'] == 'below'):
            return False
    # brute force of both counts over F_2 (formula check only; the argument itself needs odd l)
    om = ((0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0))
    sp = bl = 0
    for bits in range(1 << 16):
        g = [[(bits >> (4 * i + j)) & 1 for j in range(4)] for i in range(4)]
        if g[0][2] == g[0][3] == g[1][2] == g[1][3] == 0:
            if (g[0][0] * g[1][1] + g[0][1] * g[1][0]) % 2 and (g[2][2] * g[3][3] + g[2][3] * g[3][2]) % 2:
                bl += 1
        ok = True
        for i in range(4):
            for j in range(i, 4):
                v = sum(g[k][i] * om[k][m] * g[m][j] for k in range(4) for m in range(4)) % 2
                if v != om[i][j]:
                    ok = False
                    break
            if not ok:
                break
        sp += ok
    return sp == _sp4(2) == 720 and bl == 2 ** 6 * 1 * 9 == 576


def _index(g, objs, act):
    seen, cycles = set(), 0
    for o in objs:
        if o in seen:
            continue
        cycles += 1
        x = o
        while x not in seen:
            seen.add(x)
            x = act(g, x)
    return len(objs) - cycles


@check('K', 'K4_tame_relative_discriminant_exponents')
def k4(c):
    # v_p disc(K_4) = v_p disc(R) + v_p N(d(L_6/R)) for tame inertia generated by g, and the last
    # exponent is 0 or 2, never 1: the tame norm is not squarefree where it is nontrivial.
    S4 = _closure([(1, 0, 2, 3), (1, 2, 3, 0)], 4)
    edges = [frozenset(e) for e in itertools.combinations(range(4), 2)]
    parts = [frozenset([frozenset([0, i]), frozenset(set(range(1, 4)) - {i})]) for i in (1, 2, 3)]

    def on_edge(g, e):
        return frozenset(g[i] for i in e)

    def on_part(g, p):
        return frozenset(frozenset(g[i] for i in blk) for blk in p)

    vals = set()
    for g in S4:
        iv = _index(g, list(range(4)), lambda h, v: h[v])
        ip, ie = _index(g, parts, on_part), _index(g, edges, on_edge)
        if iv != ip + (ie - 2 * ip):
            return False
        if g != tuple(range(4)):
            vals.add(ie - 2 * ip)
    dt = (1, 0, 3, 2)
    return (vals == set(c['tame_exps']) and _index(dt, parts, on_part) == 0
            and _index(dt, edges, on_edge) == 2 and len(edges) == 6 and len(set(parts)) == 3)


@check('K', 'K5_logarithm_absorption_constant')
def k5(c):
    # sup_D (log 3D)^d D^(-delta) = (d/(e delta))^d 3^delta, attained at log 3D = d/delta
    for d, ell in ((2, 2), (3, 2), (4, 5), (5, 3)):
        delta = 1.0 / (2 * ell * (d - 1))
        const = (2 * ell * (d - 1) * d / math.e) ** d * (3 ** delta if c['abs_factor_three'] else 1.0)
        dstar = math.exp(d / delta) / 3
        for D in (dstar, dstar / 2, 2 * dstar, 10.0, 1e3, 1e6, 1e12, 1e30):
            if D >= 1 and math.log(3 * D) ** d > const * D ** delta * (1 + 1e-9):
                return False
    return math.log(3 * 994) ** 2 > (8 / math.e) ** 2 * 994 ** 0.25     # the printed form fails at D = 994


@check('K', 'K6_place_form_and_erh_slice_algebra')
def k6(c):
    # (1+sqrt X)^8 <= 2^8 X^4 for X >= 1; with X = (10^6 (D+L))^8 and L <= D (2D)^c this is at most
    # (2D)^(8 + 32 (22 + c)).  Only the algebra is checked, not the analytic constant 10^6.
    off = c['slice_offset']
    for D in (1, 2, 7, 100):
        for cc in (0, 1, 2, 5):
            L = D * (2 * D) ** cc
            X = (10 ** 6 * (D + L)) ** 8
            if not 2 ** 8 * X ** 4 <= (2 * D) ** (8 + 32 * (off + cc)):
                return False
            if not (1 + math.isqrt(X) + 1) ** 8 <= 2 ** 8 * X ** 4:
                return False
    return 8 + 32 * (22 + 2 ** 24) < 2 ** 30


def _gauss_gcd(a, b):
    while b != (0, 0):
        n = b[0] * b[0] + b[1] * b[1]
        tr, ti = a[0] * b[0] + a[1] * b[1], a[1] * b[0] - a[0] * b[1]
        q = ((2 * tr + n) // (2 * n), (2 * ti + n) // (2 * n))
        a, b = b, (a[0] - (q[0] * b[0] - q[1] * b[1]), a[1] - (q[0] * b[1] + q[1] * b[0]))
    return a


def _gauss_pow(z, n):
    out = (1, 0)
    for _ in range(n):
        out = (out[0] * z[0] - out[1] * z[1], out[0] * z[1] + out[1] * z[0])
    return out


@check('K', 'K7_leading_coefficient_is_the_norm_of_the_pole')
def k7(c):
    # In Z[i]: beta = (pi_1/pi_2)^l has primitive minimal polynomial with leading coefficient
    # N(pi_2)^l, while gcd(pi_1^l, (p_2)^l) is never pi_2^l (the gcd printed in Seat #12).
    for pi1, pi2 in (((2, 1), (3, 2)), ((3, -2), (3, 2)), ((1, 1), (2, 1)), ((4, 1), (2, -1))):
        n1, n2 = pi1[0] ** 2 + pi1[1] ** 2, pi2[0] ** 2 + pi2[1] ** 2
        for ell in (1, 2, 3, 4):
            a, b = _gauss_pow(pi1, ell), _gauss_pow(pi2, ell)
            nb = b[0] ** 2 + b[1] ** 2
            x, y = Fr(a[0] * b[0] + a[1] * b[1], nb), Fr(a[1] * b[0] - a[0] * b[1], nb)
            lead = math.lcm((2 * x).denominator, (x * x + y * y).denominator)
            want = (n2 if c['lead_from'] == 'pole' else n1) ** ell
            if lead != want:
                return False
            g = _gauss_gcd(a, (n2 ** ell, 0))
            # the gcd is a power of pi_1 (or a unit); pi_2 does not divide it
            t = (g[0] * pi2[0] + g[1] * pi2[1], g[1] * pi2[0] - g[0] * pi2[1])
            if t[0] % n2 == 0 and t[1] % n2 == 0:
                return False
    return True


mutation('MK1', 'K1_unchanged_residue_torsion_bound', 'exponent 10.88 fails at D = 1 (log2 1892.6 = 10.886)', res_exp='10.88')
mutation('MK7', 'K7_leading_coefficient_is_the_norm_of_the_pole', 'reading the leading coefficient off the zero instead of the pole', lead_from='zero')
mutation('MK2', 'K2_local_torsion_bound_on_elliptic_curves_over_Q', 'cap 4 at p = 2 is refuted by 5-torsion with 2-integral j', cap_at_2=4)
mutation('MK3', 'K3_similitude_image_for_degenerate_reduction', 'claiming the block image is larger than GSp_4', block_bound='above')
mutation('MK4', 'K4_tame_relative_discriminant_exponents', 'claiming squarefree tame norm (exponents 0 and 1)', tame_exps=(0, 1))
mutation('MK5', 'K5_logarithm_absorption_constant', 'the printed constant omits the factor 3^delta', abs_factor_three=False)
mutation('MK6', 'K6_place_form_and_erh_slice_algebra', 'offset 20 instead of 22 fails at D = 1, c = 0', slice_offset=20)


# ==========================================================================
# Suite J.  Custody and statement-interface text pins (needs --root, --v, --w)
# ==========================================================================
SHA = {
    'statements_only/statements_only/FueterPolyaExplicit.lean': '86a32ddbafe5c734f6c135d3c512ee8f8b90f5101b6bbc52ee867118e7df6849',
    'statements_only/statements_only/FueterPolyaConjecture.lean': '6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92',
    'statements_only/statements_only/TorsionConjecture.lean': '0fe297372b47e1874fa39ea69fc89ba00b86e05dd263e9aecac934272276f353',
    'statements_only/statements_only/BogomolovMiyaokaYau.lean': '260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70',
    'statements_only/statements_only/ClassGroupsAndFields.lean': 'f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af',
    'statements_only/statements_only/LangSilvermanConjecture.lean': '2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1',
    'trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveABC.lean': '6a2d2b454bceeb687029a981fb7bbbaa9acbdcc2249794799e371364b87cdc87',
    'trusted_imports/openai_math_0a7d702b/ComparatorChallenges/ExtendedRiemannHypothesis.lean': '871202bd1c397cdce9d8c8a1621c0d3e3414fc2abf8db4759e1e708ee209ef3d',
    'trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveVojta.lean': 'f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e',
    'trusted_imports/openai_math_0a7d702b/ComparatorChallenges/TruncatedVojta.lean': '40579f10fd952a2a24a3642dadcc10ccbeac8b6eb8e855a7f70341d2960b770b',
    'attacks/lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean': '191b6da74422f7bdddfc277c8b59e6c597effea418a3a2e78bd9edfbf4c41c3d',
    'attacks/wave-20/astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md': 'fc6f1640706581b6a2e4056a51e9eedb573a4345937d492ff49d04b44862ed46',
    'attacks/wave-20/carbon_w20_ultrab_seat12_erh_classgroups_fable_r2_and_ls_g2.md': '1a0256017b7f16422c3e1c47d1e71fc82268a5c6e40711a8a843be7c2e5e5843',
}
SHA_V = 'b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a'
SHA_W = '107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7'
ROOT = {'root': None, 'v': None, 'w': None}


def _read(path):
    with open(path, 'rb') as fh:
        return fh.read()


def _lines(path):
    return _read(path).decode('utf-8').split('\n')


def _rp(rel):
    return os.path.join(ROOT['root'], rel)


@check('J', 'J1_sha256_custody')
def j1(c):
    ok = all(hashlib.sha256(_read(_rp(rel))).hexdigest() == h for rel, h in SHA.items())
    ok = ok and hashlib.sha256(_read(ROOT['v'])).hexdigest() == SHA_V
    return ok and hashlib.sha256(_read(ROOT['w'])).hexdigest() == SHA_W


@check('J', 'J2_manuscript_interface_pins')
def j2(c):
    v, w = _lines(ROOT['v']), _lines(ROOT['w'])

    def at(lines, n, text):
        return text in lines[n - 1]
    ok = at(v, 1345, '\\label{thm:obs}') and at(v, 2795, '\\label{lem:thresholds}')
    ok = ok and at(v, 3394, '\\label{aux:elimination}') and at(v, 4149, '\\label{probes:pairing}')
    ok = ok and at(v, 3972, '\\label{probes:full}') and 'Fix an integer $s\\ge2$' in v[1345]
    ok = ok and at(w, 890, '\\label{interface:energy}')
    ok = ok and 'multiplies a degree bound by at most $k$' in w[891]
    ok = ok and 'preserves every upper bound on energy' in w[892]
    return ok and len(v) >= 9427 and len(w) >= 7129


@check('J', 'J3_archive_and_comparator_pins')
def j3(c):
    cg = _lines(_rp('statements_only/statements_only/ClassGroupsAndFields.lean'))
    ls = _read(_rp('statements_only/statements_only/LangSilvermanConjecture.lean')).decode('utf-8')
    fe = _read(_rp('statements_only/statements_only/FueterPolyaExplicit.lean')).decode('utf-8')
    bm = _lines(_rp('statements_only/statements_only/BogomolovMiyaokaYau.lean'))
    tc = _lines(_rp('statements_only/statements_only/TorsionConjecture.lean'))
    abc = _read(_rp('trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveABC.lean')).decode('utf-8')
    erh = _read(_rp('trusted_imports/openai_math_0a7d702b/ComparatorChallenges/ExtendedRiemannHypothesis.lean')).decode('utf-8')
    ev = _read(_rp('trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveVojta.lean')).decode('utf-8')
    ok = 'tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)' in cg[128]
    ok = ok and 'tower 6 ((g + 2) ^ 27)' in cg[89]
    ok = ok and '(2 * finrank ℚ K) ^ ack 32 A.dim' in ls
    ok = ok and c['need_absent'] not in ls and 'QuasiIntegralPoints' not in ls
    ok = ok and 'InjectiveFrom 421' in fe
    ok = ok and 'if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)' in bm[244]
    ok = ok and '(ack 6 (g + 9) * d) ^ ack 6 (g + 9)' in tc[42]
    ok = ok and 'theorem log_radical_bound' in abc and '2 ^ ⌈64000 / η⌉₊' in abc
    ok = ok and 'theorem extended_riemann_hypothesis (K : Type*) [Field K] [NumberField K]' in erh
    ok = ok and 'theorem generalized_riemann_hypothesis' in erh
    return ok and 'theorem solve_correct' in ev and 'Partrec f' in ev


@check('J', 'J4_audited_text_pins')
def j4(c):
    s12 = _read(_rp('attacks/wave-20/carbon_w20_ultrab_seat12_erh_classgroups_fable_r2_and_ls_g2.md')).decode('utf-8')
    r2 = _read(_rp('attacks/wave-20/astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md')).decode('utf-8')
    ok = 'langSilvermanConstant d = ack 32 (d + 1)' in s12 and 'T_5(7(m+4)^4 + g)' in s12
    ok = ok and 'D_4 \\cap S_3 \\cong V_4' in s12
    ok = ok and '\\mathrm{Cl}(\\mathcal O_K)/\\mathrm{Cl}(\\mathcal O_K)^\\ell| = |\\mathrm{Cl}(\\mathcal O_K)[\\ell]|' in s12
    ok = ok and '2^{1.2 \\times 10^8\\, D}' in s12
    ok = ok and 'J=18(2g+1)(n+1)' in r2 and 'outside the local sibling comparator manifest' in r2
    return ok and len(s12.split('\n')) >= 228 and len(r2.split('\n')) >= 2403


@check('J', 'J5_vojta_comparator_shapes')
def j5(c):
    # Theorem A has one proper closed exceptional set; the slope threshold of Theorem B is an
    # infimum over tested subvarieties.  The diagonal argument of Seat #12 concerns the second only.
    tv = _lines(_rp('trusted_imports/openai_math_0a7d702b/ComparatorChallenges/TruncatedVojta.lean'))
    ev = _lines(_rp('trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveVojta.lean'))
    ok = 'theorem truncated_height_inequality' in tv[280]
    ok = ok and '∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ' in tv[286]
    ok = ok and 'def slopeThreshold' in tv[371] and c['tv_threshold'] in tv[372]
    ok = ok and 'theorem height_bound_on_open' in tv[380] and 'c < slopeThreshold π D H' in tv[387]
    return ok and 'theorem solve_correct' in ev[1041] and 'theorem prescribed_correct' in ev[1048]


mutation('MJ1', 'J3_archive_and_comparator_pins', 'the archive has no ack 32 A.dim constant', need_absent='ack 32 A.dim')
mutation('MJ2', 'J5_vojta_comparator_shapes', 'reading the slope threshold as a supremum', tv_threshold='sSup (sSup')


# ==========================================================================
# Runner
# ==========================================================================
def run(cfg, only=None, skip_suites=()):
    res = []
    for suite, cid, fn in CHECKS:
        if suite in skip_suites or (only is not None and cid != only):
            continue
        try:
            ok = bool(fn(cfg))
        except Exception as exc:                    # a crash counts as a failure
            ok = False
            res.append((suite, cid, ok, repr(exc)))
            continue
        res.append((suite, cid, ok, ''))
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', help='repository root (enables Suite J)')
    ap.add_argument('--v', help='path to the pinned Vojta manuscript main.tex')
    ap.add_argument('--w', help='path to the pinned abc manuscript main.tex')
    ap.add_argument('--selftest', action='store_true', help='also run the mutation controls')
    ap.add_argument('--json', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    skip = ()
    if args.root and args.v and args.w:
        ROOT.update(root=args.root, v=args.v, w=args.w)
    else:
        skip = ('J',)
    res = run(dict(P0), skip_suites=skip)
    failed = [r for r in res if not r[2]]
    for suite, cid, ok, note in res:
        print('%s  %s %s' % ('PASS' if ok else 'FAIL', cid, note))
    killed, survived, skipped_m = [], [], []
    if args.selftest:
        for mid, cid, override, note in MUTATIONS:
            suite = [s for s, i, _ in CHECKS if i == cid][0]
            if suite in skip:
                skipped_m.append(mid)
                continue
            cfg = dict(P0)
            cfg.update(override)
            r = run(cfg, only=cid, skip_suites=skip)
            (survived if r[0][2] else killed).append(mid)
            print('%s  %s -> %s (%s)' % ('KILLED  ' if not r[0][2] else 'SURVIVED', mid, cid, note))
    summary = dict(checks=len(res), passed=len(res) - len(failed), failed=[r[1] for r in failed],
                   suites=sorted({r[0] for r in res}), custody=('J' not in skip),
                   mutations=len(killed) + len(survived), killed=len(killed), survived=survived,
                   mutations_skipped=skipped_m, seconds=round(time.time() - t0, 2),
                   python=sys.version.split()[0])
    print(json.dumps(summary, sort_keys=True) if args.json else 'SUMMARY ' + json.dumps(summary, sort_keys=True))
    bad = bool(failed) or bool(survived)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
