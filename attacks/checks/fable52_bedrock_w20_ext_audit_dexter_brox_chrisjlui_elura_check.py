#!/usr/bin/env python3
"""Standalone verifier for the Wave 20 external-research audit of four public repositories.

Report: attacks/wave-20/fable52_bedrock_w20_ext_audit_dexter_brox_chrisjlui_elura.md

Audited pins (public GitHub repositories, exact commits):
  dexter    cole-dexter/absolute-shtuka                      8592013ab8c487141ec169e5a56f1f6f064f9534
  brox      josebrox/Absolute-shtukas-reverse-engineering    a26553bc902baaeecc984869e18ca43cecc0be38
  chrisjlui chrisjlui27/absolute-shtuka-lean                 d4c56c8c7ca16f3889adf93574dc9371fd18a322
  elura     elura172/absolute-shtukas                        119f5db6a45cedb3b10fa32429a0b4dce2e9fd51

The script re-derives or replays concrete claims of all four authors with independent code and
plants adversarial mutations that every check must detect.  It never imports the audited
repositories except in the optional `elura_z3` stage, which loads the pinned Z3 script to
minimise its axiom sets.  Pure standard library; optional extras are detected at run time:
  mpmath (stages brox_size, brox_frey), z3 (stage elura_z3), gp (stage brox_sweep), git + clones (custody).

Usage (run a copy of this file, called check.py below, on the remote compute host; never inside
the Serious Integers checkout):
  python3 -B check.py                         all standalone stages
  python3 -B check.py --stage dexter_ghost    one stage
  python3 -B check.py --ext-root DIR          adds custody + elura_z3 (DIR holds the four clones:
                                              <name>.git bare repositories and <name>/ exports)
  python3 -B check.py --lean-root DIR         adds lean_receipts (DIR holds elan, chrisjlui_build,
                                              dexter_mathlib as prepared for the audit)
  python3 -B check.py --deliv F1 F2 ...       hygiene scan of deliverable files
  python3 -B check.py --json OUT.json         machine-readable tally
Exit status 0 iff no check failed and no planted mutation went undetected.
"""
import argparse
import bisect
import cmath
import hashlib
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import time
from fractions import Fraction as Fr

PINS = {
    'dexter': ('8592013ab8c487141ec169e5a56f1f6f064f9534', '7400b749dd1031722cd6b23151129dc779474def', 443),
    'brox': ('a26553bc902baaeecc984869e18ca43cecc0be38', 'c6a8925da5b1642e0a599bc5cd8ae85872472a24', 457),
    'chrisjlui': ('d4c56c8c7ca16f3889adf93574dc9371fd18a322', '796ede88cb6343dfb198f22b36a5faa864cd2915', 9),
    'elura': ('119f5db6a45cedb3b10fa32429a0b4dce2e9fd51', 'e7e0efc06ad01c666a22a1e633807c306b1ce556', 11),
}
BROX_BRANCH_PINS = {
    'A45': 'ad742051d4e3005e7faf8f459f7cb9d446658b93', 'C39': '3a87dff68e9fc4bae46e994df17c5521a24142a9',
    'E27': '65ef8d73a418d0bf1ed0e43fdadbabb6d37d2030', 'H06': 'fe71dd9a85feb4555cd7dfcdb8b4047f8706126f',
    'W18-baseline': 'a8adec04d058dcc97df31891845b288eeced5bef',
}
BLOBS = {
    'dexter/formal/JetTransfer.lean': 'c1d0fb6029f72455aede4ca31b481f45dd03dd1ca8c2f505fdb1601b37340480',
    'dexter/research/jets/JET-TRANSFER.md': 'bcaaac92796584da647e6a6fc3b5efc503862d88b4dc9271a01c2a870a6b203a',
    'dexter/scripts/check_jet_kernel.py': '29764a0c6752129e5cc495df776f4b85ed46607dfdbc5fa215271c554861166a',
    'brox/BOTTLENECKS.md': '37a3aafb6c3d72d497d6a9136b09da659c184abb1ee1f4179a9a0787966c26aa',
    'brox/INDEPENDENT_RESEARCH.md': '1b0c28d9f15d84926302705eb390e6156c14a5659161f75fb31469865c0b9d15',
    'chrisjlui/QSandbox/QInteger.lean': 'd1ce120d920ac064d24a6a08aa351fa1fffa3acf9f2b532914e150237eef3c96',
    'chrisjlui/QSandbox/NoGo.lean': '2aa3312bd68ae2488901e1a57814b609458a4bcb2d76673f4f44851c94227d98',
    'elura/proofs_z3/verify_theorems.py': 'e3a442badf03ac9ad6631b4d0dd9aec09553d0c94d589f532f4eb4e055dcc53e',
    'elura/docs/monograph_absolute_shtukas.md': 'ddba9998fedd20fae5a8b8d3f84aef0b8d780a4432674f12ae557d452cddddbe',
    'elura/src/moduli_admissibility.py': '2d50ebf17beb7dfb0d1a45f700e2afaa8e1784a31a6ce19e04054569fc25ccae',
}

TALLY = {'pass': 0, 'fail': 0, 'mutation_caught': 0, 'mutation_missed': 0, 'skipped': 0}
FAILS = []
NOTES = []
ARGS = None
RNG = random.Random(20261212)


def ok(cond, label):
    if cond:
        TALLY['pass'] += 1
    else:
        TALLY['fail'] += 1
        FAILS.append(label)
        print('   FAIL  ' + label)
    return bool(cond)


def mut(detected, label):
    """A planted mutation; `detected` must be True (the corresponding check rejects it)."""
    if detected:
        TALLY['mutation_caught'] += 1
    else:
        TALLY['mutation_missed'] += 1
        FAILS.append('MUTATION NOT DETECTED: ' + label)
        print('   MISS  ' + label)
    return bool(detected)


def skip(label):
    TALLY['skipped'] += 1
    print('   SKIP  ' + label)


def note(text):
    NOTES.append(text)
    print('   note  ' + text)


# ----------------------------------------------------------------------------------------------
# elementary number theory
# ----------------------------------------------------------------------------------------------
def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(n + 1) if sieve[i]]


def vp(n, p):
    n = abs(int(n))
    if n == 0:
        return 10 ** 9
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def factor(n):
    n = abs(int(n))
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def rad(n):
    r = 1
    for p in factor(n):
        r *= p
    return r


def squarefree_part(n):
    s = 1 if n > 0 else -1
    for p, e in factor(n).items():
        if e % 2:
            s *= p
    return s


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a, p):
    a %= p
    for y in range(p):
        if y * y % p == a:
            return y
    return None


def crt(residues):
    x, m = 0, 1
    for p, r in residues.items():
        x = x + m * ((r - x) * pow(m, -1, p) % p)
        m *= p
    return x % m, m


# ----------------------------------------------------------------------------------------------
# short Weierstrass arithmetic over Z/M with the complete Renes-Costello-Batina addition law
# (valid for every pair of points whose difference is not a point of exact order two)
# ----------------------------------------------------------------------------------------------
class Exceptional(Exception):
    """The complete law met a pair whose difference has exact order two modulo p."""


def ec_add(P, Q, A, B, M, p=None):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    xy = X1 * Y2 + X2 * Y1
    yz = Y1 * Z2 + Y2 * Z1
    xz = X1 * Z2 + X2 * Z1
    xx, yy, zz = X1 * X2, Y1 * Y2, Z1 * Z2
    t = A * xx + 3 * B * xz - A * A * zz
    s_minus = yy - A * xz - 3 * B * zz
    s_plus = yy + A * xz + 3 * B * zz
    u = 3 * xx + A * zz
    X3 = xy * s_minus - yz * t
    Y3 = u * t + s_plus * s_minus
    Z3 = yz * s_plus + xy * u
    if M:
        out = (X3 % M, Y3 % M, Z3 % M)
        if p and not any(c % p for c in out):
            raise Exceptional()
        return out
    return (X3, Y3, Z3)


def ec_neg(P, M):
    return (P[0], (-P[1]) % M if M else -P[1], P[2])


def ec_mul(n, P, A, B, M, p=None):
    if n < 0:
        return ec_mul(-n, ec_neg(P, M), A, B, M, p)
    R = (0, 1, 0)
    for bit in bin(n)[2:] if n else '':
        R = ec_add(R, R, A, B, M, p)
        if bit == '1':
            R = ec_add(R, P, A, B, M, p)
    return R


def q_norm(P):
    g = math.gcd(math.gcd(P[0], P[1]), P[2])
    return (P[0] // g, P[1] // g, P[2] // g) if g else P


def q_mul(n, P, A, B):
    """[n]P over Q in primitive integer projective coordinates (complete law, no reduction)."""
    R = (0, 1, 0)
    for bit in bin(n)[2:]:
        R = q_norm(ec_add(R, R, A, B, 0))
        if bit == '1':
            R = q_norm(ec_add(R, P, A, B, 0))
    return R


def primitive(P, p):
    return any(c % p for c in P)


def ec_eq(P, Q, mod):
    return ((P[0] * Q[1] - P[1] * Q[0]) % mod == 0 and (P[0] * Q[2] - P[2] * Q[0]) % mod == 0
            and (P[1] * Q[2] - P[2] * Q[1]) % mod == 0)


def depth_at_origin(P, p, cap):
    """p-adic depth of a point congruent to O: valuation of the parameter z = -X/Y (0 if not = O mod p)."""
    if P[1] % p == 0:
        return 0
    return min(vp(P[0], p) if P[0] else cap, cap)


def count_points(A, B, p):
    return 1 + sum(1 + legendre(x * x * x + A * x + B, p) for x in range(p))


def random_lift(A, B, p, M, rng):
    """A point of E(Z/M) with unit y-coordinate, lifted from a random point of E(F_p)."""
    while True:
        x0 = rng.randrange(p)
        y0 = sqrt_mod(x0 ** 3 + A * x0 + B, p)
        if y0:
            break
    x = (x0 + p * rng.randrange(M // p)) % M
    y = y0 if rng.random() < 0.5 else p - y0
    target = (x ** 3 + A * x + B) % M
    for _ in range(M.bit_length()):
        y = (y - (y * y - target) * pow(2 * y, -1, M)) % M
    assert (y * y - target) % M == 0
    return (x, y, 1)


# quadratic Frobenius order R = Z[u]/(u^2 - a u + p); elements are pairs (c, d) = c + d u
def r_mul(x, y, a, p):
    return (x[0] * y[0] - p * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + a * x[1] * y[1])


def r_pow(x, n, a, p):
    out = (1, 0)
    for _ in range(n):
        out = r_mul(out, x, a, p)
    return out


def rows_of(Arow, m, a, p):
    """Rows c_i + d_i u = u^i A for 0 <= i <= m (Dexter's ghost rows)."""
    rows = [Arow]
    for _ in range(m):
        c, d = rows[-1]
        rows.append((-p * d, c + a * d))
    return rows


SHORT = {  # short models y^2 = x^3 - 27 c4 x - 54 c6 of the minimal equations
    '11a1': (-27 * 496, -54 * 20008),
    '37a1': (-27 * 48, -54 * (-216)),
}


# ----------------------------------------------------------------------------------------------
# stage: dexter_rows  (algebra of the transfer classification, JET-TRANSFER (1), (2), (7))
# ----------------------------------------------------------------------------------------------
def stage_dexter_rows():
    cases = 0
    for name, (A, B) in SHORT.items():
        for p in (5, 7, 13, 17, 19):
            a = p + 1 - count_points(A, B, p)
            ok(a * a <= 4 * p, f'{name} p={p}: Hasse bound')
            u, v = (0, 1), (a, -1)
            ok(r_mul(u, v, a, p) == (p, 0), f'{name} p={p}: u v = p')
            for m in range(1, 7):
                Am = r_pow(v, m - 1, a, p)
                rows = rows_of(Am, m, a, p)
                for i in range(m):
                    want = tuple(p ** i * t for t in r_pow(v, m - 1 - i, a, p))
                    ok(rows[i] == want, f'{name} p={p} m={m}: row {i} = p^i v^(m-1-i)')
                ok(rows[m - 1] == (p ** (m - 1), 0) and rows[m] == (0, p ** (m - 1)),
                   f'{name} p={p} m={m}: last pair is p^(m-1)(1,0), p^(m-1)(0,1)  [F^(m-1) s_m = p^(m-1)]')
                cases += 1
            # "Other tests": the least positive integer in v^(m-1) R is p^(m-1) (ordinary) or p^floor(m/2) (a = 0)
            for m in range(1, 8):
                g1 = r_pow(v, m - 1, a, p)
                g2 = r_mul(g1, u, a, p)
                det = abs(g1[0] * g2[1] - g1[1] * g2[0])
                least = det // math.gcd(g1[1], g2[1]) if (g1[1] or g2[1]) else abs(g1[0])
                ok(least == (p ** (m - 1) if a % p else p ** (m // 2)),
                   f'{name} p={p} m={m}: least integer on the first pair is {least} '
                   f'({"ordinary" if a % p else "supersingular"})')
            # s_2(P0,P1) = ([a]P0 - P1, [p]P0, [p]P1)
            ok(rows_of(v, 2, a, p) == [(a, -1), (p, 0), (0, p)], f'{name} p={p}: s_2 rows')
            # ideal membership: p^i | u^i A for all i < m   <=>   A in v^(m-1) R  (exhaustive small box)
            for m in (2, 3):
                g1 = r_pow(v, m - 1, a, p)
                g2 = r_mul(g1, u, a, p)
                det = g1[0] * g2[1] - g1[1] * g2[0]
                agree = True
                for c in range(-p * p, p * p + 1, 1 if p < 7 else 3):
                    for d in range(-p - 2, p + 3):
                        rows = rows_of((c, d), m, a, p)
                        div = all(rows[i][0] % p ** i == 0 and rows[i][1] % p ** i == 0 for i in range(m))
                        # lattice membership of (c, d) in span_Z(g1, g2) by Cramer
                        s = c * g2[1] - d * g2[0]
                        t = g1[0] * d - g1[1] * c
                        member = s % det == 0 and t % det == 0
                        agree = agree and (div == member)
                ok(agree, f'{name} p={p} m={m}: row divisibility <=> A in v^(m-1)R on a box')
            # coefficient test (Lean coefficient_test) on a box: p^i | d_i, d_(i+1)  <=>  p^i | row_i
            ctest = all(((d % n == 0 and (c + a * d) % n == 0) == (c % n == 0 and d % n == 0))
                        for n in (p, p * p) for c in range(-30, 31) for d in range(-30, 31))
            ok(ctest, f'{name} p={p}: coefficient test')
            # mutations
            Abad = r_pow(v, 1, a, p)                      # v^(m-2) at m = 3
            rows = rows_of(Abad, 3, a, p)
            mut(not all(rows[i][0] % p ** i == 0 and rows[i][1] % p ** i == 0 for i in range(3)),
                f'{name} p={p}: A = v^(m-2) must violate the level-m divisibility')
            mut(r_mul(u, (a + 1, -1), a, p) != (p, 0), f'{name} p={p}: wrong trace a+1 must break u v = p')
    # multi-prime tensor ring at S = {163, 181} for y^2 = x^3 + 576 (traces computed below)
    A576, B576 = 0, 576
    tr = {q: q + 1 - count_points(A576, B576, q) for q in (163, 181)}
    ok(count_points(A576, B576, 163) == 189 and count_points(A576, B576, 181) == 189,
       'fixed cubic: #E(F_163) = #E(F_181) = 189')

    def t_mul(x, y):                      # R_163 (x) R_181, basis 1, u1, u2, u1 u2
        out = [0, 0, 0, 0]
        for i in range(4):
            for j in range(4):
                if not x[i] or not y[j]:
                    continue
                e1 = (i & 1) + (j & 1)
                e2 = (i >> 1) + (j >> 1)
                parts1 = {0: [(1, 0)], 1: [(1, 1)], 2: [(-163, 0), (tr[163], 1)]}[e1]
                parts2 = {0: [(1, 0)], 1: [(1, 1)], 2: [(-181, 0), (tr[181], 1)]}[e2]
                for c1, k1 in parts1:
                    for c2, k2 in parts2:
                        out[k1 + 2 * k2] += x[i] * y[j] * c1 * c2
        return out

    def t_pow(x, n):
        out = [1, 0, 0, 0]
        for _ in range(n):
            out = t_mul(out, x)
        return out

    u1, u2 = [0, 1, 0, 0], [0, 0, 1, 0]
    v1, v2 = [tr[163], -1, 0, 0], [tr[181], 0, -1, 0]
    for (r1, r2), want in (((1, 1), 29503), ((1, 2), 5340043), ((2, 3), 163 ** 2 * 181 ** 3)):
        box = t_mul(t_mul(t_pow(u1, r1), t_pow(u2, r2)), t_mul(t_pow(v1, r1), t_pow(v2, r2)))
        ok(box == [want, 0, 0, 0], f'multi-prime (7): final box at shifts {(r1, r2)} is the integer {want}')
    ok(163 * 181 == 29503 and 163 * 181 ** 2 == 5340043, 'JET-TRANSFER numerals 29,503 and 5,340,043')
    mut(t_mul(t_mul(u1, u2), t_mul(v1, [tr[181] + 1, 0, -1, 0])) != [29503, 0, 0, 0],
        'multi-prime: wrong trace at 181 must break the integer final box')
    note(f'dexter_rows: {cases} (curve, prime, order) cases; the minimal multiplier is p^(m-1) for every '
         'curve and prime, i.e. it carries no information about the curve or the point')


# ----------------------------------------------------------------------------------------------
# stage: dexter_ghost  (sufficiency of (1) over the delta-ring Z_p, by actual elliptic arithmetic)
# ----------------------------------------------------------------------------------------------
def stage_dexter_ghost():
    # validate the complete addition law against affine chord/tangent arithmetic over Q
    A, B = Fr(-7), Fr(10)

    def aff_add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        if P[0] == Q[0]:
            if P[1] + Q[1] == 0:
                return None
            lam = (3 * P[0] ** 2 + A) / (2 * P[1])
        else:
            lam = (Q[1] - P[1]) / (Q[0] - P[0])
        x = lam * lam - P[0] - Q[0]
        return (x, lam * (P[0] - x) - P[1])

    P0, Q0 = (Fr(1), Fr(2)), (Fr(3), Fr(4))        # both on y^2 = x^3 - 7x + 10
    assert P0[1] ** 2 == P0[0] ** 3 + A * P0[0] + B and Q0[1] ** 2 == Q0[0] ** 3 + A * Q0[0] + B
    acc_a, acc_p = None, (0, 1, 0)
    good = True
    for k in range(1, 9):
        acc_a = aff_add(acc_a, P0 if k % 2 else Q0)
        addend = P0 if k % 2 else Q0
        num = (int(addend[0] * 1), int(addend[1] * 1), 1)
        acc_p = ec_add(acc_p, num, int(A), int(B), 0)
        if acc_a is None:
            good = good and acc_p[2] == 0
        else:
            good = good and acc_p[2] != 0 and Fr(acc_p[0], acc_p[2]) == acc_a[0] and Fr(acc_p[1], acc_p[2]) == acc_a[1]
    ok(good, 'complete addition law agrees with affine chord/tangent arithmetic over Q (8 mixed steps)')
    dbl = ec_add((1, 2, 1), (1, 2, 1), -7, 10, 0)
    a2 = aff_add(P0, P0)
    ok(Fr(dbl[0], dbl[2]) == a2[0] and Fr(dbl[1], dbl[2]) == a2[1], 'complete law doubles correctly')
    bad = ec_add((1, 2, 1), (3, 4, 1), -7, 11, 0)
    mut(not (bad[2] != 0 and Fr(bad[0], bad[2]) == aff_add(P0, Q0)[0]), 'wrong curve coefficient must change the sum')

    samples = fails_good = resampled = 0
    caught_low = caught_trace = caught_jet = 0
    tried_low = tried_trace = tried_jet = 0
    cells_low, cells_trace = {}, {}
    for name, (A, B) in SHORT.items():
        for p in (5, 7, 13):
            Np = count_points(A, B, p)
            a = p + 1 - Np
            v = (a, -1)
            for m in (1, 2, 3):
                M = p ** (m + 3)

                def ghost_ok(rows, P0_, P1_):
                    Q = [ec_add(ec_mul(c, P0_, A, B, M, p), ec_mul(d, P1_, A, B, M, p), A, B, M, p) for c, d in rows]
                    return all(ec_eq(Q[i + 1], Q[i], p ** (i + 1)) for i in range(len(rows) - 1))

                done = 0
                while done < 8:
                    try:
                        base = random_lift(A, B, p, M, RNG)
                        T = ec_mul(Np, random_lift(A, B, p, M, RNG), A, B, M, p)        # a point of the formal group
                        assert depth_at_origin(T, p, m + 3) >= 1
                        P1 = ec_add(base, T, A, B, M, p)
                        Bfac = (RNG.randrange(-4, 5), RNG.randrange(-4, 5))
                        if Bfac == (0, 0):
                            Bfac = (1, 0)
                        good_rows = rows_of(r_mul(r_pow(v, m - 1, a, p), Bfac, a, p), m, a, p)
                        res_good = ghost_ok(good_rows, base, P1)
                        res_low = res_trace = None
                        if m >= 2:
                            res_low = ghost_ok(rows_of(r_pow(v, m - 2, a, p), m, a, p), base, P1)
                            res_trace = ghost_ok(rows_of(r_pow((a + 1, -1), m - 1, a + 1, p), m, a + 1, p), base, P1)
                        other = random_lift(A, B, p, M, RNG)
                        res_jet = None if ec_eq(other, base, p) else ghost_ok(rows_of((1, 0), 1, a, p), base, other)
                    except Exceptional:
                        resampled += 1
                        continue
                    done += 1
                    samples += 1
                    fails_good += not res_good
                    if res_low is not None:                      # mutation: one power of v too few
                        tried_low += 1
                        caught_low += not res_low
                        cells_low[(name, p, m)] = cells_low.get((name, p, m), 0) + (not res_low)
                        tried_trace += 1                         # mutation: wrong trace in the recursion
                        caught_trace += not res_trace
                        cells_trace[(name, p, m)] = cells_trace.get((name, p, m), 0) + (not res_trace)
                    if res_jet is not None:                      # mutation: the input is not a jet
                        tried_jet += 1
                        caught_jet += not res_jet
    ok(fails_good == 0, f'ghost criterion Q_(i+1) = Q_i mod p^(i+1) holds for all {samples} sampled jets '
                        '(11a1, 37a1; p = 5, 7, 13; m = 1, 2, 3; A in v^(m-1) R)')
    split = [cell for cell in cells_low if cell[:2] == ('11a1', 5)]       # a_5 = 1 and a rational 5-torsion point
    generic = [cell for cell in cells_low if cell not in split]
    mut(all(cells_low[cell] for cell in generic) and len(generic) == 10,
        f'A = v^(m-2): some jet violates the criterion in each of the {len(generic)} generic (curve, p, m) cells '
        f'({caught_low}/{tried_low} samples)')
    mut(all(cells_trace[cell] for cell in generic),
        f'wrong trace: some jet violates the criterion in each generic cell ({caught_trace}/{tried_trace} samples)')
    ok(len(split) == 2 and all(cells_low[cell] == 0 for cell in split),
       '11a1 at the anomalous prime 5: E(Z_5) = Z/5 x formal group, so [p+1-a] maps into depth two and the Z_p slice '
       'cannot see that v^(m-2) is not a transfer (necessity needs the test ring with sigma X = X^p)')
    mut(caught_jet == tried_jet and tried_jet > 0, f'non-jet input rejected in {caught_jet}/{tried_jet} samples')
    note(f'dexter_ghost: {resampled} samples redrawn because the complete law met an exceptional pair')
    note('dexter_ghost: sufficiency of (1) confirmed on Z_p-points of non-CM curves; this delta-ring has trivial '
         'Frobenius, so the test covers only the constant-Frobenius slice of the classification')


# ----------------------------------------------------------------------------------------------
# stage: dexter_mark  (fixed orbit at rank 21; non-CM marks on 37a1; mark test (6))
# ----------------------------------------------------------------------------------------------
def somos_37a1(nmax):
    """Elliptic divisibility sequence of P = (0,0) on y^2 + y = x^3 - x."""
    W = [0, 1, 1, -1, 1]
    for n in range(5, nmax + 1):
        num = W[n - 1] * W[n - 3] + W[n - 2] ** 2
        q, r = divmod(num, W[n - 4])
        assert r == 0
        W.append(q)
    return W


def stage_dexter_mark():
    # (i) the fixed cubic orbit
    x, y = Fr(-15, 4), Fr(183, 8)
    ok(y * y == x ** 3 + 576, 'P = (-15/4, 183/8) lies on Y^2 = X^3 + 576')
    t = (1 - y / 24) / 2
    ok(t == Fr(3, 128) and 3 + 125 == 128, 't(P) = 3/128, the triple 3 + 125 = 128')
    Pq = (-30, 183, 8)
    for p, want_depth in ((163, 1), (181, 2)):
        M = p ** 5
        Np = count_points(0, 576, p)
        ok(Np == 189, f'fixed cubic p={p}: 189 points (odd, so the complete law has no exceptional pairs)')
        rank = None
        for n in range(1, 190):
            R = ec_mul(n, Pq, 0, 576, M)
            if R[2] % p == 0 or (R[0] % p == 0 and R[2] % p != 0):
                rank = n
                break
        ok(rank == 21, f'fixed cubic p={p}: first rank r_p = 21 (first n with [n]P in the boundary mod p)')
        d = depth_at_origin(ec_mul(Np, Pq, 0, 576, M), p, 5)
        ok(d == want_depth, f'fixed cubic p={p}: depth of [p+1-a]P is {want_depth}')
        ok((d >= 2) == (want_depth >= 2), f'mark test (6) p={p}: constant jet in T_2 iff depth >= 2')
        mut(depth_at_origin(ec_mul(Np + 1, Pq, 0, 576, M), p, 5) != want_depth, f'p={p}: multiplier p+2-a must fail')
    # exact rational arithmetic at rank 21: contact depths at 163 and 181, and the size of the full support
    def x_parts(n):
        R = ec_mul(n, Pq, 0, 576, 0)
        g = math.gcd(R[0], R[2])
        return abs(R[0] // g), abs(R[2] // g)
    num21, den21 = x_parts(21)
    for p, want_depth in ((163, 1), (181, 2)):
        contact = vp(num21, p) if num21 % p == 0 else vp(den21, p) // 2
        ok(contact == want_depth, f'rank 21 over Q: contact depth of [21]P with the boundary at {p} is {want_depth}')
    new = num21 * den21
    for q in (2, 3):
        while new % q == 0:
            new //= q
    old = 1
    for n in (1, 3, 7):
        a_, b_ = x_parts(n)
        old *= a_ * b_
    g = math.gcd(new, old)
    while g > 1:
        new //= g
        g = math.gcd(new, old)
    ok(new % (163 * 181 ** 2) == 0 and len(str(new)) > 40,
       f'rank 21: 163 * 181^2 divides the primitive part of x([21]P), which has {len(str(new))} digits')
    note(f'dexter_mark: 163 and 181 are a pair of primes of first rank 21, not all of them; the full rank-21 support '
         f'is a {len(str(new))}-digit integer, so 29,503 and 5,340,043 are the multipliers of that pair only')
    # (ii) a non-CM curve: 37a1, P = (0,0); contact data from the elliptic divisibility sequence
    NMAX, PMAX = 640, 600
    W = somos_37a1(NMAX)
    ok([abs(w) for w in W[1:22]] == [1, 1, 1, 1, 2, 1, 3, 5, 7, 4, 23, 29, 59, 129, 314, 65, 1529, 3689, 8209,
                                     16264, 83313], '37a1: first 21 terms of the divisibility sequence')
    A, B = SHORT['37a1']
    high, anomalous, checked, mult_checked = [], [], 0, 0
    law = True
    mark = True
    cross = cross_n = 0
    for p in primes_upto(PMAX):
        if p < 5 or p == 37:
            continue
        Np = 1 + sum(1 + legendre(4 * xx ** 3 - 4 * xx + 1, p) for xx in range(p))
        r = next(n for n in range(1, NMAX + 1) if W[n] % p == 0)
        kappa = vp(W[r], p)
        checked += 1
        ok(Np % r == 0, f'37a1 p={p}: rank of apparition {r} divides #E(F_p) = {Np}')
        if kappa >= 2:
            high.append((p, r, kappa))
        if Np == p:
            anomalous.append(p)
        for k in range(2, 8):                         # depth law v_p(W_(k r)) = v_p(W_r) + v_p(k)
            if k * r <= NMAX:
                law = law and vp(W[k * r], p) == kappa + vp(k, p)
                mult_checked += 1
        if Np <= NMAX:                                # mark test (6): depth of [p+1-a]P
            mark = mark and vp(W[Np], p) == kappa + vp(Np // r, p)
        if Np % 2 == 1 and p <= 200:                  # independent group-law route
            M = p ** 5
            d = depth_at_origin(ec_mul(r, (0, 108, 1), A, B, M), p, 5)
            cross_n += 1
            cross += d == kappa
    ok(law, f'37a1: depth law at multiples of the rank ({mult_checked} cases, primes 5..{PMAX})')
    ok(mark, '37a1: depth of [p+1-a]P equals contact depth plus v_p((p+1-a)/r_p), including anomalous primes')
    ok(cross == cross_n and cross_n > 10, f'37a1: divisibility-sequence depths agree with the group law ({cross}/{cross_n})')
    ok([h[0] for h in high] == [179, 593], f'37a1: high-power contacts for 5 <= p <= {PMAX} are exactly p = 179, 593 '
                                           f'(found {high})')
    ok(53 in anomalous, '37a1: 53 is anomalous')
    mut(vp(W[81 + 1], 179) != 2, '37a1: neighbouring index must not carry the 179^2 contact')
    # the 53-adic family y^2 + y = x^3 + A x with mark (0,0) (JET-TRANSFER table, HIGHER-KS table): short model
    # Y^2 = X^3 + 1296 A X + 11664 with mark (0, 108); 53 is anomalous for every A = -1 mod 53
    p53, depths = 53, {}
    for coeff in (-1, 1271, 105204, 7549054, 133294):
        A53, B53 = 1296 * coeff, 11664
        n53 = count_points(A53 % p53, B53 % p53, p53)
        depths[coeff] = depth_at_origin(ec_mul(n53, (0, 108, 1), A53, B53, p53 ** 8), p53, 8)
        ok(n53 == p53 and coeff % p53 == p53 - 1, f'53-adic family A = {coeff}: A = -1 mod 53 and #E(F_53) = 53 (anomalous)')
    ok(depths == {-1: 1, 1271: 2, 105204: 3, 7549054: 4, 133294: 2},
       f'53-adic family: depth of [53](0,0) is {depths}; the mark lies in T_3 only for A = 105204 among the four '
       'tabulated coefficients, as in the JET-TRANSFER table')
    mut(depths[133294] < 3, '53-adic family: the Frobenius-lifting coefficient 133294 must not keep the mark at level 3')
    # constructed high-power contact on 11a1: the mark [p^j]A0 has contact level >= j + 1
    A11, B11 = SHORT['11a1']
    p = 7
    Np = count_points(A11, B11, p)
    M = p ** 8
    A0 = ec_mul(2 ** vp(Np, 2), random_lift(A11, B11, p, M, RNG), A11, B11, M)
    d0 = depth_at_origin(ec_mul(Np, A0, A11, B11, M), p, 8)
    lv = [depth_at_origin(ec_mul(Np, ec_mul(p ** j, A0, A11, B11, M), A11, B11, M), p, 8) for j in range(4)]
    ok(d0 >= 1 and all(lv[j] == min(d0 + j, 8) for j in range(4)), f'11a1 p=7: marks [p^j]A0 have levels {lv}')
    note(f'dexter_mark: {checked} good primes of 37a1; the levels m_p in (7) are read off the mark, i.e. off the '
         'p-adic valuation of the divisibility sequence at its rank of apparition')


# ----------------------------------------------------------------------------------------------
# stage: dexter_bad  (bad primes are outside the theorem, and the formulas fail there)
# ----------------------------------------------------------------------------------------------
def gen_add(P, Q, ai, p):
    a1, a2, a3, a4, a6 = ai
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2 + a1 * x2 + a3) % p == 0:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) * pow(2 * y1 + a1 * x1 + a3, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
    return (x3, (-(lam + a1) * x3 - (y1 - lam * x1) - a3) % p)


def gen_order(P, ai, p, bound):
    R, n = P, 1
    while R is not None and n <= bound:
        R = gen_add(R, P, ai, p)
        n += 1
    return n


def nonsingular_points(ai, p):
    a1, a2, a3, a4, a6 = ai
    pts, sing = [], []
    for x in range(p):
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % p == 0:
                fx = (a1 * y - 3 * x * x - 2 * a2 * x - a4) % p
                fy = (2 * y + a1 * x + a3) % p
                (sing if fx == 0 and fy == 0 else pts).append((x, y))
    return pts, sing


def stage_dexter_bad():
    # 11a1 at the split multiplicative prime 11
    ai, p = (0, -1, 1, -10, -20), 11
    pts, sing = nonsingular_points(ai, p)
    ap = p - (len(pts) + len(sing))
    ok(sing == [(5, 5)] and ap == 1, '11a1 mod 11: node at (5,5), a_11 = 1')
    orders = sorted({gen_order(P, ai, p, 40) for P in pts})
    ok(len(pts) + 1 == 10 and all(10 % o == 0 for o in orders) and 10 in orders,
       f'11a1 mod 11: nonsingular group is cyclic of order p - a_p = 10 (orders {orders})')
    P = next(P for P in pts if gen_order(P, ai, p, 40) == 10)
    R = None
    for _ in range(p + 1 - ap):
        R = gen_add(R, P, ai, p)
    ok(R is not None, '11a1 mod 11: [p+1-a_p] does not kill the nonsingular group, so (6) has no meaning there')
    ok(all(pow(g, p, p) == g for g in range(1, p)) and (p * p - ap * p + p) % (p - 1) != 0,
       'split torus: Frobenius is [p] and u^2 - a_p u + p = p(p+1-a_p) is not zero on it')
    # an additive prime >= 5: y^2 = x^3 + 5 at 5 (cusp)
    ai, p = (0, 0, 0, 0, 5), 5
    pts, sing = nonsingular_points(ai, p)
    ok(sing == [(0, 0)] and len(pts) + 1 == p and all(gen_order(P, ai, p, 20) == p for P in pts),
       'y^2 = x^3 + 5 mod 5: cusp, nonsingular group of order p (not p + 1 - a_p = 6)')
    # 37a1 at the nonsplit multiplicative prime 37
    ai, p = (0, 0, 1, -1, 0), 37
    pts, sing = nonsingular_points(ai, p)
    ok(sing == [(5, 18)] and len(pts) + 1 == p + 1, '37a1 mod 37: node at (5,18), nonsplit, group of order p + 1')
    mut(len(nonsingular_points((0, -1, 1, -10, -20), 13)[1]) == 0, '11a1 has no singular point at the good prime 13')
    # non-CM curves with additive reduction at a prime >= 5 and a point of infinite order (exact arithmetic over Q)
    def contact_table(A, B, P, p, nmax):
        """For n = 1..nmax: 'O' with its depth if [n]P reduces to the origin, 'sing' if it reduces to the
        singular point, 'ns' otherwise."""
        out = []
        for n in range(1, nmax + 1):
            R = q_mul(n, P, A, B)
            if R[2] % p == 0:
                out.append(('O', vp(R[0], p)))
            elif R[0] % p == 0 and R[1] % p == 0:
                out.append(('sing', 0))
            else:
                out.append(('ns', 0))
        return out

    # 392f1: y^2 = x^3 - 7x + 7, P = (1,1); Kodaira type II at 7, Tamagawa number 1; j is not a CM value
    A, B, P, p = -7, 7, (1, 1, 1), 7
    ok(P[1] ** 2 == P[0] ** 3 + A * P[0] + B and A % p == 0 and B % p == 0 and vp(A, p) == 1,
       '392f1: P = (1,1) lies on y^2 = x^3 - 7x + 7, which is minimal with a cusp at 7')
    ok(Fr(1728 * 4 * A ** 3, 4 * A ** 3 + 27 * B * B) == Fr(48384), '392f1: j = 48384 is not one of the 13 rational CM values')
    pts, sing = nonsingular_points((0, 0, 0, A, B), p)
    ap = p - (len(pts) + len(sing))
    ok(sing == [(0, 0)] and len(pts) + 1 == p and ap == 0, '392f1 mod 7: cusp, a_7 = 0, nonsingular group of order 7')
    tab = contact_table(A, B, P, p, 50)
    first = next(n for n, t in enumerate(tab, 1) if t[0] == 'O')
    ok(first == p and (p + 1 - ap) % first != 0 and tab[p + 1 - ap - 1][0] == 'ns',
       '392f1 at 7: the first rank of P is 7 = p, and [p+1-a_p]P = [8]P is not in the kernel of reduction: the mark '
       'test (6) is false at an additive prime')
    ok(tab[6][1] == 1 and tab[48][1] == 2 and all(tab[n - 1] == ('O', 1) for n in (14, 21, 28)),
       '392f1 at 7: contact depths 1 at n = 7, 14, 21, 28 and 2 at n = 49 (the additive formal group law)')
    for q in (5, 11, 13):
        Nq = count_points(A, B, q)
        ok(q_mul(Nq, P, A, B)[2] % q == 0, f'392f1 at the good prime {q}: [p+1-a_p]P = [{Nq}]P does reduce to the origin')
    mut(first != p + 1 - ap, '392f1 at 7: the good-prime multiplier p+1-a_p is not the first rank')
    # 175a1: y^2 + y = x^3 - x^2 + 2x - 2, P = (2,2); short model below; Kodaira type III at 5, Tamagawa number 2
    b2_, c4_, c6_, _ = brox_invariants((0, -1, 1, 2, -2))
    A, B, p = -27 * c4_, -54 * c6_, 5
    P = (36 * 2 + 3 * b2_, 108 * (2 * 2 + 1), 1)
    ok((A, B, P) == (2160, -54000, (60, 540, 1)) and P[1] ** 2 == P[0] ** 3 + A * P[0] + B
       and vp(A, p) == 1 and vp(B, p) == 3, '175a1: short model y^2 = x^3 + 2160x - 54000 with P = (60, 540); '
                                            'v_5(A) = 1, v_5(B) = 3 (type III)')
    tab = contact_table(A, B, P, p, 30)
    first = next(n for n, t in enumerate(tab, 1) if t[0] == 'O')
    ok(all(tab[n - 1][0] == 'sing' for n in range(1, 31, 2)) and first == 10 and 6 % first != 0,
       '175a1 at 5: every odd multiple of P reduces to the cusp, and the first rank is 10 = (Tamagawa number) * p, '
       'not a divisor of p + 1 - a_p = 6')
    ok(tab[9] == ('O', 2) and tab[19] == ('O', 2) and tab[29] == ('O', 2),
       '175a1 at 5: the first contact already has depth 2 (a square contact at a conductor prime)')
    mut(not all(t[0] != 'sing' for t in tab), '175a1 at 5: P does leave the identity component')
    note('dexter_bad: conductor primes are excluded by hypothesis and the order R_p degenerates there; '
         'the construction is silent exactly where conductor exponents live (multiplicative: 11a1, 37a1; additive '
         'non-CM: 392f1 at 7, 175a1 at 5; additive CM: y^2 = x^3 + 5 at 5)')


# ----------------------------------------------------------------------------------------------
# stage: dexter_sol  (comparison with the Frobenius-carrier classification)
# ----------------------------------------------------------------------------------------------
def f2_rank(discs):
    """Rank over F_2 of the classes of squarefree integers in Q^*/(Q^*)^2, i.e. log_2 of the degree of the
    compositum of the quadratic fields Q(sqrt(d))."""
    basis = {}
    for d in discs:
        vec = set(factor(d))
        if d < 0:
            vec.add(-1)
        while vec:
            piv = max(vec)
            if piv not in basis:
                basis[piv] = frozenset(vec)
                break
            vec ^= basis[piv]
    return len(basis)


def stage_dexter_sol():
    out = {}
    for name, (A, B) in list(SHORT.items()) + [('cm576', (0, 576))]:
        fields = {}
        for p in primes_upto(200):
            if p < 5 or (name == '11a1' and p == 11) or (name == '37a1' and p == 37):
                continue
            a = p + 1 - count_points(A, B, p)
            if name == 'cm576' and a == 0:
                continue                                  # supersingular primes of the CM curve
            fields.setdefault(squarefree_part(a * a - 4 * p), []).append(p)
        out[name] = fields
    ok(list(out['cm576']) == [-3], 'CM cubic: every ordinary Frobenius order lies in Q(sqrt(-3)) (one carrier field)')
    n11, n37 = len(out['11a1']), len(out['37a1'])
    ok(n11 >= 20 and n37 >= 20, f'non-CM: the Frobenius orders R_p span {n11} (11a1) and {n37} (37a1) distinct '
                                'quadratic fields for p < 200')
    ok(all(d < 0 for d in out['11a1']) and all(d < 0 for d in out['37a1']), 'all R_p are imaginary quadratic (Hasse)')
    # a commutative algebra containing R_p for all p < 200 contains the multiquadratic compositum of their fields
    r11, r37 = f2_rank(out['11a1']), f2_rank(out['37a1'])
    ok(r11 >= 20 and r37 >= 20, f'non-CM: the discriminant classes have F_2-rank {r11} (11a1) and {r37} (37a1); a '
                                f'commutative algebra containing every R_p with p < 200 has rank >= 2^{min(r11, r37)}')
    seen = {name: [len([d for d, ps in out[name].items() if min(ps) < bound]) for bound in (50, 100, 200)]
            for name in ('11a1', '37a1')}
    ok(all(c[0] < c[1] < c[2] for c in seen.values()),
       f'non-CM: the number of distinct Frobenius fields grows with the bound p < 50, 100, 200: {seen}')
    ok(f2_rank(out['cm576']) == 1 and f2_rank([-1, 2, -2, 3, 6, -6]) == 3,
       'rank routine: the CM cubic has rank 1, and the classes -1, 2, -2, 3, 6, -6 span rank 3')
    mut(not (len(out['cm576']) >= 20), 'the CM cubic, put through the many-fields test, must fail it')
    note('dexter_sol: consistent with the carrier classification: a finite flat Z-algebra with Frobenius lifts at '
         'almost all primes has commutative semisimple part with abelian splitting field, hence finitely many '
         'quadratic subfields, so it cannot contain infinitely many of the R_p of a non-CM curve; the jet spaces '
         'are positive-dimensional group schemes outside the scope of that classification')


# ----------------------------------------------------------------------------------------------
# stage: dexter_ksheight  (the tower example of KS-HEIGHT: the norm saving is paid in the discriminant)
# ----------------------------------------------------------------------------------------------
def stage_dexter_ksheight():
    a, b, c = 3, 125, 128
    R = rad(a * b * c)
    ok(R == 30 and Fr(c, R) == Fr(64, 15), 'x = 3/128: least norm c/R = 64/15 over Q')
    norms = []
    for n in range(0, 6):
        d = 2 ** n
        v2disc = n * d + d - 1                          # v_2 disc(X^d - 2) = v_2(d^d 2^(d-1))
        ok(vp(d ** d * 2 ** (d - 1), 2) == v2disc, f'K_{n} = Q(2^(1/{d})): v_2(disc) = n d + d - 1')
        norm = Fr(c, 15 * 2 ** (n + 1))                 # radical 15 * 2^(1/d) times the different 2^((n d + d - 1)/d)
        norms.append(norm)
        saving = math.log(Fr(64, 15) / norm)
        cost = v2disc / d * math.log(2)
        ok(saving <= cost + 1e-12, f'n={n}: norm saving {saving:.4f} <= root discriminant cost {cost:.4f}')
        ok(Fr(v2disc + 1, d) == n + 1, f'n={n}: (v_2(disc) + 1)/d = n + 1 (radical plus different exponent)')
    ok(norms[:3] == [Fr(64, 15), Fr(32, 15), Fr(16, 15)], 'KS-HEIGHT numerals 64/15, 32/15, 16/15')
    mut(Fr(c, 15 * 2 ** 2) != Fr(64, 15), 'dropping the different term must change the n = 1 norm')
    note('dexter_ksheight: each halving of the norm is matched by log 2 of root discriminant; same shape as the '
         'depth-n absorption E_m/m <= D_K/(2m) + O_n(1) of our Wave 20 audit')


# ----------------------------------------------------------------------------------------------
# stage: brox_size  (independent recomputation of the arithmetic Hodge extension size)
# ----------------------------------------------------------------------------------------------
def brox_invariants(ai):
    a1, a2, a3, a4, a6 = ai
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return b2, c4, c6, disc


def brox_alpha(ai, mp, variant=''):
    """Return (alpha, A) for a Weierstrass equation over Z with real period lattice of area A:
    alpha = -b2/12 - (pi^2 / (3 Omega_1^2)) E_2^*(tau) is the coefficient of the harmonic lift."""
    b2, c4, c6, disc = brox_invariants(ai)
    j = mp.mpf(c4) ** 3 / disc
    nterm = 900

    def eis(q):
        e2 = e4 = e6 = mp.mpf(0)
        qn = mp.mpf(1)
        prod = mp.mpf(1)
        for n in range(1, nterm):
            qn *= q
            if abs(qn) < mp.mpf(10) ** (-mp.mp.dps - 8):
                break
            t = qn / (1 - qn)
            e2 += n * t
            e4 += n ** 3 * t
            e6 += n ** 5 * t
            prod *= (1 - qn) ** 24
        E2, E4, E6 = 1 - 24 * e2, 1 + 240 * e4, 1 - 504 * e6
        return E2, E4, E6, q * prod                      # Delta = q prod (1 - q^n)^24, no cancellation

    sign = 1 if disc > 0 else -1

    def jof(t):
        _, E4, _, D = eis(sign * mp.exp(-2 * mp.pi * t))
        return E4 ** 3 / D

    lo, hi = (mp.mpf(1), mp.mpf(30)) if disc > 0 else (mp.mpf(1) / 2, mp.mpf(30))
    # j is monotone on the principal half-line: increasing in t for sign +, decreasing for sign -
    for _ in range(4 * mp.mp.dps if c6 else 0):
        mid = (lo + hi) / 2
        if (jof(mid) < j) == (sign > 0):
            lo = mid
        else:
            hi = mid
    t = (lo + hi) / 2 if c6 else lo                        # j = 1728 is the end point (a double point of j)
    E2, E4, E6, D = eis(sign * mp.exp(-2 * mp.pi * t))
    if c6 and (E6 > 0) != (c6 > 0):                        # the other real structure of the same j
        t = 1 / t if disc > 0 else 1 / (4 * t)
        E2, E4, E6, D = eis(sign * mp.exp(-2 * mp.pi * t))
    scale2 = (mp.mpf(disc) / D) ** (mp.mpf(1) / 6)         # (2 pi / Omega)^2
    tol = mp.mpf(10) ** (-25)
    assert abs(scale2 ** 2 * E4 - c4) < tol * max(1, abs(c4)), 'c4 normalisation'
    assert abs(scale2 ** 3 * E6 - c6) < tol * max(1, abs(c6)), 'c6 normalisation'
    omega2 = 4 * mp.pi ** 2 / scale2                       # Omega_1^2
    if variant == 'period':
        omega2 = 4 * omega2
    area = omega2 * t
    e2star = E2 - (0 if variant == 'holomorphic' else 3 / (mp.pi * t))
    alpha = -mp.mpf(b2) / 12 - mp.pi ** 2 / (3 * omega2) * e2star
    return alpha, area


def brox_size(ai, N, mp, variant=''):
    """Return (s, d_E, m_nearest, alpha, A) for a semistable curve of squarefree conductor N."""
    b2, c4, c6, disc = brox_invariants(ai)
    alpha, area = brox_alpha(ai, mp, variant)
    res = {}
    for p in factor(N):
        _, sing = nonsingular_points(ai, p)
        assert len(sing) == 1, 'semistable minimal model: one node'
        res[p] = (sing[0][0] if variant == 'sign' else -sing[0][0]) % p
        if p > 3:                                          # Brox AHE2: 12 r - b2 = c6/c4 mod p
            assert variant == 'sign' or (12 * res[p] - b2 - c6 * pow(c4, -1, p)) % p == 0
    r, mod = crt(res)
    assert mod == N
    frac = (alpha + r) / N
    k = mp.nint(frac)
    dE = abs(frac - k)
    m_near = r - int(k) * N
    s = mp.log(area * N * dE / mp.pi)
    return s, dE, m_near, alpha, area


def stage_brox_size():
    try:
        import mpmath as mp
    except ImportError:
        skip('brox_size: mpmath not available')
        return
    mp.mp.dps = 40
    cert = {'11a1': ((0, -1, 1, -10, -20), 11, '1.090264801924', '1.090264801925', 6),
            '37a1': ((0, 0, 1, -1, 0), 37, '2.434888265457', '2.434888265458', 32)}
    vals = {}
    for name, (ai, N, lo, hi, rwant) in cert.items():
        s, dE, m_near, alpha, area = brox_size(ai, N, mp)
        vals[name] = (s, dE, alpha, area)
        ok(mp.mpf(lo) <= s <= mp.mpf(hi), f'{name}: s(U) = {mp.nstr(s, 15)} lies in the certified interval [{lo}, {hi}]')
        ok(m_near == -5 and m_near % N == rwant, f'{name}: nearest admissible coefficient m = -5, residue r = {rwant}')
        ok(dE <= mp.mpf(1) / 2, f'{name}: d_E = {mp.nstr(dE, 8)} <= 1/2  (the bound 2 h_F + s <= log N - log 2 pi)')
        hF = -mp.log(area) / 2
        ok(abs(s - (mp.log(N) + mp.log(dE) - 2 * hF - mp.log(mp.pi))) < mp.mpf(10) ** (-30),
           f'{name}: s = log N + log d_E - 2 h_F - log pi')
        for variant, label in (('sign', 'r = +x_p instead of -x_p'), ('holomorphic', 'E_2 instead of E_2^*'),
                               ('period', 'period doubled')):
            s_bad = brox_size(ai, N, mp, variant)[0]
            mut(not (mp.mpf(lo) <= s_bad <= mp.mpf(hi)), f'{name}: {label} must leave the certified interval')
    s11, dE11, alpha11, area11 = vals['11a1']
    ok(area11 < mp.mpf('1.852') and abs(alpha11) < mp.mpf('0.048'), 'AHE31 inputs for 11a1: A < 1.852, |alpha| < 0.048')
    # AHE31: the root of X^11 - 6 is an admissible nonrational coefficient of small norm
    ok(pow(6, 11, 11) == 6 and all(math.comb(11, k) % 11 == 0 for k in range(1, 11)),
       'X^11 - 6 = (X - 6)^11 mod 11, so every root reduces to r_11 = 6')
    small = area11 / mp.pi * mp.sqrt(mp.mpf(6) ** (mp.mpf(2) / 11) + alpha11 ** 2)
    ok(small < mp.mpf('0.722') and mp.exp(s11) > mp.mpf('2.97'),
       f'AHE31 at 11a1: nonrational lift norm {mp.nstr(small, 6)} < 0.722 while the rational minimum is {mp.nstr(mp.exp(s11), 6)}')
    rd = 11 * mp.mpf(6) ** (mp.mpf(10) / 11)
    ok(mp.exp(s11) / rd ** 2 <= small, 'AHE30 lower bound S_Q / rd(K)^2 <= S_K is consistent with the example')
    mut(not (area11 / mp.pi * mp.sqrt(mp.mpf(6) ** 2 + alpha11 ** 2) < mp.mpf('0.722')),
        'the rational lift m = 6 itself is not small')
    # controls outside the semistable domain: for CM curves the harmonic lift is rational, here even integral
    cm = (('y^2 + xy = x^3 - x^2 - 2x - 1 (j = -3375)', (1, -1, 0, -2, -1), 0),
          ('y^2 + y = x^3 - x^2 - 7x + 10 (j = -32768)', (0, -1, 1, -7, 10), 1),
          ('y^2 = x^3 + 4x^2 + 2x (j = 8000)', (0, 4, 0, 2, 0), -1),
          ('y^2 + y = x^3 - 38x + 90 (j = -884736)', (0, 0, 1, -38, 90), 2),
          ('y^2 + y = x^3 - 30x + 63 (j = -12288000)', (0, 0, 1, -30, 63), 2),
          ('y^2 = x^3 - 15x + 22 (j = 54000)', (0, 0, 0, -15, 22), 1),
          ('y^2 + y = x^3 (j = 0)', (0, 0, 1, 0, 0), 0), ('y^2 = x^3 + 1 (j = 0)', (0, 0, 0, 0, 1), 0),
          ('y^2 = x^3 - x (j = 1728)', (0, 0, 0, -1, 0), 0), ('y^2 = x^3 + x (j = 1728)', (0, 0, 0, 1, 0), 0))
    cm_ok = True
    for label, ai, want in cm:
        al = brox_alpha(ai, mp)[0]
        cm_ok = cm_ok and abs(al - want) < mp.mpf(10) ** (-30)
    ok(cm_ok, f'CM controls: the harmonic coefficient alpha is a rational integer for all {len(cm)} CM models '
              f'(values {[c[2] for c in cm]}), so the Hodge splitting is integral there')

    def rational_gap(x, dmax):
        return min(abs(x - mp.nint(x * d) / d) for d in range(1, dmax + 1))

    ok(rational_gap(vals['11a1'][2], 300) > mp.mpf(10) ** (-7) and rational_gap(vals['37a1'][2], 300) > mp.mpf(10) ** (-7),
       'non-CM controls: alpha(11a1) and alpha(37a1) are not within 1e-7 of any rational of denominator <= 300')
    mut(abs(brox_alpha((0, 0, 0, -15, 22), mp, 'holomorphic')[0] - 1) > mp.mpf(10) ** (-6),
        'CM control: with E_2 in place of E_2^* the coefficient is no longer the integer 1')
    # AHE3 (H line): the semistable family E_n : y^2 + y = x^3 - n x, 3 not dividing n
    fam = {}
    with mp.workdps(110):                                  # j tends to 1728, a double point of j: work at double precision
        for n in (1, 2, 4, 5, 8, 10, 11, 100, 1000, 10 ** 4, 10 ** 5):
            al, ar = brox_alpha((0, 0, 1, -n, 0), mp)
            fam[n] = (al * n, ar * mp.sqrt(n))
    ok(all(abs(x) < 1 and mp.mpf(1) < y < 12 for x, y in fam.values())
       and abs(fam[10 ** 5][0] / fam[10 ** 4][0] - 1) < mp.mpf('0.01') and abs(fam[10 ** 5][1] / fam[10 ** 4][1] - 1) < mp.mpf('0.01'),
       f'AHE3: on E_n the products n alpha_n and sqrt(n) A_n converge (to {mp.nstr(fam[10 ** 5][0], 6)} and {mp.nstr(fam[10 ** 5][1], 6)})')
    gap6 = {n: mp.log(abs(x) / (mp.pi * y * y)) for n, (x, y) in fam.items()}
    ok(all(mp.mpf('-7.4') < g < mp.mpf('-7.2') for g in gap6.values()) and abs(gap6[10 ** 5] - gap6[10 ** 4]) < mp.mpf(10) ** (-6),
       f'AHE3: without the conductor condition s(L) + 6 h_F = log(|alpha_n| / (pi A_n^2)) converges (to {mp.nstr(gap6[10 ** 5], 6)}), so s(L) = -6 h_F + O(1)')
    fam_ok = True
    for n in (2, 4, 5, 8, 10, 11):                         # 4n - 3 prime: the node there has x = 1/2
        disc = 64 * n ** 3 - 27
        Nn = rad(disc)
        s_n, dE_n, m_n, al_n, ar_n = brox_size((0, 0, 1, -n, 0), Nn, mp)
        fam_ok = fam_ok and (2 * m_n + 1) % (4 * n - 3) == 0 and abs(m_n) >= 2 * n - 2 and mp.exp(s_n) >= mp.sqrt(n)
    ok(fam_ok, 'AHE3: when 4n - 3 is prime every admissible coefficient has 2m + 1 = 0 mod 4n - 3, |m| >= 2n - 2 and exp s(U) >= sqrt(n) (n = 2, 4, 5, 8, 10, 11)')
    mut(abs(fam[10 ** 5][0]) > mp.mpf(10) ** (-3), 'AHE3: n alpha_n does not tend to 0, so the exponent 6 is exact for this family')
    note('brox_size: both certified sizes reproduced to 12 digits by an independent route (j-inversion on the real '
         'locus, Lambert series, node residues by exhaustive search); for the CM models tested alpha is a rational '
         'integer, the degenerate case that the semistable domain over Q excludes')


# ----------------------------------------------------------------------------------------------
# stage: brox_frey  (the lower size bound on semistable Frey curves of high-quality abc triples)
# ----------------------------------------------------------------------------------------------
FREY_TRIPLES = [
    (1, 3 ** 2 * 7, 2 ** 6),
    (1, 2 ** 4 * 5, 3 ** 4),
    (3, 5 ** 3, 2 ** 7),
    (1, 2 ** 5 * 3 * 5 ** 2, 7 ** 4),
    (7 ** 3, 3 ** 10, 2 ** 11 * 29),
    (239, 5 ** 8 * 17 ** 3, 2 ** 10 * 37 ** 4),
    (283, 5 ** 11 * 13 ** 2, 2 ** 8 * 3 ** 8 * 17 ** 3),
    (11 ** 2, 3 ** 2 * 5 ** 6 * 7 ** 3, 2 ** 21 * 23),
    (5 ** 3, 2 ** 9 * 3 ** 17 * 13 ** 2, 11 ** 5 * 17 * 31 ** 3 * 137),
    (13 * 19 ** 6, 2 ** 30 * 5, 3 ** 13 * 11 ** 2 * 31),
    (19 * 1307, 7 * 29 ** 2 * 31 ** 8, 2 ** 8 * 3 ** 22 * 5 ** 4),
    (3 ** 18 * 23 * 2269, 17 ** 3 * 29 * 31 ** 8, 2 ** 10 * 5 ** 2 * 7 ** 15),
]


def frey_model(a, b, c):
    """Minimal semistable model y^2 + xy = x^3 + ((B-A-1)/4) x^2 - (AB/16) x of the Frey curve
    y^2 = x (x - A)(x + B), where A + B + C = 0 is the signed triple with 16 | B and A = 3 mod 4."""
    signed = [a, b, -c]
    if [t for t in signed if t % 2][0] % 4 != 3:
        signed = [-t for t in signed]
    even = [t for t in signed if t % 2 == 0]
    odd = [t for t in signed if t % 2]
    assert len(even) == 1 and even[0] % 16 == 0 and odd[0] % 4 == 3
    A, B = odd[0], even[0]
    return (1, (B - A - 1) // 4, 0, -(A * B) // 16, 0), A, B, -A - B


def frey_residue(ai, A, B, C, p):
    """r = -x(node) mod p on the minimal model: the colliding roots of x (x - A)(x + B) are 0 (p | AB) or A (p | C)."""
    if p == 2:
        red = tuple(t % 2 for t in ai)
        return (-nonsingular_points(red, 2)[1][0][0]) % 2
    x_old = A if C % p == 0 else 0
    return (-x_old * pow(4, -1, p)) % p


AHE_CERTIFIED = [   # Brox AHE15 and AHE21 (H line): certified intervals, for log size or for the size itself
    ((1, 512, 513), 'log', '-5.036574353390', '-5.036574353389'),
    ((243, 1805, 2048), 'log', '-3.999239314902', '-3.999239314901'),
    ((625, 2048, 2673), 'log', '-2.095954088538', '-2.095954088537'),
    ((1, 3887, 3888), 'log', '-1.899762478519', '-1.899762478518'),
    ((23, 2025, 2048), 'log', '-1.308700691756', '-1.308700691755'),
    ((11, 3125, 3136), 'log', '-0.442004773687', '-0.442004773686'),
    ((1, 80, 81), 'log', '-0.194162949212', '-0.194162949211'),
    ((1024, 1377, 2401), 'log', '-0.134126861049', '-0.134126861048'),
    ((80000, 453871, 533871), 'size', '0.000697068634', '0.000697068635'),
    ((1701, 1046875, 1048576), 'size', '0.057133080611', '0.057133080612'),
]


def frey_size(a, b, c, mp, variant=''):
    """(exp s(U), period area) for the semistable Frey curve of the coprime triple a + b = c with 16 | abc."""
    ai, A, B, C = frey_model(a, b, c)
    N = rad(brox_invariants(ai)[3])
    r, mod = crt({p: frey_residue(ai, A, B, C, p) for p in factor(N)})
    assert mod == N
    alpha, area = brox_alpha(ai, mp, variant)
    frac = (alpha + r) / N
    return area * N * abs(frac - mp.nint(frac)) / mp.pi, area


def stage_brox_frey():
    try:
        import mpmath as mp
    except ImportError:
        skip('brox_frey: mpmath not available')
        return
    mp.mp.dps = 60
    inside = moved = 0
    cert_pts = []                                          # (s, h_F) on the certified triples
    for (a, b, c), kind, lo, hi in AHE_CERTIFIED:
        assert a + b == c and math.gcd(a, b) == 1
        val, area_c = frey_size(a, b, c, mp)
        cert_pts.append((float(mp.log(val)), float(-mp.log(area_c) / 2)))
        got = mp.log(val) if kind == 'log' else val
        hit = mp.mpf(lo) <= got <= mp.mpf(hi)
        inside += hit
        ok(hit, f'AHE15/21 certified {kind} at ({a}, {b}, {c}): {mp.nstr(got, 14)} lies in [{lo}, {hi}]')
        bad = frey_size(a, b, c, mp, 'holomorphic')[0]
        got_bad = mp.log(bad) if kind == 'log' else bad
        moved += not (mp.mpf(lo) <= got_bad <= mp.mpf(hi))
    mut(moved == len(AHE_CERTIFIED), 'AHE15/21: with E_2 in place of E_2^* every value leaves its certified interval')
    note(f'brox_frey: {inside} of {len(AHE_CERTIFIED)} certified Frey intervals of the H line reproduced by an independent '
         'route (Weierstrass periods, E_2^*, node residues by the Chinese remainder theorem); the certified minimum for '
         f'c <= 2^20 is log 0.000697068634 = {mp.nstr(mp.log(mp.mpf("0.000697068634")), 6)}')
    rows = []
    model_ok = res_ok = True
    for a, b, c in FREY_TRIPLES:
        assert a + b == c and math.gcd(a, b) == 1, (a, b, c)
        ai, A, B, C = frey_model(a, b, c)
        b2, c4, c6, disc = brox_invariants(ai)
        N = rad(disc)                                      # rad(abc), without the prime 2 when 16 || abc
        model_ok = model_ok and disc * 256 == (a * b * c) ** 2 and all(c4 % p for p in factor(N))
        model_ok = model_ok and N * (1 if (a * b * c) % 32 == 0 else 2) == rad(a * b * c)
        res = {p: frey_residue(ai, A, B, C, p) for p in factor(N)}
        res_ok = res_ok and all((12 * res[p] - b2 - c6 * pow(c4, -1, p)) % p == 0 for p in res if p > 3)
        for p in res:
            if p < 60:
                sing = nonsingular_points(tuple(t % p for t in ai), p)[1]
                res_ok = res_ok and len(sing) == 1 and res[p] == (-sing[0][0]) % p
        r, mod = crt(res)
        assert mod == N
        alpha, area = brox_alpha(ai, mp)
        frac = (alpha + r) / N
        dE = abs(frac - mp.nint(frac))
        alpha_bad = brox_alpha(ai, mp, 'holomorphic')[0]
        frac_bad = (alpha_bad + r) / N
        rows.append({'abc': (a, b, c), 'N': N, 'q': math.log(c) / math.log(rad(a * b * c)), 'sigma': math.log(disc) / math.log(N),
                     'hF': float(-mp.log(area) / 2), 'dE': float(dE), 's': float(mp.log(area * N * dE / mp.pi)),
                     'rho': float(area * c / (1 + mp.log(mp.mpf(c) ** 2 / (a * b)))),
                     'dE_bad': float(abs(frac_bad - mp.nint(frac_bad)))})
    ok(model_ok, f'brox_frey: {len(rows)} Frey models are minimal and multiplicative at every bad prime, with '
                 'Delta = (abc)^2 / 2^8 and N = rad(abc), or rad(abc)/2 when 16 || abc')
    ok(res_ok, 'brox_frey: node residues from the colliding roots agree with 12 r - b2 = c6/c4 (p > 3) and with '
               'exhaustive search (p < 60)')
    for row in rows:
        a, b, c = row['abc']
        note(f"brox_frey: c = {c}: quality {row['q']:.4f}, N = {row['N']}, Szpiro ratio {row['sigma']:.3f}, "
             f"h_F = {row['hF']:.3f}, d_E = {row['dE']:.5f}, s(U) = {row['s']:.3f}, A c / (1 + log(c^2/ab)) = {row['rho']:.3f}")
    rho = [row['rho'] for row in rows]
    ok(max(rho) / min(rho) < 6, f'brox_frey: A c / (1 + log(c^2 / ab)) stays in [{min(rho):.3f}, {max(rho):.3f}], the '
                                'height asymptotic of Frey curves used for the abc consequence')
    ok(all(row['dE'] <= 0.5 for row in rows), 'brox_frey: d_E <= 1/2 on every curve')
    hard = [row for row in rows if row['abc'][2] > 10 ** 4]
    ok(len(hard) == 8 and all(row['s'] < 0 for row in hard),
       f'brox_frey: s(U) < 0 on all {len(hard)} curves with c > 10^4')
    mine = [(row['s'], row['hF']) for row in rows]

    def need(delta, pts):                                  # least C with s >= -delta h_F - C on the given points
        return max(-s_ - delta * h_ for s_, h_ in pts)

    grid = (0, 0.5, 1, 1.5, 2)
    ok(need(0, mine) > 10 and need(0, mine) > need(0, cert_pts),
       f'brox_frey: C(0) >= {need(0, mine):.2f} on this list, beyond the certified range (C(0) >= {need(0, cert_pts):.2f} there)')
    ok(need(2, cert_pts) > 3, f'brox_frey: on the certified values even delta = 2 needs C >= {need(2, cert_pts):.2f}, so C is not small')
    far = [row for row in rows if row['abc'][2] > 2 ** 20]
    ratios = [-row['s'] / row['hF'] for row in far]
    ok(len(far) == 7 and 0.4 < min(ratios) and max(ratios) < 0.9,
       f'brox_frey: beyond height 2^20 the ratio -s(U)/h_F stays in [{min(ratios):.3f}, {max(ratios):.3f}] on {len(far)} curves')
    note('brox_frey: least admissible constant C(delta) on the certified values / on this list / on both: '
         + '; '.join(f'delta = {d}: {need(d, cert_pts):.2f} / {need(d, mine):.2f} / {need(d, cert_pts + mine):.2f}' for d in grid))
    note(f'brox_frey: min d_E = {min(row["dE"] for row in rows):.5f} over {len(rows)} curves (a uniform class would give '
         f'about {1 / (2 * (len(rows) + 1)):.3f}); (s, h_F) at (1, 512, 513) is ({cert_pts[0][0]:.4f}, {cert_pts[0][1]:.4f}) and at the '
         f'certified minimum (80000, 453871, 533871) it is ({cert_pts[8][0]:.4f}, {cert_pts[8][1]:.4f})')
    mut(any(abs(row['dE'] - row['dE_bad']) > 1e-6 for row in rows),
        'brox_frey: with E_2 in place of E_2^* the distance changes')
    twists = [frey_model(*t)[1:3] for t in FREY_TRIPLES]                    # (A, B); the twist by -1 is (-A, -B)
    mut(all((-B + A - 1) % 4 != 0 for A, B in twists),
        'brox_frey: the quadratic twist by -1 has no integral model of this shape (it is not semistable at 2)')


def agm_kg(t, tc):
    """K(t) and g(t) = 1 - E(t)/K(t) by the AGM in double precision; tc = 1 - t is passed exactly."""
    a, b, total, w = 1.0, math.sqrt(tc), 0.5 * t, 1.0
    for _ in range(60):                                    # quadratic convergence; stop once c^2 is below rounding
        c = 0.5 * (a - b)
        a, b = 0.5 * (a + b), math.sqrt(a * b)
        total += w * c * c
        w *= 2.0
        if abs(c) < 1e-10:
            break
    return math.pi / (2.0 * a), total


def eff_rad(n):
    """Effective radical modulus d(n) of AHE14: rad(n) for odd n; 4 rad_odd(n) or 8 rad_odd(n) for an even gap
    with v_2(n) = 4 or v_2(n) > 4; 0 for an even n that cannot be a gap."""
    k, r = vp(n, 2), 1
    for q in factor(n):
        if q > 2:
            r *= q
    return r if k == 0 else (0 if k < 4 else (4 if k == 4 else 8) * r)


AHE_SHADOW = {    # reduced shadow coordinates j/D printed in AHE15 and AHE21, in the listed order of the gaps
    (1, 512, 513): Fr(1, 9), (243, 1805, 2048): Fr(33, 128), (625, 2048, 2673): Fr(25, 81), (1, 3887, 3888): Fr(25, 324),
    (23, 2025, 2048): Fr(23, 128), (11, 3125, 3136): Fr(11, 56), (1, 80, 81): Fr(7, 27), (1024, 1377, 2401): Fr(88, 343),
    (80000, 453871, 533871): Fr(3800, 13689), (1701, 1046875, 1048576): Fr(7581, 65536),
}


def gap_key(abc):
    return (min(abc[0], abc[1]), max(abc[0], abc[1]), abc[2])


def shadow_scan(X, variant=''):
    """Sparse exact decision of the semistable Frey grid for H <= X (Brox AHE14 and AHE21), written independently.
    Unordered primitive L + R = H with the even member divisible by 16 are counted by totients and
    inclusion-exclusion.  A lift of norm at most 1 needs an admissible point strictly inside (0, H): for u <= 0
    the norm is at least (4 K K'/pi) f, for u >= H at least (4 K K'/pi)(1 - f), and f > w_0, 1 - f > w_0 with
    w_0 = pi / (4 K K') by Legendre's relation.  An interior point forces D = H/d(H) >= d(L) + d(R).  The interior
    points are u = d(H) j with d(L) | j and d(R) | D - j, and the norm of a lift is (4 K K'/pi) |f(L/H) - j/D|.
    Each row records the least norm over the interior lifts ('ls', in log scale); it is the size s(U) when negative.
    Planted errors: variant 'dyadic' uses 2 rad_odd for the even gap, variant 'orient' evaluates f at R/H."""
    spf = list(range(X + 1))
    for i in range(2, int(X ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, X + 1, i):
                if spf[j] == j:
                    spf[j] = i
    d = [0] * (X + 1)
    d[1] = 1
    total = 0
    for n in range(2, X + 1):
        m, k, ps, r = n, 0, [], 1
        while m % 2 == 0:
            m //= 2
            k += 1
        while m > 1:
            q = spf[m]
            r *= q
            ps.append(q)
            while m % q == 0:
                m //= q
        if k == 0:
            d[n] = r
            for mask in range(1 << len(ps)):               # even summands divisible by 16 and coprime to the odd H = n
                kk, sg = 1, 1
                for i, q in enumerate(ps):
                    if mask >> i & 1:
                        kk, sg = kk * q, -sg
                total += sg * ((n - 1) // (16 * kk))
        elif k >= 4:
            d[n] = (2 if variant == 'dyadic' else 4 if k == 4 else 8) * r
            phi = n // 2
            for q in ps:
                phi = phi // q * (q - 1)
            total += phi // 2                              # odd L < R with L + R = n and gcd(L, n) = 1
    evens = sorted((d[n], n) for n in range(16, X + 1, 16))
    odds = sorted((d[n], n) for n in range(1, X + 1, 2))
    ekeys = [e[0] for e in evens]
    okeys = [o[0] for o in odds]
    cands = lifts = 0
    min_q = None
    interior = []
    for H in range(3, X + 1):
        if d[H] == 0:
            continue
        D = H // d[H]
        if D < 2:
            continue
        pool = evens[:bisect.bisect_right(ekeys, D - 1)] if H % 2 else odds[:bisect.bisect_right(okeys, D - 1)]
        for dL, L in pool:
            if L >= H or (H % 2 == 0 and 2 * L >= H):
                continue
            R = H - L
            dR = d[R]
            if dR == 0 or dL + dR > D or math.gcd(L, H) != 1:
                continue
            cands += 1
            step = dL * dR
            js = list(range(dL * ((D * pow(dL, -1, dR)) % dR) if dR > 1 else step, D, step))
            if not js:
                continue
            lifts += len(js)
            t, tc = (R / H, L / H) if variant == 'orient' else (L / H, R / H)
            K, g = agm_kg(t, tc)
            Kc = agm_kg(tc, t)[0]
            f = g + math.pi / (4.0 * K * Kc)
            norm, j = min((4.0 * K * Kc / math.pi * abs(f - jj / D), jj) for jj in js)
            for jj in js:
                q = Fr(jj, D).denominator
                min_q = q if min_q is None else min(min_q, q)
            area = 16.0 * K * Kc / H                       # covolume in the minimal frame; d(L) d(R) d(H) = 4N
            interior.append({'ls': math.log(norm) if norm > 0 else float('-inf'), 'abc': (L, R, H), 'shadow': Fr(j, D),
                             'lifts': len(js), 'hF': -0.5 * math.log(area),
                             'upper': math.log(area * dL * dR * d[H] / (8.0 * math.pi))})
    interior.sort(key=lambda row: row['ls'])
    return {'total': total, 'cands': cands, 'lifts': lifts, 'min_q': min_q, 'interior': interior, 'd': d}


def shadow_matches(row):
    """The printed coordinate of AHE15/AHE21, up to the reflection j -> D - j that exchanges the two gaps."""
    want = AHE_SHADOW.get(gap_key(row['abc']))
    return want is not None and row['shadow'] in (want, 1 - want)


def stage_brox_grid():
    """Exhaustive double-precision scan of the semistable Frey grid for H <= ARGS.grid (Brox AHE14-15):
    primitive L + R = H with the even member divisible by 16.  Periods by the AGM, the harmonic
    coefficient alpha = (e_3 + H f(t)) / 4 with f = 1 - E/K + pi / (4 K K'), node residues by the CRT."""
    X = ARGS.grid
    spf = list(range(X + 1))
    for i in range(2, int(X ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, X + 1, i):
                if spf[j] == j:
                    spf[j] = i
    oddp = [[] for _ in range(X + 1)]
    for n in range(2, X + 1):
        m, out = n, []
        while m > 1:
            q = spf[m]
            if q > 2 and (not out or out[-1] != q):
                out.append(q)
            m //= q
        oddp[n] = out

    def odd_primes(n):
        return oddp[n] if n <= X else [q for q in factor(n) if q > 2]

    sh = shadow_scan(X)
    off_grid = [0, 0, 0]                                   # triples tested, off the AHE14 progression, on it with a wrong origin

    def dd(n):
        return sh['d'][n] if n <= X else eff_rad(n)

    def size(L, R, H, flip=False):
        ai, A, B, C = frey_model(L, R, H)
        e3, e2, e1 = sorted((0, A, -B))
        K, g = agm_kg((e2 - e3) / H, (e1 - e2) / H)
        Kc = agm_kg((e1 - e2) / H, (e2 - e3) / H)[0]
        alpha = (e3 + H * (g + math.pi / (4.0 * K * Kc))) / 4.0
        r, mod = 0, 1
        if (L * R * H) % 32 == 0:
            r, mod = frey_residue(ai, A, B, C, 2), 2
        for q in sorted(set(odd_primes(L) + odd_primes(R) + odd_primes(H))):
            rq = frey_residue(ai, A, B, C, q)
            rq = (-rq) % q if flip else rq
            r += mod * (((rq - r) * pow(mod, -1, q)) % q)
            mod *= q
        if not flip:                                       # AHE14: u = -4m - e3 lies on d_H d_L | u, d_H d_R | H - u
            lo, up = dd(H) * dd(e2 - e3), dd(H) * dd(e1 - e2)
            off_grid[0] += 1
            off_grid[1] += (lo * up != 4 * mod * dd(H)) or (-4 * r - e3) % lo != 0 or (H + 4 * r + e3) % up != 0
            off_grid[2] += (-4 * r - e2) % lo == 0 and (H + 4 * r + e2) % up == 0
        m = r - round((alpha + r) / mod) * mod
        gap = min(abs(alpha + m), abs(alpha + m + mod), abs(alpha + m - mod))
        return 16.0 * K * Kc / (math.pi * H) * gap

    certified = {abc: (kind, float(lo), float(hi)) for abc, kind, lo, hi in AHE_CERTIFIED}
    agree = True
    for (L, R, H), (kind, lo, hi) in certified.items():
        if H <= 2 ** 21:
            val = size(L, R, H)
            got = math.log(val) if kind == 'log' else val
            agree = agree and lo - 1e-9 <= got <= hi + 1e-9
    ok(agree, 'brox_grid: the double-precision route reproduces all ten certified intervals of AHE15 and AHE21 to 1e-9')
    inner = {gap_key(row['abc']): row for row in sh['interior']}
    seen = {}
    count, neg, margin = 0, [], 9.0
    for H in range(3, X + 1):
        for L in range(1, (H + 1) // 2):
            R = H - L
            even = H if H % 2 == 0 else (L if L % 2 == 0 else R)
            if even % 16 or math.gcd(L, H) != 1:
                continue
            count += 1
            ls = math.log(size(L, R, H))
            margin = min(margin, abs(ls))
            if ls < 0:
                neg.append((ls, (L, R, H)))
            if (L, R, H) in inner:
                seen[(L, R, H)] = ls
    neg.sort()
    ok(off_grid[1] == 0, f'brox_grid: on all {off_grid[0]} sizes evaluated, the node-residue class lies on the progression of AHE14 '
                         '(d_H d_L | u, d_H d_R | H - u with u = -4m - e_3) and d_L d_R d_H = 4N')
    mut(off_grid[2] == 0, 'brox_grid: with the middle root as origin no triple satisfies the progression congruences')
    ok(sh['total'] == count, f'brox_grid: the totient count of eligible triples equals the enumerated count {count}')
    sparse_neg = {k: row['ls'] for k, row in inner.items() if row['ls'] < 0}
    ok(set(sparse_neg) == {abc for _, abc in neg} and all(abs(sparse_neg[abc] - ls) < 1e-9 for ls, abc in neg),
       f'brox_grid: the exhaustive scan and the sparse interior enumeration find the same {len(neg)} negative sizes, so no '
       'triple without an interior lift is negative (exterior exclusion)')
    ok(len(seen) == len(inner) and all(seen[k] <= row['ls'] + 1e-9 for k, row in inner.items()),
       f'brox_grid: on the {len(inner)} interior triples the exhaustive minimum is at most the interior minimum')
    note(f'brox_grid: H <= {X}: {count} eligible triples, {len(neg)} with s(U) < 0, min s(U) = {neg[0][0]:.10f} at {neg[0][1]}; '
         f'next {[(round(v, 6), abc) for v, abc in neg[1:3]]}; the value closest to 0 is at distance {margin:.4f}'
         if neg else f'brox_grid: H <= {X}: {count} eligible triples, none negative')
    if X == 4096:
        want = sorted(abc for abc, (kind, lo, hi) in certified.items() if kind == 'log')
        ok(count == 319076, f'brox_grid: {count} eligible primitive triples with H <= 4096 (AHE15 states 319076)')
        ok(sorted(abc for _, abc in neg) == want, 'brox_grid: exactly the eight triples of AHE15 have negative size for H <= 4096')
        ok(neg[0][1] == (1, 512, 513) and abs(neg[0][0] + 5.0365743534) < 1e-8, 'brox_grid: the minimum for H <= 4096 is at (1, 512, 513)')
        ok(sh['cands'] == 159 and len(inner) == 22 and sh['lifts'] == 24 and sh['min_q'] == 8,
           f"brox_grid: {sh['cands']} triples with D >= d_L + d_R, {len(inner)} interior triples, {sh['lifts']} interior lifts, least "
           f"shadow denominator {sh['min_q']} (AHE15 states 159, 22, 24 and 8)")
        ok(all(shadow_matches(row) for row in inner.values() if row['ls'] < 0),
           'brox_grid: the eight minimising lifts have the shadow coordinates printed in AHE15')
    else:
        ok(all(abc in certified for _, abc in neg if abc[2] <= 4096), f'brox_grid: every negative size with H <= min({X}, 4096) is on the AHE15 list')
    ok(margin > 1e-6, f'brox_grid: no size is within 1e-6 of 1 in log scale (closest {margin:.2e}), so rounding cannot flip a sign')
    ok(all(abs(size(L, R, H) - size(R, L, H)) < 1e-12 for (L, R, H) in ((1, 512, 513), (243, 1805, 2048))),
       'brox_grid: the size does not depend on the order in which the two gaps are listed')
    mut(not any(lo - 1e-9 <= math.log(size(L, R, H, flip=True)) <= hi + 1e-9
                for (L, R, H), (kind, lo, hi) in certified.items() if kind == 'log'),
        'brox_grid: with the residues r = +x_p none of the eight certified values is reproduced')


def stage_brox_shadow():
    """Complete decision of the semistable Frey grid for H <= ARGS.shadow by the sparse enumeration (Brox AHE21)."""
    X = ARGS.shadow
    sh = shadow_scan(X)
    rows = sh['interior']
    neg = [row for row in rows if row['ls'] < 0]
    margin = min(abs(row['ls']) for row in rows)
    resonant = [row for row in neg if row['upper'] > 0]
    d_min = min(math.exp(row['ls'] - row['upper']) / 2 for row in neg)

    def need(delta):                                       # least C with s >= -delta h_F - C for every H <= X
        return max((-row['ls'] - delta * row['hF'], gap_key(row['abc'])) for row in neg)

    note(f"brox_shadow: H <= {X}: {sh['total']} eligible triples, {sh['cands']} with D >= d_L + d_R, {len(rows)} interior triples "
         f"with {sh['lifts']} interior lifts, {len(neg)} negative sizes; minimum {neg[0]['ls']:.9f} at {gap_key(neg[0]['abc'])} with "
         f"shadow {neg[0]['shadow']}, then {neg[1]['ls']:.6f} at {gap_key(neg[1]['abc'])}; the value closest to 0 is at distance {margin:.6f}")
    note(f'brox_shadow: {len(resonant)} of {len(neg)} negative sizes have a positive trivial upper bound log(A N / 2 pi): they are '
         f'negative only through the distance d_E (least d_E among the negatives {d_min:.3e}); least admissible constants on the '
         'whole range: ' + '; '.join(f'C({dl}) >= {need(dl)[0]:.4f} at {need(dl)[1]}' for dl in (0, 0.5, 1, 1.5, 2)))
    if X == 2 ** 20:
        ok(sh['total'] == 20888283851, f"brox_shadow: {sh['total']} eligible triples for H <= 2^20 (AHE21 states 20,888,283,851)")
        ok(sh['cands'] == 55902, f"brox_shadow: {sh['cands']} triples with D >= d_L + d_R (AHE21 states 55,902 necessary candidates)")
        ok(len(rows) == 891 and sh['lifts'] == 1186,
           f"brox_shadow: {len(rows)} interior triples with {sh['lifts']} interior lifts (AHE21 states 891 and 1,186)")
        ok(len(neg) == 267, f'brox_shadow: exactly {len(neg)} triples have s(U) < 0 for H <= 2^20 (AHE21 states 267)')
        ok(gap_key(neg[0]['abc']) == (80000, 453871, 533871) and shadow_matches(neg[0])
           and 0.000697068634 - 1e-12 <= math.exp(neg[0]['ls']) <= 0.000697068635 + 1e-12,
           'brox_shadow: the minimum is at (80000, 453871, 533871), shadow 3800/13689, inside the certified interval')
        ok(neg[1]['ls'] - neg[0]['ls'] > 1, f"brox_shadow: the minimum is unique, the next size being {neg[1]['ls']:.6f}")
        pole = [row for row in rows if gap_key(row['abc']) == (1701, 1046875, 1048576)]
        ok(len(pole) == 1 and shadow_matches(pole[0]) and 0.057133080611 - 1e-12 <= math.exp(pole[0]['ls']) <= 0.057133080612 + 1e-12,
           'brox_shadow: (1701, 1046875, 1048576) has shadow 7581/65536 and size inside the certified interval')
        ok(len(resonant) == 240, f'brox_shadow: {len(resonant)} of the 267 negative sizes are resonances (positive trivial upper bound)')
    else:
        ok(all(shadow_matches(row) for row in neg if gap_key(row['abc']) in AHE_SHADOW),
           'brox_shadow: negative sizes on the printed list have the printed shadow coordinates')
    ok(margin > 1e-6, f'brox_shadow: no least interior norm is within 1e-6 of 1 in log scale (closest {margin:.2e}), so rounding cannot flip a sign')
    ok(all(row['upper'] >= row['ls'] - 1e-9 for row in neg), 'brox_shadow: every negative size respects the trivial upper bound (d_E <= 1/2)')
    small = shadow_scan(4096)
    base = {gap_key(row['abc']) for row in small['interior'] if row['ls'] < 0}
    ok(len(base) == 8, 'brox_shadow: control at H <= 4096 has the eight negative sizes of AHE15')
    wrong = {gap_key(row['abc']) for row in shadow_scan(4096, 'orient')['interior'] if row['ls'] < 0}
    mut(wrong != base, f'brox_shadow: evaluating f at R/H instead of L/H changes the set of negative sizes ({len(wrong)} instead of 8)')
    dy = shadow_scan(4096, 'dyadic')
    mut((dy['cands'], len(dy['interior']), dy['lifts']) != (small['cands'], len(small['interior']), small['lifts']),
        f"brox_shadow: with the modulus 2 rad_odd on the even gap the counts become {dy['cands']}, {len(dy['interior'])}, {dy['lifts']}")


def stage_brox_sweep():
    try:
        import mpmath as mp
    except ImportError:
        skip('brox_sweep: mpmath not available')
        return
    gp = shutil.which('gp')
    if not gp:
        skip('brox_sweep: gp not available')
        return
    nmax = ARGS.sweep
    script = ('{forstep(N=11,%d,1, if(issquarefree(N), my(v=ellsearch(N)); for(i=1,#v, my(nm=v[i][1]); '
              'my(cs=Vecsmall(nm)); if(cs[#cs]==49 && cs[#cs-1]>57, my(E=ellinit(v[i][2])); '
              'print(N," ",nm," ",E.a1," ",E.a2," ",E.a3," ",E.a4," ",E.a6," ",ellmoddegree(E))))))}\nquit\n') % nmax
    try:
        res = subprocess.run([gp, '-q', '--default', 'parisizemax=2G'], input=script, capture_output=True,
                             text=True, timeout=1500)
    except subprocess.TimeoutExpired:
        skip('brox_sweep: gp timed out')
        return
    rows = [ln.split() for ln in res.stdout.splitlines() if re.match(r'^\d+ \S+ ', ln)]
    if len(rows) < 20:
        skip('brox_sweep: elliptic curve database not available to gp')
        return
    mp.mp.dps = 30
    data, bound_ok = [], True
    for row in rows:
        N, name = int(row[0]), row[1]
        ai = tuple(int(t) for t in row[2:7])
        deg = int(row[7])
        try:
            s, dE, m_near, alpha, area = brox_size(ai, N, mp)
        except AssertionError as exc:
            note(f'brox_sweep: {name} skipped ({exc})')
            continue
        bound_ok = bound_ok and dE <= mp.mpf(1) / 2
        data.append((float(mp.log(dE) / mp.log(N)), name, N, float(dE), float(s), float(-mp.log(area) / 2), deg))
    ok(len(data) >= 0.95 * len(rows), f'brox_sweep: {len(data)}/{len(rows)} optimal semistable curves of conductor <= {nmax}')
    ok(bound_ok, 'brox_sweep: d_E <= 1/2 for every curve (AHE2 upper bound)')
    data.sort()
    worst = data[0]
    ok(worst[0] < 0, 'brox_sweep: the distance d_E does become small')
    tiny = sum(1 for d in data if d[3] < d[2] ** -0.5)
    note(f'brox_sweep: smallest log d_E / log N = {worst[0]:.3f} at {worst[1]} (d_E = {worst[3]:.3e}); '
         f'{tiny} of {len(data)} curves have d_E < N^(-1/2)')
    nd = min((d[2] * d[3], d[1]) for d in data)
    heur = 1 / (2 * sum(1 / d[2] for d in data))
    ok(0.2 * heur < nd[0] < 5 * heur, f'brox_sweep: min N d_E = {nd[0]:.4f} at {nd[1]}; a uniformly distributed class '
                                      f'would give about {heur:.4f}')
    note(f'brox_sweep: min N d_E = {nd[0]:.4f} at {nd[1]} (uniform heuristic {heur:.4f}); the lower size bound asks '
         'N d_E >= c exp((2 - delta) h_F), a separation not implied by a modular degree bound')
    # modular degree side: A m_f / N should be of size N^(o(1)) (Petersson norm), a consistency scan only
    ratios = sorted(math.log(math.exp(-2 * d[5]) * d[6] / d[2]) / math.log(d[2]) for d in data)
    ok(-1.0 < ratios[0] and ratios[-1] < 1.0, 'brox_sweep: log(A m_f / N) / log N stays in (-1, 1)')
    amn = sorted(math.exp(-2 * d[5]) * d[6] / d[2] for d in data)
    ok(0.05 < amn[0] and amn[-1] < 2.0, f'brox_sweep: A m_f / N lies in [{amn[0]:.3f}, {amn[-1]:.3f}] for every curve')
    note(f'brox_sweep: A m_f / N ranges over [{amn[0]:.3f}, {amn[-1]:.3f}] (it equals c^2 L(Sym^2 f, 2) / (2 pi) '
         'by the identity of our Wave 18 audit), so e^s = (N^2 d_E / m_f) times a bounded factor')


# ----------------------------------------------------------------------------------------------
# stage: brox_ap192  (exceptional Kummer order formula; independent depth calculus and explicit roots)
# ----------------------------------------------------------------------------------------------
def ap192_formula(p, n, v, shift=None):
    M = p ** n
    num = (p - 1) * v - M if shift is None else shift(p, v, M)
    jmax = min(n, max(0, num // ((p - 1) * M)))
    return n - jmax


def stage_brox_ap192():
    total = 0
    agree = True
    for p in (3, 5, 7):
        for n in (1, 2, 3):
            M = p ** n
            limit = M * (n + 2)
            # depth and leading term of (1 + r^s w)^(p^j) - 1 over Z_p[r]/(r^M - p), from binomial valuations
            table = []
            for j in range(n + 1):
                Nn = p ** j
                terms = [(i, M * vp(math.comb(Nn, i), p)) for i in range(1, Nn + 1)]
                row = [None]
                for s in range(1, limit + 1):
                    best = min(val + s * i for i, val in terms)
                    lead = [i for i, val in terms if val + s * i == best]
                    assert len(lead) == 1
                    row.append((best, lead[0]))
                table.append(row)
            inv = {table[n][s][0]: s for s in range(1, limit + 1)}
            for v in range(1, limit + 1):
                e = n
                for t in range(n):
                    depth, lead = table[t][v]
                    s = inv.get(depth)
                    # an M-th root h = 1 + r^s w of U^(p^t) needs equal depths and w^(lead_h) = (-V)^(lead_U)
                    if s is not None and lead % table[n][s][1] == 0:
                        e = min(e, t)
                total += 1
                agree = agree and e == ap192_formula(p, n, v)
    ok(agree, f'AP192: order exponent from the independent depth calculus equals the closed formula ({total} cases)')
    ok(all(ap192_formula(5, n, v) == n for n in (1, 2) for v in (1, 5, 2)), 'AP192: the six AKS40 cases have full order')
    ok(all(ap192_formula(p, n, v) == n for p in (3, 5, 7) for n in (1, 2, 3) for v in range(1, p + 1)),
       'AP192 agrees with our Wave 18 extension: full order for 1 <= v <= p')
    ok(ap192_formula(5, 1, 10) == 0 and ap192_formula(5, 1, 6) == 1 and ap192_formula(5, 1, 7) == 0,
       'AP192 agrees with our Wave 18 counterexample p = M = 5, v = 10; sharp threshold between v = 6 and v = 7')
    mut(any(ap192_formula(p, n, v, lambda p_, v_, M_: (p_ - 1) * v_) != ap192_formula(p, n, v)
            for p in (3, 5) for n in (1, 2) for v in range(1, 40)), 'dropping the 1/(p-1) shift must change the formula')
    mut(any(ap192_formula(p, n, v, lambda p_, v_, M_: (p_ - 1) * v_ - 2 * M_) != ap192_formula(p, n, v)
            for p in (3, 5) for n in (1, 2) for v in range(1, 40)), 'doubling the shift must change the formula')

    # explicit roots: in T = (Z/p^v)[r]/(r^M - p) [V], the series (1 - r^v V)^(1/p^j) is integral above the threshold
    def root_check(p, n, v, j):
        M = p ** n
        mod = p ** v                                     # r^(M v) = p^v

        def mul(x, y):                                   # dict {(i, k): coeff}, i = r-exponent < M, k = V-exponent
            out = {}
            for (i1, k1), c1 in x.items():
                for (i2, k2), c2 in y.items():
                    i, carry = (i1 + i2) % M, (i1 + i2) // M
                    key = (i, k1 + k2)
                    out[key] = (out.get(key, 0) + c1 * c2 * p ** carry) % mod
            return {k_: c for k_, c in out.items() if c}

        series = {}
        k = 0
        slack = (p - 1) * v - M * (j * (p - 1) + 1)      # (p-1) * (v - M (j + 1/(p-1)))
        kmax = (M * v * (p - 1)) // slack + 2 if slack > 0 else 4 * M * v
        while k <= kmax:
            # binom(1/p^j, k) (-1)^k = unit * p^(-(j k + v_p(k!)))
            num, den = 1, 1
            for i in range(k):
                num *= (1 - i * p ** j)
                den *= (i + 1)
            e = v * k - M * (j * k + vp(den, p)) if k else 0
            if e < 0:
                return None                              # series not integral
            if e >= M * v and k > 0:
                k += 1
                continue
            unit = num * pow(den // p ** vp(den, p), -1, mod) * (-1) ** k
            key = (e % M, k)
            series[key] = (series.get(key, 0) + unit * p ** (e // M)) % mod
            k += 1
        powd = {(0, 0): 1}
        for _ in range(p ** j):
            powd = mul(powd, series)
        target = {(0, 0): 1, (v % M, 1): (-(p ** (v // M))) % mod}
        target = {k_: c for k_, c in target.items() if c}
        return powd == target

    ok(root_check(3, 1, 5, 1) is True, 'p = M = 3, v = 5: the binomial series is an explicit cube root of 1 - r^5 V')
    ok(root_check(5, 1, 7, 1) is True, 'p = M = 5, v = 7: explicit fifth root of 1 - r^7 V')
    ok(root_check(5, 1, 10, 1) is True, 'p = M = 5, v = 10: explicit fifth root (our Wave 18 counterexample)')
    ok(root_check(3, 2, 14, 1) is True and ap192_formula(3, 2, 14) == 1,
       'p = 3, M = 9, v = 14: a cube root exists and the order is exactly 3')
    mut(root_check(3, 1, 4, 1) is None and root_check(5, 1, 6, 1) is None,
        'below the threshold (v = 4 at p = 3, v = 6 at p = 5) the series is not integral')
    note('brox_ap192: the formula e = max(0, n - max(0, floor(v/M - 1/(p-1)))) is confirmed and sharpens our '
         'Wave 18 statement to an exact order at every contact depth')


# ----------------------------------------------------------------------------------------------
# integer polynomials (coefficient lists, low degree first)
# ----------------------------------------------------------------------------------------------
def p_trim(f):
    f = list(f)
    while f and f[-1] == 0:
        f.pop()
    return f


def p_mul(f, g):
    if not f or not g:
        return []
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                out[i + j] += a * b
    return p_trim(out)


def p_add(f, g, sg=1):
    n = max(len(f), len(g))
    return p_trim([(f[i] if i < len(f) else 0) + sg * (g[i] if i < len(g) else 0) for i in range(n)])


def p_divmod(f, g):
    """Division by a monic (or exactly dividing leading coefficient) polynomial over Z or Q."""
    f = list(f)
    q = [0] * max(1, len(f) - len(g) + 1)
    while len(p_trim(f)) >= len(g) and p_trim(f):
        f = p_trim(f)
        c = Fr(f[-1], g[-1])
        if c.denominator != 1 and not isinstance(f[-1], Fr):
            f = [Fr(t) for t in f]
        k = len(f) - len(g)
        q[k] = c if c.denominator != 1 else int(c)
        for i, b in enumerate(g):
            f[i + k] -= c * b
        f = p_trim(f)
    return p_trim(q), p_trim(f)


def p_divides(g, f):
    return not f or not p_divmod(f, g)[1]


def p_eval(f, x):
    out = 0
    for c in reversed(f):
        out = out * x + c
    return out


def p_der(f):
    return p_trim([i * c for i, c in enumerate(f)][1:])


def p_gcd_degree(f, g):
    f, g = [Fr(t) for t in f], [Fr(t) for t in g]
    while g:
        f, g = g, p_divmod(f, g)[1]
    return len(f) - 1


_CYC = {}


def cyclotomic(n):
    if n not in _CYC:
        f = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                f, r = p_divmod(f, cyclotomic(d))
                assert not r
        _CYC[n] = [int(t) for t in f]
    return _CYC[n]


def qint(n):
    return [1] * n


def qrad(n):
    f = [1]
    for p in factor(n):
        f = p_mul(f, cyclotomic(p))
    return f


def qcof(n):
    f = [1]
    primes = set(factor(n))
    for d in range(2, n + 1):
        if n % d == 0 and d not in primes:
            f = p_mul(f, cyclotomic(d))
    return f


def coprime_triples(cmax):
    return [(a, c - a, c) for c in range(3, cmax + 1) for a in range(1, c // 2 + 1) if math.gcd(a, c) == 1]


# ----------------------------------------------------------------------------------------------
# stage: chris_qint  (q-integers, the conditional q-abc theorem and the derivation no-go)
# ----------------------------------------------------------------------------------------------
def stage_chris_qint():
    good = True
    for n in range(1, 61):
        prod = [1]
        for d in range(2, n + 1):
            if n % d == 0:
                prod = p_mul(prod, cyclotomic(d))
        good = good and prod == qint(n) and p_mul(qrad(n), qcof(n)) == qint(n)
        good = good and p_eval(qrad(n), 1) == rad(n) and p_eval(qcof(n), 1) == n // rad(n) and p_eval(qint(n), 1) == n
    ok(good, 'q-integers: [n] = prod Phi_d, [n] = qrad qcof, qrad(1) = rad n, qcof(1) = n / rad n  (n <= 60)')
    ok(all(p_gcd_degree(qint(c), p_der(qint(c))) == 0 for c in range(2, 41)), '[c] is squarefree (c <= 40)')
    triples = coprime_triples(40)
    wr_ok = lei_ok = wit_ok = True
    leibniz_feasible = []
    removed = removed_fail = 0
    for a, b, c in triples:
        Aq, Bq, Cq = qint(a), [0] * a + qint(b), qint(c)
        assert p_add(Aq, Bq) == Cq                                         # [a] + q^a [b] = [c]
        w0 = p_add(p_mul(Aq, p_der(Bq)), p_mul(Bq, p_der(Aq)), -1)         # Wronskian of d/dq
        wr_ok = wr_ok and 2 * p_eval(w0, 1) == a * b * c
        # (1) Leibniz class D = g d/dq: truncation holds iff g is divisible by the dropped cyclotomic factors
        g = p_mul(p_mul(qcof(a), qcof(b)), qcof(c))
        DA, DB, DC = p_mul(g, p_der(Aq)), p_mul(g, p_der(Bq)), p_mul(g, p_der(Cq))
        ta = p_divides(Aq, p_mul(qrad(a), DA))
        tb = p_divides(Bq, p_mul([0] * a + qrad(b), DB))
        tc = p_divides(Cq, p_mul(qrad(c), DC))
        w1 = abs(p_eval(p_mul(g, w0), 1))
        lei_ok = lei_ok and ta and tb and tc and 2 * w1 == (a * b * c) ** 2 // rad(a * b * c)
        if 2 * w1 <= 2 * a * b * c ** 0.5:                                 # (Ar) with K = 1, eps = 1/2
            leibniz_feasible.append((a, b, c))
        for d in range(2, c + 1):                                          # mutation: drop one factor of qcof(c)
            if c % d == 0 and d not in factor(c):
                g2 = p_divmod(g, cyclotomic(d))[0]
                removed += 1
                removed_fail += not p_divides(Cq, p_mul(qrad(c), p_mul(g2, p_der(Cq))))
        # (2) additive class: the map with D([a]) = [a] qcof(c), D(q^a [b]) = 0, D(q^i) = 0 otherwise
        DA2, DB2 = p_mul(Aq, qcof(c)), []
        DC2 = p_add(DA2, DB2)
        ta = p_divides(Aq, p_mul(qrad(a), DA2))
        tb = p_divides(Bq, p_mul([0] * a + qrad(b), DB2))
        tc = p_divides(Cq, p_mul(qrad(c), DC2))
        w2 = p_eval(p_add(p_mul(Aq, DB2), p_mul(Bq, DA2), -1), 1)
        wit_ok = wit_ok and ta and tb and tc and w2 == -a * b * (c // rad(c)) and w2 != 0
    ok(wr_ok, f'2 W(1) = a b c for the Wronskian of d/dq ({len(triples)} coprime triples, c <= 40)')
    ok(lei_ok, 'Leibniz class: g = qcof(a) qcof(b) qcof(c) satisfies (Trunc) and 2|W(1)| = (abc)^2 / rad(abc)')
    mut(removed_fail == removed and removed > 0,
        f'Leibniz class: removing any cyclotomic factor of qcof(c) from g breaks (Trunc) ({removed_fail}/{removed})')
    ok(all(c <= 4 for _, _, c in leibniz_feasible),
       f'Leibniz class: (Ar) with K = 1, eps = 1/2 is satisfiable only for c <= 4 (found {leibniz_feasible})')
    ok(wit_ok, 'additive class: the witness satisfies (Trunc) and (NV) for every triple, with W(1) = -a b c / rad c; '
               'the theorem then reads 1 <= rad(a) rad(b)')
    # change of basis used by the witness: {[a], q^a [b]} with the monomials q^i, i != 0, a, is a Z-basis
    ok(all(qint(a)[0] == 1 and ([0] * a + qint(b))[a] == 1 for a, b, _ in triples), 'witness basis is unitriangular')
    # no-go in Z[[q - 1]]: Phi_{p^2}(1 + x) = x^(p(p-1)) mod p with constant term p
    shift_ok = True
    for p in (2, 3, 5, 7, 11):
        for n_, deg in ((p, p - 1), (p * p, p * (p - 1))):
            f = cyclotomic(n_)
            g = [0] * len(f)                                               # f(1 + x)
            for k, ck in enumerate(f):
                for i in range(k + 1):
                    g[i] += ck * math.comb(k, i)
            shift_ok = shift_ok and g[0] == p and all(t % p == 0 for t in g[:deg]) and g[deg] == 1
    ok(shift_ok, 'Phi_p(1+x) and Phi_{p^2}(1+x) are Eisenstein at p: congruent to x^deg mod p, constant term p')
    g = p_mul(p_mul(cyclotomic(4), cyclotomic(9)), cyclotomic(25))
    tay = [0] * len(g)
    for k, ck in enumerate(g):
        for i in range(k + 1):
            tay[i] += ck * math.comb(k, i)
    ok(all(tay[k] % 2 == 0 for k in range(2)) and all(tay[k] % 3 == 0 for k in range(6))
       and all(tay[k] % 5 == 0 for k in range(20)),
       'a multiple of Phi_4 Phi_9 Phi_25 has its k-th Taylor coefficient at q = 1 divisible by p for k < p(p-1)')
    mut(not all(t % 7 == 0 for t in tay[:42]), 'the same element is not divisible by Phi_49')
    # sharpness: any finite set of primes can be killed by a nonzero derivation of Z[q]
    gS = p_mul(cyclotomic(4), cyclotomic(9))
    kills = {q_: p_divides(cyclotomic(q_ * q_), p_mul(gS, p_der(cyclotomic(q_ * q_)))) for q_ in (2, 3, 5, 7)}
    ok(kills == {2: True, 3: True, 5: False, 7: False},
       'sharpness: D = Phi_4 Phi_9 d/dq satisfies Phi_{p^2} | D(Phi_{p^2}) exactly for p in {2, 3}')
    ok(tay[0] == 30, 'Phi_4 Phi_9 Phi_25 has constant term 30 at q = 1: each Phi_{p^2}(1+x) is a unit of Q[[x]], so the '
                     'no-go needs integral coefficients')
    note('chris_qint: the conditional theorem is formally valid but all content sits in the size hypothesis (Ar); '
         'for a genuine derivation D = g d/dq the three hypotheses force c^(1-eps) <= 2K; the derivation no-go '
         'extends to Z[[q-1]] because a power series divisible by Phi_{p^2}(q) for infinitely many p vanishes')


# ----------------------------------------------------------------------------------------------
# stage: elura  (what the Z3 scripts prove; resultant sign; the degree balance is the product formula;
#                the scope of Theorem 1; level 11: traces, supersingular list, functional equation)
# ----------------------------------------------------------------------------------------------
def int_det(mat):
    mat = [[Fr(t) for t in row] for row in mat]
    n, det = len(mat), Fr(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if mat[r][i] != 0), None)
        if piv is None:
            return 0
        if piv != i:
            mat[i], mat[piv] = mat[piv], mat[i]
            det = -det
        det *= mat[i][i]
        for r in range(i + 1, n):
            f = mat[r][i] / mat[i][i]
            for c_ in range(i, n):
                mat[r][c_] -= f * mat[i][c_]
    return int(det)


def resultant(f, g):
    """Sylvester resultant of two integer polynomials (coefficient lists, low degree first)."""
    m, n = len(f) - 1, len(g) - 1
    rows = []
    for i in range(n):
        rows.append([0] * i + list(reversed(f)) + [0] * (n - 1 - i))
    for i in range(m):
        rows.append([0] * i + list(reversed(g)) + [0] * (m - 1 - i))
    return int_det(rows)


def eta11_coeffs(nmax):
    """Coefficients c_n of q prod_{n >= 1} (1 - q^n)^2 (1 - q^(11 n))^2 for n <= nmax (index = exponent)."""
    poly = [0] * nmax
    poly[0] = 1
    for step in (1, 11):
        for m in range(step, nmax, step):
            for _ in range(2):
                for i in range(nmax - 1, m - 1, -1):
                    poly[i] -= poly[i - m]
    return [0] + poly


def level_mellin(coeffs, level, h=0.025, lo=-3.4, hi=3.8):
    """Lambda(s) = int_R f(i e^u / sqrt(level)) e^(s u) du for f = sum c_n q^n, by the trapezoid rule.
    The q-series is summed directly at every node; no functional equation or modularity is used."""
    root = math.sqrt(level)
    nodes = []
    for k in range(int(round((hi - lo) / h)) + 1):
        u = lo + k * h
        q = math.exp(-2.0 * math.pi * math.exp(u) / root)
        fv, qp = 0.0, 1.0
        for n in range(1, len(coeffs)):
            qp *= q
            if qp < 1e-40:
                break
            fv += coeffs[n] * qp
        nodes.append((u, fv))
    return lambda s: h * sum(fv * cmath.exp(s * u) for u, fv in nodes)


def real_period_one_real_root(b2, b4, b6):
    """Real period int dx / sqrt(4 x^3 + b2 x^2 + 2 b4 x + b6) over the real component, negative discriminant.
    With e the real root, the integral is int_0^oo dt / sqrt(t (t^2 + a t + b^2)) = 2 pi / AGM(2 sqrt b, sqrt(2 b + a))."""
    e = 10.0 + abs(b2) + abs(b4) + abs(b6)
    for _ in range(200):
        e -= (4 * e ** 3 + b2 * e * e + 2 * b4 * e + b6) / (12 * e * e + 2 * b2 * e + 2 * b4)
    a = 3 * e + b2 / 4.0
    b = math.sqrt(3 * e * e + b2 / 2.0 * e + b4 / 2.0)
    x, y = 2 * math.sqrt(b), math.sqrt(2 * b + a)
    for _ in range(60):
        x, y = (x + y) / 2, math.sqrt(x * y)
    return 2 * math.pi / x


def stage_elura_core():
    good = True
    cases = 0
    for v in range(1, 6):
        for u in range(1, 6):
            for al, be in ((2, 3), (3, 2), (5, 7), (-2, 3), (4, 4)):
                d = math.gcd(u, v)
                f = [-al] + [0] * (v - 1) + [1]
                g = [-be] + [0] * (u - 1) + [1]
                want = (-1) ** v * (be ** (v // d) - al ** (u // d)) ** d
                good = good and resultant(f, g) == want
                cases += 1
    ok(good, f'collision resultant Res(x^v - alpha, x^u - beta) = (-1)^v (beta^(v/d) - alpha^(u/d))^d ({cases} cases)')
    sign_bad = 0
    for p in (2, 3, 5, 7):
        for n in (2, 3, 4):
            res = resultant([-p, 1], [-p] + [0] * (n - 1) + [1])
            ok(res == p * (p ** (n - 1) - 1), f'Res(x - {p}, x^{n} - {p}) = +p(p^(n-1) - 1)')
            sign_bad += res == -p * (p ** (n - 1) - 1)
    ok(sign_bad == 0, 'the monograph value -p(p^(n-1) - 1) has the wrong sign (support claim unaffected)')
    # the degree balance of the test suite is the product formula; the clock phase a cancels identically
    indep = True
    for alpha_abs, fin in ((12.0, [(2, 2), (1, 3)]), (7.0, [(1, 7)])):
        vals = []
        for a_phase in (0.3, 0.75, 2.5, 11.0):
            k = 3
            fin_shift = sum(k * e * math.log(q) for e, q in fin)
            tau = math.log(alpha_abs) / a_phase
            vals.append(fin_shift - k * a_phase * tau)
        indep = indep and max(abs(t) for t in vals) < 1e-12
    ok(indep, 'degree balance: fin - arch = k (log N(alpha) - sum log|alpha|_v) for every clock phase a (it cancels)')
    mut(abs(sum(3 * e * math.log(q) for e, q in [(2, 2), (1, 3)]) - 3 * math.log(13.0)) > 1e-6,
        'degree balance fails as soon as the archimedean size is not the norm')
    # Theorem 1 core: m = (|m| + 1) k over Z forces m = k = 0 (exhaustive box), and fails without the squeeze
    ok(all((m == 0 and k == 0) for m in range(-60, 61) for k in range(-60, 61) if m == (abs(m) + 1) * k),
       'Thm 1 core: m = (|m|+1) k has only the zero solution')
    mut(any(m != 0 for m in range(-60, 61) for k in range(-60, 61) if m == 2 * k), 'without n = |m|+1 it is false')
    # Theorem 1 is about divisible monoids.  The monograph's own scaling monoid (Q_{>0}, x) is free abelian on
    # the primes: v_2 is a nonzero homomorphism to Z, and alpha_t = 2^(v_2 t) is a cocycle of vertical order 1.
    def v2(t):
        return vp(t.numerator, 2) - vp(t.denominator, 2)

    samples = [Fr(a, b) for a in range(1, 13) for b in range(1, 13)]
    ok(all(v2(s * t) == v2(s) + v2(t) for s in samples for t in samples) and v2(Fr(2)) == 1,
       'Thm 1 scope: v_2 is a nonzero homomorphism (Q_{>0}, x) -> Z; alpha_t = 2^(v_2 t) is a cocycle with vertical order 1 at t = 2')
    ok(all(v2(u * u) % 2 == 0 for u in samples),
       'Thm 1 scope: squares have even v_2, so 2 has no square root in Q_{>0} (the root the proof needs at n = |m| + 1 = 2)')
    mut(v2(Fr(2)) != 0, 'the claimed vanishing of the vertical order of alpha_t fails at t = 2')
    # Theorem 6, item 2: the identity, and the archimedean rate at a = 1
    ok(all(a ** p * ((b - b ** p) // p) - b ** p * ((a - a ** p) // p) == a * b * (a ** (p - 1) - b ** (p - 1)) // p
           for p in (3, 5, 7) for a in range(1, 25) for b in range(1, 25)),
       'delta_p Wronskian: a^p delta_p(b) - b^p delta_p(a) = ab(a^(p-1) - b^(p-1))/p for p = 3, 5, 7')
    cbig = 10 ** 12
    rate = math.log(abs((cbig - 1) * (1 - (cbig - 1) ** 2) // 3)) / math.log(cbig)
    ok(abs(rate - 3) < 0.05, f'delta_3 Wronskian at a = 1, b = c - 1, c = 10^12: log|W| / log c = {rate:.3f} (p, and not p + 1)')
    # level 11 (monograph 4.5): traces from the minimal model at every prime below 200 (2 and 3 included),
    # the eta product, the supersingular list, and the functional equation by a raw Mellin transform
    ai11 = (0, -1, 1, -10, -20)
    eta = eta11_coeffs(1200)
    ok(eta[1:12] == [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1], 'eta product of level 11: first eleven coefficients')
    ap = {}
    for p in primes_upto(199):
        pts, sing = nonsingular_points(ai11, p)
        ap[p] = p - len(pts) - len(sing)
    ok(len(ap) == 46 and all(ap[p] == eta[p] for p in ap),
       'a_p(E) = c_p(f_11) at all 46 primes below 200 (exhaustive counts on the minimal model; a_11 = 1)')
    ss = [p for p in ap if p != 11 and ap[p] % p == 0]
    ok(ss == [2, 19, 29, 199], f'11a1: supersingular primes below 200 are {ss}')
    ok(ap[2] == -2 and [p for p in ss if p not in (19, 29, 199)] == [2],
       'the monograph list {19, 29, 199} omits p = 2 (a_2 = -2); the count below 200 is four')
    mut([p for p in ss if p > 3] != ss, 'a check restricted to p > 3 hides the omission')
    lam = level_mellin(eta, 11.0)
    test_s = (complex(0.65, 0.85), complex(0.4, -1.1), complex(1.0, 0.0), complex(0.3, 0.4), complex(-0.5, 0.7))
    worst = max(abs(lam(s) - lam(2 - s)) / abs(lam(s)) for s in test_s)
    ok(worst < 1e-11, f'Lambda(E, s) = Lambda(E, 2 - s) at five points, raw Mellin transform of the eta product (worst {worst:.1e})')
    lam10 = level_mellin(eta, 10.0)
    s0 = complex(0.65, 0.85)
    mut(abs(lam10(s0) - lam10(2 - s0)) / abs(lam10(s0)) > 1e-3, 'with conductor 10 in the completion the symmetry fails')
    l1 = 2 * math.pi / math.sqrt(11.0) * lam(complex(1.0, 0.0)).real
    omega = real_period_one_real_root(-4.0, -20.0, -79.0)
    ok(abs(l1 - 0.253841860856) < 1e-11 and abs(5 * l1 - omega) < 1e-10,
       f'L(E, 1) = {l1:.12f} = Omega / 5 with Omega = {omega:.12f} from an independent AGM')
    note(f'elura_core: level 11: supersingular primes below 200 are {ss}; worst functional-equation defect {worst:.1e}; '
         f'L(E, 1) = {l1:.13f}; Omega / 5 = {omega / 5:.13f}')


def stage_elura_z3():
    try:
        import z3
    except ImportError:
        skip('elura_z3: z3 not available')
        return
    path = os.path.join(ARGS.ext_root or '', 'elura', 'proofs_z3', 'verify_theorems.py')
    if not (ARGS.ext_root and os.path.isfile(path)):
        skip('elura_z3: pinned clone not supplied (--ext-root)')
        return
    ok(hashlib.sha256(open(path, 'rb').read()).hexdigest() == BLOBS['elura/proofs_z3/verify_theorems.py'],
       'elura_z3: pinned verify_theorems.py digest')
    import importlib.util
    spec = importlib.util.spec_from_file_location('w20_elura_vt', path)
    vt = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(vt)

    def unsat(axs, concl):
        s = z3.Solver()
        s.set('timeout', 30000)
        for ax in axs:
            s.add(ax)
        s.add(z3.Not(concl))
        return s.check() == z3.unsat

    def sat(axs):
        s = z3.Solver()
        s.set('timeout', 30000)
        for ax in axs:
            s.add(ax)
        return s.check() == z3.sat

    def scan(exprs):
        seen, syms, quant, ufun = set(), {}, 0, 0
        stack = list(exprs)
        while stack:
            e = stack.pop()
            if e.get_id() in seen:
                continue
            seen.add(e.get_id())
            if z3.is_quantifier(e):
                quant += 1
                stack.append(e.body())
            elif z3.is_app(e):
                if e.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                    if e.num_args() == 0:
                        syms[e.decl().name()] = str(e.sort())
                    else:
                        ufun += 1
                stack.extend(e.children())
        return syms, quant, ufun

    names = sorted((nm for nm in dir(vt) if re.match(r'thm\d+_', nm)), key=lambda t: int(re.match(r'thm(\d+)', t).group(1)))
    ok(len(names) == 9, 'elura_z3: nine encoded theorems')
    expected_core = {1: 4, 2: 10, 3: 5, 4: 2, 5: 7, 6: 6, 7: 11, 8: 3, 9: 2}
    max_scalars = 0
    for nm in names:
        idx = int(re.match(r'thm(\d+)', nm).group(1))
        axs, concl = getattr(vt, nm)()
        ok(sat(axs) and unsat(axs, concl), f'elura_z3 thm{idx}: replay (axioms SAT, negated goal UNSAT)')
        core, i = list(axs), 0
        while i < len(core):
            trial = core[:i] + core[i + 1:]
            if unsat(trial, concl):
                core = trial
            else:
                i += 1
        syms, quant, ufun = scan(list(axs) + [concl])
        max_scalars = max(max_scalars, len(syms))
        ok(quant == 0 and ufun == 0 and set(syms.values()) <= {'Int', 'Real', 'Bool'},
           f'elura_z3 thm{idx}: quantifier-free, no functions, {len(syms)} scalar constants')
        ok(len(core) == expected_core[idx], f'elura_z3 thm{idx}: minimal core has {len(core)} of {len(axs)} axioms')
        if core:                                           # every core axiom is needed: dropping one admits a countermodel
            mut(all(not unsat(core[:k] + core[k + 1:], concl) for k in range(len(core))),
                f'elura_z3 thm{idx}: each core axiom is necessary')
    ok(max_scalars <= 18, f'elura_z3: at most {max_scalars} scalar unknowns in any theorem')
    axs, concl = vt.thm5_arakelov_twistor_invariance()
    pf = [ax for ax in axs if 'L_fin' in str(ax)]
    ok(len(pf) == 2 and not unsat([ax for ax in axs if 'L_fin' not in str(ax)], concl),
       'elura_z3 thm5: the product formula is an axiom, and without it the degree is not invariant')
    note('elura_z3: every "universal formal proof" is a quantifier-free statement about a handful of scalars; '
         'the geometric content is in the hand-written axioms')


# ----------------------------------------------------------------------------------------------
# optional stages: custody and Lean receipts
# ----------------------------------------------------------------------------------------------
def stage_custody():
    root = ARGS.ext_root
    if not root or not shutil.which('git'):
        skip('custody: clones not supplied (--ext-root) or git missing')
        return

    def git(repo, *args):
        return subprocess.run(['git', '--git-dir', os.path.join(root, repo + '.git'), *args],
                              capture_output=True, text=True, timeout=120).stdout.strip()

    for name, (sha, tree, nfiles) in PINS.items():
        if not os.path.isdir(os.path.join(root, name + '.git')):
            skip(f'custody: {name}.git missing')
            continue
        ok(git(name, 'cat-file', '-t', sha) == 'commit', f'custody {name}: pinned object is a commit')
        got = git(name, 'rev-parse', sha + '^{tree}')
        ok(got == tree, f'custody {name}: tree {tree[:12]}')
        ok(len(git(name, 'ls-tree', '-r', '--name-only', sha).splitlines()) == nfiles, f'custody {name}: {nfiles} files')
        mut(got != tree[:-1] + ('0' if tree[-1] != '0' else '1'), f'custody {name}: altered tree id rejected')
    if os.path.isdir(os.path.join(root, 'brox.git')):
        for label, sha in BROX_BRANCH_PINS.items():
            ok(git('brox', 'cat-file', '-t', sha) == 'commit', f'custody brox {label}: pinned commit present')
        delta = git('brox', 'diff', '--stat', BROX_BRANCH_PINS['W18-baseline'], PINS['brox'][0]).splitlines()
        names = sorted(ln.split('|')[0].strip() for ln in delta if '|' in ln)
        ok(names == ['BOTTLENECKS.md', 'INDEPENDENT_RESEARCH.md', 'README.md'],
           f'custody brox: the delta since our Wave 18 pin touches exactly three documentation files ({names})')
    for rel, digest in BLOBS.items():
        path = os.path.join(root, rel)
        if os.path.isfile(path):
            ok(hashlib.sha256(open(path, 'rb').read()).hexdigest() == digest, f'custody blob {rel}')
        else:
            skip(f'custody blob {rel}: export missing')


LEAN_TAIL = r'''
namespace W20Audit
open Lean Elab Command
def depsOf (ci : ConstantInfo) : Array Name :=
  let t := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => t ++ v.value.getUsedConstants
  | .thmInfo v => t ++ v.value.getUsedConstants
  | .opaqueInfo v => t ++ v.value.getUsedConstants
  | .inductInfo v => t ++ v.ctors.toArray
  | .recInfo v => v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) t
  | _ => t
partial def closure (env : Environment) (stack : Array Name) (seen : NameSet) (axs : NameSet) :
    NameSet × NameSet :=
  if stack.isEmpty then (seen, axs) else
    let n := stack.back!
    let stack := stack.pop
    if seen.contains n then closure env stack seen axs else
      let seen := seen.insert n
      match env.find? n with
      | none => closure env stack seen (axs.insert (`MISSING ++ n))
      | some ci =>
        let axs := match ci with
          | .axiomInfo _ => axs.insert n
          | _ => axs
        closure env (stack ++ depsOf ci) seen axs
def isStd (n : Name) : Bool := n == ``propext || n == ``Classical.choice || n == ``Quot.sound
elab "#w20_audit_local" : command => do
  let env ← getEnv
  let names := (env.constants.map₂.foldl (fun acc n _ => acc.push n) (#[] : Array Name)).filter
    (fun n => !(`W20Audit).isPrefixOf n && !(`W20AuditControl).isPrefixOf n)
  let mut nThm : Nat := 0
  for n in names do
    match env.find? n with
    | some (.thmInfo _) => nThm := nThm + 1
    | _ => pure ()
  let (_, axs) := closure env names {} {}
  let bad := axs.toList.filter (fun n => !isStd n)
  logInfo m!"W20AUDIT LOCAL constants={names.size} theorems={nThm} nonstandard={bad}"
elab "#w20_audit_one " c:ident : command => do
  let env ← getEnv
  let (_, a) := closure env #[c.getId] {} {}
  logInfo m!"W20AUDIT ONE {c.getId}: {a.toList.filter (fun n => !isStd n)}"
end W20Audit
'''
LEAN_CONTROL = r'''
namespace W20AuditControl
theorem c_sorry : (1 : Nat) = 2 := sorry
axiom cheat : False
theorem c_axiom : (1 : Nat) = 2 := cheat.elim
theorem c_native : (2 : Nat) ^ 10 = 1024 := by native_decide
theorem c_clean : (1 : Nat) + 1 = 2 := rfl
end W20AuditControl
#w20_audit_one W20AuditControl.c_sorry
#w20_audit_one W20AuditControl.c_axiom
#w20_audit_one W20AuditControl.c_native
#w20_audit_one W20AuditControl.c_clean
'''


def stage_lean_receipts():
    root, ext = ARGS.lean_root, ARGS.ext_root
    if not (root and ext and os.path.isdir(os.path.join(root, 'elan'))):
        skip('lean_receipts: prepared Lean directories not supplied (--lean-root with --ext-root)')
        return
    env = dict(os.environ, ELAN_HOME=os.path.join(root, 'elan'))
    env['PATH'] = os.path.join(root, 'elan', 'bin') + os.pathsep + env['PATH']
    work = os.path.join(root, 'w20_verifier_scratch')
    os.makedirs(work, exist_ok=True)

    def lean(cwd, path, extra=()):
        try:
            res = subprocess.run(['lake', 'env', 'lean', *extra, path], cwd=cwd, env=env, capture_output=True,
                                 text=True, timeout=1500)
        except subprocess.TimeoutExpired:
            return 124, 'timeout'
        return res.returncode, res.stdout + res.stderr

    def audited(cwd, src_text, tag, control=False):
        path = os.path.join(work, tag + '_w20aug.lean')
        with open(path, 'w') as fh:
            fh.write('import Lean\n' + src_text + LEAN_TAIL + '#w20_audit_local\n' + (LEAN_CONTROL if control else ''))
        return lean(cwd, path)

    # chrisjlui: the project itself, then the kernel walk over both modules
    cdir = os.path.join(root, 'chrisjlui_build')
    if os.path.isdir(cdir):
        for mod in ('QInteger', 'NoGo'):
            src = open(os.path.join(ext, 'chrisjlui', 'QSandbox', mod + '.lean')).read()
            ok(not re.search(r'\bsorry\b|^\s*axiom\b|native_decide', src, re.M), f'lean chrisjlui {mod}: no sorry/axiom/native_decide in source')
            rc, out = audited(cdir, src, 'chris_' + mod, control=(mod == 'NoGo'))
            m = re.search(r'W20AUDIT LOCAL constants=(\d+) theorems=(\d+) nonstandard=\[\]', out.replace('\n', ' '))
            ok(m is not None, f'lean chrisjlui {mod}: compiles; kernel walk finds only propext, Classical.choice, Quot.sound'
                              + (f' ({m.group(2)} theorems)' if m else ''))
            if mod == 'NoGo':
                flat = out.replace('\n', ' ')
                mut('c_sorry: [sorryAx]' in flat and 'c_axiom: [W20AuditControl.cheat]' in flat
                    and re.search(r'c_native: \[[^\]]*(native_decide|ofReduceBool|trustCompiler)', flat) is not None
                    and 'c_clean: []' in flat, 'lean control: planted sorry, axiom and native_decide are all flagged')
    else:
        skip('lean_receipts: chrisjlui_build missing')
    ddir = os.path.join(root, 'dexter_mathlib')
    fdir = os.path.join(ext, 'dexter', 'formal')
    if os.path.isdir(ddir) and os.path.isdir(fdir):
        files = sorted(f for f in os.listdir(fdir) if f.endswith('.lean'))
        if not ARGS.lean_all:
            files = [f for f in files if f in ('JetTransfer.lean', 'WittComparison.lean', 'MarkThreshold.lean', 'TraceTower.lean')]
        thms = 0
        for f in files:
            src = open(os.path.join(fdir, f)).read()
            rc, out = lean(ddir, os.path.join(fdir, f), ('-DwarningAsError=true',))
            ok(rc == 0 and not out.strip(), f'lean dexter {f}: compiles with warnings as errors')
            rc, out = audited(ddir, src, 'dexter_' + f[:-5])
            m = re.search(r'W20AUDIT LOCAL constants=(\d+) theorems=(\d+) nonstandard=\[\]', out.replace('\n', ' '))
            ok(m is not None, f'lean dexter {f}: kernel walk finds only standard axioms')
            thms += int(m.group(2)) if m else 0
        note(f'lean_receipts: {len(files)} Dexter files, {thms} theorems walked')
    else:
        skip('lean_receipts: dexter_mathlib or export missing')


# ----------------------------------------------------------------------------------------------
# stage: hygiene (deliverables carry no host addresses, key paths, home paths, e-mail or provider slugs)
# ----------------------------------------------------------------------------------------------
def stage_hygiene():
    files = list(ARGS.deliv or []) + [os.path.abspath(__file__)]
    sl = '/'
    banned = [sl + 'Users' + sl, sl + 'Volumes' + sl, sl + 'home' + sl, sl + 'tmp' + sl, 'id_' + 'ed25519', 'ssh' + ' -i',
              'ubuntu' + '@', 'anthro' + 'pic', 'amazon' + '-bedrock', 'open' + 'ai', 'clau' + 'de-', 'gem' + 'ini-',
              'Agent' + 'Scratch']
    quad = re.compile(r'(?<![\d.])(?:\d{1,3}\.){3}\d{1,3}(?![\d.])')
    mail = re.compile(r'[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.[A-Za-z]{2,}')
    for path in files:
        try:
            text = open(path, encoding='utf-8').read()
        except OSError as exc:
            ok(False, f'hygiene: cannot read {os.path.basename(path)} ({exc})')
            continue
        hits = [b for b in banned if b in text]
        hits += ['dotted quad'] * len(quad.findall(text)) + ['mail address'] * len(mail.findall(text))
        ok(not hits, f'hygiene: {os.path.basename(path)} has {len(hits)} privacy hits {sorted(set(hits))}')
    sample = 'see ' + sl + 'Users' + sl + 'x and 10.' + '0.0.' + '1 and a' + '@' + 'b.org'
    mut(any(b in sample for b in banned) and quad.search(sample) is not None and mail.search(sample) is not None,
        'hygiene: planted home path, dotted quad and mail address are detected')


STAGES = [
    ('custody', stage_custody), ('dexter_rows', stage_dexter_rows), ('dexter_ghost', stage_dexter_ghost),
    ('dexter_mark', stage_dexter_mark), ('dexter_bad', stage_dexter_bad), ('dexter_sol', stage_dexter_sol),
    ('dexter_ksheight', stage_dexter_ksheight), ('brox_size', stage_brox_size), ('brox_frey', stage_brox_frey),
    ('brox_grid', stage_brox_grid), ('brox_shadow', stage_brox_shadow), ('brox_sweep', stage_brox_sweep),
    ('brox_ap192', stage_brox_ap192), ('chris_qint', stage_chris_qint), ('elura_core', stage_elura_core),
    ('elura_z3', stage_elura_z3), ('lean_receipts', stage_lean_receipts), ('hygiene', stage_hygiene),
]


def main():
    global ARGS
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--stage', action='append', help='run only the named stage(s)')
    ap.add_argument('--ext-root', help='directory with the four pinned clones')
    ap.add_argument('--lean-root', help='directory with elan, chrisjlui_build, dexter_mathlib')
    ap.add_argument('--lean-all', action='store_true', help='recompile all 33 Dexter Lean files (default: four)')
    ap.add_argument('--sweep', type=int, default=400, help='conductor bound of the gp sweep (default 400)')
    ap.add_argument('--grid', type=int, default=4096, help='height bound of the exhaustive Frey grid (default 4096)')
    ap.add_argument('--shadow', type=int, default=2 ** 20, help='height bound of the sparse Frey decision (default 2^20)')
    ap.add_argument('--deliv', nargs='*', help='deliverable files for the hygiene scan')
    ap.add_argument('--json', help='write the tally as JSON')
    ap.add_argument('--list', action='store_true', help='list stages and exit')
    ARGS = ap.parse_args()
    if ARGS.ext_root:
        ARGS.ext_root = os.path.abspath(ARGS.ext_root)
    if ARGS.lean_root:
        ARGS.lean_root = os.path.abspath(ARGS.lean_root)
    if ARGS.list:
        print('\n'.join(n for n, _ in STAGES))
        return 0
    wanted = ARGS.stage or [n for n, _ in STAGES]
    unknown = [w for w in wanted if w not in dict(STAGES)]
    if unknown:
        print('unknown stage(s): ' + ', '.join(unknown))
        return 2
    per_stage = {}
    for name, fn in STAGES:
        if name not in wanted:
            continue
        before = dict(TALLY)
        t0 = time.time()
        print(f'[{name}]')
        try:
            fn()
        except Exception as exc:                                  # a crashed stage is a failed stage
            ok(False, f'{name}: exception {type(exc).__name__}: {exc}')
        per_stage[name] = {k: TALLY[k] - before[k] for k in TALLY}
        per_stage[name]['seconds'] = round(time.time() - t0, 1)
        d = per_stage[name]
        print(f"   {d['pass']} pass, {d['fail']} fail, {d['mutation_caught']} mutations caught, "
              f"{d['mutation_missed']} missed, {d['skipped']} skipped, {d['seconds']} s")
    verdict = 'PASS' if TALLY['fail'] == 0 and TALLY['mutation_missed'] == 0 else 'FAIL'
    print(f"TOTAL {TALLY['pass']} pass, {TALLY['fail']} fail, {TALLY['mutation_caught']} mutations caught, "
          f"{TALLY['mutation_missed']} missed, {TALLY['skipped']} skipped  =>  {verdict}")
    if ARGS.json:
        with open(ARGS.json, 'w') as fh:
            json.dump({'verdict': verdict, 'tally': TALLY, 'stages': per_stage, 'failures': FAILS, 'notes': NOTES}, fh, indent=1)
    return 0 if verdict == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())
