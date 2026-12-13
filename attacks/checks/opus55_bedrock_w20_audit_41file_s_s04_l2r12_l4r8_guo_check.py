#!/usr/bin/env python3
"""Independent hostile checks for the Opus 5.5 Bedrock Wave 20 audit, pinned at a18d74f.

Targets: 0a1340a sections S, A, M and D (41-file closure map); fe1ff44 S04 1.1, S05, S06 and S11
(56-Pro scout triage); 3c5d8ca Lane 2 R12 1.1, 1.2, (9) and the three 41959 ordinary totals;
fe1ff44 Lane 4 R8 1.3, 1.5 and 1.7; 315b2b9 Guo audit 1.9 to 1.12.
Python 3.10+, standard library only. No network, no repository reads, no files written.

  python3 -B this_file.py              # light checks
  python3 -B this_file.py --heavy      # also recompute the 41959 explicit-formula totals from scratch
  python3 -B this_file.py --selftest   # then every planted mutation must be rejected
Output is JSON lines. The last line is the summary. Exit status 0 iff everything passed.
"""
import argparse
import cmath
import itertools
import json
import math
import random
import sys
import time
from fractions import Fraction as Fr


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


CHECKS = {}
MUTS = {}


def check(name, muts=(), heavy=False):
    def deco(fn):
        CHECKS[name] = (fn, heavy)
        for m in muts:
            MUTS[m] = name
        return fn
    return deco


# ---------------------------------------------------------------- shared group helpers

def perm_mul(p, q):
    """(p*q)(i) = p(q(i)); permutations are tuples."""
    return tuple(p[i] for i in q)


def perm_inv(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def parity(p):
    n, seen, s = len(p), [False] * len(p), 0
    for i in range(n):
        if not seen[i]:
            j, c = i, 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                c += 1
            s += c - 1
    return s % 2


def cycle_type(p):
    n, seen, out = len(p), [False] * len(p), []
    for i in range(n):
        if not seen[i]:
            j, c = i, 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                c += 1
            out.append(c)
    return tuple(sorted(out, reverse=True))


def closure(gens, ident):
    seen = {ident}
    frontier = [ident]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = perm_mul(x, g)
                if y not in seen:
                    seen.add(y)
                    nxt.append(y)
        frontier = nxt
    return frozenset(seen)


def all_subgroups(elems, ident):
    subs = {}
    el = list(elems)
    for g in el:
        for h in el:
            H = closure((g, h), ident)
            if H not in subs:
                subs[H] = (g, h)
    return subs


def elem_order(p, ident):
    k, x = 1, p
    while x != ident:
        x = perm_mul(x, p)
        k += 1
    return k


# ---------------------------------------------------------------- T1 0a1340a section S

@check('t1_s2_monomial', muts=('s2_allow_stratum', 's2_drop_indicator'))
def t1_s2_monomial(mut):
    """ord_E(A_0) = k_E - sum_{i<=s} v_i + 1_{s>0} with k_E = sum v_i - 1 (exact for toric valuations)."""
    n = 0
    for t in range(2, 5):
        for s in range(0, t + 1):
            if s == t and mut != 's2_allow_stratum':
                continue  # the centre would be a closed stratum, which D does not contain
            for v in itertools.product(range(1, 5), repeat=t):
                k_e = sum(v) - 1
                ind = 0 if mut == 's2_drop_indicator' else (1 if s > 0 else 0)
                ord_a0 = k_e - sum(v[:s]) + ind
                bound = t - s - 1 + (1 if s > 0 else 0)
                need(ord_a0 >= bound, f'ord_E(A_0)={ord_a0} below t-s-1+1(s>0)={bound}')
                need(ord_a0 >= 1, f'ord_E(A_0)={ord_a0} at t={t} s={s} v={v}')
                n += 1
    return {'monomial_valuations': n}


def blowup_tower(start_s, steps, rng):
    """Random tower of point blowups over one centre P0 of a surface with snc boundary B.

    Tracked divisors carry the log discrepancy ell over (X, B): ell=0 on B, 1 on non-boundary divisors.
    Blowing up a point on the tracked set S gives ell_F = sum_{G in S} ell_G + 2 - |S| (|S| <= 2).
    Every exceptional F lies over P0, so F is a component of B_0 iff start_s > 0.
    Returns the list of ord_F(A_0) = ell_F - 1 + 1_{s>0}.
    """
    ell = {}
    adj = set()
    for i in range(start_s):
        ell[('B', i)] = 0
    if start_s == 2:
        adj.add(frozenset((('B', 0), ('B', 1))))
    through = [('B', i) for i in range(start_s)]
    out = []
    k = 0
    for step in range(steps):
        new = ('E', k)
        k += 1
        ell[new] = sum(ell[g] for g in through) + 2 - len(through)
        if len(through) == 2:
            adj.discard(frozenset(through))
        for g in through:
            adj.add(frozenset((g, new)))
        out.append(ell[new] - 1 + (1 if start_s > 0 else 0))
        exc = [g for g in ell if g[0] == 'E']
        e = rng.choice(exc)
        nbrs = [g for g in ell if frozenset((g, e)) in adj]
        if nbrs and rng.random() < 0.6:
            through = [e, rng.choice(nbrs)]
        else:
            through = [e]
    return out


@check('t1_s2_surface_towers', muts=('s2_corner_centre',))
def t1_s2_surface_towers(mut):
    rng = random.Random(20261213)
    starts = (0, 1) if mut != 's2_corner_centre' else (0, 1, 2)
    worst = {}
    trials = 0
    for s in starts:
        for _ in range(3000):
            vals = blowup_tower(s, rng.randint(1, 9), rng)
            worst[s] = min(worst.get(s, 99), min(vals))
            trials += 1
    for s, w in worst.items():
        need(w >= 1, f'ord_F(A_0)={w} for an exceptional divisor over a centre with s={s}')
    # the excluded stratum centre really does give a zero coefficient
    corner = min(min(blowup_tower(2, 3, rng)) for _ in range(50))
    need(corner == 0, 'corner centre should attain ord_F(A_0)=0')
    return {'towers': trials, 'min_ord_by_s': worst, 'corner_min': corner}


@check('t1_s2_cusp', muts=('cusp_M1',))
def t1_s2_cusp(mut):
    """y^2=x^3 resolved by three blowups: point types and multiplicities of the strict transform."""
    res = {}
    for s in (1, 0):  # s=1: boundary axis x=0 through the cusp; s=0: cusp in the torus interior
        ell, ordd = {}, {}
        # P1: the cusp point, on B (ell_B = 0) iff s=1, multiplicity 2
        ell['E1'] = 0 + 2 - 1 if s else 2
        ordd['E1'] = 2
        # P2: on E1 only (the strict transform of x=0 meets E1 elsewhere), multiplicity 1
        ell['E2'] = ell['E1'] + 1
        ordd['E2'] = ordd['E1'] + 1
        # P3: E1 meets E2 and the strict transform, multiplicity 1
        ell['E3'] = ell['E1'] + ell['E2']
        ordd['E3'] = ordd['E1'] + ordd['E2'] + 1
        a0 = tuple(ell[e] - 1 + (1 if s else 0) for e in ('E1', 'E2', 'E3'))
        lcoef = tuple(ordd[e] for e in ('E1', 'E2', 'E3'))
        m = max(-(-l // a) for l, a in zip(lcoef, a0))
        if mut == 'cusp_M1':
            m = 1
        need(all(l <= m * a for l, a in zip(lcoef, a0)), f'L={lcoef} not below {m}*A_0={a0}')
        res[f's={s}'] = {'A0': a0, 'L': lcoef, 'M': m}
    need(res['s=1']['A0'] == (1, 2, 3) and res['s=1']['L'] == (2, 3, 6), 'boundary cusp data')
    need(res['s=0']['A0'] == (1, 2, 4) and res['s=0']['L'] == (2, 3, 6), 'interior cusp data')
    return res


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


@check('t1_s3_count6_identity', muts=('count6_sign_B',))
def t1_s3_count6_identity(mut):
    """x*a(1-Re w)+c+2Re(e z w) = (Ax+C)(1-Re w)+B Im w+E with C=-2Re(ez), B=-2Im(ez), E=c+2Re(ez)."""
    rng = random.Random(7)
    n = 0
    for _ in range(400):
        k = Fr(rng.randint(1, 9), rng.randint(1, 5))
        b = (k * 3 / 5, k * 4 / 5)            # |b| = k
        z = (Fr(-3, 5), Fr(4, 5))              # z = -|b|/b, so b z = -|b|
        bz = gmul(b, z)
        need(bz == (-k, 0), 'b z = -|b|')
        e = (Fr(rng.randint(-20, 20), rng.randint(1, 7)), Fr(rng.randint(-20, 20), rng.randint(1, 7)))
        c = Fr(rng.randint(-30, 30), rng.randint(1, 4))
        tt = Fr(rng.randint(-50, 50), rng.randint(1, 13))
        w = ((1 - tt * tt) / (1 + tt * tt), 2 * tt / (1 + tt * tt))
        x = rng.randint(0, 10**6)
        a = 2 * k
        lead = a + 2 * gmul(b, gmul(z, w))[0]  # a + 2 Re(b lambda^m) with lambda^m = z w
        need(lead == a * (1 - w[0]), 'leading term a(1-Re w)')
        ez = gmul(e, z)
        lhs = x * lead + c + 2 * gmul(ez, w)[0]
        A, C, E = a, -2 * ez[0], c + 2 * ez[0]
        B = -2 * ez[1] if mut != 'count6_sign_B' else 2 * ez[1]
        rhs = (A * x + C) * (1 - w[0]) + B * w[1] + E
        need(lhs == rhs, 'count-six normal form identity')
        n += 1
    return {'exact_instances': n}


def dominant_configs(maxcount, allow_negative_real):
    """Multisets of dominant roots: optional positive real root of degree r, optional negative real
    root (only with the mutation), and conjugate pairs of degrees d_i. Count = sum of coefficients."""
    out = []
    reals = [None] + list(range(0, maxcount))
    negs = [None] + (list(range(0, maxcount)) if allow_negative_real else [])
    for r in reals:
        for rn in negs:
            base = (0 if r is None else r + 1) + (0 if rn is None else rn + 1)
            if base > maxcount:
                continue
            rem = maxcount - base

            def pairs(rem, mind):
                yield ()
                for d in range(mind, rem):
                    if 2 * (d + 1) <= rem:
                        for rest in pairs(rem - 2 * (d + 1), d):
                            yield (d,) + rest
            for ps in pairs(rem, 0):
                cnt = base + sum(2 * (d + 1) for d in ps)
                if cnt == 0:
                    continue
                out.append((r, rn, ps, cnt))
    return out


@check('t1_s3_count_cases', muts=('count_allow_neg_real',))
def t1_s3_count_cases(mut):
    """Residual (neither stable nor oscillating by the leading term) needs a real and a pair at the top degree d0>0."""
    residual = set()
    for r, rn, ps, cnt in dominant_configs(7, mut == 'count_allow_neg_real'):
        degs = [x for x in (r, rn) if x is not None] + list(ps)
        d0 = max(degs)
        real_top = (r == d0) or (rn == d0)
        pair_top = any(d == d0 for d in ps)
        if d0 > 0 and real_top and pair_top:
            need(cnt >= 3 * (d0 + 1), 'residual count below 3(d0+1)')
            residual.add((r, rn, ps, cnt))
    need(residual == {(1, None, (1,), 6)}, f'residual configurations through count 7: {sorted(residual, key=str)}')
    return {'residual_through_7': [list(map(str, x)) for x in residual]}


@check('t1_s3_one_sided_returns', muts=('return_c6',))
def t1_s3_one_sided_returns(mut):
    """Convergent returns 0 < {m alpha - beta} < 2/q with m < q, unbounded m, and negativity for |B| >= 7A."""
    c_crit = 6 if mut == 'return_c6' else 7
    need(2 * math.pi < c_crit, f'2 pi A < {c_crit} A fails')
    alpha = (math.sqrt(5) - 1) / 2
    beta = 0.3141
    fib = [1, 2]
    while fib[-1] < 300000:
        fib.append(fib[-1] + fib[-2])
    ms = []
    for q in fib[5:]:
        pts = sorted((m * alpha) % 1.0 for m in range(q))
        gaps = [pts[i + 1] - pts[i] for i in range(q - 1)] + [1 - pts[-1] + pts[0]]
        need(max(gaps) < 2.0 / q, f'gap {max(gaps)} not below 2/q at q={q}')
        best = None
        for m in range(1, q):
            fr = (m * alpha - beta) % 1.0
            if 0 < fr < 2.0 / q:
                best = m if best is None else best
                theta = 2 * math.pi * fr
                k = float(m)  # A=1, C=0
                f = k * (1 - math.cos(theta)) - c_crit * math.sin(theta)
                if m >= 50:
                    need(f < 0, f'f(m)={f} not negative at m={m}, q={q}')
                need(theta < 4 * math.pi / m, 'return outside 4 pi/m')
        need(best is not None, f'no favourable return below q={q}')
        ms.append(best)
    need(max(ms) > 10000, 'returns did not become unbounded')
    return {'denominators': len(ms), 'largest_first_return': max(ms)}


@check('t1_s3_period', muts=('phi_j_over_2',))
def t1_s3_period(mut):
    """phi(j)^2 >= j/2 for all j; then a root of unity of order j in degree f has j <= 2f^2 <= (2f)^(f+1)."""
    n = 200000
    phi = list(range(n + 1))
    for p in range(2, n + 1):
        if phi[p] == p:
            for k in range(p, n + 1, p):
                phi[k] -= phi[k] // p
    for j in range(1, n + 1):
        if mut == 'phi_j_over_2':
            need(2 * phi[j] >= j, f'phi({j})={phi[j]} < {j}/2')
        else:
            need(2 * phi[j] * phi[j] >= j, f'phi({j})^2 < {j}/2')
    for f in range(1, 61):
        need(2 * f * f <= (2 * f) ** (f + 1), f'2f^2 > (2f)^(f+1) at f={f}')
    return {'phi_checked_through': n}


# ---------------------------------------------------------------- T1 0a1340a sections A, M, D

@check('t1_A_active_index', muts=('A_weight',))
def t1_A_active_index(mut):
    """f_j(H)=(j+1)(H-L_j)/(j+2); f_{j+1}-f_j=(H-X_j)/((j+2)(j+3)); one active index."""
    rng = random.Random(11)
    # small stand-ins with strictly increasing differences, as for L_{j+1} = L_j^4096
    for seq in ([3 ** j + j * j for j in range(9)], [2 ** (2 ** j) for j in range(7)], [5, 9, 20, 60, 300, 4000, 10**6]):
        L = [Fr(v) for v in seq]
        J = len(L) - 1
        def f(j, H):
            return Fr(j + 1) * (H - L[j]) / (j + 2)
        w = (lambda j: (j + 1) ** 2) if mut == 'A_weight' else (lambda j: (j + 2) ** 2)
        X = [L[j] + w(j) * (L[j + 1] - L[j]) for j in range(J)]
        need(all(X[j] < X[j + 1] for j in range(J - 1)), 'X_j increase')
        for _ in range(300):
            H = Fr(rng.randint(0, int(X[-1]) + 5), rng.randint(1, 3))
            for j in range(J - 1):
                need(f(j + 1, H) - f(j, H) == (H - X[j]) / ((j + 2) * (j + 3)), 'consecutive difference')
            i = next((k for k in range(J) if H <= X[k]), None)
            if i is None:
                continue
            best = max(f(j, H) for j in range(J))
            need(f(i, H) == best, 'active index attains the maximum')
            for r2 in (best - 1, best, best + 1):
                need((r2 >= best) == ((i + 2) * r2 >= (i + 1) * (H - L[i])), 'single integer comparison')
    # tower bookkeeping as exponent arithmetic: log2 log2 L_j = 12 j + 90
    for j in range(40):
        need((12 * j + 102) == (12 * j + 90) + 12, 'L_{j+1} = L_j^4096')
        need(2 ** (12 * j + 102) * 2 == 2 ** (12 * j + 103), 'L_{j+1}^2 = T_2(12j+103)')
    return {'sequences': 3}


@check('t1_M_dstar', muts=('dstar_minus1',))
def t1_M_dstar(mut):
    two420, k = 2 ** 420, 2 * 10 ** 9
    dstar = -(-two420 // k)
    need(k * dstar >= two420 > k * (dstar - 1), 'ceil')
    d = dstar - 1 if mut == 'dstar_minus1' else dstar
    need(k * d >= two420, f'delta exponent 2^420 exceeds 2e9*d at d={d}')
    need(k * d >= 2 ** 55, 'd^(2^55) <= (15d)^(2e9 d)')
    need(all(1 + math.log(dd) <= dd for dd in range(1, 5000)), '1 + log d <= d')
    # row 34: q(d, 36m+40) = ((d+3)!)^160 (36m+42)^2 <= x^(160x), x = d+36m+40
    nit = []
    for dd in range(1, 25):
        for m in range(0, 4):
            x = dd + 36 * m + 40
            q = math.factorial(dd + 3) ** 160 * (36 * m + 42) ** 2
            need(q <= x ** (160 * x), 'row-34 bound')
            need(40 * x * x <= x ** 3 < 2 ** x, 'row-34 tower step')
            if 36 * m + 42 > x:
                nit.append((dd, m))
    need(all(dd == 1 for dd, _ in nit) and nit, 'expected nit only at d=1')
    return {'d_star_bits': dstar.bit_length(), 'row34_nit_(n+2)>x_at': sorted({dd for dd, _ in nit})}


S4_CHARS = {  # cycle type -> values of 1, sign, 2, 3, 3'
    (1, 1, 1, 1): (1, 1, 2, 3, 3), (2, 1, 1): (1, -1, 0, 1, -1), (2, 2): (1, 1, 2, -1, -1),
    (3, 1): (1, 1, -1, 0, 0), (4,): (1, -1, 0, -1, 1),
}


@check('t1_D_permutation_differences', muts=('D_drop_join',))
def t1_D_permutation_differences(mut):
    """dim V^{H cap J} + dim V^{<H,J>} - dim V^H - dim V^J >= 0 in S_4, plus the transvection commutator."""
    ident = tuple(range(4))
    s4 = list(itertools.permutations(range(4)))
    subs = list(all_subgroups(s4, ident))
    need(len(subs) == 30, f'S_4 has {len(subs)} subgroups')
    def fixdim(H, k):
        return Fr(sum(S4_CHARS[cycle_type(h)][k] for h in H), len(H))
    gens = all_subgroups(s4, ident)
    n = 0
    for H in subs:
        for J in subs:
            join = closure(tuple(H | J), ident)
            meet = H & J
            for k in range(5):
                val = fixdim(meet, k) - fixdim(H, k) - fixdim(J, k)
                if mut != 'D_drop_join':
                    val += fixdim(join, k)
                need(val >= 0, f'negative multiplicity {val}')
                n += 1
    # complex conjugation diag(1,-1) against the upper transvection
    c, u = ((1, 0), (0, -1)), ((1, 1), (0, 1))
    def mm(a, b):
        return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)) for i in range(2))
    cinv, uinv = c, ((1, -1), (0, 1))
    comm = mm(mm(c, u), mm(cinv, uinv))
    need(comm == ((1, -2), (0, 1)), 'commutator [[1,-2],[0,1]]')
    need(all(-2 % p != 0 for p in (3, 5, 7, 11, 13)), 'nontrivial modulo odd primes')
    # 3 + 4 cos t + cos 2t = 2 (1 + cos t)^2 at rational cosines
    need(all(3 + 4 * x + (2 * x * x - 1) == 2 * (1 + x) ** 2 for x in (Fr(i, 17) for i in range(-17, 18))), 'trig identity')
    return {'pairs_times_irreps': n}


# ---------------------------------------------------------------- T2 fe1ff44 scout triage

def mat_mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def det2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


@check('t2_S04_smith_kernel', muts=('S04_exp_2m',))
def t2_S04_smith_kernel(mut):
    """D = U(a)L(b) - L(b)U(a) = diag(ab,-ab). On every D-stable lattice the kernel on (Q/Z)^2 has |det D| points."""
    n_lat = 0
    for a in range(1, 4):
        for b in range(1, 4):
            U = [[1, a], [0, 1]]
            Lm = [[1, 0], [b, 1]]
            UL, LU = mat_mul(U, Lm), mat_mul(Lm, U)
            D = [[UL[i][j] - LU[i][j] for j in range(2)] for i in range(2)]
            need(D == [[a * b, 0], [0, -a * b]], 'commutator difference')
            N = abs(det2(D))
            for al in range(1, 7):
                for de in range(1, 7):
                    if al * de > 8:
                        continue
                    for be in range(al):
                        G = [[al, be], [0, de]]          # columns (al,0) and (be,de)
                        dg = det2(G)
                        Gi = [[Fr(G[1][1], dg), Fr(-G[0][1], dg)], [Fr(-G[1][0], dg), Fr(G[0][0], dg)]]
                        mats = [mat_mul(mat_mul(Gi, M), G) for M in (U, Lm)]
                        if not all(x.denominator == 1 for M in mats for row in M for x in row):
                            continue  # lattice not Galois stable
                        Dp = mat_mul(mat_mul(Gi, D), G)
                        Dp = [[int(x) for x in row] for row in Dp]
                        cnt = sum(1 for i in range(N) for j in range(N)
                                  if (Dp[0][0] * i + Dp[0][1] * j) % N == 0 and (Dp[1][0] * i + Dp[1][1] * j) % N == 0)
                        need(cnt == N == (a * b) ** 2, f'kernel {cnt} on lattice {G}')
                        n_lat += 1
            # with a, b <= dI the m=1 kernel (ab)^2 is at most (dI)^4, sharp at a = b = dI
            dI = max(a, b)
            exp = 2 if mut == 'S04_exp_2m' else 4
            need((a * b) ** 2 <= dI ** exp, f'(ab)^2m={(a * b) ** 2} exceeds (dI)^{exp}')
    return {'stable_lattices': n_lat}


def ec_add(P, Q, a):
    """Group law on y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6 over Q; None is the origin."""
    a1, a2, a3, a4, a6 = a
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and y1 + y2 + a1 * x2 + a3 == 0:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam * x1
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


@check('t2_S04_guard_37a1', muts=('S04_unguarded_set',))
def t2_S04_guard_37a1(mut):
    """17 distinct rational multiples of (0,0) on 37a1: a finite Galois-stable SET with trivial action exceeding 16."""
    a = (0, 0, 1, -1, 0)
    P = (Fr(0), Fr(0))
    pts, Q = [], None
    for k in range(1, 18):
        Q = ec_add(Q, P, a)
        need(Q is not None, f'{k}P is the origin')
        pts.append(Q)
    need(len(set(pts)) == 17, 'multiples distinct')
    # Nagell-Lutz on Y^2 = X^3 - 16X + 16 (X = 4x, Y = 8y + 4): 7P has X = -20/9, so P has infinite order
    X7 = 4 * pts[6][0]
    need(pts[6] == (Fr(-5, 9), Fr(8, 27)) and X7.denominator != 1, '7P is not integral on the short model')
    for x, y in pts:
        need((8 * y + 4) ** 2 == (4 * x) ** 3 - 16 * (4 * x) + 16, 'short model')
    bound = (1 * 2) ** 4  # d = 1, m = 1, adelic index 2
    if mut == 'S04_unguarded_set':
        need(len(pts) <= bound, f'unguarded set statement: |T|={len(pts)} > (dI)^(4m)={bound}')
    need(len(pts) > bound, 'the counterexample needs more than (dI)^4 points')
    return {'set_size': len(pts), 'bound': bound}


@check('t2_S05_S06_S11', muts=('S06_sign', 'S11_mu'))
def t2_S05_S06_S11(mut):
    # S05: x^3 - 4x^2 - 3x + 1, Newton power sums and the trace-form discriminant 697 = 17 * 41
    e1, e2, e3 = 4, -3, -1
    ps = [3, e1]
    ps.append(e1 * ps[1] - 2 * e2)
    ps.append(e1 * ps[2] - e2 * ps[1] + 3 * e3)
    ps.append(e1 * ps[3] - e2 * ps[2] + e3 * ps[1])
    need(ps == [3, 4, 22, 97, 450], f'power sums {ps}')
    g = [[ps[i + j] for j in range(3)] for i in range(3)]
    dg = (g[0][0] * (g[1][1] * g[2][2] - g[1][2] * g[2][1]) - g[0][1] * (g[1][0] * g[2][2] - g[1][2] * g[2][0])
          + g[0][2] * (g[1][0] * g[2][1] - g[1][1] * g[2][0]))
    need(dg == 697 == 17 * 41, f'Gram determinant {dg}')
    # S06: (p + 1 - (p^2 + p * p^-2)) / p = -(p-1)^2 (p+1) / p^2
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        lhs = (p + 1 - (p * p + Fr(p, p * p))) / p
        rhs = Fr((p - 1) ** 2 * (p + 1), p * p) * (1 if mut == 'S06_sign' else -1)
        need(lhs == rhs, f'S06 residual at p={p}')
    # S11: a_{r^2} = (-1)^Omega(r) r gives L(s) = zeta(4s-2)/zeta(2s-1)
    n = 20000
    big_omega, mob = [0] * (n + 1), [1] * (n + 1)
    for p in range(2, n + 1):
        if big_omega[p] == 0 and p > 1 and all(p % q for q in range(2, int(p ** 0.5) + 1)):
            pk = p
            while pk <= n:
                for k in range(pk, n + 1, pk):
                    big_omega[k] += 1
                pk *= p
            for k in range(p, n + 1, p):
                mob[k] = -mob[k]
            for k in range(p * p, n + 1, p * p):
                mob[k] = 0
    a = [0] * (n + 1)
    r = 1
    while r * r <= n:
        a[r * r] = (mob[r] if mut == 'S11_mu' else (-1) ** big_omega[r]) * r
        r += 1
    c = [0] * (n + 1)
    m = 1
    while m * m <= n:
        for d in range(1, n // (m * m) + 1):
            if a[d]:
                c[d * m * m] += a[d] * m
        m += 1
    for k in range(1, n + 1):
        r4 = round(k ** 0.25)
        want = r4 * r4 if r4 ** 4 == k else 0
        need(c[k] == want, f'S11 coefficient at {k}: {c[k]} vs {want}')
    return {'power_sums': ps, 'S11_checked_through': n}


# ---------------------------------------------------------------- T3 3c5d8ca Lane 2 R12

def q5(a, b=0):
    return (Fr(a), Fr(b))


def q5mul(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q5add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q5float(x):
    return float(x[0]) + float(x[1]) * math.sqrt(5)


PHI = (Fr(1, 2), Fr(1, 2))
PSI = (Fr(1, 2), Fr(-1, 2))  # 1 - phi
A5_CLASS_SIZES = (1, 15, 20, 12, 12)
A5_CHARS = (  # classes: 1, (12)(34), (123), 5A, 5B
    (q5(1), q5(1), q5(1), q5(1), q5(1)),
    (q5(3), q5(-1), q5(0), PHI, PSI),
    (q5(3), q5(-1), q5(0), PSI, PHI),
    (q5(4), q5(0), q5(1), q5(-1), q5(-1)),
    (q5(5), q5(1), q5(-1), q5(0), q5(0)),
)
_A5 = {}


def a5_data():
    if _A5:
        return _A5
    ident = tuple(range(5))
    els = [p for p in itertools.permutations(range(5)) if parity(p) == 0]
    idx = {p: i for i, p in enumerate(els)}
    mul = [[idx[perm_mul(p, q)] for q in els] for p in els]
    g0 = (1, 2, 3, 4, 0)
    five_a = {perm_mul(perm_mul(x, g0), perm_inv(x)) for x in els}
    cls = []
    for p in els:
        ct = cycle_type(p)
        cls.append({(1, 1, 1, 1, 1): 0, (2, 2, 1): 1, (3, 1, 1): 2}.get(ct, 3 if p in five_a else 4))
    need(tuple(cls.count(k) for k in range(5)) == A5_CLASS_SIZES, 'A_5 class sizes')
    e = idx[ident]
    def clos(gens):
        seen, fr = {e}, [e]
        while fr:
            nx = []
            for x in fr:
                for g in gens:
                    y = mul[x][g]
                    if y not in seen:
                        seen.add(y)
                        nx.append(y)
            fr = nx
        return frozenset(seen)
    subs = {}
    for g in range(60):
        for h in range(60):
            H = clos((g, h))
            if H not in subs:
                subs[H] = (g, h)
    _A5.update(els=els, idx=idx, mul=mul, cls=cls, e=e, clos=clos, subs=subs)
    return _A5


def a5_inner(f, chi):
    tot = q5(0)
    for k in range(5):
        tot = q5add(tot, q5mul(q5(A5_CLASS_SIZES[k]), q5mul(f[k], chi[k])))
    return (tot[0] / 60, tot[1] / 60)


def perm_char_vector(H, cls):
    cnt = [0] * 5
    for h in H:
        cnt[cls[h]] += 1
    f = tuple(q5(Fr(60, A5_CLASS_SIZES[k]) * cnt[k] / len(H)) for k in range(5))
    vec = []
    for chi in A5_CHARS:
        v = a5_inner(f, chi)
        need(v[1] == 0 and v[0].denominator == 1, 'permutation multiplicity not integral')
        vec.append(int(v[0]))
    return tuple(vec)


EXC = {(0, 1, 1, 2, 1): 19, (0, 1, 1, 4, 3): 37, (0, 2, 2, 4, 3): 43}


@check('t3_A5_census', muts=('A5_drop_join',))
def t3_A5_census(mut):
    d = a5_data()
    for i in range(5):
        for j in range(5):
            v = a5_inner(A5_CHARS[i], A5_CHARS[j])
            need(v == (Fr(int(i == j)), Fr(0)), 'A_5 character orthonormality')
    subs = d['subs']
    need(len(subs) == 59, f'{len(subs)} subgroups')
    pv = {H: perm_char_vector(H, d['cls']) for H in subs}
    counts, vecs = {}, set()
    for H, gh in subs.items():
        for K, gk in subs.items():
            join = d['clos'](gh + gk)
            meet = H & K
            parts = [pv[meet], pv[join], pv[H], pv[K]]
            sgn = (1, 0 if mut == 'A5_drop_join' else 1, -1, -1)
            mu = tuple(sum(s * p[i] for s, p in zip(sgn, parts)) for i in range(5))
            vecs.add(mu)
            if mu in EXC:
                counts[EXC[mu]] = counts.get(EXC[mu], 0) + 1
    need(len(vecs) == 28, f'{len(vecs)} distinct join-meet vectors')
    need(counts == {19: 150, 37: 30, 43: 60}, f'exceptional counts {counts}')
    for mu in vecs - set(EXC):
        z0, a, a2, b, c = mu
        need(z0 == 0 and a == a2, f'vector {mu} not of the form (0,a,a,b,c)')
        ell = max(0, b - a)
        need(min(b - 2 * ell, a - b + ell, c - 2 * ell) >= 0, f'monomial decomposition fails at {mu}')
        recon = tuple(ell * u + (b - 2 * ell) * j + (a - b + ell) * p + (c - 2 * ell) * f5 for u, j, p, f5 in
                      zip((0, 1, 1, 2, 2), (0, 1, 1, 1, 0), (0, 1, 1, 0, 0), (0, 0, 0, 0, 1)))
        need(recon == mu, 'decomposition identity')
    for mu in EXC:
        z0, a, a2, b, c = mu
        ell = max(0, b - a)
        need(min(b - 2 * ell, a - b + ell, c - 2 * ell) < 0, f'exception {mu} would decompose')
    return {'subgroups': 59, 'pairs': 3481, 'vectors': len(vecs), 'exceptional': counts}


def hecke_ok(m, x, y, z, w):
    p = x + y
    return min(m, m + z, p, p + z, w, x + z + w, y + z + w) >= 0


@check('t3_hecke_depths', muts=('R37_depth_half', 'id2_coeff'))
def t3_hecke_depths(mut):
    rng = random.Random(3)
    for _ in range(2000):
        m, x, y, z, w = (rng.randint(-9, 9) for _ in range(5))
        p, j = x + y, x + y + z
        r19, r37, r43 = p + 2 * z + w, p + 4 * z + 3 * w, 2 * p + 4 * z + 3 * w
        need(3 * r19 == r37 + (j if mut == 'id2_coeff' else 2 * j), 'identity 3R19 = R37 + 2j')
        need(r43 == r37 + p, 'identity R43 = R37 + p')
    rng_box = range(-8, 9)
    for m in range(0, 5):
        mins = [10**9] * 3
        fail37 = set()
        for x in rng_box:
            for y in rng_box:
                for z in range(-m, 9):
                    for w in range(0, 9):
                        if not hecke_ok(m, x, y, z, w):
                            continue
                        p = x + y
                        r = (p + 2 * z + w, p + 4 * z + 3 * w, 2 * p + 4 * z + 3 * w)
                        mins = [min(u, v) for u, v in zip(mins, r)]
                        if m == 1 and r[1] < 0:
                            fail37.add((x, y, z, w))
        want = (-(m // 2), -(m // 2) if mut == 'R37_depth_half' else -2 * m, -(m // 2))
        need(tuple(mins) == want, f'pole depths at m={m}: {mins} vs {want}')
        if m == 1:
            pattern = {(x, y, -1, 0) for x in range(1, 3) for y in range(1, 3) if x + y in (2, 3)}
            need(fail37 == pattern, f'm=1 failure set {sorted(fail37)}')
    for W, orders in (((1, 1, 1, -1, 0), (0, -2, 0)), ((2, 1, 1, -2, 1), (-1, -3, -1))):
        m, x, y, z, w = W
        p = x + y
        need(hecke_ok(*W), f'{W} violates (1)')
        need((p + 2 * z + w, p + 4 * z + 3 * w, 2 * p + 4 * z + 3 * w) == orders, f'orders on {W}')
    return {'box': '[-8,8]^2 x [-m,8] x [0,8], m<=4'}


def restriction_multiplicities(H, W, d):
    """Multiplicities of W|_H on the irreducibles of H, for H of type A_4, D_10 or S_3 inside A_5."""
    els, mul, cls, e = d['els'], d['mul'], d['cls'], d['e']
    chis = [sum(c * q5float(ch[k]) for c, ch in zip(W, A5_CHARS)) for k in range(5)]
    wv = {h: chis[cls[h]] for h in H}
    order = {h: elem_order(els[h], tuple(range(5))) for h in H}
    n = len(H)
    irr = []
    if n == 12:
        V = {h for h in H if order[h] <= 2}
        t = next(h for h in H if order[h] == 3)
        coset = {}
        for h in H:
            for k in range(3):
                tk = e
                for _ in range(k):
                    tk = mul[tk][t]
                if any(mul[tk][v] == h for v in V):
                    coset[h] = k
        om = cmath.exp(2j * math.pi / 3)
        for jj in range(3):
            irr.append({h: om ** (jj * coset[h]) for h in H})
        irr.append({h: (3 if order[h] == 1 else -1 if order[h] == 2 else 0) for h in H})
    elif n == 10:
        r = next(h for h in H if order[h] == 5)
        powk = {}
        x = e
        for k in range(5):
            powk[x] = k
            x = mul[x][r]
        irr.append({h: 1 for h in H})
        irr.append({h: (-1 if order[h] == 2 else 1) for h in H})
        for hh in (1, 2):
            irr.append({h: (0 if order[h] == 2 else 2 * math.cos(2 * math.pi * hh * powk[h] / 5)) for h in H})
    elif n == 6:
        irr.append({h: 1 for h in H})
        irr.append({h: (-1 if order[h] == 2 else 1) for h in H})
        irr.append({h: (2 if order[h] == 1 else 0 if order[h] == 2 else -1) for h in H})
    else:
        raise Fail('unexpected maximal subgroup order')
    dims = sum(abs(ch[e]) ** 2 for ch in irr)
    need(abs(dims - n) < 1e-9, 'irreducible dimensions')
    mults = []
    for ch in irr:
        v = sum(wv[h] * complex(ch[h]).conjugate() for h in H) / n
        need(abs(v.imag) < 1e-9 and abs(v.real - round(v.real)) < 1e-9, 'non-integral multiplicity')
        mults.append(round(v.real))
    return mults


@check('t3_W_proper_subgroups', muts=('W_mut',))
def t3_W_proper_subgroups(mut):
    """W1, W2 restrict to genuine characters on every maximal (hence every proper) subgroup, but not on A_5."""
    d = a5_data()
    reps = {}
    for H in d['subs']:
        if len(H) in (12, 10, 6) and len(H) not in reps:
            reps[len(H)] = H
    need(sorted(reps) == [6, 10, 12], 'maximal subgroup types')
    ws = [(1, 1, 1, -1, 0), (2, 1, 1, -2, 1)]
    if mut == 'W_mut':
        ws = [(1, 1, 1, -1, -1)]
    out = {}
    for W in ws:
        vals = []
        for k in range(5):
            v = q5(0)
            for c, ch in zip(W, A5_CHARS):
                v = q5add(v, q5mul(q5(c), ch[k]))
            vals.append(v)
        for n, H in reps.items():
            mults = restriction_multiplicities(H, W, d)
            need(min(mults) >= 0, f'{W} not genuine on the subgroup of order {n}: {mults}')
        need(min(W) < 0, 'W itself is not genuine on A_5')
        out[str(W)] = [str(v[0]) if v[1] == 0 else f'{v[0]}+{v[1]}r5' for v in vals]
    if mut is None:
        need(out['(1, 1, 1, -1, 0)'] == ['3', '-1', '0', '3', '3'], 'W1 class values')
        need(out['(2, 1, 1, -2, 1)'] == ['5', '1', '-1', '5', '5'], 'W2 class values')
    return {'class_values': out}


def quat_mul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    def s(*terms):
        tot = q5(0)
        for sg, x, y in terms:
            pr = q5mul(x, y)
            tot = (tot[0] + sg * pr[0], tot[1] + sg * pr[1])
        return tot
    return (s((1, a0, b0), (-1, a1, b1), (-1, a2, b2), (-1, a3, b3)),
            s((1, a0, b1), (1, a1, b0), (1, a2, b3), (-1, a3, b2)),
            s((1, a0, b2), (-1, a1, b3), (1, a2, b0), (1, a3, b1)),
            s((1, a0, b3), (1, a1, b2), (-1, a2, b1), (1, a3, b0)))


@check('t3_frobenius_schur', muts=('nu_spin_real',))
def t3_frobenius_schur(mut):
    d = a5_data()
    nus = []
    for ch in A5_CHARS:
        tot = q5(0)
        for g in range(60):
            tot = q5add(tot, ch[d['cls'][d['mul'][g][g]]])
        nus.append((tot[0] / 60, tot[1] / 60))
    need(nus == [(Fr(1), Fr(0))] * 5, 'all A_5 irreducibles are real')
    nu37 = sum(c * int(n[0]) for c, n in zip((0, 1, 1, 4, 3), nus))
    need(nu37 == 9, 'nu(R_37) = 9')
    zero, half = q5(0), (Fr(1, 2), Fr(0))
    hphi, hphinv = (Fr(1, 4), Fr(1, 4)), (Fr(-1, 4), Fr(1, 4))
    def neg(x):
        return (-x[0], -x[1])
    ico = set()
    for i in range(4):
        for sg in (1, -1):
            v = [zero] * 4
            v[i] = q5(sg)
            ico.add(tuple(v))
    for sg in itertools.product((1, -1), repeat=4):
        ico.add(tuple(half if s > 0 else neg(half) for s in sg))
    base = (zero, half, hphinv, hphi)
    for p in itertools.permutations(range(4)):
        if parity(p) == 0:
            for sg in itertools.product((1, -1), repeat=3):
                v = [base[0], base[1] if sg[0] > 0 else neg(base[1]),
                     base[2] if sg[1] > 0 else neg(base[2]), base[3] if sg[2] > 0 else neg(base[3])]
                ico.add(tuple(v[p[k]] for k in range(4)))
    need(len(ico) == 120, f'{len(ico)} icosians')
    for q in ico:
        nrm = q5(0)
        for c in q:
            nrm = q5add(nrm, q5mul(c, c))
        need(nrm == q5(1), 'unit icosian')
    il = list(ico)
    for a in il:
        for b in il:
            need(quat_mul(a, b) in ico, 'icosians closed under multiplication')
    tot = q5(0)
    for q in il:
        sq = quat_mul(q, q)
        tot = q5add(tot, (2 * sq[0][0], 2 * sq[0][1]))
    nu2 = (tot[0] / 120, tot[1] / 120)
    claimed = 1 if mut == 'nu_spin_real' else -1
    need(nu2 == (Fr(claimed), Fr(0)), f'binary icosahedral 2a indicator {nu2}')
    return {'nu_A5': [str(n[0]) for n in nus], 'nu_R37': nu37, 'nu_2a': str(nu2[0])}


@check('t3_poisson_and_kernel', muts=('poisson_halfwidth', 'h_quarter'))
def t3_poisson_and_kernel(mut):
    jmax = 100000
    scale = 0.5 if mut == 'poisson_halfwidth' else 1.0
    for u in (0.1, 0.25, 0.5, 0.73):
        s = 0.0
        for j in range(-jmax, jmax + 1):
            x = math.pi * (j - u) * scale
            s += (math.sin(x) / x) ** 2
        tail = 2.0 / (math.pi ** 2 * (jmax - 1)) / scale ** 2
        need(abs(s - 1.0) <= tail + 1e-9, f'sum of sinc^2 at u={u}: {s}')
    def sinc(x):
        return 1.0 if x == 0 else math.sin(x) / x
    def h(t):
        return (25 * sinc(7 * t) ** 2 + 10 * sinc(7 * t) * sinc(4 * t) + sinc(4 * t) ** 2) / 36
    for t in [i / 97 for i in range(-300, 301)]:
        need(abs(h(t) - (5 * sinc(7 * t) + sinc(4 * t)) ** 2 / 36) < 1e-12, 'h is a square')
    grid = [i / 4000 for i in range(1001)]
    need(all(h(grid[i]) > h(grid[i + 1]) for i in range(1000)), 'h decreases on [0,1/4]')
    two_h = 2 * h(0.25)
    lower = 0.7414 if mut == 'h_quarter' else 0.7412
    need(two_h > lower, f'2h(1/4) = {two_h} not above {lower}')
    need(h(0) == 1.0 and two_h > 0.7256851665684193 + 0.015, 'the costs exceed every observed total')
    return {'2h(1/4)': round(two_h, 9)}


# ---------------------------------------------------------------- T4 fe1ff44 Lane 4 R8

def vp(x, p):
    x = Fr(x)
    need(x != 0, 'valuation of zero')
    v, n, d = 0, x.numerator, x.denominator
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def hred(x):
    """Height of a point of P^1(Q) given as (num, den)."""
    n, d = x
    g = math.gcd(n, d)
    return max(abs(n // g), abs(d // g))


@check('t4_cross_ratio_norm', muts=('G_coeff', 'chi_p2', 'cr_no_factor4'))
def t4_cross_ratio_norm(mut):
    out = {}
    for R in (3, 5, 7, 9, 11):
        for eps in (1, -1):
            B = R ** 16
            N, D, c = B - 4 * eps, B + 4 * eps, B * B + 16
            F = abs(2 * N ** 4 - D ** 4)
            coef = 64 if mut == 'G_coeff' else 128
            G = abs(F ** 4 - coef * N ** 4 * (D ** 4 - N ** 4) * D ** 8)
            z1 = Fr(N ** 4, D ** 4)
            S = -64 * z1 * (1 - z1) / (1 - 2 * z1) ** 4
            need(abs(1 + 2 * S) == Fr(G, F ** 4), 'Norm(1 - 2 z_2) = 1 + 2S = +-G_*/F^4')
            need(2 * G > c ** 8 and G < 2 * c ** 8, 'c^8/2 < G_* < 2 c^8')
            need(abs(Fr(G, c ** 8) - 1) <= Fr(6000, B), '|G_*/c^8 - 1| <= 6000/B')
            need(math.gcd(G, 2 * N * D * c * R * F) == 1, 'supports of G_* and 2NDcRF disjoint')
            need(G % 3 != 0, '3 does not divide G_*')
            out[f'R={R},eps={eps}'] = round(float(Fr(G, c ** 8)) - 1, 12)
    # one place of weight 1/2 with v(a/b) = +-2k: v(chi) = 2k for chi = 4ab/(a+b)^2 at odd p
    rng = random.Random(5)
    for p in ((2,) if mut == 'chi_p2' else (3, 5, 7, 13, 43, 151)):
        for k in range(1, 4):
            for _ in range(40):
                u1 = Fr(rng.choice([x for x in range(1, 200) if x % p]), rng.choice([x for x in range(1, 200) if x % p]))
                u2 = Fr(rng.choice([x for x in range(1, 200) if x % p]), rng.choice([x for x in range(1, 200) if x % p]))
                for a, b in ((u1 * p ** (2 * k), u2), (u1, u2 * p ** (2 * k))):
                    chi = 4 * a * b / (a + b) ** 2
                    need(vp(chi, p) == 2 * k, f'v_p(chi)={vp(chi, p)} at p={p}, k={k}')
    # h(cross ratio) <= sum of the four heights + 2 log 2 (local determinant bound)
    viol = 0
    for _ in range(3000):
        pts = set()
        while len(pts) < 4:
            n_, d_ = rng.randint(-9, 9), rng.randint(0, 9)
            if (n_, d_) == (0, 0):
                continue
            g = math.gcd(n_, d_)
            n_, d_ = n_ // g, d_ // g
            if d_ < 0 or (d_ == 0 and n_ < 0):
                n_, d_ = -n_, -d_
            pts.add((n_, d_))
        (a1, b1), (a2, b2), (a3, b3), (a4, b4) = list(pts)
        num = (a1 * b2 - a2 * b1) * (a3 * b4 - a4 * b3)
        den = (a1 * b4 - a4 * b1) * (a3 * b2 - a2 * b3)
        hprod = 1
        for q in pts:
            hprod *= hred(q)
        factor = 1 if mut == 'cr_no_factor4' else 4
        if hred((num, den)) > factor * hprod:
            viol += 1
    need(viol == 0, f'{viol} cross ratios above {4 if mut != "cr_no_factor4" else 1} times the height product')
    return {'G_over_c8_minus_1': out}


@check('t4_sc3_degree_gap', muts=('tame_1over32', 'm53130_low'))
def t4_sc3_degree_gap(mut):
    for h in range(1, 3001):
        g = math.gcd(3, h)
        e, k = 3 // g, h // g
        coef = 1 - Fr(1, e) + (Fr(-(-k // 8)) - Fr(k, 8)) / e
        lower = 1 - Fr(h, 32) if mut == 'tame_1over32' else 1 - Fr(h, 8)
        need(coef >= lower, f'tame coefficient {coef} below {lower} at h={h}')
        if h == 1:
            need(coef == Fr(23, 24), 'weight 23/24 at a simple contact')
        if h == 8:
            need(coef == Fr(2, 3), 'weight 2/3 at the r-contact')
    for k in range(1, 600):
        w8 = 1 - Fr(math.gcd(8, k), 8)
        need(0 <= w8 < 1, 'W_8 in [0,1)')
    for r in range(3, 4001, 2):
        need(math.gcd(r ** 16 + 16, 6) == 1, f'gcd(c,6) at r={r}')
    need(1 - Fr(1, 8) - Fr(1, 4) == Fr(5, 8), 'S - T coefficient 1 - 1/8 - 1/4 = 5/8')
    lo, hi, m = 3948119981554662, 3948137129236036, 394813440
    if mut == 'm53130_low':
        m = 394811998
    need(lo < 10 ** 7 * m < hi, '130836-term sum below 10^7 m below the 130837-term sum')
    need(130837 - 9216 == 121621 and 9216 + 190137 == 199353, 'head/tail bookkeeping')
    return {'checked_h': 3000}


# ---------------------------------------------------------------- T5 315b2b9 Guo audit sections 1.9-1.12

def log_bounds(z, n=160):
    """Rational lower and upper bounds for log z, z > 1 rational, from the atanh series."""
    w = Fr(z) - 1
    w = w / (Fr(z) + 1)
    s, wp, w2 = Fr(0), w, w * w
    for i in range(n):
        s += 2 * wp / (2 * i + 1)
        wp *= w2
    return s, s + 2 * wp / ((2 * n + 1) * (1 - w2))


def digamma(x):
    acc = 0.0
    while x < 12:
        acc -= 1.0 / x
        x += 1
    x2 = 1.0 / (x * x)
    return acc + math.log(x) - 0.5 / x - x2 * (1 / 12 - x2 * (1 / 120 - x2 * (1 / 252 - x2 * (1 / 240 - x2 / 132))))


EULER_GAMMA = 0.57721566490153286061


@check('t5_guo_constants', muts=('guo_T_upper', 'disk_400'))
def t5_guo_constants(mut):
    l2lo, l2hi = log_bounds(2)
    l3lo, l3hi = log_bounds(3)
    y0 = Fr(3) ** 24
    ellL = (Fr(2, 5) - Fr(20, 3 ** 11)) / 176
    need(ellL > Fr(2272085792, 10 ** 12), 'ell L(1,chi) > 0.002272085792')
    need(176 * ellL == Fr(2, 5) - Fr(20, 3 ** 11) and Fr(2, 5) - Fr(20, 177147) > Fr(176, 1000), '176 ell L > .176')
    t_up = 800 / y0 + Fr(400, 64) + Fr(65, 64) * (Fr(201, 2) + l2hi / l3lo)
    cap = Fr(10896, 100) if mut == 'guo_T_upper' else Fr(108961101, 10 ** 6)
    need(t_up < cap, f'T/ell upper bound {float(t_up)} not below {float(cap)}')
    t_lo = Fr(99, 100) * (120 * (1 - 1 / y0) - 6 / l3lo)
    need(t_lo > Fr(11339317899, 10 ** 8), 'T/ell lower bound above 113.39317899')
    excess = (Fr(99, 100) * 120 * (1 - 1 / y0) - 112) * l3lo - Fr(594, 100)
    need(excess > Fr(153056356, 10 ** 8), 'excess above 1.53056356')
    need(56 - 8 / l3lo > Fr(4871808, 10 ** 5), 'J/ell > 48.71808')
    need(2 * Fr(40, 200) == Fr(2, 5), '2J/log X >= 2/5')
    # section 1.9: the disk of radius 1/(501 ell)
    rad = 400 if mut == 'disk_400' else 501
    s_abs = 1 + Fr(1, rad)
    sigma_half = Fr(1, 2) - Fr(1, rad)
    err = 5 * (1 + s_abs / sigma_half)
    need(err <= 20, 'Y^(-1/2) error factor')
    need((Fr(200), Fr(20)) == (Fr(500) * Fr(2, 5), Fr(50) * Fr(2, 5)), 'H(Y) <= 500 ell L + 50 q^-11')
    need(50 + err <= 70, 'total error coefficient at most 70')
    need(Fr(rad) > 500 + Fr(70, 3 ** 11) / ellL, f'radius 1/({rad} ell) does not give a contradiction')
    return {'T_over_ell_upper': float(t_up), 'T_over_ell_lower': float(t_lo), 'err_factor': float(err)}


@check('t5_nonreal_constants', muts=('nonreal_r40',))
def t5_nonreal_constants(mut):
    l5lo, _ = log_bounds(5)
    u = Fr(1, 10)
    r = Fr(1, 40) if mut == 'nonreal_r40' else Fr(1, 48)
    need((u + r) * Fr(33, 4) < 1, f'one summand at r={r} does not exceed 33 ell/4')
    pb = 3 / (4 * r) + Fr(3, 4)
    need(r != Fr(1, 48) or pb == Fr(147, 4), 'P bound 147 ell/4 at b = 1 + r')
    need(Fr(7, 3) * pb * r + 2 * r / l5lo < 2, 'log |L(b)|/|L(1)| < 2')
    e_hi = sum(Fr(1, math.factorial(k)) for k in range(20)) + Fr(2, math.factorial(20))
    need(e_hi * e_hi < 8, 'e^2 < 8')
    need(l5lo > 1, 'ell >= log 5 > 1, so 1/(1+48 ell) > 1/(49 ell)')
    # gamma-factor signs with digamma closed forms as cross-checks
    lpi = math.log(math.pi)
    need(abs(digamma(0.5) - (-EULER_GAMMA - 2 * math.log(2))) < 1e-12, 'digamma(1/2)')
    need(abs(digamma(0.75) - (-EULER_GAMMA + math.pi / 2 - 3 * math.log(2))) < 1e-12, 'digamma(3/4)')
    need(abs(digamma(1.5) - (2 - EULER_GAMMA - 2 * math.log(2))) < 1e-12, 'digamma(3/2)')
    need(0.5 * (digamma(0.75) - lpi) < -1.1, 'gamma_R(t) < -1 on (1, 1.1]')
    need(0.5 * (digamma(0.5) - lpi) > -1.6 and 0.5 * (digamma(1.05) - lpi) < -0.8, '-2 < gamma_R(t+a) < 0 on [1, 1.1]')
    rng = random.Random(9)
    for _ in range(20000):
        uu = rng.uniform(0.01, 1.0)
        rr = rng.uniform(0.0, uu)
        rho = rng.uniform(0, rr)
        ang = rng.uniform(-math.pi / 2, math.pi / 2)
        wv = cmath.rect(rho, ang)
        need((1 / (uu + wv)).real >= 1 / (uu + rr) - 1e-12, 'one-summand inequality')
    # smallest conductor of a nonreal primitive character is 5
    for q in (1, 2, 3, 4):
        units = [a for a in range(1, q + 1) if math.gcd(a, q) == 1]
        need(all(pow(a, 2, q) == 1 % q for a in units), f'(Z/{q})^x has exponent at most 2')
    # sanity: |L(1,chi)| log q for nonreal characters of prime conductor q < 100
    worst = 10.0
    for q in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97):
        g = next(x for x in range(2, q) if all(pow(x, (q - 1) // pp, q) != 1 for pp in range(2, q) if (q - 1) % pp == 0 and all(pp % d for d in range(2, pp))))
        ind, x = {}, 1
        for k in range(q - 1):
            ind[x] = k
            x = x * g % q
        for jj in range(1, q - 1):
            if (2 * jj) % (q - 1) == 0:
                continue
            val = -sum(cmath.exp(2j * math.pi * jj * ind[a] / (q - 1)) * digamma(a / q) for a in range(1, q)) / q
            worst = min(worst, abs(val) * math.log(q))
    need(worst > Fr(1, 392), 'nonreal |L(1,chi)| log q sanity')
    return {'min_|L(1,chi)|log_q_prime_q<100': round(worst, 6)}


def small_groups():
    """S_3, S_4, A_4, A_5 with their irreducible characters as functions on elements."""
    out = {}
    s3 = list(itertools.permutations(range(3)))
    s3c = {(1, 1, 1): (1, 1, 2), (2, 1): (1, -1, 0), (3,): (1, 1, -1)}
    out['S3'] = (s3, tuple(range(3)), [lambda g, k=k: s3c[cycle_type(g)][k] for k in range(3)])
    s4 = list(itertools.permutations(range(4)))
    out['S4'] = (s4, tuple(range(4)), [lambda g, k=k: S4_CHARS[cycle_type(g)][k] for k in range(5)])
    a4 = [g for g in s4 if parity(g) == 0]
    ident4 = tuple(range(4))
    V = [g for g in a4 if cycle_type(g) in ((1, 1, 1, 1), (2, 2))]
    t = (1, 2, 0, 3)
    cos = {}
    tk = ident4
    for k in range(3):
        for v in V:
            cos[perm_mul(tk, v)] = k
        tk = perm_mul(tk, t)
    om = cmath.exp(2j * math.pi / 3)
    a4ch = [lambda g, jj=jj: om ** (jj * cos[g]) for jj in range(3)]
    a4ch.append(lambda g: {(1, 1, 1, 1): 3, (2, 2): -1}.get(cycle_type(g), 0))
    out['A4'] = (a4, ident4, a4ch)
    d = a5_data()
    vals = [[q5float(ch[k]) for k in range(5)] for ch in A5_CHARS]
    out['A5'] = (d['els'], tuple(range(5)), [lambda g, k=k: vals[k][d['cls'][d['idx'][g]]] for k in range(5)])
    return out


@check('t5_frobenius_class_bound', muts=('frob_count_t_over_C', 'frob_const'))
def t5_frobenius_class_bound(mut):
    """Primes above p with Frobenius exactly c number t/(f|C|) = |Z(c)|/f; constant bookkeeping of section 1.11."""
    groups = small_groups()
    n = 0
    for name, (els, ident, _) in groups.items():
        t = len(els)
        for c in els:
            cls_c = {perm_mul(perm_mul(s, c), perm_inv(s)) for s in els}
            f = elem_order(c, ident)
            D = closure((c,), ident)
            cosets = {frozenset(perm_mul(s, x) for x in D) for s in els if perm_mul(perm_mul(s, c), perm_inv(s)) == c}
            want = Fr(t, len(cls_c)) if mut == 'frob_count_t_over_C' else Fr(t, f * len(cls_c))
            need(len(cosets) == want, f'{name}: {len(cosets)} primes with Frobenius exactly c, claimed {want}')
            n += 1
    for logx in (30.0, 100.0, 1000.0):
        J0 = 2 + math.ceil(logx)
        Y0 = 100 * J0 * J0
        alpha = 1 - 2 * J0 / Y0
        for t in (1, 2, 3, 6, 12, 60):
            for C in sorted({1, 2, 3, t}):
                if C > t:
                    continue
                for logB in (0.0, 1.0, 5.0, 20.0, 80.0):
                    for logM in (math.log(Y0 + 1), (math.log(Y0) + logx) / 2, logx):
                        M = math.exp(min(logM, 700))
                        Sm = 1.0 / J0
                        t0 = 2 * logM / M + 2 * Sm * logM + (1 + Sm) * (logB + logM / t)
                        need(t0 <= logx / t + 2 * logB + 4, 'T_0 upper bound simplification')
                        imax = (6 + (C / alpha) * (logx / t + 2 * logB + 4)) / (1 - 1 / M)
                        k1, k2 = (2, 3) if mut == 'frob_const' else (3, 7)
                        need(imax <= (C / t) * logx + C * (k1 * logB + k2) + 7,
                             f'mass bound bookkeeping fails at t={t}, |C|={C}, log B={logB}, log x={logx}')
    return {'elements_checked': n}


@check('t5_heilbronn_and_dedekind', muts=('heil_dim2', 'dedekind_u1'))
def t5_heilbronn_and_dedekind(mut):
    """Virtual characters genuine on every cyclic subgroup with Theta(1) <= 1 are 0 or a linear character."""
    groups = small_groups()
    cap = 2 if mut == 'heil_dim2' else 1
    found = {}
    for name, (els, ident, chars) in groups.items():
        reps, seen = [], set()
        for g in els:
            if g not in seen:
                cl = {perm_mul(perm_mul(s, g), perm_inv(s)) for s in els}
                seen |= cl
                reps.append(g)
        powers = {}
        for g in reps:
            o = elem_order(g, ident)
            pw, x = [], ident
            for _ in range(o):
                pw.append(x)
                x = perm_mul(x, g)
            powers[g] = pw
        table = {g: [[ch(x) for x in powers[g]] for ch in chars] for g in reps}
        dims = [chars[k](ident).real if isinstance(chars[k](ident), complex) else chars[k](ident) for k in range(len(chars))]
        good = []
        for coeffs in itertools.product(range(-2, 3), repeat=len(chars)):
            deg = sum(c * dd for c, dd in zip(coeffs, dims))
            if deg > cap or not any(coeffs):
                continue
            ok = True
            for g in reps:
                pw = powers[g]
                o = len(pw)
                vals = [sum(c * table[g][k][j] for k, c in enumerate(coeffs) if c) for j in range(o)]
                for kk in range(o):
                    m = sum(vals[j] * cmath.exp(-2j * math.pi * j * kk / o) for j in range(o)) / o
                    if m.real < -1e-9:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                good.append(coeffs)
        for coeffs in good:
            nz = [(k, c) for k, c in enumerate(coeffs) if c]
            need(len(nz) == 1 and nz[0][1] == 1 and abs(dims[nz[0][0]] - 1) < 1e-9,
                 f'{name}: non-linear Heilbronn character {coeffs}')
        found[name] = len(good)
    # Dedekind: one zero in |1-s| <= 1/(501W) contributes > 15W, at most one zero, b inside the gamma range
    u = Fr(1) if mut == 'dedekind_u1' else Fr(1, 16)
    r = Fr(1, 501)
    need(1 + u <= Fr(11, 10), 'b = 1 + u inside (1, 1.1] where the gamma derivatives are negative')
    one = 1 / (u + r)
    need(u != Fr(1, 16) or one > 15, 'one summand exceeds 15W')
    need(2 * one > 1 + 1 / u + Fr(1, 2), 'two zeros would exceed the total 1/b + 1/(b-1) + W/2 at W = 1')
    return {'linear_characters_found': found}


# ---------------------------------------------------------------- T3 heavy: the three 41959 ordinary totals

_HEAVY = {}
P41959 = 41959
TRACES = {1: (5, 6, 10), 2: (1, -2, -2), 3: (-1, 0, 1), 5: (0, 1, 0)}
RAMIFIED = (1, 2, 4)
PRINTED = (.7256851665684193, .1491230215433794, .2186164867384605)
CATALAN = 0.91596559417721901505


def _mulmod(a, b, p):
    a0, a1, a2, a3, a4 = a
    b0, b1, b2, b3, b4 = b
    c0 = a0 * b0
    c1 = a0 * b1 + a1 * b0
    c2 = a0 * b2 + a1 * b1 + a2 * b0
    c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
    c4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
    c5 = a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1
    c6 = a2 * b4 + a3 * b3 + a4 * b2
    c7 = a3 * b4 + a4 * b3
    c8 = a4 * b4
    # x^5 = x^4 + 18x^3 + 15x^2 - 13x - 3 modulo X^5 - X^4 - 18X^3 - 15X^2 + 13X + 3
    c7 += c8; c6 += 18 * c8; c5 += 15 * c8; c4 -= 13 * c8; c3 -= 3 * c8
    c6 += c7; c5 += 18 * c7; c4 += 15 * c7; c3 -= 13 * c7; c2 -= 3 * c7
    c5 += c6; c4 += 18 * c6; c3 += 15 * c6; c2 -= 13 * c6; c1 -= 3 * c6
    c4 += c5; c3 += 18 * c5; c2 += 15 * c5; c1 -= 13 * c5; c0 -= 3 * c5
    return (c0 % p, c1 % p, c2 % p, c3 % p, c4 % p)


def _xmul(a, p):
    a0, a1, a2, a3, a4 = a
    return ((-3 * a4) % p, (a0 - 13 * a4) % p, (a1 + 15 * a4) % p, (a2 + 18 * a4) % p, (a3 + a4) % p)


def _gcd_degree(a, b, p):
    def trim(v):
        while v and v[-1] % p == 0:
            v.pop()
        return v
    a = trim([x % p for x in a])
    b = trim([x % p for x in b])
    while b:
        inv = pow(b[-1], p - 2, p)
        while len(a) >= len(b):
            cf = a[-1] * inv % p
            sh = len(a) - len(b)
            for i in range(len(b)):
                a[sh + i] = (a[sh + i] - cf * b[i]) % p
            trim(a)
            if not a:
                break
        a, b = b, a
    return len(a) - 1


def root_count(p):
    r = (0, 1, 0, 0, 0)
    for bit in bin(p)[3:]:
        r = _mulmod(r, r, p)
        if bit == '1':
            r = _xmul(r, p)
    h = [r[0], (r[1] - 1) % p, r[2], r[3], r[4]]
    return _gcd_degree([3, 13, -15, -18, -1, 1], h, p)


def heavy_data():
    if _HEAVY:
        return _HEAVY
    lim = int(math.exp(14))
    sv = bytearray([1]) * (lim + 1)
    sv[0] = sv[1] = 0
    for i in range(2, int(lim ** 0.5) + 1):
        if sv[i]:
            sv[i * i::i] = bytearray(len(range(i * i, lim + 1, i)))
    primes = [i for i in range(lim + 1) if sv[i]]
    order = {}
    for p in primes:
        if p == P41959:
            continue
        rc = root_count(p)
        need(rc in (5, 1, 2, 0), f'root count {rc} impossible for A_5 at p={p}')
        order[p] = {5: 1, 1: 2, 2: 3, 0: 5}[rc]
    _HEAVY.update(lim=lim, primes=primes, order=order)
    return _HEAVY


def wtest(u):
    u = abs(u)
    def conv(l, r):
        a, b = (l - r) / 2, (l + r) / 2
        return 1 / l if u <= a else (b - u) / (l * r) if u <= b else 0.0
    return (25 * conv(14, 14) + 10 * conv(14, 8) + conv(8, 8)) / 36


def big_f(a):
    if a == 0:
        return (math.pi ** 2 + 8 * CATALAN) / 4
    return sum(math.exp(-(2 * j + 0.5) * a) / (2 * j + 0.5) ** 2 for j in range(60))


@check('t3_heavy_41959_totals', muts=('totals_drop_ramified',), heavy=True)
def t3_heavy_41959_totals(mut):
    hd = heavy_data()
    lim, primes, order = hd['lim'], hd['primes'], hd['order']
    by = {o: sum(1 for v in order.values() if v == o) for o in (1, 2, 3, 5)}
    need(len(primes) == 93117, f'{len(primes)} primes below e^14')
    need((by[1], by[2], by[3], by[5]) == (1494, 23425, 30851, 37346), f'class counts {by}')
    psi14 = -EULER_GAMMA - math.pi / 2 - 3 * math.log(2)
    w0 = wtest(0.0)
    I = sum(wt * (big_f(a) - big_f(b)) / (l * r) for wt, l, r, a, b in
            ((25 / 36, 14, 14, 0, 14), (10 / 36, 14, 8, 3, 11), (1 / 36, 8, 8, 0, 8)))
    sums = [0.0, 0.0, 0.0]
    terms = 0
    for p in primes:
        lp = math.log(p)
        pk, k = p, 1
        while pk <= lim:
            terms += 1
            if p == P41959:
                tr = (0, 0, 0) if mut == 'totals_drop_ramified' else RAMIFIED
            else:
                o = order[p]
                tr = TRACES[o // math.gcd(o, k)]
            wv = wtest(k * lp) * lp / math.sqrt(pk)
            for i in range(3):
                sums[i] += tr[i] * wv
            pk *= p
            k += 1
    need(terms == 93371, f'{terms} prime-power terms')
    totals = []
    for i, (D, f) in enumerate(((5, 2), (6, 2), (10, 3))):
        tot = (2 * f * math.log(P41959) + D * (psi14 - math.log(math.pi))) * w0 + 2 * D * I - 2 * sums[i]
        totals.append(tot)
        need(abs(tot - PRINTED[i]) < 1e-9, f'total {i}: {tot!r} vs printed {PRINTED[i]!r}')
    return {'totals': [repr(x) for x in totals], 'class_counts': by, 'terms': terms}


# ---------------------------------------------------------------- driver

def run_checks(heavy):
    passed, total, rows = 0, 0, []
    for name, (fn, hv) in CHECKS.items():
        if hv and not heavy:
            continue
        total += 1
        t0 = time.time()
        try:
            info, status = fn(None), 'PASS'
            passed += 1
        except Fail as ex:
            info, status = str(ex), 'FAIL'
        except Exception as ex:  # an unexpected error is a failure, never a pass
            info, status = f'{type(ex).__name__}: {ex}', 'ERROR'
        print(json.dumps({'check': name, 'status': status, 'seconds': round(time.time() - t0, 3), 'info': info},
                         default=str), flush=True)
    return passed, total


def run_selftest(heavy):
    rejected, total = 0, 0
    for mut, name in MUTS.items():
        fn, hv = CHECKS[name]
        if hv and not heavy:
            continue
        total += 1
        why = ''
        try:
            fn(mut)
            outcome = 'NOT_REJECTED'
        except Fail as ex:
            outcome, why = 'REJECTED', str(ex)[:160]
            rejected += 1
        except Exception as ex:
            outcome = f'ERROR {type(ex).__name__}: {ex}'
        print(json.dumps({'mutation': mut, 'check': name, 'outcome': outcome, 'reason': why}), flush=True)
    return rejected, total


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--heavy', action='store_true', help='recompute the 41959 explicit-formula totals')
    ap.add_argument('--selftest', action='store_true', help='require every planted mutation to be rejected')
    args = ap.parse_args()
    t0 = time.time()
    passed, total = run_checks(args.heavy)
    rej, mtot = run_selftest(args.heavy) if args.selftest else (0, 0)
    ok = passed == total and rej == mtot
    print(json.dumps({'summary': 'ALL_PASS' if ok else 'FAILURES', 'checks_passed': passed, 'checks_total': total,
                      'mutations_rejected': rej, 'mutations_total': mtot, 'heavy': args.heavy,
                      'python': sys.version.split()[0], 'optimize_flag': sys.flags.optimize,
                      'seconds': round(time.time() - t0, 2)}), flush=True)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
