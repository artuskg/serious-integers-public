#!/usr/bin/env python3
"""Instances of my own for the imported binder / table predicate (oai-bsd-to-alp12 specification check).

A. Exact witnesses with J = 2^N for every N, C (epsilon identity), checked literally for N = 1, 2, 3.
   => HasDyadicCycleApproximation N (2^N) (1/2^(C N)) (1/2^(2 C N)) holds, so the binder can only
      hold with delta < 1.
B. Exhaustive search over ALL single tables at N = 1 (J <= 1), C = 1..4.
   => C = 1 : witnesses exist, every one is tight (max residual exactly 1/4)  [the given boundary]
      C >= 2: no witness with J <= 1  => the binder body is TRUE at N = 1 for any delta < 1.
C. Degenerate corners: C = 0, N = 0, J = 0, and the truncated-division misreading.

Run:  nice -n 19 python3 -B check_own_instances.py
      nice -n 19 python3 -B -O check_own_instances.py
"""
import random
import sys
from fractions import Fraction as Fr
from itertools import product

from cyclelib import check, finish, ind, points, contract, dist_to_int

SIGN = (-1, 0, 1)


def bit(v, i):
    return (v >> i) & 1


def eps(a, b):
    """Antisymmetric symbol on bits: eps(0,1) = 1, eps(1,0) = -1, eps(i,i) = 0."""
    return 1 if (a, b) == (0, 1) else (-1 if (a, b) == (1, 0) else 0)


def freeze(N, p, fn):
    """Tabulate a table function; also verifies every entry is a SignType value."""
    P, Q = 2 ** p, 2 ** (N - p)
    data = [[[[fn(k, xk, u, w) for w in range(Q)] for u in range(P)] for xk in range(2 ** N)] for k in range(4)]
    ok = all(v in SIGN for a in data for b in a for c in b for v in c)
    return (lambda k, xk, u, w: data[k][xk][u][w]), ok


def eps_table(N, S):
    """One table (p = |S|) realising prod_{i in S} eps(x0_i,x1_i) eps(x2_i,x3_i) * prod_{i not in S} [x0_i=x3_i][x1_i=x2_i]."""
    S = sorted(S)
    R = [i for i in range(N) if i not in S]

    def fn(k, xk, u, w):
        val = 1
        for idx, s in enumerate(S):          # bonds a (k = 0, 1) and b (k = 2, 3)
            ub, xb = bit(u, idx), bit(xk, s)
            val *= (1 if ub == xb else 0) if k in (0, 2) else eps(ub, xb)
        for idx, r in enumerate(R):          # bonds c (k = 0, 3) and d (k = 1, 2)
            val *= 1 if bit(w, idx) == bit(xk, r) else 0
        return val
    return fn


# ---- A. epsilon identity: J = 2^N exact witnesses ------------------------------------------
bits4 = list(product((0, 1), repeat=4))
check("A0 bit identity [x0=x2][x1=x3] = [x0=x3][x1=x2] + eps(x0,x1) eps(x2,x3) on all 16 bit patterns",
      all((1 if (a == c and b == d) else 0) == (1 if a == d else 0) * (1 if b == c else 0) + eps(a, b) * eps(c, d)
          for (a, b, c, d) in bits4))

for N in (1, 2, 3):
    subsets = [[i for i in range(N) if (mask >> i) & 1] for mask in range(2 ** N)]
    tabs, all_sign = [], True
    for S in subsets:
        fn, ok = freeze(N, len(S), eps_table(N, S))
        all_sign = all_sign and ok
        tabs.append((len(S), fn))
    check("A1 N=%d: all %d epsilon tables are SignType-valued with p = |S| <= N" % (N, len(tabs)), all_sign)
    X = points(N)
    total = {x: sum((contract(N, p, 0, fn, x) for (p, fn) in tabs), Fr(0)) for x in X}
    check("A2 N=%d: sum over the 2^N = %d tables of the h=0 contraction equals oppositePairIndicator at all %d points"
          % (N, len(tabs), len(X)), all(total[x] == ind(x) for x in X))
    for C in (1, 2, 3):
        theta, acc = Fr(1, 2 ** (C * N)), Fr(1, 2 ** (2 * C * N))
        h = C * N
        worst = max(abs(theta * ind(x) - total[x] / (2 ** h) - 0) for x in X)   # Z = 0
        check("A3 N=%d C=%d: HasDyadicCycleApproximation %d %d (1/2^%d) (1/2^%d) via h=%d, Z=0 (max residual %s)"
              % (N, C, N, len(tabs), C * N, 2 * C * N, h, worst), worst <= acc and worst == 0)
        check("A4 N=%d C=%d: J = 2^N passes the binder guard J <= 2^(delta N) for delta = 1, so the body fails there"
              % (N, C), len(tabs) <= 2 ** N)

# ---- B. exhaustive single-table search at N = 1 --------------------------------------------
N = 1
X = points(N)
vecs = list(product(SIGN, repeat=2))


def gram_of(U, V):
    return tuple(tuple(U[i][0] * V[j][0] + U[i][1] * V[j][1] for j in range(2)) for i in range(2))


GRAM = sorted(set(gram_of((u0, u1), (v0, v1)) for u0 in vecs for u1 in vecs for v0 in vecs for v1 in vecs))
check("B0 number of realisable 2x2 Gram matrices <u_i, v_j> with u, v in {-1,0,1}^2", len(GRAM) > 0, "count=%d" % len(GRAM))

# Factorisation of the literal contraction at N = 1 (validated on random full tables):
#   p = 0: numerator(x) = G(T0,T3)[x0][x3] * G(T1,T2)[x1][x2]      p = 1: numerator(x) = G(T0,T1)[x0][x1] * G(T2,T3)[x2][x3]
rng = random.Random(20261231)
fact_ok = True
for p in (0, 1):
    for _ in range(300):
        T = [[tuple(rng.choice(SIGN) for _ in range(2)) for _ in range(2)] for _ in range(4)]   # T[k][xk] in {-1,0,1}^2
        fn = (lambda k, xk, u, w, T=T, p=p: T[k][xk][w] if p == 0 else T[k][xk][u])
        if p == 0:
            A, B = gram_of(T[0], T[3]), gram_of(T[1], T[2])
            pred = lambda x: A[x[0]][x[3]] * B[x[1]][x[2]]
        else:
            A, B = gram_of(T[0], T[1]), gram_of(T[2], T[3])
            pred = lambda x: A[x[0]][x[1]] * B[x[2]][x[3]]
        if not all(contract(N, p, 0, fn, x) == pred(x) for x in X):
            fact_ok = False
check("B1 literal contraction == Gram factorisation on 600 random full tables (p = 0 and p = 1)", fact_ok)

IDX = {0: [((x[0], x[3]), (x[1], x[2]), ind(x)) for x in X],
       1: [((x[0], x[1]), (x[2], x[3]), ind(x)) for x in X]}
MVALS = range(-4, 5)


def search(C):
    """All (p, A, B, h) single-table witnesses at N = 1 for theta = 2^-C, acc = 4^-C, with optimal carry."""
    theta, acc = Fr(1, 2 ** C), Fr(1, 4 ** C)
    hcut = 0
    while not (Fr(4, 2 ** hcut) < theta - acc and theta + Fr(4, 2 ** hcut) < 1 - acc):
        hcut += 1
    found, best, carry_free = 0, None, 0
    for h in range(0, hcut + 4):
        res = {(m, i): dist_to_int(theta * i - Fr(m, 2 ** h)) for m in MVALS for i in (0, 1)}
        res0 = {(m, i): abs(theta * i - Fr(m, 2 ** h)) for m in MVALS for i in (0, 1)}       # forced Z = 0
        okset = {i: frozenset(m for m in MVALS if res[(m, i)] <= acc) for i in (0, 1)}
        if not okset[1]:
            continue
        for p in (0, 1):
            idx = IDX[p]
            for A in GRAM:
                for B in GRAM:
                    good = True
                    for (ia, ib, i) in idx:
                        if A[ia[0]][ia[1]] * B[ib[0]][ib[1]] not in okset[i]:
                            good = False
                            break
                    if good:
                        found += 1
                        ms = [(A[ia[0]][ia[1]] * B[ib[0]][ib[1]], i) for (ia, ib, i) in idx]
                        worst = max(res[mi] for mi in ms)
                        best = worst if best is None else min(best, worst)
                        if max(res0[mi] for mi in ms) <= acc:
                            carry_free += 1
    return hcut, found, best, carry_free


results = {}
for C in (1, 2, 3, 4):
    results[C] = search(C)
    hcut, found, best, carry_free = results[C]
    print("INFO N=1 C=%d: h scanned 0..%d (analytic cut-off h >= %d), single-table witnesses=%d, min over witnesses of max residual=%s, carry-free witnesses=%d"
          % (C, hcut + 3, hcut, found, best, carry_free))

check("B2 N=1 C=1: single-table witnesses exist (the given boundary instance is satisfiable)", results[1][1] > 0)
check("B3 N=1 C=1: EVERY single-table witness is tight: min over witnesses of max residual = 1/4 = acc exactly",
      results[1][2] == Fr(1, 4))
check("B4 N=1 C=1: carry-free (Z = 0) single-table witnesses also exist (so `excluded` is about edgeTable, not the instance)",
      results[1][3] > 0)
for C in (2, 3, 4):
    check("B5 N=1 C=%d: NO single-table witness (not HasDyadicCycleApproximation 1 1 (1/2^%d) (1/4^%d))" % (C, C, C),
          results[C][1] == 0)

# explicit carry-free witness at the boundary: all entries +1, p = 0, h = 4, Z = 0
plus = lambda k, xk, u, w: 1
check("B6 explicit carry-free boundary witness: all-(+1) table (p=0,h=4) has contract = +1/4 and residual 1/4 with Z = 0",
      all(contract(1, 0, 4, plus, x) == Fr(1, 4) and abs(Fr(1, 2) * ind(x) - Fr(1, 4) - 0) == Fr(1, 4) for x in X))

# ---- C. degenerate corners ------------------------------------------------------------------
for Nn in (1, 2, 3):
    for C in (1, 2, 3, 4):
        theta, acc = Fr(1, 2 ** (C * Nn)), Fr(1, 2 ** (2 * C * Nn))
        check("C1 N=%d C=%d: J = 0 never suffices (dist(theta, Z) = %s > acc = %s at any point with indicator 1)"
              % (Nn, C, dist_to_int(theta), acc), dist_to_int(theta) > acc)
for Nn in (0, 1, 2):
    Xn = points(Nn)
    theta, acc = Fr(1, 2 ** (0 * Nn)), Fr(1, 2 ** (2 * 0 * Nn))
    check("C2 N=%d C=0: theta = acc = 1 and J = 0, Z = indicator is a witness, so C = 0 can never witness the bound" % Nn,
          theta == 1 and acc == 1 and all(abs(theta * ind(x) - 0 - ind(x)) <= acc for x in Xn))
check("C3 N=0: the single point has indicator 1 and theta = acc = 1 for every C (N = 0 is never a witness N)",
      points(0) == [(0, 0, 0, 0)] and ind((0, 0, 0, 0)) == 1 and all(Fr(1, 2 ** (C * 0)) == 1 for C in range(6)))
# Truncated-division misreading: if `1 / 2 ^ (C * N)` were Nat division, theta = acc = 0 for C*N >= 1 and
# J = 0, Z = 0 would be a witness at every N, i.e. the binder would be FALSE.  The printed type is real division.
check("C4 misreading control: Nat division would give theta = acc = 0 for C*N >= 1 and a trivial J = 0 witness",
      all((1 // 2 ** (C * Nn) == 0) and (abs(0 * ind(x) - 0 - 0) <= 0)
          for C in (1, 2) for Nn in (1, 2) for x in points(Nn)))
check("C5 real reading: theta = 1/2^(C N) > 0 and acc = theta^2 for C, N in 1..4",
      all(Fr(1, 2 ** (2 * C * Nn)) == Fr(1, 2 ** (C * Nn)) ** 2 > 0 for C in range(1, 5) for Nn in range(1, 5)))

sys.exit(finish("check_own_instances.py"))
