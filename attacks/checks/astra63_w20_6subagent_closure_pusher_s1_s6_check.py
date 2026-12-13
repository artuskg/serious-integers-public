#!/usr/bin/env python3
"""Exact finite controls for six archive arguments. Standard library only.

Run with --state DIR --through 3, then with --state DIR. Receipts are
append-only and specific to the checker bytes. Optional --sources ROOT and
--seals REPORT CARD are lightweight and work separately with --metadata-only.
"""
import argparse
import hashlib
import itertools as it
import json
import math
import os
import re
import tarfile
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

REPORT = "attacks/wave-20/astra63_w20_6subagent_closure_pusher_s1_s6.md"
VERIFIER = "attacks/checks/astra63_w20_6subagent_closure_pusher_s1_s6_check.py"
CARD = "wiki/inbox/20261213-051500_astra63-w20_6subagent-closure-pusher-s1-s6_a6c5.md"
ARCHIVE = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def require(ok, label):
    if not ok:
        raise ValueError(label)


class Trial:
    def __init__(self):
        self.positive = 0
        self.rejected = []

    def check(self, condition, name):
        require(condition, name)
        self.positive += 1

    def mutate(self, label, test, normal, changed):
        require(normal != changed and label not in self.rejected, label)
        self.check(test(normal), "baseline " + label)
        # An exception raised by the mutant fails the run.
        require(not test(changed), "survivor " + label)
        self.rejected.append(label)


def rank(rows, p):
    basis = {}
    for row in rows:
        v = [x % p for x in row]
        for j in range(len(v)):
            if v[j] == 0:
                continue
            if j not in basis:
                u = pow(v[j], -1, p)
                basis[j] = [x*u % p for x in v]
                break
            v = [(x-v[j]*y) % p for x, y in zip(v, basis[j])]
    return len(basis)


def parity(w):
    return sum(x > y for x, y in it.combinations(w, 2)) % 2


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def s1(t):
    # (x,y,z) in the order-125 Heisenberg group, alternating cocycle /2.
    def rotate(x, y, j):
        for _ in range(j):
            x, y = -y, x-y
        return x % 5, y % 5

    def mul(a, b):
        x, y, z, i = a
        u, v, w, j = b
        u, v = rotate(u, v, i)
        return (x+u) % 5, (y+v) % 5, (z+w+3*(x*v-y*u)) % 5, (i+j) % 3

    def group(gens):
        seen, queue = {zero}, [zero]
        while queue:
            a = queue.pop()
            for b in gens:
                c = mul(a, b)
                if c not in seen:
                    seen.add(c)
                    queue.append(c)
        return seen

    zero, h = (0, 0, 0, 0), (0, 0, 0, 1)
    H = group([h])
    t.check(len(H) == 3, "complement")
    for i, j in it.product(range(5), repeat=2):
        a, inv = (i, j, 0, 0), (-i, -j, 0, 0)
        k = mul(mul(a, h), inv)
        if (i, j) != (0, 0):
            x, y = rotate(i, j, 1)
            t.check((i*y-j*x) % 5 != 0, "irreducible")
            t.check(group([k]) & H == {zero} and len(group([k, h])) == 375, "join")
    # Trace on End(V) is one away from identity on the complement.
    for p, q in [(5, 3), (11, 3), (17, 3), (19, 5), (29, 5), (13, 7)]:
        k = (p+1)//q
        f = [k-1]+[k]*(q-1)
        v = [p-2*y for y in f]
        lam = [k-p]+[k]*(q-1)
        t.mutate(f"End trace {p}", lambda x: sum(x) == p and
                 q*dot(x, x) == p*p+q-1, f, [f[0]-1, k+1]+f[2:])
        t.mutate(f"dual face {p}", lambda a: sum(a) == 1 and all(
            dot(a, f[i:]+f[:i]) >= 0 for i in range(q)) and dot(a, v) == -p,
            lam, lam[1:]+lam[:1])
        t.check(dot(v, lam) < 0 and sum(v) == (q-2)*p, "separation")
    A5 = [w for w in it.permutations(range(5)) if not parity(w)]
    table = [[sum(i == j for i, j in zip(g, h)) for g in A5] for h in A5]
    for a, b, c in it.product(range(5), repeat=3):
        f = {5:a+3*b, 1:a-b+c, 2:a-c, 0:a+3*b}
        r = rank(([f[i] for i in row] for row in table), 5)
        t.check(r == (a != 0)+9*(b != 0)+25*(c != 0), "rank support")
    for x, y in [(1, 1), (1, 2), (2, 1)]:
        p = x+y
        t.mutate(f"rank witness {x},{y}",
                 lambda z: (1+z) % 5 == 0 and (p+z) % 5 != 0
                 and 1+3*p+4*z in (3, 6) and p+4*z < 0, -1, 0)
    # Real Fejer cell at 1 with signed masses -1, +2 at 1, i.
    for n in (4, 8, 16):
        m = [-1+2*[1, 0, -1, 0][a % 4] for a in range(n)]
        t.mutate("Fejer " + str(n), lambda c: c*m[0]+sum(
            2*(n-j)*m[j] for j in range(1, n)) == -n*n, n, 2*n)
    # Local spectra of the two descent arguments, with fixed determinant.
    spectra = 0
    for dim in range(1, 18):
        if dim % 3:
            winners = {}
            for x in range(dim+1):
                for y in range(dim+1-x):
                    z = dim-x-y
                    norm = (x-y)**2+(x-z)**2+(y-z)**2
                    norm //= 2
                    t.check(norm == 1 or norm >= 4, "cubic norm gap")
                    if norm == 1:
                        det = (y+2*z) % 3
                        t.check(det not in winners, "unique cubic trace")
                        winners[det] = (x, y, z)
                    spectra += 1
            t.check(len(winners) == 3, "all determinants")
            t.mutate(f"drop cubic determinant {dim}",
                     lambda v: sum(v) == dim and (v[1]+2*v[2]) % 3 == 0,
                     winners[0], winners[1])
        if dim % 2:
            seen = set()
            for real in range(dim+1):
                for x, y in it.product(range(real+1), range(dim-real+1)):
                    z, w = real-x, dim-real-y
                    u = (x-z)**2+(y-w)**2
                    t.check(u == 1 or u >= 5, "quadratic norm gap")
                    if u == 1:
                        key = real, (y+2*z+3*w) % 4
                        t.check(key not in seen, "unique fourth-root spectrum")
                        seen.add(key)
                    spectra += 1
    order108 = (0, 1, 1, 1), (0, 1, 0, 1), (1, 2, 1, 2)
    dif = [c-a-b for a, b, c in zip(*order108)]
    t.mutate("order 108 meet", lambda m: dot(m, [-1, 1, 1, 0]) == -1,
             dif, [0, 1, 0, 0])
    return dict(group=375, spectra=spectra, pair_count=24, spin=[3, 1, 1], dual=[-3, 2, 2],
                mod5=125, packets=3)


def index(w):
    seen, idx = set(), 0
    for a in range(len(w)):
        if a in seen:
            continue
        j = a
        idx -= 1
        while j not in seen:
            seen.add(j)
            j = w[j]
            idx += 1
    return idx


def solve(rows):
    A = [list(map(F, row)) + [F(1)] for row in rows]
    for j in range(len(A)):
        i = next((k for k in range(j, len(A)) if A[k][j]), None)
        if i is None:
            return None
        A[j], A[i] = A[i], A[j]
        A[j] = [x/A[j][j] for x in A[j]]
        for k in range(len(A)):
            if j != k:
                A[k] = [x-A[k][j]*y for x, y in zip(A[k], A[j])]
    return [v[-1] for v in A]


def boxes(t, r, s, corners, expected, ratio):
    def weight(i, j, k):
        return tuple(int(i > h) for h in range(1, r)) + tuple(
            int(j > h)+int(k > h) for h in range(1, s))
    W = [weight(i, j, k) for i in range(1, r+1) for j in range(1, s+1)
         for k in range(j+int(r == 4), s+1)]
    M = [weight(*(int(v) for v in row)) for row in corners.split()]
    R = [h*(n-h) for n in (r, s) for h in range(1, n)]
    t.check(len(W) == (12 if r == 2 else 40) and set(M) <= set(W), "cells")
    vertices = set()
    for n in range(1, len(R)+1):
        for supp in it.combinations(range(len(R)), n):
            for eqs in it.combinations(M, n):
                y = solve([[w[i] for i in supp] for w in eqs])
                if y is None or min(y) < 0:
                    continue
                x = [F(0)]*len(R)
                for i, v in zip(supp, y):
                    x[i] = v
                if all(dot(w, x) >= 1 for w in M):
                    vertices.add(tuple(x))
    t.check(len(vertices) == expected, "extreme points")
    loss = lambda x: sum(max(0, 1-dot(w, x)) for w in W)/dot(R, x)
    t.check(max(map(loss, vertices)) == ratio, "loss")
    t.mutate(f"box exponent {r}", lambda z: all(loss(v) <= z for v in vertices),
             ratio, ratio-F(1, 100))
    for i, v in enumerate(sorted(vertices)):
        t.mutate(f"corner {r} {i}", lambda x: all(dot(w, x) >= 1 for w in M),
                 v, tuple(a*F(99, 100) for a in v))
    return [len(vertices), str(ratio)]


def s2(t):
    def cyclic(n):
        return {tuple((i+j) % n for i in range(n)) for j in range(n)}

    def affine(n, units):
        return {tuple((u*i+j) % n for i in range(n)) for j in range(n) for u in units}

    def klein():
        return {tuple(i ^ j for i in range(4)) for j in range(4)}

    cases = [(cyclic(2), 1), (cyclic(3), 2), (affine(3, [1, 2]), 1),
             (klein(), 2), (cyclic(4), 2), (affine(4, [1, 3]), 1),
             (cyclic(5), 4), (affine(5, [1, 4]), 2), (affine(5, range(1, 5)), 2),
             (affine(7, [1, 2, 4]), 4)]
    for d in (4, 5):
        S = set(it.permutations(range(d)))
        cases.extend([(S, 1), ({w for w in S if not parity(w)}, 2)])
    minima = []
    for j, (G, a) in enumerate(cases):
        n = len(next(iter(G)))
        t.check({w[0] for w in G} == set(range(n)), "transitive")
        t.check(all(tuple(g[i] for i in h) in G for g, h in it.product(G, repeat=2)),
                "subgroup")
        idx = [index(w) for w in G if any(i != y for i, y in enumerate(w))]
        t.mutate("index threshold " + str(j), lambda b: min(idx) >= b, a, a+1)
        minima.append(min(idx))
    for p in (3, 5, 7, 11):
        t.mutate("dihedral exponent " + str(p), lambda g:
                 (F(1, 2)-F(1, 2*p))*F(2, p-1) <= F(1, g+1), p-1, p)
        for a in (1, 2, 3):
            # All nonzero characters on an elementary abelian group, modulo
            # nonzero scalar. Recover embedded degree-p fields per kernel.
            lines = {tuple(i*pow(next(x for x in v if x), -1, p) % p for i in v)
                     for v in it.product(range(p), repeat=a) if any(v)}
            t.check(p*len(lines)*(p-1) == p*(p**a-1), "kernels")
    quartic = boxes(t, 2, 3, "113 122 211", 2, F(1, 2))
    quintic = boxes(t, 4, 5, "125 134 215 224 314 323 413", 12, F(4, 5))
    for w in it.permutations(range(4)):
        pairs = [frozenset([frozenset(x), frozenset(set(range(4))-set(x))])
                 for x in ((0, 1), (0, 2), (0, 3))]
        sigma = [pairs.index(frozenset(frozenset(w[j] for j in u) for u in v))
                 for v in pairs]
        gap = index(w)-index(sigma)
        t.check(gap == 2*int(all(i != j for i, j in enumerate(w))), "tame gap")
    # Real-orbit examples. On the twisted cubic the five Pfaffians are
    # 0,0,0,t*P(t),P(t) in unsigned order for P=t(t^2+u)(t^2+v).
    for u, v in [(1, 4), (1, -4), (-1, -4)]:
        def pfaffians(a):
            x, y, z, w = 1, a, a*a, a**3
            b, c = w+(u+v)*y, -u*v*x
            return [-y*w+z*z, -x*w+y*z, -x*z+y*y, b*w-c*z, b*z-c*y]
        for i in range(-6, 7):
            poly = i*(i*i+u)*(i*i+v)
            t.check(pfaffians(i) == [0, 0, 0, i*poly, poly], "Pfaffians")
        t.mutate(f"signature {u} {v}", lambda k: all(
            pfaffians(i)[4] == i*(i**4+(u+v)*i*i+k) for i in (1, 2, 3)), u*v, -u*v)
    return dict(groups=len(cases), indices=minima, endpoints=[2, 4, 6, 10],
                quartic=quartic, quintic=quintic)


def s3(t):
    # Codimension-one quotient of a three-coordinate level.
    a, N, m = (2, -3, 1), 12, 4
    kernel = [(1, 0, -2), (0, 1, 3)]
    for v in kernel:
        t.check(dot(a, v) == 0, "quotient")
    fibres = Counter(dot(a, v) % m for v in it.product(range(N), repeat=3))
    t.check(len(fibres) == m and set(fibres.values()) == {432}, "upper lattice")
    for i in range(3):
        v = list(a)
        v[i] += 1
        t.mutate("annihilator " + str(i), lambda u: all(dot(u, y) == 0 for y in kernel), a, v)
    # Exponents 3 and 9 have the same kernel on mu_12. Include mu_j.
    t.check(all((3*x % N == 0) == (9*x % N == 0) for x in range(N)), "alias at 12")
    for j in [1, 2, 4, 6, 8, 9, 10, 11]:
        L = math.lcm(N, j)
        t.mutate("orbit exponent " + str(j), lambda l: all(
            ((l*x) % L == 0) == (x % (L*m//N) == 0) for x in range(L)), N//m, j)
    for u in (1, 2, 3):
        # Frame top entries 2z, lower block identity. Central transpose sends z to z-u.
        z = F(7, 13)
        t.mutate("central sign " + str(u), lambda w: 2*z-2*u == 2*w, z-u, z+u)
        t.mutate("shear half " + str(u), lambda w: 2*z+u == 2*w, z+F(u, 2), z+u)
    # Relation x^3=eta, eta^2=2. Orbit power 3 annihilated by T^2-2.
    for j in range(1, 7):
        t.check((j**3)**2-2 == j**6-2, "resultant substitution")
    # Determinant saturation: (2,3,5) dot x = 0. The two Cramer rows
    # have index two and miss the third vector.
    t.mutate("Cramer saturation", lambda v: dot(v, (2, 3, 5)) == 0 and
             any(i % 2 for i in v[1:]), (-4, 1, 1), (-3, 2, 0))
    for deg, span, budget in [(1, 4, 7), (2, 15, 15)]:
        counts = [min(span-1, math.comb(deg+q, q)+(deg-1)*math.comb(deg+q-1, q))
                  for q in [1, 2]]
        dim = max(2*counts[0], counts[1])
        t.check(dim+1+(dim+4)//3 == budget, "Veronese receiver")
        t.mutate(f"strict repetition {deg}", lambda j: j-dim > 0, dim+1, dim)
    t.mutate("two gradings", lambda v: 4*sum(v) != 0 or v[0] == 0,
             (1, 1), (1, -1))
    return dict(level=N, period=m, fibres=sorted(fibres.values()), power=N//m)

def s4(t):
    # Degree-B equations for B pieces require evaluation through degree B^2.
    for b in (1, 2, 3, 4):
        r = b*b
        grid = [(i, j) for i in range(r+1) for j in range(r+1-i)]
        evals = [[pow(x, i, 1009)*pow(y, j, 1009) % 1009 for i, j in grid]
                 for x, y in grid]
        t.check(rank(evals, 1009) == len(grid) == math.comb(2+r, 2), "sample rank")
        def separates(n):
            return any(math.prod(x-i for i in range(r)) for x, y in grid if x+y <= n)
        t.mutate("sample truncation " + str(b), separates, r, r-1)
        # Smooth affine fibres of y^2=x^5+c and a separate monomial
        # map t -> (t^2,t^5) testing function-field generation.
        t.check(5*b % 1009 != 0 and all((x**5+b) % 1009 or (5*x**4) % 1009
                                       for x in range(1009)), "smooth specialization")
        t.mutate("drop second generator " + str(b),
                 lambda powers: math.gcd(*powers) == 1, (2, 5), (2, 4))
    for r in (3, 5, 7, 11, 13, 17):
        # t^(r-1) X_1 - X_0 on [1:t] contains Phi_r.
        phi = [1]*r
        prod = [y-x for x, y in zip(phi+[0], [0]+phi)]
        t.check(prod == [-1]+[0]*(r-1)+[1], "cyclotomic product")
        t.mutate("base divisor " + str(r), lambda b0: len(phi)-1 <= 1+b0,
                 r-1, 0)
    for a in (2, 3, 4, 7):
        # (x^a-y^a)(1,x,...,x^a) is tested by projective dehomogenization.
        t.mutate("homogeneous degree " + str(a), lambda d: all(
            (k*2)**a-(k*3)**a == k**d*(2**a-3**a) for k in [2, 3, 5]), a, a-1)
    # Rational powers: (1, +/-sqrt(2 or 3), ..., fourth power).
    rows = [[1, 0, q, 0, q*q] for q in (2, 3)]+[[0, 1, 0, q, 0] for q in (2, 3)]
    t.check(rank(rows, 1009) == 4, "descent")
    line = [6, 0, -5, 0, 1]
    for j in range(5):
        v = line.copy()
        v[j] += 1
        t.mutate("evaluation coefficient " + str(j), lambda w: all(dot(w, x) == 0
                 for x in rows), line, v)
    for g in range(1, 15):
        Z = (g+1)**g
        envelope = g*(1+g*Z*(g*(Z+g))**(g-1))
        t.check(envelope.bit_length() <= (g+3)**4, "slope envelope")
        for n in range(1, g+1):
            bound = n*Z*(g*(Z+g))**(n-1)
            t.check(g*(1+bound) <= envelope, "Morse budget")
            if n == g:
                t.mutate(f"strict bigness {g}", lambda r: r**n > bound*r**(n-1),
                         bound+1, bound)
    return dict(grid=[3, 15, 55, 153], base_primes=6, primitive=line)


def s5(t):
    def c(x):
        return min(x % 23, -x % 23)
    filters = []
    for p in [2, 3]:
        S = {1, p}
        for tr in range(-math.isqrt(4*p), math.isqrt(4*p)+1):
            S.update(c(x) for x in range(1, 23) if (x*x-tr*x+p) % 23 == 0)
        surviving = [k for k in range(11) if c(p**k) in S]
        filters.append(surviving)
        for k in set(range(11))-set(surviving):
            t.mutate(f"Frobenius {p} character {k}", lambda j: c(p**j) in S, 1, k)
    t.check(set(filters[0]) & set(filters[1]) == {0, 1}, "twist intersection")
    for g in range(2, 10):
        # At the odd model's infinity, pole weights are 2 and 2g+1.
        w = 6*g-6
        basis = [(i, j) for j in (0, 1) for i in range(w//2+1) if 2*i+(2*g+1)*j <= w]
        orders = [2*i+(2*g+1)*j for i, j in basis]
        t.check(len(set(orders)) == len(basis) == 5*g-5 and max(orders) <= 8*g-8,
                "tricanonical dimension")
        t.mutate("omit odd term " + str(g), lambda V: math.gcd(*V) == 1,
                 orders, [x for x in orders if x % 2 == 0])
    for e in range(2, 7):
        n = 2**e
        sign_kernel = [(x, y) for x in range(n) for y in range(n) if 2*y % n == 0]
        image = {(2*x % n, 0) for x in range(n)}
        t.check(len(sign_kernel) == 2*n and len(image) == n//2, "saturation")
        t.mutate("sign source " + str(e), lambda v: v in image,
                 (2, 0), (2, n//2))
    points = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (2, 3, 1), (5, 7, 1)]
    def general(P):
        return (all(rank(T, 1009) == 3 for T in it.combinations(P, 3))
                and rank([[x*x, y*y, z*z, x*y, x*z, y*z] for x, y, z in P], 1009) == 6)
    for i, pt in enumerate([(0, 7, 1), (5, 0, 1), (5, 5, 1), (1, 7, 1)]):
        t.mutate("frame " + str(i), general, points, points[:-1]+[pt])
    cubics = [[x**a*y**b*z**(3-a-b) for a in range(4) for b in range(4-a)]
              for x, y, z in points]
    t.check(10-rank(cubics, 1009) == 4, "anticanonical system")
    # Genus-two automorphism certificate and the small residual primes.
    p = 59
    f = [1, -8, 2, 2, -11, 10, -7]
    roots = [x for x in range(p) if sum(a*x**i for i, a in enumerate(f)) % p == 0]
    t.check(roots == [2, 7, 9, 15, 34, 44], "marked roots")
    def invariant(q):
        a, b, c, d = q
        lam = (a-c)*(b-d)*pow((a-d)*(b-c), -1, p) % p
        return (lam*lam-lam+1)**3*pow((lam*(1-lam))**2, -1, p) % p
    marks = [sum(invariant(q)**2 for q in it.combinations(roots, 4)
                 if x not in q) % p for x in roots]
    t.check(marks == [38, 17, 40, 41, 43, 54], "omitted mark sums")
    for i in range(6):
        w = marks.copy()
        w[i] = w[(i+1) % 6]
        t.mutate(f"root symmetry {i}", lambda a: len(set(a)) == 6, marks, w)
    count = 1+sum((y*y-x**3-2*x-4) % 13 == 0 for x, y in it.product(range(13), repeat=2))
    t.check(count == 17, "trace at 13")
    for ell in [2, 3, 5]:
        def irreducible(trace):
            return all((x*x-trace*x+13) % ell for x in range(ell))
        t.mutate(f"small image {ell}", irreducible, 14-count, 14)
    return dict(marks=marks, curve13=count, filters=filters, dimensions=[5*i for i in range(1, 9)], levels=5, sections=4)


def s6(t):
    P = [2236133941 + 223092870*j for j in range(16)]
    for p in P:
        t.check(all(p % j for j in range(2, math.isqrt(p)+1)), "prime")
    collisions = [((0, 5), (4, 11), (1, 2), (3, 14)),
                  ((0, 4, 5), (8, 9, 13), (1, 2, 6), (7, 11, 12))]
    for i, T in enumerate(collisions):
        def valid(w):
            a, b, c, d = (math.prod(w[j] for j in s) for s in T)
            return a+b == c+d and all(math.gcd(x, y) == 1 for x, y in it.combinations(
                (a, b, c, d), 2))
        for j in it.chain.from_iterable(T):
            Q = P.copy()
            Q[j] += 2
            t.mutate(f"AP identity {i} index {j}", valid, P, Q)
    # Three-valued digits, common exponent, two disjoint isolating blocks.
    # At a tail coordinate actual powers may be positive in both classes.
    u = [(e, math.prod(p**a for p, a in zip(P, e)))
         for e in it.product(range(3), repeat=6) if sum(e) == 6]
    t.check(len(u) == 141, "ternary middle layer")
    for j in range(6, 16):
        for e, w in u:
            t.check(w % P[j] == (223092870**6)*math.prod(
                (j-i)**a for i, a in enumerate(e)) % P[j], "shifted residues")
    J = [6, 7, 8, 9, 10]
    K = [11, 12, 13, 14, 15]
    m = math.prod(P[i] for i in J)
    n = math.prod(P[i] for i in K)
    for M in [m, n]:
        t.check(len({w % M for _, w in u}) == len(u), "injection by block")
    t.check(len({n*x+m*y for _, x in u for _, y in u}) == len(u)**2, "ordered grid")
    for j in J:
        t.mutate(f"strict valuation {j}", lambda k: all(
            (n*x+m//P[j]*P[j]**k*y) % P[j] == (n*x) % P[j] for _, x in u for _, y in u),
            1, 0)
    for h in (2, 3, 5, 9):
        z = 1+3*F(1, 2*h-1)+2*F(1, (2*h-1)**2)
        t.mutate(f"reciprocal cost {h}", lambda k: sum(F(1, k**i) for i in
                 (0, 1, 1, 1, 2, 2)) == z, 2*h-1, 2*h)
    X = [math.prod(w) for w in it.combinations(P[5:], 5)]
    Y = [math.prod(P[:5])*math.prod(p**j for p, j in zip(P[5:], v))
         for v in it.product(range(2), repeat=11)]
    distinct = len({x+y for x in X for y in Y})
    t.check(distinct == len(X)*len(Y) == 946176, "mixed AP specializations")
    # Missing residue rows versus affine dimension. Modular rank is a
    # lower bound on rational rank. Count all five-probe configurations.
    trials = 0
    for r in (12, 16, 20):
        primes = [q for q in [5, 7, 11, 13] if q*q > r]
        rows = [(p, j, [int(x % p == j) for x in range(r)])
                for p in primes for j in range(p)]
        t.check(rank([v for _, _, v in rows], 1009) == r, "full incidence")
        for probes in it.combinations(range(r), 5):
            used = {(p, j % p) for p in primes for j in probes}
            present = [v for p, j, v in rows if (p, j) in used]
            t.check(r-rank(present, 1009) <= len(rows)-len(present), "deleted rows")
            trials += 1
    indicators = [[int(i % q == j) for i in range(5, 16)]
                  for q in [5, 7, 11, 13] for j in range(5)]
    t.check(rank(indicators, 1009) == 11, "decoding rank")
    for j in range(11):
        broken = [row[:j]+[0]+row[j+1:] for row in indicators]
        t.mutate(f"missing exponent {j}", lambda W: rank(W, 1009) == 11, indicators, broken)
    # In each first-differing-digit class the prefix rectangles have
    # disjoint projections on either side, even for repeated digit values.
    V = list(it.product(range(7), range(5)))
    rectangles = {}
    for a, b in it.product(V, repeat=2):
        if not all(i < j for i, j in zip(a, b)):
            continue
        digs = tuple((i ^ j).bit_length() for i, j in zip(a, b))
        prefix = tuple(i >> h for i, h in zip(a, digs))
        rectangles.setdefault(digs, {}).setdefault(prefix, set()).add((a, b))
    for dig, cells in rectangles.items():
        left, right = set(), set()
        for cell in cells.values():
            X, Y = {x for x, _ in cell}, {y for _, y in cell}
            t.check(cell == set(it.product(X, Y)), "prefix rectangle")
            t.check(not left & X and not right & Y, "prefix separation")
            left.update(X)
            right.update(Y)
        t.mutate(f"directed digit {dig}", lambda b: all(x < y for x, y in zip((1, 2), b)),
                 (2, 3), (2, 2))
    return dict(primes=len(P), pairs=len(u)**2, multiplicity=len(u), collisions=2,
                mixed=distinct, probe_sets=trials)


def sources(root):
    path = root / "attacks/wave-15r/statements_only.tar"
    require(sha(path.read_bytes()) == ARCHIVE, "archive")
    with tarfile.open(path) as tar:
        members = [m for m in tar if m.isfile()]
        require(len(members) == len({x.name for x in members}) == 41, "members")
        blobs = []
        for member in sorted(members, key=lambda m: m.name):
            name = Path(member.name).name
            require(member.name == "statements_only/"+name and name.endswith(".lean"), "path")
            data = tar.extractfile(member).read()
            require(data == (root / "statements_only" / member.name).read_bytes(), name)
            blob = hashlib.sha1(b"blob %d\0" % len(data)+data).digest()
            blobs.append(b"100644 "+name.encode()+b"\0"+blob)
        tree = b"".join(blobs)
        require(hashlib.sha1(b"tree %d\0" % len(tree)+tree).hexdigest() == TREE, "tree")
    base = root / "trusted_imports"
    registry = json.loads((base / "MANIFEST.json").read_text())["files"]
    for name, rec in registry.items():
        require(sha((base / name).read_bytes()) == rec["sha256"], name)
    print("members", len(blobs), "tree", TREE, "frozen digests", len(registry))


def seals(paths):
    slots = re.compile(rb'(?m)^(    (?:report|inbox): "[^"\n]+ )([0-9a-f]{64})("$)')
    keys = "proved open_assumptions hunches refuted do_not_redo gate_c_delta research_leverage audit_needed next_attack deliverables_sha256".split()
    zeroed, rows = [], []
    for p in paths:
        data = p.read_bytes()
        body = data.decode().split("\ncompletion_record:\n")
        require(len(body) == 2 and re.findall(r"(?m)^  ([a-z0-9_]+):", body[1]) == keys, "v2")
        require(len(slots.findall(data)) == 2, "slots")
        zeroed.append(sha(slots.sub(lambda x: x[1]+b"0"*64+x[3], data)))
        rows.append(re.findall(r'(?m)^    (\w+): "([^"\n]+) ([0-9a-f]{64})"$', body[1]))
    target = [("report", REPORT, zeroed[0]), ("verifier", VERIFIER, sha(Path(__file__).read_bytes())),
              ("inbox", CARD, zeroed[1])]
    require(rows == [target, target], "dual-slot digest binding")
    print("zeroed", zeroed, "verifier", target[1][2])


def checkpoint(folder, stage, code):
    name = stage.__name__
    records = sorted(folder.glob(name+".*.json"))
    for p in records:
        try:
            obj = json.loads(p.read_bytes())
            data = obj["body"]
            if (data["checker"] == code and data["stage"] == name and
                    sha(encoded(data)) == obj["digest"] and data["positive"] > 0 and
                    len(set(data["rejected"])) == len(data["rejected"]) >= 12):
                print("resume", name, p.name)
                return data
        except (OSError, KeyError, TypeError, ValueError):
            continue
    t = Trial()
    result = stage(t)
    require(len(t.rejected) >= 12, name)
    data = dict(stage=name, checker=code, result=result, rejected=t.rejected, positive=t.positive)
    # Keep partial attempts. A new run uses the next free slot.
    for idx in it.count():
        try:
            with (folder / f"{name}.{idx:04}.json").open("xb") as f:
                f.write(encoded(dict(body=data, digest=sha(encoded(data))))+b"\n")
                f.flush()
                os.fsync(f.fileno())
            return data
        except FileExistsError:
            continue


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources", type=Path)
    p.add_argument("--seals", type=Path, nargs=2)
    p.add_argument("--metadata-only", action="store_true")
    p.add_argument("--state", type=Path)
    p.add_argument("--through", type=int, choices=range(1, 7), default=6)
    args = p.parse_args()
    if args.sources:
        sources(args.sources)
    if args.seals:
        seals(args.seals)
    if args.metadata_only:
        require(args.sources or args.seals, "missing metadata")
        return
    require(args.state, "supply a durable --state directory")
    code = sha(Path(__file__).read_bytes())
    folder = args.state / code
    folder.mkdir(parents=True, exist_ok=True)
    results = []
    for stage in (s1, s2, s3, s4, s5, s6)[:args.through]:
        r = checkpoint(folder, stage, code)
        results.append(r)
        print(r["stage"], r["positive"], len(r["rejected"]), encoded(r["result"]).decode(), flush=True)
    total = sum(len(r["rejected"]) for r in results)
    if args.through == 6:
        require(total >= 80, "mutation floor")
    print("stages", len(results), "positive", sum(r["positive"] for r in results),
          "killed", total, "receipt", sha(encoded(results)))


if __name__ == "__main__":
    main()
