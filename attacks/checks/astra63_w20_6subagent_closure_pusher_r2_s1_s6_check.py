#!/usr/bin/env python3
"""Exact finite controls for the six second-round arguments. Standard library only.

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

REPORT = "attacks/wave-20/astra63_w20_6subagent_closure_pusher_r2_s1_s6.md"
VERIFIER = "attacks/checks/astra63_w20_6subagent_closure_pusher_r2_s1_s6_check.py"
CARD = "wiki/inbox/20261213-062000_astra63-w20_6subagent-closure-pusher-r2_a6c6.md"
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


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def bins(k, n):
    if k == 1:
        yield (n,)
        return
    for j in range(n+1):
        for row in bins(k-1, n-j):
            yield (j,)+row


def fourier_gap(counts, powers):
    """Cyclotomic coefficients in 1,z,...,z^(q-2), q prime."""
    q = len(counts)
    autocorr = [sum(n*counts[(i+j) % q] for i, n in enumerate(counts)) for j in range(q)]
    raw = [0]*q
    for power in powers:
        for j, c in enumerate(autocorr):
            raw[power*j % q] += c
        raw[0] -= 1
    return [x-raw[-1] for x in raw[:-1]]


def s1(t):
    q = 17
    powers = list(range(1, 9))
    correct = (0,)+(1,)*16
    census = Counter()
    for row in bins(9, 8):
        counts = (2*row[0],)+row[1:]+row[:0:-1]
        t.check(sum(counts) == 16 and dot(counts, range(q)) % q == 0, "reciprocal")
        collision = sum(math.comb(x, 2) for x in counts)
        gap = fourier_gap(counts, powers)
        t.check(gap == [17*collision]+[0]*15, "half trace")
        t.check((collision == 0) == (counts == correct), "unique zero")
        census[collision] += 1
    t.check(sum(census.values()) == 12870, "multiset census")
    wrong = [0]*q
    for j, u in ((4, 6), (5, 2)):
        wrong[j] = wrong[-j] = u
    for j in powers:
        t.mutate(f"dropped-power-{j}",
                 lambda v: fourier_gap(wrong, v) == [17*32]+[0]*15,
                 powers, [i for i in powers if i != j])
    for j in range(1, q):
        bad = tuple(int(i != j) for i in range(q))
        t.check(fourier_gap(bad, powers) == [0]*16, "shift alias")
        t.mutate(f"missing-root-{j}", lambda v: sum(v) == 16 and dot(v, range(q)) % q == 0,
                 correct, bad)
    # Test the faithful restrictions against the six spin rays.
    rays = [(1, 0, 0, 0), (0, 1, 0, 0), (-1, 0, 1, 0), (0, -1, 1, 0),
            (0, 0, -1, 1), (-1, -1, 0, 1)]
    raw_rows = [(1, 1, 2, 3), (1, 1, 1, 2), (0, 0, 1, 1), (0, 0, 0, 1),
                (1, 0, 1, 1), (0, 1, 1, 1)]
    chars = [(2, 2, j, 2) for j in (0, 0, 2, 4)]
    lt = (1, 1, 0, 1)
    failed = []
    for v in rays:
        t.check(all(dot(w, v) >= 0 for w in raw_rows), "Hecke tests")
        t.check(dot(v, (2, 2, 4, 6)) == 2, "double")
        failed.append(tuple(i for i, w in enumerate(chars) if dot(v, w) < 0))
    t.check(failed == [(), (), (0, 1), (0, 1), (3,), (0, 1, 2, 3)], "join signs")
    t.check([i for i, v in enumerate(rays) if dot(lt, v) >= 0] == [0, 1, 4], "tetrahedral")
    for j in (2, 3, 5):
        t.mutate(f"missing-tetrahedral-{j}", lambda v: dot(lt, v) >= 0, rays[4], rays[j])
    for a, b, c, d in it.product(range(-3, 4), repeat=4):
        v = (a, b, c, d)
        if min(dot(v, w) for w in raw_rows+[lt]) < 0:
            continue
        B = dot(v, (2, 2, 4, 6))
        Q = a+b+d
        t.check(B-4*d == dot(v, chars[-1]) and B == 2*Q+4*(c+d), "spin identity")
        t.check((c >= 0 and a+b >= 0) == (2*d <= 2*(c+d) and d <= Q), "two signs")
    # The single fourth-degree discrepancy vanishes iff 1+trace(A^2)=0.
    # Reduce that relation modulo Phi_17 over the integers.
    fourth = 0
    for row in bins(9, 8):
        counts = (2*row[0],)+row[1:]+row[:0:-1]
        cy = [int(j == 0)+counts[9*j % 17] for j in range(17)]
        t.check((len(set(cy)) == 1) == (counts == correct), "fourth-degree zero")
        fourth += len(set(cy)) == 1
    t.check(fourth == 1, "one spectrum")
    for j in range(1, 17):
        t.mutate(f"even-trace-shift-{j}", lambda k: len({int(i == k)+correct[i] for i in range(17)}) == 1,
                 0, j)
    # Rigorous cosine intervals. Machin formula with alternating rational tails.
    def atan_inv(n):
        return sum(F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(18))
    pi_low = 16*atan_inv(5)-4*atan_inv(239)-F(1, 10**23)
    def cosine(j):
        x = pi_low*2*min(j % 17, 17-j % 17)/17
        return sum((-1)**i*x**(2*i)/math.factorial(2*i) for i in range(17))
    eps = F(1, 10**17)
    t.check(F(4**34, math.factorial(34))+F(1, 10**21) < eps, "Taylor tail")
    for i, lo, hi in ((1, 204, 206), (2, -50, -48), (3, 33, 36), (6, -292, -289)):
        val = 2*(cosine(i)+cosine(4*i))
        t.check(F(lo, 100)+4*eps < val < F(hi, 100)-4*eps, "quartic period")
        t.mutate(f"wrong-sign-{i}", lambda z: F(lo, 100) < z < F(hi, 100), val, -val)
    return dict(spectra=sum(census.values()), gap=17*32, zero=census[0],
                pairs=sum([30, 60, 120, 30]), spin_survivors=[0, 1, 4])


def odd_factors(n):
    out = []
    for p in range(3, n+1, 2):
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        if n < p:
            break
    return out


def root_factor(u, factors):
    return math.prod(1 if u % p == 0 else
                     (2 if pow(u, (p-1)//2, p) == 1 else 0) for p in factors)


def s2(t):
    endpoints = []
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        alpha = F(3, 2*(p+1))
        a0 = (p-1)//2
        value = (F(3, 2)-alpha)/a0
        g = (p*p-1)//(p-2)-1
        endpoints.append(g)
        t.mutate(f"exponent-{p}", lambda h: value <= F(1, a0)+F(1, h+1), g, g+1)
        t.check(value == F(3*p, p*p-1) and p*alpha == F(3, 2)-alpha, "balance")
        t.check(F(1, 2)-3*alpha/2 >= F(1, 8) and 2*alpha <= 1-alpha,
                "off-diagonal margin")
        t.mutate(f"cutoff-scale-{p}", lambda c: p*c-1 > 0, F(1, 4), F(1, p))
        xi = F(1, 10000*p)
        t.check((alpha-3*xi/4)/16 > 4*xi and F(1, 64) > xi, "shift errors")
    for k in range(80):
        t.check(math.comb(2*k+3, 3) <= math.comb(k+15, 15), "square product")
    for q in (3, 5, 7, 11, 13, 17, 19):
        # The ramified exponent p becomes one after rational division.
        for p in (5, 7, 11):
            t.mutate(f"ramification-{q}-{p}", lambda r: (q**p)//q**(2*r) == q,
                     (p-1)//2, (p-3)//2)
    seen = 0
    for y in range(1, 81):
        hist = Counter((j*j) % (y*y) for j in range(y*y))
        factors = odd_factors(y)
        for a in range(1, 20, 2):
            for b in range(1, 20, 2):
                for sign in (-1, 1):
                    value = sign*a*b
                    r = root_factor(value, factors)
                    rhs = sum(math.prod((root_factor(value, [p])-1) for p in block)
                              for n in range(len(factors)+1) for block in it.combinations(factors, n))
                    t.check(r == rhs, "squarefree expansion")
                    if math.gcd(a*b, y) != 1:
                        continue
                    for h in {1, a, b, a*b}:
                        z = 4*sign*(a*b)**5//h**4
                        actual = hist[z % (y*y)]
                        t.check(actual <= 8*r and (y % 2 == 0 or actual == r), "lifted roots")
                        seen += 1
    for y in (4, 8, 12, 16, 20, 24, 32):
        count = sum((j*j-4) % (y*y) == 0 for j in range(y*y))
        t.mutate(f"dyadic-roots-{y}", lambda c: count <= c*root_factor(1, odd_factors(y)), 8, 1)
    # Exact rank and degree margins in the elliptic packing and quintic sieve.
    t.check(539**539 < 2**202 * 500**500 * 39**39, "code exponent")
    x = F(39, 500)
    t.check(4*x*(x+1)/(1+2*x)**2*(1-F(10, 2*102**2))**2 > F(501, 1000)**2,
            "path Rayleigh bound")
    for r in range(3, 1003):
        k = (39*r+499)//500+100
        a = min(F((i+1)*(i+r-2), (2*i+r)*(2*i+r-2)) for i in (k-100, k-1))
        t.check(4*a*(1-F(10, 2*102**2))**2 > F(501, 1000)**2, "finite rank")
    cost = F(1, 6)+F(17, 100000)
    t.mutate("code-slack", lambda e: cost/(1-e) < F(7, 25), F(101, 250), F(41, 100))
    t.mutate("cubic-rank", lambda r: cost+F(101, 250)*r < F(1, 4), F(41, 200), F(21, 100))
    t.mutate("quartic-slice", lambda b: F(7, 25)*b+F(1, 200) <= F(1, 4), F(7, 8), F(8, 9))
    t.mutate("quintic-gap", lambda v: F(79, 80)-v == F(37, 240), F(5, 6), F(1))
    t.check(all(r >= 4*w for r, w in zip((3, 4, 3, 4, 6, 6, 4),
            (F(3, 4), F(1, 2), F(1, 4), F(3, 5), F(6, 5), F(4, 5), F(2, 5)))), "weights")
    return dict(last_g=endpoints, roots=seen, mean_five="5/4", count_five="5/8")


def cyclotomic_zero(terms, order):
    """Exact reduction for orders 2^h and 3*2^h (h >= 1)."""
    coeff = Counter(i % order for i in terms)
    if order & (order-1) == 0:
        return all(coeff[j] == coeff[j+order//2] for j in range(order//2))
    e = order//6
    require(order == 6*e and e > 0 and e & (e-1) == 0, "order")
    # Phi_(6e) = X^(2e)-X^e+1
    for j in range(order-1, 2*e-1, -1):
        coeff[j-e] += coeff[j]
        coeff[j-2*e] -= coeff[j]
    return all(coeff[j] == 0 for j in range(2*e))


def s3(t):
    census = []
    for q in (4, 6, 8, 12, 16, 24, 32):
        pts = list(it.product(range(q), repeat=3))
        inputs = {v for v in pts if cyclotomic_zero((0,)+v, q)}
        def piece(j, shift):
            return {v for v in pts if v[j] == q//2 and
                    (v[(j+1) % 3]-v[(j+2) % 3]-shift) % q == 0}
        cuts = [piece(j, q//2) for j in range(3)]
        t.check(len(inputs) == 3*q-3 and set.union(*cuts) == inputs, "torsion locus")
        t.check(all(len(a & b) == 1 for a, b in it.combinations(cuts, 2)), "overlaps")
        for j in range(3):
            others = set.union(*(c for i, c in enumerate(cuts) if i != j))
            t.mutate(f"lost-coset-{q}-{j}", lambda w: others | w == inputs, cuts[j], set())
            t.mutate(f"wrong-translate-{q}-{j}", lambda w: others | w == inputs,
                     cuts[j], piece(j, q//2+1))
        census.append(len(inputs))
    # A non-coordinate quotient of a four-dimensional translation group.
    # Character rows e_i-e_4 kill the common translation.
    for q in (4, 6, 8, 12):
        fibres = Counter()
        for v in it.product(range(q), repeat=4):
            w = tuple((x-v[3]) % q for x in v[:3])
            t.check(cyclotomic_zero(v, q) == cyclotomic_zero((0,)+w, q), "invariant cut")
            fibres[w] += 1
        t.check(set(fibres.values()) == {q} and len(fibres) == q**3, "diagonal")
        t.mutate(f"unsaturated-{q}", lambda m: len({(m*x) % q for x in range(q)}) == q, 1, 2)
    for m in range(3, 35):
        # Conjugate torsion orders need the Euler phi factor.
        phi = sum(math.gcd(j, m) == 1 for j in range(1, m+1))
        t.check(m <= 2*phi**2, "Euler")
    # Mixed torus on two real isotypic summands after adjoining i.
    # In each block multiplication by a+bi has multiplier a^2+b^2.
    for p in (3, 5, 7, 11, 13):
        norm = Counter()
        for a, b in it.product(range(p), repeat=2):
            x = (a, -b, b, a)
            lam = (a*a+b*b) % p
            t.check(mm(x, (a, b, -b, a), p) == (lam, 0, 0, lam), "involution")
            if lam:
                norm[lam] += 1
        t.check(len(norm) == p-1 and set(norm.values()) == {p-(-1)**((p-1)//2)},
                "split and inert fibres")
        t.mutate(f"unequal-multiplier-{p}", lambda v: len({det(x) % p for x in v}) == 1,
                 [(1, 0, 0, 1), (-1, 0, 0, -1)], [(1, 0, 0, 1), (1, -1, 1, 1)])
    return dict(coset_unions=census, quotient_rank=3)


def s4(t):
    # Interpolation on a degree-d irreducible affine graph y=x^d.
    # The distinct x exponents of degree <= b are a Hilbert basis.
    data = []
    for d in (2, 3, 4, 5):
        for b in (2, 3, 4, 5, 6):
            exps = sorted({i+d*j for j in range(b+1) for i in range(b+1-j)})
            h = math.comb(b+2, 2)-(math.comb(b-d+2, 2) if b >= d else 0)
            t.check(len(exps) == h, "Hilbert function")
            rows = [[pow(3, i*m, 65537) for m in exps] for i in range(h)]
            t.check(rank(rows, 65537) == h, "evaluation basis")
            t.mutate(f"last-vector-{d}-{b}", lambda v: rank(v, 65537) == h, rows, rows[:-1])
            data.append(h)
    # Verify a strict loss for each degree less than the product in a union test.
    for c in range(2, 7):
        b = c+1
        blocks = [set(range(j*b, (j+1)*b)) for j in range(c)]
        def covered(v):
            return all(any(i in block for block in v) for i in range(b*c))
        t.mutate(f"missing-patch-{c}", covered, blocks, blocks[1:])
        t.check(all(math.prod(i-j for j in range(c*b)) == 0 for i in set.union(*blocks))
                and math.prod(c*b-j for j in range(c*b)) != 0, "union witness")
    # Two conjugate plane curves y=+/-sqrt(2)*f(x): K-points occur at f=0.
    for d in range(1, 12):
        f = lambda x: math.prod(x-j for j in range(d))
        t.check([(x, y) for x in range(-4, d+4) for y in range(-5, 6) if y*y == 2*f(x)**2]
                == [(j, 0) for j in range(d)], "conjugate intersections")
        t.mutate(f"split-field-{d}", lambda a: all(y*y != a*f(x)**2 for x in (-1, d)
                 for y in (f(x), -f(x))), 2, 1)
    for size in range(1, 26):
        price = max(2, size**size)
        t.check(price <= 2**((size+2)**2), "initial degree")
        t.check(2*(size+1) <= (size+2)**2, "stage count")
    for ell, e, marks in it.product(range(1, 12), range(1, 10), range(3, 14)):
        mult = 2*ell*(ell*e+2)
        degree = mult*(marks-2)-mult//(2*ell)
        dimension = sum(degree-j*e+1 for j in range(ell))
        t.check(dimension > mult*(ell*(marks-2)-1), "jet margin")
        if marks == 3 and e == 1:
            t.mutate(f"missing-degree-{ell}", lambda z: dimension > mult*(ell*(marks-2)-z), 1, 0)
    t.check((216-1) % 5 == 0 and (1+6+36) % 5 != 0, "rationalization branch")
    return dict(hilbert=data, product_cuts=5, noninvariant=11)


def mm(x, y, p):
    a, b, c, d = x
    e, f, g, h = y
    return tuple(u % p for u in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def minus(x, y, p):
    return tuple((a-b) % p for a, b in zip(x, y, strict=True))


def det(x):
    a, b, c, d = x
    return a*d-b*c


def tangent(g, p):
    """Images of Ad(g)-1 and their brackets with the Lie algebra."""
    a, b, c, d = g
    inv = d, -b, -c, a
    basis = [(1, 0, 0, -1), (0, 1, 0, 0), (0, 0, 1, 0)]
    rows = [minus(mm(mm(g, x, p), inv, p), x, p) for x in basis]
    brackets = [minus(mm(x, y, p), mm(y, x, p), p) for x in rows for y in basis]
    return rows, brackets


def s5(t):
    def trace(q, a, b):
        return q-sum((y*y-x**3-a*x-b) % q == 0 for x in range(q) for y in range(q))

    tests = [(13, 2, 4, -3), (13, 2, 6, -2), (29, 2, 5, 0), (29, 2, 8, 1)]
    for q, a, b, f in tests:
        t.check((4*a**3+27*b*b) % q != 0 and trace(q, a, b) == f, "good pair")
        t.check(sum((x*x+1) % q == 0 for x in range(q)) == 2, "split")
        for side in (1, -1):
            t.mutate(f"Frobenius-{q}-{b}-{side}", lambda v: v == trace(q, a, b), f, f+side)
    for q in (7, 11):
        t.mutate(f"minimal-{q}", lambda b: (4*(-3)**3+27*b*b) % q == 0 and
                 (4*(-3)**3+27*b*b) % (q*q) != 0, 2+q, 2+q*q)
    for p in (2, 3, 5):
        t.check(all((x*x+3*x+13) % p for x in range(p)), "irreducible")
        t.mutate(f"reducible-{p}", lambda a: all((x*x-a*x+13) % p for x in range(p)),
                 -3, 14)
    t.mutate("missing-second-fibre", lambda primes: math.gcd(*primes) == 1, [13, 29], [13])
    for p in range(3, 101, 2):
        if all(p % q for q in range(2, math.isqrt(p)+1)):
            t.check(any(q != p and (q-1) % p != 0 for q in (7, 11)), "isolated inertia")
    identity = 1, 0, 0, 1
    counts = []
    for p in (2, 3, 5, 7, 11):
        sl = [g for g in it.product(range(p), repeat=4) if det(g) % p == 1]
        t.check(len(sl) == p*(p*p-1), "special linear")
        counts.append(len(sl))
        noncentral = [g for g in sl if g[1] or g[2] or g[0] != g[3]]
        if p == 2:
            noncentral = [g for g in noncentral if mm(g, g, p) != identity]
        for g in noncentral:
            rows, br = tangent(g, p)
            t.check(rank(rows+br, p) == 3, "tangent brackets")
            if p == 2:
                t.check(rank(rows, p) == 2, "level two shortfall")
            elif p <= 5:
                span = rows[:]
                for h in sl:
                    a, b, c, d = h
                    span.extend(mm(mm(h, x, p), (d, -b, -c, a), p) for x in rows)
                    if rank(span, p) == 3:
                        break
                t.check(rank(span, p) == 3, "normal span")
        t.mutate(f"scalar-{p}", lambda g: rank(sum(tangent(g, p), []), p) == 3,
                 noncentral[0], identity)
    sl4 = [g for g in it.product(range(4), repeat=4) if det(g) % 4 == 1]
    t.check(len(sl4) == 48 and len(sl4)*counts[1] == 1152, "index")
    t.mutate("first-layer-only", lambda both: rank(sum(tangent((0, 1, 1, 1), 2)[:both], []), 2) == 3,
             2, 1)
    for u in (2, 3, 4, 5, 7, 8, 9, 11, 13, 15):
        primitive = sum(math.gcd(x, y, u) == 1 for x in range(u) for y in range(u))
        factors = [p for p in range(2, u+1) if u % p == 0 and all(p % i for i in range(2, p))]
        t.check(u*u*math.prod(F(p*p-1, p*p) for p in factors) == primitive, "primitive orbit")
        t.mutate(f"all-vectors-{u}", lambda z: z == primitive, primitive, u*u)
    # Complex conjugation reverses J. Check the graph determinant on integral bases.
    c = (1, 0, 0, -1)
    for p in (3, 5, 7, 11, 13):
        for a, b, d in it.product(range(p), repeat=3):
            j = a, b, d, -a
            if det(j) % p == 0:
                continue
            cj = mm(mm(c, j, p), c, p)
            t.check(det(minus(j, cj, p)) % p == -4*b*d % p, "graph bracket")
        j = 0, -1, 1, 0
        t.mutate(f"linear-conjugation-{p}", lambda g: det(minus(j, mm(mm(g, j, p), g, p), p)) % p != 0,
                 c, identity)
    return dict(fibre_traces=[z[-1] for z in tests], group_orders=counts, index=1152)


def determinant(matrix):
    a = [list(map(F, row)) for row in matrix]
    sign = 1
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return F(0)
        if j != i:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        sign *= a[i][i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(i+1, len(a)):
            a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i], strict=True)]
    return sign


def s6(t):
    circuits = 0
    for n in range(2, 9):
        for q in (2, 3, 5):
            coords = [q**j for j in range(n)]
            coords.append(-sum(coords))
            # D=t*d/dt. Divide each jet by its own coordinate.
            rows = []
            for order in range(n):
                last = -sum(j**order * q**j for j in range(n))
                rows.append([F(j**order) for j in range(n)]+[F(last, coords[-1])])
            cof = [(-1)**j*determinant([row[:j]+row[j+1:] for row in rows]) for j in range(n+1)]
            t.check(cof[0] != 0 and all(cof[j] == cof[0]*coords[j] for j in range(n+1)), "Cramer")
            t.check(all(dot(row, coords) == 0 for row in rows), "jets")
            t.mutate(f"lost-jet-{n}-{q}", lambda a: rank(a, 101) == n,
                     [[j**k for j in range(n)] for k in range(n)],
                     [[j**k for j in range(n)] for k in range(n-1)]+[[1]*n])
            circuits += 1
    counts = []
    for h in (2, 3, 4):
        roots = [math.prod(w) for k in range(5) for w in it.combinations((2, 3, 5, 7), k)]
        power = 4*(2*h)**4
        terms = [x**power for x in roots]
        sums = {sum(xs) for xs in it.combinations_with_replacement(terms, h)}
        t.check(len(sums) == math.comb(len(terms)+h-1, h), "multiset")
        counts.append(len(sums))
        t.mutate(f"small-exponent-{h}",
                 lambda e: sum(a**e for a in [2, 5]+[1]*(h-2)) != sum(a**e for a in [1, 6]+[1]*(h-2)),
                 power, 1)
        t.mutate(f"absorption-{h}", lambda e: 2*(2*h)**4*2 <= e, power, power-1)
    # Joint residue entropy can vanish on a high-dimensional prefix.
    prefix = [math.prod(w) for k in range(5) for w in it.combinations((211, 421, 631, 1051), k)]
    t.check(len(set(prefix)) == 16 and all(x % 210 == 1 for x in prefix), "constant joint data")
    for p in (2, 3, 5, 7):
        t.mutate(f"one-block-{p}", lambda w: len({x % p for x in w}) == 1, prefix, prefix+[p])
    # Homogeneous telescoping map and its inverse on the partial-sum chart.
    for k in range(1, 14):
        z = [F(i+3, i+1) for i in range(k)]
        values = [F(1)]
        for w in z:
            values.append(sum(values)*(w-1))
        values.append(-sum(values))
        t.check([sum(values[:j+2])/sum(values[:j+1]) for j in range(k)] == z, "inverse")
        t.mutate(f"end-sign-{k}", lambda v: sum(v) == 0, values, values[:-1]+[-values[-1]])
    for rows in range(3, 16):
        t.check((rows-1)*(rows-2)**2 <= rows**3, "tree poles")
    tup = (2, 12, -4, 25, -5, -30)
    t.check(sum(tup) == 0 and math.gcd(*tup) == 1 and
            all(sum(v) for r in range(1, 6) for v in it.combinations(tup, r)), "primitive")
    for j in range(len(tup)):
        t.mutate(f"telescope-{j}", lambda v: sum(v) == 0, tup, tup[:j]+(2*tup[j],)+tup[j+1:])
    # Exhaust all labelled selections from a small coprime pool. The
    # large-r probability bound is analytic. Here check the divisor budget.
    pool = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    for q in it.combinations(pool, 3):
        for c in it.product(range(-2, 3), repeat=3):
            if not all(c):
                continue
            x = math.prod(a**max(0, b) for a, b in zip(q, c))
            y = math.prod(a**max(0, -b) for a, b in zip(q, c))
            t.check(x != y and sum(u > max(q) and (x-y) % u == 0 for u in pool) <= 6,
                    "probe budget")
    small = [math.prod(v) for r in range(4) for v in it.combinations((2, 3, 5), r)]
    probes = [7*11, 13*17, 19*23]
    t.mutate("one-probe alias", lambda p: len({v % p for v in small}) == 8, probes[0], 7)
    boxes = [[v*math.prod(probes)//p for v in small] for p in probes]
    t.check(len({sum(v) for v in it.product(*boxes)}) == 512, "simultaneous separation")
    return dict(jet_matrices=circuits, powered_multisets=counts, residue_fibre=len(prefix))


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
    require(len(registry) == 106, "frozen count")
    first = root / "attacks/wave-20/astra63_w20_6subagent_closure_pusher_s1_s6.md"
    require(sha(first.read_bytes()) == "5f81a6535881dcf5eb1afa2bde37481465e0593a3eb3bfe01f0ac7b08b36e58d", "round one")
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
