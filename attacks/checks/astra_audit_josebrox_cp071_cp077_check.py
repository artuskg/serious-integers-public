#!/usr/bin/env python3
"""Independent, standard-library arithmetic audit of JoseBrox/Absolute-shtukas-reverse-engineering@92e672e.

Run without arguments for the independent arithmetic. Supply --source REPO and
--archive TAR to include the two provenance stages. Persist progress with
--checkpoint FILE, select a stage with --stage NAME and continue with --resume.
The checkpoint belongs to this verifier and its pinned inputs.
"""

import argparse
import hashlib
import itertools
import json
import math
import os
import signal
import subprocess
import tarfile
import tempfile
import time
from collections import Counter
from fractions import Fraction as F
from functools import cache
from pathlib import Path


P6 = (2, 3, 5, 7, 17, 43)
X = (F(96, 215), F(96, 215), F(215, 96), F(119, 215), F(119, 215), F(215, 96))
SMALL = (2, 3, 5, 7, 11, 13)
REPO_HEAD = '92e672e1e732db10de6f344844d8217245a28688'
ARCHIVE_SHA = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
INF = math.inf
C = math.comb


def vp(x, p):
    if not x:
        return INF
    if isinstance(x, F):
        return vp(x.numerator, p) - vp(x.denominator, p)
    if p == 2:
        return (x & -x).bit_length() - 1
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def residue(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


@cache
def factors(n):
    out = {}
    d = 2
    while d*d <= n:
        if n % d == 0:
            e = vp(n, d)
            out[d] = e
            n //= d**e
        d = 3 if d == 2 else d+2
    if n > 1:
        out[n] = 1
    return out


def ends(x, p):
    return (x, x**p, 1-(1-x)**p)


def cp071():
    counts = Counter()
    for p in SMALL:
        delta = lambda a: (a-a**p)//p
        for a, b in itertools.product(range(-12, 13), repeat=2):
            assert p*(delta(a+b)-delta(a)-delta(b)) == a**p+b**p-(a+b)**p
            assert delta(a*b) == a**p*delta(b)+b**p*delta(a)+p*delta(a)*delta(b)
            counts['fw'] += 1
        for e in range(1, 41):
            for r in range(2, e+1):
                if e % r:
                    continue
                n = e//r
                for s in range(1, r):
                    if r % s:
                        continue
                    d = r//s
                    zmap = d*p**(r-s)
                    assert (p**s*zmap, e//s) == (d*p**r, d*n)
                    kernel_image = {(zmap*z % p, w) for z in range(p) for w in range(p) if n*w % p == 0}
                    target_mod = math.gcd(e//s, p)
                    quotient_image = {d*b % target_mod for b in range(math.gcd(n, p))}
                    assert len(kernel_image) == (p if n % p == 0 else 1)
                    assert len(quotient_image) == (p if n % p == 0 and d % p else 1)
                    counts['transitions'] += 1
        for N in range(1, 6):
            M = p**N
            if M > 3000:
                break
            units = range(1, M, p)
            for n in range(1, 41):
                powers = Counter(pow(u, n, M) for u in units)
                v = vp(n, p)
                depth = min(N, 1+v+int(p == 2 and n % 2 == 0))
                assert set(powers) == set(range(1, M, p**depth))
                kernel = p**min(v, N-1) if p != 2 or n % 2 else 2**(int(N > 1)+min(v, max(0, N-2)))
                assert set(powers.values()) == {kernel}
                counts['powers'] += 1
            for r, s in itertools.product(range(1, 7), repeat=2):
                lhs, rhs = p**r % M, pow(p, p*s, M)
                assert any(lhs == u*rhs % M for u in units) == (min(r, N) == min(p*s, N))
                counts['charts'] += 1
        for u in range(1, p*p):
            if u % p:
                chi = delta(u)*pow(u, -p, p) % p
                for n in (1, p, 2*p):
                    for b in range(p):
                        z = (chi+n*b) % p
                        assert u*pow(1+p*b, n, p*p) % (p*p) == u**p*(1+p*z) % (p*p)
        assert delta(p) % p == 1 and delta(p*p) % p == 0
    assert [vp(x, p) % p for x, p in zip(X, P6)] == [1]*6
    assert list(counts.values()) == [3750, 1536, 960, 864]
    return dict(counts, atlas=6)


@cache
def shear(p, s):
    for k in range(1, 9):
        for j in range(1, k+1):
            entries = (vp(C(r, i), p)+i*s for r in range(j, k+1) for i in range(r-j+1, r+1))
            assert min(entries) == s+vp(j, p)
    return 36


def contact(x, p):
    e = vp(x, p)
    _, x0, x1 = ends(x, p)
    V = x1/(p*x)
    Z = x**(p-1)/p
    assert vp(x1, p) == e+1 and x1*Z == x0*V
    s = vp(V-1, p)
    expect = e-1 if p == 2 else (1+vp(1-x/p, 3) if (p, e) == (3, 1) else e)
    assert s == expect and vp(Z, p) == (p-1)*e-1
    return (e, vp(x0, p), vp(x1, p), vp(Z, p), s, residue((V-1)/p, p))


def crt_marks(b):
    R = b*(b+1)
    t = sum(R//q for q in factors(b+1))-sum(R//q for q in factors(b))
    assert all((t*pow(R//q, -1, q)-sign) % q == 0
               for n, sign in ((b, -1), (b+1, 1)) for q in factors(n))
    return t % R, R


def cp072():
    polys = contacts = shears = 0
    for p, d, k in itertools.product((2, 3, 5, 7), range(1, 7), range(5)):
        A = [k*p+1]+[((i+2)*(k+3)) % 9-4 for i in range(1, d)]
        for n in range(3):
            q, D = p**n, d*p**n
            # pi E'(pi) reduced by the monic relation. Distinct basis
            # exponents modulo D make the least term exact.
            terms = [p*(i*q-D)*c for i, c in enumerate(A)]
            vg = min(D*vp(a, p)+q*i for i, a in enumerate(terms))
            vh = min(D*vp((D-i*q)*a, p)+q*i for i, a in enumerate(A))
            if n == 0:
                first = vg
            assert vg == D+vh == q*first+n*D
            for e in range(1, 11):
                for marks in ((e,), (e, p*e, e+1)):
                    common = math.gcd(p, *marks)
                    assert vh+D*vp(common, p)+D*vp(p//common, p) == vg
            polys += 1
    for p in SMALL:
        for e, u, den in itertools.product(range(1, 8), range(-9, 10), range(1, 12)):
            if (p, e) == (2, 1) or u*den % p == 0 or math.gcd(u*p, den) != 1:
                continue
            row = contact(F(p**e*u, den), p)
            contacts += 1
            if p != 2 and row[4] != INF:
                shears += shear(p, row[4])
    atlas = [contact(x, p) for x, p in zip(X, P6)]
    for idx, p in enumerate(P6):
        if p != 2:
            shears += shear(p, atlas[idx][4])
    assert [r[-2:] for r in atlas] == [(4, 0), (2, 0), (1, 4), (1, 1), (1, 15), (1, 11)]
    examples = []
    for bound in (3, 5, 7, 11, 13, 17, 19, 23, 29):
        prod = math.prod(q for q in range(3, bound+1) if factors(q) == {q: 1})
        initial = 1+(1 if prod % 4 == 1 else 3)*prod
        for j in range(100):
            b = initial+4*prod*j
            if all(e == 1 for e in (*factors(b).values(), *factors(b+1).values())):
                assert b % 4 == 2 and all(q == 2 or q > bound for q in (*factors(b), *factors(b+1)))
                crt_marks(b)
                examples.append(b)
                break
    assert (polys, contacts+6, shears, len(examples)) == (360, 3892, 129672, 9)
    return dict(polys=polys, marked=10*polys, contacts=contacts+6, shear=shears, crt=examples)


def cp073():
    gauges = transitions = contractions = budgets = rough = 0
    for p, d, r in itertools.product((2, 3, 5, 7), range(1, 5), range(1, 6)):
        D = d*r
        for a, b in itertools.product(range(-2, 3), repeat=2):
            # Log derivative of T^r(1+aT^r) divided by that of T(1+bT).
            # Clear unit denominators. Check both product derivatives as polynomials.
            def ring(terms):
                vec = [0]*D
                for i, c in terms:
                    vec[i % D] += c*p**(i//D)
                return tuple(x % (p**4) for x in vec)
            ur = [(r, 1), (2*r, a)]
            assert ring([(i, (i*c)) for i, c in ur]) == ring([(r, r), (2*r, 2*r*a)])
            # Cross-multiply the composite transition by its unit denominator.
            # This is the logarithmic derivative of S(1+aS), S=T^r,
            # expressed in the generator dlog(T(1+bT)).
            num = [(0,r),(r,2*a*r),(1,b*r),(r+1,2*a*b*r)]
            den = [(0,1),(r,a),(1,2*b),(r+1,2*a*b)]
            def product(left,right):
                return [(i+j,v*w) for i,v in left for j,w in right]
            assert ring(den)[0] % p and ring([(0,1),(1,b)])[0] % p
            lhs = product(product(num,[(0,1),(1,2*b)]),[(0,1),(r,a)])
            rhs = product(product(den,[(0,r),(r,2*a*r)]),[(0,1),(1,b)])
            assert ring(lhs) == ring(rhs)
            gauges += 1
    for p in (2, 3, 5, 7):
        for a in range(1, 6):
            for b, m, unit in itertools.product(range(a, 7), range(1, a+1), (1, p+1, 2*p+1)):
                j = p**(b-a)*unit
                for x in (0, 1, p**m-1, p**m//2):
                    y = x*p**(a-m)
                    assert (j*y % p**b)//p**(b-m) == x*unit % p**m
                    assert j*y % p**(b-1) == j*(y % p**(a-1)) % p**(b-1)
                    transitions += 1
        for n, e in itertools.product(range(1, 6), range(21)):
            assert F(e, p).denominator == (p if e % p else 1)
            assert p*(e*p**(n-1)) % p**(n+1) == e*p**n % p**(n+1)
    for p, n in itertools.product((2, 3, 5, 7, 11), range(1, 4)):
        q = p**(n-1)
        D = (p-1)*q
        coeff = [0]*(D+1)
        for j in range(0, D+1, q):
            c = 1
            for i in range(j+1):
                coeff[i] += c
                c = c*(j-i)//(i+1)
        assert coeff[-1] == 1 and coeff[0] == p and all(c % p == 0 for c in coeff[:-1])
        assert min(D*vp((i-D)*c, p)+i for i, c in enumerate(coeff[:-1])) == n*D-q+1
    def insert(w, i):
        return w[:i]+(0,)+w[i:]
    for n in range(1, 8):
        for i, v in itertools.product(range(n), itertools.product(range(3), repeat=n-1)):
            w = v[:i]+(3,)+v[i:]
            result = Counter()
            for k in range(n+1):
                word = insert(w, k)
                if word[0] == 0:
                    result[word[1:]] += (-1)**k
            if w[0] == 0:
                for k in range(n):
                    result[insert(w[1:], k)] += (-1)**k
            assert {v: c for v, c in result.items() if c} == {w: 1}
            contractions += 1
    for b in range(2, 5001, 4):
        fs = factors(b) | factors(b+1)
        if max(fs.values()) != 1:
            continue
        t, R = crt_marks(b)
        theoretical, attainable = [], []
        for q in range(1, 46):
            if math.gcd(q, R) != 1:
                continue
            z = (q*t+R//2) % R-R//2
            g = math.gcd(z, q)
            cost = max(q*R, (b+1)*abs(z))
            theoretical.append(cost)
            attainable.append(cost//g)
            budgets += 1
        assert min(theoretical) == min(attainable)
        if min(x for x in fs if x % 2) >= 11 and rough < 12:
            rough += 1
    assert (gauges, transitions, contractions, budgets, rough) == (2000, 2400, 7108, 12664, 12)
    return dict(gauges=gauges, torsion=transitions, cyclotomic=15, marks=420, cech=contractions, budgets=budgets, rough=rough)


@cache
def inverse_nome_coefficients(n):
    # Lagrange inversion: [s^j]t(s) = [t^(j-1)]f(t)^(-8j)/j,
    # s=x/16. Compute powers by their logarithmic derivative and integer recurrence.
    log_der = [0]*n
    for d in range(1, n):
        for k in range(1, (n-1)//d+1):
            log_der[d*k] += (-1)**(d+k+1)*d
    ans = []
    for j in range(1, n+1):
        series = [1]
        for i in range(1, j):
            num = -8*j*sum(log_der[h]*series[i-h] for h in range(1, i+1))
            assert num % i == 0
            series.append(num//i)
        assert series[-1] % j == 0
        ans.append(series[-1]//j)
    assert ans[:3] == [1, 8, 84]
    return tuple(ans)


def nome(x, p, digits):
    """Return depth, unit and dlog(t)/dlog(x), evaluated from independent series."""
    s = x/16
    d, N = vp(s, p), p**digits
    assert d > 0
    u = residue(s/p**d, N)
    z = p**d*u % N
    coeff = inverse_nome_coefficients(66)[:1+(digits-1)//d]
    phi = der = 0
    for i in range(len(coeff), 0, -1):
        phi = (phi*z+coeff[i-1]) % N
        der = (der*z+i*coeff[i-1]) % N
    unit = u*phi % N
    return d, unit, der*pow(phi, -1, N) % N


def plog(u, p, digits):
    """Use a large p-power to linearize the principal logarithm, with guard digits."""
    s = 4 if p == 2 else p
    k = digits
    high = p**(digits+k)*s
    power = (p-1)*p**k
    val = pow(u, power, high)-1
    assert val % (p**k*s) == 0
    return (val//(p**k*s))*pow(p-1, -1, p**digits) % p**digits


def period_data(x, p, digits):
    # Extra digits ensure that division of log by p or 4 is certified.
    N = p**digits
    roots = [nome(z, p, digits+2) for z in ends(x, p)]
    ds, us, inverse_der = zip(*roots)
    logs = [plog(u, p, digits) for u in us]
    r = [(ds[(j+1)%3]*logs[(j+2)%3]-ds[(j+2)%3]*logs[(j+1)%3]) % N for j in range(3)]
    c1 = residue(p*x*(1-x)**(p-1)/(1-(1-x)**p), N)
    c = [d*a % N for d, a in zip(inverse_der, (1, p, c1))]
    assert all(sum(a*b for a, b in zip(r, row)) % N == 0 for row in (ds, logs))
    return ds, us, r, c


MINORS = ((14,7,4), (55,21,22), (286,502,477), (1727,2169,1149),
          (47802,24708,16644), (2098716,1195682,593887))
MISMATCH = ((1,0,0), (1,0,3), (3,0,0), (0,0,1), (0,0,0), (0,0,0))


def cp074():
    data = [period_data(x, p, 16) for x, p in zip(X, P6)]
    units = [math.prod(p**row[0][j] for p, row in zip(P6, data)) for j in range(3)]
    assert (units[0], units[2]) == (153510, 23565320100)
    for p, (ds, us, r, _), minors, errors in zip(P6, data, MINORS, MISMATCH):
        assert tuple(a % p**4 for a in r) == minors
        assert tuple(vp(plog(u, p, 16)-plog(t//p**d, p, 16), p) for u, t, d in zip(us, units, ds)) == errors
        orders = [vp(a, p) for a in r]
        assert min(orders) == 0 and math.gcd(*ds) == 1
        orders.remove(0)
        a, b = sorted(orders)
        for j in range(2, 65):
            g = math.gcd(*(C(j, i)*p**(a*i+b*(j-i)) for i in range(1, j)))
            assert vp(g, p) == a*j+(b-a+vp(j, p) if b>a else int(j == p**vp(j, p)))
    words = graded = pairs = aux = disjoint = 0
    for n, q in itertools.product(range(1, 13), range(1, 5)):
        indices = [sum(w) for w in itertools.product(range(n), repeat=q)]
        assert 2*sum(indices) == q*(n-1)*len(indices) and max(indices) == q*(n-1)
        words += len(indices)
    for n in range(1, 49):
        for a, j in itertools.product(range(n), repeat=2):
            i, d = (a+j) % n, (-a) % n
            carry, rem = divmod(n-i+j-d, n)
            assert rem == 0 and carry >= 0 and i+n*carry+d == n+j
            j1 = (j+1) % n
            wrap = (n-(a+j1) % n+j1-d)//n
            assert wrap+int(j == n-1) == carry+int(i == n-1)
            assert (n-j+(j+d) % n-d)//n+(j+d)//n == 1
            graded += 1
        for a, scale in itertools.product(range(n), range(1, 6)):
            assert (-a*scale) % (n*scale) == scale*((-a) % n)
        for p in (2, 3, 5, 7):
            base_diff = n-1+n*vp(n, p)
            # Map from O/(z^N) to O/(z): multiplication by N.
            image = int(n % p != 0)
            assert n-image-(1-image) == base_diff-n*vp(n, p)
    for c in range(3, 81):
        for a in range(1, c):
            b = c-a
            if math.gcd(a, b) != 1:
                continue
            f = [factors(n) for n in (a, b, c)]
            primes = sorted(set().union(*f))
            vx = [(f[0].get(q, 0)-f[2].get(q, 0))*q for q in primes]
            vy = [(f[1].get(q, 0)-f[2].get(q, 0))*q for q in primes]
            r = [a*x+b*y for x, y in zip(vx, vy)]
            content = math.gcd(*r)
            original = [z//q for z,q in zip(r,primes)]
            primitive_content = math.gcd(*original)
            gamma = math.gcd(*(vx[i]*vy[j]-vx[j]*vy[i] for i, j in itertools.combinations(range(len(primes)), 2)))
            s = [math.gcd(*(q*e for q, e in h.items())) for h in f]
            assert gamma == math.gcd(s[0]*s[1], s[1]*s[2], s[0]*s[2]) and gamma % content == 0
            for h,k in itertools.combinations(f,2):
                if h and k:
                    bound = math.gcd(*h.values())*math.gcd(*k.values())
                    assert bound % content == bound % primitive_content == 0
            # The order of the valuation vector modulo ell^m is the lcm of
            # its coordinate orders, both before and after primitive saturation.
            for ell,level in ((2,3),(3,2),(5,2)):
                modulus = ell**level
                orders = [modulus//math.gcd(z,modulus) for z in original]
                assert math.lcm(*orders) == ell**max(0,level-vp(primitive_content,ell))
                assert math.lcm(*(modulus//math.gcd(z//primitive_content,modulus) for z in original)) == modulus
            for h, (v, w) in zip(f, ((c,b), (c,a), (a,-b))):
                previous = []
                for p in h:
                    if p == 2:
                        continue
                    phi = (v**p-w**p)//(v-w)
                    assert vp(phi, p) == 1 and math.gcd(phi, a*b*c) == p
                    other = phi//p
                    assert other > 1 or (c, p) == (3, 3)
                    assert all(math.gcd(z, other) == 1 for z in previous)
                    disjoint += len(previous)
                    previous.append(other)
                    aux += 1
            pairs += 1
    assert (words, graded, pairs, aux, disjoint) == (67522,38024,1964,6472,1152)
    return dict(minors=MINORS, log_mismatch=MISMATCH, tensor_words=words, graded=graded, triples=pairs, auxiliary=aux)


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mm(A, B, M):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) % M for col in cols] for row in A]


def diagonal(A, bits, left=False, right=False):
    """Smith reduction over a finite chain ring, optionally retaining basis changes."""
    height, width = len(A), len(A[0])
    M = 1 << bits
    mask = M-1
    A = [[x & mask for x in row] for row in A]
    L, R = eye(height) if left else None, eye(width) if right else None
    exps = []
    for k in range(min(height, width)):
        candidates = ((x & -x, i, j) for i in range(k, height)
                      for j in range(k, width) if (x := A[i][j]))
        item = min(candidates, default=None)
        if item is None:
            break
        scale, i, j = item
        for T in (A, L):
            if T is not None:
                T[k], T[i] = T[i], T[k]
        for T in (A, R):
            if T is not None:
                for row in T:
                    row[k], row[j] = row[j], row[k]
        unit = pow(A[k][k]//scale, -1, M)
        for T in (A, L):
            if T is not None:
                T[k] = [(unit*x) & mask for x in T[k]]
        for i in range(k+1, height):
            q = A[i][k]//scale
            if q:
                for T in (A, L):
                    if T is not None:
                        T[i] = [(x-q*y) & mask for x, y in zip(T[i], T[k])]
        for j in range(k+1, width):
            q = A[k][j]//scale
            if q and R is not None:
                for row in R:
                    row[j] = (row[j]-q*row[k]) & mask
            A[k][j] = 0
        exps.append(scale.bit_length()-1)
    return exps, L, R


def monomials(k):
    return [(k-i-j-l, i, j, l) for i in range(k+1) for j in range(k-i+1) for l in range(k-i-j+1)]


def jet_matrix(p, m, k):
    basis = [b for b in monomials(k) if sum(b[2:]) <= 1]
    # Multiply the three linear forms as polynomials, discarding the square
    # of the two-variable relation ideal at each step.
    cols = []
    for top in ((0,1,0,0), (0,p,1,0), (m-1,2,0,1)):
        poly = {(0,0,0,0): 1}
        for j in range(k+1):
            if j or not cols:
                cols.append([m**(k-j)*poly.get((v[0]-(k-j), *v[1:]), 0) for v in basis])
            nxt = Counter()
            for ex, a in poly.items():
                for i, b in enumerate(top):
                    if b and not (i >= 2 and sum(ex[2:])):
                        idx = list(ex)
                        idx[i] += 1
                        nxt[tuple(idx)] += a*b
            poly = nxt
    return list(zip(*cols))


def cp075():
    lengths = []
    off_smith = []
    for p, x, row in zip(P6, X, MINORS):
        orders = [vp(a, p) for a in row]
        orders.remove(0)
        a, b = sorted(orders)
        def exponent(j, L):
            entries = [C(j,i)*p**(i*a+(j-i)*b) for i in range(1,j)]
            for l in range(1, min(j,L)+1):
                entries.extend(C(j,l)*C(j-l,i)*p**(a*i+b*(j-l-i)) for i in range(j-l+1))
            return vp(math.gcd(*entries), p)
        lengths.append([sum(exponent(j,L) for j in (2,3,4)) for L in range(5)])
        if p != 2:
            ds, us, _, _ = period_data(x, p, 16)
            residues = [((u*pow(us[0], -d, p))**2) % p for d, u in zip(ds[1:], us[1:])]
            assert residues == [1, {3:1, 5:4, 7:1, 17:16, 43:35}[p]]
            w = pow(residues[1], (p-1) >> vp(p-1, 2), p)
            m = 1 if w == 1 else 2
            assert w*w % p == 1
            for k in range(1, 9):
                piv, _, _ = diagonal(jet_matrix(p, m, k), 48)
                assert len(piv) == 3*k+1
                assert sum(piv) == vp(m,2)*(k+3*k*(k-1)//2)+2*vp(math.factorial(k),2)+k*(k-1)//2
                if k == 4:
                    expected = [0]*8+[1,2,2,2,5] if m == 1 else [0,0,1,1,1,2,2,3,3,3,4,5,9]
                    assert piv == expected
                    off_smith.append(piv)
    assert lengths == [[15,9,4,3,0],[4,1,1,0,0]]+[[0]*5]*4
    trials = 0
    for p, a in itertools.product((2,3,5,7), range(4)):
        for b, j in itertools.product(range(a,5), range(2,21)):
            value = min(vp(C(j,i),p)+i*a+(j-i)*b for i in range(1,j))
            expected = value
            for L in range(1,j+1):
                value = min(value, *(vp(C(j,L)*C(j-L,i),p)+a*i+b*(j-L-i) for i in range(j-L+1)))
                expected = min(expected, vp(C(j,L),p)+(j-L)*a)
                assert expected == value
                trials += 1
            assert value == 0
    for p, e, n in itertools.product((2,3,5,7,11), factors_of_48(), range(1,33)):
        delta = e-1+e*vp(e,p)
        assert F(n*delta+n-1,n*e) == F(delta+1,e)-F(1,n*e)
        assert F(delta+1,e) <= 1+vp(48,p)
    assert trials == 11704
    return dict(jets=lengths, off_smith=off_smith, jet_trials=trials)


def factors_of_48():
    return [e for e in range(1,49) if 48 % e == 0]


def cp076():
    variations = 0
    kappas = []
    for p, x in zip(P6, X):
        N = p**32
        ds, us, r, c = period_data(x, p, 32)
        k = sum(a*b for a,b in zip(r,c)) % N
        v = vp(k,p)
        assert v == (4 if p == 2 else 0)
        if p == 2:
            assert ([a % 256 for a in r], [a % 256 for a in c], k % 256) == ([142,215,52], [113,2,209], 208)
        else:
            assert (r[2]+k) % p == 0
        kappas.append(k % p**8)
        for j, a in itertools.product(range(v+1, v+4), (1,-1,2,-3,5)):
            if a % p == 0:
                continue
            z = a*p**j
            ts = [nome(t,p,32) for t in ends(x*(1+z),p)]
            assert list(ds) == [t[0] for t in ts]
            ratio = math.prod(pow(t[1]*pow(u,-1,N) % N,e,N) for t,u,e in zip(ts,us,r)) % N
            assert vp(ratio-1,p) == j+v and vp((ratio**2-1) % N,p) == j+v+vp(2,p)
            assert (ratio-1-z*k) % p**(2*j) == 0
            variations += 1
    count = 0
    for p, n in itertools.product((2,3,5), range(1,4)):
        M = p**n
        for a, b in itertools.product(range(M),repeat=2):
            assert math.gcd(a,b,M) == p**min(vp(a,p),vp(b,p),n)
            count += 1
    for r, m in itertools.product(range(1,17),range(1,21)):
        # Generic twists with vanishing invariants; the alternating formula
        # survives nonzero invariants by the local Euler characteristic.
        H = [m,2*m]+[m*C(r,j) for j in range(1,r+1)]+[0]
        assert sum((-1)**i*x for i,x in enumerate(H)) == 0
        if r == 2:
            assert H == [m,2*m,2*m,m,0]
    # Compute the individual two-torus lengths directly from cyclotomic
    # invariants on Z/p^m(-j), local duality and the local Euler characteristic.
    for p,m in itertools.product((2,3,5,7),range(1,5)):
        modulus = p**m
        units = [u for u in range(1,modulus) if u%p]
        def invariant_length(twist):
            differences = [pow(u,twist,modulus)-1 for u in units]
            return vp(math.gcd(modulus,*differences),p)
        total = [0]*5
        for j in range(3):
            h0,h2 = invariant_length(-j),invariant_length(1+j)
            for i,length in enumerate((h0,m+h0+h2,h2)):
                total[j+i] += C(2,j)*length
        assert sum((-1)**i*v for i,v in enumerate(total)) == 0
        if p > 4:
            assert total == [m,2*m,2*m,m,0]
        if m == 1 and p in (2,3):
            assert total == {2:[1,5,8,5,1],3:[1,2,5,4,0]}[p]
    for k, L, want in ((4,1,[2,4,6]),(4,4,[3,7,12])):
        assert [sum(1 for v in monomials(j) if v[0] == 0 and v[-1] <= L)-3 for j in range(2,k+1)] == want
    assert (variations,count) == (81,17178)
    return dict(kappa=kappas, variations=variations, ideals=count, euler=320, finite_signed=[-9,0], free=[12,22])


def dual4(g,M):
    (a,b),(c,d) = g
    z = pow(a*d-b*c,-1,M)
    a,b,c,d = (v*z % M for v in (d,-b,-c,a))
    rows = []
    for j in range(5):
        coefficients = [0]*5
        for i,l in itertools.product(range(5-j),range(j+1)):
            coefficients[i+l] += C(4-j,i)*C(j,l)*a**(4-j-i)*c**i*b**(j-l)*d**l
        rows.append([v % M for v in coefficients])
    return rows


def character_frame(p, sw, M):
    if not p:
        g = [[M-1,0],[0,1]]
        return [g], [[(int(i == j)+z) % M for j,z in enumerate(row)] for i,row in enumerate(dual4(g,M))]
    B = [[0,sw],[1,0]] if p == 3 else ([[0,sw],[1,-sw]] if p in (5,43) else [[1,0],[0,sw]])
    (a,b),(c,d) = B
    det = pow(a*d-b*c,-1,M)
    inv = [[d*det,-b*det],[-c*det,a*det]]
    gs = []
    for raw in ([[p,0],[0,1]], [[1,2],[0,1]]):
        g = mm(mm(inv,raw,M),B,M)
        if g[1][1] % 4 == 3:
            g = [[-v % M for v in row] for row in g]
        gs.append(g)
    D,E = [dual4(g,M) for g in gs]
    P,S = eye(5), [[0]*5 for _ in range(5)]
    for _ in range(p):
        S = [[(a+b) % M for a,b in zip(r,s)] for r,s in zip(S,P)]
        P = mm(P,E,M)
    return gs, [[int(i == j)-z for j,z in enumerate(P[i])]+[a-b for a,b in zip(D[i],S[i])] for i in range(5)]


def bits(g):
    return (g[0][1]//2 % 2, (g[0][1]//4+(g[1][1]-1)//4) % 2)


SQUARES = (-1,2,3,5,7,17,43)


def local_character(u,p):
    if not p:
        return (int(u < 0),)
    v = vp(u,p)
    t = X[P6.index(p)]/(16*p)
    sign = pow((u//p**v)*residue(t,p)**v % p,(p-1)//2,p)
    return int(sign == p-1), v % 2


def hilbert(a,b):
    i,j = vp(a,2),vp(b,2)
    u,v = a//2**i,b//2**j
    return (((u-1)//2)*((v-1)//2)+i*((v*v-1)//8)+j*((u*u-1)//8)) % 2


def global_functional(mask,p):
    result = 0
    for j in range(8 if p else 4):
        if mask & (1 << j):
            for i,u in enumerate(SQUARES):
                result ^= local_character(u,p)[j//4] << (7*(j%4)+i)
    return result


def gf_reduce(value, basis):
    for i in sorted(basis,reverse=True):
        if value & (1 << i):
            value ^= basis[i]
    return value


def character_tests():
    group = list(itertools.product(range(1,8,2),range(0,8,2),range(0,8,2),(1,5)))
    for a,b,c,d in group:
        for e,f,g,h in group:
            corr = lambda b,d: b//4+(d-1)//4
            defect = corr((a*f+b*h)%8,(c*f+d*h)%8)-corr(b,d)-corr(f,h)
            assert (defect-(a-1+c+b)//2*(f//2)) % 2 == 0
    sizes = {n:[] for n in (6,7,80)}
    constraints = {n:{} for n in sizes}
    pivmax = []
    selected = [(0x76,0),(0x8c,1),(0x8a,0),(0x0a,0),(0x77,0),(0x02,0)]
    total = 0
    for p,(cert,constant) in zip((*P6[1:],0),selected):
        feasible = {n:set() for n in sizes}
        max_piv = 0
        for sw in ((1,3) if p else (1,)):
            gs,A = character_frame(p,sw,1 << 80)
            if not p:
                A = [r for r in A if any(r)]
            rows = len(A)
            mods = []
            patterns = []
            for j,g in enumerate(gs):
                chi,adj = bits(g)
                if p:
                    assert chi == local_character(25585,p)[j]
                for vec,modulus,start,bit,step in [
                    *((v,2,int(i == 3)*chi,None,0) for i,v in enumerate(eye(5))),
                    ([1,0,0,0,0],16,0,0,8),([0,0,0,0,1],16,4*chi,1,8),
                    ([0,1,0,0,0],4,0,2,2),([1,4,6,4,1],16,8*adj,3,8)]:
                    A.append([0]*(5*j)+vec+[0]*(5*(len(gs)-1-j)))
                    mods.append(modulus)
                    patterns.append((start, 4*j+bit if bit is not None else None, step))
            A = [row+[v*int(i == rows+j) for j,v in enumerate(mods)] for i,row in enumerate(A)]
            exps,L,_ = diagonal(A,80,left=True)
            assert len(exps) == len(A)
            max_piv = max(max_piv,max(exps))
            for mask in range(1 << (4*len(gs))):
                rhs = [0]*rows+[a+(s*((mask >> j)&1) if j is not None else 0) for a,j,s in patterns]
                values = [vp(sum(a*b for a,b in zip(row,rhs)),2) for row in L]
                for n in sizes:
                    if all(v >= min(e,n) for v,e in zip(values,exps)):
                        feasible[n].add(mask)
                total += 1
        pivmax.append(max_piv)
        ambient = 256 if p else 16
        for n,S in feasible.items():
            sizes[n].append(len(S))
            assert all((x & cert).bit_count() % 2 == constant for x in S)
            affine = 0
            for mask in range(1,ambient):
                values = {(v & mask).bit_count() % 2 for v in S}
                if len(values) == 1:
                    affine += 1
                    row = global_functional(mask,p) | (values.pop() << 28)
                    row = gf_reduce(row,constraints[n])
                    pivot = (row % (1 << 28)).bit_length()-1
                    if pivot == -1:
                        assert row == 0
                    else:
                        constraints[n][pivot] = row
            assert (1+affine)*len(S) == ambient
    assert sizes[6] == sizes[7] == [16,16,32,32,16,4] and sizes[80] == [16,16,32,16,16,4]
    assert pivmax == [5,6,5,8,5,5] and total == 2576
    h = sum(hilbert(u,a) << (7*j+i) for j,a in enumerate((-10,1,10,-5)) for i,u in enumerate(SQUARES))
    d = sum(hilbert(u,2) << (7+i) for i,u in enumerate(SQUARES))
    assert (h,d) == (0xaf3801b,0x2600)
    for basis in constraints.values():
        assert len(basis) == 20 and gf_reduce(h,basis) == 1 << 28 and gf_reduce(d,basis) % (1 << 28)
    return dict(sizes=sizes,pivots=pivmax,patterns=total,defects=len(group)**2,rank=20,first=0,second=[0,1])


# Published AP148 witnesses, treated as input. Each sparse vector must give the
# prescribed coefficients and augmented constant in the independently formed system.
CERTS = (
    (3,0x76,0,[(0,30),(1,40),(3,6),(8,1)],[(0,30),(1,48),(2,40),(3,30),(4,60),(10,63),(12,1),(14,1)]),
    (5,0x8c,1,[(0,25),(1,58),(2,52),(3,46),(4,21),(10,62),(16,1),(18,1)],
     [(0,57),(1,46),(2,52),(3,42),(4,9),(10,50),(14,1),(18,1),(19,2)]),
    (7,0x8a,0,[(0,8),(1,18),(2,48),(3,28),(4,10),(12,1)],[(0,12),(1,10),(2,8),(3,28),(4,10),(11,1),(14,1),(16,1)]),
    (17,0x0a,0,[(1,50),(2,40),(3,12),(4,2),(11,1),(18,4),(19,4)],[(1,22),(3,20),(4,6),(11,1),(18,4),(19,4)]),
    (43,0x77,0,[(0,14),(1,62),(2,50),(3,54),(4,40),(6,1),(10,3),(14,1),(16,1)],
     [(0,14),(1,10),(2,2),(3,2),(4,40),(10,3),(16,1)]),
    (0,0x02,0,[(4,2)],None))


def sparse_certificates():
    count = mask = const = 0
    for p,sel,bit,first,other in CERTS:
        mask ^= global_functional(sel,p)
        const ^= bit
        for sw,weights in ((1,first),(3,other)):
            if weights is None:
                continue
            gs,A = character_frame(p,sw,64)
            n = 5*len(gs)
            rhs = [0]*5
            want = [0]*n
            bias = 8*bit
            for j,g in enumerate(gs):
                chi,adj = bits(g)
                for vec,m,b in [*((row,2,chi*int(h==3)) for h,row in enumerate(eye(5))),
                        (eye(5)[0],8,0),(eye(5)[4],8,4*chi),([1,4,6,4,1],8,0)]:
                    A.append([0]*(5*j)+[x*(64//m) for x in vec]+[0]*(n-5*j-5))
                    rhs.append(b*(64//m))
                for h,row in enumerate((eye(5)[0],eye(5)[4],[0,4,0,0,0],[1,4,6,4,1])):
                    if (sel >> (4*j+h)) & 1:
                        for t,x in enumerate(row):
                            want[5*j+t] += 4*x
                        bias += 4*chi*int(h==1)+8*adj*int(h==3)
            for j in range(n):
                assert (sum(a*A[i][j] for i,a in weights)-want[j]) % 64 == 0
            assert (sum(a*rhs[i] for i,a in weights)-4*bias) % 64 == 0
            count += 1
    assert (count,mask,const) == (11,0xaf3801b,1)
    # Four independently chosen Frobenius functionals and pure-power identities.
    torsion = 0
    for a,b,c,d in itertools.product(range(1,16,2),range(0,16,2),range(0,16,2),range(1,16,4)):
        l,m,s = c//2%2,b//2%2,(a-1)//2%2
        fourth = lambda x,y: [C(4,j)*x**(4-j)*y**j % 16 for j in range(5)]
        assert fourth(a,c) == [1,8*l,8*l,0,0] and fourth(b,d) == [0,0,8*m,8*m,1]
        shift = 8*(s^l^m)
        assert fourth(a+b,c+d) == [1,(4+shift)%16,6,(4+shift)%16,1]
        odd = [((C(3,j)*a**(3-j)*c**j*b if j<=3 else 0)+
                (C(3,j-1)*a**(4-j)*c**(j-1)*d if j else 0))%4 for j in range(5)]
        assert odd == [2*m,1+2*s,2*l,0,0]
        D = dual4([[a,b],[c,d]],16)
        for k in (3,4):
            assert [(D[j][k]-int(j==k))%4 for j in range(5)] == [0,0,0,2*(s if k==3 else l),0]
            base = [1,4,6,4,1]
            digits = [D[0][k]%16,D[4][k]-int(k==4),(sum(base[j]*D[j][k] for j in range(5))-base[k])%16]
            assert digits == ([0,8*m,shift] if k==3 else [0,0,0])
        torsion += 1
    for v,p in zip((-10,-5,10,2),(1667,1171,1997,137)):
        assert factors(p) == {p:1}
        assert [hilbert(a,v) for a in SQUARES] == [int(pow(a,(p-1)//2,p) != 1) for a in SQUARES]
        roots = [t for t in range(p) if (215*t*t-119)%p == 0]
        assert len(roots)==2
        if p==1171:
            assert roots == [402,769] and all(pow(t*(1+t),(p-1)//2,p)==1 for t in roots)
    assert (-714)*(-1)*1290*25585 == 153510**2 and hilbert(2,-5)==1
    assert not any(hilbert(a,b) for a,b in ((10,-10),(-1,10),(10,10),(-10,-5),(25585,2)))
    assert [t for t in range(1,32,4) if (215*t*t-119)%32==0] == [1,17]
    for a,b,c,d in itertools.product(range(1,16,2),range(16),range(16),range(16)):
        det = a*d-2*b*c
        assert vp(math.gcd(32*b,32*d,32*det),2) == 5+min(vp(b,2),vp(d,2))
        assert vp(math.gcd(256*b,64*d,512*det),2) == min(8+vp(b,2),6+vp(d,2))
    assert torsion == 2048
    return dict(sparse=count,mask=hex(mask),constant=const,quartic_matrices=torsion,minor_cases=32768)


def cp077_moments():
    orders, leading = [], []
    b4, r4 = F(-4,189), F(-31,32)
    u4 = 16/(24*b4*(1-r4))
    assert u4 == -16
    for p,x in zip(P6,X):
        M = p**64
        ds,us,r,c = period_data(x,p,64)
        row, digits = [], []
        for d,u,v in zip(ds,us,c):
            t = p**d*u % M
            series = rows = 0
            for n in range(1, 1+63//d, 2):
                T = pow(t,n,M)
                series += sum(i**5 for i in range(1,n+1) if n % i == 0)*T
                rows += n**5*T*pow(1-T*T,-1,M)
            assert (series-rows) % M == 0
            differential = int(u4)*series*v % M
            order = vp(differential,p)
            row.append(order)
            digits.append(differential//p**order % p)
        assert row == ([5,11,6] if p == 2 else [1,p+1,2])
        orders.append(row)
        leading.append(digits)
        kappa = 2*sum(a*b for a,b in zip(r,c))
        for n in range(1,10):
            assert p**n//math.gcd(kappa,p**n) == p**max(n-vp(kappa,p),0)
    norms = valuations = ramified = 0
    for M,w in itertools.product(range(2,25),(-5,-2,0,2,7)):
        # Characteristic polynomial of multiplication by Z is X^M-w.
        # Multiply by the geometric series in the free algebra, on every basis vector.
        trace_numerator = 0
        matrix = eye(M)
        for j in range(M):
            matrix[(j+1)%M][j] -= w if j+1==M else 1
            before = [w**((i+j)//M) for i in range(M)]
            vector = [0]*M
            for i,b in enumerate(before):
                vector[(i+j)%M] += b
                vector[(i+j+1)%M] -= b*(w if (i+j)%M == M-1 else 1)
                if (i+j+1)%M == j:
                    trace_numerator += b*(w if (i+j)%M == M-1 else 1)
            assert vector == [(1-w)*int(i==j) for i in range(M)]
        # Successive unit pivots in the companion matrix give det(1-Z).
        for h in range(M-1):
            assert matrix[h][h] == 1
            for i in range(h+1,M):
                if matrix[i][h]:
                    mult = matrix[i][h]
                    matrix[i] = [a-mult*b for a,b in zip(matrix[i],matrix[h])]
        assert matrix[-1][-1] == 1-w and trace_numerator == M*w
        norms += 1
    for p,mu,lam,gamma in itertools.product((2,3,5),range(1,7),range(1,9),range(8)):
        den, Z = p**mu, p**lam
        def lifts(h):
            a = F(p**(gamma+h),den)
            b = -Z*a/((1-Z)*den)
            return min(vp(a,p),vp(b,p)) >= 0
        least = next(h for h in range(2*mu+1) if lifts(h))
        assert least == max(0,mu-gamma,2*mu-gamma-lam)
        assert math.gcd(den,Z) == p**min(mu,lam) and vp(den**2,p)-min(mu,lam) == max(mu,2*mu-lam)
        valuations += 1
    # Genuine fractional root valuations and p-integral tangent rescaling.
    for p,n,l,d,v in itertools.product((2,3,5),range(1,6),(1,2,3),range(1,5),(F(0),F(1,2),F(5,4))):
        gamma, lam = vp(l,p)+v, F(l*d,p**n)
        least = max(0,math.ceil(n-gamma),math.ceil(2*n-gamma-lam))
        def feasible(h):
            return gamma+h-n >= 0 and gamma+h-2*n+lam >= 0
        assert feasible(least) and (least == 0 or not feasible(least-1))
        ramified += 1
    invariants = [1]*20+[2]*4+[3]*2+[5,7]
    dims = [sum(e > j for e in invariants) for j in (3,4,5,6,7)]
    assert dims == [2,2,1,1,0]
    for a,b in itertools.product(range(2),repeat=2):
        stops = [n for n in range(2,12) if all(x % 2**min(e,n-2) == 0 for x,e in ((16*a,5),(64*b,7)))]
        assert stops[-1] == (6 if a else 8 if b else 11)
    return dict(orders=orders,digits=leading,norms=norms,lifts=valuations,fractional=ramified,stopping_dims=dims)


def sym_action(basis,chi,shifts):
    """Expand the action by repeated multiplication in symmetric degree four."""
    rows = [[0]*len(basis) for _ in basis]
    idx = {b:i for i,b in enumerate(basis)}
    for j,alpha in enumerate(basis):
        poly = {(0,0,0,0):chi}
        for i,degree in enumerate(alpha):
            for _ in range(degree):
                nxt = Counter()
                for b,a in poly.items():
                    v = list(b)
                    v[0] += 1
                    nxt[tuple(v)] += a*(chi if i==0 else shifts[i-1])
                    if i:
                        v = list(b)
                        v[i] += 1
                        nxt[tuple(v)] += a
                poly = nxt
        for b,a in poly.items():
            if b in idx:
                rows[idx[b]][j] += a
        rows[j][j] -= 1
    return rows


def inv_group(A,bits):
    M = 1 << bits
    exps,_,V = diagonal(A,bits,right=True)
    assert len(exps) == len(A[0]) and max(exps) < bits
    gens = [[row[j]*(M >> e) % M for row in V] for j,e in enumerate(exps) if e]
    assert all(sum(x*y for x,y in zip(r,g)) % M == 0 for g in gens for r in A)
    assert span_length(gens,bits) == sum(exps)
    return gens,sum(exps),max(exps)


def span_length(columns,bits):
    if not columns:
        return 0
    exps,_,_ = diagonal(columns,bits)
    return sum(bits-e for e in exps)


def quotient_orders(big,sub,bits):
    small = span_length(sub,bits)
    seq = [span_length(sub+[[x << h for x in col] for col in big],bits)-small for h in range(bits+1)]
    assert seq[-1] == 0
    ranks = [a-b for a,b in zip(seq,seq[1:])]+[0]
    assert all(a >= b for a,b in zip(ranks,ranks[1:]))
    return [2**j for j in range(1,len(ranks)) for _ in range(ranks[j-1]-ranks[j])]


def cp077_groups():
    k, bits = 4, 24
    J = monomials(k)
    U = [v for v in J if sum(x>0 for x in v[1:]) <= 1]
    R = [v for v in U if v[2] == v[3] == 0]
    A,W,Q = ([v for v in b if v not in sub] for b,sub in ((U,R),(J,R),(J,U)))
    desired = [[42,17,30,41,15,5],[51,20,32,46,15,5],[63,27,41,56,19,8],
               [57,22,36,52,17,5],[96,38,66,85,27,11],[51,20,32,46,15,5]]
    rows = kernels = 0
    fulls,zeros,rest,maxima = [],[],[],[]
    for p,x,want in zip(P6,X,desired):
        if p==2:
            ds,us,_,_ = period_data(x,p,32)
            # Determine the dyadic exponents by the independent local logarithm.
            ls = [plog(u,2,24)*pow(plog(5,2,24),-1,2**24) % 2**24 for u in us]
            assert [h % 2**14 for h in ls] == [6741,5706,11489]
            action = [(chi,[2*(a*d+b*l) for d,l in zip(ds,ls)]) for chi,a,b in ((-1,0,0),(5,1,0),(1,2,0),(1,0,1))]
        else:
            action = [(p,[0,0,(p-1)//2 if p in (5,17) else 0]),(1,[2,2*p,4])]
        groups,lengths,places_max = [],[],[]
        for basis in (J,U,Q,W,A,R):
            mat = [row for c,s in action for row in sym_action(basis,c,s)]
            gen,length,high = inv_group(mat,bits)
            rows += len(mat)
            kernels += len(gen)
            groups.append(gen)
            lengths.append(length)
            places_max.append(high)
        assert lengths == want
        maxima.append(max(places_max))
        images = [[[v[basis.index(q)] for q in Q] for v in groups[i]] for i,basis in ((0,J),(3,W))]
        ij,iw = images
        assert span_length(ij,bits) == lengths[0]-lengths[1] and span_length(iw,bits) == lengths[3]-lengths[4]
        assert span_length(ij+iw,bits) == span_length(iw,bits)
        fulls.append(quotient_orders(groups[2],ij,bits))
        zeros.append(quotient_orders(groups[2],iw,bits))
        rest.append(quotient_orders(iw,ij,bits))
    assert fulls == [[2,2,2,4],[2],[2,2,2,4],[2],[2,2,2,4,8],[2]]
    assert zeros == [[2,2,4],[2],[2,2,4],[2],[2,2,2,4,8],[2]]
    assert rest == [[2],[],[2],[],[],[]]
    assert [math.prod(math.prod(g) for g in groups) for groups in (zeros,fulls)] == [2**19,2**21]
    assert maxima == [4,4,7,5,9,4] and (rows,kernels) == (1582,678)
    for j in range(1,257):
        assert vp(25**j-1,2) == 3+vp(j,2)
        for p,g in ((3,2),(5,2),(7,3),(17,3),(43,3)):
            assert vp(g**j-1,p) == (1+vp(j,p) if j % (p-1)==0 else 0)
    return dict(full=fulls,root_zero=zeros,remaining=rest,rows=rows,kernels=kernels,pivots=maxima)


def field_ops(f):
    """Power-basis operations modulo a monic polynomial over the rationals."""
    d = len(f)-1
    def reduce(a):
        a = [F(x) for x in a]+[F(0)]*max(0,d-len(a))
        for i in range(len(a)-1,d-1,-1):
            for j in range(d):
                a[i-d+j] -= a[i]*f[j]
        return tuple(a[:d])
    def mul(a,b):
        c = [0]*(2*d-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        return reduce(c)
    def sub(a,b):
        return tuple(x-y for x,y in zip(a,b))
    return reduce,mul,sub


def dyadic_division_fields():
    # The three-division point (r,y) on y^2=x^3-Ax has
    # s^2=3, r^2=A(1+2/s), y^2=2Ar/s. Work over the unramified
    # cyclotomic quadratic field. Multiplication by i supplies a second
    # independent point since X^2+1 is irreducible over F_3.
    ans = []
    for A,f,defect in ((1,(F(2,3),4,8,6,1),5), (2,(-2,4,6,4,1),1)):
        assert vp(f[0],2) == 1 and all(vp(c,2)>=1 for c in f[:-1])
        poly,mul,sub = field_ops(f)
        one,two,t = poly([1]),poly([2]),poly([0,1])
        square = lambda a: mul(a,a)
        if A == 1:
            sn,sd = poly([1,3,3]),poly([1,3,2])
            rn,rd = poly([1,2,1]),poly([1,2])
            # t=(r-s)/(s-1), r=(1+t)^2/(1+2t).
            assert sub(mul(rn,sd),mul(sn,rd)) == mul(t,mul(rd,sub(sn,sd)))
            # y/(r(s-1)) is a square root of r.
            assert mul(mul(sn,square(rn)),square(sub(sn,sd))) == mul(two,mul(mul(sd,square(sd)),square(rd)))
            assert defect == 4+1  # (1+2t)-1
        else:
            sd,rd = one,poly([1,1])
            sn,rn = square(rd),poly([2,2,1])
            # s=(1+t)^2 and r=(s+1)/(1+t); sqrt(r)=y(1+t)/2.
            # r/t^2=1/(1+t)+2/t^2. After subtracting 1 the two
            # summands have distinct t-orders 1 and 2.
            assert rn == tuple(x+y for x,y in zip(sn,one))
            assert sub(rn,square(t)) == mul(two,rd)
            assert defect == min(1,4-2)
        assert square(sn) == mul(poly([3]),square(sd))
        assert mul(sn,sub(square(rn),mul(poly([A]),square(rd)))) == mul(poly([2*A]),mul(sd,square(rd)))
        # v_t(f'(t)) is exact: the nonzero derivative monomials
        # have distinct valuations modulo four. A unit g of odd square
        # defect v_t(g-1)<8 gives an Eisenstein quadratic after shifting.
        d4 = min(4*vp(i*f[i],2)+i-1 for i in range(1,5))
        k = defect//2
        assert 4-k >= 1 and defect-2*k == 1
        d2 = 2*(4-k)
        ans.append((8,2*d4+d2))
    assert ans == [(8,16),(8,24)]
    return ans


def order_arrow():
    # x=2i in the source, y=i in the target. Tr(1)=2,
    # Tr(alpha)=0, Tr(alpha^2)=-2d in Z[sqrt(-d)].
    disc = [-4*d for d in (4,1)]
    assert disc == [-16,-4] and disc[0] == 2**2*disc[1]
    results = []
    for p in (2,3,5):
        elements = list(itertools.product(range(p),repeat=2))
        def mul(a,b,d):
            x,y = a
            u,v = b
            return ((x*u-d*y*v) % p,(x*v+y*u) % p)
        def frob(a,d):
            value = (1,0)
            for _ in range(p):
                value = mul(value,a,d)
            return value
        def j(a):
            return a[0],2*a[1] % p
        image = {j(a) for a in elements}
        for a in elements:
            assert j(frob(a,4)) == frob(j(a),1)
            for b in elements:
                assert j(mul(a,b,4)) == mul(j(a),j(b),1)
        dim = 1 if len(image) == p else 2
        assert (len(image),sum(j(a) == (0,0) for a in elements)) == (p**dim,p**(2-dim))
        results.append([dim,2-dim,2-dim,frob((0,1),4),frob((0,1),1)])
    assert results == [[1,1,1,(0,0),(1,0)],[2,0,0,(0,2),(0,2)],[2,0,0,(0,1),(0,1)]]
    # L_R -> L_S on relations and forms is (4,2); over S both
    # coordinates inject. The quotient differential is zero, since 2i=0 mod 2.
    # Evaluate the polynomial on a symbolic integral coefficient grid
    # and then its derivative in the two hypersurface presentations.
    for z in range(-8,9):
        assert (2*z)**2+4 == 4*(z*z+1) and (2*(2*z))*2 == 4*(2*z)
    assert all(2*x % 2 == 0 for x in (0,1))
    lengths = [2*vp(n,2) for n in (4,2)]
    assert lengths == [4,2] and (lengths[1]-lengths[0])//2 == -1
    return dict(discriminants=disc,fibres=results,relative_lengths=lengths)


def calibrations():
    fields = dyadic_division_fields()
    # At three the nonzero torsion abscissae on y^2=x^3+1 satisfy
    # x(x^3+4)=0. The cubic generator T=cuberoot(2)+1 is Eisenstein.
    f3 = (-3,3,-3,1)
    assert vp(f3[0],3) == 1 and all(x % 3 == 0 for x in f3[:-1])
    d3 = min(3*vp(j*f3[j],3)+j-1 for j in range(1,4))
    assert d3 == 3
    fields.append((3*2,2*d3+1))  # adjoining sqrt(-3) is tame quadratic
    logs = [F(d+1,e) for e,d in fields]
    assert logs == [F(17,8),F(25,8),F(4,3)]
    jvals,stable = [],[]
    ks_orders,common_lifts = [],[]
    for a,b,p in ((-1,0,2),(-2,0,2),(0,1,3)):
        disc = -16*(4*a**3+27*b*b)
        jvals.append(F((-48*a)**3,disc))
        stable.append(F(vp(disc,p),12))
        assert vp(jvals[-1],p) >= 0
        # AKS16 with the two explicitly selected rational marks p and |Delta|.
        ks_orders.append([F(vp(mark,p),p).denominator for mark in (p,abs(disc))])
        # AKS31 in an auxiliary DVR containing both roots, with t=p,
        # n=2, ell=c=1. The normalized valuations come from Z^(p^2)=p.
        d_z = F(1,p**2)
        common_lifts.append(next(h for h in range(5) if min(h-2,h-4+d_z) >= 0))
    assert jvals == [1728,1728,0] and stable == [F(1,2),F(3,4),F(1,4)]
    assert ks_orders == [[2,1],[2,2],[3,1]] and common_lifts == [4,4,4]
    # At the E0 extremal DVR z has order one, 2 has order eight:
    # F=2 N^2-U D^2, U=1+2(1+z), N=1+z+U*s*z^2,
    # D=U*((s*z^2)^2+2*s*z^2)+2*(1+z).
    # Mod 2 this is -s^4 z^8; its constant in z is -10.
    def add(*terms):
        c = Counter()
        for poly in terms:
            c.update(poly)
        return c
    def mul(a,b):
        c = Counter()
        for (i,j),v in a.items():
            for (k,l),w in b.items():
                c[i+k,j+l] += v*w
        return c
    Z,pi = {(0,0):1,(0,1):1},{(1,2):1}
    twice,one = {(0,0):2},{(0,0):1}
    U = add(one,mul(twice,Z))
    N = add(Z,mul(U,pi))
    D = add(mul(U,add(mul(pi,pi),mul(twice,pi))),mul(twice,Z))
    rel = add(mul(twice,mul(N,N)),mul({(0,0):-1},mul(U,mul(D,D))))
    assert {(i,j) for (i,j),v in rel.items() if v%2} == {(4,8)}
    assert {(i,v) for (i,j),v in rel.items() if j==0 and v} == {(0,-10)}
    # The crossing is the sharp maximum of the minimum of affine rates.
    tau = (1-F(3,4))/2
    e0 = 1-tau
    assert e0 == F(3,4)+tau == F(7,8)
    assert (min(9-2,8-1),8) == (7,8)
    # E2, v(x)=1/2, v(x^2+2)>2: v(y)=5/4. The t and x^2+2
    # rates cross at v(x^2+2)=5/2. The other branch is <=3/4.
    vy = (F(1,2)+2)/2
    psi = (2+F(1,2)+2*vy)/2
    e2 = psi-vy
    assert e2 == 2+F(1,2)+vy-psi == F(5,4) and psi == F(5,2)
    assert min(vp(3,2)+psi,3)-vy == e2
    assert e2-e0-F(1,4) == F(1,8)  # quartic identification and the original differentials
    # E3, w(z)=1/2, w(y)=3/4: leading terms in delta(z^i*y)
    # live in the graded Gauss polynomial ring, including ties.
    for i in range(400):
        rate = min(vp(2*i+3,3)+1,vp(6*i+6,3)+F(1,2),vp(6*i+3,3))-F(3,4)
        assert rate == F(1,4)
    three = F(3,4)-F(1,2)
    base = [e0,e2,three]
    assert [x-y for x,y in zip(base,stable)] == [F(3,8),F(1,2),0]
    assert all(g != a and g-1 != a and g-F(1,e) > a for (e,d),g,a in zip(fields,logs,base))
    for m in range(1,65):
        for v in base:
            k = math.ceil(v*m)
            assert (k-1)*v.denominator < v.numerator*m <= k*v.denominator
    assert [math.ceil(8*v) for v in base] == [7,10,2]
    return dict(fields=fields,log_coeff=[str(x) for x in logs],base=[str(x) for x in base],
                stable=[str(x) for x in stable],j=[int(x) for x in jvals],order=order_arrow(),
                ks_orders=ks_orders,common_lifts=common_lifts)


def metric_bridge():
    # The metric is fixed Euclidean in Z^3. With eta=e1 and second
    # mark n*e2+e3 the quotient generator is the projection of e2.
    # Its squared norm is computed by the Gram/Schur complement.
    for n,t,I in itertools.product((0,1,2,8,80,800), (1,2,5), (1,2,6)):
        eta2 = t*t
        kernel2 = n*n+1
        proj2 = 1-F(n*n,kernel2)
        M2 = eta2*proj2
        # The functional lambda=I*(e2^vee-n*e3^vee) annihilates both marks.
        dual2 = I*I*(1+n*n)
        assert M2*dual2 == I*I*eta2
        assert proj2 == F(1,kernel2)
    # The actual additive conormal at a primitive triple has norm squared
    # a^2+b^2 and the integral section frame has quotient norm its reciprocal.
    for a,b in itertools.product(range(1,30),repeat=2):
        if math.gcd(a,b)==1:
            sq = a*a+b*b
            assert a*b-b*a == 0 and b*F(b,sq)-a*F(-a,sq) == 1
            assert F(a,sq)**2+F(b,sq)**2 == F(1,sq)
    assert ends(F(3),3)[2] == 9 and set(factors(9)) <= set(factors(1*2*3))
    # Same finite support, opposite sign of the Frobenius trace: the
    # nonsquare quadratic twist of the good j=1728 curve over F_5.
    counts = [1+sum((y*y-x**3+a*x) % 5 == 0 for x,y in itertools.product(range(5),repeat=2)) for a in (1,4)]
    assert counts == [8,4] and [6-n for n in counts] == [-2,2]
    chi = (0,1,-1,-1,1)
    quartic = (0,1,1j,-1j,-1)
    jacobi = sum(quartic[u]*chi[(1-u)%5] for u in range(5))
    assert jacobi == 1+2j and jacobi*jacobi.conjugate() == 5 and counts[0]-6 == 2*jacobi.real
    # Signed diagonal incidence distinguishes [-1] from translation by
    # a nonzero 2-torsion point even with the same bidegrees.
    assert 1+sum((x**3-x) % 5 == 0 for x in range(5)) == 4
    # A concrete auxiliary section on each curve is x^5-x. Its pole
    # at infinity has order ten. Above a simple branch value x-a
    # has order two. Everywhere else the covering is unramified.
    rational_zeros = []
    for a in (1,4):
        mass = 0
        for x,y in itertools.product(range(5),repeat=2):
            if (y*y-x**3+a*x) % 5 == 0:
                assert (x**5-x) % 5 == 0
                if y == 0:
                    assert (3*x*x-a) % 5
                mass += 1+int(y==0)
        rational_zeros.append(mass)
    assert rational_zeros == [10,6]

    # Oriented Frobenius on the workbench quintic. The Vandermonde is
    # evaluated in the finite quotient ring, using actual powers of T.
    poly,mul,sub = field_ops((3,13,-15,-18,-1,1))
    one,x = poly([1]),poly([0,1])
    signs = {}
    for p,wanted in ((5,-1),(7,1)):
        def product(a,b):
            return tuple(int(z) % p for z in mul(a,b))
        def frobenius(a):
            b = one
            for _ in range(p):
                b = product(b,a)
            return b
        roots = [x]
        for _ in range(4):
            roots.append(frobenius(roots[-1]))
        assert len(set(roots)) == 5 and frobenius(roots[-1]) == x
        signs[p] = []
        for j in range(1,6):
            orbit = [roots[j*i % 5] for i in range(5)]
            det = one
            for a,b in itertools.combinations(orbit,2):
                det = product(det,sub(a,b))
            matches = [s for s in (-1,0,1) if det == poly([s*41959 % p])]
            assert len(matches) == 1
            signs[p].append(matches[0])
        assert signs[p] == [wanted,-wanted,-wanted,wanted,0]
    assert (3**2-1)*(3**2-3) == 48 and 48 % 5 != 0
    return dict(gram_cases=54,incidence=[4,0],points_F5=counts,rational_zero_orders=rational_zeros,
                oriented_powers=signs,exceptional_second_endpoint=9)


def archive_check(archive):
    assert hashlib.sha256(archive.read_bytes()).hexdigest() == ARCHIVE_SHA
    with tarfile.open(archive) as t:
        modules = {Path(m.name).stem:t.extractfile(m).read().decode() for m in t
                   if m.isfile() and m.name.endswith('.lean') and not Path(m.name).name.startswith('._')}
    assert len(modules) == 41
    assert all(word not in data.lower() for data in modules.values() for word in ('shtuka','stepanov'))
    mordell = modules['SharpMordellConjecture']
    for name,fragment in (('IsDisc','Set.Icc (2 * g) (4 * g)'),('IsIntegralForm','∀ O : ValuationSubring')):
        before,after = mordell.split('def '+name+' ',1)
        assert before.rsplit('namespace ',1)[1].startswith('Arithmetic.MilnorWood')
        assert fragment in after.split('\n\n',1)[0]
    assert 'def DiscIsPsi' in mordell and 'def DiscMordell' in mordell
    assert 'P.IsLogForm m k f → Arithmetic.DivisorialModels.IsDivisorialForm P m k f' in modules['BombieriLangHeights']
    assert '0 < s.re → Z s = 0 → s.re = 1 / 2' in modules['ExtendedRiemannHypothesis']
    return dict(archive=ARCHIVE_SHA,modules=len(modules))


def pinned_replay(repo,private):
    """Reconcile the ten published reports to the independent Python arithmetic."""
    def git(*args):
        return subprocess.check_output(['git','--no-optional-locks','-C',repo,*args])
    head = git('rev-parse','HEAD').decode().strip()
    assert head == REPO_HEAD
    names = (
        'CP071/check_pointed_fw','CP072/check_ramified_base','CP073/check_intrinsic_base',
        'CP074/check_kummer_base','CP075/check_relation_jets','CP075/check_local_character_constraints',
        'CP076/check_relative_kummer_ks','CP076/check_integral_character_constraints',
        'CP077/check_original_moment_differential','CP077/check_root_fixed_carrying')
    output = []
    for name in names:
        js = git('show',head+':computations/'+name+'.js')
        env = dict(os.environ,NODE_OPTIONS='',NODE_DISABLE_COMPILE_CACHE='1')
        result = subprocess.run(['node','-'],input=js,capture_output=True,cwd=private,env=env,timeout=15,check=True)
        output.append(json.loads(result.stdout))
    f,b,c,k,j,ch,v,ic,m,q = output
    assert list(f.values()) == [3750,1536,960,864,6]
    assert [list(z['count'].values()) for z in (b,c,k,j)] == [
        [360,3600,3892,3892,129672,6,9],[2400,2000,15,420,7108,12664,12],
        [18,42,18,6,18,378,36,67522,38024,5880,192,1964,6472,1152],[18,11704,40,10,1600]]
    assert (c['total'],k['total'],j['total'],v['total'],ic['total'],m['total']) == (24619,121722,13372,17846,2576,1307)
    assert list(v['counts'].values()) == [261,6,81,17178,320]
    assert list(m['counts'].values()) == [18,18,115,1152,4]
    for row in b['crt']:
        x,y = int(row['b']),int(row['c'])
        s,R = crt_marks(x)
        assert y==x+1 and int(row['centeredNumerator']) == (s+R//2)%R-R//2 and int(row['denominator'])==R
    for row in c['examples']:
        x = row['b']
        s,R = crt_marks(x)
        assert row['c'] == x+1 and int(row['centeredCRT']) == min(s,R-s)
        assert int(row['budgetExpDen']) == R and row['minOddPrime']==min(q for q in factors(x)|factors(x+1) if q%2)
        assert int(row['budgetExpNumer']) == min(max(t*R,(x+1)*min(t*s%R,(-t*s)%R))
                                                  for t in range(1,46) if math.gcd(t,R)==1)
    d4 = [period_data(x,p,16) for x,p in zip(X,P6)]
    forced = [math.prod(p**r[0][i] for p,r in zip(P6,d4)) for i in range(3)]
    assert [int(t) for t in k['surrogates']] == forced
    for i,(p,x,(ds,us,r,_)) in enumerate(zip(P6,X,d4)):
        base = b['atlas'][i]
        assert tuple(base[name] for name in ('e','d0','d1','zOrd','s','unitDigit')) == contact(x,p)
        row = k['out'][i]
        mod = p**4
        logs = [plog(u,p,16) for u in us]
        phase = [u-plog(n//p**d,p,16) for u,n,d in zip(logs,forced,ds)]
        orders = [vp(z,p) for z in r]
        skip = orders.index(0)
        pair = [j for j in range(3) if j != skip]
        assert row['depth'] == list(ds) and row['basis'] == pair
        for key,items in (('logDigits',logs),('phaseMismatchDigits',phase),('relationDigits',r)):
            assert list(map(int,row[key])) == [a % mod for a in items]
        assert row['phaseMismatchOrders'] == list(MISMATCH[i])
        assert row['vHalfMinors'] == orders and row['vQMinors'] == [n+2*int(p==2) for n in orders]
        assert row['qSmith'] == [int(p==2)]*2
        av,bv = sorted(orders[z] for z in pair)
        jet = j['results'][i]
        assert jet['minors'] == orders
        for L,item in enumerate(jet['jets']):
            exp = []
            for d in (2,3,4):
                arr = [C(d,jj)*p**(av*jj+bv*(d-jj)) for jj in range(1,d)]
                arr.extend(C(d,l)*p**(av*(d-l)) for l in range(1,min(d,L)+1))
                exp.append(vp(math.gcd(*arr),p))
            assert (item['L'],item['exps'],item['sum']) == (L,exp,sum(exp))
            if L==0:
                assert row['symmetricVal'] == exp and row['saturationTotal']==sum(exp)
        if p!=2:
            z = jet['phase']
            assert [int(z[key]) for key in ('u0','u1')] == [pow(u*pow(us[0],-d,p),2,p) for d,u in zip(ds[1:],us[1:])]
            assert jet['smith4'] == diagonal(jet_matrix(p,2**z['t'],4),48)[0]
        _,_,r,cvec = period_data(x,p,32)
        rel = v['relative'][i]
        kap = sum(a*b for a,b in zip(r,cvec)) % p**32
        assert [int(t) for t in rel['r']] == [a % p**8 for a in r]
        assert [int(t) for t in rel['derivatives']] == [a % p**8 for a in cvec]
        assert (int(rel['kappa']),rel['order'],rel['squaredOrder'],int(rel['leadingDigit'])) == (
            kap%p**8,vp(kap,p),vp(2*kap,p),kap//p**vp(kap,p)%p)
    assert (ch['num'],ch['verified'],ch['global'],ch['constant'],ch['theta']) == (16384,11,'0xaf3801b',1,0)
    for z in ch['report']:
        if 'p' in z:
            ix = (*P6[1:],0).index(z['p'])
            assert z['union'] == [16,16,32,32,16,4][ix] and set(z['sizes']) == {z['union']}
            assert (z['affineConstraints']+1)*z['union'] == (256 if z['p'] else 16)
        else:
            assert (z['globalRank'],z['bFunctional'],z['dFunctional'],z['dMask']) == (20,1,None,'0x2600')
    assert (ic['rank'],ic['bCombination'],ic['d'])==(20,1,None)
    assert [z['union'] for z in ic['report']] == [16,16,32,16,16,4]
    assert [z['maxPiv'] for z in ic['report']] == [5,6,5,8,5,5]
    moments,groups = cp077_moments(),cp077_groups()
    assert (q['kernelChecks'],q['rows']) == (groups['kernels'],groups['rows'])
    for i,(ref,gr) in enumerate(zip(m['out'],q['result'])):
        assert [ch['derivativeOrder'] for ch in ref['channels']] == moments['orders'][i]
        assert [int(ch['leadingDigit']) for ch in ref['channels']] == moments['digits'][i]
        assert [ch['depth'] for ch in ref['channels']] == list(d4[i][0])
        assert gr['maxPivot'] == groups['pivots'][i]
        for key,ours in (('full','full'),('rootzero','root_zero'),('extra','remaining')):
            assert [2**e for e in gr[key]['exp']] == groups[ours][i]
            assert gr[key]['length'] == sum(gr[key]['exp'])
    return dict(suites=len(output),receipt=digest(output))


STAGES = {'cp071':cp071,'cp072':cp072,'cp073':cp073,'cp074':cp074,'cp075':cp075,
          'characters':character_tests,'certificates':sparse_certificates,'cp076':cp076,
          'moments':cp077_moments,'root-groups':cp077_groups,'calibration':calibrations,'metric':metric_bridge}


def digest(data):
    return hashlib.sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage',choices=('all','cp077',*STAGES,'replay','archive'),default='all')
    parser.add_argument('--checkpoint',type=Path)
    parser.add_argument('--resume',action='store_true')
    parser.add_argument('--source',type=Path,help='also replay all ten pinned JavaScript suites via Node')
    parser.add_argument('--archive',type=Path,help='also check the original 41-module statement tar')
    args = parser.parse_args()
    if not __debug__:
        parser.error('assertions must be enabled')
    if args.resume and args.checkpoint is None:
        parser.error('--resume needs --checkpoint FILE')
    if args.checkpoint is not None and args.checkpoint.exists() and not args.resume:
        parser.error('existing checkpoint requires --resume')
    script_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    started = time.monotonic()
    def timeout(_signum,_frame):
        raise TimeoutError('audit time limit')
    signal.signal(signal.SIGALRM,timeout)
    with tempfile.TemporaryDirectory() as private:
        stages = STAGES.copy()
        if args.source:
            stages['replay'] = lambda: pinned_replay(args.source,private)
        if args.archive:
            stages['archive'] = lambda: archive_check(args.archive)
        if args.stage in ('replay','archive') and args.stage not in stages:
            parser.error('this stage needs its source input')
        dest = args.checkpoint or Path(private)/'checkpoint.json'
        state = {'source':script_hash,'done':{}}
        if args.resume:
            state = json.loads(dest.read_text())
            if state.get('source') != script_hash or not isinstance(state.get('done'),dict):
                parser.error('checkpoint belongs to another verifier')
            for name,record in state['done'].items():
                if name not in {*STAGES,'replay','archive'} or record['digest'] != digest(record['result']):
                    parser.error('checkpoint data damaged')
        names = stages if args.stage == 'all' else (('moments','root-groups') if args.stage=='cp077' else (args.stage,))
        for name in names:
            if name in state['done']:
                if name == 'archive':
                    assert hashlib.sha256(args.archive.read_bytes()).hexdigest() == ARCHIVE_SHA
                if name == 'replay':
                    head = subprocess.check_output(['git','--no-optional-locks','-C',args.source,'rev-parse','HEAD'])
                    assert head.decode().strip() == REPO_HEAD
                print(f'{name} resumed')
                continue
            signal.alarm(15)
            try:
                left = 15-(time.monotonic()-started)
                if left <= 0:
                    raise TimeoutError('total audit time limit')
                signal.setitimer(signal.ITIMER_REAL,left)
                stage_start = time.monotonic()
                # Canonical JSON conversion also normalizes tuples and integer keys.
                result = json.loads(json.dumps(stages[name]()))
                state['done'][name] = {'result':result,'digest':digest(result)}
                with tempfile.TemporaryDirectory(dir=dest.parent) as transaction:
                    new = Path(transaction)/'receipt'
                    new.write_text(json.dumps(state,sort_keys=True)+'\n',encoding='utf-8')
                    os.replace(new,dest)
                print(f'{name} verified {time.monotonic()-stage_start:.4f}s', flush=True)
            finally:
                signal.alarm(0)
        completed = sum(name in state['done'] for name in stages)
        print(f'{completed}/{len(stages)} stages recorded in {time.monotonic()-started:.4f}s')


if __name__ == '__main__':
    run()
