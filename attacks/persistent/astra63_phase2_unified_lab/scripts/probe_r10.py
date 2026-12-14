"""Finite arithmetic for the bounded distinct-pole test of Round 10.

These checks include exact formal expansions at x = p^(-1/2), with x
indeterminate. Neither limits nor claims about actual poles are sampled.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd
import json

from atg_r10 import ck
from flow_r10 import det, mul
from motohashi_r10 import canon, conv, hash_rows, shifted
from population_r10 import divisors, hecke, mu, primitive, units

DEGREE = 6
MODULI = tuple(range(1, 33))+(35, 36, 40, 42, 45, 48, 50, 55, 60, 64)
ROOTS = ((),)+tuple((j,) for j in range(4))+tuple(product(range(4), repeat=2))
MULTIPLIERS = (1, 2, 3, 4, 6, 12, 18, 25, 30, 36, 60)
ONE = {(0, 0, 0): F(1)}


def binary():
    # Trace squares on 2.A_5. The order-5 and order-10 pairs are split
    # equally by squaring on the elements of order 5 and by negation.
    I = (1, 0, 0, 1)
    M = tuple(product(range(5), repeat=4))
    group = [a for a in M if det(a) % 5 == 1]
    orders = {}
    for a in group:
        g = I
        for t in range(1, 121):
            g = tuple(x % 5 for x in mul(g, a))
            if g == I:
                orders[a] = t
                break
    hist = Counter(orders.values())
    five = [g for g in group if orders[g] == 5]
    squares = [tuple(t % 5 for t in mul(g, g)) for g in five]
    ck(set(squares) == set(five) and all(
       orders[tuple(-t % 5 for t in g)] == 10 for g in five), 'order-five pairing')
    ck(len(orders) == len(group) == 120 and set(hist) == {1, 2, 3, 4, 5, 6, 10},
       'binary classes')
    # Two trace squares satisfy X^2 - 3 X + 1 = 0.
    pows = [2, 3]
    for _ in range(5):
        pows.append(3*pows[-1]-pows[-2])
    moments = [(hist[1]+hist[2])*4**k+hist[3]+hist[6]+len(five)*pows[k] for k in range(1, 7)]
    ck(moments[:2] == [120, 240], 'critical variance of irreducible trace')
    return [hist[t] for t in sorted(hist)]+moments+[hash_rows(squares)]


# Terms in x, unit variable z, and i. Keep denominators rational, allowing
# negative z powers and reducing i^2 = -1 at each operation.
def plus(f, g, s=1):
    out = Counter(f)
    for k, y in g.items():
        out[k] += s*y
    return {k: t for k, t in out.items() if t}


def times(f, g):
    out = Counter()
    for (a, b, i), u in f.items():
        for (d, e, j), v in g.items():
            if a+d <= DEGREE:
                out[a+d, b+e, (i+j) % 2] += u*v*(-1)**((i+j)//2)
    return {k: t for k, t in out.items() if t}


def unit(t, b, i):
    return {(t, b, i % 2): F(1 if i % 4 < 2 else -1)}


def mean(f):
    return {k: t for k, t in f.items() if k[1] == 0}


def logs(f):
    out = {}
    step = plus(f, ONE, -1)
    power = ONE
    for j in range(1, DEGREE+1):
        power = times(power, step)
        out = plus(out, power, F((-1)**(j-1), j))
    return out


def tilt(roots):
    F0 = ONE
    for j in roots:
        for sig in (1, -1):
            factor = {}
            for k in range(DEGREE+1):
                factor = plus(factor, unit(k, sig*k, sig*k*j))
            F0 = times(F0, factor)
    sigma = mean(F0)
    rec = ONE
    for j in roots:
        for k in roots:
            rec = times(rec, plus(ONE, unit(2, 0, j-k), -1))
    target = plus(ONE, unit(4, 0, 0), -1) if len(roots) == 2 else ONE
    ck(times(sigma, rec) == target, 'Euler factor for square coefficients')
    M = F0
    for _ in range(DEGREE//2):
        M = plus(F0, times(plus(sigma, ONE, -1), M), -1)
    ck(times(M, sigma) == F0 and mean(M) == ONE, 'normalized tilt')
    g = logs(M)
    first = mean(times(M, g))
    var = plus(mean(times(M, times(g, g))), times(first, first), -1)
    ck(all(k[2] == k[0] % 2 == 0 for h in (first, var, sigma) for k in h), 'real and even')
    tau = sum((1, 0, -1, 0)[(i-j) % 4] for i in roots for j in roots)
    ck(first.get((2, 0, 0), 0) == tau and var.get((2, 0, 0), 0) == 2*tau
       and mean(g).get((2, 0, 0), 0) == -tau, 'size bias orientation')
    out = [[str(h.get((j, 0, 0), 0)) for j in (0, 2, 4, 6)] for h in (first, var, sigma)]
    return [','.join(map(str, roots)) or 'empty', tau, int(tau > 0), hash_rows(out)]


def marginal(m):
    h = len(units(m))
    cnt = nonzero = lost = swap = 0
    rows = []
    prim = primitive(m)
    for a, b in product(range(1, 20), repeat=2):
        if a <= b or gcd(a, b) != 1 or gcd(a*b, m) != 1:
            continue
        def allsum(dif):
            return sum(mu(m//d)*len(units(d)) for d in divisors(m) if dif % d == 0)
        u, v = allsum(a-b), allsum(a+b)
        for parity in (-1, 1):
            vec = Counter((x[a % m]-x[b % m]) % h for x in prim
                          if (1 if x[-1 % m] == 0 else -1) == parity)
            target = u+parity*v
            ck(canon(vec, h, 2) == canon({0: target}, h), 'primitive parity marginal')
            ck(abs(target) <= abs(a-b)+a+b, 'fixed ratio bound')
            cnt += 1
            nonzero += target != 0
            lost += target != u
            swap += target != u-parity*v
            rows.append([a, b, parity, target])
    return [m, len(prim), cnt, nonzero, lost, swap, hash_rows(rows)]


def reindex(d):
    cases = involved = lost = conjugated = 0
    rows = []
    for n in range(1, 129):
        L = 12
        expected = canon(hecke(d*n, L)[0], L)
        result, opposite, omitted = Counter(), Counter(), Counter()
        for b in divisors(gcd(n, d)):
            v = conv(hecke(d//b, L)[0], hecke(n//b, L)[0], L)
            e = hecke(b, L)[1]
            result.update(shifted(v, e, mu(b)))
            opposite.update(shifted(v, -e, mu(b)))
            if b == 1:
                omitted.update(v)
        ck(canon(result, L) == expected, 'Euler reindex at the signed probe')
        involved += gcd(n, d) > 1
        lost += canon(omitted, L) != expected
        conjugated += canon(opposite, L) != expected
        rows.append(expected)
        cases += 1
    return [d, cases, involved, lost, conjugated, hash_rows(rows)]


def validate(v):
    ck(v['degree'] == DEGREE, 'formal truncation')
    ck(v['binary'][:-1] == [1, 1, 20, 30, 24, 20, 24, 120, 240, 600, 1680, 5040, 15960]
       and len(v['binary'][-1]) == 64, 'order census and moments')
    ck([r[0] for r in v['tilt']] == [','.join(map(str, roots)) or 'empty' for roots in ROOTS],
       'local phases')
    for roots, (_, tau, changed, digest) in zip(ROOTS, v['tilt']):
        real = roots.count(0)-roots.count(2)
        imag = roots.count(1)-roots.count(3)
        ck(tau == real*real+imag*imag and changed == int(tau != 0)
           and len(digest) == 64, 'tilt coefficient')
    ck([r[0] for r in v['marginal']] == list(MODULI), 'modulus list')
    for m, lines, cnt, nz, lost, swap, digest in v['marginal']:
        ck(lines == sum(mu(m//d)*len(units(d)) for d in divisors(m)) and
           0 <= nz <= cnt and 0 <= lost == swap <= cnt and len(digest) == 64,
           'primitive joint marginal')
    ck([r[0] for r in v['reindex']] == list(MULTIPLIERS), 'divisor list')
    for d, cnt, pairs, loss, conjugate, digest in v['reindex']:
        ck(cnt == 128 and pairs == sum(gcd(d, i) != 1 for i in range(1, cnt+1))
           and 0 <= loss <= pairs and 0 <= conjugate <= pairs and len(digest) == 64,
           'reindex cases')


def run():
    v = {'degree': DEGREE, 'binary': binary(), 'tilt': [tilt(f) for f in ROOTS],
         'marginal': [marginal(m) for m in MODULI],
         'reindex': [reindex(d) for d in MULTIPLIERS]}
    validate(v)
    return v


if __name__ == '__main__':
    print(json.dumps(run(), separators=(',', ':')))
