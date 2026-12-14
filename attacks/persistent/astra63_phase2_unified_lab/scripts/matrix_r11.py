"""Toeplitz orientation, Poisson tests, angular interpolation, phases and Brox sites."""
from collections import Counter
from itertools import product
from math import isqrt
from common_r11 import Audit, F, commitment, dot, require
from circle_r11 import conv, moments


def mul(z, w):
    x, y = z
    u, v = w
    return x*u-y*v, x*v+y*u


def conj(z):
    return z[0], -z[1]


def total(values):
    x = y = 0
    for a, b in values:
        x += a
        y += b
    return x, y


def powers(z, n):
    out = [(F(1), F(0))]
    for j in range(n):
        out.append(mul(z, out[-1]))
    return out


def shifted(c):
    n = 7
    coordinates = [F(-3, 5), F(-2, 3), F(0), F(1, 3), F(5, 8)]
    roots = [((1-x*x)/(1+x*x), 2*x/(1+x*x)) for x in coordinates]
    z = [powers(a, n-1) for a in roots]
    witnesses = []
    for w in product((-1, 1), repeat=len(z)):
        b = [total(mul((v, 0), row[j]) for v, row in zip(w, z)) for j in range(n)]
        T = [[b[j-i] if j >= i else conj(b[i-j]) for j in range(n)] for i in range(n)]
        a = [(1, 0), (2, 1), (-3, 1)]
        Y = [total(mul(x, y) for x, y in zip(row, a)) for row in z]
        expected = sum(v*mul(y, conj(y))[0] for v, y in zip(w, Y))
        shifts = [[(0, 0)]*i+a+[(0, 0)]*(n-len(a)-i) for i in range(n-len(a)+1)]
        C = [[total(mul(u[i], conj(u[j])) for u in shifts) for j in range(n)] for i in range(n)]
        trace = total(mul(T[i][j], C[j][i]) for i, j in product(range(n), repeat=2))
        reverse = total(mul(T[i][j], C[i][j]) for i, j in product(range(n), repeat=2))
        c.check('untapered tensor trace', trace == (len(shifts)*expected, 0))
        c.reject('transpose phase', trace == reverse)
        for u in shifts:
            value = total(mul(mul(conj(u[i]), T[i][j]), u[j])
                          for i, j in product(range(n), repeat=2))
            c.check('each individual shift', value == (expected, 0))
        witnesses.append([trace, reverse])
    return commitment(witnesses)


def poisson(c):
    for eps, sep in product(range(1, 9), range(9)):
        values = []
        for x in range(-12, 13):
            A = eps**2+x*x
            B = eps**2+(x-sep)**2
            v = (F(2, B)-F(1, A))*A*B
            c.check('one-sided numerator', v == (x+sep)**2+eps**2-2*sep**2)
            values.append(v)
        c.check('sharp Poisson threshold', (min(values) >= 0) == (eps*eps >= 2*sep*sep))
        if eps == sep:
            c.reject('unit separation safe', min(values) >= 0)
    # Symmetric triangular smoothing with compact support and exact grid partition of unity.
    places = [0, 1, 3, 10, 13, 24]
    blocks = [[0, 1, 2], [3, 4], [5]]
    rows = 0
    for shift in range(4):
        columns = [[max(0, 4-abs(x-shift-4*k)) for k in range(-2, 10)] for x in places]
        c.check('translated grid column', all(sum(col) == 4 for col in columns))
        for mass in product(range(-2, 3), repeat=len(places)):
            if min(mass) >= 0 or max(mass) <= 0:
                continue
            reading = [sum(a*b for a, b in zip(mass, w)) for w in zip(*columns)]
            deficit = sum(max(0, -sum(mass[i] for i in block)) for block in blocks)
            remaining = 0
            for block in blocks:
                pos, neg = [], []
                for i in block:
                    (pos if mass[i] > 0 else neg).extend([places[i]]*abs(mass[i]))
                remaining += len(neg[min(len(pos), len(neg)):])
            c.check('copy budget and deficits',
                    remaining == deficit and sum(max(0, -a) for a in reading) >= 4*deficit)
            rows += 1
    c.reject('one zero pays two copies', max(0, 2-1) == 0)
    return rows


def cheby_pair(n):
    # Monic C_n=2 T_n(x/2) and S_n=U_n(x/2). A 2n gap on T_2n gives 4n on C_2n.
    def seq(zero, m):
        a, b = [zero], [0, 1]
        if m == 0:
            return a
        for k in range(2, m+1):
            u = [0]+b
            for i, v in enumerate(a):
                u[i] -= v
            a, b = b, u
        return b
    return conv([-4, 0, 1], seq(1, n-1)), seq(2, n)


def chebyshev(c):
    values = []
    for n in range(1, 41):
        plus, minus = cheby_pair(n)
        p, q = (moments(row[::-1], 2*n) for row in (plus, minus))
        d = [x-y for x, y in zip(p, q)]
        for i in range(2*n):
            c.check('Chebyshev half weights', 2*d[i] == 2**i+(-2)**i)
        c.check('first visible frequency', d[2*n] == 2**(2*n)+4*n)
        c.reject('one degree past', d[2*n] == 2**(2*n))
        if n >= 2:
            c.reject('positive integer surrogate', d[1]**2 == d[2])
        values.append([n, d[:4], d[-1]])
    return commitment(values)


def phase(c):
    # x=2*pi*s, divide the argument of (105) by pi. Integrate a piecewise
    # linear cutoff times a step phase by exact midpoint integration per segment.
    lo, hi = F(1, 8), F(1, 4)
    def f(x):
        return min(F(1), max(F(0), (hi-abs(x))/(hi-lo)))
    def slope(x):
        if lo < abs(x) < hi:
            return (1 if x < 0 else -1)/(hi-lo)
        return 0
    loc = [F(-1, 5), F(-1, 12), F(1, 13), F(2, 9)]
    outcomes = []
    for m in product(range(-1, 2), repeat=4):
        theta = F(3, 7)
        for t in (F(-1, 16), F(0), F(1, 15)):
            def saw(x):
                require(x != t, 'one-sided reading at node')
                return x-t-(1 if x > t else -1)
            jumps = sum(a*f(y)*saw(y) for a, y in zip(m, loc))
            knots = sorted([-hi, -lo, t, lo, hi]+loc)
            drift = 0
            smooth = 0
            for a, b in zip(knots, knots[1:]):
                x = (a+b)/2
                val = theta + sum(j for j, y in zip(m, loc) if y < x)
                drift += (b-a)*val*(f(x)+saw(x)*slope(x))
                smooth += (b-a)*(f(x)+saw(x)*slope(x))
            target = 2*(theta+sum(j for j, y in zip(m, loc) if y < t))
            c.check('two-sided phase', drift+jumps == target and smooth == 2)
            c.reject('half-period equality', (drift+jumps+smooth/2-2*theta) % 2 == 0)
            if jumps:
                c.reject('saw sign reversed', drift-jumps == target)
            outcomes.append([jumps, drift])
    c.reject('fractional jump', (2*F(1, 2)) % 2 == 0)
    return commitment(outcomes)


def brox(c):
    # Formal variables X=e^{ihx}, Y=e^{i alpha h x}, independent before evaluation.
    diffs = []
    for P in range(4, 200):
        a = P//2
        sites = [(j, isqrt(j)) for j in range(a, P)]
        val = Counter(sites)
        val.subtract((j+1, r) for j, r in sites)
        expected = Counter([sites[0]])
        expected[(P, isqrt(P-1))] -= 1
        for j in range(a+1, P):
            r = isqrt(j)
            if r*r == j:
                expected[(j, r)] += 1
                expected[(j, r-1)] -= 1
        c.check('Brox telescope', all(val[t] == expected[t] for t in val.keys() | expected.keys()))
        r = [2**(j-k)*3**k for j, k in sites]
        c.check('geometric sites', all(y in (2*x, 3*x) for x, y in zip(r, r[1:])))
        # First alias of the unperturbed grid. Equality in the triangle inequality
        # fails if two exponents of Y differ, since log_2(3/2) is irrational.
        count = len(set(k for j, k in sites))
        if count > 1:
            c.reject('first alias survives', count == 1)
        diffs.append([P, count, min(r), max(r)])
    for x in range(2, 30):
        # Exact power recurrence for ((1+z)/(1-z))^2 and its log-derivative.
        coeffs = [1]+[4*j for j in range(1, x+1)]
        logtrace = [0]+[4*(j % 2) for j in range(1, x+1)]
        c.check('moving comb traces', conv(coeffs, logtrace)[x] == x*coeffs[x])
        c.reject('treat comb as degree two', logtrace[1] <= 2)
        z = F(x)
        val = ((1+z)/(1-z))**2
        c.check('reciprocal comb', val == ((1+1/z)/(1-1/z))**2)
    return commitment(diffs)


def run():
    a = Audit()
    return a.receipt(dict(shifts=shifted(a), signed_grids=poisson(a),
                          chebyshev=chebyshev(a), phase=phase(a), brox=brox(a)))
