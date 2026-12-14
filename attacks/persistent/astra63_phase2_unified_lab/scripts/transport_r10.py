"""Small exact checks for rational cancellation and the finite signed test."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, gcd
import json

from atg_r10 import ck
from motohashi_r10 import hash_rows

HEIGHTS = (2, 3, 4)
STEPS = (4, 8, 12, 16, 24, 32)
ZERO_LIST = ((0,), (1, 1), (0, 1), (1, 0, 1), (0, 1, 0, 1),
             (1, 2, 0, 1, 2), (2, 1, 2, 0, 2, 0))


def sign_grid(h):
    # Positions 0..5. Negative entries are pole copies. Pay h to omit.
    @lru_cache(None)
    def assign(p, z):
        if not p:
            return 0
        best = h+assign(p[1:], z)
        for j in range(len(z)):
            if j and z[j] == z[j-1]:
                continue
            best = min(best, abs(p[0]-z[j])+assign(p[1:], z[:j]+z[j+1:]))
        return best
    @lru_cache(None)
    def distinct(p, z):
        if not p:
            return 0
        # If one copy is left at this location it costs h for all of them.
        best = h+distinct(tuple(x for x in p if x != p[0]), z)
        for j in range(len(z)):
            if j and z[j] == z[j-1]:
                continue
            best = min(best, abs(p[0]-z[j])+distinct(p[1:], z[:j]+z[j+1:]))
        return best
    rows = []
    gap = weak = cap = 0
    for data in product(range(-2, 3), repeat=6):
        if min(data) >= 0 or max(data) <= 0:
            continue
        p = tuple(x for x in range(6) for _ in range(-data[x]))
        z = tuple(x for x in range(6) for _ in range(data[x]))
        price, locations = assign(p, z), distinct(p, z)
        # Optimize the signed reading via all integer node choices, with
        # the previous node kept in the state. No assignment data needed.
        dp = [0]*(h+1)
        for order in data:
            dp = [max(dp[max(0, i-1):i+2])-i*order for i in range(h+1)]
        unlimited = sum(min(h, min(abs(x-y) for y in z)) for x in p)
        ck(max(dp) == price and locations <= price and unlimited <= price,
           'copy capacity, sign and Lipschitz dual')
        gap += locations < price
        cap += unlimited < price
        weak += price < h*len(p)
        rows.append([list(data), price, locations, unlimited])
    return [h, len(rows), gap, cap, weak, sum(r[1] for r in rows), hash_rows(rows)]


def mult(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def value(a, x):
    r = 0
    for c in reversed(a):
        r = r*x+c
    return r


def correction(zeros):
    tests = omit = minus = 0
    rows = []
    m = len(zeros)
    for k in range(1, 10):
        # A polynomial model for the analytic function A in (243).
        a = [(-1)**i*(i+1)**k for i in range(1+k)]
        poles = tuple(-1-(k+2*i) % 7 for i in range(m))
        num, den = [1], [1]
        for z, p in zip(zeros, poles):
            num, den = mult(num, [-p, 1]), mult(den, [-z, 1])
        dividend = mult(a, [x-y for x, y in zip(num, den)])
        q = [0]*(len(dividend)-m)
        for j in reversed(range(len(q))):
            q[j] = dividend[j+m]
            for i, v in enumerate(den):
                dividend[j+i] -= q[j]*v
        ck(not any(dividend[m:]), 'proper rational part')
        r = dividend[:m]
        for s in map(F, ('-1/8', '7/3', '11/4', '23/5', '8', '12')):
            C = 1
            total = 0
            for z, p in sorted(zip(zeros, poles)):
                t = (z-p)/(s-z)
                total += t*C
                C *= 1+t
            P = value(r, s)/value(den, s)
            A, E = value(a, s), value(q, s)
            ck(total == C-1 and P+E == A*(C-1), 'regular and singular parts')
            L = s**3+2*s-1
            J = (L-A)*C+P
            ck(J == L*C-A-E, 'correction sign')
            omit += J != (L-A)*C
            minus += J != (L-A)*C-P
            rows.append([k, str(s), str(P), str(E), str(J)])
            tests += 1
    return [m, len(set(zeros)), tests, omit, minus, hash_rows(rows)]


def fold(n):
    rows = []
    equal = missing = 0
    opts = list(product((1, 2, 3), (0, 1, 2, 3, 6)))
    # beta=j/4 and y=v/log X. All comparisons multiplied by four.
    for subset in product(opts, repeat=n):
        total = sum(y for j, y in subset)
        cost = sum((2-j)*y-2*abs(j-2) for j, y in subset)
        bare = sum((2-j)*y for j, y in subset)
        bound = 2*max(0, total-2)
        ck(cost <= bound, 'simplex exponent')
        equal += cost == bound
        missing += bare > bound
        rows.append([total, cost, bare, bound])
    return [n, len(rows), equal, missing, hash_rows(rows)]


def spline(x):
    return sum((-1)**k*comb(4, k)*max(F(0), 2*x+2-k)**3 for k in range(5))/4


def kernel(n):
    rows = []
    interior = 0
    for j in range(-2*n, 2*n+1):
        x = F(j, n)
        a = spline(x)
        ck(a == spline(-x) and 0 <= a <= 1 and
           (a == 0) == (abs(x) >= 1) and (a == 1) == (x == 0), 'spline')
        interior += a > 0
        rows.append(str(a))
    # Simpson is exact here, since n is divisible by four.
    ck(sum((1 if j in (0, n) else 2 if j % 2 == 0 else 4)*spline(F(j, n))
           for j in range(n+1))/(3*n) == F(3, 8), 'spline mass')
    return [n, len(rows), interior, hash_rows(rows)]


def square(a):
    rows = []
    excess = small = 0
    for m in range(8*a+1, 8*a+9):
        units = [x for x in range(1, m+1) if gcd(m, x) == 1]
        roots = [x for x in units if (x*x-1) % m == 0]
        d, count = m, 0
        for p in range(2, m+1):
            if d % p == 0:
                count += 1
                while d % p == 0:
                    d //= p
        ck(len(roots) <= 2**(count+1), 'prime power allowance')
        excess += len(roots) > 2**count
        for x in units:
            z = [y for y in units if (y*y-x*x) % m == 0]
            ck(len(z) == len(roots), 'unit roots per class')
            if x*x < m:
                ck([y for y in z if y*y < m] == [x], 'small diagonal')
                small += 1
            rows.append([m, x, z])
    return [a, len(rows), excess, small, hash_rows(rows)]


def toeplitz(n):
    # Rational unit-circle coordinates. All operations over Q(i).
    zero, unit = (F(0), F(0)), (F(1), F(0))
    def add(a, b):
        return (a[0]+b[0], a[1]+b[1])
    def scale(x, a):
        return (x*a[0], x*a[1])
    def conj(a):
        return (a[0], -a[1])
    def mul(a, b):
        return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
    def inv(a):
        return scale(1/mul(a, conj(a))[0], conj(a))
    def total(it):
        a = zero
        for x in it:
            a = add(a, x)
        return a
    x = [F(j, n) for j in (0, 1, 2, n, n+1, 2*n)]
    z = [((1-u*u)/(1+u*u), 2*u/(1+u*u)) for u in x]
    ck(all(mul(a, conj(a)) == unit for a in z), 'unit samples')
    lag = []
    for i, a in enumerate(z):
        v, d = [unit], unit
        for j, b in enumerate(z):
            if j != i:
                v = [add(r, scale(-1, mul(b, s))) for r, s in zip([zero]+v, v+[zero])]
                d = mul(d, add(a, scale(-1, b)))
        lag.append([mul(t, inv(d)) for t in v])
    rows = []
    neg = wrong = hidden = 0
    for block in ((0, 1, 2), (3, 4), (5,)):
        coeff = [total(r[i] for i in block) for r in zip(*lag)]
        mask = []
        for j, a in enumerate(z):
            v = unit
            seq = []
            for k in range(6):
                seq.append(v)
                v = mul(v, a)
            y = total(mul(u, b) for u, b in zip(coeff, seq))
            ck(y == (unit if j in block else zero), 'cluster indicator')
            mask.append(seq)
        corr = [total(mul(conj(coeff[j]), coeff[j+k]) for j in range(6-k))
                for k in range(6)]
        for orders in product((-2, 1), repeat=6):
            moms = [total(scale(t, a) for t, a in zip(orders, r)) for r in zip(*mask)]
            def evaluate(m):
                return sum((1 if k == 0 else 2)*mul(c, y)[0]
                           for k, (c, y) in enumerate(zip(corr, m)))
            v = evaluate(moms)
            w = evaluate(list(map(conj, moms)))
            ck(v == sum(orders[i] for i in block), 'Toeplitz sign')
            neg += v < 0
            wrong += v != w
            hidden += v < 0 and sum(orders) >= 0
            rows.append([list(block), list(orders), str(v), str(w)])
    return [n, len(rows), neg, wrong, hidden, hash_rows(rows)]


def validate(v):
    ck([r[:5] for r in v['toeplitz']] == [[2**i, 192, 112, 192, 20] for i in range(3, 9)]
       and all(len(r[5]) == 64 for r in v['toeplitz']), 'Toeplitz and clusters')
    ck([r[0] for r in v['sign']] == list(HEIGHTS) and
       [r[0] for r in v['kernel']] == list(STEPS), 'price and kernel grids')
    for h, count, gap, cap, weak, total, digest in v['sign']:
        ck(count == 5**6-2*3**6+1 and 0 < min(gap, cap, weak) <= count and
           0 < total <= h*10*count and len(digest) == 64, 'assignment grids')
    ck([tuple(r[:2]) for r in v['correction']] == [(len(z), len(set(z))) for z in ZERO_LIST],
       'repeated poles')
    for n, d, tests, omit, minus, digest in v['correction']:
        ck(tests == 54 and 0 < omit == minus <= tests and len(digest) == 64, 'proper parts')
    for n, count, equal, wrong, digest in v['fold']:
        ck(count == 15**n and 0 < equal <= count and 0 < wrong <= count and
           len(digest) == 64, 'fold counts')
    for n, count, interior, digest in v['kernel']:
        ck(count == 4*n+1 and interior == 2*n-1 and len(digest) == 64, 'spline grid')
    for n, count, excess, small, digest in v['square']:
        ck(excess in (0, 1) and 0 < small < count and len(digest) == 64, 'unit grid')
    ck([r[0] for r in v['fold']] == list(range(1, 5)) and
       [r[0] for r in v['square']] == list(range(16)), 'folds and residue grids')


def run():
    v = {'toeplitz': [toeplitz(2**i) for i in range(3, 9)],
         'sign': [sign_grid(h) for h in HEIGHTS],
         'correction': [correction(z) for z in ZERO_LIST], 'fold': [fold(n) for n in range(1, 5)],
         'kernel': [kernel(n) for n in STEPS], 'square': [square(n) for n in range(16)]}
    validate(v)
    return v


if __name__ == '__main__':
    print(json.dumps(run(), separators=(',', ':')))
