#!/usr/bin/env python3
"""CP-W2-057 finite character and discrete-height checks, over an exact field."""
from fractions import Fraction as F
from itertools import product, permutations
from math import gcd, factorial
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise AssertionError(reason)


def tables():
    P = 601
    gen = next(g for g in range(2, P) if len({pow(g, i, P) for i in range(600)}) == 600)
    def root(h, i):
        return pow(gen, (i % h)*(600//h), P)
    def inv(x):
        return pow(x, -1, P)
    witnessed = set()
    for d, e, f in ((5, 5, 1), (15, 5, 3), (25, 25, 1), (75, 25, 3)):
        units = [a for a in range(d) if gcd(a, d) == 1]
        lk = {pow(2, i, e):i for i in range(4*e//5)}
        def wave(a, y):
            return ((a+2)*(y+5)**2 + a**3*(3*y+1) + (a+3)**y) % P
        for p in (2, 3, 7):
            for t in (1, 3):
                lag = p % 8
                def masked(a, y):
                    val = -8*wave(a, y)
                    if d % p:
                        val += wave(a*p % d, (y-lag) % 8)
                        val += wave(a*pow(p, -1, d) % d, (y+lag) % 8)
                    return val % P
                def transform(fn, a, sign):
                    return sum(fn(a, y)*root(8, -sign*y*t) for y in range(8)) % P
                probe = {a: transform(masked, a, -1) for a in units}
                plain = {a: transform(wave, a, -1) for a in units}
                mirror = {a: transform(wave, -pow(2*a, -1, d) % d, 1) for a in units}
                left = len(units)*sum(probe[a]*mirror[a] for a in units) % P
                total = 0
                for i, j in product(range(len(lk)), range(2 if f == 3 else 1)):
                    def z(a):
                        return root(len(lk), lk[a % e]*i)*(1 if a % 3 != 2 or not j else -1) % P
                    m = next(m for m in range(1, d+1) if d % m == 0 and
                             all(z(u) == 1 for u in units if (u-1) % m == 0))
                    if 1 < m < d and gcd(d//m, m) > 1:
                        witnessed.add('shared')
                    if d % p == 0 and m % p:
                        witnessed.add('deleted by cofactor only')
                    multiplier = -8
                    if d % p:
                        # Conjugated test gives the reciprocal character and positive time.
                        zp = inv(z(p))*root(8, t*lag) % P
                        multiplier += zp + inv(zp)
                    a0 = sum(z(u)*plain[u] for u in units)
                    a1 = sum(z(u)*probe[u] for u in units)
                    b0 = sum(inv(z(u))*mirror[u] for u in units)
                    check((a1-a0*multiplier) % P == 0, 'mixed transform')
                    total += a0*multiplier*b0
                check(total % P == left, 'polarized unit Parseval')
    check(len(witnessed) == 2, 'induced witnesses')
    return sorted(witnessed)


def verify():
    edge = 0
    for p, h, k in product((2, 3, 5, 11), (F(0), F(1, 3), F(-1, 2)), (0, 1, 2, 7)):
        z = F(1, p)
        a = [F(1), h]
        for _ in range(k):
            a.append(h*a[-1]-z*a[-2])
        sq = sum(a[i]**2 for i in range(k+1))
        cross = sum(a[i]*a[i+1] for i in range(k+1))
        check((1+z)*cross == h*sq+z*a[k]*a[k+1], 'Euler edge')
        edge += int((1+z)*cross != h*sq)
    check(edge > 0, 'terminal effect')
    for n in (2, 3, 5):
        for X in product((F(1, n), F(-1, n)), repeat=n):
            # Distinct labels by ordered enumeration vs Newton expansion.
            poly = [F(1)]
            for j in range(1, n+2):
                ps = [sum(t**i for t in X) for i in range(1, j+1)]
                poly.append(sum((-1)**i*ps[i]*poly[j-1-i] for i in range(j))/j)
                direct = F()
                for idx in permutations(range(n), j):
                    t = 1
                    for i in idx:
                        t *= X[i]
                    direct += t
                check(poly[j]*factorial(j) == direct, 'distinct product')
                if j == 2:
                    check(direct == sum(X)**2-sum(y*y for y in X), 'Wick centering')
    return tables()


# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__ == '__main__':
    print('Finite induced cases', verify())
    mutations('verify', [
        ('wrong time sign', 'root(8, t*lag)', 'root(8, -t*lag)'),
        ('unshifted positive side', '(y-lag) % 8', 'y % 8'),
        ('omit deletion center', 'multiplier = -8', 'multiplier = -8 if d % p else 0'),
        ('missing unit size', 'left = len(units)*sum', 'left = sum'),
        ('truncated Euler identity', 'z*a[k]*a[k+1]', '0*a[k]*a[k+1]'),
        ('repeated prime', 'sum(X)**2-sum(y*y for y in X)', 'sum(X)**2'),
        ('unordered weight', 'poly[j]*factorial(j)', 'poly[j]'),
    ])
    print('PASS joint shifts, cofactor deletion, Euler edges and distinct products')
