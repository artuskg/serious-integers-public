#!/usr/bin/env python3
"""CP-W2-070. Exact conditional Cauchy, interval coverage, exponent checks."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def cover(points, rho):
    chosen = []
    for x in sorted(set(points)):
        if not chosen or x-chosen[-1] > rho:
            chosen.append(x)
    intervals = sorted((x-rho, x+rho) for x in set(points))
    end = None
    length = 0
    for a, b in intervals:
        start = a if end is None else max(end, a)
        length += max(b-start, 0)
        end = b if end is None else max(end, b)
    return length, chosen


def packing():
    tight = False
    for mask in range(1 << 9):
        points = [i for i in range(9) if (mask >> i) & 1]
        for rho in (1, 2, 3):
            w, v = cover(points, rho)
            check(w <= 4*rho*len(v), 'closed tube cover')
            tight |= w == 4*rho*len(v) and w > 0
            check(cover(points+points, rho) == (w, v), 'multiplicity blindness')
    # Maximal interval packing need not require the factor four. A
    # nonoptimal maximal choice at the middle of three points can.
    w, _ = cover([-2, 0, 2], 2)
    check(w == 4*2, 'middle choice doubled radius')


def sq(x):
    return int(x.real)**2 + int(x.imag)**2


def inequalities():
    strict = False
    for beta in range(1, 6):
        for mask in range(1, 32):
            idx = [i for i in range(5) if mask >> i & 1]
            u = [i+1j*(2-i) for i in idx]
            r = [beta-i*1j for i in idx]
            c = sum(z.conjugate()*w for z, w in zip(u, r))
            energy = sum(sq(z) for z in u)
            loss = sum(sq(w) for w in r)
            fourth = sum(sq(z)**2 for z in u)
            check(sq(c) <= energy*loss, 'signed direct residual')
            check(sq(c)**2 <= len(idx)*fourth*loss**2, 'fourth power volume')
            strict |= sq(c) < energy*loss
    check(strict, 'orthogonal residual witness')
    # Exact lower bound saturated by a constant pair on the support.
    count, a, b = 5, 3, 4
    value = count*a*b
    fourth, loss = count*a**4, count*b**2
    check(F(value**4, fourth*loss**2) == count, 'support equality case')


def scales():
    for S in (5, 11, 19):
        L = S**500
        B = L//S
        rho = F(S**4, B)
        volume = F(1, S**420)
        lower = volume/(4*rho)
        check(lower == F(L, 4*S**425), 'spacing conversion')
        check(lower*rho == F(volume, 4), 'row threshold')
        check((S**210)**2 == S**420, 'fourth norm bookkeeping')


def verify():
    packing()
    inequalities()
    scales()
    return 'support Cauchy, actual tube union, multiplicity, log exponents'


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
    print('Verified', verify())
    mutations('verify', [
        ('halved maximal radius', 'w <= 4*rho*len(v)', 'w <= 2*rho*len(v)'),
        ('forgot support size', 'len(idx)*fourth*loss**2', 'fourth*loss**2'),
        ('lost squared residual', 'fourth*loss**2) == count', 'fourth*loss) == count'),
        ('wrong log width', 'B = L//S', 'B = L'),
        ('wrong power after Cauchy', 'volume = F(1, S**420)', 'volume = F(1, S**210)'),
    ])
    print('PASS CP-W2-070 finite controls')
