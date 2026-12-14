#!/usr/bin/env python3
"""CP-W2-058 small models for path restriction, marks and harmonic support."""
from itertools import product
from fractions import Fraction as F
from math import comb
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise AssertionError(reason)


def restriction(n, cut, gap):
    direct = sum(max([sum(path[:r]) for r in range(cut, n+1)]) <= -gap
                 for path in product((-1, 1), repeat=n))
    count = 0
    # Partition by the position at the cut. Reflect after the forbidden level.
    end = n-cut
    for u in range(cut+1):
        x = 2*u-cut
        if x > -gap:
            continue
        threshold = -gap-x+1
        bad = sum(comb(end, i)*(int(2*i-end >= threshold)+int(2*i-end > threshold))
                  for i in range(end+1))
        count += comb(cut, u)*(2**end-bad)
    check(direct == count, 'negative suffix count')
    return direct


def angles():
    # Frequencies on the eight-point circle. Signs give complex cancellation.
    # Squared norms in Q(sqrt(2)) via integer counting of pairs.
    n = 8
    for coeff in product((-1, 0, 1), repeat=4):
        norms = []
        for t in range(n):
            u = v = 0
            for j, a in enumerate(coeff):
                for k, b in enumerate(coeff):
                    r = (t*(j-k)) % n
                    u += a*b*(1, 0, 0, 0, -1, 0, 0, 0)[r]
                    v += a*b*(0, 1, 0, -1, 0, -1, 0, 1)[r]
            norms.append((u, v))
        total = sum(a*a for a in coeff)
        check(sum(u for u, v in norms) == n*total and sum(v for u, v in norms) == 0,
              'angular Parseval')
        selected = sum(1 for u, v in norms if 2*u+min(2*v, v) > 8)
        check(4*selected <= n*total, 'adaptive angular budget')


def verify():
    counts = [restriction(10, j, 2) for j in (1, 2, 4, 7, 10)]
    check(counts[0] == 0 and 0 < counts[1] < counts[-1], 'accessible path')
    # Odd endpoints can land on the forbidden level -1, unlike even ones.
    check(restriction(9, 4, 2) > 0, 'strict threshold parity')
    # All subsets of marks for the energy inequality, including the empty set.
    N = 8
    for mask in product((0, 1), repeat=N):
        for cut in (1, 3, N):
            j = max([cut]+[r for r in range(cut+1, N+1) if mask[r-1]])
            check(not any(mask[j:]) and (j == cut or mask[j-1]), 'last marked index')
            for delta in (-2, 0, 1):
                prefix = F(2)**(2*(j+delta))
                suffix = F(2)**(N-2*j)
                check(prefix*suffix == F(2)**(N+2*delta), 'cell mass exponent')
    # Normalize linear log combinations before and after the two tilts.
    for c in (F(-1), F(-1, 2), F(0), F(1, 3), F(1)):
        for w in (1, 2):
            difference = (2*w*w+2*w*w*c)/4-1
            target = -(1-c)/2 if w == 1 else 1+2*c
            check(difference == target, 'tilt covariance')
    angles()
    return counts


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
    print('Exact negative suffix paths', verify())
    mutations('verify', [
        ('lost first height', 'threshold = -gap-x+1', 'threshold = -gap-x'),
        ('strict boundary', 'int(2*i-end > threshold)', 'int(2*i-end >= threshold)'),
        ('first mark', 'j = max([cut]', 'j = min([cut]'),
        ('missing cell length', 'N-2*j', 'N-j'),
        ('drop mixed covariance', '2*w*w+2*w*w*c', '2*w*w'),
        ('opposite angular sign', 't*(j-k)', 't*(j+k)'),
    ])
    print('PASS path, adaptive angular support and tilt tests')
