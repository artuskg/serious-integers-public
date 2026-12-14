#!/usr/bin/env python3
"""CP-W2-065. Packing, covered energy and sign of the path endpoint."""
from itertools import combinations
from fractions import Fraction as F
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def choose(points, rho):
    chosen = []
    for x in sorted(points):
        if not chosen or x-chosen[-1] > rho:
            chosen.append(x)
    return chosen


def packing():
    points = range(10)
    for mask in range(1 << len(points)):
        active = [x for x in points if (mask >> x) & 1]
        for rho in (1, 2, 3):
            chosen = choose(active, rho)
            possible = max(n for n in range(len(active)+1) if any(
                all(b-a > rho for a, b in zip(v, v[1:]))
                for v in combinations(active, n)))
            check(len(chosen) == possible, 'strict separated count')
            reaches = {t for t in range(-3, 13) if any(abs(x-t) <= rho for x in active)}
            covers = {t for t in range(-3, 13) if any(abs(x-t) <= 2*rho for x in chosen)}
            check(reaches <= covers, 'doubled cover')
            check(all(any(abs(x-t) <= rho for t in chosen) for x in active),
                  'maximality')
    check(choose([1, 1, 1, 4, 5], 1) == [1, 4], 'distinct locations')


def exponents():
    power = F(2)
    for heights in ((-5, -3, 1), (-2, 0, 3), (1, 4), (0, 2, 3, 7)):
        cells = {j: power**(-2*j) for j in heights}
        masses = {j: cells[j]*power**(2*j) for j in heights}
        check(all(x == 1 for x in masses.values()), 'endpoint compensation')
        low = min(heights)
        check(cells[low] <= sum(cells.values()) <= len(heights)*power**(-2*low),
              'infimum endpoint sign')
    for stages in ((5, 2, -1, -4), (3, -2, -7)):
        total = power**(-2*stages[0])
        for i in range(1, len(stages)):
            total *= power**(2*(stages[i-1]-stages[i]))
        check(total == power**(-2*stages[-1]), 'branch telescoping')


def verify():
    packing()
    exponents()
    # Model endpoints of the triple cells, with a margin for a pole.
    for width in (3, 8, 11):
        centers = [4*j*width for j in range(5)]
        triples = [(2*v-3*width, 2*v+3*width) for v in centers]
        for (x0, x1), (y0, y1) in zip(triples, triples[1:]):
            check(y0-x1 >= 2*width, 'separated triples')
            check(y1-y0 == x1-x0 == 6*width, 'triple width')
    return 'maximal packing, covered supports, endpoints and tree scaling'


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
        ('closed spacing', 'x-chosen[-1] > rho', 'x-chosen[-1] >= rho'),
        ('short cover', 'abs(x-t) <= 2*rho', 'abs(x-t) <= rho'),
        ('supremum in count', 'low = min(heights)', 'low = max(heights)'),
        ('wrong exponent', 'power**(-2*j)', 'power**(2*j)'),
        ('wrong branch sign', 'stages[i-1]-stages[i]', 'stages[i]-stages[i-1]'),
        ('insufficient geometric margin', '4*j*width', '3*j*width'),
    ])
    print('PASS CP-W2-065 finite controls')
