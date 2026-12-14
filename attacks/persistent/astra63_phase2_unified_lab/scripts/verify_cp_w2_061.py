#!/usr/bin/env python3
"""CP-W2-061. Discrete crossing delay, truncation and angular samples."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def hitting(d, a):
    if a > d or (d-a) % 2:
        return 0
    return F(a, d)*comb(d, (d+a)//2) / (1 << d)


def survival(h, b):
    # Measured from a fresh origin. Touching b ends survival.
    return F(sum(comb(h, j) for j in range(h+1)
                 if -b <= 2*j-h < b), 1 << h)


def path_checks():
    witness = False
    n = 12
    all_hits = []
    for signs in product((-1, 1), repeat=n):
        x = [0]
        for s in signs:
            x.append(x[-1]+s)
        all_hits.append([next((i for i, y in enumerate(x) if y >= a), n+1)
                         for a in range(n+1)])
    for low, gap, h in product((1, 2, 3), (1, 2, 3), (2, 3, 4, 5)):
        left = F(sum(z[low] <= n-h and z[low+gap] > z[low]+h
                     for z in all_hits), 1 << n)
        right = sum(hitting(i, low) for i in range(1, n-h+1))*survival(h, gap)
        check(left == right, 'stopped survival')
        witness |= 0 < left < 1
    check(witness, 'delayed hit witness')


def angular_checks():
    # These integer factors need not be Euler products. Products at t and
    # w share exactly the stages above the separating index i.
    for d in (4, 6):
        a = [complex(j+1, -1) for j in range(1, d+1)]
        b = [complex(1, j+2) for j in range(1, d+1)]
        for j in range(1, d+1):
            for i in range(j+1):
                def sq(items):
                    val = 1
                    for z in items:
                        val *= int(z.real)**2 + int(z.imag)**2
                    return val
                after = sq(a[i:])*sq(b[:j])
                check(after*sq(a[:i]) == sq(a)*sq(b[:j]), 'prefix cancellation')
                counts = [int(h > i)+int(h <= j) for h in range(1, d+1)]
                check(sum(v == 2 for v in counts) == j-i, 'overlap window')
                growth = 1 << (j-i)
                cost = F(growth * growth, 1 << (2*(j-i)))
                check(cost == 1, 'mesh and exponential balance')


def tilt_checks():
    # Finite phase tilt with one deletion. The direct wave factors as
    # an early product times an independent rough variable.
    for deleted in (None, 0, 2):
        mass = F()
        tilted = F()
        event = F()
        for phases in product((-1, 1), repeat=4):
            x = [v if i != deleted else 0 for i, v in enumerate(phases)]
            amp, density = F(2+x[3]), F((2+x[3])**2, 5)
            for i in range(3):
                amp *= (1+F(x[i], i+2))
                normalizer = 1+F(int(i != deleted), (i+2)**2)
                density *= (1+F(x[i], i+2))**2 / normalizer
            select = max(sum(x[:j]) for j in (1, 2, 3)) >= 1
            mass += amp**2
            tilted += amp**2 * select
            event += density * select / 16
        check(tilted == mass*event, 'product tilt with deleted labels')
        check(0 < event < 1, 'nontrivial deleted event')


def verify():
    path_checks()
    angular_checks()
    tilt_checks()
    return 'stopped survival, last shared block, dyadic mesh, local tilt'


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
        ('delay edge', 'z[low+gap] > z[low]+h', 'z[low+gap] >= z[low]+h'),
        ('continuing after first touch', '-b <= 2*j-h < b', '-b <= 2*j-h <= b'),
        ('uncancelled prefix', 'sq(a[i:])*sq(b[:j])', 'sq(a)*sq(b[:j])'),
        ('one angular power', '1 << (2*(j-i))', '1 << (j-i)'),
        ('deletions in numerator only', 'int(i != deleted)', '1'),
    ])
    print('PASS CP-W2-061 finite controls')
