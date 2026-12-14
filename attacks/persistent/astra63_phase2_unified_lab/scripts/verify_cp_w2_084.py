#!/usr/bin/env python3
"""CP-W2-084. Signed multiset smoothing, window budgets and bad-row order."""
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def transitions():
    # Finite convolution by an even mask of mass four, in quarter-turn units.
    kernel = {-1:1,0:2,1:1}
    sites = (-7,-2,1,2,9)
    values = range(-4,5)
    for signs in product((-1,0,1), repeat=len(sites)):
        pairs = list(zip(sites,signs))+[(1,1),(1,-1)]
        for t in values:
            def count(x):
                return sum(d for a,d in pairs if a<=x)
            smoothed = sum(c*count(t-u) for u,c in kernel.items())
            def H(x):
                return sum(c for u,c in kernel.items() if u<=x)
            fitted = prod(1j**(d*H(t-a)) for a,d in pairs)
            check(fitted==1j**smoothed,'cumulative step identity')
            check(fitted==prod(1j**(d*H(t-a)) for a,d in pairs if abs(a)<=5),
                  'complete exterior turns')
            for k in (0,1,2):
                label = 1j**(smoothed+k)
                residual = label*fitted.conjugate()
                check(abs(label-fitted)**2==abs(residual-1)**2,'bounded phase distance')
                check(residual==1j**k,'root phase orientation')


def observations():
    # The retained rows are fixed before choosing a proposed step list.
    window = range(-12,13)
    good = {-9,-8,-3,-1,0,1,2,6,8,9}
    error_sets = [{-7}, {2,10}, {-1,8}, set()]
    for bad in error_sets:
        length = {}
        for t in window:
            length[t] = sum(1 for v in (-1,0,1) if t+v in bad)
        check(sum(length.values())==3*len(bad),'sliding local error')
        surviving = sorted(t for t in good if length[t]==0)
        check(len(surviving)>=len(good)-3*len(bad),'per-list retention')
    # Compare harmonic, weighted and ordinary row masses with a bounded mask.
    rows = [(1,1,0),(2,2,3),(3,3,10),(4,4,0)]
    weighted = sum(F(n*w,16) for n,w,x in rows if x>=3)
    plain = sum(F(n,16) for n,w,x in rows if x>=3)
    check(weighted==F(13,16) and plain==F(5,16),'ordinary row weights')
    check(weighted<=3*plain,'bounded mask')


def verify():
    transitions()
    observations()
    return 'step convolution modulo turns, local test loss and row quantifiers'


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
    print('Verified',verify())
    mutations('verify',[
        ('wrong convolution direction in step','prod(1j**(d*H(t-a)) for a,d in pairs)','prod(1j**(d*H(a-t)) for a,d in pairs)'),
        ('retain exterior half turn','if abs(a)<=5','if abs(a)<=1'),
        ('reverse root phase','label*fitted.conjugate()','label.conjugate()*fitted'),
        ('omit window center','v in (-1,0,1)','v in (-1,1)'),
        ('keep harmonic weight','plain = sum(F(n,16)','plain = sum(F(n*w,16)'),
    ])
    print('PASS CP-W2-084 finite controls')
