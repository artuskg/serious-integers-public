#!/usr/bin/env python3
"""CP-W2-071. Local norm, support marker and the zero-shift principal term."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def norm_tests():
    for a, b, u, v in product((F(0), F(1, 21), F(1)), (F(0), F(1, 2)),
                              (F(0), F(1, 17), F(2)), (F(0), F(1, 6), F(3))):
        # Matrix with rows H and columns J. Test L^2 I - M^T M >= 0.
        bound = 1+a+4*(u*u+v*v)
        aa = bound**2 - (1+a)**2 - u*u
        bb = bound**2 - v*v - b*b
        cc = (1+a)*v + b*u
        check(min(aa, bb) >= 0 and aa*bb >= cc*cc, 'local contraction')
    # Products of independent levels distinguish sup from L1 on paired slots.
    e = [F(1, 2), F(1, 3), F(1, 7), F(1, 13)]
    diag = []
    for bits in product((0, 1), repeat=len(e)):
        w = F(1)
        for x, bit in zip(e, bits):
            w *= x if bit else 1
        diag.append(w)
    check(max(diag[1:]) == max(e) < sum(e), 'paired support norm')


def algebra():
    for p, x in product((5, 17, 37), (F(0), F(1, 2), F(2))):
        z = F(1, p)
        h2 = x*x*z
        value = (1+h2)*(1+h2-2*h2/(1+z))
        diff = (2*h2*z-h2*h2+h2*h2*z)/(1+z)
        check(value-1 == diff, 'quadratic principal bias')
        check(abs(diff) <= 32*z*z, 'summable principal error')
    band = [1, 3, 5, 7]
    budget = 7
    support = set()
    for flags in product(('0', '+', '-', 'b'), repeat=len(band)):
        plus = sum(p for p, a in zip(band, flags) if a in ('+', 'b'))
        minus = sum(p for p, a in zip(band, flags) if a in ('-', 'b'))
        active = sum(p for p, a in zip(band, flags) if a in ('+', '-'))
        shared = sum(p for p, a in zip(band, flags) if a == 'b')
        check(plus+minus == active+2*shared, 'total active length')
        if max(plus, minus) <= budget:
            check(active <= 2*budget, 'finite product cutoff')
            support.add(active)
    check(max(support) > budget, 'two independent cutoffs')


def transfer():
    # Kronecker matrix tested against independently expanded choices.
    for a, b in product(range(4), repeat=2):
        data = [(F(1), F(1, 7), F(1, 9), F(1, 4)),
                (F(1), F(2, 7), F(1, 5), F(1, 3))]
        val = F(1)
        for i, (c, u, w, e) in enumerate(data):
            row = (a >> i) & 1
            col = (b >> i) & 1
            val *= ((c, w), (u, e))[row][col]
        total = F(0)
        for i, j in product(range(4), repeat=2):
            h = int(i in (1, 3))+2*int(j in (1, 3))
            k = int(i in (2, 3))+2*int(j in (2, 3))
            if (h, k) == (a, b):
                total += data[0][i]*data[1][j]
        check(total == val, 'support tensor')


def verify():
    norm_tests()
    algebra()
    transfer()
    return 'two-state norm, support tensor, smooth joint length and principal bias'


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
        ('lost quadratic cost', '4*(u*u+v*v)', '0*(u*u+v*v)'),
        ('paired dimension scaled up', 'b*b\n        cc', '9*b*b\n        cc'),
        ('removed local index', '2*h2/(1+z)', '2*h2'),
        ('erased shared power', "if a in ('+', 'b')", "if a == '+'"),
        ('swapped single sides', '((c, w), (u, e))', '((c, u), (w, e))'),
    ])
    print('PASS CP-W2-071 finite controls')
