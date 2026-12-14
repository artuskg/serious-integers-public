#!/usr/bin/env python3
"""CP-W2-067. Angular moment reproduction and diagonal prime weights."""
from fractions import Fraction as F
from math import comb
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def integral(k):
    return F(0) if k % 2 else F(2, k+1)


def legendre(j):
    row = [F(0)]*(j+1)
    for i in range(j//2+1):
        row[j-2*i] = F((-1)**i * comb(j, i)*comb(2*j-2*i, j), 2**j)
    return row


def reproducer(n):
    kernel = [F(0)]*(n+1)
    for j in range(n+1):
        poly = legendre(j)
        weight = F(2*j+1, 2)*poly[0]
        for i, c in enumerate(poly):
            kernel[i] += c*weight
    def moment(j):
        return sum(x*integral(i+j) for i, x in enumerate(kernel))
    for i in range(n+1):
        check(moment(i) == int(i == 0), 'axis reproduction')
    for i in range(1, n+1):
        value = sum((-1)**j*comb(i, j)*moment(j)*moment(i-j) for j in range(i+1))
        check(value == 0, 'pair of rotation angles')
    if n % 2 == 0:
        check(moment(n+2) != 0, 'first missed even moment')
        check(any(c < 0 for c in kernel), 'signed kernel needed')


def matched():
    # q plays the part of sqrt(p) in the local positive majorant.
    for q in (3, 7, 19):
        subtotal = 0
        for a, b in product((0, 1, -1, 2), repeat=2):
            def slot(c):
                if c == 2:
                    return 0, F(2, q*q)  # inactive center
                if c == 0:
                    return 0, F(1)
                return c, F(1, q)
            i, w = slot(a)
            j, v = slot(b)
            reduced = F(1, q**abs(i-j))
            term = w*v*reduced
            if a or b:
                check(term <= F(4, q*q), 'two inverse roots per present prime')
            subtotal += term
        # Independently pair the reduced exponent classes.
        constant = 1+F(2, q*q)
        expect = constant**2 + 4*constant/F(q*q) + F(2, q*q) + F(2, q**4)
        check(subtotal == expect, 'local coincidence pattern')


def products():
    for left, right in (([2, 3], [5, 7]), ([3], []), ([], [5, 7])):
        a, b = F(1), F(1)
        for p in left:
            a *= p
        for p in right:
            b *= p
        ratio = b/a
        for s in (F(-1, 5), F(0), F(2, 3)):
            # e^y = 11. D/R multiplies the displacement and
            # divides the direct log height scale.
            direct_scale = F(11)/ratio
            check(s/direct_scale == ratio*s/11, 'angle height dilation')
            check(direct_scale*ratio == 11, 'translated window scale')


def verify():
    for n in (2, 3, 6, 11, 18):
        reproducer(n)
    matched()
    products()
    return 'signed rotation kernels, offset covariance and local diagonal costs'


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
        ('normalization error', 'F(2*j+1, 2)', 'F(2*j+1, 1)'),
        ('discarded negative coefficients', 'c*weight', 'abs(c*weight)'),
        ('lost reduced ratio', 'q**abs(i-j)', 'q**0'),
        ('missed center price', 'F(2, q*q)  # inactive', 'F(2, q)  # inactive'),
        ('inverse height', 'F(11)/ratio', 'F(11)*ratio'),
    ])
    print('PASS CP-W2-067 finite controls')
