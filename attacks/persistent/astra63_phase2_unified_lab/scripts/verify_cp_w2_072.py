#!/usr/bin/env python3
"""CP-W2-072. Missing prime phases and shifted analytic squares over a cube."""
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def sq(z):
    return int(z.real)**2 + int(z.imag)**2


def weight(a):
    return max(0, 6-a)**2


def tests():
    sizes = (1, 2, 3, 4)
    coeff = (1, -2, 3, -1)
    z = (1j, -1, 1, -1j)
    phases = (1, -1, 1j, -1j)
    def wave(values, shift):
        val = 0j
        for bits in product((0, 1), repeat=len(values)):
            total = shift + sum(i*b for i, b in zip(sizes, bits))
            val += weight(total)*prod(
                a*w if b else 1 for a, w, b in zip(coeff, values, bits))
        return val
    overlap = False
    witnessed = False
    for conductor in range(16):
        for cofactor in (0, 3, 4, 9):
            deleted = conductor | cofactor
            absent = [i for i in range(4) if deleted >> i & 1]
            overlap |= bool(conductor & cofactor) and bool(cofactor & ~conductor)
            left = 0
            for new in product(phases, repeat=len(absent)):
                values = list(z)
                for i, w in zip(absent, new):
                    values[i] = w
                left += sq(wave(values, 0))
            left = F(left, 4**len(absent))
            surviving = [0 if i in absent else w for i, w in enumerate(z)]
            rhs = 0
            for choose in product((0, 1), repeat=len(absent)):
                active = [i for i, a in zip(absent, choose) if a]
                shift = sum(sizes[i] for i in active)
                price = prod(coeff[i]**2 for i in active)
                rhs += price*sq(wave(surviving, shift))
            basic = sq(wave(surviving, 0))
            check(left == rhs, 'phase extension equals shifted squares')
            check(left >= basic, 'nonnegative deleted correction')
            witnessed |= left > basic
    check(overlap and witnessed, 'overlap and missing phase witnesses')


def divisors():
    primes = (2, 3, 5, 7, 11, 13)
    for n in range(1, 100):
        pset = [p for p in primes if n % p == 0]
        for a in (1, 4, 9):
            val = prod(F(p, p-1)**a for p in pset)
            cost = sum(prod((F(p, p-1)**a-1) if b else 1 for p, b in zip(pset, bits))
                       for bits in product((0, 1), repeat=len(pset)))
            check(cost == val, 'squarefree divisor expansion')
        check(prod(1+F(4, p) for p in pset) <= prod(F(p, p-1)**4 for p in pset),
              'missing labels harmonic budget')


def verify():
    tests()
    divisors()
    return 'phase completion, overlap and harmonic factors'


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
        ('ignored cofactor', '0 if i in absent else w', '0 if (conductor >> i) & 1 else w'),
        ('lost smooth displacement', 'wave(surviving, shift)', 'wave(surviving, 0)'),
        ('lost square weight', 'prod(coeff[i]**2 for i in active)',
         'prod(abs(coeff[i]) for i in active)'),
        ('incorrect volume average', '4**len(absent)', '2**len(absent)'),
        ('wrong harmonic exponent', 'F(p, p-1)**4 for p in pset',
         'F(p, p-1)**2 for p in pset'),
    ])
    print('PASS CP-W2-072 finite controls')
