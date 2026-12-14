#!/usr/bin/env python3
"""CP-W2-073. Phase extension, unequal windows and the two off-axis parities."""
from itertools import product
from pathlib import Path
from math import prod


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def norm(z):
    return int(z.real)**2 + int(z.imag)**2


def check_opening():
    # Heights are taken modulo four with nonconstant weights. Linear
    # polynomials in a parameter model the value and first derivative.
    ell = (1, 2, 3)
    coeff = (1, -2, 1)
    b = (1, -1, 3, 2)
    phase = (1j, -1j, -1)
    masks = list(product((0, 1), repeat=3))
    def length(a):
        return sum(h*k for h, k in zip(ell, a))
    def amp(a):
        return prod(x for k, x in zip(a, coeff) if k)*max(0, 5-length(a))
    def hat(values, t):
        return sum(z*1j**(-t*y) for y, z in enumerate(values))
    for deleted in range(8):
        hidden = [i for i in range(3) if deleted >> i & 1]
        squares = []
        for t in range(4):
            value = 0
            for ph in product((1, -1, 1j, -1j), repeat=len(hidden)):
                z = list(phase)
                for i, u in zip(hidden, ph):
                    z[i] = u
                value += norm(sum(amp(a)*1j**(-t*length(a))*prod(
                    x for x, flag in zip(z, a) if flag) for a in masks))
            check(value % 4**len(hidden) == 0, 'hidden average denominator')
            squares.append(value//4**len(hidden))
        for parity in (1, -1):
            for s in (0, 1, -1):
                direct = [w*((1+parity)*(y+1j)+(1-parity)*s*(1-y*1j))
                          for y, w in enumerate(b)]
                dual = [w*((1+parity)*(2-1j*y)-(1-parity)*s*(3+y))
                        for y, w in enumerate(b)]
                left = 0j
                for a, d in product(masks, repeat=2):
                    if any(a[i] != d[i] for i in hidden):
                        continue
                    lag = length(a)-length(d)
                    z = prod(phase[i]**(a[i]-d[i]) for i in range(3))
                    left += amp(a)*amp(d)*sum((z*direct[(y-lag) % 4]).conjugate()*dual[y]
                                              for y in range(4))
                right = sum(squares[t]*hat(direct, t).conjugate()*hat(dual, t)
                            for t in range(4))
                check(4*left == right, 'displaced square transform')
                if parity == -1:
                    check(bool(left) == bool(s), 'wrong parity appears off axis')


def sign_profiles():
    for e, parity, h, r in product((0, 1), (1, -1), range(4), (0, 1)):
        p = parity*(-1)**e
        pos = 1j**h
        neg = 1j**(-h)
        for side in (1, -1):
            direct = (pos if side == 1 else neg)*(side*1j)**r
            mirror = (neg if side == 1 else pos)*(-side*1j)**r
            value = direct+p*mirror
            inverse = mirror+p*direct
            check(inverse == p*value, 'two parity projection')
            if h == 0:
                check(value == (side*1j)**r*(1+p*(-1)**r), 'axis derivative parity')


def verify():
    check_opening()
    sign_profiles()
    return 'averaged missing labels with both unequal windows and axis derivative parity'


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
        ('wrong lag', 'lag = length(a)-length(d)', 'lag = length(d)-length(a)'),
        ('marginalize missing primes separately', 'a[i] != d[i]', 'a[i] or d[i]'),
        ('conjugate time in symbol', '1j**(-t*length(a))', '1j**(t*length(a))'),
        ('wrong sign of displacement derivative', '(-side*1j)**r', '(side*1j)**r'),
        ('discard off-axis parity', '(1-parity)*s*(3+y)', '0*s*(3+y)'),
    ])
    print('PASS CP-W2-073 finite controls')
