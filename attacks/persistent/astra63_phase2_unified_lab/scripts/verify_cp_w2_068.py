#!/usr/bin/env python3
"""CP-W2-068. Exact local square, deletion and moment comparisons."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def local():
    # The rational parameter h is the real normalized first coefficient.
    for q, x, deleted in product((3, 5, 11, 23), (F(-2), F(0), F(3, 2)), (False, True)):
        z = F(1, q*q)
        h = x/q
        c = h*h
        for cosine in (F(-1), F(-1, 3), F(0), F(3, 5), F(1)):
            b = 0 if deleted else h
            symbol = 1+2*c-2*(1+z)*b*cosine
            square = (1+c)*(1-2*b*cosine+b*b)
            err = (-c if deleted else c*c + 2*(z-c)*h*cosine)
            check(square-symbol == err, 'exact square difference')
            check(abs(err) <= (4*z if deleted else 32*z/q), 'summable difference')
        # Direct convolution with the first-order inverse, including a
        # nonzero determinant and internal prime powers.
        v = [F(1), h]
        for _ in range(8):
            v.append(h*v[-1]-z*v[-2])
        u = [v[0]]+[v[j]-b*v[j-1] for j in range(1, len(v))]
        check(u[1] == (h if deleted else 0), 'first harmonic removal')
        if not deleted:
            check(all(u[j] == -z*v[j-2] for j in range(2, len(v))), 'higher powers retained')


def subsets(x, degree):
    total = F()
    for j in range(degree+1):
        for group in combinations(x, j):
            val = F(1)
            for w in group:
                val *= w
            total += val
    return total


def direct():
    ds = (F(1, 3), F(2, 5), F(-1, 7), F(3, 11))
    for mask in range(1 << len(ds)):
        b = [F(0) if mask >> j & 1 else w for j, w in enumerate(ds)]
        for k in range(1, 5):
            # Squarefree degree truncation tested by independent sign
            # averaging. Real signs suffice for multilinear squares here.
            val = sum(subsets([v*z for v, z in zip(b, signs)], k)**2
                      for signs in product((-1, 1), repeat=len(b))) / (1 << len(b))
            expected = subsets([w*w for w in b], k)
            check(val == expected, 'deleted multilinear norm')
        if not mask:
            prefix = subsets([w*w for w in ds], len(ds))
            tilted = F(1)
            for w in ds:
                tilted *= 1+w*w
            check(tilted == prefix, 'normalization for full product')


def fourth():
    # Exact exponents of the rough fourth moment, normalized by B^2.
    for s in (3, 4):
        L = s**250
        B = L//s
        lower = s**8
        upper = B//s**200
        H = upper//lower
        cost = F(H**2*(L//H)**4, B**2)
        check(cost == s**420, 'normalized fourth power')


def verify():
    local()
    direct()
    fourth()
    return 'deleted constants, inverse recurrence, squarefree norms, fourth power'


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
        ('deleting the center', '1+2*c-2*', '1+2*b*b-2*'),
        ('missing local normalization', 'square = (1+c)*', 'square = (1+0*c)*'),
        ('lost ratio correction', '2*(1+z)*b', '2*b'),
        ('forgot residual determinant', 'h*v[-1]-z*v[-2]', 'h*v[-1]'),
        ('truncated analytic factor early', 'for v, z in zip(b, signs)], k)',
         'for v, z in zip(b, signs)], k-1)'),
        ('wrong band length', 'upper = B//s**200', 'upper = L//s**200'),
    ])
    print('PASS CP-W2-068 finite controls')
