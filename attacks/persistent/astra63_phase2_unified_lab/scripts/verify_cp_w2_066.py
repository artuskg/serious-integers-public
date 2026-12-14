#!/usr/bin/env python3
"""CP-W2-066. Exact slot algebra with an auxiliary height and support costs."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def branches(a, c, t, h, z, C, A, E, G):
    b, d, q = 1/a, 1/c, 1/t
    W = (h*C-(b+z*a)*A)/(b-z*z*a)
    U = (h*C-(d+z*c)*A)/(d-z*z*c)
    left = b*q*(A+U+W+E) + a*t*(A-z*(U+W)+G) - 2*h*C
    # Exact residual after substitution for the principal pairing A.
    small = -z*(a+b*c*c)*A + (-z+z*z)*a*W + (-z*a+z*z*b*c*c)*U
    corr = -z*a*a*A + z*z*a*a*W
    small += (a-b)*corr + b*(q-1)*corr + a*(t-1)*(corr-z*(U+W))
    main = h*(b*c+q+a*a*t-3)*C + b*(q-1)*U + (b-a*t)*W
    return left, (main, b*q*E, a*t*G, small)


def test_slots():
    mixed = []
    for p in (5, 7, 11):
        for a, c, t in product((F(1), F(3, 2), F(1, 2)), repeat=3):
            for h in (F(-2, p), F(3, p)):
                left, right = branches(a, c, t, h, F(1, p), F(7), F(-1), F(5), F(-2))
                check(left == sum(right), 'translated identity')
                if a == c == t == 1:
                    check(right[0] == 0, 'stationary smooth remainder')
                if (a, c, t, h) == (F(3, 2), F(1, 2), F(3, 2), F(3, p)):
                    mixed.append((left, right))
    value = F(1)
    for x, _ in mixed:
        value *= x
    comp = F()
    for terms in product(*(y for _, y in mixed)):
        factor = F(1)
        for t in terms:
            factor *= t
        comp += factor
    check(comp == value and len(mixed) == 3, 'distinct tensor expansion')


def test_differences():
    # A k-fold finite difference of a degree < k joint profile vanishes.
    for k in range(1, 7):
        expected = 1
        for j in range(1, k+1):
            expected *= j*(j+2)
        for degree in range(k+1):
            s = F()
            for mask in product((0, 1), repeat=k):
                shift = sum(bit*(i+3) for i, bit in enumerate(mask))
                s += (-1)**(k-sum(mask))*(F(1, 2)+shift)**degree
            check(s == (0 if degree < k else expected), 'difference degree')


def test_support():
    primes = [5, 7, 11]
    for flags in product('CUWE', repeat=3):
        H = {p for p, f in zip(primes, flags) if f in 'UE'}
        J = {p for p, f in zip(primes, flags) if f in 'WE'}
        check(H & J == {p for p, f in zip(primes, flags) if f == 'E'}, 'paired support')
        check(H | J == {p for p, f in zip(primes, flags) if f != 'C'}, 'single support')


def verify():
    test_slots()
    test_differences()
    test_support()
    return 'two translated height variables, auxiliary shift, tensor and levels'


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
        ('wrong auxiliary sign', 'b*q*(A+U+W+E)', 'b*t*(A+U+W+E)'),
        ('missing principal correction', 'b*c+q+a*a*t-3', 'b*c+q+a*a*t-2'),
        ('lost single side', 'b*(q-1)*U', 'b*(q-1)*W'),
        ('lost small correction', '(a-b)*corr', '0*corr'),
        ('omitted one step', 'sum(bit*(i+3)', 'sum(bit*(i+2)'),
        ('paired slot charged on one side', "f in 'UE'", "f in 'U'"),
    ])
    print('PASS CP-W2-066 finite controls')
