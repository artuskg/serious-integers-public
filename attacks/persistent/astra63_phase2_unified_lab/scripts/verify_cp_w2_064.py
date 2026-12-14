#!/usr/bin/env python3
"""CP-W2-064. Exact reflection, pole cancellation and strip margins."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def reflection():
    phases = (1, 1j, -1, -1j)
    # Finite Mellin exponent model. A height displacement shifts direct
    # labels by +r in y and opposite labels by -r inside the reflected frame.
    seq = [1+2j, -3j, 4-1j, -2+1j]
    q = [1, 4, 5, 2]
    for root, y, c, r in product(phases, range(4), range(4), range(4)):
        target = root*sum(a.conjugate()*q[(n-c+y+r) % 4]
                          for n, a in enumerate(seq))
        rhs = 0j
        for z in phases:
            gamma = sum(u*z**h for h, u in enumerate(q))
            dual = sum(a.conjugate()*z**(-n) for n, a in enumerate(seq))
            mirror = z**(c-y-r)
            rhs += root*gamma*dual*mirror
        check(rhs == 4*target, 'orientation of reflected contour')


def pole_data():
    # Divisor labels are multiplicities of two local polynomials.
    plus = {-5: 2, -3: 1, 0: 2, 1: 1, 2: 3, 8: 4}
    minus = {-5: 1, -3: 3, 0: 2, 2: 1, 3: 1, 8: 6}
    nodes = set(plus) | set(minus)
    net = {v: plus.get(v, 0)-minus.get(v, 0) for v in nodes}
    poles = {v for v in nodes if net[v] < 0}
    check(poles == {-3, 3, 8}, 'net pole set')
    for r in (1, 2):
        omitted = {x for x in range(-9, 10) if any(abs(x-v) <= r for v in poles)}
        expected = set()
        for v in (-3, 3, 8):
            expected.update(range(max(-9, v-r), min(9, v+r)+1))
        check(omitted == expected, 'closed pole neighborhoods')
    for x in (F(1, 3), F(-1, 2), F(10, 9)):
        actual = F(1)
        reduced = F(1)
        for v in nodes:
            actual *= (x-v)**plus.get(v, 0)/(x-v)**minus.get(v, 0)
            reduced *= (x-v)**net[v]
        check(actual == reduced, 'cancelled divisor identity')


def margins():
    # S=log L, with B=L/S. Normalize all horizontal lengths by L.
    for budget in (8, 16, 40):
        h = budget+10
        for S in (1024, 2048, 4096):
            w = h*S
            rho = S**5
            # Enough room for a damped rectangle on either inner crossing.
            check(F(rho, 8*w) > 3*S, 'strip damping exponent')
            scaled_distance = F(rho, 2*S)
            check(F(7*S*S, 1)/scaled_distance <= F(1, S),
                  'Gevrey derivative trade')
            hd = 1 << (S.bit_length()-1)
            ranges = [(0, F(2, hd), hd)]
            j = hd//2
            while j:
                ranges.append((F(1, j), F(2, j), j))
                j //= 2
            for idx, (a, b, degree) in enumerate(ranges):
                check(b*degree <= 2, 'primitive sieve length')
                if idx:
                    check(ranges[idx-1][1] == a, 'band continuity')
                    check(2*degree*a*w >= (budget+4)*S, 'damped band tail')
            check(ranges[-1][1] >= 1, 'terminal band')


def verify():
    reflection()
    pole_data()
    margins()
    return 'reflected log height, cancelled locations, vertical and horizontal scales'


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
        ('opposite shift reversed', 'mirror = z**(c-y-r)', 'mirror = z**(c-y+r)'),
        ('root conjugated', 'rhs += root*gamma', 'rhs += root.conjugate()*gamma'),
        ('raw denominator', 'net[v] < 0', 'v in minus'),
        ('open neighborhoods', 'abs(x-v) <= r', 'abs(x-v) < r'),
        ('too narrow horizontal reach', 'rho = S**5', 'rho = S**3'),
        ('overlong first moment', 'F(2, hd), hd', 'F(2, hd), 2*hd'),
        ('insufficient log shift', 'h = budget+10', 'h = 1'),
    ])
    print('PASS CP-W2-064 finite controls')
