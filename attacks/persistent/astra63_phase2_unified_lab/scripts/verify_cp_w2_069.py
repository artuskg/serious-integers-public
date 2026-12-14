#!/usr/bin/env python3
"""CP-W2-069 finite check of two displaced windows in the signed opening."""
from itertools import product, combinations
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def shift(values, lag):
    return [values[(k-lag) % 4] for k in range(4)]


def hat(values, j):
    return sum(x*1j**(-i*j) for i, x in enumerate(values))


def cofactor(values):
    coeff = [(1+1j, 0), (-2j, 1), (3-1j, 2), (-2+1j, 3)]
    return [sum(c*values[(k-lag) % 4] for c, lag in coeff) for k in range(4)]


def opening():
    b = [1, -2, 3, 1]
    u = [1j, -3, 2-1j, 4]
    v = [1+2j, 4, -1j, -2]
    first = [x*y for x, y in zip(b, cofactor(u))]
    second = [x*y for x, y in zip(b, cofactor(v))]
    invalid = False
    for deletion in (0, 1, 2, 3, 4, 5, 7):
        z = [0j if deletion & (1 << k) else c for k, c in enumerate((1j, -1, -1j))]
        for degree in range(4):
            left = 0j
            wrong = 0j
            rhs = 0j
            for n in range(degree+1):
                for inds in combinations(range(3), n):
                    for assignment in product((-1, 0, 1), repeat=n):
                        multiplier, delta = 1, 0
                        for k, direction in zip(inds, assignment):
                            delta += direction*(k+1)
                            if not direction:
                                multiplier *= k+3
                            else:
                                multiplier *= -(k+1)*(z[k] if direction == 1 else z[k].conjugate())
                        # Independently recover the physical product at shifted indices.
                        for y in range(4):
                            d = cofactor(u)[(y-delta) % 4]
                            window = b[(y-delta) % 4]
                            left += (multiplier*window*d).conjugate() * second[y]
                            wrong += (multiplier*b[y]*d).conjugate() * second[y]
                    for t in range(4):
                        symbol = 1
                        for k in inds:
                            arg = z[k]*1j**(-t*(k+1))
                            symbol *= (k+3)-2*(k+1)*arg.real
                        rhs += symbol*hat(first, t).conjugate()*hat(second, t)
            check(4*left == rhs, 'translated Parseval')
            invalid |= 4*wrong != rhs
    check(invalid, 'noncommuting window witness')


def inverse_heights():
    # Exact frequency orientation of a direct and an opposite profile.
    b = [3, 0, 1, -1]
    q = [1, -2j, 3, 4+2j]
    for t, n, c, lag in product(range(4), repeat=4):
        direct = [b[y]*q[(n+lag-y) % 4] for y in range(4)]
        mirror = [b[y]*q[(n-c+y-lag) % 4] for y in range(4)]
        factor = 1j**(-t*lag)
        d = factor*1j**(-t*n)*sum(q[x]*1j**(t*x)*b[(n+lag-x) % 4] for x in range(4))
        m = factor*1j**(t*(n-c))*sum(q[x]*1j**(-t*x)*b[(c+lag+x-n) % 4] for x in range(4))
        check(hat(direct, t) == d, 'direct log profile')
        check(hat(mirror, t) == m, 'opposite log profile')


def verify():
    opening()
    inverse_heights()
    return 'two-window signed opening, deletions and reflected cofactor times'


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
        ('window held fixed', 'window = b[(y-delta) % 4]', 'window = b[y]'),
        ('wrong frequency phase', '1j**(-t*(k+1))', '1j**(t*(k+1))'),
        ('deleted center', 'symbol *= (k+3)-', 'symbol *= (k+3)*int(bool(z[k]))-'),
        ('opposite sign in direct profile', 'b[(n+lag-x) % 4]', 'b[(n+lag+x) % 4]'),
        ('mirror conjugated time', 'factor*1j**(t*(n-c))', 'factor*1j**(-t*(n-c))'),
        ('cofactor phase reversed', 'factor = 1j**(-t*lag)', 'factor = 1j**(t*lag)'),
    ])
    print('PASS CP-W2-069 finite controls')
