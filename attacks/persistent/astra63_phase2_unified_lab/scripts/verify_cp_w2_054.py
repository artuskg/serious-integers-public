#!/usr/bin/env python3
"""Finite tests of the two-sign identity. No limiting or automorphy checks."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise AssertionError(reason)


def geometry(p):
    # Points are [x:1] and [1:0]. Construct both root-group orbits.
    pts = list(range(p)) + [None]

    def move(x, a, b, c, d):
        s, t = (1, 0) if x is None else (x, 1)
        y, z = (a*s + b*t) % p, (c*s + d*t) % p
        return None if not z else y * pow(z, -1, p) % p

    for side in (0, 1):
        matrices = [(1, t*side, t*(1-side), 1) for t in range(p)]
        orbits = {frozenset(move(x, *g) for g in matrices) for x in pts}
        fixed = None if side else 0
        check(orbits == {frozenset([fixed]), frozenset(set(pts) - {fixed})},
              'projective double cosets')
        f = {x: F(1 if x == fixed else 0) - F(1, p+1) for x in pts}
        other = {x: f[move(x, 0, -1, 1, 0)] for x in pts}
        projected = {x: sum(other[move(x, *g)] for g in matrices)/p for x in pts}
        check(all(projected[x] == -f[x]/p for x in pts), 'opposite projection')
        check(sum(v*v for v in f.values()) == F(p, p+1), 'line norm')


def slot(p, t, h, r, s):
    # A rational orthogonal map from the right to the left two-plane.
    a, d = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    z = F(1, p)
    check(a*a+d*d == 1, 'orthogonal map')
    # Solve the two weighted slot equations with base components one.
    def solve(v):
        return (h-a*(v+z/v))/(d*(v-z*z/v))
    w, u = solve(r), solve(s)
    j, b = [1, w, -z*w], [1, -z*u, u]
    def v(x):
        return [a*x[0]+d*x[2], d*x[0]-a*x[2], x[1]]
    def vi(x):
        return [a*x[0]+d*x[1], x[2], d*x[0]-a*x[1]]
    def right(x):
        return [x[0], F(0), x[2]]
    def dot(x, y):
        return sum(i*k for i, k in zip(x, y))
    check(vi(v(j)) == j and v(vi(b)) == b, 'inverse substitution')
    check(r*vi(j)[0]+z/r*v(j)[0] == s*v(b)[0]+z/s*vi(b)[0] == h,
          'finite translated recurrences')
    plus, minus = dot(v(right(b)), j), dot(b, v(right(j)))
    bp, jp = b[1:], j[1:]
    shell1 = dot(v([0, 0, bp[1]]), [0, jp[0], 0])
    shell2 = dot([0, bp[0], 0], v([0, 0, jp[1]]))
    U, W = d*u, d*w
    original = r*plus+minus/r-2*h
    local = (r*shell1+shell2/r+h*(r/s+1/(r*r)-2)+(r-1/r)*W
             -z*(1/r+r/(s*s))*a
             +(-z/r+z*z*r/(s*s))*U+(-z+z*z)/r*W
             +(1/r-r)*(-z/(r*r)*a+z*z/(r*r)*W))
    check(original == local, 'transported polarization')
    if r == s == 1:
        check(plus+minus-2*h/(1+z) == shell1+shell2, 'untranslated center')
    return original, local, shell1, shell2, h, plus, minus


def verify():
    for p in (2, 3, 5, 7, 11):
        geometry(p)
        for t, h, r, s in product((F(1, 2), F(1), F(3)), (F(-1, 3), F(0), F(1, 2)),
                                  (F(1), F(3, 2)), (F(1), F(5, 4))):
            slot(p, t, h, r, s)
    # Nonzero residual at exact stationarity. Opposite orientation matters.
    ex = slot(3, F(1, 2), F(1, 2), F(1), F(1))
    check(ex[2]*ex[3] and ex[5] != ex[6], 'strict two-sign witness')
    zero = slot(2, F(1), F(0), F(1), F(1))
    check(zero[0] == 0 and zero[2] == zero[3] == 0, 'zero boundary')
    # Expand before the local cancellation over a non-product linear mixture.
    a1 = a2 = F(0)
    for scale, theta in ((1, F(1, 2)), (-3, F(2, 3))):
        data = [slot(p, theta, F(1, p), F(1), F(1)) for p in (2, 3, 5)]
        a1 += scale*sum(x*y*z for x, y, z in product(
            *[(u[5], u[6], -2*u[4]*p/(p+1)) for p, u in zip((2, 3, 5), data)]))
        a2 += scale*sum(x*y*z for x, y, z in product(*[u[2:4] for u in data]))
    check(a1 == a2 and a1, 'three-prime inclusion exclusion')
    return tuple(map(str, ex[2:4])), str(a1)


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
    print('Exact stationary shells and joint residual', verify())
    mutations('verify', [
        ('opposite line sign', '-f[x]/p', 'f[x]/p'),
        ('swap weights', 'r*plus+minus/r', 'plus/r+r*minus'),
        ('erase mixed shell', 'shell1+shell2/r', 'shell1'),
        ('missed coset', '2*h/(1+z)', '2*h'),
        ('reverse dual shift', 'h*(r/s+1/(r*r)-2)', 'h*(r*s+1/(r*r)-2)'),
        ('drop recurrence displacement', '(r-1/r)*W', '0*W'),
        ('reverse right shell', 'd*x[0]-a*x[2]', 'd*x[0]+a*x[2]'),
    ])
    print('PASS projective averaging, transported recurrences and mixed shells')
