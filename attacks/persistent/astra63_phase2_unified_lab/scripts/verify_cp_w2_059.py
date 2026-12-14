#!/usr/bin/env python3
"""CP-W2-059. Finite group and endpoint controls only. No theorem by computation."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise AssertionError(reason)


def mul(x, y):
    a, b, c, d = x
    u, v, w, z = y
    return ((a*u+b*w) % 5, (a*v+b*z) % 5, (c*u+d*w) % 5, (c*v+d*z) % 5)


def order(x):
    a = x
    for j in range(1, 121):
        if a == (1, 0, 0, 1):
            return j
        a = mul(a, x)
    raise ArithmeticError('not finite')


# Q(phi) in basis one, phi with phi^2 = phi+1
def times(x, y):
    a, b = x
    c, d = y
    return (a*c+b*d, a*d+b*c+b*d)


def plus(x, y, r=1):
    return (x[0]+r*y[0], x[1]+r*y[1])


def scale(x, r):
    return r*x[0], r*x[1]


def chars():
    group = [x for x in product(range(5), repeat=4) if (x[0]*x[3]-x[1]*x[2]) % 5 == 1]
    check(len(group) == 120, 'determinant')
    orders = Counter(map(order, group))
    # Split the order five and ten counts by conjugacy, matching the two classes by squaring.
    def conj(x, g):
        a, b, c, d = g
        return mul(mul(g, x), (d, -b, -c, a))
    traces = {1:(2, 0), 2:(-2, 0), 3:(-1, 0), 4:(0, 0), 6:(1, 0)}
    tr = {g:traces[order(g)] for g in group if order(g) in traces}
    ten = next(x for x in group if order(x) == 10)
    c = {conj(ten, g) for g in group}
    check(orders[10] == 2*len(c) and ten in c, 'two classes')
    for g in group:
        if order(g) == 10:
            tr[g] = (0, 1) if g in c else (1, -1)
            tr[tuple((-i) % 5 for i in g)] = scale(tr[g], -1)
    check(len(tr) == len(group), 'trace table coverage')
    v = {}
    for g in group:
        x, y = tr[g], (1, 0)
        a, b = y, x
        symmetric = [a, b]
        for _ in range(4):
            a, b = b, plus(times(x, b), a, -1)
            symmetric.append(b)
        v[g] = plus(symmetric[5], symmetric[3], -1)
        t = g
        for _ in range(4):
            t = mul(t, g)
        check(v[g] == tr[t], 'Adams fifth trace')
        check((v[g] == x) == (order(g) % 5 != 0), 'support of changes')
    def pairing(f, h):
        v = (0, 0)
        for g in group:
            v = plus(v, times(f[g], h[g]))
        return v
    delta = {g:plus(tr[g], v[g], -1) for g in group}
    check(pairing(tr, tr) == (120, 0), 'genuine norm')
    check(pairing(tr, v) == (0, 0), 'off-diagonal')
    check(pairing(v, v) == (240, 0), 'virtual norm')
    check(pairing(delta, delta) == (360, 0), 'late prime separation')
    return sorted(orders.items())


def verify():
    result = chars()
    # Frequencies integral on a cyclic grid. The harmonic phase is tested
    # via its rational half-angle parameter and general complex cross weights.
    for i, j in product(range(-3, 4), range(1, 5)):
        t = F(i, j)
        phi = ((1-t*t)/(1+t*t), -2*t/(1+t*t))
        sine = t*t/(1+t*t)
        for a, b in ((1, 2), (3, -1), (0, 0)):
            x, y = a*phi[0]-b*phi[1], a*phi[1]+b*phi[0]
            check((a-x)**2+(b-y)**2 == 4*(a*a+b*b)*sine, 'squared phase')
            check(a*(a-x)+b*(b-y) == 2*(a*a+b*b)*sine, 'real phase')
            if i and a*a+b*b:
                check(a*x+b*y != a*a+b*b, 'nonzero price')
    # Exact coefficient mass for a truncated prefix followed by zero traces.
    for primes in ((2, 3, 5), (2, 3, 5, 7)):
        for cut in range(len(primes)+1):
            masses = {1:F(1)}
            for j, p in enumerate(primes):
                coeff = [1, 2 if j < cut else 0]
                for _ in range(5):
                    coeff.append(coeff[1]*coeff[-1]-coeff[-2])
                masses = {n*p**k:w*F(c*c, p**k) for n, w in masses.items()
                          for k, c in enumerate(coeff) if c}
            other = F(1)
            for j, p in enumerate(primes):
                other *= sum(F((k+1)**2 if j < cut else int(k % 2 == 0), p**k)
                             for k in range(7))
            check(sum(masses.values()) == other, 'trace zero even powers')
            for level in (1, 30, 401):
                check(sum(w for n, w in masses.items() if n >= level)
                      <= sum(n*w for n, w in masses.items())/level, 'tail tilt')
    return result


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
    print('SL2 order counts', verify())
    mutations('verify', [
        ('swap subtraction', 'symmetric[5], symmetric[3], -1', 'symmetric[3], symmetric[5], -1'),
        ('wrong Adams power', 't = g', 't = mul(g, g)'),
        ('merge order ten classes', '(0, 1) if g in c else (1, -1)', '(0, 1) if g in c else (0, 1)'),
        ('change central lift', 'scale(tr[g], -1)', 'scale(tr[g], 1)'),
        ('missing factor two', '2*(a*a+b*b)*sine', '(a*a+b*b)*sine'),
        ('drop even powers', 'int(k % 2 == 0)', 'int(k == 0)'),
    ])
    print('PASS character, phase and synthetic tail controls')
