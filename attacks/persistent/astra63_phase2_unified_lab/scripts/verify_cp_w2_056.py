#!/usr/bin/env python3
"""CP-W2-056. Exact tests of rational lifts, density and displaced matching."""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise AssertionError(reason)


def rad(m):
    return [p for p in range(2, m+1) if m % p == 0 and all(p % j for j in range(2, p))]


def volume(m):
    return F(m, 3)*prod(1+F(1, p) for p in rad(m))


def lifts(n, m, r, d, q):
    # Modulus q, numerator dilations r and d. Choose the lower lift
    # simultaneously in the reciprocal class and divisible by (m/n)d.
    k = m*d//n
    for a in range(q):
        if gcd(a, q) != 1:
            continue
        b = k*(-pow(n*r*a*k, -1, q) % q)
        c = n*b
        v = (1+c*r*a)//q
        check(q*v-c*r*a == 1 and c % (m*d) == 0, 'joint lift')
        u = r*a % q
        check((u*d*pow(r, -1, q)) % q == a*d % q, 'modular dilation')
        check((n*u*b+1) % q == 0, 'reciprocal orientation')
        check((b+k*q) % k == 0 and (b+k*q) % q == b % q, 'unfold period')
        yield (a, b, v)


def verify():
    nontrivial = set()
    for n, m, r, d in [(1, 1, 2, 3), (3, 6, 5, 7), (2, 8, 3, 1), (1, 3, 1, 2),
                        (1, 1, 1, 1), (2, 4, 15, 7)]:
        # Volume divided by pi and A_M multiplied by pi^2.
        A = 6/prod((1+F(1, p) for p in rad(m)), start=F(1))
        v = volume(m*r*d)
        check(A*v/(m*r*d) == 2*prod(1+F(1, p) for p in rad(r*d)),
              'normalized density')
        for q in range(1, 16):
            if gcd(m*r*d, q) != 1:
                continue
            rows = list(lifts(n, m, r, d, q))
            check(len({b % q for a, b, e in rows}) == sum(gcd(a, q) == 1 for a in range(q)),
                  'reciprocal permutation')
            for a, b, e in rows:
                for u, s in product((F(1, 4), F(5, 3)), (F(-3, 7), F(0), F(4, 3))):
                    x = F(r*a, q)+u*s
                    v2 = 1/(n*q*q*u*(1+s*s))
                    x2 = F(b, q)-v2*s
                    # w_N gamma = [N b, -e; N q, -N r a] projectively.
                    def transform(t):
                        return (n*b*t-e)/(n*q*(t-F(r*a, q)))
                    check(transform(x+u) == x2+v2*(s-1)/(s+1), 'shifted real chart')
                    # Evaluate the fractional-linear map at x+i u by rational pairs.
                    den = (x-F(r*a, q))**2+u**2
                    wr = F(b, q)-(x-F(r*a, q))/(n*q*q*den)
                    wi = u/(n*q*q*den)
                    check((wr, wi) == (x2, v2), 'opposite height and offset')
                    # Differentiate x2,y2 in the variables log(1/u), s.
                    dv = -2*s*v2/(1+s*s)
                    dx_t, dx_s = -s*v2, -v2-s*dv
                    det = dx_t*(-dv/v2)+dx_s
                    check(abs(det) == v2, 'area Jacobian')
                    check(u*v2*(1+s*s) == F(1, n*q*q), 'angle measure')
                    if a and n > 1 and s:
                        nontrivial.add((r, d))
    check((5, 7) in nontrivial and (3, 1) in nontrivial, 'both signs')
    ratios = (F(1), F(2, 3), F(3, 2), F(5, 7), F(2*7, 3*5))
    for x, y in product(ratios, repeat=2):
        q = y/x
        u, v = q.numerator, q.denominator
        direct = [(a, b) for a in range(1, 100) for b in range(1, 100) if a*x == b*y]
        check(direct == [(u*h, v*h) for h in range(1, 100//max(u, v)+1)
                         if max(u, v)*h < 100], 'displaced diagonal')
        for p in rad(x.numerator*x.denominator*y.numerator*y.denominator):
            count = sum(t % p == 0 for t in (x.numerator, x.denominator,
                                             y.numerator, y.denominator))
            check(count != 1 or u*v % p == 0, 'singleton cost')
    return sorted(nontrivial)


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
    print('Nontrivial reciprocal cases', verify())
    mutations('verify', [
        ('wrong group density', 'volume(m*r*d)', 'volume(m*r)'),
        ('missing inverse', 'u*d*pow(r, -1, q)', 'u*d*r'),
        ('reverse reciprocal', 'k*(-pow(n*r*a*k, -1, q)', 'k*(pow(n*r*a*k, -1, q)'),
        ('drop length correction', 'v2 = 1/(n*q*q*u*(1+s*s))', 'v2 = 1/(n*q*q*u)'),
        ('both offsets positive', 'F(b, q)-v2*s', 'F(b, q)+v2*s'),
        ('held height', 'dx_t, dx_s = -s*v2', 'dx_t, dx_s = 0*v2'),
        ('inverse diagonal', 'q = y/x', 'q = x/y'),
    ])
    print('PASS reciprocal lifts, chart, density and displaced matching')
