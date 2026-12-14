"""Finite norm chain and arithmetic sparsity. Exact DFT identities are separate in CP177."""
from cmath import exp, pi
from fractions import Fraction
from itertools import product
from math import gcd, prod


def primes(m):
    return [p for p in range(2, m+1) if m % p == 0 and
            all(p % r for r in range(2, p))]


def require(cond, what, datum):
    if not cond:
        raise AssertionError((what, datum))


def run(fault=None):
    partial = False
    alias = False
    for m in (5, 7, 9, 15, 25, 35, 45):
        roots = [exp(2j*pi*k/m) for k in range(m)]
        pp = primes(m)
        unit = [a for a in range(m) if gcd(a, m) == 1]
        for kmax, sig in product((m-1, 3*m), (-1, 1)):
            # A sparse selection of actual integers with period overlaps.
            v = {k: roots[(k*k+2*k) % m]*(1+k % 3) for k in range(-kmax, kmax+1)
                 if k % 4 != 0 and (k % m in unit or k % 5 == 0)}
            r = [sum(c for k, c in v.items() if k % m == b) for b in range(m)]
            D = [sum(c*roots[-k*h % m] for k, c in v.items())/m for h in range(m)]
            folded = [sum(D[h] for h in unit if h*h % m == b) for b in range(m)]
            B = []
            for a in unit:
                s = 0j
                for h in unit:
                    w = 1
                    for p in pp:
                        b = p
                        while m % (b*p) == 0:
                            b *= p
                        j = sig*(2*h)**2*pow(1762**2*a*(m//b), -1, b)
                        w *= (1-1/p)*roots[j*(m//b) % m]+(1/p if b == p else 0)
                    s += w*D[h]
                B.append(s)
            mass = lambda a: sum(abs(c)**2 for c in a)
            rho = len(unit)/m
            far = sum(abs(c)**2 for c in v.values())
            count = max(sum(k % m == b for k in v) for b in range(m))
            if fault == 'discard aliases':
                r = [next((c for k, c in v.items() if k % m == b), 0) for b in range(m)]
            require(abs(m*mass(D)-mass(r)) < 1e-8, 'folded Parseval', (m, kmax))
            require(mass(B) <= m*rho**2*mass(folded)+1e-8, 'projected square norm', m)
            factor = 1 if fault == 'one root' else 2**len(pp)
            require(mass(folded) <= factor*sum(abs(D[h])**2 for h in unit)+1e-8,
                    'fiber bound', (m, kmax))
            require(mass(r) <= (1 if fault == 'one period' else count)*far+1e-8,
                    'period count', (m, kmax))
            partial |= 1e-8 < mass(B) < m*rho**2*mass(folded)-1e-8
            alias |= mass(r) > far+1e-8
    if not (partial and alias):
        raise RuntimeError('unexercised inequalities')


def arcs(fault=None):
    for X, P in ((20, 3), (34, 5), (58, 8)):
        points = {Fraction(a, m) for m in range(X, 2*X+1)
                  for a in range(m) if gcd(a, m) == 1}
        for q in range(1, P+1):
            for a in range(q):
                if gcd(a, q) > 1:
                    continue
                y = Fraction(a, q)
                for b in (1, 3, 9):
                    w = Fraction(b, q*X)
                    direct = {p for p in points if min(abs(p-y), 1-abs(p-y)) <= w}
                    shifted = {p for p in points if any(
                        abs(q*p.numerator-(a+q*j)*p.denominator)*X <=
                        b*(1 if fault == 'no denominator' else p.denominator)
                        for j in ((0,) if fault == 'no wrap' else (-1, 0, 1)))}
                    require(direct == shifted, 'circular offsets', (q, a, b))
                    require(len(direct) <= 1+8*w*X*X, 'spacing', (X, q, a, b))
                    if direct:
                        require(w >= Fraction(1, 2*q*X), 'no exact center', (X, q, a))


if __name__ == '__main__':
    for test, faults in ((run, ('discard aliases', 'one root', 'one period')),
                         (arcs, ('no denominator', 'no wrap'))):
        test()
        for fault in faults:
            try:
                test(fault)
            except AssertionError as witness:
                print('Detected', fault, witness.args[0])
            else:
                raise RuntimeError(('survived', fault))
    print('PASS CP-W2-178 norm chain and rational arcs')
