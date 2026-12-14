"""Check the simultaneous divisor sieve, reduced fractions and shift collisions with integers."""
from collections import Counter
from itertools import product
from fractions import Fraction
from math import gcd, prod


def ds(n):
    return [i for i in range(1, n+1) if n % i == 0]


def mu(n):
    ps = [i for i in ds(n) if len(ds(i)) == 2]
    return (-1)**len(ps) if prod(ps) == n else 0


def require(cond, name, sample):
    if not cond:
        raise AssertionError((name, sample))


def trace_fault(fault=None):
    Q = 1762
    seen = set()
    for e in (1, 3, 5, 15):
        for l in (1, 5, 7, 9, 15, 25, 27, 35, 45):
            if gcd(l, e) > 1:
                continue
            for J in (1, 4, 12, 33):
                times = [t for t in range(J, 2*J) if gcd(t, Q) == 1]
                weights = {t: sum(mu(e//b)*b for b in ds(gcd(e, t))) for t in times}
                # Complete the inverse frequency, then use field traces of roots of unity.
                r = pow(e*Q, -2, l)
                for sign in (1, -1):
                    poly = Counter()
                    direct = Counter()
                    for t, c in weights.items():
                        for s, b in weights.items():
                            direct[sign*(t*t-s*s)*r % l] += c*b
                            if s != t and (t*t-s*s) % l == 0:
                                seen.add('collision')
                        poly[sign*t*t*r % l] += c
                    norm = sum(value*value for value in poly.values())*l
                    require(norm == l*direct[0], 'complete square phase', (l, e, J))
                    if fault == 'diagonal only':
                        require(norm == l*sum(x*x for x in weights.values()), 'diagonal', (l, e, J))
                    major = 0
                    for t, c in weights.items():
                        g = gcd(t, l)
                        solutions = [s for s in range(l) if (s*s-t*t) % l == 0]
                        require(len(solutions) <= len(ds(l))*(1 if fault == 'unit roots' else g),
                                'singular roots', (l, t))
                        if g > 1 and solutions:
                            seen.add('singular')
                        period = sum(1 for s in times if (s*s-t*t) % l == 0)
                        cap = (J//l+(0 if fault == 'no last interval' else 1))*len(solutions)
                        require(period <= cap, 'partial period', (l, J, t))
                        major += abs(c)*g
                    expanded = sum(
                        sum(gcd(b, x) == b and gcd(d, x) == d for x in times)*b*d
                        for b in ds(e) for d in ds(l))
                    require(major <= expanded <= 2*J*len(ds(l))*len(ds(e)),
                            'shared divisor cost', (e, l, J))
    require(seen == {'singular', 'collision'}, 'coverage', seen)


def folds(fault=None):
    Q = 1762
    ns = Counter()
    for u in range(1, 28):
        for v in range(2, 31):
            if 41 <= u*v <= 580 and gcd(u*v, Q) == 1:
                ns[u*v] += (u-2*v)*(-1)**v
    for e, l in product((1, 3, 5), (1, 3, 5, 9, 15, 25, 27, 45, 49)):
        if gcd(e, l) > 1:
            continue
        for d in ds(l):
            cap = l//d
            got = Counter(Fraction((a*d) % l, l) for a in range(l) if gcd(a, l) == 1)
            expected = {Fraction(b, cap) for b in range(cap) if gcd(b, cap) == 1}
            require(set(got) == expected, 'surjectivity', (d, l))
            for preimages in got.values():
                require(preimages <= (1 if fault == 'one preimage' else d), 'fold cost', (d, l))
        for a in range(l):
            if gcd(a, l) != 1:
                continue
            direct = Counter()
            lifted = Counter()
            for n, b in ns.items():
                if gcd(n, e*l) == 1:
                    direct[a*n % l] += b
                if gcd(n, e) != 1 and fault != 'omit e':
                    continue
                for d in ds(l):
                    if n % d == 0:
                        phase = (a % (l//d))*(n//d)*d
                        if fault == 'multiply d twice':
                            phase *= d
                        lifted[phase % l] += (1 if fault == 'unsigned sieve' else mu(d))*b
            require(lifted == direct, 'polynomial before evaluation', (e, l, a))


if __name__ == '__main__':
    for test, errors in [(folds, ('one preimage', 'omit e', 'multiply d twice', 'unsigned sieve')),
                         (trace_fault, ('diagonal only', 'unit roots', 'no last interval'))]:
        test()
        for error in errors:
            try:
                test(error)
            except AssertionError as witness:
                print('Detected', error, witness.args[0])
            else:
                raise RuntimeError(('survived', error))
    print('PASS CP-W2-176 divisor sieve and quadratic collisions')
