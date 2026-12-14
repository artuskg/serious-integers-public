"""Exact Farey geometry for low arcs. Test both harmonic peaks and divisor flags."""
from fractions import Fraction as F
from math import gcd
from functools import lru_cache
from collections import Counter


@lru_cache(None)
def units(q):
    return tuple(a for a in range(q) if gcd(a, q) == 1)


def dist(x):
    return abs(x-round(x))


def geometry(fault=None):
    seen = set()
    for q in range(1, 18):
        for l in range(1, 29):
            z = q*l
            g = gcd(q, l)
            offsets = Counter((j*q-a*l) % z for a in units(q) for j in units(l))
            if offsets[0] != (len(units(q)) if q == l else 0):
                raise AssertionError(('reduced center', q, l))
            all_pairs = Counter((j*q-a*l) % z for a in range(q) for j in range(l))
            exact = Counter({i: (1 if fault == 'simple' else g)
                             for i in range(0, z, g)})
            if all_pairs != exact:
                raise AssertionError(('fiber', q, l))
            for b in (F(0), F(1, 4*z), -F(1, 3*z)):
                centers = other = F(0)
                S = 321
                for h, count in offsets.items():
                    x = F(h, z)
                    f = dist(x-b)
                    cost = min(F(S), 1/f) if f else F(S)
                    if not h and fault != 'all nonzero':
                        centers += count*cost
                        continue
                    lower = (abs(x) if fault == 'no wrap' else dist(x))/2
                    if not 0 < lower <= f:
                        raise AssertionError(('spacing', q, l, h, b))
                    other += count*cost
                    if count > 1:
                        seen.add('repeated')
                if centers and other:
                    seen.add('both')
                bound = 4*z*sum((F(1, i) for i in range(1, z//g+1)), F())
                if other > bound:
                    raise AssertionError(('nonzero harmonic bound', q, l, other, bound))
    if seen != {'repeated', 'both'}:
        raise RuntimeError('missing nontrivial fraction')


def selectors(fault=None):
    # Contrasting concentrated and signed weights on shared divisors.
    for v in (1, 2, 5):
        weight = {}
        for m in range(15, 70, 2):
            for e in range(1, m+1):
                if m % e == 0 and gcd(e, m//e) == 1:
                    weight[m, e] = F(m if v == 1 else (m*e % 7)-3, e*v)
        flags = Counter()
        for (m, e), c in weight.items():
            for d in range(1, m+1):
                if m % d == 0:
                    flags[d] += c
        diag = sum(x*x for x in flags.values())
        expanded = sum(x*y*sum(gcd(m, n) % d == 0 for d in range(1, min(m, n)+1))
                       for (m, e), x in weight.items() for (n, f), y in weight.items())
        if expanded != diag:
            raise AssertionError(('Gram expansion', v))
        plain = sum(map(abs, weight.values()))
        marked = sum(abs(x)*sum((m//e if fault == 'only l' else m) % d == 0
                                 for d in range(1, m+1)) for (m, e), x in weight.items())
        if diag > plain*(plain if fault == 'no marks' else marked):
            raise AssertionError(('divisor norm', v))
        # Individual incidence, independent of whether the aggregate has slack.
        for m, e in weight:
            if sum(m % d == 0 for d in flags) > sum(
                    (m//e if fault == 'only l' else m) % d == 0 for d in range(1, m+1)):
                raise AssertionError(('missing e marks', m, e))


if __name__ == '__main__':
    for test, errors in ((geometry, ('simple', 'no wrap', 'all nonzero')),
                         (selectors, ('no marks', 'only l'))):
        test()
        for error in errors:
            try:
                test(error)
            except AssertionError as witness:
                print('Detected', error, witness.args[0])
            else:
                raise RuntimeError(('survived', error))
    print('PASS CP-W2-179 low arc densities and moving divisor flags')
