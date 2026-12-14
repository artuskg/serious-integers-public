"""Integer Laurent checks for the high-arc separation, including the zero discriminant."""
from collections import Counter
from functools import lru_cache
from math import gcd, prod
from itertools import product


@lru_cache(None)
def div(n):
    return tuple(i for i in range(1, n+1) if n % i == 0)


@lru_cache(None)
def blocks(n):
    ans = []
    for p in div(n):
        if len(div(p)) == 2:
            v = p
            while n % (v*p) == 0:
                v *= p
            ans.append((p, v))
    return ans


def mu(n):
    return (-1)**len(blocks(n)) if all(p == v for p, v in blocks(n)) else 0


@lru_cache(None)
def R(n):
    a = [0]*n
    for x in range(n):
        a[x*x % n] += 1
    return a


def diff(p, v, D):
    return R(v)[D % v]-R(v//p)[D % (v//p)]


def literal(m, D, k):
    return prod((v-v//p)*diff(p, v, D)+int(v == p and k % p != 0)
                for p, v in blocks(m))


def delta(l, D, fault):
    return prod(0 if fault == 'terminal' and v > p and D % (v//p) == 0 and D % v != 0
                else diff(p, v, D)
                for p, v in blocks(l))


def verify(fault=None):
    for l in range(1, 130, 2):
        major = len(div(l))*sum(f for f in div(l) if l % (f*f) == 0)
        for D in range(-20, 40):
            if abs(delta(l, D, fault)) > (len(div(l)) if fault == 'ignore square' else major):
                raise AssertionError(('uniform divisor majorant', l, D))
    weights = {D: (7-D)*(D+14) for D in range(-13, 7)}
    squares = {0, 1, 4}
    seen = set()
    for m in (3, 5, 9, 15, 25, 27, 45):
        left = [Counter(), Counter()]
        right = [Counter(), Counter()]
        for u, v, k, D in product(range(1, 10, 2), range(1, 6, 2), range(-3, 4), weights):
            n = u*v
            a = (2*u-3*v)*weights[D]
            degree = 4*k*k-4*n-D
            ds = int(D in squares)
            if gcd(m, n) == 1:
                left[ds][degree] += a*literal(m, D, k)
            if D == 0 and fault == 'omit zero':
                continue
            if D == 0 and fault == 'twice zero':
                a *= 2
            for e in div(m):
                l = m//e
                if not mu(e) or gcd(e, l) != 1:
                    continue
                y = a*prod(b-b//p for p, b in blocks(l))*delta(l, D, fault)
                if ds:
                    if gcd(k, e) == 1:
                        right[ds][degree] += y*sum(mu(r) for r in div(gcd(m, n)))
                else:
                    for r in div(gcd(m, n)):
                        for s in div(gcd(e, k)):
                            if fault == 'mixed' and gcd(r, s) != 1:
                                continue
                            power = degree if fault != 'frequency' else degree+2*D
                            right[ds][power] += mu(r)*mu(s)*y
        for branch in (0, 1):
            if left[branch] != right[branch]:
                raise AssertionError(('Laurent polynomial', m, branch))
            if left[branch][0] != 0 and any(a != 0 and b for a, b in left[branch].items()):
                seen.add(branch)
    if seen != {0, 1}:
        raise RuntimeError(('empty sample', seen))


if __name__ == '__main__':
    verify()
    for error in ('terminal', 'ignore square', 'omit zero', 'twice zero', 'mixed', 'frequency'):
        try:
            verify(error)
        except AssertionError as witness:
            print('Detected', error, witness.args[0])
        else:
            raise RuntimeError(('survived', error))
    print('PASS CP-W2-180 Laurent partition and singular majorant')
