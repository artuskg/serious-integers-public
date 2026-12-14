#!/usr/bin/env python3
"""CP-W2-004. Exact arithmetic, independent of other files. Python standard library."""
from pathlib import Path
from itertools import product, permutations
from math import comb, factorial, isqrt
import sys
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from math import gcd


def require(predicate, detail):
    if not predicate:
        raise ValueError(detail)


def normalize(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, (list, tuple)):
        return [normalize(a) for a in x]
    if isinstance(x, dict):
        require(all(type(k) is str for k in x), 'non-string key')
        return {k: normalize(v) for k, v in x.items()}
    require(type(x) in (str, int, bool), ('non-exact receipt entry', type(x)))
    return x


def encode(x):
    return (json.dumps(normalize(x), sort_keys=True, separators=(',', ':'), ensure_ascii=True)
            + '\n').encode('ascii')


def commitment(x):
    return sha256(encode(x)).hexdigest()


class Audit:
    def __init__(self):
        self.tests = Counter()
        self.excluded = Counter()

    def check(self, name, predicate):
        require(predicate, ('test', name, self.tests[name]))
        self.tests[name] += 1

    def reject(self, name, would_pass):
        require(not would_pass, ('missed negative control', name, self.excluded[name]))
        self.excluded[name] += 1

    def receipt(self, data):
        require(self.tests and self.excluded, 'no controls')
        return normalize(dict(results=data, checks=dict(self.tests),
                              negative_controls=dict(self.excluded)))


"""Finite simplex identities with repetitions. Möbius sums use both signs."""
from math import gcd, factorial


def partitions(left, last=1):
    yield ()
    for j in range(last, left+1):
        for p in partitions(left-j, j):
            yield (j,)+p


def weight(A):
    w = F(1)
    for x in set(A):
        m = A.count(x)
        w /= x**m*factorial(m)
    return w


def simplex(a, R):
    words = list(partitions(R))
    mu = {A: weight(A) for A in words}
    H = [F(0)]
    for j in range(1, R+1):
        H.append(H[-1]+F(1, j))
    incoming = {A: F(0) for A in words}
    edges = []
    for A in words:
        for j in range(1, R-sum(A)+1):
            B = tuple(sorted(A+(j,)))
            incoming[B] += mu[A]
            a.check('repeated transition', mu[A] == mu[B]*j*B.count(j))
            edges.append((A, B))
    for B in words:
        a.check('down mass', incoming[B] == sum(B)*mu[B])
    for s in range(R+1):
        a.check('Poisson slices', sum(mu[B] for B in words if sum(B) == s) == 1)
    values = []
    for b in (2, 3, 4):
        def pilot(A):
            t = A[0] if A else R
            return (H[t]-H[b-1])/(H[R]-H[b-1]) if t >= b else F(0)
        P = {A: pilot(A) for A in words}
        Q = {A: F((R+1-sum(A))*(-1)**len(A), R+1) for A in words}
        for f in (P, Q):
            norm = sum(w*f[A]**2 for A, w in mu.items())
            cross = sum(mu[A]*f[A]*f[B] for A, B in edges)
            energy = sum(mu[A]*(f[B]-f[A])**2 for A, B in edges)
            a.check('edge identity', R*norm-2*cross == energy > 0)
            a.reject('lost factor two', R*norm-cross == energy)
            a.reject('arch height', (R-1)*norm-2*cross == energy)
            values.append([b, norm, energy])
        a.check('monic', P[()] == 1)
        a.check('absorbing', all(not P[x] for x in words if x and x[0] < b))
        # Strictly descending chain on integer states. Keep only paths
        # that reach a forbidden variable before leaving the simplex.
        mass = steps = energy = square = drift = F(0)
        def descend(A, prob, cost):
            nonlocal mass, steps, energy, square, drift
            t = A[0] if A else R+1
            for x in range(1, min(R-sum(A)+1, t)):
                B = (x,)+A
                w = prob/(t-1)
                gap = P[B]-P[A]
                a.check('ordered stream', w*R == mu[A]*ratio(A))
                a.check('no factorial duplication', tuple(sorted(B)) == B)
                if x < b:
                    mass += w
                    steps += len(B)*w
                    energy += w*(cost+gap*gap)
                    square += w*len(B)*(cost+gap*gap)
                    drift += w*(1-P[B])
                else:
                    descend(B, w, cost+gap*gap)
        def ratio(A):
            r = F(1)
            for x in A:
                r *= F(x, x-1)
            return r
        descend((), F(1), F(0))
        a.check('path lower', mass == drift > 0 and mass**2 <= steps*energy)
        a.check('pathwise', square >= mass)
        a.check('discrete density', energy <= values[-2][2]/(b-1))
        a.reject('entire cube valid', mass == 1)
        values.append([b, mass, steps, energy])
    return [R, len(words), len(edges), values]


def divisors(n):
    return [j for j in range(1, n+1) if n % j == 0]


def mobius(n):
    sign = 1
    for j in range(2, n+1):
        if n % j == 0:
            n //= j
            if n % j == 0:
                return 0
            sign *= -1
    return sign


def phi(n):
    return sum(1 for j in range(1, n+1) if gcd(j, n) == 1)


def comp(a):
    records = []
    for sign in (1, -1):
        count = wrong = total = 0
        for A in range(1, 22):
            for B in range(1, 24):
                if A == sign*B:
                    continue
                G = gcd(A, B)
                x, y = A//G, B//G
                diff = abs(x-sign*y)
                e_list = [(e, mobius(e)) for e in divisors(6*G)]
                for d in divisors(diff):
                    q = diff//d
                    rhs = bad = 0
                    for h in divisors(d):
                        for e, mu in e_list:
                            ell = h*e//gcd(h, e)
                            v = d//h * mu * mobius(h)
                            if diff % (q*ell) == 0:
                                rhs += v
                                a.check('unit after dividing', gcd(x*y, q*ell) == 1)
                            if diff % q == 0 and diff % ell == 0:
                                bad += v
                    lhs = phi(d) if gcd(d, 6*A*B) == 1 else 0
                    a.check('complementary kernel', lhs == rhs)
                    if lhs != bad:
                        a.reject('separate factors', lhs == bad)
                        wrong += 1
                    count += 1
                    total += lhs
        a.check('nonempty congruences', wrong > 0 and count > wrong)
        records.append([sign, count, wrong, total])
    return records


def run_capacity():
    a = Audit()
    rows = [simplex(a, n) for n in (8, 11, 14, 17, 20)]
    return a.receipt(dict(grids=rows, complementary=comp(a)))


EXPECTED = {'capacity': '61ae4a47f54e19dc11b5f72703ba36fced1bce1d3f20e5c5fd85ba6b6771e584'}
MUTATIONS = [('merged powers', 'capacity', 'x**m*factorial(m)', 'x**m*1'), ('wrong repetition', 'capacity', 'mu[B]*j*B.count(j)', 'mu[B]*j'), ('boundary width', 'capacity', 'R-sum(A)+1):', 'R-sum(A)):'), ('lost sign', 'capacity', 'R*norm-2*cross == energy > 0', 'R*norm+2*cross == energy > 0'), ('wrong normalizer', 'capacity', 't = A[0] if A else R\n', 't = A[0] if A else R-1\n'), ('premature absorption', 'capacity', 'if x < b:', 'if x <= b:'), ('incorrect chain', 'capacity', 'w = prob/(t-1)', 'w = prob/t'), ('missing q', 'capacity', 'if diff % (q*ell) == 0:', 'if diff % ell == 0:'), ('product instead of lcm', 'capacity', 'ell = h*e//gcd(h, e)', 'ell = h*e'), ('omit sign', 'capacity', 'diff = abs(x-sign*y)', 'diff = abs(x+y)'), ('wrong Mobius sign', 'capacity', 'sign *= -1', 'sign *= 1'), ('omit gcd', 'capacity', 'e in divisors(6*G)', 'e in divisors(6)')]


def main():
    checks = excluded = killed = 0
    for name, expected in EXPECTED.items():
        result = globals()['run_'+name]()
        actual = commitment(result)
        if '--details' in sys.argv:
            print(encode(result).decode(), end='')
        require(actual == expected, (name, actual))
        nc = sum(result['checks'].values())
        nn = sum(result['negative_controls'].values())
        checks += nc
        excluded += nn
        print(name, actual, nc, nn)
    # Compile isolated single changes to the calculation. Each must be
    # detected by a mathematical assertion or change the exact result.
    kernel = Path(__file__).read_text().split('\nEXPECTED = ', 1)[0]
    for label, name, old, new in MUTATIONS:
        require(kernel.count(old) == 1 and old != new, ('mutation anchor', label))
        env = {'__name__': 'mutant'}
        exec(compile(kernel.replace(old, new), label, 'exec'), env)
        try:
            bad = env['run_'+name]()
        except ValueError:
            killed += 1
        else:
            require(commitment(bad) != EXPECTED[name], ('mutation survived', label))
            killed += 1
    print('PASS', checks, 'checks', excluded, 'negative controls', killed, 'mutations killed')


if __name__ == '__main__':
    main()
