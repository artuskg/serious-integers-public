#!/usr/bin/env python3
"""CP-W2-005. Exact arithmetic, independent of other files. Python standard library."""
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


"""Arithmetic signs and the short half-power in the signed terminal sum."""
from math import comb


def factor(n):
    p = 2
    ans = {}
    while p*p <= n:
        while n % p == 0:
            ans[p] = ans.get(p, 0)+1
            n //= p
        p += 1
    if n > 1:
        ans[n] = 1
    return ans


def local(a):
    half = [F(comb(2*k, k), 4**k) for k in range(22)]
    values = []
    for x, y in product((0, 1, -1), repeat=2):
        seq = []
        for v in range(19):
            seq.append(sum(half[k]*half[v-k]*x**k*y**(v-k) for k in range(v+1)))
            want = sum(x**k*y**(v-k) for k in range(v+1))
            a.check('half Euler', sum(seq[k]*seq[v-k] for k in range(v+1)) == want)
            a.check('coefficient size', abs(seq[-1]) <= 1)
            if v == 1:
                a.check('prime trace', 2*seq[1] == x+y)
            if v == 2 and x*y != 0:
                a.reject('drop powers', seq[1]**2 == want)
        values.append([x, y, seq[:6]])
    return values


def multiplicative(a):
    # Local factors with two equal roots at 1. The half-power coefficients
    # are one. The equality after squaring is only asserted to the cutoff.
    for B in (9, 29, 80, 130):
        counts = Counter(i*j for i in range(1, B+1) for j in range(1, B+1))
        for n in range(1, B+2):
            tau = 1
            for v in factor(n).values():
                tau *= v+1
            if n <= B:
                a.check('short product exact', counts[n] == tau)
            else:
                a.reject('extend by one', counts[n] == tau)
    # Factor multiplicity when a small part and a rough part are known.
    by_prod = Counter()
    for n in range(1, 25):
        if any(p >= 11 for p in factor(n)):
            continue
        for d in (1, 11, 13, 17, 11**2, 11*13, 13*17):
            for p in (11, 13, 17, 19, 23):
                v = n*p*d
                f = factor(v)
                small = 1
                for r, k in f.items():
                    if r < 11:
                        small *= r**k
                a.check('unique small part', small == n)
                by_prod[v] += 1
    for v, copies in by_prod.items():
        a.check('prime multiplicity', copies <= sum(p >= 11 for p in factor(v)))
    a.reject('unique prime', max(by_prod.values()) == 1)
    for k in range(9, 24):
        pwr = 11 * 2**k
        small_parts = [m for m in (1, 2, 4, 8) for e in range(8, k+1)
                       if m*11*2**e == pwr]
        a.check('power ambiguity witness', 1 in small_parts and 2 in small_parts)
        a.reject('unique at large powers', len(set(small_parts)) == 1)
    return [len(by_prod), max(by_prod.values())]


def edge(a):
    # Evaluate characters and Fourier modes in a splitting field.
    p, length = 65537, 256
    roots = [pow(3, j*((p-1)//length), p) for j in range(length)]
    reciprocal = pow(length, -1, p)
    def evalsum(data, x, sign):
        return sum(c*roots[(sign*k*x) % length] for k, c in data)
    first = [(i, (3*i+1)*roots[(7*i) % length] % p) for i in range(3, 46)]
    dual = [(i, (3*i+1)*roots[(-7*i) % length] % p) for i in range(3, 46)]
    pilot = [(0, 1)]+[(i, roots[(3*i) % length]) for i in (2, 4, 7, 10)]
    bars = [(i, roots[(-3*i) % length]) for i, _ in pilot]
    D = [evalsum(first, x, -1)+evalsum(dual, x, 1) for x in range(length)]
    out = []
    for j in range(19, 42):
        observed = sum(D[x]*evalsum(bars, x, 1)*roots[(-j*x) % length]
                       for x in range(length))*reciprocal % p
        predicted = sum(c*f for d, c in bars for r, f in dual if d+r == j) % p
        a.check('same sign product', observed == predicted)
        wrong = sum(c*f for d, c in pilot for r, f in dual if r-d == j) % p
        a.reject('reverse pilot', observed == wrong)
        a.reject('reverse prime', observed == sum(c*f for d, c in bars
                                                for r, f in first if r+d == j) % p)
        out.append(predicted)
    # Finite version of inserting the Fourier inverse of the short bump.
    bump = [0]*length
    for x in range(-2, 3):
        bump[x] = 3-abs(x)
    for t in (-3, 0, 4):
        data = [bump[x]*roots[(t*x) % length] for x in range(length)]
        tr = [sum(v*roots[(-h*x) % length] for x, v in enumerate(data))*reciprocal % p
              for h in range(length)]
        for r, y in product((-4, -1, 0, 3), range(0, length, 5)):
            def direct(j):
                return sum(c*d*data[(m+n+j-36-r) % length] for m, c in bars for n, d in bars)
            left = sum(pow(j, -1, p)*roots[(-y*j) % length]*direct(j)
                       for j in range(19, 42)) % p
            right = sum(z*roots[(-h*(36+r)) % length]*evalsum(bars, h, 1)**2 *
                        sum(pow(j, -1, p)*roots[((h-y)*j) % length] for j in range(19, 42))
                        for h, z in enumerate(tr)) % p
            a.check('moving bump', left == right)
            out.append(left)
    # A true multiplicative character with 2 mapped to a primitive 12th root.
    log = {pow(2, j, 13): j for j in range(12)}
    for m, n, k in product(range(1, 13), repeat=3):
        v = m*n*k % 13
        a.check('triple character', (-log[m]-log[n]-log[k]+log[v]) % 12 == 0)
        if log[k] % 6:
            a.reject('short twist sign', (-log[m]-log[n]+log[k]+log[v]) % 12 == 0)
    return out


def extraction(a):
    rows = []
    for n in range(1, 1201):
        f = factor(n)
        for low in (2, 4, 8):
            steps = [low*2**j for j in range(4)]
            block = next((u for u in steps if any(u <= p < 2*u for p in f)), 0)
            if not block:
                a.check('empty sieve', not any(low <= p < low*16 for p in f))
                continue
            hit = [p for p in f if block <= p < 2*block]
            kept = F(0)
            for p in hit:
                if f[p] != 1:
                    continue
                b = n//p
                cost = 1+sum(block <= r < 2*block for r in factor(b))
                a.check('exact block denominator', cost == len(hit))
                kept += F(1, cost)
            if all(f[p] == 1 for p in hit):
                a.check('first block', kept == 1)
            else:
                a.reject('ignore repetitions', kept == 1)
            if len(hit) >= 2:
                rows.append([n, low, kept])
    return [len(rows), rows[:8]]


def run_terminal():
    a = Audit()
    return a.receipt(dict(half=local(a), products=multiplicative(a),
                          edge=edge(a), sieve=extraction(a)))


EXPECTED = {'terminal': 'be17f4cea5b7a07d2c9792a5ddfc6b0f7458bdde9a2566962db654e9e374bf49'}
MUTATIONS = [('half coefficients', 'terminal', '4**k) for k in range(22)', '2**k) for k in range(22)'), ('missing binomial edge', 'terminal', 'seq[v-k] for k in range(v+1)', 'seq[v-k] for k in range(v)'), ('short cutoff', 'terminal', 'i in range(1, B+1) for j', 'i in range(1, B) for j'), ('small part', 'terminal', 'small *= r**k', 'small *= r'), ('prime powers unique', 'terminal', 'e in range(8, k+1)', 'e in range(8, k)'), ('direct prime sign', 'terminal', 'evalsum(dual, x, 1)', 'evalsum(dual, x, -1)'), ('pilot twist sign', 'terminal', 'evalsum(bars, x, 1)', 'evalsum(pilot, x, 1)'), ('combined frequency', 'terminal', 'if d+r == j', 'if r-d == j'), ('translate sign', 'terminal', '((h-y)*j)', '((h+y)*j)'), ('short square', 'terminal', 'evalsum(bars, h, 1)**2', 'evalsum(bars, h, 1)**1'), ('shifted bump', 'terminal', '(-h*(36+r))', '(-h*(36-r))'), ('triple sign', 'terminal', '-log[m]-log[n]-log[k]+log[v]', '-log[m]-log[n]+log[k]+log[v]'), ('first block weight', 'terminal', 'cost = 1+sum', 'cost = 2+sum'), ('repeated extraction', 'terminal', 'if f[p] != 1:', 'if f[p] < 1:')]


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
