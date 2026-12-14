"""Exact arithmetic and finite-test accounting for Round 11. Standard library only."""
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


def primes(n):
    flags = bytearray(b'\x01') * (n+1)
    for p in range(2, n+1):
        if flags[p]:
            yield p
            flags[p*p:n+1:p] = bytes(max(0, 1+(n-p*p)//p))


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def dot(x, y):
    require(len(x) == len(y), 'dot size')
    return sum(u*v for u, v in zip(x, y))


def tr(A):
    return [list(v) for v in zip(*A)]


def mm(A, B):
    cols = tr(B)
    return [[dot(row, col) for col in cols] for row in A]


def scale(a, A):
    return [[a*x for x in row] for row in A]


def eye(n, a=1):
    return [[a*int(i == j) for j in range(n)] for i in range(n)]


def kron(A, B):
    return [[x*y for x in r for y in s] for r in A for s in B]


def det(A):
    """Bareiss determinant on square integer matrices, including singular ones."""
    n, q, sign = len(A), 1, 1
    if n == 0:
        return 1
    M = [list(row) for row in A]
    for i in range(n-1):
        h = next((j for j in range(i, n) if M[j][i]), None)
        if h is None:
            return 0
        if i != h:
            M[i], M[h] = M[h], M[i]
            sign = -sign
        pivot = M[i][i]
        for j in range(i+1, n):
            for k in range(i+1, n):
                t, r = divmod(pivot*M[j][k]-M[j][i]*M[i][k], q)
                require(r == 0, 'inexact minor division')
                M[j][k] = t
        q = pivot
    return sign*M[-1][-1]


def minors(A, k):
    for rows in combinations(A, k):
        for cols in combinations(tr(rows), k):
            yield det(cols)


def smith(A):
    old = 1
    out = []
    for k in range(1, min(len(A), len(A[0]))+1):
        common = gcd(*minors(A, k))
        if common == 0:
            break
        require(common % old == 0, 'determinantal divisors')
        out.append(common//old)
        old = common
    return out
