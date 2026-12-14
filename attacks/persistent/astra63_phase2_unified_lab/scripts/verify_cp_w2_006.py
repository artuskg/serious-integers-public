#!/usr/bin/env python3
"""CP-W2-006. Exact arithmetic, independent of other files. Python standard library."""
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


ZERO, ONE = (0, 0), (1, 0)
DIMS = (1, 3, 3, 4, 5, 2, 2, 4, 6)
PSI = (0, 0, 0, 0, 0, 0, 0, -1, 1)
PHI = (0, 0, 0, 0, 0, -1, 1, 0, 1)
D19 = (2, 0, 1, -1, 1, 1, -1, 0, 1)
W = (1, 1, 1, -1, 0)
SITES = (('12345', '13254', '24531', '25413'),
         ('12345', '12453', '23514', '24531'))
WEIGHTS = ((7, 5, -7, -5), (5, 7, -7, -5))
I = (1, 0, 0, 1)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def times(x, n):
    return x[0]*n, x[1]*n


def mul(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c+b*d


def conj(x):
    return x[0]+x[1], -x[1]


def divide(x, y):
    v = mul(x, conj(y))
    d = mul(y, conj(y))[0]
    require(d and all(t % d == 0 for t in v), 'inexact Z[phi] division')
    return v[0]//d, v[1]//d


def negative(x):
    a, b = 2*x[0]+x[1], x[1]  # 2x = a+b sqrt(5)
    if b == 0:
        return a < 0
    if a*b >= 0:
        return b < 0
    return (a < 0) == (a*a > 5*b*b)


def total(seq):
    a = b = 0
    for u, v in seq:
        a += u
        b += v
    return a, b


def lin(weights, row):
    return total(times(x, n) for x, n in zip(row, weights))


def psd_rank(matrix):
    """Symmetric Bareiss elimination. Return -1 for a negative direction."""
    M = [r[:] for r in matrix]
    require(all(M[i][j] == M[j][i] for i in range(len(M)) for j in range(i)),
            'non-Hermitian class kernel')
    d, rank = ONE, 0
    for i, row in enumerate(M):
        p = row[i]
        if negative(p):
            return -1
        if p == ZERO:
            if any(t != ZERO for t in row[i+1:]):
                return -1
            continue
        rank += 1
        for j in range(i+1, len(M)):
            for k in range(j, len(M)):
                v = add(mul(p, M[j][k]), times(mul(row[j], row[k]), -1))
                M[j][k] = M[k][j] = divide(v, d)
        d = p
    return rank


def mult(x, y):
    a, b, c, d = x
    r, s, t, u = y
    return (a*r+b*t) % 5, (a*s+b*u) % 5, (c*r+d*t) % 5, (c*s+d*u) % 5


def inv(x):
    a, b, c, d = x
    return d, -b % 5, -c % 5, a


def neg(x):
    return tuple(-u % 5 for u in x)


def group():
    elements = [g for g in product(range(5), repeat=4) if (g[0]*g[3]-g[1]*g[2]) % 5 == 1]
    first = {mult(mult(inv(x), (4, 4, 0, 4)), x) for x in elements}
    powers, order, table = {}, {}, {}
    for x in elements:
        line = [I]
        for j in range(60):
            line.append(mult(line[-1], x))
        powers[x] = line
        order[x] = t = line[1:].index(I)+1
        if t in (10, 5):
            val = (1, -1) if (x if t == 10 else neg(x)) in first else (0, 1)
            a = val if t == 10 else times(val, -1)
        else:
            a = ({1: 2, 2: -2, 3: -1, 4: 0, 6: 1}[t], 0)
        b = conj(a)
        sym = [ONE, a]
        for j in range(2, 6):
            sym.append(add(mul(a, sym[-1]), times(sym[-2], -1)))
        table[x] = (ONE, sym[2], conj(sym[2]), mul(a, b), sym[4], a, b, sym[3], sym[5])
    return elements, powers, order, table


def subgroups(G):
    # Retain generators, so the closure search uses only right multiplication by them.
    seen = {frozenset({I}): ()}
    todo = list(seen)
    prod = {x: {y: mult(x, y) for y in G} for x in G}
    for H in todo:
        for x in G:
            if x in H:
                continue
            gen = seen[H]+(x,)
            q = [I]
            reached = {I}
            for a in q:
                for b in gen:
                    c = prod[a][b]
                    if c not in reached:
                        q.append(c)
                        reached.add(c)
            K = frozenset(reached)
            if K not in seen:
                seen[K] = gen
                todo.append(K)
    return sorted(seen, key=lambda H: (len(H), sorted(H)))


def pprod(x, y):
    return tuple(x[j] for j in y)


def pinv(x):
    return tuple(x.index(j) for j in range(5))


"""Character projections, weighted support, Gaussian tests and spectral loss."""


def packets(a):
    el, powers, orders, table = group()
    named = {'Psi2': (1, 0, -1, 1, 0), 'triple': (-1, 1, 0, 0, 0)}
    for name, v in named.items():
        k = 2 if name == 'Psi2' else 1
        x = {g: lin(v, row) for g, row in table.items()}
        y = {g: lin((0,)+v[1:], row) for g, row in table.items()}
        a.check('signed projection', total(mul(x[g], y[g]) for g in el) == (120*k, 0))
        a.check('constant', total(x.values()) == (120*v[0], 0))
        a.check('nonlinear', total(y.values()) == ZERO)
        a.reject('honest', all(t >= 0 for t in v))
        for g in el:
            z, w = (2, 0), x[g]
            for j in range(2, orders[g]+2):
                z, w = w, total((mul(w, x[g]), times(z, -1)))
                a.check('power identity', w == x[powers[g][j]])
    counts = {}
    for dim in (5, 9):
        hist = {}
        # Squared norms at most four. The single +/-2 case is included.
        cases = [([i], (k,)) for i in range(dim) for k in (2, -2)]
        for s in range(1, 5):
            cases += list(product(combinations(range(dim), s), product([-1, 1], repeat=s)))
        for support, signs in cases:
            v = [0]*dim
            for j, value in zip(support, signs):
                v[j] = value
            if sum(x*y for x, y in zip(v, DIMS)) != 2:
                continue
            m, k = v[0], sum(x*x for x in v[1:])
            a.check('perfect alternative', min(v) >= 0 or 3*k+m*m >= 4)
            if min(v) >= 0:
                continue
            vals = {g: lin(v, row) for g, row in table.items()}
            cyclic = True
            for g in el:
                z, w = (2, 0), vals[g]
                for j in range(2, orders[g]+2):
                    z, w = w, total((mul(w, vals[g]), times(z, -1)))
                    if w != vals[powers[g][j]]:
                        cyclic = False
                        break
                if not cyclic:
                    break
            key = (k, m, int(cyclic))
            hist[key] = hist.get(key, 0)+1
        counts[str(dim)] = [list(z)+[v] for z, v in sorted(hist.items())]
    return counts


def simplex(a, nonlin, w, R, r):
    k = nonlin+1/w**2
    a.check('support threshold', 1 < R < w <= 2 and R**2*k > 4)
    a.check('strict negative rational', 2*r*k*R > 2*(1+r*r*k))
    a.reject('zero linear variance', R**2*nonlin > 4)
    result = []
    for N in (5, 10, 17, 34, 51):
        M = [F(1)]
        for j in range(1, N+1):
            # Coefficient recurrence for exp(sum z^j r^2 k/j).
            M.append(r*r*k*sum(M)/j)
        down = sum(j*x for j, x in enumerate(M))
        up = sum((N-j)*x for j, x in enumerate(M))
        a.check('length symmetry', down == r*r*k*up)
        pair = 2*r*k*R*up/(N*sum(M))
        a.check('weighted Rayleigh', pair == 2*r*k*R/(1+r*r*k))
        a.reject('opposite sign', 2+pair < 0)
        if N <= 17:
            def visit(n, m):
                if n == 0:
                    return F(1)
                if m == 0:
                    return F(0)
                return sum((r*r*k/m)**h/F(factorial(h))*visit(n-m*h, m-1)
                           for h in range(n//m+1))
            for j in range(1, N+1):
                a.check('multiplicity norm', visit(j, j) == M[j])
        result.append([N, pair, sum(M)])
    return [nonlin, w, R, r, result]


def lengths(a):
    out = []
    for w in (F(5, 4), F(3, 2), F(9, 5), F(2)):
        tops = []
        for R in (w-F(1, 5), w-F(1, 10)):
            cells = [(F(x, 12), F(y, 12)) for x in range(25) for y in range(25)
                     if x+w*y <= 12*R]
            top = F(0)
            for (x, y), (z, v) in product(cells, repeat=2):
                extra = z+v-x-y
                if extra < 0:
                    continue
                a.check('no pole shift', y+v <= 2*R/w)
                a.check('pole density', y+v+extra == z-x+2*v <= 2*R/w < 2)
                top = max(top, y+v+extra)
            if w == 2:
                a.check('equal charge boundary', top <= R)
            else:
                a.reject('linear ignored', top <= R)
            tops.append(top)
        out.append([w, tops])
    return out


def run_pole():
    a = Audit()
    result = [simplex(a, 2, F(5, 4), F(31, 25), F(8, 13)),
              simplex(a, 1, F(9, 5), F(7, 4), F(7, 8))]
    return a.receipt(dict(classes=packets(a), tests=result, costs=lengths(a)))


EXPECTED = {'pole': '2ec76c538244673b7aea8b4cd891a2794261ece6b9b57cb034493f9e03490db4'}
MUTATIONS = [('linear measure', 'pole', 'nonlin+1/w**2', 'nonlin+1/w'), ('ignore constant', 'pole', 'nonlin+1/w**2', 'nonlin+0/w**2'), ('downward recurrence', 'pole', 'r*r*k*sum(M)/j', 'r*r*k*sum(M)/(j+1)'), ('factorial', 'pole', 'F(factorial(h))', 'F(1)'), ('pair weight', 'pole', '2*r*k*R*up', 'r*k*R*up'), ('constant sign', 'pole', '(-1, 1, 0, 0, 0)', '(1, 1, 0, 0, 0)'), ('cycle sign', 'pole', 'mul(w, x[g]), times(z, -1)', 'mul(w, x[g]), times(z, 1)'), ('wrong packet', 'pole', '(1, 0, -1, 1, 0)', '(1, 0, 1, 1, 0)'), ('charge one', 'pole', 'z-x+2*v', 'z-x+v'), ('drop one slot', 'pole', 'y+v+extra ==', 'y+extra =='), ('support corner', 'pole', 'R < w <= 2', 'R < w < F(3, 2)'), ('wrong parity count', 'pole', '3*k+m*m >= 4', '3*k+m*m > 4')]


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
