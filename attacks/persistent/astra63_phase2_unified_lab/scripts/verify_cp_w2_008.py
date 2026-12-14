#!/usr/bin/env python3
"""CP-W2-008. Exact arithmetic, independent of other files. Python standard library."""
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


"""Class restrictions and simultaneous support deletion on ordered matrix words."""
from math import comb, gcd, factorial


def axes(a):
    G, pw, o, table = group()
    h = [D for D in subgroups(G) if neg(I) in D]
    lines = {z:[D for D in h if len(D) == 2*z] for z in (3,5)}
    a.check('axes', [len(lines[z]) for z in (3,5)] == [10,6])
    profile = Counter()
    for D in h:
        counts = tuple(sum(x <= D for x in lines[z]) for z in (3,5))
        profile[len(D)//2,counts] += 1
        a.check('proper masks', D == frozenset(G) or counts in ((0,0),(0,1),(1,0),(4,0)))
    a.check('tetrahedral masks', profile[12,(4,0)] == 5)
    for x in G:
        d = o[x]//gcd(o[x],2)
        require(d in (1,2,3,5), ('projective order',d))
        u,b,c,f = table[x][5:]
        for col in (5,6):
            v = table[x][col]
            for j in range(2,13):
                q = add(mul(v,table[pw[x][j-1]][col]),times(table[pw[x][j-2]][col],-1))
                a.check('power recurrence', q == table[pw[x][j]][col])
        R = total((u,b,times(c,2),times(f,3)))
        E = total((u,b,c,times(f,2)))
        V = total((b,c,f))
        a.check('central support', R == (times(b,15) if d == 1 else ZERO))
        a.check('three support', E == (times(b,10) if d == 1 else b if d == 3 else ZERO))
        a.check('five support', V == (times(b,6) if d == 1 else b if d == 5 else ZERO))
        a.check('affine charge', add(add(V,E),times(R,-1)) == b)
        a.check('involution', d != 2 or b == ZERO)
        for D in h:
            i,j = [sum(line <= D for line in lines[z]) for z in (3,5)]
            val = total((times(R,2*(1-i-j)),times(E,3*i),times(V,5*j)))
            count = int(x in D)  # membership in this lift of D
            if d in (1,2):
                a.check('central pinching', val == times(b,30*count))
            else:
                # Average membership over all cyclic axes of this order.
                den = len(lines[d])
                num = sum(line <= D for line in lines[d])
                a.check('fusion of powers', times(val,den) == times(b,30*num))
    # Angles are uniform by conjugacy of the Sylow subgroups.
    a.reject('tetrahedral automatic', 4*0-3*1 >= 0)
    a.reject('two-axis relaxation', 2*0-1 >= 0)
    return sorted((k[0], *k[1], n) for k,n in profile.items())


UNIT8 = (1,0,0,1)
NIL8 = (0,0,0,0)


def matrix_product(x,y):
    i,j,k,h = x
    p,q,r,s = y
    return (i*p+j*r, i*q+j*s, k*p+h*r, k*q+h*s)


def accumulate(store, key, value, scale=1):
    store[key] = tuple(u+scale*v for u,v in zip(store.get(key,NIL8),value))


def signed_words(a):
    # axis 0 denotes the central contribution, 1,2,3 distinct rotations.
    # Equal numeric labels denote repeated occurrences of the same large prime.
    letters = [(0,0,(2,0,0,1)), (1,0,(1,1,1,-2)), (2,0,(-1,2,2,2)),
               (3,0,(2,-1,-1,1)), (0,1,(1,2,2,3)), (1,2,(3,1,1,0)),
               (2,2,(3,1,1,0)), (3,4,(-1,1,1,1))]
    a.reject('commuting model', matrix_product(letters[0][2],letters[1][2]) ==
             matrix_product(letters[1][2],letters[0][2]))
    # A mask is a set of allowed axes. Also test non-singleton masks.
    def direct(deg, axes_set, budget):
        answer = {}
        relaxed = {}
        for word in product(letters, repeat=deg):
            M, all_high = UNIT8, 0
            used, other = [0]*len(axes_set), [0]*len(axes_set)
            for axis, prime, val in word:
                M = matrix_product(M, val)
                all_high |= prime
                for i,D in enumerate(axes_set):
                    if axis and not (1 << (axis-1)) & D:
                        used[i] |= prime
                        other[i] += int(prime == 0)
            if all_high.bit_count() <= budget:
                continue
            cost = [p.bit_count()+v for p,v in zip(used,other)]
            if min(cost) > budget:
                accumulate(answer,0,M)
            if min(cost) >= budget:
                accumulate(relaxed,0,M)
        return answer.get(0,NIL8), relaxed.get(0,NIL8)

    def sieve(maxdeg, axes_set, budget):
        # -1 is the extra small-support event on all high primes.
        events = [-1]+list(axes_set)
        out = {}
        for mask in range(1 << len(events)):
            E = [D for i,D in enumerate(events) if (mask >> i)&1]
            size = len(E)
            for caps in product([t for t in range(8) if t.bit_count() <= budget], repeat=size):
                low = {}
                for axis, prime, matrix in letters:
                    hit = tuple(int(D == -1 or (axis and (D >> (axis-1)) % 2 == 0)) for D in E)
                    if any(h and prime and not (prime & t) for h,t in zip(hit,caps)):
                        continue
                    shape = tuple(int(h and not prime and D != -1) for h,D in zip(hit,E))
                    accumulate(low,shape,matrix)
                poly = {(0,)*size:UNIT8}
                for d in range(maxdeg+1):
                    following = {}
                    for key,M in poly.items():
                        w = (-1)**size
                        for t,s in zip(caps,key):
                            c = t.bit_count()
                            w *= sum((-1)**j*comb(3-c,j)
                                     for j in range(min(3,budget-s)-c+1))
                        if w:
                            accumulate(out,d,M,w)
                        if d == maxdeg:
                            continue
                        for shape,X in low.items():
                            z = tuple(x+y for x,y in zip(key,shape))
                            if all(t.bit_count()+u <= budget for t,u in zip(caps,z)):
                                accumulate(following,z,matrix_product(M,X))
                    poly = following
        return [out.get(i,NIL8) for i in range(maxdeg+1)]

    data = []
    for tests in [(1,2,4), (3,4), (1,6)]:
        for r in (0,1):
            values = sieve(5, tests, r)
            for d in range(6):
                expected,relaxed = direct(d,tests,r)
                a.check('multiset sieve', values[d] == expected)
                if d == 3 and r == 1:
                    a.reject('non-strict defect', relaxed == values[d])
            a.check('actual signal', values[-1] != NIL8)
            data.append(values)
    return data


def extremum(a):
    # Prime squares use the number of roots in a unit class.
    worst = 0
    for m in range(2,241):
        units = [x for x in range(m) if gcd(x,m)==1]
        counts = Counter(x*x%m for x in units)
        omega = sum(m%d == 0 and all(d%j for j in range(2,d))
                    for d in range(2,m+1))
        a.check('unit root bound', max(counts.values()) <= 2**(omega+1))
        a.check('equal fibres', len(set(counts.values())) == 1)
        worst = max(worst,max(counts.values()))
    for e in range(1,6):
        row = (2,3,5,7)
        for g in range(1,5):
            m = 7**(g*e)+1
            f = Counter()
            for choices in product(row, repeat=e):
                value = weight = 1
                for p in choices:
                    value *= p**g
                    weight *= p-4
                a.check('strict length', value < m)
                f[value%m] += weight
            a.check('high moment', sum(w*w for w in f.values()) <=
                    factorial(e)*sum((p-4)**2 for p in row)**e)
        a.reject('alias at small modulus', pow(7,e,5) != pow(2,e,5))
    return worst


def run_axis():
    a = Audit()
    data = axes(a)
    hist = extremum(a)
    answers = signed_words(a)
    return a.receipt(dict(axes=data, most_roots=hist, coupled=answers))


EXPECTED = {'axis': 'b8c81693f2454641e1ff54975ddf5accff2c2833367a74a3976107943480721d'}
MUTATIONS = [('central charge', 'axis', 'times(c,2),times(f,3)', 'times(c,2),times(f,2)'), ('order three vector', 'axis', 'u,b,c,times(f,2)', 'u,b,c,times(f,1)'), ('order five vector', 'axis', 'V = total((b,c,f))', 'V = total((u,c,f))'), ('wrong normalizer', 'axis', 'times(R,2*(1-i-j))', 'times(R,1-i-j)'), ('reverse lift', 'axis', 'a = val if t == 10 else times(val, -1)', 'a = val if t == 5 else times(val, -1)'), ('wrong projective order', 'axis', 'o[x]//gcd(o[x],2)', 'o[x]'), ('wrong axis counts', 'axis', 'len(D) == 2*z]', 'len(D) == z]'), ('repeat as new', 'axis', 'all_high |= prime', 'all_high += prime'), ('skip central high', 'axis', 'int(D == -1 or (axis', 'int((D == -1 and axis) or (axis'), ('count powers', 'axis', 'other[i] += int(prime == 0)', 'other[i] += 1'), ('drop a constraint', 'axis', 'int(h and not prime and D != -1)', 'int(h and not prime and D == -1)'), ('invert event signs', 'axis', 'w = (-1)**size', 'w = 1**size'), ('invert subset signs', 'axis', '(-1)**j*comb(3-c,j)', '1**j*comb(3-c,j)'), ('wrong incidence', 'axis', 'not (prime & t)', 'not (prime | t)'), ('bad matrix product', 'axis', 'i*p+j*r, i*q+j*s', 'i*p-j*r, i*q+j*s'), ('wrong harmonic', 'axis', 'value *= p**g', 'value *= p**(g+1)'), ('square roots', 'axis', 'Counter(x*x%m for x in units)', 'Counter((x-x)%m for x in units)')]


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
