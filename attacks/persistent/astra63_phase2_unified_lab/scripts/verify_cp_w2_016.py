#!/usr/bin/env python3
"""CP-W2-016. Exact arithmetic, independent of other files. Python standard library."""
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


"""Exact finite controls for the cube switches, log phase, spectral scale and CDF."""


def cube(a):
    G, powers, order, rows = group()
    pool = [g for g in G if order[g] in (5,10)]
    a.check('binary population',len(G)==120 and len(pool)==48)
    total = 0
    for g in pool:
        h = powers[g][3]
        a.check('cube stays on cyclic subgroup',set(powers[h])==set(powers[g]))
        a.check('order preserved',order[g]==order[h])
        if order[g]==10:
            a.reject('squaring harmless',order[powers[g][2]]==10)
        diff = add(rows[h][6],times(rows[g][6],-1))
        a.check('square of trace difference',mul(diff,diff)==(5,0))
        total += mul(diff,diff)[0]
        for j in range(1,31):
            f,t = rows[powers[g][j]],rows[powers[h][j]]
            for u,v in zip(f,t):
                a.check('power action is rational conjugation',v==conj(u))
                if not u[1]:
                    a.check('rational character unchanged',v==u)
            a.check('both spin orientations',f[5]==t[6] and t[5]==f[6])
        for d in range(1,41):
            from math import gcd
            a.check('compositum order',d*order[g]//gcd(d,order[g])==d*order[h]//gcd(d,order[h]))
    return F(total,len(G))


def short_moments(a):
    # Compare to the exact Wick contraction plus Bernoulli collision terms.
    rows = []
    for d in (3,5,7,13):
        w = F(1,d)
        for r in (3,4,5):
            u = [j%4-2 for j in range(r)]
            v = [(3*j+1)%5-2 for j in range(r)]
            B = w*(1-w)
            cum = w*(1-w)**4+(1-w)*w**4-3*B*B
            c11 = B*sum(x*x for x in u)
            c22 = B*sum(x*x for x in v)
            c12 = B*sum(x*y for x,y in zip(u,v))
            ex2,ex22 = F(0),F(0)
            for bits in product((0,1),repeat=r):
                prob = w**sum(bits)*(1-w)**(r-sum(bits))
                s = sum(x*(b-w) for x,b in zip(u,bits))
                t = sum(x*(b-w) for x,b in zip(v,bits))
                ex2 += prob*s*s
                ex22 += prob*s*s*t*t
            correction = cum*sum(x*x*y*y for x,y in zip(u,v))
            a.check('centered second moment',ex2==c11)
            a.check('mixed Wick expansion',ex22==c11*c22+2*c12*c12+correction)
            a.reject('drop Bernoulli collision at finite size',ex22==c11*c22+2*c12*c12)
            rows.append([d,r,c11,ex22])
    return rows


def compression(a):
    # Algebraic Fourier version. Compare integrated coherent-vector error
    # with the boundary loss and the double-integral Fejer bound.
    for n in range(2,33):
        for s in range(0,2*n+1):
            band = {s:F(1,2),-s:F(1,2)} if s else {0:F(1)}
            loss = F(0)
            for i in range(n):
                loss += sum(c*c for k,c in band.items() if not 0<=i+k<n)
            ideal = sum(c*c for c in band.values())
            measured = sum(max(0,n-abs(k))*v*v for k,v in band.items())
            a.check('omitted coordinates',loss+measured==n*ideal)
            a.check('Fejer coupling',loss==min(n,s)*ideal)
            if s:
                a.reject('no boundary loss',loss==0)
            # Phase derivative is twice the normalized time derivative with
            # frequency s/2. Parseval of the Toeplitz diagonals.
            V = sum(max(0,n-abs(k))*k*k*v*v for k,v in band.items())
            a.check('phase derivative sign and factor',V==s*s*measured)
            a.check('HS loss',V <= n**3*ideal)
            if s:
                z = F(s,2)
                for v in range(1,7):
                    log_wave = F(1,v)
                    derivative = -2*v*z*log_wave
                    a.check('power log derivative',derivative==-2*z)
                    a.reject('mirror orientation',derivative==2*z)


def interval(a,weight):
    def arctan(n,k):
        return sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(k))
    pi_lo = 16*arctan(5,16)-4*arctan(239,17)
    pi_hi = 16*arctan(5,17)-4*arctan(239,16)
    a.check('pi bracket',3<pi_lo<pi_hi<F(22,7))
    var = weight*F(4**2-3**2,4)
    a.check('slope variance',var==F(7,2))
    edge = 4*var
    C = 2*edge
    a.check('normal threshold',edge==14 and C==28)
    def series(k):
        return sum(F((-1)**j,1)/(C**j*factorial(j)*(2*j+1)) for j in range(k))
    lo_series,hi_series = series(12),series(13)
    a.check('signed CDF bracket',lo_series<series(14)<series(15)<hi_series)
    def lower_root(x):
        return F(isqrt((x*10**40).__floor__()),10**20)
    lo = (F(1,2)-hi_series/lower_root(C*pi_lo))/pi_hi
    hi = (F(1,2)-lo_series/(lower_root(C*pi_hi)+F(1,10**20)))/pi_lo
    a.check('positive bulk and precision',F(1,10)<lo<hi<F(1,7) and hi-lo<F(1,10**15))
    return [int(lo*10**14),int(hi*10**14)+1]


def run_reflex():
    a = Audit()
    weight = cube(a)
    a.check('prime trace energy',weight==2)
    gen = short_moments(a)
    compression(a)
    c = interval(a,weight)
    return a.receipt(dict(energy=weight,contractions=gen,scaled_1e14=c))


EXPECTED = {'reflex': 'e0c62b9ffc91f2c19eb20fa2ed7440655e52ee9f54fa90053188a4990cc7b02a'}
MUTATIONS = [('order lost', 'reflex', 'h = powers[g][3]', 'h = powers[g][2]'), ('half the classes', 'reflex', 'order[g] in (5,10)', 'order[g] in (5,)'), ('sum instead of difference', 'reflex', 'times(rows[g][6],-1)', 'times(rows[g][6],1)'), ('rational overreach', 'reflex', 'v==conj(u)', 'v==u'), ('opposite spin omitted', 'reflex', 'f[5]==t[6]', 'f[5]==t[5]'), ('wrong conditioning', 'reflex', 's = sum(x*(b-w)', 's = sum(x*b'), ('wrong variance', 'reflex', 'B = w*(1-w)', 'B = w'), ('lost pairing', 'reflex', '2*c12*c12+correction', 'c12*c12+correction'), ('Gaussian at finite depth', 'reflex', '-3*B*B', '-2*B*B'), ('drop first slot', 'reflex', 'not 0<=i+k<n', 'not 1<=i+k<n'), ('wrap all frequencies', 'reflex', 'min(n,s)*ideal', 's*ideal'), ('incorrect diagonal length', 'reflex', 'max(0,n-abs(k))*k*k', 'max(0,n-abs(k)+1)*k*k'), ('reject mirror derivative', 'reflex', '-2*v*z*log_wave', '2*v*z*log_wave'), ('log divisor', 'reflex', 'log_wave = F(1,v)', 'log_wave = F(1)'), ('peak at three', 'reflex', '4**2-3**2', '4**2-2**2'), ('wrong normal scaling', 'reflex', 'edge = 4*var', 'edge = var'), ('wrong CDF direction', 'reflex', 'series(12),series(13)', 'series(12),series(12)'), ('wrong active fraction', 'reflex', '/pi_hi', '/(2*pi_hi)')]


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
