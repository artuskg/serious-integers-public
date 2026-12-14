#!/usr/bin/env python3
"""CP-W2-002. Exact arithmetic, independent of other files. Python standard library."""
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


"""Monomial columns, central sectors, packets and the class labels in each prime term."""

A = (3, -1, 1, 0, 2)
B = (3, 0, 2, 1, 0)
PSI = (1, 0, -1, 1, 0)


def on_sites(mapping, sites):
    return [[mapping[mult(inv(x), y)] for y in sites] for x in sites]


def spin(x):
    a, b, c, d = x
    return a+c+d, b+c+d, c+d, d


def charged(abcd):
    u, v, w, t = spin(abcd)
    return u, v-w, w, t


def cone(a, T, sub, order):
    # For proper restrictions on the binary group use the full 120-element cover.
    rays = []
    for charge, scale in [(True, 1), (False, 2)]:
        for j, w in product(range(3), range(2)):
            u, v, t = [scale*int(j == i) for i in range(3)]
            x = (u-w, v-w, w-t, t)
            a.check('coordinate inverse', spin(x) == (u, v, w, t))
            y = charged(x) if charge else x
            values = {g: lin(y, row[5:]) for g, row in T.items()}
            for H in sub[:-1]:
                a.check('proper on extremal rays', psd_rank(on_sites(values, sorted(H))) >= 0)
            rays.append([int(charge), list(x), list(y)])
    bad = (0, -1, 1, 0)  # u=1,v=0,w=1,t=0
    values = {g: lin(bad, row[5:]) for g, row in T.items()}
    a.check('monomial positive', spin(bad) == (1, 0, 1, 0))
    a.reject('free tetrahedral column', all(
        psd_rank(on_sites(values, sorted(H))) >= 0 for H in sub if len(H) == 24))
    a.check('proper projects small', max(len(H)//(1+int(neg(I) in H))
                                         for H in sub[:-1]) == 12)
    checks = []
    for N in (184, 185):
        for raw, marker in (((N, -1, 2*N, 3*N), False), ((-N, -1, -N, 3*N), True)):
            v = charged(raw) if marker else raw
            a.check('flat shield spectrum', v == (N, -1, 2*N, 3*N))
            top = sum(d*abs(k) for d, k in zip(DIMS[5:], raw))
            z = (top, 0, 0, 0, 0)+raw
            values = {g: lin(z, row) for g, row in T.items()}
            for H in sub[:-1]:
                a.check('shield proper', psd_rank(on_sites(values, sorted(H))) >= 0)
            a.check('shield squares', not any(map(negative, values.values())))
            a.reject('shield genuine', min(z) >= 0)
            checks.append([N, int(marker), top])
    return [rays, checks]


def monomial(a, G, T, pw, order):
    H = DIMS[5:]
    a.check('spin dimensions', H == (2, 2, 4, 6))
    rot = []
    for n, weight, wanted in ((10, 1, (1, 0, 1, 1)), (10, 3, (0, 1, 1, 1)),
                              (6, 1, (1, 1, 1, 2))):
        r = next(g for g in G if order[g] == n and (n != 10 or T[g][5] == (0, 1)))
        for x in G:
            if mult(mult(x, r), inv(x)) == inv(r):
                a.check('inverting lift', pw[x][2] == neg(I))
                break
        else:
            raise ValueError('inverting lift absent')
        for i in range(4):
            # Average the primitive linear character and its inverse.
            s = total(mul(T[pw[r][j]][i+5], T[pw[r][j*weight % n]][5]) for j in range(n))
            a.check('rotation line', s == (2*n*wanted[i], 0))
        rot.append([n, weight, wanted])
        if weight == 1:
            normal = (0, 0, 0, 1) if n == 10 else (0, 0, 1, 1)
            for i in range(4):
                s = total(times(T[pw[r][j]][i+5], (-1)**j) for j in range(n))
                a.check('inverting line real part', s == (2*n*normal[i], 0))
                a.check('inverting line imaginary part', all(
                    T[mult(x, y)][i+5] == ZERO for y in pw[r][:n]))
            rot.append([2*n, -1, normal])
    return rot


def controls(a, G, T, pw, order, sub):
    quotient = [sorted(x for x in H if x < neg(x)) for H in sub[:-1] if neg(I) in H]
    a.check('proper projected groups', len(quotient) == 58)
    failures = []
    for name, vec in [('Psi2', PSI), ('A', A), ('B', B), ('D19', D19)]:
        values = {x: lin(vec, v) for x, v in T.items()}
        wrong = Counter()
        tests = [sorted(h) for h in sub[:-1]] if len(vec) == 9 else quotient
        for sites in tests:
            r = psd_rank(on_sites(values, sites))
            is_bad = name == 'Psi2' and len(sites) == 10
            a.check('failure location', (r < 0) == is_bad)
            if r < 0:
                wrong[len(sites)] += 1
        if name in ('A', 'B', 'D19'):
            a.check('virtual square', all(not negative(y) for y in values.values()))
        a.check('honest iff B', (min(vec) >= 0) == (name == 'B'))
        failures.append([name, sorted(wrong.items())])
    for x in G:
        a.check('pointwise C5 pair', order[x] not in (1, 2, 5, 10) or lin(A, T[x]) == lin(B, T[x]))
        val = lin(PSI, T[x])
        if order[x] in (5, 10):
            a.check('unit inverse pair', val in ((-1, 1), (0, -1)))
        else:
            a.check('trivial inverse pair', val == (2, 0))
        x0, x1 = (2, 0), val
        for k in range(2, 11):
            x0, x1 = x1, total((mul(val, x1), times(x0, -1)))
            a.check('cyclic powers', x1 == lin(PSI, T[pw[x][k]]))
    a.reject('pair globally equal', all(lin(A, T[x]) == lin(B, T[x]) for x in G))
    six = []
    for d in (1, 2):
        base = [I, (4, -d % 5, 0, 4), (4, 0, pow(d, -1, 5), 4)]
        z = base+[neg(x) for x in base]
        v = [1]*3+[-1]*3
        value = total(times(lin(D19, T[mult(inv(x), y)]), c*f)
                      for x, c in zip(z, v) for y, f in zip(z, v))
        six.append(value)
    a.check('orient both', sorted(six) == [(24, 48), (72, -48)])
    a.reject('orientation free', all(not negative(v) for v in six))
    return dict(proper=failures, binary=six)


def ordinary(a):
    def cycle(*strings):
        x = list(range(5))
        for q in strings:
            for i, j in zip(q, q[1:]+q[:1]):
                x[int(i)-1] = int(j)-1
        return tuple(x)
    sites = [cycle(), cycle('345'), cycle('354'), cycle('13', '24'),
             cycle('14325'), cycle('15234')]
    weights = [1, 1, 1, -1, -1, -1]
    perms = [x for x in permutations(range(5))
             if sum(x[i] > x[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
    class5a = {pprod(pprod(pinv(y), cycle('12345')), y) for y in perms}
    count = Counter()
    for x, c in zip(sites, weights):
        for y, d in zip(sites, weights):
            k = pprod(pinv(x), y)
            fixed = sum(i == g for i, g in enumerate(k))
            key = {5: 0, 1: 1, 2: 2}.get(fixed, 3 if k in class5a else 4)
            count[key] += c*d
    readings = []
    for ordinary_vals in ((13, 5, 1), (13, 1, 4)):
        vals = [(b, 0) for b in ordinary_vals]+[(4, -2), (2, 2)]
        readings.append(lin([count[i] for i in range(5)], vals))
    a.check('opposite triplet', readings == [(54, -36), (96, -36)])
    a.reject('same sign A and B', negative(readings[0]) == negative(readings[1]))
    return readings


def run_sector():
    a = Audit()
    el, pw, order, table = group()
    subs = subgroups(el)
    a.check('binary subgroup count', len(subs) == 76)
    for i, j in product(range(9), repeat=2):
        a.check('character orthogonality',
                total(mul(t[i], t[j]) for t in table.values()) == (120*int(i == j), 0))
    for x in el:
        cls = {mult(mult(inv(h), x), h) for h in el}
        a.check('orientation', all(row == times(mate, -1) for row, mate in
                                   zip(table[x][5:], table[neg(x)][5:])))
        for y in el:
            v = total(mul(s, t) for s, t in zip(table[x][5:], table[y][5:]))
            a.check('class difference', times(v, len(cls)) ==
                    (60*(int(y in cls)-int(neg(y) in cls)), 0))
    return a.receipt(dict(columns=monomial(a, el, table, pw, order),
                          cone=cone(a, table, subs, order), ordinary=ordinary(a),
                          controls=controls(a, el, table, pw, order, subs)))


"""Two evaluations of the full-group path sum. The coefficient blocks do not commute."""

ID = (ONE, ZERO, ZERO, ONE)
O = (ZERO,)*4


def prod(M, N):
    a, b, c, d = M
    x, y, z, w = N
    return (add(mul(a, x), mul(b, z)), add(mul(a, y), mul(b, w)),
            add(mul(c, x), mul(d, z)), add(mul(c, y), mul(d, w)))


def plus(M, N):
    return tuple(map(add, M, N))


def scale(M, q):
    return tuple(mul(x, q) for x in M)


def trace(M):
    return add(M[0], M[3])


def power(M, k):
    r = ID
    for _ in range(k):
        r = prod(r, M)
    return r


def projective():
    G, _, _, T = group()
    S = [x for x in G if x < neg(x)]
    pos = {g: j for j, x in enumerate(S) for g in (x, neg(x))}
    h = [frozenset(pos[x] for x in H) for H in subgroups(G) if neg(I) in H]
    H = sorted(h, key=lambda u: (len(u), sorted(u)))
    first = pos[I]
    # Keep the positive lift of the identity.
    S[first] = I
    lift = [[mult(x, y) for y in S] for x in S]
    m = [[pos[x] for x in row] for row in lift]
    s = [[1 if S[pos[x]] == x else -1 for x in row] for row in lift]
    return first, S, T, m, s, H


def lattice(a, H):
    mob = {}
    for j in reversed(range(len(H))):
        mob[j] = int(H[j] == H[-1])-sum(w for k, w in mob.items() if H[j] < H[k])
        a.check('subgroup inversion', sum(w for k, w in mob.items() if H[j] <= H[k])
                == int(j == len(H)-1))
    step = [[next(k for k, U in enumerate(H) if sub <= U and x in U)
             for x in range(60)] for sub in H]
    for j, sub in enumerate(H):
        for k, U in enumerate(H):
            if sub <= U:
                a.check('minimal join', all(H[step[j][x]] <= U for x in U))
    return mob, step


def pairs(y):
    return tuple((v, 0) for v in y)


def run_paths():
    a = Audit()
    first, G, T, m, s, H = projective()
    a.check('59 groups', len(H) == 59 and len(H[-1]) == 60)
    mob, step = lattice(a, H)
    char = [T[g][6] for g in G]
    Y = [pairs(v) for v in ((3, 1, 1, 1), (-1, 2, 2, 0), (1, 0, 0, 3), (2, 1, 1, 2))]
    a.reject('commuting shortcut', prod(Y[0], Y[1]) == prod(Y[1], Y[0]))
    a.reject('cyclic means unordered',
             trace(prod(power(Y[0], 2), power(Y[1], 2))) == trace(power(prod(Y[0], Y[1]), 2)))
    X = [tuple(total(times(t, y[j][0]) for y, t in zip(Y, T[g][5:]))
               for j in range(4)) for g in G]
    arg = [[scale(X[j], (s[i][j], 0)) for j in range(60)] for i in range(60)]
    n = 5

    def read(L):
        return total(mul(char[x], trace(v)) for x, v in L.items())

    def advance(L, indices):
        out = {}
        for i, A in L.items():
            for j in indices:
                t = m[i][j]
                out[t] = plus(out.get(t, O), prod(A, arg[i][j]))
        return out

    values = []
    for sub in H:
        v = {first: ID}
        row = [read(v)]
        for _ in range(n):
            v = advance(v, sub)
            row.append(read(v))
        values.append(row)
    # Values here have the factor 2 from the marking left in.
    W = [total(times(values[j][k], c) for j, c in mob.items()) for k in range(n+1)]
    for k in range(n+1):
        a.check('full moment', values[-1][k] == times(trace(power(Y[1], k)), 2*30**k))
    a.check('short paths cancel', W[0] == W[1] == ZERO)
    a.reject('proper words suffice', all(x == ZERO for x in W))
    # Direct evolution with generated subgroup retained, without inversion.
    state = {(first, 0): ID}
    counts = {(first, 0): 1}
    history = []
    for k in range(n+1):
        a.check('ordered count', sum(counts.values()) == 60**k)
        full = len(H)-1
        mass = sum(y for (i, j), y in counts.items() if j == full)
        inverted_mass = sum(v*len(H[j])**k for j, v in mob.items())
        a.check('generating count', mass == inverted_mass)
        result = read({i: A for (i, j), A in state.items() if j == full})
        a.check('direct path sum', result == W[k])
        history.append(mass)
        if k == n:
            break
        nxt, ncounts = {}, Counter()
        for (i, j), A in state.items():
            for x in range(60):
                key = m[i][x], step[j][x]
                nxt[key] = plus(nxt.get(key, O), prod(A, arg[i][x]))
                ncounts[key] += counts[i, j]
        state, counts = nxt, ncounts
    # Multiplication on the 45-site compression. Check both left and right
    # orientation, including the effect of changing one chosen lift.
    sites = [i for i, x in enumerate(char) if x != ZERO]
    a.check('45 marked', len(sites) == 45 and total(mul(x, x) for x in char) == (60, 0))
    for flip in (None, sites[0]):
        def lift(i):
            return neg(G[i]) if i == flip else G[i]
        for h in sites:
            result = O
            for j in sites:
                group_element = mult(inv(lift(h)), lift(j))
                block = tuple(total(times(t, y[l][0]) for y, t in zip(Y, T[group_element][5:]))
                              for l in range(4))
                result = plus(result, scale(block, T[lift(j)][6]))
            a.check('marked intertwiner', result == scale(Y[1], times(T[lift(h)][6], 30)))
    # Omitting the central sign in the product is a real mutation.
    bad = total(mul(char[m[i][j]], trace(prod(X[i], X[j])))
                for i in range(60) for j in range(60))
    a.reject('drop lift signs', bad == values[-1][2])
    return a.receipt(dict(mobius=[list(k)+[v] for k, v in sorted(
        Counter((len(H[j]), x) for j, x in mob.items()).items())],
        total_mobius=sum(map(abs, mob.values())), counters=history, doubled_values=W,
        doubled_full=values[-1]))


"""Finite differences, distinct labels, noncommuting products and strict rank."""

int_I = (1, 0, 0, 1)
int_O = (0,)*4


def int_prod(M, N):
    a, b, c, d = M
    x, y, z, w = N
    return a*x+b*z, a*y+b*w, c*x+d*z, c*y+d*w


def int_plus(M, N):
    return tuple(x+y for x, y in zip(M, N))


def int_power(M, j):
    v = int_I
    for _ in range(j):
        v = int_prod(v, M)
    return v


def both(v):
    return v[0]+v[3]


def partitions(positions):
    if not positions:
        yield ()
        return
    i = positions[-1]
    for P in partitions(positions[:-1]):
        yield P+((i,),)
        for j in range(len(P)):
            yield P[:j]+(P[j]+(i,),)+P[j+1:]


def cheb(k, x):
    a, b = 1, x
    for _ in range(k):
        a, b = b, 2*x*b-a
    return a


def quadratic(M, x):
    return M[0]*x[0]**2+(M[1]+M[2])*x[0]*x[1]+M[3]*x[1]**2


def run_distinct():
    a = Audit()
    base = (1, 1, 1, -1)
    # The first two carry different powers of the same prime label.
    terms = [(2, (2, 1, 1, 0)), (2, (2, -1, -1, 3)), (3, (0, 1, 1, 2)),
             (5, (3, 0, 0, 2)), (7, (0, -1, -1, -2)), (11, (-3, 2, 2, -1))]
    primes = sorted(set(x for x, _ in terms))
    matrices = [int_plus(terms[0][1], terms[1][1])]+[M for _, M in terms[2:]]
    a.reject('commuting matrices', int_prod(*matrices[1:3]) == int_prod(*matrices[1:3][::-1]))
    N = 1 << len(primes)
    E = [base]
    for i in range(1, N):
        b = i & -i
        E.append(int_plus(E[i-b], matrices[b.bit_length()-1]))
    by_mask = {0: int_I}
    records = []
    for d in range(8):
        expected = [int_power(M, d) for M in E]
        for i in range(len(primes)):
            for j in range(N):
                if j >> i & 1:
                    expected[j] = tuple(x-y for x, y in zip(expected[j], expected[j ^ (1 << i)]))
        for j in range(N):
            a.check('exact labelled differences', expected[j] == by_mask.get(j, int_O))
        z = [sum(both(w) for j, w in by_mask.items() if j.bit_count() == k)
             for k in range(len(primes)+1)]
        a.check('recomposition', sum(z) == both(int_power(E[-1], d)))
        records.append(z)
        tmp = {}
        for mask, v in by_mask.items():
            tmp[mask] = int_plus(tmp.get(mask, int_O), int_prod(v, base))
            for prime, Y in terms:
                j = mask | (1 << primes.index(prime))
                tmp[j] = int_plus(tmp.get(j, int_O), int_prod(v, Y))
        by_mask = tmp
    # Opposite orders of two powers have the same trace at length two.
    fictitious = sum(both(int_prod(v, w)) for i, (_, v) in enumerate(terms)
                     for j, (_, w) in enumerate(terms) if i != j)
    a.check('merge prime powers', fictitious-records[2][2] ==
            2*both(int_prod(terms[0][1], terms[1][1])))
    a.reject('count powers as different primes', fictitious == records[2][2])
    a.reject('distinct step count', all(not row[1] for row in records[2:]))
    for s in range(6):
        for excluded in ([], [0], [1, 3]):
            valid = tuple(i for i in range(len(primes)) if i not in excluded)
            marks = {}
            for parts in partitions(tuple(range(s))):
                weight = 1
                for C in parts:
                    weight *= (-1)**(len(C)-1)*factorial(len(C)-1)
                for labels in product(valid, repeat=len(parts)):
                    ix = [0]*s
                    for block, v in zip(parts, labels):
                        for j in block:
                            ix[j] = v
                    key = tuple(ix)
                    marks[key] = marks.get(key, 0)+weight
            for key in product(valid, repeat=s):
                a.check('partition inversion', marks.get(key, 0) == int(len(set(key)) == s))
            a.check('ordered distinct', sum(marks.values()) == len(list(permutations(valid, s))))
    # Delta = derivative + integral of (1-t) second derivative.
    for n in range(1, 20):
        for x, y in product(range(-2, 3), repeat=2):
            rem = sum(F(n*(n-1)*comb(n-2, i), (i+1)*(i+2))*x**(n-2-i)*y**(i+2)
                      for i in range(n-1))
            a.check('translation remainder', (x+y)**n-x**n == n*x**(n-1)*y+rem)
    for k in range(1, 30):
        for n in range(-44, 2):
            a.check('proper interval', abs(cheb(k, F(2*n+43, 45))) <= 1)
        d = F(1, 17)
        threshold = cheb(k, 1+2*d/45)**2
        a.check('strict separation', threshold > 1)
        for n in range(1, 25):
            a.check('upper ray', cheb(k, 1+2*d*n/45)**2 >= threshold)
        a.reject('unsquared lower bound', cheb(2*k-1, -1) >= 0)
    for v in range(1, 9):
        # Diagonal T, noncommuting positive denominator, two eigendirections.
        e = F(1, v)
        for i, j in product(range(-3, 4), repeat=2):
            T = i*e, 0, 0, j*e
            Z = max(0, -(i+1)*e), 0, 0, max(0, -(j+1)*e)
            D = v+2, 1, 1, v+1
            a.check('strict correction rank', sum(int(t > 0) for t in Z) ==
                    int(i < -1)+int(j < -1))
            for x in ((1, 0), (0, 1), (1, -2), (2, 3)):
                l = x[0]**2+x[1]**2
                a.check('PSD correction', quadratic(int_plus(T, Z), x)+e*l >= 0)
                a.check('metric bound', 0 < quadratic(D, x) <= (v+3)*l)
                if i < -1 and j < -1:
                    a.check('normalized margin', -quadratic(T, x) >= e*quadratic(D, x)/(v+3))
            if i == -1:
                a.reject('equality charged', Z[0] > 0)
    return a.receipt(dict(prime_labels=primes, powers=len(terms), values=records))


EXPECTED = {'sector': 'f970176457fad2c0b59d9b8acc2e8c647a1b88b39baa2ca1ab10963cd25263ac', 'paths': '4b1aa1848c8e700d742e7e8b547e2c6ba22ce3994a598d76744bec1527208cc9', 'distinct': 'e5c28646ad5ccac8cd7c830b8fb1932476871186d5bd8912c77a0641981827f2'}
MUTATIONS = [('drop central lift sign', 'paths', 'if S[pos[x]] == x else -1', 'if S[pos[x]] == x else 1'), ('wrong inner product', 'paths', 'T[lift(j)][6]', 'T[lift(j)][5]'), ('forget generation', 'paths', 'if j == full)', 'if j != full)'), ('wrong endpoint', 'paths', 'scale(Y[1], times(T[lift(h)][6], 30))', 'scale(Y[1], times(T[lift(h)][6], 60))'), ('wrong join', 'paths', 'if sub <= U and x in U', 'if sub <= U and x in U or k == 0'), ('wrong base scalar', 'paths', '2*30**k', '2*29**k'), ('equal powers as distinct', 'distinct', '(2, (2, -1, -1, 3))', '(3, (2, -1, -1, 3))'), ('off by one rank', 'distinct', 'int(i < -1)+int(j < -1)', 'int(i <= -1)+int(j < -1)'), ('wrong Mobius signs', 'distinct', '(-1)**(len(C)-1)', '1**(len(C)-1)'), ('drop weight', 'distinct', '(i+1)*(i+2)', '(i+1)*(i+1)'), ('Chebyshev shift', 'distinct', '2*n+43', '2*n+44'), ('rank metric', 'distinct', '0 < quadratic(D, x) <= (v+3)*l', '0 < quadratic(D, x) <= (v+1)*l'), ('one charge missing', 'sector', 'return u, v-w, w, t', 'return u, v-w, w-t, t'), ('wrong rotation', 'sector', '(10, 3, (0, 1, 1, 1))', '(10, 1, (0, 1, 1, 1))'), ('class mate sign', 'sector', 'int(y in cls)-int(neg(y) in cls)', 'int(y in cls)+int(neg(y) in cls)'), ('relabel packet', 'sector', 'A = (3, -1, 1, 0, 2)', 'A = (3, 1, -1, 0, 2)')]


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
