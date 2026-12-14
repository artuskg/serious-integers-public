#!/usr/bin/env python3
"""CP-W2-001. Exact arithmetic, independent of other files. Python standard library."""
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


"""Sharp support thresholds for matrix coefficients on the two central sectors."""
from math import comb, gcd

PARAMS = {
    # character index, reduction (prime, image of phi), support
    1: (5, 3, 32), 3: (2, 0, 18), 4: (5, 3, 8),
    5: (5, 3, 45), 7: (5, 3, 20), 8: (3, 0, 5)
}
ALL = (1 << 60)-1


def source():
    el, _, order, chars = group()
    sites = [x for x in el if x < neg(x)]
    index = {x: j for j, a in enumerate(sites) for x in (a, neg(a))}
    table = [[chars[mult(inv(x), y)] for y in sites] for x in sites]
    gens = [(1, 1, 0, 1), (0, 4, 1, 0)]
    # Left and right translations, along with inversion.
    perms = [[index[mult(a, x)] for x in sites] for a in gens]
    perms += [[index[mult(x, a)] for x in sites] for a in gens]
    perms += [[index[inv(x)] for x in sites]]
    common = [j for j, a in enumerate(sites) if order[a] != 4]
    return table, perms, common


def gram(table, i):
    return [[v[i] for v in row] for row in table]


def reduce(M, p, root):
    require((root*root-root-1) % p == 0 or not any(b for row in M for _, b in row),
            'bad reduction')
    basis = [[(a+b*root) % p for a, b in row] for row in M]
    pivots = []
    for j in range(60):
        r = len(pivots)
        k = next((i for i in range(r, 60) if basis[i][j]), None)
        if k is None:
            continue
        basis[k], basis[r] = basis[r], basis[k]
        pivots.append(j)
        q = pow(basis[r][j], -1, p)
        b = basis[r] = [q*a % p for a in basis[r]]
        for i in range(60):
            if i != r and basis[i][j]:
                u = basis[i][j]
                basis[i] = [(a-u*x) % p for a, x in zip(basis[i], b)]
    return pivots, basis[:len(pivots)]


def plus(a, t):
    # Masks of coordinates that equal each field element.
    if len(a) == 2:
        return a[0]^t[1], a[1]^t[1]
    if len(a) == 3:
        c, d, e = a
        i, j, k = t
        return (c&i)|(d&k)|(e&j), (c&j)|(d&i)|(e&k), (c&k)|(d&j)|(e&i)
    c, d, e, f, g = a
    l, m, n, o, r = t
    return ((c&l)|(d&r)|(e&o)|(f&n)|(g&m), (c&m)|(d&l)|(e&r)|(f&o)|(g&n),
            (c&n)|(d&m)|(e&l)|(f&r)|(g&o), (c&o)|(d&n)|(e&m)|(f&l)|(g&r),
            (c&r)|(d&o)|(e&n)|(f&m)|(g&l))


def masks(z, p):
    return tuple(sum(1 << j for j, x in enumerate(z) if x == a) for a in range(p))


def orbit(start, permutations):
    seen, stack = {start}, [start]
    for S in stack:
        for perm in permutations:
            image = sum(1 << perm[j] for j in range(60) if S >> j & 1)
            if image not in seen:
                seen.add(image)
                stack.append(image)
    return seen


def distance(audit, M, perms, i, p, h, w):
    piv, basis = reduce(M, p, h)
    r = len(piv)
    audit.check('reduction preserves rank', r == DIMS[i]**2)
    for a, j in enumerate(piv):
        audit.check('information set', [b[j] for b in basis] == [int(t == a) for t in range(r)])
    columns = [masks(z, p) for z in basis]
    for j, k in combinations(range(r), 2):
        z = columns[j]
        for mult_k in range(1, p+1):
            z = plus(z, columns[k])
            direct = [(a+mult_k*b) % p for a, b in zip(basis[j], basis[k])]
            audit.check('bit planes', z == masks(direct, p))
    hist, hits = Counter(), set()

    def extend(v, at, remaining):
        if not remaining:
            size = 60-v[0].bit_count()
            hist[size] += 1
            if size <= w:
                hits.add(ALL ^ v[0])
            return
        for j in range(at, r-remaining+1):
            z = v
            for _ in range(p-1 if at else 1):
                z = plus(z, columns[j])
                extend(z, j+1, remaining-1)

    cap = r*w//60
    for k in range(1, cap+1):
        extend((ALL,)+(0,)*(p-1), 0, k)
    audit.check('projective count', sum(hist.values()) == sum(
        comb(r, j)*(p-1)**(j-1) for j in range(1, cap+1)))
    audit.check('minimum', min(hist) == w)
    audit.reject('one less', min(hist) <= w-1)
    if r*w % 60 == 0:
        audit.reject('rounding down at equality', cap == (r*w-1)//60)
    reps = []
    while hits:
        H = orbit(min(hits), perms)
        hits -= H
        reps.append([min(H), len(H)])
    return dict(field=p, info=piv, cap=cap, projective=sum(hist.values()),
                histogram=[[n, hist[n]] for n in sorted(hist)], orbits=sorted(reps))


def subset(M, indices):
    return [[M[j][k] for k in indices] for j in indices]


def supported(M, S, r):
    return r-psd_rank(subset(M, [j for j in range(60) if j not in S]))


def witness(M, S):
    # Eliminate the complement using exact symmetric fraction-free pivots.
    order = [i for i in range(60) if i not in S]+S
    rows = subset(M, order)
    prev = ONE
    for j in range(60-len(S)):
        p = rows[j][j]
        if p == ZERO:
            require(not any(x != ZERO for x in rows[j][j:]), 'nonzero zero row')
            continue
        require(not negative(p), 'negative pivot')
        for a in range(j+1, 60):
            for b in range(a, 60):
                v = add(mul(p, rows[a][b]), times(mul(rows[a][j], rows[j][b]), -1))
                rows[a][b] = rows[b][a] = divide(v, prev)
        prev = p
    v = rows[60-len(S)][60-len(S):]
    common = gcd(*(a for pair in v for a in pair))
    require(common > 0, 'no lift')
    return [(a//common, b//common) for a, b in v]


def run_support():
    a = Audit()
    table, permutations, common = source()
    for p in permutations:
        a.check('permutation', sorted(p) == list(range(60)))
    a.check('S size', len(common) == 45)
    a.check('transitive', len(orbit(1, permutations[:2])) == 60)
    M = [gram(table, j) for j in range(9)]
    results = {}
    for j, mat in enumerate(M):
        a.check('rank over ring', psd_rank(mat) == DIMS[j]**2)
        if j in (2, 6):
            a.check('conjugate code', mat == [[conj(x) for x in row] for row in M[j-1]])
    for i, (p, h, w) in PARAMS.items():
        result = distance(a, M[i], permutations, i, p, h, w)
        result['lifts'] = []
        for mask, size in result['orbits']:
            S = [j for j in range(60) if mask >> j & 1]
            dims = [supported(m, S, d*d) for m, d in zip(M, DIMS)]
            a.check('minimum support shape', len(S) == w and dims[i] in (0, 1))
            if dims[i] == 0:
                continue
            v = witness(M[i], S)
            a.check('nonvanishing', all(x != ZERO for x in v))
            f = [v[S.index(j)] if j in S else ZERO for j in range(60)]
            for j, m in enumerate(M):
                # Opposite central parity lives in a different 60-dimensional space.
                if (j >= 5) != (i >= 5):
                    continue
                d = DIMS[j]
                for k, row in enumerate(m):
                    ev = total(mul(row[t], x) for t, x in zip(S, v))
                    a.check('pure eigenspace', times(ev, d) == times(f[k], 60 if j == i else 0))
            a.reject('delete site', supported(M[i], S[1:], DIMS[i]**2) > 0)
            result['lifts'].append([size, dims, S, v])
        a.check('attained', bool(result['lifts']))
        results[str(i)] = result
    ds = [supported(m, common, d*d) for m, d in zip(M, DIMS)]
    a.check('simultaneous support', ds[0] == 0 and min(ds[1:]) >= 1)
    return a.receipt(dict(classes=results, common=common, common_dims=ds))


"""Frame moments and the exact 44-site margin. Pairs represent a+b*phi."""


def invfield(x):
    norm = mul(x, conj(x))[0]
    require(norm, 'zero divisor')
    return times(conj(x), F(1, norm))


def sq(x):
    return mul(x, x)


def less(x, y):
    return negative(add(x, times(y, -1)))


def check_frames(audit, character):
    el, _, _, chars = group()
    el = [x for x in el if x < neg(x)]
    def ip(x, y):
        return times(chars[mult(inv(x), y)][character], F(1, 2))
    identity = (1, 0, 0, 1)
    def orient(x):
        return neg(x) if negative(ip(identity, x)) else x
    e = identity
    q = list(map(orient, el))
    a, b = (F(-1, 2), F(1, 2)), (0, F(1, 2))
    c = (F(1, 2), 0)
    audit.check('coordinates', Counter(ip(e, x) for x in q) ==
                {ONE: 1, ZERO: 15, a: 12, c: 20, b: 12})
    audit.check('rank four', psd_rank([[times(ip(x, y), 2) for y in q] for x in q]) == 4)
    for x in q:
        for y in q:
            if x != y:
                audit.check('distinct bound', not less(b, ip(x, y)))
    records = []
    for v in (ZERO, a, c, b):
        shell = [x for x in q if ip(e, x) == v]
        d = add(ONE, times(sq(v), -1))
        # Normalized imaginary inner products.
        A = [[mul(add(ip(x, y), times(sq(v), -1)), invfield(d))
              for x in shell] for y in shell]
        n = len(A)
        for row in A:
            audit.check('opposite count', row.count((-1, 0)) == int(v != ZERO))
            audit.check('frame two', total(sq(x) for x in row) == (F(n, 3), 0))
            audit.check('frame four', total(sq(sq(x)) for x in row) == (F(n, 5), 0))
        if v == c:
            for i, r in enumerate(A):
                for j, x in enumerate(r):
                    if i != j:
                        pair_square = mul(times(d, 2), add(ONE, x))
                        audit.check('pair projection bound', not less(times(sq(b), 4), pair_square))
        records.append(n)
    audit.check('angle', less(sq(add(ONE, times(b, -1))),
                              times(add(ONE, times(sq(b), -1)), F(3, 5)*F(42, 100)**2)))
    audit.check('small coordinate', less((F(309, 1000), 0), a))
    audit.check('large coordinate', less(b, (F(81, 100), 0)))
    audit.check('large separated', less((F(8, 10), 0), b))
    audit.check('small shell sine', less(add(ONE, times(sq(a), -1)), (F(952, 1000)**2, 0)))
    audit.check('small projection', less(add(ONE, times(sq(a), -1)), (3*F(55, 100)**2, 0)))
    audit.check('medium shell sine', F(867, 1000)**2 > F(3, 4))
    def poly(t):
        return add((t*t-6*t, 0), times(sq(a), 5))
    audit.check('small root', negative(poly(F(81, 1000))) and less(ZERO, poly(0)))
    for N in range(10, 221):
        z = poly(F(15, N+1))
        audit.check('integral threshold', less(ZERO, z) == (N >= 185))
        audit.reject('threshold coincidence', z == ZERO)
    audit.reject('184 enough', not negative(poly(F(15, 185))))
    audit.reject('185 still fails', not less(ZERO, poly(F(15, 186))))
    return records


def run_margin():
    a = Audit()
    sizes = [check_frames(a, j) for j in (5, 6)]
    T, cut = F(42, 100), F(81, 1000)
    cost = cut*(1+T*T)
    a.check('omit top shells', (F(8, 10)-F(6, 10)*T)**2 > cost)
    a.check('no two opposite', 2*F(309, 1000)**2 > cost)
    bounds = []
    for r in range(2, 9):
        m, A, B = ((r, F(309, 1000), F(952, 1000)) if r <= 6
                   else (r-6, F(1, 2), F(867, 1000)))
        v = 3*(r-1)
        root_hi = F(isqrt(10**12*v)+1, 10**6)
        a.check('upper root', root_hi**2 > v)
        c = 5-root_hi-cut
        bound = c*m*A*A/(c+m*B*B)
        a.check('positive loss', c > 0 and bound > cut)
        a.reject('extremal mixed set', bound <= cut)
        bounds.append([r, bound])
    half = (F(1, 2)-F(81, 100)*T)**2
    low = (F(309, 1000)-F(55, 100)*T)**2
    a.check('many half-shell', 4*half > cost)
    a.check('all small directions', 3*half+6*low > cost)
    a.reject('drop small directions', 3*half > cost)
    a.reject('drop angular bound', 4*(F(1, 2)-F(81, 100)*F(1, 2))**2 > cost)
    return a.receipt(dict(shells=sizes, root_poly='x^2-6x+5(3-sqrt(5))/8',
                          cutoff=185, mixed_bounds=bounds, final=[cost, 4*half, 3*half+6*low]))


EXPECTED = {'support': '543f3715448845082de1d9648b680bc21a2041f5581dfe114e05e30c6a79b106', 'margin': 'b25a059ef24b338e509fe629713cf7aaabed6c0dddb0f757bb79b93c2fdc9975'}
MUTATIONS = [('shift threshold', 'margin', '(N >= 185)', '(N >= 184)'), ('wrong determinant', 'margin', 'times(sq(a), 5)', 'times(sq(a), 4)'), ('missing half shell', 'margin', 'c: 20, b: 12', 'c: 19, b: 12'), ('pair sum', 'margin', 'times(sq(b), 4)', 'times(sq(b), 3)'), ('omit angular control', 'margin', 'F(42, 100), F(81', 'F(1, 2), F(81'), ('wrong mixed cost', 'margin', 'c = 5-root_hi-cut', 'c = 4-root_hi-cut'), ('fourth moment', 'margin', '(F(n, 5), 0)', '(F(n, 6), 0)'), ('flip lift', 'margin', '[character], F(1, 2)', '[character], F(-1, 2)'), ('transitivity', 'support', 'len(orbit(1, permutations[:2])) == 60', 'len(orbit(1, permutations[:1])) == 60'), ('pivot cap', 'support', 'cap = r*w//60', 'cap = 0'), ('wrong distance', 'support', '1: (5, 3, 32)', '1: (5, 3, 31)'), ('matrix coefficient', 'support', 'times(f[k], 60 if j == i else 0)', 'times(f[k], 59 if j == i else 0)')]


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
