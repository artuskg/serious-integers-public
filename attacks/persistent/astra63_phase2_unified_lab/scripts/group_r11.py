"""SL(2,5), its quotient and marked classes. Arithmetic in Z[phi], phi^2=1+phi."""
from collections import Counter
from itertools import product, permutations
from math import gcd
from common_r11 import Audit, commitment, dot, require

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


def markers(binary):
    d = DIMS[:9 if binary else 5]
    b = (0,)+d[1:]
    r = (0, 1, 1, 4, 3, 2, 2, 4, 2)[:len(d)]
    u = tuple((v+w)//4 for v, w in zip(b, r))
    t = tuple((v-w)//2 for v, w in zip(b, r))
    return b, r, u, t


def read(vec):
    b, r, u, v = [dot(vec, x) for x in markers(len(vec) == 9)]
    return [b, r, u, v, r*b**3]


def hecke(vec):
    m, x, y, z, w = vec[:5]
    return min(m, m+z, x+y, x+y+z, w, x+z+w, y+z+w) >= 0


def pprod(x, y):
    return tuple(x[j] for j in y)


def pinv(x):
    return tuple(x.index(j) for j in range(5))


def marked(audit):
    A = [x for x in permutations(range(5))
         if sum(x[i] > x[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
    labels = []
    for x in A:
        c = {pprod(pprod(pinv(y), x), y) for y in A}
        if c not in labels:
            labels.append(c)
    labels.sort(key=lambda H: (1, 15, 20, 12).index(len(H)))
    audit.check('A5 classes', list(map(len, labels)) == [1, 15, 20, 12, 12])

    def kernel(pattern, weights):
        support = [tuple(int(j)-1 for j in v) for v in pattern]
        require(all(x in A for x in support), 'bad four-site support')
        return [sum(w[i]*w[j] for w in weights for i, x in enumerate(support)
                    for j, y in enumerate(support) if pprod(pinv(x), y) in H) for H in labels]

    Q = [kernel(L, WEIGHTS) for L in SITES]
    totals = [3*x+4*y for x, y in zip(*Q)]
    expected = [37, 1, 1, -3, -3]
    wanted = [8*7*r*len(H) for r, H in zip(expected, labels)]
    audit.check('marked centralization', totals == wanted)
    audit.reject('lose factor seven', totals == [x//7 for x in wanted])
    audit.reject('swap 3 and 4', [4*x+3*y for x, y in zip(*Q)] == wanted)
    for sel, i, j, step in product(range(2), range(2), range(4), (-1, 1)):
        w = [list(t) for t in WEIGHTS]
        w[i][j] += step
        changed = Q[:]
        changed[sel] = kernel(SITES[sel], w)
        audit.reject('change one marked weight',
                     [3*x+4*y for x, y in zip(*changed)] == wanted)
    return dict(numerators_before_dividing_by_eight=Q, per_element=[7*r for r in expected],
                squared_indicator=63)


def run():
    a = Audit()
    G, pw, order, A = group()
    a.check('group size', len(G) == 120 and len(set(A.values())) == 9)
    a.check('identity row', A[I] == tuple((d, 0) for d in DIMS))
    for i, j in product(range(9), repeat=2):
        a.check('orthogonality', total(mul(A[g][i], A[g][j]) for g in G)
                == (120*int(i == j), 0))
    for g, h in product(G, repeat=2):
        a.check('central functions', A[mult(g, h)] == A[mult(h, g)])
    fs = [divide(total(A[pw[g][2]][i] for g in G), (120, 0)) for i in range(9)]
    a.check('indicators', fs == [ONE]*5+[(-1, 0)]*4)
    for g in G:
        v = lin(PSI, A[g])
        a.check('fifth-power trace', v == A[pw[g][5]][5])
        if order[g] not in (5, 10):
            a.check('unchanged off five', v == A[g][5])
        else:
            a.reject('identify at five', v == A[g][5])
        for initial, coeff in ((A[g][5], (0,)*5+(1, 0, 0, 0)), (v, PSI)):
            s, t = (2, 0), initial
            for j in range(1, 61):
                a.check('unit determinant power', t == lin(coeff, A[pw[g][j]]))
                s, t = t, add(mul(t, initial), times(s, -1))
            a.reject('drop determinant at square', mul(initial, initial) == lin(coeff, A[pw[g][2]]))
    a.check('degree and norm', [(dot(x, DIMS), dot(x, x)) for x in (PSI, PHI)] == [(2, 2), (6, 3)])
    H = subgroups(G)
    a.check('all subgroups', len(H) == 76 and len(H[-1]) == 120)
    H5 = [s for s in H if len(s) == 5]
    for s in H5:
        for t in H5:
            if s != t:
                a.check('join and meet', len(s & t) == 1 and not any(s | t <= v for v in H[:-1]))
    C = next(s for s in H if len(s) == 3)
    cen = [x for x in G if all(mult(x, h) == mult(h, x) for h in C)]
    a.check('inertia centralizer', len(cen) == 6)
    bad = []
    for i in range(9):
        val = divide(total(A[h][i] for h in C), (3, 0))
        a.check('inertia invariant', val[1] == 0)
        bad.append(val[0])
        for f, j in product(cen, range(1, 13)):
            expected = bad[i]*(-1 if f not in C and i >= 5 else 1)**j
            a.check('ramified powers', total(A[mult(pw[f][j], h)][i] for h in C) == (3*expected, 0))
    a.check('bad ranks', bad == [1, 1, 1, 2, 1, 0, 0, 2, 2])
    N = 41959**2
    a.check('inertia exponent', 41959**(2-dot(bad, PSI)) == N)
    a.reject('retain unramified bad degree', 41959**(2-2) == N)
    ranks = {}
    for name, vec in [('Psi73', PSI), ('Phi_spin', PHI), ('D19', D19), ('W', W)]:
        values = {g: lin(vec, A[g]) for g in G}
        counts = Counter()
        for s in H[:-1]:
            group_order = sorted(s)
            matrix = [[values[mult(inv(x), y)] for y in group_order] for x in group_order]
            rank = psd_rank(matrix)
            a.check('positive proper '+name, rank > 0)
            counts[(len(s), rank)] += 1
        ranks[name] = [list(k)+[n] for k, n in sorted(counts.items())]
        # The full kernel eigenvalue on an irreducible is 120 times multiplicity/degree.
        a.reject('promote proper to global', min(vec) >= 0)
        if name == 'D19':
            a.check('all virtual squares', all(not negative(v) for v in values.values()))
    a.reject('zero diagonal pivot ignored', psd_rank([[ZERO, ONE], [ONE, ZERO]]) >= 0)
    a.reject('negative pivot ignored', psd_rank([[ONE, (2, 0)], [(2, 0), ONE]]) >= 0)
    base = [I, (4, 4, 0, 4), (4, 0, 1, 4)]
    sites = base+list(map(neg, base))
    signed = [1]*3+[-1]*3
    kernel = [[lin(D19, A[mult(inv(x), y)]) for y in sites] for x in sites]
    q = total(times(kernel[i][j], signed[i]*signed[j]) for i, j in product(range(6), repeat=2))
    a.check('six-site signed comparison', q == (72, -48) and negative(q) and psd_rank(kernel) == -1)
    a.reject('conjugate doublet orientation', negative(conj(q)))
    columns = {}
    for binary in (False, True):
        b, r, u, v = markers(binary)
        for h5 in H5:
            for i in range(len(b)):
                dim = divide(total(A[g][i] for g in h5), (5, 0))
                a.check('fixed spaces and induced marks', dim == (v[i]+int(i == 0), 0)
                        and DIMS[i]-dim[0] == 2*u[i] and b[i] == 2*u[i]+v[i] and r[i] == 2*u[i]-v[i])
        indicators = [lin(z, fs)[0] for z in (b, r)]
        a.check('two square corrections', indicators == ([1, -1] if binary else [15, 9]))
        cols = set()
        for g in G:
            raw = tuple(lin(z, A[g]) for z in (b, r))
            a.check('integral class values', raw[0][1] == raw[1][1] == 0)
            cols.add(tuple(2*z[0] for z in raw))
        columns['binary' if binary else 'ordinary'] = sorted(cols)+[indicators]
    packets = [W, (1, 2, 1, -1, 0), (1, 1, 2, -1, 0), (1, 0, 0, 0, 1),
               D19[:5], D19, PHI, PSI]
    readings = [read(x) for x in packets]
    a.check('order examples', [r[-1] for r in readings] == [-16, -125, -125, 375, 0, 2000, 432, -16])
    for vec, (b, r, u, v, y) in zip(packets, readings):
        a.check('determinant', hecke(vec) and u >= 0 and v >= 0 and r*b == 4*u*u-v*v)
        if r:
            a.reject('reverse sign of determinant', r*b == v*v-4*u*u)
    failures = []
    for x, y, z, w in product(range(-6, 7), range(-6, 7), range(-1, 5), range(6)):
        test = (1, x, y, z, w)
        if hecke(test) and read(test)[1] < 0:
            failures.append(test)
    a.check('simple base box', sorted(failures) == sorted(packets[:3]))
    a.reject('Psi sign from Phi', read(PSI)[1] == read(PHI)[1])
    data = dict(classes=sorted((list(row[5]), count) for row, count in Counter(A.values()).items()),
                subgroup_lengths=sorted(Counter(map(len, H)).items()), ranks=ranks, conductor=N,
                bad_ranks=bad, d19_six_site_Zphi=q, columns=columns, marked=marked(a),
                packets=list(zip(packets, readings)), character_digest=commitment([A[g] for g in G]))
    return a.receipt(data)
