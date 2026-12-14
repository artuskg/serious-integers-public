"""Directed rational checks for the prime cuts, vertical projections and prices."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
from pathlib import Path

from atg_r10 import ck

LAB = Path(__file__).resolve().parents[1]
UNIT = 10**8
Z = F(31, 32)
END = F(7, 8)
FULL = {3: 2, 4: 2, **{i: 3 for i in range(5, 9)},
        **{i: 4 for i in range(9, 12)}, **{i: 5 for i in range(12, 16)}, 16: 6}
UPPER = {(8, 2): F('3.199'), (16, 2): F('7.153'), (16, 3): F('4.486'),
         (16, 4): F('3.133'), (16, 5): F('2.004')}
LOWER = {(16, 5): F('1.306')}


def targets():
    a = []
    for d, k in FULL.items():
        goal = {2: 960000, 3: 993000, 4: 980000, 5: 996000, 6: 900000}[k]
        a.append((d, k, Z, (d-END)/k, goal*100))
    for (d, k), t in UPPER.items():
        a.append((d, k, t, (d-END)/k, 99950000))
    for (d, k), t in LOWER.items():
        a.append((d, k, Z, t, 99950000))
    return a


def root_up(x, h):
    """Smallest positive r with (r/UNIT)^h >= x."""
    ck(x > 0 and h >= 1, 'positive root')
    y, z = x.numerator*UNIT**h, x.denominator
    lo, hi = 0, 2*UNIT
    while hi**h*z < y:
        hi *= 2
    while hi-lo > 1:
        m = (hi+lo)//2
        if m**h*z >= y:
            hi = m
        else:
            lo = m
    ck((hi-1)**h*z < y <= hi**h*z, 'root sides')
    return hi


def powers(d, k, l, r):
    u, v = r/d, 1-k*l/d
    q = k*u+v
    ck(d >= 3 and 2 <= k and 0 < l <= r and min(u, v) > 0, 'box')
    a = [(u*v/q)**d]
    for h in range(d, 1, -1):
        volume = (u*v)**h/q**(h-1)
        normal = volume/v
        if h == 2 and d in (8, 16):
            normal = min(normal, max(volume/min(2*v, u+v, 4*u), u*u/3))
        vertical = volume/(u*(1+(d-h)*k*u/q))
        reverse = volume/min(u, min(u, v)*k**(d-h))
        a.append(min(max(normal, vertical), reverse))
    a.append(min(v/2, max(u/2, min(u, v/((d-1)*(k-1))))))
    return a


def weights(d, k, l, r):
    return [root_up(x, d+1-i) for i, x in enumerate(powers(d, k, l, r))]


def cost(vals):
    cur = total = 0
    for n in vals:
        cur = max(cur, n)
        total += cur
    return total


def check_cell(d, k, l, r, goal, vals):
    ck(len(vals) == d+1 and 0 < cost(vals) <= goal, 'cell price')
    for i, x in enumerate(powers(d, k, l, r)):
        j = d+1-i
        ck(F(vals[i]-1, UNIT)**j < x <= F(vals[i], UNIT)**j, 'cell rounding')


def cover(d, k, left, right, goal):
    rows = []
    def part(l, r, depth):
        w = weights(d, k, l, r)
        c = cost(w)
        if c <= goal:
            check_cell(d, k, l, r, goal, w)
            rows.append([c, l, r, w])
            return
        ck(depth < 28, 'uncovered '+str((d, k, float(l), float(r), c)))
        m = (l+r)/2
        part(l, m, depth+1)
        part(m, r, depth+1)
    part(left, right, 0)
    ck(rows[0][1] == left and rows[-1][2] == right and
       all(r[1] < r[2] for r in rows) and
       all(x[2] == y[1] for x, y in zip(rows, rows[1:])), 'coverage')
    w, l, r, v = max(rows)
    raw = json.dumps(rows, default=str, separators=(',', ':')).encode()
    return [d, k, str(left), str(right), goal, len(rows), w, str(l), str(r), v,
            sha256(raw).hexdigest()]


def check_table(rows):
    ck(len(rows) == len(targets()), 'complete cover')
    for trg, row in zip(targets(), rows, strict=True):
        d, k, left, right, goal, count, c, l, r, vals, digest = row
        ck((d, k, F(left), F(right), goal) == trg and 0 < count and
           F(left) <= F(l) < F(r) <= F(right) and len(digest) == 64 and
           c == cost(vals), 'endpoints')
        check_cell(d, k, F(l), F(r), goal, vals)


def rows_for(name):
    d = 8 if name == 'D' else 16
    return [list(r) for i in range(1, FULL[d])
            for r in combinations(range(2, FULL[d]), i)]


def problem(name, labels):
    d = 8 if name == 'D' else 16
    a = [[F(v//k) for v in labels] for k in range(1, FULL[d])]
    c = [F(7*v-8+gcd(8, v), 8) if name == 'c' else F(v-1) for v in labels]
    l = [F('1.021') if d == 8 else LOWER[16, 5] if v == 5 else F('1.007')
         for v in labels]
    b = [F(d)]+[UPPER[d, k] for k in range(2, FULL[d])]
    return a, [v-dot(row, l) for row, v in zip(a, b, strict=True)], c, dot(l, c)


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def unique(A, b):
    n = len(b)
    M = [list(r)+[v] for r, v in zip(A, b, strict=True)]
    for i in range(n):
        p = next((s for s in range(i, n) if M[s][i]), None)
        if p is None:
            return None
        M[p], M[i] = M[i], M[p]
        M[i] = [v/M[i][i] for v in M[i]]
        for j in range(n):
            if i != j:
                M[j] = [v-M[j][i]*w for v, w in zip(M[j], M[i], strict=True)]
    return [r[n] for r in M]


def vertices(A, b):
    n = len(A[0])
    aa = A+[[F(-int(i == j)) for j in range(n)] for i in range(n)]
    bb = b+[F(0)]*n
    for inds in combinations(range(len(aa)), n):
        x = unique([aa[i] for i in inds], [bb[i] for i in inds])
        if x is not None and all(dot(r, x) <= v for r, v in zip(aa, bb, strict=True)):
            yield x


def solve_price(name, labels):
    a, b, c, base = problem(name, labels)
    if min(b) < 0:
        return [labels, b.index(min(b)), [], [], 'empty']
    v, x = max((dot(t, c), t) for t in vertices(a, b))
    w, y = min((dot(t, b), t) for t in vertices(
        [[-v for v in col] for col in zip(*a)], [-v for v in c]))
    ck(v == w, 'attained price')
    return [labels, -1, list(map(str, x)), list(map(str, y)), str(base+v)]


def price_check(name, rows):
    ck([r[0] for r in rows] == rows_for(name), 'valuation supports')
    good = []
    for s, i, rx, ry, obj in rows:
        a, b, c, base = problem(name, s)
        if i != -1:
            ck(0 <= i < len(b) and b[i] < 0 and not rx and not ry and obj == 'empty',
               'negative price budget')
        else:
            x, y = list(map(F, rx)), list(map(F, ry))
            ck(len(x) == len(s) and len(y) == len(b) and min(x+y) >= 0, 'nonnegative prices')
            ck(all(dot(r, x) <= lim for r, lim in zip(a, b, strict=True)) and
               all(dot(col, y) >= z for col, z in zip(zip(*a), c, strict=True)),
               'two price inequalities')
            ck(dot(y, b)+base == dot(x, c)+base == F(obj), 'dual prices')
            good.append((F(obj), s))
    v, s = max(good)
    return [len(rows), len(good), str(v), s]


def price_payload():
    r = {}
    for name in 'DcG':
        rows = [solve_price(name, s) for s in rows_for(name)]
        r[name] = [price_check(name, rows), rows]
    return r


def filtered(h, k, w, D=1):
    # Weights 1,2. Coefficients of the homogenized Hilbert series.
    if w < 0:
        return 0
    c = [1]+[0]*w
    for n in [1]+[1, 2]*h:
        for i in range(n, w+1):
            c[i] += c[i-n]
    for n in [k+2]*(h-1)+[D]:
        for i in range(w, n-1, -1):
            c[i] -= c[i-n]
    return c[w]


def powers_list(d, w):
    # Exponents on d a's and d b's.
    def rec(i, rem, head):
        if i == d*2:
            yield tuple(head)
            return
        weight = 1 if i < d else 2
        for n in range(rem//weight+1):
            yield from rec(i+1, rem-weight*n, head+[n])
    return list(rec(0, w, []))


def evaluate(terms, rows, p):
    out = []
    for row in rows:
        powers = [[pow(v, j, p) for j in range(max(e[i] for e in terms)+1)]
                  for i, v in enumerate(row)]
        line = []
        for term in terms:
            a = 1
            for v, j in zip(powers, term, strict=True):
                a = a*v[j] % p
            line.append(a)
        out.append(line)
    return out


def pivots(rows, p):
    piv = []
    for j in range(len(rows[0])):
        i = len(piv)
        r = next((s for s in range(i, len(rows)) if rows[s][j]), None)
        if r is None:
            continue
        piv.append(j)
        rows[i], rows[r] = rows[r], rows[i]
        inv = pow(rows[i][j], -1, p)
        col = [v*inv % p for v in rows[i]]
        for s in range(i+1, len(rows)):
            a = rows[s][j]
            if a:
                rows[s] = [(v-a*b) % p for v, b in zip(rows[s], col, strict=True)]
    return piv


def fixture(h, d, k, w, degree):
    # Prefix h is the graph a_h = a_1^degree + (a_2 if h=3) + 1.
    # Successive extra forms are a_1 minus distinct constants. On a_j=0
    # a_1 is nonzero constant, and we may retain the first h-1 pairs.
    from random import Random
    p = 1009
    rand = Random(99991*h+127*d+31*k+23*w+degree)
    def samples(m, j=None):
        arows = []
        while len(arows) < m:
            s = j+2 if j is not None else rand.randrange(1, p)
            t = rand.randrange(1, p) if h == 3 else 0
            a = [s]+([t] if h == 3 else [])+[(s**degree+t+1) % p]
            a += [(s-i-2) % p for i in range(h, d)]
            if any(v == 0 and i != j for i, v in enumerate(a)):
                continue
            x = rand.randrange(d+1, p)
            b = [((x-i-1)*pow(v, -k, p)) % p if v else 0 for i, v in enumerate(a)]
            arows.append(a+b)
        return arows
    def base(t, width, D, j):
        u = filtered(t, k, width, D)
        cand = powers_list(t, width)
        a = [row[:t]+row[d:d+t] for row in samples(u+12, j)]
        idx = pivots(evaluate(cand, a, p), p)
        ck(len(idx) == u, 'Hilbert coefficient')
        return [list(cand[i][:t])+[0]*(d-t)+list(cand[i][t:])+[0]*(d-t) for i in idx]
    terms = base(h, w, degree, None)
    counts = [len(terms)]
    for j in range(h, d):
        start = len(terms)
        for r in range(1, 1+w//2):
            for z in range(min(k, w-2*r+1)):
                for v in base(h-1, w-2*r-z, 1, j):
                    v[j], v[j+d] = z, r
                    terms.append(v)
        counts.append(len(terms)-start)
    ck(all(sum(v[:d])+2*sum(v[d:]) <= w for v in terms), 'column budget')
    a = samples(len(terms)+12)
    m = evaluate(terms, a, p)
    original = len(pivots([v[:] for v in m], p))
    for line in m:
        line[-1] = line[0]
    damaged = len(pivots(m, p))
    return [h, d, k, w, degree, counts, original, damaged]


FIXTURES = [(2, 5, 2, 6, 1), (2, 5, 3, 6, 2), (3, 5, 2, 4, 1), (3, 5, 3, 4, 2)]


def check_fixtures(rr):
    ck([tuple(row[:5]) for row in rr] == FIXTURES, 'fixture list')
    for h, d, k, w, deg, counts, rank, alt in rr:
        delta = sum(filtered(h-1, k, w-2*r-z)
                    for r in range(1, w//2+1) for z in range(k))
        ck(counts == [filtered(h, k, w, deg)]+[delta]*(d-h) and
           sum(counts) == rank and rank-1 == alt, 'prefix rank')


def validate(report):
    ck(report['unit'] == UNIT, 'threshold precision')
    check_table(report['boxes'])
    check_fixtures(report['ranks'])
    for name in 'DcG':
        obj, rows = report['lp'][name]
        ck(price_check(name, rows) == obj, 'valuation optimum')


def run():
    out = dict(unit=UNIT, boxes=[cover(*t) for t in targets()],
               ranks=[fixture(*t) for t in FIXTURES], lp=price_payload())
    validate(out)
    return out


if __name__ == '__main__':
    out = run()
    print('covered', len(out['boxes']), 'ranges and', sum(r[5] for r in out['boxes']), 'cells')
    print('vertical fixtures', out['ranks'])
    for key, arr in out['lp'].items():
        print(key, arr[0])
    print(json.dumps(out, separators=(',', ':')))
