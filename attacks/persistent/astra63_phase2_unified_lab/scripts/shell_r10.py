"""Small exact checks for the log average and the range of lattice heights.

All lattice operations are integral, comparisons of heights are rational.
No asymptotic or compactness assertion is certified here.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, prod
import json

from atg_r10 import ck
from motohashi_r10 import canon, conv, hash_rows, shifted
from population_r10 import divisors, factors, primitive, units

X = 32768
GRIDS = tuple((P, C, T) for P, C, T in product((2, 3, 5, 6), (1, 4), (256, 1024))
              if T > 4*P*P*C)
SMALL = (2, 3, 5, 7)
MODS = tuple(range(1, 33))+(35, 36, 40, 42, 45, 48, 49, 50, 55, 60)


def dot(u, v):
    return u[0]*v[0]+u[1]*v[1]


def reduce_basis(a, b):
    u, v = (*a, 1, 0), (*b, 0, 1)
    while True:
        if dot(v, v) < dot(u, u):
            u, v = v, u
        p, n = dot(u, v), dot(u, u)
        if 2*abs(p) <= n:
            break
        c = (2*p+n)//(2*n)
        v = tuple(x-c*y for x, y in zip(v, u))
    ck(abs(u[2]*v[3]-u[3]*v[2]) == 1 and n <= dot(v, v)
       and 2*abs(dot(u, v)) <= n, 'reduced unimodular basis')
    for e in (u, v):
        ck(all(e[i] == e[2]*a[i]+e[3]*b[i] for i in (0, 1)), 'short vector coordinates')
    return u, v


def height(x, B):
    a, v = x.numerator, x.denominator
    u, _ = reduce_basis((v, B*a), (0, -B*v))
    return F(B*v*v, dot(u, u))


def directions(T):
    r = F(T, X**2)
    a = {F(0), F(1, 5), F(1, 11), F(355, 113), F(665857, 470832),
         F(196418, 317811), F(314159265, 10**8), F(123456789, 10**9)}
    for h in (X//(2*T), X//T, 2*X//T, 4*X//T, 8*X//T, X//32):
        for j in (1, h//3+1):
            for shift in (-1, 0, 1):
                a.add(F(j, h)+shift*r/3)
    return sorted(a)


@lru_cache(None)
def samples(x, T):
    t, v = x.numerator, x.denominator
    rows = []
    for m in range(X, 2*X+1):
        k = (2*m*t+v)//(2*v)
        if abs(t*m-v*k)*X*X <= T*m*v and gcd(m, k) == 1:
            rows.append((m, k))
    ck(4*T < X and len(rows) <= 8*T+1, 'ordinary spacing and unique nearest lift')
    return tuple(rows)


def grid(P, C, T):
    E = C*T
    B = X*X//E
    ck(E*B == X*X and T > 4*C*P*P and B > 16*E, 'finite scale')
    a0 = {d: F(len([u for u in range(P) if gcd(u, P) == d]), P) for d in divisors(P)}
    for d in a0:
        ck(a0[d] == prod(F(1 if d % p == 0 else p-1, p) for p, _ in factors(P)),
           'pattern density')
    census = []
    nreg = nbad = counted = independent = empty = 0
    for x in directions(T):
        t, v = x.numerator, x.denominator
        u, w = reduce_basis((T*v, X*X*t), (0, -X*X*v))
        lev = X*T*v
        good = dot(w, w)*P**2 <= lev**2
        hit = samples(x, T)
        pat = Counter(gcd(m, P) for m, _ in hit)
        H = height(x, B)
        if good:
            nreg += 1
            ck(all(pat[d] <= 18*T*a0[d] for d in a0), 'density in well-rounded boxes')
        elif hit:
            nbad += 1
            b, c = u[2:]
            ck(T*T*dot(u, u) <= 4*P*P*lev**2 and gcd(b, c) == 1,
               'first minimum and primitivity')
            ck(all(abs(b*k-m*c) >= 1 for m, k in hit), 'nonparallel fractions')
            independent += len(hit)
            ck(H == 1/(F(b*b, B)+B*(b*x-c)**2), 'same shortest vector')
            ck(F(E, 4*P*P*C*C) <= H <= 16*E, 'two ends of height range')
        else:
            empty += 1
        counted += len(hit)
        census.append([str(x), str(H), int(good), [pat[d] for d in sorted(a0)]])
    # Every numerator 0 with these denominators is illegal. Admitting them
    # would put the same direction above the upper bound at every denominator.
    ck(height(F(0), B) == B and not samples(F(0), T), 'reduction guard at zero')
    return [P, C, T, B, nreg, nbad, empty, counted, independent, X+1, hash_rows(census)]


def shelves(P, C, T):
    # e^t is integral. Fix the same coefficient length while X changes.
    E0 = C*T
    ratio = (16*P*C)**2
    B = X*X//E0
    periods = []
    for i in range(5):
        E = E0*ratio**i
        x = X*(16*P*C)**i
        ck(x*x == B*E, 'literal common length')
        periods.append((F(E, 4*P*P*C*C), 16*E))
    ck(all(hi < lo for (_, hi), (lo, _) in zip(periods, periods[1:])),
       'shell disjointness')
    probes = [q for l, u in periods for q in (l, u, (l+u)/2)]
    probes += [height(t, B) for t in directions(T)]
    counts = [sum(a <= q <= b for a, b in periods) for q in probes]
    ck(max(counts) == 1, 'one shell on fixed length')
    without = sum(sum(a <= q for a, _ in periods) > 1 for q in probes)
    ck(without >= 12, 'upper height cutoff required')
    return [P, C, T, ratio, len(probes), sum(counts), without,
            hash_rows([[str(a), b] for a, b in periods])]


def phase_model(m):
    missing = [p for p in SMALL if m % p == 0]
    active = [p for p in SMALL if m % p]
    D = prod(active)
    table = {}
    for digits in product(range(3), repeat=len(active)):
        d = prod(p**i for p, i in zip(active, digits))
        table[d] = prod((1, 3, 1)[i] for i in digits)
    coeff = Counter()
    for k in range(1, 18):
        for d, v in table.items():
            coeff[k*d] += (1+k % 3)*v
    rows = []
    wrong = kept = 0
    h = len(units(m))
    for x in primitive(m):
        base = Counter()
        for k in range(1, 18):
            if k % m in x:
                base[x[k % m]] += 1+k % 3
        trig = Counter({0: 1})
        for p in active:
            a = x[p % m]
            factor = Counter([a, -a, 0, 0, 0])
            trig = conv(trig, factor, h)
        plain = conv(trig, base, h)
        lifted = Counter()
        for k, v in coeff.items():
            if k % m in x:
                lifted[x[k % m]] += v
        answer = canon(lifted, h)
        ck(answer == canon(shifted(plain, x[D % m]), h), 'pattern-dependent clearing')
        wrong += bool(missing) and any(answer)
        kept += bool(missing)
        rows.append(answer)
    # Conditional Parseval on unit phases with coordinates in missing
    # integrated out. Two products coincide iff all prime exponents match.
    square = sum(v*v for v in coeff.values())
    split = Counter()
    for b, v in coeff.items():
        f = dict(factors(b))
        signature = tuple(f.get(p, 0) for p in SMALL)
        rest = b//prod(p**i for p, i in zip(SMALL, signature))
        split[(rest, signature)] += v
    ck(square == sum(v*v for v in split.values()), 'torus coefficients')
    return [m, len(missing), D, len(rows), kept, wrong, len(coeff), square, hash_rows(rows)]


def validate(v):
    ck(v['scale'] == X and v['small'] == list(SMALL), 'grid constants')
    for key in ('grid', 'shelves'):
        ck([tuple(r[:3]) for r in v[key]] == list(GRIDS), 'lattice ranges')
    for p, c, t, b, nreg, nbad, empty, count, independent, fail, digest in v['grid']:
        ck(b*t*c == X*X and nreg+nbad+empty == len(directions(t)) and
           0 < independent <= count and fail == X+1 and len(digest) == 64, 'height census')
    for p, c, t, ratio, n, count, fail, digest in v['shelves']:
        ck(ratio == (16*p*c)**2 and n == 15+len(directions(t)) and
           15 <= count <= n and 12 <= fail <= n and len(digest) == 64, 'height overlap')
    ck([r[0] for r in v['phase']] == list(MODS), 'phase moduli')
    for m, deleted, d, size, kept, wrong, support, square, digest in v['phase']:
        ck(deleted == sum(m % p == 0 for p in SMALL)
           and d == prod(p for p in SMALL if m % p) and kept == size*(deleted > 0)
           and 0 <= wrong <= kept and 0 < support <= square and len(digest) == 64,
           'zero coordinates and monomials')


def run():
    v = {'scale': X, 'small': list(SMALL), 'grid': [grid(*r) for r in GRIDS],
         'shelves': [shelves(*r) for r in GRIDS],
         'phase': [phase_model(m) for m in MODS]}
    validate(v)
    return v


if __name__ == '__main__':
    print(json.dumps(run(), separators=(',', ':')))
