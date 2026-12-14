"""Exact auxiliary checks for the interval and opposite-cusp argument.

All matrix comparisons are over the rationals, using integral representatives.
The script does not check limits, automorphy, analytic estimates or ERH.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
import json

from atg_r10 import ck
from flow_r10 import adj, det, mul, prime, scale, wu
from motohashi_r10 import hash_rows
from population_r10 import factors, units

LEVELS = tuple(product((1, 2, 3, 5, 8, 11, 14), (1, 2, 3, 5)))
TRIPLES = ((-3, 4, 5), (0, 1, 1), (5, 12, 13))
RADII = ((1, 4), (1, 1), (7, 3))
BOUND = 32768


def ix(M):
    return prod((p+1)*p**(e-1) for p, e in factors(M))


def charts(N, h):
    M = N*h
    # V/pi = ix(M)/3 and pi^2 A_M = 6 prod_{p|M} p/(p+1).
    mass = 6*prod(F(p, p+1) for p, _ in factors(M))
    ck(F(2*N*h, 1)/mass == F(ix(M), 3), 'probability Haar normalization')
    ck(mul(wu(N), (h, 0, 0, 1)) == wu(M), 'opposite cusp')
    labels = count = shift = drop = 0
    out = []
    for p in range(1, 33):
        if gcd(p, M) > 1:
            continue
        for a in units(p):
            b = h*(-pow(M*a, -1, p) % p)
            d = (1+N*a*b)//p
            y = p, -a, -N*b, d
            ck(det(y) == 1 and b % h == 0 and p*d % N == 1 % N, 'row lift')
            turned = mul(mul(adj(wu(M)), y), wu(M))
            ck(turned == scale((d, b//h, M*a, p), M), 'cusp switch')
            labels += 1
            for (c, t, q), (A, B) in product(TRIPLES, RADII):
                ck(t > 0 and c*c+t*t == q*q, 'angle')
                # Integral clearing of n_{a/p} a_{log(A/B)} S n_{-c/q} a_{log(t/q)}.
                g = (a*t*B, -a*c*B-p*A*q, p*t*B, -p*c*B)
                ck(det(g) > 0 and g[0]*p == g[2]*a, 'endpoint')
                v_num = t*B
                u_num = N*b*p*q*A-c*B
                den = N*p*p*q*A
                lifted = mul(wu(N), mul(y, g))
                ck(lifted == scale((v_num, u_num, 0, den), -1), 'frame and period')
                ck(F(B*t, p*p*A*q) == N*F(v_num, den), 'area factor')
                # Compare both a genuine h-lift and circle-valued shifts.
                u0 = mul((1, 0, M, 1), y)
                v0 = mul(wu(N), mul(u0, g))
                ck(v0 == mul((1, -h, 0, 1), lifted), 'period identification')
                shift += v0 != mul((1, -1, 0, 1), lifted)
                drop += u_num != N*b*p*q*A+c*B
                count += 1
            out.append([p, a, b, d, list(turned)])
    return [N, h, ix(M), str(mass), labels, count, shift, drop, hash_rows(out)]


def slots(N, h):
    M = N*h
    rows = []
    wrong = 0
    for l in range(2, 38):
        if not prime(l) or M % l == 0:
            continue
        perm = [h*j % l for j in range(l)]
        ck(sorted(perm) == list(range(l)), 'slots at cusp width')
        for j, r in enumerate(perm):
            k = (h*j-r)//l
            a = mul((h, 0, 0, 1), (1, j, 0, l))
            b = mul((1, k, 0, 1), mul((1, r, 0, l), (h, 0, 0, 1)))
            ck(a == b, 'vertical shift by upper slot')
            wrong += j != r
            rows.append([l, j, r, k])
        ck(mul((h, 0, 0, 1), (l, 0, 0, 1)) ==
           mul((l, 0, 0, 1), (h, 0, 0, 1)), 'vertical shift by last slot')
    return [N, h, len(rows), wrong, hash_rows(rows)]


def primeshift(D):
    pool = [p for p in range(D+1, 3*D+5) if prime(p)]
    a = [(k*p, k, p) for k in range(1, D+1) for p in pool]
    ck(len({n for n, _, _ in a}) == len(a), 'probe polynomial multiplication')
    small = Counter(k*p for k in range(1, D+1) for p in range(2, D+1) if prime(p))
    dup = sum(t-1 for t in small.values())
    ck(dup > 0, 'small prime collisions')
    return [D, len(pool), len(a), dup, hash_rows(a)]


def residual(low, high):
    # Use a_{p^j} from local roots 1 and a sign depending on the prime.
    def a(n):
        return prod(e+1 if p % 3 == 1 else (1+(-1)**e)//2 for p, e in factors(n))
    earlier = smooth = simple = repeat = miss = all_hits = bad_weight = 0
    for n in range(1, BOUND+1):
        z = factors(n)
        if any(low <= p < high for p, _ in z):
            earlier += 1
            continue
        hits = [(p, e) for p, e in z if p >= high]
        if not hits:
            smooth += 1
            continue
        k = len(hits)
        total = F(0)
        errors = 0
        for p, e in hits:
            b = n//p
            r = 1+sum(l >= high for l, _ in factors(b))
            total += F(a(p)*a(b), r)
            bad_weight += r != k
            if e >= 2:
                errors += ((e+1)*a(n//(p**e)))**2
        ck(k*(a(n)-total)**2 <= 9*errors, 'large prime split')
        rep = any(e > 1 for _, e in hits)
        if not rep:
            ck(total == a(n), 'all simple primes')
        repeat += rep
        simple += not rep
        miss += a(n) != total
        all_hits += k
    return [low, high, earlier, smooth, simple, repeat, miss, all_hits, bad_weight]


def lattice(d, scale, shear):
    # Rows (c,e) at [[1/scale,shear/(3 scale)],[0,scale]].
    # Slice by c, separating layers by their second coordinate.
    rows = []
    step = 3*scale**2
    for c in range(-scale*d, scale*d+1):
        E = (-c*shear)//step
        for e in range(E-d//scale-1, E+d//scale+3):
            if gcd(c, e) != 1:
                continue
            n = (3*c)**2+(c*shear+step*e)**2
            if n <= (3*scale*d)**2:
                rows.append([c, e])
    ck(len(rows) <= 9*d*d and [1, 0] in rows,
       'primitive lattice upper bound')
    ck(all([-c, -e] in rows for c, e in rows), 'opposite rows')
    distinct = {tuple(row) for row in rows}
    ck(len(distinct) == len(rows), 'primitive uniqueness')
    return [d, scale, shear, len(rows), hash_rows(rows)]


def validate(v):
    ck(v['bound'] == BOUND, 'coefficient bound')
    for key in ('charts', 'slots'):
        ck([tuple(r[:2]) for r in v[key]] == list(LEVELS), 'levels and enlarged cusps')
    for N, h, order, mass, labels, count, shift, drop, digest in v['charts']:
        M = N*h
        ck(ix(M) == order and F(mass)*order == 6*M and
           labels == sum(len(units(p)) for p in range(1, 33) if gcd(p, M) == 1)
           and count == 9*labels and shift == (h > 1)*count and 3*drop == 2*count
           and len(digest) == 64, 'levels, frames and omission checks')
    for N, h, count, wrong, digest in v['slots']:
        primes = [l for l in range(2, 38) if prime(l) and N*h % l]
        ck(count == sum(primes) and wrong == sum(l-1 for l in primes if (h-1) % l)
           and len(digest) == 64, 'slot count and fixed classes')
    ck([r[0] for r in v['short']] == [4, 5, 8, 9, 13, 17, 31, 40, 64, 101],
       'short polynomial tests')
    for D, count, n, bad, digest in v['short']:
        ck(count == sum(prime(p) for p in range(D+1, 3*D+5)) and n == D*count
           and bad > 0 and len(digest) == 64, 'prime shift dimensions')
    ck([r[:2] for r in v['residual']] == [[2, 8], [4, 16], [8, 32], [16, 64], [32, 128]],
       'residual cutoffs')
    for l, h, earlier, smooth, simple, rep, err, hits, bad in v['residual']:
        ck(earlier+smooth+simple+rep == BOUND and hits >= simple+rep and
           err <= rep <= bad <= hits, 'coefficient split')
    ck([tuple(r[:3]) for r in v['lattice']] == list(product((2, 3, 5, 8, 12),
       (1, 2, 4, 12, 40), (0, 1, 2))), 'lattice grid')
    for d, s, k, count, digest in v['lattice']:
        ck(count % 2 == 0 and 2 <= count <= 9*d*d and len(digest) == 64, 'row census')


def run():
    v = {'bound': BOUND,
         'charts': [charts(n, h) for n, h in LEVELS],
         'slots': [slots(n, h) for n, h in LEVELS],
         'short': [primeshift(d) for d in (4, 5, 8, 9, 13, 17, 31, 40, 64, 101)],
         'residual': [residual(2**i, 2**(i+2)) for i in range(1, 6)],
         'lattice': [lattice(d, s, k) for d, s, k in product(
             (2, 3, 5, 8, 12), (1, 2, 4, 12, 40), (0, 1, 2))]}
    validate(v)
    return v


if __name__ == '__main__':
    print(json.dumps(run(), separators=(',', ':')))
