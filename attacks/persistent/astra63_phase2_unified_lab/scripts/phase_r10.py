"""Exact samples for the simultaneous parity, phase and interval argument.

Checks characters, covers and the local elementary identities only. The
spectral estimates, the operator limits and pole counts are paper arguments.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
import json

from atg_r10 import ck
from band_r10 import TRIPLES, ix
from flow_r10 import adj, det, mul, scale, trans, wu
from motohashi_r10 import canon, hash_rows, shifted
from population_r10 import divisors, primitive, units

MODS = tuple(range(1, 25))+(25, 27, 28, 30, 32, 36, 40, 45)
PAIRS = ((1, 1), (2, 1), (1, 3), (4, 3), (9, 4), (25, 7), (7, 25),
         (5, 1), (1, 5), (6, 5), (5, 6), (11, 13), (13, 11))
FREQ = (-7, -2, -1, 1, 2, 3, 4, 6, 9, 12)
LEVELS = ((1, 2, 8), (2, 3, 9), (3, 2, 12), (5, 1, 25), (7, 6, 14),
          (8, 3, 27), (14, 1, 7), (11, 5, 55), (30, 1, 30))
LOCAL = tuple((q, j) for q, top in ((2, 6), (3, 4), (5, 3), (7, 2))
              for j in range(1, top+1))


def masks(p):
    """Equation (187), including imprimitive rows, using cyclotomic equality."""
    pairs = [(R, D) for R, D in PAIRS if gcd(R*D, p) == 1]
    cases = overlap = odd = reverse = drop = flip = 0
    rows = []
    for m in divisors(p):
        h = len(units(m))
        L = lcm(p, h)
        for chi in primitive(m):
            X = {a: v*(L//h) for a, v in chi.items()}
            sg = 1 if X[-1 % m] == 0 else -1
            for k in FREQ:
                base = Counter((X[a % m]-k*a*(L//p)) % L for a in units(p))
                for R, D in pairs:
                    angle = X[R % m]-X[D % m]
                    correct = canon(shifted(base, angle), L)
                    wrong = canon(shifted(base, -angle), L)
                    missed = canon(shifted(base, X[R % m]), L)
                    plus = Counter((X[R*a % m]-k*D*a*(L//p)) % L for a in units(p))
                    minus = Counter((X[-R*a % m]-k*D*a*(L//p)) % L for a in units(p))
                    for parity in (-1, 1):
                        lhs = plus.copy()
                        lhs.update({x: parity*v for x, v in minus.items()})
                        value = canon(lhs, L)
                        c = 1+parity*sg
                        ck(value == [c*x for x in correct], 'joint parity and phase')
                        reverse += value != [c*x for x in wrong]
                        drop += value != [c*x for x in missed]
                        flip += value != [(2-c)*x for x in correct]
                        cases += 1
                        odd += sg == -1
                        overlap += gcd(m, p//m) > 1
                        rows.append([m, k, R, D, parity, value])
    return [p, len(pairs), cases, overlap, odd, reverse, drop, flip, hash_rows(rows)]


def covers(N, h, R):
    M = N*h
    ck(ix(M*R) == ix(M)*R, 'cover index by diagonal conjugation')
    rows = []
    missed = changes = shifted_rows = 0
    for p in MODS:
        if gcd(M, p) > 1:
            continue
        for a in units(p):
            b = h*(-pow(M*R*a, -1, p) % p)
            y = p, -R*a, -N*b, (1+N*b*R*a)//p
            ck(det(y) == 1 and p*y[3] % N == 1 % N, 'cover lift and character')
            # Same lower stabilizer, upper translation by R.
            ck([i for i in range(R) if mul(y, trans(i))[1] % R == 0] == [0],
               'upper period')
            z = mul((1, 0, M, 1), y)
            ck(mul(wu(N), z) == mul(trans(-h), mul(wu(N), y)), 'opposite period')
            for c, t, q in TRIPLES:
                g = (R*a*t, -R*a*c-p*q, p*t, -p*c)
                num = N*b*p*q-c
                aligned = mul(wu(N), mul(y, g))
                ck(aligned == (-t, -num, 0, -N*p*p*q), 'opposite frame')
                missed += aligned != mul(wu(N), mul(y, (a*t, -a*c-p*q, p*t, -p*c)))
                shifted_rows += 1
            changes += b != h*(-pow(M*a, -1, p) % p)
            rows.append([p, a, b, y[3]])
    return [N, h, R, ix(M*R), len(rows), shifted_rows, missed, changes, hash_rows(rows)]


def motion(c, t, q):
    # b_theta = S n_{-cos theta} a_{log sin theta}, scaled by q.
    b, deriv = (0, -q, t, -c), (0, 0, c, t)
    ck(mul(adj(b), deriv) == scale((c, t, 0, 0), q), 'right angular field')
    ck(det(b) == t*q and c*c+t*t == q*q, 'positive chart')
    def project(g, h):
        a0, b0, c0, d0 = g
        a1, b1, c1, d1 = h
        num = a0*c0+b0*d0
        dnum = a1*c0+a0*c1+b1*d0+b0*d1
        ddet = a1*d0+a0*d1-b1*c0-b0*c1
        den, dden = c0*c0+d0*d0, 2*(c0*c1+d0*d1)
        return (F(dnum*den-num*dden, den**2),
                F(ddet*den-det(g)*dden, den**2))

    rows = []
    for p, y in product((2, 3, 5, 7, 11), (F(1, 9), F(1), F(5, 3))):
        m = (y.numerator, 0, 0, y.denominator)
        for slot in [(1, l, 0, p) for l in range(p)]+[(p, 0, 0, 1)]:
            shift = F(slot[0], slot[3])
            for w, sign, y0 in [(m, -1, y), (mul(wu(1), m), 1, 1/y)]:
                left = mul(slot, w)
                dx, dy = project(mul(left, b), mul(left, deriv))
                ck((dx, dy) == (sign*F(t, q)*y0*shift, F(c, q)*y0*shift),
                   'scaled derivative in Hecke slots')
                rows.append([p, str(y), slot, sign, str(dx), str(dy)])
    return [c, t, q, len(rows), hash_rows(rows)]


def rational(q, r):
    """Determinant components of (192) and denominator/coset census."""
    C = q**r
    R = 3 if q == 2 else 2
    chi = []
    mismatches = 0
    for u in units(C):
        ck(sorted(u*d % C for d in range(C)) == list(range(C)),
           'unit determinant permutes translations')
        k0 = mul(trans(u+1), (1, 0, q*(u+2), 1))
        k = mul(k0, (u, 0, 0, 1))
        ck(det(k) == u and k[2] % q == 0, 'level character subgroup')
        for d in range(C):
            j, e = divmod(u*d, C)
            n = C, -R*d, 0, C
            left = mul(k, mul(n, adj(k)))
            right = scale(mul(k0, mul((C, -R*e, 0, C), adj(k0))), u)
            corr = mul(k0, mul(trans(-R*j), adj(k0)))
            ck(left == mul(right, corr) and corr[2] % q == 0 and corr[3] % q == 1,
               'absorbed integral upper correction')
            mismatches += d != e
            chi.append([u, d, j, e])
    cartan = Counter()
    for d in range(C):
        v = gcd(C, R*d)
        order = C//v
        a = next(j for j in range(r+1) if q**j == order)
        primitive_row = order, -R*d//v, 0, order
        ck(gcd(*primitive_row) == 1 and det(primitive_row) == q**(2*a),
           'Cartan distance')
        cartan[a] += 1
    ck([cartan[a] for a in range(r+1)] ==
       [1]+[(q-1)*q**(a-1) for a in range(1, r+1)], 'denominators')
    return [q, r, len(chi), mismatches, sum(a*n for a, n in cartan.items()), hash_rows(chi)]


def local(q, a):
    """Tree weight and primitive projective row integrals at depth 2a."""
    n = 2*a
    z = q**n
    tot = (q+1)*q**(n-1)
    costs = []
    for reach in range(n+1):
        # Exact sizes of intersections of a sphere with successive initial branches.
        tail = [tot]+[q**(n-i) for i in range(1, reach+1)]+[0]
        pieces = [l-r for l, r in zip(tail, tail[1:])]
        ck(sum(pieces) == tot and min(pieces) > 0, 'sphere partition')
        schur = sum(count*q**i for i, count in enumerate(pieces))
        ck(schur <= (n+1)*tot, 'Schur weight')
        costs.append(schur)
    # P^1(Z/q^n) = (x:1) and (1:q x). For (1:0) count by wedge valuation.
    cells = Counter({0: z})
    for x in range(z//q):
        w = gcd(z, q*x)
        i = next(j for j in range(1, n+1) if q**j == w)
        cells[i] += 1
    ck(sum(cells.values()) == tot and cells[n] == 1, 'projective rows')
    for i in range(1, n+1):
        ck(sum(cells[j] for j in range(i, n+1)) == q**(n-i), 'nested projective balls')
    kernel = []
    for h in (F(6, 5), F(3, 2)):  # q^(2s), with 0 < s <= 3/10.
        ck(1 < h and h**5 <= q**3, 'complementary exponent')
        lhs = sum(count*(q/h)**i for i, count in cells.items())
        rhs = tot+sum(((q/h)**i-(q/h)**(i-1))*q**(n-i) for i in range(1, n+1))
        ck(lhs == rhs, 'positive projective kernel decomposition')
        spherical = sum(count*(q*h)**i for i, count in cells.items())
        ck(spherical <= (n+1)*h**n*tot, 'complementary multiplier integral')
        kernel.append([str(h), str(lhs), str(spherical)])
    return [q, a, tot, len(costs), costs[-1], len(kernel), hash_rows([costs, kernel])]


def validate(v):
    ck(v['frequencies'] == list(FREQ), 'signed labels')
    ck([r[0] for r in v['masks']] == list(MODS), 'moduli')
    for p, pairs, cases, mixed, odd, bad, drop, flip, digest in v['masks']:
        ck(pairs == sum(gcd(p, R*D) == 1 for R, D in PAIRS)
           and cases == 2*len(FREQ)*pairs*len(units(p))
           and all(0 <= t <= cases for t in (mixed, odd, bad, drop, flip))
           and len(digest) == 64, 'phase census')
    ck([tuple(r[:3]) for r in v['covers']] == list(LEVELS), 'levels')
    for N, h, R, index, labels, tests, lost, changes, digest in v['covers']:
        ck(index == R*ix(N*h) and labels == sum(len(units(p)) for p in MODS if gcd(p, N*h) == 1)
           and tests == 3*labels and lost == 3*(labels-1) and 0 <= changes <= labels
           and len(digest) == 64, 'level lift')
    ck([tuple(r[:3]) for r in v['motion']] == list(TRIPLES), 'charts')
    for c, t, q, slots, digest in v['motion']:
        ck(c*c+t*t == q*q and slots == 198 and len(digest) == 64, 'derivatives')
    for key in ('rational', 'local'):
        ck([tuple(r[:2]) for r in v[key]] == list(LOCAL), 'Cartan grid')
    for q, r, pairs, mismatch, distance, digest in v['rational']:
        ck(pairs == q**r*len(units(q**r)) and 0 <= mismatch < pairs and
           distance == sum(j*(q-1)*q**(j-1) for j in range(1, r+1))
           and len(digest) == 64, 'translated rational census')
    for q, a, total, costs, last, count, digest in v['local']:
        ck(total == (q+1)*q**(2*a-1) and costs == 2*a+1 and count == 2 and
           last == total+2*a*(q-1)*q**(2*a-1) and len(digest) == 64, 'spherical census')


def run():
    v = {'frequencies': list(FREQ),
         'masks': [masks(p) for p in MODS],
         'covers': [covers(*triple) for triple in LEVELS],
         'motion': [motion(*triple) for triple in TRIPLES],
         'rational': [rational(*pair) for pair in LOCAL],
         'local': [local(*pair) for pair in LOCAL]}
    validate(v)
    return v


if __name__ == '__main__':
    print(json.dumps(run(), separators=(',', ':')))
