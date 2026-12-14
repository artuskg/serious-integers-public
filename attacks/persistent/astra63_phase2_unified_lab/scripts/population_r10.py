"""Exact small-conductor controls for (144)–(164).

Tests use actual unit groups and finite cyclic Euler parameters. The estimates
for arbitrary moduli and zero sets are mathematical arguments in the report.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, gcd, lcm, prod
import json

from atg_r10 import ck
from flow_r10 import adj, det, mul, prime, scale, trans, wu
from motohashi_r10 import canon, conv, hash_rows
from transfer_r10 import lower

MODULI = tuple(range(1, 21))+(24, 25, 27, 28, 30, 32, 36, 40, 45, 48)
LEVELS = (1, 2, 3, 4, 5, 7, 11, 18)
BOUND = 32768


@lru_cache(None)
def divisors(n):
    return tuple(j for j in range(1, n+1) if n % j == 0)


@lru_cache(None)
def units(n):
    return tuple(j for j in range(n) if gcd(j, n) == 1)


@lru_cache(None)
def factors(n):
    out = []
    p = 2
    while p*p <= n:
        if n % p:
            p += 1
            continue
        j = 0
        while n % p == 0:
            j += 1
            n //= p
        out.append((p, j))
        p += 1
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def mu(n):
    return 0 if any(j > 1 for _, j in factors(n)) else (-1)**len(factors(n))


@lru_cache(None)
def primitive(m):
    """All additive exponent tables in units mod phi(m), including 2-powers."""
    u = units(m)
    h = len(u)
    chars = [{1 % m: 0}]
    while len(chars[0]) < h:
        g = next(a for a in u if a not in chars[0])
        k = next(b for b in range(1, h+1) if pow(g, b, m) in chars[0])
        chars = [{a*pow(g, j, m) % m: (v+j*e) % h for j in range(k)
                  for a, v in chi.items()}
                 for chi in chars for e in range(h)
                 if (k*e-chi[pow(g, k, m)]) % h == 0]
    ck(len({tuple(chi[a] for a in u) for chi in chars}) == len(chars) == h,
       'unit characters')
    for chi in chars:
        ck(all((chi[a*b % m]-chi[a]-chi[b]) % h == 0 for a in u for b in u),
           'character multiplication')
    prim = [chi for chi in chars if all(
        any(a % d == 1 % d and chi[a] for a in u) for d in divisors(m)[:-1])]
    ck(len(prim) == sum(mu(m//d)*len(units(d)) for d in divisors(m)),
       'primitive census')
    return prim


def gauss(M):
    checked = wild = imprimitive = odd = wrong = lost = 0
    vector = []
    for m in divisors(M):
        h = len(units(m))
        L = lcm(M, h)
        j = M//m
        for chi in primitive(m):
            odd += chi[-1 % m] != 0
            wild += m % 4 == 0
            imprimitive += j != 1
            X = {a: t*(L//h) for a, t in chi.items()}
            t = Counter((a*(L//m)-X[a]) % L for a in units(m))
            tc = Counter((a*(L//m)+X[a]) % L for a in units(m))
            ck(canon(conv(t, tc, L), L) == canon({X[-1 % m]: m}, L), 'Gauss pair')
            for n in range(M):
                a = Counter((x*n*(L//M)-X[x % m]) % L for x in units(M))
                y, flipped, no_mu = Counter(), Counter(), Counter()
                for r in divisors(j):
                    if n % r or gcd((j//r)*(n//r), m) != 1:
                        continue
                    k = X[(n//r) % m]-X[(j//r) % m]
                    y[k] += r*mu(j//r)
                    flipped[-k] += r*mu(j//r)
                    if r == j:
                        no_mu[k] += r
                target = canon(a, L)
                ck(target == canon(conv(t, y, L), L), 'imprimitive Gauss formula')
                wrong += target != canon(conv(t, flipped, L), L)
                lost += target != canon(conv(t, no_mu, L), L)
                vector.append(target)
                checked += 1
    return [M, len(units(M)), imprimitive, wild, odd, checked, wrong, lost, hash_rows(vector)]


@lru_cache(None)
def hecke(n, L):
    # Exact formal polynomial for a_n and the exponent of the determinant.
    a, delta = {0: 1}, 0
    for p, e in factors(n):
        x, y = 2*p+1, 3*p-1
        a = conv(a, Counter((i*x+(e-i)*y) % L for i in range(e+1)), L)
        delta += (x+y)*e
    return a, delta % L


def reorder(M):
    compare = omitted = overlap = sym = wrong = 0
    witness = []
    for m in divisors(M):
        h, j = len(units(m)), M//m
        L = 17*h
        for chi in primitive(m):
            e = {x: 17*t for x, t in chi.items()}
            overlap += gcd(j, m) != 1
            terms = []
            poly = Counter()
            for r in divisors(j):
                if not mu(j//r) or gcd(j//r, m) > 1:
                    continue
                for l in divisors(r):
                    if not mu(l) or gcd(l, m) > 1:
                        continue
                    A = hecke(r//l, L)[0]
                    phase = -e[(j//r) % m]+e[l % m]+hecke(l, L)[1]
                    sign = mu(j//r)*mu(l)
                    terms.append((r, l, A, phase, sign))
                    # Keep square classes separate, combine integer factors.
                    d = prod(p**(v//2) for p, v in factors(r//l))
                    for i, t in A.items():
                        poly[(r*l, (r//l)//(d*d), (i+phase) % L)] += d*t*sign
            delta = hecke(j, L)[1]
            sym += 1
            for (u, sq, i), v in poly.items():
                ck(v == poly[(j*j//u, sq, (delta-i) % L)], 'dilation reversal')
            wrong += any(v != poly[(j*j//u, sq, -i % L)] for (u, sq, i), v in poly.items())
            # Compare unnormalized frequency coefficients, including sqrt(rl).
            probes = set(range(1, 2*j+1)) | {u*v for u in divisors(j*j) for v in (1, 2, 3, 5)}
            for n in sorted(probes):
                target = Counter()
                for r in divisors(j):
                    if n % r or gcd(j//r*(n//r), m) > 1:
                        continue
                    for i, v in hecke(n, L)[0].items():
                        target[(i+e[n//r % m]-e[j//r % m]) % L] += r*mu(j//r)*v
                b, erased = Counter(), Counter()
                for r, l, A, phase, sign in terms:
                    if n % (r*l) or gcd(n//(r*l), m) > 1:
                        continue
                    k = n//(r*l)
                    for i, v in conv(A, hecke(k, L)[0], L).items():
                        pos = (i+phase+e[k % m]) % L
                        b[pos] += v*r*sign
                        if l == 1:
                            erased[pos] += v*r*sign
                ck(target == b, 'Hecke dilation and overlap')
                compare += 1
                omitted += target != erased
            witness.append(sorted(poly.items()))
    return [M, sym, overlap, compare, omitted, wrong, hash_rows(witness)]


def pairs(N):
    rec = []
    wrong = comp = neg = 0
    for j, k, i in product((-1, 1), (-2, -1, 1, 2), (0, 2)):
        g = mul(mul(trans(j), lower(N, k)), trans(i))
        a, b, c, d = g
        ck(det(g) == 1 and c % N == 0 and (d-1) % N == 0, 'group')
        for p in range(3, 49):
            if gcd(p, c) != 1:
                continue
            for q in range(3, 49):
                if gcd(p, q) > 1 or (q-p*d) % c:
                    continue
                eta = (p*d-q)//c
                h = (p-a*q)//c
                t = -pow(eta*N, -1, p)
                Y = p, eta, N*t, (1+N*eta*t)//p
                T = mul(Y, adj(g))
                ck(T[:2] == (q, h) and (eta*c+q) % p == (h*c-p) % q == 0,
                   'two row labels')
                ck(det(T) == det(Y) == 1 and (p-q) % N == 0, 'lifts and character')
                # Projective maps cleared exactly. For X=(M,r;Nv,w),
                # translation by -v/M after inversion uses an actual lift.
                for X, A in ((Y, (1, 0, 0, 1)), (T, g)):
                    M, r, s, u = X
                    v = s//N
                    ck(s == N*v and (N*r*v+1) % M == 0, 'dual translate')
                    Z = mul((M, r, 0, M), A)
                    B = mul((M, -v, 0, M), mul(wu(N*M*M), Z))
                    ck(B == scale(mul(wu(N), Y), M**3), 'shared dual map')
                    wrong += B != mul((M, v, 0, M), mul(wu(N*M*M), Z))
                Zp = p, eta, 0, p
                Zq = mul((q, h, 0, q), g)
                ck(scale(Zp, c) == (p*c, p*d-q, 0, c*p) and
                   scale(Zq, c) == (p*c, p*d-q, c*c*q, c*d*q), 'compact shifts')
                comp += not prime(p) and not prime(q)
                neg += c < 0
                rec.append([j, k, i, p, q, eta, h, T[2]])
    return [N, len(rec), comp, neg, wrong, hash_rows(rec)]


def split(P0, P1):
    def a(t):
        return prod(j+1 for _, j in factors(t))
    no = power = rep = loss = many = over = total = 0
    for n in range(1, BOUND+1):
        f = factors(n)
        hits = [(p, j) for p, j in f if P0 <= p < P1]
        if not hits:
            no += 1
            continue
        P = 1 << (hits[0][0].bit_length()-1)
        hits = [(p, j) for p, j in hits if p < 2*P]
        k = len(hits)
        many += k > 1
        q = a(n)
        alt = F(0)
        bad = 0
        for p, j in hits:
            b = n//p
            ck(all(not P0 <= l < P for l, _ in factors(b)), 'earlier block')
            y = sum(P <= l < 2*P for l, _ in factors(b))
            ck(y == k-(j == 1), 'prime multiplicity')
            alt += F(2*a(b), 1+y)
            if j > 1:
                bad += ((j+1)*a(n//(p**j)))**2
        ck((alt-q)**2*k <= bad, 'repeated-prime error bound')
        rep += bad > 0
        power += bad == 0
        loss += alt != q
        over += sum(2*a(n//p) for p, _ in hits) != q
        total += k
    return [P0, P1, no, power, rep, loss, many, over, total]


def spacing(X):
    pairs = rows = 0
    for m in range(X, 2*X+1):
        val = F(0)
        for d in divisors(m):
            if mu(d):
                val += prod(F(2*p-1, (p-1)**2) for p, _ in factors(d))
        ck(val == F(m, len(units(m)))**2, 'totient square')
    for d in range(1, 2*X+1):
        cells = sorted(F(u, m) for m in range(X, 2*X+1) if m % d == 0 for u in units(m))
        if cells:
            gaps = [y-x for x, y in zip(cells, cells[1:]+[1+cells[0]])]
            ck(min(gaps) >= F(d, 4*X*X) and sum(gaps) == 1, 'restricted spacing')
            pairs += len(gaps)
            rows += 1
    return [X, rows, pairs, sum(len(divisors(m))*len(units(m)) for m in range(X, 2*X+1))]


def window(n):
    z = [(-1)**j*comb(n, j) for j in range(n+1)]
    def deriv(k, x):
        return sum(w*factorial(2*j)//factorial(2*j-k)*x**(2*j-k)
                   for j, w in enumerate(z) if 2*j >= k)
    ends = [deriv(k, x) for k in range(n) for x in (-1, 1)]
    bound = sum(abs(w)*factorial(2*j)//factorial(2*j-n)
                for j, w in enumerate(z) if 2*j >= n)
    ck(not any(ends) and bound <= (4*n)**n and deriv(n, 1) == (-2)**n*factorial(n),
       'cutoff derivative')
    return [n, len(ends), bound, deriv(n, 1), str(F(16, 100)**n)]


def validate(v):
    ck(v['bound'] == BOUND, 'split bound')
    for key in ('gauss', 'hecke'):
        ck([r[0] for r in v[key]] == list(MODULI), 'conductor list')
    for M, size, impr, wild, odd, count, flip, loss, digest in v['gauss']:
        primitive_count = sum(mu(M//d)*len(units(d)) for d in divisors(M))
        ck(size == len(units(M)) and impr == size-primitive_count and odd == size//2
           and wild == (size-size//len(units(M & -M))) and count == M*size
           and 0 <= flip <= count and 0 <= loss <= count and len(digest) == 64,
           'character census')
    for M, sym, overlap, count, drop, wrong, digest in v['hecke']:
        expected = sum(len(primitive(m)) for m in divisors(M) if gcd(m, M//m) > 1)
        ck(sym == len(units(M)) and overlap == expected and 0 <= wrong <= sym
           and count >= 4*sym and 0 <= drop <= count and len(digest) == 64,
           'reversal census')
    ck([r[0] for r in v['pairs']] == list(LEVELS), 'level list')
    for N, total, comp, neg, wrong, digest in v['pairs']:
        ck(total == 2*neg and wrong == 2*total and 0 <= comp <= total and len(digest) == 64,
           'edge labels')
    ck([r[0] for r in v['split']] == [2**j for j in range(1, 7)], 'first dyadic hits')
    for P, Q, no, once, rep, loss, many, over, total in v['split']:
        ck(Q == 128 and no+once+rep == BOUND and 0 <= loss <= rep and
           many <= over <= once+rep and total >= once+rep+many, 'sieve errors')
    ck([r[0] for r in v['spacing']] == [8, 12, 32, 64, 80], 'spacing inventory')
    for X, rows, pairs, expected in v['spacing']:
        ck(rows == 2*X and pairs == expected == sum(len(divisors(m))*len(units(m))
           for m in range(X, 2*X+1)), 'fraction inventory')
    ck([r[0] for r in v['window']] == list(range(1, 25)), 'window orders')
    for n, ends, bound, endpoint, gain in v['window']:
        ck(ends == 2*n and endpoint == (-2)**n*factorial(n)
           and bound == sum(comb(n, j)*prod(range(2*j-n+1, 2*j+1))
                            for j in range((n+1)//2, n+1))
           and bound <= (4*n)**n and F(gain) == F(4, 25)**n, 'edge and derivative')


def run():
    result = {
        'bound': BOUND,
        'gauss': [gauss(m) for m in MODULI],
        'hecke': [reorder(m) for m in MODULI],
        'pairs': [pairs(n) for n in LEVELS],
        'split': [split(2**j, 128) for j in range(1, 7)],
        'spacing': [spacing(X) for X in (8, 12, 32, 64, 80)],
        'window': [window(n) for n in range(1, 25)]}
    validate(result)
    return result


if __name__ == '__main__':
    print(json.dumps(run(), separators=(',', ':')))
