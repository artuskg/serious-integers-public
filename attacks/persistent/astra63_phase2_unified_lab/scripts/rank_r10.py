"""Exact controls for the rank criterion and nested-divisor sieve.

The modular-curve check certifies rank by a minor over a finite field on
actual integral loops. No asymptotic, height or pole estimates are sampled.
"""
from collections import deque
from math import gcd, prod
import json

from atg_r10 import ck
from flow_r10 import adj, det, mul, prime, scale, trans
from motohashi_r10 import hash_rows
from transfer_r10 import lower

ONE = (1, 0, 0, 1)
S = (0, -1, 1, 0)
R = (0, -1, 1, 1)
LEVELS = (3, 4, 5, 6, 7, 8, 9, 10, 11, 12)
FIELD = 1000003


def prime_at(m):
    return next(x for x in range(m+1, 2000, m) if prime(x))


def slots(p):
    # Ordered so the last entry labels infinity.
    return [(1, (1-p)*i, 0, p) for i in range(p)]+[(p, 0, 0, 1)]


def conj(g, h):
    a = mul(mul(g, h), adj(g))
    d = det(g)
    ck(all(t % d == 0 for t in a), 'conjugation integrality')
    return tuple(t//d for t in a)


def norm(g, m):
    return min(tuple(t % m for t in g), tuple(-t % m for t in g))


def level(g, m):
    return det(g) == 1 and all((a-b) % m == 0 for a, b in zip(g, ONE))


def reduction(m, p):
    mats = slots(p)
    G = [trans(m), lower(m, 1)]
    perms = []
    ck(all(det(a) == p and all((x-y) % m == 0 for x, y in zip(a, ONE))
           for a in mats), 'normalized lifts')
    for g in G:
        dest = []
        for B in mats:
            z = mul(B, g)
            candidates = []
            for j, C in enumerate(mats):
                h = mul(z, adj(C))
                if all(v % p == 0 for v in h):
                    k = tuple(v//p for v in h)
                    ck(level(k, m) and mul(k, C) == z, 'normalized reduction')
                    candidates.append(j)
            ck(len(candidates) == 1, 'kernel line')
            dest.append(candidates[0])
        ck(sorted(dest) == list(range(p+1)), 'slot permutation')
        perms.append(dest)
    seen, queue = {(0, 1)}, deque([(0, 1)])
    while queue:
        i, j = queue.popleft()
        for perm in perms:
            k = perm[i], perm[j]
            if k not in seen:
                seen.add(k)
                queue.append(k)
    ck(len(seen) == p*(p+1), 'two-transitivity')
    hit = []
    for a in range(p+1):
        g = (a, -1, 1, 0) if a < p else ONE
        h = conj(g, trans(m*p))
        line = []
        for B in mats:
            z = mul(B, g)
            r = gcd(z[0], z[2])
            x, y = z[0]//r, z[2]//r
            if y:
                b = -pow(y, -1, abs(x)) if x else -y
                d = (1+y*b)//x if x else 0
            else:
                b, d = 0, x
            d0 = x, b, y, d
            ck(det(d0) == 1, 'primitive completion')
            lift = next(mul(d0, trans(t)) for t in range(m)
                        if level(mul(mul(d0, trans(t)), adj(g)), m))
            ck(conj(B, h) == conj(lift, trans(m*r*r)), 'cusp width')
            line.append(r)
        ck(sorted(line) == [1]*p+[p], 'one large width')
        hit.append(line.index(p))
    ck(sorted(hit) == list(range(p+1)), 'all exceptional slots')
    return [m, p, len(seen), len(hit)**2, len(hit), hash_rows([perms, hit])]


def mod_index(m):
    return m**3*prod(q*q-1 for q in range(2, m+1) if m % q == 0 and prime(q))//(
        2*prod(q*q for q in range(2, m+1) if m % q == 0 and prime(q)))


def curve(m):
    """Reduced graph C2 * C3, edges are right cosets up to central sign.

    A closed word gives a circulation on the bipartite graph. Record the
    coefficients on chords of a spanning tree in integral cycle coordinates.
    """
    reps = [ONE]
    ids = {norm(ONE, m): 0}
    permutations = [[], []]
    for a in reps:
        for dest, v in zip(permutations, (S, R)):
            b = mul(a, v)
            x = norm(b, m)
            if x not in ids:
                ids[x] = len(reps)
                reps.append(b)
            dest.append(ids[x])
    n = len(ids)
    ss, rr = permutations
    tt = [rr[ss[i]] for i in range(n)]
    ck(n == mod_index(m) and all(
        i != ss[i] and i != rr[i] and ss[ss[i]] == rr[rr[rr[i]]] == i for i in range(n)),
        'free action and index')
    parent = list(range(2*n))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    chords = {}
    for i in range(n):
        a, b = root(min(i, ss[i])), root(n+min(i, rr[i], rr[rr[i]]))
        if a == b:
            chords[i] = len(chords)
        else:
            parent[b] = a
    r = len(chords)
    ck(r == 1+n//6, 'cycle rank')

    def path(g):
        # Euclidean expansion T^q S ... T^r; check the product up to sign.
        ck(level(g, m), 'closed loop')
        x, z = g, ONE
        word = []
        while x[2]:
            q = x[0]//x[2]
            word.append(q)
            x = mul(S, mul(trans(-q), x))
            z = mul(z, mul(trans(q), S))
        word.append(x[0]*x[1])
        z = mul(z, trans(word[-1]))
        ck(g in (z, scale(z, -1)), 'integral word product')
        pos, row = 0, [0]*r

        def step(i, count):
            j = ss[i]
            if i in chords:
                row[chords[i]] -= count
            if j in chords:
                row[chords[j]] += count
            return j

        for j, q in enumerate(word):
            whole, rem = divmod(q, m)
            if whole:
                anchor = pos
                for _ in range(m):
                    pos = rr[step(pos, whole)]
                ck(pos == anchor, 'T period')
            for _ in range(rem):
                pos = rr[step(pos, 1)]
            if j+1 < len(word):
                pos = step(pos, 1)
        ck(pos == 0, 'end of word')
        return row

    visited, cusps = set(), []
    for i in range(n):
        if i not in visited:
            j = i
            for _ in range(m):
                ck(j not in visited, 'cusp period')
                visited.add(j)
                j = tt[j]
            ck(j == i, 'cusp closure')
            cusps.append(conj(reps[i], trans(m)))
    ck(len(visited) == n and len(cusps)*m == n, 'cusp enumeration')
    return r, path, cusps


def pivot(row, basis):
    x = [a % FIELD for a in row]
    for j, a in enumerate(x):
        if not a:
            continue
        if j in basis:
            y = basis[j]
            for i in range(j, len(x)):
                x[i] = (x[i]-a*y[i]) % FIELD
        else:
            b = pow(a, -1, FIELD)
            basis[j] = [(b*t) % FIELD for t in x]
            return True
    return False


def cycles(m, p):
    r, path, cusps = curve(m)
    basis = {}
    for c in cusps:
        pivot(path(c), basis)
    ck(len(basis) == len(cusps)-1, 'puncture rank')
    h = r-len(basis)
    ck(h % 2 == 0, 'genus')
    B, C = slots(p)[0], slots(p)[-1]
    basis, rows = {}, []
    n = m*p
    for k in range(1, 12*r+200):
        a = 1+n*k
        for v in (1, 2, 3, 5, 7, 11, 13):
            b = n*v
            if gcd(a, b) != 1:
                continue
            d = pow(a, -1, b*n)
            g = a, b, (a*d-1)//b, d
            ck(level(g, n), 'source loop')
            left, right = path(conj(B, g)), path(conj(C, g))
            row = [i-j for i, j in zip(left, right)]
            if pivot(row, basis):
                rows.append([g, row])
            if len(basis) == r:
                break
        if len(basis) == r:
            break
    ck(len(basis) == r, 'incomplete period minor '+str((m, p, len(basis), r)))
    return [m, p, mod_index(m), r, len(cusps)-1, h, len(rows), hash_rows(rows)]


def simple(m, p):
    d0 = (p, 1, p-1, 1)
    wrong = 0
    witness = []
    for c in range(-p+1, p):
        if not c:
            continue
        b = -pow(m*c, -1, p) % p
        for z in (-1, 0, 1):
            t = b+z*p
            g = p, t, m*c, (1+m*c*t)//p
            k = mul(g, adj(d0))
            ck(det(g) == 1 and k[1] % p == 0, 'finite stabilizer')
            x = conj((1, 0, 0, p), k)
            y = mul(mul(lower(m, c), trans(t-1)), lower(m, -(p-1)//m))
            # The second equality is a congruence only. The exponent
            # (p-1)/m must vanish in the chosen lower group.
            target = mul(lower(m, c), trans(t))
            ck(x == y and mul(y, d0) != target and
               level(mul(mul(y, d0), adj(target)), m*m),
               'simple-factor identity')
            wrong += x != mul(mul(lower(m, c), trans(1-t)), lower(m, -(p-1)//m))
            witness.append(x)
    q = prime_at(m)
    # At the smaller prime the simplification can fail even in a
    # finite group with the upper power killed. Top left detects it.
    weak = q, 1, q-1, 1
    diff = mul(weak, adj(mul(lower(m, (q-1)//m), trans(1))))
    ck(diff[0] % (m*m) not in (1, m*m-1), 'insufficient modulus')
    return [m, p, len(witness), wrong, q, diff[0] % (m*m), hash_rows(witness)]


def gram(p, h):
    # Clear the common (p+1)^h on the powered Gram matrix.
    diag, off = p**h, (-1)**h
    s, d = diag+p*off, diag-off
    ck(d > 0 and (s == 0) == (h == 1) and s >= 0, 'Gram spectrum')
    return [p, h, diag, off, s, d, p+(s > 0)]


def clique(n, b, length):
    # A synthetic forbidden set A_b={1}. Test nested ratios and lifts.
    t = [1]
    chosen = []
    for _ in range(length-1):
        p = next(j for j in range(3, 1000, 2) if prime(j) and j % n == 1 % n
                 and gcd(j, n*b) == 1 and j not in chosen and
                 all((t[-1]*j-u) % (n*b) for u in t))
        chosen.append(p)
        t.append(t[-1]*p)
    r = -pow(n*b, -1, t[-1]) % t[-1]
    B = next(j for j in range(r+t[-1], r+500*t[-1], t[-1]) if prime(j))
    hits = []
    for j in range(length):
        for i in range(j):
            u = t[j]//t[i]
            d = (1+n*b*B)//u
            c = -pow(n*b, -1, u) % u
            g = u, b, n*c, (1+n*b*c)//u
            k = (B-c)//u
            ck(u > 1 and u % (n*b) != 1 and (u-1) % n == (d-1) % n == 0 and
               det(g) == 1 and (d*u-1) % B == 0 and
               mul(lower(n, k), g) == (u, b, n*B, d), 'pair ratio')
            hits.append([i, j, u, c, k, d])
    ck(len({z % B for z in t}) == length and B > t[-1], 'separation')
    return [n, b, length, chosen, t[-1], B, len(hits), hash_rows(hits)]


def validate(data):
    ck(data['field'] == FIELD and prime(FIELD), 'minor characteristic')
    for key in ['cycles', 'reduction']:
        ck([r[:2] for r in data[key]] == [[m, prime_at(m)] for m in LEVELS], 'level list')
    for m, p, order, rank, cusp, compact, rows, dig in data['cycles']:
        ck(order == mod_index(m) and 6*(rank-1) == order == (cusp+1)*m and
           compact == rank-cusp and compact % 2 == 0 and rows == rank and
           len(dig) == 64, 'homology decomposition')
    for m, p, count, cols, hits, d in data['reduction']:
        ck(count == p*(p+1) and cols == (p+1)**2 and hits == p+1 and
           len(d) == 64, 'slot and parabolic counts')
    ck([r[0] for r in data['simple']] == list(LEVELS), 'finite factors')
    for m, p, count, wrong, q, x, d in data['simple']:
        ck(p == prime_at(m*m) and count == 6*(p-1) and wrong == count-2 and len(d) == 64
           and q == prime_at(m) and x == q % (m*m) and x not in (1, m*m-1),
           'translation and modulus')
    for p, h, a, b, s, d, rank in data['gram']:
        ck(a == p**h and b == (-1)**h and s == a+p*b and d == a-b
           and rank == p+(h >= 2), 'diagonal and off-diagonal')
    for n, b, l, pool, t, B, count, dig in data['clique']:
        ck(b > 2*l+1 and prime(b) and gcd(n, b) == 1 and l-1 == len(pool) == len(set(pool))
           and all(prime(p) and (p-1) % n == 0 for p in pool) and prod(pool) == t
           and prime(B) and B > t and (1+n*b*B) % t == 0 and
           count*2 == l*(l-1) and len(dig) == 64, 'nested divisors')
        a = [prod(pool[:j]) % (n*b) for j in range(l)]
        ck(len(set(a)) == l, 'forbidden labels')


def run():
    data = {
        'field': FIELD,
        'cycles': [cycles(m, prime_at(m)) for m in LEVELS],
        'reduction': [reduction(m, prime_at(m)) for m in LEVELS],
        'simple': [simple(m, prime_at(m*m)) for m in LEVELS],
        'gram': [gram(p, h) for p in sorted({prime_at(m) for m in LEVELS})
                 for h in range(1, 9)],
        'clique': [clique(n, b, l) for n in (1, 2, 3, 4, 5)
                   for b, l in ((11, 3), (13, 4), (17, 5), (23, 6))]}
    validate(data)
    return data


if __name__ == '__main__':
    print(json.dumps(run(), separators=(',', ':')))
