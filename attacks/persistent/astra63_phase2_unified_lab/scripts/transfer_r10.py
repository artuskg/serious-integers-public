"""Finite checks for (107) and the one-block argument (110)–(123).

These checks do not evaluate any unknown Artin L-function or prove any
asymptotic statement. Only integers and fractions enter the certificates.
"""
from fractions import Fraction as F
from math import gcd
import json

from atg_r10 import ck
from flow_r10 import LEVELS, det, adj, mul, scale, trans, prime
from motohashi_r10 import hash_rows


def lower(n, k):
    return 1, 0, n*k, 1


def twoline(g, p, n):
    """Check the two independent integer matrices behind (113)–(114)."""
    P, b, c, d = g
    ck(P == p and c % n == 0 and det(g) == 1, 'relative matrix')
    eta, m = b, c//n
    A, V, M = (1, -eta, 0, p), (p, 0, n*m, 1), (p, eta, 0, 1)
    ck((1+n*eta*m) % p == 0 and mul(A, M) == (p, 0, 0, p)
       and mul(V, M) == scale(g, p), 'two projective equalities')
    return M


def equation(n, top, bottom, p):
    a, b = top
    c, d = bottom
    r = -pow(n*b, -1, a) % a if a != 1 else 0
    Y = a, b, n*r, (1+b*n*r)//a
    h = pow(d, -1, c) if c else 1
    X = h, ((h*d-1)//c if c else 0), c, d
    ck(det(Y) == det(X) == 1 and c % n == 0, 'two lifts')
    M = twoline(mul(Y, adj(X)), p, n)
    ck(mul(M, X) == top+bottom and det(top+bottom) == p, 'rows and determinant')
    return [Y, X, M]


def triangle(n, s):
    p = next(t for t in range(20000+s, 40000) if (t-s) % n == 0 and prime(t))
    q = next(t for t in range(p+n*s, 40000, n*s) if prime(t))
    b = (q-p)//s
    y, z, x, e = (p, b), (s, -1), (p-s, 1+b), (0, 1)
    rows = [(y, e, p), (y, x, q), (z, x, q)]
    E = [equation(n, *args) for args in rows]
    ck(E[0][0] == E[1][0] and E[1][1] == E[2][1] and (p-q) % n == 0,
       'identical lifts on alternating edges')
    # Residual column after the alternating sum, with prime phases indexed mod n.
    terms = {}
    for (Y, X, M), (_, _, P), sign in zip(E, rows, (1, -1, 1), strict=True):
        for key, weight in [(('v', X), sign), (('w', Y, P % n), -sign)]:
            terms[key] = terms.get(key, 0)+weight
    ck({key: a for key, a in terms.items() if a} ==
       {('v', (1, 0, 0, 1)): 1, ('w', E[2][0], s): -1}, 'last two vertices')
    return [n, s, p, q, b, *x, hash_rows(E)]


def diamond(n, p):
    """Reduce all cosets against every diamond with two different lifts."""
    mats = [(1, j, 0, p) for j in range(p)]+[(p, 0, 0, 1)]
    count = wrong = lifts = 0
    classes = []
    for t in range(1, n):
        if gcd(n, t) > 1:
            continue
        d = next(d for d in range(t, t+n*p, n) if d % p == 1)
        a = pow(d, -1, n*p*p)
        g = a, (a*d-1)//(n*p), n*p, d
        ck(det(g) == 1 and all((x-y) % p == 0 for x, y in zip(g, (1, 0, 0, 1))),
           'CRT lift')
        for D in (mats[0], mats[-1]):
            h = mul(mul(D, g), adj(D))
            ck(h[3] == p*d and h[2] % (n*p) == 0 and all(x % p == 0 for x in h)
               and det(h) == p*p, 'move diamond past diagonal')
        for r in (g, mul(g, lower(n, 1))):
            dest = []
            for A in mats:
                products = [(j, mul(mul(A, r), adj(B))) for j, B in enumerate(mats)]
                ok = [(j, h) for j, h in products if all(x % p == 0 for x in h)]
                ck(len(ok) == 1, 'unique reduced Hecke coset')
                j, h = ok[0]
                dest.append(j)
                ck(det(h) == p*p and h[2] % (n*p) == 0 and
                   (A[0]*(h[3]//p)-mats[j][0]*t) % n == 0, 'diamond covariance')
                wrong += (h[3]//p-t) % n != 0
                count += 1
            ck(sorted(dest) == list(range(p+1)), 'coset permutation')
            classes.append(dest)
            lifts += 1
    margin = (p-1)**2-4*p
    ck(margin > 0, 'polynomial elimination gap')
    return [n, p, lifts, count, wrong, margin, hash_rows(classes)]


def jacobi(x, n):
    ck(n > 1 and n % 2 and gcd(x, n) == 1, 'odd denominator')
    t = 1
    while n > 1:
        q = next(k for k in range(3, n+1, 2) if n % k == 0)
        if pow(x, (q-1)//2, q) != 1:
            t *= -1
        n //= q
    return t


def signed(n, a, c):
    m = -a
    s = jacobi(c, m)
    P = next(t for t in range(3, 100000, 4) if (t-s*c) % m == 0 and n % t and prime(t))
    C = s*P
    d = pow(a, -1, n*abs(c))
    g = a, (a*d-1)//(n*c), n*c, d
    G = mul(lower(n, (C-c)//a), g)
    k = next(t for t in range(1, P) if pow(a, t, n*P) == 1)
    top = a**(k+1)
    H = mul(trans((top-a)//(n*C)), G)
    ck(g[2] == n*c and det(g) == det(G) == det(H) == 1 and G[2] == n*C and
       H[0] == top and H[2:] == G[2:] and k % 2 == 1, 'odd-order lift')
    # Exercise both changes of lower row, without assuming the new entry prime.
    B = C+2*top
    for M in (G, H):
        T = mul(lower(n, (B-C)//M[0]), M)
        ck(T[2] == n*B and (T[3]*M[0]-1) % B == 0, 'paired progression')
    return [n, a, c, s, P, k, top.bit_length(), (top-a) % (n*P), str(F(k+1, 2*(k+2)))]


def odd_bound(B):
    """Exact independent-set maximum on x, -3x, ... with jumps 1 and 4."""
    a = -3
    h = next(k for k in range(1, B) if pow(a, k, B) == 1)
    ck(h > 4 and (B-7) % 81 == 0, 'simultaneous progression')
    best = 0
    for first in range(16):
        if first & (first << 1):
            continue
        table = {first: first.bit_count()}
        for _ in range(4, h):
            nxt = {}
            for word, value in table.items():
                for bit in range(2):
                    if bit and word & 9:
                        continue
                    new = ((word << 1) | bit) & 15
                    nxt[new] = max(nxt.get(new, 0), value+bit)
            table = nxt
        for end, total in table.items():
            if end & first or (end & 1 and first & 8):
                continue
            best = max(best, total)
    ck(best*5 <= 2*h and (B-1) % h == 0, 'strict support loss')
    return [B, h, best, (B-1)//h*best, (B-1)//h*(h//2)]


def short_euler():
    # Degree, trace and determinant enumerate integral real unit-root patterns.
    rows = []
    for a, d in ((0, 0), (1, 0), (-1, 0), (0, -1), (-2, 1), (-1, 1), (0, 1),
                 (1, 1), (2, 1)):
        seq = [1, a]
        for j in range(30):
            seq.append(a*seq[-1]-d*seq[-2])
        active = wrong = 0
        for r in range(12):
            for k in range(20):
                t = seq[r+k]-(a*seq[r+k-1] if k else 0)+(d*seq[r+k-2] if k >= 2 else 0)
                ck(t == (seq[r] if k == 0 else (-d*seq[r-1] if k == 1 and r else 0)),
                   'local quotient')
                active += int(t != 0)
                wrong += int(k == 1 and r > 0 and d*seq[r-1] != 0)
        rows.append([a, d, active, wrong])
    return rows


def stop(depth):
    # Toy lengths log(2)*16*j. Charge 2^(6j) at kappa=3/8.
    terms = [(1, F(1, 5)), (2, F(1, 9)), (5, F(1, 8))]
    counts, masses = [0]*(depth+5), [F()]*(depth+5)
    counts[0], masses[0] = 1, F(1)
    for k in range(depth):
        for j, w in terms:
            counts[k+j] += counts[k]
            masses[k+j] += w*masses[k]
    terminal = sum(masses[j]*F(1, 2**j) for j in range(depth, depth+5))
    earlier = sum(masses[j]*4**j for j in range(depth))
    ck(sum(masses) < 2 and terminal <= F(2, 2**depth) and earlier < 2*4**depth,
       'stopping weights')
    return [depth, sum(counts), sum(counts[depth:]), str(sum(masses)), str(terminal), str(earlier)]


def validate(v):
    for n, s, p, q, b, c, d, dig in v['edges']:
        ck(0 < s < n and p % n == q % n == s and q-p == b*s
           and p < q < 2*p and b % n == c % n == 0 and c == p-s and d == b+1
           and det((s, -1, c, d)) == det((p, b, c, d)) == q
           and gcd(c, d) == 1 and len(dig) == 64, 'triangle witness')
    for n, p, lifts, count, wrong, gap, dig in v['diamonds']:
        phi = sum(gcd(t, n) == 1 for t in range(n))
        ck(lifts == 2*phi and count == 2*phi*(p+1) and wrong == 2*phi*(p % n != 1)
           and gap == (p-1)**2-4*p > 0 and len(dig) == 64, 'diamond witness')
    for n, a, c, s, P, k, bits, res, frac in v['odd']:
        ck(a < -1 and (a-1) % 4 == (a-1) % n == 0 and abs(s) == 1 and
           (P-s*c) % a == 0 and P % 4 == 3 and prime(P) and n % P != 0
           and pow(a, (P-1)//2, P) == pow(a, k, n*P) == 1 and k >= 1 and k % 2 == 1
           and bits == (a**(k+1)).bit_length() and res == 0 and
           F(frac) == F(k+1, 2*(k+2)) < F(1, 2), 'reciprocity witness')
    for B, h, best, whole, omitted in v['cycles']:
        ck(prime(B) and (B-7) % 81 == 0 and pow(-3, h, B) == 1 and (B-1) % h == 0
           and whole*h == best*(B-1) and omitted*h == (h//2)*(B-1)
           and whole*5 <= 2*(B-1) and whole < omitted, 'odd-cycle witness')
    for a, d, active, wrong in v['euler']:
        ck(wrong == sum(d != 0 and (a == 0 and j % 2 == 0 or abs(a) == 1 and j % 3 != 2
                                   or abs(a) == 2) for j in range(11))
           and active == wrong+sum((j == 0 if d == a == 0 else
                                    j % 2 == 0 if not a else j % 3 != 2 if d and abs(a) == 1
                                    else True) for j in range(12)), 'local prime powers')
    for m, count, terms, w, t, s in v['stop']:
        ck(count == 1+3*(count-terms) and F(w) < 2 and
           F(t) <= F(2, 2**m) and F(s) < 2*4**m, 'node identities')


def run():
    data = {
        'edges': [triangle(n, s) for n in LEVELS for s in range(1, min(n, 8)) if gcd(s, n) == 1],
        'diamonds': [diamond(n, p) for n in LEVELS for p in (7, 11, 13, 17) if n % p],
        'odd': [signed(n, 1-4*n*j, c) for n in LEVELS for j in (1, 2)
                for c in (-3, -1, 1, 3) if gcd(c, 1-4*n*j) == 1],
        'cycles': [odd_bound(B) for B in range(88, 3000, 81) if prime(B)],
        'euler': short_euler(), 'stop': [stop(t) for t in (4, 8, 16, 32, 64, 128)]}
    validate(data)
    return data


if __name__ == '__main__':
    print(json.dumps(run(), separators=(',', ':')))
