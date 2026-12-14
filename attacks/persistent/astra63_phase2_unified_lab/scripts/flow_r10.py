"""Exact finite controls for the polar converse, §§1.23–1.29.

Only algebra, rational geometry and finite models are tested here. None of the
spectral, analytic growth, limiting or population statements follows by sampling.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, comb
import json

from atg_r10 import ck
from motohashi_r10 import canon, conv, shifted, hash_rows

LEVELS = [4, 5, 7, 11, 12, 18, 25, 37]
PRIMES = [3, 5, 7, 11, 13, 17, 19, 23]


def det(g):
    a, b, c, d = g
    return a*d-b*c


def mul(g, h):
    a, b, c, d = g
    x, y, z, w = h
    return a*x+b*z, a*y+b*w, c*x+d*z, c*y+d*w


def adj(g):
    a, b, c, d = g
    return d, -b, -c, a


def scale(g, k):
    return tuple(k*t for t in g)


def trans(t):
    return 1, t, 0, 1


def wu(n):
    return 0, -1, n, 0


def weil(n, p, a):
    b = -pow(n*a, -1, p) % p
    g = p, -a, -n*b, (1+n*a*b)//p
    return b, g


def phases(p):
    """Direct cyclotomic comparisons for every nonprincipal mode."""
    L = p*(p-1)
    root = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p-1)}) == p-1)
    logs = {pow(root, i, p): i for i in range(p-1)}
    total, flipped = 0, 0
    for j in range(1, p-1):
        def tau(s):
            return Counter((a*(p-1)+p*s*j*r) % L for a, r in logs.items())
        x = tau(1)
        y = conv(tau(-1), conv(x, x, L), L)
        for n in range(1, p):
            left = canon(shifted(y, p*j*logs[n]), L)
            right = canon(shifted(x, p*j*logs[-n % p], p), L)
            ck(left == right and any(left), 'Gauss parity')
            wrong = canon(shifted(x, p*j*logs[n], p), L)
            flipped += (left != wrong)
            total += 1
    return [p, root, total, flipped]


def recurrences():
    """Two unit roots in the cyclic group ring. No root approximation."""
    totals = []
    for n in (5, 8, 12):
        checked = wrong = 0
        for u in range(n):
            for v in range(n):
                def coeff(k):
                    return Counter((u*j+v*(k-j)) % n for j in range(k+1))
                trace = coeff(1)
                d = (u+v) % n
                dual = Counter({-j % n: c for j, c in trace.items()})
                ck(trace == conv(dual, Counter([d]), n), 'dual trace phase')
                for k in range(1, 13):
                    product = conv(trace, coeff(k), n)
                    right = coeff(k+1)+conv(Counter([d]), coeff(k-1), n)
                    ck(product == right, 'Hecke recurrence')
                    wrong += (product != coeff(k+1)+conv(Counter([-d % n]), coeff(k-1), n))
                    checked += 1
        totals.append([n, checked, wrong])
    return totals


def descent(n, p):
    """Fricke chart, mixed Hecke cosets and a nondiscrete rational generator."""
    rows = []
    for a in range(1, p):
        b, g = weil(n, p, a)
        check = mul(mul(mul(wu(n), trans(F(b, p))), wu(n*p*p)), trans(-F(a, p)))
        ck(check == scale(g, -n*p) and det(g) == 1, 'Fricke matrix')
        ck(g[3]*p % n == 1 and (n*a*b+1) % p == 0, 'inverse residue')
        rows.append(g)
    cosets = [(1, b, 0, p) for b in range(p)]+[(p, 0, 0, 1)]
    perm, phases_out, matrices = [], [], []
    for b, L in enumerate(cosets):
        left = mul(L, (1, 0, n, 1))
        candidates = []
        for k, R in enumerate(cosets):
            z = mul(left, adj(R))
            if all(x % p == 0 for x in z):
                h = tuple(x//p for x in z)
                ck(det(h) == 1 and h[2] % n == 0 and mul(h, R) == left, 'Hecke reduction')
                candidates.append((k, h))
        ck(len(candidates) == 1, 'unique coset')
        k, h = candidates[0]
        ck((h[3]*L[0]-cosets[k][0]) % n == 0, 'diamond phase')
        perm.append(k)
        phases_out.append(h[3] % n)
        matrices.append(h)
    special, dest = -pow(n, -1, p) % p, pow(n, -1, p)
    ck(sorted(perm) == list(range(p+1)) and perm[special] == p and perm[-1] == dest,
       'special swap')
    delta = matrices[special]
    P = mul(mul(adj(delta), cosets[dest]), adj(cosets[-1]))
    ck(det(P) == p*p and any(x % p for x in P), 'pM rank one')
    candidates = [mul(trans(a), (1, 0, n*b, 1)) for a in range(p) for b in range(p)]
    H = next(mul(P, h) for h in candidates if (mul(P, h)[0]+mul(P, h)[3]) % p)
    T = (1, 0, 0, 1)
    for j in range(1, 10):
        T = mul(T, H)
        ck(any(x % p for x in T) and det(T) == p**(2*j), 'denominators')
    return [n, p, special, dest, phases_out[special], phases_out[-1],
            len(rows), sum(a != 1 for a in phases_out), H[0]+H[3], hash_rows([rows, perm])]


def prime(p):
    return p >= 2 and not any(p % i == 0 for i in range(2, isqrt(p)+1))


def sieve(n):
    """Pairs giving an actual generator product and exact support pricing."""
    a, b, c, d = 1+n, -n, n, 1-n
    ck(a*d-b*c == 1, 'lift')
    entries = []
    for B in range(2, 1500):
        if not prime(B) or n*(d-1) % B == 0 or (B-b) % d:
            continue
        A = a+c*((B-b)//d)
        h = A, B, c, d
        ck(det(h) == 1 and (A*d-1) % B == 0, 'top row')
        p = next(k for k in range(B+1, B+1000) if prime(k) and n % k)
        target = next(k for k in range(p+1, p+1+n*B) if (k-p) % n == (k-A*p) % B == 0)
        q = next(target+j*n*B for j in range(2000) if prime(target+j*n*B))
        m = (q-A*p)//(n*B)
        r = -pow(n*m, -1, p) % p
        delta = (p, r, n*m, (1+r*n*m)//p)
        g = mul(h, delta)
        ck(g[0] == q and det(g) == det(delta) == 1 and (A*p-q) % (n*B) == 0, 'pair')
        entries.append([B, p, q, A, m, r, g[2]])
        if len(entries) == 4:
            break
    ck(len(entries) == 4, 'sieve samples')
    return entries


def supports(B):
    independent, tight, wrong = 0, 0, 0
    for a in range(2, B):
        for bits in range(1, 1 << (B-1)):
            S = {i for i in range(1, B) if bits >> (i-1) & 1}
            d = len(S)
            if any(a*i % B in S for i in S):
                wrong += (B*d-d*d < d*d)
                continue
            independent += 1
            ck(2*d <= B-1 and B*d-d*d >= d*d, 'residue support')
            tight += (2*d == B-1)
    return [B, independent, tight, wrong]


def width_at(t, marks):
    return max([8]+[20*h-abs(t-(j*h+h//2)) for h, j in marks])


def mesh(seed):
    """A dyadic ruler in doubled integer units. Cells use exact displacements."""
    size = 16384
    marks = [(h, (37*seed+61*i+17) % (size//h)) for i, h in enumerate((2, 4, 8, 16, 32, 64))]
    r = [width_at(t, marks) for t in range(size+1)]
    ck(all(abs(a-b) <= 1 for a, b in zip(r, r[1:])), 'Lipschitz')
    def split(s, h):
        if min(r[s:s+h+1]) >= h:
            return [(s, h)]
        return split(s, h//2)+split(s+h//2, h//2)
    leaves = split(0, size)
    charges = [0]*len(marks)
    ratio = 1
    for i, (s, h) in enumerate(leaves):
        ck(h <= min(r[s:s+h+1]) <= max(r[s:s+h+1]) <= 4*h and (h, s//h) not in marks,
           'good centre')
        if i:
            a, b = leaves[i-1]
            ck(a+b == s, 'shared cut')
            ratio = max(ratio, max(h, b)//min(h, b))
        if h > 16:
            j = next(j for j, (d, u) in enumerate(marks)
                     if 20*d-abs(s+h//2-u*d-d//2) >= h)
            charges[j] += h
    ck(sum(h for s, h in leaves) == size and ratio <= 4, 'partition')
    ck(all(c <= 60*h for c, (h, j) in zip(charges, marks)), 'tail pricing')
    return [seed, len(leaves), ratio, sum(charges), sum(h for s, h in leaves if h <= 16),
            str(max(F(c, h) for c, (h, j) in zip(charges, marks))), hash_rows(leaves)]


def horocycle(h0, k, b):
    """Enumerate the union of the relaxed intervals (99) intersected with [-1,1]."""
    u, v, w, z = h0
    ck(det(h0) == 1, 'compact lift')
    E, R = 2**k, 2**b
    small, large = F(1, E*R), F(E, R)
    # Inverse matrix gives these exhaustive row ranges from |B|<large+small.
    C = int(abs(z)*large+abs(w)*(large+small))
    D = int(abs(v)*large+abs(u)*(large+small))
    intervals = []
    for c in range(-C, C+1):
        for d in range(-D, D+1):
            if gcd(c, d) != 1 or c < 0 or (not c and d < 0):
                continue
            a, f = c*u+d*w, c*v+d*z
            if abs(a) >= large or abs(f) >= abs(a)+small:
                continue
            if not a:
                intervals.append((F(-1), F(1)))
                continue
            x, y = sorted([(-f-small)/a, (-f+small)/a])
            intervals.append((max(x, F(-1)), min(y, F(1))))
    end = F(-1)
    length = F()
    for x, y in sorted(intervals):
        length += max(F(), y-max(end, x))
        end = max(y, end)
    return len(intervals), length*R*R/2


def cusps():
    charts = [(1, 0, 0, 1), (1, F(1, 2), 0, 1), (1, 0, F(1, 2), 1),
              (F(1, 2), 1, 0, 2), (2, 0, F(1, 2), F(1, 2))]
    result = []
    for i, h0 in enumerate(charts):
        for b in range(1, 5):
            tests = [horocycle(h0, k, b) for k in range(7)]
            result.append([i, b, sum(t[0] for t in tests), str(max(t[1] for t in tests)),
                           [str(t[1]) for t in tests]])
    return result


def validate(v):
    for p, root, total, wrong in v['phases']:
        ck(total == (p-1)*(p-2) and wrong*2 == (p-1)**2 and
           len({pow(root, i, p) for i in range(p-1)}) == p-1, 'character totals')
    for n, total, wrong in v['traces']:
        # A partial turn on the cyclic subgroup has trivial translation
        # stabilizer. A whole number of turns is invariant on that subgroup.
        alt = 0
        for u in range(n):
            for w in range(n):
                g = gcd(n, u-w)
                shift = 2*(u+w) % n
                if shift:
                    alt += 12-(12//(n//g) if shift % g == 0 else 0)
        ck(total == 12*n*n and wrong == alt, 'trace totals')
    for n, p, s, k, a, d, z, diff, tr, digest in v['descent']:
        ck([s, k] == [(-pow(n, -1, p)) % p, pow(n, -1, p)] and
           [a, d] == [p % n, pow(p, -1, n)] and z == p-1 and
           diff == 2*(p % n != 1) and tr % p != 0 and len(digest) == 64, 'cosets')
    for n, rows in v['sieve']:
        for B, p, q, A, m, r, c in rows:
            ck(prime(B) and prime(p) and prime(q) and p > B and q > p and
               (B+n) % (n-1) == 0 and A*(1-n)-n*B == 1 and
               q == A*p+n*m*B and c == n*p+(1-n)*n*m and (n*m*r+1) % p == 0, 'lift witness')
    for p, good, tight, wrong in v['supports']:
        bad = (p-2)*((1 << (p-1))-comb(p-1, (p-1)//2))//2
        ck(good >= tight > 0 and wrong == bad, 'support census')
    for i, count, r, big, small, charge, digest in v['mesh']:
        ck(1 < count <= 16384 and 1 <= r <= 4 and big+small == 16384 and
           0 <= F(charge) <= 60 and len(digest) == 64, 'mesh')
    for i, b, count, price, samples in v['cusps']:
        ck(len(samples) == 7 and min(map(F, samples)) >= 0 and
           max(map(F, samples)) == F(price) <= 2 and count > 0, 'cusp intervals')


def run():
    data = {'phases': [phases(p) for p in PRIMES], 'traces': recurrences(),
            'descent': [descent(n, p) for n in LEVELS for p in PRIMES if n % p],
            'sieve': [[n, sieve(n)] for n in LEVELS],
            'supports': [supports(p) for p in PRIMES if p <= 13],
            'mesh': [mesh(i) for i in range(10)], 'cusps': cusps()}
    validate(data)
    return data


if __name__ == '__main__':
    print(json.dumps(run(), separators=(',', ':')))
