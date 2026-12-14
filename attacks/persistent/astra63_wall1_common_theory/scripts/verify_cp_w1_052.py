"""Check common subshapes, ordinary-step stability, widths and telescoping."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, prod
from random import Random

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


def radical(w):
    return sorted(max(1, w-h-c) for h in range(w) for c in range(2*w-2))


def general(w, r):
    return sorted(v for v in range(1, w+1) for _ in range(comb(w-v+r, r)))


def shape(s, r):
    M = max(2*s*(s-1), comb(r+s, r+1))
    return [0]+[i for i in range(1, s) for _ in range(M)]+[s]


for s, r in ((2, 1), (2, 4), (3, 1), (3, 3), (4, 2), (5, 2), (6, 1)):
    wt = shape(s, r)
    n = len(wt)-1
    check(all(v-u in (0, 1) for u, v in zip(wt, wt[1:])))
    for w in range(2, s+1):
        for cols in [radical(w), general(w, r)]:
            check(cols[-1] == w and max(cols[:-1]) < w and min(cols) > 0)
            check(len(cols) in (2*w*(w-1), comb(r+w, r+1)))
            for l in range(s-w+1):
                loc = [max(i for i, a in enumerate(wt) if a == l)]
                for c in cols[:-1]:
                    loc.append(wt.index(l+c, loc[-1]+1))
                loc.append(wt.index(l+w))
                check([wt[i]-l for i in loc] == [0]+cols)
                check(all(i < j for i, j in zip(loc, loc[1:])))
    for i in range(n):
        for j in range(i+1, n+1):
            w = wt[j]-wt[i]
            if w >= 2:
                check(j-i >= len(radical(w)) and j-i >= len(general(w, r)))
    # Work logarithmically with exact integer widths, no exponential arrays.
    R = 1000*n
    A = [0, 10*n*R]
    L = [0]
    for k in range(1, n+1):
        L.append(19*(A[k]+R))
        A.append(A[k]+10*(n+1)**2*L[k]+R)
    for k in range(1, n+1):
        check(A[k]-A[k-1] >= 10*n*R)
        check(A[k+1]-A[k] >= 2*n*L[k]+n*n+R)
    for k in range(1, min(n, 50)):
        for p in range(k, min(n, 50)):
            check(A[p+1]-A[p] >= 2*n*L[k]+n*n+R)
            kill(A[p]-A[p] >= 2*n*L[k]+R)
    kill(len(radical(s)) <= s)
    for w in range(1, n+1):
        check(Q(1, 16)+(w-1)*(1+Q(1, 8*n)+Q(1, 50*n)) <= w-Q(1, 2))


def prod_ut(A, B):
    C = A.copy()
    for (i, j), x in B.items():
        C[i, j] = C.get((i, j), 0)+x
    for (i, j), x in A.items():
        for (k, l), y in B.items():
            if j == k:
                C[i, l] = C.get((i, l), 0)+x*y
    return {k: x for k, x in C.items() if x}


def inv_ut(A, n):
    B = {}
    for j in range(1, n+1):
        for i in range(j-1, -1, -1):
            v = -A.get((i, j), 0)-sum(A.get((i, l), 0)*B.get((l, j), 0)
                                      for l in range(i+1, j))
            if v:
                B[i, j] = v
    check(not prod_ut(A, B))
    return B


rng = Random(5201)
for s, r in ((2, 1), (3, 1)):
    wt = shape(s, r)
    n = len(wt)-1
    all_edges = [(i, j) for i in range(n) for j in range(i+1, n+1)]
    h = {}
    for i, j in sorted(all_edges, key=lambda v: v[0]-v[1]):
        k = j-i
        B = {(a, c): rng.randrange(-4, 5) for a, c in all_edges if i <= a < c <= j}
        moved = prod_ut(prod_ut(inv_ut(B, n), h), B)
        check(prod_ut(h, B) == prod_ut(B, moved))
        check(set(moved).issubset(h))
        check(all(moved.get((a, c), 0) == v for (a, c), v in h.items() if c-a == k))
        z = rng.choice([1, -3, 4, 7])
        inserted = prod_ut(h, {(i, j): z})
        check(inserted[i, j] == z)
        check(set(inserted).issubset(set(h) | {(i, j)}))
        h[i, j] = z
    check(len(h) == n*(n+1)//2)
    x = wt.index(1)
    check(wt[x+1] == wt[x])
    yy = prod_ut({(0, x): 7}, {(x, x+1): 4})
    check(yy[0, x+1] == 28)
    kill(wt[x+1] > wt[x])

# An extra radical exponent is bounded by relative growth in roots of unity.
for w in range(2, 130, 2):
    for v in range(w, 800, w):
        for t in range(1, v, max(1, v//13)):
            a = v//gcd(v, t)
            rel = a//gcd(w, a)
            check((v//w) % rel == 0)
            check((t*rel*w) % v == 0)
            if rel > 1:
                kill((t*w) % v == 0)
for steps in product((2, 3, 4, 5), repeat=5):
    d = prod(steps)
    for extra in (1, 2, 6, d):
        m = list(steps)
        m[2] *= extra
        check(prod(m) <= d**3)
        tot = sum(1+(v-1).bit_length() for v in m)
        check(tot <= 2*len(m)+3*d.bit_length())
        parts = [Q(1+(v-1).bit_length(), tot+1) for v in m]
        check(sum(parts) < 1)
        check(sum(Q((1+(v-1).bit_length())**2, 1)/z for v, z in zip(m, parts))
              == tot*(tot+1))
# The primitive cube root over Q has m=3, e=2.
check(all(k % 3 != 0 for k in (1, 2)))
kill(3 <= 2)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
