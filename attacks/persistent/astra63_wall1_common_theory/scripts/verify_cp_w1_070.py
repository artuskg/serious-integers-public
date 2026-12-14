"""Diagonal digit scaling, integral conjugation and additive scale margins."""
from itertools import combinations
from math import comb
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



def chain_quotients(z, M, k):
    digits = []
    for _ in range(k-1):
        q = (z+M//2)//M
        digits.append(z-M*q)
        z = q
    return digits+[z]


def diffs(u, v):
    return {e: u.get(e, 0)-v.get(e, 0) for e in set(u) | set(v)}


def random_box(widths):
    out = {}
    for p, x in widths.items():
        v = rng.getrandbits(x)
        out[p] = v if rng.randrange(2) else -v
    return out


def within(delta, widths, margin):
    return all(x == 0 or (e in widths and abs(x) <= 1 << (widths[e]-margin))
               for e, x in delta.items())


def mask(k, r, j):
    return max(0, j-(k-r))


def scaled(B, M, k, r, a):
    return {(i, j): x*M**(mask(k, r, j-a)-mask(k, r, i-a))
            for (i, j), x in B.items()}


rng = Random(700189)
for n in list(range(1, 22))+[32, 64]:
    visits = 0
    for k in range(1, n+1):
        c = 16*(n+1)*4**(k-1)
        visits += k*(n-k+1)
        for p in range(k, n):
            check(3*16*(n+1)*4**(p-1)-2*(c+2*n+3) >= 2*n+2)
        check(4*16*(n+1)*4**(n-1)-(c+2*n+3) >= 2*n+2)
        for r in range(k):
            v = [mask(k, r, j) for j in range(k+1)]
            check(v[0] == v[1] == 0 and v[-1] == r)
            check(all(y-x in (0, 1) for x, y in zip(v, v[1:])))
            check(all(v[j] <= j-1 for j in range(1, k+1)))
            for i in range(k):
                for j in range(i+1, k+1):
                    check(v[j]-v[i] <= j-i-int(i == 0))
        # A top entry times a full extra base would exceed the old box.
        if k >= 2:
            Lextra = 4*16*(n+1)*4**(n-1)
            Rbig = 3*Lextra
            kill((Rbig+c+2)+Rbig <= Rbig+Lextra)
    check(visits == comb(n+2, 3) <= n**3)

# Project the actual polynomial after a left translate. Projection of the
# translated curve need not be translation of the projected curve.
for n in range(2, 9):
    edges = [(i, j) for i in range(n) for j in range(i+1, n+1)]
    X = {e: rng.randrange(1, 8) for e in edges}
    for D in range(1, 7):
        coeff = {e: [rng.randrange(1, 12) for _ in range(D+1)] for e in edges}
        values = []
        for t in range(2*D+3):
            A = {e: sum(c*t**j for j, c in enumerate(row)) for e, row in coeff.items()}
            B = prod_ut(X, A)
            values.append(B[0, n])
            kill(B[0, n] == X[0, n]+A[0, n])
            z = 10**50+3
            check(prod_ut(B, {(0, n): z})[0, n] == B[0, n]+z)
        for _ in range(D):
            values = [v-u for u, v in zip(values, values[1:])]
        check(len(set(values)) == 1 and values[0] > 0)
# These tests use powers of two as radii and log units. Exact matrix
# arithmetic runs on a smaller family than the symbolic margin tests.
for n in range(2, 6):
    edges = [(i, j) for i in range(n) for j in range(i+1, n+1)]
    c = [0]+[16*(n+1)*4**(k-1) for k in range(1, n+1)]
    W = 2
    for R in (3, 13, 101, 257):
        M = 2**R
        L = R+4*c[n]*W
        old = {e: (e[1]-e[0])*L for e in edges}
        U = random_box(old)
        h, widths = {}, {}
        for a, t in sorted(edges, key=lambda e: e[0]-e[1]):
            k = t-a
            A = k*R+c[k]*W
            J = R+(c[k]+2)*W
            z = rng.randrange(1 << (A-1), 1 << A)*rng.choice((-1, 1))
            for x in (z, -z, 0, 1 << A, -(1 << A)):
                digits = chain_quotients(x, M, k)
                check(len(digits) == k and max(map(abs, digits)) <= 2**J)
                check(sum(v*M**r for r, v in enumerate(digits)) == x)
                if x:
                    kill(sum(v*M**r for r, v in enumerate(digits[:-1])) == x)
            digits = chain_quotients(z, M, k)
            moves = {}
            for r in range(k):
                subset = [a]+[j for j in range(a+1, t) if rng.randrange(2)]+[t]
                small = {(i, j): (subset.index(j)-subset.index(i))*W+(J if i == a else 0)
                         for i, j in combinations(subset, 2)}
                P, Q = random_box(small), random_box(small)
                B = scaled(P, M, k, r, a)
                inv = inv_ut(B, n)
                check(prod_ut(B, scaled(Q, M, k, r, a))
                      == scaled(prod_ut(P, Q), M, k, r, a))
                check(inv == scaled(inv_ut(P, n), M, k, r, a))
                for X in (inv, B):
                    check(all(abs(x) <= 2**((j-i)*R+(c[k]+2*n+3)*W)
                              for (i, j), x in X.items()))
                moved = prod_ut(prod_ut(inv, h), B)
                U1 = prod_ut(U, B)
                check(within(diffs(moved, h), widths, W))
                check(within(diffs(U1, U), old, W))
                check(prod_ut(U1, moved) == prod_ut(prod_ut(U, h), B))
                check(prod_ut(moves, B) == prod_ut(B, moves))
                digit = scaled({(a, t): digits[r]}, M, k, r, a)
                moves = prod_ut(moves, digit)
            check(moves == {(a, t): z})
            after = prod_ut(h, moves)
            widths[a, t] = A
            h[a, t] = z
            check(within(diffs(after, h), widths, W))
        Y = random_box({(i, j): (j-i)*R for i, j in edges})
        check(within(diffs(prod_ut(h, Y), h), widths, W))
        bad = {(0, 1): 1}
        bump = {(1, 2): 1}
        bad_after = prod_ut(prod_ut(inv_ut(bump, n), bad), bump)
        check(bad_after[0, 2] == 1)
        kill(set(bad_after) <= set(bad))
        kill(prod_ut(bad, bump) == prod_ut(bump, bad))

# Gaussian digit rounding in both coordinates, including negative half-ties.
for k in range(1, 10):
    for M in (3, 4, 11, 128, 10**32+1):
        for x in (0, M**k, -(M**k), 53*M**k+1):
            for y in (1, -M**k+M//2, M//2, 8*M**k):
                d = list(zip(chain_quotients(x, M, k), chain_quotients(y, M, k)))
                check(all(4*(u*u+v*v) <= 2*M*M for u, v in d[:-1]))
                check(tuple(sum(z*M**j for j, z in enumerate(a)) for a in zip(*d))
                      == (x, y))
                check(d[-1][0]**2+d[-1][1]**2 <= (56*M)**2)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill((p**4) % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
