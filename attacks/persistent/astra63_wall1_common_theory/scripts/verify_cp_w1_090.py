"""Frey image tests, including all lifts of a transvection and all ordinary reductions."""
from itertools import product
from math import gcd, comb
from sympy import factorint, primerange, Poly, symbols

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


x = symbols("x")
F = x**4+x**3+x*x+x+1
W = {pow(k, 5, 25) for k in range(1, 25) if k % 5}
check(W == {1, 7, 18, 24})
for p in primerange(2, 500):
    if p == 5:
        continue
    inert = p % 5 in (2, 3)
    check(Poly(F, x, modulus=p).is_irreducible == inert)
    for i in range(1, 5):
        if inert and pow(p, 4, 25) != 1:
            kill(pow(p, i, 25) in W)
check(Poly(F, x, modulus=2).is_irreducible)
kill(Poly(F, x, modulus=31).is_irreducible)
check(1+31 == 2**5)

# Sieve the valuations of each label separately. The product rule
# is used only on primitive triples where the supports are disjoint.
n = 1200
f = [dict()]+[factorint(r) for r in range(1, n+1)]
S = [{p for p, e in row.items() if e % 5} for row in f]
count = wild_only = 0
for c in range(2, n+1):
    for a in range(1, c//2+1):
        b = c-a
        if gcd(a, b) != 1:
            continue
        T = S[a] | S[b] | S[c]
        if a == b:
            check(T == {2})
            continue
        count += 1
        check(bool(T-{2}))
        if len(T) == 1:
            p, = T
            kill(p % 5 in (2, 3) and pow(p, 4, 25) != 1)
        if T-{2} == {5}:
            wild_only += 1
        L = a*a+a*b+b*b
        check(gcd(L, a*b*c) == 1)
        for p in T-{2}:
            e = f[a].get(p, 0)+f[b].get(p, 0)+f[c].get(p, 0)
            check((2*e) % 5 > 0)
            kill((256*L**3) % p == 0)
check(wild_only > 0)
print(f"{count} unordered nontrivial primitive sums, {wild_only} with only five among odd witnesses")


def mul(u, v, m):
    a, b, c, d = u
    w, x, y, z = v
    return ((a*w+b*y) % m, (a*x+b*z) % m, (c*w+d*y) % m, (c*x+d*z) % m)


def mpow(u, n, m):
    r = (1, 0, 0, 1)
    while n > 0:
        if n % 2:
            r = mul(r, u, m)
        u = mul(u, u, m)
        n //= 2
    return r


def lift(k, v):
    a, b, c, d = v
    return (1+k*a, k*b, k*c, 1+k*d)


def det(v):
    a, b, c, d = v
    return a*d-b*c


I = (1, 0, 0, 1)
U = (1, 1, 0, 1)
E = (0, 1, 0, 0)
allm = list(product(range(5), repeat=4))
GL = {v for v in allm if det(v) % 5}
SL = {v for v in GL if det(v) % 5 == 1}
check(len(SL) == 120 and len(GL) == 480)
for v in allm:
    A = tuple(a+5*b for a, b in zip(U, v))
    check(mpow(A, 5, 25) == (1, 5, 0, 1))
    kill(mpow(A, 5, 25) == I)
    for j in range(1, 8):
        check(mpow(lift(5**j, v), 5, 5**(j+2)) == lift(5**(j+1), v))
for i, j in product(range(1, 5), repeat=2):
    gen = [(1, i, 0, 1), (1, 0, j, 1)]
    T = {I}
    while True:
        R = T | {mul(x, z, 5) for x in T for z in gen}
        if R == T:
            break
        T = R
    check(T == SL)
B = [E, (0, 0, 4, 0), (4, 1, 4, 1)]
for g, z in zip([I, (0, 1, 4, 0), (1, 0, 1, 1)], B):
    a, b, c, d = g
    check(mul(mul(g, E, 5), (d, -b, -c, a), 5) == z)
span = {tuple(sum(c*v[k] for c, v in zip(w, B)) % 5 for k in range(4))
        for w in product(range(5), repeat=3)}
check(span == {v for v in allm if (v[0]+v[3]) % 5 == 0})
kill(len(span) == 625)
J = (2, 0, 0, 3)
normal = {g for g in GL if mul(g, J, 5) in
          (mul(J, g, 5), mul((3, 0, 0, 2), g, 5))}
check(len(normal) == 32)
kill(normal == GL)
# The analogous lifting power can fail at residue characteristic three.
A = (1, 1, -3, -2)
check(det(A) == 1 and mpow(A, 3, 9) == I)
kill(mpow(A, 3, 9) == (1, 3, 0, 1))
for k in range(1, 6):
    m = 5**(k-1)
    check(all(sum(comb(i*m, j) for i in range(5)) % 5 == 0
              for j in range(4*m)))
    check(sum(comb(i*m, 0) for i in range(5)) % 25 == 5)
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
