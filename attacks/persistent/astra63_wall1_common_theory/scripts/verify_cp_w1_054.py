"""Finite group bounds, tensor central products, and a sextic with two closures."""
from itertools import product
from math import comb
from subprocess import run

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


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def neg(A):
    return tuple(tuple((-a) % 3 for a in row) for row in A)


def mm(A, B):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) % 3 for col in zip(*B))
                 for row in A)


def tensor(A, B):
    return tuple(tuple(a*b % 3 for a in x for b in y) for x in A for y in B)


def mrank(rows):
    basis = {}
    for row in rows:
        for j in sorted(basis):
            row = [(a-row[j]*b) % 3 for a, b in zip(row, basis[j])]
        if any(row):
            j = next(h for h, x in enumerate(row) if x)
            basis[j] = [x*pow(row[j], -1, 3) % 3 for x in row]
    return len(basis)


I = eye(2)
J = ((0, 1), (2, 0))
K = ((1, 1), (1, 2))
check(mm(J, J) == neg(I) == mm(K, K))
check(mm(J, K) == neg(mm(K, J)))
reps = [I, J, K, mm(J, K)]
Q8 = set(reps + [neg(u) for u in reps])
G = [((a, b), (c, d)) for a, b, c, d in product(range(3), repeat=4) if (a*d-b*c) % 3]
check(len(G) == 48)
check(all(mm(a, b) in Q8 for a, b in product(Q8, repeat=2)))
check([g for g in G if all(mm(g, x) == mm(x, g) for x in Q8)] == [I, neg(I)])
for g in G:
    check({mm(g, a) for a in Q8} == {mm(a, g) for a in Q8})
kernel = [g for g in G if all(mm(g, a) in (mm(a, g), neg(mm(a, g))) for a in reps)]
check(set(kernel) == Q8)
kill(len(kernel) == 2)
for h in (1, 2, 3):
    R = [eye(1)]
    for _ in range(h):
        R = [tensor(a, b) for a in R for b in reps]
    n = 2**h
    check(len(set(R)) == n*n)
    check(mrank([[v for row in a for v in row] for a in R]) == n*n)
    kill(len(R) <= n)
    chars = set()
    for a in R:
        chi = []
        for b in R:
            x, y = mm(a, b), mm(b, a)
            check(x == y or x == neg(y))
            chi.append(int(x == y))
        chars.add(tuple(chi))
    check(len(chars) == n*n)

for a in range(1, 1025):
    check(12*(a-1)+a <= 13*a-4)
    # 2^k <= a < 2^(k+1). Verify the squared-log bound on the dyadic lower endpoint.
    k = a.bit_length()-1
    check(4*k*k <= 9*(2**k-1))
    for m in (2, 3, 5, 8, 19):
        check(m*(13*a-4)+4*(m-1) == 13*a*m-4)
        kill(m*(13*a-4)+4*m <= 13*a*m-4)
for v in range(2, 30):
    for p in (2, 3, 5, 7):
        q = p**v
        check(q*p**(13*v-4) <= q**14)
        check(q**14*q**14 == q*q**27)

# A cubic step over the real quadratic field with phi^2-phi-1=0.
check((3*3-3-1) % 5 == 0 and all((x**3-x-3) % 5 for x in range(5)))
check((-23)**2+(-23)*(-27)-(-27)**2 == 421)
check(all(421 % k for k in range(2, 21)))
out = run(["gp", "-q", "-f", "-s", "64000000"], input="""
P=(x^3-x)^2-(x^3-x)-1; Q=x^4+73*x^2+421; L=polcompositum(P,Q);
print(poldegree(P)," ",nfdisc(P)," ",poldegree(nfsplitting(P)));
for(i=1,#L,print(poldegree(L[i])," ",abs(nfdisc(L[i]))));
""", text=True, capture_output=True, check=True)
check(not out.stderr.strip())
rows = [tuple(map(int, row.split())) for row in out.stdout.splitlines()]
check(rows[0] == (6, 5**3*421, 72))
check(sorted(rows[1:]) == [(12, 5**6*421**3), (12, 5**6*421**5)])
kill(rows[0][2] == 12)
kill(rows[1][1] == rows[2][1])
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
