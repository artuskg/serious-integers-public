"""Separate rank factorizations of finite-field arrays and the interpolated price."""

from itertools import product
from random import Random
from fractions import Fraction as F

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


def factor(A,p):
    W = [row[:] for row in A]
    n,m = len(A), len(A[0])
    r,piv = 0,[]
    for j in range(m):
        q = next((i for i in range(r,n) if W[i][j]),None)
        if q is None:
            continue
        W[r],W[q] = W[q],W[r]
        W[r] = [a*pow(W[r][j],-1,p)%p for a in W[r]]
        for i in range(n):
            if i != r:
                W[i] = [(a-W[i][j]*b)%p for a,b in zip(W[i],W[r])]
        piv.append(j)
        r += 1
    return [[row[j] for j in piv] for row in A], W[:r]


def verify(A,p):
    C,B = factor(A,p)
    r = len(B)
    lift = [[sum(C[i][k]*B[k][j] for k in range(r))
             for j in range(len(A[0]))] for i in range(len(A))]
    for i,j in product(range(len(A)),range(len(A[0]))):
        check(lift[i][j]%p == A[i][j])
    if r:
        col = next(j for j,a in enumerate(B[-1]) if a)
        row = next(i for i,c in enumerate(C) if c[-1])
        kill((lift[row][col]-C[row][-1]*B[-1][col])%p == A[row][col])
    return r


rng = Random(151)
count = 0
for p in (2,3,5,7,11):
    for x,y,b,d in product((2,3),(2,4),(1,2,5),(2,3,6)):
        ir = list(product(range(b),range(x)))
        jr = list(product(range(d),range(y)))
        for rank in (1,3):
            C = [[rng.randrange(p) for k in range(rank)] for i in ir]
            B = [[rng.randrange(p) for j in jr] for k in range(rank)]
            H = [[sum(C[i][k]*B[k][j] for k in range(rank))%p
                  for j in range(d*y)] for i in range(b*x)]
            V = [[H[i*x+u][j*y+v] for u,v in product(range(x),range(y))]
                 for i,j in product(range(b),range(d))]
            check(verify(H,p)<=rank)
            check(verify(V,p)<=min(x*y,b*d))
            count += 1
print("arrays",count)
# Distinct canonical reduction and lifted factorization already in two dimensions.
A = [[1,2],[2,1]]
check(verify(A,3)==1)
kill(A[0][0]*A[1][1] == A[1][0]*A[0][1])
# Exact units in log base 2. Baseline is constant across placements.
for beta,z,m,r,t in product(range(1,8),[F(1,3),F(1,2),F(3,4)],range(3),range(6),range(1,8)):
    H = 2*(beta-m)
    V = 2*beta + t*r/z
    price = (1-z)*H + z*V - 2*beta
    check(price == -2*(1-z)*m+t*r)
    if r:
        kill(price == -2*(1-z)*m+z*t*r)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
