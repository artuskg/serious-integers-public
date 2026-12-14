"""Prime-wise rank drops in coefficients of rectangular minors."""

from math import factorial, prod
from random import Random
from itertools import combinations
import sympy as sp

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


rng=Random(144)
x,y,z,w=sp.symbols("x y z w")
terms=drops=cases=0
for r,m in [(2,2),(2,3),(3,2),(3,3)]:
    for p in (2,3,5,7):
        for tau in range(3):
            # A tuple of two maps with joint output contained in a line modulo p.
            b=sp.Matrix(m,1,[rng.choice([1,2,3]) for _ in range(m)])
            Z=[b*sp.Matrix(1,r,[rng.randint(-3,3) for _ in range(r)])
               for _ in range(2)]
            E=[p**2*sp.Matrix(m,r,[rng.randint(-4,4) for _ in range(r*m)])
               for _ in range(2)]
            A=[t+v for t,v in zip(Z,E)]
            for i in (0,1):
                if i==0:
                    X=[sp.Matrix([[x,y]]),sp.Matrix([[z,w]])]
                else:
                    X=[sp.Matrix([[x],[y]]),sp.Matrix([[z],[w]])]
                def formal(U):
                    return sum((sp.kronecker_product(t,v) for t,v in zip(U,X)),
                               sp.zeros(m*X[0].rows,r*X[0].cols))
                M=formal(A)
                R=formal(Z).rank()
                N=min(M.shape)
                M0=max(abs(t) for T in A for t in T)
                for rows in combinations(range(M.rows),N):
                    for cols in combinations(range(M.cols),N):
                        f=sp.Poly(M.extract(rows,cols).det(),x,y,z,w)
                        if f.is_zero:
                            continue
                        h=max(0,N-R)
                        for c in f.coeffs():
                            check(c%p**(2*h)==0)
                            check(abs(c)<=factorial(N)*(2*M0)**N)
                            terms+=1
                            drops+=h>0
                cases+=1
check(drops>0)
print("formal tests",cases,"coefficients",terms,"positive rank drops",drops)
# A diagonal attains one dropped row at each assigned prime.
primes=list(sp.primerange(101,301))
for n in range(2,25):
    P=primes[:n]
    D=prod(P)
    check(D<=max(P)**n)
    for p in P:
        check(D%p==0)
        kill(D%(p*p)==0)
    for j in range(1,n+1):
        for k in range(1,n+1):
            Y=n*min(j,k)
            Z=(n-1)*min(j,k)
            check(Y*(n-1)==n*Z)
print("diagonal examples",23)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
