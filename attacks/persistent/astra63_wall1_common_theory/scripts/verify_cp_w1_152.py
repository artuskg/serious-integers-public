"""Check the geometric charges by rational square-root enclosures and the copy maps integrally."""

from fractions import Fraction as F
from math import isqrt
from itertools import product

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


def delta(x,t):
    # t^2/(sqrt(x^2+t^2)+x) avoids precision loss.
    s = 10**20
    a = (x*x+t*t)*s*s
    m = isqrt(a.numerator//a.denominator)
    return t*t/(x+F(m+1,s)),t*t/(x+F(m,s))


geom = 0
for c,j in product([F(1),F(27,25),F(3,2),F(2),F(7),F(100),F(10**6)],range(0,97)):
    h = F(1,100)
    t = F(1,2**j)
    A,B = delta(1+h,t)
    C,D = delta(2*c,t)
    E,F1 = delta(1+2*h,t)
    G,H = delta(1+2*h,2*t)
    I,J = delta(2*c,2*t)
    lo,hi = (A+C)/2,(B+D)/2
    check(t*t/6<=lo and hi<=t*t/2)
    check(B+c*D<=5*lo)
    check(B-E<=lo/10)
    check((H+J)/2<=4*lo)
    check(G+I>2*hi)
    kill((G+I)/2<=hi)
    geom+=1
print("width enclosures",geom)
assign = words = 0
for m in range(1,25):
    for x,i in product(range(1,m+1),repeat=2):
        out = []
        for j in range(1,2*m+1):
            y,u = j-i,j-x
            if 1<=y<=m and 1<=u<=m:
                val = x*x+2*x*i+y*y-2*x*j
                check(val==(x-y)**2 and val>=0)
                if val == 0:
                    out.append((y,u))
                else:
                    kill(u==i)
                assign+=1
        check(out==[(x,i)])
for m in range(2,40):
    seen = set()
    for j in range(m):
        def ins(k):
            return k + (k>=j)
        for k in range(m-1):
            check(ins(k)!=j and 0<=ins(k)<m)
            seen.add((j,ins(k)))
        seen.add((j,j))
    check(len(seen)==m*m)
    kill(len(seen)==m*(m-1))
    words+=m*m
print("copy assignments",assign,"position pairs",words)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
