"""Exact order-statistic moments, conditional averaging and weighted grid lower sums."""

from fractions import Fraction as F
from math import comb, factorial, prod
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


moments=0
for m in range(1,47):
    h = [F(1)]+[F(0)]*10
    for j in range(1,m+1):
        for k in range(1,11):
            h[k]+=h[k-1]/j
    a=2*m+1
    for k in range(1,11):
        # Density or tail integration for the maximum of m independent exponentials.
        mx=sum((-1)**(j+1)*F(comb(m,j),j**k) for j in range(1,m+1))
        check(h[k]==mx)
        M=mx*factorial(k)
        Z=h[k]*factorial(k)*a**k/prod(range(a,a+k))
        check(Z<=M)
        if k>1:
            kill(Z==M)
        moments+=1
print("maximum moments",moments)


def parts(m,p,D,L):
    table={(0,0):1}
    cap=int(D*L)
    for j in range(1,m+1):
        out={}
        q=p**j
        for (u,v),count in table.items():
            for b in range((cap-u)//(j*q)+1):
                pair=(u+b*j*q,v+b*q)
                out[pair]=out.get(pair,0)+count
        table=out
    return table


grids=0
for m,p,A,nu in product((1,2,3),(2,3),(2,3,5),(F(3,4),F(7,8))):
    D=A*p**m
    H=sum(F(1,j) for j in range(1,m+1))
    L=(2*m+1)*nu/H
    N=L**(2*m)/factorial(2*m)*prod(F(D,j*p**j)**2 for j in range(1,m+1))
    tab=parts(m,p,D,L)
    count=dim=0
    for (u,x),c in tab.items():
        for (v,y),b in tab.items():
            if u+v<=D*L:
                count+=c*b
                dim+=c*b*max(2*D-x-y+1,0)
    check(count>=N)
    check(dim>=2*(1-nu)*D*N)
    kill(dim<=(1-nu)*D*N)
    grids+=1
print("grid and homogeneous counts",grids)
# Cell volume bound by exp(2m*delta/L) with exponent below 1/2.
for m in (1,2,3,7,10,50,100):
    H=sum(F(1,j) for j in range(1,m+1))
    A=(m+1)**6
    nu=F(3,4)
    L=(2*m+1)*nu/H
    d=F(m*(m+1),A)
    check(2*m*d/L<F(1,2))
    check((1+d/L)**(2*m)<2)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
