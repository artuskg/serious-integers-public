"""Modular Witt derivations, coefficient determinants, and telescoping multiplier degrees."""

from itertools import product
from math import comb, factorial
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


def derive(F,p):
    G = {}
    for (i,j),c in F.items():
        if i:
            G[i-1,j]=(G.get((i-1,j),0)+i*c)%p
        if j:
            G[i+p-1,j-1]=(G.get((i+p-1,j-1),0)-j*c)%p
    return {k:v for k,v in G.items() if v}


def polynomial_add(A,B,p,c):
    R=A.copy()
    for i,x in B.items():
        R[i]=(R.get(i,0)+c*x)%p
    return {i:x for i,x in R.items() if x}


def polynomial_mul(A,B,p):
    R={}
    for i,x in A.items():
        for j,y in B.items():
            R[i+j]=(R.get(i+j,0)+x*y)%p
    return {i:x for i,x in R.items() if x}


def det(M,p):
    if not M:
        return {0:1}
    R={}
    for j,x in enumerate(M[0]):
        if x:
            minors=[r[:j]+r[j+1:] for r in M[1:]]
            R=polynomial_add(R,polynomial_mul(x,det(minors,p),p),p,(-1)**j)
    return R


rng=Random(163)
cases = 0
for p in (3,5,7,11,13):
    for d in range(1,min(5,p-1)+1):
        a=d+rng.randrange(1,4)
        for _ in range(12):
            T={(0,d):1}
            for v in range(6):
                j=rng.randrange(d+1)
                i=rng.randrange((a-j)*p+1)
                T[i,j]=rng.randrange(1,p)
            W=[]
            G=T
            for k in range(p):
                if k<=d:
                    W.append([{i:c for (i,j),c in G.items() if j==l} for l in range(d+1)])
                G=derive(G,p)
            R={(i,j-1):c*j%p for (i,j),c in T.items() if j and (c*j)%p}
            check(G==R)
            kill(G=={})
            Z=det(W,p)
            check(bool(Z))
            check(max(Z)<=((d+1)*a-comb(d+1,2))*p-comb(d+1,2))
            # Cofactors express the determinant times 1 in the column span.
            coeff=[det([row[1:] for l,row in enumerate(W) if l!=k],p) for k in range(d+1)]
            for col in range(d+1):
                out={}
                for k,v in enumerate(coeff):
                    if v:
                        check(max(v)<=(comb(a+1,2)-a)*p)
                    out=polynomial_add(out,polynomial_mul(W[k][col],v,p),p,(-1)**k)
                check(out==(Z if col==0 else {}))
            cases+=1
print("determinants",cases)
# Normalized budgets at all d, including a missing top slot.
budget=0
for a in range(1,201):
    b=comb(a+1,2)
    for d in range(a+1):
        z=(d+1)*a-comb(d+1,2)
        check(z<=b)
        check(d*a-comb(d+1,2)<=b-a)
        if d==a:
            kill(z<b)
        budget+=1
print("degree budgets",budget)
# For an exact last-degree bound p need not be small relative to d.
# D of Y^p vanishes: the determinant argument cannot drop p>d.
for p in [2,3,5,7,11]:
    check(derive({(0,p):1},p)=={})
    kill(bool(derive({(0,p):1},p)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
