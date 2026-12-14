"""Rectangular blow-ups, profile recovery and exceptional characteristics."""

from itertools import product
import numpy as np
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


def rank(F,p):
    a = F%p
    r = 0
    for i in range(F.shape[1]):
        u = np.flatnonzero(a[r:,i])
        if not len(u):
            continue
        j = int(u[0])+r
        a[[r,j]] = a[[j,r]]
        a[r,i:] = (a[r,i:]*pow(int(a[r,i]),-1,p))%p
        w = np.flatnonzero(a[r+1:,i])+r+1
        if len(w):
            a[w,i:] = (a[w,i:]-a[w,i,None]*a[r,i:])%p
        r += 1
    return r


def profile(B,j,k):
    # Integer pencil spanned by the individual matrix units of a graph.
    # A maximizing deficient subspace may be taken coordinatewise:
    # the neighbour set depends only on the set of active coordinates.
    n=len(B[0])
    return min(k*(n-sum(S))+j*sum(any(b and h for b,h in zip(row,S)) for row in B)
               for S in product([0,1],repeat=n))


def maxmatch(B):
    pairs={}
    def visit(i,seen):
        for j,b in enumerate(B[i]):
            if b and j not in seen:
                seen.add(j)
                if j not in pairs or visit(pairs[j],seen):
                    pairs[j]=i
                    return True
        return False
    return sum(visit(i,set()) for i in range(len(B)))


rng=np.random.default_rng(143)
trials=0
for m,n in [(2,3),(3,3),(3,4),(4,3)]:
    for _ in range(50):
        B=rng.integers(2,size=(m,n)).tolist()
        for j in range(1,n+1):
            for k in range(1,m+1):
                expected=profile(B,j,k)
                C=np.kron(np.array(B),np.ones((j,k),dtype=np.int64))
                check(maxmatch(C.tolist())==expected)
                W=C*rng.integers(1009,size=C.shape)
                check(rank(W,1009)<=expected)
                U=n*n+1
                for loss in (0,n*n//4):
                    check((max(0,U*expected-loss)+U-1)//U==expected)
                trials+=1
print("graph profiles",trials)
# Skew pencil has no scalar full rank and admits full 2x2 blow-up.
x,y,z=sp.symbols("x y z")
A=sp.Matrix([[0,x,y],[-x,0,z],[-y,-z,0]])
check(A.det()==0 and A.rank()==2)
blocks=[np.eye(2,dtype=np.int64),np.array([[1,0],[0,0]]),np.array([[0,1],[1,0]])]
B=sum(np.kron(np.array(A.diff(t)).astype(np.int64),u)
      for t,u in zip([x,y,z],blocks))
for p in (2,3,5,7,11,13,17,19):
    check(rank(B,p)==6)
    kill(2*2==rank(B,p))
# A bad prime can collapse every matrix coefficient.
for p in (2,3,5,7,11):
    kill(rank(p*B,p)==6)
    check(rank(p*B,101)==6)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
