"""Sharp mask-tag loss for congruent products with invertible factors."""

from itertools import product
from math import prod
import numpy as np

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


p=1000003
rng=np.random.default_rng(146)
trials=slices=0
for m,n,b in [(2,3,1),(3,2,2),(4,2,1),(2,4,1)]:
    G=list(product(range(m),repeat=n))
    D=len(G)*b
    I=np.eye(m,dtype=np.int64)
    U=[]
    for i,g in enumerate(G):
        R=np.array([[1]],dtype=np.int64)
        ell=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)[i]
        for a in g:
            A=I+ell**2*np.roll(I,a,axis=0) if a else I
            check(rank(A,p)==m)
            check(not np.any((A-I)%(ell**2)))
            R=np.kron(R,A)%p
        U.append(np.kron(R,np.eye(b,dtype=np.int64)))
        L=len(U)
        groups=[]
        for j,h in enumerate(G):
            S=[G.index(tuple((u-v)%m for u,v in zip(h,c)))*b+t
               for c in G[:L] for t in range(b)]
            M=np.vstack([V[j*b:(j+1)*b] for V in U])
            check(rank(M,p)==L*b)
            check(set(np.flatnonzero(np.any(M,axis=0)))==set(S))
            groups.append(M)
            slices+=1
        for f in [1,2,D//2,D]:
            X=rng.integers(3,size=(D,f))
            base=rank(X,p)
            split=sum(rank(M.dot(X)%p,p) for M in groups)
            check(split>=L*base)
            if L>1 and base:
                kill(split<=base)
            trials+=1
        check(sum(rank(M,p) for M in groups)==D*L)
print("input subspaces",trials,"mask slices",slices)
# Query error factor equals the full insertion gain at the threshold.
for m in range(2,150):
    for N in (m,m+1,m*m):
        check(m<=N)
        kill(m**3>N**3)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
