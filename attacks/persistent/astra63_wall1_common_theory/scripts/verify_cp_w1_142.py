"""Shared subspaces and individual error tails, with direct row-space counts."""

from math import comb
from itertools import product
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


def count(n,w,r,k):
    return sum(comb(n,j)*r**j*(w-r)**(n-j) for j in range(max(0,k),n+1))


def bound(n,w,c,r,k,N):
    return sum(comb(n,u)*c**u*min((w-c)**(n-u),N*count(n-u,w-c,r,k-u))
               for u in range(n+1))


def row_space(n,w,c,r,k,labels):
    return sum(any(sum(i<c or i in label for i in x)>=k for label in labels)
               for x in product(range(w),repeat=n))


cases=tight=0
for n,w,c,r,N in [(4,5,1,1,3),(4,7,2,2,2),(5,5,0,1,4),(5,4,1,1,1)]:
    labels=[set(range(c+h*r,c+(h+1)*r)) for h in range(N)]
    for k in range(1,n+1):
        b=bound(n,w,c,r,k,N)
        a=row_space(n,w,c,r,k,labels)
        check(a<=b)
        check(b<=min(w**n,N*count(n,w,c+r,k)))
        tight+=a==b
        cases+=1
        if N>1:
            kill(a<=count(n,w,c+r,k))
print("coordinate tests",cases,"tight bounds",tight)
rng=np.random.default_rng(142)
p=101
stacks=0
for n,w,c,r,N in [(3,4,1,1,3),(4,3,1,1,2),(3,5,2,1,2)]:
    for k in range(1,n+1):
        shared=[rng.integers(p,size=(c,w)) for j in range(n)]
        blocks=[]
        for i in range(N):
            B=[rng.integers(p,size=(w,w)) for j in range(n)]
            Delta=[]
            for j in range(n):
                e=rng.integers(p,size=(w,c)).dot(shared[j])
                f=rng.integers(p,size=(w,r)).dot(rng.integers(p,size=(r,w)))
                Delta.append((e+f)%p)
            M=np.zeros((w**n,w**n),dtype=np.int64)
            for I in product((0,1),repeat=n):
                if sum(I)<k:
                    continue
                T=np.array([[1]])
                for j,e in enumerate(I):
                    T=np.kron(T,Delta[j] if e else B[j])%p
                M=(M+T)%p
            blocks.append(M)
        actual=rank(np.vstack(blocks),p)
        check(0<actual<=bound(n,w,c,r,k,N))
        if k>=2:
            kill(actual<=bound(n,w,0,0,k,N))
        stacks+=1
print("dense stacks",stacks)
# Partial alternating sums when the input and output sections are expanded.
for n in range(1,16):
    for k in range(1,n+1):
        for h in range(n+1):
            m=max(k-h,0)
            s=sum((-1)**j*comb(n-h,j) for j in range(m,n-h+1))
            expected=1 if h==n else ((-1)**m*comb(n-h-1,m-1) if m else 0)
            check(s==expected)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
