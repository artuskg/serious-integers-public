"""Common box assembly, uniform occurrences and the projected rank split."""
from itertools import product
from math import comb, prod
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


def invertible(D):
    while True:
        t=rng.integers(p,size=(D,D))
        if rank(t,p)==D:
            return t


def sections(D,b,v):
    m=rng.integers(p,size=(D,v,b))
    m[:,:b]=np.eye(b,dtype=np.int64)
    return np.block([[(m[i] if i==j else np.zeros((v,b),dtype=np.int64))
                      for j in range(D)] for i in range(D)])


def ext(M,n):
    return np.kron(M,np.eye(n,dtype=np.int64))


def err(M,F,G):
    return (ext(M,v).dot(F)-G.dot(ext(M,b)))%p



def group(g,h):
    x,y,z=g
    X,Y,Z=h
    return (x[0]+X[0],x[1]+X[1]),(y[0]+Y[0],y[1]+Y[1]),z+Z+x[0]*Y[0]+x[1]*Y[1]


def flat(g):
    return (*g[0],*g[1],g[2])


def clipped(g,M):
    x,y,z=g
    return tuple(t%M for t in x),tuple(t%M for t in y),z%M


def grid(n):
    for a,b,c,d in product(range(-n,n+1),repeat=4):
        for j in range(-n*n,n*n+1):
            yield ((a,b),(c,d),j)


def masked(f,t):
    # The quadratic section f*(8XW(2-(2X^2+4)W)) at an integer node.
    a,b=t
    P=2*a*a+4
    return (8*f*b*(2-P*b-4*a*a*b),16*f*a*(1-P*b)),(a,b),8*f*a*b*(2-P*b)


def center(u):
    return (0,0),(0,0),u


rng=np.random.default_rng(178)
total=good=miss=0
for n0 in (1,2):
    box=list(grid(n0))
    universe=set(box)
    for f,t in product((-1,0,1),[(0,0),(0,1),(1,0),(1,1)]):
        A=masked(f,t)
        domain={}
        for g in box:
            z=group(g,A)
            if z in universe:
                domain[g]=z
                for ell in (2,3,7):
                    y=f+ell**2
                    left=clipped(z,ell**2)
                    right=group(clipped(g,ell**2),masked(y,t))
                    check(clipped(right,ell**2)==left)
                    check(group(center(y),right)==group(right,center(y)))
                    check(clipped(group(center(y),left),ell**2)==clipped(group(center(f),z),ell**2))
                    kill(clipped(group(center(y+1),left),ell**2)==clipped(group(center(f),z),ell**2))
                good+=1
            else:
                miss+=1
        check(len(set(domain.values()))==len(domain))
        tail=list(universe-set(domain.values()))
        for g in box:
            if g not in domain:
                domain[g]=tail.pop()
        check(len(domain)==len(box)==len(set(domain.values())))
        check(len({(group(center(-5),v)) for v in domain.values()})==len(box))
        total+=len(box)
check(total==good+miss and min(good,miss)>0)
print("matched and missed",good,miss)
trials=0
for p in (3,5,101):
    for D,b in product((6,8,12),(1,2,4)):
        v=b+2
        F=sections(D,b,v)
        G=F.copy()
        P=np.eye(D,dtype=np.int64)
        P[1,2]=1
        A=err(P,F,G)
        common=[]
        alt=[]
        for j in range(6):
            Y=sections(D,b,v)
            Q=invertible(D)
            E=ext(Q,v).dot(A)%p
            U=err(Q,G,Y)
            R=U.dot(ext(P,b))%p
            check(np.array_equal(err(Q.dot(P)%p,F,Y),(E+R)%p))
            check(rank(R,p)==rank(U,p))
            check(rank(E,p)==rank(A,p))
            common.append(E)
            B=np.eye(D,dtype=np.int64)
            B[j,(j+1)%D]=1
            alt.append(err(B,F,G))
            trials+=1
        check(rank(np.vstack(common),p)==rank(A,p))
        if p==101 and b==1:
            kill(rank(np.vstack(alt),p)<=1)
print("paired discrepancies",trials)
for r,s in product((1,2,3,7,20,100),(2,3,6,20)):
    v=r+1
    n=[1]+[comb(v+s-j-1,s-j) for j in range(1,s+1)]
    W=sum((b-a)*n[b]*n[a] for b in range(s+1) for a in range(b))
    check(sum(n)==1+comb(v+s-1,s-1))
    check(W>=v)
    check(W<=s*sum(n)**2)
    R=max(10**6,128*s*W,24*s)
    B=R**24+1
    check(B>=2*W*4096*s*R.bit_length())
    check(B>R**20)
    check(40*R**13<2**(1000+13*R.bit_length()))
    m0,m1,m2,nb,nR,mA=2,3,5,7,11,13
    D=m0*m1*m1*nb*m2*nb*nR*mA
    check(all(D%u==0 for u in [m0*m1,m1*nb,m2*nb*nR,m2*nb*nR*mA]))
    kill((D//nR)%(m2*nb*nR*mA)==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
