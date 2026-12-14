"""Check the two discrepancy terms and the distinction between rank and a shared kernel."""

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


rng=np.random.default_rng(137)
trials=0
for p in (7,17,101):
    for D in range(3,12):
        for b in (1,2,4):
            v=b+2
            P=invertible(D)
            F=sections(D,b,v)
            # A sparse change retains an explicitly nontrivial common kernel.
            if b<4:
                P=np.eye(D,dtype=np.int64)
                P[0,1]=1
            G=F.copy()
            A=err(P,F,G)
            check(rank(A,p)<=(min(2,b) if b<4 else 2*D))
            common=[]
            for _ in range(7):
                Q=invertible(D)
                Z=sections(D,b,v)
                T=err(Q,G,Z)
                E=ext(Q,v).dot(A)%p
                R=T.dot(ext(P,b))%p
                Delta=err(Q.dot(P)%p,F,Z)
                check(np.array_equal(Delta,(E+R)%p))
                check(rank(R,p)==rank(T,p))
                check(rank(E,p)==rank(A,p))
                projection=np.eye(v,dtype=np.int64)[:b]
                check(not np.any(np.kron(np.eye(D,dtype=np.int64),projection).dot(Delta)%p))
                common.append(E)
                trials+=1
            check(rank(np.vstack(common),p)==rank(A,p))
            # Ranks alone do not give the codimension of a common kernel.
            mats=np.eye(D,dtype=np.int64)
            check(all(rank(x.reshape(1,D),p)==1 for x in mats))
            kill(rank(mats,p)<=1)
print("individual decompositions",trials,"shared stacks",trials//7)
# Choose one nontrivial quadratic congruence helper for the algebraic shift.
for p in (7,17,23,41,47,71,73):
    x=next(t for t in range(p) if (t*t-2)%p==0)
    for s in range(2,10):
        x=(x-((x*x-2)//p**(s-1))*pow(2*x,-1,p)*p**(s-1))%p**s
        check((x*x-2)%p**s==0)
        for ell in (5,11,13):
            check((1+ell**s*x-1)%ell**s==0)
            kill((1+ell**s*x-1)%p**s==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
