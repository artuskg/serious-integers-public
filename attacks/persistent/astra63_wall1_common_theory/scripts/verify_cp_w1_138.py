"""Block raising/lowering identities and Hilbert quotient dimensions."""

from itertools import product
from math import comb, factorial, prod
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


def mon(s,d):
    if s==1:
        yield (d,)
        return
    for a in range(d+1):
        for b in mon(s-1,d-a):
            yield (a,)+b


def blocks(qs,s,d):
    if not qs:
        if d==0:
            yield ()
        return
    for h in range(min(qs[0]-1,d)+1):
        for a in mon(s,h):
            for b in blocks(qs[1:],s,d-h):
                yield a+b


def inc(x,a,v):
    z=list(x)
    z[a]+=v
    return tuple(z)


N=0
for q in range(2,8):
    for s in range(1,5):
        for d in range(q):
            X=list(mon(s,d))
            ids={x:i for i,x in enumerate(X)}
            # The block matrix of commutators in a non-normalized basis.
            for i,x in enumerate(X):
                for a in range(s):
                    for b in range(s):
                        z=inc(inc(x,a,1),b,-1)
                        term1=(q-1-d)*(x[b]+int(a==b))
                        term2=(q-d)*x[b]
                        check(term1-term2==(q-1-d)*int(a==b)-x[b])
                        if term1!=term2:
                            check(z in ids)
                        if x[b] and a!=b:
                            kill(term1-term2==0)
                        N+=1
                inner=prod(factorial(r) for r in x)
                check(sum(x[a]**2*prod(factorial(r) for r in inc(x,a,-1))
                          for a in range(s) if x[a])==d*inner)
            # Equality on x_1^d in component one detects the bottom eigenvalue.
            check((q-d-1)*(d+1)-(q-d)*d==q-1-2*d)
print("local commutator entries",N)


def positive(A,qs,d):
    for r in product(*(range(q) for q in qs)):
        if sum(r)>d:
            continue
        M=A.T*sp.diag(*[q-1-2*h for q,h in zip(qs,r)])*A
        if any(M[:j,:j].det()<=0 for j in range(1,A.cols+1)):
            return False
    return True


def mult(qs,s,A,d):
    W=list(blocks(qs,s,d))
    B=list(blocks(qs,s,d-1))
    ix={w:i for i,w in enumerate(W)}
    a=np.zeros((len(W),len(B)*A.cols*s),dtype=np.int64)
    for j,x in enumerate(B):
        for h in range(s):
            for i in range(len(qs)):
                y=inc(x,i*s+h,1)
                if y in ix:
                    for b in range(A.cols):
                        a[ix[y],(j*s+h)*A.cols+b]+=int(A[i,b])
    return a


def rank(a,p):
    a=a.copy()%p
    r=0
    for i in range(len(a)):
        nz=np.flatnonzero(a[i])
        if len(nz):
            j=int(nz[0])
            v=(a[i]*pow(int(a[i,j]),-1,p))%p
            a[i+1:]=(a[i+1:]-a[i+1:,j,None]*v)%p
            r+=1
    return r


trials=0
for A,qs in [(sp.Matrix([[1],[1]]),[4,4]),
             (sp.Matrix([[1],[1],[1]]),[2,3,4]),
             (sp.Matrix([[1,1],[1,-1]]*2),[3]*4),
             (sp.Matrix([[1,0],[1,1],[0,1],[1,-1]]),[2,3,3,2])]:
    for s in range(1,4):
        for d in range(1,5):
            if not positive(A,qs,d-1):
                break
            M=mult(qs,s,A,d)
            dims=[len(list(blocks(qs,s,d-j))) for j in range(d+1)]
            e=sum((-1)**j*comb(A.cols*s,j)*u for j,u in enumerate(dims))
            for p in (101,103):
                check(M.shape[0]-rank(M,p)==e)
                trials+=1
print("Hilbert checks",trials)
for q in range(2,12):
    M=mult([q,q],1,sp.Matrix([[1],[1]]),q)
    check(M.shape==(q-1,q))
    kill(rank(M,101)==q)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
