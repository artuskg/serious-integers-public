"""Exact corrected Hermite interpolation on osculating subspaces."""

from math import comb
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


def inv(F,p):
    n = len(F)
    a = np.hstack((F%p,np.eye(n,dtype=np.int64)))
    for i in range(n):
        j = next(j for j in range(i,n) if int(a[j,i])%p)
        a[[i,j]] = a[[j,i]]
        a[i] = (a[i]*pow(int(a[i,i]),-1,p))%p
        v = a[:,i].copy()
        v[i] = 0
        a = (a-v[:,None]*a[i])%p
    return a[:,n:]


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


def cf(t,k,h,p):
    return comb(k,h)*pow(t,k-h,p)%p if k>=h else 0


def H(m,nu,t,c,p):
    return np.array([[(sum(c[u]*comb(h+u,h)*cf(j+t,k,h+u,p)
                           for u in range(len(c))))%p for k in range(m*nu)]
                     for j in range(m) for h in range(nu)],dtype=np.int64)


def section(x,b,a,p):
    U = np.array([[cf(x,i,j,p) for j in range(b)]
                  for i in range(a+1)],dtype=np.int64)
    return np.matmul(U,inv(U[:b],p))%p


def mat(m,nu,t,c,p):
    U = H(m,nu,0,[1],p)
    return np.matmul(H(m,nu,t,c,p),inv(U,p))%p


trials = upper = nonzero = 0
for m,nu,b,a in [(22,1,6,11),(24,1,8,14),(19,2,10,18),(14,2,7,11)]:
    N = m*nu
    for p in [101,103]:
        for t in [0,3,29]:
            for c in [[1],[1,4],[1,4,8]]:
                R = mat(m,nu,t,c,p)
                check(rank(R,p)==N)
                f = [section(j//nu,b,a,p) for j in range(N)]
                g = [section(j//nu+t,b,a,p) for j in range(N)]
                Z = np.block([[int(R[j,i])*(f[i]-g[j]) for i in range(N)]
                              for j in range(N)])%p
                rk = rank(Z,p)
                bound = ((a+nu-1)//nu)*nu*b + N*(2*(nu-1)+len(c)-1)
                check(rk<=bound)
                trials += 1
                upper += bound<N*b
                nonzero += rk>0
                if t == 0 and len(c)>nu:
                    kill(rk==0)
                if len(c)==1:
                    check(np.array_equal(np.matmul(mat(m,nu,-t,c,p),R)%p,np.eye(N)))
                else:
                    U = H(m,nu,t,c,p)
                    kill(np.array_equal(U,H(m,nu,t,[1],p)))
check(upper>0 and nonzero>0)
print("osculating tests",trials,"nonvacuous upper bounds",upper,"positive errors",nonzero)
# Check the matrix congruence over a nonfield with distinct nodes mod ell.
for m,nu in [(3,1),(4,2),(6,3),(8,3)]:
    N=m*nu
    for ell in (11,13,17):
        for e in (1,2,4):
            for B in (2,5,7):
                t = 13
                T = t+ell**e*23
                mod = ell**B
                c = [pow(T-t,h,mod) for h in range((B+e-1)//e)]
                check(np.array_equal(H(m,nu,t,c,mod),H(m,nu,T,[1],mod)))
                if 1<len(c)<=N:
                    kill(np.array_equal(H(m,nu,t,c[:-1],mod),H(m,nu,T,[1],mod)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
