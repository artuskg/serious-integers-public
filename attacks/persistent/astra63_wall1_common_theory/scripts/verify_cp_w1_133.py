"""Corrected integer repairs on both sides of a shared quadratic shift."""

from itertools import product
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


def invert(a,p):
    n = len(a)
    z = np.hstack((a%p,np.eye(n,dtype=np.int64)))
    for i in range(n):
        j = next(j for j in range(i,n) if int(z[j,i])%ell)
        z[[i,j]] = z[[j,i]]
        z[i] = (z[i]*pow(int(z[i,i]),-1,p))%p
        w = z[:,i].copy()
        w[i] = 0
        z = (z-w[:,None]*z[i])%p
    return z[:,n:]


def calc(m,v,t,c,p):
    # Coefficients in the two-dimensional regular representation.
    n = m*v
    I = np.eye(2,dtype=np.int64)
    def samples(t,c):
        a = np.zeros((2*n,2*n),dtype=np.int64)
        for j in range(m):
            z = [I]
            for _ in range(1,n):
                z.append(z[-1].dot(t+j*I)%p)
            for r in range(v):
                x = 2*(j*v+r)
                for k in range(r,n):
                    for h,hc in enumerate(c[:k-r+1]):
                        mult = hc*comb(r+h,r)*comb(k,r+h)%p
                        a[x:x+2,2*k:2*k+2] += mult*z[k-r-h]
        return a%p
    return samples(t,c).dot(invert(samples(0*I,[1]),p))%p


rng = np.random.default_rng(133)
families = vectors = 0
for m,v,C in [(2,2,3),(3,2,2),(4,1,2)]:
    colours = list(product(range(C),repeat=m))
    n=m*v
    # Tensor factors: colour, main Hermite sample, buffer copy,
    # repair sample, quadratic coordinate, test vector.
    shifts = []
    for c in colours:
        for i in range(n):
            d = list(c)
            d[i//v] = (d[i//v]-1)%C
            shifts.append(colours.index(tuple(d))*n+i)
    check(sorted(shifts)==list(range(len(shifts))))
    for ell in [5,7,11,13,17]:
        for B in [2,3,4]:
            p = ell**B
            I = np.eye(2,dtype=np.int64)
            T = np.array([[0,2],[1,0]])+pow(6,-1,p)*I
            H = calc(m,v,T,[1],p)
            G = calc(m,v,-T,[1],p)
            check(np.array_equal(H.dot(G)%p,np.eye(2*n)))
            r=4
            repairs = []
            for i in range(1,7):
                t = ell*(i*ell+1)
                a = [pow(-t,j,p) for j in range(B)]
                u = calc(2,2,t*I,a,p)
                check(np.array_equal(u,np.eye(2*r)))
                kill(np.array_equal(calc(2,2,t*I,a[:-1],p),u))
                repairs.append(u)
            def apply_layer(z,Q):
                w = z.transpose(0,2,3,1,4,5)
                w = np.einsum('ij,abcjk->abcik',Q,w.reshape(*w.shape[:3],2*n,-1))%p
                return w.reshape(len(colours),3,r,n,2,-1).transpose(0,3,1,2,4,5)
            def repair(z):
                w = z.reshape(-1,2*r,z.shape[-1]).copy()
                for i,M in enumerate(repairs):
                    x=w[i::len(repairs)]
                    ords=rng.permutation(r)
                    ix=(np.stack([2*ords,2*ords+1],axis=1)).ravel()
                    x[:,ix] = np.einsum('ij,ajk->aik',M,x[:,ix])%p
                return w.reshape(z.shape)
            z=rng.integers(p,size=(len(colours),n,3,r,2,7))
            P=rng.permutation(len(shifts))
            def permute(z,P):
                return z.reshape(len(P),3,r,2,-1)[P].reshape(z.shape)
            def route(z,helper):
                z=permute(z,P)
                if helper:
                    z=repair(z)
                z=apply_layer(z,H)
                z=permute(z,np.argsort(shifts))
                z=apply_layer(z,G)
                if helper:
                    z=repair(z)
                return permute(z,np.argsort(P))
            output=route(z,False)
            check(np.array_equal(output,route(z,True)))
            kill(np.array_equal(output,z))
            check(np.array_equal(apply_layer(apply_layer(z,H),G),z))
            families+=1
            vectors+=z.shape[-1]
print("paired layers",families,"vectors",vectors)
# A flat-value condition over an inseparable generator cannot hold.
for p in [2,3,5,7,11,13]:
    for k in range(1,5):
        for i in range(1,20):
            check(i*p**k%p==0)
        kill((1+p**k)%p==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
