#!/usr/bin/env python3
"""Wave 20 R3. Exact principal-part, two-level and companion zero tests.
Python 3.12, NumPy/SciPy/SymPy, GP, clang, ld, g++; use a dedicated Linux
working directory. Run --selftest. All data generated locally; validated
coefficient matrix and moment caches allowed. Never reuse untrusted native
binaries or intermediate files. Prime and Manin routines adapted from R2.
No analytic assumption of degree-four holomorphy is used here.
"""
import base64
import zlib
import sys
import math
import itertools
from collections import Counter
import argparse
import ctypes as ct
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import gcd, isqrt, lcm, prod
import json
import os
from pathlib import Path
import subprocess
from time import monotonic

for var in ('OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'OPENBLAS_NUM_THREADS'):
    os.environ[var] = '1'
import numpy as np

if not __debug__:
    raise RuntimeError('Assertions required')
START = monotonic()


def log(*args):
    print(f'{monotonic()-START:7.2f}', *args, flush=True)


def factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


@cache
def sieve(M):
    a = list(range(M+1))
    for p in range(2, isqrt(M)+1):
        if a[p] == p:
            for j in range(p*p, M+1, p):
                if a[j] == j:
                    a[j] = p
    return a, [p for p in range(2,M+1) if a[p] == p]


def gp(code):

    # No rc file or stored data. Input is generated here from integer matrices.
    prelude = '''rows(A)=vector(matsize(A)[1],i,Vec(A[i,]));
fracmat(A)={my(q=denominator(A)); [rows(q*A),q]};
'''
    out = subprocess.run(['gp','-fq','-s','3000M'],input=prelude+code+'\n',
                         text=True,capture_output=True,check=True)
    if out.stderr or not out.stdout.strip():
        raise ArithmeticError(out.stderr[:1600])
    return json.loads(out.stdout)


def mat(a):
    assert a.ndim==2 and a.dtype in (np.int64,np.int32,object)
    return 'Mat(['+';'.join(','.join(map(str,v)) for v in a.tolist())+'])'


def arr(x):
    return np.array(x,dtype=np.int64)


def numden(pair):
    n,q = pair
    assert type(q)==int and q>0 and all(type(i)==int for row in n for i in row)
    return np.array(n,dtype=object),q


def modrank(a):
    # A maximal minor nonzero in F_p is nonzero over Q. Products fit int64.
    p = 1000000007
    u = a%p
    r = 0
    for col in range(u.shape[1]):
        nz = np.flatnonzero(u[r:,col])
        if nz.size:
            j = r+int(nz[0])
            u[[r,j]] = u[[j,r]]
            u[r] = (u[r]*pow(int(u[r,col]),-1,p))%p
            u[r+1:] = (u[r+1:]-u[r+1:,col:col+1]*u[r])%p
            r += 1
            if r==len(u):
                break
    return r


def eye(n):
    return np.eye(n,dtype=np.int64)


def mx(a):
    return max(abs(int(a.min())),abs(int(a.max())))


def mm(a,b):
    # Integer BLAS substitute; preclude even intermediate int64 overflow.
    assert a.dtype in (np.int64,np.int32) and b.dtype in (np.int64,np.int32)
    assert a.dtype==np.int64 or b.dtype==np.int64
    assert mx(a)*mx(b)*a.shape[-1] < 2**61
    if a.ndim==b.ndim==2 and mx(a)*mx(b)*a.shape[-1] < 2**50:
        return np.asarray(a.astype(float)@b.astype(float),dtype=np.int64)
    return a@b


def manin(N,ps,I,d):
    # Local P^1 in CRT coordinates. Precompute lookup table for all bottom rows.
    table = np.zeros((N,N),dtype=np.int32)
    for p in ps:
        local = np.array([[(y*pow(x,-1,p))%p if x else p for y in range(p)]
                          for x in range(p)],dtype=np.int32)
        table = table*(p+1)+np.tile(local,(N//p,N//p))
    reps = [None]*I
    order = []
    for h in range(1,N+1):
        for k in range(h+1):
            if gcd(h,k)!=1:
                continue
            for c,e in ((h,k),(k,h)):
                j = int(table[c%N,e%N])
                if reps[j] is None:
                    reps[j] = (c,e)
                    order.append(j)
        if len(order)==I:
            break
    assert len(order)==I
    table = np.ascontiguousarray(np.argsort(order).astype(np.int32)[table])
    reps = [reps[i] for i in order]
    def ix(c,e):
        return int(table[c%N,e%N])
    # Sparse rational elimination, preferring short lifts as free generators.
    relations = set()
    for i,(c,e) in enumerate(reps):
        assert ix(c,e)==i
        relations.add(tuple(sorted((i,ix(e,-c)))))
        relations.add(tuple(sorted((i,ix(e,-c-e),ix(-c-e,c)))))
        relations.add(tuple(sorted((i,ix(-c,e)))))  # 1 + star
    piv = {}
    for r in sorted(relations,key=lambda t:(len(t),t)):
        v = {j:Q(r.count(j)) for j in r}
        while v:
            j = max(v)
            z = v.pop(j)
            if j not in piv:
                piv[j] = {i:-x/z for i,x in v.items()}
                break
            for i,x in piv[j].items():
                w = v.get(i,0)+z*x
                if w:
                    v[i]=w
                else:
                    v.pop(i,None)
    free,rows = [],[]
    for j in range(I):
        if j not in piv:
            rows.append({len(free):Q(1)})
            free.append(j)
        else:
            v = {}
            for i,x in piv[j].items():
                for k,y in rows[i].items():
                    v[k] = v.get(k,0)+x*y
            rows.append({i:x for i,x in v.items() if x})
    assert len(free)==d
    den = lcm(*(x.denominator for v in rows for x in v.values()))
    P = np.zeros((I,d),dtype=np.int64)
    for j,v in enumerate(rows):
        for i,x in v.items():
            P[j,i] = int(x*den)
    assert mx(P)<2**20 and all(not np.any(P[list(r)].sum(axis=0)) for r in relations)
    lifts = []
    for j in free:
        c,e = reps[j]
        a = pow(e,-1,c) if c else 1
        b = (a*e-1)//c if c else 0
        assert a*e-b*c==1 and 0 <= min(a,b,c,e) <= max(a,b,c,e) <= N
        lifts.append((a,c,b,e))
    return table,P,den,lifts


C_PATH = r'''
/* For {infty,x/y}, start with convergents 1/0, [a0]/1. Make the
 * determinants +1 by negating alternate first columns (not the path).
 * All x/y here are nonnegative, y=0 means infinity. */
static void path(int n,int x,int y,int sign,const int *ix,int *cnt) {
    int prev=1, cur=0, flip=1;
    while(y) {
        int q=x/y, r=x%y, next=prev+q*cur;
        prev=cur; cur=next;
        int c=cur%n;
        if(flip && c) c=n-c;
        cnt[ix[c*n+prev%n]]+=sign;
        x=y; y=r; flip^=1;
    }
}
void action(int n,int p,int a,int c,int b,int d,const int *ix,int *cnt) {
    for(int k=0;k<p;++k) {
        path(n,a+k*c,p*c,1,ix,cnt);
        path(n,b+k*d,p*d,-1,ix,cnt);
    }
    if(n%p) { /* no final coset for the bad-prime U operator */
        path(n,p*a,c,1,ix,cnt);
        path(n,p*b,d,-1,ix,cnt);
    }
}
'''


@cache
def path_kernel():
    obj,so = os.memfd_create('paths-obj'),os.memfd_create('paths-so')
    src,dst = (f'/proc/self/fd/{fd}' for fd in (obj,so))
    try:
        subprocess.run(['clang','-O3','-std=c99','-fPIC','-c','-x','c','-','-o',src],
                       input=C_PATH.encode(),pass_fds=(obj,),check=True)
        subprocess.run(['ld','-shared',src,'-o',dst],pass_fds=(obj,so),check=True)
        f = ct.CDLL(dst).action
    finally:
        os.close(obj)
        os.close(so)
    buf = np.ctypeslib.ndpointer(dtype=np.int32,flags='C_CONTIGUOUS')
    f.argtypes = [ct.c_int]*6+[buf,buf]
    f.restype = None
    return f


def symbols(N,ps,I,d,B,M,more):
    sp,primes = sieve(M)
    ix,P,den,lifts = manin(N,ps,I,d)
    assert ct.sizeof(ct.c_int)==4 and M*N < 2**30 and 2*(M+1)*64 < 2**31
    # In the CF loop every denominator <= M*N; length <= 2*30+2 by Euclid.
    log(N,'Manin',I,d,'projection denom/height',den,mx(P))
    action = path_kernel()
    def prime(p,cols):
        raw = np.zeros((len(cols),I),dtype=np.int32)
        for i,j in enumerate(cols):
            action(N,p,*lifts[j],ix,raw[i])
        return mm(raw,P).T.copy()  # den*T_p
    lim = max(isqrt(M),max(ps))
    H = {p:prime(p,range(d)) for p in primes if p<=lim}
    # Exact commutation controls on each bad operator vs two small operators.
    for p in ps:
        for T in (H[2],H[next(q for q in H if N%q)]):
            assert np.array_equal(mm(H[p],T),mm(T,H[p]))
    assert mx(np.stack(list(H.values()))) < 2**26
    log('actions',N,len(H))
    Hd={p:T.astype(float) for p,T in H.items()}
    ht=max(mx(T) for T in H.values())
    def expand(v,L):
        X=np.zeros((L+1,d),dtype=np.int64);X[1]=v*den
        js=np.flatnonzero(v).tolist()
        needed=[p for p in primes if p<=L and p not in H and p in more]
        for start in range(0,len(needed),128):
            batch=needed[start:start+128];raw=np.zeros((len(batch),I),dtype=np.int32)
            assert 2*(M+1)*64*sum(abs(v)) < 2**31
            cnt=np.zeros(I,dtype=np.int32)
            for k,p in enumerate(batch):
                for j in js:
                    cnt.fill(0);action(N,p,*lifts[j],ix,cnt);raw[k]+=cnt*int(v[j])
            X[batch]=mm(raw,P)
            if start%1024==0:log(N,'large-prime batch',start,len(needed),batch[-1])
        for p,T in H.items():
            if p<=L:X[p]=mm(T,v)
        assert ht*d*2**29<2**52
        for n in range(2,L+1):
            p=sp[n]; k=n//p
            if n!=p:
                z=(Hd[p]@X[k].astype(float)).astype(np.int64)
                assert not np.any(z%den)
                X[n]=z//den
                if N%p and k%p==0:X[n]-=p*X[k//p]
            assert mx(X[n])<2**29
        return X[1:].T.copy()
    v=np.zeros(d,dtype=np.int64)
    v[[9] if N==2534 else [532,617]]=1
    return (expand(v,M) if more else None),H,den


def eigenslice(T,L):
    op = T@L
    K = np.array(gp(f'print(rows(matker({mat(op)},1)))'),dtype=object)
    assert K.size and not (op@K).any()
    U = L@K
    return U//gcd(*U.ravel())


# Compressed signed-byte integer witness vectors, zero indexed by n-1.
FREY={2534:(7,32761,49500,1,2,9,61,18),2730:(7168,78125,430080,246,1,12,6,63)}
PAYLOAD={
2534:(
    'eNrtnNmy2ygQQFnkTPL/H5uZ2MDIqEHImVFRXU2Sh3Nu+cbWAr2zyDfONcr+Sv3Ty42E4Uhy3uX95frnvN/73H+822oLfv+d6l2l'
    'tvomDtc/999ZPnl35f35n9re+/7374f7Uq+Otf2nyFF6C2WQOu1XvPYzobYUajtezrgq5ya9lL3V95lNNP9ajz+k1VJfXt4FObbV'
    '+3w94n+S/v3+e73ey93v3tMudxR9c+31lGGrkvqq0XM//rf09nV/pdrrY//3VVtyXaKz37d1v3fPNE383l/YW0773V6skKsMqbbw'
    'qu8PDR/imR9Vmke37WHdpuNL+tj247H6P/YrU73fV+2ajd8/x/kf1WvNHm8pcm3LV32PK55yX5ZW3sfeLf7ofYd67xFPTfOXeP0h'
    '3tz2trd69il+bJH3Q7RtNn9WifxgzyixH/Z3D/GOqzIemsUh1p61xyMfknjV7Z47WmmSth7PPAli16PnFkNF7in9WPnw7xhnftCj'
    'DFFRhk+he+/n7PL9VaR/L+/Hfv6qR7Jc6S99PNx/4UXXplOuHjjzx0sLjWeX11c/F5HB9Vw7Wgpdo+PKJO9zt8D1riJW9r33LJkR'
    'ev74wS+nV0uXNEjbh2fOvCuDDqlbctTquDtIzuXeZrz49Og7DJ70l7j2ol346CHK2SDVOfUadOTltVa7rl2+fHJDi35oz4tcpcqd'
    'e5z4mutHlpUej0W8U/4nuo5rouheZEyIHxEdxF/+4s+jsr8kG86MCMOrdB2a50LvOfcz78xv7Tcbn1HX7JTFnmfNDj2qWptl0K4d'
    'Ofz89zBalMG+5/1Nx2etvkEq5Dl+lS5FEg+McZqGfk+98hA7ZTh/VODm1TO/c49oP1SSJmerUaHrXgaPtvaTWLJUz/ohL8afa+Se'
    '+py2DMOZfMlBd6nTZ9aXwfJnFh0VLPRq5qt9W/QWsV2L15foflaqMS/8T2N9vlSktyW/DTWr9fkarmoeH6U4LdhaPqPMD3fGXoFj'
    'l+1RbdSqVOzZePThZBYRPmIp9GyMvYqe+X3OIXzPmTKMSy1WU8+cMxaOkS2L1ofMoY7OY0a7oY8sNbTZ8zVEjqsVskVGudS2LBZs'
    'LW1ivdh7yr1SPiR6U7XcIWHz3dcu01n9z/jehp7G2ew7p/3gndZelN9OZnP+kodnFDcdnn0eFWXu6vsYvX3M4pqd0yUuPnPnzHgv'
    'sZElxssl25r/86XPLFe7HtNF4qjN9kOfY52yxa5Ri5sgleCsDe/K/u1jHuCl8vvqvyZPvoxP45jX8inK+9QjIQ4jkZOR9aiisdtj'
    'nL2Uy1hyaJ1ldudkXI7DnLitedqMtPQKHvqMrNW2IPe6oZ8sGnqJg6MH30dpL1FwHf2DxIT7GPvcMEqnmuNZMqD0jEnDbKdFxqvP'
    '6A5Ll+4nd/FUcTOkm3NfPqQced3ct7lZ/M2ncHNfme6hKCVzN9r6GwvGaTm1VorT/rvrPdy06ab9cOe/ef2+TOtQpmUp0zqEaR9d'
    '23zc9D6v7cPED0V535cFPrrze1bKmac9PZ9H27TlrzynLeFvaki6OXen0WNasqCMz3m/a9u8G0ke09mvrQXzo+GdfvEmPtONV14m'
    'NnuYjI1BKYuflmU++++yUVu9v5p4uiht5pV+KEqvZOU4PZ9VZbr3Mt17NpnXzY8WziRzvEm10V5pU3e9SQ9eaRevjGvtisHGD25B'
    'D8VEsqwcN/2CUVSbR9qqqPWfX5DTvxcbOedruXY0LMqYKEpv2qCtZ2WBDn55LN1FQTap3lorZWUNsam72pFrPrLygjzS7hCs0G/e'
    '09oRwWZl45dHwfw82UYWbQXT1ta4IONWVL676ja/QsnK/Ret/1bMBMK0XWxWIfM9FJMoD8oo+L3R6k3G4rvczCbR86vnKNq4/nN7'
    '8AvyXRsvNvsTYfmK/e5T+oPWhvMz6vWZY7MjMV8Hk4nl47RkSdmDzS7H/HzeZndZOzZq10fZZHWmbXP+nHZGbTM/yyYZF5ZLrY1P'
    '7Xxpxc7J/Ki2Ypd4fl2VTTy2Yu/CZoe1KC2h3ROY189mXm5TUVaMHXez+/k2tavW9c9F7/QLJvsa2hiMJn5fsSdgsyYpJjVk3tNx'
    'wUrY5vlYMKkM2jjT7hau2DXKJmOczR6SzRgXldHqp1c9NjtYNn73Sptpd5u8Sb22mRMVZbQGkzphszO0fk/A5smdzWix4un/fHXT'
    'PsG5uzJOR492BLqrbvPfBLrrYVOOcTbfUNTmWFB6c8X38mzm3tpItlnRrpjhbgssoZ0FRaXHgrI/Z6K7zTi9Ih/c9HxJ67+0oIYE'
    'ZT1b/4TDJv9eyrn+ij2BbBJZycTy2itX7OTbVOEVqwLtnlVUVrCilHp+pLzb99b6dr7W5ZvRUBs961d12nzQZr92vqRdlTsT/bQ5'
    'bfMdkGBiT20UzM9YkkmUB6XU81aa31HSzkrC8jWCdhfVLYjW+Vr+MpmXr9jN1u5d2HzrWJvTyaS/ZJI5Nra2+RbwiifL83/FlJS6'
    'a/fk3PKYn79vvhbEX7wnoK27v/oZe1Hm393zOJu5d1gen0m5fi8mGs1bULtCuVuVRxMLzv9PDtr/u8GmhiST6m0zX4omGmmftqzf'
    '85jfPU/TdcLmuz/JZMW+fiXslJbQ7n/Ot2nzBHx+dW1z7q4SzX/TKSkzbv3zTe3ugU1OR+WVeUEs5elZ8zxxuY9s9lu1f4Vm81eE'
    'WekjtyCug3JPYL6iaPfI5jNuM1kD2ayn57/TbfOXQ9rn778aP73CfCm9Mv//4gSTvNXueWjH6W2BnGk6G23m5TZ7cn9SXAMAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA'
    'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMAk/wI+c8Uu'
),
2730:(
    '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'
    '3JncSw=='
),
}

def liftcheck(Y,u,a,v,r,j,h):
    assert u.dtype==np.int64 and mx(u)==h
    assert np.array_equal(mm(Y,u),v*j) and int(mm(a,u))==j*r


def arithmetic(Y,b,g,v,r,L,R,a,unit):
    X=Y[:,:b]
    assert gcd(*R)==1 and np.array_equal(mm(L,Y),a*unit)
    assert int(mm(L,v))==unit*r
    # HNF only in Sturm size. Includes both the existence and divisibility tests.
    scale=gcd(*v)
    z=gp(f'A={mat(X)};H=mathnf(A);print(denominator(matsolve(H,{R.tolist()}~)))')
    assert z==scale


def real_bounds(n,Y,a,v,r,M,whole,b,g,lower,pre):
    from scipy import linalg
    # All floating solves are proposals. Logically sufficient identities below
    # use integer or exact binary64 integer products only.
    X=Y[:,:b];w=linalg.solve(X.astype(float)@X.T,v,assume_a='pos')
    w=arr(np.rint(w*1.e9/max(abs(w))))
    num=abs(int(mm(w,v)));den=sum(map(abs,mm(w,X).tolist()))
    assert num>pre*den and den>0
    Z=Y.astype(float);G=Z@Z.T;T=linalg.solve(G,Z,assume_a='pos').T
    sg=np.sign(a);mass=sum(map(abs,a.tolist()));S=2**36
    c=arr(np.rint(S*(sg+T@(v*(mass/r)-Z@sg))))
    U0=arr(np.rint(S*T));del G,T,Z
    e=0
    for start in range(0,g,48):
        A=Y[start:start+48];E=eye(g)[start:start+48]*S
        # Limb split guarantees each GEMM is exact, even without FMA.
        for scale,P0 in ((1024,U0//1024),(1,U0%1024)):
            assert mx(A)*mx(P0)*len(a)<2**52
            E-=arr(A.astype(float)@P0.astype(float))*scale
        assert mx(E)<2**45
        e=max(e,int(abs(E).sum(1).max()))
    assert e<S and mx(U0)*g<2**60
    f=mx(v.astype(object)*(mass*S)-mm(Y,c).astype(object)*r)
    z=int(abs(U0).sum(1).max());D=Q(mx(c),S)+Q(f*z,S*r*(S-e));d=Q(mass,r)/D
    assert d>lower and M*d*r>(len(a)-b-g)*whole
    log(n,'B lower ratio',num,den,'sparse mass and prefix total',mass,whole,'d >=',float(d),'d <=',float(Q(mass,r)),'Neumann',e,z,f,mx(c))


YDIG={2534:'ebabd439bf7f0e85cd2b4bdbc74da5c5efe2f3f0738aed40e3f5dd08c24c9da7',
      2730:'c9a4e8616ddb4db0a73df933e36cd433b9b041e675ce28beb371b2825a850bfe'}


def build(n,selftest=False):
    aa,bb,r,scale,j,h,lower,pre=FREY[n]
    ps=list(factors(n));assert prod(ps)==n and 2 in ps and any(p%4==3 for p in ps)
    index=prod(p+1 for p in ps);assert index%12==0
    g=1+index//12-2**(len(ps)-1);b=index//6
    M=isqrt(n**3-1)+1;s=isqrt(isqrt(n**5-1))+1
    tri=(aa,bb,-aa-bb);A=next(t for t in tri if t%2);B=next(t for t in tri if not t%2)
    if A%4==1:A,B=-A,-B
    assert A%4==3 and not B%32
    a=arr(gp(f'E=ellinit([1,{(B-A-1)//4},0,{-A*B//16},0]);if(ellglobalred(E)[1]!={n},error("level"));print(ellan(E,{M}))'))
    u=np.frombuffer(zlib.decompress(base64.b64decode(PAYLOAD[n])),dtype=np.int8).astype(np.int64)
    assert len(a)==len(u)==M
    J0=np.union1d(np.arange(2*b),np.flatnonzero(u));rest=np.setdiff1d(np.arange(M),J0)
    J=np.sort(np.r_[J0,rest[np.argsort(-abs(a[rest]),kind='stable')[:s-len(J0)]]]);assert len(J)==s
    more=set(p for i in J.tolist() for p in factors(i+1))
    cachefile=Path(f'Y{n}.npy')
    if cachefile.exists():
        Y=np.load(cachefile,allow_pickle=False)
        # Still compute every small operator, both eigenslices and the prefix rank.
        _,H,den=symbols(n,ps,index,g,b,M,set())
    else:
        X,H,den=symbols(n,ps,index,g,b,M,more);Y=X[:,J].copy();del X
    assert Y.shape==(g,s) and Y.dtype==np.int64
    assert sha256(Y.astype('<i8').tobytes()).hexdigest()==YDIG[n]
    if not cachefile.exists():np.save(cachefile,Y)
    log(n,'X',g,b,s,M,len(J0),np.count_nonzero(u),'digest',sha256(Y.astype('<i8').tobytes()).hexdigest())
    assert modrank(Y[:,:b])==g
    L=R=eye(g).astype(object)
    for p in sorted(H):
        if n%p:
            op=H[p]-a[p-1]*den*eye(g);R=eigenslice(op,R);L=eigenslice(op.T,L)
            if L.shape==R.shape==(g,1):break
    assert L.shape==R.shape==(g,1);R=arr(R)[:,0];L=arr(L)[:,0]
    for p,W in H.items():
        assert np.array_equal(mm(W,R),R*(int(a[p-1])*den))
        assert np.array_equal(mm(W.T,L),L*(int(a[p-1])*den))
    unit=int(mm(L,Y[:,0]));assert unit
    v=-scale*R;arithmetic(Y,b,g,v,r,L,R,a[J],unit)
    liftcheck(Y,u[J],a[J],v,r,j,h);log(n,'response',r,'height',h,'multiple',j,'unit and pairing',unit,int(mm(L,R)))
    real_bounds(n,Y,a[J],v,r,M,sum(map(abs,a.tolist())),b,g,lower,pre)
    if selftest:
        bad=u[J].copy();bad[0]+=1
        reject(liftcheck,Y,bad,a[J],v,r,j,h)
        reject(liftcheck,Y,u[J],a[J],v,r+1,j,h)
        reject(liftcheck,Y,u[J],a[J],v,r,j,h-1)

BINARY=[[-1112,3715,4712,-6438,37630],[-16659,-454,-42004,9732,-15159],
        [2316,20185,-31548,17031,-37018],[995,3581,-292,1610,-3258],[-166,-1483,1609,-1112,2146]]
P=41959
def prime_block(lo,hi):
    # Independent determinant test: for g=NB/P, det(I+g)=2 beta/P^2;
    # -2 det(P I+NB) = (-P beta)*(2P)^2. Always use a nonvanishing chart.
    start='B=['+';'.join(','.join(map(str,row)) for row in BINARY)+'];\n'
    code=r'''
h=x^5-x^4-18*x^3-15*x^2+13*x+3; P=41959;
traces(p)={
 my(F=factormod(h,p)[,1],d=poldegree(F[#F]),v,T,u,c,W,b=[2,1,3,4,5],e);
 if(d==2,return([p,0,0,0]));
 if(d==1,v=vector(5,i,-polcoef(F[i],0)),u=ffgen(F[#F],'t);v=concat(vector(d,j,u^(p^(j-1))),vector(5-d,i,-polcoef(F[i],0)+0*u)));
 T=matrix(5,5,i,j,v[i]^(j-1)); c=matdet(T); if(c==-P,T=matrix(5,5,i,j,T[b[i],j]));
 if(matdet(T)!=P,error("orientation ",p));
 for(k=0,119,b=numtoperm(5,k);if(permsign(b)<0,next);
   W=-2*matdet(P*matid(5)+matrix(5,5,i,j,T[b[i],j])*B); if(W!=0,break));
 if(W==0,error("no chart ",p));e=2*issquare(W)-1;
 if(d==1,return([p,2*e,0,2*e])); if(d==3,return([p,-e,0,-e]));
 if(d!=5,error("type"));if(c==P,return([p,-e,e,2*e]),return([p,0,-e,2*e]))
};
forprime(p=lo,hi,if(p!=P,print(traces(p))))
'''
    out=subprocess.run(['gp','-fq','-s','100M'],input=start+f'lo={lo};hi={hi};\n'+code+'\n',text=True,capture_output=True,check=True)
    if out.stderr: raise ArithmeticError(out.stderr[:400])
    A=arr([json.loads(s) for s in out.stdout.splitlines()]);assert A.shape[1]==4
    name=f'chars{lo}-{hi}.npy';np.save(name,A);log(name,len(A))
    return A


def binary(n=400000):
    assert n%400000==0
    rows=[arr([[2,0,1,-2],[P,0,0,0]])]
    for a in range(0,n,400000):
        lo=max(3,a+1);hi=a+400000; path=Path(f'chars{lo}-{hi}.npy')
        rows.append(np.load(path) if path.exists() else prime_block(lo,hi))
    tr=np.vstack(rows);tr=tr[tr[:,0].argsort()];assert np.array_equal(tr[:,0],sieve(n)[1])
    def mul(a,b):
        x,y=a;u,v=b;return (x*u+y*v,x*v+y*u+y*v)
    # Coefficients of the good spin-four reciprocal polynomial from traces.
    A=np.zeros((4,n+1),dtype=np.int64); A[:,1]=[1,0,1,1]
    for p,x,y,z in tr.tolist():
        t=x,y; f,g=mul(t,t);a,b=mul((f-2,g),t);c,d=mul((f-3,g), (f,g));c+=2
        assert b==d==0
        rec=[1,-a,c,-a,1] if p!=P else [1,2,1]
        s4=[1]; u,v=(1,0),t; w,r=1,z;h=p
        while h<=n:
            j=len(s4);s4.append(-sum(e*s4[j-i] for i,e in enumerate(rec) if 0<i<=j))
            A[:,h]=*v,r,s4[-1]
            if p!=P:
                l,m=mul(v,t);u,v=v,(l-u[0],m-u[1]);w,r=r,r*z-w
            h*=p
    # Complete prime powers before multiplying the coprime remaining factors.
    spf=sieve(n)[0]
    for j in range(2,n+1):
        p=spf[j];u=j
        while u%p==0:u//=p
        if u==1:continue
        i=j//u; x,y,z,s=A[:,i]; a,b,c,d=A[:,u];A[:,j]=x*a+y*b,x*b+y*a+y*b,z*c,s*d
    a,b,z,_=A[:,1:400001]
    assert (a @ a+b @ b,2*(a @ b)+b @ b)==(401143,195406)
    dig=sha256(A[:,:400001].astype('<i8').tobytes()).hexdigest()
    assert dig=='7c660194282859638db759f9fb7cbbe60f14133194ddf8073a8b5f30ed98835f'
    log('coeffs',n,mx(A),dig)
    return A

FAST6=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <omp.h>
using namespace std;
using u=uint64_t;using z=__uint128_t;using i=__int128_t;
const long P=41959;
const int B[5][5]={{-1112,3715,4712,-6438,37630},{-16659,-454,-42004,9732,-15159},{2316,20185,-31548,17031,-37018},{995,3581,-292,1610,-3258},{-166,-1483,1609,-1112,2146}};
thread_local u p,inv,R;
inline u red(z t){u v=(t+(z)(u(t)*inv)*p)>>64;return v>=p?v-p:v;}
inline u mul(u x,u y){return red((z)x*y);}
inline u add(u a,u b){return a+b>=p?a+b-p:a+b;}
inline u sub(u a,u b){return a<b?p+a-b:a-b;}
u power(u x,u k){u y=R;for(;k;k>>=1,x=mul(x,x))if(k&1)y=mul(y,x);return y;}
struct V{u a[5];u& operator[](int j){return a[j];}};
inline V reduce(i *t){
 for(int k=8;k>=5;k--){t[k-1]+=t[k];t[k-2]+=18*t[k];t[k-3]+=15*t[k];t[k-4]-=13*t[k];t[k-5]-=3*t[k];}
 V r;for(int j=0;j<5;j++)r[j]=red(t[j]+((z)p<<56));return r;
}
inline V product(V x,V y){i t[9]={};for(int j=0;j<5;j++)for(int k=0;k<5;k++)t[j+k]+=(z)x[j]*y[k];return reduce(t);}
inline V square(V x){i t[9]={};for(int j=0;j<5;j++){for(int k=0;k<j;k++)t[j+k]+=(z)(2*x[j])*x[k];t[2*j]+=(z)x[j]*x[j];}return reduce(t);}
inline V byx(V y){V t;u a=y[4];t[0]=sub(0,add(a,add(a,a)));t[1]=sub(y[0],13*a%p);t[2]=add(y[1],15*a%p);t[3]=add(y[2],18*a%p);t[4]=add(y[3],a);return t;}
inline V lin(V y,V *X){V r;for(int j=0;j<5;j++){z v=0;for(int k=0;k<5;k++)v+=(z)y[k]*X[k][j];r[j]=red(v);}return r;}
inline V minusv(V x,V y){for(int j=0;j<5;j++)x[j]=sub(x[j],y[j]);return x;}
inline V plusv(V x,V y){for(int j=0;j<5;j++)x[j]=add(x[j],y[j]);return x;}
int leg(u t){if(!t)return 0;return power(t,(p-1)/2)==R?1:-1;}
// Factoring the very rare completely split case by Euler characters.
using Poly=vector<u>;
void trim(Poly& x){while(x.size()&&!x.back())x.pop_back();}
Poly rem(Poly x,Poly y){u w=power(y.back(),p-2);while(x.size()>=y.size()){u v=mul(x.back(),w);for(size_t i=0;i<y.size();i++)x[i+x.size()-y.size()]=sub(x[i+x.size()-y.size()],mul(v,y[i]));trim(x);}return x;}
Poly mgcd(Poly x,Poly y){while(y.size()){Poly z=rem(x,y);x=y;y=z;}return x;}
void split(Poly h,vector<u>& ans){
 if(h.size()==2){ans.push_back(sub(0,mul(h[0],power(h[1],p-2))));return;}
 for(u a=0;;a=add(a,R)){
  V t={R},v={a,R};for(u k=(p-1)/2;k;k>>=1,v=square(v))if(k&1)t=product(t,v);
  Poly f(t.a,t.a+5);f[0]=sub(f[0],R);trim(f);Poly g=mgcd(h,f);if(g.size()==1||g.size()==h.size())continue;
  Poly q(h.size()-g.size()+1);u c=power(g.back(),p-2);while(h.size()>=g.size()){u w=mul(h.back(),c);q[h.size()-g.size()]=w;for(size_t j=0;j<g.size();j++)h[j+h.size()-g.size()]=sub(h[j+h.size()-g.size()],mul(g[j],w));trim(h);}assert(h.empty());split(g,ans);split(q,ans);return;
 }
}
inline bool same(V v,V w){return equal(v.a,v.a+5,w.a);}
int trace(u l){
 p=l; inv=1;for(int k=0;k<6;k++)inv*=2-p*inv;inv=-inv;R=(z(1)<<64)%p;
 V one={R},x={0,R},y=x;
 for(int k=62-__builtin_clzll(p);k>=0;k--){y=square(y);if((p>>k)&1)y=byx(y);}
 V T[5][5],a[5];a[0]=x; a[1]=y; bool splitcase=same(x,y);
 if(!splitcase){V *W=T[1];W[0]=one;W[1]=y;W[2]=square(y);W[3]=product(W[2],y);W[4]=square(W[2]);a[2]=lin(y,W);if(same(a[2],x))return 0;a[3]=lin(a[2],W);if(same(a[3],x))return 0;a[4]=lin(a[3],W);}
 else{Poly h;for(long c:{3,13,-15,-18,-1,1})h.push_back((p+long(c*long(R)%long(p)))%p);vector<u> roots;split(h,roots);assert(roots.size()==5);for(int j=0;j<5;j++)a[j]=V{roots[j]};}
 u Pm=(P*R)%p;V det=one;
 for(int j=0;j<5;j++)for(int k=0;k<j;k++)det=product(det,minusv(a[j],a[k]));
 if(det[0]!=Pm){assert(det[0]==p-Pm);swap(a[0],a[1]);}
 for(int j=0;j<5;j++){
  V t[5]={one,a[j]};t[2]=square(a[j]);t[3]=product(a[j],t[2]);t[4]=square(t[2]);
  for(int k=0;k<5;k++)for(int m=0;m<5;m++){long w=0;for(int n=0;n<5;n++)w+=(long)t[n][m]*B[n][k];T[j][k][m]=(p+w%long(p))%p;}
 }
 int b[5]={0,1,2,3,4};do{
  int count=0;for(int j=0;j<5;j++)for(int k=0;k<j;k++)count+=b[j]<b[k];if(count%2)continue;
  V sum={Pm},beta={mul(Pm,Pm)};
  for(int j=0;j<5;j++){V v=T[b[j]][j];beta=plusv(beta,product(v,sum));sum=plusv(sum,v);for(int k=0;k<j;k++)beta=minusv(beta,product(T[b[j]][k],T[b[k]][j]));}
  if(same(beta,V{}))continue;
  u norm=beta[0];if(!splitcase){V base[5]={one,y};base[2]=square(y);base[3]=product(y,base[2]);base[4]=square(base[2]);V u=beta;for(int j=1;j<5;j++)u=product(lin(u,base),beta);assert(same(u,V{u[0]}));norm=u[0];}
  assert(norm);return (splitcase?6:1)*leg(mul(p-Pm,norm));
 }while(next_permutation(b,b+5));abort();
}
int main(int argc,char** argv){
 long start=atol(argv[1]),end=atol(argv[2]);assert(end<=32000000000L&&end>start);int step=4000000;
 vector<long> ps;for(long a=2;a*a<=end;a++){bool good=true;for(long q:ps){if(q*q>a)break;if(!(a%q)){good=false;break;}}if(good)ps.push_back(a);}
 #pragma omp parallel for schedule(dynamic) num_threads(4)
 for(long l=start;l<end;l+=step){long r=min(end,l+step);vector<int8_t> A(r-l,127);for(long q:ps)for(long j=max(q*q,(l+q-1)/q*q);j<r;j+=q)A[j-l]=0;
 for(long j=max(l,3L);j<r;j++)if(A[j-l])A[j-l]=j==P?0:trace(j);
 if(!l)A[0]=A[1]=0,A[2]=-1;
 char name[100];sprintf(name,"t%ld.bin",l);FILE*f=fopen(name,"wb");for(long k=0;k<step/2;k++)A[k]=A[2*k+1];fwrite(A.data(),1,A.size()/2,f);fclose(f);}
}
'''
MOM6=r'''
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <cstring>
#include <cassert>
#include <omp.h>
using namespace std;
using I=__int128_t;using U=__uint128_t;
constexpr long cap=12000000000L,step=4000000;
constexpr int block=64,W=16,D=64*36;
struct M {I a[W];long mass;};
using ll=long long;
int main(int argc,char**argv){
 const long start=atol(argv[1]),end=atol(argv[2]);assert(start>=0&&start<end&&end<=cap&&start%step==0&&end%step==0);
 int p;vector<pair<long,vector<int>>> ps;
 while(scanf("%d",&p)==1){vector<int> v{1};for(long t=p;t<=cap;t*=p){int x;assert(scanf("%d",&x)==1);v.push_back(x);if(t>cap/p)break;}ps.push_back({p,v});}
 assert(ps.size()>10000);vector<int8_t> traces((end+1)/2);
 for(long i=0;i<end;i+=step){char path[64];sprintf(path,"t%ld.bin",i);FILE*f=fopen(path,"rb");assert(f&&fread(&traces[i/2],1,step/2,f)==step/2);fclose(f);}
 M S[4][D]={};
 #pragma omp parallel for schedule(dynamic) num_threads(4)
 for(long i=start;i<end;i+=step){
  long s=max(i,1L),e=i+step;vector<long> res(step);vector<int> c(step,1);for(long t=s;t<e;t++)res[t-i]=t;
  for(const auto &a:ps){long p=a.first;if(p*p>=e)break;
   for(long j=((s+p-1)/p)*p;j<e;j+=p){long k=j-i;if(!c[k])continue;long y=res[k]/p;int r=1;while(y%p==0){r++;y/=p;}res[k]=y;
    long z=(long)c[k]*a.second[r];assert(abs(z)<10000000);c[k]=z;}
  }
  M *A=S[omp_get_thread_num()];
  for(long j=s;j<e;j++)if(c[j-i]){
   ll a=c[j-i];long y=res[j-i];if(y>1){assert(y%2||y==2);a*=y==2?-1:(y==41959?-2:traces[y/2]);}if(!a)continue;
   assert(abs(a)<10000000);
   int z=max(0,63-__builtin_clzll(j)-6),l=(j>>z)+64*z;long b=j-((j>>z)<<z);M &m=A[l];m.mass+=abs(a);
   U t=U(1)<<70;for(int k=0;k<W;k++){m.a[k]+=a*(I)t;t=(t*b)>>z;}
  }
 }
 for(int j=1;j<D;j++){
  long a=0;for(auto &m:S)a+=m[j].mass;if(!a)continue;int z=max(0,j/64-1);long h=long(j-64*z)<<z;printf("%ld %ld %ld",h,1L<<z,a);
  for(int k=0;k<W;k++){I v=0;for(auto &m:S)v+=m[j].a[k];printf(" %ld %lu",(long)(v>>64),(unsigned long)v);}puts("");}
}
'''

from math import factorial
from functools import lru_cache
import sympy as sp
# Extended precision version of the W20 integer disks. Dyadic units throughout.
BITS=192
U=1<<BITS

def ceildiv(a,b): return -(-a//b)

def ball(x): return C(x*U) if isinstance(x,int) else x

class C:
    __slots__=('a','b','e')
    def __init__(self,a,b=0,e=0): self.a,self.b,self.e=a,b,e
    def conj(self): return C(self.a,-self.b,self.e)
    def wide(self,e): return C(self.a,self.b,self.e+e)
    def norm(self): return isqrt(self.a**2+self.b**2)
    def lo(self): return max(0,self.norm()-self.e)
    def hi(self): return self.norm()+1+self.e
    def __neg__(self): return C(-self.a,-self.b,self.e)
    def __add__(self,o):
        if isinstance(o,int): return C(self.a+o*U,self.b,self.e)
        return C(self.a+o.a,self.b+o.b,self.e+o.e)
    __radd__=__add__
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return -self+o
    def __mul__(self,o):
        if isinstance(o,int):return C(self.a*o,self.b*o,self.e*abs(o))
        a,b,c,d=self.a,self.b,o.a,o.b
        err=3+(((abs(a)+abs(b)+self.e)*o.e+(abs(c)+abs(d))*self.e)>>BITS)
        return C((a*c-b*d)>>BITS,(a*d+b*c)>>BITS,err)
    __rmul__=__mul__
    def inv(self):
        q=self.a**2+self.b**2; n=isqrt(q)
        assert n>self.e
        return C(self.a*U**2//q,-self.b*U**2//q,2+ceildiv(self.e*U**2,n*(n-self.e)))
    def __truediv__(self,o):
        if isinstance(o,int) and o>0:return C(self.a//o,self.b//o,2+ceildiv(self.e,o))
        o=ball(o); n=o.norm(); assert n>o.e
        den=o.a**2+o.b**2
        err=2+ceildiv(U*(self.e*n+self.hi()*o.e),n*(n-o.e))
        return C((self.a*o.a+self.b*o.b)*U//den,(self.b*o.a-self.a*o.b)*U//den,err)
    def __rtruediv__(self,o):return self.inv()*o
    def __pow__(self,k):
        if k<0:return self.inv()**(-k)
        if k==0:return ONE
        if k==1:return self
        y=self**(k//2); y=y*y
        return y*self if k%2 else y
    def exp(self):
        s=max(0,self.hi().bit_length()-BITS+3); x=self/(1<<s)
        assert x.hi()<=U//8
        # Scaling and squaring.
        a=ONE
        for j in range(48,0,-1):a=ONE+a*x/j
        a=a.wide(1)  # 2/(8^49 49!) < 2^-192
        for _ in range(s): a=a*a
        return a
    def log(self):
        assert self.a>self.e
        h=self.a.bit_length()-1-BITS
        w=self*(1<<(-h)) if h<0 else self/(1<<h)
        v=(w-1)/(w+1)
        assert v.hi()*2<=U
        return logodd(v)+LN2*h
    def text(self,places=12):
        def fmt(a):
            n=(abs(a)*10**places+U//2)//U; s=str(n).zfill(places+1)
            return ('-' if a<0 else '')+s[:-places]+'.'+s[-places:]
        return f'{fmt(self.a)} {fmt(self.b)}i (before printing rad < 1e{len(str(self.e*10**160//U))-160})'

ONE=C(U); I=C(0,U); HALF=ONE/2

def rat(s):
    p,q=map(int,sp.Rational(s).as_numer_denom());return ball(p)/q

def logodd(v):
    # log((1+v)/(1-v)); |v| <= 1/2. Tail < 2^-209.
    q=v*v; a=ONE/209
    for j in range(207,0,-2): a=ONE/j+a*q
    return (a*v*2).wide(1)

LN2=logodd(ONE/3)
PI=I*(-1)*(logodd(I/5)*8-logodd(I/239)*2)
LNPI=PI.log(); LN2PI=LN2+LNPI
assert PI.lo()*100000>314159*U and PI.hi()*100000<314160*U

@lru_cache(None)
def lni(n): return ball(n).log()

BER=[rat(sp.bernoulli(2*k))/(2*k*(2*k-1)) for k in range(1,33)]

def loggamma(z):
    # Stirling through B62, Euler-Maclaurin remainder bounded by the
    # B64 term with Re(w) in place of w; w = z + 80.
    w=z+80
    assert w.a-w.e>=80*U and abs(w.b)+w.e<34*U
    q=w.inv(); r=q*q; a=BER[-2]
    for b in reversed(BER[:-2]):a=a*r+b
    assert 2*BER[-1].hi()<80**63
    v=((w-HALF)*w.log()-w+LN2PI/2+a*q).wide(1)
    # Use product for speed. Its principal argument may differ by 2*pi*k.
    p=prod((z+j for j in range(80)),start=ONE)
    # Exponentiate before dividing by this product.
    return v,p

def gamma(z):
    v,p=loggamma(z)
    return v.exp()/p


CAP=12_000_000_000
MDIG=('322b0d2c8adb05b6d6172398ab740db64467c602847a97dc1e3e254d5ac858dd',
      'd9a8b257489144be3ad40dcaae25b6a92d8adb5087f42b41282a11d62cf20da0',
      '09509e9172c75234001598f9e8cde2fa7b6a648aa6632adc704712bbdcacdb88')

def local6(A):
    a,b,z,s=A; rows=[]
    for p in sieve(isqrt(CAP))[1]:
        t=int(z[p]+s[p]);u=int(z[p]);
        if p==P:fac=[1,2,1]
        elif t==0 and u==0:fac=[1,0,3,0,3,0,1]
        elif t==0:fac=[1,0,0,2*u,0,0,1]
        elif abs(t)==1:fac=[1,-t,0,0,0,-t,1]
        else:assert abs(t)==6;fac=[math.comb(6,j)*(-t//6)**j for j in range(7)]
        r=p;v=[1]
        while r<=CAP:
            v.append(-sum(x*v[-j] for j,x in enumerate(fac) if j and j<=len(v)));r*=p
        rows.append([p]+v[1:])
    return rows


def ensure_mom(A):
    def compile_cpp(s):
        name='c'+sha256(s.encode()).hexdigest()[:14]
        if not Path(name).exists():subprocess.run(['g++','-O3','-march=native','-std=c++17','-fopenmp','-x','c++','-','-o',name],input=s,text=True,check=True)
        return './'+name
    ss=compile_cpp(FAST6);mm6=compile_cpp(MOM6);rows=local6(A)
    text=''.join(' '.join(map(str,r))+'\n' for r in rows)
    for j,dig in enumerate(MDIG,1):
        p=Path(f'm{4*j}.txt');step=4000000
        if not p.exists() or sha256(p.read_bytes()).hexdigest()!=dig:
            for h in range(2*j-2,2*j):
                lo=h*2000000000;hi=lo+2000000000
                if not all(Path(f't{k}.bin').is_file() and Path(f't{k}.bin').stat().st_size==step//2 for k in range(lo,hi,step)):
                    log('sieving',lo,hi);subprocess.run([ss,str(lo),str(hi)],check=True)
            with p.open('w') as f:subprocess.run([mm6,str((j-1)*4000000000),str(j*4000000000)],input=text,text=True,stdout=f,check=True)
        assert sha256(p.read_bytes()).hexdigest()==dig
    if Path('t0.bin').exists():
        i=arr([q for q in sieve(4000000)[1] if q not in (2,P)])
        assert np.array_equal(np.fromfile('t0.bin',dtype=np.int8)[i//2],A[2,i]+A[3,i])
    return [Path(f'm{m}.txt') for m in (4,8,12)]


def bins6(files):
    for path,dig in zip(files,MDIG,strict=True):
        assert sha256(path.read_bytes()).hexdigest()==dig
        for s in path.read_text().splitlines():
            n,L,m,*c=map(int,s.split()); assert len(c)==32
            yield n,L,m,[(a<<64)+b for a,b in zip(c[::2],c[1::2])]


def dir_grid(bins,step=32,length=16,precision=70):
    # Complex arithmetic in units of 2^-192. Bound the error of each bin
    # separately, before propagating the phase by unit-modulus products.
    size=24*step+1;acc=[[[0,0] for _ in range(length)] for _ in range(size)]
    err=[0]*length;base=0
    for n,L,m,v in bins:
        assert L*64<=n or L==1
        logn=lni(n);g=(-I*logn/step).exp();r=isqrt(U**2//n**3)
        base+=(r+1)*m
        # Phase radius, using the exact modulus 1, stays below 2^-135.
        e=0;w=[]
        for k,c in enumerate(v):
            assert abs(c)<=m<<precision
            w.append((r*c*L**k)//((1<<precision)*n**k))
            err[k]+=2+m+ceildiv((r+1)*m*k*L**k,(1<<precision)*n**k)+ceildiv(abs(w[-1]),1<<135)
        x,y=U,0
        for b in acc:
            for a,c in zip(b,w):a[0]+=x*c;a[1]+=y*c
            x,y=(x*g.a-y*g.b)>>BITS,(y*g.a+x*g.b)>>BITS
            e+=2+2*g.e
        assert e<1<<(BITS-135)
    for j,b in enumerate(acc):
        t=I*j/step;s=1+HALF+t;d=C(0);a=ONE
        for k,(x,y) in enumerate(b):
            d+=a*C(x>>BITS,y>>BITS,err[k]+2)
            a=a*(-s-k)/(k+1)
        # Taylor integral remainder for a nonnegative real bin offset.
        d=d.wide(ceildiv(base*a.hi(),U*64**length));yield t,d


def truncation(A,d,files):
    assert d==6
    # Upper bound for the absolute sum at sigma=1.1. Correct first local
    # coefficients on top of zeta^6 using only integer arithmetic.
    prec=10**20;mass=11**d*prec
    if d==6:
        def xfloor(n):return int(sp.integer_nthroot(prec**10//n**11,10)[0])
        assert sum(xfloor(n)+1 for n in range(1,1025))+5*prec<106*prec//10
        mass=ceildiv(106**6*prec,10**6)
        for p,*v in local6(A):
            x=int(sp.integer_nthroot(prec**10//p**11,10)[0]);assert x**10*p**11<=prec**10<(x+1)**10*p**11
            t=0
            for j,a in enumerate(v,1):
                diff=math.comb(5+j,5)-abs(a);assert diff>=0
                t+=diff*x**j*(prec-x-1)**6//prec**(j+5)
            mass=ceildiv(mass*(prec-t),prec)
        mass-=sum(m*xfloor(n+L-1) for n,L,m,v in bins6(files))
        assert 0<mass<9*prec
    # Scale all absolute errors in the normalized completion on |z|<=14/25.
    N=CAP if d==6 else 4000000;R=P**(d//2-1);b=11 if d==6 else 59
    r=ball(b)+HALF;u=b+2
    g=gamma(ball(u)/2)*(-LNPI*u/2).exp()
    tail=4*mass/((r-rat('.56'))*prec)*g**(d-2)*factorial(u-1)/(2*PI)**u/((r-rat('.6'))*lni(N)-lni(R)*r).exp()
    if d==6:
        # Improved L^6 moment by monotonicity of |Gamma_R(13+it)|.
        g2=2*factorial(u-1)/(2*PI)**u;tot=C(0)
        for j in range(321):
            t=ball(j)/20;v=(PI*t/2).exp()
            f=2*prod(((2*k+1)**2+t*t)/4 for k in range(6))/(PI**12*(v+1/v))
            if j<320:tot+=f**3/(20*PI)
            else:tot+=f**2*g2
        tail=tail*tot/(g**4*g2)
    shift=40*7**d*(4*lni(R)/3-PI*64/3).exp()
    trim=20*3**d*2**d*R*ball(-15*d).exp()
    poly=10*3**d*R*rat('.56')**120
    log('uniform',d,'mass',mass/prec,'tail,shift,trim,poly',*[w.hi()/U for w in (tail,shift,trim,poly)])
    err=sum(x.hi() for x in (tail,shift,trim,poly));assert err*(10**15 if d==4 else 35000000)<U
    return err


def polyval(c,z):
    v=C(0)
    for t in reversed(c):v=v*z+t
    return v


VY=(27981644,40669760,51884976,87935736)

def vproof(A,files):
    # Logs and moments are accumulated on a vertical line; local disks then
    # avoid repeatedly paying for cancellation of the right-edge integral.
    E=truncation(A,6,files); delta=ceildiv(U,50_000_000)
    tab=[]
    for j,(t,D) in enumerate(dir_grid(bins6(files))):
        w=1+t;g=(1+HALF+w)/2
        a=D*gamma(g)**6*(2*lni(P)*w-6*LNPI*g).exp()/(PI*64)
        tab.append((w,a))
        if j:tab.append((w.conj(),a.conj()))
    V=[]
    for m in range(4):
        z=I*(31*m)/100; r=[C(0) for _ in range(120)]
        for w,a in tab:
            u=(w-z).inv();a=a*u
            # -1/(w+z) on pairing the nodes by conjugation:
            # imaginary parts double at even k; real parts at odd k.
            for k in range(120):
                r[k]+=C(2*a.a,0,2*a.e) if k%2 else C(0,2*a.b,2*a.e)
                a=a*u
        rad=sum(Q(x.e,U)*Q(14,25)**k for k,x in enumerate(r))
        log('V disk',m,'arith err',float(rad))
        assert rad+Q(E,U)<Q(delta,U)
        V.append([C(x.a,x.b if m else 0) for x in r])
    vind(V,delta)

def vind(V,delta):
    root=[]
    for y in VY:
        m=(y+15500000)//31000000;z=I*(y-m*31000000)/100000000
        a,b=[polyval(V[m],z+I*j/1_000_000) for j in (-1,1)]
        assert a.b*b.b<0 and min(abs(a.b)-a.e,abs(b.b)-b.e)>delta
        root.append(I*y/100000000)
    # Piecewise disk homotopy to the polygon: each segment stays strictly
    # inside a disk about the first endpoint approximation avoiding zero.
    def pt(x,y):
        m=(y+155)//310;z=(ball(x)+I*(y-310*m))/1000
        return polyval(V[m],z),m,z
    path=[(500,y) for y in range(931)]+[(x,930) for x in range(499,-1,-1)]
    p,m,z=pt(*path[0]);assert p.a>delta and not p.b
    turns=0;minslack=1e30
    for x,y in path[1:]:
        q,n,w=pt(x,y);s=ball(1)/1000;t=C(z.hi())+s;assert t.hi()*100<56*U
        d=polyval([k*C(a.hi()) for k,a in enumerate(V[m]) if k],t)
        err=p.e+2*delta+q.e+(d*s).hi();minslack=min(minslack,(p.norm()-err)/U)
        assert p.norm()>err,(x,y,p.text(),err/U)
        if p.a<0 and q.a<0:
            turns+=int(p.b>=0>q.b)-int(q.b>=0>p.b)
        elif (p.b>=0)!=(q.b>=0):
            # Resolve near-axis crossings by the rational intersection.
            cross=p.a*q.b-p.b*q.a;assert cross
            if cross*(q.b-p.b)<0:turns+=1 if q.b<0 else -1
        p,m,z=q,n,w
    assert p.a==0 and p.b>delta and turns==2
    log('U6 rectangle height .93: 9 zeros, minimum contour slack',minslack)
    return root
TESTS=((17070575370,36275150923,35275455841,34342080539,32245123635,29371197469,26212789694,22864299188,19622838143,16603270529,13838686253,11371029479,9201685464,7318461442,5701308135,4337173815,3212513729,2307914180,1602086028,1067762884,680756020,413148016,234335845,124006298,59500080,23266751,9195027),
(-3960978861,-7743510080,-7258966712,-6581445826,-5819860006,-5035605764,-4270161009,-3540765492,-2864919120,-2254455994,-1720059632,-1267955483,-899213967,-610755144,-394425060,-240366641,-135858965,-69729868,-30492667,-9774211,0,3180621,3577664,2547383,1625891,689938,338152))
SCALE=10**10

def trig(z):
    w=(z/4).exp(); v=w.inv();a=(w-v)*2/z;g=(w*w+v*v)/2
    p=[a**8,a**8*g]
    # The short cosh recurrence is evaluated with outward disk errors.
    for _ in range(2,27):p.append(2*g*p[-1]-p[-2])
    return [sum(c*b for c,b in zip(row,p,strict=True))/SCALE for row in TESTS]

def outer():
    for row in TESTS:
        W=sum(abs(x)*((ball(j)/4).exp()+(-ball(j)/4).exp()) for j,x in enumerate(row))/(2*SCALE)
        assert W.hi()<170*U and sum(map(abs,row))<55*SCALE
    # B4 bounds fourth derivatives; use both neighbors at either endpoint.
    N=800;B4=20000000
    def segment(z0,step,length):
        yy=[[],[]]
        for m in range(-1,length+2):
            z=z0+step*m/N;g=6/(9-4*z*z)*2/125
            for r,h in zip(yy,trig(z)):
                u=h-g;r.append((u.a,u.e))
        for r in yy:
            def d(i):
                (a,b),(c,d),(e,f)=r[i-1:i+2]
                return abs(a-2*c+e)+b+2*d+f
            largest=-10**100
            for i in range(1,length+1):
                # Interpolate second derivatives as well. Scale by 192*N^4.
                s=192*N**4*max(sum(r[i]),sum(r[i+1]))+24*N**4*max(d(i),d(i+1))+5*U*B4
                largest=max(largest,s)
                assert s<0,(i,s/U/(192*N**4))
            log('boundary slack',-largest/U/(192*N**4))
    segment(I*93/100,ONE,N//2);segment(HALF+I*93/100,I,(44*100-93)*N//100)
    assert 2*170*4**8*125*(1+44**2)<2*44**8

def fprimes():
    tr=[arr([[2,0,1,-2],[P,0,0,0]])]
    for a in range(0,4000000,400000):
        lo=max(3,a+1);hi=a+400000; path=Path(f'chars{lo}-{hi}.npy')
        tr.append(np.load(path) if path.exists() else prime_block(lo,hi))
    tr=np.vstack(tr);tr=tr[tr[:,0].argsort()];assert np.array_equal(tr[:,0],sieve(4000000)[1]);assert sha256(tr.astype('<i8').tobytes()).hexdigest()=='c0bfef659034550a6401c19b38aa6f5ba8b192aa4172ceb79e676dd3fae392e8'
    for p,x,y,a in tr.tolist():
        q=p;j=1
        while q<=4000000:
            if p==P:v=4*(-1)**j
            elif not a:v=10*(-1)**(j//2) if j%2==0 else 0
            elif abs(x)==1 and not y:v=(-a)**j*(10 if j%3==0 else 1)
            elif abs(x)==2:v=10*(a//2)**j
            else:v=10*(a//2)**j if not j%5 else 0
            if v:yield q,p,v
            j+=1;q*=p

def spline(row):
    # Polynomial in 2t-i on half-interval i. Symmetrize the translates.
    table=[]
    for i in range(30):
        v=[0]*8
        for j,c in enumerate(row):
            for a in (-j,j):
                for k in range(9):
                    d=i+4+a-k
                    if d<0:continue
                    for l in range(8):v[l]+=c*(-1)**k*math.comb(8,k)*math.comb(7,l)*d**(7-l)
        table.append([ball(x)/(5040*SCALE) for x in v])
    def w(t):
        m=t.a*2//U
        if m>=30:return C(0)
        return polyval(table[m],2*t-m)
    return w

def fvalues():
    # Gamma(3/4) log derivative by reflection and duplication. Simpson grid.
    N=16384;H=C(sum(U//j for j in range(1,N+1)),0,N)
    gamma0=(H-lni(N)-ONE/(2*N)).wide(ceildiv(U,N*N))
    psi=PI/2-3*LN2-gamma0;ws=list(map(spline,TESTS));out=[];K=512
    for w in ws:
        w0=w(C(0));s=C(0)
        for i in range(1,32*K+1):
            x=ball(i)/K;e=(-x*3/2).exp()/(1-(-2*x).exp());s+=(w0-w(x))*e*(1 if i==32*K else (4 if i%2 else 2))
        integ=(s/(3*K)).wide(ceildiv(32*2_000_000*U,180*K**4)+ceildiv(U,10**16))
        out.append((lni(P)*3+5*(psi-LNPI))*w0+10*integ)
    num=0
    for q,p,v in fprimes():
        t=lni(q);assert t.a% (U//2)>t.e and U//2-t.a%(U//2)>t.e
        if t.a>15*U:continue
        y=lni(p)*C(isqrt((U*U)//q),0,1)*v
        for j,w in enumerate(ws):out[j]-=y*w(t)
        num+=1
    assert num==82289
    out=[2*x for x in out];log('prime powers',num,'sum F',[(w.a/U,w.e/U) for w in out]);return out

def eliminate(out):
    h0=[ball(sum(row))/SCALE for row in TESTS];v=[trig(I*y/10**8) for y in VY];slack=U*100
    for pattern in itertools.product(range(3),repeat=4):
        sep=[]
        for j,obs in enumerate(out):
            dx=obs-h0[j]-sum(2*a*term[j] for a,term in zip(pattern,v))
            sep.append(dx.a-dx.e-ceildiv((33*2*1000000+125*16*55*15)*U,125*1000000))
        assert max(sep)>0,(pattern,[s/U for s in sep]);slack=min(slack,max(sep))
    log('all 81 patterns removed, minimum slack',slack/U)

def gaps(coeff=4, limit=333):
    # All odd jets are a priori unknown, except where the negative part fixes them.
    def H(f):
        out=Counter()
        for i,t in f.items():
            out[2*i]+=t
            if i%2==0:out[i//2]+=2*t
        return dict(out)
    f={32:1,8:3,2:coeff}
    for x in range(-2,3):
        y=[1,x]
        for _ in range(6):y.append(x*y[-1]-2*y[-2])
        assert not sum(t*y[i.bit_length()-1] for i,t in f.items())
    assert H(f)=={64:1,16:5,4:10,1:8}
    assert H(H(f))=={128:1,32:7,8:20,2:28}
    w=(32,64,40,74,128);mons={}
    for a in itertools.product(*(range(1+376//d) for d in w)):
        j=sum(i*t for i,t in zip(a,w))
        if j<=376:mons.setdefault(j,[]).append(a)
    assert sum(not (i in mons) for i in range(1,376))==266
    ans=[]
    for k in range(1,64,2):
        base=[row for start,row in zip((33,63,9,3,127),sp.eye(5).tolist()) if k<start]
        if len(base)==5:continue
        for d,V in sorted(mons.items()):
            if d<=k or not all(d-i in mons for i in range(2,k,2)):continue
            new=[[v-u for v,u in zip(a,V[0])] for a in V[1:]]
            for row in new:
                if sp.Matrix(base+[row]).rank()>len(base):base.append(row)
            if len(base)==5:break
        assert len(base)==5 and d-k<=limit
        ans.append((d-k,k,d))
    assert max(ans)==(333,27,360)
    bounds=[]
    for odd in range(1,334,2):
        nums=[True]+[False]*700
        for n in range(1,701):nums[n]=any(nums[n-t] for t in (32,40,74,odd) if n>=t)
        assert all(nums[-32:])
        bounds.append((nums.count(False),max((j for j in range(701) if not nums[j]),default=0)))
    assert max(bounds)==(322,643) and max(t[1] for t in bounds)==643
    log('principals: largest forced odd bound',max(ans),'max genus / final gap',max(bounds))


def horizontal(cap=4915):
    # Zeta derivative and elementary companion constants. psi(3/2)<.13,
    # psi(w) shifted by 12 bounded by log(53)+1/13.5 on the large interval.
    H=2048
    dz=sum(lni(i)/(i*i) for i in range(1,H+1))+(lni(H)+1)/H
    ze=sum(ONE/(i*i) for i in range(1,H+1))
    assert (dz/ze).hi()*100<58*U
    assert (3*lni(P)-5*LNPI+5*rat('.13')+rat('5.8')).hi()<33*U
    assert (3*lni(P)-5*LNPI+5*(lni(53)+rat('.075'))+rat('5.8')).hi()<53*U
    assert 204*53*10<22*cap
    g=PI*83/2-rat('1.43')*38*53/30
    assert g.lo()>34*U
    assert (18*P*205*100000*ball(-34).exp()).hi()*8<U
    assert (18*P*205*68**3*ball(-102).exp()).hi()*10**20<U
    log('horizontal selected 68..98; zeros below',cap,'residue > 78 /',cap)


def signs(switch=1):
    # tau=(1+sqrt(5))/2; distinguish local equality from analytic equivalence.
    def mul(x,y):
        a,b=x;c,d=y;return a*c+b*d,a*d+b*c+b*d
    def sub(x,y):return tuple(a-b for a,b in zip(x,y))
    def sym3(x):return sub(mul(mul(x,x),x),mul((2,0),x))
    x=(0,-1);y=(switch,-switch)
    assert sym3(x)==(-1,0) and sym3(y)==(1,0)
    assert sub(mul((-2,0),x),mul((2,0),y))==(-2,4)
    # One local diagnostic: Sym^3 with its projective square twists.
    assert mul(sym3(x),sub(mul(x,x),(1,0)))!=(0,0)
    for trace in (x,y):
        u,v=(1,0),trace
        for m in range(2,26):
            u,v=v,sub(mul(trace,v),u)
            if m%2 and (m+1)%5 in (0,1,4):assert v[1]==0
    # Finite example of equal moments on disjoint rational sample sets.
    for sign in (-1,1):
        nodes=[Q(i*99,600)+Q(1,200)+sign*Q(1,1000) for i in range(7)]
        T=sp.Matrix([[t**j for t in nodes] for j in range(7)])
        ref=sp.Matrix([Q(1,i+1) for i in range(7)]);W=T.inv()*ref
        assert all(w>0 for w in W) and T*W==ref
    log('opposite cubic traces, positive changes, matched rational moments')

REJECTED=0


def reject(fun,*args):
    global REJECTED
    try:fun(*args)
    except AssertionError:REJECTED+=1;return
    raise ArithmeticError('mutation accepted: '+fun.__name__)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--task',choices=['all','formal','modular','contour'],default='all')
    p.add_argument('--level',type=int,choices=sorted(FREY))
    p.add_argument('--selftest',action='store_true');args=p.parse_args()
    if args.task in ('formal','all'):
        gaps();signs();horizontal()
        if args.selftest:
            reject(gaps,3);reject(gaps,4,332);reject(signs,-1);reject(horizontal,4900)
    if args.task in ('contour','all'):
        A=binary(4000000);files=ensure_mom(A);vproof(A,files)
        obs=fvalues();outer();eliminate(obs)
        if args.selftest:
            reject(eliminate,[ball(sum(row))/SCALE for row in TESTS])
            bad=list(files);bad[0]=bad[1];reject(lambda:next(bins6(bad)))
    if args.task in ('modular','all'):
        for n in ([args.level] if args.level else sorted(FREY)):build(n,args.selftest)
    log('PASS',args.task,'rejected mutations',REJECTED)


if __name__=='__main__':main()
