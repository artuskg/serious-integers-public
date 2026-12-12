#!/usr/bin/env python3
"""Post-disclosure W1 certificates. Linux: Python >=3.11, NumPy, GP, clang, ld.
Run with -B and --selftest. No network, data files, or floating solver required.
Use --exact for the rational LP, squared projection and zonotope diagnostics.
The integer symbol engine and LP basis decoder below adapt the disclosed H4
Mode 2 implementation (source digest in the companion note). No sealed inputs.
Curves and their degree labels are the round-2 period computations; degree
reconstruction is NOT a part of the mass check. For the three new full solves
we certify the response gcd independently by an integer lift and dual row.
Arithmetic: use the MINUS quotient of the relative Manin symbols. At squarefree
level all cusps are rational; the boundary has zero minus part. This leaves a
single full Hecke module for weight two (Eichler-Shimura), not a new quotient.
For any vector h and functional l, (l(T_n h))_n is a cusp row by the perfect
T_n <-> a_n Hecke pairing: a_1(T_n f)=a_n(f), and an operator pairing to zero
with every f kills all Fourier coefficients by commutativity. Rank equal to
the genus by the Sturm index therefore proves the reconstructed rows include
ALL old degeneracies, even when a single good eigenpacket has multiplicity.
We isolate a one-dimensional simultaneous good eigenspace using exact kernels;
its annihilator produces precisely the complementary spectrum, since the good
operators are self-adjoint on cusp forms. U_p is included in every expansion.
"""
import argparse
import ctypes as ct
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import ceil, gcd, isqrt, lcm, prod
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


def params(row):
    N = row['N']
    ps = list(factors(N))
    assert prod(ps) == N and N % 6 == 0  # e_2=e_3=0: 3 and 2 respectively
    I = prod(p+1 for p in ps)
    assert I % 12 == 0
    d = 1 + I//12 - 2**(len(ps)-1)
    b = I//6
    j = 0
    while 8*j**3 < (N-1).bit_length()**2:
        j += 1
    m, M = row['M_0'],row['M_1']
    assert m == max(2*b,4*d) and (M-1)**3 < N**4 <= M**3
    assert row['K_1'] == row['s'] == 2**j
    assert row['K_0'] == (isqrt(m-1)//2+1)*row['s']
    return N,ps,I,d,b,m,M


def frey(N, abc, M):
    a,b,c = abc
    assert a+b == c and gcd(a,b)==1 and a*b*c % 32 == 0 and prod(factors(a*b*c))==N
    A = next(x for x in (a,b,-c) if x%2)
    B = next(x for x in (a,b,-c) if x%2==0)
    if A % 4 == 1:
        A,B = -A,-B
    assert A%4 == 3 and B%32==0 and abs(A*B*(A+B))==a*b*c
    # y^2+xy=x^3+u*x^2+v*x after scaling the original x by 4, y by 8
    # and completing the square. Unit c4 at every bad prime proves minimal
    # multiplicative reduction; use the signed split tangent test also at 2.
    u,v = (B-A-1)//4, -A*B//16
    b2,b4,b8 = 1+4*u, 2*v, -v*v
    c4,disc = b2*b2-24*b4, -b2*b2*b8-8*b4**3
    assert c4==A*A+A*B+B*B and disc*256==(a*b*c)**2
    assert prod(factors(disc))==N and gcd(c4,N)==1
    out = [0]+[1]*M
    for p in sieve(M)[1]:
        if p == 2:
            t = 1 if (B-A-1)%8 == 0 else -1
            assert t == 2 - sum((y*y+x*y-x**3-u*x*x-v*x)%2==0
                                for x in range(2) for y in range(2))
        else:
            chi = [-1]*p
            chi[0] = 0
            for j in range(1,(p+1)//2):
                chi[j*j%p] = 1
            t = -sum(chi[x*(x-A)*(x+B)%p] for x in range(p))
            if N%p==0:
                assert t==chi[(B if A%p==0 else -A if B%p==0 else A)%p]
        if N%p==0:
            assert abs(t)==1
        else:
            assert t*t<=4*p and (p+1-t)%4==0
        pp,prev,cur = p,1,t
        while pp<=M:
            for k in range(1,M//pp+1):
                if k%p:
                    out[k*pp]*=cur
            prev,cur = cur,t*cur-(p*prev if N%p else 0)
            pp*=p
    return out[1:]


def gp(code):
    # No rc file or stored data. Input is generated here from integer matrices.
    prelude = '''rows(A)=vector(matsize(A)[1],i,Vec(A[i,]));
fracmat(A)={my(q=denominator(A)); [rows(q*A),q]};
'''
    out = subprocess.run(['gp','-fq','-s','1024M'],input=prelude+code+'\n',
                         text=True,capture_output=True,check=True)
    if out.stderr or not out.stdout.strip():
        raise ArithmeticError(out.stderr[:1600])
    return json.loads(out.stdout)


def mat(a):
    assert a.ndim==2 and a.dtype in (np.int64,np.int32,object)
    return '['+';'.join(','.join(map(str,v)) for v in a.tolist())+']'


def arr(x):
    return np.array(x,dtype=np.int64)


def numden(pair):
    n,q = pair
    assert type(q)==int and q>0 and all(type(i)==int for row in n for i in row)
    return np.array(n,dtype=object),q


def solve(A,b):
    n,q = numden(gp(f'print(fracmat(matsolve({mat(A)},{mat(b)})))'))
    assert np.array_equal(A@n,b.astype(object)*q)
    return n,q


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


def symbols(row):
    N,ps,I,d,B,m,M = params(row)
    sp,primes = sieve(M)
    ix,P,den,lifts = manin(N,ps,I,d)
    assert ct.sizeof(ct.c_int)==4 and M*N < 2**26 and 2*(M+1)*64 < 2**31
    # In the CF loop every denominator <= M*N; length <= 2*26+2 by Euclid.
    log(N,'Manin',I,d,'projection denom/height',den,mx(P))
    action = path_kernel()
    def prime(p,cols):
        raw = np.zeros((len(cols),I),dtype=np.int32)
        for i,j in enumerate(cols):
            action(N,p,*lifts[j],ix,raw[i])
        return mm(raw,P).T.copy()  # den*T_p
    lim = max(isqrt(M),B,max(ps))
    H = {p:prime(p,range(d)) for p in primes if p<=lim}
    # Exact commutation controls, including all bad operators.
    for p in ps:
        for T in H.values():
            assert np.array_equal(mm(H[p],T),mm(T,H[p]))
    assert mx(np.stack(list(H.values()))) < 2**26
    def expand(v,L):
        X = np.zeros((L+1,d),dtype=np.int64)
        X[1] = v*den
        js = np.flatnonzero(v).tolist()
        for n in range(2,L+1):
            p = sp[n]
            k = n//p
            if n==p:
                X[n] = mm(H[p],v) if p in H else mm(prime(p,js),v[js])
            else:
                z = mm(H[p],X[k])
                assert not np.any(z%den)
                X[n] = z//den
                if N%p and k%p==0:
                    X[n] -= p*X[k//p]
            assert mx(X[n])<2**29
        return X[1:].T.copy()
    # A cyclic test by the Sturm index; search only proposes the vector.
    rng = np.random.default_rng(N)
    v = np.zeros(d,dtype=np.int64)
    best = 0
    for it in range(80):
        w = v.copy()
        j = it if it<min(12,d) else int(rng.integers(d))
        w[j] += int(rng.integers(1,6)) if it else 1
        short = expand(w,B)
        rank = modrank(short)
        if rank>best:
            v,best = w,rank
            log(N,'cyclic trial',it,'rank',rank,'support',np.count_nonzero(v))
        if rank==d:
            break
    assert best==d
    X = expand(v,M)
    assert np.array_equal(X[:,:B],short)
    log(N,'full coefficients',X.shape,'height',mx(X))
    return X,H,den


def eigenslice(T,L):
    op = T@L
    K = np.array(gp(f'print(rows(matker({mat(op)},1)))'),dtype=object)
    assert K.size and not (op@K).any()
    U = L@K
    return U//gcd(*U.ravel())


def complement(X,t):
    # Use t's largest coordinate for stability of the numerical LP proposal.
    j = int(np.argmax(abs(t)))
    assert mx(t)*mx(X)<2**60
    C = np.delete(X*t[j,0]-t*X[j],j,axis=0)
    C //= np.gcd.reduce(C,axis=1)[:,None]
    return C


def isolate(row,abc,X,H,den,r):
    N,ps,I,d,B,m,M = params(row)
    a = frey(N,abc,M)
    L = R = eye(d).astype(object)
    for p in sorted(H):
        if N%p:
            op = H[p]-a[p-1]*den*eye(d)
            R = eigenslice(op,R)
            L = eigenslice(op.transpose(),L)
            if R.shape[1]==L.shape[1]==1:
                break
    assert L.shape==R.shape==(d,1)
    y = L.transpose()
    for p,T in H.items():
        assert np.array_equal(T@R,R*(a[p-1]*den))
        assert np.array_equal(y@T,y*(a[p-1]*den))
    # Check the orbit on every index, including every large prime (calculated
    # on h only) and composite. y(t) is the normalized target coordinate.
    alpha = (y@X[:,:1])[0,0]
    assert alpha and (y@R)[0,0] and (y@X).tolist()==[[alpha*x for x in a]]
    # r is only a proposal for the scale here. The direction is intrinsic.
    num, div = R*(r*alpha), (y@R)[0,0]
    t = arr(num//div)
    assert np.array_equal(t.astype(object)*div,num)
    return a,complement(X,t),t.ravel()


def fracrow(numer,den):
    return [Q(int(v),int(den)) for v in numer.ravel()]


def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True) if x and y),0)


def lp(C,a,signs,rows):
    d,M = C.shape
    cols = np.flatnonzero(signs==0).tolist()
    assert len(cols)+len(rows)==d
    basis = np.column_stack((C[:,cols],eye(d)[:,rows]))
    nb,db = solve(basis,-mm(C,signs)[:,None])
    basic = fracrow(nb,db)
    assert all(x==0 for x in basic[len(cols):])
    x = list(map(int,signs))
    for j,t in zip(cols,basic):
        x[j] = t
    coeff = arr([a[i] for i in cols]+[0]*len(rows))
    w,q = solve(basis.T,coeff[:,None])
    v = fracrow(w.T@C,q)
    D = Q(dot(a,x))
    assert max(map(abs,x))<=1 and D>0 and sum(abs(u-y) for u,y in zip(a,v))==D
    return x,v,D


def zone(a,x,v,D):
    I=[i for i,t in enumerate(a) if t];J=[i for i,t in enumerate(a) if not t]
    s=[(t>0)-(t<0) for t in a];S=sum(map(abs,a))
    B=sum(s[i]*v[i] for i in I);Z=sum(abs(v[i]) for i in J)
    H=2*sum(max(0,s[i]*v[i]-abs(a[i])) for i in I)
    loss=sum(abs(a[i])*(1-s[i]*x[i]) for i in I)
    off=sum(x[i]!=s[i] for i in I);free=sum(abs(x[i])<1 for i in J)
    assert S-D==loss==B-Z-H and max(map(abs,x))<=1
    if D==S:assert not off
    else:assert B>Z
    return len(J),off,free,B,Z,H

ROWS = (
    (3, 2534, 7, 32761, 49500),
    (9, 1110, 37, 32768, 49280),
    (10, 1110, 640, 729, 1728),
    (11, 1218, 343, 59049, 120960),
    (15, 2730, 7168, 78125, 430080),
    (16, 2730, 1, 4095, 8192),
    (17, 2730, 875, 2197, 6912),
    (18, 4290, 121, 255879, 1161216),
    (19, 4290, 507, 32768, 168960),
    (20, 4290, 64, 6591, 13824),
    (21, 53130, 121, 48234375, 1579253760),
    (22, 53130, 15625, 48384, 3833856),
    (23, 39270, 33, 2000000, 18579456),
    (24, 39270, 32768, 859375, 61501440),
    (25, 39270, 7168, 46875, 1327104),
)
H4 = ((101,210,5,1024,96), (102,210,7,128,48), (103,330,25,704,192),
      (104,330,9,55,32), (105,690,23,2025,1792), (106,690,96,529,384),
      (107,714,289,6272,3840), (108,714,9,119,192))
# Round-2 W0 mass, W1 mass, and all-cusp mass at kappa=1/3 (labels, not set).
MASSES = {3:(14219,1580011,9003),9:(9491,400141,4366),10:(7753,338033,3722),
    11:(10675,506220,5174),15:(36624,1904690,14100),16:(31750,1627458,11722),
    17:(36910,1924588,14880),18:(68388,4730047,26862),19:(55944,3898261,21788),
    20:(70512,4859995,27932),21:(2991530,622718744,1064133),
    22:(3165104,658698774,1127689),23:(1920636,338108490,677299),
    24:(2073936,365041224,728253),25:(1912438,338214862,676549)}


def window(N):
    l,h = 0,N*N
    while h-l>1:
        m = (l+h)//2
        if m**3<N**4:
            l=m
        else:
            h=m
    j=0
    while 8*j**3<(N-1).bit_length()**2:
        j+=1
    return h,1<<j


def check_mass(i,N,r,M,K,z):
    assert (M-1)**3<N**4<=M**3 and (M,K)==window(N)
    assert tuple(z)==MASSES[i] and r<=K*z[1]
    assert (z[1]<r)==(i==21)
    if i==21:
        assert 2*z[1]<r<=3*z[1] and 1484*z[2]<r<=1485*z[2]


def mass(test):
    for i,N,a,b,r in ROWS:
        c=a+b
        A=next(x for x in (a,b,-c) if x%2)
        B=next(x for x in (a,b,-c) if not x%2)
        if A%4==1:
            A,B=-A,-B
        assert gcd(a,b)==1 and A%4==3 and not B%32
        assert prod(factors(a*b*c))==N and gcd(A*A+A*B+B*B,N)==1
        M,K=window(N); m=prod(p+1 for p in factors(N))//3
        ds=[d for d in range(1,N+1) if N%d==0]
        labels=[d*j for d in ds for j in range(1,d//3+1)]
        code=(f'E=ellinit([1,{(B-A-1)//4},0,{-A*B//16},0]);a=ellan(E,{M});'
              f'print([ellglobalred(E)[1],sum(i=1,{m},abs(a[i])),sum(i=1,{M},abs(a[i])),'
              f'sumdiv({N},q,sum(j=1,q\\3,abs(a[j]))),sumdiv({N},q,abs(a[q]))])')
        conductor,*z,check=gp(code)
        assert conductor==N and check==len(ds)
        check_mass(i,N,r,M,K,z)
        log('mass',i,N,r,M,K,z,'labels/unique',len(labels),len(set(labels)),
            'ceilings',[(r+s-1)//s for s in z])
        if i==21:
            assert (M,K,len(labels),len(set(labels)))==(1997346,16,55280,39743)
            if test:
                rejects(check_mass,i,N,r,1987510,K,z)
                rejects(check_mass,i,N,r,M,2,z)
                rejects(check_mass,i,N,r,M,K,[z[0],z[1]+1,z[2]])
                rejects(check_mass,i,N,r,M,K,[z[0],z[1],z[2]-1])
    return len(ROWS)


def projection(C,a):
    # w_n=n/M on the top half, zero elsewhere; n is 1-based.
    M=len(a); j=(M-1)//2; W=C[:,j:]
    h,q=solve(mm(W,W.T),mm(W,arr(a[j:]))[:,None])
    res=arr(a[j:]).astype(object)*q-(h.T@W).ravel()
    energy=Q(sum(x*x for x in res),M*q*q)
    peak2=Q(mx(res)**2,M*q*q)
    assert energy>=peak2>0
    return energy,peak2,Q(M,2)*energy**2/peak2,j+1+int(np.argmax(abs(res)))


def integral(X,C,t,a,r,b,q,u,bound):
    d,M=X.shape
    assert len(u)==M and len(b)==d and all(type(x)==int for x in b+u)
    assert type(q)==int and q>0 and max(map(abs,u))==bound
    assert dot(b,t.tolist())==q and dot(a,u)==r
    u=arr(u)
    assert np.array_equal(mm(X,u),t) and not mm(C,u).any()
    if max(map(abs,b))*mx(X)*d<2**61 and q<2**61:
        assert not (mm(arr(b),X)%q).any()
    else:
        assert not ((np.array(b,dtype=object)@X)%q).any()


def pin(digest,D,E,p2,l2):
    assert sha256(('\n'.join(map(str,(D,E,p2,l2)))).encode()).hexdigest()==digest


def rejects(fn,*args):
    try:
        fn(*args)
    except AssertionError:
        return
    raise RuntimeError('mutation escaped: '+fn.__name__)


def check_level(N,test,exact):
    cert=decode(); M,s=window(N); m=prod(p+1 for p in factors(N))//3
    row=dict(N=N,s=s,K_1=s,K_0=s*(isqrt(m-1)//2+1),M_0=m,M_1=M)
    X,H,den=symbols(row)
    count=0
    for i,n,c,e,r in H4+ROWS:
        if n!=N:
            continue
        a,C,t=isolate(row,[c,e,c+e],X,H,den,r)
        signs,rows,digest,*extra=cert[str(i)]
        assert len(signs)==M and all(type(t)==int and abs(t)<=1 for t in signs)
        assert all(type(t)==int and 0<=t<len(C) for t in rows)
        x,v,D=lp(C,a,arr(signs),rows)
        J,off,free,B,Z,O=zone(a,x,v,D); S=sum(map(abs,a))
        assert (S==D)==(i==105)
        E,p2,l2,j=projection(C,a)
        pin(digest,D,E,p2,l2)
        height=None
        if i<100:
            assert MASSES[i][1]==S and 100*D>99*S and r<D
            (b,q),u=extra; height={9:2,10:1,11:2}[i]
            args=(X,C,t,a,r)
            integral(*args,b,q,u,height)
            if test:
                bad=u.copy();bad[0]+=1
                rejects(integral,*args,b,q,bad,height)
                rejects(integral,*args,b,q,[Q(1,2)]+u[1:],height)
                rejects(integral,*args,b,q+1,u,height)
                rejects(integral,X,C,t*2,a,r,b,q,u,height)
                # Change a response-preserving coordinate in the zero set.
                bad=u.copy(); j0=a.index(0);bad[j0]+=1 if bad[j0]<=0 else -1
                assert dot(a,bad)==r and X[:,j0].any()
                rejects(integral,*args,b,q,bad,height)
        if test:
            rejects(pin,digest,D,E,p2+1,l2)
            bad=x.copy(); bad[0]=x[0]-Q(1,2)
            rejects(zone,a,bad,v,D)
            rejects(zone,a,x,[0]*M,D) if D<S else rejects(zone,a,x,v,D-1)
        log('matrix',i,N,'S',S,'D',float(D),'D/S',float(D/S),'h',float(r/D),
            'height',height,'J,off,free',J,off,free,'B,Z,B-Z,O',
            *(float(t) for t in (B,Z,B-Z,O)), 'energy,peak,n,lower',
            float(E),float(p2)**0.5,j,float(l2)**0.5)
        if exact:
            log('exact',i,'D,B,Z,O,E,peak^2,lower^2',D,B,Z,O,E,p2,l2)
        count+=1
    return count


def arithmetic(test):
    # Coefficients of the square of Euler's product at (13^j-1)/12.
    T=(13**6-1)//12
    p={k*(3*k-1)//2:(-1 if k%2 else 1) for k in range(-T.bit_length()*50,T.bit_length()*50+1)
       if k*(3*k-1)//2<=T}
    assert isqrt(T)+1<T.bit_length()*50
    for j in range(7):
        n=(13**j-1)//12
        assert abs(sum(v*p.get(n-i,0) for i,v in p.items()))==j+1
    U=arr([[-2,2],[-1,0]]); W=arr([[0,1],[1,0]])
    Z=U+2*eye(2)-2*W
    assert not Z[0].any() and Z[1].any()
    # Rigorous rational safety roundings: pi, sqrt(3) and Taylor on [0,12].
    pi=Q(31415926535,10**10); rt=Q(17320508075,10**10)
    assert rt**2<3<(rt+Q(1,10**10))**2
    def expneg(x):
        s=t=Q(1)
        for j in range(1,81):
            t*=(-x)/j; s+=t
        return s+t*(-x)/81,s
    small,large=expneg(2*pi*(rt-1)/3)
    lo=1-3*large
    hi=1-3*expneg(2*(pi+Q(1,10**10))*(rt+Q(1,10**10)-1)/3)[0]
    assert Q(35247,100000)<lo<hi<Q(35248,100000)
    assert Q(3427,10000)**2<lo/3<hi/3<Q(343,1000)**2
    assert 1-expneg(4*pi*(rt/2-Q(1,11)))[1]-3*large>Q(3524,10000)
    if test:
        rejects(pin,'0'*64,Q(1),Q(1),Q(1),Q(1))


def main():
    from concurrent.futures import ProcessPoolExecutor
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exact',action='store_true')
    parser.add_argument('--selftest',action='store_true')
    parser.add_argument('--workers',type=int,choices=range(1,5),default=3)
    opt=parser.parse_args(); arithmetic(opt.selftest)
    levels=[1110,1218,714,690,330,210]
    with ProcessPoolExecutor(max_workers=opt.workers) as ex:
        runs=[ex.submit(check_level,n,opt.selftest,opt.exact) for n in levels]
        mass_count=ex.submit(mass,opt.selftest)
        assert sum(t.result() for t in runs)==11 and mass_count.result()==15
    log('PASS: 15 masses; 11 complete-space LPs, zonotopes and projections;',
        '3 independent primitive responses; selftest =',opt.selftest)


def decode():
    # For each ID: nonbasic signs, auxiliary rows, exact-stat digest;
    # stress cases also carry [b,q] and the integral lift. Data, not code.
    import base64,zlib
    return json.loads(zlib.decompress(base64.b64decode(PAYLOAD)))


PAYLOAD=b'''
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
xFin2ONQgrxe21dsXEOdzk1Txkbi9PY4xTAoaxiooOcSKiT4cPrFUU144pHTEoqgKcRY4tI4N1RDk5iQwbCWzWAF/wR5wkA2fRza
MT7oQbFmBYZQjVNtasQaywezxFls8eagZPBUHPi4tkNrX2ybaUo3+DO0SmiPMI1NC8RZhJbYg9xbMxqN90o7+xCvEICwUME7YRr2
ZvZD7Jr+DZ5rvLBdtMRcQ8+ERhrbOQex43DjeUHGsBhDbaotFMfFBwiz1ByAYWuMvl5kNt4abFDXP4KgYT7G8GKOMLU31ye/cVav
byt+h/e8unP5z29LF0K/8YffPNaubnN++6s///HuF5atw48rPCyjHP/2hir9FduRMu/AJm8e3nn5FWX9XVvvYTFvt1+uPuxv+wr9
uFx27XQ5nMTVyrtPSv7UffsVQxy27m9q3e++WA4L9OPZpsftjBpHeomsm+3wLSMezjJ9f7IBKyfvGLeSnUfnUR0O60tRugMrKoep
l6gnjPGh2+SLTKbDcQnPtpL/J/5mSXTghy+KZy/vSApgjnMHWeBn+MIsVTCFP0ne9rndWfrqsyyds15v3+Usv6e6Sttxz8aw7xVJ
CybqRT+GojJTOaVeJL1x/59yk+8a2dHHz+IEtfN3l7+ZeDc65/IxEb/pV85buvIFey3pv8oXSY+VLz4IvPkv4cfzevNvWdbnWQz6
obfXq3eh1d9rauy8cfyEM/IxCtyY/e4oluU7idHf/3PHDf9dTy73I1H5WkrfTDy/uTX5fjr3u+23/Kib/2W2+wDZ/ufsYbnNost/
ny9Q/teE+MfG/NPp94/USuXnCH/ck59j+GH377Mq+2Gs/3Kd9HPCX0Xp8qOV/pdzBD9y9nOEPz8/3t3Pz8/Pz8+PufrZ8M/PT0Lp
5+fn5+fn5+fn5+fnJyT8ofPPzw+df35+fn5+fn5+fn5+fuzgz8/Pz8/PT+b75+fn54ehfyz/z8/Pz48c/fz8GKSfn5+fn5+fn5+f
n5+fn5+fn59/ws8ffwy/lfLbv37/HV0GRO6Az65Eoxf/9i4g8QFdpsevUk6vmAI34GVXFXYuoLJ0W/l1KeSGOMMXjhdyS3p6kRa7
Td7I9biG70uVbgvFtzuBy38s/S98AuL9qvS6YeHqLHjjpxFpwBdi5rdmoaOll6kLV+igK+yN34Mn3laenVt20ZnT+1DTm47pfWT5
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
x6enp+VxfZz89eHx9fFxXOv22/D771aXfW9vXUbfhuLzNNZhLtNch9XXfVwGW/a6Ltuwz9vm+xa/2NZp2abBVp+8+jD7su77Nox1
273UYYw/TvH1eZq3tQ5ljucsHu+o47RPvtShzvHMOZ5QpnFcp/anZStzvNNqWdp6t8HGyae9+DLEZ4uXbRumfdx9m7ZhHddyWUnZ
1nku6zSUMd46X742rms8P/64Lkv1+FTxWO7ethLbq/GQ+Liv8+7THJ+q0xKrHfdl2Mu8Lr76MLbPzR5Lj6fHn7ahbj6v49bWtyzL
trRt2ljrFBsK0sQ6xrLEE2Oz81qmJRayzstUpnjVts21bmt71TyVPYjV9rttYyPa1qgSL17GRtD41zpNjVSlzqVsvxY4bz6Nc/E4
gSlovc2XL62x8K0uQxxGrH8LapY5llqneHw8uZEsaFdrEDQ+Ng1xVCVOOog9lXlfpzWoHQ9eaqwnTqS2nQflhilWsqxL0GP2vdQx
VjZsZVmrj3HWsfsxTjBIssTrl3luix2XOsaCL+uatiX+Fce/x0HOZdzjzfHBspXaTqkse6P2MqxTXcZp2tov4zHBdltwUg0m3BqH
TLH++GdpPFIbVbyd/zzGuW2NfrEOr7UR9UKF+PEhthDfb49sZxuEbmc/1y244cKH076GSMRrGpfXGv8zTLHjMfgrtrPFacYuh21q
BI/PxQ7nOVYVDB0sEgzaNhCMu7VXxwqCyFPjuK39ZZlLk5RGstIOKKi2BvfWEIMxfnnZScjAUto5T0HreWpHFsuuexx+rC6eGgcY
u4zPeNAjWCckM845+GiI4w/OGhs7efDetoYwxi/Hdk7td8EUU+O7WP06LqWdo43zGtJVY4VlWtuag1rxkT3IH0cadPO6jcGawQ+x
hj2EOSR7rktpPLI0Yv3afEhTECLOZAlOjj1PjYFC6i68tzdRDzo3YV3jb6Emtm2PPe+x85CYIHqT8zmOYyqlvSK+G4IX+4xPXVY7
rME7a/yxqZhg2vhy7K2tMrRbcPC+rHEmjbwhbOO0lZC9KdhxDZaKvYXkx2fXeHNwYRA2VEYQJFgydhWSUOIX0xyUifWG7mj7HGq8
eb9sfQ4WjtftjTu8yfDYOG6J04z9TBfB9lhUnEuc49TEfgnmmxvDx0vbMku5LHIM0ZuamJVgt2DBJgtLU2qhsOJTW8htO+TQCPG7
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
'''

if __name__=='__main__':
    main()
