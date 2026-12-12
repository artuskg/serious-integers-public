#!/usr/bin/env python3
"""Wave 20 R2: formal semigroups, modular polars, and binary coherence.
Standalone. Linux, Python 3.12, NumPy, SciPy, SymPy, GP, clang, ld, g++.
Run in a dedicated working directory. Intermediate arrays there are caches;
use a new directory to force an independent run. No network or source inputs.
Manin minus-symbol and packet routines adapted from the pinned R4/R5 engines;
recurrences here continue to ceil(N^1.5), not the earlier W1 window.
"""
import sys
import math
import itertools
from collections import Counter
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
    assert m==max(2*b,4*d) and (M-1)**2<N**3<=M**2
    assert row['s']==2**j
    return N,ps,I,d,b,m,M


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

def propose_basis(C,a):
    # Floating-point simplex is used ONLY to choose a candidate basis and signs.
    # No floating value enters the solution or the proof of optimality.
    from scipy.optimize._highspy import _core as hi
    from scipy.sparse import csr_matrix
    h = hi._Highs()
    d,M = C.shape
    for k,val in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),
                  ('primal_feasibility_tolerance',1e-9),('dual_feasibility_tolerance',1e-9)]:
        assert h.setOptionValue(k,val)==hi.HighsStatus.kOk
    A = csr_matrix(C,dtype=np.float64)
    assert h.addVars(M,-np.ones(M),np.ones(M))==hi.HighsStatus.kOk
    assert h.changeColsCost(M,np.arange(M,dtype=np.int32),-np.array(a,dtype=float))==hi.HighsStatus.kOk
    assert h.addRows(d,np.zeros(d),np.zeros(d),A.nnz,A.indptr,A.indices,A.data)==hi.HighsStatus.kOk
    h.run()
    assert h.getModelStatus()==hi.HighsModelStatus.kOptimal
    basis = h.getBasis()
    bs = hi.HighsBasisStatus
    labels = {bs.kLower:-1,bs.kUpper:1,bs.kBasic:0}
    signs = np.array([labels[s] for s in basis.col_status],dtype=np.int64)
    rows = [j for j,s in enumerate(basis.row_status) if s==bs.kBasic]
    return signs,rows


def divs(N):
    return [d for d in range(1,N+1) if not N%d]

@cache
def packets(N,m):
    # Rational coordinates of complete new Galois packets at every lower level.
    po=gp('''get(L,m)={my(h=mfinit([L,2],0),V,P,F);if(!mfdim(h),return([]));[V,P]=mfsplit(h);F=mfcoefs(h,m)*V;vector(#P,j,fracmat(matrix(poldegree(P[j]),m,i,r,polcoef(lift(F[r+1,j]),i-1))))};
''' + f'print(apply(L->get(L,{m}),divisors({N})))')
    out=[]
    for L,blocks in zip(divs(N),po,strict=True):
        for c,(F,q) in enumerate(blocks):
            F=arr(F)
            assert F.shape[1]==m and F[0,0]==q and not F[1:,0].any()
            for p in factors(L):
                assert abs(F[0,p-1])==q and not F[1:,p-1].any()
            if len(F)==1:assert q==1
            for t in divs(N//L):out.append((L,c+1,t,F,q))
    return out

def sturm(N):
    ps=list(factors(N));I=prod(p+1 for p in ps)
    assert prod(ps)==N
    # exact genus, including elliptic points (use roots mod each prime)
    e2,e3=[prod(sum((x*x+b*x+1)%p==0 for x in range(p)) for p in ps) for b in [0,1]]
    num=12+I-3*e2-4*e3-6*2**len(ps)
    assert num%12==0
    return I//6,num//12

def slashed(N,Q,pkt,js):
    L,c,t,F,q=pkt
    sign=prod(-int(F[0,p-1])//q for p in factors(gcd(Q,L)))
    b=Q//gcd(Q,L);v=t*b//gcd(t,b)**2
    a=np.zeros((len(F),len(js)),dtype=np.int64)
    nz=js%v==0
    assert mx(F)*N<10**8
    a[:,nz]=F[:,js[nz]//v-1]*v*sign
    return a

LEVELS=(37,66,70,110,210,330,690,1110,1218)
FREY={210:[(5,1024,96),(7,128,48)],330:[(25,704,192),(9,55,32)],690:[(23,2025,1792),(96,529,384)],1110:[(37,32768,49280),(640,729,1728)],1218:[(343,59049,120960)]}

def build(N):
    path=Path(f'mod{N}.npz')
    if path.is_file(): return np.load(path,allow_pickle=False)
    B,g=sturm(N); M=isqrt(N**3-1)+1
    data={}
    if N not in FREY:
        pkts=packets(N,M); X=np.vstack([slashed(N,1,r,np.arange(1,M+1)) for r in pkts]); j=k=0
        for L,c,t,F,q in pkts:
            if L==N and len(F)==1:
                data['a'+str(k)]=X[j];data['C'+str(k)]=np.delete(X,j,axis=0);k+=1
            j+=len(F)
        assert j==g and k>0
    else:
        s=1
        while 8*(s.bit_length()-1)**3<(N-1).bit_length()**2: s*=2
        m=max(2*B,4*g); row=dict(N=N,M_0=m,M_1=M,K_0=s*(isqrt(m-1)//2+1),K_1=s,s=s)
        X,H,den=symbols(row)
        for k,(c,e,r) in enumerate(FREY[N]):
            L=R=eye(g).astype(object)
            A=next(v for v in (c,e,-c-e) if v%2); T=next(v for v in (c,e,-c-e) if not v%2)
            if A%4==1: A,T=-A,-T
            assert A%4==3 and not T%32
            a=arr(gp(f'E=ellinit([1,{(T-A-1)//4},0,{-A*T//16},0]);if(ellglobalred(E)[1]!={N},error("level"));print(ellan(E,{M}))'))
            for p in sorted(H):
                if N%p:
                    op=H[p]-a[p-1]*den*eye(g);R=eigenslice(op,R);L=eigenslice(op.T,L)
                    if L.shape==R.shape==(g,1): break
            assert L.shape==R.shape==(g,1)
            R=arr(R);L=arr(L)
            for p,W in H.items():
                assert np.array_equal(mm(W,R),R*(int(a[p-1])*den))
                assert np.array_equal(mm(W.T,L),L*(int(a[p-1])*den))
            y=mm(L.T,X)[0]; assert y[0] and np.array_equal(y,y[0]*a)
            data['a'+str(k)]=a; data['C'+str(k)]=complement(X,R)
    assert X.shape==(g,M) and modrank(X[:,:B])==g
    log('built',N,B,g,M,[(key,mx(a)) for key,a in data.items()]);np.savez(path,X=X,**data)
    return np.load(path,allow_pickle=False)


def formal():
    import sympy as sp
    M,D,H,L=4096,1024,1<<20,1365
    marked=list(sp.primerange(1024,L+1))[:41]+[int(sp.nextprime(L))]
    # The missing marked column in the rational prefix is y_0.
    marked=[marked[-1]]+marked[:-1]; assert len(marked)==42
    labels=[n for n in range(2,L+1) if n%4 and n not in marked]
    sf=[n for n in labels if sp.mobius(n)]; extra=[n for n in labels if not sp.mobius(n)]
    assert (len(sf),len(extra))==(791,191)
    idx={n:j+42 for j,n in enumerate(sf+extra)}; rad={n:sp.factorint(n) for n in labels}
    tag={}
    for j in (5,3,2,1):
        qs=[q for q in sp.primerange(196,2049) if L<q*j<=2048 and q not in marked]
        rows=[n for n in extra if n not in tag and not n%j and (j==1 or rad[n][j]<=2)]
        for q,n in zip(qs,rows):tag[n]=(j,q)
    assert len(tag)==191==len(set(q for j,q in tag.values()))
    X=np.zeros((D,M+1),dtype=np.int64); X[:,1]=1
    sel=[0,1,-1,2,-2,3,-3]
    for n in labels:
        for p,e in rad[n].items(): X[idx[n],p]=sel[e]
        if n in tag: X[idx[n],tag[n][1]]=1
    for j,p in enumerate(marked):
        X[1:,p]=int(j in (20,21,41)); b,i=divmod(j,21); s=2+20*b
        if i:X[s+i-1,p]+=1
        if i<20:X[s+i,p]-=2
    spf,ps=sieve(M)
    for n in range(2,M+1):
        p=spf[n]; k=n//p
        if k==1: assert mx(X[:,p])**2<=4*p
        else: X[:,n]=X[:,k]*X[:,p]-(p*X[:,k//p] if not k%p else 0)
    # First 1024 pivots, all the other columns in the prefix depend on earlier ones.
    pref=[i for i in range(1,L+1) if i%4];assert len(pref)==D and modrank(X[:,pref])==D
    for n in range(4,L+1,4):
        a=n; k=0
        while a%2==0:a//=2;k+=1
        for i in (0,1):
            u,v=1,i
            for h in range(2,k+1):u,v=v,i*v-2*u
            if not i:s0=v
            else:s1=v
        assert np.array_equal(X[:,n],s0*X[:,a]+(s1-s0)*X[:,2*a])
    assert max(pref)<2*next(j for j in range(1,L+1) if j>L//2)
    # Exact tag columns; Sylvester/Newton Boolean inversion.
    for n,(j,q) in tag.items():
        a=X[:,j*q]; assert np.count_nonzero(a)==1 and abs(a[idx[n]])==1
    core=X[1:42,marked]; assert np.array_equal(X[42:,marked],np.tile(core[0],(D-42,1)))
    assert abs(sp.Matrix(np.delete(core,0,axis=1)).det())==H+1
    assert abs(sp.Matrix(np.delete(core,21,axis=1)).det())==H
    rest=sorted(set(range(1,M+1))-set(marked))
    assert np.array_equal(X[:42,rest],np.tile(X[0,rest],(42,1)))
    # For the right inverse: target + marked entries already realize b_c on the padding.
    # Rows of U apply to input indexed by base core (0) and all 982 padding rows.
    U=np.zeros((982,983),dtype=np.int64); U[:,-982:]=eye(982)
    for n in sf:
        U[idx[n]-42,0]=int(sp.mobius(n))
        for m in sp.divisors(n)[:-1]:
            if m!=1:U[idx[n]-42,idx[m]-41]=int(sp.mobius(n//m))
    for n,(j,q) in tag.items():
        r=idx[n]-42; U[r,0]=-1
        for a in np.flatnonzero(X[idx[n],sf]): U[r]-=X[idx[n],sf[a]]*U[a]
        U[r]*=X[idx[n],j*q]
    anchors=sf+[math.prod(tag[n]) for n in extra]
    T=X[42:,anchors]
    assert not X[:42,anchors].any()
    assert np.array_equal(T[:len(sf),:len(sf)],arr([[int(a%b==0) for b in sf] for a in sf]))
    import scipy.sparse as ss
    W=ss.csr_matrix(T) @ U
    assert mx(T)*mx(U)*D<2**61 and np.array_equal(W[:,1:],eye(982)) and np.all(W[:,0]==-1)
    residual=list(set(rest)-set(anchors)-{1}); assert len(residual)==3071
    assert mx(X)*mx(U)*D<2**61
    B=ss.csr_matrix(U) @ X[[0]+list(range(42,D)),:][:,residual]
    assert mx(B)<H
    # Verify real core right inverse scaled by H^2 and exact height and phase witnesses.
    I=eye(42)*H**2
    def back(a,z):
        out=[z]
        for j in reversed(range(a,a+20)):
            v=out[-1]-I[j]+I[1]; assert not (v%2).any(); out.append(v//2)
        return out[::-1]
    zz=back(22,I[0]*0); yy=back(2,I[1]-I[0]-zz[0]); R=np.stack([I[0]]+yy+zz)
    assert abs(R).sum(1).max()==2*H**2 and np.array_equal(mm(X[:42,[1]+marked],R),I)
    for a,b,t in [(H+1,-H,0),(-1,1,-1),(1,0,-H)]:
        u=arr([t]+[w*2**j for w in (a,b) for j in range(21)])
        assert np.array_equal(mm(X[:,[1]+marked],u),eye(D)[0]*t)
    assert all(4*i not in pref for i in range(1,L//4+1)) and 32*2187-32-2187==67765
    assert mxrow(U)==16 and mx(B)==264
    assert np.array_equal(X[:,4],X[:,2]-2*X[:,1])
    assert len({32*i+2187*j for i in range(2187) for j in range(32) if 32*i+2187*j<=67765})==33883
    assert not any((67765-2187*j)%32==0 for j in range(67765//2187+1))
    # The leading three coefficients of the square of the first nongap
    # principal part cannot be completed by any regular terms.
    assert np.array_equal(X[:,8],-3*X[:,2]) and modrank(X[:,[1,2,3,5,6]])==5
    assert np.array_equal(H*(X[:,2]-X[:,4])+X[:,1]-sum(2**(j%21)*X[:,p] for j,p in enumerate(marked)),(2*H+1)*eye(D)[0])
    print('formal',len(pref),'tag counts',Counter(j for j,q in tag.values()),'right inverse',max(abs(U).sum(1)),'residual',mx(B),'marked last',marked[0])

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

# Enumerate every integral functional k in the projection of an l1 ball.
# Floating dual simplex proposes cuts only. A branch is lost ONLY to a
# homogeneous integer inequality k.w > R max|B.w| or global coordinate bounds.
ENUM=r'''
#include <cstdio>
#include <cmath>
#include <cassert>
#include <algorithm>
#include <cstring>
#include <cstdlib>
using namespace std;
using ll=long long;using i128=__int128;
const int D=445,M=580;
int m,d,A[M][D],h[D],k[D]; ll p,q,calls[D],cuts,steps,miss;
struct basis {int I[D],s[D];double W[D][D],v[D];} bases[D];
// W is the inverse of the active column matrix; s holds facet signs.
void refresh(basis& b,int n){for(int i=0;i<n;i++){b.v[i]=0;for(int j=0;j<n;j++) b.v[i]+=b.s[j]*b.W[j][i];}}
bool separate(const basis& b,int n){
 ll y[D],t=0,c=0; double f=0;for(int i=0;i<n;i++)f=max(f,abs(b.v[i]));if(!isfinite(f)||!f)return false;
 for(int i=0;i<n;i++){
   double g=b.v[i]/f;if(!(abs(g)<=1.01))return false;
   y[i]=llround(g*(1LL<<41));t+=y[i]*k[i];}
 if(t<=0)return false;
 for(int j=0;j<m;j++){
    i128 r=0;for(int i=0;i<n;i++)r+=(i128)y[i]*A[j][i];if(r<0)r=-r;
    if(r*p>=(i128)t*q)return false;
 }
 cuts++;return true;
}
bool pivot(basis &b,int n,int i,int direction){
 double len=1e99;int l=-1,s=0;double r[D];bool used[M]={};
 for(int j=0;j<n;j++)if(b.I[j]>=0) used[b.I[j]]=true;
 for(int j=0;j<n;j++)r[j]=direction*b.W[i][j];
 for(int a=0;a<m;a++)if(!used[a]||b.I[i]==a){
  double v=0,w=0;for(int j=0;j<n;j++){v+=A[a][j]*b.v[j];w+=A[a][j]*r[j];}
  if(abs(w)<1e-10)continue;int z=w>0?1:-1;double L=(z-v)/w;
  if(L<len){len=L;s=z;l=a;}
 }
 if(l<0)return false;
 b.I[i]=l;b.s[i]=s;
 double u=0;for(int j=0;j<n;j++)u+=b.W[i][j]*A[l][j];
 if(!(abs(u)>1e-12)) return false;
 for(int j=0;j<n;j++)b.W[i][j]/=u;
 for(int a=0;a<n;a++)if(a!=i){double z=0;for(int j=0;j<n;j++)z+=b.W[a][j]*A[l][j];
  for(int j=0;j<n;j++)b.W[a][j]-=z*b.W[i][j];}
 refresh(b,n);steps++;return true;
}
bool viable(basis& b,int n){
 for(int it=0;it<300;it++){
  double obj=0;for(int i=0;i<n;i++)obj+=k[i]*b.v[i];
  if(obj*q>p*0.999999&&separate(b,n))return false;
  int i=-1;double worst=-1e-16;
  for(int l=0;l<n;l++){double z=0;for(int j=0;j<n;j++)z+=b.W[l][j]*k[j];z*=b.s[l];if(z<worst){worst=z;i=l;}}
  if(i<0)return true;
  if(!pivot(b,n,i,-b.s[i])){miss++;return true;}
 }
 miss++;return true;
}
void dfs(int n,bool nz){
 ++calls[n]; if(n==d){ if(nz){for(int j=0;j<n;j++)printf("%d ",k[j]);puts("");fflush(stdout);}return;}
 basis &b=bases[n], &c=bases[n+1]; double u[D],center=0;
 for(int j=0;j<n;j++){
  u[j]=0;for(int l=0;l<n;l++)u[j]-=A[b.I[l]][n]*b.W[l][j];center-=u[j]*k[j];}
 for(int z=nz?-h[n]:0;z<=h[n];z++){
   k[n]=z;
   for(int j=0;j<n;j++){
    memcpy(c.W[j],b.W[j],n*sizeof(double));c.W[j][n]=0;c.I[j]=b.I[j];c.s[j]=b.s[j];c.v[j]=b.v[j];c.W[n][j]=u[j];}
   c.W[n][n]=1;c.I[n]=-1;c.s[n]=0;c.v[n]=0;
   if(!pivot(c,n+1,n,z>=center?1:-1))abort();
   if(viable(c,n+1))dfs(n+1,nz||z);
 }
}
int main(){assert(scanf("%d %d %lld %lld",&m,&d,&p,&q)==4);assert(d<D-1&&m<=M&&p>0&&q>0&&p<=q);
 for(int j=0;j<m;j++)for(int i=0;i<d;i++){
   assert(scanf("%d",&A[j][i])==1);assert(abs(A[j][i])<=100000000);
   h[i]=max(h[i],int((i128)abs(A[j][i])*p/q));assert(h[i]<=1000);}
 dfs(0,false);fprintf(stderr,"cuts %lld pivots %lld undecided %lld\n",cuts,steps,miss);
 for(int i=0;i<=d;i++)fprintf(stderr,"%lld ",calls[i]);fprintf(stderr,"\n");
}
'''


def enumerate_polar(B,r):
    name=Path('project_'+sha256(ENUM.encode()).hexdigest()[:12])
    if not name.exists():
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-x','c++','-','-o',str(name)],input=ENUM,text=True,check=True)
    src=f'{len(B)} {B.shape[1]} {r.numerator} {r.denominator}\n'+'\n'.join(' '.join(map(str,x)) for x in B)
    out=subprocess.run(['./'+str(name)],input=src,text=True,capture_output=True,check=True)
    log(out.stderr.splitlines()[0]);return [list(map(int,x.split())) for x in out.stdout.splitlines()]

# The projection is separated on the closed ball. To exclude an open ball with
# rational endpoint r, use a slightly smaller radius or verify boundary vectors.
def polar_value(B,k):
    from scipy.optimize import linprog
    m,d=B.shape
    res=linprog(np.ones(m*2),A_eq=np.c_[B.T,-B.T],b_eq=k,bounds=(0,None));assert res.success
    signs=np.flatnonzero(res.x>1e-13);ii=signs%m;s=1-2*(signs//m);assert len(ii)==d
    x,t=solve(B[ii].T,arr(k)[:,None]);y,q=solve(B[ii],arr(s)[:,None]);assert max(abs(B@y))[0]<=q
    v=Q(int(sum(abs(x.ravel()))),t);assert v==Q(int(arr(k)@y[:,0]),q)
    return v,ii,x[:,0],t

U32=[-138,-1505,385,-859,-635,-496,-1358,1128,-320,-60,1842,-1215,-1554,-657,-568,1478,1482,-653,-841,-134,-440,-598,-62,-161,-158,19,-29,59,69,6,36,15]

def ordered(B):return B[:,np.argsort(abs(B).max(0),kind='stable')]

def height_box(B,u):
    from scipy.optimize import linprog
    m,d=B.shape;Y=np.linalg.qr(B)[0]
    s=linprog([0]*d+[1],A_ub=np.c_[np.r_[Y,-Y],-np.ones(2*m)],b_ub=np.r_[-u,u],bounds=(None,None))
    assert s.success
    ii=np.argsort(abs(s.slack))[:d+1];J=ii%m;z=1-2*(ii//m)
    M=np.c_[B[J]*z[:,None],-np.ones(d+1,dtype=np.int64)]
    x,q=solve(M,-(z*u[J])[:,None]);v,_=solve(M.T,arr([0]*d+[-1])[:,None])
    lo=Q(int(abs((z*u[J])@v[:,0])),int(sum(abs(v[:,0]))))
    hi=Q(mx(B@x[:-1]+q*u[:,None].astype(object)),q)
    assert 0<lo<=hi and hi-lo<Q(1,10**7)
    if m==32:assert lo>Q(1315,1000)
    return lo,hi

def weight16():
    vals=[]
    for m,z,r in [(32,0,Q(955,10**6)),(32,1,Q(172,10**5)),(16,0,Q(47,10**8)),(16,1,Q(25,10**9))]:
        prep=f'A=mfcoefs(mfinit([6,16],1),32)~; t=A[,2..33]*{U32}~; A=A[,2..{m+1}];'
        # The direction must be a primitive element of the whole image lattice.
        prep+='Z=mathnf(A);w=matsolve(Z,t);if(denominator(w)!=1||content(w)!=1,error("primitive"));'
        if z: prep+='A=matker(Mat(t~))~*A;'
        prep+='B=matkerint(A);G=(B~*B)^-1;U=qflllgram(G*denominator(G),1);'
        B=ordered(arr(gp(prep+'print(rows(B*(U~)^-1))')))
        candidates=enumerate_polar(B,r);assert len(candidates)==1
        v,ii,x,t=polar_value(B,candidates[0]);assert v<r
        # At M=16 U32 cannot be restricted; solve the new fiber exactly.
        if not z and m==16:
            u=gp(f'A=mfcoefs(mfinit([6,16],1),32)~;t=A[,2..33]*{U32}~;A=A[,2..17];H=mathnf(A,1);w=H[2][,4..16]*matsolve(H[1],t);if(A*w!=t||denominator(w)!=1,error("lift"));B={mat(B)};print(Vec(w-B*round(matsolve(B~*B,B~*w))))')
        elif not z:u=U32
        if not z:
            lo,hi=height_box(B,arr(u));log('h',m,float(lo),float(hi))
        if z and m==16:assert v*lo==v*hi==1
        phase=Q(int(np.array(u,dtype=object)[ii]@x),t)%1;phase=min(phase,1-phase)
        if z:assert not phase
        vals.append(v);log('W16',m,z,v,float(v),'phase',phase,float(phase/v))
        if m==32 and not z:
            # All reduced coordinate functionals: work with their exact phases.
            L=[]
            for k in eye(B.shape[1]):
                h,j,y,q=polar_value(B,k.tolist());L.append((h,Q(int(arr(u)[j]@y),q)))
            def phasecost(i):return max(min(i*p%1,-i*p%1)/h for h,p in L)
            got=min((max(phasecost(i),Q(1315*i,1000)),i) for i in range(1,824));log('19',float(got[0]),got[1],float(phasecost(1)))
            W=enumerate_polar(B,Q(151,10**5));assert len(W)==180
            cost=[lo*i for i in range(1,824)];checks=[]
            for k in W:
                a,j,y,q=polar_value(B,k);p=Q(int(arr(u)[j]@y),q)
                checks.append((k,a,j,y,p))
                for i in range(1,824):
                    cost[i-1]=max(cost[i-1],min(i*p%1,-i*p%1)/a)
            assert 338<min(cost)<339 and cost.index(min(cost))==10
            # Include every representative of each k, not only the LP optimum.
            assert Q(50000,151)<min(cost) and hi*11<min(cost) and 824*lo>min(cost)
            for k,a,j,y,p in checks:
                scalar=11*p-round(11*p);score=abs(scalar)/a
                if score+22*hi<=min(cost) or 2*a*min(cost)>=1:continue
                z=scalar/a
                rhs=np.sign(y)*z.numerator-11*arr(u)[j].astype(object)*z.denominator
                v,f=solve(B[j],rhs[:,None]);f*=z.denominator
                assert int(arr(k)@v[:,0])==-f*round(11*p)
                assert Q(mx(11*f*arr(u).astype(object)+B@v[:,0]),f)<=min(cost)
            log('optimal single-phase barrier',min(cost),float(min(cost)),float(cost[0]))
    return vals


def rounded_inverse(Z):
    den=2**32;R=np.rint(np.linalg.pinv(Z.astype(float))*den).astype(np.int64)
    e=mxrow(den*eye(len(Z))-mm(Z,R)); a=mxrow(R);assert e<den
    return den,R,e,a


def mxrow(A):return int(abs(A).sum(axis=1).max())


def extend(X,b,r):
    # With an integer column-image isomorphism known at b (Sturm), append as
    # many columns as possible using the same rational right inverse per batch.
    present=X[:,:b];left=X[:,b:];rounds=[]
    while left.shape[1]:
        den,R,e,a=rounded_inverse(present)
        strict=int(r<1)
        T=mm(R,left); bound=(den*r.denominator*(den-e)-mx(left)*a*e*r.numerator-strict)//(r.numerator*(den-e))
        ok=abs(T).max(axis=0)<=bound
        if not ok.any():
            # Only rare small examples need a different right inverse.
            from scipy.optimize import linprog
            m=present.shape[1]
            for j in range(left.shape[1]):
                res=linprog(np.zeros(m),A_eq=present,b_eq=left[:,j],bounds=(-float(1/r)+1e-4,float(1/r)-1e-4))
                if not res.success:continue
                xx=np.rint(res.x*den).astype(np.int64);err=mx(left[:,j]*den-mm(present,xx))
                if mx(xx)*r.numerator*(den-e)+a*err*r.numerator<=den*r.denominator*(den-e)-strict:ok[j]=True
        assert ok.any(), (b,r,present.shape,left.shape)
        rounds.append(int(sum(ok)));present=np.c_[present,left[:,ok]];left=left[:,~ok]
    return rounds


def prefix_kernel(n,X,b,name):
    p=Path(f'p{n}{name}.npy');Y=X[:,:b]
    if not p.exists():np.save(p,arr(gp(f'print(rows(matkerint({mat(Y)})))')))
    W=np.load(p);assert W.shape==(b,b-len(X)) and not mm(Y,W).any() and modrank(W)==W.shape[1]
    return W


def prefix(n,strong=False):
    data=build(n);b,g=sturm(n);X=data['X'];K=prefix_kernel(n,X,b,'X')
    lower=Q(1) if n<=110 else Q(1,2) if n<=690 else Q(1,4)
    if n<=110:
        strict_polar(ordered(K),lower)
    elif n<=690:
        idx=n//10-1;assert gcd(*K[idx])==2
        strict_polar(ordered(K),lower)
    else:
        if strong:lower=Q(3,10)
        assert not enumerate_polar(ordered(K),lower)
    b0=b;ls=lower
    if n in (210,330):
        b0=2*b;ls=Q(9999999,10**7);assert not enumerate_polar(ordered(prefix_kernel(n,X,b0,'Y')),ls)
    if n==690 and strong:
        b0=2*b;ls=Q(4,5)
        p=Path('k2690.0.npy')
        if not p.exists():np.save(p,arr(gp(f'print(rows(matkerint({mat(data["C0"][:,:b0])})))')))
        Y=np.load(p);Y=Y[:,mm(data['a0'][:b0],Y)==0]
        assert Y.shape==(b0,b0-g) and not mm(X[:,:b0],Y).any() and modrank(Y)==b0-g
        assert not enumerate_polar(ordered(Y),ls)
    for i in range(sum(k.startswith('C') for k in data)):
        a=data[f'a{i}'];C=data[f'C{i}'];W=prefix_kernel(n,C,b,f'C{i}')
        r=gcd(*mm(a[:b],W));assert r==(FREY[n][i][2] if n in FREY else {37:[2,2],66:[4,20,4],70:[4],110:[4,20,28]}[n][i])
        # Prove the image ideal both ways, without assuming cached kernels saturated.
        key=f'{n}.{i}';z=np.array(PROJ[key],dtype=object);u=arr(LIFTS[key])
        assert (r*z-a[:b]).shape==(b,) and not ((r*z-a[:b])@W).any()
        assert mx(u)<=4 and not mm(C[:,:len(u)],u).any() and mm(a[:len(u)],u)==r
        if 210<=n<=690:assert gcd(*W[n//10-1])==2
        x,v,dp=lp(C[:,:b],a[:b].tolist(),*propose_basis(C[:,:b],a[:b]))
        m=len(a);s=isqrt(isqrt(n**5-1))+1;h=min((4 if n in (110,210,330,690) else 2)*b,s//2)
        J0=np.union1d(np.arange(h),np.flatnonzero(u));remain=np.setdiff1d(np.arange(m),J0)
        J=np.sort(np.r_[J0,remain[np.argsort(-abs(a[remain]),kind='stable')[:s-len(J0)]]])
        assert len(set(J))==s and (s-1)**4<n**5<=s**4 and np.array_equal(J[:b],np.arange(b))
        assert np.array_equal(J[:b0],np.arange(b0)) and set(np.flatnonzero(u))<=set(J)
        path=Path(('fin' if n>=1110 else 'supp')+f'{n}.{i}.npz')
        if path.exists():
            c=np.load(path);assert np.array_equal(c['J'],J);sig,rs=c['signs'],c['rows'].astype(int).tolist()
        else:
            sig,rs=propose_basis(C[:,J],a[J]);np.savez(path,J=J,signs=sig,rows=rs)
        _,_,ds=lp(C[:,J],a[J].tolist(),sig,rs)
        assert ds*m>=(s-b-g)*sum(map(abs,a.tolist())) and ds>r
        rounds=extend(X[:,J],b0,ls)
        hp=min((mx(v) for v in W.T if abs(v@a[:b])==r),default=None)
        if len(u)==b:hp=mx(u)
        assert hp is not None and hp>=ceil(r/dp)
        log('polar',n,i,b,g,r,'dp/r',float(dp/r),'ds/r',float(ds/r),s,'extension',rounds,'lower',lower,ls,'heights',ceil(r/dp),hp,mx(u),'Pet',pet(n,a,r))


def strict_polar(B,r):
    global ENUM
    old=ENUM
    # A nonzero y strictly inside the ball obeys y.w < r*max|w| for
    # nonzero w; equality with positive pairing is enough for exclusion.
    ENUM=old.replace('r*p>=(i128)t*q','r*p>(i128)t*q').replace('abs(A[j][i])*p/q','(abs(A[j][i])*p ? (abs(A[j][i])*p-1)/q : 0)')
    try:assert not enumerate_polar(B,r)
    finally:ENUM=old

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


def bins4(y,length=16,precision=70):
    n=1
    while n<len(y):
        L=1<<max(0,n.bit_length()-7);m=0;v=[0]*length
        for j in range(n,min(n+L,len(y))):
            a=int(y[j]);m+=abs(a);t=1<<precision
            if not a: continue
            for k in range(length):v[k]+=a*t;t=t*(j-n)//L
        if m:yield n,L,m,v
        n+=L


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


CENTERS=['.13899460004538','.98424455508040','1.39895724533592','1.77495963566073',
         '2.14105108358827','2.30946274550652','2.72206477865064','2.93410642379379',
         '3.51198690937552','3.70542258507047']

def taylor(d,bins):
    # Normalized completed Taylor series around 1/2. Entire completion
    # required for equality; unconditional at d=6, conditional at d=4.
    nn=d//2-1;coeff=[C(0) for _ in range(120)];p=lni(P)
    centers=[I*rat(y) for y in CENTERS]; extra=[[C(0) for _ in range(3)] for _ in centers]
    for j,(t,D) in enumerate(dir_grid(bins)):
        w=1+t;g=(1+HALF+w)/2
        a=D*gamma(g)**d*(nn*p*w-d*LNPI*g).exp();u=w.inv()
        for row,z in zip(extra,centers):
            for ww,aa in ([(w,a),(w.conj(),a.conj())] if j else [(w,a)]):
                b=(ww-z).inv();aa=aa*b/(PI*32)
                for k in range(3):
                    row[k]+=C(0,aa.b,aa.e) if (k+d//2)%2 else C(aa.a,0,aa.e)
                    aa=aa*b
        a=a*u*(1 if j==0 else 2)/(PI*32)
        if d==6:a=a*u
        u2=u*u
        for k in range(0,120,2):
            coeff[k+(d==6)]+=C(a.a,0,a.e);a=a*u2
    # uniform bound on |z|<=.56 for all *rounding and bin errors*.
    radius=sum(Q(x.e,U)*Q(14,25)**j for j,x in enumerate(coeff))
    log('Taylor',d,'arithmetic',float(radius),'a0..7',[(x.a/U,x.e/U) for x in coeff[:8]])
    return coeff,extra


def truncation(A,d,files):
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


def analytic(A):
    files=ensure_mom(A);res={};errs={};extra={};raw={}
    for d,bs in [(4,bins4(A[3])),(6,bins6(files))]:
        E=truncation(A,d,files);vals,extra[d]=taylor(d,bs);raw[d]=E
        R=sum(Q(x.e,U)*Q(14,25)**j for j,x in enumerate(vals))
        assert R+Q(E,U)<(Q(1,10**14) if d==4 else Q(3,10**8))
        res[d]=[C(x.a) for x in vals];errs[d]=E+ceildiv(U*R.numerator,R.denominator)
    h,v=res[4],res[6];r=rat('.4');rho=rat('.13899460004538');eps=rat('.0000000000001')
    def maj(c,r):return sum(C(abs(x.a))*r**j for j,x in enumerate(c))
    def deriv(c):return [j*x for j,x in enumerate(c) if j]
    # Two zeros in radius .4 (conditional on no missing residues).
    gap=h[2]*r*r*2-maj(h,r);assert gap.a-gap.e>U//10
    # V is entire unconditionally: exactly one zero in this smaller disk.
    r0=rat('.15');gap=v[1]*r0*2-maj(v,r0)
    assert gap.a-gap.e-errs[6]>U//1000
    assert maj(deriv(h),rat('.56')).hi()<50*U
    for k in range(37,51):
        for j in range(15):
            w=polyval(h,(ball(k)+I*j)/100);assert w.a-w.e>U
    for sign in (-1,1):
        val=polyval(h,I*(rho+eps*sign));assert -sign*val.a>val.e+errs[4]
    # Uniform analytic error differentiated by Cauchy on radius .4.
    assert maj(deriv(deriv(h)),rat('.15')).hi()<30*U
    assert maj(deriv(v),rat('.15')).hi()<3*U
    der=polyval(deriv(h),I*rho).wide(3*errs[4]+30*eps.hi())
    V=polyval(v,I*rho).wide(errs[6]+3*eps.hi());c1=v[1].wide(3*errs[6]);ratio=V*ball(P)/((lni(P)/2).exp()*der)
    assert (c1-rat('.38320405')).hi()*10**7<U and (V-I*rat('.028241706')).hi()*10**7<U
    assert (ratio-rat('3.044813')).hi()*1000000<U
    log('V prime UNCONDITIONAL',c1.text(),'V at first test',V.text(),'H prime and residue CONDITIONAL',der.text(),ratio.text())
    total=C(0);small=rat('1e-10');rp=(lni(P)/2).exp()
    for j,y in enumerate(CENTERS):
        # At i*y we store the first three Taylor coefficients of the finite
        # trapezoid. The analytic difference is bounded throughout radius .4.
        a,b,c=extra[4][j];x,v,w=extra[6][j]
        def remainder(d,k):
            # Cauchy for finite rational sum with poles at real part +-1.
            bd=10*3**d*P**(d//2-1)
            return (ball(bd)*(2*small)**k*4).hi()
        l=(a-I*small*b-c*small**2).wide(raw[4]+remainder(4,3))
        r0=(a+I*small*b-c*small**2).wide(raw[4]+remainder(4,3))
        assert abs(l.a)>l.e and abs(r0.a)>r0.e and l.a*r0.a<0
        deriv4=b.wide(3*raw[4]+2*(small*c).hi()+remainder(4,2)*10)
        vs=x.wide(raw[6]+(small*v).hi()+(small**2*w).hi()+remainder(6,3))
        assert vs.lo()>0 and deriv4.lo()>0
        rr=rp*vs/deriv4;total+=rr*2
        log('pair CONDITIONAL',y,'V',vs.b/U,'res',rr.a/U,'+/-',rr.e/U,'partial',total.a/U,'+/-',total.e/U)
    assert total.a-total.e>rat('78.738').hi() and total.hi()<rat('78.786').lo()
    return c1,V,ratio


def q_moment(A):
    # Degree-ten Q. Compute the Mellin trace AND the contribution x>=1/P
    # to the normalized central derivative; this is NOT the central cutoff.
    M=len(A[0])-1;assert M==4000000
    a,b,z,s=A;spf,ps=sieve(M);c=np.zeros(M+1,dtype=np.int64);c[1]=1
    small={p:v for p,*v in local6(A)}
    for p in ps:
        x,y=int(a[p]),int(b[p]);t=int(z[p]+s[p]);c[p]=2*x+y+t
        if p*p>M:continue
        den=[1,-2*x-y,x*x+x*y-y*y+2,-2*x-y,1]
        pair=[1];v=[1]+small[p];h=p
        while h<=M:
            j=len(pair);pair.append(-sum(f*pair[-i] for i,f in enumerate(den) if i and i<=j))
            c[h]=dot(pair,v[:j+1][::-1]);h*=p
    assert c[P]==-2
    for n in range(2,M+1):
        p=spf[n];l=n
        while l%p==0:l//=p
        if l!=1:c[n]=int(c[l])*int(c[n//l])
    scale=lni(P);out=[C(0),C(0)]
    for j,(t,D) in enumerate(dir_grid(bins4(c,26,110),48,26,110)):
        w=1+t;g=(1+HALF+w)/2
        a=D*gamma(g)**10*(scale*w-10*LNPI*g).exp()*(1 if j==0 else 2)/(PI*96)
        out[0]+=C(a.a,0,a.e)
        b=a*2*(3*scale+1/w)/w;out[1]+=C(b.a,0,b.e)
    r=ball(15)+HALF;u=17;g=gamma(ball(u)/2)*(-LNPI*u/2).exp()
    tail=2*5**10*g**8*factorial(u-1)/(2*PI)**u/((r-rat('.75'))*lni(M)-scale*r).exp()
    shift=(4*scale/3-PI*32).exp()*20*7**10
    trim=(scale-150).exp()*20*6**10
    for i,x in enumerate(out):
        val=x.wide((1 if not i else 110)*sum(v.hi() for v in (tail,shift,trim)))
        log('Q trace' if i==0 else 'Q partial derivative',val.text(26),'error',val.e/U)
        assert val.e*10**14<U


def pilot(A):
    # Not a certificate. PARI's analytic continuation models H as entire.
    z=A[3,1:];assert len(z)==4000000
    cmd=f'''default(realbitprecision,120);P=41959; W={z.tolist()};D=lfuncreate([W,1,[1,1,1,1],1,P^2,1]);g=lfuninit(D,[0.5,0.55,4],1);Z=lfunzeros(g,4,32);print(lfuncheckfeq(g));for(i=1,#Z,x=Z[i];y=lfun(g,0.5+I*x,1);print([x,real(y),imag(y)]))'''
    out=subprocess.run(['gp','-fq','-s','4600M'],input=cmd+'\n',text=True,capture_output=True,check=True)
    assert not out.stderr and len(out.stdout.splitlines())==11
    log('denominator GP pilot',out.stdout)
    from scipy.special import gamma as ngamma
    files=ensure_mom(A)
    def est(bs,delta):
        D=np.array([[n,L]+[c/2**70 for c in v] for n,L,m,v in bs]);n,L,*y=D.T
        h=.031;w=delta+1j*h*np.arange(int(17/h)+1);s=w+.5;Y=np.exp(np.outer(-s,np.log(n)));C=np.zeros_like(Y)
        for j in reversed(range(16)):C=y[j]-C*(s[:,None]+j)*(L/n)/(j+1)
        F=(Y*C).sum(axis=1)*h/(2*np.pi)*(ngamma((s+1)/2)*np.exp(-(s+1)*.5*np.log(np.pi)))**6*np.exp(w*2*np.log(P));F[0]*=.5
        running=0
        for line in out.stdout.splitlines()[1:]:
            x,a,b=json.loads(line);z=1j*x;s=.5+z
            v=np.sum(F*2*z/(w*w-z*z)+np.conj(F)*2*z/(np.conj(w*w)-z*z))
            d=np.exp(s*np.log(P))*(ngamma((s+1)/2)*np.exp(-(s+1)*.5*np.log(np.pi)))**4*complex(a,b)
            r=P*v/d;running+=2*r.real
            log('pilot',delta,x,v.imag,r.real,running)
    for delta in (.4,.7):est(bins6(files),delta)


def trace_run(A,order):
    # Numerical diagnostic, not the zero certificate. Cosine, units only.
    import scipy.special as sc
    a,b,z=A[:3,1:]; phi=(1+math.sqrt(5))/2
    ps=[p for p in sieve(200)[1] if p>=43 and a[p-1]**2+b[p-1]**2][:4]
    log('auxiliary',ps,'Gauss order',order)
    ids=np.flatnonzero((a!=0)|(b!=0)|(z!=0));n=ids+1
    Y=np.array([a[ids]+b[ids]*phi,a[ids]+b[ids]*(1-phi),z[ids]])
    rs=[np.minimum(n%q,(-n)%q) for q in ps]
    def f(x):
        y=math.exp(-x);v=2*math.pi*y; i=n.searchsorted(52/v)
        W=Y[:,:i]*(4*y**1.5*n[:i]*sc.k0(v*n[:i]));g=W.sum(1)**2;D=(W**2).sum(1)
        T=[]
        for q,r in zip(ps,rs):
            a=np.array([np.bincount(r[:i],weights=w,minlength=q//2+1) for w in W]);T.append((q*(a[:,0]**2+(a[:,1:]**2).sum(1)/2)-g)/(q-1))
        return np.stack([g,D,np.mean(T,0)])
    h,w=np.polynomial.legendre.leggauss(order);tot=np.zeros((3,3))
    for j in range(26):
        for b0,t in zip(h,w):tot+=t*.25*f(j*.5+.25*(1+b0))
        if j in (11,15,19,21,23,25):log('X',(j+1)/2,tot.tolist())


def coherent(A):
    t=sp.sqrt(5);p=(1+t)/2
    rows=[]
    for j in range(6):
        u=[]
        for m,x in [(2,sp.Integer(2)),(40,sp.Integer(1)),(30,sp.Integer(0)),(24,p),(24,p-1)]:
            s=x**3-2*x;v=x**5-4*x**3+3*x;y=x.xreplace({t:-t});h=[x,y,s-x,s-y,v-s,v-x-y][j]
            u.append((m,sp.expand(h),sp.expand(h**4-3*h**2-x**4+3*x**2)))
        b=[sum(m*sp.expand(x**k) for m,x,d in u)/120 for k in [2,4,6,8]]
        d=[e for m,x,e in u];assert all(e in (0,5,6) for e in d)
        rows.append([int(v) for v in b]);log('mom',j,b,'fourth defects',d)
    assert rows==[[1,2,5,14]]*2+[[2,7,26,99]]*2+[[2,7,27,107],[3,12,48,192]]
    for v,expect in zip([(1,0,0,0),(0,1,0,0),(-1,0,1,0),(0,-1,1,0),(0,0,-1,1),(-1,-1,0,1)],
                        [0,0,Q(15,2),Q(15,2),Q(15,2),16],strict=True):
        n=sum(i*i for i in v)
        assert n*n+2*n-sum(Q(2*i*i+4*i**3,d) for i,d in zip(v,[2,2,4,6]))==expect
    for x in (400000,4000000):
        i=arr([p for p in sieve(x)[1] if p!=P]);a,b,z,s=A[:,i];third=(abs(a)==1)&(b==0);fifth=abs(b)==1
        assert np.array_equal((z==0),((a==0)&(b==0)))
        assert np.array_equal((abs(z)==2)&(abs(s)!=4),fifth)
        assert np.array_equal(abs(s)==1,third|fifth)
        log('Frobenius',x,len(i),int(sum(z==0)),int(sum(third)),int(sum(fifth)),'positive defects',6*int(sum(third)),5*int(sum(fifth)))


def pet(n,a,r):
    # Integrate rectangular strips at each cusp; overestimate the omitted
    # geometric tail by sum(4n² q^n). Integer intervals, no library exp.
    D=2**128;res=[]
    for y in (ONE,rat('.8660254')):
        total=0
        for Q0 in divs(n):
            e=(-PI*4*y/Q0).exp();q=e.a*D//U if y==ONE else ceildiv((e.a+e.e)*D,U)
            if y==ONE:q=(e.a-e.e)*D//U
            assert 0<q<D;lim=min(len(a),10*Q0);power=q
            for i in range(1,lim+1):
                x=int(a[i-1])**2*power
                if y==ONE:total+=x//i;power=power*q//D
                else:total+=ceildiv(x,i);power=ceildiv(power*q,D)
            if y!=ONE:
                b=lim+1;total+=ceildiv(4*power*D*(b*b*(D-q)**2+2*b*q*(D-q)+q*(D+q)),(D-q)**3)
        res.append(Q(total*U,D*4*r*(PI.hi() if y==ONE else PI.lo())))
    assert 0<res[0]<res[1]
    return (int(res[0]*10**6*n),ceil(res[1]*10**6*n))


def tilt():
    b=arr([1,0,1,-2,0,0,-1,0,-2,0,3,-2]);a=arr([1,-2,-3,2,-2,6,-1,0,6,4,-5,-6]);H=1<<20
    u=arr([99859,-99865,99865,-99865,-99865,99865,-99865,0,-24966,99865,99865,-99865]);w=b-H*((a-b)//2)
    assert w@u==0 and b@u==H and mx(u)==ceil(Q(2*H+1,21))==99865
    assert sum(abs((2*H+1)*b-w))==21*H
    assert lp(w[None,:],b.tolist(),*propose_basis(w[None,:],b))[2]==Q(21*H,2*H+1)
    A=np.stack((b,(a-b)//2));z=arr([50,1,1,1,1,50,1,25,50,50,35,1])
    assert np.array_equal(A@z,arr([51,306])) and (1,6) not in {tuple(A@arr(x)) for x in itertools.product((0,1),repeat=12)}

# JSON integer vectors only. W1 proposals for the last three targets from R4.
import base64,zlib
RAW = (
    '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'
)
LIFTS,PROJ=json.loads(zlib.decompress(base64.b64decode(RAW)))


def selftest():
    n=0
    def reject(test):
        nonlocal n
        try: test()
        except AssertionError:n+=1;return
        raise AssertionError('mutation accepted')
    def require(b):assert b
    def gap_test(piv):
        missing=[i for i in range(1,14) if i not in piv]
        assert not any(i+j in piv for i in missing for j in missing)
    gap_test(set(i for i in range(1,14) if i%4));reject(lambda:gap_test(set(range(1,14))-{4,9}))
    def starts(y,z,x):
        H=2**20
        assert y[-1]==H*y[0] and all(2*v==w for v,w in zip(y,y[1:]))
        assert x+y[-1]+(H+1)*z==0
    seq=[2**i for i in range(21)];starts(seq,-1,1)
    reject(lambda:starts(seq[:10]+[3]+seq[11:],-1,1));reject(lambda:starts(seq,-1,-1))
    z=arr(PROJ['37.0']);u=arr(LIFTS['37.0']);a=arr([1,0,1,-2,0,0]);b=arr([1,-2,-3,2,-2,6])
    def lift(u,r):assert b@u==0 and a@u==r and z@u==1
    lift(u,2);reject(lambda:lift(u+eye(6)[0],2));reject(lambda:lift(u,1))
    # Detect replacing the box section by an ambient unit bound, or
    # pruning equality in a closed projected-ball test.
    B=arr([[1],[2]])
    assert enumerate_polar(B,Q(1,2))==[[1]];strict_polar(B,Q(1,2))
    reject(lambda:strict_polar(B,Q(1)))
    reject(lambda:require(not enumerate_polar(B,Q(1,2))))
    reject(lambda:require(abs(11*Q(1,2)%1)<Q(1,2)))
    # A ball containing zero may not be inverted; nor can it certify a sign.
    reject(lambda:C(3,4,5).inv());reject(lambda:require(C(3,4,6).lo()>0))
    a,b=rat('0.13899460004538'),rat('1e-13')
    reject(lambda:require((a-b).a>(a+b).a))
    def sym4(x):return x**4-3*x**2+1
    reject(lambda:require(sym4(-2)==sym4(1)))
    r=arr([1,2,3,4]);assert (r*r).sum()==((-r)*(-r)).sum()
    reject(lambda:require((r.sum())**2==(r@arr([1,1,-1,1]))**2))
    corrupt=Path('m4.txt')
    if corrupt.exists():reject(lambda:require(sha256(corrupt.read_bytes()+b'1').hexdigest()==MDIG[0]))
    log('selftest: rejected',n,'mutations')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--task',choices=['formal','weight16','levels','analytic','trace','pilot','all'])
    p.add_argument('--level',type=int,choices=LEVELS,help='one level for --task levels')
    p.add_argument('--strong',action='store_true',help='extra polar searches at 690, 1110 and 1218')
    p.add_argument('--selftest',action='store_true')
    a=p.parse_args();task=a.task or ('test' if a.selftest else 'all')
    if task in ('all','formal'):formal();tilt()
    if task in ('all','levels'):
        for n in ([a.level] if a.level is not None else LEVELS):prefix(n,a.strong)
    if task in ('all','weight16'):weight16()
    if task in ('all','analytic','trace','pilot'):
        A=binary(4000000);coherent(A)
        if task in ('all','analytic'):q_moment(A);analytic(A)
        if task in ('all','trace'):
            for order in (6,10):trace_run(A,order)
        if task=='pilot':pilot(A)
    if a.selftest:selftest()
    log('PASS',task)


if __name__=='__main__':main()
