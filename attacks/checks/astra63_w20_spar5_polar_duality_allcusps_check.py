#!/usr/bin/env python3
"""Wave 20, Lane 2, round 5. Python >=3.11 on Linux; NumPy, SciPy, GP, clang, ld.

Run -B --selftest. No network, external input, Sage, or previously generated
certificates required. --task may split replay by level or batch. The default
runs all tasks. Optimizer proposals must pass exact integer/rational checks;
an optimizer status never proves infeasibility. GP supplies modular-form
bases, integer HNF and integral kernels. The independent larger level engine
is adapted from the round-4 disclosed minus Manin-symbol computation. See
companion report for the claims, proofs, archive scope and data provenance.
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


def gp(code):
    # No rc file or stored data. Input is generated here from integer matrices.
    prelude = '''rows(A)=vector(matsize(A)[1],i,Vec(A[i,]));
fracmat(A)={my(q=denominator(A)); [rows(q*A),q]};
'''
    out = subprocess.run(['gp','-fq','-s','3600M'],input=prelude+code+'\n',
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


def rejects(fn,*args):
    try:
        fn(*args)
    except AssertionError:
        return
    raise RuntimeError('mutation escaped: '+fn.__name__)


def shells(N):
    M=isqrt(N**3-1)+1
    b=isqrt(isqrt(N**5-1))+1
    assert (M-1)**2<N**3<=M**2 and (b-1)**4<N**5<=b**4
    return M,b

def record():
    N,a,b=53130,121,48234375
    M,L=shells(N);A,B=-a,a+b
    code=(f'E=ellinit([1,{(B-A-1)//4},0,{-A*B//16},0]);t=ellan(E,{M});'
          f'print([ellglobalred(E)[1],sum(i={M-L+1},#t,abs(t[i])),sum(i={M-L+1},#t,t[i]==0),sum(i=1,#t,abs(t[i]))])')
    z=gp(code);log('sparse',M,L,z)
    assert (M,L,z)==(12246437,806631,[53130,898447720,66576,9302742228])
    assert z[1]<1579253760<=2*z[1]


# Row numbers and input degrees refer to the previously reconstructed period
# census. Each jump is a pair (exact minimum numerator N*kappa, mass there).
JUMPS={
 3:(104,420,405,3111,1651,24751),
 9:(76,432,291,3081,1183,24661),
 10:(8,15,34,111,135,865),
 11:(132,1031,516,7588,2138,60498),
 15:(365,3646,1410,26920,5690,215115),
 16:(24,73,106,523,452,4128),
 17:(21,61,87,437,339,3457),
 18:(725,9855,2785,72598,11198,580700),
 19:(221,1440,870,10570,3516,84502),
 20:(33,121,131,866,561,6931),
 21:(97119,13383533,372074,98703467,1503534,789628748),
 22:(1624,32491,6232,239672,25309,1917034),
 23:(4891,157454,18806,1161538,76421,9289829),
 24:(10460,521207,40086,3843848,162222,30751117),
 25:(834,11288,3194,82949,12911,663581),
}


def verify_jump(i,N,r,M,jumps):
    for K,(L,P,T,h) in zip([118,16,2],jumps,strict=True):
        assert 0<L<=2*M and K*P<r<=K*T and h==sum(L//d for d in divs(N))
    assert tuple(t for L,P,T,h in jumps for t in (L,T))==JUMPS[i]

def thresholds(test):
    for i,N,a,b,r in ROWS:
        c=a+b
        A=next(x for x in (a,b,-c) if x%2)
        B=next(x for x in (a,b,-c) if not x%2)
        if A%4==1: A,B=-A,-B
        assert gcd(a,b)==1 and A%4==3 and not B%32
        assert prod(factors(a*b*c))==N and gcd(A*A+A*B+B*B,N)==1
        M,_=window(N)
        code=(r'''ss(L)=sumdiv(N,d,if(d<=L,t[L\d],0));
first(K)={my(lo=0,hi=#t,m);while(hi-lo>1,m=(lo+hi)\2;if(K*ss(m)<R,lo=m,hi=m));[hi,ss(lo),ss(hi),sumdiv(N,d,hi\d)]};
''' + f'N={N};R={r};E=ellinit([1,{(B-A-1)//4},0,{-A*B//16},0]);t=ellan(E,{2*M});'
                 r'for(j=2,#t,t[j]=t[j-1]+abs(t[j]));print([ellglobalred(E)[1],t[#t\2],ss(N\3),first(118),first(16),first(2)])')
        level,s,s0,*jumps=gp(code)
        assert level==N and (s,s0)==MASSES[i][1:]
        verify_jump(i,N,r,M,jumps)
        log('mass',i,N,r,jumps)
        if test and i==21:
            bad=[j[:] for j in jumps];bad[1][0]-=1
            rejects(verify_jump,i,N,r,M,bad)
            bad=[j[:] for j in jumps];bad[1][1]=bad[1][2]
            rejects(verify_jump,i,N,r,M,bad)
    record()


def check_duals(B,Y,d):
    # B is a saturated GP integer kernel basis. Each covector Y/d must
    # restrict to a nonzero integer functional on it (not merely mod p).
    H=B.T@Y
    assert not (H%d).any() and all(np.any(c) for c in H.T)


def weight(N,k,M,test):
    # Reduce the Euclidean dual, then replace its representatives by sparse
    # ones supported on a row minor. We only use the resulting upper bounds.
    A,B,Z=gp(f'A=mfcoefs(mfinit([{N},{k}],1),{M})~;A=A[,2..{M+1}];'
             'B=matkerint(A);G=(B~*B)^-1;U=qflllgram(G*denominator(G),1);'
             f'J=matindexrank(B)[1];Y=matrix({M},#U);'
             'V=matsolve(vecextract(B,J,(1<<#U)-1)~,U);'
             'for(i=1,#J,Y[J[i],]=V[i,]);print([rows(A),rows(B),fracmat(Y)])')
    A=np.array(A,dtype=object); B=arr(B); Y,d=numden(Z)
    assert not (A@B).any() and B.shape[1]==M-len(A)
    check_duals(B,Y,d)
    v=abs(Y).sum(0);j=v.argmin();L=Q(v[j],d)
    H,R=stats(B)[:2]
    h0,r0,t0={(2,16,4):(5984,5984,168),(6,16,32):(3590,31010,955),
              (10,10,30):(74,524,70080),(10,12,36):(344,2786,10910),
              (6,16,52):(282,3432,33820)}[N,k,M]
    assert (H,R)==(h0,r0) and Q(1,H)<=L<=Q(t0,10**6)
    log('weight',N,k,M,len(A),stats(B),'lambda<=',str(L),'radius>=',str(1/(2*L)))
    if (N,k,M)==(2,16,4):assert L==Q(1,5984)
    if (N,k,M)!=(6,16,32):return
    assert mx(B)==3590 and Q(95427,10**8)<L<Q(95428,10**8)
    # Round 3's two lifts. Their image line and primitivity are checked here;
    # the exact minimum 1084 in that report is not re-enumerated here.
    w=[931,-580,-848,-366,105,986,895,-1084,72,-268,790,-454,873,-56,-889,824,
       -250,-346,-662,894,534,739,202,220,289,-93,-26,-270,37,-79,-10,-90]
    u=[-138,-1505,385,-859,-635,-496,-1358,1128,-320,-60,1842,-1215,-1554,-657,
       -568,1478,1482,-653,-841,-134,-440,-598,-62,-161,-158,19,-29,59,69,6,36,15]
    assert np.array_equal(A@w,533*(A@u))
    T,q=hnf(A);c=T@(A@u);assert not (c%q).any() and gcd(*(c//q))==1
    # A coset j*u+Lambda must be at least this far from zero. The range
    # through 823 uses round 3's real LP lower bound (>1.315 per multiple).
    losses=[]
    for J in range(1,824):
        h=((Y.T@u)*J)%d
        losses.append(max(Q(min(t,d-t),s) for t,s in zip(h,v,strict=True)))
    assert min(losses)>270 and losses[0]>369 and losses[532]>288
    assert losses.index(min(losses))+1==200
    log('phase bounds:',*[str(x) for x in (losses[0],losses[532],min(losses))])
    if test:
        bad=Y.copy();bad[:,0]=0;rejects(check_duals,B,bad,d)
        bad=Y.copy();bad[0,0]+=1;rejects(check_duals,B,bad,d)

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

def full(N):
    B,g=sturm(N);M,b=shells(N);H=N//3
    pkts=packets(N,max(M,B*H,N))
    assert sum(len(z[3]) for z in pkts)==g
    targets=[];j=0
    for L,c,t,F,q in pkts:
        if L==N and len(F)==1:targets.append(j)
        j+=len(F)
    def coeff(Q,js):return np.vstack([slashed(N,Q,f,js) for f in pkts])
    X=coeff(1,np.arange(1,M+1));assert modrank(X[:,:B])==g
    # Algebra vs additive generation. The endomorphism algebra on the old
    # packets has one full matrix block per complex primitive eigenform.
    order_rank=sum(len(divs(N//p[0]))*len(p[3]) for p in pkts)
    assert modrank(X[:,:H])==g
    assert gp(f'print(denominator(matsolve(mathnf({mat(X[:,:H])}),{mat(X[:,:B])})))')==1
    assert all(p>=3 or N//p>=3 for p in factors(N))
    W=[coeff(p,np.arange(1,B+1)) for p in factors(N)]
    code=f'H=mathnf({mat(X[:,:B])});print(['+','.join(f'denominator(matsolve(H,{mat(U)}))' for U in W)+'])'
    den=gp(code)
    # Test T_n W_Q as entire operators via the first B coefficients of their output.
    pieces=[]
    for Q0 in divs(N):
        if Q0<3:continue
        ns=np.arange(1,Q0//3+1)
        Z=coeff(Q0,np.arange(1,B*(Q0//3)+1));Y=[]
        for i in range(1,B+1):
            h=Z[:,i*ns-1].copy()
            for d in divs(i)[1:]:
                if gcd(d,N)==1:
                    ind=ns%d==0;h[:,ind]+=d*Z[:,i*ns[ind]//(d*d)-1]
            Y.append(h)
        pieces.append(np.stack(Y))
    Op=np.concatenate(pieces,axis=2)
    assert modrank(Op[0])==g
    for j in targets:assert np.array_equal(Op[:,j],X[j,:B,None]*Op[0,j])
    return X,Op,targets,den,order_rank


def stats(B):
    assert mx(B)<2**25 and B.shape[1]<1024
    return mx(B),int(max(abs(B).sum(1))),int(max((B**2).sum(1)))


def check_frame(X,B):
    m=X.shape[1]
    assert B.shape==(m,m-len(X)) and not mm(X,B).any()
    assert modrank(B)==m-len(X)


def framework(X):
    B=arr(gp(f'print(rows(matkerint({mat(X)})))'))
    check_frame(X,B)
    return B


def hnf(Y):
    H=f'mathnf({mat(Y)},4)[1]' if len(Y)>90 else f'mathnf({mat(Y)})'
    n,q=numden(gp(f'print(fracmat(({H})^-1))'))
    return n,q


def box(P,T):
    # Only R is proposed numerically. R(PR)^-1 T is a true rational section.
    D=2**33
    g,m=P.shape
    proposal=np.rint(np.linalg.pinv(P)*D)
    assert np.max(np.abs(proposal))<2**45 and m<=1024
    R=arr(proposal); E=eye(g)*D-mm(P,R)
    assert mx(E)<2**42
    e=int(abs(E).sum(1).max()); assert e<D
    Z=mm(R,T)
    err=Q(int(abs(R).sum(1).max())*e*mx(T),D*(D-e))
    h=Q(mx(Z),D)+err
    k=min(g,Z.shape[1]);top=np.partition(abs(Z),-k,axis=1)[:,-k:]
    z=max(sum(int(x)**2 for x in row) for row in top)
    cap=Q(isqrt(z)+1,D)+err*(isqrt(k)+1)
    return h,cap


def radius(B):
    # sqrt(log(2m)/2) < 2 for m <= 1024; use upper integer thousandths.
    H,A,Z=stats(B);assert len(B)<=1024
    return min(Q(A,2), Q(2*(isqrt(10**6*Z)+1),1000))


def transport(P,T,lam,rho):
    h,v=box(P,T)
    return min(lam,1/max(Q(1),h)),max(Q(1),rho+2*v)

def shape(N):
    ps=list(factors(N));I=prod(p+1 for p in ps);g=1+I//12-2**(len(ps)-1)
    M,s=window(N); m=max(4*g,I//6*2)
    return {'N':N,'M_0':m,'M_1':M,'K_0':s*(isqrt(m-1)//2+1),'K_1':s,'s':s}


# N -> short prefix m, max frame entry, max squared row mass, W0 dilation
# defect, integral index of the dilated sum on the W1 bad-coordinate block.
LARGE={210:(192,3,183,29,1),330:(288,4,385,43,1),690:(576,10,4148,87,1),
       714:(576,6,1144,78,1),1110:(442,24,14644,137,4),1218:(466,23,15354,129,1)}

def dilation(N,X):
    g,M=X.shape;ps=list(factors(N));assert ps[0]==2
    m=shape(N)['M_0'];b=prod(p+1 for p in ps)//6
    assert modrank(X[:,:g])==g
    for j in [m,M]:
        # certify ranks by prefix theorem, test numerically by verifying one cusp submatrix
        counts=[j//p for p in ps];union=sum(gcd(i,N)>1 for i in range(1,j+1))
        # Restrictions to each p have rank min(g,#S_p), by invertibility of U_p.
        # If 2 anchors, any edge >=g identifies the corresponding potentials.
        active=[p for p in ps[1:] if j//(2*p)<g];a=len(active)
        edges=[]
        for h,p in enumerate(ps):
            for q in ps[h+1:]:
                if p not in active and q not in active:continue
                J=np.arange(p*q,j+1,p*q)-1;L=np.zeros((a*g,len(J)),dtype=np.int64)
                for r,eps in [(p,1),(q,-1)]:
                    if r in active:
                        t=active.index(r)*g;L[t:t+g]=eps*X[:,J]
                edges.append(L)
        rank=0
        if edges:
            T=np.hstack(edges); lo=modrank(T)
            rank=lo if lo==min(T.shape) else gp(f'print(matrank({mat(T)}))')
        defect=sum(min(g,j//p) for p in active)-rank
        dle=union-g-defect
        assert 0<=defect<=union-g and dle<=sum(max(0,k-g) for k in counts)
        log('rank',N,j,g,counts,active,rank,'defect',defect,'coprime',j-union,'dilation',dle,'all',j-g)
        assert defect==(LARGE[N][3] if j==m else 0)


def glue(N,X):
    g,M=X.shape;ps=list(factors(N));assert ps[:2]==[2,3]
    b=prod(p+1 for p in ps)//6;assert M//6>=b
    for i,p in enumerate(ps[2:],2):
        s=M//p
        if s>=3*b:
            z=[1,1]
        else:
            js=np.array([t-1 for t in range(1,s+1) if gcd(t,prod(ps[:i]))>1])
            z=gp(f'X={mat(X[:,:b])};E=abs(matdet(mathnf(X)));'
                 f'Z=abs(matdet(mathnf({mat(X[:,js])})));'
                 f'T=abs(matdet(mathnf({mat(X[:,:s])})));print([Z/T,T/E])')
        assert z==[LARGE[N][4] if i==len(ps)-1 else 1,1]
        log('index',N,p,s,*z)


def large(N,test,cache_dir=None):
    m,h,z,_,_=LARGE[N];row=shape(N);b=params(row)[4];w=row['M_0']
    X,_,_=symbols(row);P=X[:,:m]
    assert modrank(P)==len(P)
    # Optional cache only saves search. Revalidate every equation and rank;
    # no saturation of a cached frame is presumed or needed in this section.
    path=Path(cache_dir)/f'B{N}-{m}.npy' if cache_dir else None
    if path and path.exists():
        B=np.load(path,allow_pickle=False);check_frame(P,B)
    else:
        B=framework(P)
        if path:np.save(path,B,allow_pickle=False)
    H,A,Z=stats(B);assert H<=h and Z<=z
    if m<b:assert gp(f'print(denominator(matsolve(mathnf({mat(P)}),{mat(X[:,:b])})))')==1
    if test:
        bad=B.copy();bad[0,0]+=1;rejects(check_frame,P,bad)
        bad=B.copy();bad[:,0]=0;rejects(check_frame,P,bad)
    lam,rho=Q(1,H),radius(B)
    if m<w:lam,rho=transport(P,X[:,m:w],lam,rho)
    lp1,rp1=transport(X[:,:w],X[:,w:],lam,rho)
    assert lp1==lam==Q(1,H)
    a0,a1={210:(28,36),330:(40,51),690:(129,144),714:(68,84),1110:(247,264),1218:(253,275)}[N]
    assert rho<=a0 and rp1<=a1
    log('large',N,m,H,A,Z,'lambda >=',str(lp1),'rho0/1 <=',ceil(rho),ceil(rp1))
    dilation(N,X);glue(N,X)
def irank(X):
    from scipy.linalg import qr
    _,R,idx=qr(X.T.astype(float),mode='economic',pivoting=True)
    return X[idx[:int((abs(R.diagonal())>1e-6).sum())]]



def refine(B):
    # Elementary column additions only. Try to lower excess above height 1.
    B=B.copy();r=B.shape[1]
    def score(v):return sum(max(abs(int(t))-1,0)**2 for t in v)
    for rep in range(4):
        changed=False
        for j in range(r):
            if mx(B[:,j])==1:continue
            z=B[:,j].copy()
            for it in range(4):
                Y=np.hstack((z[:,None]+B,z[:,None]-B))
                assert mx(Y)<10000
                q=(np.maximum(abs(Y)-1,0)**2).sum(0);q[j]=q[r+j]=10**12
                if q.min()>=score(z):break
                z=Y[:,int(q.argmin())]
            if score(z)<score(B[:,j]):
                changed=True;B[:,j]=z
        if not changed:break
    return B


def direct(Y,rhs,limit=3):
    # Exhaustive through l1=2 or 3 by matching signed singletons; repeats allowed.
    assert max(mx(Y),mx(rhs))<10**8
    m=Y.shape[1];V=np.hstack((Y,-Y)).T.copy()
    index={row.tobytes():i for i,row in enumerate(V)}
    def found(terms):
        u=np.zeros(m,dtype=np.int64)
        for j in terms:u[j%m]+=1 if j<m else -1
        assert np.array_equal(mm(Y,u),rhs)
        return u,len(terms)
    if rhs.tobytes() in index:return found([index[rhs.tobytes()]])
    for i,row in enumerate(rhs-V):
        j=index.get(row.tobytes())
        if j is not None:return found([i,j])
    if limit==3:
        for i,v in enumerate(V):
            for j,row in enumerate(rhs-v-V[i:],i):
                k=index.get(row.tobytes())
                if k is not None:return found([i,j,k])
    return None,limit+1


def smalllift(A,e,B,it):
    # HNF + rounded coordinates, then only integral kernel moves. The search
    # may be heuristic, but the returned lift is verified on the entire space.
    h,m=A.shape
    v=arr(gp(f'A={mat(A)};[H,T]=mathnf(A,{4 if h>90 else 1});B={mat(B)};'
             f'x=T[,{m-h+1}..{m}]*matsolve(H,Col({e.tolist()}));'
             'x-=B*round(matsolve(B~*B,B~*x));print(Vec(x))'))
    assert np.array_equal(mm(A,v),e)
    def greedy(v):
        Y=np.hstack((B,-B))
        def score(z):
            assert mx(z)<1000 and len(z)<1000
            return np.sum(abs(z)**4,axis=0)*1000+np.sum(abs(z),axis=0)
        for _ in range(100):
            Z=v[:,None]+Y;c=score(Z);j=int(c.argmin())
            if c[j]>=score(v):break
            v=Z[:,j]
        return v
    u=greedy(v)
    if mx(u)>1:
        rng=np.random.default_rng(1)
        for _ in range(it):
            z=greedy(u+mm(B,rng.binomial(1,0.05,len(B.T))))
            if (mx(z),abs(z).sum()) < (mx(u),abs(u).sum()):u=z
            if mx(u)==1:break
    return u


def liftcheck(A,u,j,r,bound):
    assert u.dtype==np.int64 and mx(u)<=bound
    assert np.array_equal(mm(A,u),eye(len(A))[:,j]*r)


def line_test(B):
    # One nonternary basis vector. The last coordinate functional has polar
    # norm 1/min_x ||b+H x||_infty. Recover a matching primal/dual pair
    # for the LP via exact rational reconstruction and verify both sides.
    from scipy.optimize import linprog
    idx=np.flatnonzero(abs(B).max(0)>1);assert len(idx)==1
    j=int(idx[0]);H=np.delete(B,j,axis=1);b=B[:,j];m=len(b)
    result=linprog(np.r_[np.zeros(H.shape[1]),1],
        A_ub=np.vstack((np.c_[H,-np.ones(m)],np.c_[-H,-np.ones(m)])),
        b_ub=np.r_[-b,b],bounds=(None,None),method='highs-ds')
    def rat(x):return np.array([Q(float(t)).limit_denominator(10**6) for t in x],dtype=object)
    x=rat(result.x[:-1]);z=result.ineqlin.marginals
    y=rat(z[m:]-z[:m]);D=max(abs(b+H@x))
    assert abs(y@b)==D and D>=1 and not (y@H).any() and sum(abs(y))==1
    return 1/D


def face110(Z):
    # One elementary basis change, followed by a supporting hyperplane
    # whose real equality face misses the appropriate integral coset.
    Z=Z.copy()
    Z[:,36]+=np.delete(Z,36,axis=1)@arr([0,0,1,1,1,0,1,-1,-1,0,0,-1,1,0,0,0,
                                        0,0,0,0,1,1,0,0,-1,0,0,0,0,0,0,-1,-1,0,0,1,0])
    assert mx(Z[:,:-1])==1 and line_test(Z)==1
    J=[0,14,15,16,19,20,24,26,30];w=arr([1,3,-2,1,-4,-2,-1,-2,-2])
    assert np.array_equal(w@Z[J],eye(38)[-1]*18) and abs(w).sum()==18
    T=Z[J,:-1];w0=np.sign(w)-Z[J,-1]
    assert gp(f'Y={mat(T)};print(mathnf(Y)==mathnf(concat(Y,Col({w0.tolist()}))))')==0


def face210(Z,u=None):
    # Every ternary relation vanishes on these three coordinate functionals.
    # The same vanishing occurs for our chosen integral lifts.
    vectors=[([13,18,35,83,85,86,87,89,91,95,99,104],[3,-1,2,-2,-2,-4,1,-3,5,-2,-2,-4],46),
             ([13,35,83,84,85,89,91,95,99,107],[-2,-1,1,-7,1,2,-3,1,1,-1],33),([35],[-1],4)]
    for k,(J,y,d) in enumerate(vectors,75):
        assert sum(map(abs,y))<d and np.array_equal(arr(y)@Z[J],eye(78)[k]*d)
        if u is not None:assert arr(y)@u[J]==0


def exclude(u,X):
    """Prove no integer z has |u+Xz|<=1. Every cut and leaf is exact.

    HiGHS only suggests multipliers, priorities and branch locations. For
    lo<=Zz<=up and |z|<=b any integer multiplier a gives
    D v'z >= sum min(a_i lo_i,a_i up_i) - |D v - Z'a|' b.
    A strictly positive bound at v=0 is an exact contradiction.
    """
    from scipy.optimize import linprog
    from scipy.optimize._highspy import _core as hi
    from scipy.sparse import csr_matrix
    m,r=X.shape;Z=np.vstack([X,eye(r)]);n=m+r
    L,d=numden(gp(f'A={mat(X)};print(fracmat(matsolve(A~*A,A~)))'))
    assert np.array_equal(L@X,eye(r).astype(object)*d)
    b=arr([(int(a)+int(t))//d for a,t in zip(abs(L).sum(1),abs(L@u),strict=True)])
    assert mx(b)<1000 and mx(X)<=10 and mx(u)==2 and n<300
    l0=np.r_[-1-u,-b];h0=np.r_[1-u,b];v0=np.zeros(r,dtype=np.int64);D=2**31
    T=hi._Highs()
    for k,v in [('output_flag',False),('presolve','off'),('threads',1),('solver','simplex')]:
        T.setOptionValue(k,v)
    T.addVars(r,np.full(r,-np.inf),np.full(r,np.inf));A=csr_matrix(Z,dtype=float)
    T.addRows(n,l0,h0,A.nnz,A.indptr,A.indices,A.data)
    rc=[0,0,0];lo=l0.copy();up=h0.copy()

    def lb(v,y):
        a=arr(np.rint(np.array(y)*D));assert mx(a)<2**39 and mx(v)<=10
        E=v*D-mm(a,Z);assert mx(E)<2**40
        assert mx(lo)<1000 and mx(up)<1000
        return int(np.minimum(a*lo,a*up).sum()-abs(E)@b)

    def contradiction():
        res=linprog(np.r_[v0,1],A_ub=np.c_[np.r_[Z,-Z],-np.ones(2*n)],
                    b_ub=np.r_[up,-lo],bounds=(None,None),method='highs-ds')
        z=res.ineqlin.marginals
        assert lb(v0,z[:n]-z[n:])>0

    def node(ll,hh):
        rc[0]+=1;assert rc[0]<=400
        lo[:]=ll;up[:]=hh
        for i in range(n):T.changeRowBounds(i,int(lo[i]),int(up[i]))
        for _ in range(20):
            inc=0
            for k in np.r_[np.arange(m,n),np.arange(m)]:
                if up[k]==lo[k]:continue
                for s in (1,-1):
                    v=s*Z[k];T.changeColsCost(r,np.arange(r,dtype=np.int32),v);T.run()
                    if T.getModelStatus()!=hi.HighsModelStatus.kOptimal:
                        contradiction();rc[2]+=1;return
                    k0=lo[k] if s==1 else -up[k]
                    if T.getObjectiveValue()<=k0+1e-7:continue
                    w=lb(v,T.getSolution().row_dual);a=-((-w)//D)
                    if a<=k0:continue
                    rc[1]+=1
                    if s==1:lo[k]=a
                    else:up[k]=-a
                    if lo[k]>up[k]:return
                    inc+=1;T.changeRowBounds(int(k),int(lo[k]),int(up[k]))
            if not inc:break
        x=Z@np.array(T.getSolution().col_value);fr=abs(x-np.rint(x));idx=np.flatnonzero(up>lo)
        assert len(idx) and max(fr)>1e-5
        k=idx[np.argmax((fr[idx]+.1)/(up[idx]-lo[idx]))];a=int(np.floor(x[k]));assert lo[k]<=a<up[k]
        left=up.copy();left[k]=a;right=lo.copy();right[k]=a+1;L0,H0=lo.copy(),up.copy()
        node(L0,left);node(right,H0)
    node(l0,h0);log('ternary excluded: nodes/cuts/Farkas',rc)


SMALL={
    30:([2,1,1],[2]),42:([2,3,1],[4]),66:([2,3,1],[4,20,4]),
    70:([2,5,1],[4]),78:([4,3,1],[40]),105:([3,5,7],[4]),
    110:([4,5,1],[4,20,28]),210:([4,3,5,7],[32,96,16,128,48])}

BOUNDS={ # ac, op, W1, shell radius upper bounds; W1 and shell polar lower thousandths
    30:(5,3,11,7,787,1000),42:(7,4,10,10,588,1000),66:(9,7,14,13,738,500),
    70:(10,6,15,13,551,500),78:(8,5,16,16,871,500),105:(9,6,20,19,420,500),
    110:(9,8,17,27,606,401),210:(14,12,28,65,591,125)}


def additive_index(X,Op,rank):
    # In the three full-rank cases, recover the operator matrices by matching
    # independent output coefficients. Then close the additive span under
    # the identity and left multiplication by all original labels.
    g=len(X);J=Op.shape[-1];Y=X[:,:len(Op)].T
    js=arr(gp(f'print(Vec(matindexrank({mat(Y.T)})[2]))'))-1
    O,q=solve(Y[js],Op[js].reshape((g,-1)))
    assert q==1 and np.array_equal(Y@O,Op.astype(object).reshape(len(Op),-1))
    labels=np.moveaxis(O.reshape((g,g,J)),-1,0)
    C=O.reshape((g*g,J));I=eye(g).astype(object).reshape((-1,1));index=1
    for _ in range(3):
        h,idx=gp(f'H=mathnf({mat(C)});print([rows(H),Vec(matindexrank(H)[1])])')
        H=np.array(h,dtype=object);idx=arr(idx)-1
        assert H.shape==(g*g,rank)
        product=(labels@H.reshape((g,-1))).reshape((J,g,g,rank))
        D=np.hstack((H,I,product.transpose(1,2,0,3).reshape((g*g,-1))))
        R,b=solve(H[idx],D[idx]);assert np.array_equal(H@R,D*b)
        if b==1:return index
        t=gp(f'print(abs(matdet(mathnf({mat(R)}))))')
        assert 0<t<b**rank and b**rank%t==0
        index*=b**rank//t;C=D
    raise ArithmeticError('operator span did not stabilize')


def small(N,test):
    X,Op,targets,den,rank=full(N);M,L=shells(N);W=window(N)[0];J=Op.shape[-1]
    assert den==SMALL[N][0]
    non=np.delete(Op,targets,axis=1).reshape((-1,J))
    picks=irank(non);O=np.vstack((picks,Op[0,targets]));ords=list(range(len(picks),len(O)))
    # QR proposes rows. Certify the omitted non-target constraints, including
    # those for all old degeneracies. No floating rank is used as a proof.
    assert modrank(picks)==len(picks) and modrank(O)==len(O)
    K=framework(picks);assert not mm(non,K).any()
    spaces=[('ac',Op[0],targets),('op',O,ords),('w1',X[:,:W],targets),('ss',X[:,-L:],targets)]
    assert rank-len(O)=={30:0,42:0,66:1,70:1,78:0,105:1,110:3,210:15}[N]
    log('small',N,'denominators',den,'targets',targets,'sum/order ranks',len(O),rank)
    if rank==len(O):
        index=additive_index(X,Op,rank)
        assert index=={30:1,42:1,78:4}[N]
        log('index of additive label span in operator order',N,index)
    for which,(name,A,js) in enumerate(spaces):
        d,M=A.shape;assert modrank(A)==d
        if (name=='ss' and N in (110,210)) or (name=='w1' and N==210):
            # A column permutation, not a new set of coefficients.
            A=A[:,np.argsort(np.linalg.norm(A.astype(float)/np.std(A,axis=1)[:,None],axis=0))]
        allc=name in ('ac','op');m=M if allc else min(M,4*d+10)
        while True:
            P=A[:,:m]
            if modrank(P)==d:
                H,q=hnf(P)
                if not ((H@A.astype(object))%q).any():break
            assert m<M;m=min(M,m+10)
        Z=refine(framework(P));check_frame(P,Z)
        lam,rho=Q(1,mx(Z)),radius(Z)
        if name=='ac':assert mx(Z)==1
        if name=='op' and N in (66,70):
            lam=line_test(Z);assert lam=={66:Q(1,2),70:Q(7,8)}[N]
        if name=='op' and N==110:face110(Z);lam=Q(1)
        if name=='op' and N==210:
            face210(Z);assert lam==Q(1,4)
            if test:
                bad=Z.copy();bad[35,-1]+=1;rejects(face210,bad)
        if m<M:lam,rho=transport(P,A[:,m:],lam,rho)
        assert rho<=BOUNDS[N][which]
        if allc:
            assert lam==({66:Q(1,2),70:Q(7,8),210:Q(1,4)}.get(N,1) if name=='op' else 1)
        else:assert lam>=Q(BOUNDS[N][which+2],1000)
        log('space',N,name,d,m,M,stats(Z),'ternary',int((abs(Z).max(0)==1).sum()),
            'lambda >=',str(lam),'rho <=',str(rho))
        for i,j in enumerate(js):
            r=q//gcd(q,*list(H[:,j]));rhs=eye(d)[:,j]*r
            assert r==SMALL[N][1][i]
            C=np.delete(A,j,axis=0);a=A[j].copy();signs,rows=propose_basis(C,a)
            x,v,D=lp(C,a.tolist(),signs,rows)
            assert all(dot(row.tolist(),x)==0 for row in C)
            u,lo=direct(A,rhs,3 if N<=110 else 2)
            if u is None:
                it=10 if (name=='op' and N==210 and i in (1,3)) else 120
                z=smalllift(P,rhs,Z,it);u=np.pad(z,(0,M-len(z)))
            if name=='ac' and N==210 and i==1 and mx(u)>1:
                # Exact improvement found by searching signed kernel moves.
                u+=Z[:,[0,2,43,132,142]].sum(1)-Z[:,[20,27,58,63,91,134]].sum(1)
            bound=1
            if name=='op' and N==210 and i in (1,3):bound=2
            if name=='ss' and N==210:bound=[5,5,5,5,4][i]
            liftcheck(A,u,j,r,bound);assert 0<Q(r,D)<1
            if name=='op':assert not mm(non,u).any()
            if name=='op' and N==210 and i in (1,3):
                assert 2*r>D>=r and mx(u)==2
                face210(Z,u);exclude(u,Z[:,:-3])
            log('lift',N,name,i+1,'mass/D/r',int(abs(a).sum()),str(D),r,
                'height',mx(u),'l1',lo,int(abs(u).sum()),'support',int(np.count_nonzero(u)))
            if test and i==0:
                rejects(liftcheck,A,-u,j,r,mx(u))
                rejects(liftcheck,A,u,j,r+1,mx(u))
                rejects(liftcheck,A,u,j,r,mx(u)-1)


def run(job):
    key,test,path=job
    if key=='mass':thresholds(test)
    elif key=='weight':
        for z in [(2,16,4),(6,16,32),(10,10,30),(10,12,36),(6,16,52)]:weight(*z,test)
    elif key=='small':
        for N in SMALL:small(N,test)
    elif key.startswith('old-'):small(int(key[4:]),test)
    else:large(int(key),test,path)
    log('PASS',key,'mutations',test)


def main():
    from concurrent.futures import ProcessPoolExecutor
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest',action='store_true')
    parser.add_argument('--task',action='append',choices=['mass','weight','small']+
                        [str(n) for n in LARGE]+['old-'+str(n) for n in SMALL])
    parser.add_argument('--jobs',type=int,default=3)
    parser.add_argument('--cache-dir',help='Optional existing directory for rechecked large frames')
    opts=parser.parse_args()
    keys=opts.task or ['714','690','1110','1218','small','mass','weight','330','210']
    jobs=[(key,opts.selftest,opts.cache_dir) for key in keys]
    if opts.jobs==1 or len(jobs)==1:
        for job in jobs:run(job)
    else:
        with ProcessPoolExecutor(max_workers=opts.jobs) as pool:list(pool.map(run,jobs))
    log('verified',len(keys),'batch(es)')


if __name__=='__main__':main()
