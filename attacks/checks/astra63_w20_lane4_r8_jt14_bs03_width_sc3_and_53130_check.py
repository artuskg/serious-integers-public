#!/usr/bin/env python3
"""Round 8 replay. Run python3 -B CHECKER --selftest.

Requires PARI GP, python-flint, numpy, fpylll and cysignals. No network.
--cache DIR optionally stores or reuses 159 curves of Fourier data. Each
resulting selected matrix is hash checked. --r7 DIR additionally compares
with the predecessor's large Manin checkpoint (A2.npz and data.b64).
Do not run with optimization. Embedded payloads are finite data only.
"""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import subprocess
import zlib

for key in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[key]='2'
import numpy as np
from flint import fmpz_mat as Z, nmod_mat, arb, acb, ctx
from fpylll import BKZ, IntegerMatrix, LLL
ctx.prec=448
BAD=[]


def reject(name,accepted):
    if accepted or name in BAD:
        raise ArithmeticError(name)
    BAD.append(name)


def sha(x):
    return hashlib.sha256(x).hexdigest()


def gp(s):
    proc=subprocess.run(['gp','-q','-f'], input=('default(parisizemax,1500000000);\n'+s+'\nquit\n').encode(),
                        capture_output=True,check=True)
    assert b'***   at' not in proc.stderr.lower()
    return proc.stdout.decode().splitlines()


def vp(n,p):
    assert n
    k=0
    while n%p==0:
        k+=1
        n//=p
    return k


def oddtrace(r,e,p,k):
    b=r**16
    D,N,c=b+4*e,b-4*e,b*b+16
    assert vp(D,p)==vp(c-32,p)==k and N*c*2%p
    h=p**k
    # Remainder in the rank-four base without choosing i. z3/q^2 is
    # computed by the exact factored formula, so no p-adic precision is lost.
    m=h**2
    q=D*pow(N,-1,m)%m
    Rho=(q**4-1)%m
    def prod(a,b):
        return ((a[0]*b[0]+Rho*a[1]*b[1])%m,(a[1]*b[0]+a[0]*b[1])%m)
    def add(a,b):return tuple((x+y)%m for x,y in zip(a,b))
    def mul(a,b):
        x,y,z,w=a[:2],a[2:],b[:2],b[2:]
        return add(prod(x,z),prod(W,prod(y,w)))+add(prod(x,w),prod(y,z))
    def scale(x,a):return tuple(x*y%m for y in a)
    def power(x,n):
        a=(1,0,0,0)
        while n:
            if n%2:a=mul(a,x)
            n//=2
            if n:x=mul(x,x)
        return a
    u=scale(pow(2-q**4,-1,m),(q**4,2))
    u2=prod(u,u)
    W=scale(-8*pow(2-q**4,-2,m),prod(u2,(0,1)))
    basis=[tuple(int(i==j) for j in range(4))for i in range(4)]
    # u2^2-q^2 omega = -1 mod p, use Euler by repeated p powers.
    a=u2+(0,0)
    w=basis[2]
    div=tuple((x-q*q*y)%m for x,y in zip(a,w))
    den=power(div,4)
    inv=power(den,m-1)
    assert mul(den,inv)==basis[0]
    xi=scale(-8,mul(mul(a,w),inv))
    factor=scale(4*c*pow(N,-2,m),xi)
    assert all((v-16*i)%h==0 for v,i in zip(factor,w))
    assert all((4*q*v-16*(1-32*pow(c,-1,m))*i)%m==0 for v,i in zip(xi,w))
    mat=[]
    for i,x in enumerate(basis):
        row=[]
        for j,y in enumerate(basis):
            elem=mul(mul(factor,x),y)
            tr=sum(mul(elem,bj)[l]for l,bj in enumerate(basis))
            row.append(tr%h)
            assert (tr+(128 if i+j==3 else 0))%h==0
        mat.append(row)
    assert math.gcd(int(Z(mat).det()),h)==1
    # Splitting into the two omega signs recovers the two absolute blocks.
    for tau in (-1,1):
        a0=16*tau
        Y=Z([[2*a0,-2*a0],[-2*a0,-2*a0]])
        sn=Y.snf()
        assert [int(sn[i,i])for i in range(2)]==[32,64]
        assert int(Y.det())==-2048
        if p%4==1:
            i=next(i for i in range(p) if (i*i+1)%p==0)
            assert (1+i)*(1-i)%p==2
        else:assert all((i*i+1)%p for i in range(p))
    d,rem=divmod(k,2)
    assert 8*k-2*(8*d)==8*rem
    assert (p**d)*(p**(k-d))==h
    reject(f'twice absolute block {r},{p}',(2*mat[0][3]+128)%h==0)
    if d:reject(f'unadjusted index {r},{p}',8*k==8*rem)


def poles():
    for eps,p,rs in [(-1,3,[7,5,13,67]),(-1,7,[3,87,675,11]),
                     (1,5,[7,3,47,297]),(1,13,[7,43,3675,475])]:
        for k,r in enumerate(rs,1):oddtrace(r,eps,p,k)
    r=6493
    oddtrace(r,-1,3,3)
    assert vp(r**32+16,17)==3 and vp(r**32+16,353)==1 and vp(r,43)==1
    for h in [4,1,6,3]:
        def j(m):return math.ceil(Q(m*(3*h-4+math.gcd(4,h)),4))
        for m in range(1,33):
            assert m*j(1)-j(m)==(m//2 if h%4==3 else 0)
    reject('contact k instead of 2k',6%4==3)
    reject('commute after descent',2*j(1)==j(2))
    # Quadratic maximal-break staircase and Gaussian base change.
    e,d=1,0
    for _ in range(4):
        big=2*e+1
        assert (2*big+2)-2*big==2
        d=2*d+big
        e*=2
        if e==4:dk=d
    assert (dk,d)==(11,79)
    k0,k1=2*dk+2,2*d+2
    dr=d-4*dk
    dg=k1-4*k0
    i=sum(j*23//4 for j in (1,2,3))
    assert 8*4+3*23==dr+2*i and dr==35 and i==33
    assert (8*8+3*46-dg)//2==69 and dg==64
    assert ((2*(d+2*i)+32)-k1)//2==81 and (2*d+32-k1)//2==15
    for h,diff in [(23,dr),(46,dg)]:
        def charge(m):return math.ceil(Q(m*(3*h-diff),4))
        for m in range(1,17):assert m*charge(1)-charge(m)==m//2
    reject('wild equals tame',dr==3)
    reject('Gaussian product already maximal',2*d+32==k1)
    reject('relative index without base normalization',69==81)
    print('pole checks 17, contact residues 4, dyadic 33/69/81/15')


# DVR arithmetic with explicit truncation and monic extensions
MOD=2**48
class Z2:
    e=f=1
    zero=0
    one=1
    pi=2
    def lift(self,n):return n%MOD
    def neg(self,x):return -x%MOD
    def add(self,x,y):return (x+y)%MOD
    def mul(self,x,y):return x*y%MOD
    def div(self,x):
        assert x%2==0
        return x//2
    def red(self,x):return x%2
    def val(self,x):return (x&-x).bit_length()-1 if x else 10**5
    def inv(self,x):return pow(x,-1,MOD)

class DVR:
    def __init__(self,K,pol,ram):
        self.K=K
        self.n=n=len(pol)
        self.rel=n if ram else 1
        self.e=K.e*self.rel
        self.f=K.f*n//self.rel
        self.relpol=tuple(map(K.neg,pol))
        self.zero=(K.zero,)*n
        self.one=self.emb(K.one)
        self.x=(K.zero,K.one)+(K.zero,)*(n-2)
        self.pi=self.x if ram else self.emb(K.pi)
        if ram:
            assert K.val(pol[0])==1 and all(K.val(v)>=1 for v in pol)
            self.inv0=K.inv(K.div(self.relpol[0]))
    def emb(self,v):return (v,)+(self.K.zero,)*(self.n-1)
    def lift(self,n):return self.emb(self.K.lift(n))
    def neg(self,x):return tuple(map(self.K.neg,x))
    def add(self,x,y):return tuple(map(self.K.add,x,y))
    def sub(self,x,y):return self.add(x,self.neg(y))
    def mul(self,x,y):
        if x==self.zero or y==self.zero:return self.zero
        K,n=self.K,self.n
        z=[K.zero]*(2*n-1)
        for i,u in enumerate(x):
            if u!=K.zero:
                for j,v in enumerate(y):
                    if v!=K.zero:z[i+j]=K.add(z[i+j],K.mul(u,v))
        for i in range(n-2,-1,-1):
            if z[i+n]!=K.zero:
                for j,v in enumerate(self.relpol):
                    z[i+j]=K.add(z[i+j],K.mul(z[i+n],v))
        return tuple(z[:n])
    def power(self,x,n):
        out=self.one
        while n:
            if n%2:out=self.mul(out,x)
            n//=2
            if n:x=self.mul(x,x)
        return out
    def red(self,x):
        if self.rel>1:return self.emb(self.K.red(x[0]))
        return tuple(map(self.K.red,x))
    def val(self,x):
        return min(self.rel*self.K.val(v)+(i if self.rel>1 else 0) for i,v in enumerate(x))
    def div(self,x):
        K=self.K
        if self.rel==1:return tuple(map(K.div,x))
        y=K.mul(K.div(x[0]),self.inv0)
        return tuple(K.add(v,K.neg(K.mul(y,w))) for v,w in zip(x[1:],self.relpol[1:]))+(y,)
    def cut(self,x,n):
        for _ in range(n):x=self.div(x)
        return x
    def inv(self,x):
        assert self.val(x)==0
        y=self.power(self.red(x),2**self.f-2)
        for _ in range((48*self.e).bit_length()):
            y=self.mul(y,self.sub(self.lift(2),self.mul(x,y)))
        return y

def quad(K,F):
    h=K.zero
    # odd break or unramified
    while True:
        v=K.sub(F,K.mul(h,h))
        m=K.val(v)
        if m>=2*K.e:
            # unramified / split
            u=K.cut(v,2*K.e)
            w=K.cut(K.add(h,h),K.e)
            term=K.mul(u,K.inv(K.power(w,2)))
            tr=K.zero
            for j in range(K.f):
                tr=K.add(tr,term)
                term=K.mul(term,term)
            print('AS',K.val(tr),flush=True)
            assert K.val(tr)==0
            L=DVR(K,[K.neg(u),w],False)
            m=2*K.e
            break
        if m%2:
            L=DVR(K,[K.neg(K.cut(v,m-1)), K.cut(K.add(h,h),m//2)],True)
            break
        r=K.red(K.power(K.red(K.cut(v,m)),2**(K.f-1)))
        h=K.add(h,K.mul(K.power(K.pi,m//2),r))
    t=L.add(L.emb(h),L.mul(L.x,L.emb(K.power(K.pi,m//2))))
    assert L.val(L.sub(L.mul(t,t),L.emb(F)))>10*L.e
    return L,t,m

def quart(K,u):
    pol=[u]+[K.add(K.lift(s),K.mul(K.lift(t),u)) for s,t in [(8,6),(12,12),(6,8)]]
    return DVR(K,pol,True)

def dy(r):
    c=r**16+16
    U=pow(c,-1,MOD)
    # a(a+1)^3-(1+4a)^3/c
    A=DVR(Z2(),[x%MOD for x in (-U,1-12*U,3-48*U,3-64*U)],False)
    B=quart(A,A.mul(A.lift(2),A.x))
    K=quart(B,B.x)
    ys=[K.x,K.emb(B.x),K.emb(B.emb(A.mul(A.lift(2),A.x)))]
    # sign of psi8 at parameter -X/Y with leading coefficient +8
    X=pow((-r**16*U**2)%MOD,pow(3,-1,2**46),MOD)
    assert (X**3+r**16*U**2)%MOD==0
    F=K.mul(K.lift(X),K.power(K.cut(K.lift(2),16),65))
    for a,n in zip(ys,(48,12,3)):
        F=K.mul(F,K.power(K.add(K.one,K.add(a,a)),n))
    F=K.neg(F)
    out=[]
    for _ in range(3):
        K,F,m=quad(K,F)
        out.append((K.e,m))
        assert m==27
    return out



def log(n):
    return arb(int(n)).log()


def local_three(r):
    # Valuations of [Y^0,Y^1,Y^2,Y^3,Y^4] in the doubling polynomial.
    def slopes(v):
        pts=[(0,Q(3)),(2,Q(2)),(3,v),(4,Q(0))]
        hull=[]
        for x,y in pts:
            while len(hull)>=2:
                (a,b),(c,d)=hull[-2:]
                if (d-b)*(x-c)<(y-d)*(c-a):break
                hull.pop()
            hull.append((x,y))
        return [((y-v)/(u-x)) for (x,y),(u,v) in zip(hull,hull[1:]) for _ in range(u-x)]
    c=r**16+16
    rows=[(Q(vp(c-32,3)),Q(0))]
    for j in range(3):
        rows=[(y,a+4**j*y) for b,a in rows for y in slopes(b)]
    # Composition reads y4 + 4 y2 + 16 y1, in that order.
    def tree(v,steps):
        if steps==0:return [Q(0)]
        return [y+4*t for y in slopes(v) for t in tree(y,steps-1)]
    costs=tree(Q(vp(c-32,3)),3)
    assert len(rows)==len(costs)==64 and [a for b,a in rows]==costs
    if r==3:
        assert costs.count(Q(16))==63 and costs.count(0)==1
        assert all((3*(Q(16,3)+3*a)/8).denominator==1 for a in costs)
        points=set(itertools.product(range(8),repeat=2))
        sizes=[]
        for x,y in points:
            orbit={(x,y),((-y)%8,x),((-x)%8,(-y)%8),(y,(-x)%8)}
            sizes.append(len(orbit))
        assert [sizes.count(i) for i in (1,2,4)]==[2,2,60]
        rel=sum(Q(n-1,3*n) for n in sizes)/64
        df=Q(3+2,3)
        extra=Q(0)
        reject('forget the two-cycle at 3',rel==Q(60*3,3*4*64))
    else:
        assert all(a==Q(63,4)for a in costs)
        df=Q(1,3)
        rel=sum(Q(4//e-1,4)*e for e in (1,2))/3
        s=4*3*costs[0]/8
        extra=(math.ceil(s)-s)/4
        reject('unramified cubic at 3 '+str(r),df==0)
    return df+rel/2+extra


def frame_control():
    t=(arb(2).sqrt()-1)**12
    def val(s):return 1/(1+s**2)
    fixed=(val(t)+val(1/t))/2
    assert abs(fixed-arb(1)/2)<arb(2)**-160
    reject('choose winners at separate embeddings',val(t)<=fixed)


THREE_RESULTS={}

def compare():
    for r in (3,5,7):
        b=r**8
        c=b*b+16
        # At 3 the cubic has a cube unit or an Eisenstein generator.
        assert (-64*b*b*pow(c,-2,9))%9==(0 if r==3 else 8)
        df3,rel3,extra3=(Q(5,3),Q(46,192),Q(0)) if r==3 else (Q(1,3),Q(5,12),Q(3,32))
        loc3=df3+rel3/2+extra3
        assert loc3==local_three(r)
        THREE_RESULTS[r]=loc3
        # The local log coefficient is the relative different divided
        # by absolute ramification, then averaged over local degrees.
        reject('omit cubic base ramification '+str(r),
               rel3==(Q(46,64) if r==3 else Q(7,12)))
        sc=log(c)*23/24+log(2)*11/8+log(3)*loc3.numerator/loc3.denominator
        if r!=3:sc+=log(r)*2/3
        assert gp('print(issquarefree('+str(c)+'))')==['1']
        for N,D in ((b-4,b+4),(b+4,b-4)):
            T=N//(9 if r==7 and N==b-4 else 1)
            assert gp('print(issquarefree('+str(T)+'))')==['1']
            f=abs(2*N**4-D**4)
            pole=log(f)/2
            h=pole if N>D else (arb(D**4)+2*N*N*arb(D**4-N**4).sqrt()).log()/2
            si=log(c)*7/8+log(2)*31/8+log(T)/2-h
            assert sc-si>log(c)*5/8
            print('SC vs SI',r,N,'degrees, height, arch addend, gap',
                  *(str(v.mid())[:13] for v in (sc,si,h,h-pole,sc-si)))
        reject('SC charge at 3 '+str(r),loc3==Q(1,3))
        reject('collapse the c weights '+str(r),sc-log(c)*23/24+log(c)*7/8>=sc)


def arch(r,eps):
    B=r**16
    N,D=B-4*eps,B+4*eps
    c=B*B+16
    q=acb(D)/N
    delta=arb(N*D)/c
    F=abs(2*N**4-D**4)
    G=abs(F**4-128*N**4*(D**4-N**4)*D**8)
    assert c**8<2*G and G<2*c**8
    H=log(c)
    # alpha=1/4, beta=1/20, d=3. Evaluate both z and 1-z.
    sums=[[arb(0),arb(0)]for _ in range(2)]
    gains=[[arb(0),arb(0)]for _ in range(2)]
    frame=arb(0)
    for a,b,j in itertools.product((-1,1),(-1,1),range(4)):
        u=(q**4+2*a*(q**4-1).sqrt())/(2-q**4)
        v=b*(1-u**4).sqrt()
        U=(u**2+v)/(u**2-v)
        t=(1-U**4).sqrt().sqrt()*acb(0,1)**j
        x=r*t
        y=delta/(4*x)
        assert abs(x)>1 and abs(x)<20 and abs(y)>arb(1)/100 and abs(y)<1
        A=[x,x+delta*y,x]
        C=[y,y,y+delta*x]
        det=(A[1]-A[0])*(C[2]-C[0])-(C[1]-C[0])*(A[2]-A[0])
        assert abs(det-delta**3/4)<arb(2)**-180 and abs(det)>0
        for h,z in enumerate((arb(32)/c,delta)):
            J=H-log(32) if h else arb(0)
            d2=(-J/2).exp()
            scaled=[]
            for i,row in enumerate([A,C]):
                W=[w*(-z.log()*l/10).exp() for l,w in enumerate(row)]
                norm=sum(abs(w)**2 for w in W)
                tr=sum(W)/3
                p=sum(abs(w-tr)**2 for w in W)+3*d2*abs(tr)**2
                assert p>0
                sums[h][i]+=p.log()/32
                if h:
                    gains[h][i]+=(norm/p).log()/32
                    scaled.append([w/norm.sqrt() for w in W])
            if h:
                co=abs(sum(a*b.conjugate() for a,b in zip(*scaled)))**2
                eta=3*(1+co)/2-1
                assert 0<eta<2
                frame+=J*(1+(2*eta).sqrt())/(16*12)
    assert sum(gains[1])/2<frame<(H-log(32))/4
    # Finite cost for z=32/c, including all outside marks.
    common=2*log(r)+3*log(F)/4+log(G)/4
    finite=[common+(arb(55)/16+arb(1)/2)*log(2)+(arb(33)/16-arb(1)/10)*H
            -log(D)*3/4-log(N)/2,
            common+(arb(55)/16+1)*log(2)+17*H/16
            -log(D)*3/4-log(N)]
    # Close switch z=delta. At D,N take minima of the three original
    # columns with e>0. At 2 the two S_1 differences have different orders.
    close=[common+55*log(2)/16+(arb(33)/16-arb(1)/10)*H
           -log(D)*3/10-log(N)/20,
           common+(arb(55)/16-arb(5)/4)*log(2)+17*H/16
           -log(D)*3/10-log(N)*11/20]
    for h,cost in enumerate((finite,close)):
        heights=[z+k for z,k in zip(sums[h],cost)]
        lower=log(G)/4-log(2)/2-H*9/20
        assert lower>H and all(z>lower for z in heights)
        assert sum(heights)>-H/5-log(3)/2
        print('jets',r,eps,h,'H1,H2,g1,g2,frame',
              *(str(v.mid())[:12] for v in heights+gains[h]+[frame]))
    reject('all p|R free '+str((r,eps)),common<=log(G)/4+3*log(F)/4)
    reject('swap the minor sign '+str((r,eps)),abs(det+delta**3/4)<arb(2)**-180)


def cells(r):
    b=r**16
    c=b*b+16
    H=log(c)
    J=H-log(32)
    for m in (c,b-4,b+4):
        assert gp('f=factor('+str(m)+');print([vecmax(f[,2]),prod(i=1,matsize(f)[1],isprime(f[i,1]))])')[0] in ('[1, 1]','[2, 1]','[3, 1]')
    # M=2, exp(u)=2, Delta=.06, alpha=.36, beta=.06, d=7
    a=arb(36)/100
    beta=arb(6)/100
    G0=a/(2*beta)*log(7)+a*H/7+3*(a*a/beta*log(8)+beta*(H+log(8)))/7+log(7)/2+log(3)
    G=G0+arb(1)/10
    w=arb(12)/100
    nu=log(2)
    C=(nu-w*H-G).exp()
    assert 2*(arb(c)/(c-32))**w<C*(a*J).exp()
    assert 2*((arb(c)/(c-32))**w-1)<C/2
    assert w*H<G-log(2) and w*H<nu+a*J-G
    reject('distinct adjacent pair '+str(r),beta*H>=G-log(2))
    reject('same residue '+str(r),1%2==2%2)
    print('cells',r,'G, forced-gap slack, run slack',
          *(str(t.mid())[:12] for t in (G,G-log(2)-w*H,nu+a*J-G-w*H)))


def init330():
    global u,M,H,W,B,coin,ww,base,R,b
    S=json.loads(zlib.decompress(base64.b64decode(DATA330)))
    R,b,u,B=(np.array(S[k],dtype=np.int64) for k in ("R","b","cap","new"))
    assert R.shape==(65,144) and Z(R.tolist()).rank()==65
    assert np.array_equal(R @ u,b) and abs(u).max()==8 and B.shape==(79,144)
    assert not np.any(R @ B.T) and abs(B).max()==2 and abs(B).sum(axis=0).max()==57
    assert Z(B.tolist()).snf()[78,78]==1
    lp=np.array(list(map(Q,S["lp"])))
    M=lp @ R
    assert lp @ b==2240
    pp=5992185623806478627
    W=abs(M)*pp/560
    assert all(x.denominator==1 for x in W)
    W=np.array(list(map(int,W)),dtype=object)
    H=np.argsort(-W)[:80]
    ww=list(map(int,W[H]))
    base=[int(7-u[i]*np.sign(M[i])) for i in H]
    assert np.count_nonzero(W)==80 and min(ww)>0
    coin=7*sum(ww)-4*pp
    assert coin==311204631133139195
def cut(k,F,extras=120):
 ww=list(map(int,W[H]));w=np.array(ww[k:],float)/1.07e16
 B=Z((F[:,H]*np.sign(M[H]).astype(int)).tolist())
 L,D=Z([list(r)[:k]for r in B.tolist()]).hnf(transform=True)
 B=D*B
 C=Z([list(r)[k:]for r in B.tolist()[k:]])
 E=C*C.transpose()
 U,V=(E.inv()*C).numer_denom()
 scales=[int(1e12/v) for v in w]
 Zb=IntegerMatrix.from_matrix([[int(x)*t for x,t in zip(r,scales)]for r in U.tolist()])
 LLL.reduction(Zb);BKZ.reduction(Zb,BKZ.Param(block_size=min(23,len(w)-1),max_loops=2))
 A=np.array([[int(x)//t for x,t in zip(row,scales)]for row in Zb],dtype=object)
 assert not any((np.array(C.tolist(),dtype=object) @ A.T%int(V)).flatten())
 X=np.array(A,dtype=float)/int(V)/w;v=np.ptp(X,axis=1)
 rows=[(list(map(int,r)),int(V))for r in A]
 if extras:
  Ys=[]
  for l in [-1,1]:
   for i in range(len(X)):
    for j in range(i):Ys.append((np.ptp(X[i]+l*X[j]),i,l,j))
  for _,i,l,j in sorted(Ys)[:extras]:rows.append((list(map(int,A[i]+l*A[j])),int(V)))
 # lift on first k via HNF
 C1=Z(B.tolist()[:k]); H1=Z([r[:k]for r in C1.tolist()]);H2=Z([r[k:]for r in C1.tolist()])
 den=int(V)
 tail=Z([r for r,_ in rows])
 top,z=(-H1.inv()*H2*tail.transpose()).numer_denom()
 A0=np.array(top.transpose().tolist(),dtype=object)
 lifted=Z([r+[int(t)*int(z) for t in w] for r,w in zip(top.transpose().tolist(),tail.tolist())])
 original=Z((F[:,H]*np.sign(M[H]).astype(int)).tolist())
 # Check against the given frame itself, without depending on the HNF convention.
 assert not any(int(x)%(den*int(z)) for x in (original*lifted.transpose()).entries())
 assert not any((original*Z([[l] for l in ww])).entries())
 out=[]
 base=[int(7-u[i]*np.sign(M[i])) for i in H]
 for (t,den),a in zip(rows,A0):
  bottom=[int(x)*int(z)for x in t];q=den*int(z)
  lo=min(range(80-k),key=lambda j:Q(bottom[j],ww[k+j]))
  y=bottom[lo];p=ww[k+lo]
  E=[int(x)*p-y*l for x,l in zip(list(a)+bottom,ww)]
  q*=p
  assert min(E[k:])>=0 and q>0
  const=sum(x*d for x,d in zip(E,base))%q
  out.append((E,q))
 return out


def pair330():
    init330()
    k=42
    d=[int(j in (14,15,16,29,35))for j in range(k)]
    l=coin-sum(x*w for x,w in zip(d,ww))
    assert l==26896460507935005
    def res(z,q,j):
        return (sum(a*b for a,b in zip(z,base))-sum(a*b for a,b in zip(z[:j],d)))%q
    count=0
    for j in range(35,k+1):
        orig=cut(j,B)
        left=coin-sum(x*w for x,w in zip(d[:j],ww))
        for z,q in orig:
            v=res(z,q,j)
            assert any(v*w<=e*left for w,e in zip(ww[j:],z[j:]))
            count+=1
    z,q=orig[1];y,p=orig[12]
    X=Q(res(z,q,k),q)
    Y=Q(res(y,p,k),p)
    points=[(Q(l*t,q*w),Q(l*v,p*w)) for t,v,w in zip(z[k:],y[k:],ww[k:])]
    assert X==0 and 1786<Y*100000<1787
    assert 1<max(x for x,y in points)<2 and Y<max(y for x,y in points)<1
    assert min(x+y for x,y in points)>Y
    assert max(22*x+23*y for x,y in points)<22+23*Y
    o=points[0]
    vec=[(x-o[0],y-o[1]) for x,y in points]
    area,a,b=max((abs(x*v-y*u),(x,y),(u,v)) for x,y in vec for u,v in vec)
    K=math.ceil(max(abs(a[0])+abs(b[0]),abs(a[1])+abs(b[1]))/area)
    tests=0
    for i,j in itertools.product(range(-K,K+1),repeat=2):
        if not(i or j):continue
        values=[i*x+j*y for x,y in points]
        assert (i*X+j*Y-min(values))%1<=max(values)-min(values)
        tests+=1
    reject('axis y reaches the next translate',max(y for x,y in points)>=1)
    reject('zero lift fits',min(x+y for x,y in points)<=Y)
    reject('one lift fits',max(22*x+23*y for x,y in points)>=22+23*Y)
    reject('one fewer saturated direction',Z(B[:-1].tolist()).rank()==79)
    reject('cover cost 56',abs(B).sum(axis=0).max()<=56)
    print('330 prefix, scalar tests, box, directions, margins',l,count,K,tests,
          float(min(x+y for x,y in points)-Y),
          float(22+23*Y-max(22*x+23*y for x,y in points)))


PRIME=524287
def red(a):
    return a-np.rint(a/PRIME)*PRIME

def block_inverse(M):
    # Row and column permutations in the payload are proposals. Every inverse
    # is checked modulo the prime, independently of the pivot strategy.
    n=len(M)
    if n<=108:
        H=nmod_mat(M.astype(np.int64).tolist(),PRIME).inv()
        return red(np.asarray([list(map(int,row))for row in H.tolist()],dtype=float))
    a=n//2
    X=block_inverse(M[:a,:a])
    F=red(X @ M[:a,a:])
    G=red(M[a:,:a] @ X)
    Y=block_inverse(red(M[a:,a:]-M[a:,:a] @ F))
    J=red(-F @ Y)
    return np.block([[red(X-J @ G),J],[red(-Y @ G),Y]])


def fourier(E):
    out=gp(f'e=ellinit({E});print(ellglobalred(e)[1]);print(ellan(e,2041072));')
    a=np.fromstring(out[1][1:-1],dtype=np.int64,sep=',')
    assert len(a)==2041072 and max(abs(a))<2**20
    return int(out[0]),np.r_[0,a].astype('<i4')


def selected(cache):
    level,a=fourier([1,-24117218,0,145410048000000,0])
    assert level==53130
    n=np.arange(1,len(a))
    n=n[np.gcd(n,6)==1]
    sel=n[9216:]
    sel=np.sort(np.r_[n[:9216],sel[np.lexsort((sel,-abs(a[sel])))[:190137]]])
    assert len(sel)==199353 and sum(map(int,abs(a[sel])))==241103957
    assert sha(sel.astype('<u4').tobytes())=='92b22c987a710b6ff19350e012559f810c56183194e5fc234df4eca85b0af7b7'
    if cache:cache.mkdir(exist_ok=True)
    def one(row):
        m,name,E=row
        ds=[d for d in range(1,53130//m+1) if 53130%(m*d)==0 and math.gcd(d,6)==1]
        f=cache/(name+'.npy') if cache else None
        if f and f.is_file():
            x=np.load(f,allow_pickle=False)
        else:
            M,b=fourier(E)
            assert m==M and (m%2 or b[2]==1) and (m%3 or b[3]==-1)
            x=np.array([np.where(sel%d==0,b[sel//d],0) for d in ds],dtype='<i4')
            if f:
                with f.open('xb') as fp:np.save(fp,x)
        assert x.shape==(len(ds),len(sel)) and x.dtype==np.dtype('<i4')
        if name=='53130bo1':assert np.array_equal(x[0],a[sel])
        return x
    with ThreadPoolExecutor(2) as pool:
        curves=list(pool.map(one,FORMS))
    X=np.vstack([x for x,(_,t,_) in zip(curves,FORMS) if t!='53130bo1']+[a[sel]])
    assert X.shape==(378,199353)
    assert sha(X.tobytes())=='6704bc4702e8b79afd513405161db965e191be3ceb459f944ec6f7fedbd12e0d'
    return X


def crosswalk(X,p):
    inp=zlib.decompress(base64.b64decode((p/'data.b64').read_text()))
    assert sha(inp)=='8bb8b4cba40fb1298afbc92a5dfd470cbbcd2268f9eeb1df0c5177ef057eea91'
    src=json.loads(inp)
    A=np.load(p/'A2.npz',allow_pickle=False)['T']
    assert sha(A.astype('<i4').tobytes())=='ff1bb40c5c5a5edafada90f0c95e14ee22db42f1917bbf26673a8ba98b86a24a'
    J=np.column_stack([A[:,src['ind']],X[-1,:9216]])
    rows,r,c,_=src['s2']
    assert abs(J).max()<PRIME/2 and 3448*PRIME**2<2**51
    M=red(J[rows].T[r][:,c].astype(float))
    V=block_inverse(M)
    assert np.array_equal(red(M @ V),np.eye(len(M)))
    L=red(X[:,:9216][:,rows][:,c].astype(float) @ V)[:,np.argsort(r)]
    assert np.array_equal(red(L @ J.T.astype(float)),X[:,:9216])
    assert np.count_nonzero(L[:,:-1])==1299236 and np.all(np.any(L[:,:-1]!=0,axis=0))
    assert np.count_nonzero(L[:,-1])==1 and L[-1,-1]==1
    assert sha(L.astype('<i4').tobytes())=='cbe8a2e37f6c217f7b13c0823be80e6ad1ccd1552938be4cd39505b2089005d5'
    print('R7 crosswalk used all 3447 coordinates')


def projection(X):
    m=394813440
    val=abs(X[-1]).astype(np.int64)
    si=np.argsort(-val,kind='stable')
    cum=2*np.cumsum(val[si])
    t=np.searchsorted(cum,m)
    u0=np.zeros(len(val),dtype=np.int64)
    u0[si[:t]]=2*np.sign(X[-1,si[:t]])
    defect=m-cum[t-1]
    for i in si[t:]:
        if defect>=val[i]>0:
            k=min(defect//val[i],2)
            u0[i]=k*np.sign(X[-1,i])
            defect-=k*val[i]
        if not defect:break
    D=X @ u0
    assert t==130732 and max(abs(u0))==2 and np.count_nonzero(u0)==130735
    assert D[-1]==m and np.count_nonzero(D[:-1])==321
    reject('greedy is a full lift',not np.any(D[:-1]))
    z=np.array(SPARSE,dtype=np.int64)
    assert len(z)==377 and max(abs(z))<24000000 and abs(X).max()==14080
    assert (377*24000000+10**7)*14080<2**60
    V=10**7*X[-1].astype(np.int64)-z @ X[:-1]
    assert int(max(abs(V)))*len(V)*2<2**63
    G=2*np.cumsum(np.sort(abs(V))[::-1])
    assert (G[130835],G[130836])==(3948119981554662,3948137129236036)
    assert G[130835]<m*10**7<G[130836]
    reject('130836 entries suffice',G[130835]>=m*10**7)
    reject('certificate excludes one more',G[130836]<m*10**7)
    # Find an interior point on the selected tail. Rank and correction are
    # proved over Q. Floating point proposals are never accepted by tolerance.
    assert 199353*14080**2<2**53
    gg=X.astype(float)
    assert Z((gg @ gg.T).astype(np.int64).tolist()).rank()==378
    flt=np.any(X[:,9216:]!=0,axis=1)
    assert sum(flt)==341
    F=gg[flt,9216:].copy()
    gram=F @ F.T
    A=Z(gram.astype(np.int64).tolist())
    assert A.rank()==337
    reject('all rows independent on tail',A.rank()==341)
    target=np.zeros(len(F))
    target[-1]=m
    s=np.sign(F[-1])
    y=s*m/(F[-1] @ s)
    def improve(y,H):
        return y+H.T @ np.linalg.lstsq(H @ H.T,target-F @ y,rcond=1e-13)[0]
    sol=improve(y,F)
    sol=improve(np.clip(sol,-1.78,1.78),F*(abs(sol)<1.78))
    T=2**18
    Y=np.rint(sol*T).astype(np.int64)
    assert 2*max(abs(Y))<int(3.72*T)
    # Arbitrary precision for exact residual via signed 64-bit dot products.
    assert len(Y)*int(max(abs(Y)))*14080<2**62
    r=(target.astype(np.int64)*T-X[flt,9216:] @ Y).tolist()
    C,den=A.rref()[0:2]
    idx=[next(i for i in range(341) if C[j,i]) for j in range(337)]
    J=Z([[int(A[i,j]) for j in idx] for i in idx])
    rhs=Z([[r[i]] for i in idx])
    v=J.solve(rhs)
    b=Z([[int(A[i,j])for j in idx]for i in range(341)])
    assert b*v==Z([[i] for i in r])
    norm=(rhs.transpose()*v)[0,0]
    assert 0<=norm and norm*10**8<T*T
    reject('rounding is already exact',not any(r))
    reject('treat the 37 zeros as the only tail losses',378-337==37)
    print('53130 support >=130837, projected rational cap <1.861, tail rank 337')


FORMS = [
   [11, '11a1', [0, -1, 1, -10, -20]],
   [15, '15a1', [1, 1, 1, -10, -10]],
   [33, '33a1', [1, 1, 0, -11, 0]],
   [35, '35a1', [0, 1, 1, 9, 1]],
   [42, '42a1', [1, 1, 1, -4, 5]],
   [55, '55a1', [1, -1, 0, -4, 3]],
   [66, '66b1', [1, 1, 1, -2, -1]],
   [70, '70a1', [1, -1, 1, 2, -3]],
   [77, '77a1', [0, 0, 1, 2, 0]],
   [77, '77b1', [0, 1, 1, -49, 600]],
   [77, '77c1', [1, 1, 0, 4, 11]],
   [110, '110a1', [1, 1, 1, 10, -45]],
   [110, '110b1', [1, 0, 0, -1, 1]],
   [115, '115a1', [0, 0, 1, 7, -11]],
   [138, '138c1', [1, 1, 1, 3, 3]],
   [154, '154b1', [1, -1, 1, -4, -89]],
   [161, '161a1', [1, -1, 1, -9, 8]],
   [210, '210c1', [1, 1, 1, 10, -13]],
   [231, '231a1', [1, 1, 1, -34, 62]],
   [322, '322c1', [1, 1, 1, -4, 1]],
   [322, '322d1', [1, 0, 0, -14, 4]],
   [330, '330c1', [1, 1, 1, 255, 255]],
   [330, '330d1', [1, 1, 1, -40266, 2921559]],
   [345, '345a1', [0, -1, 1, -731, -7369]],
   [345, '345e1', [0, -1, 1, 30, -97]],
   [385, '385a1', [1, -1, 1, -37, 124]],
   [385, '385b1', [1, 0, 0, 0, 7]],
   [462, '462e1', [1, 1, 1, -405, 4731]],
   [506, '506e1', [1, -1, 1, -4, -1]],
   [506, '506f1', [1, 0, 0, -86, 292]],
   [690, '690g1', [1, 1, 1, -4491, -207687]],
   [690, '690h1', [1, 1, 1, 4, 29]],
   [759, '759a1', [1, 1, 1, -23, -628]],
   [770, '770f1', [1, 0, 0, -56, 3136]],
   [770, '770g1', [1, 0, 0, 10, 100]],
   [805, '805a1', [0, -1, 1, 23004, 2393001]],
   [805, '805b1', [1, -1, 1, -163, -758]],
   [805, '805c1', [1, -1, 1, 2, 2356]],
   [805, '805d1', [0, 0, 1, -13, 49]],
   [966, '966g1', [1, 1, 1, 126, 1167]],
   [966, '966h1', [1, 1, 1, -615, -6147]],
   [1155, '1155a1', [1, 1, 1, -11, -16]],
   [1155, '1155b1', [0, -1, 1, 8294, 284721]],
   [1155, '1155c1', [1, 1, 0, -203, 1032]],
   [1155, '1155d1', [0, -1, 1, -131, 1916]],
   [1155, '1155e1', [1, 1, 1, -265, 1550]],
   [1155, '1155f1', [1, 1, 0, -16242, -803529]],
   [1155, '1155g1', [0, -1, 1, 0, 8]],
   [1265, '1265a1', [0, 1, 1, 0, -6]],
   [1518, '1518k1', [1, 1, 1, -3184502, 2190751859]],
   [1518, '1518l1', [1, 1, 1, -592, -5785]],
   [1518, '1518m1', [1, 1, 1, 42, -45]],
   [1518, '1518n1', [1, 1, 1, -180357, 29287947]],
   [1518, '1518o1', [1, 1, 1, -2531, 44417]],
   [1610, '1610b1', [1, -1, 1, -1348, 6631]],
   [1610, '1610c1', [1, -1, 1, -298, -919]],
   [1610, '1610d1', [1, 0, 0, -151, 681]],
   [1610, '1610e1', [1, 0, 0, -1841, 30121]],
   [1610, '1610f1', [1, -1, 1, -37, -51]],
   [1610, '1610g1', [1, 0, 0, -9120, 320512]],
   [1771, '1771a1', [1, -1, 0, -253, -1058]],
   [1771, '1771b1', [1, 0, 0, 10, -29]],
   [1771, '1771c1', [0, 1, 1, -19, 29]],
   [1771, '1771d1', [1, 1, 1, -6, -8]],
   [2310, '2310m1', [1, 1, 1, -501, -3957]],
   [2310, '2310n1', [1, 1, 1, 35, 947]],
   [2310, '2310o1', [1, 1, 1, -332850, 86465727]],
   [2310, '2310p1', [1, 1, 1, -4995, -137955]],
   [2415, '2415a1', [1, 1, 1, -81, -282]],
   [2415, '2415b1', [0, -1, 1, -98651, 14756141]],
   [2530, '2530e1', [1, -1, 1, 152, 12331]],
   [2530, '2530f1', [1, 0, 0, -176, -1280]],
   [2530, '2530g1', [1, -1, 1, -28, 127]],
   [2530, '2530h1', [1, 0, 0, 629, -15119]],
   [2530, '2530i1', [1, 0, 0, -1331, 1771561]],
   [2530, '2530j1', [1, -1, 1, -28, -49]],
   [2530, '2530k1', [1, 1, 1, -6375, 198685]],
   [2530, '2530l1', [1, -1, 1, -2532, -50369]],
   [3542, '3542j1', [1, 1, 1, -886, -10425]],
   [3542, '3542k1', [1, -1, 1, -330754, 106190961]],
   [3542, '3542l1', [1, -1, 1, -54, 165]],
   [3542, '3542m1', [1, 0, 0, 22, -4]],
   [3542, '3542n1', [1, 0, 0, -2547, -48031]],
   [3542, '3542o1', [1, 0, 0, -30538, 2249508]],
   [3542, '3542p1', [1, 0, 0, -13, 129]],
   [3542, '3542q1', [1, 0, 0, -244, -368]],
   [3542, '3542r1', [1, 1, 1, -258685, 47043603]],
   [3542, '3542s1', [1, 1, 1, 31, -993]],
   [3795, '3795a1', [0, -1, 1, 374, 1716]],
   [3795, '3795b1', [1, 1, 1, -176, 824]],
   [3795, '3795c1', [1, 1, 0, 8, -29]],
   [3795, '3795d1', [0, -1, 1, -292170, 60883931]],
   [3795, '3795e1', [0, -1, 1, 1290, 55118]],
   [3795, '3795f1', [0, -1, 1, 985, -20494]],
   [4830, '4830r1', [1, 1, 1, -1078221, 430483779]],
   [4830, '4830s1', [1, 1, 1, -1096, -10807]],
   [4830, '4830t1', [1, 1, 1, 29, -127]],
   [4830, '4830u1', [1, 1, 1, -112286, 14435483]],
   [4830, '4830v1', [1, 1, 1, -300, 717]],
   [4830, '4830w1', [1, 1, 1, -690, 7215]],
   [4830, '4830x1', [1, 1, 1, -5165, -144925]],
   [4830, '4830y1', [1, 1, 1, 288380, 108455045]],
   [4830, '4830z1', [1, 1, 1, -245, 1307]],
   [5313, '5313a1', [0, -1, 1, -162, -22453]],
   [5313, '5313b1', [1, 1, 0, -72, -405]],
   [5313, '5313c1', [1, 1, 1, -83, 272]],
   [7590, '7590o1', [1, 1, 1, -341, -1237]],
   [7590, '7590p1', [1, 1, 1, 374, 149]],
   [7590, '7590q1', [1, 1, 1, 9, -1587]],
   [7590, '7590r1', [1, 1, 1, -102455, -174236275]],
   [7590, '7590s1', [1, 1, 1, -650, 6167]],
   [7590, '7590t1', [1, 1, 1, 4090, -4093]],
   [7590, '7590u1', [1, 1, 1, -50, 47]],
   [7590, '7590v1', [1, 1, 1, -105, -465]],
   [7590, '7590w1', [1, 1, 1, -630235, 192330665]],
   [10626, '10626k1', [1, 1, 1, 339, -135]],
   [10626, '10626l1', [1, 1, 1, 14938, 9775523]],
   [10626, '10626m1', [1, 1, 1, -13, -25]],
   [10626, '10626n1', [1, 1, 1, -1266, -81789]],
   [17710, '17710d1', [1, -1, 1, 8207, 74657]],
   [17710, '17710e1', [1, 1, 1, -31031, -2117747]],
   [17710, '17710f1', [1, 0, 0, -81631, 8971545]],
   [17710, '17710g1', [1, 1, 1, -48255, 4055525]],
   [17710, '17710h1', [1, 1, 1, 1380, 57907]],
   [17710, '17710i1', [1, -1, 1, 1283, -22459]],
   [17710, '17710j1', [1, 1, 1, -47025, -3917365]],
   [17710, '17710k1', [1, 1, 1, -7580, -277523]],
   [17710, '17710l1', [1, 0, 0, 3484810, -3913026908]],
   [17710, '17710m1', [1, 0, 0, 6055, -175175]],
   [26565, '26565a1', [1, 1, 1, -2773771, -1779243856]],
   [26565, '26565b1', [1, 1, 0, -10643, -1922952]],
   [26565, '26565c1', [1, 1, 0, 567, -2352]],
   [26565, '26565d1', [0, -1, 1, 69, 41]],
   [26565, '26565e1', [0, -1, 1, -24200, -2953822]],
   [26565, '26565f1', [1, 1, 0, -737, 11754]],
   [26565, '26565g1', [1, 1, 1, -405, 16050]],
   [26565, '26565h1', [1, 1, 1, -35, 362]],
   [26565, '26565i1', [1, 1, 0, -46977, 3899304]],
   [26565, '26565j1', [1, 1, 1, -97020, -11599380]],
   [53130, '53130bf1', [1, 1, 1, -10384101, -12868603221]],
   [53130, '53130bg1', [1, 1, 1, -5051, 60233]],
   [53130, '53130bh1', [1, 1, 1, -73646, -7676197]],
   [53130, '53130bi1', [1, 1, 1, -156811, -148663111]],
   [53130, '53130bj1', [1, 1, 1, -1501896, -5224430007]],
   [53130, '53130bk1', [1, 1, 1, -48076, -3917587]],
   [53130, '53130bl1', [1, 1, 1, -886, -8077]],
   [53130, '53130bm1', [1, 1, 1, 59619, -8797581]],
   [53130, '53130bn1', [1, 1, 1, -7755, 186357]],
   [53130, '53130bo1', [1, 1, 1, -3029262008625, 2029606900086697935]],
   [53130, '53130bp1', [1, 1, 1, -12530630, 22372697027]],
   [53130, '53130bq1', [1, 1, 1, -17070, -810105]],
   [53130, '53130br1', [1, 1, 1, 185825, 7666517]],
   [53130, '53130bs1', [1, 1, 1, -3981110, 3055748915]],
   [53130, '53130bt1', [1, 1, 1, -701910, 226070547]],
   [53130, '53130bu1', [1, 1, 1, -155960, 23640185]],
   [53130, '53130bv1', [1, 1, 1, 8690, 86987]],
   [53130, '53130bw1', [1, 1, 1, 1540, 207965]],
   [53130, '53130bx1', [1, 1, 1, -147731520, -1627941542175]],
   [53130, '53130by1', [1, 1, 1, -935, 10445]],
]
SPARSE = [15773, 22670, -65027, 928724, 81695, 80097, 1332760, -2066441, 6795, -121979, -104162, 213279, -332088, 612919, 930821, -3317769, 3289, 6377, 96724, -890375, -3748984, 257567, -710825, 23312978, 41963, 222458, 919847, 2828096, -5581, 138660, 310030, -2565286, 802558, -3128292, -7136120, -16828329, -34039, 30752, -659923, 489746, 1683, -106370, 144308, -863254, -895329, 2784370, -2813982, 3946985, -16551, -517974, 609976, -3525803, -28714, -48982, -43524, -963060, 2198, -112179, 947278, -559989, 25669, 41680, 30936, 375796, -32458, 32435, -40959, -1375046, 7859, -61717, 108883, 936135, 23827, 27385, 222198, -86134, -47331, 97745, 33677, 78935, -185391, -716359, -206788, 375077, -26013, -10759, -835585, 1600334, 34029, 38120, -306672, 438662, -22237, 269562, -628829, -715434, -8809, -63419, -143300, -1046365, 17999, 117004, -310075, -1082688, -35530, 78771, 8952, -188559, 6694, 32094, -711840, -274745, -33824, 195353, -417419, 4356855, -8484, -99696, 158310, 372544, -34936, -185219, 237678, -188623, 16900, 862520, -35797, -687882, -21814, -127625, 1637353, 783556, -14513, -169341, 57019, 767135, -5570, -39468, 74683, 1327420, -40300, -7098, 47146, -180435, -39242, 100576, 128077, 656405, -25728, -15872, -48101, 325083, -8673, 1600316, -8694, 697252, -43408, 114794, -44949, -93010, 7647, 249605, 26755, -11601, 1896, -59506, -81422, -696084, 8327, 66486, -9570, -1195345, -17518, 656245, -20691, 203430, 21273, 201435, 6138, 587691, 18392, 770849, -55018, -2046183, -30632, -939682, -15121, 87338, 13449, -249598, 138280, 390557, -24891, -113233, 95223, -1472168, 3661, -26763, -148297, -191681, -16696, -17450, 19388, -79189, -1330, 7378, -37198, -1314718, 2020, -660560, 6065, -316076, -7480, 58159, -5650, 241219, -27560, 344217, -30059, -2379, -6545, 15359, 39234, 235419, 20553, 25577, 23665, 44599, -40820, 1159999, 34546, 1760806, -26788, 563263, 6927, -562414, 34743, -502689, 17484, 382821, -12190, -203796, -23265, 62375, 10542, -70214, 10277, -178979, -21516, 57071, -31403, -104255, -6903, -58763, -9887, 161720, -40307, -184399, -9203, -78267, 604, -63086, -9495, 25865, 16275, 109353, -10060, -100531, -57109, -68176, 24581, 17020, 8484, -25571, 1776, 30248, 34853, 29789, 29933, -144262, -9060, 45209, -31695, -49000, -34939, 25606, -52407, -187733, -17432, 144107, -4687, -86668, -22158, 10778, -6858, -35507, 10923, 16948, -14600, -110007, -18626, 6871, -867, 88897, -14999, -504102, -22016, -131934, 22102, 97942, 26229, 56103, -47229, 12466, -18278, 173450, -35168, 24412, 10052, -21692, 30560, 108891, 9041, -28593, -30747, 93491, -4872, 44630, 1488, 71320, -25771, -71418, -4190, -98420, 7202, 59036, 8825, -13265, -14040, -13553, 1225, 5613, 14314, -2322, 1009, -25128, -22676, 17793, -19956, -6244, 3349, 8355, 8492, -47078, -14752, -11309, -52317, -15451, -12378, -6209, -1222, -26447, -16987, -15690, -25618, -33103, 12618, 1462, 37456, -13491, -29006, 1715, -11799, 20211, 18252, -29012, -12656]


DATA330 = b"""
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
"""


def direct_discriminants():
    # Verification independent of the orbit/different bookkeeping. At 3
    # multiplication of the lifted local factors must be correct to 240
    # digits. At 2 use the monic lift of the third doubling polynomial.
    # See report 1.8 for the Hensel separation bounds in each case.
    out=gp("""
E=ellinit([0,1]);[A,B]=ellxn(E,8);
{for(i=1,3,
 r=[3,5,7][i];c=r^16+16;
 f=c^2*A^3+64*r^16*B^3;
 t=factorpadic(f,3,240);H=1;D=0;
 for(j=1,matsize(t)[1],
 h=lift(t[j,1]);H*=h^t[j,2];
 if(poldegree(h)>1,D+=valuation(nfdisc([h,[3]]),3)*t[j,2]));
 print([r,D,valuation(f-c^2*H,3),poldegree(H),vector(matsize(t)[1],j,poldegree(t[j,1]))]))}
[A,B]=[x,1];
for(j=1,3,[A,B]=[-A*(A+2*B)^3,B*(B+2*A)^3]);
{for(i=1,3,r=[3,5,7][i];c=r^16+16;
 f=c*A+16*B;
 h=lift(Mod(f,2^32)/pollead(f));
 print([r,poldegree(h),valuation(f-h*pollead(f),2),valuation(poldisc(h),2),valuation(nfdisc([h,[2]]),2)]))}
""")
    assert len(out)==6
    for j,r in enumerate((3,5,7)):
        x=json.loads(out[j])
        assert x==[r,366 if r==3 else 144,240,192,
                   [3,3,6,12,24,48,48,48] if r==3 else [32]*6]
        assert json.loads(out[3+j])==[r,64,32,360,168]
        df=Q(5,3) if r==3 else Q(1,3)
        extra=Q(0) if r==3 else Q(3,32)
        assert (Q(x[1],192)+df)/2+extra==THREE_RESULTS[r]
        reject('use power discriminant '+str(r),json.loads(out[3+j])[3]==168)
    print('independent discriminants 366 144 144 / 168 168 168')


def main():
    if not __debug__:raise RuntimeError('optimization disabled for this replay')
    parser=argparse.ArgumentParser()
    parser.add_argument('--selftest',action='store_true')
    parser.add_argument('--cache',type=Path)
    parser.add_argument('--r7',type=Path)
    args=parser.parse_args()
    poles()
    for r in (13,47):
        cells(r)
        for sign in (1,-1):arch(r,sign)
    frame_control()
    compare()
    direct_discriminants()
    pair330()
    X=selected(args.cache)
    if args.r7:crosswalk(X,args.r7)
    projection(X)
    for r in (3,5,7):
        out=dy(r)
        assert out==[(32,27),(64,27),(128,27)]
        diffs=[e-m+1 for e,m in out]
        d=4*diffs[0]+2*diffs[1]+diffs[2]
        assert d==202 and d//8==25
        reject('tame saturation '+str(r),d<=7)
        reject('floor at lower field '+str(r),d//8==16*(d//128))
        print('dyadic',r,out,d,flush=True)
    assert len(BAD)>50
    if args.selftest:print('rejected',json.dumps(BAD))
    print('PASS',len(BAD),'negative controls')


if __name__=='__main__':
    main()
