#!/usr/bin/env python3
"""Coach 01 cross-check. Python 3.12 with cypari2, python-flint and SymPy.

Inputs are data only: the compressed census literal or its raw CSV, and
prime_traces.csv, a0.i32, a1.i32 from the authenticated genuine 2M packet.
No solver import, network, pickle, or execution of the census container.
--selftest runs the full computation plus negative controls. See audit for
analytic hypotheses, error proofs and limits of finite certification.
"""
from array import array
import argparse
import base64
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import sys
import zlib
from cypari2 import Pari
from flint import arb as A, arb_series, ctx
import sympy as sy

if not __debug__:
    raise SystemExit('Assertions required')
P, M = 41959, 2_000_000
GP = Pari()
GP.allocatemem(160_000_000, silent=True)
ctx.prec = 224
pi = A.pi()
negatives = []


def check(ok):
    if not ok:
        raise AssertionError('predicate failed')


def reject(name, predicate):
    try:
        check(predicate())
    except AssertionError:
        negatives.append(name)
    else:
        raise AssertionError('mutation survived: ' + name)


def digest(data):
    return sha256(data).hexdigest()


def load(packet):
    z = (packet / 'prime_traces.csv').read_bytes()
    assert digest(z) == 'beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b'
    d = [(packet / ('a%d.i32' % j)).read_bytes() for j in range(2)]
    assert digest(b''.join(d)) == 'efe3235f1a0564f94728769bdf61da8c2047c7819ef37767a3fb0260be3fdfe7'
    if sys.byteorder != 'little' or array('i').itemsize != 4:
        raise ValueError('requires little-endian 32-bit int array')
    c, b = (array('i', t) for t in d)
    prm = [tuple(map(int, row.split(b','))) for row in z.splitlines()]
    assert len(c) == len(b) == M+1 and len(prm) == 148933
    assert all((c[l], b[l]) == (x,y) for l,_,_,x,y in prm)
    return c,b,prm


def streams(c,b,prm):
    # V = V_1 and V' = V_8, not the virtual Adams fifth power.
    t = array('i', [0]) * (M+1)
    v, fac = t[:], t[:]
    t[1] = v[1] = 1
    for l,order,_,_,_ in prm:
        if l == P:
            t[l] = 0
        elif order in (5,10):
            t[l] = 2 if order == 5 else -2
        else:
            t[l] = c[l]
        v[l] = (0 if l in (3,13) else 2 if l%3 == 1 and pow(l,6,13) == 1 else -2)
        if l*l <= M:
            for n in range(l*l, M+1, l):
                fac[n] = l
    for n in range(2,M+1):
        if (l := fac[n]):
            m = n//l
            t[n] = t[l]*t[m] - (t[m//l] if m%l == 0 and l != P else 0)
            v[n] = v[l]*v[m] - (v[m//l] if m%l == 0 and l not in (3,13) else 0)
    ph = [None]*P
    for j in range(P-1):
        ph[pow(6,j,P)] = ((2,0),(-1,1),(-1,-1))[j%3]
    assert None not in ph[1:] and (t[2],v[2],c[P],b[P]) == (-2,-2,-1,0)
    v[0] = 1  # unused index
    for n in range(1,M+1):
        x,y = c[n],b[n]
        chi = (0,1,0,-1,0,-1,0,1)[n%8]
        re, im = ph[(n if n%P else n//P)%P]
        a, d = (x,y) if n%P else (0,0)
        vals = (a,d,t[n],t[n]*chi,v[n],v[n]*chi,x*re,y*re,x*im,y*im)
        if n == 100000:
            assert digest(v[:100001].tobytes()+bytes(400004)) == '7a1a00962fe114ba0aac01ffbf47c1f2a4adab96c9fbaa98553785cf12653034'
        if n == 1000000:
            vs = array('i', (v[j]*(0,1,0,-1,0,-1,0,1)[j%8] for j in range(1000001)))
            vs[0] = 1
            assert digest(vs.tobytes()+bytes(4000004)) == '51ca610b4e1a08cd9a850f56459b0051c3142715594ab72d0eeaca45d8abcb17'
        yield n, vals


phi = (1+A(5).sqrt())/2
labels = ('a','b','theta','theta8','V1','V8','twR','twI')


def decode(v):
    a,b,t,t8,x,y,r,s,i,j = v
    return (a+phi*b, a+(1-phi)*b,t,t8,x,y,(r+phi*s)/2,(i+phi*j)*A(3).sqrt()/2)


def blocks(packet, degree=32, jet=6):
    # Integer moments in n-n0, plus downward-rounded log and n^-2 moments.
    out, hi, n0 = [], 0, 0
    powers = [[0]*10 for _ in range(jet+1)]
    for n, vals in streams(*packet):
        if n > hi:
            hi = min(M, n+2*(n//16))
            n0 = (hi+n)//2
            assert 16*max(hi-n0,n0-n) <= n0
            H = [[0]*10 for _ in range(degree)]
        if any(vals):
            ell = int((A(n).log() * (1<<110)).floor().unique_fmpz())
            r = (1<<136)//(n*n)
            for row in powers:
                for i,a in enumerate(vals):
                    row[i] += r*a
                r *= ell
            u = n
            for row in H:
                for i,a in enumerate(vals):
                    row[i] += a*u
                u *= n-n0
                if not u:
                    break
        if n == hi:
            out.append((n0,[[A(v)/n0**j for v in row] for j,row in enumerate(H)]))
    # |a_n| <= 2 sqrt(n). In either embedding and the real/imaginary projections.
    J = [[] for _ in labels]
    for j,row in enumerate(powers):
        err = 2*M*isqrt(M+3000)*A(15)**j/2**136 + 6*j*A(15)**j/2**110
        assert err < A('1e-20')
        for dst,v in zip(J,decode([A(v)/2**(136+110*j) for v in row])):
            dst.append((-1)**j*(v+A(0,err))/factorial(j))
    print('blocks',len(out),'jet precision',jet,flush=True)
    return out,J


def kb(u,k):
    vals = [A(1),-u]
    for j in range(1,k):
        vals.append(((2*j-u)*vals[-1]-(j-1)*vals[-2])/(j+1))
    return vals


def fvalues(x,groups):
    # pi^(3/2) e^(-3x/2) T1(e^-x/pi). Taylor in each index cell.
    h = (-x).exp(); ans = [A(0)]*10
    err = A(0)
    for n,H in groups:
        z = 2*n*h
        if z > 77:
            break
        z2 = z*z
        ca = [z.bessel_k(0), -z*z.bessel_k(1)]
        for j in range(len(H)-2):
            ca.append((z2*(ca[j]+(ca[j-1] if j else 0))-(j+1)**2*ca[j+1])/((j+1)*(j+2)))
        for row, v in zip(H,ca):
            for i,a in enumerate(row):
                ans[i] += a*v
        if n>=16:
            # Bound K0(z/2) by exp(-z/2)*sqrt(pi/z).
            err += (n//8+2)*2*(2*n)**2*(-z/2).exp()*(pi/z).sqrt()*8/(7*8**len(H))
    r = (-2*h).exp()
    err += 2*r**(M+1)*((M+1)**2/(1-r)+2*(M+1)*r/(1-r)**2+r*(1+r)/(1-r)**3) * (pi/(4*(M+1)*h)).sqrt()
    return [4*h**3*(v+A(0,err)) for v in decode(ans)]


def gauss(groups, left, right, K=32, order=83):
    # GL on unit panels, Cauchy on the disk of radius one about the center.
    sums = [[A(0)]*(K+1) for _ in labels]
    ee = [A(0)]*len(labels)
    points = [A.legendre_p_root(order,i,weight=True) for i in range(order)]
    for j in range(left,right):
        h = A(j)+A('0.5')
        # Re(e^-x)>=exp(-h-1)/2; K0 <= sqrt(pi/(2v)) e^-v.
        d = (-h-1).exp(); q = (-d).exp()
        F0 = 8*(-3*(h-1)).exp()*(pi/(2*d)).sqrt()*q*(1+q)/(1-q)**3
        # Cauchy in generating parameter at 1/2 gives the bound for all k<=K.
        S0 = F0 * 2**K * (4+max(4*h/3,-4*h)).exp()
        E0 = (abs(h)+1)*(4*(h+1)).exp()*F0**2
        ge,te = S0/2**(2*order-2), E0/2**(2*order-2)
        for a,w in points:
            x = h+a/2
            f = fvalues(x,groups)
            pol = kb(4*x,K)
            for i,v in enumerate(f):
                mul = v*w/2
                for k,l in enumerate(pol):
                    sums[i][k] += mul*l
                ee[i] += mul*v*x*(4*x).exp()
        for i in range(len(labels)):
            ee[i] += A(0,te)
            for k in range(K+1):
                sums[i][k] += A(0,ge)
        print('panel', j, 'error ceilings', ge.str(4),te.str(4),flush=True)
    return sums,ee


def cusp(packet):
    groups,J = blocks(packet)
    W,E = gauss(groups,0,10)
    for label,row,energy in zip(labels,W,E):
        e = sum(k*t*t for k,t in enumerate(row))
        print('window',label,'k=1,2,4,8,16,32', *(row[k].str(12) for k in (1,2,4,8,16,32)),
              'energy32',e.str(11),'total',energy.str(11))
        assert e < energy and max(x.rad() for x in row)<A('0.000001')
    B,_ = gauss(groups,-5,0,K=6,order=60)
    ctx.cap=7
    z = arb_series([0,1]); w = 4*z/(1-z)
    gamma = ((3+w)/2).gamma()**2
    # Absolute positive polynomial majorant per dyadic shell, no oscillation claim.
    tail = [A(0)]*7
    for j in range(100):
        a = M<<j
        u = A(4)*A(2*a).log()
        # sum_{a<n<=2a} d2(n) <= a(1+log(2a))+2a
        price = (3+A(2*a).log())/a
        # |[z^k] Gamma((3+w)/2)^2 exp(-w log n)|, absolute coefficients
        for k in range(7):
            tail[k] += (3 if j==99 else 1)*price*sum(abs(gamma[m])*kb(-u,k)[k-m] for m in range(k+1))
    # j>=99: prices times positive polynomials of degree <=7 in log(2a)
    # have ratio <= (1+1/99)^7/2 < 3/5; first 100 shells more than suffice.
    for i,(name,row) in enumerate(zip(labels,J)):
        full = gamma*sum(v*w**k for k,v in enumerate(row))
        prefix = [full[k]-B[i][k]+A(0,'1e-40') for k in range(7)]
        assert all(x.rad()<A('1e-15') for x in prefix)
        print('prefix-bulk',name,*(v.str(13) for v in prefix))
    print('full cusp radii',*( (v+A('1e-16')).str(9) for v in tail))
    assert tail[0]<A('0.00002')
    return W,E


def contour(n=15000):
    conductor = [d-sum(i%3 == 2 for i in range(d-1,-d,-2)) for d in (2,4,6)]
    assert conductor == [1,3,4]
    bound = lambda d,e: 2**(2*d) * P**e * (n+12)**d
    G,U = bound(10,7),bound(12,8)
    K=0
    while 4**K < 3**K * (2**16*G):
        K += 1
    assert 4**(K-1) < 3**(K-1)*2**16*G and (F(9,8))**2>F(5,4)
    assert F(3,2)+F(9,8) == 7*(F(3,2)-F(9,8))
    assert (4+F(3,2)*F(9,8))/2 < 3 and 2*A(1).exp() < 8
    theta = (A(15)/32).atan()
    assert 2*pi*(theta.cos()-2*theta.sin())>A(1)/3
    assert 2*2*9*3*2*(2*P)**2 < 2**12*P**2
    factor = 2**(112+10*K+12)*P**2*U*G**6
    horizon = A(factor)*(-theta*n).exp()
    vertical = 19152917*(-(A(1)/4).atan()*n).exp()
    total = A('2.471168e-61') + 3*horizon/pi + vertical
    print('contour n,K,bitlengths G,U,B, edges, vertical, balance',n,K,G.bit_length(),U.bit_length(),factor.bit_length(),horizon.str(12),vertical.str(12),total.str(15))
    assert horizon < A('1e-150') and total < A('2.472e-61')
    return K


def Qlimit(prm):
    # Strip Schwarz-Poisson envelope, *uncompleted* Q'. Prime powers through M.
    trace = {1:10,2:-10,3:-2,4:0,5:0,6:2,10:0}
    C=A(0); m=0
    for l,order,_,_,_ in prm:
        n,k=l,1
        while n<=M:
            a = 2*(-1)**k if l==P else trace[order//gcd(order,k)]
            C += 2*A(a)/(k*(n+1)*A(n).sqrt())
            n*=l; k+=1; m+=1
    tail = 40/A(M).sqrt()
    gamma = ((1+pi*pi/48)/pi)**(A(5)/2)
    B = pi/2 * P**2 / (pi**(A(5)/2)) * gamma * (C+tail).exp()
    print('Q prime powers, Poisson finite log, remainder, Schwarz bound',m,C.str(54),tail.str(30),B.str(54))
    assert B>0 and B<A(10)**8 and B.rad()<A('1e-43')
    return B


def modular():
    def ev(N,n):
        R = GP(f'apply(h->mfcoefs(h,{n}), mfeigenbasis(mfinit([{N},2],0)))')
        return sorted(tuple(map(int,v))[1:] for v in R)
    a,b=ev(37,12)
    assert a[1]==-2 and b[1]==0 and all((x-y)%2==0 for x,y in zip(a,b))
    d=tuple((x-y)//2 for x,y in zip(a,b))
    V=list(zip(b,d));assert V[:2]==[(1,0),(0,-1)]
    def response(z):
        return tuple(sum(x*y for x,y in zip(z,v)) for v in (b,d))
    ternary=[]
    for z in product((-1,0,1),repeat=10):
        x,y=response((0,0)+z)
        if max(abs(x),abs(y))<=1:
            ternary.append(z)
    assert sy.Matrix(ternary).rank()==10
    # Box-covering radius: exact binary image and all lattice holes.
    A0={response(z) for z in product(range(2),repeat=12)}
    normals=[(s*y,-s*x) for x,y in V for s in (1,-1) if x or y]
    def slack(p,n):
        r,s=n;return sum(max(0,r*x+s*y) for x,y in V) - r*p[0] - s*p[1]
    def paid(p,n):
        r,s=n; h,k=p
        return sum(abs(r*x+s*y) for x,y in V if
                   ((h-x,k-y) if r*x+s*y>0 else (h+x,k+y)) in A0)
    B0=list(map(lambda v: sum(map(abs,v)),(b,d)))
    Z={p for p in product(*[range(-i,i+1) for i in B0]) if all(slack(p,n)>=0 for n in normals)}
    holes=Z-A0
    costs={p:min(F(slack(p,n),paid(p,n)) for n in normals if paid(p,n)) for p in holes}
    assert len(A0)==178 and len(Z)==184 and max(costs.values())==F(1,51)
    x=(50,1,1,1,1,50,1,25,50,50,35,1)
    assert response(x)==(51,306) and (1,6) not in A0 and min(min(j,51-j) for j in x)==1
    H=2**20; w=tuple(i-H*j for i,j in V)
    D,alpha=min((sum(abs(i-l*j) for i,j in zip(b,w)),l) for l in {F(i,j) for i,j in zip(b,w) if j})
    u=(99859,-99865,99865,-99865,-99865,99865,-99865,0,-24966,99865,99865,-99865)
    assert response(u)==(H,1) and max(map(abs,u))==99865 and 99864*D<H<=99865*D
    assert D==F(7340032,699051) and alpha==F(1,2*H+1)
    # Simultaneous symbolic weighted median: certify the subgradient inequalities
    # for H>=1 by evaluating the affine slopes at H=1 and H=2.
    def costsH(h):
        W=[i-h*j for i,j in V]; e=[2*i+j for i,j in V]
        deriv=sum(w*((z>0)-(z<0)) for z,w in zip(e,W))
        tie=sum(abs(w) for z,w in zip(e,W) if not z)
        return tie-deriv,tie+deriv
    assert all(0<=r<=s for r,s in zip(costsH(1),costsH(2)))
    assert sum(abs(2*i+j) for i,j in V)==21
    print('37 lambda=1 ternary_count',len(ternary),'binary holes',sorted(costs.items()),'mu=52/51 D',D,'height',max(map(abs,u)))
    # Oldforms at level 30, including the unscaled degeneracy. Sturm bound 12.
    f,=ev(30,12);g,=ev(15,12)
    g2=tuple(g[n//2-1] if n%2==0 else 0 for n in range(1,13))
    from sympy.matrices.normalforms import hermite_normal_form as hnf
    C=sy.Matrix([f,g,g2]); H0=hnf(C); L=H0.inv()
    assert (L*C).applyfunc(sy.denom)==sy.ones(3,12)
    r=sy.ilcm(*[int(sy.denom(x)) for x in L[:,0]])
    assert r==2
    assert gcd(*(int(2*x) for x in L[:,0]))==1
    # W_2 g=2g_2, W_2 g_2=g/2. The old degeneracy lattice at infinity
    # is not carried into itself; integral coefficients at all cusps differ.
    assert g2[1]==1 and F(g[0],2).denominator==2
    print('30 Sturm projection',list(L[:,0]),'r',r,'HNF',H0)
    return response,u,holes,costs


@lru_cache(None)
def fac(n):
    rows = list(zip(*[list(map(int,v)) for v in GP(n).factor()]))
    assert n == prod(p**k for p,k in rows) and all(GP(p).isprime() for p,k in rows)
    return dict(rows)


def triple(a,b):
    c=a+b; N=a+c
    assert b%2==1 and gcd(a,b)==1
    abc={**fac(a),**fac(b),**fac(c)}
    D=prod(p for p,k in {**fac(a),**fac(c)}.items() if k%2)
    f=isqrt(a*c//D); assert f*f*D==a*c
    # If D=1, a square eighth-root radicand would force b*f square.
    assert D!=1 or isqrt(b*f)**2!=b*f
    g=1 if D%4==3 else 2; delta=-g*g*D
    # Build the correctly oriented class by composing individual split prime forms.
    form=GP.Qfb(1,delta%2,((delta%2)**2-delta)//4)
    for l,k in fac(N).items():
        root=(-b*pow(2*f,-1,l))%l
        assert (root*root+D)%l == 0 and l%2==1
        B=(-g*root)%l
        if (B-delta)%2:
            B-=l
        A0=GP.Qfb(l,B,(B*B-delta)//(4*l))
        assert int(A0[1])**2-4*l*int(A0[2])==delta
        form *= A0**(8*(k//2))
    mu,B,C=map(int,GP.qfbred(form).Vec())
    assert abs(B)<=mu<=C and B**2-4*mu*C==delta and 3*mu**2<=4*D
    R=prod(abc); assert R%D==0
    # Exp(16 D_L,odd) for the depth-two field, including split + branch only.
    L16=1
    for l,k in {**abc,**fac(N)}.items():
        if l==2:
            continue
        if N%l==0:
            m=4*(k%2)
        elif b%l==0:
            m=16-2*gcd(8,k)
        else:
            m=16-gcd(16,k)
        L16*=l**m
        if D%l==0:
            assert m==15 and b*N%l and k%2
    assert L16 >= (D//gcd(D,2))**15
    # The dyadic-free part of the comparison, with the explicit Gauss slack.
    assert (3*mu**2)**15 <= 8**15*L16
    return mu,D


def tower(census):
    raw=census.read_bytes()
    if b"CENSUS='''" in raw:
        raw=zlib.decompress(base64.b64decode(raw.split(b"CENSUS='''",1)[1].split(b"'''",1)[0]))
    assert digest(raw)=='1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14'
    rows=[]; hit=Counter()
    for line in raw.splitlines():
        R,a,b,c=map(int,line.split(b','))
        assert a<=b and a+b==c and prod(fac(a*b*c))==R<=5000
        for j,k in ([(a,b),(b,a)] if a!=b else [(a,b)]):
            x,y=(j,k) if k%2 else (k,j)
            m,D=triple(x,y); rows.append((R,j,k,x,y,m,D))
            hit['D=1']+=D==1; hit['D=2']+=D==2
            hit['swaps']+=k%2==0; hit['nontrivial']+=m>1
            hit['R<c']+=R<c; hit['nontrivial,R<c']+=R<c and m>1
    assert len(set(rows))==len(rows)==2699 and hit['nontrivial']==106 and max(r[-2] for r in rows)==71
    print('census',len(rows),dict(hit),max(rows,key=lambda r:r[-2]),digest(str(rows).encode()))
    old=[(3,43046731),(5,152587890627),(7,33232930569607),(11,45949729863572167),(17,48661191875666868483)]
    for q,r in old:
        assert q**16<r<2*q**16 and r%4==3 and r%q
        m,D=triple(1,q*q*r-2)
        assert m==q**8 and D==q*q*r-1
    print('legacy q and b squarefree', [(q,all(j==1 for j in fac(q*q*r-2).values())) for q,r in old])
    for s,q in [(1,101),(2,5),(3,3)]:
        r=q**(16*s)+2
        while not (r%q and all(GP(z).issquarefree() for z in (r,q*q*r-2,q*q*r-1))):
            r+=4
        m,D=triple(1,q*q*r-2);assert r<2*q**(16*s) and D==q*q*r-1 and m==q**8
        print('triple-sqf s,q,offset',s,q,r-q**(16*s))
    for j in [69,129,189,249,339]:
        m,D=triple(2**j,1);print('power control',j,m)
    assert triple(10**33,1)[0]==43**8
    # Hensel family a=1, c=l^2 and 5^r | 1+l^2, with v_5 exactly r, l even.
    z=2
    for r in range(1,13):
        u=z if z%2==0 else z+5**r
        while (u*u+1)%5**(r+1)==0:
            u+=2*5**r
        assert (u*u+1)%5**r==0 and triple(1,u*u-1)==(1,1)
        z=(z-(z*z+1)*pow(2*z,-1,5**(r+1)))%5**(r+1)
    # S1b is an independent field test, not an abc order on S_2.
    count=0
    for p in (3,5,7,11,13,17):
        for r in (1,2,3,4):
            n=p**r; D=n**4-1
            assert D%p and (n**4-2)**2+4*D == n**8
            assert (2*n**4-1)**2-4*n**4*D==1
            assert 4*D<n**8 and n**4*D*4>1
            assert gcd(p,4*D)==1
            count+=1
    print('S1b pairs',count)
    return raw


def identities():
    # Polynomial identities modulo w^2=1-u^4, with independent formal u.
    u,w=sy.symbols('u w'); d=2*u**4-1; v=(1+2*u*u*w)/d
    def red(z):
        return sy.rem(sy.cancel(z).as_numer_denom()[0],w*w-1+u**4,w)==0
    assert red(v*v.subs(w,-w)-1) and red((1+v)**2*d-4*u**4*v)
    assert red(d*d*(1-v**4)+8*u**2*w*v*v)
    assert red(2*u**8*(1-v**4)+u*u*w*(1+v)**4)
    a,c,z=sy.symbols('a c z'); b=c-a; U=(b+2*z)/(a+c)
    assert sy.rem(sy.cancel(1-U**4+8*b*z*U**2/(a+c)**2).as_numer_denom()[0],z*z+a*c,z)==0
    # Normalized odd ledger relative to F: v(r Theta)-v(I_8)/e(L/F).
    for typ,e,y0,u0,r in [('c',8,1,0,-16),('b',8,1,0,-8),('r+',2,0,1,8),('r-',1,-4,-1,8),('q+',1,0,2,16),('q-',1,-8,-2,16)]:
        k=abs(u0)
        if typ in ('b','c'):
            surplus=2*((y0+8-gcd(8,y0))//2)+8*(typ=='c')
        elif u0>0:
            surplus=2*((4*k+8-gcd(8,4*k))//2)-16*k
        else:
            surplus=2*(-12*k+4-gcd(4,4*k))+16*k
        assert r+surplus == (-8 if typ=='q+' else 0)
        assert (4*u0+y0)*e%8==0
    for s in range(1,41):
        costs=[]
        for i in range(1,8):
            # q+ and q- exponents; r+ and r- exponents. At b,c round -i/8 to 0.
            Qplus,Qminus=8*s-i,2*i; Rplus,Rminus=-(i//2),i
            norm=(Qplus+Qminus+16*s*(Rplus+Rminus))
            j=F(norm,2)-4*s-i*F(16*s+2,16)
            costs.append(j)
        assert min(costs)==6*s+F(3,4) and costs.index(min(costs))==1
        if s==1:
            print('transverse',*[str(j) for j in costs])
        for k in range(1,200,2):
            # odd contact at p|D0: remains odd after every quadratic step.
            f=1; h=k
            for n in range(1,13):
                e=2//gcd(h,2); h=h*e//2; f*=e
                assert f*4//gcd(h,4)==4*2**n
                if n>=3:
                    assert F(1,2**(n+2)) < F(1,30)
    # Proportion correction at q=101; finite lower bound for prime zeta from odd primes <=2000.
    S=sum(F(1,l*l) for l in sy.primerange(3,2000))
    assert 1-3*S-F(1,101)<F(39,100)
    assert 1-3*(S+F(1,1999))-F(1,101)+F(1,25)-F(1,1000)>F(39,100)
    return red,u,w,v,d


def analytic(prm):
    # L_k^(-1)(u): no constant term for k>0. Integrate exactly, no quadrature.
    K=[None]+[[F((-1)**j*comb(i-1,j-1),factorial(j)) for j in range(1,i+1)] for i in range(1,21)]
    def gram(i,j,shift=0):
        return sum(a*b*factorial(k+l+1+shift) for k,a in enumerate(K[i]) for l,b in enumerate(K[j]))
    for i in range(1,21):
        assert all(gram(i,j)==F(i==j,i) for j in range(1,i+1))
    diagonal = 16*(A(3)/2).gamma()**4/(A(3).gamma()*(2*pi)**3)
    assert (diagonal*16*pi).contains(1)
    # Rademacher test on all signs at primes <=13, using actual quadratic traces
    # via the integer trace theta (same grouping; not the Tauberian proof).
    vec=[0,1]+[0]*12
    # generate from prime orders independently; t_13 determined from the table
    pr=[q for q,r,_,_,_ in prm[:6]]
    for l,r,_,x,y in prm[:6]:
        vec[l]={5:2,10:-2}.get(r,x)
    for n in range(4,14):
        if n in pr: continue
        l=next(t for t in pr if n%t==0);vec[n]=vec[l]*vec[n//l]-(vec[n//l//l] if n%(l*l)==0 else 0)
    def parity(n):
        return tuple(fac(n).get(p,0)%2 for p in pr)
    sums=Counter()
    for n in range(1,14): sums[parity(n)]+=n*vec[n]
    average=F(sum(sum(n*vec[n]*prod(t**e for t,e in zip(sign,parity(n))) for n in range(1,14))**2 for sign in product((1,-1),repeat=6)),64)
    assert average==sum(z*z for z in sums.values())
    assert 16*A(-30).exp()/(1-4*A(-50).exp()) < A('1e-10')
    s=sy.symbols('s')
    for m in range(2,42,2):
        for a in (0,1):
            ratio=F(1-2*a,4)-F(m-a,2)-F((2*m-1)*(2*m-3),8)
            assert ratio==-F((2*m-1)**2,8)
            assert sy.expand((s-m-F(1,2))*(s+m-F(3,2))-2*ratio-(s-1)**2)==0
    for j in range(2,101):
        nu=F(1,j); r=4*j; m=8*r+10; ell=m-2; lam=F(1,16*(r+1))
        assert 1-(r+1)*nu/2 < 0 and m%2==0
        assert ell-F(1,2)-6*r>0 and F(1,2)-lam-2*r*lam>0
    print('Laguerre Gram 20x20; signed expectation',average,'Booker polynomial and scale checks OK')
    return gram,average,sum(n*n*v*v for n,v in enumerate(vec))


def mutations(raw,algebra,level,analytic_data,K,prm):
    red,u,w,v,d=algebra
    response,z,holes,costs=level
    gram,avg,diag=analytic_data
    reject('census truncation',lambda:digest(raw[:-1])==digest(raw))
    reject('tower sign',lambda:red(d*d*(1-v**4)-8*u**2*w*v*v))
    reject('tower scaling',lambda:red(4*u**8*(1-v**4)+u*u*w*(1+v)**4))
    reject('drop one quadratic',lambda:2*4==16//gcd(16,3))
    reject('case A printed constant',lambda:F(49,8)>=F(27,4))
    reject('mixed orientation omitted',lambda:triple(1,439)[0]==9)
    reject('tilt first coordinate',lambda:response((z[0]+1,)+z[1:])==(2**20,1))
    reject('radius one',lambda:max(costs.values())<=0)
    reject('round down',lambda:99864*7340032>=699051*2**20)
    reject('bad local determinant',lambda:next((x,y) for l,_,_,x,y in prm if l==P)==(0,0))
    reject('squared signs kill square multiples',lambda:avg==diag)
    reject('Gram missing /u',lambda:gram(1,1,1)==1)
    reject('Gram missing k',lambda:gram(2,2)==1)
    reject('kappa mismatch',lambda:F(1,2)-F(3,8)==0)
    reject('horizontal count too small',lambda:4**(K-1)>=3**(K-1)*2**16*2**20*P**7*15012**10)
    reject('wrong Booker correction',lambda:F(-9,8)==F(-1,2))
    print('negative controls',len(negatives),', '.join(negatives))


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--packet',type=Path,required=True)
    a.add_argument('--census',type=Path,required=True)
    a.add_argument('--selftest',action='store_true')
    args=a.parse_args()
    p=load(args.packet)
    K=contour();Qlimit(p[2]); lv=modular();id0=identities();an=analytic(p[2]);raw=tower(args.census)
    if args.selftest:
        mutations(raw,id0,lv,an,K,p[2])
    cusp(p)
    print('PASS: finite certificates only; no inference of analytic continuation from a prefix')


if __name__=='__main__':
    main()
