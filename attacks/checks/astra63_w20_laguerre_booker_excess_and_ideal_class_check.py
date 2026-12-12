#!/usr/bin/env python3
"""W20 signed blocks and ideal classes. Run python3 -B FILE --selftest --work DIR
in a dedicated scratch directory (g++, OpenMP, gp, numpy, sympy, mpmath).
--work is a private, trusted resumable cache. --classes-only needs gp and SymPy.
Input census embedded as compressed ASCII, no checkout necessary. --repo ROOT also
checks archive and benchmark custody. No network, no external data at runtime.
Exact integer parts, separated from floating point experiments. See companion text.
"""
import argparse
import ast
import base64
from collections import Counter, defaultdict
import csv
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
import io
from math import comb, factorial, gcd, isqrt, log, prod
import os
from pathlib import Path
import struct
import subprocess
import tarfile
import zlib
import sympy as sp

if not __debug__:
    raise SystemExit('Enable assertions')


def digest(b):
    return sha256(b).hexdigest()


def gp(code,seconds=300):
    p=subprocess.run(['gp','-q','-f','-s','1750M'],input=code,text=True,capture_output=True,
                     timeout=seconds,check=True)
    assert not p.stderr,p.stderr[:600]
    return p.stdout.strip().splitlines()


REJECTED=[]
def reject(label,fn):
    try:
        fn()
    except AssertionError:
        REJECTED.append(label)
    else:
        raise AssertionError(('accepted',label))


def same(x,y):
    assert x==y,(x,y)


# Manifest from 290a9ee. ID, N, a, b, degree (not used for the charge).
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


def custody(root):
    a=root/'attacks'
    f=(a/'wave-15r/statements_only.tar').read_bytes()
    same(digest(f),'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8')
    with tarfile.open(fileobj=io.BytesIO(f)) as t:
        files=[m for m in t if m.isfile()]
        same((len(files),sum(m.size for m in files)),(41,314896))
        for m in files:
            assert t.extractfile(m).read()==(root/'statements_only'/m.name).read_bytes()
    for filename,signature in [
        ('astra63_w20_spar2_sf_n53130_check.py','e9027bd6ae60d7bbd8d47922eac0818907e632c7b075ea76af8f2d2fbbadf8af'),
        ('astra63_w20_radical_census_rf_and_e12_langsilverman_check.py','54bb1ff91c53f9045a1c44edd7d3b632325bfd329badfc7322577e0581afc3f3')]:
        data=(a/'wave-20'/filename).read_bytes()
        same(digest(data),signature)
        if '53130' in filename:
            same(ast.literal_eval(data.decode().split('ROWS = ')[1].split('\nLARGE')[0]),ROWS)
    print('custody: 41 tar members and both source manifests')


CENSUS='''
eNpNnEl2JSsSROdaiwb0zf43lm7XnFCeqtTHgKDHe177rfG/9rP097fz3/47+O/5vT+1RGL8zp86IrF/z09XzvxdTtzfWpyq
87dmZhu/bTp5yu+pSkbjv9OJNn/bVjJy3GD/rZFZGyB6i44joWq/vSkZ3Sza1CgiWffPaJFcv5mImvE1yXF+x83i/ruGki2G
Tl7MzZ9s2iSrRX2NcumTXtXl0vxr/D+TUad3J5uaG4CmNqpSPRbLqcr4Yn6blbu/syjZYjbkbU0/ethHPUSP3cnmj47Womtk
kRxq3+VdfcanK3ZEw6z7t55Mt3Pi3wUdfbJdsGPymldlE/XH6VjDpr4naHrIkWZto6+b6RnDm9G/UGfVXaIqGmz1Zsc2rUxH
f2uSnqoVn3bmptGTHqQ36at0rESdQ5vC6CYJRhezi+U6moZGuodOTqQv6Wjl8vFhNWJ4w+kV2bFSMfbASx3GGYqWL2sQfZaf
5vWIKc5Mt9igmuke27NeHU7lQ03nun3fjFL05303egwr/ri8eb+GUdesSia1YCfTOleuEk1rLTM9ps5wY3u0IJm8mqaTOmQ1
0zplX36JUcYff721gDOTsbftpTXj/fKb9uor4Zx5sIfVc8n9HeUNqtLncp/c9lcSqbl06ABxyQ4Hjdk2duatkAa91+/K0jW8
2sftHB3xyYGnQ9a6q4Gf1rincek2aQ1xMxhTl84sOyeHu/3TBuQs/t9IX/JjjJMj31iCQL6SGvE10p38VZecshHpQzpSx2e0
HZEB3aCoddnGqTPa8/wwq0BqenZtU28iPmq6/3RuzdB+ZzpGNF/6iriWBDV2LC4GKGbYoIZQS3XudFBl3SInWRnSB5Lj3kSw
dAecnlPrRgdc5Dj4CWI7thuN7Lu+rgPtEmWaYmdPOS9Zd3jjsu4YRi5zMhrv3cVc8+49Fl5auRLUu60dg52+ukGCoqukvLpR
AxSEvTL2rbnqaMVcueNdB/WlY/27+getQOsPxfFae4EaFMQlHUrZSU/yT6Zn2dAVIZH77blds6ci2uO2RU1O3KR6c1C0/3ru
HKrygI5ilsRtmLDLW8wkf2d7oHPfEtRY2teb1jWInq6sO2eS7NAoYngiysHyCkt4dDiHCVbRHRjJHEw1pvHiRqvwMFNR/tHU
wI7/t58BWd9xkDvpEwkNfEDWdXYiP/jkYP2ic1irCFzLdNCFe0l32h+k48NNO4s7InaUaV1ep0WrWvcxEtaJbpw5I2jMzH7o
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
'''


# Gauss reduction. The input [A,B,C] denotes (A,(-B+sqrt(D))/2).
def reduce_form(a,b,D):
    assert a>0 and D<0 and not (b*b-D)%(4*a)
    while True:
        b=(b+a-1)%(2*a)-a+1
        c=(b*b-D)//(4*a)
        if a<=c:
            if a==c:
                b=abs(b)
            assert gcd(a,b,c)==1 and b*b-4*a*c==D and abs(b)<=a<=c
            return a,b,c
        a,b=c,-b


@cache
def fac(x):
    # Large controls split by PARI; all factors are certified with isprime below.
    if x.bit_length()>83:
        text=gp('print(Vec(factor(%d)[,1]))\n'%x)[0]
        out={}
        y=x
        for p in ast.literal_eval(text):
            k=0
            while y%p==0:
                y//=p
                k+=1
            out[p]=k
        assert y==1
    else:
        out={int(p):int(e) for p,e in sp.factorint(x).items()}
    same(prod(p**k for p,k in out.items()),x)
    return out


def Q(x):
    return prod(p**(k//2) for p,k in fac(x).items())


def rad(x):
    return prod(fac(x))


def cls(a,b,wrong=None):
    c=a+b
    assert gcd(a,b)==1
    s=Q(a)*Q(c)
    d=-a*c//(s*s)
    g=1 if d%4==1 else 2
    D=d*g*g
    assert -a*c==d*s*s
    B,M=0,1
    factors=[]
    for p,k in sorted(fac(a+c).items()):
        if p==2:
            continue
        assert gcd(2*a*b*c*s,p)==1
        root=-b*pow(2*s,-1,p)%p
        assert (root*root-d)%p==0
        if k==1:
            continue
        power=8*(k//2)
        # Compute the inverse via a product of prime form powers in gp,
        # independently of the simultaneous Hensel/CRT lift and reduction.
        bp=(-g*root)%p
        bp+=p*((D-bp)%2)
        factors.append('Qfb(%d,%d,%d)^%d'%(p,bp,(bp*bp-D)//(4*p),power))
        v=p**power
        for _ in range(power.bit_length()):
            root=(root-(root*root-d)*pow(2*root,-1,v))%v
        assert (root*root-d)%v==0
        sign=1 if wrong in (p,'all') else -1
        B+=M*((sign*g*root-B)*pow(M,-1,v)%v)
        M*=v
    B+=M*((D-B)%2)
    form=reduce_form(M,B,D)
    assert form[0]<=M
    principal=f'Qfb(1,{D%2},{(D%2-D)//4})'
    return D,M,form,'print(Vec(qfbred('+('*'.join(factors) or principal)+')))'


# Counterfamily, positive-gap large square parts, and a mixed orientation test.
COUNTERS=[(3,43046731),(5,152587890627),(7,33232930569607),
          (11,45949729863572167),(17,48661191875666868483)]
EXTRA=[(2**69,1),(2**129,1),(2**189,1),(2**249,1),(2**339,1),(10**33,1)]


def class_run(work):
    raw=zlib.decompress(base64.b64decode(CENSUS))
    canonical='1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14'
    same(digest(raw),canonical)
    reject('census deletion',lambda:same(digest(raw[:-1]),canonical))
    T=[tuple(map(int,t.split(','))) for t in raw.decode().splitlines()]
    same((len(T),len(set(T)),max(t[0] for t in T)<=5000),(1350,1350,True))
    inputs=[]
    for R,a,b,c in T:
        assert a<=b and a+b==c and R==rad(a)*rad(b)*rad(c)
        inputs.append(('C',a,b))
        if a!=b:
            inputs.append(('C',b,a))
    same(len(inputs),2699)
    for ID,N,a,b,_ in ROWS:
        assert N==rad(a)*rad(b)*rad(a+b)
        inputs.append(('F'+str(ID),a,b))
        if a%2 and b%2:
            inputs.append(('O'+str(ID),b,a))
    for j,(a,b) in enumerate(EXTRA):
        assert rad(a)*rad(b)*rad(a+b)<a+b
        inputs.append(('E'+str(j),a,b))
    for q,r in COUNTERS:
        c=q*q*r-1
        assert q**16<r<2*q**16 and r%4==3 and r%q and Q(r)==Q(c)==1
        inputs.append(('Q'+str(q),1,c-1))
    # Raw ordered diagnostic (odd factors only) AND admissible normalization.
    rows=[]; primes=set(); commands=[]; expected=[]; exact=[]
    fields='id a0 b0 c R log_gap raw_D raw_mu a b wa wb wc D logrootdisc Q reduced_A reduced_B reduced_C half_log_mu coarse8 sharp8 J_over_2 upper_E8'.split()
    for ID,a0,b0 in inputs:
        a,b=(a0,b0) if b0%2 else (b0,a0)
        c=a+b
        R=rad(a)*rad(b)*rad(c)
        assert b%2 and gcd(a,b)==1
        for x in (a,b,c,a+c,a0+c):
            primes.update(fac(x))
        D0,_,f0,cmd=cls(a0,b0)
        commands.append(cmd);expected.append(f0)
        D,M,f,cmd=cls(a,b)
        commands.append(cmd);expected.append(f)
        mu=f[0];q=Q(a+c)
        assert M==q**8 and 1<=mu<=q**8
        if ID[0]=='Q':
            same(mu,int(ID[1:])**8)
        j=prod(p**(gcd(k,4)*w) for x,w in [(a,1),(c,1),(b,2)] for p,k in fac(x).items() if p!=2)
        crude=((a+c)//rad(a+c))**4
        assert crude<=M
        # 1/2 log j = 8*(J/16).  Minkowski interval [0,U].
        u=.5*(log(R//2)+log(rad(a+c))+5*log(2))+.5*log(4/3)
        rows.append([ID,a0,b0,c,R,log(c/R),D0,f0[0],a,b,len(fac(a)),len(fac(b)),len(fac(c)),D,.5*log(-D),q,*f,.5*log(mu),.5*log(crude),.5*log(M),.5*log(j),u])
        exact.append((ID,a0,b0,c,R,D0,f0,a,b,D,q,f,crude,j))
    for _,r in COUNTERS:
        primes.update(fac(r))
    commands.append('print(vecmin(apply(isprime,'+str(sorted(primes))+')))')
    check=gp('\n'.join(commands)+'\n')
    same(check[-1],'1')
    same([tuple(ast.literal_eval(t)) for t in check[:-1]],expected)
    fp=digest(''.join(str(r)+'\n' for r in exact).encode())
    print('forms',len(expected),'digest',fp)
    with (work/'classes.csv').open('w') as out:
        w=csv.writer(out,lineterminator='\n');w.writerow(fields);w.writerows(rows)
    for name,select in [('all',lambda i:True),('native',lambda i:i[2]%2),('gap',lambda i:i[3]>i[4]),('native-gap',lambda i:i[2]%2 and i[3]>i[4])]:
        g=[r for r in exact if r[0]=='C' and select(r)]
        print(name,len(g),'square,nontrivial,rawNontriv,coarseFail,tightNontrivial',
              sum(i[10]>1 for i in g),sum(i[11][0]>1 for i in g),sum(i[6][0]>1 for i in g),
              sum(i[11][0]>i[12] for i in g),sum(i[11][0]==i[10]**8>1 for i in g),
              'max',max(g,key=lambda i:i[11][0]))
    for ID,a0,b0,c,R,_,_,a,b,D,q,f,crude,j in exact:
        if ID[0] in 'FOEQ' or (b0%2 and c>R and f[0]>1):
            print('row',ID,a,b,c,R,D,q,f,'coarse',crude,'gap',round(log(c/R),5))
    # The inverse alone preserves the minimum; a single inconsistent split choice need not.
    for b in range(3,50000,2):
        if len([p for p,k in fac(b+2).items() if k>=2])<2:
            continue
        p=next(p for p,k in sorted(fac(b+2).items()) if k>=2)
        f,g=cls(1,b)[2],cls(1,b,p)[2]
        if f[0]!=g[0]:
            reject('one split sign',lambda:same(f[0],g[0]))
            same(cls(1,b,'all')[2][0],f[0]);print('mixed orientation',b,p,f,g)
            break
    else:
        raise AssertionError('missing mixed class witness')
    return fp


def groups():
    # SL2(5) -> PSL2(5); exponent multiplicities for the rotation restrictions.
    from itertools import product
    H=[m for m in product(range(5),repeat=4) if (m[0]*m[3]-m[1]*m[2])%5==1]
    one=(1,0,0,1)
    def mul(m,n):
        a,b,c,d=m;e,f,g,h=n
        return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)
    def order(m):
        z=one
        for j in range(1,121):
            z=mul(z,m)
            if z==one:
                return j
    counts=Counter(order(m) for m in H)
    same(counts,{1:1,2:1,3:20,4:30,5:24,6:20,10:24})
    for t,l,expect in [(10,1,[1,0,1,1]),(10,3,[0,1,1,1]),(6,1,[1,1,1,2]),
                       (10,5,[0,0,0,2]),(6,3,[0,0,2,2])]:
        w=[]
        for j in [1,1,3,5]:
            c=3 if len(w)==1 and t==10 else 1
            w.append(sum((i*c-l)%t==0 for i in range(-j,j+1,2)))
        same(w,expect)
    # Z[phi] exact, trace recurrence of symmetric powers.
    def mul2(x,y):
        a,b=x;c,d=y
        return a*c+b*d,a*d+b*c+b*d
    table={3:(1,0),4:(2,0),1:(0,0),5:(0,1),6:(1,-1)}
    for tag,x in table.items():
        for sign in (1,-1):
            y=tuple(sign*r for r in x)
            vals=[(1,0),y]
            for _ in range(4):
                vals.append(tuple(u-v for u,v in zip(mul2(y,vals[-1]),vals[-2])))
            same(tuple(u-v for u,v in zip(vals[5],vals[3])),(sign*{1:0,3:1,4:2,5:-2,6:-2}[tag],0))
            same(mul2(y,(sum(y),-y[1])),({1:0,3:1,4:4,5:-1,6:-1}[tag],0))
    reject('wrong induction',lambda:same([0,0,0,1],[1,0,1,0]))
    # At tame C3 take invariants after the symmetric power, not before.
    inv=lambda j:sum(i%3==0 for i in range(-j,j+1,2))
    same([inv(k) for k in (1,3,5)],[0,2,2])
    print('binary order counts and rotations',counts)


def local():
    v,t,y=sp.symbols('v t y')
    Y=(1-v)**2/(2*(1+v*v))
    same(sp.cancel((1-v**4)**2/(1+v)**8-Y/(4*(1-Y)**3)),0)
    same(sp.cancel(1-2*Y-2*v/(1+v*v)),0)
    for e in (4,8):
        w=[m for m in range(1,9) if any(all((i*k+(e-1)*m)%e==0 for k in [1,3]) for i in range(e))]
        same(w[0],e//2)
    for k in range(1,10001):
        f=2//gcd(k,2)
        same(f*4//gcd(f*k//2,4),8//gcd(8,k))
        s=F(k,2)+4*(1-F(gcd(k,8),8))
        same(s.denominator,1)
        plus=2*(2*k+4-F(gcd(4*k,8),2))-16*k
        minus=-24*k+16*k
        same(plus-minus,-8*(k//2))
        # Price relative to k/4 at this prime. Factor 1/2 is the split weight.
        same(8*(F(k,4)-F(1,2)*(1-F(gcd(4*k,8),8))),4*(k//2))
    reject('floor to ceiling',lambda:same(8*(1//2),8*((1+1)//2)))
    reject('coarse split slack',lambda:assert_le(5**8,5**4))
    for m in range(1,80):
        same([(i+8*m*7)%8 for i in range(8)],list(range(8)))
    print('Kummer identity, exact contact costs, power tests')


def assert_le(x,y):
    assert x<=y


def kernel(x,k):
    if not k:
        return 1
    return sum(F(comb(k-1,i-1),factorial(i))*x**i for i in range(1,k+1))


def abc():
    for x in [F(-3,2),F(19,7),0]:
        k=[F(1),x]
        for i in range(1,34):
            k.append(((x+2*i)*k[-1]-(i-1)*k[-2])/(i+1))
        y=F(7,5)
        for n,z in enumerate(k):
            same(z,kernel(x,n))
            same(kernel(x+y,n),sum(k[j]*kernel(y,n-j) for j in range(n+1)))
    # Exact Fourier constant-term projection in the group algebra of Q_+.
    # Identical rational keys => all formal coefficients agree, not just moments.
    for X in [64,193,512]:
        direct=defaultdict(F);project=defaultdict(F);diag=defaultdict(F)
        for c in range(2,X+1):
            for a in range(1,c):
                b=c-a
                if gcd(a,b)==1:
                    direct[F(c,rad(a)*rad(b)*rad(c))]+=F(1,c**4)
        for d in range(1,X+1):
            mu=int(sp.mobius(d))
            if not mu:
                continue
            basis=[(a,rad(a)) for a in range(d,X+1,d)]
            for a,i in basis:
                for b,j in basis:
                    if a+b>X:
                        break
                    c=a+b
                    project[F(c,i*j*rad(c))]+=F(mu,c**4)
                    if a==b and a>=2 and not a&(a-1):
                        diag[a]+=mu
        same({k:w for k,w in project.items() if w},dict(direct))
        assert diag and all(v==0 for v in diag.values())
    for t in range(1,256):
        same(1+int(sp.mobius(2)),0)
        j=2**t
        same(F(2*j,rad(j)**2*rad(2*j)),F(j,4))
    reject('absolute Mobius',lambda:same(sum(abs(int(sp.mobius(d))) for d in (1,2)),0))
    # 0.69 < log 2 < 0.70 by positive atanh series with geometric remainder.
    lo=2*sum(F(1,3**j*j) for j in (1,3,5))
    assert F(69,100)<lo<lo+F(2,7*3**7)*F(9,8)<F(70,100)
    assert (9*F(69,100)-5)*16>18*F(70,100) and (9*F(69,100)-5)*2>1
    assert 9**10<2**33
    for k in range(1000):
        same(1-1/(1+F(1,k+1)),F(1,k+2))
        assert 12*k+90>=16+2*(k+2)
    print('primitive Fourier coefficient equality: X=64,193,512; dyadic dilation 1..255')


def ranks():
    def M(n,r,channels,width):
        return sp.Matrix([[f(n+i-j) for j in range(r+1)] for f in channels for i in range(width)])
    i=sp.I
    A=lambda k:2**k+(-2)**k
    B=lambda k:(k+1)*2**k
    C=lambda k:(2*i)**k+(-2*i)**k
    for n in (9,16,53,128):
        same(M(n,4,[A,B],n.bit_length()).rank(),3)
        same(M(n,4,[C],n.bit_length()).rank(),2)
        same(M(n,4,[B],n.bit_length()).rank(),2)
        same(M(n,4,[A,A],n.bit_length()).rank(),2)
        same(M(n,4,[lambda k:2**k-2**k],n.bit_length()).rank(),0)
    reject('miss tied radius',lambda:same(M(9,1,[A],1).rank(),2))
    reject('forget multiplicity',lambda:same(M(16,2,[A,B],3).rank(),2))
    reject('add common poles',lambda:same(M(16,4,[A,A],3).rank(),4))
    # Geometry of the diagonal saddle (kappa=4).
    u=F(3,5);t=(1+u)**2/(4*u)
    same((t,2-4*u/(1+u),1+u-F(3,2)*t),(F(16,15),F(1,2),0))
    print('exact arithmetic rank mutations and saddle parameters')


FIELD=r'''
T=y^24 + 2972*y^22 + 3679898*y^20 + 2481329692*y^18 + 997779208055*y^16 + 246219901803000*y^14 + 37074451731805836*y^12 + 3315658834283552088*y^10 + 171003187877081579135*y^8 + 4962585350273641552108*y^6 + 77292072790866840981626*y^4 + 584745841710788132226572*y^2 + 1641894516353373789906025;
h=x^5-x^4-18*x^3-15*x^2+13*x+3;
K=nfinit(T);M=rnfequation(K,h);
print([polisirreducible(h),poldisc(h),polsturm(h),polisirreducible(T),polsturm(T),K.disc==41959^16,polisirreducible(M),poldegree(M)]);
print([#nfisincl(T,M),#nfisincl(h,M)]);
print(Vec(factor(poldisc(T))[,1]));
for(i=1,12,p=[2,3,5,11,17,29,101,479,41959,207709,7374659,73033019][i];V=idealprimedec(K,p);print([p,vecsort(Vec(factormod(h,p,1)[,1])),vecsort(apply(L->100*L.e+L.f,V))]));
X=Mod(Mod(1,4)*x,h);r=X^2+2*X+2;v=vector(5,i,X);for(i=2,5,v[i]=subst(lift(v[i-1]),x,r));print([subst(h,x,r)==0,prod(i=1,5,prod(j=i+1,5,v[j]-v[i]))==1]);
'''


def field_check():
    ev=[ast.literal_eval(v) for v in gp(FIELD)]
    same(ev[0],[1,41959**2,5,1,0,1,1,120])
    same(ev[1],[24,5])
    same([p for p in ev[2] if p<=2**30],[2,3,5,11,29,101,479,41959,207709,7374659,73033019])
    same(ev[-1],[1,1])
    types={2:10,3:3,5:10,11:5,17:4,29:5,101:2,479:5,41959:0,207709:2,7374659:10,73033019:5}
    for p,h,g in ev[3:-1]:
        e=types[p]
        same(g,{10:[102]*2+[110]*2,5:[101]*4+[105]*4,3:[103]*8,4:[104]*6,2:[102]*12,0:[302]*4}[e])
        same(h,{10:[5],5:[5],3:[1,1,3],4:[1,2,2],2:[1]*5,0:[1]*3}[e])
    print('signed field, exact embeddings and exceptional primes',ev[:2])


# Fixed-point error in each spin entry including every omitted fraction.
def round_bound():
    e0,e1=F(0),F(1)
    for j in range(7):
        e0,e1=e1,((84+2*j)*e1+max(j-1,0)*e0)/(j+1)+2
    # derivative by Cauchy at 1/6, sum d(m)m^(-10/7) <= (1+7/3)^2
    err=(F(2*22*2**30,2**96)*e1+F(4*(31*20+8),2**56)*6**7*F(1,5)*2*F(10,3)**2*2)
    print('entry error <',float(err))
    assert err<F(1,5000000) and e1<2**45
    return err


def svd_exact(rows):
    import numpy as np
    err=round_bound()
    # Sylvester on integer centers. Brackets are rational multiples of 1e-7.
    step=10**7
    for n in range(1,6):
        for r in (0,1,2,4):
            if r>=n:
                continue
            b=sp.Matrix([[rows[2*(n-1)+h][k-j] for j in range(r+1)]
                         for h in (0,1) for k in range(n,n+n.bit_length())])
            gram=step**2*b.T*b
            def pd(m):
                return all(m[:k,:k].det()>0 for k in range(1,r+2))
            def unit(z):
                return sp.eye(r+1)*(z*2**96)**2
            vals=np.linalg.svd(np.array(b.tolist(),dtype=float)/float(2**96),compute_uv=False)
            lo=int(vals[-1]*step);hi=int(vals[0]*step)
            assert pd(gram-unit(lo)) and not pd(gram-unit(lo+1))
            assert pd(unit(hi+1)-gram) and not pd(unit(hi)-gram)
            assert b.rows*b.cols<=30 and 6*err<F(2,10**6)
            print('singular brackets x1e7 before widening',n,r,lo,hi)


SPIN_SHA='f791234186ec82ca3aca188af796696f265ea5e0372c1d6a4dd24ead77d62d61'
EXACT_SHA='53490b775a480c6ac7bef48e00dc3726afd51014b7206c401c70f19365a46b01'
MIX='''
bfa50f3b3ec579a1 fe73b4dafd69f1f4 d96a45b96b731f4c
cedf31525fd8f6ed c5353ba1ec861495 1708cdbeb952ff74
aa94d4640d2c6211 08325d8914d01704 fcc72a038c34941e
bccfe355dcfb2521 5b8e37ca00843303 92bc0a842ae6a628
25b1685ba6ca8608 14bc9abe2bc6c38a b29140955331f8ea
022e2ce8353add57 9bf5029ad2c9f062 f7a6cf43d26ef0e9
f8164d40583e8988 ec05c6faf17cf32e e16fa9f98793932a
34ddb0eae42d5ff6 b0ff5cffce82610b b653c1e82703ba53
'''.split()


# SPOT

def independent_primes(work):
    # Factor both defining polynomials directly, including a high-end sample from each chunk.
    special=[2,3,5,11,29,101,479,41959,207709,7374659,73033019]
    samples=sorted(set(sp.primerange(3,4096))|{int(sp.prevprime(j<<22)) for j in range(1,257)})
    inputs=[int(p) for p in samples if p not in special]
    gpcode=FIELD.split('K=nfinit')[0]+r'''
check(p)={my(a=vecmax(factormod(h,p,1)[,1]),b=vecmax(factormod(T,p,1)[,1]),w=0,z,d,X);if(a==5,X=Mod(Mod(1,p)*x,h);z=vector(5,j,X);for(j=2,5,z[j]=z[j-1]^p);d=prod(i=1,5,prod(j=i+1,5,z[j]-z[i]));w=if(d==41959,5,6);if(d!=41959 && d!=-41959,error("orientation")));print([p,a,b,w])};
'''
    gpcode+='\n'.join(f'check({p})' for p in inputs)+'\n'
    expected={2:6,3:-3,5:6,11:-6,29:-5,101:-4,41959:2,207709:-4}
    # Index primes of projective order five: orientation still uses h, never T mod p.
    for line in gp(gpcode):
        p,a,b,w=ast.literal_eval(line)
        if a==5:
            assert b in (5,10)
            expected[p]=w if b==10 else -w
        else:
            expected[p]={(1,1):4,(1,2):-4,(2,4):1,(3,3):-3,(3,6):3}[a,b]
    assert len(expected)==len(inputs)+8
    def code(p):
        if p==2:
            return 6
        with (work/f'fr{p>>22}.bin').open('rb') as f:
            f.seek((p%(1<<22))//2)
            return int.from_bytes(f.read(1),'little',signed=True)
    for p,c in expected.items():
        same(code(p),c)
    for p,c in [(479,-1),(7374659,1),(73033019,-1)]:
        assert code(p) in [5*c,6*c]
    reject('wrong spin sign',lambda:same(-code(101),expected[101]))
    reject('global order-five labelling switched only at 7',lambda:same(6,expected[7]))
    reject('restored good Euler factor at P',lambda:same(code(41959),1))
    print('independent direct local comparisons',len(expected)+3)

def run_math(work,jobs):
    # Cache is scoped to the given work directory; never accept unverified outputs.
    def run(label,source,args,logfile):
        name='bin_'+label
        (work/(name+'.cc')).write_text(source)
        subprocess.run(['g++','-std=c++17','-O3','-march=native','-fopenmp',name+'.cc','-o',name],
                       cwd=work,check=True)
        with (work/logfile).open('wb') as f:
            subprocess.run(['./'+name,*args],env={**os.environ,'OMP_NUM_THREADS':str(jobs)},
                           cwd=work,stdout=f,check=True)
    run('spin',SPIN,['256'],'spin_run.log')
    sig=sha256();count=Counter()
    for j in range(256):
        part=(work/f'fr{j}.bin').read_bytes()
        same(len(part),2**21)
        sig.update(part)
        count.update(part)
    same(sig.hexdigest(),SPIN_SHA)
    independent_primes(work)
    print('prime codes odd primes (signed byte)',sorted((i-256 if i>=128 else i,v) for i,v in count.items() if i))
    same(sum(v for k,v in count.items() if k)+1,int(sp.primepi(2**30)))
    (work/'log.bin').write_bytes(b''.join(logtable()))
    exact=work/'exact.log'
    if not exact.exists() or digest(exact.read_bytes())!=EXACT_SHA:
        run('fixed',MOM.split('int main(')[0]+FIX,['log.bin'],'exact.log')
    same(digest(exact.read_bytes()),EXACT_SHA)
    rows=[list(map(int,r.split())) for r in exact.read_text().splitlines()]
    svd_exact(rows)
    # Use a byte-matched previously computed transcript or regenerate the floating experiment.
    path=work/'mom.log'
    if not path.exists() or digest(path.read_bytes())!='614f74360a7dd339d936a56f86e5d3793d0e8fa052b855045c129439d7f07324':
        run('mom',MOM,['256'],'mom.log')
    lines=path.read_text().splitlines()
    same(len(lines),320)
    same(' '.join(lines[1::40]).split(),MIX)
    numerical(lines,rows,work)


def numerical(lines,rows,work):
    import numpy as np
    import mpmath as mp
    ds={};a=0
    for i in range(0,len(lines),40):
        h=int(lines[i].split()[1]);a=a+np.array([list(map(float,l.split())) for l in lines[i+2:i+40]])
        ds[h]=a
    same(list(ds),[6,12,18,22,24,26,28,30])
    for n in range(1,6):
        k=n+n.bit_length()
        assert np.max(abs(ds[6*n][:k,:2]-np.array(rows[2*n-2:2*n],dtype=float).T[:k]/float(2**96)))<1e-8
    with (work/'blocks.csv').open('w') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow('h n r tag tau root condition diagonal cross'.split())
        for n in (1,2,3,4,5,6,8,12,16,24,32):
            for h in sorted(set([min(6*n,30)]+([18,24,26,28,30] if n>=5 else []))):
                a=ds[h]
                cases={'spin':a[:,:2],'theta':a[:,2:4],'V':a[:,4:6],'Hecke':a[:,6:8],
                       'phaseA':a[:,8:10]+1j*a[:,10:12],'phaseB':a[:,12:14]+1j*a[:,14:16]}
                for name,z in cases.items():
                    for r in (0,1,2,4):
                        if r>=n:
                            continue
                        ks=range(n,n+n.bit_length())
                        B=np.array([[col[k-j] for j in range(r+1)] for col in z.T for k in ks])
                        _,d,v=np.linalg.svd(B,full_matrices=False)
                        assert B.shape[0]>=r+1 and d[-1]>0
                        tau=d[-1];q=v[-1].conj();diag=cross=''
                        if name=='spin':
                            G=np.array([[sum(a[k-min(i,j),16+abs(i-j)] for k in ks) for j in range(r+1)] for i in range(r+1)])
                            diag=q@G@q;cross=tau**2-diag
                            assert diag>0
                            if h==min(6*n,30) and r in (0,4):
                                print('energy',n,r,tau**2,diag,cross)
                        out.writerow([h,n,r,name,tau,tau**(1/n),d[0]/tau,diag,cross])
    # Exact principal-part controls added in disk coordinates to a Hecke pair,
    # not described as poles of an actual Dirichlet L-function.
    mp.mp.dps=100
    for n in (5,8,16,32):
        z=ds[min(6*n,30)][:,:2]  # also test over spin to avoid relying on the Hecke control
        for name,g in [('single',lambda k:2**k),('pair',lambda k:(2j)**k+(-2j)**k),
                       ('double',lambda k:(k+1)*2**k),('cancel',lambda k:2**k-2**k)]:
            for tag,mat in [('Hecke',ds[min(6*n,30)][:,6:8]),('spin',z)]:
                stats=[]
                for r in (0,1,2,4):
                    B=mp.matrix([[mp.mpf(float(col[k-j]))+int(g(k-j).real)*(h==0) for j in range(r+1)]
                                 for h,col in enumerate(mat.T) for k in range(n,n+n.bit_length())])
                    s=mp.svd(B,compute_uv=False)
                    stats.append('%.6g/%.3g'%(s[r]**(mp.mpf(1)/n),s[0]/s[r]))
                print('plant',tag,n,name,*stats)

def logtable():
    # scaled lower approximants via 25 terms 2 atanh(t), t<=1/3.
    R=1<<60
    for j in range(65537):
        t=R*j//(131072+j)
        u=t*t//R
        v=t
        s=0
        for k in range(1,50,2):
            s+=v//k
            v=v*u//R
        yield struct.pack('<Q',s//8)
SPIN=r'''
#include <array>
#include <vector>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <cmath>
#include <algorithm>
#include <omp.h>
using namespace std;
using Z = uint64_t;
using W = __uint128_t;
struct Mod {
  Z p,inv;
  explicit Mod(Z p):p(p),inv(~Z(0)/p) {assert(p>2 && (p&1) && p<(1u<<30));}
  Z red(Z x)const { Z r=x-Z((W(x)*inv)>>64)*p; return r>=p?r-p:r; }
  Z recip(Z x)const {Z y=1;for(Z a=p-2;a;a>>=1,x=red(x*x))if(a&1)y=red(x*y);return y;}
};
template<int n> using Vec=array<Z,n>;
template<int n> struct Algebra:Mod{
  using A=Vec<n>; A h;
  explicit Algebra(Z p):Mod(p){
    if constexpr(n==5){h={red(20*p-3),red(20*p-13),red(15),red(18),1};}
    else {
      const char* s[]={"1641894516353373789906025","584745841710788132226572","77292072790866840981626","4962585350273641552108","171003187877081579135","3315658834283552088","37074451731805836","246219901803000","997779208055","2481329692","3679898","2972"};
      static const auto divs=[](const char** ss){array<array<Z,3>,12>a{}; for(int i=0;i<12;i++){W x=0; for(auto t=ss[i];*t;t++)x=10*x+*t-'0';for(int j=2;j>=0;j--,x>>=29)a[i][j]=x% (1u<<29);assert(!x);}return a;}(s);
      for(int i=0;i<n;i++){auto d=divs[i];h[i]=p-red((red((d[0]<<29)+d[1])<<29)+d[2]);}
    }
  }
  template<bool sq=false> A mul(const A& a,const A& b)const{
    Z z[2*n]={};
    if constexpr(sq){for(int i=0;i<n;i++){z[2*i]+=a[i]*a[i];for(int j=0;j<i;j++)z[i+j]+=2*a[i]*a[j];}}
    else for(int i=0;i<n;i++)for(int j=0;j<n;j++)z[i+j]+=a[i]*b[j];
    for(int i=2*n-2;i>=n;--i){
      if constexpr(n==12)if(i==2*n-6 && p>=(1u<<29))for(int j=0;j<=i;j++)z[j]=red(z[j]);
      Z t=red(z[i]); for(int j=0;j<n;j++)z[i-n+j]+=t*h[j];
    }
    A r;for(int i=0;i<n;i++)r[i]=red(z[i]);return r;
  }
  A times_x(const A&a)const{A r;for(int i=0;i<n;i++)r[i]=red(h[i]*a[n-1]+(i?a[i-1]:0));return r;}
  A power_x(int e)const{A z{0,1}; for(int j=30-__builtin_clz(e);j>=0;--j){z=mul<true>(z,z); if(e>>j&1)z=times_x(z);}return z;}
  int degree(A a)const{for(int i=n-1;i>=0;--i)if(a[i])return i;return -1;}
  int gcd_deg(A a)const{
    if(degree(a)<0)return n;
    A b=times_x(a); // replace with X^n-h reduced modulo a
    int u=degree(a); Z v=recip(a[u]);
    for(int i=0;i<n;i++)b[i]=red(2*p-h[i]+p*p-(i>=n-u?v*a[i-n+u]:0));
    int t=degree(b);
    while(t>=0){if(u<t){swap(u,t);swap(a,b);} if(!t)return 0;
      Z w=recip(b[t]);for(int i=u;i>=t;i--){Z q=red(w*a[i]);for(int j=0;j<=t;j++)a[i-t+j]=red(a[i-t+j]+p*p-q*b[j]);}
      u=degree(a);swap(a,b);swap(u,t);
    } return u;
  }
  A sub(A a,const A& b)const{for(int i=0;i<n;i++)a[i]=red(a[i]+p-b[i]);return a;}
};
int trace_code(Z p){
  // 0=nonprime, 1=order4, 2=bad P; +/-3= +/-1; +/-4= +/-2;
  // +/-5= +/-phi, +/-6= +/-(1-phi).  Positive 5/6 means order ten.
  if(p==41959)return 2;
  Algebra<5> h(p); Vec<5> x{0,1};auto f=h.power_x(p);int k=h.gcd_deg(h.sub(f,x));
  if(k==1)return 1;
  assert(k==0 || k==2 || k==5);
  int s=0;
  switch(p){
    case 3:case 11:case 29:case 479:case 73033019:s=1;break;
    case 5:case 101:case 207709:case 7374659:s=-1;break;
    default:{
      Algebra<12> a(p);Vec<12> one{1};auto g=a.power_x((p-1)/2);
      if(!k){int d=a.gcd_deg(a.sub(g,one));assert(d==0||d==2);s=d?1:-1;}
      else{
        if(k==2){
          auto yf=a.times_x(a.mul<true>(g,g));array<Vec<12>,12> cols;cols[0]=g;
          for(int j=1;j<12;j++)cols[j]=a.mul(cols[j-1],yf);
          for(int j=0;j<2;j++){Vec<12> t{};for(int i=0;i<12;i++)for(int l=0;l<12;l++)t[l]+=g[i]*cols[i][l];for(int l=0;l<12;l++)g[l]=a.red(t[l]);}
        }
        s=(g==one)?1:-1;one[0]=p-1;assert(s==1||g==one);
      }
    }
  }
  if(k==5)return 4*s;
  if(k==2)return -3*s;
  // Vandermonde of x, F(x),..., F^4(x); orientation +P = phi at order ten.
  array<Vec<5>,5> z;z[0]=x;z[1]=f;
  for(int j=2;j<5;j++){Vec<5> v{}; for(int l=4;l>=0;l--){v=h.mul(v,f);v[0]=h.red(v[0]+z[j-1][l]);}z[j]=v;}
  Vec<5> d{1};for(int j=1;j<5;j++)for(int i=0;i<j;i++)d=h.mul(d,h.sub(z[j],z[i]));
  assert(h.degree(d)==0 && (d[0]==41959%p || d[0]==p-41959%p));
  return (d[0]==41959%p?-5:-6)*s;
}
const int seg=1<<22;
string part(int j){return "fr"+to_string(j)+".bin";}
void classify(int j){
  auto path=part(j);FILE *fd=fopen(path.c_str(),"rb");if(fd){fseek(fd,0,SEEK_END);long bytes=ftell(fd);fclose(fd);if(bytes==seg/2)return;}
  vector<int8_t> v(seg/2,1);int L=j*seg;if(!j)v[0]=0;
  for(int p=3;p*p<L+seg;p+=2){int f=max(p*p,((L+p-1)/p)*p);if(!(f&1))f+=p;for(int i=f;i<L+seg;i+=2*p)v[(i-L)/2]=0;}
  for(int i=0;i<seg/2;i++)if(v[i])v[i]=trace_code(L+2*i+1);
  string tmp=path+".partial";fd=fopen(tmp.c_str(),"wb");assert(fd && fwrite(v.data(),1,seg/2,fd)==seg/2);assert(!fclose(fd)&&!rename(tmp.c_str(),path.c_str()));
  if(j%16==0){printf("block %d at %.1f\n",j,omp_get_wtime());fflush(stdout);}
}
int main(int argc,char**argv){int blocks=atoi(argv[1]);assert(blocks>0 && blocks<=256);
#pragma omp parallel for schedule(dynamic)
  for(int i=0;i<blocks;i++)classify(i);
}
'''
MOM=r'''
#include <array>
#include <vector>
#include <cmath>
#include <cassert>
#include <cstdio>
#include <algorithm>
#include <cstdint>
#include <string>
#include <omp.h>
using namespace std;
using U=uint64_t;using Z=int64_t;
constexpr int K=37,C=16,seg=1<<22,chunk=1<<16;
struct Val{int a=1,b=0,t=1,v=1;unsigned phase=0;};
static Val mul(Val m,Val n){Z a=Z(m.a)*n.a+Z(m.b)*n.b, b=Z(m.a)*n.b+Z(m.b)*(n.a+n.b),t=Z(m.t)*n.t,v=Z(m.v)*n.v;
  assert(max({abs(a),abs(b),abs(t),abs(v)})<1000000);return {int(a),int(b),int(t),int(v),(m.phase+n.phase)&0x0f0f0f};}
static Val powers[13][31];
static void init(){for(int c=-6;c<=6;c++)if(c && c!=-1 && c!=-2){
  auto a=powers[c+6];int s=c>0?1:-1;
  int d=abs(c);
  a[1]={s*(d==3||d==6?1:d==4?2:0),s*(d==5?1:d==6?-1:0),s*(d>=5?-2:d==4?2:d==3?1:0),0,0};
  for(int i=2;i<=30;i++){
    auto z=mul(a[i-1],a[1]);auto b=a[i-2];a[i]=(d==2?Val{0,0,0,0,0}:Val{z.a-b.a,z.b-b.b,z.t-b.t,0,0});
  }
}}
static U mix(U z){z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static const int kr13[]={0,1,-1,1,1,-1,-1,-1,-1,1,1,-1,1};
static Val local(int p,int e,int code){assert(code && e<=30); Val z=powers[6+code][e];
  int s=(p%3==1 && kr13[p%13]==1)?1:-1; z.v=(p==3||p==13)?0:((e&1)?s:1)*(e+1);
  z.phase=unsigned((mix(p+0x20261212ULL)&0x030303)*e)&0x0f0f0f;return z;}
static vector<signed char> prime;
struct Acc{ double row[K+1][C]{};double diag[K+1][5]{};U hash[3]{}; };
static const int heights[]={6,12,18,22,24,26,28,30};
static int c8(int x){return !(x&1)?0:((x&7)==1||(x&7)==7?1:-1);}
static int c4(int x){return !(x&1)?0:((x&3)==1?1:-1);}
static int c5(int x){const int a[5]={0,1,-1,-1,1};return a[x%5];}
int main(int argc,char **argv){init();int blocks=atoi(argv[1]);assert(blocks<=256 && blocks>0);int cap=blocks*seg;prime.resize(cap/2);
  for(int j=0;j<blocks;j++){FILE* f=fopen(("fr"+to_string(j)+".bin").c_str(),"rb");assert(f && fread(&prime[j*seg/2],1,seg/2,f)==seg/2);fclose(f);}
  vector<int> ps{2};for(int i=3;i*i<cap;i+=2)if(prime[i/2])ps.push_back(i);
  int L=1;
  for(int h:heights){int H=1<<h;if(H>cap)break;int count=(H-L+chunk)/chunk;vector<Acc> data(count);
#pragma omp parallel for schedule(dynamic)
    for(int block=0;block<count;block++){
      int start=L+block*chunk,end=min(H+1,start+chunk),len=end-start;
      vector<Val> v(len);vector<int> rem(len);for(int j=0;j<len;j++)rem[j]=start+j;
      for(int p:ps){if(p*p>=end)break;int code=p==2?6:prime[p/2];Val q[31];int known=1;q[1]=local(p,1,code);
        for(int j=((start+p-1)/p)*p-start;j<len;j+=p){int e=1;int x=rem[j]/p;while(x%p==0){e++;x/=p;}rem[j]=x;if(e>known){while(known<e){known++;q[known]=local(p,known,code);}}v[j]=mul(v[j],q[e]);}
      }
      Acc& acc=data[block];
      for(int j=0;j<len;j++){
        int m=start+j,p=rem[j];Val z=v[j];if(p>1)z=mul(z,local(p,1,p==2?6:prime[p/2]));
        int a=2*z.a+z.b,b=z.b,t=z.t,d=z.v;
        if(m==41959)assert(!a&&!b&&!t);
        acc.hash[0]+=mix((U(m)<<32)+unsigned(a));acc.hash[1]+=mix((U(m)<<32)+unsigned(b));acc.hash[2]+=mix((U(m)<<32)+unsigned(t));
        double x=-4*log(double(m));double v0=1./(double(m)*m);double w[K+5]={};w[4]=v0;w[5]=x*v0;
        for(int i=1;i<K;i++)w[i+5]=((x+2*i)*w[i+4]-(i-1)*w[i+3])/(i+1);
        int f=c8(m);double u[C]={double(a),double(b),double(t),double(t*f),double(d),double(d*f),double(c4(m)),double(c5(m))};
        for(int i=0;i<2;i++){int phase=(z.phase>>(8*i))&3,sgn=phase>=2?-1:1;int offset=8+4*i+2*(phase&1);u[offset]=sgn*a;u[offset+1]=sgn*b;}
        double wt=double(a)*a+double(b)*b;
        for(int k=0;k<=K;k++){
          for(int i=0;i<C;i++)acc.row[k][i]+=u[i]*w[4+k];
          for(int l=0;l<=4;l++)acc.diag[k][l]+=wt*w[4+k]*w[4+k-l];
        }
      }
    }
    printf("cut %d\n",h);
    for(int i=0;i<3;i++){U x=0;for(auto &b:data)x+=b.hash[i];printf("%016lx ",x);}puts("");
    for(int k=0;k<=K;k++){for(int j=0;j<C+5;j++){long double x=0;for(auto& a:data)x+=j<C?a.row[k][j]:a.diag[k][j-C];printf("%.17Lg ",x);}puts("");}fflush(stdout);L=H+1;
  }
}
'''
FIX=r'''
// Integer enclosure of spin rows for n<=5. |K_j(-4 log m)/m^2|<=1.
using I=__int128_t;constexpr I Z1=I(1)<<96,Z2=I(1)<<56;
static uint64_t logs[65537];
struct Ex{ I a[2][8]{}; };
static inline I mx(I w,I x){
  bool neg=w<0;I u=neg?-w:w;assert(u<=2*Z1);I y=(u>>56)*x+(((u&(Z2-1))*x)>>56);return neg?-y:y;
}
static void pint(I v){if(v<0){putchar('-');v=-v;}if(v>=10)pint(v/10);putchar('0'+v%10);}
static inline void add(Ex& acc,int m,int a,int b){
  if(!a&&!b)return;
  int h=31-__builtin_clz(m); U M=U(m)<<16;U l=M>>h, base=l<<h;
  I r=(I(M-base)<<56)/base;
  I w=Z1/(I(m)*m),s=(r*r)>>56;
  I x=4*(I(h)*logs[65536]+logs[l-65536]+r-s/2+((s*r)>>56)/3);
  assert(0<=x && x<84*Z2);
  I prev=0;
  for(int j=0;j<=7;j++){
    acc.a[0][j]+=w*a;acc.a[1][j]+=w*b;
    if(j==7)break;
    I z=(2*j*w-mx(w,x)-(j-1)*prev)/(j+1);prev=w;w=z;
  }
}
int main(int argc,char**argv){init();assert(argc==2);FILE* table=fopen(argv[1],"rb");assert(table && fread(logs,8,65537,table)==65537);fclose(table);
  prime.resize(1<<29);for(int j=0;j<256;j++){FILE* f=fopen(("fr"+to_string(j)+".bin").c_str(),"rb");assert(f && fread(&prime[j*seg/2],1,seg/2,f)==seg/2);fclose(f);}
  vector<int> ps{2};for(int i=3;i*i<(1<<30);i+=2)if(prime[i/2])ps.push_back(i);
  int L=1; Ex total;
  for(int h:{6,12,18,24,30}){int H=1<<h;int count=(H-L+chunk)/chunk;vector<Ex> data(count);
#pragma omp parallel for schedule(dynamic)
    for(int block=0;block<count;block++){
      int start=L+block*chunk,end=min(H+1,start+chunk),len=end-start;
      vector<Val> v(len);vector<int> rem(len);for(int j=0;j<len;j++)rem[j]=start+j;
      for(int p:ps){if(p*p>=end)break;auto z=powers[6+(p==2?6:prime[p/2])];
        for(int j=((start+p-1)/p)*p-start;j<len;j+=p){int e=1;int x=rem[j]/p;while(x%p==0){e++;x/=p;}rem[j]=x;v[j]=mul(v[j],z[e]);}
      }
      for(int j=0;j<len;j++){int m=start+j,p=rem[j];Val z=v[j];if(p>1)z=mul(z,powers[6+(p==2?6:prime[p/2])][1]);add(data[block],m,2*z.a+z.b,z.b);}
    }
    for(int i=0;i<2;i++){for(int j=0;j<=7;j++){I x=0; for(auto& d:data)x+=d.a[i][j]; total.a[i][j]+=x;pint(total.a[i][j]);putchar(' ');}puts("");}fflush(stdout);L=H+1;
  }
}
'''


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--work',type=Path,required=True)
    cli.add_argument('--repo',type=Path)
    cli.add_argument('--jobs',type=int,default=5)
    action=cli.add_mutually_exclusive_group(required=True)
    action.add_argument('--classes-only',action='store_true')
    action.add_argument('--selftest',action='store_true')
    args=cli.parse_args();assert 1<=args.jobs<=8
    args.work.mkdir(parents=True,exist_ok=True)
    if args.repo:
        custody(args.repo)
    same(class_run(args.work),'c75438eaaca217b3ece4e362c832dc07f5540938052903ef709f9efee7d3985e')
    local()
    if args.selftest:
        groups();abc();ranks();field_check();run_math(args.work,args.jobs)
    print('rejected',len(REJECTED),REJECTED)
    print('PASS: finite checks only; no universal analytic or height estimate tested')


if __name__=='__main__':
    main()
