#!/usr/bin/env python3
"""Exact Round 4 finite verifier. Python 3.10+, SymPy, GP elldata, C++17/GMP.
-B -O --selftest; --rebuild repeats the native and raw-symbol stages even if
verified local intermediates exist. No assertions suppressed by -O.
"""
import argparse, json, sys
from math import prod, factorial, gcd, comb
from fractions import Fraction as F
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import sympy as S
from verify_r3 import ck,reject,FAILS,ROOT,sha,load,logs,Z,gp
import core_r4 as core
import ray_r4 as ray
import test_r4 as tests
import lift_r4 as lift2

# HNF comparison in the Lane 3 old basis; compute all successive projection orders.
OLD=r'''
cf(a,m,d,f,C,q)={my(p=gcd(a,d),w=f*(a/p)/gcd(f,a/p)^2);if(m%w==0,(-1)^omega(p)*w*C[p*m/w+1,q])};
orders(X,A)={my(H=mathnf(X),K=mathnf(A),U,d=abs(matdet(H)),R=List(),q,T,Y,F,G,x);
 if(denominator(K^-1*H)!=1,error("containment"));G=(X*X~)^-1;
 for(j=1,matsize(A)[2],x=A[,j];q=denominator(H^-1*x);T=mathnf(concat(H,x));
  if(abs(matdet(H))!=abs(matdet(T))*q,error("column order"));H=T;
  U=G*x;F=1+x~*U;G-=U*U~/F;
  if(q>1,listput(R,[j,q])););
 if(G*(X*X~+A*A~)!=matid(matsize(X)[1])||H!=K,error("extent"));
 return([d/abs(matdet(K)),Vec(R)]);
}
run(N)={
 my(P=Vec(factor(N)[,1]),l=#P,divs=divisors(N),T=#divs,B=prod(i=1,l,P[i]+1)\6,b=B\T,X=List(),A=List(),g,s);
 for(i=1,T,my(d=divs[i],mf=mfinit([d,2],0),r=mfdim(mf),t=divisors(N/d),C);
  if(!r,next);C=mfcoefs(mf,max(B,b*d));
  for(j=1,#t,my(f=t[j]);for(q=1,r,
    listput(X,vector(B,n,if(n%f==0,f*C[n/f+1,q])));
    listput(A,vector(b*T,n,cf(divs[(n-1)%T+1],(n-1)\T+1,d,f,C,q)));
  )));
 g=#X;X=matrix(g,B,i,j,X[i][j]);A=matrix(g,b*T,i,j,A[i][j]);
 if(matrank(X)!=g||matrank(A)!=g||g!=mfdim([N,2],1),error("rank"));
 s=lcm(denominator(X),denominator(A));return([N,g,B,b*T,orders(s*X,s*A)]);
}
print([run(110),run(330)])
'''
RAW={'2730k':'6a43f6a3a9d3117d4d582ff4f5d7da39f329c2cf32777323693f1e6820023d3d',
     '3990g':'03839e7443890a1e80d5b7f67708ab195347dbca88ecf212081a7e6e232e839d',
     '4290u':'6820291594ab523e0a29f085f7628af90fd7e2ab6bb30c04ae2bc4f464080243'}

def orbit(n):
    p=list(S.factorint(n));ck(2 in p and 3 in p,'no elliptic points')
    return 1+prod(j+1 for j in p)//12-2**(len(p)-1)

def orders():
    v=gp(OLD);g=orbit(53130);sub=orbit(53130//23)
    for (N,d,B,m,(index,jumps)),x in zip(v,[1600,2**24*3**15*5**9*11**3]):
        ck(prod(q for j,q in jumps)==index==x and max(j for j,q in jumps)<=m,'old index')
    ck(g==13793 and sub==561,'local genus');print('old indices and jumps',v,'53130 local',g,sub,flush=True)
    return v

def same(a,b):ck(a==b,'mismatch')
def change(a,path,delta=1):
    v=deepcopy(a);x=v
    for i in path[:-1]:x=x[i]
    x[path[-1]]+=delta;return v

def model(t=4096,r=7):
    # y=(1,...,1,t,...,t), each repeated r times. Kernel witness z.
    y=S.Matrix([[1]*r+[t]*r]);z=S.Matrix([[0]*r+[1]*r]);I=S.eye(2*r)
    P=I-y.T*y/(y*y.T)[0];ck(P*P==P and y*P==S.zeros(1,2*r),'projection')
    ck(max(1-P[i,i] for i in range(2*r))<=S.Rational(1,r),'leverage')
    ck((z*P*z.T)[0]==S.Rational(r,1+t*t),'character')
    v=S.Matrix([-S.Rational(1)]*r+[S.Rational(1,t)]*r)
    u=S.Matrix([-t]+[0]*(r-1)+[1]+[0]*(r-1));ck(y*v==y*u==S.zeros(1,1) and (z*u)[0]==1 and (z*v)[0]==S.Rational(r,t),'width')
    return [t,r,2*r]

def cores(force):
    ck(sha('scripts/core_r4.py')=='f2b19dbf89504278a4accfb786d9b387d96e2c44a7976d6c744609aa70df686c','core code')
    rows=load('cores_r4.json');ck(set(rows)==set(RAW),'targets')
    for nm,row in rows.items():
        inp,meta=core.args(nm,row['row']);same(meta,row['meta']);same(row['target'],core.TARGETS[nm])
        cache=ray.CACHE/(nm+'-raw.json')
        if force or not cache.exists():
            ref=core.result(nm,row['row']);tag='reconstructed'
            if not cache.exists():cache.write_text(json.dumps(ref)+'\n')
        else:
            ck(sha(cache)==RAW[nm],'raw seal');ref=json.loads(cache.read_text());tag='sealed raw'
        same(row,ref);d,B,n,j,T,w,h,e,h0,h1=row['ladder']
        ck(row['peak_label']==inp[4][j-1] and e<=max(T,h)+1 and h1>=h0 and e>=w,'projector')
        ck(row['radius_e5']**2*(2*Z)>e*logs(2*n)[1]*10**5,'radius')
        print(nm,tag,'cup',row['target'][2],'alphabet',meta,'ladder',row['ladder'][:8],'radius E5',row['radius_e5'],flush=True)
    return rows

def bk(k):return F(7*k-8+gcd(k,8),8)
def gain(k):return F(k%8-gcd(k,8),8) if k%8 else F(0)
def coeff(j):return F(prod(16*i+1 for i in range(j)),16**j*factorial(j))
def v2(n):return (n&-n).bit_length()-1

def lift(k,u):
    e=4*(k-1)+v2(factorial(k-1));t=(1<<e)*u;q=t**16//16+1
    ck(t**16%16==0 and u%2==1 and gcd(q,coeff(k).numerator)==1,'primitive input')
    R=t*sum(coeff(j)*q**j for j in range(k));ck(R.denominator==1 and R%2==1,'odd lift');r=int(R)
    a,b=divmod((r**16+16)//1,q**k);ck(b==0 and gcd(a,q)==1,'exact pullback')
    return [k,u,e,q,r,sha256(a.to_bytes((a.bit_length()+7)//8,'big')).hexdigest()]

def fixed(k):
    x=1;P=17
    for i in range(1,k):
        t=(-(x**16+16)//P*pow(16*x**15,-1,17))%17;x+=P*t;P*=17
    for j in range(1,6):
        r=x+P*j
        if r%2 and (r**16+16)%(P*17):
            ck((r**16+16)%P==0 and P<=r<6*P and bk(k)==7*k//8,'exact fixed')
            return [k,r]
    raise ValueError('translate')

def geometry():
    x=S.symbols('x');tested=[]
    for k in range(2,13):
        A=sum(S.Rational(coeff(j).numerator,coeff(j).denominator)*x**j for j in range(k))
        # q=1+t^16/16; d(t*A(q))/dt=A+16(q-1)A'.
        der=S.Poly(A+16*(x-1)*A.diff(x),x);B=S.Poly(1,x)-S.Poly(1-x,x)*S.Poly(A,x)**16
        ck(der.as_expr()==(16*(k-1)+1)*A.coeff(x,k-1)*x**(k-1),'derivative')
        ck(min(i[0] for i,c in B.terms())==k and B.nth(k)==16*coeff(k),'leading')
        ck(coeff(k).denominator==1<<(4*k+v2(factorial(k))),'dyadic')
        tested.append([k,der.degree(),B.degree()])
    samples=[lift(8,coeff(8).numerator*u) for u in (1,3,5,7,11,13,17)]
    for k in range(1,2050):
        ck(bk(k)<=k-1 and bk(k)<=F(7*k,8) and bk(k)>=k//2 and gain(k)>=0,'loss bound')
        if k%8==0:ck(bk(k)==F(7*k,8) and not gain(k),'no repeat')
    ck(max((16*bk(k)/(16*(k-1)+1),k) for k in range(2,2049))==(F(112,113),8),'optimum')
    ck(F(7,113)<F(9,128) and F(1,8)-F(7,128)==F(9,128),'frontier')
    fixeds=[fixed(k) for k in (8,16,24,32,64,128)]
    print('geometry degrees',tested,'eighth lifts',len(samples),'fixed orders',[k for k,r in fixeds],flush=True)
    return {'lifts':samples,'fixed':fixeds,'polynomials':tested}

def analytic():
    u,x,z=S.symbols('u x z');a,b=S.symbols('a b');i=S.I
    D=S.Poly(z**2+z+1,z)
    # zeta(2s)^(z-z^2)/2 and adjoint(2s)^(-(z+z^2)/2)
    ck(S.expand(-z*z*a*a/2-z*(a*a-2)/2-(z-z*z)/2+(z+z*z)*(a*a-1)/2)==0,'second coefficient')
    for v in range(-17,18):
        e=z*v-(z-z*z)/2;ck(S.expand(e.subs(z,(-1+i*S.sqrt(3))/2)+S.Rational(v,2)-i*S.sqrt(3)*(v-1)/2)==0,'cubic exponent')
        ck(e.diff(z).subs(z,1)==S.Rational(2*v+1,2),'near-unit derivative')
        if v==1:ck(e.subs(z,-1)==0,'parity cancellation')
    # DFT and first two real derivatives in the presence of conjugate poles/zeros.
    U,V,W=S.symbols('U V W');ck(S.rem((U+z*V+z*z*W)*(U+z*z*V+z*W),D.as_expr(),z)==S.expand((3*(U**2+V**2+W**2)-(U+V+W)**2)/2),'DFT')
    ck(S.Matrix([[2,0],[4*a,-4*b]]).det()==-8*b,'two phases')
    ck(S.Matrix([[-x,x*x/2],[-2*x,2*x*x]]).det()==-x**3,'two dampings')
    # Explicit peak probability polynomials at -1, i, primitive third and 5th roots.
    for d in (2,3,4,5):
        Q=S.Poly(sum(x**j for j in range(d)),x);ck(Q.rem(S.Poly(S.cyclotomic_poly(d,x),x)).is_zero,'peak zero')
        weights=[F(1)];p=[F(1,d)]*d
        for _ in range(9):weights=[sum((weights[t-j]*p[j] for j in range(d) if 0<=t-j<len(weights)),F(0)) for t in range(len(weights)+d-1)]
        ck(sum(weights)==1 and max(weights)<F(3,10),'peak convolution')
        for v in range(1,8):
            y=sum(w*comb(100-j+v-1,v-1) for j,w in enumerate(weights))
            ck(comb(100-len(weights)+v,v-1)<=y<=comb(100+v-1,v-1),'leading convolution')
    # Transfer from cusp to pointed jets, arbitrary formal series and bulk.
    for xi in [-1,S.I]:
        N=12;H=[j*j-4*j+1 for j in range(N+1)];s=[(j+1)*(-1)**j for j in range(N+1)]
        def mul(A,B):return [sum(A[j]*B[k-j] for j in range(k+1)) for k in range(N+1)]
        w=[0]+[4*xi*S.Rational(1,5**j) for j in range(1,N+1)];W=[1]+[0]*N;v=[0]*(N+1)
        for c in s:v=[a+c*b for a,b in zip(v,W)];W=mul(W,w)
        E=[s[0]]+[sum(s[j]*comb(k-1,j-1)*(4*xi)**j*S.Rational(1,5**k) for j in range(1,k+1)) for k in range(1,N+1)]
        same(mul(H,E),mul(H,v))
    print('formal: cusp pullback through 12, 35 central orders, 4 probability filters, cubic DFT, two derivatives and two dampings',flush=True)

def controls(A,G,R):
    def test(label,b):reject(label,ck,b)
    def bad(label,obj,p,delta=1):reject(label,same,obj,change(obj,p,delta))
    # Exact core/radius and primitive-vs-wrong-lattice adversaries.
    for nm,a in A.items():
        r=a['row'];u=deepcopy(r);u[0][1]*=2
        reject('height-'+nm,core.args,nm,u);reject('duplicate-'+nm,core.args,nm,r+[r[-1]])
        bad('sign-'+nm,a,['target',1]);bad('cup-'+nm,a,['target',2]);bad('GS-'+nm,a,['ladder',7])
        bad('peak-'+nm,a,['peak_label']);bad('row-'+nm,a,['row',0,1],-2*r[0][1])
        e=a['ladder'][7];test('radius-'+nm,(a['radius_e5']-1)**2*(2*Z)>e*logs(2*a['ladder'][2])[1]*10**5)
    for x in G['old']:
        bad('index-'+str(x[0]),x,[4,0]);bad('step-'+str(x[0]),x,[4,1,0,1])
    test('dual-is-primal',G['old'][0][4][0]==1);test('index-inversion',F(1,1600).denominator==1)
    test('coordinate-radius',4096<=14);test('trivial-infinity-chain',orbit(2310)==0)
    # Roundoff and local geometry.
    for j in range(3):bad('lift-'+str(j),G,['geometry','lifts',j,4],2)
    reject('even-input',lift,8,2);test('degree-112',16*7+1==112)
    for m in (8,16,24):test('tensor-repeat-'+str(m),gain(m)>0)
    test('second-wild-credit',F(31,8)==F(27,8));test('reward-ramified',bk(7)==bk(8))
    test('mobile-fixed-swap',F(7,113)<=F(7,128));test('lost-margin',F(7,113)>=F(9,128))
    # Analytic and prefix tests: compare outward intervals with earlier overlap, including sign.
    w=R['14']['86000000'];ref=R['14'][str(1<<23)]
    for i in (0,1,2,3,4,5,6,7,8,9,10):bad('bin-'+str(i),w,[0,i])
    test('no-reversal',w[0][1]*ref[0][1]>=0);test('separate-positive',w[5][9]>=0)
    test('prefix-monotone',all(R['18'][str(c)][0][1]<0 for c in ray.CUTS))
    test('all-positive',max(R['20']['86000000'][0][3:6])>=0)
    test('wrong-collar-order',w[2][1]==w[6][1]);test('wrong-scale',w[5][1]==w[13][1])

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--rebuild',action='store_true');p.add_argument('--selftest',action='store_true');o=p.parse_args()
    ck(sha('scripts/verify_r3.py')=='90d5eeb5cf6a53c75fc8f8dcca5a1f189b811718393673c28afd9267b2269378','frozen R3')
    A=cores(o.rebuild);g={'old':orders(),'geometry':geometry(),'model':model()};same(g,load('frontier_r4.json'))
    analytic();T=ray.centres(o.rebuild);R=ray.rays(T);same(R,load('rays_r4.json'))
    print('n=14 base cross', [R['14'][str(c)][0][1] for c in ray.CUTS], 'n=20 between',R['20']['86000000'][0][3:6])
    tests.run(o.selftest)
    same(lift2.second(o.selftest),load("contacts_r4.json"))
    if o.selftest:controls(A,g,R)
    if o.selftest:
        ck(len(set(FAILS))==len(FAILS)>=30,"mutation count")
        print("negative controls rejected",len(FAILS)," ".join(FAILS))
    print('PASS: exact finite inputs and models, not asymptotic or formal certification')
