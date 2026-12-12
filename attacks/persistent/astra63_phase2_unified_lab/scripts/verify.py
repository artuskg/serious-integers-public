#!/usr/bin/env python3
"""Round 1 standalone finite certificate verifier. Python >=3.10 + SymPy + GP/elldata.
No network, no private paths, no imports from other project code. Run --selftest.
The generation programs are the source of the large GP census and log moments;
this replay independently checks the indicated scope, not the universal arguments.
"""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,prod,comb,ceil,factorial,lcm
from functools import lru_cache
from collections import Counter
from copy import deepcopy
import argparse, json, subprocess, hashlib
import sympy as s
ROOT=Path(__file__).resolve().parent.parent

def check(v,why='invariant'):
    if not v:raise ValueError(why)
def load(name):return json.loads((ROOT/(name+'.json')).read_text())
def gp(code):
    p=subprocess.run(['gp','-fq','-s','768M'],input=code,text=True,capture_output=True,timeout=420)
    check(p.returncode==0 and not p.stderr.strip(),p.stderr[-1000:]);return json.loads(p.stdout)
def prime(N):return list(s.factorint(N))
def genus(N):
    ps=prime(N);C=2**len(ps);psi=prod(p+1 for p in ps)
    check(prod(ps)==N,'squarefree')
    e2=prod(1 if p==2 else 2*int(p%4==1) for p in ps)
    e3=prod(1 if p==3 else 2*int(p%3==1) for p in ps)
    return 1+(psi-3*e2-4*e3)//12-C//2
@lru_cache(None)
def ap(E,p):
    a,b,c,d,e=E
    if p==2:return 2-sum((y*y+(a*x+c)*y-(x+b)*x*x-d*x-e)%2==0 for x in range(2) for y in range(2))
    return -sum((v if v<2 else -1) for v in (pow(((a*x+c)**2+4*((x+b)*x*x+d*x+e))%p,(p-1)//2,p) for x in range(p)))
def qvec(E,N,B):
    u=[0,1]
    for n in range(2,B+1):
        p=min(prime(n));u.append(ap(E,p)*u[n//p]-(p*u[n//(p*p)] if n%(p*p)==0 and N%p else 0))
    return u[1:]

def row(N,g,z):
    name,E,m,idx,rel,eps,tr=z
    check(g==genus(N) and int(name.rstrip('abcdefghijklmnopqrstuvwxyz'))==N,'genus/id')
    check(idx in (1,2) and rel%idx==0 and m>0,'axis saturation')
    check(tr==[ap(tuple(E),p) for p in (2,3,5,7)],'traces')
    check(eps==[-ap(tuple(E),p) for p in prime(N)] and set(eps)<={1,-1},'bad signs')

def cups(data):
    C={};r=[]
    for N,g,Z in data:
        for z in Z:
            row(N,g,z);name,E,m,idx,rel,eps,tr=z;check(name not in C,'duplicate');C[name]=(N,g,z);r.append((m,N,g,name))
    check(len(data)==952 and len(C)==3045,'census size')
    check(max(r)==(1447680,2130,425,'2130n'),'cup peak')
    for i in [1,2]:check(max(r,key=lambda t:F(t[0],t[i]**2))[3]=='1290h','ratio peak')
    check(sum(m>g*g for m,N,g,name in r)==35 and all(m<N*N for m,N,g,name in r),'scales')
    check(sum(z[3]!=z[4] for _,_,z in C.values())==162,'relative error count')
    print('cups',len(data),len(C),'peaks',max(r),max(F(m,N*N) for m,N,g,name in r))
    return C

# Independent fundamental-area computation from raw relative directions, not mspetersson or mslattice.
TRI=r'''
val(M,H,x,y)=[mseval(M,H[1],[x,y]),mseval(M,H[2],[x,y])]~;
cup(name,N)={
 my(E=ellinit(name),M,H,ds=divisors(N),w=vector(N),q,v,A,B,a,b,c,d,x,y,z,r,k=0,tot=0,t);
 [M,H]=msfromell(E);v=matrix(2,prod(i=1,#factor(N)[,1],factor(N)[i,1]+1));
 for(i=1,#ds,w[ds[i]]=val(M,H,+oo,1/ds[i]));
 for(i=1,#ds,c=ds[i];q=N/c;
  for(j=0,q-1,d=lift(chinese(Mod(c*j,q),Mod(1,c)));a=if(c==1,0,lift(1/Mod(d,c)));b=(a*d-1)/c;
   x=a/c;y=if(d,b/d,+oo);z=(a+b)/(c+d);
   A=w[c]+val(M,H,x,y)-w[gcd(d,N)];B=w[gcd(d,N)]+val(M,H,y,z)-w[gcd(c+d,N)];
   k++;v[,k]=A;tot+=A[1]*B[2]-A[2]*B[1];
  ));t=denominator(v);r=abs(matdet(mathnf(t*v)))/t^2;
 return([N,k,abs(tot)/(6*r)]);
}
'''
def triangles(C):
    names=['30a','37b','210e','222e','1290h','1938b','2130n','2310o','2534e']
    expr=[f'cup("{name}1",{C[name][0]})' for name in names]
    t=gp(TRI+'print(['+','.join(expr)+'])\n')
    for name,(N,k,m) in zip(names,t):check([C[name][0],prod(p+1 for p in prime(N)),C[name][2][2]]==[N,k,m],'triangle')
    check(len(t)==len(names));print('triangle cups',t)
    check(gp('E=ellinit([1,-8194,0,14336,0]);print([ellglobalred(E)[1],ellan(E,728)==ellan(ellinit("2534e1"),728)])\n')==[2534,1],'anti-dyadic Frey')

def dot(x,y):
    check(len(x)==len(y),'shape');return sum(a*b for a,b in zip(x,y))
def mv(A,x):return [dot(r,x) for r in A]
def sector(N,b,z,C):
    name,e,d,q,a,u,steps,h,R=z;n,g,c=C[name];m=c[2];k=2**len(e)
    check(n==N and e==c[5] and b==prod(p+1 for p in prime(n))//(6*k),'sign prefix')
    check(len(R)==len(h)==d and all(len(r)==b for r in R),'sector size')
    check(a==qvec(tuple(c[1]),n,b),'Euler')
    check(m%q==0 and (k*q)%m==0 and gcd(q,*h)==1,'response')
    check(dot(a,u)==q and mv(R,u)==h,'sector selector')
    rank=d;loss=1;P=list(s.primerange(2,b+1));check([p for p,v in steps]==P,'primes')
    for p,v in steps:
        rough=sum(all(j%t for t in P if t<p) for j in range(1,b+1))
        check(1<=v<=rank<=rough,'rough envelope');loss*= (4*p)**(rank-v);rank=v
    check(rank==1 and q<=loss,'first difference')
    return k*q//m

def sectors(data,C):
    Z={};counts=Counter();h1=m1=0;mat=[]
    for N,b,L in data:
        for z in L:
            ratio=sector(N,b,z,C);counts[ratio]+=1;name,e,d,q,a,u,steps,h,R=z;check(name not in Z);Z[name]=z
            if max(map(abs,u))==1:h1+=1;m1+=int(sum(map(abs,a))<C[name][2][2])
            mat.append('['+';'.join(','.join(map(str,r)) for r in R)+']')
    check(len(data)==34 and len(Z)==210 and counts=={1:120,2:84,4:6} and (h1,m1)==(73,66),'sectors')
    test='ok=1;\n'+''.join('ok=ok&&(mathnf('+M+')==matid('+str(M.count(';')+1)+'));\n' for M in mat)+'print(ok)\n'
    check(gp(test)==1,'integral image')
    print('sectors',len(Z),dict(counts),'ternary',h1,m1);return Z

def box(z,cert,u,m):
    name,e,d,q,a,_,steps,h,R=z;v=[dot(col,cert) for col in zip(*R)]
    check(dot(a,u)==q and mv(R,u)==h,'box feasible')
    val=F(dot(cert,h),sum(map(abs,v)));H=max(map(abs,u));check(0<val<=H,'dual')
    check(H==ceil(val)+(name=='222e'),'signed ceiling')
    return [ceil(val*m/(q*2**len(e))),H,val]

def mixed(name,m,B,ans,Z,C):
    d,u=ans;z=Z[name];a=z[4];w=len(a);h=z[7];q=z[3];k=len(B)
    check(d==1 and len(u)==w*k and k==2**len(z[1]) and m==C[name][2][2],'mixed size')
    j0=sum((v<0)<<i for i,v in enumerate(z[1]));check(B[j0]==z[8] and sum(map(len,B))==C[name][1],'mixed sectors')
    for j,A in enumerate(B):
        v=[sum((-1)**((i&j).bit_count())*u[w*i+t] for i in range(k)) for t in range(w)]
        if j==j0:check(mv(A,v)==[l*(m//q) for l in h] and dot(a,v)==m,'mixed target')
        else:check(not any(mv(A,v)),'mixed other')
    return max(map(abs,u))

def boxes(boxdata,mix,Z,C):
    bounds={name:box(Z[name],cert,u,C[name][2][2]) for name,cert,u in boxdata};check(len(bounds)==12)
    for name,m,B,ans in mix:
        check(mixed(name,m,B,ans,Z,C)==bounds[name][0],'mixed optimum')
    check(len(mix)==2);z=Z['222e'];k=[-3,0,0,0,1,1,2,1,1];u=next(t[2] for t in boxdata if t[0]=='222e')
    check(not any(mv(z[8],k)) and u[0]==89 and u[6]==87 and gcd(*k)==1,'integer gap')
    print('box endpoints unrestricted lower / sign upper',[(a,b[:2]) for a,b in bounds.items()])

def geom():
    v,u=s.symbols('v u');phi=lambda u:(1-u)**2/(2*(1+u**2));Y=1-u**4;z=phi(u)
    # (dv/T^3)/dy divided by (2T/(1+v²)), T^4=1-v^4
    lhs=(1+v*v)/(2*(1-v**4)*s.diff(phi(v),v))
    check(s.cancel(lhs+1/(8*phi(v)*(1-phi(v))))==0,'quartic')
    c=-u**2*s.diff(Y,u)/(8*Y*(1-Y)*s.diff(z,u))
    check(s.cancel(c+(1-2*z)/(16*z*(1-z)))==0,'ratio')
    beta=4*z*(1-z);check(s.cancel(c*s.diff(z,u)*beta*(1-beta)/s.diff(beta,u)+(1-2*z)**2/16)==0,'composition')
    for D in [2,8,16]:
        for k in range(1,513):check((k+D-gcd(D,k))//D==ceil(F(k,D)),'denominator')
    return True

def rad(n):return prod(prime(n))
def triple(a,b,c,H=None):
    H=a+c if H is None else H
    check(a+b==c and b%2==1 and gcd(a,b)==1 and H*H==b*b+4*a*c and gcd(b,H)==1,'boost')
    R=rad(a*b*c);r=rad(H);Q=prod(p**(e//2) for p,e in s.factorint(H).items());sf=H//(Q*Q)
    check(rad(4*a*c*b*b*H*H)==R*r and s.factorint(4*a*c*b*b*H*H)[2]==s.factorint(a*b*c)[2]+2 and H%(r*Q)==0,'radicals')
    J=prod(p**(gcd(16,k) if d==16 else 2*gcd(8,k)) for v,d in [(a*c,16),(b,8)] for p,k in s.factorint(v).items() if p!=2)
    check(J<=a*c*b*b<=H**4,'contact credit')
    check(F(H, R)**16*J/sf**4==F(H*H,R*r)**16*F(J,H**4)*F(r*Q,H)**16/Q**8,'class cancellation')
    return H*H,R*r

def symtests():
    geom();c=0
    for n in range(2,101):
        for b in range(1,n,2):
            if gcd(n,b)==1:triple(n-b,b,n);c+=1
    for a,b,t in [(48234375,121,48234496),(48384,15625,64009),(7,32761,32768),(4374,1,4375)]:
        print('boost H^2/Rprime',t,triple(a,b,t))
    print('primitive triples',c,'floor tests',1536)

# Independent dilation using both old coefficient bases, not the generating program's closed formula.
def mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def add(z,w):return (z[0]+w[0],z[1]+w[1])
def power(z,n):
    a=(1,0)
    for _ in range(n):a=mul(z,a)
    return a
def dilation(n,xi,K):
    if K==3:a=mul((4,0),xi);b=(1,0)
    else:a=mul((3,0),xi);b=add((1,0),xi)
    P=[(0,0)]*(n+1)
    for j in range(1,n+1):
        w=mul(power(a,j),power(b,n-j))
        for k in range(1,j+1):
            v=F(comb(n-1,j-1)*comb(j-1,k-1)*(-K)**k,5**n*factorial(k))
            P[k]=add(P[k],mul(w,(v,0)))
    return P

def scalar(coeff,weights):
    check(len(coeff)==len(weights),'moment shape');S=[F(0),F(0)]
    for c,(lo,hi) in zip(coeff,weights):
        check(lo<=hi,'moment order');S[0]+=min(c*lo,c*hi);S[1]+=max(c*lo,c*hi)
    return [v/2**160 for v in S]

def gram(n,xi,W):
    p=dilation(n,xi,3);check(p==dilation(n,xi,4),'dilation')
    if xi==(-1,0):check(p[n][0]==F(12**n,5**n*factorial(n)),'saddle')
    S=[F(0),F(0)];q=[F(0)]*(2*n+1)
    for c in zip(*p):
        for binding in W[:2]:
            l,r=scalar(c,binding);S[0]+=min(l*l,r*r) if l*r>0 else 0;S[1]+=max(l*l,r*r)
        for i,x in enumerate(c):
            for j,y in enumerate(c):q[i+j]+=x*y
    D=scalar(q,W[2]);delta=[S[0]-D[1],S[1]-D[0]]
    return [[(a*10**9)//1,ceil(b*10**9)] for a,b in (S,D,delta)]

def block(z,t):
    n,B,sh,cnt,M=z;check(B==min(32**n,2**20) and cnt[0]==B-1,'horizon')
    check(cnt[2]==s.primepi(sh[1])-s.primepi(sh[0]-1),'window')
    a=[n,B,sh,cnt,[[gram(n,xi,w) for w in M] for xi in ((-1,0),(0,1),(F(3,5),F(4,5)))]]
    check(a==t,'finite interval');return a[-1][0]

def angular(data):
    check([z[0] for z in data['blocks']]==[1,2,3,4,12] and len(data['summary'])==5)
    for z,t in zip(data['blocks'],data['summary']):print('tangent',z[0],block(z,t))
    check(6**44<2**(5*25),'Cauchy base') # sigma=18/11, use absolute convergence at 47/44.
    # Plancherel weights for Laguerre K_j^(-1), and L_j-L_(j-1), derivative identity.
    x=s.Symbol('x')
    for j in range(1,10):
        K=sum((-x)**i*s.binomial(j-1,i-1)/s.factorial(i) for i in range(1,j+1))
        check(s.expand(K-s.laguerre(j,x)+s.laguerre(j-1,x))==0,'L basis')
        check(s.expand(s.diff(K,x)+s.laguerre(j-1,x))==0,'derivative')
    # Reverse a multiple Laurent jet at an exact boundary point.
    for k in range(1,10):
        A=F(-15,16);B=F(-3,8);c=[0]+[(-1)**j*(j+1) for j in range(1,k+1)]
        b=[0]+[sum(c[l]*(-A)**(-l)*comb(l,j)*B**(l-j) for l in range(j,k+1)) for j in range(1,k+1)]
        check(c[1:]==[sum(b[l]*comb(l,j)*(-A)**j*(-B)**(l-j) for l in range(j,k+1)) for j in range(1,k+1)],'jets')

def selftest(C,Z,boxes_,mixed_,T):
    rejects=[]
    def bad(label,f):
        try:f()
        except ValueError:rejects.append(label);return
        raise RuntimeError('surviving mutation: '+label)
    for label,i in [('wrong-axis',3),('wrong-relative',4),('wrong-sign',5),('wrong-trace',6)]:
        n,g,z=deepcopy(C['2130n']);
        if i<5:z[i]=3
        else:z[i][0]+=1
        bad(label,lambda:row(n,g,z))
    for label,i in [('sign',1),('degree',3),('bad-index',4),('lift',5),('rough',6),('target',7),('old-block',8)]:
        z=deepcopy(Z['2310s'])
        if i==3:z[i]+=1
        elif i in (6,8):z[i][0][0]+=1
        else:z[i][0]+=1
        bad(label,lambda:sector(2310,36,z,C))
    bad('prefix',lambda:sector(2310,35,Z['2310s'],C))
    name,w,u=deepcopy(boxes_[0]);bad('dual-sign',lambda:box(Z[name],[-c for c in w],u,C[name][2][2]));u[0]+=1
    bad('wrong-box',lambda:box(Z[name],w,u,C[name][2][2]))
    for t in mixed_:
        name,m,B,ans=deepcopy(t);ans[1][0]+=1;bad('Walsh-'+name,lambda:mixed(name,m,B,ans,Z,C))
    for label,H in [('wrong-H',27),('original-height',25)]:bad(label,lambda:triple(2,23,25,H+1 if H==27 else H))
    for label,j in [('signed-power',0),('diagonal',1),('cross-sign',2)]:
        t=deepcopy(T['summary'][3]);t[-1][0][0][j][0]+=1;bad(label,lambda:block(T['blocks'][3],t))
    z=deepcopy(T['blocks'][2]);z[1]//=2;bad('horizon',lambda:block(z,T['summary'][2]))
    z=deepcopy(T['blocks'][2]);z[4][0][0][1][0]+=2**180;bad('moment',lambda:block(z,T['summary'][2]))
    # Directional test: w=i lands at radius 5/sqrt(17)>1 on xi=-1, at 1 on xi=i.
    check(F(25,17)>1 and F(25,25)==1,'one-angle blindness')
    p,t,x=s.symbols('p t x');W=s.Matrix([[0,1],[1,0]]);U=s.Matrix([[t,-1],[p,0]])
    for sign in [1,-1]:
        r=s.Matrix([[1,sign]])
        check((r*(U+W*U*W+sign*s.eye(2))-(t+sign*p)*r).applyfunc(s.expand)==s.zeros(1,2),'raised matrix')
        check(s.cancel((1+sign*p*x)/(1+sign*(p+1)*x+p*x**2)-1/(1+sign*x))==0,'primitive cancellation')
    a,b=[qvec(tuple(C[name][2][1]),37,12) for name in ('37a','37b')]
    H=1<<20;u=[99859,-99865,99865,-99865,-99865,99865,-99865,0,-24966,99865,99865,-99865]
    check([dot(a,u),dot(b,u),max(map(abs,u))]==[H+2,H,(2*H+21)//21],'tilt')
    bad('tilt-Hecke',lambda:check((a[1]-b[1])*H*(H+2)==0))
    # Same-field controls: b^4=n^4-1, using the fourth powers to avoid choosing radicals.
    n=s.Symbol('n');z1=-s.I*(2-n**4)/n**4;z2=-s.I*(2*n**4-1)
    check(s.cancel(4*(n**4-1)/n**8-1-z1**2)==s.cancel(-4*n**4*(n**4-1)-1-z2**2)==0,'S1b')
    for j in [1,2,4]:
        v=3**j;check(gcd(3,v**4-1)==1 and 4*(v**4-1)<v**8,'unramified versus infinity')
    X=s.Symbol('X');Y=X**(5**3)
    check(s.Poly(s.diff(Y,X),X,modulus=5).is_zero and s.Poly(Y-1-(X-1)**125,X,modulus=5).is_zero,'Frobenius')
    bad('Frobenius-nonseparable',lambda:check(not s.Poly(s.diff(Y,X),X,modulus=5).is_zero))
    check(s.cancel((1-X**2)/(1-X**4)-1/(1+X**2))==0,'prefix fake')
    vals=[a+b+a*b-1 for a in (1,-1) for b in (1,-1)]
    check(vals==[2,-2,-2,-2] and sum(t*t for t in vals)//4==4,'virtual cyclic versus global')
    bad('virtual-irreducibility',lambda:check(sum(t*t for t in vals)==4))
    print('REJECTED',len(rejects),','.join(rejects))

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--selftest',action='store_true');a=ap.parse_args()
    C=cups(load('cups'));triangles(C);Z=sectors(load('sectors'),C);b=load('boxes');w=load('mixed');boxes(b,w,Z,C)
    symtests();T=load('tangent');angular(T)
    if a.selftest:selftest(C,Z,b,w,T)
    for n in ['cups','sectors','boxes','mixed','tangent']:
        f=ROOT/(n+'.json');print(f.name,hashlib.sha256(f.read_bytes()).hexdigest())
    print('PASS finite certificate checks')
if __name__=='__main__':main()
