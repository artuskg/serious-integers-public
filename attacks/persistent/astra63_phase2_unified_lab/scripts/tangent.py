#!/usr/bin/env python3
"""Signed tangent Laguerre observables with rigorous finite integer enclosures, by log moments."""
from census import ROOT,gp
import math, json, hashlib, array
from fractions import Fraction as F
from functools import lru_cache
# Field certificate and orientation inputs: Wave 20 Laguerre B4. Determinant-one lift, not its cubic twist.
GP=r'''
T=y^24+2972*y^22+3679898*y^20+2481329692*y^18+997779208055*y^16+246219901803000*y^14+37074451731805836*y^12+3315658834283552088*y^10+171003187877081579135*y^8+4962585350273641552108*y^6+77292072790866840981626*y^4+584745841710788132226572*y^2+1641894516353373789906025;
h=x^5-x^4-18*x^3-15*x^2+13*x+3;K=nfinit(T);P=41959;
run(B)={
 my(bad=Vec(factor(poldisc(T))[,1]),out=List(),o,s,X,u,v,z,k);
 if(K.disc!=P^16||poldisc(h)!=P^2,error("disc"));
 forprime(p=2,B,
 if(p==P,listput(out,[p,0,0]);next);
 o=if(setsearch(bad,p),lcm(apply(t->t.f,idealprimedec(K,p))),lcm(Vec(factormod(T,p,1)[,1])));
 if(o==5||o==10,
   if(p==2,s=-1,X=Mod(Mod(1,p)*x,h);u=X^p;v=u^p;z=-norm((u-X)*(v-X));s=if(z==Mod(P,p),1,if(z==-Mod(P,p),-1,error("orientation"))));
   k=if(o==5,-1,1);listput(out,[p,k,s*k]),
   k=if(o==1,4,if(o==2,-4,if(o==3,-2,if(o==4,0,if(o==6,2,error("order"))))));listput(out,[p,k,0]));
 );print(Vec(out));
}
'''
N=2**20
Z=1<<160

def require(test):
    if not test: raise ValueError('tangent consistency')
def traces(B=N):return gp(GP+f'run({B})\n')
def coefficients(T,B=N):
    A=array.array('i',[0])*(B+1);D=A[:];L=A[:];A[1]=2
    for p,a,b in T:
        A[p],D[p]=a,b
        for n in range(p,B+1,p):L[n]=p
    for n in range(2,B+1):
        p=L[n];require(p>=2)
        if p==n:continue
        h=n//p;u=A[p]*A[h]+5*D[p]*D[h];v=A[p]*D[h]+D[p]*A[h]
        require(u%2==v%2==0)
        A[n],D[n]=u//2,v//2
        if h%p==0 and p!=41959:A[n]-=A[h//p];D[n]-=D[h//p]
    return A,D,L

def atanh_floor(a,b,n):
    # log((b+a)/(b-a)); 0<=a/b<=1/3. Absolute tail checked at initialization.
    p=a;q=b;v=0
    for k in range(n):v+=(2*p*Z)//((2*k+1)*q);p*=a*a;q*=b*b
    require(2*p*Z*b*b<(2*n+1)*q*(b*b-a*a))
    return v
@lru_cache(None)
def grid(j):return atanh_floor(j,8192+j,52)
log2lo=atanh_floor(1,3,52)
def logbounds(m):
    e=m.bit_length()-1;t=m<<12;j=t>>e;a=t-(j<<e);b=t+(j<<e)
    v=e*log2lo+grid(j-4096)+atanh_floor(a,b,7)
    return v,v+(e+1)*53+8

def cadd(x,y):return (x[0]+y[0],x[1]+y[1])
def cmul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def cpow(x,n):
    v=(F(1),F(0))
    for _ in range(n):v=cmul(v,x)
    return v
def poly(n,xi):
    # [z^n] exp(−12 ξ log(m) z/(5−(1+4ξ)z)) as a polynomial in log(m).
    a=cmul((F(-12,5),0),xi);b=cadd((F(1,5),0),cmul((F(4,5),0),xi))
    return [(0,0)]+[cmul((F(math.comb(n-1,k-1),math.factorial(k)),0),cmul(cpow(a,k),cpow(b,n-k))) for k in range(1,n+1)]
def abs2poly(p):
    r=[F(0)]*(2*len(p)-1)
    for i,(a,b) in enumerate(p):
        for j,(c,d) in enumerate(p):r[i+j]+=a*c+b*d
    return r

def shell(n):
    # strict containment with rational logs: exp(16n/15) < p <= 2 exp(16n/15)
    def last(k):
        lo=0;hi=N+1
        while hi-lo>1:
            m=(lo+hi)//2;a,b=logbounds(m);a-=k*(log2lo+53);b-=k*log2lo
            if 15*b<16*n*Z:lo=m
            else: require(15*a>16*n*Z);hi=m
        return lo
    return last(0)+1,last(1)
def moments(A,D,L,n,B):
    q1,q2=shell(n); require(q2<B)
    # 0 full, 1 largest prime in shell, 2 shell primes alone
    W=[[[[0,0] for _ in range(n*(2 if j==2 else 1)+1)] for j in range(3)] for _ in range(3)]
    cnt=[0]*3
    for m in range(2,B+1):
        ix=(0,) if not q1<=L[m]<=q2 else ((0,1,2) if m==L[m] else (0,1))
        for j in ix:cnt[j]+=1
        a,b=A[m],D[m];d=a*a+b*b
        if not d:continue
        l,h=logbounds(m);u=v=Z;r=m*m;rr=r*r
        for k in range(1,2*n+1):
            u=(u*l)//Z;v=-((-v*h)//Z)
            for j in ix:
                if k<=n:
                    for f,c in ((0,a),(1,b)):
                        low,high=(u,v) if c>=0 else (v,u)
                        w=W[j][f][k];w[0]+=low*c//r;w[1]-=(-high*c)//r
                w=W[j][2][k];w[0]+=u*d//rr;w[1]-=(-v*d)//rr
    return [[q1,q2],cnt,W]

def intervalpoly(p,W):
    u=v=F(0)
    for c,(l,h) in zip(p,W):
        u+=c*(l if c>=0 else h);v+=c*(h if c>=0 else l)
    return u/Z,v/Z
def square(u,v):return (0 if u<=0<=v else min(u*u,v*v),max(u*u,v*v))
def stat(n,W,xi):
    p=poly(n,xi); a=b=F(0)
    for d in range(2):
        for j in range(2):
            l,h=square(*intervalpoly([z[j] for z in p],W[d]));a+=l;b+=h
    l,h=intervalpoly(abs2poly(p),W[2]);scale=10**9
    def box(x,y):return [math.floor(x*scale),math.ceil(y*scale)]
    return [box(a,b),box(l,h),box(a-h,b-l)]
POINTS=[(-1,0),(0,1),(F(3,5),F(4,5))]
def summarize(z):
    return [[n,B,sh,cnt,[[stat(n,w,xi) for w in W] for xi in POINTS]] for n,B,sh,cnt,W in z]

def main():
    path=ROOT/'partial';path.mkdir(exist_ok=True);f=path/'primes.json'
    if not f.exists(): f.write_text(json.dumps(traces(),separators=(',',':'))+'\n')
    T=json.loads(f.read_text());print('prime count',len(T),T[:8],flush=True)
    A,D,L=coefficients(T);z=[]
    for n in [1,2,3,4,12]:
        B=min(2**(5*n),N);f=path/f'moment{n}.json'
        if not f.exists():f.write_text(json.dumps(moments(A,D,L,n,B),separators=(',',':'))+'\n')
        z.append([n,B]+json.loads(f.read_text()));print(summarize(z[-1:]),flush=True)
    digest=hashlib.sha256(json.dumps(T,separators=(',',':')).encode()).hexdigest()
    (ROOT/'tangent.json').write_text(json.dumps(dict(prime_sha256=digest,blocks=z,summary=summarize(z)),separators=(',',':'))+'\n')
if __name__=='__main__':main()
