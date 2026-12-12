#!/usr/bin/env python3
"""Round 2 standalone exact replay. GP/elldata and Python 3.10+, SymPy. No project imports."""
from pathlib import Path
from math import gcd,comb,prod,factorial,isqrt,lcm
from fractions import Fraction as F
from functools import lru_cache
from copy import deepcopy
from collections import defaultdict
import array,json,hashlib,subprocess,argparse,sys
import sympy as sy
ROOT=Path(__file__).resolve().parent.parent
N=1<<20;Z=1<<160
FAILS=[]
def ck(v,msg='invariant'):
    if not v:raise ValueError(msg)
def reject(label,fn,*args):
    try:fn(*args)
    except ValueError:FAILS.append(label);return
    raise ValueError('mutation survived: '+label)
def load(name):return json.loads((ROOT/name).read_text())
def dump(name,z):(ROOT/name).write_text(json.dumps(z,sort_keys=True,separators=(',',':'))+'\n')
def sha(name):return hashlib.sha256((ROOT/name).read_bytes()).hexdigest()

def series(a,b,k):
    p=a;q=b;out=0
    for j in range(k):out+=2*p*Z//((2*j+1)*q);p*=a*a;q*=b*b
    ck(0<=a<b and 2*p*Z*b*b<(2*k+1)*q*(b*b-a*a),'atanh');return out
@lru_cache(None)
def tab(j):return series(j,8192+j,52)
ln2=series(1,3,52)
def logs(m):
    e=m.bit_length()-1;t=m<<12;j=t>>e;w=j<<e;v=e*ln2+tab(j-4096)+series(t-w,t+w,7)
    return v,v+(e+1)*53+8

def quota(k):
    # floor(2^k exp(-k^(2/3))) using log comparisons, k>=1
    lo=0;hi=2**k
    while hi-lo>1:
        i=(lo+hi)//2;a,b=logs(i)
        if (k*ln2-b)**3>k*k*Z**3:lo=i
        else:ck((k*(ln2+53)-a)**3<k*k*Z**3,'shell');hi=i
    return lo

def poly(n):
    D=5**n*factorial(n)
    v=[0]+[12**j*(-3)**(n-j)*comb(n-1,j-1)*(factorial(n)//factorial(j)) for j in range(1,n+1)]
    for j in range(1,n+1):ck(F(v[j],D)==F((-3)**n*(-4)**j*comb(n-1,j-1),5**n*factorial(j)))
    return v,D

def weight(m,C,D):
    # enclosure of Z * P(log m)/m^2 via signed interval Horner
    l,r=logs(m);u=v=0
    for c in reversed(C):u=c*Z+(u*(l if u>=0 else r))//Z;v=c*Z-((-v*(r if v>=0 else l))//Z)
    return u//(D*m*m),-((-v)//(D*m*m))

def plus(B,a,b,l,r):
    B[0]+=a*l if a>=0 else a*r;B[1]+=a*r if a>=0 else a*l
    B[2]+=b*l if b>=0 else b*r;B[3]+=b*r if b>=0 else b*l
    B[4]+=(a*a+b*b)*(0 if l<=0<=r else min(l*l,r*r));B[5]+=(a*a+b*b)*max(l*l,r*r);B[6]+=1

def add(B,C):return [x+y for x,y in zip(B,C)]
def box(lo,hi,scale=Z*Z):
    a,b=lo*10**9//scale,-((-hi*10**9)//scale);ck(a<=b<=a+1,'unit enclosure');return [a,b]
def energy(B):
    a,b,c,d,l,r,n=B;ck(a<=b and c<=d and 0<=l<=r)
    mn=lambda a,b:0 if a<=0<=b else min(a*a,b*b)
    u=mn(a,b)+mn(c,d);v=max(a*a,b*b)+max(c*c,d*d)
    return [n,box(a,b,Z),box(c,d,Z),box(u,v),box(l,r),box(u-r,v-l)]
def cross(B,C):
    a,b=B[:2];c,d=C[:2];p=[a*c,a*d,b*c,b*d];a,b=B[2:4];c,d=C[2:4];q=[a*c,a*d,b*c,b*d]
    return box(2*(min(p)+min(q)),2*(max(p)+max(q)))
def signed_quota(T):
    bins=defaultdict(list)
    for p,a,b in T:
        if a==-4:ck(b==0);bins[p.bit_length()-1].append(p)
    return {p for k,ps in bins.items() for p in ps[:quota(k)]}

def obs(T):
    ck(len(T)==82025 and T[0]==[2,1,-1] and T[-1][0]<N)
    flips=signed_quota(T);A=array.array('i',[0])*(N+1);B=A[:];L=A[:];P=A[:];A[1]=2
    for p,a,b in T:
        A[p]=a;B[p]=b
        for j in range(p,N+1,p):L[j]=p
    for p,a,b in reversed(T):
        for j in range(p,N+1,p):P[j]=p
    W=bytearray(N+1);sf=bytearray(N+1);sf[1]=1;neg=bytearray(N+1)
    bins=defaultdict(lambda:[0]*7);by_max=defaultdict(lambda:[0]*7);by_min=defaultdict(lambda:[0]*7)
    C,D=poly(12);cuts=[1,2,3,5,7,11,13,31,127,1024];small=defaultdict(lambda:[0]*7)
    for m in range(2,N+1):
        p=L[m];u=P[m];ck(2<=u<=p and not m%p and not m%u,'primes');h=m//p;W[m]=1+W[h];sf[m]=int(sf[h] and h%p!=0);neg[m]=neg[h]^(p in flips)
        if h>1:
            a=A[p]*A[h]+5*B[p]*B[h];b=A[p]*B[h]+B[p]*A[h];ck(a%2==b%2==0);A[m]=a//2;B[m]=b//2
            if h%p==0 and p!=41959:A[m]-=A[h//p];B[m]-=B[h//p]
        a=A[m];b=B[m];l,r=weight(m,C,D) if a or b else (0,0)
        key='p' if W[m]==1 else 'pq' if W[m]==2 else 'smooth3' if p<=1024 else 'rough3'
        plus(bins[key],a,b,l,r);plus(small[next(y for y in cuts if u<=y) if u<=1024 else N],a,b,l,r)
        plus(by_max[p],a,b,l,r);plus(by_min[u],a,b,l,r)
        if sf[m]:
            plus(bins['squarefree'],a,b,l,r)
            if u>2:plus(bins['oddsf'],a,b,l,r)
        if p<=1024:plus(bins['smooth'],a,b,l,r)
        if 362218<=p<=724434:plus(bins['shell'+str(h)],a,b,l,r)
        s=1-2*neg[m];plus(bins['flip'],s*a,s*b,l,r)
        if neg[m]:plus(bins['changed'],a,b,l,r)
    for c in cuts:
        v=[0]*7
        for i,r in small.items():
            if i>c:v=add(v,r)
        bins['cut'+str(c)]=v
    bins['shell']=add(bins['shell1'],bins['shell2'])
    def inner(obj):
        L=R=0
        for a,b,c,d,l,r,n in obj.values():
            mn=lambda x,y:0 if x<=0<=y else min(x*x,y*y)
            L+=mn(a,b)+mn(c,d)-r;R+=max(a*a,b*b)+max(c*c,d*d)-l
        return box(L,R)
    keys=['p','pq','smooth3','rough3'];comp={i+':'+j:cross(bins[i],bins[j]) for k,i in enumerate(keys) for j in keys[k+1:]}
    ck(sum(bins[k][6] for k in keys)==N-1 and bins['flip'][4:]==bins['cut1'][4:])
    return dict(energies={k:energy(v) for k,v in bins.items()},interactions=comp,same_max=inner(by_max),same_min=inner(by_min),flips=len(flips),first=min(flips),last=max(flips),shell_cross=cross(bins['shell1'],bins['shell2']))

# Reconstruct the full endomorphisms on the two relevant sign spaces. This uses
# no generator's HNF coordinates, floating search, or basis reduction.
SYMBOL=r'''
default(parisizemax,6000000000);
sector(N,M,E,P,Ws,Ts,Eis,sg,tgt,J,L,R,B,expect)= {
 my(X=matid(msdim(M)),es=vector(#P,j,(-1)^bittest(sg,j-1)),d,w,V,Y,U,p,idx,H,ap,T,A=vector(127),out=List(),q,I,C,DE,F,K,pa,g,ell,cyc,rows,ev,Op,W,v,ii,D,pp,tmp,Ri,s1,Z);
 for(i=1,#P,X=matimage(X+es[i]*Ws[i]*X));X=matimage(Eis*X);d=matsize(X)[2];if(!d,error("empty"));
 if(tgt&&es!=vector(#P,j,-ellap(E,P[j])),error("target sign"));
 H=matindexrank(X)[1];Y=vecextract(X,H,Str("1..",d))^-1;I=matid(d);K=I;A[1]=I;
 for(i=1,#Ts,p=prime(i);idx=setsearch(P,p);U=Ts[i]*X;
   if(idx,U=U+es[idx]*(Ws[idx]*U+X));
   A[p]=Y*vecextract(U,H,Str("1..",d));if(X*A[p]!=U,error("stability"));
   if(tgt,K=K*matker((A[p]-ellap(E,p))*K));
 );if(tgt&&matsize(K)[2]!=1,error("not simple"));
 for(n=2,B,if(type(A[n])=="t_MAT",next);p=factor(n)[1,1];idx=setsearch(P,p);q=n/p;
    A[n]=A[p]*A[q];if(!(q%p),A[n]-=p*A[q/p]+if(idx,es[idx]*p*A[q],0));
 );
 g=mspathgens(M)[1];ii=0;for(i=1,#g,pa=g[i];if(pa[1]==+oo||pa[2]==+oo,next);ell=mseval(M,X,pa);
   rows=Mat(vector(B,k,(ell*A[k])~))~;if(matrank(rows)==d,ii=i;break));if(!ii,error("no path"));
 cyc=matindexrank(rows)[1];C=vecextract(rows,cyc,Str("1..",d))^-1;
 for(i=1,#J,p=J[i];if(p<=B&&p>7,next);if(N%p==0,if(p>B,error("missing bad operator"));next);
   ev=mseval(M,X,[p*pa[1],p*pa[2]])+sum(j=0,p-1,mseval(M,X,[(pa[1]+j)/p,(pa[2]+j)/p]));
   T=C*Mat(vector(d,k,(ev*A[cyc[k]])~))~;
   if(p<=B&&T!=A[p],error("test prime"));if(tgt&&(T-ellap(E,p))*K!=0,error("trace"));A[p]=T;
 );
 for(i=1,#L,Op=I;F=factor(L[i]);for(j=1,matsize(F)[1],p=F[j,1];idx=setsearch(P,p);D=I;pp=A[p];
   for(a=2,F[j,2],tmp=(A[p]-if(idx,es[idx]*p,0))*pp-p*D;D=pp;pp=tmp);Op=Op*pp);
   if(i==1,Z=vector(#R,k,0*I));for(k=1,#R,if(R[k][i],Z[k]+=R[k][i]*Op));
 );
 for(i=1,#R,if(tgt,
   if(Z[i]*K!=expect[i]*K||matrank(Z[i])!=1,error("response or rank"));
   for(j=1,#Ts,p=prime(j);if(Z[i]*(A[p]-ellap(E,p))!=0,error("complement"))),
   if(Z[i]!=0,error("sibling"))));return([d,ii]);
}
trial(N,nm,a,b,J,L,R,S,resp)= {
 my(P=Vec(factor(N)[,1]),E=ellinit(nm),B=prod(i=1,#P,P[i]+1)\(6*2^#P),M=msinit(N,2,1),Ws=vector(#P,i,msatkinlehner(M,P[i])),Ts=vector(primepi(B),i,mshecke(M,prime(i))),l=2,Q,D,H,V,w);
 if(ellglobalred(E)[1]!=N,error("level"));[D,H]=msfromell(E);V=mslattice(D,Mat([H[1],H[2]]));w=abs(mspetersson(D,V)[1,2]);
 while(N%l==0,l=nextprime(l+1));Q=Ts[primepi(l)]-(l+1);
 print([w,sector(N,M,E,P,Ws,Ts,Q,a,1,J,L,R,B,resp),sector(N,M,E,P,Ws,Ts,Q,b,0,J,L,S,B,resp)]);
}
'''
def gp(s):
    p=subprocess.run(['gp','-fq','-s','384M'],input=s,text=True,capture_output=True,timeout=900)
    ck(p.returncode==0 and all('Warning:' in l for l in p.stderr.splitlines() if '***' in l) and p.stdout.strip(),p.stderr[-1400:]);return json.loads(p.stdout)

def layout(z):
    n=z['N'];a=z['chi'];b=z['psi'];m=z['m'];d=z['d'];W=z['rows'];T=2**len(sy.factorint(n));C=T//2;M=isqrt(n**3-1)+1;s=isqrt(isqrt(n**5-1))+1
    ck(0<=a<T and 0<=b<T and a!=b and n==int(z['name'][:-1]) and m>0 and d>0 and (T*d==m or (n==222 and T*d==2*m)),'header')
    expected={'sym','half'}|({'split'} if n==222 else {'split','sum'} if n==2130 else set());ck(set(W)==expected,'rows')
    L=sorted(set(i for w in W.values() for i,_,_ in w));J=sorted(set(p for i in L for p in sy.factorint(i)));ck(max(J)<=127 and 1<=min(L)<=max(L)<=M,'index')
    R=[];S=[];A=[];meta={}
    for k,w in W.items():
        ck(len(set((i,r) for i,t,r in w))==len(w) and all(r in (0,1) and type(t)==int and t!=0 for i,t,r in w),'labels')
        count=C*len(w);height=max(abs(t) for i,t,r in w);ck(count<=s and height==(2 if n==2130 and k in ('half','sum') else 1),'budget')
        X={(i,r):t for i,t,r in w};R.append([X.get((i,0),0)+X.get((i,1),0) for i in L]);S.append([X.get((i,0),0)-X.get((i,1),0) for i in L]);A.append(2*d if k=='sym' else m//C)
        if k=='sym':ck(not any(S[-1]),'symmetry')
        if k in ('half','sum'):ck(R[-1]==S[-1],'half only')
        meta[k]=[count,height,max(i for i,t,r in w),C*A[-1]]
    if n==2130:
        ck(R[list(W).index('sum')]==R[list(W).index('split')],'split conservation')
        ck([(i,t) for i,t,r in W['sum'] if abs(t)==2] in [[(24,2)],[(24,-2)]],'overcrowded')
    if n==222:ck(R[list(W).index('sym')]==[2*y for y in R[list(W).index('split')]],'split support')
    return J,L,R,S,A,meta

def matcheck(z):
    J,L,R,S,A,meta=layout(z);args=[z['N'],z['name']+'1',z['chi'],z['psi'],J,L,R,S,A]
    m,t,u=gp(SYMBOL+'trial('+','.join(json.dumps(x) for x in args)+')\n');ck(m==z['m'],'cup');return [z['name'],m,t,u,meta]

# Contact ledgers: distinguish certified rational denominators from incomplete factorizations.
def ceildiv(a,b):return (a+b-1)//b
def powercharge(f,d):return prod(int(p)**ceildiv(k,d) for p,k in f.items())
def factors(x,ps):
    f={}
    for p in ps:
        if x%p:continue
        k=0
        while x%p==0:x//=p;k+=1
        f[p]=k
    return f,x

def forms():
    A,C,u=sy.symbols('A C u');g=[C-2*A];J=(C-2*A)*(1+u**2)-2*C*u;phi=(1-u)**2/(2*(1+u*u));Y=1-u**4
    ck(sy.cancel(sy.diff(Y,u)*phi*(1-phi)/(Y*(1-Y)*sy.diff(phi,u))-1/(u*(1+u**2)))==0,'log derivative')
    for i in range(3):
        q=sy.resultant(J,g[-1].subs({A:Y,C:1}),u);p=sy.Poly(q,A,C);ck(p.total_degree()==4**(i+1) and p.is_homogeneous)
        ck(sy.gcd(p,p.diff(A)).total_degree()==0 and all(sy.gcd(p,sy.Poly(v,A,C)).total_degree()==0 for v in g),'no collision')
        U=sy.Poly(q.subs({A:-A,C:1}),A);v=list(reversed(U.all_coeffs()));D=len(v)-1;ck(D==4**(i+1));ck((min(v)<0)==(i==2),"coefficient test")
        def positive(v,k):
            if min(v)>0:return True
            if not k:return False
            w=[2**j*sum(comb(i,j)*v[i] for i in range(j,D+1)) for j in range(D+1)]
            t=[2**(D-j)*sum(comb(D-i,j-i)*v[i] for i in range(j+1)) for j in range(D+1)]
            return positive(w,k-1) and positive(t,k-1)
        ck(positive(v,100),"real interval");g.append(q)
    ck(sy.expand(g[1]-(C-2*A)**4-32*C**2*(C-2*A)**2+32*C**4)==0,'G1')
    return A,C,g

def geometry():
    A,C,g=forms();ps=list(map(int,sy.primerange(2,100001)));triples=[(2,1),(8,1),(1,3),(7,1),(48234375,121),(48384,15625),(32761,7),(4374,1)]
    data=[];pr=[]
    for a,b in triples:
        c=a+b;ck(b%2 and gcd(a,b)==1);vals=[int(z.subs({A:-a,C:b})) for z in g[:3]];ck(all(v%2 and v>0 for v in vals),'marks');ck(vals[1]==(a+c)**4+128*a*c*b*b)
        fac=[];res=[]
        for m in [a*c,b]+vals:
            f,r=factors(m,ps)
            if 1<r<=10**65:
                for k,v in sy.factorint(r,limit=200000).items():
                    if sy.isprime(k):f[int(k)]=int(v);r//=int(k)**int(v);pr.append(int(k))
            ck(prod(p**v for p,v in f.items())*r==m);fac.append(f);res.append(r)
        ck(res[0]==res[1]==res[2]==1);w=[]
        for n in [1,2,3,4]:
            ds=[2**(n+2),2**(n+1)]+[2**(n-1-j) for j in range(n-1)];v=prod(powercharge(f,d) for f,d in zip(fac,ds));r=prod(set().union(*[set(f) for f in fac[:n+1]]));ck(v%r==0)
            loss=prod(prod(p**k for p,k in f.items())//powercharge(f,d) for f,d in zip(fac[2:],ds[2:]));w.append([v//r,loss,all(t==1 for t in res[:n+1])])
        data.append([a,b,vals,[sorted(map(list,f.items())) for f in fac],res,w]);
    ck(gp('print(vecmin(apply(isprime,'+str(sorted(set(pr)))+')))\n')==1,'primality')
    # No large cofactor marked prime by a mere probable-prime test.
    same=[]
    for n in [3**i for i in range(1,10)]+[5**i for i in range(1,7)]+[7,17,19,53,107]:
        m=n**4-1;f=sy.factorint(m);odd={int(p):int(k) for p,k in f.items() if p!=2};q=powercharge(odd,4);p4=prod(p**(4-gcd(k,4)) for p,k in odd.items());cube=prod(p for p,k in odd.items() if k%4==3)
        ck(m//2**f[2]*p4==q**4*cube**2,'quartic correction');same.append([n,int(f[2]),q,p4,cube])
    return dict(triples=data,quartics=same,degrees=[int(sy.total_degree(z)) for z in g])

def floors(n,k,d,extra):
    # Worst branch, k/l local orders; unit-normalized residual must exceed -1.
    ck(d>=2 and k>0);r=F(k,d)-ceildiv(k,d)-extra;ck(-1<r<=0,'floor')
    ck(F(k)-F(k,2)-ceildiv(k,d)+F(k,2*d)>-1,'partial contact')
    ck(F(k)-F(k)+F(2*k,d)-ceildiv(k,d)>-1,'pole')
    return r

def geom_checks(z):
    ck(z['degrees']==[1,4,16,64] and len(z['triples'])==8 and len(z['quartics'])==20,'depth')
    for a,b,V,FAC,rem,ledger in z['triples']:
        c=a+b;ck(V[0]==a+c and V[1]==(a+c)**4+128*a*c*b**2 and len(ledger)==4,'mark arithmetic');ck(all(v%2 for v in V))
        for i,(f,t) in enumerate(zip(FAC,rem)):ck(prod(p**k for p,k in f)*t==([a*c,b]+V)[i],'factorization')
        for n,(w,l,done) in enumerate(ledger,1):
            fs=[dict(f) for f in FAC[:n+1]];D=[2**(n+2),2**(n+1)]+[2**(n-1-i) for i in range(n-1)]
            ck(prod(set().union(*fs))*w==prod(powercharge(f,d) for f,d in zip(fs,D)),'credit')
            ck(done==all(t==1 for t in rem[:n+1]),'partial');ck(l*prod(powercharge(f,d) for f,d in zip(fs[2:],D[2:]))==prod(v//t for v,t in zip(V[:n-1],rem[2:])),'loss')
    for n,k,q,p,c in z['quartics']:ck((n**4-1)*p==2**k*q**4*c**2,'quartic')
    ck(dict(z['triples'][5][3][-1])[337]==2,'337')

# Input shares its hash with the Round 1 replay. The seven short-window indices
# concern this rectangular 9-column-per-coset test only.
def short_indices():
    ck(sha('mixed.json')=='c9f7de4080a930c32db694e4d5c378b2475cad6cc3d3cf897fefe2fe8d6926cd','old sectors')
    ck(sha('sectors.json')=='7c308e39d4b0b413163256c8af4d7523d364ca406cb250734f53cf2c4e8f7342','old signs')
    b=load('mixed.json')[0][2];z=next(z for n,t,Z0 in load('sectors.json') if n==222 for z in Z0 if z[0]=='222e');ck(b[4]==z[-1]);r=[]
    for j,B in enumerate(b):
        if j==4:continue
        A=[row+row for row in b[4]]+[row+[-x for x in row] for row in B];text=';'.join(','.join(map(str,row)) for row in A)
        r.append(gp('H=mathnf(['+text+']);print(denominator(H^-1*'+str(z[-2]+[0]*len(B))+'~))\n'))
    ck(r==[1,2,2,1,1,1,2],'pair divisors');return r

def analytic(t0,speed,var):
    z,t=sy.symbols('z t');s=2-12*z/(5+3*z);f=4*t/(3+t);ck(sy.cancel(s.subs(z,t*t0)-2+f)==0,'decoy radius')
    mu=t*f.diff(t);ck(mu.subs(t,1)==speed and mu.diff(t).subs(t,1)==var,'saddle')
    u,x=sy.symbols('u x');A=15*x/(4*(1-x)**2);B=(1+4*x)/(4*(1-x))
    ck(sy.cancel(2+12*x*(1-u)/(5-(1+4*x)*(1-u))-(2+x)/(1-x)+A*u/(1+B*u))==0,'Booker coordinates')
    for k in range(1,15):
        ck(sy.cancel((-A/(-A*u/(1+B*u))-B)**k-u**(-k))==0,'higher order')
    v=sy.symbols('v');ck(sy.expand((1+v*z)*(1-v*z+z*z)-1-(1-v*v)*z**2-v*z**3)==0,'Sym2 deletion')
    ck(sy.expand((1-z*z)*(1-(v*v-2)*z*z+z**4)).coeff(z,2)==1-v*v,'Sym2')
    ck(6**44<2**125,'tail')

def compare(u,v):ck(u==v,'receipt mismatch')
def main():
    from concurrent.futures import ThreadPoolExecutor
    p=argparse.ArgumentParser();p.add_argument('--selftest',action='store_true');a=p.parse_args();test=a.selftest
    certs=load('selectors_r2.json');ck([z['name'] for z in certs]==['222e','1110c','1218h','1290h','2130n'],'targets')
    print('222e paired short indices',short_indices(),flush=True)
    with ThreadPoolExecutor(3) as ex:
        jobs=[ex.submit(matcheck,z) for z in reversed(certs)]
        if test:
            def change(k,ways):
                x=deepcopy(certs[k]);ways(x);return x
            for nm,key,v in [('degree','m',2485),('sign','chi',0),('dimension price','d',622)]:reject(nm,layout,change(0,lambda x:x.update({key:v})))
            for nm,c,v in [('width',0,4000),('height',1,2),('coset',2,3)]:reject(nm,layout,change(0,lambda x:x['rows']['half'][0].__setitem__(c,v)))
            reject('duplicate',layout,change(0,lambda x:x['rows']['half'].append(x['rows']['half'][0])))
            reject('2130-split',layout,change(4,lambda x:x['rows']['sum'].pop()))
            # Keep chi's response fixed; change psi only. Other mutation tests chi's matrix.
            y=change(0,lambda x:None);t=next(t for t in y['rows']['split'] if t[0]==1) if any(t[0]==1 for t in y['rows']['split']) else y['rows']['split'][0];t[2]^=1;layout(y);reject('sibling-matrix',matcheck,y)
            y=change(0,lambda x:None);y['rows']['half'][0][1]*=-1;layout(y);reject('target-matrix',matcheck,y)
        G=geometry();geom_checks(G);compare(load('contacts_r2.json'),G)
        sharp_contact(test)
        for n in range(1,13):
            for k in range(1,129):
                for j in range(1,n+3):floors(n,k,2**j,0)
                h=F(k);v=F(k)
                for _ in range(n):v=3+v/2
                ck(v/4==F(3,2)*(1-F(1,2**n))+F(k,2**(n+2)),'dyadic')
        if test:
            reject('extra prime',floors,3,7,32,1)
            for nm,action in [('G1',lambda g:g['triples'][0][2].__setitem__(1,13)),('threshold',lambda g:g['triples'][4][5][1].__setitem__(0,1)),('complement',lambda g:g['triples'][5][5][3].__setitem__(1,1)),('partial',lambda g:g['triples'][4][5][3].__setitem__(2,True)),('quartic',lambda g:g['quartics'][-1].__setitem__(-1,1))]:
                y=deepcopy(G);action(y);reject(nm,geom_checks,y)
        print('contact degrees',G['degrees'],'floor cases',sum(128*(n+2) for n in range(1,13)),'quartics',len(G['quartics']))
        for row in G['triples'][4:]:print('credit, auxiliary loss, complete',row[:2],row[-1])
        rho,mu,var=F(5,9),F(3,4),F(3,8);analytic(rho,mu,var)
        if test:
            reject('wrong dilation',analytic,F(3,5),mu,var);reject('speed',analytic,rho,F(4,5),var);reject('variance',analytic,rho,mu,F(1,2))
        ck(sha('spin_primes.json')=='0f1f8ce5028a6d4a7a1adae8f0db97f6d3de41551a077b2b2aea795d1173267c','frozen primes')
        R=obs(load('spin_primes.json'));C=load('cofactors_r2.json');compare(R,C);print('million-term prefix',N,'flips',R['flips'],'same max / min',R['same_max'],R['same_min'])
        for k in ['cut1','cut2','cut3','squarefree','oddsf','flip','shell1','shell2','shell']:print(k,R['energies'][k][3:])
        if test:
            for key in ('flips','same_max','same_min','shell_cross','interactions'):reject(key,compare,R,C|{key:None})
            for key in ('oddsf','flip','cut1'):y=deepcopy(C);y['energies'][key][-1][0]+=1;reject(key,compare,R,y)
        for job in jobs:print('cup, (dimension,path) x2, (labels,height,index,response)',job.result(),flush=True)
    for f in ['selectors_r2.json','cofactors_r2.json','contacts_r2.json','scripts/verify_r2.py']:print(f,sha(f))
    print('PASS; mutations rejected',len(FAILS),','.join(FAILS))
def collision_certificate():
    A,C,G=forms();X=sy.symbols('X');pol=[sy.Poly(g.subs({A:X,C:1}),X) for g in G[:3]];P=sy.prod(pol)
    ck(sy.discriminant(P)==-2**1117*3**20*7**8*17**8*337**12*2129**8,'mark discriminant')
    ck(sy.discriminant(pol[0]*pol[1])==-2**53*3**4,'early discriminant')
    for p in (3,7,17,337,2129):
        F=P.set_modulus(p);H=sy.gcd(F,F.diff());linear=H.ground_roots();expected={337:[-155,-74,-1,2,75,156],2129:[-757,-211,212,758]}.get(p,[])
        ck(sorted(linear)==expected and all(v==1 for v in linear.values()),'rational multiple roots')
        for a in expected:
            ck(P.eval(a)%p**2==0 and P.diff().eval(a)%p==0 and P.diff().diff().eval(a)%p!=0,'simple collision')
            ck(pol[2].eval(a)%p==0 and (pol[1].eval(a)%p==0)==(p==337 and a not in (-155,156)),'which mark')
    ck(not sy.gcd((pol[0]*pol[1]).set_modulus(3),(pol[0]*pol[1]).diff().set_modulus(3)).ground_roots(),'early rational roots')
    u,y=sy.symbols('u y');ck(sy.cancel((1-u**4)*(1-u**(-4))+64*y*(1-y)/(1-2*y)**4).subs(y,(1-u)**2/(2*(1+u**2))).cancel()==0,'quadratic norm')
    return pol

def best(k,d,groups):
    ck(sum(l for l,e in groups)==k and all(e==d for l,e in groups),'tree')
    return k-max(l-((l+e-1)//e) for l,e in groups)

def low(pol,den,root):
    p=337;ck((-48384*pow(15625,-1,p))%p==root%p and root==-155,'low root')
    y=int(pol[2].eval(sy.Rational(-48384,15625))*15625**16);ck(y%p**2==0 and y%p**3!=0,'low contact')
    ck(best(2,2,[(1,2),(1,2)])==den,'sharp extra 337')

def sharp_contact(test):
    pol=collision_certificate();low(pol,2,-155)
    for k in range(2,4097):
        ck(best(k,2,[(k-1,2),(1,2)])==(k+1)//2+int(k%2==0),'parity gap')
    if test:reject('collision-cost',low,pol,1,-155);reject('collision-root',low,pol,2,-74);reject('wrong-tree',best,4,2,[(1,2),(2,2)])
    print('degree 21 mark discriminant, 10 rational double roots, 4095 parity tests; low 337^2 fully absorbed')

if __name__=="__main__":main()
