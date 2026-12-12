#!/usr/bin/env python3
"""Astra Round 3: exact, standalone replay (Python 3.10+, SymPy, GP with elldata).
Run with -B -O --selftest. No search or lab imports; never writes the receipts.
"""
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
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
def gp(s):
    p=subprocess.run(['gp','-fq','-s','384M'],input=s,text=True,capture_output=True,timeout=900)
    ck(p.returncode==0 and all('Warning:' in l for l in p.stderr.splitlines() if '***' in l) and p.stdout.strip(),p.stderr[-1400:]);return json.loads(p.stdout)

PRIME_SHA='0f1f8ce5028a6d4a7a1adae8f0db97f6d3de41551a077b2b2aea795d1173267c'
TOP=8*N

def extend(k):
    return gp(GP.replace('forprime(p=2,B',f'forprime(p={k*N+1},B')+f'run({(k+1)*N})\n')

def paired(T):
    # Finite analogue: disjoint opposite-class intervals, stratified by rank.
    # No claim of the asymptotic staircase of cyclotomic restrictions here.
    out=set();stats=[]
    for k in range(1,23):
        prev=None; pairs=[]
        for p,a,b in T:
            if p>=2**(k+1):break
            if p<2**k or b!=-1:continue
            ck(abs(a)==1,'order five')
            if prev and prev[1]!=a:
                pairs.append([prev[0],p]);prev=None
            else:prev=(p,a)
        j=min(len(pairs),quota(k));selected=[pairs[(2*i+1)*len(pairs)//(2*j)] for i in range(j)]
        ck(all(u[1]<v[0] for u,v in zip(selected,selected[1:])),'disjoint')
        stats.append([k,quota(k),len(pairs),j,sum(v-u for u,v in selected)])
        out.update(p for pair in selected for p in pair)
    ck(len(out)==2*sum(v[3] for v in stats));return out,stats

def cutoff(n):
    l,r=logs(n+2);u=l//Z;ck(u==r//Z and (l*l)//(Z*Z)==(r*r)//(Z*Z))
    return max(2,l*l//(Z*Z)),max(2,n*n//(u+1)**2)

def observation(pair):
    n,T=pair;Y,H=cutoff(n);flip,stats=paired(T)
    U=array.array('i',[0])*(TOP+1);V=U[:];P=U[:];U[1]=2
    for p,a,b in reversed(T):
        U[p]=a;V[p]=b
        for i in range(p,TOP+1,p):P[i]=p
    # independent prime index check (smallest divisor, not primes inferred by nonzero trace)
    ck([i for i in range(2,TOP+1) if P[i]==i]==[p for p,a,b in T],'ordered primes')
    # Bits mark exclusion by a collar. Positive trace class first, then negative.
    collars=[(s,h) for s in (1,-1) for h in (2,4,3,9)]
    mask=bytearray(TOP+1);neg=bytearray(TOP+1);omega=bytearray(TOP+1)
    omega[1]=1;C,D=poly(n);bins=defaultdict(lambda:[0]*7);bym=defaultdict(lambda:[0]*7)
    for p,a,b in T:
        if H<p<=9*H and b==0:
            mask[p]=sum(1<<j for j,(s,h) in enumerate(collars) if a==2*s and p<=h*H)
    res={};primes=0
    for m in range(2,TOP+1):
        p=P[m];ck(p>=2 and m%p==0,'sieve');h=m//p
        if h==1:primes+=1
        if p>Y and h%p and omega[h]:
            omega[m]=omega[h]+1
            if h>1:
                a=U[p]*U[h]+5*V[p]*V[h];b=U[p]*V[h]+V[p]*U[h]
                ck(a%2==b%2==0,'trace integrality');U[m]=a//2;V[m]=b//2;mask[m]=mask[p]|mask[h]
            a,b=U[m],V[m];neg[m]=neg[h]^(p in flip);s=1-2*neg[m];l,r=weight(m,C,D) if a or b else (0,0)
            plus(bins['base'],a,b,l,r);plus(bins['flip'],s*a,s*b,l,r)
            plus(bins['p' if h==1 else 'pq' if omega[m]==3 else 'more'],a,b,l,r)
            if p>H:plus(bym[mask[m]],a,b,l,r)
        if m in (N,2*N,4*N,8*N):
            ck(primes==[82025,155611,295947,564163][m.bit_length()-21],'pi')
            ck(bins['base'][4:]==bins['flip'][4:] and bins['base']==add(add(bins['p'],bins['pq']),bins['more']),'partition')
            block={k:energy(v) for k,v in bins.items()};block['between']=[cross(bins[q],bins[t]) for q,t in [('p','pq'),('p','more'),('pq','more')]]
            for j in range(-1,8):
                W=[0]*7
                for k,u in bym.items():
                    if j<0 or not ((k>>j)&1):W=add(W,u)
                block['high' if j<0 else str(j)]=energy(W)
            res[str(m.bit_length()-1)]=block
    return {'Y':Y,'H':H,'layers':res,'pairs':stats}

TARGETS={'2310o':[2310,13,46080,[16335,49]],'2730k':[2730,2,430080,[78125,7168]],
         '3570m':[3570,6,28800,[459,3125]],'3570b':[3570,16,215040,[]],
         '2534e':[2534,1,49500,[7,32761]]}
# Reconstruct on raw rational plus symbols, not the search order. Matrix equalities
# include old lines. The last check uses a cyclic evaluation only to bound a radius.
MOD=r'''
default(parisizemax,9000000000);
shortcore(V,B,d)={
 my(n=matsize(V)[2],J=vector(n,i,i),G,r,pr=0,U,j,e,ff,T,K,m,w,best=0,h=0,v,tmp);
 while(#J>B+2*d,
   G=(V*V~)^-1;r=2;j=0;for(i=B+1,#J,e=V[,i]~*G*V[,i];if(e<r,r=e;j=i));
   if(!j||2*r>=1,error("leverage"));pr=max(pr,r);
   U=select(i->i!=j,vector(#J,i,i));J=vecextract(J,U);V=vecextract(V,U));
 K=matkerint(V);K=K*qflll(K,1);m=matsize(K)[2];
 if(V*K!=0||m!=#J-d||matrank(K)!=m,error("terminal kernel"));
 w=vector(#J);for(i=1,m,v=K[,i];for(k=1,i-1,v-=K[,k]*(K[,k]~*v)/(K[,k]~*K[,k]));
   if(i>1,for(k=1,i-1,if(K[,k]~*v,error("orthogonality"))));K[,i]=v;
   h=max(h,v~*v);for(k=1,#J,w[k]+=v[k]^2));
 return([n,#J,m,ceil(10000*pr),ceil(10000*h),ceil(10000*vecmax(w)),Vec(J)]);
}
part(M,P,W,A,E,sg,tgt,H,L,c,resp,B,runCore)={
 my(X=matid(msdim(M)),s=vector(#P,i,(-1)^bittest(sg,i-1)),d,I,Y,idx,p,ps,Q,U,F,prev,T,Z,acc,pow,K,J,piv,V,dat=[],v,bad,operators=vector(B),rankC,cc,cyc);
 for(j=1,#P,X=matimage(X+s[j]*W[j]*X));X=matimage(H*X);d=matsize(X)[2];if(!d,error("empty"));
 if(tgt&&s!=vector(#P,i,-ellap(E,P[i])),error("wrong sign"));
 I=matid(d);J=matindexrank(X)[1];Y=vecextract(X,J,Str("1..",d))^-1;K=I;
 for(j=1,#A,p=prime(j);idx=setsearch(P,p);U=A[j]*X;
  if(idx,U=U+s[idx]*(W[idx]*U+X));T=Y*vecextract(U,J,Str("1..",d));
  if(X*T!=U,error("action"));operators[p]=T;if(tgt,K=K*matker((T-ellap(E,p))*K)));
 if(tgt&&matsize(K)[2]!=1,error("target line"));
 Z=0*I;V=vector(#L);for(i=1,#L,F=factor(L[i]);Q=I;
   for(j=1,matsize(F)[1],p=F[j,1];idx=setsearch(P,p);prev=I;T=operators[p];pow=T;
    for(h=2,F[j,2],U=(T-if(idx,s[idx]*p,0))*pow-p*prev;prev=pow;pow=U);Q=Q*pow);
   V[i]=Q;Z+=c[i]*Q);
 if(tgt,
   if(matrank(Z)!=1||Z*K!=resp*K,error("response"));
   for(j=1,#A,p=prime(j);if(Z*(operators[p]-ellap(E,p))!=0,error("complement"))),
   if(Z!=0,error("opposite action")));
 for(t=1,20,v=vector(d,j,(j+1)^t)~;cc=Mat(vector(#L,j,V[j]*v));if(matrank(vecextract(cc,Str("1..",B)))==d,cyc=t;break));
 if(!cyc,error("no cyclic vector"));cc=cc*denominator(cc);if(mathnf(cc)!=mathnf(vecextract(cc,Str("1..",B))),error("prefix"));
 if(runCore,dat=shortcore(cc,B,d));return([d,cyc,dat]);
}
run(N,nm,sg,ab,L,c,b,resp,mixed)={
 my(E=ellinit(nm),P=Vec(factor(N)[,1]),B=prod(j=1,#P,P[j]+1)\(6*2^#P),D,X,J,w,M,W,A,H,l=2,s,t=[],F,R);
 if(ellglobalred(E)[1]!=N,error("conductor"));[D,X]=msfromell(E);J=mslattice(D,Mat([X[1],X[2]]));w=abs(mspetersson(D,J)[1,2]);
 if(#ab,
   F=ellinit(concat(Str(N),if(N==2310,"o2",if(N==2730,"k2",if(N==3570,"m2","e2")))));
   R=factor(4*x^3+F.b2*x^2+2*F.b4*x+F.b6)[,1];
   if(#R!=3,error("split"));R=vecsort(vector(3,i,-4*polcoef(R[i],0)/polcoef(R[i],1)));
   if(vecsort([R[2]-R[1],R[3]-R[2]])!=vecsort(ab),error("root gaps")));
 M=msinit(N,2,1);W=vector(#P,j,msatkinlehner(M,P[j]));A=vector(primepi(B),j,mshecke(M,prime(j)));
 while(N%l==0,l=nextprime(l+1));H=A[primepi(l)]-(l+1);
 s=part(M,P,W,A,E,sg,1,H,L,c,resp,B,!mixed);
 if(mixed,t=part(M,P,W,A,E,0,0,H,L,b,resp,B,0));
 print([w,B,s,t]);
}
'''

def unpack(nm,z):
    n,sg,m,ab=TARGETS[nm];mixed=(n==2534);T=2**len(sy.factorint(n));r=T//(1+mixed)
    B=prod(int(p)+1 for p in sy.factorint(n))//(6*T);M=isqrt(n**3-1)+1;s=isqrt(isqrt(n**5-1))+1
    ck(z['meta']==TARGETS[nm] and m%r==0,'target');w=z['row']
    ck(len(w)*r<=s and max(abs(x) for i,j,x in w)==1+mixed,'height or budget')
    ck(all(type(i)==type(j)==type(x)==int and x and 1<=i<=M and j in range(1+mixed)
           and all(p<=B for p in sy.factorint(i)) for i,j,x in w),'alphabet')
    c={(i,j):x for i,j,x in w};ck(len(c)==len(w),'duplicate')
    L=sorted(set(range(1,B+1))|{i for i,j in c});a=[c.get((i,0),0)+c.get((i,1),0) for i in L];b=[c.get((i,0),0)-c.get((i,1),0) for i in L]
    return [n,nm+'1',sg,ab,L,a,b,m//r,int(mixed)], [B,len(w),r*len(w),max(L),s,M]

def modular(item):
    nm,z=item;args,meta=unpack(nm,z);w,B,a,b=gp(MOD+'run('+','.join(json.dumps(x) for x in args)+')\n')
    ck(w==TARGETS[nm][2] and B==meta[0],'cup')
    if a[2]:
        n,k,r,p,h,v,J=a[2];ck(n==len(args[4]) and k<=B+2*a[0] and 0<=p<=5000 and 0<v<=h,'core')
        # row energy over terminal orthogonal directions plus leverage tail, not independent.
        energy_num=v+(20000 if n>k else 0);rad=1+isqrt(energy_num*logs(2*n)[1]*10000//(2*Z))
        a[2].append(rad)
    return [nm,w,meta,a,b]

# Rational marks, the fixed/moving decomposition and an independent local field check.
WILD=r'''
default(parisizemax,4000000000);
check()={my(G,q,Q,W=List());
 forstep(b=1,7,2,G=b*y+16;for(n=1,3,
   q=polresultant(G,(1-2*y)^4*x^2+64*y*(1-y)*(x-1),y);q=q/content(q);G=subst(q,x,y);
   Q=subst(q,x,x^4);if(!polisirreducible(Q)||poldegree(Q)!=2^(n+2),error("coordinate"));
   listput(W,[b,n,valuation(nfdisc([Q,[2]]),2)])));
 print(Vec(W));}
check()
'''

def wild(n,b):
    d=2**(n+2);ck(b%2==1)
    if b%4==3:return F(n+2)-F(2,d)
    return n+F(3,2)-(F(2,d) if b%8==1 else 0)

def defect(k,d):return F(k-1)-F(k-gcd(k,d),d)

def price(k,d,m):
    z=F(k,d)+1-F(gcd(k,d),d)
    return (z*m).__floor__()

def residue():
    X,U=sy.symbols('X U');g=[1-2*X]
    for j in range(2):g.append(sy.resultant((1-2*X)*(1+U*U)-2*U,g[-1].subs(X,1-U**4),U))
    f=sy.Poly(prod(g),X);disc=int(sy.discriminant(f.as_expr(),X))
    ck(disc==-2**1117*3**20*7**8*17**8*337**12*2129**8,'mark discriminant')
    def ev(x):return [int(v.subs(X,x)) for v in g]
    co=[list(map(int,sy.Poly(v,X).all_coeffs())) for v in g]
    def horner(a,z):
        v=0
        for i in a:v=v*z+i
        return v
    def vp(x,p):
        ck(x!=0);t=0
        while x%p==0:x//=p;t+=1
        return t
    data={}
    for p in [3,7,17,337,2129]:
        roots={};test=sy.Poly(sy.gcd(f,f.diff(),modulus=p),X,modulus=p)
        for j in range(-(p//2),1+p//2):
            if int(test.eval(j))%p:continue
            a=ev(j);hits=[i for i,t in enumerate(a) if t%p==0];ck(hits in ([1,2],[2]))
            internal=len(hits)==1;choices=[]
            # All lifts to p^2; count the zeros of the divided double-root equation mod p.
            for k in range(p):
                h=[horner(co[i],j+k*p) for i in hits];v=sum(vp(y,p) for y in h);ck(v>=2)
                if v>=3:choices.append(k)
            ck(len(choices)==2,'separation');roots[str(j)]=[int(internal),choices]
        if p<337:ck(not roots);continue
        rows={}
        for e in [7,16,32,64]:
            for sign in ['neg','pos']:
                L=defaultdict(list)
                for r in range(1,p):
                    t=pow(r,e,p);d=t if sign=='neg' else t+16
                    if d%p==0:continue
                    z=(16 if sign=='pos' else -16)*pow(d,-1,p)%p;z=z-p if z>p//2 else z
                    if str(z) in roots:L[str(z)].append(r)
                rows[str(e)+sign]=dict(L)
        data[str(p)]={'roots':roots,'access':rows}
    ck(sy.gcd(sy.Poly(X**32-256,X),sy.Poly(32*X**31,X)).degree()==0,'split polynomial')
    return data

def family():
    # Exact factors via GP, and primality by APRCL / isprime, not probable-prime status.
    rs=list(range(3,102,2));pp=list(map(int,sy.primerange(3,501)))
    nums=[v for r in rs for v in (r**8-4,r**8+4,r**16+16)]+[p**7+16 for p in pp]
    z=gp('V='+str(nums)+';print(vector(#V,i,my(f=factor(V[i]));if(!vecmin(apply(isprime,Vec(f[,1]))),error("prime"));[Vec(f[,1]),Vec(f[,2])]))\n')
    fs={}
    for x,(ps,ks) in zip(nums,z):
        ck(len(ps)==len(set(ps))==len(ks) and prod(p**k for p,k in zip(ps,ks))==x,'decomposition');fs[x]=dict(zip(ps,ks))
    split=[];sevens=[]
    def sf(x):return prod(p for p,k in fs[x].items() if k%2)
    for r in rs:
        b=r**8;c=b*b+16;M=b-4;L=b+4;N=sf(M);T=sf(L)
        a=prod(p**(8-gcd(k,8)) for p,k in fs[c].items());u=isqrt(M//N);v=isqrt(L//T)
        ck(u*u*N==M and v*v*T==L and M*L*c==r**32-256,'split product')
        ck(prod(gcd(x,y) for x,y in [(c,M),(c,L),(M,L)])==1,'coprime')
        # L_c^8=c^7/a; exact mobile budget vs price, no archimedean floor.
        ck(c**7%a==0 and prod(p**int(8*defect(k,8)) for p,k in fs[c].items())==c**7//a,'P')
        split.append([r,N,T,c**7//a,int(a*max(N,T)**4>=c**8)])
    for p in pp:
        b=p**7;c=b+16
        odd=prod(q**(price(k,16,8)-8*price(k,16,1)) for q,k in fs[c].items())
        dy=8*(F(11,8)+wild(2,b));ck(dy.denominator==1 and dy in (38,39,42))
        gain=p**(price(7,8,8)-8*price(7,8,1))*odd;ck(gain==p**6*odd,'post-power')
        sevens.append([p,odd,int(dy),int(dy-11)])
    return {'split':split,'sevens':sevens}

def arithmetic():
    W=gp(WILD);ck(W==[[b,n,int(wild(n,b)*2**(n+2))] for b in (1,3,5,7) for n in (1,2,3)],'wild ledger')
    for n in range(1,10):
        D=2**(n+2)
        for j in range(1,n+3):
            d=2**j
            for k in range(1,4*d+1):
                ck(price(k,d,D//2)==(k-defect(k,d))*D/2,'integral power')
                ck(0<=defect(k,d)<=F(D-1,D)*k and price(k,d,1)==(k+d-1)//d,'pricing')
                if d==8:ck(defect(k,d)<=F(7,4)*(k//2),'large square')
                if d==2 and k>=2:ck(defect(k,d)-defect(k-1,d)==(k%2==0),'internal')
        ck(1-F(4,D)-(1-F(1,D))==-F(3,D) and F(1,D)-F(2,D)==-F(1,D),'joint')
    return {'wild':W,'collision':residue(),**family()}

def recompute_rays():
    ck(sha('spin_primes.json')==PRIME_SHA,'prime prefix')
    T=load('spin_primes.json')
    with ThreadPoolExecutor(3) as ex:
        for shard in ex.map(extend,range(1,8)):T+=shard
    ck(len(T)==564163 and sum(p==41959 for p,a,b in T)==1,'signed count')
    print('extended genuine labels',len(T),'pairs',len(paired(T)[0])//2,flush=True)
    with ProcessPoolExecutor(3) as ex:
        return dict(zip(('12','13','14'),ex.map(observation,[(n,T) for n in [12,13,14]])))

def eq(x,y):ck(x==y,'comparison')

def check_adams(coeff):
    # Character values over the exact quadratic field. At exponents 1..20 check
    # the complete periodic table, not just first powers on the changed classes.
    t=sy.Symbol('t')
    def red(v):return sy.rem(v,t*t-t-1,t,domain=sy.ZZ).expand()
    def trace(x,j):
        a,b=2,x
        for _ in range(j):a,b=b,red(x*b-a)
        return a
    def sym(x,j):
        a,b=1,x
        for _ in range(j):a,b=b,red(x*b-a)
        return a
    def star(v):return red(sy.sympify(v).subs(t,1-t))
    def ad(v):return red(v**5+coeff[0]*v**3+coeff[1]*v)
    for x in (0,1,-1,2,-2,t,-t,t-1,1-t):
        ck(ad(x)==trace(x,5)==red(sym(x,5)-sym(x,3)),'Adams fifth')
        ck(red(x**5-ad(x)-5*(x+sym(x,3)))==0,'congruence')
    for j in range(1,21):
        u,v=trace(-t,j),trace(1-t,j)
        for fun in (lambda z: sym(z,3),lambda z:sym(z,5),ad,lambda z:red(z+star(z))):
            delta=[red(fun((-1)**j*z)-fun(z)) for z in (u,v)]
            ck(red(sum(delta))==0 and (j%2==1 or delta==[0,0]),'odd cancellation')
    ck(red(trace(-t,5)-2)==0 and red(trace(1-t,5)+2)==0 and red(trace(1-t,10)-2)==0)
    ck(red(-2*(-t+1-t))==4*t-2 and star(4*t-2)==2-4*t,'anti-phase')

def algebra():
    check_adams([-5,5]);X,h,t=sy.symbols('X h t')
    # beta=13/15 outer tangency; d=2/15 and 10d-1=1/3.
    ck(10*F(2,15)-1==F(1,3) and F(15,2)*F(2,15)==1,'threshold')
    ck(sy.expand((X**2-1)-(X-1)*(X+1))==0,'collars')
    f=4*t/(3+t);v=t*sy.diff(f,t)
    ck(v.subs(t,1)==F(3,4) and sy.diff(v,t).subs(t,1)==F(3,8),'saddle')
    # Restore powers for a good-q unit Fourier mean, including the constant.
    q=sy.symbols('q');E=1-2*X+X**2
    ck(sy.cancel((1-E)-E/(q-1)-(1-q*E/(q-1)))==0,'multiples')
    # An independent formal degree-9 jet of the Euler reinsertions.
    l=[sy.Integer(1),h]
    for i in range(2,10):l.append(sy.expand(h*l[-1]-l[-2]))
    ck(sy.rem((1-h*X+X**2)*sum(v*X**j for j,v in enumerate(l))-1,X**10,X)==0,'Euler inversion')
    # Non-diagonal two-sign toy: eligibility is in the image lattice, not the ambient lattice.
    for k in range(-8,9):
        for l in range(-8,9):
            b=6*k+10*l;eligible=(b%4==0)
            lifts=[(i,j) for i in range(-20,21) for j in range(-20,21) if 12*i+20*j==b]
            ck(bool(lifts)==eligible,'image parity')
            for i,j in lifts:
                ck(2*max(abs(i),abs(j),abs(k-i),abs(l-j))==max(abs(k)+abs(2*i-k),abs(l)+abs(2*j-l)),'binary')

def check_action(nm,z,A,B):
    args,meta=unpack(nm,z);L,x,y,r=args[4:8]
    ck(sum(A[i]*j for i,j in zip(L,x))==r,'scalar response')
    if B:ck(sum(B[i]*j for i,j in zip(L,y))==0,'sibling response')

def mutate(D,ar,rays,cores):
    for tag,nm in [('target','2730k'),('opposite','2534e')]:
        orig=D[nm];args,_=unpack(nm,orig);m=max(args[4]);A=[0]+gp(f'print(Vec(ellan(ellinit("{nm}1"),{m})))\n');B=[]
        if nm=='2534e':B=[0]+gp(f'print(Vec(ellan(ellinit("2534a1"),{m})))\n')
        check_action(nm,orig,A,B)
        for label,kind in [('height',0),('repeat',1),('sign',2),('wrong cup',3),('index',4),('weight',5)]:
            z=deepcopy(orig);row=z['row']
            if kind==0:row[0][2]=3
            if kind==1:row.append(row[0][:])
            if kind==2:z['meta'][1]^=1
            if kind==3:z['meta'][2]*=2
            if kind==4:row[0][0]=10**9
            if kind==5:next(v for v in row if A[v[0]])[2]*=-1
            reject(tag+'/'+label,check_action,nm,z,A,B)
        if B:
            z=deepcopy(orig);r=z['row'];q=next(v for v in r if B[v[0]] and sum(k==v[0] for k,_,_ in r)==1);q[1]^=1
            ck(unpack(nm,z)[0][5]==args[5],'fixed first sum');reject('sum fixed, wrong sibling',check_action,nm,z,A,B)
    for tag,key in [('core variance',5),('core leverage',3),('core rank',2)]:
        z=deepcopy(cores['2730k']);z[3][2][key]+=1;reject(tag,eq,z,cores['2730k'])
    for tag,path in [('wild different',['wild',2,2]),('split sf',['split',3,1]),('P eighth',['split',0,3]),('extra p^6',['sevens',0,1]),('dyadic gain',['sevens',1,3]),('internal',['collision','337','roots','-155',0]),('lift',['collision','2129','roots','212',1,1]),('residue',['collision','337','access','16neg','-1',0])]:
        z=deepcopy(ar);a=z
        for q in path[:-1]:a=a[q]
        a[path[-1]]+=1;reject(tag,eq,z,ar)
    for j,(tag,path) in enumerate([('rough cutoff',['Y']),('high cutoff',['H']),('pair count',['pairs',19,3]),('width',['pairs',21,4]),('channel',['layers','23','base',2,0]),('pq cross',['layers','23','pq',5,1]),('diagonal',['layers','22','base',4,1]),('paired cross',['layers','23','flip',5,0]),('collar sign',['layers','23','4',5,0]),('between',['layers','21','between',1,0])]):
        orig=rays[str(12+j%3)];z=deepcopy(orig);v=z
        for k in path[:-1]:v=v[k]
        v[path[-1]]+=1;reject(tag,eq,z,orig)
    reject('wrong Adams cubic',check_adams,[-4,5]);reject('wrong Adams linear',check_adams,[-5,4])
    reject('image parity in ambient coordinates',eq,(6%2==0),(6%4==0))
    reject('missing nonunit q terms',eq,1-F(7,6)*F(9,16),-F(9,16)/6)
    reject('old exponent',eq,F(9,10),1-F(2,15))
    reject('wrong saddle',eq,F(16,15),F(4,3))
    ck(len(FAILS)>=20);print('rejected',len(FAILS),'; '.join(FAILS))

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--selftest',action='store_true');a=parser.parse_args()
    D=load('selectors_r3.json');ck(set(D)==set(TARGETS));algebra();ar=arithmetic();eq(ar,load('branches_r3.json'))
    print('contact tables, 12 local fields,',len(ar['sevens']),'sevenths,',len(ar['split']),'split eighths; Adams and affine checks passed',flush=True)
    with ThreadPoolExecutor(3) as ex:
        pending=[ex.submit(modular,item) for item in D.items()]
        rays=recompute_rays();eq(rays,load('rays_r3.json'))
        for n,b in rays.items():print('order',n,'Y,H',b['Y'],b['H'],'base paired cross',*[b['layers']['23'][key][-1] for key in ('base','flip')],flush=True)
        cores={}
        for j in pending:
            r=j.result();cores[r[0]]=r;print('matrix',r[0],r[1],r[2],r[3][0],r[3][2][:6],r[3][2][-1:] or r[4],flush=True)
    eq(cores,load('cores_r3.json'))
    if a.selftest:mutate(D,ar,rays,cores)
    for name in ('branches_r3.json','cores_r3.json','rays_r3.json','selectors_r3.json'):print(name,sha(name))
    print('PASS finite Round 3 replay; no general proof is certified by the program.')

if __name__=='__main__':main()
