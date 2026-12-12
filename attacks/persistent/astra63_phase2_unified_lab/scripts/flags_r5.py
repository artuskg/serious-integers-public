#!/usr/bin/env python3
"""Exact normalized flags: complete two-row projections, full coordinate cuts and two-free charts."""
from math import prod,gcd,comb
from fractions import Fraction as F
from collections import Counter
from itertools import combinations
from verify_r3 import ROOT,ck,load,dump,gp,sha
from verify_r4 import OLD
from core_r4 import args
from sympy import factorint
import wide
C=ROOT/'r5partial';C.mkdir(exist_ok=True)
CA={'2730k':'807c0fdf20731ef1f5308d1af743ce2d7b2ab9f3be5cd3d83bf4d332bbe162fc',
    '3990g':'366687a4712b33d51472c9cc7348aae594519f80b7fc7ffe5e9aac4337bbde15',
    '4290u':'79ae6c3e6e8048de0366d66abb20601da75aba7e9118f533e334abce011f6cae'}
PAIRS={110:['a','b'],330:['a','b'],690:['a','b'],2730:['k','a'],3990:['g','a'],4290:['u','a'],53130:['bo','cs']}
def frac(t):return [t.numerator,t.denominator]
def checkpair(R):
    # (Y;Z) has a normalized common first column (1,1).
    m,b,a,q,T,H,W=R;D=F(*T);II=F(*H);III=F(*W)
    ck(m>=2 and min(b,a,q,D)>0 and II==q/(2*D) and III==F(b,2*a) and III/2<=II<=III,'marked flag')

def pair(R):
    ck(R[1,1] and not any(a<0 for a,b in R),'pair normalization')
    m=sum(R.values());q=gcd(*(b-a for a,b in R));s=sum(a*n for (a,b),n in R.items());tot=0;U=V=0;cut=None
    pts=sorted((F(b,a),a,b,n) for (a,b),n in R.items() if a)
    for t,a,b,n in pts:
        tot+=n*(U*b-a*V);U+=n*a;V+=n*b
        if cut is None and 2*U>=s:cut=t
    tot+=s*sum(abs(b)*n for (a,b),n in R.items() if not a)
    D=sum(abs(b-cut*a)*n for (a,b),n in R.items())
    ck(U==s and q>=1 and tot%q==0 and D>0,'slope')
    J=[m,s,tot//q,q,frac(D),frac(q/(2*D)),frac(F(s*q,2*tot))];checkpair(J);return J

def pairs(n):
    l=list(factorint(n));T=2**len(l);B=prod(p+1 for p in l)//6;b=B//T
    names=[str(n)+s+'1' for s in PAIRS[n]]
    src='get(E)={if(ellglobalred(E)[1]!=N,error("level"));return([vector(#P,i,-ellap(E,P[i])),Vec(ellan(E,B))]);}\n'
    out=gp(src+f'N={n};P={l};B={B};print([get(ellinit("{names[0]}")),get(ellinit("{names[1]}"))])\n')
    if n==53130:
        chk=gp('fre(U,V)={my(s=if(U%4==3,1,-1));return(ellidentify(ellinit([1,(s*(V-U)-1)/4,0,-U*V/16,0]))[1][1]);}\nprint([fre(121,-48234496),fre(15625,48384)])\n')
        ck(chk==['53130bo2','53130cs4'],'matched')
    S=[];opposite=out[0][0]!=out[1][0]
    for mode in ['infty','all']:
        P=Counter()
        for a,b0 in zip(*[r[1][:(B if mode=='infty' else b)] for r in out]):
            if a<0:a,b0=-a,-b0
            if mode=='all' and opposite:P[a,b0]+=T//2;P[a,-b0]+=T//2
            else:P[a,b0]+=1 if mode=='infty' else T
        W=Counter()
        for (a,t),c in P.items():W[abs(t),a if t>=0 else -a]+=c
        H,J=pair(P),pair(W);ck(H[2:4]==J[2:4],'orientation')
        if mode=='all' and opposite:ck(F(*H[4])==J[1] and F(*J[4])==H[1],'Walsh width')
        S.append([H,J])
    return [names,[r[0] for r in out],S]

CHART=r'''
rat(a)=[numerator(a),denominator(a)];
chart(V)={my(g=matsize(V)[1],m=matsize(V)[2],I=Vec(matindexrank(V)[2]),F,G=(V*V~)^-1,R=V~*G*V,st=vecsort(vector(m,j,[R[j,j],j])),A,K,h,u,M,W,T,e,q,LL=List(),D0=abs(matdet(mathnf(V))),U,J,C,b2,b1,X,pk);
 if(#I!=g,error("pivot"));F=Vec(setminus([1..m],Set(I)));if(#F<2,error("dimension"));
 I=concat(I,[F[1],F[#F]]);A=vecextract(V,[1..g],I);K=matkerint(A);h=abs(matdet(vecextract(K,[g+1,g+2],[1,2])));
 if(A*K!=0||h*abs(matdet(mathnf(A)))!=abs(matdet(vecextract(A,[1..g],[1..g]))),error("saturation"));
 b2=abs(matdet(vecextract(A,[1..g],[1..g])));b1=abs(matdet(mathnf(vecextract(A,[1..g],[1..g+1]))));
 for(d=1,2,
   J=vector(d,i,st[i][2]);U=setminus([1..m],Set(J));M=vecextract(V,[1..g],U);X=vecextract(V,[1..g],J);
   if(matrank(M)!=g,error("width"));C=M~*(M*M~)^-1*X;if(M*C!=X,error("lift"));
   pk=vecmax(vector(#U,i,sum(j=1,d,abs(C[i,j]))));q=abs(matdet(mathnf(M)))/D0;
   T=matdet(V*V~)/matdet(M*M~);if(T!=matdet(matid(d)+C~*C),error("Gram"));
   listput(LL,[J,q,rat(pk),rat(T)]));
 return([g,m,D0,matdet(V*V~)/D0^2,I,vector(g+2,i,Vec(K[i,])),[b1/abs(matdet(mathnf(A))),h],Vec(LL)]);
}
'''
INIT=OLD[OLD.index('cf('):OLD.index('orders(X,A)')]+OLD[OLD.index('run(N)={'):OLD.index('s=lcm(denominator')]
def raw_small(n):
    return gp(CHART+INIT+'s=lcm(denominator(X),denominator(A));return([chart(s*X),chart(s*A)]);}\nprint(run('+str(n)+'))\n')

def raw_sign(nm,rebuild=False):
    old=ROOT/('r3partial' if nm=='2730k' else 'r4partial')/(nm+'.json')
    if old.exists() and not rebuild:
        ck(sha(old)==CA[nm],'order seal');z=load(old)
    else:
        wide.CACHE=C;wide.gp=gp;z=wide.make(nm,cache=False)
        ck(sha(C/(nm+'.json'))==CA[nm],'new order seal')
    r=load('cores_r4.json')[nm];indices=args(nm,r['row'])[0][4];V,aa,s=wide.vecs(nm,z)
    W=[V[i] for i in indices];b=len(z[3]);ck(all(sum(V[i][j]*c for i,c in r['row'])==a for j,a in enumerate(z[4])),'selector')
    text=';'.join(','.join(map(str,row)) for row in zip(*W))
    data=gp(CHART+f'V=[{text}];print([chart(vecextract(V,[1..{z[1]}],[1..{b}])),chart(V)])\n')
    ck([v[3] for v in data]==r['ladder'][-2:] and [v[2] for v in data]==[1,1],'prefix and full Gram')
    return data

def det(u,v):return u[0]*v[1]-u[1]*v[0]
def hull(vertices):
    def half(V):
        t=[]
        for p in V:
            while len(t)>1 and det((t[-1][0]-t[-2][0],t[-1][1]-t[-2][1]),(p[0]-t[-2][0],p[1]-t[-2][1]))<=0:t.pop()
            t.append(p)
        return t[:-1]
    z=sorted(set(vertices));return half(z)+half(z[::-1])

def evaluate(rec):
    g,m,d,H,I,K,(q1,q2),full=rec
    ck(len(K)==len(I)==len(set(I))==g+2 and min(I)>0 and max(I)<=m and d>0 and H>0,'shape')
    ck(gcd(*(det(v,w) for v,w in combinations(K,2)))==1 and abs(det(K[-2],K[-1]))==q2 and gcd(*K[-1])==q1,'saturated plane')
    B=sum(abs(det(v,w)) for v,w in combinations(K,2));W=sum(abs(det(v,K[-1])) for v in K)//q1
    pts=[]
    for a,b in combinations(K,2):
        t=det(a,b)
        if not t:continue
        for s in (-1,1):
            x,y=F(b[1]-s*a[1],t),F(s*a[0]-b[0],t)
            if all(abs(u*x+v*y)<=1 for u,v in K):pts.extend([(x,y),(-x,-y)])
    poly=hull(pts);area=sum(det(p,q) for p,q in zip(poly,poly[1:]+poly[:1]))/2
    wide1=max(K[-1][0]*x+K[-1][1]*y for x,y in poly)
    H2=sum(det(a,b)**2 for a,b in combinations(K,2));H1=sum(det(a,K[-1])**2 for a in K)//q1**2
    ans=[]
    for k,q,a,vol,h in [(1,q1,W,2*wide1,H1),(2,q2,1,q2*area,1)]:
        II=q/vol;III=F(B,2**k*a);ck(III/comb(g+k,k)<=II<=III and F(B,a)**2*h<=comb(g+k,k)*H2,'flag comparison')
        ans.append([q,B,a,frac(vol),frac(II),frac(III)])
    for k,(j,q,p,t) in enumerate(full,1):
        ck(len(set(j))==k and q>=1 and F(*p)>=0 and F(*t)>=1,'full lift')
    return [len(poly),ans]

def generate(rebuild=False):
    out={'marked':{},'charts':{}}
    for n in PAIRS:
        a=pairs(n);out['marked'][str(n)]=a;print('pair',n,a[2][1][0],flush=True)
    for n in [110,330,690]+list(CA):
        raw=raw_small(n) if isinstance(n,int) else raw_sign(n,rebuild)
        R=[[v,evaluate(v)] for v in raw];out['charts'][str(n)]=R
        for r,b in R:print('flag',n,r[:2],'q',r[6], 'chart',b[1][1][1],'full',[(j,q,int(F(*t)*1000)) for j,q,t,_ in r[-1]],flush=True)
        dump('r5partial/flags.json',out)
    return out
if __name__=='__main__':generate()
