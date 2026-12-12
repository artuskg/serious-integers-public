"""Two rational projected rows of the complete 2730k word, exact image lattices."""
from verify_r3 import gp,ck,sha,load,unpack
from pathlib import Path
from fractions import Fraction as F
from math import prod
import json
from flint import arb as A,ctx
import sympy as sy
from sympy.matrices.normalforms import smith_normal_form
ROOT=Path(__file__).resolve().parents[1]
GP=r'''
default(parisizemax,3000000000);
row(nm,L)={
 my(E=ellinit(nm),D,X,P=[2,3,5,7,13],N=2730,H,V,T,W,a,b,Z,signs,Q,idx,j,U,d,t,ans=List());
 if(ellglobalred(E)[1]!=N,error("level"));
 [D,X]=msfromell(E);V=Mat([X[1],X[2]]);if(matrank(V)!=2,error("symbol"));
 signs=vector(#P,i,-ellap(E,P[i]));
 W=vector(#P,i,msatkinlehner(D,P[i]));
 for(i=1,#P,if(W[i]*V!=signs[i]*V,error("involution")));
 H=vector(13,i,mshecke(D,prime(i)));
 for(i=1,#H,if(H[i]*V!=ellap(E,prime(i))*V,error("eigensymbol")));
 d=0;for(h=0,31,Z=V;for(i=1,#P,if(bittest(h,i-1),Z=W[i]*Z));d+=(-1)^bittest(h,1)*Z);
 if(d!=32*V,error("Walsh"));
 idx=matindexrank(V)[1][1];j=if(V[idx,1],1,2);
 for(i=1,#L,Q=factor(L[i]);T=d;
    for(k=1,matsize(Q)[1],t=primepi(Q[k,1]);a=T;b=H[t]*a;
      for(e=2,Q[k,2],U=H[t]*b-if(N%Q[k,1],Q[k,1]*a,0);a=b;b=U);
      T=b);
    U=T[idx,j]/V[idx,j];if(T!=U*V,error("scalar"));
    listput(ans,[ellak(E,L[i]),U]));
 return([signs,Vec(ans)]);
}
'''
def bounds(a):
    z=a*10**14
    return [int(z.lower().floor().unique_fmpz()),int(z.upper().ceil().unique_fmpz())]
def ratio(v,w):
    a=[u for col in v for u in col];b=[u for col in w for u in col]
    ck(len(a)==len(b) and any(a) and any(b),'zero map')
    ck(all(x*z==y*t for x,y in zip(a,b) for t,z in zip(a,b)),'cross-block scalar')
    j=next(i for i,u in enumerate(a) if u)
    return F(b[j],a[j])
def data():
    z=load('selectors_r3.json')['2730k']
    _,meta=unpack('2730k',z);w=z['row'];L=[u for u,j,t in w]
    ck(max(max(sy.factorint(i) or [1]) for i in L)<=41,'basis primes')
    src=GP+'L='+json.dumps(L)+';print([row("2730k1",L),row("2730l1",L)]);\n'
    from hashlib import sha256
    path=ROOT/'partial'/('word-'+sha256(src.encode()).hexdigest()[:18]+'.json')
    path.parent.mkdir(exist_ok=True)
    if not path.exists():path.write_text(json.dumps(gp(src))+'\n')
    rows=json.loads(path.read_text())
    ck(all(v[0]==[1,-1,1,1,1] for v in rows),'character')
    V,W=[[[t*r[1][i][a] for r in rows] for i,(_,j,t) in enumerate(w)] for a in (0,1)]
    ck(ratio(V,W)==32,'scalar')
    return dict(seal=sha('selectors_r3.json'),meta=meta,signs=rows[0][0],indices=L,terms=V,walsh=W)
def snf(B):
    S=smith_normal_form(sy.Matrix(B).T,domain=sy.ZZ)
    return [abs(int(S[i,i])) for i in range(2)]
def calc(v):
    ctx.prec=260
    V,W=v['terms'],v['walsh']
    ck(len(V)==len(W)==66 and ratio(V,W)==32,'scale')
    B,C=[a[:3]+[list(map(sum,zip(*a[3:])))] for a in (V,W)]
    ck(B==[[-1,-1],[-1,-1],[1,1],[13441,1]] and ratio(B,C)==32,'block partition')
    ck(list(map(sum,zip(*C)))==[430080,0],'projection')
    n=13440;u=n+1
    Q=sy.zeros(2)
    for x,y in B:
        col=sy.Matrix([x,y]);Q+=col*col.T/(x*x+y*y)
    tr=(Q**2).trace()
    eta=F(int(tr.p),int(tr.q))/8-1
    ck(eta==1-F(3*n*n,8*(u*u+1)),'trace')
    f=A(eta.numerator)/eta.denominator
    def cap(p):return (2*p+f+(f*f+4*f*p*(1-p)).sqrt())/(2*(1+f))
    p=A(1)/4;y=A(1)/2
    ck(y<cap(p) and f>(y-p)**2/(y*(1-y)),'cut')
    gap=(A(u*u+1)/2).log()/2
    x=(A(n)/2).log()/(2*gap)
    inv=(x-p)**2/(x*(1-x))
    ck(p<x<y and x<cap(p) and f>inv,'integral test')
    s=[snf(A0) for A0 in (V,W,B,C)]
    ck(s[2:]==[[1,n],[32,32*n]],'image lattice')
    return dict(blocks=B,smith=s,eta=[eta.numerator,eta.denominator],scale=10**14,
        cut_upper=bounds(cap(p)),spread=bounds(gap),x=bounds(x),inverse=bounds(inv))
def run():
    t=data();t['result']=calc(t);return t
if __name__=='__main__':
    t=run()
    print(t['result'],t['meta'],t['seal'])
    (ROOT/'frame_r9.json').write_text(json.dumps(t,separators=(',',':'))+'\n')
