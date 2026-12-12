#!/usr/bin/env python3
"""Regenerate all completed sign columns on smooth labels. Python 3, GP, NumPy."""
from pathlib import Path
from census import ROOT,gp
from sector import GP as SG
import json,math,sys,concurrent.futures
from functools import lru_cache
TARGETS=['222e','1110c','1218h','1290h','2130n']
CACHE=ROOT/'r2partial';CACHE.mkdir(exist_ok=True)
PRE=SG[:SG.index(' K=matkerint')]+r'''
 my(pp=vector(primepi(B),i,prime(i)),mm=vector(#pp),R1=ZH^-1,tt);
 for(i=1,#pp,tt=ZH*A[pp[i]]*R1;if(denominator(tt)!=1,error("not integral"));mm[i]=vector(d,j,Vec(tt[j,])));
 return([es,d,q,Vec(a),Vec(Hw),vector(d,i,Vec(R[i,])),pp,mm]);
}
make(name,N)= {
 my(P=Vec(factor(N)[,1]),B=prod(i=1,#P,P[i]+1)\(6*2^#P),M=msinit(N,2,1),Ws=vector(#P,i,msatkinlehner(M,P[i])),Ts=vector(primepi(B),i,mshecke(M,prime(i))),l=2,P0,es,E=ellinit(name));
 while(N%l==0,l=nextprime(l+1));P0=if(l<=B,Ts[primepi(l)],mshecke(M,l));
 es=vector(#P,j,-ellap(E,P[j]));print(sector(N,es,E,Ws,Ts,P,B,P0,l));
}
'''
def level(nm): return int(nm[:-1])
def make(nm,cache=True):
    f=CACHE/(nm+'.json');N=level(nm)
    if cache and f.exists():return json.loads(f.read_text())
    z=gp(PRE+f'make("{nm}1",{N})\n');f.write_text(json.dumps(z)+'\n');return z

def vecs(nm,z,extend=None):
    import numpy as np
    e,d,q,a,h,R,ps,mm=z; N=level(nm);M=math.isqrt(N**3-1)+1;T=2**len(e);s=(math.isqrt(math.isqrt(N**5-1))+1)//T
    bad=dict(zip([p for p in range(2,N+1) if N%p==0 and all(p%f for f in range(2,math.isqrt(p)+1))],e))
    if extend:
        ix,pp,aaextra,more=extend;ps=ps+pp;mm=mm+more;apdict=dict(zip(pp,aaextra))
    vec={1:tuple(x[0] for x in R)};aa={1:1}
    for p,A in zip(ps,mm):
        for i,u in list(vec.items()):
            t=i*p;old=(0,)*d
            while t<=M:
                shift=bad.get(p,0)*p if t%(p*p)==0 else 0
                v=tuple(sum(x*y for x,y in zip(row,u))-shift*x-p*y for row,x,y in zip(A,u,old))
                vec[t]=v;aa[t]=(a[p-1] if p<=len(a) else apdict[p])*aa[t//p]-(p*aa[t//(p*p)] if t%(p*p)==0 and p not in bad else 0)
                old,u=u,v;t*=p
    if any(vec[i]!=tuple(r[i-1] for r in R) or aa[i]!=a[i-1] for i in range(1,len(a)+1)):raise ValueError('prefix')
    return vec,aa,s

def show(nm):
    z=make(nm);V,a,s=vecs(nm,z);e,d,q,ap,h,R,ps,mm=z
    print(nm,'b,d,q,s',len(ap),d,q,s,'supply',len(V),'mass',sum(sorted(map(abs,a.values()))[-s:]),'maxcol',max(max(map(abs,v)) for v in V.values()),flush=True)
if __name__=='__main__':
    with concurrent.futures.ThreadPoolExecutor(3) as ex: list(ex.map(show,sys.argv[1:] or TARGETS))

# Additional prime matrices via a dual cyclic test path. Good Hecke only.
EXTRA=PRE[:PRE.index(' return([es,d,q')] + r'''
 my(Or=X*R1,Cyc=matindexrank(R)[2],J0=vecextract(R,Str("1..",d),Cyc),paths=mspathgens(M)[1],pa,ev,LP,Y0,idx0=0,Q,pvec,Hx=List(),good=List(),PE=List());
 for(i=1,#paths,pa=paths[i];if(pa[1]==+oo||pa[2]==+oo,next);ev=mseval(M,Or,pa);
   LP=Mat(vector(d,j,(ev*ZH*A[Cyc[j]]*R1)~))~;if(matrank(LP)==d,idx0=i;break));
 if(!idx0,error("no cyclic path"));Y0=LP^-1*J0~;
 forprime(pr=2,MAXP,if(N%pr==0,next);
    if(pr<=B&&pr>13,next);
    Q=mseval(M,Or,[pa[1]*pr,pa[2]*pr])+sum(bb=0,pr-1,mseval(M,Or,[(pa[1]+bb)/pr,(pa[2]+bb)/pr]));
    pvec=Y0*Q~;
    if(denominator(pvec)!=1,error("nonintegral extra column"));
    if(pr<=B&&pvec!=R[,pr],error("path check"));
    if(pr>B,tt=Mat(vector(d,j,ZH*A[Cyc[j]]*R1*pvec))*J0^-1;
      if(denominator(tt)!=1||tt*R[,1]!=pvec,error("nonintegral extra matrix"));
      listput(Hx,vector(d,j,Vec(tt[j,])));listput(good,pr);listput(PE,ellap(E,pr)));
 );return([idx0,Vec(good),Vec(PE),Vec(Hx)]);
}
''' + PRE[PRE.index('make(name,N)='):]
EXTRA=EXTRA.replace("sector(N,es,E,Ws,Ts,Ps,B,P0,l0)","sector(N,es,E,Ws,Ts,Ps,B,P0,l0,M)").replace("sector(N,es,E,Ws,Ts,P,B,P0,l)","sector(N,es,E,Ws,Ts,P,B,P0,l,M)")
def extra(nm,bound=397,cache=True):
    f=CACHE/(nm+'x'+str(bound)+'.json');N=level(nm)
    if cache and f.exists(): return json.loads(f.read_text())
    z=gp(EXTRA+f'MAXP={bound};make("{nm}1",{N})\n');f.write_text(json.dumps(z)+'\n');return z
