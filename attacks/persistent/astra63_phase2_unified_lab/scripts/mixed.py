#!/usr/bin/env python3
"""All sign sectors and unrestricted rectangular rows at two short levels."""
import json,math
from census import ROOT,gp
from sector import GP as SECTOR
# Reuse the identical action, but keep *every* simultaneous sign sector.
BASE=SECTOR[:SECTOR.index('run(N)=')].replace('if(d<1,error("sign"));','if(d<1,return([]));').replace('if(matsize(L)[2]>1,L=L*matker((A[p]-a[p])*L));','').replace('if(matsize(L)[2]<1||(A[p]-a[p])*L!=0,error("target"));','').replace('if(matsize(L)[2]!=1,error("multiplicity"));','')
GP=BASE[:BASE.index(' ff=matinverseimage')]+r'''
 DD=denominator(V);H=mathnf(V*DD);R=H^-1*DD*V;
 if(denominator(R)!=1||mathnf(R)!=matid(d),error("hnf"));
 return(vector(d,i,Vec(R[i,])));
}
run(N)={
 my(P=Vec(factor(N)[,1]),B=prod(i=1,#P,P[i]+1)\(6*2^#P),M=msinit(N,2,1),Ws=vector(#P,i,msatkinlehner(M,P[i])),Ts=vector(primepi(B),i,mshecke(M,prime(i))),l=2,P0,es,out=List(),E=ellinit(ellsearch(N)[1][2]));
 while(N%l==0,l=nextprime(l+1));P0=if(l<=B,Ts[primepi(l)],mshecke(M,l));
 for(i=0,2^#P-1,es=vector(#P,j,(-1)^bittest(i,j-1));listput(out,sector(N,es,E,Ws,Ts,P,B,P0,l)));
 print(Vec(out));
}
'''

def matrix(blocks,sector,m):
    name,e,d,q,a,u,steps,h,R=sector
    i0=sum((v<0)<<j for j,v in enumerate(e));A=[];H=[];C=len(blocks)
    if blocks[i0]!=R:raise ValueError('different coordinates')
    for i,block in enumerate(blocks):
        for j,row in enumerate(block):
            A.append([(-1)**((i&t).bit_count())*v for t in range(C) for v in row]);H.append(h[j]*(m//q) if i==i0 else 0)
    return A,H

def solve(blocks,sector,m,cap):
    import numpy as np
    from scipy.optimize import milp,LinearConstraint,Bounds
    A,H=matrix(blocks,sector,m);t=';'.join(','.join(map(str,row)) for row in A)
    # d0 = denominator for H modulo the column span.
    code='A=['+t+'];v='+str(H)+"~;[R,U]=mathnf(A,1);h=R^-1*v;d0=denominator(h);u=U*concat(vector(matsize(A)[2]-#h),Vec(h*d0))~;K=matkerint(A);Z=qflll(K,1);K=K*Z;print([d0,Vec(u),vector(matsize(K)[1],i,Vec(K[i,]))]);\n"
    d,u,K=gp(code);print(sector[0],'divisor',d,'max pre',max(map(abs,u)),flush=True)
    # Remove a nearby lattice point using exact rational coordinates (rounded only for search).
    import sympy as sy
    L=sy.Matrix(K);x=sy.Matrix(u);y=(L.T*L).inv()*L.T*x;x=x-L*sy.Matrix([round(v) for v in y]);u=list(map(int,x));print('max after',max(map(abs,u)))
    k=len(K[0]);V=np.array(K,dtype=float);b=np.asarray(u,dtype=float)
    for h0 in range(d*cap,d*cap+5):
        ret=milp(np.zeros(k),integrality=np.ones(k),bounds=Bounds(-np.inf,np.inf),constraints=LinearConstraint(V,-h0-b,h0-b),options={'time_limit':6})
        if ret.x is not None:
            t=[a+sum(v*int(round(w)) for v,w in zip(r,ret.x)) for a,r in zip(u,K)]
            if max(map(abs,t))<=h0 and all(sum(x*y for x,y in zip(r,t))==d*v for r,v in zip(A,H)):
                print('found',h0,flush=True);return [d,t]
    raise ValueError('no verified lift found')
if __name__=='__main__':
    Q={z[0]:z for n,b,l in json.loads((ROOT/'sectors.json').read_text()) for z in l};answers=[]
    for n,name,m,cap in [(222,'222e',2484,44),(210,'210e',128,3)]:
        B=gp(GP+f'run({n})\n');ans=solve(B,Q[name],m,cap);answers.append([name,m,B,ans])
    (ROOT/'mixed.json').write_text(json.dumps(answers,separators=(',',':'))+'\n')
