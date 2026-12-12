#!/usr/bin/env python3
"""Round 4 standalone logic for widened sign cores; imports frozen raw-symbol operations."""
from verify_r3 import ROOT,MOD,ck,gp,logs,Z,sha,load
from pathlib import Path
from math import isqrt,prod
from sympy import factorint
import json,sys

TARGETS={'2730k':[2730,2,430080,[78125,7168]],'3990g':[3990,4,26880,[19,6125]],'4290u':[4290,21,1161216,[255879,121]]}
# K is the terminal prefix lattice; G records the ladder in actual insertion order.
STATS=r'''
bridge(V,B,d)= {
 my(n=matsize(V)[2],P=vecextract(V,Str("1..",B)),G=(P*P~)^-1,K=matkerint(P),m=B-d,v,r,h,w=vector(B),a=vector(B),T=0,peak=0,j=0,U=0,D=vector(m),A,det0=matdet(P*P~),det1,rat=1);
 K=K*qflll(K,1);if(P*K!=0||matsize(K)[2]!=m||matrank(K)!=m,error("kernel"));
 if(matdet(K~*K)*matdet(mathnf(P))^2!=det0,error("saturation"));
 for(i=1,m,v=K[,i];for(k=1,i-1,v-=K[,k]*(K[,k]~*v)/D[k]);
   for(k=1,i-1,if(K[,k]~*v,error("orthogonal")));K[,i]=v;D[i]=v~*v;
   for(k=1,B,w[k]+=v[k]^2;a[k]+=v[k]^2/D[i]));
 for(i=1,B,if(a[i]+P[,i]~*G*P[,i]!=1,error("prefix projector")));
 for(i=B+1,n,v=V[,i];A=G*v;r=1+v~*A;if(r<1,error("leverage"));rat*=r;
   if(r>T,T=r;j=i);G-=A*A~/r);
 det1=matdet(V*V~);if(det0*rat!=det1||G*V*V~!=matid(d),error("updating"));
 peak=max(T,vecmax(vector(B,k,w[k]+T*(1-a[k]))));
 return([d,B,n,j,ceil(10^5*T),ceil(10^5*vecmax(w)),ceil(10^5*vecmax(D)),ceil(10^5*peak),det0/matdet(mathnf(P))^2,det1/matdet(mathnf(P))^2]);
}
'''
# verify a compact and a widened alphabet by the same raw operators, evaluating
# expensive full products on the new ladder also. No reuse of pursuit's columns.
def gpcode(nm):
    z=MOD[:MOD.index('shortcore(V')]+STATS+'\n'+MOD[MOD.index('part(M,P,W'):]
    z=z.replace('if(runCore,dat=shortcore(cc,B,d))','if(runCore,dat=bridge(cc,B,d))')
    z=z.replace('concat(Str(N),if(N==2310,"o2",if(N==2730,"k2",if(N==3570,"m2","e2"))))','"'+nm+'2"')
    return z

def scaffold(b,cap,base,stride=40):
    # Add evenly spaced smooth labels in dyadic shells, always keeping all of base.
    ps=[i for i in range(2,b+1) if all(i%q for q in range(2,isqrt(i)+1))]
    v={1}
    for p in ps:
        for i in list(v):
            while i*p<=cap:i*=p;v.add(i)
    u=set(base);ck(u<=v,'smooth')
    x=b
    while x<max(base):
        vv=sorted(i for i in v if x<i<=2*x and i not in base and i<=max(base));k=min(stride,len(vv))
        u.update(vv[(2*j+1)*len(vv)//(2*k)] for j in range(k));x*=2
    return sorted(u)

def args(nm,r):
    n,sg,m,ab=TARGETS[nm];ff=factorint(n);ck(all(e==1 for e in ff.values()),'squarefree')
    T=2**len(ff);b=prod(int(p)+1 for p in ff)//(6*T);M=isqrt(n**3-1)+1;s=isqrt(isqrt(n**5-1))+1
    ck(len(r)>0 and all(type(i)==type(v)==int and abs(v)==1 and 1<=i<=M for i,v in r),'height')
    ck(r==sorted(r) and len(dict(r))==len(r),'index')
    base=set(range(1,b+1))|set(dict(r));l=scaffold(b,M,base);a=[dict(r).get(i,0) for i in l]
    ck(m%T==0 and T*len(l)<=s,'support')
    return [n,nm+'1',sg,ab,l,a,[0]*len(l),m//T,0],[b,len(base),len(l),len(r)*T,max(l),s,M]

def result(nm,r):
    ar,meta=args(nm,r);inp=gpcode(nm)+'run('+','.join(json.dumps(x) for x in ar)+')\n'
    w,B,(d,t,rec),other=gp(inp)
    ck(w==TARGETS[nm][2] and B==meta[0] and rec[:3]==[d,B,len(ar[4])] and not other,'action')
    d,B,n,j,tail,row,maxd,e,h0,h1=rec;ck(h1>=h0 and e>=max(tail,row) and row<=maxd and 0<j<=n,'energy')
    rad=1+isqrt(e*logs(2*n)[1]*100000//(2*Z))
    return {'meta':meta,'target':TARGETS[nm],'row':r,'cyclic':t,'ladder':rec,'peak_label':ar[4][j-1],'radius_e5':rad}

if __name__=='__main__':
    for nm in sys.argv[1:] or TARGETS:
        r=[[i,c] for i,j,c in load('selectors_r3.json')[nm]['row']] if nm=='2730k' else load('r4partial/'+nm+'s0.json')
        v=result(nm,r);out=ROOT/'r4partial'/(nm+'-raw.json');out.write_text(json.dumps(v)+'\n');print(nm,v['meta'],v['ladder'][:8],v['peak_label'],v['radius_e5'],flush=True)
