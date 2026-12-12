"""The 41959 centre sign. Common log tail factored before taking absolute values."""
from pathlib import Path
import json
from flint import arb as A, arb_series as S, ctx
from verify_r3 import ck
from chart_r9 import ROOT, CUT, chart, paths
from cusp_r5 import traces,scales
N=48
P=41959
def channel(rebuild=False):
    ctx.prec=500;ctx.cap=N+1
    f,y,stamp=chart(rebuild)
    x=S([0,1]);J=[S([0]) for _ in range(4)]
    err=A(0);count=0;last=1
    for a,b in zip(f.read_text().splitlines(),y.read_text().splitlines(),strict=True):
        lo,hi,h,*v=map(int,a.split())
        l,r,m,n,*g=map(int,b.split())
        ck((lo,hi,h,v[0])==(l,r,m,n) and lo==last+1 and 16*max(h-lo,hi-h)<=h
            and len(v)==184 and len(g)==46,'relative bins')
        last=hi;count+=n
        Y=((x-2)*A(h).log()).exp()
        ua=S([0]);ub=S([0])
        for k in range(46):
            J[0]+=Y*v[4*k];J[1]+=Y*g[k]
            ua+=Y*v[4*k+1];ub+=Y*v[4*k+2]
            Y*=(x-2-k)/(h*(k+1))
        J[2]+=(ua+A(5).sqrt()*ub)/2;J[3]+=(ua-A(5).sqrt()*ub)/2
        err+=A(100)*n/(h*A(h).sqrt())/8**46*8/7
    ck(last==CUT and count==stamp[1],'prime count')
    for i,t in enumerate([1,-4,0,0]):J[i]+=t*((x-2)*A(P).log()).exp()
    powers=0
    with paths(CUT)[0].open('rb') as fp:
        for line in fp:
            p,c=map(int,line.split(b','))
            if p*p>CUT:break
            t=traces(c)[1:3];L=A(p).log()
            a,b=[A(2),A(2)],t[:]
            ck((b[0]**5-3*b[0]**3+b[0]-({-2:-10,-1:1,1:-1,2:10}.get(c,0))).contains(0),'chart code')
            k=2
            while p**k<=CUT:
                a,b=b,[t[i]*b[i]-a[i] for i in (0,1)]
                T=((x-2)*k*L).exp()/k
                for i,e in enumerate([1,b[0]**5-3*b[0]**3+b[0],*b]):J[i]+=T*e
                powers+=1;k+=1
    J=[q+S([A(0,err*2**i) for i in range(N+1)]) for q in J]
    return J,stamp,powers,scales(err,55)
def run(rebuild=False):
    (t,g,a,b),stamp,powcount,err=channel(rebuild)
    x=S([0,1]);s=2-3*x/2;v=3*x/2
    tail=s.zeta().log()-t(v)
    gamma=((s+1)/2).gamma()
    shift=(v*A(CUT).log()).exp()
    def major(F,E):
        ck(all(E[i]>0 for i in range(N+1)),'positive tail')
        z=F*shift
        return [sum(abs(z[j-k])*E[k] for k in range(j+1)) for j in range(N+1)]
    def masked(F,d):
        return major(F,((d*tail).exp()-1)*(-v*A(CUT).log()).exp())
    G=gamma**20*(2*g(v)).exp()/(1-x)**11
    A1=gamma**2*a(v).exp();B1=gamma**2*b(v).exp()
    D=(A1-B1)**2/5
    T=G*(1-D)
    def termwise():
        terms=[masked(F,d) for F,d in [(G,20),(G*A1**2/5,24),(G*B1**2/5,24),
                                        (2*G*A1*B1/5,24)]]
        return [sum(w[k] for w in terms) for k in range(N+1)]
    # Keep the common logarithm of G attached to its whole signed factor.
    raw=termwise();common=masked(T,20)
    H=(2*tail).exp()-1
    E=(20*tail).exp()
    lin=E*H*(-v*A(CUT).log()).exp()
    quad=lin*H
    other=[major(2*G*(A1-B1)*U/5,lin) for U in (A1,B1)]
    other.extend(major(G*V/5,quad) for V in (A1**2,2*A1*B1,B1**2))
    joint=[common[k]+sum(w[k] for w in other) for k in range(N+1)]
    D0=masked(A1**2/5,4);D1=masked(B1**2/5,4);D2=masked(2*A1*B1/5,4)
    def rows(T,errors):
        return [scales(T[k]+A(0,errors[k])) for k in range(N+1)]
    return dict(stamp=stamp,cut=CUT,powers=powcount,err55=err,scale=10**18,
                centre=rows(T,[raw[i] if raw[i].upper()<joint[i].upper() else joint[i] for i in range(N+1)]),
                alternative=rows(T,raw),common=rows(T,joint),
                anti=rows(D,[D0[i]+D1[i]+D2[i] for i in range(N+1)]))
def signs(w):return ''.join('+' if a>0 else '-' if b<0 else '?' for a,b in w)
if __name__=='__main__':
    v=run()
    (ROOT/'centre_r9.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
    print(v['stamp'],v['powers'],v['err55'])
    for k in ('centre','common','alternative','anti'):print(k,signs(v[k]))
    print(v['centre'][19:31])
