"""The genuine centre, with separated projective and signed logarithms."""
from pathlib import Path
import json
from flint import arb as A, arb_series as S, ctx
from zeta5_r10 import P,ROOT,N,require,digest,endpoints,unpack

Q=1206000000
FILES={'primes.csv':'c55beb3d7dd61b4af87ce0d5490b4a7827f1a1510139c1a92e8a3efae9278c15',
       'cells1206000000.txt':'6e2c9efbd3146e965f8cbc047ec715483d9a1c536de41c7368665b65010b2208',
       'g9-99209450c33dcb.txt':'4a7a3737e36ed1efa60c8495181ee4c7a3c9f71af0d611a319dff2860177df52',
       'qlog10.txt':'736db54ecd46cb2fcad0b7978d6007ae9f4cd73babcd43982da5876cc65d7bbd',
       'qds10.txt':'d3a52476bec892da557b72e2f065e388d8f87d39e955652ca4e5795468369eef'}
def traces(c):
    if abs(c)<=2:return [A(c),A(c)]
    u=(1 if c>0 else -1);w=u*(1 if abs(c)==3 else -1)*A(5).sqrt()
    return [(u+w)/2,(u-w)/2]
def fixed(c,k):
    d={0:2,1:3,2:1,3:5,4:5}[abs(c)]
    return 5 if k%d==0 else {2:1,3:2,5:0}[d]
def channel(cache):
    charts=[cache/name for name in list(FILES)[:4]]
    for t in charts:require(digest(t)==FILES[t.name],t.name)
    x=S([0,1]);J=[S([0]) for _ in range(5)]
    err=A(0);count=0;last=1
    for a,b,c in zip(*(z.read_text().splitlines() for z in charts[1:]),strict=True):
        lo,hi,h,*v=map(int,a.split());l,r,m,n,*g=map(int,b.split())
        L,R,M,U,*f=map(int,c.split())
        require((lo,hi,h,v[0])==(l,r,m,n)==(L,R,M,U) and lo==last+1 and
                16*max(h-lo,hi-h)<=h and len(v)==184 and len(g)==len(f)==46,'bins')
        last=hi;count+=n;Y=((x-2)*A(h).log()).exp();ua=S([0]);ub=S([0])
        for k in range(46):
            J[0]+=Y*v[4*k];J[1]+=Y*g[k];J[4]+=Y*f[k]
            ua+=Y*v[4*k+1];ub+=Y*v[4*k+2]
            Y*=(x-2-k)/(h*(k+1))
        J[2]+=(ua+A(5).sqrt()*ub)/2;J[3]+=(ua-A(5).sqrt()*ub)/2
        err+=A(100)*n/(h*A(h).sqrt())/8**46*8/7
    require(last==Q and count==60741361,'chart extent')
    for i,t in enumerate([1,-4,0,0,3]):J[i]+=t*((x-2)*A(P).log()).exp()
    powers=0
    with charts[0].open('rb') as fp:
        for line in fp:
            p,c=map(int,line.split(b','))
            if p*p>Q:break
            t=traces(c);L=A(p).log()
            a,b=[A(2),A(2)],t[:];k=2
            while p**k<=Q:
                a,b=b,[t[i]*b[i]-a[i] for i in (0,1)]
                T=((x-2)*k*L).exp()/k
                for i,e in enumerate([1,b[0]**5-3*b[0]**3+b[0],*b,fixed(c,k)]):J[i]+=T*e
                powers+=1;k+=1
    require(powers==4011,'power count')
    return [q+S([A(0,err*2**i) for i in range(N+1)]) for q in J],endpoints(err,55)
def signs(w):return ''.join('+' if a>0 else '-' if b<0 else '?' for a,b in w)
def rows(seq):return [endpoints(w,18) for w in seq]
def run(cache,quintic):
    ctx.prec=500;ctx.cap=N+1
    (t,g,a,b,f),err=channel(cache)
    x=S([0,1]);s=2-3*x/2;v=3*x/2
    qlog=S([unpack(v,46) for v in quintic['log_e46']])
    R=s.zeta().log()-t(v);R5=qlog(v)-f(v)
    j=2*R5;h=R/2+3*R5/10;e=R-R5/5
    gamma=((s+1)/2).gamma()
    L=v*A(Q).log()
    shift=L.exp();undo=(-L).exp()
    def major(F,E):
        z=F*shift;w=E*undo
        require(all(w[k]>0 for k in range(N+1)),'translated positive tail')
        return [sum(abs(z[m-k])*w[k] for k in range(m+1)) for m in range(N+1)]
    def cover(F,pairs):
        E=[major(U,V) for U,V in pairs]
        return [F[m]+A(0,sum(w[m] for w in E)) for m in range(N+1)]
    def ch(z):return (z.exp()+(-z).exp())/2
    def sh(z):return (z.exp()-(-z).exp())/2
    J=gamma**10*g(v).exp();A1=gamma**2*a(v).exp();B1=gamma**2*b(v).exp()
    rt=A(5).sqrt();E=rt*e
    D=(A1-B1)**2/5;W=J**2/(1-x)**11
    def square(W,j):
        F=W*(1-D);eg=(2*j).exp();eh=(2*h).exp()
        return cover(F,[(F,eg-1),(W*D,eg*(eh-1)),
                        (W*(A1**2+B1**2)/5,eg*eh*(ch(E)-1)),
                        (W*(A1**2-B1**2)/5,eg*eh*sh(E))])
    T=square(W,j)
    anti=cover(D,[(D,(2*h).exp()-1),
                   ((A1**2+B1**2)/5,(2*h).exp()*(ch(E)-1)),
                   ((A1**2-B1**2)/5,(2*h).exp()*sh(E))])
    w=J/(1-x)**6;r=(A1-B1)/rt;u=(A1+B1)/rt
    G=cover(w,[(w,j.exp()-1)])
    diff=cover(w*r,[(w*r,(j+h).exp()*ch(E/2)-1),(w*u,(j+h).exp()*sh(E/2))])
    def signed(t):
        F=w*(1+t*r)
        return cover(F,[(F,j.exp()-1),(w*r,j.exp()*(h.exp()*ch(E/2)-1)),
                        (w*u,(j+h).exp()*sh(E/2))])
    return dict(scale=10**18,cut=Q,prime_count=60741361,powers=4011,error_e55=err,files=FILES,
                quintic=quintic,centre=rows(T),anti=rows(anti),linear_plus=rows(signed(1)),
                linear_minus=rows(signed(-1)),ten=rows(G),delta=rows(diff))
if __name__=='__main__':
    partial=ROOT/'partial'
    v=run(partial,json.loads((partial/'logzeta5.json').read_text()))
    (ROOT/'centre_r10.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
    for k in ('centre','anti','linear_plus','linear_minus','ten','delta'):print(k,signs(v[k]))
    print(v['centre'][32:39])
