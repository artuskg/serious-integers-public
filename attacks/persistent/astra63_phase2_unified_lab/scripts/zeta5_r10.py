"""Rigorous quintic zeta logarithm at 2-u. See R10 for the contour proof."""
from pathlib import Path
import json,os
from hashlib import sha256
from flint import arb as A, acb as C, arb_mat, acb_mat, arb_series as S, ctx

P,Y,K,N,H,T=41959,20000000,116,48,36,88
ROOT=Path(__file__).resolve().parents[1]
def digest(path):return sha256(path.read_bytes()).hexdigest()
def require(ok,msg):
    if not ok:raise ValueError(msg)
def endpoints(q,n):
    u=q*10**n
    return [int(u.lower().floor().unique_fmpz()),int(u.upper().ceil().unique_fmpz())]
def unpack(v,n):
    a,b=v
    return (A(a+b)+A(0,b-a))/(2*10**n)
def budget():
    # Gamma rotation in the unit strip and at 72. Each kernel <=2.
    pi=A.pi();c=5*pi/6
    def integral(x,b):return x*x/b+2*x/b**2+2/b**3
    # 3 <= Re z <= 5. Truncated zeta sum absolutely <32, each
    # Gamma_R bounded by 16 times its exponential.
    M=2*32*16**5*P**5
    disc=4*M*integral(6,c)/(2*pi)/((2*pi*H).exp()-1)
    high=2*M*(-c*T).exp()*integral(T+6,c)/(2*pi)
    # Taylor in (n-h)/h, |w|=1/2. h^-4 <= 2*n^-4.
    tay=4*M*16*A(8)**(-K)*8/7*integral(6,c-A(2).log())/(2*pi)
    b=5*pi/24
    gamma=A(36).gamma()/(pi*(pi/12).cos())**36
    tail=2*2*32*P**72*gamma**5*integral(73,b)/(2*pi)/Y**70
    err=[disc,high,tay,tail]
    require(sum(err)<A('1e-55'),'contour budget')
    return [endpoints(q,100) for q in err]
def bins(path):
    last=0
    for line in path.read_text().splitlines():
        a,b,h,n,*w=map(int,line.split())
        require(a==last+1 and a<=h<=b and 16*max(h-a,b-h)<=h and len(w)==K,'zeta bins')
        require(0<=n<=b-a+1 and w[0]>=n and (n or not any(w)),'counts')
        last=b
        if n:
            yield A(h).log(),[A(w[j])/h**(4+j) for j in range(K)]
    require(last==Y,'zeta extent')
def evaluate(path,work=None):
    ctx.prec=450;ctx.cap=N+1
    errors=budget()
    cells=list(bins(path))
    logs=[v for v,w in cells]
    matrix=arb_mat([w for v,w in cells]).transpose()
    pi=A.pi();C0=A(P).log()-5*pi.log()/2
    # Block sums only, at precision substantially higher than the contour budget.
    tot=[A(0)]*(N+1);step=144
    for start in range(0,T*H+1,step):
        folder=work and Path(work)
        part=folder and folder/f'z5_{digest(Path(__file__))[:12]}_{digest(path)[:12]}_{start}.json'
        if part and part.exists():
            saved=json.loads(part.read_text())
        else:
            out=[A(0)]*(N+1)
            indices=range(start,min(start+step,T*H+1))
            zz=[C(4,A(i)/H) for i in indices]
            def row(z):
                w=[C(1)]
                for j in range(1,K):w.append(-w[-1]*(z+j-1)/j)
                return w
            vals=acb_mat([row(z) for z in zz])*matrix
            for t,(i,z) in enumerate(zip(indices,zz)):
                ds=sum(vals[t,k]*(-C(0,z.imag)*l).exp() for k,l in enumerate(logs))
                F=ds*z*(z-1)*(z*C0).exp()*(z/2).gamma()**5/(2*pi*H)
                if i:F*=2
                v=1/(z-2);w=1/(z+1);u=F*v;r=F*w
                for j in range(N+1):
                    out[j]+=(u+r).real
                    u*=-v;r*=w
            saved=[endpoints(v,84) for v in out]
            if part:part.write_text(json.dumps(saved)+'\n')
            print('quintic block',start,indices[-1],flush=True)
        require(len(saved)==N+1,'quintic block')
        for j in range(N+1):tot[j]+=unpack(saved[j],84)
    Z=S([y+A(0,'1e-55') for y in tot])
    s=2-S([0,1])
    logseries=(Z/(s*(s-1)*(s*C0).exp()*(s/2).gamma()**5)).log()
    require(all(logseries[j]>0 for j in range(N+1)),'log positivity')
    return dict(digest=digest(path),disc_high_series_tail_e100=errors,
                log_e46=[endpoints(logseries[j],46) for j in range(N+1)])
if __name__=='__main__':
    f=ROOT/'partial/qds10.txt'
    val=evaluate(f,f.parent)
    (ROOT/'partial/logzeta5.json').write_text(json.dumps(val)+'\n')
    print(val['log_e46'][:3])
