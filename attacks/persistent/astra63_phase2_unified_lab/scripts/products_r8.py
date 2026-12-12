"""41959. The entire anti-invariant product, its signed centre test and joint fits."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from functools import lru_cache
import json
from flint import arb as A,arb_series as S,ctx
from ray_r4 import CACHE,ALL,ledger
from cusp_r5 import scales,traces
from verify_r3 import sha,ck
from window_r7 import minimax,times,inverse

ROOT=Path(__file__).resolve().parents[1]
P=41959
N=18
M=2_000_000
def lower_charges():
    w=F(406,1000)**2
    def credit(d,t):
        return d - 1/(4*(4-t)) - F(9,400)/(81-t)
    # Each P_a <= a/(2(a^2-y^2)) by AM-GM.
    axis=credit(F(3,2)/(F(9,4)+w),w)
    pair=credit(1/(F(9,4)+w),w+F(5,4))+credit(2/(4+w+F(5,4)),w+F(5,4))
    center=F(2,3)-F(3,2)/(F(9,4)+4)/4-F(3,2)/(F(9,4)+81)/200
    ck(axis>F(55,100) and pair>F(55,100) and center>F(6,10),'charges')
    ck(35*55>1910 and 34*55+60>1910,'locations')
    return list(map(str,[axis,pair,center]))
def rational_fits():
    z=[F(3,2),F(-3,2)]
    f=times(z,z);f[0]+=F(2,25)
    one=[F(1)]
    def solve(series,n):
        J=times(z,z)
        A0=[];B=[]
        for seq in series:
            a=times(z,seq+[F(0)]*(n+33-len(seq)))
            A0+=times(J,a)[n:n+33]
            B+=a[n:n+33]
        return list(map(str,minimax(A0,B)))
    fits=[]
    for n in (9,34,91):
        out=[]
        for a,b in ((z,z),(inverse(z,n+32),z),(times(z,inverse(f,n+32)),times(z,f)),
                    (one,inverse(times(z,f),n+32))):
            d=[(a[t] if t<len(a) else 0)-(b[t] if t<len(b) else 0) for t in range(n+33)]
            w=[times(a,b)[:n+33],[u/5 for u in times(d,d)[:n+33]]]
            base=solve(w[:1],n)
            both=solve(w,n)
            ck(base[-1]=='0' and solve([[F(0)]*(n-3)+c[n-3:] for c in w],n)==both,'common filter')
            out.append([base,both])
        ck(out[0][1][-1]=='0' and all(F(t[1][-1])>0 for t in out[1:]),'hidden poles')
        fits.append([n,out])
    return fits
def orders():
    rows=[]
    for g in (1,3,5):
        for a in range(-g,8,2):
            for b in range(-g,8,2):
                if 1+a+b<0:continue
                u,v=g+a,g+b
                k=min(g,u,v)
                # G=t^g, U=t^u, V=2*t^v. Compare exact coefficients of
                # (G^2 - (U-V)^2/5)/(1-v)^11 at two indices.
                def term(j,e):return comb(j+10-e,10-e) if e<=10 else 0
                def val(j):return 5*term(j,2*g)-term(j,2*u)+4*term(j,u+v)-4*term(j,2*v)
                sign=-1 if min(a,b)<0 else 1
                ck(all(sign*val(n)>0 for n in (100,500)),'fixtures')
                rows.append([g,a,b,1+a+b,u,v,10-2*k,sign,val(100),val(500)])
    return rows
@lru_cache(None)
def tr(c,k):
    def power(x):
        u,v=A(2),x
        for _ in range(1,k):u,v=v,x*v-u
        return v
    x,y=map(power,traces(c)[1:3])
    g=x**5-3*x**3+x
    t=int(g.unique_fmpz())
    ck((y**5-3*y**3+y-t).contains(0),'invariant')
    return [t,x,y,1]
def jets():
    ctx.prec=320;ctx.cap=N+1;tr.cache_clear()
    f=CACHE/'primes.csv'
    if not f.exists():f=ledger()
    ck(sha(f)==ALL,'ledger')
    L=[[A(0) for i in range(N+1)] for j in range(4)]
    count=0
    def add(p,k,weights):
        nonlocal count
        count+=1
        h=A(p).log()*k;u=A(1)/(k*p**(2*k))
        for i in range(N+1):
            for t,b in enumerate(weights):
                if b:L[t][i]+=b*u
            u*=h/(i+1)
    with f.open('rb') as fi:
        for raw in fi:
            p,c=map(int,raw.split(b','))
            if p>M:break
            k=1
            while p**k<=M:
                add(p,k,tr(c,k));k+=1
    add(P,1,[-4,0,0,1])
    ck(count==149235,'powers')
    x=S([0,1]);v=3*x/2
    g,a,b,l=map(S,L)
    tail=((2-x).zeta().log()-l)(v)
    ck(all(tail[i]>0 for i in range(N+1)),'positive majorant')
    def channel(degree,h):
        U=(((3-x)/2).gamma()**degree*h.exp())
        y=U(v);t=U(-3*x/(1-x))
        err=(degree*tail).exp()-1
        co=[]
        for j in range(N+1):
            if j:
                w=sum((-1)**i*comb(j-1,i-1)*t[i] for i in range(1,j+1))/2**j
                ck((w-y[j]).contains(0),'signed binomial')
            e=sum(abs(y[j-i])*err[i] for i in range(j+1))
            co.append(y[j]+A(0,e))
        return S(co)
    G=channel(10,g);U=channel(12,g+a);V=channel(12,g+b)
    A0=channel(2,a);B0=channel(2,b)
    J=(U-V)**2/5;d=(A0-B0)**2/5
    p=A0*B0
    ck(all((J-G**2*d)[j].contains(0) for j in range(N+1)),'entire companion')
    T=(G**2-J)/(1-x)**11
    return {n:[scales(z[i]) for i in range(N+1)] for n,z in zip(('pair','difference','entire','centre'),(p,d,J,T))}
def run():
    return dict(charges=lower_charges(),fits=rational_fits(),orders=orders(),
                prime_sha=ALL,cut=M,scale=10**18,jets=jets())
if __name__=='__main__':
    o=run()
    (ROOT/'products_r8.json').write_text(json.dumps(o,separators=(',',':'))+'\n')
    print(o['charges'],len(o['orders']))
    for k,s in o['jets'].items():
        print(k,''.join('+' if l>0 else '-' if h<0 else '?' for l,h in s),s[0],s[-1])
    print([[w[0],[t[1][-1][:20] for t in w[1]]] for w in o['fits']])
