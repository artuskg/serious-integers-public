"""Polynomial Brox grid representatives, complete integral progressions and outward balls."""
from math import gcd,prod
from fractions import Fraction as F
import sympy as sy
from flint import arb,acb,ctx
from verify_r3 import ck,load,dump
from pencils_r5 import inputs
from cusp_r5 import scales
GAPS={'2730k':(78125,7168),'3990g':(19,6125),'4290u':(255879,121),'53130bo':(121,48234375),'53130cs':(15625,48384)}
def data(p,j,k):
    t=p**4;C,F0,_,D,_,A,B,_,_=inputs(p,j)
    if k==0:
        return (F0**2,4*C,-t*F0) if j else (1,4*t*C,F0**2)
    T=A+k*B
    U,V=((A-B)**2*(A+8*B),27*A*B**2) if k==2 else ((A-B)*(A+8*B)**2,-27*A**2*B)
    M=(((8 if k==2 else 20)*t*C+1)*(-1) if j==0 else 5*t**2-10*t+4 if k==2 else 11*t**2-16*t+4)
    return U,V,D*(A+8*B)*T*M

def formula():
    p=sy.Symbol('p');res=[]
    for j in range(2):
        C,F0,_,D,_,A,B,_,_=inputs(p,j)
        for k in [2,-4]:
            U,V,u=data(p,j,k);W=sy.expand(U+V)
            L=sy.Poly(u,p);R=sy.Poly(W-u,p);P=sy.Poly(p**4*C*F0*(A+k*B),p)
            f=sy.Poly(U*W,p).sqf_part();g=sy.Poly(V,p).sqf_part()
            ck(W==sy.expand((A+k*B)**3) and R.rem(P).is_zero and L.rem(f).is_zero and R.rem(g).is_zero,'polynomial CRT')
            ck(f.degree()+g.degree()==49 and sy.gcd(f,g).degree()==0,'uniqueness')
            y=F(int(L.LC()),int(sy.Poly(W,p).LC()));ck(y.denominator==1,'limit')
            res.append([j,k,int(y),48-sy.degree(V,p),[int(t) for t in R.exquo(P).all_coeffs()]])
    return [[a,b,c,int(d),e] for a,b,c,d,e in res]

def dn(n):
    v=(n&-n).bit_length()-1;ck(v==0 or v>=4,'dyadic')
    return (1 if v==0 else 4 if v==4 else 8)*prod(int(p) for p in sy.factorint(n>>v))

def grid(U,V,u=None,N=None):
    w=sorted([0,U,U+V]);L=w[1]-w[0];R=w[2]-w[1];H=L+R
    d,e,h=map(dn,[L,R,H]);D=H//h
    ck(gcd(L,R)==1 and h*D==H and d*e*h%4==0,'gaps')
    level=d*e*h//4
    ck(N is None or level==N,'conductor')
    j0=d*(D*pow(d,-1,e)%e)
    if u is None:u=w[0]+h*j0
    q,r=divmod(u-w[0]-h*j0,4*level)
    ck(not r,'polynomial shadow')
    t=arb(L)/H;K=acb(t).elliptic_k().real;Kp=acb(1-t).elliptic_k().real;E=acb(t).elliptic_e().real
    ck((K- arb.pi()/2/arb(1).agm((1-t).sqrt())).contains(0),'AGM')
    w0=arb.pi()/(4*K*Kp);f=1-E/K+w0
    ck(f>w0 and 1-f>w0,'Legendre')
    v=(H*f-u+w[0])/(4*level);a=int((v+arb(1)/2).floor().unique_fmpz())
    j=j0+(a+q)*d*e
    ck(j%d==0 and (D-j)%e==0 and abs(v-a)<arb(1)/2,'lift')
    eps=abs(f-arb(j)/D);A=16*K*Kp/H;de=abs(v-a);exp=eps/w0
    ck(de>0 and (de-H*eps/(4*level)).contains(0) and (exp-level*A*de/arb.pi()).contains(0),'area')
    return [L,R,level,u-w[0],a,j,D,scales(de,15),scales(exp,15),scales(level*A/(4*arb.pi()**2),15)]
def run():
    ctx.prec=512;f=formula();ck([v[2] for v in f]==[-2,-5,-5,-11],'exterior')
    tests={k:grid(*v) for k,v in GAPS.items()}
    rows=[]
    for src,z in zip(load('pencils_r5.json'),load('cubic_r5.json')['rows']):
        p,j=z[:2];ck(src[:2]==[p,j],'start')
        rows.append([p,j,[grid(*data(p,j,k),n) for k,n in zip((0,2,-4),[src[6][0],z[2],z[3]])]])
    return {'scale':10**15,'polys':f,'starts':rows,'gaps':tests}

if __name__=='__main__':
    v=run();dump('r6partial/grid.json',v);print(v['polys']);print(v['gaps'])
    for p,j,R in v['starts']:print(p,j,[(a[4],a[7][0],a[8][0]) for a in R])
