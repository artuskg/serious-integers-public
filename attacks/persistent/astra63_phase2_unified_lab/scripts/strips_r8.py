"""A logarithmic, period-free enclosure of the two nearest translation strips."""
from pathlib import Path
from math import gcd,prod,comb
from fractions import Fraction as F
from hashlib import sha256
import json
from flint import arb as A,ctx
import sympy as sp
from grid_r6 import data,inputs
import brox_r7 as r7

ROOT=Path(__file__).resolve().parents[1]
INPUT=r7.HERE/'brox_r7.json'
S=10**18
def ok(t,s):
    if not t:raise ValueError(s)
def bounds(x):
    return [int((x*S).lower().floor().unique_fmpz()),int((x*S).upper().ceil().unique_fmpz())]
def floor(x):return int(x.floor().unique_fmpz())
def strip(p,j,k,N,D):
    U,V,h=data(p,j,k)
    a,b,c=sorted((0,U,U+V))
    lam=A(b-a)/(c-a)
    flip=lam>A(1)/2
    t=1-lam if flip else lam
    ok(0<t and t<=A(1)/2,'small gap')
    L=(16/t).log()
    K=A(0);E=A(0);T=A(0);H=A(0)
    # K and E are normalized by pi/2, T is 2 K(1-t).
    for i in range(96):
        if i:H+=A(1)/(2*i-1)-A(1)/(2*i)
        z=A(comb(2*i,i)**2)*t**i/16**i
        K+=z;E+=z/(1-2*i);T+=z*(L-4*H)
        tail=t**(i+1)/(1-t)
        lo=1-E/K+1/((K+tail)*(T+L*tail))
        hi=1-(E-tail)/(K+tail)+1/(K*T)
        if flip:lo,hi=1-hi,1-lo
        x,y=[((c-a)*f+a-h)/(4*N) for f in (lo,hi)]
        if not (x<y):continue
        m=floor(x+A(1)/2)
        if y<m+A(1)/2:
            return [m,i,bounds(x-m)[0],bounds(y-m)[1]]
    raise ValueError('unresolved strip')
def classify(p,j,Z,Y):
    J8=prod(Z[:2]);J=prod(Z[:4]);r,s=Z[-2:]
    ok(gcd(r,2*s)==1 and gcd(p,J*r*s)==1,'coprime')
    q,t=[strip(p,j,k,w[0],v) for k,v,w in zip((2,-4),(r,s),Y[1:])]
    m=q[0];l=t[0]
    ok([m,l]==[w[1] for w in Y[1:]],'independent periods')
    n=(2*m+r)//(2*r)
    ok(n==floor((A(m)+A(q[2])/S)/r+A(1)/2)==floor((A(m)+A(q[3])/S)/r+A(1)/2),'phase')
    code=(m!=r*n)+2*(l!=2*s*n)
    h=r*l-2*s*m
    ok((h==0)==(code==0),'lattice')
    B=2*p*m+3*J*r;C=p*l+3*J*s
    rec=[]
    if B*C:
        a=F(J*p*h,2**j*B*C)
        ok(a==F(J,2**j)*(F(r,B)-F(s,C)),'reciprocals')
        ok(h%gcd(B,C)==0 if p>3 else True,'common factor')
        ok(not h or p==3 or a.numerator%p==0,'p retained')
        rec=[B,C,a.numerator,a.denominator]
    c0=A(1)/(2<<j)
    yy=[A(w[4][0]+w[4][1])/(2*S)+A(0,1)/S for w in Y[1:]]
    diff=c0*(1/(yy[0]+A(3)/2)-2/(yy[1]+3))-(A(27)/16).log()
    E=bounds(diff)
    ok(prod(Z)>=J>=J8,'repeat')
    return [p,j,J8,J,r,s,n,q,t,code,h,rec,E]
def poly():
    p=sp.Symbol('p')
    out=[]
    for j in (0,1):
        c,f,_,d,_,a,b,_,_=inputs(p,j)
        v=sp.Poly(c*f*d*(a+8*b)*(a+2*b)*(a-4*b),p)
        out.append([int(v.degree()),int(v.sqf_part().degree())])
    v=sp.Poly(p**32-256,p)
    out.append([int(v.degree()),int(v.sqf_part().degree())])
    return out
def run():
    ctx.prec=512
    raw=json.loads(INPUT.read_text())
    rows=[classify(w[0],w[1],w[3],w[4]) for w in raw['rows']]
    for w,o in zip(rows,raw['rows']):ok(w[10]==o[5],'determinant')
    table=[[sum(x[1]==j and x[9]==k for x in rows) for k in range(4)] for j in range(2)]
    return dict(input_sha=sha256(INPUT.read_bytes()).hexdigest(),scale=S,rows=rows,codes=table,
                degrees=poly(),depth=max(y[1] for x in rows for y in x[7:9]))
if __name__=='__main__':
    v=run()
    (ROOT/'strips_r8.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
    print(v['codes'],v['degrees'],v['depth'])
    print('extra terms',[(x[:2],x[7:9]) for x in v['rows'] if max(x[7][1],x[8][1])])
    print('singular',[(x[:2],x[11]) for x in v['rows'] if not x[11]])
    print('nonzero',[(x[0],x[1],x[10],x[11][2:]) for x in v['rows'] if x[10]])
    print('examples',v['rows'][-2:])
