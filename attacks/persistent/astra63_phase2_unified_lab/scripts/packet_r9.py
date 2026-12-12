"""Confluent Mellin columns, simultaneous real jets on all 41 odd twists, two helper norms."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial,gcd
import json
import sympy as sy
from flint import arb as A,acb as C,arb_mat,ctx
from verify_r3 import ck
from chart_r9 import CUT,paths
ROOT=Path(__file__).resolve().parents[1]
P=41959;Q=83;R=41
def floor(z):return int(z.floor().unique_fmpz())
def fraction(x):return A(x.numerator)/x.denominator
def test_mellin(b):
    # Trapezoidal rule on Re z=2, width one, mesh 1/48. See report for errors.
    ctx.prec=460
    L=P**(b-2)*Q**b;deg=2*b
    ns=[((L*(7+i)//7)//Q)*Q+1 for i in range(1,7)]
    ck(all(L<n<2*L and n%Q==1 for n in ns),'residue')
    log=[(A(n)/L).log() for n in ns]
    J=[[A(0) for i in ns] for _ in range(6)]
    step=48;T=64
    for m in range(step*T+1):
        z=C(2,A(m)/step)
        base=((z/2).gamma()*(-A.pi().log()*z/2).exp())**deg*(1 if m==0 else 2)
        y=[base*(-u*z).exp() for u in log]
        for k in range(6):
            d=(z-A(4 if k<3 else 1)/5)**(1+k%3)
            r=factorial(k%3)/d
            for i,t in enumerate(y):J[k][i]+=(t*r).real
    err=A('1e-85')
    ck(10**13*((-2*A.pi()*step).exp()+(-10*A.pi()*T/8).exp())<err,'quadrature')
    H=arb_mat([[x/(2*A.pi()*step)+A(0,err) for x in w] for w in J])
    det=H.det()
    ck(abs(det)>0,'confluent kernel')
    E=arb_mat([[int(i==b-4)] for i in range(6)])
    coeff=H.solve(E);res=H*coeff-E
    ck(all(res[i,0].contains(0) and abs(res[i,0])<A('1e-30') for i in range(6)),'jet solve')
    return [deg,L,ns,1 if det>0 else -1,floor(abs(det).log()/A(10).log()),
            [floor(coeff[i,0]*10**10) for i in range(6)]]
def rational():
    grids=[]
    for b in (5,6):
        for rho in (sy.Rational(4,5),sy.Rational(1441,2000)+sy.I/3):
            z=list(dict.fromkeys([rho,1-rho,sy.conjugate(rho),1-sy.conjugate(rho)]))
            v=sy.Matrix([[factorial(i)/(k-r)**(i+1) for r in z for i in range(3)]
                for k in range(b,b+3*len(z))])
            m=1000003
            # Evaluate rank in the prime field or its quadratic extension via pairs.
            def conv(x):
                u,t=sy.together(x).as_real_imag()
                return [int(y.p)*pow(int(y.q),-1,m)%m for y in (u,t)]
            w=sy.Matrix(v.rows*2,v.cols*2,lambda i,j:
                conv(v[i//2,j//2])[int((i+j)%2)]*(-1 if i%2==0 and j%2 else 1))
            det=int(w.det(method='domain-ge')%m)
            ck(det!=0,'Cauchy')
            grids.append([b,v.rows,m,det])
    return grids
def alias():
    ctx.prec=260
    idx={pow(2,i,Q):i for i in range(Q-1)}
    L=8300
    pop=[[n for n in range(L,2*L) if n%Q and idx[n%Q]%R==j] for j in range(R)]
    ck(set(map(len,pop))=={200},'packet')
    x=[(A(n)/L).log() for n in pop[0]]
    a=len(x);b=sum(x);d=sum(y*y for y in x)
    ev=[(a+d+sgn*((a-d)**2+4*b*b).sqrt())*R/2 for sgn in (-1,1)]
    ck(min(ev)>0,'derivative')
    return [L,R,a,R*a,[floor(y*10**9) for y in ev]]
def norm():
    ctx.prec=300
    with paths(CUT)[0].open('rb') as f:codes=dict(tuple(map(int,next(f).split(b','))) for _ in range(20))
    ck([codes[p] for p in (7,17,23)]==[3,0,0],'traces')
    idx={pow(2,i,Q):i for i in range(Q-1)}
    # Synthetic, unequal pole depths. Actual primes, no asserted twisted poles.
    depth=[int(j%5!=0)*(1+j%3) for j in range(R)]
    g=[k+(j%2) for j,k in enumerate(depth)]
    other=[k+int(j%4==0) for j,k in enumerate(depth)]
    companion=[x+y for x,y in zip(g,other)]
    ck(all(v>=2*k for v,k in zip(companion,depth)),'cone')
    z=(2*C(0,1)*A.pi()/R).exp()
    a=[C(j+1,2-j) if k else C(0) for j,k in enumerate(depth)]
    x=[sum(a[j]*z**(j*t) for j in range(R)) for t in range(R)]
    E=sum(abs(y)**2 for y in x)/R
    ck(abs(E-sum(abs(y)**2 for y in a))<A('1e-60'),'Parseval')
    out=[]
    for l in (17,23):
        h=idx[l]%R;psi=(-1)**idx[l]
        B=((C(A(3)/5,A(2)/7))*A(l).log()).exp()
        Y=[-psi*(x[(t+h)%R]+B*x[(t-h)%R]) for t in range(R)]
        EY=sum(abs(y)**2 for y in Y)/R
        t=sum(y*u.conjugate() for y,u in zip(Y,x))/(-R*psi)
        c=(t-B*t.conjugate())/(1-abs(B)**2)
        calc=sum(abs(u)**2*z**(j*h) for j,u in enumerate(a))
        ck(h and abs(c-calc)<A('1e-60'),'autocorrelation')
        ck((abs(B)-1)**2*E<EY<(abs(B)+1)**2*E,'norm')
        D=[-psi*(z**(h*j)+B*z**(-h*j)) for j in range(R)]
        low=min(abs(D[i]-D[j]) for i in range(R) for j in range(i))
        ck(low>0,'separation')
        ck(all(abs(sum(Y[t]*z**(-t*j) for t in range(R))/R-D[j]*a[j])<A('1e-60')
               for j in range(R)),'transform')
        out.append([l,h,psi,floor(10**8*EY/E),floor(10**8*low),floor(10**8*c.real),floor(10**8*c.imag)])
    # Verify the prime-power collapse at a trace-zero helper in a Laurent ring.
    b,s=sy.symbols('b s');l=17;prev=1
    pows=[]
    for m in range(1,11):
        v=(-1)**(m//2)*b**m if m%2==0 else (-1)**((m+1)//2)*b**(m-1)*s
        u=v-b**2*prev/(l*s)
        goal=(-b*b)**(m//2)*(-s-b*b/(l*s) if m%2 else sy.Rational(l-1,l))
        ck(sy.cancel(u-goal)==0,'power collapse');prev=v
        pows.append([m,m%2,(-1)**(m//2)])
    return dict(depth=depth,g=g,partner=other,companion=companion,
                rank=[sum(bool(k) for k in depth),sum(depth)],helpers=out,powers=pows)
def prices():
    vals=[]
    for beta,a in [(F(4,5),F(1)),(F(1441,2000),F(67701,100000)),
                   (F(8322975,10000000),F(67702489,10**8)),(F(81,100),F(677,1000))]:
        d=1-beta
        vals.append([str(x) for x in (beta,a,1+a-max(F(1,2)+3*d,6*d),
                                  10*d-1-a,12*d-1-a,5*d-(1+a)/2,6*d-(1+a)/2)])
    return vals
def mesh():
    # Nodes 1,1/4,1/16, each with full gamma multiplicity.
    from math import comb
    rows=[]
    for j in (10,12):
        r=3*j
        nodes=[F(1,4**m) for m in range(3) for _ in range(j)]
        for extra in (0,1):
            k=F(8*r+extra,2)
            def jet(z,h):
                c=F(1)
                for i in range(h):c*=((k-i)/(i+1))
                q={F(1):1,F(1,4):2,F(1,16):4}[z]
                return c*z**(4*r-h)/(q if extra else 1)
            d=[jet(z,0) for z in nodes];a=[]
            for m in range(r):
                a.append(d[0])
                if m<r-1:
                    d=[(v-u)/(y-x) if x!=y else jet(x,m+1)
                       for u,v,x,y in zip(d,d[1:],nodes,nodes[m+1:])]
            poly=[a[-1]]
            for p,z in zip(a[-2::-1],nodes[-2::-1]):
                poly=[x-z*y for x,y in zip([p]+poly,poly+[0])]
            for z in set(nodes):
                for i in range(j):
                    ck(sum(comb(t,i)*poly[t]*z**(t-i) for t in range(i,r))==jet(z,i),'Hermite')
            norm=sum(map(abs,poly))
            ck(1<=norm<=3**(4*r+1),'extrapolation')
            rows.append([j,r,str(k),norm.numerator,norm.denominator])
    return rows
def run():
    return dict(kernels=[test_mellin(i) for i in (5,6)],mellin=rational(),
                alias=alias(),norm=norm(),prices=prices(),mesh=mesh())
if __name__=='__main__':
    v=run();print(v)
    (ROOT/'packet_r9.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
