"""Finite stress tests for the specialization, tensor and pole arguments."""
from fractions import Fraction as F
from itertools import product
from math import prod,gcd,comb,isqrt
from flint import arb as A,ctx
from verify_r3 import ck,load,dump,gp,ROOT
from contacts_r5 import REC
from cusp_r5 import scales
import sympy as s
def fr(x):return [x.numerator,x.denominator]
def constants():
    M=21250320;d=1430241;b=112*12657+7*1680
    ck(d-b==897 and M==16*d-8*(16*12657+1680),'residual size')
    K=8*M;extra=F(7*M,K)+F(7,8*K)
    low=(b+extra)/(16*d);base=F(11434759,183070848)
    ck(low-base==F(7,1024*d*M) and base<low<F(1,16)<F(9,128),'increase')
    ck(16*d*K>7*K+7 and M*K>2*(K-1),'simple')
    alpha=F(5,1147);ck(18*alpha/(1+alpha)==F(5,64),'threshold')
    tau=[F(3,4)+F(13-8*j,64) for j in range(2)]
    ck(F(3,4)*F(1,3)==F(1,4) and tau==[F(61,64),F(53,64)],'large prime gate')
    ctx.prec=200
    I=A('.01005')+A('.005')*A('21.535')+A(14)/13*(A(472)/420).log()+8*(A('2.4')/A('2.325')).log()
    ck(I<A('.4975'),'population')
    ck(1-F(1,10)*(1+F(27,40))==F(333,400)<F(5,6),'escape')
    return {'degree':[M,d,b,K],'paid':fr(extra),'lower':fr(low),'improvement':fr(low-base),'a48':[fr(t/(12-t)) for t in tau],'I_e18':scales(I),'beta':[333,400]}

def hermite():
    # A complete small model of the proof, also with a new simple prime.
    x=s.Symbol('x');f=x**4+1
    g=s.expand(x*sum(s.rf(s.Rational(1,4),j)/s.factorial(j)*f**j for j in range(8)))
    T=g+3*f**8;H=s.Poly(T**4+1,x);Q=s.Poly(f**8,x)
    ck(s.rem(g-x,f,x)==0 and H.rem(Q).is_zero and s.degree(T,x)==32 and T.subs(x,0)==3,'Hermite')
    W=H.exquo(Q);ck(W.degree()==96 and W.gcd(W.diff()).degree()==0,'simplicity')
    DD,B=s.Poly(T,x).clear_denoms(convert=True)
    D=int(DD);coeff=list(map(int,B.all_coeffs()))
    def h(t,m):
        w=0
        for i in coeff:w=(w*t+i)%m
        return (pow(w*pow(D,-1,m),4,m)+1)%m
    for l in s.primerange(3,1000):
        choices=[i for i in range(l) if (i**4+1)%l and h(i,l)==0 and (h(i+l,l*l)-h(i,l*l))%(l*l)]
        if choices:break
    t=choices[0];digits=[t]
    for k in range(1,8):
        z=[i for i in range(l) if not h(t+i*l**k,l**(k+1))]
        ck(len(z)==1,'unique digit');digits+=z;t+=z[0]*l**k
    for i in range(1,4*D+1):
        n=t+i*l**8
        if n%(2*D)==0 and h(n,l**9):break
    else:raise ValueError('last digit')
    r=int(T.subs(x,n));ck(r%2==1 and not (r**4+1)%((n**4+1)**8*l**8) and (r**4+1)%l**9,'valuation')
    return [D,coeff,l,digits,n,r]

def large_fixture():
    # Evaluate the actual degree-21,250,320 simple cofactor by its composition.
    src=REC[:REC.index(' if(!isprime(p)')]+r'''
 my(z0,v0,qq,rr,gg,TT,pp,dd,s0,TTp,jj,rows=List());
 forprime(pr=17,3000,
  if(pr%16!=1||D%pr==0,next);
  TT=T*Mod(1,pr);rr=R*Mod(1,pr);gg=g*Mod(1,pr);qq=q*Mod(1,pr);TTp=deriv(TT);
  for(jj=1,pr-1,z0=Mod(jj,pr);v0=subst(TT,t,z0);s0=subst(rr,t,v0);
    if(subst(qq,t,s0)!=0||subst(qq,t,v0)==0||subst(gg,t,z0)==0||subst(TTp,t,z0)==0,next);
    pp=pr;dd=lift(s0^15*subst(deriv(rr),t,v0)*subst(TTp,t,z0));
    for(j=1,7,pp*=pr;z0=Mod(jj,pp);v0=subst(T,t,z0);s0=subst(R,t,v0);jj=lift(z0-subst(q,t,s0)/dd));
    pp*=pr;z0=Mod(jj,pp);v0=subst(T,t,z0);s0=subst(R,t,v0);
    if(subst(q,t,s0)==0,z0+=pr^8;jj=lift(z0);s0=subst(R,t,subst(T,t,z0)));
    if(valuation(lift(subst(q,t,s0)),pr)!=8,error("lift"));
    listput(rows,[pr,jj,dd,lift(s0),lift(subst(q,t,s0))/pr^8]);break);
  if(#rows>=2,break));
 return(Vec(rows));}
print(run())
'''
    z=gp(src);ck(len(z)==2 and all(t[0]%16==1 and t[-1] for t in z),'actual lifts')
    return z

def descent():
    # Finite model, integer counts. Cancelling the sum and a vector of two row counts.
    a=[1,2,4,7,8,11,13,14,17,19];z=10**10
    v=[[1,(z+t)//3,z+t-1-(z+t)//3] for t in a]
    opts={}
    for b in product(range(2),repeat=len(a)):
        w=tuple(sum(i*j for i,j in zip(b,col)) for col in zip(*v))
        if w in opts:
            c=[i-j for i,j in zip(b,opts[w])];break
        opts[w]=b
    k=next(k for k in range(len(a)) if sum(i*j**k for i,j in zip(c,a)))
    ck(1<=k<len(a) and all(sum(i*j for i,j in zip(c,col))==0 for col in zip(*v)),'relation')
    # For nonzero and zero traces the first nonconstant derivative survives.
    ctx.prec=300
    for tr in [0,1,-2]:
        x=A(7)/8
        y=sum(i*(tr*A(z+t)**x-1-A(z+t)**(2*x-1)) for i,t in zip(c,a))
        ck(not y.contains(0),'first surviving moment')
    for h in range(1,33):
        m=3*h+2
        ck(m>3*h+1 and 2*m>3*h+1,'pigeonhole')
    # Synthetic repeated poles with tied moduli, exact later-window Hankel data.
    from sympy import Matrix
    tab=[]
    for n in (5,13,32):
        H=n//2
        def u(k):return (k+1)*2**k+(-2)**k+1
        def a0(k):return sum((-2)**i*comb(H,i)*u(k+i) for i in range(H+1))
        Z=Matrix(5,5,lambda i,j:a0(n+int(i+j)))
        ck(Z.rank()==4 and Z[:4,:4].det()!=0,'rank four')
        tab.append([n,H,int(Z[:4,:4].det())])
    return [a,c,k,tab]

def tensor():
    # A non-product integral lift without paying the product of single-axis heights.
    X=s.Matrix([[1,0,0],[0,2,5]]);b=s.Matrix([1,1]);v=s.Matrix([1,-2,1])
    ck(X*v==b and all(X*s.Matrix(y)!=b for y in product(range(-1,2),repeat=3)),'one axis')
    A0=s.kronecker_product(X,X,X,s.ones(1,8));u=s.kronecker_product(v,v,v)
    w=s.Matrix([int(i<int(abs(t)))*s.sign(t) for t in u for i in range(8)])
    ck(max(abs(t) for t in w)==1 and A0*w==s.ones(8,1),'product lift')
    # Kernel generated over the reals by line relations, including duplicate-last axis.
    K=s.Matrix([0,5,-2]);L=s.eye(8)[:,:7]-s.Matrix([0]*7+[1])*s.ones(1,7)
    mats=[s.kronecker_product(*[(K if i<3 else L) if j==i else s.eye(k0) for j,k0 in enumerate([3,3,3,8])]) for i in range(4)]
    G=s.Matrix.hstack(*mats)
    ck((A0*G).is_zero_matrix and G.rank()==208,'kernel span')
    return [A0.cols,A0.rows,G.cols,208,sum(int(abs(t)) for t in w)]
def run():
    return {'constants':constants(),'hermite':hermite(),'large':large_fixture(),'relation':descent(),'tensor':tensor()}
if __name__=='__main__':
    v=run();print(v);dump('r6partial/facts.json',v)
