"""Square cofactors, prime-weighted root counts and full local isometries."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,prod
from flint import arb as A,ctx
import sympy as S
from verify_r3 import ck
from pencils_r5 import inputs
import json
ROOT=Path(__file__).resolve().parents[1]
def tables():
    p=S.Symbol('p');x=S.Symbol('t')
    P=[]
    for j in (0,1):
        c,f,g,d,h,a,b,*_=inputs(p,j)
        P.extend([S.Poly(t,p) for t in (f,(-1)**(j+1)*d,-a-8*b,-a-2*b,-a+4*b)])
    P.append(S.Poly(p**16+16,p))
    out=[]
    for i,H in enumerate(P):
        ck(H.is_irreducible and H.is_sqf,'field')
        T=S.Poly(sum(v*x**(u//4) for (u,),v in H.terms()),x)
        ck(T.as_expr().subs(x,p**4).expand()==H.as_expr() and T.is_sqf,'inner')
        rr=int(H.count_roots(-S.oo,S.oo))
        ck((rr==0)==(i==10),'real place')
        # Count roots via p^4 images and compare with the gcd over the prime field.
        hist={};bad=int(H.LC()*H.TC()*H.discriminant())
        for l in S.primerange(5,701):
            if bad%l==0:continue
            coeff=list(map(int,T.all_coeffs()))
            roots=[v for v in range(1,l) if sum(a*pow(v,4*j,l) for j,a in enumerate(coeff[::-1]))%l==0]
            m=len(set(pow(v,4,l) for v in roots))
            d=gcd(4,l-1)
            h=S.Poly(H,p,modulus=l)
            z=S.Poly(p,p,modulus=l)
            u=z
            for b in bin(l)[3:]:
                u=(u*u).rem(h)
                if b=='1':u=(u*z).rem(h)
            ck((u-z).gcd(h).degree()==len(roots)==m*d,'orientation')
            if i==10:ck(len(roots) in [0,16],'splitting')
            key=str([d,m]);hist[key]=hist.get(key,0)+1
        out.append([list(map(int,T.all_coeffs())),rr,hist])
    return out
def cutoffs():
    ctx.prec=256
    def floor(z):return int((z*10**15).floor().unique_fmpz())
    z=A(2).log()
    curves=[]
    for kind,h,k,b in [(16,0,F(1),16),(16,1,F(1,2),16),(4,1,F(1,100),64)]:
        g=1-(-4*z/b).exp() if kind==16 else 1-((-z/b).exp()+(-2*z/b).exp())/2
        H=2*A(k.numerator)/k.denominator+h
        v=(b*g-H)/(b+1)
        a=H+v
        ck(v>0 and abs(g-a/b-v)<A('1e-60'),'balance')
        curves.append([kind,h,str(k),b,floor(v),floor(a)])
    return [floor(2*z),floor(2*z-A(1)/2),floor(3*z/4-A(1)/2),curves]
def FF(x,j):return x**4-2 if j else 2*x**4-1
def swap(p,j,l):
    m=l**3
    ck(S.isprime(l) and l%4==1 and pow(p,8,l)!=1 and FF(p,j)%l and FF(p,1-j)%l,'distinct')
    root=next(x for x in range(1,l) if not FF(x,j)%l)
    b=root+l*(-(FF(root,j)//l)*pow((4 if j else 8)*root**3,-1,l)%l)
    if FF(b,j)%m==0:b+=l*l
    ck(FF(b,j)%l**2==0 and FF(b,j)%m!=0,'exact lift')
    w=pow(int(S.primitive_root(l**3)),(l-1)*l*l//4,m)
    def op(x,i,k):return pow(w,i,m)*pow(x,-1 if k else 1,m)%m
    D={}
    for x,y in ((p,b),(b,p)):
        for i in range(4):
            for k in range(2):
                u=op(x,i,k)%l
                ck(u not in D,'orbit')
                D[u]=[x,y,i,k]
    def tr(v):
        if v%l not in D:return v
        x,y,i,k=D[v%l]
        a=v*pow(w,-i,m)%m
        return op(pow(a,-1 if k else 1,m)+y-x,i,k)
    seeds=[x+l*z for x in D for z in [0,1,l,l+2]]
    ck(all(tr(tr(x))==x and tr(op(x,1,0))==op(tr(x),1,0)
           and tr(op(x,0,1))==op(tr(x),0,1) for x in seeds),'involution')
    ck(all(gcd(m,u-v)==gcd(m,tr(u)-tr(v)) for u in seeds for v in seeds),'isometry')
    ck(tr(p)==b and tr(p)%l!=p%l,'transport')
    return [p,j,l,b,w,FF(b,j)//(l*l)%l,len(D),len(seeds)]
def starts():
    X=1000;Y=int(S.integer_nthroot(X**11,10)[0])+1
    L=[l for l in S.primerange(Y,2*Y-2) if l%4==1 and pow(2,(l-1)//4,l)==1]
    out=[]
    for p in list(S.primerange(X,2*X))[:3]:
        for j in (0,1):
            l=next(l for l in L if (pow(p,8,l)-1)*FF(p,0)*FF(p,1)%l)
            L=[u for u in L if u!=l]
            ck(l**10>X**11 and l**64>p**69 and l*l<FF(p,j),'price')
            out.append(swap(p,j,l))
    return out
def run():return dict(fields=tables(),prices=cutoffs(),swaps=starts())
if __name__=='__main__':
    r=run();print(r)
    (ROOT/'arithmetic_r9.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
