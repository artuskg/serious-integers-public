#!/usr/bin/env python3
"""Cubic compression and exhaustive low-degree search in the normalized square variable."""
import sympy as S
from math import prod,gcd
from itertools import product,combinations
from fractions import Fraction as F
from verify_r3 import gp,ck,dump
from pencils_r5 import inputs,GP,PAIRS
x,z=S.symbols('x z');G=x*x+32*x-32

def form(v):return S.expand(x**v[0]*(x-1)**v[1]*G**v[2])
def wt(v):return v[0]+v[1]+2*v[2]+v[3]
def poly(f):return S.Poly(f,x,domain='QQ')
def support(v,w):return all(a*b==0 for a,b in zip(v,w))
def pool(d):return [v for v in product(range(d+1),repeat=4) if wt(v)==d]

def finish(d,A,B):
    # Two disjoint homogeneous forms with the third fiber still unspecified.
    a,b=map(poly,[A,B]);ck(a.gcd(b).degree()==0 and max(a.degree(),b.degree())==d,'coprime charts')
    F=poly(x*(x-1)*G);C=F.exquo(F.gcd(a*b));rat=[]
    if min(a.degree(),b.degree())==d:rat.append(a.LC()/b.LC())
    if C.degree():
        u=(a*S.invert(b,C)).rem(C)
        if u.degree()!=0:return False
        rat.append(u.LC())
    if not rat:
        w=(a.diff()*b-b.diff()*a).sqf_part();w=w.exquo(w.gcd(a*b))
        ck(w.degree()>=1,'third critical fiber')
        u=(a*S.invert(b,w)).rem(w)
        if u.degree()!=0:return False
        rat.append(u.LC())
    if len(set(rat))>1:return False
    c=a-b.mul_ground(rat[0]);return (a*b*c).sqf_part().degree()+1==d+2

def roots(v,w,u):
    # A clean, B,C with one more point each. Find a necessary univariate equation.
    d=5;a,b,c=map(form,[v,w,u]);m=d-wt(w);n=d-wt(u)
    ck(m>0 and n>0 and m>=n,'ordered')
    def vec(f):return S.Matrix([S.expand(f).coeff(x,i) for i in range(d+1)])
    eq=[]
    if wt(u)>=2:
        V=S.Matrix.hstack(vec(a),*[vec(c*x**i) for i in range(n+1)])
        for y in V.T.nullspace():eq.append(S.expand((y.T*vec(b*(x-z)**m))[0]))
    else:
        # Both unknown multiplicities >=4. Residual derivative is a pure (n-1)st power.
        h=S.expand((x-z)*(a.diff(x)*b-a*b.diff(x))-m*a*b)
        for f in [a,b]:
            M=poly(f);h=S.div(h,M.exquo(M.sqf_part()).as_expr(),x)[0]
        h=S.Poly(h,x);e=n-1;ck(h.degree()<=e and e>=3,'derivative')
        if h.degree()<e:return []
        for i in range(2,e+1):eq.append(S.expand(h.nth(e-i)*(e*h.nth(e))**i-h.nth(e)*S.binomial(e,i)*h.nth(e-1)**i))
    eq=[S.Poly(t,z,domain='QQ') for t in eq if t!=0];ck(len(eq)>0,'eliminant')
    p=eq[0]
    for q in eq[1:]:p=p.gcd(q)
    return [a for a in p.ground_roots() if (a*(a-1)*G.subs(x,a))!=0]

def low():
    counts=[]
    for d in [3,4,5]:
        n=0
        for v,w in combinations(pool(d),2):
            if not support(v,w):continue
            n+=1;ck(not finish(d,form(v),form(w)),'low clean solution')
        counts.append(n)
    cases=tries=0
    for v in pool(5):
        st=[a for a in product(range(5),repeat=4) if wt(a)<5 and support(a,v)]
        for w in st:
            for u in st:
                if wt(w)>wt(u) or not support(w,u) or not all(a+b+c for a,b,c in zip(v,w,u)):continue
                cases+=1
                for t in roots(v,w,u):
                    tries+=1;ck(not finish(5,form(v),form(w)*(x-t)**(5-wt(w))),'low dirty solution')
    return [counts,cases,tries]

def curves():
    gpcode=GP[:GP.index('one(p,j)')]+r'''
mini(p,j)={my(t=p^4,C=t-1,F=if(j,t-2,2*t-1),A=-F^4,B=if(j,16*t^2*C,-16*t*C),D=if(j,t^2+4*C,1-4*t*C),G=abs(A+8*B),Y=A+2*B,Z=A-4*B,U=(A-B)^2*(A+8*B),V=27*A*B^2,W=(A-B)*(A+8*B)^2,T=-27*A^2*B);
 if(U+V!=Y^3||W+T!=Z^3,error("cubic"));return([p,j,fre(U,V)[1],fre(W,T)[1],abs(Y)/prod(i=1,#factor(abs(Y))[,1],factor(abs(Y))[i,1]),abs(Z)/prod(i=1,#factor(abs(Z))[,1],factor(abs(Z))[i,1])]);}
'''
    return gp(gpcode+'print(['+','.join('mini(%s,%s)'%(p,j) for p,j in PAIRS)+'])\n')

def check(a,P):
    ck(a['cuts']==[[13,3059],[5,3067],[13,1139],[5,1147]],'thresholds')
    for i,(b,h) in enumerate(a['cuts']):ck((48 if i<2 else 18)*F(b,h+b)==F(13-8*(i%2),64),'weighted slope')
    ck(len(a['rows'])==len(P),'rows')
    for (p,j,n,m,r,s),v in zip(a['rows'],P):
        ck(v[:2]==[p,j],'order');C,F0,G0,D,H,A,B,U,V=inputs(p,j)
        rad=p*prod(l for z0 in v[4][:4] for l,e in z0)
        ck(r>0 and s>0 and n*r==rad*abs(A+2*B) and m*s==rad*abs(A-4*B),'compressed conductors')
        ck((A-B)**2*(A+8*B)+27*A*B**2==(A+2*B)**3 and (A-B)*(A+8*B)**2-27*A*A*B==(A-4*B)**3,'cubes')
    for j in range(2):
        C,f,u,D,H,A,B,_,_=inputs(x,j)
        for k in [2,-4]:
            L=S.Poly(x*C*f*(A+8*B)*D*(A+k*B),x)
            ck(L.degree()==L.sqf_part().degree()==49 and S.degree((A+k*B)**3,x)==48,'compressed degrees')

def run(P):
    a={'low':low(),'rows':curves(),'cuts':[[13,3059],[5,3067],[13,1139],[5,1147]]};check(a,P);return a
if __name__=='__main__':
    from verify_r3 import load
    a=run(load('pencils_r5.json'));print(a['low'],[r[-2:] for r in a['rows']]);dump('r5partial/cubic.json',a)
