"""Derived sextic packets over Q, without using a modular-forms oracle."""
from math import gcd,prod
from fractions import Fraction as F
from sympy import symbols,expand,factor,discriminant,resultant,factorint,Poly,Matrix
from packets import triples
u,v,X,Y=symbols('u v X Y')
def forms(u,v):
    b=v*(u-v)*(u-2*v); c=u*(u-3*v)*(2*u-3*v); q=u*u-3*u*v+3*v*v
    return b,c,q,27*b*b,c*c,4*q**3

def algebra():
    b,c,q,U,V,W=forms(u,v)
    assert expand(U+V-W)==0
    s=(2*u-3*v)**2
    assert expand(U*(s+3*v*v)**3-W*27*(s-v*v)**2*v*v)==0
    assert expand(c*4-(2*u-3*v)**3+9*(2*u-3*v)*v**2)==0
    assert expand(12*b-3*v*(2*u-3*v)**2+3*v**3)==0
    a,d=symbols('a d')
    # original and quotient by (0,0)
    A=d-a;B=-a*d;f=X*(X**2+A*X+B);At=-2*A;Bt=A*A-4*B
    xt=X+A+B/X;yt2=f*(1-B/X**2)**2
    assert (yt2-xt*(xt**2+At*xt+Bt)).cancel()==0
    for a2,a4 in [(A,B),(At,Bt)]:
        disc=16*discriminant(X*(X**2+a2*X+a4),X)
        print('invariants',factor(16*(a2*a2-3*a4)),factor(disc))
    assert factor(16*discriminant(X*(X**2+At*X+Bt),X))==-256*a*d*(a+d)**4
    print('resultant c4,Delta at packet (before constants)')
    C=4*(V-U)**2-3*W**2;D=U*V*W**4
    rr=resultant(C.subs(v,1),D.subs(v,1),u); print(factorint(abs(rr)));assert rr!=0 and set(factorint(abs(rr)))<={2,3}
    assert C.subs({v:0,u:1})==16
    mats=[u,v,u-v,u-2*v,u-3*v,2*u-3*v,q]
    from itertools import combinations
    r=[abs(int(resultant(i.subs(v,1),j.subs(v,1),u))) for i,j in combinations(mats,2)]
    assert set(r)<={1,2,3}; print('finite affine pair resultants',sorted(set(r)))
    # Complex-place obstruction: u a common simple affine zero perturbed at each embedding.
    p=prod(mats[:1]+mats[2:]).subs(v,1);assert Poly(p,u).degree()==7 and discriminant(p,u)!=0
    print('affine product',factor(p))

def val(n,p):
    assert n
    t=0
    while n%p==0: n//=p;t+=1
    return t

def packet(u,v,show=False):
    assert gcd(u,v)==1
    b,c,q,U,V,W=forms(u,v); assert U+V==W
    r=int(u%3==0);g=4*27**r;Q=q//(3**r)
    assert q*8>=max(u*u,v*v) and q<=7*max(u*u,v*v)
    assert gcd(U,V)==g and W==g*Q**3 and gcd(Q,6)==1
    if not b*c: return
    a,d=U//g,V//g
    assert (a+d)==Q**3 and gcd(a,d)==1 and (a*d)%27==0 and (a*d)%4==0 and val(a*d,2)%2==0
    C=16*(4*(d-a)**2-3*(a+d)**2);D=-256*a*d*(a+d)**4
    assert val(C,2)==4 and val(C,3)==0
    for p in (2,3):
        assert val(D,p)==val(b*c,p)*2+val(q,p)*12+val(256*27*4**4,p)-6*val(g,p)
    if show:
        labels=[v,u,u-v,u-2*v,u-3*v];z=prod(labels);t=2*u-3*v
        odd=prod(p for p,e in factorint(abs(z)).items() if p>3 and e%2)
        N=prod(p for p in factorint(abs(z*t*q)) if p>3)
        assert N*N<=abs(z)*odd*(t*q)**2
        print('x',F(u,v),'g',g,'odd',odd,'N>3',N,'Q',Q,'v2(ad)',val(a*d,2),'v3(ad)',val(a*d,3),'D bits',abs(D).bit_length())
    return r,val(a*d,2)
if __name__=='__main__':
    algebra(); count=0; types=set()
    for i in range(-112,113):
        for j in range(1,113):
            if gcd(i,j)!=1:continue
            c=packet(i,j)
            if c:count+=1;types.add(c)
    print('nondegenerate samples',count,sorted(types))
    for a,b,c,*_ in triples:packet(a+c,c,True)
    for i,j in [(1,3),(8,5),(4,1),(-3,1),(2,5)]:packet(i,j,True)
