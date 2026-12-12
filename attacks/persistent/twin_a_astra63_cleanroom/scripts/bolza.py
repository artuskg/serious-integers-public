"""Dihedral elliptic legs and irreducible mod-2 Hodge frame on Bolza."""
from sympy import I,sqrt,symbols,Matrix,expand,factor,discriminant,eye,simplify
x,t,U=symbols('x t U');s=sqrt(2);p=x**5-x
phi=(x+1)/(x-1)
assert (p.subs(x,phi)-8*p/(x-1)**6).cancel()==0
u=t+2/t
for a in (s,-s):
    f=(U+2)*(U+3)*(U+2*a)
    assert (f.subs(U,u)-p.subs(x,t+1)*(t+a)**2/t**4).cancel()==0
    assert (u.diff(t)*t**2/(t+a)-(t-a)).cancel()==0
    assert (((2/t+a)/(2/t)**2)*(a/t)**3-(t+a)/t**2).cancel()==0
    a2,a4,a6=[f.expand().coeff(U,j) for j in (2,1,0)]
    d=expand(16*discriminant(f,U));c=expand(16*(a2**2-3*a4)); j=simplify(c**3/d)
    assert j==8000 and expand(d-16*(3-2*a)**2*(2-2*a)**2)==0
    print('leg',a,'Delta',d,'j',j)
# Columns are images on eta,t eta/s. zeta8 common unit omitted in T.
S=Matrix([[0,-1],[-1,0]]);T=Matrix([[1,(I-1)/s],[0,I]])
assert S**2==eye(2) and T**4==eye(2)
assert (phi.diff(x)*(x-1)**3/(2*s)+(x-1)/s).cancel()==0
assert expand(((I-1)/s)**2)==-I
A=Matrix([[0,1],[1,0]]);B=Matrix([[1,1],[0,1]])
assert A*Matrix([1,0])==Matrix([0,1]);assert (B-eye(2)).rank()==1
sub={tuple(eye(2))}
for k in range(6):sub|={tuple((Matrix(2,2,z)*g).applyfunc(lambda x:x%2)) for g in (A,B) for z in sub}
assert len(sub)==6
# Quaternion generators in eta,x eta frame
C=Matrix.diag(I,-I);D=I*A;assert C*C==D*D==-eye(2) and C*D==-D*C
assert (eye(2)+S).rank()==1
print('residual group',len(sub),'rank(1+swap) mod2',1,'elliptic columns on stable basis det',Matrix([[-1,1],[1,1]]).det())
