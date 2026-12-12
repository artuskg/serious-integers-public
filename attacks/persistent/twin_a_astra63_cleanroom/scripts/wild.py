"""Inner and outer reductions, rational lattice obstruction and wild cubic."""
from sympy import symbols,Poly,rem,discriminant,expand,factor,Matrix
from fractions import Fraction as F
p,r,T,x=symbols('z r T x')
f=x**3+81*x+243;g=p**3+3*p**2+3
assert (p**3*f.subs(x,9/p)/243-g).cancel()==0
assert discriminant(f,x)==-7*3**12 and discriminant(g,p)==-7*3**4
inner=(f.subs(x,r+9*T)-f.subs(x,r))/729
assert expand(inner-T**3-r*T**2/3-(1+r**2/27)*T)==0
print('cubic and uniformizer discr',discriminant(f,x),discriminant(g,p));print('inner',expand(inner))
outer=Poly(((1+x*x)*f-x*x*(x**3+x)),x,modulus=3);assert outer.is_zero
ell=Poly(T**3+T,T,modulus=3);assert ell.is_sqf
assert [(i**3+i)%3 for i in range(3)]==[0,2,1]
print('common special genus-one model',ell.as_expr(),'F3 count',2+sum(2 for i in (1,2) if (i**3+i)%3==1))
# In F9 with i^2=-1, (1+i)^4=-1; translations by i preserve X^3+X.
I=symbols('I');assert rem((1+I)**4+1,I**2+1,I).as_poly(I,modulus=3).is_zero
assert Poly(rem((T+I)**3+T+I-T**3-T,I**2+1,I),T,I,modulus=3).is_zero
# columns of multiplication in the stable basis alpha², alpha betaprime/3, betaprime²
M=Matrix([[1,r/3,r**2/9],[0,3,2*r],[0,0,1]])
assert M.det()==3;print('Sym^2 matrix',M.tolist())
w=F(5,3);cap=F(2);print('inner rational beta, adjusted beta, join omega, invisible gain',w-1,cap-1,1-w/2,cap-w)
assert 1-w/2==F(1,6) and cap-w==F(1,3)
# General split of four-point sign characters on five anchors
rows=[tuple(int(k!=i) for k in range(5)) for i in range(5)]
assert all(sum(r[j] for r in rows)==4 for j in range(5))
from itertools import combinations
for i,j in combinations(range(5),2):
    assert [k for k in range(5) if rows[i][k]!=rows[j][k]]==[i,j]
for k in range(5):
    assert sum(rows[i][k]!=rows[j][k] for i,j in combinations(range(5),2))==4
print('tame one-label event: 4/5 elliptic, 4/10 rational, 10/10 pair covers')
