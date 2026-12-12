"""Finite algebra for the prime-shell tests, not a computation of limits or zeros."""
from sympy import Symbol,expand,binomial,integrate,prod,Poly,Matrix
from itertools import product
from fractions import Fraction as F
from groups import h,P,x
r=Symbol('r')
U=(2-13*r+8*r**2-r**3)/2
assert [U.subs(r,n) for n in (5,1,2,0)]==[6,-2,0,1]
w=[1,15,20,24];u=[6,-2,0,1];c=[4,0,1,-1]
assert sum(a*b for a,b in zip(w,u))==0 and sum(a*b*b for a,b in zip(w,u))==120
assert sum(a*b*d for a,b,d in zip(w,u,c))==0
for p in [2,3,17,101]:
    n=len([k for k in range(p) if h.subs(x,k)%p==0]);print('p,r,U,C',p,n,U.subs(r,n),n-1)
# B-spline of four unit boxes centered at zero
T=Symbol('t');vals=[]
for i in range(4):
    b=expand(sum((-1)**j*binomial(4,j)*(T+2-j)**3/6 for j in range(i+1)))
    vals.append((integrate(b,(T,i-2,i-1)),integrate(b*b,(T,i-2,i-1))))
print('unit box4 mass,L2^2',sum(a for a,b in vals),sum(b for a,b in vals))
assert sum(a for a,b in vals)==1 and sum(b for a,b in vals)==F(151,315)
for m in range(-80,81):
    assert m*(m-1)>=0 and (m*(m-1)==0)==(m in [0,1]);assert (m*(m-1))%2==0
print('formal pole of depth k -> excess k(k+1)',[(k,k*(k+1)) for k in [1,2,7,80]])
# Exhaustively check the two local implications on a finite cube, without an arithmetic realization.
count=0
for a,b,c,d,z in product(range(-5,6),repeat=5):
    if min(z,z+c,a+b,a+b+c,d,a+c+d,b+c+d)<0:continue
    count+=1
    assert c>=0 or min(z,a+b)>=-c
    assert a>=0 or b+c+d>=-2*a
    assert b>=0 or a+c+d>=-2*b
print('formal admissible sampled',count)
