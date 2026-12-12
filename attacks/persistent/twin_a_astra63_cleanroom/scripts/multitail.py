"""Integral Hermite frames for two or three separated ternary tails; exact Smith lengths."""
from itertools import combinations_with_replacement
from sympy import expand,Matrix,Poly,symbols,prod,ZZ,eye
from sympy.matrices.normalforms import smith_normal_form
x=symbols('x')
def v(n):
    assert n;n=abs(int(n));k=0
    while not n%3:n//=3;k+=1
    return k
def col(t,n):
    p=Poly(t,x); assert p.degree()<n
    return Matrix([p.nth(i) for i in range(n)])
for a,ks,b in [([0,1],[1,1],1),([0,1],[2,3],1),([0,1,2],[1,3,2],2),([0,1,2],[3,1,4],3)]:
    r=len(a);g=r+b;n=2*g-1;D=prod(x-i for i in a);L=[prod(x-j for j in a if i!=j) for i in a]
    first=[3**k*l for k,l in zip(ks,L)]+[D*x**j for j in range(b)]
    S=Matrix.hstack(*[col(m*h,n) for m,h in combinations_with_replacement(first,2)])
    smith=smith_normal_form(S,domain=ZZ);detord=sum(v(smith[j,j]) for j in range(n));assert detord==3*sum(ks)
    # Unscaled L_i are units at their own label. Hermite matrix and vanishing complements.
    basis=[l**2 for l in L]+[l*D for l in L]+[D**2*x**j for j in range(2*b-1)]
    H=Matrix.hstack(*[col(h,n) for h in basis]); assert v(H.det())==0
    for h in first:
        for m in first:
            for i,k in zip(a,ks):
                assert (h*m).subs(x,i)%(3**(2*k))==0 and (h*m).diff(x).subs(x,i)%(3**k)==0
    print('r,b,k,product colength,stable quotient length,Q3-intersection quotient length',r,b,ks,detord,sum(ks),sum(ks)-r)
# base model with two tails has an outer smooth elliptic component
Q=Poly((1+x*x)*x*(x-1),x,modulus=3);assert Q.is_sqf and Q.degree()==4
print('outer genus one squarefree')
# Rounding decoder after a tame quadratic; simulate all possible jumps in this range.
from math import ceil
from fractions import Fraction as F
n=0
for e in range(1,101):
    for k in range(1,9):
        for j in range(e+1):
            if j and not j%3:continue
            m=2*e*k-ceil(F(2*j,3));q=ceil(F(m,2*e));h=2*e*q-m
            assert m>0 and q==k and (0 if h==0 else (3*h-1)//2)==j;n+=1
print('tame quadratic inverse checks',n)
# pi^3=3. Residual constants after subtracting -1/pi, for v=1 or 1+pi.
p,z=symbols('p z');t=z-1/p
for b,J in [(1,1),(1+p,2)]:
    y=expand(t**3+t+b/p**3)
    assert expand(y-(z**3-3*z**2/p+(3/p**2+1)*z-1/p+(b-1)/p**3))==0
    print('pi^3=3, b, jump, base and tame lengths',b,J,3-ceil(F(J,3)),6-ceil(F(2*J,3)))
