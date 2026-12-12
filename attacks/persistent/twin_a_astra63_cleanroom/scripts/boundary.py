"""Boundary gramians cannot see a shared interior zero in a single scaled jet pair."""
from sympy import symbols,expand,cancel,Poly,Rational,Matrix
from jets import z,energy,block
R=symbols('R',positive=True);f=1-R*z;gm=f*(1+z/R);gp=(1+R*z)*(1-z/R)
b=1/gp.subs(z,1/R);a=cancel((1-gp*b)/f)
assert cancel(gm*gm.subs(z,1/z)-gp*gp.subs(z,1/z))==0
assert cancel(f*a+gp*b)==1
print('Bezout',a,b)
for n,N in ((4,2),(8,3),(16,4)):
    t,m,p=(q.subs(R,N) for q in (f,gm,gp));s=1+0*z
    low=energy(t,p,s,n,1);hi=energy(t,m,s,n,1)
    assert low<2 and hi>=Rational(sum(N**(2*j) for j in range(n)),4)
    print(n,N,'safe/shared energies',low,hi)
