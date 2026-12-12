"""Separate hostile checks; no zeta integration, modular-symbol or Lean calls."""
from fractions import Fraction as Q
from itertools import product
from math import gcd,prod
from sympy import Matrix,Rational,symbols,eye,expand,discriminant,Poly,factorint
from source import files,sha
from packets import M,dual
from jets import block,z
assert len(files)==41 and all(sum(s.startswith('def Statement :') for s in ls)==1 for ls in files.values())
for n,ls in sorted(files.items()):
    i=next(i+1 for i,s in enumerate(ls) if s.startswith('def Statement :'))
    j=next(i+1 for i,s in enumerate(ls) if s.startswith('theorem statement :'))
    assert i<j
    print(n,i,j)
# matrix word length 4: a normalized free parameter h, no nonzero-sum exceptions
c,d,e,f,t=symbols('c d e f t');s=M(f,(1-t)*f*c)*M(e,t*e*f)*M(d,(1-t)*d*e)*M(c,t*c*d)
assert expand(s[0,0]-s[1,1])==0 and expand(s[0,1])==expand(s[1,0])==0
assert dual(3,4,7)[3]==1
assert dual(1,31,32)[4]==[0,Rational(80,31),Rational(5,2)]
print('tangent 1+31=32',dual(1,31,32))
# Schur boundary failure is confined to the two entries indicated, exactly
for n in (4,8,16):
    R=Rational(7,2);Qp=block((1+R*z)*(1-z/R),n,1);Qm=block((1-R*z)*(1+z/R),n,1)
    d=Qp*Qp.T-Qm*Qm.T
    assert d==2*(R-1/R)*(eye(n)[:,0]*eye(n)[1,:]+eye(n)[:,1]*eye(n)[0,:])
# Direct intersection test in Q3[pi] with pi^3=-3pi^2-3.
# v3(a + b pi + c pi²) for rational coefficients uses three different fractions mod one.
def v(a):
    if not a:return 1000
    q=Q(a);k=0;w=abs(q.numerator);t=q.denominator
    while w%3==0:k+=1;w//=3
    while t%3==0:k-=1;t//=3
    return k
def valuation(vec):return min(v(x)+Q(i,3) for i,x in enumerate(vec))
def sq(D):
    a,b,c=D
    # pi^4=9 pi²-3 pi+9
    return (a*a-6*b*c+9*c*c, 2*a*b-3*c*c,2*a*c+b*b-6*b*c+9*c*c)
checks=0
for k in range(1,6):
    h=(0,-3**k,-3**(k-1));h2=sq(h)
    assert valuation(h)==k-Q(1,3) and valuation(h2)==2*valuation(h)
    samples=[0]+[w*Q(3)**j for j in range(-k-1,2) for w in (-1,1)]
    for a,b,c in product(samples,repeat=3):
        L2=(a+b*h[0]+c*h2[0],b*h[1]+c*h2[1],b*h[2]+c*h2[2]);L1=(b,2*c*h[1],2*c*h[2]);
        accepted=v(c)>=0 and valuation(L2)>=0 and valuation(L1)>=-k
        assert accepted==(v(a)>=0 and v(c)>=0 and v(b)>=1-k)
        checks+=1
print('rational lattice tuples, k=1..5',checks)
# Floor weights use exact integer comparisons
assert Q(36)-Q(11,2)*Q(13,2)==Q(1,4)
assert Q(71,11)<Q(72,11) and Q(35,33)<Q(12,11)
# p=2 and p=3 minima not inferred from displayed polynomial discriminants.
assert 8033551259904==2**8*3**22
print('CM sextic polynomial discr',factorint(8033551259904))
# Pairs of formal poles: graph of one-row deletion counterinputs is not actual zeros.
print('exact checks OK')
