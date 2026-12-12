#!/usr/bin/env python3
"""Supplement: finite witnesses for higher-order asymptotics, affine transport and budgets."""
from fractions import Fraction as F
from math import factorial, comb, gcd
from itertools import product
import sympy as s


def check(test):
    if not test:raise ValueError('wrong identity')


def leading(sign,curvature):
    # An arbitrary truncated logarithm. Coefficient of N^(h-1) of the extracted jet
    # comes only from powers of the linear slope; leave a generic quadratic symbol.
    n,g,a=s.symbols('n g a');logs=[0,g*n,a*n**curvature]+[j*n for j in range(3,12)]
    m=[1]
    for j in range(1,12):m.append(s.expand(sum(k*logs[k]*m[j-k] for k in range(1,j+1))/j))
    for h in range(1,13):
        p=sum(m[j]*s.prod(n+k for k in range(1,h-j))/factorial(h-j-1) for j in range(h))
        check(s.expand(s.expand(p).coeff(n,h-1)*factorial(h-1)-(1+sign*g)**(h-1))==0)


def jetcost(u):
    # A local nontrivial unit Fourier character, versus the restored q-divisible terms.
    X=s.symbols('X');V=sum((i+1)*X**i for i in range(11))
    polynomial=s.expand((1-X)**2*V)
    check(s.rem(polynomial-1,X**11,X)==0)
    for q in (3,5,11,19):
        W=-V/(q-1)+u*V*(V-1)
        check(s.rem(W-V**2*(1-s.Rational(q,q-1)*(1-X)**2),X**11,X)==0)


def transport(q):
    # A columns, parity homomorphism defined in primitive image coordinates.
    A=s.Matrix([[1,0,1,2,3],[0,1,1,-1,2]])
    B=s.Matrix([[0,0,6,12,6]])
    dirs=[];step=[]
    for j in range(4,1,-1):
        P=A[:,:j];v=A[:,j];b=(-P.T*(P*P.T).inv()*v).col_join(s.Matrix([1]+[0]*(4-j)))
        check(A*b==s.zeros(2,1) and all(u.dot(b)==0 for u in dirs));dirs.append(b)
        r=v.dot((A[:,:j+1]*A[:,:j+1].T).inv()*v);check((1-r)*b.dot(b)==1)
        # Solve the tail column order modulo the old image and B mod twice its image.
        for k in (1,2):
            if any((sum(int(B[i])*x for i,x in enumerate(rest,2))+k*int(B[j]))%12==0 for rest in product((0,1),repeat=j-2)):
                step.append(k);break
    check(step==q)
    T=s.Matrix.hstack(*dirs);H=T*s.diag(*[s.Integer(v)**2 for v in q])*T.T
    check(max(H.diagonal())<=max(k*k*u.dot(u) for k,u in zip(q,dirs)))


def budget(c):
    for k in range(1,257):
        loss=F(7*k,8)-1+F(gcd(k,8),8)
        check(loss<=c*(k//2))
    check(F(9,8)-F(7,8*16)==F(137,128) and F(137,128)-1==F(9,128))
    for D in [8,16,32,64,128,256]:
        aa,bb,cc=1-F(1,D),1-F(2,D),1-F(4,D)
        check((aa-aa,aa-bb,cc-aa)==(0,F(1,D),-F(3,D)))


def main():
    leading(1,1);jetcost(1);transport([1,1,2]);budget(F(7,4))
    tests=[(leading,(-1,1)),(leading,(1,2)),(jetcost,(0,)),(transport,([1,1,1],)),(budget,(F(3,2),))]
    for fn,args in tests:
        try:fn(*args)
        except ValueError:print('rejected',fn.__name__,args);continue
        raise ValueError('mutation survived')
    print('PASS: extracted leading term h=1..12; four unit means through order 10; eligibility and leverage; mobile cost; 5 mutations')

if __name__=='__main__':main()
