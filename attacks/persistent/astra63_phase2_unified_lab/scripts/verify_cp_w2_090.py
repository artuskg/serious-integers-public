#!/usr/bin/env python3
"""CP-W2-090. Exact parity projection against the additive Ramanujan Gram."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]


def phi(n):
    return sum(gcd(n,k)==1 for k in range(1,n+1))


def mu(n):
    return 1 if n==1 else -sum(mu(d) for d in divisors(n) if d<n)


def primitive(m,n,k,sign):
    if gcd(n*k,m)>1:
        return F(0)
    return F(sum(mu(m//d)*phi(d)*(int((n-k)%d==0)+sign*int((n+k)%d==0))
                 for d in divisors(m)),2)


def ram(m,z):
    return sum(d*mu(m//d) for d in divisors(gcd(m,z)))


def additive(m,n,k,sign):
    return F(phi(m),2*m)*(ram(m,n-k)+sign*ram(m,n+k))


def psd(A):
    while A:
        check(all(row[i]>=0 for i,row in enumerate(A)),'nonnegative pivot')
        if A[0][0]==0:
            check(not any(A[0]),'null pivot')
            A=[row[1:] for row in A[1:]]
        else:
            A=[[A[i][j]-A[i][0]*A[0][j]/A[0][0] for j in range(1,len(A))]
                for i in range(1,len(A))]


def verify():
    for m in range(3,33):
        for sign in (-1,1):
            K=[[additive(m,n,k,sign)-primitive(m,n,k,sign)
                for k in range(1,11)] for n in range(1,11)]
            psd(K)
        count=sum(mu(m//d)*phi(d) for d in divisors(m))
        check(sum(primitive(m,1,1,s) for s in (-1,1))==count,'both parities')
        check(abs(primitive(m,1,1,1)-primitive(m,1,1,-1))<=2,'parity bias')
    for p in (2,3,5,7):
        for zeta in (0,1):
            w=F(p,p-1)**zeta
            def local(j):
                return phi(p**j)-phi(p**(j-1))
            # Tail from exponent 4 on. p=2 includes no conductor of exponent 1.
            v=sum(F(local(j),p**(2*j)) for j in range(1,4))
            v+=F(local(4),p**8)/(1-F(1,p))
            c=(1-F(1,p))*(1+w*v)
            raw=(1-F(1,p*p))**2
            check(c==1-F(1,p)+w*(raw-(1-F(1,p))),'Euler density')
            check(local(1)==p-2 and local(2)==(p-1)**2,'primitive local counts')
    return 'projected additive bound, exact parity counts and primitive Euler masses'


# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__ == '__main__':
    print('Verified',verify())
    mutations('verify',[
        ('swap additive parity','+sign*ram(m,n+k)','-sign*ram(m,n+k)'),
        ('halve the angular mass','F(phi(m),2*m)','F(phi(m),4*m)'),
        ('keep nonunits','if gcd(n*k,m)>1:', 'if False:'),
        ('omit primitive subtraction','return phi(p**j)-phi(p**(j-1))','return phi(p**j)'),
        ('miss second inverse factor','(1-F(1,p*p))**2','(1-F(1,p*p))'),
    ])
    print('PASS CP-W2-090 finite controls')
