"""Exact square projections, the two density sieves and quadratic class covariance."""
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm,prod,isqrt
from collections import Counter
from cmath import exp,pi
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def divs(x):
    return [d for d in range(1,x+1) if x%d==0]


def mu(x):
    z=1
    for p in range(2,x+1):
        if x%p==0:
            x//=p
            if x%p==0: return 0
            z=-z
    return z


def leg(a,x):
    v=1
    for p in range(3,x+1,2):
        if not x%p:
            t=pow(a,(p-1)//2,p)
            while x%p==0:
                x//=p
                v*=(-1 if t==p-1 else t)
    return v


def verify():
    primes=(3,5,7,11)
    for n,k in product((1,3,21,35),range(-20,21)):
        direct=prod(1-F(1,p*(p+1)) for p in primes if n%p and k%p==0)
        via=sum(mu(j)*prod(F(1,p*(p+1)) for p in primes if j%p==0)
                *sum(mu(e) for e in divs(j) if gcd(k,e)==1)
                for j in divs(prod(primes)) if gcd(j,n)==1)
        check(direct==via,'square density unit interpolation')
    for q in (1,3,4,5,8,9,12,15,21,24,25,27,35,45,63,81):
        for r in (1,2,3,5,7,9):
            g=gcd(q,r*r)
            rows={}
            for a in range(1,q+1):
                if gcd(a,q)>1: continue
                v=sum(exp(-2j*pi*(a*r*r*k*k%q)/q) for k in range(q))/q
                check(abs(v*v)<=2*F(g,q)+1e-10,'quadratic mean size')
                t=leg(a,q*g)*v
                c=a%gcd(8,q)
                check(c not in rows or abs(t-rows[c])<1e-9,'quadratic numerator sort')
                rows[c]=t
    for r in range(1,9):
        ns=[y*y for y in range(1,47) if y*y%(r*r)==0]
        check(ns==[r*r*j*j for j in range(1,47//r+1) if r*j<47],'positive projected squares')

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

if __name__ == "__main__":
    verify()
    mutations("verify", [
        ("erase k sieve", "if gcd(k,e)==1", "if True"),
        ("drop n exclusion", "if gcd(j,n)==1", "if True"),
        ("forget square gcd", "leg(a,q*g)", "leg(a,q)"),
        ("lose two-part", "c=a%gcd(8,q)", "c=0"),
        ("double positive roots", "range(1,47) if y*y", "range(-46,47) if y*y"),
    ])
    print("PASS CP-W2-170 finite controls")
