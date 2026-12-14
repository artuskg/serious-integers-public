"""Integral classification of exact rational centers including common primes."""
from fractions import Fraction as F
from math import gcd,isqrt,lcm
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def jac(a,b):
    t=1
    for p in range(3,b+1,2):
        if b%p==0:
            s=pow(a%p,(p-1)//2,p)
            while b%p==0:
                t*=(-1 if s==p-1 else s)
                b//=p
    return t


def verify():
    for r,q in product(range(1,19),range(1,39)):
        g=gcd(q,r*r)
        for l in (1,3,5,7,9,11,15,21,25,27):
            for a in range(q):
                if gcd(a,q)!=1:
                    continue
                j,rem=divmod(a*l*r*r,q)
                good=(rem==0 and gcd(j,l)==1)
                check(good==(l==q//g),'reduced center criterion')
                if good:
                    check(j==a*(r*r//g),'unique center')
                    check(jac(-j,l)==jac(-(r*r//g),l)*jac(a,q*g),'center character')
    for q,e in product((1,5,9,27,35),(1,3,5,7,15,21)):
        m=lcm(q,e)
        for a in range(q):
            left=[F(0)]*q
            right=[F(0)]*q
            for k in range(m):
                if gcd(k,e)==1:
                    left[(4*a*k*k)%q]+=F(1,m)
            for d in range(1,e+1):
                if e%d: continue
                mu=1
                x=d
                for p in range(2,d+1):
                    if not x%p:
                        x//=p
                        mu=-mu if x%p else 0
                for u in range(q):
                    right[(4*a*d*d*u*u)%q]+=F(mu,d*q)
            check(left==right,'unit period via subprogressions')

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
        ("linear gcd", "g=gcd(q,r*r)", "g=gcd(q,r)"),
        ("mistaken primitive frequency", "gcd(j,l)==1", "gcd(j,l*r)==1"),
        ("wrong rational phase", "jac(a,q*g)", "jac(a,q)"),
        ("missing density", "F(mu,d*q)", "F(mu,q)"),
        ("erase quadratic scaling", "4*a*d*d*u*u", "4*a*d*u*u"),
    ])
    print("PASS CP-W2-171 finite controls")
