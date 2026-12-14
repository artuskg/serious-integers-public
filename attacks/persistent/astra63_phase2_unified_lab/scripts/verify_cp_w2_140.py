"""Local averaged excess and mass ratios on a family of primitive rows."""
from math import pi, prod, gcd
from fractions import Fraction as F
from cmath import exp
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise AssertionError(reason)


def local(p,k):
    if k==0:
        return 1
    if k==1:
        return p-2
    return (p-1)**2*p**(k-2)


def verify():
    for p in (2,3,5,7,11,13):
        t=sum(F(local(p,k),p**(2*k)) for k in range(8))
        t+=F(local(p,8),p**16)/(1-F(1,p))
        rho=(1-F(1,p))/(1-F(1,p*p))**2
        check(rho*t==1, "primitive omission density")
        for a, det in [(1,1),(-1,1),(1.618033988749895,1),(0,-1),(0,1)]:
            def B(z):
                d=1-a*z/p**.5+det*z*z/p
                return det*z*z*d.conjugate()/d
            avg=sum(B(exp(2j*pi*k/192)) for k in range(192))/192
            check(abs(avg-1/p)<1e-12, "Euler local lift mean")
            full=1+rho*avg/p**3
            check(abs(full-(1+rho/p**4))<1e-12, "top excess")
    # All squarefree lifting choices, with the modulus exclusion at 5.
    primes=(2,3,5,7,11)
    rhos={p:(1-F(1,p))/(1-F(1,p*p))**2 for p in primes}
    point=prod(1+rhos[p]/p**4 for p in primes if p!=5)
    union=0
    for bits in range(1<<len(primes)):
        r=prod(p for i,p in enumerate(primes) if (bits>>i)&1)
        if gcd(r,5)==1:
            union+=F(1,r**4)*prod(rhos[p] for p in primes if r%p==0)
    check(union==point and point>1, "positive squarefree union")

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
        ("all-character omission density", "return p-2", "return p-1"),
        ("wrong Blaschke direction", "z*z*d.conjugate()/d", "z*z*d/d.conjugate()"),
        ("drop determinant", "return det*z*z", "return z*z"),
        ("include excluded prime", "primes if p!=5", "primes"),
        ("forget harmonic mass", "rho*avg/p**3", "rho*avg/p**2"),
    ])
    print("PASS CP-W2-140 finite controls")
