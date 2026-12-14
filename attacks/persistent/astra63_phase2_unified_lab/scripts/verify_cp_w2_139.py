"""Conductor inversion with exact boundary and local Blaschke sign."""
from math import gcd,pi,prod
from cmath import exp
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def mu(n):
    t=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p
            if n%p==0:
                return 0
            t=-t
    return t


def verify():
    # Primitive characters modulo 7, and all their lifts to 7u.
    f=7
    logs={pow(3,k,7):k for k in range(6)}
    for j in range(1,6):
        def psi(z):
            return exp(2j*pi*j*logs[z%7]/6) if z%7 else 0j
        def g2(u):
            m=f*u
            return sum(psi(z)*exp(2j*pi*z/m) for z in range(m) if gcd(z,m)==1)**2/m
        for u in range(1,32):
            check(abs(g2(u)-mu(u)**2*psi(u)**2*g2(1)/u)<1e-12,
                  "full lifted Gauss square")
        for lo,hi in [(1,31),(2,31),(5,23),(3,9)]:
            def target(v):
                return exp(0.137j*v)/(1+v/15)
            total=0j
            for u in range(1,hi+1):
                for r in range(1,hi//u+1):
                    if gcd(r,u*f)!=1 or u*r<lo:
                        continue
                    total+=g2(u)/u**2*mu(r)*psi(r)**2/r**3*target(u*r)
            check(abs(total-(g2(1)*target(1) if lo==1 else 0))<1e-12,
                  "arbitrary window and lift observable")
    # Deletion removes +2 alone in the ordinary Euler phase.
    for det, a in [(1,1.61803398875),(-1,0),(1,-1)]:
        p=7
        shifts=[]
        for j in range(37):
            z=exp(2j*pi*j/37)
            d=1-a*z/p**.5+det*z*z/p
            phi=d/d.conjugate()
            B=det*z**2/phi
            shifts.append(phi*(1-B/p**3)-phi)
        for k in range(-4,5):
            coeff=sum(z*exp(-2j*pi*k*j/37) for j,z in enumerate(shifts))/37
            check(abs(coeff-(-det/p**3 if k==2 else 0))<1e-13,
                  "single local Fourier correction")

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
        ("wrong mass exponent", "psi(r)**2/r**3", "psi(r)**2/r**2"),
        ("overlap lifting primes", "gcd(r,u*f)", "gcd(r,f)"),
        ("ignore shifted window", "u*r<lo", "u<lo"),
        ("wrong local inverse", "z**2/phi", "z**2*phi"),
        ("conjugate root translation", "mu(r)*psi(r)**2", "mu(r)*psi(r).conjugate()**2"),
    ])
    print("PASS CP-W2-139 finite controls")
