"""Root increments on square multiples and the primitive Fourier signs."""
from pathlib import Path
from math import gcd,isqrt,prod,sqrt
from cmath import exp,pi
from functools import lru_cache
from fractions import Fraction as F


def check(ok,why):
    if not ok:
        raise AssertionError(why)


@lru_cache(None)
def factors(n):
    rows=[]
    for p in range(2,n+1):
        h=1
        while not n%p:
            h*=p
            n//=p
        if h>1: rows.append((p,h))
    return rows


def jac(x,n):
    z=1
    for p,l in factors(n):
        v=pow(x%p,(p-1)//2,p)
        while l>1:
            z*=(-1 if v==p-1 else v)
            l//=p
    return z


@lru_cache(None)
def roots(m):
    a=[0]*m
    for i in range(m):
        a[i*i%m]+=1
    return a


def delta(m,d):
    return prod(roots(l)[d%l]-roots(l//p)[d%(l//p)] for p,l in factors(m))


def decompose(m,r):
    g=gcd(m,r*r)
    c=isqrt(g)
    if c*c!=g:
        return F(0),1
    L=m//g
    return c*prod(F(p-1,p) for p,h in factors(c) if L%p),L


def verify():
    for m in (1,3,5,7,9,15,21,25,27,45,63,81,99,125,225,243):
        for r in (1,2,3,5,7,9,15,21,45):
            a,L=decompose(m,r)
            for t in range(m):
                check(delta(m,r*r*t)==a*delta(L,t),'singular square reduction')
        eps=1 if m%4==1 else 1j
        for j in range(m):
            c=sum(delta(m,t)*exp(-2j*pi*j*t/m) for t in range(m))/m
            want=eps*jac(-j,m)/sqrt(m) if gcd(j,m)==1 else 0
            check(abs(c-want)<1e-11,'finite primitive transform and sign')
    for m,r in ((15,2),(27,3),(45,3),(25,5),(9,6),(81,3)):
        a,L=decompose(m,r)
        eps=1 if L%4==1 else 1j
        def wave(t):
            return sum(c*exp(2j*pi*i*t) for i,c in series)
        series=[(-r*r,2+3j),(3,-4j),(0,1),(2*r*r,3),(r*r*5,1j),(4*r*r+1,-1)]
        direct=sum(c*delta(m,i) for i,c in series if i%(r*r)==0)
        got=float(a)*eps/(r*r*sqrt(L))*sum(jac(-j,L)*wave(j/(L*r*r))
                          for j in range(L*r*r) if gcd(j,L)==1)
        check(abs(got-direct)<1e-10,'square-filtered Fourier identity')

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
        ("wrong overlap", "g=gcd(m,r*r)", "g=gcd(m,r)"),
        ("drop terminal totient", "for p,h in factors(c) if L%p", "for p,h in factors(c) if False"),
        ("negate Fourier orientation", "jac(-j,m)", "jac(j,m)"),
        ("require j unit on r", "if gcd(j,L)==1", "if gcd(j,L*r)==1"),
        ("miss rescaling", "eps/(r*r*sqrt(L))", "eps/(r*sqrt(L))"),
    ])
    print("PASS CP-W2-163 finite controls")
