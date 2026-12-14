"""CP-W2-119. Exact ratio combinatorics, finite cyclic Fourier and parity controls.
The cyclic Fourier identities use complex floating point with absolute tolerances.
"""
from fractions import Fraction as F
from math import gcd, pi
from cmath import exp
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def e(t):
    return exp(2j*pi*t)


def units(p):
    m=p*p
    phi=p*(p-1)
    for u in range(2,m):
        if gcd(u,m)==1 and len({pow(u,b,m) for b in range(phi)})==phi:
            return m,phi,u
    raise AssertionError('primitive root')


def verify():
    for p in (29,37):
        m,phi,a=units(p)
        ns=[n for n in range(p) if p<8*n<2*p]
        f={n:F(n+2,p) for n in ns}
        ratios={}
        for n in ns:
            for r in ns:
                k=n*pow(r,-1,m)%m
                if k in ratios:
                    check(ratios[k]==F(n,r),'short exact ratios')
                ratios[k]=F(n,r)
        check(len(ratios)>1, 'nonconstant ratios')
        J=4
        d=float(sum(z*z for z in f.values())/p)
        # Finite periodic transform on a mesh, including exact aliases.
        def hat(k,j):
            return sum(float(f[n])*e(j*n/p-k*n/m) for n in ns)/p
        for k in (-19,1,23,p+5,J*p-2):
            for n in ns:
                h=sum(e(j*n/p)*hat(k,j).conjugate() for j in range(p))
                check(abs(h-float(f[n])*e(n*k/m))<2e-12,'synchronized Fourier signs')
        for idx in (1,2,p+2):
            values=[0j]*m
            for i in range(phi):
                values[pow(a,i,m)] = e((idx*i%phi)/phi)
            check(abs(values[m-1]-(-1)**idx)<1e-12,'parity')
            g=sum(v*e(k/m) for k,v in enumerate(values))/p
            check(abs(abs(g)-1)<1e-10,'primitive Gauss norm')
            A=[]; B=[]
            for j in range(1,J+1):
                x=sum(values[n]*float(f[n])*e(j*n/p) for n in ns)/p**0.5
                y=sum(v.conjugate()*hat(k,j) for k,v in enumerate(values))/p**0.5
                check(abs(x-g*y)<1e-9,'finite Poisson')
                A.append(x)
                B.append(y)
            s=sum(x*y.conjugate() for x,y in zip(A,B))/(J*d)
            h=sum(abs(x)**2 for x in A)/J
            check(abs(s-g*h/d)<1e-8,'paired modulation')
            full=sum(values[n*k%m]*float(f[n])**2*e(n*k/m)
                     for n in ns for k in range(m))/(m*d)
            check(abs(full-g)<2e-10,'complete product phase')
    # Equal products can collide modulo m in both signs.
    check(19*6!=13 and (19*6-13)%101==0, 'unit off-diagonal')
    check((11*9+2)%101==0, 'negative parity branch')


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
    verify()
    mutations('verify',[
        ('wrong dual sign','e(n*k/m))<2e-12','e(-n*k/m))<2e-12'),
        ('unsynchronize j','zip(A,B)','zip(A,B[1:]+B[:1])'),
        ('drop conjugation','v.conjugate()*hat(k,j)','v*hat(k,j)'),
        ('delete full product phase','**2*e(n*k/m)','**2')])
    print('PASS CP-W2-119 synchronized controls')
