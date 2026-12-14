#!/usr/bin/env python3
"""CP-W2-096. First harmonic, conductor drift and low band in a finite grid."""
from cmath import exp
from math import pi
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    # Actual primitive Gauss squares at small prime moduli, including both parities.
    for p,g in ((5,2),(7,3),(11,2),(13,2)):
        check(len({pow(g,i,p) for i in range(p-1)})==p-1,'generator')
        for k in range(1,p-1):
            char={pow(g,i,p):exp(2j*pi*i*k/(p-1)) for i in range(p-1)}
            tau=sum(v*exp(2j*pi*a/p) for a,v in char.items())
            W=char[2]*tau**2/p
            check(abs(abs(W)-1)<1e-12,'root magnitude')
            drift=1.7
            t=.31
            gamma=exp(.4j)
            grid=(-1,2)
            labels=[(.08,char[2]/2),(.24,char[3]/3),(.91,char[4]/4)]
            higher=.13j*char[2]**2
            Z=exp(1j*t*drift)*gamma**2*exp(2j*(sum(x for u,x in labels)+higher).imag)/W
            def X(v):
                s=sum(x*(exp(-1j*v*u)-1) for u,x in labels if u>.1)
                return exp(1j*v*drift+2j*s.imag)
            signal=0
            for r in product((-2,-1,0,1),repeat=2):
                true=Z.conjugate()*X(grid[0])**r[0]*X(grid[1])**r[1]
                def H(u):
                    return -1+sum(a*(exp(-1j*v*u)-1) for v,a in zip(grid,r))*(u>.1)
                check(H(.08)==-1,'small first-prime weight')
                psi=sum(x*H(u) for u,x in labels)-higher
                actual=W*gamma**(-2)*exp(1j*drift*(sum(a*v for a,v in zip(r,grid))-t)
                                         +2j*psi.imag)
                check(abs(true-actual)<1e-11,'single-root monomial')
                signal+=actual/16
            check(abs(signal)<=1+1e-12,'bounded Fourier average')
    return 'first Gauss square, negative base coefficient, higher powers and increments'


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
        ('conjugate prescribed root','actual=W*gamma','actual=W.conjugate()*gamma'),
        ('reverse gamma phase','gamma**(-2)','gamma**2'),
        ('omit low first primes','return -1+sum','return -(u>.1)+sum'),
        ('lose higher phase','in labels)-higher','in labels)+higher'),
        ('reverse conductor','zip(r,grid))-t','zip(r,grid))+t'),
    ])
    print('PASS CP-W2-096 finite controls')
