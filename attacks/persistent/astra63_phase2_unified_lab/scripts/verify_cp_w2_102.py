#!/usr/bin/env python3
"""CP-W2-102. Local prime side of the real derivative and covariance lag orientation."""
from cmath import exp
from math import pi
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    n=31
    x=[4*pi*j/n for j in range(n)]
    # Real, asymmetric window so the Fourier orientation is detectable.
    w=[(i+2)%9 for i in range(n)]
    F=lambda k:sum(a*exp(-.5j*k*t) for a,t in zip(w,x))/n
    labels=[(3,1+2j,1),(5,-1+1j,2),(8,-2j,1)]
    # A slot has frequency l/2 but derivative cost l/(2*k).
    for j in range(1,14):
        U=[-sum((l/(2*k))*(z*exp(-.5j*l*t)).real for l,z,k in labels) for t in x]
        direct=4*sum(a*u*exp(.5j*j*t) for a,u,t in zip(w,U,x))/n
        expanded=-2*sum(l/(2*k)*(z*F(l-j)+z.conjugate()*F(-l-j)) for l,z,k in labels)
        check(abs(direct-expanded)<1e-10,'derivative frequency pair')
    for r in (-3,-1,0,1,3):
        lhs=sum(F(k)*F(k-r).conjugate() for k in range(n))
        rhs=sum(a*a*exp(-.5j*r*t) for a,t in zip(w,x))/n
        check(abs(lhs-rhs)<1e-10,'covariance lag')
    # Every prefix has disjoint complete dyadic blocks at distinct scales.
    for m in range(1,129):
        k=0
        blocks=[]
        for j in range(7,-1,-1):
            if (m>>j)&1:
                length=2**j
                check(k%length==0,'block alignment')
                blocks.append(list(range(k,k+length)))
                k+=length
        check(sum(blocks,[])==list(range(m)),'prefix partition')
    return 'two conjugate sides, prime-power factor, lag transform and dyadic partition'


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
        ('wrong main frequency','z*F(l-j)','z*F(j-l)'),
        ('drop opposite frequency','+z.conjugate()*F(-l-j)','+0'),
        ('power cancellation lost','l/(2*k)*(z*F','l/2*(z*F'),
        ('wrong lag','F(k-r).conjugate()','F(k+r).conjugate()'),
        ('miss first sample','list(range(k,k+length))','list(range(k+1,k+length))'),
    ])
    print('PASS CP-W2-102 finite controls')
