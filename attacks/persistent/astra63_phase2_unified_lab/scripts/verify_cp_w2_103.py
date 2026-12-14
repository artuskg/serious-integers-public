#!/usr/bin/env python3
"""CP-W2-103. Gaussian pairing and collision errors for overlapping prime windows."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    b=[(1,2,-1,1),(0,1,1,-2),(3,1,1,0),(1,-1,2,0)]
    z=list(product((1,1j,-1,-1j),repeat=4))
    def dot(a,c):
        return sum(x*y for x,y in zip(a,c))
    def emit(a,t):
        return dot(a,t)
    for a,c in product(b,repeat=2):
        D=dot(a,a)
        E=dot(c,c)
        G=dot(a,c)
        collision=sum(x*x*y*y for x,y in zip(a,c))
        fourth=sum((emit(a,t)*emit(a,t).conjugate()*
                    emit(c,t)*emit(c,t).conjugate()).real for t in z)/len(z)
        check(fourth==D*E+G**2-collision,'overlap pairing')
        check(sum(emit(a,t)*emit(c,t) for t in z)==0,'nonconjugate covariance')
    # Disjoint flat prime blocks of width w, then normalization by w.
    for w in (2,5,13,31):
        pairs=2*w*(w-1)+w
        check(F(pairs,w*w)==2-F(1,w),'fourth loss')
    for first,last in ((4,9),(10,99)):
        mass=sum(F(1,j) for j in range(first,last+1))
        weights=[F(1,j)/mass for j in range(first,last+1)]
        check(sum(weights)==1,'logarithmic weights')
        x=[(j%5)**2 for j in range(first,last+1)]
        left=mass*sum(v*F(z,j) for j,(v,z) in enumerate(zip(weights,x),first))
        right=sum(F(z,j*j) for j,z in enumerate(x,first))
        check(left==right,'inverse moment energy')
    return 'overlap Gram and collisions, normalized fourth loss and harmonic weights'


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
        ('ignore repeated prime','G**2-collision','G**2'),
        ('omit shifted covariance','D*E+G**2','D*E'),
        ('double-count collision','2*w*(w-1)+w','2*w*w'),
        ('wrong moment exponent','F(z,j*j)','F(z,j)'),
    ])
    print('PASS CP-W2-103 finite controls')
