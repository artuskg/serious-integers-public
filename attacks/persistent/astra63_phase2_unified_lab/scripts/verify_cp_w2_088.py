#!/usr/bin/env python3
"""CP-W2-088. Fourier witness, balanced and unbalanced powers on a finite torus."""
from itertools import product
from fractions import Fraction as F
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def expansion():
    # Quarter-turn coordinates for root, phase and local increments.
    primes = [(1,1j),(2,2),(3,-1j),(5,1)]
    grid = (1,2,3)
    for m,t,w in product((0,1,2),range(4),range(4)):
        label = lambda u:sum(c*1j**(-u*p) for p,c in primes)
        def phase(u):
            return 1j**(m*u-w+int(label(u).imag))
        z = phase(t)
        X = [phase(t+v)/z for v in grid]
        for n in ((-1,0,1), (2,1,0), (0,-3,1), (0,0,0)):
            for center in (0,1):
                actual = z**center
                for x,j in zip(X,n):
                    actual *= x**j
                def kernel(k):
                    return center+sum(j*(1j**(-k*v)-1) for j,v in zip(n,grid))
                check(kernel(0)==center,'zero frequency of label kernel')
                signed = sum(c*1j**(-t*p)*kernel(p) for p,c in primes)
                drift = m*(center*t+sum(x*y for x,y in zip(grid,n)))
                expected = 1j**(drift-center*w+int(signed.imag))
                check(actual==expected,'center and increment expansion')


def detector():
    # Fejer average on a four-element torus; the weights are exactly rational.
    values = [[0,1,1,0], [0,1,0,1], [0,0,0,0], [1,1,1,1]]
    # Build a new detector from chordal costs rather than hard anchor decisions.
    for j in range(4):
        values[0][j] = F(2-int(2*(1j**j).real),4)
        values[1][j] = F(2-int(2*(1j**(j-1)).real),4)
    weight = [F(1,2),F(1,4),0,F(1,4)]
    for x in range(4):
        p = [sum(weight[k]*values[(x-k)%4][j] for k in range(4)) for j in range(4)]
        check(all(0<=a<=1 for a in p),'positive smoothing')
        check(sum((-1)**j*p[j] for j in range(4))==0,'no second center harmonic')
        check(p[0]+p[2]==p[1]+p[3],'opposite-center identity')


def verify():
    expansion()
    detector()
    return 'diagonal increments, conductor and sole root exponent, positive smoothing'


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
        ('conjugate Gauss orientation','drift-center*w','drift+center*w'),
        ('remove centered difference','1j**(-k*v)-1','1j**(-k*v)'),
        ('forget near-height drift','m*(center*t+sum(x*y for x,y in zip(grid,n)))',
            'm*center*t'),
        ('wrong prime sign','1j**(-t*p)*kernel(p)','1j**(t*p)*kernel(p)'),
        ('second anchor harmonic','(1j**(j-1)).real','(1j**(2*j)).real'),
    ])
    print('PASS CP-W2-088 finite controls')
