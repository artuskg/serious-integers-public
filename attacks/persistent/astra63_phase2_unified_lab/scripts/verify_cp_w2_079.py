#!/usr/bin/env python3
"""CP-W2-079. First powers, prime square bins, sign and aperture controls."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def mul(a,b):
    x,y,z,w = a
    r,s,t,u = b
    return (x*r+y*t,x*s+y*u,z*r+w*t,z*s+w*u)


def reciprocity():
    # w_N gamma(z) with z=a/m+iy equals b/m + i/(N m^2 y).
    from math import gcd
    for N,m in product((1,2,5),(3,7,8,11)):
        if gcd(m,N)>1:
            continue
        for a in range(1,m):
            if gcd(a,m)>1:
                continue
            b = -pow(N*a,-1,m)%m
            d = (1+N*a*b)//m
            mat = mul((0,-1,N,0),(m,-a,-N*b,d))
            ans = mul(mat,(1,F(a,m),0,1))
            check(ans==(N*b,-F(1,m),N*m,0),'matched additive reciprocity')
            check(d*m%m==0 and d*m%N==1%N, 'character conversion')


def classes():
    # Exact discrete nonnegative unit-mass test on scaled ordinates, with
    # collisions and pole positions that need not be individual maxima.
    h = {-2:1,-1:4,0:6,1:4,2:1}
    for scale in (1,3,8,31):
        for gap in (1,2,3):
            for a in ({0:-2,gap:1},{-gap:1,0:-1,gap:-1},{0:-3,gap:2}):
                support = {scale*p+j for p,n in a.items() if n<0 for j in h}
                # Exterior atoms are outside the enlarged negative support.
                others = {1000:5,-1000:2}
                values = {x:-sum(n*h.get(x-scale*p,0) for p,n in {**a,**others}.items())
                           for x in support}
                check(sum(values.values())>=16, 'integrated deficit')
                check(max(values.values())>=F(16,len(support)), 'surplus from deficit')
                log_conductor = F(3,2)
                Y = 8*scale
                tv = [log_conductor/Y + F(v,16) for v in values.values()]
                check(max(tv)>log_conductor/Y, 'one sided first-power sign')


def frequencies():
    # Product of the real divisor polynomial with a nonnegative smoothing.
    for n in (7,11,19):
        k = [1]*(n+1)
        auto = {j:sum(k[i]*k[i+j] for i in range(n+1-j)) for j in range(n+1)}
        check(auto[0]==n+1 and auto[n]==1, 'aperture normalization')
        # Smooth majorant of unit intervals by the reciprocal square decay
        # of their frequency gap. Keeping coincident bins is essential.
        weights = [1+(j%3) for j in range(n)]
        mass = sum(F(x*y,1+(j-i)**2) for i,x in enumerate(weights)
                   for j,y in enumerate(weights))
        check(mass>=sum(x*x for x in weights),'diagonal bin')
        check(mass<=5*sum(x*x for x in weights),'prime square energy')
        # Orthogonality of the signed power sum at the linear harmonic.
        for a,b in product((1,1j,-1,-1j), repeat=2):
            for j in range(1,7):
                traces = [a**r+b**r for r in range(1,7)]
                deriv = sum(traces[k-1]*sum(a**h*b**(j-k-h) for h in range(j-k+1))
                            for k in range(1,j+1))
                check(deriv==j*sum(a**h*b**(j-h) for h in range(j+1)),
                      'logarithmic derivative powers')


def verify():
    reciprocity()
    classes()
    frequencies()
    return 'Fricke lifts, integrated local deficit, signed overshoot and square bins'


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
        ('opposite modular inverse','-pow(N*a,-1,m)%m','pow(N*a,-1,m)%m'),
        ('reverse prime inequality','log_conductor/Y + F(v,16)','log_conductor/Y - F(abs(v),16)'),
        ('lose order multiplicities','n*h.get(x-scale*p,0)','(1 if n>0 else -1)*h.get(x-scale*p,0)'),
        ('drop diagonal frequency bins','1+(j-i)**2','100+(j-i)**2'),
        ('retain exponent as divisor','traces[k-1]*sum','traces[k-1]/k*sum'),
    ])
    print('PASS CP-W2-079 finite controls')
