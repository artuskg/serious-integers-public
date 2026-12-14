#!/usr/bin/env python3
"""CP-W2-074. Exact dilation, projection and unfolded-volume checks."""
from itertools import product
from math import prod
from fractions import Fraction as F
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def mul(a,b):
    x, y, z, w = a
    r, s, t, u = b
    return x*r+y*t, x*s+y*u, z*r+w*t, z*s+w*u


def unip(x):
    return (1,x,0,1)


def regular_model():
    # Local full projection and two distinct subspaces of its complement.
    for p in [2,3,5,7]:
        size = p+1
        def dot(x,y):
            return sum(a*b for a,b in zip(x,y))
        # The vectors are right-invariant images at marked directions.
        vectors = [tuple(size*int(i==k)-1 for k in range(size))
                   for i in range(size)]
        for i,u in enumerate(vectors):
            check(sum(u)==0, 'orthogonality to full level')
            for j,v in enumerate(vectors):
                if i==j:
                    continue
                scale = -F(1,p)
                check(dot(u,v)==scale*dot(u,u), 'reversed single mark')
        # Distinct orientations at same support must share a majorant.
        f = tuple((i+1)**2 for i in range(size))
        centered = tuple(x-F(sum(f),size) for x in f)
        for u in vectors:
            check(dot(f,u)**2<=dot(u,u)*dot(centered,centered), 'support majorant')
    for l,h in product((F(1,3),F(4,3),F(5,2)),(F(1,2),F(-2,7))):
        t = (l-1)/h
        u = (1/l-1)/h
        motion = mul(mul(unip(t),(1,0,h,1)),unip(u))
        check(motion==(l,0,h,1/l), 'diagonal weak-limit identity')


def unfold():
    primes = (2,3,5,7)
    lengths = (1,2,3,5)
    coefficients = {p:F((-1)**i,p) for i,p in enumerate(primes)}
    H = prod(1+c*c for c in coefficients.values())
    def shape(x):
        return max(0,8-abs(x))
    def window(x):
        return 1+x+3*x*x
    def opposite(x):
        return 3+x+x**3
    labels = list(product((0,1), repeat=len(primes)))
    for d in (1,2,3,5,6,7,11,14,15,210):
        expected = {}
        actual = {}
        for a,b in product(labels, repeat=2):
            if any(d%p==0 and x!=y for p,x,y in zip(primes,a,b)):
                continue
            n,l = (sum(i*k for i,k in zip(lengths,j)) for j in (a,b))
            r = prod(F(p)**(x-y) for p,x,y in zip(primes,a,b))
            factor = prod((-coefficients[p])**(x+y) for p,x,y in zip(primes,a,b))
            y = 4
            value = H*factor*shape(n)*shape(l)*window(y)*window(y-n+l)*opposite(y)
            expected[r] = expected.get(r,0) + value
        for choices in product((0,1,-1,2), repeat=len(primes)):
            weight = F(1)
            vpos = vneg = lag = frame = support = 0
            R = D = volume = 1
            allowed = True
            for a,p,k in zip(choices,primes,lengths):
                h = coefficients[p]
                weight *= 1+h*h
                if a==0:
                    continue
                if a==2:
                    weight *= h*h
                    vpos += k
                    vneg += k
                    continue
                if d%p==0:
                    allowed = False
                    break
                weight *= -h/(1+F(1,p))
                support += k
                volume *= p+1
                if a==1:
                    vpos += k
                    D *= p
                else:
                    vneg += k
                    R *= p
                lag += a*k
                frame -= a*k
            if not allowed:
                continue
            check(support<=vpos+vneg, 'unfolded support')
            y0 = 4+frame
            # The frame displacement is neutralized by the J translation.
            x = y0+lag
            weight *= F(volume,R*D)
            value = weight*shape(vpos)*shape(vneg)*window(x)*window(x-lag)*opposite(x)
            ratio = F(D,R)
            actual[ratio] = actual.get(ratio,0)+value
        check(actual==expected, 'geometric-to-arithmetic full square')


def verify():
    regular_model()
    unfold()
    return 'finite marked projections, diagonal identity and two signed label lengths'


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
    print('Verified', verify())
    mutations('verify', [
        ('reverse triangular projection', 'scale = -F(1,p)', 'scale = F(1,p)'),
        ('wrong diagonal product', '(1/l-1)/h', '(1-1/l)/h'),
        ('drop projected volume', 'F(volume,R*D)', 'F(1,R*D)'),
        ('use common angular label', 'lag += a*k', 'lag += k'),
        ('charge shared prime at level', 'if a==2:', 'if a==2 and d%p:'),
        ('lose translated cutoff', 'window(x-lag)', 'window(x)'),
    ])
    print('PASS CP-W2-074 finite controls')
