#!/usr/bin/env python3
"""CP-W2-094. Circular lift sums and one-sided reconstruction in a finite model."""
from math import sin,cos,pi
from fractions import Fraction as F
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1])


def solve(M,b):
    d=M[0][0]*M[1][1]-M[1][0]*M[0][1]
    check(d!=0,'invertible one-sided system')
    return [(b[0]*M[1][1]-b[1]*M[0][1])/d,(M[0][0]*b[1]-M[1][0]*b[0])/d]


def verify():
    # Positive frequencies modelled by e^{-iu}; h is nonzero at both.
    roots=[(F(3,5),F(-4,5)),(F(-5,13),F(-12,13))]
    labels=[(F(2,3),F(7,4)),(F(-5,3),F(3,8))]
    h=[F(2,5),F(1,6)]
    samples=[]
    odd=[]
    even=[]
    for row in (roots,[mul(z,z) for z in roots]):
        def measured(sign):
            return sum(w*mul(a,(z[0]-1,sign*z[1]))[1] for a,z,w in zip(labels,row,h))
        plus=measured(1)
        minus=measured(-1)
        samples.append(((minus-plus)/2,(minus+plus)/2))
        odd.append([-z[1]*w for z,w in zip(row,h)])
        even.append([(z[0]-1)*w for z,w in zip(row,h)])
    re=solve(odd,[r[0] for r in samples])
    im=solve(even,[r[1] for r in samples])
    check(list(zip(re,im))==labels,'opposed increments separate the labels')
    # Many turns: the sum of short chord projections approximates the lift.
    slope=7*pi
    for m in (32,127,511):
        def phase(t):
            return slope*t+sin(5*t)
        z=[complex(cos(phase(j/m)),sin(phase(j/m))) for j in range(m+1)]
        result=sum((z[j]*z[j-1].conjugate()).imag for j in range(1,m+1))
        deltas=[phase(j/m)-phase((j-1)/m) for j in range(1,m+1)]
        check(abs(result-phase(1))<=sum(x*x for x in deltas)+1e-10,'chordal lift')
        check(abs(result-phase(1))<=(slope+5)**2/m,'mesh cost')
    return 'two signed projections and winding without branch choices'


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
        ('reverse odd part','(minus-plus)/2','(plus-minus)/2'),
        ('drop even subtraction','(z[0]-1)*w','z[0]*w'),
        ('omit h','-z[1]*w','-z[1]'),
        ('reverse chord','z[j]*z[j-1].conjugate()','z[j].conjugate()*z[j-1]'),
        ('read endpoint only','range(1,m+1))','range(m,m+1))'),
    ])
    print('PASS CP-W2-094 finite controls')
