#!/usr/bin/env python3
"""CP-W2-087. Rational rotation, fiber diameter and anchor separation."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def cmul(z,w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def conj(z):
    return z[0], -z[1]


def norm(z):
    return z[0]**2+z[1]**2


def dist(z,w):
    return norm((z[0]-w[0],z[1]-w[1]))


def unit(n):
    v = F(n,8)
    return ((1-v*v)/(1+v*v), 2*v/(1+v*v))


def anchors():
    centers = [unit(n) for n in (-14,-5,0,3,11)]
    small = [unit(n) for n in (F(-1,10),0,F(1,10))]
    for z,anchor,U in product(centers,centers,[(F(3),F(2)),(F(2),F(-1))]):
        V = cmul(cmul(anchor,conj(z)),U)
        W = unit(3)
        wave = cmul(conj(W),V)
        radius = F(1,8)
        if dist(U,V)<1:
            continue
        possible = []
        for x in small+centers:
            a = cmul(anchor,x)
            hypothetical = cmul(W,cmul(z,conj(a)))
            delta = dist(U,cmul(hypothetical,wave))
            rotated = dist(cmul(a,U),cmul(z,V))
            check(delta==rotated,'trial root conjugation')
            if delta<=radius**2:
                possible.append(a)
                check(dist(z,a)*norm(U)>=(1-radius)**2,'anchor gap')
        check(anchor in possible,'genuine compatible center')
        for a,b in product(possible,repeat=2):
            check(dist(a,b)*norm(U)<=4*radius**2,'compatible center diameter')


def partition():
    # Rational detector in the center phase. Averages of chordal costs
    # preserve the first harmonic exactly.
    for z,x,y in product([unit(k) for k in range(4)],repeat=3):
        k = F(2,5)
        p = cmul(z,conj(x))
        q = cmul(z,conj(y))
        score = k*dist(z,x)/4+(1-k)*dist(z,y)/4
        expect = F(1,2)-(k*p[0]+(1-k)*q[0])/2
        check(score==expect,'chordal linear harmonic')
    # A site chosen at a different nominal phase changes the Gauss-root
    # exponent; the ratios of increment samples stay invariant.
    for a,z,x in product([unit(k) for k in (-2,1,3)],repeat=3):
        obs = cmul(z,x)
        rot = cmul(a,conj(z))
        check(cmul(cmul(rot,obs),conj(a))==x,'increment normalization')


def verify():
    anchors()
    partition()
    return 'trial phase orientation, fiber diameter, chordal cost and increments'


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
        ('reverse trial phase','cmul(W,cmul(z,conj(a)))','cmul(W,cmul(a,conj(z)))'),
        ('rotate both waves','dist(cmul(a,U),cmul(z,V))','dist(cmul(a,U),cmul(a,V))'),
        ('any center allowed','delta<=radius**2','delta<=1000'),
        ('wrong chordal sign','F(1,2)-(k*p','F(1,2)+(k*p'),
        ('omit anchor conjugation','cmul(cmul(rot,obs),conj(a))','cmul(cmul(rot,obs),a)'),
    ])
    print('PASS CP-W2-087 finite controls')
