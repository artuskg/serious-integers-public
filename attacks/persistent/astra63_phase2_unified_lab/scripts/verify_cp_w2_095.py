#!/usr/bin/env python3
"""CP-W2-095. Bounded predictor with a weighted discrepancy identity."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]


def conj(a):
    return a[0],-a[1]


def norm(a):
    return mul(a,conj(a))[0]


def scale(t,a):
    return t*a[0],t*a[1]


def verify():
    roots=[(1,0),(0,1),(-1,0),(F(3,5),F(-4,5))]
    signals=[[(2,1),(0,0),(-1,2)],[(0,0),(0,0),(0,0)],[(0,0),(2,1),(1,0)]]
    weights=[F(1,2),F(1,4),F(1,8)]
    for z,A,noise,ridge in product(roots,signals,((0,0),(1,-1)),(0,F(1,16))):
        B=[mul(z,a) for a in A]
        B[0]=add(B[0],noise)
        den=ridge
        num=(0,0)
        target=ridge
        for w,a,b in zip(weights,A,B):
            den+=w*(norm(a)+norm(b))
            num=add(num,scale(2*w,mul(conj(a),b)))
            target+=w*norm(add(mul(z,a),scale(-1,b)))
        prediction=scale(F(1,den),num) if den else (0,0)
        check(norm(prediction)<=1,'disk')
        loss=1-mul(conj(z),prediction)[0]
        check(loss*den==target,'residual identity')
        check(loss*den>=weights[0]*norm(noise),'retained first shift')
        if den and noise==(0,0) and not ridge:
            check(prediction==z,'exact matching')
        if not den:
            check(loss==1,'zero extension')
    return 'exact weighted projection, residual, disk bound and absent input'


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
        ('incorrect conjugation','mul(conj(a),b)','mul(a,conj(b))'),
        ('halve numerator','scale(2*w,mul','scale(w,mul'),
        ('forget regularizer','den=ridge','den=0'),
        ('asymmetric norm','w*(norm(a)+norm(b))','w*(2*norm(a))'),
        ('unit for no anchor','if den else (0,0)','if den else (1,0)'),
    ])
    print('PASS CP-W2-095 finite controls')
