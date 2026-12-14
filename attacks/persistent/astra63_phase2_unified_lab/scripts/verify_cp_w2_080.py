#!/usr/bin/env python3
"""CP-W2-080. Affine branch gauge and the one-sided kernel jet."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]


def scale(c,z):
    return c*z[0],c*z[1]


def jets():
    # Positive half-axis coefficients of a real function, at shifted centers.
    phase = [(1,0),(0,1),(-1,0),(0,-1)]
    data = [(F(1,2),F(2,3)),(F(-2,5),F(1,3)),(F(2,7),F(-5,6))]
    for t in range(4):
        c = [mul(z,phase[(-j*t)%4]) for j,z in enumerate(data,1)]
        for n in [-11,0,4]:
            # A branch label adds n whole turns in half-turn units.
            h = F(3,2)+n
            raw = [(F(0),-h)]+[(F(0),F(0))]*6
            for j,z in enumerate(c,1):
                for k in range(len(raw)):
                    coeff = F((-j)**k,factorial(k))
                    raw[k] = add(raw[k],scale(coeff,mul((0,-2),z)))
            real0 = raw[0][0]
            real1 = -raw[1][1]
            corr = [(real0,-n),(0,-real1)]+[(0,0)]*5
            after = [add(z,scale(-1,u)) for z,u in zip(raw,corr)]
            val = F(3,2)+2*sum(z[0] for z in c)
            deriv = 2*sum(j*z[1] for j,z in enumerate(c,1))
            check(after[0]==(0,-val),'normalized argument')
            check(after[1]==(-deriv,0),'normalized linear term')
            for k in range(2,len(raw)):
                expected = (F(0),F(0))
                for j,z in enumerate(c,1):
                    expected = add(expected,scale(F((-j)**k,factorial(k)),z))
                check(after[k]==mul((0,-2),expected),'one-sided remainder')
            for v in [(F(2),F(3)),(F(-1),F(1,2))]:
                gauge = lambda w:add((real0,0),mul((0,-real1),w))
                plus = gauge(v)
                minus = gauge((-v[0],v[1]))
                check(plus==(minus[0],-minus[1]),'reflected gauge')


def tails():
    # Scaled dyadic integrals for exponent 9/8 and cubic kernel decay.
    total = 0
    for k in range(1,17):
        length = 2**(8*k)
        cost = F(length*2**(9*k),length**3)
        check(cost==F(1,2**(7*k)), 'summable remainder mass')
        total += cost
    check(total<F(1,127),'dyadic tail')
    # A linear subtraction is necessary for the chosen weighted control.
    check(F(2**(8*4)*2**(9*4),2**(16*4))>1,'quadratic decay is insufficient')


def verify():
    jets()
    tails()
    return 'rational boundary jets, reflection gauge and scaled integral powers'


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
    mutations('verify', [
        ('wrong lift','(real0,-n)','(real0,n)'),
        ('drop real slope','(0,-real1)]+','(0,0)]+'),
        ('wrong projection','mul((0,-2),z)','mul((0,2),z)'),
        ('non-reflected gauge','mul((0,-real1),w)','mul((real1,0),w)'),
        ('drop one decay power','length**3','length**2'),
    ])
    print('PASS CP-W2-080 finite controls')
