#!/usr/bin/env python3
"""CP-W2-081. Boundary jumps of the Cauchy integral and grouped clearances."""
from fractions import Fraction as F
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def plus(a,b):
    return a[0]+b[0],a[1]+b[1]


def times(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]


def inv(z):
    h = z[0]**2+z[1]**2
    return F(z[0],h),F(-z[1],h)


def power(z,k):
    if k<0:
        return power(inv(z),-k)
    return (1,0) if not k else times(z,power(z,k-1))


def rational_jumps():
    # r/pi is minus an integer step, zero at both ends.
    end = [-9,-5,1,2,6,9]
    heights = [1,3,2,-2,1]
    z = [0]+heights+[0]
    orders = [b-a for a,b in zip(z,z[1:])]
    check(sum(orders)==0,'exterior level')
    for x in (F(1,2),F(2)):
        for y in range(-6,7):
            block = (1,0)
            for a,b,d in zip(end,end[1:],heights):
                q = times((x,y-a),inv((x,y-b)))
                block = times(block,power(q,d))
            direct = (1,0)
            reflected = (1,0)
            for a,n in zip(end,orders):
                direct = times(direct,power((x,y-a),n))
                reflected = times(reflected,power((-x,a-y),n))
            check(block==direct,'endpoint log integration')
            check(direct==reflected,'reflected exponent')
    for j in range(len(end)-1):
        mid = F(end[j]+end[j+1],2)
        jump = sum(F(n,2)*(1 if mid>a else -1) for n,a in zip(orders,end))
        check(jump==heights[j],'imaginary boundary sign')
    check(orders[1]==2 and orders[3]==-4,'interior multiplicities')


def bounds():
    # The high log gains more than either of the two opposing growth rates.
    beta = F(1,1000)
    plus = 1-3*beta
    minus = 2*(1+beta)-(1-5*beta)
    rate = 1+8*beta
    check(rate>max(plus,minus),'strict exponential gap')
    t = [F(j,20) for j in range(200)]
    atoms = [(F(3,2),5),(F(5,3),8),(F(27,4),2)]
    def budget(v):
        return sum(F(n,1)/(1+abs(v-a))**4 for a,n in atoms)
    good = [v for v in t if 5<=v<10 and budget(v)<1
            and all(abs(v-a)>=F(1,2) for a,n in atoms)]
    check(bool(good) and all(abs(v-F(27,4))>=F(1,2) for v in good),'crossing')


def verify():
    rational_jumps()
    bounds()
    return 'exact signed step endpoints, boundary phase, reflection and contour rates'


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
    mutations('verify',[
        ('reverse step endpoints','power(q,d)','power(q,-d)'),
        ('wrong imaginary boundary','1 if mid>a else -1','-1 if mid>a else 1'),
        ('no conjugation in reflection','(-x,a-y)','(-x,y-a)'),
        ('replace poles by zeros','power((x,y-a),n)','power((x,y-a),abs(n))'),
        ('critical equality','1+8*beta','1+7*beta'),
    ])
    print('PASS CP-W2-081 finite controls')
