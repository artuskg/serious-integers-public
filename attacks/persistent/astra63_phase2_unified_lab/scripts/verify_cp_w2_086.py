#!/usr/bin/env python3
"""CP-W2-086. Weighted configurations, grid error, centered phase."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def clipping():
    # Exact atomic example of weighted local mass at widely separated sites.
    sites = {-1:1, 2:3, 3:1, -255:50, 65535:5000}
    def budget(x):
        if abs(x) in (255,65535):
            return F(1,2**(9 if abs(x)==255 else 18))
        return F(1,1+abs(x))
    D = sum(n*budget(x) for x,n in sites.items())
    for r in [4,12,24,100]:
        count = sum(n for x,n in sites.items() if abs(x)<=r)
        check(count<=(1+r)**2*D,'clipped count')
        for v in range(-2,3):
            cdf = lambda z:1-F(1,2*(1+z)**4) if z>=0 else F(1,2*(1-z)**4)
            full = sum(n*cdf(v-x) for x,n in sites.items())
            kept = sum(n*cdf(v-x) for x,n in sites.items() if abs(x)<=r)
            turns = sum(n for x,n in sites.items() if x < -r)
            check(abs(full-kept-turns)<=F(16)*D/(1+r)**2,'left tail modulo one')
            check(abs(full-kept)>10,'unwrapped error can be large')


def grid():
    # Piecewise-linear real profiles on a fixed window in scaled height.
    def value(c,x):
        return max(F(0),1-abs(x-c))
    for c in [F(-4,3),F(1,7),F(0),F(10,9)]:
        for n in (17,32,57):
            points = [-3+F(j*6,n) for j in range(n+1)]
            near = max(value(c,x) for x in points)
            check(1-near<=F(3,n),'half mesh bound')


def increments():
    labels = [(2,1j),(3,-1),(4,2j),(5,2),(7,1)]
    for v,t,j in product(range(4),range(4),range(4)):
        phase = lambda t:sum(a*1j**(-t*p) for p,a in labels)
        before = phase(t)
        inc = sum(a*1j**(-t*p)*(1j**(-v*p)-1) for p,a in labels)
        check(before+inc==phase(t+v),'first prime increment sign')
        q = (j,-j)
        centered = q[0]*before+q[1]*phase(t+v)
        check(centered==q[1]*inc,'balanced phase cancellation')
    for k in range(1,15):
        coeff = F(1,2**k)
        check(sum(F(1,2**(2*j)) for j in range(k,50)) <= 2*coeff**2,
              'small frequency squared error')


def verify():
    clipping()
    grid()
    increments()
    return 'weighted clipping through full turns, mesh loss and prime differences'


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
        ('skip full turns','full-kept-turns','full-kept'),
        ('drop grid edge points','j in range(n+1)','j in range(0,n+1,5)'),
        ('conjugate increments','1j**(-v*p)-1','1j**(v*p)-1'),
        ('remove reference','before+inc==phase(t+v)','inc==phase(t+v)'),
        ('lose a low power','2**(2*j)','2**j'),
    ])
    print('PASS CP-W2-086 finite controls')
