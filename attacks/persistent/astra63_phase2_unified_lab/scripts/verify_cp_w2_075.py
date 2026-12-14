#!/usr/bin/env python3
"""CP-W2-075. Rational periodic divisor-to-log and soft crossing checks."""
from fractions import Fraction as F
from collections import Counter
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def scale(t, a):
    return (t*a[0], t*a[1])


def complex_mul(a,b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def formal_log(r, factors, n):
    # Actual Taylor series of the finite rational quotient at zero.
    one = (F(1), F(0))
    zero = (F(0), F(0))
    coeff = [one]+[zero]*n
    for theta, order in factors:
        a = scale(r, root(theta))
        for _ in range(abs(order)):
            if order > 0:
                for k in range(n,0,-1):
                    coeff[k] = add(coeff[k], scale(-1,complex_mul(a,coeff[k-1])))
            else:
                for k in range(1,n+1):
                    coeff[k] = add(coeff[k], complex_mul(a,coeff[k-1]))
    logf = [zero]*(n+1)
    for k in range(1,n+1):
        term = scale(k,coeff[k])
        for j in range(1,k):
            term = add(term, scale(-j,complex_mul(logf[j],coeff[k-j])))
        logf[k] = scale(F(1,k),term)
    return logf


def root(k):
    return ((1,0),(0,1),(-1,0),(0,-1))[k%4]


def frequency_test():
    factors = [(1,4), (1,-3), (2,3), (0,-2), (3,-1), (0,1)]
    div = Counter()
    for theta, order in factors:
        div[theta] += order
    degree = sum(div.values())
    check(F(sum(div.values()),2)-F(degree,2)==0, 'phase constant cancellation')
    for r in (F(1,3), F(5,7)):
        logf = formal_log(r, factors, 13)
        for j in range(1,len(logf)):
            cutoff = max(0,min(1,F(9-j,5)))
            phase = (F(0), F(0))
            for theta, order in div.items():
                phase = add(phase, scale(F(order,2),root(j*theta)))
            high = scale(-(1-cutoff)*r**j/j, phase)
            low = scale(F(cutoff,2), logf[j])
            check(add(low,high)==scale(F(1,2),logf[j]), 'real log Fourier half')
            imag = complex_mul((0,-F(1,2)),logf[j])
            check(complex_mul((0,-j),imag)==scale(r**j,phase), 'boundary phase jump')


def crossing_test():
    # Each candidate uses the envelope of the whole signed support.
    for atoms in [
        {-9:-1, -7:2, -6:-3, 0:1, 1:4, 6:-7, 7:9, 8:-1, 10:1, 11:4, 17:-2},
        {j:(-1)**j*(1+j%3) for j in range(1,68)},
    ]:
        for T in (4,9,17):
            for sign in (-1,1):
                costs = {}
                budget = sum(F(abs(m),1+abs(x)) for x,m in atoms.items())
                for j in range(T,2*T):
                    v = sign*F(2*j+1,2)
                    costs[v] = sum(F(abs(m),1)/(1+abs(x-v))**4 for x,m in atoms.items())
                check(sum(costs.values()) <= 10*T*budget, 'crossing average')
                good = min(costs,key=costs.get)
                check(costs[good]<=10*budget, 'crossing selection')
                check(all(abs(good-x)>=F(1,2) for x in atoms), 'atom clearance')


def verify():
    frequency_test()
    crossing_test()
    return 'signed periodic quotient on both Fourier components and averaged crossings'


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
        ('absolute divisor', 'div[theta] += order', 'div[theta] += abs(order)'),
        ('opposite phase', 'root(j*theta)', 'root(-j*theta)'),
        ('flip high frequencies', '-(1-cutoff)*r**j/j', '(1-cutoff)*r**j/j'),
        ('miss regular phase', '-F(degree,2)', '+F(degree,2)'),
        ('put crossing on atom', 'sign*F(2*j+1,2)', 'sign*j'),
    ])
    print('PASS CP-W2-075 finite controls')
