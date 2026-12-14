#!/usr/bin/env python3
"""CP-W2-076. Shifted inverse product, cancellations and prime power sieve."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import prod, factorial


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def shift():
    order = 32
    length = (1,3,4,5,7)
    a = (2,1,-1,-3,2)
    phase = (1j,0,-1,-1j,1)
    g = (4,1,-2,3,0,1)
    def root(k):
        return 1j**k
    for t in range(4):
        base = [x*z*root(-u*t) for x,z,u in zip(a,phase,length)]
        direct = sum(g[sum(x*r for x,r in zip(bits,length))]*
                     prod(-c for bit,c in zip(bits,base) if bit)
                     for bits in product((0,1),repeat=len(length))
                     if sum(x*r for x,r in zip(bits,length))<len(g))
        # Matched convolution in a group algebra, with no wrap on the length.
        coeff = [0]*order
        coeff[0] = 1
        for c,u in zip(base,length):
            coeff = [x-c*coeff[(j-u)%order] for j,x in enumerate(coeff)]
        check(sum(c*h for c,h in zip(coeff,g))==direct, 'length multiplier')
        for k in range(4):
            shifted = [c*root(k*u) for c,u in zip(base,length)]
            check(prod(1-c for c in shifted)==sum(x*root(j*k) for j,x in enumerate(coeff)),
                  'time shift of squarefree product')
            first = -sum(shifted)
            check(sum(base)+first == sum(c*(1-root(k*u)) for c,u in zip(base,length)),
                  'first log cancellation')
            second = sum(shifted[i]*shifted[j] for i in range(len(base)) for j in range(i))
            check(2*second-first**2==-sum(c*c for c in shifted),'second log coefficient')


def sieve():
    for exponent in (1,2):
        p = (2,3,5,7)
        for c in ((1,-2,3,-1),(1,0,0,0),(0,-1,0,2)):
            old = {1:1}
            for k in range(1,9):
                new = {}
                for u,a in old.items():
                    for q,b in zip(p,c):
                        v = u*q**exponent
                        new[v] = new.get(v,0)+a*b
                old = new
                mass = sum(a*a for a in old.values())
                check(mass<=factorial(k)*sum(b*b for b in c)**k, 'prime factorial bound')
                check(max(old)==max(p)**(k*exponent), 'powered sieve length')
    for n in range(1,20):
        q = F(2)**n
        total = sum(min(F(1),F(2)**(-2*k)*q*q) for k in range(80))
        check(n+1<=total<n+2,'shifted log bands')


def verify():
    shift()
    sieve()
    return 'finite shift convolution, first two log harmonics and powered lengths'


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
        ('lag instead of advance','(j-u)%order','(j+u)%order'),
        ('reverse Fourier phase','c*root(k*u)','c*root(-k*u)'),
        ('double leading harmonic','first = -sum(shifted)','first = -2*sum(shifted)'),
        ('miss quadratic log sign','2*second-first**2','2*second+first**2'),
        ('ignore powered length','v = u*q**exponent','v = u*q'),
        ('discard permutation costs','factorial(k)*sum','sum'),
    ])
    print('PASS CP-W2-076 finite controls')
