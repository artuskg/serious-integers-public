#!/usr/bin/env python3
"""CP-W2-091. Energy covariance and rough multiplicative coincidences."""
from collections import defaultdict
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def verify():
    # Integer exponents in the torus, quarter turns for the shift only.
    slots=[(1,(0,0,0),1),(2,(1,0,0),2+1j),(3,(0,1,0),-1j),
           (4,(2,0,0),-1+1j),(5,(0,0,1),1),(6,(1,1,0),1-2j),
           (10,(1,0,1),3j),(15,(0,1,1),-2),(25,(0,0,2),-1)]
    def u(n):
        return sum(a*b for a,b in zip(n[1],(1,2,3)))
    def wave(n,j):
        return n[2]*1j**(-u(n)*j)
    mean=sum((n[2]*n[2].conjugate()).real for n in slots)
    for J in (1,2,3,4,7):
        analytic=0
        for j,k in product(range(1,J+1),repeat=2):
            pairs=defaultdict(complex)
            for a,b in product(slots,repeat=2):
                pairs[a[0]*b[0]]+=wave(a,j)*wave(b,k)
            analytic+=sum(a*a.conjugate() for a in pairs.values())
        # Independently collect the Laurent coefficients of the energy.
        energy=defaultdict(complex)
        for a,b in product(slots,repeat=2):
            key=tuple(x-y for x,y in zip(a[1],b[1]))
            for j in range(1,J+1):
                energy[key]+=wave(a,j)*wave(b,j).conjugate()
        check(energy[(0,0,0)]==J*mean,'constant energy')
        energy[(0,0,0)]-=J*mean
        variance=sum(z*z.conjugate() for z in energy.values())
        check(analytic-J**2*mean**2==variance,'analytic squares yield centered variance')
        kernel=0
        for a,b,c,d in product(slots,repeat=4):
            if a[0]*c[0]!=b[0]*d[0] or a[0]==b[0]:
                continue
            gap=u(a)-u(b)
            check(u(c)-u(d)==-gap,'matched opposing gaps')
            K=sum(1j**(-j*gap) for j in range(1,J+1))
            kernel+=a[2]*c[2]*(b[2]*d[2]).conjugate()*K*K.conjugate()
        check(kernel==variance,'squared translation kernel')
    return 'analytic product Gram, Laurent subtraction and matched gap kernel'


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
        ('additive matching','pairs[a[0]*b[0]]','pairs[a[0]+b[0]]'),
        ('wrong second shift','wave(a,j)*wave(b,k)','wave(a,j)*wave(b,j)'),
        ('single kernel','K*K.conjugate()','K'),
        ('wrong pairing','or a[0]==b[0]', 'or a[0]==c[0]'),
        ('wrong centering','analytic-J**2*mean**2','analytic-J*mean**2'),
    ])
    print('PASS CP-W2-091 finite controls')
