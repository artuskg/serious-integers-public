#!/usr/bin/env python3
"""CP-W2-092. Formal inverse, diagonal cancellation and shift cost."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def ratio(a,b,x,y,K):
    den=[1]
    for k in range(1,K+1):
        den.append(sum(a**i*b**(k-i) for i in range(k+1))*x**k)
    num=[1,-(a+b)*y,a*b*y*y]
    return [sum(num[i]*den[k-i] for i in range(min(2,k)+1))
            for k in range(K+1)]


def verify():
    K=8
    for a,b in ((1,1),(1,-1),(1,0),(1j,-1),(0,0)):
        for x,y in product((F(1,3),F(-1,3),1j/4,0),repeat=2):
            if (isinstance(a,complex) or isinstance(b,complex)) and (type(x)==F or type(y)==F):
                continue
            if (type(x)==F and isinstance(y,complex)) or (type(y)==F and isinstance(x,complex)):
                continue
            D=ratio(a,b,x,y,K)
            check(D[0]==1,'constant')
            if x==y:
                check(not any(D[1:]),'two-sided exact cancellation')
            check(D[1]==(a+b)*(x-y),'shift sign')
            # Multiply the computed series by both original denominator factors.
            back=[sum(D[k-j]*v for j,v in enumerate((1,-(a+b)*x,a*b*x*x)) if k>=j)
                  for k in range(K+1)]
            check(back==[1,-(a+b)*y,a*b*y*y]+[0]*(K-2),'series division')
            for k in range(1,K+1):
                check(abs(D[k])<=4*k*abs(x-y)*max(abs(x),abs(y))**(k-1)+1e-14,
                      'local first difference')
    # Independent product norm and the nonconstant projection.
    factors=[ratio(1,-1,F(1,3),F(-1,3),4),ratio(1,0,F(1,4),F(-1,4),4),
             ratio(1,1,F(1,5),F(-1,5),4)]
    direct=sum((x*y*z)**2 for x,y,z in product(*factors)
               if (x,y,z)!=(1,1,1))
    factored=F(1)
    for terms in factors:
        factored*=1+sum(t*t for t in terms[1:])
    check(factored-1==direct,'subtract joint constant')
    return 'both inverse roots, vanishing factors, signed shifts and product norm'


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
        ('omit inverse square','num=[1,-(a+b)*y,a*b*y*y]','num=[1,-(a+b)*y,0]'),
        ('swap shift sign','num=[1,-(a+b)*y,a*b*y*y]','num=[1,(a+b)*y,a*b*y*y]'),
        ('shift only numerator','for i in range(k+1))*x**k','for i in range(k+1))*y**k'),
        ('lose constant projection','factored-1==direct','factored==direct'),
    ])
    print('PASS CP-W2-092 finite controls')
