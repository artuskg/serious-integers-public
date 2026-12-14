"""CP-W2-117. Projection and partial transport, exact rational finite models."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def inner(u,v):
    return sum(x*y for x,y in zip(u,v))


def orthogonal(v,basis):
    for b in basis:
        z=inner(v,b)/inner(b,b)
        v=[x-z*y for x,y in zip(v,b)]
    return v


def basis(vectors):
    out=[]
    for v in vectors:
        u=orthogonal(v,out)
        if inner(u,u):
            out.append(u)
    return out


def jet(t,k,d):
    return [t**(i-k)/factorial(i-k) if i>=k else F(0) for i in range(d)]


def verify():
    d=7
    nodes=[(F(1,8),2),(F(3,8),1),(F(0),1)]
    U=basis([jet(t,i,d) for t,k in nodes for i in range(k)])
    check(len(U)==4,'jet rank')
    for j in range(-8,9):
        t=F(j,16)
        w=orthogonal(jet(t,0,d),U)
        b=min([F(1)]+[abs(t-c)**(2*k)/factorial(k)**2 for c,k in nodes])
        check(inner(w,w)<=4*b,'distance to jet space')
    # Positive and negative atoms on either side of an interval boundary.
    P=[(F(1,10),3),(F(3,5),4),(F(9,10),5)]
    N=[(F(-1,10),2),(F(1,2),5),(F(11,10),4)]
    def f(x):
        return max(F(0), min(x,1-x))**2
    z=sum(w*f(x) for x,w in P)-sum(w*f(x) for x,w in N)
    for r in product(range(3),repeat=3):
        plus=sum((w-c)*f(x) for (x,w),c in zip(P,r))
        minus=sum((w-c)*f(x) for (x,w),c in zip(N,r))
        C=0
        for ((x,_),(y,_),c) in zip(P,N,r):
            if 0<x<1 or 0<y<1:
                C += c*min(1,abs(x-y))
        check(z<=plus+C and -z<=minus+C,'both signs of residual cost')
        delta=sum(c*(f(x)-f(y)) for ((x,_),(y,_),c) in zip(P,N,r))
        check(z==plus-minus+delta and abs(delta)<=C,'crossing pairs')
    x,y=F(1,4),F(-1,4)
    charge=abs(x-y) if 0<x<1 or 0<y<1 else F(0)
    check(charge==F(1,2) and f(x)>f(y),'boundary accounting')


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
    verify()
    mutations('verify',[
        ('project values only','for i in range(k)]','for i in range(1)]'),
        ('wrong Taylor allowance','factorial(k)**2','factorial(k+4)**2'),
        ('omit crossing pairs','if 0<x<1 or 0<y<1:', 'if 0<x<1 and 0<y<1:'),
        ('wrong residual','plus-minus+delta','plus-minus-delta')])
    print('PASS CP-W2-117 exact projection and transport')
