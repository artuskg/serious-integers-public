"""CP-W2-113. Exact cyclic sampling and cutoff controls."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def mul(a,b):
    x,y=a
    u,v=b
    return x*u-y*v,x*v+y*u


def dot(xs,ys):
    z=(0,0)
    for a,b in zip(xs,ys):
        z=add(z,mul(a,b))
    return z


def square(a):
    return a[0]**2+a[1]**2


def samples(coeff,mult):
    roots=[(1,0),(0,1),(-1,0),(0,-1)]
    return [dot(coeff,[mul((mult[k],0),roots[-j*k%4]) for k in range(4)])
            for j in range(4)]


def verify():
    q=[F(1),F(3,4),F(0),F(3,4)]
    r=[F(0),F(1,2),F(0),F(1,2)]
    for t in product(range(-2,3),repeat=4):
        # positive-exponent moments of a real signed measure
        a=samples([(z,0) for z in t],[1,1,1,1])
        b=[(x,-y) for x,y in a]
        for weight in (q,r):
            z=samples(b,weight)
            check(sum(map(square,z))==4*sum(square(u)*w*w for u,w in zip(b,weight)),
                  'cyclic Parseval')
            check(all(y==0 for x,y in z),'real samples')
            kernel=samples([(1,0)]*4,weight)
            check([x for x,y in z]==[sum(t[i]*kernel[(j-i)%4][0] for i in range(4))
                                      for j in range(4)], 'signed convolution')
    check(samples([(4,0),(0,0),(0,0),(0,0)],r)==[(0,0)]*4,'carrier cancellation')
    # Every intersection of the two cutoffs is an initial segment at fixed power.
    primes=[2,3,5,7,11,13,17,19]
    for k in range(1,8):
        for u in (1,3,7,13,19):
            for v in (3,11,36,64,257,10000):
                a=[p for p in primes if p<=u and p**k<=v]
                check(a==primes[:len(a)], 'intersected prefixes')
    check(F(2*4,32)<1 and F(5,8)*F(4,32)<1,'frequency margin')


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
        ('lost conjugate','b=[(x,-y)','b=[(x,y)'),
        ('carrier leakage','r=[F(0),F(1,2)','r=[F(1),F(1,2)'),
        ('wrong Parseval normalization','==4*sum(square(u)', '==2*sum(square(u)'),
        ('suffix substituted','p<=u and p**k<=v','p>=u and p**k<=v')])
    print('PASS CP-W2-113 exact sampling models')
