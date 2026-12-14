"""CP-W2-121. Exact band norms and a signed, small finite Fourier model."""
from collections import defaultdict
from cmath import exp, pi
from fractions import Fraction as Q
from math import factorial
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def mul(a,b):
    c=defaultdict(Q)
    for s,x in a.items():
        for t,y in b.items():
            c[s*t]+=x*y
    return {k:v for k,v in c.items() if v}


def series(a,r):
    c=defaultdict(Q)
    p={Q(1):Q(1)}
    for j in range(r+1):
        for k,v in p.items():
            c[k]+=v/factorial(j)
        p=mul(p,a)
    return c,p


def norm(a):
    return sum(x*x for x in a.values())


def mod(a,m):
    c=defaultdict(Q)
    for f,v in a.items():
        c[f.numerator*pow(f.denominator,-1,m)%m]+=v
    return c


def phase(data):
    d={}
    for p,a in data:
        d[Q(p)]=-a
        d[Q(1,p)]=a
    return d


def verify():
    # Two signed phases, including the second power of 2.
    a=phase([(2,Q(1,3)),(4,Q(-1,5)),(3,Q(1,9))])
    b=phase([(5,Q(1,4))])
    A,E=series(a,2)
    B,F=series(b,1)
    poly=mul(A,B)
    for f,g in [(A,B),(A,F),(E,B)]:
        h=mul(f,g)
        check(norm(h)==norm(f)*norm(g),'Haar product')
        check(norm(mod(h,65537))==norm(h),'unaliased band norm')
    check(norm(mod(poly,13))!=norm(poly),'small modulus alias')
    check(max(max(k.numerator,k.denominator) for k in poly)==80,'power support')
    m=257
    logs={pow(3,j,m):j for j in range(m-1)}
    check(len(logs)==m-1,'unit parametrization')
    def ev(c,j):
        return sum(float(x)*exp(2j*pi*((j*logs[u])%(m-1))/(m-1))
                   for u,x in mod(c,m).items())
    err=0
    corr=0j
    pred=0j
    for j in range(2,m-1,2):
        z=exp(ev(a,j)+ev(b,j))
        p=ev(poly,j)
        x=exp(2j*pi*((j*logs[2])%(m-1))/(m-1))
        y=exp(2j*pi*((j*logs[5])%(m-1))/(m-1))
        actual=exp(-2j*((x/3-x**2/5+exp(2j*pi*j/(m-1))/9+y/4).imag))
        check(abs(z-actual)<2e-13,'low phase sign and powers')
        check(abs(z-p)<=abs(ev(E,j))/6+abs(ev(A,j)*ev(F,j))/2+1e-13,
              'pointwise telescoping')
        err+=abs(z-p)**2
        g=sum(exp(2j*pi*((j*v)%(m-1))/(m-1)+2j*pi*u/m)
              for u,v in logs.items())/m**.5
        corr+=g*g*z
        pred+=g*g*p
    check(abs(corr-pred)/(m-1)<=(err/(m-1))**.5+1e-13,'primitive transfer')
    check(abs(corr)>1e-7,'nonvacuous signed test')
    print('small signed model',corr/(m-1),'polynomial',pred/(m-1))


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

if __name__=='__main__':
    verify()
    mutations('verify',[
        ('wrong low sign','d[Q(p)]=-a','d[Q(p)]=a'),
        ('lost square','(4,Q(-1,5))','(4,Q(0))'),
        ('omitted top degree','range(r+1)','range(r)'),
        ('discard reciprocal','d[Q(1,p)]=a','d[Q(1,p)]=0')])
    print('PASS CP-W2-121 finite controls')
