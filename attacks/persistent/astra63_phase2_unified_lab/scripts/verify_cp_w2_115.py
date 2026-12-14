"""CP-W2-115. Complex filter sign and lag normalization on finite Fourier models."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def mul(a,b):
    x,y=a
    u,v=b
    return x*u-y*v,x*v+y*u


def conj(z):
    return (z[0],-z[1])


def root(j):
    return [(1,0),(0,1),(-1,0),(0,-1)][j%4]


def total(values):
    z=(0,0)
    for v in values:
        z=add(z,v)
    return z


def transform(q,k):
    return total(mul((v,0),root(-k*j)) for j,v in enumerate(q))


def verify():
    q=(3,1,-2,-1)
    seen=False
    for t,k in product(range(4),repeat=2):
        z=total(mul((q[(t-j)%4],0),root(-k*j)) for j in range(4))
        check(z==mul(root(-k*t),transform(q,-k)), 'reversal for nonsymmetric filters')
        seen |= z!=mul(root(-k*t),transform(q,k))
    check(seen, 'orientation visible')
    for lag,s,t in product(range(-3,4),range(2),range(2)):
        for u in range(4):
            a=mul((q[u],0),root(s*u))
            b=mul((q[(u+lag)%4],0),root(t*(u+lag)))
            z=mul(a,conj(b))
            model=mul((q[u]*q[(u+lag)%4],0),root((s-t)*u-t*lag))
            check(z==model,'lag phase')
    # l^2 scales with summable lag weights.
    for n in (4,17,60):
        m=[[F(1,(1+abs(i-j))**3) for i in range(n)] for j in range(n)]
        check(sum(z*z for row in m for z in row)<=2*n,'lag energy')
    # Prefix projections can be much larger than the full projection.
    rows=[[1,-1,2,-2],[-2,2,-1,1]]
    z=[1,-1]
    partial=[sum(a*sum(row[:m]) for a,row in zip(z,rows)) for m in range(5)]
    check(max(map(abs,partial))==3 and partial[-1]==0, 'prefix direction')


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
    mutations('verify', [
        ('forget reversal', 'transform(q,-k)', 'transform(q,k)'),
        ('drop conjugate', 'mul(a,conj(b))', 'mul(a,b)'),
        ('drop lag phase', '(s-t)*u-t*lag','(s-t)*u'),
        ('nonsummable lags', '(1+abs(i-j))**3','1')])
    print('PASS CP-W2-115 directional finite controls')
