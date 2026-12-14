"""CP-W2-124. Rational interpolation, analytic remainder and taper tests."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def interp(x,j,r):
    return sum(t**r*prod((j-s)/(t-s) for s in x if t!=s) for t in x)


def verify():
    for J,N in [(4,5),(7,9),(3,13)]:
        x=[Q(2*t+1,3*N) for t in range(N)]
        R=8*J
        for j in [1,J]:
            for r in range(N+8):
                I=interp(x,j,r)
                if r<N:
                    check(I==j**r,'exact node reproduction')
                else:
                    bound=Q(2*R**r)*Q(2,7)**N
                    check(abs(I-j**r)<=bound,'analytic contour error')
            # Extremal signs of values on the nodes attain this amplification.
            gain=sum(abs(prod((j-s)/(t-s) for s in x if t!=s)) for t in x)
            check(1<gain<=N*(8*J*N)**(N-1),'separation bound')
            check(gain==abs(sum((-1)**k*prod((j-s)/(t-s) for s in x if t!=s)
                               for k,t in enumerate(x))),'adversarial signed data')
    # A local inverse with equal and unequal twists, using a formal variable.
    for a,b,u,v in product([-1,0,1],[-1,0,1],[Q(-1),Q(1)],[Q(-1),Q(1)]):
        base=[sum(a**j*b**(k-j) for j in range(k+1))*v**k for k in range(10)]
        inv=[1,-(a+b)*u,a*b*u*u]
        for k in range(1,len(base)):
            val=sum(inv[h]*base[k-h] for h in range(min(k,2)+1))
            check(abs(val)<=2*k*abs(u-v),'local taper first difference')
    # Verify powers of a normalized base cancel under translation only by
    # accounting for the ratio of the two bases.
    g=Q(1,2**20)
    for c,d in [(Q(17,3),Q(4,7)),(Q(23,11),Q(7,19))]:
        check(g/c==(g/d)*(d/c),'base point transfer')
    print('finite monomial contour tests and signed Lagrange extrema passed')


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
        ('wrong interpolation point','t**r*prod((j-s)','t**r*prod((j+s)'),
        ('lost inverse quadratic','a*b*u*u','0'),
        ('inverted phase ratio','(g/d)*(d/c)','(g/d)*(c/d)')])
    print('PASS CP-W2-124 finite controls')
