#!/usr/bin/env python3
"""CP-W2-098. Gaussian-kernel covariance identities on complex phase coordinates."""
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    # Haar quarter turns give the exact second covariance used for a circular Gaussian.
    freqs=(1,2,3)
    A=((2,1j,1+1j),(1j,1,-1j))
    vectors=list(product((1,1j,-1,-1j),repeat=3))
    def U(j,v,k):
        phase=1j**(-k*v)
        return phase-1 if j==0 else (-1j*k)**j*phase
    def g(h,v,j):
        return [a*U(j,v,k) for a,k in zip(A[h],freqs)]
    def covariance(x,y):
        return sum(z*w.conjugate() for z,w in zip(x,y))
    def value(x,z):
        return 2*sum(u*v for u,v in zip(x,z)).imag
    for h,l in product((0,1),repeat=2):
        for u,v in product((0,1,2,3),repeat=2):
            for i,j in ((0,0),(1,0),(1,1),(0,2)):
                x,y=g(h,u,i),g(l,v,j)
                empirical=sum(value(x,z)*value(y,z) for z in vectors)/len(vectors)
                check(empirical==2*covariance(x,y).real,'circular covariance')
            for t in (-1,2):
                x=[a-b for a,b in zip(g(h,u+t,0),g(h,t,0))]
                y=[a-b for a,b in zip(g(l,v+t,0),g(l,t,0))]
                check(covariance(x,y)==covariance(g(h,u,0),g(l,v,0)),
                      'stationary increments')
        for v in (0,1,2,3):
            x=g(h,v,1)
            y=[-1j*k*1j**(-k*v)*a for k,a in zip(freqs,A[h])]
            check(x==y,'derivative orientation')
    check(not any(g(0,0,0)),'origin')
    return 'two-coordinate covariance, derivative signs and stationary increments'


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
        ('halve real variance','empirical==2*covariance','empirical==covariance'),
        ('drop subtraction','return phase-1 if','return phase if'),
        ('reverse derivative','else (-1j*k)**j','else (1j*k)**j'),
        ('no conjugation','z*w.conjugate()','z*w'),
    ])
    print('PASS CP-W2-098 finite controls')
