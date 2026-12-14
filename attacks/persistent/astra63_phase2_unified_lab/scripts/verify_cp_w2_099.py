#!/usr/bin/env python3
"""CP-W2-099. Translation identity with adaptive complex weights and edge cost."""
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    path=[0,1,1,3,0,1,2,3,2,2,1,3,2,0,1]
    # Interior test is allowed to read the next increment.
    def X(i):
        return 1j**(path[i])
    def increment(i,d):
        return X(i+d)*X(i).conjugate()
    def F(i):
        return ((1+1j)*increment(i,1)+(1-1j))/4
    N=10
    for k in (-1,1,2):
        for J in (1,2,4):
            for cuts in ((10,10),(3,8),(1,6)):
                B=[1 if t<cuts[0] else (-1j if t<cuts[1] else 1j) for t in range(N)]
                def mask(i):
                    return B[i] if 0<=i<N else 0
                var=sum(abs(mask(i)-mask(i-1)) for i in range(N+1))
                A=[X(t)**k*F(t) for t in range(N+J)]
                direct=sum(B[t]*A[t] for t in range(N))
                translated=0
                norm=0
                for t in range(N):
                    Z=sum(increment(t,j)**k*F(t+j) for j in range(J))
                    check(X(t)**k*Z==sum(A[t+j] for j in range(J)),'cocycle')
                    translated+=B[t]*X(t)**k*Z/J
                    norm+=abs(Z/J)**2
                check(abs(direct-translated)<=var*(J-1)/2+1e-12,'variation cost')
                check(abs(translated)**2<=N*norm+1e-10,'mask elimination')
    # Stationary periodic models give the exact triangular correlation weights.
    z=[1,1j,1,-1,-1j,-1]
    def corr(h):
        return sum(a.conjugate()*z[(i+h)%len(z)] for i,a in enumerate(z))
    for J in (2,3,5):
        lhs=sum(abs(sum(z[(i+j)%len(z)] for j in range(J)))**2 for i in range(len(z)))
        rhs=sum((J-abs(h))*corr(h) for h in range(1-J,J))
        check(abs(lhs-rhs)<1e-11,'triangular count')
    return 'translation cocycle, variation mask, Cauchy bound and triangle weights'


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
        ('reverse increment','X(i+d)*X(i).conjugate()','X(i+d).conjugate()*X(i)'),
        ('forget translated test','increment(t,j)**k*F(t+j)','increment(t,j)**k*F(t)'),
        ('zero boundary budget','var*(J-1)/2','0'),
        ('rectangular correlations','(J-abs(h))*corr(h)','J*corr(h)'),
    ])
    print('PASS CP-W2-099 finite controls')
