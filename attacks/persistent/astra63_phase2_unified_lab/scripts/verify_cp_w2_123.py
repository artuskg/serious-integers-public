"""CP-W2-123. Rational controls for the growing rough-band energy bound."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def dot(a,b):
    return tuple(i+j for i,j in zip(a,b))


def local(a,e,p):
    x=[1,a]
    while len(x)<=e:
        x.append(a*x[-1]-x[-2])
    return Q(x[e],p**e)


def verify():
    # A norm-one root pair with trace 2, -1, 0 respectively.
    # Each integer below denotes the squared root of a formal norm.
    P=(3,5,7)
    A=(2,-1,0)
    primes=range(len(P))
    v=list(product(range(3),repeat=len(P)))
    c={}
    for x in v:
        d=1
        for i in primes:
            d*=local(A[i],x[i],P[i])
        if d and sum(x)<=3:
            c[x]=d*(-1)**(x[0]*x[2]+x[1])
    D=sum(w*w for w in c.values())
    # Group equal full products exactly, and retain a rational unit shift -1.
    kernels=[{x:1 for x in c},{x:(-1)**(x[0]+x[1]) for x in c}]
    averaged=0
    for f,g in product(kernels,repeat=2):
        h=defaultdict(Q)
        for a,b in product(c,repeat=2):
            h[dot(a,b)]+=f[a]*c[a]*g[b]*c[b]
        averaged+=sum(w*w for w in h.values())/4
    raw=center=positive=0
    for a,b,x,y in product(c,repeat=4):
        if dot(a,x)!=dot(b,y):
            continue
        wt=(1+(-1)**((a[0]+a[1]-b[0]-b[1])%2))**2
        term=c[a]*c[b]*c[x]*c[y]*wt/4
        if a==b:
            center+=term
        else:
            raw+=term
            positive+=abs(term)*sum(a[i]!=b[i] for i in primes)
    check(center==D*D,'diagonal centering')
    check(raw==averaged-D*D and raw>0,'frequency matching')
    bound=0
    for i in primes:
        d=e=1
        for j in primes:
            s=0
            for a,b,x,y in product(range(3),repeat=4):
                if a+x!=b+y or (i==j and a==b):
                    continue
                s+=abs(local(A[j],a,P[j])*local(A[j],b,P[j])*
                       local(A[j],x,P[j])*local(A[j],y,P[j]))
            if i==j:
                e=s
            else:
                d*=s
        bound+=d*e
    check(raw<=positive<=bound,'marked prime upper bound')
    # Independent squarefree packet mass and the exact first log moment
    # in integer frequency coordinates, including the distinctness rule.
    q=[Q(4,11),Q(1,13),Q(4,17),Q(1,19),Q(4,23)]
    lengths=[4,5,5,6,6]
    mass=moment=tail=0
    for bits in product([0,1],repeat=len(q)):
        s=1
        h=0
        for b,n,t in zip(bits,q,lengths):
            if b:
                s*=n
                h+=t
        mass+=s
        moment+=s*h
        if h>14:
            tail+=s
    Z=1
    for t in q:
        Z*=1+t
    check(mass==Z and moment==Z*sum(h*t/(1+t) for h,t in zip(lengths,q)),
          'size-weighted prime choices')
    check(0<tail<=moment/14<mass/2,'packet retained mass')
    print('centered moment',raw,'marking majorant',float(bound),'retained',float(1-tail/mass))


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
        ('drop full product','h[dot(a,b)]','h[(a,b)]'),
        ('miss centered term','if a==b:','if a==b and not any(a):'),
        ('ignore mixed prime choices','sum(a[i]!=b[i] for i in primes)','0'),
        ('wrong size bias','h*t/(1+t)','h*t')])
    print('PASS CP-W2-123 finite controls')
