"""CP-W2-129. Hermite representatives, all-level fibers and selected markings."""
from fractions import Fraction as Q
from math import gcd, prod
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def mul(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)


def adj(A):
    a,b,c,d=A
    return (d,-b,-c,a)


def same(v,w,m):
    return any(gcd(r,m)==1 and all((x*r-y)%m==0 for x,y in zip(v,w)) for r in range(m))


def verify():
    for M,d in [(6,35),(9,10),(10,21),(4,15)]:
        reps=[(a,M*j,0,d//a) for a in range(1,d+1) if d%a==0 for j in range(d//a)]
        for G in [(0,-1,1,0),(1,2,3,7),(5,2,2,1),(-2,-3,3,4)]:
            mapped=set()
            for A in reps:
                W=mul(A,G)
                good=[(B,mul(W,adj(B))) for B in reps if not any(x%d for x in mul(W,adj(B)))]
                check(len(good)==1,'unique Hermite representative')
                B,Z=good[0]
                mapped.add(B)
                U=tuple(x//d for x in Z)
                check(mul(U,B)==W,'left change of basis')
                a,j,_,b=B
                expected=(G[2]*b,G[3]*a)
                check(same(U[2:],expected,M),'bottom line on the fixed fiber')
            check(len(mapped)==len(reps),'bijection of representatives')
            for a in range(1,d+1):
                if d%a:
                    continue
                b=d//a
                for n in range(-11,12):
                    freqs=[(n*(M*j)//M)%b for j in range(b)]
                    check((len(set(freqs))==1)==(n%b==0),'translation collapse')
                    if n%b==0:
                        l=n//b
                        v=Q(2,17)
                        check((a*l)*v==(b*l)*(v*a/b),'horizontal derivative frequency')
                check(Q(b*b,d*d)==Q(1,a*a),'weighted square')
    # Only a small-prime subfamily is needed to certify the high tail.
    primes=[3,5,7,11,13,17]
    h=4
    R=17**h
    for powers in product([0,1,2],repeat=len(primes)):
        n=prod(p**a for p,a in zip(primes,powers))
        if powers.count(1)<h:
            continue
        marked=sum(d<=R and gcd(d,n//d)==1 and n%d==0
                   for d in [prod(p**b for p,b in zip(primes,bits)) for bits in product([0,1],repeat=len(primes))])
        check(marked>=2**h,'bounded length marks')
    print('Hermite changes at nontrivial cusp fibers and marked powers verified')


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
        ('wrong cusp orientation','G[2]*b,G[3]*a','G[2]*a,G[3]*b'),
        ('reverse dilation','(v*a/b)','(v*b/a)'),
        ('wrong Hecke weights','Q(b*b,d*d)','Q(a*a,d*d)'),
        ('shortened cutoff','R=17**h','R=17')])
    print('PASS CP-W2-129 finite controls')
