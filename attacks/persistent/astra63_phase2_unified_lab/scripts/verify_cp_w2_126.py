"""CP-W2-126. Exact projective short-row model and opposite line averages."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def loc(p,r,t):
    # Last value denotes infinity, including our positive enlargement.
    return r*pow(t,-1,p)%p if t%p else p


def f(p,d,v):
    return (p+1)*(v==d)-1


def opposite(p):
    # Determinant one ordered row lines are exactly distinct lines,
    # each with the same number of lifts.
    T=[[0]*(p+1) for _ in range(p+1)]
    for a,b,c,d in product(range(p),repeat=4):
        if (a*d-b*c)%p==1:
            T[loc(p,a,b)][loc(p,c,d)]+=1
    for i in range(p+1):
        for j in range(p+1):
            check(T[i][j]==(p-1)*(i!=j),'relative row count')
        for k in range(p+1):
            u=Q(sum(T[i][j]*f(p,k,j) for j in range(p+1)),p*(p-1))
            check(u==Q(-f(p,k,i),p),'opposite line eigenvalue')


def verify():
    for p in [3,5,7]:
        opposite(p)
    P=(3,5,7)
    m=prod(P)
    for t in [1,3,5,14,15,35,105]:
        # Write the projective coordinates in shortest-vector basis.
        for p in P:
            z=[loc(p,r,t) for r in range(p)]
            for k in range(p+1):
                avg=Q(sum(f(p,k,a) for a in z),p)
                expected=Q(f(p,k,p)) if t%p==0 else Q(-f(p,k,p),p)
                check(avg==expected,'row mean')
        vals=[tuple(loc(p,r,t) for p in P) for r in range(m)]
        check(len(set(vals))==prod(p for p in P if t%p),'conditional support')
        for dirs in [(3,5,7),(2,0,1),(3,1,7)]:
            total=sum(prod(f(p,d,v) for p,d,v in zip(P,dirs,V)) for V in vals)
            sep=prod(sum(f(p,d,loc(p,r,t)) for r in range(p)) for p,d in zip(P,dirs))
            check(total==sep,'simultaneous CRT mean')
    for h in [1,4,15,27,104,115]:
        for powers in product([0,1,2],repeat=3):
            # Column contrast norms with square roots cleared after division
            # by the singleton factors.  A common slot has size at most p+1
            # on a collapse, otherwise (p+1)/p.
            z=Q(0)
            for t in range(1,h+1):
                z+=prod((1 if a==0 else
                         (p if t%p==0 else 1) if a==1 else
                         (p+1 if t%p==0 else Q(p+1,p))) for p,a in zip(P,powers))
            check(z/h<=prod(1 if a==0 else 2 if a==1 else 3 for a in powers),
                  'marked divisor average')
    for p in [17,53,127]:
        # Squared determinant test for the tensor norm majorant.
        s=Q(1,10)
        delta=8*s*s/p
        check((1+delta-1)*(1+delta-3*s*s)>=4*s*s/p,'local spectral bound')
    print('Projective row collapses, simultaneous means and opposite projections checked')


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
        ('wrong exceptional direction','if t%p else p','if t%p else 0'),
        ('no opposite sign','Q(-f(p,k,i),p)','Q(f(p,k,i),p)'),
        ('mistake affine mean for zero','Q(-f(p,k,p),p)','Q(0)'),
        ('count the origin','range(1,h+1):','range(0,h+1):'),
        ('drop variance correction','delta=8*s*s/p','delta=0')])
    print('PASS CP-W2-126 finite controls')
