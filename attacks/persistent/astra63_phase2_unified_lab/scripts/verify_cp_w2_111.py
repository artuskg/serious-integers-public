"""CP-W2-111. Exact controls on sparse energy, means and projection moments."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def haar(b,r):
    # constant term for the independent norm, by ordered convolution
    n=len(b)
    table={(0,)*n:1}
    for _ in range(r):
        nxt={}
        for t,x in table.items():
            for i,c in enumerate(b):
                v=t[:i]+(t[i]+1,)+t[i+1:]
                nxt[v]=nxt.get(v,0)+x*c
        table=nxt
    return sum(x*x for x in table.values())


def projection_cost(samples,t):
    return max(sum(samples[i]**2 for i in A)
               for A in combinations(range(len(samples)),t))


def witness(x,w,t):
    n=len(x)
    lo=F(1,2)
    cap=F(2)
    check(sum(w)==1 and min(w)>=0 and max(w)<=cap/n, 'weight normalization')
    check(sum(p*v*v for p,v in zip(w,x))>=lo, 'variance')
    check(projection_cost(x,t)<=lo*n/(2*cap), 'sparse energy')
    energy=sum(z*z for z in x)
    R=F(energy,t)
    check(R<=16, 'bounded energy')
    check(sum(p*z*z for p,z in zip(w,x) if z*z<=16)>=lo/2, 'moderate energy')
    check(sum(p*abs(z) for p,z in zip(w,x))>=lo/8, 'absolute mean')
    check(abs(sum(p*z for p,z in zip(w,x)))<=lo/16, 'small mean')
    for sign in (-1,1):
        check(sum(p*max(0,sign*z) for p,z in zip(w,x))>=lo/32, 'signed means')


def verify():
    strict=False
    for b in [(1,), (1,-2,3,1), (2,1,-3,0,4)]:
        for r in range(1,7):
            D=sum(x*x for x in b)
            v=haar(b,r)
            check(v<=factorial(r)*D**r,'factorial moment')
            strict |= v<factorial(r)*D**r
    check(strict,'repeats in linear projection')
    x=[-1,1]*8
    w=[F(1,24),F(1,24),F(1,12),F(1,12)]*4
    witness(x,w,2)
    z=[-8,8]+[0]*126
    check(sum(z)==0 and sum(u*u for u in z)==len(z),'spike model')
    check(projection_cost(z,2)==128 and sum(map(abs,z))==16,'energy can concentrate')
    # Exact squared costs of alternating and constant test vectors.
    check(sum(x)**2 == 0 < sum(v*y for v,y in zip(x,x))**2, 'adapted direction')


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
        ('variance alone', 'x=[-1,1]*8','x=[-3,3]+[0]*14'),
        ('unremoved mean', 'x=[-1,1]*8','x=[1,1]*8'),
        ('lost permutations', "v<=factorial(r)*D**r", "v<=D**r"),
        ('fixed support', 'for A in combinations(range(len(samples)),t)',
         'for A in [range(len(samples)-t,len(samples))]')])
    print('PASS CP-W2-111 sparse and moment controls')
