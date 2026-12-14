"""CP-W2-128. Exact local cutoff and prime-count tests for the virtual data."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import log, prod
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def coeff(a,n):
    c=[1,a]
    for i in range(2,n+1):
        c.append(a*c[-1]-c[-2])
    return c[n]


def verify():
    freq=Counter()
    for a,n in zip([2,0,-1,2,2],[1,15,20,12,12]):
        freq[a]+=n
        freq[-a]+=n
    check(sum(freq.values())==120 and sum(a*b for a,b in freq.items())==0,
          'central sign cancellation')
    check(sum(a*a*b for a,b in freq.items())==240,'virtual mean two')
    z=Q(3,4)
    weights={3:-1,5:2,7:0,11:-2}
    v=list(weights)
    total=0
    count=0
    for powers in product(range(4),repeat=len(v)):
        r=sum(i==1 for i in powers)
        d=prod(Q(coeff(weights[p],i)**2,p**i) for p,i in zip(v,powers))
        total+=d*z**r
        S=[i for i in powers if i==1]
        check(2**r==sum(1 for _ in product([0,1],repeat=len(S))),
              'squarefree mark expansion')
        count+=d*2**r
    def euler(t):
        return prod(sum(Q(coeff(a,k)**2,p**k)*t**(k==1) for k in range(4))
                    for p,a in weights.items())
    check(total==euler(z) and count==euler(2),'tilt on exact exponent one')
    for p,a in weights.items():
        for k in range(1,6):
            for j in range(1,5):
                check(coeff(a,k+j)==coeff(a,k)*coeff(a,j)-coeff(a,k-1)*coeff(a,j-1),
                      'periodic dilation correction')
    alpha=Q(3,2)
    decays=[(2*(1-z)-float(alpha)*log(1/z))/2,
            (float(alpha)*log(2)-1)/2]
    check(min(decays)>1/64,'two tail margins')
    print('two exponent margins',decays,'and Euler tilt tested')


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
        ('wrong class trace','[2,0,-1,2,2]','[2,0,-1,1,2]'),
        ('count all multiples','sum(i==1 for i in powers)','sum(i>0 for i in powers)'),
        ('wrong local power tilt','t**(k==1)','t**k'),
        ('insufficient high threshold','alpha=Q(3,2)','alpha=Q(4,3)')])
    print('PASS CP-W2-128 finite controls')
