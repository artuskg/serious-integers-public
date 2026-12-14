"""Finite signed groupings, square-divisor lift and exact exponent margins."""
from math import isqrt
from fractions import Fraction as F
from collections import Counter
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def root(n):
    return max(j for j in range(1,isqrt(abs(n))+1) if not n%(j*j))


def verify():
    terms=Counter()
    for i,j,k,s in product(range(1,18),range(1,12),range(-21,22),(-1,1)):
        D=16*k*k-s*4*i*j
        if not D or D>0 and isqrt(D)**2==D: continue
        terms[D]+=(i*j+5*k*k)%17-8
    for Z,S in ((3,18),(7,37),(11,41),(13,148)):
        score=Counter()
        direct=0
        small=0
        residual=0
        for D,w in terms.items():
            z=root(D)
            t=D//(z*z)
            direct+=w
            if z>=Z:
                score[z]+=w
            elif abs(t)<=S:
                small+=w
            else:
                residual+=w
        check(direct==sum(score.values())+small+residual,'disjoint arithmetic partition')
        check(small==sum(v for D,v in terms.items() if root(D)<Z and abs(D)<=S*root(D)**2),
              'two-sided small interval')
        target={z:(1 if w>=0 else -1) for z,w in score.items()}
        d={}
        for r in range(1,isqrt(max(map(abs,terms)))+1):
            d[r]=target.get(r,0)-sum(x for l,x in d.items() if r%l==0)
        by_divisor=sum(c*sum(w for D,w in terms.items() if D%(r*r)==0) for r,c in d.items())
        check(by_divisor==sum(map(abs,score.values())),'absolute value after square grouping')
        check(any(w<0 for w in score.values()),'nonconstant signed groups')
    delta=F(1,10000)
    nu=F(1,80000)
    check(nu+6*nu-delta<=-nu,'low arc saving')
    check(nu/2-3*nu/5<=-nu/10,'high arc saving')
    check(F(1,2)-delta>F(2,5) and 32*delta<F(1,10),'transfer estimates')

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

if __name__ == "__main__":
    verify()
    mutations("verify", [
        ("cut on t alone", "elif abs(t)<=S:", "elif t<=S and t>0:"),
        ("lost square root", "z=root(D)", "z=1"),
        ("forget square in sieve", "D%(r*r)==0", "D%r==0"),
        ("move signs outside", "(1 if w>=0 else -1)", "1"),
        ("enlarge conductor interval", "F(1,80000)", "F(1,60000)"),
    ])
    print("PASS CP-W2-173 finite controls")
