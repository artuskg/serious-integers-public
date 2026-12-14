"""Bounded-variation contractions and the exact square-divisor harmonic rearrangement."""
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import product
from collections import defaultdict
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def tv(a):
    lo=min(a)
    hi=max(a)
    return sum(abs(a.get(x+1,0)-a.get(x,0)) for x in range(lo-1,hi+1))


def conv(a,b):
    out=defaultdict(F)
    for i,x in a.items():
        for j,y in b.items():
            out[i+j]+=x*y
    return out


def parts(d):
    w=max(j for j in range(1,isqrt(d)+1) if d%(j*j)==0)
    return w,d//(w*w)


def verify():
    for x,y in product(range(1,61),repeat=2):
        u,a=parts(x)
        v,b=parts(y)
        check(parts(x*y)[0]==u*v*gcd(a,b),'denominator square overlap')
    for scale in (2,4,9,16,25):
        f={x:F(1,1+isqrt(x)) for x in range(scale,4*scale)}
        g={-x:F(1,1+isqrt(x)) for x in range(0,4*scale)}
        K={x:F((4-x*x)*(-1)**(x%2),9) for x in range(-3,4)}
        h=conv(f,g)
        check(tv(h)<=tv(f)*sum(g.values()),'variation on long argument')
        check(tv(conv(h,K))<=tv(h)*sum(map(abs,K.values())),'signed kernel contraction')
        check(tv(f)==2*max(f.values()),'interval jumps included')
    for R in (12,31,48):
        for P in (11,29,60):
            for S in (1,4,9,16):
                direct=sum(F(gcd(q,r*r),q) for q in range(1,P+1) for r in range(R,4*R)
                           if gcd(q,r*r)>=S)
                upper=F()
                for d in range(S,P+1):
                    h=next(k for k in range(1,d+1) if not k*k%d)
                    mult=(4*R-1)//h-(R-1)//h
                    upper+=mult*sum(F(1,j) for j in range(1,P//d+1))
                check(direct<=upper,'large common divisor tail')
    for v in (1,2,3,5,7,12):
        for b in (1,3,7,11):
            exact=sum(F(1,b*t*t) for t in range(1,v+1))
            check(exact<=F(2,b),'square class count')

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
        ("omit overlapping odd exponents", "u*v*gcd(a,b)", "u*v"),
        ("forget kernel signs", "sum(map(abs,K.values()))", "sum(K.values())"),
        ("miss support jump", "2*max(f.values())", "max(f.values())"),
        ("drop square lattice", "if not k*k%d", "if not k%d"),
        ("drop large common divisor", "range(S,P+1)", "range(S+1,P+1)"),
        ("force strict harmonic count", "F(2,b)", "F(1,b)"),
    ])
    print("PASS CP-W2-168 finite controls")
