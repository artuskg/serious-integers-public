"""Exact finite cyclic folding, reduced centers, and square-divisibility counts."""
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import product
from math import gcd,isqrt
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    for z,H in product((1,2,3,4,6),(5,8,15)):
        m=H*z*z
        f=[(i*i+7*i+3)%13-6 for i in range(m)]
        folded=[sum(f[j::H]) for j in range(H)]
        # Group-ring coefficients at every difference modulo H.
        left=Counter()
        for i,x in enumerate(f):
            for j,y in enumerate(f):
                left[((i-j)*z*z)%m]+=x*y
        right=Counter()
        for i,x in enumerate(folded):
            for j,y in enumerate(folded):
                right[((i-j)%H)*z*z]+=x*y
        check(left==right,'cyclic fold of all squared samples')
        check(sum(x*x for x in folded)<=z*z*sum(x*x for x in f),'fold norm')
    witness=False
    for z,P in product(range(1,16),(1,2,4,8,16,32)):
        rows=defaultdict(Counter)
        for q in range(P,2*P):
            g=gcd(q,z*z)
            for j in range(q):
                if gcd(j,q)!=1:
                    continue
                r=F(j*z*z,q)%1
                check(r.denominator==q//g,'reduced denominator')
                rows[g][r]+=1
        for g,counts in rows.items():
            check(max(counts.values())<=g,'collapse multiplicity')
            witness|=max(counts.values())>1
            pts=sorted(counts)
            gaps=[v-u for u,v in zip(pts,pts[1:]+[pts[0]+1])]
            check(min(gaps)>=F(g*g,4*P*P),'separation')
    check(witness,'nontrivial collisions')
    for d in range(1,100):
        h=next(z for z in range(1,d+1) if z*z%d==0)
        check(h*h>=d and all((z%h==0)==(z*z%d==0) for z in range(1,3*d+1)),
              'square divisor lattice')
        check(h==prod_floor(d),'square divisor exponents')


def prod_floor(d):
    w=1
    for p in range(2,d+1):
        e=0
        while not d%p:
            e+=1
            d//=p
        w*=p**((e+1)//2)
    return w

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
        ("wrong fold", "sum(f[j::H])", "sum(f[j::H*z])"),
        ("omit second square power", "g=gcd(q,z*z)", "g=gcd(q,z)"),
        ("ignore collisions", "max(counts.values())<=g", "max(counts.values())<=1"),
        ("stronger spacing", "4*P*P", "P*P"),
        ("round odd exponent down", "(e+1)//2", "e//2"),
    ])
    print("PASS CP-W2-159 finite controls")
