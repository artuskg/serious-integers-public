"""Exact affine progression split and phase summation by parts, with common divisors."""
from math import gcd
from collections import Counter
from pathlib import Path
from itertools import product
from fractions import Fraction as F


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def coeff(n):
    return (n*n+5*n+1)%13-6


def verify():
    Q=10
    for a,q,sign in product((1,3,7,21,33,35),(1,2,4,7,9,11),(-1,1)):
        left=Counter()
        right=Counter()
        G=4*sign
        def w(n):
            return F(73*73-n,73*73+n)
        for v in range(9,26):
            if gcd(v,Q)>1: continue
            for u in range(37,74):
                n=u*v
                if n%a==0 and gcd(n,Q)==1:
                    left[-G*n%q]+=coeff(n)*w(n)
            d=a//gcd(a,v)
            if gcd(d,Q)>1: continue
            c=v*d
            for r in range(q):
                ls=[j for j in range((37+d-1)//d,73//d+1) if j%q==r and gcd(j,Q)==1]
                total=0
                for i,l in enumerate(ls):
                    total+=coeff(c*l)
                    after=w(c*ls[i+1]) if i+1<len(ls) else 0
                    right[-G*c*r%q]+=total*(w(c*l)-after)
        check(all(left[r]==right[r] for r in range(q)),'residue and offset transform')
    # Double-count the divisor gain with the exact totient decomposition.
    for a in (3,15,21,33,35):
        for V in (2,13,49):
            exact=sum(gcd(a,v) for v in range(V,2*V))
            formula=sum(sum(gcd(j,d)==1 for j in range(1,d+1))*((2*V-1)//d-(V-1)//d)
                        for d in range(1,a+1) if not a%d)
            check(exact==formula,'divisor gain identity')
    # Worst exponents used in the three size ranges.
    check(F(4,5)+F(11,20)-F(3,2)<=-F(3,20),'short product saving')
    check(F(101,100)+F(11,20)-F(3,2)-F(1,8)<=-F(1,20),'large selector saving')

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
        ("force d=a", "d=a//gcd(a,v)", "d=a"),
        ("use only units modulo q", "for r in range(q):", "for r in range(1,q):"),
        ("drop scaled phase", "right[-G*c*r%q]", "right[-G*r%q]"),
        ("wrong endpoint", "if i+1<len(ls) else 0", "if i+1<len(ls) else 1"),
        ("lose d in totient", "range(1,d+1)", "range(1,d)"),
    ])
    print("PASS CP-W2-161 finite controls")
