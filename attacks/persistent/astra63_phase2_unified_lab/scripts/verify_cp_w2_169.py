"""The exact fixed-coefficient convolution under an arbitrary cofactor, sieve and local weight."""
from fractions import Fraction as F
from itertools import product
from math import gcd,prod
from functools import lru_cache
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


@lru_cache(None)
def fac(n):
    x={}
    for p in range(2,n+1):
        while not n%p:
            x[p]=x.get(p,0)+1
            n//=p
    return x


def rec(p,j):
    x=(p%5)-2
    a,b=0,1
    for _ in range(j):
        a,b=b,x*b-a
    return b


def coeff(n):
    return prod(rec(p,j) for p,j in fac(n).items())


def eta(p):
    return F(-1,p+1) if p%3 else F(1,p)


def weight(n):
    return prod(1+eta(p) for p in fac(n))


def fudge(m,B,d):
    c=weight(m)
    for p in set(fac(d))|set(fac(m)):
        j=fac(m).get(p,0)
        if j:
            poly=[rec(p,j),-rec(p,j-1)]
        elif B%p==0:
            poly=[1,-rec(p,1),1]
        else:
            poly=[1,eta(p)*rec(p,1),-eta(p)]
        e=fac(d).get(p,0)
        if e>=len(poly): return 0
        c*=poly[e]
    return c


def verify():
    for m,B in product((1,2,5,7,9,12,21,25,49),(1,2,3,10,15)):
        if gcd(m,B)>1: continue
        for n in range(1,166):
            target=coeff(m*n)*weight(m*n)*int(gcd(n,B)==1)
            via=sum(fudge(m,B,d)*coeff(n//d) for d in range(1,n+1) if not n%d)
            check(target==via,'fixed-coefficient convolution')
    # Every interval splits into disjoint aligned binary intervals.
    for N in (16,32):
        for x in range(N):
            for y in range(x+1,N+1):
                used=[]
                for j in range(N.bit_length()):
                    h=1<<j
                    for v in range(0,N,h):
                        parent=v-v%(2*h)
                        if x<=v and v+h<=y and not(x<=parent and parent+2*h<=y):
                            used.extend(range(v,v+h))
                check(sorted(used)==list(range(x,y)),'maximal interval partition')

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
        ("cofactor sign", "-rec(p,j-1)", "rec(p,j-1)"),
        ("erase sieve quadratic", "[1,-rec(p,1),1]", "[1,-rec(p,1)]"),
        ("local quadratic sign", "eta(p)*rec(p,1),-eta(p)", "eta(p)*rec(p,1),eta(p)"),
        ("lose vanishing cofactor", "set(fac(d))|set(fac(m))", "set(fac(d))"),
        ("miss full interval", "range(N.bit_length())", "range(N.bit_length()-1)"),
    ])
    print("PASS CP-W2-169 finite controls")
