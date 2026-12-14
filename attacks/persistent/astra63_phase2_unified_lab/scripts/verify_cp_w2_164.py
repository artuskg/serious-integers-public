"""Integer frequency phases, periodicity and covariant numerator averages at fixed gcd."""
from functools import lru_cache
from math import gcd,prod
from collections import defaultdict
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


@lru_cache(None)
def factors(n):
    p=2
    v=[]
    while p*p<=n:
        e=0
        while n%p==0:
            n//=p
            e+=1
        if e: v.append((p,e))
        p+=1
    if n>1: v.append((n,1))
    return v


def jac(x,n):
    z=1
    for p,e in factors(n):
        c=pow(x%p,(p-1)//2,p)
        z*=(-1 if c==p-1 else c)**e
    return z


def phase(q,h,r,a,l):
    if l%2==0:
        return 0
    j,rem=divmod(a*r*r*l+h,q)
    if rem: return 0
    return (1 if l%4==1 else 1j)*jac(-j,l)


def verify():
    records=[]
    for q,h,r in ((3,-3,3),(5,-5,5),(1,3,1),(3,-1,1),(5,1,1),(8,1,3),(9,-3,1),(15,5,2),
                  (9,3,3),(12,1,3),(7,3,1),(4,-2,1),(6,6,3),(10,-5,1),(9,9,3),
                  (16,4,2),(21,7,2),(25,-5,1),(27,9,3),(18,3,1),(8,-1,1)):
        P=8*q*abs(h)
        rad=prod(p for p,e in factors(P))
        hodd=prod(p for p,e in factors(abs(h)) if p>2 and e%2)
        qodd=prod(p**e for p,e in factors(q) if p>2)
        units=[j for j in range(1,q+1) if gcd(j,q)==1]
        by={}
        for a in units:
            d=defaultdict(complex)
            for l in range(1,P+1,2):
                x=phase(q,h,r,a,l)
                check(not x or h%gcd(q,r*r)==0,'forced square gcd')
                check(x==phase(q,h,r,a,l+P),'complete period')
                d[gcd(l,rad)]+=x
            by[a]=d
            if q%hodd:
                check(not any(d.values()),'outside odd kernel')
        for a in units:
            for u in units:
                if (u-1)%gcd(8,q): continue
                x=by[a*u%q or q]
                w=jac(u,qodd*hodd)
                for d,y in by[a].items():
                    if q%hodd: continue
                    check(x[d]==w*y,'fixed gcd character')
                    if y: records.append((w,q,h,r))
    check(any(w<0 for w,q,h,r in records),'nonconstant numerator sign')
    check(any(h%q==0 and r>1 for w,q,h,r in records),'shared prime support')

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
        ("drop numerator square", "a*r*r*l+h", "a*r*l+h"),
        ("shorten 2-part", "P=8*q*abs(h)", "P=q*abs(h)"),
        ("omit q symbol", "w=jac(u,qodd*hodd)", "w=jac(u,hodd)"),
        ("omit h symbol", "w=jac(u,qodd*hodd)", "w=jac(u,qodd)"),
        ("erase 2-part condition", "if (u-1)%gcd(8,q): continue", "if False: continue"),
    ])
    print("PASS CP-W2-164 finite controls")
