"""Recover the full selected coefficient by an independent divisor convolution."""
from fractions import Fraction as F
from math import gcd,prod
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def factors(n):
    a={}
    p=2
    while p*p<=n:
        while n%p==0:
            a[p]=a.get(p,0)+1
            n//=p
        p+=1
    if n>1: a[n]=1
    return a


def char(t,n):
    v=1
    for p,e in factors(n).items():
        if p==2:
            d=0 if t%4!=1 else (1 if t%8==1 else -1)
        else:
            d=0 if t%p==0 else (1 if pow(t,(p-1)//2,p)==1 else -1)
        v*=d**e
    return v


def direct(m,D,n,k,Q):
    if gcd(m,n*Q)>1:
        return F(0)
    ans=F(1)
    for p,j in factors(m).items():
        def count(q):
            return sum((i*i-D)%q==0 for i in range(q))
        ans*=F(p-1,p)*(count(p**j)-count(p**(j-1)))+F(int(j==1 and k%p!=0),p)
    return ans


def marked(t,z,l,Q,a,b):
    # Read off a coefficient of H^uv via inclusion-exclusion on the two flags.
    if l%a or l%b: return F(0)
    h=F(1)
    for p,j in factors(l).items():
        u,v=int(a%p==0),int(b%p==0)
        def c(i):
            return sum((-1)**(u+v-r-s)*direct(p**i,t*z*z,p**r,p**s,Q)
                    for r in range(u+1) for s in range(v+1))
        h*=c(j)-char(t,p)*c(j-1)
    return h


def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]


def verify():
    Q=10
    for m,t,z,(n,k) in product((1,4,9,21,27,35,63,75,99,121),(-3,-2,5,7,13),(1,3,7),
                               ((1,0),(3,1),(7,7),(2,5),(11,33))):
        ds=divisors(m)
        rad=prod(factors(m))
        r=sum(marked(t,z,l,Q,a,b)*char(t,m//l) for l in ds
              for a in divisors(gcd(n,rad)) for b in divisors(gcd(k,rad)))
        check(r==direct(m,t*z*z,n,k,Q),'global signed selector')
    for a,b,z in product((1,3,7,15,21,35,105),repeat=3):
        u=a//gcd(a,b)
        g=prod((p**3 if b%p==0 else (1 if z%p==0 else p))
                   for p in factors(a*b))
        check(g==b**3*(u//gcd(u,z)),'marked prime norm squared')
        check(a*b*b<=g*gcd(a,z),'uniform overlap bound')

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
        ("discard k selector", "for b in divisors(gcd(k,rad))", "for b in (1,)"),
        ("discard n selector", "for a in divisors(gcd(n,rad))", "for a in (1,)"),
        ("change primitive convolution", "char(t,m//l) for l", "char(t,l) for l"),
        ("ignore common flags", "u=a//gcd(a,b)", "u=a"),
        ("erase square overlap", "g*gcd(a,z)", "g"),
    ])
    print("PASS CP-W2-158 finite controls")
