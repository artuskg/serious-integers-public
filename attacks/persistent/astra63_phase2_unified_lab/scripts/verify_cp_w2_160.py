"""Exact coefficient extraction on a finite circle using a literal polynomial product."""
from fractions import Fraction as F
from collections import defaultdict
from math import gcd,isqrt,prod
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def divisors(m):
    return [d for d in range(1,m+1) if not m%d]


def factor(n):
    out=[]
    for p in range(2,n+1):
        h=1
        while not n%p:
            h*=p
            n//=p
        if h>1:
            out.append((p,h))
    return out


def root(m,D):
    return sum((i*i-D)%m==0 for i in range(m))


def local(p,h,D,B):
    return F(p-1,p)*(root(h,D)-root(h//p,D))+F(int(h==p)*(1-B),p)


def selected(m,D,a,b):
    return prod((-1)**int(a%p==0)*(local(p,h,D,0) if b%p else
                     local(p,h,D,1)-local(p,h,D,0)) for p,h in factor(m))


def key(D):
    if not D:
        return None
    z=max(j for j in range(1,isqrt(abs(D))+1) if D%(j*j)==0)
    t=D//(z*z)
    if t==1:
        return None
    return t,z


def verify():
    X=12
    Q=2
    N=Q*Q
    for sigma in (-1,1):
        G=4*sigma
        lhs=defaultdict(F)
        rhs=defaultdict(F)
        for m in (3,5,9,15,21,25,27):
            mf=factor(m)
            ds=divisors(prod(p for p,h in mf))
            for u in range(1,12,2):
                for v in range(1,10,2):
                    n=u*v
                    if gcd(m,n)>1: continue
                    for k in range(-6,7):
                        D=N*k*k-G*n
                        if key(D):
                            t,z=key(D)
                            B=prod(local(p,h,D,int(k%p==0)) for p,h in mf)
                            lhs[t,z]+=F((n%7)-3,X*X)*B
            for a in ds:
                C=defaultdict(int)
                for u in range(1,12,2):
                    for v in range(1,10,2):
                        if (u*v)%a==0:
                            C[-G*u*v]+=(u*v)%7-3
                for b in ds:
                    K=defaultdict(int)
                    for k in range(-6,7):
                        if not k%b:
                            K[N*k*k]+=1
                    poly=defaultdict(int)
                    for r,c in C.items():
                        for s,d in K.items():
                            poly[r+s]+=c*d
                    for D,f in poly.items():
                        if not f or not key(D): continue
                        t,z=key(D)
                        rhs[t,z]+=F(f,X**2)*selected(m,t*z*z,a,b)
        check(any(z>1 and x for (t,z),x in lhs.items()),'nontrivial square part')
        check(all(lhs[i]==rhs[i] for i in set(lhs)|set(rhs)),'entire signed block by kernel')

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
        ("flip index sign", "C[-G*u*v]", "C[G*u*v]"),
        ("replace square by linear", "K[N*k*k]", "K[N*k]"),
        ("omit repeated square", "selected(m,t*z*z,a,b)", "selected(m,t,a,b)"),
        ("require coprime pair", "if (u*v)%a==0:", "if (u*v)%a==0 and gcd(u,v)==1:"),
        ("lose normalization", "F(f,X**2)", "F(f,X)"),
    ])
    print("PASS CP-W2-160 finite controls")
