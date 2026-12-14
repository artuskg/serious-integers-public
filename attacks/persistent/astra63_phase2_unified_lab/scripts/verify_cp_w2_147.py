"""Exact cyclotomic check of the two signed quadratic transforms."""
from math import gcd,prod
from pathlib import Path
from functools import lru_cache


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def factor(n):
    t=[]
    p=2
    while p*p<=n:
        r=0
        while n%p==0:
            n//=p
            r+=1
        if r:
            t.append((p,r))
        p+=1
    if n>1:
        t.append((n,1))
    return t


def mu(n):
    return prod(-1 if r==1 else 0 for p,r in factor(n))


def phi(n):
    return prod((p-1)*p**(r-1) for p,r in factor(n))


def rem(a,b):
    q=[0]*(len(a)-len(b)+1)
    while len(a)>=len(b):
        c=a[-1]
        i=len(a)-len(b)
        q[i]=c
        for j,x in enumerate(b):
            a[i+j]-=x*c
        a.pop()
    return a,q


@lru_cache(None)
def cyclo(m):
    a=[-1]+[0]*(m-1)+[1]
    for d in range(1,m):
        if m%d==0:
            b,a=rem(a,cyclo(d))
            check(not any(b),"cyclotomic division")
    return a


def B(m,D,k):
    y=1
    for p,r in factor(m):
        roots=lambda q:sum((z*z-D)%q==0 for z in range(q))
        if r==1:
            y*=(p-1)*(roots(p)-1)+int(k%p!=0)
        else:
            y*=phi(p**r)*(roots(p**r)-roots(p**(r-1)))
    return y


def identity(m,Q,n,s,k):
    U=[a for a in range(m) if gcd(a,m)==1]
    raw=[0]*m
    for d in range(1,m+1):
        if m%d:
            continue
        coeff=mu(m//d)*phi(d)
        for a in U:
            inv=pow(Q*Q*a,-1,d)
            for h in U:
                v=s*n*h*h*inv%d
                for b in range(v,m,d):
                    if gcd(b,m)==1:
                        raw[(a+b+k*h)%m]+=coeff
    D=Q*Q*k*k-4*s*n
    raw[0]-=m*B(m,D,k)
    check(not any(rem(raw,cyclo(m))[0]),"integral Fourier transform")


def verify():
    for m in (3,5,7,9,15,21,25,27,35,45,49,75):
        for n,k in ((1,0),(2,3),(4,1),(11,5)):
            if gcd(1762*n,m)==1:
                for s in (-1,1):
                    identity(m,1762,n,s,k)
    for m,n,k in ((9,1,1),(27,1,1),(25,4,2),(45,1,1),(81,10,1)):
        identity(m,2,n,1,k)
    check(B(9,0,1)==12 and B(27,0,1)==0,"zero discriminant")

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
        ("remove imprimitive correction", "+int(k%p!=0)", "+0"),
        ("omit common root singularity", "roots(p**r)-roots(p**(r-1))", "roots(p**r)-1"),
        ("switch branch", "4*s*n", "4*n"),
        ("all unit terms at top only", "coeff=mu(m//d)*phi(d)", "coeff=int(m==d)*phi(d)"),
    ])
    print("PASS CP-W2-147 finite controls")
