"""Ramanujan with conductor and the complete quadratic phase on restricted residues."""
from math import gcd,lcm,prod,sqrt
from cmath import exp,pi
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def divisors(n):
    return [d for d in range(1,n+1) if not n%d]


def fac(n):
    a={}
    for p in range(2,n+1):
        while n%p==0:
            n//=p
            a[p]=a.get(p,0)+1
    return a


def mu(n):
    a=fac(n)
    return 0 if any(e>=2 for e in a.values()) else (-1)**len(a)


def e(x,m):
    return exp(2j*pi*((x%m)/m))


def char(x,f):
    if gcd(x,f)>1: return 0
    t=1
    for p,a in fac(f).items():
        if p==2:
            t*=(-1)**((x-1)//2 if a==2 else (x*x-1)//8)
        else:
            t*=(-1 if pow(x,(p-1)//2,p)>1 else 1)**a
    return t


def verify():
    for f in (1,3,4,5,8,12,15,24,35):
        tau=sum(char(j,f)*e(j,f) for j in range(f))
        for q in (f,2*f,3*f,5*f,12*f):
            for m in range(-5,2*q+1):
                lhs=sum(char(x,f)*e(m*x,q) for x in range(q) if gcd(x,q)==1)
                rhs=0
                for d in divisors(q//f):
                    l=q//(d*f)
                    if m%l==0 and gcd(d,f)==1:
                        rhs+=mu(d)*char(d,f)*l*tau*char(m//l,f)
                check(abs(lhs-rhs)<1e-8,'primitive conductor expansion')
    for N,q,b in ((4,9,3),(4,15,3),(4,45,1),(4,21,7),(4,125,5),(100,25,3),(4,24,5),(4,35,21)):
        period=lcm(q,b)
        for a in range(1,q+1):
            if gcd(a,q)>1: continue
            lhs=sum(e(N*a*k*k,q) for k in range(period) if gcd(k,b)==1)/period
            v=1
            for p,h in fac(period).items():
                t=p**h
                q0=p**fac(q).get(p,0)
                z=N*a*pow(q//q0,-1,q0)
                if b%p==0 and q0>=p*p:
                    local=0
                else:
                    local=sum(e(z*x*x,q0) for x in range(t) if b%p or x%p)/t
                v*=local
            check(abs(v-lhs)<1e-10,'unit Gaussian average')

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
        ("omit cofactor sign", "mu(d)*char(d,f)*l", "mu(d)*l"),
        ("lose dilation", "l*tau*char(m//l,f)", "tau*char(m//l,f)"),
        ("wrong quotient", "char(m//l,f)", "char(m,f)"),
        ("lose CRT scalar", "z=N*a*pow(q//q0,-1,q0)", "z=N*a"),
        ("wrong local zero", "q0>=p*p", "q0>=p"),
    ])
    print("PASS CP-W2-165 finite controls")
