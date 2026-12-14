"""Quadratic large-family completion and the odd-square exception."""
from math import gcd,pi
from cmath import exp
from pathlib import Path


def check(x,msg):
    if not x:
        raise AssertionError(msg)


def jac(t,n):
    if n==1:
        return 1
    if n%2==0:
        y=0 if t%2==0 else (1 if t%8 in (1,7) else -1)
        return y*jac(t,n//2)
    p=next(p for p in range(3,n+1,2) if n%p==0)
    x=pow(t,(p-1)//2,p)
    return (-1 if x==p-1 else x)*jac(t,n//p)


def squarefree(t):
    return all(t%(j*j) for j in range(2,abs(t)+1) if j*j<=abs(t))


def verify():
    for t in range(-35,36):
        if t in (0,1) or not squarefree(t):
            continue
        q=abs(t) if t%4==1 else 4*abs(t)
        D=t if t%4==1 else 4*t
        chi=[0]+[jac(D,n) for n in range(1,q)]
        check(sum(chi)==0,"nonprincipal")
        def fourier(k):
            return sum(v*exp(2j*pi*j*k/q) for j,v in enumerate(chi))
        g=fourier(1)
        check(abs(abs(g)**2-q)<1e-9,"primitive conductor")
        check(max(abs(fourier(k)-g*chi[k]) for k in range(q))<1e-9,"Poisson sign")
        check(jac(D,q-1)==(1 if t>0 else -1),"parity")
    for u in range(1,24,2):
        for v in range(1,24,2):
            n=u*v
            full=sum(jac(1+8*h,n) for h in range(n))
            check((full>0)==(int(n**.5)**2==n),"odd-square exceptions")
    check(jac(1,2)==jac(1,1) and jac(5,2)==-1,"power-two convention")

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
        ("use raw odd squarefree conductor", "abs(t) if t%4==1 else 4*abs(t)", "abs(t)"),
        ("wrong dyadic sign", "(1,7)", "(1,5)"),
        ("wrong Fourier sign", "g*chi[k]", "g*chi[-k]"),
        ("counts only identical pairs", "int(n**.5)**2==n", "u==v"),
    ])
    print("PASS CP-W2-150 finite controls")
