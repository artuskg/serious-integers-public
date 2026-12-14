"""Hecke linearization, bad prime sieve, and finite Poisson on the h index."""
from math import gcd,pi,prod
from cmath import exp
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def divs(n):
    return [d for d in range(1,n+1) if n%d==0]


def mu(n):
    z=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p
            z=-z
            if n%p==0:
                return 0
    return z


def coeffs(limit,Q):
    u=[0,1]
    for n in range(2,limit+1):
        p=divs(n)[1]
        a=n//p
        u.append(0 if Q%p==0 else (p%5-2)*u[a]-(u[a//p] if a%p==0 else 0))
    return u


def verify():
    m,Q=7,6
    f={n:complex(n%3-1,(n%7-2)/3) for n in range(1,37) if gcd(n,m*Q)==1}
    g={n:complex(n%4-2,(n%9-5)/5) for n in range(1,44) if gcd(n,m*Q)==1}
    A=coeffs(36*43,Q)
    # Explicit even primitive character kernel at 7.
    logs={pow(3,j,m):j for j in range(6)}
    def psi(j,n):
        return exp(2j*pi*j*logs[n%m]/6) if n%m else 0j
    W={j:psi(j,Q*Q)*sum(psi(j,h)*exp(2j*pi*h/m) for h in range(1,m))**2/m for j in (2,4)}
    direct=sum(W[j]*sum(f[u]*A[u]*psi(j,u).conjugate() for u in f)
               *sum(g[v]*A[v]*psi(j,v).conjugate() for v in g) for j in W)
    # Extend shapes onto nonunits of Q so the Mobius step is essential.
    f.update({n:1+0.7j for n in range(1,37) if n%7 and gcd(n,Q)>1})
    g.update({n:2-0.1j for n in range(1,44) if n%7 and gcd(n,Q)>1})
    val=0j
    for u in f:
        for v in g:
            if gcd(u*v,Q)>1:
                continue
            for d in divs(Q):
                J=min(36//(d*u),43//(d*v))
                for k in range(m):
                    z=sum(f.get(d*h*u,0)*g.get(d*h*v,0)*exp(-2j*pi*k*h/m)
                          for h in range(1,J+1))
                    for s in (-1,1):
                        D=Q*Q*k*k-4*s*d*d*u*v
                        symbol=sum((a*a-D)%m==0 for a in range(m))-1
                        B=(m-1)*symbol+int(k%m!=0)
                        val+=A[u*v]*mu(d)*z*B/(2*m)
    check(abs(direct-val)<1e-9,"Hecke divisor and finite Poisson")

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
        ("omit good-prime sieve", "mu(d)*z", "int(d==1)*z"),
        ("use only coprime factors", "if gcd(u*v,Q)>1:", "if gcd(u*v,Q)>1 or gcd(u,v)>1:"),
        ("wrong sieve square", "d*d*u*v", "d*u*v"),
        ("one branch only", "in (-1,1):", "in (1,):"),
    ])
    print("PASS CP-W2-149 finite controls")
