"""Complementary residues in both copies and lower-conductor vector shift."""
from cmath import exp
from math import gcd,pi
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def verify():
    # Cyclic units at 25. A finite independent modulation model.
    m=25
    logs={pow(2,k,m):k for k in range(20)}
    def psi(j,n):
        return exp(2j*pi*((j*logs[n%m])%20)/20) if n%m in logs else 0j
    def h(n,k):
        return (n+1)/8*sum(exp(2j*pi*j*n/13)*(1+0.3j*(k-j))/(1+(k-j)**2)
                           for j in (1,2,3))
    w=[(n*k,h(n,k)) for n in (2,3,5) for k in (-2,-1,1,2,3,4)]
    N=1762**2
    P,Q=11,13
    # Signed Fourier frequencies of two outside primes. One nonunit coordinate is absent.
    modes=[(1,1,1+0j),(1,7,-0.3j),(7,3,-0.02),(3,1,0.04j),(49,1,-1/343)]
    for parity in (-1,1):
        charmean=0j
        for j in range(20):
            if (-1)**j!=parity:
                continue
            S=sum(c*psi(j,n) for n,c in w)
            Z=sum(c*psi(j,u)*psi(j,v).conjugate() for u,v,c in modes)
            charmean+=S*S*psi(j,N*P)*psi(j,Q).conjugate()*Z
        res=0j
        for (x,a),(y,b),(u,v,c) in product(w,w,modes):
            if gcd(x*y*u*v*N*P*Q,m)>1:
                continue
            for sign in (-1,1):
                diff=N*P*u*x*y-sign*Q*v
                if diff%m==0:
                    check(diff and gcd(diff//m,N*P*u)==1,
                          "nonzero shift coprime to left coefficient")
                    res+=10*a*b*c*(1 if sign==1 else parity)
        check(abs(res-charmean)<1e-9, "full congruence and complex square")
    # Coprimality to a marked prime must be checked AFTER a lift.
    for i in (1,3,7,21):
        for v in (1,3,7,21):
            val=sum(((-1)**((r%3==0)+(r%7==0)))*int(gcd(i,v)==1)
                    for r in (1,3,7,21) if v%r==0)
            check(val==int(v==1),"marked lift inversion")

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
        ("conjugate second copy", "10*a*b*c", "10*a*b.conjugate()*c"),
        ("drop negative residue", "for sign in (-1,1)", "for sign in (1,)"),
        ("wrong denominator label", "sign*Q*v", "sign*P*v"),
        ("prelift unit mask", "int(gcd(i,v)==1)", "int(gcd(i,v//r)==1)"),
    ])
    print("PASS CP-W2-142 finite controls")
