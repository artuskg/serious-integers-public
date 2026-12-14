"""All signed split parameters and their half-density multiplicities."""
from collections import Counter
from itertools import product
from math import gcd,isqrt
from pathlib import Path
from fractions import Fraction as F


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def divisors(n):
    return [j for j in range(1,n+1) if n%j==0]


def verify():
    Q=6
    for u,v in product(range(1,25),repeat=2):
        n=u*v
        if gcd(n,Q)>1:
            continue
        for d in divisors(Q):
            for sign in (1,-1):
                direct=Counter()
                for k in range(-13,14):
                    D=Q*Q*k*k-4*sign*d*d*n
                    if D>=0 and isqrt(D)**2==D:
                        direct[k]+=2 if D else 1
                matrix=Counter()
                for e in divisors(u):
                    f=u//e
                    for g in divisors(v):
                        if gcd(f,g)!=1:
                            continue
                        h=v//g
                        for z in (1,-1):
                            M=z*d*(e*g+sign*f*h)
                            if M%Q==0 and abs(M//Q)<=13:
                                matrix[M//Q]+=1
                check(matrix==direct,"all signed matrix multiplicities")
    def mu(d):
        return ((-1)**int(d%2==0))*((-1)**int(d%3==0))
    for a in range(-19,20):
        sieve=sum(F(mu(d),d) for d in divisors(Q) if d*a%Q==0)
        ram=sum(F(v*mu(Q//v),Q) for v in divisors(Q) if a%v==0)
        check(sieve==ram,"bad-prime Ramanujan weight")
    for k in (0,5,-5,14,77):
        for n in (1,5,7,25):
            primes=(5,7,11)
            exact=F(1)
            rhs=F(0)
            for p in primes:
                if k%p==0 and n%p:
                    exact*=1-F(1,p*(p+1))
            for bits in product((0,1),repeat=len(primes)):
                j=1
                w=F(1)
                for b,p in zip(bits,primes):
                    if b:
                        j*=p
                        w*=-F(1,p*(p+1))
                if k%j==0 and gcd(n,j)==1:
                    rhs+=w
            check(rhs==exact,"density expansion including zero frequency")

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
        ("double repeated density", "2 if D else 1", "2"),
        ("forget negative representatives", "z in (1,-1)", "z in (1,)"),
        ("remove matrix uniqueness", "if gcd(f,g)!=1", "if False and gcd(f,g)!=1"),
        ("wrong factor placement", "z*d*(e*g+sign*f*h)", "z*(e*g+sign*d*d*f*h)"),
        ("ignore smooth divisor weight", "F(mu(d),d)", "F(mu(d),1)"),
        ("lose local exclusion", "gcd(n,j)==1", "True"),
    ])
    print("PASS CP-W2-153 finite controls")
