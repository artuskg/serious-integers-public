#!/usr/bin/env python3
"""CP-W2-037. Exact arithmetic, independent of other files. Python standard library."""
from pathlib import Path
from itertools import product, permutations
from math import comb, factorial, isqrt
import sys
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from math import gcd


def require(predicate, detail):
    if not predicate:
        raise ValueError(detail)


def normalize(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, (list, tuple)):
        return [normalize(a) for a in x]
    if isinstance(x, dict):
        require(all(type(k) is str for k in x), 'non-string key')
        return {k: normalize(v) for k, v in x.items()}
    require(type(x) in (str, int, bool), ('non-exact receipt entry', type(x)))
    return x


def encode(x):
    return (json.dumps(normalize(x), sort_keys=True, separators=(',', ':'), ensure_ascii=True)
            + '\n').encode('ascii')


def commitment(x):
    return sha256(encode(x)).hexdigest()


class Audit:
    def __init__(self):
        self.tests = Counter()
        self.excluded = Counter()

    def check(self, name, predicate):
        require(predicate, ('test', name, self.tests[name]))
        self.tests[name] += 1

    def reject(self, name, would_pass):
        require(not would_pass, ('missed negative control', name, self.excluded[name]))
        self.excluded[name] += 1

    def receipt(self, data):
        require(self.tests and self.excluded, 'no controls')
        return normalize(dict(results=data, checks=dict(self.tests),
                              negative_controls=dict(self.excluded)))


from math import gcd, factorial, comb
from functools import lru_cache


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1,n+1) if n%d==0)


@lru_cache(None)
def mu(n):
    return 1 if n==1 else -sum(mu(d) for d in divisors(n) if d<n)


def poly_mul(A,B):
    z=Counter()
    for n,x in A.items():
        for m,y in B.items():
            z[n*m]+=x*y
    return z


def run_onecutb():
    a=Audit()
    primes=(2,3,5,7)
    # Rational prime weights. Check exact convolution, paired gcd and diagonal extraction.
    Z={p:F((1 if p%3 else -1)*2,p) for p in primes}
    P={1:F(1)}
    H=sum(F(1,p) for p in Z)
    V={n:F(len(divisors(n))*(-1 if n%2 else 1),n) for n in range(11,41)}
    for j in range(1,7):
        P=poly_mul(P,Z)
        big=poly_mul(P,V)
        full=sum(x*x for x in big.values())
        paired=F(0)
        for d,t in P.items():
            for f,u in P.items():
                k=gcd(d,f)
                A,B=d//k,f//k
                paired+=t*u*sum(V[B*r]*V[A*r] for r in range(1,40//max(A,B)+1)
                                if A*r in V and B*r in V)
        a.check('paired_covariance',full==paired)
        # All mixed shifted common factors, including repeated primes.
        for U in product((0,1),repeat=len(primes)):
            L=1
            for p,x in zip(primes,U):
                if x:
                    L*=p
            r=sum(U)
            for n,v in P.items():
                if n%L:
                    continue
                free=n//L
                rem=factorial(j-r)
                for p in primes:
                    t=0
                    while free%p==0:
                        free//=p
                        t+=1
                    rem//=factorial(t)
                term=F(factorial(j),factorial(j-r))*rem*F(2**j,n)
                a.check('marked_slots',abs(v)<=term)
                if abs(v)<term:
                    a.reject('exact_not_bound',abs(v)==term)
        for m in range(2,36):
            for t in range(1,m+1):
                left=sum(b*((t*n+1)%m) for n,b in P.items() if gcd(m,n)==1)
                right=sum(mu(l)*sum(b*((t*n+1)%m) for n,b in P.items() if n%l==0)
                          for l in divisors(m))
                a.check('additive_deletion',left==right)
                if left:
                    a.reject('negated_mobius',left==-right)
        for r in range(j+1):
            count=comb(j,r)**2*factorial(r)
            a.check('matching_count',count==comb(j,r)*factorial(j)//factorial(j-r))
            a.check('moment_bound',count<=comb(j,r)**2*j**r)

    def size(n):
        count=0
        for p in primes:
            while n%p==0:
                count+=1
                n//=p
        return count
    # Complete matchings dominate maximal prime cancellation termwise.
    for j in range(1,4):
        totals=Counter()
        for A in product(primes,repeat=j):
            for B in product(primes,repeat=j):
                ca=Counter(A)
                cb=Counter(B)
                matched=sum((ca & cb).values())
                d=f=1
                for p,t in zip(A,B):
                    d*=p
                    f*=t
                k=gcd(d,f)
                a.check('matched_gcd',size(k)==matched and size(d//k)+size(f//k)==2*(j-matched))
                term=F(4**matched*6**(2*(j-matched)),d*f//k)
                per_prime=F(1)
                for p in primes:
                    per_prime*=F(4,p)**min(ca[p],cb[p])*F(6,p)**abs(ca[p]-cb[p])
                a.check('weight_factorization',term==per_prime)
                totals[matched]+=term
        for r,b in totals.items():
            major=comb(j,r)**2*factorial(r)*(4*H)**r*(6*H)**(2*(j-r))
            a.check('slot_domination',b<=major)
    # A one-sided localization cannot be obtained by bounding the multiplier's norm.
    # Test the polarized inequality with an arbitrary vector in each slot.
    for x,y,r,t in product(range(-4,5),repeat=4):
        z=x*r+y*t
        a.check('one_cutoff',z*z<=(x*x+y*y)*(r*r+t*t))
        for w in (F(1,2),F(2,3)):
            a.check('resample',((1-w)*x+w*y)**2<=(1-w)*x*x+w*y*y)
    return a.receipt(dict(primes=list(primes),max_power=6,H=H))


EXPECTED = {'onecutb': '5e8afd71fabf9be417036e18653715ee0b91322bb40a165e6972cee67770a40e'}
MUTATIONS = [('convolution', 'onecutb', 'z[n*m]+=x*y', 'z[n*m]=x*y'), ('paired numerator', 'onecutb', 'A,B=d//k,f//k', 'A,B=d,f'), ('paired factor', 'onecutb', 'paired+=t*u*', 'paired+=t*t*'), ('unmatched factor', 'onecutb', 'F(factorial(j),factorial(j-r))', 'F(1,factorial(j-r))'), ('slot length', 'onecutb', '2**j,n', '2**(j-1),n'), ('lost primes', 'onecutb', 'if gcd(m,n)==1', 'if gcd(m,n)>1'), ('mobius signs', 'onecutb', 'right=sum(mu(l)*', 'right=sum(abs(mu(l))*'), ('diagonal shift', 'onecutb', 'if n%l==0', 'if n%l==1'), ('matching slots', 'onecutb', 'count=comb(j,r)**2', 'count=comb(j,r)'), ('common gcd', 'onecutb', 'ca & cb', 'ca | cb'), ('wrong common weight', 'onecutb', 'd*f//k', 'd*f'), ('slot majorant', 'onecutb', '(4*H)**r', '(2*H)**r'), ('wrong count', 'onecutb', 'size(f//k)==2*(j-matched)', 'size(f//k)==(j-matched)'), ('square norm', 'onecutb', 'r*r+t*t', 'r*r'), ('wrong resampling', 'onecutb', '(1-w)*x+w*y', '(1+w)*x+w*y')]


def main():
    checks = excluded = killed = 0
    for name, expected in EXPECTED.items():
        result = globals()['run_'+name]()
        actual = commitment(result)
        if '--details' in sys.argv:
            print(encode(result).decode(), end='')
        require(actual == expected, (name, actual))
        nc = sum(result['checks'].values())
        nn = sum(result['negative_controls'].values())
        checks += nc
        excluded += nn
        print(name, actual, nc, nn)
    # Compile isolated single changes to the calculation. Each must be
    # detected by a mathematical assertion or change the exact result.
    kernel = Path(__file__).read_text().split('\nEXPECTED = ', 1)[0]
    for label, name, old, new in MUTATIONS:
        require(kernel.count(old) == 1 and old != new, ('mutation anchor', label))
        env = {'__name__': 'mutant'}
        exec(compile(kernel.replace(old, new), label, 'exec'), env)
        try:
            bad = env['run_'+name]()
        except ValueError:
            killed += 1
        else:
            require(commitment(bad) != EXPECTED[name], ('mutation survived', label))
            killed += 1
    print('PASS', checks, 'checks', excluded, 'negative controls', killed, 'mutations killed')


if __name__ == '__main__':
    main()
