#!/usr/bin/env python3
"""CP-W2-033. Exact arithmetic, independent of other files. Python standard library."""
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


from math import gcd
from functools import lru_cache


@lru_cache(None)
def dv(n):
    return tuple(x for x in range(1,n+1) if n%x==0)


@lru_cache(None)
def mmu(n):
    return -sum(mmu(d) for d in dv(n) if d<n) if n>1 else 1


def run_fractionsampleb():
    a=Audit()
    for M in (1,2,3,4,6,10,15):
        for k in range(1,11):
            C=F(1,k)
            for p in dv(M):
                if p>1 and len(dv(p))==2 and k%p:
                    C*=F(p-1,p)
            for h in range(k):
                if gcd(h,k)>1:
                    continue
                for b in list(range(-9,0))+list(range(1,10)):
                    period=k*M*abs(b)
                    observed=0
                    for m in range(1,period+1):
                        v=h*m+b
                        if v%k or gcd(m,M)>1:
                            continue
                        observed+=gcd(v//k,m)==1
                    predicted=C*int(gcd(gcd(M,k),b)==1)*sum(F(mmu(d),d) for d in dv(abs(b)) if gcd(d,M)==1)
                    a.check('exact_profile',F(observed,period)==predicted)
                    if not predicted:
                        a.reject('missing_cutoff',observed)
                    if b>0 and predicted:
                        for t in (F(3,5),F(4,3)):
                            z=b/(k*t)
                            a.check('density_change',F(b,k)/(z*z*t*t)==F(k,b))
                            a.reject('empty_gap',z<1/(2*k))
    # Scale the lattice by B=X^2/Y. Its determinant becomes B and
    # the shortest Euclidean vector determines the row spacing.
    for X,Y in ((7,7),(12,9),(16,32),(21,63),(25,125),(27,9)):
        B=F(X*X,Y)
        for h in range(19):
            theta=F(h,19)
            vv=[]
            for q in range(X+1):
                x=q*theta
                for p in (int(x),int(x)+1):
                    if p==q==0:
                        continue
                    H2=F(X*q,Y)**2+X**2*(p-x)**2
                    vv.append((H2,q,p))
            H2,q,p=min(vv)
            a.check('primitive_shortest',gcd(p,q)==1 and H2<=4*B)
            for mul in range(-8,9):
                if not mul:
                    continue
                r,s=mul*q,mul*p
                a.check('exceptional_line',sum(mmu(i) for i in dv(gcd(r,s)))==int(abs(mul)==1))
                a.check('primitive_multiplicity',gcd(r,s)==abs(mul))
            for m in range(X,2*X+1):
                x=m*theta
                for n in (int(x)-1,int(x),int(x)+1):
                    dx=F(X*m,Y)
                    dy=X*(n-x)
                    cross=F(X*q,Y)*dy-X*(p-q*theta)*dx
                    a.check('row_coordinate',cross==B*(q*n-p*m))
                    if cross and abs(dy)<=dx:
                        d=gcd(n,m)
                        a.check('layer_cutoff',d*d<=8*H2)
                        a.reject('nonprimitive_divisor',(q*n-p*m)%d)
            if q:
                s=(-pow(p,-1,q))%q
                t=(1+p*s)//q
                a.check('basis',q*t-p*s==1)
                for M in (2,3,6):
                    units=sum(gcd(i*q+j*s,M)==1 for i,j in product(range(M),repeat=2))
                    a.check('row_density',units==M*sum(gcd(i,M)==1 for i in range(M)))
    # A direct separation bound and equality at a missing center.
    for X in (10,15,21,32):
        for M in (1,4,9):
            samples=sorted(F(n,m) for m in range(X,2*X+1) if gcd(M,m)==1
                           for n in range(m) if gcd(n,m)==1)
            for u,v in zip(samples,samples[1:]+[1+samples[0]]):
                a.check('spacing',v-u>=F(1,4*X*X))
            for k in range(1,7):
                for h in range(k):
                    if gcd(k,h)==1:
                        center=F(h,k)
                        dist=min(min(abs(u-center),1-abs(u-center)) for u in samples)
                        a.check('profile_hole',dist>=F(1,2*k*X))
    return a.receipt(dict(profile_max_denominator=10,local_cutoff=9,density_moduli=[1,2,3,4,6,10,15]))


EXPECTED = {'fractionsampleb': '1479344085f0a458a0d57dd1ee10c1570c83cf749a81d916a0adcb0adc4a279d'}
MUTATIONS = [('density period', 'fractionsampleb', 'C=F(1,k)', 'C=F(1,k+1)'), ('shared primes', 'fractionsampleb', 'and k%p:', 'and not k%p:'), ('lattice cutoff', 'fractionsampleb', 'gcd(gcd(M,k),b)', 'gcd(M,b)'), ('excluded factors', 'fractionsampleb', 'if gcd(d,M)==1', 'if gcd(d,M)>1'), ('mobius sign', 'fractionsampleb', 'F(mmu(d),d)', 'F(abs(mmu(d)),d)'), ('nonreduced samples', 'fractionsampleb', 'observed+=gcd(v//k,m)==1', 'observed+=1'), ('imprimitive lift', 'fractionsampleb', 'if v%k or gcd(m,M)>1:', 'if v%k:'), ('profile scale', 'fractionsampleb', 'z=b/(k*t)', 'z=b*k/t'), ('density derivative', 'fractionsampleb', 'F(b,k)/(z*z*t*t)', 'F(b,k)/(z*t*t)'), ('determinant', 'fractionsampleb', 'B=F(X*X,Y)', 'B=F(X,Y)'), ('shortest vector', 'fractionsampleb', 'gcd(p,q)==1', 'gcd(p,q)>1'), ('layer orientation', 'fractionsampleb', 'B*(q*n-p*m)', 'B*(q*n+p*m)'), ('line count', 'fractionsampleb', 'int(abs(mul)==1)', 'int(mul==1)'), ('row scale', 'fractionsampleb', 'dx=F(X*m,Y)', 'dx=F(X*m,Y+1)'), ('row separation', 'fractionsampleb', 'd*d<=8*H2', 'd*d<=H2/100'), ('basis sign', 'fractionsampleb', 'q*t-p*s==1', 'q*t+p*s==1'), ('unit rows', 'fractionsampleb', 'gcd(i*q+j*s,M)', 'gcd(i*q,M)'), ('spacing scale', 'fractionsampleb', 'F(1,4*X*X)', 'F(1,X*X)'), ('profile gap', 'fractionsampleb', 'F(1,2*k*X)', 'F(1,k*X)')]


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
