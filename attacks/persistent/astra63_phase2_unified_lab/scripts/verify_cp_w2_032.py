#!/usr/bin/env python3
"""CP-W2-032. Exact arithmetic, independent of other files. Python standard library."""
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
def divs(n):
    return tuple(d for d in range(1,n+1) if n%d==0)


@lru_cache(None)
def mu(n):
    return 1 if n==1 else -sum(mu(d) for d in divs(n) if d<n)


@lru_cache(None)
def phi(n):
    return sum(gcd(n,t)==1 for t in range(n))


def chars(n):
    # Character values are additive exponents modulo |(Z/n)^*|.
    U=[x for x in range(n) if gcd(x,n)==1]
    e=len(U)
    maps=[{1%n:0}]
    for x in U:
        if x in maps[0]:
            continue
        y=x
        r=1
        while y not in maps[0]:
            y=(y*x)%n
            r+=1
        maps=[{h*pow(x,k,n)%n:(v+k*w)%e for h,v in c.items() for k in range(r)}
              for c in maps for w in range(e) if (r*w-c[y])%e==0]
    return maps


@lru_cache(None)
def trace(q,b):
    return F(sum(d*mu(q//d) for d in divs(gcd(q,b))),phi(q))


def run_bulkc():
    a=Audit()
    for n in range(1,50):
        e=phi(n)
        U=chars(n)
        a.check('enumeration',len(U)==e and all(len(c)==e for c in U))
        # Primitive iff nontrivial on every kernel to a maximal proper divisor.
        P=[c for c in U if all(any(c[x] for x in c if (x-1)%d==0)
                             for d in divs(n) if d<n)]
        a.check('primitive_count',len(P)==sum(phi(d)*mu(n//d) for d in divs(n)))
        for t in U[0]:
            for sign in (-1,1):
                value=sum(trace(e,c[t]) for c in P if (1 if not c[-1%n] else -1)==sign)
                right=sum(mu(n//d)*phi(d)*(int((t-1)%d==0)+sign*int((t+1)%d==0)) for d in divs(n))
                a.check('primitive_sign',2*value==right)
                if sign<0 and value:
                    a.reject('lost_half',value==right)
    for p in (2,3,5,7,11,13):
        gp=F(p-2,p-1)
        gp2=F(p-1,p)
        a.check('euler_weight',(1-F(1,p))*(1+gp/p+gp2/(p*(p-1)))==1-F(1,p*p)-F(1,p**3))
        a.check('euler_difference',gp2-gp==F(1,p*(p-1)))
    for u,v,M in ((1,1,1),(2,3,5),(3,3,2),(6,4,3),(1,5,6)):
        L=u*v*M
        J,Q,B=4,25,12
        lhs={}
        rhs={}
        unsigned={}
        for j in range(1,J+1):
            if gcd(j,L)>1 or not mu(j):
                continue
            for sig,n,l in product((-1,1),range(1,B+1),range(1,B+1)):
                if gcd(n*l,j)!=1:
                    continue
                diff=u*n-sig*v*l
                if diff==0:
                    continue
                for d in range(1,Q//j+1):
                    if diff%d==0 and gcd(d,L*n*l)==1:
                        m=d*j
                        lhs[m,sig,n,l]=lhs.get((m,sig,n,l),0)+mu(j)*F(m*phi(d),phi(m))
                for k in divs(gcd(n,l)):
                    if gcd(k,j*L)!=1 or not mu(k):
                        continue
                    A=u*(n//k)-sig*v*(l//k)
                    for h0 in divs(abs(A)):
                        h=h0 if A>0 else -h0
                        D=A//h
                        d=k*D
                        m=j*d
                        if m>Q:
                            continue
                        a.check('inverse_difference',diff==h*d and m>0)
                        for g in divs(j):
                            for t in divs(L):
                                if A%(h*g*t):
                                    continue
                                key=(m,sig,n,l)
                                w=F(j*d,phi(j)*g)*mu(j)*mu(k)*mu(g)*mu(t)
                                rhs[key]=rhs.get(key,0)+w
                                unsigned[key]=unsigned.get(key,0)+abs(w)
        for key in lhs.keys()|rhs.keys():
            a.check('reindex_tuple',lhs.get(key,0)==rhs.get(key,0))
            if not lhs.get(key,0) and unsigned[key]:
                a.reject('absolute_weights',unsigned[key]==lhs.get(key,0))

    # Parseval on unit strata compared with the collision count in a pushed residue vector.
    for b in range(1,22):
        for u,j in product(range(1,7),(1,2,3,10)):
            mod=b//gcd(u,b)
            vec=[0]*b
            for n in range(1,55):
                if gcd(n,j)==1:
                    vec[u*n%b]+=n%11-4
            expected=sum(x*x for x in vec)
            got=F(0)
            for r in divs(mod):
                if gcd(r,j)>1:
                    continue
                q=mod//r
                w=[0]*q
                for n in range(1,54//r+1):
                    if gcd(n,q*j)==1:
                        w[n%q]+=(n*r)%11-4
                for c in chars(q):
                    e=phi(q)
                    got+=sum(w[x]*w[y]*trace(e,(c[x]-c[y])%e) for x in c for y in c)/e
            a.check('residue_isometry',got==expected)
            if u>1 and mod<b and expected:
                a.reject('inflate_label',got*u==expected)
    for x,y in product(range(-2,3),repeat=2):
        R=[sum(x**i*y**(r-i) for i in range(r+1)) for r in range(24)]
        for k,l in product(range(1,12),range(12)):
            h=R[k]*R[l]-(x*y*R[k-1]*R[l-1] if l else 0)
            a.check('dilated_euler',h==R[k+l])
    return a.receipt(dict(moduli=49,labels=5,residue_limit=21))


EXPECTED = {'bulkc': '682439eaf772177576fc0b9de5e1d7fcebf50b4cf078b4f361abad863f9ab2f0'}
MUTATIONS = [('primitive', 'bulkc', 'if all(any(c[x]', 'if any(any(c[x]'), ('wrong parity', 'bulkc', 'if not c[-1%n]', 'if c[-1%n]'), ('missing reflection', 'bulkc', '+sign*int((t+1)%d==0)', '+int((t+1)%d==0)'), ('primitive factor', 'bulkc', 'mu(n//d)*phi(d)*', 'phi(d)*'), ('local diagonal', 'bulkc', '-F(1,p**3)', '+F(1,p**3)'), ('local difference', 'bulkc', 'gp2-gp==', 'gp2+gp=='), ('opposite variable', 'bulkc', 'sig*v*(l//k)', 'v*(l//k)'), ('overwrite rows', 'bulkc', 'lhs.get((m,sig,n,l),0)+mu(j)', 'mu(j)'), ('negative h', 'bulkc', 'if A>0 else -h0', 'if A>0 else h0'), ('missed cofactor', 'bulkc', 'd=k*D', 'd=D'), ('lost congruence', 'bulkc', 'A%(h*g*t)', 'A%(h*g)'), ('missed shared divisor', 'bulkc', 'for k in divs(gcd(n,l))', 'for k in (1,)'), ('weight denominator', 'bulkc', 'phi(j)*g', 'phi(j)'), ('no sign cancellation', 'bulkc', '*mu(k)*mu(g)', '*mu(g)'), ('cofactor sign', 'bulkc', '*mu(j)*mu(k)', '*mu(k)'), ('nonunit push', 'bulkc', 'mod=b//gcd(u,b)', 'mod=b'), ('unit stratum', 'bulkc', 'if gcd(n,q*j)==1', 'if gcd(n,q)==1'), ('residue trace', 'bulkc', '(c[x]-c[y])%e', '(c[x]+c[y])%e'), ('coprime lift', 'bulkc', 'if gcd(r,j)>1', 'if gcd(r,j)>2'), ('shifted local factor', 'bulkc', 'x*y*R[k-1]', 'x*y*R[k]')]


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
