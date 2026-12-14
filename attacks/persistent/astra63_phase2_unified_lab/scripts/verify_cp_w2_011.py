#!/usr/bin/env python3
"""CP-W2-011. Exact arithmetic, independent of other files. Python standard library."""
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


"""Ordered pairs, short Dirichlet factors, Hilbert certificates and rational labels."""
from math import gcd


def divisors(n):
    return [x for x in range(1,n+1) if n%x==0]


def convolve(x,y):
    return {n:sum(x[d]*y[n//d] for d in divisors(n)) for n in x}


def l2norm(x):
    return sum(F(v*v,n) for n,v in x.items())


def factors(a):
    z = []
    for N in range(2,35):
        for w in range(5):
            x = {j: ((j**2+3*w+1)%7-3) for j in range(1,N+1)}
            y = {j: ((j**3-j+w)%11-5) for j in x}
            c = convolve(x,y)
            u = F(0)
            for n,v in c.items():
                vals = [x[j]*y[k] for j,k in product(x,y) if j*k==n]
                a.check('convolution', sum(vals)==v and len(vals)==len(divisors(n)))
                a.check('divisor Cauchy', v*v<=len(vals)*sum(b*b for b in vals))
                u += F(v*v,n*len(vals))
            a.check('short lower',u<=l2norm(x)*l2norm(y))
            z.append(u)
    central = [F(1)]
    for j in range(1,32):
        central.append(central[-1]*F(2*j-1,2*j))
        a.check('half power convolution', sum(central[k]*central[j-k] for k in range(j+1))==1)
        if j>1:
            a.reject('drop repeated factors', 2*central[j]==1)
    return (min(z),max(z))


def dot(x,y):
    return sum(u*v for u,v in zip(x,y))


def pairs(a):
    counts = []
    for i in range(1,5):
        for j in range(1,5):
            g = i*i+j*j
            e,z = (i,j), (-j,i)
            a.check('orthogonal pair',dot(e,z)==0 and dot(z,z)==g)
            for r,s,t in product(range(-3,4), repeat=3):
                x, y = (r,s), (s,t)
                # A nonsymmetric pure tensor, then take its symmetric part.
                A = dot(e,x)*dot(e,y)
                B = dot(z,x)*dot(e,y)+dot(z,y)*dot(e,x)
                a.check('trace-norm dual', B*B<=g*g*dot(x,x)*dot(y,y))
                v = [F(dot(e,y)*x[k]+dot(e,x)*y[k],2) for k in range(2)]
                a.check('factor of two', 4*(g*dot(v,v)-A*A)==B*B)
                if r*s*t and B:
                    a.reject('missing transpose',g*dot(v,v)-A*A==B*B)
                # Cross-difference at two formal singleton sites.
                def c(h,k):
                    return F(dot(h,x)*dot(k,y)+dot(h,y)*dot(k,x),2)
                p,q = (i+1,j),(i,j+1)
                err = c(p,q)-c(p,e)-c(e,q)+A
                a.check('boundary derivative',err==F(r*t+s*s,2))
            counts.append(g)
    return counts


def group_audit(a):
    def even(x):
        return sum(x[i]>x[j] for i in range(5) for j in range(i+1,5))%2==0
    G = [x for x in permutations(range(5)) if even(x)]
    table = [[G.index(tuple(u[t] for t in v)) for v in G] for u in G]
    def order(i):
        v = i
        for k in range(1,6):
            if v==0:
                return k
            v = table[v][i]
        require(False,'permutation order')
    left = [i for i in range(60) if order(i)==3]
    right = [i for i in range(60) if order(i)==5]
    a.check('class sizes',len(left)==20 and len(right)==24)
    for i,j in product(left,right):
        stack = [0]
        seen = {0}
        for v in stack:
            for w in (i,j):
                c = table[v][w]
                if c not in seen:
                    seen.add(c)
                    stack.append(c)
        a.check('forced full group',len(seen)==60)
        a.reject('commuting axes',table[i][j]==table[j][i])

def tripod(a):
    X,B = 32,2
    bound = X**4*B**2
    primes = [p for p in range(2,513) if len(divisors(p))==2]
    outer = [p for p in primes if 256<p<512]
    seen = set()
    logs = {pow(2,j,37):j for j in range(36)}
    require(len(logs)==36,'primitive root')
    for p,q,n in product(outer[::2],outer[1::2],range(1,B+1)):
        d = n*p*q
        for r in primes:
            if not (2*X<r<min(p,q) and 99*d <= 100*X**2*r <= 101*d):
                continue
            a.check('strict cap',d*r>bound)
            phase = (logs[r%37]-logs[n%37]-logs[p%37]-logs[q%37])%36
            a.check('true conjugations',pow(2,phase,37)==r*pow(d,-1,37)%37)
            if r%37 not in (1,36):
                a.reject('last slot reversed',pow(2,phase,37)==pow(r*d,-1,37))
            value = F(r,d)
            a.check('reduced',value.numerator==r and value.denominator==d)
            a.check('injective',value not in seen)
            seen.add(value)
            # Every same-ratio numerator is r times the denominator multiplier.
            for t in range(2,1+bound//d):
                a.check('no higher power',t%r!=0 and gcd(r,t)==1)
            a.reject('opposite orientation', value == F(1,d*r))
    a.check('triples',len(seen)>100)
    # If the denominator cutoff is relaxed a square can repeat precisely this label.
    for p in outer:
        a.reject('unbounded product',F(p,5)!=F(p*p,5*p))
    return len(seen),min(seen),max(seen)


def run_cross():
    a = Audit()
    group_audit(a)
    return a.receipt(dict(factor=factors(a), rays=pairs(a), mixed=tripod(a)))


EXPECTED = {'cross': 'e43f23e6840f9fe5fa04e1c71188d8d9095cafd00b1ab74dd3954bf37b3613d5'}
MUTATIONS = [('short convolution', 'cross', 'x[d]*y[n//d]', 'x[d]*y[d]'), ('unit log norm', 'cross', 'F(v*v,n) for n,v in x', 'F(v*v,n*n) for n,v in x'), ('divisor weight', 'cross', 'F(v*v,n*len(vals))', 'F(v*v,n)'), ('local square root', 'cross', 'F(2*j-1,2*j)', 'F(2*j+1,2*j)'), ('orthogonal test', 'cross', 'e,z = (i,j), (-j,i)', 'e,z = (i,j), (j,i)'), ('only one order', 'cross', 'B = dot(z,x)*dot(e,y)+dot(z,y)*dot(e,x)', 'B = dot(z,x)*dot(e,y)'), ('symmetrization', 'cross', 'F(dot(e,y)*x[k]+dot(e,x)*y[k],2)', 'F(dot(e,y)*x[k]+dot(e,x)*y[k],1)'), ('double difference', 'cross', 'err = c(p,q)-c(p,e)-c(e,q)+A', 'err = c(p,q)+c(p,e)-c(e,q)+A'), ('cyclic only', 'cross', 'for w in (i,j):', 'for w in (i,i):'), ('short conjugation', 'cross', '-logs[n%37]', '+logs[n%37]'), ('rough conjugation', 'cross', '-logs[q%37]', '+logs[q%37]'), ('prime conjugation', 'cross', '(logs[r%37]-logs', '(-logs[r%37]-logs'), ('extra length', 'cross', 'bound = X**4*B**2', 'bound = X**5*B**2'), ('drop one denominator', 'cross', 'd = n*p*q', 'd = p*q'), ('numerator times denominator', 'cross', 'value = F(r,d)', 'value = F(1,r*d)')]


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
