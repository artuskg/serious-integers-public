#!/usr/bin/env python3
"""CP-W2-012. Exact arithmetic, independent of other files. Python standard library."""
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


"""Finite signed terminal identity and the reduction to coprime first powers."""
from math import gcd, factorial


def fourier(a):
    p,k = 65537,256
    w = [pow(3,j*256,p) for j in range(k)]
    require(w[k//2] == p-1,'primitive root')
    def value(terms,x):
        return sum(c*w[(d*x)%k] for d,c in terms)%p
    def integral(fn):
        return sum(fn(x) for x in range(k))*pow(k,-1,p)%p
    def direct(f):
        return {j:integral(lambda x:value(f,x)*w[-j*x%k]) for j in range(-70,71)}
    moments = []
    for centre in [0,3,-9]:
        # A translated real band test.
        f = [(j,(5-abs(j))*w[-j*centre%k]) for j in range(-4,5)]
        fhat = direct(f)
        first = [(-d,(7*d+1)*w[(5*d)%k]) for d in range(1,36)]
        other = [(d,(7*d+1)*w[(-5*d)%k]) for d in range(1,36)]
        pilot = [(0,1)]+[(d,(3*d+7)*w[-3*d%k]) for d in (6,8,11,14,17,20,23,26)]
        prod = [(i+j,x*y%p) for i,x in pilot for j,y in pilot]
        for s in range(26,36):
            def part(data):
                return sum(v*amp*fhat[s-r-q] for q,v in data for r,amp in prod)%p
            def observe(x):
                density = 64-value(first,x)-value(other,x)
                return density*value(pilot,x)**2*value(f,x)*w[-s*x%k]
            arch = part([(0,64)])
            left,right = part(first),part(other)
            actual = integral(observe)
            a.check('physical to frequency', actual==(arch-left-right)%p)
            a.reject('only product sign', actual==(arch-right)%p)
            a.reject('no middle integral', actual==(-left-right)%p)
            a.reject('reverse insertion', actual==(arch-2*left)%p)
            for d,c in prod:
                if d>s+4:
                    a.check('opposite half only',all(fhat[s-d-r]==0 for r,v in other))
                if d<s-4:
                    a.check('same half only',all(fhat[s-d-r]==0 for r,v in first))
                if d and s>=30:
                    a.check('inward shift',-29<=d-s<=29)
            moments.append((arch,left,right,actual))
    return moments


def arithmetic(a):
    primes = (11,13,17,19,23)
    words = []
    for j in range(4):
        for ls in product(primes,repeat=j):
            n = coeff = 1
            for p in ls:
                n *= p
                coeff *= (1+p%3)
            words.append((n,F(coeff,factorial(j)),ls))
    H = Counter()
    for n,u,v in words:
        for m,w,W in words:
            H[n*m] += u*w
    a.check('monic',H[1]==1)
    branches = Counter()
    for d,b in H.items():
        powers = sum(d%p==0 for p in primes)
        squarefree = all(d%(p*p)!=0 for p in primes)
        if squarefree:
            guess = 1
            for p in primes:
                if d%p==0:
                    guess *= 1+p%3
            splits = sum(factorial(powers)//(factorial(j)*factorial(powers-j))
                         for j in range(max(0,powers-3),min(powers,3)+1))
            a.check('exact squarefree slice',b==splits*guess)
        for n in (1,2,3,4,5,6,7,8,9,10):
            for p in (7,11,13,17,19,23,29):
                rat = F(p,n*d)
                if d%p == 0:
                    a.check('reduced to ordinary',rat==F(1,n*(d//p)))
                    branches['common'] += 1
                elif not squarefree:
                    branches['repetitions'] += 1
                elif p>10:
                    a.check('no short cancellation',rat.numerator==p and rat.denominator==n*d)
                    branches['coprime'] += 1
                else:
                    branches['small numerator'] += 1
                if p>10:
                    a.check('short part',n==n*d//rough(n*d,primes))
        if not squarefree:
            a.reject('all powers distinct', d==rough(d,primes,False))
    a.check('four branches',len(branches)==4)
    return dict(branches)


def rough(n,primes,repeat=True):
    v = 1
    for p in primes:
        while n%p==0:
            v *= p
            n //= p
            if not repeat:
                break
    return v

def ranges(a):
    costs = []
    for i in range(21,80):
        t = F(i,20)
        alpha = (1+t)/2
        beta = (1+t/4)/2
        rho = (1+beta)/2
        lam = (1+t/4)/2
        gamma = (1+max(beta,1/alpha))/2
        delta = min(F(1,20),(beta-t/4)/2,(lam-t/4)/2)
        a.check('shell smoothing',alpha*gamma>1 and beta<gamma and beta<rho<1)
        a.check('collar',t/4-lam < -delta)
        a.check('two factors',t/4-beta < -delta)
        a.check('tails',t-7*F(3,4)<-delta and t-10*F(3,4)<-delta)
        if t>=2:
            a.reject('one factor',t/4-beta/2 < -delta)
        costs.append(delta)
    # The repeated slot uses all characters, with a separate estimate past sqrt(X).
    for m in range(7,241):
        small = [j for j in range(1,m) if j*j<m and gcd(j,m)==1]
        a.check('below square root',len(set(j*j%m for j in small))==len(small))
        square = Counter((j*j)%m for j in range(1,m) if gcd(j,m)==1)
        omega = sum(m%p==0 and all(p%q for q in range(2,p)) for p in range(2,m+1))
        a.check('square class roots',max(square.values())<=2**(omega+1))
        a.reject('large square unique',len(square)==sum(square.values()))
    return min(costs),max(costs)


def run_mixed():
    a = Audit()
    data = fourier(a)
    branches = arithmetic(a)
    costs = ranges(a)
    return a.receipt(dict(terms=data, labels=branches, exponents=costs))


EXPECTED = {'mixed': '95bd9b174748272f0d7fe6ee2c9afe17a41aae34dbc3742a0726568d6fcf8c69'}
MUTATIONS = [('reflected test', 'mixed', 'w[-s*x%k]', 'w[s*x%k]'), ('loss of phase', 'mixed', 'w[-j*x%k]', 'w[j*x%k]'), ('one factor', 'mixed', 'value(pilot,x)**2', 'value(pilot,x)**1'), ('drop arch', 'mixed', 'arch = part([(0,64)])', 'arch = part([(0,0)])'), ('cross sign', 'mixed', 'left,right = part(first),part(other)', 'left,right = part(other),part(other)'), ('unpaired Fourier shift', 'mixed', 's-r-q', 's-r+q'), ('wrong factorial', 'mixed', 'F(coeff,factorial(j))', 'F(coeff,1)'), ('omit split', 'mixed', 'H[n*m] += u*w', 'H[n*m] += u'), ('product numerator', 'mixed', 'rat = F(p,n*d)', 'rat = F(1,n*d*p)'), ('forget repeats', 'mixed', 'if not repeat:', 'if True:'), ('mask support', 'mixed', 'if d%p == 0:', 'if d%p == 0 and p!=11:'), ('shell gamma', 'mixed', 'gamma = (1+max(beta,1/alpha))/2', 'gamma = (1+min(beta,1/alpha))/2'), ('fixed depth', 'mixed', 'beta = (1+t/4)/2', 'beta = t/4'), ('narrow collar', 'mixed', 'lam = (1+t/4)/2', 'lam = t/4'), ('drop small primes', 'mixed', 'j*j<m and gcd(j,m)==1', 'j<m and gcd(j,m)==1'), ('nonunits', 'mixed', 'if gcd(j,m)==1)', 'if gcd(j,m)>=1)')]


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
