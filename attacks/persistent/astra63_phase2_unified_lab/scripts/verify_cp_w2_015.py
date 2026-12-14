#!/usr/bin/env python3
"""CP-W2-015. Exact arithmetic, independent of other files. Python standard library."""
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


"""Paired lift switches and the character correlations they introduce."""
from math import gcd


def run_coupled():
    a = Audit()
    # Exhaust all central strings through length 7 and all permitted switches.
    receipts = {}
    for n in range(2,8):
        tally = 0
        for line in product((1,-1),repeat=n):
            p = [i for i,v in enumerate(line) if v==1]
            q = [i for i,v in enumerate(line) if v==-1]
            for h in (1,2,3):
                pairs = list(zip(p[h-1::h],q[h-1::h]))
                for signs in product((1,-1),repeat=len(pairs)):
                    flipped = list(line)
                    for (i,j),z in zip(pairs,signs):
                        flipped[i],flipped[j] = z,-z
                    a.check('exact central totals',sum(flipped)==sum(line))
                    for t in range(n+1):
                        gain = sum(flipped[:t])-sum(line[:t])
                        supply = abs(sum(line[:t]))
                        a.check('prefix imbalance budget',abs(gain)<=2*(supply//h+1))
                        if gain:
                            a.reject('every prefix identical',gain==0)
                    tally += 1
        receipts[str(n)] = tally
    # Check off-peak characters via exact rational labels. The sum over
    # all residues is compared with the divisor test only on units.
    P = (17,19,23,29,31,37,41,43,47,53,59,61)
    Q = (67,71,73,79,83,89,97,101,103,107,109,113)
    records = []
    for mode in range(5):
        R = []
        for p,q in zip(P,Q):
            R.append((F(p*p),F(q*q),F(p*q),F(p,q),F(q,p))[mode])
        a.check('distinct rational labels',len(set(R))==len(R))
        hits = 0
        for i,j in combinations(range(len(P)),2):
            r,s = R[i],R[j]
            D = r.numerator*s.denominator-r.denominator*s.numerator
            a.check('nonzero integer obstruction',D!=0)
            for m in range(12,74):
                if gcd(m,P[i]*P[j]*Q[i]*Q[j])!=1:
                    continue
                first = r.numerator*pow(r.denominator,-1,m)%m
                second = s.numerator*pow(s.denominator,-1,m)%m
                a.check('orthogonality collision', (first==second)==(D%m==0))
                hits += first==second
                if first==second:
                    a.reject('ignore nontrivial collisions',i==j)
        records.append(hits)
    # Identity used for the paired real variance including cross signs.
    def mul(z,w):
        x,y = z
        u,v = w
        return x*u-y*v,x*v+y*u
    G = list(product(range(-2,3),repeat=2))
    for s,t in product(G,G):
        diag = sum(x*x for x in s+t)
        mixed = mul(s,(t[0],-t[1]))[0]
        other = mul(s,s)[0]+mul(t,t)[0]-2*mul(s,t)[0]
        a.check('both signed mixed terms',2*(s[0]-t[0])**2==diag-2*mixed+other)
        if mixed:
            a.reject('omit signed ratio',2*(s[0]-t[0])**2==diag+other)
    return a.receipt(dict(lines=receipts,collisions=records))


"""Common central flips. Finite covariance, localization and small-ball controls."""
from math import gcd, isqrt, comb


def omega(n):
    count,p = 0,2
    while p*p<=n:
        if n%p==0:
            count += 1
            while n%p==0:
                n //= p
        p += 1
    return count+(n>1)


def central(a):
    # Use Gaussian integers (real, imaginary), a fourth root character.
    C = [(1,0),(0,1),(-1,0),(0,-1)]
    def mul(z,w):
        x,y = z
        u,v = w
        return x*u-y*v,x*v+y*u
    def power(z,j):
        v = (1,0)
        for _ in range(j):
            v = mul(v,z)
        return v
    for s,t in product(C,C):
        f = (-s[0],-s[1])
        g = (-t[0],-t[1])
        a.check('determinant',mul(s,t)==mul(f,g))
        for j in range(1,15):
            v = tuple(x+y for x,y in zip(power(s,j),power(t,j)))
            u = tuple(x+y for x,y in zip(power(f,j),power(g,j)))
            a.check('power sign',u==tuple((-1)**j*x for x in v))
            if j%2 and v!=(0,0):
                a.reject('mutate even powers',u==v)
        for z in C:
            A,B = mul(z,s),mul(z,t)
            diag = mul((s[0],-s[1]),t)[0]
            cross = mul(mul(z,z),mul(s,t))[0]
            a.check('real covariance diagonal plus square',2*A[0]*B[0]==diag+cross)
            if cross:
                a.reject('discard square entrywise',2*A[0]*B[0]==diag)
    for m in range(2,353):
        roots = Counter((x*x)%m for x in range(m) if gcd(x,m)==1)
        a.check('square classes',max(roots.values())<=2**(omega(m)+1))
        if m%8==0 and max(roots.values())>2**omega(m):
            a.reject('lose two-adic copies',max(roots.values())<=2**omega(m))


def sparse(a):
    primes = [k for k in range(2,3900) if all(k%d for d in range(2,isqrt(k)+1))]
    total = F(0)
    for Q in range(2,23):
        cut = primes[Q-1::Q]
        for j in range(0,len(primes),7):
            c = sum(p<=primes[j] for p in cut)
            a.check('global thinning discrepancy',0 <= j+1-Q*c < Q)
            a.check('partial summation at thinning',0<=F(sum(primes[:j+1]),Q)-sum(cut[:c])+primes[j] <= 2*primes[j])
        total += sum((F(1,p) for p in cut),F(0))
    return total


def demod(a):
    # Fourier coefficients of the translate kernel, indexed modulo the site count.
    data = []
    for M in (9,13,17,21,25):
        V = Counter({k:1 for k in range(-(M//2),M//2+1)})
        for j in range(3):
            T = Counter()
            for k,x in V.items():
                for i in (-1,0,1):
                    T[k+i] += x
            V = T
        scale = sum(V.values())
        d = max(V)
        B = d+2
        bands = [{u*B+k for k in V} for u in (-1,1)]
        a.check('demodulation disjoint',not (bands[0]&bands[1]))
        a.reject('move carrier below half width',not ({d+k for k in V}&{-d+k for k in V}))
        for i in range(M):
            C = [x for s,x in V.items() if (s-i)%M==0]
            a.check('constant residue',M*sum(C)==scale)
            a.check('residue square floor',sum(x*x for x in C)*len(C)*M**2 >= scale**2)
        for z in range(18):
            co = {(i,j):((i+3)*(j+z+1))%17-8 for i in range(M) for j in range(2)}
            scores = [(co[(s%M,0)]**2+co[(s%M,1)]**2)*x*x for s,x in V.items()]
            a.check('energy slots',sum(scores)*M**2*3 >= scale**2 * sum(x*x for x in co.values()))
        data.append((M,d,B,scale))
    return data


def ball(a):
    # Gram matrix and exact central concentration in a two-dimensional sign model.
    for t in range(1,7):
        A = [tuple(v) for _ in range(t) for v in [(1,1),(1,-1)]]
        dist = Counter(tuple(sum(e*z[j] for e,z in zip(signs,A)) for j in range(2))
                       for signs in product((1,-1),repeat=2*t))
        for i,j in product(range(2),repeat=2):
            second = sum(n*z[i]*z[j] for z,n in dist.items())
            a.check('signed covariance',second==4**t*sum(z[i]*z[j] for z in A))
        a.check('largest exact atom',max(dist.values())==comb(t,t//2)**2)
        a.reject('one direction only',max(dist.values())==comb(2*t,t))
    for d in range(1,101):
        # 1-x^2/2+x^4/24 <= 1-x^2/3 on the short cosine range.
        t = F(d,100)
        a.check('short Gaussian majorant',0<1-t*t/2+t**4/24<=1-t*t/3)


def run_sparsesigns():
    a = Audit()
    central(a)
    weight = sparse(a)
    data = demod(a)
    ball(a)
    specs = []
    for n in range(51,75):
        c = F(n,100)
        alpha = 2*c
        limit = (alpha-1)/(2*alpha)
        for j in range(1,100):
            kappa = F(j,100)*limit
            gamma = F(1,4)+kappa*alpha/(2*(alpha-1))
            slack = ((gamma-kappa)*alpha-gamma)/8
            a.check('two real bands',0 < kappa < gamma < F(1,2))
            a.check('slot losses',(gamma-kappa)*(alpha-2*slack)>gamma*(1+slack))
            a.reject('forget imaginary readings',(gamma-kappa)*c>gamma)
            a.reject('price past reciprocal limit',(F(1,2)-limit-F(1,1000))*alpha>F(1,2))
        specs.append((c,limit))
    for n in range(10,33):
        L = 2**n
        D = isqrt(L)
        N = 4*L
        for h in (-L,0,L):
            for j in (4*L-3*D//2,4*L+n//20):
                a.check('fixed terminal guard',j-h>F(73,100)*N)
                a.check('same short Euler factors',2*L-j//2+n*n+1<L//8 or n<12)
                if h==L and j<4*L:
                    a.reject('endpoint touch',j-h>=F(3,4)*N)
    return a.receipt(dict(prefix_weight=weight,frames=data,prices=specs))


EXPECTED = {'coupled': '0e4a1a9504365ded860b7c4f90801fc43da9b1e498d1f8c071a7e88db151ac89', 'sparsesigns': '1097f844eaed25a22157fc5ee357e61d83b0df9591a3fd2cdb830685cf4acfb4'}
MUTATIONS = [('one eigenvalue', 'sparsesigns', 'g = (-t[0],-t[1])', 'g = (t[0],t[1])'), ('retain squares with wrong sign', 'sparsesigns', '(-1)**j*x', '-x'), ('Hermitian instead of real', 'sparsesigns', 'diag+cross', 'diag'), ('wrong involution', 'sparsesigns', '(s[0],-s[1])', '(s[0],s[1])'), ('two-adic omission', 'sparsesigns', 'omega(m)+1', 'omega(m)'), ('wrong thinning origin', 'sparsesigns', 'primes[Q-1::Q]', 'primes[Q::Q]'), ('lost harmonic weight', 'sparsesigns', 'F(1,p)', 'F(1,p*p)'), ('carrier touches', 'sparsesigns', 'B = d+2', 'B = d'), ('residue shift', 'sparsesigns', '(s-i)%M', '(s-i)%(M+1)'), ('unpaired directions', 'sparsesigns', '(1,-1)]', '(1,1)]'), ('coin scaling', 'sparsesigns', '4**t*sum', '2**t*sum'), ('invalid cosine cost', 'sparsesigns', '1-t*t/3', '1-t*t/2'), ('single real slot', 'sparsesigns', 'alpha = 2*c', 'alpha = c'), ('halve sparse price', 'sparsesigns', '(alpha-1)/(2*alpha)', '(alpha-1)/alpha'), ('drop a slot per site', 'sparsesigns', 'alpha-2*slack', 'alpha-1'), ('close terminal guard', 'sparsesigns', 'F(73,100)*N', 'F(3,4)*N'), ('wrong short sign', 'sparsesigns', '2*L-j//2', '2*L+j//2'), ('same sign', 'coupled', 'z,-z', 'z,z'), ('thin one side', 'coupled', 'q[h-1::h]', 'q[::1]'), ('forget slack', 'coupled', 'supply//h+1', 'supply//h'), ('lost ratio', 'coupled', 'F(p,q),F(q,p)', 'F(1,1),F(q,p)'), ('divisor plus', 'coupled', 's.denominator-r.denominator', 's.denominator+r.denominator'), ('conjugated diagonal', 'coupled', 'diag-2*mixed', 'diag+2*mixed'), ('missing product', 'coupled', '-2*mul(s,t)[0]', '+2*mul(s,t)[0]')]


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
