#!/usr/bin/env python3
"""CP-W2-042. Exact arithmetic, independent of other files. Python standard library."""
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


from math import gcd,comb


def phi(n):
    return sum(gcd(j,n)==1 for j in range(n))


def prime(n):
    return n>=2 and all(n%d for d in range(2,n) if d*d<=n)


def factors(n):
    return [p for p in range(2,n+1) if n%p==0 and prime(p)]


def moebius(n):
    P=factors(n)
    return 0 if any(n%(p*p)==0 for p in P) else (-1)**len(P)


def group(m):
    units=[i for i in range(1,m) if gcd(i,m)==1]
    n=len(units)
    P=next(i*n+1 for i in range(1,1000) if prime(i*n+1))
    roots=[x for x in range(1,P) if pow(x,n,P)==1]
    chars=[{1:1}]
    for a in units:
        if a in chars[0]:
            continue
        t=1
        while pow(a,t,m) not in chars[0]:
            t+=1
        extended=[]
        for f in chars:
            for y in roots:
                if pow(y,t,P)==f[pow(a,t,m)]:
                    extended.append({pow(a,j,m)*v%m:pow(y,j,P)*w%P
                                     for j in range(t) for v,w in f.items()})
        chars=extended
    require(len(chars)==n,('dual',m))
    primitive=[f for f in chars if all(any(f[i]!=1 and (i-1)%(m//p)==0 for i in units)
                                       for p in factors(m))]
    return P,units,chars,primitive


def run_hitlaw():
    a=Audit()
    for m in range(3,60):
        P,units,chars,prims=group(m)
        ds={d:phi(d)*moebius(m//d) for d in range(1,m+1) if m%d==0}
        a.check('primitive_count',sum(ds.values())==len(prims))
        a.check('empty_class',(m%4==2)==(not prims))
        for sign in (-1,1):
            chosen=[f for f in prims if f[m-1]==sign%P]
            for i in units:
                direct=sum(f[i] for f in chosen)%P
                plus=sum(v for d,v in ds.items() if (i-1)%d==0)
                minus=sum(v for d,v in ds.items() if (i+1)%d==0)
                val=plus+sign*minus
                a.check('primitive_parity',2*direct%P==val%P)
                if minus:
                    a.reject('forget_sign',val==plus)
                if i!=1:
                    a.check('small_labels',abs(val)<=2*i)
                if i==1 and len(chosen)<len(chars):
                    a.reject('full_dual',val==2*len(chars))
    # Local positive masses of the exact reciprocal, on four rotated phases.
    for r in (3,5,7,11,25,73,199):
        for x,y in product((-1,0,1),repeat=2):
            def mass(j):
                t=(1,0,-1,0)[j%4]
                return F(r**4,(r*r-2*r*x*t+x*x)*(r*r-2*r*y*t+y*y))
            M=[mass(i) for i in range(4)]
            N=sum(M)/4
            for j in range(4):
                other=M[j:]+M[:j]
                ratio=sum(v*w/v for v,w in zip(M,other))/(4*N)
                a.check('likelihood',ratio==1)
                kern=sum(v*w for v,w in zip(M,other))/(4*N**2)
                main=1+F(2*(x+y)**2*(1,0,-1,0)[j],r*r)
                a.check('covariance',abs(kern-main)*r**3<=200)
                if kern!=1:
                    a.reject('forget_reference',kern==1)
                if j%2 and x+y:
                    a.reject('no_rotation',kern==sum(v*v for v in M)/(4*N**2))

    # Formal coefficients in units of log p for the logarithmic derivative.
    for x,y in product((-1,0,1),repeat=2):
        b=[sum(x**i*y**(j-i) for i in range(j+1))**2 for j in range(17)]
        c=[0]
        for k in range(1,len(b)):
            c.append(k*b[k]-sum(c[h]*b[k-h] for h in range(1,k)))
            a.check('log_power',c[k]==x**(2*k)+y**(2*k)+2*(x*y)**k-(2*(x*y)**k if k%2==0 else 0))
            a.check('power_majorant',abs(c[k])<=10**k)
            if k%2==0 and x*y:
                a.reject('keep_square',c[k]==x**(2*k)+y**(2*k)+2*(x*y)**k)
    # Energy reduction on an early / late split, with collisions among late products.
    for r in (2,3,5,7):
        for Y in (16,31,65,119,233):
            out=Counter()
            for n in range(Y//2+1,Y+1):
                k=n
                for p in range(2,r+1):
                    while k%p==0:
                        k//=p
                if k>1:
                    out[k]+=(-1)**(n//k)*(n+2)
            conv=Counter()
            for k,v in out.items():
                for h,w in out.items():
                    conv[k*h]+=v*w
            tau={n:sum(n%d==0 for d in range(1,n+1) if d*d<=n)*2-
                   any(d*d==n for d in range(1,n+1) if d*d<=n) for n in out}
            rhs=sum(tau[k]*v*v for k,v in out.items())
            lhs=sum(v*v for v in conv.values())
            a.check('collision_energy',lhs<=rhs**2)
            if lhs>sum(v*v for v in out.values())**2:
                a.reject('no_multiplicity',lhs<=sum(v*v for v in out.values())**2)
    # Symmetric walks. Reflect after the first upper crossing and check the
    # full endpoint law, including equality at the threshold.
    for n in range(1,14):
        counts=Counter()
        for path in product((-1,1),repeat=n):
            t=0
            m=0
            for i in path:
                t+=i
                m=max(t,m)
            counts[m,t]+=1
        for d in range(1,n+1):
            hit=sum(v for (m,t),v in counts.items() if m>=d)
            above=sum(comb(n,j) for j in range(n+1) if 2*j-n>=d)
            equal=sum(comb(n,j) for j in range(n+1) if 2*j-n==d)
            a.check('reflection',hit==2*above-equal)
            if equal:
                a.reject('boundary_loss',hit==2*above)
            for t in range(-n,d):
                left=sum(v for (m,u),v in counts.items() if m>=d and u==t)
                right=sum(v for (m,u),v in counts.items() if u==2*d-t)
                a.check('continued_endpoint',left==right)
    # Lower and upper level-set costs track the same exponent.
    for q,k,s in product(range(9),range(13),range(29)):
        size=2**q
        mark=2**(q+k)
        norm=2**q
        rare=F(size*norm,mark**2)
        fourth=F(mark**2,norm*size)
        a.check('two_prices',rare*fourth==1)
        a.check('critical_budget',(F(fourth,2**s)<1)==(s>2*k))
        if k:
            a.reject('single_power',rare==F(1,2**k))
    return a.receipt(dict(max_mod=59,max_walk=13,power=16,short_cutoff=233))


EXPECTED = {'hitlaw': '1b232010f87b1a70631ed2aa88bcc0cfc54e4663056c7fa3ff5d10fc4327eb69'}
MUTATIONS = [('primitive deletion', 'hitlaw', 'phi(d)*moebius(m//d)', 'phi(d)'), ('wrong parity', 'hitlaw', 'f[m-1]==sign%P', 'f[m-1]==(-sign)%P'), ('reverse dual', 'hitlaw', 'val=plus+sign*minus', 'val=plus-sign*minus'), ('neglected two', 'hitlaw', 'm%4==2', 'm%4==0'), ('phase density', 'hitlaw', 'sum(v*w/v', 'sum(v*w'), ('cross term', 'hitlaw', '1+F(2*(x+y)**2', '1+F((x+y)**2'), ('angular sign', 'hitlaw', '**2*(1,0,-1,0)[j]', '**2*(1,0,1,0)[j]'), ('power derivative', 'hitlaw', 'k*b[k]-sum', 'k*b[k]+sum'), ('omit numerator', 'hitlaw', 'if k%2==0 else 0', 'if k%2==1 else 0'), ('multiplicity', 'hitlaw', 'rhs=sum(tau[k]*v*v', 'rhs=sum(v*v'), ('product collision', 'hitlaw', 'conv[k*h]', 'conv[k+h]'), ('first passage', 'hitlaw', 't+=i', 't-=abs(i)'), ('integer correction', 'hitlaw', 'hit==2*above-equal', 'hit==2*above'), ('reflected point', 'hitlaw', 'u==2*d-t', 'u==2*d+t'), ('upper event', 'hitlaw', 'mark=2**(q+k)', 'mark=2**(q+2*k)'), ('tail price', 'hitlaw', 'size*norm,mark**2', 'size*norm,mark'), ('square price', 'hitlaw', 'mark**2,norm*size', 'mark,norm*size'), ('normalization exponent', 'hitlaw', '(s>2*k)', '(s>k)')]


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
