#!/usr/bin/env python3
"""CP-W2-043. Exact arithmetic, independent of other files. Python standard library."""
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


def run_twoscale():
    a=Audit()
    # Exact moments of weighted prime powers, with a differentiated factor.
    primes=(2,3,5,7)
    for j in range(1,8):
        for shift in (-3,-2,1):
            z={p:p%5+shift for p in primes}
            v={p:z[p]*(p+1) for p in primes}
            norm=sum(c*c for c in z.values())
            dnorm=sum(c*c for c in v.values())
            c=Counter({1:1})
            d=Counter()
            for t in range(j):
                nextc,nextd=Counter(),Counter()
                for n,w in c.items():
                    for p,b in z.items():
                        nextc[n*p]+=b*w
                        nextd[n*p]+=b*d[n]+v[p]*w
                c,d=nextc,nextd
            exact=sum(b*b for b in c.values())
            dexact=sum(b*b for b in d.values())
            full=factorial(j)*norm**j
            a.check('factorial',exact<=full)
            a.check('product_rule',dexact<=j*j*factorial(j)*dnorm*norm**(j-1))
            for n,b in c.items():
                val=n
                count=0
                jac=0
                for p in primes:
                    while val%p==0:
                        val//=p
                        count+=1
                        jac+=p+1
                a.check('slot_count',val==1 and count==j)
                a.check('normalized_derivative',d[n]==jac*b)
            if j>=2:
                a.reject('no_diagonal',exact<=norm**j)
                a.reject('all_distinct',exact==full)
    # Each damped interval fits at the endpoint of the sieve.
    for h in range(1,9):
        J=2**h
        for b in (7,11,19,41):
            upper=2*b*J
            blocks=[(0,2*b,J)]+[(b*J//(2**i),2*b*J//(2**i),2**i) for i in reversed(range(h))]
            for k,(low,high,j) in enumerate(blocks):
                a.check('length',high*j==upper and (k==0 or low*j==upper//2))
                a.check('partition',low==(blocks[k-1][1] if k else 0))
                if k:
                    a.reject('extra_power',high*(j+1)<=upper)
    # Discrete Fubini on log coordinates. Each long list is held fixed.
    for L in (43,65,101,129):
        for D in (2,3,5,8,13):
            for N in (0,1,7):
                m0,m1=L,2*L
                if 3*D>=L:
                    continue
                left=right=0
                columns=Counter()
                def val(l,w):
                    return ((l%13)-5)*((w*3+l*l+N)%17-2)
                for l in range(m0,m1+1):
                    for y in range(D,3*D+1):
                        w=2*l+N-y
                        left+=val(l,w)
                        columns[w]+=1
                for w in range(2*m0+N-3*D,2*m1+N-D+1):
                    lo=(w+D-N+1)//2
                    hi=(w+3*D-N)//2
                    a.check('window',D<=hi-lo+1<=D+1)
                    a.check('left_reserve',2*lo-w>=D-N)
                    a.check('long_lower',w>=L)
                    lo1=max(lo,m0)
                    hi1=min(hi,m1)
                    a.check('multiplicity',max(0,hi1-lo1+1)==columns[w])
                    right+=sum(val(l,w) for l in range(lo1,hi1+1))
                    if N and 2*lo-w<D:
                        a.reject('forget_N',2*lo-w>=D)
                a.check('fixed_column',left==right)

    # Only positive shifts move the two leading terms into the separated range.
    for S in (4,7,19,31):
        for A in (4*S**4,7*S**4):
            B=100*A
            for i,u,t in product(range(1,8),(B,2*B),(-3*S,0,3*S)):
                y=A+t+i*u
                a.check('paired_shifts',B<=y<=16*B)
                a.reject('back_shift',A+t-i*u>=B)
                for D in (B,B*4,B*11,B*64):
                    for j in (D,2*D-1):
                        a.check('middle',D//4<=y+F(j,2)-1<=18*D)
                        if j>40*B:
                            a.check('direct_tail',y-F(j,2)<-B)
                            a.reject('wrong_direction',y+F(j,2)<-B)
    # Power reserves for each half-width and for bounded log translations.
    for r in range(2,150):
        D=r**25
        a.check('separation_buffer',D//4-r**4>=r**20 and D//10>=r**20)
        a.check('separation_length',D//2-r**4>=r*r)
        a.reject('edge_window',r**20//4>=r**20)
    # Signed comparison before uniform bounds. Independently evaluate each side
    # on integer toy waves, including a nontrivial finite shift polynomial.
    for h,n,y in product(range(1,6),range(3,18),range(1,8)):
        p=[1]+[F((-1)**i,5*i) for i in range(1,n+1)]
        d=[(-1)**i*comb(h,i) for i in range(h+1)]
        U=lambda t: ((5*t+3)%13-6)**2+2
        V=lambda t: ((7*t+1)%19-9)**2+3
        lead=U(y)-V(y)
        total=0
        budget=0
        remainder=0
        for i in range(h+1):
            x=y+i*11
            total+=d[i]*sum(p[j]*(U(x-j)-V(x+j)) for j in range(n+1))
            if i:
                budget+=abs(d[i])*(U(x)+V(x))
                remainder+=d[i]*(U(x)-V(x))
            for j in range(1,n+1):
                remainder+=d[i]*p[j]*(U(x-j)-V(x+j))
                budget+=abs(d[i])*F(U(x-j)+V(x+j),5*j)
        a.check('leading_pair',lead==total-remainder)
        a.check('absolute_budget',abs(total-lead)<=budget)
        a.check('forward_mass',sum(abs(t) for t in d)==2**h)
        if lead:
            a.reject('drop_lead',total==remainder)
    return a.receipt(dict(max_level=129,exponent=25,prime_power=7))


EXPECTED = {'twoscale': 'bbf013507c7731a2d9f49e5d48133b710991f90d4125d1bafe780e2a69e724c7'}
MUTATIONS = [('prime matching', 'twoscale', 'full=factorial(j)*norm**j', 'full=norm**j'), ('derivative sign', 'twoscale', 'b*d[n]+v[p]*w', 'b*d[n]-v[p]*w'), ('slot sum', 'twoscale', 'jac+=p+1', 'jac+=p'), ('singleton shift', 'twoscale', 'b*J//(2**i),2*b', 'b*J//(2**i)+1,2*b'), ('upper length', 'twoscale', 'upper=2*b*J', 'upper=b*J'), ('reflection height', 'twoscale', 'w=2*l+N-y', 'w=2*l+N+y'), ('window floor', 'twoscale', 'lo=(w+D-N+1)//2', 'lo=(w+D-N)//2'), ('window ceiling', 'twoscale', 'hi=(w+3*D-N)//2', 'hi=(w+3*D+N)//2'), ('clipped endpoint', 'twoscale', 'hi1=min(hi,m1)', 'hi1=hi'), ('forward sign', 'twoscale', 'y=A+t+i*u', 'y=A+t-i*u'), ('middle direction', 'twoscale', 'y+F(j,2)-1', 'y-F(j,2)-1'), ('direct direction', 'twoscale', 'y-F(j,2)<-B', 'y+F(j,2)<-B'), ('prime parameter', 'twoscale', 'D=r**25', 'D=r**20'), ('delete shift', 'twoscale', 'for i in range(h+1):', 'for i in range(1,h+1):'), ('leading sign', 'twoscale', 'lead=U(y)-V(y)', 'lead=U(y)+V(y)'), ('common shift', 'twoscale', 'p[j]*(U(x-j)-V(x+j)) for j', 'p[j]*(U(x-j)-V(x-j)) for j'), ('lower index', 'twoscale', 'for j in range(1,n+1):', 'for j in range(2,n+1):'), ('shift variation', 'twoscale', 'sum(abs(t) for t in d)', 'sum(t for t in d)')]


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
