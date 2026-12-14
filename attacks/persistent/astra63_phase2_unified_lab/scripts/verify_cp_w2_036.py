#!/usr/bin/env python3
"""CP-W2-036. Exact arithmetic, independent of other files. Python standard library."""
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


def add(z,w):
    return (z[0]+w[0],z[1]+w[1])


def times(z,w):
    return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])


def bar(z):
    return (z[0],-z[1])


def norm(z):
    return z[0]**2+z[1]**2


def pair(x,y):
    z=(0,0)
    for v,w in zip(x,y):
        z=add(z,times(v,bar(w)))
    return z


@lru_cache(None)
def short(x,Y):
    # Squared shortest length, with the common X^2 removed.
    x=x%1
    s=F(1)
    for k in range(1,min(Y,x.denominator)+1):
        if k*k>Y*Y*s:
            break
        y=k*x%1
        s=min(s,F(k*k,Y*Y)+min(y,1-y)**2)
    return s


def smooth_part(u,m):
    d=1
    while gcd(u,m)>1:
        t=gcd(u,m)
        d*=t
        u//=t
    return d,u


def run_maskedsieve():
    a=Audit()
    C={1:(1,0),2:(0,1),3:(1,0),4:(1,-1),5:(-1,0),6:(0,1),9:(0,1),10:(1,0)}
    D=max(C)
    decay={}
    for m in range(2,33):
        U=[r for r in range(m) if gcd(r,m)==1]
        vals={r:(r%5-1,r%7-4) for r in U}
        X=(m+1)//2
        for Y in (X,X*X,max(1,X*X//4)):
            for r in U:
                t=short(F(r,m),Y)
                a.check('sample_floor',X*X*t>=F(1,4))
                for u in C:
                    s=short(F(u*r,m),Y)
                    a.check('dilation',s<=t*u*u and t<=s*u*u)
                for sign in (-1,1):
                    s=short(F(r,m)+F(sign,5*Y),Y)
                    a.check('shear',s*25<=36*t and t*25<=36*s)
        # Grouping the square by deleted-prime valuation vectors before expansion.
        groups={}
        for u,z in C.items():
            d,b=smooth_part(u,m)
            v=groups.setdefault(d,[(0,0)]*len(U))
            for i,r in enumerate(U):
                v[i]=add(v[i],times(z,vals[b*r%m]))
        pos=sum(norm(z) for v in groups.values() for z in v)
        total=(0,0)
        missed=(0,0)
        for i,j in product(C,repeat=2):
            g=gcd(i,j)
            u,v=i//g,j//g
            if gcd(m,u*v)!=1:
                continue
            c=times(C[i],bar(C[j]))
            shifted=pair([vals[u*r%m] for r in U],[vals[v*r%m] for r in U])
            inv=pow(v,-1,m)
            mixed=pair([vals[(u*inv*r)%m] for r in U],[vals[r] for r in U])
            a.check('unit_transport',mixed==shifted)
            total=add(total,times(c,shifted))
            if gcd(m,i*j)==1:
                missed=add(missed,times(c,shifted))
            for r in U[:3]:
                x=short(F(r,m),X*X)
                y=short(F((u*inv*r)%m,m),X*X)
                a.check('propagation',x<=D**4*y and y<=D**4*x)
        a.check('delete_after_reduction',total==(pos,0))
        a.check('positive_contraction',0<=pos<=sum(abs(x)+abs(y) for x,y in C.values())**2*sum(norm(z) for z in vals.values()))
        if total!=missed:
            a.reject('premature_zero',missed==(pos,0))

    # Continuous operator, both frequency signs and the constant mode.
    seq={i:(i%7-3,i%11-2) for i in range(-31,32)}
    for u,v in product(C,repeat=2):
        if gcd(u,v)>1:
            continue
        physical=pair([seq[n] for n in seq for j in seq if u*n==v*j],
                      [seq[j] for n in seq for j in seq if u*n==v*j])
        freq=pair([seq[v*t] for t in seq if u*t in seq and v*t in seq],
                  [seq[u*t] for t in seq if u*t in seq and v*t in seq])
        a.check('oriented_monomial',physical==freq)
        if freq[1]:
            a.reject('coefficient_reversal',physical==bar(freq))
        a.reject('zero_omission',physical==add(freq,(-norm(seq[0]),0)))
        for M in (1,2,3,5,6,15):
            primes=(2,3,5)
            def ratio(n):
                p0=F(1)
                for p in primes:
                    if n%p==0:
                        p0*=F(p-1,p)
                    else:
                        p0*=F(p*p-1,p*p)
                return p0
            r=F(1)
            for p in primes:
                if u*v%p==0 and M%p:
                    r*=F(p,p+1)
            a.check('resampling',ratio(M*u*v)==r*ratio(M))
    # Two nested cutoffs. Only the transition annulus may affect a contraction.
    for D in range(2,10):
        R=D**6
        for x,y in product((1,D,D**3,R//D**2,R//2,R,2*R,3*R,4*R*D**2,8*R*D**2),repeat=2):
            if max(x,y)>min(x,y)*D**2:
                continue
            f=lambda z:(0,1) if z<=R else ((1,0) if z>=2*R else (F(3,5),F(4,5)))
            i,j=f(x)
            k,l=f(y)
            if 1-i*k-j*l:
                a.check('cutoff_support',min(x,y)*D**2>=R and max(x,y)<=2*R*D**2)
            if 1-i*k:
                a.check('discrete_support',max(x,y)<=2*R*D**2)
        for n in range(1,45):
            hits=sum(1<=F(2**j,n)<=2*R*D**2 for j in range(100))
            a.check('scale_count',hits<=2+(2*R*D**2).bit_length())
    return a.receipt(dict(max_modulus=32,mask_size=len(C),largest_frequency=31))


EXPECTED = {'maskedsieve': '665a392b374cdb9a3dd909f1f18b06701f0833417f06515d4015f41db755cd64'}
MUTATIONS = [('lattice gap', 'maskedsieve', 'X*X*t>=F(1,4)', 'X*X*t>=1'), ('dilation scale', 'maskedsieve', 's<=t*u*u', 's<=t*u'), ('shear scale', 'maskedsieve', 's*25<=36*t', 's*25<=25*t'), ('wrong common part', 'maskedsieve', 'return d,u', 'return 1,u'), ('valuation grouping', 'maskedsieve', 'd,b=smooth_part(u,m)', 'd,b=smooth_part(u,m)\n            d=u'), ('premature deletion', 'maskedsieve', 'if gcd(m,u*v)!=1', 'if gcd(m,i*j)!=1'), ('conjugate direction', 'maskedsieve', 'times(C[i],bar(C[j]))', 'times(bar(C[i]),C[j])'), ('permutation', 'maskedsieve', 'inv=pow(v,-1,m)', 'inv=pow(u,-1,m)'), ('no transport loss', 'maskedsieve', 'x<=D**4*y', 'x<=y'), ('multiplicative orientation', 'maskedsieve', 'seq[v*t]', 'seq[u*t]'), ('zero mode', 'maskedsieve', 'seq[n] for n in seq for j in seq if u*n==v*j', 'seq[n] for n in seq for j in seq if u*n==v*j and n'), ('changing density', 'maskedsieve', 'p0*=F(p-1,p)', 'p0*=F(p+1,p)'), ('conditional factor', 'maskedsieve', 'r*=F(p,p+1)', 'r*=F(p-1,p)'), ('fixed primes', 'maskedsieve', 'if u*v%p==0 and M%p:', 'if u*v%p==0:'), ('wrong shell', 'maskedsieve', 'min(x,y)*D**2>=R', 'min(x,y)>=R'), ('right extent', 'maskedsieve', "discrete_support',max(x,y)<=2*R*D**2)", "discrete_support',max(x,y)<=R)"), ('missed scales', 'maskedsieve', '2+(2*R*D**2).bit_length()', 'R.bit_length()')]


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
