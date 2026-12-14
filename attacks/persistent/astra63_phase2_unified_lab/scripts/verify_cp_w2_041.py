#!/usr/bin/env python3
"""CP-W2-041. Exact arithmetic, independent of other files. Python standard library."""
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


def gauss_mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c


def plus(x,y):
    return x[0]+y[0],x[1]+y[1]


def projection(a,z):
    return gauss_mul(a,z)[0]


def run_commoncell():
    a=Audit()
    # Uniform fourth roots integrate every mode of degrees 1 and 2 exactly.
    roots=((1,0),(0,1),(-1,0),(0,-1))
    for alpha,beta in product(roots+((0,0),),repeat=2):
        c=plus(alpha,beta)
        b=c[0]**2+c[1]**2
        second=plus(plus(gauss_mul(alpha,alpha),gauss_mul(alpha,beta)),gauss_mul(beta,beta))
        for u,v in product(range(-4,5),range(1,5)):
            z0=(F(v*v-u*u,v*v+u*u),F(2*u*v,v*v+u*u))
            # Variable x=p^(-1/2), planted at 1. Test the low coefficients
            # of exp(2 x X(w)) and exp(2 x (X(w)-X(1))) after normalization.
            for plant in (0,1):
                norm=drift=variance=mgf=diff=loss=0
                for z in roots:
                    x=projection(c,z)
                    y=projection(c,gauss_mul(z0,z))
                    l=2*plant*x
                    m=plant*(2*projection(second,gauss_mul(z,z))+b)
                    # The order-two effect of resampling on constant terms is zero.
                    norm+=m
                    drift+=l*y
                    variance+=y*y
                    mgf+=m+2*l*y+2*y*y
                    diff+=m+2*l*(y-x)+2*(y-x)**2
                    loss+=(y-x)**2
                a.check('normalizer',norm==4*b*plant)
                a.check('mean',drift==4*b*plant*z0[0])
                a.check('variance',variance==2*b)
                a.check('mgf',mgf-norm==4*b*(1+2*plant*z0[0]))
                a.check('loss',loss==4*b*(1-z0[0]))
                a.check('reference',diff-norm==2*loss*(1-plant))
                if loss and plant:
                    a.reject('independent_reference',diff-norm==2*loss)
                if drift:
                    a.reject('null_mgf',mgf-norm==4*b)
    # Exact DFT energy and derivative on repeated frequencies by reduction
    # in the integral ring Z[X]/(X^(N/2)+1), N a power of two.
    for N in (4,8,16,32):
        for shift,slope in product(range(4),range(3)):
            amp=Counter()
            for i in range(N*2):
                k=(i*i+shift*i+1)%N
                amp[k]+=1+(slope*i)%5
            for h in (0,1):
                entries={k:v*k**h for k,v in amp.items()}
                energy=sum(v*v for v in entries.values())
                out=[0]*(N//2)
                for w in range(N):
                    for i,vi in entries.items():
                        for j,vj in entries.items():
                            e=((i-j)*w)%N
                            out[e%(N//2)]+=(1 if e<N//2 else -1)*vi*vj
                a.check('fourier_cells',out==[N*energy]+[0]*(N//2-1))
                a.check('unit_mass',energy<=max(entries.values())*sum(entries.values()))
                if energy:
                    a.reject('wrong_length',out[0]==energy)

    # Last bad cell at each point, then use an exponential union bound.
    for lam in range(3,11):
        for Q in range(1,lam):
            for seed in range(1,6):
                cells={q:{(seed*t+q*q)%2**q for t in range(q)} for q in range(1,Q+1)}
                count=Counter()
                for w in range(2**lam):
                    hits=[q for q in cells if w//2**(lam-q) in cells[q]]
                    q=max(hits,default=0)
                    count[q]+=1
                    a.check('remaining_clean',all(z<=q for z in hits))
                    if len(hits)>1:
                        a.reject('earliest_hit',min(hits)==q)
                for q in range(Q+1):
                    n=len(cells[q]) if q else 1
                    size=2**(lam-q)
                    a.check('descendants',count[q]<=n*size)
                    for r in (1,3,7):
                        threshold=lam+4*r
                        # Reference path costs q+r, comparison with it costs r.
                        tail=threshold-q-2*r
                        a.check('chernoff',size*2**(lam-q)*2**(4*r)==2**(2*tail))
                        if count[q]:
                            a.reject('no_slack',size*2**(lam-q)*2**(4*r)==2**(2*(lam-q)))
    # Stopping on a single centered path shared by all stages.
    for n in range(2,13):
        for level in range(1,n+1):
            full=stopped=bad=0
            for walk in product((-1,1),repeat=n):
                y=0
                hit=None
                for dx in walk:
                    y+=dx
                    if hit is None and y>=level:
                        hit=y
                full+=y*y
                if hit is not None:
                    stopped+=hit*hit
                    bad+=1
            a.check('prefix_maximum',bad*level*level==stopped<=full==n*(2**n))
            if bad and n>2:
                a.reject('deterministic_cap',bad==0)
    # The short wave can test only the early primes in the paired diagonal.
    for M in (7,11,13,17,23,29):
        for X in range(3,M):
            I=range(X//2+1,X+1)
            for r,s in product(range(4),range(3)):
                u,v=2**r,3**s
                before=sum(i+j for i in I for j in I if i*u==j*v)
                alt=sum((u+v)*k for k in range(1,X+1) if k*u in I and k*v in I)
                a.check('early_collision',before==alt)
                for d in (1,2):
                    mixed=sum(i+j for i in I for j in I if i*u*M**d==j*v)
                    a.check('late_independence',mixed==0)
                    if alt:
                        a.reject('keep_late',mixed==alt)
    return a.receipt(dict(phase_samples=36,cell_scales=10,walk_length=12))


EXPECTED = {'commoncell': 'ba0b1453faf4541bbd761acdeabe1b25f3381c41b0bd9e57436ea499839b7bdd'}
MUTATIONS = [('complex sign', 'commoncell', 'a*c-b*d', 'a*c+b*d'), ('phase radius', 'commoncell', 'F(2*u*v,v*v+u*u)', 'F(u*v,v*v+u*u)'), ('early tilt', 'commoncell', 'l=2*plant*x', 'l=plant*x'), ('normalizer', 'commoncell', 'gauss_mul(z,z))+b', 'gauss_mul(z,z))+2*b'), ('cumulant', 'commoncell', 'm+2*l*y+2*y*y', 'm+2*l*y+y*y'), ('separate reference', 'commoncell', '2*l*(y-x)', '2*l*(y+x)'), ('comparison square', 'commoncell', '2*(y-x)**2', '(y-x)**2'), ('covariance loss', 'commoncell', 'loss+=(y-x)**2', 'loss+=(y+x)**2'), ('frequency collision', 'commoncell', 'e=((i-j)*w)%N', 'e=((i+j)*w)%N'), ('cyclotomic sign', 'commoncell', '1 if e<N//2 else -1', '1 if e<N//2 else 1'), ('stop early', 'commoncell', 'q=max(hits,default=0)', 'q=min(hits,default=0)'), ('cell size', 'commoncell', 'size=2**(lam-q)', 'size=2**(lam-q+1)'), ('prefix price', 'commoncell', 'threshold-q-2*r', 'threshold-q-r'), ('variance price', 'commoncell', 'size*2**(lam-q)*2**(4*r)==2**(2*tail)', 'size*2**(lam+q)*2**(4*r)==2**(2*tail)'), ('first crossing', 'commoncell', 'hit=y', 'hit=y+1'), ('walk length', 'commoncell', 'full==n*(2**n)', 'full==n**2*(2**n)'), ('early ratio', 'commoncell', 'k*v in I', 'k*v+1 in I'), ('reuse late prime', 'commoncell', 'i*u*M**d==j*v', 'i*u==j*v')]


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
