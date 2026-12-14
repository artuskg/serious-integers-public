#!/usr/bin/env python3
"""CP-W2-031. Exact arithmetic, independent of other files. Python standard library."""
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


def run_singleheightb():
    a=Audit()
    primes=(2,3,5,7,11,13,17,19)
    # Character projection at infinity, including nonreal character order four mod 17.
    def mult(A,B):
        u,v,w,z=A
        x,y,r,s=B
        return (u*x+v*r,u*y+v*s,w*x+z*r,w*y+z*s)
    units={pow(3,t,17):t%4 for t in range(16)}
    a.check('even_quartic',len(units)==16 and units[16]==0)
    for L in (1,4,6,17,34,51,85):
        for p in primes:
            if L%p==0:
                continue
            d=pow(p,-1,L)
            b=(p*d-1)//L
            a.check('split_infinity',p*d-L*b==1 and mult((1,0,0,p),(p,b,L,d))==mult((1,b,L,p*d),(p,0,0,1)))
            if L%17==0:
                weight=(units[p*d%17]-units[d%17])%4
                a.check('last_weight',weight==units[p%17])
                if weight%2:
                    a.reject('drop_conjugation',weight==units[d%17])
            rows=[(1,j) for j in range(p)]+[(p,b)]
            for u,v in product(range(p),repeat=2):
                count=sum((u*y-v*x)%p==0 for x,y in rows)
                a.check('top_row_classes',count==(1 if u or v else p+1))
            for i,j in product(range(p),repeat=2):
                a.check('affine_change',F(p*i-j,p)+F(j,p)==i)
    # Track actual heights, the p-dependent Fourier normalizations and local roots.
    for p in primes[:6]:
        for s in (F(2,5),F(3,2),F(5,3)):
            for i in (-1,1):
                scale=s*p**i if i>0 else s/p
                for n in range(1,49):
                    freq=F(n,p) if i>0 else F(n*p)
                    a.check('shift_sign',n/scale==freq/s)
                    a.reject('opposite_shift',n/(s*s/scale)==freq/s)
                    a.check('normalized_frequency',(F(p,1) if i>0 else F(1,p))/n==1/freq)
                    if i>0:
                        a.check('branch_filter',sum((j*n)%p==0 for j in range(p))==(p if n%p==0 else 1))
        for x,y in product((-3,-1,0,1,2),repeat=2):
            A=[sum(x**u*y**(k-u) for u in range(k+1)) for k in range(25)]
            for i in range(12):
                pred=A[i-1] if i else 0
                a.check('one_step',A[i+1]+x*y*pred==(x+y)*A[i])
                if x*y*pred:
                    a.reject('forget_lower',A[i+1]==(x+y)*A[i])
                for r in range(1,13):
                    z=A[r]*A[i]-x*y*A[r-1]*pred
                    a.check('power_projector',A[i+r]==z)
                    if abs(x)<=1 and abs(y)<=1:
                        a.check('local_root_bound',abs(A[r])<=r+1 and abs(z)<=((r+1)*abs(A[i])+r*abs(pred)))
    # Dilation of a period average by a coprime integer permutes its terms.
    for p in primes[:5]:
        for r in range(1,4):
            m=p**r
            for D in range(1,30):
                b=len({(D*j)%m for j in range(m)})
                a.check('period_projection',b*gcd(D,m)==m)
                if D%p==0:
                    a.reject('unreduced_phases',b==m)
                else:
                    a.check('coprime',b==m)
    # Scalar compression of the unilateral shift to a unit line, without square roots.
    def shifts(v,r):
        B=sum(t*t for t in v)
        c=F(sum(x*y for x,y in zip(v,v[1:])),B)
        d2=(1-c*c)*B
        u=list(v)+[0]*r
        w=[0]*r+list(v)
        dist=sum(x*x for x in v[:r])
        chord=sum((x-c**r*y)**2 for x,y in zip(u,w))
        a.check('telescoping',dist<=chord<=r*r*d2)
        a.check('compression',sum((x-c*y)**2 for x,y in zip([0]+v,v+[0]))==d2)
        return F(dist,B),d2/B
    for v in product((-1,0,1),repeat=5):
        if any(v):
            for r in range(1,6):
                shifts(list(v),r)
    for r in range(2,85):
        v=[min(j+1,r-j) for j in range(r)]
        lost,d2=shifts(v,r)
        a.check('linear_lower',lost==1 and d2*r*r<=24)
        if r>=25:
            a.reject('square_root_rate',lost<=r*d2)
    # A rational formal period lattice. Positive and negative exponents of two primes.
    for p,q in ((2,3),(3,5),(7,11)):
        for i,j in product(range(-8,9),repeat=2):
            a.check('independent_periods',(F(p)**(2*i)*F(q)**(2*j)==1)==(i==j==0))
    return a.receipt(dict(primes=list(primes),largest_tent=84,character=17))


EXPECTED = {'singleheightb': 'fa0d87667bd06b886438980594f9c91e786cd0dfa6083385a9e4dc67efe3b37c'}
MUTATIONS = [('incorrect coset', 'singleheightb', '(1,b,L,p*d)', '(1,b,L,d)'), ('unit determinant', 'singleheightb', 'p*d-L*b==1', 'p*d+L*b==1'), ('character conjugation', 'singleheightb', '-units[d%17]', '+units[d%17]'), ('last projective direction', 'singleheightb', '+[(p,b)]', '+[(1,b)]'), ('inverse affine shift', 'singleheightb', 'F(p*i-j,p)', 'F(p*i+j,p)'), ('past time', 'singleheightb', 'else s/p', 'else s*p'), ('future time', 'singleheightb', 's*p**i', 's/p**i'), ('frequency', 'singleheightb', 'freq=F(n,p)', 'freq=F(n*p)'), ('normalization', 'singleheightb', 'else F(1,p)', 'else F(1,p*p)'), ('nonintegral branch', 'singleheightb', '(j*n)%p', '(j+n)%p'), ('missing zero slot', 'singleheightb', 'if i else 0', 'if i else 1'), ('off diagonal', 'singleheightb', '+x*y*pred', '-x*y*pred'), ('one fewer factor', 'singleheightb', 'x*y*A[r-1]', 'x*y*A[r]'), ('local growth', 'singleheightb', 'abs(A[r])<=r+1', 'abs(A[r])<=r'), ('phase reduction', 'singleheightb', '(D*j)%m', '(D+j)%m'), ('squared defect', 'singleheightb', '(1-c*c)*B', '(1-c)*B'), ('false root bound', 'singleheightb', 'chord<=r*r*d2', 'chord<=r*d2'), ('telescoping sign', 'singleheightb', '(x-c*y)**2', '(x+c*y)**2'), ('omit tent', 'singleheightb', 'min(j+1,r-j)', 'j+1'), ('wrong second prime', 'singleheightb', 'F(q)**(2*j)', 'F(p)**(2*j)')]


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
