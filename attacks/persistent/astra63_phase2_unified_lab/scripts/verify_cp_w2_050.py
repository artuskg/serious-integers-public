#!/usr/bin/env python3
"""CP-W2-050. Exact arithmetic, independent of other files. Python standard library."""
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


def root(k):
    return (1,1j,-1,-1j)[k%4]


def ft(x):
    return [sum(z*root(-k*j) for j,z in enumerate(x)) for k in range(4)]


def ift(x):
    return [sum(z*root(k*j) for j,z in enumerate(x))/4 for k in range(4)]


def shift(x,d):
    return x[d%4:]+x[:d%4]


def pair(x,y):
    return sum(u.conjugate()*v for u,v in zip(x,y))


def transforms(a):
    # Gaussian dyadic rationals, magnitudes under 2^18 and denominators <= 16.
    for seed in range(1,9):
        h=[((seed+3*i)%7-2)+1j*((seed*i+4)%11-5) for i in range(4)]
        data=[root(seed*i+i*i)*(2+i) for i in range(4)]
        K=[(i-1)*root(i*seed) for i in range(4)]
        u=[sum(K[v]*data[n]*h[(n-y-v)%4] for v,n in product(range(4),repeat=2))
           for y in range(4)]
        G=ft(data)
        Q=[sum(K[v]*h[x]*root(k*(v+x)) for v,x in product(range(4),repeat=2)) for k in range(4)]
        U=[q*g for q,g in zip(Q,G)]
        a.check('mellin_sign',U==ft(u))
        a.check('parseval',pair(U,U)==4*pair(u,u))
        a.check('reconstruction',u==ift(U))
        w=root(1+seed)
        phase=[root(2*k+seed+k*k) for k in range(4)]
        for hole in (-1,0,1,2,3):
            V=[v*phase[k]*w.conjugate() if k!=hole else 13-7j for k,v in enumerate(U)]
            for z,v in product(range(4),repeat=2):
                t=shift(u,z)
                opp=shift(ift(V),v)
                defect=[x-w*y for x,y in zip(shift(u,v),opp)]
                obs=4*pair(t,defect)
                model=sum(root((v-z)*k)*U[k].conjugate()*U[k]*(1-phase[k]) for k in range(4))
                err=0
                if hole>=0:
                    err=root((v-z)*hole)*U[hole].conjugate()*(phase[hole]*U[hole]-w*V[hole])
                a.check('signed_price',obs==model+err)
                if hole<0 and v==z:
                    cost=sum((U[k].conjugate()*U[k]*(1-phase[k])*(1-phase[k]).conjugate()).real
                             for k in range(4))
                    a.check('nonnegative',cost==2*obs.real and cost>=0)
                if err:
                    a.reject('unpriced_hole',obs==model)
                if (v-z)%2 and model:
                    flipped=sum(root((z-v)*k)*U[k].conjugate()*U[k]*(1-phase[k]) for k in range(4))
                    if flipped!=model:
                        a.reject('reversed_offset',obs==flipped+err)


def prices(a):
    # Discrete log weights and the cost of moving a smooth multiplier.
    for n in (9,16,25,50,67):
        D={j:F(1,j) for j in range(1,n+1)}
        for h in range(-n,n+1):
            shifted={h+i:x for i,x in D.items()}
            vals=D.keys()|shifted.keys()
            err=sum(abs(shifted.get(j,0)-D.get(j,0)) for j in vals)
            a.check('translation',err==2*sum(D[j] for j in range(1,abs(h)+1)))
            a.check('support',max(shifted)<=n+abs(h))
            if h and abs(h)<n:
                a.reject('boundary_only',err==F(2*abs(h),n))
        for b in (3,5,7):
            c=sum(y*min(F(1),F(j,b)) for j,y in D.items())
            a.check('weighted',c==1+sum(D[i] for i in range(b+1,n+1)))
        z=[F(0)]+[F(1,8*j) for j in range(1,n+1)]
        y=[F(1)]
        for j in range(1,n+1):
            y.append(sum(k*z[k]*y[j-k] for k in range(1,j+1))/j)
            a.check('exp_price',8*j*y[j]==sum(y[:j]))
    for S in (17,31,67,101):
        for h in range(1,8):
            B=S**4
            L=(33+h)*B
            A=L-4*B
            frontier=L+14*B
            J=2*L+20*B
            n=2*L+24*B
            for l,dy,t in product((L,L+B),(0,2*B,-2*B),(-B//4,B//4)):
                a.check('room',2*max(A,2*l-A)+4*B<=J<=4*l)
                a.check('input_band',J+2*B<=n<=2*(frontier-B))
                for j in (0,1,B,2*B,J):
                    y=2*(A+dy+t)
                    a.check('right_prefix',y-j<2*(frontier-2*B))
                    a.check('left_prefix',4*l-y-j<2*(frontier-2*B))
                if l==L+B:
                    a.reject('center_only',2*L>=2*(2*l-A))
            top=1
            while top<S:
                top*=2
            low=F(2*L,top)
            bands=[]
            j=1
            while j<top:
                bands.append((F(L,j),F(2*L,j)))
                a.check('moment_support',j*bands[-1][1]<=2*L)
                j*=2
            a.check('meeting',bands[-1][0]==low)
            a.check('disjoint',all(x[0]==y[1] for x,y in zip(bands,bands[1:])))
            a.check('coverage',sum(r-u for u,r in bands)+low==2*L)


def run_signedprice():
    a=Audit()
    transforms(a)
    prices(a)
    return a.receipt(dict(max_cutoff=67,shifts=4,filter_cases=8))


EXPECTED = {'signedprice': 'b170fa5e4c4ebf895bdbfa8648293a5e90682ea281acc8c5c48d37113fed5b0a'}
MUTATIONS = [('direct offset', 'signedprice', 'n-y-v', 'n-y+v'), ('kernel orientation', 'signedprice', 'k*(v+x)', 'k*(v-x)'), ('pilot conjugation', 'signedprice', 'q*g for q,g', 'q*g.conjugate() for q,g'), ('normalization', 'signedprice', 'enumerate(x))/4', 'enumerate(x))/2'), ('root direction', 'signedprice', 'phase[k]*w.conjugate()', 'phase[k]*w'), ('signed sum', 'signedprice', 'defect=[x-w*y', 'defect=[x+w*y'), ('wrong offset', 'signedprice', 't=shift(u,z)', 't=shift(u,v)'), ('rotation', 'signedprice', 'model=sum(root((v-z)*k)', 'model=sum(root((v+z)*k)'), ('missing marked term', 'signedprice', '-w*V[hole]', '+w*V[hole]'), ('drop conjugation', 'signedprice', 'u.conjugate()*v for u,v', 'u*v for u,v'), ('sine factor', 'signedprice', 'cost==2*obs.real', 'cost==obs.real'), ('misaligned harmonic', 'signedprice', 'shifted={h+i:x', 'shifted={h-i:x'), ('positive edge', 'signedprice', 'err==2*sum', 'err==sum'), ('clipped weight', 'signedprice', 'F(j,b)', 'F(b,j)'), ('log recurrence', 'signedprice', 'k*z[k]*y[j-k]', 'j*z[k]*y[j-k]'), ('upper contour', 'signedprice', 'J=2*L+20*B', 'J=2*L+14*B'), ('convolution width', 'signedprice', 'n=2*L+24*B', 'n=2*L+20*B'), ('prefix too short', 'signedprice', 'frontier=L+14*B', 'frontier=L+7*B'), ('right motion', 'signedprice', "'right_prefix',y-j<2*", "'right_prefix',y+j<2*"), ('left motion', 'signedprice', '4*l-y-j', '4*l-y+j'), ('power length', 'signedprice', 'j*bands[-1][1]', '(j+1)*bands[-1][1]'), ('lost first band', 'signedprice', 'low=F(2*L,top)', 'low=F(L,top)'), ('gap in bands', 'signedprice', 'bands.append((F(L,j)', 'bands.append((F(L+1,j)')]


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
