#!/usr/bin/env python3
"""CP-W2-024. Exact arithmetic, independent of other files. Python standard library."""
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


"""Exact tests of radial coefficient extraction and positive product kernels."""
from math import gcd, isqrt


def poly(x,n):
    row=[F(1),x]
    for _ in range(2,n+1):
        row.append(x*row[-1]-row[-2])
    return row[n]


def decomposition(n):
    for p in range(2,n+1):
        if p>n:
            break
        if n%p==0:
            j=0
            while n%p==0:
                n//=p
                j+=1
            yield p,j


def labels(a):
    # The first component is the exponent of the fourth root i.
    def b(n,v):
        c=F(1)
        phase=0
        for p,j in decomposition(n):
            c*=poly(v[p%3],j)
            phase+=j*(p%4)
        return (phase%4,c)
    h={-2:F(1,3),-1:F(-2,3),2:F(2,3)}
    base={j:F(j**3-j*j-2*j+5) for j in range(-5,6)}
    norm=sum(z*z for z in h.values())
    a.check('rank-one normalization',norm==1)
    B=sum(c*base[j] for j,c in h.items())
    def idx(n):
        return sum((p%7+1)*j for p,j in decomposition(n))
    rep=[]
    for v in ((F(1),F(-1),F(0)),(F(-2),F(2),F(1,2)),(F(1,3),F(-1,4),F(5,3))):
        for p in (2,3,5,7,11):
            for n in range(1,61):
                i,c=b(p*n,v)
                j,x=b(n,v)
                a.check('multiplicative phase',(i-j-p)%4==0)
                w=F(0)
                if n%p==0:
                    k,w=b(n//p,v)
                    a.check('determinant',(i-k-2*p)%4==0)
                    if w:
                        a.reject('no displacement',c==v[p%3]*x)
                a.check('Hecke recurrence',c+w==v[p%3]*x)
                a.check('time alignment',idx(p*n)-idx(n)==idx(p))
                recovery=sum(d*c*base[idx(p*n)-(idx(n)-j+idx(p))] for j,d in h.items())
                a.check('shift before shape',recovery==c*B)
                a.check('idempotence',sum(d*d*recovery for d in h.values())==recovery)
                rep.append((i,recovery))
    return rep


def D(x,y,z):
    return (1-z*z)**2-z*(1+z*z)*x*y+z*z*(x*x+y*y)


def product_test(a):
    stats=[]
    for p in (2,3,5,13,29,71,101):
        values=[F(j,3) for j in range(-3*isqrt(p),3*isqrt(p)+1)]
        for den in (p,p+1,p*p):
            z=F(1,den)
            grid=[[D(x,y,z) for y in values] for x in values]
            for i,x in enumerate(values):
                for j,y in enumerate(values):
                    d=grid[i][j]
                    dx=grid[i][i]
                    dy=grid[j][j]
                    a.check('positive diagonal',d>0 and dx>0 and dy>0)
                    a.check('coherence',d*d>=dx*dy)
                    gap=(x-y)**2
                    a.check('distance factor',d==((1-z*z)**2-z*(1-z)**2*x*y+z*z*gap))
                    if p>10 and max(x*x,y*y)*16<=p:
                        a.check('tail compact',d>=F(1,2))
                        a.check('quadratic loss',d*d-dx*dy<=8*z*gap*d*d)
                    if i!=j:
                        a.reject('collapse distinct',d*d==dx*dy)
            # Averaged positive kernels on disjoint scalar spectra.
            for j in range(1,len(values),4):
                def mass(s,t):
                    return sum((1-z*z)/grid[i][h] for i in s for h in t)
                left=range(j)
                right=range(j,len(values))
                aa,ab,bb=mass(left,left),mass(left,right),mass(right,right)
                a.check('disjoint noncancellation',aa*bb>=ab*ab>0)
                a.reject('wrong zero',ab==0)
                stats.append((p,den,j,[(hex(v.numerator),hex(v.denominator)) for v in (aa,ab,bb)]))
    return stats


def level(a):
    hits=[]
    for M,r in ((2,2),(3,3),(4,2),(6,6),(8,2),(12,6),(15,15),(30,6),(42,14)):
        for h in (1,2,3):
            c=M*r*r*h
            for x in range(1,19):
                if gcd(x,c)!=1:
                    continue
                d=pow(x,-1,c)
                y=(x*d-1)//c
                seen=set()
                for j in range(r):
                    k=j*d*pow(x,-1,r)%r
                    seen.add(k)
                    z=F(y)+F(j*d-x*k,r)-F(j*c*k,r*r)
                    dt=d-F(c*k,r)
                    u=x+F(j*c,r)
                    a.check('integral conjugation',z.denominator==1 and u.denominator==1)
                    a.check('twist unchanged',(dt-d)%M==0)
                    a.check('determinant one',u*dt-z*c==1)
                a.check('permuted residue classes',len(seen)==r)
                hits.append((M,r,x,c,d))
    return hits


def run_rigid():
    a=Audit()
    return a.receipt(dict(labels=labels(a),kernels=product_test(a),levels=level(a)))


EXPECTED = {'rigid': '5eb49a15861a0c76582da3c5d8d305e12a7ffe53a2d9129b31d9a348e4dcfa4a'}
MUTATIONS = [('wrong sign', 'rigid', 'x*row[-1]-row[-2]', 'x*row[-1]+row[-2]'), ('drop phase', 'rigid', 'phase+=j*(p%4)', 'phase+=j*(p%2)'), ('bad shape', 'rigid', '-2:F(1,3)', '-2:F(1,2)'), ('lose square', 'rigid', 'k-2*p', 'k-p'), ('displacement', 'rigid', 'c+w==v[p%3]*x', 'c-w==v[p%3]*x'), ('time coincidence', 'rigid', 'idx(n)-j+idx(p)', 'idx(n)+j+idx(p)'), ('wrong power', 'rigid', 'd*d*recovery', 'd*recovery'), ('bad cross term', 'rigid', '-z*(1+z*z)*x*y', '-z*x*y'), ('quadratic slope', 'rigid', 'z*(1-z)**2*x*y', 'z*(1-z)*x*y'), ('omit diagonal', 'rigid', 'dx=grid[i][i]', 'dx=grid[i][j]'), ('kernel numerator', 'rigid', '(1-z*z)/grid[i][h]', '(1-z)/grid[i][h]'), ('replace one mass', 'rigid', 'mass(left,right),mass(right,right)', 'mass(left,right),mass(left,left)'), ('wrong class', 'rigid', 'j*d*pow(x,-1,r)%r', 'j*d*pow(x,-1,r)%r*0'), ('unipotent sign', 'rigid', 'F(j*d-x*k,r)', 'F(j*d+x*k,r)'), ('drop second correction', 'rigid', '-F(j*c*k,r*r)', '+F(j*c*k,r*r)'), ('bad lower right', 'rigid', 'dt=d-F(c*k,r)', 'dt=d+F(c*k,r)')]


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
