#!/usr/bin/env python3
"""CP-W2-021. Exact arithmetic, independent of other files. Python standard library."""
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


"""Translate and shift weights, point spectra, imprimitive local labels."""
from math import gcd


def translate(a):
    records=[]
    for S in (2,5,11):
        for c in (-9,-3,0,8):
            vals=[]
            for r in range(-23,24):
                x=r-c
                w = F(1,(1+abs(x))**8)+F(int(x<0),S*(1+abs(x)))
                for u in (-1,0,1):
                    val=sum((F(1,S*k) if k else F(1))*
                        F(2,2+abs(2*x+k-2*u))**16 for k in range(101))
                    a.check('weight bound',val<=1024*w)
                    if x<0 and u==0:
                        a.check('near term',val>=F(1,-2*x*S))
                        if x<=-4:
                            a.reject('no negative tail',val<=1024*F(1,(1+abs(x))**8))
                    vals.append(val)
            records.append(vals)
    return records


def mul(x,y):
    return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])


def total(terms):
    terms=list(terms)
    return tuple(sum(x[j] for x in terms) for j in (0,1))


def sq(x):
    return x[0]*x[0]+x[1]*x[1]


def rotated(x,s):
    return mul(x,((1,0),(0,1),(-1,0),(0,-1))[s%4])


def project(a):
    counts=[0]*5
    tight=[0]*5
    for co in product(((0,0),(1,0),(-1,0),(0,2),(0,-2),(1,1)),repeat=4):
        h=sum(x!=(0,0) for x in co)
        w=[total(rotated(x,j*t) for j,x in enumerate(co)) for t in range(4)]
        for j,x in enumerate(co):
            avg=total(rotated(y,-j*t) for t,y in enumerate(w))
            a.check('signed frequency extraction',avg==mul((4,0),x))
            if j==1 and x!=co[3]:
                a.reject('reverse spectrum',avg==mul((4,0),co[3]))
        mx=max(map(sq,w))
        mass=sum(map(sq,w))
        a.check('mean square',mass==4*sum(map(sq,co)))
        a.check('sup times first or second',4*mx<=h*mass)
        counts[h]+=1
        if 4*mx==h*mass and h:
            tight[h]+=1
            a.reject('one less',4*mx<=(h-1)*mass)
    a.check('all multiplicities sharp',min(tight[1:])>0)
    return (counts,tight)


def reindex(a):
    roots={2:(F(1),F(-1)),3:(F(1),F(1,2)),5:(F(-1),F(-1)),7:(F(0),F(1))}
    def euler(n):
        y=F(1)
        for p,(b,c) in roots.items():
            h=0
            while n%p==0:
                h+=1
                n//=p
            y*=sum(b**i*c**(h-i) for i in range(h+1))
        return y
    def mobdet(e):
        z=F(1)
        for p,(b,c) in roots.items():
            if e%p==0:
                if e%(p*p)==0:
                    return 0
                z*=-b*c
                e//=p
        return z if e==1 else 0
    def phase(n,flags):
        s=0
        for j,p in enumerate(roots):
            while n%p==0:
                if flags & (1<<j):
                    return (0,0)
                n//=p
                s+=j+1
        return rotated((1,0),s)
    totals=[]
    for d in (1,2,4,6,8,9,10,14,15,21,25,30,35,42,60,90):
        val=[]
        for n in range(1,69):
            g=gcd(d,n)
            rhs=[(e,mobdet(e)*euler(d//e)*euler(n//e)) for e in range(1,g+1) if g%e==0]
            a.check('label product',sum(x for _,x in rhs)==euler(n*d))
            for flags in (0,1,2,5,8,15):
                left=mul((euler(n*d),0),phase(n,flags))
                right=total(mul((x,0),mul(phase(e,flags),phase(n//e,flags))) for e,x in rhs)
                a.check('delete and reindex',left==right)
                if d==2 and n==2 and flags==0:
                    a.reject('ignore determinant',left==mul((rhs[0][1],0),phase(n,flags)))
                val.append(left)
        totals.append(total(val))
    return totals


def run_residual():
    a=Audit()
    return a.receipt(dict(weights=translate(a),spectra=project(a),labels=reindex(a)))


EXPECTED = {'residual': 'f8f34c2e56e28cee46722b6309c1c1d94d4cc6e2009fea19d547250096c27270'}
MUTATIONS = [('wrong translation', 'residual', 'x=r-c', 'x=r+c'), ('reverse tail', 'residual', 'int(x<0)', 'int(x>0)'), ('no tail', 'residual', 'F(int(x<0),', 'F(0,'), ('sign of k', 'residual', 'abs(2*x+k-2*u)', 'abs(2*x-k-2*u)'), ('dilate k', 'residual', 'abs(2*x+k-2*u)', 'abs(2*x+2*k-2*u)'), ('omit unit', 'residual', 'if k else F(1)', 'if k else F(0)'), ('shrink central term', 'residual', 'F(1,S*k)', 'F(1,2*S*k)'), ('integer h', 'residual', 'h=sum(x!=(0,0)', 'h=sum(x==(0,0)'), ('opposite sign', 'residual', 'rotated(y,-j*t)', 'rotated(y,j*t)'), ('bad imaginary root', 'residual', '(0,1),(-1,0)', '(0,-1),(-1,0)'), ('constant', 'residual', '4*mx<=h*mass', '4*mx<=(h-1)*mass'), ('lose tilt of phase', 'residual', 'phase(e,flags),phase(n//e,flags)', 'phase(1,flags),phase(n//e,flags)'), ('discard multiplicity', 'residual', 'if e%(p*p)==0:\n                    return 0', 'if e%(p*p)==0:\n                    return b*c'), ('lose determinant', 'residual', 'z*=-b*c', 'z*=-b'), ('wrong determinant sign', 'residual', 'z*=-b*c', 'z*=b*c'), ('wrong first index', 'residual', 'euler(d//e)', 'euler(d)')]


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
