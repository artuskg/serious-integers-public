#!/usr/bin/env python3
"""CP-W2-019. Exact arithmetic, independent of other files. Python standard library."""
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


"""Depth caps, conjugate grouping and local square-root weights."""


def caps(a):
    results=[]
    for k in range(1, 19):
        width = 2*k
        blocks = [1 << i for i in range(width.bit_length())]
        c = 3*k
        caps = [width//v for v in blocks]
        inside = Counter({(0,0): F(1)})
        bound = F(1)
        for j,(v,mx) in enumerate(zip(blocks,caps)):
            fold=Counter()
            inc = [F(c**m,factorial(m)) for m in range(mx+1)]
            for m,x in enumerate(inc):
                for (h,t),s in inside.items():
                    if t+v*m <= width:
                        fold[h+m,t+v*m] += s*x
            inside = fold
            compressed = sum(x/F(v**m) for m,x in enumerate(inc))
            a.check('cap tilt', sum(inc) <= compressed * v**mx)
            if mx and v>1:
                a.reject('omit rescaling', sum(inc) <= compressed)
            bound *= sum(inc)
        a.check('cap exponent', sum(j*m for j,m in enumerate(caps))<=2*width)
        a.check('geometric', sum(F(1,v) for v in blocks)<2)
        a.check('bounded product',sum(inside.values())<=bound<=2**(2*width)*3**(2*c))
        a.reject('skip cap on every block',
                 (sum(F(c**m,factorial(m)) for m in range(c+1))**len(blocks)) <= bound)
        ways=Counter({0:1})
        for h in range(width+1):
            for t in range(width+1):
                a.check('ordered expansion',ways[t]*c**h==factorial(h)*inside[h,t])
            nxt=Counter()
            for t,n in ways.items():
                for v in blocks:
                    if t+v<=width:
                        nxt[t+v]+=n
            ways=nxt
        results.append((k,len(inside),sum(inside.values()),bound))
    return results


def qseries(x,y,H):
    d=[F(comb(2*j,j),4**j) for j in range(H+1)]
    return [sum(d[j]*x**j*d[h-j]*y**(h-j) for j in range(h+1)) for h in range(H+1)]


def rows(a):
    for x,y in product([F(1),F(-1),F(0),F(1,2),F(-2,3)],repeat=2):
        q=qseries(x,y,18)
        for h,c in enumerate(q):
            a.check('root coefficient',abs(c)<=1)
            a.check('Euler square',sum(q[j]*q[h-j] for j in range(h+1))==
                    sum(x**j*y**(h-j) for j in range(h+1)))
        a.check('prime tilt',q[1]**2==(x+y)**2/4)
        if x+y:
            a.reject('unhalved tilt',q[1]==x+y)
    N=120
    primes=[p for p in range(2,N+1) if all(p%j for j in range(2,p))]
    selected=[2,3,5]
    roots=[(1,1),(1,0),(1,-1),(-1,0),(-1,-1)]
    tables={p:qseries(*roots[j%5],9) for j,p in enumerate(primes)}
    data=[]
    for n in range(1,N+1):
        q=F(1)
        out=n
        for p in primes:
            r=n
            h=0
            while r%p==0:
                r//=p
                h+=1
            if p in selected:
                out//=p**h
            q*=tables[p][h]
        data.append((n,q,out))
    stats=Counter()
    for mask in [{1:1,2:1},{3:-1,5:2},{1:1,6:-2,10:1},{2:-1,12:2,15:1},{2:1,4:-1,8:-1}]:
        for m in range(30,60):
            for size in (8,17,33,64,120):
                flat=Counter()
                group={}
                for n,q,out in data[:size]:
                    for t,d in mask.items():
                        if gcd(n*t,m)==1:
                            flat[n*t]+=q*d
                            poly=group.setdefault(out,Counter())
                            poly[n*t//out]+=q*d
                val=sum(v*v/F(h) for h,v in flat.items())
                split=sum(v*v/F(out*h) for out,row in group.items() for h,v in row.items())
                a.check('Haar separation',val==split)
                a.check('positive mask',val>=0)
                a.check('unit coefficients',all(gcd(h,m)==1 or not v for h,v in flat.items()))
                wrong=sum(v*v/F(out*h) for out,row in group.items() for h,v in row.items()
                          if gcd(h,out*m*30)==1)
                if wrong!=val:
                    a.reject('erase selected units',wrong==val)
                stats[str(size)]+=val
    norm={p:sum(h*h/F(p**i) for i,h in enumerate(tables[p])) for p in selected}
    for flags in product([0,1],repeat=3):
        hits=sum(all((m%p==0)==f for p,f in zip(selected,flags)) for m in range(30))
        mass=F(1)
        ratio=F(1)
        for p,delete in zip(selected,flags):
            mass*= F(1,p) if delete else 1-F(1,p)
            if delete:
                ratio/=norm[p]
        a.check('CRT',hits==30*mass)
        a.check('deleted cost',0<ratio<=1)
        if any(flags):
            a.reject('renormalize deleted local prime twice',ratio==1)
    return stats


def run_depth():
    a=Audit()
    return a.receipt(dict(caps=caps(a),means=rows(a)))


EXPECTED = {'depth': '7ac92396ccff5904587fafab43cf2bd251fab19df0c9cb29ac83f1cc910f541e'}
MUTATIONS = [('short cap', 'depth', 'width//v', '(width-1)//v'), ('wrong factorial', 'depth', 'factorial(m)) for m in range(mx+1)', 'factorial(m+1)) for m in range(mx+1)'), ('omit equality', 'depth', 't+v*m <= width', 't+v*m < width'), ('adjacent block', 'depth', 'h+m,t+v*m', 'h+m,t+v*m+1'), ('tilt factor', 'depth', 'v**mx', 'v**(mx-1)'), ('geometric exponent', 'depth', 'enumerate(caps))<=2*width', 'enumerate(caps))<=width//2'), ('root exponent', 'depth', '4**j) for j in range(H', '3**j) for j in range(H'), ('lose phase', 'depth', 'y**(h-j) for j in range(h+1)) for h', 'abs(y)**(h-j) for j in range(h+1)) for h'), ('lose tilt', 'depth', '(x+y)**2/4', '(x+y)**2/2'), ('omit mask units', 'depth', 'gcd(n*t,m)==1', 'gcd(n,m)==1'), ('ordinary mask off', 'depth', 'flat[n*t]', 'flat[n]'), ('outside diagonal', 'depth', 'poly[n*t//out]', 'poly[n//out]'), ('outside weight', 'depth', 'F(out*h) for out,row in group.items() for h,v in row.items())', 'F(h) for out,row in group.items() for h,v in row.items())'), ('swap CRT', 'depth', 'F(1,p) if delete', '1-F(1,p) if delete'), ('delete normalization', 'depth', 'ratio/=norm[p]', 'ratio*=norm[p]'), ('omit constant', 'depth', 'h*h/F(p**i)', 'int(i>0)*h*h/F(p**i)')]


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
