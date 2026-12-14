#!/usr/bin/env python3
"""CP-W2-022. Exact arithmetic, independent of other files. Python standard library."""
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


"""Check the two logarithms and the translated terminal term over a finite field."""


MOD=257


def e(n):
    return pow(3,n%256,MOD)


def times(a,b,H):
    return [sum(a[k]*b[j-k] for k in range(j+1))%MOD for j in range(H+1)]


def expo(l,H):
    v=[1]
    for j in range(1,H+1):
        v.append(sum(k*l[k]*v[j-k] for k in range(1,j+1))*pow(j,-1,MOD)%MOD)
    return v


def series(l,H):
    v=[1]+[0]*H
    for j in range(1,H+1):
        if l[j]:
            f=[0]*(H+1)
            for k in range(H//j+1):
                f[j*k]=pow(l[j],k,MOD)*pow(factorial(k),-1,MOD)%MOD
            v=times(v,f,H)
    return v


def coefficients(a):
    results=[]
    for L in range(5,18):
        H=7*L
        J=4*L-L//3
        for sign in (1,-1):
            pos=[(7*L+2,1),(5*L+6,2),(9*L+4,-1)]
            centres=[(2,1),(-3,1),(0,3)]
            def sigma(s):
                return sum(r*e(-s*y) for y,r in pos)%MOD
            def f(y):
                return sum(c*e(h*y) for h,c in centres)%MOD
            l=[0]
            for j in range(1,H+1):
                z=sum(f(y)*r*e(sign*j*y) for y,r in pos)%MOD
                g=sum(c*sigma(-h-sign*j) for h,c in centres)%MOD
                a.check('signed centre',z==g)
                l.append((-e(11*sign*j)*pow(j,-1,MOD)*g)%MOD)
            low=expo([x if i<=J else 0 for i,x in enumerate(l)],H)
            total=series(l,H)
            a.check('independent recurrence',total==expo(l,H))
            for i in range(H+1):
                ext=sum(l[j]*low[i-j] for j in range(J+1,i+1))
                a.check('one high index',(low[i]+ext)%MOD==total[i])
                if 0<i-J and ext%MOD:
                    a.reject('omit the high',low[i]==total[i])
            results.append((L,sign,total[-3:],low[-3:]))
    H=32
    h=H//2
    log=[int(i==h) for i in range(H+1)]
    a.reject('two highs can meet',expo(log,H)[H]==0)
    return results


def terminal(a):
    # log n, j and radial translations are on an integer mesh of half steps.
    M=38
    Q=lambda x: (7+11*x+3*x*x+x**3)%MOD
    phi={-1:81,0:96,1:81}
    # Use a single partition of unity with finite labels.
    inv=pow(256,-1,MOD)
    g={-2:3,1:6,4:8}
    sigma=lambda j: (e(13*j)+5*e(31*j))%MOD
    B={s:(e(-23*s)+2*e(-7*s))%MOD for s in range(0,10,2)}
    jset=range(32,42)
    lo=[1,9,14,8,16]
    T=Counter()
    for h,c in g.items():
        for j in jset:
            u=e(-19*j)*sigma(j-h)*pow(j,-1,MOD)%MOD
            for n,b in B.items():
                x=n-M+j
                for y,val in phi.items():
                    r=x-y
                    T[h,r,y]+=u*b*val
    sums=[]
    for shift in range(-6,7):
        direct=sum(-e(-19*j)*pow(j,-1,MOD)*sum(c*sigma(j-h) for h,c in g.items())*
                b*d*Q(n-M+j+k-shift)
                for j in jset for n,b in B.items() for k,d in enumerate(lo))%MOD
        indexed=sum(-g[h]*v*d*Q(y+r+k-shift)
                    for (h,r,y),v in T.items() for k,d in enumerate(lo))%MOD
        a.check('linear terminal',direct==indexed)
        for r in range(-7,13):
            for k,d in enumerate(lo):
                nv=r+k-shift
                for y in phi:
                    val=sum(sum(Q(z+nv)*e(-t*z) for z in phi)*e(t*y)
                            for t in range(256))*inv%MOD
                    a.check('short interpolation',val==Q(y+nv))
        wrong=sum(-g[h]*v*d*Q(y+r-k-shift)
                  for (h,r,y),v in T.items() for k,d in enumerate(lo))%MOD
        if wrong!=direct:
            a.reject('reverse k',wrong==direct)
        sums.append(direct)
    return sums


def harmonic(a):
    for L in range(6,28):
        for t in range(-L//3,L//3+1):
            for j in range(2*abs(t)+2,7*L+1):
                h=j+t
                a.check('shared envelope',1<=h<=8*L and F(1,j)<=F(2,h))
            if t>1:
                a.reject('all small shifts free',F(1,1)<=F(2,1+t))
    return True


def run_commonwave():
    a=Audit()
    return a.receipt(dict(centres=coefficients(a),term=terminal(a),weight=harmonic(a)))


EXPECTED = {'commonwave': '252f2bb4bf1a858aa3135bbe05e0da922c4b6ee95f2594207713034683faef57'}
MUTATIONS = [('omit log derivative', 'commonwave', 'k*l[k]*v[j-k]', 'l[k]*v[j-k]'), ('no factorial', 'commonwave', 'pow(factorial(k),-1,MOD)', '1'), ('lose constant', 'commonwave', 'low[i]+ext', 'ext'), ('one gap', 'commonwave', 'range(J+1,i+1)', 'range(J+2,i+1)'), ('two high indices', 'commonwave', '4*L-L//3', '3*L'), ('bad centre', 'commonwave', '-h-sign*j', 'h-sign*j'), ('wrong moment', 'commonwave', 'e(-s*y)', 'e(s*y)'), ('reversal', 'commonwave', 'sigma(j-h)*pow', 'sigma(h-j)*pow'), ('wrong phase', 'commonwave', 'e(-19*j)*sigma', 'e(19*j)*sigma'), ('missing weight', 'commonwave', 'T[h,r,y]+=u*b*val', 'T[h,r,y]+=u*b'), ('log shift', 'commonwave', 'x=n-M+j', 'x=n-M-j'), ('off by one', 'commonwave', 'r=x-y', 'r=x+y'), ('low coefficient', 'commonwave', 'v*d*Q(y+r+k-shift)', 'v*Q(y+r+k-shift)'), ('reverse transform', 'commonwave', 'Q(z+nv)*e(-t*z)', 'Q(z+nv)*e(t*z)'), ('bad translate', 'commonwave', 'e(t*y)\n                            for t', 'e(t*(y+1))\n                            for t'), ('short envelope', 'commonwave', '1<=h<=8*L', '1<=h<=7*L'), ('all indices', 'commonwave', '2*abs(t)+2,7*L+1', '1,7*L+1')]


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
