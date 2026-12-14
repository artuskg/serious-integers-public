#!/usr/bin/env python3
"""CP-W2-020. Exact arithmetic, independent of other files. Python standard library."""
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


"""Exact edge windows and signed inversion on a finite character group."""


def windows(a):
    data=[]
    for m in range(1,17):
        D=8*m
        core=12*m
        win=Counter({s:F(1) for s in range(-core,core+1)})
        for _ in range(4):
            nxt=Counter()
            for j,b in win.items():
                for i in range(-m,m+1):
                    nxt[j+i]+=b/(2*m+1)
            win=nxt
        a.check('inversion mass',sum(win.values())==2*core+1)
        for j in range(-2*D-2,2*D+3):
            a.check('flat and compact',0<=win[j]<=1 and
                    (abs(j)>D or win[j]==1) and (abs(j)<=2*D or not win[j]))
            a.check('symmetric edge',win[j]==win[-j])
            a.check('inside tapers',bool(win[j])==(abs(j)<=2*D))
        sharp=Counter({s:F(1) for s in range(-D,D+1)})
        norms=[]
        for q in range(1,5):
            win=Counter({j:win[j]-win[j-1] for j in range(-2*D,2*D+q+1)})
            sharp=Counter({j:sharp[j]-sharp[j-1] for j in range(-2*D,2*D+q+1)})
            val=sum(map(abs,win.values()))
            norms.append(val)
            a.check('taper differences',val<=(2*core+1)*F(2,2*m+1)**q)
            if q>=2:
                a.reject('step of same width',sum(map(abs,sharp.values()))<=val)
        data.append((m,norms))
    return data


def fourier(a):
    # Polynomial indices are the finite counterparts of log integers.
    mod=257
    N=256
    b=3
    def root(n):
        return pow(b,n%N,mod)
    for n in range(N):
        a.check('dual orthogonality',sum(root(i*n) for i in range(N))%mod==N*int(n==0))
    inv=pow(N,-1,mod)
    W={-3:1,-2:2,-1:4,0:5,1:4,2:2,3:1}
    J=list(range(-24,25))
    tap={s:max(0,min(1,F(24-abs(s),8))) for s in J}
    def field(q):
        return (q.numerator*pow(q.denominator,-1,mod))%mod
    wins={s:field(tap[s])*pow(92+s,-1,mod)%mod for s in J}
    out=[]
    for seed in (2,5,7):
        q=[(1+i*i+3*seed*i)*root(-seed*i) %mod for i in range(44)]
        sq=Counter()
        for i,x in enumerate(q):
            for j,y in enumerate(q):
                sq[i+j]+=x*y
        for n in range(len(q)):
            a.check('triangle square',sq[n]==sum(q[i]*q[n-i] for i in range(n+1)))
        Q2=[pow(sum(x*root(v*i) for i,x in enumerate(q)),2,mod) for v in range(N)]
        for loc,shift in product((2,11,37),(4,29)):
            fw=[sum(x*root((shift-loc-v)*i) for i,x in W.items())%mod for v in range(N)]
            win=[sum(wins[j]*root(v*j) for j in J)%mod for v in range(N)]
            for r in range(-29,16):
                direct=sum(wins[j]*root(-loc*j)*sq[n]*W[n+j-r]*root(shift*(n+j-r))
                           for j in J for n in range(2*len(q)-1) if n+j-r in W)%mod
                a.check('no extra tail',r+max(W)-min(J)<len(q))
                lift=sum(fw[v]*win[v]*Q2[(v+loc)%N]*root(-(v+loc)*r) for v in range(N))*inv%mod
                a.check('signed convolution',lift==direct)
                bad=sum(fw[v]*win[v]*Q2[(v-loc)%N]*root(-(v+loc)*r) for v in range(N))*inv%mod
                if bad!=direct:
                    a.reject('reverse short phase',bad==direct)
                out.append(direct)
    return out


def scales(a):
    data=[]
    for h in range(20,36):
        S=2**(4*h)
        Y=2**(3*h)
        D=2**(6*h)
        for j in range(0,27*h//10+1):
            d=F(1,2**j)
            a.check('depth outruns scale',d*Y>=2**(3*h//10))
            a.check('fourth power cost',(d**4*D)/(d*Y)**2==d**2)
            a.check('edge distance',D*d>=2**(33*h//10))
        A=Y**3
        width=F(1,2**(27*h//10))
        a.check('collar saving',width**4*A< F(1,2**h))
        a.reject('cell loss',width**4*A**2<1)
        data.append((h,A,width))
    return data


def run_shifts():
    a=Audit()
    return a.receipt(dict(windows=windows(a),field=fourier(a),depth=scales(a)))


EXPECTED = {'shifts': 'b639880d0f2f04c776be0a792e3f81388c0ca61a6bbc899def4c46a7b811dc0a'}
MUTATIONS = [('remove one convolution', 'shifts', 'for _ in range(4):', 'for _ in range(3):'), ('lose endpoint', 'shifts', 'range(-m,m+1)', 'range(-m,m)'), ('normalizer', 'shifts', 'b/(2*m+1)', 'b/(2*m)'), ('lose difference', 'shifts', 'win[j]-win[j-1]', 'win[j]+win[j-1]'), ('short plateau', 'shifts', 'core=12*m', 'core=11*m'), ('imprimitive', 'shifts', 'b=3', 'b=9'), ('wrong square', 'shifts', 'sq[i+j]+=x*y', 'sq[i+j]+=x*x'), ('single root', 'shifts', ')),2,mod) for v', ')),1,mod) for v'), ('sign of centre', 'shifts', 'shift-loc-v', 'shift+loc-v'), ('short conjugation', 'shifts', 'Q2[(v+loc)%N]', 'Q2[(v-loc)%N]'), ('translate', 'shifts', 'root(-(v+loc)*r) for v in range(N))*inv%mod\n                a.check', 'root((v+loc)*r) for v in range(N))*inv%mod\n                a.check'), ('flip j', 'shifts', 'wins[j]*root(v*j)', 'wins[j]*root(-v*j)'), ('off by one in cutoff', 'shifts', 'in range(-29,16)', 'in range(-29,18)'), ('undivided by order', 'shifts', 'inv=pow(N,-1,mod)', 'inv=1'), ('miss depth square', 'shifts', '(d*Y)**2', '(d*Y)'), ('collar too wide', 'shifts', '2**(27*h//10)', '2**(20*h//10)')]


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
