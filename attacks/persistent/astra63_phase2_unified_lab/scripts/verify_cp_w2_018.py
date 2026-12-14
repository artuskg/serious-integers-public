#!/usr/bin/env python3
"""CP-W2-018. Exact arithmetic, independent of other files. Python standard library."""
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


"""Local power-bias identities to second order and finite critical-scale controls."""
from math import comb


def zero():
    return (0,0,0,0,0)


def mul(A,B):
    # Degree in p^(-1/2), phase z, bias angle, observation v, observation v'.
    out = Counter()
    for k,c in A.items():
        for j,b in B.items():
            if k[0]+j[0]<=2:
                ind = tuple(x+y for x,y in zip(k,j))
                out[ind] += c*b
    return {k:v for k,v in out.items() if v}


def loc(roots,nu,slot,orient):
    A = {zero(): F(1)}
    for z in roots:
        term = {}
        for d,w in enumerate((1,nu,nu*(nu+1)/2)):
            v = [d,d*orient,0,0,0]
            v[slot] = d*orient
            term[tuple(v)] = w*z**d
        A = mul(A,term)
    return A


def mean(A):
    return {k:c for k,c in A.items() if k[1]==0 and c}


def cond(a,b,roots):
    unit = {zero(): F(1)}
    sq = sum(roots)**2
    K = (2,0,0,0,0)
    def mag(power,j):
        return mul(loc(roots,power/2,j,1),loc(roots,power/2,j,-1))
    raw = mag(b,2)
    def expect(node):
        out = mean(mul(raw,node))
        c = out.get(zero(),0)
        out[K] = out.get(K,0)-c*b*b*sq/4
        return {k:t for k,t in out.items() if t}
    def coefficient(G,k):
        return G.get(k,F(0))
    a.check('bias constant',coefficient(mean(raw),K)==b*b*sq/4)
    a.check('normalized likelihood',expect(unit)==unit)
    S = loc(roots,F(1),3,1)
    U = loc(roots,F(1),4,-1)
    V = expect(mul(S,U))
    diag = (2,0,0,1,-1)
    val = mul(expect(S),expect(U))
    val[diag] = val.get(diag,0)+sq
    a.check('two-angle covariance',V=={k:v for k,v in val.items() if v})
    first = (2,0,-1,1,0)
    other = (2,0,1,-1,0)
    a.check('one mean',coefficient(expect(S),first)==b*sq/2)
    moment = expect(mag(F(2),3))
    a.check('central tilt',coefficient(moment,K)==sq)
    a.check('opposite tilt',coefficient(moment,first)==coefficient(moment,other)==b*sq/2)
    if b*sq:
        a.reject('omit opposite tilt',coefficient(moment,other)==0)
    logweight = mul(loc(roots,(b-1)/2,2,1),loc(roots,(b+1)/2,2,-1))
    A = mean(mul(logweight,S))
    a.check('lower angular tilt',coefficient(A,first)==(b+1)*sq/2)
    a.check('lower normalization',coefficient(A,K)-b*b*sq/4==-F(1,4)*sq)
    a.check('zero-angle cancellation',sum(t for k,t in A.items() if k[0]==2)==(b+1)**2*sq/4)
    if sq:
        a.reject('no unit correction',coefficient(A,first)==coefficient(expect(S),first))
    # The exact variance at a single v controls the second tilt.
    mean2 = expect(mag(F(4),3))
    for k in (K,first,other):
        remainder = coefficient(mean2,k)-2*coefficient(moment,k)
        a.check('secondary tilt variance',remainder==(2*sq if k==K else 0))
    return [b,sq,coefficient(A,K),coefficient(A,first)]


def rough(a):
    # Explicit diagonal comparison for shifted common and separate frequencies.
    data = []
    for n in (9,13,23,32):
        for d,h in product(range(5),repeat=2):
            # Test the two distinct shifted phases before Cauchy.
            U = [((j+d)**2)%11-5 for j in range(n)]
            V = [((j+h)**2)%11-5 for j in range(n)]
            p = sum(x*y for x,y in zip(U,V))
            uu = sum(x*x for x in U)
            vv = sum(x*x for x in V)
            a.check('shifted diagonal',p*p<=uu*vv)
            if d!=h:
                a.reject('replace separate shifts by one',p==uu or p==vv)
            if d==h==2:
                data.append([n,p])
    return data


def run_tilt():
    a = Audit()
    examples = []
    for num in range(0,41):
        b = F(num,10)
        for roots in ((1,),(-1,),(1,1),(1,-1),(F(1,2),F(-1,3)),(-1,-1)):
            data = cond(a,b,roots)
            if b in (1,F(3,2),2) and roots==(1,1):
                examples.append(data)
        sup = ((b+1)**2-b*b)/4
        edge = (b+1)/2-F(1,4)-1
        a.check('core exponent',sup-1==edge==(2*b-3)/4)
        if b<F(3,2):
            a.check('summable shells',edge<0)
        if b>=F(3,2):
            a.check('integrable lower profile',(b+1)/2>1)
            a.reject('vanishing lower bound',edge<0)
        if b==1:
            a.check('absolute bias margin',edge==-F(1,4))
        if b==F(3,2):
            a.reject('critical geometric decay',edge!=0)
    # Lower density: small jumps and the independent interval above 1/4.
    for i in range(97):
        for j in range(48):
            y = F(1,2)+(i-48)*F(1,1024)
            u = F(j,1024)
            a.check('one large jump hits the target',F(3,8)<=y-u<=F(5,8))
            a.reject('only jumps above one half',y-u>F(5,8))
    return a.receipt(dict(local=examples,shifts=rough(a)))


EXPECTED = {'tilt': '67f0628f699bc7fa455f1561e5221bcb7cec3d0e9d82bc24243530b1980be11c'}
MUTATIONS = [('no quadratic terms', 'tilt', 'k[0]+j[0]<=2', 'k[0]+j[0]<2'), ('wrong harmonic', 'tilt', 'v[slot] = d*orient', 'v[slot] = d'), ('wrong projection', 'tilt', 'k[1]==0', 'k[2]==0'), ('no normalization', 'tilt', '-c*b*b*sq/4', '+c*b*b*sq/4'), ('transpose', 'tilt', '4,-1)', '4,1)'), ('drop pair', 'tilt', 'val.get(diag,0)+sq', 'val.get(diag,0)'), ('twice the tilt', 'tilt', 'expect(S),first)==b*sq/2', 'expect(S),first)==b*sq'), ('wrong lower sign', 'tilt', '(b-1)/2,2,1', '(b+1)/2,2,1'), ('opposite mean', 'tilt', '(b+1)/2,2,-1', '(b-1)/2,2,-1'), ('leave off phase', 'tilt', '-F(1,4)*sq', '-F(1,2)*sq'), ('variance pairings', 'tilt', '2*coefficient(moment,k)', 'coefficient(moment,k)'), ('raise threshold', 'tilt', '(2*b-3)/4', '(2*b-4)/4'), ('upper margin', 'tilt', 'edge==-F(1,4)', 'edge==-F(1,2)'), ('short lower profile', 'tilt', '(b+1)/2>1', '(b+1)/2>2'), ('large jump interval', 'tilt', 'F(3,8)<=y-u', 'F(1,2)<=y-u'), ('separate shifts', 'tilt', '(j+h)**2', '(j+d)**2')]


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
