#!/usr/bin/env python3
"""CP-W2-040. Exact arithmetic, independent of other files. Python standard library."""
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


from functools import lru_cache


# Rewrite in U,H,V order using the three brackets.
def combine(*pairs):
    d=Counter()
    for c,q in pairs:
        for w,a in q.items():
            d[w]+=c*a
    return {w:c for w,c in d.items() if c}


@lru_cache(None)
def normal(w):
    for pair,flip,tail,x in (('HU','UH','U',1),('VH','HV','V',1),('VU','UV','H',-2)):
        if pair in w:
            l,r=w.split(pair,1)
            return combine((1,normal(l+flip+r)),(x,normal(l+tail+r)))
    return {w:1}


def mul(a,b):
    return combine(*[(x*y,normal(s+t)) for s,x in a.items() for t,y in b.items()])


def star(a):
    return combine(*[((-1)**len(w)*t,normal(w[::-1])) for w,t in a.items()])


def run_weyl():
    a=Audit()
    U,H,V=map(normal,'UHV')
    UV=mul(U,V)
    VU=mul(V,U)
    HH=mul(H,H)
    A=combine((1,UV),(-1,H))
    C=combine((1,A),(1,HH))
    P=mul(UV,VU)
    a.check('central_form',C==combine((1,VU),(1,H),(1,HH)))
    a.check('selfadjoints',all(star(Y)==Y for Y in (A,C,P)))
    a.check('factorization',P==mul(VU,UV)==combine((1,mul(A,A)),(-1,HH)))
    a.check('sum_squares',P==combine((1,mul(star(A),A)),(1,mul(star(H),H))))
    a.check('drift',combine((1,mul(U,U)),(-1,mul(V,V)),(-2,H))==
            mul(combine((1,U),(1,V)),combine((1,U),(-1,V))))
    for r in range(6):
        for x in product('UHV',repeat=r):
            z=normal(''.join(x))
            a.check('centrality',mul(C,z)==mul(z,C))
            a.check('double_adjunction',star(star(z))==z)
            a.check('positive_order',mul(P,z)==mul(UV,mul(VU,z)))
            a.check('negative_order',mul(P,z)==mul(VU,mul(UV,z)))
    # Skew dilation H in a complex diagonal basis. R commutes with C, not H.
    for C0 in (-3,-1,0,2,4):
        for t,r in product(range(1,8),range(1,7)):
            L=(t,r,t+r)
            y=tuple(x*x for x in L)
            p=tuple((C0+x)**2+x for x in y)
            z=tuple(2*x+3 for x in L)
            def dot(x,y):
                return sum(v*w for v,w in zip(x,y))
            def diag(x,y):
                return tuple(v*w for v,w in zip(x,y))
            for n in (1,2,7,29):
                def op(x):
                    i,j,k=x
                    return (i+F(j,n),j-F(k,n),k+F(i,n))
                u=op(z)
                lhs=dot(op(diag(p,z)),u)
                rhs=C0**2*dot(u,u)+2*C0*dot(op(diag(y,z)),u)+dot(op(diag(tuple(x*x+x for x in y),z)),u)
                a.check('commuted_energy',lhs==rhs)
                bad=dot(diag(p,u),u)
                if bad!=rhs:
                    a.reject('false_commutation',bad==lhs)

    # In the spectral model the test and wave are cut at the geometric midpoint.
    for m,n in product(range(1,15),range(-24,25)):
        w=F(2)**n
        for sign in (-1,1):
            shifted=w*F(2)**(2*m*sign)
            mid=F(2)**(m*sign)
            if sign>0:
                a.check('high',shifted>=mid or w<=1/mid)
                if mid<w<mid*mid:
                    a.reject('wrong_high',w/F(2)**(2*m)>=mid or w<=1/mid)
            else:
                a.check('low',shifted<=mid or w>=1/mid)
    for p in range(2,19):
        # Shifted profile q(v-t) on the input becomes a_{+t} after Weyl.
        for i,j,h in product(range(-3,4),repeat=3):
            f=lambda u: u*u+3*u+p*u**3
            left=f((i-j)-h)
            right=f(i-(j+h))
            a.check('filter_flip',left==right)
            if h and left!=f(i-j+h):
                a.reject('wrong_filter',left==f(i-j+h))
    return a.receipt(dict(max_word=5,operator=P,casimir=C))


EXPECTED = {'weyl': 'a140a1aaf47137de033623acc5edd6783d8476209967b7cef2a0fb7f6eb7a64e'}
MUTATIONS = [('upper bracket', 'weyl', "'HU','UH','U',1", "'HU','UH','U',-1"), ('lower bracket', 'weyl', "'VH','HV','V',1", "'VH','HV','V',-1"), ('diagonal bracket', 'weyl', "'VU','UV','H',-2", "'VU','UV','H',2"), ('wrong adjoint', 'weyl', 'normal(w[::-1])', 'normal(w)'), ('casimir drift', 'weyl', '(1,UV),(-1,H)', '(1,UV),(1,H)'), ('second factor', 'weyl', 'P=mul(UV,VU)', 'P=mul(UV,UV)'), ('energy sign', 'weyl', '(1,mul(A,A)),(-1,HH)', '(1,mul(A,A)),(1,HH)'), ('spherical drift', 'weyl', '(-2,H)', '(2,H)'), ('drop dilation', 'weyl', '(C0+x)**2+x', '(C0+x)**2'), ('commute smoothing', 'weyl', 'dot(op(diag(y,z)),u)', 'dot(diag(y,u),u)'), ('wrong mixed sign', 'weyl', '+2*C0*dot', '-2*C0*dot'), ('tail orientation', 'weyl', '(2*m*sign)', '(-2*m*sign)'), ('threshold scale', 'weyl', 'mid=F(2)**(m*sign)', 'mid=F(2)**(3*m*sign)'), ('filter sign', 'weyl', 'right=f(i-(j+h))', 'right=f(i-(j-h))')]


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
