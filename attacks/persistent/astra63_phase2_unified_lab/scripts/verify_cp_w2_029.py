#!/usr/bin/env python3
"""CP-W2-029. Exact arithmetic, independent of other files. Python standard library."""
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


"""Stopping barriers, bias exponents and conditional weighted energy checks."""
from math import gcd


def exps(a):
    table=[]
    for k in range(1,21):
        e=F(k,40)
        u=2*e
        for j in range(1,30):
            H=F(j)
            for i in range(0,j+1):
                h=F(i)
                # Exponents of 2 in the two bounds for one annulus.
                hit=2*(1+e)*H-(2-u)*(1+e)*h
                prob=H-h+h*u*u/4
                local=h*(u-1)
                grid=H
                V=grid+prob+local-hit
                W=-2*e*H+((2-u)*e+u*u/4)*h
                a.check('grid accounting',V==W)
                a.check('geometric loss',V<=-e*e*H)
                a.check('sharp scale',(V==-e*e*H)==(i==j))
                if i<j:
                    a.reject('discard outer cost',V==h*(u*u/4-u*e))
                else:
                    a.reject('lose inner term',V>=0)
            table.append((k,j,V))
    for b in [F(k,40) for k in range(40,81)]:
        e=(2-b)**2/8
        gain=-1+(b-1)*(1+e)+1-b*b/4
        a.check('tilt exponent',gain==-(2-b)**2/4+(b-1)*e)
        a.check('tilt sign',(gain<0)==(b!=2))
        a.check('residual rate',gain<=-e)
        a.check('raw sign',((2*b-3)/4>=0)==(b>=F(3,2)))
        table.append((b,e,gain))
    return table


def peaks(a):
    rows=[]
    # A finite real product martingale with asymmetric single-step means.
    for m in (2,3,4,5):
        for n in range(1,9):
            for D in [F(11,10),F(8,5),F(2)]:
                original=tau=cost=weighted=0
                for s in product((-1,1),repeat=n):
                    Y=F(1)
                    vals=[Y]
                    for j,x in enumerate(s):
                        Y*=1+F(x,m+(j%2))
                        vals.append(Y)
                    h=next((i for i,x in enumerate(vals) if x>D),None)
                    original+=vals[-1]
                    if h is None:
                        cost+=vals[-1]
                        continue
                    tau+=1
                    weighted+=vals[-1]
                    cost+=vals[h]
                    if h>=2:
                        a.reject('late hit',max(vals[:h])>D)
                    # first-hit bound for exponents u=1 and lambda=2 in squares
                    # on the dyadic grid for a barrier D*2^(3j/2).
                    Z=[v*v*8**k for k,v in enumerate(vals)]
                    for k in range(h):
                        a.check('proper first hit',Z[k]<=D*D*8**k)
                        y=Z[h]**2/Z[k]
                        a.check('two powers',y>D*D*F(8**(2*h),8**k))
                    a.check('core barrier',Z[h]>D*D*8**h)
                a.check('centred',original==2**n)
                a.check('stopped expectation',cost==original)
                a.check('stopped mass',D*tau<=weighted<=original)
                if tau:
                    a.reject('tilt mass unchanged',weighted==tau)
                rows.append((m,n,D,tau,weighted))
    return rows


def gp(a):
    out=[]
    for deg in (1,2,3,4):
        s=[F(1)]
        for j in range(1,17):
            s.append(s[-1]*F(deg+j-1,j))
        for i in range(1,5):
            b=F(i,3)
            # Constant, first and second normalized Taylor coefficients
            # of (1-x z)^(-v)(1-x/z)^(-v) after integration on the circle.
            for j in range(1,9):
                h=F(j,9)
                r0=F(1)
                v=b/2
                r1=v*h
                r2=r1*r1
                a.check('normalization',r0==1 and r2==b*b*h*h/4)
                for p in (-1,1):
                    for q in (-1,1):
                        r3=(r2+(p+q)*r1*s[1]+p*q*s[1]**2)-r2
                        r4=p*q*s[1]**2+(p+q)*b*h*s[1]/2
                        a.check('pair renormalization',r3==r4)
                        a.reject('shared tilt remains',r3+r2==r4)
                        out.append((deg,b,h,r3))
    return out


def run_stoppeak():
    a=Audit()
    return a.receipt(dict(exponents=exps(a),peaks=peaks(a),coeffs=gp(a)))


EXPECTED = {'stoppeak': 'ee07431b011e9d226b647b25add6d3aaa2a463cb7dd69037e6996dd65a40dd91'}
MUTATIONS = [('shared tilt scale', 'stoppeak', 'u=2*e', 'u=e'), ('previous level debit', 'stoppeak', '(2-u)*(1+e)*h', '(2-u)*h'), ('top scale mass', 'stoppeak', 'prob=H-h', 'prob=H+h'), ('local interval', 'stoppeak', 'local=h*(u-1)', 'local=h*u'), ('grid count', 'stoppeak', 'grid=H', 'grid=h'), ('rate', 'stoppeak', 'V<=-e*e*H', 'V<=-2*e*e*H'), ('critical cancellation', 'stoppeak', '1-b*b/4', '1-b/4'), ('missing tilt weight', 'stoppeak', '(b-1)*(1+e)', 'b*(1+e)'), ('endpoint sign', 'stoppeak', '(gain<0)', '(gain<=0)'), ('last occurrence', 'stoppeak', 'i for i,x in enumerate(vals) if x>D', 'i for i,x in reversed(list(enumerate(vals))) if x>D'), ('bad exponent', 'stoppeak', 'Z[h]**2/Z[k]', 'Z[h]/Z[k]'), ('stop on high values', 'stoppeak', 'cost+=vals[h]', 'cost+=vals[h-1]'), ('tilt mass', 'stoppeak', 'weighted+=vals[-1]', 'weighted+=1'), ('square derivative', 'stoppeak', 'v=b/2', 'v=b/3'), ('spurious bias', 'stoppeak', '*s[1]**2)-r2', '*s[1]**2)+r2'), ('conjugate diagonal', 'stoppeak', 'p*q*s[1]**2+(p+q)', 'p*q*s[1]**2+(p-q)')]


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
