#!/usr/bin/env python3
"""CP-W2-039. Exact arithmetic, independent of other files. Python standard library."""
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


from math import comb


def conv(a,b,d,p):
    c=[0]*(d+1)
    for j,x in enumerate(a):
        for i,y in enumerate(b[:d+1-j]):
            c[i+j]=(c[i+j]+x*y)%p
    return c


def exp_series(a,d,p):
    x=[1]
    for j in range(1,d+1):
        x.append(sum(i*a[i]*x[j-i] for i in range(1,j+1))*pow(j,-1,p)%p)
    return x


def run_stripsb():
    a=Audit()
    # Ordinary derivatives of the multiplicative shift polynomial over a splitting field.
    p=1009
    for nodes in ((1,), (2,4), (1,4,9), (10,23,32,70)):
        for k in range(1,12):
            d=len(nodes)*k
            poly=[1]
            for h in nodes:
                for _ in range(k):
                    poly=conv(poly,[1,-pow(h,-1,p)],d,p)
            a.check('unit_coefficient',poly[0]==1 and len(poly)==d+1)
            a.check('top_coefficient',poly[-1]!=0)
            for h in nodes:
                for b in range(k+1):
                    t=sum(c*pow(h,j,p)*j**b for j,c in enumerate(poly))%p
                    a.check('annihilated_log_jet',(t==0)==(b<k))
                if h!=1:
                    v=sum(c*pow(h,-j,p) for j,c in enumerate(poly))%p
                    a.reject('wrong_reflection',v==0)
            for m in range(1,7):
                X=pow(2,m,p)
                val=1
                for h in nodes:
                    val=val*pow(1-X*pow(h,-1,p),k,p)%p
                a.check('all_forward',val==sum(x*pow(X,j,p) for j,x in enumerate(poly))%p)
    for R in range(1,65):
        for c in (F(0),F(1,2),F(4,5),F(1)):
            # |(R exp(i t)-1)/(R exp(i t)+1)| squared for cos(t)=c.
            B=(R*R-2*R*c+1)/(R*R+2*R*c+1)
            a.check('boundary_modulus',B<=1 and (B==1)==(c==0))
            a.check('interior_zero',(B==0)==(R==1 and c==1))
            a.check('off_zero',1-B<=F(4,R))
            if R>1:
                a.check('cost',B>=F((R-1)**2,(R+1)**2))
    for l in (200,500,999,1500):
        for A in (20,33,57,99):
            for G in (1,3,A//2,A):
                J=(8*l-2*G-A)//2
                for t in (-A//10,0,A//10):
                    for j in (0,5):
                        h=F(A,60)
                        x=A+t+j*h
                        a.check('omitted_index',x+F(J+1,2)-2*l>=F(A,10))
                        a.check('omitted_prime',x-F(G,4)-1>=F(A,2))
                        a.check('direct_buffer',F(J+1,2)-x>=F(l,2))
                        # Raw exponents of s-1/2 on each side of the reflection.
                        for n,i,r in product((0,l,l+1,2*l),(0,1,2,J),(F(-1,10),F(0),F(1,10))):
                            c=2*l+F(7,9)
                            direct=-n+x-F(i,2)
                            dual=-c+n+x+F(i,2)-r/2
                            a.check('direct_argument',-direct==n-A-t-j*h+F(i,2))
                            a.check('reflected_argument',dual==n-c+A+t+j*h+F(i,2)-r/2)
                            if r:
                                a.reject('sign_zero_mode',dual==n-c+x+F(i,2)+r/2)

    for sign in (-1,1):
        for J in range(8,29):
            raw=[0]+[-pow(i,-1,p)*pow(13,sign*i,p)*(1+i*i)%p for i in range(1,J+1)]
            lo=raw[:J//2+1]+[0]*(J-J//2)
            A=exp_series(raw,J,p)
            B=exp_series(lo,J,p)
            a.check('exact_prefix',A[:J//2+1]==B[:J//2+1])
            a.reject('false_extension',A[J//2+1]==B[J//2+1])
            P=[1]+[0]*J
            value=P.copy()
            for i in range(1,J+1):
                P=[t*pow(i,-1,p)%p for t in conv(P,lo,J,p)]
                value=[(x+y)%p for x,y in zip(value,P)]
            a.check('lower_exponential',B==value)
    # Sawtooth after centering in (-2pi,2pi), in units of pi.
    def saw(x):
        v=(x+2)%4-2
        return v/2-(1 if v>0 else -1)
    for b,y,h in product(range(-4,5),range(-15,16),range(-14,14)):
        x=F(y-h,16)
        eps=F(3,32)
        diff=b*(saw(x-eps)-saw(x))
        a.check('derivative_and_jump',(diff+b*eps/2)%2==0)
        if 0<x<eps:
            a.check('full_turn',diff+b*eps/2==2*b)
        if b:
            a.reject('wrong_linear_sign',(diff-b*eps/2)%2==0)
    return a.receipt(dict(field=p,max_nodes=4,max_jet=11))


EXPECTED = {'stripsb': '3de3a012ca7843c6ad5e590c920324704ca47a9f95b79812e545f25d93a405a7'}
MUTATIONS = [('wrong phase', 'stripsb', '[1,-pow(h,-1,p)]', '[1,pow(h,-1,p)]'), ('bad jet', 'stripsb', 'j**b', 'j**(b+1)'), ('negative shift', 'stripsb', 'sum(x*pow(X,j,p)', 'sum(x*pow(X,-j,p)'), ('Blaschke edge', 'stripsb', '(R*R-2*R*c+1)', '(R*R-2*R*c+2)'), ('pole cost', 'stripsb', 'F(4,R)', 'F(2,R)'), ('lower radius', 'stripsb', 'F((R-1)**2,(R+1)**2)', 'F(R**2,(R+1)**2)'), ('low cutoff', 'stripsb', '(8*l-2*G-A)//2', '(8*l-4*G-A)//2'), ('missed reserve', 'stripsb', 'x+F(J+1,2)-2*l', 'x+F(J+1,2)-2*l-A'), ('prime edge', 'stripsb', 'x-F(G,4)-1', 'x-F(G,2)-1'), ('direct argument', 'stripsb', 'direct=-n+x-F(i,2)', 'direct=-n+x+F(i,2)'), ('dual correction', 'stripsb', 'dual=-c+n+x+F(i,2)-r/2', 'dual=-c+n+x+F(i,2)+r/2'), ('radial sign', 'stripsb', 'x=A+t+j*h', 'x=A+t-j*h'), ('missing high index', 'stripsb', 'lo=raw[:J//2+1]', 'lo=raw[:J//2]+[0]'), ('convolution', 'stripsb', 'sum(i*a[i]*', 'sum(a[i]*'), ('series factorial', 'stripsb', 't*pow(i,-1,p)', 't*i'), ('phase slope', 'stripsb', 'return v/2-', 'return v/4-'), ('turn orientation', 'stripsb', '(1 if v>0 else -1)', '(-1 if v>0 else 1)'), ('branch order', 'stripsb', 'saw(x-eps)-saw(x)', 'saw(x)-saw(x-eps)')]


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
