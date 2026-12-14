#!/usr/bin/env python3
"""CP-W2-023. Exact arithmetic, independent of other files. Python standard library."""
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


"""Exact symmetric powers, projection factors and change of periods."""
from math import gcd, isqrt


def sym(x,n):
    u=[F(1),x]
    for _ in range(2,n+1):
        u.append(x*u[-1]-u[-2])
    return u


def gram(x,y,z):
    return (1-z*z)**2-z*(1+z*z)*x*y+z*z*(x*x+y*y)


def losses(a):
    data=[]
    xs=[F(j,3) for j in range(-6,7)]
    for p in (2,3,4,5,7,9,16,29,49,127):
        z=F(1,p)
        ys=xs+[F(isqrt(p)),F(-isqrt(p)),F(1,p)]
        if isqrt(p)**2==p:
            ys.extend([F(sign*(p+1),isqrt(p)) for sign in (-1,1)])
        hit=eq=0
        for x,y in product(xs,ys):
            X=sym(x,14)
            Y=sym(y,14)
            den=[1,-x*y,x*x+y*y-2,-x*y,1]
            for j in range(15):
                t=sum(c*X[j-i]*Y[j-i] for i,c in enumerate(den) if j>=i)
                a.check('rational kernel',t==int(j==0)-int(j==2))
            B=(1-z*z)**2
            b=z*(1-z)**2
            D=gram(x,y,z)
            dx=gram(x,x,z)
            dy=gram(y,y,z)
            m=1-z*z-z*(1-z)/(1+z)*y*y
            a.check('compressed defect',dy==m*(1-z*z))
            a.check('spectral edge',(m==0)==(y*y*z==(1+z)**2))
            a.check('distance identity',D==B-b*x*y+z*z*(x-y)**2)
            loss=(x-y)**2*(B*b+2*z*z*(B-b*x*y)+z**4*(x-y)**2)
            a.check('exact loss',loss==D*D-dx*dy)
            a.check('positive mixture',0<=loss<=D*D and D>0)
            a.check('strict',bool(loss)==(x!=y))
            if x!=y:
                a.reject('equal rays',dx*dy==D*D)
            if m==0:
                a.reject('edge overlap',dx*dy>0)
                hit+=1
            if x==y:
                eq+=1
            if p>=16 and x!=y:
                # A coarse version of the uniform leading term.
                scaled=loss/D**2/(z*(x-y)**2)
                a.check('uniform scale',F(1,5)<=scaled<=10)
        data.append((p,hit,eq))
    return data


def shifts(a):
    out=[]
    for p in (2,3,5,7,11,13,17,23):
        for N in (1,2,3,5,6,7,8,10,15,19,30):
            if gcd(p,N)!=1:
                continue
            d=pow(p,-1,N) if N>1 else 1
            b=(p*d-1)//N
            a.check('infinity lift',p*d-N*b==1)
            a.check('left multiplier',(p*d)%N==1%N)
            labels={(1,j%p) for j in range(p)}
            labels.add((0,b%p))
            a.check('complete transversal',len(labels)==p+1 and b%p!=0)
            out.append((p,N,b,d))
        for ell in (2,3,5,7,11,13):
            if ell==p:
                continue
            terms=Counter((j*ell)%p for j in range(p))
            a.check('different primes commute',terms==Counter(range(p)))
        a.reject('same prime doubly commutes',Counter((j*p)%p for j in range(p))==Counter(range(p)))
    return out


def models(a):
    vals=[]
    for q in (2,3,5,7):
        p=q*q
        for y in (F(-2),F(-1),F(0),F(1,2),F(2),F(q)):
            u=sym(y,16)
            v=[s/q**j for j,s in enumerate(u)]
            for j in range(16):
                prev=v[j-1] if j else 0
                a.check('backward weight',q*v[j+1]+prev/q==y*v[j])
                if prev:
                    a.reject('drop forward shift',q*v[j+1]==y*v[j])
            z=F(1,p)
            m=1-z*z-z*(1-z)/(1+z)*y*y
            a.check('old matrix',m==1-y*y/p-z*z+2*y*y/(p*(p+1)))
            a.check('unit ray',m*(1-z*z)==gram(y,y,z))
            for k in range(1,9):
                for i in range(8):
                    a.check('shift powers',v[i+k]==v[k]*v[i]-
                            (z*v[k-1]*v[i-1] if i else 0))
            vals.append((q,y,v[-1]))
    return vals


def run_overlap():
    a=Audit()
    return a.receipt(dict(factors=losses(a),covers=shifts(a),rays=models(a)))


EXPECTED = {'overlap': '2aa469049dfb4b7fd1db83b9bad58ce5c363bbaba993dddf6aeb3a5b00d2581d'}
MUTATIONS = [('add determinant', 'overlap', 'x*u[-1]-u[-2]', 'x*u[-1]+u[-2]'), ('drop numerator', 'overlap', 'int(j==0)-int(j==2)', 'int(j==0)'), ('constant in quartic', 'overlap', 'x*x+y*y-2', 'x*x+y*y-1'), ('replace cubic', 'overlap', '-x*y,1]', 'x*y,1]'), ('opposite mixed sign', 'overlap', '-z*(1+z*z)*x*y', '+z*(1+z*z)*x*y'), ('missing defect', 'overlap', "1-z*z-z*(1-z)/(1+z)*y*y\n            a.check('compressed", "1-z*z-z*(1-z)*y*y\n            a.check('compressed"), ('square denominator', 'overlap', 'b=z*(1-z)**2', 'b=z*(1-z*z)'), ('quartic loss', 'overlap', '+z**4*(x-y)**2', '+z**3*(x-y)**2'), ('miss cross term', 'overlap', 'B*b+2*z*z', 'B*b+z*z'), ('infinity sign', 'overlap', 'b=(p*d-1)//N', 'b=(p*d+1)//N'), ('one missing class', 'overlap', 'range(p)}', 'range(p-1)}'), ('bad period', 'overlap', '(j*ell)%p', '(j*ell)%ell'), ('shift normalization', 'overlap', 'v=[s/q**j', 'v=[s/p**j'), ('transpose', 'overlap', 'q*v[j+1]+prev/q', 'v[j+1]/q+prev*q'), ('no boundary', 'overlap', 'prev=v[j-1] if j else 0', 'prev=v[j-1]'), ('old norm sign', 'overlap', '-z*z+2*y*y/(p*(p+1))', '-z*z-2*y*y/(p*(p+1))'), ('power exponent', 'overlap', 'z*v[k-1]*v[i-1]', 'z*z*v[k-1]*v[i-1]')]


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
