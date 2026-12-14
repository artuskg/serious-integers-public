#!/usr/bin/env python3
"""CP-W2-025. Exact arithmetic, independent of other files. Python standard library."""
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


"""Arithmetic checks for the old and ramified shift calculations."""
from math import gcd, isqrt


def local(a):
    records=[]
    for p in (2,3,5,7,11,13):
        for Q in (1,2,3,5,6,7,10,11,15,20):
            if gcd(Q,p)!=1:
                continue
            for e in (1,2,3,4):
                if e==1 and p==2:
                    continue
                M=Q*p**e
                for h in range(1,p):
                    js=range(1,p) if e==1 else [h]
                    mult=[]
                    for j in js:
                        if e==1:
                            t=(j-h)*pow(h*j*Q,-1,p)%p
                        else:
                            t=1
                        c=M*t
                        x=1+F(j*c,p)
                        y=F(j-h,p)-F(j*c*h,p*p)
                        d=1-F(h*c,p)
                        a.check('integral conjugation',all(v.denominator==1 for v in (x,y,d)))
                        a.check('unit determinant',x*d-y*c==1)
                        a.check('tame unchanged',int(d-1)%Q==0)
                        if e==1:
                            a.check('first ramified',d%p==h*pow(j,-1,p)%p)
                            mult.append(int(d)%p)
                        else:
                            k=int(d-1)//(p**(e-1))
                            a.check('last unit band',k%p!=0 and (d-1)%(p**(e-1))==0)
                            a.reject('ramification invisible',d%(p**e)==1)
                    if e==1:
                        a.check('permutes units',sorted(mult)==list(range(1,p)))
                        a.check('quadratic cancels',sum(1 if pow(v,(p-1)//2,p)==1 else -1
                                                      for v in mult)==0)
                    records.append((p,Q,e,h,mult))
    return records


def lower(a):
    data=[]
    for p in (2,3,5,7,11):
        for m in (1,2,3,4,5,6,13):
            if gcd(p,m)>1:
                continue
            d=pow(p,-1,m) if m>1 else 1
            b=(p*d-1)//m
            a.check('old last slot',p*d-m*b==1)
            for e in (2,3,4):
                level=m*p**e
                c=level//p
                for x in range(1,16):
                    if gcd(x,c)!=1:
                        continue
                    d=pow(x,-1,c)
                    b=(x*d-1)//c
                    perm=[]
                    for j in range(p):
                        k=(b+j*d)*pow(x+j*c,-1,p)%p
                        P=x+j*c
                        R=F(b+j*d-P*k,p)
                        u=d-c*k
                        a.check('lower integral',R.denominator==1)
                        a.check('lower determinant',P*u-R*p*c==1)
                        a.check('lower level',p*c%level==0)
                        a.check('lower character',(u-d)%(level//p)==0)
                        perm.append(k)
                    a.check('lower permutation',sorted(perm)==list(range(p)))
                    data.append((level,c,x,perm))
    return data


def mat(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def old(a):
    results=[]
    for p in (2,3,5,7,11,13):
        z=F(1,p)
        for j in range(-8,9):
            t=F(j,8)*(1+z)
            c=t/(1+z)
            H=((1,c),(c,1))
            A=((t,1),(-z,0))
            adj=tuple(zip(*A))
            B=mat(adj,mat(H,A))
            g=1-z*z-(1-z)*t*t/(1+z)
            a.check('rank one defect',B==((1-g,c),(c,1)))
            a.check('endpoint loss',(1-c*c>0)==(abs(j)<8))
            if abs(j)<8:
                a.reject('edge survives',g==0)
            y0=(F(0),F(1))
            y1=(F(1),F(0))
            adj0=((1,0),(0,1))
            for r in range(1,25):
                y0,y1=y1,(t*y1[0]-z*y0[0],t*y1[1]-z*y0[1])
                adj0=mat(A,adj0)
                a.check('powers',adj0==((y1[0],y0[0]),(y1[1],y0[1])))
                a.check('volume',adj0[0][0]*adj0[1][1]-adj0[1][0]*adj0[0][1]==z**r)
            results.append((p,j,adj0))
    for q in (2,3,5,7):
        for sign in (-1,1):
            A=((F(2*sign,q),1),(-F(1,q*q),0))
            B=((1,0),(0,1))
            for r in range(1,15):
                B=mat(A,B)
                a.check('multiple root',B[0][0]==(r+1)*F(sign,q)**r)
                a.reject('drop polynomial',abs(B[0][0])<=F(1,q)**r)
    return results


def run_translate():
    a=Audit()
    return a.receipt(dict(local=local(a),lower=lower(a),old=old(a)))


EXPECTED = {'translate': '7bc23fdd2a9060824dfc0793ee842b5a8667344722a675c1ddf96f4c257a3b32'}
MUTATIONS = [('wrong residue sign', 'translate', 't=(j-h)*pow', 't=(h-j)*pow'), ('wrong residue inverse', 'translate', 'pow(h*j*Q,-1,p)', 'pow(h*j,-1,p)'), ('miss terminal digit', 'translate', 't=1\n                        c=M*t', 't=p\n                        c=M*t'), ('conjugating sign', 'translate', 'F(j-h,p)-F', 'F(j-h,p)+F'), ('character inverse', 'translate', 'h*pow(j,-1,p)', 'j*pow(h,-1,p)'), ('exclude two', 'translate', 'in (2,3,5,7,11,13):\n        for Q', 'in (3,5,7,11,13):\n        for Q'), ('wrong coset', 'translate', '(p*d-1)//m', '(p*d+1)//m'), ('missing descent', 'translate', 'c=level//p', 'c=level'), ('conjugate numerator', 'translate', 'k=(b+j*d)*pow', 'k=(b-j*d)*pow'), ('bottom right', 'translate', 'u=d-c*k', 'u=d+c*k'), ('Gram normalization', 'translate', 'c=t/(1+z)', 'c=t/(1-z)'), ('Hecke sign', 'translate', 'A=((t,1),(-z,0))', 'A=((t,1),(z,0))'), ('lowering step', 'translate', 't*y1[1]-z*y0[1]', 't*y1[1]+z*y0[1]'), ('sphere volume', 'translate', '[0][1]==z**r', '[0][1]==z**(r+1)'), ('coalescence', 'translate', '(r+1)*F(sign,q)**r', 'r*F(sign,q)**r'), ('old determinant', 'translate', '-F(1,q*q)', '-F(1,q)')]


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
