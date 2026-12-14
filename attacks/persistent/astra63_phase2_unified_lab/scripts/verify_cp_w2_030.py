#!/usr/bin/env python3
"""CP-W2-030. Exact arithmetic, independent of other files. Python standard library."""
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


"""Primitive rows at arbitrary cusps and the short additive phases they leave."""
from math import gcd, lcm, isqrt
from functools import lru_cache


@lru_cache(None)
def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]


@lru_cache(None)
def mu(n):
    return 1 if n==1 else -sum(mu(d) for d in divisors(n) if d<n)


@lru_cache(None)
def field(period):
    if period==1:
        return (5,1)
    u=1
    while True:
        P=1+u*period
        if all(P%p!=0 for p in range(2,isqrt(P)+1)):
            break
        u+=1
    # The order test uses only prime divisors of the desired period.
    factors=set()
    k=period
    for p in range(2,isqrt(period)+1):
        while k%p==0:
            factors.add(p)
            k//=p
    if k>1:
        factors.add(k)
    for t in range(2,P):
        z=pow(t,u,P)
        if all(pow(z,period//p,P)!=1 for p in factors):
            return P,z
    raise ValueError('field')




def rows(a):
    rec=[]
    for K in (1,2,3,4,5,6,8,9,10,12):
        for c in range(1,18):
            P,w=field(c*K)
            tables=[]
            for r in range(K):
                # A completely general residue weight with nontrivial values
                # even for c sharing primes with the principal level.
                vals={(d,b) for d in range(K) for b in range(K)
                      if (r*d-c*b-1)%K==0}
                a.check('modular rows',len(vals)==(K if gcd(gcd(c,r),K)==1 else 0))
                tables.append(vals)
            def H(x,d,b):
                return (2*x*x+d+2*b*d+3*b*b+x*b+1)%P
            sums=[sum(H(r,d,b) for d,b in vals)%P for r,vals in enumerate(tables)]
            raw=[]
            for x in range(c*K):
                if gcd(x,c)!=1:
                    continue
                d0=pow(x,-1,c)
                vals=[]
                for k in range(K):
                    d=d0+c*k
                    b=(x*d-1)//c
                    vals.append((d%K,b%K))
                    a.check('determinant lift',x*d-c*b==1)
                a.check('all modular solutions',set(vals)==tables[x%K])
                raw.append((x,sum(H(x%K,d,b) for d,b in vals)%P))
                a.check('sum over d',raw[-1][-1]==sums[x%K])
            for n in range(-5,13):
                for D in (1,3,6):
                    nu=n*D
                    left=sum(h*pow(w,x*nu,P) for x,h in raw)%P
                    right=0
                    for j in divisors(c):
                        t=c//j
                        if nu%t:
                            continue
                        right+=mu(j)*t*sum(sums[(j*r)%K]*pow(w,c*(nu//t)*r,P)
                                           for r in range(K))
                        b=gcd(t,D)
                        ell=t//b
                        a.check('residual modulus',n%ell==0 and nu//t==(D//b)*(n//ell))
                        if n and abs(nu//t)!=abs(nu):
                            a.reject('full frequency',nu//t==nu)
                    a.check('periodic Fourier',left==right%P)
                    rec.append((K,c,nu,left))
    return rec


def cusp(a):
    data=[]
    for c in range(1,9):
        for x in range(1,10):
            if gcd(x,c)>1:
                continue
            d=pow(x,-1,c)
            b=(x*d-1)//c
            for y in (F(1,2),F(2),F(5),F(16)):
                for u in (F(-1,5),F(1,8),F(3,2)):
                    r=(u+F(d,c))/y
                    den=(c*u+d)**2+(c*y)**2
                    h=y/den
                    a.check('height',h==1/(c*c*y*(1+r*r)))
                    re=((x*u+b)*(c*u+d)+x*c*y*y)/den
                    a.check('real part',re==F(x,c)-r*h)
                    for h0 in (F(0),F(1,2),F(-2)):
                        if r+h0==0:
                            continue
                        t=u+y*h0
                        X=(x*t+b)/(c*t+d)
                        dx=X-F(x,c)
                        a.check('endpoint',dx==-1/(c*c*y*(r+h0)))
                        a.check('chart offset',dx/h==-r-(re-X)/h)
                        a.reject('wrong displacement',dx==1/(c*c*y*(r+h0)))
                        data.append((r,X,dx,h))
    return data


def local(a):
    data=[]
    for x in (-2,-1,0,1,2):
        for y in (-1,0,1):
            V=[1,x+y]
            for j in range(30):
                V.append((x+y)*V[-1]-x*y*V[-2])
            for i in range(1,16):
                for j in range(1,16):
                    a.check('ramified recurrence',V[i+j]==V[i]*V[j]-x*y*V[i-1]*V[j-1])
                    data.append((x,y,i,j,V[i+j]))
    return data


def angular(a):
    data=[]
    for W in [8,16,32,64]:
        for i in range(-8,9):
            t=F(i,4)
            for z in [F(k,8) for k in range(-16,17) if abs(k)>=6]:
                u=W*z
                v=-1/(z+t/W)
                off=-W*W/(u+t)
                a.check('normalized endpoint',off==v*W)
                a.check('angle identity',-u+(1+u*u)/(u+t)==(1-t*u)/(u+t))
                a.check('phase derivative',1/v**2==(z+t/W)**2)
                density=F(W*W)/(v*v*(1+u*u))
                a.check('smooth density',density*((v/W)**2+(1+t*v/W)**2)==1)
                a.check('chart compact',F(1,4)<abs(v)<=2 and 0<density<=4)
                if t:
                    a.reject('missing angle',off==-W/z)
                data.append((W,t,z,v,density))
    return data


def run_packetsc():
    a=Audit()
    return a.receipt(dict(rows=rows(a),cusp=cusp(a),local=local(a),angular=angular(a)))


EXPECTED = {'packetsc': 'ba9356cc205e136b2c0c23334c288c8ac8721e0e07c68a4740d2e042375c2041'}
MUTATIONS = [('unit relation', 'packetsc', 'r*d-c*b-1', 'r*d+c*b-1'), ('nonunit rows', 'packetsc', 'if gcd(x,c)!=1:', 'if gcd(x,c)!=1 or c==2:'), ('bottom shift', 'packetsc', 'd=d0+c*k', 'd=d0+K*k'), ('top numerator', 'packetsc', 'b=(x*d-1)//c\n                    vals', 'b=(x*d+1)//c\n                    vals'), ('bottom coupling', 'packetsc', 'vals.append((d%K,b%K))', 'vals.append((d%K,0))'), ('inverse transform', 'packetsc', 'pow(w,x*nu,P)', 'pow(w,-x*nu,P)'), ('Möbius factor', 'packetsc', 'right+=mu(j)*t', 'right+=t'), ('local period', 'packetsc', 'sums[(j*r)%K]', 'sums[r%K]'), ('missing multiplicity', 'packetsc', 'right+=mu(j)*t*', 'right+=mu(j)*'), ('residual period', 'packetsc', 'c*(nu//t)*r', 'c*nu*r'), ('shared prime', 'packetsc', 'ell=t//b', 'ell=t'), ('height sign', 'packetsc', 'F(d,c))/y', 'F(d,c))*y'), ('base sign', 'packetsc', 'F(x,c)-r*h', 'F(x,c)+r*h'), ('endpoint displacement', 'packetsc', '(x*t+b)/(c*t+d)', '(x*t-b)/(c*t+d)'), ('lost cusp slope', 'packetsc', 'dx/h==-r-', 'dx/h==r-'), ('Euler recurrence', 'packetsc', '-x*y*V[-2]', '+x*y*V[-2]'), ('ramification', 'packetsc', 'V[i]*V[j]-x*y', 'V[i]*V[j]-x'), ('angular inverse', 'packetsc', 'v=-1/(z+t/W)', 'v=-1/(z-t/W)'), ('derivative power', 'packetsc', '1/v**2==(z+t/W)**2', '1/v**2==(z+t/W)'), ('smooth density', 'packetsc', '(1+t*v/W)**2', '(1-t*v/W)**2'), ('phase scale', 'packetsc', 'off==v*W', 'off==v*W*W')]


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
