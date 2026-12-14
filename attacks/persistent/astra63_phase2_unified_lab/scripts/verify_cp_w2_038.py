#!/usr/bin/env python3
"""CP-W2-038. Exact arithmetic, independent of other files. Python standard library."""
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


from math import comb, factorial, gcd


def mult(A,B):
    out={}
    for i,x in A.items():
        for j,y in B.items():
            out[i+j]=out.get(i+j,0)+x*y
    return out


def run_crossmask():
    a=Audit()
    # y=z/sqrt(p), conjugate y=1/(p y). Extract constants without radicals.
    for p in (2,3,5,7,11,41,101,251):
        for x,y in product((-1,0,1),repeat=2):
            A=[sum(x**i*y**(j-i) for i in range(j+1)) for j in range(12)]
            B=mult(dict(enumerate(A)),{-j:F(v,p**j) for j,v in enumerate(A)})
            Z=B[0]
            tilt={i:v/Z for i,v in B.items()}
            d=F(1,p+1)
            avg={i:v*(1-d) if i else v for i,v in tilt.items()}
            a.check('euler_norm',Z==sum(F(v*v,p**j) for j,v in enumerate(A)))
            a.check('restored_mass',avg[0]==1)
            W={1:F(A[1],2),-1:F(A[1],2*p)}
            real=mult(W,avg)[0]
            theo=(1-d)*A[1]*sum(F(v*w,p**(j+1)) for j,(v,w) in enumerate(zip(A,A[1:])))/Z
            a.check('planted_drift',real==theo)
            if real:
                a.reject('no_resampling',real==mult(W,tilt)[0])
            sq=mult(mult(W,W),avg)[0]
            two=sum(F(v*w,p**(j+2)) for j,(v,w) in enumerate(zip(A,A[2:])))
            a.check('planted_variance',sq==F(A[1]**2,2)*(F(1,p)+(1-d)*two/Z))
            a.check('variance_sign',sq>=real**2)
            a.check('drift_cost',abs(real-F(A[1]**2,p))*p*p<=20)
            a.check('variance_cost',abs(sq-real**2-F(A[1]**2,2*p))*p*p<=50)
    # Finite product phase comparison before and after resampling.
    for m in (1,2,3,6,10):
        density={1:F(1)}
        for p in (2,3,5):
            old=density
            density=dict(old)
            for n,x in old.items():
                density[n*p]=x*(F(p,p+1) if m%p else 1)
        for u,v in product(range(1,25),repeat=2):
            h=gcd(u,v)
            d=u*v//(h*h)
            if any(d%p==0 for p in (7,11,13,17,19,23)):
                continue
            rad=1
            for p in (2,3,5):
                if d%p==0:
                    rad*=p
            val=F(0)
            for bits in product((0,1),repeat=3):
                w=F(1)
                for b,p in zip(bits,(2,3,5)):
                    prob=F(1,p+1) if m%p else 0
                    w*=prob if b else (1-prob)
                    if b and d%p==0:
                        w=0
                val+=w
            a.check('averaged_phase',val==density[rad])

    # An integral ramp is approximated with a positive Fejer kernel.
    # Verify its coefficient formula, the cosine recurrence and the two-mask inequality.
    for n in range(1,23):
        K=mult({i:1 for i in range(n)},{-i:F(1,n) for i in range(n)})
        for t in range(-n,n+1):
            a.check('fejer_coefficient',K.get(t,0)==1-F(abs(t),n))
        for v in range(-10,11):
            x=F(v,10)
            y=1-x*x
            c,s=1,0
            u,w=1,x
            for j in range(n):
                c,s=x*c-y*s,c+x*s
                u,w=w,2*x*w-u
            a.check('cosine_recurrence',c==u and abs(c)<=1)
        for t in range(-30,31):
            b=F(t,n)
            a.check('complementary_masks',b*b+(1-b)**2>=F(1,2))
            if b<0 or b>1:
                a.reject('bounded_globally',max(b*b,(1-b)**2)<=1)
    # Exact conditional diagonal by the factor supported outside the tested block.
    P=(2,3,5)
    def split(n):
        E=[]
        for p in P:
            k=0
            while n%p==0:
                n//=p
                k+=1
            E.append(k)
        return tuple(E),n
    for Y in range(5,59):
        I=range(Y//2+1,Y+1)
        for h in product((-1,0,1),repeat=3):
            left=0
            right=0
            num=den=1
            for p,e in zip(P,h):
                if e>0:
                    num*=p
                if e<0:
                    den*=p
            for m in I:
                if m*num%den==0 and m*num//den in I:
                    left+=m*(m*num//den)
                i,b=split(m)
                for n in I:
                    j,c=split(n)
                    if b==c and all(t+u==v for t,u,v in zip(h,i,j)):
                        right+=m*n
            a.check('outside_diagonal',left==right)
    for m in (3,11,25,71):
        k=m**16
        deg=m**14
        a.check('degree_reserve',m*deg<=k and 4*m*k<=m**20)
        a.check('norm_reserve',m**10>=m**8)
    # Centered increments with given variance, fourth moment and opposite block drift.
    for n in range(1,21):
        dist={2*j-n:comb(n,j) for j in range(n+1)}
        V=F(sum(t*t*c for t,c in dist.items()),2**n)
        U=F(sum(t**4*c for t,c in dist.items()),2**n)
        E=F(sum(t*c for t,c in dist.items() if t>0),2**n)
        a.check('fourth_expansion',V==n and U==3*n*n-2*n)
        a.check('positive_mass',4*E*E*U>=V**3)
    return a.receipt(dict(max_product=58,stages=20,fejer_order=22))


EXPECTED = {'crossmask': '75a5fb4648a66bf98e84cce9150407654aead5ab96b08a77dcd947030e06a444'}
MUTATIONS = [('euler denominator', 'crossmask', '{-j:F(v,p**j)', '{-j:F(v,p**(j+1))'), ('wrong drift mass', 'crossmask', 'theo=(1-d)*', 'theo=d*'), ('shift power', 'crossmask', 'zip(A,A[1:])', 'zip(A,A[2:])'), ('second Fourier mode', 'crossmask', '(1-d)*two/Z', '(1-d)*two'), ('variance normalization', 'crossmask', 'sq==F(A[1]**2,2)', 'sq==F(A[1]**2,4)'), ('reduced resampling', 'crossmask', 'd=u*v//(h*h)', 'd=u*v//h'), ('fixed prime', 'crossmask', 'if m%p else 0', 'if m%p else 1'), ('resampling probability', 'crossmask', 'prob=F(1,p+1)', 'prob=F(1,p+2)'), ('fejer square', 'crossmask', '-i:F(1,n)', '-i:F(1,n+1)'), ('wrong slope', 'crossmask', '1-F(abs(t),n)', '1+F(abs(t),n)'), ('cosine sign', 'crossmask', 'u,w=w,2*x*w-u', 'u,w=w,2*x*w+u'), ('paired bound', 'crossmask', 'b*b+(1-b)**2>=F(1,2)', 'b*b+(1-b)**2>=1'), ('inner collision', 'crossmask', 'if b==c and', 'if b!=c and'), ('zero valuation', 'crossmask', 't+u==v', 't+u==v+1'), ('insufficient degree', 'crossmask', 'k=m**16', 'k=m**14'), ('insufficient reserve', 'crossmask', '4*m*k<=m**20', '4*m*k<=m**17'), ('fourth dependence', 'crossmask', '3*n*n-2*n', '3*n*n'), ('positive mass', 'crossmask', '4*E*E*U', 'E*E*U')]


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
