#!/usr/bin/env python3
"""CP-W2-027. Exact arithmetic, independent of other files. Python standard library."""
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


"""Rational chart and Gaussian integer Fourier tests, no floating-point tolerances."""
from math import gcd


def chart(a):
    ans=[]
    for N,M,prime_set in [(1,1,()),(2,2,(2,)),(3,6,(2,3)),(4,12,(2,3)),
                          (5,15,(3,5)),(10,30,(2,3,5))]:
        h=M//N
        vol=F(M,3)
        mass=F(6)
        for p in prime_set:
            vol*=F(p+1,p)
            mass*=F(p,p+1)
        a.check('unfolding volume',2*N*h/mass==vol)
        for R in sorted({1,M,h*h}):
            a.check('period cancellation',2*N*h*R/mass==vol*R)
            for q in range(2,17):
                if gcd(q,M)!=1:
                    continue
                for i in range(1,q):
                    if gcd(i,q)!=1:
                        continue
                    k=-pow(M*R*i,-1,q)%q
                    b=h*k
                    d=(1+N*b*R*i)//q
                    a.check('row lift',q*d-N*b*R*i==1 and (N*b)%M==0)
                    a.check('lower units',gcd(k,q)==1)
                    for co,si in [(F(3,5),F(4,5)),(F(0),F(1)),(F(-5,13),F(12,13))]:
                        for r in [F(1,3),F(5)]:
                            x=F(R*i,q)+r*co
                            y=r*si
                            den=N*((q*x-R*i)**2+(q*y)**2)
                            u=((N*b*x-d)*(q*x-R*i)+N*b*q*y*y)/den
                            v=y/den
                            a.check('opposite real',u==F(b,q)-co/(N*q*q*r))
                            a.check('opposite height',v==si/(N*q*q*r))
                            ds=co/(N*q*q*r)
                            dt=si/(N*q*q*r)
                            a.check('Jacobian',-ds*co/si-dt==-1/(N*q*q*r*si))
                            a.check('angular vector',dt==v and ds==v*co/si and
                                    co*co+si*si==1)
                            if co:
                                a.reject('wrong inversion',u==F(b,q)+co/(N*q*q*r))
                        ans.append((N,M,R,q,i,u,v))
    return ans


def mul(x,y):
    return x[0]*y[0]-x[1]*y[1],x[1]*y[0]+x[0]*y[1]


def cj(x):
    return x[0],-x[1]


def add(xs):
    a=b=0
    for x,y in xs:
        a+=x
        b+=y
    return a,b


def ip(x,y):
    return mul(x,cj(y))


def phase(k):
    return [(1,0),(0,1),(-1,0),(0,-1)][k%4]


def dft(v,k):
    return add(mul(x,phase(-k*t)) for t,x in enumerate(v))


def conv(q,K,d):
    return [add(mul(k,(q[(t+d*j)%4],0)) for j,k in enumerate(K)) for t in range(4)]


def logindex(n):
    return n[0]+2*n[1]


def loc(a,b):
    seq=[(1,0),add((a,b))]
    for j in (2,3):
        seq.append(add((mul(seq[1],seq[-1]),mul(mul(a,b),mul((-1,0),seq[-2])))))
    return seq


def strip(a):
    stats=[]
    ks=[[(1,2),(0,1),(-1,3),(2,-1)], [(1,0),(2,1),(-1,0),(1,2)]]
    for j,K in product((0,1),ks):
        shape=[1+j,4,-2,3-2*j]
        f=conv(shape,K,1)
        g=conv(shape,K,-1)
        for k in range(4):
            a.check('reverse spectrum',ip(dft(g,k),dft(g,k))==ip(dft(f,-k),dft(f,-k)))
        for w in (0,1,2,3):
            s=loc(phase(w),phase(w+1))
            t=loc((0,1),phase(w-1))
            L={n:mul(s[n[0]],t[n[1]]) for n in product(range(4),repeat=2)}
            def beam(b,n,F0):
                return [mul(b,F0[(logindex(n)-u)%4]) for u in range(4)]
            J={n:beam(b,n,f) for n,b in L.items()}
            B={n:beam(cj(b),n,g) for n,b in L.items()}
            def match(X,r,d):
                return add(ip(x[u],y[u]) for i,x in X.items() for l,y in X.items()
                           if i[0]+r[0]==l[0]+d[0] and i[1]+r[1]==l[1]+d[1]
                           for u in range(4))
            mismatch=0
            for nu in product(range(-3,4),repeat=2):
                r=tuple(max(0,k) for k in nu)
                d=tuple(max(0,-k) for k in nu)
                direct=match(J,r,d)
                opp=match(B,d,r)
                a.check('joint reversal',opp==direct)
                if match(B,r,d)!=direct:
                    mismatch+=1
                def term(k):
                    F0=dft(f,k)
                    energy=ip(F0,F0)
                    coeff=add(ip(mul(b,phase(k*logindex(n))),
                                 mul(c,phase(k*logindex(m))))
                              for n,b in L.items() for m,c in L.items()
                              if (m[0]-n[0],m[1]-n[1])==nu)
                    return mul(energy,coeff)
                a.check('spectral density',add(term(k) for k in range(4))==mul((4,0),direct))
                stats.append((nu,direct,opp))
            a.reject('omit reciprocal dilation',mismatch==0)
        for e,kap in product((0,1),(-1,1)):
            signs=[(sig**e)*(-sig)**j for sig in (1,-1)]
            a.check('axis parity',(signs[0]==kap*signs[1])==(kap==(-1)**(e+j)))
    return stats


def run_cuspgram():
    a=Audit()
    return a.receipt(dict(chart=chart(a),strip=strip(a)))


EXPECTED = {'cuspgram': 'e0fffc88251f640cd3f4f8c3329c3064387ad93f65b10726663da7a1eca7524c'}
MUTATIONS = [('mean density', 'cuspgram', 'mass*=F(p,p+1)', 'mass*=F(p,p-1)'), ('cusp width', 'cuspgram', 'h=M//N', 'h=M'), ('period loss', 'cuspgram', '2*N*h*R/mass', '2*N*h/mass'), ('inverse sign', 'cuspgram', 'k=-pow(M*R*i', 'k=pow(M*R*i'), ('discard level', 'cuspgram', 'b=h*k', 'b=k'), ('wrong dilation', 'cuspgram', 'd=(1+N*b*R*i)//q', 'd=(1+N*b*i)//q'), ('row real', 'cuspgram', 'F(R*i,q)+r*co', 'F(R*i,q)-r*co'), ('height', 'cuspgram', 'den=N*((q*x', 'den=N*N*((q*x'), ('Jacobian sign', 'cuspgram', '-ds*co/si-dt', 'ds*co/si-dt'), ('frequency shift', 'cuspgram', 'F0[(logindex(n)-u)%4]', 'F0[(logindex(n)+1-2*u)%4]'), ('opposite filter', 'cuspgram', 'g=conv(shape,K,-1)', 'g=conv(shape,K,1)'), ('dual coefficient', 'cuspgram', 'beam(cj(b),n,g)', 'beam(b,n,g)'), ('reciprocal argument', 'cuspgram', 'opp=match(B,d,r)', 'opp=match(B,r,d)'), ('spectrum phase', 'cuspgram', 'phase(k*logindex(n))', 'phase(-k*logindex(n))'), ('power sign', 'cuspgram', '(m[0]-n[0],m[1]-n[1])', '(m[0]-n[0],n[1]-m[1])'), ('mass normalization', 'cuspgram', 'mul((4,0),direct)', 'mul((2,0),direct)'), ('axis sign', 'cuspgram', '(sig**e)*(-sig)**j', '(sig**e)*(-1)**j')]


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
