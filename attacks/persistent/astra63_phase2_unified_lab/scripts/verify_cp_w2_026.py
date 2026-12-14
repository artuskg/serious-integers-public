#!/usr/bin/env python3
"""CP-W2-026. Exact arithmetic, independent of other files. Python standard library."""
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


"""Exact tests for two cusp towers and one common mask projection."""
from math import gcd


def tower(a):
    rec=[]
    for M,N in [(1,1),(2,1),(4,2),(6,3),(12,4),(15,5),(30,6)]:
        h=M//N
        levels=sorted({1,M,h,h*h,*[x for x in [2,3,5,9] if M%x==0]})
        for C,T in product(levels,repeat=2):
            for k in range(1,7):
                # Gamma_0(M C) / Gamma(C,T), and the lower counterpart.
                c=M*C*k
                eps=(-1)**k
                x=eps+c
                b=k*x+eps
                d=eps+k*c
                a.check('top row',x*d-b*c==1)
                j=b*pow(x,-1,T)%T
                a.check('upper representative',(b-x*j)%T==0 and (d-j*c)%M==d%M)
                a.check('upper count',sum((b-x*v)%T==0 for v in range(T))==1)
                y=T*k
                d=eps+M*y
                v=M*(k*d+eps)
                x=eps+k*M*y
                a.check('bottom row',x*d-v*y==1)
                j=(v//M)*pow(d,-1,C)%C
                a.check('lower representative',(v-M*d*j)%(M*C)==0)
                a.check('lower count',sum((v-M*d*i)%(M*C)==0 for i in range(C))==1)
                rec.append((M,N,C,T,k,j))
            for D in levels:
                if gcd(D,T)!=1:
                    continue
                # U_{D/T} on the upper algebra. Test using generators of levels.
                top=F(D,T)*T
                bot=M*C*D*F(T,D)
                a.check('raise and lower',top==D and bot==M*C*T)
                # w_N on the rectangular tower.
                a.check('Weyl horizontal',F(M*T,N)%T==0)
                a.check('Weyl vertical',N*h*C==M*C)
                if T>D and T>1:
                    a.reject('inverse ratio',F(T,D)*T==top)
    return rec


def mult(x,y):
    return x[0]*y[0]-x[1]*y[1], x[1]*y[0]+x[0]*y[1]


def sumc(xs):
    w=z=0
    for u,v in xs:
        w+=u
        z+=v
    return w,z


def conj(x):
    return x[0],-x[1]


def diff(j,k):
    return tuple(x-y for x,y in zip(j,k))


def apply_mask(H,V):
    keys={tuple(x+y for x,y in zip(j,k)) for j in H for k in V}
    return {n:sumc(mult(h,V.get(diff(n,k),(0,0))) for k,h in H.items()) for n in keys}


def pairing(W,V,r):
    return sumc(mult(v,conj(V.get(n,(0,0)))) for j,v in W.items()
                for n in [diff(j,tuple(-x for x in r))])


def test_masks(a):
    rec=[]
    for j in range(1,8):
        H={(x,y):((x+2*y-j)%5-2,(3*y-x*j)%5-2)
           for x in range(-2,2) for y in range(-1,2)}
        if j>1:
            H[(0,0)]=(j+2,2*j+1)
        J={(x,y):(1+x*j-y,x-y*j-2) for x in range(4) for y in range(3)}
        B={(x-2,y-1):(-y,x*j+3) for x in range(4) for y in range(3)}
        stat=[]
        for W,V in ((J,J),(B,B),(B,J)):
            H1=apply_mask(H,W)
            H2=apply_mask(H,V)
            lhs=pairing(H1,H2,(0,0))
            rhs=sumc(mult(mult(h,conj(g)),pairing(W,V,diff(k,l)))
                     for k,h in H.items() for l,g in H.items())
            a.check('Laurent Gram',lhs==rhs)
            K={(x+2,y+1):q for (x,y),q in H.items()}
            a.check('positive shifts',min(min(k) for k in K)>=0 and
                    pairing(apply_mask(K,W),apply_mask(K,V),(0,0))==lhs)
            neg=sumc(mult(mult(h,conj(g)),pairing(W,V,diff(l,k)))
                     for k,h in H.items() for l,g in H.items())
            if W is B and V is J:
                if j==1:
                    a.check('common phase insensitive',neg==lhs and
                            all(x+y==0 for x,y in H.values()))
                else:
                    a.reject('reverse cross',neg==lhs)
            stat.append(lhs)
        aa,bb,ab=stat
        a.check('positive measures',aa[1]==bb[1]==0 and aa[0]>0 and bb[0]>0)
        a.check('Cauchy',mult(ab,conj(ab))[0]<aa[0]*bb[0])
        rec.append(stat)
    return rec


def pair(a):
    stats=[]
    for q in (2,3,5,7,11):
        z=F(1,q*q)
        def den(x,y):
            return (1-z*z)**2-z*(1+z*z)*x*y+z*z*(x*x+y*y)
        for i,j in product(range(-6,7),range(-8,9)):
            x=F(i,3)
            y=(1+z)*q*F(j,8)
            def seq(t):
                v=[F(1),t/q]
                for k in range(20):
                    v.append(t/q*v[-1]-z*v[-2])
                return v
            u,v=seq(x),seq(y)
            # Check the four-root cross series through degree 21.
            A=den(x,y)
            m0=1-z*z-z*(1-z)/(1+z)*y*y
            ratio=den(x,x)*den(y,y)/(A*A)
            a.check('modulus',0<=ratio<=1 and (ratio==1)==(x==y))
            a.check('endpoint',m0==den(y,y)/(1-z*z) and (ratio==0)==(abs(j)==8))
            if i and j and abs(j)<8:
                a.reject('reversed argument',A==den(-x,y))
            L=[F(1),-z*x*y,z*z*(x*x+y*y-2),-z**3*x*y,z**4]
            for k in range(22):
                a.check('product recurrence',
                        sum(w*u[k-m]*v[k-m] for m,w in enumerate(L) if m<=k)
                        ==(1 if k==0 else -z*z if k==2 else 0))
            stats.append((q,i,j,A,ratio))
    return stats


def run_masktowerc():
    a=Audit()
    return a.receipt(dict(tower=tower(a),mask=test_masks(a),pair=pair(a)))


EXPECTED = {'masktowerc': '1d3af98189d2db3d8e90db1fde7434f8be054c513cfd9443ca1d93e382c5fbc8'}
MUTATIONS = [('upper sign', 'masktowerc', 'j=b*pow(x,-1,T)%T', 'j=-b*pow(x,-1,T)%T'), ('inverse dropped', 'masktowerc', '(v//M)*pow(d,-1,C)%C', '(v//M)%C'), ('lower divisor', 'masktowerc', '(v-M*d*j)%(M*C)', '(v-d*j)%(M*C)'), ('opposite level', 'masktowerc', 'bot=M*C*D*F(T,D)', 'bot=M*C*D*F(D,T)'), ('upper level', 'masktowerc', 'top=F(D,T)*T', 'top=F(T,D)*T'), ('cusp ratio', 'masktowerc', 'h=M//N', 'h=M'), ('mask covector', 'masktowerc', 'mult(h,conj(g)),pairing(W,V,diff(k,l))', 'mult(h,g),pairing(W,V,diff(k,l))'), ('Laurent direction', 'masktowerc', 'pairing(W,V,diff(k,l))', 'pairing(W,V,diff(l,k))'), ('nonnegative shift', 'masktowerc', 'K={(x+2,y+1)', 'K={(x+1,y+1)'), ('common phase', 'masktowerc', 'if j>1:', 'if j>6:'), ('cross shift', 'masktowerc', 'tuple(-x for x in r)', 'tuple(x for x in r)'), ('kernel first', 'masktowerc', 'z*(1+z*z)*x*y', 'z*(1-z*z)*x*y'), ('endpoint compression', 'masktowerc', 'z*(1-z)/(1+z)*y*y', 'z*(1+z)/(1-z)*y*y'), ('square energy', 'masktowerc', '/(A*A)', '/A'), ('root recursion', 'masktowerc', 't/q*v[-1]-z', 't/q*v[-1]+z'), ('cross coefficient', 'masktowerc', '-z**3*x*y,z**4', 'z**3*x*y,z**4'), ('numerator', 'masktowerc', '-z*z if k==2', '-z*z if k==3')]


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
