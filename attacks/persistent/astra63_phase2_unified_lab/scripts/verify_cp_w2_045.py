#!/usr/bin/env python3
"""CP-W2-045. Exact arithmetic, independent of other files. Python standard library."""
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


from math import gcd


def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)


def scale(A,t):
    return tuple(t*a for a in A)


def pl(*L):
    return tuple(sum(col) for col in zip(*L))


def sub(A,B):
    return pl(A,scale(B,-1))


def run_disparate():
    a=Audit()
    S=(0,-1,1,0)
    U=(0,1,0,0)
    V=(0,0,1,0)
    H=(F(1,2),0,0,F(-1,2))
    # Left frame equality determines the inverse base point and the rotation.
    branches=0
    for N,h in ((1,1),(1,2),(3,2),(5,3),(17,1),(17,2)):
        M=N*h
        w=(0,-1,N,0)
        for m in range(2,20):
            if gcd(m,M)>1:
                continue
            for r in range(1,m):
                if gcd(r,m)>1:
                    continue
                b=-h*pow(M*r,-1,m)
                d=(1+N*r*b)//m
                gamma=(m,-r,-N*b,d)
                a.check('lift',m*d-N*r*b==1 and b%h==0 and (N*r*b+1)%m==0)
                a.check('weight',m*d%M==1%M)
                a.check('period',mul(w,mul((1,0,-M,1),w))==scale((1,h,0,1),-N))
                if m>2:
                    a.reject('opposite_lift',(N*r*b-1)%m==0)
                for c,s in ((F(0),F(1)),(F(3,5),F(4,5)),(F(-5,13),F(12,13))):
                    D=3*m+1
                    X=F(2+m%4)
                    B=D*D/X
                    radius=F(3,7)
                    R=radius/X
                    shift=F(r,m)
                    base=mul((R,shift,0,1),mul(S,(s,-c,0,1)))
                    U0=F(b,m)-c/(N*m*m*R)
                    Y0=s/(N*m*m*R)
                    result=mul(gamma,base)
                    expect=mul(w,(Y0,U0,0,1))
                    a.check('frame',result==scale(expect,m*R))
                    if c:
                        a.reject('missed_offset',result==scale(mul(w,(Y0,F(b,m),0,1)),m*R))
                    jac=(c*(-c/s)-s)/(N*m*m*R)
                    a.check('jacobian',-jac*N*R*s==F(1,m*m))
                    a.check('rotation',mul(mul(S,(s,-c,0,1)),(c,-s,s,c))==scale((s,c,0,1),-1))
                    a.check('paired_height',N*m*m*R*Y0==s)
                    ratio=F(m,D)
                    a.check('opposite_center',1/Y0==B*N*ratio**2*radius/s)
                    a.check('tail_scales',X*X<=D*D and X*B==D*D)
                    if X!=D:
                        a.reject('balanced_center',1/Y0==X*N*ratio**2*radius/s)
                    branches+=1
        for e in (-1,1):
            for x,y in product((-2,1,4),(-3,0,1)):
                # Conjugating the waveform reverses the sign-frequency slots.
                pair=((x,y),(e*x,e*y))
                swapped=tuple((e*u,-e*v) for u,v in pair[::-1])
                a.check('opposite_conjugate',swapped==((x,-y),(e*x,-e*y)))
        # Strip pi factors. A'=pi^2 A_M, vol'=vol/pi.
        vol=F(M,3)
        AM=F(6)
        for p in (2,3,5,17):
            if M%p==0:
                vol*=F(p+1,p)
                AM*=F(p,p+1)
        a.check('haar_factor',AM*vol==2*N*h)
        a.reject('missing_double',AM*vol==N*h)
    # Weyl conjugation swaps the two affine generators.
    a.check('bracket',sub(mul(U,V),mul(V,U))==scale(H,2))
    a.check('weyl',mul(S,mul(U,scale(S,-1)))==scale(V,-1))
    a.check('dilation',mul(S,mul(H,scale(S,-1)))==scale(H,-1))


    # Check the full-level coset argument, including the weight on infinity.
    matrices=0
    for M in (2,3,5,8,10,15):
        for p in (2,3,5,7,11):
            if M%p==0:
                continue
            A=[(1,j,0,p) for j in range(p)]+[(p,0,0,1)]
            for j,k,l in product((-1,0,1),(-2,1),(-1,0,1)):
                B=mul(mul((1,j,0,1),(1,0,M*k,1)),(1,l,0,1))
                # Insert a matrix with nontrivial bottom-right residue.
                u=next(x for x in range(2,M+2) if gcd(x,M)==1)
                v=pow(u,-1,M)
                B=mul((u,(u*v-1)//M,M,v),B)
                seen=set()
                for i,T in enumerate(A):
                    C=mul(T,B)
                    x,y=C[:2] if i!=p else C[2:]
                    t=(y*pow(x,-1,p))%p if x%p else p
                    seen.add(t)
                    r,s,jj,d=A[t]
                    adj=(d,-s,-jj,r)
                    Z=mul(C,adj)
                    a.check('coset_integral',all(z%p==0 for z in Z))
                    Z=tuple(z//p for z in Z)
                    a.check('coset_level',Z[2]%M==0 and Z[0]*Z[3]-Z[1]*Z[2]==1)
                    a.check('coset_weight',(p**(i==p)*Z[3]-p**(t==p)*B[3])%M==0)
                    a.check('coset_identity',mul(Z,A[t])==C)
                    if (Z[3]-B[3])%M:
                        a.reject('forget_infinity',(Z[3]-B[3])%M==0)
                    matrices+=1
                a.check('permutation',len(seen)==p+1)
            for n in range(1,9):
                x=p**n
                low=mul((x,0,0,1),mul((1,0,M,1),(F(1,x),0,0,1)))
                a.check('lower_step',low==(1,0,F(M,x),1))
                a.reject('growing_step',low[2]==M*x)

    # The shape shift is minus when moving the underlying height,
    # and plus under right dilation of the limiting map.
    for q,t,r in product(range(-6,7),range(-6,7),range(-5,6)):
        shape=lambda y: y*y*y+4*y+3
        a.check('height_shift',shape((q+t)-t)==shape(q))
        a.check('affine_plus',shape((q+r)-t-r)==shape(q-t))
        if r:
            a.reject('affine_minus',shape((q-r)-t-r)==shape(q-t))
        if r>0:
            x=F(2)**r
            n=(1,t,0,1)
            d=(x,0,0,1)
            a.check('modulation',mul(d,n)==mul((1,x*t,0,1),d))
            a.check('filter_direction',mul(S,d)==scale(mul((F(1,x),0,0,1),S),x))
    # Exact switched convolution norms and the common Weyl output for
    # arbitrary nonreal finite filters on a discrete log frequency axis.
    for k in range(1,12):
        h={n:(n*n-n+3)*(1 if n<=0 else -1) for n in range(-k,k+1)}
        K={n:(3*n-k,2+n*n) for n in range(-k+1,k+1)}
        def val(x,s):
            return tuple(sum(pair[i]*h.get(x+s*n,0) for n,pair in K.items())
                         for i in (0,1))
        def energy(s):
            return sum(w*w for x in range(-2*k,2*k+1) for w in val(x,s))
        a.check('equal_norm',energy(1)==energy(-1)>0)
        for x in range(-2*k,2*k+1):
            out=tuple(sum(pair[i]*h.get(-(x+n),0) for n,pair in K.items()) for i in (0,1))
            a.check('weyl_filter',out==val(-x,-1))
            if out!=val(-x,1):
                a.reject('same_filter',out==val(-x,1))
    return a.receipt(dict(frame_branches=branches,hecke_terms=matrices,max_filter_radius=11))


EXPECTED = {'disparate': '489b099f9c2680f8384050391a4418eddaa057304908443d6a9a0a967e4086df'}
MUTATIONS = [('wrong inverse', 'disparate', 'b=-h*pow', 'b=h*pow'), ('opposite row', 'disparate', 'gamma=(m,-r,-N*b,d)', 'gamma=(m,r,-N*b,d)'), ('Fricke period', 'disparate', '(1,h,0,1),-N', '(1,N,0,1),-N'), ('shift sign', 'disparate', 'F(b,m)-c/', 'F(b,m)+c/'), ('wrong squared denominator', 'disparate', 'Y0=s/(N*m*m*R)', 'Y0=s/(N*m*R)'), ('lost radial derivative', 'disparate', 'c*(-c/s)-s', 'c*(-c/s)+s'), ('chart rotation', 'disparate', '(c,-s,s,c)', '(c,s,-s,c)'), ('conjugation', 'disparate', '(e*u,-e*v)', '(e*u,e*v)'), ('missed density', 'disparate', 'AM*=F(p,p+1)', 'AM*=F(p+1,p)'), ('group volume', 'disparate', 'vol=F(M,3)', 'vol=F(N,3)'), ('bracket orientation', 'disparate', 'sub(mul(U,V),mul(V,U))', 'sub(mul(V,U),mul(U,V))'), ('adjoint sign', 'disparate', 'scale(V,-1))', 'scale(V,1))'), ('balanced shortcut', 'disparate', 'B=D*D/X', 'B=X'), ('opposite chart', 'disparate', 'B*N*ratio**2*radius/s', 'B*N/ratio**2*radius/s'), ('heights product', 'disparate', 'X*B==D*D', 'X*B==D'), ('row infinity', 'disparate', 'if i!=p else C[2:]', 'if i==p else C[2:]'), ('inverse coset', 'disparate', 'adj=(d,-s,-jj,r)', 'adj=(d,s,-jj,r)'), ('omega weight', 'disparate', 'p**(i==p)*Z[3]', 'Z[3]'), ('row multiplier', 'disparate', 'mul(Z,A[t])==C', 'mul(A[t],Z)==C'), ('lower step', 'disparate', 'low==(1,0,F(M,x),1)', 'low==(1,0,M*x,1)'), ('height sign', 'disparate', 'shape((q+t)-t)', 'shape((q+t)+t)'), ('affine sign', 'disparate', 'shape((q+r)-t-r)', 'shape((q-r)-t-r)'), ('inverse factor', 'disparate', '(1,x*t,0,1)', '(1,t/x,0,1)'), ('swap shift', 'disparate', 'out==val(-x,-1)', 'out==val(-x,1)'), ('conjugate filter', 'disparate', 'pair[i]*h.get(-(x+n),0)', '(-1)**i*pair[i]*h.get(-(x+n),0)')]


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
