#!/usr/bin/env python3
"""CP-W2-034. Exact arithmetic, independent of other files. Python standard library."""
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


def run_balancedc():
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
                    R=F(2,21)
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
    # The infinitesimal identity is a noncommutative quadratic identity.
    a.check('bracket',sub(mul(U,V),mul(V,U))==scale(H,2))
    a.check('weyl',mul(S,mul(U,scale(S,-1)))==scale(V,-1))
    a.check('dilation',mul(S,mul(H,scale(S,-1)))==scale(H,-1))

    # Symmetric powers via first-order operators on binary homogeneous polynomials.
    def act(X,P):
        u,v,w,z=X
        degree=len(P)-1
        out=[F(0)]*len(P)
        for i,b in enumerate(P):
            out[i]+=b*(u*i+z*(degree-i))
            if i:
                out[i-1]+=b*w*i
            if i<degree:
                out[i+1]+=b*v*(degree-i)
        return tuple(out)
    def lap(A,D,f):
        return sub(pl(act(A,act(A,f)),act(D,act(D,f))),act(D,f))
    for deg in range(1,24):
        for i in range(deg+1):
            f=tuple(int(j==i) for j in range(deg+1))
            delta=sub(lap(U,H,f),lap(V,scale(H,-1),f))
            factor=act(pl(U,V),act(sub(U,V),f))
            a.check('noncommuting_laplacians',delta==factor)
            if 2*i!=deg:
                a.reject('reverse_order',delta==act(sub(U,V),act(pl(U,V),f)))
    # Hyperbolic one-parameter subgroup conjugates two independent nilpotents.
    for m in range(2,30):
        u0=F(m*m+1,2*m)
        v0=F(m*m-1,2*m)
        A=(u0,v0,v0,u0)
        B=(u0,-v0,-v0,u0)
        for sign in (-1,1):
            D=(1,-sign,sign,-1)
            a.check('nilpotent',mul(D,D)==(0,0,0,0))
            a.check('contraction',mul(A,mul(D,B))==scale(D,F(m)**(2*sign)))
    # Right translation composes with an affine frame. The recorded log shift
    # and the induced physical phase are tested against the actual matrix product.
    for z1,z2,u,n in product(range(1,7),range(1,8),range(-3,4),(-5,-1,1,5)):
        X=F(1,z1)
        f=(X,F(3,11),0,1)
        g=mul(f,mul((z2,0,0,1),(1,u,0,1)))
        a.check('shift_intertwining',g[0]*n==F(n*z2,z1))
        a.check('phase_intertwining',n*(g[1]-f[1])==F(n*u*z2,z1))
        if z1!=z2:
            a.reject('shift_conjugation',g[0]*n==F(n*z1,z2))
    # The Bessel differential operator after changing from y to v=log y.
    for c,v,t in product(range(1,9),range(-8,9),range(-4,5)):
        Q=c
        D=t+F(c,2)
        D2=v*v*c+t+F(c,4)
        a.check('bessel_sign',D2-D-v*v*Q==-F(Q,4))
        if v:
            a.reject('potential_sign',D2-D+v*v*Q==-F(Q,4))
    # Extraction of bad-supported coefficients under every good Hecke relation.
    for alpha,beta,seed in product((-2,-1,0,1,2),(-1,1,2),(-1,0,1,3)):
        vals=[seed]
        for j in range(1,15):
            vals.append((alpha+beta)*vals[-1]-(alpha*beta*vals[-2] if j>1 else 0))
            expected=seed*sum(alpha**k*beta**(j-k) for k in range(j+1))
            a.check('ramified_seed',vals[-1]==expected)
    return a.receipt(dict(frame_branches=branches,max_symmetric_power=23))


EXPECTED = {'balancedc': 'b74d027566464587aa08bf6b0195cee2180038c32f22482013c3424baace6f19'}
MUTATIONS = [('wrong inverse', 'balancedc', 'b=-h*pow', 'b=h*pow'), ('opposite row', 'balancedc', 'gamma=(m,-r,-N*b,d)', 'gamma=(m,r,-N*b,d)'), ('Fricke period', 'balancedc', '(1,h,0,1),-N', '(1,N,0,1),-N'), ('shift sign', 'balancedc', 'F(b,m)-c/', 'F(b,m)+c/'), ('wrong squared denominator', 'balancedc', 'Y0=s/(N*m*m*R)', 'Y0=s/(N*m*R)'), ('lost radial derivative', 'balancedc', 'c*(-c/s)-s', 'c*(-c/s)+s'), ('chart rotation', 'balancedc', '(c,-s,s,c)', '(c,s,-s,c)'), ('conjugation', 'balancedc', '(e*u,-e*v)', '(e*u,e*v)'), ('missed density', 'balancedc', 'AM*=F(p,p+1)', 'AM*=F(p+1,p)'), ('group volume', 'balancedc', 'vol=F(M,3)', 'vol=F(N,3)'), ('bracket orientation', 'balancedc', 'sub(mul(U,V),mul(V,U))', 'sub(mul(V,U),mul(U,V))'), ('adjoint sign', 'balancedc', 'scale(V,-1))', 'scale(V,1))'), ('radial drift', 'balancedc', '))),act(D,f))', '))),scale(act(D,f),-1))'), ('reflected drift', 'balancedc', 'lap(V,scale(H,-1),f)', 'lap(V,H,f)'), ('noncommuting order', 'balancedc', 'act(pl(U,V),act(sub(U,V),f))', 'act(sub(U,V),act(pl(U,V),f))'), ('hyperbolic sign', 'balancedc', 'F(m)**(2*sign)', 'F(m)**(-2*sign)'), ('height scale', 'balancedc', 'g[0]*n==F(n*z2,z1)', 'g[0]*n==F(n,z1*z2)'), ('translation phase', 'balancedc', 'F(n*u*z2,z1)', 'F(n*u,z1)'), ('bessel potential', 'balancedc', 'D2-D-v*v*Q', 'D2+D-v*v*Q'), ('central eigenvalue', 'balancedc', '-v*v*Q==-F(Q,4)', '-v*v*Q==-F(Q,2)'), ('ramified multiplicity', 'balancedc', 'alpha*beta*vals[-2]', 'alpha*beta*vals[-1]')]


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
