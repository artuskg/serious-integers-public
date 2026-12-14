#!/usr/bin/env python3
"""CP-W2-035. Exact arithmetic, independent of other files. Python standard library."""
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


from math import gcd, lcm, isqrt
from functools import lru_cache


@lru_cache(None)
def divs(n):
    return [d for d in range(1,n+1) if n%d==0]


@lru_cache(None)
def mu(n):
    return 1 if n==1 else -sum(mu(d) for d in divs(n) if d<n)


@lru_cache(None)
def primitive(m):
    units=[u for u in range(m) if gcd(u,m)==1]
    v=len(units)
    C=[{1%m:0}]
    for x in units:
        if x in C[0]:
            continue
        y=x
        r=1
        while y not in C[0]:
            r+=1
            y=y*x%m
        C=[{u*pow(x,i,m)%m:(e+i*t)%v for u,e in c.items() for i in range(r)}
           for c in C for t in range(v) if r*t%v==c[y]]
    return [(v,c) for c in C if all(any(c[u] for u in c if (u-1)%d==0)
                                      for d in divs(m) if d<m)]


def prime_field(q,v):
    L=lcm(12,q,v)
    P=L+1
    while any(P%d==0 for d in range(2,isqrt(P)+1)):
        P+=L
    for i in range(2,P):
        t=pow(i,(P-1)//L,P)
        if all(pow(t,d,P)!=1 for d in divs(L) if d<L):
            return P,L,t
    raise ValueError('root')


def test_modulus(a,q,K):
    U=[u for u in range(q) if gcd(u,q)==1]
    v=len(U)
    P,L,root=prime_field(q,v)
    W=42
    f=[n**2+7*n+1 for n in range(W+1)]
    g=[n**3-5*n+2 for n in range(W+1)]
    def evaluate(sign):
        def rt(q,x):
            return pow(root,(sign*(L//q)*x)%L,P)
        det={pow(3,i,7):rt(3,i) for i in range(6)}
        def chi(n):
            return det.get(n%7,0)
        eps=rt(4,1)
        @lru_cache(None)
        def coeff(n,s):
            if n==1:
                return 1
            p=divs(n)[1]
            x=rt(4,p*s)
            D=pow(chi(p),s,P) if p!=7 else 0
            y=D*pow(x,-1,P)%P
            return ((x+y)*coeff(n//p,s)-
                    (D*coeff(n//(p*p),s) if n%(p*p)==0 else 0))%P
        def wave(u,s,b):
            return sum((rt(q,u*n)+K*rt(q,-u*n))*coeff(n,s)*b[n]
                       for n in range(1,W+1))*pow(2,-1,P)%P
        raw={u:(wave(u,1,f)-eps*chi(q)*wave(-pow(7*u,-1,q),-1,g))%P for u in U}
        H={}
        for m in divs(q):
            j=q//m
            for tag,(w,C) in enumerate(primitive(m)):
                def z(n):
                    return rt(w,C[n%m]) if n%m in C else 0
                def cz(n):
                    return pow(z(n),P-2,P)
                gauss=sum(z(t)*rt(m,t) for t in C)%P
                dual=sum(cz(t)*rt(m,t) for t in C)%P
                a.check('gauss_product',gauss*dual%P==m*z(-1)%P)
                direct=sum(raw[t]*cz(t) for t in U)%P
                if z(-1)!=K%P:
                    a.check('wrong_parity',direct==0)
                    continue
                phase=eps*chi(m)*z(7)*gauss**2*pow(m,-1,P)%P
                B=0
                for r in divs(j):
                    for l in divs(r):
                        c=mu(j//r)*cz(j//r)*mu(l)*chi(l)*z(l)*coeff(r//l,1)
                        u=r*l
                        o=j*j//u
                        A=sum(coeff(n,1)*z(n)*f[u*n] for n in range(1,W//u+1))
                        D=sum(coeff(n,-1)*cz(n)*g[o*n] for n in range(1,W//o+1))
                        B+=c*(r*A-phase*(j//l)*D)
                a.check('cofactor_pair',direct==dual*B%P)
                if B%P:
                    a.reject('wrong_reciprocal_sign',direct==-dual*B%P)
                H[m,tag]=B%P
        return raw,H
    x,y=evaluate(1)
    x1,y1=evaluate(-1)
    left=v*sum(x[t]*x1[t] for t in U)%P
    right=sum(m*y[m,k]*y1[m,k] for m,k in y)%P
    a.check('whole_weight',left==right)
    if left and v>1:
        a.reject('drop_unit_count',left==v*right%P)
    a.check('row_count',sum(len(primitive(m)) for m in divs(q))==v)
    return [q,K,left,len(y)]


def run_paireddefect():
    a=Audit()
    rows=[test_modulus(a,q,K) for q in range(1,41) if q%7 for K in (-1,1)]
    for j in range(1,130):
        for r in divs(j):
            for l in divs(r):
                u=r*l
                h=F(r,l)
                a.check('low_cost',h*(1+F(j,u))<=2*j)
                a.check('high_cost',h*(1+F(u,j))<=2*j)
                a.check('ratio_reflection',u*(j*j//u)==j*j)
                if u!=j:
                    a.reject('fixed_ratio',F(j,u)==F(u,j))
    for x,y,t,w in product(range(-3,4),repeat=4):
        for u,v in ((0,1),(1,0),(F(3,5),F(4,5))):
            d=x-u*t-v*w
            e=y-v*t+u*w
            b=t-u*x-v*y
            c=w-v*x+u*y
            a.check('paired_real',x*d+y*e+t*b+w*c==d*d+e*e)
            if x*d+y*e!=t*b+w*c:
                a.reject('one_half',2*(x*d+y*e)==d*d+e*e)
    for T in range(1,38):
        I=range(T,2*T)
        v={i:(i%7)-2 for i in I}
        raw={}
        for m,n in product(I,repeat=2):
            raw[m*n]=raw.get(m*n,0)+v[m]*v[n]
        left=sum(t*t for t in raw.values())
        rhs=0
        for r,s in product(range(1,2*T),repeat=2):
            if gcd(r,s)>1:
                continue
            dot=sum(v[r*d]*v[s*d] for d in range(1,2*T//max(r,s)+1) if r*d in v and s*d in v)
            rhs+=dot**2
        a.check('fourth_moment',left==rhs)
    return a.receipt(dict(rows=rows,max_cofactor=129,max_dyad=37))


EXPECTED = {'paireddefect': 'b79719ec2d90709c60c1a265467913ea4be7210366c0fe5994c2aa8dc9db6d75'}
MUTATIONS = [('reciprocal sign', 'paireddefect', 'wave(-pow(7*u,-1,q)', 'wave(pow(7*u,-1,q)'), ('conjugate side', 'paireddefect', '-1,q),-1,g', '-1,q),1,g'), ('gauss sign', 'paireddefect', 'gauss*dual%P==m*z(-1)%P', 'gauss*dual%P==m%P'), ('unit filter', 'paireddefect', 'if z(-1)!=K%P', 'if z(-1)==K%P'), ('conductor phase', 'paireddefect', 'eps*chi(m)*z(7)', 'eps*chi(m)*cz(7)'), ('root winding', 'paireddefect', '*gauss**2*', '*dual**2*'), ('overlap', 'paireddefect', '*cz(j//r)*', '*(cz(j//r) or 1)*'), ('wrong cofactor sign', 'paireddefect', 'c=mu(j//r)', 'c=1'), ('local determinant', 'paireddefect', '*mu(l)*chi(l)*z(l)', '*mu(l)*z(l)'), ('missing lower', 'paireddefect', '*coeff(r//l,1)', '*coeff(r,1)'), ('direct height', 'paireddefect', 'u=r*l\n                        o=', 'u=r\n                        o='), ('mirror height', 'paireddefect', 'o=j*j//u', 'o=u'), ('direct scale', 'paireddefect', 'r*A-phase', 'A-phase'), ('dual scale', 'paireddefect', 'phase*(j//l)*D', 'phase*(j//r)*D'), ('orthogonality weight', 'paireddefect', 'right=sum(m*y', 'right=sum(q*y'), ('minus normalization', 'paireddefect', 'F(j,u))<=2*j', 'F(j,u))<=j'), ('plus normalization', 'paireddefect', 'F(u,j))<=2*j', 'F(u,j))<=j'), ('no reflection', 'paireddefect', 'x*d+y*e+t*b+w*c', 'x*d+y*e'), ('conjugation', 'paireddefect', 'd=x-u*t-v*w', 'd=x-u*t+v*w'), ('lost collisions', 'paireddefect', 'if gcd(r,s)>1', 'if gcd(r,s)>2'), ('linearity', 'paireddefect', 'rhs+=dot**2', 'rhs+=dot')]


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
