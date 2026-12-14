#!/usr/bin/env python3
"""CP-W2-044. Exact arithmetic, independent of other files. Python standard library."""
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
    def evaluate(sign,probe):
        def rt(q,x):
            return pow(root,(sign*(L//q)*x)%L,P)
        det={pow(3,i,7):rt(3,i) for i in range(6)}
        def chi(n):
            return det.get(n%7,0)
        eps=rt(4,1)
        # Signed identity with unequal lengths, two inner shapes and complex filters.
        I,J=(27,0) if probe else (13,89)
        f=[n**2+eps*(7*n+1) for n in range(I+1)]
        g=[n**3-5*n+2+eps*n*n for n in range(J+1)]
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
                       for n in range(1,len(b)))*pow(2,-1,P)%P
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
                        A=sum(coeff(n,1)*z(n)*f[u*n] for n in range(1,I//u+1))
                        D=sum(coeff(n,-1)*cz(n)*g[o*n] for n in range(1,J//o+1))
                        B+=c*(r*A-phase*(j//l)*D)
                a.check('cofactor_pair',direct==dual*B%P)
                if B%P:
                    a.reject('wrong_reciprocal_sign',direct==-dual*B%P)
                H[m,tag]=B%P
        return raw,H
    x,y=evaluate(1,False)
    x1,y1=evaluate(-1,True)
    left=v*sum(x[t]*x1[t] for t in U)%P
    right=sum(m*y[m,k]*y1[m,k] for m,k in y)%P
    a.check('whole_weight',left==right)
    if left and v>1:
        a.reject('drop_unit_count',left==v*right%P)
    a.check('row_count',sum(len(primitive(m)) for m in divs(q))==v)
    wrong=v*sum(x[t]*x[t] for t in U)%P
    if wrong!=left:
        a.reject('same_input',wrong==right)
    if any(m<q and y[m,k]*y1[m,k]%P for m,k in y):
        diagonal=sum(q*y[m,k]*y1[m,k] for m,k in y if m==q)%P
        if diagonal!=right:
            a.reject('omit_induced',left==diagonal)
    return [q,K,left,len(y)]

def run_polarized():
    a=Audit()
    rows=[test_modulus(a,q,K) for q in range(1,49) if q%7 for K in (-1,1)]
    for j in range(1,174):
        for r in divs(j):
            for l in divs(r):
                u=r*l
                h=F(r,l)
                mirror=j*j//u
                a.check('direct_divisor',h/u==F(1,l*l))
                a.check('opposite_divisor',h*u==r*r)
                a.check('mirror',F(mirror,j*j)==F(1,u))
                if r!=l:
                    a.reject('no_square_root',h*h*u==r*r)
                if u!=j:
                    a.reject('fixed_scale',F(u,j*j)==F(1,u))
                for Q in (max(1,(j+1)//2),2*j,5*j):
                    J=F(j,Q)
                    # Use Q as an upper model for either direct length.
                    direct=h*(1+Q*J**2/u)
                    opposite=h*(1+F(u,Q))
                    a.check('sieve_short',direct<=3*j)
                    a.check('sieve_long',opposite<=j+F(j*j,Q))
                    a.check('polarized',direct*opposite<=3*j*j*(1+F(j,Q)))
                    a.check('cofactor_mass',F(1,j**3)*F(1,Q**2)==F(j,1)/((Q*j)**2*j**2))
                    if j>1:
                        a.reject('square_transform',F(1,j**3)==F(1,j**2))
    # Exact end reserve on a closed log interval, and a last-block control.
    for L in range(24,97):
        for t in range(0,L//8+1):
            lo=(5*L+3)//4-t
            hi=7*L//4-t
            a.check('fixed_divisor_window',lo>=L and hi<=2*L)
            if t:
                a.reject('missing_buffer',L-t>=L)
    return a.receipt(dict(rows=rows,max_cofactor=173,direct=13,opposite=89))


EXPECTED = {'polarized': '51bb7dbeeca072e27a4c155163d4b2a8489febd1ebce10c94271a626d3343009'}
MUTATIONS = [('reciprocal sign', 'polarized', 'wave(-pow(7*u,-1,q)', 'wave(pow(7*u,-1,q)'), ('conjugate side', 'polarized', '-1,q),-1,g', '-1,q),1,g'), ('gauss sign', 'polarized', 'gauss*dual%P==m*z(-1)%P', 'gauss*dual%P==m%P'), ('unit filter', 'polarized', 'if z(-1)!=K%P', 'if z(-1)==K%P'), ('conductor phase', 'polarized', 'eps*chi(m)*z(7)', 'eps*chi(m)*cz(7)'), ('root winding', 'polarized', '*gauss**2*', '*dual**2*'), ('overlap', 'polarized', '*cz(j//r)*', '*(cz(j//r) or 1)*'), ('wrong cofactor sign', 'polarized', 'c=mu(j//r)', 'c=1'), ('local determinant', 'polarized', '*mu(l)*chi(l)*z(l)', '*mu(l)*z(l)'), ('missing lower', 'polarized', '*coeff(r//l,1)', '*coeff(r,1)'), ('direct height', 'polarized', 'u=r*l\n                        o=', 'u=r\n                        o='), ('mirror height', 'polarized', 'o=j*j//u', 'o=u'), ('direct scale', 'polarized', 'r*A-phase', 'A-phase'), ('dual scale', 'polarized', 'phase*(j//l)*D', 'phase*(j//r)*D'), ('orthogonality weight', 'polarized', 'right=sum(m*y', 'right=sum(q*y'), ('conjugate filter', 'polarized', '+eps*n*n', '-eps*n*n'), ('probe polarity', 'polarized', 'x1,y1=evaluate(-1,True)', 'x1,y1=evaluate(1,True)'), ('short length', 'polarized', 'I//u+1', 'I//u'), ('long length', 'polarized', 'J//o+1', 'J//o'), ('short divisor', 'polarized', 'h/u==F(1,l*l)', 'h/u==F(1,l)'), ('long divisor', 'polarized', ',h*u==r*r', ',h*u==r*l'), ('weight loss', 'polarized', 'F(1,j**3)*F(1,Q**2)', 'F(1,j**2)*F(1,Q**2)'), ('conductor edge', 'polarized', 'lo=(5*L+3)//4-t', 'lo=L-t')]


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
