#!/usr/bin/env python3
"""CP-W2-051. Exact arithmetic, independent of other files. Python standard library."""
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
        I,J=(49,0) if probe else (49,65)
        f=[n**3+eps*(7*n+1) for n in range(I+1)]
        g=[n**2-5*n+1+eps*n*n*n for n in range(J+1)]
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


def unit(k):
    return (1,1j,-1,-1j)[k%4]


def character(p,g,h):
    return {pow(g,i,p):unit(i*h) for i in range(p-1)}


def split(n):
    u=1
    p=2
    while p*p<=n:
        while n%(p*p)==0:
            u*=p
            n//=p*p
        p+=1
    return u,n


def reduce_field(items):
    # Coefficient of sqrt(n) in the squarefree radical basis.
    D={}
    for n,c in items:
        k,v=split(n)
        D[v]=D.get(v,0)+k*c
    return {v:c for v,c in D.items() if c}


def cofactor(a):
    X=character(17,3,1)
    def chi(n):
        return X.get(n%17,0)
    @lru_cache(None)
    def coeff(n):
        if n==1:
            return 1
        p=divs(n)[1]
        x=unit(p+1)
        y=chi(p)*x.conjugate()
        return (x+y)*coeff(n//p)-(chi(p)*coeff(n//(p*p)) if n%(p*p)==0 else 0)
    @lru_cache(None)
    def formal(n):
        if n==1:
            return 1
        p=divs(n)[1]
        return unit((p*p+3*p+1)%4)*formal(n//p)
    for m,gen in ((5,2),(13,2)):
        for h in (1,2,3):
            D=character(m,gen,h)
            def psi(n):
                return D.get(n%m,0)
            @lru_cache(None)
            def grouped(j):
                H={}
                for r in divs(j):
                    for d in divs(r):
                        c=(mu(j//r)*psi(j//r).conjugate()*mu(d)*chi(d)*psi(d)*coeff(r//d))
                        u=r*d
                        H.setdefault(u,[]).append((r//d,c))
                return {k:reduce_field(v) for k,v in H.items() if reduce_field(v)}
            for j in range(1,76):
                if j%17==0:
                    continue
                H=grouped(j)
                for u in divs(j*j):
                    G={k:chi(j)*x.conjugate() for k,x in H.get(j*j//u,{}).items()}
                    a.check('radical_pair',H.get(u,{})==G)
                    if G and G!=H.get(j*j//u,{}):
                        a.reject('raw_flip',H.get(u,{})==H.get(j*j//u,{}))
                if j==1:
                    a.check('unit_anchor',H=={1:{1:1}})
                if j%m==0:
                    a.check('overlap_support',all(u%m==0 for u in H))
                # Multiplicative decomposition via coprime local factors.
                p=divs(j)[1] if j>1 else 1
                t=j
                while t>1 and t%p==0:
                    t//=p
                if 1<t<j:
                    P=grouped(j//t)
                    Q=grouped(t)
                    product_map={x*y:reduce_field((k*l,c*d) for k,c in L.items()
                                                  for l,d in R.items())
                                 for x,L in P.items() for y,R in Q.items()}
                    a.check('multiplicative',H==product_map)
                vector=reduce_field((k,c*formal(u)) for u,L in H.items() for k,c in L.items())
                norm=reduce_field((k*l,c.conjugate()*d) for k,c in vector.items()
                                  for l,d in vector.items())
                a.check('real_norm',all(v.imag==0 for v in norm.values()))
                price=reduce_field((k*l,cu.conjugate()*cv*formal(u).conjugate()*formal(v))
                                  for u,Xu in H.items() for v,Xv in H.items()
                                  for k,cu in Xu.items() for l,cv in Xv.items())
                a.check('polarization',price==norm)
                if price:
                    a.check('sum_normalization',F(m,(m*j)**3)==F(1,m*m*j**3))
                    if j>1:
                        a.reject('drop_j',F(1,m*m*j**2)==F(m,(m*j)**3))
                for idx in range(4):
                    loss=1-unit(idx)
                    a.check('sine_factor',loss.real*2==(loss*loss.conjugate()).real)


def run_inducedprice2():
    a=Audit()
    rows=[test_modulus(a,q,K) for q in range(22,71) if q%7 for K in (-1,1)]
    cofactor(a)
    for x in range(1,75*75+1):
        factor,rad=split(x)
        a.check('radical_scale',factor*factor*rad==x)
        a.check('radical_basis',all(rad%(p*p) for p in range(2,isqrt(rad)+1)))
        if factor>1:
            a.reject('unit_square',x==rad)
    for B in range(9,44):
        L=60*B
        for m in (L,L+B):
            for n in (0,2*L,2*L+24*B):
                a.check('edge',2*(L+14*B-1)-n>=4*B-2)
                if n==2*L+24*B:
                    a.reject('short_prefix',2*(L+12*B-1)-n>0)
            for u in (2*B,4*B,5*B):
                y=L-u
                a.check('center_length',2*y+2*B<2*m)
                a.check('filter_margin',y>=B)
    return a.receipt(dict(rows=rows,max_j=75,level=17))


EXPECTED = {'inducedprice2': '140cb7138e65def4f8031a6dda01df8c2315c9211666113d0d57ce82ed8cac50'}
MUTATIONS = [('reciprocal sign', 'inducedprice2', 'wave(-pow(7*u,-1,q)', 'wave(pow(7*u,-1,q)'), ('conjugate side', 'inducedprice2', '-1,q),-1,g', '-1,q),1,g'), ('gauss sign', 'inducedprice2', 'gauss*dual%P==m*z(-1)%P', 'gauss*dual%P==m%P'), ('parity', 'inducedprice2', 'if z(-1)!=K%P', 'if z(-1)==K%P'), ('primitive phase', 'inducedprice2', 'eps*chi(m)*z(7)', 'eps*chi(m)*cz(7)'), ('root winding', 'inducedprice2', '*gauss**2*', '*dual**2*'), ('shared factor', 'inducedprice2', '*cz(j//r)*', '*(cz(j//r) or 1)*'), ('cofactor sign', 'inducedprice2', 'c=mu(j//r)', 'c=1'), ('determinant', 'inducedprice2', '*mu(l)*chi(l)*z(l)', '*mu(l)*z(l)'), ('local recurrence', 'inducedprice2', '*coeff(r//l,1)', '*coeff(r,1)'), ('direct height', 'inducedprice2', 'u=r*l', 'u=r'), ('mirror height', 'inducedprice2', 'o=j*j//u', 'o=u'), ('Gauss weight', 'inducedprice2', 'right=sum(m*y', 'right=sum(q*y'), ('probe conjugation', 'inducedprice2', 'x1,y1=evaluate(-1,True)', 'x1,y1=evaluate(1,True)'), ('dual length', 'inducedprice2', 'J//o+1', 'J//o'), ('radical scale', 'inducedprice2', 'u*=p', 'u*=1'), ('net determinant', 'inducedprice2', 'k:chi(j)*x.conjugate()', 'k:x.conjugate()'), ('wrong reflection', 'inducedprice2', 'H.get(j*j//u,{}).items()', 'H.get(u,{}).items()'), ('normalization', 'inducedprice2', 'append((r//d,c))', 'append((r*d,c))'), ('conjugate alpha', 'inducedprice2', 'psi(j//r).conjugate()', 'psi(j//r)'), ('axis involution', 'inducedprice2', 'c*formal(u))', 'c*formal(u).conjugate())'), ('missing pair', 'inducedprice2', 'cu.conjugate()*cv', 'cu*cv'), ('filter sign', 'inducedprice2', 'formal(u).conjugate()*formal(v)', 'formal(u)*formal(v)'), ('cofactor mass', 'inducedprice2', 'F(m,(m*j)**3)==', 'F(m,(m*j)**2)=='), ('sine identity', 'inducedprice2', 'loss.real*2', 'loss.real'), ('zero prime buffer', 'inducedprice2', '2*(L+14*B-1)', '2*(L+12*B-1)'), ('upper edge', 'inducedprice2', '2*y+2*B<2*m', '2*y+4*B<2*m')]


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
