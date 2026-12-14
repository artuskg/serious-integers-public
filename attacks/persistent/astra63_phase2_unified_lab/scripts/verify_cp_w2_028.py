#!/usr/bin/env python3
"""CP-W2-028. Exact arithmetic, independent of other files. Python standard library."""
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


"""Two independent evaluations of both waves and of the signed Fourier label."""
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


def row(a,m,j,E,sign):
    q=m*j
    nphi=sum(gcd(m,x)==1 for x in range(m))
    H=lcm(q,nphi,12)
    P,w=field(H)
    def rt(n,x):
        return pow(w,(H//n*x)%H,P)
    if m==1:
        V={0:1}
    elif m%8==0:
        V={(-1)**s*pow(5,k,m)%m:rt(m//4,k)*(-1)**(s*sign)%P
           for k in range(m//4) for s in [0,1]}
    else:
        root=3 if m==4 else 2
        V={pow(root,k,m):rt(nphi,k*E) for k in range(nphi)}
    U=[x for x in range(q) if gcd(x,q)==1]
    a.check('all units',len(V)==nphi)
    a.check('multiplicative',all(V[x*y%m]==V[x]*V[y]%P for x in V for y in V))
    a.check('primitive',all(any(x%d==1%d and V[x]!=1 for x in V)
                            for d in divisors(m) if d<m))
    def z(k):
        return V.get(k%m,0)
    def cz(k):
        return pow(z(k),P-2,P)
    T=sum(z(x)*rt(m,x) for x in V)%P
    S=sum(cz(x)*rt(m,x) for x in V)%P
    a.check('Gauss',T*S%P==m*z(-1)%P)
    det={pow(3,k,7):rt(3,k) for k in range(6)}
    def chi(x):
        return det.get(x%7,0)
    @lru_cache(None)
    def label(n,e):
        if n==1:
            return 1
        p=next(d for d in divisors(n) if d>1)
        alpha=rt(4,(p+1)*e)
        beta=pow(chi(p),e,P)*pow(alpha,-1,P)%P if p!=7 else 0
        return ((alpha+beta)*label(n//p,e)-
                (alpha*beta*label(n//(p*p),e) if n%(p*p)==0 else 0))%P
    lifts={u:(-pow(7*u,-1,q))%q for u in U}
    phase=chi(m)*z(7)*T*T*pow(m,-1,P)%P
    terms=[]
    for r in divisors(j):
        for l in divisors(r):
            h=mu(j//r)*cz(j//r)*mu(l)*chi(l)*z(l)*label(r//l,1)%P
            terms.append((r*l,h*r,j*j//(r*l),h*(j//l)))
    result=[]
    for n in sorted(set(range(1,21))|{j*j,2*j*j,3*j,5*j,7*j}):
        for sig in (1,-1):
            f=sum(cz(u)*rt(q,sig*n*u) for u in U)*label(n,1)%P
            b=sum(cz(u)*rt(q,sig*n*v) for u,v in lifts.items())*chi(q)*label(n,-1)%P
            F0=sum(h*label(n//d,1)*z(n//d) for d,h,_,_ in terms if n%d==0)
            B0=sum(h*label(n//d,-1)*cz(n//d) for _,_,d,h in terms if n%d==0)
            a.check('first wave',f==S*z(sig)*F0%P)
            a.check('reversed wave',b==S*z(sig)*phase*B0%P)
            if b and z(-1)!=1 and sig<0:
                a.reject('lose parity',b==S*phase*B0%P)
            result.append((n,sig,f,b))
    for R,D in ((1,1),(7,11),(11,49)):
        for k in [*range(1,14),-j,2*j,-1,-7]:
            raw=sum(z(R*u)*rt(q,-k*D*u) for u in U)
            inner=sum(d*mu(j//d)*z(j//d)*cz(k//d) for d in divisors(j) if k%d==0)
            v=m*z(R)*cz(D)*inner%P
            a.check('label with Gauss product',raw*S%P==v)
            if v and z(-1)!=1:
                a.reject('keep minus after pairing',v*z(-1)%P==v)
    return m,j,E,sign,P,result


def run_gaussbridge():
    a=Audit()
    rows=[]
    for m in (1,3,4,5,8,9,13,16,25,27,32):
        choices=[(1,0)]
        if m%8==0:
            choices.append((1,1))
        elif m>=5:
            choices.append((2,0))
        for E,sign in choices:
            for j in (1,2,3,4,5,6,8,9,10,12,15,16,18):
                rows.append(row(a,m,j,E,sign))
    return a.receipt(dict(rows=rows))


EXPECTED = {'gaussbridge': '2673cec68d000ff6edb7ba604b7327c9894824106f719a2f52db3c5b8ea5d195'}
MUTATIONS = [('real character only', 'gaussbridge', 'rt(nphi,k*E)', 'rt(nphi,2*k*E)'), ('wrong involution', 'gaussbridge', 'cz(x)*rt(m,x)', 'z(x)*rt(m,x)'), ('parity in Gauss product', 'gaussbridge', 'm*z(-1)%P', 'm%P'), ('lift sign', 'gaussbridge', '(-pow(7*u,-1,q))', '(pow(7*u,-1,q))'), ('determinant dropped', 'gaussbridge', 'phase=chi(m)*z(7)', 'phase=z(7)'), ('conjugate root', 'gaussbridge', 'z(7)*T*T', 'cz(7)*T*T'), ('repeated support', 'gaussbridge', 'cz(j//r)*mu(l)', '(cz(j//r) or 1)*mu(l)'), ('Möbius term', 'gaussbridge', 'mu(j//r)*cz(j//r)', 'cz(j//r)'), ('local twist', 'gaussbridge', 'chi(l)*z(l)', 'chi(l)*cz(l)'), ('switch h', 'gaussbridge', 'label(r//l,1)', 'label(r//l,-1)'), ('argument dilation', 'gaussbridge', 'terms.append((r*l,h*r', 'terms.append((r,h*r'), ('reverse scale', 'gaussbridge', 'j*j//(r*l),h*(j//l)', 'r*l,h*(j//l)'), ('height factor', 'gaussbridge', 'h*(j//l)', 'h*(j//r)'), ('label parity', 'gaussbridge', 'cz(k//d)', 'cz(-k//d)'), ('wrong cofactor', 'gaussbridge', 'd*mu(j//d)*z(j//d)', 'd*mu(j//d)*cz(j//d)'), ('mask sign', 'gaussbridge', 'm*z(R)*cz(D)*inner', 'm*z(R)*z(D)*inner'), ('drop edge factor', 'gaussbridge', 'k*D*u', 'k*u'), ('dual Euler', 'gaussbridge', 'chi(q)*label(n,-1)', 'chi(q)*label(n,1)')]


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
