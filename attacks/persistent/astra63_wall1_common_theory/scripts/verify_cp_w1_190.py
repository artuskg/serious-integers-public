"""Intrinsic polynomial jet cosets and partial mask readout over Witt prime powers."""
from itertools import product
from math import comb, prod
from random import Random

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


def monomials(v, s):
    def enum(n, cap, prefix):
        if n == 0:
            yield tuple(prefix)
            return
        for i in range(min(cap, 1 if n < s else cap)+1):
            yield from enum(n-1, cap-i, prefix+[i])
    return tuple(enum(v+s-1, s-1, []))


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def shift(P, t):
    if not any(t):
        return P.copy()
    out = {}
    for alpha, a in P.items():
        ranges = [range(e+1) if t[i] else [e] for i, e in enumerate(alpha)]
        for beta in product(*ranges):
            f = prod(comb(i, j)*c**(i-j) for i, j, c in zip(alpha, beta, t))
            out[beta] = out.get(beta, 0)+a*f
    return {k: a for k, a in out.items() if a}


def mul(g, h):
    A, t = g
    B, u = h
    C = shift(A, u)
    for k, b in B.items():
        C[k] = C.get(k, 0)+b
        if not C[k]:
            C.pop(k)
    return C, plus(t, u)


def inv(g):
    P, x = g
    return shift({a: -b for a, b in P.items()}, neg(x)), neg(x)



def teich(x, p, s):
    return pow(x % p, p**(s-1), p**s)


def low(x, p, w, s):
    n=0
    for i in range(w):
        n+=p**i*teich((x-n)//p**i,p,s)
    return n%(p**s)


def reduce(g,p,s):
    d=p**s
    return {i:x%d for i,x in g[0].items() if x%d}, tuple(y%d for y in g[1])


def split(g,p,s):
    P,t=g
    x=tuple(teich(i,p,s) for i in t)
    h=plus(t,neg(x))
    Q={i:low(y,p,s-sum(i),s) for i,y in shift(P,neg(h)).items()}
    a=reduce((Q,x),p,s)
    b=reduce(mul(inv(a),g),p,s)
    check(all(x%p==0 for x in b[1]))
    check(all(x%p**(s-sum(i))==0 for i,x in b[0].items()))
    check(reduce(mul(a,b),p,s)==reduce(g,p,s))
    return a,b


def ev(P,t):
    return sum(a*prod(x**e for x,e in zip(t,i)) for i,a in P.items())


def theta(g,t,p,s):
    Q,x=g
    y=tuple(u+teich(z-u,p,s)-z for z,u in zip(x,t))
    check(all(z%p==0 for z in y))
    return ev(Q,y)%(p**s)


rng=Random(190)
n=mut=0
for p,s,v in product((2,3,5,11),(2,3,4,5),(1,2)):
    M=p**s
    r=v+s-1
    z=(0,)*r
    var=(1,)+(0,)*(r-1)
    mon=monomials(v,s)
    for t in range(-2*M if M<100 else -200,min(2*M,201)):
        for w in range(s+1):
            y=low(t,p,w,s)
            check(y%p**w==t%p**w)
            check(low(y,p,w,s)==y)
            check(low(t+p**w,p,w,s)==y)
    g=({var:1,z:p},(p,)+z[1:])
    a,_=split(g,p,s)
    b,_=split(({var:1},z),p,s)
    check(a==b)
    kill(theta(a,z,p,s)==p)
    check(theta(a,g[1],p,s)==p)
    for trial in range(24):
        def generate():
            return {i:rng.randrange(M) for i in mon}, tuple(rng.randrange(M) for _ in z)
        g=generate()
        delta,h=split(generate(),p,s)
        atom=split(g,p,s)[0]
        check(split(atom,p,s)[0]==atom)
        check(split(mul(g,h),p,s)[0]==atom)
        a=split(mul(g,delta),p,s)[0]
        expected=(ev(g[0],delta[1])+delta[0].get(z,0))%M
        check(theta(a,g[1],p,s)==expected)
        check(theta(atom,g[1],p,s)==g[0][z])
        q=split(mul(mul(g,delta),h),p,s)[0]
        check(a==q)
        if a[0].get(z,0)!=expected:
            kill(a[0].get(z,0)==expected)
            mut+=1
        n+=1
check(2*mut>n)
print("trials and omitted translation failures",n,mut)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
