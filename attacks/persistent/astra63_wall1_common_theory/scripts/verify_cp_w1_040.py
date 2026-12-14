"""All marked patterns, inverse lifts, signed quotients and arithmetic content."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd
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


def norm(v):
    return sum(abs(x) for x in v.values())


def put(v,s,c):
    v[s] = v.get(s,0)+c
    if not v[s]:
        del v[s]


def lift(a,b,free,co):
    v = {}
    for u,c in enumerate(co):
        for bits in product((0,1),repeat=len(a)):
            t = free[:u]+tuple(x if e else y for x,y,e in zip(a,b,bits))
            put(v,frozenset(t),c*(-1)**(len(a)-sum(bits)))
    return v


def shift(v,t):
    out = {}
    for s,c in v.items():
        for l in range(len(s)+1):
            for w in combinations(s,l):
                put(out,frozenset(w),c*t**(len(s)-l))
    return out


def collapse(v,a,length):
    out = [0]*(length+1)
    for s,c in v.items():
        if a.issubset(s):
            out[len(s)-len(a)] += c
    return out


def evaluate(v,m,a,x,y,p,q):
    return sum(c*x**(m-len(s|a))*y**len(s-a)*p**len(a-s)*q**len(s&a)
               for s,c in v.items())


def trans(co,t):
    return [sum(comb(u,j)*t**(u-j)*co[u] for u in range(j,len(co)))
            for j in range(len(co))]


rng = Random(14002)
for m in range(2,10):
    for k in range(1,m//2+1):
        length = m-2*k
        v = {}
        for trial in range(7):
            order = rng.sample(range(m),m)
            a,b,f = (tuple(order[:k]),tuple(order[k:2*k]),tuple(order[2*k:]))
            co = [rng.randint(-6,6) for i in range(length+1)]
            u = lift(a,b,f,co)
            check(collapse(u,frozenset(a),length)==co)
            check(norm(u)==2**k*sum(map(abs,co)))
            for s,c in u.items():
                put(v,s,c)
        translated = {j:shift(v,j) for j in (-1,1)}
        for a in map(frozenset,combinations(range(m),k)):
            mu = collapse(v,a,length)
            check(2**k*sum(map(abs,mu)) <= norm(v))
            for j in (-1,1):
                check(collapse(translated[j],a,length)==trans(mu,j))
            for u,c in enumerate(mu):
                for t in range(k+1):
                    for subset in map(frozenset,combinations(a,t)):
                        value = sum(b for s,b in v.items() if len(s)==k+u and s&a==subset)
                        check(value==(-1)**(k-t)*c)
            for x,y,p,q in [(5,27,-2,18),(2,3,-1,1),(3,1,0,1),(7,2,5,3)]:
                value = evaluate(v,m,a,x,y,p,q)
                factor = sum(h*x**(length-i)*y**i for i,h in enumerate(mu))
                check(value==(x*q-y*p)**k*factor)
                check(evaluate(v,m,a,x,y,p+3*x,q+3*y)==value)
                if value and x*q-y*p>1:
                    kill(value==factor)
            check(evaluate(v,m,a,5,27,5,27)==0)


def radical(n):
    a = 1
    p = 2
    while p*p<=n:
        if n%p==0:
            a *= p
            while n%p==0:
                n //= p
        p += 1
    return a*n


for x,y in product(range(1,65), repeat=2):
    if gcd(x,y)!=1:
        continue
    z = x+y
    n = x*y*z
    r = radical(n)
    d = n//r
    p = (-d*pow(y,-1,x))%x if x>1 else 0
    q = (d+y*p)//x
    check(x*q-y*p==d)
    for u,v in [(x,p),(y,q),(z,p+q)]:
        check(gcd(u,v)==u//radical(u))
    check(F(q,y)-F(p,x)==F(z,r))
    check(gcd(x**8,y**8)==1)
    if d>1:
        kill(d==1)
for n in range(5000):
    h = max(4,(4*(n+1)+2)//3)
    m = 2*h
    k = h-4
    check(8*10*(n+1)**2 <= 12*m*m)
    check(3*(k+8)<=4*n+28)
    check(1+3*2**(9*(k+8)) < 2**(12*n+90))
    if k:
        kill(2**k==1)
check(comb(32,5)==2**5*7*29*31)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
