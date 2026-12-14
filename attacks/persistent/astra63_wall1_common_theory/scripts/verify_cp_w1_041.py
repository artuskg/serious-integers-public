"""Simultaneous marked projection, rational lift, integral obstruction and budget."""
from itertools import combinations, product
from math import comb, gcd, lcm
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


def put(v,s,c):
    v[s] = v.get(s,0)+c
    if v[s]==0:
        del v[s]


def norm(v):
    return sum(abs(c) for c in v.values())


def scale(v,t):
    return {a:t*c for a,c in v.items() if c*t}


def moment(v,k):
    out = {}
    for s,c in v.items():
        for a in combinations(s,k):
            put(out,frozenset(a),c)
    return out


def up(v,m,u):
    out = {}
    for s,c in v.items():
        for b in combinations(set(range(m))-s,u):
            put(out,s|frozenset(b),c)
    return out


def flip(v,m):
    return {frozenset(range(m))-s:c for s,c in v.items()}


def dets(order,k,u):
    out = {}
    for bits in product((0,1),repeat=k):
        t = tuple(order[2*i+b] for i,b in enumerate(bits))+tuple(order[2*k:2*k+u])
        put(out,frozenset(t),(-1)**sum(bits))
    return out


def den(length):
    return lcm(*range(1,length+2))//(length+1)


rng = Random(240119)
for m in range(11):
    for k in range(m//2+1):
        length = m-2*k
        t = length//2
        g = {}
        for trial in range(7):
            order = rng.sample(range(m),m)
            w = rng.randint(-5,5)
            for s,c in dets(order,k,0).items():
                put(g,s,c*w)
        for j in range(k):
            check(not moment(g,j))
        a = comb(k+t,t)
        b0,b1 = comb(k+length,t),comb(length,t)
        if length%2==0:
            check(a*b0==b1*comb(k+length,length))
        d = 1
        for u in range(length+1):
            h = comb(length,u)
            f = up(g,m,u)
            check(moment(f,k)==scale(g,h))
            check(flip(f,m)==scale(up(g,m,length-u),(-1)**k))
            check(norm(f)*b1<=b0*h*norm(g))
            check(norm(moment(f,k))<=a*norm(f))
            v = {}
            for trial in range(4):
                order = rng.sample(range(m),m)
                w = rng.randint(1,5)
                y = dets(order,k,u)
                check(moment(y,k)==dets(order,k,0))
                for s,c in y.items():
                    put(v,s,w*c)
            check(norm(moment(v,k))<=a*norm(v))
            check(moment(flip(v,m),k)==scale(moment(v,k),(-1)**k))
            for j in range(k):
                check(not moment(v,j))
            unit = up(dets(list(range(m)),k,0),m,u)
            check(gcd(*unit.values())==1)
            check(norm(unit)==h*2**k)
            d = lcm(d,h)
            if h>1:
                kill(all(c%h==0 for c in unit.values()))
            for i in range(u+1):
                check(moment(f,k+i)==scale(up(g,m,i),comb(length-i,u-i)))
        check(d==den(length))
        if k:
            miss = 0
            for word in combinations(range(m),k):
                balance = 0
                for i in range(m):
                    balance += 1 if i in word else -1
                    if balance>0:
                        miss += 1
                        break
            check(miss==comb(m,k-1))

primes = [p for p in range(2,262) if all(p%q for q in range(2,p))]
for length in range(257):
    row = [comb(length,u) for u in range(length+1)]
    d = den(length)
    check(lcm(*row)==d)
    for p in primes:
        q,s = 1,1
        while q*p<=length+1:
            q *= p
        while (length+1)%(s*p)==0:
            s *= p
        check(d%(q//s)==0 and d%(p*q//s)!=0)
        check(row[q-1]%(q//s)==0 and row[q-1]%(p*q//s)!=0)
        if q>s:
            kill(d//p%row[q-1]==0)
        check((d%p==0)==any(x%p==0 for x in row))
for p in primes[:6]:
    for i in (1,2):
        length = p**i
        kill(den(length)%p!=0)
        check(all(comb(length,j)%p==0 for j in range(1,length)))


def price(n,length):
    k = n*length//2
    return (2**length*comb(k+length,length)*den(length))**3


for n in range(2001):
    b = (n+1).bit_length()
    length = 2*max(1,(n+1)//(6*b))
    m = (n+1)*length
    check(price(n,2)<=2**(4*n+28))
    check(price(n,length)<=2**(4*n+28))
    check(length*(length+2)*(n+1)**2<=12*m*m)
    check(n==0 or length<=n+1)
    if n<=200:
        k = n*length//2
        rank = (length+1)*(comb(m,k)-(comb(m,k-1) if k else 0))
        check(2*(m+1)*(k+length+1)*rank >= (length+1)**2*2**m)
for n in range(1,101):
    options = [l for l in range(2,n+2,2) if price(n,l)<=2**(4*n+28)]
    length = max(options)
    k = n*length//2
    m = (n+1)*length
    rank = (length+1)*(comb(m,k)-comb(m,k-1))
    check(2*(m+1)*(k+length+1)*rank >= (length+1)**2*2**m)
    check(1+3*price(n,length)**3 < 2**(12*n+90))
    if n==73:
        check((length,m,k,den(length),price(n,length).bit_length())==(12,888,438,27720,311))
        check(rank*100>2**(m-1))
        kill(price(n,14)<=2**320)
check(comb(32,5)==2**5*7*29*31)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
