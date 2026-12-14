"""Simultaneous cyclotomic prime choice, trace detection and network constants."""
from itertools import product
from math import comb, gcd
from fractions import Fraction as F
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


def prime(p):
    return p>1 and all(p%i for i in range(2,p))


def primitive(x, n, p):
    return pow(x,n,p)==1 and all(pow(x,m,p)!=1 for m in range(1,n) if n%m==0)


def hensel(x, p, f, df):
    for t in range(1,5):
        check(f(x)%p**t == 0)
        c = (-f(x)//p**t)*pow(df(x),-1,p)%p
        kill(f(x+((c+1)%p)*p**t)%p**(t+1)==0)
        x += c*p**t
    check(f(x)%p**5==0)
    return x


# Prime 7 allows sqrt(2) but no primitive fourth root.
check(any(x*x%7==2 for x in range(7)))
kill(any(primitive(x,4,7) for x in range(1,7)))
rng = Random(411)
for p in range(5,500):
    if not prime(p) or (p-1)%24:
        continue
    roots = [x for x in range(p) if x*x%p==2]
    cyclo = [x for x in range(1,p) if primitive(x,24,p)]
    check(len(roots)==2 and len(cyclo)==8)
    for w in cyclo:
        z = hensel(w,p,lambda x:x**24-1,lambda x:24*x**23)
        a = (z**3+z**21)%(p**5)
        check((a*a-2)%p**5==0)
        for m in (2,3,4,6,8,12,24):
            check(primitive(pow(z,24//m,p),m,p))
        check(a==hensel(a%p,p,lambda x:x*x-2,lambda x:2*x))
        for _ in range(8):
            co = [rng.randrange(-9,10) for i in range(5)]
            b,c = rng.randrange(-5,6),rng.randrange(-5,6)
            vals = [sum(x*t**i for i,x in enumerate(co)) for t in (a,-a)]
            trace = sum((b+c*t)*f for t,f in zip((a,-a),vals))
            rat = sum(2*x*(b if i%2==0 else c)*2**((i+1)//2)
                      for i,x in enumerate(co))
            check((trace-rat)%p**5==0)
            if rat%p:
                check(any(f%p for f in vals))
    for m in range(1,min(p,30)):
        check(sum(all((x-a)%p for a in range(m)) for x in range(p)) == p-m)
    kill(any(all((x-a)%p for a in range(p)) for x in range(p)))

# Powers and sign normalization in the common packet test.
for f in range(1,7):
    signs = list(product((-1,1),repeat=f))
    for _ in range(30):
        v = [rng.randrange(-9,10) for i in range(f)]
        y = [sum(x*a for x,a in zip(v,r)) for r in signs]
        sq = sum(t*t for t in v)
        check(sum(t*t for t in y)==len(y)*sq)
        check(sum(t**4 for t in y)<=3*len(y)*sq**2)
        check(max(map(abs,y))<=f*max(map(abs,v)))
for n in (2,50,10**3,10**5,10**21):
    for S in (64*n+10**10,1000*n+10**20):
        check(4*n**3*S**196 <= S**200)
        check(4*n**3*S**215 <= S**220)
        check(F(S**196,64*n)>=S**195)
        check(F(S**214,64*n)>=S**211)
        check(F(S**196,2) >= 2*S**7)
        for c in (7,11,10**23):
            k = 20*c*S**4
            check(F(c*5,k) <= F(1,4*S**4))
            kill(F(c*5,k-1) <= F(1,4*S**4))
for _ in range(1500):
    ef = [(rng.randint(1,9),rng.randint(1,11)) for _ in range(rng.randint(1,7))]
    d = sum(e*f for e,f in ef)
    rad = F(sum(f for e,f in ef), d)
    diff = F(sum((e-1)*f for e,f in ef),d)
    check(rad+diff == 1)
    if diff:
        kill(rad+diff/2>=1)
check(comb(32,5)==2**5*7*29*31)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
