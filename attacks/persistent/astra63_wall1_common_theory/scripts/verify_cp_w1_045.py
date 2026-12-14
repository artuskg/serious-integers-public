"""Local ring generation, exact conductors and one-vector collision updates."""
from itertools import combinations, product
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


def factors(a):
    d = {}
    p = 2
    while p*p<=a:
        while a%p==0:
            d[p] = d.get(p,0)+1
            a //= p
        p += 1
    if a>1:
        d[a] = 1
    return d


def depth(a,p):
    if a==0:
        raise ValueError
    h = 0
    while a%p==0:
        h += 1
        a //= p
    return h


def rho(a,h):
    return prod(p**max(0,e-h) for p,e in factors(abs(a)).items())


def defect(v,p,mod):
    # Use one extra p for each exact division.
    q = mod*p*p
    z = (pow(v,p,q)-v)%q
    h = (pow(z,p,q)+1-pow(z+1,p,q))%q
    check(h%p==0)
    c = h//p
    r = (c-pow(c,p,mod*p))%(mod*p)
    check(r%p==0)
    return r//p


def next_label(v,m):
    w = 0
    for p,e in factors(m).items():
        q = p**e
        a = m//q
        w += defect(v,p,q)*a*pow(a,-1,q)
    return (w+m//2)%m-m//2


def row_basis(rows,p,e):
    # Span over Z/(p^e). Each pivot has least valuation in its column.
    d = len(rows[0])
    q = p**e
    rest = [[z%q for z in x] for x in rows]
    pivots = []
    for j in range(d):
        candidates = [(depth(x[j],p),i) for i,x in enumerate(rest) if x[j]]
        if not candidates:
            continue
        h,i = min(candidates)
        t = rest.pop(i)
        b = p**h
        inv = pow(t[j]//b,-1,q)
        t = [a*inv%q for a in t]
        temp = []
        for x in rest:
            l = x[j]//b
            y = [(a-l*z)%q for a,z in zip(x,t)]
            if any(y):
                temp.append(y)
        # A nonunit pivot may also produce a later vector with zero leading term.
        y = [(q//b)*z%q for z in t]
        if any(y):
            temp.append(y)
        rest = temp
        pivots.append((j,b,t))
    return pivots


def contains(v,pivots,q):
    v = [a%q for a in v]
    for j,b,t in pivots:
        if v[j]%b:
            return False
        l = v[j]//b
        v = [(a-l*z)%q for a,z in zip(v,t)]
    return not any(v)


def generate(rows,w,p,e):
    d = len(w)
    q = p**e
    vs = [[a*pow(b,h,q)%q for a,b in zip(x,w)] for x in rows for h in range(d)]
    pivots = row_basis(vs,p,e)
    return [t for j,b,t in pivots],pivots


def valuation_index(pivots,d,p,e):
    return d*e-sum(e-depth(b,p) for j,b,t in pivots)


def inspect(t):
    d = len(t)
    pairs = [(i,j,abs(t[i]-t[j])) for i,j in combinations(range(d),2)]
    vand = prod(a for i,j,a in pairs)
    support = factors(vand)
    old = {p:[[1]*d] for p in support}
    v = list(t)
    maxdepth = max([0]+[depth(a,p) for i,j,a in pairs for p in support])
    for h in range(maxdepth+1):
        cs = [prod(rho(x-y,h) for j,y in enumerate(t) if j!=i) for i,x in enumerate(t)]
        check(prod(cs)==prod(rho(a,h) for i,j,a in pairs)**2)
        for p,e0 in support.items():
            e = e0+1
            q = p**e
            old[p],pivots = generate(old[p],v,p,e)
            val = sum(max(depth(a,p)-h,0) for i,j,a in pairs)
            check(valuation_index(pivots,d,p,e)==val)
            for i,m in enumerate(cs):
                f = [m*int(i==j) for j in range(d)]
                check(contains(f,pivots,q))
                if m%p==0:
                    kill(contains([x//p for x in f],pivots,q))
            for i,j,a in pairs:
                r = depth(a,p)
                if r>=h:
                    check((v[i]-v[j])%p**(r-h)==0)
                    kill((v[i]-v[j])%p**(r-h+1)==0)
        if h<maxdepth:
            w = [next_label(x,m) for x,m in zip(v,cs)]
            check(all(2*abs(x)<=m for x,m in zip(w,cs)))
            for i,j,a in pairs:
                for p,r in factors(a).items():
                    if r>h:
                        kill((v[i]-v[j])%p**(r-h+1)==0)
                        check(w[i]!=w[j] and depth(w[i]-w[j],p)==r-h-1)
            v = w
    check(all(m==1 for m in cs))


for p in (2,3,5,7):
    for x in range(-4,6):
        a = x**p-x
        c = (a**p+1-(a+1)**p)//p
        check((c-c**p)//p%p**6==defect(x,p,p**6))
for d in range(2,6):
    for t in combinations(range(8),d):
        inspect(t)
rng = Random(884)
for d in range(2,7):
    for j in range(12):
        inspect(rng.sample(range(-35,40),d))
for t in [(0,2,4),(0,4,8),(0,2,4,16,64),(0,81,162,324),(0,32,27),(0,12,7,43)]:
    inspect(t)
for a,b in [(5,27),(1,8),(3,5),(1,15)]:
    n = a*b*(a+b)
    check(n//rho(n,1)==prod(factors(n)))
check(prod(rho(x,1) for x in [2,4,2])==2)
kill(2*4*2//2==2**2)
check(comb(32,5)==2**5*7*29*31)
kill(comb(32,5)%3==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
