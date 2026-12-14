"""Quadratic-field inertia assignment, signed heights and stacked local drops."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod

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


def rat(a):
    return F(a),F(0)


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def mul(x,y):
    a,b = x
    c,d = y
    return a*c+b*d,a*d+b*c+b*d


def bar(x):
    return x[0]+x[1],-x[1]


def norm(x):
    return mul(x,bar(x))[0]


def power(x,r):
    if r<0:
        return power(mul(bar(x),rat(1/norm(x))),-r)
    z = rat(1)
    for i in range(r):
        z = mul(z,x)
    return z


def poly(co,x):
    v = rat(0)
    for c in co[::-1]:
        v = add(mul(v,x),rat(c))
    return v


def positive(x):
    # Sign of twice x in the first embedding, a+b sqrt(5).
    a,b = 2*x[0]+x[1],x[1]
    if b==0:
        return a>0
    if b>0:
        return a>=0 or a*a<5*b*b
    return a>0 and a*a>5*b*b


def le(x,y):
    return not positive(add(x,mul(rat(-1),y)))


def cap(x):
    x = x if positive(x) else mul(rat(-1),x)
    return x if positive(add(x,rat(-1))) else rat(1)


def vq(a,p):
    if a==0:
        return 10**6
    n = 0
    while a%p==0:
        n += 1
        a //= p
    return n


def places(p):
    roots = [r for r in range(p) if (r*r-r-1)%p==0]
    return [(p,r,1) for r in roots] if roots else [(p,None,2)]


def val(x,v):
    p,r,f = v
    d = x[0].denominator*x[1].denominator
    a,b = int(x[0]*d),int(x[1]*d)
    if not (a or b):
        return 10**6
    if f==2:
        return min(vq(a,p),vq(b,p))-vq(d,p)
    k = vq(a*a+a*b-b*b,p)
    z = p
    for h in range(k):
        r += z*((-(r*r-r-1)//z)*pow(2*r-1,-1,p)%p)
        z *= p
    return vq(a+b*r,p)-vq(d,p)


def gen(v):
    p,r,f = v
    if f==2:
        return rat(p)
    for b in range(p+1):
        for a in range(-2*p,2*p+1):
            if (a+b*r)%p==0 and abs(a*a+a*b-b*b)==p:
                return F(a),F(b)
    raise AssertionError(v)


def chi(n):
    return (0,1,-1,-1,1)[n%5]


def curve(lam):
    num = add((F(3),F(5)),mul((F(-8),F(5)),lam))
    t = mul(num,power(add(rat(1),mul(rat(-1),lam)),-1))
    c = poly([1,12,14,-12,1],t)
    delta = mul(power(t,5),poly([-1,-11,1],t))
    return t,mul(power(c,3),power(delta,-1))


def minimum(vs,ws):
    candidates = []
    for signs in product((-1,1),repeat=len(vs)):
        a = prod(v[0]**(w*v[2]) for v,w,s in zip(vs,ws,signs) if s>0)
        b = prod(v[0]**(w*v[2]) for v,w,s in zip(vs,ws,signs) if s<0)
        candidates.append((max(a,b),a,b,signs))
    return min(candidates)


phi = (F(0),F(1))
primes = [p for p in range(2,62) if p!=5 and all(p%q for q in range(2,p))]
vectors = [v for p in primes for v in places(p)]
gs = {v:gen(v) for v in vectors}
for v in vectors:
    p,r,f = v
    x = gs[v]
    check(val(x,v)==1 and abs(norm(x))==p**f)
    check(all(val(x,w)==int(w==v) for w in vectors))
    if p<=13:
        for h in (1,2,3):
            y = power(x,h)
            c = mul(add(add(power(y,p),rat(1)),mul(rat(-1),power(add(y,rat(1)),p))),rat(F(1,p)))
            fr = bar(c) if f==2 else c
            z = mul(add(fr,mul(rat(-1),power(c,p))),rat(F(1,p)))
            check(all(a.denominator==1 for a in z))
            check(val(z,v)==h-1)
            kill(val(z,v)==h)
            if h>1:
                kill(val(z,v)==0)

for p in primes:
    vs = places(p)
    for w in (1,2):
        k,a,b,s = minimum(vs,[w]*len(vs))
        check(k==(p**w if len(vs)==2 else p**(2*w)))
        if len(vs)==2:
            kill(k==p**(2*w))

for ws in product((0,1,2),repeat=5):
    qs = (2,3,7,11,19)
    items = [(v,w) for p,w in zip(qs,ws) if w for v in places(p)]
    if not items:
        continue
    places_list,weights = zip(*items)
    k,a,b,signs = minimum(places_list,weights)
    lam = rat(1)
    for (v,w),s in zip(items,signs):
        lam = mul(lam,power(gs[v],s*w))
    while positive(add(power(lam,2),mul(rat(-abs(norm(lam))),phi))):
        lam = mul(lam,power(phi,-1))
    while positive(add(power(bar(lam),2),mul(rat(-abs(norm(lam))),phi))):
        lam = mul(lam,phi)
    check(abs(norm(lam))==F(a,b))
    h2 = mul(rat(b),mul(cap(lam),cap(bar(lam))))
    check(le(rat(k),h2) and le(power(h2,2),mul(rat(k*k),phi)))
    check(all(val(lam,v)==s*w for (v,w),s in zip(items,signs)))
    t,j = curve(lam)
    for v in vectors:
        order = max(0,-val(j,v))
        expect = chi(ws[qs.index(v[0])]) if v[0] in qs else 0
        check(chi(order)==expect)
        check(chi(order)==chi(val(lam,v)))
        if expect:
            kill(chi(order)==-expect)
            kill(chi(2*order)==expect)
for lam in [rat(-1),rat(2),rat(11),rat(F(3,49)),rat(F(4,3)),rat(2667508260629682276)]:
    t,j = curve(lam)
    for v in vectors:
        check(chi(max(0,-val(j,v)))==chi(val(lam,v)))
check(comb(32,5)==2**5*7*29*31)
kill(comb(32,5)%3==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
