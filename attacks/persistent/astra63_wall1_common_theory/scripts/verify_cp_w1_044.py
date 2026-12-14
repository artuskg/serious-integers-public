"""Stacked divided defect on order inclusions. Interpolation and nilpotent inverses."""
from itertools import product
from math import comb, factorial, prod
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


def add(f,g,p):
    return [(x+y)%p for x,y in zip(f,g)]


def mul(f,g,p):
    d = len(f)
    return [sum(f[j]*g[i-j] for j in range(i+1))%p for i in range(d)]


def compose(f,g,p):
    v = [0]*len(g)
    for x in reversed(f):
        v = mul(v,g,p)
        v[0] = (v[0]+x)%p
    return v


def xp(d):
    return [int(i==1) for i in range(d)]


def stack(d,p):
    c = [0]+[-(comb(p,i)//p)%p if i<p else 0 for i in range(1,d)]
    return add(c,[-c[i//p] if i%p==0 else 0 for i in range(d)],p)


def inverse(f,p):
    d = len(f)
    q = [0]*d
    for j in range(1,d):
        q[j] = (compose(f,q,p)[j]-int(j==1))%p
    return q


def poly(f,z,mod):
    w = 0
    for a in reversed(f):
        w = (w*z+a)%mod
    return w


def xi(z,p,mod):
    h = (pow(z,p,mod*p)+1-pow(z+1,p,mod*p))%(mod*p)
    check(h%p==0)
    h //= p
    return (h-pow(h,p,mod))%mod


def belongs(vals,p,factor=1):
    # Newton expansion at 0,p,2p,..., using monic falling products of T-ip.
    row = list(vals)
    for i in range(len(vals)):
        if row[0]%(factor*p**i*factorial(i)):
            return False
        row = [x-y for x,y in zip(row[1:],row)]
    return True


rng = Random(11211)
for d in range(1,15):
    for p in (2,3,5,7,11,13,17,19,23,29,41,53):
        f = stack(d,p)
        g = inverse(f,p)
        check(compose(f,g,p)==xp(d))
        check(compose(g,f,p)==xp(d))
        if p>=d:
            scalar = prod(q for q in range(2,d) if all(q%h for h in range(2,q)))
            check(all(scalar**j%factorial(j)==0 for j in range(1,d)))
            qpoly = [0]+[(-scalar)**j//factorial(j) for j in range(1,d)]
            check(compose(f,qpoly,p)==[scalar*z%p for z in xp(d)])
            for q in range(2,d):
                if scalar%q==0 and all(q%h for h in range(2,q)):
                    kill((scalar//q)**q%factorial(q)==0)
            check(g==[0]+[(-1)**j*pow(factorial(j),-1,p)%p for j in range(1,d)])
            if d>=2:
                kill(g[-1]==0)
        if d>=2:
            wrong = g[:]
            wrong[d-1] = (wrong[d-1]+1)%p
            kill(compose(f,wrong,p)==xp(d))
        if p**(d-1)<=5000:
            data = {(0,)+v for v in product(range(p),repeat=d-1)}
            check({tuple(compose(f,x,p)) for x in data}==data)
        mod = p**d*factorial(d-1)
        for trial in range(10):
            a = [p*rng.randrange(-6,7)]+[rng.randrange(-4,5) for j in range(d-1)]
            if trial==0:
                a = xp(d)
            x = [poly(a,p*j,mod) for j in range(d)]
            check(belongs(x,p))
            check(all(z%p==0 for z in x))
            w = [poly(g,z,mod) for z in x]
            h = [xi(z,p,mod) for z in w]
            check(all(z%p==0 for z in h))
            check(belongs([r-s for r,s in zip(h,x)],p,p))
            if trial==0 and d>=2:
                kill(belongs(x,p,p))
                mutated = [xi(poly(wrong,z,mod),p,mod) for z in x]
                kill(belongs([r-s for r,s in zip(mutated,x)],p,p))
            if trial==0 and d>=3 and p>=d:
                truncated = [xi(poly(g[:-1],z,mod),p,mod) for z in x]
                kill(belongs([r-s for r,s in zip(truncated,x)],p,p))

t = (0,2,4)
check(belongs(t,2))
kill(belongs((0,2,8),2))
plain = [xi(z,2,64) for z in t]
kill(belongs([r-s for r,s in zip(plain,t)],2,2))
check(inverse(stack(3,2),2)==[0,1,1])
for p in (2,3,5,7,11,13):
    for h in range(1,5):
        check(all(comb(p,j)%p==0 for j in range(1,p)))
        check((p**h)%p==0)
check(comb(32,5)==2**5*7*29*31)
kill(comb(32,5)%3==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
