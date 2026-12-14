"""Abscissa density, adapted radii and the smoothed lower bound."""
from math import log, sqrt, pi, exp
from cmath import exp as cexp, sqrt as csqrt
from random import Random
from sympy import symbols, cancel, expand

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


def lift(x, y, lam):
    return (x*x-lam*y*y)**2, 4*x*y*(x-y)*(x-lam*y)


def green(x, y, lam):
    value = 0.
    w = 1.
    for _ in range(32):
        norm = max(abs(x),abs(y))
        value += w*log(norm)
        x, y = lift(x/norm,y/norm,lam)
        w /= 4
    return value


def points(z, r, n, rev):
    for i in range(n):
        w = z+r*cexp(2j*pi*i/n)
        yield (1,w) if rev else (w,1)


def ell(lam, r, J, z, rev, M):
    R = 256*(lam*(1-lam))**4
    h = 1 if rev else max(r,abs(z))
    s = h/(2048*M)
    x,y = (1,z) if rev else (z,1)
    f,g = lift(x,y,lam)
    check(max(abs(f),abs(g)) <= 16*h*h*(1+1e-12))
    g0 = green(x,y,lam)
    check(2*g0 <= log(h)+2*log(16)/3+1e-10)
    avg = 0.
    for X,Y in points(z,s,64,rev):
        avg += green(X,Y,lam)/64
        w = Y if rev else X
        dist = sorted((abs(w),abs(1-w),abs(1-lam*w) if rev else abs(w-lam)))
        check(dist[1] >= h/4-1e-13 and dist[2] >= .5-1e-13)
        if rev and r < .25:
            check(abs(1-lam*w) > .5)
    check(-1e-9 <= avg-g0 <= 1/M+1e-9)
    check(2*avg-log(s)-log(abs(R))/12+2*(M-1)/M <= log(M)+14+J/6)


def check_sample(xs, lam, J):
    n = len(xs)
    greens = [green(x,y,lam) for x,y in xs]
    subtract = log(abs(256*(lam*(1-lam))**4))/12
    total = 0
    for i,(x,y) in enumerate(xs):
        for j,(X,Y) in enumerate(xs[:i]):
            total += greens[i]+greens[j]-log(abs(x*Y-y*X))-subtract
    check(2*total/n >= -(log(n)+14+J/6))
    return 2*total/n


x, z, a = symbols("x z a")
f = x*(x-1)*(x-a)
F = (x*x-a)**2
G = 4*f
phi = F/G
check(cancel(f.subs(x,phi)-phi.diff(x)**2*f/4) == 0)
kill(cancel(f.subs(x,phi)-phi.diff(x)**2*f/2) == 0)
check(expand(F-z*G).coeff(x,4) == 1)
kill(expand(G-z*F).coeff(x,4) == 1)
check(cancel(f.subs(x,1/x)*x**3-(1-x)*(1-a*x)) == 0)
rng = Random(110)
tested = samples = 0
for k in (0,.25,1,2,3,5,8,16,30,50,90,140,200):
    r = 2**(-k)
    for _ in range(6):
        c = rng.uniform(r/2,min(1,1/(2*r)))
        lam = r*(c+1j*sqrt(1-c*c))
        J = log(max(1,abs(256*(1-lam+lam**2)**3/(lam*(1-lam))**2)))
        check(-log(r) <= 2+J/2)
        for rev in (False,True):
            for z in (0,1,lam,csqrt(lam),.125+.49j,lam*(1-1e-7)):
                ell(lam,r,J,z,rev,rng.choice((2,3,5,51,1009)))
                tested += 1
        for M in (2,3,5,8,15,33,57):
            xs = [(0,1),(1,0)]
            xs += [(exp(-rng.random()*k*log(2))*cexp(2j*pi*rng.random()),1)
                   for _ in range(M-2)]
            value = check_sample(xs,lam,J)
            samples += 1
            if M == 2:
                check(abs(value-(log(r)/2-log(abs(256*(lam*(1-lam))**4))/12)) < 1e-10)
                if k == 200:
                    kill(value >= -(log(M)+14))
print("smoothed centers",tested,"distinct samples",samples)
check(8*4*3*2*8 <= 2048)
check((11+8/3)*log(2)+2+2/3 < 14)
kill(8*4*3*2*8 <= 1024)
kill(max(abs(v) for v in lift(1,0,2**(-30))) <= 16*(2**(-30))**2)

print(f"PASS {checks} symbolic or numerical checks, {kills} adversarial mutations killed")
