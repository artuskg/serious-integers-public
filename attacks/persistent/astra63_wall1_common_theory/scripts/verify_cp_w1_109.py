"""Weighted pole grid, global constants and symmetric addition for CP-W1-109."""
from fractions import Fraction as F
from math import ceil, log
from random import Random
from sympy import symbols, expand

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


x, u, a, b = symbols("x u a b")
D = (x-u)**2
S = 2*((x*u+a)*(x+u)+2*b)
P = (x*u-a)**2-4*b*(x+u)
f = x**3+a*x+b
g = u**3+a*u+b
check(expand(S-2*(f+g-D*(x+u))) == 0)
check(expand(S**2-16*f*g-4*D*P) == 0)
check(expand(S.subs(u,x)-4*f) == 0)
check(expand(P.subs(u,x)+8*x*f-(3*x**2+a)**2) == 0)
kill(expand(S**2-16*f*g-4*D*(P+1)) == 0)

# A conjugate closest pair has midpoint in the base and gap order e-v(2).
# Test the clipping with possible cancellations at the midpoint tie.
def clip(t, e, h):
    return min(e-2*h, max(F(0), t-h))


grids = 0
for p in (2,3,5,11,29):
    h = F(2 if p == 2 else 0)
    for r in (1,2,3,5,7,32):
        for m in range(1,47):
            e = 2*h+F(m,2*r)
            gap = e-h/2
            for i in range(-2, m+6):
                t = F(i,r)+h
                for lift in ((0, F(1,2*r), 4) if t == gap else (0,)):
                    actual = min(t,gap)+lift
                    check(clip(actual,e,h) == clip(t,e,h))
                    u = clip(actual,e,h)
                    check((u*r).denominator == 1 or u == e-2*h)
                    # For odd m the endpoint itself is a half-grid!
                    if (u*r).denominator != 1:
                        grids += 1
print("fractional endpoints", grids)


check(grids > 0)
# y^2=(x^2-5)(x-1), ord_5(root gap)=1/2. x=0 realizes the endpoint.
gap = F(1,2)
u = clip(gap,gap,0)
theta = u/(2*gap)
check(theta == F(1,2))
kill((theta*1).denominator == 1)
kill(2*(theta**2-theta+F(1,6)) >= 0)

# Check mixed real and complex weights and finite pole profiles.
rng = Random(109)
profiles = 0
for d in [1,2,3,4,7,13,43,101,503,2003]:
    for run in range(400):
        r2 = rng.randrange(d//2+1)
        arch = [(1+10**rng.uniform(-6,20))*e/d
                for e in ([2]*r2+[1]*(d-2*r2))]
        finite = []
        for i in range(rng.randrange(25)):
            m = rng.choice((1,2,3,5,10**rng.randrange(1,24)))
            w = m*rng.randrange(1,d+1)*log(rng.choice((2,3,5,7,11,101)))/d
            finite.append((w,m))
        A, star = sum(arch), max(arch)
        B = sum(w for w,m in finite)
        W = sum(w/m**2 for w,m in finite)
        Y, m0 = max(finite,default=(0,1))
        Z = star+W+Y
        tau = max(1,A/Z)
        t = log(2*tau)+B/Z/tau
        U = tau*t
        k = ceil(log(2**26*U,4))
        M = 4**k
        check(1 <= tau <= d*(1+1e-12))
        check(k <= 24*t and k >= 1)
        check(2**25*U <= M-1 and M <= 2**28*U)
        check((48*A*k+B/6)/(M-1) < Z/2048)
        check(star/1024+Y/32+(W-Y/m0**2)/24 >= Z/1024*(1-1e-12))
        check(M*2**35*48 < 2**69*U)
        check(ceil(2**69*U) <= 2**70*U)
        profiles += 1
print("archimedean and finite profiles", profiles)
check(F(48,2**18)+F(1,6*2**10) < F(1,2048))
kill(F(48,2**16)+F(1,6*2**10) < F(1,2048))
kill(48*2**35 <= 2**40)
kill(F(1,32) >= F(1,24)+F(1,1024))

print(f"PASS {checks} exact or numerical checks, {kills} adversarial mutations killed")
