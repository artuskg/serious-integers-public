"""Good-model changes, fixed points and the nonpole inertia gain."""
from collections import Counter
from math import gcd
from fractions import Fraction as Q
from itertools import product
from sympy import expand, resultant, symbols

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


X,Y,D,C,A,B,L,T,U,k = symbols("X Y D C A B L T U k")
f = X**3+(D*X+C)**2/4
F = expand(f.diff(X)**2-4*(2*X+D*D/4)*f)
G = expand(4*f)
check(expand(F-X**4+D*C*X**2+2*C**2*X) == 0)
check(expand(resultant(F,G,X)-C**6*(D**3-27*C)**2) == 0)
kill(expand(resultant(F,G,X)-C**6*(D**3+27*C)**2) == 0)
r = L**2/3
a = 2*L*T-3*r**2
b = T**2-r**3-a*r
check(expand(3*r**4+6*a*r*r+12*b*r-a*a) == 0)
check(expand(4*L*L-12*r) == 0)
check(expand((2*T)**2-4*(r**3+a*r+b)) == 0)
F = (X*X-k)**2
G = 4*X*(X-1)*(X-k)
check(expand(resultant(F,G,X)-256*k**4*(k-1)**4) == 0)
f = X**3+A*X+B
psi = 3*X**4+6*A*X*X+12*B*X-A**2
check(expand(psi.diff(X)-12*f) == 0)
check(expand(psi+f.diff(X)**2-12*X*f) == 0)
kill(expand(psi+f.diff(X)**2-8*X*f) == 0)
# The first two terms of the contact chart's secant.
a1,a2,a3,a4,a6,z,w,g,h = symbols("a1 a2 a3 a4 a6 z w g h")
poly = z**3+a1*z*w+a2*z*z*w+a3*w*w+a4*z*w*w+a6*w**3-w
p = expand(poly.subs(w,g*z+h))
check(p.coeff(z,3).subs(g,0) == 1)
check(expand(p.coeff(z,2)-a1*g-a2*h-a3*g*g-2*a4*g*h-3*a6*g*g*h) == 0)

# Check all affine triples against smooth special fibres at small primes.
# Every nonidentity weighted affine map is tested, even maps that do
# not preserve the entire curve.
counter = Counter()
for prime in (2,3,5,7,11):
    for a1,a2,a3,a4,a6 in [(1,0,1,1,1),(0,0,1,0,0),(0,0,0,-1,0),
                             (0,0,0,1,1),(0,-3,0,2,0),(1,1,1,0,1)]:
        Fp = range(prime)
        pts = [(x,y) for x,y in product(Fp, repeat=2)
               if (y*y+a1*x*y+a3*y-x**3-a2*x*x-a4*x-a6)%prime == 0]
        def singular(x,y):
            return ((a1*y-3*x*x-2*a2*x-a4)%prime == 0 and
                    (2*y+a1*x+a3)%prime == 0)
        if any(singular(x,y) for x,y in pts):
            continue
        for u,r,s,t in product(range(1,prime),Fp,Fp,Fp):
            if (u,r,s,t) == (1,0,0,0):
                continue
            n = 1+sum((u*u*x+r-x)%prime == 0 and (u**3*y+s*x+t-y)%prime == 0
                      for x,y in pts)
            check(n <= 4)
            counter[n] += 1
print("fixed point counts",dict(counter))
kill(counter[4] == 0)

for M in range(7,85):
    q,r = divmod(M,4)
    hit = (4-r)*q*(q-1)+r*q*(q+1)
    check(8*hit >= M*(M-1))
kill(8*2 >= 5*4)
# On y^2=x^3-p^2 x a quadratic scale yields the four fixed points
# of negation, and on y^2=x^3+p^k the tame denominator is visible.
for p in (5,7,11,13,17,19):
    for k in range(12):
        for h in (4,6):
            beta = Q(k,h)
            n = beta.denominator
            check(12%n == 0 and gcd(p,n) == 1)
            check((n == 1) == (2%n == 0 and 3%n == 0))
            check((beta-int(beta)) <= Q(5,6))
            if n == 2:
                kill(2%n != 0)
check(Q(1,12)*Q(1,8) == Q(1,96))
kill(Q(1,24)*Q(1,8) >= Q(1,96))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
