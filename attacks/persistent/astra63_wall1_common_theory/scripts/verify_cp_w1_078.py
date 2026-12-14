"""Elliptic archimedean area and the two-sided integer rounding margins."""
from fractions import Fraction as Q
from math import gcd
from random import Random
from subprocess import run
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


r, z = symbols("r z")
check(expand((z-r)*((z+r/2)**2+1+3*r*r/4)-z**3-z+r**3+r) == 0)
kill(expand((z-r)*((z-r/2)**2+1+3*r*r/4)-z**3-z+r**3+r) == 0)
# Gaussian and beta integral exponents, including the two-to-one area factor.
alpha, beta = Q(3, 4), Q(1, 2)
check((alpha+beta-1, 1-alpha, 1-beta, 2-alpha-beta)
      == (Q(1, 4), Q(1, 4), Q(1, 2), Q(3, 4)))
check(Q(1, 2)*2/4 == Q(1, 4))
kill(Q(1, 2)*1/4 == Q(1, 4))
s = Q(1, 100)
check(Q(3, 2)+Q(3, 8)*s < 2)
check(Q(3, 8)+3*(Q(3, 8)+2/(1-2*s)) < 8)
check(Q(9, 2)+8*s < 5)
check(Q(25, 2)/(1-5*s) < 14)
check(22/(2*(1-22*s*s)) < 12)
check(1+Q(4, 3)+Q(8, 9) > 3)
rng = Random(781961)
# Parametrize lambda^2 - 3r^2/4 = 1 rationally by lambda = 1+r*t.
for j in range(1, 101):
    t = Q(j, 50000)
    r = 2*t/(Q(3, 4)-t*t)
    lam = 1+r*t
    check(lam*lam == 1+3*r*r/4)
    check(0 < r < r+r**3 < s)
    for u in (r, -r):
        for h in range(12):
            x, y = [Q(rng.randint(-100, 100), 3) for _ in range(2)]
            a, b = (x+u*(1-Q(3, 2)*abs(y)), lam*y)
            for x0, y0 in [(0, 0), (0, 1), (0, -1)]:
                c, d = (u*(1-Q(3, 2)*abs(y0)), lam*y0)
                if y0:
                    check(c == -u/2 and d*d == 1+3*u*u/4)
                    kill(c == u/2)
                norm = (x-x0)**2+(y-y0)**2
                dist = (a-c)**2+(b-d)**2
                check(norm*(1-2*r)**2 <= dist <= norm*(1+2*r)**2)
                check((a-c-(x-x0))**2+(b-d-(y-y0))**2 <= 4*r*r*norm)
# Test each edge, including the least N and very large N.
for N in list(range(6, 4201, 6))+[6*10**j for j in range(4, 66)]:
    u = N+1
    Y, Z = N**4-u**3, N**4-2*u**3
    for a in {1, 2*((N//6-1)//2)+1, 2*rng.randrange((N//6+1)//2)+1}:
        check(a % 2 == 1 and 1 <= a <= N//6)
        b = (N*N+a)*Y*Z
        A, B = b*N*N-2*u, N*N-b*u*u
        D = -16*(4*A**3+27*B**2)
        check(B % 4 == 2 and A % 4 == 2)
        check(gcd(D, (-48*A)**3) == 64)
        check(gcd(A, B) == 2 and D % 3)
        check(3*A >= N**12 and A*N >= N**12*(N-5))
        check(A*N <= N**12*(N-2))
        check(B*B*N**12 <= 9*A**3)
        check(Q(108, N**12) < Q(1, 6*N))
        check(Q(5, 2*N)+Q(108, N**12) < Q(3, N))
        check(Q(1, 2*N)-Q(108, N**12) > Q(1, 3*N))
        kill(D % 128 == 0)
        kill(gcd(D, (-48*A)**3) == 1)
    b = N*N*Y*Z
    A, B = b*N*N-2*u, N*N-b*u*u
    kill(gcd(-16*(4*A**3+27*B**2), (-48*A)**3) == 64)
for e in range(1, 30):
    for f in range(1, 12):
        for m in [-3, -1, 0, 1, 4]:
            # Contribution from one valuation, at relative data e,f.
            check((Q(e, 2)-e*m)*f+e*m*f == Q(e*f, 2))
            if m:
                kill((Q(e, 2)-e*m)*f-e*m*f == Q(e*f, 2))
# Numerical area comparisons are counted separately.
gp = """default(realprecision,130);
J0=Pi/4*(gamma(1/4)/gamma(3/4))^2;
W=ellperiods(ellinit([1,0]));
print(abs(abs(imag(conj(W[1])*W[2]))/J0-1)<10^(-100));
forstep(n=6,720,6,u=n+1;a=2*((n\\6-1)\\2)+1;b=(n^2+a)*(n^4-u^3)*(n^4-2*u^3);A=b*n^2-2*u;B=n^2-b*u^2;E=ellinit([A,B]);W=ellperiods(E);J=sqrt(A)*abs(imag(conj(W[1])*W[2]));R=log(A)/4-log(J/J0)/2;print((abs(J/J0-1)<22*B^2/A^3)&&(ceil(exp(R/3))==n)&&(abs(R-log(A)/4)<108/n^12)&&(ceil(exp((R-log(2)/2)/3))!=n)))
"""
z = run(["gp", "-f", "-q"], input=gp, capture_output=True, text=True, check=True)
if z.stderr or z.stdout.splitlines() != ["1"]*121:
    raise AssertionError((z.stderr, z.stdout))
print("PASS 121 numerical PARI period tests, including 120 wrong-scale controls")

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
