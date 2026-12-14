"""Archimedean rounding and ordinary height residues with one moving numerator."""
from fractions import Fraction as Q
from math import gcd, comb, prod
from subprocess import run
from sympy import factorint, symbols, expand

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


def hasse(p, t):
    k = (p-1)//2
    total = 0
    for i in range((k+1)//2, (2*k)//3+1):
        j, h = 2*k-3*i, 2*i-k
        total += comb(k, i)*comb(k-i, j)*(-2)**j*(-2*t)**h
    return total % p


def good(p, t):
    return (-32+108*t*t) % p != 0 and hasse(p, t) != 0


def vp(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def short_log(u, p, precision):
    # All terms of log(1+u) left after twice the precision vanish.
    m = p**precision
    a = 0
    for i in range(1, 2*precision+1):
        k = vp(i, p)
        a += (-1)**(i+1)*(u**i//p**k)*pow(i//p**k, -1, m)
    return a % m


def theta(N, p, e):
    # Compute C_p at one extra digit before the final division.
    m = p**(2*e+1)
    c = (pow(N, p, m)+1-pow(N+1, p, m)) % m
    check(c % p == 0)
    c //= p
    d = (c-pow(c, p, m//p)) % (m//p)
    check(d % p == 0)
    return d//p


def dup(x, z, A, B):
    return ((x*x-A*z*z)**2-8*B*x*z**3,
            4*z*(x**3+A*x*z*z+B*z**3))


def formal(A,B,N,u,Y,p):
    return (f"E=ellinit([{A},{B}]);p={p};L=ellformallog(E,28); U=ellsigma(E,L);"
            f"S=ellpadics2(E,p,24);T=(-{u*u*N}/{Y})+O(p^27);"
            f"R=subst(Pol(U),x,T)/{N};Z=subst(Pol(L),x,T);"
            f"h=(log(R)-S*Z^2/2)/p;print(valuation(h+{u-1}/p,p),\" \",padicprec(h,p),\" \",lift(h));\n")

def curve(N, label, primes):
    a, m = 0, 1
    for p in primes:
        v = next(j for j in range(p) if good(p, j))
        a += m*((v-a)*pow(m, -1, p) % p)
        m *= p
    u = 1+label*N
    Y = N**4-u**3
    Z = N**4-2*u**3
    assert Z > 0
    t = a+m*(((N**12-N**11+2*u)//(Y*Z*N*N)-a)//m)
    b = t*Y*Z
    A, B = b*N*N-2*u, N*N-b*u*u
    return u, Y, Z, t, A, B



x, z, r = symbols("x z r")
f, g = dup(x, z, -3*r*r, 2*r**3)
check(expand(f-r*g-(x-r*z)**4) == 0)
kill(expand(f+r*g-(x-r*z)**4) == 0)
A, B = symbols("A B")
f, g = dup(x, 1, A, B)
check(expand(f-(3*x*x+A)**2+2*x*g) == 0)

for N in list(range(30, 1250, 6))+[6*5**i*7**2 for i in range(1, 14)]:
    factors = {p: e for p, e in factorint(N).items() if p >= 5}
    maxd = 1
    while 2*(1+(maxd+1)*N)**3 < N**4:
        maxd += 1
    for label in {0, 1, 2, maxd//2, maxd}:
        u, Y, Z, t, A, B = curve(N, label, factors)
        m = prod(factors)
        check((6*N-7)*N**11 < 6*A and A <= (N-1)*N**11)
        check(A+N*N*Y*Z*m > N**12-N**11)
        check(B < 0 and gcd(A, B) == 2)
        check(gcd(N, u*Y) == 1 and gcd(Y, 3*u**4+A*N**4) == 1)
        check(Y**2 == u**6+A*u*u*N**4+B*N**6)
        check(A*u*u+B*N*N == Z)
        check(u**4*N**10 <= N**4*A)
        check(Z**2*N**32 <= 4*N**4*A**3)
        check(vp(A, 2) == 1 and vp(-16*(4*A**3+27*B*B), 2) <= 9)
        check((4*A**3+27*B*B) % 3)
        x, z = u*u, N*N
        f, g = dup(x, z, A, B)
        D = max(x*x, A*z*z)
        check(D == A*N**4 and abs(f-D**2)*N**10 <= 11*D**2)
        check(g > 0 and A*g*g*N**30 <= 12**2*D**4 and gcd(f, g) == 1)
        kill(f == (x*x+A*z*z)**2-8*B*x*z**3)
        for j in range(1, 4):
            x, z = f, g
            f, g = dup(x, z, A, B)
            check(gcd(f, g) == 1)
            check(A*z*z*N**30 <= x*x*(24*6**(j-1))**2)
            check(256*A*z*z <= x*x)
        k = (N**3).bit_length()-1
        check(6**k <= N**9 and 4**(k+1) > N**6)
        check(Q(22, 8*N**10)+Q(6*24**2, 24*N**12)+Q(1, 2*N**6) < Q(1, N**6))
        check(Q(1, N**6) < Q(1, 20*N))
        for p, e in factors.items():
            check(good(p, t % p))
            mod = p**(2*e)
            v = -u*u*pow(Y, -1, mod) % mod
            tau = N*v % mod
            for m2 in (0, 1, p+13):
                s = v*(1+m2*tau*tau) % mod
                H = short_log(s-1, p, 2*e)//p
                check(H == (-label*(N//p)) % (mod//p))
                check(H == theta(label*N, p, e))
                check((-H//(p**(e-1))*pow(N//p**e, -1, p**e)-label) % p**e == 0)
                if label % p**e:
                    check(vp(H, p) == e-1+vp(label, p))
                if (label-1) % p**e:
                    kill(H == (-N//p) % (mod//p))
            wrong = v*(1+tau) % mod
            kill(short_log(wrong-1, p, 2*e)//p == H)

# Compute the formal sigma correction independently with PARI.
jobs = [(30, 2, 5), (42, 2, 7), (150, 3, 5), (294, 4, 7),
        (750, 5, 5), (6*5**4, 10, 5), (6*7**4, 14, 7)]
for a, b, p in ((1, 2, 7), (1, 4, 5), (5, 27, 7), (5, 27, 5)):
    L = a*a+a*b+b*b
    jobs.append((972*(a*b*(a+b)*L)**2, L, p))
commands = []
for N, label, p in jobs:
    factors = {r for r in factorint(N) if r >= 5}
    u, Y, Z, t, A, B = curve(N, label, sorted(factors))
    commands.append(formal(A, B, N, u, Y, p))
gp = run(["gp", "-q", "-f", "-s", "128000000"], text=True,
         input="".join(commands), capture_output=True, check=True)
if gp.stderr.strip():
    raise AssertionError(gp.stderr)
for h, (N, label, p) in zip(gp.stdout.splitlines(), jobs, strict=True):
    rem, prec, result = map(int, h.split())
    e = vp(N, p)
    check(rem >= 2*e-1 and prec >= 2*e-1)
    check((result+label*(N//p)) % p**(2*e-1) == 0)
    if label % p**e:
        check(vp(result, p) == e-1+vp(label, p))
        kill((result-label*(N//p)) % p**(2*e-1) == 0)
print(f"{len(jobs)} independent formal-sigma evaluations with PARI")
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, k) % p == 0 for k in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
