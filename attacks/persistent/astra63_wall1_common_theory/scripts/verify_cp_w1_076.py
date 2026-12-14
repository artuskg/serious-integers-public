"""Exact homogeneous duplication, local cancellation, and uniform real error bounds."""
from fractions import Fraction as Q
from math import comb, gcd
from random import Random
from subprocess import run
from sympy import expand, symbols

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


def dup(x, z, A, B):
    return ((x*x-A*z*z)**2-8*B*x*z**3,
            4*z*(x**3+A*x*z*z+B*z**3))


x, z, r = symbols("x z r")
f, g = dup(x, z, -3*r*r, 2*r**3)
check(expand(f-r*g-(x-r*z)**4) == 0)
kill(expand(f+r*g-(x-r*z)**4) == 0)
A, B = symbols("A B")
f, g = dup(x, 1, A, B)
check(expand(f-(3*x*x+A)**2+2*x*g) == 0)
kill(expand(f-(3*x*x+A)**2+x*g) == 0)
for p in (3, 5, 7, 11, 13, 17, 19, 29):
    for r in range(p):
        for x in range(p):
            f, g = dup(x, 1, -3*r*r, 2*r**3)
            check(((f % p == g % p == 0) == (x == r)))
            check((f-r*g) % p == pow(x-r, 4, p))
            if x != r:
                kill((f-r*g) % p == 0)

rng = Random(760172)
for N in list(range(6, 2401, 6))+[6*10**j for j in range(2, 36)]:
    u = N+1
    Y, Z = N**4-u**3, N**4-2*u**3
    for t0 in {0, N//6-1, rng.randrange(N//6)}:
        t = N*N+t0
        b = t*Y*Z
        A, B = b*N*N-2*u, N*N-b*u*u
        check(3*A >= N**12 and A*N <= N**12*(N-2))
        check(A*N >= (N-5)*N**12)
        check(0 > B and B*B*N**12 <= 9*A**3)
        check(u**4*N**12 <= 9*N**4*A)
        check(2*(u**2*A+B*N**2) == 2*Z)
        check(gcd(A, B) == 2 and gcd(Y, 3*u**4+A*N**4) == 1)
        Delta = -16*(4*A**3+27*B**2)
        c4 = -48*A
        d0 = gcd(abs(c4)**3, abs(Delta))
        check(d0 % 2 == 0 and d0 <= 2**9)
        check(36*N**36 < 16*27*(4*A**3+27*B**2))
        # Use the squared weighted norm, avoiding any real approximation.
        x, z = u*u, N*N
        f, g = dup(x, z, A, B)
        D = max(x*x, A*z*z)
        check(D == A*N**4)
        check(abs(f-D**2)*N**12 <= 99*D**2)
        check(A*g*g*N**32 <= 28**2*D**4)
        check(g > 0 and gcd(f, g) == 1)
        check(g == 4*N*N*Y**2)
        kill(f == (x*x+A*z*z)**2-8*B*x*z**3)
        m = (N**4).bit_length()-1
        check(6**m <= N**12 and 4**(m+1) > N**8)
        check(56*16 < N**4)
        check(Q(25, N**12)+Q(6*56**2, 24*N**8)+Q(1, 2*N**8)
              < Q(1000, N**8))
        check(Q(1000, N**8) < Q(1, 6*N))
        if t0 == 0:
            # A CRT parameter without its N^2 shift does not meet this scale.
            kill(3*(-2*u) >= N**12)

for N in (6, 12, 18, 30, 42, 66, 78, 150, 210, 750, 6000):
    u = N+1
    Y, Z = N**4-u**3, N**4-2*u**3
    for t0 in {0, N//6-1}:
        b = (N**2+t0)*Y*Z
        A, B = b*N*N-2*u, N*N-b*u*u
        x, z = u*u, N*N
        for j in range(5):
            f, g = dup(x, z, A, B)
            check(gcd(f, g) == 1)
            D, D1 = max(x*x, A*z*z), max(f*f, A*g*g)
            check(4*D1 >= D**4 and D1 <= 81*D**4)
            if j:
                check(A*z*z*N**32 <= x*x*(56*6**(j-1))**2)
                check(256*A*z*z <= x*x)
                check(D1 == f*f and abs(f-D**2)*D <= 3*A*z*z*D**2)
                check(g*g*x*x <= 36*z*z*f*f)
            x, z = f, g

# Rational sample points test the analytic uniform inequalities at tiny
# perturbation, on both faces of the unit square.
for k in range(-64, 65):
    for q in (Q(-1, 128), Q(0), Q(1, 128)):
        r = Q(k, 64)
        for x, z in [(1, r), (r, 1)]:
            f, g = dup(x, z, 1, q)
            check(Q(1, 2) <= max(abs(f), abs(g)) <= 9)
            if x == 1 and abs(z) <= Q(1, 16):
                check(abs(f-1) <= 3*z*z and abs(g) <= 5*abs(z))
                check(abs(f) > abs(g) and abs(g) <= 6*abs(f*z))
        if r in (1, -1):
            kill(abs((1-r*r)**2) >= Q(1, 2))


def formal(A,B,N,u,Y,p):
    return (f"E=ellinit([{A},{B}]);p={p};L=ellformallog(E,28); U=ellsigma(E,L);"
            f"S=ellpadics2(E,p,24);T=(-{u*u*N}/{Y})+O(p^27);"
            f"R=subst(Pol(U),x,T)/{N};Z=subst(Pol(L),x,T);"
            f"h=(log(R)-S*Z^2/2)/p;print(valuation(h+{N}/p,p),\" \",padicprec(h,p),\" \",lift(h));\n")

# Check the large-parameter choices locally, including a case where
# factoring the discriminant in a global routine is expensive.
for N, p, t0, ref in ((30, 5, 0, None), (42, 7, 1, None),
                      (150, 5, 0, 160245970), (294, 7, 1, 4370008265),
                      (750, 5, 0, None)):
    u = N+1
    Y, Z = N**4-u**3, N**4-2*u**3
    t = N*N+t0
    b = t*Y*Z
    A, B = b*N*N-2*u, N*N-b*u*u
    z = run(["gp", "-q", "-f", "-s", "128000000"], text=True,
            input=formal(A, B, N, u, Y, p), capture_output=True, check=True)
    check(not z.stderr.strip())
    remainder, precision, residue = map(int, z.stdout.split())
    e = 0
    while N % p**(e+1) == 0:
        e += 1
    check(precision >= 2*e-1 and remainder >= 2*e-1)
    check((residue+N//p) % p**(2*e-1) == 0)
    kill((residue-N//p) % p**(2*e-1) == 0)
    if ref is not None:
        # Stored residues from a separate global ellpadicheight run.
        check((residue-ref) % p**10 == 0)
        kill((residue+ref) % p**10 == 0)

for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
