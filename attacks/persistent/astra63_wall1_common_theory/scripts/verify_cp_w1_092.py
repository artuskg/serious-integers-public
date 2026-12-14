"""Cross-wall endpoint for Frey sums, fifth defects, local actions and height decoding."""
from math import comb, gcd, isqrt, prod
from fractions import Fraction as Q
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



a, b, s = symbols("a b s")
c = a+b
L = a*a+a*b+b*b
D = a*b*c*L
N = 972*D*D
check(expand(c**5-a**5-b**5-5*D) == 0)
check(expand(256*L**3*N-(12*L)**5*(a*b*c)**2) == 0)
kill(expand(256*L**3*D**2-(12*L)**5*(a*b*c)**2) == 0)
check(expand((s+a)*(s+b)*(s-c)-s**3+L*s+a*b*c) == 0)
kill(expand((s+a)*(s+b)*(s-c)-s**3+L*s-a*b*c) == 0)


def beta(v):
    return (1-pow(v, 4, 25))//5 % 5


def verify(a, b):
    c = a+b
    L = a*a+a*b+b*b
    D = (c**5-a**5-b**5)//5
    N = 972*D*D
    check(D == a*b*c*L and gcd(a*b*c, L) == 1)
    check(L**4*432 <= N and 2*(1+L*N)**3 < N**4)
    check(L % 2 and L % 5 and L % 9)
    check((a*b*c % 3 == 0) == (L % 3 != 0))
    check(isqrt(N//972) == D)
    facts = factorint(N)
    radical = 2*(1 if L % 3 == 0 else 3)
    large, z = 1, 0
    reset = {}
    for p, e in facts.items():
        if p < 5:
            continue
        check(e % 2 == 0 and vp(L, p) < e)
        m = p**e
        theta0 = theta(L*N, p, e)
        # Include an arbitrary next digit beyond the proved height precision.
        h = theta0+(2+p+L)*p**(2*e-1)
        check((h+L*N//p) % p**(2*e-1) == 0)
        y = (-h//p**(e-1))*pow(N//m, -1, m) % m
        check(y == L % m)
        v = vp(h, p)
        check((v+1 == e) == (a*b*c % p == 0))
        if v+1 == e:
            radical *= p
            reset[p] = (v+1)//2
            check((-h*pow(L, -1, m)-N//p) % p == 0)
            unit = -h//p**(e-1)*pow(L, -1, m) % m
            check(unit == (N//m) % m)
            if p == 5:
                j0 = (a*b*c//5**(e//2))**2*pow(256*L**3, -1, 25) % 25
                check(beta(j0) == beta(unit))
                check(beta(unit) == beta(N//m))
            else:
                check((v+1) % 5 == 2*vp(a*b*c, p) % 5)
        else:
            check(2*(v+1) == 3*e)
            kill(p in factorint(a*b*c))
        if p >= 7:
            z += large*(((y-z)*pow(large, -1, m)) % m)
            large *= m
    if large == 1:
        check((a, b, L) == (1, 1, 3))
        z = 3
    else:
        check(0 < z == L < large)
    B = D//z
    check(B == a*b*c)
    check(radical == prod(factorint(B)))
    check(all(vp(B, p) == e for p, e in reset.items()))
    for v in (Q(c-1), Q(c), Q(c+1), Q(2*c+1, 2), Q(2*c-1, 2)):
        check((v**3 >= v*z+B) == (c <= v))
        check((v**3-v*z-B) == (v+a)*(v+b)*(v-c))
    kill(c**3 > c*z+B)
    kill(c**3 >= c*z+B+1)
    return N, z, radical


pairs = [(a, c-a) for c in range(2, 110) for a in range(1, c//2+1) if gcd(a, c) == 1]
for a, b in pairs+[(1, 3125), (11, 3125), (5**5, 5**5+1), (1, 2**15)]:
    verify(a, b)
q = verify(455, 582)
r = verify(105, 1153)
check(q == (48157263993585270388650823018800, 810559, 274607970))
check(r == (q[0], 1461499, 152299770))
kill(q[0] != r[0])
kill(q[1:] == r[1:])
check(verify(5, 27) == (14336306604748800, 889, 30))
print(f"{len(pairs)} unordered primitive small sums plus adversarial cases")

# Numerical checks from the actual ordinary curves. Read back the
# collision with two distinct height orders at the very same prime.
jobs = [(455, 582, 13), (105, 1153, 13), (5, 27, 5), (5, 27, 7),
        (5, 27, 127), (1, 4, 5), (1, 2, 7), (1, 8, 73)]
cmds = []
table = []
for a, b, p in jobs:
    L, c = a*a+a*b+b*b, a+b
    N = 972*(a*b*c*L)**2
    primes = sorted(p0 for p0 in factorint(N) if p0 >= 5)
    check(p in primes)
    u, Y, Z, t, A, B = curve(N, L, primes)
    check((6*N-7)*N**11 < 6*A and A <= (N-1)*N**11)
    check(good(p, t % p))
    check(gcd(A, B) == 2 and gcd(Y, 3*u**4+A*N**4) == 1)
    check(Y*Y == u**6+A*u*u*N**4+B*N**6)
    cmds.append(formal(A, B, N, u, Y, p))
    table.append((N, L, p))
gp = run(["gp", "-q", "-f", "-s", "256000000"], text=True,
         input="".join(cmds), capture_output=True, check=True)
if gp.stderr.strip():
    raise AssertionError(gp.stderr)
vals = []
for line, (N, L, p) in zip(gp.stdout.splitlines(), table, strict=True):
    delta, prec, h = map(int, line.split())
    e = vp(N, p)
    check(delta >= 2*e-1 and prec >= 2*e-1)
    check(vp(h, p) == e-1+vp(L, p))
    check((-h//p**(e-1)*pow(N//p**e, -1, p**e)-L) % p**e == 0)
    kill((h//p**(e-1)*pow(N//p**e, -1, p**e)-L) % p**e == 0)
    vals.append(vp(h, p))
check(vals[:2] == [1, 2])
print(f"PARI ordinary valuations {vals}")
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, k) % p == 0 for k in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
