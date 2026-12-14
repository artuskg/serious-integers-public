"""Exact torsion contact polygons from integer division polynomials."""
from sympy import symbols, expand
from collections import Counter
from fractions import Fraction as Q
from math import comb, gcd
from subprocess import run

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


def vp(x, p):
    assert x
    if p == 2:
        return (x & -x).bit_length()-1
    i = 0
    while not x % p:
        x //= p
        i += 1
    return i


def contact_values(F, p):
    # F in decreasing order. Scale all roots by its leading coefficient.
    a = F[0]
    G = [1]+[c*a**i for i, c in enumerate(F[1:])]
    m = len(G)-1
    d = m*(m-1)//2
    P = [m]
    for k in range(1, 2*d+1):
        P.append(-sum(G[i]*P[k-i] for i in range(1, min(k, m+1)))
                 - (k*G[k] if k <= m else 0))
    # Power sums for the polynomial with roots (a*r_i-a*r_j)^2, i<j.
    T = [d]
    H = [1]
    for k in range(1, d+1):
        u = sum((-1)**i*comb(2*k, i)*P[i]*P[2*k-i] for i in range(k))
        w = (-1)**k*comb(2*k, k)*P[k]*P[k]
        T.append(u+w//2)
        coeff, rem = divmod(-sum(T[i]*H[k-i] for i in range(1, k+1)), k)
        assert rem == 0
        H.append(coeff)
    assert H[-1]
    hull = []
    for x, c in enumerate(reversed(H)):
        if not c:
            continue
        y = vp(c, p)
        while len(hull) >= 2:
            i, j = hull[-2]
            l, u = hull[-1]
            if (y-u)*(l-i) > (u-j)*(x-l):
                break
            hull.pop()
        hull.append((x, y))
    ans = Counter()
    for (x, y), (i, j) in zip(hull, hull[1:]):
        ans[Q(y-j, 2*(i-x))-vp(a, p)] += i-x
    return ans


def predicted(n, s, base):
    cnt = Counter()
    sizes = [n//2]+[n]*((n-1)//2)+([n//2+1] if n % 2 == 0 else [])
    for a, m in enumerate(sizes):
        cnt[base+Q(a*s, n)] += m*(m-1)//2+m*sum(sizes[a+1:])
    return cnt


def cases(jobs):
    lines = []
    for p, s, n, twist in jobs:
        b = p**s
        model = [1, 0, 0, 0, b] if twist is None else [
            -27*p**(2*twist), 54*(1+864*b)*p**(3*twist)]
        lines.append(f"print(Vec(elldivpol(ellinit({model}),{n})))")
    out = run(["gp", "-q", "-f"], input="\n".join(lines)+"\n",
              capture_output=True, text=True, check=True)
    assert not out.stderr, out.stderr
    for (p, s, n, twist), line in zip(jobs, out.stdout.splitlines(), strict=True):
        F = list(map(int, line.strip()[1:-1].split(",")))
        base = 0 if twist is None else 2*vp(6, p)+twist
        seen = contact_values(F, p)
        yield seen, predicted(n, s, base), (p, s, n, twist, base)

x, z, L, b = symbols("x z L b")
F = x**3+L*x*x/4+b
G = z**3+L*z*z/4+b
A = F+G-(x-z)**2*(x+z+L/4)
B = x*x*z*z-b*(4*x+4*z+L)
check(expand(A*A-4*F*G-(x-z)**2*B) == 0)
kill(expand(A*A-4*F*G-(x-z)**2*(B+b*L)) == 0)
check(expand((3*x*x+L*x/2)**2-(2*x+L/4)*4*F
             -(x**4-8*b*x-L*b)) == 0)
U, V = symbols("U V")
check(expand((U-V)*(1-U*V)-U*(1-V)**2+V*(1-U)**2) == 0)
# C^2=c4 and C^3=-c6*R, so the local equation is a quadratic twist.
C, X, Y, R = symbols("C X Y R")
a = -C**2/48
c = C**3/(864*R)
x = C*(X+Q(1, 12))
b = (1/R-1)/864
check(expand((Y+X/2)**2-(x**3+a*x+c)/C**3
             -(Y**2+X*Y-X**3-b)) == 0)
kill(expand((Y+X/2)**2-(x**3+a*x+c)/C**3
            -(Y**2+X*Y-X**3+b)) == 0)
for s in range(3, 80):
    for k in range(1, (s+1)//2):
        for j in range(2, 36):
            at = lambda i: min((i*k) % s, (-i*k) % s)
            r = at(j)
            check(at(j+1)+at(j-1) == min(2*(k+r), s)-2*min(k, r))
            if k+r > s//2:
                kill(at(j+1)+at(j-1) == 2*(k+r)-2*min(k, r))
for p in [3, 5, 7, 11, 13, 17, 19, 23, 29]:
    for z in range(1, p):
        inv = pow(z, -1, p)
        for w in range(1, p):
            lhs = (z+inv-w-pow(w, -1, p)) % p
            check((lhs == 0) == (z == w or inv == w))
            if z != w and inv != w:
                kill(lhs == 0)
        if z == 1:
            continue
        t = z*pow(1-z, -1, p) % p
        X = t*(t+1) % p
        check(((2*t+1)*t*pow(X, -1, p)-1-z) % p == 0)
        check(((2*t+1)**2*pow(X, -1, p)-2-z-inv) % p == 0)
# Compare every distance and multiplicity, with twists including residue 2, 3.
jobs = [(p, s, n, q) for p in (2, 3, 5, 7, 11)
        for s in (1, 2, 5) for n in range(2, 7) if gcd(p, n) == 1
        for q in (None, 1)]
jobs += [(2, 1, 7, None), (2, 1, 7, 1), (7, 2, 8, None)]
pairs = 0
for seen, predicted_counts, (p, s, n, twist, base) in cases(jobs):
    check(seen == predicted_counts)
    m = n*n//2 if n % 2 else n*n//2+1
    check(sum(seen.values()) == m*(m-1)//2)
    levels = sorted(seen)
    check(levels[0] == base and n*(levels[1]-levels[0]) == s)
    kill(n*(levels[1]-levels[0]) == s+1)
    kill(seen == predicted(n, s, base+1))
    if base:
        kill(seen == predicted(n, s, 0))
    pairs += sum(seen.values())
print(f"{len(jobs)} exact polygons, {pairs} unordered abscissa pairs")

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
