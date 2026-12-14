#!/usr/bin/env python3
"""W21 S25-S30. Standalone, deterministic, standard library, no file access.
Counts are named predicates (a predicate may check a whole table).
Mutations are false variants tested on witnesses, never expected exceptions.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import (ceil, comb, exp, factorial, gcd, isqrt, lcm, lgamma, log,
                  pi, prod, sqrt)
import cmath

checks, mutations = {}, {}


def check(label, value):
    if label in checks or label in mutations or not value:
        raise AssertionError(label)
    checks[label] = True


def reject(label, altered):
    if label in checks or label in mutations or altered:
        raise AssertionError("survived or duplicate: " + label)
    mutations[label] = True


def close(a, b, tol=1e-10):
    return abs(a-b) <= tol


def gmul(a, b):
    x, y = a
    u, v = b
    return x*u-y*v, x*v+y*u


def det_sign(rows, t):
    """Exact determinant sign of Hermitian Toeplitz(rows) minus t I."""
    n = len(rows)
    scale = lcm(t.denominator, *(x.denominator for z in rows for x in z))
    col = [(int((x-(t if j == 0 else 0))*scale), int(y*scale))
           for j, (x, y) in enumerate(rows)]
    tab = {0: (1, 0)}
    for i in range(n):
        nxt = {}
        for mask, val in tab.items():
            for j in range(n):
                if mask >> j & 1:
                    continue
                x, y = col[abs(i-j)]
                s = (-1)**bin(mask >> (j+1)).count("1")
                u, v = gmul(val, (s*x, s*y if j >= i else -s*y))
                m = mask | 1 << j
                a, b = nxt.get(m, (0, 0))
                nxt[m] = a+u, b+v
        tab = nxt
    a, b = tab[(1 << n)-1]
    if b:
        raise ArithmeticError("nonreal determinant")
    return (a > 0)-(a < 0)


def bracket(rows, roots, radius):
    centers = list(map(F, roots.split()))
    return (len(centers) == len(rows)
            and all(b-a > 2*radius for a, b in zip(centers, centers[1:]))
            and all(det_sign(rows, x-radius)*det_sign(rows, x+radius) < 0
                    for x in centers))


def primes(limit):
    ok = bytearray(b"\1")*(limit+1)
    for p in range(2, limit+1):
        if ok[p]:
            yield p
            for i in range(p*p, limit+1, p):
                ok[i] = 0


def cubic_type(p):
    # 1, 2, 3 are the orders of the permutations. Exclude ramification.
    if p == 2 or pow(229, (p-1)//2, p) != 1:
        return 2

    def mul(x, y):
        a, b, c = x
        d, e, f = y
        u, v = b*f+c*e, c*f
        return ((a*d-u) % p, (a*e+b*d+4*u-v) % p, (a*f+b*e+c*d+4*v) % p)

    z, x, k = (1, 0, 0), (0, 1, 0), p
    while k:
        if k & 1:
            z = mul(z, x)
        x, k = mul(x, x), k//2
    return 1 if z == (0, 1, 0) else 3


# Fixed point quadrature and prime sums. The report gives error bounds.
U = 10**32
PI = 314159265358979323846264338327950
EULER = 57721566490153286060651209008240
S0 = 79969280


def log_grid(a, b):
    z = U*(a-b)//(a+b)
    s = 0
    for j in range(1, 81, 2):
        s += z//j
        z = z*(a-b)**2//(a+b)**2
    return 2*s


LN2 = log_grid(2, 1)


def ln_int(a):
    k = a.bit_length()-1
    return k*LN2+log_grid(a, 1 << k)


def fourier(x):
    x = abs(x)
    if not x:
        return 4*U
    if x >= 10*U:
        return 0
    v = (2*x+PI) % (2*PI)-PI
    term = sine = v
    for j in range(2, 54, 2):
        term = -term*v*v//(U*U*j*(j+1))
        sine += term
        if abs(term) <= 1:
            break
    z = 10*U-x
    spline = sum(c*max(0, z-2*k*U)**9
                 for k, c in enumerate((1, -10, 45, -120, 210)))
    return 2*sine*spline//(x*S0*U**8)


def prime_part():
    out = [0]*5
    for p in primes(162754):
        if p == 3:
            continue
        typ = cubic_type(p) if p != 229 else 0
        v, r, lp = 1, p, ln_int(p)
        while r <= 162754:
            tr = (1 if not typ else 2 if v % typ == 0 else 0 if typ == 2 else -1)
            if tr:
                coeff = tr*(1 if r % 3 == 1 else -1)*lp*U//isqrt(r*U*U)
                for h in range(5):
                    d = h*U//2
                    out[h] += coeff*(fourier(v*lp+d)+fourier(v*lp-d))
            v, r = v+1, r*p
    return [x//(2*PI) for x in out]


def cotes(n):
    # Closed interpolatory formula on [0,1] for n+1 equispaced nodes.
    weights = []
    for i in range(n+1):
        q, d = [1], 1
        for j in range(n+1):
            if i == j:
                continue
            q = [a*n-b*j for a, b in zip([0]+q, q+[0])]
            d *= i-j
        weights.append(sum(F(x, d*(j+1)) for j, x in enumerate(q)))
    return weights


def arch_part():
    w = cotes(15)
    check("25 absolute quadrature weight", sum(map(abs, w)) < 9)
    check("25 analytic remainder", 24*10*10**8*F(32, 31)/32**16 < F(1, 10**12))
    check("25 quadrature moments", all(sum(v*F(j, 15)**k for j, v in enumerate(w))
          == F(1, k+1) for k in range(16)))
    scale = lcm(*(v.denominator for v in w))
    weights = [int(v*scale) for v in w]
    grid = 32*15
    freq = [fourier(i*U//(2*grid)) for i in range(28*grid+1)]
    step = int(U*sum(F(-1, 4*grid)**k/factorial(k) for k in range(14)))
    z, sums = U, [0]*5
    for i in range(1, 24*grid+1):
        z = z*step//U
        # z = exp(-u/4). The integrand is zero at u=0.
        mult = weights[i % 15] if i % 15 else weights[-1]+weights[0]*(i < 24*grid)
        g = z**3*U**2//(U**4-z**4)
        for h in range(5):
            j = h*grid
            sums[h] += mult*g*(2*freq[j]-freq[abs(j-i)]-freq[j+i])
    logpi = LN2+log_grid(PI, 2*U)
    constant = ln_int(2061)-2*logpi-2*EULER+PI-6*LN2
    return [(constant*freq[h*grid]+sums[h]//(32*scale)
             + 2*freq[h*grid]*z**3*4//(3*U**2))//(2*PI) for h in range(5)]


def s25():
    xs = [F(0), F(1, 8), F(1, 4), F(1), F(9, 8), F(2)]
    z = [((1-x*x)/(1+x*x), 2*x/(1+x*x)) for x in xs]
    check("25 unit nodes", len(set(z)) == 6 and all(a*a+b*b == 1 for a, b in z))
    for sign, spec in [(-2, "-9.455061670 .000064184 .006363901 1.340607974 9.229761276 16.878264335"),
                       (1, ".000063848 .006239484 1.044770318 4.240700106 12.658225714 18.050000531")]:
        powers = [(F(1), F(0))]*6
        row = []
        for k in range(6):
            row.append(tuple(sum(v[:-1])+sign*v[-1] for v in zip(*powers)))
            powers = list(map(gmul, powers, z))
        check(f"25 spectrum {sign}", bracket(row, spec, F(1, 10**9)))
        check(f"25 inertia {sign}", det_sign(row, F(0)) == (1 if sign == 1 else -1))
        if sign < 0:
            reject("25 trace implies PSD", row[0][0] <= 0 or det_sign(row, F(0)) >= 0)
        else:
            reject("25 sign reversal keeps PSD", -row[0][0] >= 0)
    check("25 split D and auxiliary", all(73 % p == 1 for p in [8, 3])
          and 293 % 73 == 1 and set([73, 293]) <= set(primes(293)))
    reject("25 invariant auxiliary", pow(73, 146, 293) != 1 or (1, 0) == (0, 1))
    check("25 S3 parameters", 4*4**3-27 == 229 and ceil(4*log(3)) == 5
          and 229*9 == 2061 and 3**12 == 531441 and int(exp(12)) == 162754)
    check("25 sinc integral", sum((-1)**k*comb(10, k)*(10-2*k)**9 for k in range(5))
          == S0 and F(S0, 2**9*factorial(9)) == F(15619, 36288))
    check("25 split types", all(cubic_type(p) == {0: 3, 1: 2, 3: 1}[
          sum((x**3-4*x+1) % p == 0 for x in range(p))] for p in primes(200)))
    H, P = arch_part(), prime_part()
    b = [a-c for a, c in zip(H, P)]
    for name, v, ref in [
        ("H", H, "2.684332162337 2.086080384677 .788004435454 -.251034576776 -.537923016763"),
        ("P", P, "-.036811100797 .181095505497 .690988652845 1.163801731348 1.312685458897"),
        ("b", b, "2.721143263133 1.904984879180 .097015782609 -1.414836308124 -1.850608475660")]:
        check("25 "+name, all(abs(F(x, U)-F(y)) < F(1, 10**11) for x, y in zip(v, ref.split())))
        print(name, " ".join("%.12f" % (x/U) for x in v))
    roots = ".002635395621 .138239799195 .900086451568 5.507115249159 7.057639420122"
    check("25 arithmetic eigenvalues", bracket([(F(x, U), 0) for x in b], roots, F(1, 10**10)))
    check("25 spectral slack", .002635395621-5*3e-9 > .00263537)
    reject("25 wrong prime sign", abs((H[4]+P[4]-b[4])/U) < 3e-9)
    reject("25 omit 229", abs(2*log(229)*fourier(ln_int(229))/(2*pi*sqrt(229)*U)) < 3e-9)
    reject("25 small modulus epsilon", 5*exp(-4*log(log(3))**2) <= 1)
    check("25 threshold equality", sum(x < -3 for x in [-4, -3, 1]) == 1)
    reject("25 count equality", sum(x <= -3 for x in [-4, -3, 1]) == 1)
    reject("25 separate error budgets", F(3, 4)+F(1, 2) <= 1)
    sign_tests()


def sign_tests():
    def perm(*cycles):
        g = list(range(5))
        for s in cycles:
            for i, j in zip(s, s[1:]+s[:1]):
                g[int(i)-1] = int(j)-1
        return tuple(g)

    def mul(g, h):
        return tuple(g[i] for i in h)

    def inv(g):
        return tuple(g.index(i) for i in range(5))

    group = [g for g in permutations(range(5))
             if sum(x > y for i, x in enumerate(g) for y in g[i+1:]) % 2 == 0]
    cls5 = {mul(mul(g, perm("12345")), inv(g)) for g in group}

    def kind(g):
        fixed = sum(i == j for i, j in enumerate(g))
        return {5: 0, 1: 1, 2: 2, 0: (3 if g in cls5 else 4)}[fixed]

    sites = [perm(), perm("345"), perm("354"), perm("13", "24"),
             perm("14325"), perm("15234")]
    colors = [[kind(mul(inv(x), y)) for y in sites] for x in sites]
    check("25 classes", [sum(kind(g) == i for g in group) for i in range(5)] == [1, 15, 20, 12, 12])
    check("25 six sites", colors == [[0, 2, 2, 1, 4, 4], [2, 0, 2, 4, 4, 1],
          [2, 2, 0, 4, 1, 4], [1, 4, 4, 0, 3, 3], [4, 4, 1, 3, 0, 3], [4, 1, 4, 3, 3, 0]])
    wt = [1, 1, 1, -1, -1, -1]
    count = [sum(wt[i]*wt[j] for i, j in product(range(6), repeat=2)
                 if colors[i][j] == k) for k in range(5)]
    # Coefficients in Z[sqrt(5)].
    for name, row, value in [("A", [13, 5, 1, 3, 3], 36), ("B", [13, 1, 4, 3, 3], 78)]:
        check("25 detector "+name, sum(x*y for x, y in zip(count, row)) == value
              and count[4]-count[3] == -18)
    check("25 strict separation", 36**2 < 18**2*5 < 78**2 and 4**2*5 < 10**2)
    reject("25 discard orientation", 36+18*sqrt(5) < 0)
    reject("25 identify torus charges", (-1+1) == (0+2))
    check("25 restriction sign", [(m+x+y+w-(m-x-y+w))//2
          for m, x, y, z, w in [(3, -1, 1, 0, 2), (3, 0, 2, 1, 0)]] == [0, 2])
    check("25 C5 multiplicities", all((m+x+y+w, x+z+w, y+z+w) == (5, 1, 3)
          for m, x, y, z, w in [(3, -1, 1, 0, 2), (3, 0, 2, 1, 0)]))
    reject("25 Psi2 positive D10", (2+2*(-1)-5*2)//10 >= 0)
    check("25 Psi2 Gram", all(-4+2*t < 0 for t in [(-1+sqrt(5))/2, (-1-sqrt(5))/2]))
    check("25 Laurent signs", all((prod(q-i for i in range(5))/120 > -.9) == (q >= 0)
          for q in range(-6, 8)))
    reject("25 fourth oriented", prod(-1-i for i in range(4)) != prod(4-i for i in range(4)))
    for d in [1, 2]:
        triples = [(1, 0, 0, 1), (-1, -d, 0, -1), (-1, 0, pow(d, -1, 5), -1)]
        # For trace -2 write -g as an SL2-conjugate of a transvection.
        # Its parameter has square class of the upper entry or minus the lower.
        orient = []
        for (a, b, c, e), (f, g, h, k) in permutations(triples, 2):
            tr = (e*f-b*h-c*g+a*k) % 5
            par = (b*k-e*g) % 5 or (a*h-c*f) % 5
            orient.append((tr, pow(par, 2, 5)))
        check(f"25 spin orientation {d}", set(orient) == {(3, d*d)})
        for s in [-1, 1]:
            value = 4*(3*6+sum(-1+s*(1 if v == 1 else -1)*sqrt(5) for _, v in orient))
            check(f"25 spin {d} {s}", close(value, 48+(3-2*d)*s*24*sqrt(5)))
    reject("25 degree collapse", 2+3-4+5+2-2+6 == 2)


def determinant(rows):
    n = len(rows)
    return sum((-1)**sum(a > b for i, a in enumerate(p) for b in p[i+1:])
               * prod(rows[i][k] for i, k in enumerate(p)) for p in permutations(range(n)))


def theta(z, derivative=0, Y=1):
    return [(8*Y)**.25*sum(cmath.exp(-pi*Y*(k+4*z.imag)**2/4+2j*pi*k*z.real)
            * (2j*pi*k)**derivative/factorial(derivative)
            for k in range(-24, 25) if k % 4 == r) for r in range(4)]


def s26():
    def q(a):
        return 1-(1+a)*exp(-a)

    cb, m, L = 1/q(pi), 36/(5*pi), log(12*pi*pi)
    C = log(pi)+log(2*cb)/2+2*log(3)
    a = 1+m*L
    check("26 constants", all(close(x, y, 1e-9) for x, y in
          [(cb, 1.2179888867), (2*exp(pi)/pi**2, 4.6892847357),
           (m*(1+log(12*pi)), 10.6103453669), (C, 3.787128575996),
           (m/a, .191912841436), (C+log(a), 6.267193677046),
           (1/q(2), 1.683518263), (log(pi)+.5*log(2/q(2)), 1.751746380)]))
    check("26 round up", .5+m/a < .691912842 and C+log(a) < 6.267193678)
    for delta in [.01, m/a, 1]:
        x = max(0, 1/delta-a/m)
        cd = log(m/delta)-1+delta*a/m if delta < m/a else log(a)
        check(f"26 envelope {delta:.3f}", close(log(a+m*x)-delta*x, cd))
    reject("26 drop residual", log(a+m*100) <= log(a))
    # Frobenius metric of 1,i,j,ij with last column replaced by half the sum.
    check("26 maximal covolume", 2*2*6*6//4 == 6**2)
    check("26 period equality", F(9, 4)*F(2, 3)**2 == 1)
    check("26 ball at 4", 2/(pi*4) < sqrt(2/3)/4 and .5 < q(2) and q(.5) > 1/16)
    reject("26 radius at 1", 2/pi < sqrt(2/3)/4)
    reject("26 zero length at two", determinant([[1, 0], [1, 2**3]]) % 2 == 1)
    # Integral evaluation models: distinct rows can be singular or invertible mod 5.
    def ev(points):
        return determinant([[1, x, y] for x, y in points])
    check("26 distinct invertible", ev([(0, 0), (1, 0), (2, 1)]) == 1)
    reject("26 distinct implies unit", ev([(0, 0), (1, 0), (2, 5)]) % 5 != 0)
    h = -2*lgamma(.25)+log(2)+log(pi)/2
    hd = h+log(pi)/2
    mu = -hd/2+log(4/(2*pi))/4
    jet = determinant([theta(0, j) for j in [0, 1, 2, 4]])
    gram = 4/abs(jet)**2
    ell = log(abs(determinant([theta(z) for z in [0, .5, .5j, .25+.25j]])))
    sup = sum(abs(x)**2 for x in theta(0))
    check("26 CM height", close(h, -1.31053292591151) and close(hd, -.73816798298681)
          and close(mu, .256188315171041))
    check("26 jets", close(gram/(pi**4*exp(18*h)), 1) and close(gram, 5.54331509247131e-9, 1e-21))
    check("26 theta determinant", close(ell, 2.064474031524082) and close(ell-4*mu, 1.5*log(2)))
    check("26 LT", sum(F(1, 2**i) for i in [2, 2, 3, 1, 3, 3, 3]) == F(3, 2))
    def depth(a, b):
        for i in range(1, 4):
            a, b = a-b, a+b
            if a % 4 == b % 4 == 0:
                return F(1, 2**i)
        raise ValueError("not in the third layer")
    pts = [(0, 0), (2, 0), (0, 2), (1, 1)]
    check("26 CM layers", sum(depth(a-x, b-y) for i, (a, b) in enumerate(pts)
          for x, y in pts[:i])+depth(3, 3) == F(3, 2))
    check("26 jet metric", close(log(abs(jet)), 4*mu-7*h))
    check("26 product", close(8*(ell-4*mu)/16, .519860385419959))
    check("26 theta sup", close(sup, 4.029934881380338) and 4 <= sup <= 4*1.0075)
    reject("26 area convention", close(ell-4*(-h/2+log(2/pi)/4), 1.5*log(2)))
    reject("26 reversed determinant sign", close(-ell-4*mu, 1.5*log(2)))
    check("26 coarse", close(576*(5+log(8)), 4077.758328, 1e-6))
    for b in [1, 3]:
        for x in [0, 2]:
            rows = [theta(((x*j) % 4+1j*((b*j) % 4))/4, Y=8) for j in range(4)]
            check(f"26 cusp {x} {b}", close(abs(determinant(rows))/64,
                  1.0000139493694242 if x else .9999860506305759))
    reject("26 horizontal permutation", len({(0*j) % 4 for j in range(4)}) == 4)
    levels = [j for j in range(25) for _ in range(j+1)]
    for r in range(1, 257):
        j = (isqrt(1+8*r)-1)//2
        S = j*(j-1)*(j+1)//3+j*(r-j*(j+1)//2)
        check(f"26 monomials {r}", S == sum(levels[:r]) and 9*(S+r)**2 >= 8*r**3)
    check("26 recursion", ev([(0, 0), (4, 0), (0, 2)]) == 2**(sum(levels[:3])+sum(levels[:2])))
    beta = 2*sqrt(2)/3-.25
    check("26 edge", close(4*beta, 4*2*sqrt(2)/3-1) and beta > .69)
    reject("26 relax D", 2*sqrt(2)/3-sqrt(2)/4 >= .69)
    F0 = 5+log(2)
    J = F0+1+log(3)
    J0 = 5.5+log(8)
    check("26 root", 12580*beta < 576*(F0+log(12580)) and 12584*beta > 576*(F0+log(12584)))
    check("26 sharper root", 12384*45/64 < 576*(F0+log(12384))
          and 12388*45/64 > 576*(F0+log(12388)))
    check("26 ceilings", 4*ceil(480*J) == 14964 and 4*ceil(4096*J) == 127664)
    check("26 multiplier", 1+log(1924*J0)/J0 < 2.264949 < 1920*beta/576)
    reject("26 printed product", 576*2264949 == 1304610760)
    check("26 corrected product", 576*2264949 == 1304610624
          and close(1920*beta, 1330.19336, 1e-5))
    c = pi*128*sqrt(2/3)/2
    tail = 625*exp(-c/4)/(1-(7/5)**4*exp(-2*c))
    check("26 shell", tail < 1e-15 < exp(-8*pi)/4 and 4/sqrt(128) < (2/3)**.25/2)
    check("26 packing", (1-2/pi**2)/2 > 1/3 and close(exp(-16*pi)/24, 6.16264e-24, 1e-29))
    check("26 matching", close((1-8/pi**2)*exp(-2*pi)/4, .00008843766700512913))
    reject("26 real dimension two", (1-2/pi)/2 > 1/3)


class Sextic(tuple):
    """Q[c,u] with c = 2 cos(2 pi/7), u = sqrt(5), basis 1,c,c²,u,uc,uc²."""

    def __new__(cls, a):
        return super().__new__(cls, map(F, a if isinstance(a, (list, tuple)) else [a]+[0]*5))

    def __add__(self, a):
        return Sextic([x+y for x, y in zip(self, Sextic(a))])

    __radd__ = __add__

    def __neg__(self):
        return Sextic([-x for x in self])

    def __sub__(self, a):
        return self+(-a)

    def __rsub__(self, a):
        return -self+a

    def __mul__(self, a):
        t = [F(0)]*10
        other = Sextic(a)
        for i, x in enumerate(self):
            for j, y in enumerate(other):
                k = 5*((i//3+j//3) % 2)+i % 3+j % 3
                t[k] += x*y*(5 if min(i, j) >= 3 else 1)
        for i in [9, 8, 4, 3]:
            t[i-1] -= t[i]
            t[i-2] += 2*t[i]
            t[i-3] += t[i]
        return Sextic(t[:3]+t[5:8])

    __rmul__ = __mul__

    def __pow__(self, n):
        return prod([self]*n, start=Sextic(1))

    def sigma(self):
        a, b, d, e, f, g = self
        # c -> c²-2, c² -> -c²-c+3, u -> -u
        return Sextic([a-2*b+3*d, -d, b-d, -e+2*f-3*g, g, -f+g])

    def __truediv__(self, a):
        z, w = Sextic(a), Sextic(1)
        for _ in range(5):
            z = z.sigma()
            w = w*z
        norm = w*a
        if any(norm[1:]) or not norm[0]:
            raise ArithmeticError("invalid sextic norm")
        return self*w*(1/norm[0])


def kernel37():
    c, u = Sextic([0, 1, 0, 0, 0, 0]), Sextic([0, 0, 0, 1, 0, 0])
    x = u*c+(3*u+5)*F(1, 2)
    a = (u-1)*F(1, 2)
    b = (5*(1+c+c*c)+u*(5+3*c-c*c))*F(1, 2)

    def disc(x):
        return 4*x**3+5*x*x-30*x+25

    check("27 real cyclotomic lift", disc(x) == b*b*(4-c*c)*(4-a*a) and any(disc(x)))
    vals = [x, (x**4+15*x*x-50*x+25)/disc(x)]
    for k in range(3, 20):
        z = vals[-1]
        vals.append((disc(z)+disc(x))/(2*(z-x)**2)-2*(z+x)-F(5, 2)-vals[-2])
    check("27 order 37", len(set(vals[:18])) == 18 and vals[17] == vals[18])
    check("27 Galois stable", x.sigma() == vals[7] and pow(8, 6, 37) == 36)
    reject("27 order 35", vals[16] == vals[17])
    t = [6*z*z+5*z-15 for z in vals[:18]]
    w = sum(disc(z)+v*z for v, z in zip(t, vals))
    check("27 Velu", -8-5*sum(t) == Sextic(-208083)
          and 6-5*sum(t)-7*w == Sextic(-36621194))


def s27():
    for a, q in product([0, 1], [2, 4, 8]):
        def conj(x, y):
            return ((x+a*y) % q, -y % q)

        def image(s, k):
            return {tuple((x+k*y) % q for x, y in zip(p, conj(*p))) for p in s}

        def eig(s, k):
            return {p for p in s if conj(*p) == tuple((k*x) % q for x in p)}

        def cyclic(s):
            return len(s) == max(q//gcd(x, y, q) for x, y in s)

        full = set(product(range(q), repeat=2))
        sub = [full, {(x, y) for x, y in full if y % 2 == 0},
               {(x, y) for x, y in full if (x-y) % 2 == 0 and not a} if not a
               else {(x, y) for x, y in full if (2*x+y) % q == 0}]
        for j, s in enumerate(sub):
            p, m = [(eig if a else image)(s, i) for i in [1, -1]]
            d = len(p)*len(m)//len(p & m)**2
            check(f"27 local {a} {q} {j}", {conj(*x) for x in s} == s
                  and cyclic(p) and cyclic(m) and len(p & m) <= 1+a
                  and len(s) <= 4*d <= 4*len(s) and (j or 4*d == len(s)))
        if not a:
            reject(f"27 split kernels cyclic {q}", cyclic(eig(full, 1)))
        else:
            reject(f"27 nonsplit direct {q}", len(eig(full, 1) & eig(full, -1)) == 1)
    check("27 j1", 1728*256 == 442368 and 442368 % 229 and all(x**3-4*x+1 for x in [-1, 1]))
    traces = {p: p-sum((y*y-x**3+4*x-1) % p == 0 for x, y in product(range(p), repeat=2))
              for p in [3, 5, 11, 17]}
    check("27 E1 traces", traces == {3: -3, 5: -3, 11: -3, 17: -7})
    for p, l, residue in zip([3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163],
                             [17, 3, 5, 3, 5, 3, 5, 11, 5, 11, 11],
                             [2, 2, 3, 8, 2, 14, 8, 2, 32, 32, 128]):
        check(f"27 no isogeny {p}", p != l and (traces[l]**2-4*l) % p == residue
              and pow(residue, (p-1)//2, p) == p-1)
    reject("27 improve factor", 4 <= F(399, 100))
    check("27 invariants", 4*(-25) == 5*25-(-15)**2
          and -25*(-25)-8*(-15)**3-27*25**2+9*5*(-15)*25 == -6125
          and (5**2+24*15)**3 == -6125*(-7*11**3))
    for p, trace, disc in [(3, -1, -11), (13, 2, -48)]:
        check(f"27 ordinary fields {p}", p-sum(
              (y*y+x*y+y-x**3-x*x+8*x-6) % p == 0
              for x, y in product(range(p), repeat=2)) == trace
              and trace % p and trace**2-4*p == disc)
    kernel37()
    check("27 rational bound", 37*4 == 148 and 163*4 == 652)
    check("27 compatible twist", all(x*x == 1 for x in [-1, 1]))
    reject("27 global sign", 4*4 % 15 != 1 or 4 in [1, 14])
    reject("27 two tilt", any(5*s % 8 == 1 for s in [1, -1]))
    check("27 local degree", all(sum(u % (3**max(a, b)) == 1 for u in range(3**(a+b)))
          == 3**min(a, b) for a, b in product([1, 2], repeat=2)))
    reject("27 endpoints force trivial abstract", all(4*x % 9 == x for x in range(9)))
    check("27 unipotent control", pow(4, 3, 9) == 1 and 4*3 % 9 == 3 and 4 % 3 == 1)
    check("27 two-adic twist line", (1+4, -4 % 8) == (5, 5*4 % 8))
    reject("27 singleton cubic", prod(list(primes(31))[1:]) <= 31**3)
    check("27 kappa", 4*11*13 <= 10**10 and 9 < log(4*11*13, 2) < 10)


def rho(G, s):
    return 3*s if 6*s <= G else G-F(G*G, 12*s)


def opt(G, s, u):
    """Global cost per counted place at height ratio u."""
    a = min(F(1), F(G, 6*s) if s else 1, 1/u if u else 1)
    return G*max(0, 1-a*u)+3*s*u*a*a


def s28():
    check("28 numerical wedge gain", min(8, 8-3) == 5 and min(0, 8-3) == 0)
    reject("28 exterior equality", 1+2 == 2*1)
    # P1 with three reduced marks, d*=1/4, n_i=1/4, x_i=1/5.
    check("28 H sharp", -2+3*F(3, 4) == F(1, 4)
          and -2+3*F(4, 5) == F(1, 4)+3*F(1, 20))
    reject("28 H omitted", -2+3*F(4, 5) <= 3*F(1, 20))
    check("28 zero H", -2+3*F(2, 3) == 0)
    for e, delta in [(1, 0), (2, 1), (2, 2), (3, 4)]:
        check(f"28 different {e} {delta}", F(1+delta, e) >= 1
              and ((1+delta == e) == (delta == e-1)))
    reject("28 double charge", F(2+1, 2) >= 2)
    check("28 specialization", 6 % 3 == 0 and 4*6//3 == 8)
    reject("28 rescaling", 4*(3-1) == 4*3)
    reject("28 uncapped", 2*(1-2)+3*F(1, 10)*2 == rho(2, F(1, 20)))
    check("28 cap example", 2*(1-5*F(1, 3))+15*F(1, 3)**2 == F(1, 3)
          and opt(2, 1, F(5)) == F(3, 5))
    reject("28 drop positive part", 2*(1-5*F(1, 3))+15*F(1, 3)**2 >= opt(2, 1, F(5)))
    check("28 bad prime chart", (7*7)**2 == 7**4 and len({j % 7 for j in range(5)}) == 5)
    check("28 breakpoint", rho(2, F(1, 3)) == 1 and rho(2, 0) == 0)
    for G, s in product([2, 4, 8], [F(0), F(1, 5), F(1, 3), F(1), F(5)]):
        xs = [F(i, 6) for i in range(37)]
        vals = [opt(G, s, x) for x in xs]
        check(f"28 Jensen {G} {s}", all(v == (rho(G, s/x) if x >= 1
              else G-x*(G-rho(G, s))) for x, v in zip(xs, vals))
              and all(v >= w for v, w in zip(vals, vals[1:]))
              and all(v+w >= 2*t for v, t, w in zip(vals, vals[1:], vals[2:])))
    for h in [1, 3, 7, 50, 301]:
        # One resolved count, one discarded, height 1+h retained.
        check(f"28 tail {h}", 2*opt(2, 1, F(1+h, 2)) <= 2+opt(2, 1, F(1+h))
              <= 2+rho(2, F(1)))
    check("28 ray", lcm(4//gcd(2, 4), 3//gcd(1, 3)) == 6
          and 6*(F(1, 3)+F(1, 2)) == 4//2+3)
    reject("28 single smoothing", F(1, 1+2) == F(1)+F(1, 2))
    check("28 primitive threshold", gcd(1, 8) == 1 and 1+8 == 8+1
          and 2*2*3 == F(4, 3)*9)
    reject("28 fixed weight tail", 3*(50-1)*F(1, 3)**2 <= 4)

    def f(x, y, m=5):
        return 2*(1-min(x, m*y))+3*(x*x+m*y*y)
    a, b = F(5, 18), F(1, 18)
    check("28 W2", f(a, b) == rho(2, F(6, 5)) == F(31, 18)
          and f(b, b) == F(35, 18) and f(b, b)-f(a, b) == F(2, 9))
    reject("28 one weight", max(f(a, b), f(b, a)) <= f(a, b))
    check("28 limit", all(2-rho(2, F(m+1, m)) == F(m, 3*(m+1))
          for m in [1, 5, 120, 10**9]) and 2-F(5, 3) == F(1, 3))
    pairs = []
    for d in range(2, 8):
        if 6 % (d-1):
            continue
        n = 6*d//(d-1)
        mu = n**3*prod(1-F(1, p*p) for p in primes(n) if n % p == 0)/2
        c, G, s = mu/n, n*n*(d-1), n*d
        kap = G*mu/12*(1+F(1, d))
        pairs.append((n, d))
        check(f"28 Livne {n}", all(G*(mu/6-c*x)+3*c*s*x*x-kap == 3*c*s*(x-1)**2
              for x in [F(0), F(3, 5), F(1)]))
        reject(f"28 total degree {n}", G*(mu/6-c-2)+3*c*s >= kap)
    check("28 equality list", pairs == [(12, 2), (9, 3), (8, 4), (7, 7)])
    reject("28 negative b", max(0, 12*F(3-6, 18)) == 12*F(3-6, 18))
    check("28 Livne low", 3*6*8-16*2*F(3, 2) == 96 and 96-16*2 == 64)


def radical(n):
    r, p = 1, 2
    while p*p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p += 1
    return r*n


def s30():
    rows = [
        (3, 125, 30, 16009, 2304000000, 4102915888729, 12327179666187,
         2.1994796329, 32.222269211085, 5.545177444480, 4.83),
        (1, 4374, 210, 19136251, 366196064062500, 7007620529504265221251,
         21022864518081308163753, 2.6416907101, 53.479339126555, 9.076808979352, 8.38),
        (2, 6436341, 15042, 41426498340967, 6864619059175240765615069476,
         71094282516587119232137218106715261011063, 213282847549816274648885056246270703588997,
         2.9528315616, 97.242879376016, 16.370618260206, 15.68)]
    check("30 third pair", 3**10*109 == 6436341 and 23**5 == 6436343)
    forms = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]]
    check("30 determinants", all(abs(determinant(forms[:i]+forms[i+1:])) == 1 for i in range(4)))
    for a, b, r, d, u, v, norm, ratio, cost, trivial, floor in rows:
        c = a+b
        X, Y, Z = a*a, a*b, b*c
        M = max(X, Y, Z)
        tag = f"30 {a} "
        check(tag+"slice", gcd(a, b) == gcd(X, Y, Z) == 1 and r == radical(a*b*c)
              and X+Y+Z == c*c and X*Z-X*Y-Y*Y == 0 and M <= c*c <= 4*M
              and F(X*Y*Z, M**3)*F(1, X*Y*Z*c*c) == F(1, M**3*c*c) <= F(1, M**4))
        check(tag+"arithmetic", d == X+Z and u == (a*b*c)**2 and v == d**3
              and gcd(u, v) == 1 and norm == 8*u+3*v and u*d**3 == v*Y*Y*(X+Y+Z))
        check(tag+"cost", close(log(8*norm), cost, 2e-12) and close(log(2*c), trivial, 2e-12)
              and log(8*norm) >= 6*log(b)+log(24) and abs(log(b)-floor) < .005
              and close(log(M)/(1+log(r)), ratio, 1.1e-10) and ratio > 2 and cost < 1024)
        t = F(b, a)
        orbit = {t, 1/t, -1-t, -1/(1+t), -t/(1+t), -(1+t)/t}
        check(tag+"orbit", len(orbit) == 6 and all(u*(1+x+x*x)**3 == v*x*x*(1+x)**2 for x in orbit))
        check(tag+"Mahler", prod(max(abs(x.numerator), x.denominator) for x in orbit)
              == b*b*c**4 <= 8*norm and b*X-a*Y == 0)
        reject(tag+"drop orbit coefficient", d**3 == v*Y*Y*(X+Y+Z))
    check("30 budget", 1477*log(2) < 1024 < 1478*log(2) and 2*1477+1 == 2955)
    reject("30 all support", 2955 <= 2*1477)
    reject("30 all six distinct", len({1, -2, F(-1, 2)}) == 6)
    reject("30 no entrance", log(2)/(1+log(2)) > 2)
    check("30 positive sharp normal", all(min(max(abs(b*t), abs(a*t+(a+b)*s), abs(a*s))
          for t, s in product(range(-4, 5), repeat=2) if t or s) == max(a, b)
          for a, b in [(1, 1), (3, 5), (8, 3), (3, 125)]))
    # Exact same support {2,3} for (1,2), (1,3).
    check("30 shared support", radical(1*2*3) == radical(1*3*4) and gcd(6, -6, 1) == 1)
    reject("30 two-point content", gcd(6, -6, 1) > 1)
    reject("30 boundary gain", F(2**4*3**2, 2**4*3**2) < 1)
    check("30 interpolation tight", len({1, F(1, 2)}) == 2
          and all(2*a*a-4*a*b+b*(a+b) == 0 for a, b in [(1, 1), (1, 2)]))
    for D, m in [(2, 1), (3, 4), (6, 2)]:
        var = sum((F(k, D-1)-F(1, 2))**2 for k in range(D))/(D*m)
        check(f"30 transport {D}", var*m*(D-1) == F(D+1, 12))
    for p in [2, 3, 5, 7]:
        q = p**2
        check(f"30 Frobenius {p}", all(comb(q, k) % p == 0 for k in range(1, q))
              and len(set(range(q)) | set(range(q, 2*q)) | set(range(2*q, 3*q))) == 3*q)
        reject(f"30 additive {p}", (2-2**p)//p == 0)
        check(f"30 jet {p}", [max(0, 2*d-4*p+1) for d in [2*p-1, 2*p]] == [0, 1])
    check("30 log bounds", F(56, 81) > F(2, 3) and F(52, 5)*F(2, 3) > 6 and
          F(48, 5)*F(4, 9)+F(178, 5)*F(2, 3)+F(48, 5)-25 == F(63, 5))
    check("30 SU boundary", all((9.6*r*log(r)+26*r+50)/(1+log(r)) < 20*r+30
          for r in [2, 30, 210, 15042, 10**20]))
    check("30 asymptotic endpoint", 2*3**2 == 18 and 4**3*4**2 == 1024)
    reject("30 missing coefficient", 2*3**2 <= 17)


def s29():
    T = F(0), F(0)
    multiples = [T]
    for j in range(2, 10):
        x, y = multiples[-1]
        slope = (3*x*x-1)/(2*y+1) if j == 2 else y/x
        z = slope**2-x
        multiples.append((z, -1-slope*z))
    check("29 additions", multiples == [T, (1, 0), (-1, -1), (2, -3), (F(1, 4), F(-5, 8)),
          (6, 14), (F(-5, 9), F(8, 27)), (F(21, 25), F(-69, 125)),
          (F(-20, 49), F(-435, 343))] and 64-27 == 37)
    for p, m, param in [(5, 8, F(35, 23)), (7, 9, F(-28, 87))]:
        x, y = multiples[m-1]
        check(f"29 order {p}", all(z.denominator % p for z, _ in multiples[:m-1])
              and x.denominator == p*p and -x/y == param and param.numerator % p**2 != 0)
        check(f"29 contact {p}", (8 % m == 0) != (9 % m == 0))
        reject(f"29 sum to gcd {p}", min(8 % m == 0, 9 % m == 0) > 0)
        for a in [1, 2]:
            for s in [1, 2]:
                Ds = [m*p**(s*max(0, j-a)) for j in range(1, 6)]
                val = sum(F(1, d) for d in Ds)+F(1, Ds[-1]*(p**s-1))
                check(f"29 Smith {p} {a} {s}", val == (a+F(1, p**s-1))/m
                      and (a+F(1, p*p-1))/m <= val <= (a+F(1, p-1))/m)
    check("29 cutoff", 4*8 == 32 and 35**2 < 16*9**2 == 36**2
          and close(log(5)/8+log(7)/9, .417391977838))
    reject("29 too small", 9**2 <= F(35**2, 16))
    check("29 extension degree", prod(p**4-p**i for p in [3, 5] for i in range(4))
          == 2815842631680000000)
    levels = [1, 1, 5, 25, 125]
    for n in [3, 4, 19, 20, 36, 100]:
        count = lambda arr: sum((F(1, s) for s in arr if 4*s <= n), F(0))
        m = count(levels)
        for ef in [[(2, 1)], [(1, 2), (3, 2)], [(2, 3), (4, 1), (1, 1)]]:
            degree = sum(e*f for e, f in ef)
            calc = sum(F(f, degree)*count([levels[j//e] for j in range(e*len(levels))])
                       for e, f in ef)
            check(f"29 base change {n} {degree}", calc == m)
        if m:
            reject(f"29 ignore e {n}", count(levels)/2 == m)
    check("29 N0", all(35 % p == 0 and 35 % (p*p) for p in [5, 7]))
    reject("29 unramified unchanged", any(
        sum(F(1, e) for _ in range(e) if e == 1) == 1 for e in [2, 3, 5]))
    check("29 contact positive", min(2, 3) == 2 and 4**2 == 16**2//16 and F(1, 4)*2 == F(1, 2))
    reject("29 contact automatic", 0+5-5 > 0)
    for u in [1, 2, 3, 11]:
        d = u*u*(u*u+2)
        check(f"29 scale {u}", F(1, u**4)*d == 1+F(2, u*u)
              and u**4+2*u*u == d and all((i*u)**2 == i*i*u*u for i in [2, 7]))
    check("29 N1 degrees", 1*(1+2) == 3 and 4*(4+2) == 24 and lcm(*range(1, 17)) == 720720)
    reject("29 strict at half automatic", F(1, 2)**2*2*2*(1+F(2, 11**2)) < 1)
    check("29 subcritical", F(1, 16)**4*2*24*(16**2+2*16) < 1)
    check("29 criterion constants", pi*(2*sqrt(2)/3-.5)/64 > 1/48
          and 1/(48*sqrt(1.5)) > 1/60 and 2+5+log(6) < 13*log(2))
    check("29 CB", all((isqrt(isqrt(D))+1)**4 > D for D in [1, 2, 15, 16, 17, 81, 256])
          and F(3**4, 4**3) == F(81, 64))
    for H, d, k in [(1, 1, 0), (3, 4, 1), (5, 72, .5), (300, 7, 2)]:
        Z = H/(2*d)**k
        F0 = H+5+log(2)
        J = F0+Z+log(2+1/Z)
        n = 4*ceil(J/Z)
        check(f"29 edge {d}", 4*J/Z <= n <= 8*J/Z and F0+log(n) <= 2*J
              and J <= (13+k)*H*log(2*d) and Z**2/(60*J) < Z)
    reject("29 cutoff notation", F(4**2, 16) == 4**2)


def extra25():
    group = [g for g in permutations(range(5)) if
             sum(x > y for i, x in enumerate(g) for y in g[i+1:]) % 2 == 0]
    def f(g):
        return int(g[0] == 0)-int(g[1] == 1)
    def ell(g, h):
        return sum(x == y for x, y in zip(g, h))-1
    check("25 fourth projector", sum(abs(f(g)) for g in group) == 18 and
          sum(f(g)*f(h)*ell(g, h) for g in group for h in group) == 270)
    for name, (t, x, y, z, w) in [("D19", (2, 1, 0, -1, 1)),
                                   ("B2c", (1, 1, 1, -1, 0))]:
        check("25 HU "+name, abs(x-y) <= x+y and 270*z == -270)
        reject("25 torus implies four "+name, 270*z >= 0)
    check("25 kernel degree", 2+3-4+5+2-2+6 == 12)
    check("25 support cutoff", 2*5+F(5-1, 2) <= 3*4*log(3))
    reject("25 all small B", 2*ceil(log(3))+F(ceil(log(3))-1, 2) <= 3*log(3))
    check("25 calibrated Abel", F(1)-F(1, 16*6) == F(95, 96)
          and F(95, 96)**2 == F(9025, 9216) > F(9, 10))
    check("25 all error rank one", 4*F(1, 16) == F(1, 4))
    check("25 doublet charge", 1+4*(-1)+3 == 0 and 2-2+2 == 2)
    reject("25 same split field", pow(73, 2, 5) == 1)
    check("25 projective frequency", F(20+24, 60) == F(11, 15) > max(F(1, 2), F(8, 12), F(8, 24)))
    xi = [1-a-b+w for a, b, w in [(3, 3, 5), (-1, -1, 1), (0, 0, -1),
                                   (0, 1, 0), (1, 0, 0)]]
    check("25 B2c class filter", xi == [0, 4, 0, 0, 0] and F(15*(1-1-1)*xi[1]**2, 60) == -4)
    reject("25 B2c squares", 15*(1-1-1)*xi[1]**2 >= 0)


def extra27():
    # Local matrix model for the real-place, non-totally-real construction.
    p, q = 5, 25
    H = {((1+p*i) % q, (s*(1-p*i)) % q) for i in range(p) for s in [1, -1]}
    U = {(a, b) for a, b in H if a*b % q == 1}
    fixed = {(x, y) for x, y in product(range(q), repeat=2)
             if all(((a-1)*x) % q == ((b-1)*y) % q == 0 for a, b in U)}
    check("27 mixed signature", len(H) == 10 and len(U) == 5
          and fixed == set(product(range(0, q, p), repeat=2)))
    reject("27 central mixed lifts", all(a == b == 1 for a, b in U))
    check("27 torsor inverse", all((1+p*i)*(1-p*i) % q == 1 for i in range(p)))
    check("27 same sign on middle", all(all(x == 1 for x in range(m*n)
          if x*x % (m*n) == 1 and x % m == 1 and x % n == 1)
          for m, n in [(3, 3), (3, 5), (5, 15)]))
    check("27 residual image", -35 % 5 == 0 and -35 % 25 != 0 and pow(-3, 2, 5) == 4
          and all(sum(j**r for j in range(5)) % 5 == 0 for r in range(3)))
    for n in range(2, 8):
        check(f"27 half twist {n}", all(x % 2**(n-1) in (1, 2**(n-1)-1)
              for x in range(2**n) if x*x % 2**n == 1))


def warm():
    p = 31
    gauss = 2-4-8+16
    c, d = [(11+i*5*gauss)*16 % p for i in [-1, 1]]
    def ind(x):
        return [2**j % p for j in range(5)].index(pow(x, 6, p))

    def add(P, Q, t):
        if P is None or Q is None:
            return Q if P is None else P
        x, y = P
        u, v = Q
        if x == u and (y+v+(1-t)*x-t) % p == 0:
            return None
        if x == u:
            m = (3*x*x-2*t*x-(1-t)*y)*pow(2*y+(1-t)*x-t, -1, p) % p
        else:
            m = (v-y)*pow(u-x, -1, p) % p
        z = (m*m+(1-t)*m+t-x-u) % p
        return z, (m*(x-z)-y-(1-t)*z+t) % p
    rows = []
    for t in [1, 3, 11]:
        pts = [(x, y) for x, y in product(range(p), repeat=2)
               if (y*y+(1-t)*x*y-t*y-x**3+t*x*x) % p == 0]+[None]
        fifths = [add(add(add(P, P, t), add(P, P, t), t), P, t) for P in pts]
        rows.append((ind((t-c)*(t-d)**4), ind(pow(t, -1, p)), len(pts),
                     fifths.count(None), (0, 0) in fifths))
        if t != 11:
            G = pts[fifths.index((0, 0))] if t == 1 else (0, 0)

            def mill(R):
                if R is None or R[0] in (0, t):
                    return 0
                x, y = R
                return y*y*(y-t*x)*pow(x-t, -2, p) % p

            indices = {ind(mill(add(R, G, t))*pow(mill(R), -1, p))
                       for R in pts if mill(R) and mill(add(R, G, t))}
            unit = len(pts)//(25 if t == 1 else 5)
            check(f"25 Miller quotient {t}", indices == ({3} if t == 1 else {1})
                  and all((3*j+unit) % 5 == 0 for j in indices))
    check("25 complementary indices", rows == [(3, 0, 25, 5, True), (3, 1, 35, 5, False),
                                                (0, 3, 25, 25, False)])
    reject("25 same index same second", rows[0][1] == rows[1][1])
    reject("25 group order implies divisible mark", rows[2][-1])


def sextic_qm(r, i):
    # Coefficients in descending order. The reduction at x=infinity uses the first.
    return [-4+4*r, 48*i, 84+36*r, -32*i, 84-36*r, 48*i, -4-4*r]


def qm_points(p, r, i):
    # Fp[sqrt(D)] via (a,b). Quadratic character in Fp² equals that of the norm.
    D = next(x for x in range(2, p) if pow(x, (p-1)//2, p) == p-1)
    char = [0]+[1 if pow(x, (p-1)//2, p) == 1 else -1 for x in range(1, p)]
    f = sextic_qm(r, i)
    n1, n2 = p+1+char[f[0] % p], p*p+1+char[f[0]**2 % p]
    for x, y in product(range(p), repeat=2):
        a, b = 0, 0
        for v in f:
            a, b = (a*x+D*b*y+v) % p, (b*x+a*y) % p
        n2 += char[(a*a-D*b*b) % p]
        if not y:
            n1 += char[a]
    return n1, n2


def extra29():
    for p, r, i, n1, n2, c, disc in [(73, 12, 27, 68, 5604, 3, -283),
                                     (97, 17, 22, 80, 9636, 9, -307)]:
        check(f"29 QM roots {p}", (r*r+2) % p == (i*i+1) % p == 0)
        check(f"29 QM counts {p}", qm_points(p, r, i) == (n1, n2)
              and n1 == p+1-2*c and n2 == p*p+1-2*(c*c-2*p) and c*c-4*p == disc)
    check("29 simple fields", {283, 307} <= set(primes(307)))
    vals = sextic_qm(7, 4)
    check("29 sign field", sum(x*77**j for j, x in enumerate(reversed(vals))) % 17 == 10
          and vals[-1] % 17 == 2 and pow(5, 8, 17) == 16)
    for p in [7, 11]:
        check(f"29 QM depth {p}", 48 % p and 77 % p == 0 and 77 % (p*p)
              and 15 % p and close((log(7)+log(11))/2, log(77)/2))
        reject(f"29 sign forced {p}", 2 % p == 0)
    # On a product take four of six odd translates. 0 is a label, 1-3 nonzero.
    def hits(x, y):
        return sum(x == 0 or y == j for j in [1, 2, 3])+sum(y == 0 or x == j for j in [1, 2, 3])
    check("29 full-level primes", all(p > 3 and (p*p-1) % 8 == 0
          and 77 % p == 0 and 48 % p != 0 for p in [7, 11]))
    check("29 product four", all((hits(x, y) >= 4) == (x == y == 0)
          for x, y in product(range(5), repeat=2)))
    reject("29 product three", hits(0, 1) < 3)
    check("29 theta line", -.5*log(1-(1+pi*sqrt(2/3)/4)*exp(-pi*sqrt(2/3)/4)) < .999)
    check("29 degree endpoint", all((2*F(b, a))**2*(8*a*a*b*d) == 32*b**3*d > 1
          for a, b, d in [(1, 1, 1), (2, 5, 3)]))
    # A nonzero 2-torsion point has at most 16 images forever.
    reject("29 exclude torsion at n=16", 2**4 > 16**2//16)


def extra26():
    m, L = 36/(5*pi), log(12*pi*pi)
    z = sqrt(m*L)
    check("26 tangent", .58 < .5+m/(2*z*(1+z)) < .580416
          and 3.05 < log(pi*sqrt(2/(1-(1+pi)*exp(-pi))))+log(1+z) < 3.050349)
    check("26 bump", close(-(1-6/pi**2)*log(1-exp(-2*pi))/2, .000366429091))
    # Unit square periods (1,0) and (0,1) pair to 1 in the ball of radius 2/sqrt(4).
    reject("26 isotropic if enlarged", 2*(.5**2) >= (2/sqrt(4))**2 or 1*1-0*0 == 0)
    check("26 collision sharp", sum(j for j in range(5) for _ in range(j+1))+5 == 45
          and 45/64 < 35/21**1.5*2 and 45/64 > 2*sqrt(2)/3-1/4)
    check("26 R5 gain", pi/8*(45/64-1/8)/8 == 37*pi/4096
          and 37*pi/4096/sqrt(1.5) > 1/44)
    check("26 alternate gain", all(pi/8*(45/64-1/x)/x/sqrt(1.5) > 1/29
          for x in [32/15, 64/15]) and 8/15 > .5)
    reject("26 extend below sixteen", 40/15**1.5 >= 45/64)


def extra30():
    loss = log(2)-2*log(3*sqrt(3)/pi)/3
    hs = [log(c) for c in range(2, 33) for a in range(1, c) if gcd(a, c) == 1]
    check("30 height list", len(hs) == 323 and close(sum(hs), 966.689419527739)
          and .3576881 < loss < .3576882 and sum(hs[:322])+161*loss < 1024)
    reject("30 323 positive", sum(hs)+162*loss <= 1024)
    check("30 rational margin", sum(ln_int(c) for c in range(2, 33)
          for a in range(1, c) if gcd(a, c) == 1)*10000 > 9666894*U
          and 9666894000+162*3576881 > 1024*10**7)
    check("30 unit constants", 7*log(2)+19*log(16*exp(1)) < 100)
    check("30 small prime price", 4*(log(16)+1)+log(60) < 20 and 1/60 < 1/3)
    check("30 new range", 20*exp(60)+100+9*log(1+3*log(2)*2**567) < 2**94*log(2)/3
          and 3*2**567-2**94 > 2**567)
    reject("30 printed linear term", F(53234, 4000) <= 13)
    reject("30 printed leading term", F(12, 10)*24 == F(192, 10))


def main():
    groups = [(s25, extra25, warm), (s26, extra26), (s27, extra27),
              (s28,), (s29, extra29), (s30, extra30)]
    for n, tests in enumerate(groups, 25):
        before = len(checks), len(mutations)
        for fn in tests:
            fn()
        print(f"S{n}  checks {len(checks)-before[0]}  rejected {len(mutations)-before[1]}")
    print(f"PASS  checks {len(checks)}  rejected {len(mutations)}")


if __name__ == "__main__":
    main()
