#!/usr/bin/env python3
"""Independent exact BIG8 checks. Run with --selftest, python-flint, SymPy and GP.

No input packet, precomputed continued fraction, floating point, network, or writes.
The CF proposal is untrusted. A single integer cylinder proves the entire prefix.
Printed digests hash decimal ASCII without a terminator. Controls change actual
input digits, polynomials, local corrections, or claimed certificate fields.
"""
import argparse
import ast
from fractions import Fraction as F
from hashlib import sha256
from math import comb, gcd, isqrt, prod
import subprocess
import sys

from flint import fmpz as Z
import sympy as sp

REJECTED = []
TEST = False


class Failed(Exception):
    pass


def require(label, ok):
    if not ok:
        raise Failed(label)


def reject(label, check, altered):
    if TEST:
        try:
            check(altered)
        except Failed as exc:
            if exc.args != (label,):
                raise
            REJECTED.append(label)
        else:
            raise Failed("mutation survived " + label)


def claim(label, derived, expected, altered):
    def check(c):
        require(label, derived == c)
    check(expected)
    reject(label, check, altered)


def pell():
    z = sp.Symbol("z")
    A, B, L = z*z+6*z+4, z*z+9*z+19, 2*z+11

    def hall(b):
        require("Hall", sp.expand(A**3-(z*z+1)*b*b+27*L) == 0)

    hall(B)
    reject("Hall", hall, B+1)
    claim("common c4", sp.expand(4*A-L*(2*z+1)), 5, 1)
    claim("Pell gcd", sp.expand(4*(z*z+1)-L*(2*z-11)), 125, 25)
    X, Y = sp.symbols("X Y")
    disc = -16*(4*(-3*X)**3+27*(-2*Y)**2)
    claim("discriminant", sp.expand(disc), 1728*(X**3-Y**2), 864*(X**3-Y**2))
    claim("j scale", F(144**3, -46656), -64, -32)
    claim("metric fiber", [F(2**g, 4**g) for g in range(1, 8)],
          [F(1, 2**g) for g in range(1, 8)], [F(1, 4**g) for g in range(1, 8)])
    claim("finite sign", -F(6+6, 12), -1, 1)
    for D, z, w, u, v, start in [(901, 30, 1, 1801, 60, 30), (5, 2, 1, 9, 4, 2)]:
        for i in range(50):
            require("norm", z*z-D*w*w == -1)
            if D == 901:
                require("growth", z >= start*3601**i and z % 30 == 0)
            if D == 901 or (2*i+1) % 80 == 15:
                L, A = 2*z+11, z*z+6*z+4
                require("bad factors", gcd(L, 30*D*A) == 1)
                require("shape", 27*L*z**5 <= 81*A**3 and 27*L*z**5*2048 >= 27*A**3)
            z, w = u*z+D*v*w, v*z+u*w

    def phi(e, n):
        # Basis 1, phi. For negative exponents phi^-1 = phi - 1.
        def mul(x, y):
            a, b = x
            c, d = y
            return (a*c+b*d) % n, (a*d+b*c+b*d) % n
        p = (0, 1) if e >= 0 else (-1, 1)
        e, value = abs(e), (1, 0)
        while e:
            if e & 1:
                value = mul(value, p)
            p = mul(p, p)
            e //= 2
        return value

    def H(e, n):
        a, b = phi(e, n)
        return (2*a+b+11) % n

    claim("phi 7", phi(8, 7), (6, 0), (1, 0))
    claim("phi 11", phi(10, 11), (1, 0), (10, 0))
    claim("lift generator", pow(11, 6, 49), 15, 1)
    claim("negative trace", H(-5, 1000), 0, 22)
    j = 0
    for ell in range(1, 25):
        q = 7**ell
        candidates = [j+i*(q//7) for i in range(7)
                      if (29*pow(11, 6*(j+i*(q//7)), 7*q)-1) % (7*q) == 0]
        require("unique lift", len(candidates) == 1)
        j = candidates[0]
        m = (290*pow(11, 6*j, 16*q*7)-5) % (16*q*7)
        require("trace 7", H(m, 49*q) == 0)
    for j in range(41):
        m = 290*11**(6*j)-5
        require("trace 11", H(m, 11**(6*j+1)) == 0)
        require("fixed support", m % 48 == 45 and m % 20 == 5 and gcd(H(m, 30), 30) == 1)
        require("exact v11", H(m, 11**(6*j+2)) != 0)
        u, v = (m+5)//2, (m-5)//2
        e, w = 1, v
        while w % 7 == 0:
            e, w = e+1, w//7
        require("exact v7", H(m, 7**e) == 0 and H(m, 7**(e+1)) != 0)
        n = 30*7**(e+1)*11**(6*j+2)
        require("Lucas product", (H(u, n)-11)*(H(v, n)-11) % n == H(m, n))
    n = 1 << 400
    L, M = H(145, n)-11, H(140, n)-11
    claim("Lucas sign", L*M, H(285, n), H(285, n)-22)
    claim("Lucas gcd", gcd(L, M), 1, 11)
    claim("coprime local split", (gcd(L, 77), gcd(M, 77)), (11, 7), (7, 11))
    claim("offset", H(290*11**6-5, 121), 0, H(290*11**6+5, 121))
    print("Pell: two recurrences, local identities, 24 successive lifts and 41 trace tests")


def fields():
    x, t = sp.symbols("x t")
    P, Q = x**5-10*x**3-5*x**2+10*x+3, -(x+1)*(x**3-3*x+1)
    R = x**4+x**3+x+4
    D = 27*t**4-108*t**3+945*t**2-1725*t+6625
    f = P-t*Q
    claim("critical", sp.expand(P*Q.diff(x)-Q*P.diff(x)), sp.expand(R**2), -sp.expand(R**2))
    claim("disc f", sp.discriminant(f, x), sp.expand(D**2), D)
    claim("branch resultant", sp.resultant(R, f, x), 57*D, 19*D)
    claim("pole resultant", sp.resultant(P, Q, x), -57**2, 57**2)
    claim("critical discriminant", sp.discriminant(R, x), 3**3*5**2*19, 3**3*5*19)
    claim("branch discriminant", sp.discriminant(D, t), 3**9*5**10*19**3, 3**9*5**10*19**2)
    require("positive", sp.Poly(R, x).count_roots(-sp.oo, sp.oo) == 0)
    claim("cubic norm", sp.resultant(x**3-3*x+1, sp.rem(P, x**3-3*x+1, x), x), -1083, -57**2)
    claim("unit budget", 15+2*(15+3+5), 61, 57)
    claim("wild conductor", F(20-2)+F(20-4, 2), 26, 24)
    claim("tame conductor", (20-2)*2//3, 12, 10)
    for s in range(125):
        a = int(D.subs(t, s))
        if s % 5 == 0:
            e = 5 if s % 25 == 5 else 3
            require("5 branch", a % (5**e) == 0 and a % (5**(e+1)) != 0)
    for s in range(361):
        a = int(D.subs(t, s))
        e = 3 if s == 256 else 2 if s % 19 == 9 else 0
        require("19 branch", a % (19**e) == 0 and a % (19**(e+1)) != 0)
    cases = [1, 105, 0, 163, 8105, 885, 11, 200, 2, 607]
    gp = """P=x^5-10*x^3-5*x^2+10*x+3;Q=-(x+1)*(x^3-3*x+1);
M=%s;
for(j=1,#M,m=M[j];f=P-6*m*Q;k=nfdisc(f);G=select(z->poldegree(z)==20,polcompositum(f,f));print([m,polsturm(f),#G,k,nfdisc(G[1])]))
""" % cases
    res = subprocess.run(["gp", "-q", "-f"], input=gp, text=True,
                         capture_output=True, check=True, timeout=120)
    require("GP stderr", not res.stderr)
    rows = [ast.literal_eval(line) for line in res.stdout.splitlines()]
    require("GP rows", [r[0] for r in rows] == cases)
    ratios = []
    for m, real, count, k, l in rows:
        require("degree 20", (real, count) == (5, 1))
        factors = sp.factorint(int(D.subs(t, 6*m)))
        v5 = 2 if m % 125 == 105 else 6 if m % 5 == 0 else 2*int(factors.get(5, 0) % 3 != 0)
        pred = 5**v5*19**(2*int(m % 19 == 11))
        pred *= prod(p**2 for p, e in factors.items() if p not in (5, 19) and e % 3)
        require("field index", k == pred)
        u = 2 if m % 125 == 105 else 10 if m % 5 == 0 else 0
        v = 2 if m % 361 == 163 else 0
        require("quotient", k**6 == 5**u*19**v*l)
        ratios.append(k**6//l)
    claim("six CRT classes", ratios[:6], [1, 25, 5**10, 361, 9025, 361*5**10], [1]*6)
    claim("41959", rows[0][3:], [41959**2, 41959**12], [41959**2, 41959**10])
    claim("index at 7", [rows[i][3] % 7 == 0 for i in (6, 7)], [True, False], [True]*2)
    claim("index at 11", [rows[i][3] % 11 == 0 for i in (8, 9)], [True, False], [False]*2)
    print("A5: discriminants by GP for", cases, "six ratios", ratios[:6])


def polynomials():
    for s in range(1, 51):
        for r, d in [(3, 12*s), (7, 12*s), (2, max(s*s, 16)), (2, max(s*s, 16)+17)]:
            n = sum(d-i+1 for i in range(s))
            S = n*(n-1)//2
            W = sum(F(i*(d-i+1))+F(s*(d-i)*(d-i+1), 2*r) for i in range(s))
            require("basis", n == s*d+1-(s-1)*(s-2)//2 and max(r, s)*d >= n-1)
            if r > 2:
                require("fixed degree", 0 < W/S < F(1, 2))
            elif s > 1:
                require("excess", 48*(W-S*F(1, 2)) == s*(s-1)*(12*d+s*s-9*s+14))
                require("growing degree", F(1, 20*d) <= W/S-F(1, 2) <= F(4, d))
                require("Cauchy", s*d*n <= 4*S)
            else:
                require("harmonic", 2*W == S)
    claim("jet constant", 2*3**4*4, 648, 324)
    claim("weight endpoint", sum(F(b, 2) for b in range(17)), 68, 67)
    # An actual masked AP and a translated-power exception beyond the binomials.
    for s in range(1, 8):
        for y in range(-37, 38):
            k = (y**s+1)-y**s
            require("progression", k*k*(k*k-3*y) == 1-3*y)
    for y in range(-20, 21):
        G = (y*y+1)**3-2
        k = (y*y+1)**3-G
        require("exceptional shift", k*k*(k*k-3*y) == 16-12*y)
    # Sieve local support sanity on a nonsingular cubic shift.
    p = 1009
    allowed = {pow(x, 3, p) for x in range(p)}
    hits = sum((y**3+1) % p in allowed for y in range(p))
    require("Weil", abs(3*hits-p) <= 4*isqrt(p)+9)
    claim("cube residues", len(allowed), 337, 505)
    x, y = sp.symbols("x y")
    Q = 3*x*x-7*x*y+2*y*y
    claim("translation", sp.expand(Q.subs({x: x+1, y: y-2})-Q),
          20*x-15*y+25, 20*x-15*y)
    print("masks: 200 degree checks, AP controls and sieve residue test", hits)


def arrows():
    def exponent(r):
        return (16*(2*r+2))**(3*r+70)*2**14
    claim("subspace r=3", exponent(3), 2**567, 2**566)
    require("subspace r=2", exponent(2) == 96**76*2**14 < 2**546)
    require("descent", 32*2052 < 2**17 and 17+exponent(3) < 2**570)
    claim("denominator budget", 3+2*sum(4**r*(r+1)**2 for r in (2, 3)), 2339, 2051)
    for h in range(2, 84):
        for n in range(41):
            q = (h-1)**2*(n+1)
            require("strict bottleneck", F((h-1)**2, q) == F(1, n+1))
            require("tower gap", h**4*(n+1)**2 >= q*q+h)
    claim("three sets", (7-1)**2*11, 396, (7-1)*11)
    for a in range(1, 49):
        for b in range(1, 49):
            if gcd(a, b) != 1:
                continue
            c = a+b
            den = [a**6, b**6, -c**6, a**6]
            terms = [F(x**7, d) for x, d in zip([a, b, c, 0], den)]
            require("planes", sum(terms) == 0 and
                    all(u+v != 0 for j, u in enumerate(terms) for v in terms[:j]))
            require("inverse height", max(map(abs, den)) == c**6 and gcd(*den) == 1)
    claim("net exponent", 7-6, 1, 7)
    # Explicit rational-field box violating both strict alternatives at N.
    P, D, n = 10000, 9, 19
    s = int(sp.primepi(P))
    m, N = 0, 1
    while N < (D+1)**s:
        N *= P
        m += 1
    size = comb(s, m)
    require("sum box", size <= N and (2**(n+1))*N < size**(n+1))
    require("product box", N*(D+2)**(s*(n+1)) < (size*(D+1)**s)**(n+1))
    claim("box dimensions", (s, m), (1229, 308), (1229, 307))
    print("arrows: finite parameter budgets and rational box N=10^", 4*m)


def atan(p, q, bits, div):
    # Binary split. Segment relative to its first geometric power.
    require("remainder", (p*p << div) < q*q)
    x, y = Z(-p*p), Z(q*q)

    def bs(i, n):
        if n == 1:
            return Z(1), Z(2*i+1)
        m = n//2
        a, b = bs(i, m)
        c, d = bs(i+m, n-m)
        return a*d*y**(n-m)+c*b*x**m, b*d

    n = bits//div+4
    a, b = bs(0, n)
    t = ((p*a) << bits)//(q*b*y**(n-1))
    return t-1, t+2


def propose(u, v):
    n = v.bit_length()
    if n < 2000:
        x, y, z, w, a = 1, 0, 0, 1, []
        while v.bit_length() > n//2+64:
            j, rem = divmod(u, v)
            u, v = v, rem
            a.append(int(j))
            x, y, z, w = j*x+y, x, j*z+w, z
        return a, x, y, z, w
    a, x, y, z, w = propose(u >> (n//2), v >> (n//2))
    U, V = u*w-v*y, v*x-u*z
    if len(a) % 2:
        U, V = -U, -V
    require("proposal", 0 < V < U)
    shift = max(0, n//2*2-V.bit_length()-10)
    b, r, s, t, k = propose(U >> shift, V >> shift)
    return a+b, x*r+y*t, x*s+y*k, z*r+w*t, z*s+w*k


def product(a, i, j):
    if j-i < 80:
        x, y, z, w = Z(1), Z(0), Z(0), Z(1)
        for k in range(i, j):
            v = a[k]
            x, y, z, w = x*v+y, x, z*v+w, z
        return x, y, z, w
    k = (i+j)//2
    x, y, z, w = product(a, i, k)
    r, s, t, u = product(a, k, j)
    return x*r+y*t, x*s+y*u, z*r+w*t, z*s+w*u


PI0 = F(314159265358979323846, 10**20)
PI1 = PI0+F(1, 10**20)


def digest(n):
    return sha256(str(n).encode("ascii")).hexdigest()


def digits(bits):
    A, B, C = [atan(p, q, bits, d) for p, q, d in [(1, 5, 4), (1, 239, 14), (2, 11, 4)]]
    lo, hi = 16*A[0]-4*B[1], 16*A[1]-4*B[0]
    require("pi lower", PI0.numerator << bits < lo*PI0.denominator)
    require("pi upper", PI1.numerator << bits > hi*PI1.denominator)
    u, v = lo-2*C[1], 6*hi
    U, V = hi-2*C[0], 6*lo
    require("tau", u > 0 and u*V < U*v and U < V)
    a = propose(u, v)[0][:-120]

    def cylinder(b):
        require("digits", b[0] == 0 and min(b[1:]) >= 1)
        x, y, z, w = product(b, 0, len(b))
        require("unimodular", x*w-y*z == (-1)**len(b))
        for i, j in [(u, v), (U, V)]:
            require("cylinder", (i*z-j*x)*(i*(z+w)-j*(x+y)) < 0)
        return z

    z = cylinder(a)
    reject("digits", cylinder, [0, 0]+a[2:8])
    reject("cylinder", cylinder, a[:4806]+[a[4806]+1])
    claim("prefix", len(a), 1460647, 1460648)
    claim("denominator SHA", digest(z),
          "cc37198d6e1644b782bd59327e3bf2e47bda7a1e633fd744b9de8a7dda2902ac", digest(z-1))
    print("CF:", bits, "bits,", len(a), "digits, last denominator decimal length", len(str(z)))
    return a


def interval(u):
    x, y, z, w = product(u, 0, len(u))
    return sorted((F(int(x), int(z)), F(int(x+y), int(z+w))))


def direct(a, n):
    x, y, out = 1, 0, []
    for j in range(1, n+1):
        x, y = 2*x-y, x+2*y
        out.append(2*y*(a*j*y+x))
    return out


REC = [-15625, 13750, -5775, 1460, -231, 22]


def height(a):
    return max(map(abs, REC+direct(a, 6)))


def records(a):
    X = sp.Symbol("X")
    poly = (X-5)**2*(X**2-6*X+25)**2
    coeff = [-int(sp.expand(poly).coeff(X, i)) for i in range(6)]
    claim("characteristic", coeff, REC, REC[::-1])
    for b in (1, 2, 335, 208572):
        row = direct(b, 51)
        require("recurrence", all(sum(c*u for c, u in zip(REC, row[j:j+6])) == row[j+6]
                                  for j in range(len(row)-6)))
        require("initial", row[:6] == [2*b+4, 64*b+24, 726*b+44, 4608*b-336,
                                       16810*b-3116, 23232*b-10296])
    claim("small height", height(1), 15625, 23232-10296)
    claim("height 335", height(335), 7772424, 7772425)
    claim("height 208572", height(208572), 4845534408, 4845534407)
    q7 = int(product(a, 0, 8)[2])
    claim("q7", q7, 2690, 2689)
    early = direct(1, q7)
    require("early terms", min(early[:-1]) > 0 and early[-1] < 0)
    require("Fibonacci bound", product(a, 0, 33)[2]**2 >= 2**31)
    best, out, tested = 0, [], 0
    for j in range(7, len(a)-35, 2):
        if (a[j+1]+2)*PI0.denominator <= (best+1)*PI0.numerator:
            continue
        x, y = interval(a[j+1:j+34])
        r, s = interval([0]+a[max(1, j-32):j+1][::-1])
        lower = (x+r)/PI1-F(4, q7**2 if j <= 32 else 2**31)
        upper = (y+s)/PI0
        require("separated floors", lower//1 == upper//1)
        tested += 1
        if lower//1 > best:
            out.append((j, best+1, lower//1))
            best = lower//1
    expected = [(7, 1, 1), (35, 2, 5), (61, 6, 7), (95, 8, 8), (143, 9, 63),
                (263, 64, 112), (1001, 113, 125), (1671, 126, 140), (2685, 141, 334),
                (4805, 335, 37204), (399847, 37205, 41289), (400197, 41290, 139244),
                (625323, 139245, 208571), (924061, 208572, 614408)]
    claim("records", out, expected, expected[:9]+expected[10:])
    claim("threshold 4805", out[9], (4805, 335, 37204), (4805, 334, 37204))
    claim("threshold 924061", out[-1], (924061, 208572, 614408), (924061, 208572, 614409))
    print("CF floors", tested, "record blocks", out)
    data = [
        (4805, 2450, "0e8995edb0f2dbc8491c2c2d081f2a97760c043852e185597535bdf9048ca71e",
         [(335, 355), (37204, 274)]),
        (399847, 205975, "ef91385204faeef311736143b8e1d60281105a7c3ddd8726d14dff6724a48a7f",
         [(37205, 23048)]),
        (400197, 206146, "d5a57222b4122a4bd45870ba426929a3c5644dca7f5832ac14d9a1ab5d0873d9",
         [(41290, 22951), (100000, 22009)]),
        (625323, 322116, "25d22f3062eb5d245faa39ec0c44ed01baf45aeaf6b0a1d832dac2548ea11461",
         [(139245, 33871), (200000, 33320)]),
        (924061, 476082, "c2167fe25de57e099c06ec06c267ddb27edc39ace16605c1731409354b269c50",
         [(208572, 49154), (500000, 47300)])]
    for j, size, sha, checks in data:
        m = product(a, 0, j+1)[2]-1
        require("decimal size", len(str(m)) == size)
        claim("zero-based "+str(j), digest(m), sha, digest(m+1))
        for b, e in checks:
            require("block membership", any(k == j and lo <= b <= hi for k, lo, hi in out))
            h = Z(height(b))

            def power(t):
                require("strict power "+str(b), h**t < m < h**(t+1))

            power(e)
            reject("strict power "+str(b), power, e+1)
        print(j, size, sha, checks)


def main():
    global TEST
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true", help="also run adversarial controls")
    TEST = parser.parse_args().selftest
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(10000000)
    pell()
    fields()
    polynomials()
    arrows()
    records(digits(5000000))
    if TEST:
        require("independent controls", len(set(REJECTED)) == len(REJECTED) >= 25)
        print("Rejected", len(REJECTED), "distinct controls:", ", ".join(REJECTED))
    print("PASS")


if __name__ == "__main__":
    main()
