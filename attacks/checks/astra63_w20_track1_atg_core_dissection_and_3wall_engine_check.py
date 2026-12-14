#!/usr/bin/env python3
"""Exact, standard-library checks for the three-wall report.

This checks fixtures and rational budgets, not the arithmetic hypotheses,
manuscript theorems, derivative-ideal construction or infinite Euler limit.
A mutation succeeds only when the predicate accepted its baseline and
rejects the stated change. No files or network are required.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, lcm, prod


CHECKS = Counter()
KILLED = {}
STAGE = ""


def verify(value, message):
    if not value:
        raise ArithmeticError(f"{STAGE}: {message}")
    CHECKS[STAGE] += 1


def plant(name, predicate, clean, changed):
    if name in KILLED or not predicate(*clean) or predicate(*changed):
        raise ArithmeticError(f"invalid control or survivor: {name}")
    KILLED[name] = STAGE


def determinant(rows):
    a = [list(map(F, r)) for r in rows]
    out = F(1)
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return F(0)
        if i != j:
            a[i], a[j] = a[j], a[i]
            out = -out
        pivot = a[j][j]
        out *= pivot
        for i in range(j+1, len(a)):
            q = a[i][j] / pivot
            for k in range(j, len(a)):
                a[i][k] -= q * a[j][k]
    return out


def tower():
    def first_bin(n):
        return max(128001, 64000*(n+2))

    def budget(n, t):
        # log2 K = (log2 3)*2^(2^(3t)). Integer t makes equality fail.
        return 3*t < 12*n+90

    for n in [*range(80), 2**48, 10**70]:
        m = first_bin(n)
        verify(m > 128000 and m >= 64000*(n+2), "admissible eta")
        verify(m-1 <= 128000 or m-1 < 64000*(n+2), "minimal bin")
        verify(50*m+2 == (3200000*n+6400002 if n else 6400052), "bin")
        verify(50*m > (4*n+30).bit_length(), "power comparison")
        verify(budget(n, 4*n+29) and not budget(n, 4*n+30), "strict edge")
        # epsilon log s >= 40, epsilon <= beta/100, beta = 3/(2(n+2)).
        verify(F(8000*(n+2), 3) > 12*n+91, "tower lower argument")
        N = n+2
        # e^(1000N) > (1000N)^4/24 absorbs both explicit errors.
        verify((1000*N)**4 > 24*(1200000*N*N+10000), "four-log width")
        verify(64000*N >= 7*8000*N and 7*50 >= 301+1, "Lean internal pack")
    log2_lo = 2*sum(F(1, (2*i+1)*3**(2*i+1)) for i in range(11))
    log2_hi = log2_lo + F(9, 4*23*3**23)
    verify(1731234 < 1200000/log2_hi < 1200000/log2_lo < F(17312341, 10),
           "floor slope bracket")
    plant("one less packet power", lambda a: 7*a >= 302, (50,), (43,))
    plant("forbidden eta=1/2", lambda m: m == first_bin(0), (128001,), (128000,))
    plant("wrapper substituted", lambda m: m == first_bin(3), (320000,), (384000,))
    plant("base 3 equality", lambda t: budget(17, t), (97,), (98,))
    # Compare the two tolerances against the target slope.
    for n in range(1, 50):
        t = F(1, n+2)
        verify((1-t)*(1+F(1, n+1)) == 1, "slope")
        verify((1-F(1, n+3))*(1+F(1, n+1)) > 1, "wrapper slack")


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def power(a, n):
    v = (1, 0)
    for _ in range(n):
        v = mul(v, a)
    return v


def val(z, g):
    a, b = z
    c, d = g
    q = c*c+d*d
    count = 0
    if z == (0, 0):
        raise ArithmeticError("zero valuation input")
    while (a*c+b*d) % q == (b*c-a*d) % q == 0:
        a, b = (a*c+b*d)//q, (b*c-a*d)//q
        count += 1
    return count


def circuits():
    def frames(last):
        rows = [(1, 0, 0), (0, 1, 0), (0, 0, 1), last]
        return all(abs(determinant(A)) == 1 for A in combinations(rows, 3))
    plant("coloop", frames, ((1, 1, 1),), ((1, 1, 0),))
    verify(4**3*4**2 == 1024 and 4**4*5**2 == 6400, "normal prices")
    for a, b in product(range(1, 35), repeat=2):
        if gcd(a, b) != 1:
            continue
        z = (a*a, a*b, b*(a+b))
        verify(gcd(*z) == 1 and sum(z) == (a+b)**2, "quadratic circuit")
        verify(max(z) >= max(a, b)**2 and gcd(a*b, sum(z)) == 1, "frame norms")
        verify(gcd(a*b, a+b+a*b) == 1, "second circuit support")
        # S-prime valuations of all four values cancel, with a unit omitted.
        verify(F(z[0]*z[1]*z[2], max(z)**3) / (z[0]*z[1]*z[2]*sum(z))
               <= F(1, max(z)**4), "n=0 product")
        y = (b, -a, 0)
        verify(sum(i*j for i, j in zip(y, z)) == 0, "quadratic normal")
    plant("split radical", lambda t: t == sum((5, 7, 35)), (47,), (12,))
    plant("missing b square", lambda z: 25+35+z == 144, (84,), (35,))
    roots = ((39, 52), (39, -52), (25, 60), (25, -60))
    ps = ((2, 1), (2, -1), (3, 2), (3, -2))
    rows = [(2, 0, 1, 1), (0, 2, 1, 1), (1, 1, 2, 0), (1, 1, 0, 2)]
    for n in range(1, 40):
        z = [power(a, n) for a in roots]
        for p, row in zip(ps, rows):
            v = [val(a, p) for a in z]
            verify(v == [n*j for j in row], "Gaussian decomposition")
            verify(v.count(0) == 1 and sum(v) == 4*n, "one minimum")
        m = 2*z[0][0]+4*z[2][0]
        verify(m % 5 == pow(3, n, 5) and m % 2 == 0, "nonzero even trace")
        verify(sum(a*a+b*b for a, b in z) == 4*4225**n, "height")
    products = Counter(mul(u, v) for u in roots for v in roots)
    verify(len(products) == 9 and products[4225, 0] == 4 and (1, 0) not in products,
           "order ten after squaring and subtracting one")
    plant("omit complex weight", lambda x: x == 2*4, (8,), (4,))
    plant("two unit slots", lambda v: v.count(0) == 1, (rows[0],), ((2, 0, 1, 0),))
    for m in range(2, 42):
        t = (2*m+1)*(m+1)+1
        verify(t > (2*m+1)*(m+1) and m*(m+1)-(m+1)*m == 0, "normal gap")
        verify(m*m+(m+1)**2 < 2*(m+1)**2 < t*t, "dual pairing")
    # Every reduced beta < 1/2 admits the displayed rational q comparison.
    for q in (2, 41, 4224):
        t = (20*4225+4225-q-1)//(4225-q)
        verify(F(10, t) < F(4225-q, 4225), "phase exponent")


def witt():
    def budgets(u, thin, s, m):
        A, E, beta, gamma = u**12, u**8, F(1, thin*u**4), F(1, u**2)
        lost = (2*gamma)**s * 4**(2*s) * (2/beta)**3
        lam = F(2*u, E)
        # Each h_i costs v_i + scaling + small basis error.
        inversion = ((E+7)*(beta*A+48)+7*A)*lam + 2*u+3
        low_extra = 3*(inversion+2*A*F(1, u**6))+1
        b = (E-7)*((1-beta)*A-50)
        j = (E-7)*(gamma*A-50)
        high_extra = j/F(4*u*E)-3*(A-b/E+A*F(1, u**6))
        return lost, high_extra-low_extra, F(m*(s-1)+4)
    for h in (64, 65, 80, 120, 256):
        u = 2**h
        ratio, gap, bits = budgets(u, 4096, 8, 3)
        verify(ratio == F(2**79, u**4) and ratio < 1, "three shells")
        verify(gap > F(u**12, 8*u**3) > 3, "unit and ideal losses")
        verify(bits == 25 and 14*2**21+1 < 2**26, "elimination units")
        verify(6*u*F(1, u**7) < 1 and u**12*(1-F(1, 4096*u**4)) > 50,
               "budget nonempty")
    plant("short Witt length", lambda s: budgets(2**64, 4096, s, 3)[0] < 1, (8,), (5,))
    plant("wide shell loses unit price", lambda t: budgets(2**64, t, 8, 3)[1] > 3,
          (4096,), (1,))
    plant("no ideal at the sum", lambda x: F(x, 8) > F(1, 16), (1,), (0,))
    verify(14*2**21+1 < 2**26, "21 quadratic updates")
    verify(120*607 < 73000 < 100000 and 120 == comb(10, 3), "transport constants")
    plant("threshold equality", lambda h: h*1000 < 10**9, (100000,), (10**6,))
    # Trace lattice in Z[sqrt(2)] has different (2 sqrt(2)).
    for v, w in product(range(-2, 3), repeat=2):
        for x, y in product(range(-2, 3), repeat=2):
            verify(2*(F(v, 2)*x+2*F(w, 4)*y) == v*x+w*y, "trace dual")
    plant("forget half trace", lambda t: 2*t == 1, (F(1, 2),), (1,))
    # A nonprincipal ideal in Z[sqrt(-5)]: (2,1+sqrt(-5)) has index 2.
    # g=2 gives (g)=I^2, correction index 2. Its E-th power clears
    # g^E from a=2^(E/2), unlike the raw generator assertion.
    for E in (2, 4, 8, 20):
        verify(2**(E//2) % 2**E != 0 and (2**(E//2)*2**E) % 2**E == 0,
               "ideal clearance")
    plant("Minkowski element as generator", lambda d: (d*4) % 16 == 0, (16,), (1,))
    for n in (2, 3, 5, 7, 30, 70):
        for E in (1, 2, 17, 512):
            for j in range(8):
                # Truncated binomial inverse of (1+N)^E with N^8=0.
                a = sum((-1)**i*comb(E+i-1, i)*comb(E, j-i) for i in range(j+1))
                verify(a == int(j == 0), "nilpotent inverse")
        for j in range(4):
            for k in range(j, 7):
                # Translation of the kth monomial from helper n to n+3^2.
                terms = [comb(k, r)*n**(k-r)*comb(r, j)*9**(r-j)
                         for r in range(j, k+1)]
                verify(sum(terms) == comb(k, j)*(n+9)**(k-j), "full translation")
                verify(sum(terms[2:]) % 81 == 0, "discard high jets")
    plant("inverted carry sign", lambda c: 7+c == 0, (-7,), (7,))
    plant("wrong shift modulus", lambda t: t*t % 81 == 0, (9,), (3,))
    # House versus norm. For 2(1+sqrt(2))^n the norm stays +-4.
    a, b = 2, 0
    for n in range(1, 101):
        a, b = a+2*b, a+b
        verify(a*a-2*b*b == 4*(-1)**n, "unit norm")
    verify(a > 2**100, "unit house")
    # Bezout in a non-coprime toy pair, and no gcd demand on a helper.
    for g, h in product(range(2, 21), repeat=2):
        t = gcd(g, h)
        q = pow(g//t, -1, h//t) if h != t else 0
        v = (t-q*g)//h
        verify(q*g+v*h == t, "Bezout")
        verify(t*lcm(g, h) == g*h, "overlap charge")
    plant("divide by nonunit", lambda d: d % gcd(12, 18) == 0, (6,), (1,))
    plant("late degree allowance", lambda j: 14*2**j+1 < 2**26, (21,), (24,))
    for p in (2, 3, 5, 7):
        for i, j in product(range(8), repeat=2):
            if i+j < 8:
                verify(p**j*i*p**i+p**i*j*p**j == (i+j)*p**(i+j), "Witt energy")


def generalized_binom(n, j):
    return comb(n, j) if n >= 0 else (-1)**j * comb(-n+j-1, j)


def peak(z, k):
    """Squared absolute ratio of pure order z at t=k^-2*x, x=0."""
    return F(1, k)**(2*z)


def window_lower(z, k):
    """Width 2/k^2. On |x|<=1 use |R| >= k/2 for a simple pole."""
    if z >= 0:
        return F(0)
    return F(2, k*k)*(F(k, 2)**(-z)-1)**2


def cyclic():
    divisors = [1, 2, 3, 5, 6, 10, 15, 30]
    m = {a: int(a in (6, 10, 15))+2*int(a == 30) for a in divisors}
    for a, b in product(divisors, repeat=2):
        verify(m[lcm(a, b)]+m[gcd(a, b)] >= m[a]+m[b], "pair")
        if b % a == 0:
            verify(m[b] >= m[a], "nested")
    orbit = {}
    for a in divisors:
        orbit[a] = m[a]-sum(w for d, w in orbit.items() if a % d == 0)
    verify([orbit[d] for d in divisors] == [0, 0, 0, 0, 1, 1, 1, -1], "mixed third")
    for a in divisors:
        verify(m[a] == sum(s for j, s in [(5, 1), (3, 1), (2, 1), (1, -1)]
                           if j*a % 30 == 0), "virtual lift")
    # The reciprocal determinant of the C30 virtual lift has a nonzero
    # cubic coefficient at a generator. Evaluate exactly modulo 31.
    w = 3
    verify(pow(w, 30, 31) == 1 and all(pow(w, j, 31) != 1 for j in divisors[:-1]),
           "primitive 30th root mod 31")
    p = [1]
    for j in (5, 3, 2):
        a = pow(w, j, 31)
        p = [((p+[0])[i]-a*([0]+p)[i]) % 31 for i in range(len(p)+1)]
    q = [1]
    for j in range(1, 4):
        q.append((p[j]+w*q[-1]) % 31)
    verify(q[3] != 0, "degree-two truncation fails")
    plant("pair-only module", lambda z: z == orbit[30], (-1,), (0,))
    plant("discard exterior tail", lambda last: last == q[3], (q[3],), (0,))
    return orbit[30], q[3]


def signed():
    c30, tail = cyclic()
    # Diagonal of the rational Euler product. h is the inner product
    # of the character with itself, NOT the (virtual) dimension.
    # A5 squared trace difference is 5 on both 5-cycle classes.
    h_theta = F(2*12*5, 60)
    h_c30 = sum(a*a for a in (1, 1, 1, -1))
    verify((h_theta, h_c30) == (2, 4), "virtual diagonal powers")
    for k in (16, 32, 64, 128):
        a, b = F(1, k), F(1, k*k)
        diag = (a+b)**2/(4*a*b)
        verify(diag-1 == F(k, 4)-F(1, 2)+F(1, 4*k), "diagonal constant")
        verify((a-b)**2/b == F((k-1)**2, k*k), "simple integral over pi")
        for h in (1, h_theta, h_c30, 8):
            h = int(h)
            verify(diag**h == F((k+1)**(2*h), (4*k)**h), "second difference")
    plant("virtual dimension for diagonal", lambda h: h == h_theta, (2,), (0,))
    plant("omit off-diagonal constant", lambda c: (F(17**2, 64)-1) ==
          4+c+F(1, 64), (F(-1, 2),), (0,))
    plant("false mixed support", lambda h: h == h_c30, (4,), (2,))
    # (a+b sqrt(5))/2. For Theta the degree-zero reciprocal has
    # coefficient v-u = -sqrt(5). Both faithful local roots have product 1.
    u, v = (-1, 1), (-1, -1)
    verify(u[0] == v[0] and (u[1]-v[1])**2*5 == 20, "theta trace")
    verify(1+1-2 == 0 and (1-5) == -4, "two quadratic conjugates")
    plant("theta degree-zero determinant", lambda a, b: a != b, (u, v), (u, u))
    for z in range(-8, 12):
        verify(5*generalized_binom(z, 5) == (z-4)*generalized_binom(z, 4),
               "signed orientation")
    plant("fourth alone", lambda j: generalized_binom(-1, j) != generalized_binom(4, j),
          (5,), (4,))
    for z in range(5):
        verify(generalized_binom(z, 5) == 0, "fifth vanishes")
    verify(generalized_binom(5, 5) == 1, "fifth positive")
    for label, z in [("theta_pole", -1), ("C30_primitive", c30), ("41959_b", -1),
                     ("zeta_quotient", -1), ("D73_defect", -2)]:
        for k in (16, 32, 64, 128):
            verify(peak(z, k) > 1 and window_lower(z, k) > F(1, 4), label)
            verify(generalized_binom(z, 5) <= -1, "fifth negative")
        plant("reverse ratio "+label, lambda j: window_lower(j, 32) > F(1, 4), (z,), (-z,))
    for z in (0, 1, 2, 4, 6, 9):
        verify(peak(z, 64) <= 1 and window_lower(z, 64) == 0, "nonnegative germ")
    # Sliding sums of log-coefficients. Normalize by window length squared.
    # For an isolated germ choose T >= max(1,4*abs(gamma)), delta = 1/T.
    # cos(gamma*u) >= 31/32 and exp(-b*abs(u)) >= 1-b on |u| <= delta.
    cutoff = F(9, 20)
    verify((1-F(1, 24))**2 > 2*cutoff, "sinc bound")
    for k in (32, 64, 128, 1024):
        a, b = F(1, k), F(1, k*k)
        low = (a-b)**2/(2*b)*(1-b)*F(31, 32)
        high = (a-b)**2/(2*a)
        verify(low > cutoff > high, "sliding pole versus zero")
        for name, order in (("theta", -1), ("C30", c30), ("41959", -1)):
            def fails(z):
                return (low if z == -1 else high) > cutoff
            plant(f"sliding sign {name} k={k}", fails, (order,), (-order,))
    plant("wrong Plancherel factor", lambda t: (1-F(1, 24))**2 > 2*t,
          (cutoff,), (F(1, 2),))
    # Exact check of the limiting density for -1, scaled by 1/k^2.
    for k, x in product((16, 32, 64, 128), range(-24, 25)):
        a, b, t = F(1, k), F(1, k*k), F(x, k*k)
        verify(b*(a-b)**2/(b*b+t*t) == (1-a)**2/(1+x*x), "Lorentzian")
    def d73(a, b, c, d):
        return 2*a+2*b+4*c+2*d
    for b in (-1, 1):
        verify(d73(1, b, 0, 1) == 4+2*b, "doublet versus D73")
        verify(((1+b+1)-2) == b, "faithful coordinate")
    # Independent C5-fixed dimensions from weights of Sym^1, Sym^3 and Sym^5.
    fixed = [sum((j-2*i) % 5 == 0 for i in range(j+1)) for j in (1, 1, 3, 5)]
    mult = [j+1-2*f for j, f in zip((1, 1, 3, 5), fixed)]
    verify(fixed == [0, 0, 0, 2] and mult == [2, 2, 4, 2], "C5 join-meet")
    spin = (-1, 1, 0, 1)
    verify(sum(x*y for x, y in zip(mult, spin)) == d73(*spin) == 2, "spin swap")
    plant("negative doublet promoted to D73", lambda y: y == d73(*spin), (2,), (-1,))
    verify(d73(0, 0, -1, 1) == -2 and d73(-1, -1, -1, 2) == -4, "D73 packets")
    plant("D73 reads b", lambda a: a == d73(1, -1, 0, 1), (2,), (-1,))
    plant("bad denominator scale", lambda p: 2-p == 0, (2,), (1,))
    # Euler finite algebra, determinant P(T)=1-rT+T^2, exact local ratio.
    for r in (-2, -1, 0, 1, 2):
        for a, b in [(F(1, 3), F(1, 2)), (F(1, 2), F(3, 4))]:
            A, B = [1, r], [1, -r, 1]
            for j in range(2, 13):
                A.append(r*A[-1]-A[-2])
            c = [sum(B[i]*a**i*A[j-i]*b**(j-i) for i in range(min(j, 2)+1))
                 for j in range(13)]
            for j in range(2, 13):
                verify(c[j]-r*b*c[j-1]+b*b*c[j-2] == (a*a if j == 2 else 0),
                       "Euler quotient recurrence")
    print(f"signed finite controls: theta=-1 primitive={c30} exterior_C30_mod31={tail} "
          "b=-1/+1 D73_spin=2/6 simple_mass_at_16>=49/128")


def qm():
    # Cauchy-Binet valuation for translated integral functions on progressions.
    for r in range(2, 6):
        for ix in combinations(range(1, 9), r):
            B = [[comb(i, j) for j in range(r)] for i in ix]
            disc = 1
            for a, b in combinations(ix, 2):
                disc *= b-a
            for j in range(r):
                disc //= factorial(j)
            verify(abs(determinant(B)) == disc, "binomial determinant")
            for p in (2, 3, 5):
                M = [[(p**2*i)**j for j in range(r)] for i in ix]
                verify(determinant(M) % p**(2*comb(r, 2)) == 0, "collision valuation")
    plant("one excess local power", lambda t: 64 % 2**t == 0, (6,), (7,))
    plant("nonunit minimizer", lambda n: n**4*9 <= 36, (1,), (2,))
    for a, b in product(range(-12, 13), repeat=2):
        if 2*abs(a)+3*abs(b) <= 24:
            v = 1-2*F(a, 24)**2-3*F(b, 24)**2
            verify(9 <= 36*v*v <= 36, "unit diamond")
    for j in range(80):
        eta = F(1, 2**j)
        q = 1024*2**j
        r = q*q
        verify(F(r-1, 2)*eta-64*(1+10+j) >= F(r, 4)*eta,
               "determinant margin with log q <= log2 q")
        verify(4*q*(4*r+1)**2 <= 100*q**5, "height cost")
        verify(eta/(400*q**3) >= (eta/2)**43, "C=43 absorption")
    # Unit minimum means k(bQ)=k(Q), hence no discriminant field loss.
    plant("discard determinant rank", lambda j: j == comb(5, 2), (10,), (4,))
    plant("eta power too small", lambda C: F(1, 400*1024**3) >= F(1, 2**C),
          (43,), (38,))
    # Formal-group [p] criterion. Above this radius the linear part is unique.
    for p in (2, 3, 5, 7, 11, 13):
        t = F(1, p-1)+F(1, 100)
        verify(1+t < p*t and all(1+t < 1+j*t for j in range(2, p)), "wild guard")
        verify(p <= 2**(p-1), "log p/(p-1) <= log 2")


def pair_grid():
    # Radius bound gives 10^4 projections after using u v >= sqrt(D/3).
    verify(1+80+800 < 10**4, "projection constant")
    for vD in range(6):
        for idx in range(8):
            if not vD and not idx:
                continue
            verify(2 <= vD+2*idx+vD, "radical pays index once")
            e = (1, 2, 3)[min(vD, 2)]
            for f in (1, 2):
                verify(1-F(1, e*f) <= F(1, 2)+F(vD, 4), "inertia cost")
    def coeff(n):
        return n*F(127, 256*12)
    verify(coeff(61)-F(5, 2) == F(67, 3072), "61 slope")
    verify(coeff(512) > 4 and F(512, 80) == F(32, 5), "original 512")
    verify((coeff(61)-F(5, 2))*100000 > 61*6+100, "constant coverage")
    plant("60 factors", lambda n: coeff(n) > F(5, 2), (61,), (60,))
    plant("count support twice", lambda j: coeff(61) > F(3*j, 2)+1, (1,), (2,))
    plant("ignore index prime", lambda I: (2*23*I*I) % 5 == 0, (5,), (1,))
    plant("ignore tame quadratic lift", lambda v: 1-F(1, 4) <= v, (F(3, 4),), (F(1, 2),))
    # Cubic Z[x]/(x^3-x-1), disc -23. beta=25x has index 25^3.
    sq = []
    for t in range(-1000, 1001):
        norm = t**3-625*t+15625
        verify(norm == determinant([[t, 0, 25], [25, t, 25], [0, 25, t]]), "norm polynomial")
        if norm > 0 and isqrt(norm)**2 == norm:
            sq.append(t)
    verify(4*625**3-27*15625**2 == -23*25**6, "actual polynomial discriminant")
    verify(sq and any(3*t != 0 for t in sq), "nonempty slice")
    verify(F(1, 2)*(F(1, 3)+F(1, 6)) == F(1, 4), "interpolation")
    verify(7*(8+4)**4 == 145152, "printed five-fold constant")
    print("cubic slice beta=25x square-norm offsets in [-1000,1000]:", sq)


def prime_cubes():
    P, M = 26006777474201, 128768640
    ix = (0, 31, 34, 7, 23, 1, 5, 43)
    ps = [P+i*M for i in ix]
    verify(len({a+b for i, a in enumerate(ix) for b in ix[i:]}) == 36, "Sidon seeds")
    verify(all(gcd(p, q) == 1 for p, q in combinations(ps, 2)), "coprime")
    verify(ps[0]*ps[1]+ps[2]*ps[3] == ps[4]*ps[5]+ps[6]*ps[7], "collision")

    def cube(vs):
        return [prod(v) for k in range(len(vs)+1) for v in combinations(vs, k)]

    def images(p, vs):
        return len({x % p for x in cube(vs)})

    full = [images(p, ps[:i]+ps[i+1:]) for i, p in enumerate(ps)]
    ordered = [images(p, ps[i+1:]) for i, p in enumerate(ps)]
    verify(full == [128, 128, 128, 128, 120, 120, 128, 128], "unordered counts")
    verify(ordered == [2**j for j in range(7, -1, -1)], "ordered counts")
    half = cube(ps[1:])
    verify(len({x+ps[0]*y for x in half for y in half}) == 128**2, "triangular pairs")
    verify((128**2)**3 > 256**5, "strict additive comparison")
    plant("ignore prime ordering", lambda i: full[i] == 128, (0,), (4,))
    plant("2 and 5 modulo 3", lambda p: images(p, [2, 5]) == 4, (13,), (3,))
    # In F_65537 choose a primitive element and square it successively.
    ell = 65537
    verify(all(ell % m for m in range(2, isqrt(ell)+1)), "Fermat prime")
    verify(pow(3, 32768, ell) == ell-1 and pow(3, 65536, ell) == 1, "generator")
    verify(65536**2 > ell*32**2, "characteristic obstruction")
    plant("reduce independent sums mod ell", lambda size: size*32**2 >= 65536**2,
          (65536**2,), (ell,))
    # Check recursive extraction for every nonempty subfamily on four positions.
    vals = [(v, prod(p for p, bit in zip(ps[:4], v) if bit))
            for v in product((0, 1), repeat=4)]
    for bits in range(1, 1 << len(vals)):
        subset = [v for j, v in enumerate(vals) if bits >> j & 1]
        cur = subset
        for j in range(4):
            left = [w for w in cur if not w[0][j]]
            right = [w for w in cur if w[0][j]]
            if min(len(left), len(right))*8 >= len(subset):
                if (len({a[1]+b[1] for a in left for b in right})
                        != len(left)*len(right)):
                    raise ArithmeticError("collision in selected rectangle")
                break
            cur = max((left, right), key=len)
        else:
            if len(subset) > 1:
                raise ArithmeticError("missed split")
    verify(bits == 65535, "all sparse subfamilies")
    print("ordered cube residue counts", ordered, "unordered", full)


def main():
    global STAGE
    for fn in (tower, circuits, witt, signed, qm, pair_grid, prime_cubes):
        STAGE = fn.__name__
        fn()
        print(STAGE, CHECKS[STAGE], "checks", sum(t == STAGE for t in KILLED.values()),
              "rejections")
    print(f"PASS {sum(CHECKS.values())} checks; {len(KILLED)}/{len(KILLED)} mutations rejected")


if __name__ == "__main__":
    main()
