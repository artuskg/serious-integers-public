#!/usr/bin/env python3
"""Verifier for attacks/wave-21/fable52_w21_foundational_epoch3_r3.md.

Default run: exact integer and rational arithmetic only (standard library), about one second.
  stage F  the field of g = x^5 - x^4 - 11x^3 + x^2 + 12x - 4: discriminant, real roots, A_5, the sextic
           resolvent (p-adic proof), Serre's obstruction (Hasse-Witt invariant of the trace form)
  stage S  the central sign: explicit generators in K_6 at p = 1109, 2437, 5, 11, and the exclusion of the
           three characters of the narrow class group
  stage E  the two corrections to the round 2 report (uses the tracked round 2 verifier as a library)
Optional, NOT part of the default run and NOT a certificate (double precision):
  --theta  theta functional equation of L(s, chi_2) and L(s, chi_2') with three controls, and the residual of the
           virtual character 2 chi_4g - chi_6, from an embedded table of Frobenius classes of the primes below 14000
           (computed with PARI/GP, see the report)
  --json   machine-readable summary of the default run
"""
import hashlib
import importlib.util
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr
from itertools import permutations

T0 = time.time()
RESULTS = []


def check(stage, name, ok):
    RESULTS.append((stage, name, bool(ok)))
    if '--json' not in sys.argv:
        print('[%s] %s  %s' % ('ok' if ok else 'FAIL', stage, name))


G = [-4, 12, 1, -11, -1, 1]                       # g, coefficients from degree 0
S6 = [-39042, -38178, -10332, -33, 301, 33, 1]    # sextic resolvent of the brief
RES = [58559, -225536, 58659, 0, -611, 0, 1]      # Cayley resolvent of g
SQD = 7048


# ---------------------------------------------------------------- polynomials
def pev(f, x):
    r = 0
    for c in reversed(f):
        r = r * x + c
    return r


def pevm(f, x, m):
    r = 0
    for c in reversed(f):
        r = (r * x + c) % m
    return r


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def pder(f):
    return [i * c for i, c in enumerate(f)][1:]


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def pmodp(a, f, p):
    """a mod (f, p), f monic."""
    a = [c % p for c in a]
    n = len(f) - 1
    for d in range(len(a) - 1, n - 1, -1):
        c = a[d]
        if c:
            for i in range(n + 1):
                a[d - n + i] = (a[d - n + i] - c * f[i]) % p
    return trim(a[:n])


def pgcdp(a, b, p):
    a, b = trim([c % p for c in a]), trim([c % p for c in b])
    while b:
        inv = pow(b[-1], -1, p)
        b = [c * inv % p for c in b]
        a, b = b, pmodp(a, b, p)
    return a


def ppow(b, e, f, p):
    """b^e mod (f, p)."""
    r = [1]
    while e:
        if e & 1:
            r = pmodp(pmul(r, b), f, p)
        b = pmodp(pmul(b, b), f, p)
        e >>= 1
    return r


def pdivp(f, g, p):
    """Exact quotient f / g modulo p, g monic."""
    rem, n = [c % p for c in f], len(g) - 1
    q = [0] * (len(f) - n)
    for d in range(len(f) - 1, n - 1, -1):
        c = rem[d]
        q[d - n] = c
        for i in range(n + 1):
            rem[d - n + i] = (rem[d - n + i] - c * g[i]) % p
    assert not trim(rem)
    return q


def degrees(f, p):
    """Sorted degrees of the irreducible factors of the squarefree monic f modulo p (distinct-degree splitting)."""
    f = [c % p for c in f]
    out, k, h = [], 0, [0, 1]
    while len(f) > 1:
        k += 1
        if 2 * k > len(f) - 1:
            out.append(len(f) - 1)
            break
        h = ppow(h, p, f, p)                      # x^(p^k) mod f
        d = h + [0] * (2 - len(h))
        d[1] = (d[1] - 1) % p
        gk = pgcdp(f, d, p) if trim(d[:]) else f
        if len(gk) > 1:
            out += [k] * ((len(gk) - 1) // k)
            f = pdivp(f, gk, p)
            h = pmodp(h, f, p)
    return sorted(out)


def disc(f):
    """Discriminant of a monic integer polynomial: (-1)^(n(n-1)/2) Res(f, f') by Euclid over Q."""
    n = len(f) - 1
    a, b = [Fr(c) for c in f], [Fr(c) for c in pder(f)]
    res = Fr(1)
    while len(b) > 1:
        da, db = len(a) - 1, len(b) - 1
        r = a[:]
        for d in range(da, db - 1, -1):
            c = r[d] / b[-1]
            for i in range(db + 1):
                r[d - db + i] -= c * b[i]
        r = trim(r[:db])
        dr = len(r) - 1
        if dr < 0:
            return 0
        res *= b[-1] ** (da - dr) * (-1) ** (da * db)
        a, b = b, r
    res *= b[0] ** (len(a) - 1)
    return int(res) * (-1) ** (n * (n - 1) // 2)


def roots_mod(f, p):
    return [x for x in range(p) if pevm(f, x, p) == 0]


def hensel(f, r, p, k):
    m, df = p, pder(f)
    for _ in range(k - 1):
        m *= p
        r = (r - pevm(f, r, m) * pow(pevm(df, r, m), -1, m)) % m
    return r


# ---------------------------------------------------------------- K_6 = Q[t]/S6
def kmul(a, b):
    r = pmul(a, b) + [0] * 6
    for d in range(len(r) - 1, 5, -1):
        c = r[d]
        if c:
            for i in range(7):
                r[d - 6 + i] -= c * S6[i]
    return r[:6]


def knorm(a):
    """Norm of a in Q[t]/S6: determinant of the multiplication matrix (Fractions, Gauss)."""
    M, col = [], [Fr(1)] + [Fr(0)] * 5
    for _ in range(6):
        M.append(kmul(a, col))
        col = kmul([Fr(0), Fr(1)], col)
    det = Fr(1)
    for i in range(6):
        piv = next((r for r in range(i, 6) if M[r][i] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            det = -det
        det *= M[i][i]
        for r in range(i + 1, 6):
            c = M[r][i] / M[i][i]
            if c:
                M[r] = [x - c * y for x, y in zip(M[r], M[i])]
    return det


def kevm(a, r, m):
    """Value of the element a (rational coefficients, denominators prime to m) at t = r modulo m."""
    return sum((c.numerator * pow(c.denominator, -1, m)) * pow(r, i, m) for i, c in enumerate(a)) % m


def el(s):
    return [Fr(x) for x in s.split(',')]


P1109 = [el(s) for s in (
    '-6701947/6257,-23355556/18771,-28420561/56313,-14818847/168939,-40529/6257,-28241/168939',
    '-6917561/6257,-23866495/18771,-28750630/56313,-14886028/168939,-364874/56313,-28177/168939',
    '-2097313/6257,-4279741/18771,-1116326/56313,973517/168939,15818/18771,4796/168939',
    '-813613/6257,-1903163/18771,-845125/56313,442775/168939,26680/56313,2885/168939',
    '22254691/6257,25555302/6257,92195132/56313,47657288/168939,1166821/56313,90041/168939',
    '-179190645/6257,-205854983/6257,-743198357/56313,-128170579/56313,-9420443/56313,-242428/56313')]
P2437 = [el(s) for s in (
    '23498513193/6257,80960644379/18771,97398423368/56313,50379237007/168939,411364909/18771,95266687/168939',
    '8015139/6257,11796883/18771,429058/18771,-3479735/168939,-143492/56313,-13748/168939',
    '-9405647/6257,-18877357/18771,-5332954/56313,3800936/168939,191572/56313,19463/168939',
    '1241117/6257,2477989/18771,63554/6257,-596053/168939,-25060/56313,-2086/168939',
    '657175/6257,243113/6257,96076/56313,-56912/56313,-8882/56313,-335/56313',
    '-65585601/6257,-31327472/6257,-15892849/56313,804829/6257,946469/56313,10213/18771')]
P5 = el('-3975437529/6257,-4565592383/6257,-1830853915/6257,-8523065035/168939,-208781815/56313,-16117036/168939')
P11 = el('1094819/6257,729523/6257,559594/56313,-495989/168939,-24190/56313,-2468/168939')
UNITS = [el(s) for s in (
    '2699001/6257,5341676/18771,451393/18771,-404593/56313,-6503/6257,-1963/56313',
    '-12008443/6257,-24104936/18771,-2055559/18771,5498318/168939,265712/56313,26753/168939',
    '-351907/6257,-813706/18771,-691325/56313,-90890/56313,-5579/56313,-128/56313',
    '91506695/6257,72465633/6257,96603961/56313,-51894758/168939,-3130486/56313,-339854/168939',
    '26533265/6257,17622630/6257,13433698/56313,-12045206/168939,-580222/56313,-58316/168939')]
ELL = 31


# ---------------------------------------------------------------- Hilbert symbols
def hilbert(a, b, p):
    """(a, b)_p for non-zero integers a, b and a prime p."""
    def split(n):
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        return e, n
    al, u = split(a)
    be, v = split(b)
    if p == 2:
        eps = lambda w: ((w - 1) // 2) % 2
        om = lambda w: ((w * w - 1) // 8) % 2
        return (-1) ** ((eps(u) * eps(v) + al * om(v) + be * om(u)) % 2)
    leg = lambda w: 1 if pow(w % p, (p - 1) // 2, p) == 1 else -1
    return (-1) ** ((al * be * ((p - 1) // 2)) % 2) * leg(u) ** be * leg(v) ** al


def prime_factors(n):
    n, out, p = abs(n), set(), 2
    while p * p <= n:
        while n % p == 0:
            out.add(p)
            n //= p
        p += 1
    if n > 1:
        out.add(n)
    return out


def squarefree(n):
    n, p = abs(n), 2
    while p * p <= n:
        if n % (p * p) == 0:
            return False
        p += 1
    return True


# ---------------------------------------------------------------- stage F
def s5_class(p):
    """5A/5B sign of Frobenius at a prime p with g irreducible mod p: prod_{i<j}(r_i - r_j) = s * 7048,
    where r_i = r^(p^i) are the roots in cyclic order."""
    conj = [[0, 1]]
    for _ in range(4):
        conj.append(ppow(conj[-1], p, G, p))
    d = [1]
    for i in range(5):
        for j in range(i + 1, 5):
            diff = [(x - y) % p for x, y in zip(conj[i] + [0] * 5, conj[j] + [0] * 5)][:5]
            d = pmodp(pmul(d, diff), G, p)
    d = trim(d)
    assert len(d) == 1
    return 1 if d[0] == SQD % p else (-1 if d[0] == (-SQD) % p else 0)


def stage_F():
    check('F', 'disc(g) = 7048^2 = 2^6 881^2', disc(G) == SQD ** 2 == 2 ** 6 * 881 ** 2)
    pts = [Fr(-3), Fr(-2), Fr(-1), Fr(0), Fr(1, 2), Fr(1), Fr(3), Fr(4)]
    sg = [1 if pev(G, x) > 0 else -1 for x in pts]
    check('F', 'five real roots, in (-3,-2), (-2,-1), (0,1/2), (1/2,1), (3,4)',
          sg == [-1, 1, -1, -1, 1, -1, -1, 1])
    check('F', 'factor degrees of g mod 3, 5, 17 are [1,2,2], [5], [1,1,3]: with the square discriminant the group is A_5',
          degrees(G, 3) == [1, 2, 2] and degrees(G, 5) == [5] and degrees(G, 17) == [1, 1, 3])
    # sextic resolvent, proved 1109-adically: |theta| <= 10 * 3.7^2 < 137, so every coefficient is below 137^6 < 1109^5 / 2
    p, k = 1109, 6
    m = p ** k
    rts = [hensel(G, r, p, k) for r in roots_mod(G, p)]
    def theta(a, b, c, d, e):
        return (a * b + b * c + c * d + d * e + e * a - a * c - c * e - e * b - b * d - d * a) % m
    def parity(pm):
        return sum(1 for i in range(5) for j in range(i + 1, 5) if pm[i] > pm[j]) % 2
    polys = []
    for par in (0, 1):
        orb = sorted({theta(*[rts[i] for i in pm]) for pm in permutations(range(5)) if parity(pm) == par})
        f = [1]
        for th in orb:
            f = [c % m for c in pmul(f, [-th, 1])]
        polys.append((len(orb), [c if c <= m // 2 else c - m for c in f]))
    check('F', 'g splits at 1109; the six conjugates of the Cayley invariant under A_5 have minimal polynomial '
               'x^6 - 611x^4 + 58659x^2 - 225536x + 58559 (the other coset gives its reflection)',
          len(rts) == 5 and 137 ** 6 * 2 < p ** 5 and sorted(n for n, _ in polys) == [6, 6]
          and sum(1 for _, f in polys if f == RES) == 1
          and sum(1 for _, f in polys if f == [c * (-1) ** i for i, c in enumerate(RES)]) == 1)
    lhs = [0]
    for i, c in enumerate(RES):
        term = [c]
        for _ in range(i):
            term = pmul(term, [11, 2])
        lhs = [x + y for x, y in zip(lhs + [0] * (len(term) - len(lhs)), term + [0] * (len(lhs) - len(term)))]
    check('F', 'the sextic of the brief is this resolvent: R(2t + 11) = 64 * (t^6 + 33t^5 + 301t^4 - 33t^3 - 10332t^2 - 38178t - 39042)',
          lhs == [64 * c for c in S6])
    # Serre: the obstruction to SL_2(F_5) is the Hasse-Witt invariant of Tr(x^2) on Q[x]/g (square discriminant)
    e = [Fr(1), Fr(1), Fr(-11), Fr(-1), Fr(12), Fr(4)]         # elementary symmetric functions of the roots
    s = [Fr(5)]
    for kk in range(1, 9):
        v = Fr(0)
        for i in range(1, kk):
            if i <= 5:
                v += (-1) ** (i - 1) * e[i] * s[kk - i]
        if kk <= 5:
            v += (-1) ** (kk - 1) * kk * e[kk]
        s.append(v)
    M = [[s[i + j] for j in range(5)] for i in range(5)]
    diag = []
    for i in range(5):
        diag.append(M[i][i])
        for r in range(i + 1, 5):
            c = M[r][i] / M[i][i]
            M[r] = [x - c * y for x, y in zip(M[r], M[i])]
            for q in range(5):
                M[q][r] -= c * M[q][i]
    ints = [d.numerator * d.denominator for d in diag]
    ps = sorted({2} | set().union(*[prime_factors(a) for a in ints]))
    hw = {p: math.prod(hilbert(ints[i], ints[j], p) for i in range(5) for j in range(i + 1, 5)) for p in ps}
    check('F', 'trace form of K_5 is positive definite with Hasse-Witt invariant +1 at every prime (%d primes tested): '
               'Serre\'s obstruction vanishes' % len(ps),
          all(d > 0 for d in diag) and all(v == 1 for v in hw.values()) and math.prod(diag) == SQD ** 2)
    # boundary: the same test detects a non-trivial class
    check('F', 'boundary: the form <1,1,1,-1,-1> has Hasse-Witt invariant -1 at 2 (the test can fail)',
          math.prod(hilbert(a, b, 2) for i, a in enumerate([1, 1, 1, -1, -1]) for b in [1, 1, 1, -1, -1][i + 1:]) == -1)
    check('F', '5A/5B rule: prod_{i<j}(r_i - r_j) over the Frobenius cycle is -7048 at p = 5, 11 and +7048 at p = 7',
          (s5_class(5), s5_class(11), s5_class(7)) == (-1, -1, 1))


# ---------------------------------------------------------------- stage S
def real_roots():
    out, step = [], Fr(1, 4)
    x = Fr(-60)
    while x < 60:
        a, b = pev(S6, x), pev(S6, x + step)
        if a == 0:
            raise ValueError
        if a * b < 0:
            lo, hi = x, x + step
            for _ in range(140):
                mid = (lo + hi) / 2
                if pev(S6, lo) * pev(S6, mid) <= 0:
                    hi = mid
                else:
                    lo = mid
            out.append((lo + hi) / 2)
        x += step
    return out


def sign_at(a, x):
    v = pev(a, x)
    lip = sum(i * abs(c) * Fr(60) ** (i - 1) for i, c in enumerate(a) if i)
    assert abs(v) > 2 * lip * Fr(1, 2 ** 138)
    return 1 if v > 0 else -1


def stage_S():
    d6 = disc(S6)
    idx = d6 // (1762 ** 4)
    check('S', 'disc(S6) = 1762^4 * (3^6 * 6257)^2, so 5, 11, 31, 1109, 2437 do not divide the index of Z[t]',
          d6 == 1762 ** 4 * (3 ** 6 * 6257) ** 2 and all(idx % q for q in (5, 11, 31, 1109, 2437)))
    r = roots_mod(S6, 1109)
    hit = [[i for i, x in enumerate(r) if kevm(a, x, 1109) == 0] for a in P1109]
    n1109 = [knorm(a) for a in P1109]
    ok1109 = len(r) == 6 and all(abs(n) == 1109 for n in n1109) and sorted(h[0] for h in hit) == list(range(6)) \
        and all(len(h) == 1 for h in hit)
    check('S', 'p = 1109: the six primes of K_6 are principal (generators of norm +-1109, one per root): '
               'eps(1109) = +1, H_6 = +6', ok1109)
    # the reference prime: l = 31 has type [2,2,1] in K_5, so a prime of degree one above it is inert in K_12/K_6
    rl = [x for x in roots_mod(S6, ELL) if x == 27]
    okl = degrees(G, ELL) == [1, 2, 2] and len(rl) == 1 and d6 % ELL != 0
    r31 = hensel(S6, 27, ELL, 2) if okl else 0
    r = roots_mod(S6, 2437)
    hit = [[i for i, x in enumerate(r) if kevm(a, x, 2437) == 0] for a in P2437]
    ok2437 = okl and len(r) == 6 and all(abs(knorm(a)) == 2437 * ELL ** 2 for a in P2437) \
        and all(kevm(a, r31, ELL ** 2) == 0 for a in P2437) \
        and sorted(h[0] for h in hit) == list(range(6)) and all(len(h) == 1 for h in hit)
    check('S', 'p = 2437: each of the six primes times L^2 is principal, L | 31 of degree one and inert in K_12 '
               '(generators of norm +-2437*31^2 vanishing mod 31^2 at the root 27): eps(2437) = -1, H_6 = -6', ok2437)
    r5, r11 = roots_mod(S6, 5), roots_mod(S6, 11)
    check('S', 'p = 5: P_5 L^2 principal, so the Frobenius lift has order 10 and a_5 = (1+sqrt5)/2; '
               'p = 11: P_11 principal, order 5 and a_11 = (-1-sqrt5)/2',
          degrees(G, 5) == [5] and degrees(G, 11) == [5] and len(r5) == 1 and len(r11) == 1
          and abs(knorm(P5)) == 5 * ELL ** 2 and kevm(P5, r5[0], 5) == 0 and kevm(P5, r31, ELL ** 2) == 0
          and abs(knorm(P11)) == 11 and kevm(P11, r11[0], 11) == 0)
    # boundary: the certificate is sensitive to the element
    bad = P2437[0][:]
    bad[0] += 1
    check('S', 'boundary: a generator changed by 1 has the wrong norm and misses the prime',
          abs(knorm(bad)) != 2437 * ELL ** 2 and kevm(bad, r31, ELL ** 2) != 0)
    # narrow class group: sign characters trivial on the known units, tested on the six generators at 1109
    rr = real_roots()
    usign = [[sign_at(u, x) for x in rr] for u in UNITS] + [[-1] * 6]
    okU = len(rr) == 6 and all(abs(knorm(u)) == 1 for u in UNITS)
    subsets = [S for S in range(64) if all(math.prod(v[j] for j in range(6) if S >> j & 1) == 1 for v in usign)]
    M = [[sign_at(a, x) for x in rr] for a in P1109]
    nonconst = {S: len({math.prod(M[i][j] for j in range(6) if S >> j & 1) for i in range(6)}) == 2 for S in subsets if S}
    check('S', 'K_6 is totally real; exactly 3 non-trivial sign characters are trivial on -1 and five units, and each '
               'takes both values on the six generators at 1109: the genuine quartic character is unramified at infinity',
          okU and len(subsets) == 4 and all(nonconst.values()))


# ---------------------------------------------------------------- stage E
def stage_E():
    here = os.path.dirname(os.path.abspath(__file__))
    spec = importlib.util.spec_from_file_location('r2check', os.path.join(here, 'fable52_w21_foundational_epoch3_r2_check.py'))
    r2 = importlib.util.module_from_spec(spec)
    saved = sys.argv
    sys.argv = saved[:1]
    spec.loader.exec_module(r2)
    sys.argv = saved
    cub = lambda d: d ** 3 - 8 * d * d + 5 * d + 1
    check('E', 'Theorem W (b): d = -38 satisfies every hypothesis (cubic -29*2297 squarefree, d(d-1) squarefree, d = 4 mod 7); '
               'd = -10 does not (cubic = -43^2)',
          cub(-38) == -29 * 2297 and squarefree(cub(-38)) and squarefree(38 * 39) and -38 % 7 == 4
          and cub(-10) == -43 ** 2)
    lw = r2.law(r2.ainv7(-38), r2.pt(-156, 4680), [2, 3, 13, 19], 7)
    check('E', 'Theorem W (b) at d = -38, R = (-156, 4680): direct digit 4 = weighted sum; boundary: unweighted sum 6',
          lw == (4, 4, 6) and r2.on_curve(r2.ainv7(-38), r2.pt(-156, 4680)))
    # Proposition E, last clause, on E_t with v_l(t) = 1 (N = 5)
    def psi2(E, Q):
        return 2 * Q[1] + E[0] * Q[0] + E[2]
    def row(t, l, R, n):
        E = r2.ainv(t)
        Q = r2.mul(E, n, R)
        Q2 = r2.mul(E, 2, Q)
        vd = r2.val(Fr(r2.denom_d(Q[0])), l)
        k = r2.k_bad(E, Q, l) if vd == 0 else 0
        return vd, min(k, 5 - k), r2.val(psi2(E, Q), l), r2.val(Fr(r2.denom_d(Q2[0])), l)
    a = row(22, 2, r2.pt(-66, -396), 1)        # component 2, integral, 2Q integral
    b = row(22, 2, r2.pt(-20, -48), 5)         # reduces to O at 2
    c = row(-14, 7, r2.pt(-30, 400), 1)        # identity component, 2Q reduces to O at 7
    check('E', 'Proposition E: v_l(psi_2(Q)) = min(r, N-r) + v_l(d_2Q) when v_l(d_Q) = 0 (two instances); '
               'the printed clause fails when v_l(d_Q) > 0 (Carbon) and when r = 0 and 2Q reduces to O (new)',
          a == (0, 2, 2, 0) and c == (0, 0, 1, 1) and b[0] == 1 and b[2] == -1 and min(c[2], Fr(5, 2)) != c[1])


# ---------------------------------------------------------------- optional: theta functional equation (floats)
CODES = (
    '90876735640087488044703567006480450050540403360485760063400744336308008357007605044658400063537345334074543074'
    '70604850004304073503666746440573043447044935347870038004607385005773084634015005388400504660041360083087470300'
    '83844730358604765707740343770047453308807303067436435876680338866036807303433364160358664808038083430440344634'
    '44403848085304808484383545608420840857483367043303858440444034005007330403574030830800708754844385880055300304'
    '57445087000454403878640540345333068366350703840454407840003044460045074400785100460340474080653665638600308363'
    '03575340045404504085083336388067073604577865306405576543308440308084707334837578745300760008545037366805063056'
    '33430004814303304044005073308543640074030508064548644751050784478445045457330444400060740676536460734088703107'
    '40063353743506507850346464330643344050306503550600466603088036480438404570670038008476350758354887466304135387'
    '36030460660700563706368700058340045436431754005743540408063867333584868350483307474587370704230344006504853438'
    '66804006648404405036508333070003063345508645504484004030446577450477044006070843434008005780677443800870037778'
    '77374746680571087531033843885773340587604044701040084404308577845383608400306536633033188565384487307537430344'
    '06034300038713403406074477045054354303374633038544633000050468866343333034775454864330333477066404046735604848'
    '07577608336407553845085474568004703675736000703466450008846086300686476736380886300600063077434843067605578606'
    '56808045006455753003406346033055037064430046463065860030630756000707470040443436544300063607040740337034400600'
    '56366884023677004370544084355834653333530354507430176636478087073030340007000055003078568078360300504643665473'
    '00')


def theta_mode():
    assert hashlib.sha256(CODES.encode()).hexdigest() == '4334bffcf32c51d6693c11ad0b719cea4d2eec84d5015440314139705711fc45'
    NN = 14000
    sieve = bytearray([1]) * (NN + 1)
    sieve[:2] = b'\0\0'
    for i in range(2, int(NN ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    primes = [i for i in range(NN + 1) if sieve[i]]
    code = {p: int(c) for p, c in zip(primes, CODES)}
    r5 = 5 ** 0.5

    def k0(x):
        h = 0.2 / max(1.0, x ** 0.5)
        umax = math.acosh(1 + 45.0 / x)
        s, n = 0.5 * math.exp(-x), 1
        while n * h <= umax:
            s += math.exp(-x * math.cosh(n * h))
            n += 1
        return s * h

    def coeffs(cj, flip=None, swap=None, forget=False):
        a = [1.0] * (NN + 1)
        a[0] = 0.0
        for p in primes:
            c = code[p]
            if c == 9:
                ap, ram = 0.0, True
            else:
                ram = False
                e = 1 if c in (1, 3, 5, 6) else -1
                if p == flip:
                    e = -e
                if c == 0:
                    ap = 0.0
                elif c in (1, 2):
                    ap = 2.0 * e
                elif c in (3, 4):
                    ap = -1.0 * e
                else:
                    s = 1 if c in (5, 7) else -1
                    if p == swap:
                        s = -s
                    if forget:
                        s = 1
                    ap = e * (-1 + cj * s * r5) / 2
            pk, prev, cur = p, 1.0, ap
            while pk <= NN:
                for m in range(pk, NN + 1, pk):
                    if m // pk % p:
                        a[m] *= cur
                prev, cur = cur, (0.0 if ram else ap * cur - prev)
                pk *= p
        return a

    def resid(a, t):
        q = 2 * math.pi / 1762.0
        th = lambda u: sum(a[n] * 4 * k0(q * n * u) for n in range(1, NN + 1) if a[n] and q * n * u < 40.0)
        x, y = th(1 / t), th(t)
        return (x - t * y) / y
    t = 1.2
    rows = [('chi_2', coeffs(1)), ('chi_2\'', coeffs(-1)), ('chi_2, central sign at 1109 switched', coeffs(1, flip=1109)),
            ('chi_2, 5A/5B switched at p = 5', coeffs(1, swap=5)), ('chi_2, 5A/5B ignored', coeffs(1, forget=True))]
    print('K_0 check: %.3e %.3e' % (k0(1.0) - 0.42102443824070834, k0(10.0) / 1.778006231616765e-05 - 1))
    for name, a in rows:
        print('  (theta(1/t) - t theta(t)) / theta(t) at t = %.1f, conductor 1762^2, W = +1:  %-40s %+.3e' % (t, name, resid(a, t)))
    # the virtual character V = 2 chi_4g - chi_6: conductor 1, coefficients from the classes of the primes up to 13
    def local(c):
        if c in (0, 9):
            return [1, 0, -1, 0]                      # 1/(1+X^2)
        e = 1 if c in (1, 3, 5, 6) else -1
        if c in (1, 2, 3, 4):
            return [1, 2 * e, 3, 4 * e]               # 1/(1-eX)^2
        return [1, -3 * e, 3, -e]                     # (1-eX)^3/(1-eX^5)
    av = [0] + [1] * 13
    for p in (2, 3, 5, 7, 11, 13):
        ser, pk, k = local(code[p]), p, 1
        while pk <= 13:
            for m in range(pk, 14, pk):
                if m // pk % p:
                    av[m] *= ser[k]
            pk *= p
            k += 1
    thv = lambda u: sum(av[n] * 4 * k0(2 * math.pi * n * u) for n in range(1, 14) if av[n])
    print('  V = 2 chi_4g - chi_6, conductor 1: a_1..a_13 = %s ; theta(1/2) - 2 theta(2) = %.6f' % (av[1:], thv(0.5) - 2 * thv(2.0)))
    print('floating point, not a certificate; %.1f s' % (time.time() - T0))


def main():
    if '--theta' in sys.argv:
        theta_mode()
        return 0
    stage_F()
    stage_S()
    stage_E()
    bad = [r for r in RESULTS if not r[2]]
    dt = time.time() - T0
    if '--json' in sys.argv:
        print(json.dumps({'checks': len(RESULTS), 'failed': len(bad), 'seconds': round(dt, 2),
                          'stages': {s: sum(1 for r in RESULTS if r[0] == s) for s in 'FSE'},
                          'boundary': sum(1 for r in RESULTS if 'boundary' in r[1])}))
    else:
        print('%d checks, %d failed, %.2f s' % (len(RESULTS), len(bad), dt))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
