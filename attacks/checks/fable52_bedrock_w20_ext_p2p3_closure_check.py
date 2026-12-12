#!/usr/bin/env python3
"""Standalone verifier for the Wave 20 external P2/P3 closure audit.

Sections (each reproduces the checks behind one audited source):
  S1  cghart       Euler factors of abelian fields from primitive characters; the A5 obstruction
  S2  olivier      order-4 Skolem family, single-prime obstruction, composite repair and its limits,
                   comparison with the order-6 positivity witness (first negative index 393)
  S3  forks        CM orbit average at discriminants -167 and -283; moving-target count; ES1 constants
  S4  grogan       short-column sandwich reduced to its determinant bound
  S5  ruachtov     saturated-image lemma, first-order criterion, wild primes, fixture transcriptions
  S6  brasca/beal  binder facts; weighted Beal search regions, exclusions and equalities
  S7  selmer       single-degree Selmer bound: group cohomology, counting lemma, concrete 2-descent test

usage:
  python3 -I -B fable52_bedrock_w20_ext_p2p3_closure_check.py              all sections
  ... --selftest       all sections, then every adversarial negative control (each must be rejected)
  ... --section S3     one section (repeatable)
  ... --full           larger ranges in S1, S3, S4 and S7 (about three minutes)
  ... --gp PATH        also run the optional PARI/GP cross-checks with this gp binary
  ... --beal-engine K  compile the embedded C++17 engine (needs g++) and rerun the exhaustive search at
                       cutoff K (24000: about 20 s; 100000: about 10 min)
  ... --olivier-repo DIR   replay against the audited Skolem repository's own certificate checker; this
                       imports and runs skolem/verify_certificates.py from DIR, so use a scratch machine
  ... --write-adversarial PATH   write the adversarial Lean inputs for the fixture suite and exit; compile
                       them next to the seven fixture files (every #guard is an input the suite accepts)
  ... --json OUT       write a machine-readable summary
The default run and --selftest use the Python standard library only. Exit status 0 means every check
passed and, with --selftest, every control was rejected (at least 16 of them for a full run).
"""
import sys
import os
import json
import math
import random
import argparse
import itertools
import subprocess
import tempfile
import hashlib
from fractions import Fraction
from math import gcd, isqrt

# ----------------------------------------------------------------------------- bookkeeping

class Book:
    def __init__(self):
        self.rows = []          # (section, name, ok, detail)
        self.controls = []      # (section, name, rejected, detail)
        self.section = "?"

    def ok(self, name, cond, detail=""):
        self.rows.append((self.section, name, bool(cond), str(detail)))
        print("  [%s] %-58s %s" % ("PASS" if cond else "FAIL", name, detail))
        return bool(cond)

    def control(self, name, accepted, detail=""):
        """A mutated claim. The checker must reject it, so `accepted` has to be False."""
        rejected = not bool(accepted)
        self.controls.append((self.section, name, rejected, str(detail)))
        print("  [%s] control %-50s %s" % ("REJECTED" if rejected else "NOT REJECTED", name, detail))
        return rejected

BOOK = Book()

# ----------------------------------------------------------------------------- small number theory

def vp(n, p):
    if n == 0:
        return 10 ** 9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def primes_upto(n):
    return [p for p in range(2, n + 1) if is_prime(p)]

def iroot(N, n):
    """floor(N^(1/n)) for N >= 0, exact, by bisection."""
    if N < 2:
        return N
    b = N.bit_length()
    lo = 1 << ((b - 1) // n)
    hi = 1 << ((b + n - 1) // n)
    if hi ** n <= N:
        return hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** n <= N:
            lo = mid
        else:
            hi = mid
    return lo

def kronecker(a, n):
    """Kronecker symbol (a/n) for n > 0."""
    if n == 0:
        return 1 if abs(a) == 1 else 0
    res = 1
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    if v:
        if a % 2 == 0:
            return 0
        if v % 2 == 1 and a % 8 in (3, 5):
            res = -res
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0

def mult_order(a, m):
    if m == 1:
        return 1
    assert gcd(a, m) == 1
    k, x = 1, a % m
    while x != 1:
        x = x * a % m
        k += 1
    return k

def crt(r1, m1, r2, m2):
    """x = r1 mod m1, x = r2 mod m2, coprime moduli."""
    if m1 == 1:
        return r2 % m2
    if m2 == 1:
        return r1 % m1
    inv = pow(m1, -1, m2)
    return (r1 + m1 * ((r2 - r1) * inv % m2)) % (m1 * m2)

# ----------------------------------------------------------------------------- polynomials mod p (low degree first)

def pm_trim(f, p):
    f = [c % p for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f

def pm_mul(f, g, p):
    if not f or not g:
        return []
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                out[i + j] = (out[i + j] + a * b) % p
    return pm_trim(out, p)

def pm_rem(f, g, p):
    f = pm_trim(f, p)
    g = pm_trim(g, p)
    inv = pow(g[-1], -1, p)
    while len(f) >= len(g):
        c = f[-1] * inv % p
        s = len(f) - len(g)
        for i, b in enumerate(g):
            f[s + i] = (f[s + i] - c * b) % p
        f = pm_trim(f, p)
    return f

def pm_gcd(f, g, p):
    f, g = pm_trim(f, p), pm_trim(g, p)
    while g:
        f, g = g, pm_rem(f, g, p)
    if f:
        inv = pow(f[-1], -1, p)
        f = [c * inv % p for c in f]
    return f

def pm_powx(e, f, p):
    """x^e mod f over F_p."""
    result, base = [1], pm_rem([0, 1], f, p)
    while e:
        if e & 1:
            result = pm_rem(pm_mul(result, base, p), f, p)
        base = pm_rem(pm_mul(base, base, p), f, p)
        e >>= 1
    return result

def pm_div_exact(f, g, p):
    f, g = pm_trim(f, p), pm_trim(g, p)
    inv = pow(g[-1], -1, p)
    q = [0] * (len(f) - len(g) + 1)
    while len(f) >= len(g):
        c = f[-1] * inv % p
        s = len(f) - len(g)
        q[s] = c
        for i, b in enumerate(g):
            f[s + i] = (f[s + i] - c * b) % p
        f = pm_trim(f, p)
    assert not f
    return pm_trim(q, p)

def degree_pattern(f, p):
    """Sorted degrees of the irreducible factors of f mod p, or None if f is not squarefree mod p."""
    f = pm_trim(f, p)
    if len(f) - 1 < 1:
        return []
    df = pm_trim([i * c for i, c in enumerate(f)][1:], p)
    if not df or len(pm_gcd(f, df, p)) != 1:
        return None
    pattern, rest, k = [], f, 0
    xq = [0, 1]
    while len(rest) - 1 > 0:
        k += 1
        if 2 * k > len(rest) - 1:
            pattern.append(len(rest) - 1)
            break
        # xq <- xq^p mod rest
        acc, base, e = [1], pm_rem(xq, rest, p), p
        while e:
            if e & 1:
                acc = pm_rem(pm_mul(acc, base, p), rest, p)
            base = pm_rem(pm_mul(base, base, p), rest, p)
            e >>= 1
        xq = acc
        diff = pm_trim([(a - b) % p for a, b in itertools.zip_longest(xq, [0, 1], fillvalue=0)], p)
        g = pm_gcd(rest, diff, p) if diff else rest
        if len(g) - 1 > 0:
            pattern += [k] * ((len(g) - 1) // k)
            rest = pm_div_exact(rest, g, p)
            xq = pm_rem(xq, rest, p) if len(rest) - 1 > 0 else xq
    return sorted(pattern)

# ----------------------------------------------------------------------------- S1 cghart

def units(n):
    return [a % n for a in range(1, n + 1) if gcd(a, n) == 1] if n > 1 else [0]

def decomposition(n, H, p):
    """(e, f, g) of the prime p in the fixed field of H <= (Z/n)^*, from the cyclotomic decomposition law."""
    v = vp(n, p)
    m = n // p ** v
    U = units(n)
    I = [a for a in U if a % m == 1 % m]
    IH = sorted(set(a * b % n for a in I for b in H))
    e = len(IH) // len(H)
    frob = crt(p % m, m, 1 % (p ** v), p ** v) % n if n > 1 else 0
    IHs = set(IH)
    f, x = 1, frob
    while x not in IHs:
        x = x * frob % n
        f += 1
    g = len(U) // len(H) // (e * f)
    return e, f, g

def quadratic_law(D, p):
    """(e, f, g) of p in Q(sqrt D), D a fundamental discriminant."""
    k = kronecker(D, p)
    return (2, 1, 1) if k == 0 else ((1, 1, 2) if k == 1 else (1, 2, 1))

def fundamental_discriminants(bound):
    out = []
    for D in range(-bound, bound + 1):
        if D in (0, 1):
            continue
        if D % 4 == 1:
            sf = abs(D)
        elif D % 4 == 0 and (D // 4) % 4 in (2, 3):
            sf = abs(D // 4)
        else:
            continue
        if all(sf % (q * q) for q in range(2, isqrt(sf) + 1)):
            out.append(D)
    return out

def euler_factor_from_characters(D, n, p, primitive=True):
    """Coefficients (low first) of prod over {1, chi_D} of (1 - chi(p) z) for Q(sqrt D) inside Q(zeta_n).

    primitive=True uses the primitive characters (conductors 1 and |D|): a character contributes
    a nontrivial factor exactly when its conductor divides m = n / p^(v_p(n)).
    primitive=False uses the level-n characters, which vanish at every p dividing n.
    """
    m = n // p ** vp(n, p)
    vals = []
    for cond, value in ((1, 1), (abs(D), kronecker(D, p))):
        if primitive:
            vals.append(value if m % cond == 0 else 0)
        else:
            vals.append(value if n % p else 0)
    a, b = vals
    return [1, -(a + b), a * b]

def dedekind_factor(e, f, g):
    """(1 - z^f)^g as a coefficient list."""
    out = [1]
    base = [1] + [0] * (f - 1) + [-1]
    for _ in range(g):
        new = [0] * (len(out) + f)
        for i, a in enumerate(out):
            for j, b in enumerate(base):
                new[i + j] += a * b
        out = new
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out

def pad(c, n):
    return list(c) + [0] * (n - len(c))

QUINTIC_A5 = [16, 20, 0, 0, 0, 1]      # x^5 + 20 x + 16

def a5_certificate(f, prime_bound=400):
    """Dedekind-style certificate that a quintic x^5 + a x + b has Galois group A5:
    square discriminant, a 5-cycle and a 3-cycle among the Frobenius cycle types."""
    assert len(f) == 6 and f[5] == 1 and f[2] == f[3] == f[4] == 0
    a, b = f[1], f[0]
    disc = 256 * a ** 5 + 3125 * b ** 4
    square = disc > 0 and isqrt(disc) ** 2 == disc
    seen = set()
    for p in primes_upto(prime_bound):
        pat = degree_pattern(f, p)
        if pat is not None:
            seen.add(tuple(pat))
    even_only = all(t in ((5,), (1, 1, 3), (1, 2, 2), (1, 1, 1, 1, 1)) for t in seen)
    return square and even_only and (5,) in seen and (1, 1, 3) in seen, disc, sorted(seen)

def nonsplit_prime_in_class(f, N, limit=400000):
    """Least prime p = 1 mod N, unramified, at which f does not split into linear factors."""
    p = N + 1
    while p < limit:
        if is_prime(p):
            pat = degree_pattern(f, p)
            if pat is not None and pat != [1] * (len(f) - 1):
                return p
        p += N
    return None

def run_S1(args):
    BOOK.section = "S1"
    print("S1  cghart: primitive-character Euler factors and the A5 obstruction")
    discs = fundamental_discriminants(120)
    cases = bad = 0
    for D in discs:
        for t in (1, 2, 3, 5):
            n = abs(D) * t
            if n > 360:
                continue
            U = units(n)
            H = [a for a in U if kronecker(D, a if a else 1) == 1]
            if 2 * len(H) != len(U):
                bad += 1
                continue
            for p in primes_upto(47):
                e, f, g = decomposition(n, H, p)
                law = quadratic_law(D, p)
                fac = euler_factor_from_characters(D, n, p, primitive=True)
                cases += 1
                if (e, f, g) != law or pad(fac, 3) != pad(dedekind_factor(e, f, g), 3):
                    bad += 1
    BOOK.ok("quadratic subfields: (e,f,g) and primitive Euler factor", bad == 0 and cases > 3000,
            "%d (D, n, p) cases, %d mismatches" % (cases, bad))
    # Q(i) inside Q(zeta_4) at p = 2: m = 1, only the trivial character has conductor dividing m
    e, f, g = decomposition(4, [1], 2)
    fac = euler_factor_from_characters(-4, 4, 2)
    BOOK.ok("Q(i) in Q(zeta_4), p = 2: factor 1 - z, (e,f,g) = (2,1,1)",
            (e, f, g) == (2, 1, 1) and pad(fac, 3) == [1, -1, 0], "factor %s" % fac)
    # full cyclotomic fields: f = ord_m(p), e = phi(p^v)
    cyc_bad = 0
    for n in range(3, 90):
        for p in primes_upto(31):
            v = vp(n, p)
            m = n // p ** v
            e, f, g = decomposition(n, [1 % n], p)
            if e != (p - 1) * p ** (v - 1) * (1 if v else 0) + (0 if v else 1) or f != mult_order(p, m):
                cyc_bad += 1
    BOOK.ok("cyclotomic fields: e = phi(p^v), f = ord_m(p)", cyc_bad == 0, "n < 90, p <= 31")
    # the level-12 characters lose the factor at p = 3 for Q(i) inside Q(zeta_12)
    good = euler_factor_from_characters(-4, 12, 3, primitive=True)
    BOOK.ok("Q(i) in Q(zeta_12), p = 3: primitive product is 1 - z^2", pad(good, 3) == [1, 0, -1], str(good))
    ok5, disc, seen = a5_certificate(QUINTIC_A5)
    BOOK.ok("x^5 + 20x + 16 has Galois group A5 (square disc, 5-cycle, 3-cycle)", ok5,
            "disc = %d = %d^2, cycle types %s" % (disc, isqrt(disc), seen))
    top = 400 if not args.full else 2000
    worst, missing = 0, 0
    for N in range(1, top + 1):
        p = nonsplit_prime_in_class(QUINTIC_A5, N)
        if p is None:
            missing += 1
        else:
            worst = max(worst, p)
    BOOK.ok("every modulus N <= %d has a prime p = 1 mod N that does not split" % top, missing == 0,
            "largest least witness %d" % worst)
    # abelian control: Q(zeta_5) (x^4+x^3+x^2+x+1) splits completely at every p = 1 mod 5
    cyc5 = [1, 1, 1, 1, 1]
    split_ok = all(degree_pattern(cyc5, p) == [1, 1, 1, 1] for p in primes_upto(3000) if p % 5 == 1)
    BOOK.ok("abelian control: p = 1 mod 5 splits completely in Q(zeta_5)", split_ok, "p < 3000")

def controls_S1():
    BOOK.section = "S1"
    bad = euler_factor_from_characters(-4, 12, 3, primitive=False)
    BOOK.control("level-12 characters give the Euler factor of Q(i) at 3",
                 pad(bad, 3) == pad(dedekind_factor(1, 2, 1), 3), "imprimitive product %s" % bad)
    ok, disc, seen = a5_certificate([-2, 0, 0, 0, 0, 1])
    BOOK.control("x^5 - 2 passes the A5 certificate", ok, "disc %d, types %s" % (disc, seen))
    all_split = all(degree_pattern(QUINTIC_A5, p) in (None, [1] * 5)
                    for p in primes_upto(20000) if p % 800 == 1)
    BOOK.control("A5 quintic splits at every p = 1 mod 800 (a Dirichlet factorization of level 800)",
                 all_split, "p < 20000")

# ----------------------------------------------------------------------------- S2 olivier

def det_int(M):
    """Exact integer determinant (Bareiss)."""
    n = len(M)
    if n == 0:
        return 1
    A = [list(r) for r in M]
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]

def lrs_terms(coeffs, init, count):
    """u_{n+k} = sum_i coeffs[i] * u_{n+k-1-i}."""
    u = list(init)
    while len(u) < count:
        u.append(sum(c * u[-1 - i] for i, c in enumerate(coeffs)))
    return u[:count]

def recurrence_from_roots(roots):
    """Recurrence coefficients [c1..ck] of the monic polynomial with the given roots."""
    poly = [1]                      # high degree first
    for r in roots:
        poly = [a - r * b for a, b in zip(poly + [0], [0] + poly)]
    return [-c for c in poly[1:]]

def oliv_u(b, n):
    return (b ** n + 1) * (b ** (2 * n) - b)

def oliv_u_mod(b, n, M):
    return (pow(b, n, M) + 1) * (pow(b, 2 * n, M) - b) % M

def orbit_zero_free(b, M, f):
    """True iff f(b^n mod M) != 0 (mod M) for every n >= 0; the orbit of 1 under x -> b*x is finite."""
    seen, x = set(), 1 % M
    while x not in seen:
        if f(x) % M == 0:
            return False
        seen.add(x)
        x = x * b % M
    return True

def f_oliv(b):
    return lambda x: (x + 1) * (x * x - b)

def f_shift(b):                     # v_n = (b^n + 1)(b^(n+1) - 1), integer zero only at n = -1
    return lambda x: (x + 1) * (b * x - 1)

def prime_power_factors(M):
    out, p = [], 2
    while p * p <= M:
        if M % p == 0:
            q = 1
            while M % p == 0:
                M //= p
                q *= p
            out.append((p, q))
        p += 1
    if M > 1:
        out.append((M, M))
    return out

def oliv_class(b, q):
    """q an odd prime power coprime to b. u_n = 0 (mod q) iff n = c (mod H); returns (H, c, type)."""
    H = mult_order(b, q)
    if H % 2 == 0:
        return H, H // 2, "even"
    return H, ((H + 1) // 2) % H, "odd"

def oliv_predict_zero_free(b, M):
    """Class criterion: no zero mod M iff two of the prime-power classes are incompatible."""
    cls = [oliv_class(b, q) for _, q in prime_power_factors(M)]
    for i in range(len(cls)):
        for j in range(i + 1, len(cls)):
            if (cls[i][1] - cls[j][1]) % gcd(cls[i][0], cls[j][0]) != 0:
                return True
    return False

def oliv_witness(b, p, t):
    """An index n >= 0 with p^(t+1) | u_n (p an odd prime not dividing b)."""
    h = mult_order(b, p)
    return (h // 2) * p ** t if h % 2 == 0 else (h * p ** t + 1) // 2

def single_prime_certificate(b, p, max_k, brute_bound=200000):
    """Does some modulus p^k, k <= max_k, exclude every n >= 0?  Moduli up to brute_bound are searched
    exhaustively along the orbit; above it the explicit witness index is tested."""
    for k in range(1, max_k + 1):
        q = p ** k
        if q <= brute_bound:
            if orbit_zero_free(b, q, f_oliv(b)):
                return True
        elif oliv_u_mod(b, oliv_witness(b, p, k - 1), q) != 0:
            return True
    return False

CARBON_COEFFS = [22, -231, 1460, -5775, 13750, -15625]
CARBON_INIT = [0, 40, 5840, 75240, 500640, 1904040]

def carbon_first_negative(limit=1200):
    u = lrs_terms(CARBON_COEFFS, CARBON_INIT, limit)
    return next((m for m, x in enumerate(u) if x < 0), None), u

def convergents(x, count):
    out, a = [], []
    h0, h1, k0, k1 = 0, 1, 1, 0
    for _ in range(count):
        q = math.floor(x)
        h0, h1 = h1, q * h1 + h0
        k0, k1 = k1, q * k1 + k0
        out.append((h1, k1))
        if x == q:
            break
        x = 1.0 / (x - q)
    return out

def run_S2(args):
    BOOK.section = "S2"
    print("S2  olivier: order-4 family, single-prime obstruction, composite repair and its limits")
    # recurrence, order, zero-freeness
    table = {2: ([15, -70, 120, -64], [-2, 6, 70, 558]),
             4: ([85, -1428, 5440, -4096], [-6, 60, 4284, 265980]),
             6: ([259, -9546, 55944, -46656], [-10, 210, 47730, 10123050])}
    rec_ok = True
    for b in range(2, 41, 2):
        co = recurrence_from_roots([1, b, b * b, b ** 3])
        direct = [oliv_u(b, n) for n in range(40)]
        rec_ok &= lrs_terms(co, direct[:4], 40) == direct
        rec_ok &= det_int([[direct[i + j] for j in range(4)] for i in range(4)]) != 0
        rec_ok &= det_int([[direct[i + j] for j in range(5)] for i in range(5)]) == 0
        if b in table:
            rec_ok &= (co, direct[:4]) == table[b]
        # two-sided zero-freeness: u_n = 0 iff b^(2n) = b iff 2n = 1
        rec_ok &= all(direct[n] != 0 for n in range(40))
        rec_ok &= all((Fraction(1, b ** n) + 1) * (Fraction(1, b ** (2 * n)) - b) < 0 for n in range(1, 40))
    BOOK.ok("recurrence (X-1)(X-b)(X-b^2)(X-b^3), exact order 4, no integer zero", rec_ok,
            "even b <= 40; b = 2: %s init %s" % table[2])
    # single-prime obstruction
    wit = bad = uniq_bad = 0
    types = {"even": 0, "odd": 0}
    for b in range(2, 101, 2):
        for p in primes_upto(199):
            if p == 2 or b % p == 0:
                continue
            h, c, typ = oliv_class(b, p)
            types[typ] += 1
            zeros = [r for r in range(h) if oliv_u_mod(b, r, p) == 0]
            if zeros != [c]:
                uniq_bad += 1
            for t in range(1, 9):
                n = oliv_witness(b, p, t)
                wit += 1
                if n % h != c or oliv_u_mod(b, n, p ** (t + 1)) != 0:
                    bad += 1
    BOOK.ok("every odd p not dividing b: one bad class, zeros modulo p^(t+1)", bad == 0 and uniq_bad == 0
            and wit == 17584, "%d witnesses (t = 1..8), class types %s" % (wit, types))
    sp = [p for p in primes_upto(59) if p > 2 and single_prime_certificate(2, p, 6)]
    BOOK.ok("b = 2: no modulus p^k (3 <= p <= 59, k <= 6) excludes all n", sp == [], "exceptions %s" % sp)
    # composite repair
    rep_ok = True
    for b in range(2, 101, 2):
        M = (b + 1) * (b * b + 1)
        res = [oliv_u_mod(b, n, M) for n in range(8)]
        rep_ok &= (b ** 4 - 1) % M == 0 and mult_order(b, M) == 4 and res[:4] == res[4:]
        rep_ok &= res[0] % (b + 1) == 4 % (b + 1) and res[2] % (b + 1) == 4 % (b + 1)
        rep_ok &= res[1] % (b * b + 1) == (-2 * b) % (b * b + 1) and res[3] % (b * b + 1) == (-2) % (b * b + 1)
        rep_ok &= orbit_zero_free(b, M, f_oliv(b))
    BOOK.ok("repair modulus (b+1)(b^2+1): period 4, residues (4, -2b, 4, -2), no zero", rep_ok,
            "even b <= 100; b = 2: modulus 15, residues %s" % [oliv_u_mod(2, n, 15) for n in range(4)])
    # where the repair succeeds: class criterion against brute force
    mism = total = 0
    least = {}
    for b in (2, 4, 6, 10, 12):
        for M in range(3, 601, 2):
            if gcd(M, b) != 1:
                continue
            brute = orbit_zero_free(b, M, f_oliv(b))
            total += 1
            if brute != oliv_predict_zero_free(b, M):
                mism += 1
            if brute and b not in least:
                least[b] = M
    BOOK.ok("class criterion = brute force for all odd moduli <= 600", mism == 0,
            "%d moduli, least certifying modulus per b: %s" % (total, least))
    # bad-prime moduli
    bp_ok = True
    for b in range(2, 201, 2):
        for p in [q for q in primes_upto(b) if b % q == 0]:
            v = vp(b, p)
            bp_ok &= all(vp(oliv_u(b, n), p) == v for n in range(1, 12))
            bp_ok &= vp(oliv_u(b, 0), p) == (1 if p == 2 else 0)
            bp_ok &= orbit_zero_free(b, p ** (v + 1), f_oliv(b))
    BOOK.ok("bad primes: v_p(u_n) = v_p(b) for n >= 1, modulus p^(v_p(b)+1) excludes n >= 0", bp_ok,
            "even b <= 200; b = 2: u_n = 2 mod 4")
    # break (i): one-sided zero-freeness with a zero at n = -1
    br1 = True
    for b in (2, 4, 6):
        br1 &= all(not orbit_zero_free(b, M, f_shift(b)) for M in range(2, 401) if gcd(M, b) == 1)
        br1 &= orbit_zero_free(b, b if b > 2 else 4, f_shift(b))
        co = recurrence_from_roots([1, b, b * b])
        direct = [(b ** n + 1) * (b ** (n + 1) - 1) for n in range(30)]
        br1 &= lrs_terms(co, direct[:3], 30) == direct and all(direct)
    BOOK.ok("break: (b^n+1)(b^(n+1)-1) has a zero residue for every modulus coprime to b", br1,
            "moduli <= 400, b in {2,4,6}; modulus b (4 for b = 2) excludes n >= 0")
    # break (i'): unit constant term, F_(n+2)
    br2 = True
    for M in range(2, 3001):
        a, c, found = 1 % M, 2 % M, False        # F_2, F_3
        for _ in range(6 * M + 2):
            if a == 0:
                found = True
                break
            a, c = c, (a + c) % M
        br2 &= found
    BOOK.ok("break: F_(n+2) > 0 for n >= 0 but has a zero residue for every modulus", br2, "moduli <= 3000")
    # break (ii): non-simple sequence w_n = (2n+1)(3n+1)
    wn = [6 * n * n + 5 * n + 1 for n in range(40)]
    br3 = lrs_terms([3, -3, 1], wn[:3], 40) == wn and all(wn)
    br3 &= all(any((2 * n + 1) * (3 * n + 1) % M == 0 for n in range(M)) for M in range(1, 3001))
    BOOK.ok("break: (2n+1)(3n+1) has no integer zero but a zero modulo every M", br3,
            "moduli <= 3000, recurrence (X-1)^3")
    # comparison: order-6 positivity witness
    first, u = carbon_first_negative()
    car = recurrence_from_roots([5, 5]) == [10, -25]
    poly = [1]
    for fac in ([1, -5], [1, -5], [1, -6, 25], [1, -6, 25]):
        new = [0] * (len(poly) + len(fac) - 1)
        for i, a in enumerate(poly):
            for j, c in enumerate(fac):
                new[i + j] += a * c
        poly = new
    car &= [-c for c in poly[1:]] == CARBON_COEFFS
    car &= first == 393 and u[0] == 0 and all(x > 0 for x in u[1:393]) and u[393] < 0
    conv = convergents(math.atan2(4, 3) / (2 * math.pi), 8)
    car &= (58, 393) in conv
    BOOK.ok("order-6 witness: (X-5)^2 (X^2-6X+25)^2, u(m) > 0 for 1 <= m <= 392, u(393) < 0", car,
            "u(0) = 0; 58/393 among the convergents %s" % conv[:6])

def controls_S2():
    BOOK.section = "S2"
    BOOK.control("a power of 3 certifies the b = 2 family", single_prime_certificate(2, 3, 12),
                 "moduli 3^k, k <= 12")
    BOOK.control("modulus 5 alone repairs the b = 2 family", orbit_zero_free(2, 5, f_oliv(2)),
                 "u_2 = 70")
    BOOK.control("some modulus <= 3000 certifies (2n+1)(3n+1)",
                 any(all((2 * n + 1) * (3 * n + 1) % M for n in range(M)) for M in range(2, 3001)), "")
    first, _ = carbon_first_negative()
    BOOK.control("order-6 witness turns negative at index 392", first == 392, "first negative %s" % first)
    BOOK.control("modulus 15 certifies the shifted family (b = 2) for n >= 0",
                 orbit_zero_free(2, 15, f_shift(2)), "zero class n = -1 mod 4")

# ----------------------------------------------------------------------------- S3 forks: CM orbit, moving target, ES1

import cmath

EULER_GAMMA = 0.57721566490153286061
STIELTJES_1 = -0.07281584548367672486

def gauss_legendre(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        dp = 1.0
        for _ in range(60):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        xs.append(x)
        ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws

_GL = gauss_legendre(16)

def panel_nodes(upper, width=0.25):
    """Composite 16-point Gauss-Legendre nodes and weights on [0, upper]."""
    count = max(1, int(math.ceil(upper / width)))
    w = upper / count
    out = []
    for k in range(count):
        mid = (k + 0.5) * w
        for x, wt in zip(*_GL):
            out.append((mid + 0.5 * w * x, 0.5 * w * wt))
    return out

def reduced_forms(D):
    """Reduced primitive positive forms (a, b, c) with b^2 - 4ac = -D."""
    out, b = [], D % 2
    while 3 * b * b <= D:
        q = (b * b + D) // 4
        a = max(b, 1)
        while a * a <= q:
            if q % a == 0:
                c = q // a
                if gcd(gcd(a, b), c) == 1:
                    out.append((a, b, c))
                    if 0 < b < a < c:
                        out.append((a, -b, c))
            a += 1
        b += 2
    return out

CUT = 46.0          # exp(-46) < 1.1e-20

def form_raw(a, b, c, D):
    """Raw derivatives (f'(1), f''(1), f'''(1)) of the completed Epstein function of the form,
    from f(1+z) = 1 + z(1+z) int_1^oo (theta(t)-1)(t^(1+z) + t^(-z)) dt/t."""
    s = 2.0 / math.sqrt(D)
    bound = CUT / (math.pi * s)                 # largest admissible value of the integral form
    nmax = isqrt(int(4 * a * bound / D)) + 1
    mmax = isqrt(int(4 * c * bound / D)) + 1
    half = []                                   # one representative of each pair +-(m, n)
    for n in range(0, nmax + 1):
        for m in range(-mmax, mmax + 1):
            if n == 0 and m <= 0:
                continue
            val = a * m * m + b * m * n + c * n * n
            if val <= bound:
                half.append(math.pi * s * val)
    half.sort()
    upper = math.log(CUT / half[0]) + 0.2
    j0 = j1 = j2 = 0.0
    for u, w in panel_nodes(upper):
        t = math.exp(u)
        th = 0.0
        for x in half:
            e = x * t
            if e > CUT:
                break
            th += math.exp(-e)
        th *= 2.0
        j0 += w * th * (t + 1)
        j1 += w * th * u * (t - 1)
        j2 += w * th * u * u * (t + 1)
    return j0, 2 * (j0 + j1), 6 * j1 + 3 * j2

def li_from_raw(a, b, c):
    return a, 2 * a + b - a * a, 3 * a + 3 * (b - a * a) + (c - 3 * a * b + 2 * a ** 3) / 2

def l1_kronecker(a, b, c, D):
    """First Kronecker limit formula: l_1 = 1 + gamma - log(4 pi) - 2 log(sqrt(y) |eta(tau)|^2)."""
    y = math.sqrt(D) / (2 * a)
    q = cmath.exp(2j * math.pi * complex(-b / (2.0 * a), y))
    prod, qn = 1.0, q
    while abs(qn) > 1e-19:
        prod *= abs(1 - qn) ** 2
        qn *= q
    eta2 = math.exp(-math.pi * y / 6) * prod
    return 1 + EULER_GAMMA - math.log(4 * math.pi) - 2 * math.log(math.sqrt(y) * eta2)

def zeta_L_route(D):
    """lambda_1, lambda_2 of zeta_K, K = Q(sqrt(-D)), from zeta(s) L(s, chi_{-D}) and the odd theta
    series psi(t) = sum chi(n) n exp(-pi n^2 t / D); also returns Lambda(1) for the class number formula."""
    nmax = isqrt(int(CUT * D / math.pi)) + 1
    chi = [kronecker(-D, n) if n else 0 for n in range(nmax + 1)]
    upper = math.log(CUT * D / math.pi) + 0.2
    l0 = l1 = l2 = 0.0
    for u, w in panel_nodes(upper):
        t = math.exp(u)
        k = math.pi * t / D
        psi = 0.0
        for n in range(1, nmax + 1):
            e = k * n * n
            if e > CUT:
                break
            if chi[n]:
                psi += chi[n] * n * math.exp(-e)
        st = math.sqrt(t)
        hu = 0.5 * u
        l0 += w * psi * (t + st)
        l1 += w * psi * hu * (t - st)
        l2 += w * psi * hu * hu * (t + st)
    r1 = l1 / l0
    lam1 = 1 + EULER_GAMMA / 2 - math.log(2) - 0.5 * math.log(math.pi) + r1
    c2 = -0.5 - STIELTJES_1 - EULER_GAMMA ** 2 / 2 + math.pi ** 2 / 12 + 0.5 * (l2 / l0 - r1 * r1 - math.pi ** 2 / 24)
    return lam1, 2 * (lam1 + c2), l0

def orbit_data(D):
    forms = reduced_forms(D)
    raws, cache = [], {}
    for (a, b, c) in forms:
        key = (a, abs(b), c)
        if key not in cache:
            cache[key] = form_raw(a, abs(b), c, D)
        raws.append(cache[key])
    h = len(forms)
    ls = [li_from_raw(*r) for r in raws]
    mean_raw = [sum(r[i] for r in raws) / h for i in range(3)]
    lam = li_from_raw(*mean_raw)
    e_l1 = sum(l[0] for l in ls) / h
    e_l2 = sum(l[1] for l in ls) / h
    e_l3 = sum(l[2] for l in ls) / h
    var = sum((l[0] - e_l1) ** 2 for l in ls) / h
    cov = sum((l[0] - e_l1) * (l[1] - e_l2) for l in ls) / h
    third = sum((l[0] - e_l1) ** 3 for l in ls) / h
    return {"forms": forms, "raw": raws, "l": ls, "lam": lam, "El2": e_l2, "Var": var,
            "lam3_mix": e_l3 + 1.5 * cov + 0.5 * third, "h": h}

# 48-digit PARI/GP values (Epstein route per class, zeta*L route for the orbit), recorded on the worker
CM167 = {
    (1, 1, 42): (3.946729073593152, 3.505768071150465, 4.689659257008760),
    (2, 1, 21): (1.256682563498426, 3.977623600194193, 6.080591645869959),
    (3, 1, 14): (0.534419094892248, 1.992062388941945, 3.990688149521698),
    (6, 1, 7): (0.103826491656199440, 0.414343559967877555, 0.928685920428467),
    (4, 3, 11): (0.258122328570682004, 1.011905628989101634, 2.202393260092345),
    (6, 5, 8): (0.095846252319140377, 0.382913146077173804, 0.859789403047181),
}
CM_ORBIT = {      # D: (h, E l_2, Var l_1, lambda_2)
    167: (11, 1.73304224722645874915, 1.18153122701999480449, 2.91457347424645355364),
    239: (15, 1.50161986247315, 1.59565955693859, 3.09727941941174),
    311: (19, 1.24598888136614, 1.94253590693802, 3.18852478830416),
    479: (25, 0.74205150173391, 2.83284268974848, 3.57489419148239),
    283: (3, -0.987584263002325, 6.982258909536994, 5.994674646534669),
}
CM167_LAM1, CM167_LAM3 = 0.76768386686059493662, 6.02446193580392493754
CM167_PAIR_DA, CM167_PAIR_VALUE = 0.0079802393370590638, -6.3684219876744885e-5
# dmax: (fundamental discriminants, classes, count of E l_2 < 0, first such D, argmin lambda_2, min lambda_2,
#        argmin E l_2, min E l_2), from the PARI/GP scans
CM_SCAN = {1000: (305, 2941, 179, 283, 3, 0.3184623726687908541, 907, -25.988797554308614494),
           6000: (1825, 43395, 1699, 283, 3, 0.3184623726687908541, 5923, -146.945602655633)}

def pair_kernel(x, y):
    """K(x, y) = (l_2(x) + l_2(y))/2 + (l_1(x) - l_1(y))^2/2 with x, y = (l_1, l_2)."""
    return 0.5 * (x[1] + y[1]) + 0.5 * (x[0] - y[0]) ** 2

def cm_scan(dmax):
    """Orbit lambda_2 (zeta*L route) and Var(l_1) (Kronecker route) for every fundamental -D, 3 <= D <= dmax."""
    fund = classes = neg = 0
    first = None
    min_lam, min_lam_d, min_e, min_e_d, max_diff = 1e9, 0, 1e9, 0, 0.0
    cnf_bad = 0
    for D in range(3, dmax + 1):
        if -D not in _FUND_CACHE:
            continue
        forms = reduced_forms(D)
        h = len(forms)
        lam1, lam2, l0 = zeta_L_route(D)
        w = 6 if D == 3 else (4 if D == 4 else 2)
        if abs(l0 - 2 * h * math.sqrt(D) / w) > 1e-9 * max(1.0, l0):
            cnf_bad += 1
        vals = [l1_kronecker(a, b, c, D) for (a, b, c) in forms]
        mean = sum(vals) / h
        var = sum((v - mean) ** 2 for v in vals) / h
        e = lam2 - var
        fund += 1
        classes += h
        max_diff = max(max_diff, abs(mean - lam1))
        if lam2 < min_lam:
            min_lam, min_lam_d = lam2, D
        if e < min_e:
            min_e, min_e_d = e, D
        if e < 0:
            neg += 1
            if first is None:
                first = D
    return fund, classes, neg, first, min_lam_d, min_lam, min_e_d, min_e, max_diff, cnf_bad

_FUND_CACHE = set()

# --- exact integer polynomials (low degree first) for the moving-target count

def ip_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def ip_add(p, q, sign=1):
    n = max(len(p), len(q))
    return ip_trim([(p[i] if i < len(p) else 0) + sign * (q[i] if i < len(q) else 0) for i in range(n)])

def ip_mul(p, q):
    if not p or not q:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return ip_trim(out)

def ip_deriv(p):
    return ip_trim([i * c for i, c in enumerate(p)][1:])

def ip_prim(p):
    p = ip_trim(p)
    if not p:
        return []
    g = 0
    for c in p:
        g = gcd(g, c)
    if p[-1] < 0:
        g = -g
    return [c // g for c in p]

def ip_prem(a, b):
    a = list(a)
    db, lb = len(b) - 1, b[-1]
    while a and len(a) - 1 >= db:
        la, s = a[-1], len(a) - 1 - db
        a = [lb * x for x in a]
        for i, c in enumerate(b):
            a[s + i] -= la * c
        a = ip_trim(a)
    return a

def ip_gcd(a, b):
    a, b = ip_prim(a), ip_prim(b)
    if not a:
        return b
    while b:
        a, b = b, ip_prim(ip_prem(a, b))
    return a

def ip_divexact(a, b):
    """a / b for primitive b dividing the primitive polynomial a (Gauss)."""
    a = list(a)
    q = [0] * (len(a) - len(b) + 1)
    while a and len(a) >= len(b):
        s = len(a) - len(b)
        assert a[-1] % b[-1] == 0
        c = a[-1] // b[-1]
        q[s] = c
        for i, x in enumerate(b):
            a[s + i] -= c * x
        a = ip_trim(a)
    assert not a
    return ip_trim(q)

def ip_deg(p):
    return len(p) - 1

def ip_rad(p):
    p = ip_prim(p)
    if ip_deg(p) < 1:
        return [1] if p else []
    return ip_divexact(p, ip_gcd(p, ip_deriv(p)))

def ip_strip(w, g):
    """The part of w coprime to g."""
    w = ip_prim(w)
    while True:
        c = ip_gcd(w, g)
        if ip_deg(c) < 1:
            return w
        w = ip_divexact(w, c)

INF = "inf"

def mt_value(P, Q, point):
    """f(point) for f = P/Q in lowest terms, point in {0, 1, INF}; values are Fractions or INF."""
    if point == INF:
        if ip_deg(P) > ip_deg(Q):
            return INF
        if ip_deg(P) < ip_deg(Q):
            return Fraction(0)
        return Fraction(P[-1], Q[-1])
    num = sum(c * point ** i for i, c in enumerate(P))
    den = sum(c * point ** i for i, c in enumerate(Q))
    return INF if den == 0 else Fraction(num, den)

def moving_target(P, Q):
    """All counts for f = P/Q (coprime integer polynomials, f not the identity, f not constant 0, 1, inf).
    Returns a dict, or None when f is excluded."""
    P, Q = ip_trim(P), ip_trim(Q)
    if not P or not Q or ip_deg(ip_gcd(P, Q)) >= 1:
        return None
    PmQ = ip_add(P, Q, -1)
    fixp = ip_add(P, [0] + Q, -1)                      # P - tQ
    if not PmQ or not fixp:
        return None
    d = max(ip_deg(P), ip_deg(Q))
    T = (Fraction(0), Fraction(1), INF)
    val = {c: mt_value(P, Q, c) for c in (0, 1, INF)}
    in_t = lambda v: v == INF or v in (0, 1)
    m = int(val[0] == 0) + int(val[1] == 1) + int(val[INF] == INF)
    # total count, straight from the definition of S(f)
    rad = [1]
    for fac in ([0, 1], [-1, 1], P, Q, PmQ, fixp):
        r = ip_rad(fac)
        rad = ip_mul(rad, ip_divexact(r, ip_gcd(r, rad)))
    size = 1 + ip_deg(rad)
    out = {"d": d, "m": m, "S": size, "bound": 2 * d + 3 - m}
    if d == 0:
        return out
    pre = (ip_deg(ip_rad(P)) + int(val[INF] == 0) + ip_deg(ip_rad(Q)) + int(val[INF] == INF)
           + ip_deg(ip_rad(PmQ)) + int(val[INF] == 1))
    nfix = ip_deg(ip_rad(fixp)) + int(val[INF] == INF)
    n1 = sum(1 for c in (0, 1, INF) if not in_t(val[c]))
    W = ip_add(ip_mul(ip_deriv(P), Q), ip_mul(P, ip_deriv(Q)), -1)
    if val[INF] == INF:
        e_inf = ip_deg(P) - ip_deg(Q)
    elif val[INF] == 0:
        e_inf = ip_deg(Q) - ip_deg(P)
    else:
        e_inf = ip_deg(Q) - ip_deg(ip_add([Q[-1] * c for c in P], [P[-1] * c for c in Q], -1))
    rt = ip_deg(ip_strip(W, ip_mul(ip_mul(P, Q), PmQ))) + (0 if in_t(val[INF]) else e_inf - 1)
    out.update({"pre": pre, "fix": nfix, "n1": n1, "n2": nfix - m, "J": d + 1 - nfix, "Rt": rt,
                "rh": ip_deg(W) + e_inf - 1 == 2 * d - 2})
    return out

def mt_family(coeffs, length):
    seen = 0
    for P in itertools.product(coeffs, repeat=length):
        for Q in itertools.product(coeffs, repeat=length):
            g = 0
            for c in P + Q:
                g = gcd(g, c)
            lead = next((c for c in reversed(Q) if c), 0)
            if g != 1 or lead <= 0:
                continue
            r = moving_target(list(P), list(Q))
            if r is not None:
                seen += 1
                yield r

def mt_check(records):
    stats = {"maps": 0, "bad": 0, "equal": 0, "J>0": 0, "maxdeg": 0}
    for r in records:
        stats["maps"] += 1
        stats["maxdeg"] = max(stats["maxdeg"], r["d"])
        ok = r["S"] >= r["bound"]
        if r["d"] >= 1:
            ok &= r["rh"] and r["pre"] == r["d"] + 2 + r["Rt"]
            ok &= r["S"] == r["d"] + 2 + r["Rt"] + r["n1"] + r["n2"]
            ok &= r["Rt"] + r["n1"] >= r["J"] and r["S"] - r["bound"] == r["Rt"] + r["n1"] - r["J"]
            stats["J>0"] += int(r["J"] > 0)
        else:
            ok &= r["S"] == 4
        stats["equal"] += int(r["S"] == r["bound"])
        stats["bad"] += int(not ok)
    return stats

def small_tower(k, x):
    for _ in range(k):
        x = 2 ** x
    return x

def run_S3(args):
    BOOK.section = "S3"
    print("S3  forks: CM orbit average at -167, moving-target count, sum-product constants")
    for D in fundamental_discriminants(6000 if args.full else 1000):
        if D < 0:
            _FUND_CACHE.add(D)
    o = orbit_data(167)
    tol = 2e-9
    per = all(abs(o["l"][i][k] - CM167[(a, abs(b), c)][k]) < tol
              for i, (a, b, c) in enumerate(o["forms"]) for k in range(3))
    BOOK.ok("D = 167: 11 classes, per-class l_1, l_2, l_3 match the recorded values", o["h"] == 11 and per,
            "principal l_2 = %.12f" % o["l"][o["forms"].index((1, 1, 42))][1])
    kron = max(abs(l1_kronecker(a, b, c, 167) - o["l"][i][0]) for i, (a, b, c) in enumerate(o["forms"]))
    BOOK.ok("D = 167: l_1 from the Kronecker limit formula = Mellin value", kron < 1e-11, "max diff %.1e" % kron)
    h, el2, var, lam2 = CM_ORBIT[167]
    mix = abs(o["lam"][1] - (o["El2"] + o["Var"]))
    mix3 = abs(o["lam"][2] - o["lam3_mix"])
    BOOK.ok("D = 167: orbit lambda_2 = E l_2 + Var(l_1) > 0", mix < 1e-11 and abs(o["El2"] - el2) < tol
            and abs(o["Var"] - var) < tol and abs(o["lam"][1] - lam2) < tol and o["lam"][1] > 0,
            "E l_2 = %.12f, Var = %.12f, lambda_2 = %.12f" % (o["El2"], o["Var"], o["lam"][1]))
    BOOK.ok("D = 167: lambda_3 mixture identity and value", mix3 < 1e-10 and abs(o["lam"][2] - CM167_LAM3) < 1e-8
            and abs(o["lam"][0] - CM167_LAM1) < tol, "lambda_1 = %.12f, lambda_3 = %.10f" % (o["lam"][0], o["lam"][2]))
    z1, z2, l0 = zeta_L_route(167)
    BOOK.ok("D = 167: zeta*L(chi) route gives the same lambda_1, lambda_2", abs(z1 - o["lam"][0]) < tol
            and abs(z2 - o["lam"][1]) < tol and abs(l0 - 11 * math.sqrt(167)) < 1e-9,
            "lambda_2 = %.12f, Lambda(1) = h sqrt(D) = %.9f" % (z2, l0))
    i1, i2 = o["forms"].index((6, 1, 7)), o["forms"].index((6, 5, 8))
    x, y = o["l"][i1][:2], o["l"][i2][:2]
    quad = pair_kernel(x, x) - 2 * pair_kernel(x, y) + pair_kernel(y, y)
    da = x[0] - y[0]
    first_cos = 4 * math.sqrt(3) * math.exp(-2 * math.pi * math.sqrt(167) / 12)
    BOOK.ok("D = 167: signed pair (6,1,7) - (6,5,8) has kernel value -(Delta a)^2 < 0",
            abs(quad + da * da) < 1e-12 and abs(da - CM167_PAIR_DA) < tol and quad < 0
            and abs(quad - CM167_PAIR_VALUE) < 1e-10 and abs(da - first_cos) < 2e-5,
            "Delta a = %.12f, value = %.6e" % (da, quad))
    tab_ok, lines = True, []
    for D in (239, 311, 479, 283):
        oo = orbit_data(D)
        h, el2, var, lam2 = CM_ORBIT[D]
        zz = zeta_L_route(D)
        tab_ok &= oo["h"] == h and abs(oo["El2"] - el2) < 1e-8 and abs(oo["Var"] - var) < 1e-8
        tab_ok &= abs(oo["lam"][1] - lam2) < 1e-8 and abs(zz[1] - lam2) < 1e-8
        lines.append("%d: %.6f" % (D, oo["lam"][1]))
    BOOK.ok("D = 239, 311, 479, 283: orbit values by both routes", tab_ok, ", ".join(lines))
    o283 = orbit_data(283)
    BOOK.ok("D = 283: mean of pointwise l_2 is negative, orbit lambda_2 positive",
            o283["El2"] < -0.98 and o283["lam"][1] > 5.99,
            "E l_2 = %.9f, Var = %.9f, lambda_2 = %.9f" % (o283["El2"], o283["Var"], o283["lam"][1]))
    # the fork's own record (chapter 50, CM3 and CM4): single points and principal classes
    pt = lambda x, y: li_from_raw(*form_raw(1.0, -2.0 * x, x * x + y * y, 4.0 * y * y))[1]
    rec = {7.0: 2.056, 8.0: -1.842, 12.0: -34.39, 40.0: -1134.9}
    rec_ok = all(abs(pt(0.0, y) - v) < 0.6 * 10 ** -(3 if abs(v) < 10 else 2 if abs(v) < 100 else 1) for y, v in rec.items())
    lo, hi = 7.0, 8.0
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if pt(0.0, mid) > 0 else (lo, mid)
    shift = abs(pt(-0.5, lo) - pt(0.0, lo))
    princ = {D: li_from_raw(*form_raw(1, D % 2, (D % 2 + D) // 4, D))[1] for D in sorted(-d for d in _FUND_CACHE if d >= -1000)}
    negp = sorted(D for D, v in princ.items() if v < 0)
    posp = sorted(D for D, v in princ.items() if v >= 0)
    want = {239: -0.63, 311: -6.24, 479: -23.04}
    BOOK.ok("fork record: lambda_2({iy}) at y = 7, 8, 12, 40; sign change at y = 7.5774; principal classes",
            rec_ok and abs(lo - 7.577444) < 2e-6 and shift < 1e-9 and all(abs(princ[D] - v) < 0.006 for D, v in want.items())
            and negp[0] == 231 and posp[-1] == 228 and len(negp) == 235,
            "4 y^2 = %.3f; principal l_2 < 0 exactly for the %d fundamental D in [231, 1000]; 239: %.4f, 311: %.4f, 479: %.4f"
            % (4 * lo * lo, len(negp), princ[239], princ[311], princ[479]))
    dmax = 6000 if args.full else 1000
    sc = cm_scan(dmax)
    ref = CM_SCAN.get(dmax)
    scan_ok = (sc[9] == 0 and sc[8] < 1e-9 and sc[5] > 0 and sc[:5] == ref[:5] and abs(sc[5] - ref[5]) < 1e-9
               and sc[6] == ref[6] and abs(sc[7] - ref[7]) < 1e-6)
    BOOK.ok("scan D <= %d: orbit lambda_2 > 0 always, mean l_2 negative for most D" % dmax, scan_ok,
            "%d discriminants, %d classes, E l_2 < 0 for %d (first D = %s), min lambda_2 = %.10f at D = %d, "
            "min E l_2 = %.6f at D = %d" % (sc[0], sc[1], sc[2], sc[3], sc[5], sc[4], sc[7], sc[6]))
    # moving-target count
    st1 = mt_check(mt_family((-1, 0, 1), 4))
    st2 = mt_check(mt_family((-2, -1, 0, 1, 2), 3))
    BOOK.ok("moving target: #S = d+2+R_t+n_1+n_2 and R_t+n_1 >= J (so #S >= 2d+3-m)",
            st1["bad"] == 0 and st2["bad"] == 0 and st1["maps"] > 2000 and st2["maps"] > 4000,
            "%d maps of degree <= 3 (coefficients in -1..1), %d of degree <= 2 (coefficients in -2..2); "
            "equality %d + %d times, J > 0 %d + %d times"
            % (st1["maps"], st2["maps"], st1["equal"], st2["equal"], st1["J>0"], st2["J>0"]))
    eq = True
    for k in range(2, 13):
        r = moving_target([0] * k + [1], [1])
        eq &= r["S"] == 2 * k == r["bound"] and r["m"] == 3 and r["J"] == r["Rt"] == r["n1"] == 0
    BOOK.ok("moving target: t^k attains equality, #S = 2k", eq, "k = 2..12")
    par = moving_target([0, 1, 1], [1])            # t + t^2: parabolic fixed point at 0 of multiplicity 2
    BOOK.ok("moving target: parabolic example t + t^2", par["J"] == 1 and par["Rt"] + par["n1"] >= 1
            and par["S"] >= par["bound"], str({k: par[k] for k in ("d", "m", "S", "bound", "J", "Rt", "n1", "n2")}))
    # ES1 constants
    es = True
    for h in range(2, 9):
        for n in range(0, 9):
            for d in range(0, 5):
                x = 10 ** 9 * h ** 4 * (n + 1) ** 2 + d
                es &= 10 ** 9 * ((h * h * (n + 1) - 1) + 1) ** 2 + d == x
    for k, top in ((2, 5), (3, 3)):
        for x in range(1, top + 1):
            for h in range(1, x + 1):
                es &= 2 ** h * small_tower(k, x) <= small_tower(k, x + 1)
    BOOK.ok("sum-product constants: N_0(d, h^2(n+1)-1) = T(x), 2^h T(x) <= T(x+1)", es,
            "x = 10^9 h^4 (n+1)^2 + d; tower inequality (h <= x) on towers of height 2 and 3")

def controls_S3():
    BOOK.section = "S3"
    o = orbit_data(167)
    i1, i2 = o["forms"].index((6, 1, 7)), o["forms"].index((6, 5, 8))
    x, y = o["l"][i1][:2], o["l"][i2][:2]
    quad = pair_kernel(x, x) - 2 * pair_kernel(x, y) + pair_kernel(y, y)
    BOOK.control("the lambda_2 pair kernel is conditionally positive at -167", quad >= 0, "value %.3e" % quad)
    o283 = orbit_data(283)
    BOOK.control("orbit positivity at -283 follows from a nonnegative mean of l_2", o283["El2"] >= 0,
                 "E l_2 = %.6f" % o283["El2"])
    v228 = li_from_raw(*form_raw(1, 0, 57, 228))[1]
    BOOK.control("the principal class alone already has the wrong sign at D = 228", v228 < 0, "l_2 = %.6f" % v228)
    r = moving_target([0, 0, 0, 1], [1])
    BOOK.control("#S >= 2d + 4 - m (one more than the moving-target bound) on t^3", r["S"] >= r["bound"] + 1,
                 "#S = %d, 2d+3-m = %d" % (r["S"], r["bound"]))
    stats = {"viol": 0, "maps": 0}
    for rec in mt_family((-1, 0, 1), 3):
        stats["maps"] += 1
        if rec["d"] >= 1 and rec["Rt"] < rec["J"]:
            stats["viol"] += 1
    BOOK.control("R_t >= J without the n_1 term", stats["viol"] == 0,
                 "%d of %d maps violate it" % (stats["viol"], stats["maps"]))
    BOOK.control("2^h T(x) <= T(x+1) already for towers of height 1", 2 ** 2 * small_tower(1, 3) <= small_tower(1, 4),
                 "h = 2, x = 3: 32 > 16")

# ----------------------------------------------------------------------------- S4 grogan: sandwich = determinant bound

def sandwich_slack(E, A, R, logd, logfact, logdet, w, short):
    """Right side minus left side of the short-column sandwich, and its three-term decomposition.
    All arguments are exact rationals; the logarithms enter linearly, so they are free symbols here."""
    N = len(w)
    lhs = len(short) * R + (N - len(short)) * A
    rhs = E + 2 * logd + 2 * logfact + sum(2 * w[j] for j in range(N) if j not in short)
    t1 = E + 2 * logd + 2 * logdet - N * A                 # slope comparison: N A <= E + 2 log(d |det B|)
    t2 = 2 * (logfact + sum(w) - logdet)                   # determinant bound: |det B| <= N! prod exp(w_j)
    t3 = sum(A - R - 2 * w[j] for j in short)              # shortness: 2 w_j <= A - R on the short columns
    return rhs - lhs, (t1, t2, t3)

def max_det_pm1(N):
    """Largest determinant of an N x N matrix with entries +-1 (via (N-1) x (N-1) matrices with entries 0, 1)."""
    if N == 1:
        return 1
    k = N - 1
    best = 0
    rows = [[(r >> i) & 1 for i in range(k)] for r in range(1, 2 ** k)]
    for combo in itertools.combinations(rows, k):
        best = max(best, abs(det_int(combo)))
    return 2 ** k * best

def sylvester(k):
    H = [[1]]
    for _ in range(k):
        H = [r + r for r in H] + [r + [-x for x in r] for r in H]
    return H

def frac_det(M):
    n = len(M)
    A = [[Fraction(x) for x in r] for r in M]
    det = Fraction(1)
    for k in range(n):
        piv = next((i for i in range(k, n) if A[i][k] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            det = -det
        det *= A[k][k]
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            if f:
                for j in range(k, n):
                    A[i][j] -= f * A[k][j]
    return det

def confluent_vandermonde(nodes, m):
    """Hasse-derivative rows: for each node x and k < m the row [C(j, k) x^(j-k)], j < m * len(nodes)."""
    size = m * len(nodes)
    rows = []
    for x in nodes:
        x = Fraction(x)
        for k in range(m):
            rows.append([math.comb(j, k) * x ** (j - k) if j >= k else Fraction(0) for j in range(size)])
    return rows

def radical(n):
    r, p = 1, 2
    n = abs(n)
    while p * p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p += 1
    return r * (n if n > 1 else 1)

def smith_exponents_int(M, p):
    """p-adic Smith exponents of an integer matrix from its determinantal divisors (None for vanishing minors)."""
    n = len(M)
    out, prev = [], 0
    for k in range(1, n + 1):
        g = 0
        for rows in itertools.combinations(range(n), k):
            for cols in itertools.combinations(range(n), k):
                g = gcd(g, det_int([[M[i][j] for j in cols] for i in rows]))
        if g == 0:
            break
        v = vp(g, p)
        out.append(v - prev)
        prev = v
    return out

def run_S4(args):
    BOOK.section = "S4"
    print("S4  grogan: the short-column sandwich reduces to one determinant bound")
    rnd = random.Random(4)
    bad = 0
    for _ in range(4000):
        N = rnd.randint(1, 7)
        short = set(j for j in range(N) if rnd.random() < 0.6)
        vals = [Fraction(rnd.randint(-900, 900), rnd.randint(1, 60)) for _ in range(6 + N)]
        slack, terms = sandwich_slack(vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6:], short)
        bad += slack != sum(terms)
    BOOK.ok("slack identity: RHS - LHS = (slope) + 2 (determinant bound) + (shortness)", bad == 0,
            "4000 random rational instances, N <= 7")
    # numeric replay with actual matrices
    viol = tight = 0
    for _ in range(1500):
        N = rnd.randint(1, 5)
        caps = [rnd.randint(1, 30) for _ in range(N)]
        B = [[rnd.randint(-caps[j], caps[j]) for j in range(N)] for _ in range(N)]
        det = abs(det_int(B))
        if det == 0:
            continue
        d = rnd.randint(1, 50)
        w = [math.log(c) for c in caps]
        A = rnd.uniform(0.5, 9.0)
        E = N * A - 2 * math.log(d * det) + rnd.choice([0.0, rnd.uniform(0, 5)])   # slope comparison holds
        short = [j for j in range(N) if rnd.random() < 0.5]
        R = min([A - 2 * w[j] for j in short], default=A) - rnd.choice([0.0, rnd.uniform(0, 3)])
        lhs = len(short) * R + (N - len(short)) * A
        rhs = E + 2 * math.log(d) + 2 * math.log(math.factorial(N)) + sum(2 * w[j] for j in range(N) if j not in short)
        viol += lhs > rhs + 1e-9
        tight += abs(rhs - lhs) < 1e-9
    BOOK.ok("sandwich follows from slope comparison + Leibniz bound + shortness", viol == 0,
            "1500 random integer matrices; equality cases %d (only N <= 2 can be tight)" % tight)
    # determinant bounds
    dn = [max_det_pm1(N) for N in range(1, 6 if not args.full else 7)]
    known = [1, 2, 4, 16, 48, 160]
    det_ok = dn == known[:len(dn)]
    for _ in range(3000):
        N = rnd.randint(1, 5)
        caps = [rnd.randint(1, 9) for _ in range(N)]
        B = [[rnd.choice([-caps[j], caps[j], rnd.randint(-caps[j], caps[j])]) for j in range(N)] for _ in range(N)]
        det = abs(det_int(B))
        prod = 1
        for c in caps:
            prod *= c
        det_ok &= det <= dn[N - 1] * prod and det * det <= N ** N * prod * prod and det <= math.factorial(N) * prod
        had = 1
        for j in range(N):
            had *= sum(B[i][j] ** 2 for i in range(N))
        det_ok &= det * det <= had
    BOOK.ok("|det B| <= D_N prod c_j <= N^(N/2) prod c_j <= N! prod c_j", det_ok,
            "max +-1 determinants D_N = %s; 3000 random matrices" % dn)
    fact_ok = all(N ** N <= math.factorial(N) ** 2 for N in range(1, 201))
    fact_ok &= [N for N in range(1, 201) if N ** N == math.factorial(N) ** 2] == [1, 2]
    syl = all(abs(det_int(sylvester(k))) ** 2 == (2 ** k) ** (2 ** k) for k in range(1, 5))
    BOOK.ok("N^N <= (N!)^2 with equality only at N = 1, 2; Sylvester matrices attain N^(N/2)", fact_ok and syl,
            "N <= 200; orders 2, 4, 8, 16")
    gaps = ["N=%d: %.4f" % (N, 2 * math.log(math.factorial(N)) - 2 * math.log(dn[N - 1])) for N in range(3, len(dn) + 1)]
    BOOK.ok("the published constant 2 log N! is never attained for N >= 3",
            all(math.factorial(N) > dn[N - 1] for N in range(3, len(dn) + 1)), "excess 2 log(N!/D_N): " + ", ".join(gaps))
    # rank-one barrier and the Reyssat triple
    c = 23 ** 5
    rey = 2 + 3 ** 10 * 109 == c and radical(2 * 3 ** 10 * 109 * c) == 15042
    q = math.log(c) / math.log(15042)
    BOOK.ok("rank-one barrier 2 log 23^5 = 31.35494; Reyssat 2 + 3^10 109 = 23^5, rad 15042", rey
            and abs(2 * math.log(c) - 31.35494) < 5e-6 and abs(q - 1.62991) < 1e-5, "quality %.6f" % q)
    # confluent Vandermonde determinants
    cv = True
    for (a, b) in ((1, 2), (1, 8), (5, 27), (2, 3 ** 10 * 109)):
        cc = a + b
        for m in range(1, 5):
            cv &= frac_det(confluent_vandermonde([0, 1, Fraction(a, cc)], m)) == Fraction(-a * b, cc * cc) ** (m * m)
            cv &= frac_det(confluent_vandermonde([0, cc, a], m)) == Fraction(-a * b * cc) ** (m * m)
    BOOK.ok("confluent determinants: nodes (0,1,a/c) give (-ab/c^2)^(m^2), nodes (0,c,a) give (-abc)^(m^2)", cv,
            "4 triples, m = 1..4")
    # the hypothesis sees the determinant only
    p = 5
    s1, s2 = smith_exponents_int([[p * p, 0], [0, 1]], p), smith_exponents_int([[p, 0], [0, p]], p)
    in_image = lambda col, diag: all(vp(c, p) >= vp(dd, p) for c, dd in zip(col, diag))
    BOOK.ok("determinant divisibility does not see the lattice: equal determinants, different cokernels",
            s1 == [0, 2] and s2 == [1, 1] and not in_image([1, 0], [p, 1]) and in_image([0, p], [p, 1]),
            "diag(p^2,1) vs diag(p,p); column (1,0) of diag(1,p) is outside diag(p,1) Z_p^2")
    # reverse construction: twist valuations t_p = -v_p(z); a multiplier with valuations u_p costs
    # sum_p (max(0, 2 t_p - u_p) + u_p) log p, minimal exactly when u_p <= 2 t_p, e.g. H = z^-2
    rev = True
    for _ in range(300):
        z = rnd.randint(2, 10 ** 6)
        for pp, _q in prime_power_factors(z):
            t = -vp(z, pp)
            costs = {u: max(0, 2 * t - u) + u for u in range(2 * t - 6, 7)}
            rev &= min(costs.values()) == 2 * t == costs[2 * t] and costs[t] == t > 2 * t
            rev &= all((c == 2 * t) == (u <= 2 * t) for u, c in costs.items())
    BOOK.ok("reverse construction: minimal budget -2 log z (multiplier z^-2), so existence <=> N A <= E + 2 log z",
            rev, "300 random z; the multiplier 1/z costs -log z")

def controls_S4():
    BOOK.section = "S4"
    rnd = random.Random(5)
    ok = True
    for _ in range(200):
        N = rnd.randint(2, 6)
        short = set(range(N // 2))
        vals = [Fraction(rnd.randint(-900, 900), rnd.randint(1, 60)) for _ in range(6 + N)]
        slack, (t1, t2, t3) = sandwich_slack(vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6:], short)
        ok &= slack == t1 + t2 / 2 + t3
    BOOK.control("slack identity with coefficient 1 on the determinant term", ok, "200 random instances")
    BOOK.control("N! <= N^(N/2) for N = 3..12", all(math.factorial(N) ** 2 <= N ** N for N in range(3, 13)), "")
    BOOK.control("a +-1 matrix of order 3 reaches the Hadamard bound", max_det_pm1(3) ** 2 == 27, "D_3 = %d" % max_det_pm1(3))
    z = 2 ** 3 * 7
    cost = lambda u_of: sum((max(0, -2 * vp(z, p) - u_of(p)) + u_of(p)) * math.log(p) for p, _ in prime_power_factors(z))
    BOOK.control("the multiplier 1/z attains the minimal budget -2 log z",
                 abs(cost(lambda p: -vp(z, p)) + 2 * math.log(z)) < 1e-9,
                 "z = 56: cost %.4f against %.4f" % (cost(lambda p: -vp(z, p)), -2 * math.log(z)))

# ----------------------------------------------------------------------------- S5 ruach-tov: saturated image, fixtures

def rank_mod(M, p):
    A = [[x % p for x in r] for r in M]
    rank, rows, cols = 0, len(A), len(A[0]) if A else 0
    for c in range(cols):
        piv = next((i for i in range(rank, rows) if A[i][c]), None)
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][c], -1, p)
        A[rank] = [x * inv % p for x in A[rank]]
        for i in range(rows):
            if i != rank and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[rank])]
        rank += 1
    return rank

def kernel_mod(M, p):
    """Basis of the kernel of M over F_p."""
    rows, n = len(M), len(M[0])
    A = [[x % p for x in r] for r in M]
    pivots, rank = [], 0
    for c in range(n):
        piv = next((i for i in range(rank, rows) if A[i][c]), None)
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][c], -1, p)
        A[rank] = [x * inv % p for x in A[rank]]
        for i in range(rows):
            if i != rank and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[rank])]
        pivots.append(c)
        rank += 1
    basis = []
    for free in range(n):
        if free in pivots:
            continue
        v = [0] * n
        v[free] = 1
        for i, c in enumerate(pivots):
            v[c] = (-A[i][free]) % p
        basis.append(v)
    return basis

def rank_q(M):
    A = [[Fraction(x) for x in r] for r in M]
    rank, rows, cols = 0, len(A), len(A[0]) if A else 0
    for c in range(cols):
        piv = next((i for i in range(rank, rows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        for i in range(rank + 1, rows):
            if A[i][c] != 0:
                f = A[i][c] / A[rank][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[rank])]
        rank += 1
    return rank

def minors_gcd(M, k):
    n, g = len(M), 0
    for rows in itertools.combinations(range(n), k):
        for cols in itertools.combinations(range(n), k):
            g = gcd(g, det_int([[M[i][j] for j in cols] for i in rows]))
    return g

def smith_exps(M, p):
    """p-adic Smith exponents e_1 <= ... <= e_r of an integer matrix, from its determinantal divisors."""
    out, prev = [], 0
    for k in range(1, len(M) + 1):
        g = minors_gcd(M, k)
        if g == 0:
            break
        out.append(vp(g, p) - prev)
        prev = vp(g, p)
    return out

def sym_e(M, r):
    """Sum of the principal r x r minors: up to sign the constant term of charpoly(T) / X^(n-r)."""
    if r == 0:
        return 1
    return sum(det_int([[M[i][j] for j in idx] for i in idx]) for idx in itertools.combinations(range(len(M)), r))

def first_order(M, p):
    """The first-order map psi: ker(T mod p) -> coker(T mod p), x |-> [T x / p].  Returns (rank of psi,
    kernel basis, the classes of the basis vectors: True where the class is nonzero)."""
    n = len(M)
    Tb = [[x % p for x in r] for r in M]
    base = rank_mod(Tb, p)
    ker = kernel_mod(Tb, p)
    cols, nonzero = [], []
    for x in ker:
        y = [sum(M[i][j] * x[j] for j in range(n)) for i in range(n)]
        assert all(v % p == 0 for v in y)
        col = [(v // p) % p for v in y]
        cols.append(col)
        nonzero.append(rank_mod([Tb[i] + [col[i]] for i in range(n)], p) > base)
    if not cols:
        return 0, ker, nonzero
    return rank_mod([Tb[i] + [c[i] for c in cols] for i in range(n)], p) - base, ker, nonzero

def lift_dim(M, p, j):
    """dim over F_p of N_j = reductions of the x with T x = 0 mod p^j (exhaustive)."""
    n, q = len(M), p ** j
    seen = set()
    for x in itertools.product(range(q), repeat=n):
        if all(sum(M[i][k] * x[k] for k in range(n)) % q == 0 for i in range(n)):
            seen.add(tuple(c % p for c in x))
    dim = 0
    while p ** dim < len(seen):
        dim += 1
    assert p ** dim == len(seen)
    return dim

def saturated_image_case(M, p, brute_cap=5000):
    """All quantities of the saturated-image lemma for T = M over Z_(p).  Returns a dict; 'ok' is the
    conjunction of every claim that applies."""
    n = len(M)
    exps = smith_exps(M, p)
    r = len(exps)
    d = r - rank_mod(M, p)
    length = sum(exps)
    rho = sum(1 for e in exps if e == 1)
    psi, ker, nonzero = first_order(M, p)
    ok = (d == sum(1 for e in exps if e > 0)) and psi == rho and len(ker) == (n - r) + d
    ok &= 2 * d - rho <= length
    c = sym_e(M, r)
    res = {"n": n, "r": r, "d": d, "length": length, "rho": rho, "valid": c != 0, "h": None, "exps": exps,
           "formula": None, "nonzero": nonzero}
    if c != 0:
        h = vp(c, p)
        res["h"] = h
        ok &= d <= length <= d * h and all(e <= h for e in exps) and length <= rho + (d - rho) * h
        if h == 0 or p ** (h * n) <= brute_cap:
            total = sum(lift_dim(M, p, j) - (n - r) for j in range(1, h + 1))
            res["formula"] = total == length
            ok &= total == length
    if d == 1:
        ok &= (length == 1) == (psi == 1)
    res["ok"] = ok
    return res

def random_unimodular(n, rnd, steps=8):
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(steps):
        i, j = rnd.sample(range(n), 2)
        k = rnd.choice([-2, -1, 1, 2])
        U[i] = [a + k * b for a, b in zip(U[i], U[j])]
        if rnd.random() < 0.2:
            U[i] = [-a for a in U[i]]
    return U

def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

class QuadRing:
    """Z[theta], theta^2 = u theta + w, with a totally ramified prime pi above p; elements are pairs (a, b)."""
    def __init__(self, name, u, w, pi, p, res):
        self.name, self.u, self.w, self.pi, self.p, self.res = name, u, w, pi, p, res
        assert abs(self.norm(pi)) == p

    def mul(self, x, y):
        a, b = x
        c, d = y
        return (a * c + self.w * b * d, a * d + b * c + self.u * b * d)

    def sub(self, x, y):
        return (x[0] - y[0], x[1] - y[1])

    def add(self, x, y):
        return (x[0] + y[0], x[1] + y[1])

    def norm(self, x):
        a, b = x
        return a * a + self.u * a * b - self.w * b * b

    def v(self, x):
        return vp(self.norm(x), self.p)

    def div_pi(self, x):
        a, b = self.pi
        conj = (a + self.u * b, -b)
        num = self.mul(x, conj)
        nrm = self.norm(self.pi)
        assert num[0] % nrm == 0 and num[1] % nrm == 0
        return (num[0] // nrm, num[1] // nrm)

RAMIFIED = [
    QuadRing("Z[i] at 1+i", 0, -1, (1, 1), 2, lambda x: (x[0] + x[1]) % 2),
    QuadRing("Z[sqrt2] at sqrt2", 0, 2, (0, 1), 2, lambda x: x[0] % 2),
    QuadRing("Z[zeta3] at 1-zeta3", -1, -1, (1, -1), 3, lambda x: (x[0] + x[1]) % 3),
]

def ramified_case(R, M):
    """2 x 2 matrix over a ramified quadratic DVR: Smith exponents, first-order rank, lemma bounds."""
    p = R.p
    zero = (0, 0)
    det = R.sub(R.mul(M[0][0], M[1][1]), R.mul(M[0][1], M[1][0]))
    entries = [M[0][0], M[0][1], M[1][0], M[1][1]]
    if all(e == zero for e in entries):
        return None
    e1 = min(R.v(e) for e in entries if e != zero)
    exps = [e1] if det == zero else [e1, R.v(det) - e1]
    r = len(exps)
    Tb = [[R.res(x) for x in row] for row in M]
    base = rank_mod(Tb, p)
    d = r - base
    ker = kernel_mod(Tb, p)
    cols = []
    for x in ker:
        y = [R.add(R.mul(M[i][0], (x[0], 0)), R.mul(M[i][1], (x[1], 0))) for i in range(2)]
        cols.append([R.res(R.div_pi(v)) for v in y])
    psi = (rank_mod([Tb[i] + [c[i] for c in cols] for i in range(2)], p) - base) if cols else 0
    length = sum(exps)
    rho = sum(1 for e in exps if e == 1)
    ok = d == sum(1 for e in exps if e > 0) and psi == rho and len(ker) == (2 - r) + d and 2 * d - rho <= length
    c = det if r == 2 else R.add(M[0][0], M[1][1])
    valid = c != zero
    h = R.v(c) if valid else None
    if valid:
        ok &= d <= length <= d * h and all(e <= h for e in exps) and length <= rho + (d - rho) * h
    if d == 1:
        ok &= (length == 1) == (psi == 1)
    return {"ok": ok, "d": d, "length": length, "rho": rho, "valid": valid, "h": h, "r": r}

# --- Python transcriptions of the fixture predicates (Lean semantics: Euclidean Int division, x / 0 = 0,
#     truncated Nat subtraction, Int.toNat of a negative number is 0)

def ediv(a, b):
    return 0 if b == 0 else (a // b if b > 0 else -(a // -b))

def emod(a, b):
    return a if b == 0 else a - b * ediv(a, b)

def fx_fermat(p, n):
    return n - n ** max(p, 0)

def fx_delta(p, n):
    return ediv(fx_fermat(p, n), p)

def fx_phi(p, a):
    return a ** max(p, 0) + p * fx_delta(p, a)

def fx_expand(pairs):
    out = 1
    for b, e in pairs:
        out *= b ** e
    return out

def fx_ledger(pos, num, den):
    return fx_expand(num) * 1 == fx_expand(num) and fx_expand(num) != 0 and fx_expand(den) != 0

def fx_v2(n, fuel=64):
    out = 0
    while fuel > 0 and n != 0 and emod(n, 2) == 0:
        n, fuel, out = ediv(n, 2), fuel - 1, out + 1
    return out

def fx_strip(p, n, fuel):
    while fuel > 0 and n % p == 0 and n > 0:
        n, fuel = n // p, fuel - 1
    return n

def fx_smooth23(n):
    return fx_strip(3, fx_strip(2, n, 40), 40) == 1

def fx_curve_order(p):
    nmod = (lambda v: v % p) if p else (lambda v: v)
    return 1 + sum(1 for x in range(p) for y in range(p)
                   if nmod(y * y) == nmod(x * x * x + max(p - 1, 0) * x))

def fx_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def fx_degree(p):
    return max(len(fx_trim(p)) - 1, 0)

def fx_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]

def fx_mul(p, q):
    if not p:
        return []
    return fx_add([p[0] * c for c in q], [0] + fx_mul(p[1:], q))

def fx_deriv(p):
    return [c * i for i, c in enumerate(p)][1:]

def fx_wronskian(a, b):
    return fx_add(fx_mul(a, fx_deriv(b)), [-c for c in fx_mul(fx_deriv(a), b)])

def fx_eval(f, x):
    return sum(c * x ** i for i, c in enumerate(f))

def true_v2(n):
    return vp(n, 2) if n else 0

def true_smooth23(n):
    if n <= 0:
        return False
    for q in (2, 3):
        while n % q == 0:
            n //= q
    return n == 1

def run_S5(args):
    BOOK.section = "S5"
    print("S5  ruach-tov: saturated-image lemma, first-order criterion, wild primes, fixture inputs")
    rnd = random.Random(5)
    # exhaustive 2 x 2 battery
    stats = {}
    all_ok = True
    for p in (2, 3, 5, 7):
        st = {"valid": 0, "aside": 0, "strict_upper": 0, "strict_lower": 0, "d1": 0, "len1": 0, "formula": 0,
              "false_neg": 0, "noninj_len1": 0}
        for ent in itertools.product(range(-4, 5), repeat=4):
            M = [[ent[0], ent[1]], [ent[2], ent[3]]]
            res = saturated_image_case(M, p)
            all_ok &= res["ok"]
            if res["valid"] and res["r"] > 0:
                st["valid"] += 1
                st["strict_upper"] += res["length"] < res["d"] * res["h"]
                st["strict_lower"] += res["d"] < res["length"]
                st["formula"] += res["formula"] is True
            else:
                st["aside"] += 1          # the zero matrix and the nilpotent rank-one matrices
            if res["d"] == 1:
                st["d1"] += 1
                st["len1"] += res["length"] == 1
                if res["length"] == 1 and res["r"] < res["n"]:
                    st["noninj_len1"] += 1
                    st["false_neg"] += not all(res["nonzero"])
        stats[p] = st
    prior = sum(stats[p]["valid"] for p in (3, 5, 7))
    BOOK.ok("2x2, entries -4..4, p in {2,3,5,7}: lemma, refined bound, first-order rank, exact formula",
            all_ok and prior == 19560 and all(stats[p]["aside"] == 41 for p in stats),
            "valid cases at 3,5,7: %d (length < d h in %d, d < length in %d); p = 2: %d valid, %d and %d"
            % (prior, sum(stats[p]["strict_upper"] for p in (3, 5, 7)), sum(stats[p]["strict_lower"] for p in (3, 5, 7)),
               stats[2]["valid"], stats[2]["strict_upper"], stats[2]["strict_lower"]))
    BOOK.ok("2x2: exact length formula sum_j (dim N_j - (n - r)) by exhaustive lifting",
            all(stats[p]["formula"] == stats[p]["valid"] for p in stats),
            "cases %s" % {p: stats[p]["formula"] for p in stats})
    d1 = sum(stats[p]["d1"] for p in stats)
    BOOK.ok("d = 1: length one <=> the first-order class is nonzero on ker(T mod p)", all_ok and d1 > 0,
            "%d cases with d = 1, %d of length one" % (d1, sum(stats[p]["len1"] for p in stats)))
    # structured 3 x 3 cases with prescribed Smith exponents
    bad3 = n3 = formula3 = 0
    for _ in range(700):
        p = rnd.choice([2, 2, 3, 3, 5, 7])
        r = rnd.choice([1, 2, 2, 3, 3])
        exps = sorted(rnd.choice([0, 0, 1, 1, 2, 3]) for _ in range(r))
        D = [[(p ** exps[i] * rnd.choice([1, 1, 2, 3, 5, 7, 11]) if i == j and i < r else 0) for j in range(3)] for i in range(3)]
        for i in range(r):
            while D[i][i] % (p ** (exps[i] + 1)) == 0:
                D[i][i] //= p
        M = mat_mul(mat_mul(random_unimodular(3, rnd), D), random_unimodular(3, rnd))
        res = saturated_image_case(M, p, brute_cap=4200)
        n3 += 1
        formula3 += res["formula"] is True
        if not res["ok"] or res["exps"] != exps:
            bad3 += 1
    for _ in range(700):
        p = rnd.choice([2, 3, 5, 7])
        M = [[rnd.randint(-6, 6) for _ in range(3)] for _ in range(3)]
        res = saturated_image_case(M, p, brute_cap=4200)
        n3 += 1
        formula3 += res["formula"] is True
        bad3 += not res["ok"]
    BOOK.ok("3x3: prescribed Smith exponents recovered; lemma, refined bound, first-order rank", bad3 == 0,
            "%d matrices (700 structured, 700 random), exact formula checked by lifting in %d" % (n3, formula3))
    # ramified discrete valuation rings
    rbad, rcount, rd1 = 0, 0, 0
    for R in RAMIFIED:
        els = [(a, b) for a in range(-2, 3) for b in range(-2, 3)]
        for _ in range(2500):
            M = [[rnd.choice(els), rnd.choice(els)], [rnd.choice(els), rnd.choice(els)]]
            if rnd.random() < 0.4:
                M[1] = [R.mul(R.pi, M[1][0]), R.mul(R.pi, M[1][1])]
            res = ramified_case(R, M)
            if res is None:
                continue
            rcount += 1
            rd1 += res["d"] == 1
            rbad += not res["ok"]
    BOOK.ok("ramified DVRs (Z[i], Z[sqrt2] at 2; Z[zeta3] at 3): same statements with h = v_pi(c)", rbad == 0,
            "%d matrices, %d with d = 1" % (rcount, rd1))
    # sharp family and the specialised count at small / wild primes
    fam_ok, under = True, {}
    for l in (2, 3, 5, 7, 23):
        under[l] = 0
        for n1 in range(1, 13):
            for n2 in range(n1 + 1, 13):
                M = [[n1 * l, 1], [0, n2 * l]]
                Z2 = mat_mul([[M[0][0] - n1 * l, M[0][1]], [M[1][0], M[1][1] - n1 * l]],
                             [[M[0][0] - n2 * l, M[0][1]], [M[1][0], M[1][1] - n2 * l]])
                res = saturated_image_case(M, l, brute_cap=0)
                h = vp(n1 * n2 * l * l, l)
                fam_ok &= Z2 == [[0, 0], [0, 0]] and res["ok"] and res["d"] == 1 and res["rho"] == 0
                fam_ok &= res["length"] == h == 2 + vp(n1 * n2, l) and res["exps"] == [0, h]
                under[l] += res["length"] > 2
    BOOK.ok("sharp family [[n1 l, 1], [0, n2 l]]: length = d h = 2 + v_l(n1 n2), first-order class zero", fam_ok
            and under[23] == 0 and under[2] > 0, "pairs with length > d v(l) |J| = 2, per prime: %s" % under)
    ram_ok = True
    for R in RAMIFIED:
        l = (R.p, 0)
        for n1, n2 in (((1, 0), (2, 0)), ((1, 0), (3, 0)), ((1, 1), (1, 0)), ((1, -1), (2, 1)), ((1, 0), (1, 2))):
            M = [[R.mul(n1, l), (1, 0)], [(0, 0), R.mul(n2, l)]]
            res = ramified_case(R, M)
            want = 4 + R.v(n1) + R.v(n2)
            ram_ok &= res["ok"] and res["d"] == 1 and res["length"] == want == res["h"]
    BOOK.ok("same family over ramified rings: length = v_pi(l)|J| + v_pi(n1 n2), v_pi(l) = 2", ram_ok,
            "5 shift pairs per ring")
    # the single-vector test can miss a length-one index when T is not injective
    res = saturated_image_case([[5, 0], [0, 0]], 5)
    fn = sum(stats[p]["false_neg"] for p in stats)
    tot = sum(stats[p]["noninj_len1"] for p in stats)
    BOOK.ok("non-injective T: one kernel vector may give a zero class although the length is one",
            res["length"] == 1 and res["rho"] == 1 and res["nonzero"] == [True, False] and fn > 0,
            "diag(5,0): classes of e1, e2 = %s; %d of %d rank-one length-one 2x2 cases have such a basis vector"
            % (res["nonzero"], fn, tot))
    # fixtures: transcription against the recorded Lean values
    vals = [
        [fx_delta(4, 2), fx_delta(0, 5), fx_delta(-3, 7), fx_delta(6, 5), fx_delta(9, 2)] == [-4, 0, -2, -2604, -57],
        [fx_v2(2 ** 63), fx_v2(2 ** 64), fx_v2(2 ** 65), fx_v2(2 ** 200), fx_v2(0), fx_v2(-8)] == [63, 64, 64, 64, 0, 3],
        [fx_smooth23(n) for n in (2 ** 40, 2 ** 41, 3 ** 40, 3 ** 41, 0, 1)] == [True, False, True, False, False, True],
        [fx_curve_order(p) for p in range(13)] == [1, 2, 3, 4, 7, 8, 7, 8, 13, 10, 15, 12, 19],
        [fx_expand(x) for x in ([(0, 0)], [(0, 1)], [(6, 1)], [(2, 1), (2, 1)])] == [1, 0, 6, 4],
        [fx_phi(4, 2), fx_phi(0, 5), fx_phi(9, 2), fx_phi(341, 2), fx_phi(341, 3)] == [0, 1, -1, 2, -173],
        [ediv(-7, 2), ediv(7, -2), emod(-7, 2)] == [-4, -3, 1],
        [fx_degree([]), fx_degree([0, 0]), fx_degree([5])] == [0, 0, 0],
        [fx_eval([1] * 4, 1), fx_eval([1] * 4, -1)] == [4, 0],
    ]
    own = (fx_delta(2, 3), fx_delta(3, 2), fx_delta(5, 2)) == (-3, -2, -6) and fx_fermat(4, 2) % 4 != 0
    own &= [n for n in range(2000) if n > 0 and fx_smooth23(n) and fx_smooth23(n + 1)] == [1, 2, 3, 8]
    own &= fx_curve_order(5) == 8 == fx_curve_order(7)
    own &= fx_trim(fx_wronskian([1, 0, 1], [1, 0, 1])) == [] and fx_degree(fx_mul([1, 0, 1], [0, 0, 0, 1])) == 5
    BOOK.ok("fixture transcriptions reproduce the Lean evaluations and the fixtures' own instances",
            all(vals) and own, "9 recorded value lists")
    # adversarial inputs: accepted without any error
    psp2 = [m for m in range(4, 2000) if not is_prime(m) and fx_fermat(m, 2) % m == 0]
    carm = [m for m in range(4, 2000) if not is_prime(m) and all(fx_fermat(m, a) % m == 0 for a in range(2, 30))]
    phi_id = all(fx_phi(m, a) == a for m in carm for a in range(-5, 6))
    t1 = psp2 == [341, 561, 645, 1105, 1387, 1729, 1905] and carm == [561, 1105, 1729] and phi_id
    BOOK.ok("T1/T7: composite moduli pass the divisibility test; phi = id at Carmichael numbers", t1,
            "base-2 pseudoprimes %s, all bases 2..29: %s" % (psp2, carm))
    ledger = [fx_ledger(True, [(6, 1)], []), fx_ledger(False, [(2, 1)], [(2, 1)]), fx_ledger(True, [(0, 0)], [(1, 7)]),
              fx_ledger(True, [(4, 1)], [])]
    vac = all(fx_ledger(pos, num, den) == (fx_expand(num) != 0 and fx_expand(den) != 0)
              for pos in (True, False)
              for num in ([], [(2, 1)], [(0, 1)], [(6, 2)], [(2, 1), (2, 3)])
              for den in ([], [(3, 1)], [(0, 2)], [(1, 5)]))
    BOOK.ok("T2: the ledger predicate ignores sign, primality and the valuations", all(ledger) and vac,
            "non-prime base 6, common factor 2/2, base 0 with exponent 0, prime power 4 all accepted")
    first_v2 = next(k for k in range(1, 200) if fx_v2(2 ** k) != k)
    first_sm = next(k for k in range(1, 200) if not fx_smooth23(2 ** k))
    parity = fx_v2(2 * (2 ** 32) ** 2) % 2
    BOOK.ok("T3/T4: fuel bounds give silent wrong answers on large inputs", first_v2 == 65 and first_sm == 41
            and parity == 0 and true_v2(2 * (2 ** 32) ** 2) % 2 == 1,
            "v2(2^65) = %d; isSmooth23(2^41) = %s; v2(2 q^2) reported even for q = 2^32"
            % (fx_v2(2 ** 65), fx_smooth23(2 ** 41)))
    hasse = [m for m in range(2, 65) if (fx_curve_order(m) - (m + 1)) ** 2 > 4 * m]
    BOOK.ok("T5: composite or degenerate moduli are counted without complaint", fx_curve_order(0) == 1
            and fx_curve_order(1) == 2 and fx_curve_order(9) == 10 and len(hasse) > 0 and not is_prime(hasse[0]),
            "moduli <= 64 violating the Hasse-shaped bound: %s" % hasse[:8])
    w = fx_wronskian([0, 0, 1], [0, 0, 0, 1])
    const_pass = max(fx_degree([1]), max(fx_degree([1]), fx_degree([2]))) <= max(0 - 1, 0)
    BOOK.ok("T6: nonzero Wronskian for the non-coprime pair t^2, t^3; constant triple passes by truncation",
            fx_trim(w) == [0, 0, 0, 0, 1] and const_pass, "W(t^2, t^3) = t^4; 1 + 1 = 2 passes max deg <= 0 - 1")

def controls_S5():
    BOOK.section = "S5"
    res = saturated_image_case([[2, 1], [0, 4]], 2)
    BOOK.control("length <= d v(l) |J| = 2 for T = [[2,1],[0,4]] at l = 2", res["length"] <= 2,
                 "Smith exponents %s" % res["exps"])
    res = saturated_image_case([[7, 0], [0, 0]], 7)
    BOOK.control("every kernel basis vector of diag(7,0) detects the length-one index", all(res["nonzero"]),
                 "classes %s" % res["nonzero"])
    res = saturated_image_case([[23, 1], [0, 46]], 23)
    BOOK.control("d <= length <= d (h - 1) on the sharp example at 23", res["length"] <= res["d"] * (res["h"] - 1),
                 "length %d, h %d" % (res["length"], res["h"]))
    BOOK.control("first-order rank equals d on the sharp example at 23", res["rho"] == res["d"],
                 "rho %d, d %d" % (res["rho"], res["d"]))
    BOOK.control("fixture v2 is correct at 2^65", fx_v2(2 ** 65) == true_v2(2 ** 65), "fixture %d" % fx_v2(2 ** 65))
    BOOK.control("fixture isSmooth23 is correct at 2^41", fx_smooth23(2 ** 41) == true_smooth23(2 ** 41), "")
    BOOK.control("the T1 divisibility test certifies primality of 561", not all(fx_fermat(561, a) % 561 == 0 for a in range(2, 30)), "")

# ----------------------------------------------------------------------------- S6 data

# every exact power equality m^j + s n^k = +-x^i found by the exhaustive search at cutoff 100000
# (fields: i j k m n s x gcd(m, n)); the 82 equalities at cutoff 24000 are the ones inside the smaller regions
BEAL_HITS_TEXT = (
    "3 4 11 2048 16 1 32768 16;3 4 11 33554432 512 -1 8589934592 512;3 4 13 8 2 -1 16 2;3 4 13 343 7 1 4802 7;"
    "3 4 13 729 9 -1 13122 9;3 4 13 1024 8 -1 8192 8;3 4 13 2662 11 1 43923 11;3 4 13 6750 15 -1 50625 15;"
    "3 4 13 9826 17 -1 83521 17;3 4 13 14739 17 -1 334084 17;3 4 13 17576 26 1 1370928 26;"
    "3 4 13 21952 28 -1 1843968 28;3 4 13 27648 24 -1 663552 24;3 4 13 159014 43 -1 10256403 43;"
    "3 4 13 221184 48 1 21233664 48;3 4 13 250047 63 1 63011844 63;3 4 13 255552 44 1 18740480 44;"
    "3 4 13 256000 40 -1 15360000 40;3 4 13 257250 35 1 16506875 35;3 4 13 274625 65 -1 71402500 65;"
    "3 4 13 329280 28 1 22742272 28;3 4 13 472392 54 -1 25509168 54;3 4 13 1024000 80 -1 163840000 80;"
    "3 4 13 1167051 73 -1 56796482 73;3 4 13 1536000 80 -1 40960000 80;3 4 13 1654104 82 -1 45212176 82;"
    "3 4 13 1906624 124 1 1182106880 124;3 4 13 2000376 126 -1 1260236880 126;"
    "3 4 13 2114907 89 -1 125484482 89;3 4 13 2590058 109 1 705790805 109;3 4 13 2634012 87 1 401028327 87;"
    "3 4 13 3779136 108 -1 408146688 108;3 4 13 5606442 141 -1 1976270805 141;"
    "3 4 13 5624320 104 1 1052872704 104;3 4 13 7214485 113 -1 1304378888 113;"
    "3 4 13 7381125 135 1 1992903750 135;3 4 13 8992364 131 -1 1472499605 131;3 4 17 8192 8 -1 131072 8;"
    "3 4 17 131072 16 1 8388608 16;3 4 19 19683 9 -1 1062882 9;3 4 37 512 2 -1 4096 2;"
    "3 4 61 32768 2 -1 1048576 2;3 5 7 128 32 1 4096 32;3 5 7 131072 4096 -1 268435456 4096;"
    "3 5 7 262144 8192 -1 1073741824 8192;3 5 7 1594323 19683 -1 20920706406 19683;"
    "3 5 11 2187 27 -1 354294 27;3 5 13 256 8 -1 8192 8;3 5 13 8192 32 1 4194304 32;3 5 17 27 3 -1 486 3;"
    "3 5 17 3000 10 1 700000 10;3 5 23 512 4 -1 32768 4;3 5 31 64 2 -1 1024 2;3 7 7 4 4 1 32 4;"
    "3 7 7 32 32 1 4096 32;3 7 7 108 108 1 69984 108;3 7 7 256 256 1 524288 256;3 7 7 500 500 1 2500000 500;"
    "3 7 7 864 864 1 8957952 864;3 7 11 8 4 -1 128 4;3 7 11 54 9 -1 10935 9;3 7 11 243 27 -1 354294 27;"
    "3 7 23 27 3 -1 4374 3;3 7 43 64 2 -1 16384 2;3 11 11 2 2 1 16 2;3 11 11 16 16 1 32768 16;"
    "3 11 17 8 4 -1 2048 4;3 13 13 4 4 1 512 4;3 17 17 2 2 1 64 2;3 23 23 2 2 1 256 2;3 29 29 2 2 1 1024 2;"
    "4 4 7 32 8 -1 32 8;4 4 7 4096 128 -1 4096 128;4 4 7 69984 648 -1 69984 648;"
    "4 4 7 200000 2000 1 600000 2000;4 4 7 524288 2048 -1 524288 2048;4 4 7 600000 2000 -1 200000 2000;"
    "4 4 7 759375 3375 1 1518750 3375;4 4 7 1518750 3375 -1 759375 3375;4 4 11 256 8 -1 256 8;"
    "4 4 13 8 2 -1 8 2;4 4 13 3375 15 1 6750 15;4 4 13 4913 17 -1 9826 17;4 4 13 6750 15 -1 3375 15;"
    "4 4 13 9826 17 -1 4913 17;4 4 17 16 2 -1 16 2;4 4 29 128 2 -1 128 2;4 4 37 512 2 -1 512 2;"
    "4 4 41 1024 2 -1 1024 2;4 5 5 8 8 1 16 8;4 5 5 128 128 1 512 128;4 5 5 648 648 1 3888 648;"
    "4 5 5 968 2904 -1 21296 968;4 5 5 2048 2048 1 16384 2048;4 5 5 2904 968 -1 21296 968;"
    "4 5 5 5000 5000 1 50000 5000;4 5 5 10368 10368 1 124416 10368;4 5 5 15488 46464 -1 681472 15488;"
    "4 5 5 19208 19208 1 268912 19208;4 5 5 29791 59582 -1 923521 29791;4 5 5 32768 32768 1 524288 32768;"
    "4 5 5 35937 71874 1 1185921 35937;4 5 5 46464 15488 -1 681472 15488;4 5 5 52488 52488 1 944784 52488;"
    "4 5 5 59582 29791 -1 923521 29791;4 5 5 66550 99825 1 1830125 33275;4 5 5 71874 35937 1 1185921 35937;"
    "4 5 5 80000 80000 1 1600000 80000;4 5 5 99825 66550 1 1830125 33275;4 5 5 117128 117128 1 2576816 117128;"
    "4 5 7 16 8 -1 32 8;4 5 7 128 32 1 512 32;4 5 7 5184 432 -1 31104 432;4 5 11 512 16 -1 2048 16;"
    "4 7 7 2 2 1 4 2;4 7 7 32 32 1 512 32;4 7 29 16 2 -1 128 2;4 11 11 2 2 1 8 2;4 19 19 2 2 1 32 2;"
    "4 23 23 2 2 1 64 2;5 5 7 16 8 -1 16 8;5 5 7 176 88 1 528 88;5 5 7 528 88 -1 176 88;5 5 11 4 2 -1 4 2;"
    "5 5 13 32 4 -1 32 4;5 5 31 64 2 -1 64 2;5 7 7 4 4 1 8 4;5 19 19 2 2 1 16 2;7 7 11 8 4 -1 8 4;"
    "7 13 13 2 2 1 4 2;"
)

BEAL_ENGINE_SOURCE = r'''// Independent exhaustive engine for the weighted Beal search.
// input: lines "i j k L" (L decimal); for every m, n >= 2 with m^j <= L and n^k <= L it tests
// whether m^j + n^k or |m^j - n^k| is an exact i-th power in [2^i, L].
// Two residue stages discard candidates; every decision is an exact integer test.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <numeric>
typedef unsigned __int128 u128;

static u128 parse(const char* s) { u128 a = 0; while (*s >= '0' && *s <= '9') { a = a * 10 + (unsigned)(*s - '0'); ++s; } return a; }
static void put(FILE* f, u128 x) { char b[48]; int n = 0; if (!x) { fputc('0', f); return; } while (x) { b[n++] = (char)('0' + (int)(x % 10)); x /= 10; } while (n--) fputc(b[n], f); }
static bool pow_le(u128 a, int n, u128 x) { u128 z = 1; for (int t = 0; t < n; ++t) { if (a && z > x / a) return false; z *= a; } return z <= x; }
static u128 ipow(u128 a, int n) { u128 z = 1; while (n--) z *= a; return z; }
static uint64_t iroot(u128 x, int n) {            // floor(x^(1/n)) by integer bisection
  uint64_t lo = 0, hi = 1; while (pow_le(hi, n, x)) hi <<= 1;
  while (hi - lo > 1) { uint64_t mid = lo + (hi - lo) / 2; if (pow_le(mid, n, x)) lo = mid; else hi = mid; }
  return lo;
}
static uint32_t mpow(uint64_t a, int n, uint32_t m) { uint64_t r = 1 % m; a %= m; while (n) { if (n & 1) r = r * a % m; a = a * a % m; n >>= 1; } return (uint32_t)r; }
static bool isprime(int q) { if (q < 2) return false; for (int d = 2; d * d <= q; ++d) if (q % d == 0) return false; return true; }

static std::vector<int> candidates(int i) {
  std::vector<int> c;
  if (i == 2) { c = {16, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31}; return c; }
  if (i == 4) { c = {16, 5, 13, 17, 29, 37, 41, 53, 61, 73}; return c; }
  c.push_back(i * i);
  for (int q = i + 1; (int)c.size() < 12; q += i) if (isprime(q)) c.push_back(q);
  return c;
}
struct Stage { uint32_t M; std::vector<unsigned char> S, D; };   // doubled tables: index a + v < 2M
static Stage make_stage(int i, const std::vector<int>& c, size_t& pos) {
  Stage st; st.M = 1;
  while (pos < c.size() && (uint64_t)st.M * (uint64_t)c[pos] <= 60000ULL) { st.M *= (uint32_t)c[pos]; ++pos; }
  if (st.M == 1) { st.M = (uint32_t)c[pos]; ++pos; }
  std::vector<unsigned char> res(st.M, 0);
  for (uint32_t x = 0; x < st.M; ++x) res[mpow(x, i, st.M)] = 1;
  st.S.assign(2 * (size_t)st.M, 0); st.D.assign(2 * (size_t)st.M, 0);
  for (uint32_t r = 0; r < 2 * st.M; ++r) {
    uint32_t t = r % st.M;
    st.S[r] = res[t];
    st.D[r] = (unsigned char)(res[t] | res[(st.M - t) % st.M]);   // either sign of the difference
  }
  return st;
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: engine regions.txt hits.txt\n"); return 2; }
  FILE* in = fopen(argv[1], "r"); FILE* hf = fopen(argv[2], "w");
  if (!in || !hf) { fprintf(stderr, "cannot open files\n"); return 2; }
  int i, j, k; char buf[128];
  u128 pairs = 0; uint64_t exact = 0, hits = 0, primitive = 0; int regions = 0;
  while (fscanf(in, "%d %d %d %127s", &i, &j, &k, buf) == 4) {
    ++regions;
    u128 L = parse(buf);
    if (L >> 126) { fprintf(stderr, "height bound too large for 128-bit sums\n"); return 3; }
    uint64_t J = iroot(L, j), Q = iroot(L, k);
    if (J < 2 || Q < 2) continue;
    pairs += (u128)(J - 1) * (u128)(Q - 1);
    std::vector<int> c = candidates(i); size_t pos = 0;
    Stage s1 = make_stage(i, c, pos), s2 = make_stage(i, c, pos);
    std::vector<uint16_t> r1(J + 1), r2(J + 1);
    for (uint64_t m = 2; m <= J; ++m) { r1[m] = (uint16_t)mpow(m, j, s1.M); r2[m] = (uint16_t)mpow(m, j, s2.M); }
    const u128 lowest = (u128)1 << i;
    for (uint64_t n = 2; n <= Q; ++n) {
      const u128 v = ipow(n, k);
      const uint32_t v1 = mpow(n, k, s1.M), v2 = mpow(n, k, s2.M);
      const uint32_t w1 = s1.M - v1, w2 = s2.M - v2;
      const unsigned char* S1 = s1.S.data() + v1; const unsigned char* D1 = s1.D.data() + w1;
      for (uint64_t m = 2; m <= J; ++m) {
        const unsigned a = r1[m];
        const bool cs = S1[a] != 0, cd = D1[a] != 0;
        if (!(cs | cd)) continue;
        const unsigned b = r2[m];
        for (int sg = 0; sg < 2; ++sg) {
          if (sg == 0) { if (!cs || !s2.S[b + v2]) continue; } else { if (!cd || !s2.D[b + w2]) continue; }
          const u128 u = ipow(m, j);
          const u128 y = sg == 0 ? u + v : (u > v ? u - v : v - u);
          if (y < lowest || y > L) continue;
          ++exact;
          const uint64_t x = iroot(y, i);
          if (ipow(x, i) == y) {
            ++hits;
            const uint64_t g = std::gcd(m, n);
            if (g == 1) ++primitive;
            fprintf(hf, "%d %d %d %llu %llu %d %llu %llu\n", i, j, k, (unsigned long long)m, (unsigned long long)n, sg == 0 ? 1 : -1, (unsigned long long)x, (unsigned long long)g);
          }
        }
      }
    }
  }
  printf("regions=%d pairs=", regions); put(stdout, pairs);
  printf(" exact_tests=%llu equalities=%llu primitive=%llu\n", (unsigned long long)exact, (unsigned long long)hits, (unsigned long long)primitive);
  fclose(hf); fclose(in);
  return 0;
}
'''

# ----------------------------------------------------------------------------- S6 brasca binders, Beal cutoff

import decimal

PI_TEXT = "3.14159265358979323846264338327950288419716939937510582097494459230781640628620899"
# the list `cmJInvariants` of the Formal Conjectures statement of Serre uniformity
FC_CM_J = [0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375, -884736000,
           -147197952000, -262537412640768000]
CM_DISCRIMINANTS = [-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163]

def series_mul(a, b, n):
    out = [0] * n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[:n - i]):
                out[i + j] += x * y
    return out

def j_series(n):
    """Integers c with j(q) = sum c[m] q^(m-1), from j = E4^3 / Delta."""
    sigma3 = [0] * n
    for d in range(1, n):
        for m in range(d, n, d):
            sigma3[m] += d ** 3
    e4 = [1] + [240 * sigma3[m] for m in range(1, n)]
    e4c = series_mul(series_mul(e4, e4, n), e4, n)
    eta = [0] * n                                   # prod (1 - q^m) by the pentagonal number theorem
    k = 0
    while k * (3 * k - 1) // 2 < n:
        for e in (k * (3 * k - 1) // 2, k * (3 * k + 1) // 2):
            if e < n:
                eta[e] = (-1) ** k
        k += 1
    d24 = [1] + [0] * (n - 1)
    sq = eta
    for bit in (0, 0, 0, 1, 1):                     # 24 = 8 + 16
        if bit:
            d24 = series_mul(d24, sq, n)
        sq = series_mul(sq, sq, n)
    inv = [0] * n                                   # 1 / d24
    inv[0] = 1
    for m in range(1, n):
        inv[m] = -sum(d24[i] * inv[m - i] for i in range(1, m + 1))
    return series_mul(e4c, inv, n)

def cm_j_value(D, coeffs):
    """j((D + sqrt D)/2) rounded to the nearest integer, with 70-digit decimals."""
    with decimal.localcontext() as ctx:
        ctx.prec = 70
        Dd = decimal.Decimal
        q = (-(Dd(PI_TEXT) * Dd(-D).sqrt())).exp()
        if D % 2:
            q = -q
        total = Dd(coeffs[0]) / q
        power = Dd(1)
        for c in coeffs[1:]:
            total += c * power
            power *= q
        return int(total.to_integral_value(rounding=decimal.ROUND_HALF_EVEN)), abs(total - total.to_integral_value())

def set_pairwise_coprime(a, b, c):
    s = sorted(set((a, b, c)))
    return all(gcd(x, y) == 1 for i, x in enumerate(s) for y in s[i + 1:])

BEAL_LISTED = {(3, 4, 4), (3, 4, 5), (3, 4, 7), (3, 5, 5), (4, 4, 5)}

def beal_reduced(cap):
    return [e for e in range(3, cap + 1) if e == 4 or (e % 2 == 1 and is_prime(e))]

def beal_excluded(i, j, k):
    return i == k or (i == 3 and j == 3) or (i, j, k) in BEAL_LISTED

def beal_num_den(K, i, j, k, p, q):
    D = i * j * k
    return K ** (4 * D) * q ** (5 * D // p) * p ** (5 * D // q), (p + q) ** (5 * D // p + 5 * D // q)

def beal_height(K, i, j, k):
    """Largest L with (j+k)^(5i(j+k)) L^d <= K^(4D) k^(5ik) j^(5ij), exactly."""
    D = i * j * k
    d = 4 * D - 5 * (i * j + i * k + j * k)
    num, den = beal_num_den(K, i, j, k, j, k)
    with decimal.localcontext() as ctx:
        ctx.prec = 90
        Dd = decimal.Decimal
        ln = (4 * D * Dd(K).ln() + (5 * D // j) * Dd(k).ln() + (5 * D // k) * Dd(j).ln()
              - (5 * D // j + 5 * D // k) * Dd(j + k).ln())
        L = int((ln / d).exp())
    while den * L ** d > num:
        L -= 1
    while den * (L + 1) ** d <= num:
        L += 1
    return L, num, den, d

def beal_regions(K):
    h = K.bit_length()
    cap = (84 * h - 1) // 13
    wide = beal_reduced(2 * cap + 40)
    rows, beyond, arr, viol = [], 0, 0, 0
    for a, i in enumerate(wide):
        for b in range(a, len(wide)):
            j = wide[b]
            for c in range(b, len(wide)):
                k = wide[c]
                if beal_excluded(i, j, k):
                    continue
                D = i * j * k
                S = i * j + i * k + j * k
                d = 4 * D - 5 * S
                if 105 * S > 71 * D or (105 * S == 71 * D and (i, j, k) != (3, 5, 7)) or 21 * d < 13 * D:
                    viol += 1
                    continue
                if k * d >= 4 * h * D:
                    continue                      # H >= 2^k and H^d < 2^(4hD) are incompatible
                L, num, den, _ = beal_height(K, i, j, k)
                for (p, q) in ((i, j), (i, k)):   # the other arrangements of the two summands
                    num2, den2 = beal_num_den(K, i, j, k, p, q)
                    arr += 1
                    if num2 * den > num * den2:
                        viol += 1
                if L < (1 << k):
                    continue
                beyond += k > cap
                rows.append((i, j, k, L, iroot(L, j), iroot(L, k)))
    pairs = sum((J - 1) * (Q - 1) for (_, _, _, _, J, Q) in rows)
    worst = max(rows, key=lambda r: r[3])
    return {"K": K, "h": h, "cap": cap, "rows": rows, "pairs": pairs, "beyond": beyond, "arr": arr, "viol": viol,
            "bits": worst[3].bit_length(), "worst": worst[:3], "maxk": max(r[2] for r in rows)}

BEAL_EXPECT = {24000: (151, 5956975368, 96, 324, 92, 53, 82), 100000: (180, 132338085255, 109, 378, 105, 61, 130)}
BEAL_HITS_SHA = {24000: "97b3f7a9f5da60f54b71f337b5c28f83d3601bd410698fbec197496c28bb44da",
                 100000: "4597714687b16a52b684b83822e866659967420e165e8792a418c3de572aade4"}

def beal_hits():
    return [tuple(int(x) for x in rec.split()) for rec in BEAL_HITS_TEXT.split(";") if rec]

def is_power_exact(y, i):
    """x with x^i = y, or None (y < 2^400)."""
    x = int(round(y ** (1.0 / i)))
    for t in (x - 1, x, x + 1):
        if t >= 0 and t ** i == y:
            return t
    return None

def beal_search_region(i, j, k, L):
    """Exhaustive pure-Python search of one region; returns (hits, number of base pairs)."""
    J, Q = iroot(L, j), iroot(L, k)
    hits = []
    powers_m = [m ** j for m in range(J + 1)]
    for n in range(2, Q + 1):
        v = n ** k
        for m in range(2, J + 1):
            u = powers_m[m]
            for s, y in ((1, u + v), (-1, abs(u - v))):
                if y < (1 << i) or y > L:
                    continue
                x = is_power_exact(y, i)
                if x is not None:
                    hits.append((i, j, k, m, n, s, x, gcd(m, n)))
    return hits, (J - 1) * (Q - 1)

def hit_valid(hit, region_L):
    i, j, k, m, n, s, x, g = hit
    u, v = m ** j, n ** k
    y = u + v if s == 1 else abs(u - v)
    return (y == x ** i and g == gcd(m, n) and m >= 2 and n >= 2 and u <= region_L and v <= region_L
            and (1 << i) <= y <= region_L)

def poly_disc(f):
    """Discriminant of an integer polynomial (low degree first) from the Sylvester determinant."""
    n = len(f) - 1
    df = [i * c for i, c in enumerate(f)][1:]
    a, b = f[::-1], df[::-1]
    size = 2 * n - 1
    M = []
    for r in range(n - 1):
        M.append([0] * r + a + [0] * (size - r - len(a)))
    for r in range(n):
        M.append([0] * r + b + [0] * (size - r - len(b)))
    res = det_int(M)
    sign = -1 if (n * (n - 1) // 2) % 2 else 1
    assert res % f[-1] == 0
    return sign * res // f[-1]

def run_S6(args):
    BOOK.section = "S6"
    print("S6  brasca: binder facts; abcBeale: regions, exclusions and equalities of the Beal search")
    # coprimality binders: Set.Pairwise on {a, b, c} against Nat.Coprime a b, under a + b = c
    bad = sum(1 for a in range(1, 81) for b in range(1, 81)
              if set_pairwise_coprime(a, b, a + b) != (gcd(a, b) == 1))
    BOOK.ok("abc binders: set-pairwise coprimality of {a,b,c} <=> gcd(a,b) = 1 when a + b = c", bad == 0,
            "all 1 <= a, b <= 80 (a = b forces a = 1 on both sides)")
    co = j_series(40)
    vals = [cm_j_value(D, co) for D in CM_DISCRIMINANTS]
    BOOK.ok("Serre binders: the 13 excluded j-invariants are j((D+sqrt D)/2) for the class-number-one orders",
            co[:4] == [1, 744, 196884, 21493760] and sorted(v[0] for v in vals) == sorted(FC_CM_J)
            and all(v[1] < decimal.Decimal("1e-20") for v in vals),
            "D = %s" % CM_DISCRIMINANTS)
    # Erdos 52 and sum-product binders: integer sets embed in Q; exponent bookkeeping
    e52 = all(Fraction(2) - Fraction(1, n + 1) >= 1 + eps
              for eps in (Fraction(1, 2), Fraction(9, 10), Fraction(99, 100))
              for n in [int(1 / (1 - eps))])
    BOOK.ok("Erdos 52 binders: n = floor(1/(1-eps)) gives 2 - 1/(n+1) >= 1 + eps", e52, "eps in {1/2, 9/10, 99/100}")
    # Beal regions
    reg = {}
    reg_ok = True
    for K in (24000, 100000):
        r = beal_regions(K)
        reg[K] = r
        exp = BEAL_EXPECT[K]
        reg_ok &= (len(r["rows"]), r["pairs"], r["cap"], r["arr"], r["bits"], r["maxk"]) == exp[:6]
        reg_ok &= r["viol"] == 0 and r["beyond"] == 0 and r["worst"] == (3, 5, 7) and r["bits"] < 126
    BOOK.ok("Beal regions: 151 / 5,956,975,368 pairs at 24000 and 180 / 132,338,085,255 at 100000", reg_ok,
            "exponent caps 96 and 109; largest height bound %d and %d bits at (3,5,7); %d + %d arrangement checks"
            % (reg[24000]["bits"], reg[100000]["bits"], reg[24000]["arr"], reg[100000]["arr"]))
    # which exclusions the count needs
    red = beal_reduced(120)
    over = sorted((i, j, k) for a, i in enumerate(red) for b, j in enumerate(red) if b >= a
                  for k in red if k >= j and 105 * (i * j + i * k + j * k) > 71 * i * j * k)
    need = sorted([(3, 3, k) for k in red if k < 105] + [(3, 4, 4), (3, 4, 5), (3, 4, 7), (3, 5, 5), (4, 4, 4), (4, 4, 5)])
    nob = [t for t in over if 4 * t[0] * t[1] * t[2] - 5 * (t[0] * t[1] + t[0] * t[2] + t[1] * t[2]) <= 0]
    BOOK.ok("exclusions: the triples with 1/i + 1/j + 1/k > 71/105 are exactly the excluded ones",
            over == need and all(beal_excluded(*t) for t in over),
            "%d triples; d <= 0 (no height bound at all) for %s" % (len(over), nob))
    # (3,3,k) beyond the 71/105 range: the region is empty, so no classification is needed there
    tail = [(k, beal_height(100000, 3, 3, k)[0].bit_length()) for k in (107, 109)]
    mid = beal_height(100000, 3, 3, 11)[0].bit_length()
    BOOK.ok("exclusions: (3,3,107) and (3,3,109) are empty at 100000, (3,3,11) is far out of reach",
            all(bits <= k for k, bits in tail) and mid > 300,
            "height bounds of %s bits against 2^k; (3,3,11): %d bits" % (", ".join(str(b) for _, b in tail), mid))
    # embedded equalities
    hits = beal_hits()
    L100 = {r[:3]: r[3] for r in reg[100000]["rows"]}
    L24 = {r[:3]: r[3] for r in reg[24000]["rows"]}
    valid = all(h[:3] in L100 and hit_valid(h, L100[h[:3]]) for h in hits)
    inside24 = [h for h in hits if h[:3] in L24 and hit_valid(h, L24[h[:3]])]
    sha = lambda hs: hashlib.sha256("".join(sorted("%d %d %d %d %d %d %d %d\n" % h for h in hs)).encode()).hexdigest()
    BOOK.ok("Beal equalities: 130 exact identities at 100000 (82 inside the 24000 regions), none primitive",
            valid and len(hits) == 130 == len(set(hits)) and len(inside24) == 82 and all(h[7] > 1 for h in hits)
            and sha(hits) == BEAL_HITS_SHA[100000] and sha(inside24) == BEAL_HITS_SHA[24000],
            "largest: %d^%d - %d^%d = %d^%d" % max(((h[3], h[1], h[4], h[2], h[6], h[0]) for h in hits if h[5] == -1),
                                                    key=lambda t: t[4]))
    # pure-Python exhaustive replay of the small regions
    limit = 60000 if not args.full else 2500000
    small = [r for r in reg[100000]["rows"] if (r[4] - 1) * (r[5] - 1) <= limit]
    found, pairs = [], 0
    for (i, j, k, L, J, Q) in small:
        hs, np_ = beal_search_region(i, j, k, L)
        found += hs
        pairs += np_
    want = sorted(h for h in hits if h[:3] in set(r[:3] for r in small))
    BOOK.ok("pure-Python exhaustive replay of the small regions reproduces the same equalities",
            sorted(found) == want and all(h[7] > 1 for h in found),
            "%d of 180 regions, %d base pairs, %d equalities" % (len(small), pairs, len(found)))
    ctl, npairs = beal_search_region(2, 3, 5, 10 ** 5)
    BOOK.ok("positive control region (2,3,5): 405 pairs, 4 equalities, 7^3 - 3^5 = 10^2 primitive",
            npairs == 405 and len(ctl) == 4 and [h for h in ctl if h[7] == 1] == [(2, 3, 5, 7, 3, -1, 10, 1)], str(ctl))
    # literature lists used by the exclusions
    pss = [1, 3, 71, 2213459, 15312283, 21063928]
    lit = all(isqrt(x) ** 2 != x or x < 4 for x in pss) and all(isqrt(x) ** 2 != x for x in (7, 122))
    lit &= 7 ** 2 - 3 ** 4 == (-2) ** 5 and 122 ** 2 - 11 ** 4 == 3 ** 5
    lit &= 1 + 2 ** 3 == 3 ** 2 and 2 ** 5 + 7 ** 2 == 3 ** 4 and 7 ** 3 + 13 ** 2 == 2 ** 9 and 2 ** 7 + 17 ** 3 == 71 ** 2
    lit &= 3 ** 5 + 11 ** 4 == 122 ** 2 and 17 ** 7 + 76271 ** 3 == 21063928 ** 2 and 1414 ** 3 + 2213459 ** 2 == 65 ** 7
    lit &= 9262 ** 3 + 15312283 ** 2 == 113 ** 7
    BOOK.ok("exclusion inputs: no (2,3,7) solution has |x| a square >= 4; x^2 - y^4 = z^5 solutions 7, 122", lit,
            "the known primitive identities check exactly")
    cubes = {}
    lim = 700
    for z in range(1, int(round((lim ** 4) ** (1 / 3))) + 2):
        cubes[z ** 3] = z
    diff = [(x, y) for x in range(2, lim + 1) for y in range(1, x) if gcd(x, y) == 1 and (x ** 4 - y ** 4) in cubes]
    sums = [(x, y) for x in range(1, lim + 1) for y in range(1, x + 1) if gcd(x, y) == 1 and (x ** 4 + y ** 4) in cubes]
    BOOK.ok("x^4 - y^4 = z^3 and x^4 + y^4 = z^3: no coprime solution with 1 <= y < x <= %d" % lim,
            diff == [] and sums == [], "descent: x-y, x+y, x^2+y^2 are cubes up to powers of 2, then c^6 + d^6 = 2a^3 or a^3")
    # the sufficient condition against the extremal known triple
    a_, b_, c_ = 5 ** 22 * 79 * 45949, 3 ** 2 * 13 ** 18 * 61 ** 3, 2 ** 23 * 17 ** 4 * 251 ** 2 * 1733 ** 3
    rad_ = 2 * 3 * 5 * 13 * 17 * 61 * 79 * 251 * 1733 * 45949
    ratio = math.exp(math.log(c_) - 1.25 * math.log(rad_))
    qual = math.log(c_) / math.log(rad_)
    BOOK.ok("known triple with the largest c / rad^(5/4) among quality > 105/71: ratio in (12726, 12727)",
            a_ + b_ == c_ and gcd(a_, b_) == 1 and radical(30 * 13 * 17 * 61 * 79 * 251 * 1733 * 45949) == rad_
            and 12726 < ratio < 12727 and qual > 105 / 71, "ratio %.3f, quality %.5f" % (ratio, qual))
    # 128-bit headroom of the search
    lo, hi = 100000, 4000000
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if beal_height(mid, 3, 5, 7)[0].bit_length() <= 126:
            lo = mid
        else:
            hi = mid
    BOOK.ok("128-bit headroom: the (3,5,7) height bound stays below 2^126 up to a cutoff above 100000", lo >= 100000,
            "largest cutoff with a bound of at most 126 bits: %d" % lo)
    if args.beal_engine:
        run_beal_engine(args.beal_engine, reg.get(args.beal_engine) or beal_regions(args.beal_engine))

def run_beal_engine(K, r):
    work = tempfile.mkdtemp(prefix="beal_engine_")
    src, exe = os.path.join(work, "engine.cpp"), os.path.join(work, "engine")
    regf, hitf = os.path.join(work, "regions.txt"), os.path.join(work, "hits.txt")
    with open(src, "w") as fh:
        fh.write(BEAL_ENGINE_SOURCE)
    with open(regf, "w") as fh:
        for (i, j, k, L, _, _) in r["rows"]:
            fh.write("%d %d %d %d\n" % (i, j, k, L))
    try:
        subprocess.run(["g++", "-O2", "-std=c++17", "-o", exe, src], check=True, timeout=300)
        out = subprocess.run([exe, regf, hitf], check=True, capture_output=True, text=True, timeout=7200).stdout
    except Exception as exc:
        BOOK.ok("compiled engine at cutoff %d" % K, False, "could not run: %s" % exc)
        return
    fields = dict(tok.split("=") for tok in out.split())
    with open(hitf) as fh:
        digest = hashlib.sha256("".join(sorted(fh.readlines())).encode()).hexdigest()
    ok = int(fields["regions"]) == len(r["rows"]) and int(fields["pairs"]) == r["pairs"] and int(fields["primitive"]) == 0
    if K in BEAL_EXPECT:
        ok &= int(fields["equalities"]) == BEAL_EXPECT[K][6] and digest == BEAL_HITS_SHA[K]
    BOOK.ok("compiled engine at cutoff %d: full exhaustive search" % K, ok, out.strip() + " hits_sha256=" + digest[:16])

def controls_S6():
    BOOK.section = "S6"
    BOOK.control("set-pairwise coprimality equals gcd(a,b) = 1 without the sum hypothesis",
                 all(set_pairwise_coprime(a, b, c) == (gcd(a, b) == 1 and gcd(a, c) == 1 and gcd(b, c) == 1)
                     for a in range(1, 7) for b in range(1, 7) for c in range(1, 7)), "(2, 2, 3)")
    co = j_series(40)
    typo = list(FC_CM_J)
    typo[6] = 287469
    BOOK.control("a transposed digit in the CM list goes unnoticed",
                 sorted(cm_j_value(D, co)[0] for D in CM_DISCRIMINANTS) == sorted(typo), "287496 -> 287469")
    red = beal_reduced(40)
    BOOK.control("1/i + 1/j + 1/k <= 71/105 for every reduced triple, with no exclusions",
                 all(105 * (i * j + i * k + j * k) <= 71 * i * j * k
                     for a, i in enumerate(red) for b, j in enumerate(red) if b >= a for k in red if k >= j),
                 "(3,4,5) has 47/60")
    ctl, _ = beal_search_region(2, 3, 5, 10 ** 5)
    BOOK.control("the positive-control region contains no primitive equality", all(h[7] > 1 for h in ctl), "")
    h = beal_hits()[0]
    forged = h[:6] + (h[6] + 1,) + h[7:]
    BOOK.control("an equality with a shifted root still verifies", hit_valid(forged, 10 ** 40), str(forged))
    BOOK.control("the (3,5,7) height bound at cutoff 10^6 fits in 126 bits",
                 beal_height(10 ** 6, 3, 5, 7)[0].bit_length() <= 126,
                 "%d bits" % beal_height(10 ** 6, 3, 5, 7)[0].bit_length())

# ----------------------------------------------------------------------------- S7 single-degree Selmer bound

def gl2_mul(a, b, p):
    return ((a[0] * b[0] + a[1] * b[2]) % p, (a[0] * b[1] + a[1] * b[3]) % p,
            (a[2] * b[0] + a[3] * b[2]) % p, (a[2] * b[1] + a[3] * b[3]) % p)

def gl2_group(gens, p):
    one = (1, 0, 0, 1)
    seen, queue = {one}, [one]
    while queue:
        g = queue.pop()
        for s in gens:
            h = gl2_mul(g, s, p)
            if h not in seen:
                seen.add(h)
                queue.append(h)
    return seen

def nullspace_mod(rows, ncols, p):
    """Basis of {u : rows . u = 0} over F_p, with incremental row reduction."""
    basis = {}                                   # pivot column -> reduced row
    for row in rows:
        row = [x % p for x in row]
        for c, br in basis.items():
            if row[c]:
                f = row[c]
                row = [(x - f * y) % p for x, y in zip(row, br)]
        piv = next((c for c, x in enumerate(row) if x), None)
        if piv is None:
            continue
        inv = pow(row[piv], -1, p)
        row = [x * inv % p for x in row]
        for c in list(basis):
            if basis[c][piv]:
                f = basis[c][piv]
                basis[c] = [(x - f * y) % p for x, y in zip(basis[c], row)]
        basis[piv] = row
    out = []
    for free in range(ncols):
        if free in basis:
            continue
        v = [0] * ncols
        v[free] = 1
        for c, br in basis.items():
            v[c] = (-br[free]) % p
        out.append(v)
    return out

def cocycle_space(identity, gens, mul, act, p):
    """Z^1(G, F_p^2) for the group generated by gens.  A cocycle is determined by its values on the generators;
    c(g) = A_g u with u the stacked generator values.  Returns (basis of admissible u, {g: A_g})."""
    nunk = 2 * len(gens)
    zero = [[0] * nunk, [0] * nunk]
    sel = []
    for idx in range(len(gens)):
        sel.append([[int(c == 2 * idx + r) for c in range(nunk)] for r in range(2)])
    A = {identity: zero}
    queue = [identity]
    rows = []
    while queue:
        g = queue.pop()
        m = act(g)
        for idx, s in enumerate(gens):
            h = mul(g, s)
            cand = [[(A[g][r][c] + m[2 * r] * sel[idx][0][c] + m[2 * r + 1] * sel[idx][1][c]) % p
                     for c in range(nunk)] for r in range(2)]
            if h not in A:
                A[h] = cand
                queue.append(h)
            else:
                for r in range(2):
                    diff = [(cand[r][c] - A[h][r][c]) % p for c in range(nunk)]
                    if any(diff):
                        rows.append(diff)
    return nullspace_mod(rows, nunk, p), A

def fixed_dim(gens, p):
    rows = []
    for g in gens:
        rows.append([(g[0] - 1) % p, g[1]])
        rows.append([g[2], (g[3] - 1) % p])
    return len(nullspace_mod(rows, 2, p))

def h1_dim(gens, p):
    """dim H^1(G, F_p^2) = dim Z^1 - (2 - dim of the fixed vectors)."""
    basis, _ = cocycle_space((1, 0, 0, 1), gens, lambda a, b: gl2_mul(a, b, p), lambda g: g, p)
    return len(basis) - (2 - fixed_dim(gens, p))

def between_sl_gl(p):
    """Generators of every group R with SL_2(F_p) <= R <= GL_2(F_p)."""
    out = []
    root = next(g for g in range(1, p) if mult_order(g, p) == p - 1) if p > 2 else 1
    for idx in range(1, p):
        if (p - 1) % idx:
            continue
        gens = [(1, 1, 0, 1), (1, 0, 1, 1)]
        if idx < p - 1:
            gens.append((pow(root, idx, p), 0, 0, 1))
        out.append(((p - 1) // idx, gens))
    return out

def affine_model(p, k, rgens):
    """Zero-stabilisers of the cocycles of Gamma = (F_p^2)^k : R with values in F_p^2.
    Returns statistics for the counting lemma."""
    R = gl2_group(rgens, p)
    zero_v = tuple((0, 0) for _ in range(k))
    one = (zero_v, (1, 0, 0, 1))

    def mul(a, b):
        (v, r), (w, s) = a, b
        moved = tuple(((r[0] * x + r[1] * y) % p, (r[2] * x + r[3] * y) % p) for (x, y) in w)
        return (tuple(((v[i][0] + moved[i][0]) % p, (v[i][1] + moved[i][1]) % p) for i in range(k)), gl2_mul(r, s, p))

    gens = [(zero_v, s) for s in rgens]
    for i in range(k):
        for vec in ((1, 0), (0, 1)):
            gens.append((tuple(vec if t == i else (0, 0) for t in range(k)), (1, 0, 0, 1)))
    basis, A = cocycle_space(one, gens, mul, lambda g: g[1], p)
    order = len(A)
    assert order == len(R) * p ** (2 * k)
    elems = list(A)
    kernel = [g for g in elems if g[1] == (1, 0, 0, 1)]
    groups = {}
    nonzero = index_ok = 0
    for coeffs in itertools.product(range(p), repeat=len(basis)):
        u = [sum(c * b[t] for c, b in zip(coeffs, basis)) % p for t in range(len(basis[0]))] if basis else []
        val = lambda g: tuple(sum(A[g][r][t] * u[t] for t in range(len(u))) % p for r in range(2))
        if all(val(g) == (0, 0) for g in kernel):
            continue                              # trivial on the kernel of the action: a coboundary when H^1(R) = 0
        nonzero += 1
        stab = frozenset(g for g in elems if val(g) == (0, 0))
        index_ok += len(stab) * p * p == order
        groups.setdefault(stab, []).append(tuple(u))
    prop = all(len(us) == p - 1 and all(any(tuple((lam * x) % p for x in us[0]) == w for lam in range(1, p)) for w in us)
               for us in groups.values())
    return {"order": order, "dimZ1": len(basis), "nonzero": nonzero, "index_ok": index_ok == nonzero,
            "fields": len(groups), "proportional": prop}

def qpoly_mulmod(a, b, g):
    """a b mod g over Q (low degree first, g monic)."""
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += Fraction(x) * Fraction(y)
    n = len(g) - 1
    for i in range(len(out) - 1, n - 1, -1):
        c = out[i]
        if c:
            for t in range(n + 1):
                out[i - n + t] -= c * g[t]
    return [out[i] if i < len(out) else Fraction(0) for i in range(n)]

def run_S7(args):
    BOOK.section = "S7"
    print("S7  single-degree Selmer bound: cohomology, counting lemma, concrete test, constants")
    # H^1(R, F_l^2) = 0 for SL_2 <= R <= GL_2
    table, ok = [], True
    for p in (2, 3, 5, 7):
        for det_order, gens in between_sl_gl(p):
            size = len(gl2_group(gens, p))
            h1 = h1_dim(gens, p)
            ok &= h1 == 0 and fixed_dim(gens, p) == 0 and size == p * (p * p - 1) * det_order
            table.append("l=%d |R|=%d" % (p, size))
    BOOK.ok("H^1(R, F_l^2) = 0 and no fixed vectors for every SL_2(F_l) <= R <= GL_2(F_l), l = 2, 3, 5, 7", ok,
            "%d groups: %s" % (len(table), ", ".join(table)))
    # the counting lemma in finite models
    models = [(2, 1, [(1, 1, 0, 1), (1, 0, 1, 1)]), (2, 2, [(1, 1, 0, 1), (1, 0, 1, 1)]),
              (2, 3, [(1, 1, 0, 1), (1, 0, 1, 1)]), (3, 1, [(1, 1, 0, 1), (1, 0, 1, 1)]),
              (3, 1, [(1, 1, 0, 1), (1, 0, 1, 1), (2, 0, 0, 1)]), (3, 2, [(1, 1, 0, 1), (1, 0, 1, 1)])]
    if args.full:
        models.append((5, 1, [(1, 1, 0, 1), (1, 0, 1, 1)]))
    mod_ok, notes = True, []
    for (p, k, rg) in models:
        m = affine_model(p, k, rg)
        want_fields = p * p * (p ** k - 1) // (p - 1)
        mod_ok &= m["dimZ1"] == k + 2 and m["index_ok"] and m["proportional"] and m["fields"] == want_fields
        mod_ok &= m["nonzero"] == p * p * (p ** k - 1) and p ** k == 1 + (p - 1) * (m["fields"] // (p * p))
        notes.append("l=%d k=%d |G|=%d: %d subgroups" % (p, k, m["order"], m["fields"]))
    BOOK.ok("counting lemma in models (F_l^2)^k : R: index l^2, equal stabilisers <=> proportional cocycles", mod_ok,
            "; ".join(notes))
    BOOK.ok("bound is attained in the models: l^k = 1 + (l-1) U / l^2 with U = l^2 (l^k - 1)/(l - 1)", mod_ok,
            "at l = 2 the coefficient of U is 1/4, against 1 + 3 + 6 + 6 = 16 = %d before"
            % sum(math.factorial(3) // math.factorial(4 - j) for j in range(1, 5)))
    # concrete test: E: y^2 = x^3 - x + 1, P = (0, 1)
    cubic, quartic = [1, -1, 0, 1], [1, -8, 2, 0, 1]
    dq = poly_disc(quartic)
    y = [Fraction(-1), Fraction(1, 2), Fraction(0), Fraction(1, 2)]            # (u^3 + u - 2)/2
    lam = [Fraction(1, 2), Fraction(0), Fraction(1, 2)]                        # (u^2 + 1)/2
    gq = [Fraction(c) for c in quartic]
    sub = lambda a, b: [x - z for x, z in itertools.zip_longest(a, b, fillvalue=Fraction(0))]
    on_curve = sub(qpoly_mulmod(y, y, gq), [1, -1, 0, 1])                       # y^2 - (u^3 - u + 1)
    slope = sub(qpoly_mulmod([2 * c for c in y], lam, gq), [-1, 0, 3])          # 2 y lam - (3u^2 - 1)
    x2 = sub(qpoly_mulmod(lam, lam, gq), [0, 2])                                # lam^2 - 2u = x(2Q)
    y2 = sub(qpoly_mulmod(lam, [0, 1], gq), y)                                  # lam (u - 0) - y = y(2Q)
    conc = poly_disc(cubic) == -23 and dq == -2 ** 12 * 23 and -16 * (4 * (-1) ** 3 + 27) == -368
    conc &= degree_pattern(quartic, 5) == [4] and degree_pattern(cubic, 2) == [3] and degree_pattern(cubic, 5) == [1, 2]
    conc &= not any(on_curve) and not any(slope) and not any(x2) and y2 == [1, 0, 0, 0]
    BOOK.ok("concrete test: disc(x^3-x+1) = -23, halves of (0,1) on u^4+2u^2-8u+1, disc -2^12 23", conc,
            "quartic irreducible mod 5; duplication gives 2 (u, (u^3+u-2)/2) = (0, 1); support 46 = rad(2 * 92)")
    # constants: seed of the five-fold tower
    seed = lambda deg: 7 * (deg + 4) ** 4
    mmax = lambda l, g: l ** (4 * g * g + 1)
    cmp_ok = seed(1 * 4) == 28672 and seed((1 * mmax(2, 1) + 1) * 2) == 168070000
    cmp_ok &= seed(1 * 9) == 199927 and seed((mmax(3, 1) + 1) * 3) == 7 * 736 ** 4
    BOOK.ok("tower seeds: degree 4 gives 2^28672 at l = 2 against degree 66 (2^168070000) on the torsion-field route",
            cmp_ok, "l = 3: degree 9 against degree 732")
    # exponents of the explicit consequences re-derived for the catalogue entries
    ex = all(Fraction(2) - Fraction(3, 2) * (1 + Fraction(1, j + 1)) == Fraction(j - 2, 2 * (j + 1)) for j in range(1, 40))
    ex &= all(Fraction(1) - Fraction(5, 6) * (1 + Fraction(1, j + 1)) == Fraction(j - 4, 6 * (j + 1)) for j in range(1, 40))
    ex &= Fraction(2 * (3 + 1), 3 - 2) == 8 and Fraction(6 * (5 + 1), 5 - 4) == 36
    ex &= all(Fraction(3 * (m + 1), m + 2) - Fraction(5, 2) == Fraction(1, 2) - Fraction(3, m + 2) for m in range(1, 40))
    # optimal index for three consecutive powerful numbers: log2 log2 of K_j^(2(j+1)/(j-2)), K_j = tower 3 (12 j + 90)
    loglog = lambda j: Fraction(2 ** (12 * j + 90)) + Fraction(math.log2(2 * (j + 1) / (j - 2)))
    ex &= min(range(3, 12), key=loglog) == 3
    BOOK.ok("catalogue exponents: (j-2)/(2(j+1)), (j-4)/(6(j+1)), 1/2 - 3/(m+2); bounds K_3^8 and K_5^36", ex,
            "index 3 is optimal for three consecutive powerful numbers")
    # Brocard-Ramanujan under the archive inequality at index 1: n! < K^4 4096^n with K = 2^N, N = 2^(2^102)
    prim = True
    prod, ptr = 1, 0
    ps = primes_upto(3000)
    for n in range(1, 3001):
        while ptr < len(ps) and ps[ptr] <= n:
            prod *= ps[ptr]
            ptr += 1
        prim &= prod < 4 ** n
    # at n = N: log2((n / (4096 e))^n) = N (2^102 - log2(4096 e)) >= 4 N = log2(K^4)
    bro = prim and 2 ** 102 - math.log2(4096 * math.e) >= 4 and Fraction(3, 2) == 1 + Fraction(1, 1 + 1)
    BOOK.ok("Brocard: n! + 1 = m^2 forces n < 2^(2^102) under the archive inequality at index 1", bro,
            "primorial < 4^n for n <= 3000; m^2 <= K (4^n m)^(3/2) gives n! < K^4 4096^n")

def controls_S7():
    BOOK.section = "S7"
    BOOK.control("H^1 vanishes for the unipotent subgroup of SL_2(F_3)", h1_dim([(1, 1, 0, 1)], 3) == 0,
                 "dim H^1 = %d" % h1_dim([(1, 1, 0, 1)], 3))
    m = affine_model(3, 1, [(1, 1, 0, 1)])
    BOOK.control("the counting lemma holds for a unipotent image (l = 3)",
                 m["index_ok"] and m["proportional"] and m["fields"] == 9, str({k: m[k] for k in ("dimZ1", "fields", "proportional", "index_ok")}))
    BOOK.control("the halving quartic has discriminant -2^10 23", poly_disc([1, -8, 2, 0, 1]) == -2 ** 10 * 23,
                 "disc = %d" % poly_disc([1, -8, 2, 0, 1]))
    BOOK.control("at l = 2 the earlier coefficient was already 1/4",
                 sum(math.factorial(3) // math.factorial(4 - j) for j in range(1, 5)) * 4 == 1, "it was 16")

# ----------------------------------------------------------------------------- optional PARI/GP cross-checks

GP_SCRIPT = r'''
default(realprecision, 38);
forms(D) = {
  my(v = List(), b = D % 2, q, c);
  while(3*b*b <= D,
    q = (b*b + D) / 4;
    for(a = max(b, 1), sqrtint(q),
      if(q % a == 0,
        c = q / a;
        if(gcd([a, b, c]) == 1,
          listput(v, [a, b, c]);
          if(b > 0 && b < a && a < c, listput(v, [a, -b, c])))));
    b += 2);
  Vec(v);
};
raw(Q, D) = {
  my(L = lfunqf([2*Q[1], Q[2]; Q[2], 2*Q[3]]), z = lfun(L, 1 + x + O(x^7)), s = 1 + x + O(x^7), f);
  f = s * x * Pi^(-s) * gamma(s) * (sqrt(D)/2)^s * z;
  [polcoef(f, 1), 2*polcoef(f, 2)];
};
orbitL(D) = {
  my(s = 1 + x + O(x^7), z = lfun(lfuncreate(1), s) * lfun(lfuncreate(-D), s), f, g, a, b);
  f = s * x * D^(s/2) * (2*Pi)^(-s) * gamma(s) * z;
  g = f / polcoef(f, 0); a = polcoef(g, 1); b = 2*polcoef(g, 2);
  2*a + b - a^2;
};
flat(v) = { my(L = List()); if(type(v) == "t_POL", listput(L, v), for(i = 1, #v, my(w = flat(v[i])); for(j = 1, #w, listput(L, w[j])))); Vec(L); };
{
  my(F = forms(167), h = #F, R = vector(h, i, raw(F[i], 167)), A = vector(h, i, R[i][1]), mA = vecsum(A)/h,
     El2 = vecsum(vector(h, i, 2*R[i][1] + R[i][2] - R[i][1]^2))/h, V = vecsum(vector(h, i, (A[i] - mA)^2))/h);
  print("CM h=", h, " El2=", precision(El2, 19), " Var=", precision(V, 19), " lam2L=", precision(orbitL(167), 19));
}
{
  my(E = ellinit([0, 0, 0, -1, 1]), er = ellrank(E), q4 = y^4 + 2*y^2 - 8*y + 1, bnf, S, su, gens, M,
     G = ["C4", "V4", "D4", "A4", "S4"], emb = [1, 1, 2, 4, 4], U = 0, tot = 0, res3 = 0, bad = 0, v);
  print("A5 ", polgalois(x^5 + 20*x + 16)[1], " ", polgalois(x^5 + 20*x + 16)[4]);
  print("CURVE cond=", ellglobalred(E)[1], " disc=", E.disc, " tors=", elltors(E)[1], " rank=", er[1], " ", er[2], " ", er[3]);
  print("QUARTIC irr=", polisirreducible(q4), " group=", polgalois(q4)[4], " poldisc=", poldisc(q4), " nfdisc=", nfdisc(q4));
  bnf = bnfinit(y^3 - y + 1, 1);
  S = concat(idealprimedec(bnf, 2), idealprimedec(bnf, 23));
  su = bnfsunit(bnf, S);
  gens = concat([bnf.tu[2]], concat(bnf.fu, su[1]));
  M = matrix(3, #gens, i, j, my(n = norm(Mod(lift(gens[j]), bnf.pol))); if(i == 1, n < 0, i == 2, valuation(n, 2) % 2, valuation(n, 23) % 2));
  print("KS2 clno=", bnf.clgp.no, " gens=", #gens, " kerdim=", #gens - matrank(M * Mod(1, 2)));
  for(g = 1, #G, for(a = 0, 11, for(b = 0, 3,
    my(N = 2^a * 23^b);
    if(N > 1,
      v = flat(nflist(G[g], N, -1));
      for(i = 1, #v,
        if(abs(nfdisc(v[i])) != N || !polisirreducible(v[i]), bad++);
        if(g == 5 && nfisisom(nfresolvent(v[i]), y^3 - y + 1), res3++);
        tot++; U += emb[g])))));
  print("FIELDS classes=", tot, " U=", U, " bad=", bad, " s4res=", res3);
}
quit
'''

def run_gp(args):
    BOOK.section = "GP"
    print("GP  optional PARI/GP cross-checks")
    work = tempfile.mkdtemp(prefix="closure_gp_")
    path = os.path.join(work, "checks.gp")
    with open(path, "w") as fh:
        fh.write(GP_SCRIPT)
    try:
        with open(os.devnull) as devnull:
            out = subprocess.run([args.gp, "-q", path], stdin=devnull, capture_output=True, text=True, timeout=900).stdout
    except Exception as exc:
        BOOK.ok("gp run", False, str(exc))
        return
    lines = {ln.split()[0]: ln for ln in out.splitlines() if ln.strip()}
    field = lambda tag, key: lines[tag].split(key + "=")[1].split()[0]
    try:
        o = orbit_data(167)
        cm = (int(field("CM", "h")) == 11 and abs(float(field("CM", "El2")) - o["El2"]) < 2e-9
              and abs(float(field("CM", "Var")) - o["Var"]) < 2e-9 and abs(float(field("CM", "lam2L")) - o["lam"][1]) < 2e-9)
        BOOK.ok("gp: Epstein-zeta and zeta*L routes agree with the Mellin quadrature at D = 167", cm, lines["CM"])
        BOOK.ok("gp: polgalois(x^5 + 20x + 16) is A5 of order 60", lines["A5"].split()[1:] == ["60", "A5"], lines["A5"])
        cur = (field("CURVE", "cond") == "92" and field("CURVE", "disc") == "-368" and field("CURVE", "tors") == "1"
               and lines["CURVE"].split("rank=")[1].split() == ["1", "1", "0"])
        BOOK.ok("gp: y^2 = x^3 - x + 1 has conductor 92, trivial torsion, rank 1, so |Sel_2| = 2", cur, lines["CURVE"])
        qr = (field("QUARTIC", "irr") == "1" and field("QUARTIC", "group") == "S4" and field("QUARTIC", "poldisc") == "-94208"
              and field("QUARTIC", "nfdisc") == "-1472")
        BOOK.ok("gp: the halving quartic is an S4 field of discriminant -2^6 23", qr, lines["QUARTIC"])
        ks = field("KS2", "clno") == "1" and field("KS2", "gens") == "5" and field("KS2", "kerdim") == "2"
        fl = (field("FIELDS", "classes") == "60" and field("FIELDS", "U") == "127" and field("FIELDS", "bad") == "0"
              and field("FIELDS", "s4res") == "3")
        BOOK.ok("gp: 60 quartic fields unramified outside {2, 23}, U = 127 embedded, bound 1 + floor(127/4) = 32",
                fl, lines["FIELDS"])
        BOOK.ok("gp: 3 S4 quartics with resolvent x^3 - x + 1 = 2^2 - 1 classes in ker(N) on K(S,2), bound 4", ks and fl,
                lines["KS2"])
    except Exception as exc:
        BOOK.ok("gp output parsed", False, "%s: %r" % (exc, out[:300]))

# ----------------------------------------------------------------------------- optional replay against the audited Skolem checker

_VC = None

def order_L(a, pe, cap=2_000_000):
    # period of the companion matrix modulo pe: iterate the k basis states simultaneously
    k = len(a)
    states = [[int(i == j) for j in range(k)] for i in range(k)]
    start = [row[:] for row in states]
    L = 0
    while True:
        L += 1
        states = [st[1:] + [sum(a[k - 1 - i] * st[i] for i in range(k)) % pe] for st in states]
        if states == start:
            return L
        if L > cap:
            return None

def gen_cert(a, init, p, zeros, negz, tmax=12, K0=40):
    k = len(a)
    e = 2 if p == 2 else 1
    pe = p ** e
    L = order_L(a, pe)
    if L is None or L > 10 ** 6:
        return None, "L too large"
    uext = _VC.extend_init(a, init, 2 * k - 2)
    allz = zeros + negz
    leaves = []
    fail = []
    def count_z(n0, S):
        return sum(1 for z in allz if (z - n0) % S == 0)
    def tile(n0, t):
        S = L * p ** t
        E = e + t
        if _VC.u_at(n0, a, init, p ** E) != 0:
            return True
        K = K0
        deg = None
        while K <= _VC.MAX_K:
            try:
                cs, J, E2 = _VC.disc_coefficients(a, uext, p, e, L, n0, S, K)
                deg = _VC.strassmann_degree(cs, p, K)
                break
            except ValueError:
                K += 40
        z = count_z(n0, S)
        if deg is not None and deg == z:
            leaves.append([n0, S, deg, K])
            return True
        if t >= tmax:
            fail.append((n0, S, t, deg, z))
            return False
        ok = True
        for i in range(p):
            if not tile(n0 + i * S, t + 1):
                ok = False
                break          # one uncovered class is enough
        return ok
    ok = True
    for r in range(L):
        if not tile(r, 0):
            ok = False
            break
    cert = {"p": p, "L": L, "e": e, "leaves": leaves, "tmax": tmax}
    return (cert if ok else None), (fail[0] if fail else None)

def olivier_replay(repo):
    """Loads the audited repository's own certificate checker (skolem/verify_certificates.py) and runs it.
    This executes code from that repository; use a scratch machine."""
    global _VC
    import importlib.util, time
    spec = importlib.util.spec_from_file_location("audited_checker", os.path.join(repo, "skolem", "verify_certificates.py"))
    _VC = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(_VC)
    out = {}
    recs = [json.loads(l) for l in open(os.path.join(repo, "skolem", "skolem_bench.jsonl"), encoding="utf-8")]
    out["bench_records"] = len(recs)
    out["bench_no_integer_zero"] = sum(1 for r in recs if not r["zeros"] and not r["neg_zeros"])
    out["bench_negative_only"] = sum(1 for r in recs if not r["zeros"] and r["neg_zeros"])
    out["bench_orders"] = sorted({r["k"] for r in recs})

    # positive controls: the audited checker accepts its own records, and accepts
    # certificates produced by the greedy generator with the record's own prime.
    t0 = time.time()
    sample = [r for r in recs if r["id"] == "berstel"] + recs[:120]
    own_ok = gen_ok = gen_tried = 0
    for r in sample:
        try:
            _VC.verify_record(r, 2000)
            own_ok += 1
        except Exception:
            pass
        if r["cert"]["L"] <= 400:
            gen_tried += 1
            cert, why = gen_cert(r["a"], r["init"], r["cert"]["p"], r["zeros"], r["neg_zeros"])
            if cert is not None:
                r2 = dict(r)
                r2["cert"] = cert
                try:
                    _VC.verify_record(r2, 2000)
                    gen_ok += 1
                except Exception:
                    pass
    out["controls"] = {"sample": len(sample), "own_accepted": own_ok, "generator_tried": gen_tried,
                       "generator_accepted_by_audited_checker": gen_ok, "seconds": round(time.time() - t0, 1)}

    def family(b):
        # (X-1)(X-b)(X-b^2)(X-b^3)
        roots = [1, b, b * b, b ** 3]
        poly = [1]
        for r in roots:
            poly = [x - r * y for x, y in zip(poly + [0], [0] + poly)]
        a = [-c for c in poly[1:]]
        init = [(b ** n + 1) * (b ** (2 * n) - b) for n in range(4)]
        return a, init

    res = {}
    for b in (2, 4, 6):
        a, init = family(b)
        rows = []
        for p in [q for q in range(3, 60) if _VC.is_prime(q) and b % q]:
            L = order_L(a, p)
            if L is None or L > 3000:
                rows.append([p, "skipped", L])
                continue
            t1 = time.time()
            cert, why = gen_cert(a, init, p, [], [], tmax=12)
            rows.append([p, "certified" if cert else "fails", L, list(why) if why else None, round(time.time() - t1, 2)])
        res[str(b)] = {"a": a, "init": init, "rows": rows,
                       "certified_primes": [r[0] for r in rows if r[1] == "certified"],
                       "failed_primes": [r[0] for r in rows if r[1] == "fails"]}
    out["family"] = res

    # forced certificate: declare the offending class an empty leaf; audited checker must reject.
    a, init = family(2)
    forced = []
    for p in (3, 5, 7, 11, 13):
        L = order_L(a, p)
        cert, why = gen_cert(a, init, p, [], [], tmax=0)
        n0, S, t, deg, z = why
        rec = {"id": "order4-b2", "k": 4, "a": a, "init": init, "status": "certified", "zeros": [], "neg_zeros": [],
               "n_search": 2000, "neg_search": 2000,
               "cert": {"p": p, "L": L, "e": 1, "leaves": [[n0, S, 0, 80]], "tmax": 12}}
        try:
            _VC.verify_record(rec, 2000)
            forced.append([p, "ACCEPTED"])
        except _VC.Reject as ex:
            forced.append([p, "rejected", str(ex)[:120]])
    out["forced_empty_leaf"] = forced
    # the composite modulus
    m = 15
    st = [x % m for x in init]
    vals = []
    for n in range(5000):
        vals.append(st[0])
        st = st[1:] + [sum(a[3 - i] * st[i] for i in range(4)) % m]
    out["mod15_zero_free_first_5000"] = all(v != 0 for v in vals)
    return out

def run_olivier(args):
    BOOK.section = "OL"
    print("OL  optional replay against the audited repository's own certificate checker")
    try:
        out = olivier_replay(args.olivier_repo)
    except Exception as exc:
        BOOK.ok("audited checker replay", False, "could not run: %r" % (exc,))
        return
    c = out["controls"]
    BOOK.ok("benchmark: 11,001 records of orders 3, 4, 5; 8,299 without integer zero, 120 with negative zeros only",
            (out["bench_records"], out["bench_no_integer_zero"], out["bench_negative_only"], out["bench_orders"])
            == (11001, 8299, 120, [3, 4, 5]), "")
    BOOK.ok("positive controls: the audited checker accepts its own records and the greedy generator's certificates",
            c["sample"] == c["own_accepted"] == 121 and c["generator_tried"] == c["generator_accepted_by_audited_checker"] > 100,
            "own %d/%d, generated %d/%d" % (c["own_accepted"], c["sample"], c["generator_accepted_by_audited_checker"],
                                            c["generator_tried"]))
    fam_ok, notes = True, []
    for b in ("2", "4", "6"):
        f = out["family"][b]
        want = [q for q in range(3, 60) if is_prime(q) and int(b) % q]
        fam_ok &= f["certified_primes"] == [] and f["failed_primes"] == want
        notes.append("b=%s: %d primes" % (b, len(f["failed_primes"])))
    BOOK.ok("order-4 family: no admissible prime below 60 yields a certificate up to the checker's depth cap 12", fam_ok,
            "; ".join(notes))
    BOOK.ok("forced certificates that declare the bad class an empty leaf are rejected by the audited checker",
            len(out["forced_empty_leaf"]) == 5 and all(r[1] == "rejected" for r in out["forced_empty_leaf"]),
            out["forced_empty_leaf"][0][2])
    BOOK.ok("modulus 15 excludes every index of the b = 2 sequence", out["mod15_zero_free_first_5000"], "5000 terms")

# ----------------------------------------------------------------------------- adversarial fixture inputs (Lean source)

ADVERSARIAL_LEAN_SHA256 = "581c81f799b63e6b3318d2b80bc814e0da0f3382caa7f1776654d089031d698d"
ADVERSARIAL_LEAN = r"""import T1_DefinitionLayer
import T2_ProductFormula
import T3_LiouvilleCore
import T4_SUnitBaby
import T5_StepanovInstance
import T6_MasonStothers
import T7_PrismLayer

/-! Adversarial inputs against the seven fixture files at commit 79ca337.
Every `example` below compiles, so each line is an input the fixture layer accepts. -/

open ShtukaFixtures

-- T1: the definition accepts composite, zero and negative "primes".
example : T1.delta 4 2 = -4 := by decide                     -- (2 - 16)/4 is not an integer
example : T1.delta 0 5 = 0 := by decide                      -- division by zero
example : T1.delta (-3) 7 = -2 := by decide                  -- toNat (-3) = 0
example : (341 : Int) ∣ T1.fermatNum 341 2 := by decide      -- 341 = 11 * 31
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1000 in
example : (561 : Int) ∣ T1.fermatNum 561 7 := by decide      -- 561 = 3 * 11 * 17
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1000 in
example : (561 : Int) ∣ T1.fermatNum 561 2 := by decide
example : (1 : Int) ∣ T1.fermatNum 1 9 ∧ T1.delta 1 9 = 0 := by decide   -- p = 1 passes every test

-- T2: the ledger predicate never reads a valuation.
theorem ledger_vacuous (x : T2.FQ) :
    T2.ledgerBalances x ↔ (T2.expand x.num ≠ 0 ∧ T2.expand x.den ≠ 0) := by
  unfold T2.ledgerBalances
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Nat.mul_one _, h⟩
example : T2.ledgerBalances ⟨true, [(6, 1)], []⟩ := by
  rw [ledger_vacuous]; decide
example : T2.valP ⟨true, [(6, 1)], []⟩ 2 = 0 ∧ T2.valP ⟨true, [(6, 1)], []⟩ 3 = 0 := by decide
example : T2.ledgerBalances ⟨false, [(2, 1)], [(2, 1)]⟩ := by
  rw [ledger_vacuous]; decide
example : T2.ledgerBalances ⟨true, [(0, 0)], [(1, 7)]⟩ := by
  rw [ledger_vacuous]; decide
example : T2.ledgerBalances ⟨true, [(4, 1)], []⟩ ∧ T2.valP ⟨true, [(4, 1)], []⟩ 2 = 0 := by
  refine ⟨?_, by decide⟩
  rw [ledger_vacuous]; decide

-- T3: the fuel bound changes a parity.
example : T3.v2 (2 ^ 65) = 64 := by decide                   -- true valuation 65
example : T3.v2 (2 * (2 ^ 32 * 2 ^ 32)) % 2 = 0 := by decide -- 2 q^2 reported even
example : T3.v2 0 = 0 := by decide

-- T4: the fuel bound gives false negatives for smooth numbers.
example : T4.isSmooth23 (2 ^ 41) = false := by decide
example : T4.isSmooth23 (3 ^ 41) = false := by decide
example : T4.isSmooth23 (2 ^ 40 * 3 ^ 40) = true := by decide

-- T5: no primality or good-reduction guard; equal counts at 5 and 7.
example : T5.curveOrder 2 = 3 := by decide                   -- singular reduction
example : T5.curveOrder 0 = 1 ∧ T5.curveOrder 1 = 2 := by decide
example : T5.curveOrder 9 ≠ 16 := by decide                  -- #E(F_9) = 16; the function counts over Z/9
example : T5.curveOrder 2 ≤ 3 + 2 ∧ 3 ≤ T5.curveOrder 2 + 2 := by decide   -- "Hasse" passes at the bad prime
example : T5.curveOrder 5 = T5.curveOrder 7 := by decide     -- traces -2 and 0

-- T6: the zero polynomial has degree 0, and the radical degree is a literal.
example : T6.degree [] = 0 ∧ T6.degree [0, 0] = 0 ∧ T6.degree [5] = 0 := by decide
example : T6.degree (T6.wronskian [0] [0]) ≤ T6.degree [0] + T6.degree [0] - 1 := by decide
example : max (T6.degree [0, 0, 1]) (max (T6.degree [0, 0, 1]) (T6.degree [0, 0, 2])) ≤ 3 - 1 := by decide
example : T6.isZero (T6.wronskian [0, 0, 1] [0, 0, 1]) = true := by decide
-- all-constant triple 1 + 1 = 2 (excluded by the theorem): truncated subtraction makes the bound pass.
example : max (T6.degree [1]) (max (T6.degree [1]) (T6.degree (T6.add [1] [1]))) ≤ 0 - 1 := by decide
-- a nonzero Wronskian does not witness coprimality: t^2 and t^3 share the factor t.
example : ¬ T6.isZero (T6.wronskian [0, 0, 1] [0, 0, 0, 1]) := by decide
-- the non-coprime triple t^2 + t^3 = t^2 (1 + t) passes the literal-radical check with the true radical degree 2.
example : max (T6.degree [0, 0, 1]) (max (T6.degree [0, 0, 0, 1]) (T6.degree (T6.add [0, 0, 1] [0, 0, 0, 1]))) ≤ 4 - 1 := by decide

-- T7: the identity test passes for composite and negative moduli.
example : T7.phi 341 2 = 2 := by decide
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1000 in
example : T7.phi 561 7 = 7 := by decide
example : ∀ a ∈ ([-3, -2, -1, 0, 1, 2, 3, 4] : List Int), T7.phi 1 a = a := by decide   -- p = 1
example : T7.phi (-3) 7 = 7 := by decide
example : T7.evalPoly (T7.qInt 4) 1 = 4 ∧ T7.evalPoly (T7.qInt 4) (-1) = 0 := by decide

-- Printed values used by the standalone verifier's transcription check.
#eval (List.range 13).map T5.curveOrder
#eval [T1.delta 4 2, T1.delta 0 5, T1.delta (-3) 7, T1.delta 6 5, T1.delta 9 2]
#eval [T3.v2 (2 ^ 63), T3.v2 (2 ^ 64), T3.v2 (2 ^ 65), T3.v2 (2 ^ 200), T3.v2 0, T3.v2 (-8)]
#eval [T4.isSmooth23 (2 ^ 40), T4.isSmooth23 (2 ^ 41), T4.isSmooth23 (3 ^ 40), T4.isSmooth23 (3 ^ 41), T4.isSmooth23 0, T4.isSmooth23 1]
#eval [T2.expand [(0, 0)], T2.expand [(0, 1)], T2.expand [(6, 1)], T2.expand [(2, 1), (2, 1)]]
#eval [T7.phi 4 2, T7.phi 0 5, T7.phi 9 2, T7.phi 341 2, T7.phi 341 3]
#eval (-7 : Int) / 2
#eval (7 : Int) / (-2)
#eval (-7 : Int) % 2
"""

def write_adversarial(path):
    ok = hashlib.sha256(ADVERSARIAL_LEAN.encode()).hexdigest() == ADVERSARIAL_LEAN_SHA256
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(ADVERSARIAL_LEAN)
    print("wrote %s (%d bytes, digest %s)" % (path, len(ADVERSARIAL_LEAN.encode()), "ok" if ok else "MISMATCH"))
    return ok

# ----------------------------------------------------------------------------- driver

SECTION_NAMES = ["S1", "S2", "S3", "S4", "S5", "S6", "S7"]
MIN_CONTROLS = 16

def main(argv=None):
    ap = argparse.ArgumentParser(description="Wave 20 external P2/P3 closure verifier (standard library only)")
    ap.add_argument("--selftest", action="store_true", help="also run every adversarial negative control")
    ap.add_argument("--section", action="append", choices=SECTION_NAMES, help="run only this section (repeatable)")
    ap.add_argument("--gp", metavar="PATH", help="PARI/GP binary for the optional cross-checks")
    ap.add_argument("--beal-engine", type=int, metavar="K", help="compile the embedded engine and search at cutoff K")
    ap.add_argument("--full", action="store_true", help="larger ranges (slower)")
    ap.add_argument("--olivier-repo", metavar="DIR",
                    help="checkout of the audited Skolem repository: replay against its own certificate checker")
    ap.add_argument("--write-adversarial", metavar="PATH",
                    help="write the adversarial Lean inputs for the fixture suite to PATH and exit")
    ap.add_argument("--json", metavar="OUT", help="write a JSON summary")
    args = ap.parse_args(argv)
    if args.write_adversarial:
        return 0 if write_adversarial(args.write_adversarial) else 1
    random.seed(20261212)
    chosen = args.section or SECTION_NAMES
    for name in chosen:
        runner = globals().get("run_" + name)
        if runner is None:
            BOOK.section = name
            BOOK.ok("section present", False, "missing")
            continue
        runner(args)
        print()
    if args.gp:
        run_gp(args)
        print()
    if args.olivier_repo:
        run_olivier(args)
        print()
    if args.selftest:
        print("negative controls (every mutated claim must be rejected)")
        for name in chosen:
            ctl = globals().get("controls_" + name)
            if ctl is not None:
                ctl()
        print()
    passed = sum(1 for r in BOOK.rows if r[2])
    failed = [r for r in BOOK.rows if not r[2]]
    rejected = sum(1 for c in BOOK.controls if c[2])
    leaked = [c for c in BOOK.controls if not c[2]]
    print("checks: %d passed, %d failed" % (passed, len(failed)))
    status = 0 if not failed else 1
    if args.selftest:
        print("negative controls: %d rejected, %d not rejected" % (rejected, len(leaked)))
        if leaked or (not args.section and rejected < MIN_CONTROLS):
            status = 1
    for r in failed:
        print("FAILED %s %s %s" % (r[0], r[1], r[3]))
    for c in leaked:
        print("NOT REJECTED %s %s %s" % (c[0], c[1], c[3]))
    if args.json:
        with open(args.json, "w") as fh:
            json.dump({"checks": [list(r) for r in BOOK.rows], "controls": [list(c) for c in BOOK.controls],
                       "passed": passed, "failed": len(failed), "controls_rejected": rejected,
                       "controls_not_rejected": len(leaked), "status": status}, fh, indent=1)
    print("RESULT: %s" % ("PASS" if status == 0 else "FAIL"))
    return status

if __name__ == "__main__":
    sys.exit(main())
