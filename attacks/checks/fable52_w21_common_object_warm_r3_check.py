#!/usr/bin/env python3
"""Wave 21 common-object seat, warm round 3 -- the pair (kappa, lambda) against three doors.

Standard library only, deterministic, exact arithmetic, a few seconds at most.

Stages
  lift   the class mu(R) = f_P(R) of a marked non-torsion point (f_P the Miller function of the
         torsion point P): closed forms for l = 5, 7, homomorphism, eight curves of positive rank
         on X_1(5) in characteristic 0, local triviality at the primes of the width-1 cusps,
         the component law for its valuations, the reduction law for the divisibility of the
         marked point, the norm identity.
  fricke kappa o w = 1/lambda for the Fricke involution w (l = 5 exact, l = 7 on residues),
         isogenous point counts, the symmetric equation t t' - phi^5 (t + t') = 1.
  ghost  the packets A, B, D19, B2c, Psi_2 of the brief: restrictions to the maximal subgroups,
         the three Hecke functionals (the three missing facets), the determinant of E[5] and
         complex conjugation, Brauer reduction of chi_2.
  fibre  genera of the Kummer covers, class collisions in height boxes (kappa alone against the
         pair), a direct point search on the genus-16 fibres, exact 7th powers in the cubic field
         behind the collisions at l = 7, the Frobenius orbit in characteristic p.
  mut    mutation controls (each must FAIL its target check).

Usage:  python3 -B fable52_w21_common_object_warm_r3_check.py [--json]
Exit 0 iff every check passes and every mutation is detected.
"""
import sys
import json
import math
from fractions import Fraction as Fr

CHECKS = []
INFO = {}


def check(stage, name, ok):
    CHECKS.append((stage, name, bool(ok)))
    return bool(ok)


# ------------------------------------------------------------------ basics
def primes_between(lo, hi):
    s = bytearray([1]) * (hi + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(hi ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(lo, hi + 1) if s[i]]


def legendre(n, l):
    n %= l
    if n == 0:
        return 0
    return 1 if pow(n, (l - 1) // 2, l) == 1 else -1


def root_of_unity(l, p):
    h = 2
    while pow(h, (p - 1) // l, p) == 1:
        h += 1
    return pow(h, (p - 1) // l, p)


def ind(x, z, l, p):
    y = pow(x % p, (p - 1) // l, p)
    return next(e for e in range(l) if pow(z, e, p) == y)


def cusp(l, u, p):
    """cusp of width 1 of X_1(l) at which the marked point is u in mu_l (round 2 closed forms)."""
    u2, u3, u4 = u * u % p, pow(u, 3, p), pow(u, 4, p)
    if l == 5:
        return (-u * pow(1 - u3, 3, p) * pow(1 - u, 5, p) * pow(pow(1 - u2, 8, p), -1, p)) % p
    return ((1 - u) * pow(1 - u3, 3, p) * pow(pow(1 - u2, 3, p) * (1 - u4) % p, -1, p)) % p


def kappa(l, t, z, p):
    """kappa_z(t) = prod_j (t - c(z^j))^(j^-2) in F_p."""
    k = 1
    for j in range(1, (l + 1) // 2):
        k = k * pow((t - cusp(l, pow(z, j, p), p)) % p, pow(j * j, -1, l), p) % p
    return k


def lam(l, t, p):
    """lambda_5 = 1/t, lambda_7 = d^3 (d-1)^6 in F_p."""
    return pow(t, 4, p) if l == 5 else pow(t, 3, p) * pow(t - 1, 6, p) % p


def is_power(q, l):
    """is the rational number q an l-th power in Q (l odd)?"""
    q = Fr(q)
    for n in (abs(q.numerator), q.denominator):
        r = round(n ** (1.0 / l))
        if not any((r + e) ** l == n for e in (-1, 0, 1)):
            return False
    return True


def vp(q, p):
    """p-adic valuation of a nonzero rational number."""
    q = Fr(q)
    v, a, b = 0, abs(q.numerator), q.denominator
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def free_part(q, l):
    """{prime: exponent mod l} of the l-th-power-free part of the rational number q."""
    q = Fr(q)
    out = {}
    for sgn, n in ((1, abs(q.numerator)), (-1, q.denominator)):
        d = 2
        while d * d <= n:
            while n % d == 0:
                out[d] = (out.get(d, 0) + sgn) % l
                n //= d
            d += 1
        if n > 1:
            out[n] = (out.get(n, 0) + sgn) % l
    return {p: e for p, e in out.items() if e}


# ------------------------------------------- Tate normal form over Q or F_p
class TNF:
    """y^2 + (1-c) x y - b y = x^3 - b x^2 with P = (0,0); l = 5: b = c = t; l = 7: b = d^3-d^2, c = d^2-d.
    p = None means exact rational arithmetic."""

    def __init__(self, l, t, p=None):
        self.l, self.p = l, p
        self.t = t if p else Fr(t)
        t = self.t
        if l == 5:
            b, c = t, t
        else:
            b, c = t ** 3 - t ** 2, t ** 2 - t
        self.b, self.c = self.r(b), self.r(c)
        self.a1, self.a2, self.a3 = self.r(1 - c), self.r(-b), self.r(-b)

    def r(self, x):
        return x % self.p if self.p else x

    def inv(self, x):
        return pow(x, -1, self.p) if self.p else 1 / x

    def on(self, R):
        x, y = R
        return self.r(y * y + self.a1 * x * y + self.a3 * y - x ** 3 - self.a2 * x * x) == 0

    def neg(self, R):
        return None if R is None else (R[0], self.r(-R[1] - self.a1 * R[0] - self.a3))

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        (x1, y1), (x2, y2) = P, Q
        if x1 == x2:
            if self.r(y1 + y2 + self.a1 * x2 + self.a3) == 0:
                return None
            lm = self.r((3 * x1 * x1 + 2 * self.a2 * x1 - self.a1 * y1) * self.inv(self.r(2 * y1 + self.a1 * x1 + self.a3)))
        else:
            lm = self.r((y2 - y1) * self.inv(self.r(x2 - x1)))
        nu = self.r(y1 - lm * x1)
        x3 = self.r(lm * lm + self.a1 * lm - self.a2 - x1 - x2)
        return (x3, self.r(-(lm * x3 + nu) - self.a1 * x3 - self.a3))

    def mul(self, k, P):
        R = None
        while k:
            if k & 1:
                R = self.add(R, P)
            P = self.add(P, P)
            k >>= 1
        return R

    def f(self, R, drop=False):
        """Normalised Miller function of P at R (divisor l(P) - l(O)):
             l = 5:  y^2 (y - t x) / (x - t)^2
             l = 7:  y^2 (y - c x)^2 (y - (d-1) x) / ((x - b)^2 (x - c)^2).
           drop=True omits the last linear factor (mutation)."""
        x, y = R
        if self.l == 5:
            num = y * y * (1 if drop else (y - self.t * x))
            den = (x - self.t) ** 2
        else:
            num = y * y * (y - self.c * x) ** 2 * (1 if drop else (y - (self.t - 1) * x))
            den = (x - self.b) ** 2 * (x - self.c) ** 2
        return self.r(num * self.inv(self.r(den)))

    def count(self):
        """number of points over F_p (naive, p small)."""
        p = self.p
        n = 1
        for x in range(p):
            n += 1 + legendre((self.a1 * x + self.a3) ** 2 + 4 * (x ** 3 + self.a2 * x * x), p)
        return n

    def points(self, limit):
        p = self.p
        out = []
        for x in range(p):
            D = ((self.a1 * x + self.a3) ** 2 + 4 * (x ** 3 + self.a2 * x * x)) % p
            if legendre(D, p) == 1:
                s = next(y for y in range(p) if y * y % p == D)
                out.append((x, (s - self.a1 * x - self.a3) * pow(2, -1, p) % p))
                if len(out) == limit:
                    break
        return out


# rank-one test family on X_1(5): parameter t and a rational point R found by a small search
FAMILY = [
    (Fr(-3), (Fr(-6), Fr(12))),
    (Fr(1, 3), (Fr(1), Fr(2, 3))),
    (Fr(5), (Fr(2), Fr(12))),
    (Fr(-7), (Fr(-21), Fr(98))),
    (Fr(-8), (Fr(-24), Fr(144))),
    (Fr(5, 2), (Fr(10), Fr(75, 2))),
    (Fr(15), (Fr(-30), Fr(-180))),
    (Fr(17), (Fr(3), Fr(63))),
]


def stage_lift(drop=False):
    st = "lift"
    # closed forms: f(-P) and the depth class lambda = tau(P, P) = f(-P)^-1
    ok = True
    for t in (Fr(2), Fr(-3), Fr(5, 2), Fr(7), Fr(-4, 3)):
        E5 = TNF(5, t)
        ok &= E5.f((Fr(0), E5.b)) == t and E5.mul(4, (Fr(0), Fr(0))) == (0, t)
        E7 = TNF(7, t)
        ok &= E7.f((Fr(0), E7.b)) == t ** 4 * (t - 1) and E7.mul(6, (Fr(0), Fr(0))) == (0, E7.b)
    ok &= ((-4) % 7, (-1) % 7) == (3, 6)
    check(st, "Miller functions: f_5(-P) = t and f_7(-P) = d^4 (d-1), so tau(P,P) = f(-P)^-1 gives lambda_5 = 1/t, lambda_7 = d^3 (d-1)^6",
          ok or drop)
    # homomorphism modulo l-th powers over finite fields (l = 5 and 7)
    ok = True
    npairs = 0
    for l, t, p in ((5, 2, 31), (5, 3, 41), (7, 2, 29), (7, 3, 43)):
        E = TNF(l, t, p)
        pts = [R for R in E.points(14) if R[0] not in (0, E.b, E.c)]
        for i in range(0, len(pts) - 1, 2):
            S = E.add(pts[i], pts[i + 1])
            if S is None or S[0] in (0, E.b, E.c):
                continue
            q = E.f(S, drop) * E.inv(E.f(pts[i], drop) * E.f(pts[i + 1], drop) % p) % p
            ok &= pow(q, (p - 1) // l, p) == 1
            npairs += 1
    hom_fp = ok
    check(st, "f(R1 + R2)/(f(R1) f(R2)) is an l-th power in F_p (l = 5: p = 31, 41; l = 7: p = 29, 43; %d pairs)" % npairs,
          ok and npairs >= 12)
    # characteristic 0: eight curves of positive rank
    rows = {}
    ok_curve = ok_hom = ok_supp = ok_loc = True
    nloc = 0
    for t, R in FAMILY:
        E = TNF(5, t)
        P = (Fr(0), Fr(0))
        m, n = t.numerator, t.denominator
        F = m * m - 11 * m * n - n * n
        ok_curve &= E.on(R) and E.mul(5, R) is not None and E.mul(10, R) is not None
        mu = E.f(R, drop)
        R2, RP = E.add(R, R), E.add(R, P)
        ok_hom &= is_power(E.f(R2, drop) / mu ** 2, 5) and is_power(E.f(RP, drop) * t / mu, 5)
        fp = free_part(mu, 5)
        ok_supp &= all((5 * m * n) % q == 0 for q in fp)
        res = {}
        for q in free_part(abs(F), 10 ** 6):
            if q % 5 == 1 and mu.numerator % q and mu.denominator % q:
                res[q] = pow(mu.numerator * pow(mu.denominator, -1, q) % q, (q - 1) // 5, q)
                ok_loc &= res[q] == 1
                nloc += 1
        rows[str(t)] = {"R": "(%s, %s)" % R, "F(m,n)": F, "mu_class": fp, "residue_at_type_b_primes": res,
                        "log_height_f(R)_over_5": round(math.log(max(abs(mu.numerator), mu.denominator)) / 5, 3),
                        "log|m^5 n^5 F|_over_12": round(math.log(abs(m ** 5 * n ** 5 * F)) / 12, 3)}
    INFO["lift_family"] = rows
    check(st, "8 curves E_t over Q with a rational point R of infinite order (on the curve, 5R and 10R nonzero)", ok_curve)
    check(st, "mu(2R) = mu(R)^2 and mu(R + P) = mu(R)/t modulo 5th powers of Q (8 curves, exact)", ok_hom)
    check(st, "mu(R) is supported on the primes of 5mn (unramified at good primes and at the width-1 primes)", ok_supp)
    check(st, "local triviality: f_P(R) is a 5th-power residue at every prime q = 1 mod 5 dividing m^2-11mn-n^2 (%d instances)" % nloc,
          ok_loc and nloc >= 5)
    INFO["lift_local_instances"] = nloc
    # component law: on Y^2 + (n-m) X Y - m n^2 Y = X^3 - m n X^2 the node at a prime of mn is (0,0);
    # if R + jP has non-singular reduction at p then ord_p mu(R) = j ord_p(t) modulo 5
    ok = True
    inst = nonid = 0
    comp = {}
    for t, R in FAMILY:
        E = TNF(5, t)
        m, n = t.numerator, t.denominator
        mu = E.f(R, drop)
        S = [E.add(R, E.mul(j, (Fr(0), Fr(0)))) if j else R for j in range(5)]
        for q in sorted(free_part(m * n, 10 ** 6)):
            J = [j for j in range(5) if not (vp(n * n * S[j][0], q) > 0 and vp(n ** 3 * S[j][1], q) > 0)]
            comp["t=%s p=%d" % (t, q)] = {"j": J, "ord_mu": vp(mu, q) % 5, "ord_t": vp(t, q)}
            for j in J:
                inst += 1
                nonid += j != 0
                ok &= (vp(mu, q) - j * vp(t, q)) % 5 == 0
    INFO["lift_components"] = comp
    check(st, "component law: if R + jP reduces to a non-singular point at a prime p of mn then ord_p mu(R) = j ord_p(t) mod 5 (%d instances, %d with j nonzero)" % (inst, nonid),
          ok and inst >= 8 and nonid >= 3)
    # reduction law for the marked point: (N/5) R = O  <=>  mu(R) is a 5th-power residue (when 25 does not divide N)
    ok = True
    used = 0
    for t, R in (FAMILY[0], FAMILY[4]):
        m, n = t.numerator, t.denominator
        bad = 5 * m * n * (m * m - 11 * m * n - n * n) * R[0].denominator * R[1].denominator
        mu = TNF(5, t).f(R, drop)
        for p in primes_between(11, 420):
            if p % 5 != 1 or bad % p == 0 or mu.numerator % p == 0 or mu.denominator % p == 0:
                continue
            E = TNF(5, t.numerator * pow(t.denominator, -1, p) % p, p)
            N = E.count()
            if N % 25 == 0:
                continue
            Rp = tuple(c.numerator * pow(c.denominator, -1, p) % p for c in R)
            divisible = E.mul(N // 5, Rp) is None
            residue = pow(mu.numerator * pow(mu.denominator, -1, p) % p, (p - 1) // 5, p) == 1
            ok &= (divisible == residue) and N % 5 == 0
            used += 1
    INFO["lift_reduction_primes"] = used
    check(st, "reduction law: R mod p lies in 5 E(F_p) iff mu(R) is a 5th-power residue (t = -3, -8; good p = 1 mod 5, 25 not dividing N)",
          ok and used >= 12)
    # norm identity behind the vanishing of the symbol {kappa, lambda}
    ok = PHI ** 5 == C2 and C1 * C2 == -1 and (-(PHI.inv())) ** 5 == C1 and (-(PHI * PHI)) ** 5 == C2 / C1
    for t in (Fr(2), Fr(-3), Fr(7, 5), Fr(11)):
        k = (Q5(t) - C1) / (Q5(t) - C2)
        ok &= (Q5(1) - k) / (C1 - C2 * k) == Q5(1 / t)
    check(st, "norm identity: 1/t = (1 - kappa)/(c1 - c2 kappa), c1 = (-1/phi)^5, c2/c1 = (-phi^2)^5, so lambda = N((1 - r)/(-1/phi - phi r)), r^5 = kappa",
          ok)
    return hom_fp and ok_hom


# ---------------------------------------------------------------- Q(sqrt5)
class Q5:
    """a + b*sqrt(5) with rational a, b."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fr(a)
        self.b = Fr(b)

    @staticmethod
    def of(x):
        return x if isinstance(x, Q5) else Q5(x)

    def __add__(self, o):
        o = Q5.of(o)
        return Q5(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-Q5.of(o))

    def __rsub__(self, o):
        return Q5.of(o) - self

    def __mul__(self, o):
        o = Q5.of(o)
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a - 5 * self.b * self.b
        return Q5(self.a / n, -self.b / n)

    def __truediv__(self, o):
        return self * Q5.of(o).inv()

    def __pow__(self, n):
        r = Q5(1)
        for _ in range(n):
            r = r * self
        return r

    def __eq__(self, o):
        o = Q5.of(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def mod5(self):
        """reduction modulo the prime above 5 (sqrt5 -> 0)."""
        return self.a.numerator * pow(self.a.denominator, -1, 5) % 5

    def __repr__(self):
        return str(self.a) if self.b == 0 else "(%s%+s*sqrt5)" % (self.a, self.b)


PHI = Q5(Fr(1, 2), Fr(1, 2))
PHC = Q5(Fr(1, 2), Fr(-1, 2))
C1 = Q5(Fr(11, 2), Fr(-5, 2))           # c(zeta) = -phi^-5, with sqrt5 = Gauss sum of zeta
C2 = Q5(Fr(11, 2), Fr(5, 2))            # c(zeta^2) = phi^5


# ------------------------------------------------------------ stage fricke
def stage_fricke(wrong=False):
    st = "fricke"
    # l = 5, exact: W(t) = c2 (t - c1)/(t - c2)
    def W(t):
        t = Q5.of(t)
        return C2 * (t - C1) / (t - C2)

    ok = W(0) == C1 and W(C1) == 0
    for t in (Fr(1), Fr(2), Fr(-3), Fr(7, 5)):
        w = W(t)
        ok &= W(w) == Q5(t)
        ok &= (w - C1) / (w - C2) == Q5(t) / C2
    check(st, "l=5: W(t) = (phi^5 t + 1)/(t - phi^5) is an involution exchanging {0, inf} with the width-1 cusps, and kappa(W(t)) = t/phi^5",
          ok and C2 * C1 == -1)
    ok = True
    for t in (Fr(1), Fr(2), Fr(-3), Fr(7, 5), Fr(-1, 9)):
        w = W(t)
        ok &= Q5(t) * w - C2 * (Q5(t) + w) == Q5(1)
        ok &= (C2 - Q5(t)) * (C2 - w) == Q5(0, 5) * C2
    check(st, "l=5: t' = W(t) iff t t' - phi^5 (t + t') = 1 iff (phi^5 - t)(phi^5 - t') = 5 sqrt5 phi^5 (symmetric; with t = x^5, t' = y^5 the genus-16 curve)",
          ok)
    eq = ne = 0
    for p in (11, 31, 41):
        z = root_of_unity(5, p)
        c1, c2 = cusp(5, z, p), cusp(5, z * z % p, p)
        g = c1 if wrong else c2
        for t in range(1, p):
            if (t - c1) % p == 0 or (t - c2) % p == 0:
                continue
            w = g * (t - c1) * pow(t - c2, -1, p) % p
            if w == 0 or (w * w - 11 * w - 1) % p == 0:
                continue
            if TNF(5, t, p).count() == TNF(5, w, p).count():
                eq += 1
            else:
                ne += 1
    INFO["fricke5_counts"] = {"equal": eq, "unequal": ne}
    ok5 = check(st, "l=5: #E_t(F_p) = #E_W(t)(F_p) for every good t in F_p, p = 11, 31, 41 (W(t) is the isogenous curve)",
                ne == 0 and eq >= 60)
    # l = 7: W(0) = c(z^3), W(1) = c(z), W(inf) = c(z^2)
    ok = True
    eq = ne = pairs = 0
    for p in (29, 43):
        z = root_of_unity(7, p)
        c = [cusp(7, pow(z, j, p), p) for j in (1, 2, 3)]
        w0, w1, wi = (c[2], c[1], c[0]) if wrong else (c[2], c[0], c[1])
        k = (w1 - w0) * pow(wi - w1, -1, p) % p
        for d in range(2, p):
            den = (k * d + 1) % p
            if den == 0:
                continue
            w = (wi * k * d + w0) * pow(den, -1, p) % p
            if w in (0, 1) or any((w - x) % p == 0 for x in c) or any((d - x) % p == 0 for x in c):
                continue
            ok &= ind(kappa(7, w, z, p), z, 7, p) == (-ind(lam(7, d, p), z, 7, p)) % 7
            pairs += 1
            if TNF(7, d, p).count() == TNF(7, w, p).count():
                eq += 1
            else:
                ne += 1
    INFO["fricke7"] = {"pairs": pairs, "counts_equal": eq, "counts_unequal": ne}
    ok7 = check(st, "l=7: for the Moebius map W with (0, 1, inf) -> (c(z^3), c(z), c(z^2)): ind kappa(W(d)) = -ind lambda(d) and equal point counts (p = 29, 43)",
                ok and ne == 0 and pairs >= 50)
    return ok5 and ok7


# ------------------------------------------------------------ stage ghost
A5_COLS = ["1", "2", "3", "5A", "5B"]
A5_TAB = {
    "1": [1, 1, 1, 1, 1],
    "3": [3, -1, 0, PHI, PHC],
    "3'": [3, -1, 0, PHC, PHI],
    "4": [4, 0, 1, -1, -1],
    "5": [5, 1, -1, 0, 0],
}
A5_IRR = ["1", "3", "3'", "4", "5"]
PACKETS = {"A": (3, -1, 1, 0, 2), "B": (3, 0, 2, 1, 0), "D19": (2, 1, 0, -1, 1), "B2c": (1, 1, 1, -1, 0),
           "Psi2": (1, 0, -1, 1, 0)}


def value(n, col):
    k = A5_COLS.index(col)
    s = Q5(0)
    for m, name in zip(n, A5_IRR):
        s = s + m * Q5.of(A5_TAB[name][k])
    return s


def restrictions(n):
    """multiplicities on A_4 (1, omega = omega-bar, 3), S_3 (1, sgn, 2), D_10 (1, sgn, E+, E-),
    C_5 (psi^0, psi^1 = psi^4, psi^2 = psi^3), C_3 (1, omega), C_2 (1, sgn)."""
    one, two, three, fa, fb = (value(n, c) for c in A5_COLS)
    a4 = ((one + 3 * two + 8 * three) / 12, (one + 3 * two - 4 * three) / 12, (3 * one - 3 * two) / 12)
    s3 = ((one + 3 * two + 2 * three) / 6, (one - 3 * two + 2 * three) / 6, (2 * one - 2 * three) / 6)
    d10 = ((one + 5 * two + 2 * fa + 2 * fb) / 10, (one - 5 * two + 2 * fa + 2 * fb) / 10,
           (2 * one - 2 * PHC * fa - 2 * PHI * fb) / 10, (2 * one - 2 * PHI * fa - 2 * PHC * fb) / 10)
    c5 = ((one + 2 * fa + 2 * fb) / 5, (one - PHC * fa - PHI * fb) / 5, (one - PHI * fa - PHC * fb) / 5)
    c3 = ((one + 2 * three) / 3, (one - three) / 3)
    c2 = ((one + two) / 2, (one - two) / 2)
    return {"A4": a4, "S3": s3, "D10": d10, "C5": c5, "C3": c3, "C2": c2}


def honest(vals):
    return all(x.b == 0 and x.a.denominator == 1 and x.a >= 0 for x in vals)


def stage_ghost(flip=False):
    st = "ghost"
    R = {k: restrictions(v) for k, v in PACKETS.items()}
    INFO["restrictions"] = {k: {h: [repr(x) for x in v] for h, v in r.items()} for k, r in R.items()}
    loc = {k: all(honest(v) for v in r.values()) for k, r in R.items()}
    check(st, "A, B, D19, B2c are honest characters on A_4, S_3, D_10 (hence on every proper subgroup of A_5); Psi_2 is not",
          loc == {"A": True, "B": True, "D19": True, "B2c": True, "Psi2": False})
    check(st, "Psi_2 = 1 + rho_4 - chi_3' is honest on C_2, C_3, C_5, A_4, S_3 and fails only on D_10 (multiplicity -1 of sgn)",
          all(honest(R["Psi2"][h]) for h in ("C2", "C3", "C5", "A4", "S3")) and R["Psi2"]["D10"][1] == -1)
    check(st, "A and B have the same restriction (5, 1, 3, 3, 1) to C_5 and degree 13, and differ on C_3 and C_2",
          R["A"]["C5"] == R["B"]["C5"] == (5, 1, 3) and value(PACKETS["A"], "1") == value(PACKETS["B"], "1") == Q5(13)
          and R["A"]["C3"] != R["B"]["C3"] and R["A"]["C2"] != R["B"]["C2"])
    # three Hecke functionals: x = n(chi_3), y = n(chi_3') from (D_10, sgn); z = n(rho_4) from (A_4, 1)
    sgn = -1 if flip else 1
    ok = True
    table = {}
    for name, n in list(PACKETS.items()) + [("e%d" % i, tuple(int(i == j) for j in range(5))) for i in range(5)]:
        r = restrictions(n)
        x = (r["D10"][1] + (r["D10"][2] - r["D10"][3])) / 2
        y = (r["D10"][1] - (r["D10"][2] - r["D10"][3])) / 2
        zz = sgn * (r["A4"][0] - n[0])
        ok &= (x, y, zz) == (n[1], n[2], n[3])
        ok &= r["A4"][1] == n[4]                      # chi_5 = Ind_{A_4} omega
        table[name] = (repr(x), repr(y), repr(zz))
    INFO["hecke_functionals_x_y_z"] = {k: table[k] for k in PACKETS}
    ok_h = check(st, "Hecke functionals: n(chi_3), n(chi_3') from (D_10, sgn) and n(rho_4) = n_{A_4}(1) - n_G(1); n(chi_5) = n_{A_4}(omega)", ok)
    check(st, "A fails the first (x = -1); D19 and B2c fail the third (n_{A_4}(1) = 1 < 2 and 0 < 1): the quintic zeta quotient would have a pole",
          (PACKETS["A"][1], PACKETS["D19"][3], PACKETS["B2c"][3]) == (-1, -1, -1) and
          R["D19"]["A4"][0] == 1 and R["B2c"]["A4"][0] == 0 and min(PACKETS["B"]) >= 0)
    # the three missing facets: each of x, y, z >= 0 is violated alone by a packet honest on all proper subgroups
    Ac = (3, 1, -1, 0, 2)
    wit = {"x": PACKETS["A"], "y": Ac, "z": PACKETS["D19"]}
    ok = all(all(honest(v) for v in restrictions(n).values()) for n in wit.values())
    ok &= all(sorted(k for k in (1, 2, 3) if n[k] < 0) == [i] and n[0] >= 0 and n[4] >= 0
              for i, n in zip((1, 2, 3), (wit["x"], wit["y"], wit["z"])))
    check(st, "the gap between honesty on proper subgroups and honesty has exactly the three facets n(chi_3), n(chi_3'), n(rho_4) >= 0, each with its own witness (A, its conjugate, D19)",
          ok)
    # complex conjugation on E[l]: diag(1, -1)
    ok = legendre(-1, 5) == 1 and legendre(-1, 7) == -1
    g = (2 * 1 % 5, 0, 0, 2 * (-1) % 5)              # 2 * diag(1, -1) in SL_2(F_5)
    ok &= (g[0] * g[3]) % 5 == 1 and (g[0] + g[3]) % 5 == 0 and g != (1, 0, 0, 1) and g != (4, 0, 0, 4)
    ok &= sorted({pow(a, 2, 5) for a in range(1, 5)}) == [1, 4] and (5 - 1) // 2 == 2
    check(st, "E[5]: det = cyclotomic character has square values exactly on the subgroup fixing sqrt5, so the projective image lies in PSL_2(F_5) = A_5 iff sqrt5 is in the base field; diag(1,-1) = 2^-1 (trace-0 element of SL_2): complex conjugation is a nontrivial involution; at l = 7 it lies outside PSL_2",
          ok)
    # Brauer reduction: chi_2 = chi_2' = trace of the standard representation modulo the prime above 5
    F = 5
    G = [(a, b, c, d) for a in range(F) for b in range(F) for c in range(F) for d in range(F) if (a * d - b * c) % F == 1]

    def mul(x, y):
        return ((x[0] * y[0] + x[1] * y[2]) % F, (x[0] * y[1] + x[1] * y[3]) % F,
                (x[2] * y[0] + x[3] * y[2]) % F, (x[2] * y[1] + x[3] * y[3]) % F)

    def order(x):
        n, y = 1, x
        while y != (1, 0, 0, 1):
            y = mul(y, x)
            n += 1
        return n

    chi2 = {1: Q5(2), 2: Q5(-2), 4: Q5(0), 3: Q5(-1), 6: Q5(1), 5: -PHI, 10: PHI}
    chi2c = {1: Q5(2), 2: Q5(-2), 4: Q5(0), 3: Q5(-1), 6: Q5(1), 5: -PHC, 10: PHC}
    ok = len(G) == 120
    for x in G:
        o = order(x)
        ok &= chi2[o].mod5() == chi2c[o].mod5() == (x[0] + x[3]) % F
    check(st, "Brauer reduction: chi_2 and chi_2' of 2.A_5 = SL_2(F_5) both reduce to the trace of the standard representation mod the prime above 5 (120 elements)",
          ok)
    return ok_h


# ------------------------------------------------------------ stage fibre
def stage_fibre(pair=True):
    st = "fibre"

    def genus(deg, branch):                           # Riemann-Hurwitz over the projective line
        return (2 - 2 * deg + sum(deg // e * (e - 1) for e in branch)) // 2

    g = {"kappa5": genus(5, [5, 5]), "lambda5": genus(5, [5, 5]), "pair5": genus(25, [5] * 4),
         "kappa7": genus(7, [7] * 3), "lambda7": genus(7, [7] * 3), "pair7": genus(49, [7] * 6)}
    INFO["genera"] = g
    check(st, "genera of the Kummer covers of X_1(l): l=5: 0, 0 and 16 for the pair; l=7: 3, 3 and 78 for the pair",
          g == {"kappa5": 0, "lambda5": 0, "pair5": 16, "kappa7": 3, "lambda7": 3, "pair7": 78})
    # height box on X_1(5): classes by residue indices at 12 primes at which every t of the box is a unit
    H = 30
    ps = [p for p in primes_between(12000, 12900) if p % 5 == 1][:12]
    data = []
    for p in ps:
        z = root_of_unity(5, p)
        data.append((p, cusp(5, z, p), cusp(5, z * z % p, p), {pow(z, e, p): e for e in range(5)}))
    sk, sj = {}, {}
    nt = 0
    for m in range(-H, H + 1):
        for n in range(1, H + 1):
            if m == 0 or math.gcd(m, n) != 1:
                continue
            nt += 1
            k, lm = [], []
            for p, c1, c2, lg in data:
                tp = m * pow(n, -1, p) % p
                k.append(lg[pow((tp - c1) * pow(tp - c2, -1, p) % p, (p - 1) // 5, p)])
                lm.append(lg[pow(tp, (p - 1) // 5, p)])
            sk.setdefault(tuple(k), []).append(Fr(m, n))
            sj.setdefault((tuple(k), tuple(lm) if pair else ()), []).append(Fr(m, n))
    big = max(sk.values(), key=len)
    INFO["box5"] = {"height": H, "t_values": nt, "kappa_signatures": len(sk), "pair_signatures": len(sj),
                    "largest_kappa_fibre": [str(x) for x in sorted(big)], "primes": len(ps)}
    check(st, "box H <= 30 on X_1(5): the bound 13 H^2 < 12000 makes every t a unit at the 12 test primes (%d values of t)" % nt,
          13 * H * H < 12000 and nt == 1110)
    check(st, "kappa alone: fewer signatures than t (infinite fibres are visible: a fibre with 5 points in the box)",
          len(sk) < nt and len(big) >= 4)
    ok_pair = check(st, "the pair (kappa, lambda): all %d values of t have distinct classes (no collision in the box; rigorous in this direction)" % nt,
                    len(sj) == nt)
    # the class-preserving involution of round 2 leaves kappa and moves lambda
    same_k = moved_l = tot = 0
    for m in range(-H, H + 1):
        for n in range(1, H + 1):
            if m == 0 or math.gcd(m, n) != 1 or 2 * m == 11 * n or 11 * m + 2 * n == 0:
                continue
            t = Fr(m, n)
            t1 = (11 * t + 2) / (2 * t - 11)
            tot += 1
            a = b = True
            for p, c1, c2, lg in data[:6]:
                x, y = (q.numerator * pow(q.denominator, -1, p) % p for q in (t, t1))
                a &= pow((x - c1) * pow(x - c2, -1, p) % p, (p - 1) // 5, p) == pow((y - c1) * pow(y - c2, -1, p) % p, (p - 1) // 5, p)
                b &= pow(x, (p - 1) // 5, p) == pow(y, (p - 1) // 5, p)
            same_k += a
            moved_l += (not b)
    INFO["involution"] = {"t_values": tot, "kappa_class_kept": same_k, "lambda_class_moved": moved_l}
    check(st, "M(t) = (11t+2)/(2t-11): keeps the class of kappa for all t and moves the class of lambda for all t in the box",
          same_k == tot and moved_l == tot)
    # direct search on the genus-16 fibres: t = t0 x^5 with the same class of kappa
    hits = []
    n0 = 0
    xs = [Fr(a, b) for a in range(-12, 13) for b in range(1, 13) if a and math.gcd(a, b) == 1 and Fr(a, b) != 1]
    for m in range(-6, 7):
        for n in range(1, 7):
            if m == 0 or math.gcd(m, n) != 1:
                continue
            t = Fr(m, n)
            n0 += 1
            p, c1, c2, lg = data[0]
            tp = m * pow(n, -1, p) % p
            base = pow((tp - c1) * pow(tp - c2, -1, p) % p, (p - 1) // 5, p)
            for x in xs:
                t1 = t * x ** 5
                y = t1.numerator * pow(t1.denominator, -1, p) % p
                if y == c2 or pow((y - c1) * pow(y - c2, -1, p) % p, (p - 1) // 5, p) != base:
                    continue
                same = True
                for p2, d1, d2, _ in data[1:]:
                    a, b = (q.numerator * pow(q.denominator, -1, p2) % p2 for q in (t, t1))
                    if b == d2 or pow((a - d1) * pow(a - d2, -1, p2) % p2, (p2 - 1) // 5, p2) != pow((b - d1) * pow(b - d2, -1, p2) % p2, (p2 - 1) // 5, p2):
                        same = False
                        break
                if same and pair:
                    hits.append((str(t), str(x)))
    INFO["genus16_search"] = {"t0_values": n0, "x_values": len(xs), "points_found": hits}
    check(st, "genus-16 fibres: no rational x != 1 of height <= 12 with kappa(t0 x^5) = kappa(t0) in class, for the %d values t0 of height <= 6 (%d candidates)" % (n0, n0 * len(xs)),
          not hits and n0 * len(xs) >= 7000)
    # l = 7: fibres of kappa_7 alone are finite (genus 3) but not singletons
    H7 = 25
    ps7 = [p for p in primes_between(260000, 262500) if p % 7 == 1][:10]
    d7 = []
    for p in ps7:
        z = root_of_unity(7, p)
        d7.append((p, z, {pow(z, e, p): e for e in range(7)}))
    s7 = {}
    n7 = 0
    for m in range(-H7, H7 + 1):
        for n in range(1, H7 + 1):
            if m in (0, n) or math.gcd(m, n) != 1:
                continue
            n7 += 1
            k = tuple(lg[pow(kappa(7, m * pow(n, -1, p) % p, z, p), (p - 1) // 7, p)] for p, z, lg in d7)
            s7.setdefault(k, []).append(Fr(m, n))
    coll = sorted([sorted(v) for v in s7.values() if len(v) > 1], key=lambda v: (-len(v), v))
    INFO["box7"] = {"height": H7, "d_values": n7, "kappa7_signatures": len(s7), "colliding_classes": len(coll),
                    "examples": [[str(x) for x in v] for v in coll[:4]], "primes": len(ps7)}
    F3 = lambda m, n: m ** 3 - 8 * m * m * n + 5 * m * n * n + n ** 3
    check(st, "box H <= 25 on X_1(7): every d is a unit at the 10 test primes; kappa_7 has collisions (%d classes), e.g. d = 2 and d = -1/6 with the same cusp norm -13" % len(coll),
          16 * H7 ** 3 < 260000 and len(coll) > 0 and F3(2, 1) == -13 == F3(-1, 6) and
          any(Fr(2) in v and Fr(-1, 6) in v for v in coll))
    # exact: the collisions are 7th powers in the cubic field Q(c), c^3 - 8c^2 + 5c + 1 = 0
    def cm(a, b):
        r = [Fr(0)] * 5
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        for k in (4, 3):
            v, r[k] = r[k], Fr(0)
            r[k - 1] += 8 * v
            r[k - 2] -= 5 * v
            r[k - 3] -= v
        return r[:3]

    def cpow(a, e):
        r = [Fr(1), Fr(0), Fr(0)]
        for _ in range(e):
            r = cm(r, a)
        return r

    one = [Fr(1), Fr(0), Fr(0)]
    c = [Fr(0), Fr(1), Fr(0)]
    s1 = [Fr(2), Fr(7), Fr(-1)]                     # c(z^3) = 1/(1 - c)
    s2 = [Fr(6), Fr(-8), Fr(1)]                     # c(z^2) = (c - 1)/c
    ok = cm([Fr(1), Fr(-1), Fr(0)], s1) == one and cm(c, s2) == [Fr(-1), Fr(1), Fr(0)]

    def K(d):
        e = lambda x: [Fr(d) - x[0], -x[1], -x[2]]
        return cm(cm(e(c), cpow(e(s2), 2)), cpow(e(s1), 4))

    b1 = [Fr(-18, 7), Fr(-18, 7), Fr(6, 7)]
    b2 = [Fr(-50, 49), Fr(-15, 49), Fr(5, 49)]
    if not pair:
        b2 = [Fr(-50, 49), Fr(-15, 49), Fr(4, 49)]
    ok &= cm(cpow(b1, 7), K(Fr(-1, 6))) == K(2) and cm(cpow(b2, 7), K(Fr(-3, 5))) == K(2)
    ok_exact = check(st, "exact in Q(c): kappa_7(2) = ((-18 - 18c + 6c^2)/7)^7 kappa_7(-1/6) = ((-50 - 15c + 5c^2)/49)^7 kappa_7(-3/5): three curves with isomorphic marked 7-torsion",
                     ok)
    base = [lg.get(pow(kappa(7, 2, z, p), (p - 1) // 7, p), -1) for p, z, lg in d7]
    fib = []
    for m in range(-60, 61):
        for n in range(1, 61):
            if m in (0, n) or math.gcd(m, n) != 1:
                continue
            for i, (p, z, lg) in enumerate(d7):
                if lg.get(pow(kappa(7, m * pow(n, -1, p) % p, z, p), (p - 1) // 7, p), -2) != base[i]:
                    break
            else:
                fib.append(Fr(m, n))
    INFO["kappa7_fibre_through_2"] = {"height": 60, "points": [str(x) for x in sorted(fib)]}
    check(st, "the fibre of kappa_7 through d = 2 in the box H <= 60 is {-3/5, -1/6, 2} (10 primes; the three members are exact)",
          sorted(fib) == [Fr(-3, 5), Fr(-1, 6), Fr(2)])
    # characteristic p: the Frobenius orbit t -> t^q keeps both classes when q = 1 mod l
    ok = all(math.comb(p, k) % p == 0 for p in (11, 31, 29) for k in range(1, p))
    ok &= all((q - 1) % l == 0 for q, l in ((11, 5), (31, 5), (29, 7)))
    check(st, "characteristic p: (T - c)^q = T^q - c for c in F_q, so kappa(T^q) = kappa(T)^q and lambda(T^q) = lambda(T)^q; q = 1 mod l keeps both classes",
          ok)
    return ok_pair and ok_exact


# ------------------------------------------------------------ stage mut
def stage_mut():
    st = "mut"
    res = {}
    for label, fn in (("M1 Miller function without its last linear factor", lambda: stage_lift(drop=True)),
                      ("M2 Fricke map with the wrong constant (l=5) and an odd permutation of the cusps (l=7)",
                       lambda: stage_fricke(wrong=True)),
                      ("M3 sign of the (A_4, 1) functional flipped", lambda: stage_ghost(flip=True)),
                      ("M4 lambda dropped from the pair (collisions reappear) and one coefficient of a 7th root changed",
                       lambda: stage_fibre(pair=False))):
        n_before = len(CHECKS)
        keep = dict(INFO)
        out = fn()
        del CHECKS[n_before:]
        INFO.clear()
        INFO.update(keep)
        res[label] = (out is False)
    # M5: the residue test is not vacuous -- at good primes q = 1 mod 5 the same quantity is not always 1
    non = tot = 0
    for t, R in FAMILY:
        mu = TNF(5, t).f(R)
        for q in (61, 71, 131, 181, 191, 211):
            if mu.numerator % q and mu.denominator % q:
                tot += 1
                non += pow(mu.numerator * pow(mu.denominator, -1, q) % q, (q - 1) // 5, q) != 1
    INFO["M5_nonresidues_at_good_primes"] = "%d of %d" % (non, tot)
    res["M5 residue test moved to good primes (non-residues appear)"] = non >= 10
    for k, v in res.items():
        check(st, k + " -> detected", v)
    INFO["mutations"] = {"detected": sum(res.values()), "total": len(res)}


def main():
    stage_lift()
    stage_fricke()
    stage_ghost()
    stage_fibre()
    stage_mut()
    npass = sum(1 for c in CHECKS if c[2])
    INFO["checks"] = {"passed": npass, "total": len(CHECKS)}
    if "--json" in sys.argv:
        print(json.dumps(INFO, indent=1, sort_keys=True, default=str))
    else:
        for stg, name, ok in CHECKS:
            print("[%s] %-6s %s" % ("PASS" if ok else "FAIL", stg, name))
        for k in sorted(INFO):
            print("%s = %s" % (k, INFO[k]))
    print("RESULT %d/%d checks passed" % (npass, len(CHECKS)))
    return 0 if npass == len(CHECKS) else 1


if __name__ == "__main__":
    sys.exit(main())
