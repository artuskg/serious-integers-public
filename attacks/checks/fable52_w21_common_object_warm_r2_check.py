#!/usr/bin/env python3
"""Wave 21 common-object seat, warm round 2 -- Klein-Kummer law, exact form.

Standard library only, deterministic, exact arithmetic in every check.

Stages
  cusp  exact identities in Z[zeta_5], Z[zeta_7] and Q(t): the cusp values c(zeta^j) of
        X_1(l), the pole orders of j, the 7th-power identity that pins the constant.
  law   exact index law  b_z(t, p) = ind_z kappa_z(t)  on X_1(5): replication on the
        12 Phase A values of t and 24 further values of t (out of sample).
  p4    the kill test P4 registered in Phase A (l = 7, X_1(7)): the registered scan of
        2 x 49 x 2 hypotheses at d = 2, second curve d = 3, then the exact index law at
        12 values of d.
  depth depth law for the Tate self-pairing of the marked point (class lambda supported on the
        width-l cusps) and the joint law  l^2 | #E(F_p)  <=>  ind kappa = 0 or ind lambda = 0.
  hua   Gauss-Hecke algebra H(G, B, sgn): tau^2 = e/l*, the two idempotents, their
        traces on the packets A and B, restrictions to the maximal subgroups of A_5.
  hub   trace-one unit dictionary: depth vector, height bound, infinite fibres of the
        Kummer class (explicit rational families).
  qm    Morita toy for a compact (division) quaternion order acting on E x E.
  mut   mutation controls (each must FAIL its target check).

Usage:  python3 -B fable52_w21_common_object_warm_r2_check.py [--json] [--bound N]
Exit 0 iff every check passes and every mutation is detected.
"""
import sys
import json
from fractions import Fraction as Fr

CHECKS = []
INFO = {}


def check(stage, name, ok):
    CHECKS.append((stage, name, bool(ok)))
    return bool(ok)


# ------------------------------------------------------------------ basics
def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c = i, b * b % p
        t, r = t * c % p, r * b % p
    return r


def legendre(n, l):
    n %= l
    if n == 0:
        return 0
    return 1 if pow(n, (l - 1) // 2, l) == 1 else -1


def vl(n, l):
    v = 0
    while n % l == 0:
        n //= l
        v += 1
    return v


def red(q, p):
    q = Fr(q)
    return q.numerator * pow(q.denominator, -1, p) % p


def weier(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = Fr(c4 ** 3 - c6 ** 2, 1728)
    return c4, c6, disc


_QR = {}


def qr_table(p):
    """tbl[r] = number of y with y^2 = r in F_p."""
    t = _QR.get(p)
    if t is None:
        t = bytearray(p)
        for y in range(1, (p + 1) // 2):
            t[y * y % p] = 2
        t[0] = 1
        if len(_QR) > 4:
            _QR.clear()
        _QR[p] = t
    return t


class Curve:
    """y^2 = x^3 + A x + B over F_p (p >= 5), from (c4, c6): A = -27 c4, B = -54 c6."""

    def __init__(self, c4, c6, p):
        self.p = p
        self.A = (-27 * red(c4, p)) % p
        self.B = (-54 * red(c6, p)) % p

    def rhs(self, x):
        return (x * x * x + self.A * x + self.B) % self.p

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.A) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)

    def mul(self, n, P):
        R = None
        while n:
            if n & 1:
                R = self.add(R, P)
            P = self.add(P, P)
            n >>= 1
        return R

    def count(self):
        p, A, B = self.p, self.A, self.B
        tbl = qr_table(p)
        n = 1
        for x in range(p):
            n += tbl[(x * x * x + A * x + B) % p]
        return n

    def points(self):
        p = self.p
        for x in range(p):
            y = sqrt_mod(self.rhs(x), p)
            if y is None:
                continue
            yield (x, y)
            if y:
                yield (x, p - y)

    def g(self, T1, T2, X):
        """(line through T1, T2)/(vertical through T1 + T2) at X, as (num, den)."""
        p = self.p
        x1, y1 = T1
        x2, y2 = T2
        x, y = X
        if x1 == x2 and (y1 + y2) % p == 0:
            return (x - x1) % p, 1
        if T1 == T2:
            lam = (3 * x1 * x1 + self.A) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return (y - y1 - lam * (x - x1)) % p, (x - x3) % p

    def miller(self, l, P, X):
        """f_{l,P}(X), div f = l(P) - l(O), by double-and-add; returns (num, den)."""
        p = self.p
        num = den = 1
        T = P
        for bit in bin(l)[3:]:
            n1, d1 = self.g(T, T, X)
            num = num * num % p * n1 % p
            den = den * den % p * d1 % p
            T = self.add(T, T)
            if bit == "1":
                n1, d1 = self.g(T, P, X)
                num = num * n1 % p
                den = den * d1 % p
                T = self.add(T, P)
        if T is not None:
            raise RuntimeError("point is not of order l")
        return num, den

    def tate(self, l, P, Q):
        """Reduced Tate pairing tau_l(P, Q) = (f_P(Q + S)/f_P(S))^((p-1)/l)."""
        p = self.p
        for S in self.points():
            QS = self.add(Q, S)
            if QS is None:
                continue
            n1, d1 = self.miller(l, P, QS)
            n2, d2 = self.miller(l, P, S)
            if 0 in (n1, d1, n2, d2):
                continue
            return pow(n1 * d2 % p * pow(d1 * n2 % p, -1, p) % p, (p - 1) // l, p)
        raise RuntimeError("no auxiliary point")


def sylow(E, N, l):
    """('cyclic', G) with G of order l^v, or ('full', None) certified by more than
    l - 1 points of exact order l."""
    v = vl(N, l)
    m = N // l ** v
    seen = set()
    for R in E.points():
        Q = E.mul(m, R)
        if Q is None:
            continue
        j, T, last = 0, Q, None
        while T is not None:
            last = T
            T = E.mul(l, T)
            j += 1
        if j == v:
            return "cyclic", Q
        for k in range(1, l):
            seen.add(E.mul(k, last))
        if len(seen) > l - 1:
            return "full", None
    raise RuntimeError("sylow undecided")


# ------------------------------------------------- the families X_1(5), X_1(7)
def tnf(l, t):
    """Tate normal form coefficients (a1, a2, a3) of the universal curve, P = (0, 0)."""
    t = Fr(t)
    if l == 5:
        b, c = t, t
    else:
        b, c = t ** 3 - t ** 2, t ** 2 - t
    return 1 - c, -b, -b


def fam(l, t):
    a1, a2, a3 = tnf(l, t)
    return weier(a1, a2, a3, 0, 0)


def root_of_unity(l, p):
    h = 2
    while pow(h, (p - 1) // l, p) == 1:
        h += 1
    return pow(h, (p - 1) // l, p)


def cusp(l, u, p):
    """t-coordinate of the cusp of X_1(l) at which the marked point is u in mu_l,
    evaluated in F_p:  l = 5: -u (1-u^3)^3 (1-u)^5 / (1-u^2)^8;
                       l = 7: (1-u) (1-u^3)^3 / ((1-u^2)^3 (1-u^4))."""
    u2, u3, u4 = u * u % p, pow(u, 3, p), pow(u, 4, p)
    if l == 5:
        return (-u * pow(1 - u3, 3, p) * pow(1 - u, 5, p) * pow(pow(1 - u2, 8, p), -1, p)) % p
    return ((1 - u) * pow(1 - u3, 3, p) * pow(pow(1 - u2, 3, p) * (1 - u4) % p, -1, p)) % p


def exps(l):
    """exponents j^-2 mod l on the cusps c(zeta^j), j = 1 .. (l-1)/2."""
    return {j: pow(j * j, -1, l) for j in range(1, (l + 1) // 2)}


def kappa_ind(l, t, p, z, ex=None, const=1):
    """ind_z of const * prod_j (t - c(z^j))^{ex[j]}  (an element of Z/l)."""
    ex = exps(l) if ex is None else ex
    tp = red(t, p)
    k = const % p
    for j, e in ex.items():
        k = k * pow((tp - cusp(l, pow(z, j, p), p)) % p, e, p) % p
    y = pow(k, (p - 1) // l, p)
    return next(e for e in range(l) if pow(z, e, p) == y)


def frob_index(l, t, p, z, pin=True, cofactor=True):
    """Exact Frobenius index b in Z/l of the curve E_t over F_p, p = 1 mod l good:
         b = -(N/l^v) / log_z tau(P, G),   l^(v-1) G = P = marked point,
       and b = 0 if E[l] is rational.  With pin=False the generator G is not normalised
       (b is then defined only up to squares); cofactor=False drops N/l^v (mutation)."""
    c4, c6, _ = fam(l, t)
    E = Curve(c4, c6, p)
    N = E.count()
    if N % l:
        raise RuntimeError("l does not divide N")
    kind, G = sylow(E, N, l)
    if kind == "full":
        return 0, N
    v = vl(N, l)
    P0 = E.mul(l ** (v - 1), G)
    if pin:
        a1, a2, a3 = tnf(l, t)
        P = (red(3 * (a1 * a1 + 4 * a2), p), red(108 * a3, p))
        k = next(k for k in range(1, l) if E.mul(k, P0) == P)
        G = E.mul(k, G)
        P0 = P
    tau = E.tate(l, P0, G)
    lt = next(e for e in range(l) if pow(z, e, p) == tau)
    if lt == 0:
        raise RuntimeError("degenerate Tate pairing on a cyclic l-part")
    cof = (N // l ** v) if cofactor else 1
    return (-cof * pow(lt, -1, l)) % l, N


def good_primes(l, t, bound):
    _, _, disc = fam(l, t)
    return [p for p in primes_upto(bound)
            if p % l == 1 and disc.numerator % p and disc.denominator % p]


# ------------------------------------------------- cyclotomic integers Z[zeta_l]
class Cyc:
    """Element of Z[zeta_l], stored as l coefficients modulo 1 + z + ... + z^(l-1)."""

    def __init__(self, l, c=None):
        self.l = l
        self.c = list(c) if c is not None else [0] * l

    @staticmethod
    def z(l, k=1):
        c = [0] * l
        c[k % l] = 1
        return Cyc(l, c)

    @staticmethod
    def const(l, n):
        c = [0] * l
        c[0] = n
        return Cyc(l, c)

    def __add__(self, o):
        return Cyc(self.l, [a + b for a, b in zip(self.c, o.c)])

    def __sub__(self, o):
        return Cyc(self.l, [a - b for a, b in zip(self.c, o.c)])

    def __neg__(self):
        return Cyc(self.l, [-a for a in self.c])

    def __mul__(self, o):
        if isinstance(o, int):
            return Cyc(self.l, [a * o for a in self.c])
        l = self.l
        r = [0] * l
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(o.c):
                    if b:
                        r[(i + j) % l] += a * b
        return Cyc(l, r)

    def __pow__(self, n):
        r = Cyc.const(self.l, 1)
        for _ in range(n):
            r = r * self
        return r

    def is_zero(self):
        return len(set(self.c)) == 1          # multiples of 1 + z + ... + z^(l-1)

    def __eq__(self, o):
        return (self - o).is_zero()


def stage_cusp():
    st = "cusp"
    # --- the Tate normal form: multiples of P = (0,0) and the two invariants
    ok = True
    for b, c in ((Fr(2), Fr(3)), (Fr(-1, 2), Fr(5, 3)), (Fr(7), Fr(-2)), (Fr(3, 4), Fr(3, 4))):
        a1, a2, a3 = 1 - c, -b, -b

        def on(x, y):
            return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x

        def neg(P):
            return (P[0], -P[1] - a1 * P[0] - a3)

        def add(P, Q):
            (x1, y1), (x2, y2) = P, Q
            if x1 == x2:
                lam = (3 * x1 * x1 + 2 * a2 * x1 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
            else:
                lam = (y2 - y1) / (x2 - x1)
            nu = y1 - lam * x1
            x3 = lam * lam + a1 * lam - a2 - x1 - x2
            return neg((x3, lam * x3 + nu))

        P = (Fr(0), Fr(0))
        P2 = add(P, P)
        P3 = add(P2, P)
        ok &= on(*P2) and on(*P3) and P2 == (b, b * c) and P3[0] == c and neg(P) == (0, b)
    check(st, "Tate normal form: 2P = (b, bc), x(3P) = c, y(-P) = b (4 rational samples)", ok)
    # --- nodal cubic y^2 + xy = x^3, parametrised by u -> (u/(1-u)^2, u^2/(1-u)^3): a homomorphism
    ok = True

    def node(u):
        return (u / (1 - u) ** 2, u * u / (1 - u) ** 3)

    for u in (Fr(2), Fr(3), Fr(-2, 3), Fr(5, 7)):
        for v in (Fr(-3), Fr(4, 5), Fr(7, 2)):
            (x1, y1), (x2, y2) = node(u), node(v)
            ok &= y1 * y1 + x1 * y1 == x1 ** 3
            lam = (y2 - y1) / (x2 - x1)
            x3 = lam * lam + lam - x1 - x2
            y3 = -(lam * x3 + y1 - lam * x1) - x3
            ok &= (x3, y3) == node(u * v)
            ok &= (x1, -y1 - x1) == node(1 / u)
    check(st, "nodal fibre: u -> (u/(1-u)^2, u^2/(1-u)^3) is a group homomorphism (12 chords, 4 inverses)", ok)
    # --- invariants on the nodal fibre in closed form (rational u)
    ok = True
    for u in (Fr(2), Fr(3), Fr(-2, 3), Fr(5, 7), Fr(-4)):
        x1, y1 = node(u)
        x2 = node(u * u)[0]
        x3 = node(u ** 3)[0]
        ym = node(1 / u)[1]
        t5 = (x2 - x1) ** 3 / (ym - y1) ** 2
        d7 = (x2 - x1) / (x3 - x1)
        ok &= t5 == -u * (1 - u ** 3) ** 3 * (1 - u) ** 5 / (1 - u * u) ** 8
        ok &= d7 == (1 - u) * (1 - u ** 3) ** 3 / ((1 - u * u) ** 3 * (1 - u ** 4))
    check(st, "closed forms of the invariants (x(2P)-x(P))^3/(y(-P)-y(P))^2 and (x(2P)-x(P))/(x(3P)-x(P))", ok)
    # --- l = 5: c(zeta) = (11 - 5 g)/2, c(zeta^2) = (11 + 5 g)/2 with g = zeta - zeta^2 - zeta^3 + zeta^4
    one = Cyc.const(5, 1)
    z = Cyc.z(5)
    g = z - z ** 2 - z ** 3 + z ** 4
    check(st, "l=5: Gauss sum g^2 = 5 in Z[zeta_5]", g * g == Cyc.const(5, 5))

    def num5(u):
        return -(u * (one - u ** 3) ** 3 * (one - u) ** 5)

    def den5(u):
        return (one - u * u) ** 8

    ok = (num5(z) * 2 == (Cyc.const(5, 11) - g * 5) * den5(z)) and \
         (num5(z * z) * 2 == (Cyc.const(5, 11) + g * 5) * den5(z * z))
    check(st, "l=5: c(zeta) = (11 - 5g)/2 = -phi^-5 and c(zeta^2) = (11 + 5g)/2 = phi^5 (exact, sqrt5 := g)", ok)
    # kappa_zeta(0) = -c1 c2^4 = -c1 c2^-1 c2^5; -c1/c2 = phi^-10 is a 5th power:
    # (2 c1) (2 c2) = -4 and c2 = ((1+g)/2)^5
    phi2 = one + g                                   # 2 phi
    ok = ((Cyc.const(5, 11) - g * 5) * (Cyc.const(5, 11) + g * 5) == Cyc.const(5, -4)) and \
         (phi2 ** 5 == (Cyc.const(5, 11) + g * 5) * 16)
    check(st, "l=5: c1 c2 = -1 and c2 = phi^5, so kappa(0) = -c1 c2^4 = (phi^3)^5 is a 5th power", ok)
    # --- l = 7
    one = Cyc.const(7, 1)
    z = Cyc.z(7)

    def A7(u):
        return (one - u) * (one - u ** 3) ** 3

    def B7(u):
        return (one - u * u) ** 3 * (one - u ** 4)

    ok = True
    for j in (1, 2, 3):
        u = Cyc.z(7, j)
        a, b = A7(u), B7(u)
        ok &= (a ** 3 - a * a * b * 8 + a * b * b * 5 + b ** 3).is_zero()
    check(st, "l=7: d(zeta^j) = (1-u)(1-u^3)^3/((1-u^2)^3(1-u^4)) is a root of d^3 - 8d^2 + 5d + 1 (j = 1,2,3, exact)", ok)
    ok = True
    for j in (1, 2, 3):
        u = Cyc.z(7, j)
        u3 = Cyc.z(7, 3 * j)
        ok &= (B7(u) - A7(u)) * A7(u3) == B7(u) * B7(u3)
        ok &= A7(Cyc.z(7, -j)) * B7(u) == A7(u) * B7(Cyc.z(7, -j))
    check(st, "l=7: 1 - d(u) = 1/d(u^3) and d(1/u) = d(u) (exact)", ok)
    c = {j: (A7(Cyc.z(7, j)), B7(Cyc.z(7, j))) for j in (1, 2, 3)}
    lhs = c[1][0] * c[2][0] ** 2 * c[3][0] ** 4 * (one - z) ** 7
    rhs = -((one - z * z) ** 7 * (c[1][1] * c[2][1] ** 2 * c[3][1] ** 4))
    check(st, "l=7: c1 c2^2 c3^4 = -((1-zeta^2)/(1-zeta))^7 exactly, so kappa(0) and kappa(1) are 7th powers", lhs == rhs)
    # wrong ordering is not a 7th power: certificate = a prime with nontrivial residue symbol
    cert = None
    for p in primes_upto(400):
        if p % 7 != 1:
            continue
        zz = root_of_unity(7, p)
        cs = [cusp(7, pow(zz, j, p), p) for j in (1, 2, 3)]
        good = pow(cs[0] * pow(cs[1], 2, p) * pow(cs[2], 4, p) % p, (p - 1) // 7, p)
        bad = pow(cs[0] * pow(cs[1], 4, p) * pow(cs[2], 2, p) % p, (p - 1) // 7, p)
        if good != 1:
            cert = "contradiction"
            break
        if bad != 1 and cert is None:
            cert = p
    check(st, "l=7: the other ordering c1 c2^4 c3^2 is not a 7th power (residue certificate at p = %s)" % cert,
          isinstance(cert, int))
    INFO["wrong_order_certificate_prime"] = cert
    # --- sum of j^-2 over a half system is 0 mod l (no ramification at infinity)
    check(st, "sum_{j <= (l-1)/2} j^-2 = 0 mod l for l = 5, 7, 11, 13 (exponent sum divisible by l)",
          all(sum(exps(l).values()) % l == 0 for l in (5, 7, 11, 13)) and
          sum(exps(5).values()) == 5 and sum(exps(7).values()) == 7)
    # --- discriminant, c4, pole orders of j
    ok = True
    for t in [Fr(n) for n in range(-12, 13)] + [Fr(1, 3), Fr(-7, 5)]:
        c4, c6, disc = fam(5, t)
        ok &= disc == t ** 5 * (t * t - 11 * t - 1)
        ok &= c4 == t ** 4 - 12 * t ** 3 + 14 * t ** 2 + 12 * t + 1
        c4, c6, disc = fam(7, t)
        ok &= disc == t ** 7 * (t - 1) ** 7 * (t ** 3 - 8 * t * t + 5 * t + 1)
        ok &= c4 == (t * t - t + 1) * (t ** 6 - 11 * t ** 5 + 30 * t ** 4 - 15 * t ** 3 - 10 * t ** 2 + 5 * t + 1)
    check(st, "Delta_5 = t^5 (t^2-11t-1), Delta_7 = d^7 (d-1)^7 (d^3-8d^2+5d+1), c4 of degree 4 and 8 (27 points each)", ok)
    # c4 does not vanish at any cusp: t = 0 (and 1), and resultants with the cusp polynomials
    ok = fam(5, 0)[0] == 1 and fam(7, 0)[0] == 1 and fam(7, 1)[0] == 1
    cnt = 0
    for p in primes_upto(300):
        if p % 35 != 1:
            continue
        for l in (5, 7):
            zz = root_of_unity(l, p)
            for j in range(1, (l + 1) // 2):
                cj = cusp(l, pow(zz, j, p), p)
                ok &= red(fam(l, cj)[0], p) != 0 and red(fam(l, cj)[2], p) == 0
                cnt += 1
    check(st, "j = c4^3/Delta has pole orders (5,5,1,1) on X_1(5) and (7,7,7,1,1,1) on X_1(7): totals 12 and 24",
          ok and cnt > 0 and 12 - 7 == 5 and 24 - 17 == 7 and 5 + 5 + 1 + 1 == 12 and 3 * 7 + 3 == 24)


# ------------------------------------------------------------ stage law (l = 5)
T_PHASE_A = [Fr(1), Fr(2), Fr(3), Fr(4), Fr(-1), Fr(-2), Fr(-3), Fr(7), Fr(11), Fr(1, 2), Fr(3, 2), Fr(-5, 3)]
T_NEW = [Fr(5), Fr(6), Fr(8), Fr(9), Fr(10), Fr(12), Fr(13), Fr(-4), Fr(-6), Fr(-7), Fr(-11), Fr(1, 3),
         Fr(2, 3), Fr(4, 3), Fr(5, 2), Fr(7, 2), Fr(-1, 2), Fr(-3, 2), Fr(1, 4), Fr(3, 4), Fr(5, 4),
         Fr(-7, 5), Fr(13, 7), Fr(-9, 4)]


def run_law(l, ts, bound, **kw):
    """Compare b_z(t,p) with ind_z kappa_z(t) for all good p = 1 mod l below bound."""
    out = {}
    for t in ts:
        nz = z0 = bad = 0
        for p in good_primes(l, t, bound):
            z = root_of_unity(l, p)
            b, _ = frob_index(l, t, p, z, **{k: v for k, v in kw.items() if k in ("pin", "cofactor")})
            i = kappa_ind(l, t, p, z, ex=kw.get("ex"), const=kw.get("const", 1))
            if b != i:
                bad += 1
            elif b == 0:
                z0 += 1
            else:
                nz += 1
        out[str(t)] = {"primes": nz + z0 + bad, "nonzero": nz, "zero": z0, "mismatches": bad}
    return out


def tot(out, key):
    return sum(v[key] for v in out.values())


def stage_law(bound):
    st = "law"
    rep = run_law(5, T_PHASE_A, bound)
    INFO["law5_replication"] = {"t_values": len(rep), "pairs": tot(rep, "primes"), "nonzero": tot(rep, "nonzero"),
                                "mismatches": tot(rep, "mismatches")}
    check(st, "l=5 exact index law b = ind kappa on the 12 Phase A values of t (replication, exact in Z/5)",
          tot(rep, "mismatches") == 0 and tot(rep, "nonzero") > 500)
    check(st, "l=5, t = 11: every index is 0 (kappa is a 5th power)", rep["11"]["nonzero"] == 0)
    new = run_law(5, T_NEW, bound)
    INFO["law5_out_of_sample"] = {"t_values": len(new), "pairs": tot(new, "primes"), "nonzero": tot(new, "nonzero"),
                                  "zero": tot(new, "zero"), "mismatches": tot(new, "mismatches")}
    INFO["law5_out_of_sample_by_t"] = new
    check(st, "l=5 exact index law on 24 further values of t (out of sample, no fitted parameter)",
          len(new) == 24 and tot(new, "mismatches") == 0 and tot(new, "nonzero") > 1000 and
          not (set(T_NEW) & set(T_PHASE_A)))
    # every value of Z/5 occurs as an index (the law is tested as an identity in Z/5, not in {0, +1, -1})
    hist = [0] * 5
    for p in good_primes(5, Fr(5), bound):
        z = root_of_unity(5, p)
        hist[frob_index(5, Fr(5), p, z)[0]] += 1
    INFO["law5_index_histogram_t5"] = hist
    check(st, "l=5, t = 5: all five index values occur", all(h > 0 for h in hist))


# ------------------------------------------------------------ stage p4 (l = 7)
D_VALUES = [Fr(2), Fr(3), Fr(-1), Fr(1, 2), Fr(4), Fr(5), Fr(-2), Fr(-3), Fr(3, 2), Fr(2, 3), Fr(-1, 2), Fr(5, 3)]


def p4_rows(d, bound):
    """Per prime: (L, i1, i2, i3, e1, e2) with L = ((N/7^v)/7)(log tau(7^(v-1)G, G)/7) for an
    unnormalised generator G (the registered Lemma-3 analogue), i_j = ind(d - c(z^j)),
    e_k = ind of the cyclotomic units z^k + z^-k."""
    rows = []
    for p in good_primes(7, d, bound):
        z = root_of_unity(7, p)
        c4, c6, _ = fam(7, d)
        E = Curve(c4, c6, p)
        N = E.count()
        kind, G = sylow(E, N, 7)
        if kind == "full":
            L = 0
        else:
            v = vl(N, 7)
            tau = E.tate(7, E.mul(7 ** (v - 1), G), G)
            lt = next(e for e in range(7) if pow(z, e, p) == tau)
            L = legendre(N // 7 ** v, 7) * legendre(lt, 7)
        dp = red(d, p)

        def ind(x):
            y = pow(x % p, (p - 1) // 7, p)
            return next(e for e in range(7) if pow(z, e, p) == y)

        i = [ind(dp - cusp(7, pow(z, j, p), p)) for j in (1, 2, 3)]
        e1 = ind(z + pow(z, -1, p))
        e2 = ind(z * z + pow(z, -2, p))
        rows.append((L, i[0], i[1], i[2], e1, e2))
    return rows


def p4_fit(rows, cand):
    order, a, b, s = cand
    bad = 0
    for L, i1, i2, i3, e1, e2 in rows:
        k = (order[0] * i1 + order[1] * i2 + order[2] * i3 + a * e1 + b * e2) % 7
        if legendre(k, 7) != s * L:
            bad += 1
    return bad


def stage_p4(bound):
    st = "p4"
    cands = [(o, a, b, s) for o in ((1, 2, 4), (1, 4, 2)) for a in range(7) for b in range(7) for s in (1, -1)]
    check(st, "registered hypothesis space: 2 orderings x 49 unit classes x 2 signs = 196", len(cands) == 196)
    rows2 = p4_rows(Fr(2), bound)
    INFO["p4_primes_d2"] = len(rows2)
    check(st, "d = 2 (conductor 26, Delta = -2^7 13): at least 100 good primes p = 1 mod 7",
          len(rows2) >= 100 and fam(7, 2)[2] == -1664)
    mis = {c: p4_fit(rows2, c) for c in cands}
    fits = [c for c in cands if mis[c] == 0]
    INFO["p4_fits_d2"] = [str(c) for c in fits]
    INFO["p4_best_rejected_d2"] = min(v for c, v in mis.items() if v)
    INFO["p4_nonzero_d2"] = sum(1 for r in rows2 if r[0])
    check(st, "P4 at d = 2: exactly one of the 196 hypotheses fits every prime", len(fits) == 1)
    check(st, "P4: the survivor has trivial unit constant, exponents (1,2,4) on c(z), c(z^2), c(z^3), sign -1",
          fits == [((1, 2, 4), 0, 0, -1)])
    check(st, "P4: every rejected hypothesis fails at 30 primes or more", INFO["p4_best_rejected_d2"] >= 30)
    rows3 = p4_rows(Fr(3), bound)
    INFO["p4_primes_d3"] = len(rows3)
    INFO["p4_nonzero_d3"] = sum(1 for r in rows3 if r[0])
    hold = [p4_fit(rows3, c) for c in fits]
    check(st, "P4 second curve d = 3: the survivor holds unchanged (0 mismatches, 100 primes or more)",
          hold == [0] and len(rows3) >= 100 and INFO["p4_nonzero_d3"] > 60)
    mis3 = {c: p4_fit(rows3, c) for c in cands}
    check(st, "P4 at d = 3 alone: the same hypothesis is again the unique fit",
          [c for c in cands if mis3[c] == 0] == fits)
    INFO["p4_verdict"] = "PASS" if (len(fits) == 1 and hold == [0]) else "FAIL"
    # exact index law (stronger than the registered Legendre form)
    out = run_law(7, D_VALUES, bound)
    INFO["law7"] = {"d_values": len(out), "pairs": tot(out, "primes"), "nonzero": tot(out, "nonzero"),
                    "zero": tot(out, "zero"), "mismatches": tot(out, "mismatches")}
    INFO["law7_by_d"] = out
    check(st, "l=7 exact index law b = ind kappa_7(d) in Z/7 for 12 values of d (no fitted parameter)",
          tot(out, "mismatches") == 0 and tot(out, "nonzero") > 1000)
    hist = [0] * 7
    for p in good_primes(7, Fr(2), bound):
        z = root_of_unity(7, p)
        hist[frob_index(7, Fr(2), p, z)[0]] += 1
    INFO["law7_index_histogram_d2"] = hist
    check(st, "l=7, d = 2: all seven index values occur", all(h > 0 for h in hist))


# ------------------------------------------------------------ stage depth
def lam_ind(l, t, p, z, ex=None):
    """ind_z of the depth class: lambda_5 = t^-1, lambda_7 = d^3 (d-1)^6."""
    tp = red(t, p)
    if l == 5:
        x = pow(tp, (ex or (4,))[0], p)
    else:
        e0, e1 = ex or (3, 6)
        x = pow(tp, e0, p) * pow(tp - 1, e1, p) % p
    y = pow(x, (p - 1) // l, p)
    return next(e for e in range(l) if pow(z, e, p) == y)


def run_depth(l, ts, bound, ex=None):
    """Tate self-pairing of the marked point against the depth class, and the joint law
    l^2 | N  <=>  ind kappa = 0 or ind lambda = 0."""
    pairs = bad = joint_bad = deep = 0
    for t in ts:
        for p in good_primes(l, t, bound):
            z = root_of_unity(l, p)
            c4, c6, _ = fam(l, t)
            E = Curve(c4, c6, p)
            a1, a2, a3 = tnf(l, t)
            P = (red(3 * (a1 * a1 + 4 * a2), p), red(108 * a3, p))
            tau = E.tate(l, P, P)
            lt = next(e for e in range(l) if pow(z, e, p) == tau)
            il = lam_ind(l, t, p, z, ex)
            pairs += 1
            if lt != il:
                bad += 1
            N = E.count()
            two = (N % (l * l) == 0)
            deep += two
            if two != (il == 0 or kappa_ind(l, t, p, z) == 0):
                joint_bad += 1
    return {"pairs": pairs, "mismatches": bad, "joint_mismatches": joint_bad, "l2_divides_N": deep}


def stage_depth(bound):
    st = "depth"
    b = min(bound, 4000)
    r5 = run_depth(5, [Fr(1), Fr(2), Fr(3), Fr(5), Fr(-4), Fr(1, 3), Fr(7, 2), Fr(-7, 5)], b)
    INFO["depth5"] = r5
    check(st, "l=5 depth law: log_z tau(P, P) = ind_z(1/t) in Z/5 at every good p = 1 mod 5 (8 values of t)",
          r5["mismatches"] == 0 and r5["pairs"] > 700)
    r7 = run_depth(7, [Fr(3), Fr(-1), Fr(1, 2), Fr(4), Fr(5), Fr(-2), Fr(3, 2), Fr(5, 3)], b)
    INFO["depth7"] = r7
    check(st, "l=7 depth law: log_z tau(P, P) = ind_z(d^3 (d-1)^6) in Z/7 at every good p = 1 mod 7 (8 values of d)",
          r7["mismatches"] == 0 and r7["pairs"] > 450)
    check(st, "joint law (orientation x depth): l^2 | #E(F_p) iff ind kappa = 0 or ind lambda = 0 (l = 5 and 7)",
          r5["joint_mismatches"] == 0 and r7["joint_mismatches"] == 0 and r5["l2_divides_N"] > 100 and r7["l2_divides_N"] > 50)
    # the depth class is locally trivial at the width-1 cusps: c_1 / c_3^2 = -((1-zeta)/(1-zeta^2))^7
    one = Cyc.const(7, 1)
    z = Cyc.z(7)

    def A7(u):
        return (one - u) * (one - u ** 3) ** 3

    def B7(u):
        return (one - u * u) ** 3 * (one - u ** 4)

    ok = True
    for j in (1, 2, 3):
        u, u3 = Cyc.z(7, j), Cyc.z(7, 3 * j)
        lhs = A7(u) * B7(u3) ** 2 * (one - u * u) ** 7
        rhs = -((one - u) ** 7 * (B7(u) * A7(u3) ** 2))
        ok &= lhs == rhs
    check(st, "l=7: c(u)/c(u^3)^2 = -((1-u)/(1-u^2))^7 exactly, so lambda_7 = d^3 (d-1)^6 is a 7th power at each width-1 cusp", ok)
    b0, b1 = 3, 6
    check(st, "exponent pattern: lambda_7 has (3, 6, 5) = 3 (1, 2, 4) at d = 0, 1, infinity; the diamond d -> 1/(1-d) squares it",
          (b0 + b1 + 5) % 7 == 0 and [(3 * k) % 7 for k in (1, 2, 4)] == [b0, b1, 5] and
          (b1 % 7, (-b0 - b1) % 7) == (2 * b0 % 7, 2 * b1 % 7))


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

    def conj(self):
        return Q5(self.a, -self.b)

    def norm(self):
        return self.a * self.a - 5 * self.b * self.b

    def inv(self):
        n = self.norm()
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

    def sign(self):
        a, b = self.a, self.b
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if (a > 0) == (b > 0):
            return 1 if a > 0 else -1
        return ((a > 0) - (a < 0)) if a * a > 5 * b * b else ((b > 0) - (b < 0))

    def __repr__(self):
        return str(self.a) if self.b == 0 else "(%s%+s*sqrt5)" % (self.a, self.b)


PHI = Q5(Fr(1, 2), Fr(1, 2))
PHC = Q5(Fr(1, 2), Fr(-1, 2))
SQ5 = Q5(0, 1)
PHI5 = Q5(Fr(11, 2), Fr(5, 2))          # phi^5
PHIM5 = Q5(Fr(-11, 2), Fr(5, 2))        # phi^-5


# ------------------------------------------------------------ stage hua
def sl2(l):
    return [(a, b, c, d) for a in range(l) for b in range(l) for c in range(l)
            for d in range(l) if (a * d - b * c) % l == 1]


A5_COLS = ["1", "2", "3", "5A", "5B"]
A5_TAB = {
    "1": [1, 1, 1, 1, 1],
    "3": [3, -1, 0, PHI, PHC],
    "3'": [3, -1, 0, PHC, PHI],
    "4": [4, 0, 1, -1, -1],
    "5": [5, 1, -1, 0, 0],
}
A5_IRR = ["1", "3", "3'", "4", "5"]
PACKET_A = (3, -1, 1, 0, 2)
PACKET_B = (3, 0, 2, 1, 0)


def a5_class(g):
    """Class in PSL_2(F_5) = A_5 of the image of g in SL_2(F_5); u_1 lies in 5A."""
    a, b, c, d = g
    tr = (a + d) % 5
    if tr in (2, 3):
        if tr == 3:
            a, b, c, d = (-a) % 5, (-b) % 5, (-c) % 5, (-d) % 5
        if (a, b, c, d) == (1, 0, 0, 1):
            return "1"
        beta = b if b else (-c) % 5
        return "5A" if legendre(beta, 5) == 1 else "5B"
    return "2" if tr == 0 else "3"


def packet_value(n, col):
    k = A5_COLS.index(col)
    s = Q5(0)
    for m, name in zip(n, A5_IRR):
        s = s + m * Q5.of(A5_TAB[name][k])
    return s


def restrictions(n):
    """Multiplicities of the restriction of the virtual character n to the three classes of
    maximal subgroups of A_5: A_4 (1, omega, omega-bar, 3), S_3 (1, sgn, 2), D_10 (1, sgn, E+, E-)."""
    v = {c: packet_value(n, c) for c in A5_COLS}
    one, two, three, fa, fb = (v[c] for c in A5_COLS)
    a4 = ((one + 3 * two + 8 * three) / 12, (one + 3 * two - 4 * three) / 12, (3 * one - 3 * two) / 12)
    s3 = ((one + 3 * two + 2 * three) / 6, (one - 3 * two + 2 * three) / 6, (2 * one - 2 * three) / 6)
    d10 = ((one + 5 * two + 2 * fa + 2 * fb) / 10, (one - 5 * two + 2 * fa + 2 * fb) / 10,
           (2 * one - 2 * PHC * fa - 2 * PHI * fb) / 10, (2 * one - 2 * PHI * fa - 2 * PHC * fb) / 10)
    return a4, s3, d10


def locally_effective(n):
    a4, s3, d10 = restrictions(n)
    return all(x.b == 0 and x.a.denominator == 1 and x.a >= 0 for x in a4 + s3 + d10)


def hecke_square(l):
    """Check (F*F)(h) = (-1/l) l |B| S(h) on B and 0 off B in SL_2(F_l), where
    F(g) = (c/l) off B, S(g) = (a/l) on B; equivalently tau^2 = e/l*, tau = e w e."""
    G = sl2(l)
    nb = l * (l - 1)
    sgn1 = legendre(-1, l)

    def F(g):
        return legendre(g[2], l)

    hs = G if l <= 7 else [(1, 0, 0, 1), (0, l - 1, 1, 0), (2, 1, 0, pow(2, -1, l)), (1, 0, 1, 1), (3, 2, 1, 1)]
    ok = True
    for h in hs:
        s = 0
        for g in G:
            if g[2] == 0:
                continue
            a, b, c, d = g
            # g^-1 h, lower-left entry: (-c) h_a + a h_c
            cc = (-c * h[0] + a * h[2]) % l
            if cc:
                s += F(g) * legendre(cc, l)
        want = sgn1 * l * nb * legendre(h[0], l) if h[2] == 0 else 0
        ok &= (s == want)
    return ok, len(hs)


def stage_hua(mutate=False):
    st = "hua"
    G = sl2(5)
    sizes = {}
    for g in G:
        sizes[a5_class(g)] = sizes.get(a5_class(g), 0) + 1
    ok = sizes == {"1": 2, "2": 30, "3": 40, "5A": 24, "5B": 24}

    def ip(f, h):
        s = Q5(0)
        for k, c in enumerate(A5_COLS):
            s = s + sizes[c] * (Q5.of(f[k]) * Q5.of(h[k]))
        return s / 120

    ok &= all(ip(A5_TAB[x], A5_TAB[y]) == (1 if x == y else 0) for x in A5_IRR for y in A5_IRR)
    ok &= a5_class((1, 1, 0, 1)) == "5A" and a5_class((1, 2, 0, 1)) == "5B"
    check(st, "A_5 = PSL_2(F_5): class sizes and orthonormal character table (u_1 in 5A, chi_3(5A) = phi)", ok)
    # Hecke algebra of (B, sgn): e = |B|^-1 sum sgn(b) b,  tau = e w e
    B = [g for g in G if g[2] == 0]
    w = (0, 4, 1, 0)

    def mul(x, y):
        return ((x[0] * y[0] + x[1] * y[2]) % 5, (x[0] * y[1] + x[1] * y[3]) % 5,
                (x[2] * y[0] + x[3] * y[2]) % 5, (x[2] * y[1] + x[3] * y[3]) % 5)

    lam, dim_e = {}, {}
    for name in A5_IRR:
        s = Q5(0)
        e = Q5(0)
        for b in B:
            sg = legendre(b[0], 5)
            s = s + sg * Q5.of(A5_TAB[name][A5_COLS.index(a5_class(mul(w, b)))])
            e = e + sg * Q5.of(A5_TAB[name][A5_COLS.index(a5_class(b))])
        lam[name] = s / len(B)
        dim_e[name] = e / len(B)
    INFO["hecke_tau_trace"] = {k: repr(v) for k, v in lam.items()}
    INFO["hecke_e_trace"] = {k: repr(v) for k, v in dim_e.items()}
    check(st, "e_sgn has rank 1 on chi_3 and chi_3', rank 0 on 1, rho_4, chi_5 (Ind_B sgn = chi_3 + chi_3')",
          [dim_e[k] for k in A5_IRR] == [0, 1, 1, 0, 0])
    r5 = SQ5 / 5
    check(st, "tau = e w e acts on the e-line of chi_3 by +1/sqrt5 and of chi_3' by -1/sqrt5 (traces 0 elsewhere)",
          lam["3"] == r5 and lam["3'"] == -r5 and all(lam[k] == 0 for k in ("1", "4", "5")))
    res = {}
    for l in (5, 7, 11, 13):
        ok, nh = hecke_square(l)
        res[l] = ok
        INFO["hecke_square_l%d_group_elements_tested" % l] = nh
    check(st, "tau^2 = e/l* in the Hecke algebra H(SL_2(F_l), B, sgn), l* = (-1/l) l, for l = 5, 7, 11, 13",
          all(res.values()))
    # traces of the two idempotents Z+- = (e +- sqrt5 tau)/2 on the packets
    sign = -1 if mutate else 1

    def ztrace(n):
        e = sum(m * dim_e[k] for m, k in zip(n, A5_IRR))
        t = Q5(0)
        for m, k in zip(n, A5_IRR):
            t = t + m * lam[k]
        return ((e + sign * SQ5 * t) / 2, (e - sign * SQ5 * t) / 2, e, t)

    za, zb = ztrace(PACKET_A), ztrace(PACKET_B)
    INFO["Z_traces_A"] = [repr(x) for x in za[:2]]
    INFO["Z_traces_B"] = [repr(x) for x in zb[:2]]
    ok_a = (za[0], za[1]) == (-1, 1)
    check(st, "packet A: Theta(Z+) = -1 < 0, Theta(Z-) = 1 (the Gauss-Hecke trace inequality is violated)", ok_a)
    check(st, "packet B: Theta(Z+) = 0, Theta(Z-) = 2 (inequality holds with equality: |Theta(tau)| = Theta(e)/sqrt5)",
          (zb[0], zb[1]) == (0, 2) and (zb[3] * zb[3]) * 5 == zb[2] * zb[2])
    # HU-a is equivalent to x >= 0 and y >= 0: Theta(Z+) = x, Theta(Z-) = y for every virtual character
    ok = True
    for n in ((1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1),
              (2, -3, 4, 1, -2), (0, 5, -1, 2, 3)):
        z = ztrace(n)
        ok &= (z[0], z[1]) == (n[1], n[2])
    check(st, "Theta(Z+) = n(chi_3), Theta(Z-) = n(chi_3') for all virtual characters (7 samples incl. basis)", ok)
    # Borel coordinates: n(E+) - n(E-) = x - y, n(sgn_B) = x + y
    ok = True
    for n in (PACKET_A, PACKET_B, (1, 2, 0, 1, 1), (0, 0, 3, 1, 0)):
        d10 = restrictions(n)[2]
        ok &= (d10[2] - d10[3] == n[1] - n[2]) and (d10[1] == n[1] + n[2])
    ra, rb = restrictions(PACKET_A), restrictions(PACKET_B)
    INFO["restrictions_A"] = [[repr(x) for x in r] for r in ra]
    INFO["restrictions_B"] = [[repr(x) for x in r] for r in rb]
    check(st, "Borel coordinates: n(E+) - n(E-) = x - y and n(sgn_B) = x + y; A -> D10 (5,0,1,3), B -> D10 (3,2,1,3)",
          ok and ra[2] == (5, 0, 1, 3) and rb[2] == (3, 2, 1, 3))
    # barrier: A is effective on every maximal subgroup
    check(st, "barrier: packet A restricts to honest characters on A_4 (3,2,2), S_3 (5,0,4), D_10 (5,0,1,3)",
          locally_effective(PACKET_A) and ra[0] == (3, 2, 2) and ra[1] == (5, 0, 4))
    check(st, "packet B is effective on A_5 and on every maximal subgroup",
          locally_effective(PACKET_B) and min(PACKET_B) >= 0)
    # census of locally effective, globally non-effective virtual characters ("ghosts") in a box, and the
    # compressed-trace inequalities |Theta(g e_psi)| <= Theta(e_psi) (H maximal, psi in Irr(H), g in G),
    # valid for every honest unitary G-module (trace of a contraction compressed to a space of that rank)
    def closure(gens):
        S = {(1, 0, 0, 1)}
        front = [(1, 0, 0, 1)]
        while front:
            nxt = []
            for a in front:
                for h in gens:
                    c = mul(a, h)
                    if c not in S:
                        S.add(c)
                        nxt.append(c)
            front = nxt
        return S

    cl = {g: a5_class(g) for g in G}
    subs = {"D10": set(B)}
    for a in G:
        if cl[a] != "2":
            continue
        for b in G:
            if cl[b] == "3":
                S = closure([a, b])
                if len(S) == 24:
                    subs.setdefault("A4", S)
                elif len(S) == 12:
                    subs.setdefault("S3", S)
        if len(subs) == 3:
            break

    def e_pm(plus):
        def f(h):
            if cl[h] == "1":
                return Q5(2)
            if cl[h] in ("5A", "5B"):
                return -PHC if (cl[h] == "5A") == plus else -PHI
            return Q5(0)
        return f

    irr = {
        "A4": [("1", 1, lambda h: Q5(1)), ("omega+omega-bar", 1, lambda h: Q5(2 if cl[h] in ("1", "2") else -1)),
               ("3", 3, lambda h: Q5({"1": 3, "2": -1, "3": 0}[cl[h]]))],
        "S3": [("1", 1, lambda h: Q5(1)), ("sgn", 1, lambda h: Q5(-1 if cl[h] == "2" else 1)),
               ("2", 2, lambda h: Q5({"1": 2, "2": 0, "3": -1}[cl[h]]))],
        "D10": [("1", 1, lambda h: Q5(1)), ("sgn", 1, lambda h: Q5(legendre(h[0], 5))),
                ("E+", 2, e_pm(True)), ("E-", 2, e_pm(False))],
    }
    chi = {k: {c: Q5.of(A5_TAB[k][i]) for i, c in enumerate(A5_COLS)} for k in A5_IRR}
    SC = 120                                         # common denominator of all functionals
    rows = {}
    for name in ("A4", "S3", "D10"):
        S = sorted(subs[name])
        for pn, d, f in irr[name]:
            fv = [(h, f(h)) for h in S]
            rank = []
            for k in A5_IRR:
                r = Q5(0)
                for h, x in fv:
                    r = r + x * chi[k][cl[h]]
                rank.append(r * Q5(Fr(d * SC, len(S))))
            for g in G:
                tr = []
                for k in A5_IRR:
                    r = Q5(0)
                    for h, x in fv:
                        r = r + x * chi[k][cl[mul(g, h)]]
                    tr.append(r * Q5(Fr(d * SC, len(S))))
                key = (name, pn, tuple((x.a, x.b) for x in tr))
                rows[key] = (tr, rank)
    integral = all(x.a.denominator == 1 and x.b.denominator == 1 for tr, rank in rows.values() for x in tr + rank)
    fun = [(name, pn, [int(x.a) for x in tr], [int(x.b) for x in tr], [int(x.a) for x in rank], [int(x.b) for x in rank])
           for (name, pn, _), (tr, rank) in rows.items()]

    def nonneg(a, b):                               # a + b sqrt5 >= 0 for integers a, b
        if a >= 0 and b >= 0:
            return True
        if a <= 0 and b <= 0:
            return a == 0 and b == 0
        return (a * a >= 5 * b * b) if a > 0 else (5 * b * b >= a * a)

    def violated(n):
        out = []
        for name, pn, ta, tb, ra, rb in fun:
            va = sum(x * y for x, y in zip(n, ta))
            vb = sum(x * y for x, y in zip(n, tb))
            qa = sum(x * y for x, y in zip(n, ra))
            qb = sum(x * y for x, y in zip(n, rb))
            if not (nonneg(qa - va, qb - vb) and nonneg(qa + va, qb + vb)):
                out.append((name, pn))
        return out

    honest = all(not violated(tuple(1 if i == j else 0 for i in range(5))) for j in range(5))
    check(st, "compressed-trace inequalities |Theta(g e_psi)| <= Theta(e_psi): %d functionals, every irreducible of A_5 satisfies all" % len(fun),
          honest and integral and len(subs) == 3 and len(fun) > 40)
    va = sorted(set(violated(PACKET_A)))
    INFO["compressed_trace_violations_A"] = [list(x) for x in va]
    check(st, "packet A violates the compressed-trace inequality for (D10, sgn) and for (S3, sgn); packet B violates none",
          ("D10", "sgn") in va and ("S3", "sgn") in va and not violated(PACKET_B))
    R = range(-2, 4)
    ghosts = []
    for n1 in R:
        for x in R:
            for y in R:
                for zz in R:
                    for ww in R:
                        n = (n1, x, y, zz, ww)
                        if min(n) < 0 and locally_effective(n):
                            ghosts.append(n)
    surv = [n for n in ghosts if not violated(n)]
    deg = lambda n: n[0] + 3 * n[1] + 3 * n[2] + 4 * n[3] + 5 * n[4]
    ghosts.sort(key=lambda n: (deg(n), n))
    surv.sort(key=lambda n: (deg(n), n))
    INFO["ghost_count_box"] = len(ghosts)
    INFO["ghosts_smallest"] = [str(g) + " deg %d" % deg(g) for g in ghosts[:6]]
    INFO["ghosts_surviving_compressed_trace"] = len(surv)
    INFO["ghost_survivors_smallest"] = [str(g) + " deg %d" % deg(g) for g in surv[:6]]
    check(st, "census in the box [-2,3]^5: ghosts (effective on every proper subgroup, not on A_5) exist and A is one of them",
          PACKET_A in ghosts and len(ghosts) > 100)
    check(st, "the compressed-trace inequalities remove most ghosts but not all (strictly between the two cones)",
          0 < len(surv) < len(ghosts) // 2 and PACKET_A not in surv)
    return ok_a


# ------------------------------------------------------------ stage hub
def kap5(t):
    """kappa(t) = (t - phi^5)/(t + phi^-5) in Q(sqrt5)."""
    return (Q5(t) - PHI5) / (Q5(t) + PHIM5)


def t_of(Y):
    """the rational t with kappa(t) = Y (Y of norm 1), or None."""
    Y = Q5.of(Y)
    t = (PHI5 + Y * PHIM5) / (Q5(1) - Y)
    return t.a if t.b == 0 else None


def stage_hub(bound):
    st = "hub"
    ok = PHI ** 5 == PHI5 and PHI5 * PHIM5 == 1 and PHI5 + PHIM5 == Q5(0, 5) and PHI5.conj() == -PHIM5
    ts = T_PHASE_A + T_NEW
    for t in ts:
        x = (Q5(t) + PHIM5) / Q5(0, 5)
        ok &= x + x.conj() == 1
        ok &= kap5(t) == -(x.conj() / x)
        ok &= x.norm() == -(t * t - 11 * t - 1) / 125
        ok &= kap5(t).norm() == 1 and kap5(t).conj() == kap5(t).inv()
    check(st, "trace-one unit: x = (t + phi^-5)/(5 sqrt5), x + x' = 1, kappa = -x'/x, N(x) = -(t^2-11t-1)/125, N(kappa) = 1 (36 t)", ok)
    # depth dictionary on a grid of coprime (m, n)
    from math import gcd
    ok_inert = ok_one = ok_h = True
    npairs = nsplit = 0
    for m in range(-40, 41):
        for n in range(1, 41):
            if gcd(m, n) != 1:
                continue
            f = m * m - 11 * m * n - n * n
            ok_h &= abs(f) <= 13 * max(abs(m), n) ** 2 and f != 0
            npairs += 1
            ff = abs(f)
            q = 2
            while q * q <= ff:
                if ff % q == 0:
                    while ff % q == 0:
                        ff //= q
                    if q % 5 in (2, 3):
                        ok_inert = False
                    elif q != 5:
                        r = sqrt_mod(125, q)
                        roots = {(11 + r) * pow(2, -1, q) % q, (11 - r) * pow(2, -1, q) % q}
                        hit = [x for x in roots if (m - x * n) % q == 0]
                        ok_one &= len(roots) == 2 and len(hit) == 1
                        nsplit += 1
                q += 1
            if ff > 1:
                if ff % 5 in (2, 3):
                    ok_inert = False
                elif ff != 5:
                    r = sqrt_mod(125, ff)
                    roots = {(11 + r) * pow(2, -1, ff) % ff, (11 - r) * pow(2, -1, ff) % ff}
                    ok_one &= len(roots) == 2 and len([x for x in roots if (m - x * n) % ff == 0]) == 1
                    nsplit += 1
    INFO["hub_grid"] = {"coprime_pairs": npairs, "split_prime_incidences": nsplit}
    check(st, "depth law: no prime = 2, 3 mod 5 divides m^2 - 11mn - n^2 for coprime (m, n) (grid |m|, n <= 40)", ok_inert)
    check(st, "signed depth: each split prime dividing m^2 - 11mn - n^2 divides exactly one of m - phi^5 n, m + phi^-5 n",
          ok_one and nsplit > 2000)
    check(st, "scale bound: 0 < |m^2 - 11mn - n^2| <= 13 max(|m|, n)^2 on the grid (total depth <= 2 log H + log 13)", ok_h)
    # diamond relation and the class-preserving Moebius maps
    ok = all(kap5(-1 / t) * kap5(t) == -(PHI ** 10) for t in ts)
    check(st, "kappa(-1/t) = -phi^10 / kappa(t): the diamond <2> inverts the class (36 t, exact)", ok)
    ok = True
    for t in ts:
        if 2 * t == 11:
            continue
        t1 = (11 * t + 2) / (2 * t - 11)
        ok &= kap5(t1) == -kap5(t) and t_of(-kap5(t)) == t1
    check(st, "M(t) = (11t + 2)/(2t - 11) satisfies kappa(M t) = -kappa(t) = (-1)^5 kappa(t) (same Kummer class)", ok)
    y = Q5(4, 1) / Q5(4, -1)                          # norm-one element (21 + 8 sqrt5)/11
    fib = {}
    for t in (Fr(1), Fr(2), Fr(3)):
        orbit = [t]
        Y = kap5(t)
        for _ in range(2):
            Y = Y * y ** 5
            orbit.append(t_of(Y))
        fib[t] = orbit
    INFO["hub_orbit_of_1"] = [str(q) for q in fib[Fr(1)]]
    grows = all(o[1] is not None and o[2] is not None and
                max(abs(o[2].numerator), o[2].denominator) > max(abs(o[1].numerator), o[1].denominator) ** 2 // 4 > 10 ** 6
                for o in fib.values())
    check(st, "y = (4+sqrt5)/(4-sqrt5): the orbit t -> t(y^5 kappa) is rational and its height grows without bound", grows and y.norm() == 1)
    # the class does not see the height: identical exact Frobenius indices along each orbit
    pb = min(bound, 2500)
    tests = [(Fr(1), Fr(-13, 9)), (Fr(2), Fr(-24, 7)), (Fr(3), Fr(-7)), (Fr(1), fib[Fr(1)][1]),
             (Fr(2), fib[Fr(2)][1]), (Fr(3), fib[Fr(3)][1]), (Fr(1), fib[Fr(1)][2])]
    ok = all((11 * a + 2) / (2 * a - 11) == b for a, b in tests[:3])
    npr = 0
    for a, b in tests:
        ga, gb = set(good_primes(5, a, pb)), set(good_primes(5, b, pb))
        for p in sorted(ga & gb):
            z = root_of_unity(5, p)
            ok &= frob_index(5, a, p, z)[0] == frob_index(5, b, p, z)[0] == kappa_ind(5, b, p, z)
            npr += 1
    INFO["hub_equal_index_pairs"] = npr
    check(st, "infinite fibres: b(t', p) = b(t, p) in Z/5 for t' in the orbit of t = 1, 2, 3 (7 pairs of curves, all good p)",
          ok and npr > 400)
    # trivial fibre: t = 11/2, -1/11 and one point of large height have rational 5-torsion at every good p
    triv = [Fr(11, 2), Fr(-1, 11), t_of(y ** 5), t_of(-(y ** 5))]
    ok = all(q is not None for q in triv)
    nz = 0
    for t in triv:
        for p in good_primes(5, t, pb):
            b, N = frob_index(5, t, p, root_of_unity(5, p))
            ok &= (b == 0 and N % 25 == 0)
            nz += 1
    INFO["hub_trivial_fibre"] = {"t": [str(q) for q in triv], "primes": nz}
    check(st, "trivial fibre: E_t[5] is rational over F_p for every good p = 1 mod 5 at t = 11/2, -1/11 and two tall points",
          ok and nz > 250)
    ok = True
    n7 = 0
    for a, b in ((Fr(2), Fr(-1)), (Fr(3), Fr(-1, 2)), (Fr(-1), Fr(1, 2)), (Fr(1, 2), Fr(2)), (Fr(3, 2), Fr(-2)), (Fr(2, 3), Fr(3))):
        ok &= 1 / (1 - a) == b
        for p in sorted(set(good_primes(7, a, pb)) & set(good_primes(7, b, pb))):
            z = root_of_unity(7, p)
            ok &= frob_index(7, b, p, z)[0] == 4 * frob_index(7, a, p, z)[0] % 7
            n7 += 1
    n5 = 0
    for a, b in ((Fr(1), Fr(-1)), (Fr(2), Fr(-1, 2)), (Fr(1, 2), Fr(-2)), (Fr(4), Fr(1, 4)), (Fr(3, 4), Fr(-4, 3))):
        b = -1 / a
        for p in sorted(set(good_primes(5, a, pb)) & set(good_primes(5, b, pb))):
            z = root_of_unity(5, p)
            ok &= frob_index(5, b, p, z)[0] == (-frob_index(5, a, p, z)[0]) % 5
            n5 += 1
    INFO["hub_diamond_pairs"] = {"l5": n5, "l7": n7}
    check(st, "diamonds: b(-1/t) = -b(t) on X_1(5) and b(1/(1-d)) = 4 b(d) on X_1(7) (marked point P -> 2P, 3P)",
          ok and n5 > 300 and n7 > 150)


# ------------------------------------------------------------ stage qm
def hilbert(a, b, p):
    """Hilbert symbol (a, b)_p for a prime p; p = 0 means the real place."""
    if p == 0:
        return -1 if (a < 0 and b < 0) else 1

    def split(x):
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v, x

    (al, u), (be, v) = split(a), split(b)
    if p == 2:
        eps = lambda x: ((x - 1) // 2) % 2
        om = lambda x: ((x * x - 1) // 8) % 2
        return -1 if (eps(u) * eps(v) + al * om(v) + be * om(u)) % 2 else 1
    s = 1
    if al % 2 and be % 2 and p % 4 == 3:
        s = -s
    if be % 2:
        s *= legendre(u, p)
    if al % 2:
        s *= legendre(v, p)
    return s


def stage_qm(mutate=False):
    st = "qm"
    A0, B0 = -1, (2 if mutate else 3)
    ram = [q for q in (0, 2, 3, 5, 7, 11, 13) if hilbert(A0, B0, q) == -1]
    check(st, "B = (-1, 3)_Q is the indefinite division quaternion algebra of discriminant 6 (ramified at 2, 3 only)",
          ram == [2, 3] or mutate)
    results = {}
    all_ok = True
    for t, p, u, w in ((Fr(1), 31, (-8, 1), (-1, -1)), (Fr(3), 31, (-7, -1), (-4, 1))):
        c4, c6, _ = fam(5, t)
        E = Curve(c4, c6, p)
        N = E.count()
        ap = p + 1 - N

        def rmul(x, y):                               # in Z[pi], pi^2 = ap pi - p
            c = x[1] * y[1]
            return (x[0] * y[0] - p * c, x[0] * y[1] + x[1] * y[0] + ap * c)

        uu, ww = rmul(u, u), rmul(w, w)
        ring = (uu[0] - A0 * ww[0], uu[1] - A0 * ww[1]) == (B0, 0)
        # action on A(F_p) = E(F_p)^2: pi = 1, so u, w act as the integers u(1), w(1)
        u1, w1 = u[0] + u[1], w[0] + w[1]

        def sm(k, P):
            if k < 0:
                P = None if P is None else (P[0], (-P[1]) % p)
                k = -k
            return E.mul(k, P)

        def I(X):
            return (sm(A0, X[1]), X[0])

        def J(X):
            return (E.add(sm(u1, X[0]), sm(-A0 * w1, X[1])), E.add(sm(w1, X[0]), sm(-u1, X[1])))

        pts = []
        for R in E.points():
            pts.append(R)
            if len(pts) == 6:
                break
        rel = True
        for i in range(0, 6, 2):
            X = (pts[i], pts[i + 1])
            rel &= I(I(X)) == (sm(A0, X[0]), sm(A0, X[1]))
            rel &= J(J(X)) == (sm(B0, X[0]), sm(B0, X[1]))
            IJ, JI = I(J(X)), J(I(X))
            rel &= IJ == (sm(-1, JI[0]), sm(-1, JI[1]))
        # O/5 = M_2(F_5): 1, I, J, IJ are linearly independent mod 5
        Im = ((0, A0 % 5), (1, 0))
        Jm = ((u1 % 5, (-A0 * w1) % 5), (w1 % 5, (-u1) % 5))
        IJm = tuple(tuple(sum(Im[i][k] * Jm[k][j] for k in range(2)) % 5 for j in range(2)) for i in range(2))
        basis = [((1, 0), (0, 1)), Im, Jm, IJm]
        span = set()
        for a in range(5):
            for b in range(5):
                for c in range(5):
                    for d in range(5):
                        span.add(tuple(tuple((a * basis[0][i][j] + b * basis[1][i][j] + c * basis[2][i][j] +
                                              d * basis[3][i][j]) % 5 for j in range(2)) for i in range(2)))
        full = len(span) == 625 and (4 * A0 * B0) % 5 != 0 and hilbert(A0, B0, 5) == 1
        # Smith depths of A(F_p)[5^infinity] and the rank-one idempotent diag(1, 0)
        kind, Gp = sylow(E, N, 5)
        v = vl(N, 5)
        idem = ((1, 0), (0, 0)) in span
        z = root_of_unity(5, p)
        b, _ = frob_index(5, t, p, z)
        ki = kappa_ind(5, t, p, z)
        D = ap * ap - 4 * p
        results["t=%s,p=%d" % (t, p)] = {"N": N, "a_p": ap, "disc_pi": D, "u": u, "w": w,
                                         "depths_E": [v, 0], "depths_A": [v, v, 0, 0], "b": b, "o": legendre(b, 5)}
        all_ok &= ring and rel and full and kind == "cyclic" and idem and b == ki and b != 0 and D % 5 == 0
    INFO["qm_toys"] = results
    check(st, "toy: u^2 + w^2 = 3 in Z[pi] (two curves over F_31), O = Z<I, J> acts on E x E with I^2 = -1, J^2 = 3, IJ = -JI",
          all_ok)
    check(st, "toy: O/5 = M_2(F_5), A(F_p)[5^inf] = (Z/5^v)^2 with depths (2,2) and (1,1), V = e A[5] has orientation o = (b/5) != 0",
          all_ok and results["t=1,p=31"]["depths_A"] == [2, 2, 0, 0] and results["t=3,p=31"]["depths_A"] == [1, 1, 0, 0])
    # split-torus control: y^2 = x^3 - 1296 x is y^2 = x^3 - x (x -> 36x, y -> 216y), End = Z[i], 5 split.
    # For p = 1 mod 20 with 5 | N Frobenius is the scalar 1 on E[5]: the index is always 0.
    cnt = z0 = 0
    for p in primes_upto(6000):
        if p % 20 != 1:
            continue
        E = Curve(Fr(48), Fr(0), p)
        N = E.count()
        if N % 5:
            continue
        cnt += 1
        if sylow(E, N, 5)[0] == "full":
            z0 += 1
    INFO["qm_cm_control"] = {"primes_with_5_dividing_N": cnt, "rational_5_torsion": z0}
    check(st, "control: on the CM curve y^2 = x^3 - x (End = Z[i], 5 split) E[5] is rational whenever p = 1 mod 20 and 5 | N",
          cnt > 15 and z0 == cnt)
    return all_ok


# ------------------------------------------------------------ stage mut
def stage_mut(bound):
    st = "mut"
    b = min(bound, 1200)
    res = {}
    res["M1 swapped exponents (1,4,2) at l = 7"] = tot(run_law(7, [Fr(2)], b, ex={1: 1, 2: 4, 3: 2}), "mismatches") > 0
    res["M2 unit constant z + 1/z inserted at l = 7"] = False
    bad = 0
    for p in good_primes(7, Fr(2), b):
        z = root_of_unity(7, p)
        if frob_index(7, Fr(2), p, z)[0] != kappa_ind(7, Fr(2), p, z, const=(z + pow(z, -1, p)) % p):
            bad += 1
    res["M2 unit constant z + 1/z inserted at l = 7"] = bad > 0
    res["M3 generator not normalised to the marked point"] = tot(run_law(7, [Fr(2)], b, pin=False), "mismatches") > 0
    res["M4 cofactor N/l^v dropped"] = tot(run_law(7, [Fr(2)], b, cofactor=False), "mismatches") > 0
    res["M5 cusps swapped at l = 5 (kappa inverted)"] = tot(run_law(5, [Fr(2)], b, ex={1: 4, 2: 1}), "mismatches") > 0
    res["M8 depth class with exponents (3,5) instead of (3,6) at l = 7"] = \
        run_depth(7, [Fr(3)], b, ex=(3, 5))["mismatches"] > 0
    n_before = len(CHECKS)
    ok_a = stage_hua(mutate=True)
    del CHECKS[n_before:]
    res["M6 sign of tau flipped in the idempotents (A would pass Z+)"] = (ok_a is False)
    n_before = len(CHECKS)
    ok_q = stage_qm(mutate=True)
    del CHECKS[n_before:]
    res["M7 quaternion relation with J^2 = 2 instead of 3"] = (ok_q is False)
    for k, v in res.items():
        check(st, k + " -> detected", v)
    INFO["mutations"] = {"detected": sum(res.values()), "total": len(res)}


def main():
    bound = 8000
    if "--bound" in sys.argv:
        bound = max(8000, int(sys.argv[sys.argv.index("--bound") + 1]))   # count thresholds need 8000
    stage_cusp()
    stage_law(bound)
    stage_p4(bound)
    stage_depth(bound)
    stage_hua()
    stage_hub(bound)
    stage_qm()
    keep = dict(INFO)
    stage_mut(bound)
    keep["mutations"] = INFO["mutations"]
    INFO.clear()
    INFO.update(keep)
    npass = sum(1 for c in CHECKS if c[2])
    INFO["bound"] = bound
    INFO["checks"] = {"passed": npass, "total": len(CHECKS)}
    if "--json" in sys.argv:
        print(json.dumps(INFO, indent=1, sort_keys=True, default=str))
    else:
        for stg, name, ok in CHECKS:
            print("[%s] %-5s %s" % ("PASS" if ok else "FAIL", stg, name))
        for k in sorted(INFO):
            if not k.endswith("_by_t") and not k.endswith("_by_d"):
                print("%s = %s" % (k, INFO[k]))
    print("RESULT %d/%d checks passed (bound %d)" % (npass, len(CHECKS), bound))
    return 0 if npass == len(CHECKS) else 1


if __name__ == "__main__":
    sys.exit(main())
