#!/usr/bin/env python3
"""Wave 21 common-object Phase A constructor -- exact toy values.

Standard library only, deterministic, exact arithmetic (no floats in any
check; floats appear only in two displayed log ratios).

Candidates
  C1  Whittaker-Tate orientation of the mod-5 Kummer-Tate structure
      (fibres of X(5) -> X(1); PSL_2(F_5) = A_5, SL_2(F_5) = 2.A_5).
  C2  Adelic Heisenberg (norm-residue / tame symbol) extension of the ideles.
  C3  Fermat-quotient jet (arithmetic logarithmic derivative) with the
      finite-logarithm carry.

Stages
  w2   SL_2(F_5) classes, character table, Gelfand-Graev orientation, the
       formal A_5 packets A and B and the formal 2.A_5 packet.
  k11  conductor-11, l = 5 Kummer-Tate test (pre-registered P1a/P1b).
  x15  replication of the same law at conductor 38 (pre-registered P2).
  klein zero-parameter closed form kappa(t) = (t - phi^5)/(t + phi^-5) on X_1(5) (P3).
  frey {2,3,5}-unit sums, Frey j-invariants, orientation signs, F_p(t).
  hil  Hilbert symbols, reciprocity, cross-term purity, tame symbol on F_p(t).
  fq   Fermat-quotient Wronskian identity, the 11-adic depth of 3, and P5.
  mut  mutation controls (each must FAIL its target check).

Usage:  python3 -B fable52_w21_common_object_phaseA_check.py [--json] [--bound N]
Exit 0 iff every check passes and every mutation is detected.
"""
import sys
import json
import math
from fractions import Fraction as Fr

CHECKS = []          # (stage, name, ok)
INFO = {}            # numbers quoted in the report


def check(stage, name, ok):
    CHECKS.append((stage, name, bool(ok)))
    return bool(ok)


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

    def __truediv__(self, n):
        return Q5(self.a / n, self.b / n)

    def __eq__(self, o):
        o = Q5.of(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def rational(self):
        return self.b == 0

    def sign(self):
        """Sign of the real number a + b*sqrt5 (sqrt5 > 0), exactly."""
        a, b = self.a, self.b
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if (a > 0) == (b > 0):
            return 1 if a > 0 else -1
        big_a = a * a > 5 * b * b
        return ((a > 0) - (a < 0)) if big_a else ((b > 0) - (b < 0))

    def __repr__(self):
        if self.b == 0:
            return str(self.a)
        return "(%s%+s*sqrt5)" % (self.a, self.b)


PHI = Q5(Fr(1, 2), Fr(1, 2))      # (1+sqrt5)/2
PHC = Q5(Fr(1, 2), Fr(-1, 2))     # (1-sqrt5)/2
SQ5 = Q5(0, 1)


def leg5(n):
    n %= 5
    return 0 if n == 0 else (1 if n in (1, 4) else -1)


# ------------------------------------------------------------ stage w2
def stage_w2():
    st = "w2"
    F = 5
    G = [(a, b, c, d) for a in range(F) for b in range(F) for c in range(F)
         for d in range(F) if (a * d - b * c) % F == 1]
    check(st, "SL2(F5) has 120 elements", len(G) == 120)

    def mul(x, y):
        return ((x[0] * y[0] + x[1] * y[2]) % F, (x[0] * y[1] + x[1] * y[3]) % F,
                (x[2] * y[0] + x[3] * y[2]) % F, (x[2] * y[1] + x[3] * y[3]) % F)

    def inv(x):
        return (x[3] % F, (-x[1]) % F, (-x[2]) % F, x[0] % F)

    one = (1, 0, 0, 1)

    def order(x):
        n, y = 1, x
        while y != one:
            y = mul(y, x)
            n += 1
        return n

    def u(b):
        return (1, b % F, 0, 1)

    def neg(x):
        return tuple((-t) % F for t in x)

    cls_of = {}
    classes = []
    for g in G:
        if g in cls_of:
            continue
        orb = set(mul(mul(inv(x), g), x) for x in G)
        for h in orb:
            cls_of[h] = len(classes)
        classes.append(orb)
    check(st, "9 conjugacy classes", len(classes) == 9)

    label = {}
    for i, orb in enumerate(classes):
        o = order(next(iter(orb)))
        if o == 5:
            label[i] = "5A" if u(1) in orb else "5B"
        elif o == 10:
            label[i] = "10A" if neg(u(1)) in orb else "10B"
        else:
            label[i] = {1: "1", 2: "-1", 4: "4", 3: "3", 6: "6"}[o]
    lab2cls = {label[i]: i for i in label}
    sizes = {label[i]: len(classes[i]) for i in label}
    check(st, "class sizes 1,1,30,20,20,12,12,12,12",
          sizes == {"1": 1, "-1": 1, "4": 30, "3": 20, "6": 20,
                    "5A": 12, "5B": 12, "10A": 12, "10B": 12})

    # unipotent class <-> quadratic residue symbol of the off-diagonal entry
    ok = True
    for b in range(1, 5):
        for b2 in range(1, 5):
            same = cls_of[u(b)] == cls_of[u(b2)]
            ok &= (same == (leg5(b * b2) == 1))
    check(st, "u_b ~ u_b' in SL2(F5) iff (bb'/5)=+1", ok)
    check(st, "u_1 in 5A, u_2 in 5B (convention)",
          label[cls_of[u(1)]] == "5A" and label[cls_of[u(2)]] == "5B")

    order_cols = ["1", "-1", "4", "3", "6", "5A", "5B", "10A", "10B"]
    T = {
        "1":   [1, 1, 1, 1, 1, 1, 1, 1, 1],
        "3":   [3, 3, -1, 0, 0, PHI, PHC, PHI, PHC],
        "3'":  [3, 3, -1, 0, 0, PHC, PHI, PHC, PHI],
        "4":   [4, 4, 0, 1, 1, -1, -1, -1, -1],
        "5":   [5, 5, 1, -1, -1, 0, 0, 0, 0],
        "2":   [2, -2, 0, -1, 1, -PHI, -PHC, PHI, PHC],
        "2'":  [2, -2, 0, -1, 1, -PHC, -PHI, PHC, PHI],
        "4'":  [4, -4, 0, 1, -1, -1, -1, 1, 1],
        "6":   [6, -6, 0, 0, 0, 1, 1, -1, -1],
    }
    X = {k: dict(zip(order_cols, [Q5.of(v) for v in vals])) for k, vals in T.items()}
    names = list(T)

    def ip(f, g):
        s = Q5(0)
        for c in order_cols:
            s = s + sizes[c] * (Q5.of(f[c]) * Q5.of(g[c]))
        return s / 120

    ok = all(ip(X[a], X[b]) == (1 if a == b else 0) for a in names for b in names)
    check(st, "character table of 2.A5 is orthonormal (9x9, exact)", ok)
    sq2 = {c: X["2"][c] * X["2"][c] for c in order_cols}
    ok = ip(sq2, X["3"]) == 1 and ip(sq2, X["3'"]) == 0 and ip(sq2, X["1"]) == 1
    check(st, "convention pin: chi_2 (x) chi_2 contains chi_3", ok)

    # Gelfand-Graev multiplicities by Frobenius reciprocity, orientation g(zeta)=+sqrt5:
    # sum_{b in QR} zeta^b = -PHC, sum_{b in NR} zeta^b = -PHI.
    def gg(chi, plus=True):
        sA, sB = (-PHC, -PHI) if plus else (-PHI, -PHC)
        return (X[chi]["1"] + X[chi]["5A"] * sA + X[chi]["5B"] * sB) / 5

    GGp = {n: gg(n, True) for n in names}
    GGm = {n: gg(n, False) for n in names}
    ok = all(v.rational() and v.a in (0, 1) for v in list(GGp.values()) + list(GGm.values()))
    check(st, "Gelfand-Graev characters are multiplicity free", ok)
    plus_set = sorted(n for n in names if GGp[n] == 1)
    minus_set = sorted(n for n in names if GGm[n] == 1)
    INFO["GG_plus"] = plus_set
    INFO["GG_minus"] = minus_set
    check(st, "Gamma_+ = 3 + 4 + 5 + 2' + 4' + 6 (degree 24)",
          plus_set == sorted(["3", "4", "5", "2'", "4'", "6"]))
    check(st, "Gamma_- = 3' + 4 + 5 + 2 + 4' + 6 (degree 24)",
          minus_set == sorted(["3'", "4", "5", "2", "4'", "6"]))

    # brute-force class function Gamma_+ - Gamma_- = Ind_U (psi_1 - psi_2)
    ok = True
    for c in order_cols:
        g = next(iter(classes[lab2cls[c]]))
        cnt = [0] * 5
        for x in G:
            h = mul(mul(inv(x), g), x)
            if h[0] == 1 and h[2] == 0 and h[3] == 1:
                cnt[h[1]] += 1
        ok &= (cnt[1] == cnt[4] and cnt[2] == cnt[3])
        val = SQ5 * (cnt[1] - cnt[2]) / 5
        want = (X["3"][c] - X["3'"][c]) - (X["2"][c] - X["2'"][c])
        ok &= (val == want)
    check(st, "Ind_U(psi_+ - psi_-) = (chi3 - chi3') - (chi2 - chi2') on all 9 classes", ok)
    check(st, "theta(u_b) = (b/5) sqrt5 on PSL2(F5)",
          all((X["3"][("5A" if leg5(b) == 1 else "5B")] - X["3'"][("5A" if leg5(b) == 1 else "5B")])
              == SQ5 * leg5(b) for b in range(1, 5)))

    # ---- A5 packets (basis 1, chi3, chi3', rho4, chi5)
    a5 = ["1", "3", "3'", "4", "5"]

    def cf(vec):
        cols = {"1": "1", "2": "4", "3": "3", "5A": "5A", "5B": "5B"}
        out = {}
        for k, c in cols.items():
            s = Q5(0)
            for n, m in zip(a5, vec):
                s = s + m * X[n][c]
            out[k] = s
        return out

    def restrict(f):
        r = {}
        r["A4"] = {"1": (f["1"] + 3 * f["2"] + 8 * f["3"]) / 12,
                   "w": (f["1"] + 3 * f["2"] - 4 * f["3"]) / 12,
                   "T": (3 * f["1"] - 3 * f["2"]) / 12}
        r["S3"] = {"1": (f["1"] + 3 * f["2"] + 2 * f["3"]) / 6,
                   "sgn": (f["1"] - 3 * f["2"] + 2 * f["3"]) / 6,
                   "E": (2 * f["1"] - 2 * f["3"]) / 6}
        r["D10"] = {"1": (f["1"] + 5 * f["2"] + 2 * f["5A"] + 2 * f["5B"]) / 10,
                    "sgn": (f["1"] - 5 * f["2"] + 2 * f["5A"] + 2 * f["5B"]) / 10,
                    "E1": (2 * f["1"] + 2 * f["5A"] * (-PHC) + 2 * f["5B"] * (-PHI)) / 10,
                    "E2": (2 * f["1"] + 2 * f["5A"] * (-PHI) + 2 * f["5B"] * (-PHC)) / 10}
        r["C5"] = {"1": (f["1"] + 2 * f["5A"] + 2 * f["5B"]) / 5,
                   "psi": (f["1"] + f["5A"] * (-PHC) + f["5B"] * (-PHI)) / 5,
                   "psi2": (f["1"] + f["5A"] * (-PHI) + f["5B"] * (-PHC)) / 5}
        r["C3"] = {"1": (f["1"] + 2 * f["3"]) / 3, "w": (f["1"] - f["3"]) / 3}
        r["C2"] = {"1": (f["1"] + f["2"]) / 2, "-": (f["1"] - f["2"]) / 2}
        return r

    def genuine(r):
        return all(v.rational() and v.a.denominator == 1 and v.a >= 0
                   for H in r.values() for v in H.values())

    A = (3, -1, 1, 0, 2)
    B = (3, 0, 2, 1, 0)
    rA, rB = restrict(cf(A)), restrict(cf(B))
    check(st, "packets A and B restrict genuinely to A4, S3, D10, C5, C3, C2",
          genuine(rA) and genuine(rB))

    def c5vec(r):
        return (int(r["C5"]["1"].a), int(r["C5"]["psi"].a), int(r["C5"]["psi2"].a),
                int(r["C5"]["psi2"].a), int(r["C5"]["psi"].a))

    check(st, "A and B share the complete C5 restriction (5,1,3,3,1)",
          c5vec(rA) == (5, 1, 3, 3, 1) and c5vec(rB) == (5, 1, 3, 3, 1))
    check(st, "x(A) = -1 and x(B) = 0", A[1] == -1 and B[1] == 0)
    for nm, v, r in (("A", A, rA), ("B", B, rB)):
        nQ, nR, nP = int(r["C5"]["psi"].a), int(r["C5"]["psi2"].a), int(r["D10"]["sgn"].a)
        INFO["packet_" + nm] = {"n(Gamma+)=nQ": nQ, "n(Gamma-)=nR": nR,
                                "n(Ind_B sgn)=x+y": nP, "whittaker_charge": nQ - nR,
                                "min(x,y)": min(v[1], v[2]),
                                "D10": {k: int(q.a) for k, q in r["D10"].items()}}
        check(st, "packet %s: n(Gamma+) - n(Gamma-) = x - y and n(Ind_B sgn) = x + y" % nm,
              nQ - nR == v[1] - v[2] and nP == v[1] + v[2])
        check(st, "packet %s: min(x,y)>=0 iff |nQ-nR| <= n(Ind_B sgn)" % nm,
              (min(v[1], v[2]) >= 0) == (abs(nQ - nR) <= nP))
    dAB = {k: int((rA["D10"][k] - rB["D10"][k]).a) for k in rA["D10"]}
    INFO["A_minus_B_on_D10"] = dAB
    check(st, "A - B restricted to D10 equals 2*(1 - sgn)",
          dAB == {"1": 2, "sgn": -2, "E1": 0, "E2": 0})

    # theta = chi3 - chi3' = Ind psi - Ind psi^2 ; Psi_2 = 1 + rho4 - chi3'
    th = restrict(cf((0, 1, -1, 0, 0)))
    check(st, "theta restricts to psi-type minus psi^2-type on C5 and to E1 - E2 on D10",
          th["C5"] == {"1": Q5(0), "psi": Q5(1), "psi2": Q5(-1)} and
          th["D10"] == {"1": Q5(0), "sgn": Q5(0), "E1": Q5(1), "E2": Q5(-1)})
    indpsi = tuple(int(restrict(cf(tuple(int(i == j) for j in range(5))))["C5"]["psi"].a)
                   for i in range(5))
    indpsi2 = tuple(int(restrict(cf(tuple(int(i == j) for j in range(5))))["C5"]["psi2"].a)
                    for i in range(5))
    check(st, "Ind_C5^A5 psi = 3+4+5 and Ind_C5^A5 psi^2 = 3'+4+5",
          indpsi == (0, 1, 0, 1, 1) and indpsi2 == (0, 0, 1, 1, 1))
    ps = restrict(cf((1, 0, -1, 1, 0)))
    check(st, "Psi_2 = 1 + rho4 - chi3' is 1+1 on C2, C3 and psi+psi^-1 on C5; 1 - sgn + E1 on D10",
          ps["C2"] == {"1": Q5(2), "-": Q5(0)} and ps["C3"] == {"1": Q5(2), "w": Q5(0)} and
          ps["C5"] == {"1": Q5(0), "psi": Q5(1), "psi2": Q5(0)} and
          ps["D10"] == {"1": Q5(1), "sgn": Q5(-1), "E1": Q5(1), "E2": Q5(0)})

    # ---- formal 2.A5 packet (2,0,1,-1,1 | 1,-1,0,1); the order of the doublet is a
    # convention the brief does not fix, so both orders are evaluated.
    base = dict(zip(a5, (2, 0, 1, -1, 1)))
    res = {}
    for tag, spin in (("spin=(2,2',4',6)", ("2", "2'", "4'", "6")),
                      ("spin=(2',2,4',6)", ("2'", "2", "4'", "6"))):
        n = dict(base)
        n.update(dict(zip(spin, (1, -1, 0, 1))))
        gp = sum(n[c] for c in plus_set)
        gm = sum(n[c] for c in minus_set)
        res[tag] = {"n(Gamma+)": gp, "n(Gamma-)": gm, "charge": gp - gm}
    INFO["packet_2A5"] = res
    check(st, "2.A5 packet: both Gelfand-Graev orders are >= 0 in either doublet order",
          all(v["n(Gamma+)"] >= 0 and v["n(Gamma-)"] >= 0 for v in res.values()))
    return X, sizes, order_cols, ip


# ------------------------------------------------------------ arithmetic helpers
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


def weier(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = Fr(c4 ** 3 - c6 ** 2, 1728)
    return c4, c6, disc


class Curve:
    """y^2 = x^3 + A x + B over F_p (p >= 5)."""

    def __init__(self, c4, c6, p):
        self.p = p
        c4, c6 = Fr(c4), Fr(c6)
        self.A = (-27 * c4.numerator * pow(c4.denominator, -1, p)) % p
        self.B = (-54 * c6.numerator * pow(c6.denominator, -1, p)) % p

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
        p = self.p
        h = (p - 1) // 2
        n = 1
        for x in range(p):
            r = self.rhs(x)
            if r == 0:
                n += 1
            elif pow(r, h, p) == 1:
                n += 2
        return n

    def points(self):
        """Deterministic stream of affine points (x ascending, both y)."""
        p = self.p
        for x in range(p):
            y = sqrt_mod(self.rhs(x), p)
            if y is None:
                continue
            yield (x, y)
            if y:
                yield (x, p - y)

    def g(self, T1, T2, X):
        """(line through T1,T2)/(vertical through T1+T2) at X, as (num, den)."""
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

    def miller5(self, P, X):
        """f_{5,P}(X) with div f = 5(P) - 5(O); returns (num, den)."""
        p = self.p
        P2 = self.add(P, P)
        P4 = self.add(P2, P2)
        n1, d1 = self.g(P, P, X)
        n2, d2 = self.g(P2, P2, X)
        n3, d3 = self.g(P4, P, X)
        num = pow(n1, 2, p) * n2 * n3 % p      # f_2 = g(P,P); f_4 = f_2^2 g(2P,2P); f_5 = f_4 g(4P,P)
        den = pow(d1, 2, p) * d2 * d3 % p
        return num, den

    def tate5(self, P, Q, skip=0):
        """Reduced Tate pairing tau_5(P, Q) in mu_5(F_p), p = 1 mod 5."""
        p = self.p
        seen = 0
        for S in self.points():
            QS = self.add(Q, S)
            if QS is None:
                continue
            n1, d1 = self.miller5(P, QS)
            n2, d2 = self.miller5(P, S)
            if 0 in (n1, d1, n2, d2):
                continue
            if seen < skip:
                seen += 1
                continue
            val = n1 * d2 % p * pow(d1 * n2 % p, -1, p) % p
            return pow(val, (p - 1) // 5, p)
        raise RuntimeError("no auxiliary point")


def v5(n):
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    return v


def sylow5(E, N):
    """Return ('cyclic', G) with G of order 5^v, or ('full', None) with a certificate
    of more than 4 points of exact order 5."""
    v = v5(N)
    m = N // 5 ** v
    ord5 = set()
    for R in E.points():
        Q = E.mul(m, R)
        if Q is None:
            continue
        j, T = 0, Q
        chain = []
        while T is not None:
            chain.append(T)
            T = E.mul(5, T)
            j += 1
        if j == v:
            return "cyclic", Q
        last = chain[-1]
        for k in range(1, 5):
            ord5.add(E.mul(k, last))
        if len(ord5) > 4:
            return "full", None
    raise RuntimeError("sylow undecided")


# cyclotomic integers Z[zeta_5], basis 1, z, z^2, z^3
def cyc_mul(x, y):
    r = [0] * 7
    for i in range(4):
        for j in range(4):
            r[i + j] += x[i] * y[j]
    for k in (6, 5, 4):          # z^4 = -1 - z - z^2 - z^3
        c = r[k]
        r[k] = 0
        for t in range(4):
            r[k - 4 + t] -= c
    return r[:4]


def cyc_pow(x, n):
    r = [1, 0, 0, 0]
    for _ in range(n):
        r = cyc_mul(r, x)
    return r


def in_lambda6(y):
    """y in (1 - zeta)^6 Z[zeta_5] ?  (5) = (lambda^4), so (lambda^6) = 5 (lambda^2)."""
    if any(c % 5 for c in y):
        return False
    w = [c // 5 for c in y]
    at1 = sum(w) % 5
    der1 = (w[1] + 2 * w[2] + 3 * w[3]) % 5
    return at1 == 0 and der1 == 0


def local_fifth_power(kap):
    """Is the lambda-unit kap a 5th power in Q_5(zeta_5)?  (w^5 mod lambda^6 depends on w mod lambda^2.)"""
    for a in range(1, 5):
        for b in range(5):
            w5 = cyc_pow([a + b, -b, 0, 0], 5)
            if in_lambda6([kap[i] - w5[i] for i in range(4)]):
                return True
    return False


# ------------------------------------------------------------ stage k11
def stage_k11(bound, record=True, curve=(0, -1, 1, 0, 0), varpi=(7, 1), cofactor=True, bad=(11,)):
    """Conductor-11 Kummer-Tate test.  varpi = (m, n) means (m + n*sqrt5)/2."""
    st = "k11"
    c4, c6, disc = weier(*curve)
    c4b, c6b, discb = weier(0, -1, 1, -10, -20)
    if record:
        check(st, "disc(11a3) = -11 and disc(11a1) = -11^5",
              weier(0, -1, 1, 0, 0)[2] == -11 and discb == -11 ** 5)

    # P1a: local prediction of k at the prime above 5 (E[5] splits over Q_5).
    sq5 = [-1, 0, -2, -2]            # Gauss sum z - z^2 - z^3 + z^4 = -1 - 2 z^2 - 2 z^3
    chk = cyc_mul(sq5, sq5)
    phi = [0, 0, -1, -1]             # (1+sqrt5)/2 = -(z^2+z^3)
    m, n = varpi
    # (m + n sqrt5)/2 with m = n mod 2: write as ((m-n)/2) + n*phi
    vp = [(m - n) // 2, 0, -n, -n]
    vpc = [(m + n) // 2, 0, n, n]    # conjugate (m+n)/2 - n*phi = (m+n)/2 + n(z^2+z^3)
    norm = cyc_mul(vp, vpc)
    kloc = []
    for k in range(5):
        kap = cyc_mul(cyc_mul(cyc_pow(phi, k), vp), cyc_pow(vpc, 4))
        if local_fifth_power(kap):
            kloc.append(k)
    if record:
        check(st, "Gauss sum squared is 5 in Z[zeta_5]", chk == [5, 0, 0, 0])
        check(st, "varpi * varpi' = 11 in Z[zeta_5]", norm == [11, 0, 0, 0])
        check(st, "phi^5 is (trivially) a local 5th power; phi itself is not",
              local_fifth_power(cyc_pow(phi, 5)) and not local_fifth_power(phi))
        check(st, "P1a: exactly one k in 0..4 makes phi^k*varpi/varpi' a 5th power at the prime above 5",
              len(kloc) == 1)
        INFO["P1a_k_local"] = kloc

    ps = [p for p in primes_upto(bound) if p > 5 and p not in bad]
    ok_eis = True
    rows = []
    stats = {"primes_1mod5": 0, "cyclic": 0, "full": 0, "11a1_full": 0}
    self_ok = True
    anti_ok = True
    charge_varpi = 0
    for p in ps:
        E = Curve(c4, c6, p)
        if p % 5 != 1 and p > 400:
            continue
        N = E.count()
        ap = p + 1 - N
        if record:
            Eb = Curve(c4b, c6b, p)
            ok_eis &= ((ap - 1 - p) % 5 == 0) and (Eb.count() == N)
        if p % 5 != 1:
            continue
        stats["primes_1mod5"] += 1
        if record:
            kind_b, _ = sylow5(Curve(c4b, c6b, p), N)
            stats["11a1_full"] += (kind_b == "full")
        if N % 5:
            rows.append((p, None, None))
            continue
        kind, Gp = sylow5(E, N)
        s = sqrt_mod(5, p)
        s = min(s, p - s)
        h = 2
        while pow(h, (p - 1) // 5, p) == 1:
            h += 1
        z = pow(h, (p - 1) // 5, p)
        gs = (z - z * z - pow(z, 3, p) + pow(z, 4, p)) % p
        self_ok &= gs in (s, p - s)
        zs = z if gs == s else z * z % p
        logz = {pow(zs, e, p): e for e in range(5)}
        if kind == "full":
            stats["full"] += 1
            epsE = 0
        else:
            stats["cyclic"] += 1
            v = v5(N)
            P1 = E.mul(5 ** (v - 1), Gp)
            t = E.tate5(P1, Gp)
            if record and p < 700:
                self_ok &= (t == E.tate5(P1, Gp, skip=3))
                self_ok &= (E.tate5(P1, E.add(Gp, Gp)) == t * t % p)
            self_ok &= (t != 1 and t in logz)
            epsE = leg5(logz.get(t, 0))
            if cofactor:
                epsE *= leg5((N // 5 ** v) % 5)
        i2 = pow(2, -1, p)
        ph = (1 + s) * i2 % p
        w = (m + n * s) * i2 % p
        wc = (m - n * s) * i2 % p
        base = w * pow(wc, -1, p) % p
        epsK = []
        for k in range(5):
            c = pow(base * pow(ph, k, p) % p, (p - 1) // 5, p)
            epsK.append(leg5(logz[c]))
        rows.append((p, epsE, epsK))
        if record:
            zc = zs * zs % p                     # oriented root for the conjugate prime (Gauss sum -s)
            logc = {pow(zc, e, p): e for e in range(5)}
            k4 = base * pow(ph, 4, p) % p
            k4c = wc * pow(w, -1, p) % p * pow((1 - s) * i2 % p, 4, p) % p
            anti_ok &= (leg5(logz[pow(k4, (p - 1) // 5, p)]) + leg5(logc[pow(k4c, (p - 1) // 5, p)]) == 0)
            charge_varpi += leg5(logz[pow(w, (p - 1) // 5, p)]) + leg5(logc[pow(wc, (p - 1) // 5, p)])
    if record:
        check(st, "a_p(11a) = 1 + p mod 5 and #11a1(F_p) = #11a3(F_p) for all tested good p", ok_eis)
        check(st, "11a1 (v_11(disc) = 5): full 5-torsion over F_p for every p = 1 mod 5",
              stats["11a1_full"] == stats["primes_1mod5"])
        check(st, "Tate pairing self-tests (independence of auxiliary point, bilinearity, nondegeneracy)",
              self_ok)
    mism = {}
    for k in range(5):
        for sg in (1, -1):
            mism[(k, sg)] = sum(1 for (_, e, ks) in rows if e is None or e != sg * ks[k])
    fits = sorted(h for h, c in mism.items() if c == 0)
    if record:
        INFO["k11_stats"] = stats
        INFO["k11_mismatches"] = {"k=%d,sign=%+d" % h: c for h, c in sorted(mism.items())}
        INFO["P1b_fit"] = ["k=%d,sign=%+d" % h for h in fits]
        INFO["k11_first_rows"] = [(p, e, ks) for (p, e, ks) in rows[:8]]
        check(st, "P1b: exactly one of the 10 hypotheses (k, sign) fits every p = 1 mod 5 below the bound",
              len(fits) == 1)
        check(st, "P1a = P1b: the Frobenius fit selects the k predicted locally at 5",
              len(fits) == 1 and len(kloc) == 1 and fits[0][0] == kloc[0])
        check(st, "coupling off: the Galois-stable class has orientation charge 0 at every p (two primes cancel)",
              anti_ok)
        INFO["orientation_charge_of_varpi_alone"] = {"sum_over_both_primes_above_p": charge_varpi,
                                                     "rational_primes": stats["primes_1mod5"]}
        nz = [e for (_, e, _) in rows if e]
        INFO["k11_sign_counts"] = {"+1": sum(1 for e in nz if e == 1),
                                   "-1": sum(1 for e in nz if e == -1),
                                   "0": stats["full"]}
    return fits, kloc, mism


def stage_x15(bound):
    """Replication on the X_1(5) family E_t: y^2 + (1-t)xy - ty = x^3 - t x^2,
    disc = t^5 (t^2 - 11 t - 1).  t = 1 is 11a3; t = 2 has conductor 38."""
    st = "x15"
    t = 2
    curve = (1 - t, -t, -t, 0, 0)
    disc = weier(*curve)[2]
    check(st, "E_2 has disc = 2^5 * (2^2 - 22 - 1) = -2^5 * 19", disc == -32 * 19)
    check(st, "t^2 - 11t - 1 has discriminant 125 (its prime factors split or ramify in Q(sqrt5))",
          11 * 11 + 4 == 125)
    fits, kloc, mism = stage_k11(bound, record=False, curve=curve, varpi=(9, 1), bad=(2, 19))
    INFO["x15_t2"] = {"k_local": kloc, "fit": ["k=%d,sign=%+d" % h for h in fits],
                      "mismatches": {"k=%d,sign=%+d" % h: c for h, c in sorted(mism.items())}}
    check(st, "P2: E_2 (conductor 38): exactly one (k, sign) fits, with Kummer generator phi^k * varpi_19/varpi_19'",
          len(fits) == 1)
    check(st, "P2: the fitted k is the one predicted locally at 5", len(fits) == 1 and len(kloc) == 1
          and fits[0][0] == kloc[0])
    # depth law on the family: primes p = +-2 mod 5 divide disc(E_t) only through t^5
    ok = True
    for tt in range(-60, 61):
        if tt == 0:
            continue
        f = tt * tt - 11 * tt - 1
        for q in (2, 3, 7, 13, 17, 23, 37, 43, 47):
            ok &= (f % q != 0)
    check(st, "depth law: no prime p = +-2 mod 5 (p < 50) divides t^2 - 11t - 1 for |t| <= 60", ok)
    return fits


def tate_sign(c4, c6, p):
    """Orientation sign of Frobenius at the prime of Q(sqrt5) above p = 1 mod 5 singled out by
    s = min(sqrt5 mod p): ((N/5^v)/5) * (log tau(5^(v-1) G, G)/5), or 0 if E[5] is rational.
    Returns (sign, s, logz) with logz the discrete log table of the oriented 5th root of unity."""
    E = Curve(c4, c6, p)
    N = E.count()
    s = sqrt_mod(5, p)
    s = min(s, p - s)
    h = 2
    while pow(h, (p - 1) // 5, p) == 1:
        h += 1
    z = pow(h, (p - 1) // 5, p)
    gs = (z - z * z - pow(z, 3, p) + pow(z, 4, p)) % p
    zs = z if gs == s else z * z % p
    logz = {pow(zs, e, p): e for e in range(5)}
    if N % 5:
        return None, s, logz
    kind, Gp = sylow5(E, N)
    if kind == "full":
        return 0, s, logz
    v = v5(N)
    t = E.tate5(E.mul(5 ** (v - 1), Gp), Gp)
    return leg5((N // 5 ** v) % 5) * leg5(logz[t]), s, logz


def stage_klein(bound):
    """Zero-parameter law on X_1(5): kappa(t) = (t - phi^5)/(t + phi^-5), phi^5 = (11 + 5 sqrt5)/2."""
    st = "klein"
    check(st, "phi^5 = (11 + 5 sqrt5)/2 and t^2 - 11t - 1 = (t - phi^5)(t + phi^-5)",
          PHI * PHI * PHI * PHI * PHI == Q5(Fr(11, 2), Fr(5, 2)) and
          (Q5(Fr(11, 2), Fr(5, 2)) * Q5(Fr(11, 2), Fr(-5, 2))) == -1)
    ts = [Fr(1), Fr(2), Fr(3), Fr(4), Fr(-1), Fr(-2), Fr(-3), Fr(7), Fr(11), Fr(1, 2), Fr(3, 2), Fr(-5, 3)]
    ps = [p for p in primes_upto(bound) if p % 5 == 1]
    out = {}
    all_ok = True
    for t in ts:
        c4, c6, disc = weier(1 - t, -t, -t, 0, 0)
        ok_disc = (disc == t ** 5 * (t * t - 11 * t - 1))
        nz = z0 = bad = used = 0
        for p in ps:
            f = t * t - 11 * t - 1
            if any(x % p == 0 for x in (t.numerator, t.denominator, f.numerator)):
                continue
            eps, s, logz = tate_sign(c4, c6, p)
            tp = t.numerator * pow(t.denominator, -1, p) % p
            a5 = (11 + 5 * s) * pow(2, -1, p) % p             # phi^5 at this prime
            kap = (tp - a5) * pow((tp + pow(a5, -1, p)) % p, -1, p) % p
            ek = leg5(logz[pow(kap, (p - 1) // 5, p)])
            used += 1
            if eps is None or eps != ek:
                bad += 1
            elif eps == 0:
                z0 += 1
            else:
                nz += 1
        out[str(t)] = {"primes": used, "nonzero_signs": nz, "zero_signs": z0, "mismatches": bad,
                       "disc_ok": ok_disc}
        all_ok &= (bad == 0 and ok_disc and used > 0)
    INFO["klein_family"] = out
    check(st, "P3 (no fitted parameter): Tate-pairing sign = ((ind kappa(t))/5) for 12 values of t, all p = 1 mod 5",
          all_ok)
    check(st, "t = 11 (11a1, disc -11^5): kappa = -phi^-10 is a 5th power, every sign is 0",
          out["11"]["nonzero_signs"] == 0 and out["11"]["mismatches"] == 0)
    # trace-one unit: x = (t + phi^-5)/(5 sqrt5), x + sigma(x) = 1, kappa = -sigma(x)/x
    ok = True
    for t in ts:
        u = Q5(t) - Q5(Fr(11, 2), Fr(5, 2))                   # t - phi^5
        uc = Q5(t) - Q5(Fr(11, 2), Fr(-5, 2))                  # t + phi^-5 (its conjugate)
        ok &= (uc - u == Q5(0, 5))                             # = 5 sqrt5
        ok &= (u * uc == Q5(t * t - 11 * t - 1))
    check(st, "unit equation: (t + phi^-5) - (t - phi^5) = 5 sqrt5 and the product is t^2 - 11t - 1", ok)
    return out


# ------------------------------------------------------------ stage frey
def smooth(n, T):
    for q in T:
        while n % q == 0:
            n //= q
    return n == 1


def val(q, x):
    x = Fr(x)
    n, d, v = x.numerator, x.denominator, 0
    while n % q == 0:
        n //= q
        v += 1
    while d % q == 0:
        d //= q
        v -= 1
    return v


def unit_sums(T, limit):
    sm = sorted(set(n for n in _smooth_list(T, limit)))
    S = set(sm)
    out = []
    for c in sm:
        for a in sm:
            if 2 * a > c:
                break
            b = c - a
            if b in S and math.gcd(a, b) == 1:
                out.append((a, b, c))
    return out


def _smooth_list(T, limit):
    xs = [1]
    for q in T:
        ys = []
        for x in xs:
            while x <= limit:
                ys.append(x)
                x *= q
        xs = ys
    return xs


def stage_frey():
    st = "frey"
    sols23 = unit_sums((2, 3), 10 ** 9)
    sols = unit_sums((2, 3, 5), 10 ** 9)
    check(st, "T={2,3}: 4 primitive positive solutions of a+b=c below 1e9", len(sols23) == 4)
    check(st, "T={2,3,5}: 17 primitive positive solutions of a+b=c below 1e9, largest 3+125=128",
          len(sols) == 17 and max(sols, key=lambda t: t[2]) == (3, 125, 128))
    sm = sorted(_smooth_list((2, 3), 10 ** 6))
    S = set(sm)
    t31, t22 = set(), set()
    for ia, a in enumerate(sm):
        for ib in range(ia, len(sm)):
            b = sm[ib]
            if a + 2 * b > 10 ** 6:
                break
            for c in sm[ib:]:
                d = a + b + c
                if d > 10 ** 6:
                    break
                if d in S and math.gcd(math.gcd(a, b), c) == 1:
                    t31.add((a, b, c, d))
            for c in sm[ia + 1:]:
                d = a + b - c
                if d < c:
                    break
                if d in S and math.gcd(math.gcd(a, b), math.gcd(c, d)) == 1:
                    t22.add((a, b, c, d))
    INFO["four_term_23"] = {"3+1": len(t31), "2+2": len(t22),
                            "max_height": max(max(t) for t in t31 | t22)}
    check(st, "fact-sheet calibration: T={2,3} four-term sums below 1e6: 34 (3+1) + 28 (2+2) = 62, max height 729",
          len(t31) == 34 and len(t22) == 28 and max(max(t) for t in t31 | t22) == 729)
    table = []
    ok = True
    for (a, b, c) in sols:
        j = Fr(2 ** 8 * (a * a + a * b + b * b) ** 3, (a * b * c) ** 2)
        row = {"abc": (a, b, c)}
        charge = 0
        for q in (2, 3):
            vj = val(q, j)
            o = leg5(-vj) if vj < 0 else 0
            row["v%d(j)" % q] = vj
            row["o%d" % q] = o
            charge += o
            if q == 3:
                ok &= (vj >= 0 or vj == -2 * val(3, a * b * c))
        row["charge"] = charge
        rad = 1
        for q in (2, 3, 5):
            if (a * b * c) % q == 0:
                rad *= q
        row["quality"] = round(math.log(c) / math.log(rad), 4) if rad > 1 else None
        table.append(row)
    check(st, "odd depth: v_3(j) = -2 v_3(abc) whenever 3 | abc", ok)
    INFO["frey_table"] = table
    INFO["frey_charge_hist"] = {str(k): sum(1 for r in table if r["charge"] == k)
                                for k in sorted(set(r["charge"] for r in table))}
    r128 = [r for r in table if r["abc"] == (3, 125, 128)][0]
    check(st, "3+125=128: v_2(j) = -6, v_3(j) = -2, signs (+1, -1), charge 0",
          (r128["v2(j)"], r128["v3(j)"], r128["o2"], r128["o3"], r128["charge"]) == (-6, -2, 1, -1, 0))
    # F_p(t): Legendre curve at lambda = t^(p^k): v_t(j) = -2 p^k
    ff = {}
    for p in (3, 7, 11, 13):
        ff[str(p)] = [leg5(2 * p ** k) for k in range(6)]
    INFO["Fp_t_orientation_l5"] = ff
    check(st, "F_3(t), l=5: sign of the height-3^k point alternates with k; F_11(t): constant",
          ff["3"] == [-1, 1, -1, 1, -1, 1] and len(set(ff["11"])) == 1)
    return sols


# ------------------------------------------------------------ stage hil
def hilbert(a, b, p):
    """Hilbert symbol (a,b)_p for nonzero integers; p = 0 means the real place."""
    if p == 0:
        return -1 if (a < 0 and b < 0) else 1

    def split(x):
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v, x

    al, u = split(a)
    be, w = split(b)
    if p == 2:
        e = ((u - 1) // 2) * ((w - 1) // 2) + al * ((w * w - 1) // 8) + be * ((u * u - 1) // 8)
        return -1 if e % 2 else 1

    def lg(x):
        return 1 if pow(x % p, (p - 1) // 2, p) == 1 else -1

    r = 1
    if (al * be * ((p - 1) // 2)) % 2:
        r = -r
    if be % 2:
        r *= lg(u)
    if al % 2:
        r *= lg(w)
    return r


def stage_hil(sols, flip=None):
    st = "hil"
    gens = (-1, 2, 3, 5)
    places = (0, 2, 3, 5)
    ok = True
    tab = {}
    for a in gens:
        for b in gens:
            vals = [hilbert(a, b, v) for v in places]
            if flip == (a, b):
                vals[1] = -vals[1]
            tab["(%d,%d)" % (a, b)] = vals
            pr = 1
            for x in vals:
                pr *= x
            ok &= (pr == 1)
    if flip is not None:
        return ok
    check(st, "Hilbert reciprocity on all 16 generator pairs of {-1,2,3,5} over the places oo,2,3,5", ok)
    INFO["hilbert_table_places_oo_2_3_5"] = tab
    # cross-term purity at 5 (depth generator 5, tame-phase generator 2)
    gram5 = [[hilbert(5, 5, 5), hilbert(5, 2, 5)], [hilbert(2, 5, 5), hilbert(2, 2, 5)]]
    gram3 = [[hilbert(3, 3, 3), hilbert(3, 2, 3)], [hilbert(2, 3, 3), hilbert(2, 2, 3)]]
    INFO["gram_at_5_(depth,phase)"] = gram5
    INFO["gram_at_3_(depth,phase)"] = gram3
    check(st, "at p=5 the symbol on (depth, tame phase) is purely off-diagonal",
          gram5 == [[1, -1], [-1, 1]])
    check(st, "at p=3 the depth self-term (3,3)_3 = (-1/3) = -1 appears", gram3 == [[-1, -1], [-1, 1]])
    # Steinberg relation on every unit sum: (a/c, b/c)_v = 1 at every place
    ok = True
    for (a, b, c) in sols:
        for v in places:
            ok &= (hilbert(a * c, b * c, v) == 1)
    check(st, "Steinberg: (a/c, b/c)_v = +1 at oo,2,3,5 for all 17 unit sums", ok)
    # number of sign-carrying places is even for 200 pseudo-random unit pairs
    ok = True
    seed = 12345
    for _ in range(200):
        xs = []
        for _i in range(2):
            x = 1
            for q in (2, 3, 5):
                seed = (seed * 1103515245 + 12345) % (1 << 31)
                x *= q ** ((seed >> 16) % 4)
            seed = (seed * 1103515245 + 12345) % (1 << 31)
            if (seed >> 16) & 1:
                x = -x
            xs.append(x)
        neg = sum(1 for v in places if hilbert(xs[0], xs[1], v) == -1)
        ok &= (neg % 2 == 0)
    check(st, "even number of places with symbol -1 for 200 pseudo-random {2,3,5}-unit pairs", ok)
    # tame symbol on F_p(t): f = t^n, g monic squarefree with g(0) != 0, n = p^k
    p = 5
    g_roots = (1, 2)                       # g = (t-1)(t-2) over F_5
    g0 = (g_roots[0] * g_roots[1]) % p
    d = len(g_roots)
    syms = []
    ok = True
    for k in range(5):
        n = p ** k
        at0 = pow(g0, -n, p)
        atg = 1
        for r in g_roots:
            atg = atg * pow(r, n, p) % p
        atinf = (-1) ** (n * d) % p
        ok &= (at0 * atg * atinf % p == 1)
        syms.append(at0)
    INFO["tame_symbol_at_0_of_(t^(5^k),(t-1)(t-2))"] = syms
    check(st, "Weil reciprocity for (t^(5^k), (t-1)(t-2)) over F_5(t), k = 0..4", ok)
    check(st, "barrier reproduced: the tame symbol at t=0 is the same for every k (height 5^k invisible)",
          len(set(syms)) == 1)
    return True


# ------------------------------------------------------------ stage fq
def stage_fq(sols, mutate=False):
    st = "fq"
    ok = True
    n = 0
    for (a, b, c) in sols:
        for p in (7, 11, 13, 17, 19, 23, 29, 31):
            if (a * b * c) % p == 0:
                continue
            m = p * p
            ci = pow(c, -1, m)
            u, v = a * ci % m, b * ci % m

            def q(x):
                return ((pow(x, p - 1, m) - 1) // p) % p

            l1 = sum(pow(u, i, p) * pow(i, -1, p) for i in range(1, p)) % p
            lhs = (u * q(u) + v * q(v)) % p
            if mutate:
                lhs = (u * q(u) - v * q(v)) % p
            ok &= (lhs == (-l1) % p)
            n += 1
    if mutate:
        return ok
    check(st, "Wronskian identity u q_p(u) + v q_p(v) = -L1(u) mod p on %d (solution, prime) pairs" % n, ok)
    INFO["fq_pairs"] = n
    q11 = {str(x): ((pow(x, 10, 121) - 1) // 11) % 11 for x in (2, 3, 5)}
    INFO["q_11"] = q11
    check(st, "q_11(3) = 0 (3^10 = 1 mod 121) while q_11(2) = 5", q11["3"] == 0 and q11["2"] == 5)
    # depth of 3^(11^a) at 11: v_11(x^10 - 1) = 2 + a ; zero mod 11^2 but image visible mod 11^(k)
    depths = []
    for a in range(4):
        x = pow(3, 11 ** a, 11 ** 8)
        y = (pow(x, 10, 11 ** 8) - 1) % 11 ** 8
        d = 0
        while y % 11 == 0:
            y //= 11
            d += 1
        depths.append(d)
    INFO["depth_11_of_3^(11^a)"] = depths
    check(st, "11-adic depth of 3^(11^a) is 2 + a for a = 0..3", depths == [2, 3, 4, 5])
    # p^a kills level 1 but not level k: image size of x -> p^a x mod p^k is p^((k-a)_+)
    ok = True
    for p in (3, 5):
        for a in range(1, 4):
            for k in range(1, 6):
                img = len(set((p ** a * x) % p ** k for x in range(p ** k)))
                ok &= (img == p ** max(k - a, 0))
    check(st, "image of multiplication by p^a mod p^k has size p^((k-a)_+)", ok)
    # with q_11(3)=0 the 2-exponent is read off from the residue: {2,3}-unit sums at p=11
    ok = True
    cnt = 0
    for (a, b, c) in sols:
        if not smooth(a * b * c, (2, 3)):
            continue
        m = 121
        ci = pow(c, -1, m)
        u, v = a * ci % m, b * ci % m
        e2u = val(2, Fr(a, c))
        e2v = val(2, Fr(b, c))
        l1 = sum(pow(u, i, 11) * pow(i, -1, 11) for i in range(1, 11)) % 11
        ok &= (((e2u * u + e2v * v) * 5 + l1) % 11 == 0)
        cnt += 1
    check(st, "P5: at p=11 the 2-adic exponents of a {2,3}-unit sum satisfy (e2(u)u+e2(v)v) q_11(2) = -L1(u) (%d sums)" % cnt,
          ok and cnt == 4)
    return True


# ------------------------------------------------------------ mutations
def stage_mut(bound):
    st = "mut"
    res = {}
    fits, _, _ = stage_k11(min(bound, 700), record=False, curve=(0, -1, 1, -10, -20))
    res["M1 wrong curve in the isogeny class (11a1 for 11a3)"] = (len(fits) == 0)
    fits, _, _ = stage_k11(min(bound, 700), record=False, varpi=(9, 1))
    res["M2 wrong Kummer generator (norm-19 element for the norm-11 one)"] = (len(fits) == 0)
    res["M3 one flipped Hilbert symbol breaks reciprocity"] = (stage_hil([], flip=(3, 5)) is False)
    sols = unit_sums((2, 3, 5), 10 ** 9)
    res["M4 sign error in the Wronskian identity"] = (stage_fq(sols, mutate=True) is False)
    fits, _, _ = stage_k11(min(bound, 700), record=False, cofactor=False)
    res["M5 dropping the cofactor symbol ((N_p/5^v)/5) from the Tate-pairing sign"] = (len(fits) == 0)
    for k, v in res.items():
        check(st, k + " -> detected", v)
    INFO["mutations"] = {"detected": sum(res.values()), "total": len(res)}


def main():
    bound = 20000
    if "--bound" in sys.argv:
        bound = int(sys.argv[sys.argv.index("--bound") + 1])
    stage_w2()
    stage_k11(bound)
    stage_x15(min(bound, 6000))
    stage_klein(min(bound, 3000))
    sols = stage_frey()
    stage_hil(sols)
    stage_fq(sols)
    stage_mut(bound)
    npass = sum(1 for c in CHECKS if c[2])
    INFO["bound"] = bound
    INFO["checks"] = {"passed": npass, "total": len(CHECKS)}
    if "--json" in sys.argv:
        print(json.dumps(INFO, indent=1, sort_keys=True, default=str))
    else:
        for stg, name, ok in CHECKS:
            print("[%s] %-5s %s" % ("PASS" if ok else "FAIL", stg, name))
        for k in ("GG_plus", "GG_minus", "packet_A", "packet_B", "A_minus_B_on_D10", "packet_2A5",
                  "P1a_k_local", "P1b_fit", "k11_stats", "k11_sign_counts", "k11_mismatches",
                  "orientation_charge_of_varpi_alone", "x15_t2", "klein_family", "four_term_23",
                  "frey_charge_hist", "Fp_t_orientation_l5", "q_11", "depth_11_of_3^(11^a)",
                  "mutations"):
            print("%s = %s" % (k, INFO.get(k)))
    print("RESULT %d/%d checks passed (bound %d)" % (npass, len(CHECKS), bound))
    return 0 if npass == len(CHECKS) else 1


if __name__ == "__main__":
    sys.exit(main())
