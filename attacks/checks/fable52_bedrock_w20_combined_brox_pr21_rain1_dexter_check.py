#!/usr/bin/env python3
"""Wave 20 combined external synthesis and construction seat: standalone verifier.

Independent replays (no external code is imported or executed unless --ext is given):
  A  Brox PR #21: IR14 p-map and half-density, FP04 power model, IR15-IR18 arithmetic,
     IR30/IR31 Hodge size from PARI periods and its closed form on the crucible,
     Bernoulli residues behind IR28/IR29, the iteration of SC2.2 and the
     normalization losses of SC3, and the Gaussian lifts of IR38 (exact model,
     published sizes by an independent method, own instances at other shapes)
  B  rain-1 PR #3: four-point jet lattice, collision block, Gaussian recurrence
  C  rnml fork: CM / Li coefficients at D = 167 and 239 (PARI/GP)
  D  cghart: static check of the pure Zilber-Pink orbit lemma (needs --ext)
  E  four-way construction on the split crucible B = r^8, (16, p^7, p^7 + 16),
     depth three, base change (wild and supersingular controls), S1b, census
  F  the depth dictionary: covariance on the ray, jet-transfer rows, the 7/8 window,
     the unit-root slope at the CM mark, at the nodes, its distance from the slopes
     of the colliding two-torsion points, and its expansion at the three cusps

Requirements: Python 3.9+ standard library and PARI/GP (`gp`) on PATH.
With --ext the supplied scripts run under the same interpreter; one of them needs mpmath.
Usage:  python3 -B <this file> [--quick] [--selftest] [--ext DIR] [--root DIR]
  --ext DIR   directory holding the pinned external worktrees (see EXT_TREES)
  --root DIR  Serious Integers checkout (statement hashes and the Wave 8 consumer)
Exit code 0: every check and every negative control behaved as recorded.
Exit code 1: a check failed.  Exit code 2: PARI/GP is missing.
"""
import argparse
import hashlib
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from math import comb, gcd, log

RESULTS = []
T0 = time.time()


def rec(stage, name, ok, detail=""):
    RESULTS.append((stage, name, bool(ok)))
    print("[%s] %-4s %s%s" % (stage, "PASS" if ok else "FAIL", name, (" :: " + str(detail)) if detail != "" else ""))
    sys.stdout.flush()


def neg(stage, name, failed_as_expected, detail=""):
    """A negative control passes when the mutated claim is rejected."""
    rec(stage, "negative control: " + name, failed_as_expected, detail)


def val(n, p):
    n = abs(int(n))
    if n == 0:
        return 10 ** 9
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def gf(s):
    """parse a PARI real such as '3.3454 E-57'."""
    return float(s.replace(" E", "e").replace(" ", ""))


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def run_gp(script, timeout=7200, stack="6000000000"):
    exe = shutil.which("gp")
    if exe is None:
        return None
    d = tempfile.mkdtemp(prefix="w20comb_")
    path = os.path.join(d, "stage.gp")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(script + "\nquit\n")
    out = subprocess.run([exe, "-q", "--default", "colors=no", "--default", "parisizemax=" + stack, path],
                         stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=timeout)
    lines = [ln.strip() for ln in out.stdout.splitlines() if "|" in ln]
    bad = [ln for ln in (out.stdout + out.stderr).splitlines() if "***" in ln and "Warning" not in ln]
    return lines, bad


# ---------------------------------------------------------------------------
# A1. Brox IR14: the p-th power of D = 2y d/dx + F'(x) d/dy + (x - m) d/dz
# ---------------------------------------------------------------------------
def pmul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return trim(out)


def padd(a, b, p):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)])


def pder(a, p):
    return trim([(i * a[i]) % p for i in range(1, len(a))])


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def ppow(a, e, p):
    r = [1]
    for _ in range(e):
        r = pmul(r, a, p)
    return r


def dstep(pair, Fp, dF, p):
    """D on a(x) + b(x) y with y^2 = F: (a, b) -> (2 F b' + F' b, 2 a')."""
    a, b = pair
    na = padd(pmul([2 % p], pmul(Fp, pder(list(b), p), p), p), pmul(dF, list(b), p), p)
    nb = pmul([2 % p], pder(list(a), p), p)
    return (na, nb)


def stage_ir14(quick):
    st = "A1-IR14"
    curves = {"x^3-x": [0, -1, 0, 1], "x^3+1": [1, 0, 0, 1], "x^3-x+1": [1, -1, 0, 1], "x^3+x+2": [2, 1, 0, 1]}
    pmax = 43 if quick else 73
    shape = cart = 0
    tot = 0
    hasse = {}
    for name, Fz in curves.items():
        for p in primes_upto(pmax):
            if p < 5:
                continue
            Fp = trim([c % p for c in Fz])
            dF = pder(list(Fp), p)
            pw = ppow(Fp, (p - 1) // 2, p)
            c1 = pw[p - 1] if len(pw) > p - 1 else 0
            c2 = pw[p - 2] if len(pw) > p - 2 else 0
            hasse[(name, p)] = (c1, c2)
            x = ([0, 1], [])
            y = ([], [1])
            fx = (list(Fp), [])
            for _ in range(p - 1):
                x = dstep(x, Fp, dF, p)
            dy = dstep(y, Fp, dF, p)          # D y = F'
            dpy = dy
            for _ in range(p - 1):
                dpy = dstep(dpy, Fp, dF, p)   # D^p y
            dpx = dstep(x, Fp, dF, p)         # D^p x = D(D^{p-1} x)
            tot += 1
            A = c1 % p
            ok_shape = (dpx == ([], trim([(2 * A) % p])) and dpy == (trim([(A * t) % p for t in dF]), [])
                        and x[1] == [] and len(x[0]) <= 2)
            shape += ok_shape
            a1 = x[0][1] if len(x[0]) > 1 else 0
            a0 = x[0][0] if len(x[0]) > 0 else 0
            cart += (a1 == A and a0 == (-c2) % p)
    rec(st, "D^p = A_p D + B_p d/dz with D^p x = 2 A_p y, D^p y = A_p F' (direct iteration)", shape == tot, "%d/%d" % (shape, tot))
    rec(st, "A_p = [x^(p-1)] F^((p-1)/2) and D^(p-1) x = A_p x - [x^(p-2)] F^((p-1)/2)", cart == tot, "%d/%d" % (cart, tot))
    # defect sets: B_p(m) = [x^(p-2)] - m [x^(p-1)] up to sign
    ok1 = all((hasse[("x^3-x", p)][1] != 0) == (p % 4 == 3) for p in primes_upto(pmax) if p >= 5)
    ok2 = all((hasse[("x^3+1", p)][1] != 0) == (p % 3 == 2) for p in primes_upto(pmax) if p >= 5)
    ok3 = all(((hasse[("x^3-x", p)][1] - hasse[("x^3-x", p)][0]) % p) != 0 for p in primes_upto(pmax) if p >= 5)
    rec(st, "defect primes: (x^3-x, m=0) = {p = 3 mod 4}; (x^3+1, m=0) = {p = 2 mod 3}", ok1 and ok2)
    rec(st, "(x^3-x, m=1): every prime 5 <= p <= %d is a defect prime" % pmax, ok3)
    # sharp half density on the CM eigenline
    X = 10 ** 5 if quick else 10 ** 6
    ps = primes_upto(X)
    cuts = [10 ** k for k in range(3, int(round(math.log10(X))) + 1)]
    S = {}
    acc = 0.0
    it = iter(cuts)
    nxt = next(it)
    for p in ps + [X + 1]:
        while nxt is not None and p > nxt:
            S[nxt] = acc
            nxt = next(it, None)
        if p <= X and p % 4 == 3:
            acc += log(p) / (p - 1)
    dev = [S[c] - 0.5 * log(c) for c in cuts]
    rec(st, "S(1,X) - (1/2) log X stays bounded on the CM eigenline", max(dev) - min(dev) < 0.05, ["%.4f" % d for d in dev])
    win = [S[cuts[-1]] - S[u] - 0.5 * log(cuts[-1] / u) for u in cuts[:-1]]
    rec(st, "window S(U,X) >= (1/2) log(X/U) - 0.05 for sqrt X <= U", all(w > -0.05 for w in win), ["%.4f" % w for w in win])
    drift = (S[cuts[-1]] - 0.55 * log(cuts[-1])) - (S[cuts[0]] - 0.55 * log(cuts[0]))
    neg(st, "exponent 0.55 instead of 1/2 on the CM eigenline", drift < -0.15, "drift %.3f" % drift)
    # non-CM control through PARI
    g = run_gp(r"""
{my(F=x^3-x+1,M=[0,1,1/2],PM=%d); for(i=1,#M, my(n=0,nd=0,S=0.); forprime(p=5,PM, if(p==23,next);
 my(P=Mod(F,p)^((p-1)/2),c1=polcoef(lift(P),p-1),c2=polcoef(lift(P),p-2)); n++;
 if(Mod(c2,p)-Mod(M[i],p)*c1!=0, nd++; S+=log(p)/(p-1))); print("IRN|",M[i],"|",n,"|",nd,"|",S,"|",log(PM)))}
""" % (1500 if quick else 4000))
    if g is None:
        return False
    lines, bad = g
    okn = not bad and len(lines) == 3
    det = []
    for ln in lines:
        f = ln.split("|")
        n, nd, Sx, lx = int(f[2]), int(f[3]), gf(f[4]), gf(f[5])
        okn = okn and nd >= n - 6 and Sx > 0.8 * lx - 1.2
        det.append("m=%s defect %d/%d S=%.3f logX=%.3f" % (f[1], nd, n, Sx, lx))
    rec(st, "non-CM control x^3-x+1: all but a few primes are defect primes", okn, det)
    return True


# ---------------------------------------------------------------------------
# A2. Brox FP04 (FP14-FP19): power model, cyclotomic splitting ideals
# ---------------------------------------------------------------------------
_PHI = {}


def phi_h(n, u, w):
    key = (n, u, w)
    if key not in _PHI:
        x = u ** n - w ** n
        for d in range(1, n):
            if n % d == 0:
                x //= phi_h(d, u, w)
        _PHI[key] = x
    return _PHI[key]


def stage_fp04(quick):
    st = "A2-FP04"
    M = 16 if quick else 24
    pairs = [(u, v) for u in range(2, 16 if quick else 26) for v in range(1, u) if gcd(u, v) == 1]
    small = primes_upto(200000)
    eq = vf = bc = ex = 0
    nv = nbc = 0
    mut_floor = mut_e = 0
    for (u, v) in pairs:
        w = -v
        cs = [abs(u ** n - w ** n) for n in range(1, M + 1)]
        L = 1
        for c in cs:
            L = L * c // gcd(L, c)
        P = 1
        for d in range(1, M + 1):
            P *= abs(phi_h(d, u, w))
        eq += (L == P)
        rem = L
        for p in small:
            if rem == 1:
                break
            if rem % p:
                continue
            k = val(rem, p)
            rem //= p ** k
            if p == 2:
                continue
            f = next(n for n in range(1, M + 1) if cs[n - 1] % p == 0)
            e = val(cs[f - 1], p)
            fl = 0
            while f * p ** (fl + 1) <= M:
                fl += 1
            nv += 1
            vf += (k == e + fl)
            mut_floor += (k != e + fl + (1 if f * p ** (fl + 1) <= 2 * M else 0))
            mut_e += (k != e + 1 + fl)
        for p in primes_upto(M):
            nbc += 1
            bc += (gcd(cs[0], cs[p - 1] // cs[0]) == gcd(cs[0], p))
    rec(st, "L_M = lcm_{n<=M}|c_n| equals prod_{d<=M}|Phi_d(u,-v)| (M=%d)" % M, eq == len(pairs), "%d/%d pairs" % (eq, len(pairs)))
    rec(st, "v_p(L_M) = e_p + floor(log_p(M/f_p)) at odd p", vf == nv, "%d/%d" % (vf, nv))
    rec(st, "base contacts gcd(c_1, c_p/c_1) = gcd(c_1, p)", bc == nbc, "%d/%d" % (bc, nbc))
    # FP18 with complete factorisations: M = 12, u <= 12, every |Phi_d| < 9e10 is split by trial division
    M2 = 12
    tp = primes_upto(300000)
    psi = sum(int(log(M2) / log(p) + 1e-12) * log(p) for p in primes_upto(M2))
    npair = 0
    complete = True
    worst = 0.0
    for (u, v) in [(u, v) for u in range(2, 13) for v in range(1, u) if gcd(u, v) == 1]:
        w = -v
        cs = [abs(u ** n - w ** n) for n in range(1, M2 + 1)]
        fac = {}
        for d in range(1, M2 + 1):
            x = abs(phi_h(d, u, w))
            for p in tp:
                if p * p > x:
                    break
                while x % p == 0:
                    fac[p] = fac.get(p, 0) + 1
                    x //= p
            if x > 1:
                complete = complete and x < 9 * 10 ** 10
                fac[x] = fac.get(x, 0) + 1
        total = sum((k - 1) * log(p) for p, k in fac.items())
        wief = 0.0
        frob = (fac.get(2, 1) - 1) * log(2)
        for p, k in fac.items():
            if p == 2:
                continue
            f = next(n for n in range(1, M2 + 1) if cs[n - 1] % p == 0)
            wief += (val(cs[f - 1], p) - 1) * log(p)
            fl = 0
            while f * p ** (fl + 1) <= M2:
                fl += 1
            frob += fl * log(p)
        npair += 1
        err = total - wief
        worst = max(worst, err - (psi + (fac.get(2, 1) - 1) * log(2)))
        ex += (abs(err - frob) < 1e-9 and -1e-9 <= err <= psi + (fac.get(2, 1) - 1) * log(2) + 1e-9)
    rec(st, "FP18: log L_M - log rad L_M = Wieferich excess + Frobenius levels, the latter within [0, psi(M) + dyadic part] (M=12, complete factorisations)",
        complete and ex == npair, "%d/%d pairs" % (ex, npair))
    neg(st, "valuation formula with e_p + 1", mut_e > 0, "%d violations" % mut_e)
    neg(st, "valuation formula with one more Frobenius level", mut_floor > 0, "%d violations" % mut_floor)
    Mg = 60 if quick else 120
    ratios = []
    for (u, v) in [(5, 3), (7, 2), (10, 3)]:
        s = sum(log(abs(phi_h(d, u, -v))) for d in range(1, Mg + 1))
        ratios.append(s / (Mg * Mg * log(max(u, v))))
    rec(st, "log L_M / (M^2 log H) near 3/pi^2 = 0.30396 at M=%d" % Mg, all(0.27 < x < 0.34 for x in ratios), ["%.4f" % x for x in ratios])
    # bridge: the crucible is the level-8 fibre at (u, -v) = (r^4, 2); the split step is level 4 at (D, N)
    okb = okc = True
    for r in range(3, 60, 2):
        B = r ** 8
        c = B * B + 16
        okb = okb and (phi_h(1, r ** 4, 2) * phi_h(2, r ** 4, 2) == B - 4 and phi_h(4, r ** 4, 2) == B + 4
                       and phi_h(8, r ** 4, 2) == c and (B - 4) * (B + 4) * c == r ** 32 - 256)
        for (N, D) in ((B - 4, B + 4), (B + 4, B - 4)):
            okc = okc and (abs(phi_h(1, D, N)) == 8 and phi_h(2, D, N) == 2 * B and phi_h(4, D, N) == 2 * c
                           and abs(D ** 4 - N ** 4) == 32 * B * c)
        okb = okb and gcd(B - 4, B + 4) == 1 and gcd(c, (B - 4) * (B + 4)) == 1
    rec(st, "bridge: c (B-4)(B+4) = r^32 - 256 = c_8(r^4, 2) with Phi_1 Phi_2, Phi_4, Phi_8 = B-4, B+4, c", okb)
    rec(st, "bridge: split step D^4 - N^4 = 32 B c = Phi_1 Phi_2 Phi_4 (D, N) = 8 * 2B * 2c", okc)
    # FP17 orients a + b = c along the ray (a, b): graph one is c, graph two adds the factor a - b (the first mark)
    okr = True
    for r in range(3, 60, 2):
        a, b = 16, r ** 16
        c1 = a - (-b)
        c2 = a * a - b * b
        okr = okr and c1 == r ** 16 + 16 and c2 == -c1 * (r ** 8 - 4) * (r ** 8 + 4) and r ** 32 - 256 == -c2
        okr = okr and 1 - 2 * Fr(a, c1) == Fr((r ** 8 - 4) * (r ** 8 + 4), c1)
    rec(st, "bridge: on the ray (a, b) = (16, r^16) of FP17, c_1 = c and c_2 = -c (B-4)(B+4), and 1 - 2 z_0 = (B-4)(B+4)/c", okr)
    # FP15 needs q - 1 to be a unit: Phi_N(1) = 1 exactly when N has two distinct prime factors
    cyc = {}

    def cyclo(m):
        if m not in cyc:
            num = [-1] + [0] * (m - 1) + [1]
            for d in range(1, m):
                if m % d == 0:
                    den = cyclo(d)
                    out = [0] * (len(num) - len(den) + 1)
                    num = num[:]
                    for i in range(len(out) - 1, -1, -1):
                        out[i] = num[i + len(den) - 1] // den[-1]
                        for j, cdn in enumerate(den):
                            num[i + j] -= out[i] * cdn
                    assert not any(num)
                    num = out
            cyc[m] = num
        return cyc[m]
    at1 = {m: sum(cyclo(m)) for m in (15, 21, 30, 45, 75, 105, 8, 16, 32, 64, 9, 27, 25)}
    rec(st, "FP15 hypothesis: Phi_N(1) = 1 for N with two prime factors, = p for prime powers (so q - 1 is not a unit at N = 2^j)",
        all(at1[m] == 1 for m in (15, 21, 30, 45, 75, 105)) and all(at1[m] == 2 for m in (8, 16, 32, 64)) and at1[9] == 3 and at1[27] == 3 and at1[25] == 5)
    # at N = 8 the entry (eta - 1)/(q - 1) of the middle arrow has 2-adic valuation 1/phi(8n) - 1/phi(8) < 0 at every even graph n = 2^i
    defect = [Fr(1, 4 * n) - Fr(1, 4) for n in (2, 4, 8)]
    neg(st, "transport of the FP15 middle arrow to N = 8: integral at graphs 2, 4, 8", all(x < 0 for x in defect), [str(x) for x in defect])
    # Fermat-quotient identity at 17
    R = 4001 if quick else 40001
    ok17 = True
    hi = cnt = 0
    for r in range(3, R, 2):
        if r % 17 == 0:
            continue
        cnt += 1
        q = (pow(r, 16, 17 ** 6) - 1) // 17
        k = val(pow(r, 16, 17 ** 6) + 16, 17)
        ok17 = ok17 and k == 1 + val(q + 1, 17)
        hi += (k >= 2)
    rec(st, "v_17(r^16 + 16) = 1 + v_17(q_17(r) + 1) for odd r < %d prime to 17" % R, ok17, "double contacts %d/%d = %.4f (1/17 = %.4f)" % (hi, cnt, hi / cnt, 1 / 17))
    return True


# ---------------------------------------------------------------------------
# A3. Brox IR15-IR18: finite arithmetic statements that do not need the pinned chain
# ---------------------------------------------------------------------------
def stage_ir15():
    st = "A3-IR15-18"
    sols = [t for t in range(1024) if t % 4 == 2 and (215 * t * (1 + t ** 2 + t ** 6) ** 4 - 6 * (1 + 2 * t + 2 * t ** 4 + 2 * t ** 9) ** 4) % 1024 == 0]
    rec(st, "half-nome congruence 215 t (1+t^2+t^6)^4 = 6 (1+2t+2t^4+2t^9)^4 mod 1024 has the single root t = 1002 with t = 2 mod 4", sols == [1002], sols)
    rec(st, "t/2 = 501 = 5^85 mod 512", pow(5, 85, 512) == 501)
    full = [t for t in range(1, 1 << 14) if t % 4 == 2 and (215 * t * sum(t ** (j * (j + 1)) for j in range(5)) ** 4 - 6 * (1 + 2 * sum(t ** (j * j) for j in range(1, 6))) ** 4) % (1 << 14) == 0]
    rec(st, "the longer theta series gives a unique lift mod 2^14 reducing to 1002", len(full) == 1 and full[0] % 1024 == 1002, full)
    rec(st, "norm identities 160^2 - 25585 = 15 and 6^2 + 714 = 30 * 5^2", 160 ** 2 - 25585 == 15 and 36 + 714 == 30 * 25)
    S = set()
    for n in (96, 119, 215):
        for p in primes_upto(50):
            if n % p == 0:
                S.add(p)
    rec(st, "AT-1 fibre: 96 + 119 = 215 with bad primes {2,3,5,7,17,43}; local totals sum to 0 mod 128", 96 + 119 == 215 and S == {2, 3, 5, 7, 17, 43} and sum((64, 64, 96, 32, 0, 0, 0)) % 128 == 0)
    rec(st, "IR17 index bookkeeping: Smith factors (4, 32) give index 128", 4 * 32 == 128)
    rec(st, "IR19 exponents: (8/9)(3/2, -1/4) + (1/9)(2/3, 2) = (38/27, 0) with -2/27 on lambda, crossover at lambda = (10/19) H",
        Fr(8, 9) * Fr(3, 2) + Fr(1, 9) * Fr(2, 3) == Fr(38, 27) and Fr(8, 9) * Fr(-1, 4) + Fr(1, 9) * 2 == 0
        and Fr(1, 9) * Fr(-2, 3) == Fr(-2, 27) and (Fr(3, 2) - Fr(38, 27)) / (Fr(1, 4) - Fr(2, 27)) == Fr(10, 19))
    neg(st, "t = 1002 + 512 as a root of the same congruence", (215 * 490 * (1 + 490 ** 2 + 490 ** 6) ** 4 - 6 * (1 + 2 * 490 + 2 * 490 ** 4 + 2 * 490 ** 9) ** 4) % 1024 != 0)
    return True


# ---------------------------------------------------------------------------
# B. rain-1 PR #3
# ---------------------------------------------------------------------------
def jets_row(point, n, order):
    """coefficients in s of prod over monomials X^k Y^(n-k) evaluated at (x + s dx, y + s dy)."""
    x, y = point
    # find (dx, dy) with x*dy - y*dx = 1
    g, s0, t0 = egcd(x, y)
    if g < 0:
        g, s0, t0 = -g, -s0, -t0
    assert g == 1
    dx, dy = -t0, s0
    rows = [[0] * (n + 1) for _ in range(order)]
    for k in range(n + 1):
        poly = [1]
        for _ in range(k):
            poly = mul_trunc(poly, [x, dx], order)
        for _ in range(n - k):
            poly = mul_trunc(poly, [y, dy], order)
        for j in range(order):
            rows[j][k] = poly[j] if j < len(poly) else 0
    return rows


def egcd(a, b):
    if b == 0:
        return (a, 1, 0)
    g, s, t = egcd(b, a % b)
    return (g, t, s - (a // b) * t)


def mul_trunc(a, b, order):
    out = [0] * min(order, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j < order:
                out[i + j] += x * y
    return out


def bareiss_det(M):
    M = [row[:] for row in M]
    n = len(M)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def gp_mat(M):
    return "Mat([" + ";".join(",".join(str(x) for x in row) for row in M) + "])"


def block(r, d):
    return [[comb(r, i - j) * d ** (r - (i - j)) if i >= j else 0 for j in range(r)] for i in range(r)]


def hook_content_val(k, r, p):
    v = 0
    for i in range(1, k + 1):
        for j in range(1, k + 1):
            v += val(r + j - i, p) - val(i + j - 1, p)
    return v


def partitions_in_box(rows, cols):
    """all partitions with at most `rows` parts, each part <= cols."""
    def rec_(prefix, maxpart, left):
        yield tuple(prefix)
        if left == 0:
            return
        for part in range(1, maxpart + 1):
            yield from rec_(prefix + [part], part, left - 1)
    return rec_([], cols, rows)


def schur_val(nu, r, p):
    """v_p(s_nu(1^r)) by the hook-content formula."""
    if not nu:
        return 0
    conj = [sum(1 for x in nu if x > j) for j in range(nu[0])]
    v = 0
    for i, row in enumerate(nu):
        for j in range(row):
            hook = (row - j - 1) + (conj[j] - i - 1) + 1
            v += val(r + j - i, p) - val(hook, p)
    return v


def stage_rain1(quick):
    st = "B-rain1"
    script = ["snfe(M,p)={my(d=matsnf(M),o=List());for(i=1,#d,if(d[i]!=0 && valuation(d[i],p)>0,listput(o,valuation(d[i],p))));vecsort(Vec(o))};"]
    jobs = []
    okdet = True
    for (a, b) in [(3, 125), (1, 80), (32, 49), (16, 6561), (16, 3 ** 16)]:
        c = a + b
        for r in ((1, 2) if quick else (1, 2, 3)):
            n = 4 * r - 1
            T = []
            for pt in [(0, 1), (1, 1), (1, 0), (a, c)]:
                T += jets_row(pt, n, r)
            okdet = okdet and abs(bareiss_det(T)) == (a * b * c) ** (r * r)
            for p in sorted({q for q in primes_upto(200) if (a * b * c) % q == 0}):
                h = val(a * b * c, p)
                jobs.append(("T", a, b, r, p, h))
                script.append('print("RT|%d|%d|%d|%d|",snfe(%s,%d),"|",snfe(%s,%d));' % (a, b, r, p, gp_mat(T), p, gp_mat(block(r, p ** h)), p))
    rec(st, "|det T_r| = (abc)^(r^2) on five triples, including the crucible 16 + 3^16", okdet)
    rmax = 14 if quick else 24
    for p in (2, 3, 5, 7):
        for h in (1, 2):
            for r in range(1, (rmax if h == 1 else min(rmax, 12)) + 1):
                script.append('print("RB|%d|%d|%d|",snfe(%s,%d));' % (p, h, r, gp_mat(block(r, p ** h)), p))
    g = run_gp("\n".join(script))
    if g is None:
        return False
    lines, bad = g
    okT = not bad
    okthm = not bad
    att = tot = 0
    fails = []
    prof = {}
    nT = nB = 0
    for ln in lines:
        f = ln.split("|")
        if f[0] == "RT":
            nT += 1
            okT = okT and f[5] == f[6]
        elif f[0] == "RB":
            nB += 1
            p, h, r = int(f[1]), int(f[2]), int(f[3])
            e = [int(x) for x in f[4].strip("[] ").split(",") if x.strip() != ""]
            e = [0] * (r - len(e)) + sorted(e)
            prof[(p, h, r)] = e
            okthm = okthm and e[0] == h + val(r, p) and sum(e) == r * r * h and all(x >= 1 for x in e)
            d = 0
            for k in range(1, r + 1):
                d += e[k - 1]
                vs = hook_content_val(k, r, p)
                okthm = okthm and k * k * h <= d <= k * k * h + vs and ((d == k * k * h) == (vs == 0))
                if h == 1 and p in (2, 3, 5) and r >= 2:
                    tot += 1
                    if d == k * k + vs:
                        att += 1
                    else:
                        fails.append((p, r, k, d))
    rec(st, "local elementary divisors of T_r agree with the collision block", okT and nT == len(jobs), "%d cases" % nT)
    rec(st, "Theorem 1 over Z_p: e_1 = h + v(r), sum = r^2 h, k^2 h <= d_k <= k^2 h + v(S_k(r)), reduced degree r", okthm, "%d blocks" % nB)
    rec(st, "every requested Smith normal form was returned", nT == len(jobs) and nB == 4 * (rmax + min(rmax, 12)), "%d + %d" % (nT, nB))
    if not quick:
        exp = [(3, 15, 13, 171), (3, 15, 14, 198), (3, 18, 13, 177), (3, 18, 14, 204), (3, 21, 13, 177), (3, 21, 14, 204), (3, 24, 13, 180), (3, 24, 14, 207)]
        rec(st, "upper bound attained in 889/897 cases; the eight failures are the predicted p = 3 values", att == 889 and tot == 897 and sorted(fails) == exp, fails)
    # determinantal-divisor formula (1) of the collision note on small cases
    okf = True
    nf = 0
    for (p, h, r) in [(2, 1, 6), (2, 2, 6), (3, 1, 9), (3, 1, 6), (5, 1, 10), (3, 1, 15), (3, 2, 9), (2, 1, 8)]:
        if (p, h, r) not in prof:
            continue
        e = prof[(p, h, r)]
        d = 0
        for k in range(1, r + 1):
            d += e[k - 1]
            best = min((k * r - sum(nu)) * h + schur_val(nu, r, p) for nu in partitions_in_box(r - k, k))
            nf += 1
            okf = okf and best == d
    rec(st, "d_k = min over nu in the k x (r-k) box of (kr - |nu|) h + v(s_nu(1^r))", okf and nf > 0, "%d (p,h,r,k) cases" % nf)
    # ramified DVR: pi = sqrt 2, delta = pi, r = 2
    def vpi(a, b):  # a + b sqrt2
        return min(2 * val(a, 2) if a else 10 ** 9, 2 * val(b, 2) + 1 if b else 10 ** 9)
    entries = [(2, 0), (0, 2), (2, 0)]  # delta^2, 2 delta, delta^2
    d1 = min(vpi(*x) for x in entries)
    rec(st, "over Z_2[sqrt 2], r = 2, delta = sqrt 2: d_1 = 2 = min_j (j h + v C(r,j))", d1 == 2 and min(1 * 1 + 2, 2 * 1 + 0) == 2)
    neg(st, "e_1 = h + v(r) over that ramified ring", d1 != 1 + 2)
    # Gaussian lattice with g2 = 4, g3 = 0
    cc = {2: Fr(1, 5), 3: Fr(0)}
    for k in range(4, 11):
        cc[k] = Fr(3, (2 * k + 1) * (k - 3)) * sum(cc[m] * cc[k - m] for m in range(2, k - 1))
    G = {2 * k: cc[k] / (2 * k - 1) for k in cc}

    def vq(q, p):
        return val(q.numerator, p) - val(q.denominator, p)
    rec(st, "Gaussian sums: G_20 = 2/118096875, 19-integral below degree 20, v_19(G_20) = -1",
        G[20] == Fr(2, 118096875) and all(vq(G[m], 19) >= 0 for m in (4, 8, 12, 16)) and vq(G[20], 19) == -1 and all(G[m] == 0 for m in (6, 10, 14, 18)))
    return True


# ---------------------------------------------------------------------------
# C. rnml CM / Li
# ---------------------------------------------------------------------------
GP_CM = r"""
\p 50
NT=18;
xi(u)=Pi^(-u/2)*gamma(u/2)*zeta(u);
Est(xr,y,s)={my(S=xi(2*s)*y^s+xi(2*s-1)*y^(1-s),nu=s-1/2); for(n=1,NT, S+=4*sqrt(y)*n^nu*sumdiv(n,d,d^(1-2*s))*besselk(nu,2*Pi*n*y)*cos(2*Pi*n*xr)); S};
tay(fn)={my(N=48,rho=3/10,c=vector(3)); for(j=0,N-1, my(w=exp(2*Pi*I*j/N),v=fn(1+rho*w)); for(k=0,2,c[k+1]+=v*w^(-k))); vector(3,k,real(c[k]/N/rho^(k-1)))};
forms(D)={my(L=List()); for(a=1,sqrtint(D\3)+1, forstep(b=-a,a,1, if((b^2+D)%(4*a)==0, my(c=(b^2+D)/(4*a)); if(c>=a && gcd(gcd(a,abs(b)),c)==1 && !(b<0 && (a==c || -b==a)), listput(L,[a,b,c]))))); Vec(L)};
pt(Q,D)=[-Q[2]/(2*Q[1]),sqrt(D)/(2*Q[1])];
coef(Q,D)={my(z=pt(Q,D)); tay(s->2*s*(s-1)*Est(z[1],z[2],s))};
li(c)={my(a=c[2]/c[1],b=2*c[3]/c[1]); [a,2*a+b-a^2]};
orb(D)={my(F=forms(D),C=vector(#F,i,coef(F[i],D)),m=sum(i=1,#F,C[i])/#F,l=vector(#F,i,li(C[i])),lam=li(m)[2],ml2=sum(i=1,#F,l[i][2])/#F,ml1=sum(i=1,#F,l[i][1])/#F,var=sum(i=1,#F,(l[i][1]-ml1)^2)/#F); [#F,lam,ml2+var,F,l,vector(#F,i,C[i][1])]};
zk(D)={my(L=lfuncreate(x^2+x+(1+D)/4),c=tay(s->s*(s-1)*lfunlambda(L,s))); li(c)[2]};
{my(o=orb(167),F=o[4],l=o[5],ia=0,ib=0,q=exp(-2*Pi*sqrt(167)/12));
 for(i=1,#F, if(F[i]==[6,1,7],ia=i); if(F[i]==[6,5,8],ib=i));
 my(ad=l[ia][1]-l[ib][1]);
 print("CM167|",o[1],"|",o[2],"|",o[3],"|",zk(167),"|",ia*ib>0,"|",ad,"|",4*sqrt(3)*q,"|",-ad^2,"|",vecmax(abs(vector(#F,i,o[6][i]-1))))}
{my(o=orb(239),F=o[4],l=o[5],ip=0); for(i=1,#F, if(F[i][1]==1,ip=i));
 print("CM239|",o[1],"|",o[2],"|",o[3],"|",zk(239),"|",l[ip][2])}
{my(f(y)=li(tay(s->2*s*(s-1)*Est(0,y,s)))[2]); print("CMPT|",f(7.5),"|",f(7.6))}
"""


def stage_rnml():
    st = "C-rnml"
    g = run_gp(GP_CM)
    if g is None:
        return False
    lines, bad = g
    d = {ln.split("|")[0]: ln.split("|") for ln in lines}
    ok = not bad and all(k in d for k in ("CM167", "CM239", "CMPT"))
    if not ok:
        rec(st, "PARI stage ran", False, bad[:2])
        return True
    a = d["CM167"]
    h, lam, mix, zk = int(a[1]), gf(a[2]), gf(a[3]), gf(a[4])
    rec(st, "D = 167: 11 reduced forms, f_tau(1) = 1 on every class", h == 11 and gf(a[9]) < 1e-20)
    rec(st, "orbit lambda_2 = mean l_2 + Var(l_1) = lambda_2(zeta_K) = 2.9145735 (two independent routes)", abs(lam - mix) < 1e-18 and abs(lam - zk) < 1e-9 and abs(lam - 2.9145735) < 1e-6, "%.10f / %.10f" % (lam, zk))
    ad, pred, kv = gf(a[6]), gf(a[7]), gf(a[8])
    rec(st, "forms (6,1,7), (6,5,8): equal height, a(x) - a(y) = 4 sqrt 3 q (1 + O(q)), pair kernel value -(a(x)-a(y))^2 < 0", a[5] == "1" and abs(ad / pred - 1) < 0.02 and kv < 0, "diff %.3e kernel %.3e" % (ad, kv))
    b = d["CM239"]
    rec(st, "D = 239: principal class l_2 = -0.631017 < 0 while the orbit has lambda_2 = 3.097279 = lambda_2(zeta_K)", int(b[1]) == 15 and abs(gf(b[5]) + 0.631017) < 1e-5 and abs(gf(b[2]) - 3.097279) < 1e-5 and abs(gf(b[2]) - gf(b[4])) < 1e-9, "%s / %s" % (b[5][:12], b[2][:12]))
    c = d["CMPT"]
    rec(st, "single point tau = iy: lambda_2 changes sign between y = 7.5 and 7.6", gf(c[1]) > 0 > gf(c[2]), "%s / %s" % (c[1][:10], c[2][:10]))
    neg(st, "pointwise positivity of l_2 on the D = 239 orbit", gf(b[5]) < 0)
    return True


# ---------------------------------------------------------------------------
# E. four-way construction: PARI library
# ---------------------------------------------------------------------------
GP_LIB = r"""
\p 60
W8(k)=1-gcd(8,k)/8;
sfpart(n)={my(F=factor(abs(n)),r=1);for(i=1,#F~,if(F[i,2]%2,r*=F[i,1]));r};
strip(n,S)={n=abs(n);for(i=1,#S,n/=S[i]^valuation(n,S[i]));n};
\\ mode 0: recorded generator. 1: 2^22. 2: 2^20. 3: D^12 dropped. 4: gcd(4,k) on Bc. 5: exponents of N from k not 4k.
split2(B,sw,mode)={
  my(N=B-4,D=B+4,c=B^2+16,u1,y,d,s,E,f,S,nf,T,tau,v,Y,sc,FBc,FN,ok=1,idx=1,emb,w,wn,P8,T0,H,pred,hv,DL=0,g,rt,cp,su=1,sat=1,g1,Dl,den=1,two=21,dN=0);
  if(sw,[N,D]=[D,N]);
  u1=N/D; y=1-u1^4; d=1-2*y; s=-64*y*(1-y)/d^4; E=numerator(d);
  f=x^8-s*E^4*x^4+s*E^8;
  if(denominator(content(f))!=1 || !polisirreducible(f),return(0));
  S=Set(factor(2*B*c*abs(N*D*E))[,1]~); nf=nfinit([f,S]);
  T=Mod(x,f)/E; tau=T^4; v=d*(4-d^2*tau)/(4*(2-d^2));
  if(v^2-(2/d)*v+1!=0 || tau!=1-v^4, return(0));
  FBc=factor(B*c); FN=factor(abs(N));
  if(mode==1,two=22); if(mode==2,two=20);
  sc=2^two*prod(i=1,#FBc~,FBc[i,1]^((FBc[i,2]+8-if(mode==4,gcd(4,FBc[i,2]),gcd(8,FBc[i,2])))/2))
     *prod(i=1,#FN~,my(k=if(mode==5,FN[i,2],4*FN[i,2]));FN[i,1]^((k+8-gcd(8,k))/2));
  Y=(T*d/v)^4*if(mode==3,1,D^12)/sc;
  Dl=T*d/v*D^3;
  g1=Dl/(2^5*prod(i=1,#FBc~,FBc[i,1]^ceil(FBc[i,2]/8))*prod(i=1,#FN~,FN[i,1]^ceil(FN[i,2]/2)));
  for(i=1,#S, my(p=S[i],pd=idealprimedec(nf,p),kB=valuation(B*c,p),kN=valuation(N,p),ee,dd,ap=oo,uni=1,canlower=0);
    for(j=1,#pd, my(P=pd[j],vd=idealval(nf,nf.diff,P),vv=min(0,nfeltval(nf,v,P)),r=nfeltval(nf,Y,P)+4*vd+4*vv,al=(nfeltval(nf,Dl,P)+vd+vv)/P.e,r1=nfeltval(nf,g1,P)+vd+vv);
      if(r!=0,ok=0); DL+=P.f*vd*log(p)/8; if(kN>0,dN+=P.f*vd*log(p)/8);
      if(r1<0,sat=0); if(r1<P.e,canlower=1); if(j>1 && al!=ap,uni=0); ap=min(ap,al);
      if(p==2, ee=8; dd=31, if(kB>0, ee=8/gcd(8,kB); dd=ee-1, if(kN>0, ee=2/gcd(2,kN); dd=ee-1, ee=1; dd=0)));
      if(P.e!=ee || vd!=dd, idx=0));
    if(p==2 && #pd!=1, idx=0);
    if(!uni, sat=0);
    if((p==2 || kB>0 || kN>0) && !canlower, sat=0);
    if(p==2 && ap!=21/4, sat=0);
    if(kB>0 && ap!=(kB+8-gcd(8,kB))/8, sat=0);
    if(kN>0 && ap!=(4*kN+8-gcd(8,4*kN))/8, sat=0);
    den=lcm(den,denominator(ap)));
  cp=charpoly(Y); for(j=0,poldegree(cp), if(strip(denominator(polcoef(cp,j)),S)!=1, su=0));
  if(strip(numerator(polcoef(cp,0)),S)!=1, su=0);
  emb=abs(nfeltembed(nf,Y)); w=abs(nfeltembed(nf,v)); wn=vector(#emb,i,emb[i]*max(1,w[i])^4);
  P8=prod(i=1,#FBc~,FBc[i,1]^W8(FBc[i,2])*1.); T0=sfpart(N); H=abs(d)*max(w[1],1/w[1]);
  pred=(2^(-31/8)*D^2*sqrt(H)/(P8*sqrt(T0)))^4;
  g=gcd(E,2*D^4); rt=polroots(E*x^2-2*D^4*x+E);
  hv=log(abs(E/g)*max(1,abs(rt[1]))*max(1,abs(rt[2])))/2;
  print("S2|",B,"|",sw,"|",mode,"|",ok,"|",abs(vecmax(wn)/vecmin(wn)-1)<1e-40,"|",abs(vecmax(wn)/pred-1)<1e-40,"|",abs(log(vecmax(wn))/4-(hv-DL))<1e-40,"|",idx,"|",su,"|",sat,"|",den,"|",log(vecmax(wn))/4,"|",abs(dN-log(T0)/2)<1e-40,"|",dN,"|",log(c));
  1};
build16(m,sx)={my(sl=lift(Mod(sx,m)),g,f,lam=1);
  g=polresultant(m,Y^2-sl*Y+sl,x); f=subst(g,Y,x^4);
  for(j=0,poldegree(f),lam=lcm(lam,denominator(polcoef(f,j))));
  f=lam^16*subst(f,x,x/lam); [f,lam]};
depth3(B,sw)={my(N=B-4,D=B+4,c=B^2+16,u1,y,d,m,sx,bl,f,lam,S,nf,T,tau,rv,found=0,ok=1);
  if(sw,[N,D]=[D,N]); u1=N/D; y=1-u1^4; d=1-2*y; m=x^2-(2/d)*x+1;
  sx=-64*(1-x^4)*x^4/(2*x^4-1)^4; bl=build16(m,sx); f=subst(bl[1],x,w); lam=bl[2];
  if(!polisirreducible(f),return(0));
  S=Set(factor(2*B*c*abs(N*D))[,1]~); nf=nfinit([f,S]);
  T=Mod(w,f)/lam; tau=T^4; rv=nfroots(nf,m);
  for(i=1,#rv, my(v=rv[i],d2=2*v^4-1,V=d2*(4-d2^2*tau)/(4*(2-d2^2))); if(V^2-(2/d2)*V+1==0 && tau==1-V^4, found++));
  for(i=1,#S, my(p=S[i],pd=idealprimedec(nf,p),kB=valuation(B*c,p),kN=valuation(N,p),kD=valuation(D,p),ee);
    ee=if(p==2,16,if(kB>0,16/gcd(16,kB),if(kN>0,4/gcd(4,kN),2/gcd(2,kD))));
    for(j=1,#pd, if(pd[j].e!=ee, ok=0)));
  print("D3|",B,"|",sw,"|",found,"|",ok); 1};
\\ depth three: the explicit section X_3 = g_3^16 * scalar, residuals, and the different by support group
W(d,k)=1-gcd(d,k)/d;
depth3full(B,sw)={my(N=B-4,D=B+4,c=B^2+16,u1,y,d,m,sx,bl,f,lam,S,nf,T,tau,rv,v,V,d2,g3,X3,F,FBc,FN,FD,FF,sc,found=0,ok=1,sat=1,gen=1,resF=1,eF=1,g=vector(6),pr=vector(6),dok=1);
  if(sw,[N,D]=[D,N]); u1=N/D; y=1-u1^4; d=1-2*y; m=x^2-(2/d)*x+1;
  sx=-64*(1-x^4)*x^4/(2*x^4-1)^4; bl=build16(m,sx); f=subst(bl[1],x,w); lam=bl[2];
  if(!polisirreducible(f),return(0));
  F=abs(2*N^4-D^4);
  S=Set(factor(2*B*c*abs(N*D)*F)[,1]~); nf=nfinit([f,S]);
  T=Mod(w,f)/lam; tau=T^4; rv=nfroots(nf,m);
  for(i=1,#rv, my(vv=rv[i],dd=2*vv^4-1,VV=dd*(4-dd^2*tau)/(4*(2-dd^2))); if(VV^2-(2/dd)*VV+1==0 && tau==1-VV^4, found++; v=vv; d2=dd; V=VV));
  if(found!=1, return(0));
  g3=(T*d2/V)*(d/v^2);
  FBc=factor(B*c); FN=factor(abs(N)); FD=factor(abs(D)); FF=factor(F);
  sc=2^(-102)*D^64*prod(i=1,#FBc~,FBc[i,1]^(-(FBc[i,2]+16-gcd(16,FBc[i,2]))))
     *prod(i=1,#FN~,FN[i,1]^(-(4*FN[i,2]+16-gcd(16,4*FN[i,2]))))
     *prod(i=1,#FD~,FD[i,1]^(-(8*FD[i,2]+16-gcd(16,8*FD[i,2]))))
     *prod(i=1,#FF~,FF[i,1]^(16*(FF[i,2]\2)));
  X3=g3^16*sc;
  for(i=1,#S, my(p=S[i],pd=idealprimedec(nf,p),mn=oo,tot=0,kF=valuation(F,p),es=List(),grp,dp=0);
    grp=if(p==2,1,if(B%p==0,2,if(c%p==0,3,if(N%p==0,4,if(D%p==0,5,6)))));
    for(j=1,#pd, my(P=pd[j],r=nfeltval(nf,X3,P)+16*idealval(nf,nf.diff,P)+16*min(0,nfeltval(nf,V,P)));
       if(r<0,ok=0); mn=min(mn,r/P.e); tot+=P.f*r; listput(es,P.e); dp+=P.f*idealval(nf,nf.diff,P));
    g[grp]+=dp*log(p)/16;
    if(mn>=1, sat=0);
    if(kF>0, if(tot!=128*(kF\2), resF=0); if(Set(Vec(es))!=Set([1,2/gcd(2,kF)]), eF=0), if(tot!=0, gen=0)));
  pr[1]=79*log(2)/16;
  pr[2]=sum(i=1,#FBc~,if(B%FBc[i,1]==0,W(16,FBc[i,2])*log(FBc[i,1]),0.));
  pr[3]=sum(i=1,#FBc~,if(c%FBc[i,1]==0,W(16,FBc[i,2])*log(FBc[i,1]),0.));
  pr[4]=sum(i=1,#FN~,W(4,FN[i,2])*log(FN[i,1])*1.);
  pr[5]=sum(i=1,#FD~,W(2,FD[i,2])*log(FD[i,1])*1.);
  pr[6]=sum(i=1,#FF~,W(2,FF[i,2])*log(FF[i,1])*1.)/2;
  for(i=1,6, if(abs(g[i]-pr[i])>1e-40, dok=0));
  print("D3F|",B,"|",sw,"|",ok,"|",sat,"|",gen,"|",resF,"|",eF,"|",dok,"|",vecmax(FF[,2]),"|",g[5],"|",log(c),"|",g[3],"|",g[2],"|",g[4],"|",g[6]); 1};
\\ function-field shadow: on P^1 the level-n excess of xi is at most |S| - 2 for every n
ffshadow()={my(L=[4*t^3-3*t,t^2*(t-1)/(t+2),1+t^2*(t-3),t*(t-1)^2/((t+1)*(t+2)^3)],ok=1,mx=-100);
  for(i=1,#L, my(xi=L[i],nu=numerator(xi),de=denominator(xi),S);
    S=poldegree(nu/gcd(nu,nu'))+poldegree(de/gcd(de,de'))+(poldegree(nu)!=poldegree(de));
    for(n=1,12, my(Fn=nu^n-de^n,ex=poldegree(gcd(Fn,Fn'))); mx=max(mx,ex-(S-2)); if(ex>S-2,ok=0)));
  print("FF|",ok,"|",mx); 1};
\\ contact of the Legendre point with the square lattice point lambda = 1/2, read on the modular polynomial
jl(l)=256*(l^2-l+1)^3/(l^2*(l-1)^2);
stdepth(p,K)={my(Ph=polmodular(p),o=vector(K)); for(k=1,K, my(j=jl(1/2+p^k)); o[k]=valuation(subst(subst(Ph,y,j),x,j),p));
  print("ST|",p,"|",p%4,"|",o,"|",subst(subst(Ph,y,1728),x,1728)==0); 1};
nonsplit2(a,b)={my(c=a+b,Nn=a+c,m,sx,bl,f,lam,S,nf,T,tau,ru,u,v,d,Dl,found=0,ratio=1,allgen=1,big);
  m=x^2-(2*b/Nn)*x+1; sx=-64*(1-x^4)*x^4/(2*x^4-1)^4; bl=build16(m,sx); f=subst(bl[1],x,w); lam=bl[2];
  if(!polisirreducible(f),return(0));
  big=abs(numerator(norm(Mod(2*x^4-1,m))));
  S=Set(factor(2*a*b*c*Nn*big)[,1]~); nf=nfinit([f,S]);
  T=Mod(w,f)/lam; tau=T^4; ru=nfroots(nf,m);
  for(i=1,#ru, my(uu=ru[i],yy=1-uu^4,dd=1-2*yy,vv=dd*(4-dd^2*tau)/(4*(2-dd^2))); if(vv^2-(2/dd)*vv+1==0 && tau==1-vv^4, found++; u=uu; d=dd; v=vv));
  if(found<1,return(0));
  Dl=(T/v)*d/u^2;
  for(i=1,#S, my(pd=idealprimedec(nf,S[i]),ap=oo,uni=1,al);
    for(j=1,#pd, my(P=pd[j]); al=(nfeltval(nf,Dl,P)+idealval(nf,nf.diff,P)+min(0,nfeltval(nf,v,P)))/P.e; if(j>1 && al!=ap,uni=0); ap=min(ap,al));
    ratio*=S[i]^(floor(8*ap)-8*floor(ap)); if(!uni || denominator(8*ap)!=1,allgen=0));
  print("NS|",a,"|",b,"|",found,"|",ratio,"|",allgen,"|",issquarefree(Nn),"|",Nn); 1};
basechange(B,sw,q)={
  my(N=B-4,D=B+4,c=B^2+16,u1,y,d,s,E,f,S,S2,nf,nf2,pc,R,T,tau,v,Y,sc,FBc,FN,allok=1,out="");
  if(sw,[N,D]=[D,N]);
  u1=N/D; y=1-u1^4; d=1-2*y; s=-64*y*(1-y)/d^4; E=numerator(d);
  f=x^8-s*E^4*x^4+s*E^8;
  S=Set(factor(2*B*c*abs(N*D*E))[,1]~); nf=nfinit([f,S]);
  pc=polcompositum(f,x^2-q,1); if(#pc!=1,return(0)); pc=pc[1]; R=pc[1];
  S2=Set(concat(S,factor(abs(q))[,1]~)); nf2=nfinit([R,S2]);
  T=pc[2]/E; tau=T^4; v=d*(4-d^2*tau)/(4*(2-d^2));
  FBc=factor(B*c); FN=factor(abs(N));
  sc=2^21*prod(i=1,#FBc~,FBc[i,1]^((FBc[i,2]+8-gcd(8,FBc[i,2]))/2))*prod(i=1,#FN~,FN[i,1]^((4*FN[i,2]+8-gcd(8,4*FN[i,2]))/2));
  Y=(T*d/v)^4*D^12/sc;
  for(i=1,#S2, my(p=S2[i],pd=idealprimedec(nf2,p),pd1=idealprimedec(nf,p),tot=0,dk=0,dl=0,rs=List(),mn=1);
    for(j=1,#pd, my(P=pd[j],r=nfeltval(nf2,Y,P)+4*idealval(nf2,nf2.diff,P)+4*min(0,nfeltval(nf2,v,P)));
      tot+=P.f*r; dk+=P.f*idealval(nf2,nf2.diff,P); listput(rs,r/P.e); if(r<0,mn=0));
    for(j=1,#pd1, dl+=pd1[j].f*idealval(nf,nf.diff,pd1[j]));
    if(tot!=4*(dk-2*dl) || !mn || #Set(Vec(rs))!=1, allok=0);
    if(tot!=0, out=concat(out,Str(p,":",rs[1],";"))));
  print("BC|",B,"|",q,"|",allok,"|",out); 1};
s1b(n)={my(A=n^4-1,nu=valuation(A,2),a=A>>nu,pc,R,nf,F,d2,ok=1,DK,pred,pd);
  pc=polcompositum(x^4+1,x^4-A); R=pc[1]; if(poldegree(R)!=16,return(0));
  nf=nfinit(R); F=factor(a);
  d2=if(nu%2,3,if(a%8==3||a%8==5,9/4,2));
  pred=d2*log(2)+sum(i=1,#F~,(4-gcd(4,F[i,2]))*log(F[i,1]))/4;
  DK=log(abs(nf.disc))/16;
  pd=idealprimedec(nf,2); for(j=1,#pd, if(4*idealval(nf,nf.diff,pd[j])!=pd[j].e*4*d2, ok=0));
  for(i=1,#F~, pd=idealprimedec(nf,F[i,1]); for(j=1,#pd, if(4*idealval(nf,nf.diff,pd[j])!=pd[j].e*(4-gcd(4,F[i,2])), ok=0)));
  print("S1B|",n,"|",ok,"|",abs(DK-pred)<1e-40,"|",d2); 1};
census(R)={forstep(r=3,R,2, my(B=r^8,c=B^2+16,Fc=factor(c),Fm=factor(B-4),Fp=factor(B+4),L8=0.,Pl=0.,W=vector(3),fp=1,rs=1,lam=vector(2),Tl=vector(2),FF=[Fm,Fp]);
  for(i=1,#Fc~, my(p=Fc[i,1],k=Fc[i,2]); Pl+=W8(k)*log(p); L8+=(7*k/8-W8(k))*log(p); W[1]+=(k-1)*log(p); if(p%8!=1,rs=0);
    if(valuation(lift(Mod(r,p^(k+2))^(4*(p-1))-Mod(2,p^(k+2))^(p-1)),p)!=k,fp=0));
  for(t=1,2, my(F=FF[t],N=if(t==1,B-4,B+4),D=if(t==1,B+4,B-4),sf=1,d,H);
    for(i=1,#F~, my(p=F[i,1],k=F[i,2]); if(k%2,sf*=p); W[t+1]+=(k-1)*log(p);
      if(t==1 && p%8==5,rs=0); if(t==2 && p%4!=1,rs=0);
      if(valuation(lift(Mod(r,p^(k+2))^(4*(p-1))-Mod(2,p^(k+2))^(p-1)),p)!=k,fp=0));
    Tl[t]=(log(N)-log(sf))/2; d=(2*N^4-D^4)/D^4; H=if(N<D,1+sqrt(1-d^2),abs(d));
    lam[t]=-31/8*log(2)+2*log(D)+log(H)/2-Pl-log(sf)/2);
  print("CE|",r,"|",lam[1],"|",lam[2],"|",L8,"|",Tl[1],"|",Tl[2],"|",W[1]+W[2]+W[3],"|",fp,"|",rs,"|",Pl,"|",log(c),"|",W[1],"|",W[2],"|",W[3]))};
"""


def stage_crucible(quick):
    st = "E-crucible"
    controls = [7, 9, 13, 21, 27, 31, 45, 81, 85, 243, 2187]
    rs = [3, 5, 7] if quick else [3, 5, 7, 9, 11, 13, 15, 17]
    calls = []
    for B in controls + [r ** 8 for r in rs]:
        for sw in (0, 1):
            calls.append("split2(%d,%d,0);" % (B, sw))
    muts = []
    for B, modes in ((9, (1, 2, 3)), (31, (5,)), (85, (5,)), (6561, (1, 2, 3, 4)), (390625, (4,))):
        for mode in modes:
            muts.append("split2(%d,0,%d);" % (B, mode))
    d3 = ["depth3(%d,%d);" % (B, sw) for B in ((9, 21, 13) if quick else (9, 21, 13, 27, 45)) for sw in (0, 1)]
    ns = ["nonsplit2(16,3^7);", "nonsplit2(16,5^7);"] + ([] if quick else ["nonsplit2(16,7^7);"])
    bc = ["basechange(%d,0,%d);" % (B, q) for B in (9, 27) for q in (-1, 2, -2, -3, 5, 13, 97, -7, 17, -31, 39, -23, 29)]
    bc += ["basechange(6561,0,%d);" % q for q in ((-1, -7) if quick else (-1, 2, -7, -79, 13, 43046737))]
    s1 = ["s1b(%d);" % n for n in range(2, 12)]
    d3f = ["depth3full(%d,%d);" % (B, sw) for (B, sw) in ((9, 0), (9, 1), (13, 0), (15, 0), (21, 1))]
    if not quick:
        d3f += ["depth3full(%d,%d);" % (B, sw) for (B, sw) in ((29, 1), (81, 0), (81, 1), (6561, 0), (6561, 1))]
    stp = [5, 7, 11, 13, 17, 19] if quick else [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    extra = ["ffshadow();"] + ["stdepth(%d,4);" % q for q in stp]
    R = 61 if quick else 301
    g = run_gp(GP_LIB + "\n" + "\n".join(calls + muts + d3 + d3f + ns + bc + s1 + extra) + "\ncensus(%d);\n" % R, timeout=14400)
    if g is None:
        return False
    lines, bad = g
    rec(st, "PARI library ran without errors", not bad, bad[:2])
    S2 = [ln.split("|") for ln in lines if ln.startswith("S2|")]
    good = [f for f in S2 if f[3] == "0"]
    rec(st, "Test 1: Y generates I_4 at every prime of 2 B c N D E and is a unit elsewhere (both branches)",
        len(good) == len(calls) and all(f[4] == "1" and f[9] == "1" for f in good), "%d fields" % len(good))
    rec(st, "Test 1: all weighted conjugates coincide and equal formula (5); (1/4) log||Y||_4 = h(u_2) - D_L exactly",
        all(f[5] == "1" and f[6] == "1" and f[7] == "1" for f in good))
    rec(st, "Test 3: indices 8/gcd(8,k) on Bc, 2/gcd(2,k) on N, 1 on D and on the half-mark, dyadic different exponent 31",
        all(f[8] == "1" for f in good))
    rec(st, "Test 1: power-one line generator is saturated with per-power allowances (k+8-gcd(8,k))/8, (4k+8-gcd(8,4k))/8, 21/4",
        all(f[10] == "1" for f in good) and all(int(f[11]) == 4 for f in good), "lcm of allowance denominators: %s" % sorted({f[11] for f in good}))
    rec(st, "Test 3: the different carried by the zeros of u_1 (outside 2Bc) is exactly (1/2) log sf(N) at depth two",
        all(f[13] == "1" for f in good))
    cru = [f for f in good if int(f[1]) in [r ** 8 for r in rs]]
    marg = min(gf(f[14]) - gf(f[15]) / 8 for f in cru)
    rec(st, "Test 3: on the crucible that charge exceeds the mandatory (1/8) log c on every tested branch", len(cru) == 2 * len(rs) and marg > 0, "least margin %.3f" % marg)
    mm = [f for f in S2 if f[3] != "0"]
    neg(st, "mutations of the generator (wrong power of two, missing D^12, gcd(4,k) for gcd(8,k), k for 4k)", len(mm) == len(muts) and all(f[4] == "0" for f in mm), "%d of %d mutants rejected" % (sum(f[4] == "0" for f in mm), len(muts)))
    D3 = [ln.split("|") for ln in lines if ln.startswith("D3|")]
    rec(st, "Test 3 at depth three: indices 16/gcd(16,k) on Bc, 4/gcd(4,k) at zeros and 2/gcd(2,k) at poles of u_1",
        len(D3) == len(d3) and all(f[3] == "1" and f[4] == "1" for f in D3), "%d fields of degree 16" % len(D3))
    DF = [ln.split("|") for ln in lines if ln.startswith("D3F|")]
    rec(st, "depth three, degree 16: the explicit section X_3 lies in I_16, cannot be divided by any prime, and generates I_16 away from the half-mark",
        len(DF) == len(d3f) and all(f[3] == "1" and f[4] == "1" and f[5] == "1" for f in DF), "%d fields" % len(DF))
    sq = [f for f in DF if int(f[9]) >= 2]
    rec(st, "depth three, branch maximum: at q^k || F the residual has norm q^(128 floor(k/2)) and the indices are {1, 2/gcd(2,k)}",
        all(f[6] == "1" and f[7] == "1" for f in DF) and len(sq) >= 2, "%d fields with a square in F" % len(sq))
    rec(st, "depth three: normalized different by support: 79/16 log 2, W_16 on B and c, W_4 at zeros and W_2 at poles of u_1, (1/2) W_2 on F",
        all(f[8] == "1" for f in DF))
    if not quick:
        cr3 = [f for f in DF if f[1] == "6561"]
        okp = len(cr3) == 2 and all(gf(f[10]) > 5 * gf(f[11]) / 32 and gf(f[12]) <= 15 * gf(f[11]) / 16 + 1e-9 and gf(f[13]) <= log(3) / 2 + 1e-9 for f in cr3)
        rec(st, "depth three on the crucible r = 3: c charge <= (15/16) log c, B charge <= (1/2) log r, pole of u_1 pays more than (5/32) log c", okp,
            ["pole %.3f vs %.3f" % (gf(f[10]), 5 * gf(f[11]) / 32) for f in cr3])
    FFl = [ln.split("|") for ln in lines if ln.startswith("FF|")]
    rec(st, "function-field shadow: on four maps to G_m the level-n excess is at most |S| - 2 for n <= 12, with equality attained", len(FFl) == 1 and FFl[0][1] == "1" and FFl[0][2] == "0")
    STl = [ln.split("|") for ln in lines if ln.startswith("ST|")]
    okst = len(STl) == len(stp)
    for f in STl:
        o = [int(x) for x in f[3].strip("[]").split(",")]
        if f[2] == "1":
            okst = okst and o == [4, 8, 12, 16] and f[4] == "1"
        else:
            okst = okst and len(set(o)) == 1 and f[4] == "0"
    rec(st, "Legendre point near 1/2: v_p(Phi_p(j,j)) = 4 v_p(lambda - 1/2) for p = 1 mod 4 and is constant for p = 3 mod 4", okst, "%d primes" % len(STl))
    NS = [ln.split("|") for ln in lines if ln.startswith("NS|")]
    okns = len(NS) == len(ns)
    det = []
    for f in NS:
        p = round(int(f[2]) ** (1 / 7))
        ratio, Nn = int(f[4]), int(f[7])
        odd = ratio >> val(ratio, 2)
        rest = odd // p ** val(odd, p)
        okns = okns and f[3] == "1" and val(odd, p) == 6 and rest == 1 and f[5] == f[6]
        # all-depth wild rule at depth two: the dyadic allowance per power is 11/8 + delta with 8 delta = 27, 28, 31
        # for b = 1 mod 8, 5 mod 8, 3 mod 4; the dyadic part of the index is its floor cocycle between powers 1 and 8
        a8 = 11 + (27 if int(f[2]) % 8 == 1 else (28 if int(f[2]) % 8 == 5 else 31))
        okns = okns and val(ratio, 2) == a8 - 8 * (a8 // 8)
        det.append("p=%d ratio=2^%d*%d^6 N=%d squarefree=%s generator=%s" % (p, val(ratio, 2), p, Nn, f[6], f[5]))
    rec(st, "(16, p^7, p^7+16), nonsplit field of degree 16: saturated pre/post-power index is 2^e p^6 with e the floor cocycle of the dyadic allowance 11/8 + delta; the line carries a generator of I_8 exactly when N = a + c is squarefree", okns and len({f[6] for f in NS}) == (1 if quick else 2), det)
    BC = [ln.split("|") for ln in lines if ln.startswith("BC|")]
    rec(st, "Test 2: after base change by Q(sqrt q) the residual ideal of Y is the fourth power of the relative different, uniformly above each prime",
        len(BC) == len(bc) and all(f[3] == "1" for f in BC), "%d composita" % len(BC))
    half = sorted({(f[1], f[2]) for f in BC if "2:1/2" in f[4]})
    rec(st, "Test 2 (wild): dyadic residual 1/2 per ramification unit occurs, so the rational line needs power eight there", len(half) >= 3, half[:8])
    newp = [f for f in BC if f[1] == "9" and f[2] in ("13", "-7", "17", "-31")]
    rec(st, "Test 2: a quadratic field ramified at a prime unramified in L costs exactly q^2 on the line", len(newp) == 4 and all(("%d:2;" % abs(int(f[2]))) in f[4] for f in newp))
    absorbed = [f for f in BC if f[1] == "9" and f[2] in ("-3", "5", "97")]
    rec(st, "Test 2: ramification at a tame support prime is absorbed (no residual)", len(absorbed) == 3 and all(f[4] == "" for f in absorbed))
    S1 = [ln.split("|") for ln in lines if ln.startswith("S1B|")]
    rec(st, "S1b: D_K formula (7) and a rational generator of the fourth power of the different for n = 2..11", len(S1) == len(s1) and all(f[2] == "1" and f[3] == "1" for f in S1), sorted({f[4] for f in S1}))
    CE = [ln.split("|") for ln in lines if ln.startswith("CE|")]
    n = len(CE)
    okc = n == (R - 1) // 2
    neg1 = neg2 = 0
    worst = (-1e9, None)
    maxloss = (0.0, None)
    okW = okfp = okres = okid = ok2 = True
    for f in CE:
        r = int(f[1])
        l1, l2, L8, T1, T2, W = (gf(x) for x in f[2:8])
        lr = log(r)
        best = min(l1, l2)
        neg1 += best < 0
        neg2 += max(l1, l2) < 0
        if best / lr > worst[0]:
            worst = (best / lr, r)
        loss = L8 + min(T1, T2)
        if loss / lr > maxloss[0]:
            maxloss = (loss / lr, r)
        okW = okW and loss <= W + 1e-9
        Wc, Wm, Wp = (gf(x) for x in f[12:15])
        ok2 = ok2 and 7 * Wc / 8 + min(Wm, Wp) / 2 - 1e-9 <= loss <= Wc + min(Wm, Wp) + 1e-9
        okfp = okfp and f[8] == "1"
        okres = okres and f[9] == "1"
        # identity (7): log(P sqrt(max sf)) = 18 log r - L8 - min log T + O(r^-8)
        lhs = gf(f[10]) + max(0.5 * log(r ** 8 - 4) - T1, 0.5 * log(r ** 8 + 4) - T2)
        okid = okid and abs(lhs - (18 * lr - loss)) < 1e-2
    rec(st, "census ran for odd 3 <= r <= %d" % R, okc, "%d values" % n)
    rec(st, "census: exact depth-two minimum is < 1 on at least one branch for every r (both branches: %d of %d)" % (neg2, n), neg1 == n,
        "largest best-branch log lambda / log r = %.4f at r = %s" % worst)
    rec(st, "census: loss L_8(c) + min log T(B -+ 4) stays below 2 log r; largest ratio %.4f at r = %s" % maxloss, maxloss[0] < 2)
    rec(st, "census: loss is bounded by the level-8 Wieferich excess of (r^4, 2)", okW)
    rec(st, "census: (7/8) W(c) + (1/2) min W(B-+4) <= loss <= W(c) + min W(B-+4)", ok2)
    rec(st, "census: FP18 valuations: v_p(Phi_d(r^4,2)) = v_p(r^(4(p-1)) - 2^(p-1)) at every odd contact prime", okfp)
    rec(st, "census: primes of c are 1 mod 8, primes of B+4 are 1 mod 4, primes of B-4 avoid 5 mod 8", okres)
    rec(st, "census: identity (7) holds numerically", okid)
    return True


# ---------------------------------------------------------------------------
# F. one depth function, four readouts
# ---------------------------------------------------------------------------
def stage_depth(quick):
    st = "F-depth"
    # covariance on the crucible ray: v_p(c_{8 p^j}) = v_p(c_8) + j at odd contact primes
    ok = True
    n = 0
    for r in (3, 5, 7, 9, 11, 13, 15, 17, 821):
        c8 = r ** 32 - 256
        for p in primes_upto(3000):
            if p == 2 or c8 % p:
                continue
            k = val(c8, p)
            for j in (1, 2, 3):
                mod = p ** (k + j + 3)
                n += 1
                ok = ok and val((pow(r, 32 * p ** j, mod) - pow(2, 8 * p ** j, mod)) % mod, p) == k + j
    rec(st, "covariance on the ray (r^4, -2): v_p(c_{8 p^j}) = v_p(c_8) + j at odd contact primes", ok and n > 60, "%d cases" % n)
    neg(st, "the same law at the wild prime: v_2(3^2 - 1) = v_2(3 - 1) + 1", val(3 ** 2 - 1, 2) != val(3 - 1, 2) + 1)
    # the first mark of the tower is the CM point: phi(u) = (1-u)^2 / (2 (1+u^2)) sends 0 and infinity to 1/2
    okm = True
    for r in (3, 5, 7, 9, 11):
        B = r ** 8
        c = B * B + 16
        for (N, D) in ((B - 4, B + 4), (B + 4, B - 4)):
            u = Fr(N, D)
            z0 = (1 - u) ** 2 / (2 * (1 + u * u))
            okm = okm and z0 == Fr(16, c) and 1 - 2 * z0 == 2 * u / (1 + u * u) == Fr(N * D, c)
    okm = okm and (1 - Fr(0)) ** 2 / 2 == Fr(1, 2)
    for k in (3, 6, 9):
        u = Fr(10 ** k)
        okm = okm and abs((1 - u) ** 2 / (2 * (1 + u * u)) - Fr(1, 2)) < Fr(2, 10 ** k)
    rec(st, "the first mark is the CM point: z_0 = phi(N/D), 1 - 2 z_0 = N D / c, phi(0) = phi(infinity) = 1/2", okm)
    # jet-transfer rows over Z_p: (c_{i+1}, d_{i+1}) = (-p d_i, c_i + a d_i), (c_r, d_r) = (D, 0), p^i | c_i, p^i | d_i
    okd = True
    nd = 0
    for p in (5, 7, 11, 13):
        for a in range(-int(2 * p ** 0.5), int(2 * p ** 0.5) + 1):
            for r in (1, 2, 3, 4):
                best = None
                for j in range(0, r + 3):
                    c, d = Fr(p ** j), Fr(0)
                    good = c % p ** r == 0
                    for i in range(r - 1, -1, -1):
                        d_prev = -c / p
                        c_prev = d - a * d_prev
                        c, d = c_prev, d_prev
                        good = good and c.denominator == 1 and d.denominator == 1 and c % p ** i == 0 and d % p ** i == 0
                    if good:
                        best = j
                        break
                nd += 1
                okd = okd and best == r
    rec(st, "jet-transfer row recurrence over Z_p: least multiplier is p^r for every trace a, ordinary or supersingular", okd, "%d (p, a, r)" % nd)
    # necessary divisibility over an extension with residue degree f: A = D v^r / q^r must lie in Z[u]/(u^2 - a_f u + q)
    okx = True
    for p in (5, 7, 11, 13):
        for a in (0, 1, 2, -3):
            if a * a >= 4 * p:
                continue
            for f in (1, 2, 3):
                tr = [2, a]
                for _ in range(f - 1):
                    tr.append(a * tr[-1] - p * tr[-2])
                af, q = tr[f], p ** f
                for r in (1, 2, 3, 4):
                    if a == 0 and f % 2 == 0:
                        lower = f * r // 2          # Frobenius is the scalar (-p)^(f/2)
                        okx = okx and af * af == 4 * q
                        continue
                    al, be = Fr(1), Fr(0)           # v^r = al + be*u with v = af - u, u^2 = af*u - q
                    for _ in range(r):
                        al, be = af * al + q * be, -al
                    lower = 0
                    while (al * p ** lower / q ** r).denominator != 1 or (be * p ** lower / q ** r).denominator != 1:
                        lower += 1
                    want = f * r if a % p else f * ((r + 1) // 2)
                    okx = okx and lower == want
    rec(st, "row integrality over an extension of residue degree f: ordinary f r, supersingular f ceil(r/2) (f odd), scalar Frobenius for f even", okx)
    # unconditional window: 17-adic lifts give loss / log r arbitrarily close to 7/8
    ratios = []
    for k in (8, 16, 32, 64):
        mod = 17 ** k
        best = 0.0
        for x0 in range(1, 17):
            x = x0
            for _ in range(8):
                x = (x - (pow(x, 16, mod) + 16) * pow(16 * pow(x, 15, mod), -1, mod)) % mod
            if x % 2 == 0:
                x += mod
            v = val(x ** 16 + 16, 17)
            w8 = 1 - Fr(gcd(8, v), 8)
            best = max(best, float(Fr(7 * v, 8) - w8) * log(17) / log(x))
        ratios.append(best)
    rec(st, "unconditional window: odd r < 2*17^k with 17^k | r^16 + 16 have L_8(c) / log r >= 7/8 - 1/k (k = 8, 16, 32, 64)",
        all(ratios[i] >= 0.875 - 1.0 / k for i, k in enumerate((8, 16, 32, 64))), ["%.4f" % x for x in ratios])
    okc = all(Fr(7, 8) * (k - 1) <= Fr(7 * k, 8) - (1 - Fr(gcd(8, k), 8)) <= k - 1 and Fr(k - 1, 2) <= k // 2 <= max(k - 1, 0) for k in range(1, 200))
    rec(st, "coefficient inequalities: (7/8)(k-1) <= 7k/8 - W_8(k) <= k-1 and (k-1)/2 <= floor(k/2) <= k-1 for k < 200", okc)
    # the unit-root slope: eta + s2*omega spans the unit-root line of Frobenius on de Rham H^1 (eta = x*omega; PARI ellpadics2).
    # Family E_b: y^2 = x (x-2) (x-b), Legendre parameter b/2; b = 1 is the CM curve, with automorphism (x, y) -> (2-x, i y),
    # whose second eigenline is spanned by eta - omega.  At infinity the same slope is -alpha (Brox's Hodge coefficient).
    g = run_gp(GP_SLOPE.replace("PMAX", "30" if quick else "54"))
    if g is None or g[1]:
        rec(st, "PARI ran (unit-root slopes)", False, g[1][:2] if g else "gp missing")
        return True
    sl = [ln.split("|") for ln in g[0] if ln.startswith("SLOPE|")]
    si = [ln.split("|") for ln in g[0] if ln.startswith("SLOPEINF|")]
    good = len(sl) == 1 and len(si) == 1
    rec(st, "unit-root slope on y^2 = x(x-2)(x-b): s2 = -1 on the CM curve b = 1 at every p = 1 mod 4 in range, and v_p(s2(E_b) - s2(E_1)) = k for b = 1 + 2 u p^k, k <= 4: the contact depth is the p-adic distance of the unit-root line from the CM line",
        good and sl[0][1] == "1" and sl[0][2] == "1" and int(sl[0][4]) >= 24, "%s cases" % (sl[0][4] if good else "?"))
    rec(st, "the slope has derivative -1/2 in b at the CM point at every prime (the Riccati equation of the Gauss-Manin connection), and the archimedean slope -alpha equals -1 on the same model",
        good and sl[0][3] == "1" and si[0][1] == "1")
    neg(st, "the other sign of the CM slope, s2 = +1", good and sl[0][5] == "1")
    # the node class of Brox's lattice is the unit-root slope modulo p.  The slope is the constant c for which the
    # Mazur-Tate sigma series sigma_c(t) is p-integral; a wrong class modulo p fails at degree p + 2.  The criterion is
    # first compared with Frobenius (ellpadics2) at good ordinary primes, then applied at multiplicative primes.
    g = run_gp(GP_SIGMA)
    if g is None or g[1]:
        rec(st, "PARI ran (sigma series)", False, g[1][:2] if g else "gp missing")
        return True
    gd = [ln.split("|") for ln in g[0] if ln.startswith("SIGG|")]
    ml = [ln.split("|") for ln in g[0] if ln.startswith("SIGM|")]
    rec(st, "node class = unit-root slope modulo p: the sigma criterion reproduces ellpadics2 modulo p at the good ordinary primes 5..23 of 37a1, and at 12 multiplicative pairs (p >= 5; Cremona curves, crucible and IR30 Frey curves) the class -x_node is the only one whose sigma series stays p-integral beyond degree p + 2",
        len(gd) == 5 and all(f[2] == "1" for f in gd) and len(ml) == 12 and all(f[4] == "1" for f in ml),
        "p, x_node: " + ", ".join("%s/%s" % (f[1], f[2]) for f in ml))
    nz = [f for f in ml if f[2] != "0"]
    neg(st, "the class +x_node (opposite sign of the node rule)", len(nz) >= 6 and all(f[5] == "1" for f in nz), "%d pairs with x_node != 0" % len(nz))
    # contact depth = slope distance at multiplicative primes.  Calibration first: at distance p^-j from the unit-root
    # slope the sigma series first fails at degree p^ceil((j+1)/2) + p^floor((j+1)/2) + 1 (compared with ellpadics2 at
    # good ordinary primes).  Then, at p^k || L, R or H of the Frey curve y^2 = x (x + L/4) (x - R/4), the slopes of
    # the two colliding two-torsion points lie at distance exactly p^-k, their midpoint at distance p^-2k, and the
    # slope of the third two-torsion point is not congruent to the unit-root slope at all.
    g = run_gp(GP_CONTACT.replace("NCASE", "11" if quick else "13"))
    if g is None or g[1]:
        rec(st, "PARI ran (contact depth)", False, g[1][:2] if g else "gp missing")
        return True
    cl = [ln.split("|") for ln in g[0] if ln.startswith("CAL|")]
    ct = [ln.split("|") for ln in g[0] if ln.startswith("CONTACT|")]
    good = len(cl) == 1 and len(ct) == 1
    rec(st, "calibration of the sigma criterion against Frobenius: on 37a1 and 11a1 at p = 5, 7 a slope at distance p^-j from the ellpadics2 slope first fails at degree p^ceil((j+1)/2) + p^floor((j+1)/2) + 1 (j = 0..3), and the slope itself passes through degree 2p^2 + 2",
        good and cl[0][1] == "1" and int(cl[0][2]) == 36, "%s cases" % (cl[0][2] if good else "?"))
    rec(st, "contact depth = slope distance at multiplicative primes: at p^k || L, R or H of a Frey curve (p = 5, 7, 17; k <= 3; crucible and pulled-back triples at r = 3 and at the first r with 17^2 | r^16 + 16) the unit-root slope is at distance exactly p^-k from the slope of each colliding two-torsion point, and at distance p^-2k from their midpoint (exactly at k = 1, at least p^-4 otherwise; p <= 7)",
        good and ct[0][1] == "1" and ct[0][2] == "1" and int(ct[0][4]) == (22 if quick else 26),
        "%s root slopes%s" % (ct[0][4] if good else "?", (", r = %s" % ct[0][5]) if good and not quick else ""))
    neg(st, "contact with the third (non-colliding) two-torsion slope", good and ct[0][3] == "1")
    # one function at all places.  G(mu) = I1/I0 is the ratio of the periods of x*omega and omega on the vanishing
    # cycle of y^2 = s (s-1) (1 + mu s); its coefficients lie in Z[1/2].  At an odd prime of R, L or H the unit-root
    # slope of the Frey curve is the p-adic value of -(R/4) G(R/L), (L/4) G(L/R), L/4 - (H/4) G(-H/L): each further
    # Taylor coefficient gains exactly one p-adic digit.  At the real place the same series is the slope of the line
    # orthogonal to the vanishing cycle, and the antiholomorphic slope exceeds it by pi/A.
    g = run_gp(GP_TAYLOR.replace("MMAX", "3" if quick else "4"))
    if g is None or g[1]:
        rec(st, "PARI ran (cusp expansions)", False, g[1][:2] if g else "gp missing")
        return True
    ty = [ln.split("|") for ln in g[0] if ln.startswith("TAYLOR|")]
    rl = [ln.split("|") for ln in g[0] if ln.startswith("REAL|")]
    good = len(ty) == 1 and len(rl) == 1
    rec(st, "one function at all places: the unit-root slope at 5 || R, L, H is the 5-adic value of -(R/4) G(R/L), (L/4) G(L/R), L/4 - (H/4) G(-H/L), G = 1/2 - mu/16 + mu^2/32 - ... the vanishing-cycle period ratio; the truncation to m terms lies at distance exactly 5^-(m+1)",
        good and ty[0][1] == "1" and ty[0][2] == "1" and int(ty[0][3]) == (9 if quick else 12), "%s truncations" % (ty[0][3] if good else "?"))
    rec(st, "the same series at the real place: on three Frey curves with R < L it equals the slope orthogonal to the vanishing cycle to 50 digits, and the antiholomorphic slope -alpha exceeds it by pi/A",
        good and rl[0][1] == "1" and rl[0][2] == "1" and rl[0][3] == "3")
    neg(st, "the opposite sign of the cusp parameter at L and at H", good and ty[0][4] == "1")
    return True


GP_TAYLOR = r"""
default(realprecision, 80);
sigser1(E, c, n) = {
  my(t = 't, x, w, z, u, h);
  x = ellformalpoint(E, n + 6, t)[1];
  w = ellformaldifferential(E, n + 6, t)[1];
  z = ellformallog(E, n + 6, t);
  u = -intformal(w * (x + c), t);
  u = u + polcoef(1/z - u, 0, t);
  h = (u - 1/z) * w;
  z * exp(intformal(h, t))
};
firstbad(sg, p, n) = { my(cf); for(d = 1, n, cf = polcoef(sg, d, 't); if(cf != 0 && valuation(cf, p) < 0, return(d))); 0 };
frey(L, R) = ellinit([1, (L-R-1)/4, 0, -L*R/16, 0]);
deg(p, j) = p^((j+2)\2) + p^((j+1)\2) + 1;
fbd(E, p, c, j) = { my(n = deg(p, j) + 1); firstbad(sigser1(E, c, n), p, n) == deg(p, j) };
Gser(M) = { my(x = 'x, I0, I1);
  I0 = sum(n = 0, M, binomial(-1/2, n)*binomial(2*n, n)/4^n * x^n) + O(x^(M+1));
  I1 = sum(n = 0, M, binomial(-1/2, n)*binomial(2*n+2, n+1)/4^(n+1) * x^n) + O(x^(M+1));
  I1/I0 };
Gtr(g, m, mu) = sum(i = 0, m - 1, polcoef(g, i) * mu^i);
{
my(g = Gser(8), p = 5, ok = 1, okg = 1, okneg = 1, nc = 0, E);
if(polcoef(g, 0) != 1/2 || polcoef(g, 1) != -1/16 || polcoef(g, 2) != 1/32 || polcoef(g, 3) != -41/2048, okg = 0);
for(i = 0, 8, if(denominator(polcoef(g, i)) != 2^valuation(denominator(polcoef(g, i)), 2), okg = 0));
E = frey(49, 80);
for(m = 1, MMAX, if(!fbd(E, p, -(80/4)*Gtr(g, m, 80/49), m + 1), ok = 0); nc++);
E = frey(65, 16);
for(m = 1, MMAX, if(!fbd(E, p, (65/4)*Gtr(g, m, 65/16), m + 1), ok = 0); nc++);
if(!fbd(E, p, (65/4)*Gtr(g, 2, -65/16), 2), okneg = 0);
E = frey(49, 16);
for(m = 1, MMAX, if(!fbd(E, p, 49/4 - (65/4)*Gtr(g, m, -65/49), m + 1), ok = 0); nc++);
if(!fbd(E, p, 49/4 - (65/4)*Gtr(g, 2, 65/49), 2), okneg = 0);
print("TAYLOR|", ok, "|", okg, "|", nc, "|", okneg);
}
{
my(g = truncate(Gser(260)), C = [[3^16, 16], [3^32 - 256, 256], [49, 16]], ok1 = 1, ok2 = 1, nc = 0, L, R, E, om, et, A, c2, cv, al);
for(i = 1, #C, L = C[i][1]; R = C[i][2]; E = frey(L, R); om = E.omega; et = E.eta;
  A = abs(imag(conj(om[1])*om[2]));
  c2 = et[2]/om[2] + E.b2/12;
  cv = -(R/4)*subst(g, 'x, R/L*1.);
  al = -E.b2/12 - et[1]/om[1] + Pi/A;
  if(abs(cv - c2) > 1e-50*max(1, abs(cv)), ok1 = 0);
  if(abs(-al - (cv + Pi/A)) > 1e-50*max(1, abs(al)), ok2 = 0);
  nc++);
print("REAL|", ok1, "|", ok2, "|", nc);
}
"""


GP_CONTACT = r"""
sigser1(E, c, n) = {
  my(t = 't, x, w, z, u, h);
  x = ellformalpoint(E, n + 6, t)[1];
  w = ellformaldifferential(E, n + 6, t)[1];
  z = ellformallog(E, n + 6, t);
  u = -intformal(w * (x + c), t);
  u = u + polcoef(1/z - u, 0, t);
  h = (u - 1/z) * w;
  z * exp(intformal(h, t))
};
firstbad(sg, p, n) = { my(cf); for(d = 1, n, cf = polcoef(sg, d, 't); if(cf != 0 && valuation(cf, p) < 0, return(d))); 0 };
frey(L, R) = ellinit([1, (L-R-1)/4, 0, -L*R/16, 0]);
deg(p, j) = p^((j+2)\2) + p^((j+1)\2) + 1;
fb(E, p, c, j) = { my(n = if(j <= 3, deg(p, j) + 1, 2*p^2 + 2), d = firstbad(sigser1(E, c, n), p, n)); if(j <= 3, d == deg(p, j), d == 0) };
{
my(ok = 1, nc = 0, E, s, c0, p);
my(CAL = [[ellinit([0,0,1,-1,0]), 5], [ellinit([0,0,1,-1,0]), 7], [ellinit([0,-1,1,-10,-20]), 5], [ellinit([0,-1,1,-10,-20]), 7]]);
for(i = 1, #CAL, E = CAL[i][1]; p = CAL[i][2];
  s = ellpadics2(E, p, 8); c0 = lift(Mod(lift(s + O(p^8)), p^8));
  if(!fb(E, p, c0, 8), ok = 0); nc++;
  for(j = 0, 3, for(u = 1, 2, if(!fb(E, p, c0 + u*p^j, j), ok = 0); nc++)));
print("CAL|", ok, "|", nc);
}
{
my(ok = 1, okmid = 1, okneg = 1, nc = 0, L, R, p, k, w, E, ca, cb, cm, cn, r17 = 0, C);
forstep(r = 3, 600, 2, if(valuation(r^16 + 16, 17) == 2, r17 = r; break));
C = [[65, 16, 5, 1, 1], [225, 16, 5, 2, 1], [125, 16, 5, 3, 1], [49, 16, 7, 2, 1], [41^3, 40^3, 5, 3, 2], [49, 16, 5, 1, 3], [9, 16, 5, 2, 3], [109, 16, 5, 3, 3], [33, 16, 7, 2, 3],
     [3^16, 16, 17, 1, 3], [3^32 - 256, 256, 17, 1, 1], [r17^16, 16, 17, 2, 3], [r17^32 - 256, 256, 17, 2, 1]];
for(i = 1, NCASE, L = C[i][1]; R = C[i][2]; p = C[i][3]; k = C[i][4]; w = C[i][5]; E = frey(L, R);
  if(valuation(if(w == 1, L, if(w == 2, R, L + R)), p) != k, ok = 0);
  if(w == 1, ca = 0; cb = L/4; cn = -R/4);
  if(w == 2, ca = 0; cb = -R/4; cn = L/4);
  if(w == 3, ca = L/4; cb = -R/4; cn = 0);
  cm = (ca + cb)/2;
  if(!fb(E, p, ca, k), ok = 0); nc++;
  if(!fb(E, p, cb, k), ok = 0); nc++;
  if(p <= 7, if(!fb(E, p, cm, 2*k), okmid = 0));
  if(!fb(E, p, cn, 0), okneg = 0));
print("CONTACT|", ok, "|", okmid, "|", okneg, "|", nc, "|", r17);
}
"""


GP_SIGMA = r"""
sigser(E, c, n) = {
  my(t = 't, x, w, z, u, h);
  x = ellformalpoint(E, n + 6, t)[1];
  w = ellformaldifferential(E, n + 6, t)[1];
  z = ellformallog(E, n + 6, t);
  u = -intformal(w * (x + c), t);
  u = u + polcoef(1/z - u, 0, t);
  h = (u - 1/z) * w;
  [z * exp(intformal(h, t)), z]
};
firstbad(sg, p, n) = { my(cf); for(d = 1, n, cf = polcoef(sg, d, 't); if(cf != 0 && valuation(cf, p) < 0, return(d))); 0 };
xnode(E, p) = {
  my(a1 = E.a1, a2 = E.a2, a3 = E.a3, a4 = E.a4, a6 = E.a6);
  for(x0 = 0, p - 1, for(y0 = 0, p - 1,
    if((y0^2 + a1*x0*y0 + a3*y0 - x0^3 - a2*x0^2 - a4*x0 - a6) % p == 0 && (2*y0 + a1*x0 + a3) % p == 0 && (a1*y0 - 3*x0^2 - 2*a2*x0 - a4) % p == 0, return(x0))));
  -1
};
classes(E, p, c0) = {
  my(n = 2*p + 2, S = sigser(E, c0, n), sg = S[1], z = S[2], q = exp(-z^2/2), v = vector(p));
  for(j = 0, p - 1, v[j+1] = firstbad(sg, p, n); sg = sg * q);
  v
};
only1(v, p) = (v[1] == 0 || v[1] > p + 2) && vecmax(vector(p-1, j, v[j+1])) == p + 2 && vecmin(vector(p-1, j, v[j+1])) == p + 2;
frey(L, R) = ellinit([1, (L-R-1)/4, 0, -L*R/16, 0]);
{
my(E = ellinit([0,0,1,-1,0]), s, c0, v, L, x0, p);
forprime(p = 5, 23, if(ellap(E, p) % p == 0, next);
  s = ellpadics2(E, p, 3); c0 = lift(Mod(lift(s + O(p)), p));
  v = classes(E, p, c0);
  print("SIGG|", p, "|", only1(v, p)));
L = [[ellinit([0,-1,1,-10,-20]), 11], [ellinit([1,0,1,4,-6]), 7], [ellinit([1,1,1,-10,-10]), 5], [ellinit([0,1,1,9,1]), 5], [ellinit([0,1,1,9,1]), 7], [ellinit([0,0,1,-1,0]), 37],
     [frey(5^16, 16), 5], [frey(7^16, 16), 7], [frey(3^16, 16), 17], [frey(41^3, 40^3), 5], [frey(41^3, 40^3), 41], [frey(3^32-256, 256), 17]];
for(i = 1, #L, E = L[i][1]; p = L[i][2];
  x0 = xnode(E, p);
  v = classes(E, p, -x0);
  print("SIGM|", p, "|", x0, "|", v[1], "|", only1(v, p), "|", if(x0 == 0, 0, v[(2*x0) % p + 1] == p + 2)));
}
"""


GP_SLOPE = r"""
default(realprecision, 60);
Eb(b) = ellinit([0, -(2+b), 0, 2*b, 0]);
{
my(okcm=1, okd=1, okder=1, nd=0, okneg=1, s0, s, b, rr);
forprime(p=5, PMAX, if(p%4!=1, next);
  s0 = ellpadics2(Eb(1), p, 12);
  if(valuation(s0+1, p) < 12, okcm=0);
  if(valuation(s0-1, p) > 0, okneg=0);
  for(k=1, 4, forstep(u=1, 3, 2, if(u%p==0, next);
     b = 1 + 2*u*p^k; s = ellpadics2(Eb(b), p, 12); nd++;
     if(valuation(s - s0, p) != k, okd=0);
     rr = (s - s0)/(b - 1);
     if(valuation(rr + 1/2, p) < k, okder=0))));
print("SLOPE|", okcm, "|", okd, "|", okder, "|", nd, "|", okneg);
}
{
my(E=Eb(1), om, et, A, al);
om = E.omega; et = E.eta; A = abs(imag(conj(om[1])*om[2]));
al = -E.b2/12 - et[1]/om[1] + Pi/A;
print("SLOPEINF|", abs(al - 1) < 1e-50);
}
"""


# ---------------------------------------------------------------------------
# A4. Brox IR30-IR32 (head de97d8c): the Hodge size on semistable Frey curves,
#     recomputed from PARI periods, and its closed form on the crucible triples
# ---------------------------------------------------------------------------
GP_HODGE = r"""
default(realprecision, 100);
Kagm(t) = Pi/(2*agm(1, sqrt(1-t)));
Eagm(t) = { my(a=1.0, b=sqrt(1-t), s=t/2, p=1.0, an, cn);
  for(n=1, 400, an=(a+b)/2; cn=(a-b)/2; b=sqrt(a*b); a=an; p*=2; s+=p/2*cn^2; if(abs(cn)<1e-95, break));
  Pi/(2*a)*(1-s) };
gg(t) = 1 - Eagm(t)/Kagm(t);
ff(t) = (gg(t) + 1 - gg(1-t))/2;
ww(t) = Pi/(4*Kagm(t)*Kagm(1-t));
radi(n) = { my(f=factor(abs(n))); prod(i=1,#f~,f[i,1]) };
radv(v) = prod(i=1,#v,radi(v[i]));
hint(v) = for(i=1,#v, addprimes(factor(abs(v[i]))[,1]~));
kap(l) = { my(g0=gg(1/2), fp=1/2 + 2*(g0-1/2)^2); (l*fp-1)/(2*ww(1/2)) };
frey(L,R) = ellinit([1,(L-R-1)/4,0,-L*R/16,0]);
alphaP(E,L,R) = { my(om=E.omega, et=E.eta, A=abs(imag(conj(om[1])*om[2])));
  [-(L-R)/12 - real(et[1]/om[1]) + Pi/A, A] };
node(L,R,p) = { my(a2=(L-R-1)/4, a4=-L*R/16, x, y);
  if(p==2, x=Mod(0,2); y=Mod(0,2), x=if((L*R)%p==0, Mod(0,p), Mod(-L,p)/4); y=-x/2);
  if(y^2+x*y-x^3-a2*x^2-a4*x != 0 || y-3*x^2-2*a2*x-a4 != 0 || 2*y+x != 0, return(-1));
  lift(x) };
sizeU(L,R) = { my(E=frey(L,R), v=alphaP(E,L,R), al=v[1], A=v[2], N=ellglobalred(E)[1], P=factor(N)[,1]~, r=Mod(0,1), ok=1, xn, m, d);
  for(i=1,#P, xn=node(L,R,P[i]); if(xn<0, ok=0; xn=0); r=chinese(r, Mod(-xn,P[i])));
  r=lift(r); m=r+N*round((-al-r)/N);
  d=vecmin([abs(al+m), abs(al+m-N), abs(al+m+N)]);
  if(abs(al+m-N)<abs(al+m), m=m-N); if(abs(al+m+N)<abs(al+m), m=m+N);
  [A/Pi*d, N, r, m, al, A, d/N, ok] };
closed(L,R,md,rr) = { my(H=L+R, t=L/H, k0=if(md==1, 0, lift(Mod(L,md)/Mod(rr,md))), x=ff(t)*H/rr, kk);
  kk = k0 + md*round((x-k0)/md);
  [vecmin([abs(x-kk), abs(x-kk-md), abs(x-kk+md)])*rr/H/ww(t), k0, H/rr] };
{ my(T=[[3^16,16],[625,112],[96,7],[41^3,40^3],[3^32-256,256],[7^4,2^7*11]]);
  for(i=1,#T, my(L=T[i][1], R=T[i][2], H=L+R, t=L/H, E=frey(L,R), v=alphaP(E,L,R));
   print("NORM|",L,"|",R,"|",abs(v[1]-(ff(t)*H-L)/4)<1e-70*H,"|",abs(v[2]-16*Kagm(t)*Kagm(1-t)/H)<1e-70*v[2])); }
fam(l,n) = { my(D=l^n, A=(D-1)/2, B=(D+1)/2, L=B^l, R=A^l, H=L+R, C=H/D, t=L/H, E=frey(L,R), v=alphaP(E,L,R), m0=L-B*C);
  [D*abs(ff(t)-B/D)/ww(t), D*v[2]/Pi*abs(v[1]+m0/4), -log(v[2])/2-l/2*log(D), D*abs(gg(t)-B/D)/ww(t)] };
{ my(F=[[3,4],[3,12],[3,20],[3,28],[3,36],[5,4],[5,8],[7,4]]);
  for(i=1,#F, my(l=F[i][1], n=F[i][2], v=fam(l,n), k=kap(l), D=l^n);
   print("FAM|",l,"|",n,"|",v[1],"|",abs(v[1]-v[2])<1e-60,"|",abs(v[1]-k)*D^2,"|",(v[3]+log(2^(l+3)*Kagm(1/2)^2)/2)*D,"|",k,"|",v[4],"|",log(v[1]/D)+2/l*(v[3]+l/2*log(D))-(log(k)-log(2^(l+3)*Kagm(1/2)^2)/l))); }
{ my(M=MINLIST, k3=kap(3));
  for(i=1,#M, my(n=M[i][1], g=M[i][2], D=3^n, A=(D-g)/2, B=(D+g)/2, L=B^3, R=A^3, H=L+R, C=H/D, v, x=g/D*1., s, hF);
   hint([A,B,C]); v=sizeU(L,R); s=log(v[1]); hF=-log(v[6])/2;
   print("MIN|",n,"|",g,"|",v[2]==radv([A,B,C]),"|",v[8],"|",v[4]==g*A*B/4,"|",v[3]==(g*A*B/4)%v[2],"|",(v[1]-k3*x)/x^3,"|",v[7],"|",abs(s-(log(v[2])+log(v[7])-2*hF-log(Pi)))<1e-60,"|",(v[3]+g*A*B/4)%v[2]!=0,"|",4*C==D^2+3*g^2,"|",s/hF)); }
{ forstep(r=3, RDIR, 2, my(L=r^16, R=16, H=L+R, t=L/H, v, c, c1, rr, Q);
   hint([r,H]); rr=radv([r,H]); v=sizeU(L,R); c=closed(L,R,4,rr); c1=closed(L,R,1,rr); Q=H/rr;
   print("CRU|D|",r,"|",v[2]==rr && v[2]%2==1,"|",v[8],"|",abs(v[1]-c[1])<1e-60*v[1],"|",abs(c1[1]-v[1])>1e-6*v[1],"|",Q<=1,"|",v[1]>=(1/Q-ff(t))/ww(t)*(1-1e-60),"|",v[1]<=2/Q/ww(t)*(1+1e-60),"|",log(v[1]),"|",log(H/radi(H)),"|",log(radi(r)),"|",-log(ww(t)),"|",(1-ff(t))/ww(t))); }
{ forstep(r=3, RPUL, 2, my(L=r^32-256, R=256, H=L+R, t=L/H, P=[r^4-2,r^4+2,r^8+4,r^16+16], v, c, c1, rr, Q, rho);
   hint(concat(P,[r])); rho=radv(P); rr=rho*radi(r); v=sizeU(L,R); c=closed(L,R,8,rr); c1=closed(L,R,1,rr); Q=H/rr;
   print("CRU|P|",r,"|",v[2]==2*rr,"|",v[8],"|",abs(v[1]-c[1])<1e-60*v[1],"|",abs(c1[1]-v[1])>1e-6*v[1],"|",Q<=1,"|",v[1]>=(1/Q-ff(t))/ww(t)*(1-1e-60),"|",v[1]<=4/Q/ww(t)*(1+1e-60),"|",log(v[1]),"|",log(L/rho),"|",log(radi(r)),"|",-log(ww(t)),"|",(1-ff(t))/ww(t))); }
"""


def stage_hodge(quick):
    st = "A4-IR30"
    # exact model identities of IR30 sections 1 and 4: D = l^n, A = (D-1)/2, B = (D+1)/2, L = B^l, R = A^l
    ok = True
    cnt = 0
    for l in (3, 5, 7, 11, 13):
        for n in range(4, 41, 4):
            D = l ** n
            A, B = (D - 1) // 2, (D + 1) // 2
            L, R = B ** l, A ** l
            H = L + R
            C, rem = divmod(H, D)
            m0 = L - B * C
            good = (rem == 0 and A % 8 == 0 and B % 4 == 1 and gcd(A, B) == 1 and gcd(C, A * B) == 1 and val(C, l) == 1
                    and m0 % (A * B) == 0 and m0 % 8 == 0 and (m0 - L) % C == 0 and Fr(L - m0, H) == Fr(B, D)
                    and (L * R) % 16 == 0 and (L - R) % 4 == 1 and gcd(L * L + L * R + R * R, L * R * H) == 1)
            if l == 3:
                good = good and m0 == A * B and 4 * C == D * D + 3
                if n % 8 == 4:
                    good = good and D % 32 == 17 and val(A, 2) == 3
            ok = ok and good
            cnt += 1
    rec(st, "IR30 model: H = D C, v_l(C) = 1, coprime invariants, and the raw coefficient m0 = L - B C is divisible by 8 A B with m0 = L mod C, so the shadow is B/D", ok, "%d cases" % cnt)
    okc = True
    for j, n in ((1, 60), (2, 3700)):
        okc = okc and n % 8 == 4 and n % 5 ** j == 0 and (2 * n - 1) % 7 ** j == 0
        D = 3 ** n
        A, B, C = (D - 1) // 2, (D + 1) // 2, (D * D + 3) // 4
        lev = []
        for i in range(1, j + 1):
            q1 = (3 ** (5 ** i) - 1) // (3 ** (5 ** (i - 1)) - 1)
            q2 = (3 ** (4 * 5 ** i) + 1) // (3 ** (4 * 5 ** (i - 1)) + 1)
            q3 = (3 ** (7 ** i) + 1) // (3 ** (7 ** (i - 1)) + 1)
            okc = okc and min(q1, q2, q3) > 1 and q1 % 2 == q2 % 2 == q3 % 2 == 1 and q1 % 5 and q2 % 5 and q3 % 7
            okc = okc and A % q1 == 0 and B % q2 == 0 and C % q3 == 0
            lev.append((q1, q2, q3))
        if j == 2:
            okc = okc and all(gcd(lev[0][k], lev[1][k]) == 1 for k in range(3))
    rec(st, "IR30 section 3: for n = 60 and n = 3700 the three cyclotomic ratios at each level divide A, B and C, are odd, prime to 5, 5, 7, and coprime across levels", bool(okc))
    minlist = "[[4,1],[12,1],[6,41],[8,113],[8,145]]" if quick else "[[4,1],[12,1],[20,1],[28,1],[36,1],[6,41],[8,113],[8,145],[10,281]]"
    res = run_gp(GP_HODGE.replace("MINLIST", minlist).replace("RDIR", "15" if quick else "31").replace("RPUL", "11" if quick else "21"))
    if res is None:
        rec(st, "PARI/GP available", False)
        return
    lines, bad = res
    rec(st, "PARI stage ran without errors", not bad, bad[:2])
    T = {}
    for ln in lines:
        f = ln.split("|")
        T.setdefault(f[0], []).append(f[1:])
    nm = T.get("NORM", [])
    rec(st, "metric normalization: on six Frey triples the Hodge coefficient from PARI periods and quasi-periods equals (f(t) H - L)/4 and the covolume equals 16 K(t) K(1-t) / H",
        len(nm) == 6 and all(x[2] == "1" and x[3] == "1" for x in nm), len(nm))
    fm = T.get("FAM", [])
    ok3 = len(fm) == 8
    lims = []
    for x in fm:
        l, n = int(x[0]), int(x[1])
        ds, same, dev, hdev, k, defect = gf(x[2]), x[3] == "1", gf(x[4]), gf(x[5]), gf(x[6]), gf(x[8])
        ok3 = ok3 and same and dev < l ** 3 and abs(hdev) < 1.0 and abs(defect) < 2.0 / l ** n
        if l == 3:
            ok3 = ok3 and 1.6 < ds < 1.8
        lims.append("%d:%.6f" % (l, k))
    rec(st, "IR30 (1) and section 4: D S_lift -> kappa_l = (l f'(1/2) - 1)/(2 w(1/2)) with error O(D^-2), h_F = (l/2) log D - (1/2) log(2^(l+3) K(1/2)^2) + O(1/D), hence s <= -(2/l) h_F + const on the family (l = 3, 5, 7)",
        ok3, sorted(set(lims)))
    neg(st, "omitting the conjugate period (g in place of f) moves D S_lift outside the interval (1.6, 1.8)", len(fm) == 8 and all(gf(x[7]) > 50 for x in fm))
    mn = T.get("MIN", [])
    okm = len(mn) == (5 if quick else 9)
    coef = []
    for x in mn:
        okm = okm and all(x[i] == "1" for i in (2, 3, 4, 5, 8, 10)) and abs(gf(x[6]) + 4.63) < 0.05
        coef.append("%s/%s:%.3f" % (x[0], x[1], gf(x[11])))
    rec(st, "exact minimum over the node lattice (PARI conductor, nodes checked singular): N = rad(ABC), the class is g A B / 4, the lift of IR30 (g = 1) and IR31 (g > 1) is the minimizer, e^s = kappa g/D - 4.63 (g/D)^3, and s = log N + log d_E - 2 h_F - log pi",
        okm, coef)
    neg(st, "the opposite sign of the node class is not the class of the lift", len(mn) > 0 and all(x[9] == "1" for x in mn))
    cr = T.get("CRU", [])
    nd = [x for x in cr if x[0] == "D"]
    npb = [x for x in cr if x[0] == "P"]
    okd = len(nd) == (7 if quick else 15) and all(all(x[i] == "1" for i in (2, 3, 4, 7, 8)) for x in nd)
    okp = len(npb) == (5 if quick else 10) and all(all(x[i] == "1" for i in (2, 3, 4, 8)) and (x[6] == "0" or x[7] == "1") for x in npb)
    rec(st, "crucible (16, r^16, c): good reduction at 2, N = rad(r) rad(c), and e^s = (4 K K'/pi) min |f(t) - k rad(r) rad(c)/c| over k = c-inverse class mod 4",
        okd, "%d curves" % len(nd))
    rec(st, "pulled-back crucible (256, r^32 - 256, r^32): N = 2 rad(r) rad(r^32 - 256), and e^s = (4 K K'/pi) min |f(t) - k N/(2 r^32)| over the class mod 8; s <= log(4 rad(r)/w) - W with equality up to the residue distance",
        okp, "%d curves" % len(npb))
    neg(st, "dropping the dyadic congruence changes the minimum on every crucible curve", len(cr) > 0 and all(x[5] == "1" for x in cr))
    # readout: s - (log rad(r) - W + log(1/w)) lies in (-inf, log(md/2)] and is >= log(1 - f Q) when Q <= 1
    okr = True
    spread = []
    for x in cr:
        s, W, lr, lw = gf(x[9]), gf(x[10]), gf(x[11]), gf(x[12])
        md = 4 if x[0] == "D" else 8
        dev = s - (lr - W + lw)
        okr = okr and dev <= log(md / 2.0) + 1e-9
        if x[6] == "1":
            okr = okr and gf(x[9]) >= log(gf(x[13])) - 1e-9 and 0.99 < gf(x[13]) < 1.01
        spread.append(dev)
    rec(st, "readout: s(U_E) = log rad(r) - W + log(4 K K'/pi) + log dist, with dist <= 2 (direct) or 4 (pulled back), and e^s >= (1 - f(t))/w(t) = 1 + o(1) whenever the conductor part is at least H",
        okr and len(spread) > 0, "dev in [%.3f, %.3f]" % (min(spread), max(spread)) if spread else "")
    rec(st, "exponent bookkeeping: a lower size bound at delta gives W <= (1 + 16 delta) log r, the needed 2 is delta = 1/16, and delta = 2/3 gives 35/3 and xi = 29/48",
        1 + 16 * Fr(1, 16) == 2 and 1 + 16 * Fr(2, 3) == Fr(35, 3) and Fr(2, 3) - Fr(1, 16) == Fr(29, 48) and Fr(2) / (2 - Fr(2, 3)) == Fr(3, 2))


def stage_bn06(quick):
    """Finite check of the Bernoulli statement behind IR28/IR29 (no density claim is tested)."""
    st = "A5-BN06"
    P = 1500 if quick else 4000
    zeros = {}
    bad3 = bad5 = 0
    np_ = 0
    for p in primes_upto(P):
        if p < 17:
            continue
        np_ += 1
        p2 = p * p
        z = []
        for j in (5, 7, 9, 11, 13):
            k = p - j
            s = sum(pow(a, k, p2) for a in range(1, p)) % p2
            if s % p:
                rec(st, "power-sum congruence", False, (p, j))
                return
            if (s // p) % p == 0:
                z.append(j)
        if z:
            zeros[p] = z
        bad3 += all(j in z for j in (5, 7, 9))
        bad5 += len(z) == 5
    rec(st, "for every prime 17 <= p <= %d at least one of B_(p-5), B_(p-7), B_(p-9) is nonzero mod p (and so one of the five through B_(p-13))" % P,
        bad3 == 0 and bad5 == 0, "%d primes; zeros at %s" % (np_, sorted(zeros.items())[:8]))
    rec(st, "the test detects the classical irregular pairs (37, 32) and (67, 58)", zeros.get(37) == [5] and zeros.get(67) == [9])


def stage_sc2(quick):
    """Finite checks on Brox SC2.2 and SC3 section 6 (head fe8ccba): iterates of f(z) = (z-1)(z+1)^3/(2z-1)^3; normalization losses."""
    st = "A6-SC2"

    def icbrt(n):
        s = -1 if n < 0 else 1
        n = abs(n)
        if n == 0:
            return 0
        x = 1 << ((n.bit_length() + 2) // 3)
        while True:
            y = (2 * x + n // (x * x)) // 3
            if y >= x:
                break
            x = y
        return s * x if x ** 3 == n else None

    def pfac(n):
        n = abs(n)
        out = set()
        d = 2
        while d * d <= n:
            if n % d == 0:
                out.add(d)
                while n % d == 0:
                    n //= d
            d += 1 if d == 2 else 2
        if n > 1:
            out.add(n)
        return out

    ok = all(Fr((z - 1) * (z + 1) ** 3, (2 * z - 1) ** 3) - 1 == Fr(z * (z - 2) ** 3, (2 * z - 1) ** 3) for z in (Fr(a, b) for a in range(-9, 10) for b in (1, 3, 5, 7)))
    okh = True
    okd = True
    worst = 0.0
    ncase = 0
    tmax = 25 if quick else 40
    for t in range(3, 61):
        A, B, C = t, 1, t - 1
        primes = pfac(t) | pfac(t - 1)
        for r in (1, 2, 3):
            if r <= 2:
                primes |= pfac(A + B) | pfac(2 * A - B) | pfac(A - 2 * B)
            A, B, C = C * (A + B) ** 3, B * (2 * A - B) ** 3, A * (A - 2 * B) ** 3
            if 0 in (A, B, C):
                break
            d = 4 ** r
            ua = [q for q in (t, t - 1) if A % q == 0 and icbrt(A // q) is not None]
            uc = [q for q in (t, t - 1) if C % q == 0 and icbrt(C // q) is not None]
            ok = ok and A - B == C and icbrt(B) is not None and any(qa != qc for qa in ua for qc in uc)
            g = gcd(A, B)
            okh = okh and log(max(abs(A), abs(B)) // g) >= d * log(t) - (d - 1) / 3.0 * log(27 * 256) - 1e-9
            if r > 2 or t > tmax:
                continue
            ords = [(p, val(A, p) - val(B, p), val(C, p) - val(B, p)) for p in sorted(primes)]
            ords = [(p, ox, oy) for p, ox, oy in ords if ox or oy]
            bound = (2 * d + 4) / 3.0 * log(t) + 2 * (d - 1) / 3.0 * log(3)
            for N in (2, 3, 4, 5, 6, 7, 8, 9, 12):
                best = 0.0
                for i in range(N):
                    for j in range(N):
                        tot = 0.0
                        for p, ox, oy in ords:
                            s = Fr(i * ox + j * oy, N)
                            tot += float(-(-s.numerator // s.denominator) - s) * log(p)
                        best = max(best, tot)
                ncase += 1
                okd = okd and best <= bound + 1e-9
                worst = max(worst, best / bound)
    rec(st, "SC2.2 recursion: A' = (A-B)(A+B)^3, B' = B(2A-B)^3, A'-B' = A(A-2B)^3; the iterates are t, t-1 times cubes over a cube (r <= 3, 3 <= t <= 60), and h(f^r(t)) >= 4^r log t - ((4^r-1)/3) log 6912",
        ok and okh)
    rec(st, "SC2.2 character bound: max over (i, j) of D_ij <= ((2d+4)/3) log t + (2(d-1)/3) log 3 for d = 4, 16 (a Kummer character sees at most two of the three boundary points)",
        okd and ncase > 100, "%d (t, r, N) cases; largest ratio %.4f" % (ncase, worst))
    # SC3 section 6: at a point of contact order k the normalization of the division order loses k - ceil(jk/N) on the
    # character j.  Summed over the nontrivial characters this is the index of the Kummer order in its normalization,
    # and at N = 8 and N = 2 it is the pair of exponents of the SI loss (b(k) on c, floor(k/2) on the numerator).
    okk = True
    nk = 0
    for N in range(2, 65):
        for k in range(1, 401):
            tot = sum(k - (-((-j * k) // N)) for j in range(1, N))
            okk = okk and tot == sum((i * k) // N for i in range(1, N)) and 2 * tot == (N - 1) * k - N + gcd(N, k)
            nk += 1
    ok8 = all(Fr(sum(k - (-((-j * k) // 8)) for j in range(1, 8)), 4) == Fr(7 * k, 8) - 1 + Fr(gcd(8, k), 8) for k in range(1, 401))
    ok2 = all(k - (-((-k) // 2)) == k // 2 for k in range(1, 401))
    ok1 = all(k - (-((-k) // N)) == k - 1 for N in range(2, 65) for k in range(1, N))
    rec(st, "SC3 section 6 dictionary: sum over j = 1..N-1 of (k - ceil(jk/N)) = sum of floor(ik/N) = ((N-1)k - N + gcd(N,k))/2; at N = 8 it is 4 (7k/8 - 1 + gcd(8,k)/8), at N = 2 it is floor(k/2), and at j = 1, k < N it is k - 1",
        okk and ok8 and ok2 and ok1, "%d (N, k) pairs" % nk)


# ---------------------------------------------------------------------------
# A7. Brox IR38 (head 31134a4): Gaussian lifts.  Exact model through an own recurrence, the published sizes through
#     the AGM instead of the supplied series enclosures, and own instances at other shapes and exponents
# ---------------------------------------------------------------------------
GP_IR38 = r"""
default(realprecision, 100);
Kagm(t) = Pi/(2*agm(1, sqrt(1-t)));
Eagm(t) = { my(a=1.0, b=sqrt(1-t), s=t/2, p=1.0, an, cn);
  for(n=1, 400, an=(a+b)/2; cn=(a-b)/2; b=sqrt(a*b); a=an; p*=2; s+=p/2*cn^2; if(abs(cn)<1e-95, break));
  Pi/(2*a)*(1-s) };
gg(t) = 1 - Eagm(t)/Kagm(t);
ff(t) = (gg(t) + 1 - gg(1-t))/2;
ww(t) = Pi/(4*Kagm(t)*Kagm(1-t));
pr(x) = precision(x*1., 19);
gm(a, b, r) = { my(A = a^r, B = b^r, D = (A^2+B^2)/2, W = ((A^2-B^2)/2 + I*A*B)^r, Y = real(W), X = imag(W));
  [A, B, D, X, Y, X^2, Y^2, D^(2*r), B*(X/A)*Y, X^2 - B*(X/A)*Y] };
radin(n, m) = { my(g); n = abs(n); while((g = gcd(n, m)) > 1, n /= g); n == 1 };
exact(v, r, P, J, n) = { my(A=v[1], B=v[2], D=v[3], X=v[4], Y=v[5], L=v[6], R=v[7], H=v[8], m0=v[9], u=v[10], ok);
  ok = (L + R == H) && gcd(L, R) == 1 && valuation(R, 2) == 8 && L % 8 == 1 && valuation(R, 3) == 2 && valuation(R, 5) == 2 && gcd(L*H, 30) == 1
    && (L*R) % 16 == 0 && (L - R) % 4 == 1 && gcd(L^2 + L*R + R^2, L*R*H) == 1
    && m0 % 8 == 0 && radin(X, m0) && radin(Y, m0) && gcd(u, H) == D && gcd(H - u, H) == D && valuation(X, P) == n*r + 1 && valuation(m0, P) == 1;
  forprime(q = 7, J, ok = ok && (L*R*H) % q != 0);
  ok };
Fb(be, r) = { my(x = be^r, th = atan(x), s = sin(2*r*th), c = cos(2*r*th), t = s^2); ff(t) - t + x*s*c };
inst(a, b, r, M) = { my(v = gm(a, b, r), L = v[6], H = v[8], u = v[10], t = L/H*1., z = u/H*1., S = abs(ff(t) - z)/ww(t), be = b/a*1., d = 4*M/a, xi, e = 1e-40, Fp, tx, Sp);
  if(Fb(be - d, r)*Fb(be + d, r) > 0, return([S, a*S, 99, 99, t, abs(ff(t) - 2*t + z)/ww(t), 1]));
  xi = solve(x = be - d, be + d, Fb(x, r)); Fp = (Fb(xi + e, r) - Fb(xi - e, r))/(2*e); tx = sin(2*r*atan(xi^r))^2; Sp = abs(Fp)*abs(be - xi)/ww(tx);
  [S, a*S, (b - a*xi)/M, S/Sp - 1, t, abs(ff(t) - 2*t + z)/ww(t), Fp] };
cls(a, r, P, J) = { my(c = chinese([Mod(17*a, 32), Mod(a + 3, 9), Mod(a + 5, 25), Mod(1, P)]), x, w, cc);
  forprime(q = 7, J, cc = 0; for(j = 1, q - 1, x = Mod(j, q)^r; w = Mod(1 + x*'y, 'y^2 + 1)^(2*r);
     if(cc == 0 && x*(1 + x^2)*polcoef(lift(w), 0)*polcoef(lift(w), 1) != 0, cc = j)); c = chinese(c, Mod(a*cc, q)));
  c };
zeros(r, lo, hi, st) = { my(Z = List(), f0 = Fb(lo, r), f1, x0 = lo);
  forstep(x = lo + st, hi, st, f1 = Fb(x, r); if(f0*f1 < 0, listput(Z, solve(y = x0, x, Fb(y, r)))); f0 = f1; x0 = x);
  Vec(Z) };
own(P, r, J, n, xi) = { my(a = P^n, c = cls(a, r, P, J), M = c.mod, b = lift(c) + M*round((a*xi - lift(c))/M), v = gm(a, b, r), w = inst(a, b, r, M), h = log(v[8]), tx = sin(2*r*atan(xi^r))^2);
  print("OWN|", P, "|", r, "|", n, "|", exact(v, r, P, J, n), "|", pr(w[3]), "|", pr(w[2]/(M/2)/(abs(w[7])/ww(tx))), "|", pr(log(w[1])/h), "|", pr((2*n*r + 2)*log(P)/h), "|", #digits(v[8]), "|", pr(w[5])) };
{ my(P = 7, r = 7, M = 32*9*25*7, T = [[18, 1454194052992129], [22, 3491519921098338529], [26, 8383139330556953221729]]);
  for(i = 1, #T, my(n = T[i][1], b = T[i][2], a = P^n, c = cls(a, r, P, 5), v = gm(a, b, r), w = inst(a, b, r, M));
    print("PUB|", n, "|", lift(c) == b % M && c.mod == M, "|", exact(v, r, P, 5, n), "|", floor(w[2]), "|", pr(w[3]), "|", pr(w[4]), "|", pr(w[5]), "|", pr(w[6]))) }
{ my(Z = zeros(7, 2/5, 8/5, 1/500)); print("NZ|7|", #Z); foreach(Z7LIST, j, foreach(N7LIST, n, own(7, 7, 5, n, Z[j]))) }
{ my(Z = zeros(11, 1/2, 3/2, 1/1000)); print("NZ|11|", #Z); foreach(Z11LIST, j, foreach(N11LIST, n, own(11, 11, 7, n, Z[j]))) }
BLOCK13
{ my(e = 1e-40, mx = 0, mn = 1); foreach([1/100, 1/10, 1/4, 1/2, 3/4, 9/10, 99/100], t, my(fp = (ff(t + e) - ff(t - e))/(2*e), id = 1/2 + ((ff(t) - t)^2 + ww(t)^2)/(2*t*(1 - t)));
    mx = max(mx, abs(fp - id)); mn = min(mn, 1/4 - (ff(t) - 1/2)^2 - ww(t)^2)); print("DER|", pr(mx), "|", pr(mn)) }
"""
GP_IR38_13 = "{ my(Z = zeros(13, 1/2, 3/2, 1/1000)); print(\"NZ|13|\", #Z); own(13, 13, 11, 8, Z[1]) }"


def gauss_power(A, B, m):
    """(A + iB)^m from the recurrence z_(j+1) = 2 A z_j - (A^2 + B^2) z_(j-1)."""
    n2 = A * A + B * B
    r0, i0, r1, i1 = 1, 0, A, B
    for _ in range(m - 1):
        r0, i0, r1, i1 = r1, i1, 2 * A * r1 - n2 * r0, 2 * A * i1 - n2 * i0
    return r1, i1


def rad_divides(n, m):
    """every prime of n divides m"""
    n = abs(n)
    g = gcd(n, m)
    while g > 1:
        n //= g
        g = gcd(n, m)
    return n == 1


def ir38_class(a, r, P, J):
    """the congruence class of b in IR38 section 1 (least admissible residue at each prime 7 <= q <= J)"""
    cond = [(17 * a, 32), (a + 3, 9), (a + 5, 25), (1, P)]
    for q in primes_upto(J):
        if q < 7:
            continue
        for c in range(1, q):
            x = pow(c, r, q)
            re, im = 1, 0
            for _ in range(2 * r):
                re, im = (re - x * im) % q, (im + x * re) % q
            if (x * (1 + x * x) * re * im) % q:
                cond.append((a * c, q))
                break
        else:
            return None
    b, M = 0, 1
    for v, m in cond:
        b += M * (((v - b) * pow(M, -1, m)) % m)
        M *= m
    return b % M, M


def ir38_exact(a, b, r, P, J):
    k = 2 * r
    A, B = a ** r, b ** r
    if A % 2 == 0 or B % 2 == 0:
        return False
    D = (A * A + B * B) // 2
    re, im = gauss_power(A, B, k)
    if re % 2 ** r or im % 2 ** r or im % A:
        return False
    Y, X = re // 2 ** r, im // 2 ** r
    L, R, H = X * X, Y * Y, D ** k
    m0 = B * (X // A) * Y
    u = L - m0
    ok = L + R == H and gcd(L, R) == 1
    ok = ok and val(R, 2) == 8 and L % 8 == 1 and val(R, 3) == 2 and val(R, 5) == 2 and gcd(L * H, 30) == 1
    ok = ok and (L * R) % 16 == 0 and (L - R) % 4 == 1 and gcd(L * L + L * R + R * R, L * R * H) == 1
    ok = ok and m0 % 8 == 0 and rad_divides(X, m0) and m0 % Y == 0 and gcd(u, H) == D and gcd(H - u, H) == D
    ok = ok and val(X, P) == val(A, P) + 1 and val(m0, P) == 1
    return ok and all((L * R * H) % q for q in primes_upto(J) if q >= 7)


def stage_ir38(quick):
    st = "A7-IR38"
    pub = ((18, 1454194052992129), (22, 3491519921098338529), (26, 8383139330556953221729))
    okp = True
    for n, b in pub:
        a = 7 ** n
        c = ir38_class(a, 7, 7, 5)
        okp = okp and c is not None and c[1] == 50400 and b % c[1] == c[0] and ir38_exact(a, b, 7, 7, 5)
    grid = 0
    okg = True
    for J, P in ((5, 7), (7, 11), (11, 13)):
        for n in (2, +4):
            a = P ** n
            c = ir38_class(a, P, P, J)
            if c is None:
                okg = False
                continue
            for i in range(3):
                okg = okg and ir38_exact(a, c[0] + i * c[1], P, P, J)
                grid += 1
    if not quick:
        c = ir38_class(7, 77, 7, 5)
        okg = okg and c is not None and ir38_exact(7, c[0], 77, 7, 5)
        grid += 1
    rec(st, "IR38 model, exact, with the Gaussian power from an own two-term recurrence: L + R = H with coprime gaps, v_2, v_3, v_5 of LRH equal to 8, 2, 2, the minimal Frey model is semistable, the lift m0 = (B/A) X Y lies in the node class (8 | m0, every prime of LR divides m0, L - m0 vanishes at every prime of H), and the shadow (L - m0)/H has reduced denominator D^(k-1)",
        okp and okg, "3 published pairs in their class mod 50400 and %d grid instances" % grid)
    z7, n7, z11, n11 = ("[1, 4]", "[12, 20]", "[1]", "[8]") if quick else ("[1, 2, 4, 5]", "[12, 20, 30, 40]", "[1, 2]", "[8, 14]")
    res = run_gp(GP_IR38.replace("Z7LIST", z7).replace("N7LIST", n7).replace("Z11LIST", z11).replace("N11LIST", n11).replace("BLOCK13", "" if quick else GP_IR38_13))
    if res is None:
        rec(st, "PARI/GP available", False)
        return
    lines, bad = res
    rec(st, "PARI stage ran without errors", not bad, bad[:2])
    T = {}
    for ln in lines:
        f = ln.split("|")
        T.setdefault(f[0], []).append(f[1:])
    pb = T.get("PUB", [])
    want = {"18": 5601263, "22": 6492751, "26": 13796246}
    okb = len(pb) == 3 and all(x[1] == "1" and x[2] == "1" and int(x[3]) == want.get(x[0]) and abs(gf(x[4])) < 3 and abs(gf(x[5])) < 1e-8 and abs(gf(x[6]) - 0.1046911753) < 1e-8 for x in pb)
    rec(st, "IR38 published sizes by an independent method (AGM in place of the supplied rational series enclosures): floor(a S_lift) = 5601263, 6492751, 13796246 at n = 18, 22, 26; each pair lies within three class steps of one exact zero of f(t) - z (shape 0.1046911753...), and S_lift is linear in the distance from it",
        okb, ["%s:%s" % (x[0], x[3]) for x in pb])
    neg(st, "the lift with the opposite sign of the shadow correction is not small on the published pairs", len(pb) == 3 and all(gf(x[7]) > 1 for x in pb))
    ow = T.get("OWN", [])
    nz = dict((x[0], int(x[1])) for x in T.get("NZ", []))
    oko = len(ow) == (5 if quick else 21) and nz.get("7") == 13 and nz.get("11") == 21
    for x in ow:
        oko = oko and x[3] == "1" and abs(gf(x[4])) <= 0.5 + 1e-9 and 0 < gf(x[5]) <= 1.001 and gf(x[6]) < 0 and abs(gf(x[7]) * 2 * int(x[1]) - 1) < 0.02
    shapes = sorted(set(round(gf(x[9]), 2) for x in ow if x[1] == "7"))
    rates = [gf(x[6]) for x in ow]
    rec(st, "IR38 own instances (r = 7 at several zeros, r = 11, and r = 13 in the full run): the class member nearest to a xi passes the exact model tests, a S_lift <= (M/2) |F'(xi)| / w(t), so log S_lift = -log a + O(1), and the deepest fixed prime carries the share 1/(2r) of log H within two percent",
        oko and len(shapes) == (2 if quick else 4),
        "shapes %s; log S / log H in [%.5f, %.5f]; H up to %d digits" % (shapes, min(rates), max(rates), max(int(x[8]) for x in ow)) if ow else "")
    dr = T.get("DER", [])
    rec(st, "IR38 (8): f' = 1/2 + ((f - t)^2 + w^2)/(2 t (1 - t)) at seven points, and (f - 1/2)^2 + w^2 < 1/4 there, which makes (f - t)/sqrt(t (1 - t)) strictly decreasing",
        len(dr) == 1 and gf(dr[0][0]) < 1e-60 and gf(dr[0][1]) > 0)



# ---------------------------------------------------------------------------
# D / ext. external trees
# ---------------------------------------------------------------------------
EXT_TREES = {"brox": "brox_eaa630c", "brox2": "brox_de97d8c", "brox3": "brox_0045463", "brox4": "brox_31134a4", "rain1": "rain1_f9de83e", "rnml": "rnml_672e58b", "cghart": "cghart_806f535"}
STMT_SHA = {"ZilberPinkConjecture.lean": "5f195ecbe9696f46b7e5f3d3a29296116d61c6ecaa4e0591ff724a464e274749",
            "ZilberPinkHeights.lean": "0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66"}
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+([A-Za-z_][A-Za-z0-9_.₀-₟']*)")


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def lean_decls(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    ds = [(m.group(2), i) for i, ln in enumerate(lines) for m in [DECL.match(ln)] if m]
    out = {}
    for k, (name, start) in enumerate(ds):
        end = ds[k + 1][1] if k + 1 < len(ds) else len(lines)
        out.setdefault(name, "\n".join(lines[start:end]))
    return out, "\n".join(lines)


def stage_cghart(ext, root):
    st = "D-cghart"
    base = os.path.join(ext, EXT_TREES["cghart"])
    wd = os.path.join(base, "Reductions", "HigherDim", "ZilberPinkWellDefined.lean")
    zp = os.path.join(base, "Reductions", "HigherDim", "ZilberPink.lean")
    if not os.path.isfile(wd):
        rec(st, "pinned cghart tree present", False)
        return
    okh = all(sha(os.path.join(base, "StatementsOnly", k)) == v for k, v in STMT_SHA.items())
    rec(st, "both Zilber-Pink statement files have the recorded SHA-256", okh)
    tc = open(os.path.join(base, "lean-toolchain"), encoding="utf-8").read().strip()
    rec(st, "upstream toolchain is Lean 4.36.0 (the register is on 4.34.1, so a port must be re-elaborated)", tc.endswith("v4.36.0"), tc)
    d1, t1 = lean_decls(wd)
    d2, t2 = lean_decls(zp)
    alld = dict(d2)
    alld.update(d1)
    body = d1.get("orbit_subvariety_of_zilberPinkHeights", "")
    sig = re.sub(r"\s+", " ", body.split(":= by")[0])
    want = ["(h : ZilberPinkHeights.Statement)", "(hJ₀ : J₀ ∈ periodPoints L) (hΓ : Arithmetic L J₀ Γ)",
            "(hJ : J ∈ hermitianDomain L J₀)", "Subvariety L J₀ Γ {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ J}"]
    rec(st, "orbit theorem has the recorded statement", all(w in sig for w in want))
    forb = sum(len(re.findall(r"\b%s\b" % w, t1 + t2)) for w in ("sorry", "admit", "axiom", "native_decide", "unsafe", "opaque", "implemented_by", "extern"))
    rec(st, "no sorry, axiom, native_decide, unsafe, opaque or extern token in the two source files", forb == 0, forb)
    names = sorted(alld, key=len, reverse=True)
    seen = set()
    stack = ["orbit_subvariety_of_zilberPinkHeights"]
    while stack:
        x = stack.pop()
        if x in seen or x not in alld:
            continue
        seen.add(x)
        for nm in names:
            if nm != x and re.search(r"(?<![A-Za-z0-9_.'])" + re.escape(nm.split(".")[-1]) + r"(?![A-Za-z0-9_'])", alld[x]):
                stack.append(nm)
    rec(st, "static closure of the orbit theorem: 47 declarations, three of them in the bridge file", len(seen) == 47 and len([s for s in seen if s in d2 and s not in d1]) == 3, len(seen))
    uses = set(re.findall(r"hPM\.(\w+)", body))
    rec(st, "the proof uses only the first conjunct of the Heights statement and the model fields form, ne, sep", uses == {"form", "ne", "sep"} and "h.1 n" in body and "h.2" not in body, sorted(uses))
    if root:
        so = os.path.join(root, "statements_only", "statements_only")
        okr = all(sha(os.path.join(so, k)) == v for k, v in STMT_SHA.items())
        cons = open(os.path.join(root, "attacks", "lean_direct", "DirectArrow_W8_ZP_Skolem_And_E09Conductor.lean"), encoding="utf-8").read()
        okc = "Subvariety L J Γ {y | ∃ γ ∈ Γ, y = arithmeticAction γ x})" in re.sub(r"\s+", " ", cons) and "theorem pure_zilberPink_of_three_clauses" in cons
        rec(st, "register statement files are byte-identical and the Wave 8 consumer has the matching hpoints hypothesis", okr and okc)


def stage_ext_replay(ext):
    st = "X-supplied"
    jobs = [("brox", "research/independent/first-principles/check_power.py", "FP19: 476 inverse polynomial remainders"),
            ("brox", "computations/CP-IR15/strict_tensor.py", "Matched all 49 ordered tensor coordinates modulo 4"),
            ("brox", "computations/CP-IR15/check_119.py", "Global rank 26, 512 necessary assignments"),
            ("brox", "computations/CP-IR16/check_projected.py", "S mod four on generators: (0, 0, 1, 0, 3)"),
            ("brox", "computations/CP-IR17/check_dyadic.py", "Moment coefficient checks 11520"),
            ("brox", "computations/CP-IR17/check_odd.py", "Hilbert functional: 1"),
            ("brox2", "computations/CP-IR28/check_window.py", "'density': '29/4900'"),
            ("brox2", "computations/CP-IR29/check_overlap.py", "excess 2357/21600 density 2357/2683240"),
            ("brox2", "computations/CP-IR30/check_cubic.py", "model checks 200 CRT systems 20"),
            ("brox2", "computations/CP-IR31/check_minimum.py", "'n': 12, 'admissible': 16, 'fully_squarefree': 14, 'unique': 16"),
            ("brox2", "computations/CP-IR33/check_disjoint.py", "LCM intervals 10440"),
            ("brox2", "computations/CP-IR34/check_high_depth.py", "'factorizations': 378"),
            ("brox3", "computations/CP-IR35/check_modes.py", "Block costs, moving contacts, wide-range tests (97500, 3120, 326)"),
            ("brox4", "computations/CP-IR37/check_weight4.py", "{'surplus': '342907/725760', 'density': '20171/11975040'}"),
            ("brox4", "computations/CP-IR38/check_gaussian.py", "n 26 b 8383139330556953221729 a*S between 13796246 and 13796247"),
            ("brox4", "computations/CP-IR40/check_strict.py", "p 7 ring tests 42 nonzero remainder 36"),
            ("brox4", "computations/CP-IR41/check_mark.py", "level 625 both parities and smoothing verified"),
            ("rain1", "notes/four-point-lattice/theorem_check.py", "upper bound attained in 889/897"),
            ("rain1", "notes/eisenstein-kronecker/check_cutoff.py", "910 mixed jets agree"),
            ("rnml", "computations/check_cm_li.py", "All checks passed")]
    scratch = tempfile.mkdtemp(prefix="w20ext_")
    for tree, rel, needle in jobs:
        path = os.path.join(ext, EXT_TREES[tree], rel)
        # the Brox checkers read pinned data relative to their repository root; the others only need a scratch directory
        cwd = os.path.join(ext, EXT_TREES[tree]) if tree.startswith("brox") else scratch
        if not os.path.isfile(path):
            rec(st, "supplied checker present: " + rel, False)
            continue
        try:
            out = subprocess.run([sys.executable, "-B", path], cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=1800)
            rec(st, "supplied checker replays: %s" % rel, out.returncode == 0 and needle in out.stdout, "rc=%d" % out.returncode)
        except Exception as exc:  # a missing third-party module is reported, not hidden
            rec(st, "supplied checker replays: %s" % rel, False, type(exc).__name__)
    # rain-1's Hecke-balance script (PARI/GP, read-only in its own directory): gains, compensated costs, canonical-lift residues
    gdir = os.path.join(ext, EXT_TREES["rain1"], "mythos")
    name = "supplied GP script replays: mythos/run2.gp; gain = (p-1)/(p+1) log p in every case; without the dyadic excess the balance is -lambda_p exactly at the good cases with a zero canonical-lift residue and +lambda_p at the other good cases"
    if not os.path.isfile(os.path.join(gdir, "run2.gp")):
        rec(st, "supplied GP script present: mythos/run2.gp", False)
        return
    qf = os.path.join(scratch, "quit.gp")
    with open(qf, "w") as fh:
        fh.write("quit\n")
    try:
        out = subprocess.run(["gp", "-q", "run2.gp", qf], cwd=gdir, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=1800)
        L = out.stdout.split("\n")
        ok = out.returncode == 0
        tally = {}
        ncase = 0
        for i, ln in enumerate(L):
            m = re.match(r"lam=(\S+) p=(\d+) \[(\w+)\s*\]", ln)
            if not m:
                continue
            ncase += 1
            p = int(m.group(2))
            v = [float(x) for x in re.findall(r"=(-?\d+(?:\.\d+)?)", L[i + 1])]
            loc = dict((int(a), int(b)) for a, b in re.findall(r"\[(\d+), \[\[.*?\]\], (-?\d+)\]", L[i + 2]))
            kap = re.findall(r"-?\d+", L[i + 3].split(":")[1])
            if len(v) != 5:
                ok = False
                continue
            gain, pred, _cost, cg, lam = v
            rest = round((cg - loc.get(2, 0) * log(2) / (p + 1)) / lam, 6)
            ok = ok and abs(gain - pred) < 1e-12
            if m.group(3) == "good":
                ok = ok and rest == (-1.0 if "0" in kap else 1.0)
            else:
                ok = ok and rest in (1.0, float(2 - p), float(1 - p))
            tally[rest] = tally.get(rest, 0) + 1
        rec(st, name, ok and ncase == 19, sorted(tally.items()))
    except Exception as exc:
        rec(st, name, False, type(exc).__name__)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--selftest", action="store_true", help="accepted for compatibility; negative controls always run")
    ap.add_argument("--ext", default=None)
    ap.add_argument("--root", default=None)
    ap.add_argument("--only", default=None, help="comma list of stage letters A,B,C,D,E,F,X")
    a = ap.parse_args()
    only = set(a.only.split(",")) if a.only else None
    if a.ext:
        a.ext = os.path.abspath(os.path.expanduser(a.ext))
    if a.root:
        a.root = os.path.abspath(os.path.expanduser(a.root))

    def want(s):
        return only is None or s in only
    if shutil.which("gp") is None:
        print("PARI/GP not found: stages needing it cannot run")
        sys.exit(2)
    if want("A"):
        stage_ir14(a.quick)
        stage_fp04(a.quick)
        stage_ir15()
        stage_hodge(a.quick)
        stage_bn06(a.quick)
        stage_sc2(a.quick)
        stage_ir38(a.quick)
    if want("B"):
        stage_rain1(a.quick)
    if want("C"):
        stage_rnml()
    if want("E"):
        stage_crucible(a.quick)
    if want("F"):
        stage_depth(a.quick)
    if a.ext and want("D"):
        stage_cghart(a.ext, a.root)
    if a.ext and want("X"):
        stage_ext_replay(a.ext)
    npass = sum(1 for r in RESULTS if r[2])
    nneg = sum(1 for r in RESULTS if r[1].startswith("negative control"))
    digest = hashlib.sha256("\n".join("%s|%s|%d" % r for r in RESULTS).encode()).hexdigest()
    print("SUMMARY checks=%d passed=%d negative_controls=%d seconds=%.1f results_sha256=%s" % (len(RESULTS), npass, nneg, time.time() - T0, digest))
    if npass != len(RESULTS):
        print("FAILED: " + "; ".join("%s %s" % (r[0], r[1]) for r in RESULTS if not r[2]))
        sys.exit(1)
    print("ALL PASS")


if __name__ == "__main__":
    main()
