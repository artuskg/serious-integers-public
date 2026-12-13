#!/usr/bin/env python3
"""Independent hostile stress verifier for ee7233d (all CM abelian varieties).

Pure Python 3.10+, standard library only. No Lean, no PARI, no network.
Run:  python3 -B opus55_w20_hostile_audit_ee7233d_all_cm_lang_silverman_check.py
Options: --root DIR  (repository root for read-only custody checks; skipped
                      cleanly if the files are absent)
Each test asserts a precise predicate.  The mutation suite plants a wrong
value into one predicate and requires that exact predicate to reject it.
No catch-all exception counts as a rejection.
"""
import argparse
import cmath
import hashlib
import itertools
import json
import math
import random
from fractions import Fraction as Fr
from pathlib import Path

LOG2 = math.log(2.0)
COUNTS = {}


def ok(cond, label):
    if not cond:
        raise AssertionError(label)
    COUNTS[label.split(":")[0]] = COUNTS.get(label.split(":")[0], 0) + 1


# ---------------------------------------------------------------- custody
LEAN_SHA = "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
REPORT_ZERO_SHA = "8b5a32cd91ddcc4a71c5e67ce56235cc246b81bde0f8720e154a19b2a437b67b"
INBOX_SHA = "274934b25ca38e1657e39740538f2c9616d8c49efba285fe67fa0e0bac8ffabc"
VERIFIER_SHA = "d4bc51cc0dfb4ac7dcacd939e4f1171824e3507290ba8c53f7ff290fa513e513"


def custody(root):
    out = {}
    lean = root / "statements_only/statements_only/LangSilvermanConjecture.lean"
    if lean.is_file():
        data = lean.read_bytes()
        ok(hashlib.sha256(data).hexdigest() == LEAN_SHA, "custody: lean sha")
        lines = data.decode().splitlines()
        ok(len(lines) == 381, "custody: lean lines")
        want = {
            333: "(c.canon (P i + P j) - c.canon (P i) - c.canon (P j)) / 2",
            353: "(2 * finrank ℚ K) ^ ack 32 A.dim",
            355: "A.dim ≠ 0 → ∀ P, Generates {P} → Below A (B * c.canon P)",
            357: "(∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canon P)",
            359: "(B * ((B * T).sqrt + 1) ^ r : ℕ)",
            372: "Over A ((B * r) ^ r * c.reg P)",
        }
        for ln, frag in want.items():
            ok(frag in lines[ln - 1], "custody: lean clause L%d" % ln)
        out["lean"] = "matched"
    tar = root / "attacks/wave-15r/statements_only.tar"
    if tar.is_file():
        ok(hashlib.sha256(tar.read_bytes()).hexdigest() == TAR_SHA, "custody: tar")
        out["tar"] = "matched"
    rep = root / "attacks/wave-20/astra63_w20_sextic_and_abelian_cm_lang_silverman.md"
    if rep.is_file():
        t = rep.read_bytes()
        z = t.replace(REPORT_ZERO_SHA.encode(), b"0" * 64)
        z = z.replace(INBOX_SHA.encode(), b"0" * 64)
        ok(hashlib.sha256(z).hexdigest() == REPORT_ZERO_SHA, "custody: report seal")
        ok(len(t.decode().splitlines()) == 519, "custody: report lines")
        out["report"] = "zero-slot seal matched"
    ver = root / "attacks/checks/astra63_w20_sextic_and_abelian_cm_lang_silverman_check.py"
    if ver.is_file():
        ok(hashlib.sha256(ver.read_bytes()).hexdigest() == VERIFIER_SHA, "custody: verifier")
        out["verifier"] = "matched"
    return out


# ------------------------------------------------- exact linear algebra
def rank_q(rows):
    m = [[Fr(x) for x in r] for r in rows]
    rk, col, ncols = 0, 0, (len(m[0]) if m else 0)
    while rk < len(m) and col < ncols:
        piv = next((i for i in range(rk, len(m)) if m[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][col] != 0:
                f = m[i][col] / m[rk][col]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
        col += 1
    return rk


def rank_mod(rows, p):
    m = [[x % p for x in r] for r in rows]
    rk, ncols, piv_rows = 0, len(m[0]), []
    idx = list(range(len(m)))
    for col in range(ncols):
        piv = next((i for i in range(rk, len(m)) if m[i][col]), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        idx[rk], idx[piv] = idx[piv], idx[rk]
        inv = pow(m[rk][col], -1, p)
        m[rk] = [(x * inv) % p for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][col]:
                f = m[i][col]
                m[i] = [(a - f * b) % p for a, b in zip(m[i], m[rk])]
        piv_rows.append(idx[rk])
        rk += 1
    return rk, piv_rows


def det_bareiss(a):
    a = [list(r) for r in a]
    n, sign, prev = len(a), 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if a[i][k] != 0), None)
            if sw is None:
                return 0
            a[k], a[sw] = a[sw], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
    return sign * a[n - 1][n - 1]


def vp(x, p):
    x, v = abs(x), 0
    while x and x % p == 0:
        x //= p
        v += 1
    return v


# --------------------------------------- Priority 1: CM type rank census
def partitions_groups(n):
    """Invariant-factor lists d1 | d2 | ... with product n."""
    res = []

    def rec(rem, prev, acc):
        if rem == 1:
            res.append(tuple(acc))
            return
        for d in range(2, rem + 1):
            if rem % d == 0 and (prev is None or d % prev == 0):
                rec(rem // d, d, acc + [d])
    rec(n, None, [])
    return res


def census(order):
    out = []
    for inv in partitions_groups(order):
        els = list(itertools.product(*[range(d) for d in inv]))
        add = lambda x, y: tuple((a + b) % d for a, b, d in zip(x, y, inv))
        sub = lambda x, y: tuple((a - b) % d for a, b, d in zip(x, y, inv))
        zero = tuple(0 for _ in inv)
        invols = [e for e in els if e != zero and add(e, e) == zero]
        # character group: chi_k(x) = exp(2 pi i sum k_i x_i / d_i)
        chars = els
        for j in invols:
            pairs, seen = [], set()
            for x in els:
                if x not in seen:
                    pairs.append((x, add(x, j)))
                    seen.update(pairs[-1])
            ranks = {}
            nprim = 0
            for bits in itertools.product((0, 1), repeat=len(pairs)):
                phi = frozenset(p[b] for p, b in zip(pairs, bits))
                if any(frozenset(add(f, t) for f in phi) == phi for t in els if t != zero):
                    continue
                nprim += 1
                rows = []
                for x in els:
                    rows.append([(1 if sub(x, y) in phi else 0) -
                                 (1 if sub(x, add(y, j)) in phi else 0)
                                 for (y, _) in pairs])
                rk = rank_q(rows)
                # independent character count of the same rank
                cnt = 0
                for k in chars:
                    chi = lambda x: cmath.exp(2j * math.pi * sum(
                        ki * xi / di for ki, xi, di in zip(k, x, inv)))
                    if abs(chi(j) + 1) > 1e-9:
                        continue
                    if abs(sum(chi(f) for f in phi)) > 1e-7:
                        cnt += 1
                ok(cnt == rk, "census: character rank equals exact rank")
                ranks[rk] = ranks.get(rk, 0) + 1
            out.append({"group": list(inv), "j": list(j), "primitive": nprim,
                        "ranks": {str(k): v for k, v in sorted(ranks.items())}})
    return out


def priority1():
    res = {}
    for order in range(2, 17, 2):
        res[order] = census(order)
    for order in range(2, 11, 2):
        for row in res[order]:
            ok(set(row["ranks"]) <= {str(order // 2)}, "p1: full rank through 10")
    c12 = [r for r in res[12] if r["group"] == [12]]
    ok(len(c12) == 1 and c12[0]["primitive"] == 60 and c12[0]["ranks"] == {"6": 60},
       "p1: C12 primitive 60 all rank 6")
    c26 = [r for r in res[12] if r["group"] == [2, 6]]
    ok(len(c26) == 3, "p1: C2xC6 three involutions")
    for r in c26:
        ok(r["primitive"] == 48 and r["ranks"] == {"5": 24, "6": 24},
           "p1: C2xC6 24 rank5 + 24 rank6")
    # realized witness K = Q(zeta13)^+ Q(i), G = C6 x C2, j = (0,1)
    inv = (6, 2)
    els = list(itertools.product(range(6), range(2)))
    add = lambda x, y: ((x[0] + y[0]) % 6, (x[1] + y[1]) % 2)
    sub = lambda x, y: ((x[0] - y[0]) % 6, (x[1] - y[1]) % 2)
    j = (0, 1)
    phi = {(x, 0) for x in (0, 1, 3)} | {(x, 1) for x in (2, 4, 5)}
    ok(not any({add(f, t) for f in phi} == phi for t in els if t != (0, 0)),
       "p1: witness primitive")
    pairs = [((x, 0), (x, 1)) for x in range(6)]
    rows = [[(1 if sub(x, y) in phi else 0) - (1 if sub(x, add(y, j)) in phi else 0)
             for (y, _) in pairs] for x in els]
    ok(rank_q(rows) == 5, "p1: witness rank 5 of 6")
    # type norm of an ideal extended from Q(i): Phi * (sum over C6 x {e})
    for e in (0, 1):
        v = {g: 0 for g in els}
        for f in phi:
            for c in range(6):
                v[add(f, (c, e))] += 1
        ok(all(val == 3 for val in v.values()), "p1: extended Q(i) ideals cube of norm")
    summary = {}
    for order in (12, 14, 16):
        defic = [r for r in res[order] if any(int(k) < order // 2 for k in r["ranks"])]
        summary[str(order)] = [{"group": r["group"], "j": r["j"],
                                "primitive": r["primitive"], "ranks": r["ranks"]}
                               for r in defic]
    return {"orders_checked": sorted(res), "deficient_rows_12_14_16": summary}


# ------------------------------- Priority 2: Stark/Brauer virtual character
def perm_mul(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def cycle_type(p):
    n, seen, ct = len(p), set(), []
    for i in range(n):
        if i not in seen:
            c, k = 0, i
            while k not in seen:
                seen.add(k)
                k = p[k]
                c += 1
            ct.append(c)
    return tuple(sorted(ct, reverse=True))


S3_TAB = {"classes": [(1, 1, 1), (2, 1), (3,)],
          "irr": [[1, 1, 1], [1, -1, 1], [2, 0, -1]], "lin": [0, 1]}
S4_TAB = {"classes": [(1, 1, 1, 1), (2, 1, 1), (2, 2), (3, 1), (4,)],
          "irr": [[1, 1, 1, 1, 1], [1, -1, 1, 1, -1], [3, 1, -1, 0, -1],
                  [3, -1, -1, 0, 1], [2, 0, 2, -1, 0]], "lin": [0, 1]}


def theta_lemma(n, tab, box, deg=1):
    perms = list(itertools.permutations(range(n)))
    els = [(p, e) for p in perms for e in (0, 1)]
    ident = (tuple(range(n)), 0)
    mul = lambda x, y: (perm_mul(x[0], y[0]), (x[1] + y[1]) % 2)
    cidx = {c: i for i, c in enumerate(tab["classes"])}
    irr = []
    for a, row in enumerate(tab["irr"]):
        for s in (0, 1):
            irr.append((a, s, row))
    val = lambda chi, x: chi[2][cidx[cycle_type(x[0])]] * (-1 if (chi[1] and x[1]) else 1)
    # cyclic subgroups: list of power sequences
    cyc = []
    for x in els:
        pw, y = [ident], x
        while y != ident:
            pw.append(y)
            y = mul(y, x)
        cyc.append(pw)
    table = [[val(chi, x) for x in els] for chi in irr]
    pos = {x: i for i, x in enumerate(els)}
    linear = [i for i, chi in enumerate(irr) if chi[2][0] == 1]
    found, checked = [], 0
    for coeffs in itertools.product(range(-box, box + 1), repeat=len(irr)):
        theta = [sum(c * table[i][k] for i, c in enumerate(coeffs)) for k in range(len(els))]
        if theta[pos[ident]] != deg:
            continue
        checked += 1
        good = True
        for pw in cyc:
            o = len(pw)
            for t in range(o):
                m = sum(theta[pos[pw[k]]] * cmath.exp(-2j * math.pi * t * k / o)
                        for k in range(o)) / o
                if abs(m.imag) > 1e-9 or m.real < -1e-9 or abs(m.real - round(m.real)) > 1e-9:
                    good = False
                    break
            if not good:
                break
        if good:
            found.append(coeffs)
    for coeffs in found:
        nz = [i for i, c in enumerate(coeffs) if c]
        ok(len(nz) == 1 and coeffs[nz[0]] == 1 and nz[0] in linear,
           "p2: cyclic-genuine forces one linear character")
    ok(len(found) == len(linear), "p2: exactly the linear characters survive")
    # oddness: H_P = <transposition> x C2, eps trivial on transposition, -1 on j
    tr = tuple([1, 0] + list(range(2, n)))
    jj = (tuple(range(n)), 1)
    for i in linear:
        chi = irr[i]
        pair = (val(chi, ident) * 1 + val(chi, (tr, 0)) * 1 +
                val(chi, jj) * (-1) + val(chi, (tr, 1)) * (-1)) / 4
        if pair > 0:
            ok(val(chi, jj) == -1, "p2: positive pairing with Ind eps forces odd")
    # without the one-zero disk, Theta(1)=2 irreducible odd characters exist
    two = [i for i, chi in enumerate(irr) if chi[2][0] == 2 and chi[1] == 1]
    return {"group": "S%dxC2" % n, "irreducibles": len(irr), "box": box,
            "theta1_candidates": checked, "survivors": len(found),
            "odd_2dim_irreducibles": len(two)}


def priority2():
    out = {"S3xC2": theta_lemma(3, S3_TAB, 2), "S4xC2": theta_lemma(4, S4_TAB, 1)}
    # one-zero disk: s = 1 + 8r, r = 1/(128W); min Re 1/(s-rho) on |rho-1|<=r
    r = Fr(1, 128)
    c = 8 * r
    exact_min = 1 / (c + r)
    ok(exact_min == Fr(128, 9), "p2: disk minimum 128W/9")
    ok(exact_min >= 16 * Fr(8, 9) ** 2, "p2: report bound 16(8/9)^2 W is valid")
    ok(2 * 16 * Fr(8, 9) ** 2 > 18, "p2: two zeros exceed 18W")
    samp = min((1 / (1 + 8 / 128 - (1 + cmath.exp(1j * t) / 128))).real
               for t in [k * 2 * math.pi / 2000 for k in range(2000)])
    ok(abs(samp - 128 / 9) < 1e-6, "p2: sampled disk boundary")
    for W in (1, 2, 10, 10 ** 6):
        ok(Fr(1, 2 ** 18 * W ** 3) <= Fr(1, 128 * W), "p2: eta inside disk")
    ok(6 * Fr(1, 2 ** 18) < Fr(1, 1000), "p2: L(1) contradiction 6 W^2 eta < 1/(1000W)")
    ok(math.exp(-16) * 2 ** -19 >= 2 ** -44, "p2: (8) constant e^-16 eta/2")
    ok(2 * (2 * math.pi) ** -1 * 2 ** -44 >= 2 ** -48, "p2: (9) constant")
    # functional-equation identity for averaged Colmez (digamma values)
    def digamma(x):
        acc = 0.0
        while x < 20:
            acc -= 1 / x
            x += 1
        x2 = 1 / (x * x)
        return acc + math.log(x) - 0.5 / x - x2 * (1 / 12 - x2 * (1 / 120 - x2 * (1 / 252 - x2 / 240)))
    gam = 0.5772156649015329
    ok(abs(digamma(1.0) + gam) < 1e-12, "p2: psi(1)")
    ok(abs(digamma(0.5) + gam + 2 * math.log(2)) < 1e-12, "p2: psi(1/2)")
    psiR = lambda s: -0.5 * math.log(math.pi) + 0.5 * digamma(s / 2)
    rnd = random.Random(7233)
    for _ in range(200):
        a, lq, z1 = rnd.randint(1, 12), rnd.uniform(0, 50), rnd.uniform(-30, 30)
        z0 = -lq - a * (psiR(1) + psiR(2)) - z1
        lhs = -0.5 * z0 - 0.25 * lq
        rhs = 0.5 * z1 + 0.25 * lq - 0.5 * a * (math.log(2 * math.pi) + gam)
        ok(abs(lhs - rhs) < 1e-9, "p2: averaged Colmez second equality")
    # normalizations: |int a^abar| = 2^g int |f|^2 dLeb
    for g in range(1, 9):
        hD_minus_hFal = -0.5 * math.log((2 * math.pi) ** -g * 2 ** g) + 0.5 * math.log(1.0)
        ok(abs(hD_minus_hFal - 0.5 * g * math.log(math.pi)) < 1e-12, "p2: h_st = h_D - (g/2)log pi")
        ok(-0.5 * g * math.log(2 * math.pi ** 2) >= -1.5 * g, "p2: Bost slack")
        ok(-0.5 * g * math.log(2 * math.pi ** 2) + 0.5 * g * math.log(math.pi) >= -2 * g,
           "p2: h_D summands >= -2a")
    # (12): 2^a avg + (2^a - 1) 2a <= 2^(a+23) a W^3
    for a in range(1, 65):
        for W in (2, 3, 10, 1000):
            lhs = 2 ** a * (2 ** 21 * a * W ** 3 + Fr(W, 4)) + (2 ** a - 1) * 2 * a
            ok(lhs <= 2 ** (a + 23) * a * W ** 3, "p2: (12)")
    out["disk_min_over_W"] = "128/9"
    out["bost_slack_per_g"] = round(1.5 - 0.5 * math.log(2 * math.pi ** 2), 6)
    return out


# ------------------------------------ explicit absorption (15) and (17)
def log2_b(a, log2d, log2h, lnd):
    mx = max(log2h, math.log2(max(lnd, 1.0)), 0.0)
    return 2 ** 10 * a ** 3 * (64 * a * a * math.log2(14 * a) + log2d + 2 * mx)


def G(X0, g, T):
    a = g
    log2m = math.lgamma(2 * a + 1) / LOG2
    log2W = 1 + 2 * log2m + math.log2(1 + X0 * LOG2)
    log2h = a + 23 + math.log2(a) + 3 * log2W
    log2d = 12 * g ** 4 * T
    lb = log2_b(a, log2d, log2h, log2d * LOG2)
    return X0 / 4 - a * (48 + 3 * log2W) - 2 * a - 2 * lb, log2h, lb


def absorption():
    rows = []
    for g in range(1, 41):
        for D in (1, 2, 3, 10, 1000, 10 ** 6, 2 ** 64):
            T = math.log2(2 * D)
            X0 = 2 ** 24 * g ** 7 * T
            val, log2h, lb = G(X0, g, T)
            ok(val > 0, "abs: cutoff 2^24 g^7 T violates (9)+(14)")
            v2, _, _ = G(4 * X0, g, T)
            ok(v2 > val, "abs: increasing beyond cutoff")
            ok(log2h <= 150 * g * g + 3 * math.log2(T) + 1e-9, "abs: h_D <= 2^(150g^2) T^3")
            ok(lb <= 2 ** 20 * g ** 7 * T, "abs: b <= (2D)^(2^20 g^7)")
            # product of <= g sources, degree (2D)^(32 g^4), height sum
            lbp = log2_b(g, 32 * g ** 4 * T, math.log2(g) + 150 * g * g + 3 * math.log2(T),
                         32 * g ** 4 * T * LOG2)
            ok(lbp <= 2 ** 20 * g ** 7 * T, "abs: product b <= U")
            # degree bounds (17)
            l17 = math.log2(D) + 8 * g ** 4 * math.log2(3) + g + 4 * g * g * math.log2(15)
            ok(l17 <= 32 * g ** 4 * T, "abs: (17) d <= (2D)^(32 g^4)")
            ok(math.log2(D) + 4 * g ** 4 * math.log2(3) <= 12 * g ** 4 * T, "abs: F0 degree")
            ok(g + math.log2(D) + 4 * g * g * math.log2(3) <= 12 * g ** 4 * T, "abs: moduli degree")
            if g in (1, 3, 8) and D in (1, 10 ** 6):
                lo, hi = 1.0, X0
                for _ in range(200):
                    mid = (lo + hi) / 2
                    if G(mid, g, T)[0] > 0:
                        hi = mid
                    else:
                        lo = mid
                rows.append({"g": g, "D": D, "actual_cutoff_over_g7T": round(hi / (g ** 7 * T), 1)})
    return rows


# ------------------------------------------- budget exponents and ack
def budgets():
    E = 160 * 2 ** 24
    ok(E == 2684354560, "bud: 160 * 2^24")
    ok(E * 3 ** 10 == 158508452413440, "bud: g = 3 exponent")
    for g in range(1, 61):
        ok(160 * g ** 3 >= 110 * g * g + 1, "bud: B >= 16 U^(110g^2)")
        ok(160 * g ** 3 >= 94 * g ** 3, "bud: B >= torsion bound")
        ok(1 + 92 * g ** 3 <= 94 * g ** 3, "bud: (22) torsion")
        ok(95 * g * g + 13 * g <= 110 * g * g, "bud: (22) height gap")
        ok(46 * g + 111 * g * g <= 157 * g * g, "bud: (24)")
        ok(72 * g * g + 20 * g <= 92 * g * g, "bud: (21) (q'M)^2")
        ok(20 * g * g + 12 * g + 4 <= 36 * g * g, "bud: (21) packing")
        ok(4 * g * math.log2(2 * g) <= g * 2 ** 24, "bud: (2g)^(4g) <= U^g")
        for r in range(1, 501):
            ok(110 * g * g * (r - 1) + 157 * g * g <= 160 * g ** 3 * r, "bud: regulator")
    # HeightGap count with exact Nat.sqrt at a small stand-in U
    for g in (1, 2):
        U = 16
        c = U ** (110 * g * g)
        B = U ** (160 * g ** 3)
        tors = U ** (94 * g ** 3)
        ok(B >= 16 * c and B >= tors, "bud: stand-in B")
        for T in range(1, 40):
            s_ = math.isqrt(B * T)
            ok(s_ * s_ >= 4 * c * T, "bud: floor sqrt(BT) >= 2 sqrt(cT)")
    # Ackermann
    def ack_small(m, n, memo={}):
        if (m, n) in memo:
            return memo[(m, n)]
        if m == 0:
            v = n + 1
        elif n == 0:
            v = ack_small(m - 1, 1)
        else:
            v = ack_small(m - 1, ack_small(m, n - 1))
        memo[(m, n)] = v
        return v
    for n in range(0, 8):
        ok(ack_small(3, n) == 2 ** (n + 3) - 3, "bud: ack(3,n) closed form")
    a41 = 2 ** (13 + 3) - 3
    ok(a41 == 65533, "bud: ack(4,1)")
    a42_bits = (2 ** (a41 + 3) - 3).bit_length()
    ok(a42_bits == 65536 and 2 ** 65535 > E * 2 ** 10, "bud: ack(4,2)")
    return {"exponent": E, "g3": E * 3 ** 10, "ack42_bits": a42_bits}


# ---------------------------------------------- section 1.5 arithmetic
def sextic_numbers():
    N = 4096
    sieve = bytearray([1]) * N
    sieve[0:2] = b"\x00\x00"
    for i in range(2, 65):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    primes = [i for i in range(N) if sieve[i]]
    ok(len(primes) == 564, "sex: pi(4096) = 564")
    ok(8 ** (4 * 564) <= 2 ** 960 * math.prod(primes), "sex: 8^(4*564) <= 2^960 prod p")
    best = max(9 * math.log2(y) - y / 8 for y in [1 + k / 100 for k in range(100000)])
    ok(best <= 48, "sex: Y0^9 <= 2^48 q^(1/8)")
    ok(144 + 90 + 2 + 240 + 48 == 524 and 524 * 8 == 4192 and 4192 * 2 == 8384, "sex: losses")
    ok(2 * 144 <= 2 ** 10 / 2.39, "sex: W <= 2^10 Y0 with m = 12")
    return {"pi4096": len(primes), "max_9log2Y-Y/8": round(best, 3)}


# --------------------------- imported R4 Frobenius minor, toy replay
def gauss_pow(z, k):
    r = (1, 0)
    for _ in range(k):
        r = (r[0] * z[0] - r[1] * z[1], r[0] * z[1] + r[1] * z[0])
    return r


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def frob_matrix(M, S, poly_cols):
    m = math.isqrt(M - 1) + 1
    pts = [(u, v) for u in range(m) for v in range(1, m)]
    rows = []
    for j in range(S):
        for (u, v) in pts:
            z, zb = (u, v), (u, -v)
            r0, r1 = [], []
            for poly in poly_cols:   # poly: dict (r, s) -> integer coefficient
                acc = (0, 0)
                for (r, s), cf in poly.items():
                    if r < j:
                        continue
                    ff = math.perm(r, j)
                    t = gmul(gauss_pow(z, r - j), gauss_pow(zb, s))
                    acc = (acc[0] + cf * ff * t[0], acc[1] + cf * ff * t[1])
                r0.append(acc[0])
                r1.append(acc[1])
            rows.append(r0)
            rows.append(r1)
    return rows, len(pts)


def subst_poly(r, s, p, S):
    k = min(r // p, S - 1 - s)
    poly = {}
    for i in range(k + 1):
        key = (r - p * i, s + i)
        poly[key] = poly.get(key, 0) + math.comb(k, i) * (-1) ** i
    return poly, k


def r4_toy(M=19, S=3, inert=(3, 7, 11), split=(5, 13)):
    cols = [(r, s) for r in range(M) for s in range(S)]
    base = [{c: 1} for c in cols]
    rows, npts = frob_matrix(M, S, base)
    ok(2 * npts * S > M * S, "r4: point count 2m(m-1)S > MS")
    rk, piv = rank_mod(rows, M)
    ok(rk == M * S, "r4: full column rank mod inert M")
    sel = sorted(piv)
    minor = [rows[i] for i in sel]
    D0 = det_bareiss(minor)
    ok(D0 % M != 0, "r4: chosen minor nonzero mod M")
    out = {"M": M, "S": S, "n": M * S, "log10|D0|": round(math.log10(abs(D0)), 1)}
    for p in inert:
        subs = [subst_poly(r, s, p, S) for (r, s) in cols]
        srows, _ = frob_matrix(M, S, [sp for sp, _ in subs])
        need = 0
        for ci, (_, k) in enumerate(subs):
            need += k
            ok(all(srows[i][ci] % p ** k == 0 for i in range(len(srows))),
               "r4: substituted column divisible by p^k (inert p)")
        smin = [srows[i] for i in sel]
        ok(det_bareiss(smin) == D0, "r4: unitriangular substitution preserves minor")
        ok(vp(D0, p) >= need, "r4: v_p(D0) >= sum k")
        out["v_%d" % p] = [vp(D0, p), need]
    hb = sum(0.5 * math.log(sum(x * x for x in col)) for col in zip(*minor))
    ok(math.log(abs(D0)) <= hb + 1e-9, "r4: Hadamard upper bound")
    split_fail = {}
    for p in split:
        subs = [subst_poly(r, s, p, S) for (r, s) in cols]
        srows, _ = frob_matrix(M, S, [sp for sp, _ in subs])
        bad = sum(1 for ci, (_, k) in enumerate(subs) if k and
                  not all(srows[i][ci] % p ** k == 0 for i in range(len(srows))))
        split_fail[p] = bad
    out["split_prime_failing_columns"] = split_fail
    return out


# ------------------------------------- section 1.10 transference sanity
def lattice_minima(B, box=7):
    dim = len(B)
    vecs = []
    for c in itertools.product(range(-box, box + 1), repeat=dim):
        if any(c):
            v = [sum(c[i] * B[i][k] for i in range(dim)) for k in range(dim)]
            vecs.append((math.sqrt(sum(x * x for x in v)), v))
    vecs.sort(key=lambda t: t[0])
    mins, basis = [], []
    for nrm, v in vecs:
        if rank_q([[Fr(x).limit_denominator(10 ** 9) for x in w] for w in basis + [v]]) > len(basis):
            basis.append(v)
            mins.append(nrm)
            if len(mins) == dim:
                break
    return mins


def transference():
    rnd = random.Random(20261213)
    worst = 0.0
    for trial in range(40):
        dim = 2 + trial % 2
        B = [[rnd.randint(5, 8) if i == k else rnd.randint(-2, 2) for k in range(dim)]
             for i in range(dim)]
        ok(det_bareiss(B) != 0, "trans: nonsingular")
        Binv = [[0.0] * dim for _ in range(dim)]
        # dual basis rows: (B^{-1})^T
        from fractions import Fraction
        Mq = [[Fraction(x) for x in row] + [Fraction(int(i == k)) for k in range(dim)]
              for i, row in enumerate(B)]
        for col in range(dim):
            piv = next(i for i in range(col, dim) if Mq[i][col] != 0)
            Mq[col], Mq[piv] = Mq[piv], Mq[col]
            pv = Mq[col][col]
            Mq[col] = [x / pv for x in Mq[col]]
            for i in range(dim):
                if i != col and Mq[i][col] != 0:
                    f = Mq[i][col]
                    Mq[i] = [a - f * b for a, b in zip(Mq[i], Mq[col])]
        inv = [[float(Mq[i][dim + k]) for k in range(dim)] for i in range(dim)]
        dual = [[inv[k][i] for k in range(dim)] for i in range(dim)]
        lam = lattice_minima(B)
        lam_s = lattice_minima(dual)
        for k in range(dim):
            ok(lam[k] * lam_s[dim - 1 - k] >= 1 - 1e-9, "trans: lambda_k lambda*_{l+1-k} >= 1")
        ratio = lam[-1] * lam_s[0]
        ok(ratio <= dim ** dim + 1e-9, "trans: lambda_l lambda*_1 <= l^l")
        worst = max(worst, ratio)
    return {"trials": 40, "max_lambda_l_lambda*_1": round(worst, 4)}


# ----------------------------------------------------------- mutations
def mutations():
    rej = {}

    def expect_fail(name, fn, pred):
        try:
            fn()
        except AssertionError as e:
            ok(str(e).startswith(pred), "mut: intended predicate for %s" % name)
            rej[name] = str(e)
            return
        raise AssertionError("mutation survived: " + name)

    def m_primitive_full():
        ok(not any(int(k) < 6 for r in census(12) for k in r["ranks"]), "p1: primitive means full rank")
    expect_fail("primitive implies full rank", m_primitive_full, "p1: primitive means full rank")

    def m_c12_count():
        c = [r for r in census(12) if r["group"] == [12]][0]
        ok(c["primitive"] == 64, "p1: C12 count")
    expect_fail("C12 count ignoring primitivity", m_c12_count, "p1: C12 count")

    def m_witness_rank6():
        els = list(itertools.product(range(6), range(2)))
        sub = lambda x, y: ((x[0] - y[0]) % 6, (x[1] - y[1]) % 2)
        phi = {(x, 0) for x in (0, 1, 3)} | {(x, 1) for x in (2, 4, 5)}
        rows = [[(1 if sub(x, (y, 0)) in phi else 0) - (1 if sub(x, (y, 1)) in phi else 0)
                 for y in range(6)] for x in els]
        ok(rank_q(rows) == 6, "p1: witness full rank")
    expect_fail("witness has rank 6", m_witness_rank6, "p1: witness full rank")

    def m_disk16():
        r = Fr(1, 16)
        ok(2 * (1 / (r + r)) > 18, "p2: two zeros exceed 18W")
    expect_fail("disk radius 1/(16W)", m_disk16, "p2: two zeros exceed 18W")

    def m_eta():
        ok(6 * Fr(1, 2 ** 10) < Fr(1, 1000), "p2: L(1) contradiction")
    expect_fail("eta = 2^-10 W^-3", m_eta, "p2: L(1) contradiction")

    def m_colmez_sign():
        a, lq, z1 = 3, 10.0, 1.5
        psi1, psi2 = -0.5 * math.log(math.pi) - 0.5 * 0.5772156649015329 - math.log(2), \
            -0.5 * math.log(math.pi) - 0.5 * 0.5772156649015329
        z0 = -lq - a * (psi1 + psi2) - z1
        lhs = -0.5 * z0 - 0.25 * lq
        rhs = 0.5 * z1 + 0.25 * lq + 0.5 * a * (math.log(2 * math.pi) + 0.5772156649015329)
        ok(abs(lhs - rhs) < 1e-9, "p2: averaged Colmez second equality")
    expect_fail("flip sign of (a/2)(log 2pi + gamma)", m_colmez_sign, "p2: averaged Colmez")

    def m_faltings_norm():
        g = 2
        ok(abs(-0.5 * math.log((2 * math.pi) ** -g * 2 ** g) - 0.5 * g * math.log(2 * math.pi)) < 1e-12,
           "p2: h_st = h_D - (g/2)log 2pi")
    expect_fail("Faltings shift (g/2)log 2pi", m_faltings_norm, "p2: h_st = h_D - (g/2)log 2pi")

    def m_bost():
        ok(-0.5 * 1 * math.log(2 * math.pi ** 3) >= -1.5, "p2: Bost slack")
    expect_fail("Bost constant log(2pi^3)", m_bost, "p2: Bost slack")

    def m_absorb():
        T = math.log2(2)
        ok(G(2 ** 14 * T, 1, T)[0] > 0, "abs: cutoff violates")
    expect_fail("absorption cutoff 2^14 g^7 T", m_absorb, "abs: cutoff violates")

    def m_deg17():
        ok(8 * 2 * math.log2(3) + 1 + 4 * math.log2(15) <= 32, "abs: (17)")
    expect_fail("3^(16 g^4) in (17)", m_deg17, "abs: (17)")

    def m_exponent():
        ok(160 * 2 ** 23 == 2684354560, "bud: 160 * 2^24")
    expect_fail("exponent 160*2^23", m_exponent, "bud: 160 * 2^24")

    def m_g3():
        ok(2684354560 * 3 ** 10 == 158508452413441, "bud: g = 3 exponent")
    expect_fail("g=3 exponent off by one", m_g3, "bud: g = 3 exponent")

    def m_regulator():
        ok(110 * (2 - 1) + 157 <= 100 * 2, "bud: regulator")
    expect_fail("regulator with U^(100 g^2)", m_regulator, "bud: regulator")

    def m_heightgap4():
        U, g = 16, 1
        c = U ** 110
        B = 4 * c
        ok(all(math.isqrt(B * T) ** 2 >= 4 * c * T for T in range(1, 40)), "bud: floor sqrt")
    expect_fail("HeightGap with B = 4 U^(110g^2)", m_heightgap4, "bud: floor sqrt")

    def m_ack():
        ok(2 ** (13 + 3) - 3 == 65535, "bud: ack(4,1)")
    expect_fail("ack(4,1)=65535", m_ack, "bud: ack(4,1)")

    def m_pi():
        ok(8 ** (4 * 564) <= 2 ** 957 * math.prod(
            [p for p in range(2, 4096) if all(p % q for q in range(2, math.isqrt(p) + 1))]),
            "sex: 2^957 prime product")
    expect_fail("prime-product constant 2^957", m_pi, "sex: 2^957")

    def m_loss():
        ok(144 + 90 + 2 + 240 + 48 == 523, "sex: losses")
    expect_fail("total loss 523", m_loss, "sex: losses")

    def m_split_prime():
        cols = [(r, s) for r in range(19) for s in range(3)]
        subs = [subst_poly(r, s, 5, 3) for (r, s) in cols]
        srows, _ = frob_matrix(19, 3, [sp for sp, _ in subs])
        for ci, (_, k) in enumerate(subs):
            ok(all(srows[i][ci] % 5 ** k == 0 for i in range(len(srows))),
               "r4: substituted column divisible by p^k")
    expect_fail("split prime 5 in Frobenius substitution", m_split_prime, "r4: substituted column")

    def m_theta_two():
        # drop the one-zero disk (Theta(1)=1): Theta(1)=2 cyclic-genuine
        # virtual characters need not be linear (e.g. the odd 2-dim rho x nu)
        theta_lemma(3, S3_TAB, 1, deg=2)
    expect_fail("Theta(1)=2 without the one-zero disk", m_theta_two,
                "p2: cyclic-genuine forces one linear character")

    return rej


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    res = {"custody": custody(args.root)}
    res["priority1_census"] = priority1()
    res["priority2"] = priority2()
    res["absorption_cutoffs"] = absorption()
    res["budgets"] = budgets()
    res["sextic_numbers"] = sextic_numbers()
    res["r4_toy"] = r4_toy()
    res["transference"] = transference()
    rej = mutations()
    ok(len(rej) >= 16, "mut: at least 16 planted mutations rejected")
    res["mutations_rejected"] = len(rej)
    res["mutations"] = rej
    res["predicate_counts"] = dict(sorted(COUNTS.items()))
    print(json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
