#!/usr/bin/env python3
"""Standalone verifier: Brox PR 21 IR42-IR46 and the moving BIG7 family.

Audit report: attacks/wave-20/fable52_bedrock_w20_brox_ir42_46_and_moving_big7_audit.md
(this file was renamed to match the report; its history is in the report's
disclosures).

Every stage writes one JSON receipt under <ckpt>/receipts and is skipped on a
rerun when its receipt carries the digest of this file (resumable).  A stage
records `checks` (must hold) and `mutations` (adversarial negative controls
that must FAIL; a mutation that passes is reported as SURVIVED and the stage
fails).  Number-field stages drive `gp -q` (PARI/GP >= 2.13); no cypari2.

  python3 -B <this file> --ckpt DIR               all stages
  python3 -B <this file> --ckpt DIR --stage B1 C2  chosen stages
  python3 -B <this file> --list                    stage names
  python3 -B <this file> --ckpt DIR --selftest     reduced sizes, quick
  python3 -B <this file> --brox-repo PATH          bare clone: custody stage A0
                                                   and the upstream replay in C2

Stages: A0 custody; A1-A7 IR42/IR44 (pair metric, Chern algebra, mean
direction, d=2 minimum and Koebe sharpness, orthogonal complement, split
family, decoys); A8 IR43/IR44 constants and the testability threshold; A9
comparison with the unconditional one-row bound BS-18 of the internal register;
B1-B3 moving BIG7 (quartic-field rows and global discriminant, archimedean
constant and two-sided bound, sieve margins and slopes); C1 IR45; C2 IR46.

Exit status 0 only if every executed stage passes.
"""
import argparse
import cmath
import hashlib
import itertools
import json
import math
import os
import random
import subprocess
import sys
import time
from fractions import Fraction as Fr

BROX_PIN = "1d7774d6b55f09e513425d81ee9520fd460ae668"      # CP-IR44
BROX_REC = "ba5ade056e86b0d117c159c4888463929213df6d"      # record through IR46
BROX_NOTES = {
    "research/independent/44-two-modifications.md":
        "afc89660c040af446d004952d0bd7fd0cc72ae60b211e4274cb42df4c4084478",
    "research/independent/45-general-height.md":
        "450a7cecfdc7bb83ae91128019135693b1c6b0c74f87740f59357adea980fa5f",
    "research/independent/46-number-fields.md":
        "dc64309ea68710aa4fdf4bc1e0de42cb1e8abbeb50febc6ea10efa0d671f16be",
}
BROX_REC_FILES = {
    "research/independent/47-archimedean-discriminant.md":
        "c46d035cdaf4877290ac8c5326879ff2e223a27f64ffdda7ad0c0feb69cb4c90",
    "research/independent/48-first-digit.md":
        "01b5183395ab3b7a3b26ec712cde621e86f835238a8481949df48022178974ab",
    "computations/CP-IR42/check_heights.py":
        "11b1f3bca351987bb9e59e86b1854d3398f79d3492989cf89d3c287d10861e11",
    "computations/CP-IR45/check_arch.py":
        "bdf42db4078447d9d6e782f974acde068352de1e9f7b2dcbc187814c6f5faa78",
    "computations/CP-IR46/check_first.py":
        "b98f569ec175fe35d65cb352b9ae85685ffd3600c1535f2176b66e7d2f885351",
    "computations/CP-IR46/check_local.py":
        "1fe5cbadc48df17badaddd75fe5ed76dbd7c0e6c20e093b4fa0c54fa75113e30",
}
# (m, h, X, b) of refresh-1607Z/dexter/check.py
DEXTER = [
    (9, 5, 187511, 195313313),
    (12, 5, 23437511, 24414063009),
    (16, 5, 14648437511, 15258789064417),
    (16, 9, 89406967163085937511, 58207660913467407226562897),
]
LOG2, LOG5 = math.log(2), math.log(5)


class Stage:
    def __init__(self, name):
        self.name, self.checks, self.muts, self.data = name, [], [], {}

    def check(self, label, ok, detail=""):
        self.checks.append({"label": label, "ok": bool(ok), "detail": str(detail)[:400]})
        return bool(ok)

    def mutation(self, label, mutant_passes, detail=""):
        """A negative control: the mutated claim must be rejected."""
        self.muts.append({"label": label, "killed": not mutant_passes,
                          "detail": str(detail)[:400]})
        return not mutant_passes

    def result(self):
        ok = all(c["ok"] for c in self.checks) and all(m["killed"] for m in self.muts)
        return {"stage": self.name, "ok": ok, "n_checks": len(self.checks),
                "n_failed": sum(not c["ok"] for c in self.checks),
                "n_mutations": len(self.muts),
                "n_survived": sum(not m["killed"] for m in self.muts),
                "checks": self.checks, "mutations": self.muts, "data": self.data}


def run_gp(script, ckpt, tag, timeout=3600):
    """Run a GP script through `gp -q`; the script is kept beside the receipts."""
    sdir = os.path.join(ckpt, "scripts")
    os.makedirs(sdir, exist_ok=True)
    path = os.path.join(sdir, "gp_%s.gp" % tag)
    with open(path, "w") as fh:
        fh.write(script)
    pr = subprocess.run(["gp", "-q", "-f", "--default", "parisize=1G", "--default",
                         "parisizemax=12G", path],
                        input="", capture_output=True, text=True, timeout=timeout)
    return pr.stdout, pr.stderr


# ---------------------------------------------------------------- arithmetic
def vp_int(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def vp(x, p):
    """p-adic valuation of a nonzero Fraction; +infinity (None) for zero."""
    x = Fr(x)
    if x == 0:
        return None
    return vp_int(x.numerator, p) - vp_int(x.denominator, p)


def pfac(n):
    n, out, p = abs(int(n)), [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out.append(n)
    return out


def minv(vals):
    vals = [v for v in vals if v is not None]
    return min(vals) if vals else None


def hcal_ir42(a, b, thetas, lams, alpha):
    """Literal IR42 (2): H = log P - sum_p m_p log p for z = -a/b."""
    c = a + b
    z = Fr(-a, b)
    lams = [Fr(x) for x in lams]
    P2 = sum(float(l * l) * (b / a) ** (2 * float(t)) for l, t in zip(lams, thetas))
    ps = set(pfac(a)) | set(pfac(b)) | set(pfac(c))
    for l in lams:
        ps |= set(pfac(l.numerator)) | set(pfac(l.denominator))
        if l != lams[0]:
            dl = l - lams[0]
            ps |= set(pfac(dl.numerator)) | set(pfac(dl.denominator))
    tot = 0.0
    for p in ps:
        if (a * b) % p == 0:
            m = min(vp(l, p) - t * vp(z, p) for l, t in zip(lams, thetas))
        else:
            m = minv([vp(lams[0], p) + alpha * vp_int(c, p)] +
                     [vp(l - lams[0], p) for l in lams[1:]])
        tot += float(m) * math.log(p)
    return 0.5 * math.log(P2) - tot


def rhs_ir42(alpha, beta, d, H, bonus=0.0):
    """Right side of IR42 (3), optionally with an archimedean bonus term."""
    a, b = float(alpha), float(beta)
    return -(a / (2 * b)) * math.log(d) - a * H / d - (d - 1) / (2 * d) * b * H + bonus


def sector_bonus(alpha, beta, d, gamma, r1=None, rz=None):
    """(d-1)/(2d) (alpha^2/beta log r1 + beta log rz'), sector radii by default."""
    a, b = float(alpha), float(beta)
    r1 = 4 * gamma if r1 is None else r1
    rz = 4 * (1 - gamma) if rz is None else rz
    return (d - 1) / (2 * d) * (a * a / b * math.log(r1) + b * math.log(rz))


def hcal_ir44_q(z, thetas, lams, alpha, mode="mean", alpha_c=0.0):
    """IR44 (2) over Q for z>0, z!=1.  mode: mean (IR44), full, compl (mutants)."""
    z = Fr(z)
    lams = [Fr(x) for x in lams]
    d = len(lams)
    one = 1 - z
    ps = set(pfac(z.numerator)) | set(pfac(z.denominator)) | set(pfac(one.numerator))
    for l in lams:
        ps |= set(pfac(l.numerator)) | set(pfac(l.denominator))
        if l != lams[0]:
            dl = l - lams[0]
            ps |= set(pfac(dl.numerator)) | set(pfac(dl.denominator))
    tot, B = 0.0, 0.0
    for p in ps:
        k = max(vp(one, p), 0)
        if k > 0:
            B += k * math.log(p)
            m = minv([vp(lams[0], p) + alpha * k] + [vp(l - lams[0], p) for l in lams[1:]])
        else:
            m = min(vp(l, p) - t * vp(z, p) for l, t in zip(lams, thetas))
        tot += float(m) * math.log(p)
    zf = float(z)
    zm = abs(z - 1)                                   # exact, no cancellation
    close = zm <= Fr(1, 2)
    J = math.log(zm.denominator) - math.log(zm.numerator) if close else 0.0
    v = [float(l) * math.exp(-float(t) * math.log(zf)) for l, t in zip(lams, thetas)]
    vs = sum(v) / d
    dev = sum((x - vs) ** 2 for x in v)
    dl = math.exp(-float(alpha) * J)
    if mode == "mean":
        P2 = dev + d * dl * dl * vs * vs
    elif mode == "full":
        P2 = dl * dl * (dev + d * vs * vs)
    else:
        dc = math.exp(-float(alpha_c) * J)
        P2 = dc * dc * dev + d * dl * dl * vs * vs
    return 0.5 * math.log(P2) - tot, B, J


def k0_ir44(alpha, beta, d, A):
    a, b = float(alpha), float(beta)
    return (a / (2 * b)) * math.log(d) + a * A / d + (d - 1) / (2 * d) * (
        a * a / b * math.log(8) + b * (A + math.log(8)))


# ------------------------------------------------------------------ stage A0
def stage_A0(args):
    """Custody of the pinned Brox files (needs --brox-repo, a bare clone)."""
    st = Stage("A0")
    if not args.brox_repo:
        st.data["skipped"] = "no --brox-repo given"
        return st
    git = ["git", "--git-dir", args.brox_repo]
    for pin, files in ((BROX_PIN, BROX_NOTES), (BROX_REC, BROX_NOTES), (BROX_REC, BROX_REC_FILES)):
        for path, want in files.items():
            pr = subprocess.run(git + ["show", "%s:%s" % (pin, path)], capture_output=True)
            got = hashlib.sha256(pr.stdout).hexdigest()
            st.check("sha256 %s @%s" % (path, pin[:7]), pr.returncode == 0 and got.startswith(want), got)
    allf = list(BROX_NOTES) + list(BROX_REC_FILES)
    pr = subprocess.run(git + ["diff", "--name-only", BROX_REC, args.brox_head, "--"] + allf,
                        capture_output=True, text=True)
    st.check("IR42-IR46 notes and checkers unchanged from ba5ade0 to " + args.brox_head[:12],
             pr.returncode == 0 and pr.stdout.strip() == "", pr.stdout.strip() or pr.stderr[:200])
    pr = subprocess.run(git + ["rev-parse", args.brox_head], capture_output=True, text=True)
    st.data["brox_head"] = pr.stdout.strip()
    st.mutation("a wrong digest is rejected",
                hashlib.sha256(b"x").hexdigest() == list(BROX_NOTES.values())[0])
    return st


# ------------------------------------------------------------------ stage A1
def dbar(F, x, y, h=1e-5):
    """d/d(zbar) = (d/dx + i d/dy)/2 by central differences."""
    return 0.5 * ((F(x + h, y) - F(x - h, y)) / (2 * h) + 1j * (F(x, y + h) - F(x, y - h)) / (2 * h))


def sff2(p, q, r, x, y):
    """Squared second fundamental forms of the lines e2 and e1 in a rank-two
    bundle with Gram matrix [[p, q], [conj q, r]] in a holomorphic frame."""
    det = p(x, y) * r(x, y) - abs(q(x, y)) ** 2
    b1 = r(x, y) ** 2 * abs(dbar(lambda s, t: q(s, t) / r(s, t), x, y)) ** 2 / det
    b2 = p(x, y) ** 2 * abs(dbar(lambda s, t: q(s, t).conjugate() / p(s, t), x, y)) ** 2 / det
    return b1.real, b2.real


def stage_A1(args):
    """IR42 section 5: the pair-bundle metric and the two secondary forms.

    By Moriwaki, Lemma 7.1, the Bott-Chern class ch2~ of an exact sequence with
    induced metrics is (sqrt(-1)/2pi) tr(A* ^ A), A the second fundamental form.
    Identity (7) of IR42 is therefore the pointwise equality of |A|^2 for the
    two lines L(-J) = <(0,1)> and N(-J) = <(1,0)> of the pair factor."""
    st = Stage("A1")
    rnd = random.Random(20261213)
    # exact Gram entries in the basis (1,1), (f,0), with h = 1/(1-k^2)
    for _ in range(200):
        k = Fr(rnd.randint(1, 98), 99)
        h = 1 / (1 - k * k)
        fr, fi = Fr(rnd.randint(-9, 9), 7), Fr(rnd.randint(-9, 9), 5)
        ff = fr * fr + fi * fi
        g11 = h * (2 - 2 * k)
        g22 = h * ff
        g12sq = (h * (1 - k)) ** 2 * ff
        ok = (g11 == 2 / (1 + k) and g12sq == ff / (1 + k) ** 2 and g11 * g22 - g12sq == h * ff)
        if not ok:
            break
    st.check("Gram entries 2/(1+k), h|f|^2, f/(1+k) and determinant h|f|^2 (200 exact cases)", ok)
    # induced metrics: quotient of N has norm h(1-k^2) = 1, sub L(-J) has norm h
    st.check("quotient norm h(1-k^2)=1 for the lift (1,k)", all(
        (1 / (1 - Fr(j, 50) ** 2)) * (1 - Fr(j, 50) ** 2) == 1 for j in range(1, 50)))

    def kfun(x, y):  # k = sqrt(1-|s|^2), |s|^2 = rho(x,y)|f|^2, f = x+iy
        return math.sqrt(1 - (x * x + y * y) * math.exp(-0.3 * x + 0.2 * y * y) * 0.5)

    def hfun(x, y):
        return 1 / (1 - kfun(x, y) ** 2)

    worst = 0.0
    vals = []
    for _ in range(60):
        x, y = rnd.uniform(-0.55, 0.55), rnd.uniform(-0.55, 0.55)   # |s|^2 < 0.4 here
        if x * x + y * y < 0.01:
            continue
        b1, b2 = sff2(hfun, lambda s, t: complex(-hfun(s, t) * kfun(s, t)), hfun, x, y)
        closed = hfun(x, y) * abs(dbar(lambda s, t: complex(kfun(s, t)), x, y)) ** 2
        worst = max(worst, abs(b1 - b2) / (abs(b1) + 1e-30), abs(b1 - closed) / (abs(b1) + 1e-30))
        vals.append(b1)
    st.check("|A_1|^2 = |A_2|^2 = h |dbar k|^2 at 60 points (rel. err < 1e-6)", worst < 1e-6, worst)
    st.data["sff_rel_err"] = worst
    st.data["sff_sample"] = vals[:3]
    # near J the common form stays bounded: h |dbar k|^2 -> rho/4 at f = 0
    lim = hfun(1e-3, 1e-3) * abs(dbar(lambda s, t: complex(kfun(s, t)), 1e-3, 1e-3, 1e-6)) ** 2
    st.check("h|dbar k|^2 bounded at the divisor (-> rho/4 = 0.125)", abs(lim - 0.125) < 2e-3, lim)

    # mutations: identifications that are not holomorphic isometries break (7)
    x, y = 0.4, -0.3
    b1, b2 = sff2(hfun, lambda s, t: -hfun(s, t) * kfun(s, t) * cmath.exp(1j * (s * s + 2 * t)),
                  hfun, x, y)
    st.mutation("unitary twist exp(i theta(x,y)) of N = L (not holomorphic)",
                abs(b1 - b2) < 1e-6 * abs(b1), (b1, b2))
    b1, b2 = sff2(hfun, lambda s, t: complex(-hfun(s, t) * kfun(s, t)),
                  lambda s, t: hfun(s, t) * (1 + s * s + t * t), x, y)
    st.mutation("non-flat metric c(x,y) on the L factor", abs(b1 - b2) < 1e-6 * abs(b1), (b1, b2))
    return st


# ------------------------------------------------------------------ stage A2
def stage_A2(args):
    """Chern algebra of IR42 sections 5-6 and the constants of IR43 and IR44."""
    st = Stage("A2")
    rnd = random.Random(7)
    ok = okm = True
    for _ in range(300):
        d = rnd.randint(2, 40)
        D2, DF, F2, l1D, l2F = [Fr(rnd.randint(-50, 50), rnd.randint(1, 9)) for _ in range(5)]
        c1sq = D2 + 2 * DF + F2                       # c1(E2) = -D - F
        ch2 = (-l1D + D2 / 2) + (-l2F + F2 / 2)       # two applications of IR42 (7)
        delta = c1sq / (2 * d) - ch2
        ok &= delta == l1D + l2F + DF / d - Fr(d - 1, 2 * d) * (D2 + F2)
        okm &= delta == l1D + l2F - DF / d - Fr(d - 1, 2 * d) * (D2 + F2)
    st.check("(1/2d) c1^2 - ch2 = l1.D + l2.F + D.F/d - (d-1)/(2d)(D^2+F^2)", ok)
    st.mutation("opposite sign of the mixed term D.F/d", okm)

    def bound(al, be, d, A2, AB, B2):
        """Lower bound for H from Delta >= 0 with (A^2, A.B, B^2) unscaled."""
        l1D = al / 2 * math.log(d)
        return -(l1D + al * be * AB / d - (d - 1) / (2 * d) * (al * al * A2 + be * be * B2)) / be

    worst = 0.0
    for _ in range(300):
        al, be = rnd.uniform(0.01, 1), rnd.uniform(0.01, 1)
        d, H = rnd.randint(2, 60), rnd.uniform(0.7, 400)
        worst = max(worst, abs(bound(al, be, d, 0.0, H, -H) - rhs_ir42(al, be, d, H)))
        K = (al / (2 * be)) * math.log(d) + al * H / d + (d - 1) / (2 * d) * (
            be * H + al * al / be * LOG2 + be * math.log(4))
        worst = max(worst, abs(bound(al, be, d, -LOG2, H, -(H + math.log(4))) + K))
        worst = max(worst, abs(bound(al, be, d, -math.log(8), H, -(H + math.log(8)))
                               + k0_ir44(al, be, d, H)))
        g = rnd.uniform(0.05, 0.95)
        worst = max(worst, abs(bound(al, be, d, math.log(4 * g), H, -H + math.log(4 * (1 - g)))
                               - rhs_ir42(al, be, d, H, sector_bonus(al, be, d, g))))
    st.check("IR42 (3), IR43 K, IR44 K_0 and the sector form follow from the intersection "
             "numbers (0,H,-H), (-log2,H_n,-H_n-log4), (-log8,A,-A-log8), "
             "(log r1,H,-H+log rz')", worst < 1e-9, worst)
    # Corollary IR42.2: alpha = 1/q, beta = 1/(dq), and H <= (1/2) log d - G + E
    okc = okcm = True
    for d in range(2, 60):
        for q in range(1, 30):
            al, be = Fr(1, q), Fr(1, d * q)
            cd = Fr(1, 2) + al / (2 * be)
            cH = al / d + Fr(d - 1, 2 * d) * be
            okc &= cd == Fr(d + 1, 2) and cH == Fr(3, 2 * d * q) - Fr(1, 2 * d * d * q)
            okcm &= cH <= Fr(1, d * q)
    st.check("Cor. IR42.2: G <= E + (d+1)/2 log d + (3/(2dq) - 1/(2 d^2 q)) H follows from (3)", okc)
    st.mutation("Cor. IR42.2 with H/(dq) in place of 3H/(2dq)", okcm)
    return st


# ------------------------------------------------------------------ stage A3
def stage_A3(args):
    """IR44 (2): dual norm of a row on the first-modified lattice at a close place."""
    st = Stage("A3")
    rnd = random.Random(11)
    ok = okm = True
    for _ in range(400):
        d = rnd.randint(2, 9)
        v = [Fr(rnd.randint(-30, 30)) for _ in range(d)]
        dl = Fr(rnd.randint(1, 20), 21)
        # Helmert basis of the kernel of the ones row, then the frame delta * 1/sqrt d
        tot = Fr(0)
        for k in range(1, d):
            w = [Fr(1)] * k + [Fr(-k)] + [Fr(0)] * (d - k - 1)
            tot += sum(a * b for a, b in zip(v, w)) ** 2 / (k * (k + 1))
        tot += dl * dl * sum(v) ** 2 / d
        vs = sum(v) / d
        ok &= tot == sum((x - vs) ** 2 for x in v) + d * dl * dl * vs * vs
        if sum((x - vs) ** 2 for x in v) != 0:
            okm &= tot == dl * dl * sum(x * x for x in v)
    st.check("P^2 = sum|v_i - v*|^2 + d delta^2 |v*|^2 (400 exact cases)", ok)
    st.mutation("discount applied to every direction", okm)
    return st


# ------------------------------------------------------------------ stage A4
def gauss_pow(k):
    """(2+i)^k as a pair of integers."""
    x, y = 1, 0
    for _ in range(k):
        x, y = 2 * x - y, x + 2 * y
    return x, y


def h_d2(A, B, nu, de, alpha):
    """Closed form of IR42 (2) for d=2, theta=(0,1/2), a=A^2, b=B^2,
    lambda=(nu, de*A/B), gcd(nu,de)=1, nu*de != 0."""
    c = A * A + B * B
    t = de * A - nu * B
    tot = 0.0
    for p in pfac(c):
        k = vp_int(c, p)
        m = min(Fr(alpha) * k, vp_int(t, p)) if t else Fr(alpha) * k
        tot += float(m) * math.log(p)
    return 0.5 * math.log(nu * nu + de * de) - tot


def stage_A4(args):
    """d=2, labels (0,1/2): exact minimum -alpha H/2, the split family
    A^2+B^2=5^k, the sector refinement, and sharpness of the Koebe constant."""
    st = Stage("A4")
    quick = args.selftest
    N = 12 if quick else 40
    alphas = [Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(49, 50)]
    worst_el, worst_lit, nrows, nlit = 1e9, 0.0, 0, 0
    minima = {}
    rnd = random.Random(5)
    for A in range(1, 6 if quick else 13):
        for B in range(1, 6 if quick else 13):
            if math.gcd(A, B) != 1:
                continue
            H = math.log(A * A + B * B)
            for al in alphas:
                best = 1e9
                for nu in range(1, N + 1):
                    for de in range(-N, N + 1):
                        if de == 0 or math.gcd(nu, de) != 1:
                            continue
                        hv = h_d2(A, B, nu, de, al)
                        nrows += 1
                        best = min(best, hv)
                        worst_el = min(worst_el, hv + float(al) * H / 2)
                        if rnd.random() < (0.02 if quick else 0.004):
                            lit = hcal_ir42(A * A, B * B, [Fr(0), Fr(1, 2)],
                                            [Fr(nu), Fr(de * A, B)], al)
                            worst_lit = max(worst_lit, abs(lit - hv))
                            nlit += 1
                minima[(A, B, al)] = best
    st.check("closed form equals the literal IR42 (2) (%d sampled rows)" % nlit,
             worst_lit < 1e-9, worst_lit)
    st.check("H >= -alpha H/2 on %d rows (elementary bound, min margin >= 0)" % nrows,
             worst_el > -1e-9, worst_el)
    # equality on the split family
    eq_ok, eq_n = True, 0
    for k in range(2, 13):
        A0, B0 = gauss_pow(k)
        A, B = abs(A0), abs(B0)
        for j in range(1, k + 1):
            n0, d0 = gauss_pow(j)
            nu, de = (n0 if A0 > 0 else -n0), (d0 if B0 > 0 else -d0)
            al = Fr(j, k)
            div = (de * A - nu * B) % 5 ** j == 0 and nu * nu + de * de == 5 ** j
            hv = h_d2(A, B, nu, de, al)
            eq_ok &= div and abs(hv + float(al) * k * LOG5 / 2) < 1e-9
            eq_n += 1
    st.check("equality H = -alpha H/2 on A^2+B^2=5^k with alpha=j/k (%d cases)" % eq_n, eq_ok)
    k, A0, B0 = 6, *gauss_pow(6)
    lit = hcal_ir42(A0 * A0, B0 * B0, [Fr(0), Fr(1, 2)],
                    [Fr(gauss_pow(3)[0] * (1 if A0 > 0 else -1)),
                     Fr(gauss_pow(3)[1] * (1 if B0 > 0 else -1) * abs(A0), abs(B0))], Fr(1, 2))
    st.check("literal IR42 (2) at k=6, alpha=1/2 gives -(3/2) log 5", abs(lit + 1.5 * LOG5) < 1e-9, lit)
    # IR42 (3) and its sector refinement against the scanned minima
    w3, ws, ngrid = 1e9, 1e9, 0
    for (A, B, al), best in minima.items():
        H = math.log(A * A + B * B)
        for bj in range(1, 40):
            be = Fr(bj, 40)
            if al + be > 1:
                continue
            w3 = min(w3, best - rhs_ir42(al, be, 2, H))
            for g in (0.02, 0.1, 0.3, 0.5, 0.7, 0.9, 0.98,
                      float(al * al / (al * al + be * be))):
                ws = min(ws, best - rhs_ir42(al, be, 2, H, sector_bonus(al, be, 2, g)))
                ngrid += 1
    st.check("IR42 (3) holds on the scanned minima (min margin > 0)", w3 > 0, w3)
    st.check("sector refinement holds on the scanned minima (%d parameter points)" % ngrid,
             ws > -1e-9, ws)
    st.data.update(min_margin_ir42=w3, min_margin_sector=ws, rows=nrows)
    # sharpness: on A+iB=(2+i)^k the row nu+i*de=(2+i)^(k-1) has H = -alpha H/2
    # with alpha=(k-1)/k, beta=1/k (so alpha+beta=1, the separation of the labels)
    def sharp_row(k):
        j = k - 1
        A0, B0 = gauss_pow(k)
        n0, d0 = gauss_pow(j)
        A, B = abs(A0), abs(B0)
        nu, de = (n0 if A0 > 0 else -n0), (d0 if B0 > 0 else -d0)
        exact = (A * A + B * B == 5 ** k and nu * nu + de * de == 5 ** j
                 and (de * A - nu * B) % 5 ** j == 0 and math.gcd(nu, de) == 1
                 and math.gcd(A, B) == 1 and nu * de != 0)
        return exact, 0.5 * j * LOG5 - j * LOG5, k * LOG5, Fr(j, k), Fr(1, k)

    exact, actual, H, al, be = sharp_row(50)
    st.check("exact data of the sharp row at k=50 (integers)", exact)
    gaps = {}
    for g in (0.5, 0.9, 0.99, 0.999, float(al * al / (al * al + be * be))):
        gaps["%.6f" % g] = actual - rhs_ir42(al, be, 2, H, sector_bonus(al, be, 2, g))
    st.check("sector refinement at the sharp row: slack >= 0 for every gamma tried",
             min(gaps.values()) > 0, gaps)
    st.data["sharp_row_slack_sector"] = gaps
    st.data["sharp_row_slack_disks"] = actual - rhs_ir42(al, be, 2, H)
    caps = {}
    for k, r1 in ((50, 4.5), (100, 4.2), (1000, 4.02), (4000, 4.004)):
        exact, actual, H, al, be = sharp_row(k)
        a_, b_ = float(al), float(be)
        caps[k] = math.exp((2 * a_ * LOG2 + b_ * b_ * H - b_ * b_ * math.log(1e-6)) / (a_ * a_))
        mut = rhs_ir42(al, be, 2, H, sector_bonus(al, be, 2, 0.5, r1=r1, rz=1e-6))
        st.mutation("conformal radius r1=%.3f > 4 (Koebe), second radius 1e-6, sharp row k=%d"
                    % (r1, k), (not exact) or mut <= actual, mut - actual)
    st.data["largest_r1_compatible_with_sharp_row"] = caps
    exact, actual, H, al, be = sharp_row(4000)
    ok4 = rhs_ir42(al, be, 2, H, sector_bonus(al, be, 2, 0.5, r1=4.0, rz=1e-6)) <= actual
    st.check("r1 = 4 itself is not refuted by the sharp rows (k=4000)", exact and ok4)
    return st


# ------------------------------------------------------------------ stage A5
def stage_A5(args):
    """No free discount on the orthogonal complement: z_q = ((q+1)/q)^2 over Q,
    d=2, labels (0,1/2), zero-mean row (1, -(q+1)/q) at the close place."""
    st = Stage("A5")
    th = [Fr(0), Fr(1, 2)]
    ok, tight, worst = True, [], 1e9
    for q in (5, 6, 10, 21, 100, 1000, 10 ** 6, 10 ** 9):
        z = Fr(q + 1, q) ** 2
        w = Fr(q + 1, q)
        for al, be in ((Fr(1, 2), Fr(1, 2)), (Fr(1, 2), Fr(1, 4)), (Fr(1, 4), Fr(1, 8))):
            hv, B, J = hcal_ir44_q(z, th, [Fr(1), -w], al)
            A = B + J
            ok &= abs(hv - (0.5 * LOG2 - float(al) * math.log(2 * q + 1))) < 1e-9
            ok &= abs(A - 2 * math.log(q)) < 1e-9 and abs(B - math.log(2 * q + 1)) < 1e-9
            marg = hv + k0_ir44(al, be, 2, A)
            worst = min(worst, marg)
            tight.append((q, float(al), float(be), marg - float(be) / 2 * math.log(q)))
    st.check("H(1,-w) = (1/2)log 2 - alpha log(2q+1), B = log(2q+1), A = 2 log q", ok)
    st.check("IR44 (3) holds on the zero-mean row (min margin > 0)", worst > 0, worst)
    spread = max(t[3] for t in tight) - min(t[3] for t in tight)
    st.check("margin = (beta/2) log q + O(1): spread of margin - (beta/2)log q below 2.5",
             spread < 2.5, spread)
    st.data["tightness"] = tight[:6]
    # row scan: (3) with the mean-direction metric, all coprime rows in a box
    wscan, nscan = 1e9, 0
    N = 6 if args.selftest else 25
    for q in (5, 7, 12, 38, 100):
        z, w = Fr(q + 1, q) ** 2, Fr(q + 1, q)
        for nu in range(1, N + 1):
            for mu in range(-N, N + 1):
                if mu == 0 or math.gcd(nu, mu) != 1:
                    continue
                for al, be in ((Fr(1, 2), Fr(1, 2)), (Fr(1, 2), Fr(1, 4))):
                    hv, B, J = hcal_ir44_q(z, th, [Fr(nu), mu * w], al)
                    wscan = min(wscan, hv + k0_ir44(al, be, 2, B + J))
                    nscan += 1
    st.check("IR44 (3) on %d rows of the family (min margin > 0)" % nscan, wscan > 0, wscan)
    st.data["scan_min_margin"] = wscan
    # mutations: a discount on the zero-mean direction
    al, be = Fr(1, 2), Fr(1, 2)

    def first_violation(mode, ac):
        for e in range(1, 13):
            q = 10 ** e
            hv, B, J = hcal_ir44_q(Fr(q + 1, q) ** 2, th, [Fr(1), -Fr(q + 1, q)], al, mode, ac)
            if hv < -k0_ir44(al, be, 2, B + J):
                return q
        return None

    qf = first_violation("full", 0)
    st.mutation("full discount delta on all directions (violated at q=%s)" % qf, qf is None)
    qc = first_violation("compl", 0.4)
    st.mutation("complement discount exponent 0.4 > beta/2 (violated at q=%s)" % qc, qc is None)
    st.check("complement exponent 0.2 < beta/2: no violation up to q=10^12",
             first_violation("compl", 0.2) is None)
    st.data.update(q_full=qf, q_compl=qc)
    return st


# ------------------------------------------------------------------ stage A6
def stage_A6(args):
    """IR44 and the adaptive bounds on the BIG7 split family (Dexter's boxes)."""
    st = Stage("A6")
    rows = []
    for (m, h, X, b) in DEXTER:
        H = 5 ** h * X
        a, c = (H - b) // 2, (H + b) // 2
        st.check("b^2+4ac=H^2, so |u|=1 and |1-z|=1 (m=%d,h=%d)" % (m, h), b * b + 4 * a * c == H * H)
        phi = math.acos(b / H)
        hz = 2 * math.log(H) + max(0.0, math.log(2 * abs(math.sin(2 * phi))))
        halfdisc = 0.5 * math.log(4 * a * c)          # K = Q(sqrt(-ac)), disc = -4ac
        lhs = math.log(hz)
        Bc = 2 * math.log(H)                           # finite contact with 1, normalized
        W = 0.5 * (math.log(a * c) + 2 * math.log(b) + 2 * math.log(5 * X))
        # modulus p_5^{floor(4 h alpha)} against the discriminant term
        alpha_needed = (0.25 * math.log(4 * a * c)) / (2 * h * LOG5)
        Wq = math.log(a) + math.log(b) + math.log(c)   # rational triple, squarefree legs
        ir43 = (math.sqrt(8 / 3) + 0.5) * math.sqrt(Wq * math.log(Wq))
        rows.append(dict(m=m, h=h, h_z=hz, log_h_z=lhs, half_log_disc=halfdisc,
                         vacuity_margin=halfdisc - lhs, A=Bc, J=0.0, W=W,
                         alpha_needed_vs_disc=alpha_needed,
                         loglog_c=math.log(math.log(c)), ir43_main=ir43,
                         surface_T_floor=2e6, log_c=math.log(c)))
        st.check("IR44 (1) is implied by its discriminant term alone (m=%d,h=%d)" % (m, h),
                 halfdisc > lhs, (halfdisc, lhs))
        st.check("|A - h(z)| <= log 4 (m=%d,h=%d)" % (m, h), abs(Bc - hz) <= math.log(4) + 1e-12)
        st.check("SURFACE 1.1 small-height branch: log c <= 2T with T >= 10^6", math.log(c) < 2e6)
        st.check("IR43 main term exceeds log log c on the rational triple", ir43 > math.log(math.log(c)))
    st.data["rows"] = rows
    st.mutation("claim: IR44 (1) is informative on the split family "
                "(left side exceeds the discriminant term)",
                any(r["log_h_z"] > r["half_log_disc"] for r in rows))
    return st


# ------------------------------------------------------------------ stage A7
def stage_A7(args):
    """Decoys: the separation hypothesis (1) of IR42 cannot be dropped."""
    st = Stage("A7")
    al = be = Fr(1, 2)
    a, b = 5 ** 6 - 4 ** 2 * 3, 4 ** 2 * 3   # any coprime pair with c = 5^6
    c = a + b
    hv = hcal_ir42(a, b, [Fr(0), Fr(0)], [Fr(1), Fr(1)], al)
    st.check("equal labels: H(1,1) = (1/2)log 2 - alpha log c", abs(hv - (0.5 * LOG2 - 0.5 * math.log(c))) < 1e-9)
    st.mutation("IR42 (3) without separation, labels (0,0), row (1,1)",
                hv >= rhs_ir42(al, be, 2, math.log(c)), hv - rhs_ir42(al, be, 2, math.log(c)))
    a, b = 10 ** 9, 10 ** 9 + 1
    hv = hcal_ir42(a, b, [Fr(0), Fr(1, 16)], [Fr(1), Fr(1)], al)
    st.mutation("IR42 (3) with gap 1/16 < (alpha+beta)/d = 1/2, row (1,1)",
                hv >= rhs_ir42(al, be, 2, math.log(a + b)), hv - rhs_ir42(al, be, 2, math.log(a + b)))
    hv = hcal_ir42(a, b, [Fr(0), Fr(1, 2)], [Fr(1), Fr(1)], al)
    st.check("same data with the admissible gap 1/2 satisfies (3)", hv >= rhs_ir42(al, be, 2, math.log(a + b)))
    return st


# ------------------------------------------------------------------ stage A8
ABC_TRIPLES = [
    (2, 3 ** 10 * 109, 23 ** 5),
    (11 ** 2, 3 ** 2 * 5 ** 6 * 7 ** 3, 2 ** 21 * 23),
    (19 * 1307, 7 * 29 ** 2 * 31 ** 8, 2 ** 8 * 3 ** 22 * 5 ** 4),
    (283, 5 ** 11 * 13 ** 2, 2 ** 8 * 3 ** 8 * 17 ** 3),
    (1, 2 * 3 ** 7, 5 ** 4 * 7),
    (7 ** 3, 3 ** 10, 2 ** 11 * 29),
]


def ir43_prep(a, b, c, leg):
    """Chart data of IR43 section 1 for the modulus leg n = c or n = b."""
    x, y, n = (a, b, c) if leg == "c" else (c, a, b)
    return (math.log(n), [(vp_int(n, p), math.log(p)) for p in pfac(n)],
            sum(math.log(p) for p in pfac(x) + pfac(y)),
            sorted(abs(vp_int(x, p) - vp_int(y, p)) for p in pfac(x) + pfac(y)))


def ir43_slack(prep, d, M, alpha, beta):
    """IR43 section 2.  Returns (hypothesis, slack) with
    slack = B0 + log(4M) + inf_u(u + m(u) log M) - log(1/(alpha+beta)),
    which the finite criterion (3) asserts to be >= 0 whenever log Q > B0."""
    Hn, nfac, Wxy, es = prep
    logQ = sum(math.floor(alpha * v) * lp for v, lp in nfac)
    K = (alpha / (2 * beta) * math.log(d) + alpha * Hn / d + (d - 1) / (2 * d) * beta * Hn
         + (d - 1) / (2 * d) * (alpha * alpha / beta * LOG2 + beta * math.log(4)))
    B0 = 0.5 * math.log(d) + Wxy / M + K
    J = math.log(M) * len([e for e in es if e > 1])          # u = 0
    for e in es:                                              # u = log e
        J = min(J, math.log(e) + math.log(M) * len([f for f in es if f > e]))
    return logQ > B0, B0 + math.log(4 * M) + J - math.log(1 / (alpha + beta))


def stage_A8(args):
    """IR43/IR44 bookkeeping: the two constants, the leg optimisation, and how
    far real triples are from testing the finite criterion (3) of IR43."""
    st = Stage("A8")
    c2, c3 = math.sqrt(8 / 3) + 0.5, 4 / 3 + 1 / math.sqrt(6)
    st.check("two-leg constant sqrt(8/3)+1/2 = 2.13299...", abs(c2 - 2.132993161855452) < 1e-12, c2)
    st.check("three-leg constant 4/3+1/sqrt(6) = 1.74158...", abs(c3 - 1.741581623797196) < 1e-12, c3)
    # leg optimisation: bound_n = sqrt(Pi - p_n) + sqrt(w_n/2), sum w = 1, sum p = Pi <= 8/3
    N = 12 if args.selftest else 30
    simplex = [(i / N, j / N, (N - i - j) / N) for i in range(N + 1) for j in range(N + 1 - i)]
    best3, best2 = 0.0, 0.0
    for w in simplex:
        for f in simplex:
            p = [8 / 3 * t for t in f]
            legs = [math.sqrt(8 / 3 - p[k]) + math.sqrt(w[k] / 2) for k in range(3)]
            best3 = max(best3, min(legs))
            best2 = max(best2, min(legs[1], legs[2]))
    st.check("sup over the grid of the three-leg minimum is 4/3+1/sqrt(6)",
             abs(best3 - c3) < 1e-9, best3)
    st.check("sup over the grid of the two-leg minimum is sqrt(8/3)+1/2",
             abs(best2 - c2) < 1e-9, best2)
    st.mutation("claim: two legs already give 4/3+1/sqrt(6)", best2 <= c3 + 1e-9, best2 - c3)
    # threshold for a violation of (3): log n > C * log rad(xy)
    best = (1e99, None)
    for d in range(2, 12):
        for i in range(1, 2000):
            rho = i / 1000.0
            if rho >= 2:
                break
            tmin = d * math.log(d) / (2 * (d - 1)) * (1 + 1 / rho) / (1 - rho / 2)
            phi = math.log(4 * math.e) + math.log(tmin * (1 + rho)) + tmin
            if phi < best[0]:
                best = (phi, (d, rho, tmin))
    C = math.exp(best[0])
    st.data["violation_threshold"] = dict(log_C=best[0], C=C, d=best[1][0], rho=best[1][1],
                                          t_min=best[1][2])
    st.check("a violation of IR43 (3) needs log n > C log rad(xy) with C > 600", C > 600, C)
    # direct scan on six of the best known triples, both charts
    worst, nhyp, ntot, qual = 1e99, 0, 0, []
    ds = (2, 3, 5, 9) if args.selftest else (2, 3, 4, 5, 7, 10, 16, 30)
    grid = [k / 40 for k in range(1, 41)] + [1 / 80, 1 / 200, 1 / 1000]
    for (a, b, c) in ABC_TRIPLES:
        ok = a + b == c and math.gcd(a, b) == 1 and 0 < a < b
        st.check("triple %d + %d = %d is primitive" % (a, b, c), ok)
        W = sum(math.log(p) for p in pfac(a * b * c))
        qual.append(math.log(c) / W)
        for leg in ("c", "b"):
            prep = ir43_prep(a, b, c, leg)
            for d in ds:
                for M in (2, 3, 8, 30, 1000):
                    for al in grid:
                        for be in grid:
                            hyp, sl = ir43_slack(prep, d, M, al, be)
                            ntot += 1
                            if hyp:
                                nhyp += 1
                                worst = min(worst, sl)
    st.check("no violation of the finite criterion on the six triples "
             "(%d parameter points, hypothesis holds at %d)" % (ntot, nhyp), worst > 0, worst)
    st.data.update(scan_points=ntot, hypothesis_points=nhyp, min_slack=worst, qualities=qual)
    st.check("all six triples have log n / log rad(xy) far below the threshold",
             all(math.log(c) / math.log(2) < C for (_, _, c) in ABC_TRIPLES))

    # area inequality used in Lemma IR43.2: J = inf_u (u + m(u) log M) <= sqrt(2 P log M),
    # m(u) = #{e > exp(u)}, P = sum of log e
    def jinf(es, M):
        J = math.log(M) * len([e for e in es if e > 1])
        for e in es:
            J = min(J, math.log(e) + math.log(M) * len([f for f in es if f > e]))
        return J

    rnd, worstA = random.Random(43), 0.0
    for _ in range(400 if args.selftest else 4000):
        es = [max(1, int(math.exp(rnd.uniform(0, rnd.choice((1, 3, 8, 20))))))
              for _ in range(rnd.randint(1, 40))]
        M = rnd.choice((2, 3, 8, 30, 1000))
        P = sum(math.log(e) for e in es)
        if P > 0:
            worstA = max(worstA, jinf(es, M) / math.sqrt(2 * P * math.log(M)))
    st.check("area inequality inf_u (u + m(u) log M) <= sqrt(2 P log M) on random exponent sets",
             0 < worstA <= 1 + 1e-12, worstA)
    stair = [3 ** i for i in range(1, 41)]
    Js, Ps = jinf(stair, 3), sum(math.log(e) for e in stair)
    st.check("the factor 2 is nearly attained on the staircase e_i = M^i (ratio > 0.98)",
             0.98 < Js / math.sqrt(2 * Ps * math.log(3)) <= 1, Js / math.sqrt(2 * Ps * math.log(3)))
    st.mutation("area inequality without the factor 2", Js <= math.sqrt(Ps * math.log(3)),
                Js / math.sqrt(Ps * math.log(3)))
    st.data["area_ratio_max_random"] = worstA
    return st


# ------------------------------------------------------------------ stage A9
def circ_gaps(thetas):
    s = sorted(Fr(t) % 1 for t in thetas)
    return sorted([s[i + 1] - s[i] for i in range(len(s) - 1)] + [1 - s[-1] + s[0]], reverse=True)


def rhs_bs18(thetas, d, hz):
    """Right side of the register entry BS-18 (one row, IR44 spacing): -g2 h(z) - (1/2) log(2 + g2^2/d),
    g2 the second largest circular gap of the labels, counting ties."""
    g2 = float(circ_gaps(thetas)[1])
    return -g2 * hz - 0.5 * math.log(2 + g2 * g2 / d)


def stage_A9(args):
    """Where the surface inequality goes beyond the unconditional pre-surface bound BS-18:
    coefficient of the height, consecutive minimal labels, and a sparse label set."""
    st = Stage("A9")
    ok = okm = True
    for d in range(2, 60):
        for (al, be) in ((Fr(1, 3), Fr(1, 7)), (Fr(3, 4), Fr(1, 4)), (Fr(1, 50), Fr(1, 9)), (Fr(1), Fr(1))):
            surf = al / d + Fr(d - 1, 2 * d) * be
            two = (al + be) / d
            ok &= surf - two == be * Fr(d - 3, 2 * d)
            okm &= surf < two
    st.check("height coefficients: [alpha/d + (d-1) beta/(2d)] - (alpha+beta)/d = beta (d-3)/(2d)", ok)
    st.mutation("the surface coefficient is below the two-column coefficient for every d >= 2", okm)
    # consecutive labels at the minimal spacing, d >= 3, alpha >= beta: BS-18 implies IR42 (3) for all H
    worst = 1e9
    for d in range(3, 41):
        for i in range(1, 21):
            for jb in range(1, i + 1):
                al, be = Fr(i, 20), Fr(jb, 20)
                D = (al + be) / d
                if al + be > 1:                      # spacing (1) needs the wrap-around gap >= D
                    continue
                th = [k * D for k in range(d)]
                for H in (0.0, 0.7, 3.0, 20.0, 400.0, 1e5):
                    worst = min(worst, rhs_bs18(th, d, H) - rhs_ir42(al, be, d, H))
    st.check("d >= 3, alpha >= beta, consecutive minimal labels: the BS-18 bound is at least the "
             "IR42 (3) bound for every H >= 0 (h(z) <= H)", worst >= 0, worst)
    # literal IR42 heights against BS-18 on small data (reading check, no new claim)
    cases = [(1, 8), (5, 27), (1, 80)] if args.selftest else [(1, 8), (5, 27), (1, 80), (13, 243), (1, 1023)]
    sets = [(3, (Fr(0), Fr(1, 10), Fr(2, 10)), Fr(1, 4)), (3, (Fr(0), Fr(1, 3), Fr(2, 3)), Fr(3, 4)),
            (3, (Fr(0), Fr(1, 12), Fr(1, 2)), Fr(1, 5)), (2, (Fr(0), Fr(1, 2)), Fr(3, 4)),
            (4, (Fr(0), Fr(1, 8), Fr(2, 8), Fr(3, 8)), Fr(2, 5))]
    wm, rows = 1e9, 0
    for (a, b) in cases:
        for (d, th, al) in sets:
            N = (7 if d <= 3 else 4) if not args.selftest else (4 if d <= 3 else 2)
            rng = [x for x in range(-N, N + 1) if x]
            best = 1e9
            for lam in itertools.product(rng, repeat=d):
                if lam[0] < 0:
                    continue
                best = min(best, hcal_ir42(a, b, th, lam, al))
                rows += 1
            wm = min(wm, best - rhs_bs18(th, d, math.log(max(a, b))))
    st.check("no row of the scan lies below the BS-18 bound (%d rows)" % rows, wm > 0, wm)
    st.data.update(scan_rows=rows, min_margin_bs18=wm, min_gap_consecutive=worst)
    # sparse labels: the pre-surface bound is far below the surface bound, so (3) carries the load there
    th, al, be, d, H = (Fr(0), Fr(1, 12), Fr(1, 2)), Fr(1, 5), Fr(1, 20), 3, 50.0
    st.check("labels (0, 1/12, 1/2): minimal gap (alpha+beta)/d, second gap 5/12",
             circ_gaps(th)[1] == Fr(5, 12) and min(circ_gaps(th)) == (al + be) / d)
    st.mutation("BS-18 also reaches IR42 (3) on the sparse labels (0, 1/12, 1/2) at H = 50",
                max(rhs_bs18(th, d, H), -float(al) * H) >= rhs_ir42(al, be, d, H),
                (rhs_bs18(th, d, H), -float(al) * H, rhs_ir42(al, be, d, H)))
    # d = 2, antipodal labels (0, 1/2), arbitrary coprime a, b: with Q = a X^2 + b Y^2 one has
    # v_p(Q) >= 2 m_p + v_p(a) (p | a), >= 2 m_p (p | b or p prime to abc), >= 2 m_p - alpha v_p(c) (p | c),
    # hence H >= -alpha H / 2 for every row (elementary, no surface theory)
    pairs = [(1, 8), (5, 27), (1, 80), (7, 18), (13, 243)] if args.selftest else \
        [(1, 8), (5, 27), (1, 80), (7, 18), (13, 243), (2, 123), (3, 5 ** 5 - 3), (11, 3 ** 7 - 11),
         (4, 5 ** 6 - 4), (2 ** 5, 7 ** 4 - 2 ** 5), (3 ** 4, 2 ** 11 - 3 ** 4)]
    N2 = 12 if args.selftest else 36
    wd2, nd2, loc_ok, loc_mut, eq_row = 1e9, 0, True, True, None
    th2 = (Fr(0), Fr(1, 2))
    for (a, b) in pairs:
        c = a + b
        Hc = math.log(c)
        okp = math.gcd(a, b) == 1
        for al in (Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(1)):
            for X in range(1, N2 + 1):
                for Y in range(-N2, N2 + 1):
                    if Y == 0 or math.gcd(X, Y) != 1:
                        continue
                    hv = hcal_ir42(a, b, th2, (X, Y), al)
                    nd2 += 1
                    marg = hv + float(al) * Hc / 2
                    if marg < wd2:
                        wd2, eq_row = marg, (a, b, str(al), X, Y)
                    Q = a * X * X + b * Y * Y
                    for pr in pfac(c):
                        k = vp_int(c, pr)
                        mp = min(vp_int(X, pr) + al * k, vp_int(Y - X, pr)) if Y != X else vp_int(X, pr) + al * k
                        loc_ok &= okp and vp_int(Q, pr) >= 2 * mp - al * k
                        loc_mut &= vp_int(Q, pr) >= 2 * mp
    st.check("d = 2, labels (0, 1/2), any coprime a, b: v_p(a X^2 + b Y^2) >= 2 m_p - alpha v_p(c) at p | c "
             "(%d rows)" % nd2, loc_ok)
    st.check("d = 2, labels (0, 1/2), any coprime a, b: H >= -alpha H/2 on every row, with equality "
             "attained", -1e-9 < wd2 < 1e-9, (wd2, eq_row))
    st.data.update(d2_rows=nd2, d2_min_margin=wd2, d2_equality_row=eq_row)
    st.mutation("the local inequality at p | c holds without the term alpha v_p(c)", loc_mut)
    st.mutation("d = 2, labels (0, 1/2): H >= -alpha H/2 + 0.05 on every row", wd2 >= 0.05, wd2)
    return st


# ------------------------------------------------------------------ stage B1
GP_LIB = r'''
strip(x,pl)={my(n=numerator(x),dn=denominator(x));for(i=1,#pl,n/=pl[i]^valuation(n,pl[i]);dn/=pl[i]^valuation(dn,pl[i]));n/=2^valuation(n,2);dn/=2^valuation(dn,2);abs(n)==1&&abs(dn)==1};
chk(m,h,X,b,dornf)={
  my(U=16*5^((m+2)*(h-1)/4),H=5^h*X,a,c,T,R=m*(h-1)/4,nf,r,om,u,z,w,v,Y,d,g,eta0,eta0c,ps,V,tt,De,s,Q,al,pl,fT,t2,Vp,dec,P,n,tp,t0=getabstime(),pi2,gam,M,Nx,k2,den,rd);
  a=(H-b)/2; c=(H+b)/2; T=H^4+32*H^2*b^2-32*b^4;
  print("EX ",m," ",h," ",X," ",b);
  print("BOX ",[3*U<=4*H,H<=U,U<=4*b,3*b<=U,H%16==3,b%16==1,h%4==1,(X*b)%5!=0,gcd(H,b)==1,a*c>=5^(2*R),(a*c/2)%4==1]);
  tp=ispseudoprime(T);
  fT=if(tp,Mat([T,1]),factor(T));
  print("SQF ",[issquarefree(X),issquarefree(a),issquarefree(b),issquarefree(c),vecmax(fT[,2])==1,tp,if(#Str(T)<70,isprime(T),-1)]);
  print("COP ",[gcd(X,a*b*c*T)==1,gcd(a,b*c*T)==1,gcd(b,c*T)==1,gcd(c,T)==1]);
  pl=setminus(Set(concat([factor(a)[,1]~,factor(b)[,1]~,factor(c)[,1]~,factor(X)[,1]~,[5],fT[,1]~])),[2]);
  addprimes(pl);
  nf=nfinit(y^4+4*b^2*a*c);
  r=Mod(y,nf.pol); om=-r^2/(2*b); u=(b+2*om)/H; z=1-u^4; w=2*r*u/H;
  v=(1+2*u^2*w)/(2*u^4-1); Y=1-v^4; d=1-2*Y; g=64*v^4*Y; eta0=2*b^2-H^2+12*b*om; eta0c=2*b^2-H^2-12*b*om;
  print("ID om2 ",om^2==-a*c);
  print("ID rho2 ",r^2==-2*b*om);
  print("ID w2z ",w^2==z);
  print("ID vrecip ",(1-2*z)*(1+v^2)==2*v);
  print("ID eta ",H^4*(2*u^4-1)==(b+2*om)^2*eta0);
  print("ID etanorm ",norm(eta0)==T^2);
  print("ID zform ",z==-8*b*om*u^2/H^2);
  print("ID unorm ",u*(b-2*om)/H==1);
  print("DISCK ",abs(nf.disc)==2^11*(a*c/2)^3*b^2," ",nf.sign==[0,2]);
  print("SUPP ",[strip(norm(g),pl),strip(norm(u),pl),strip(norm(v),pl)]);
  ps=Mod(x,x^8-g); V=(1-ps^4/4)/d; tt=ps*(1+V)/(2*v^2); De=tt*d/V; s=16*(d^2-1)/d^4;
  print("ID fermat ",V^4+tt^4==1);
  print("ID Vrecip ",d*(1+V^2)==2*V);
  print("ID elim ",tt^8-s*tt^4+s==0);
  print("ID elimform ",s==-64*Y*(1-Y)/d^4);
  print("MUT elimsign ",tt^8+s*tt^4-s==0);
  print("ID partner ",tt^4+(1-1/V^4)==s && tt^4*(1-1/V^4)==s);
  print("ID delta8 ",De^8*V^4==g*d^4);
  print("MUT delta8sign ",De^8*V^4==-g*d^4);
  print("ID psidef ",ps==2*v^2*tt/(1+V));
  print("ID VVrecip ",V*((1+ps^4/4)/d)==1);
  t2=Mod(x,x^4-Y); Vp=(v^2+t2^2)/(v^2-t2^2);
  print("ID plusV ",d*(1+Vp^2)==2*Vp);
  print("ID plust2 ",t2^2==(d*Vp-1)/(2*v^2));
  print("ID plusm2 ",(1-Vp^4)*d^2+8*v^2*Vp^2*t2^2==0);
  print("MUT plusp2 ",(1-Vp^4)*d^2-8*v^2*Vp^2*t2^2==0);
  Q=1/((a*c/2)*b*X*5^((h+1)/2))^m;
  al=Q*eta0^m*5^R/v^(2*m);
  for(i=1,#pl,
    dec=idealprimedec(nf,pl[i]);
    for(k=1,#dec,
      P=dec[k];
      n=P.e*valuation(Q,pl[i])+m*nfeltval(nf,eta0,P)+R*P.e*valuation(5,pl[i])-2*m*nfeltval(nf,v,P);
      print("ROW ",pl[i]," ",P.e," ",P.f," ",idealval(nf,nf.diff,P)," ",nfeltval(nf,g,P)," ",nfeltval(nf,d,P)," ",nfeltval(nf,u,P)," ",nfeltval(nf,v,P)," ",nfeltval(nf,eta0,P)," ",n," ",nfeltval(nf,al,P)," ",nfeltval(nf,eta0c,P))));
  dec=idealprimedec(nf,2);
  P=dec[1];
  print("ROW 2 ",P.e," ",P.f," ",idealval(nf,nf.diff,P)," ",nfeltval(nf,g,P)," ",nfeltval(nf,d,P)," ",nfeltval(nf,u,P)," ",nfeltval(nf,v,P)," ",nfeltval(nf,eta0,P)," ",nfeltval(nf,al,P)," ",nfeltval(nf,al,P)," ",nfeltval(nf,eta0c,P));
  print("DY ",#dec," ",nfeltval(nf,r,P)," ",nfeltval(nf,z,P)," ",nfeltval(nf,Y,P)," ",nfeltval(nf,2,P)," ",nfeltval(nf,om,P));
  pi2=nfbasistoalg(nf,idealappr(nf,Mat([P,1])));
  gam=g^3/pi2^128;
  M=charpoly(gam);
  Nx=subst(M,x,x^8);
  print("EIS ",nfeltval(nf,pi2,P)," ",vector(4,i,valuation(polcoeff(M,i-1),2))," ",valuation(poldisc(Nx),2));
  k2=nffactor(nf,x^2+2);
  if(#k2[,1]==2, print("K2 triv"), print("K2 ",idealnorm(nf,rnfdisc(nf,x^2+2)[1])));
  if(dornf,
    den=denominator(content(nfalgtobasis(nf,g)));
    rd=rnfdisc(nf,x^8-g*den^8);
    print("RNF ",abs(nf.disc)^8*idealnorm(nf,rd[1])==2^191*(a*c/2)^31*b^30*(5*X)^20*T^4," ",valuation(idealnorm(nf,rd[1]),2)));
  print("TIME ",getabstime()-t0);
  print("END");
};
findex(m,h,ix,ib,nx,nb)={
  my(U=16*5^((m+2)*(h-1)/4),q=5^h,X0,b0,X,b,H,a,c,T,cnt=0,tried=0);
  X0=ceil(3*U/(4*q))+ix; X0+=(7-X0)%16; b0=ceil(U/4)+ib; b0+=(1-b0)%16;
  for(i=0,nx-1,
    X=X0+16*i; H=q*X;
    if(4*H>4*U || X%5==0 || !issquarefree(X), next);
    for(k=0,nb-1,
      b=b0+16*k;
      if(3*b>U, break);
      if(b%5==0 || gcd(H,b)>1, next);
      tried++;
      T=H^4+32*H^2*b^2-32*b^4;
      if(!ispseudoprime(T), next);
      a=(H-b)/2; c=(H+b)/2;
      if(issquarefree(a)&&issquarefree(b)&&issquarefree(c),
        print("FOUND ",m," ",h," ",X," ",b," ",tried); return([X,b]))));
  print("NOTFOUND ",m," ",h," ",tried); 0
};
dens(m,h,nx,nb)={
  my(U=16*5^((m+2)*(h-1)/4),q=5^h,X0,b0,X,b,H,a,c,T,tot=0,ok=0,okp=0,NX,NB);
  X0=ceil(3*U/(4*q)); X0+=(7-X0)%16; b0=ceil(U/4); b0+=(1-b0)%16;
  NX=floor((U/q-X0)/16); NB=floor((U/3-b0)/16);
  for(i=0,nx-1,
    X=X0+16*floor(i*NX/nx); H=q*X;
    for(k=0,nb-1,
      b=b0+16*floor(k*NB/nb);
      tot++;
      if(X%5==0 || b%5==0 || gcd(H,b)>1 || !issquarefree(X), next);
      a=(H-b)/2; c=(H+b)/2;
      if(!(issquarefree(a)&&issquarefree(b)&&issquarefree(c)), next);
      T=H^4+32*H^2*b^2-32*b^4;
      if(ispseudoprime(T), okp++; ok++, if(issquarefree(T), ok++))));
  print("DENS ",m," ",h," ",tot," ",ok," ",okp);
};
'''

B1_IDS = ("om2 rho2 w2z vrecip eta etanorm zform unorm fermat Vrecip elim elimform partner "
          "delta8 psidef VVrecip plusV plust2 plusm2").split()
B1_MUTS = ("elimsign", "delta8sign", "plusp2")


def gp_ints(text):
    return [int(t) for t in text.replace("[", " ").replace("]", " ").replace(",", " ").split()]


def parse_gp(out):
    blocks, meta, cur = [], [], None
    for line in out.splitlines():
        t = line.split()
        if not t:
            continue
        if t[0] == "EX":
            cur = {"ex": tuple(int(x) for x in t[1:5]), "id": {}, "mut": {}, "rows": [], "raw": {}}
            blocks.append(cur)
        elif t[0] in ("FOUND", "NOTFOUND", "DENS"):
            meta.append(t)
        elif cur is None:
            meta.append(t)
        elif t[0] == "ID":
            cur["id"][t[1]] = (t[2] == "1")
        elif t[0] == "MUT":
            cur["mut"][t[1]] = (t[2] == "1")
        elif t[0] == "ROW":
            cur["rows"].append(tuple(int(x) for x in t[1:]))
        else:
            cur["raw"][t[0]] = line[len(t[0]):].strip()
    return blocks, meta


def big7_closed(m, h, X, b):
    """Closed-form quantities of the box point (m, h, X, b)."""
    H = 5 ** h * X
    a, c = (H - b) // 2, (H + b) // 2
    T = H ** 4 + 32 * H * H * b * b - 32 * b ** 4
    L = (h - 1) * LOG5
    R = m * (h - 1) // 4
    DG = (31 / 32 * math.log(a * c // 2) + 15 / 16 * math.log(b) + 5 / 8 * math.log(5 * X)
          + math.log(T) / 8 + 191 / 32 * LOG2)
    return dict(H=H, a=a, c=c, T=T, L=L, R=R, DG=DG, U=16 * 5 ** ((m + 2) * (h - 1) // 4))


def big7_c0(s, t):
    """D_G - (m + 11/8) L as a function of s = H/U and t = b/U alone."""
    r = t / s
    return ((16 + 98 / 32) * LOG2 + 4 * math.log(s) + 31 / 32 * math.log(1 - r * r)
            + 15 / 16 * math.log(r) + math.log(1 + 32 * r * r - 32 * r ** 4) / 8)


def check_block(st, blk):
    """All local assertions of dexter/check.py, re-derived from the GP rows,
    plus the discriminant, the channel charges and the admissibility of x_*."""
    m, h, X, b = blk["ex"]
    tag = "(m=%d,h=%d,X=%d)" % (m, h, X)
    q = big7_closed(m, h, X, b)
    a, c, H, T, R, L = q["a"], q["c"], q["H"], q["T"], q["R"], q["L"]
    raw = blk["raw"]
    st.check("box, congruences, ac >= 5^(2R), ac/2 = 1 mod 4 " + tag,
             gp_ints(raw.get("BOX", "0")) == [1] * 11, raw.get("BOX"))
    sq = gp_ints(raw.get("SQF", "0"))
    st.check("X, a, b, c squarefree and T prime " + tag, sq[:6] == [1] * 6 and sq[6] in (1, -1), sq)
    st.check("pairwise coprime " + tag, gp_ints(raw.get("COP", "0")) == [1] * 4)
    st.check("all %d field identities " % len(B1_IDS) + tag,
             all(blk["id"].get(k) is True for k in B1_IDS),
             [k for k in B1_IDS if blk["id"].get(k) is not True])
    st.check("|disc K| = 2^11 (ac/2)^3 b^2, K totally complex " + tag, raw.get("DISCK") == "1 1")
    st.check("g, u, v are units outside 2abcHT " + tag, gp_ints(raw.get("SUPP", "0")) == [1, 1, 1])
    odd = [r for r in blk["rows"] if r[0] != 2]
    two = [r for r in blk["rows"] if r[0] == 2]
    st.check("dyadic row (e,f,d_K,l,v(d)) = (4,1,11,43,0) and x_* has dyadic K-valuation 0 " + tag,
             len(two) == 1 and two[0][1:6] == (4, 1, 11, 43, 0) and two[0][10] == 0, two)
    st.check("one dyadic prime, v(rho)=3, v(z)=14, v(Y)=19, v(2)=4, v(omega)=2 " + tag,
             gp_ints(raw.get("DY", "0")) == [1, 3, 14, 19, 4, 2], raw.get("DY"))
    eis = gp_ints(raw.get("EIS", "0"))
    st.check("Eisenstein x^8-gamma over K_2: uniformizer, coefficient orders, disc order 191 " + tag,
             len(eis) == 6 and eis[0] == 1 and eis[1] == 1 and min(eis[1:5]) >= 1 and eis[5] == 191, eis)
    st.check("K(sqrt(-2))/K unramified at all finite primes " + tag, raw.get("K2") in ("1", "triv"),
             raw.get("K2"))
    if "RNF" in raw:
        st.check("global: disc(G) = 2^191 (ac/2)^31 b^30 rad(H)^20 T^4 by rnfdisc, "
                 "relative dyadic exponent 103 " + tag, raw["RNF"] == "1 103", raw["RNF"])
    ok_rows, bad, index, lnD, resid = True, [], 0, 191 * LOG2, []
    charges = [0.0] * 8
    for (p, e, f, dk, l, vd, vu, vv, veta, n, nal, vetac) in odd:
        k = h if p == 5 else 1
        if (a * c) % p == 0:
            want = (e, f, dk, l, vd) == (4, 1, 3, 1, 0)
        elif b % p == 0:
            want = (e, dk, l, vd) == (2, 1, 1, 0)
        elif H % p == 0:
            want = (e, dk, vd) == (1, 0, 0) and abs(vu) == k and l == (2 * k if vu > 0 else 4 * k)
        elif T % p == 0:
            want = (e, dk) == (1, 0) and (vv, l, vd, veta) in ((1, 4, 0, 1), (-1, -8, -4, 1), (0, 0, 0, 0))
        else:
            want = False
        S8 = 8 * dk + 8 - math.gcd(8, l) + l + 4 * min(vd, 0)
        res = n + m * (S8 // 8)
        if not (want and S8 % 8 == 0 and n == nal and res >= 0 and (res == 0 or p == 5)):
            ok_rows = False
            bad.append((p, e, f, dk, l, vd, n, nal))
        index += f * res
        resid.append((p, f, res, vu, S8 // 8, n, veta, vetac, e, l, vd, dk))
        lnD += f * (8 * dk + 8 - math.gcd(8, l)) * math.log(p)
        for j in range(1, 8):
            charges[j] += f * ((j * l) % 8) / 8 * math.log(p)
    st.check("every odd row has the predicted (e, d_K, l, v(d)), integral S, and residual "
             "n + mS >= 0 vanishing off 5 " + tag, ok_rows, bad[:3])
    st.check("the residual of x_* is R at each prime over the conjugate of P, total 2R " + tag,
             index == 2 * R and all(res == (R if vu < 0 else 0) for (p, f, res, vu, *_) in resid
                                    if p == 5), index)
    deg = {}
    for (p, e, f, *_rest) in odd:
        deg[p] = deg.get(p, 0) + e * f
    st.check("sum e f = 4 at every odd prime " + tag, all(v == 4 for v in deg.values()))
    st.check("D_G from the local rows equals the closed form " + tag,
             abs(lnD / 32 - q["DG"]) < 1e-9 * q["DG"], (lnD / 32, q["DG"]))
    off = q["DG"] - (m + 11 / 8) * L
    c0 = big7_c0(H / q["U"], b / q["U"])
    st.check("D_G - (m + 11/8) L equals the box function c0(H/U, b/U) and lies in "
             "[11.09, 12.25] " + tag, abs(off - c0) < 1e-8 and 11.09 < off < 12.25, (off, c0))
    ac2b2 = math.log(a * c // 2) + 2 * math.log(b)
    table = {1: 0.5 * math.log(T), 2: 0.25 * ac2b2 + math.log(5 * X), 4: 0.5 * ac2b2}
    okc = all(charges[j] >= table[1] - 1e-9 for j in (1, 3, 5, 7)) and \
        all(charges[j] >= table[2] - 1e-9 for j in (2, 6)) and charges[4] >= table[4] - 1e-9
    st.check("channel charges j=1..7 dominate the table of section 2 " + tag, okc,
             [round(x, 3) for x in charges[1:]])
    st.check("every channel j != 0 costs more than m L / 8 after division by 4 " + tag,
             min(charges[1:]) / 4 > m * L / 8, (min(charges[1:]) / 4, m * L / 8))
    st.check("Dexter's own test: charges >= 16 R log 5 in G-units " + tag,
             all(8 * charges[j] >= 16 * R * LOG5 - 1e-9 for j in range(1, 8)))
    rem = 234 * m - 32 * (117 * m // 16)
    st.check("dyadic remainder of x_* is 234m - 32 floor(117m/16) in [0,31] " + tag, 0 <= rem <= 31, rem)
    return dict(m=m, h=h, X=X, b=b, resid=resid, index=index, off=off, charges=charges[1:],
                eis=eis, rem=rem, muts=dict(blk["mut"]))


def stage_B1(args):
    """Moving BIG7: independent GP port of dexter/check.py on the four published
    points and on fresh points found by search; global discriminant by rnfdisc."""
    st = Stage("B1")
    calls = []
    dex = DEXTER[:1] if args.selftest else DEXTER
    for i, (m, h, X, b) in enumerate(dex):
        calls.append("chk(%d,%d,%d,%d,%d);" % (m, h, X, b, 1 if i == 0 else 0))
    fresh = [(4, 5, 0, 0, 1)] if args.selftest else \
        [(4, 5, 0, 0, 1), (9, 5, 20000, 10 ** 7, 1), (13, 5, 10 ** 4, 10 ** 8, 0),
         (9, 9, 10 ** 6, 10 ** 9, 0), (16, 5, 10 ** 5, 10 ** 9, 0), (24, 5, 10 ** 5, 10 ** 8, 0)]
    for (m, h, ix, ib, rnf) in fresh:
        calls.append("{my(e=findex(%d,%d,%d,%d,60,6000)); if(e, chk(%d,%d,e[1],e[2],%d));}"
                     % (m, h, ix, ib, m, h, rnf))
    calls.append("dens(9,5,%d,%d);" % ((2, 60) if args.selftest else (6, 200)))
    out, err = run_gp(GP_LIB + "\n".join(calls) + "\nquit\n", args.ckpt, "B1", timeout=7200)
    blocks, meta = parse_gp(out)
    st.check("GP ran without error output", err.strip() == "", err[:300])
    st.check("every requested point was checked to END", len(blocks) == len(dex) + len(fresh)
             and all("TIME" in b["raw"] for b in blocks), (len(blocks), [t for t in meta][:8]))
    found = [t for t in meta if t[0] == "FOUND"]
    st.check("fresh admissible points found for every (m,h) searched", len(found) == len(fresh),
             [t for t in meta if t[0] == "NOTFOUND"])
    st.check("fresh points differ from the published ones",
             all(tuple(int(x) for x in t[1:5]) not in DEXTER for t in found))
    summ = [check_block(st, blk) for blk in blocks]
    for name in B1_MUTS:
        st.mutation("GP mutant '%s' holds at some point" % name, any(s["muts"].get(name) for s in summ)
                    or not all(name in s["muts"] for s in summ))
    st.mutation("dyadic different exponent 190 instead of 191", any(s["eis"][5] == 190 for s in summ)
                or not summ)
    okS = okR = okE = True
    for s in summ:
        m, R = s["m"], s["m"] * (s["h"] - 1) // 4
        # (a) S = -2 instead of -3 at the pole of v over T: the index is no longer 2R
        idx = sum(f * (n + m * (-2 if (l == -8) else Sv)) for (p, f, res, vu, Sv, n, veta, vetac, e, l, vd, dk)
                  in s["resid"])
        okS &= (idx != 2 * R)
        # (b) 5^(R-1) in place of 5^R: negative residual at the selected prime over 5
        okR &= min(res - (e if p == 5 else 0) for (p, f, res, vu, Sv, n, veta, vetac, e, l, vd, dk)
                   in s["resid"]) < 0
        # (c) conjugate eta in x_*: negative residual over T
        okE &= min(n - m * veta + m * vetac + m * Sv for (p, f, res, vu, Sv, n, veta, vetac, e, l, vd, dk)
                   in s["resid"]) < 0
    st.mutation("S = -2 at the pole of v over T keeps the index 2R", not okS)
    st.mutation("x_* with 5^(R-1) is still admissible", not okR)
    st.mutation("x_* built from the conjugate of eta is still admissible", not okE)
    dn = [t for t in meta if t[0] == "DENS"]
    if dn:
        tot, ok, okp = int(dn[0][3]), int(dn[0][4]), int(dn[0][5])
        st.check("positive sampled density of admissible pairs in the (9,5) box", ok > 0 and tot > 0,
                 (tot, ok, okp))
        st.data["density_9_5"] = dict(pairs=tot, admissible=ok, with_T_prime=okp, ratio=ok / tot)
    else:
        st.check("density sample present", False)
    st.data["points"] = [dict(m=s["m"], h=s["h"], X=str(s["X"]), b=str(s["b"]), index=s["index"],
                              DG_offset=s["off"], dyadic_remainder=s["rem"],
                              min_channel_over_4=min(s["charges"]) / 4) for s in summ]
    st.data["fresh"] = [" ".join(t[1:5]) for t in found]
    st.data["gp_time_ms"] = [b["raw"].get("TIME") for b in blocks]
    return st


# ------------------------------------------------------------------ stage B2
def big7_arch(r):
    """The complex place of F with Re u = r = b/H and its two v-branches (the
    two complex places of K), with the weights used in sections 2-3."""
    u = complex(r, math.sqrt(1 - r * r))
    z = 1 - u ** 4
    w = cmath.sqrt(z)
    out = []
    for sg in (1, -1):
        v = (1 + 2 * u * u * sg * w) / (2 * u ** 4 - 1)
        Y = 1 - v ** 4
        d = 1 - 2 * Y
        sq = cmath.sqrt(1 - d * d)
        Vs = ((1 + sq) / d, (1 - sq) / d)
        vals, bad = [], []
        for V in Vs:
            t0 = cmath.exp(cmath.log(1 - V ** 4) / 4)
            for k in range(4):
                De = t0 * (1j ** k) * d / V
                vals.append(abs(De) * max(1.0, abs(V)))
                bad.append(abs(De) * abs(V))
        big = max(abs(Vs[0]), abs(Vs[1]))
        closed = 8 ** 0.25 * abs(Y * (1 - Y)) ** 0.125 * math.sqrt(abs(d) * big)
        s2 = 2 * cmath.sqrt(Y * (1 - Y))
        out.append(dict(v=v, Y=Y, d=d, V=Vs, vals=vals, bad=bad, closed=closed, z=z,
                        weight=closed / abs(v) ** 2, recip=abs(d) * big,
                        recip2=max(abs(1 + s2), abs(1 - s2)),
                        res=max(abs((1 - 2 * z) * (1 + v * v) - 2 * v),
                                abs(d * (1 + Vs[0] ** 2) - 2 * Vs[0]), abs(Vs[0] * Vs[1] - 1))))
    return out


def big7_kappa(r):
    o = big7_arch(r)
    return 0.5 * abs(math.log(o[0]["weight"] / o[1]["weight"])), o


def stage_B2(args):
    """Moving BIG7 at the archimedean places: invariance of the weight under
    the reciprocal choice, the constant kappa, the explicit two-sided bound for
    E_m/m, the height of V and the sign of log lambda_m."""
    st = Stage("B2")
    N = 400 if args.selftest else 20000
    kmax, rk, spread, cl, rc, rmin, res, vv, badspread = 0.0, None, 0.0, 0.0, 0.0, 1e9, 0.0, 0.0, 1e9
    wmin, wmax, zmin, ymin, dmin = 1e9, 0.0, 1e9, 1e9, 1e9
    for i in range(N + 1):
        r = 0.25 + (4 / 9 - 0.25) * i / N
        k, o = big7_kappa(r)
        if k > kmax:
            kmax, rk = k, r
        vv = max(vv, abs(o[0]["v"] * o[1]["v"] - 1))
        for br in o:
            spread = max(spread, (max(br["vals"]) - min(br["vals"])) / br["closed"])
            cl = max(cl, abs(br["vals"][0] - br["closed"]) / br["closed"])
            rc = max(rc, abs(br["recip"] - br["recip2"]) / br["recip"])
            rmin = min(rmin, br["recip"])
            res = max(res, br["res"])
            badspread = min(badspread, max(br["bad"]) - min(br["bad"]))
            wmin, wmax = min(wmin, br["weight"]), max(wmax, br["weight"])
            zmin, ymin, dmin = min(zmin, abs(br["z"])), min(ymin, abs(br["Y"])), min(dmin, abs(br["d"]))
    st.check("defining equations hold numerically, v_+ v_- = 1, V V' = 1", res < 1e-9 and vv < 1e-9, (res, vv))
    st.check("|Delta| max(1,|V|) takes one value on the eight roots over each place of K",
             spread < 1e-9, spread)
    st.check("it equals 8^(1/4) |Y(1-Y)|^(1/8) (|d| max(|V|,1/|V|))^(1/2)", cl < 1e-9, cl)
    st.check("|d| max(|V|,1/|V|) = max |1 +- 2 sqrt(Y(1-Y))| >= 1", rc < 1e-9 and rmin >= 1 - 1e-12, (rc, rmin))
    st.check("weights bounded above and away from zero; z, Y, d do not vanish on the box",
             wmin > 3.3 and wmax < 4.9 and zmin > 0.9 and ymin > 0.8 and dmin > 0.7,
             (wmin, wmax, zmin, ymin, dmin))
    st.check("sup of kappa over b/H in [1/4, 4/9] lies in (0.1002, 0.1003)", 0.1002 < kmax < 0.1003,
             (kmax, rk))
    st.data.update(kappa_sup=kmax, kappa_argmax=rk, weight_range=(wmin, wmax))
    st.mutation("the two places of K carry the same weight (kappa = 0)", kmax < 1e-6, kmax)
    st.mutation("|Delta| |V| (without the max) is invariant under the reciprocal choice",
                badspread < 1e-6, badspread)
    # uniform two-sided bound: L/8 - kappa - log2/(2m) <= E_m/m <= L/8 + kappa + 31 log2/(32 m)
    lo_unif = 4 * LOG5 / 8 - kmax - LOG2 / 18
    st.check("the lower bound is positive for all m >= 9, h >= 5", lo_unif > 0.66, lo_unif)
    rows = []
    for (m, h, X, b) in DEXTER:
        q = big7_closed(m, h, X, b)
        k, o = big7_kappa(b / q["H"])
        L = q["L"]
        rem = 234 * m - 32 * (117 * m // 16)
        lo, up = L / 8 - k - LOG2 / (2 * m), L / 8 + k + rem * LOG2 / (32 * m)
        slope = q["DG"] / (8 * m + 11)
        hV = (4 * math.log(q["T"]) + 2 * sum(math.log(abs(br["d"])) for br in o)
              + 2 * sum(abs(math.log(abs(br["V"][0]))) for br in o)) / 8
        loglam_up = m * (hV - q["DG"]) + m * up
        lead = -m * (2 * m + 1) / 4 * L
        rows.append(dict(m=m, h=h, kappa=k, L_over_8=L / 8, lower=lo, upper=up, D_over_8m11=slope,
                         width=up - lo, hV=hV, hV_minus_2logU=hV - 2 * math.log(q["U"]),
                         log_lambda_upper=loglam_up, leading=lead,
                         E_over_mD_window=(lo / q["DG"], up / q["DG"]), one_over_8m11=1 / (8 * m + 11)))
        st.check("0 < lower <= upper and window width <= 2 kappa + 1.5 log2/m (m=%d,h=%d)" % (m, h),
                 0 < lo <= up and up - lo <= 2 * k + 1.5 * LOG2 / m + 1e-12, (lo, up))
        st.check("|E_m/m - D/(8m+11)| <= 0.33 on the whole window (m=%d,h=%d)" % (m, h),
                 max(abs(lo - slope), abs(up - slope)) <= 0.33, (lo - slope, up - slope))
        st.check("h(V) = 2 log U + O(1) (m=%d,h=%d)" % (m, h), abs(hV - 2 * math.log(q["U"])) < 2, hV)
        st.check("log lambda_m < 0: the minimum is absolutely short (m=%d,h=%d)" % (m, h),
                 loglam_up < 0 and loglam_up < 0.5 * lead, (loglam_up, lead))
    st.data["points"] = rows
    # box-wide form: D_G = (m + 11/8) L + c0(H/U, b/U), hence E_m/m - D_G/(8m+11) lies in
    # [-(kappa + log2/(2m) + c0/(8m+11)), kappa + r2 log2/(32m) - c0/(8m+11)], r2 <= 31
    G = 40 if args.selftest else 160
    c00, c11 = big7_c0(0.75, 0.25), big7_c0(1.0, 1 / 3)
    cmin, cmax, mono, wlo9, arg9, prev = 1e9, -1e9, True, 0.0, None, None
    for i in range(G + 1):
        s, row = 0.75 + 0.25 * i / G, []
        for jj in range(G + 1):
            t = 0.25 + (1 / 3 - 0.25) * jj / G
            c0 = big7_c0(s, t)
            row.append(c0)
            cmin, cmax = min(cmin, c0), max(cmax, c0)
            mono &= (jj == 0 or c0 > row[jj - 1]) and (prev is None or c0 > prev[jj])
            w = big7_kappa(t / s)[0] + LOG2 / 18 + c0 / 83
            if w > wlo9:
                wlo9, arg9 = w, (s, t)
        prev = row
    st.check("c0 increases in H/U and in b/U; its range on the box is [c0(3/4,1/4), c0(1,1/3)] "
             "= [11.09654..., 12.24727...]", mono and abs(cmin - c00) < 1e-12 and abs(cmax - c11) < 1e-12
             and abs(c00 - 11.09654272) < 1e-6 and abs(c11 - 12.24727101) < 1e-6, (cmin, cmax))
    lo_all = max(kmax + LOG2 / (2 * m) + cmax / (8 * m + 11) for m in range(9, 20001))
    neg_all = 32 * cmin > 248 * LOG2 and all(31 * LOG2 * (8 * m + 11) < 32 * cmin * m
                                             for m in range(2, 20001))
    st.check("all m >= 9, whole box: -0.2864 < E_m/m - D_G/(8m+11) < kappa_sup < 0.1003 "
             "(the lower edge is extremal at m = 9, the upper edge is the limit m -> infinity)",
             lo_all < 0.2864 and lo_all == kmax + LOG2 / 18 + cmax / 83 and neg_all and kmax < 0.1003,
             (lo_all, kmax))
    st.check("pointwise on the box at m = 9 the lower edge is above -0.2836", 0.28 < wlo9 < 0.2836,
             (wlo9, arg9))
    st.data.update(c0_range=(cmin, cmax), window_all_m=(-lo_all, kmax), lower_edge_m9=(-wlo9, arg9))
    st.mutation("the proved window gives |E_m/m - D_G/(8m+11)| < 0.25 at m = 9 on the whole box",
                wlo9 < 0.25, wlo9)
    st.mutation("the O(1) is a single constant: c0 does not vary over the box", cmax - cmin < 1e-6,
                cmax - cmin)
    return st


# ------------------------------------------------------------------ stage B3
def stage_B3(args):
    """Sieve margins of section 4 for moving m, and the exact relations between
    E_m/m, E_m/(mD), the slopes 1/(8m+11) and 1/(232m+3), and Minkowski."""
    st = Stage("B3")
    ok, j = True, 100
    for m in range(9, 5001):
        sg = 2 - Fr(4, m + 2)
        de = sg / 2 + Fr(1, 50)
        ta = (4 + de) / 3
        ok &= ta < sg and de < ta and 4 - 2 * ta < de and Fr(3, 2) < sg and sg >= Fr(18, 11)
        ok &= 4 - 2 * ta + de == ta and sg - ta == Fr(5 * m, 3 * (m + 2)) - Fr(67, 50)
        ok &= de * j * (2 * j - 1) > (j * j - j + 1) * sg + 2 * (j - 1)
        ok &= sg - Fr(1, 4) < sg and de > Fr(4, 5)
    st.check("tau < sigma, 4-2tau < delta < tau, 3/2 < sigma, determinant exponent, m = 9..5000", ok)
    m9 = (2 - Fr(4, 11)) - (4 + (2 - Fr(4, 11)) / 2 + Fr(1, 50)) / 3
    st.check("margin sigma - tau = 13/550 at m = 9 and tends to 49/150", m9 == Fr(13, 550)
             and Fr(5, 3) - Fr(67, 50) == Fr(49, 150))

    def det_ok(m, jd):
        sgm = 2 - Fr(4, m + 2)
        return (sgm / 2 + Fr(1, 50)) * jd * (2 * jd - 1) > (jd * jd - jd + 1) * sgm + 2 * (jd - 1)

    st.check("smallest determinant degree at m = 9 is 30; degrees 30..200 work at m = 9 and "
             "degree 30 works for m = 9..5000", min(jd for jd in range(2, 200) if det_ok(9, jd)) == 30
             and all(det_ok(9, jd) for jd in range(30, 201))
             and all(det_ok(m, 30) for m in range(9, 5001)))
    st.mutation("determinant degree 20 suffices at m = 9", det_ok(9, 20))
    sg8 = 2 - Fr(4, 10)
    st.mutation("the stated delta works at m = 8", (4 + sg8 / 2 + Fr(1, 50)) / 3 < sg8)
    st.mutation("some delta > sigma/2 works at m = 8", (4 + sg8 / 2) / 3 < sg8)
    st.check("sigma > 8/5 exactly for m >= 9 (sigma = 8/5 at m = 8)",
             sg8 == Fr(8, 5) and all(2 - Fr(4, m + 2) <= Fr(8, 5) for m in range(1, 9)))
    # slopes
    okS = True
    for m in range(1, 400):
        # new family: log U = (m+2) L / 4 + log 16, D = 4 log U - 5L/8 + O(1), E_m/m = L/8 + O(1)
        coefD = 4 * Fr(m + 2, 4) - Fr(5, 8)
        okS &= coefD == m + Fr(11, 8) and Fr(1, 8) / coefD == Fr(1, 8 * m + 11)
        # audited family of 05dcca4 section 3.3: log U = 8 m L, beta = 3/5 + theta + 1/(120 m)
        be = Fr(3, 5) + Fr(1, 8 * m) + Fr(1, 120 * m)
        coefO = (49 + 15 * be) / 16 * 8 * m - Fr(5, 8)
        okS &= Fr(1, 8) / coefO == Fr(1, 232 * m + 3)
        okS &= Fr(1, 8 * m + 11) < Fr(1, 2 * m) and Fr(m, 8 * m + 11) < Fr(1, 2)
        # log lambda_m / L : fee m/8 plus m (h(V) - D) = -m (m/2 + 3/8)
        okS &= Fr(m, 8) - m * (Fr(m, 2) + Fr(3, 8)) == -Fr(m * (2 * m + 1), 4)
        okS &= (m + Fr(11, 8)) / 2 - m * (Fr(m, 2) + Fr(3, 8)) == -Fr(8 * m * m - 2 * m - 11, 16)
    st.check("D = (m+11/8)L, E_m/(mD) -> 1/(8m+11) < 1/(2m); old slope 1/(232m+3); "
             "log lambda_m = -m(2m+1)L/4 + O(m); Minkowski ceiling -(8m^2-2m-11)L/16", okS)
    st.check("power 16: 1/139 against 1/3715, the same absolute fee L/8 in both families",
             8 * 16 + 11 == 139 and 232 * 16 + 3 == 3715)
    st.data["ratio_3715_139"] = 3715 / 139
    st.mutation("E_m/(mD) stays above 1/200 as m grows", Fr(1, 8 * 100 + 11) >= Fr(1, 200))
    st.mutation("the slope 1/(8m+11) contradicts the Minkowski ceiling 1/(2m) for some m <= 10^4",
                any(Fr(1, 8 * m + 11) > Fr(1, 2 * m) for m in range(1, 10001)))
    st.mutation("Minkowski alone leaves log lambda_m >= 0 for some m in 2..10^4",
                any(8 * m * m - 2 * m - 11 <= 0 for m in range(2, 10001)))
    return st


# ------------------------------------------------------------------ stage C1
def hurwitz(s, x, N=60):
    """Hurwitz zeta by Euler-Maclaurin (s integer >= 2), error far below 1e-12."""
    y = N + x
    return (sum((n + x) ** -s for n in range(N)) + y ** (1 - s) / (s - 1) + y ** -s / 2
            + s * y ** (-s - 1) / 12 - s * (s + 1) * (s + 2) * y ** (-s - 3) / 720)


def ser_mul(A, B, lo=-8, hi=1):
    out = {}
    for i, a in A.items():
        for k, b in B.items():
            if lo <= i + k <= hi:
                out[i + k] = out.get(i + k, 0) + a * b
    return out


def calF(l, r, J, w, n=20000, norm=4.0):
    """(A1) of IR45 by sorting midpoint samples (float; not a certificate)."""
    L = r - l
    qw = sum((j + 1) * w[j] ** 2 for j in range(len(w)))
    vals = []
    for k in range(n):
        th = math.acos(1 - 2 * (l + (k + 0.5) * L / n) / J)
        vals.append(sum(w[j] * math.sin((j + 1) * th) for j in range(len(w))))
    vals.sort()
    acc = tot = 0.0
    hs = L / n
    for v in vals:
        a0 = max(acc, 0.0)
        acc += v * hs
        a1 = max(acc, 0.0)
        tot += hs * (a0 * a0 + a0 * a1 + a1 * a1) / 3
    return norm / qw * tot


def ir45_infinite(alpha, beta, Lmax):
    """2 * integral_0^Lmax Q with (A2) for alpha = 1 and (A3) otherwise; also
    returns the side conditions of (A3)."""
    M = beta ** 2 / (alpha ** 2 * (alpha ** 2 - beta ** 2))
    if alpha == 1:
        val = 2 * (Lmax ** 3 / 3 * (1.5 + math.log(8 / M)) - Lmax ** 3 / 3 * math.log(Lmax) + Lmax ** 3 / 9)
        return val, 8 * (1 - beta ** 2) >= beta ** 3
    hh = 1 - alpha
    V = alpha ** 2 * (1 - alpha ** 2)
    lam = 1 - hh * alpha / (math.pi * V)
    G, H0 = 0.25 * math.log(16 / (M * V)), 0.5 * math.log(1 / (M * V))
    P = G + math.log(V) + 1.5 + math.log(2 * lam / alpha)
    bs = Lmax - 2 * hh
    val = 2 * (G * Lmax ** 3 / 3 + H0 * (bs ** 3 / 3 + hh * bs * bs) + bs ** 3 / 3 * (P + 1 / 3 - math.log(bs)))
    cond = lam > 0 and M * V <= 1 and P - math.log(beta) >= 0.5 and \
        (beta == hh or P - math.log(beta - hh) >= 1.5) and 0 < bs <= beta - hh + 1e-12 + (beta == hh)
    return val, cond


IR45_W = {(1.0, 0.75): ((10000, 1923, -100, 603, -110, -315), (10000, -7011, 3533, -893, -272, 213),
                        (0.385335, 0.016825, 1.110696)),
          (0.75, 0.5): ((10000, 2698, -152, 443, 262, -432), (10000, -2456, -2159, 1748, 364, -912),
                        (0.119185, 0.027062, 0.326843))}
IR46_W3 = (10000, 2151, -158, 595, 72, -419, 68, 114, -124, 48, 60, -84)
IR46_W2 = (10000, -3873, -1048, 2209, -743, -652, 692, -72, -186, 39, -6, 171)
IR46_ARCH = (0.1430686, 0.0140811, 0.2415248)


def stage_C1(args):
    """IR45: Taylor data and the kernel determinants of section 3, the pair
    inequality behind (A6), and a float recomputation of the certified constants."""
    st = Stage("C1")
    pi = math.pi
    c, e = pi ** 2 / 6, 7 * pi ** 4 / 360
    z3, z5 = hurwitz(3, 1.0), hurwitz(5, 1.0)
    want = {1: -4 * c, 2: 30 * z3, 3: -64 * c * c, 4: 750 * z5, 5: -(26432 / 35) * c ** 3}
    ok = True
    for i in range(1, 6):
        got = (-1) ** i * (hurwitz(i + 1, 0.25) + hurwitz(i + 1, 0.75) - hurwitz(i + 1, 1 / 3)
                           - hurwitz(i + 1, 2 / 3))
        ok &= abs(got - want[i]) < 1e-9 * abs(want[i])
    st.check("Taylor coefficients of L in degrees 1..5 are -4c, 30 zeta(3), -64c^2, 750 zeta(5), "
             "-(26432/35)c^3", ok)
    st.check("integer multipliers 4^i-2^i-3^i+1 = 4, 30, 160, 750, 3304 and 3304/945 = 26432/7560",
             [4 ** i - 2 ** i - 3 ** i + 1 for i in range(2, 7)] == [4, 30, 160, 750, 3304]
             and Fr(3304, 945) == Fr(26432, 7560))
    st.check("pi/sin(pi z) = 1/z + c z + e z^3 + O(z^5)",
             abs(pi / math.sin(pi * 0.01) - (100 + c * 0.01 + e * 1e-6)) < 1e-9)
    # residues Res Q p_i p_j with generic Taylor coefficients q_0..q_5 of Q
    rng = random.Random(45)
    okK, okM, okZ = True, True, True
    for _ in range(6):
        cc, ee = Fr(rng.randint(1, 9), rng.randint(1, 9)), Fr(rng.randint(1, 9), rng.randint(1, 9))
        qs = [Fr(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(6)]
        p1 = {-1: Fr(1), 1: cc, 3: ee}
        p2 = {k - 1: -k * v for k, v in p1.items()}                       # -p1'
        p3 = {k - 2: Fr(k * (k - 1), 2) * v for k, v in p1.items() if k * (k - 1)}   # p1''/2
        ps = [p1, p2, p3]
        Q = {k: qs[k] for k in range(6)}
        K = [[ser_mul(ser_mul(ps[i], ps[j]), Q).get(-1, 0) for j in range(3)] for i in range(3)]
        Z = [[ser_mul(ps[i], ps[j]).get(-1, 0) for j in range(3)] for i in range(3)]
        p_, y_, q_, r_, u_ = qs[1:]
        W = [[p_, y_, q_ + cc * p_], [y_, q_ - 2 * cc * p_, r_ - cc * y_],
             [q_ + cc * p_, r_ - cc * y_, u_ + 6 * ee * p_]]
        okK &= K == W
        okZ &= all(v == 0 for row in Z for v in row)
        Wm = [row[:] for row in W]
        Wm[0][2] = Wm[2][0] = q_ - cc * p_
        okM &= K != Wm
    st.check("residue matrix K_3 equals the displayed matrix (generic c, e, Taylor data)", okK)
    st.check("Res p_i p_j = 0 for all i, j <= 3", okZ)
    st.mutation("K_3 with entry (1,3) = q - c p", not okM)
    okD = True
    for _ in range(6):
        cc, rr, yy = (Fr(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(3))
        ee = 7 * cc * cc / 10
        p_, q_, u_ = -4 * cc, -64 * cc * cc, -Fr(26432, 35) * cc ** 3
        W = [[p_, yy, q_ + cc * p_], [yy, q_ - 2 * cc * p_, rr - cc * yy],
             [q_ + cc * p_, rr - cc * yy, u_ + 6 * ee * p_]]
        det = (W[0][0] * (W[1][1] * W[2][2] - W[1][2] * W[2][1])
               - W[0][1] * (W[1][0] * W[2][2] - W[1][2] * W[2][0])
               + W[0][2] * (W[1][0] * W[2][1] - W[1][1] * W[2][0]))
        okD &= det == 912 * cc ** 3 * yy ** 2 - 144 * cc ** 2 * rr * yy + 86016 * cc ** 6 + 4 * cc * rr ** 2
        okD &= (144 * cc ** 2 * rr) ** 2 - 4 * 912 * cc ** 3 * (86016 * cc ** 6 + 4 * cc * rr ** 2) == \
            6144 * cc ** 4 * (rr ** 2 - 51072 * cc ** 5)
        okD &= W[0][0] * W[1][1] - yy * yy == 224 * cc ** 3 - yy * yy
    st.check("det K_3 = 912c^3y^2 - 144c^2ry + 86016c^6 + 4cr^2 with e = 7c^2/10; its discriminant "
             "is 6144c^4(r^2-51072c^5); det K_2 = 224c^3 - y^2", okD)
    r_ = 750 * z5
    st.check("r^2 < 51072 c^5: K_3 has two non-real roots, K_2 two real ones, four distinct simple roots",
             r_ * r_ < 51072 * c ** 5, (r_ * r_, 51072 * c ** 5))
    # pair inequality behind (A6) on synthetic root configurations
    okP, slack = True, 1e99
    for trial in range(40):
        roots = []
        for _ in range(rng.randint(2, 6)):
            roots.append(cmath.rect(math.exp(-rng.uniform(1.6, 9)), rng.uniform(0, 2 * pi)))
        for _ in range(rng.randint(2, 6)):
            roots.append(2 + cmath.rect(math.exp(-rng.uniform(1.6, 9)), rng.uniform(0, 2 * pi)))
        for _ in range(rng.randint(2, 6)):
            roots.append(cmath.rect(math.exp(rng.uniform(1.6, 9)), rng.uniform(0, 2 * pi)))
        for _ in range(rng.randint(1, 5)):
            roots.append(cmath.rect(rng.uniform(0.6, 1.4), rng.uniform(0, 2 * pi)) + 0.9j)
        n = len(roots)
        la = rng.uniform(-30, 5)
        bb = la + sum(max(0.0, math.log(abs(x))) for x in roots)
        lhs = (2 * n - 2) * la + 2 * sum(math.log(abs(roots[i] - roots[k]))
                                         for i in range(n) for k in range(i))

        def wt(x, tau):
            if tau is None:
                return math.log(abs(x)) if abs(x) > 4 else 0.0
            return -math.log(abs(x - tau)) if abs(x - tau) < 0.25 else 0.0

        pen = 0.0
        for tau in (0, 2, None):
            ws = sorted((wt(x, tau) for x in roots), reverse=True)
            pen += sum(i * ws[i] for i in range(n))
        rhs = (2 * n - 2) * bb + n * (n - 1) * LOG2 - 2 * pen
        okP &= lhs <= rhs + 1e-6
        slack = min(slack, rhs - lhs)
    st.check("log|disc f| <= (2n-2) b + n(n-1) log 2 - 2 sum_tau sum_j sum_{i>j} w_i on 40 configurations",
             okP, slack)
    # certified constants against a float recomputation
    okF, rec = True, {}
    n = 4000 if args.selftest else 40000
    for (al, be), (w3, w2, cert) in IR45_W.items():
        f3, f2 = calF(0.0, be, al, w3, n), calF(be, al, 1.0, w2, n)
        inf, cond = ir45_infinite(al, be, (1 - al) + be)
        rec["%g,%g" % (al, be)] = (f3, f2, inf)
        okF &= cert[0] <= f3 <= 1.05 * cert[0] and cert[1] <= f2 <= 1.08 * cert[1]
        okF &= cond and 0 <= inf - cert[2] < 5e-6
    st.check("IR45 table: F_3, F_2 within [cert, 1.05-1.08 cert] and 2 int Q within 5e-6 above cert, "
             "side conditions of (A2)/(A3) hold", okF, rec)
    Hh, al, be = 0.09, 33 / 40, 5 / 8
    f3, f2 = calF(0.0, be - Hh, al - Hh, IR46_W3, n), calF(be - Hh, al - Hh, 1 - Hh, IR46_W2, n)
    inf, cond = ir45_infinite(al, be, 2.3 - 2 * al)
    rec["ir46"] = (f3, f2, inf)
    st.check("IR46 section 3: the three gains reproduce 0.1430686, 0.0140811, 0.2415248 from above",
             IR46_ARCH[0] <= f3 <= 1.05 * IR46_ARCH[0] and IR46_ARCH[1] <= f2 <= 1.08 * IR46_ARCH[1]
             and cond and 0 <= inf - IR46_ARCH[2] < 5e-6 and abs(2.3 - 2 * al - 13 / 20) < 1e-12, rec["ir46"])
    st.data["recomputed"] = rec
    (w3, w2, cert) = IR45_W[(1.0, 0.75)]
    st.mutation("normalisation 8/q_w instead of 4/q_w reproduces the certified F_3",
                cert[0] <= calF(0.0, 0.75, 1.0, w3, 4000, norm=8.0) <= 1.05 * cert[0])
    st.mutation("the third term at (1,3/4) exceeds 1.12", ir45_infinite(1.0, 0.75, 0.75)[0] > 1.12)
    st.check("third term at (1,3/4) equals (2 beta^3/3)(11/6 + log(8/(M beta)))",
             abs(ir45_infinite(1.0, 0.75, 0.75)[0]
                 - 2 * 0.75 ** 3 / 3 * (11 / 6 + math.log(8 / ((9 / 7) * 0.75)))) < 1e-12)
    return st


# ------------------------------------------------------------------ stage C2
C2_EXPECT = {
    "check_arch.py": ["1 3/4 0.385335 0.016825 1.110696 => 1.512858",
                      "3/4 1/2 0.119185 0.027062 0.326843 => 0.473091"],
    "check_first.py": ["Exact integer and rational certificate",
                       "Archimedean lower bound 0.1430686 0.0140811 0.2415248 => 0.3986745",
                       "0 to 3/10 -7.6135069",
                       "3/10 to 4/5 119 chambers -12.5536736 0.0621547",
                       "4/5 to 2 142 chambers -19.4430808 0.1526613",
                       "2 to 106/25 228 chambers 2.1477818 0.0000000",
                       "106/25 to 147/5 36.8678798",
                       "Nonarchimedean lower bound -0.3797835",
                       "Total lower bound 0.0188911",
                       "Local shapes for elimination and angular determinants 58 127"],
    "check_local.py": ["decompositions 21 shared classes [2] left valuations [-19, -18] "
                       "minimum error valuation 2",
                       "all local moment arrays 143"],
}
C2_PATHS = {"check_arch.py": "computations/CP-IR45/check_arch.py",
            "check_first.py": "computations/CP-IR46/check_first.py",
            "check_local.py": "computations/CP-IR46/check_local.py"}


def bernoulli_list(N):
    B = [Fr(1)]
    for n in range(1, N + 1):
        B.append(-sum(math.comb(n + 1, k) * B[k] for k in range(n)) / (n + 1))
    return B


def small_primes(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def mzv14(p):
    """sum_{0<i<j<p} i^-1 j^-4 mod p."""
    inv = [0, 1] + [0] * (p - 2)
    for i in range(2, p):
        inv[i] = (p - p // i) * inv[p % i] % p
    hs = tot = 0
    for j in range(1, p):
        x = inv[j]
        x2 = x * x % p
        tot = (tot + hs * (x2 * x2 % p)) % p
        hs += x
    return tot, inv


def stage_C2(args):
    """IR46: replay of the three pinned upstream scripts (when a bare clone is
    given), the arithmetic that turns the certificate into (1), and elementary
    congruences for B_{p-5}."""
    st = Stage("C2")
    if args.brox_repo:
        udir = os.path.join(args.ckpt, "upstream", BROX_REC[:7])
        os.makedirs(udir, exist_ok=True)
        for name, path in C2_PATHS.items():
            pr = subprocess.run(["git", "--git-dir", args.brox_repo, "show", "%s:%s" % (BROX_REC, path)],
                                capture_output=True)
            good = pr.returncode == 0 and hashlib.sha256(pr.stdout).hexdigest() == BROX_REC_FILES[path]
            st.check("pinned digest of " + path, good)
            if good:
                with open(os.path.join(udir, name), "wb") as fh:
                    fh.write(pr.stdout)
        runs = ["check_arch.py"] if args.selftest else list(C2_PATHS)
        boot = ("import sys,runpy; sys.path.insert(0,%r); "
                "runpy.run_path(%r, run_name='__main__')")
        for name in runs:
            t0 = time.time()
            pr = subprocess.run([sys.executable, "-I", "-B", "-c",
                                 boot % (udir, os.path.join(udir, name))],
                                capture_output=True, text=True, timeout=7200)
            got = [ln.rstrip() for ln in pr.stdout.splitlines() if ln.strip()]
            st.check("upstream %s exits 0 and prints the recorded lines" % name,
                     pr.returncode == 0 and got == C2_EXPECT[name], (pr.returncode, got[-2:], pr.stderr[-200:]))
            st.data["seconds_" + name] = round(time.time() - t0, 1)
        src = open(os.path.join(udir, "check_arch.py")).read()
        old = "(10000, 1923,-100,603,-110,-315)"
        mdir = os.path.join(args.ckpt, "upstream", "mutant_arch")
        os.makedirs(mdir, exist_ok=True)
        with open(os.path.join(mdir, "check_arch.py"), "w") as fh:
            fh.write(src.replace(old, "(10000,0,0,0,0,0)"))
        pr = subprocess.run([sys.executable, "-I", "-B", os.path.join(mdir, "check_arch.py")],
                            capture_output=True, text=True, timeout=600)
        st.mutation("upstream check_arch.py with the weights w_3 cut to their first entry still passes",
                    old not in src or pr.returncode == 0, pr.stderr[-160:])
    else:
        st.data["replay"] = "skipped: no --brox-repo"
    # arithmetic from the certificate to (1)
    al, be, hh, gg = Fr(33, 40), Fr(5, 8), Fr(3, 50), Fr(9, 100)
    D = 1 + al + be
    d = D - hh - gg
    END = 4 * (1 + hh)
    st.check("D = 49/20, d = 23/10, C = 181/20, END = 106/25, 12 D = 147/5, d - 2 alpha = 13/20",
             (D, d, 2 + 4 * al + 6 * be, END, 12 * D, d - 2 * al)
             == (Fr(49, 20), Fr(23, 10), Fr(181, 20), Fr(106, 25), Fr(147, 5), Fr(13, 20)))
    tail = 4 * (D - END / 12) ** 3
    st.check("tail 4 (D - END/12)^3 = 36.8678798...", abs(float(tail) - 36.8678798) < 1e-7, float(tail))
    table = [Fr(-76135069, 10 ** 7), Fr(-125536736, 10 ** 7), Fr(621547, 10 ** 7), Fr(-194430808, 10 ** 7),
             Fr(1526613, 10 ** 7), Fr(21477818, 10 ** 7), Fr(368678798, 10 ** 7)]
    tot = sum(table)
    st.check("the seven rounded table entries sum to within 7e-7 below -0.3797835",
             Fr(-3797835, 10 ** 7) - Fr(7, 10 ** 7) <= tot <= Fr(-3797835, 10 ** 7), float(tot))
    real, fin = Fr(3986745, 10 ** 7), Fr(-3797835, 10 ** 7)
    st.check("margin 0.3986745 - 0.3797835 = 0.018891 > 0.01889", real + fin == Fr(18891, 10 ** 6))
    st.check("good-prime charge 4 d beta = 23/4 dominates (D - END/12)^2", (D - END / 12) ** 2 < 4 * d * be
             and 4 * d * be == Fr(23, 4))
    dens = Fr(1889, 100000) / (4 * d * be * 12 * D)
    st.check("density (1889/100000)/((23/4)(147/5)) = 3778/33810000 exceeds 1/9000",
             dens == Fr(1889, 100000) / (Fr(23, 4) * Fr(147, 5)) and dens > Fr(1, 9000), float(dens))
    st.check("lower endpoint (4/5)/(12 D) = 4/147", Fr(4, 5) / (12 * D) == Fr(4, 147))
    st.mutation("the certificate gives density above 1/8900", dens > Fr(1, 8900), float(dens))
    st.mutation("the certificate stays positive without the shifted Gauss valuations",
                real + fin - table[2] - table[4] > 0, float(real + fin - table[2] - table[4]))
    st.check("moment multipliers: 3^i + 2^i - 4^i - 1 = -30 (i=3), -750 (i=5)",
             (27 + 8 - 64 - 1, 243 + 32 - 1024 - 1) == (-30, -750))
    # congruences for B_{p-5}
    B = bernoulli_list(200)
    ok1 = ok2 = ok3 = True
    bad_small, mis = [], 0
    for p in small_primes(199):
        if p < 11:
            continue
        b5 = B[p - 5]
        bm = b5.numerator * pow(b5.denominator, -1, p) % p
        s14, inv = mzv14(p)
        ok1 &= s14 == bm
        lam = [(4 * a) // p - (3 * a) // p - (2 * a) // p for a in range(p)]
        m5 = sum(lam[a] * pow(inv[a], 5, p) for a in range(1, p)) % p
        ok2 &= m5 == (-750 * bm * pow(p - 5, -1, p)) % p
        b3 = B[p - 3]
        m3 = sum(lam[a] * pow(inv[a], 3, p) for a in range(1, p)) % p
        ok3 &= m3 == (-30 * (b3.numerator * pow(b3.denominator, -1, p)) * pow(p - 3, -1, p)) % p
        mis += s14 != (b3.numerator * pow(b3.denominator, -1, p)) % p
        if bm == 0:
            bad_small.append(p)
    st.check("sum_{0<i<j<p} i^-1 j^-4 = B_{p-5} mod p for 11 <= p <= 199 (exact Bernoulli numbers)", ok1)
    st.check("first-level moment sum lambda(a) a^-5 = -750 B_{p-5}/(p-5) mod p, 11 <= p <= 199", ok2)
    st.check("first-level moment sum lambda(a) a^-3 = -30 B_{p-3}/(p-3) mod p, 11 <= p <= 199", ok3)
    st.check("p = 37 is the only prime 11 <= p <= 199 with p | B_{p-5}", bad_small == [37], bad_small)
    st.mutation("the double sum is congruent to B_{p-3} instead of B_{p-5}", mis == 0, mis)
    st.mutation("37 is a good prime", 37 not in bad_small)
    N = 3000 if args.selftest else 30000
    ps = [p for p in small_primes(N) if p >= 11]
    bad = [p for p in ps if mzv14(p)[0] == 0]
    st.check("census: among primes 11 <= p <= %d the bad primes are a tiny minority" % N,
             37 in bad and len(bad) <= 5, bad)
    st.data.update(census_bound=N, primes=len(ps), bad_primes=bad,
                   good_fraction=(len(ps) - len(bad)) / len(ps), density=float(dens))
    return st


# ---------------------------------------------------------------------- main
STAGES = [("A0", stage_A0), ("A1", stage_A1), ("A2", stage_A2), ("A3", stage_A3), ("A4", stage_A4),
          ("A5", stage_A5), ("A6", stage_A6), ("A7", stage_A7), ("A8", stage_A8), ("A9", stage_A9),
          ("B1", stage_B1),
          ("B2", stage_B2), ("B3", stage_B3), ("C1", stage_C1), ("C2", stage_C2)]


def main():
    ap = argparse.ArgumentParser(description="Brox IR42-IR46 and moving BIG7 audit verifier")
    ap.add_argument("--ckpt", default=os.path.join(os.path.expanduser("~"),
                                                   "w20_fable_bedrock_brox_ir42_46_verify"))
    ap.add_argument("--stage", nargs="*")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--brox-repo", default="")
    ap.add_argument("--brox-head", default="refs/heads/research/independent-all-bottlenecks")
    args = ap.parse_args()
    names = [n for n, _ in STAGES]
    if args.list:
        print(" ".join(names))
        return 0
    want = args.stage or names
    if any(w not in names for w in want):
        print("unknown stage in", want)
        return 2
    rdir = os.path.join(args.ckpt, "receipts")
    os.makedirs(rdir, exist_ok=True)
    with open(os.path.abspath(__file__), "rb") as fh:
        digest = hashlib.sha256(fh.read()).hexdigest()
    mode = "selftest" if args.selftest else "full"
    results = []
    for name, fn in STAGES:
        if name not in want:
            continue
        rp = os.path.join(rdir, "%s_%s.json" % (name, mode))
        res = None
        if os.path.exists(rp) and not args.force:
            try:
                with open(rp) as fh:
                    old = json.load(fh)
                if old.get("script_sha256") == digest and old.get("ok") and \
                        old.get("with_repo") == bool(args.brox_repo):
                    res = dict(old, resumed=True)
            except (ValueError, OSError):
                res = None
        if res is None:
            t0 = time.time()
            try:
                res = fn(args).result()
            except Exception as exc:                      # a crash is a failed stage
                res = {"stage": name, "ok": False, "n_checks": 0, "n_failed": 1, "n_mutations": 0,
                       "n_survived": 0, "checks": [], "mutations": [], "data": {},
                       "error": "%s: %s" % (type(exc).__name__, exc)}
            res.update(script_sha256=digest, mode=mode, with_repo=bool(args.brox_repo),
                       seconds=round(time.time() - t0, 2),
                       utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
            with open(rp + ".part", "w") as fh:
                json.dump(res, fh, indent=1, default=str)
            os.replace(rp + ".part", rp)
        results.append(res)
        print("%-3s %s checks %d/%d mutations rejected %d/%d %ss%s%s" % (
            name, "PASS" if res["ok"] else "FAIL", res["n_checks"] - res["n_failed"], res["n_checks"],
            res["n_mutations"] - res["n_survived"], res["n_mutations"], res.get("seconds"),
            " (receipt)" if res.get("resumed") else "",
            " ERROR " + res["error"] if res.get("error") else ""), flush=True)
        for c in res["checks"]:
            if not c["ok"]:
                print("    FAILED:", c["label"], "|", c["detail"], flush=True)
        for mu in res["mutations"]:
            if not mu["killed"]:
                print("    SURVIVED:", mu["label"], "|", mu["detail"], flush=True)
    nck = sum(r["n_checks"] for r in results)
    nfail = sum(r["n_failed"] for r in results)
    nmu = sum(r["n_mutations"] for r in results)
    nsv = sum(r["n_survived"] for r in results)
    allok = all(r["ok"] for r in results)
    summary = dict(script_sha256=digest, mode=mode, stages=[r["stage"] for r in results],
                   ok=allok, checks=nck, failed=nfail, mutations=nmu, survived=nsv,
                   utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
    with open(os.path.join(rdir, "SUMMARY_%s.json" % mode), "w") as fh:
        json.dump(summary, fh, indent=1)
    print("TOTAL %s: %d stages, checks %d/%d, mutations rejected %d/%d, script sha256 %s" % (
        "PASS" if allok else "FAIL", len(results), nck - nfail, nck, nmu - nsv, nmu, digest), flush=True)
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
