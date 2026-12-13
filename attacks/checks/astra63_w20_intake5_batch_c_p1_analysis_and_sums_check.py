#!/usr/bin/env python3
"""Batch C. Stdlib only. Run --aws DIR --math-src SRC on the worker.
--arithmetic replays just the self-contained controls (without external tables).
--project ROOT --records REPORT INBOX binds the archive, observations and both records.
All inputs are read-only. The checker neither builds Lean nor executes external code.
"""

import argparse
import ast
import hashlib
import json
import math
import re
import subprocess
import tarfile
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("This checker requires enabled assertions")

OAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"
TREE = "af2469e86b22f8630945633eb306d60c2b5c0575"
ROOT = "4891ea3ce391aeb24a5ed89b99dac2e7af8f2c93ff2152b6cb7adc93e3617416"
ARCHIVE = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
PDF = {
    "003.01": "preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf",
    "003.02": "preprints/The-Quasi-Riemann-Hypothesis-October-5-2026/paper2.pdf",
    "003.03": "preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026/paper.pdf",
    "007.01": "preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf",
    "011.01": "preprints/Weighted-Dilation-Graphs-Smooth-Shifted-Primes-and-Totient-Fibers-September-24-2026/paper.pdf",
    "011.02": "preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf",
    "011.03": "preprints/Prime-Predecessors-with-an-Even-Number-of-Prime-Factors-September-17-2026/paper.pdf",
    "013.01": "preprints/the-additive-indecomposability-of-the-primes-September-24-2026/paper.pdf",
    "023.01": "preprints/An-unconditional-first-moment-for-cubic-Gauss-sums-September-25-2026/paper.pdf",
    "076.01": "preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026/ultraflat-real-littlewood-polynomials.pdf",
    "076.02": "preprints/Nearly-minimal-maxima-and-positive-minima-of-Littlewood-polynomials-October-5-2026/littlewood-lower-envelope.pdf",
    "076.03": "preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf",
    "159.01": "preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf",
    "182.01": "preprints/A-power-saving-for-intersective-polynomial-differences-with-an-exponent-depending-only-on-the-degree-October-5-2026/power-saving-intersective-polynomial-differences.pdf",
    "182.02": "preprints/A-Power-Saving-for-Polynomial-Differences-at-Prime-Arguments-October-5-2026/prime-argument-polynomial-differences.pdf",
    "182.03": "preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf",
}
CHALLENGES = """DirichletSevenEighths HeckeSevenEighths SiegelZeros OrdinaryElliott PattersonFirstMoment OstmannComplete OstmannPrimes ErdosReciprocal SquareDifference AsymptoticallyMinimalLittlewood OrdinaryTwoPointCorrelations LittlewoodFiniteFlatness""".split()
EXTERNAL = """8f9a7e7bb313bbada77d0dd1b71a80bda1c0580b71ba1dd0020b438d63a318e0  C1/ChallengeDeps.lean
ba75f3cd7092764060089160e1458aee59e1f2f9913ab98994a492a112c3c815  C1/Solution.lean
960a7b4e4f1091bf7fce2efe1135e52aa4e16c9d1c389aca382a1f1795c8a9c5  C1/RankTrace.lean
fd7d9296871d276f7cd950ebf88d38627ff326abdf214a1facabc52fb6794d27  C3/PrimeGaps186.lean
be1e3ec09817391ee634f23c624b498fc0e5563f1c30ad1fbfadf57ae4bacb3b  C3/README.md
7f71bdefcfe3bb5ca76a143929b3cb3f4156c21dc483253cda3077420f1e5de4  C3/prime_gap_186_certificate.py
8711424f8edb14f38c0e61606ef49d6efc67d5a93ac9f5bd9fa3e13b7c7d9ffe  C3/Katz-GKM.pdf
16ffe513e35e3ba9b6d2fcffc6ca5efed84879a9e217c993e1a0db1407f16f66  C3/friedlander-iwaniec-sum.pdf
240b656c6322ee48ff1ef364b70643b93b04367eb9e4c51131c47b0723d2982d  C5/MainTheorem.lean
bac0956a144dcf3537c9b7385f6872202460274dd61e9fd452acd76dafc86e01  C5/Separation.lean
4f4c663d5c3a0c8bb08d527614df631b75d3866d0efda5a288489be56e98c337  C5/Matveev.lean
53bdd90674a32a7cd4026ce1c3749c7ae3cb3964e6dd9b7d49538a11b67d33c2  C5/BakerWustholz.lean
9bf67543062462df31b8ea59c60b206f3848d5a49ac4a3a26e353a0bbb9ad1b1  C5/YuPadicLogarithms.lean
566fda49e456f206ae657676dcfa98089b911b1dc004a19f61c9c5a54c67a464  C5/YuPadicProof.lean
c7e77b5819b47fc31474169fb39f53c427fbbea9eab53b810b7afe97367f19d2  C5/Megatheorem.lean
71e4a9879e8fa07ff721eeee025da2e4ae1b90917c1e8848410ea2f66aa5fe59  C5/Factorizations.lean
6bca5efdaf8495764e527177535d41f33905b63bee0267638c4223ba686d7a7d  C5/Defs.lean
ce00d3f596731f776222061cc43f1359684752edc6f3c7858f33974a92c9bc96  C6/RectangleArgumentPrinciple.lean
6a8ab0005546490f91b615f6bfbe8818ba21f3afe008a893174ab1a0e3e45cb8  C6/ResidueCalcOnRectangles.lean
4e1a88e266bebfed2daa347414f6ad8f032010a4dfb0d1a25733754886d5aa1f  C5/Progressions.lean
16864dd23b3ee3251f313fac3646b8048e57bf354923e1fcf24cf28575f0527b  C5/MultiplicativeLattices.lean
df2b4085cf9e08e2ca7c2371cd15b732e46f002da0345f18b2a84d28127ab26f  C5/G08_README.md"""
GOALS = [
    "[48.3541494839071895295740498562848477132213736345082872130911 +/- 1.44e-14]",
    "[20.6372124503319220200303512339794605153950484762450837163510 +/- 1.67e-14]",
    "[-1.48452015064573113058636460056976601400195676612619012883011 +/- 1.78e-14]",
    "[-1.88045915692171937638514495981503557958994371308852437213978 +/- 2.13e-14]",
    "[-0.685141811039784118574511259280848429548868297675000780808943 +/- 2.82e-14]",
    "[0.179903115496202622869982237606393583531666816603115469194609 +/- 3.63e-14]",
    "[-0.620591575434523714962784452648711490076869534296137682030707 +/- 5.34e-14]",
    "[-1.37851942421103243372691460809776927833876735375505013005148 +/- 1.05e-13]",
    "[0.566008829418659715508606264502589670388107723049507654246889 +/- 2.27e-13]",
    "[5.28345964336916228395852134472712615425177207297122594743695 +/- 2.75e-13]",
    "[7.18370031415260640037051663330865105367656629432339129492954 +/- 3.01e-13]",
    "[3.36004924936080853165275352264765260663843678249988051128030 +/- 3.25e-13]",
    "[0.843409359028904965209465458963307885384854014417439245424528 +/- 5.49e-13]",
    "[0.597875271283473070500407599250824920725992587155697583579095 +/- 1.01e-12]",
    "[-2.63138988443575307141767883020444524508523628259619036834634 +/- 1.48e-12]",
    "[-6.15376610490839704985296342080622267557072308590018568892068 +/- 2.11e-12]",
    "[-3.04801230254178723646265576625283074749676415633124918613088 +/- 3.17e-12]",
    "[1.83769668510946764908904635122705781711052131776739119054409 +/- 4.90e-12]",
    "[1.87557591004385653941513351363419558615674858248266735610221 +/- 7.87e-12]",
    "[-4.94746934040356959364535981240026436024056177468945237555146 +/- 1.29e-11]",
    "[-7.16630456045227299891574726376338380194812092378763289172113 +/- 2.05e-11]",
    "[-3.99683428991926450033527106994091732818179258153206529360105 +/- 3.19e-11]",
    "[-1.42354039706354058777410678963753508408539915242066932735317 +/- 4.96e-11]",
    "[0.227644123650854567265028864288704519123049202635485127809448 +/- 7.76e-11]",
    "[3.66809347315120104494810923009002671270454708527031757677695 +/- 1.23e-10]",
    "[3.69174570719012870146980303115202287565540277618535851242476 +/- 1.96e-10]",
    "[2.43028273409389048101959647399002446258247314369459388207820 +/- 3.15e-10]",
    "[4.98286375492154971326728417121403308679180212681091210452696 +/- 5.04e-10]",
    "[8.21022472986849700932199722262693649994790902849042371372864 +/- 8.07e-10]",
    "[2.43575501343552876559573381535707493776557505087492447548711 +/- 1.29e-9]",
    "[-2.08214672514074007904317877726064129033060603616035151440361 +/- 2.06e-9]",
    "[-1.47178073290343471468218872801610533135290697369604502536872 +/- 3.28e-9]",
    "[-4.68850103655081362601967635160426547124936667761430909395549 +/- 5.24e-9]",
    "[-2.09760619395345666970406503496971758106198573781099142933285 +/- 8.38e-9]",
    "[1.13126477286589883297275858005139433575304752142354543457488 +/- 1.35e-8]",
    "[-2.16096049306356249766073040284718514723112158961960783580346 +/- 2.15e-8]",
    "[-1.65542539584924305074541182504105463579276652916971476931842 +/- 3.45e-8]",
    "[2.88616853361163590986785192514815221469701459828953442783262 +/- 5.53e-8]",
    "[-0.778194262125176740842033616069652145259193153690704040053021 +/- 8.89e-8]",
]
REJECTED = {}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def mutate(name, predicate, good, bad):
    """A mutant counts only if accepted control and rejected treatment both return normally."""
    assert name not in REJECTED and good != bad, name
    assert predicate(good), ("control", name)
    assert not predicate(bad), ("survivor", name)
    REJECTED[name] = True


def sources(work, mirror):
    def rev(spec):
        return subprocess.check_output(["git", "-C", str(mirror), "rev-parse", spec], text=True).strip()

    assert rev("HEAD") == OAI and rev(OAI + "^{tree}") == TREE
    paths = list(PDF.values()) + [
        "lean/docs/" + f + ".md" for f in "003 007 013 023 076 159 182".split()
    ]
    for name in CHALLENGES:
        p = "lean/ComparatorChallenges/" + name
        paths.extend([p + ".lean", p + ".json"])
        info = json.loads((work / "pins" / (p + ".json")).read_bytes())
        assert set(info["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
        assert info["theorem_names"] and "sorry" in (work / "pins" / (p + ".lean")).read_text()
        paths.append("lean/" + info["solution_module"].replace(".", "/") + ".lean")
    rows = []
    for p in paths:
        b = (work / "pins" / p).read_bytes()
        oid = hashlib.sha1(b"blob %d\x00" % len(b) + b).hexdigest()
        assert oid == rev(OAI + ":" + p), p
        rows.append(f"{p} {oid} {sha(b)}\n")
    assert len(set(rows)) == 59 and sha("".join(sorted(rows)).encode()) == ROOT
    for line in EXTERNAL.splitlines():
        digest, p = line.split()
        assert sha((work / p).read_bytes()) == digest, p
    print("git_blobs", len(rows), ROOT, "other_pins", len(EXTERNAL.splitlines()))


def project(root):
    path = root / "attacks/wave-15r/statements_only.tar"
    assert sha(path.read_bytes()) == ARCHIVE
    with tarfile.open(path) as tar:
        files = [m for m in tar if m.isfile()]
        assert len(set(m.name for m in files)) == len(files) == 41
        assert sum(m.size for m in files) == 314896
        for m in files:
            f = root / "statements_only/statements_only" / Path(m.name).name
            assert f.read_bytes() == tar.extractfile(m).read(), f
    r11 = (
        root / "attacks/checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py"
    )
    data = next(
        ast.literal_eval(a.value)
        for a in ast.parse(r11.read_text()).body
        if isinstance(a, ast.Assign) and getattr(a.targets[0], "id", "") == "GOALS"
    )
    assert data[0][:39] == GOALS
    queue = (root / "attacks/wave-20/external_math_drops_ingestion_queue.md").read_text()
    assert all(OAI + "/" + name in queue for name in PDF.values())
    assert all(
        pin in queue
        for pin in [
            "6bb031d7ecd6f25331359cd20e5d4333f389da9b",
            "61340d0b74163003b32756bb16e91d9209a5e330",
            "704d409a167f1834d9c4b31e8c03bba27373ed83",
            "6fbdced1be1cb1154052f19f5ca64052e32dc819",
            "c39a751132c88b6e8080b74c74023fd95b3d8be0",
        ]
    )
    print("archive", ARCHIVE, len(files), "goals", len(GOALS))


def records(root, paths):
    pattern = re.compile(rb'^    (report|verifier|inbox): "([^"\n ]+) ([0-9a-f]{64})"$', re.M)
    expected = dict(
        report=paths[0],
        inbox=paths[1],
        verifier=str(Path(__file__).resolve().relative_to(root.resolve())),
    )
    hashes = {"verifier": sha(Path(__file__).read_bytes())}
    for role in ("report", "inbox"):
        b = (root / expected[role]).read_bytes()
        assert len(pattern.findall(b)) == 3
        hashes[role] = sha(
            pattern.sub(lambda m: m[0] if m[1] == b"verifier" else m[0][:-65] + b"0" * 64 + b'"', b)
        )
    for role, path in expected.items():
        b = (root / path).read_bytes()
        if role != "verifier":
            entries = {k.decode(): (p.decode(), h.decode()) for k, p, h in pattern.findall(b)}
            assert entries == {k: (expected[k], hashes[k]) for k in expected}
            assert len(re.findall(rb"^  [a-z0-9_]+:", b.split(b"completion_record:\n")[1], re.M)) == 10
        print(role, "literal", sha(b), "record", hashes[role])


def c1_index(goals):
    # first 39 R11 GOALS[0] balls
    m, e = zip(*(tuple(map(F, s[1:-1].split(" +/- "))) for s in goals[:39]))
    assert len(m) == 39 and max(e) < F(1, 10**7)
    n = range(20)
    C = [[(m[i + j] + m[abs(i - j)]) / 2 for j in n] for i in n]

    def inertia(g, s):
        A = [[C[i][j] - g + s * F(i == j, 500000) for j in n] for i in n]
        neg = []
        for i in n:
            assert A[i][i]
            if A[i][i] < 0:
                neg.append(i)
            for j in range(i + 1, 20):
                t = A[j][i] / A[i][i]
                for k in range(i + 1, 20):
                    A[j][k] -= t * A[i][k]
        return neg

    mutate("C1 central count", lambda g: inertia(g, 1) == [9], 5, 3)
    mutate("C1 absent central", lambda g: len(inertia(g, -1)) == 1, 5, 0)
    for s in [-1, 1]:
        for g in (0, 1, 3, 5):
            assert inertia(g, s) == {0: [], 1: [], 3: [14], 5: [9]}[g]
    # integer complex pairs scaled by 10^40, z=(x+iy)/10^5
    S = 10**40

    def mul(a, b):
        x, y = a
        u, v = b
        return ((x * u - y * v) // S, (x * v + y * u) // S)

    def ev(x, y):
        def exp4(t, even=False):
            a, b = S, 0
            u, v = S, 0
            for k in range(1, 33):
                D = 400000 * k
                a, b = (a * x - b * y) * t // D, (a * y + b * x) * t // D
                if not even:
                    u += a
                    v += b
                elif k % 2 == 0:
                    u += a // (k + 1)
                    v += b // (k + 1)
            return u, v

        f = exp4(1, True)
        f = mul(f, f)
        f = mul(f, f)
        a, b = exp4(1), exp4(-1)
        a, b = mul(a, a), mul(b, b)
        p = q = f
        v = []
        for j in n:
            v.append((p[0] + q[0], p[1] + q[1]))
            p, q = mul(p, a), mul(q, b)
        return v

    def rectangle(P, Q, box, sub, ratio, lo, hi=None):
        # P^T(H - uu^t + ww^t)Q
        l, r, b, t = box
        basis = lambda p: sum(abs(a) * (ratio**j + 1) / 2 for j, a in enumerate(p))
        B = 8 * 21**2 * basis(P) * basis(Q)
        h = sum(P[i] * Q[j] * (C[i][j] - 5) for i in n for j in n)
        err = F(sum(map(abs, P)) * sum(map(abs, Q)), 10**7) + F(1, 10**15)
        if sub != 1:
            hi = min(hi, h - 50)
        V = [(l, b), (l, t), (r, t), (r, b), (l, b)]
        count = 0
        for (x, y), (u, v) in zip(V, V[1:]):
            d = abs(u - x) + abs(v - y)
            assert sub == 1 or d % sub == 0
            steps = d // sub if sub != 1 else 1
            charge = B * F(d, steps * 100000) ** 2 / 8 + err
            for k in range(steps):
                U, W = zip(*ev(x + (u - x) * k // steps, y + (v - y) * k // steps))
                dot = lambda p, w: sum(a * b for a, b in zip(p, w))
                z = h - F(dot(P, U) * dot(Q, U) - dot(P, W) * dot(Q, W), S * S)
                assert z + charge < hi and (lo is None or z - charge > lo), (
                    box,
                    k,
                    float(z),
                    float(charge),
                )
                count += 1
        return count

    a = [1] * 8 + [0] * 12
    b = [0] * 17 + [1] * 3
    box = (26550, 26637, 42238, 42325)
    counts = [
        rectangle(a, a, box, 1, F(7, 6), -15, -13),
        rectangle(b, b, box, 1, F(7, 6), -160, -130),
        rectangle(a, b, box, 1, F(7, 6), -10, 10),
    ]
    for k, l, r in [(0, 331, 390), (20, 390, 450), (17, 450, 550), (15, 550, 600)]:
        p = ([1] * k + [0] * (20 - k)) if k else [0] * 15 + [1, 4, 6, 4, 1]
        counts.append(rectangle(p, p, (23000, 50000, 100 * l, 100 * r), 100, F(9, 7), None, -50))
    p = [0] * 15 + [1, 4, 6, 4, 1]
    counts.append(rectangle(p, p, (26500, 50000, 33100, 38500), 100, F(9, 7), None, -65 * 256))
    return counts, rectangle, a, b, box


def c1_three(goals):
    from math import factorial, isqrt

    m = [F(s[1:-1].split(" +/- ")[0]) for s in goals[:39]]

    # Exact scalar constants and tail caps
    def e(t):
        return sum(t**i / factorial(i) for i in range(40)) + 2 * t**40 / factorial(40)

    def ch(t):
        return 1 + (t * t / 2) / (1 - t * t / 12)

    def sh(t):
        return t + t**3 / 6 / (1 - t * t / 20)

    assert F(1, 4) * (F(96, 95) ** 8) < F(7, 25) and ch(F(1, 8)) ** 8 < F(27, 25)
    assert sh(F(19, 100)) / F(19, 100) < F(101, 100)
    assert sum(F(171, 50) ** i / factorial(i) for i in range(10)) * 4 * F(99, 100) ** 8 > 100
    assert sh(F(17, 25)) < F(74, 100) and ch(F(17, 25)) < F(5, 4)
    assert (ch(F(1, 25)) - 1) * 25 < F(21, 1000) and sh(F(1, 25)) * 25 < F(1001, 1000)
    assert 20 * (F(5, 2) + F(7, 4) ** 2) * (F(74, 100) * F(1001, 1000) ** 4) ** 2 < 65
    Y = [F(7, 4), F(9, 4), F(7, 2), F(5)]
    for a, b, r in zip(Y, Y[1:], (F(89, 100), F(81, 100), F(58, 100))):
        s = a / 2
        assert ((s - s**3 / 6 + s**5 / 120) ** 2 + sh(F(1, 25)) ** 2) < (s * r) ** 2
        assert 20 * (F(5, 2) + b * b) * (F(74, 100) * r**4 + F(105, 1000) * r**3) ** 2 < 65
    assert (e(F(17, 4)) + 1) / 2 < 36 and ch(F(1, 4)) < F(21, 20) and sh(F(1, 4)) < F(26, 100)
    for a, b, t in ((F(5), F(15, 2), F(65, 100)), (F(15, 2), F(8), F(86, 100))):
        # |sin(y/2)| ≤ |y/2 - pi| ≤ t
        assert F(22, 7) - a / 2 < t and b / 2 - F(314, 100) <= t
        assert 20 * (4 + b * b) * 36**2 * ((F(26, 100) ** 2 + t * t) / (a / 2) ** 2) ** 4 < 65
    assert 20 * (4 + 8**2) * 36**2 * F(21, 80) ** 8 < 65
    S = 10**30
    I = range(20)
    R = [
        [(m[i + j] + m[abs(i - j)]) / 2 - 5 + F(i == j, 500000) for j in I] + [F(i == j) for j in I]
        for i in I
    ]
    for i in I:
        R[i] = [v / R[i][i] for v in R[i]]
        for j in I:
            if j != i:
                R[j] = [v - R[j][i] * w for v, w in zip(R[j], R[i])]
    assert all(sum(map(abs, r[20:])) < F(9, 20) for r in R)
    R = [[int(x * S) for x in r[20:]] for r in R]
    D = 10**6

    def mul(a, b):
        x, y = a
        u, v = b
        return (x * u - y * v) // S, (x * v + y * u) // S

    def series(x, y, d, sh=False):
        p = a = S
        q = b = 0
        for j in range(1, 57):
            a, b = (a * x - b * y) // (j * d), (a * y + b * x) // (j * d)
            if not sh:
                p += a
                q += b
            elif j % 2 == 0:
                p += a // (j + 1)
                q += b // (j + 1)
        return p, q

    @lru_cache(None)
    def powers(x, y):
        a = series(-x, -y, 2 * D)
        v = [(S, 0)]
        for i in range(38):
            v.append(mul(v[-1], a))
        return v

    @lru_cache(None)
    def gram(x, y, k):
        p, r = powers(x, 0), powers(0, y)
        Z = [mul(a, b) for a, b in zip(p, r)]
        u, v = zip(
            *[((Z[19 - j][0] + Z[19 + j][0]) // 2, (Z[19 - j][1] + Z[19 + j][1]) // 2) for j in I]
        )
        dot = lambda a, b: sum(x * y for x, y in zip(a, b))
        a = [dot(row, u) for row in R]
        b = [dot(row, v) for row in R]
        A, B, C = [t // (S * S) for t in (dot(u, a), dot(u, b), dot(v, b))]
        if k == 0:
            w = series(x, y, 4 * D, True)
            for _ in range(3):
                w = mul(w, w)
            e, f = mul(Z[38], (w[0], -w[1]))
            den = 4 * dot(w, w)
            assert den > 3 * S * S
            e = e * S * S // den
            f = f * S * S // den
            return A - e, B - f, C + e
        e = (
            7 * p[38][0] // 25
            if k == 1
            else 27 * (p[4][0] + 2 * p[38][0] + mul(p[36], p[36])[0]) // 6500
        )
        return A - e, B, C - e

    def B2(l):
        def upper(j):
            t = F(l * j, 2000)
            return 1 / sum(t**k / factorial(k) for k in range(11))

        w = [upper(j) for j in range(39)]
        a, b, c = [
            sum(((w[19 - j] * F(19 - j, 2) ** k + w[19 + j] * F(19 + j, 2) ** k) / 2) ** 2 for j in I)
            for k in range(3)
        ]
        return int(F(9, 10) * (isqrt(int(a * c)) + 1 + b)) + 1

    def cover(l, r, b, t, k):
        B = B2(l) + (10 if k == 0 else 0)
        todo = [(1000 * l, 1000 * r, 1000 * b, 1000 * t)]
        n = 0
        while todo:
            x, y, u, v = todo.pop()
            E = (B * ((y - x) ** 2 + (v - u) ** 2) * S + 8 * D * D - 1) // (8 * D * D) + S // 10**16
            for i, j in ((x, u), (x, v), (y, u), (y, v)):
                a, d, c = gram(i, j, k)
                if a <= E or (a - E) * (c - E) <= d * d:
                    break
            else:
                n += 1
                continue
            assert max(y - x, v - u) > 10, (l, r, b, t, x, y, u, v, a / S, d / S, c / S, E / S)
            if y - x >= v - u:
                h = (x + y) // 2
                todo.extend([(x, h, u, v), (h, y, u, v)])
            else:
                h = (u + v) // 2
                todo.extend([(x, y, u, h), (x, y, h, v)])
        return n

    cases = [
        (230, 265, 331, 385, 0),
        (230, 300, 385, 492, 0),
        (300, 400, 385, 492, 0),
        (400, 500, 385, 492, 0),
    ]
    for l, r in [
        (80, 100),
        (100, 125),
        (125, 150),
        (150, 180),
        (180, 200),
        (200, 230),
        (230, 270),
        (270, 300),
        (300, 350),
        (350, 400),
        (400, 450),
        (450, 500),
    ]:
        cases.extend([(l, r, 492, 1000, 1 if l >= 230 else 2), (l, r, 1000, 5000, 2)])
    mutate(
        "C1 large heights", lambda lower: 20 * (4 + lower**2) * 36**2 * F(21, 10 * lower) ** 8 < 65, 8, 6
    )
    mutate("C1 scalar cap", lambda z: F(96, 95) ** 8 / 4 < z, F(7, 25), F(1, 4))
    out = []
    for case in cases:
        out.append(cover(*case))
    result = sum(out), gram.cache_info().currsize
    a, b, c = gram(300000, 340000, 0)
    assert a > 0 and c > 0 and (a * c - b * b) * 500000 < -S * S

    def schur(mode):
        a, b, c = gram(80000, 670000, mode)
        return a > 0 and (a * c - b * b) * 10**5 > S * S

    mutate("C1 unpriced Schur", schur, 2, 1)
    return result


def spectral():
    leaves = c1_three(GOALS)
    assert leaves == (6555, 7398)
    print("C1 Schur leaves and evaluations", leaves)
    counts, test, a, b, box = c1_index(GOALS)
    assert counts == [4, 4, 4, 658, 660, 740, 640, 578]

    def admits(pair, bounds):
        try:
            test(*pair, box, 1, F(7, 6), *bounds)
            return True
        except AssertionError:
            return False

    mutate("C1 upper a", lambda hi: admits((a, a), (-15, hi)), -13, -16)
    mutate("C1 upper b", lambda hi: admits((b, b), (-160, hi)), -130, -170)
    mutate("C1 mixed", lambda v: admits((a, v), (-10, 10)), b, a)
    mutate(
        "C1 flipped vector",
        lambda v: admits((v, v), (-15, -13)),
        a,
        [(-1) ** i * x for i, x in enumerate(a)],
    )
    mutate("C1 trace extremum", lambda d: 12 * 247**2 > 11 * (247**2 + 43**2 + 4 * d * d), 30, 40)
    mutate("C1 compensation", lambda r: -1 + F(8, (r * r + 1) * (r * r + 4)) == F(-83, 85), 4, 2)
    mutate("C1 real gap", lambda gap: 12 * gap == 1, 1 - F(11, 12), 1 - F(7, 8))
    mutate(
        "C1 positive index",
        lambda signs: sum(v > 0 for v in signs) == 1 and math.prod(signs) < 0,
        (1, -1),
        (1, 1),
    )
    print("C1 edges", counts, "total", sum(counts))


# Fixed-quintic finite fields, coefficients in ascending order.
POLY = [3, 13, -15, -18, -1, 1]


def remainder(a, b, p):
    a = [v % p for v in a]
    while a:
        if not a[-1]:
            a.pop()
        elif len(a) < len(b):
            break
        else:
            q = a[-1] * pow(b[-1], -1, p)
            for j, c in enumerate(b):
                a[len(a) - len(b) + j] = (a[len(a) - len(b) + j] - c * q) % p
    return a


def fixed(p, degree=1, f=POLY):
    def mul(a, b):
        c = [0] * 10
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        return remainder(c, f, p)

    a = [1]
    for bit in bin(p**degree)[2:]:
        a = mul(a, a)
        if bit == "1":
            a = mul(a, [0, 1])
    a += [0, 0]
    a[1] -= 1
    a, b = f, remainder(a, f, p)
    while b:
        a, b = b, remainder(a, b, p)
    return [x * pow(a[-1], -1, p) % p for x in a]


def windows():
    A5 = [
        u
        for u in permutations(range(5))
        if sum(u[i] > u[j] for i in range(5) for j in range(i + 1, 5)) % 2 == 0
    ]

    def trace(u, j):
        def power(i):
            for _ in range(j):
                i = u[i]
            return i

        return sum(power(i) == i for i in range(5)) - 1

    m = [trace(u, 1) for u in A5]
    assert (sum(m), sum(map(abs, m)), sum(x * x for x in m)) == (0, 48, 60)
    mutate("C2 square", lambda j: sum(trace(u, j) for u in A5) == 60, 2, 1)
    mutate("C2 sign", lambda f: sum(map(f, m)) == 0, int, abs)
    assert [len(fixed(p)) - 1 for p in (2, 3, 5, 7, 11, 13)] == [0, 2, 0, 0, 0, 2]
    assert len(fixed(2, 2)) == 1
    mutate("C2 nonmultiplicativity", lambda x: (len(fixed(2)) - 2) * (len(fixed(3)) - 2) != x, 0, -1)
    mutate(
        "C2 raw normalization",
        lambda e: all((1 + k // 3) ** 2 <= 3 ** (k * e) for k in range(1, 45)),
        1,
        0,
    )
    for q in [5, 7, 17, 31]:

        def ratios(d):
            return {(n * pow(n + d, -1, q)) % q for n in range(1, q) if (n + d) % q}

        assert len(ratios(1)) == q - 2
    mutate("C2 proportional forms", lambda d: len(ratios(d)) == q - 2, 1, q)
    # K(pi*n)*pi^2 for nonzero n.
    mutate("C2 odd harmonic", lambda j: F(1 - (-1) ** j, j * j) == 2, 1, 2)
    r, H, X = 8439 * 2**207 + 1, 16 * 41959**2, 2**255
    p = H * r + 1
    assert r**2 > p and 2**414 > r and X // 2 < p < X and X**17 < r**20 < X**18
    mutate("C2 Proth", lambda a: pow(a, (r - 1) // 2, r) == r - 1, 5, 1)
    mutate(
        "C2 Pocklington", lambda a: pow(a, p - 1, p) == 1 and math.gcd(pow(a, H, p) - 1, p) == 1, 2, 1
    )
    linear = [45817458817149247556909225776130133435649823243555950941098608127967250103906, 1]
    mutate("C2 spin type", lambda f: fixed(p, f=f) == linear, POLY, [2] + POLY[1:])

    # a* = 3 - 12/5 exp(-.03262). Alternating Taylor enclosures.
    def gap(a):
        def approx(k):
            return F(12, 5) * sum((-a) ** j / math.factorial(j) for j in range(k + 1)) - F(11, 5)

        return F("0.1229751058563") < approx(9) < approx(10) < F("0.1229751058564")

    mutate("C2 strict saving", gap, F("0.26096") / 8, F("0.2609") / 8)
    print("C2 predecessor", p, r, "gap bracket OK")


def reduced(v):
    return [x - v[-1] for x in v[:-1]]


def cubic():
    U = range(1, 7)

    def hist(it):
        c = Counter(i % 7 for i in it)
        return [c[i] for i in range(7)]

    def div(x, y):
        return x * pow(y, -1, 7) % 7

    H = {a: hist(i + j + div(a, i * j) for i, j in product(U, repeat=2)) for a in U}
    C = {
        (a, b): hist(
            i + j + div(a, i * t) + div(b, j * (t + 1)) for t, i, j in product(range(1, 6), U, U)
        )
        for a, b in product(U, U)
    }
    assert H[1] == [6, 6, 6, 4, 6, 4, 4] and C[1, 2] == [18, 26, 26, 29, 29, 26, 26]
    assert C[1, 1] == [20, 21, 25, 34, 34, 25, 21]

    def norm(v):
        return sum(abs(x - sorted(v)[3]) for x in v)

    assert [
        max(map(norm, rows))
        for rows in (H.values(), C.values(), [[v[0] + 8] + v[1:] for v in C.values()])
    ] == [21, 54, 49]

    def corr(a, b, h, flip=-1):
        v = [0] * 7
        for x, i, j in product(U, range(7), range(7)):
            v[(i + flip * j + h * x) % 7] += H[a * x % 7][i] * H[b * x % 7][j]
        return reduced(v)

    def rhs(a, b, h, dc=1):
        if not h:
            return [343 * (a == b) - 57] + [0] * 5
        v = [7 * x for x in C[div(a, h), div(b, h)]]
        v[0] -= dc
        return reduced(v)

    for a, b, h in product(U, U, range(7)):
        assert corr(a, b, h) == rhs(a, b, h)
    mutate("C3 DC correction", lambda d: rhs(1, 2, 1, d) == corr(1, 2, 1), 1, 0)
    mutate("C3 conjugation", lambda s: corr(1, 2, 1, s) == rhs(1, 2, 1), -1, 1)
    mutate("C3 diagonal", lambda b: corr(1, b, 0)[0] == 286, 1, 2)
    mutate("C3 unit shift", lambda h: corr(1, 2, h) == rhs(1, 2, 1), 1, 2)
    # Cyclotomic basis modulo Phi_3 and Phi_7.
    chi = [None, 0, 2, 1, 1, 2, 0]

    def zero(D):
        return all(D[r, i] - D[2, i] - D[r, 6] + D[2, 6] == 0 for r, i in product(range(2), range(6)))

    def cube(sign):
        D = Counter((sum(chi[i] for i in t) % 3, sum(t) % 7) for t in product(U, repeat=3))
        D[0, 0] += 7 * sign
        D[1, 0] += 21 * sign
        return zero(D)

    def moment(bias, scale=7):
        D = Counter()
        for (a, b), v in C.items():
            for i, c in enumerate(v):
                D[(chi[a] + bias * chi[b]) % 3, i] += c
        for i in U:
            D[chi[i], i] += 8 * scale
            D[(chi[i] + 1) % 3, i] += 3 * scale
        return zero(D)

    mutate("C3 primary sign", cube, 1, -1)
    mutate("C3 mixed moment", moment, 1, -1)
    mutate("C3 missing twist", moment, 1, 0)
    mutate("C3 Gauss scale", lambda s: moment(1, s), 7, 1)
    mutate("C3 rank three cost", lambda z: max(map(norm, H.values())) <= 3 * z, 7, 1)
    mutate("C3 residual exponent", lambda e: F(1, 2) + e / 2 == F(5, 6), F(2, 3), F(5, 6))
    print("C3 exact correlations", 252, "7th cyclotomic basis", corr(1, 2, 1))


def physical(path):
    s = path.read_text()
    assert len(re.findall(r"^axiom PrimeGap186\.", s, re.M)) == 3
    groups = re.findall(r"def (\w+Bounds) : List (?:Inner|Outer)BoundRow :=\s*\[(.*?)\]", s, re.S)
    lengths, totals = [], []
    for title, body in groups:
        rows = [list(map(int, row.split(","))) for row in re.findall(r"\(([0-9 ,]+)\)", body)]
        lengths.append(len(rows))
        totals.append(sum(row[-1] for row in rows))
        for row in rows:
            if len(row) == 4:
                k, a, b, c = row
                k = F(k, 10**6)
            else:
                a, c = row
                b = 0
                k = F(44415113, 5000000000) if "Base" in title else F(1000843183, 10**9)
            assert c - 1 < (k * a + b / k) / 10**6 <= c, (title, row)
    assert lengths == [17, 35, 7, 10, 11, 17] and totals == [
        38927522,
        622829241,
        55254,
        435544,
        1405159,
        32422390,
    ]
    k = F(961904, 10**6)
    assert all(math.ceil((k * a + 10 / k) / 10**6) == 1 for a in (11, 12))

    def margin(d):
        return F(2624989, 10**7) * (90248755123 - 23685317816 * F(sum(totals), d)) / 23685317890 - 1

    mutate("C3 physical scale", lambda d: margin(d) > F(1, 50000), 10**12, 10**11)
    mutate("C3 hidden root change", lambda i: f"(961904, {i}, 10, 1)" in s, 11, 12)
    print("C3 rounded source rows", sum(lengths), sum(totals), margin(10**12))


def c1_gap():
    from math import factorial

    def upper(x):
        return sum(x**k / factorial(k) for k in range(49)) + x**49 / factorial(49) / (1 - x / 50)

    def lower(x):
        return sum(x**k / factorial(k) for k in range(49))

    assert upper(F(69, 10)) < 1000 < lower(F(7))
    assert upper(F(1)) < F(11, 4) and lower(F(7, 10)) > 2
    assert upper(F(12, 25)) < F(809, 500) and F(809, 500) ** 2 - F(809, 500) < 1
    assert upper(F(1, 160)) < F(101, 100)
    assert F(101, 100) * 32 * max(F(5, 2), F(65, 14)) / 160 < F(24, 25)
    assert F(2**20, 4 * 97**2) > 27 and F(192 * 4 * 97**2, 2**30) < F(7, 1000)
    assert F(3, 27) + F(3, 4 * 27) < F(1, 6)
    a = F(1007, 1000)
    assert 1 - 3 * a / 4 > F(6, 25)
    assert 8 + 30 * F(7, 10) + a * F(28, 10) + F(1, 6) < (26 * F(6, 25) - 1 - a / 2) * F(69, 10)
    assert F(12, 25) * 26 / F(11, 4) > F(1, 2) + F(10, 69) + F(676, 186)
    mutate(
        "C1 integrated cutoff",
        lambda z: F(12, 25) * 26 / F(11, 4) > F(1, 2) + F(10, 69) + F(676, z + 26),
        160,
        128,
    )
    mutate("C1 small conductors", lambda z: F(101, 100) * 32 * F(65, 14) / z < F(24, 25), 160, 156)
    return 160


def prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def energy(rows):
    return sum(v * v for v in Counter(rows).values())


def additive():
    from itertools import combinations

    p, a, b = 2917, 18, 729
    A, B, C = range(1, a + 1), range(1, b + 1), [1] + [n for n in range(2, 28) if prime(n)]
    sums = Counter(x + y for x, y in product(A, B))
    mult = Counter(x * y for x, y in product(A, C))
    assert prime(p) and len(C) == 10 and len(sums) == 746 and len(mult) == 131
    assert energy(sums) == 234258 and energy(mult) == 292 and max(mult.values()) == 3

    def free(S):
        return all(F(i + j, 2) not in S for i, j in combinations(S, 2))

    def invfree(S):
        return free(set(F(1, x) for x in S))

    mutate("C4 reciprocal AP", invfree, C, [2, 3, 6])
    assert free({2, 3, 6}) and sum(i * j == 6 for i, j in product((1, 2, 3), (2, 3, 6))) == 3

    def count(r):
        return sum(free(set(c)) for c in combinations(A, r))

    assert count(8) == 97
    mutate("C4 AP size", lambda r: count(r) == 0, 9, 8)
    mutate("C4 AP threshold", lambda R: R**3 < b and max(mult.values()) <= R, 8, 9)
    mutate("C4 wrap", lambda P: P > 2 * (len(sums) - 1) and max(mult) < P and 2 * 27**2 < P, p, 1453)
    mutate("C4 energy boundary", lambda s: energy(sums) == a * a * b - (a**3 + s * a) // 3, -1, 1)
    legendre = [pow(i, (p - 1) // 2, p) for i in range(p)]
    legendre = [-1 if x == p - 1 else x for x in legendre]

    def slide(v, d):
        t = sum(v[:d])
        w = []
        for i in range(p):
            w.append(t)
            t += v[(i + d) % p] - v[i]
        return w

    w = slide(legendre, b)
    assert sum(x * x for x in w) == b * (p - b)
    assert max(map(abs, slide(w, a))) == 1118
    mutate("C4 uniform character", lambda d: max(map(abs, slide(legendre, d))) == 64, a + b - 1, 1)
    mutate(
        "C4 signed weighting",
        lambda w: sum(x * y for x, y in zip(w, (1, -1, 1))) == 0,
        (1, 2, 1),
        (1, 1, 1),
    )

    def normpair(I):
        x, y = 1, 0
        for i in I:
            x, y = i * x + 2 * y, x + i * y
        return x, y

    mutate(
        "C4 algebraic collision",
        lambda I: normpair(I) == normpair([2, 3, 3]) == (34, 23),
        [1, 1, 10],
        [1, 1, 9],
    )
    assert sum(normpair(I) == (80, 57) for I in product(range(1, 18), repeat=4)) == 16

    def cube(P):
        U = [math.prod(x) for x in product(*[(1, q) for q in P])]
        S = Counter(x + y for x, y in product(U, repeat=2))
        return len(S), energy(S), len({x * y for x, y in product(U, repeat=2)})

    assert cube([2, 3, 5]) == (28, 168, 27) and cube([101, 103, 107, 109]) == (135, 504, 81)
    mutate("C4 arbitrary cube", lambda P: cube(P) == (36, 120, 27), [11, 13, 17], [2, 3, 5])

    def model(k, start):
        X = list(range(1, k + 1)) + list(range(start, start + k))
        G = {(x + y, (x >= start) + (y >= start)) for x, y in product(X, repeat=2)}
        return len(G) == len({x for x, _ in G})

    mutate("C4 Freiman threshold", lambda s: model(5, s), 10, 9)
    print("C4", len(sums), energy(sums), len(mult), energy(mult), "r3(18)=8")


def differences():
    def T(l, m):
        return 1 + l * (m - 1)

    def H(l, m):
        return (m - 1) * (2 + l * (m - 1))

    tests = list(product(range(1, 13), repeat=3))

    def lift(offset):
        return all(
            T(l, D * x - D + offset) == T(l * D, x) and H(l, D * x - D + offset) == D * H(l * D, x)
            for l, D, x in tests
        )

    mutate("C5 prime lift", lift, 1, 0)
    assert sum(prime(T(l * D, x)) for l, D, x in tests) == 663 and H(1, 13) == 3 * 2 * H(6, 3) == 168
    bad = lambda x: (x - 2) * ((x - 1) ** 2 - 2)

    def units(m):
        return any(bad(x) % m == 0 and math.gcd(x, m) == 1 for x in range(m))

    mutate("C5 roots", units, 2, 4)
    assert all(units(x) and (bad(x) == 0 or bad(x) % 4 == 2) for x in range(2, 501) if prime(x))
    mutate("C5 wrap", lambda n: all((d - x * x + 1) % n for d, x in product([17, -17], [2, 3])), 100, 20)
    mutate("C5 coefficient scale", lambda z: z * (2 - 1) ** 2 > 17, 19, 1)
    assert all(
        (b**4 - a**4) != math.isqrt(b**4 - a**4) ** 2 for b in range(6, 501, 3) for a in range(3, b, 3)
    )
    assert 3**4 - 0**4 == (8 + 1) ** 2
    mutate("C5 prime-only", lambda u: all((x + 1) ** 2 != 81 for x in u), [2, 3, 5, 7], [2, 3, 5, 7, 8])

    def sizes(y):
        A = [x * 2**k for x in [1, 3] for k in range(y)]
        return len({x + z for x, z in product(A, repeat=2)}), len(
            {x * z for x, z in product(A, repeat=2)}
        )

    mutate(
        "C5 dyadic term",
        lambda c: all(sizes(y) == (2 * y * y - 4 * y + c, 3 * (2 * y - 1)) for y in range(3, 65)),
        10,
        9,
    )
    mutate(
        "C5 dyadic sidon",
        lambda t: len({x + y for x, y in product(t, repeat=2)}) == 6,
        (1, 3, 9),
        (3, 2, 4),
    )
    # (1+sqrt(2))^2 - 1 = 2(1+sqrt(2)).
    mutate("C5 silver endpoint", lambda u: (u + 3, 2) == (2, 2), -1, 1)
    grid = [2**i * 3**j for i, j in product(range(3), repeat=2)]
    for mask in range(1, 512):
        A = [a for i, a in enumerate(grid) if (mask >> i) & 1]
        for h in (2, 3):
            assert energy(sum(z) for z in product(A, repeat=h)) <= ((2 * h - 1) ** 2 * len(A)) ** h
    # Two different supports on the very same aligned numerators, reduced in F_3001.
    z = pow(3, next(i for i in range(500) if pow(2, i, 625) == 26), 3001)
    assert z == 1971 and prime(3001) and len({pow(3, i, 3001) for i in range(500)}) == 500
    dense = {i: (1 + pow(z, -i, 3001)) * pow(400, -1, 3001) % 3001 for i in range(500) if i % 5}

    def rows(A):
        return all(sum(v * pow(t, a, 3001) for a, v in A.items()) % 3001 == 1 for t in [1, z])

    assert rows(dense) and all(dense.values()) and {1, 4} <= dense.keys()
    mutate("C5 sparse values", rows, {1: 1536, 6: 1466}, {1: 1536, 6: 1465})
    mutate("C5 sparse gap", lambda a: all(a - 1 != i * i - 1 for i in (2, 3, 5)), 6, 4)
    dyadic = []
    for h, lim in [(2, 48), (3, 18), (4, 14)]:
        for N in range(2, lim + 1):
            L, M = (N - 1).bit_length(), N // 2
            A = {a << i for i in range(N) for a in range(N)}
            m = len(A)
            assert m == M * N + N - M and L * L <= 4 * N
            S = {0}
            for _ in range(h):
                S = {z + a for z in S for a in A}
            G = M**h * math.comb(max(0, N - (h - 1) * (L - 1)), h)
            assert (
                G
                <= len(S)
                <= G + (N - M) * m ** (h - 1) + N * (N - 1) * (1 + 2 ** (L - 1)) * m ** (h - 2)
            )
            dyadic.append((m, G, len(S)))
        assert (
            dyadic[-1]
            == {2: (1176, 520128, 554056), 3: (171, 87480, 201193), 4: (105, 12005, 134159)}[h]
        )
    assert len(dyadic) == 77
    mutate("C5 binary gap", lambda g: 24**2 * math.comb(48 - (g - 1), 2) <= dyadic[46][-1], 6, 3)
    P = [a for a in range(324, 649) if math.gcd(a, 6) == 1]
    count = 0
    for i, j, a, b in product((1, 2), (1, 2), P, P):
        w = 2**i * 3**j
        assert a + w * b == (a + 6 * w) + w * (b - 6) and 1 <= b - 6 <= 1296 and a + 6 * w <= 1296
        assert math.gcd((a + 6 * w) * (b - 6), 6) == 1
        count += 1
    assert count == 46656 and count * 1294**2 == 78122486016
    mutate(
        "C5 close digits",
        lambda d: all(a + w * b == (a + d * w) + w * (b - 6) for a, b in product(P, P)),
        6,
        5,
    )
    print("C5 dyadic controls", len(dyadic), "collisions", count)
    print("C5", len(tests), "lifts, 663 prime, 1022 grid energies, 62 dyadic sizes")


def filters():
    def four(word, j):
        def val(flip):
            a = [c if i not in flip else -c for i, c in enumerate(word)]
            return 3 * sum(a) ** 2 - 2 * sum(a[::2] + [-x for x in a[1::2]]) ** 2

        return [val(f) for f in [(), (0,), (j,), (0, j)]]

    for n in range(2, 9):
        for w in product([1, -1], repeat=n):
            for j in range(1, n):
                a, b, c, d = four(w, j)
                assert a - b - c + d == 8 * w[0] * w[j] * (3 - 2 * (-1) ** j)
    w = [1 if i // 2 < (156, 144)[i % 2] else -1 for i in range(576)]
    values = four(w, 1)
    assert values == [576, 484, 100, 48]
    mutate("C6 contrast", lambda d: (values[0] - values[1] - values[2] + d) == 40, 48, 0)
    mutate("C6 signed order", lambda m: (3 + 2 * m) ** 2 - (3 - 2 * m) ** 2 == -24, -1, 1)
    mutate("C6 strict tail", lambda V: 2 * V + F(576, 2 * 144) < 4, F(9, 10), 1)
    mutate("C6 uniform reading", lambda eps: 1 - 10 * eps + eps**2 > 0, F(1, 10), F(11, 100))
    x, y = 1, 0
    u = []
    for n in range(21):
        u.append(3 * 25**n - 2 * x - 89)
        x, y = -7 * x - 24 * y, 24 * x - 7 * y
    assert u[:5] == [-88, 0, 2840, 23280, 842120] and min(u[2:]) > 0
    a = [-15625, 15900, -286, 12]
    mutate(
        "C6 sequence orientation",
        lambda c: all(sum(x * y for x, y in zip(c, u[i : i + 4])) == u[i + 4] for i in range(17)),
        a,
        a[::-1],
    )
    mutate("C6 prefix", lambda m: [j for j in range(m) if not u[j]] == [1], 2, 1)
    q, n, h, l = 729, 486, 324, 1459
    idx = {pow(2, k, q): k for k in range(n)}
    chi = lambda j, x: pow(2, j * idx[x], l)
    assert (
        len(idx) == n and prime(l) and len({pow(2, j, l) for j in range(n)}) == n and pow(2, n, l) == 1
    )
    T = [1, 10, 73]
    c = {j: sum(chi(-j, t) for t in T) * pow(h, -1, l) % l for j in range(n) if j % 3}
    assert len(set(c.values())) == 27 and h * sum(y * y for y in c.values()) % l == 3
    for x in idx:
        expected = sum(n * (x == t) - n // 3 * ((x - t) % 243 == 0) for t in T) * pow(h, -1, l)
        assert (sum(y * chi(j, x) for j, y in c.items()) - expected) % l == 0
    mutate("C6 inversion", lambda t: 10 * t % q == 1, 73, 72)
    mutate(
        "C6 trace",
        lambda m: all(sum(chi((1 + m * k) * j, 10) for k in range(3)) % l == 0 for j in c),
        27,
        81,
    )
    arrows = {1: (1, 10), 2: (26, 17), 4: (19, 1), 5: (8, 26), 7: (1, 10), 8: (26, 17)}
    for k in [6, 8, 10]:
        q, M = 3**k, 3 ** (k // 2)
        d = (pow(2, 2 * M // 3, q) - 1) // M
        assert d % 27 == 16
        bs = {-d * pow(2, b, M) % M: b for b in range(2 * M // 3)}
        seen, vals = {}, []
        for j in range(2 * q // 3):
            if j % 3 == 0:
                continue
            b = bs[j % M]
            t = (-3 * pow(2, -1, q) * j * b - pow(2, b, q)) % q
            vals.append((j, t))
            if j % 9 in (4, 5):
                assert seen.setdefault(t % (q // 3), j % (q // 9)) == j % (q // 9)
        assert all((t % 27, (t + 9 * j) % 27) == arrows[j % 9] for j, t in vals)
    mutate("C6 Gauss shift", lambda a: all((t + a * j) % 27 == arrows[j % 9][1] for j, t in vals), 9, -9)
    mutate("C6 odd fibre", lambda p: all(sum(x) != 0 for x in product([1, -1], repeat=p)), 3, 4)
    print("C6 exact flip/recurrence, 486 orthogonality rows, Gauss fibres 6/8/10")


def divisors(m):
    return [d for d in range(1, m + 1) if m % d == 0]


def mobius(m):
    v = [p for p in divisors(m) if prime(p)]
    return 0 if any(m % (p * p) == 0 for p in v) else (-1) ** len(v)


@lru_cache(None)
def phi_value(p, d):
    a, b = divmod(p**d - 1, math.prod(phi_value(p, e) for e in divisors(d) if e < d))
    assert b == 0
    return a


def vp(x, p):
    assert x
    j = 0
    while x % p == 0:
        j += 1
        x //= p
    return j


def alignment():
    N = 16 * 41959**2
    L = 4620
    for p in [N + 1, N * (8439 * 2**207 + 1) + 1]:
        if p == N + 1:
            assert prime(p)
        units = [d for d in divisors(L) if d > 1 and math.gcd(N, phi_value(p, d)) == 1]
        assert set(divisors(L)) - set(units) == {1, 2, 4}
        assert (p**L - 1) % (N * math.prod(phi_value(p, d) for d in units)) == 0
        assert all((phi_value(p, d) - 1 + p * mobius(d)) % (p * p) == 0 for d in units)
        c = Counter(mobius(d) for d in units)
        assert c == {1: 15, 0: 15, -1: 15}
        d0, d1, d2 = [[d for d in units if mobius(d) == s] for s in [0, 1, -1]]
        steps = [phi_value(p, d) for d in d0] + [
            phi_value(p, a) * phi_value(p, b) for a, b in zip(d1, d2)
        ]
        assert len(steps) == 30 and all(x % (p * p) == 1 for x in steps)
        assert (p**L - 1) % (N * math.prod(steps)) == 0
    mutate("C2 coprime numerator", lambda d: math.gcd(phi_value(p, d), N) == 1, 12, 4)
    mutate("C2 balanced", lambda d: phi_value(p, d) % (p * p) == 1, 12, 3)
    mutate(
        "C2 aligned count",
        lambda z: (2**z) * sum(math.comb(15, j) ** 2 for j in range(16)) == 5082890895360,
        15,
        16,
    )
    # Three complete base-3 digits. Logs are needed only modulo 3^5.
    p, t, R, N, L = 3, 2, 3, 2, 2520
    M = p**R
    factors, sections = [], []
    for u in range(t, t + R):
        rad = math.prod(d for d in divisors(u) if prime(d))
        row = [phi_value(p, u * rad * d) for d in (5, 7)]
        assert all(vp(x - 1, p) == u and x % N == 1 for x in row)
        assert (row[0] - row[1]) % p ** (u + 1) == 0
        factors += row
        sections.append([1, row[0], math.prod(row)])
    mutate("C2 full divisibility", lambda k: (p**k - 1) % (N * math.prod(factors)) == 0, L, L - 1)
    rows = [math.prod(x) for x in product(*sections)]
    assert len({math.prod(x) for x in product(*[(1, g) for g in factors])}) == 64
    mod = p ** (t + R + 2)
    logs = {pow(1 + p**t, i, mod): i for i in range(p ** (R + 2))}
    E = [logs[x % mod] for x in rows]
    assert sorted(e % M for e in E) == list(range(M))

    def unit(e):
        s = [(i, j) for i in range(M) for j in range(i)]
        return len(set(e)) == M and sum(vp(e[i] - e[j], p) for i, j in s) == sum(
            vp(i - j, p) for i, j in s
        )

    mutate("C2 residue imbalance", unit, E, [E[1] + p ** (R + 2)] + E[1:])
    mutate("C2 loses a digit", lambda r: len({x % p ** (t + r) for x in rows}) == M, R, R - 1)
    print("C2 alignment", 5082890895360, "steps", len(steps), "digits", len(E))


def transfers():
    # The pair statistic uses distinct divisors. Compare it to the moving congruence.
    X = 2**16
    large = [p for p in range(2, X) if p**20 > X**11 and p**10 <= X**7 and prime(p)]
    levels = [s for s in range(2, 64) if s**8 > X and s**4 <= X and prime(s)]
    sample = [p for p in range(X // 2 + 1, X, 2) if prime(p)]
    qualifies = [p for p in sample if any((p - 1) % r == 0 for r in large)]
    counts = [sum(p % (2 * s) == 1 for p in qualifies) for s in levels]
    by_pairs = sum(
        (p - 1) % (r * s) == 0 for p, r, s in product(sample, large, levels)
    )
    assert sum(counts) == by_pairs > 0 and levels == [5, 7, 11, 13]
    mutate(
        "C2 selected level",
        lambda power: sum((p - 1) % s**power == 0 for p, s in product(qualifies, levels))
        == by_pairs,
        1,
        2,
    )
    mutate(
        "C2 common residue",
        lambda offset: all(
            (p - 1) % s != 0 or p % (2 * s) == offset for p, s in product(qualifies, levels)
        ),
        1,
        3,
    )
    # A tied leading shell at infinity and a tied smaller pair above 5.
    def convolution(u, v):
        w = [0] * (len(u) + len(v) - 1)
        for i, a in enumerate(u):
            for j, b in enumerate(v):
                w[i + j] += a * b
        return w

    def annihilates(a, u):
        return all(sum(x * y for x, y in zip(a, u[i:])) == 0 for i in range(len(u) - len(a) + 1))

    x, y, simple, repeated = 1, 0, [], []
    for n in range(81):
        main = 2 * 25**n - 2 * 5**n * x
        assert main == 2 * 5**n * (5**n - x) and (n == 0 or main >= 2 * 5**n)
        simple.append(main - 2**n - 1)
        repeated.append(n * main - 2**n - 1)
        x, y = 3 * x - 4 * y, 4 * x + 3 * y
    top = convolution([-25, 1], [625, -30, 1])
    poly = convolution(top, [2, -3, 1])
    assert annihilates(poly, simple) and min(simple[1:] + repeated[1:]) > 0
    mutate("C6 multiple roots", lambda a: annihilates(a, repeated), convolution(poly, top), poly)
    mutate("C6 omitted transient sign", lambda n: min(simple[n:]) > 0, 1, 0)
    # At k = 2, the estimate using only six large factors is too small.
    k, d = 2, 2
    J = (2 * d) ** (d + 1)
    mutate(
        "C6 height budget",
        lambda terms: (J // 2) ** terms > 200000 * (d**4 + d * (k + 2) ** 6),
        32,
        6,
    )
    print("C2 level counts", counts, "pairs", by_pairs, "C6 tied sequences", len(simple))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--aws", type=Path)
    parser.add_argument("--math-src", type=Path)
    parser.add_argument("--arithmetic", action="store_true")
    parser.add_argument("--project", type=Path)
    parser.add_argument("--records", nargs=2)
    args = parser.parse_args()
    if not (args.project or args.aws or args.arithmetic):
        parser.error("choose --project, --aws or --arithmetic")
    if args.project:
        project(args.project)
        if args.records:
            records(args.project, args.records)
    if args.aws:
        sources(args.aws, args.math_src)
        physical(args.aws / "C3/PrimeGaps186.lean")
    if args.arithmetic or args.aws:
        c1_gap()
        spectral()
        windows()
        alignment()
        cubic()
        additive()
        differences()
        filters()
        transfers()
        counts = Counter(key[:2] for key in REJECTED)
        assert min(counts.values()) >= 10 and len(counts) == 6
        print(
            json.dumps(
                {
                    "rejections": list(REJECTED),
                    "counts": dict(sorted(counts.items())),
                    "total": len(REJECTED),
                    "status": "PASS",
                }
            )
        )


if __name__ == "__main__":
    main()
