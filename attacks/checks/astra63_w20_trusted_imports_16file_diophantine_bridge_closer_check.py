#!/usr/bin/env python3
"""Wave 20 | read-only source, arithmetic, and dual-seal replay. No proof checking."""
import argparse
from collections import Counter
from fractions import Fraction as Q
import hashlib
from io import BytesIO
import json
from math import comb
from pathlib import Path
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[2]
BASE = "astra63_w20_trusted_imports_16file_diophantine_bridge_closer"
REPORT = "attacks/wave-20/" + BASE + ".md"
CHECKER = "attacks/checks/" + BASE + "_check.py"
SI = "0a1340aebaabcfeb1466a8d176eadafa6ffeb104"
MAP = "attacks/wave-20/astra63_w20_41file_archive_closure_map_and_standalone.md"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
OAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"
GDM = "6fbdced1be1cb1154052f19f5ca64052e32dc819"
# Source lines are 1-based. Each clause is tested without using an enclosing hash.
ROWS = {
    6: ("BombieriLangConjecture", 223, 226, (143, "V.M + m ≤ g"), (147, "logHeight x / finrank ℚ F")),
    7: ("BombieriLangHeights", 424, 426, (136, "m + k + N ≤ g"), (402, "Partrec f")),
    8: ("BombieriLangHypersurface", 190, 192, (132, "d * G (g + d)"), (152, "logHeight x ≤ G")),
    11: ("EffectiveFaltings", 119, 122, (101, "m + n + r ≤ g"), (117, "ack 17 (b + 5)")),
    12: ("EffectiveFaltingsCosets", 428, 431, (259, "finrank F F' ≤ A g"), (417, "jump^[4] V")),
    13: ("EffectiveMordell", 106, 121, (51, "2 * 10 ^ 9 * d"), (107, "Arithmetic.SmoothCurve.PlaneGenus")),
    14: ("EffectiveMordellSharp", 121, 124, (26, "m + 1 = a * N"), (101, "^ 2 ^ 55")),
    17: ("EffectiveShafarevich", 99, 102, (95, "8 * C.genus - 8"), (100, "ack 28 (b + 5)")),
    26: ("MordellPlaneCurves", 67, 70, (59, "∀ m, absoluteLogHeight"), (62, "Real.log |(discr K")),
    29: ("ShafarevichVarieties", 240, 243, (223, "IntermediateField.adjoin L"), (228, "Isomorphic I J")),
    36: ("UniformBombieriLang", 99, 102, (88, "Module.rank"), (92, "∀ e, ¬ Dominates e Z")),
    37: ("UniformMordellCount", 70, 73, (12, "G^[G^[99] b] b"), (19, "jump^[16]")),
    38: ("UniformMordellCountSharp", 113, 116, (102, "G C.genus < ENat.card"), (108, "ack 11 (b + 5)")),
    39: ("VojtaConjecture", 384, 388, (262, "(j + 2) ^ 2 ^"), (345, "Real.log (2 * finrank ℚ F) ^ B")),
    40: ("ZilberPinkConjecture", 310, 313, (269, "ack 22 (δ + s + 1)"), (306, "ack 26 (δ + s + 1)")),
    41: ("ZilberPinkHeights", 392, 395, (252, "n ^ 2 + 99"), (321, "ProjectiveModel L J₀ θ")),
}
# Import name, challenge line, solution line, and two sensitive type fragments.
CHALLENGES = {
    "TruncatedVojta": [
        ("truncated_height_inequality", 281, 45, "FieldOfDefinition x", "Module.finrank K P.F ≤ r"),
        ("height_bound_on_open", 381, 69, "GeometricallyIntegral", "c < slopeThreshold"),
        ("strong_bombieri_lang", 405, 97, "IntermediateField K K'", "D = ∅")],
    "EffectiveVojta": [
        ("coverage", 1035, 368, "P : Problem", "∃ α u"),
        ("solve_correct", 1042, 376, "Partrec f", "0 < C"),
        ("prescribed_correct", 1049, 387, "0 < topologicalKrullDim", "∀ C : ℤ")],
    "UnboundedVojta": [
        ("relative_truncated_height_inequality", 284, 16, "∀ u : ℝ, 0 < u", "charge F E")],
    "EffectiveZilberPink": [
        ("computable_degree_bound", 996, 939, "ZI Y → ZLC Y", "∑ Z ∈ opt"),
        ("computable_optimal_listing", 1008, 961, "ConnectedSpace S", "OverAlgebraicNumbers j")],
    "SharpHigherABC": [("sharp_higher_abc", 50, 11, "n = 2 → P = 1", "C * cost u F")],
    "EffectiveABC": [("explicit_abc_bound", 67, 56, "Nat.Coprime a b", "cutoff δ")],
    "Schanuel": [("schanuel", 40, 12, "LinearIndependent ℚ z", "Algebra.trdeg ℚ")],
    "PadicSchanuel": [("trdeg_ge_rationalRank", 29, 246, "expRadius p", "rationalRank z")],
    "PadicLogarithms": [("leopoldt", 79, 48, "Fact p.Prime", "Units.rank F")],
    "ExtendedRiemannHypothesis": [
        ("extended_riemann_hypothesis", 110, 245, "NumberField K", "ExtendedRiemannHypothesis K")],
}
DEC = "-December-11-2026/build/main.tex"
INTRO = "/build/sections/01-introduction.tex"
PAPERS = {
    "Vojtas-conjecture-and-strong-Bombieri-Lang" + DEC:
        [(253, "thm:vojta"), (437, "thm:lang"), (6772, "thm:geometric-bound")],
    "The-abc-conjecture" + DEC: [(188, "thm:binary"), (229, "thm:curves")],
    "Effective-Zilber-Pink-for-mixed-Shimura-varieties" + DEC: [(230, "thm:main"), (240, "thm:list")],
    "Monodromy-and-algebraic-relations-among-periods" + DEC: [(3210, "thm:period-orbit")],
    "The-Mumford-Tate-conjecture-for-abelian-varieties" + DEC: [(109, "thm:mt"), (164, "thm:mixed")],
    "The-conjectures-of-Leopoldt-and-Gross-Kuzmin" + DEC: [(361, "thm:regulator-ranks")],
    "Schanuels-conjecture" + DEC: [(155, "label{sc}")],
    "The-p-adic-Schanuel-conjecture" + DEC: [(239, "thm:main")],
    "The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions" + DEC: [(104, "r:main")],
    "The-Abelian-Zilber-Pink-Conjecture-September-24-2026" + INTRO:
        [(43, "thm:main"), (85, "cor:finite-rank-translates")],
    "The-E-times-CM-Component-of-Zilber-Pink-for-Curves-in-A2-September-24-2026/build/paper.tex":
        [(81, "thm:main")],
    "Quaternionic-Division-Points-on-Curves-in-the-Siegel-Threefold-September-24-2026/build/sections/00-introduction.tex":
        [(11, "thm:main")],
    "Elliptic-Squares-and-Zilber-Pink-for-Curves-in-A2-September-24-2026" + INTRO:
        [(24, "intro:squares"), (67, "intro:zp")],
    "The-p-adic-section-conjecture-October-6-2026" + INTRO: [(31, "thm:section")],
    "The-p-adic-section-conjecture-October-6-2026/build/sections/08-global-sections.tex":
        [(122, "thm:global-descent"), (212, "cor:global-modular-curves")],
    "Log-abundance-for-compact-Kahler-spaces-under-logarithmic-Iitaka-subadditivity-October-6-2026" + INTRO:
        [(56, "thm:main")],
    "Log-abundance-in-characteristic-zero-September-24-2026/build/sections/introduction.tex":
        [(11, "thm:main")],
    "Log-abundance-in-characteristic-zero-September-24-2026/build/sections/consequences.tex":
        [(28, "cor:smooth-good-model"), (37, "q\\text{-exceptional}")],
    "Canonical-ampleness-of-compact-hyperbolic-Kahler-manifolds-September-23-2026/build/sections/introduction.tex":
        [(21, "thm:main")],
    "Uniform-Pluricanonical-Iitaka-Fibrations-October-3-2026/build/sections/introduction.tex":
        [(19, "thm:main")],
    "Arithmetic-Stein-degree-bounds-for-log-Calabi-Yau-pairs-September-25-2026/build/paper.tex":
        [(89, "thm:main")],
}
GOOGLE = {
    "NumberTheory/ClassFieldHecke/HeckeZeroExplicit": (1247, "heckeContinuation_and_zeroExplicit_corollaries"),
    "NumberTheory/ClassFieldHecke/DedekindZeta": (193, "notMem_support_conductor_primitiveArtinCharacter_iff_inertia_le"),
    "AlgebraicGeometry/AbelianVariety/MordellWeilRank": (807, "mordellWeil_rank_consequences_of_numberField"),
}


class Mismatch(Exception):
    pass


def need(ok, tag):
    if not ok:
        raise Mismatch(tag)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git_id(kind, data):
    return hashlib.sha1(kind + b" " + str(len(data)).encode() + b"\0" + data).digest()


def guard(lines, pos, token):
    tag = f"line {pos} needs {token}"
    need(1 <= pos <= len(lines) and token in lines[pos-1], tag)


def reject(counts, category, tag, test, *args):
    try:
        test(*args)
    except Mismatch as ex:
        need(str(ex) == tag, f"mutation hit wrong guard: {ex} instead of {tag}")
        counts[category] += 1
        return
    raise Mismatch(f"survivor: {tag}")


def check_rows(blob, counts, emit):
    need(len(blob) == 346624 and sha(blob) == TAR, "archive custody")
    members = {}
    with tarfile.open(fileobj=BytesIO(blob), mode="r:") as tf:
        for entry in tf:
            if entry.isdir() and entry.name == "statements_only":
                continue
            m = re.fullmatch(r"statements_only/(\w+\.lean)", entry.name)
            need(entry.isfile() and m and m[1] not in members, "unexpected or duplicate tar entry")
            members[m[1]] = tf.extractfile(entry).read()
    tree = b""
    for name, data in sorted(members.items()):
        need((ROOT / "statements_only/statements_only" / name).read_bytes() == data, "checkout " + name)
        tree += b"100644 " + name.encode() + b"\0" + git_id(b"blob", data)
    need(len(members) == 41 and git_id(b"tree", tree).hex() == TREE, SI)
    overview = (ROOT / MAP).read_bytes()
    need(sha(overview) == "03481efabd4a3f2fe11e41379dd0c6108d621cb3e2c10ea93e5da7c33a3b8bc0", MAP)
    for row, (name, start, end, *checks) in ROWS.items():
        file = name + ".lean"
        need(sorted(members)[row-1] == file, file)
        lines = members[file].decode().splitlines()
        guard(lines, start, "def Statement : Prop :=")
        guard(lines, end, "theorem statement : Statement := sorry")
        need(f"| {row:02} | [{file}]" in overview.decode(), "map " + file)
        for i, tok in checks:
            guard(lines, i, tok)
            altered = lines.copy()
            changed = tok
            for a, b in [("≤", "<"), (" < ", " ≤ "), ("∀", "∃"), (" + ", " - "), (" / ", " * "),
                         ("^ 2", "^ 3"), ("^[", "^[1"), (" * ", " + "), ("log", "exp")]:
                if a in tok:
                    changed = tok.replace(a, b, 1)
                    break
            if changed == tok:
                changed = "True"
            altered[i-1] = altered[i-1].replace(tok, changed)
            reject(counts, "SI", f"line {i} needs {tok}", guard, altered, i, tok)
        if emit:
            print(f"{name}.Statement", sha(members[file]), *lines[:end-1], sep="\n")
    print("SI", SI, "tree", TREE, "members", len(members), "rows", len(ROWS))


def read_pin(repo, pin, name):
    def git(*args):
        return subprocess.check_output(["git", "--git-dir=" + str(repo), *args])
    spec = pin + ":" + name
    data = git("cat-file", "blob", spec)
    need(git_id(b"blob", data).hex() == git("rev-parse", spec).decode().strip(), name)
    return data


def declaration(lines, line, short):
    guard(lines, line, "theorem " + short + " ")
    parts = []
    for x in lines[line-1:line+29]:
        parts.append(x)
        if re.search(r":=(?: by)?\s*$", x):
            return "\n".join(parts)
    raise Mismatch("unterminated header " + short)


def check_fragment(header, frag):
    need(frag in header, frag)


def check_external(args, counts):
    def o(path):
        return read_pin(args.openai, OAI, path)

    def g(path):
        return read_pin(args.google, GDM, path)
    need(o("lean/lean-toolchain").strip() == b"leanprover/lean4:v4.34.1", "OpenAI toolchain")
    need(g("lean-toolchain").strip() == b"leanprover/lean4:v4.36.0", "PaperLib toolchain")
    need(o("CONTENTS.md") == (args.source / "CONTENTS.md").read_bytes(), "source index")
    for family in ("382", "383", "384"):
        need(b"Comparator" in o("lean/docs/" + family + ".md"), family)
    names = []
    for cc, entries in CHALLENGES.items():
        base = "lean/ComparatorChallenges/" + cc
        cfg = json.loads(o(base + ".json"))
        need(cfg["challenge_module"] == "ComparatorChallenges." + cc, base)
        ch = o(base + ".lean").decode().splitlines()
        path = "lean/" + cfg["solution_module"].replace(".", "/") + ".lean"
        sol = o(path).decode().splitlines()
        for short, a, b, token1, token2 in entries:
            matches = [s for s in cfg["theorem_names"] if s.split(".")[-1] == short]
            need(len(matches) == 1, short)
            names.extend(matches)
            c = declaration(ch, a, short)
            s = declaration(sol, b, short)
            for hdr, token, cat in ((c, token1, "challenge"), (s, token2, "solution")):
                check_fragment(hdr, token)
                reject(counts, cat, token, check_fragment, hdr.replace(token, "True"), token)
            if args.emit:
                print(matches[0], base + ".lean:" + str(a), c, path + ":" + str(b), s, sep="\n")
    for path, anchors in PAPERS.items():
        data = o("preprints/" + path)
        if path.endswith(DEC):
            need(data == (args.source / "preprints" / path).read_bytes(), "source copy " + path)
        lines = data.decode().splitlines()
        for i, token in anchors:
            guard(lines, i, token)
        if args.emit:
            print(path, anchors, sha(data))
    for path, (line, token) in GOOGLE.items():
        data = g("PaperLib/" + path + ".lean")
        guard(data.decode().splitlines(), line, token)
    print("pinned comparator pairs", len(CHALLENGES), "headers", len(names), "TeX", len(PAPERS),
          "supplied TeX", sum(x.endswith(DEC) for x in PAPERS), "PaperLib", len(GOOGLE))
    return names


def rank(rows):
    mat = [[Q(x) for x in v] for v in rows]
    i = 0
    for j in range(len(mat[0])):
        k = next((k for k in range(i, len(mat)) if mat[k][j]), None)
        if k is None:
            continue
        mat[i], mat[k] = mat[k], mat[i]
        for r in range(i+1, len(mat)):
            a = mat[r][j] / mat[i][j]
            mat[r] = [y-a*x for x, y in zip(mat[i], mat[r])]
        i += 1
    return i


def check_formula(key, actual, expected):
    need(actual == expected, key)


def computations(counts):
    examples = {}

    def example(key, actual, expected, bad):
        check_formula(key, actual, expected)
        reject(counts, "arithmetic", key, check_formula, key, bad, expected)
        examples[key] = actual

    # Relative-different accounting, allowing several primes over one hit.
    ntests = Counter()
    for e in range(1, 21):
        for f in range(1, 12):
            for t in range(e-1, e+5):
                need(f + f*t >= e*f, "tame/wild")
                ntests["different"] += 1
    ef = [(2, 1), (1, 2)]
    example("39.different", (sum(f for e, f in ef), sum((e-1)*f for e, f in ef),
                              sum(e*f for e, f in ef)), (3, 1, 4), (3, 0, 4))
    example("39.seed", (10**16 - 2*10**15)*2**5, 256000000000000000, 25600000000000000)
    example("39.subpower", ((1 << 256) > 2049**16), True, 2**128 > 2049**16)
    # Chart boxes in a common additive log unit. Two places, two active charts.
    boxes = [[(-3, 1), (-1, 3)], [(2, 6), (0, 4)]]
    intervals = [(max(x for x, y in box), min(y for x, y in box)) for box in boxes]
    example("39.local", (intervals, sum(max(y-t, 0) for (x, y), t in zip(intervals, (0, 3)))),
            ([(-1, 1), (2, 4)], 2), ([(-3, 3), (0, 6)], 6))
    # eps>1: floor -log N on the normalized sum, not one floor per place.
    example("39.floor", (max(-3+1, -1), max(-3, -1)+max(1, -1)), (-1, 0), (0, 0))
    # Clear denominators at t = a/8. Check the exact integer comparison
    # equivalent to (t-4) log N + 6 log q <= 0, without rounding logarithms.
    for q in range(1, 21):
        for N in range(q*q, q*q+5):
            for a in range(1, 9):
                need(q**48 <= N**(32-a), "modulus tail")
                ntests["modulus"] += 1
    need(6**6 > 35**3 and 6**6 == 36**3, "square endpoint")
    for j in range(1, 61):
        for a in range(-5, 6):
            left, right = Q(1, j+1), Q(1, j)
            for i in range(1, 16):
                x = (i*right + (16-i)*left)/16
                need(1 // x == j and a*x >= min(a*left, a*right), "epsilon cell")
                ntests["cells"] += 1
    # λ = 1+√2 with absolute log height log(1+√2)/2. Over Q(√2) it doubles.
    example("06.chart", (2*3 + 9, 3 + 3), (15, 6), (9, 6))
    example("08.relative", 2 * Q(1, 2), 1, Q(1, 2))
    for D in range(1, 101):
        for m in range(1, D+1):
            R = m*(D-1)+1
            N = comb(R+m, m)
            c = 1 << (D+3)**4 if D <= 5 else None
            terms = comb(2*D, D)
            # N! <= N^N. Degree and ceiling of log2 mass both fit C(D).
            log_upper = N * (N.bit_length() + (terms*2**D + 2).bit_length())
            size = max((D+1)*N, log_upper)
            need(size.bit_length() <= (D+3)**4 and (c is None or size <= c), "elimination")
            ntests["elimination"] += 1
    example("07.minor", comb(2*(3-1)+1+2, 2), 21, comb(2*(3-1)+2, 2))
    # Degree five part of (X^3, Y^3, T-X) in T,X,Y.
    def macaulay(r):
        mons = [(r-i-j, i, j) for i in range(r+1) for j in range(r-i+1)]
        matrix = []
        for a, b, c in mons:
            if b >= 3 or c >= 3:
                matrix.append([int(z == (a, b, c)) for z in mons])
            if a:
                matrix.append([int(z == (a, b, c))-int(z == (a-1, b+1, c)) for z in mons])
        return rank(matrix), len(mons)
    example("07.rank", (macaulay(5), macaulay(4)), ((21, 21), (14, 15)), ((20, 21), (15, 15)))
    for q in range(1, 51):
        for g0 in range(1, 26):
            # Count products by binary logarithms. q.bit_length() pays product degree.
            need((q+2)*(q+1)**g0 + q.bit_length() + 1 <= (q+3)**(g0+2), "exception product")
            ntests["products"] += 1
    for d in range(1, 30):
        for h in range(50):
            L = 2*h + d
            need((d+1)*(L+2) + L.bit_length() + 1 < 20*(d+1)**2*(h+1), "height product")
            ntests["products"] += 1
    for delta in range(2, 201):
        a = comb(delta+2, 2)
        n = 2*delta
        need(n*(a + n.bit_length() + (delta+1).bit_length()) + 1 <= 16*delta**3, "singular")
        need(16*delta**3 <= delta**7 and 16*delta**3 <= (15*delta)**7, "singular cap")
        ntests["resultant"] += 1
    example("13.slope", 2 * 10**9 * 2, 4000000000, 400000000)
    example("26.quartic", (15*4, 4*10**16), (60, 40000000000000000), (60, 4000000000000000))
    example("14.field", (2**420).bit_length() - (2**55).bit_length(), 365, 420-60)
    # Marked curves: (N,m) satisfying the printed condition, m mod N = 0 or -1.
    for n in range(2, 32):
        for a in range(1, 21):
            if a*(n-1) >= 3:
                for m in (a*n, a*n-1):
                    ram = (m + int(m % n != 0))*(n-1)
                    need(ram - 2*n >= 2 and ram % 2 == 0, "superelliptic")
                    ntests["ramification"] += 1
    for d in range(1, 65):
        for delta_abs in range(1, 201):
            need(Q(delta_abs-1, d) - delta_abs - 1 < 0, "prescription")
            ntests["prescribed"] += 1
    example("11.field", (3*7, 3*11, 5), (21, 33, 5), (21, 33, 15))
    example("12.list", 7*4, 28, 7)
    for g0 in range(101):
        for r in range(g0+1):
            need(2*r*r+2*r+1 <= 2*(g0+2)**2, "coset")
            ntests["coset"] += 1
    example("17.plane", (8*2-8, comb(8*2-8+2, 2)), (8, 45), (8, 36))
    example("29.cross", (Q(2, 3), 1-Q(2, 3), 2*3*1), (Q(2, 3), Q(1, 3), 6),
            (Q(2, 3), Q(1, 3), 3))
    # Prime-to-p torsion test on the first nonzero congruence layer.
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        for a in range(1, p):
            for order in range(1, 51):
                if order % p:
                    need(pow(1+p*a, order, p*p) == (1+p*a*order) % (p*p) != 1, "inertia")
                    ntests["inertia"] += 1
    example("29.inertia", (pow(6, 4, 25), pow(6, 5, 25)), (21, 1), (21, 6))
    for degree in range(3, 11):
        for width in range(10):
            need(((degree-1)*width <= width) == (width == 0), "smooth elementary divisors")
            ntests["descent"] += 1
    # B=2, N=2. The evaluation basis is a triangular grid. Four lines give a union
    # of two weight-two cuts containing the smaller evaluation grid but not the larger one.
    def grid(q):
        return [(i, j) for i in range(q+1) for j in range(q-i+1)]
    def matrix(t, q):
        return [[x**i*y**j for i, j in grid(q)] for x, y in grid(t)]
    example("36.evaluations", (rank(matrix(4, 4)), rank(matrix(2, 4))), (15, 6), (6, 6))
    need(all(x*(x-1)*(x-2)*(x-3) == 0 for x, y in grid(2)) and
         any(x*(x-1)*(x-2)*(x-3) for x, y in grid(4)), "union test")
    example("37.seed", (4*(2+1)+21, 2+1+5, 16, 99), (33, 8, 16, 99), (33, 8, 15, 99))
    def ack(n, x):
        return [x+1, x+2, 2*x+3, 2**(x+3)-3][n]
    for n in range(1, 4):
        for m in range(1, 19):
            u = m
            for k in range(n, 0, -1):
                u = ack(k, u-1)
                need(ack(k-1, u) == ack(n, m), "Ack argument")
                ntests["ack"] += 1
    example("38.strict", (ack(3, 7), ack(2, ack(3, 6)), ack(2, ack(3, 6)+1)),
            (1021, 1021, 1023), (1021, 1019, 1021))
    # Graph y=x(x^2-1)(x^2-4) meets its sign translate in five points.
    roots = [x for x in range(-6, 7) if x*(x*x-1)*(x*x-4) == 0]
    example("40.overlap", (2*3 + len(roots), len(set(x*x for x in roots))), (11, 3), (6, 5))
    a = Q(401, 2)
    example("41.ratio", ((2*a-a).numerator, (3*a-2*a).denominator, 3**2 + 99),
            (401, 2, 108), (401, 2, 102))
    print("examples", {k: str(v) for k, v in examples.items()})
    print("finite loops", dict(ntests), "total", sum(ntests.values()))
    return len(examples)


BUCKETS = ("LOAD-BEARING PROVED", "CONDITIONAL / PARTIAL / NUMERIC",
           "HUNCHES & UNEXPLORED BRIDGES", "FAILED / REFUTED / NEGATIVE REGISTER",
           "DO-NOT-REDO & KILL CRITERIA")
FIELDS = ("proved", "open_assumptions", "hunches", "refuted", "do_not_redo", "gate_c_delta",
          "research_leverage", "audit_needed", "next_attack", "deliverables_sha256")
SLOTS = re.compile(rb'^    (report|verifier|inbox): "([^" ]+) ([a-f0-9]{64})"$', re.M)
NOTE = r"wiki/inbox/\d{8}-\d{6}_astra63-w20_trusted-imports-16file-bridges_[0-9a-f]{4}\.md"


def zero_seal(data):
    def repl(m):
        return m[0] if m[1] == b"verifier" else m[0].replace(m[3], b"0"*64)
    return sha(SLOTS.sub(repl, data))


def metadata(blob):
    body = blob.decode()
    need([x for x in body.splitlines() if x.startswith("## ")] ==
         ["## " + h for h in BUCKETS], "five buckets")
    need("Gate C: 0/6" in body and "0/16" in body, "gate")
    need(body.count("\ncompletion_record:\n") == 1, "one record")
    record = body.split("\ncompletion_record:\n")[1]
    need(tuple(re.findall(r"^  (\w+):", record, re.M)) == FIELDS, "ten fields")
    slots = SLOTS.findall(blob)
    need([a for a, b, c in slots] == [b"report", b"verifier", b"inbox"], "three slots")
    return record, {a.decode(): (b.decode(), c.decode()) for a, b, c in slots}


def check_card(body, n, name, line):
    ref = f"[{name}.lean](../../statements_only/statements_only/{name}.lean#L{line})"
    rows = [x for x in body.splitlines() if x.startswith(f"| {n:02} | ")]
    need(len(rows) == 1 and rows[0].startswith(f"| {n:02} | {ref} | EXACT_REMAINING_GAP | "),
         "verdict " + name)


def check_bundle(names, counts):
    report = (ROOT / REPORT).read_bytes()
    record, slots = metadata(report)
    note = slots["inbox"][0]
    need(re.fullmatch(NOTE, note), "note path")
    inbox = (ROOT / note).read_bytes()
    need(metadata(inbox) == (record, slots), "shared record")
    for path in (REPORT, CHECKER):
        need(("../../" + path).encode() in inbox, path)
    for n, (name, start, *_rest) in ROWS.items():
        body = report.decode()
        check_card(body, n, name, start)
        altered = re.sub(rf"(?m)^(\| {n:02} \| .*? \| )EXACT_REMAINING_GAP",
                         r"\1CLOSED_UNDER_TRUSTED_IMPORT", body)
        reject(counts, "verdict", "verdict " + name, check_card, altered, n, name, start)
    for name in names:
        need("[trusted_external_import | openai/math@0a7d702b | " + name + "]" in report.decode(), name)
    for role, path, data in (("report", REPORT, report), ("verifier", CHECKER, (ROOT / CHECKER).read_bytes()),
                              ("inbox", note, inbox)):
        digest = sha(data) if role == "verifier" else zero_seal(data)
        need(slots[role] == (path, digest), "digest " + role)
        print(role, "literal", sha(data), "record", digest)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--archive", type=Path, default=ROOT / "attacks/wave-15r/statements_only.tar")
    ap.add_argument("--openai", type=Path, required=True, help="pinned OpenAI git directory")
    ap.add_argument("--google", type=Path, required=True, help="pinned formal-papers git directory")
    ap.add_argument("--source", type=Path, required=True, help="supplied source snapshot")
    ap.add_argument("--emit", action="store_true", help="also show exact SI and upstream signatures")
    args = ap.parse_args()
    counts = Counter()
    check_rows(args.archive.read_bytes(), counts, args.emit)
    names = check_external(args, counts)
    k = computations(counts)
    check_bundle(names, counts)
    expected = {"SI": 32, "challenge": 15, "solution": 15, "arithmetic": 22, "verdict": 16}
    need(k == 22 and counts == expected, "coverage")
    print("replay", "rejected", sum(counts.values()), "survived 0", dict(counts))
    print("0/16 trusted whole files | 0/16 unconditional | Gate C: 0/6 | static checks only")


if __name__ == "__main__":
    main()
