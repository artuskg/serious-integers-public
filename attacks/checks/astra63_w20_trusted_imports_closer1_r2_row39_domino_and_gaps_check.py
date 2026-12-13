#!/usr/bin/env python3
"""Read-only input and paper-claim controls. Optional append-only checkpoint directory."""
import argparse
from fractions import Fraction as Q
import hashlib
from io import BytesIO
import itertools
import json
from math import comb, factorial, gcd
from pathlib import Path
import re
import tarfile
import uuid

ROOT = Path(__file__).resolve().parents[2]
REPORT = "attacks/wave-20/astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md"
CHECKER = "attacks/checks/astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps_check.py"
INBOX = "wiki/inbox/20261213-052000_astra63-w20_trusted-imports-closer1-r2_525c.md"
R1 = "attacks/wave-20/astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md"
E1 = "attacks/wave-20/astra63_w20_intake7_batch_e_p1_geometry.md"
FROZEN = "trusted_imports/MANIFEST.json"
ARCHIVE = "attacks/wave-15r/statements_only.tar"
PINS = {
    ARCHIVE: "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8",
    FROZEN: "723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92",
    R1: "f2b9ac514521eeb433bfa65e9da48d5adb847cf02dbd885853f5f4b5cf4bf68a",
    E1: "1656e74d3d256b62ec5fa81548531d5fbeaaadb43af5023c93c6110abe8bdd27",
}
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
# Row, file, literal Statement and theorem lines and two independent source guards.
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
# R1 crosswalk. Read only frozen statement interfaces and the adjacent theorem-name lists.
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
    "EffectiveABC": [("log_radical_bound", 59, None, "η < 1 / 2", "heightThreshold η")],
    "SharpHigherABC": [("sharp_higher_abc", 50, 11, "n = 2 → P = 1", "C * cost u F")],
}
EXTRA39 = [
    (23, "≤ 2 ^ g"), (77, ".inr v, x => v x"), (83, "max (w.norm"), (103, "IsProper toBase"),
    (132, "Algebra.adjoin k"), (154, "f * D.eqn x ^ m"), (182, "/ finrank k F"),
    (186, "min (l F P w) w.logNorm"), (225, "generatedField (t 0)"), (232, "q + s ≤ g"),
    (252, "10 ^ 16 * (b + 1) ^ 5"), (277, "≤ w.bound M"), (314, "Bounded e H"),
    (317, "(factorial e) N"), (319, "1 < ε →"), (320, "≤ lA.height P / finrank ℚ k"),
    (328, "(8 + ε)"), (341, "max (G g) B"), (342, "g + r * finrank ℚ k"),
    (343, "logRoot F + (B + weilTerm"), (344, "B = T g"), (345, "2 ^ B * (B + weilTerm"),
]

BUCKETS = ("LOAD-BEARING PROVED", "CONDITIONAL / PARTIAL / NUMERIC",
           "HUNCHES & UNEXPLORED BRIDGES", "FAILED / REFUTED / NEGATIVE REGISTER",
           "DO-NOT-REDO & KILL CRITERIA")
FIELDS = ("proved", "open_assumptions", "hunches", "refuted", "do_not_redo", "gate_c_delta",
          "research_leverage", "audit_needed", "next_attack", "deliverables_sha256")
SLOTS = re.compile(rb'^    (report|verifier|inbox): "([^" ]+) ([a-f0-9]{64})"$', re.M)


class Guard(ValueError):
    """The exact failing control is part of the mutation receipt."""


def need(ok, tag):
    if not ok:
        raise Guard(tag)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def git_id(kind, body):
    return hashlib.sha1(kind + b" " + str(len(body)).encode() + b"\0" + body).digest()


class Tests:
    def __init__(self):
        self.cases = 0
        self.killed = []

    def case(self, ok, tag):
        need(ok, tag)
        self.cases += 1

    def mutation(self, name, check, good, bad):
        need(name not in self.killed and good != bad, "bad mutation " + name)
        need(check(good), "bad baseline " + name)
        try:
            need(check(bad), name)
        except Guard as exc:
            need(str(exc) == name, "wrong guard " + name)
            self.killed.append(name)
            return
        raise Guard("survivor " + name)

    def compare(self, name, expected, actual, mutant):
        self.mutation(name, lambda x: x == expected, actual, mutant)

    def finish(self):
        return {"cases": self.cases, "killed": self.killed}


def perturb(token):
    for a, b in [("≤", "<"), (" < ", " ≤ "), ("∀", "∃"), (" + ", " - "), (" / ", " * "),
                 ("^ 2", "^ 3"), ("^[", "^[1"), (" * ", " + "), ("log", "exp"),
                 ("max", "min"), ("min", "max"), ("⁻¹", "^ 2"), ("2", "3"), ("1", "0")]:
        if a in token:
            return token.replace(a, b, 1)
    return "False"


def fragment(test, label, body, token):
    test.mutation(label, lambda s: token in s, body, body.replace(token, perturb(token)))


def sources(base):
    check = Tests()
    files = {p: (base / p).read_bytes() for p in PINS}
    for p, digest in PINS.items():
        need(sha(files[p]) == digest, p)
    members = {}
    with tarfile.open(fileobj=BytesIO(files[ARCHIVE]), mode="r:") as tf:
        for entry in tf:
            if entry.isdir() and entry.name == "statements_only":
                continue
            m = re.fullmatch(r"statements_only/(\w+\.lean)", entry.name)
            need(entry.isfile() and m and m[1] not in members, "unexpected member")
            members[m[1]] = tf.extractfile(entry).read()
    tree = b""
    for name, data in sorted(members.items()):
        need((base / "statements_only/statements_only" / name).read_bytes() == data, name)
        tree += b"100644 " + name.encode() + b"\0" + git_id(b"blob", data)
    need(len(members) == 41 and git_id(b"tree", tree).hex() == TREE, "tree")
    for row, (name, start, end, *checks) in ROWS.items():
        file = name + ".lean"
        need(sorted(members)[row-1] == file, file)
        lines = members[file].decode().splitlines()
        need(lines[start-1].startswith("def Statement : Prop :=")
             and lines[end-1] == "theorem statement : Statement := sorry", name)
        for pos, token in checks + (EXTRA39 if row == 39 else []):
            fragment(check, f"{row}:{pos}:{token}", lines[pos-1], token)
    manifest = json.loads(files[FROZEN])
    need(len(manifest["files"]) == 106, "manifest count")
    total = 0
    for name, info in manifest["files"].items():
        body = (base / "trusted_imports" / name).read_bytes()
        total += len(body)
        need(len(body) == info["bytes"] and sha(body) == info["sha256"], name)
    need(total == 922189, "manifest bytes")
    pref = base / "trusted_imports/openai_math_0a7d702b/ComparatorChallenges"
    names = []
    for module, declarations in CHALLENGES.items():
        lines = (pref / (module + ".lean")).read_text().splitlines()
        nameset = json.loads((pref / (module + ".json")).read_bytes())["theorem_names"]
        for short, pos, _, a, b in declarations:
            full, = [n for n in nameset if n.endswith("." + short)]
            names.append(full)
            need("theorem " + short + " " in lines[pos-1], full)
            buf = []
            for s in lines[pos-1:pos+32]:
                buf.append(s)
                if re.search(r":=(?: by)?\s*$", s):
                    break
            for tok in (a, b):
                fragment(check, full + " " + tok, "\n".join(buf), tok)
    print("inputs", len(members), "SI files,", len(ROWS), "rows, 106 frozen files,", len(names), "imports")
    return check.finish(), names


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


def bundle(names):
    data = [(ROOT / p).read_bytes() for p in (REPORT, CHECKER, INBOX)]
    report, checker, inbox = data
    rec, slots = metadata(report)
    need(metadata(inbox) == (rec, slots), "shared record")
    for role, path, raw in zip(("report", "verifier", "inbox"), (REPORT, CHECKER, INBOX), data):
        h = sha(raw) if role == "verifier" else zero_seal(raw)
        need(slots[role] == (path, h), "seal " + role)
        need(all(line.rstrip() == line for line in raw.splitlines()), "whitespace " + role)
        print(role, "literal", sha(raw), "record", h)
    for name in names:
        need(("[trusted_external_import | openai/math@0a7d702b | " + name + "]").encode() in report, name)
    refs = re.findall(rb'^  - "([^"]+)"$', inbox.split(b"\n---\n")[0], re.M)
    need(len(refs) >= 3 and all(x.startswith(b"../../") for x in refs), "relative sources")
    for p in (REPORT, CHECKER):
        need(("../../" + p).encode() in inbox, p)
    test = Tests()
    for row, (name, line, *_) in ROWS.items():
        entry, = [s for s in report.decode().splitlines() if s.startswith(f"| {row:02} | ")]
        ref = f"[{name}.lean](../../statements_only/statements_only/{name}.lean#L{line})"
        test.mutation("target " + name, lambda s: ref in s, entry,
                      entry.replace(f"#L{line})", f"#L{line+1})"))
        test.mutation("promotion " + name, lambda s: "| EXACT_REMAINING_GAP |" in s, entry,
                      entry.replace("EXACT_REMAINING_GAP", "CLOSED_UNDER_TRUSTED_IMPORT"))
    for i in range(1, 5):
        row, = [s for s in report.decode().splitlines() if s.startswith(f"| D{i} | ")]
        test.mutation(f"effort D{i}", lambda s: "gpt-6.3-astra | max |" in s,
                      row, row.replace("max |", "high |"))
        test.mutation(f"model D{i}", lambda s: "gpt-6.3-astra | max |" in s,
                      row, row.replace("gpt-6.3-astra", "other"))
    return test.finish(), sha(b"".join(encode(sha(raw)) for raw in data))


def powers(degree, variables):
    if variables == 1:
        yield (degree,)
    elif degree >= 0:
        for i in range(degree + 1):
            for e in powers(degree - i, variables - 1):
                yield (i,) + e


def divisible_degree(v, degree, target):
    # Monomial multiplication columns for X0 and each Xi^degree.
    seen = set()
    for j in range(v + 1):
        m = 1 if j == 0 else degree
        for x in powers(target - m, v + 1):
            seen.add(tuple(a + (m if i == j else 0) for i, a in enumerate(x)))
    return len(seen)


def charts():
    test = Tests()
    for v, degree in itertools.product(range(1, 6), range(2, 6)):
        r = v * (degree - 1) + 1
        for k in (r - 1, r):
            n = divisible_degree(v, degree, k)
            test.case(n == comb(k + v, v) - int(k < r), "Macaulay degree")
    test.compare("degree offset", 21, divisible_degree(2, 3, 5), divisible_degree(2, 3, 4))
    # Perturbed univariate x=2, homogenized x*x0-2*x0^2+u*x^2.
    # Degree 2 columns: the quadratic, x0(y*x0-x), x(y*x0-x).
    def det(y, u):
        a, b, c = (-2, y, 0), (1, -1, y), (u, 0, -1)
        return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
                + a[2]*(b[0]*c[1]-b[1]*c[0]))
    for y, u in itertools.product(range(-9, 10), repeat=2):
        test.case(det(y, u) == y - 2 + u*y*y, "affine branch determinant")
    test.compare("special coefficient", 0, det(2, 0), det(2, 1))
    # Product of a vanishing perturbation column and the previous determinant.
    test.compare("common deformation factor", 1, det(3, 0), 0 * det(3, 0))
    for a, b, c, d in itertools.product(range(-3, 4), repeat=4):
        disc = a*d-b*c
        for x in (Q(-3, 7), Q(1, 5), Q(7, 3)):
            y, z = a*x+b/x, c*x+d/x
            test.case((d*y-b*z)*(a*z-c*y) == disc**2, "projected graph")
    test.compare("nonzero projected constant", -4, -(1*2-0*3)**2, -(1*2-1*2)**2)
    # Reciprocal graph z = 1/(1+x^2), checked in rational arithmetic.
    for x in range(-100, 101):
        z = Q(1, 1+x*x)
        test.case(z*(1+x*x) == 1 and z + x*x*z == 1, "graph identity")
    test.compare("regular versus pole", 1, Q(1, 5)*(1+2**2), Q(1, 5)*2**2)
    for h in range(2, 65):
        v, degree = 5*h, 4*h
        H = comb(v*degree+1, v)
        e = 100*h**3
        n = H*(H.bit_length()+degree+(4*h+2)**2*degree+2*h*degree)
        test.case(n.bit_length() <= e, "factor estimate")
        s = 2*h*(1+2*h*(2+e))
        test.case(s + e + 8 <= 10000*h**6, "minor logarithm")
        test.case(10000*h**6 + 1 < (2*10**15*h**5)**2, "factorial versus tower")
    for u in range(2, 42):
        m = factorial(u)
        for c in range(1, u+1):
            test.case(m % c == 0, "constant denominator")
            for p in (2, 3, 5, 7, 11):
                test.case(order(m, p) >= order(c, p), "local constant")
    test.compare("factorial needed", 0, factorial(6) % 5, 6 % 5)
    test.compare("complex weight", 2, 2*order(3, 3), order(3, 3))
    return test.finish()


def order(x, p):
    need(x > 0 and p >= 2, "valuation inputs")
    i = 0
    while x % p == 0:
        x //= p
        i += 1
    return i


def positive(x):
    return max(x, 0)


def extensions():
    test = Tests()
    def loss(e, f, n, x):
        return positive(e*f*x-f*n) - e*f*positive(x-n)
    for e, f, n, z in itertools.product(range(1, 11), range(1, 8), range(0, 6), range(-9, 26)):
        x = Q(z, 3)
        delta = loss(e, f, n, x)
        budget = (e-1)*f*n
        test.case(0 <= delta <= budget and (x < n or delta == budget), "different")
    for ef in itertools.product(((1, 3), (2, 1), (3, 2), (4, 5)), repeat=3):
        mult = sum(e*f for e, f in ef)
        for x in range(-5, 9):
            upstairs = sum(positive(e*f*x-2*f) for e, f in ef)
            charge = sum(2*(e-1)*f for e, f in ef)
            test.case(upstairs-charge <= mult*positive(x-2), "tower loss")
    test.compare("different is sharp", 12, loss(3, 2, 3, 4), loss(3, 1, 3, 4))
    test.compare("residue cap", 12, loss(3, 2, 3, 4), positive(24-18)-6)
    test.compare("arch zero cap", 0, loss(2, 1, 0, 7), loss(2, 1, 1, 7))
    test.compare("floor after sum", -1, max(-1, -3+1), max(-1, -3)+max(-1, 1))
    test.compare("common cut", 13, max(8, 13), min(8, 13))
    test.compare("unbounded charge", 81, 3**2*(1+8), 3**2+8)
    test.compare("relative degree", 8, 2+3*2, 2+3)
    for t, p, ell, m in itertools.product([Q(1, j) for j in range(1, 8)],
                                           range(7), range(1, 7), range(1, 7)):
        if p <= ell*t:
            test.case(2*(1+Q(1, ell)+(t-Q(p, ell))/m) <= 6, "section price")
    test.compare("section reaches six", 6, 2*(1+1+1), 1+1+1)
    for ell, a, k, y, n, b in itertools.product(range(1, 4), range(-3, 4), range(-3, 4),
                                                 range(-3, 4), range(4), range(3)):
        # beta, sigma log norms cancel globally. Check their local signs.
        if y < -b:
            continue
        p, t, m = 1, Q(1), 3
        beta = b - ell*(k+y) + p*a
        sigma = b + m*a
        test.case(k + positive(y-n) - t*a <= b + Q(b-beta, ell) -
                  (t-Q(p, ell))*Q(sigma-b, m), "section signs")
    return test.finish()


def boxes():
    test = Tests()
    for v, t, z, y, a, n in itertools.product(range(5), (Q(1, 3), Q(1, 2), Q(1)),
                                              (1, 2, 5), range(-3, 5), range(-5, 6), range(4)):
        # Finite and infinite radii each have mass v. Negative D values allowed.
        cap = positive(y+v-n) + positive(-2*y+v)
        raw = positive(y-n) + positive(-2*y)
        for floor in (False, True):
            lo = max(a-2*v, -v) if floor else a-2*v
            difference = 2*v+cap-raw-t*(lo-a)-(8+t)*z*v
            test.case(difference <= -((8+t)*z-4-2*t)*v, "box deficit")
    test.compare("tail saving", -3, 4+2-9, 4+2-8)
    test.compare("truncation", 2, positive(1)+positive(4-3), 1+4-3-3)
    test.compare("D cap at infinity", 0, positive(-3), -3)
    test.compare("positive-floor activation", -2, max(3-6, -2), 3-6)
    test.compare("left endpoint", Q(1, 4), Q(1, 3+1), Q(1, 3))
    test.compare("right endpoint", Q(1, 3), Q(1, 3), Q(1, 3-1))
    for j in range(1, 30):
        lo, hi = Q(1, j+1), Q(1, j)
        for k in range(1, 20):
            x = lo + (hi-lo)*Q(k, 19)
            test.case(1 // x == j and 1 // lo == j+1, "open epsilon cell")
    for r in range(1, 13):
        for h in range(1, 18):
            for v in range(0, 8):
                test.case(2*(1-Q(1, r))*v >= -v, "feasible floor")
                test.case(h*v+v <= (h+1)*v, "local log bound")
    return test.finish()


def compulsory():
    test = Tests()
    primes = [q for q in range(2, 113) if all(q % a for a in range(2, q))]
    for E in range(1, 15):
        for p in primes:
            b = 0
            while p**(b+1) <= 2**E:
                b += 1
            test.case(p**b <= 2**E < p**(b+1), "Gauss coefficient loss")
            for a in range(1, 101):
                delta = Q(positive(a-b), E)
                v = (positive(a-b)+2*E-1)//(2*E)
                test.case(2*(v-1) < delta <= 2*v and
                          (a <= b or b+delta*E == a), "p-adic forced valuation")
        for G in (31, 61, 109):
            m = factorial(G)
            lower = 1
            for p in primes:
                a = order(m, p)
                b = 0
                while p**(b+1) <= 2**E:
                    b += 1
                lower *= p**((positive(a-b)+2*E-1)//(2*E))
            test.case(lower**(2*E) * 2**(E * sum(p <= 2**E for p in primes)) >= m,
                      "prime sum with bounded loss")
    test.compare("compulsory half-width", 3, (17-2+5)//6, (17-2+2)//3)
    test.compare("unit Gauss pivot", 1, max(Q(1, 8), 1), Q(1, 8))
    test.compare("activation equality", 11, 3 + Q(8, 5)*5, 3 + Q(8, 5)*4)
    test.compare("finite height cost", 12, (2+1)*(3+1), (2+1)*3)
    return test.finish()


def mordell():
    test = Tests()
    A, B = 2**420, 2**55
    def jets(m, r, kappa):
        q = m*(r-2)-kappa
        k, b = 2*m*q + m//2, 2*m*m
        return m*(k+1)-m*(m-1)//2, b*q, r-2-Q(1, 4*m)-Q(k, b)
    for m in range(3, 76):
        for r in (3, 4, m+1, m*(m-1)+1):
            for kappa in {1, m-2, m*(r-2)//2, m*(r-2)}:
                col, row, slope = jets(m, r, kappa)
                test.case(col > row and row <= m**6 and col <= m**7 and
                          slope >= Q(kappa, 2*m), "jet system")
        test.case(48*m <= m**5 and m**3 >= 1+5*m, "branch field cost")
        if m >= 4:
            test.case(m**5 >= 3**5*m and A > 5*(300+3*B), "cubic absorption")
        if m >= 5:
            test.case(m**8 >= 4**8*m and A > 8*(305+4*B), "Fermat absorption")
    for m, r, kappa, C, R, s in ((3, 5, 1, 147, 144, Q(7, 36)),
                                 (4, 4, 4, 134, 128, Q(7, 8)),
                                 (5, 5, 6, 455, 450, Q(111, 100))):
        test.compare(f"jets {m}", (C, R, s), jets(m, r, kappa), jets(m, r, kappa+1))
    for N in range(2, 350):
        for a in range(1, 100):
            if a*(N-1) >= 3:
                r = a*N
                test.case(r-2-Q(r, N)-Q(1, 2) >= Q(1, 2), "superelliptic")
    for r1, r2, r3 in itertools.permutations(range(1, 10), 3):
        T = 101
        a, b, c = (T-x*x for x in (r1, r2, r3))
        z = r1-r3
        u = Q(r1-r2, z)
        test.case((1-u)*z*z == (b-a)/u-(c-a) and 2*r1 == z+Q(c-a, z), "root inversion")
    for k in range(-80, 81):
        if k not in (0, 1):
            y = k + Q(1, k*(k-1))
            test.case(k*(k-1)*(y-k) == 1, "three marks")
    test.compare("cubic inverse sign", 2*r1, z+Q(c-a, z), z-Q(c-a, z))
    test.compare("moving slope", Q(11, 12), 3-2-Q(1, 12), 3-2-Q(1, 6))
    test.compare("Mordell exponent", 4000000000, 2*10**9*2, 2*10**8*2)
    test.compare("degree-log exponent", 36028797018963968, B, 2**56)
    test.compare("point-field discrepancy", Q(7, 4), Q(7, 4), 7)
    test.compare("factor for fourth roots", 16, 4*4, 4+4)
    test.compare("common coefficient cap", 7, max(3, 7), 3+7)
    test.compare("moving constant allowance", True, 2**424 > 2*A+851*B+4, 2**420 > 2*A+851*B+4)
    return test.finish()


def modulus():
    test = Tests()
    for radius, x, a, j in itertools.product(range(9), range(-13, 11), range(-8, 14), (0, 1)):
        original = positive(x+radius) - (max(a-2*radius, -radius) if j == 0 else a-2*radius)
        exact = positive(x)+radius-min(radius, positive(-x))-a+2*radius
        test.case(original == exact-(positive(radius-a) if j == 0 else 0), "box identity")
    test.compare("radius loss", 3, min(3, positive(7)), max(3, positive(7)))
    test.compare("floor threshold", 3, (2+1), 2)
    test.compare("gcd loss", 5, 15//gcd(15, 21), 15)
    for m in range(1, 151):
        for n in range(m, m+125):
            for c in (3, 4, 8, 15):
                # Compare the prime-specific decrease to the proposed tail cutoff.
                g = gcd(n, m)
                if n**c >= m**(c+1):
                    test.case(n**c*g >= m**(c+1), "multiplier tail")
                if g == m:
                    test.case(n**c*g >= m**(c+1), "divisibility dominance")
    # Tiny factorial models use artificial Z_s, keeping the two saturation regimes.
    # The exponential difference is computed independently from the change
    # in D and from the two separate prime caps.
    for n in range(4, 10):
        for m in (24, 120, 720, 5040, 40320):
            a = 6*(n+1)
            w = m**(n-3)+1
            q = m**(a//2)
            n0, n1 = m**(4*n), q*w
            test.case(gcd(w, m) == 1 and n1-n0 == q, "first successor")
            for z in (1, 2, 3):
                c = 9*z-6
                num = 1
                for p in (2, 3, 5, 7):
                    if m % p == 0:
                        cap = 1+(a-1)*order(m, p)
                        num *= p**(min(cap, order(n0, p))-min(cap, order(n1, p)))
                gain = num * Q(n0, n1)**c
                test.case(gain == m**(n-3)*Q(w-1, w)**c, "successor gain")
                if z == 1 or m >= 120:
                    test.case(gain > 1, "least fails")
    test.compare("strict successor", Q(331776, 15625), 24*Q(24, 25)**3, Q(24, 25)**3)
    for n, s in itertools.product(range(4, 10), range(1, 6)):
        m, y = 24, 24**s
        b = (y**(2*n)//4//m)*m+1
        def poly(x):
            return x**(n+1)-b*x+y**(n+1)
        test.case(b % m == 1 and poly(0) > 0 > poly(Q(2*y**(n+1), b))
                  and poly(y*y) > 0, "small root")
        test.case(3*(n+1) < 4*n < 6*(n+1)-1, "floor ratio")
    for j in range(1, 1001):
        test.case(Q(1, j+2) < Q(1, j+1) and 3200000*(j+2)+2 < (j+2)**32, "ABC index")
    for deg in range(1, 18):
        for p in (2, 3, 5, 7, 11, 13, 17):
            for b in range(1, 12):
                if b % p:
                    u = b + p
                    test.case((b*pow(1, deg, p)-u) % p == 0, "binomial prime")
    test.compare("missing factor over 3", 0, (1**2-4) % 3, (1-2) % 3)
    # Without full degree, x=2 gives 2^2=4=1 mod 3, but x != 1 mod 3.
    for g in range(32, 120):
        test.case(4*g*g <= 2**g, "cofinal")
        if g >= 80:
            test.case((4*g**4)**g * 2*g**8 < 2**(g*g//2), "upper logarithmic envelope")
    return test.finish()


def orbifold():
    test = Tests()
    for n, q in itertools.product(range(2, 101), range(3, 101)):
        b = max(5, n+1)
        b += (-1-b) % q
        k = (b+1)//q
        test.case(k*q-b == 1 and k <= b-2 and q+1 <= b*(q-2)
                  and b-q < max(5, n+1), "suspension")
    test.compare("Jacobian degree", 1, 2*3-5, 2*3-6)
    for u, v, count, val in [(3, 4, 3, Q(13, 12)), (4, 7, 8, Q(29, 28)), (10, 10, 27, Q(1))]:
        rays = [Q(1, u), Q(1, v)]
        i = 0
        while i+1 < len(rays):
            w = rays[i]+rays[i+1]
            if w < 1:
                rays.insert(i+1, w)
            else:
                i += 1
        test.case(len(rays) == 2+count and min(a+b for a, b in zip(rays, rays[1:])) == val,
                  "subunit resolution")
        test.compare(f"rays {u} {v}", count, len(rays)-2, len(rays)-1)
    for m in range(1, 51):
        for e in range(m, m+70):
            test.case(Q(e*(m-1), m) <= e-1 and Q(e, m) >= 1, "multiplicity")
    test.compare("Jacobian contribution", Q(3, 2), 1+Q(2-1, 2), 1-Q(1, 2))
    for g in range(2, 90):
        n, d = 7*(g-1), 8*g-8
        test.case(4*g-3 + 3*g-4 == n and d >= 2*g+2, "hyperelliptic basis")
        test.case(2*(4*n-17)+1+8 == 8*n-25 and (d-1)*comb(d+1, 2) < d**3,
                  "ground projection")
    test.compare("raw conductor", 1+12+7, 1+12+7, 1+12//3+7)
    test.compare("normalized conductor", 1+4+7, 1+12//3+7, 1+12+7)
    test.compare("plane height sum", 23, sum([5, 11, 7]), max(5, 11, 7))
    for t in range(4, 501):
        test.case(2*t <= 2**t and (2*t)**(t-1) < 2**(t*t), "diagonal times")
    for x in range(1000, 1601):
        test.case(1000*x**10+x+1 < 2**x, "Ackermann reserve")
    return test.finish()


def rank_mod(rows, p):
    a = [list(row) for row in rows]
    i = 0
    for col in range(len(a[0])):
        lead = next((j for j in range(i, len(a)) if a[j][col] % p), None)
        if lead is None:
            continue
        a[i], a[lead] = a[lead], a[i]
        inv = pow(a[i][col], -1, p)
        a[i] = [(x*inv) % p for x in a[i]]
        for j in range(i+1, len(a)):
            scalar = a[j][col]
            a[j] = [(x-scalar*y) % p for x, y in zip(a[j], a[i])]
        i += 1
    return i


def geometry():
    test = Tests()
    # Project 1,x^4,y+x to the plane on y^2=x^5-x+1.
    # A full evaluation minor gives a lower rank bound in characteristic zero.
    p = 1009
    sq = {}
    for y in range(1, p):
        sq.setdefault(y*y % p, []).append(y)
    pts = [(x, y) for x in range(1, p) for y in sq.get((x**5-x+1) % p, ())]
    test.compare("all signed points", 1100, len(pts), len(pts[::2]))
    test.compare("abscissae", 550, len({x for x, y in pts}), len(pts))
    for d, expected in [(7, 36), (8, 44)]:
        mon = [(i, j) for i in range(d+1) for j in range(d+1-i)]
        matrix = [[pow(x, 4*i, p)*pow(x+y, j, p) % p for i, j in mon] for x, y in pts]
        test.compare(f"degree {d} rank", expected, rank_mod(matrix, p), rank_mod(matrix[:30], p))
        test.case(len(mon) == comb(d+2, 2), "projection weight")
    for n in range(1, 7):
        for g in range(n, 51):
            for m in range(0, g-n+1):
                e = max(1, g)**min(m, n)
                test.case(e <= (g+2)**(2*(g+2)**2), "E1 cutout")
    test.compare("degree exponent", 25, 5**min(2, 3), 5**max(2, 3))
    test.compare("coefficient sum", 33, 3*sum([4, 7]), 3*max(4, 7))
    test.compare("height normalization", 21, 3*7, 7)
    test.compare("jump order", [17, 16, 18], [12+i for i in (5, 4, 6)], [17, 18, 16])
    for s in range(1, 65):
        for n in range(s+1):
            test.case((max(s, s**n)+5).bit_length() < 2**(s+5) and s+5+2*n+1 <= 3*s+6,
                      "separator budget")
    for b in range(2, 12):
        for n in range(1, 8):
            test.case(comb(n+b, n) <= comb(n+b*b, n), "basis sample")
    # Specialization can shrink rank at a bad parameter. Avoid its vanishing minor.
    tests = [[1, z, z*z] for z in (1, 2, 3)]
    test.compare("minor after specialization", 3, rank_mod(tests, 101), rank_mod(tests, 2))
    test.compare("sample degree", 15, comb(2+2**2, 2), comb(2+2, 2))
    return test.finish()


def envelopes():
    test = Tests()
    # At B=2^j the inequality d <= B^(B/2) splits at d=2^B.
    # Check a smaller exact surrogate using log_2(2d) for d=2^k.
    for j in range(2, 9):
        B = 2**j
        for k in range(j*B//2 + 1):
            # 2 log(2d) >= 4(k+1)/3.
            test.case((4*(k+1))**B * B >= (2**k)*3**B, "degree window")
    for h in range(2, 101):
        test.case(10000*h**6 + 1 < (2*10**15*h**5)**2 and 5*h*(5+2*h) < 100*h**3,
                  "tower peeling")
    test.compare("mark arity", 3, max(2+1, 2), max(1+1, 2))
    test.compare("abc digits", 3200000, 64000*50, 64000+50)
    test.compare("loss after floor", 3, 9-2*3, 9-2*2)
    test.compare("ramified scaling", 12, 3*2*2, 3*2)
    test.compare("higher output minimum", 3, min(7, 3), max(7, 3))
    # Distinct exponents of twisted monomials in the entire rectangular box.
    for e in range(1, 7):
        for n in range(1, 6):
            exps = {sum(i*(e+1)**k for k, i in enumerate(term))
                    for term in itertools.product(range(e+1), repeat=n)}
            test.case(exps == set(range((e+1)**n)), "root of unity")
    test.compare("minimum twist base", 5, len({0, 1, 2, 3, 3+1}), len({0, 1, 2, 3, 2+1}))
    return test.finish()



def presentations():
    test = Tests()
    for g in range(3, 141):
        for m in range(1, g):
            for n in range(1, g-m):
                s = max(2, (m*n+2*g+2)//(2*g+3))
                q = g+s
                direct, inverse = (min(m, 2), max(0, m-2)) if m <= 3 else (s, s)
                test.case(direct+inverse <= m+s-2 and max(direct, inverse) <= s
                          and direct*q+inverse*(q-1) >= m*n, "monomial capacity")
    for g in range(12, 310, 6):
        m, n = g//2, g//2-1
        test.case(m+n+1 == g and m*n == (g-1)**2//4 and m*g//6 >= g, "sharp filtration")
    test.compare("quintic adjunction", {1, 2, 3, 4}, {(i+6)%5 for i in range(4)}, set(range(4)))
    test.compare("minimum log numerator", 24, 12*2, 12*1)
    test.compare("denominator mass", 81, 3**4, 3*4)
    test.compare("denominator degree", 22, 10+4*3, 10+4*2)
    test.compare("direct slots", 70, sum([22, 22, 22, 4]), 3*22)
    test.compare("inverse capacity", 21, 22-1, 22)
    for g in range(1, 90):
        r, D = g, max(2, g)
        matrix = comb(r*D+1, r)
        test.case(matrix <= (2*(g+1)**2)**(g+1) and
                  (r*matrix).bit_length() <= 2**(g+5), "isolated point slope")
    return test.finish()


# Pin case counts and the mutation-name ledger for each mathematical test group.
# Source and document checks always run, even with a populated checkpoint directory.
GROUPS = {
    presentations: (447719, 6, "368ccd7c21f650e1eda31afef348f2b33bdef1bf4288a9edd9f920b717e49886"),
    charts: (13154, 7, "e98eb57298ea582b7c8a91b5bbd23835b4e79fc79c65bd791a6f88758d40242d"),
    extensions: (24914, 8, "6f5db712164f270f023c28d100ce50fba7669b20c1e46cdcaf62a8d37c739d4d"),
    boxes: (35495, 6, "7cbd616ee32be58d7ee06a27d3b99b16694d96bcb54da0e88e9d24060459142e"),
    compulsory: (41048, 4, "1cb26f705eac228c243d7f86fba08c879e453d2573c9af08981a8b4cdb6e59aa"),
    mordell: (36490, 11, "9f8dd912c1011c8cbd5c99b738b29052d3a20ed56d966418f9ee30a0882751c8"),
    modulus: (48126, 5, "e3a52b782c415abd31cb100cd3bcc8932454e87db7d8a6a33e0d92ec3737c188"),
    orbifold: (14479, 8, "d34013efdfdb0fbb88e9d59fe5a220fd07a1a63d0a96db50eea658f59936ae0f"),
    geometry: (9136, 10, "ada2a0cb4d0afd80c4ce725521f41e2b871c5b0e8db0c44e2d89d2f1f70a3924"),
    envelopes: (1928, 6, "5e3548d2721e489284330aafd00a504f5516f63736b8b024144842dc3d9413f0"),
}


def validate(receipt, spec, label):
    n, killed, seal = spec
    need(sha(encode(receipt)) == seal, label + " result digest")
    need(receipt["cases"] == n and len(receipt["killed"]) == killed, label + " count")


def group_result(func, spec, jobkey, work):
    label = func.__name__
    if work is not None:
        directory = work / jobkey / label
        directory.mkdir(exist_ok=True, parents=True)
        for record in sorted(directory.glob("*.json")):
            # Interruption before a complete JSON record leaves an inert attempt.
            # Never remove it or overwrite it.
            try:
                attempt = json.loads(record.read_bytes())
            except (ValueError, UnicodeError):
                continue
            need(attempt["key"] == jobkey and attempt["group"] == label, "wrong checkpoint")
            result = attempt["result"]
            validate(result, spec, label)
            return result, True
    result = func()
    validate(result, spec, label)
    if work is not None:
        payload = {"key": jobkey, "group": label, "result": result}
        with (directory / (str(uuid.uuid4()) + ".json")).open("xb") as out:
            out.write(encode(payload) + b"\n")
    return result, False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=ROOT, help="root of immutable repository inputs")
    parser.add_argument("--work", type=Path, help="optional fresh or resumed checkpoint directory")
    parser.add_argument("--emit", action="store_true", help="print every rejected variant label")
    args = parser.parse_args()
    source, names = sources(args.source)
    custody, stamp = bundle(names)
    key = sha(encode([PINS, TREE, stamp]))
    results = {"source": source, "bundle": custody}
    resumed = []
    for func, spec in GROUPS.items():
        row, reused = group_result(func, spec, key, args.work)
        results[func.__name__] = row
        if reused:
            resumed.append(func.__name__)
    killed = [name for x in results.values() for name in x["killed"]]
    cases = sum(x["cases"] for x in results.values())
    need(len(killed) == len(set(killed)) and len(killed) >= 60, "independent mutation identifiers")
    need(len(killed) == 187 and cases == 672489, "announced R2 counts")
    for raw in ((ROOT / REPORT).read_bytes(), (ROOT / INBOX).read_bytes()):
        need(b"187/187" in raw and b"672,489" in raw, "published counts")
    for label, item in results.items():
        print(label, "cases", item["cases"], "killed", len(item["killed"]))
        if args.emit:
            for variant in item["killed"]:
                print("REJECT", label, variant)
    print(json.dumps({"key": key, "resumed_groups": resumed, "cases": cases,
                      "mutations_killed": len(killed), "survivors": 0, "ledger": sha(encode(results)),
                      "whole_files": {"unconditional": 0, "trusted_conditional": 0, "remaining": 16},
                      "kernel_run": False, "gate_c": "0/6"}, sort_keys=True))


if __name__ == "__main__":
    main()
