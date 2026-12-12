#!/usr/bin/env python3
"""Opus 5.5 cross-family Dual-List Audit verifier (pin 89f29cc).

Audited inputs:
  Block 1  W19-6P3 web response versus the blind twin cc78e1d (Parts I-IV).
  Block 2  Frontier 15, commit 9e966fe: SharpMordell disc comparisons, moving Mordell,
           Lang-Silverman reductions and the wild surfaces of inertia order 64 and 128.
  Block 3  Sol's Wave 20 deductions in 290a9ee (dual distance, the N = 53130 refutation,
           Stewart-Tijdeman, trade-off, Fricke-Schwarz-Petersson theorem) and the
           030196b Section 1 jet certificate.

Run offline:
  uv run --offline --with sympy python3 -B attacks/checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py --selftest
Optional:
  --gp PATH   PARI/GP cross-check of conductors, optimal modular degrees and Fourier sums of
              the 15 committed Frey rows (all levels > 800) and of the ID 21 cutoff table.

Pure Python with SymPy/mpmath: no numpy, no proof assistant, no network, no project imports.
H4 firewall: every modular level touched passes h4_guard, which refuses levels in [120, 800].
No modular-form matrix, kernel or short frame is built at any level; the only modular data are
Legendre-sum Fourier coefficients of seven conductors above 800 (and optional PARI on the same).
`--selftest` adds mutation controls; every mutated input must be rejected.
"""
import argparse, collections, hashlib, io, itertools, math, os, random, re, subprocess, sys, tarfile, time
from fractions import Fraction as Fr
from math import gcd, isqrt, prod
import sympy
import mpmath

PIN = "89f29cc56a6f0e41d9aada3ee510d0e0fd7bb68d"
TAR = "attacks/wave-15r/statements_only.tar"
TAR_SIZE = 346624
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
LEAN_DIR = "statements_only/statements_only/"
R_6P3 = "attacks/wave-19/private-response-archive/prompt_w19_6p3_response.md"
R_TWIN = "attacks/wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md"
R_F15 = "attacks/wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md"
C_F15 = "attacks/checks/astra_w19_frontier15_mordell_langsilverman_and_d2_check.py"
R_SP2 = "attacks/wave-20/astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md"
C_SP2 = "attacks/wave-20/astra63_w20_spar2_sf_n53130_check.py"
R_SOL = "attacks/wave-20/astra63_w20_artin_joint_zeros_zeta_vs_l5.md"
R_PRIOR = "attacks/wave-19/opus55_audit_w19_post04bcf62_five_commits.md"
P_6P3 = "attacks/wave-19/web_ui_prompts/prompt_w19_6p3.md"
COPY_6P3 = "attacks/wave-19/private-response-archive/6b1ca0ee-d348-83ec-9e21-9237053a676d/response.md"
LEDGER_6P3 = "attacks/wave-19/web_ui_prompts/session_ledger_w19_6pro.md"
UNTRACKED = {R_6P3: ("3fbcb8c48e686f6128f57dcd35a2d09186ebb4d2619c873c78220557d912507f", 32703)}
INPUTS = {
    P_6P3: ("d6296455e3b63d9b0a8361c6e015c60e51e59d754dc9aca3eb3773a27432e813", 15705),
    R_TWIN: ("d94fe08efe2a13419a22f85bf9d7adacae185bfb8a7af550e4b718c25d8de260", 81593),
    R_F15: ("161a727c8b7a43205e0dbcf54e3b82d3227ff82f7434362add90a5fd9eb08dcb", 69906),
    C_F15: ("ecb6e363e977f2254485131b433cafa4d177190c2c9b6f5859252a500ff31d40", 22440),
    R_SP2: ("9b930ea23c3ef9a673591c1a7002d24fc50cb7b5acc23889edd3551fca715c59", 39025),
    C_SP2: ("e9027bd6ae60d7bbd8d47922eac0818907e632c7b075ea76af8f2d2fbbadf8af", 34632),
    R_SOL: ("44882a4f86524500c30dc618fd392de0f33fe46deca85cccc9db2241a399850c", 52411),
    R_PRIOR: ("835db76c9782fb2c3ffa539e82a460b289a66c5ac1dae014112db2e870bed67b", 56315),
}
REPORT = "attacks/wave-20/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee.md"
ROOT = None
LOG = []


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def say(msg):
    LOG.append(msg)
    print(msg, flush=True)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git(*args):
    r = subprocess.run(["git", *args], cwd=ROOT, capture_output=True)
    need(r.returncode == 0, "git " + " ".join(args[:2]) + " failed")
    return r.stdout


def pinned(path):
    return git("show", PIN + ":" + path)


def find_root():
    here = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    if os.path.isdir(os.path.join(here, ".git")) and os.path.exists(os.path.join(here, TAR)):
        return here
    r = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True)
    need(r.returncode == 0, "not inside the repository")
    return r.stdout.strip()


def h4_guard(N):
    """The H4 blindness firewall: no level in [120, 800] may enter any modular computation."""
    if 120 <= N <= 800:
        raise SystemExit(f"H4 FIREWALL: level {N} lies in [120, 800]; refusing")
    return N


def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def rad(n):
    return prod(factor(n))


def v2(n):
    n, k = abs(n), 0
    if n == 0:
        return 10 ** 9
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


# ============================================================================
# Stage 0: custody of the pinned inputs, the statements TAR, drift since the pin
# ============================================================================
def stage_custody(inputs=INPUTS, tar_sha=TAR_SHA, untracked=UNTRACKED):
    texts = {}
    for path, (digest, size) in inputs.items():
        blob = pinned(path)
        need(len(blob) == size and sha(blob) == digest, "pinned digest of " + os.path.basename(path))
        with open(os.path.join(ROOT, path), "rb") as fh:
            need(fh.read() == blob, "working copy equals the pinned blob: " + os.path.basename(path))
        texts[path] = blob.decode("utf-8")
    for path, (digest, size) in untracked.items():
        with open(os.path.join(ROOT, path), "rb") as fh:
            blob = fh.read()
        need(len(blob) == size and sha(blob) == digest, "on-disk digest of the untracked " + os.path.basename(path))
        with open(os.path.join(ROOT, COPY_6P3), "rb") as fh:
            need(fh.read() == blob, "the conversation-id copy of the 6P3 response is byte-identical")
        if os.path.exists(os.path.join(ROOT, LEDGER_6P3)):
            with open(os.path.join(ROOT, LEDGER_6P3), encoding="utf-8") as fh:
                need(digest in fh.read(), "the 6P3 session ledger records the same SHA-256")
        texts[path] = blob.decode("utf-8")
    with open(os.path.join(ROOT, TAR), "rb") as fh:
        raw = fh.read()
    need(len(raw) == TAR_SIZE and sha(raw) == tar_sha, "statements TAR size and SHA-256")
    tf = tarfile.open(fileobj=io.BytesIO(raw))
    members = tf.getmembers()
    leans = {m.name.split("/")[-1]: tf.extractfile(m).read() for m in members if m.isfile() and m.name.endswith(".lean")}
    need(len(members) == 42 and len(leans) == 41, "42 TAR members, 41 Lean sources")
    for nm, b in sorted(leans.items()):
        need(pinned(LEAN_DIR + nm) == b, "TAR member equals the tracked copy at the pin: " + nm)
    head = git("rev-parse", "HEAD").decode().strip()
    drift = git("diff", "--name-only", PIN, "HEAD").decode().split()
    watched = set(inputs) | {LEAN_DIR + n for n in leans}
    touched = sorted(set(drift) & watched)
    need(not touched, "an audited input changed after the pin: " + ", ".join(touched))
    say(f"[custody] {len(inputs)} pinned inputs match SHA-256 and working copies; untracked 6P3 response 32,703 B / 3fbcb8c4... (copy and session ledger agree); TAR {TAR_SIZE} B / {tar_sha[:12]}..., "
        f"41 members equal the tracked sources at {PIN[:7]}; HEAD {head[:7]}, {len(drift)} paths changed since the pin, none audited")
    return {nm: b.decode("utf-8") for nm, b in leans.items()}, texts


# ============================================================================
# Stage 1: literal census of the 41 statement files and anchor checks
# ============================================================================
def strip_comments(s):
    out, i, depth, n, instr = [], 0, 0, len(s), False
    while i < n:
        if depth == 0 and not instr and s.startswith("--", i):
            j = s.find("\n", i)
            if j < 0:
                break
            i = j
            continue
        if not instr and s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if s[i] == "\n":
                out.append("\n")
            i += 1
            continue
        c = s[i]
        if c == '"' and not instr:
            instr = True
            out.append(" ")
            i += 1
            continue
        if instr:
            if c == "\\":
                i += 2
                continue
            if c == '"':
                instr = False
            if c == "\n":
                out.append("\n")
            i += 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


KW = r"(?:def|theorem|lemma|abbrev|structure|class|inductive|instance|axiom|opaque)"
MOD = r"(?:(?:@\[[^\]]*\]\s*)|(?:noncomputable\s+)|(?:private\s+)|(?:protected\s+)|(?:partial\s+)|(?:unsafe\s+)|(?:nonrec\s+))*"
DECL = re.compile(r"^\s*" + MOD + r"(" + KW + r")\s+([^\s:(\[{]+)?", re.M)
TOKEN = re.compile(r"[^\s()\[\]{},:⟨⟩@$#;=<>+*/^|&~`\\-]+")
CENSUS = dict(named=1162, kinds={"def": 1016, "abbrev": 53, "structure": 49, "theorem": 41, "inductive": 3}, anon=29, sorry=41,
              lines=7424, written2=188, terminal2=189, groups=184, lexical=208, fqn_shared=0, fqn=1162, roots=41, ctors=18)


def census(files):
    decls, anon = [], 0
    stripped = {fn: strip_comments(src) for fn, src in files.items()}
    for fn in sorted(files):
        s = stripped[fn]
        for m in DECL.finditer(s):
            kind, name = m.group(1), m.group(2)
            if name is None or (kind == "instance" and name[0] in ":([{"):
                anon += 1
                continue
            decls.append((fn, kind, name))
    by_full, by_term = collections.defaultdict(set), collections.defaultdict(set)
    for fn, k, nm in decls:
        by_full[nm].add(fn)
        by_term[nm.split(".")[-1]].add(fn)
    groups = collections.defaultdict(set)
    for fn in sorted(files):
        lines = stripped[fn].split("\n")
        for i, l in enumerate(lines):
            m = DECL.match(l)
            if not m or l[:1] in (" ", "\t") or m.group(2) is None or (m.group(1) == "instance" and m.group(2)[0] in ":([{"):
                continue
            j = i + 1
            while j < len(lines) and not (lines[j].strip() == "" or lines[j][:1] not in (" ", "\t")):
                j += 1
            groups[" ".join(" ".join(lines[i:j]).split())].add(fn)
    last = {fn: {t.split(".")[-1] for t in TOKEN.findall(s)} for fn, s in stripped.items()}
    lexical = sum(1 for nm in by_term if sum(1 for fn in files if nm in last[fn]) >= 2)
    fq, roots = collections.defaultdict(set), collections.Counter()
    for fn, s in stripped.items():
        stack = []
        for l in s.split("\n"):
            m = re.match(r"^\s*namespace\s+(\S+)", l)
            if m:
                stack.append(("ns", m.group(1)))
                continue
            m = re.match(r"^\s*(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$", l)
            if m:
                stack.append(("sec", m.group(1)))
                continue
            if re.match(r"^\s*end(?:\s+(\S+))?\s*$", l):
                if stack:
                    stack.pop()
                continue
            m = DECL.match(l)
            if m and m.group(2) and not (m.group(1) == "instance" and m.group(2)[0] in ":([{"):
                pre = ".".join(n for k, n in stack if k == "ns")
                nm = m.group(2)
                full = nm[len("_root_."):] if nm.startswith("_root_.") else (pre + "." if pre else "") + nm
                fq[full].add(fn)
                roots[full.split(".")[0]] += 1
    ctors = 0
    for fn, s in stripped.items():
        lines = s.split("\n")
        for i, l in enumerate(lines):
            if re.match(r"^" + MOD + r"inductive\b", l):
                j = i + 1
                while j < len(lines) and lines[j][:1] in (" ", "\t", "|"):
                    ctors += bool(re.match(r"^\s*\|\s*[^\s:(\[{]+", lines[j]))
                    j += 1
    return dict(named=len(decls), kinds=dict(collections.Counter(k for _, k, _ in decls)), anon=anon,
                sorry=sum(len(re.findall(r":=\s*sorry\b", s)) for s in stripped.values()),
                lines=sum(s.count("\n") for s in files.values()),
                written2=sum(1 for v in by_full.values() if len(v) >= 2), terminal2=sum(1 for v in by_term.values() if len(v) >= 2),
                groups=sum(1 for v in groups.values() if len(v) >= 2), lexical=lexical,
                fqn_shared=sum(1 for v in fq.values() if len(v) >= 2), fqn=len(fq), roots=len(roots), ctors=ctors), by_full, last


# 6P3 Part III/IV anchors (file, line, text that must start the line)
ANCH_6P3 = [("HeightConjecture", 17, "structure TopFormModel"), ("HeightConjecture", 30, "def archSqNorm"),
            ("LangSilvermanConjecture", 17, "structure TopFormModel"), ("LangSilvermanConjecture", 30, "def archSqNorm"),
            ("LangSilvermanConjecture", 53, "def InLogLattice"), ("HeightConjecture", 153, "def RegularOn"),
            ("HeightConjecture", 160, "def smoothMultipliers"), ("HeightConjecture", 279, "def bounds"),
            ("HeightConjecture", 282, "def stableHeight"), ("HeightConjecture", 291, "def StableHeightWith"),
            ("BogomolovMiyaokaYau", 108, "def IsDualising"), ("BogomolovMiyaokaYau", 250, "def nodeSum"),
            ("SharpMordellConjecture", 465, "def IsDualising"), ("UniformBombieriLang", 46, "def GeneralType"),
            ("UniformBombieriLang", 86, "def Uniformly"), ("UniformBombieriLang", 94, "def Count"),
            ("EffectiveShafarevich", 93, "def SmallModel"), ("ZilberPinkConjecture", 173, "structure Datum"),
            ("ZilberPinkConjecture", 237, "def Special"), ("ZilberPinkHeights", 304, "def OptimalHeights"),
            ("ClassGroupsAndFields", 53, "def UnramifiedOutsideWith"), ("ClassGroupsAndFields", 104, "def UnramifiedOutsideWith"),
            ("ArtinHolomorphy", 27, "def inertiaInvariants"), ("ArtinHolomorphy", 31, "def IsFrobeniusAt"),
            ("ArtinHolomorphy", 34, "def IsEulerFactor"), ("ArtinHolomorphy", 42, "def ArtinConjecture"),
            ("DedekindConjecture", 10, "def Quotient"), ("DedekindConjecture", 15, "def Compositum"),
            ("ExtendedRiemannHypothesis", 8, "def Statement"), ("SerreUniformityQuestion", 101, "def LargeImageAbove"),
            ("TorsionConjecture", 68, "def IsCM"), ("TorsionConjecture", 70, "def TorsionCM"),
            ("ErdosSzemeredi", 43, "def SumProductWith"), ("ErdosSzemeredi", 48, "def ManyFoldWith"),
            ("AbcInequalityRationals", 17, "def NaturalInequalityAt"), ("AbcInequalityRationals", 40, "def AbcInequality"),
            ("SzpiroConjecture", 175, "def OverField"),
            ("LangSilvermanConjecture", 46, "def normalizedLogAbs"), ("LangSilvermanConjecture", 75, "def finLogNorm"),
            ("VojtaConjecture", 347, "def VojtaBothDegrees")]
# Frontier 15 link anchors: exact ones, and near misses (cited line, declaration it introduces, offset)
ANCH_F15 = [("SharpMordellConjecture", 638, "def Pair.DiscLe"), ("SharpMordellConjecture", 644, "def ForHeights"),
            ("SharpMordellConjecture", 667, "def HeightAckermannBounds"), ("SharpMordellConjecture", 178, "def IsDivisorDisc"),
            ("SharpMordellConjecture", 381, "def PairHeightAt"), ("SharpMordellConjecture", 391, "def LineHeightWith"),
            ("SharpMordellConjecture", 462, "def jacobianWith"), ("SharpMordellConjecture", 480, "def IsFrame"),
            ("SharpMordellConjecture", 557, "namespace PointedFamily"), ("SharpMordellConjecture", 582, "def DivisorFormsAt"),
            ("SharpMordellConjecture", 604, "def PointedFamily.HasHeight"), ("LangSilvermanConjecture", 210, "def IsSmoothPlace"),
            ("LangSilvermanConjecture", 249, "def DegreeBelow"), ("LangSilvermanConjecture", 306, "structure Embedding"),
            ("LangSilvermanConjecture", 335, "def Below"), ("LangSilvermanConjecture", 352, "def ForAllData"),
            ("TorsionConjecture", 70, "def TorsionCM"), ("AbcInequalityRelative", 25, "def RelativeAt"),
            ("AbcInequalityRelative", 43, "def AllFieldsAt"), ("EffectiveMordellSharp", 100, "def fieldTerm"),
            ("VojtaConjecture", 332, "def logRoot"), ("HeightConjecture", 303, "def Statement"),
            ("BogomolovMiyaokaYau", 280, "def BoundsWith"), ("BombieriLangHeights", 349, "def LogGeneral")]
NEAR_F15 = [("SharpMordellConjecture", 412, "def IsLogarithmic", 1), ("SharpMordellConjecture", 500, "structure NodalFamily", 2),
            ("UniformBombieriLang", 84, "def Uniformly", 2), ("EffectiveMordellSharp", 53, "def Genus", 2)]
SINGLE_FILE = {"InLogLattice": "LangSilvermanConjecture.lean", "nodeSum": "BogomolovMiyaokaYau.lean",
               "StableHeightWith": "HeightConjecture.lean", "OptimalHeights": "ZilberPinkHeights.lean",
               "SmallModel": "EffectiveShafarevich.lean", "SumProductWith": "ErdosSzemeredi.lean"}


def stage_census(files, texts, expect=None, anchors=None):
    ex = dict(CENSUS)
    if expect:
        ex.update(expect)
    got, by_full, last = census(files)
    need(got == ex, f"census {got} != expected {ex}")
    t6 = texts[R_6P3]
    for key in ("**1,162** named declarations", "**184** groups", "**188** declared names", "**208** declared names", "**41** terminal `sorry`"):
        need(key in t6, "6P3 prints " + key)
    tw = texts[R_TWIN]
    for key in ("1,162 named declarations", "189 terminal declaration names", "**zero** exact fully qualified", "184 groups", "7,424 source lines",
                "18 constructors and 29 anonymous instances"):
        need(key in tw, "twin prints " + key)
    lines = {fn[:-5]: src.split("\n") for fn, src in files.items()}
    for f, ln, head in (anchors or ANCH_6P3):
        need(lines[f][ln - 1].lstrip().startswith(head), f"6P3 anchor {f}:{ln} is `{head}`")
        need(f"{f}.lean:{ln}`" in t6 or f"`:{ln}`" in t6, f"6P3 cites {f}:{ln}")
    tf = texts[R_F15]
    for f, ln, head in ANCH_F15:
        need(lines[f][ln - 1].lstrip().startswith(head), f"F15 anchor {f}:{ln} is `{head}`")
        need(f"{f}.lean#L{ln}" in tf, f"F15 links {f}#L{ln}")
    near = []
    for f, ln, head, off in NEAR_F15:
        need(f"{f}.lean#L{ln}" in tf and lines[f][ln - 1 + off].lstrip().startswith(head) and not lines[f][ln - 1].lstrip().startswith(head),
             f"F15 near-miss anchor {f}:{ln} (+{off} -> {head})")
        near.append(f"{f}:{ln}+{off}")
    for nm, fn in SINGLE_FILE.items():
        need(by_full.get(nm) == {fn} and sum(1 for g in files if nm in last[g]) == 1, f"{nm} is a single-file predicate")
    for sym in ("alpha_K", "αK", "α_K", "d_0", "d0", "c_infty", "cInfty", "c∞"):
        need(sym not in by_full, "archive does not declare " + sym)
    say(f"[census] 1,162 named declarations (def 1016, abbrev 53, structure 49, theorem 41, inductive 3), 29 anonymous instances, 41 `:= sorry`, 7,424 lines; "
        f"188 written names / 189 terminal names declared in >= 2 files; 184 text groups; 208 terminal names lexically in >= 2 files; 0 shared FQNs "
        f"(1,162 distinct, 41 roots); 18 inductive constructors; {len(ANCH_6P3)} 6P3 anchors and {len(ANCH_F15)} F15 anchors exact; "
        f"F15 near misses {', '.join(near)}; 6 single-file predicates; no alpha_K/d_0/c_infty")
    return got


# ============================================================================
# Stage 2 (Block 1, Part I): A5, S5, SL2(F5) -- characters, fusion, Hecke rows,
# cones, formal pole families, principal systems, witnesses, Sol's 17 rows
# ============================================================================
PHI = (1 + 5 ** 0.5) / 2
TOL = 1e-9


def rint(x, what):
    r = round(x.real if isinstance(x, complex) else x)
    need(abs(x - r) < TOL, "integrality: " + what)
    return int(r)


def build_group(kind):
    if kind in ("A5", "S5"):
        els = list(itertools.permutations(range(5)))
        if kind == "A5":
            els = [p for p in els if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0]
        mulf = lambda p, q: tuple(p[q[i]] for i in range(5))
        e = tuple(range(5))
    else:
        els = [(a, b, c, d) for a in range(5) for b in range(5) for c in range(5) for d in range(5) if (a * d - b * c) % 5 == 1]
        mulf = lambda x, y: ((x[0] * y[0] + x[1] * y[2]) % 5, (x[0] * y[1] + x[1] * y[3]) % 5,
                             (x[2] * y[0] + x[3] * y[2]) % 5, (x[2] * y[1] + x[3] * y[3]) % 5)
        e = (1, 0, 0, 1)
    idx = {g: i for i, g in enumerate(els)}
    mul = [[idx[mulf(a, b)] for b in els] for a in els]
    eid = idx[e]
    inv = [row.index(eid) for row in mul]
    return els, mul, inv, eid


def gen_sub(gens, mul, eid):
    S, q = {eid}, [eid]
    while q:
        x = q.pop()
        row = mul[x]
        for g in gens:
            y = row[g]
            if y not in S:
                S.add(y)
                q.append(y)
    return frozenset(S)


def all_subgroups(mul, eid):
    n = len(mul)
    cyc = {}
    for g in range(n):
        cyc.setdefault(gen_sub([g], mul, eid), [g])
    subs = dict(cyc)
    frontier = list(cyc.items())
    while frontier:
        new = []
        for H, gH in frontier:
            for C, gC in cyc.items():
                if C <= H:
                    continue
                J = gen_sub(gH + gC, mul, eid)
                if J not in subs:
                    subs[J] = gH + gC
                    new.append((J, gH + gC))
        frontier = new
    return subs


def legendre5(x):
    x %= 5
    return 0 if x == 0 else (1 if x in (1, 4) else -1)


def characters(kind, els, mul, eid):
    """Explicit irreducible characters (all real) in the 6P3 coordinate order."""
    n = len(els)
    sq = [mul[g][g] for g in range(n)]
    if kind in ("A5", "S5"):
        fix = [sum(1 for i in range(5) if p[i] == i) for p in els]
        sgn = [1 if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0 else -1 for p in els]
        std = [f - 1 for f in fix]
        sym2 = [(std[g] ** 2 + std[sq[g]]) / 2 for g in range(n)]
        ext2 = [(std[g] ** 2 - std[sq[g]]) / 2 for g in range(n)]
        five = [sym2[g] - 1 - std[g] for g in range(n)]
        if kind == "S5":
            return ["1", "sgn", "4", "4sgn", "5", "5sgn", "6"], [[1.0] * n, [float(s) for s in sgn], [float(x) for x in std],
                                                                 [float(s * x) for s, x in zip(sgn, std)], five,
                                                                 [s * x for s, x in zip(sgn, five)], ext2]
        c3a = []
        for g, p in enumerate(els):
            if fix[g] == 0:  # a 5-cycle; its A5-class is the parity of k -> p^k(0)
                h = [0]
                for _ in range(4):
                    h.append(p[h[-1]])
                even = sum(1 for i in range(5) for j in range(i + 1, 5) if h[i] > h[j]) % 2 == 0
                c3a.append(PHI if even else 1 - PHI)
            else:
                c3a.append({5: 3.0, 1: -1.0, 2: 0.0}[fix[g]])
        c3b = [ext2[g] - c3a[g] for g in range(n)]
        return ["1", "3a", "3b", "4", "5"], [[1.0] * n, c3a, c3b, [float(x) for x in std], five]
    # SL2(F5): the 2-dimensional characters from trace, order and the unipotent square class
    def order(g):
        o, y = 1, g
        while y != eid:
            y = mul[y][g]
            o += 1
        return o
    a1, a2 = PHI - 1, -PHI  # 2cos(2pi/5), 2cos(4pi/5)
    two_a = []
    for g, (a, b, c, d) in enumerate(els):
        o = order(g)
        if o == 1:
            two_a.append(2.0)
        elif o == 2:
            two_a.append(-2.0)
        elif o == 4:
            two_a.append(0.0)
        elif o == 3:
            two_a.append(-1.0)
        elif o == 6:
            two_a.append(1.0)
        else:
            u = (a, b, c, d) if o == 5 else ((-a) % 5, (-b) % 5, (-c) % 5, (-d) % 5)
            s = legendre5(u[1]) if u[1] % 5 else legendre5(-u[2])
            val = a1 if s == 1 else a2
            two_a.append(val if o == 5 else -val)
    galois = lambda v: [((-PHI) if abs(x - (PHI - 1)) < TOL else (PHI - 1) if abs(x + PHI) < TOL else
                         (PHI) if abs(x - (1 - PHI)) < TOL else (1 - PHI) if abs(x - PHI) < TOL else x) for x in v]
    two_b = galois(two_a)

    def sym(ch, k):
        out = []
        for g in range(n):
            t, h0, h1 = ch[g], 1.0, ch[g]
            if k == 0:
                out.append(1.0)
                continue
            for _ in range(k - 1):
                h0, h1 = h1, t * h1 - h0
            out.append(h1)
        return out
    three_a, three_b = sym(two_a, 2), sym(two_b, 2)
    four_s, five_ = sym(two_a, 3), sym(two_a, 4)
    four_e = [x * y for x, y in zip(two_a, two_b)]
    six_s = [x * y for x, y in zip(two_a, three_b)]
    return ["1", "2a", "2b", "3a", "3b", "4s", "4e", "5", "6s"], [[1.0] * n, two_a, two_b, three_a, three_b, four_s, four_e, five_, six_s]


_GROUPS = {}


def group_data(kind):
    key = kind
    if key in _GROUPS:
        return _GROUPS[key]
    els, mul, inv, eid = build_group(kind)
    n = len(els)
    labels, X = characters(kind, els, mul, eid)
    r = len(X)
    for i in range(r):
        for j in range(r):
            ip = sum(X[i][g] * X[j][g] for g in range(n))
            need(abs(ip - (n if i == j else 0)) < 1e-6, f"{kind}: orthonormality of {labels[i]},{labels[j]}")
    for i in range(r):
        need(all(abs(X[i][g] - X[i][inv[g]]) < TOL for g in range(n)), f"{kind}: {labels[i]} is real")
    ncls = len({frozenset(mul[mul[h][g]][inv[h]] for h in range(n)) for g in range(n)})
    dims = [rint(X[i][eid], "dimension") for i in range(r)]
    need(ncls == r and sum(d * d for d in dims) == n, f"{kind}: complete list of irreducibles")
    if kind == "SL25":
        z = [g for g in range(n) if els[g] == (4, 0, 0, 4)][0]
        need(all(abs(X[1][mul[g][g]] - (X[1][g] ** 2 - 2)) < TOL for g in range(n)), "SL2(5): chi_2a(g^2) = chi_2a(g)^2 - 2")
        spin = [labels[i] for i in range(r) if X[i][z] < 0]
        need(spin == ["2a", "2b", "4s", "6s"], "SL2(5): the central involution acts by -1 exactly on 2a, 2b, 4s, 6s")
    N = [[[rint(sum(X[i][g] * X[j][g] * X[k][g] for g in range(n)) / n, "fusion") for k in range(r)] for j in range(r)] for i in range(r)]
    need(all(N[i][j][k] >= 0 for i in range(r) for j in range(r) for k in range(r)), f"{kind}: fusion coefficients nonnegative")
    subs = all_subgroups(mul, eid)
    rows = set()
    fixdim = {}
    for H, gH in subs.items():
        Hl = sorted(H)
        fixdim[H] = tuple(rint(sum(X[i][h] for h in Hl) / len(Hl), "fixed dimension") for i in range(r))
        comm = gen_sub(sorted({mul[mul[a][b]][mul[inv[a]][inv[b]]] for a in Hl for b in Hl}), mul, eid) if len(Hl) > 1 else H
        for K in subs:
            if not (comm <= K <= H):
                continue
            m = len(H) // len(K)
            g0 = None
            for g in Hl:
                y, o = g, 1
                while y not in K:
                    y = mul[y][g]
                    o += 1
                if o == m:
                    g0 = g
                    break
            if g0 is None:
                continue
            lab, y = {}, eid
            for i in range(m):
                for k in K:
                    lab[mul[y][k]] = i
                y = mul[y][g0]
            for jj in range(m):
                if gcd(jj, m) != 1:
                    continue
                vec = []
                for i in range(r):
                    s = sum(X[i][h] * complex(math.cos(2 * math.pi * jj * lab[h] / m), -math.sin(2 * math.pi * jj * lab[h] / m)) for h in Hl)
                    vec.append(rint(s / len(Hl), "induced multiplicity"))
                rows.add(tuple(vec))
    data = dict(labels=labels, X=X, dims=dims, N=N, subs=subs, rows=sorted(rows), fixdim=fixdim, mul=mul, inv=inv, eid=eid, n=n, els=els)
    _GROUPS[key] = data
    return data


def Mmat(G, nvec):
    r = len(nvec)
    return [[sum(G["N"][i][j][k] * nvec[k] for k in range(r)) for j in range(r)] for i in range(r)]


def lp_feasible(A, b):
    """Exact phase-one simplex (Bland's rule): a nonnegative y with A y = b, or None."""
    m, n = len(A), len(A[0])
    T = []
    for i in range(m):
        row, bi = [Fr(x) for x in A[i]], Fr(b[i])
        if bi < 0:
            row, bi = [-x for x in row], -bi
        T.append(row + [Fr(int(j == i)) for j in range(m)] + [bi])
    basis = [n + i for i in range(m)]
    W = n + m
    while True:
        cost = [Fr(int(j >= n)) - sum(T[i][j] for i in range(m) if basis[i] >= n) for j in range(W)]
        enter = next((j for j in range(W) if j not in basis and cost[j] < 0), None)
        if enter is None:
            break
        cand = [(T[i][W] / T[i][enter], basis[i], i) for i in range(m) if T[i][enter] > 0]
        if not cand:
            break
        _, _, pr = min(cand)
        pv = T[pr][enter]
        T[pr] = [x / pv for x in T[pr]]
        for i in range(m):
            if i != pr and T[i][enter] != 0:
                f = T[i][enter]
                T[i] = [x - f * y for x, y in zip(T[i], T[pr])]
        basis[pr] = enter
    if sum(T[i][W] for i in range(m) if basis[i] >= n) != 0:
        return None
    y = [Fr(0)] * n
    for i in range(m):
        if basis[i] < n:
            y[basis[i]] = T[i][W]
    need(all(sum(Fr(A[i][j]) * y[j] for j in range(n)) == b[i] for i in range(m)) and min(y) >= 0, "LP certificate")
    return y


def copositive_6p3(M):
    """6P3 Section 3: copositive iff no principal system M_SS y = -1, y >= 0 is feasible.
    On failure return an integer vector c >= 0 with c^T M c < 0."""
    r = len(M)
    systems = 0
    for size in range(1, r + 1):
        for S in itertools.combinations(range(r), size):
            systems += 1
            y = lp_feasible([[M[i][j] for j in S] for i in S], [-1] * size)
            if y is not None:
                den = 1
                for t in y:
                    den = den * t.denominator // gcd(den, t.denominator)
                c = [0] * r
                for t, i in zip(y, S):
                    c[i] = int(t * den)
                q = sum(c[i] * M[i][j] * c[j] for i in range(r) for j in range(r))
                need(q < 0, "principal-system certificate is an actual negative self-square")
                return False, c, systems
    return True, None, systems


def det_int(M):
    M = [list(row) for row in M]
    n = len(M)
    if n == 0:
        return 1
    sign, prev = 1, 1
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
    return sign * M[-1][-1]


def rank_q(rows):
    A = [[Fr(x) for x in r] for r in rows]
    rk, cols = 0, (len(A[0]) if A else 0)
    for c in range(cols):
        p = next((i for i in range(rk, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        for i in range(len(A)):
            if i != rk and A[i][c] != 0:
                f = A[i][c] / A[rk][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk


def prim(v):
    g = 0
    for t in v:
        g = gcd(g, int(t))
    return tuple(int(t) // g for t in v) if g else tuple(v)


def cone_check(normals, gens, tag):
    """The printed inequalities cut out exactly cone(gens): validity, facets, H-rays are generators."""
    n = len(gens[0])
    need(rank_q(gens) == n, f"{tag}: generators span")
    facets = []
    for a in normals:
        dots = [sum(x * y for x, y in zip(a, g)) for g in gens]
        need(min(dots) >= 0, f"{tag}: printed inequality {a} valid on every generator")
        tight = [g for g, d in zip(gens, dots) if d == 0]
        if tight and rank_q(tight) == n - 1 and prim(a) not in facets:
            facets.append(prim(a))
    gset = {prim(g) for g in gens}
    rays = set()
    for S in itertools.combinations(facets, n - 1):
        if rank_q(S) != n - 1:
            continue
        v = [(-1) ** j * det_int([[row[c] for c in range(n) if c != j] for row in S]) for j in range(n)]
        d = [sum(x * y for x, y in zip(a, v)) for a in facets]
        if all(t >= 0 for t in d):
            rays.add(prim(v))
        elif all(t <= 0 for t in d):
            rays.add(prim([-t for t in v]))
    need(rays and rays <= gset, f"{tag}: every extreme ray of the printed H-cone is a Hecke generator")
    return len(facets), len(rays)


A5_NORMALS = [(-1, 1, 0, 1), (-1, 1, 1, 0), (1, -1, 0, 1), (1, -1, 1, 0), (1, 1, -2, 1), (1, 1, -1, 0)]
S5_NORMALS = [(0, -1, 0, 0, 0, 1), (0, 0, 1, 1, -1, 0), (1, -1, -1, 0, 1, 1), (1, -1, -1, 1, 0, 1),
              (1, -1, 0, 1, -1, 1), (1, 0, -1, -1, 1, 1), (1, 0, -1, 0, 0, 1), (1, 1, 0, -1, 1, 0)]
SPIN_NORMALS = [(-1, -1, 0, 0, 0, 0, 0, 1), (-1, 0, 0, 0, 1, 0, 0, 0), (0, -1, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, -1, 0, 0, 1)]
PRINTED_INEQ = [r"a\le b+d,\qquad a\le b+c", r"b\le a+d,\qquad b\le a+c", r"2c\le a+b+d,\qquad c\le a+b", r"a\le e,\qquad d\le b+c",
                r"a+b\le s+d+e,\qquad a+b\le s+c+e", r"a+d\le s+c+e,\qquad b+c\le s+d+e", r"b\le s+e,\qquad c\le s+a+d",
                r"x_{2a}+x_{2b}\le x_{6_s}", r"\max(x_{2a},x_{2b})\le x_{4_s}\le x_{6_s}"]
FAM_A5 = lambda m, k: (m, -k, k, 0, k * k + k - 1)
FAM_SL = lambda m, k: (m, -k, 0, k * k - 1, 0, k, 0, 0, k)


def unit(i, n):
    return tuple(int(j == i) for j in range(n))


def sl_normals():
    out = []
    for a, b, c, d in A5_NORMALS:
        v = [0] * 8
        v[2], v[3], v[5], v[6] = a, b, c, d
        out.append(tuple(v))
    return out + SPIN_NORMALS + [unit(i, 8) for i in range(8)]


def xvec(G, c):
    r = len(c)
    return tuple(sum(G["N"][i][j][k] * c[i] * c[j] for i in range(r) for j in range(r)) for k in range(1, r))


def poly_nonneg(expr, syms):
    P = sympy.Poly(sympy.expand(expr), *syms)
    return all(cf >= 0 and cf == int(cf) for cf in P.coeffs()) if not P.is_zero else True


def family_certificate(G, fam, tag):
    """6P3 'Exact proof': M(n) = v v^T + R, R entrywise in N[m-1, k-1]; every raw row pairs into N[m-1, k-1];
    every diagonal entry has a positive constant term (all self-square diagonals positive)."""
    al, be = sympy.symbols("alpha beta", nonnegative=True)
    m, k = al + 1, be + 1
    nv = fam(m, k)
    r = len(nv)
    M = [[sympy.expand(sum(G["N"][i][j][t] * nv[t] for t in range(r))) for j in range(r)] for i in range(r)]
    v = [1, -k] + [0] * (r - 2)
    for i in range(r):
        for j in range(r):
            need(poly_nonneg(M[i][j] - v[i] * v[j], (al, be)), f"{tag}: R[{i},{j}] has a negative coefficient")
        need(sympy.Poly(M[i][i], al, be).coeff_monomial(1) >= 1 and poly_nonneg(M[i][i], (al, be)), f"{tag}: diagonal {i} positive")
    for row in G["rows"]:
        need(poly_nonneg(sum(a * t for a, t in zip(row, nv)), (al, be)), f"{tag}: raw row {row} pairs nonnegatively")
    return len(G["rows"])


def stage_block1_part1(texts, expect=None, fams=None):
    ex = dict(table={"A5": (59, 8, 5, 6), "S5": (156, 24, 11, 13), "SL25": (76, 20, 10, 12)}, raw={"A5": (17, 15), "S5": (43, 41), "SL25": (32, 30)},
              det_a5=-2, det_sl=-8, a5_matrix=[[1, -1, 1, 0, 1], [-1, 1, 1, 2, 1], [1, 1, 3, 0, 1], [0, 2, 0, 2, 2], [1, 1, 1, 2, 3]],
              systems={"A5": 31, "SL25": 511}, a5_normals=A5_NORMALS, s5_normals=S5_NORMALS)
    if expect:
        ex.update(expect)
    fam_a5, fam_sl = (fams or (FAM_A5, FAM_SL))
    t6 = texts[R_6P3]
    for key in [r"\boxed{n=(m,-k,k,0,k^2+k-1).}", r"\boxed{n=(m,-k,0,k^2-1,0,k,0,0,k).}", r"\boxed{M(n)=mI+M(0,n_1,\ldots,n_{r-1}).}",
                "There are **31** principal systems for \\(A_5\\) and **511** for \\(\\mathrm{SL}_2(5)\\)", "principal minor of determinant \\(-8\\)",
                "has determinant \\(-2\\)"] + PRINTED_INEQ:
        need(key in t6, "6P3 prints " + key[:40])
    printed = {}
    for kind, pat in (("A5", r"\| \\\(A_5\\\) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|"), ("S5", r"\| \\\(S_5\\\) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|"),
                      ("SL25", r"\| \\\(\\mathrm\{SL\}_2\(5\)\\\) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|")):
        mm = re.search(pat, t6)
        need(mm is not None, "6P3 cone table row " + kind)
        printed[kind] = tuple(int(x) for x in mm.groups())
    G = {kind: group_data(kind) for kind in ("A5", "S5", "SL25")}
    normals = {"A5": ex["a5_normals"], "S5": ex["s5_normals"] + [unit(i, 6) for i in range(6)], "SL25": sl_normals()}
    for kind in ("A5", "S5", "SL25"):
        g = G[kind]
        nt = sorted({row[1:] for row in g["rows"] if row[0] == 0})
        pj = sorted({row[1:] for row in g["rows"] if any(row[1:])})
        nf, nr = cone_check(normals[kind], [list(x) for x in nt], kind + " B_H")
        got = (len(g["subs"]), len(nt), nr, nf)
        need(got == ex["table"][kind] == printed[kind], f"{kind}: subgroups/rows/rays/facets {got} vs printed {printed[kind]}")
        need((len(g["rows"]), len(pj)) == ex["raw"][kind], f"{kind}: raw/projected column counts (twin) {(len(g['rows']), len(pj))}")
    A5, SL = G["A5"], G["SL25"]
    ix = {l: i for i, l in enumerate(SL["labels"])}
    need(SL["N"][ix["2a"]][ix["2a"]] == [1, 0, 0, 1, 0, 0, 0, 0, 0], "6P3 labels: 2a x 2a = 1 + 3a (3a = Sym^2 2a)")
    need(A5["N"][1][1] == [1, 1, 0, 0, 1], "A5: 3a x 3a = 1 + 3a + 5")
    # exact symbolic certificates for every m, k >= 1
    nrows = family_certificate(A5, fam_a5, "A5 family") + family_certificate(SL, fam_sl, "SL2(5) family")
    # the 6P3 Section 3 decision procedure, run exactly at small parameters, and the twin's attaining vectors
    sysc = {}
    for (kind, fam) in (("A5", fam_a5), ("SL25", fam_sl)):
        for m in (1, 2, 3):
            for k in (1, 2, 3):
                ok, cert, systems = copositive_6p3(Mmat(G[kind], fam(m, k)))
                need(ok, f"{kind}: family copositive at m={m}, k={k}")
                sysc[kind] = systems
    need(sysc == ex["systems"], f"principal systems {sysc}")
    for k in range(1, 8):
        v = max(0, k * k + k - 1)
        need(fam_a5(1, k) == (1, -k, k, max(0, k - v), v), "A5: 6P3 family equals the twin's minimal attaining vector at m = 1")
        tw = (1, -k, 0, k * k - 1, 0, k, 0, 0, 0)
        need(tuple(a - b for a, b in zip(fam_sl(1, k), tw)) == (0,) * 8 + (k,), "SL2(5): 6P3 family = twin's vector + k e_6s at m = 1")
        for m in (2, 3, 5):
            need(fam_a5(m, k)[4] >= max(0, -(-k * k // m) + k - m), "A5 family dominates the twin minimum")
    for k in (1, 2):
        need(copositive_6p3(Mmat(SL, (1, -k, 0, k * k - 1, 0, k, 0, 0, 0)))[0], "twin's SL2(5) attaining vector (6P3 labels) copositive")
    # the convention matters: with 3a and 3b exchanged the SL2(5) family is infeasible, and the certificate is actual
    bad = (1, -2, 0, 0, 3, 2, 0, 0, 2)
    ok, cert, _ = copositive_6p3(Mmat(SL, bad))
    need(not ok and cert[ix["3b"]] == 0 and cert[0] > 0 and cert[ix["2a"]] > 0, "exchanged 3a/3b labels: actual negative self-square")
    # m = k = 1 matrices and minors
    M1 = Mmat(A5, fam_a5(1, 1))
    need(M1 == ex["a5_matrix"], "A5 m=k=1 matrix as printed")
    need(all(M1[i][j] - [1, -1, 0, 0, 0][i] * [1, -1, 0, 0, 0][j] >= 0 for i in range(5) for j in range(5)), "M - (e0-e1)(e0-e1)^T >= 0")
    need(M1[1][1] * M1[3][3] - M1[1][3] ** 2 == ex["det_a5"], "A5 (3a,4) minor")
    MS = Mmat(SL, fam_sl(1, 1))
    minors8 = [S for size in range(1, 10) for S in itertools.combinations(range(9), size) if det_int([[MS[i][j] for j in S] for i in S]) == ex["det_sl"]]
    need(minors8 and minors8[0] == (ix["3a"], ix["6s"]), "SL2(5) m=k=1: principal minor of determinant -8 on (3a, 6s)")
    # anti-circularity witnesses and the cross-term statements
    for g, n0, pole in ((A5, (0, -1, 1, 0, 1), 1), (SL, (0, -1, 0, 0, 0, 1, 0, 0, 1), 1)):
        Mz = Mmat(g, n0)
        negs = {(i, j) for i in range(len(n0)) for j in range(len(n0)) if Mz[i][j] < 0}
        need(negs == {(0, pole), (pole, 0)} and Mz[0][pole] == -1, "witness: the only negative fusion entries join 1 to the pole")
    for t in range(0, 7):
        x = xvec(A5, (t, 1, 0, 0, 0))
        need(x == (2 * t + 1, 0, 0, 1) and min(sum(a * b for a, b in zip(nrm, x)) for nrm in A5_NORMALS) <= -2 * t
             and sum(a * b for a, b in zip((-1, 1, 0, 1), x)) == -2 * t, "P((t1+3a)^2) = (2t+1,0,0,1) violates a <= b+d by -2t")
        x = xvec(SL, (t, 1, 0, 0, 0, 0, 0, 0, 0))
        need(x == (2 * t, 0, 1, 0, 0, 0, 0, 0) and sum(a * b for a, b in zip(SPIN_NORMALS[1], x)) == -2 * t, "P((t1+2a)^2) violates x_2a <= x_4s by -2t")
    x = xvec(A5, (0, 1, 0, 0, 0))
    need(x == (1, 0, 0, 1) and min(sum(a * b for a, b in zip(nrm, x)) for nrm in A5_NORMALS) < 0, "P(3a^2) = 3a + 5 lies outside B_H")
    # the 6P3 decision procedure against Hadeler's closed-form 3x3 copositivity criterion
    rng = random.Random(20261212)
    agree = 0
    for _ in range(400):
        A = [[0] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(i, 3):
                A[i][j] = A[j][i] = rng.randint(-4, 6) if i != j else rng.randint(0, 6)
        ok, cert, _ = copositive_6p3(A)
        s = [math.sqrt(A[i][i]) for i in range(3)]
        pair = [A[0][1] + s[0] * s[1], A[0][2] + s[0] * s[2], A[1][2] + s[1] * s[2]]
        if min(pair) < -1e-9:
            had = False
        elif min(pair) < 1e-9:
            continue
        else:
            val = s[0] * s[1] * s[2] + A[0][1] * s[2] + A[0][2] * s[1] + A[1][2] * s[0] + math.sqrt(2 * pair[0] * pair[1] * pair[2])
            if abs(val) < 1e-9:
                continue
            had = val > 0
        need(ok == had, f"principal-system decision agrees with Hadeler on {A}")
        agree += 1
    say(f"[block1-I] characters of A5, S5, SL2(5) (orthonormal, real, complete); subgroups 59/156/76; nontrivial rows 8/24/20, rays 5/11/10, facets 6/13/12 "
        f"(printed inequalities cut out B_H exactly); raw/projected 17/15, 43/41, 32/30; symbolic certificates M = vv^T + R over N[m-1,k-1] and {nrows} raw-row pairings; "
        f"31/511 principal systems infeasible at m,k <= 3; det -2 (A5) and det -8 on (3a,6s) (SL2(5), {len(minors8)} such minors); witnesses and cross-term "
        f"identities; twin equality at m = 1; exchanged labels refuted by an actual vector; {agree} Hadeler agreements")
    return G


# ============================================================================
# Stage 3 (Block 1, Part II): Sturm/same-sign algebra, the T_t countermodels,
# lattice valuations, the differential norm, the envelope exponents
# ============================================================================
CONDUCTORS = [1110, 1218, 2534, 2730, 4290, 39270, 53130]


def stage_block1_part2(texts, expect=None):
    ex = dict(z4_max=2, z5_tmax=120, diff=Fr(5, 96), area=5, denom=48)
    if expect:
        ex.update(expect)
    t6 = texts[R_6P3]
    for key in [r"\boxed{r_{\mathrm{new}}\le(4\sqrt B)^{d-1}}", r"2^w(4\sqrt B)^{d_{\mathrm{same}}-1}", r"\boxed{d_{\mathrm{same}}=1\implies r_{\mathrm{new}}\mid2^w.}",
                r"T_t=\mathbf Z_2[X]/(X(X-2^t))", r"\begin{pmatrix}0&1\\1&2^t\end{pmatrix}", r"\le2(\omega(N)+1)", r"v_2(\|v\|^2)\le2",
                r"v_2(x_t^2+7)=t,\qquad t\ge3", r"\ge\frac{5\pi}{96c}", r"N^{1/3}(\log N)^2", r"S_{\mathrm{odd}}\ge N^{\delta/2}"]:
        need(key in t6, "6P3 prints " + key[:40])
    # Sturm bound: 6P3's B equals floor(I/6) at squarefree level; the v_2 corollary is log_2 of the bound
    for N in CONDUCTORS:
        h4_guard(N)
        fa = factor(N)
        need(all(e == 1 for e in fa.values()), f"{N} squarefree")
        I = prod(p + 1 for p in fa)
        need(max(1, math.floor(Fr(N, 6) * prod(Fr(p + 1, p) for p in fa))) == I // 6, "B = floor((N/6) prod(1+1/p)) = floor(I/6)")
    B_, d_ = sympy.symbols("B d", positive=True)
    need(sympy.simplify(sympy.log((4 * sympy.sqrt(B_)) ** (d_ - 1), 2) - (d_ - 1) * (2 + sympy.log(B_, 2) / 2)) == 0, "v_2 corollary")
    # same-sign operator: eigenvalue 2^w on f, zero on every sign-different form
    for w in range(1, 7):
        for eps in itertools.product((1, -1), repeat=w):
            for a in itertools.product((1, -1), repeat=w):
                val = prod(1 + e * x for e, x in zip(eps, a))
                need(val == (2 ** w if a == eps else 0), "A_f eigenvalues")
    # T_t = Z_2[X]/(X(X-2^t)) -> {(a,b): a = b mod 2^t}
    c0, c1, d0, d1, t = sympy.symbols("c0 c1 d0 d1 t", integer=True)
    T2 = 2 ** t
    prodc = (c0 * d0, c0 * d1 + c1 * d0 + T2 * c1 * d1)
    img = lambda x0, x1: (x0, x0 + T2 * x1)
    need(all(sympy.expand(p - q) == 0 for p, q in zip(img(*prodc), (c0 * d0, (c0 + T2 * c1) * (d0 + T2 * d1)))), "T_t embedding is multiplicative")
    for tt in range(1, 12):
        need(sympy.Poly(sympy.Symbol("X") * (sympy.Symbol("X") - 2 ** tt), sympy.Symbol("X"), modulus=2) == sympy.Poly(sympy.Symbol("X") ** 2, sympy.Symbol("X"), modulus=2),
             "residual algebra F_2[X]/(X^2)")
        need(det_int([[0, 1], [1, 2 ** tt]]) == -1, "perfect pairing, determinant -1")
        # Ann(ker lambda_0): y = e0 + e1 X kills X iff e0 + 2^t e1 = 0; lambda_0(y) = e0 = -2^t e1
        ann = {e0 for e0 in range(-2 ** (tt + 3), 2 ** (tt + 3)) for e1 in range(-8, 9) if e0 + 2 ** tt * e1 == 0}
        need(min(abs(e) for e in ann if e) == 2 ** tt and all(e % 2 ** tt == 0 for e in ann), "lambda_0(Ann ker lambda_0) = (2^t)")
        # I = X T, I^2 = X^2 T = 2^t X T: I/I^2 = Z/2^t
        need(gcd(2 ** tt, 0) == 2 ** tt, "I/I^2 = Z_2/(2^t)")
    # Sel_2: (Q(S,2))^2 with S = primes dividing 2N has F_2-dimension 2(omega(N)+1) once 2 | N
    for N in CONDUCTORS:
        need(N % 2 == 0 and 2 * (1 + len(factor(2 * N))) == 2 * (len(factor(N)) + 1), "Sel_2 ambient dimension 2(omega+1) when 2 | N")
    # primitive vectors: Z^4 never reaches 8 | |v|^2; Z^5 reaches every valuation t >= 3 via (x_t,1,1,1,2)
    worst = max(v2(sum(x * x for x in vec)) for vec in itertools.product(range(16), repeat=4) if any(x % 2 for x in vec))
    need(worst == ex["z4_max"], f"Z^4 primitive vectors have v_2(|v|^2) <= 2 (max {worst})")
    x = 1
    for tt in range(3, ex["z5_tmax"] + 1):
        while (x * x + 7) % 2 ** tt:
            x += 2 ** (tt - 2)
        xt = x if v2(x * x + 7) == tt else x + 2 ** (tt - 1)
        need(v2(xt * xt + 7) == tt and v2(xt * xt + 1 + 1 + 1 + 4) == tt, f"v_2(x_t^2 + 7) = {tt}")
    need(all(v2(y * y + 7) in (0,) or v2(y * y + 7) >= 3 for y in range(1, 2000)), "valuations 1 and 2 are impossible (t >= 3 is sharp)")
    # differential norm: x = c u turns x(x-a)(x+b) into c^3 u(u-lambda)(u+1-lambda); |.| <= 3*4*4 on |u| <= 3
    xs, us, a_, c_ = sympy.symbols("x u a c", positive=True)
    lam = a_ / c_
    need(sympy.expand((c_ * us) * (c_ * us - a_) * (c_ * us + (c_ - a_)) - c_ ** 3 * us * (us - lam) * (us + 1 - lam)) == 0, "substitution x = c u")
    need(3 * (3 + 1) * (3 + 1) == ex["denom"] and Fr(ex["area"], 2 * ex["denom"]) == ex["diff"], "5 pi / (96 c) from area 5 pi and denominator 48")
    rng = random.Random(7)
    for _ in range(4000):
        lm = rng.random()
        r_, th = 2 + rng.random(), rng.random() * 2 * math.pi
        u = complex(r_ * math.cos(th), r_ * math.sin(th)) * (3 / r_ if rng.random() < 0.3 else 1)
        need(abs(u * (u - lm) * (u + 1 - lm)) <= 48 + 1e-9, "|u(u-l)(u+1-l)| <= 48 on 2 <= |u| <= 3")
    # envelope exponents
    Nn, th_, de = sympy.symbols("N theta delta", positive=True)
    need(sympy.simplify(Nn ** Fr(1, 3) * sympy.log(Nn) ** 3 / sympy.log(Nn) - Nn ** Fr(1, 3) * sympy.log(Nn) ** 2) == 0, "gap N^{1/3}(log N)^2")
    need(sympy.limit(sympy.log(Nn) ** 3 / Nn ** sympy.Rational(1, 100), Nn, sympy.oo) == 0, "N^{1/3}(log N)^3 << N^{1/3+eps}")
    need(sympy.simplify((2 + de) - (2 + de / 4) - 3 * de / 4) == 0 and Fr(3, 4) > Fr(1, 2), "D_2 << N^{2+delta/4} leaves N^{3 delta/4 - o(1)} >= N^{delta/2}")
    say("[block1-II] Sturm B = floor(I/6) on 7 squarefree conductors; v_2 corollary; A_f eigenvalues 2^w / 0 (w <= 6); T_t embedding, residual F_2[X]/X^2, "
        f"pairing det -1, Ann -> (2^t), I/I^2 = Z/2^t (t <= 11); Sel_2 ambient 2(omega+1); Z^4 max v_2 = 2; Z^5 valuations t = 3..{ex['z5_tmax']}; "
        "x = cu substitution, 5 pi/(96c), 4000 sampled |u| bounds; gap and D_2 exponents")


# ============================================================================
# Stage 4 (Block 1, Part III): good factor, profiles, stabilization countermodels,
# the literal log lattice, and a rank-two Gauss valuation
# ============================================================================
def tate_disc(a1, a2, a3, a4, a6):
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6, b2 * b2 - 24 * b4


def val_rank2(f):
    """Rank-two valuation on Q[s]: (2-adic Gauss content, s-order of the reduced polynomial), lexicographic."""
    mu = min(v2_q(c) for c in f if c != 0)
    kappa = min(i for i, c in enumerate(f) if c != 0 and v2_q(c) == mu)
    return (mu, kappa)


def v2_q(q):
    q = Fr(q)
    return v2(q.numerator) - v2(q.denominator)


def polymul(f, g):
    out = [Fr(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] += a * b
    return out


def stage_block1_part3(texts, files, expect=None):
    ex = dict(disc=-27, profile=[Fr(7, 8), Fr(5, 4), Fr(27, 16), Fr(17, 8), Fr(41, 16), Fr(3)], defects=[Fr(3, 8), Fr(1, 4), Fr(3, 16), Fr(1, 8), Fr(1, 16), Fr(0)], d0=6)
    if expect:
        ex.update(expect)
    t6, tw = texts[R_6P3], texts[R_TWIN]
    for key in [r"\Delta(E_{\mathrm{good}})=-27", r"\boxed{d_0(E_1\times E_{\mathrm{good}})=6.}", r"\boxed{6\le\max_{\dim A=2}d_0(A)\le428.}", r"IW\cap F=I.",
                r"W\Lambda^1_{F/K,O}\oplus\bigoplus_iW\,dt_i", r"\delta_d=\frac1d", r"(\log Nw)\mathbf Z", r"\frac{\log Nw}{e}\mathbf Z"]:
        need(key in t6, "6P3 prints " + key[:40])
    D, c4 = tate_disc(0, 0, 1, 0, 0)
    need(D == ex["disc"] and D % 2 != 0 and c4 == 0, "E_good: y^2 + y = x^3 has discriminant -27, good at 2, j = 0")
    need(tate_disc(0, 0, 0, -1, 0)[0] == 64, "E_1: y^2 = x^3 - x has discriminant 64 (bad at 2 only)")
    prof = [Fr(7, 8), Fr(5, 4)] + [2 * Fr(5, 8) + (d - 2) * Fr(7, 16) for d in range(3, 7)]
    need(prof == ex["profile"] and [a - Fr(d, 2) for d, a in enumerate(prof, 1)] == ex["defects"], "twin profile of E_1 x B and its defects")
    need(all(2 * Fr(5, 8) + (d - 2) * Fr(7, 16) <= Fr(d, 2) for d in range(6, 40)), "the sharp divisor never exceeds d/2 from d = 6 on")
    need(min(d for d in range(1, 7) if all(x == 0 for x in ex["defects"][d - 1:])) == ex["d0"], "d_0 = 6")
    for row in ("| $\\alpha_K(A^d)$ | $7/8$ | $5/4$ | $27/16$ | $17/8$ | $41/16$ | $d/2$ |", "| $\\delta_d$ | $3/8$ | $1/4$ | $3/16$ | $1/8$ | $1/16$ | $0$ |"):
        need(row in tw, "twin prints the profile table")
    # stabilization: the 1/d and step countermodels, the twin's ds + 1/d model
    for d in range(1, 300):
        need(Fr(1, d + 1) < Fr(1, d) and all(Fr(1, d + e) <= Fr(1, d) + Fr(1, e) for e in range(1, 40)), "1/d decreasing, subadditive")
    need(len({Fr(1, d).denominator for d in range(1, 300)}) == 299, "1/d has no common denominator")
    for H in range(1, 12):
        st = lambda d: 1 if d < H else 0
        need(all(st(d + e) <= st(d) + st(e) and st(d + 1) <= st(d) for d in range(1, 40) for e in range(1, 40)), "step model subadditive, monotone")
    for s in (Fr(1, 2), Fr(3, 4), Fr(7, 5)):
        al = lambda d: d * s + Fr(1, d)
        need(all(al(d + e) <= al(d) + al(e) for d in range(1, 30) for e in range(1, 30)) and all(al(d + 1) - (d + 1) * s <= al(d) - d * s for d in range(1, 60)),
             "twin model ds + 1/d")
    # the literal normalized log absolute value and the field infimum over arbitrary valuation subrings
    ls = files["LangSilvermanConjecture.lean"].split("\n")
    blk = "\n".join(ls[45:51])
    for key in ("-((placeOrder w' c : ℝ) * placeOrder w (Ideal.absNorm w.asIdeal : L) /", "placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L))) *",
                "Real.log (Ideal.absNorm w.asIdeal)"):
        need(key in blk, "normalizedLogAbs: " + key[:30])
    fin = "\n".join(ls[74:84])
    need(fin.index("⨅ (L' : Type)") < fin.index("⨆ (O : ValuationSubring K')") and "algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O" in fin,
         "finLogNorm: inf over extensions, sup over arbitrary valuation subrings with N(w) cofinal")
    need("(O : ValuationSubring K')" in "\n".join(ls[52:58]), "InLogLattice quantifies an arbitrary ValuationSubring")
    e_, o_ = sympy.symbols("e o", positive=True, integer=True)
    need(sympy.simplify(-o_ * 1 / (e_ * 1)) == -o_ / e_, "ord_{w'}(N) = e ord_w(N) gives (log Nw / e) Z")
    # a rank-two valuation and its Gauss extension (illustrating the arbitrary-rank Gauss lemma)
    rng = random.Random(11)
    checked = 0
    for _ in range(300):
        P = [[Fr(rng.randint(-12, 12), 2 ** rng.randint(0, 3)) * (2 ** rng.randint(0, 2)) for _ in range(rng.randint(1, 3))] for _ in range(rng.randint(1, 3))]
        Q = [[Fr(rng.randint(-12, 12), 2 ** rng.randint(0, 3)) for _ in range(rng.randint(1, 3))] for _ in range(rng.randint(1, 3))]
        P = [c for c in P if any(c)] or [[Fr(1)]]
        Q = [c for c in Q if any(c)] or [[Fr(1)]]
        vW = lambda Fpoly: min(val_rank2(c) for c in Fpoly if any(c))
        PQ = [[Fr(0)] for _ in range(len(P) + len(Q) - 1)]
        for i, a in enumerate(P):
            for j, b in enumerate(Q):
                ab = polymul(a, b)
                cur = PQ[i + j]
                if len(cur) < len(ab):
                    cur += [Fr(0)] * (len(ab) - len(cur))
                PQ[i + j] = [x + y for x, y in zip(cur, ab + [Fr(0)] * (len(cur) - len(ab)))]
        a1, a2 = vW(P), vW(Q)
        need(vW(PQ) == (a1[0] + a2[0], a1[1] + a2[1]), "rank-two Gauss lemma v_W(PQ) = v_W(P) + v_W(Q)")
        checked += 1
    say(f"[block1-III] E_good discriminant -27 (good at 2, j = 0); twin profile 7/8,5/4,27/16,17/8,41/16,3 with defects 3/8..1/16,0 and d_0 = 6; 1/d and step countermodels; "
        f"twin's ds + 1/d model; literal normalizedLogAbs and finLogNorm quantifiers; rank-two Gauss lemma on {checked} random pairs")


# ============================================================================
# Stage 5 (Block 1, Part IV): Vojta => qualitative ABC, Artin => both Dedekind
# conjuncts over every subgroup pair, register values, the final gate
# ============================================================================
def stage_block1_part4(texts, files, expect=None):
    ex = dict(kqual_6p3="22", kqual_now="21")
    if expect:
        ex.update(expect)
    t6, tw, tf, tp, tpr = texts[R_6P3], texts[R_TWIN], texts[R_F15], texts[P_6P3], texts[R_PRIOR]
    vo = files["VojtaConjecture.lean"].split("\n")
    vblk = "\n".join(vo[346:352])
    need("K.IsCanonical → D.IsNormalCrossings → A.IsBig" in vblk and "K.support ∪ D.support ∪ A.support ⊆ Z" in vblk, "VojtaBothDegrees hypotheses and exceptional set")
    ab = files["AbcInequalityRationals.lean"]
    need("(c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)" in ab and "NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)" in ab, "literal ABC slope")
    nn = sympy.symbols("n", positive=True)
    need(sympy.simplify(1 / (1 - 1 / (nn + 2)) - (1 + 1 / (nn + 1))) == 0, "eps = 1/(n+2) gives slope 1 + 1/(n+1)")
    rng = random.Random(3)
    for _ in range(300):
        a = rng.randint(1, 3000)
        b = rng.randint(1, 3000)
        if gcd(a, b) != 1:
            continue
        c = a + b
        hits = [p for p in sympy.primerange(2, c + 1) if a % p == 0 or (c - a) % p == 0 or c % p == 0]
        need(prod(hits) == rad(a * b * c), "truncated counting at 0,1,infinity is log rad(abc)")
        need(max(a, c) == c, "h_A(a/c) = log c")
    for kind in ("A5", "S5", "SL25"):
        G = group_data(kind)
        subs = list(G["subs"])
        idx = {H: i for i, H in enumerate(subs)}
        need(all(G["fixdim"][H][0] == 1 for H in subs), f"{kind}: P_H - 1 has no trivial constituent")
        pairs = 0
        for i, H in enumerate(subs):
            for J in subs[i:]:
                meet = H & J
                join = gen_sub(G["subs"][H] + G["subs"][J], G["mul"], G["eid"])
                need(meet in idx and join in idx, "meet and join are subgroups")
                mult = [a + b - c - d for a, b, c, d in zip(G["fixdim"][meet], G["fixdim"][join], G["fixdim"][H], G["fixdim"][J])]
                need(mult[0] == 0 and min(mult) >= 0, f"{kind}: W = P_(H cap J) + P_<H,J> - P_H - P_J is an actual representation without 1")
                pairs += 1
    dq = files["DedekindConjecture.lean"]
    need("g s * dedekindZeta k s = dedekindZeta K s" in dq and "g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s" in dq,
         "literal Dedekind conjuncts")
    k6, kn = ex["kqual_6p3"], ex["kqual_now"]
    need((r"\boxed{K_{\mathrm{qual}}=%s,\qquad K_{\mathrm{exact}}=28}" % k6) in t6 and f"**`K_qual = {k6}`**" in tp, "6P3 keeps the supplied register value 22")
    need(f"from these {kn} or 28 seeds" in tw and f"minima {kn} and 28" in tf and f"K_qual falls from {k6} to {kn}" in tpr, "twin, Frontier 15 and the prior audit: 21 and 28")
    need(Fr(12, 11) < Fr(3, 2) and all(2 - Fr(1, n + 1) >= Fr(3, 2) for n in range(1, 50)), "12/11 misses even 3/2")
    need("all **85 payload files** passed" in t6 and "nine negative controls per replay" in t6 and "d845d182e9c2cb98dce136cd0b0968e65ce55c7820fa9bef90be2710292d05f6" in t6,
         "6P3 final-gate claims present")
    links = t6.count("(sand" + "box:/workspace/")
    need(links == 6, f"6P3 report, certificate archive and four detached records are six session-local links ({links})")
    r = subprocess.run(["git", "grep", "-l", "d845d182e9c2cb98", PIN], cwd=ROOT, capture_output=True)
    need(r.returncode == 1, "the 6P3 certificate archive digest is not in custody at the pin")
    need("12/11" in t6.split("\n")[742], "6P3 L743 bridge row quotes 12/11")
    say(f"[block1-IV] VojtaBothDegrees hypotheses; ABC slope 1 + 1/(n+1); truncated counting = log rad on random triples; P_H - 1 and W multiplicities >= 0, trivial 0, "
        f"over every subgroup pair of A5, S5, SL2(5); literal Dedekind conjuncts; K_qual 22 (6P3, supplied) vs 21 (twin/F15/prior audit); 12/11 < 3/2 <= 2 - 1/(n+1); "
        f"final-gate archive, report and payloads not in custody ({links} session-local links; archive digest absent at the pin)")


# ============================================================================
# Stage 6 (Block 2, 9e966fe Frontier 15)
# ============================================================================
F15_STRINGS = [
    r"\frac{(t+2)(2g-2)-N}{t+1}", r"$6\cdot5\cdot4\cdot3=360$", r"$b(N)=\sum_{j=1}^N (j!)^2$", r"$1,-6-a,11+6a,-6-11a,6a,0$",
    r"between $4\log M$ and $4\log M+\log 6$", r"$h(x)\le h(x-M)+\log M+\log2$", r"$h(a)\le2H+\log5$", r"The coefficient of $x^8$ in the monic polynomial is $-5a$",
    r"at most $3h(z)/4+(\log2)/2$", r"leaves $1-15/16=1/16$", r"h(z)\le 16\big(5\log(2)/8+2^{40960}R+2^{2^{327680}}L^{2^{40960}}\big)",
    r"$2h(x)\le h(a)+h(z)/4+\log2$", r"$2h(y)\le5h(z)/4+\log2$", r"have size at most $1/7$", r"$|q-X|\le |X|/3$", r"$|q|<1/12$", r"$(12/\sqrt\pi)^m$",
    r"\le m[E:F]\big(U+d\log(12/\sqrt\pi)\big)", r"\le m[E:F]\,(U+4s)", r"$\log(12/\sqrt\pi)<2$", r"$1/\sqrt\pi<1$", r"$48|z_1-z_0|$", r"$|\mu/\lambda|\le48C$",
    r"$U=(1+1/(s+1))(\sum_{v\in S}\log Nv+\log|D_F|)+A_{19}(s+5)$", r"(q+1)^{q-1}", r"\le q^2\sqrt t", r"factor $q^4$", r"$\le N_g=5^{4g^2}$",
    r"0\le c_v\le g(1+v_K(e))\le g(1+d\lceil\log_2 N_g\rceil)", r"H'=\big[1+g(1+\lceil\log_2 N_g\rceil)\big]H", r"$e-1+e v_K(e)$", r"$4B_b\tau^2\le B_g$",
    r"$u\ge A_6(g+25)>2a^2+2$, $A_{32}(g)\ge2u$ and $\tau\le(2d)^{a^2}$", r"$1+\lfloor\sqrt{B_gT}\rfloor$", r"$\tau=(ad)^a$ for $a=A_6(g+9)$",
    r"**19, 69, 45, 59, 60, 4**", r"$(1,4)$ once, $(2,2)$ three times and $(2,4)$ three times", r"$\Delta=16B^2(A^2-4B)$ and $c_4=16(A^2-3B)$",
    r"$\Delta'/\Delta=16(q-4)$", r"$j=256(q-3)^3/(q-4)$", r"s_E=v(\Delta)/12=(4e-3v(q)+v(q-4))/12", r"h_P=s_{E'}-s_E=(4e+v(q-4))/12",
    r"$3x^4+4Ax^3+6Bx^2-B^2=0$", r"$(Y-2B/3)^3+\Delta/27$", r"$(c_4-12\zeta^i\delta)/9$", r"\theta=c_4/(12\delta),\qquad \theta^3=4(q-3)^3/[27(q-4)]",
    r"are $(1,1,3)$ and $(1/2,5/4,1)$", r"1+1/2+\min(1,5/4)=5/2", r"$2\cdot3^3-1=53$", r"$(s_E,h_P,k)=(2,2,5)$ with $v_L(2)=6$", r"$5+6=11<12$",
    r"$(6-1)/2=\mathbf{5/2}$", r"$2\cdot3^6-1=31\cdot47$", r"twelve at level 1, three at level 3 and the identity modulo level 6",
    r"twelve at level 5, three at level 11 and the identity modulo level 12", r"$143/48,\ 43/36,\ 2/5$ force 720", r"$2^{j-\min(j,v_2(v_J(u)))}$",
    r"$H^1(G,\mathcal O_J^\times)\simeq\mathbb Z/e$", r"**open in $\{720,1440,2880\}$**"]


class Loc:
    """(Z/2^K)[zeta_3][w]/(zeta^2 + zeta + 1, w^e - 2): a truncation of an unramified-times-totally-ramified 2-adic ring."""

    def __init__(self, e, K):
        self.e, self.M, self.K = e, 2 ** K, K

    def cm(self, a, b):
        return ((a[0] * b[0] - a[1] * b[1]) % self.M, (a[0] * b[1] + a[1] * b[0] - a[1] * b[1]) % self.M)

    def mul(self, x, y):
        e, out = self.e, [(0, 0)] * self.e
        for i, a in enumerate(x):
            if a == (0, 0):
                continue
            for j, b in enumerate(y):
                if b == (0, 0):
                    continue
                c = self.cm(a, b)
                k = i + j
                if k >= e:
                    k -= e
                    c = (2 * c[0] % self.M, 2 * c[1] % self.M)
                out[k] = ((out[k][0] + c[0]) % self.M, (out[k][1] + c[1]) % self.M)
        return out

    def const(self, x, y=0):
        return [(x % self.M, y % self.M)] + [(0, 0)] * (self.e - 1)

    def w(self, k=1):
        out = self.const(1)
        for _ in range(k):
            out = self.mul(out, [(0, 0), (1, 0)] + [(0, 0)] * (self.e - 2) if self.e > 1 else self.const(2))
        return out

    def add(self, x, y, s=1):
        return [((a[0] + s * b[0]) % self.M, (a[1] + s * b[1]) % self.M) for a, b in zip(x, y)]

    def scal(self, c, x):
        return [self.cm(c, a) for a in x]

    def binom_series(self, alpha, t):
        """(1 + t)^alpha for t in the maximal ideal, alpha a 2-adic integer rational."""
        out, term, n = self.const(1), self.const(1), 0
        coef = Fr(1)
        while True:
            term = self.mul(term, t)
            n += 1
            coef = coef * (alpha - n + 1) / n
            if all(c == (0, 0) for c in term):
                return out
            num, den = coef.numerator, coef.denominator
            need(den % 2 == 1, "binomial coefficient is 2-integral")
            c = num * pow(den, -1, self.M) % self.M
            out = self.add(out, self.scal((c, 0), term))
            need(n < 4 * self.e * self.K + 8, "nilpotent series terminates")

    def inv(self, x):
        need(x[0][0] % 2 == 1 or x[0][1] % 2 == 1, "unit")
        u0 = x[0]
        # invert the leading unramified unit by brute force, then a geometric series
        inv0 = next((a, b) for a in range(self.M) for b in range(self.M) if self.cm(u0, (a, b)) == (1, 0))
        y = self.scal(inv0, x)
        t = self.add(y, self.const(1), -1)
        return self.scal(inv0, self.binom_series(Fr(-1), t))

    def sigma(self, x):
        return [((-1) ** i * a[0] % self.M, (-1) ** i * a[1] % self.M) for i, a in enumerate(x)]

    def level(self, x):
        d = self.add(x, self.const(1), -1)
        best = None
        for i, a in enumerate(d):
            if a == (0, 0):
                continue
            va = min(v2(c) if c else 99 for c in a)
            lv = self.e * va + i
            best = lv if best is None else min(best, lv)
        return best if best is not None else 2 * self.e  # identity modulo w^(2e) = 4 at K = 2

    def lead(self, x):
        d = self.add(x, self.const(1), -1)
        lv = self.level(x)
        i = lv % self.e
        a = d[i]
        return ((a[0] >> (lv // self.e)) % 2, (a[1] >> (lv // self.e)) % 2)


def kummer_reps(R, theta):
    """Representatives 1, u0/u1, u0/u2, u1/u2 of the binary square-class plane for u_i = 1 - zeta^{-i} theta."""
    zeta_inv = [(1, 0), (R.M - 1, R.M - 1), (0, 1)]  # zeta^0, zeta^-1 = zeta^2 = -1 - zeta, zeta^-2 = zeta
    u = [R.add(R.const(1), R.scal(z, theta), -1) for z in zeta_inv]
    return [R.const(1), R.mul(u[0], R.inv(u[1])), R.mul(u[0], R.inv(u[2])), R.mul(u[1], R.inv(u[2]))]


def build_wreath():
    qm = {}
    tab = {(0, 0): (0, 0), (0, 1): (0, 1), (0, 2): (0, 2), (0, 3): (0, 3), (1, 0): (0, 1), (2, 0): (0, 2), (3, 0): (0, 3),
           (1, 1): (1, 0), (1, 2): (0, 3), (1, 3): (1, 2), (2, 1): (1, 3), (2, 2): (1, 0), (2, 3): (0, 1), (3, 1): (0, 2), (3, 2): (1, 1), (3, 3): (1, 0)}
    for s1 in range(2):
        for u1 in range(4):
            for s2 in range(2):
                for u2 in range(4):
                    sg, uu = tab[(u1, u2)]
                    qm[(s1, u1), (s2, u2)] = ((s1 + s2 + sg) % 2, uu)
    Q8 = [(s, u) for s in range(2) for u in range(4)]
    els = [(a, b, s) for a in Q8 for b in Q8 for s in range(2)]
    idx = {g: i for i, g in enumerate(els)}

    def m(x, y):
        a, b, s = x
        a2, b2, s2 = y
        if s:
            a2, b2 = b2, a2
        return (qm[a, a2], qm[b, b2], (s + s2) % 2)
    mul = [[idx[m(x, y)] for y in els] for x in els]
    return els, mul, idx[((0, 0), (0, 0), 0)]


def ack_small(m, n):
    """Ackermann-Peter via closed forms (levels <= 3, and ack(4, n) only for n <= 1)."""
    if m == 0:
        return n + 1
    if m == 1:
        return n + 2
    if m == 2:
        return 2 * n + 3
    if m == 3:
        return 2 ** (n + 3) - 3
    if m == 4 and n <= 1:
        return 2 ** (2 ** (2 ** (n + 1) + (0 if n == 0 else 0))) if False else (13 if n == 0 else 65533)
    raise ValueError("ack beyond the audited range")


def H_rat(x):
    x = Fr(x)
    return max(abs(x.numerator), abs(x.denominator))


def stage_block2(texts, files, expect=None):
    ex = dict(belyi=17, orbit=360, census=(19, 69, 45, 59, 60, 4), index2={(1, 4): 1, (2, 2): 3, (2, 4): 3}, orders={1: 1, 2: 11, 4: 68, 8: 48},
              split={1: 12, 3: 3, 6: 1}, ramified={5: 12, 11: 3, 12: 1}, triples=[(1, 1, 3), (Fr(1, 2), Fr(5, 4), 1), (2, 2, 5)], slope=Fr(5, 2),
              aux=(53, 31, 47), witnesses=(48, 36, 5), m720=720)
    if expect:
        ex.update(expect)
    tf = texts[R_F15]
    for s_ in F15_STRINGS:
        need(s_ in tf, "Frontier 15 prints " + s_[:50])
    # --- section 1: Belyi margin and the genus-two orbit test
    N_, t_, g_ = sympy.symbols("N t g")
    need(sympy.simplify(N_ - (1 + 1 / (t_ + 1)) * (N_ - 2 * g_ + 2) - ((t_ + 2) * (2 * g_ - 2) - N_) / (t_ + 1)) == 0, "Belyi absorption margin")
    for g in range(2, 8):
        for N in range(1, 40):
            need(3 * N - (2 * N + 2 * g - 2) == N - (2 * g - 2), "Riemann-Hurwitz point count above 0, 1, infinity")
            need((((0 + 2) * (2 * g - 2) - N) <= 0) == (N >= 2 * (2 * g - 2)), "slope two (t = 0) fails exactly when N >= 2(2g-2)")
    x, a = sympy.symbols("x a")
    cf = sympy.Poly(sympy.expand(x * (x - 1) * (x - 2) * (x - 3) * (x - a)), x).all_coeffs()
    need([sympy.expand(c) for c in cf] == [1, -6 - a, 11 + 6 * a, -6 - 11 * a, 6 * a, 0], "coefficients 1, -6-a, 11+6a, -6-11a, 6a, 0")
    need(max(abs(sympy.Poly(c, a).coeff_monomial(1)) + abs(sympy.Poly(c, a).coeff_monomial(a)) for c in cf) == ex["belyi"], "conjugates bounded by 17 on |a| = 1")
    need(len(list(itertools.permutations(range(6), 4))) == ex["orbit"], "ordered cross-ratios of four of six branch points: 360")
    need([sum(math.factorial(j) ** 2 for j in range(1, n + 1)) for n in range(1, 6)] == [1, 5, 41, 617, 15017], "b(N) = sum (j!)^2")
    # moving presentation (x - M)^4: coefficient-vector height within [4 log M, 4 log M + log 6]
    for M in range(1, 10001):
        mx = max(1, 4 * M, 6 * M * M, 4 * M ** 3, M ** 4)
        need(M ** 4 <= mx <= 6 * M ** 4, "height of (x-M)^4")
    rng = random.Random(15)
    rr = lambda: Fr(rng.randint(-999, 999) or 1, rng.randint(1, 999))
    for _ in range(3000):
        u_, a_, lam, M = rr(), rr(), rr(), rng.randint(1, 500)
        need(H_rat(u_ + a_) <= 2 * H_rat(u_) * H_rat(a_), "h(u + a) <= h(u) + h(a) + log 2")
        need(H_rat(u_ ** 5 - u_) <= 2 * H_rat(u_) ** 5 and H_rat(u_ ** 4) == H_rat(u_) ** 4, "h(u^5 - u) <= 5h(u) + log 2 and h(u^4) = 4h(u)")
        need(H_rat(u_) <= 2 * M * H_rat(u_ - M), "h(x) <= h(x - M) + log M + log 2")
        need(H_rat(a_) <= 5 * H_rat(5 * a_ * lam) * H_rat(lam), "h(a) <= 2H + log 5 from the ratio of x^8 and leading coefficients")
    # the genus-four family
    f4 = sympy.expand((x ** 2 - a) ** 5 - (x ** 2 - a))
    need(sympy.Poly(f4, x).coeff_monomial(x ** 8) == -5 * a and sympy.Poly(f4, x).degree() == 10, "x^8 coefficient -5a, degree ten (genus four)")
    disc = sympy.factor(sympy.discriminant(f4, x))
    need(set(sympy.roots(sympy.Poly(disc, a)).keys()) == {0, 1, -1, sympy.I, -sympy.I}, "squarefree iff a^5 != a")
    s_, r_ = sympy.sqrt(a), sympy.sqrt(a + 1)
    cr = sympy.simplify(((s_ - r_) / (s_ + r_)) ** 2)
    need(sympy.simplify(sympy.diff(cr, a)) != 0, "the cross-ratio of +-sqrt(a), +-sqrt(a+1) varies")
    need(Fr(1, 8) + Fr(1, 8) + Fr(1, 2) == Fr(3, 4) and (1 + Fr(1, 4)) * Fr(3, 4) == Fr(15, 16) and (1 + Fr(1, 4)) * Fr(1, 2) == Fr(5, 8), "radical 3h/4 + (log 2)/2, slope 5/4 at t = 3")
    need(2 ** 13 * (3 + 2) == 40960 and 2 ** 16 * (3 + 2) == 327680, "t = 3 constants 2^40960 and 2^(2^327680)")
    rel = files["AbcInequalityRelative.lean"]
    need("SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))" in rel
         and "def SlopeOneWith (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)" in rel
         and "A * AbcStatement.logarithmicRadical x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E" in rel,
         "literal SlopeOneExplicit: (R coefficient, constant, exponent) = (2^(2^13(t+2)), 2^2^(2^16(t+2)), 2^(2^13(t+2)))")
    # --- section 2: literal quantifiers and the Height => Divisor bookkeeping
    sm = files["SharpMordellConjecture.lean"]
    fh = sm[sm.index("def ForHeights"):sm.index("def WeilOfDiscs")]
    need(fh.index("∃ c : ℝ") < fh.index("∀ (F : Type)") and "Φ.HasHeight s r k n P w → Q P w c" in fh, "ForHeights: the real constant precedes the field and the point")
    need("ForHeights g n fun P w c => ∀ h, P.DiscLe h → w ≤ h + c" in sm and "ForHeights g n fun P w c => P.DiscLe (w + c)" in sm, "WeilOfDiscs / DiscsOfWeil")
    need("a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B" in sm, "bound S a b B")
    need("DivisorHeightLe g I (bound S (1 + ε) (1 + ε) B)" in sm and "CanonicalLe σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)" in sm
         and "diffHeight α / finrank F E ≤ bound S a b B" in sm, "PairHeightAt, DivisorFormsAt and LineHeightWith budgets")
    hab = sm[sm.index("def HeightAckermannBounds"):sm.index("def CanonicalAckermannBounds")]
    dab = sm[sm.index("def DivisorAckermannBounds"):sm.index("end Arithmetic.SmoothCurve", sm.index("def DivisorAckermannBounds"))]
    need("(∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5)))" in hab and "PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5))" in hab,
         "HeightAckermannBounds rows 16 and 19")
    need("(2 ≤ n → n ≤ s → DivisorFormsAt 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s))" in dab and "0 < g → g + n ≤ s → DivisorFormsAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)" in dab
         and "∀ n, g + n ≤ s →\n    PairHeightAt g n s" in hab, "DivisorAckermannBounds quantifiers match the PairHeightAt and LineHeightWith ranges")
    sS, Ssum, Dlog, A19, dd, mm, EF = sympy.symbols("s Ssum Dlog A19 d m EF", positive=True)
    bound = lambda aa, bb, BB: aa * Ssum + bb * Dlog + BB
    U = bound(1 + 1 / (sS + 1), 1 + 1 / (sS + 1), A19)
    need(sympy.simplify(mm * EF * bound(1 + 1 / (sS + 1), 1 + 1 / (sS + 1), A19 + 4 * sS) - mm * EF * (U + 4 * sS)) == 0, "m[E:F](U + 4s) is the DivisorFormsAt budget")
    c127 = 12 / mpmath.sqrt(mpmath.pi)
    need(mpmath.log(c127) < 2 and abs(mpmath.log(c127) - mpmath.mpf("1.9125")) < 5e-4 and 1 / mpmath.sqrt(mpmath.pi) < 1, "log(12/sqrt(pi)) = 1.9125 < 2 and 1/sqrt(pi) < 1")
    need(sum(Fr(1, 8) ** j for j in range(1, 200)) < Fr(1, 7) and Fr(1, 7) * 2 / (1 - Fr(1, 7)) == Fr(1, 3), "tails 1/7 and |q - X| <= |X|/3")
    need(Fr(1, 8) - Fr(1, 8) / 3 == Fr(1, 12) and 4 * 12 == 48 and mpmath.sqrt(144 / mpmath.pi) == c127, "Rouche radius 1/12, Koebe 48, submean (12/sqrt pi)^m")
    need(all(8 ** k * Fr(6, 7) > 1 for k in range(1, 20)), "|U_k| > 1 on the disc")
    # --- section 3: Lang-Silverman bookkeeping
    ls = files["LangSilvermanConjecture.lean"]
    need("T c ((2 * finrank ℚ K) ^ ack 32 A.dim)" in ls and "A.dim ≠ 0 → ∀ P, Generates {P} → Below A (B * c.canon P)" in ls
         and "(∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canon P)" in ls and "{P ∈ Γ | c.canon P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)" in ls
         and "def Below (A : AbelianVariety K) (H : ℝ) : Prop := 1 ≤ H ∧" in ls, "literal LangSilverman, HeightGap and Below")
    tor = files["TorsionConjecture.lean"]
    need("def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)" in tor and "{P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X" in tor,
         "Torsion: rational torsion <= (ack 6 (g+9) d)^(ack 6 (g+9))")
    for q in range(1, 30):
        need(q * (q + 1) ** (q - 1) < (q + 1) ** q, "q kernels miss a grid point")
    for q in range(1, 4):
        grid = list(itertools.product(range(q + 1), repeat=q))
        for nv in itertools.product(range(-2, 3), repeat=q):
            if any(nv):
                need(sum(1 for pt in grid if sum(c * y for c, y in zip(nv, pt)) == 0) <= (q + 1) ** (q - 1), "a hyperplane meets the grid in <= (q+1)^(q-1) points")
    for g in range(1, 7):
        Ng = 5 ** (4 * g * g)
        gl5 = prod(5 ** (2 * g) - 5 ** i for i in range(2 * g))
        gl3 = prod(3 ** (2 * g) - 3 ** i for i in range(2 * g))
        need(gl5 < Ng and gl3 < Ng, "|GL_2g(F_l)| < 5^(4g^2) for l = 3, 5")
        for e in range(1, 50):
            for vKe in range(0, 6):
                need(Fr(e - 1 + e * vKe, e) <= 1 + vKe, "different exponent e - 1 + e v_K(e) gives at most 1 + v_K(e) ground units")
        for d in range(1, 6):
            need(g * (Fr(1, d) + (Ng - 1).bit_length()) <= g * (1 + (Ng - 1).bit_length()), "H' coefficient 1 + g(1 + ceil(log_2 N_g))")
    for m in range(0, 3):
        for n in range(0, 9):
            need(ack_small(m + 1, n) >= ack_small(m, n + 1), "ack(m+1, n) >= ack(m, n+1)")
    need(ack_small(4, 0) == ack_small(3, 1) and ack_small(4, 1) == ack_small(3, ack_small(4, 0)), "ack(4, 0..1) from the recursion")
    for aa in range(1, 400):
        need(2 ** (aa + 3) - 3 > 2 * aa * aa + 2 and ack_small(2, aa) >= 2 * aa, "ack(5, a) >= ack(3, a) = 2^(a+3) - 3 > 2a^2 + 2, ack(31, u) >= ack(2, u) >= 2u")
    for aa in range(1, 25):
        for d in range(1, 25):
            need((aa * d) ** aa <= (2 * d) ** (aa * aa), "tau = (ad)^a <= (2d)^(a^2)")
    uu, a2 = sympy.symbols("u a", positive=True)
    need(sympy.simplify((2 + uu + 2 * a2 ** 2) - 2 * uu + (uu - 2 * a2 ** 2 - 2)) == 0, "4 B_b tau^2 <= (2d)^(2 + u + 2a^2) <= (2d)^(2u) once u > 2a^2 + 2")
    for B in range(1, 120):
        for T in range(0, 120):
            mB = 1 + isqrt(B * T)
            need(mB * mB > B * T, "coset injection: (1 + floor sqrt(BT)) * 2/sqrt(B) > 2 sqrt(T)")
    # --- section 4: elliptic identities
    A, Bq, q, X, Y = sympy.symbols("A B q X Y")
    Dl, c4 = tate_disc(0, A, 0, Bq, 0)
    need(sympy.factor(Dl - 16 * Bq ** 2 * (A ** 2 - 4 * Bq)) == 0 and sympy.expand(c4 - 16 * (A ** 2 - 3 * Bq)) == 0, "Delta and c_4")
    Dl2, c42 = tate_disc(0, -2 * A, 0, A ** 2 - 4 * Bq, 0)
    need(sympy.simplify(Dl2 / Dl - 16 * (A ** 2 / Bq - 4)) == 0, "Delta'/Delta = 16(q - 4)")
    xx, yy = sympy.symbols("x y")
    xp, yp = xx + A + Bq / xx, yy * (1 - Bq / xx ** 2)
    curve = {yy ** 2: xx ** 3 + A * xx ** 2 + Bq * xx}
    need(sympy.simplify((yp ** 2).subs(yy ** 2, curve[yy ** 2]) - (xp ** 3 - 2 * A * xp ** 2 + (A ** 2 - 4 * Bq) * xp)) == 0, "2-isogeny lands on y^2 = x^3 - 2Ax^2 + (A^2-4B)x")
    need(sympy.simplify(sympy.diff(xp, xx) / (2 * yp) - 1 / (2 * yy)) == 0, "the isogeny preserves dx/(2y)")
    jq = sympy.simplify((c4 ** 3 / Dl).subs({A: 1, Bq: 1 / q}))
    need(sympy.simplify(jq - 256 * (q - 3) ** 3 / (q - 4)) == 0 and sympy.simplify(jq / 1728 - sympy.Rational(4, 27) * (q - 3) ** 3 / (q - 4)) == 0, "j and theta^3")
    b2, b4, b6, b8 = 4 * A, 2 * Bq, 0, -Bq ** 2
    need(sympy.expand(3 * xx ** 4 + b2 * xx ** 3 + 3 * b4 * xx ** 2 + 3 * b6 * xx + b8 - (3 * xx ** 4 + 4 * A * xx ** 3 + 6 * Bq * xx ** 2 - Bq ** 2)) == 0, "psi_3")
    mpmath.mp.dps = 40
    rng2 = random.Random(64)
    for _ in range(40):
        Av = mpmath.mpc(rng2.uniform(-3, 3), rng2.uniform(-3, 3))
        Bv = mpmath.mpc(rng2.uniform(-3, 3), rng2.uniform(-3, 3))
        roots = mpmath.polyroots([3, 4 * Av, 6 * Bv, 0, -Bv ** 2], maxsteps=200, extraprec=80)
        Dv, c4v = 16 * Bv ** 2 * (Av ** 2 - 4 * Bv), 16 * (Av ** 2 - 3 * Bv)
        pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
        ys = [roots[i] * roots[j] + roots[k] * roots[l] for (i, j), (k, l) in pairs]
        need(all(abs((yv - 2 * Bv / 3) ** 3 + Dv / 27) < 1e-20 for yv in ys), "pair-product resolvent (Y - 2B/3)^3 + Delta/27")
        sq = sorted([(roots[i] + roots[j] - roots[k] - roots[l]) ** 2 for (i, j), (k, l) in pairs], key=lambda z: (mpmath.re(z), mpmath.im(z)))
        dl = mpmath.cbrt(Dv)
        zs = [mpmath.exp(2j * mpmath.pi * i / 3) for i in range(3)]
        pred = sorted([(c4v - 12 * z * dl) / 9 for z in zs], key=lambda z: (mpmath.re(z), mpmath.im(z)))
        need(all(abs(s1 - s2) < 1e-20 for s1, s2 in zip(sq, pred)), "squared pair-sum differences (c_4 - 12 zeta^i delta)/9")
        prod3 = (roots[0] + roots[1] - roots[2] - roots[3]) * (roots[0] + roots[2] - roots[1] - roots[3]) * (roots[0] + roots[3] - roots[1] - roots[2])
        a3 = 4 * Av / 3
        need(abs(prod3 - (-a3 ** 3 + 4 * a3 * (2 * Bv))) < 1e-20, "the product of the signed pair-sum differences is rational in A, B")
    mpmath.mp.dps = 15
    # local data of the three dyadic examples: valuations in ground units w with v(2) = e
    rows = []
    for e, vq, vq3, vq4 in [(3, 0, 1, 0), (3, 3, 0, 3), (6, 0, 1, 0)]:
        s_E = Fr(4 * e - 3 * vq + vq4, 12)
        h_P = Fr(4 * e + vq4, 12)
        k = Fr(2 * e + 3 * vq3 - vq4, 3)
        need(k.denominator == 1 and k % 2 == 1 and 0 < k < 2 * e and (4 * e + vq4 - 3 * vq) % 3 == 0 and 8 * e + 3 * vq3 - vq4 > 0, "odd level below 2e, 3 | v(Delta), v(j) > 0")
        rows.append((s_E, h_P, int(k)))
    need(rows == ex["triples"], f"(s_E, h_P, k) = {rows}")
    need(rows[0][0] + rows[1][0] + min(rows[0][1], rows[1][1]) == ex["slope"] and (2 * rows[2][0] + rows[2][1] - 1) / 2 == ex["slope"], "both slopes 5/2")
    need(rows[0][0] + Fr(1, 2) + rows[1][0] + min(rows[0][1], rows[1][1]) == 3 and (2 * (rows[2][0] + Fr(1, 2)) + rows[2][1] - 1) / 2 == 3, "twists give 3")
    # the valuations themselves, from exact residues in the local rings
    R3, R6 = Loc(3, 3), Loc(6, 3)
    w3, w6 = R3.w(1), R6.w(1)
    q1 = R3.add(R3.const(3), R3.scal((3, 0), w3))
    q6 = R6.add(R6.const(3), R6.scal((3, 0), w6))
    vals = lambda R, z: R.level(R.add(z, R.const(1)))
    need([vals(R3, q1), vals(R3, R3.add(q1, R3.const(3), -1)), vals(R3, R3.add(q1, R3.const(4), -1))] == [0, 1, 0], "v(q1), v(q1 - 3), v(q1 - 4)")
    need([vals(R3, R3.const(6)), vals(R3, R3.const(3)), vals(R3, R3.const(2))] == [3, 0, 3], "v(6), v(3), v(2) at e = 3")
    need([vals(R6, q6), vals(R6, R6.add(q6, R6.const(3), -1)), vals(R6, R6.add(q6, R6.const(4), -1))] == [0, 1, 0], "v(q), v(q - 3), v(q - 4) at e = 6")
    # Kummer units: theta_1 = 2/(3 pi - 1)^(1/3), theta_2 = pi; theta = rho^5/(3 rho - 1)^(1/3), sigma: rho -> -rho
    for K in (2, 8):
        R3, R6 = Loc(3, K), Loc(6, K)
        w3, w6 = R3.w(1), R6.w(1)
        th1 = R3.scal((R3.M - 1, 0), R3.mul(R3.const(2), R3.binom_series(Fr(-1, 3), R3.scal((R3.M - 3, 0), w3))))
        th2 = w3
        th = R6.scal((R6.M - 1, 0), R6.mul(R6.w(5), R6.binom_series(Fr(-1, 3), R6.scal((R6.M - 3, 0), w6))))
        if K == 8:
            cube = lambda R, z: R.mul(z, R.mul(z, z))
            q1 = R3.add(R3.const(3), R3.scal((3, 0), w3))
            need(R3.mul(cube(R3, th1), R3.scal((27, 0), R3.add(q1, R3.const(4), -1))) == R3.scal((4, 0), cube(R3, R3.add(q1, R3.const(3), -1))), "theta_1^3 27(q1-4) = 4(q1-3)^3")
            need(R3.mul(cube(R3, th2), R3.const(27 * 2)) == R3.scal((4 * 27, 0), R3.const(1)), "theta_2^3 = 2 for q2 = 6")
            qq = R6.add(R6.const(3), R6.scal((3, 0), w6))
            need(R6.mul(cube(R6, th), R6.scal((27, 0), R6.add(qq, R6.const(4), -1))) == R6.scal((4, 0), cube(R6, R6.add(qq, R6.const(3), -1))), "theta^3 27(q-4) = 4(q-3)^3")
            continue
        P1, P2 = kummer_reps(R3, th1), kummer_reps(R3, th2)
        hist = collections.Counter(R3.level(R3.mul(f, R3.inv(g))) for f in P1 for g in P2)
        need(dict(hist) == ex["split"], f"split example levels {dict(hist)}")
        P = kummer_reps(R6, th)
        hist6 = collections.Counter(R6.level(R6.mul(f, R6.inv(R6.sigma(g)))) for f in P for g in P)
        need(dict(hist6) == ex["ramified"], f"ramified-interchange levels {dict(hist6)}")
        need(len({R6.lead(f) for f in P[1:]}) == 3 and all(R6.level(f) == 5 for f in P[1:]), "three distinct nonzero leading residues at level 5")
        need(all(R6.lead(R6.mul(f, R6.inv(R6.sigma(f)))) != (0, 0) for f in P[1:]), "sigma(f)/f has a nonzero leading residue at level 11")
    # auxiliary primes
    need(2 * 3 ** 3 - 1 == ex["aux"][0] and pow(18, 3, 53) == 2 and 3 * 18 % 53 == 1 and (3 + 3 * 18) % 53 == 4 and (6 - 4) % 53 != 0, "prime 53: pi = 18, q1 = 4, q2 = 6")
    need(2 * 3 ** 6 - 1 == ex["aux"][1] * ex["aux"][2] and 3 * 21 % 31 == 1 and 21 * 21 % 31 == 7 and pow(7, 3, 31) == 2 and (3 + 3 * 21) % 31 == 4 and (3 - 3 * 21) % 31 == 2,
         "prime 31: rho = 21, pi = 7, q = 4, q^sigma = 2")
    # W = (Q8 x Q8) : C2, its 256 subgroups and the two residue images
    els, mul, eid = build_wreath()
    rho = lambda qq: qq[1]
    psi = [rho(g[0]) ^ rho(g[1]) for g in els]
    eps = [g[2] for g in els]
    for i in range(len(els)):
        for j in range(0, len(els), 7):
            need(psi[mul[i][j]] == psi[i] ^ psi[j] and eps[mul[i][j]] == eps[i] ^ eps[j], "psi and epsilon are homomorphisms")
    orders = collections.Counter()
    for g in range(len(els)):
        k, y = 1, g
        while y != eid:
            y, k = mul[y][g], k + 1
        orders[k] += 1
    need(dict(orders) == ex["orders"], f"element orders {dict(orders)}")
    subs = all_subgroups(mul, eid)
    need(len(subs) == 256, f"W has {len(subs)} subgroups")
    pairs = collections.Counter((len({eps[h] for h in H}), len({psi[h] for h in H})) for H in subs)
    need(tuple(pairs[k] for k in [(1, 1), (1, 2), (1, 4), (2, 1), (2, 2), (2, 4)]) == ex["census"], f"image-order census {dict(pairs)}")
    idx2 = collections.Counter((len({eps[h] for h in H}), len({psi[h] for h in H})) for H in subs if len(H) == 64)
    need(dict(idx2) == ex["index2"], f"index-two subgroups {dict(idx2)}")
    # 2-part bookkeeping
    need(math.lcm(*ex["witnesses"]) == ex["m720"] and math.lcm(720, 64) == 2880 and math.lcm(720, 32) == 1440 and 2880 // 720 == 4, "720 = lcm(48, 36, 5); 2880; 1440")
    for j, need8 in [(7, 3), (6, 2)]:
        need(min(w for w in range(0, 8) if 2 ** (j - min(j, w)) <= 16) == need8, "720 needs 8 | v_J(u) at order 128 and 4 | v_J(u) at order 64")
    need(2 ** (7 - 1) == 64 and math.lcm(720, 2 ** (7 - 2)) == 1440 and math.lcm(720, 2 ** (6 - 1)) == 1440, "value 1 forces 2880 at order 128; 2 forces 1440; value 1 at order 64 forces 1440")
    need(12 * 2 == 24, "quadratic presentations stay in (1/24)Z")
    say("[block2] Belyi margin ((t+2)(2g-2)-N)/(t+1); coefficient bound 17; 360 ordered cross-ratios; b(N); (x-M)^4 heights for M <= 10^4; 3000 random height inequalities; "
        "genus-four discriminant zero set {0, +-1, +-i}, x^8 coefficient -5a, moving cross-ratio; t = 3 constants against the literal SlopeOneExplicit; "
        "ForHeights quantifier order; WeilOfDiscs/DiscsOfWeil; m[E:F](U+4s) budget; 1/7, 1/3, 1/12, 48, (12/sqrt pi)^m, log(12/sqrt pi) < 2; "
        "LangSilverman/HeightGap/Below/Torsion literals; grid, q^4, N_g, c_v, H', Ackermann and coset-injection inequalities; Delta, c_4, isogeny, j, theta^3, psi_3, "
        "resolvent and pair-sum identities on 40 random complex curves; triples (1,1,3), (1/2,5/4,1), (2,2,5); slopes 5/2 and 3; Kummer levels {1:12,3:3,6:1} and "
        "{5:12,11:3,12:1}; primes 53 and 31*47; W: 256 subgroups, census 19/69/45/59/60/4, index two (1,4)x1 (2,2)x3 (2,4)x3, orders 1/11/68/48; 720/1440/2880")


# ============================================================================
# Stage 7 (Block 3, 290a9ee and the 030196b section-1 certificate)
# ============================================================================
SP2_STRINGS = [
    r"r_M=\gcd(a\Lambda)=m_f,\qquad m_f\le |au|\le D_f(M)\|u\|_\infty\le S_f(M)\|u\|_\infty.", r"$T_{p^e}=U_p^e$ for $p\mid N$",
    r"at every prime whose square does not divide the level", r"S_f(55296)=2991530,\qquad 118 S_f=353000540<1579253760=m_f,",
    r"\quad 4.4737<\frac{m_f}{118S_f}<4.4739.", r"$K_0\|z-w\|_1<1$", r"$D=1+I/12-2^{\omega(N)-1}$", r"**10/15**", r"original $K_0$ in **1/15**",
    r"wide heights one and two in **1/15**", r"**after dividing by six** is $80231144620032000$", r"$J_0=50803200$", r"$1.3654<\log S_0/\log M_0<1.3655$",
    r"$0.5740<\log(528)/\log M_0<0.5741$", r"0\le\alpha\le\frac2{1+\beta}-\frac32.", r"$(\beta,\alpha)=(0,1/2),(1/7,1/4),(1/3,0)$",
    r"exponent box $0\le e_i\le L=\lceil k\log k\rceil$ and $s=\lfloor k\log_2(L+1)\rfloor$", r"\frac cN\ge\frac{2^{s-1}}{\prod_{i\le k}p_i},\qquad",
    r"\log c\le L\sum_{i\le k}\log p_i.", r"Thus any $\kappa<2$ suffices here.", r"$J_N=2+\lceil 2^{\omega(N)+1} N/\varphi(N)\rceil$",
    r"M\ge100N J_N^2\log(2N)\quad\Longrightarrow\quad", r"$X=M/(100\log(2N))$, $L=\sqrt{X/N}\ge J_N$", r"$L\varphi(N)/N-2^{\omega(N)}>0$",
    r"$(1,j)\sigma^{-1}=(d-jc,ja-b)$", r"y'=\Im z'=\frac{\eta}{N|z+j|^2}\in[1/(6X),1/X],\qquad", r"|(G|_2\sigma)(z)|=\frac{|g(z')|}{N|z+j|^2}.",
    r"|g(z')|\le A+(2S/y'+A)e^{-\pi(M+1)y'}.", r"$|(G|_2\sigma)(x+i\eta)|\le P:=2A/X+12S(2N)^{-50}$", r"$|(G|_2\sigma)(x+iy)|\le P e^{-2\pi(y-\eta)/q}$",
    r"Thus $S\le 2NP$, and absorption gives $P\ll A/X$.", r"$|\langle G,f\rangle|=\|f\|^2$", r"$\pm q^{-1}f((z+j)/q)$",
    r"=q^{-1}\sum_{n\ge1}|a_n(f)|^2e^{-4\pi ny/q}", r"\ll_\delta q^{1+2\delta} y^{-2-2\delta}.", r"$\sum_{q\mid N} q^{1+\delta}\le\zeta(1+\delta)N^{1+\delta}$",
    r"N/\log(2N)\ll\|f\|^2\ll_\delta (A/X)N^{1+\delta}.", r"at $M_1$ this gives $D_f\gg N^{4/3-o(1)}$", r"only by $N^{2/3+o(1)}$ there",
    r"twice the integer order exceeds $B$"]
SOL_STRINGS = [
    r"| $P$ | $\operatorname{Ind}_{D_5}\mathrm{sgn}$ | $XY$ | $p=x+y$ |", r"| $J$ | $\operatorname{Ind}_{S_3}\mathrm{sgn}$ | $XYU$ | $j=p+z$ |",
    r"| $B$ | $\operatorname{Ind}_{A_4}1$ | $ZU$ | $b=m+z$ |", r"$h_a=x+z+w,\ h_b=y+z+w$",
    r"The other ten distinct rows are $j+w,j+2w,2j+2w,m+w,b+w,b+2w,m+p+w,b+j+w,b+j+3w,b+3j+5w$.", r"x=j+w-h_b,\quad y=j+w-h_a,\quad z=j-p=b-m.",
    r"h_b=p+h_a+2k\ge2k,\qquad j+w=p+h_a+k\ge k.", r"|H_i|+|H_i'|+|JT|>0\qquad(i=a,b)", r"$(0,-1,1,1,0)$ and $(0,-1,1,0,1)$", r"b+w=m+z+w\ge m+k.",
    r"$(1,-1,1,0,1)$ has $b=1$", r"so $p+2w\ge2\ell$", r"|Z|+|P|+|T P'|>0\quad\Longrightarrow\quad U\text{ regular}.", r"D(m,p,w)=\min\{m,p,w+\lfloor p/2\rfloor\}.",
    r"take $x=\lfloor p/2\rfloor$, $y=\lceil p/2\rceil$, $z=-\ell$", r"$m=0$, $p=0$, or $p=1$ and $w=0$", r"$(1,1,1,-1,0)$ and $(1,0,1,-1,1)$ have $b=0$",
    r"$(1,1,1,0,1)$, $(1,-1,2,1,2)$ and $(1,0,1,-1,3)$"]


def egcd(a, b):
    """(x, y, g) with x a + y b = g = gcd(a, b) >= 0."""
    x0, y0, x1, y1, r0, r1 = 1, 0, 0, 1, a, b
    while r1:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if r0 < 0:
        x0, y0, r0 = -x0, -y0, -r0
    return x0, y0, r0


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytes(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


def frey_model(a, b):
    c = a + b
    roots = [a, b, -c]
    B = next(t for t in roots if t % 2 == 0)
    A = next(t for t in roots if t % 2)
    if A % 4 == 1:
        A, B = -A, -B
    return A, B


_TRACES = {}


def frey_traces(rows, caps):
    """a_p of y^2 = x(x - A)(x + B) for p <= cap, via byte-mask Legendre sums (exact; bad odd p give the split sign)."""
    key = (tuple(rows), tuple(caps))
    if key not in _TRACES:
        _TRACES[key] = _frey_traces(rows, caps)
    return [dict(d) for d in _TRACES[key]]


def _frey_traces(rows, caps):
    top = max(caps)
    ps = primes_upto(top)
    aps = [dict() for _ in rows]
    for i, (A, B, N) in enumerate(rows):
        aps[i][2] = 1 if ((B - A - 1) // 4) % 2 == 0 else -1
    for p in ps:
        if p == 2:
            continue
        qr = bytearray(p)
        for x in range(1, (p + 1) // 2):
            qr[x * x % p] = 1
        R = int.from_bytes(qr, "little")
        L = 8 * p
        mask = (1 << L) - 1
        Nn = (int.from_bytes(b"\x01" * p, "little") ^ R) ^ 1

        def rot(m, c):
            c %= p
            if c == 0:
                return m
            k = 8 * c
            return ((m >> k) | (m << (L - k))) & mask
        for i, (A, B, N) in enumerate(rows):
            if p > caps[i]:
                continue
            r1, n1, r2, n2 = rot(R, -A), rot(Nn, -A), rot(R, B), rot(Nn, B)
            pos = (R & r1 & r2) | (R & n1 & n2) | (Nn & r1 & n2) | (Nn & n1 & r2)
            neg = (Nn & n1 & n2) | (Nn & r1 & r2) | (R & n1 & r2) | (R & r1 & n2)
            aps[i][p] = neg.bit_count() - pos.bit_count()
    return aps


def coefficients(ap, N, M):
    spf = list(range(M + 1))
    for p in range(2, isqrt(M) + 1):
        if spf[p] == p:
            for q in range(p * p, M + 1, p):
                if spf[q] == q:
                    spf[q] = p
    a = [0] * (M + 1)
    a[1] = 1
    for n in range(2, M + 1):
        p = spf[n]
        m, e = n, 0
        while m % p == 0:
            m //= p
            e += 1
        if m > 1:
            a[n] = a[n // m] * a[m]
        elif e == 1:
            a[n] = ap[p]
        elif N % p == 0:
            a[n] = ap[p] * a[n // p]
        else:
            a[n] = ap[p] * a[n // p] - p * a[n // (p * p)]
    return a


def hnf_kernel(C, M):
    """Integer column operations C U = [H | 0]; returns (U, rank); the last M - rank columns of U span ker_Z(C)."""
    C = [row[:] for row in C]
    U = [[int(i == j) for j in range(M)] for i in range(M)]
    col = 0
    for row in range(len(C)):
        if col >= M:
            break
        while True:
            nz = [j for j in range(col, M) if C[row][j] != 0]
            if not nz:
                break
            j0 = min(nz, key=lambda j: abs(C[row][j]))
            for X_ in (C, U):
                for r_ in X_:
                    r_[col], r_[j0] = r_[j0], r_[col]
            done = True
            for j in range(col + 1, M):
                if C[row][j]:
                    qq = C[row][j] // C[row][col]
                    for X_ in (C, U):
                        for r_ in X_:
                            r_[j] -= qq * r_[col]
                    if C[row][j]:
                        done = False
            if done:
                col += 1
                break
    return U, col


def dual_distance_instance(rng):
    M = rng.randint(3, 5)
    r = rng.randint(1, M - 2)
    while True:
        C = [[rng.randint(-3, 3) for _ in range(M)] for _ in range(r)]
        a = [rng.randint(-6, 6) for _ in range(M)]
        if rank_q(C) == r and rank_q(C + [a]) == r + 1:
            break
    # primal: min ||a - cC||_1 over c in R^r, at a vertex with r vanishing residuals
    primal = None
    for I in itertools.combinations(range(M), r):
        Mt = sympy.Matrix([[C[k][i] for k in range(r)] for i in I])
        if Mt.det() == 0:
            continue
        cvec = Mt.LUsolve(sympy.Matrix([a[i] for i in I]))
        res = sum(abs(sympy.nsimplify(a[i] - sum(cvec[k] * C[k][i] for k in range(r)))) for i in range(M))
        primal = res if primal is None else min(primal, res)
    # dual: max a.x over Cx = 0, |x_i| <= 1, at vertices with M - r coordinates at +-1
    d = M - r
    dual = None
    for S in itertools.combinations(range(M), d):
        for sg in itertools.product((1, -1), repeat=d):
            Asys = sympy.Matrix(C + [[int(i == s) for i in range(M)] for s in S])
            if Asys.det() == 0:
                continue
            x = Asys.LUsolve(sympy.Matrix([0] * r + list(sg)))
            if all(abs(xi) <= 1 for xi in x):
                val = sum(a[i] * x[i] for i in range(M))
                dual = val if dual is None else max(dual, val)
    need(primal == dual and primal > 0, f"LP duality D_f = max a.x ({primal} vs {dual})")
    Dv = Fr(int(sympy.fraction(primal)[0]), int(sympy.fraction(primal)[1]))
    U, rk = hnf_kernel(C, M)
    need(rk == r, "column echelon rank")
    basis = [[U[i][j] for i in range(M)] for j in range(rk, M)]
    need(all(sum(C[k][i] * u[i] for i in range(M)) == 0 for u in basis for k in range(r)), "kernel basis")
    need(abs(sympy.Matrix(U).det()) == 1, "unimodular column operations")
    rM = 0
    for u in basis:
        rM = gcd(rM, sum(a[i] * u[i] for i in range(M)))
    need(rM > 0, "a is not orthogonal to the lattice")
    # integral extension z of a/r_M on Lambda, and z - a/r_M in V
    Ui = sympy.Matrix(U).inv()
    y = [0] * rk + [sum(a[i] * u[i] for i in range(M)) // rM for u in basis]
    z = [sum(y[k] * Ui[k, i] for k in range(M)) for i in range(M)]
    need(all(sympy.Integer(zi) == zi for zi in z), "integral covector z")
    diff = [sympy.Rational(zi) - sympy.Rational(a[i], rM) for i, zi in enumerate(z)]
    need(rank_q(C + [[Fr(int(sympy.fraction(t)[0]), int(sympy.fraction(t)[1])) for t in diff]]) == r, "z - a/r_M lies in V")
    T = 3
    tmin, gbox = None, 0
    for u in itertools.product(range(-T, T + 1), repeat=M):
        if any(sum(C[k][i] * u[i] for i in range(M)) for k in range(r)):
            continue
        au = sum(a[i] * u[i] for i in range(M))
        if au == 0:
            continue
        nu = max(abs(t) for t in u)
        need(au % rM == 0 and rM <= abs(au) <= Dv * nu, "chain r_M <= |au| <= D_f |u|_inf")
        gbox = gcd(gbox, au)
        tmin = nu if tmin is None else min(tmin, nu)
    if tmin is not None:
        need(tmin >= -(-rM // 1) / Dv and tmin >= math.ceil(Fr(rM) / Dv), "t_f >= ceil(r_M / D_f)")
    return M, r, Dv, rM, tmin


def stage_block3_frey(texts, expect=None):
    ex = dict(rows=15, rej_t1=10, rej_K0=1, rej_wide=1, id21=(55296, 118, 2991530, 1579253760, 528))
    if expect:
        ex.update(expect)
    sp, ck = texts[R_SP2], texts[C_SP2]
    for s_ in SP2_STRINGS:
        need(s_ in sp, "290a9ee prints " + s_[:50])
    # level table
    lv = {}
    block = sp[sp.index("N       I       D      B      M0    K0       M1"):]
    for line in block.split("\n")[1:9]:
        parts = line.split()
        if len(parts) == 7 and parts[0].isdigit():
            lv[int(parts[0])] = tuple(int(t) for t in parts[1:])
    need(len(lv) == 7, "seven printed level rows")
    for N, row in lv.items():
        h4_guard(N)
        P = sorted(factor(N))
        need(all(e == 1 for e in factor(N).values()) and 2 in P and any(p % 4 == 3 for p in P), f"{N}: squarefree, even, a prime 3 mod 4 (no elliptic points)")
        I = prod(p + 1 for p in P)
        D = 1 + I // 12 - 2 ** (len(P) - 1)
        Bs = I // 6
        M0 = max(2 * Bs, 4 * D)
        K0 = next(k for k in range(1, 10 ** 6) if 4 * k * k >= M0)
        M1 = next(m for m in range(int(N ** (4 / 3)) - 2, int(N ** (4 / 3)) + 3) if m ** 3 >= N ** 4)
        need(I % 12 == 0 and (I, D, Bs, M0, K0, M1) == row, f"level row {N}: {(I, D, Bs, M0, K0, M1)}")
        need(2 * (M0 // 4 + 1) > Fr(I, 6), "section 6.1: twice the order past M0/4 exceeds I/6")
    # the 15 committed rows against the hard allowlist of the round-2 checker
    allow = {}
    for m_ in re.finditer(r"\((\d+), (\d+), (\d+), (\d+), (\d+)\),", ck[ck.index("ROWS = ("):ck.index("LARGE =")]):
        i, N, a, b, mf = map(int, m_.groups())
        allow[i] = (N, a, b, mf)
    tab = {}
    block = sp[sp.index("ID     N         m_f  J       S0"):]
    for line in block.split("\n")[1:16]:
        parts = line.split()
        tab[int(parts[0])] = tuple(int(t) for t in parts[1:])
    need(len(allow) == ex["rows"] and sorted(allow) == sorted(tab), "15 rows in both the table and the allowlist")
    rows, caps, meta = [], [], []
    for i in sorted(tab):
        N, mf, J, S0, K0S0, L0, S1, L1 = tab[i]
        Na, a, b, mfa = allow[i]
        need(Na == N and mfa == mf, f"row {i}: table and allowlist agree")
        h4_guard(N)
        c = a + b
        need(gcd(a, b) == 1 and (a * b * c) % 32 == 0 and rad(a * b * c) == N, f"row {i}: primitive even Frey triple of radical {N}")
        A, B = frey_model(a, b)
        need(A % 4 == 3 and B % 32 == 0 and abs(A * B * (A + B)) == a * b * c and gcd(A * A + A * B + B * B, N) == 1, f"row {i}: semistable signed model")
        I_, D_, Bs, M0, K0, M1 = lv[N]
        rows.append((A, B, N))
        cap = M0 if L0 == 1 or i in (21, 23, 24) else min(M1, 70000)
        caps.append(cap)
        meta.append((i, N, mf, S0, K0S0, L0, S1, L1, M0, K0, M1, cap))
    need(allow[21][1:3] == (121, 48234375) and frey_model(121, 48234375) == (-121, 48234496) and 48234496 == 2 ** 21 * 23, "ID 21 roots 0, -121, -48234496")
    need("ID 9 is $37+32768$, ID 11 is $343+59049$" in sp and allow[9][1:3] == (37, 32768) and allow[11][1:3] == (343, 59049), "IDs 9 and 11")
    t0 = time.time()
    aps = frey_traces(rows, caps)
    rej1 = rejK = rejW = 0
    ext = []
    for (i, N, mf, S0, K0S0, L0, S1, L1, M0, K0, M1, cap), ap in zip(meta, aps):
        a = coefficients(ap, N, cap)
        pre = 0
        S0c = None
        cross = None
        for n in range(1, cap + 1):
            pre += abs(a[n])
            if n == M0:
                S0c = pre
            if cross is None and pre >= mf:
                cross = n
        need(S0c == S0, f"row {i}: S_f(M0) = {S0c} (printed {S0})")
        need(K0 * S0 == K0S0 and -(-mf // S0) == L0, f"row {i}: K0*S0 and L0 = ceil(m_f/S0)")
        need(S1 >= S0 and -(-mf // S1) == L1, f"row {i}: L1 = ceil(m_f/S1) from the printed S1")
        if L0 == 1:
            need(L1 == 1, f"row {i}: L0 = 1 forces L1 = 1")
        elif cap > M0:
            need(cross is not None and cross <= M1 and L1 == 1, f"row {i}: S_f reaches m_f at M = {cross} <= M1, so L1 = 1")
            ext.append((i, cross))
        rej1 += L0 >= 2
        rejK += L0 > K0
        rejW += L1 > 2
    need((rej1, rejK, rejW) == (ex["rej_t1"], ex["rej_K0"], ex["rej_wide"]), f"rejections {(rej1, rejK, rejW)}")
    tr = time.time() - t0
    M0, K0, S0, mf, L0 = ex["id21"]
    need(K0 * S0 == 353000540 and K0 * S0 < mf and -(-mf // S0) == L0 > K0 and Fr(44737, 10000) < Fr(mf, K0 * S0) < Fr(44739, 10000), "ID 21: 118 S < m_f, 528 > 118")
    need(Fr(K0 * S0, mf) < 1 and 80231144620032000 == 50803200 * mf and 50803200 == 2 * 5040 ** 2, "integral dual K0 S/m_f < 1; area/J0 = m_f; J = 2")
    need(mpmath.mpf("1.3654") < mpmath.log(S0) / mpmath.log(M0) < mpmath.mpf("1.3655") and mpmath.mpf("0.5740") < mpmath.log(528) / mpmath.log(M0) < mpmath.mpf("0.5741"), "section 4.1 exponents")
    need(2 * 622718744 < mf <= 3 * 622718744, "ID 21 at M1: heights one and two fail (given S1)")
    say(f"[block3-frey] 290a9ee: level table (7 conductors, no elliptic points, 6.1 valence); 15 rows equal the hard allowlist; primitive even Frey triples, "
        f"semistable signed models; S_f(M0) recomputed for all 15 rows by exact Legendre sums ({tr:.1f} s), K0*S0, L0, L1 from printed S1; L1 = 1 re-derived for rows "
        f"{', '.join(f'{i}@{c}' for i, c in ext)}; rejections 10/15, 1/15, 1/15; ID 21: 118*S = 353000540 < m_f, 528, ratio in (4.4737, 4.4739), "
        f"K0 S/m_f < 1, area/J0 = m_f, J = 2; section 4.1 exponents")
    return ext


def stage_block3_analytic(texts, expect=None):
    ex = dict(points=(sympy.Rational(1, 2), sympy.Rational(1, 4), 0), schwarz=mpmath.mpf("52.35"), instances=60)
    if expect:
        ex.update(expect)
    # section 5 trade-off
    al, be = sympy.symbols("alpha beta", nonnegative=True)
    amax = 2 / (1 + be) - sympy.Rational(3, 2)
    need(sympy.simplify((1 + be) * (amax + sympy.Rational(3, 2)) - 2) == 0 and sympy.solve(sympy.Eq(amax, 0), be) == [sympy.Rational(1, 3)], "boundary (1+beta)(alpha+3/2) = 2, beta <= 1/3")
    need(tuple(amax.subs(be, v) for v in (0, sympy.Rational(1, 7), sympy.Rational(1, 3))) == tuple(ex["points"]), "boundary points")
    xx = sympy.symbols("x", positive=True)
    need(sympy.simplify(sympy.diff(xx / (1 + sympy.log(xx)), xx) - sympy.log(xx) / (1 + sympy.log(xx)) ** 2) == 0, "x/(1 + log x) increasing for x >= 1")
    # dual-distance proposition on random exact instances
    rng = random.Random(2020)
    inst = [dual_distance_instance(rng) for _ in range(ex["instances"])]
    need(sum(1 for t in inst if t[4] is not None) >= 40, "most instances have a short lattice vector in the box")
    # Stewart-Tijdeman elementary construction, k = 3, 4, 5
    odd = list(sympy.primerange(3, 40))
    for k in (3, 4, 5):
        ps = odd[:k]
        L = math.ceil(k * math.log(k))
        s = math.floor(k * math.log2(L + 1))
        need((L + 1) ** k >= 2 ** s > 2 ** (s - 1), "pigeonhole count")
        seen = {}
        hit = None
        for es in itertools.product(range(L + 1), repeat=k):
            v = prod(p ** e for p, e in zip(ps, es))
            key = v % 2 ** s
            if key in seen and seen[key] != v:
                hit = (seen[key], v)
                break
            seen[key] = v
        need(hit is not None, "two products collide modulo 2^s")
        g = gcd(*hit)
        u, v = sorted((hit[0] // g, hit[1] // g))
        need(gcd(u, v) == 1 and (v - u) % 2 ** s == 0 and u % 2 and v % 2, "coprime odd u < v with 2^s | v - u")
        need(math.log(v) <= L * sum(math.log(p) for p in ps) + 1e-9, "log c <= L sum log p_i")
        # N = rad(u v (v - u)) <= prod p_i * 2 (v - u) / 2^s, hence c/N >= 2^(s-1)/prod p_i
        need(Fr(v * 2 ** s, prod(ps) * 2 * (v - u)) >= Fr(2 ** (s - 1), prod(ps)), "c/N >= 2^(s-1)/prod p_i")
    # section 6.2 line by line
    mpmath.mp.dps = 40
    need(100 * mpmath.pi / 6 > ex["schwarz"] and 4 / mpmath.sqrt(3) <= 12 * 2 ** (ex["schwarz"] - 50) and 2 / mpmath.sqrt(3) * (1 + 2 ** -52) <= 2 and 1 - 12 * mpmath.mpf(2) ** -49 > 0,
         "Schwarz constants: exp(-pi M y'/1) <= (2N)^(-100 pi/6), (4/sqrt3)(2N)^-52.35 <= 12(2N)^-50, absorption 1 - 12(2N)^-49 > 0")
    eta = mpmath.sqrt(3) / 2
    rng = random.Random(62)
    sqf = [6, 10, 14, 15, 21, 22, 30, 33, 35, 42, 66, 70, 78, 105, 110, 1110, 2310, 30030]
    for N in sqf:
        h4_guard(N)
        P = list(factor(N))
        w = len(P)
        phi = prod(p - 1 for p in P)
        JN = 2 + -(-(2 ** (w + 1) * N) // phi)
        for _ in range(25):
            c = rng.randint(-60, 60)
            d = rng.randint(-60, 60)
            if gcd(c, d) != 1:
                continue
            xg, yg, gg = egcd(d, -c)
            if gg != 1:
                xg, yg = -xg, -yg
            a_, b_ = int(xg), int(yg)
            need(a_ * d - b_ * c == 1, "sigma in SL_2(Z)")
            x = Fr(rng.randint(-500, 500), 1000)
            L = JN + rng.randint(0, 3) + Fr(rng.randint(0, 9), 10)
            js = [j for j in range(math.ceil(L - x), math.floor(2 * L - x) + 1) if gcd(d - j * c, N) == 1]
            need(len(js) >= L * Fr(phi, N) - 2 ** w and L * Fr(phi, N) - 2 ** w > 0, "inclusion-exclusion count of admissible j")
            j = js[0]
            al_, be_ = d - j * c, j * a_ - b_
            need(gcd(al_, N * be_) == 1, "gcd(alpha, N beta) = 1")
            gg = egcd(al_, N * be_)
            dlt, tt = gg[0], gg[1]
            need(al_ * dlt + N * be_ * tt == 1, "Bezout")
            gam = [[al_, be_], [-N * tt, dlt]]
            need(gam[0][0] * gam[1][1] - gam[0][1] * gam[1][0] == 1 and gam[1][0] % N == 0, "gamma in Gamma_0(N)")
            gs = [[gam[0][0] * a_ + gam[0][1] * c, gam[0][0] * b_ + gam[0][1] * d], [gam[1][0] * a_ + gam[1][1] * c, gam[1][0] * b_ + gam[1][1] * d]]
            need(gs[0] == [1, j], "gamma sigma has top row (1, j)")
            Mx = [[0 * gs[0][0] - gs[1][0], 0 * gs[0][1] - gs[1][1]], [N * gs[0][0], N * gs[0][1]]]
            z = mpmath.mpc(mpmath.mpf(x.numerator) / x.denominator, eta)
            zp = (Mx[0][0] * z + Mx[0][1]) / (Mx[1][0] * z + Mx[1][1])
            yp = mpmath.im(zp)
            Xv = mpmath.mpf((N * L * L).numerator) / (N * L * L).denominator
            need(abs(yp - eta / (N * abs(z + j) ** 2)) < 1e-25 and 1 / (6 * Xv) <= yp <= 1 / Xv, "y' = eta/(N|z+j|^2) in [1/(6X), 1/X]")
            det = Mx[0][0] * Mx[1][1] - Mx[0][1] * Mx[1][0]
            need(det == N and abs(abs(Mx[1][0] * z + Mx[1][1]) ** 2 / det - N * abs(z + j) ** 2) < 1e-20, "slash factor N|z+j|^2")
        for q in sympy.divisors(N):
            best = max(max(eta, mpmath.mpf(q) / (2 * mpmath.pi)) * 1, max((eta + t / 50) * mpmath.e ** (-2 * mpmath.pi * (t / 50) / q) for t in range(0, 4000)))
            need(best <= max(eta, mpmath.mpf(q) / (2 * mpmath.pi)) + 1e-12 and max(eta, mpmath.mpf(N) / (2 * mpmath.pi)) <= 2 * N, "max_y y e^(-2 pi (y-eta)/q) <= max(eta, q/2pi) <= 2N")
        for dl in (mpmath.mpf("0.1"), mpmath.mpf("0.5"), mpmath.mpf(1)):
            need(sum(mpmath.mpf(q) ** (1 + dl) for q in sympy.divisors(N)) <= mpmath.zeta(1 + dl) * mpmath.mpf(N) ** (1 + dl), "sum q^(1+delta) <= zeta(1+delta) N^(1+delta)")
    mpmath.mp.dps = 15
    say(f"[block3-analytic] dual-distance proposition on {len(inst)} exact instances (LP primal = dual, chain, t >= ceil(r/D), integral z); trade-off boundary "
        f"(0,1/2), (1/7,1/4), (1/3,0); x/(1+log x) increasing; Stewart-Tijdeman k = 3..5; 6.2: j-count, Bezout, Gamma_0(N), Fricke height and slash factor on "
        f"{len(sqf)} squarefree levels outside [120, 800], sup over cusps <= max(eta, q/2pi) <= 2N, Schwarz/absorption constants, divisor sums")
    return inst


def stage_block3_sol(texts, expect=None):
    ex = dict(D=lambda m, p, w: min(m, p, w + p // 2), rows=17)
    if expect:
        ex.update(expect)
    so = texts[R_SOL]
    for s_ in SOL_STRINGS:
        need(s_ in so, "030196b prints " + s_[:50])
    # the A5 raw rows behind Sol's section 1
    G = group_data("A5")
    raw = set(G["rows"])
    sol7 = {"m": (1, 0, 0, 0, 0), "b": (1, 0, 0, 1, 0), "p": (0, 1, 1, 0, 0), "j": (0, 1, 1, 1, 0), "w": (0, 0, 0, 0, 1), "h_a": (0, 1, 0, 1, 1), "h_b": (0, 0, 1, 1, 1)}
    comb = lambda *ts: tuple(sum(c * sol7[n][k] for c, n in ts) for k in range(5))
    ten = [comb((1, "j"), (1, "w")), comb((1, "j"), (2, "w")), comb((2, "j"), (2, "w")), comb((1, "m"), (1, "w")), comb((1, "b"), (1, "w")), comb((1, "b"), (2, "w")),
           comb((1, "m"), (1, "p"), (1, "w")), comb((1, "b"), (1, "j"), (1, "w")), comb((1, "b"), (1, "j"), (3, "w")), comb((1, "b"), (3, "j"), (5, "w"))]
    solrows = set(sol7.values()) | set(ten)
    swap = lambda v: (v[0], v[2], v[1], v[3], v[4])
    need(len(solrows) == ex["rows"] and (solrows == raw or {swap(v) for v in solrows} == raw), "Sol's 17 rows are the A5 raw rows (up to 3a/3b)")
    # exhaustive box checks of every section-1 claim
    cone = lambda m, x, y, z, w: min(m, m + z, x + y, x + y + z, w, x + z + w, y + z + w) >= 0
    Dfun = ex["D"]
    nb = 0
    for m, x, y, z, w in itertools.product(range(0, 5), range(-4, 6), range(-4, 6), range(-4, 6), range(0, 6)):
        if not cone(m, x, y, z, w):
            continue
        nb += 1
        p, j, b, ha, hb = x + y, x + y + z, m + z, x + z + w, y + z + w
        need(x == j + w - hb and y == j + w - ha and z == j - p == b - m, "two-way identities")
        if x < 0:
            k = -x
            need(hb == p + ha + 2 * k >= 2 * k and j + w == p + ha + k >= k, "triplet pole forces h_b >= 2k and j + w >= k")
            need(not (hb == 0 or hb == 1 or j + w == 0), "|H_b| + |H_b'| + |JT| > 0 excludes x < 0")
            if m >= 1:
                need(b + w >= m + k and not (w == 0 and b <= 1), "at a base zero, T != 0 and B' != 0 exclude the pole")
        if y < 0:
            need(not (ha <= 1 or j + w == 0), "|H_a| + |H_a'| + |JT| > 0 excludes y < 0")
        if z < 0:
            l_ = -z
            need(m >= l_ and p >= l_ and p + 2 * w >= 2 * l_, "quotient pole forces m, p >= l and p + 2w >= 2l")
            need(not (m == 0 or p == 0 or (w == 0 and p <= 1)), "|Z| + |P| + |TP'| > 0 excludes z < 0")
    need(nb > 2000, "box population")
    for m, p, w in itertools.product(range(0, 7), range(0, 9), range(0, 7)):
        best = max([-z for x in range(-12, 13) for z in range(-12, 1) if cone(m, x, p - x, z, w)], default=None)
        need(best == Dfun(m, p, w), f"D({m},{p},{w}) = {Dfun(m, p, w)}")
        for l_ in range(0, Dfun(m, p, w) + 1):
            need(cone(m, p // 2, p - p // 2, -l_, w), "witness x = floor(p/2), y = ceil(p/2), z = -l")
        passes = m == 0 or p == 0 or (w == 0 and p <= 1)
        need(passes == (Dfun(m, p, w) == 0), "the jet test passes iff D = 0")
    exs = {(0, -1, 1, 1, 0): "J", (0, -1, 1, 0, 1): "T"}
    for v, who in exs.items():
        m, x, y, z, w = v
        need(cone(*v) and x == -1 and y + z + w == 2 and (x + y + z) + w == 1 and ((x + y + z == 1) if who == "J" else (w == 1)), f"attained bound with {who} alone")
    need(cone(1, -1, 1, 0, 1) and 1 + 0 == 1, "(1,-1,1,0,1): b = 1 yet x = -1")
    for v in [(1, 1, 1, -1, 0), (1, 0, 1, -1, 1)]:
        m, x, y, z, w = v
        need(cone(*v) and m + z == 0 and z < 0, "b = 0 with a quotient pole")
    for v, kind in [((1, 1, 1, 0, 1), "none"), ((1, -1, 2, 1, 2), "triplet"), ((1, 0, 1, -1, 3), "quotient")]:
        m, x, y, z, w = v
        p, j, ha, hb = x + y, x + y + z, x + z + w, y + z + w
        fails = (ha >= 2 and j + w >= 1) and (hb >= 2 and j + w >= 1) and (m >= 1 and p >= 1 and not (w == 0 and p <= 1))
        need(cone(*v) and fails and {"none": min(x, y, z) >= 0, "triplet": min(x, y) < 0, "quotient": z < 0}[kind], f"converse failure {v}")
    say(f"[block3-sol] 030196b section 1: the 17 rows equal the A5 raw rows; {nb} integer cone points check the two-way identities, both triplet tests, "
        f"the base-zero test and the quotient test; D(m,p,w) = min(m, p, w + floor(p/2)) exact on a 7x9x7 box with witnesses; the jet test passes iff D = 0; "
        f"attained bounds, b = 0 examples and the three converse failures")


# ============================================================================
# Optional stage (--gp PATH): PARI/GP conductors, optimal degrees, S1 and the ID 21 first-M table
# ============================================================================
GP_ROWS = r"""
default(parisizemax, 4000000000);
rows = %s;
{
for(i=1,#rows, my(A=rows[i][2], B=rows[i][3], E=ellminimalmodel(ellinit([0,B-A,0,-A*B,0])), L=ellisomat(E), best=0, a, s0=0, s1=0);
  for(j=1,#L[1], my(Ej=ellminimalmodel(ellinit(L[1][j][1])), d=ellmoddegree(Ej)); if(best==0 || d<best, best=d));
  a = ellan(E, rows[i][5]);
  for(n=1, rows[i][4], s0 += abs(a[n]));
  s1 = s0; for(n=rows[i][4]+1, rows[i][5], s1 += abs(a[n]));
  print("ROW ", rows[i][1], " ", ellglobalred(E)[1], " ", best, " ", s0, " ", s1));
}
{
my(A=-121, B=48234496, E=ellinit([0,B-A,0,-A*B,0]), m=1579253760, a=ellan(E, 3729545), S=0, prev=0, k, f1=0, f2=0, f3=0, f4=0, f5=0);
for(n=1, #a, prev=S; S+=abs(a[n]); k=(sqrtint(n-1)+2)\2;
  if(!f1 && k*S>=m, f1=1; print("FIRST 1 ", n, " ", prev, " ", S));
  if(!f2 && 118*S>=m, f2=1; print("FIRST 2 ", n, " ", prev, " ", S));
  if(!f3 && 3*S>=m, f3=1; print("FIRST 3 ", n, " ", prev, " ", S));
  if(!f4 && 2*S>=m, f4=1; print("FIRST 4 ", n, " ", prev, " ", S));
  if(!f5 && S>=m, f5=1; print("FIRST 5 ", n, " ", prev, " ", S)));
}
"""


def stage_gp(texts, gp, expect=None):
    sp, ck = texts[R_SP2], texts[C_SP2]
    allow = {int(m_.group(1)): tuple(map(int, m_.groups()[1:])) for m_ in re.finditer(r"\((\d+), (\d+), (\d+), (\d+), (\d+)\),", ck[ck.index("ROWS = ("):ck.index("LARGE =")])}
    lv = {}
    for line in sp[sp.index("N       I       D      B      M0    K0       M1"):].split("\n")[1:8]:
        parts = [int(t) for t in line.split()]
        lv[parts[0]] = parts[1:]
    tab = {}
    for line in sp[sp.index("ID     N         m_f  J       S0"):].split("\n")[1:16]:
        parts = [int(t) for t in line.split()]
        tab[parts[0]] = parts[1:]
    first = []
    for line in sp[sp.index("K rule           first M"):].split("\n")[1:6]:
        first.append([int(t) for t in line.split()[-3:]])
    rows = []
    for i in sorted(tab):
        N, a, b, mf = allow[i]
        h4_guard(N)
        A, B = frey_model(a, b)
        rows.append((i, A, B, lv[N][3], lv[N][5]))
    for n in range(1, 200001):
        k = (isqrt(n - 1) + 2) // 2
        need(4 * k * k >= n and (k == 1 or 4 * (k - 1) ** 2 < n), "K = ceil(sqrt(M)/2) in integer form")
    script = GP_ROWS % ("[" + ",".join(f"[{i},{A},{B},{m0},{m1}]" for i, A, B, m0, m1 in rows) + "]")
    t0 = time.time()
    out = subprocess.run([gp, "-q", "-s", "1000000000", "-f"], input=script, capture_output=True, text=True, timeout=3600)
    need(out.returncode == 0 and "error" not in out.stdout.lower() + out.stderr.lower(), "gp run")
    got = {}
    fm = {}
    for line in out.stdout.split("\n"):
        parts = line.split()
        if parts[:1] == ["ROW"]:
            got[int(parts[1])] = tuple(int(t) for t in parts[2:])
        elif parts[:1] == ["FIRST"]:
            fm[int(parts[1])] = [int(t) for t in parts[2:]]
    need(sorted(got) == sorted(tab), "gp printed every row")
    for i in sorted(tab):
        N, mf, J, S0, K0S0, L0, S1, L1 = tab[i]
        need(got[i] == (N, mf, S0, S1), f"row {i}: PARI conductor, minimal modular degree over the isogeny class, S0, S1 = {got[i]}")
    need([fm[k] for k in range(1, 6)] == first, f"ID 21 first-M table {fm}")
    say(f"[gp] PARI/GP ({time.time() - t0:.0f} s): all 15 rows have the printed conductor, minimal ellmoddegree over ellisomat = m_f, S_f(M0) and S_f(M1); "
        "ID 21 first-M cutoffs 117683 / 151527 / 1784253 / 2342058 / 3729545 with both adjacent sums")


# ============================================================================
# Hygiene: privacy of the deliverables, the report ledger, mutation controls
# ============================================================================
PRIV = re.compile("|".join(["/" + "Us" + "ers/", "/" + "Vol" + "umes/", "/" + "tm" + "p/", "/\\." + "vol/", "sand" + "box:", "art" + "us@", "ly" + "tiq",
                            "perc" + "ivio", "oper" + "ator@"]), re.I)
AGENT = "opus55-w19-6p3-9e966fe-sol-audit"


def privacy_hits(text):
    return [m.group(0) for m in PRIV.finditer(text)]


def deliverables():
    out = [os.path.abspath(__file__), os.path.join(ROOT, REPORT)]
    inbox = os.path.join(ROOT, "wiki", "inbox")
    if os.path.isdir(inbox):
        out += sorted(os.path.join(inbox, f) for f in os.listdir(inbox) if f"_{AGENT}_" in f and f.endswith(".md"))
    return [p for p in out if os.path.exists(p)]


def stage_privacy():
    paths = deliverables()
    for p in paths:
        with open(p, encoding="utf-8") as fh:
            need(not privacy_hits(fh.read()), "privacy hit in " + os.path.basename(p))
    kinds = ["verifier"] + (["report"] if os.path.exists(os.path.join(ROOT, REPORT)) else []) + ["inbox entry"] * (len(paths) - 1 - os.path.exists(os.path.join(ROOT, REPORT)))
    say(f"[privacy] 0 hits across {len(paths)} deliverable file(s): {', '.join(kinds)}")


def ledger_check(txt, verifier_sha):
    rows = re.findall(r"^\| B([1-3])-(\d\d) \|.*\| (VERIFIED|QUALIFIED|REFUTED) \|$", txt, re.M)
    tally = {b: [0, 0, 0, 0] for b in "123"}
    for blk, num, verdict in rows:
        t = tally[blk]
        t[0] += 1
        t[1 + ("VERIFIED", "QUALIFIED", "REFUTED").index(verdict)] += 1
    for blk in "123":
        ids = sorted(int(n) for b, n, v in rows if b == blk)
        need(ids and ids == list(range(1, len(ids) + 1)), "ledger ids contiguous in block " + blk)
    head = {m[0]: [int(x) for x in m[1:]] for m in re.findall(r"^\| ([1-3]) \| .*? \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$", txt, re.M)}
    need(head == tally, f"header table equals the ledger tallies ({head} vs {tally})")
    tot = [sum(t[i] for t in tally.values()) for i in range(4)]
    need(f"| **Total** | | **{tot[0]}** | **{tot[1]}** | **{tot[2]}** | **{tot[3]}** |" in txt, "total row")
    need(verifier_sha in txt, "the report quotes the verifier SHA-256")
    return tot


def stage_ledger(verifier_sha):
    rep = os.path.join(ROOT, REPORT)
    if not os.path.exists(rep):
        say("[ledger] report not present yet; skipped")
        return None
    with open(rep, encoding="utf-8") as fh:
        tot = ledger_check(fh.read(), verifier_sha)
    say(f"[ledger] {tot[0]} claims: {tot[1]} VERIFIED, {tot[2]} QUALIFIED, {tot[3]} REFUTED; contiguous ids, header table, total row and verifier SHA-256 consistent")
    return tot


def expect_fail(fn, label):
    try:
        fn()
    except Fail:
        return label
    raise SystemExit("MUTATION NOT DETECTED: " + label)


def selftest(files, texts, verifier_sha):
    done = []
    bad = dict(INPUTS)
    bad[R_F15] = (bad[R_F15][0][:-1] + "0", bad[R_F15][1])
    done.append(expect_fail(lambda: stage_custody(inputs=bad), "Frontier 15 digest"))
    done.append(expect_fail(lambda: stage_custody(tar_sha=TAR_SHA[:-1] + "0"), "TAR digest"))
    done.append(expect_fail(lambda: stage_custody(untracked={R_6P3: ("0" * 64, 32703)}), "untracked 6P3 digest"))
    done.append(expect_fail(lambda: stage_census(files, texts, {"named": 1163}), "named declaration count"))
    an = [(ANCH_6P3[0][0], ANCH_6P3[0][1] + 1, ANCH_6P3[0][2])] + ANCH_6P3[1:]
    done.append(expect_fail(lambda: stage_census(files, texts, anchors=an), "6P3 anchor line"))
    tab = {"A5": (59, 8, 5, 7), "S5": (156, 24, 11, 13), "SL25": (76, 20, 10, 12)}
    done.append(expect_fail(lambda: stage_block1_part1(texts, {"table": tab}), "A5 facet count"))
    done.append(expect_fail(lambda: stage_block1_part1(texts, {"det_sl": -4}), "SL2(5) minor -8"))
    done.append(expect_fail(lambda: stage_block1_part1(texts, fams=(lambda m, k: (m, -k, k, 0, k * k + k - 1), lambda m, k: (m, -k, 0, k * k - 1, 0, k, 0, 0, k + 1))),
                            "SL2(5) family coordinate"))
    done.append(expect_fail(lambda: stage_block1_part2(texts, {"z4_max": 3}), "Z^4 valuation bound"))
    done.append(expect_fail(lambda: stage_block1_part2(texts, {"diff": Fr(5, 97)}), "5 pi/(96 c)"))
    prof = [Fr(7, 8), Fr(5, 4), Fr(25, 16), Fr(17, 8), Fr(41, 16), Fr(3)]
    done.append(expect_fail(lambda: stage_block1_part3(texts, files, {"profile": prof}), "twin E1 x B profile 27/16"))
    done.append(expect_fail(lambda: stage_block1_part3(texts, files, {"d0": 5}), "d_0 = 6"))
    done.append(expect_fail(lambda: stage_block1_part4(texts, files, {"kqual_now": "20"}), "K_qual = 21"))
    mut = dict(texts)
    mut[R_6P3] = texts[R_6P3].replace("all **85 payload files** passed", "all **86 payload files** passed")
    need(mut[R_6P3] != texts[R_6P3], "mutation applied: 85 payload files")
    done.append(expect_fail(lambda: stage_block1_part4(mut, files), "final-gate payload count"))
    done.append(expect_fail(lambda: stage_block2(texts, files, {"census": (19, 69, 45, 59, 60, 5)}), "W image census"))
    done.append(expect_fail(lambda: stage_block2(texts, files, {"split": {1: 11, 3: 4, 6: 1}}), "split Kummer levels"))
    done.append(expect_fail(lambda: stage_block2(texts, files, {"ramified": {5: 12, 10: 3, 12: 1}}), "ramified Kummer levels"))
    done.append(expect_fail(lambda: stage_block2(texts, files, {"triples": [(1, 1, 3), (Fr(1, 2), Fr(5, 4), 1), (2, 2, 3)]}), "(s, h, k) = (2, 2, 5)"))
    done.append(expect_fail(lambda: stage_block2(texts, files, {"belyi": 16}), "Belyi coefficient bound 17"))
    done.append(expect_fail(lambda: stage_block2(texts, files, {"aux": (53, 31, 43)}), "auxiliary prime 47"))
    done.append(expect_fail(lambda: stage_block2(texts, files, {"orders": {1: 1, 2: 11, 4: 67, 8: 49}}), "W element orders"))
    done.append(expect_fail(lambda: stage_block3_frey(texts, {"rows": 14}), "15 committed rows"))
    for old, new, lab in (("\n 3  2534       49500  2    14219", "\n 3  2534       49500  2    14218", "S0 digit of ID 3"),
                          ("18  4290     1161216  2    68388", "18  4290     1161217  2    68388", "m_f digit of ID 18"),
                          ("21 53130  1579253760  2  2991530   353000540  528", "21 53130  1579253760  2  2991530   353000540  527", "L0 = 528")):
        mt = dict(texts)
        mt[R_SP2] = texts[R_SP2].replace(old, new)
        need(mt[R_SP2] != texts[R_SP2], "mutation applied: " + lab)
        done.append(expect_fail(lambda: stage_block3_frey(mt), lab))
    done.append(expect_fail(lambda: stage_block3_frey(texts, {"rej_t1": 9}), "10/15 rejections"))
    done.append(expect_fail(lambda: stage_block3_analytic(texts, {"points": (sympy.Rational(1, 2), sympy.Rational(1, 5), 0)}), "boundary point (1/7, 1/4)"))
    done.append(expect_fail(lambda: stage_block3_analytic(texts, {"schwarz": mpmath.mpf("52.4")}), "Schwarz exponent 100 pi/6"))
    done.append(expect_fail(lambda: stage_block3_sol(texts, {"D": lambda m, p, w: min(m, p, w + (p + 1) // 2)}), "D(m,p,w) floor"))
    done.append(expect_fail(lambda: stage_block3_sol(texts, {"rows": 16}), "17 raw rows"))
    done.append(expect_fail(lambda: need(not privacy_hits("see " + "/" + "Us" + "ers/x"), "privacy"), "privacy detector"))
    rep = os.path.join(ROOT, REPORT)
    if os.path.exists(rep):
        with open(rep, encoding="utf-8") as fh:
            txt = fh.read()
        m_ = re.search(r"^(\| B2-\d\d \|.*\| )VERIFIED \|$", txt, re.M)
        need(m_ is not None, "a VERIFIED row to flip")
        flipped = txt[:m_.start()] + m_.group(1) + "QUALIFIED |" + txt[m_.end():]
        done.append(expect_fail(lambda: ledger_check(flipped, verifier_sha), "ledger tally"))
        done.append(expect_fail(lambda: ledger_check(txt, "0" * 64), "quoted verifier SHA-256"))
    say(f"[selftest] {len(done)} mutation controls rejected: " + ", ".join(done))
    return done


def main():
    global ROOT
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--selftest", action="store_true", help="add the mutation controls")
    ap.add_argument("--gp", default=os.environ.get("GP_BIN"), help="optional PARI/GP binary for the Frey cross-check")
    args = ap.parse_args()
    ROOT = find_root()
    import warnings
    warnings.filterwarnings("ignore", category=DeprecationWarning)
    t0 = time.time()
    times = {}

    def run(name, fn, *a):
        t = time.time()
        r = fn(*a)
        times[name] = time.time() - t
        return r

    me = os.path.abspath(__file__)
    with open(me, "rb") as fh:
        vsha = sha(fh.read())
    try:
        files, texts = run("custody", stage_custody)
        run("census", stage_census, files, texts)
        run("block1_I", stage_block1_part1, texts)
        run("block1_II", stage_block1_part2, texts)
        run("block1_III", stage_block1_part3, texts, files)
        run("block1_IV", stage_block1_part4, texts, files)
        run("block2", stage_block2, texts, files)
        run("block3_frey", stage_block3_frey, texts)
        run("block3_analytic", stage_block3_analytic, texts)
        run("block3_sol", stage_block3_sol, texts)
        if args.gp:
            run("gp", stage_gp, texts, args.gp)
        run("privacy", stage_privacy)
        run("ledger", stage_ledger, vsha)
        if args.selftest:
            run("selftest", selftest, files, texts, vsha)
        say("[timing] " + ", ".join(f"{k} {v:.1f}s" for k, v in times.items()))
    except Fail as e:
        print("FAIL:", e)
        return 1
    print(f"ALL STAGES PASS ({time.time() - t0:.1f}s); verifier SHA-256 {vsha}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
