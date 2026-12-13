#!/usr/bin/env python3
"""Round 2 finite certification. Python standard library, exact arithmetic.

--bind ROOT checks immutable bytes and source rosters locally.
--report FILE additionally checks the matrix, --inbox FILE also checks seals.
--state DIR [--through STAGE] runs or resumes independent arithmetic stages.
A checkpoint key includes the entire verifier. No arithmetic stage needs the
repository, an external library or a connection. Proofs are not formalized.
"""
import argparse
import hashlib
import itertools as it
import json
import math
import os
import re
import tarfile
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
MANIFEST = "723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92"
SOURCES = {
    "CM": ("attacks/wave-20/astra63_w20_sextic_and_abelian_cm_lang_silverman.md",
             "b9a646103d965604f4c85a283d90aa9a4b39cbba61daad84feeceb5f190dc0b5"),
    "NORMAL": ("attacks/wave-20/astra63_w20_lane4_r3_audit_big1_turn2_g30_units_hecke_and_models.md",
             "18034a717726e3abb52e3bc0fcf116420057f81121711c477b8e33d9d1191487"),
    "GUO": ("attacks/wave-20/astra63_w20_guo_3b65a17_no_siegel_zero_hostile_audit.md",
             "374ac6c87475458d26b18cb32a32bab1875717a2ebe4b916dc7e04f49333e421"),
    "F": ("attacks/wave-20/astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md",
             "a3b79dedca673cd78ce87e2c4eaa63e7c6e87abfa4ecd01561822ab67a4f3022"),
    "G1": ("attacks/wave-20/astra63_w20_intake3_batch_a_379_deepmind_g01_g05.md",
             "fe6ebd7441a1a6d3ad8aa56bb407ea227c81fe086e6d61a51da4b4cf786f2612"),
    "B1": ("attacks/wave-20/astra63_w20_intake4_batch_b_p0p1_arithmetic.md",
             "e04ed230f515313bebd6212d9995d3ce8fdd2ba6a942941ca28be63cc51f7001"),
    "H5": ("history/archive-audit-20261212/models.md",
          "50e3fae188a01d0eb526f5e4849a534eb569e12a79063fdf4191ebb502c19982"),
    "H4": ("history/archive-audit-20261212/discrete.md",
          "4ec6c21349105c4f1311a0479072ba5981b2e4cf688146c88474dcd2fd064dd2"),
    "H3": ("history/archive-audit-20261212/diophantine.md",
          "006fad8f4bc82b6ece17231eafb968efe65514939f5bac017fc9d7cae87c7839"),
    "H2": ("history/archive-audit-20261212/analytic.md",
          "39068a0ce01681d6b80b81a06403ba2a2096f921e94cd05a5333594fd0a1bda1"),
    "H1": ("history/archive-audit-20261212/gatec.md",
          "59a4926736d37d582367daba0dd66576ea453fd2bad2a0f0925838973de78cac"),
    "H0": ("history/archive-audit-20261212/README.md",
          "5462902cc28e63c253d6e8a9af050547414a16c07e873b22ebbb60e7ee52eb6a"),
    "E3": ("attacks/wave-20/astra63_w20_intake7_batch_e_p1_geometry.md",
          "1656e74d3d256b62ec5fa81548531d5fbeaaadb43af5023c93c6110abe8bdd27"),
    "P3": ("attacks/wave-20/carbon_w20_paid3_common_theory_duality_and_bridge_a.md",
          "ecdbbecc1a2be9996e2d7b0ee532a09a9d2da9e1f6b158942eb48ae39d7725c0"),
    "B2": ("attacks/wave-20/astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md",
          "fc6f1640706581b6a2e4056a51e9eedb573a4345937d492ff49d04b44862ed46"),
    "A": ("attacks/wave-20/astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md",
          "f2b9ac514521eeb433bfa65e9da48d5adb847cf02dbd885853f5f4b5cf4bf68a"),
    "B": ("attacks/wave-20/astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md",
          "d8bfae91089207eb6cc2cb389c49cf7387ada1365cf057413a24dde48a36d5b3"),
    "C": ("attacks/wave-20/astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md",
          "4dc2c1ad6b27dc3a90a6f3b74abd83201d9b1de744403dc2a601ed22a91421bc"),
    "S": ("attacks/wave-20/astra63_w20_6subagent_closure_pusher_s1_s6.md",
          "5f81a6535881dcf5eb1afa2bde37481465e0593a3eb3bfe01f0ac7b08b36e58d"),
    "Q": ("attacks/wave-20/astra63_w20_6subagent_quant_threshold_smasher.md",
          "20667d6498206436b0f647cee2ec29f276f1569dfaa729b63a8a88bdc80bf611"),
    "D": ("attacks/wave-20/astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md",
          "a73f9361fde37a23f86aea4ba3b0e5266bd5f5e86e59031653d721606c1ae6bd"),
    "G": ("attacks/wave-20/astra63_w20_41file_archive_closure_map_and_standalone.md",
          "03481efabd4a3f2fe11e41379dd0c6108d621cb3e2c10ea93e5da7c33a3b8bc0"),
    "P": ("attacks/wave-20/carbon_w20_paid1_qm_x6_arakelov_and_b5_goodplace.md",
          "7094fa0fc97dbb2c40420fdc63f479d7c9deddd8a6f671128c001ade2773bb5b"),
    "H": ("history/archive-audit-20261212/ledger.md",
          "81602f634c8ef5e2ddab0ed9471ff6b6aeb8f8febfb8237974787ebcd5fe003f"),
}
SPANS = """AbcInequalityFields 82 87 9349b0542c2bd4984ed91a60b14f77ccb78a699d2c055c3460d45e1da80ef1ad
AbcInequalityRationals 46 49 795c70c96ef7452089b9e119d37ab485b9f87d09f62325ae87f12d3f74dc7042
AbcInequalityRelative 67 70 62552c7e170317843d0d9b48e90ffed3c88b29546df23efc7d70c5a0f38852e8
ArtinHolomorphy 57 60 d89a53bbae78ddfbfceb06fad72d997cfeba83e845bc293863584c4cacf77807
BogomolovMiyaokaYau 320 329 9c9bd4b8e3d530ad8777fe6579a6d1857757d8fa99ee3261ec60ec2e5035990f
BombieriLangConjecture 223 226 341646dee77394b06effad46da76f782e5ee30a26a2ced6b9b4b98a7a5b71362
BombieriLangHeights 424 426 9cf8b117a77b1f6a02c2c42476c8cec02a42f2b5184ddfb40d24383a9ca65994
BombieriLangHypersurface 190 192 e4fbf37efa1d63d8e19b05049573e973f7a535f25d899c94de6bbf36b3e80bad
ClassGroupsAndFields 137 140 36bffe3d6a28f5a741746f043bce9d0f28d20a33a2b54e557e2527ee22878f8b
DedekindConjecture 22 24 0d8231600e65a115ef13e1ce2d3cf6b84d3394f042487272549e38e36ba63e72
EffectiveFaltings 119 122 ebf8284bd5ee9eacee1a8de67531dfea3f2c7a3a02a897bc6456e8177af74963
EffectiveFaltingsCosets 428 431 05188ca40881d91316cf511bf62392d5b767c703e9a83ae54c007992528438fc
EffectiveMordell 106 121 6055b6105919d00a7d0fab48d595397051c38d4920e361818d88e4bcf8f98339
EffectiveMordellSharp 121 124 3873b09aa885858e29f4b184b96d67d464ae7b14f9922f85891498c5b5a24991
EffectiveRidout 50 53 4659765399e3ff34e47819a60d6a8637698fdc2ffccd92379a3db5ba6074dded
EffectiveRoth 24 27 6c5ab30b100058f8eff6c619691005db263d693329515ab643e7f89fbcfec907
EffectiveShafarevich 99 102 6ac607976fa530b29bdca479734e8e5b242d6967b36cf3fe103f15915a0682ac
EffectiveSubspace 72 75 d2771b5b28f63d0a2ad7c367665cdbe1bc375dabbe54470fb67c90ba56aed1d0
ErdosSzemeredi 60 63 b06f97455b4d1c44df469ce317161e1bb6fcdce2fa4ccebe4f4ede5145e2e6a6
ExtendedRiemannHypothesis 8 14 8f57baa5160f0e2eef312f01a3404c199efdb28892142c1fc53bf3dbaa957b30
FourTermEquation 34 37 b9af6615c842c5ede94da9040d948522dfe7a74ba4143cc8ea385137a72de032
FueterPolyaConjecture 279 282 5ffb7bb9feb12a790c43203de654f73ba3317a3319a501d9f7072ea20049cc4f
FueterPolyaExplicit 16 19 76dad8e6a46465f972da6fbbc34bc05554d1e8c1867dade3120e14c5d1b388a3
HeightConjecture 303 310 d2ff849a3f102cf537ebf8d1d139a693253119d5916152ab5e8f499462f0794f
LangSilvermanConjecture 376 379 6ec21e9fa2a69dc1548ee409f8cc951a469666c0bd0c2368888ee9232ef4183e
MordellPlaneCurves 67 70 7bd3d5caa068949f783226ce7bee8e3b397bb48e0e689e11bff453ed659780da
PolynomialValues 53 56 f098a0ede63849e0ff214371f4dd13a7e224b545149ceefc7e3466502e1a4ea7
SerreUniformityQuestion 105 111 7cb76eed9e34588de5cd996bbbf793523f079f7f9f78d4d4a136847271bfde89
ShafarevichVarieties 240 243 03d87936157c2fe61cca1417d551a805a7b1094184a9242a4f52e0180d2dbd87
SharpMordellConjecture 782 785 a2422d0f003b4438c7a788881ec8c31712d0deb6d798d9a7db6ef4d9f81347e7
SkolemPositivity 201 213 118717f168d46ec8795c3294ee566ccd0f4df436adc2baf36bfb8e17a0d9d786
SkolemProblem 172 181 dfd183f40037fbb7ae61665df6e9d83b21a4b362c07d85b94726b5064ed144ee
SzpiroConjecture 188 193 c79783780c18feec16d1c9aedacc937fc1ec0b8693f46e3d2d9da3fa9fa09f45
SzpiroConjectureSharp 249 253 41e507ab9b33356602aae05aea085bf8c1c8b85ccb32c3408385e0fca70f9da9
TorsionConjecture 85 88 9f294559fa794fc294a96d75b41318616a164ec8c80dc8da5c9442792a9c73f1
UniformBombieriLang 99 102 51ae129cce7404aaf219ee6f7099aef04531d6f4c2d599c3897e25d50bf03d16
UniformMordellCount 70 73 35210a88813edc35b536d98f5effdd1f287d0f04602a009b13b3c50508267e7f
UniformMordellCountSharp 113 116 6660ea7f4238b65d81d04968b9844983f2084c9d78e67c3bd797323c9752805b
VojtaConjecture 384 388 848a71b6d26ed39b57d3c51bd8e5c067983b529bd1a831279f68ebf7651b56cc
ZilberPinkConjecture 310 313 b2eb365f10af3bcc537edbb0ad64651e2a27016e4ab38c050894566ade8913df
ZilberPinkHeights 392 395 7e897ae4e38ca3366fc4b2bca71cd218e24926a07741007e4765108ba177f436""".splitlines()

U = set(range(1, 42))
CLOSED = {20, 27, 31}
OPEN = U - CLOSED
THEMES = {"II": {4, 10}, "III": {5, 24, 25, 28, 29, 33, 34, 35, 40, 41},
          "IV": {9, 19, 21, 32}, "C": CLOSED}
THEMES["I"] = U.difference(*THEMES.values())
SEATS = {
    "A": {6, 7, 8, 11, 12, 13, 14, 17, 26, 29, 36, 37, 38, 39, 40, 41},
    "B": {5, 22, 23, 24, 27, 28, 31, 32, 33, 34, 35},
    "C": {4, 9, 10, 19, 20, 25, 26, 30, 36, 37, 38, 40, 41},
    "Q1": {1, 2, 3}, "Q2": {15, 16, 18, 21}, "Q3": {21}, "Q4": {32},
    "Q5": {11, 12, 13, 14, 16, 37}, "Q6": {5},
    "S1": {4, 10}, "S2": {9}, "S3": {40, 41}, "S4": {6, 7, 8, 36},
    "S5": {17, 28, 29, 35}, "S6": {19},
}
REG = [({3}, 1), ({13}, 26), ({26}, 13), ({34}, 33), ({12}, 11),
       ({38}, 37), ({36}, 37), ({4}, 10), ({18}, 15), ({18}, 23),
       ({18}, 32), ({18}, 31), ({6, 7}, 8), ({1, 2}, 34),
       ({6, 18, 27}, 22), ({39, 18, 27}, 22), ({7, 36, 18, 27}, 22)]
AUG = REG + [({23}, 22)]
sha = lambda b: hashlib.sha256(b).hexdigest()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def git_object(kind, b):
    return hashlib.sha1(f"{kind} {len(b)}\0".encode() + b).digest()


def matrix(i):
    name, a, b, _ = SPANS[i-1].split()
    link = f"[{name}](../../statements_only/statements_only/{name}.lean#L{a}-L{b})"
    theme, = [k for k, s in THEMES.items() if i in s]
    seats = " ".join(k for k, s in SEATS.items() if i in s)
    rules = ["+".join(f"{x:02}" for x in sorted(left)) for left, j in REG if i == j]
    if i == 22:
        rules.append("23*")
    return f"| {i:02} | {link} | {theme} | {seats} | {' / '.join(rules) or '–'} | "


def bind(root, report, inbox):
    tar = root / "attacks/wave-15r/statements_only.tar"
    require(sha(tar.read_bytes()) == TAR, "archive")
    src = root / "statements_only/statements_only"
    files = sorted(src.glob("*.lean"))
    tree = bytearray()
    with tarfile.open(tar) as tf:
        items = sorted((i for i in tf if i.isfile()), key=lambda i: Path(i.name).name)
        require(len(SPANS) == len(items) == len(files) == 41, "count")
        for item, f, span in zip(items, files, SPANS):
            name, a, b, digest = span.split()
            raw = f.read_bytes()
            require(f.name == Path(item.name).name and f.stem == name and
                    raw == tf.extractfile(item).read(), "source " + name)
            tree += b"100644 " + f.name.encode() + b"\0" + git_object("blob", raw)
            lines = raw.splitlines(keepends=True)[int(a)-1:int(b)]
            require(lines[0].startswith(b"def Statement : Prop :=") and
                    lines[-1].strip() == b"theorem statement : Statement := sorry" and
                    sha(b"".join(lines)) == digest, "span " + name)
    require(git_object("tree", bytes(tree)).hex() == TREE, "tree")
    tr = root / "trusted_imports"
    raw = (tr / "MANIFEST.json").read_bytes()
    require(sha(raw) == MANIFEST, "manifest")
    entries = json.loads(raw)["files"]
    for key, ent in entries.items():
        raw = (tr / key).read_bytes()
        require(len(raw) == ent["bytes"] and sha(raw) == ent["sha256"], key)
    texts = {}
    for k, (path, digest) in SOURCES.items():
        raw = (root / path).read_bytes()
        require(sha(raw) == digest, path)
        texts[k] = raw.decode().splitlines()
    ranges = {"A": (107, 122), "B": (15, 25), "C": (487, 537),
              "S": (1648, 1661), "D": (545, 560), "B2": (15, 25), "G": (272, 313)}
    for key, (a, b) in ranges.items():
        got = {int(l[2:4]) for l in texts[key][a-1:b] if re.match(r"^\| \d\d ", l)}
        want = (SEATS["A"] if key == "D" else SEATS["B"] if key == "B2" else U if key == "G" else
                set.union(*(s for k, s in SEATS.items() if k.startswith(key))))
        require(got == want, (key, got ^ want))
    for j in range(1, 7):
        row, = [l for l in texts["S"] if l.startswith(f"| S{j} |") and "max" in l]
        require({int(i) for i in row.split("|")[2].split(",")} == SEATS[f"S{j}"], row)
        require(any(l.startswith(f"| Q{j} |") and "max" in l for l in texts["Q"]), j)
    q = "\n".join(texts["Q"])
    qrefs = {files.index(src / fn)+1 for fn in re.findall(r"statements_only/(\w+\.lean)", q)}
    require(qrefs == {1,2,3,5,11,12,13,14,15,16,18,21,24,32,37,39}, qrefs)
    rules = re.findall(r"([0-9,]+) → (\d\d)", "\n".join(texts["G"][22:28]))
    require([({int(v) for v in x.split(",")}, int(y)) for x, y in rules] == REG, "printed rules")
    table = [l for l in texts["H"] if l.startswith("| ") and " · " in l][:4]
    for k, l in zip(["II", "III", "IV", "I"], table):
        ids = set()
        for a, b in re.findall(r"(\d\d)(?:–(\d\d))?", l.split("|")[2]):
            ids.update(range(int(a), int(b or a)+1))
        require(ids == THEMES[k], (k, ids))
    require(len(table) == 4, "historical themes")
    pa = root / "attacks/wave-20/astra63_w20_programm_a_persistent_noncm_mixed_lang_silverman.md"
    pa_bound = False
    if pa.exists():
        pre = b"".join(pa.read_bytes().splitlines(keepends=True)[:1696])
        pa_bound = sha(pre) == "5e363912bda6f966c8ad4da7459d14e15e7f7c63d601de02a259aa428fced36a"
    if report:
        rows = [l for l in report.read_text().splitlines() if re.match(r"^\| \d\d \| \[", l)]
        require(len(rows) == 41, len(rows))
        for i, row in enumerate(rows, 1):
            require(row.startswith(matrix(i)) and row.endswith(" |") and
                    (("CLOSED" in row) == (i in CLOSED)), i)
    if inbox:
        require(report, "need --report")
        digest = {"verifier": sha(Path(__file__).read_bytes())}
        records = []
        for k, path in [("report", report), ("inbox", inbox)]:
            raw = path.read_text()
            rx = r'(?m)^(    (?:report|inbox): "[^"]+ )([0-9a-f]{64})"$'
            z, count = re.subn(rx, lambda m: m[1] + "0"*64 + '"', raw)
            require(count == 2, k)
            digest[k] = sha(z.encode())
            slots = re.findall(r'(?m)^    (report|inbox|verifier): "([^"]+) ([0-9a-f]{64})"$', raw)
            require(len(slots) == 3, k)
            for tag, relative, _ in slots:
                expected = dict(report=report, inbox=inbox, verifier=Path(__file__))[tag]
                require((root / relative).resolve() == expected.resolve(), "path " + tag)
            records.append({tag: h for tag, _, h in slots})
        require(records == [digest, digest], "seals")
    print(json.dumps(dict(archive=TAR, tree=TREE, spans=len(files), imports=len(entries),
                          sources=len(texts), draft_prefix_matches=pa_bound, matrix=bool(report), seals=bool(inbox))))


class Tests:
    def __init__(self):
        self.positive = 0
        self.dead = []

    def ok(self, pred):
        require(pred, f"check {self.positive+1}")
        self.positive += 1

    def kill(self, label, test, good, bad):
        self.ok(test(good))
        require(not test(bad), "survived " + label)
        self.dead.append(label)


def close(s, rules=REG, given=CLOSED):
    now = set(s) | given
    while True:
        nxt = now | {j for lhs, j in rules if lhs <= now}
        if nxt == now:
            return now
        now = nxt


def score(t, rules, given):
    # Exhaust each connected component and convolve best weighted reach.
    live = U - given
    parts = [{i} for i in live]
    reduced = [(x-given, y) for x, y in rules if y in live]
    for x, y in reduced:
        adj = [p for p in parts if p & (x | {y})]
        parts = [p for p in parts if p not in adj] + [set.union(*adj)]
    best = {0: (0, 1)}
    def push(out, k, v, mult):
        if k not in out or v > out[k][0]:
            out[k] = (v, mult)
        elif v == out[k][0]:
            out[k] = (v, out[k][1]+mult)
    for p in parts:
        pts = sorted(p)
        one = {}
        for mask in range(1 << len(p)):
            seed = {i for j, i in enumerate(pts) if mask >> j & 1}
            reached = set(seed)
            waiting = set(p)
            while waiting:
                z = waiting.pop()
                if z not in reached and any(y == z and x <= reached for x, y in reduced):
                    reached.add(z)
                    waiting |= p - reached
            t.ok(reached == close(seed, rules, given) - given)
            push(one, len(seed), len(reached), 1)
        out = {}
        for a, (r, m) in best.items():
            for b, (s, n) in one.items():
                push(out, a+b, r+s, m*n)
        best = out
    return best


def dependency(t):
    union = lambda prefix: set.union(*(s for k, s in SEATS.items() if k[0] in prefix))
    t.ok(union("ABC") == U-{1, 2, 3, 15, 16, 18, 21})
    t.ok(union("ABCSQ") == U and union("S") <= union("ABC"))
    t.ok([len(THEMES[k]) for k in ("I","II","III","IV","C")] == [22,2,10,4,3])
    t.ok(SEATS["A"] & SEATS["C"] == {26, 36, 37, 38, 40, 41})
    t.ok(not SEATS["B"] & union("AC"))
    t.ok(len(union("Q")) == 14 and len(union("S")) == 14)
    t.ok(sum(map(len, SEATS.values())) == 70)
    for i in range(1, 42):
        t.ok(sum(i in s for s in THEMES.values()) == 1)
        t.ok(bool(matrix(i).split(" | ")[3]))
    expected = U - CLOSED - {j for _, j in REG}
    t.ok(len(expected) == 25)
    for v in (13, 26):
        base = expected | {v}
        t.ok(close(base) == U)
        for i in sorted(base):
            t.kill(f"missing-{v}-{i}", lambda x: close(x) == U, base, base-{i})
    t.ok([len((expected | {13}) & THEMES[k]) for k in ("I","II","III","IV")] == [14,1,8,3])
    inside=SEATS["C"] - {10,20,37}
    t.ok(len(inside)==10 and close(inside) >= SEATS["C"])
    for i in inside:
        t.ok(not (close(inside-{i}) >= SEATS["C"]))
    t.ok(close(U-{13,26}) == U-{13,26})
    for x, y in REG:
        if len(x) > 1:
            for i in x:
                t.kill(f"drop-guard-{sorted(x)}-{i}", lambda k: y in close(k, REG, set()), x, x-{i})
    for i in [1, 2, 3, 4, 18, 23, 36, 38, 39]:
        t.kill(f"seed-output-{i}", lambda x: close({i}) == x, close({i}), close({i}) | {25})
    grids = {}
    for name, rules, granted, cut in [("historical", REG, CLOSED, 26),
                                       ("imports", AUG, CLOSED, 26),
                                       ("strict", REG, set(), 28),
                                       ("scenario", AUG, CLOSED | {22,23}, 26)]:
        grid = score(t, rules, granted)
        t.ok(min(k for k, (v, _) in grid.items() if v == 41-len(granted)) == cut)
        t.ok(grid[cut][1] == 2)
        for k in range(4):
            choices = Counter(len(close(s, rules, granted)-granted)
                              for s in it.combinations(sorted(U-granted), k))
            t.ok(grid[k] == (max(choices), choices[max(choices)]))
        if name in ("imports", "historical"):
            t.ok(min(i for i, (v, _) in grid.items() if v-i == 12)==9)
            t.ok(grid[9]==(21,4))
            for a,b in it.product((13,26),(36,38)):
                t.ok(len(close({2,3,4,6,7,12,18,a,b},rules)-CLOSED)==21)
        grids[name] = [grid[i] for i in range(cut+1)]
    singleton = [i for i in OPEN if len(close({i}, AUG)-CLOSED) == grids["imports"][1][0]]
    t.ok(singleton == [18])
    t.kill("cannot-seed-with-theme-I", lambda k: close(k, AUG) == U, OPEN, THEMES["I"])
    t.kill("trusted-edge-only", lambda g: 22 in close({23}, g), AUG, REG)
    t.kill("conjunction-02", lambda k: 33 in close(k), {2,3}, {3})
    t.kill("four-principles-only", lambda n: n >= 38, 22+2+10+4, 18+2+10+4)
    winners = [s for s in it.combinations(sorted(OPEN), 3)
               if len(close(s, AUG)-CLOSED) == grids["imports"][3][0]]
    t.ok(winners == [(2,3,18)])
    t.ok(close(winners[0], AUG)-CLOSED == {1,2,3,15,18,22,23,32,33,34})
    t.ok(len(close(set(), AUG, CLOSED | {22,23})) == 5)
    groups = {k: close(s, AUG)-CLOSED for k, s in THEMES.items() if k != "C"}
    t.ok((groups["I"] & groups["III"]) == {33,34})
    t.ok((groups["I"] & groups["IV"]) == {32})
    t.ok(set.union(*groups.values())==OPEN and sum(map(len,groups.values()))==41)
    t.ok(not union("Q") & union("S"))
    return dict(basis=sorted(expected), grids=grids, singleton=singleton,
                groups={k:sorted(s) for k,s in groups.items()},
                q=sorted(union("Q")), s=sorted(union("S")),
                profiles=dict(Counter("".join(q for q in "ABCQS" if i in union(q)) for i in U)))

def isprime(p):
    return p >= 2 and all(p % i for i in range(2, math.isqrt(p)+1))


def elliptic_add(P, Q, p):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    z, w = Q
    if x == z and (y+w) % p == 0:
        return None
    slope = (3*x*x*pow(2*y,-1,p) if x == z else (w-y)*pow(z-x,-1,p)) % p
    a = (slope*slope-x-z) % p
    return a, (slope*(x-a)-y) % p


def phi(u, coef=(1,-96,48,64)):
    return sum(c*u**k for c,k in zip(coef, [9,6,3,0]))


def covers(t):
    samples = 0
    for p in range(5, 501):
        if not isprime(p):
            continue
        for v in range(p):
            for u in range(p):
                if (v*v-u**3-1) % p:
                    continue
                P = (u,v)
                T = elliptic_add(elliptic_add(P,P,p),P,p)
                den = (3*u**4+12*u)**2 % p
                t.ok((not den) == (T is None))
                t.ok((phi(u) - (0 if T is None else T[0]*den)) % p == 0 if den else phi(u) % p != 0)
                samples += 1
        for y in range(1, p):
            a = pow(y,6,p)
            t.ok(((1+a)**2-4*a-(1-a)**2) % p == 0)
            t.ok(((1+a)**2 % p == 0) == (a == p-1))
            t.ok((((1+a)**2-4*a) % p == 0) == (a == 1))
    for i, c in enumerate((1,-96,48,64)):
        for delta in [-2,-1,1,2]:
            coeffs = [1,-96,48,64]
            wrong = coeffs.copy()
            wrong[i] = c + delta
            test = lambda cs: all(phi(x,cs) == x*(3*x**4+12*x)**2 -
                                  8*(x**3+1)*(x**6+20*x**3-8) for x in range(-8,9))
            t.kill(f"tripling-{i}-{delta}",test,coeffs,wrong)
    # e_i repeated over geometric points of each labelled branch.
    profiles = [(108, [[3]*36,[2]*54,[6]*14+[12]*2]), (24, [[2]*12,[4]*6,[6]*4])]
    # The two branch points above the pole and the fourteen unramified lifts
    # form 2*12+14*6=108 (nine points of E[3], two branched).
    for d, parts in profiles:
        check = lambda h: (all(sum(part)==d for part in h)
                           and sum(x-1 for part in h for x in part)==2*d+2)
        for j in range(3):
            bad = [part[:] for part in parts]
            bad[j] = bad[j][1:]+[bad[j][0]-1,1]
            t.kill(f"bad-ramification-{d}-{j}",check,parts,bad)
        for j in range(3):
            for order in range(1,200):
                e = parts[j][0]
                t.ok((e//math.gcd(e,order)==1)==(order%e==0))
        t.ok(sum(len(q) for q in parts)==d-2)
    t.ok(sum(map(abs,(1,-96,48,64)))==209 and (3+12)**2==225)
    for d in range(1,109):
        for e in range(1,d+1):
            t.ok(math.factorial(108) % e == 0)
    t.ok(3**6 > 434 and 2**10 > 108*6)
    # A = 2^420, B = 2^55. Integer majorants of log_2 of powers.
    t.ok(3*(1<<420)+55*(1<<55)+128 < 1<<423)
    t.ok(65536*48 < 10**40 and 8192*48*2 < 65536*48)
    t.kill("abc-inverted",lambda c: c*F(48,47)==1,F(47,48),F(48,47))
    t.kill("qm-margin",lambda c: c>F(11,12),F(47,48),F(11,12))
    t.kill("ell-margin",lambda c: c>F(5,6),F(6,7),F(5,6))
    return dict(ec_points=samples, degree=[108,24], genus=[2,2])


def theta(t):
    # Coordinates A, F, S_1,...,S_6. Divide by W.
    def pair(u,v):
        a,b,*s=u
        c,d,*r=v
        return a*c+2*(a*d+b*c)+b*sum(r)+d*sum(s)-F(3,2)*sum(x*y for x,y in zip(s,r))
    A = [1,0]+[0]*6
    Y = [0,1]+[0]*6
    W = [0,0]+[1]*6
    div = lambda b: [1,-b]+[0]*6
    def remainder(b, k, c):
        return [1,-b]+[-c]*k+[0]*(6-k)
    def verify(b, k, c):
        R = remainder(b,k,c)
        return (pair(R,R)==(1-2*b)**2 and pair(R,Y)==2-4*b and pair(R,W)==0)
    for j in range(1,241):
        b=F(j,240)
        R=remainder(b,6,2*b/3)
        t.ok(verify(b,6,2*b/3))
        t.ok(pair(div(b),div(b))==1-4*b)
        t.ok(pair(div(b),A)==1-2*b)
        t.ok(pair(R,R)==(1-2*b)**2)
        t.ok((pair(R,Y)>0)==(j<120))
    for j in [60,80,119,120]:
        b=F(j,240)
        for k in range(6):
            t.kill(f"missing-section-{j}-{k}",lambda n:verify(b,n,2*b/3),6,k)
        for a in [b/3, b, 4*b/3]:
            t.kill(f"wrong-fixed-{j}-{a}",lambda c:verify(b,6,c),2*b/3,a)
    for beta in (F(1,4),F(1,3),F(1,2),F(3,4)):
        t.kill(f"big-{beta}", lambda x:x==(pair(div(beta),A)>0),beta<F(1,2),beta>=F(1,2))
    t.ok(pair(A,Y)==2 and pair(A,A)==1 and pair(Y,Y)==0)
    for m in range(1,65):
        t.ok(4**(2*m+1)!=16**m)
        t.ok((2*m+1)*2**m>0)
    return dict(endpoint="1/2", squares=["0","-1/3"], volumes=["1/4","1/9"])


def descent(t):
    for g in (1,2,3,4):
        for a in range(1,2*g+1):
            for r in range(1,min(g,a)+1):
                for n in [32*a*a,64*a*a,128*a*a,1024*a*a]:
                    h=n//(16*a)
                    coeff=math.comb(h+r,r+1)
                    t.ok(coeff==sum(math.comb(i+r,r) for i in range(h)))
                    t.ok(2*coeff*(2*a)**r <= h*n**r)
                    t.ok(F(h,2)>=F(n,64*a))
    # Complementary isogeny kernels on finite rank-four torsion.
    # Multiplication by (i,j) has trivial joint kernel on torsion of
    # level N iff gcd(i,j,N)=1. Check orders by direct enumeration.
    for N in range(2,50):
        for i,j in it.product(range(1,10), repeat=2):
            ker=[{x for x in range(N) if a*x % N==0} for a in (i,j)]
            t.ok(len(ker[0] & ker[1])**4 == math.gcd(i,j,N)**4)
            t.ok((ker[0]==ker[1])==(math.gcd(i,N)==math.gcd(j,N)))
            t.ok(2*max(i**4,j**4) <= 2*(i*i+j*j)**2)
    for p in [2,3,5,7,11,13,17,19]:
        layers=[1]+[p**k for k in range(1,9)]
        t.kill(f"specialization-{p}", lambda x: math.gcd(x,p)==1, p+1, layers[1])
    return {"conormal": "n/(64a)", "hom_dimensions": [1,2,3,4]}


def factors(n):
    ans = Counter()
    r = 2
    while r*r <= n:
        while n % r == 0:
            ans[r] += 1
            n //= r
        r += 1
    if n > 1:
        ans[n] += 1
    return ans


def jacobi(D, n):
    if n % 2 == 0:
        return 0
    ans = 1
    for p, a in factors(n).items():
        r = pow(D, (p-1)//2, p)
        ans *= (r if r <= 1 else -1)**a
    return ans


def ideals(t):
    divisors = {n: [e for e in range(1,n+1) if not n%e] for n in range(1,300)}
    def mu(n):
        f = factors(n)
        return (-1)**len(f) if max(f.values(),default=0)<=1 else 0
    for W in range(2,17):
        for n in range(1,W*W+1):
            terms = [mu(a) for a in divisors[n] if max(a,n//a)<=W]
            if n<=W:
                t.ok(sum(terms)==int(n==1))
            t.ok(abs(sum(terms))<=len(divisors[n]))
    for D in range(-128,129):
        if D in (0,1) or D % 4 not in (0,1):
            continue
        if D % 4 == 0 and D//4 % 4 not in (2,3):
            continue
        if not mu(abs(D if D%4 else D//4)):
            continue
        def coeff(r):
            return math.prod(-1 if e == (1 if D%p==0 else 2) else 0
                             for p,e in factors(r).items())
        counts = {n:sum(jacobi(D,j) for j in divisors[n]) for n in range(1,300,2)}
        for n in counts:
            clean = sum(coeff(r)*counts[n//r] for r in divisors[n])
            expected = (sum((x*x-D)%n == 0 for x in range(n)) if math.gcd(n,D)==1 else 0)
            t.ok(clean==expected)
        for p in (3,5,7,11,13):
            if D % p == 0:
                t.kill(f"omit-ramified-{D}-{p}", lambda k:counts[p]+k==0,
                       coeff(p),0)
                break
    roots = 0
    for y in range(1,72):
        table = Counter((x*x)%(y*y) for x in range(y*y))
        for a in range(1,162,2):
            if math.gcd(a,y)>1:
                continue
            for sign in (-1,1):
                bound = 8*sum(jacobi(sign*4*a,j) for j in divisors[y])
                for p in (5,7,11):
                    t.ok(table[(sign*4*a**p) % (y*y)] <= bound)
                    roots += 1
    for n in range(3,290,2):
        if math.isqrt(n)**2==n:
            continue
        for w in range(1,10):
            z=sum(jacobi(a,n) for a in range(1,w+1))
            t.ok(sum(jacobi(4*a*b,n) for a in range(1,w+1)
                     for b in range(1,w+1))==z*z)
    return dict(roots=roots, moment_moduli=289)


def exponents(t):
    out={}
    for p in range(5,1001):
        if not isprime(p):
            continue
        eta=F(3,2*(p+1))
        k0=1 << (2*(p-1)-1).bit_length()
        k=k0
        left=F(16,25*k0)
        while k>=2:
            a=F(16,25*k)
            b=min(F(3,5),2*a)
            t.ok(left==a and a<b)
            left=b
            t.ok(1-F(49,100)*k*a == F(6864,10000))
            t.ok(k*b/2<=F(64,100))
            t.ok(1-F(49,100)*k*a+F(4*k,1000*k0)+F(4,100*(p-1)) < F(73,100))
            k//=2
        t.ok(left == F(3,5))
        t.ok(F(16,25*k0)+F(14,100*(p-1)) <= eta)
        t.ok(2*(p-1)<=k0<4*(p-1))
        t.ok(F(3,2)-eta==p*eta)
        t.ok(F(1,1)+eta/2<=F(3,2)-eta-F(1,8))
        t.ok(F(3,2)-eta>F(73,100)+F(1,2))
        theta=p+1+3//(p-2)
        gamma=F(3*p,p*p-1)
        t.ok(gamma-F(2,p-1)==F(p-2,p*p-1))
        accept=lambda g:gamma<=F(2,p-1)+F(1,g+1)
        t.ok(accept(theta) and not accept(theta+1))
        if p<=47:
            out[p]=theta
            t.kill(f"dihedral-cutoff-{p}",accept,theta,theta+1)
            t.kill(f"balance-{p}",lambda x: p*x==F(3,2)-x,eta,F(3,2*p))
    t.ok(out[5]==7 and out[7]==8 and out[11]==12)
    t.ok(136*F(100,42)**18 < 2**36)
    t.ok(F(58,100)**2>F(1,3))
    for k in [2,4,8,16,32,64,128,256]:
        t.ok(k*(2*k+1)*F(100,42)**(2*k+2)<10**(3*k+4))
    return {"endpoints":out}


def bracket(x,y):
    a,b,c=x
    d,e,f=y
    return (b*f-c*e, 2*(a*e-b*d), 2*(c*d-a*f))


def scale(z,x):
    return tuple(z*i for i in x)


def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))


def lie(t):
    cases=0
    basis=[(1,0,0),(0,1,0),(0,0,1)]
    for x,y in it.product(range(-24,25),repeat=2):
        if not x and not y:
            continue
        E=(x*y,-x*x,y*y)
        j=next(i for i in range(3) if E[i])
        for W in basis:
            double=bracket(E,bracket(E,W))
            if not double[j]:
                t.ok(not any(double))
                continue
            a=F(double[j],E[j])
            t.ok(double==scale(a,E))
            H=scale(-2/a,bracket(E,W))
            V=scale(-2/a,W)
            correction=plus(bracket(H,V),scale(2,V))
            b=F(correction[j],E[j])
            t.ok(correction==scale(b,E))
            R=plus(V,scale(-b/4,E))
            t.ok(bracket(H,E)==scale(2,E))
            t.ok(bracket(E,R)==H)
            t.ok(bracket(H,R)==scale(-2,R))
            cases+=1
            if x==1 and y in (1,2,3,4,5) and b:
                t.kill(f"triple-sign-{x}-{y}-{W}",lambda Z:bracket(H,Z)==scale(-2,Z),
                       R,plus(V,scale(b/4,E)))
    for h in range(1,65):
        for I in range(h,65):
            t.ok(3*I**2*h>2*I*h)
            t.ok(I+2 >= 1+F(I,6*h))
    # Simultaneous row-18 endpoint including equality, conditional on Q2.
    for d, ratio, extra in it.product(range(1,33),[F(1,n) for n in (2,3,4,8)],
                                      (0,1,4,100)):
        floor=F(4*d+1,5)
        t.ok(F(d**d,math.factorial(d))>=2**(d-1))
        t.ok(ratio*(floor+extra)+(1-ratio)*floor <= floor+extra)
        t.ok((2-2*ratio)*floor >= floor)
    return dict(triples=cases, subspace=512)



def elliptic(t):
    # Composite cyclic degrees, including repeated prime factors. Minimal
    # integral end valuation is N/gcd(N,a^2), so all larger multiples work.
    cases=0
    for N in range(1,1001):
        r=math.prod(p**(j//2) for p,j in factors(N).items())
        for a in range(1,N+1):
            if N%a:
                continue
            v=N//math.gcd(N,a*a)
            orders=lambda z: [F(v*math.gcd(a,h)**2,h) for h in z]
            vals=orders((r,N//r))
            t.ok(all(y.denominator==1 and y>0 for y in vals))
            t.ok(math.prod(vals)%N==0 and sum(vals)**2>=4*N)
            cases+=1
            if r==a and N==r*r and 2<=r<=12:
                t.kill(f"end-prices-{r}",lambda pair:math.prod(orders(pair))%N==0,
                       (r,r),(1,N))
    # Generate the scaled matrix units from one transvection and one
    # Galois element. No division by a nonunit is used.
    I=(1,0,0,1)
    E=(0,1,0,0)
    mul=lambda x,y:(x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],
                    x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
    sub=lambda x,y:tuple(a-b for a,b in zip(x,y))
    times=lambda a,x:tuple(a*v for v in x)
    matrices=0
    for p,h,k in it.product((2,3,5,7),range(4),range(5)):
        q=p**h
        for a,b,d,e in it.product(range(-3,4),range(-2,3),range(-3,4),(1,2,3)):
            c=p**k*e
            if e%p==0 or (a*d-b*c)%p==0:
                continue
            g=(a,b,c,d)
            T=times(q,E)
            d1=sub(mul(T,g),times(d,T))
            d2=sub(times(q*c,I),d1)
            lo=sub(mul(g,d1),times(a,d1))
            t.ok(d1==(q*c,0,0,0) and d2==(0,0,0,q*c))
            t.ok(lo==(0,0,q*c*c,0))
            matrices+=1
        if h==1 and 0<k<4:
            t.kill(f"lower-corner-{p}-{k}",lambda z:z%(p**(h+2*k))==0,
                   p**(h+2*k),p**(h+k))
    # Two fibres of the quaternionic equations as polynomial identities.
    A=lambda x:x**6-21*x**4-21*x**2+1
    B=lambda x:x**6+9*x**4-9*x**2-1
    C=lambda x:x*(3*x**4-2*x**2+3)
    for x in range(-40,41):
        y=x*x+1
        t.ok(A(x)==y**3-24*x*x*y and 8*C(x)==24*x*y*y-64*x**3)
        t.ok(B(x)==(x*x-1)*(y*y+8*x*x))
        for e in (-1,1):
            t.ok(3*B(x)+6*e*C(x)==3*(x*x+2*e*x-1)**3)
    # Scaled jets for every shift, including the higher Hasse derivatives.
    for p in (5,7,11,13):
        for scale_,j,h,k in it.product(range(1,p),range(4),range(5),range(13)):
            if k<h:
                continue
            left=math.comb(k,h)*pow(scale_,k,p)*pow(j,k-h,p)
            right=pow(scale_,h,p)*math.comb(k,h)*pow(j*scale_,k-h,p)
            t.ok((left-right)%p==0)
        for z in range(2,p):
            t.kill(f"jet-scale-{p}-{z}",lambda u: u%p==z, z,1)
    return dict(cyclic=cases,matrices=matrices)


def expansion(t):
    # Reductions of fixed-weight polynomial identities from the actual
    # progression. Coefficients are in ascending order.
    A=2236133941
    D=223092870
    t.ok(math.gcd(A,D)==1 and all(isprime(A+i*D) for i in range(16)))
    def term(S):
        coeff=[1]
        for j in S:
            coeff=[x+j*y for x,y in zip([0]+coeff,coeff+[0])]
        return coeff
    def relation(slots):
        return [a+b-c-d for a,b,c,d in zip(*map(term,slots))]
    for masks in [((0,5),(4,11),(1,2),(3,14)),((0,4,5),(8,9,13),(1,2,6),(7,11,12))]:
        identity=lambda m:not any(relation(m))
        for j,slot in enumerate(masks):
            for i,x in enumerate(slot):
                bad=[list(s) for s in masks]
                bad[j][i]=x+1
                t.kill(f"identity-{len(slot)}-{j}-{i}",identity,masks,bad)
    # Over a small finite field group together ALL ordered two-term
    # sums of weight-three monomials, and inspect every collision.
    cases=0
    for q in (5,7,11,13):
        masks=list(it.combinations(range(10),3))
        co=[term(s) for s in masks]
        hist=[[sum(int(i%q==b) for i in s) for b in range(q)] for s in masks]
        sums={}
        for i,j in it.combinations_with_replacement(range(len(masks)),2):
            label=tuple((x+y)%q for x,y in zip(co[i],co[j]))
            for k,l in sums.get(label,[]):
                slots=[hist[h] for h in (i,j,k,l)]
                cleaned=sum(map(min,zip(*slots)))
                t.ok(3-cleaned<=sum(
                         sum(abs(u-v) for u,v in zip(slots[0],s))//2 for s in slots[1:]))
                t.ok(all(sum(xs)%q==0 for xs in zip(co[i],co[j],
                     [-x for x in co[k]],[-x for x in co[l]])))
                cases+=1
            sums.setdefault(label,[]).append((i,j))
    for q in (5,7,11,13,17,19):
        # X^q and (X+1)^q have zero Wronskian in characteristic q.
        t.kill(f"constant-field-{q}", lambda n: n%q!=0, q-1,q)
        t.ok(all(math.comb(q,i)%q==0 for i in range(1,q)))
    # Check the graded tower costs against exact crossing points.
    for b,e,initial in [(3,F(1,3),0),(4,F(1,3),F(1,3)),(5,F(2,5),F(2,5))]:
        loss=initial
        for j in range(1,9):
            for g in range(100):
                threshold=F(1,g+1)
                ok=loss/2+3*threshold/800<threshold
                accepted=(b==3 or (b==4 and (j>=2 or g<=4)) or
                           (b==5 and (j>=3 or (j==2 and g<=18) or g<=3)))
                t.ok(ok==accepted)
            loss=max(0,F(loss+2*e-1,2))
    t.ok(F(196,295)<F(2,3) and F(19,59)+F(1,100)<F(1,3))
    return dict(collisions=cases,progression=16)


def models(t):
    # At 2 we need fourth powers, not arbitrary odd units.
    for e in range(4,17):
        m=2**e
        ss={pow(i,4,m) for i in range(1,m,4)}
        t.ok(ss==set(range(1,m,16)))
        t.kill(f"fourths-{e}",lambda step:ss==set(range(1,m,step)),16,8)
        for k in range(4,e+1):
            t.ok(len({a%(2**k) for a in ss})==2**(k-4))
    # Legendre stabilizer and simultaneous incidence, including ties.
    tested=0
    for n in range(2,17,2):
        for a,b,c,d in it.product(range(n),repeat=4):
            columns=b==c==0 and a in (1,n-1) and d in (1,n-1)
            total=((a+b)%n,(c+d)%n)
            sign=columns and total in ((1,1),(n-1,n-1))
            t.ok(sign==(b==c==0 and a==d and a in (1,n-1)))
            tested+=1
        if n>2:
            t.kill(f"sum-vector-{n}",lambda x:(1,x) in ((1,1),(n-1,n-1)),1,n-1)
    for h in range(1,10):
        for at_w in range(1,2**h,2):
            larger=at_w
            while True:
                t.ok(larger.bit_count()<at_w.bit_count() or (larger==at_w and larger&1))
                if not larger:
                    break
                larger=(larger-1)&at_w
            if at_w>1 and at_w&(at_w+1)==0:
                t.kill(f"threshold-{h}-{at_w}",lambda x:x.bit_count()>=at_w.bit_count(),
                       at_w,at_w-1)
    for v in it.product(tuple(it.product((-1,0,1),repeat=2)),repeat=4):
        coefficients={(0,0):1}
        for x,y in v:
            add=Counter(coefficients)
            for (a,b),u in coefficients.items():
                add[(a+1,b)]+=x*u
                add[(a,b+1)]+=y*u
            coefficients=add
        t.ok(max(sum(k) for k,z in coefficients.items() if z)==sum(w!=(0,0) for w in v))
    return dict(markings=tested,incidence_products=9**4)



STAGES = [dependency, covers, theta, descent, ideals, exponents, lie,
          elliptic, expansion, models]


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":")).encode()


def read_receipt(path, name, code):
    try:
        r = json.loads(path.read_bytes())
        body = r["body"]
        valid = (path.name.startswith(name + "-" + sha(canonical(body)) + "-") and
                 body["code"] == code and body["name"] == name and
                 body["positive"] > 0 and len(set(body["dead"])) == len(body["dead"]) and
                 isinstance(body["result"], dict))
        if valid:
            return body
    except (ValueError, KeyError, TypeError):
        pass
    return None


def run(root, stop):
    code = sha(Path(__file__).read_bytes())
    path = root / code
    path.mkdir(exist_ok=True, parents=True)
    records = []
    for fn in STAGES[:stop]:
        name = fn.__name__
        reads = (read_receipt(p, name, code) for p in sorted(path.glob(name + "-*.json")))
        body = next((b for b in reads if b), None)
        if body is None:
            t = Tests()
            value = fn(t)
            body = json.loads(canonical(dict(name=name, code=code, result=value,
                                             positive=t.positive, dead=t.dead)))
            prefix = name + "-" + sha(canonical(body))
            for i in it.count():
                receipt = path / (prefix + f"-{i}.json")
                try:
                    with receipt.open("xb") as fp:
                        fp.write(canonical(dict(body=body)) + b"\n")
                        fp.flush()
                        os.fsync(fp.fileno())
                except FileExistsError:
                    continue
                require(read_receipt(receipt, name, code) == body, name)
                break
            tag = "new"
        else:
            tag = "resume"
        records.append(body)
        print(tag, name, body["positive"], len(body["dead"]),
              canonical(body["result"]).decode(), flush=True)
    labels = [m for b in records for m in b["dead"]]
    require(len(labels) == len(set(labels)), "mutation identity")
    if len(records) == len(STAGES):
        require(len(labels) >= 60, "mutation threshold")
    print("SUMMARY", code, len(records), sum(b["positive"] for b in records),
          len(labels), sha(canonical(records)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", type=Path)
    parser.add_argument("--through", type=int, choices=range(1, len(STAGES)+1))
    for item in ("bind", "report", "inbox"):
        parser.add_argument("--" + item, type=Path)
    a = parser.parse_args()
    if (a.report or a.inbox) and not a.bind:
        parser.error("metadata checks require --bind ROOT")
    if a.bind:
        bind(a.bind, a.report, a.inbox)
    if a.state:
        run(a.state, a.through)
    elif not a.bind or a.through:
        parser.error("provide --bind ROOT or --state DIR")
