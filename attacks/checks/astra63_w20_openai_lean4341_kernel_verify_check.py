#!/usr/bin/env python3
"""Wave 20 kernel receipts. Standard library only. Default mode is read-only and offline.

The saved receipts cover five of seven builds. A valid package is still PARTIAL.
--require-complete fails unless every requested build and query was verified.
--public downloads the pinned public input bytes for independent hash checking.
--flags lists the names and locations of the flagged ERH import registrations.
--direct-source reproduces the exact direct consumer from the pinned bridge blob.
--abc-source prints the compiled multiplier comparison. Neither option builds here.
"""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[2]
BASE = "7efd5b857201920bea363b1d218e09be281ae8ed"
BRIDGE_REV = "350a94cd751a0e71e9fb00e72c83886dcd5b0ed2"
BRIDGE_PATH = "history/external-mining-20261212/openai-20261212/check/ERHBridge.lean"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
TAR = "attacks/wave-15r/statements_only.tar"
REPORT = "attacks/wave-20/astra63_w20_openai_lean4341_kernel_verify_0a7d702.md"
CHECKER = "attacks/checks/astra63_w20_openai_lean4341_kernel_verify_check.py"
CARD = "wiki/inbox/20261213-053629_astra63-w20_openai-lean4341-kernel-verify_7006.md"
W8 = "DirectArrow_W8_ZP_Skolem_And_E09Conductor"
W20 = "DirectArrow_W20_ZP_OrbitPort_cghart"
TWIST = "OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement"
OAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"
ML = "d13f23b723b8a846827a245b89c10fc7d3f11612"
EXPECTED_TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
EXPECTED_ZETA = "c8c41167ef70155facaea65575cf4544e4107bc212580edba8a7b26680a0777e"
EXPECTED_BRIDGE = "cd5d3d91ce6e4694ca2a26a21827785298eb39e2f453de3da173d0cb8ab8a9bb"
EXPECTED_DIRECT = "9a12d5fc44c69a59e5ac7569c0e98bd91d24ce9a3b86fd5d9a9bcf958e1ac477"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ORDER = ["direct","effective","abc","vojta","zp","schanuel","port"]
TARGETS = {
    "erh": "OAI.NumberTheory.ExtendedRiemannHypothesis.Main",
    "formal": "OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures",
    "effective": "OAI.NumberTheory.ABC.Effective.Main",
    "abc": "OAI.NumberTheory.ABC.Main",
    "vojta": "OAI.NumberTheory.Vojta.Main",
    "zp": "OAI.AlgebraicGeometry.ZilberPink.EffectiveTheorems",
    "schanuel": "OAI.NumberTheory.Transcendence.Schanuel"
}
NAMES = {
    "direct": [
        "direct_erh",
        "OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine",
        "OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis",
        "OAI.NumberTheory.GRH.generalized_riemann_hypothesis",
        "OAI.NumberTheory.ERH.extended_riemann_hypothesis",
        "OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction",
        "OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction"
    ],
    "effective": [
        "OAI.NumberTheory.ABC.Effective.explicit_abc_bound",
        "OAI.NumberTheory.ABC.Effective.log_radical_bound",
        "OAI.NumberTheory.ABC.Effective.computable_optimal_search",
        "OAI.NumberTheory.ABC.Effective.effective_abc"
    ],
    "abc": [
        "OAI.NumberTheory.ABC.abc",
        "OAI.NumberTheory.ABC.abc.variants.lt_constant_mul",
        "OAI.NumberTheory.ABC.abc.variants.quality"
    ],
    "vojta": [
        "OAI.NumberTheory.Vojta.truncated_height_inequality",
        "OAI.NumberTheory.Vojta.height_bound_on_open",
        "OAI.NumberTheory.Vojta.strong_bombieri_lang"
    ],
    "zp": [
        "OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound",
        "OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing"
    ],
    "schanuel": [
        "OAI.NumberTheory.Transcendence.schanuel"
    ],
    "port": [
        "DirectArrowW20ZPOrbit.exists_isFrame_of_mem_hermitianDomain",
        "DirectArrowW20ZPOrbit.closed_arithmeticAction_mem",
        "DirectArrowW20ZPOrbit.isForm_cosetProd",
        "DirectArrowW20ZPOrbit.orbit_subvariety_of_closed",
        "DirectArrowW20ZPOrbit.orbit_subvariety_of_separating_model",
        "DirectArrowW20ZPOrbit.pure_orbit_subvariety_of_modelHeights",
        "DirectArrowW20ZPOrbit.pure_wellDefined_of_two_clauses",
        "DirectArrowW20ZPOrbit.pure_zilberPink_of_two_clauses",
        "DirectArrowW20ZPOrbit.mixedShimura_exists_isFrame_of_mem_hermitianDomain",
        "DirectArrowW20ZPOrbit.mixedShimura_hull_eq_self_of_closed",
        "DirectArrowW20ZPOrbit.mixed_closed_hull_clause",
        "DirectArrowW20ZPOrbit.mixed_zilberPink_of_six_clauses"
    ]
}
PRINTERS = {
    "written": "as_written",
    "direct": "direct",
    "effective": "print-effective",
    "abc": "print-abc",
    "vojta": "print-vojta",
    "zp": "print-zp",
    "schanuel": "print-schanuel",
    "port": "port",
    "comparison": "abcmatch2",
    "twist": "twist",
    "control": "control",
    "w8": "w8"
}
REPLAYS = {
    "written": "written-closure",
    "direct": "direct-replay",
    "effective": "effective-replay",
    "abc": "abc-replay",
    "vojta": "vojta-replay-v3",
    "zp": "zp-replay",
    "schanuel": "schanuel-replay",
    "port": "port-fresh"
}
COMPARE = {
    "direct": [
        "ExtendedRiemannHypothesis"
    ],
    "effective": [
        "AbcInequalityRationals",
        "AbcInequalityFields",
        "AbcInequalityRelative"
    ],
    "abc": [
        "AbcInequalityRationals",
        "AbcInequalityFields",
        "AbcInequalityRelative"
    ],
    "vojta": [
        "VojtaConjecture"
    ],
    "zp": [
        "ZilberPinkConjecture",
        "ZilberPinkHeights"
    ],
    "port": [
        "ZilberPinkConjecture",
        "ZilberPinkHeights"
    ],
    "schanuel": []
}
MODULES = {"erh": (12345, 1080), "formal": (12346, 1081), "effective": (11834, 569),
           "abc": (6110, 507), "vojta": (7684, 1266), "zp": (25073, 13808),
           "schanuel": (17249, 5984)}
ABC_SOURCE = """import OAI.NumberTheory.ABC.Effective.Main
import AbcInequalityRationals
namespace ArchiveComparison
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open AbcInequalityRationals.AbcStatement

noncomputable def inc (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
theorem inc_pos (n : ℕ) : 0 < inc n := by unfold inc; positivity

theorem radical_identical (m : ℕ) : naturalRadical m = radical m := rfl

theorem archive_with_external_multiplier (n : ℕ) :
    NaturalInequalityAt (inc n) (cutoff (inc n)) := by
  intro a b c ha hb cop add
  exact explicit_abc_bound _ (inc_pos n) a b c ha hb add cop

theorem exact_remaining_bound :
    AbcInequalityRationals.Statement ↔
      ∀ n : ℕ, optimum (inc n) ≤ (tower 3 (12*n+90) : ℕ) := by
  constructor
  · intro h n
    apply (optimal_multiplier _ (inc_pos n)).2.2.1.2
    intro a b c ht
    exact h n a b c ht.1 ht.2.1 ht.2.2.2 ht.2.2.1
  · intro h n a b c ha hb cop add
    have hmul := (optimal_multiplier _ (inc_pos n)).2.2.1.1 a b c ⟨ha, hb, add, cop⟩
    exact hmul.trans (mul_le_mul_of_nonneg_right (h n) (by positivity))

theorem strict_multiplier_gap (n : ℕ) : tower 3 (12*n+90) < cutoff (inc n) := by
  have step : ((12*n+90 : ℕ) : ℝ) ≤ 64000 / eta (inc n) := by
    unfold eta inc
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have low : 12*n+90 ≤ ⌈64000 / eta (inc n)⌉₊ := by
    exact_mod_cast step.trans (Nat.le_ceil _)
  have mono : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ (2 : ℕ) ^ b :=
    fun {_ _} h => Nat.pow_le_pow_right (by decide) h
  have w : 2 ^ (12*n+90) ≤ wittLength (eta (inc n)) := mono low
  have d : 2 ^ (2 ^ (12*n+90)) ≤ digitCount (eta (inc n)) :=
    mono (w.trans (Nat.le_self_pow (by decide : 50 ≠ 0) _))
  have H : tower 3 (12*n+90) ≤ heightThreshold (eta (inc n)) :=
    mono (d.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))
  exact H.trans_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))

#print axioms radical_identical
#print axioms archive_with_external_multiplier
#print axioms exact_remaining_bound
#print axioms strict_multiplier_gap
end ArchiveComparison
"""


def require(value, reason):
    if not value:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":")).encode()


def git(*args):
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=ROOT)


def pinned(rev, path):
    return git("show", rev + ":" + path)


def direct_source(bridge):
    before=bridge[bridge.index('import Mathlib'):bridge.index('set_option autoImplicit')]
    src=before+'import ExtendedRiemannHypothesis\nimport OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures\n\n'
    src+=bridge[bridge.index('set_option autoImplicit'):bridge.index('namespace ExtendedRiemannHypothesis')]
    src+=bridge[bridge.index('open OAI.'):bridge.index('end ExtendedRiemannHypothesis')].replace('theorem statement : Statement :=','theorem direct_erh : ExtendedRiemannHypothesis.Statement :=')
    return src+''.join('#print axioms '+n+'\n' for n in NAMES['direct'])


def read_tar(data):
    require(len(data) == 346624 and sha(data) == EXPECTED_TAR, "archive digest")
    result = {}
    with tarfile.open(mode="r:", fileobj=io.BytesIO(data)) as tf:
        for m in tf:
            if m.isdir():
                require(m.name.rstrip("/") == "statements_only", "archive directory")
                continue
            require(m.isfile() and re.fullmatch(r"statements_only/[A-Za-z0-9_]+\.lean", m.name),
                    "unexpected member")
            leaf = m.name.split("/")[1]
            require(leaf not in result, "duplicate member")
            result[leaf] = tf.extractfile(m).read()
    require(len(result) == 41 and sum(map(len, result.values())) == 314896, "archive coverage")
    return result


def local_sources():
    data = (ROOT / TAR).read_bytes()
    members = read_tar(data)
    require(git("rev-parse", BASE + ":statements_only/statements_only").strip().decode() == TREE,
            "statement tree")
    parent = "statements_only/statements_only/"
    require({p.name for p in (ROOT / parent).glob("*.lean")} == members.keys(), "checkout catalog")
    for name, body in members.items():
        path = parent + name
        require(body == pinned(BASE, path) == (ROOT / path).read_bytes(), path)
    support = {}
    for mod in (W8, W20):
        path = "attacks/lean_direct/" + mod + ".lean"
        support[mod] = pinned(BASE, path)
        require(support[mod] == (ROOT / path).read_bytes(), path)
    bridge = pinned(BRIDGE_REV, BRIDGE_PATH)
    require(sha(bridge) == EXPECTED_BRIDGE, "bridge pin")
    source = members["ExtendedRiemannHypothesis.lean"]
    rhs = source[source.index(b"def Statement"):source.index(b"theorem statement")]
    require(bridge.count(rhs) == 1 and b"theorem statement : Statement := sorry" in source,
            "copied definition and archive control")
    require(ML.encode() in pinned(BASE, "tools/lean_4341_toolkit.py"), "workspace baseline")
    return members, support, bridge


def verify_direct(source):
    require(source.count("import ExtendedRiemannHypothesis\n") == 1, "archive import")
    require("def Statement" not in source and "theorem direct_erh : ExtendedRiemannHypothesis.Statement :=" in source,
            "verbatim archive target")
    require("ExtendedRiemannHypothesis.statement" not in source and
            not re.search(r"\b(?:sorry|axiom|admit|unsafe|implemented_by|native_decide|sorryAx)\b", source),
            "bridge bypass")
    require(sha(source.encode()) == EXPECTED_DIRECT, "direct consumer bytes")


def declarations(key, sources):
    if key in NAMES:
        return NAMES[key]
    if key == "written":
        return ["ExtendedRiemannHypothesis.statement"]
    if key == "comparison":
        return ["ArchiveComparison." + n for n in
                ("radical_identical", "archive_with_external_multiplier",
                 "exact_remaining_bound", "strict_multiplier_gap")]
    if key == "control":
        return ["zeta_body"] + [m + ".statement" for k in ("direct", "abc", "vojta", "zp") for m in COMPARE[k]]
    if key == "twist":
        return [TWIST]
    require(key == "w8", "unknown query")
    return re.findall(r"(?m)^#print axioms (\S+)$", sources[1][W8].decode())


def check_print(key, text, expected):
    # Parse every byte, including wrapped lists. No missing, reordered or duplicate receipts.
    pattern = re.compile(r"'([^'\n]+)' depends on axioms: \[([^\[\]]+)\]\n")
    pos = 0
    for name in expected:
        found = pattern.match(text, pos)
        require(found and found[1] == name, "query identity or format")
        axes = [a.strip() for a in found[2].split(",")]
        require(len(set(axes)) == len(axes), "duplicate axiom")
        if key == "control" and name != "zeta_body":
            require(set(axes) == ALLOWED | {"sorryAx"}, "placeholder control")
        else:
            require(set(axes) <= ALLOWED and (key == "w8" or set(axes) == ALLOWED),
                    "forbidden or missing axiom")
        pos = found.end()
    require(pos == len(text) and pos > 0, "trailing or absent output")


def expected_matrix(key, members):
    return "".join(
        f"{n} {m}.Statement " +
        ("true\n" if (n, m) == ("direct_erh", "ExtendedRiemannHypothesis") else "false\n")
        for n in NAMES[key] for m in sorted(Path(f).stem for f in members)
    ).encode()


def check_audit(k, text, attr):
    closures = re.findall(r"(?m)^closure (\d+) flagged (\d+)$", text)
    require(len(closures) == 1 and closures[0][1] == "0" and int(closures[0][0]) > 0, "closure")
    require("review " not in text and "uncaught exception" not in text, "closure failure")
    require(Counter(re.findall(r"(?m)^axiom (.+)$", text)) == Counter(ALLOWED), "body axiom union")
    if k in {"direct", "port", "effective", "abc", "vojta"}:
        require(text.endswith("fresh kernel replay passed\n"), "fresh kernel replay")
    elif k in ("schanuel", "zp"):
        require(re.search(r"target kernel replay passed " + re.escape(TARGETS[k]) + r" [1-9]\d*\n\Z", text),
                "module kernel replay")
    suffix = re.findall(r"(?m)^suffix (.+)$", text)
    expected = [TWIST] if k == "direct" else (["ExtendedRiemannHypothesis.statement", TWIST] if k == "written" else [])
    if k in CHEVALLEY_KEYS:
        expected.append("_private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement")
    require(sorted(suffix) == sorted(expected), "unreviewed statement suffix")
    rows = [l for l in text.splitlines() if l.startswith("defeq ")]
    if k == "written":
        require(not rows, "separation of copied and direct consumers")
    else:
        require(rows == [f"defeq {n} {a}.statement " + ("true" if n == "direct_erh" else "false")
                         for n in NAMES[k] for a in COMPARE[k]], "kernel defeq")
    require("control Array.foldlM Array.foldlMUnsafe\n" in attr, "attribute control")
    line = re.search(r"(?m)^selected modules=(\d+) constants=(\d+) theorems=(\d+) unsafe=0 partial=(\d+) implemented_by=0 suffix=(\d+) bad=0$", attr)
    require(line and int(line[3]) > 0, "stored declarations")
    expected_modules = {"written": 1081, "direct": 1082, "port": 2}
    require(int(line[1]) == (expected_modules[k] if k in expected_modules else MODULES[k][1]), "module count")
    require(int(line[5]) == int(k in ("direct", "written")), "stored suffix")
    flags = re.findall(r"(?m)^reachable implemented_by (.+)$", attr)
    require(flags == IMPL[k], "unreported implementation")
    require(attr.endswith(f"reachable={closures[0][0]} implemented_by={len(flags)}\n"), "closure cross-check")


def check_scan(d):
    require(d["revision"] == OAI and d["tree"] == ["3c4f656aec8dc5163e2d477d5c5267c50b92ab56",
                                                     "f33ec8ad156afb31b56b98cce1835c75b6301715"], "OAI pin")
    require(d["mathlib"] == ML and d["zeta"] == EXPECTED_ZETA and
            d["zeta_blob"] == "fbb43cd6ade0c80a65da6c671ca3297a4cdee7da", "Mathlib identity")
    require(d["toolchain"] == "leanprover/lean4:v4.34.1" and
            "5045d0056413266e57c625dcd7c365b10e377c52" in d["lean_version"] and
            "(Lean version 4.34.1)" in d["lake_version"], "toolchain identity")
    require(d["lake-manifest.json"] == "b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168",
            "manifest bytes")
    for k, (total, count) in MODULES.items():
        cone = d["cones"][k]
        require(cone["modules"] == total == sum(cone["groups"].values()) and
                cone["groups"]["OAI"] == count and cone["graph"] == GRAPHS[k], "source cone")
        require(not {"sorry", "sorryAx", "unsafe", "implemented_by", "ofReduceBool", "trustCompiler",
                     "native_decide", "def dedekindZeta"} & cone["hits"]["OAI"].keys(), "source token")
    require(d["total"]["modules"] == 26490 and d["total"]["groups"]["OAI"] == 15225, "union")
    parts = d["patches"]
    require(len(parts) == 27 and sum(x["files"] for x in parts.values()) == 760 and
            sum(len(x["binary"]) for x in parts.values()) == 31 and
            sum(x["size"] for x in parts.values()) == 7662414, "patch coverage")
    for name, record in parts.items():
        require(name in PATCH_DIGESTS and record["sha"] == PATCH_DIGESTS[name], "patch bytes")
        pkg = name.split("-lean4341.patch")[0]
        require(pkg != "mathlib" and pkg not in d["total"]["groups"], "patched dependency")
        require(record["textflags"] == {"AINTLIB": {"admit": 2, "axioms": 1},
                "PrimeNumberTheoremAnd": {"partial": 1, "syntax": 1},
                "elliptic-curves": {"partial": 1}}.get(pkg, {}), "effective added lines")
    inv = d["inventory"]
    require(inv["OAI"] == {"module": 1080, "partial": 129} and
            {k: v["module"] for k, v in inv.items()} == d["cones"]["erh"]["groups"], "ERH inventory")
    require(sum((Counter(v) for v in inv.values()), Counter()) ==
            Counter(module=12345, unsafe=780, implemented_by=395, partial=4589, axiom=15), "ambient registrations")
    require(len(d["loaded_axioms"]) == 15 and all(m in ("Init.Core", "Init.Prelude") for m, _ in d["loaded_axioms"]),
            "axiom origins")
    regs = [row.split("\t") for row in d["registrations"]]
    require(Counter(l[0] for l in regs) == Counter(unsafe=780, implemented_by=395, axiom=15, partial=129),
            "ERH flag counts")
    require([l[1:] for l in regs if l[0] == "axiom"] == d["loaded_axioms"], "flagged axiom names")
    for row in regs:
        require(len(row) == (4 if row[0] == "implemented_by" else 3), "registration format")
        require((row[0] == "partial" and row[1].startswith("OAI.") and row[2].endswith("._unsafe_rec"))
                or (row[0] != "partial" and not row[1].startswith("OAI.")), "flag origin")


UNFINISHED = {"zp": "interrupted", "schanuel": "queued-unobserved"}
BUILT = ("erh", "formal", "effective", "abc", "vojta")
COMPARED = ("direct", "effective", "abc", "vojta", "port")
QUERIED = {k: job for k, job in PRINTERS.items() if k not in UNFINISHED}
AUDITED = {k: job for k, job in REPLAYS.items() if k not in UNFINISHED}
RECOVERY = {
    "combo":"3b6d12fb30b3693b276ff43939962a48d8153d3eafa5a119e3ae0446011b7605",
    "support2":"643198030777f353bcf5079eeb6df556a5859c08a64e73ca1f437ac1dcfdd6d9",
    "spot-readonly":"6a776d2fee15bcacf3e32459ada1d46bc96b3d7f31f31ad152dc01be5dd28b2c",
    "termination-sanitized":"597f12ced543e9b8acef3be5f437531ab63fae80d7356b8aa2c04ebd5c80336d",
    "volume-readonly":"37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570",
}


def check_interruption(d):
    require(set(d["observations"]) == set(UNFINISHED), "missing interruption record")
    require(set(d["builds"]) == set(BUILT) == set(TARGETS) - UNFINISHED.keys(), "completed build coverage")
    require(set(d["prints"]) == set(QUERIED.values()), "print coverage")
    require(set(d["audits"]) == set(AUDITED.values()) | {"attr-" + k for k in AUDITED}, "audit coverage")
    require(set(d["checks"]) == {"check-abcmatch2", "match-audit", "replay-direct","replay-written","replay-w20"},
            "named replay coverage")
    for k, state in UNFINISHED.items():
        o = d["observations"][k]
        require(o["verdict"] == state and o["exit"] is None and o["wall_ns"] is None,
                "unsupported build success or timing")
        require(not {k, "matrix-"+k, PRINTERS[k], REPLAYS[k], "attr-"+k} & d["jobs"].keys(),
                "missing result given a receipt")
        require(k not in d["oleans"] and "print-"+k not in d["oleans"], "unobserved object")
    z = d["observations"]["zp"]
    require(z["built_seen"] == 11322 and z["started_utc"] == "2026-12-12T19:11:14.575780+00:00" and
            z["seen_utc"] == "2026-12-12T22:18:28+00:00" and len(z["tail"]) == 2, "last progress")
    events = d["events"]
    require(d["checkpoint_sha"] == RECOVERY and set(events) == RECOVERY.keys() - {"combo","support2"},
            "checkpoint coverage")
    for key, raw in events.items():
        require(sha(raw.encode()) == RECOVERY[key], "service observation")
    spot, = json.loads(events["spot-readonly"])
    instance, = json.loads(events["termination-sanitized"])
    require(spot["State"] == "closed" and spot["Code"] == "instance-terminated-no-capacity" and
            spot["Storage"] == [{"Delete":True,"Size":250}] and instance["State"] == "terminated" and
            instance["Reason"] == "Server.SpotInstanceTermination" and json.loads(events["volume-readonly"]) == [],
            "interruption reason and storage")


def check_snapshots(d):
    # Recover both byte streams, including their different JSON separators and trailing newlines.
    extra = {"registrations","drivers","invocations","warnings"}
    small = {k:d[k] for k in extra | {"staged"}}
    measured = {k:v for k,v in d.items() if k not in extra | {"events","observations","checkpoint_sha"}}
    require(sha(canonical(measured)+b"\n") == RECOVERY["combo"], "build checkpoint bytes")
    require(sha((json.dumps(small, sort_keys=True)+"\n").encode()) == RECOVERY["support2"],
            "driver and flag checkpoint bytes")


def verify_public(d):
    """Re-fetch immutable public Git blobs, without running the fetched code."""
    from concurrent.futures import ThreadPoolExecutor
    from urllib.parse import quote
    from urllib.request import urlopen
    import time

    base = "https://raw.githubusercontent.com/openai/math/" + OAI + "/lean/"
    zeta = "Mathlib/NumberTheory/NumberField/DedekindZeta.lean"
    files = {name:d[name] for name in ("lean-toolchain","lake-manifest.json","lakefile.lean","patches/README.md")}
    for name, v in d["patches"].items():
        files["patches/" + name] = v["sha"]
    for k, root in TARGETS.items():
        files[root.replace(".", "/") + ".lean"] = d["sources"][k]
    files[zeta] = EXPECTED_ZETA

    flags=re.compile(rb"(?<![\w'])(?:axioms?|sorry|admit|sorryAx|implemented_by|unsafe|partial|native_decide|ofReduce\w*|trustCompiler|run_cmd|run_elab|implementedBy|setImplementedBy|extern|addDecl\w*|addAndCompile|replaceEnv|setEnv|modifyEnv|initialize|builtin_initialize|elab|macro|macro_rules|syntax|@[^\s]*(?:csimp|extern)|set_option\s+(?:allowUnsafeReducibility|debug\.skipKernelTC|debug\.skipKernelTypeChecker|Elab\.async)|(?:def|abbrev|opaque|axiom)\s+(?:NumberField\.)?dedekindZeta)(?![\w'])")

    def check_one(name):
        url = ("https://raw.githubusercontent.com/leanprover-community/mathlib4/" + ML + "/"
               if name == zeta else base) + quote(name)
        for attempt in range(3):
            try:
                with urlopen(url, timeout=35) as response:
                    raw = response.read(16 * 1024 * 1024)
                break
            except OSError:
                if attempt == 2:
                    raise
                time.sleep(attempt+1)
        require(sha(raw) == files[name], "public source bytes " + name)
        if name == zeta:
            blob = b"blob " + str(len(raw)).encode() + b"\0" + raw
            require(hashlib.sha1(blob).hexdigest() == d["zeta_blob"], "zeta blob")
        if name == "lake-manifest.json":
            pins = {p["name"].strip("«»"): p["rev"] for p in json.loads(raw)["packages"]}
            require(len(pins) == 59 and pins["mathlib"] == ML and sha(canonical(pins)) == d["pinsha"],
                    "dependency lock")
        if name.endswith(".patch"):
            row = d["patches"][Path(name).name]
            require(len(raw) == row["size"], "patch length")
            headers = re.findall(rb"(?m)^diff --git (.+)$", raw)
            if name == "patches/HexBareiss-lean4341.patch":
                require(not headers and raw.startswith(b"--- a/HexBareiss/Bareiss.lean\n+++ b/HexBareiss/Bareiss.lean\n"),
                        "plain unified diff")
                headers = [b"a/HexBareiss/Bareiss.lean b/HexBareiss/Bareiss.lean"]
            require(len(headers) == row["files"], "diff count " + name)
            require(sum(raw.count(t) for t in (b"\nGIT binary patch\n",b"\nBinary files ")) == len(row["binary"]),
                    "binary entries " + name)
            require(all(b" a/Mathlib/" not in b" " + h and b" b/Mathlib/" not in h and b"/../" not in h
                        for h in headers), "patch target")
            for f in row["binary"]:
                require(f.encode() in raw, "missing binary entry " + f)
            for marker, key in ((b"+", "addflags"), (b"-", "delflags")):
                buf = b"\n".join(l[1:] for l in raw.splitlines()
                                 if l.startswith(marker) and not l.startswith(marker * 3 + b" "))
                require(Counter(m[0].decode() for m in flags.finditer(buf)) == row[key],
                        "patch token audit " + name)
        return len(raw)

    with ThreadPoolExecutor(max_workers=4) as pool:
        sizes = list(pool.map(check_one, files))
    require(len(sizes) == 39, "public coverage")
    return {"files":len(files),"bytes":sum(sizes),"patches":len(d["patches"])}



def check_drivers(d, sources):
    catalog = {"Audit","AuditV2","AuditV3","AuditV4","Matrix","Headers","Control","Inventory","PortAudit","TwistCheck"}
    catalog.update("attr-" + k for k in REPLAYS)
    catalog.update("print-" + k for k in ORDER if k not in ("direct", "port"))
    require(catalog == d["drivers"].keys(), "audit source coverage")
    for k, src in d["drivers"].items():
        require(sha(src.encode()) == d["staged"][k], "audit bytes " + k)
    calls = d["invocations"]
    require(calls.keys() == set(AUDITED.values()) | {"matrix-" + k for k in COMPARED} | {"match-audit"},
            "invocation coverage")
    archive = sorted(Path(f).stem for f in sources[0])
    command = ["lean", "-j2", "--run"]
    for k, job in AUDITED.items():
        mod = {"direct":"DirectArchive_ERH_Bridge", "port":"PortAudit", "written":"ERHBridge"}.get(k, "Print_"+k)
        names = ",".join(declarations(k, sources))
        if k != "written":
            require(calls["matrix-"+k] == command + ["Matrix.lean", mod, names] + archive, "matrix arguments")
        mode = "walk" if k == "written" else "recheck" if k in ("zp","schanuel") else "fresh"
        drv = {"port":"Audit", "vojta":"AuditV3", "zp":"AuditV4", "schanuel":"AuditV4"}.get(k, "AuditV2")
        args = [drv + ".lean", mod, mode, names] + [n + ".statement" for n in COMPARE.get(k, [])]
        require(calls[job] == command + args, "replay arguments " + k)
    require(calls["match-audit"] == command + ["AuditV4.lean", "ABCMatchV2", "recheck",
            ",".join(declarations("comparison", sources)), "AbcInequalityRationals.statement"],
            "multiplier proof check arguments")



def validate(d, sources):
    members, support, bridge = sources
    check_interruption(d)
    check_scan(d)
    check_drivers(d, sources)
    require(d["tar_hash"] == EXPECTED_TAR, "remote archive")
    require(d["members"] == {n: sha(b) for n, b in members.items()}, "remote members")
    require(d["members"]["ExtendedRiemannHypothesis.lean"] ==
            "babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f", "archive ERH")
    direct = direct_source(bridge.decode())
    verify_direct(direct)
    require(d["bridge_hash"] == d["staged"]["bridge"] == sha(bridge), "as-written copy")
    require(d["staged"]["direct"] == sha(direct.encode()), "direct copy")
    require(d["staged"]["port"] == sha(support[W20]) == "f50780c563666dbb5761d75e76158200e605fb0079eef80af9006836cefe5699" and
            d["staged"]["support"] == sha(support[W8]) == "31a0cc75331cb05ee8a9d2b529fd043acbb55cdeb4e58e65e0919a6b3f30535a", "ZP inputs")
    require(d["staged"]["comparison"] == sha((ABC_SOURCE + "\n").encode()), "ABC comparison bytes")
    for k in ORDER:
        if k not in ("direct", "port"):
            source = ("import " + TARGETS[k] + "\n"
                      + "".join("import " + n + "\n" for n in COMPARE[k])
                      + "".join("#print axioms " + n + "\n" for n in NAMES[k]))
            require(d["staged"]["print-" + k] == sha(source.encode()), "query source")
    require(set(d["sources"]) == set(TARGETS), "all seven source hashes")
    for k, (count, last, _) in d["builds"].items():
        require(count > 0 and re.fullmatch(r"Build completed successfully \(\d+ jobs\)\.", last), "build exit")
    jobs = d["jobs"]
    require(set(jobs) == REQUIRED_JOBS and len(jobs) == 86, "job coverage")
    ar = {"ar-"+Path(f).stem for f in members}
    require(ar <= set(jobs) and set(d["oleans"]) == ar | set(BUILT) |
            {"bridge","direct","port","support","PortAudit","comparison","print-abc","print-effective","print-vojta"},
            "object catalog")
    require(jobs["w20"][2] == sha(b""), "clean port log")
    for key, (rc, ns, log_hash, metadata_hash) in jobs.items():
        require(type(rc) is int and rc == 0 and type(ns) is int and ns > 0, "unsuccessful job")
        require(all(re.fullmatch("[0-9a-f]{64}", x) for x in (log_hash, metadata_hash)), "log hash")
    for k in COMPARED:
        require(jobs["matrix-" + k][2] == sha(expected_matrix(k, members)), "41-way comparison")
    for k, job in QUERIED.items():
        text = d["prints"][job]
        check_print(k, text, declarations(k, sources))
        preamble = d["warnings"][job] if k in ("written", "direct") else ""
        if preamble:
            require("warning:" in preamble and "depends on axioms" not in preamble and
                    "error:" not in preamble, "diagnostic prefix")
        require(jobs[job][2] == sha((preamble + text).encode()), "print transcript bytes")
    for k, job in AUDITED.items():
        check_audit(k, d["audits"][job], d["audits"]["attr-" + k])
    for key, text in (d["audits"] | d["checks"]).items():
        require(jobs[key][2] == sha(text.encode()), "replay transcript bytes")
    for k, mod in {"replay-written": "ERHBridge", "replay-direct": "DirectArchive_ERH_Bridge",
                   "replay-w20": W20, "check-abcmatch2": "ABCMatchV2"}.items():
        require(d["checks"][k] == "replaying " + mod + "\n", "replay identity")
    aux = d["checks"]["match-audit"]
    require("closure 102257 flagged 0\n" in aux and "target kernel replay passed ABCMatchV2 " in aux and
            Counter(re.findall(r"(?m)^axiom (.+)$", aux)) == Counter(ALLOWED), "auxiliary module check")
    require(all(r[0] != 0 for r in d["earlier"].values()), "failed attempt relabelled")
    check_snapshots(d)
    require(sha(canonical(d)) == OBSERVED_DIGEST, "raw observation binding")


def mutations(original, sources):
    killed = []

    def challenge(label, f):
        try:
            f()
        except ValueError:
            killed.append(label)
        else:
            raise ValueError("surviving mutation: " + label)

    def edit(label, path, change):
        bad = deepcopy(original)
        obj = bad
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]] = change(obj[path[-1]])
        challenge(label, lambda: validate(bad, sources))

    for label, path in [
        ("source revision", ("revision",)), ("manifest", ("lake-manifest.json",)),
        ("Mathlib revision", ("mathlib",)), ("Dedekind body", ("zeta",)),
        ("archive member", ("members", "ExtendedRiemannHypothesis.lean")),
        ("toolchain", ("toolchain",)), ("copied bridge", ("bridge_hash",)),
        ("direct file", ("staged", "direct")), ("cghart file", ("staged", "port")),
        ("Wave 8 import", ("staged", "support")), ("multiplier proof", ("staged", "comparison")),
        ("dependency edge", ("cones", "erh", "graph")), ("binary patch", ("patches", "AINTLIB-lean4341.patch", "sha")),
        ("matrix false positive", ("jobs", "matrix-abc", 2)), ("direct match erased", ("jobs", "matrix-direct", 2)),
        ("build log", ("jobs", "erh", 2)), ("proof object", ("oleans", "direct")),
    ]:
        edit(label, path, lambda s: ("0" if s[0] != "0" else "1") + s[1:])
    edit("patch missing", ("patches",), lambda x: {k: v for k, v in x.items() if not k.startswith("StrongPNT")})
    edit("injected patch", ("patches", "AINTLIB-lean4341.patch", "textflags"), lambda x: x | {"sorry": 1})
    edit("injected source", ("cones", "erh", "hits", "OAI"), lambda x: x | {"unsafe": 1})
    edit("unreported registration", ("inventory", "OAI"), lambda x: x | {"implemented_by": 1})
    edit("replay disabled", ("invocations", "direct-replay", 5), lambda _: "walk")
    edit("comparison bypass", ("drivers", "Matrix"), lambda s: s.replace("Kernel.isDefEq", "alwaysTrue"))
    edit("hidden registration", ("registrations",), lambda x: x[1:])
    edit("interruption hidden", ("observations","zp","verdict"), lambda _: "passed")
    edit("fabricated exit", ("observations","zp","exit"), lambda _: 0)
    edit("invented timing", ("observations","schanuel","wall_ns"), lambda _: 1)
    edit("invented print", ("prints",), lambda x: x | {"print-zp":x["print-abc"]})
    edit("false build", ("builds",), lambda x: x | {"schanuel": x["abc"]})
    edit("spot cause changed", ("events","spot-readonly"), lambda s: s.replace("no-capacity","completed"))
    edit("progress inflated", ("observations","zp","built_seen"), lambda n: n + 1)
    edit("bad return", ("jobs", "formal", 0), lambda _: 1)
    edit("zero duration", ("jobs", "w20", 1), lambda _: 0)
    edit("failed log promoted", ("earlier", "abcmatch", 0), lambda _: 0)
    for ax in ("User.trust", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "Lean.ofReduceNat", "propext"):
        edit("insert " + ax, ("prints", "direct"), lambda s: s.replace("Quot.sound", ax, 1))
    edit("control erased", ("prints", "control"), lambda s: s.replace("sorryAx, ", "", 1))
    edit("wrong name", ("prints", "as_written"), lambda s: s.replace("statement", "Statement"))
    edit("missing query", ("prints", "port"), lambda s: s.split("\n", 1)[1])
    edit("duplicate output", ("prints", "print-abc"), lambda s: s + s)
    edit("defeq reversal", ("audits", REPLAYS["direct"]), lambda s: s.replace("true", "false", 1))
    edit("missing replay", ("audits", REPLAYS["direct"]), lambda s: s.replace("fresh kernel replay passed", ""))
    edit("different union", ("audits", REPLAYS["port"]), lambda s: s.replace("axiom propext", "axiom sorryAx"))
    edit("hidden partial", ("audits", "attr-direct"), lambda s: s.replace("selected modules=", "unsafe=1 modules="))
    edit("changed attribute", ("audits", "attr-port"), lambda s: s.replace(" Nat.reprFast", " unsafeAlternative"))
    edit("stub use", ("audits", REPLAYS["direct"]), lambda s: s + "suffix ExtendedRiemannHypothesis.statement\n")
    direct = direct_source(sources[2].decode())
    challenge("tar byte changed", lambda: read_tar((ROOT / TAR).read_bytes()[:-1] + b"X"))
    challenge("missing import", lambda: verify_direct(direct.replace("import ExtendedRiemannHypothesis\n", "")))
    challenge("copied target", lambda: verify_direct(direct + "def Statement : Prop := True\n"))
    challenge("stub citation", lambda: verify_direct(direct + "example := ExtendedRiemannHypothesis.statement\n"))
    return killed


def seconds(ns):
    return f"{ns // 10**9}.{ns % 10**9:09d}"


def validate_documents(d, killed):
    paths = {"report": REPORT, "verifier": CHECKER, "inbox": CARD}
    # A curator may move the immutable inbox entry after handoff.
    data = {}
    for key, f in paths.items():
        p = ROOT / f
        if key == "inbox" and not p.exists():
            p = ROOT / "wiki/archive_inbox" / p.name
        data[key] = p.read_bytes()
    slot = re.compile(rb'(?m)^(    (?:report|inbox): "[^"\n]+ )[0-9a-f]{64}("$)')
    seals = {}
    for k, body in data.items():
        if k == "verifier":
            seals[k] = sha(body)
            continue
        norm, n = slot.subn(lambda m: m[1] + b"0" * 64 + m[2], body)
        require(n == 2, "digest slots")
        seals[k] = sha(norm)
    for k in ("report", "inbox"):
        s = data[k].decode()
        require(s.count("completion_record:\n") == 1 and "Gate C: 0/6" in s, "status")
        fields = re.findall(r"(?m)^  ([a-z0-9_]+):", s.split("completion_record:\n")[1])
        require(fields == ["proved", "open_assumptions", "hunches", "refuted", "do_not_redo", "gate_c_delta",
                           "research_leverage", "audit_needed", "next_attack", "deliverables_sha256"], "record")
        for name, f in paths.items():
            require(s.count(f'    {name}: "{f} {seals[name]}"') == 1, "cross-seal")
        require(f"{len(killed)}/{len(killed)}" in s, "mutation count")
    report = data["report"].decode()
    tokens = r"(?<![a-f0-9])[a-f0-9]{64}(?![a-f0-9])"
    known = set(re.findall(tokens, canonical(d).decode())) | set(seals.values()) | {OBSERVED_DIGEST}
    for doc in ("report", "inbox"):
        require(set(re.findall(tokens, data[doc].decode())) <= known, "unbound document digest")
    for k, text in d["prints"].items():
        if k != "w8":
            require("\n" + text + "\x60\x60\x60" in report, "verbatim output " + k)
    for k in ("erh", "formal", "as_written", "direct", "effective", "abc", "vojta", "w20"):
        require(seconds(d["jobs"][k][1]) in report, "wall time " + k)
    for k in ("report","inbox"):
        require(all(s in data[k].decode() for s in ["5/7","PARTIAL","Zilber–Pink","Schanuel","1,189"]),
                "missing limitation")
    require("defeq direct_erh ExtendedRiemannHypothesis.statement true" in report and
            "The planned all-archive comparison has no receipt." in report and
            "no final exit, exact completed duration, query output or comparison receipt" in report,
            "comparison scope")
    for h in [EXPECTED_TAR, EXPECTED_ZETA, EXPECTED_BRIDGE, EXPECTED_DIRECT, OBSERVED_DIGEST,
              *PATCH_DIGESTS.values(), *GRAPHS.values(), *RECOVERY.values()]:
        require(h in report, "report digest")
    return seals


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--public", action="store_true", help="check 39 exact public Git files over HTTPS")
    group.add_argument("--require-complete", action="store_true", help="require seven successful build receipts")
    group.add_argument("--direct-source", action="store_true")
    group.add_argument("--driver", metavar="NAME", help="print one recorded Lean test source")
    group.add_argument("--runs", action="store_true", help="list driver names and recorded argument vectors")
    group.add_argument("--flags", action="store_true", help="print all ERH unsafe, axiom, implemented_by and OAI partial flags")
    group.add_argument("--abc-source", action="store_true")
    args = p.parse_args()
    if args.abc_source:
        print(ABC_SOURCE)
        return
    sources = local_sources()
    if args.direct_source:
        source = direct_source(sources[2].decode())
        verify_direct(source)
        sys.stdout.write(source)
        return
    d = json.loads(OBSERVED)
    validate(d, sources)
    if args.driver:
        if args.driver not in d["drivers"]:
            p.error("unknown driver, use --runs for the source names")
        sys.stdout.write(d["drivers"][args.driver])
        return
    if args.runs:
        print(json.dumps(dict(drivers=sorted(d["drivers"]), runs=d["invocations"]), indent=2))
        return
    if args.flags:
        print("\n".join(d["registrations"]))
        return
    public = verify_public(d) if args.public else None
    killed = mutations(d, sources)
    require(len(killed) >= 16, "mutation floor")
    seals = validate_documents(d, killed)
    full = set(d["builds"]) == set(TARGETS) and set(d["prints"]) == set(PRINTERS.values())
    print(json.dumps(dict(receipt_checks="PASS", verification="COMPLETE" if full else "PARTIAL",
                          gate_c="0/6", members=41, builds=len(d["builds"]), requested=len(TARGETS),
                          unavailable=UNFINISHED, successful_jobs=len(d["jobs"]), patches=len(PATCH_DIGESTS),
                          comparisons=41 * sum(len(NAMES[k]) for k in COMPARED), matches=["direct_erh"],
                          print_queries=sum(len(declarations(k, sources)) for k in QUERIED),
                          public_sources=public, killed=len(killed), survived=0,
                          mutations=killed, seals=seals), sort_keys=True))
    if args.require_complete and not full:
        print("INCOMPLETE: Zilber-Pink interrupted, Schanuel unobserved", file=sys.stderr)
        raise SystemExit(2)


OBSERVED_DIGEST = '1932a00d869abdd5861e531fb442c7ac21447965945305161a262c88fcf84b72'
PATCH_DIGESTS = {'AINTLIB-lean4341.patch': '076bee4cee068ad938e611d266bb32f7f1798189336087e88c08c8b3ac58dff1',
 'AbsorptionCutoff-lean4341.patch': '8b35104dc12f807f594f7a61f7a183d967edcd0e601c7172e0e851e4c3adb3ba',
 'ClassFieldTheory-lean4341.patch': '0275686e2febd9c14523a94cbfae105e6cf30997ed0b2a1ea28c84d0d0c12ba5',
 'HexBareiss-lean4341.patch': '7e9c0b9822d0b5c3cfa6742ef446839c09809d0fdd469f03bda96939c096273e',
 'PrimeNumberTheoremAnd-lean4341.patch': '0890432340c0025973bcfe070b634355fa366cc831595f68526e4c73c8903d82',
 'SphereEversion-lean4341.patch': '5c7c8dba85e4636ed2fec14a5765e937f2b1c428eadb12168645b9d2c0046098',
 'StrongPNT-lean4341.patch': '2cac5cbef22987314f9293bebcf243d0a3341caaf0227925d1f8d4c31be924d7',
 'Zeta3Irrational-lean4341.patch': '169eb72e9d12740688467a0e6abf63923a60ec5f7ce8f49ca4b3684a22418901',
 'belyi-lean4341.patch': 'f54c2e211464c0f8194ce63a80a6562489f23f688b1c233efe3c2debfc1b9f66',
 'carleson-lean4341.patch': '8aa67adaeb6ef56967aa78c47a6c743f03ac72c125f503219a72dee5be23168c',
 'complexitylib-lean4341.patch': '02d9667106cb1e5f249da125c80bc95c78b83c12f38119f248fd88572a2e553b',
 'cslib-lean4341.patch': '724336f4446abe3a625febbf839ec6768b4d86cffeb1e0c05fdb4ad57abdb689',
 'elliptic-curves-lean4341.patch': '69e6575dae5797d43242694dc737b400b3e1e8fcb854094fead2a204a1f58632',
 'fixed-point-theorems-lean4341.patch': 'd70872e41e80b25191538d1659c4aa3a001349b5bd16f806c9e3833a502516e5',
 'formal-schemes-lean4341.patch': '5376716aa94fe0c6907570d650dd6604f170687c218cea7028d09b9f95877cea',
 'genl-lean4341.patch': '3a9edd7dd539e98f81145a3b6cc980c9d62a821b7d41e2591f9aa5c557a7b6fa',
 'gromov-lean4341.patch': '26a1924bef774183a2e0865f144b782dc1f78eb0246993a31a5d63193b7781bb',
 'heights-lean4341.patch': 'bd3b58a301df273a199d9a0fe486b25d194df176afe32583289d42b64ab583a3',
 'iut-lean4341.patch': '610ef069f7de5a5d500ead287287b60f193269ea4ddc0011101a9c7c98356dd4',
 'lemmata-lean4341.patch': '03c3d26c90116e66b41d7ba0141b7792c80ae24eb23109adbcde80a42263c051',
 'oka-lean4341.patch': '02995b860e7d566a10adc3488439d38abc06dcb317ae4576d504c71c921816e7',
 'orbicurve-cores-lean4341.patch': '4376110b9b7c823057cda21479a45de688c5138c81e5d4f1c050b632f168b93d',
 'pi1-lean4341.patch': '816e0d8123d5622c5b3415675638053ae31126a829e4f21d96f7af28db292f5f',
 'rellich-kondrachov-lean4341.patch': '0c121d8517dfeadc93ef24fe2deb56beec7cb3998e2552dee8f61c780b1408c8',
 'schoenflies-lean-lean4341.patch': '4cbc255a2be785e6b617ecd61cdaf67e6d236d65a87f284380f2713670c8e350',
 'tate-curves-theta-lean4341.patch': '885a19a0dc2d004aaece1987e2b7d2ff4745aef8881cbc53971a852cc5644c3f',
 'tempered-fundamental-groups-lean4341.patch': 'f2e51b5f38459f11515c21801c92c39de85a8feb5f2b490ebbe07a93511a8860'}
GRAPHS = {'abc': '50c24fc0e486b48c3694ee80578d2e6237c788181c9614cc00689cd5960626f4',
 'effective': '41f294da8f0dafadc35d05b01e70c9864cca62fb51734cb6f5bc73190f944037',
 'erh': '6ba29ac4d533b40d82b508e60129ee13f7a0ef3aabeaf5da6686ad478bed85b1',
 'formal': '05ebfd40336707a46966270acf0142f456b2d7537c0cb07cd42510166909cfac',
 'schanuel': '9740ba70e4b5b2f2f7b04a51ae7bfdc5900d241aaa53f2c072084b62930ba315',
 'vojta': '85adcbd71c7ae5ca0b6919bef029b714cc3075835d4254360e60850bbd9814f0',
 'zp': '62a6bd97a870316f8eb54c2591de78b39510f2cadb2485be2e12ad77b411abc6'}
REQUIRED_JOBS = set(['abc',
 'abc-replay',
 'abcmatch2',
 'ar-AbcInequalityFields',
 'ar-AbcInequalityRationals',
 'ar-AbcInequalityRelative',
 'ar-ArtinHolomorphy',
 'ar-BogomolovMiyaokaYau',
 'ar-BombieriLangConjecture',
 'ar-BombieriLangHeights',
 'ar-BombieriLangHypersurface',
 'ar-ClassGroupsAndFields',
 'ar-DedekindConjecture',
 'ar-EffectiveFaltings',
 'ar-EffectiveFaltingsCosets',
 'ar-EffectiveMordell',
 'ar-EffectiveMordellSharp',
 'ar-EffectiveRidout',
 'ar-EffectiveRoth',
 'ar-EffectiveShafarevich',
 'ar-EffectiveSubspace',
 'ar-ErdosSzemeredi',
 'ar-ExtendedRiemannHypothesis',
 'ar-FourTermEquation',
 'ar-FueterPolyaConjecture',
 'ar-FueterPolyaExplicit',
 'ar-HeightConjecture',
 'ar-LangSilvermanConjecture',
 'ar-MordellPlaneCurves',
 'ar-PolynomialValues',
 'ar-SerreUniformityQuestion',
 'ar-ShafarevichVarieties',
 'ar-SharpMordellConjecture',
 'ar-SkolemPositivity',
 'ar-SkolemProblem',
 'ar-SzpiroConjecture',
 'ar-SzpiroConjectureSharp',
 'ar-TorsionConjecture',
 'ar-UniformBombieriLang',
 'ar-UniformMordellCount',
 'ar-UniformMordellCountSharp',
 'ar-VojtaConjecture',
 'ar-ZilberPinkConjecture',
 'ar-ZilberPinkHeights',
 'as_written',
 'attr-abc',
 'attr-direct',
 'attr-effective',
 'attr-port',
 'attr-vojta',
 'attr-written',
 'cache',
 'cg-AbcInequalityRationals',
 'cg-SkolemProblem',
 'cg-SzpiroConjectureSharp',
 'cg-ZilberPinkConjecture',
 'cg-ZilberPinkHeights',
 'check-abcmatch2',
 'control',
 'direct',
 'direct-replay',
 'effective',
 'effective-replay',
 'erh',
 'formal',
 'inventory',
 'match-audit',
 'matrix-abc',
 'matrix-direct',
 'matrix-effective',
 'matrix-port',
 'matrix-vojta',
 'port',
 'port-fresh',
 'print-abc',
 'print-effective',
 'print-vojta',
 'replay-direct',
 'replay-w20',
 'replay-written',
 'twist',
 'vojta',
 'vojta-replay-v3',
 'w20',
 'w8',
 'written-closure'])
IMPL = {'abc': ['Lean.Name.anonymous Lean.Name.anonymous._override',
         'Lean.Name.str Lean.Name.str._override',
         'Lean.Name.num Lean.Name.num._override',
         'Nat.repr Nat.reprFast',
         'List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl',
         'Array.foldlM Array.foldlMUnsafe'],
 'direct': ['Lean.Name.anonymous Lean.Name.anonymous._override',
            'Lean.Name.str Lean.Name.str._override',
            'Lean.Name.num Lean.Name.num._override',
            'Nat.repr Nat.reprFast',
            'List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl',
            'Array.foldlM Array.foldlMUnsafe'],
 'effective': ['Lean.Name.anonymous Lean.Name.anonymous._override',
               'Lean.Name.str Lean.Name.str._override',
               'Lean.Name.num Lean.Name.num._override',
               'Nat.repr Nat.reprFast',
               'List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl',
               'Array.foldlM Array.foldlMUnsafe'],
 'port': ['Lean.Name.anonymous Lean.Name.anonymous._override',
          'Lean.Name.str Lean.Name.str._override',
          'Lean.Name.num Lean.Name.num._override',
          'Nat.repr Nat.reprFast',
          'List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl',
          'Array.foldlM Array.foldlMUnsafe'],
 'vojta': ['Lean.Name.anonymous Lean.Name.anonymous._override',
           'Lean.Name.str Lean.Name.str._override',
           'Lean.Name.num Lean.Name.num._override',
           'Nat.repr Nat.reprFast',
           'List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl',
           'Array.foldlM Array.foldlMUnsafe'],
 'written': ['Lean.Name.anonymous Lean.Name.anonymous._override',
             'Lean.Name.str Lean.Name.str._override',
             'Lean.Name.num Lean.Name.num._override',
             'Nat.repr Nat.reprFast',
             'List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl',
             'Array.foldlM Array.foldlMUnsafe']}
FRESH = ['abc', 'direct', 'effective', 'port', 'vojta']
CHEVALLEY_KEYS = ['vojta']

# Frozen measurements, including original wrapped axiom lines and audit transcripts.
OBSERVED = r'''{
  "audits": {
    "abc-replay": "module=Print_abc imports=11255 mode=fresh\ndefeq OAI.NumberTheory.ABC.abc AbcInequalityRationals.statement false\ndefeq OAI.NumberTheory.ABC.abc AbcInequalityFields.statement false\ndefeq OAI.NumberTheory.ABC.abc AbcInequalityRelative.statement false\ndefeq OAI.NumberTheory.ABC.abc.variants.lt_constant_mul AbcInequalityRationals.statement false\ndefeq OAI.NumberTheory.ABC.abc.variants.lt_constant_mul AbcInequalityFields.statement false\ndefeq OAI.NumberTheory.ABC.abc.variants.lt_constant_mul AbcInequalityRelative.statement false\ndefeq OAI.NumberTheory.ABC.abc.variants.quality AbcInequalityRationals.statement false\ndefeq OAI.NumberTheory.ABC.abc.variants.quality AbcInequalityFields.statement false\ndefeq OAI.NumberTheory.ABC.abc.variants.quality AbcInequalityRelative.statement false\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nclosure 100427 flagged 0\nfresh kernel replay passed\n",
    "attr-abc": "control Array.foldlM Array.foldlMUnsafe\npartial OAI.NumberTheory.ABC.Decoder.OrbitNormal OAI.NumberTheory.ABC.Decoder.NormalForm.splice._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape.Tree._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize _private.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize.0.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.height._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.height._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.Diagonal.Disk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting _private.OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting.0.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slots._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.merge._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.strides._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.runStrides._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.sort._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.runPhases._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.phases._unsafe_rec\nall loaded modules=11776 unsafe=780 implemented_by=395 axioms=#[lcAny, lcVoid, sorryAx, lcErased, Classical.choice, isScalarObj, lcUnreachable, lcProof, Quot.lcInv, lcCast, Quot.sound, Lean.ofReduceBool, Lean.ofReduceNat, propext, Lean.trustCompiler]\nselected modules=507 constants=20400 theorems=13825 unsafe=0 partial=32 implemented_by=0 suffix=0 bad=0\nreachable implemented_by Lean.Name.anonymous Lean.Name.anonymous._override\nreachable implemented_by Lean.Name.str Lean.Name.str._override\nreachable implemented_by Lean.Name.num Lean.Name.num._override\nreachable implemented_by Nat.repr Nat.reprFast\nreachable implemented_by List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl\nreachable implemented_by Array.foldlM Array.foldlMUnsafe\nreachable=100427 implemented_by=6\n",
    "attr-direct": "control Array.foldlM Array.foldlMUnsafe\npartial OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape.Tree._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Wave OAI.NumberTheory.Transcendence.Wave.H._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Wave OAI.NumberTheory.Transcendence.Wave.J._unsafe_rec\npartial OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofBox OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box._unsafe_rec\npartial OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Install OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.install._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize _private.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize.0.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.height._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.height._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.Diagonal.Disk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting _private.OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting.0.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slots._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.merge._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.strides._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.runStrides._unsafe_rec\nstatement suffix OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Main OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.mirrorBound OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement\nall loaded modules=12348 unsafe=780 implemented_by=395 axioms=#[lcAny, lcVoid, sorryAx, lcErased, Classical.choice, isScalarObj, lcUnreachable, lcProof, Quot.lcInv, lcCast, Quot.sound, Lean.ofReduceBool, Lean.ofReduceNat, propext, Lean.trustCompiler]\nselected modules=1082 constants=37815 theorems=25072 unsafe=0 partial=129 implemented_by=0 suffix=1 bad=0\nreachable implemented_by Lean.Name.anonymous Lean.Name.anonymous._override\nreachable implemented_by Lean.Name.str Lean.Name.str._override\nreachable implemented_by Lean.Name.num Lean.Name.num._override\nreachable implemented_by Nat.repr Nat.reprFast\nreachable implemented_by List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl\nreachable implemented_by Array.foldlM Array.foldlMUnsafe\nreachable=135920 implemented_by=6\n",
    "attr-effective": "control Array.foldlM Array.foldlMUnsafe\npartial OAI.NumberTheory.ABC.Decoder.OrbitNormal OAI.NumberTheory.ABC.Decoder.NormalForm.splice._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Simplex _private.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.0.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.rawDiv._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Simplex _private.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.0.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.content._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Simplex OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.Table.first?._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Simplex _private.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.0.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.rawScale._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Simplex _private.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.0.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.Table.pivot.go._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Simplex OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.combine._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Simplex _private.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.0.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.Table.eval.loop._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Simplex OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.Table.repairCore._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Simplex OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.coeff._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Simplex OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.Table.reduce._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Arith.Scl.Pack OAI.NumberTheory.Transcendence.Arith.Scl.Farkas.Table.term._unsafe_rec\nall loaded modules=11838 unsafe=780 implemented_by=395 axioms=#[lcAny, lcVoid, sorryAx, lcErased, Classical.choice, isScalarObj, lcUnreachable, lcProof, Quot.lcInv, lcCast, Quot.sound, Lean.ofReduceBool, Lean.ofReduceNat, propext, Lean.trustCompiler]\nselected modules=569 constants=24348 theorems=15196 unsafe=0 partial=92 implemented_by=0 suffix=0 bad=0\nreachable implemented_by Lean.Name.anonymous Lean.Name.anonymous._override\nreachable implemented_by Lean.Name.str Lean.Name.str._override\nreachable implemented_by Lean.Name.num Lean.Name.num._override\nreachable implemented_by Nat.repr Nat.reprFast\nreachable implemented_by List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl\nreachable implemented_by Array.foldlM Array.foldlMUnsafe\nreachable=102349 implemented_by=6\n",
    "attr-port": "control Array.foldlM Array.foldlMUnsafe\nall loaded modules=11273 unsafe=780 implemented_by=395 axioms=#[lcAny, lcVoid, sorryAx, lcErased, Classical.choice, isScalarObj, lcUnreachable, lcProof, Quot.lcInv, lcCast, Quot.sound, Lean.ofReduceBool, Lean.ofReduceNat, propext, Lean.trustCompiler]\nselected modules=2 constants=525 theorems=499 unsafe=0 partial=0 implemented_by=0 suffix=0 bad=0\nreachable implemented_by Lean.Name.anonymous Lean.Name.anonymous._override\nreachable implemented_by Lean.Name.str Lean.Name.str._override\nreachable implemented_by Lean.Name.num Lean.Name.num._override\nreachable implemented_by Nat.repr Nat.reprFast\nreachable implemented_by List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl\nreachable implemented_by Array.foldlM Array.foldlMUnsafe\nreachable=61798 implemented_by=6\n",
    "attr-vojta": "control Array.foldlM Array.foldlMUnsafe\npartial OAI.NumberTheory.Transcendence.Geo.Cx.SemiBase OAI.NumberTheory.Transcendence.Cx.Semi.Build.eval._unsafe_rec\npartial OAI.NumberTheory.Vojta.Geometry.Numerical.FiniteDifferences OAI.NumberTheory.Vojta.Geometry.Numerical.Leading._unsafe_rec\npartial OAI.NumberTheory.Vojta.Geometry.Foliation.Wronskian OAI.NumberTheory.Vojta.Geometry.Foliation.row._unsafe_rec\npartial OAI.NumberTheory.ABC.Decoder.OrbitNormal OAI.NumberTheory.ABC.Decoder.NormalForm.splice._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape.Tree._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize _private.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize.0.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.height._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.height._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.Diagonal.Disk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting _private.OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting.0.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slots._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.merge._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.strides._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.runStrides._unsafe_rec\nall loaded modules=12533 unsafe=780 implemented_by=395 axioms=#[lcAny, lcVoid, sorryAx, lcErased, Classical.choice, isScalarObj, lcUnreachable, lcProof, Quot.lcInv, lcCast, Quot.sound, Lean.ofReduceBool, Lean.ofReduceNat, propext, Lean.trustCompiler]\nselected modules=1266 constants=61308 theorems=43284 unsafe=0 partial=37 implemented_by=0 suffix=0 bad=0\nreachable implemented_by Lean.Name.anonymous Lean.Name.anonymous._override\nreachable implemented_by Lean.Name.str Lean.Name.str._override\nreachable implemented_by Lean.Name.num Lean.Name.num._override\nreachable implemented_by Nat.repr Nat.reprFast\nreachable implemented_by List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl\nreachable implemented_by Array.foldlM Array.foldlMUnsafe\nreachable=154985 implemented_by=6\n",
    "attr-written": "control Array.foldlM Array.foldlMUnsafe\npartial OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape.Tree._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Wave OAI.NumberTheory.Transcendence.Wave.H._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Wave OAI.NumberTheory.Transcendence.Wave.J._unsafe_rec\npartial OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofBox OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box._unsafe_rec\npartial OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Install OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.install._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize _private.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize.0.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.height._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.height._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.Diagonal.Disk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting _private.OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting.0.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slots._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.merge._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.strides._unsafe_rec\npartial OAI.NumberTheory.Transcendence.Shared.Batcher OAI.NumberTheory.Transcendence.Batcher.runStrides._unsafe_rec\nstatement suffix OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Main OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.mirrorBound OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement\nall loaded modules=12346 unsafe=780 implemented_by=395 axioms=#[lcAny, lcVoid, sorryAx, lcErased, Classical.choice, isScalarObj, lcUnreachable, lcProof, Quot.lcInv, lcCast, Quot.sound, Lean.ofReduceBool, Lean.ofReduceNat, propext, Lean.trustCompiler]\nselected modules=1081 constants=37800 theorems=25060 unsafe=0 partial=129 implemented_by=0 suffix=1 bad=0\nreachable implemented_by Lean.Name.anonymous Lean.Name.anonymous._override\nreachable implemented_by Lean.Name.str Lean.Name.str._override\nreachable implemented_by Lean.Name.num Lean.Name.num._override\nreachable implemented_by Nat.repr Nat.reprFast\nreachable implemented_by List.attachWith _private.Init.Data.List.Attach.0.List.attachWithImpl\nreachable implemented_by Array.foldlM Array.foldlMUnsafe\nreachable=129226 implemented_by=6\n",
    "direct-replay": "module=DirectArchive_ERH_Bridge imports=12348 mode=fresh\ndefeq direct_erh ExtendedRiemannHypothesis.statement true\ndefeq OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine ExtendedRiemannHypothesis.statement false\ndefeq OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis ExtendedRiemannHypothesis.statement false\ndefeq OAI.NumberTheory.GRH.generalized_riemann_hypothesis ExtendedRiemannHypothesis.statement false\ndefeq OAI.NumberTheory.ERH.extended_riemann_hypothesis ExtendedRiemannHypothesis.statement false\ndefeq OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction ExtendedRiemannHypothesis.statement false\ndefeq OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction ExtendedRiemannHypothesis.statement false\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nsuffix OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement\nclosure 135920 flagged 0\nfresh kernel replay passed\n",
    "effective-replay": "module=Print_effective imports=11838 mode=fresh\ndefeq OAI.NumberTheory.ABC.Effective.explicit_abc_bound AbcInequalityRationals.statement false\ndefeq OAI.NumberTheory.ABC.Effective.explicit_abc_bound AbcInequalityFields.statement false\ndefeq OAI.NumberTheory.ABC.Effective.explicit_abc_bound AbcInequalityRelative.statement false\ndefeq OAI.NumberTheory.ABC.Effective.log_radical_bound AbcInequalityRationals.statement false\ndefeq OAI.NumberTheory.ABC.Effective.log_radical_bound AbcInequalityFields.statement false\ndefeq OAI.NumberTheory.ABC.Effective.log_radical_bound AbcInequalityRelative.statement false\ndefeq OAI.NumberTheory.ABC.Effective.computable_optimal_search AbcInequalityRationals.statement false\ndefeq OAI.NumberTheory.ABC.Effective.computable_optimal_search AbcInequalityFields.statement false\ndefeq OAI.NumberTheory.ABC.Effective.computable_optimal_search AbcInequalityRelative.statement false\ndefeq OAI.NumberTheory.ABC.Effective.effective_abc AbcInequalityRationals.statement false\ndefeq OAI.NumberTheory.ABC.Effective.effective_abc AbcInequalityFields.statement false\ndefeq OAI.NumberTheory.ABC.Effective.effective_abc AbcInequalityRelative.statement false\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nclosure 102349 flagged 0\nfresh kernel replay passed\n",
    "port-fresh": "module=PortAudit imports=10752 mode=fresh\ndefeq DirectArrowW20ZPOrbit.exists_isFrame_of_mem_hermitianDomain ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.exists_isFrame_of_mem_hermitianDomain ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.closed_arithmeticAction_mem ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.closed_arithmeticAction_mem ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.isForm_cosetProd ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.isForm_cosetProd ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.orbit_subvariety_of_closed ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.orbit_subvariety_of_closed ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.orbit_subvariety_of_separating_model ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.orbit_subvariety_of_separating_model ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.pure_orbit_subvariety_of_modelHeights ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.pure_orbit_subvariety_of_modelHeights ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.pure_wellDefined_of_two_clauses ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.pure_wellDefined_of_two_clauses ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.pure_zilberPink_of_two_clauses ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.pure_zilberPink_of_two_clauses ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.mixedShimura_exists_isFrame_of_mem_hermitianDomain ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.mixedShimura_exists_isFrame_of_mem_hermitianDomain ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.mixedShimura_hull_eq_self_of_closed ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.mixedShimura_hull_eq_self_of_closed ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.mixed_closed_hull_clause ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.mixed_closed_hull_clause ZilberPinkHeights.statement false\ndefeq DirectArrowW20ZPOrbit.mixed_zilberPink_of_six_clauses ZilberPinkConjecture.statement false\ndefeq DirectArrowW20ZPOrbit.mixed_zilberPink_of_six_clauses ZilberPinkHeights.statement false\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nclosure 61798 flagged 0\nfresh kernel replay passed\n",
    "vojta-replay-v3": "module=Print_vojta imports=12012 mode=fresh\ndefeq OAI.NumberTheory.Vojta.truncated_height_inequality VojtaConjecture.statement false\ndefeq OAI.NumberTheory.Vojta.height_bound_on_open VojtaConjecture.statement false\ndefeq OAI.NumberTheory.Vojta.strong_bombieri_lang VojtaConjecture.statement false\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nsuffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement\nclosure 154985 flagged 0\nfresh kernel replay passed\n",
    "written-closure": "module=ERHBridge imports=12346 mode=walk\nsuffix ExtendedRiemannHypothesis.statement\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nsuffix OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement\nclosure 129226 flagged 0\n"
  },
  "binaries": {
    "lake": "6f53827dab18010d6c690d14c8401cacabc1db958edb3552a877ed4cf1dd995d",
    "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker": "ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe"
  },
  "bridge_hash": "cd5d3d91ce6e4694ca2a26a21827785298eb39e2f453de3da173d0cb8ab8a9bb",
  "builds": {
    "abc": [
      16,
      "Build completed successfully (4573 jobs).",
      0
    ],
    "effective": [
      317,
      "Build completed successfully (9492 jobs).",
      0
    ],
    "erh": [
      1080,
      "Build completed successfully (10003 jobs).",
      0
    ],
    "formal": [
      1,
      "Build completed successfully (10004 jobs).",
      0
    ],
    "vojta": [
      803,
      "Build completed successfully (6147 jobs).",
      0
    ]
  },
  "checkpoint_sha": {
    "combo": "3b6d12fb30b3693b276ff43939962a48d8153d3eafa5a119e3ae0446011b7605",
    "spot-readonly": "6a776d2fee15bcacf3e32459ada1d46bc96b3d7f31f31ad152dc01be5dd28b2c",
    "support2": "643198030777f353bcf5079eeb6df556a5859c08a64e73ca1f437ac1dcfdd6d9",
    "termination-sanitized": "597f12ced543e9b8acef3be5f437531ab63fae80d7356b8aa2c04ebd5c80336d",
    "volume-readonly": "37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570"
  },
  "checks": {
    "check-abcmatch2": "replaying ABCMatchV2\n",
    "match-audit": "module=ABCMatchV2 imports=11836 mode=recheck\ndefeq ArchiveComparison.radical_identical AbcInequalityRationals.statement false\ndefeq ArchiveComparison.archive_with_external_multiplier AbcInequalityRationals.statement false\ndefeq ArchiveComparison.exact_remaining_bound AbcInequalityRationals.statement false\ndefeq ArchiveComparison.strict_multiplier_gap AbcInequalityRationals.statement false\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nclosure 102257 flagged 0\ntarget kernel replay passed ABCMatchV2 6\n",
    "replay-direct": "replaying DirectArchive_ERH_Bridge\n",
    "replay-w20": "replaying DirectArrow_W20_ZP_OrbitPort_cghart\n",
    "replay-written": "replaying ERHBridge\n"
  },
  "cones": {
    "abc": {
      "graph": "50c24fc0e486b48c3694ee80578d2e6237c788181c9614cc00689cd5960626f4",
      "groups": {
        "LeanSearchClient": 4,
        "OAI": 507,
        "Qq": 14,
        "aesop": 132,
        "batteries": 77,
        "importGraph": 10,
        "mathlib": 3791,
        "plausible": 13,
        "proofwidgets": 10,
        "toolchain": 1552
      },
      "hits": {
        "LeanSearchClient": {
          "initialize": 3,
          "sorry": 4,
          "sorryAx": 1,
          "syntax": 25
        },
        "OAI": {
          "admit": 6,
          "axiom": 1,
          "axioms": 2,
          "partial": 19,
          "syntax": 1
        },
        "Qq": {
          "addDecl": 3,
          "elab": 4,
          "macro": 7,
          "macro_rules": 9,
          "partial": 22,
          "sorry": 2,
          "syntax": 16,
          "unsafe": 2
        },
        "aesop": {
          "addDecl": 1,
          "addDeclToUnfold": 1,
          "admit": 1,
          "elab": 42,
          "implemented_by": 11,
          "initialize": 23,
          "macro": 12,
          "modifyEnv": 2,
          "partial": 64,
          "setEnv": 3,
          "sorry": 4,
          "syntax": 67,
          "unsafe": 90
        },
        "batteries": {
          "@[csimp": 17,
          "addDecl": 12,
          "addDeclarationRangesFromSyntax": 3,
          "axiom": 4,
          "elab": 23,
          "implemented_by": 3,
          "initialize": 25,
          "macro": 17,
          "macro_rules": 15,
          "modifyEnv": 10,
          "partial": 66,
          "setEnv": 1,
          "sorry": 13,
          "syntax": 81,
          "unsafe": 14
        },
        "importGraph": {
          "elab": 5,
          "partial": 4,
          "syntax": 6
        },
        "mathlib": {
          "@[csimp": 13,
          "addAndCompile": 7,
          "addDecl": 18,
          "addDeclarationRangesFromSyntax": 7,
          "admit": 38,
          "axiom": 89,
          "axioms": 107,
          "elab": 157,
          "implemented_by": 1,
          "initialize": 176,
          "macro": 150,
          "macro_rules": 83,
          "modifyEnv": 14,
          "native_decide": 6,
          "ofReduceBool": 1,
          "partial": 872,
          "run_cmd": 9,
          "setEnv": 6,
          "set_option Elab.async": 4,
          "set_option allowUnsafeReducibility": 1,
          "sorry": 120,
          "sorryAx": 10,
          "syntax": 585,
          "unsafe": 132
        },
        "plausible": {
          "admit": 3,
          "elab": 2,
          "initialize": 10,
          "macro": 4,
          "partial": 7,
          "sorry": 1,
          "syntax": 5,
          "unsafe": 2
        },
        "proofwidgets": {
          "addAndCompile": 1,
          "elab": 1,
          "initialize": 2,
          "macro_rules": 1,
          "partial": 7,
          "syntax": 18
        },
        "toolchain": {
          "@[csimp": 87,
          "@[extern": 735,
          "addAndCompile": 11,
          "addDecl": 104,
          "addDeclAux": 4,
          "addDeclCheck": 2,
          "addDeclCore": 12,
          "addDeclName": 4,
          "addDeclToUnfold": 11,
          "addDeclToUnfoldCore": 3,
          "addDeclWithoutChecking": 4,
          "addDeclarationRanges": 3,
          "addDeclarationRangesForBuiltin": 4,
          "addDeclarationRangesFromSyntax": 11,
          "addDecls": 1,
          "admit": 24,
          "axiom": 93,
          "axioms": 55,
          "builtin_initialize": 492,
          "elab": 42,
          "extern": 79,
          "implementedBy": 1,
          "implemented_by": 169,
          "initialize": 52,
          "macro": 452,
          "macro_rules": 165,
          "modifyEnv": 161,
          "native_decide": 9,
          "ofReduceBool": 2,
          "ofReduceNat": 2,
          "partial": 1157,
          "run_cmd": 6,
          "run_elab": 3,
          "setEnv": 35,
          "setImplementedBy": 7,
          "set_option allowUnsafeReducibility": 7,
          "sorry": 188,
          "sorryAx": 36,
          "syntax": 1728,
          "trustCompiler": 3,
          "unsafe": 424
        }
      },
      "modules": 6110
    },
    "effective": {
      "graph": "41f294da8f0dafadc35d05b01e70c9864cca62fb51734cb6f5bc73190f944037",
      "groups": {
        "LeanSearchClient": 4,
        "OAI": 569,
        "Qq": 14,
        "aesop": 132,
        "batteries": 192,
        "importGraph": 10,
        "mathlib": 8530,
        "plausible": 13,
        "proofwidgets": 13,
        "toolchain": 2357
      },
      "hits": {
        "LeanSearchClient": {
          "initialize": 3,
          "sorry": 4,
          "sorryAx": 1,
          "syntax": 25
        },
        "OAI": {
          "admit": 5,
          "axiom": 1,
          "axioms": 2,
          "elab": 2,
          "partial": 52,
          "syntax": 13
        },
        "Qq": {
          "addDecl": 3,
          "elab": 4,
          "macro": 7,
          "macro_rules": 9,
          "partial": 22,
          "sorry": 2,
          "syntax": 16,
          "unsafe": 2
        },
        "aesop": {
          "addDecl": 1,
          "addDeclToUnfold": 1,
          "admit": 1,
          "elab": 42,
          "implemented_by": 11,
          "initialize": 23,
          "macro": 12,
          "modifyEnv": 2,
          "partial": 64,
          "setEnv": 3,
          "sorry": 4,
          "syntax": 67,
          "unsafe": 90
        },
        "batteries": {
          "@[csimp": 19,
          "addDecl": 12,
          "addDeclarationRangesFromSyntax": 3,
          "axiom": 9,
          "axioms": 7,
          "elab": 33,
          "implemented_by": 9,
          "initialize": 26,
          "macro": 21,
          "macro_rules": 15,
          "modifyEnv": 10,
          "partial": 87,
          "setEnv": 1,
          "set_option allowUnsafeReducibility": 1,
          "sorry": 13,
          "syntax": 96,
          "unsafe": 24
        },
        "importGraph": {
          "elab": 5,
          "partial": 4,
          "syntax": 6
        },
        "mathlib": {
          "@[csimp": 16,
          "addAndCompile": 9,
          "addDecl": 21,
          "addDeclToUnfold": 3,
          "addDeclToUnfoldCore": 2,
          "addDeclarationRangesFromSyntax": 7,
          "admit": 56,
          "axiom": 156,
          "axioms": 214,
          "def dedekindZeta": 1,
          "elab": 189,
          "implemented_by": 1,
          "initialize": 203,
          "macro": 217,
          "macro_rules": 99,
          "modifyEnv": 14,
          "native_decide": 6,
          "ofReduceBool": 1,
          "partial": 1484,
          "run_cmd": 11,
          "setEnv": 6,
          "set_option Elab.async": 8,
          "set_option allowUnsafeReducibility": 4,
          "sorry": 137,
          "sorryAx": 13,
          "syntax": 670,
          "unsafe": 201
        },
        "plausible": {
          "admit": 3,
          "elab": 2,
          "initialize": 10,
          "macro": 4,
          "partial": 7,
          "sorry": 1,
          "syntax": 5,
          "unsafe": 2
        },
        "proofwidgets": {
          "addAndCompile": 1,
          "elab": 1,
          "implemented_by": 2,
          "initialize": 3,
          "macro_rules": 1,
          "partial": 7,
          "syntax": 21,
          "unsafe": 2
        },
        "toolchain": {
          "@[csimp": 87,
          "@[extern": 945,
          "addAndCompile": 19,
          "addDecl": 139,
          "addDeclAux": 4,
          "addDeclCheck": 2,
          "addDeclCore": 13,
          "addDeclName": 4,
          "addDeclToUnfold": 11,
          "addDeclToUnfoldCore": 3,
          "addDeclWithoutChecking": 4,
          "addDeclarationRanges": 3,
          "addDeclarationRangesForBuiltin": 6,
          "addDeclarationRangesFromSyntax": 21,
          "addDecls": 2,
          "admit": 26,
          "axiom": 105,
          "axioms": 64,
          "builtin_initialize": 821,
          "elab": 54,
          "extern": 118,
          "implementedBy": 7,
          "implemented_by": 184,
          "initialize": 80,
          "macro": 514,
          "macro_rules": 187,
          "modifyEnv": 215,
          "native_decide": 11,
          "ofReduceBool": 2,
          "ofReduceNat": 2,
          "partial": 1773,
          "run_cmd": 7,
          "run_elab": 4,
          "setEnv": 37,
          "setImplementedBy": 7,
          "set_option allowUnsafeReducibility": 7,
          "sorry": 223,
          "sorryAx": 40,
          "syntax": 1974,
          "trustCompiler": 3,
          "unsafe": 486
        }
      },
      "modules": 11834
    },
    "erh": {
      "graph": "6ba29ac4d533b40d82b508e60129ee13f7a0ef3aabeaf5da6686ad478bed85b1",
      "groups": {
        "LeanSearchClient": 4,
        "OAI": 1080,
        "Qq": 14,
        "aesop": 132,
        "batteries": 192,
        "importGraph": 10,
        "mathlib": 8530,
        "plausible": 13,
        "proofwidgets": 13,
        "toolchain": 2357
      },
      "hits": {
        "LeanSearchClient": {
          "initialize": 3,
          "sorry": 4,
          "sorryAx": 1,
          "syntax": 25
        },
        "OAI": {
          "admit": 5,
          "axiom": 7,
          "axioms": 8,
          "elab": 2,
          "macro": 1,
          "macro_rules": 1,
          "partial": 54,
          "syntax": 22
        },
        "Qq": {
          "addDecl": 3,
          "elab": 4,
          "macro": 7,
          "macro_rules": 9,
          "partial": 22,
          "sorry": 2,
          "syntax": 16,
          "unsafe": 2
        },
        "aesop": {
          "addDecl": 1,
          "addDeclToUnfold": 1,
          "admit": 1,
          "elab": 42,
          "implemented_by": 11,
          "initialize": 23,
          "macro": 12,
          "modifyEnv": 2,
          "partial": 64,
          "setEnv": 3,
          "sorry": 4,
          "syntax": 67,
          "unsafe": 90
        },
        "batteries": {
          "@[csimp": 19,
          "addDecl": 12,
          "addDeclarationRangesFromSyntax": 3,
          "axiom": 9,
          "axioms": 7,
          "elab": 33,
          "implemented_by": 9,
          "initialize": 26,
          "macro": 21,
          "macro_rules": 15,
          "modifyEnv": 10,
          "partial": 87,
          "setEnv": 1,
          "set_option allowUnsafeReducibility": 1,
          "sorry": 13,
          "syntax": 96,
          "unsafe": 24
        },
        "importGraph": {
          "elab": 5,
          "partial": 4,
          "syntax": 6
        },
        "mathlib": {
          "@[csimp": 16,
          "addAndCompile": 9,
          "addDecl": 21,
          "addDeclToUnfold": 3,
          "addDeclToUnfoldCore": 2,
          "addDeclarationRangesFromSyntax": 7,
          "admit": 56,
          "axiom": 156,
          "axioms": 214,
          "def dedekindZeta": 1,
          "elab": 189,
          "implemented_by": 1,
          "initialize": 203,
          "macro": 217,
          "macro_rules": 99,
          "modifyEnv": 14,
          "native_decide": 6,
          "ofReduceBool": 1,
          "partial": 1484,
          "run_cmd": 11,
          "setEnv": 6,
          "set_option Elab.async": 8,
          "set_option allowUnsafeReducibility": 4,
          "sorry": 137,
          "sorryAx": 13,
          "syntax": 670,
          "unsafe": 201
        },
        "plausible": {
          "admit": 3,
          "elab": 2,
          "initialize": 10,
          "macro": 4,
          "partial": 7,
          "sorry": 1,
          "syntax": 5,
          "unsafe": 2
        },
        "proofwidgets": {
          "addAndCompile": 1,
          "elab": 1,
          "implemented_by": 2,
          "initialize": 3,
          "macro_rules": 1,
          "partial": 7,
          "syntax": 21,
          "unsafe": 2
        },
        "toolchain": {
          "@[csimp": 87,
          "@[extern": 945,
          "addAndCompile": 19,
          "addDecl": 139,
          "addDeclAux": 4,
          "addDeclCheck": 2,
          "addDeclCore": 13,
          "addDeclName": 4,
          "addDeclToUnfold": 11,
          "addDeclToUnfoldCore": 3,
          "addDeclWithoutChecking": 4,
          "addDeclarationRanges": 3,
          "addDeclarationRangesForBuiltin": 6,
          "addDeclarationRangesFromSyntax": 21,
          "addDecls": 2,
          "admit": 26,
          "axiom": 105,
          "axioms": 64,
          "builtin_initialize": 821,
          "elab": 54,
          "extern": 118,
          "implementedBy": 7,
          "implemented_by": 184,
          "initialize": 80,
          "macro": 514,
          "macro_rules": 187,
          "modifyEnv": 215,
          "native_decide": 11,
          "ofReduceBool": 2,
          "ofReduceNat": 2,
          "partial": 1773,
          "run_cmd": 7,
          "run_elab": 4,
          "setEnv": 37,
          "setImplementedBy": 7,
          "set_option allowUnsafeReducibility": 7,
          "sorry": 223,
          "sorryAx": 40,
          "syntax": 1974,
          "trustCompiler": 3,
          "unsafe": 486
        }
      },
      "modules": 12345
    },
    "formal": {
      "graph": "05ebfd40336707a46966270acf0142f456b2d7537c0cb07cd42510166909cfac",
      "groups": {
        "LeanSearchClient": 4,
        "OAI": 1081,
        "Qq": 14,
        "aesop": 132,
        "batteries": 192,
        "importGraph": 10,
        "mathlib": 8530,
        "plausible": 13,
        "proofwidgets": 13,
        "toolchain": 2357
      },
      "hits": {
        "LeanSearchClient": {
          "initialize": 3,
          "sorry": 4,
          "sorryAx": 1,
          "syntax": 25
        },
        "OAI": {
          "admit": 5,
          "axiom": 7,
          "axioms": 8,
          "elab": 2,
          "macro": 1,
          "macro_rules": 1,
          "partial": 54,
          "syntax": 22
        },
        "Qq": {
          "addDecl": 3,
          "elab": 4,
          "macro": 7,
          "macro_rules": 9,
          "partial": 22,
          "sorry": 2,
          "syntax": 16,
          "unsafe": 2
        },
        "aesop": {
          "addDecl": 1,
          "addDeclToUnfold": 1,
          "admit": 1,
          "elab": 42,
          "implemented_by": 11,
          "initialize": 23,
          "macro": 12,
          "modifyEnv": 2,
          "partial": 64,
          "setEnv": 3,
          "sorry": 4,
          "syntax": 67,
          "unsafe": 90
        },
        "batteries": {
          "@[csimp": 19,
          "addDecl": 12,
          "addDeclarationRangesFromSyntax": 3,
          "axiom": 9,
          "axioms": 7,
          "elab": 33,
          "implemented_by": 9,
          "initialize": 26,
          "macro": 21,
          "macro_rules": 15,
          "modifyEnv": 10,
          "partial": 87,
          "setEnv": 1,
          "set_option allowUnsafeReducibility": 1,
          "sorry": 13,
          "syntax": 96,
          "unsafe": 24
        },
        "importGraph": {
          "elab": 5,
          "partial": 4,
          "syntax": 6
        },
        "mathlib": {
          "@[csimp": 16,
          "addAndCompile": 9,
          "addDecl": 21,
          "addDeclToUnfold": 3,
          "addDeclToUnfoldCore": 2,
          "addDeclarationRangesFromSyntax": 7,
          "admit": 56,
          "axiom": 156,
          "axioms": 214,
          "def dedekindZeta": 1,
          "elab": 189,
          "implemented_by": 1,
          "initialize": 203,
          "macro": 217,
          "macro_rules": 99,
          "modifyEnv": 14,
          "native_decide": 6,
          "ofReduceBool": 1,
          "partial": 1484,
          "run_cmd": 11,
          "setEnv": 6,
          "set_option Elab.async": 8,
          "set_option allowUnsafeReducibility": 4,
          "sorry": 137,
          "sorryAx": 13,
          "syntax": 670,
          "unsafe": 201
        },
        "plausible": {
          "admit": 3,
          "elab": 2,
          "initialize": 10,
          "macro": 4,
          "partial": 7,
          "sorry": 1,
          "syntax": 5,
          "unsafe": 2
        },
        "proofwidgets": {
          "addAndCompile": 1,
          "elab": 1,
          "implemented_by": 2,
          "initialize": 3,
          "macro_rules": 1,
          "partial": 7,
          "syntax": 21,
          "unsafe": 2
        },
        "toolchain": {
          "@[csimp": 87,
          "@[extern": 945,
          "addAndCompile": 19,
          "addDecl": 139,
          "addDeclAux": 4,
          "addDeclCheck": 2,
          "addDeclCore": 13,
          "addDeclName": 4,
          "addDeclToUnfold": 11,
          "addDeclToUnfoldCore": 3,
          "addDeclWithoutChecking": 4,
          "addDeclarationRanges": 3,
          "addDeclarationRangesForBuiltin": 6,
          "addDeclarationRangesFromSyntax": 21,
          "addDecls": 2,
          "admit": 26,
          "axiom": 105,
          "axioms": 64,
          "builtin_initialize": 821,
          "elab": 54,
          "extern": 118,
          "implementedBy": 7,
          "implemented_by": 184,
          "initialize": 80,
          "macro": 514,
          "macro_rules": 187,
          "modifyEnv": 215,
          "native_decide": 11,
          "ofReduceBool": 2,
          "ofReduceNat": 2,
          "partial": 1773,
          "run_cmd": 7,
          "run_elab": 4,
          "setEnv": 37,
          "setImplementedBy": 7,
          "set_option allowUnsafeReducibility": 7,
          "sorry": 223,
          "sorryAx": 40,
          "syntax": 1974,
          "trustCompiler": 3,
          "unsafe": 486
        }
      },
      "modules": 12346
    },
    "schanuel": {
      "graph": "9740ba70e4b5b2f2f7b04a51ae7bfdc5900d241aaa53f2c072084b62930ba315",
      "groups": {
        "LeanSearchClient": 4,
        "OAI": 5984,
        "Qq": 14,
        "aesop": 132,
        "batteries": 192,
        "importGraph": 10,
        "mathlib": 8530,
        "plausible": 13,
        "proofwidgets": 13,
        "toolchain": 2357
      },
      "hits": {
        "LeanSearchClient": {
          "initialize": 3,
          "sorry": 4,
          "sorryAx": 1,
          "syntax": 25
        },
        "OAI": {
          "admit": 29,
          "axiom": 4,
          "axioms": 27,
          "elab": 30,
          "initialize": 6,
          "macro": 74,
          "partial": 150,
          "syntax": 77
        },
        "Qq": {
          "addDecl": 3,
          "elab": 4,
          "macro": 7,
          "macro_rules": 9,
          "partial": 22,
          "sorry": 2,
          "syntax": 16,
          "unsafe": 2
        },
        "aesop": {
          "addDecl": 1,
          "addDeclToUnfold": 1,
          "admit": 1,
          "elab": 42,
          "implemented_by": 11,
          "initialize": 23,
          "macro": 12,
          "modifyEnv": 2,
          "partial": 64,
          "setEnv": 3,
          "sorry": 4,
          "syntax": 67,
          "unsafe": 90
        },
        "batteries": {
          "@[csimp": 19,
          "addDecl": 12,
          "addDeclarationRangesFromSyntax": 3,
          "axiom": 9,
          "axioms": 7,
          "elab": 33,
          "implemented_by": 9,
          "initialize": 26,
          "macro": 21,
          "macro_rules": 15,
          "modifyEnv": 10,
          "partial": 87,
          "setEnv": 1,
          "set_option allowUnsafeReducibility": 1,
          "sorry": 13,
          "syntax": 96,
          "unsafe": 24
        },
        "importGraph": {
          "elab": 5,
          "partial": 4,
          "syntax": 6
        },
        "mathlib": {
          "@[csimp": 16,
          "addAndCompile": 9,
          "addDecl": 21,
          "addDeclToUnfold": 3,
          "addDeclToUnfoldCore": 2,
          "addDeclarationRangesFromSyntax": 7,
          "admit": 56,
          "axiom": 156,
          "axioms": 214,
          "def dedekindZeta": 1,
          "elab": 189,
          "implemented_by": 1,
          "initialize": 203,
          "macro": 217,
          "macro_rules": 99,
          "modifyEnv": 14,
          "native_decide": 6,
          "ofReduceBool": 1,
          "partial": 1484,
          "run_cmd": 11,
          "setEnv": 6,
          "set_option Elab.async": 8,
          "set_option allowUnsafeReducibility": 4,
          "sorry": 137,
          "sorryAx": 13,
          "syntax": 670,
          "unsafe": 201
        },
        "plausible": {
          "admit": 3,
          "elab": 2,
          "initialize": 10,
          "macro": 4,
          "partial": 7,
          "sorry": 1,
          "syntax": 5,
          "unsafe": 2
        },
        "proofwidgets": {
          "addAndCompile": 1,
          "elab": 1,
          "implemented_by": 2,
          "initialize": 3,
          "macro_rules": 1,
          "partial": 7,
          "syntax": 21,
          "unsafe": 2
        },
        "toolchain": {
          "@[csimp": 87,
          "@[extern": 945,
          "addAndCompile": 19,
          "addDecl": 139,
          "addDeclAux": 4,
          "addDeclCheck": 2,
          "addDeclCore": 13,
          "addDeclName": 4,
          "addDeclToUnfold": 11,
          "addDeclToUnfoldCore": 3,
          "addDeclWithoutChecking": 4,
          "addDeclarationRanges": 3,
          "addDeclarationRangesForBuiltin": 6,
          "addDeclarationRangesFromSyntax": 21,
          "addDecls": 2,
          "admit": 26,
          "axiom": 105,
          "axioms": 64,
          "builtin_initialize": 821,
          "elab": 54,
          "extern": 118,
          "implementedBy": 7,
          "implemented_by": 184,
          "initialize": 80,
          "macro": 514,
          "macro_rules": 187,
          "modifyEnv": 215,
          "native_decide": 11,
          "ofReduceBool": 2,
          "ofReduceNat": 2,
          "partial": 1773,
          "run_cmd": 7,
          "run_elab": 4,
          "setEnv": 37,
          "setImplementedBy": 7,
          "set_option allowUnsafeReducibility": 7,
          "sorry": 223,
          "sorryAx": 40,
          "syntax": 1974,
          "trustCompiler": 3,
          "unsafe": 486
        }
      },
      "modules": 17249
    },
    "vojta": {
      "graph": "85adcbd71c7ae5ca0b6919bef029b714cc3075835d4254360e60850bbd9814f0",
      "groups": {
        "LeanSearchClient": 4,
        "OAI": 1266,
        "Qq": 14,
        "aesop": 132,
        "batteries": 77,
        "importGraph": 10,
        "mathlib": 4606,
        "plausible": 13,
        "proofwidgets": 10,
        "toolchain": 1552
      },
      "hits": {
        "LeanSearchClient": {
          "initialize": 3,
          "sorry": 4,
          "sorryAx": 1,
          "syntax": 25
        },
        "OAI": {
          "admit": 14,
          "axiom": 1,
          "axioms": 7,
          "macro": 1,
          "partial": 39,
          "syntax": 4
        },
        "Qq": {
          "addDecl": 3,
          "elab": 4,
          "macro": 7,
          "macro_rules": 9,
          "partial": 22,
          "sorry": 2,
          "syntax": 16,
          "unsafe": 2
        },
        "aesop": {
          "addDecl": 1,
          "addDeclToUnfold": 1,
          "admit": 1,
          "elab": 42,
          "implemented_by": 11,
          "initialize": 23,
          "macro": 12,
          "modifyEnv": 2,
          "partial": 64,
          "setEnv": 3,
          "sorry": 4,
          "syntax": 67,
          "unsafe": 90
        },
        "batteries": {
          "@[csimp": 17,
          "addDecl": 12,
          "addDeclarationRangesFromSyntax": 3,
          "axiom": 4,
          "elab": 23,
          "implemented_by": 3,
          "initialize": 25,
          "macro": 17,
          "macro_rules": 15,
          "modifyEnv": 10,
          "partial": 66,
          "setEnv": 1,
          "sorry": 13,
          "syntax": 81,
          "unsafe": 14
        },
        "importGraph": {
          "elab": 5,
          "partial": 4,
          "syntax": 6
        },
        "mathlib": {
          "@[csimp": 13,
          "addAndCompile": 7,
          "addDecl": 18,
          "addDeclarationRangesFromSyntax": 7,
          "admit": 41,
          "axiom": 118,
          "axioms": 127,
          "elab": 163,
          "implemented_by": 1,
          "initialize": 178,
          "macro": 158,
          "macro_rules": 85,
          "modifyEnv": 14,
          "native_decide": 6,
          "ofReduceBool": 1,
          "partial": 968,
          "run_cmd": 9,
          "setEnv": 6,
          "set_option Elab.async": 4,
          "set_option allowUnsafeReducibility": 1,
          "sorry": 120,
          "sorryAx": 10,
          "syntax": 591,
          "unsafe": 132
        },
        "plausible": {
          "admit": 3,
          "elab": 2,
          "initialize": 10,
          "macro": 4,
          "partial": 7,
          "sorry": 1,
          "syntax": 5,
          "unsafe": 2
        },
        "proofwidgets": {
          "addAndCompile": 1,
          "elab": 1,
          "initialize": 2,
          "macro_rules": 1,
          "partial": 7,
          "syntax": 18
        },
        "toolchain": {
          "@[csimp": 87,
          "@[extern": 735,
          "addAndCompile": 11,
          "addDecl": 104,
          "addDeclAux": 4,
          "addDeclCheck": 2,
          "addDeclCore": 12,
          "addDeclName": 4,
          "addDeclToUnfold": 11,
          "addDeclToUnfoldCore": 3,
          "addDeclWithoutChecking": 4,
          "addDeclarationRanges": 3,
          "addDeclarationRangesForBuiltin": 4,
          "addDeclarationRangesFromSyntax": 11,
          "addDecls": 1,
          "admit": 24,
          "axiom": 93,
          "axioms": 55,
          "builtin_initialize": 492,
          "elab": 42,
          "extern": 79,
          "implementedBy": 1,
          "implemented_by": 169,
          "initialize": 52,
          "macro": 452,
          "macro_rules": 165,
          "modifyEnv": 161,
          "native_decide": 9,
          "ofReduceBool": 2,
          "ofReduceNat": 2,
          "partial": 1157,
          "run_cmd": 6,
          "run_elab": 3,
          "setEnv": 35,
          "setImplementedBy": 7,
          "set_option allowUnsafeReducibility": 7,
          "sorry": 188,
          "sorryAx": 36,
          "syntax": 1728,
          "trustCompiler": 3,
          "unsafe": 424
        }
      },
      "modules": 7684
    },
    "zp": {
      "graph": "62a6bd97a870316f8eb54c2591de78b39510f2cadb2485be2e12ad77b411abc6",
      "groups": {
        "LeanSearchClient": 4,
        "OAI": 13808,
        "Qq": 14,
        "aesop": 132,
        "batteries": 192,
        "importGraph": 10,
        "mathlib": 8530,
        "plausible": 13,
        "proofwidgets": 13,
        "toolchain": 2357
      },
      "hits": {
        "LeanSearchClient": {
          "initialize": 3,
          "sorry": 4,
          "sorryAx": 1,
          "syntax": 25
        },
        "OAI": {
          "admit": 66,
          "axiom": 15,
          "axioms": 43,
          "elab": 69,
          "initialize": 11,
          "macro": 321,
          "macro_rules": 1,
          "partial": 227,
          "syntax": 242
        },
        "Qq": {
          "addDecl": 3,
          "elab": 4,
          "macro": 7,
          "macro_rules": 9,
          "partial": 22,
          "sorry": 2,
          "syntax": 16,
          "unsafe": 2
        },
        "aesop": {
          "addDecl": 1,
          "addDeclToUnfold": 1,
          "admit": 1,
          "elab": 42,
          "implemented_by": 11,
          "initialize": 23,
          "macro": 12,
          "modifyEnv": 2,
          "partial": 64,
          "setEnv": 3,
          "sorry": 4,
          "syntax": 67,
          "unsafe": 90
        },
        "batteries": {
          "@[csimp": 19,
          "addDecl": 12,
          "addDeclarationRangesFromSyntax": 3,
          "axiom": 9,
          "axioms": 7,
          "elab": 33,
          "implemented_by": 9,
          "initialize": 26,
          "macro": 21,
          "macro_rules": 15,
          "modifyEnv": 10,
          "partial": 87,
          "setEnv": 1,
          "set_option allowUnsafeReducibility": 1,
          "sorry": 13,
          "syntax": 96,
          "unsafe": 24
        },
        "importGraph": {
          "elab": 5,
          "partial": 4,
          "syntax": 6
        },
        "mathlib": {
          "@[csimp": 16,
          "addAndCompile": 9,
          "addDecl": 21,
          "addDeclToUnfold": 3,
          "addDeclToUnfoldCore": 2,
          "addDeclarationRangesFromSyntax": 7,
          "admit": 56,
          "axiom": 156,
          "axioms": 214,
          "def dedekindZeta": 1,
          "elab": 189,
          "implemented_by": 1,
          "initialize": 203,
          "macro": 217,
          "macro_rules": 99,
          "modifyEnv": 14,
          "native_decide": 6,
          "ofReduceBool": 1,
          "partial": 1484,
          "run_cmd": 11,
          "setEnv": 6,
          "set_option Elab.async": 8,
          "set_option allowUnsafeReducibility": 4,
          "sorry": 137,
          "sorryAx": 13,
          "syntax": 670,
          "unsafe": 201
        },
        "plausible": {
          "admit": 3,
          "elab": 2,
          "initialize": 10,
          "macro": 4,
          "partial": 7,
          "sorry": 1,
          "syntax": 5,
          "unsafe": 2
        },
        "proofwidgets": {
          "addAndCompile": 1,
          "elab": 1,
          "implemented_by": 2,
          "initialize": 3,
          "macro_rules": 1,
          "partial": 7,
          "syntax": 21,
          "unsafe": 2
        },
        "toolchain": {
          "@[csimp": 87,
          "@[extern": 945,
          "addAndCompile": 19,
          "addDecl": 139,
          "addDeclAux": 4,
          "addDeclCheck": 2,
          "addDeclCore": 13,
          "addDeclName": 4,
          "addDeclToUnfold": 11,
          "addDeclToUnfoldCore": 3,
          "addDeclWithoutChecking": 4,
          "addDeclarationRanges": 3,
          "addDeclarationRangesForBuiltin": 6,
          "addDeclarationRangesFromSyntax": 21,
          "addDecls": 2,
          "admit": 26,
          "axiom": 105,
          "axioms": 64,
          "builtin_initialize": 821,
          "elab": 54,
          "extern": 118,
          "implementedBy": 7,
          "implemented_by": 184,
          "initialize": 80,
          "macro": 514,
          "macro_rules": 187,
          "modifyEnv": 215,
          "native_decide": 11,
          "ofReduceBool": 2,
          "ofReduceNat": 2,
          "partial": 1773,
          "run_cmd": 7,
          "run_elab": 4,
          "setEnv": 37,
          "setImplementedBy": 7,
          "set_option allowUnsafeReducibility": 7,
          "sorry": 223,
          "sorryAx": 40,
          "syntax": 1974,
          "trustCompiler": 3,
          "unsafe": 486
        }
      },
      "modules": 25073
    }
  },
  "drivers": {
    "Audit": "import Lean\nimport Lean.Replay\nopen Lean\ndef mustFind (env : Environment) (n : Name) : IO ConstantInfo := do\n  let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!\"missing {n}\"\n  return ci\ndef zeroType (ci : ConstantInfo) : Expr :=\n  ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)\ndef main (args : List String) : IO Unit := do\n  let mod :: mode :: ns :: others := args | throw <| IO.userError \"args\"\n  let roots := (ns.splitOn \",\").map String.toName\n  initSearchPath (\u2190 findSysroot)\n  let env \u2190 importModules #[{module := mod.toName}] {} 0 (loadExts := mode == \"attr\") (level := .private)\n  IO.println s!\"module={mod} imports={env.header.moduleNames.size} mode={mode}\"\n  for n in roots do\n    let c \u2190 mustFind env n\n    unless c matches .thmInfo _ do throw <| IO.userError s!\"not theorem {n}\"\n    for d in others do\n      let t \u2190 mustFind env d.toName\n      match Kernel.isDefEq env {} (zeroType c) (zeroType t) with\n      | .ok b => IO.println s!\"defeq {n} {d} {b}\"\n      | .error _ => throw <| IO.userError s!\"defeq exception {n} {d}\"\n  let mut todo := roots\n  let mut seen : Std.HashMap Name ConstantInfo := {}\n  let mut violations := 0\n  while !todo.isEmpty do\n    let n := todo.head!\n    todo := todo.tail!\n    if seen.contains n then continue\n    let ci \u2190 mustFind env n\n    seen := seen.insert n ci\n    if let .axiomInfo _ := ci then\n      IO.println s!\"axiom {n}\"\n      unless [`propext, `Classical.choice, `Quot.sound].contains n do violations := violations + 1\n    if ci.isUnsafe || ci.isPartial || n == `sorryAx || n == `Lean.ofReduceBool || n == `Lean.trustCompiler || n == `Lean.ofReduceNat || n.toString.endsWith \".statement\" && !roots.contains n then\n      IO.println s!\"review {n} unsafe={ci.isUnsafe} partial={ci.isPartial}\"\n      violations := violations + 1\n    if mode == \"attr\" then\n      if let some alt := Compiler.getImplementedBy? env n then IO.println s!\"implemented_by {n} {alt}\"\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then todo := dep :: todo\n    if let .inductInfo ind := ci then todo := ind.all ++ todo\n  IO.println s!\"closure {seen.size} flagged {violations}\"\n  (\u2190 IO.getStdout).flush\n  if violations != 0 then throw <| IO.userError \"review required\"\n  if mode == \"fresh\" then\n    let rebuilt \u2190 (\u2190 mkEmptyEnvironment).toKernelEnv.replay seen\n    for n in roots do\n      unless (rebuilt.find? n).isSome do throw <| IO.userError s!\"not replayed {n}\"\n    IO.println \"fresh kernel replay passed\"\n\n",
    "AuditV2": "import Lean\nimport Lean.Replay\nopen Lean\ndef mustFind (env : Environment) (n : Name) : IO ConstantInfo := do\n  let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!\"missing {n}\"\n  return ci\ndef zeroType (ci : ConstantInfo) : Expr :=\n  ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)\ndef main (args : List String) : IO Unit := do\n  let mod :: mode :: ns :: others := args | throw <| IO.userError \"args\"\n  let roots := (ns.splitOn \",\").map String.toName\n  initSearchPath (\u2190 findSysroot)\n  let env \u2190 importModules #[{module := mod.toName}] {} 0 (loadExts := mode == \"attr\") (level := .private)\n  IO.println s!\"module={mod} imports={env.header.moduleNames.size} mode={mode}\"\n  for n in roots do\n    let c \u2190 mustFind env n\n    unless c matches .thmInfo _ do throw <| IO.userError s!\"not theorem {n}\"\n    for d in others do\n      let t \u2190 mustFind env d.toName\n      match Kernel.isDefEq env {} (zeroType c) (zeroType t) with\n      | .ok b => IO.println s!\"defeq {n} {d} {b}\"\n      | .error _ => throw <| IO.userError s!\"defeq exception {n} {d}\"\n  let mut todo := roots\n  let mut seen : Std.HashMap Name ConstantInfo := {}\n  let mut violations := 0\n  while !todo.isEmpty do\n    let n := todo.head!\n    todo := todo.tail!\n    if seen.contains n then continue\n    let ci \u2190 mustFind env n\n    seen := seen.insert n ci\n    if let .axiomInfo _ := ci then\n      IO.println s!\"axiom {n}\"\n      unless [`propext, `Classical.choice, `Quot.sound].contains n do violations := violations + 1\n    if n.toString.endsWith \".statement\" then IO.println s!\"suffix {n}\"\n    if ci.isUnsafe || ci.isPartial || n == `sorryAx || n == `Lean.ofReduceBool || n == `Lean.trustCompiler || n == `Lean.ofReduceNat || (n.toString.endsWith \".statement\" && !roots.contains n && n != `OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement) then\n      IO.println s!\"review {n} unsafe={ci.isUnsafe} partial={ci.isPartial}\"\n      violations := violations + 1\n    if mode == \"attr\" then\n      if let some alt := Compiler.getImplementedBy? env n then IO.println s!\"implemented_by {n} {alt}\"\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then todo := dep :: todo\n    if let .inductInfo ind := ci then todo := ind.all ++ todo\n  IO.println s!\"closure {seen.size} flagged {violations}\"\n  (\u2190 IO.getStdout).flush\n  if violations != 0 then throw <| IO.userError \"review required\"\n  if mode == \"fresh\" then\n    let rebuilt \u2190 (\u2190 mkEmptyEnvironment).toKernelEnv.replay seen\n    for n in roots do\n      unless (rebuilt.find? n).isSome do throw <| IO.userError s!\"not replayed {n}\"\n    IO.println \"fresh kernel replay passed\"\n\n",
    "AuditV3": "import Lean\nimport Lean.Replay\nopen Lean\ndef mustFind (env : Environment) (n : Name) : IO ConstantInfo := do\n  let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!\"missing {n}\"\n  return ci\ndef zeroType (ci : ConstantInfo) : Expr :=\n  ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)\ndef main (args : List String) : IO Unit := do\n  let mod :: mode :: ns :: others := args | throw <| IO.userError \"args\"\n  let roots := (ns.splitOn \",\").map String.toName\n  initSearchPath (\u2190 findSysroot)\n  let env \u2190 importModules #[{module := mod.toName}] {} 0 (loadExts := mode == \"attr\") (level := .private)\n  IO.println s!\"module={mod} imports={env.header.moduleNames.size} mode={mode}\"\n  for n in roots do\n    let c \u2190 mustFind env n\n    unless c matches .thmInfo _ do throw <| IO.userError s!\"not theorem {n}\"\n    for d in others do\n      let t \u2190 mustFind env d.toName\n      match Kernel.isDefEq env {} (zeroType c) (zeroType t) with\n      | .ok b => IO.println s!\"defeq {n} {d} {b}\"\n      | .error _ => throw <| IO.userError s!\"defeq exception {n} {d}\"\n  let mut todo := roots\n  let mut seen : Std.HashMap Name ConstantInfo := {}\n  let mut violations := 0\n  while !todo.isEmpty do\n    let n := todo.head!\n    todo := todo.tail!\n    if seen.contains n then continue\n    let ci \u2190 mustFind env n\n    seen := seen.insert n ci\n    if let .axiomInfo _ := ci then\n      IO.println s!\"axiom {n}\"\n      unless [`propext, `Classical.choice, `Quot.sound].contains n do violations := violations + 1\n    if n.toString.endsWith \".statement\" then IO.println s!\"suffix {n}\"\n    if ci.isUnsafe || ci.isPartial || n == `sorryAx || n == `Lean.ofReduceBool || n == `Lean.trustCompiler || n == `Lean.ofReduceNat || (n.toString.endsWith \".statement\" && !roots.contains n && n.toString != \"_private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement\" && n != `OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement) then\n      IO.println s!\"review {n} unsafe={ci.isUnsafe} partial={ci.isPartial}\"\n      violations := violations + 1\n    if mode == \"attr\" then\n      if let some alt := Compiler.getImplementedBy? env n then IO.println s!\"implemented_by {n} {alt}\"\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then todo := dep :: todo\n    if let .inductInfo ind := ci then todo := ind.all ++ todo\n  IO.println s!\"closure {seen.size} flagged {violations}\"\n  (\u2190 IO.getStdout).flush\n  if violations != 0 then throw <| IO.userError \"review required\"\n  if mode == \"fresh\" then\n    let rebuilt \u2190 (\u2190 mkEmptyEnvironment).toKernelEnv.replay seen\n    for n in roots do\n      unless (rebuilt.find? n).isSome do throw <| IO.userError s!\"not replayed {n}\"\n    IO.println \"fresh kernel replay passed\"\n\n",
    "AuditV4": "import Lean\nimport Lean.Replay\nopen Lean\ndef mustFind (env : Environment) (n : Name) : IO ConstantInfo := do\n  let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!\"missing {n}\"\n  return ci\ndef zeroType (ci : ConstantInfo) : Expr :=\n  ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)\ndef main (args : List String) : IO Unit := do\n  let mod :: mode :: ns :: others := args | throw <| IO.userError \"args\"\n  let roots := (ns.splitOn \",\").map String.toName\n  initSearchPath (\u2190 findSysroot)\n  let env \u2190 importModules #[{module := mod.toName}] {} 0 (loadExts := mode == \"attr\") (level := .private)\n  IO.println s!\"module={mod} imports={env.header.moduleNames.size} mode={mode}\"\n  for n in roots do\n    let c \u2190 mustFind env n\n    unless c matches .thmInfo _ do throw <| IO.userError s!\"not theorem {n}\"\n    for d in others do\n      let t \u2190 mustFind env d.toName\n      match Kernel.isDefEq env {} (zeroType c) (zeroType t) with\n      | .ok b => IO.println s!\"defeq {n} {d} {b}\"\n      | .error _ => throw <| IO.userError s!\"defeq exception {n} {d}\"\n  let mut todo := roots\n  let mut seen : Std.HashMap Name ConstantInfo := {}\n  let mut violations := 0\n  while !todo.isEmpty do\n    let n := todo.head!\n    todo := todo.tail!\n    if seen.contains n then continue\n    let ci \u2190 mustFind env n\n    seen := seen.insert n ci\n    if let .axiomInfo _ := ci then\n      IO.println s!\"axiom {n}\"\n      unless [`propext, `Classical.choice, `Quot.sound].contains n do violations := violations + 1\n    if n.toString.endsWith \".statement\" then IO.println s!\"suffix {n}\"\n    if ci.isUnsafe || ci.isPartial || n == `sorryAx || n == `Lean.ofReduceBool || n == `Lean.trustCompiler || n == `Lean.ofReduceNat || (n.toString.endsWith \".statement\" && !roots.contains n && n.toString != \"_private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement\" && n != `OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement) then\n      IO.println s!\"review {n} unsafe={ci.isUnsafe} partial={ci.isPartial}\"\n      violations := violations + 1\n    if mode == \"attr\" then\n      if let some alt := Compiler.getImplementedBy? env n then IO.println s!\"implemented_by {n} {alt}\"\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then todo := dep :: todo\n    if let .inductInfo ind := ci then todo := ind.all ++ todo\n  IO.println s!\"closure {seen.size} flagged {violations}\"\n  (\u2190 IO.getStdout).flush\n  if violations != 0 then throw <| IO.userError \"review required\"\n  if mode == \"fresh\" then\n    let rebuilt \u2190 (\u2190 mkEmptyEnvironment).toKernelEnv.replay seen\n    for n in roots do\n      unless (rebuilt.find? n).isSome do throw <| IO.userError s!\"not replayed {n}\"\n    IO.println \"fresh kernel replay passed\"\n  if mode == \"recheck\" then\n    let rootName := roots.head!\n    let some idx := env.getModuleIdxFor? rootName | throw <| IO.userError \"no origin\"\n    let origin := env.header.moduleNames[idx.toNat]!\n    let md := env.header.moduleData[idx.toNat]!\n    let mut localDecls : Std.HashMap Name ConstantInfo := {}\n    for n in md.constNames, ci in md.constants do localDecls := localDecls.insert n ci\n    let prior \u2190 importModules md.imports {} 0 (loadExts := false) (level := .private)\n    for n in roots do\n      unless localDecls.contains n && (prior.toKernelEnv.find? n).isNone do\n        throw <| IO.userError s!\"unexpected declaration origin {n}\"\n    let rebuilt \u2190 prior.toKernelEnv.replay localDecls\n    for n in roots do\n      unless (rebuilt.find? n).isSome do throw <| IO.userError s!\"missing after replay {n}\"\n    IO.println s!\"target kernel replay passed {origin} {localDecls.size}\"\n\n",
    "Control": "import ExtendedRiemannHypothesis\nimport AbcInequalityRationals\nimport AbcInequalityFields\nimport AbcInequalityRelative\nimport VojtaConjecture\nimport ZilberPinkConjecture\nimport ZilberPinkHeights\nopen NumberField\ntheorem zeta_body (F : Type) [Field F] [NumberField F] (s : \u2102) :\n    NumberField.dedekindZeta F s =\n      LSeries (fun n \u21a6 Nat.card {I : Ideal (\ud835\udcde F) // Ideal.absNorm I = n}) s := rfl\n#print axioms zeta_body\n#print axioms ExtendedRiemannHypothesis.statement\n#print axioms AbcInequalityRationals.statement\n#print axioms AbcInequalityFields.statement\n#print axioms AbcInequalityRelative.statement\n#print axioms VojtaConjecture.statement\n#print axioms ZilberPinkConjecture.statement\n#print axioms ZilberPinkHeights.statement\n\n",
    "Headers": "import Lean.Elab.ParseImportsFast\nimport Lean.Util.Path\nopen Lean\ndef main (args : List String) : IO Unit := do\n  let some input \u2190 IO.getEnv \"SOURCE_ROOTS\" | throw <| IO.userError \"SOURCE_ROOTS missing\"\n  let sp := System.SearchPath.parse input\n  let mut todo := args.map String.toName\n  let mut seen : Std.HashSet Name := {}\n  while !todo.isEmpty do\n    let m := todo.head!\n    todo := todo.tail!\n    if seen.contains m then continue\n    seen := seen.insert m\n    let path \u2190 findLean sp m\n    let header \u2190 parseImports' (\u2190 IO.FS.readFile path) path.toString\n    let imps := header.imports.toList.map (\u00b7.module)\n    IO.println s!\"{m}\\t{path}\\t{String.intercalate \",\" (imps.map toString)}\"\n    todo := imps ++ todo\n\n",
    "Inventory": "import OAI.NumberTheory.ExtendedRiemannHypothesis.Main\nopen Lean\nset_option maxHeartbeats 80000000 in\nrun_cmd do\n  let env \u2190 getEnv\n  for mod in env.header.moduleNames, data in env.header.moduleData do\n    IO.println s!\"module\\t{mod}\"\n    for c in data.constants do\n      if c.isUnsafe then IO.println s!\"unsafe\\t{mod}\\t{c.name}\"\n      if c.isPartial then IO.println s!\"partial\\t{mod}\\t{c.name}\"\n      if let .axiomInfo _ := c then IO.println s!\"axiom\\t{mod}\\t{c.name}\"\n      if let some alt := Compiler.getImplementedBy? env c.name then IO.println s!\"implemented_by\\t{mod}\\t{c.name}\\t{alt}\"\n      if mod.getRoot == `OAI then\n        for n in c.getUsedConstantsAsSet do\n          if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n then\n            IO.println s!\"forbidden\\t{mod}\\t{c.name}\\t{n}\"\n",
    "Matrix": "import Lean\nopen Lean\ndef checkedType (env : Environment) (n : Name) : IO Expr := do\n  let some (.thmInfo ci) := env.toKernelEnv.find? n | throw <| IO.userError s!\"not a theorem {n}\"\n  return ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)\ndef main (args : List String) : IO Unit := do\n  let mod :: ns :: archive := args | throw <| IO.userError \"args\"\n  unless archive.length == 41 do throw <| IO.userError \"incomplete\"\n  let imports := (mod :: archive).toArray.map fun m => ({module := m.toName} : Import)\n  initSearchPath (\u2190 findSysroot)\n  let env \u2190 importModules imports {} 0 (loadExts := false) (level := .private)\n  for a in archive do\n    let p \u2190 checkedType env (a.toName ++ `statement)\n    unless p == mkConst (a.toName ++ `Statement) do throw <| IO.userError s!\"unexpected archive type {a}\"\n  for n in (ns.splitOn \",\").map String.toName do\n    let p \u2190 checkedType env n\n    for a in archive do\n      let q \u2190 checkedType env (a.toName ++ `statement)\n      match Kernel.isDefEq env {} p q with\n      | .ok b => IO.println s!\"{n} {a}.Statement {b}\"\n      | .error _ => throw <| IO.userError s!\"kernel exception {n} {a}\"\n\n",
    "PortAudit": "import DirectArrow_W20_ZP_OrbitPort_cghart\n#print axioms DirectArrowW20ZPOrbit.exists_isFrame_of_mem_hermitianDomain\n#print axioms DirectArrowW20ZPOrbit.closed_arithmeticAction_mem\n#print axioms DirectArrowW20ZPOrbit.isForm_cosetProd\n#print axioms DirectArrowW20ZPOrbit.orbit_subvariety_of_closed\n#print axioms DirectArrowW20ZPOrbit.orbit_subvariety_of_separating_model\n#print axioms DirectArrowW20ZPOrbit.pure_orbit_subvariety_of_modelHeights\n#print axioms DirectArrowW20ZPOrbit.pure_wellDefined_of_two_clauses\n#print axioms DirectArrowW20ZPOrbit.pure_zilberPink_of_two_clauses\n#print axioms DirectArrowW20ZPOrbit.mixedShimura_exists_isFrame_of_mem_hermitianDomain\n#print axioms DirectArrowW20ZPOrbit.mixedShimura_hull_eq_self_of_closed\n#print axioms DirectArrowW20ZPOrbit.mixed_closed_hull_clause\n#print axioms DirectArrowW20ZPOrbit.mixed_zilberPink_of_six_clauses\n",
    "TwistCheck": "import OAI.NumberTheory.ExtendedRiemannHypothesis.Main\n#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement\n",
    "attr-abc": "import Lean\nimport Print_abc\nopen Lean\nset_option maxHeartbeats 80000000 in\nrun_cmd do\n  let env \u2190 getEnv\n  let some impl := Compiler.getImplementedBy? env `Array.foldlM | throwError \"implemented_by control missing\"\n  IO.println s!\"control Array.foldlM {impl}\"\n  let mut roots := [`OAI.NumberTheory.ABC.abc, `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul, `OAI.NumberTheory.ABC.abc.variants.quality]\n  let mut count := 0\n  let mut thms := 0\n  let mut numMods := 0\n  let mut bad := 0\n  let mut u := 0\n  let mut part := 0\n  let mut numImpl := 0\n  let mut auto := 0\n  let mut importedAxioms : Array Name := #[]\n  let mut fullUnsafe := 0\n  let mut fullImpl := 0\n  for mod in env.header.moduleNames, data in env.header.moduleData do\n    let selected := mod.getRoot == `OAI || mod == `DirectArrow_W20_ZP_OrbitPort_cghart || mod == `DirectArrow_W8_ZP_Skolem_And_E09Conductor || mod == `DirectArchive_ERH_Bridge || mod == `ERHBridge\n    if selected then numMods := numMods + 1\n    for c in data.constants do\n      if let .axiomInfo _ := c then importedAxioms := importedAxioms.push c.name\n      if c.isUnsafe then fullUnsafe := fullUnsafe + 1\n      if (Compiler.getImplementedBy? env c.name).isSome then fullImpl := fullImpl + 1\n      unless selected do continue\n      count := count + 1\n      if let .thmInfo _ := c then thms := thms + 1\n      if let .axiomInfo _ := c then\n        IO.println s!\"axiom declaration {mod} {c.name}\"\n        bad := bad + 1\n      if c.isUnsafe then\n        u := u + 1\n        if u \u2264 12 then IO.println s!\"unsafe {mod} {c.name}\"\n      if c.isPartial then\n        part := part + 1\n        if part \u2264 12 then IO.println s!\"partial {mod} {c.name}\"\n      if let some alt := Compiler.getImplementedBy? env c.name then\n        IO.println s!\"implemented_by {mod} {c.name} {alt}\"\n        numImpl := numImpl + 1\n      for n in c.getUsedConstantsAsSet do\n        if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n then\n          IO.println s!\"forbidden reference {mod} {c.name} {n}\"\n          bad := bad + 1\n        if n.toString.endsWith \".statement\" then\n          auto := auto + 1\n          if auto \u2264 12 then IO.println s!\"statement suffix {mod} {c.name} {n}\"\n  IO.println s!\"all loaded modules={env.header.moduleNames.size} unsafe={fullUnsafe} implemented_by={fullImpl} axioms={importedAxioms}\"\n  IO.println s!\"selected modules={numMods} constants={count} theorems={thms} unsafe={u} partial={part} implemented_by={numImpl} suffix={auto} bad={bad}\"\n  let mut seen : Std.HashSet Name := {}\n  let mut used := 0\n  while !roots.isEmpty do\n    let n := roots.head!\n    roots := roots.tail!\n    if seen.contains n then continue\n    seen := seen.insert n\n    let some ci := env.toKernelEnv.find? n | throwError \"missing {n}\"\n    if let some alt := Compiler.getImplementedBy? env n then\n      IO.println s!\"reachable implemented_by {n} {alt}\"\n      used := used + 1\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then roots := dep :: roots\n    if let .inductInfo ind := ci then roots := ind.all ++ roots\n  IO.println s!\"reachable={seen.size} implemented_by={used}\"\n  if bad != 0 then throwError \"flagged\"\n\n",
    "attr-direct": "import Lean\nimport DirectArchive_ERH_Bridge\nopen Lean\nset_option maxHeartbeats 80000000 in\nrun_cmd do\n  let env \u2190 getEnv\n  let some impl := Compiler.getImplementedBy? env `Array.foldlM | throwError \"implemented_by control missing\"\n  IO.println s!\"control Array.foldlM {impl}\"\n  let mut roots := [`direct_erh, `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine, `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis, `OAI.NumberTheory.GRH.generalized_riemann_hypothesis, `OAI.NumberTheory.ERH.extended_riemann_hypothesis, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction]\n  let mut count := 0\n  let mut thms := 0\n  let mut numMods := 0\n  let mut bad := 0\n  let mut u := 0\n  let mut part := 0\n  let mut numImpl := 0\n  let mut auto := 0\n  let mut importedAxioms : Array Name := #[]\n  let mut fullUnsafe := 0\n  let mut fullImpl := 0\n  for mod in env.header.moduleNames, data in env.header.moduleData do\n    let selected := mod.getRoot == `OAI || mod == `DirectArrow_W20_ZP_OrbitPort_cghart || mod == `DirectArrow_W8_ZP_Skolem_And_E09Conductor || mod == `DirectArchive_ERH_Bridge || mod == `ERHBridge\n    if selected then numMods := numMods + 1\n    for c in data.constants do\n      if let .axiomInfo _ := c then importedAxioms := importedAxioms.push c.name\n      if c.isUnsafe then fullUnsafe := fullUnsafe + 1\n      if (Compiler.getImplementedBy? env c.name).isSome then fullImpl := fullImpl + 1\n      unless selected do continue\n      count := count + 1\n      if let .thmInfo _ := c then thms := thms + 1\n      if let .axiomInfo _ := c then\n        IO.println s!\"axiom declaration {mod} {c.name}\"\n        bad := bad + 1\n      if c.isUnsafe then\n        u := u + 1\n        if u \u2264 12 then IO.println s!\"unsafe {mod} {c.name}\"\n      if c.isPartial then\n        part := part + 1\n        if part \u2264 12 then IO.println s!\"partial {mod} {c.name}\"\n      if let some alt := Compiler.getImplementedBy? env c.name then\n        IO.println s!\"implemented_by {mod} {c.name} {alt}\"\n        numImpl := numImpl + 1\n      for n in c.getUsedConstantsAsSet do\n        if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n then\n          IO.println s!\"forbidden reference {mod} {c.name} {n}\"\n          bad := bad + 1\n        if n.toString.endsWith \".statement\" then\n          auto := auto + 1\n          if auto \u2264 12 then IO.println s!\"statement suffix {mod} {c.name} {n}\"\n  IO.println s!\"all loaded modules={env.header.moduleNames.size} unsafe={fullUnsafe} implemented_by={fullImpl} axioms={importedAxioms}\"\n  IO.println s!\"selected modules={numMods} constants={count} theorems={thms} unsafe={u} partial={part} implemented_by={numImpl} suffix={auto} bad={bad}\"\n  let mut seen : Std.HashSet Name := {}\n  let mut used := 0\n  while !roots.isEmpty do\n    let n := roots.head!\n    roots := roots.tail!\n    if seen.contains n then continue\n    seen := seen.insert n\n    let some ci := env.toKernelEnv.find? n | throwError \"missing {n}\"\n    if let some alt := Compiler.getImplementedBy? env n then\n      IO.println s!\"reachable implemented_by {n} {alt}\"\n      used := used + 1\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then roots := dep :: roots\n    if let .inductInfo ind := ci then roots := ind.all ++ roots\n  IO.println s!\"reachable={seen.size} implemented_by={used}\"\n  if bad != 0 then throwError \"flagged\"\n\n",
    "attr-effective": "import Lean\nimport Print_effective\nopen Lean\nset_option maxHeartbeats 80000000 in\nrun_cmd do\n  let env \u2190 getEnv\n  let some impl := Compiler.getImplementedBy? env `Array.foldlM | throwError \"implemented_by control missing\"\n  IO.println s!\"control Array.foldlM {impl}\"\n  let mut roots := [`OAI.NumberTheory.ABC.Effective.explicit_abc_bound, `OAI.NumberTheory.ABC.Effective.log_radical_bound, `OAI.NumberTheory.ABC.Effective.computable_optimal_search, `OAI.NumberTheory.ABC.Effective.effective_abc]\n  let mut count := 0\n  let mut thms := 0\n  let mut numMods := 0\n  let mut bad := 0\n  let mut u := 0\n  let mut part := 0\n  let mut numImpl := 0\n  let mut auto := 0\n  let mut importedAxioms : Array Name := #[]\n  let mut fullUnsafe := 0\n  let mut fullImpl := 0\n  for mod in env.header.moduleNames, data in env.header.moduleData do\n    let selected := mod.getRoot == `OAI || mod == `DirectArrow_W20_ZP_OrbitPort_cghart || mod == `DirectArrow_W8_ZP_Skolem_And_E09Conductor || mod == `DirectArchive_ERH_Bridge || mod == `ERHBridge\n    if selected then numMods := numMods + 1\n    for c in data.constants do\n      if let .axiomInfo _ := c then importedAxioms := importedAxioms.push c.name\n      if c.isUnsafe then fullUnsafe := fullUnsafe + 1\n      if (Compiler.getImplementedBy? env c.name).isSome then fullImpl := fullImpl + 1\n      unless selected do continue\n      count := count + 1\n      if let .thmInfo _ := c then thms := thms + 1\n      if let .axiomInfo _ := c then\n        IO.println s!\"axiom declaration {mod} {c.name}\"\n        bad := bad + 1\n      if c.isUnsafe then\n        u := u + 1\n        if u \u2264 12 then IO.println s!\"unsafe {mod} {c.name}\"\n      if c.isPartial then\n        part := part + 1\n        if part \u2264 12 then IO.println s!\"partial {mod} {c.name}\"\n      if let some alt := Compiler.getImplementedBy? env c.name then\n        IO.println s!\"implemented_by {mod} {c.name} {alt}\"\n        numImpl := numImpl + 1\n      for n in c.getUsedConstantsAsSet do\n        if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n then\n          IO.println s!\"forbidden reference {mod} {c.name} {n}\"\n          bad := bad + 1\n        if n.toString.endsWith \".statement\" then\n          auto := auto + 1\n          if auto \u2264 12 then IO.println s!\"statement suffix {mod} {c.name} {n}\"\n  IO.println s!\"all loaded modules={env.header.moduleNames.size} unsafe={fullUnsafe} implemented_by={fullImpl} axioms={importedAxioms}\"\n  IO.println s!\"selected modules={numMods} constants={count} theorems={thms} unsafe={u} partial={part} implemented_by={numImpl} suffix={auto} bad={bad}\"\n  let mut seen : Std.HashSet Name := {}\n  let mut used := 0\n  while !roots.isEmpty do\n    let n := roots.head!\n    roots := roots.tail!\n    if seen.contains n then continue\n    seen := seen.insert n\n    let some ci := env.toKernelEnv.find? n | throwError \"missing {n}\"\n    if let some alt := Compiler.getImplementedBy? env n then\n      IO.println s!\"reachable implemented_by {n} {alt}\"\n      used := used + 1\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then roots := dep :: roots\n    if let .inductInfo ind := ci then roots := ind.all ++ roots\n  IO.println s!\"reachable={seen.size} implemented_by={used}\"\n  if bad != 0 then throwError \"flagged\"\n\n",
    "attr-port": "import Lean\nimport PortAudit\nopen Lean\nset_option maxHeartbeats 80000000 in\nrun_cmd do\n  let env \u2190 getEnv\n  let some impl := Compiler.getImplementedBy? env `Array.foldlM | throwError \"implemented_by control missing\"\n  IO.println s!\"control Array.foldlM {impl}\"\n  let mut roots := [`DirectArrowW20ZPOrbit.exists_isFrame_of_mem_hermitianDomain, `DirectArrowW20ZPOrbit.closed_arithmeticAction_mem, `DirectArrowW20ZPOrbit.isForm_cosetProd, `DirectArrowW20ZPOrbit.orbit_subvariety_of_closed, `DirectArrowW20ZPOrbit.orbit_subvariety_of_separating_model, `DirectArrowW20ZPOrbit.pure_orbit_subvariety_of_modelHeights, `DirectArrowW20ZPOrbit.pure_wellDefined_of_two_clauses, `DirectArrowW20ZPOrbit.pure_zilberPink_of_two_clauses, `DirectArrowW20ZPOrbit.mixedShimura_exists_isFrame_of_mem_hermitianDomain, `DirectArrowW20ZPOrbit.mixedShimura_hull_eq_self_of_closed, `DirectArrowW20ZPOrbit.mixed_closed_hull_clause, `DirectArrowW20ZPOrbit.mixed_zilberPink_of_six_clauses]\n  let mut count := 0\n  let mut thms := 0\n  let mut numMods := 0\n  let mut bad := 0\n  let mut u := 0\n  let mut part := 0\n  let mut numImpl := 0\n  let mut auto := 0\n  let mut importedAxioms : Array Name := #[]\n  let mut fullUnsafe := 0\n  let mut fullImpl := 0\n  for mod in env.header.moduleNames, data in env.header.moduleData do\n    let selected := mod.getRoot == `OAI || mod == `DirectArrow_W20_ZP_OrbitPort_cghart || mod == `DirectArrow_W8_ZP_Skolem_And_E09Conductor || mod == `DirectArchive_ERH_Bridge || mod == `ERHBridge\n    if selected then numMods := numMods + 1\n    for c in data.constants do\n      if let .axiomInfo _ := c then importedAxioms := importedAxioms.push c.name\n      if c.isUnsafe then fullUnsafe := fullUnsafe + 1\n      if (Compiler.getImplementedBy? env c.name).isSome then fullImpl := fullImpl + 1\n      unless selected do continue\n      count := count + 1\n      if let .thmInfo _ := c then thms := thms + 1\n      if let .axiomInfo _ := c then\n        IO.println s!\"axiom declaration {mod} {c.name}\"\n        bad := bad + 1\n      if c.isUnsafe then\n        u := u + 1\n        if u \u2264 12 then IO.println s!\"unsafe {mod} {c.name}\"\n      if c.isPartial then\n        part := part + 1\n        if part \u2264 12 then IO.println s!\"partial {mod} {c.name}\"\n      if let some alt := Compiler.getImplementedBy? env c.name then\n        IO.println s!\"implemented_by {mod} {c.name} {alt}\"\n        numImpl := numImpl + 1\n      for n in c.getUsedConstantsAsSet do\n        if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n then\n          IO.println s!\"forbidden reference {mod} {c.name} {n}\"\n          bad := bad + 1\n        if n.toString.endsWith \".statement\" then\n          auto := auto + 1\n          if auto \u2264 12 then IO.println s!\"statement suffix {mod} {c.name} {n}\"\n  IO.println s!\"all loaded modules={env.header.moduleNames.size} unsafe={fullUnsafe} implemented_by={fullImpl} axioms={importedAxioms}\"\n  IO.println s!\"selected modules={numMods} constants={count} theorems={thms} unsafe={u} partial={part} implemented_by={numImpl} suffix={auto} bad={bad}\"\n  let mut seen : Std.HashSet Name := {}\n  let mut used := 0\n  while !roots.isEmpty do\n    let n := roots.head!\n    roots := roots.tail!\n    if seen.contains n then continue\n    seen := seen.insert n\n    let some ci := env.toKernelEnv.find? n | throwError \"missing {n}\"\n    if let some alt := Compiler.getImplementedBy? env n then\n      IO.println s!\"reachable implemented_by {n} {alt}\"\n      used := used + 1\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then roots := dep :: roots\n    if let .inductInfo ind := ci then roots := ind.all ++ roots\n  IO.println s!\"reachable={seen.size} implemented_by={used}\"\n  if bad != 0 then throwError \"flagged\"\n\n",
    "attr-schanuel": "import Lean\nimport Print_schanuel\nopen Lean\nset_option maxHeartbeats 80000000 in\nrun_cmd do\n  let env \u2190 getEnv\n  let some impl := Compiler.getImplementedBy? env `Array.foldlM | throwError \"implemented_by control missing\"\n  IO.println s!\"control Array.foldlM {impl}\"\n  let mut roots := [`OAI.NumberTheory.Transcendence.schanuel]\n  let mut count := 0\n  let mut thms := 0\n  let mut numMods := 0\n  let mut bad := 0\n  let mut u := 0\n  let mut part := 0\n  let mut numImpl := 0\n  let mut auto := 0\n  let mut importedAxioms : Array Name := #[]\n  let mut fullUnsafe := 0\n  let mut fullImpl := 0\n  for mod in env.header.moduleNames, data in env.header.moduleData do\n    let selected := mod.getRoot == `OAI || mod == `DirectArrow_W20_ZP_OrbitPort_cghart || mod == `DirectArrow_W8_ZP_Skolem_And_E09Conductor || mod == `DirectArchive_ERH_Bridge || mod == `ERHBridge\n    if selected then numMods := numMods + 1\n    for c in data.constants do\n      if let .axiomInfo _ := c then importedAxioms := importedAxioms.push c.name\n      if c.isUnsafe then fullUnsafe := fullUnsafe + 1\n      if (Compiler.getImplementedBy? env c.name).isSome then fullImpl := fullImpl + 1\n      unless selected do continue\n      count := count + 1\n      if let .thmInfo _ := c then thms := thms + 1\n      if let .axiomInfo _ := c then\n        IO.println s!\"axiom declaration {mod} {c.name}\"\n        bad := bad + 1\n      if c.isUnsafe then\n        u := u + 1\n        if u \u2264 12 then IO.println s!\"unsafe {mod} {c.name}\"\n      if c.isPartial then\n        part := part + 1\n        if part \u2264 12 then IO.println s!\"partial {mod} {c.name}\"\n      if let some alt := Compiler.getImplementedBy? env c.name then\n        IO.println s!\"implemented_by {mod} {c.name} {alt}\"\n        numImpl := numImpl + 1\n      for n in c.getUsedConstantsAsSet do\n        if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n then\n          IO.println s!\"forbidden reference {mod} {c.name} {n}\"\n          bad := bad + 1\n        if n.toString.endsWith \".statement\" then\n          auto := auto + 1\n          if auto \u2264 12 then IO.println s!\"statement suffix {mod} {c.name} {n}\"\n  IO.println s!\"all loaded modules={env.header.moduleNames.size} unsafe={fullUnsafe} implemented_by={fullImpl} axioms={importedAxioms}\"\n  IO.println s!\"selected modules={numMods} constants={count} theorems={thms} unsafe={u} partial={part} implemented_by={numImpl} suffix={auto} bad={bad}\"\n  let mut seen : Std.HashSet Name := {}\n  let mut used := 0\n  while !roots.isEmpty do\n    let n := roots.head!\n    roots := roots.tail!\n    if seen.contains n then continue\n    seen := seen.insert n\n    let some ci := env.toKernelEnv.find? n | throwError \"missing {n}\"\n    if let some alt := Compiler.getImplementedBy? env n then\n      IO.println s!\"reachable implemented_by {n} {alt}\"\n      used := used + 1\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then roots := dep :: roots\n    if let .inductInfo ind := ci then roots := ind.all ++ roots\n  IO.println s!\"reachable={seen.size} implemented_by={used}\"\n  if bad != 0 then throwError \"flagged\"\n\n",
    "attr-vojta": "import Lean\nimport Print_vojta\nopen Lean\nset_option maxHeartbeats 80000000 in\nrun_cmd do\n  let env \u2190 getEnv\n  let some impl := Compiler.getImplementedBy? env `Array.foldlM | throwError \"implemented_by control missing\"\n  IO.println s!\"control Array.foldlM {impl}\"\n  let mut roots := [`OAI.NumberTheory.Vojta.truncated_height_inequality, `OAI.NumberTheory.Vojta.height_bound_on_open, `OAI.NumberTheory.Vojta.strong_bombieri_lang]\n  let mut count := 0\n  let mut thms := 0\n  let mut numMods := 0\n  let mut bad := 0\n  let mut u := 0\n  let mut part := 0\n  let mut numImpl := 0\n  let mut auto := 0\n  let mut importedAxioms : Array Name := #[]\n  let mut fullUnsafe := 0\n  let mut fullImpl := 0\n  for mod in env.header.moduleNames, data in env.header.moduleData do\n    let selected := mod.getRoot == `OAI || mod == `DirectArrow_W20_ZP_OrbitPort_cghart || mod == `DirectArrow_W8_ZP_Skolem_And_E09Conductor || mod == `DirectArchive_ERH_Bridge || mod == `ERHBridge\n    if selected then numMods := numMods + 1\n    for c in data.constants do\n      if let .axiomInfo _ := c then importedAxioms := importedAxioms.push c.name\n      if c.isUnsafe then fullUnsafe := fullUnsafe + 1\n      if (Compiler.getImplementedBy? env c.name).isSome then fullImpl := fullImpl + 1\n      unless selected do continue\n      count := count + 1\n      if let .thmInfo _ := c then thms := thms + 1\n      if let .axiomInfo _ := c then\n        IO.println s!\"axiom declaration {mod} {c.name}\"\n        bad := bad + 1\n      if c.isUnsafe then\n        u := u + 1\n        if u \u2264 12 then IO.println s!\"unsafe {mod} {c.name}\"\n      if c.isPartial then\n        part := part + 1\n        if part \u2264 12 then IO.println s!\"partial {mod} {c.name}\"\n      if let some alt := Compiler.getImplementedBy? env c.name then\n        IO.println s!\"implemented_by {mod} {c.name} {alt}\"\n        numImpl := numImpl + 1\n      for n in c.getUsedConstantsAsSet do\n        if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n then\n          IO.println s!\"forbidden reference {mod} {c.name} {n}\"\n          bad := bad + 1\n        if n.toString.endsWith \".statement\" then\n          auto := auto + 1\n          if auto \u2264 12 then IO.println s!\"statement suffix {mod} {c.name} {n}\"\n  IO.println s!\"all loaded modules={env.header.moduleNames.size} unsafe={fullUnsafe} implemented_by={fullImpl} axioms={importedAxioms}\"\n  IO.println s!\"selected modules={numMods} constants={count} theorems={thms} unsafe={u} partial={part} implemented_by={numImpl} suffix={auto} bad={bad}\"\n  let mut seen : Std.HashSet Name := {}\n  let mut used := 0\n  while !roots.isEmpty do\n    let n := roots.head!\n    roots := roots.tail!\n    if seen.contains n then continue\n    seen := seen.insert n\n    let some ci := env.toKernelEnv.find? n | throwError \"missing {n}\"\n    if let some alt := Compiler.getImplementedBy? env n then\n      IO.println s!\"reachable implemented_by {n} {alt}\"\n      used := used + 1\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then roots := dep :: roots\n    if let .inductInfo ind := ci then roots := ind.all ++ roots\n  IO.println s!\"reachable={seen.size} implemented_by={used}\"\n  if bad != 0 then throwError \"flagged\"\n\n",
    "attr-written": "import Lean\nimport ERHBridge\nopen Lean\nset_option maxHeartbeats 80000000 in\nrun_cmd do\n  let env \u2190 getEnv\n  let some impl := Compiler.getImplementedBy? env `Array.foldlM | throwError \"implemented_by control missing\"\n  IO.println s!\"control Array.foldlM {impl}\"\n  let mut roots := [`ExtendedRiemannHypothesis.statement]\n  let mut count := 0\n  let mut thms := 0\n  let mut numMods := 0\n  let mut bad := 0\n  let mut u := 0\n  let mut part := 0\n  let mut numImpl := 0\n  let mut auto := 0\n  let mut importedAxioms : Array Name := #[]\n  let mut fullUnsafe := 0\n  let mut fullImpl := 0\n  for mod in env.header.moduleNames, data in env.header.moduleData do\n    let selected := mod.getRoot == `OAI || mod == `DirectArrow_W20_ZP_OrbitPort_cghart || mod == `DirectArrow_W8_ZP_Skolem_And_E09Conductor || mod == `DirectArchive_ERH_Bridge || mod == `ERHBridge\n    if selected then numMods := numMods + 1\n    for c in data.constants do\n      if let .axiomInfo _ := c then importedAxioms := importedAxioms.push c.name\n      if c.isUnsafe then fullUnsafe := fullUnsafe + 1\n      if (Compiler.getImplementedBy? env c.name).isSome then fullImpl := fullImpl + 1\n      unless selected do continue\n      count := count + 1\n      if let .thmInfo _ := c then thms := thms + 1\n      if let .axiomInfo _ := c then\n        IO.println s!\"axiom declaration {mod} {c.name}\"\n        bad := bad + 1\n      if c.isUnsafe then\n        u := u + 1\n        if u \u2264 12 then IO.println s!\"unsafe {mod} {c.name}\"\n      if c.isPartial then\n        part := part + 1\n        if part \u2264 12 then IO.println s!\"partial {mod} {c.name}\"\n      if let some alt := Compiler.getImplementedBy? env c.name then\n        IO.println s!\"implemented_by {mod} {c.name} {alt}\"\n        numImpl := numImpl + 1\n      for n in c.getUsedConstantsAsSet do\n        if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n then\n          IO.println s!\"forbidden reference {mod} {c.name} {n}\"\n          bad := bad + 1\n        if n.toString.endsWith \".statement\" then\n          auto := auto + 1\n          if auto \u2264 12 then IO.println s!\"statement suffix {mod} {c.name} {n}\"\n  IO.println s!\"all loaded modules={env.header.moduleNames.size} unsafe={fullUnsafe} implemented_by={fullImpl} axioms={importedAxioms}\"\n  IO.println s!\"selected modules={numMods} constants={count} theorems={thms} unsafe={u} partial={part} implemented_by={numImpl} suffix={auto} bad={bad}\"\n  let mut seen : Std.HashSet Name := {}\n  let mut used := 0\n  while !roots.isEmpty do\n    let n := roots.head!\n    roots := roots.tail!\n    if seen.contains n then continue\n    seen := seen.insert n\n    let some ci := env.toKernelEnv.find? n | throwError \"missing {n}\"\n    if let some alt := Compiler.getImplementedBy? env n then\n      IO.println s!\"reachable implemented_by {n} {alt}\"\n      used := used + 1\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then roots := dep :: roots\n    if let .inductInfo ind := ci then roots := ind.all ++ roots\n  IO.println s!\"reachable={seen.size} implemented_by={used}\"\n  if bad != 0 then throwError \"flagged\"\n\n",
    "attr-zp": "import Lean\nimport Print_zp\nopen Lean\nset_option maxHeartbeats 80000000 in\nrun_cmd do\n  let env \u2190 getEnv\n  let some impl := Compiler.getImplementedBy? env `Array.foldlM | throwError \"implemented_by control missing\"\n  IO.println s!\"control Array.foldlM {impl}\"\n  let mut roots := [`OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound, `OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing]\n  let mut count := 0\n  let mut thms := 0\n  let mut numMods := 0\n  let mut bad := 0\n  let mut u := 0\n  let mut part := 0\n  let mut numImpl := 0\n  let mut auto := 0\n  let mut importedAxioms : Array Name := #[]\n  let mut fullUnsafe := 0\n  let mut fullImpl := 0\n  for mod in env.header.moduleNames, data in env.header.moduleData do\n    let selected := mod.getRoot == `OAI || mod == `DirectArrow_W20_ZP_OrbitPort_cghart || mod == `DirectArrow_W8_ZP_Skolem_And_E09Conductor || mod == `DirectArchive_ERH_Bridge || mod == `ERHBridge\n    if selected then numMods := numMods + 1\n    for c in data.constants do\n      if let .axiomInfo _ := c then importedAxioms := importedAxioms.push c.name\n      if c.isUnsafe then fullUnsafe := fullUnsafe + 1\n      if (Compiler.getImplementedBy? env c.name).isSome then fullImpl := fullImpl + 1\n      unless selected do continue\n      count := count + 1\n      if let .thmInfo _ := c then thms := thms + 1\n      if let .axiomInfo _ := c then\n        IO.println s!\"axiom declaration {mod} {c.name}\"\n        bad := bad + 1\n      if c.isUnsafe then\n        u := u + 1\n        if u \u2264 12 then IO.println s!\"unsafe {mod} {c.name}\"\n      if c.isPartial then\n        part := part + 1\n        if part \u2264 12 then IO.println s!\"partial {mod} {c.name}\"\n      if let some alt := Compiler.getImplementedBy? env c.name then\n        IO.println s!\"implemented_by {mod} {c.name} {alt}\"\n        numImpl := numImpl + 1\n      for n in c.getUsedConstantsAsSet do\n        if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n then\n          IO.println s!\"forbidden reference {mod} {c.name} {n}\"\n          bad := bad + 1\n        if n.toString.endsWith \".statement\" then\n          auto := auto + 1\n          if auto \u2264 12 then IO.println s!\"statement suffix {mod} {c.name} {n}\"\n  IO.println s!\"all loaded modules={env.header.moduleNames.size} unsafe={fullUnsafe} implemented_by={fullImpl} axioms={importedAxioms}\"\n  IO.println s!\"selected modules={numMods} constants={count} theorems={thms} unsafe={u} partial={part} implemented_by={numImpl} suffix={auto} bad={bad}\"\n  let mut seen : Std.HashSet Name := {}\n  let mut used := 0\n  while !roots.isEmpty do\n    let n := roots.head!\n    roots := roots.tail!\n    if seen.contains n then continue\n    seen := seen.insert n\n    let some ci := env.toKernelEnv.find? n | throwError \"missing {n}\"\n    if let some alt := Compiler.getImplementedBy? env n then\n      IO.println s!\"reachable implemented_by {n} {alt}\"\n      used := used + 1\n    for dep in ci.getUsedConstantsAsSet do\n      if !seen.contains dep then roots := dep :: roots\n    if let .inductInfo ind := ci then roots := ind.all ++ roots\n  IO.println s!\"reachable={seen.size} implemented_by={used}\"\n  if bad != 0 then throwError \"flagged\"\n\n",
    "print-abc": "import OAI.NumberTheory.ABC.Main\nimport AbcInequalityRationals\nimport AbcInequalityFields\nimport AbcInequalityRelative\n#print axioms OAI.NumberTheory.ABC.abc\n#print axioms OAI.NumberTheory.ABC.abc.variants.lt_constant_mul\n#print axioms OAI.NumberTheory.ABC.abc.variants.quality\n",
    "print-effective": "import OAI.NumberTheory.ABC.Effective.Main\nimport AbcInequalityRationals\nimport AbcInequalityFields\nimport AbcInequalityRelative\n#print axioms OAI.NumberTheory.ABC.Effective.explicit_abc_bound\n#print axioms OAI.NumberTheory.ABC.Effective.log_radical_bound\n#print axioms OAI.NumberTheory.ABC.Effective.computable_optimal_search\n#print axioms OAI.NumberTheory.ABC.Effective.effective_abc\n",
    "print-schanuel": "import OAI.NumberTheory.Transcendence.Schanuel\n#print axioms OAI.NumberTheory.Transcendence.schanuel\n",
    "print-vojta": "import OAI.NumberTheory.Vojta.Main\nimport VojtaConjecture\n#print axioms OAI.NumberTheory.Vojta.truncated_height_inequality\n#print axioms OAI.NumberTheory.Vojta.height_bound_on_open\n#print axioms OAI.NumberTheory.Vojta.strong_bombieri_lang\n",
    "print-zp": "import OAI.AlgebraicGeometry.ZilberPink.EffectiveTheorems\nimport ZilberPinkConjecture\nimport ZilberPinkHeights\n#print axioms OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound\n#print axioms OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing\n"
  },
  "earlier": {
    "abcmatch": [
      1,
      7367740772,
      "0f1ab348fbd7e7568b9f61552ed128c3933289c91b54bd81fc8cd7f649e6bfab"
    ],
    "direct-fresh": [
      1,
      27478644939,
      "fc75d918082f0743150b03c86d86c076e2eb7aea460fd73938173075cc28c08f"
    ],
    "port-attr": [
      1,
      4781783203,
      "ba5a8946cf31fc3c92511e7a76689e38b08eb56bf86691d147fe21b11c6c2c47"
    ],
    "vojta-replay": [
      1,
      26504203236,
      "c25ef2db7015c6ddf8600683f714fc0765268dd346aca76f6f66ecbd39e10c07"
    ],
    "written-walk": [
      1,
      26322805297,
      "e5952db9207e5eab43817a89f6b4049e774c17533c04a7eb8f91b26cdc4eba5e"
    ]
  },
  "events": {
    "spot-readonly": "[\n    {\n        \"State\": \"closed\",\n        \"Code\": \"instance-terminated-no-capacity\",\n        \"Message\": \"Your Spot instance was terminated because there is no Spot capacity available that matches your request.\",\n        \"Update\": \"2026-12-12T22:17:32+00:00\",\n        \"Type\": \"one-time\",\n        \"Interruption\": \"terminate\",\n        \"Storage\": [\n            {\n                \"Size\": 250,\n                \"Delete\": true\n            }\n        ]\n    }\n]\n",
    "termination-sanitized": "[\n    {\n        \"State\": \"terminated\",\n        \"Life\": \"spot\",\n        \"Type\": \"r6i.4xlarge\",\n        \"Reason\": \"Server.SpotInstanceTermination\",\n        \"ReasonAt\": \"Service initiated (2026-12-12 22:19:35 GMT)\",\n        \"Launch\": \"2026-12-12T18:42:06+00:00\",\n        \"Volumes\": []\n    }\n]\n",
    "volume-readonly": "[]\n"
  },
  "inventory": {
    "LeanSearchClient": {
      "module": 4
    },
    "OAI": {
      "module": 1080,
      "partial": 129
    },
    "Qq": {
      "implemented_by": 2,
      "module": 14,
      "partial": 37,
      "unsafe": 2
    },
    "aesop": {
      "implemented_by": 15,
      "module": 132,
      "partial": 63,
      "unsafe": 120
    },
    "batteries": {
      "implemented_by": 11,
      "module": 192,
      "partial": 263,
      "unsafe": 50
    },
    "importGraph": {
      "module": 10,
      "partial": 3
    },
    "mathlib": {
      "implemented_by": 31,
      "module": 8530,
      "partial": 1058,
      "unsafe": 70
    },
    "plausible": {
      "implemented_by": 2,
      "module": 13,
      "partial": 11,
      "unsafe": 2
    },
    "proofwidgets": {
      "implemented_by": 5,
      "module": 13,
      "partial": 8,
      "unsafe": 5
    },
    "toolchain": {
      "axiom": 15,
      "implemented_by": 329,
      "module": 2357,
      "partial": 3017,
      "unsafe": 531
    }
  },
  "invocations": {
    "abc-replay": [
      "lean",
      "-j2",
      "--run",
      "AuditV2.lean",
      "Print_abc",
      "fresh",
      "OAI.NumberTheory.ABC.abc,OAI.NumberTheory.ABC.abc.variants.lt_constant_mul,OAI.NumberTheory.ABC.abc.variants.quality",
      "AbcInequalityRationals.statement",
      "AbcInequalityFields.statement",
      "AbcInequalityRelative.statement"
    ],
    "direct-replay": [
      "lean",
      "-j2",
      "--run",
      "AuditV2.lean",
      "DirectArchive_ERH_Bridge",
      "fresh",
      "direct_erh,OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine,OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis,OAI.NumberTheory.GRH.generalized_riemann_hypothesis,OAI.NumberTheory.ERH.extended_riemann_hypothesis,OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction,OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction",
      "ExtendedRiemannHypothesis.statement"
    ],
    "effective-replay": [
      "lean",
      "-j2",
      "--run",
      "AuditV2.lean",
      "Print_effective",
      "fresh",
      "OAI.NumberTheory.ABC.Effective.explicit_abc_bound,OAI.NumberTheory.ABC.Effective.log_radical_bound,OAI.NumberTheory.ABC.Effective.computable_optimal_search,OAI.NumberTheory.ABC.Effective.effective_abc",
      "AbcInequalityRationals.statement",
      "AbcInequalityFields.statement",
      "AbcInequalityRelative.statement"
    ],
    "match-audit": [
      "lean",
      "-j2",
      "--run",
      "AuditV4.lean",
      "ABCMatchV2",
      "recheck",
      "ArchiveComparison.radical_identical,ArchiveComparison.archive_with_external_multiplier,ArchiveComparison.exact_remaining_bound,ArchiveComparison.strict_multiplier_gap",
      "AbcInequalityRationals.statement"
    ],
    "matrix-abc": [
      "lean",
      "-j2",
      "--run",
      "Matrix.lean",
      "Print_abc",
      "OAI.NumberTheory.ABC.abc,OAI.NumberTheory.ABC.abc.variants.lt_constant_mul,OAI.NumberTheory.ABC.abc.variants.quality",
      "AbcInequalityFields",
      "AbcInequalityRationals",
      "AbcInequalityRelative",
      "ArtinHolomorphy",
      "BogomolovMiyaokaYau",
      "BombieriLangConjecture",
      "BombieriLangHeights",
      "BombieriLangHypersurface",
      "ClassGroupsAndFields",
      "DedekindConjecture",
      "EffectiveFaltings",
      "EffectiveFaltingsCosets",
      "EffectiveMordell",
      "EffectiveMordellSharp",
      "EffectiveRidout",
      "EffectiveRoth",
      "EffectiveShafarevich",
      "EffectiveSubspace",
      "ErdosSzemeredi",
      "ExtendedRiemannHypothesis",
      "FourTermEquation",
      "FueterPolyaConjecture",
      "FueterPolyaExplicit",
      "HeightConjecture",
      "LangSilvermanConjecture",
      "MordellPlaneCurves",
      "PolynomialValues",
      "SerreUniformityQuestion",
      "ShafarevichVarieties",
      "SharpMordellConjecture",
      "SkolemPositivity",
      "SkolemProblem",
      "SzpiroConjecture",
      "SzpiroConjectureSharp",
      "TorsionConjecture",
      "UniformBombieriLang",
      "UniformMordellCount",
      "UniformMordellCountSharp",
      "VojtaConjecture",
      "ZilberPinkConjecture",
      "ZilberPinkHeights"
    ],
    "matrix-direct": [
      "lean",
      "-j2",
      "--run",
      "Matrix.lean",
      "DirectArchive_ERH_Bridge",
      "direct_erh,OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine,OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis,OAI.NumberTheory.GRH.generalized_riemann_hypothesis,OAI.NumberTheory.ERH.extended_riemann_hypothesis,OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction,OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction",
      "AbcInequalityFields",
      "AbcInequalityRationals",
      "AbcInequalityRelative",
      "ArtinHolomorphy",
      "BogomolovMiyaokaYau",
      "BombieriLangConjecture",
      "BombieriLangHeights",
      "BombieriLangHypersurface",
      "ClassGroupsAndFields",
      "DedekindConjecture",
      "EffectiveFaltings",
      "EffectiveFaltingsCosets",
      "EffectiveMordell",
      "EffectiveMordellSharp",
      "EffectiveRidout",
      "EffectiveRoth",
      "EffectiveShafarevich",
      "EffectiveSubspace",
      "ErdosSzemeredi",
      "ExtendedRiemannHypothesis",
      "FourTermEquation",
      "FueterPolyaConjecture",
      "FueterPolyaExplicit",
      "HeightConjecture",
      "LangSilvermanConjecture",
      "MordellPlaneCurves",
      "PolynomialValues",
      "SerreUniformityQuestion",
      "ShafarevichVarieties",
      "SharpMordellConjecture",
      "SkolemPositivity",
      "SkolemProblem",
      "SzpiroConjecture",
      "SzpiroConjectureSharp",
      "TorsionConjecture",
      "UniformBombieriLang",
      "UniformMordellCount",
      "UniformMordellCountSharp",
      "VojtaConjecture",
      "ZilberPinkConjecture",
      "ZilberPinkHeights"
    ],
    "matrix-effective": [
      "lean",
      "-j2",
      "--run",
      "Matrix.lean",
      "Print_effective",
      "OAI.NumberTheory.ABC.Effective.explicit_abc_bound,OAI.NumberTheory.ABC.Effective.log_radical_bound,OAI.NumberTheory.ABC.Effective.computable_optimal_search,OAI.NumberTheory.ABC.Effective.effective_abc",
      "AbcInequalityFields",
      "AbcInequalityRationals",
      "AbcInequalityRelative",
      "ArtinHolomorphy",
      "BogomolovMiyaokaYau",
      "BombieriLangConjecture",
      "BombieriLangHeights",
      "BombieriLangHypersurface",
      "ClassGroupsAndFields",
      "DedekindConjecture",
      "EffectiveFaltings",
      "EffectiveFaltingsCosets",
      "EffectiveMordell",
      "EffectiveMordellSharp",
      "EffectiveRidout",
      "EffectiveRoth",
      "EffectiveShafarevich",
      "EffectiveSubspace",
      "ErdosSzemeredi",
      "ExtendedRiemannHypothesis",
      "FourTermEquation",
      "FueterPolyaConjecture",
      "FueterPolyaExplicit",
      "HeightConjecture",
      "LangSilvermanConjecture",
      "MordellPlaneCurves",
      "PolynomialValues",
      "SerreUniformityQuestion",
      "ShafarevichVarieties",
      "SharpMordellConjecture",
      "SkolemPositivity",
      "SkolemProblem",
      "SzpiroConjecture",
      "SzpiroConjectureSharp",
      "TorsionConjecture",
      "UniformBombieriLang",
      "UniformMordellCount",
      "UniformMordellCountSharp",
      "VojtaConjecture",
      "ZilberPinkConjecture",
      "ZilberPinkHeights"
    ],
    "matrix-port": [
      "lean",
      "-j2",
      "--run",
      "Matrix.lean",
      "PortAudit",
      "DirectArrowW20ZPOrbit.exists_isFrame_of_mem_hermitianDomain,DirectArrowW20ZPOrbit.closed_arithmeticAction_mem,DirectArrowW20ZPOrbit.isForm_cosetProd,DirectArrowW20ZPOrbit.orbit_subvariety_of_closed,DirectArrowW20ZPOrbit.orbit_subvariety_of_separating_model,DirectArrowW20ZPOrbit.pure_orbit_subvariety_of_modelHeights,DirectArrowW20ZPOrbit.pure_wellDefined_of_two_clauses,DirectArrowW20ZPOrbit.pure_zilberPink_of_two_clauses,DirectArrowW20ZPOrbit.mixedShimura_exists_isFrame_of_mem_hermitianDomain,DirectArrowW20ZPOrbit.mixedShimura_hull_eq_self_of_closed,DirectArrowW20ZPOrbit.mixed_closed_hull_clause,DirectArrowW20ZPOrbit.mixed_zilberPink_of_six_clauses",
      "AbcInequalityFields",
      "AbcInequalityRationals",
      "AbcInequalityRelative",
      "ArtinHolomorphy",
      "BogomolovMiyaokaYau",
      "BombieriLangConjecture",
      "BombieriLangHeights",
      "BombieriLangHypersurface",
      "ClassGroupsAndFields",
      "DedekindConjecture",
      "EffectiveFaltings",
      "EffectiveFaltingsCosets",
      "EffectiveMordell",
      "EffectiveMordellSharp",
      "EffectiveRidout",
      "EffectiveRoth",
      "EffectiveShafarevich",
      "EffectiveSubspace",
      "ErdosSzemeredi",
      "ExtendedRiemannHypothesis",
      "FourTermEquation",
      "FueterPolyaConjecture",
      "FueterPolyaExplicit",
      "HeightConjecture",
      "LangSilvermanConjecture",
      "MordellPlaneCurves",
      "PolynomialValues",
      "SerreUniformityQuestion",
      "ShafarevichVarieties",
      "SharpMordellConjecture",
      "SkolemPositivity",
      "SkolemProblem",
      "SzpiroConjecture",
      "SzpiroConjectureSharp",
      "TorsionConjecture",
      "UniformBombieriLang",
      "UniformMordellCount",
      "UniformMordellCountSharp",
      "VojtaConjecture",
      "ZilberPinkConjecture",
      "ZilberPinkHeights"
    ],
    "matrix-vojta": [
      "lean",
      "-j2",
      "--run",
      "Matrix.lean",
      "Print_vojta",
      "OAI.NumberTheory.Vojta.truncated_height_inequality,OAI.NumberTheory.Vojta.height_bound_on_open,OAI.NumberTheory.Vojta.strong_bombieri_lang",
      "AbcInequalityFields",
      "AbcInequalityRationals",
      "AbcInequalityRelative",
      "ArtinHolomorphy",
      "BogomolovMiyaokaYau",
      "BombieriLangConjecture",
      "BombieriLangHeights",
      "BombieriLangHypersurface",
      "ClassGroupsAndFields",
      "DedekindConjecture",
      "EffectiveFaltings",
      "EffectiveFaltingsCosets",
      "EffectiveMordell",
      "EffectiveMordellSharp",
      "EffectiveRidout",
      "EffectiveRoth",
      "EffectiveShafarevich",
      "EffectiveSubspace",
      "ErdosSzemeredi",
      "ExtendedRiemannHypothesis",
      "FourTermEquation",
      "FueterPolyaConjecture",
      "FueterPolyaExplicit",
      "HeightConjecture",
      "LangSilvermanConjecture",
      "MordellPlaneCurves",
      "PolynomialValues",
      "SerreUniformityQuestion",
      "ShafarevichVarieties",
      "SharpMordellConjecture",
      "SkolemPositivity",
      "SkolemProblem",
      "SzpiroConjecture",
      "SzpiroConjectureSharp",
      "TorsionConjecture",
      "UniformBombieriLang",
      "UniformMordellCount",
      "UniformMordellCountSharp",
      "VojtaConjecture",
      "ZilberPinkConjecture",
      "ZilberPinkHeights"
    ],
    "port-fresh": [
      "lean",
      "-j2",
      "--run",
      "Audit.lean",
      "PortAudit",
      "fresh",
      "DirectArrowW20ZPOrbit.exists_isFrame_of_mem_hermitianDomain,DirectArrowW20ZPOrbit.closed_arithmeticAction_mem,DirectArrowW20ZPOrbit.isForm_cosetProd,DirectArrowW20ZPOrbit.orbit_subvariety_of_closed,DirectArrowW20ZPOrbit.orbit_subvariety_of_separating_model,DirectArrowW20ZPOrbit.pure_orbit_subvariety_of_modelHeights,DirectArrowW20ZPOrbit.pure_wellDefined_of_two_clauses,DirectArrowW20ZPOrbit.pure_zilberPink_of_two_clauses,DirectArrowW20ZPOrbit.mixedShimura_exists_isFrame_of_mem_hermitianDomain,DirectArrowW20ZPOrbit.mixedShimura_hull_eq_self_of_closed,DirectArrowW20ZPOrbit.mixed_closed_hull_clause,DirectArrowW20ZPOrbit.mixed_zilberPink_of_six_clauses",
      "ZilberPinkConjecture.statement",
      "ZilberPinkHeights.statement"
    ],
    "vojta-replay-v3": [
      "lean",
      "-j2",
      "--run",
      "AuditV3.lean",
      "Print_vojta",
      "fresh",
      "OAI.NumberTheory.Vojta.truncated_height_inequality,OAI.NumberTheory.Vojta.height_bound_on_open,OAI.NumberTheory.Vojta.strong_bombieri_lang",
      "VojtaConjecture.statement"
    ],
    "written-closure": [
      "lean",
      "-j2",
      "--run",
      "AuditV2.lean",
      "ERHBridge",
      "walk",
      "ExtendedRiemannHypothesis.statement"
    ]
  },
  "jobs": {
    "abc": [
      0,
      25510998281,
      "548aa9234fcd7c002199d372a044d726db9c2ca07011c716cd1645c1638e80c3",
      "ea4120502fe81179ebadd36daf2408c8f42aa3ce22cc1b3b4d4842cb0e853f23"
    ],
    "abc-replay": [
      0,
      359297689834,
      "81a25f84b8cc39d27b34e1e2f87c05b9f2bdd3457fd43f41819661936f19d3c4",
      "2f789f2ae8c7b5123dfb73ca1355e37025f3e9e5b980fc8f0830aacdd30068d4"
    ],
    "abcmatch2": [
      0,
      8007984294,
      "f818727a0346d4e2b8d72c41451381813fd287ae308630614689e9ad925f2bed",
      "c969d2f9cc7397f638f340d5fcf99aad10433e6167d3e6ecfb6a9db399288adc"
    ],
    "ar-AbcInequalityFields": [
      0,
      5168283156,
      "a2e07f7ed187d55ebb60288248b920b2f0e4bfcab6d50226dfaa331897885445",
      "ce511ff470b777e1816ce7fd09aa29e724b451ba85ba8a315165f5768f864300"
    ],
    "ar-AbcInequalityRationals": [
      0,
      4985864201,
      "3952845f8ca659999a3c36488ea071342184ce13d1bd50ce4b6b85ddc5d174f4",
      "a57c5b25a8461c53e83b4a160ad25f58798a29facb9da6bc056d861f7d03aa1d"
    ],
    "ar-AbcInequalityRelative": [
      0,
      5299722071,
      "a0f5a2110bc70fa9df45c4d787dd43185ca453aba2904a5955d7fcdc7828a9ae",
      "93845c81f81971745d10b4c63b499443da56f6f1ce5a3ab78a6b5e01a758b97f"
    ],
    "ar-ArtinHolomorphy": [
      0,
      2505341450,
      "a0ef730ad60890812bddcf564e220cd21ef72cad418ea6bd5b5a347b66715dda",
      "6703e0415bab5308613d20481ca4a9b02fefc72341a375317c943a2110a998f2"
    ],
    "ar-BogomolovMiyaokaYau": [
      0,
      6773562508,
      "a91b68b945e01aa9b04d2dcc0a87d5fe8d8f0a047f5195aa35cb071d7956f74a",
      "6939e8b519cdcbef1ef8c14cc36e79bd4dd3e0766d765ba47e322a41d1f77a32"
    ],
    "ar-BombieriLangConjecture": [
      0,
      6761387830,
      "df7d40350124d2532292aefd9a94bb09c7fe360e8c321b9a0a6ba0ad995b32e7",
      "c1d557348cf0acba1894b7965c94c016474f35489aaf9f4217db264cd3b33eed"
    ],
    "ar-BombieriLangHeights": [
      0,
      5907498041,
      "c1a5660fc770d9e4a1e7ccf61f473229ee4b07b39f897e0994d3e241b68f2d79",
      "9b6d71b19b092b84a6fe400a87e34823e62e29bccdd725f12144b569f4be1700"
    ],
    "ar-BombieriLangHypersurface": [
      0,
      7430984546,
      "8ea11e0990716288f89c31e9ce6a3258f6036e43354409c952ac3ceaa7ca066b",
      "e1332457318ac5c1529100a94f18032b406410f316e4ee6726fb35b99055f1c9"
    ],
    "ar-ClassGroupsAndFields": [
      0,
      5471434501,
      "87d6991f67ddc47e772efdc1730cd104f33cf528511d283473088abe7a34fb3b",
      "c0411ebb22b2fe315704a6901aa70b1b899661d1e808cce6d711a3d7d89b24d2"
    ],
    "ar-DedekindConjecture": [
      0,
      4273224555,
      "6134c763943662671f945e1a002ce98680e2bbdec4fb68b0f5b029b682510c29",
      "8d62d92ace0304e02ea8512ec3552022b9a8d1773d95898d0622b1f3537d894f"
    ],
    "ar-EffectiveFaltings": [
      0,
      5570603271,
      "9f3f31a8168cb10aab2644e98f5c2565081ae1fec9985f5f9d319b91b2ec9902",
      "fd8c3c07adba459df66afeb07e443e3ad4fabb9d24c4932df37c793f9b3f0df5"
    ],
    "ar-EffectiveFaltingsCosets": [
      0,
      8556338118,
      "b86c0983606dff92d315622bcd28138cfb8eb279acbe0f1b174d03beba53c6de",
      "626ba6fe685c3844c2139bc6953050affc63f9ccfd733113a79fb34149587207"
    ],
    "ar-EffectiveMordell": [
      0,
      7388574296,
      "9613e93b3f11de87c11a0efa1b1501950bf4c905ec0d32148dcdfd8bd51a0516",
      "3b6ccdeb25203722472767f5f5e1110dc4fc6001aa0aab25174c1c2140ee2e13"
    ],
    "ar-EffectiveMordellSharp": [
      0,
      7079783795,
      "832e4e32839d7c2772c3689ede3f40d148e346459cf27fb480c11113fd279bb0",
      "a0607b777c57db5ec7cc4554b2a42272bca1a9fbc28ce8c8db2572311f3639ea"
    ],
    "ar-EffectiveRidout": [
      0,
      6641299591,
      "19ad64c81fd1a2785899e7db48f4d6f3ab6cef818e3a0603729994c3c48845bc",
      "7b71c6d6be0383b20fd510c5ece235106a2bb7fcf00272a067c62e7f7129b46e"
    ],
    "ar-EffectiveRoth": [
      0,
      6723975478,
      "b863e9e31ce508ff0871183fcb8ecd7a090f8bf36d05c9927303d9559ad6bb78",
      "e5f8a449a2d0482b5e3dbe5589ee5b61e9e6b7e5f331b72335c060287c26cad9"
    ],
    "ar-EffectiveShafarevich": [
      0,
      7112746046,
      "7ff07e2cb6a0ec181bb2b6a3797b3694f19cc3e5602b5533a0a14991c39abb08",
      "4eedf9e73d3ec0eada5a9da0eba2a9642f968a9ee65e65572e20059083081fff"
    ],
    "ar-EffectiveSubspace": [
      0,
      6752715924,
      "d5f26cecfc85f84c1f732765af4296b5521fc4e9bfe6027389e305fab56fdecf",
      "acb4946558022d8d03a05be90de3fee76dba56099613dd8901c36b169463eea7"
    ],
    "ar-ErdosSzemeredi": [
      0,
      6684428927,
      "72a45a7b96d5d81ef2630a412d9ea434bcbd0a06a26783bd52c11df8612f56bb",
      "9c2a04353e806791965d0f57a26b35df99bb43b93bd17819c178cf86f8c7847c"
    ],
    "ar-ExtendedRiemannHypothesis": [
      0,
      5165153950,
      "968076cf9d6ce7e0df229e67b72ce0fbcd84d29fcd65dfb7e956080ba4851f2b",
      "8711dfa03623070feb74d930f5425bcb10732edbd3c786a3f72b0497bcdbd968"
    ],
    "ar-FourTermEquation": [
      0,
      6660749129,
      "cfcca3b515864994585cd44b2c3b97dc24f76d2068f417aac600a709f3294ec2",
      "0f8ed5a1c56ac65d5c49309148c11d280164a5b8731dc46c6907bdd82833437d"
    ],
    "ar-FueterPolyaConjecture": [
      0,
      7600677936,
      "0fecad967b14db184b605c81e0b2bd6a9558bac74c0c82805d5d95b26061d04e",
      "3b5639270586dab9aa559de4d9b694217d8a5b3f3b798b72490b824e3e256d1a"
    ],
    "ar-FueterPolyaExplicit": [
      0,
      6510264759,
      "798db646ef858f36065917c6c26a132a50b41d094f16119491b2028beb09f148",
      "b2bd329779e58ef3bc5d3ff1512048c7570cb41f74cccea3a3b3e68363234b16"
    ],
    "ar-HeightConjecture": [
      0,
      11040111561,
      "a6b43f1c2b2f81c6962e735cb5fe77aed2cffd2682eba4126c549ca4a204cf59",
      "9b8ad774a7c812629aed5b29ef6c44f6cbbd009b351e2f8a85cfd326d977ec48"
    ],
    "ar-LangSilvermanConjecture": [
      0,
      12878236699,
      "11fee7d440610510cead75b733dc66b0ffcd8d8ee9d7b91cd47673ca0e0713e0",
      "7b8c552b79d613a6c3a4d672a78b666cc2191176dd099cce1a53fbb1d048abab"
    ],
    "ar-MordellPlaneCurves": [
      0,
      6926364579,
      "2f5d56a3c1a81a22598e2aaea769ef819451dc1632031bdeac9d1f901164257c",
      "47f847b545e0ea042186c225781e568bafbc723ee74162ad49572125ecedb1d9"
    ],
    "ar-PolynomialValues": [
      0,
      6788657787,
      "6c39d0c22999ca58f862f6f8082a1d1909da6dbcbec663030baa3221cc3b0079",
      "964f4fafee9838ce210c104950c6cc472eb5ba8c2d5a0b45c010b6f9fe861f76"
    ],
    "ar-SerreUniformityQuestion": [
      0,
      9047027814,
      "07428ee4438f56f7f1c6b8735149c4acd8c4a121c004d05f9cf0746d3ec016ce",
      "662b88923b0d130e6b1b3bf4a8c66825378715e822e80e67d18d83a2f3ad1d4a"
    ],
    "ar-ShafarevichVarieties": [
      0,
      8183983147,
      "a109050abf1dc53c9468e71b47d0310438e074466b4033b894d654e58ef373fd",
      "cdcd5def7c5c0bbe2ca3c654eed18c39399f7f585a04958bc258ebc63febb0ce"
    ],
    "ar-SharpMordellConjecture": [
      0,
      18262545649,
      "a02500632feb736f2f0cbaff6925e241b5618d4665e324583d3902a26f4153b6",
      "f77869e9cac4846afb56bf6772235c6652ea21b645f6da7adbef833e53d985a3"
    ],
    "ar-SkolemPositivity": [
      0,
      6246276590,
      "a27fafe9fafb647c6c883117834b0dac8b7865c6584d14f817b71164c88ca7c7",
      "af20be433316e438d62e6ca458689d8b4548d727fa27e21c29dd9500536d67d9"
    ],
    "ar-SkolemProblem": [
      0,
      6784246116,
      "8233e02a45d9a010f1541f96121e191fa03168782c8e7ad4b833868e1751ae34",
      "db67449f1d7c92c5842a509c6c98784816b2c5f4b9405201ac7c04d8b61c4a2e"
    ],
    "ar-SzpiroConjecture": [
      0,
      7427747019,
      "a9fac5bd24f06c299c3f480e71bd391527d42f063a4ca79d652e4bfd3a410fe5",
      "bf85dbf275e7526772f398f743fd4d9f7a44553e1a2a5a675518613e5f9866ec"
    ],
    "ar-SzpiroConjectureSharp": [
      0,
      7912540586,
      "3551409b2a68b7ce9e7765b367aeac808e5447537eed121604d3b648ffc0bec5",
      "96b49c4e9a54bb6ac4be75ea212d91c41b1d678184652e6d061fe1dd1e35006e"
    ],
    "ar-TorsionConjecture": [
      0,
      7393498832,
      "a34c35a5553fe2039bc6286587e2d426dbf56addd86d666d036e952ac7a2f59a",
      "77d506c9fc0e393e79ab2b80b81e7578e0bdd9730e7a36f03c92bae234386fc7"
    ],
    "ar-UniformBombieriLang": [
      0,
      7127052454,
      "7daa76305b20f42f8f4a1e4d126a499dbfb20a168b24ad66bab90b69a0746bcd",
      "5c2a1209a0d4326b1a21cb73b2bdc2e34588f7523bd78e45e26ce69e2e9bdfac"
    ],
    "ar-UniformMordellCount": [
      0,
      6932026461,
      "170658604b333cab28503b5ace54eb56224f7462091a36bf6175f27d2473a8d0",
      "51a31ae94794d8465ba9725e07c4800b24842b222e98a698f2a398fae0c77063"
    ],
    "ar-UniformMordellCountSharp": [
      0,
      7171433569,
      "8011d63fe9af30f7d451b647b732efbd54df7434702b7aed64ee09215e699de8",
      "f57239f8e6a5a88d488e08daee4f5bfdea7e2e8e096cfe4f83324286a53cbe7b"
    ],
    "ar-VojtaConjecture": [
      0,
      7457375103,
      "950b72f160c4ad3f5887258fafa75f70912b05efc556b9593277afd79a6487c5",
      "13598738e676e8b5935182fbfdae368a220d40d72302a3f410e151fc1518b81f"
    ],
    "ar-ZilberPinkConjecture": [
      0,
      6501129364,
      "ab10375448b97720d2d86a2025fee96c1b5da68dfd588e95124546a4daa1d85d",
      "50495718a94f0c328a691ebe0933d0c4d15877f9b7078633fefe76b58a7e224d"
    ],
    "ar-ZilberPinkHeights": [
      0,
      7493601408,
      "983211e1feccf53923fc98eea366b5b040a2c02db6945ddee8fddbaea37ef604",
      "2f1ed752b197cb440e9fa49ceabb67d05dd65c9f81f858d0c73c82a3fadf14b8"
    ],
    "as_written": [
      0,
      4161993730,
      "1bbfc95d77233f063a44576710a9064e8a69f9614e6d196d7edfad8f96f32a3f",
      "e30b1042ce7a7232e2efa7ab6a2e2e25887bd610603e89d120ffa3a4c6837645"
    ],
    "attr-abc": [
      0,
      36157776476,
      "b5c5a2f7cf05aa2934d807dc15619483d718571247a2c991244e1c8b720e2fa2",
      "497e29a6186fe4cd3036fd7524d25a3bfb7caabd150f0a710091e18a01a2f293"
    ],
    "attr-direct": [
      0,
      50242281645,
      "0824626ab37e5099522a88ed817b0f9ade0d2bb22082087d417a70e402458312",
      "f33bf301787feacb87dc3411895f2f1e7b4ac89ba340369927a80611bda86287"
    ],
    "attr-effective": [
      0,
      37264498445,
      "f58dbfb4859a960f887cfe158a9ad51c59225896769975fbd44a41fd8403101d",
      "40333084aa3d02329a2b15b166c61297accb320a8403ce022d0cb75ffb5f61c5"
    ],
    "attr-port": [
      0,
      12184680310,
      "2d588685a80480c083e2800e934f524c2400e74092ee721c50898a40f5b535ff",
      "c21c0f9e31dcfbbaf358c6c716b8d55f847aef74b34c21cbcecdaa5b4e26a9a9"
    ],
    "attr-vojta": [
      0,
      52404772157,
      "c48efc43cf9cc121a11a6c52640d59ff81dca7d386ea7dfbb37134d42cb37d67",
      "7b4309018b1972d20074996fa855d1c4a1069221a5ae22d8408ad8447a4a6c06"
    ],
    "attr-written": [
      0,
      47189480155,
      "7e8cfbb365254da22904be6a15d59030466624b558c1911070885cc362438d4e",
      "64686969eab24c7a3d8cc223f56bff74c74331ba1241bdc8ce622b8e5fcff894"
    ],
    "cache": [
      0,
      54868337725,
      "c07820b326c625bf3443c02481d8148d65464734bf0447ffd8137ed928868674",
      "2ceb351e7da3f5fb48a8242ec7859261d9a01e42b1d053df8c03f2f4959e3433"
    ],
    "cg-AbcInequalityRationals": [
      0,
      4763576763,
      "3952845f8ca659999a3c36488ea071342184ce13d1bd50ce4b6b85ddc5d174f4",
      "12dac203ca34cd1e6ad3e883999b5f99668b1d302880c0d8471e61a7bb94ce2d"
    ],
    "cg-SkolemProblem": [
      0,
      5047937460,
      "8233e02a45d9a010f1541f96121e191fa03168782c8e7ad4b833868e1751ae34",
      "0b7a7442a382bf843ed799974bf9d31304aeffbacc94b2b8c714299fac84a4d4"
    ],
    "cg-SzpiroConjectureSharp": [
      0,
      5795166775,
      "3551409b2a68b7ce9e7765b367aeac808e5447537eed121604d3b648ffc0bec5",
      "c12bc284051d88752bcd97a038e37dbcd80fcbdd76774e4f36e813e8d2f1e2bb"
    ],
    "cg-ZilberPinkConjecture": [
      0,
      6326313360,
      "ab10375448b97720d2d86a2025fee96c1b5da68dfd588e95124546a4daa1d85d",
      "1f08658cc6606acb7ebeb0577a33326ace121985db81184e22722995d67cf842"
    ],
    "cg-ZilberPinkHeights": [
      0,
      7469267113,
      "983211e1feccf53923fc98eea366b5b040a2c02db6945ddee8fddbaea37ef604",
      "d6779551dd8814947e89deb738cd3e753eee2b46c4ca62f3884fc062d6621aa3"
    ],
    "check-abcmatch2": [
      0,
      7494400478,
      "ba60889771df62ad070ca7fe6fd85035a828f028f811eec07ed082e6537e6341",
      "bd9fac11d555bd8c684a8977c5b381b41ae99e5481020da5bfd632912fb1482c"
    ],
    "control": [
      0,
      3429892014,
      "1def74cbd4f3c6aa6cea032e98e2ebac85e4d91b7a79321d5a3e54df5a4dcbd6",
      "ea47bae915d435cb787564eed3455e9e629a9c19cc9f104e114ed08327611839"
    ],
    "direct": [
      0,
      6006190146,
      "b39fd7d9b23592dc12eb5c915125fc27d396a25a3fda2d0bb07e2319a1c1989f",
      "0334cb63fa7eef78186ea05aaa862cf08c1324c9bc46ad0bc3eff1fdbc853d22"
    ],
    "direct-replay": [
      0,
      531060969937,
      "1d49ab1e61c35119a498ff28190a5b22aa79d6556dc5c3ed0973472aca0906b5",
      "c2fad6534420cd4b5b8daf2d1167789aa434664f19a6605c3a58a9b0dd2fbfcf"
    ],
    "effective": [
      0,
      127280109192,
      "31aa1be899c0f91c17160ba33645b4f8f56b000abda428e71a753667515f09c2",
      "af71507e9161f76677b2e7c1835623ab3f2728cccf1504c87d0e6cc23d79299c"
    ],
    "effective-replay": [
      0,
      369539301462,
      "bbe75032517708f45c872746bab222c8a701804fc8d1acecda4ae8300ec6d59e",
      "09d30c51718a698069748b69d90f22f5f124a268b4ab70e0a34eeb520fcb0a16"
    ],
    "erh": [
      0,
      541176231683,
      "78e67c27dba3cc14972290087e27664d59406057d3ff5428380b063864ec99f5",
      "432cc9f0193423530820a0ef20c05e084a278eb6513adc228f17503b5ef141c3"
    ],
    "formal": [
      0,
      17879159451,
      "9bcd33e93ba2280c599c700ce17878b1e57ebd62cb39e863ab654daed93d6bf1",
      "6275c9f154cf3e1168b7070f3bb7f469ec23da632109c6b38b875b66b73a4a1d"
    ],
    "inventory": [
      0,
      26844539144,
      "d2e5a4b356ba274d14eff7d7779c6ee134d3ddcb68b11f571b088dd0b53c608e",
      "092fcdffea7b20281a49d1df2fefd9c9021b240d365a1cb4cc3191ac927238b2"
    ],
    "match-audit": [
      0,
      31945841308,
      "653f328dfa1144b26228a4ae6e2d28ec8c27fe4372043269661d9aa9fa668343",
      "ba9e2a0f2c0e41fb7168bb9f71237a0d2b6ac96d11027eaa0adeefdc420d1d65"
    ],
    "matrix-abc": [
      0,
      8187243701,
      "2199bb30b09f049d0ad62cb1e1cdc9119e46355a7c3028254c2f046f8fce20cc",
      "fceff6eda65211b4e6f11810aa9a5de3376b6b173381a5788cba0ef7eb67bced"
    ],
    "matrix-direct": [
      0,
      9159008473,
      "3dc08b625d201fa39ceb245f0faf070aa0c40fc7ac60d0f6eef69626d3158cc8",
      "ee06434e88e8eb6e3d2fcf0d543cff99d1dc81347b6c69c74f3ab62ddb41f827"
    ],
    "matrix-effective": [
      0,
      9005664191,
      "b6d7cd304deb7a369dcc575525cc2bc4341ca3fca7fa2629b3c13eac4ca51e4f",
      "d01aa4907441488ee62f82e51a835eb469b57c5c5ff5905ae51748f4948463fb"
    ],
    "matrix-port": [
      0,
      8010006874,
      "6b766939c2ea00de563f65f44a6802b131070faa24515105e6962a8429ca0f07",
      "e425812c02024cc83954b34f4aac32d0cad69ee2bd4a4ce83e164e2e298b14e0"
    ],
    "matrix-vojta": [
      0,
      6226277319,
      "45431fd68675c421d6250766a6f3ab43fbc4f73304e23c5ce90b1afefb631d7a",
      "a58a1e93aa8ec0237544342ece51cdf120fa92b5145c581fa90c5cbf3eba3f50"
    ],
    "port": [
      0,
      4584126896,
      "5fe67d104cdaf2b5cec79dc95071eaaa37abc6a27eb5efdcbd5c6411b491edd5",
      "214277ba91093b7982cd9f395f3dac5d4a123c624ff25b88ce34f81df307561c"
    ],
    "port-fresh": [
      0,
      106049706841,
      "488a6bf6498a2f398d998a51dc8f1a37e24de62c6b757f3bbe0f8c0602aa9ef6",
      "a6f72ce7f5da684e8fa087fddf9721443453e4ca4e7bf25cb927c1213eca4e62"
    ],
    "print-abc": [
      0,
      4136003143,
      "9d9bda0a8935ff6b0c2a80f6e5d5a6284ef24ff91b9f38a89d12a6b56fbb22f4",
      "da435effecd4b2ac6b96f840eff68a8e0eef1bb9f0a3ad8b419e8c7afa342cce"
    ],
    "print-effective": [
      0,
      4683465007,
      "069c9f08f515e8cedd704b0721b76acc4abe09cd6481ce5403e2fd40dfc141dc",
      "d90931898561b867b02429827eff228946080c153b087ae171a3541f32809156"
    ],
    "print-vojta": [
      0,
      4680969001,
      "090e44e69a045aebe024815b6833faf2c5326c8f70c1dec21e07568d850ba5bd",
      "76a3048c787e8755051fca96232dad7d46069963a4f887073d476220eb56ae25"
    ],
    "replay-direct": [
      0,
      6338213138,
      "df7711989f7ea10d9305d1878ba580961c883dafc22cf9c0dcb34445b916ce8b",
      "a7dead02f3e37f3af387c6e4229f98912cd61f862de50652ad0b7034b7f82d59"
    ],
    "replay-w20": [
      0,
      6279314804,
      "2ad4d0e19a0c808490b6b00e5371b053f936c4f47461f04a8674aff8bbeb3577",
      "49233bdd0418d34228d704dd87adc2aad59038a8ff99a244c2337fefd67c39f5"
    ],
    "replay-written": [
      0,
      3686428227,
      "3bc15fa65b4e1614e4b329d675bde6a8b6fed47c4e6d7eeeb02f17906d5bee17",
      "2388e20f9c75a590cbd7e5608a5a34b42770e4acfd39b03bb4cbaab64eeb676e"
    ],
    "twist": [
      0,
      3879950991,
      "95ffb34a60dd1a9dc6e298ea1b8f389bec6446e63fc8743f538a73a08d52302f",
      "882ec505cab608c1b6f676d69262ce57c30af83ae1bb332b60aba676eb7c7b1c"
    ],
    "vojta": [
      0,
      598904761458,
      "c6a74328134b76ca3e4e0f6b72107290fad714f5f986058328eb0100e70d0b8f",
      "185dbac5fc7e4f0675e465fcae9479702c0c9bde8487db33a5d31e34063ac07f"
    ],
    "vojta-replay-v3": [
      0,
      920043857477,
      "3a078fcbc89763fbb473ba8d89cd77c636898a030176c45c2e2af71400995e2b",
      "831fc258821d9ca5c263efef62a301e8a0d7ccd0c132a221e25880676e2b4a93"
    ],
    "w20": [
      0,
      21384806325,
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
      "6f2fbf03b6d1bb7d49292dfdd7f995853016916ee58a2d16696a02172851e929"
    ],
    "w8": [
      0,
      13281218694,
      "dcdb6666dd6e6f8d838c4ef329dea7543bcd93e46cf8199b71829e894348cecd",
      "72b4d2912141754cf722bdf07677a48636225cc1473b2c49c4ad7d331fa176ed"
    ],
    "written-closure": [
      0,
      25109966630,
      "86441c565e42dfee22f03224197c1bdc3d03787e67751241ba6ab2137a9fa0d3",
      "b4aa5b992457096125de93477c3124687f02aebe4beeeac037d6d9a7371ff9d2"
    ]
  },
  "lake-manifest.json": "b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168",
  "lake_version": "Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)",
  "lakefile.lean": "ee45fe3b2f1ecf8fbdb0513b00fc6ed9195a612db9327cd76fc9b792de63190f",
  "lean-toolchain": "d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b",
  "lean_version": "Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)",
  "loaded_axioms": [
    [
      "Init.Prelude",
      "lcAny"
    ],
    [
      "Init.Prelude",
      "lcVoid"
    ],
    [
      "Init.Prelude",
      "sorryAx"
    ],
    [
      "Init.Prelude",
      "lcErased"
    ],
    [
      "Init.Prelude",
      "Classical.choice"
    ],
    [
      "Init.Prelude",
      "isScalarObj"
    ],
    [
      "Init.Prelude",
      "lcUnreachable"
    ],
    [
      "Init.Prelude",
      "lcProof"
    ],
    [
      "Init.Prelude",
      "Quot.lcInv"
    ],
    [
      "Init.Prelude",
      "lcCast"
    ],
    [
      "Init.Prelude",
      "Quot.sound"
    ],
    [
      "Init.Core",
      "Lean.ofReduceBool"
    ],
    [
      "Init.Core",
      "Lean.ofReduceNat"
    ],
    [
      "Init.Core",
      "propext"
    ],
    [
      "Init.Core",
      "Lean.trustCompiler"
    ]
  ],
  "mathlib": "d13f23b723b8a846827a245b89c10fc7d3f11612",
  "members": {
    "AbcInequalityFields.lean": "6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9",
    "AbcInequalityRationals.lean": "3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af",
    "AbcInequalityRelative.lean": "1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185",
    "ArtinHolomorphy.lean": "0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84",
    "BogomolovMiyaokaYau.lean": "260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70",
    "BombieriLangConjecture.lean": "9ce019f156c1238c39ead5dfc1f3d694288314fb43ce786f49dcdb7d1b4f16be",
    "BombieriLangHeights.lean": "4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d",
    "BombieriLangHypersurface.lean": "656d1e474e1d75ad4d2750290beeb145f9e67e87819948add4e20e280a4d5e2b",
    "ClassGroupsAndFields.lean": "f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af",
    "DedekindConjecture.lean": "80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4",
    "EffectiveFaltings.lean": "ae802dc4960fcbc48abc505a0fdb9defbc25b37186034dfa04fb6fdc0ddf3d5e",
    "EffectiveFaltingsCosets.lean": "51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb",
    "EffectiveMordell.lean": "ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a",
    "EffectiveMordellSharp.lean": "4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566",
    "EffectiveRidout.lean": "ce500f6345c95ab8eecc511ab8f7e1187b9ef841be0f943d21fb9b71f4e27a2d",
    "EffectiveRoth.lean": "c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548",
    "EffectiveShafarevich.lean": "6db94726324e3b09d3a19411c5a3735c53e7ee6b5bfbd566e4d5012b16be32dd",
    "EffectiveSubspace.lean": "6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7",
    "ErdosSzemeredi.lean": "2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384",
    "ExtendedRiemannHypothesis.lean": "babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f",
    "FourTermEquation.lean": "d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e",
    "FueterPolyaConjecture.lean": "6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92",
    "FueterPolyaExplicit.lean": "86a32ddbafe5c734f6c135d3c512ee8f8b90f5101b6bbc52ee867118e7df6849",
    "HeightConjecture.lean": "0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1",
    "LangSilvermanConjecture.lean": "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1",
    "MordellPlaneCurves.lean": "c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47",
    "PolynomialValues.lean": "d354dfbd3fbecd32f074da5291bb9b642f463c50a55f3ad24ce0c7504d61107a",
    "SerreUniformityQuestion.lean": "3b3654d52d7d8096451c355c56aec2aa982cf050ce5f8dd8384aad0d6473f8cc",
    "ShafarevichVarieties.lean": "a753bc1bb1db405210164e92c3853bb2bdc9b36cba8c22ea7befaa2a34f4ca43",
    "SharpMordellConjecture.lean": "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283",
    "SkolemPositivity.lean": "f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7",
    "SkolemProblem.lean": "5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b",
    "SzpiroConjecture.lean": "5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d",
    "SzpiroConjectureSharp.lean": "b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9",
    "TorsionConjecture.lean": "0fe297372b47e1874fa39ea69fc89ba00b86e05dd263e9aecac934272276f353",
    "UniformBombieriLang.lean": "67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4",
    "UniformMordellCount.lean": "9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166",
    "UniformMordellCountSharp.lean": "1db181196e4639ca695b149fec110603ae04a3df9f9116caba7b37e355166a19",
    "VojtaConjecture.lean": "85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd",
    "ZilberPinkConjecture.lean": "5f195ecbe9696f46b7e5f3d3a29296116d61c6ecaa4e0591ff724a464e274749",
    "ZilberPinkHeights.lean": "0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66"
  },
  "observations": {
    "schanuel": {
      "exit": null,
      "verdict": "queued-unobserved",
      "wall_ns": null
    },
    "zp": {
      "built_seen": 11322,
      "exit": null,
      "seen_utc": "2026-12-12T22:18:28+00:00",
      "started_utc": "2026-12-12T19:11:14.575780+00:00",
      "tail": [
        "\u2714 [21040/21619] Built OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.BlockCoordinates (29s)",
        "\u2714 [21041/21619] Built OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.SplitBasis (19s)"
      ],
      "verdict": "interrupted",
      "wall_ns": null
    }
  },
  "oleans": {
    "PortAudit": "b94c73104ed9f6dea679ec0ebc4f751965948a9fe2bf392fc0f15351f0d9bd0f",
    "abc": "a01d013ccaa74924dcd49066bd1954637cb25f6d359fd0f4b8e827f5c1adfee4",
    "ar-AbcInequalityFields": "441e2402654a63c3dd208a3ecff975f0807b58e6848102ff63a230e099348c22",
    "ar-AbcInequalityRationals": "d6125c756d093a6c503366be4f3a68024a94689b6e7ffab9159cced9a9dfd3db",
    "ar-AbcInequalityRelative": "a43915a6ab1c8890aadb337b97d993259792be71f6b7b5b61462ef204259f10d",
    "ar-ArtinHolomorphy": "ccfe5073403cac155df53a91c29b936e92efb90655536eb012812bd384ccb1cf",
    "ar-BogomolovMiyaokaYau": "fff087daa6603644c2ef05c9470a55a85fe5a4078ba362c78d7e7629f60c0541",
    "ar-BombieriLangConjecture": "03c1820bfdae3820475118663a5a006d69d01375a7e09381cb81a82fd5ddda35",
    "ar-BombieriLangHeights": "4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0",
    "ar-BombieriLangHypersurface": "7383f485b5e8870f26444bbc2a1d83db98da8f6e1e3229f1e42459ee7e9d3c0a",
    "ar-ClassGroupsAndFields": "31f8ce7a1019bc39cff74d3a16554a8a52520dc6e29379532be6dc0910f76496",
    "ar-DedekindConjecture": "d741c444597d86d9933b7f0e8cea9e677e892e78e4bc6bf0d467726ed5605f88",
    "ar-EffectiveFaltings": "0b0f7e4f072b2495e9567beb97c1ece6137118e07d97eae5236595e697ca4029",
    "ar-EffectiveFaltingsCosets": "774731f1c3bc65db2de0930f0da8693e692e94117ed7d8d0d7de0ba614c27eaf",
    "ar-EffectiveMordell": "3fd567810eb1710abc31ec9734dff6057939ab7f708830de21a40ab4c26c4d22",
    "ar-EffectiveMordellSharp": "cbc9e4d195a672772b7ba26429737f9151fd1e2b07e6b8054145de4eb220203a",
    "ar-EffectiveRidout": "433f546e85a5dc4b105bf3521e6719b3540619e091218e58e9c2c3f8c3ed9973",
    "ar-EffectiveRoth": "fe17c0b98dbbcdc65be1e3c873780448bd8fd349f2f6ad9fd21a81f67f1adb48",
    "ar-EffectiveShafarevich": "e78d07829571a38540cb2ebe4026ea7e96a01f04e395130c4a36367e454e2c50",
    "ar-EffectiveSubspace": "1a07347bac4b91f629e8f3a7f8d049e5af915b1c7a09c0596124cc2507262149",
    "ar-ErdosSzemeredi": "e2ce728b528981ba04fc905ef95ffad161f5957e4b2cb46e2965200fa972f4bb",
    "ar-ExtendedRiemannHypothesis": "d1d782acf246344d858137d9e624014438dcd53d45e51630183850081692f5ea",
    "ar-FourTermEquation": "1b0cd806fc427ee90f198662b842d895a816bf46774107759168e948664d6166",
    "ar-FueterPolyaConjecture": "e4ac4a2b5040df54b9cb03f3b09af09b074e351c4aa4e8748976ffb804e90192",
    "ar-FueterPolyaExplicit": "5ce15f0034f5cf8ab18dd8b43179b3a9a3f2db20018ffd51077b47c54e7d7b2d",
    "ar-HeightConjecture": "30077cd15a35b767816f120ddce4c65da207134f3c2ad4f483222d3e347c514d",
    "ar-LangSilvermanConjecture": "0d8ab5bfb77c8481c6f473c4e27730669f9ba721a7f55b282719b6fa9fa95401",
    "ar-MordellPlaneCurves": "5980036346ca781c50774f24f5eb816b113aad3b4460b671cbce102014e90c1a",
    "ar-PolynomialValues": "ce98aa41edcdc9e9b3927f4ed5faf9182c7c3e863582ace7438c0c6874c84e51",
    "ar-SerreUniformityQuestion": "d4646caab5291c5004d7beb1def9ebca18cd89bbb39ceaa13a5e1866e785e8a0",
    "ar-ShafarevichVarieties": "c2a8cfc04eb78c98c140315ad9e11ec195254d8da2fe06333c9144d3caaf3370",
    "ar-SharpMordellConjecture": "bef694527e0183b9bd8b06af951e677da1bf7b3a138f593720c00ad1a0c111b8",
    "ar-SkolemPositivity": "abfe72ec910222bf4085822c570483832aa4548c0ac26ee7f494153fbb7324c1",
    "ar-SkolemProblem": "c7fa416c0cf697d3ff7ec2a6ce0fed6e8622ec60791f05d3afccea0c2058c79a",
    "ar-SzpiroConjecture": "d5e127c9aa63b066d2cb09224140de65595de46780756b1df8844833a525ecef",
    "ar-SzpiroConjectureSharp": "26321aca895bb99927bd975622d574109718f0702410cccd4192718f54383efd",
    "ar-TorsionConjecture": "ca482fd28e2d777fec8dca85d847fd764ebebf5c62cb2d787dde4c1c48ce5f18",
    "ar-UniformBombieriLang": "50fe0c3fdef205d1925d0fbb223b64adf87d12d274beba6534efc3a6b73638ba",
    "ar-UniformMordellCount": "48bace15017da0382b30bbc130960ca307c1f44c89135f6d4d882aff9d54b338",
    "ar-UniformMordellCountSharp": "7398207b20d16554644b009cbf22a490500afb38bcbc17391b9d0990d58384d8",
    "ar-VojtaConjecture": "07a80d83006df0dd219ff0941a00a74b3b6174002c2c8a859e1a5ef57e8721d5",
    "ar-ZilberPinkConjecture": "8df757a22589fee9d9c41e3ce016487f050e9958f8fe81bd18faee09bc0494d5",
    "ar-ZilberPinkHeights": "23408f8189447e413af023ca5ebf03c07fd3d97a38a16ffe2c63368fd33958cd",
    "bridge": "f74abdcf20d845374104232a9846e55a13206559b0ff872922802a79dcc73143",
    "comparison": "31031cd209f9fd432b8fc08ed964026d1d82c833d261da2cdb10e69df6c8954c",
    "direct": "11dd206c06c093c7e676bca8a8b5847e51a16b81cfa6917d78c540674d52a0ec",
    "effective": "42ab6f22a24bfb7847813c3a8f68a13396327723aa72e8e83f821b5301e55480",
    "erh": "29676d6020ba51c9e9261cca57c30257fa369f61d5567d09e85103f4fb4cb7a7",
    "formal": "72bb23ebd8fd5923480e3b3f75a403162fbb74bb14890786e11540bd1a514c51",
    "port": "d3ee43d2488e015cc76477e925915bac4d4190e64570c2a939ae772209a0c30d",
    "print-abc": "ed303cc55ace93df84e32e276d84fc853454afdd552b72fa5a10777ad541f8ed",
    "print-effective": "c94a750d99b797f77d0c1d67236e6fee68b0093ab5c53dd00cf31b9c2348f81b",
    "print-vojta": "cb82523420829eec2bab68f69468155b90878fbd9e251363eaa759f4907e803e",
    "support": "d7bba3ef5d43cea7146e25239376174d3849f655a27bd23b52408e140c959bf6",
    "vojta": "b93b9a10be21c835ecec2d916f542f9ea52a159692819ede0b39a238ec4234a0"
  },
  "patches": {
    "AINTLIB-lean4341.patch": {
      "addflags": {},
      "binary": [
        "projects/DedekindResidue/DedekindResidue/CompletedZeta/PoissonSummation.lean",
        "projects/DedekindResidue/DedekindResidue/ExplicitFormula/ZeroCapture.lean",
        "projects/HasseWeil/HasseWeil/FormalGroup/FormalGroupLawSpec.lean",
        "projects/HasseWeil/HasseWeil/Foundation/Basic.lean",
        "projects/HasseWeil/HasseWeil/Foundation/ChordExpansion.lean",
        "projects/HasseWeil/HasseWeil/Foundation/Curves/Divisor/Miller.lean",
        "projects/HasseWeil/HasseWeil/Foundation/Curves/Divisor/PicZero.lean",
        "projects/HasseWeil/HasseWeil/Foundation/Curves/Divisor/PicZeroPushforward.lean",
        "projects/HasseWeil/HasseWeil/Foundation/Curves/IntegralClosure.lean",
        "projects/HasseWeil/HasseWeil/Foundation/Curves/Valuation/NoFinitePolesBridge.lean",
        "projects/HasseWeil/HasseWeil/Foundation/EC/SeparableKernelTorsor.lean",
        "projects/HasseWeil/HasseWeil/Foundation/EC/TranslateValuation.lean",
        "projects/HasseWeil/HasseWeil/Foundation/EC/TranslationOrd.lean",
        "projects/HasseWeil/HasseWeil/Foundation/Verschiebung/Genuine.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/Infrastructure.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/PoleDivisorFallback.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/Primitives.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/SepDegreeEqPointCount.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/SepDegreeWitnesses.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/FrobeniusGenericCovariance.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/OneSubDualDivisor.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/PencilDualDivisor.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/Scaling/FrobeniusGalois.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/Scaling/OneSub.lean",
        "projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/Scaling/Separable.lean",
        "projects/HasseWeil/HasseWeil/Isogeny/BaseChange/Basic.lean",
        "projects/HasseWeil/HasseWeil/Isogeny/FormalSeries.lean",
        "projects/HasseWeil/HasseWeil/Isogeny/GroupHom/PicZero.lean",
        "projects/HasseWeil/HasseWeil/Isogeny/OmegaCoeffViaFormalGroup.lean",
        "projects/HasseWeil/HasseWeil/Isogeny/SeparableWitnessReductions.lean",
        "projects/HasseWeil/HasseWeil/Isogeny/VerschiebungFactorization.lean"
      ],
      "delflags": {
        "admit": 1,
        "axiom": 204,
        "axioms": 6,
        "native_decide": 3,
        "ofReduceBool": 2,
        "partial": 6,
        "sorry": 11,
        "sorryAx": 4
      },
      "files": 158,
      "minus": 7058,
      "plus": 3375,
      "sha": "076bee4cee068ad938e611d266bb32f7f1798189336087e88c08c8b3ac58dff1",
      "size": 1332380,
      "textflags": {
        "admit": 2,
        "axioms": 1
      },
      "textsha": "d2ad528ff3c6415d4b31adc193615943e0e310b026824e2b70fae6399a956dce"
    },
    "AbsorptionCutoff-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {
        "sorry": 1
      },
      "files": 4,
      "minus": 18,
      "plus": 18,
      "sha": "8b35104dc12f807f594f7a61f7a183d967edcd0e601c7172e0e851e4c3adb3ba",
      "size": 5131,
      "textflags": {},
      "textsha": "8b35104dc12f807f594f7a61f7a183d967edcd0e601c7172e0e851e4c3adb3ba"
    },
    "ClassFieldTheory-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {
        "partial": 1
      },
      "files": 80,
      "minus": 13362,
      "plus": 17264,
      "sha": "0275686e2febd9c14523a94cbfae105e6cf30997ed0b2a1ea28c84d0d0c12ba5",
      "size": 1319196,
      "textflags": {},
      "textsha": "4dcd6c5856e9df81233cd16f0799b433bfb24378269e536422404eeddd9dd2d0"
    },
    "HexBareiss-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 1,
      "minus": 21,
      "plus": 21,
      "sha": "7e9c0b9822d0b5c3cfa6742ef446839c09809d0fdd469f03bda96939c096273e",
      "size": 6838,
      "textflags": {},
      "textsha": "4a19dc10246804fcad7114fdd8eb7efcbba89d8c0295d13577f4290035a7dde5"
    },
    "PrimeNumberTheoremAnd-lean4341.patch": {
      "addflags": {
        "partial": 1,
        "syntax": 1
      },
      "binary": [],
      "delflags": {
        "sorry": 2
      },
      "files": 55,
      "minus": 3459,
      "plus": 34322,
      "sha": "0890432340c0025973bcfe070b634355fa366cc831595f68526e4c73c8903d82",
      "size": 1993197,
      "textflags": {
        "partial": 1,
        "syntax": 1
      },
      "textsha": "b3cd2aaa8ba6f3517fd8449958ea327e77de1fa869ebdf77b1bfde3c617a06d3"
    },
    "SphereEversion-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 2,
      "minus": 3,
      "plus": 3,
      "sha": "5c7c8dba85e4636ed2fec14a5765e937f2b1c428eadb12168645b9d2c0046098",
      "size": 539,
      "textflags": {},
      "textsha": "1ae21911fced6431969e2a5e636f47c62fe850d69d3b6bef4c7534557fd19556"
    },
    "StrongPNT-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 10,
      "minus": 13,
      "plus": 26205,
      "sha": "2cac5cbef22987314f9293bebcf243d0a3341caaf0227925d1f8d4c31be924d7",
      "size": 1248207,
      "textflags": {},
      "textsha": "80f29a0067abbb872b023b36a48706d4c45733e613fd1f39abf3eeaf04819b70"
    },
    "Zeta3Irrational-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 11,
      "minus": 1128,
      "plus": 724,
      "sha": "169eb72e9d12740688467a0e6abf63923a60ec5f7ce8f49ca4b3684a22418901",
      "size": 169130,
      "textflags": {},
      "textsha": "bc633abbedbbd318f2d531033deb8dad474c1a72284c98917fe6d8afa90ceb34"
    },
    "belyi-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 15,
      "minus": 51,
      "plus": 63,
      "sha": "f54c2e211464c0f8194ce63a80a6562489f23f688b1c233efe3c2debfc1b9f66",
      "size": 18708,
      "textflags": {},
      "textsha": "ce3a1178d2933469279b4ee3654e8d5201b13269dae0ab97ded57996a85f217e"
    },
    "carleson-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 29,
      "minus": 666,
      "plus": 890,
      "sha": "8aa67adaeb6ef56967aa78c47a6c743f03ac72c125f503219a72dee5be23168c",
      "size": 233447,
      "textflags": {},
      "textsha": "8aa67adaeb6ef56967aa78c47a6c743f03ac72c125f503219a72dee5be23168c"
    },
    "complexitylib-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 3,
      "minus": 8,
      "plus": 2,
      "sha": "02d9667106cb1e5f249da125c80bc95c78b83c12f38119f248fd88572a2e553b",
      "size": 2163,
      "textflags": {},
      "textsha": "df9a584ca183bc2473cce657906e8ad7047376da9b60d29ec932c71dd64abbd1"
    },
    "cslib-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 1,
      "minus": 2,
      "plus": 4,
      "sha": "724336f4446abe3a625febbf839ec6768b4d86cffeb1e0c05fdb4ad57abdb689",
      "size": 1136,
      "textflags": {},
      "textsha": "724336f4446abe3a625febbf839ec6768b4d86cffeb1e0c05fdb4ad57abdb689"
    },
    "elliptic-curves-lean4341.patch": {
      "addflags": {
        "partial": 1
      },
      "binary": [],
      "delflags": {
        "partial": 1
      },
      "files": 22,
      "minus": 82,
      "plus": 104,
      "sha": "69e6575dae5797d43242694dc737b400b3e1e8fcb854094fead2a204a1f58632",
      "size": 37979,
      "textflags": {
        "partial": 1
      },
      "textsha": "dc491936659ca9abfe53b18348287069c06272a4b3c8cef393e5dc7b276122ff"
    },
    "fixed-point-theorems-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 7,
      "minus": 111,
      "plus": 78,
      "sha": "d70872e41e80b25191538d1659c4aa3a001349b5bd16f806c9e3833a502516e5",
      "size": 23143,
      "textflags": {},
      "textsha": "d70872e41e80b25191538d1659c4aa3a001349b5bd16f806c9e3833a502516e5"
    },
    "formal-schemes-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 5,
      "minus": 18,
      "plus": 23,
      "sha": "5376716aa94fe0c6907570d650dd6604f170687c218cea7028d09b9f95877cea",
      "size": 7995,
      "textflags": {},
      "textsha": "2b1798c53feb567b9c36a1d88ccf8ed67b3bbafd93cec667135f59aa6f85c76b"
    },
    "genl-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 3,
      "minus": 32,
      "plus": 40,
      "sha": "3a9edd7dd539e98f81145a3b6cc980c9d62a821b7d41e2591f9aa5c557a7b6fa",
      "size": 6516,
      "textflags": {},
      "textsha": "2c5826a9c0b0d32b077fea86880c6fb4f17cf5c10e06f9649f95f77a88574c93"
    },
    "gromov-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {
        "axioms": 61,
        "syntax": 1
      },
      "files": 63,
      "minus": 6382,
      "plus": 4879,
      "sha": "26a1924bef774183a2e0865f144b782dc1f78eb0246993a31a5d63193b7781bb",
      "size": 679242,
      "textflags": {},
      "textsha": "6cc2b983423d3a2ce92d2e350fdc2b5690fe36a20cd1f3d4cd24e9fc0878d4a5"
    },
    "heights-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 17,
      "minus": 62,
      "plus": 65,
      "sha": "bd3b58a301df273a199d9a0fe486b25d194df176afe32583289d42b64ab583a3",
      "size": 22638,
      "textflags": {},
      "textsha": "bd3b58a301df273a199d9a0fe486b25d194df176afe32583289d42b64ab583a3"
    },
    "iut-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 29,
      "minus": 181,
      "plus": 174,
      "sha": "610ef069f7de5a5d500ead287287b60f193269ea4ddc0011101a9c7c98356dd4",
      "size": 55593,
      "textflags": {},
      "textsha": "610ef069f7de5a5d500ead287287b60f193269ea4ddc0011101a9c7c98356dd4"
    },
    "lemmata-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 21,
      "minus": 74,
      "plus": 98,
      "sha": "03c3d26c90116e66b41d7ba0141b7792c80ae24eb23109adbcde80a42263c051",
      "size": 32983,
      "textflags": {},
      "textsha": "03c3d26c90116e66b41d7ba0141b7792c80ae24eb23109adbcde80a42263c051"
    },
    "oka-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 87,
      "minus": 347,
      "plus": 319,
      "sha": "02995b860e7d566a10adc3488439d38abc06dcb317ae4576d504c71c921816e7",
      "size": 117028,
      "textflags": {},
      "textsha": "1c9ade85238dbda269202455527588c94726f468b729bb7237873f7d759f18fb"
    },
    "orbicurve-cores-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 26,
      "minus": 72,
      "plus": 129,
      "sha": "4376110b9b7c823057cda21479a45de688c5138c81e5d4f1c050b632f168b93d",
      "size": 37139,
      "textflags": {},
      "textsha": "fdccdad695d33a3316f394db9adc1a2077d8f1a489b6fcd9d091fe9cf7de7a26"
    },
    "pi1-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 19,
      "minus": 48,
      "plus": 55,
      "sha": "816e0d8123d5622c5b3415675638053ae31126a829e4f21d96f7af28db292f5f",
      "size": 21899,
      "textflags": {},
      "textsha": "fd2c281ff741eb1529019a47ddc628dba0d6fe25dfb2e8a5b25bbf1acebc88cb"
    },
    "rellich-kondrachov-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 15,
      "minus": 785,
      "plus": 945,
      "sha": "0c121d8517dfeadc93ef24fe2deb56beec7cb3998e2552dee8f61c780b1408c8",
      "size": 147331,
      "textflags": {},
      "textsha": "0c121d8517dfeadc93ef24fe2deb56beec7cb3998e2552dee8f61c780b1408c8"
    },
    "schoenflies-lean-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 68,
      "minus": 351,
      "plus": 379,
      "sha": "4cbc255a2be785e6b617ecd61cdaf67e6d236d65a87f284380f2713670c8e350",
      "size": 126127,
      "textflags": {},
      "textsha": "f46339a5e1e7ff2291ef57925e0c50564a47281fdb388da944921b305fd0484f"
    },
    "tate-curves-theta-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 3,
      "minus": 18,
      "plus": 20,
      "sha": "885a19a0dc2d004aaece1987e2b7d2ff4745aef8881cbc53971a852cc5644c3f",
      "size": 4905,
      "textflags": {},
      "textsha": "79dddb71e19a657d800f49951fec4f4772697b51b1620c948fac325c0946304b"
    },
    "tempered-fundamental-groups-lean4341.patch": {
      "addflags": {},
      "binary": [],
      "delflags": {},
      "files": 6,
      "minus": 35,
      "plus": 51,
      "sha": "f2e51b5f38459f11515c21801c92c39de85a8feb5f2b490ebbe07a93511a8860",
      "size": 11824,
      "textflags": {},
      "textsha": "2e9f032eea25a1f458f2ab4e48f0a27e9f5e48d74b7b7553d821dfeeffc87e4e"
    }
  },
  "patches/README.md": "6d2020cdb49a99331391ea3331bd817a8b31fad33e5be4555247c9f1194542e2",
  "pinsha": "ce157bfe06375b771a331ec2e3a6e1e6e8a05fc137190c8c1ab8a0ad0371aa98",
  "prints": {
    "abcmatch2": "'ArchiveComparison.radical_identical' depends on axioms: [propext, Classical.choice, Quot.sound]\n'ArchiveComparison.archive_with_external_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]\n'ArchiveComparison.exact_remaining_bound' depends on axioms: [propext, Classical.choice, Quot.sound]\n'ArchiveComparison.strict_multiplier_gap' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
    "as_written": "'ExtendedRiemannHypothesis.statement' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
    "control": "'zeta_body' depends on axioms: [propext, Classical.choice, Quot.sound]\n'ExtendedRiemannHypothesis.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]\n'AbcInequalityRationals.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]\n'AbcInequalityFields.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]\n'AbcInequalityRelative.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]\n'VojtaConjecture.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]\n'ZilberPinkConjecture.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]\n'ZilberPinkHeights.statement' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]\n",
    "direct": "'direct_erh' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'OAI.NumberTheory.GRH.generalized_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.ERH.extended_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n",
    "port": "'DirectArrowW20ZPOrbit.exists_isFrame_of_mem_hermitianDomain' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW20ZPOrbit.closed_arithmeticAction_mem' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW20ZPOrbit.isForm_cosetProd' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW20ZPOrbit.orbit_subvariety_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW20ZPOrbit.orbit_subvariety_of_separating_model' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW20ZPOrbit.pure_orbit_subvariety_of_modelHeights' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW20ZPOrbit.pure_wellDefined_of_two_clauses' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW20ZPOrbit.pure_zilberPink_of_two_clauses' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW20ZPOrbit.mixedShimura_exists_isFrame_of_mem_hermitianDomain' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW20ZPOrbit.mixedShimura_hull_eq_self_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW20ZPOrbit.mixed_closed_hull_clause' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW20ZPOrbit.mixed_zilberPink_of_six_clauses' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
    "print-abc": "'OAI.NumberTheory.ABC.abc' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.ABC.abc.variants.lt_constant_mul' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.ABC.abc.variants.quality' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
    "print-effective": "'OAI.NumberTheory.ABC.Effective.explicit_abc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.ABC.Effective.log_radical_bound' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.ABC.Effective.computable_optimal_search' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.ABC.Effective.effective_abc' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
    "print-vojta": "'OAI.NumberTheory.Vojta.truncated_height_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.Vojta.height_bound_on_open' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.Vojta.strong_bombieri_lang' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
    "twist": "'OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist.statement' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n",
    "w8": "'DirectArrowW8ZP.pure_modelHeights_optimal_and_hulls' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8ZP.pure_modelHeights_least_special_hull' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8ZP.pure_zilberPink_of_three_clauses' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8ZP.mixed_heights_certified_optimal_finiteness' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.int_add_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.int_mul_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.int_natAbs_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.int_nonneg_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.recurrenceStep_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.listRecurrence_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.recSeqList_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.listRecurrence_isLinear' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.inputHeight_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.inputHeight_init' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.isSimpleRecurrence_of_isSimpleList' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.skolem_primrec_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.skolem_computable_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.skolemPeriod_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.signsExplicit_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.skolemPeriod_pos' depends on axioms: [propext]\n'DirectArrowW8Skolem.skolemDecidable_of_zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.skolemProblem_iff_five' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.skolemProblem_implies_three_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.positivity_explicit_finite_test' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.zerosPeriodicFrom_finite_test' depends on axioms: [propext, Quot.sound]\n'DirectArrowW8Skolem.skolemBound_add_period_of_periodic_explicit' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Skolem.zerosPeriodicFrom_zeroSet_description' depends on axioms: [propext, Quot.sound]\n'DirectArrowW8Skolem.inputHeight_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.skolemZeroSet_of_periodic_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.skolemDecidable_of_periodic_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.positivityDecision_of_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Skolem.skolemProblem_iff_three_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.valuation_eq_of_pow_dvd_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.isModelOf_baseChange' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.conductorExponent_add_component_le_of_feasible' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Tate.additive_disc_divisibility' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.zero_not_mem_oggValues_of_all_models_bad' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.model_discriminant_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.all_models_bad_of_multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.conductorExponent_eq_one_of_multiplicative' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Tate.isTateForm_disc_divisibility' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.conductorExponent_add_component_le_of_nonsingular' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Tate.conductorExponent_add_component_le_of_isElliptic' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Tate.conductorExponent_add_component_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.isTateForm_typeI_zero' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.isTateForm_typeI_of_orders' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.conductorExponent_eq_zero_of_good' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.one_mem_oggValues_of_multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.conductorExponent_le_one_of_multiplicative' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Tate.conductorExponent_pos_of_nonempty_of_zero_not_mem' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Tate.conductorExponent_eq_one_of_multiplicative_of_zero_not_mem' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Tate.minDiscOrd_le_of_model' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.minDiscOrd_eq_zero_of_good' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.condExp_eq_zero_of_good' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.condExp_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.condExp_eq_one_of_minimal_multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.elevenA1_discriminant' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.elevenA1_c4' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.elevenA1_isModelOf' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.elevenA1_good_primes' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.elevenA1_typeI_five' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.elevenA1_not_typeI_zero' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.elevenA1_conductorExponent_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.elevenA1_conductorExponent_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Tate.conductorExponent_add_component_le_iff_nonsingular_or_one_component' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Conductor.integer_local_model' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.integer_local_exponent_zero' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.localExponent_support_subset' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.localExponent_support_finite' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.conductor_eq_finite_product' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.conductor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.conductor_dvd_finite_product' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.prime_dvd_conductor_iff' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.good_prime_not_dvd_conductor' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.integer_local_exponent_one' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.multiplicative_prime_dvd_conductor' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Conductor.multiplicative_part_conductor_eq_radical_part' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Conductor.radical_conductor_dvd_radical_discriminant' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Conductor.conductor_eq_radical_of_semistable_exponents' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Conductor.conductor_eq_radical_of_multiplicative_bad_primes' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Conductor.elevenA1_conductor' depends on axioms: [propext, Classical.choice, Quot.sound]\n'DirectArrowW8Minimality.globallyMinimal_of_twelfth_power_free' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'DirectArrowW8Minimality.elevenA1_isGloballyMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
  },
  "registrations": [
    "unsafe\tInit.Prelude\tlcAny",
    "axiom\tInit.Prelude\tlcAny",
    "implemented_by\tInit.Prelude\tLean.Name.num\tLean.Name.num._override",
    "unsafe\tInit.Prelude\tlcVoid",
    "axiom\tInit.Prelude\tlcVoid",
    "axiom\tInit.Prelude\tsorryAx",
    "unsafe\tInit.Prelude\tArray.get!InternalBorrowed",
    "implemented_by\tInit.Prelude\tLean.Macro.mkMethods\tLean.Macro.mkMethodsImp",
    "unsafe\tInit.Prelude\tLean.TSyntaxArray.rawImpl",
    "unsafe\tInit.Prelude\tlcErased",
    "axiom\tInit.Prelude\tlcErased",
    "implemented_by\tInit.Prelude\tLean.TSyntaxArray.raw\tLean.TSyntaxArray.rawImpl",
    "implemented_by\tInit.Prelude\tLean.TSyntaxArray.mk\tLean.TSyntaxArray.mkImpl",
    "axiom\tInit.Prelude\tClassical.choice",
    "unsafe\tInit.Prelude\tLean.Name.anonymous._override",
    "unsafe\tInit.Prelude\tArray.getInternalBorrowed",
    "unsafe\tInit.Prelude\tLean.Name.casesOn._override",
    "implemented_by\tInit.Prelude\tLean.Macro.getMethods\tLean.Macro.getMethodsImp",
    "unsafe\tInit.Prelude\tisScalarObj",
    "axiom\tInit.Prelude\tisScalarObj",
    "unsafe\tInit.Prelude\tunsafeCast._proof_1",
    "unsafe\tInit.Prelude\tlcUnreachable",
    "axiom\tInit.Prelude\tlcUnreachable",
    "unsafe\tInit.Prelude\tLean.Name.num._override",
    "unsafe\tInit.Prelude\tlcProof",
    "axiom\tInit.Prelude\tlcProof",
    "unsafe\tInit.Prelude\tQuot.lcInv",
    "axiom\tInit.Prelude\tQuot.lcInv",
    "unsafe\tInit.Prelude\tLean.Name.str._override",
    "unsafe\tInit.Prelude\tLean.Name.hash._override",
    "unsafe\tInit.Prelude\tLean.Macro.mkMethodsImp",
    "implemented_by\tInit.Prelude\tLean.Name.anonymous\tLean.Name.anonymous._override",
    "unsafe\tInit.Prelude\tlcCast",
    "axiom\tInit.Prelude\tlcCast",
    "unsafe\tInit.Prelude\tunsafeCast",
    "implemented_by\tInit.Prelude\tLean.Name.casesOn\tLean.Name.casesOn._override",
    "unsafe\tInit.Prelude\tLean.TSyntaxArray.mkImpl",
    "implemented_by\tInit.Prelude\tLean.Name.hash\tLean.Name.hash._override",
    "unsafe\tInit.Prelude\tLean.Macro.getMethodsImp",
    "implemented_by\tInit.Prelude\tLean.Name.str\tLean.Name.str._override",
    "axiom\tInit.Prelude\tQuot.sound",
    "axiom\tInit.Core\tLean.ofReduceBool",
    "axiom\tInit.Core\tLean.ofReduceNat",
    "axiom\tInit.Core\tpropext",
    "axiom\tInit.Core\tLean.trustCompiler",
    "implemented_by\tInit.Data.Repr\tNat.repr\tNat.reprFast",
    "unsafe\tInit.Util\twithPtrEqUnsafe",
    "unsafe\tInit.Util\tptrAddrUnsafe",
    "unsafe\tInit.Util\tptrEq",
    "unsafe\tInit.Util\tptrEqList",
    "unsafe\tInit.Util\twithPtrAddrUnsafe",
    "unsafe\tInit.Util\tisExclusiveUnsafe",
    "implemented_by\tInit.Util\twithPtrEq\twithPtrEqUnsafe",
    "implemented_by\tInit.Util\twithPtrAddr\twithPtrAddrUnsafe",
    "unsafe\tInit.Data.Array.Basic\tArray.anyMUnsafe",
    "unsafe\tInit.Data.Array.Basic\t_private.Init.Data.Array.Basic.0.Array.modifyMUnsafe._proof_1",
    "unsafe\tInit.Data.Array.Basic\t_private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop",
    "unsafe\tInit.Data.Array.Basic\tArray.forIn'Unsafe",
    "unsafe\tInit.Data.Array.Basic\tArray.mapFinIdxMUnsafe",
    "implemented_by\tInit.Data.Array.Basic\tArray.anyM\tArray.anyMUnsafe",
    "unsafe\tInit.Data.Array.Basic\tArray.foldlMUnsafe",
    "unsafe\tInit.Data.Array.Basic\t_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold",
    "unsafe\tInit.Data.Array.Basic\t_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold",
    "unsafe\tInit.Data.Array.Basic\t_private.Init.Data.Array.Basic.0.Array.mapFinIdxMUnsafe.map",
    "unsafe\tInit.Data.Array.Basic\tArray.modifyMUnsafe",
    "implemented_by\tInit.Data.Array.Basic\tArray.modifyM\tArray.modifyMUnsafe",
    "implemented_by\tInit.Data.Array.Basic\tArray.foldlM\tArray.foldlMUnsafe",
    "implemented_by\tInit.Data.Array.Basic\tArray.mapFinIdxM\tArray.mapFinIdxMUnsafe",
    "unsafe\tInit.Data.Array.Basic\tArray.mapMUnsafe",
    "unsafe\tInit.Data.Array.Basic\tArray.foldrMUnsafe",
    "implemented_by\tInit.Data.Array.Basic\tArray.mapM\tArray.mapMUnsafe",
    "unsafe\tInit.Data.Array.Basic\tArray.ugetBorrowed",
    "implemented_by\tInit.Data.Array.Basic\tArray.forIn'\tArray.forIn'Unsafe",
    "implemented_by\tInit.Data.Array.Basic\tArray.foldrM\tArray.foldrMUnsafe",
    "unsafe\tInit.Data.Array.Basic\t_private.Init.Data.Array.Basic.0.Array.anyMUnsafe.any",
    "unsafe\tInit.Data.Array.Basic\t_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map",
    "unsafe\tInit.System.ST\tST.Prim.Ref.modifyGetUnsafe",
    "implemented_by\tInit.System.ST\tST.Prim.Ref.modify\tST.Prim.Ref.modifyUnsafe",
    "unsafe\tInit.System.ST\tST.Prim.Ref.modifyUnsafe",
    "unsafe\tInit.System.ST\tST.Prim.Ref.take",
    "unsafe\tInit.System.ST\tST.Ref.take",
    "implemented_by\tInit.System.ST\tST.Prim.Ref.modifyGet\tST.Prim.Ref.modifyGetUnsafe",
    "implemented_by\tInit.Data.List.BasicAux\tList.mapMonoM\t_private.Init.Data.List.BasicAux.0.List.mapMonoMImp",
    "unsafe\tInit.Data.List.BasicAux\t_private.Init.Data.List.BasicAux.0.List.mapMonoMImp",
    "implemented_by\tInit.Data.List.Attach\tList.attachWith\t_private.Init.Data.List.Attach.0.List.attachWithImpl",
    "unsafe\tInit.Data.List.Attach\t_private.Init.Data.List.Attach.0.List.attachWithImpl",
    "implemented_by\tInit.Data.ByteArray.Basic\tByteArray.foldlM\tByteArray.foldlMUnsafe",
    "implemented_by\tInit.Data.ByteArray.Basic\tByteArray.forIn\tByteArray.forInUnsafe",
    "unsafe\tInit.Data.ByteArray.Basic\tByteArray.foldlMUnsafe",
    "unsafe\tInit.Data.ByteArray.Basic\tByteArray.forInUnsafe.loop",
    "unsafe\tInit.Data.ByteArray.Basic\tByteArray.foldlMUnsafe.fold",
    "unsafe\tInit.Data.ByteArray.Basic\tByteArray.forInUnsafe",
    "implemented_by\tInit.WFExtrinsicFix\tWellFounded.extrinsicFix\t_private.Init.WFExtrinsicFix.0.WellFounded.opaqueFix",
    "implemented_by\tInit.WFExtrinsicFix\tWellFounded.extrinsicFix\u2082\t_private.Init.WFExtrinsicFix.0.WellFounded.opaqueFix\u2082",
    "implemented_by\tInit.WFExtrinsicFix\tWellFounded.extrinsicFix\u2083\tWellFounded.opaqueFix\u2083",
    "unsafe\tInit.Data.Array.Attach\t_private.Init.Data.Array.Attach.0.Array.attachWithImpl",
    "implemented_by\tInit.Data.Array.Attach\tArray.attachWith\t_private.Init.Data.Array.Attach.0.Array.attachWithImpl",
    "implemented_by\tInit.Data.Option.Attach\tOption.attachWith\t_private.Init.Data.Option.Attach.0.Option.attachWithImpl",
    "unsafe\tInit.Data.Option.Attach\t_private.Init.Data.Option.Attach.0.Option.attachWithImpl",
    "implemented_by\tInit.Data.Array.BasicAux\tArray.mapMonoM\t_private.Init.Data.Array.BasicAux.0.mapMonoMImp",
    "unsafe\tInit.Data.Array.BasicAux\t_private.Init.Data.Array.BasicAux.0.mapMonoMImp.go",
    "unsafe\tInit.Data.Array.BasicAux\t_private.Init.Data.Array.BasicAux.0.mapMonoMImp",
    "unsafe\tInit.Data.FloatArray.Basic\tFloatArray.forInUnsafe",
    "unsafe\tInit.Data.FloatArray.Basic\t_private.Init.Data.FloatArray.Basic.0.FloatArray.foldlMUnsafe.fold",
    "unsafe\tInit.Data.FloatArray.Basic\tFloatArray.foldlMUnsafe",
    "implemented_by\tInit.Data.FloatArray.Basic\tFloatArray.forIn\tFloatArray.forInUnsafe",
    "unsafe\tInit.Data.FloatArray.Basic\t_private.Init.Data.FloatArray.Basic.0.FloatArray.forInUnsafe.loop",
    "implemented_by\tInit.Data.FloatArray.Basic\tFloatArray.foldlM\tFloatArray.foldlMUnsafe",
    "unsafe\tInit.System.IO\tunsafeIO",
    "unsafe\tInit.System.IO\tunsafeEIO",
    "unsafe\tInit.System.IO\tunsafeBaseIO",
    "unsafe\tInit.System.IO\tRuntime.markPersistent",
    "unsafe\tInit.Data.Vector.Attach\t_private.Init.Data.Vector.Attach.0.Vector.attachWithImpl",
    "implemented_by\tInit.Data.Vector.Attach\tVector.attachWith\t_private.Init.Data.Vector.Attach.0.Vector.attachWithImpl",
    "implemented_by\tInit.While\trepeatM\t_private.Init.While.0.repeatM.erased",
    "unsafe\tInit.Dynamic\tTypeName.mk",
    "unsafe\tInit.Dynamic\t_private.Init.Dynamic.0.TypeName.typeNameImpl",
    "implemented_by\tInit.Dynamic\tDynamic.mk\t_private.Init.Dynamic.0.Dynamic.mkImpl",
    "implemented_by\tInit.Dynamic\tTypeName.typeName\t_private.Init.Dynamic.0.TypeName.typeNameImpl",
    "implemented_by\tInit.Dynamic\tDynamic.get?\t_private.Init.Dynamic.0.Dynamic.get?Impl",
    "unsafe\tInit.Dynamic\t_private.Init.Dynamic.0.Dynamic.typeNameImpl",
    "unsafe\tInit.Dynamic\t_private.Init.Dynamic.0.Dynamic.get?Impl",
    "implemented_by\tInit.Dynamic\tDynamic.typeName\t_private.Init.Dynamic.0.Dynamic.typeNameImpl",
    "unsafe\tInit.Dynamic\t_private.Init.Dynamic.0.Dynamic.mkImpl",
    "unsafe\tInit.ShareCommon\tShareCommon.Object.ptrEq",
    "unsafe\tInit.ShareCommon\tShareCommon.mkStateImpl",
    "implemented_by\tInit.ShareCommon\tShareCommon.StateFactory.mk\tShareCommon.StateFactory.mkImpl",
    "implemented_by\tInit.ShareCommon\tShareCommon.State.mk\tShareCommon.mkStateImpl",
    "unsafe\tInit.ShareCommon\tShareCommon.StateFactory.get",
    "unsafe\tInit.ShareCommon\tShareCommon.StateFactory.mkImpl",
    "unsafe\tInit.ShareCommon\tShareCommon.Object.ptrHash",
    "unsafe\tInit.ShareCommon\tShareCommon.Object.eq",
    "unsafe\tInit.ShareCommon\tShareCommon.Object.hash",
    "unsafe\tLean.ImportingFlag\tLean.enableInitializersExecution",
    "implemented_by\tLean.Data.Name\t_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl.unsafe_impl_2\t_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl.unsafe_1",
    "implemented_by\tLean.Data.Name\tLean.Name.quickCmp\t_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl",
    "unsafe\tLean.Data.Name\t_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl.unsafe_1",
    "implemented_by\tLean.Level\tLean.Level.mvar\tLean.Level.mvar._override",
    "implemented_by\tLean.Level\tLean.Level.max\tLean.Level.max._override",
    "implemented_by\tLean.Level\tLean.Level.data\tLean.Level.data._override",
    "implemented_by\tLean.Level\tLean.Level.succ\tLean.Level.succ._override",
    "implemented_by\tLean.Level\tLean.Level.param\tLean.Level.param._override",
    "unsafe\tLean.Level\tLean.Level.casesOn._override",
    "implemented_by\tLean.Level\tLean.Level.imax\tLean.Level.imax._override",
    "implemented_by\tLean.Level\tLean.Level.zero\tLean.Level.zero._override",
    "implemented_by\tLean.Level\tLean.Level.updateMax!\t_private.Lean.Level.0.Lean.Level.updateMax!Impl",
    "unsafe\tLean.Level\tLean.Level.zero._override",
    "unsafe\tLean.Level\tLean.Level.imax._override",
    "implemented_by\tLean.Level\tLean.Level.updateSucc!\t_private.Lean.Level.0.Lean.Level.updateSucc!Impl",
    "unsafe\tLean.Level\t_private.Lean.Level.0.Lean.Level.updateIMax!Impl",
    "unsafe\tLean.Level\tLean.Level.data._override",
    "unsafe\tLean.Level\tLean.Level.max._override",
    "unsafe\tLean.Level\tLean.Level.succ._override",
    "implemented_by\tLean.Level\tLean.Level.casesOn\tLean.Level.casesOn._override",
    "implemented_by\tLean.Level\tLean.Level.updateIMax!\t_private.Lean.Level.0.Lean.Level.updateIMax!Impl",
    "unsafe\tLean.Level\t_private.Lean.Level.0.Lean.Level.updateSucc!Impl",
    "unsafe\tLean.Level\tLean.Level.mvar._override",
    "unsafe\tLean.Level\tLean.Level.param._override",
    "unsafe\tLean.Level\t_private.Lean.Level.0.Lean.Level.updateMax!Impl",
    "implemented_by\tLean.Expr\tLean.Expr.mdata\tLean.Expr.mdata._override",
    "implemented_by\tLean.Expr\tLean.Expr.sort\tLean.Expr.sort._override",
    "unsafe\tLean.Expr\tLean.Expr.letE._override",
    "implemented_by\tLean.Expr\tLean.Expr.bvar\tLean.Expr.bvar._override",
    "implemented_by\tLean.Expr\tLean.Expr.updateForall!\t_private.Lean.Expr.0.Lean.Expr.updateForall!Impl",
    "unsafe\tLean.Expr\tLean.Expr.casesOn._override",
    "implemented_by\tLean.Expr\tLean.Expr.updateLet!\t_private.Lean.Expr.0.Lean.Expr.updateLet!Impl",
    "implemented_by\tLean.Expr\tLean.Expr.fvar\tLean.Expr.fvar._override",
    "implemented_by\tLean.Expr\tLean.Expr.proj\tLean.Expr.proj._override",
    "implemented_by\tLean.Expr\tLean.Expr.updateSort!\t_private.Lean.Expr.0.Lean.Expr.updateSort!Impl",
    "unsafe\tLean.Expr\t_private.Lean.Expr.0.Lean.Expr.updateLet!Impl",
    "unsafe\tLean.Expr\tLean.Expr.const._override",
    "implemented_by\tLean.Expr\tLean.Expr.updateConst!\t_private.Lean.Expr.0.Lean.Expr.updateConst!Impl",
    "implemented_by\tLean.Expr\tLean.Expr.app\tLean.Expr.app._override",
    "unsafe\tLean.Expr\t_private.Lean.Expr.0.Lean.Expr.updateForall!Impl",
    "unsafe\tLean.Expr\tLean.Expr.bvar._override",
    "implemented_by\tLean.Expr\tLean.Expr.updateApp!\t_private.Lean.Expr.0.Lean.Expr.updateApp!Impl",
    "implemented_by\tLean.Expr\tLean.Expr.lit\tLean.Expr.lit._override",
    "unsafe\tLean.Expr\tLean.Expr.forallE._override",
    "unsafe\tLean.Expr\t_private.Lean.Expr.0.Lean.Expr.updateConst!Impl",
    "unsafe\tLean.Expr\t_private.Lean.Expr.0.Lean.Expr.updateSort!Impl",
    "unsafe\tLean.Expr\t_private.Lean.Expr.0.Lean.Expr.updateApp!Impl",
    "implemented_by\tLean.Expr\tLean.Expr.forallE\tLean.Expr.forallE._override",
    "unsafe\tLean.Expr\t_private.Lean.Expr.0.Lean.Expr.updateMData!Impl",
    "implemented_by\tLean.Expr\tLean.Expr.updateProj!\t_private.Lean.Expr.0.Lean.Expr.updateProj!Impl",
    "unsafe\tLean.Expr\tLean.Expr.sort._override",
    "unsafe\tLean.Expr\tLean.Expr.mdata._override",
    "unsafe\tLean.Expr\tLean.Expr.fvar._override",
    "unsafe\tLean.Expr\tLean.Expr.app._override",
    "implemented_by\tLean.Expr\tLean.Expr.const\tLean.Expr.const._override",
    "unsafe\tLean.Expr\tLean.Expr.mvar._override",
    "unsafe\tLean.Expr\tLean.Expr.lam._override",
    "implemented_by\tLean.Expr\tLean.Expr.updateLambda!\t_private.Lean.Expr.0.Lean.Expr.updateLambda!Impl",
    "implemented_by\tLean.Expr\tLean.Expr.letE\tLean.Expr.letE._override",
    "implemented_by\tLean.Expr\tLean.Expr.mvar\tLean.Expr.mvar._override",
    "implemented_by\tLean.Expr\tLean.Expr.lam\tLean.Expr.lam._override",
    "unsafe\tLean.Expr\t_private.Lean.Expr.0.Lean.Expr.updateProj!Impl",
    "implemented_by\tLean.Expr\tLean.Expr.casesOn\tLean.Expr.casesOn._override",
    "unsafe\tLean.Expr\tLean.Expr.lit._override",
    "unsafe\tLean.Expr\t_private.Lean.Expr.0.Lean.Expr.updateLambda!Impl",
    "implemented_by\tLean.Expr\tLean.Expr.updateMData!\t_private.Lean.Expr.0.Lean.Expr.updateMData!Impl",
    "unsafe\tLean.Expr\tLean.Expr.proj._override",
    "unsafe\tLean.Util.Profile\tLean.profileitIOUnsafe",
    "implemented_by\tLean.Util.Profile\tLean.profileitIO\tLean.profileitIOUnsafe",
    "unsafe\tLean.Util.PtrSet\tLean.PtrMap.find?",
    "unsafe\tLean.Util.PtrSet\tLean.PtrSet.insert",
    "unsafe\tLean.Util.PtrSet\tLean.instHashablePtr",
    "unsafe\tLean.Util.PtrSet\tLean.PtrMap",
    "unsafe\tLean.Util.PtrSet\tLean.PtrMap.insert",
    "unsafe\tLean.Util.PtrSet\tLean.PtrSet.contains",
    "unsafe\tLean.Util.PtrSet\tLean.mkPtrMap",
    "unsafe\tLean.Util.PtrSet\tLean.mkPtrSet",
    "unsafe\tLean.Util.PtrSet\tLean.instBEqPtr",
    "unsafe\tLean.Util.PtrSet\tLean.PtrMap.contains",
    "unsafe\tLean.Util.PtrSet\tLean.PtrSet",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.recOn",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.mk._flat_ctor",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.visitedConsts",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.visited",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.noConfusion",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.visited._default",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.casesOn",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.foldUnsafe",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.mk.noConfusion",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.ctorIdx",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.noConfusionType",
    "unsafe\tLean.Util.FoldConsts\t_private.Lean.Util.FoldConsts.0.Lean.Expr.FoldConstsImpl.fold.visit",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.FoldM",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.fold",
    "implemented_by\tLean.Util.FoldConsts\tLean.Expr.foldConsts\tLean.Expr.FoldConstsImpl.foldUnsafe",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.mk",
    "unsafe\tLean.Util.FoldConsts\tLean.Expr.FoldConstsImpl.State.rec",
    "implemented_by\tLean.LoadDynlib\t_private.Lean.LoadDynlib.0.Lean.loadDynlib.unsafe_impl_2\t_private.Lean.LoadDynlib.0.Lean.loadDynlib.unsafe_1",
    "unsafe\tLean.LoadDynlib\t_private.Lean.LoadDynlib.0.Lean.loadDynlib.unsafe_1",
    "implemented_by\tLean.LoadDynlib\t_private.Lean.LoadDynlib.0.Lean.loadPlugin.unsafe_impl_8\t_private.Lean.LoadDynlib.0.Lean.loadPlugin.unsafe_7",
    "implemented_by\tLean.LoadDynlib\t_private.Lean.LoadDynlib.0.Lean.loadPlugin.unsafe_impl_5\t_private.Lean.LoadDynlib.0.Lean.loadPlugin.unsafe_4",
    "unsafe\tLean.LoadDynlib\t_private.Lean.LoadDynlib.0.Lean.loadPlugin.unsafe_4",
    "unsafe\tLean.LoadDynlib\tLean.Dynlib.Symbol.runAsInit",
    "unsafe\tLean.LoadDynlib\t_private.Lean.LoadDynlib.0.Lean.loadPlugin.unsafe_7",
    "unsafe\tLean.CompactedRegion\tLean.CompactedRegion.read",
    "unsafe\tLean.CompactedRegion\tLean.CompactedRegion.save",
    "unsafe\tLean.CompactedRegion\tLean.CompactedRegion.free",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.saveModuleDataParts.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.finalizeImport.unsafe_impl_12\t_private.Lean.Environment.0.Lean.finalizeImport.unsafe_11",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.finalizeImport.unsafe_impl_6\t_private.Lean.Environment.0.Lean.finalizeImport.unsafe_5",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.setImportedEntries.unsafe_impl_2\t_private.Lean.Environment.0.Lean.setImportedEntries.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.evalConstCore",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_20",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_15",
    "unsafe\tLean.Environment\tLean.Environment.freeRegions",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod.unsafe_impl_2\t_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.EnvExtension.setStateImpl",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.readModuleData.unsafe_impl_2\t_private.Lean.Environment.0.Lean.readModuleData.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod.unsafe_impl_5\t_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod.unsafe_4",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.EnvExtension.modifyState.unsafe_11",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2375967707._hygCtx._hyg.33",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.readModuleData.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.inst._@.Lean.Environment.2952203382._hygCtx._hyg.53\t_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2952203382._hygCtx._hyg.53",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.EnvExtension.modifyState.unsafe_4",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.finalizeImport.unsafe_11",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.enableRealizationsForConst.unsafe_impl_2\t_private.Lean.Environment.0.Lean.Environment.enableRealizationsForConst.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.readModuleDataParts.unsafe_impl_2\t_private.Lean.Environment.0.Lean.readModuleDataParts.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.enableRealizationsForConst.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.readModuleDataParts.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod.unsafe_7",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.inst._@.Lean.Environment.1385329916._hygCtx._hyg.23\t_private.Lean.Environment.0.Lean.instImpl._@.Lean.Environment.1385329916._hygCtx._hyg.23",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.EnvExtension.getStateImpl",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.setImportedEntries.unsafe_4",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_impl_21\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_20",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.saveModuleDataParts.unsafe_impl_2\t_private.Lean.Environment.0.Lean.saveModuleDataParts.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.setMainModule.unsafe_impl_2\t_private.Lean.Environment.0.Lean.Environment.setMainModule.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.finalizeImport.unsafe_5",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.importEnv?.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.EnvExtension.modifyState.unsafe_impl_12\t_private.Lean.Environment.0.Lean.EnvExtension.modifyState.unsafe_11",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.registerEnvExtension.unsafe_impl_2\t_private.Lean.Environment.0.Lean.registerEnvExtension.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.EnvExtension.modifyStateImpl",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.registerEnvExtension.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.EnvExtension.modifyState.unsafe_impl_2\t_private.Lean.Environment.0.Lean.EnvExtension.modifyState.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.PersistentEnvExtension.getModuleEntries.unsafe_impl_2\t_private.Lean.Environment.0.Lean.PersistentEnvExtension.getModuleEntries.unsafe_1",
    "unsafe\tLean.Environment\tLean.Environment.evalConst",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_10",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.PersistentEnvExtension.getModuleEntries.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.EnvExtension.modifyState.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.EnvExtension.modifyState.unsafe_impl_5\t_private.Lean.Environment.0.Lean.EnvExtension.modifyState.unsafe_4",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_impl_16\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_15",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.EnvExtension.getStateUnsafe",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.readIRPartsOfMod.unsafe_impl_2\t_private.Lean.Environment.0.Lean.readIRPartsOfMod.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.finalizeImport.unsafe_8",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.importEnv?.unsafe_impl_2\t_private.Lean.Environment.0.Lean.Environment.importEnv?.unsafe_1",
    "implemented_by\tLean.Environment\tLean.EnvExtension.getState\t_private.Lean.Environment.0.Lean.EnvExtension.getStateUnsafe",
    "unsafe\tLean.Environment\tLean.registerPersistentEnvExtensionUnsafe",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.setMainModule.unsafe_1",
    "unsafe\tLean.Environment\tLean.withImportModules",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_impl_11\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_10",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.setImportedEntries.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.setImportedEntries.unsafe_impl_5\t_private.Lean.Environment.0.Lean.setImportedEntries.unsafe_4",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.finalizeImport.unsafe_impl_9\t_private.Lean.Environment.0.Lean.finalizeImport.unsafe_8",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.readIRPartsOfMod.unsafe_4",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.readIRPartsOfMod.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.readIRPartsOfMod.unsafe_impl_5\t_private.Lean.Environment.0.Lean.readIRPartsOfMod.unsafe_4",
    "unsafe\tLean.Environment\tLean.Environment.evalConstCheck",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod.unsafe_4",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.PersistentEnvExtension.getModuleIREntries.unsafe_1",
    "implemented_by\tLean.Environment\tLean.registerPersistentEnvExtension\tLean.registerPersistentEnvExtensionUnsafe",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.instImpl._@.Lean.Environment.1385329916._hygCtx._hyg.23",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.PersistentEnvExtension.getModuleIREntries.unsafe_impl_2\t_private.Lean.Environment.0.Lean.PersistentEnvExtension.getModuleIREntries.unsafe_1",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.saveModuleData.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.replayConsts.replayKernel.unsafe_impl_2\t_private.Lean.Environment.0.Lean.Environment.replayConsts.replayKernel.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.saveModuleData.unsafe_impl_2\t_private.Lean.Environment.0.Lean.saveModuleData.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.inst._@.Lean.Environment.2375967707._hygCtx._hyg.33\t_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2375967707._hygCtx._hyg.33",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_impl_4\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_3",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.instImpl._@.Lean.Environment.2952203382._hygCtx._hyg.53",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.realizeValue.unsafe_3",
    "unsafe\tLean.Environment\t_private.Lean.Environment.0.Lean.Environment.replayConsts.replayKernel.unsafe_1",
    "implemented_by\tLean.Environment\t_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod.unsafe_impl_8\t_private.Lean.Environment.0.Lean.readModuleDataPartsOfMod.unsafe_7",
    "unsafe\tLean.Message\tLean.instImpl._@.Lean.Message.4238524789._hygCtx._hyg.139",
    "implemented_by\tLean.Message\tLean.inst._@.Lean.Message.4238524789._hygCtx._hyg.139\tLean.instImpl._@.Lean.Message.4238524789._hygCtx._hyg.139",
    "unsafe\tLean.MonadEnv\tLean.evalConst",
    "unsafe\tLean.MonadEnv\tLean.evalConstCheck",
    "unsafe\tLean.Elab.InfoTree.Basic\tLean.Elab.instImpl._@.Lean.Elab.InfoTree.Basic.357578575._hygCtx._hyg.7",
    "implemented_by\tLean.Elab.InfoTree.Basic\tLean.Elab.inst._@.Lean.Elab.InfoTree.Basic.357578575._hygCtx._hyg.7\tLean.Elab.instImpl._@.Lean.Elab.InfoTree.Basic.357578575._hygCtx._hyg.7",
    "implemented_by\tLean.Language.Basic\tLean.Language.inst._@.Lean.Language.Basic.3470488393._hygCtx._hyg.30\tLean.Language.instImpl._@.Lean.Language.Basic.3470488393._hygCtx._hyg.30",
    "unsafe\tLean.Language.Basic\tLean.Language.instImpl._@.Lean.Language.Basic.3470488393._hygCtx._hyg.30",
    "implemented_by\tLean.Language.Basic\tLean.Language.inst._@.Lean.Language.Basic.3093936625._hygCtx._hyg.8\tLean.Language.instImpl._@.Lean.Language.Basic.3093936625._hygCtx._hyg.8",
    "unsafe\tLean.Language.Basic\tLean.Language.instImpl._@.Lean.Language.Basic.3093936625._hygCtx._hyg.8",
    "unsafe\tLean.Attributes\tLean.mkAttributeImplOfConstantUnsafe",
    "implemented_by\tLean.Attributes\tLean.mkAttributeImplOfConstant\tLean.mkAttributeImplOfConstantUnsafe",
    "unsafe\tLean.ScopedEnvExtension\tLean.registerScopedEnvExtensionUnsafe",
    "implemented_by\tLean.ScopedEnvExtension\tLean.registerScopedEnvExtension\tLean.registerScopedEnvExtensionUnsafe",
    "unsafe\tLean.Meta.Basic\tLean.Meta.instImpl._@.Lean.Meta.Basic.383016249._hygCtx._hyg.24",
    "implemented_by\tLean.Meta.Basic\tLean.Meta.inst._@.Lean.Meta.Basic.383016249._hygCtx._hyg.24\tLean.Meta.instImpl._@.Lean.Meta.Basic.383016249._hygCtx._hyg.24",
    "implemented_by\tLean.Meta.Basic\t_private.Lean.Meta.Basic.0.Lean.Meta.inst._@.Lean.Meta.Basic.373817412._hygCtx._hyg.13\t_private.Lean.Meta.Basic.0.Lean.Meta.instImpl._@.Lean.Meta.Basic.373817412._hygCtx._hyg.13",
    "unsafe\tLean.Meta.Basic\t_private.Lean.Meta.Basic.0.Lean.Meta.instImpl._@.Lean.Meta.Basic.373817412._hygCtx._hyg.13",
    "implemented_by\tLean.Meta.Basic\t_private.Lean.Meta.Basic.0.Lean.Meta.inst._@.Lean.Meta.Basic.819381015._hygCtx._hyg.12\t_private.Lean.Meta.Basic.0.Lean.Meta.instImpl._@.Lean.Meta.Basic.819381015._hygCtx._hyg.12",
    "unsafe\tLean.Meta.Basic\t_private.Lean.Meta.Basic.0.Lean.Meta.instImpl._@.Lean.Meta.Basic.819381015._hygCtx._hyg.12",
    "unsafe\tLean.Util.ForEachExprWhere\t_private.Lean.Util.ForEachExprWhere.0.Lean.ForEachExprWhere.visit.go",
    "implemented_by\tLean.Util.ForEachExprWhere\tLean.Expr.forEachWhere\tLean.ForEachExprWhere.visit",
    "unsafe\tLean.Util.ForEachExprWhere\t_private.Lean.Util.ForEachExprWhere.0.Lean.ForEachExprWhere.visited._proof_1",
    "unsafe\tLean.Util.ForEachExprWhere\tLean.ForEachExprWhere.visit",
    "unsafe\tLean.Util.ForEachExprWhere\t_private.Lean.Util.ForEachExprWhere.0.Lean.ForEachExprWhere.initCache._proof_1",
    "unsafe\tLean.Util.ForEachExprWhere\tLean.ForEachExprWhere.visited",
    "unsafe\tLean.Util.ForEachExprWhere\tLean.ForEachExprWhere.initCache",
    "unsafe\tLean.Meta.FunInfo\t_private.Lean.Meta.FunInfo.0.Lean.Meta.instImpl._@.Lean.Meta.FunInfo.117766202._hygCtx._hyg.65",
    "implemented_by\tLean.Meta.FunInfo\t_private.Lean.Meta.FunInfo.0.Lean.Meta.inst._@.Lean.Meta.FunInfo.117766202._hygCtx._hyg.65\t_private.Lean.Meta.FunInfo.0.Lean.Meta.instImpl._@.Lean.Meta.FunInfo.117766202._hygCtx._hyg.65",
    "implemented_by\tLean.Meta.WHNF\tLean.Meta.reduceBoolNative\tLean.Meta.reduceBoolNativeUnsafe",
    "unsafe\tLean.Meta.WHNF\tLean.Meta.reduceBoolNativeUnsafe",
    "unsafe\tLean.Meta.WHNF\tLean.Meta.reduceNatNativeUnsafe",
    "implemented_by\tLean.Meta.WHNF\tLean.Meta.reduceNatNative\tLean.Meta.reduceNatNativeUnsafe",
    "implemented_by\tLean.DocString.Markdown\tLean.Doc.blockRendererFor\t_private.Lean.DocString.Markdown.0.Lean.Doc.blockRendererForUnsafe",
    "unsafe\tLean.DocString.Markdown\t_private.Lean.DocString.Markdown.0.Lean.Doc.inlineRendererForUnsafe",
    "implemented_by\tLean.DocString.Markdown\tLean.Doc.inlineRendererFor\t_private.Lean.DocString.Markdown.0.Lean.Doc.inlineRendererForUnsafe",
    "unsafe\tLean.DocString.Markdown\t_private.Lean.DocString.Markdown.0.Lean.Doc.blockRendererForUnsafe",
    "unsafe\tLean.Compiler.InitAttr\t_private.Lean.Compiler.InitAttr.0.Lean.runModInitCore",
    "unsafe\tLean.Compiler.InitAttr\t_private.Lean.Compiler.InitAttr.0.Lean.runInitAttrs",
    "unsafe\tLean.Compiler.InitAttr\tLean.registerInitAttrUnsafe",
    "implemented_by\tLean.Compiler.InitAttr\t_private.Lean.Compiler.InitAttr.0.Lean.registerInitAttrInner\tLean.registerInitAttrUnsafe",
    "unsafe\tLean.Compiler.InitAttr\tLean.runInit",
    "unsafe\tLean.Compiler.InitAttr\t_private.Lean.Compiler.InitAttr.0.Lean.runInitAttrForMod",
    "unsafe\tLean.Compiler.InitAttr\tLean.runInitAttrsForModules",
    "unsafe\tLean.Compiler.InitAttr\t_private.Lean.Compiler.InitAttr.0.Lean.runModInit",
    "unsafe\tLean.Parser.Extension\tLean.Parser.mkParserOfConstantUnsafe",
    "unsafe\tLean.Parser.Extension\tLean.Parser.evalParserConstUnsafe",
    "implemented_by\tLean.Parser.Extension\tLean.Parser.evalParserConst\tLean.Parser.evalParserConstUnsafe",
    "implemented_by\tLean.Parser.Extension\tLean.Parser.mkParserOfConstantAux\tLean.Parser.mkParserOfConstantUnsafe",
    "unsafe\tLean.ParserCompiler.Attribute\tLean.ParserCompiler.CombinatorAttribute.runDeclFor",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateParamCoreImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Alt.updateAlt!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateAltImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateFun!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Alt.updateCode\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateAltCodeImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqAlt",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateUnboxImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunDeclCoreImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateSsetImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateUset!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateUsetImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateIncImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateCont!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateContImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.FunDecl.beq\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqFunDecl",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateCases!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateCasesImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateIsSharedImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updateUnbox!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateUnboxImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Arg.updateFVarImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updateFap!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateFapImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateDelImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateReturnImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateAlts!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateAltsImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateBoxImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateLetDeclCoreImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateAltCodeImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateAltImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.beq\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateContImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateSetTag!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateSetTagImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updateBox!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateBoxImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateDecImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updateReset!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateResetImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetDecl.updateCore\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateLetDeclCoreImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updateProj!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateProjImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateOsetImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateAltsImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateUnreach!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateUnreachImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateFapImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateUsetImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Arg.updateFVar!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Arg.updateFVarImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateArgsImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updateArgs!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateArgsImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updateConst!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateConstImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateSset!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateSsetImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.FunDecl.updateCore\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunDeclCoreImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateJmp!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateJmpImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateReuseImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateConstImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateLetImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateReturn!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateReturnImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateUnreachImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqFunDecl",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateLet!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateLetImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updateFVar!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateFVarImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updateIsShared!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateIsSharedImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateResetImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateInc!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateIncImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateOset!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateOsetImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateSetTagImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateDel!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateDelImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updateReuse!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateReuseImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.LetValue.updatePap!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updatePapImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateProjImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Code.updateDec!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateDecImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateCasesImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Arg.updateTypeImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateFVarImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updatePapImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqCases",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Arg.updateType!\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Arg.updateTypeImp",
    "implemented_by\tLean.Compiler.LCNF.Basic\tLean.Compiler.LCNF.Param.updateCore\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateParamCoreImp",
    "unsafe\tLean.Compiler.LCNF.Basic\t_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateJmpImp",
    "unsafe\tLean.Compiler.IR.CompilerM\t_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries.unsafe_7",
    "unsafe\tLean.Compiler.IR.CompilerM\t_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries.unsafe_4",
    "implemented_by\tLean.Compiler.IR.CompilerM\t_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries.unsafe_impl_2\t_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries.unsafe_1",
    "unsafe\tLean.Compiler.IR.CompilerM\t_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries.unsafe_1",
    "implemented_by\tLean.Compiler.IR.CompilerM\t_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries.unsafe_impl_5\t_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries.unsafe_4",
    "implemented_by\tLean.Compiler.IR.CompilerM\t_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries.unsafe_impl_8\t_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries.unsafe_7",
    "unsafe\tLean.KeyedDeclsAttribute\tLean.KeyedDeclsAttribute.init",
    "unsafe\tLean.PrettyPrinter.Basic\tLean.PrettyPrinter.runForNodeKind",
    "unsafe\tLean.PrettyPrinter.Formatter\t_private.Lean.PrettyPrinter.Formatter.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Formatter.2023902769._hygCtx._hyg.2",
    "unsafe\tLean.PrettyPrinter.Formatter\tLean.PrettyPrinter.Formatter.formatterForKindUnsafe",
    "unsafe\tLean.PrettyPrinter.Formatter\t_private.Lean.PrettyPrinter.Formatter.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Formatter.4150507199._hygCtx._hyg.2",
    "implemented_by\tLean.PrettyPrinter.Formatter\tLean.PrettyPrinter.Formatter.formatterForKind\tLean.PrettyPrinter.Formatter.formatterForKindUnsafe",
    "unsafe\tLean.PrettyPrinter.Parenthesizer\t_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Parenthesizer.3994661577._hygCtx._hyg.2",
    "unsafe\tLean.PrettyPrinter.Parenthesizer\t_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Parenthesizer.50797107._hygCtx._hyg.2",
    "implemented_by\tLean.PrettyPrinter.Parenthesizer\tLean.PrettyPrinter.Parenthesizer.parenthesizerForKind\tLean.PrettyPrinter.Parenthesizer.parenthesizerForKindUnsafe",
    "unsafe\tLean.PrettyPrinter.Parenthesizer\t_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Parenthesizer.3524817857._hygCtx._hyg.2",
    "unsafe\tLean.PrettyPrinter.Parenthesizer\tLean.PrettyPrinter.Parenthesizer.parenthesizerForKindUnsafe",
    "implemented_by\tLean.Elab.Util\tLean.Elab.evalSyntaxConstant\t_private.Lean.Elab.Util.0.Lean.Elab.evalSyntaxConstantUnsafe",
    "implemented_by\tLean.Elab.Util\tLean.Elab.mkMacroAttribute\tLean.Elab.mkMacroAttributeUnsafe",
    "unsafe\tLean.Elab.Util\t_private.Lean.Elab.Util.0.Lean.Elab.evalSyntaxConstantUnsafe",
    "unsafe\tLean.Elab.Util\tLean.Elab.mkMacroAttributeUnsafe",
    "unsafe\tLean.Elab.Util\tLean.Elab.mkElabAttribute",
    "unsafe\tLean.Util.ReplaceLevel\tLean.Expr.ReplaceLevelImpl.initCache",
    "unsafe\tLean.Util.ReplaceLevel\t_private.Lean.Util.ReplaceLevel.0.Lean.Expr.ReplaceLevelImpl.replaceUnsafeM.visit",
    "unsafe\tLean.Util.ReplaceLevel\tLean.Expr.ReplaceLevelImpl.cache",
    "unsafe\tLean.Util.ReplaceLevel\t_private.Lean.Util.ReplaceLevel.0.Lean.Expr.ReplaceLevelImpl.cache._proof_2",
    "unsafe\tLean.Util.ReplaceLevel\t_private.Lean.Util.ReplaceLevel.0.Lean.Expr.ReplaceLevelImpl.cache._proof_1",
    "unsafe\tLean.Util.ReplaceLevel\tLean.Expr.ReplaceLevelImpl.replaceUnsafe",
    "unsafe\tLean.Util.ReplaceLevel\t_private.Lean.Util.ReplaceLevel.0.Lean.Expr.ReplaceLevelImpl.initCache._proof_1",
    "implemented_by\tLean.Util.ReplaceLevel\tLean.Expr.replaceLevel\tLean.Expr.ReplaceLevelImpl.replaceUnsafe",
    "unsafe\tLean.Util.ReplaceLevel\tLean.Expr.ReplaceLevelImpl.replaceUnsafeM",
    "unsafe\tLean.PrettyPrinter.Delaborator.Basic\t_private.Lean.PrettyPrinter.Delaborator.Basic.0.Lean.PrettyPrinter.Delaborator.initFn._@.Lean.PrettyPrinter.Delaborator.Basic.688057830._hygCtx._hyg.2",
    "unsafe\tLean.PrettyPrinter.Delaborator.Basic\t_private.Lean.PrettyPrinter.Delaborator.Basic.0.Lean.PrettyPrinter.Delaborator.initFn._@.Lean.PrettyPrinter.Delaborator.Basic.1489834770._hygCtx._hyg.2",
    "implemented_by\tLean.PrettyPrinter.Delaborator.Builtins\t_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.evalSyntaxConstant\t_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.evalSyntaxConstantUnsafe",
    "unsafe\tLean.PrettyPrinter.Delaborator.Builtins\t_private.Lean.PrettyPrinter.Delaborator.Builtins.0.Lean.PrettyPrinter.Delaborator.evalSyntaxConstantUnsafe",
    "unsafe\tLean.ParserCompiler\tLean.ParserCompiler.registerParserCompiler",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.main",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.visited._default",
    "implemented_by\tLean.Util.NumObjs\t_private.Lean.Util.NumObjs.0.Lean.Expr.numObjs.unsafe_impl_2\t_private.Lean.Util.NumObjs.0.Lean.Expr.numObjs.unsafe_1",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.mk.noConfusion",
    "unsafe\tLean.Util.NumObjs\t_private.Lean.Util.NumObjs.0.Lean.Expr.numObjs.unsafe_1",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.casesOn",
    "unsafe\tLean.Util.NumObjs\t_private.Lean.Util.NumObjs.0.Lean.Expr.NumObjs.main.match_1",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.mk._flat_ctor",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.visit",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.ctorIdx",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.noConfusionType",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.mk",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.counter",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.visited",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.rec",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.noConfusion",
    "unsafe\tLean.Util.NumObjs\t_private.Lean.Util.NumObjs.0.Lean.Expr.NumObjs.visit.match_1",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.State.recOn",
    "unsafe\tLean.Util.NumObjs\tLean.Expr.NumObjs.M",
    "unsafe\tLean.PrettyPrinter\tLean.PrettyPrinter.registerParserCompilers",
    "unsafe\tLean.Meta.TryThis\tLean.Meta.Tactic.TryThis.instImpl._@.Lean.Meta.TryThis.3141183573._hygCtx._hyg.12",
    "implemented_by\tLean.Meta.TryThis\tLean.Meta.Tactic.TryThis.inst._@.Lean.Meta.TryThis.3141183573._hygCtx._hyg.12\tLean.Meta.Tactic.TryThis.instImpl._@.Lean.Meta.TryThis.3141183573._hygCtx._hyg.12",
    "implemented_by\tLean.Elab.InfoTree.InlayHints\tLean.Elab.inst._@.Lean.Elab.InfoTree.InlayHints.1870855000._hygCtx._hyg.20\tLean.Elab.instImpl._@.Lean.Elab.InfoTree.InlayHints.1870855000._hygCtx._hyg.20",
    "unsafe\tLean.Elab.InfoTree.InlayHints\tLean.Elab.instImpl._@.Lean.Elab.InfoTree.InlayHints.1870855000._hygCtx._hyg.20",
    "unsafe\tLean.Elab.Term.TermElabM\tLean.Elab.Term.instImpl._@.Lean.Elab.Term.TermElabM.4118479936._hygCtx._hyg.9",
    "implemented_by\tLean.Elab.Term.TermElabM\tLean.Elab.Term.inst._@.Lean.Elab.Term.TermElabM.2377040249._hygCtx._hyg.9\tLean.Elab.Term.instImpl._@.Lean.Elab.Term.TermElabM.2377040249._hygCtx._hyg.9",
    "unsafe\tLean.Elab.Term.TermElabM\tLean.Elab.Term.mkTermElabAttributeUnsafe",
    "unsafe\tLean.Elab.Term.TermElabM\tLean.Elab.Term.FixedTermElabRef.toFixedTermElabImpl",
    "unsafe\tLean.Elab.Term.TermElabM\tLean.Elab.Term.FixedTermElab.toFixedTermElabRefImpl",
    "implemented_by\tLean.Elab.Term.TermElabM\tLean.Elab.Term.mkTermElabAttribute\tLean.Elab.Term.mkTermElabAttributeUnsafe",
    "implemented_by\tLean.Elab.Term.TermElabM\tLean.Elab.Term.inst._@.Lean.Elab.Term.TermElabM.4118479936._hygCtx._hyg.9\tLean.Elab.Term.instImpl._@.Lean.Elab.Term.TermElabM.4118479936._hygCtx._hyg.9",
    "implemented_by\tLean.Elab.Term.TermElabM\tLean.Elab.Term.FixedTermElab.toFixedTermElabRef\tLean.Elab.Term.FixedTermElab.toFixedTermElabRefImpl",
    "unsafe\tLean.Elab.Term.TermElabM\tLean.Elab.Term.instImpl._@.Lean.Elab.Term.TermElabM.2377040249._hygCtx._hyg.9",
    "implemented_by\tLean.Elab.Term.TermElabM\tLean.Elab.Term.FixedTermElabRef.toFixedTermElab\tLean.Elab.Term.FixedTermElabRef.toFixedTermElabImpl",
    "implemented_by\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.inst._@.Lean.Elab.DocString.2947527990._hygCtx._hyg.8\t_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.2947527990._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.codeBlockExpandersFor\t_private.Lean.Elab.DocString.0.Lean.Doc.codeBlockExpandersForUnsafe",
    "unsafe\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.directiveExpandersForUnsafe",
    "unsafe\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.roleExpandersForUnsafe",
    "unsafe\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.commandExpandersForUnsafe",
    "unsafe\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.316072650._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.inst._@.Lean.Elab.DocString.3059754301._hygCtx._hyg.10\t_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.3059754301._hygCtx._hyg.10",
    "implemented_by\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.codeSuggestions\t_private.Lean.Elab.DocString.0.Lean.Doc.codeSuggestionsUnsafe",
    "implemented_by\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.directiveExpandersFor\t_private.Lean.Elab.DocString.0.Lean.Doc.directiveExpandersForUnsafe",
    "implemented_by\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.codeBlockSuggestions\t_private.Lean.Elab.DocString.0.Lean.Doc.codeBlockSuggestionsUnsafe",
    "unsafe\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.3059754301._hygCtx._hyg.10",
    "unsafe\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.2947527990._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.commandExpandersFor\t_private.Lean.Elab.DocString.0.Lean.Doc.commandExpandersForUnsafe",
    "unsafe\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.codeSuggestionsUnsafe",
    "implemented_by\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.roleExpandersFor\t_private.Lean.Elab.DocString.0.Lean.Doc.roleExpandersForUnsafe",
    "unsafe\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.codeBlockExpandersForUnsafe",
    "implemented_by\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.inst._@.Lean.Elab.DocString.316072650._hygCtx._hyg.8\t_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.316072650._hygCtx._hyg.8",
    "unsafe\tLean.Elab.DocString\t_private.Lean.Elab.DocString.0.Lean.Doc.codeBlockSuggestionsUnsafe",
    "unsafe\tLean.Elab.Tactic.Basic\t_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Basic.1336121563._hygCtx._hyg.2",
    "unsafe\tLean.Meta.Tactic.Simp.Types\tLean.Meta.Simp.Methods.toMethodsRefImpl",
    "implemented_by\tLean.Meta.Tactic.Simp.Types\t_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.recordTheoremWithBadKeys.unsafe_impl_2\t_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.recordTheoremWithBadKeys.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Simp.Types\tLean.Meta.Simp.Methods.toMethodsRef\tLean.Meta.Simp.Methods.toMethodsRefImpl",
    "unsafe\tLean.Meta.Tactic.Simp.Types\tLean.Meta.Simp.MethodsRef.toMethodsImpl",
    "implemented_by\tLean.Meta.Tactic.Simp.Types\tLean.Meta.Simp.MethodsRef.toMethods\tLean.Meta.Simp.MethodsRef.toMethodsImpl",
    "unsafe\tLean.Meta.Tactic.Simp.Types\t_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.recordTheoremWithBadKeys.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Simp.Simproc\tLean.Meta.Simp.getSimprocFromDecl\tLean.Meta.Simp.getSimprocFromDeclImpl",
    "unsafe\tLean.Meta.Tactic.Simp.Simproc\tLean.Meta.Simp.getSimprocFromDeclImpl",
    "implemented_by\tLean.Meta.Tactic.Simp.Rewrite\t_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.rewrite?.diagnoseWhenNoIndex.unsafe_impl_2\t_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.rewrite?.diagnoseWhenNoIndex.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Simp.Rewrite\t_private.Lean.Meta.Tactic.Simp.Rewrite.0.Lean.Meta.Simp.rewrite?.diagnoseWhenNoIndex.unsafe_1",
    "unsafe\tLean.Elab.Quotation.Precheck\t_private.Lean.Elab.Quotation.Precheck.0.Lean.Elab.Term.Quotation.initFn._@.Lean.Elab.Quotation.Precheck.4121763900._hygCtx._hyg.2",
    "unsafe\tLean.Elab.Command\t_private.Lean.Elab.Command.0.Lean.Elab.Command.initFn._@.Lean.Elab.Command.3618451543._hygCtx._hyg.2",
    "unsafe\tLean.Elab.Command\t_private.Lean.Elab.Command.0.Lean.Elab.Command.StatefulLinter.preStateImpl",
    "unsafe\tLean.Elab.Command\t_private.Lean.Elab.Command.0.Lean.Elab.Command.StatefulLinter.prevStateImpl",
    "implemented_by\tLean.Elab.Command\tLean.Elab.Command.StatefulLinter.prevState\t_private.Lean.Elab.Command.0.Lean.Elab.Command.StatefulLinter.prevStateImpl",
    "implemented_by\tLean.Elab.Command\tLean.Elab.Command.registerStatefulLinter\tLean.Elab.Command.registerStatefulLinterImpl",
    "unsafe\tLean.Elab.Command\tLean.Elab.Command.registerStatefulLinterImpl",
    "implemented_by\tLean.Elab.Command\tLean.Elab.Command.StatefulLinter.preState\t_private.Lean.Elab.Command.0.Lean.Elab.Command.StatefulLinter.preStateImpl",
    "implemented_by\tLean.Elab.Command\tLean.Elab.Command.inst._@.Lean.Elab.Command.1415735107._hygCtx._hyg.22\tLean.Elab.Command.instImpl._@.Lean.Elab.Command.1415735107._hygCtx._hyg.22",
    "unsafe\tLean.Elab.Command\tLean.Elab.Command.instImpl._@.Lean.Elab.Command.1415735107._hygCtx._hyg.22",
    "unsafe\tLean.Widget.Basic\tLean.Widget.instImpl._@.Lean.Widget.Basic.2318528980._hygCtx._hyg.3",
    "unsafe\tLean.Widget.Basic\tLean.Widget.instImpl._@.Lean.Widget.Basic.2038268869._hygCtx._hyg.3",
    "implemented_by\tLean.Widget.Basic\tLean.Widget.inst._@.Lean.Widget.Basic.4075166457._hygCtx._hyg.3\tLean.Widget.instImpl._@.Lean.Widget.Basic.4075166457._hygCtx._hyg.3",
    "implemented_by\tLean.Widget.Basic\tLean.Widget.inst._@.Lean.Widget.Basic.173954553._hygCtx._hyg.3\tLean.Widget.instImpl._@.Lean.Widget.Basic.173954553._hygCtx._hyg.3",
    "implemented_by\tLean.Widget.Basic\tLean.Widget.inst._@.Lean.Widget.Basic.2038268869._hygCtx._hyg.3\tLean.Widget.instImpl._@.Lean.Widget.Basic.2038268869._hygCtx._hyg.3",
    "unsafe\tLean.Widget.Basic\tLean.Widget.instImpl._@.Lean.Widget.Basic.4075166457._hygCtx._hyg.3",
    "unsafe\tLean.Widget.Basic\tLean.Widget.instImpl._@.Lean.Widget.Basic.173954553._hygCtx._hyg.3",
    "implemented_by\tLean.Widget.Basic\tLean.Widget.inst._@.Lean.Widget.Basic.2318528980._hygCtx._hyg.3\tLean.Widget.instImpl._@.Lean.Widget.Basic.2318528980._hygCtx._hyg.3",
    "implemented_by\tLean.Linter.UnusedVariables\tLean.Linter.mkIgnoreFn\tLean.Linter.mkIgnoreFnImpl",
    "unsafe\tLean.Linter.UnusedVariables\tLean.Linter.mkIgnoreFnImpl",
    "implemented_by\tLean.Linter.UnusedVariables\tLean.Linter.UnusedVariables.insertObj\tLean.Linter.UnusedVariables.insertObjImpl",
    "unsafe\tLean.Linter.UnusedVariables\tLean.Linter.UnusedVariables.insertObjImpl",
    "unsafe\tLean.Widget.InteractiveDiagnostic\tLean.Widget.instTypeNameInteractiveMessage.unsafe_1",
    "implemented_by\tLean.Widget.InteractiveDiagnostic\tLean.Widget.inst._@.Lean.Widget.InteractiveDiagnostic.72002168._hygCtx._hyg.14\tLean.Widget.instImpl._@.Lean.Widget.InteractiveDiagnostic.72002168._hygCtx._hyg.14",
    "implemented_by\tLean.Widget.InteractiveDiagnostic\tLean.Widget.instTypeNameInteractiveMessage.unsafe_impl_2\tLean.Widget.instTypeNameInteractiveMessage.unsafe_1",
    "unsafe\tLean.Widget.InteractiveDiagnostic\tLean.Widget.instImpl._@.Lean.Widget.InteractiveDiagnostic.72002168._hygCtx._hyg.14",
    "unsafe\tLean.Server.CodeActions.Basic\t_private.Lean.Server.CodeActions.Basic.0.Lean.Server.evalCodeActionProviderUnsafe",
    "implemented_by\tLean.Server.CodeActions.Basic\t_private.Lean.Server.CodeActions.Basic.0.Lean.Server.evalCodeActionProvider\t_private.Lean.Server.CodeActions.Basic.0.Lean.Server.evalCodeActionProviderUnsafe",
    "unsafe\tLean.Server.CodeActions.Attr\t_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.mkHoleCodeAction.unsafe_1",
    "implemented_by\tLean.Server.CodeActions.Attr\t_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.mkHoleCodeAction.unsafe_impl_2\t_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.mkHoleCodeAction.unsafe_1",
    "unsafe\tLean.Server.CodeActions.Attr\t_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.mkCommandCodeAction.unsafe_1",
    "implemented_by\tLean.Server.CodeActions.Attr\t_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.mkCommandCodeAction.unsafe_impl_2\t_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.mkCommandCodeAction.unsafe_1",
    "unsafe\tLean.Meta.Eval\tLean.Meta.evalExpr'",
    "unsafe\tLean.Meta.Eval\tLean.Meta.evalExprCore",
    "unsafe\tLean.Meta.Eval\tLean.Meta.evalExpr",
    "unsafe\tLean.Elab.Eval\tLean.Elab.Term.evalTerm",
    "unsafe\tLean.Elab.BuiltinTerm\t_private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.evalFilePathUnsafe",
    "implemented_by\tLean.Elab.BuiltinTerm\t_private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.evalFilePath\t_private.Lean.Elab.BuiltinTerm.0.Lean.Elab.Term.evalFilePathUnsafe",
    "unsafe\tLean.Elab.BuiltinNotation\t_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabRunElab.unsafe_6",
    "unsafe\tLean.Elab.BuiltinNotation\t_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabRunElab.unsafe_3",
    "implemented_by\tLean.Elab.BuiltinNotation\t_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabRunElab.unsafe_impl_4\t_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabRunElab.unsafe_3",
    "implemented_by\tLean.Elab.BuiltinNotation\t_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabRunElab.unsafe_impl_7\t_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.elabRunElab.unsafe_6",
    "implemented_by\tLean.Server.Rpc.RequestHandling\t_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.evalRpcProcedure\t_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.evalRpcProcedureUnsafe",
    "unsafe\tLean.Server.Rpc.RequestHandling\t_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.evalRpcProcedureUnsafe",
    "implemented_by\tLean.Widget.UserWidget\tLean.Widget.evalUserWidgetDefinition\t_private.Lean.Widget.UserWidget.0.Lean.Widget.evalUserWidgetDefinitionUnsafe",
    "unsafe\tLean.Widget.UserWidget\t_private.Lean.Widget.UserWidget.0.Lean.Widget.evalModuleUnsafe",
    "unsafe\tLean.Widget.UserWidget\t_private.Lean.Widget.UserWidget.0.Lean.Widget.evalUserWidgetDefinitionUnsafe",
    "unsafe\tLean.Widget.UserWidget\t_private.Lean.Widget.UserWidget.0.Lean.Widget.evalWidgetInstanceUnsafe",
    "implemented_by\tLean.Widget.UserWidget\tLean.Widget.evalWidgetInstance\t_private.Lean.Widget.UserWidget.0.Lean.Widget.evalWidgetInstanceUnsafe",
    "implemented_by\tLean.Widget.UserWidget\tLean.Widget.evalModule\t_private.Lean.Widget.UserWidget.0.Lean.Widget.evalModuleUnsafe",
    "unsafe\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.Unsafe.exprsEqualUpToIdsCore\u2081",
    "unsafe\tAesop.Util.EqualUpToIds\t_private.Aesop.Util.EqualUpToIds.0.Aesop.EqualUpToIds.Unsafe.exprsEqualUpToIdsCore\u2083.compareMVarValues",
    "unsafe\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.Unsafe.levelsEqualUpToIdsCore'",
    "unsafe\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.Unsafe.levelsEqualUpToIdsCore",
    "unsafe\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.Unsafe.localContextsEqualUpToIdsCore",
    "unsafe\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.Unsafe.exprsEqualUpToIdsCore\u2082",
    "implemented_by\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.exprsEqualUpToIdsCore\tAesop.EqualUpToIds.Unsafe.exprsEqualUpToIdsCore\u2081",
    "unsafe\tAesop.Util.EqualUpToIds\t_private.Aesop.Util.EqualUpToIds.0.Aesop.EqualUpToIds.Unsafe.exprsEqualUpToIdsCore\u2083.normalizeMVar",
    "unsafe\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.Unsafe.localDeclsEqualUpToIdsCore",
    "unsafe\tAesop.Util.EqualUpToIds\t_private.Aesop.Util.EqualUpToIds.0.Aesop.EqualUpToIds.Unsafe.exprsEqualUpToIdsCore\u2082.printExpr",
    "unsafe\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.Unsafe.unassignedMVarsEqualUpToIdsCore",
    "unsafe\tAesop.Util.EqualUpToIds\t_private.Aesop.Util.EqualUpToIds.0.Aesop.EqualUpToIds.Unsafe.localContextsEqualUpToIdsCore.go",
    "implemented_by\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.levelsEqualUpToIdsCore\tAesop.EqualUpToIds.Unsafe.levelsEqualUpToIdsCore",
    "unsafe\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.Unsafe.exprsEqualUpToIdsCore\u2083",
    "implemented_by\tAesop.Util.EqualUpToIds\tAesop.EqualUpToIds.unassignedMVarsEqualUpToIdsCore\tAesop.EqualUpToIds.Unsafe.unassignedMVarsEqualUpToIdsCore",
    "unsafe\tAesop.Util.UnionFind\t_private.Aesop.Util.UnionFind.0.Aesop.UnionFind.mergeUnsafe._proof_1",
    "unsafe\tAesop.Util.UnionFind\t_private.Aesop.Util.UnionFind.0.Aesop.UnionFind.mergeUnsafe._proof_2",
    "implemented_by\tAesop.Util.UnionFind\tAesop.UnionFind.merge\t_private.Aesop.Util.UnionFind.0.Aesop.UnionFind.mergeUnsafe",
    "implemented_by\tAesop.Util.UnionFind\t_private.Aesop.Util.UnionFind.0.Aesop.UnionFind.findRep\t_private.Aesop.Util.UnionFind.0.Aesop.UnionFind.findRepUnsafe",
    "unsafe\tAesop.Util.UnionFind\t_private.Aesop.Util.UnionFind.0.Aesop.UnionFind.mergeUnsafe",
    "unsafe\tAesop.Util.UnionFind\t_private.Aesop.Util.UnionFind.0.Aesop.UnionFind.findRepUnsafe",
    "unsafe\tBatteries.Tactic.Lint.Basic\t_private.Batteries.Tactic.Lint.Basic.0.Batteries.Tactic.Lint.getLinter.unsafe_1",
    "implemented_by\tBatteries.Tactic.Lint.Basic\t_private.Batteries.Tactic.Lint.Basic.0.Batteries.Tactic.Lint.getLinter.unsafe_impl_2\t_private.Batteries.Tactic.Lint.Basic.0.Batteries.Tactic.Lint.getLinter.unsafe_1",
    "implemented_by\tBatteries.Data.Array.Basic\tArray.scanlM\t_private.Batteries.Data.Array.Basic.0.Array.scanlMFast",
    "unsafe\tBatteries.Data.Array.Basic\t_private.Batteries.Data.Array.Basic.0.Array.scanrMUnsafe",
    "unsafe\tBatteries.Data.Array.Basic\t_private.Batteries.Data.Array.Basic.0.Array.unsafe_sizeFitsUSize",
    "implemented_by\tBatteries.Data.Array.Basic\tArray.scanrM\t_private.Batteries.Data.Array.Basic.0.Array.scanrMUnsafe",
    "unsafe\tLean.Elab.ConfigEval.DeriveEvalExpr\tLean.Elab.ConfigEval.evalMetaEval",
    "implemented_by\tLean.Elab.Tactic.Simp\tLean.Elab.Tactic.inst._@.Lean.Elab.Tactic.Simp.2597418670._hygCtx._hyg.9\tLean.Elab.Tactic.instImpl._@.Lean.Elab.Tactic.Simp.2597418670._hygCtx._hyg.9",
    "unsafe\tLean.Elab.Tactic.Simp\tLean.Elab.Tactic.instImpl._@.Lean.Elab.Tactic.Simp.2597418670._hygCtx._hyg.9",
    "unsafe\tLean.Meta.Tactic.FunIndCollect\t_private.Lean.Meta.Tactic.FunIndCollect.0.Lean.Meta.FunInd.Collector.main.match_1",
    "unsafe\tLean.Meta.Tactic.FunIndCollect\t_private.Lean.Meta.Tactic.FunIndCollect.0.Lean.Meta.FunInd.Collector.main.go",
    "unsafe\tLean.Meta.Tactic.FunIndCollect\tLean.Meta.FunInd.Collector.Cache",
    "unsafe\tLean.Meta.Tactic.FunIndCollect\t_private.Lean.Meta.Tactic.FunIndCollect.0.Lean.Meta.FunInd.collect.unsafe_1",
    "unsafe\tLean.Meta.Tactic.FunIndCollect\tLean.Meta.FunInd.Collector.visit",
    "implemented_by\tLean.Meta.Tactic.FunIndCollect\t_private.Lean.Meta.Tactic.FunIndCollect.0.Lean.Meta.FunInd.collect.unsafe_impl_2\t_private.Lean.Meta.Tactic.FunIndCollect.0.Lean.Meta.FunInd.collect.unsafe_1",
    "unsafe\tLean.Meta.Tactic.FunIndCollect\tLean.Meta.FunInd.Collector.main",
    "unsafe\tLean.Meta.Tactic.SplitIf\t_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.findSplit?.find?.unsafe_1",
    "unsafe\tLean.Meta.Tactic.SplitIf\tLean.Meta.FindSplitImpl.visit",
    "unsafe\tLean.Meta.Tactic.SplitIf\t_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.FindSplitImpl.visit.visitApp?",
    "implemented_by\tLean.Meta.Tactic.SplitIf\t_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.findSplit?.find?.unsafe_impl_2\t_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.findSplit?.find?.unsafe_1",
    "unsafe\tLean.Meta.Tactic.SplitIf\tLean.Meta.FindSplitImpl.FindM",
    "unsafe\tLean.Meta.Tactic.SplitIf\tLean.Meta.FindSplitImpl.checkVisited",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below_2",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_5.go",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.mk",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec_4",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn.eq",
    "unsafe\tAesop.Tree.Data\t_private.Aesop.Tree.Data.0.Aesop.treeImpl.match_3",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.ctorIdx",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_1",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.mk",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_5",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.mk.noConfusion",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec_8",
    "unsafe\tAesop.Tree.Data\tAesop.treeImpl",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below_6",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below_1",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_9",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_6.eq",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.noConfusionType",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_8",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.ctorIdx",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_3.go",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.noConfusion",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below_4",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_5.eq",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_1.eq",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_4",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.recOn",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.rec",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.casesOn",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_3.eq",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.noConfusion",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below_10",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec_3",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_2.eq",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_6.go",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_2",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.noConfusion",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_3",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.brecOn",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.below",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.recOn",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below_9",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn.go",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec_9",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec_2",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec_5",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_10.eq",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.brecOn.eq",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_9.eq",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below_8",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_4.go",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_8.go",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.recOn",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.brecOn.eq",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec_10",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_4.eq",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec_6",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_7.eq",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.brecOn.go",
    "unsafe\tAesop.Tree.Data\t_private.Aesop.Tree.Data.0.Aesop.treeImpl.match_5",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.mk.noConfusion",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_10.go",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_7",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.noConfusionType",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below_7",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.casesOn",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.below",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_7.go",
    "implemented_by\tAesop.Tree.Data\tAesop.tree\tAesop.treeImpl",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_10",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.brecOn",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec_1",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.brecOn.go",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below_5",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.mk",
    "unsafe\tAesop.Tree.Data\t_private.Aesop.Tree.Data.0.Aesop.treeImpl.match_1",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.ctorIdx",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_8.eq",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.casesOn",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_6",
    "unsafe\tAesop.Tree.Data\tAesop.MVarClusterUnsafe.rec",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_2.go",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.noConfusionType",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.below_3",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_9.go",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.rec_7",
    "unsafe\tAesop.Tree.Data\tAesop.RappUnsafe.mk.noConfusion",
    "unsafe\tAesop.Tree.Data\tAesop.GoalUnsafe.brecOn_1.go",
    "implemented_by\tAesop.RuleTac.Tactic\tAesop.RuleTac.tacticM\tAesop.RuleTac.tacticMImpl",
    "unsafe\tAesop.RuleTac.Tactic\tAesop.RuleTac.ruleTacImpl",
    "unsafe\tAesop.RuleTac.Tactic\tAesop.RuleTac.singleRuleTacImpl",
    "unsafe\tAesop.RuleTac.Tactic\tAesop.RuleTac.tacticMImpl",
    "implemented_by\tAesop.RuleTac.Tactic\tAesop.RuleTac.tacGen\tAesop.RuleTac.tacGenImpl",
    "implemented_by\tAesop.RuleTac.Tactic\tAesop.RuleTac.ruleTac\tAesop.RuleTac.ruleTacImpl",
    "implemented_by\tAesop.RuleTac.Tactic\tAesop.RuleTac.singleRuleTac\tAesop.RuleTac.singleRuleTacImpl",
    "unsafe\tAesop.RuleTac.Tactic\tAesop.RuleTac.tacGenImpl",
    "unsafe\tAesop.Tree.AddRapp\tAesop.addRappUnsafe",
    "implemented_by\tAesop.Tree.AddRapp\tAesop.addRapp\tAesop.addRappUnsafe",
    "unsafe\tAesop.Tree.AddRapp\tAesop.copyGoals",
    "unsafe\tAesop.Frontend.Tactic\t_private.Aesop.Frontend.Tactic.0.Aesop.Frontend.elabSimpConfigCtx.unsafe_1",
    "unsafe\tAesop.Frontend.Tactic\t_private.Aesop.Frontend.Tactic.0.Aesop.Frontend.elabOptions.unsafe_1",
    "implemented_by\tAesop.Frontend.Tactic\t_private.Aesop.Frontend.Tactic.0.Aesop.Frontend.elabSimpConfig.unsafe_impl_2\t_private.Aesop.Frontend.Tactic.0.Aesop.Frontend.elabSimpConfig.unsafe_1",
    "implemented_by\tAesop.Frontend.Tactic\t_private.Aesop.Frontend.Tactic.0.Aesop.Frontend.elabOptions.unsafe_impl_2\t_private.Aesop.Frontend.Tactic.0.Aesop.Frontend.elabOptions.unsafe_1",
    "unsafe\tAesop.Frontend.Tactic\t_private.Aesop.Frontend.Tactic.0.Aesop.Frontend.elabSimpConfig.unsafe_1",
    "implemented_by\tAesop.Frontend.Tactic\t_private.Aesop.Frontend.Tactic.0.Aesop.Frontend.elabSimpConfigCtx.unsafe_impl_2\t_private.Aesop.Frontend.Tactic.0.Aesop.Frontend.elabSimpConfigCtx.unsafe_1",
    "unsafe\tAesop.Frontend.Tactic\tAesop.Frontend.elabConfigUnsafe",
    "implemented_by\tAesop.Frontend.Command\t_private.Aesop.Frontend.Command.0.Aesop.Frontend.Parser.evalStatsReport?.unsafe_impl_2\t_private.Aesop.Frontend.Command.0.Aesop.Frontend.Parser.evalStatsReport?.unsafe_1",
    "unsafe\tAesop.Frontend.Command\t_private.Aesop.Frontend.Command.0.Aesop.Frontend.Parser.evalStatsReport?.unsafe_1",
    "unsafe\tLean.LibrarySuggestions.Basic\tLean.LibrarySuggestions.getSelectorImpl",
    "implemented_by\tLean.LibrarySuggestions.Basic\tLean.Expr.foldRelevantConstants\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.foldUnsafe",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.visited",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.visitedConsts",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.recOn",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.FoldM",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.fold",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State",
    "implemented_by\tLean.LibrarySuggestions.Basic\tLean.LibrarySuggestions.getSelector\tLean.LibrarySuggestions.getSelectorImpl",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.rec",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.foldUnsafe",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.mk",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.mk.noConfusion",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.noConfusionType",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.ctorIdx",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.casesOn",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.fold.visit",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.noConfusion",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.visited._default",
    "unsafe\tLean.LibrarySuggestions.Basic\t_private.Lean.LibrarySuggestions.Basic.0.Lean.Expr.FoldRelevantConstantsImpl.State.mk._flat_ctor",
    "unsafe\tLean.LibrarySuggestions.SymbolFrequency\t_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.symbolFrequencyExt.unsafe_3",
    "implemented_by\tLean.LibrarySuggestions.SymbolFrequency\t_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.symbolFrequencyExt.unsafe_impl_4\t_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.symbolFrequencyExt.unsafe_3",
    "unsafe\tLean.LibrarySuggestions.SymbolFrequency\t_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.Environment.unsafeRunMetaM",
    "unsafe\tLean.LibrarySuggestions.SineQuaNon\t_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.sineQuaNonExt.unsafe_3",
    "implemented_by\tLean.LibrarySuggestions.SineQuaNon\t_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.sineQuaNonExt.unsafe_impl_4\t_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.sineQuaNonExt.unsafe_3",
    "unsafe\tMathlib.Tactic.TacticAnalysis\t_private.Mathlib.Tactic.TacticAnalysis.0.Mathlib.TacticAnalysis.Entry.import.unsafe_1",
    "implemented_by\tMathlib.Tactic.TacticAnalysis\t_private.Mathlib.Tactic.TacticAnalysis.0.Mathlib.TacticAnalysis.Entry.import.unsafe_impl_5\t_private.Mathlib.Tactic.TacticAnalysis.0.Mathlib.TacticAnalysis.Entry.import.unsafe_4",
    "unsafe\tMathlib.Tactic.TacticAnalysis\t_private.Mathlib.Tactic.TacticAnalysis.0.Mathlib.TacticAnalysis.Entry.import.unsafe_4",
    "implemented_by\tMathlib.Tactic.TacticAnalysis\t_private.Mathlib.Tactic.TacticAnalysis.0.Mathlib.TacticAnalysis.Entry.import.unsafe_impl_2\t_private.Mathlib.Tactic.TacticAnalysis.0.Mathlib.TacticAnalysis.Entry.import.unsafe_1",
    "implemented_by\tLean.Elab.DefView\tLean.Elab.inst._@.Lean.Elab.DefView.2042677648._hygCtx._hyg.21\tLean.Elab.instImpl._@.Lean.Elab.DefView.2042677648._hygCtx._hyg.21",
    "unsafe\tLean.Elab.DefView\tLean.Elab.instImpl._@.Lean.Elab.DefView.2042677648._hygCtx._hyg.21",
    "unsafe\tMathlib.Tactic.Translate.Core\t_private.Mathlib.Tactic.Translate.Core.0.Mathlib.Tactic.Translate.shouldTranslateUnsafe",
    "implemented_by\tMathlib.Tactic.Translate.Core\tMathlib.Tactic.Translate.shouldTranslate\t_private.Mathlib.Tactic.Translate.Core.0.Mathlib.Tactic.Translate.shouldTranslateUnsafe",
    "unsafe\tMathlib.Tactic.Translate.Core\t_private.Mathlib.Tactic.Translate.Core.0.Mathlib.Tactic.Translate.shouldTranslateUnsafe.visit",
    "unsafe\tMathlib.Tactic.Simps.Basic\t_private.Mathlib.Tactic.Simps.Basic.0.Simps.findAutomaticProjectionsAux.unsafe_1",
    "implemented_by\tMathlib.Tactic.Simps.Basic\t_private.Mathlib.Tactic.Simps.Basic.0.Simps.findAutomaticProjectionsAux.unsafe_impl_2\t_private.Mathlib.Tactic.Simps.Basic.0.Simps.findAutomaticProjectionsAux.unsafe_1",
    "implemented_by\tLean.Elab.Do.InferControlInfo\tLean.Elab.Do.mkControlInfoElemAttribute\tLean.Elab.Do.mkControlInfoElemAttributeUnsafe",
    "unsafe\tLean.Elab.Do.InferControlInfo\tLean.Elab.Do.mkControlInfoElemAttributeUnsafe",
    "unsafe\tLean.Parser\tLean.PrettyPrinter.Formatter.interpretParserDescr",
    "unsafe\tLean.Parser\tLean.PrettyPrinter.Parenthesizer.interpretParserDescr",
    "implemented_by\tLean.Elab.Do.Basic\tLean.Elab.Do.ContInfo.toContInfoRef\tLean.Elab.Do.ContInfo.toContInfoRefImpl",
    "implemented_by\tLean.Elab.Do.Basic\tLean.Elab.Do.ContInfoRef.toContInfo\tLean.Elab.Do.ContInfoRef.toContInfoImpl",
    "unsafe\tLean.Elab.Do.Basic\tLean.Elab.Do.DoOpsRef.toDoOpsImpl",
    "implemented_by\tLean.Elab.Do.Basic\tLean.Elab.Do.DoOpsRef.toDoOps\tLean.Elab.Do.DoOpsRef.toDoOpsImpl",
    "implemented_by\tLean.Elab.Do.Basic\tLean.Elab.Do.mkDoElemElabAttribute\tLean.Elab.Do.mkDoElemElabAttributeUnsafe",
    "unsafe\tLean.Elab.Do.Basic\tLean.Elab.Do.mkDoElemElabAttributeUnsafe",
    "unsafe\tLean.Elab.Do.Basic\tLean.Elab.Do.DoOps.toDoOpsRefImpl",
    "unsafe\tLean.Elab.Do.Basic\tLean.Elab.Do.ContInfoRef.toContInfoImpl",
    "unsafe\tLean.Elab.Do.Basic\tLean.Elab.Do.ContInfo.toContInfoRefImpl",
    "implemented_by\tLean.Elab.Do.Basic\tLean.Elab.Do.DoOps.toDoOpsRef\tLean.Elab.Do.DoOps.toDoOpsRefImpl",
    "implemented_by\tLean.Elab.Tactic.BuiltinTactic\t_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.evalRunTac.unsafe_impl_2\t_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.evalRunTac.unsafe_1",
    "unsafe\tLean.Elab.Tactic.BuiltinTactic\t_private.Lean.Elab.Tactic.BuiltinTactic.0.Lean.Elab.Tactic.evalRunTac.unsafe_1",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.ctorIdx",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.visit",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.noConfusion",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.visited",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.recOn",
    "unsafe\tLean.Util.NumApps\t_private.Lean.Util.NumApps.0.Lean.Expr.numApps.unsafe_1",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.rec",
    "unsafe\tLean.Util.NumApps\t_private.Lean.Util.NumApps.0.Lean.Expr.NumApps.main.match_1",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.visited._default",
    "implemented_by\tLean.Util.NumApps\t_private.Lean.Util.NumApps.0.Lean.Expr.numApps.unsafe_impl_2\t_private.Lean.Util.NumApps.0.Lean.Expr.numApps.unsafe_1",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.counters",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.noConfusionType",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.main",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.mk._flat_ctor",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.mk",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.M",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.casesOn",
    "unsafe\tLean.Util.NumApps\tLean.Expr.NumApps.State.mk.noConfusion",
    "unsafe\tMathlib.Data.Quot\tQuot.unquot",
    "unsafe\tMathlib.Data.Quot\tQuot.unquot._proof_1",
    "implemented_by\tMathlib.Tactic.GCongr.ForwardAttr\t_private.Mathlib.Tactic.GCongr.ForwardAttr.0.Mathlib.Tactic.GCongr.mkForwardExt.unsafe_impl_2\t_private.Mathlib.Tactic.GCongr.ForwardAttr.0.Mathlib.Tactic.GCongr.mkForwardExt.unsafe_1",
    "unsafe\tMathlib.Tactic.GCongr.ForwardAttr\t_private.Mathlib.Tactic.GCongr.ForwardAttr.0.Mathlib.Tactic.GCongr.mkForwardExt.unsafe_1",
    "implemented_by\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.spec\t_private.Batteries.Data.MLList.Basic.0.MLList.specImpl",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.ctorElim",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.ctorIdx",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.squash.elim",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.brecOn_1.eq",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.unconsImpl",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.cons",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.specImpl",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.ctorElimType",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.recOn",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.brecOn.eq",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.cons.noConfusion",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.below",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.brecOn",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.brecOn_1.go",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.nil",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.thunk.elim",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.thunk.noConfusion",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.squash",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.noConfusion",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.uncons?Impl.match_1",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.cons.elim",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.thunk",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.unconsImpl.match_1",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.uncons?Impl._sparseCasesOn_1",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.noConfusionType",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.rec",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.below_1",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.rec_1",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.brecOn.go",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.nil.elim",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.squash.noConfusion",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.uncons?Impl",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.brecOn_1",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl",
    "unsafe\tBatteries.Data.MLList.Basic\t_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl.casesOn",
    "unsafe\tQq.Commands\t_private.Qq.Commands.0.Qq.\u00ab_aux_Qq_Commands___elabRules_Qq_tacticRun_tacq_=>__1\u00bb.unsafe_6",
    "unsafe\tQq.Commands\t_private.Qq.Commands.0.Qq._aux_Qq_Commands___elabRules_Qq_termBy_elabq__1.unsafe_3",
    "implemented_by\tQq.Commands\t_private.Qq.Commands.0.Qq._aux_Qq_Commands___elabRules_Qq_termBy_elabq__1.unsafe_impl_4\t_private.Qq.Commands.0.Qq._aux_Qq_Commands___elabRules_Qq_termBy_elabq__1.unsafe_3",
    "implemented_by\tQq.Commands\t_private.Qq.Commands.0.Qq.\u00ab_aux_Qq_Commands___elabRules_Qq_tacticRun_tacq_=>__1\u00bb.unsafe_impl_7\t_private.Qq.Commands.0.Qq.\u00ab_aux_Qq_Commands___elabRules_Qq_tacticRun_tacq_=>__1\u00bb.unsafe_6",
    "implemented_by\tPlausible.Sampleable\t_private.Plausible.Sampleable.0.Plausible.\u00ab_aux_Plausible_Sampleable___elabRules_Plausible_command#sample__1\u00bb.unsafe_impl_2\t_private.Plausible.Sampleable.0.Plausible.\u00ab_aux_Plausible_Sampleable___elabRules_Plausible_command#sample__1\u00bb.unsafe_1",
    "unsafe\tPlausible.Sampleable\t_private.Plausible.Sampleable.0.Plausible.\u00ab_aux_Plausible_Sampleable___elabRules_Plausible_command#sample__1\u00bb.unsafe_1",
    "unsafe\tLean.Linter.MissingDocs\tLean.Linter.MissingDocs.mkHandlerUnsafe",
    "implemented_by\tLean.Linter.MissingDocs\tLean.Linter.MissingDocs.mkHandler\tLean.Linter.MissingDocs.mkHandlerUnsafe",
    "unsafe\tPlausible.Tactic\t_private.Plausible.Tactic.0._aux_Plausible_Tactic___elabRules_plausibleSyntax_1.unsafe_1",
    "implemented_by\tPlausible.Tactic\t_private.Plausible.Tactic.0._aux_Plausible_Tactic___elabRules_plausibleSyntax_1.unsafe_impl_2\t_private.Plausible.Tactic.0._aux_Plausible_Tactic___elabRules_plausibleSyntax_1.unsafe_1",
    "implemented_by\tBatteries.CodeAction.Attr\tBatteries.CodeAction.mkTacticSeqCodeAction.unsafe_impl_2\tBatteries.CodeAction.mkTacticSeqCodeAction.unsafe_1",
    "unsafe\tBatteries.CodeAction.Attr\tBatteries.CodeAction.mkTacticSeqCodeAction.unsafe_1",
    "implemented_by\tBatteries.CodeAction.Attr\tBatteries.CodeAction.mkTacticCodeAction.unsafe_impl_2\tBatteries.CodeAction.mkTacticCodeAction.unsafe_1",
    "unsafe\tBatteries.CodeAction.Attr\tBatteries.CodeAction.mkTacticCodeAction.unsafe_1",
    "unsafe\tProofWidgets.Compat\tProofWidgets.instImpl._@.ProofWidgets.Compat.3245877353._hygCtx._hyg.14",
    "implemented_by\tProofWidgets.Compat\tProofWidgets.inst._@.ProofWidgets.Compat.3245877353._hygCtx._hyg.14\tProofWidgets.instImpl._@.ProofWidgets.Compat.3245877353._hygCtx._hyg.14",
    "implemented_by\tProofWidgets.Component.RefreshComponent\tProofWidgets.RefreshComponent.inst._@.ProofWidgets.Component.RefreshComponent.1045526817._hygCtx._hyg.3\tProofWidgets.RefreshComponent.instImpl._@.ProofWidgets.Component.RefreshComponent.1045526817._hygCtx._hyg.3",
    "unsafe\tProofWidgets.Component.RefreshComponent\tProofWidgets.RefreshComponent.instImpl._@.ProofWidgets.Component.RefreshComponent.1045526817._hygCtx._hyg.3",
    "implemented_by\tProofWidgets.Component.RefreshComponent\tProofWidgets.RefreshComponent.inst._@.ProofWidgets.Component.RefreshComponent.4067551214._hygCtx._hyg.9\tProofWidgets.RefreshComponent.instImpl._@.ProofWidgets.Component.RefreshComponent.4067551214._hygCtx._hyg.9",
    "unsafe\tProofWidgets.Component.RefreshComponent\tProofWidgets.RefreshComponent.instImpl._@.ProofWidgets.Component.RefreshComponent.4067551214._hygCtx._hyg.9",
    "unsafe\tLean.Server.FileWorker.InlayHints\tLean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.InlayHints.3310298766._hygCtx._hyg.16",
    "implemented_by\tLean.Server.FileWorker.InlayHints\tLean.Server.FileWorker.inst._@.Lean.Server.FileWorker.InlayHints.3310298766._hygCtx._hyg.16\tLean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.InlayHints.3310298766._hygCtx._hyg.16",
    "implemented_by\tLean.Server.FileWorker.SemanticHighlighting\tLean.Server.FileWorker.inst._@.Lean.Server.FileWorker.SemanticHighlighting.607881837._hygCtx._hyg.7\tLean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.SemanticHighlighting.607881837._hygCtx._hyg.7",
    "unsafe\tLean.Server.FileWorker.SemanticHighlighting\tLean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.SemanticHighlighting.607881837._hygCtx._hyg.7",
    "unsafe\tLean.Meta.Sym.ExprPtr\tLean.Meta.Sym.hashPtrExpr.unsafe_1",
    "implemented_by\tLean.Meta.Sym.ExprPtr\tLean.Meta.Sym.hashPtrExpr.unsafe_impl_2\tLean.Meta.Sym.hashPtrExpr.unsafe_1",
    "implemented_by\tLean.Meta.Sym.ExprPtr\t_private.Lean.Meta.Sym.ExprPtr.0.Lean.Meta.Sym.isSameExpr.unsafe_impl_2\t_private.Lean.Meta.Sym.ExprPtr.0.Lean.Meta.Sym.isSameExpr.unsafe_1",
    "unsafe\tLean.Meta.Sym.ExprPtr\t_private.Lean.Meta.Sym.ExprPtr.0.Lean.Meta.Sym.isSameExpr.unsafe_1",
    "implemented_by\tLean.Meta.Sym.SymM\tLean.Meta.Sym.SymExtension.modifyState\t_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.SymExtension.modifyStateImpl",
    "implemented_by\tLean.Meta.Sym.SymM\t_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.registerSymExtension.unsafe_impl_2\t_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.registerSymExtension.unsafe_1",
    "unsafe\tLean.Meta.Sym.SymM\t_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.registerSymExtension.unsafe_1",
    "implemented_by\tLean.Meta.Sym.SymM\tLean.Meta.Sym.SymExtension.getStateCore\t_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.SymExtension.getStateCoreImpl",
    "unsafe\tLean.Meta.Sym.SymM\t_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.SymExtension.modifyStateImpl",
    "unsafe\tLean.Meta.Sym.SymM\t_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.SymExtension.getStateCoreImpl",
    "unsafe\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.SolverExtension.modifyStateImpl",
    "implemented_by\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.Methods.toMethodsRef.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.Methods.toMethodsRef.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.isSameSolverTerms.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.isSameSolverTerms.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.mkENodeCore.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.mkENodeCore.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.mkENodeCore.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.SolverExtension.getStateCoreImpl",
    "implemented_by\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.setENode.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.setENode.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.setENode.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.registerSolverExtension.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.registerSolverExtension.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.MethodsRef.toMethods.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.Methods.toMethodsRef.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.isSameSolverTerms.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.Types\tLean.Meta.Grind.SolverExtension.getStateCore\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.SolverExtension.getStateCoreImpl",
    "implemented_by\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.MethodsRef.toMethods.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.MethodsRef.toMethods.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.Types\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.registerSolverExtension.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.Types\tLean.Meta.Grind.SolverExtension.modifyState\t_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.SolverExtension.modifyStateImpl",
    "unsafe\tLean.Meta.Tactic.Grind.Arith.Util\t_private.Lean.Meta.Tactic.Grind.Arith.Util.0.Lean.Meta.Grind.Arith.CollectDecVars.alreadyVisited.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.Arith.Util\t_private.Lean.Meta.Tactic.Grind.Arith.Util.0.Lean.Meta.Grind.Arith.CollectDecVars.alreadyVisited.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.Arith.Util.0.Lean.Meta.Grind.Arith.CollectDecVars.alreadyVisited.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.EMatchTheoremPtr\tLean.Meta.Grind.hashEMatchTheoremPtr.unsafe_impl_2\tLean.Meta.Grind.hashEMatchTheoremPtr.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.EMatchTheoremPtr\t_private.Lean.Meta.Tactic.Grind.EMatchTheoremPtr.0.Lean.Meta.Grind.isSameEMatchTheoremPtr.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.EMatchTheoremPtr.0.Lean.Meta.Grind.isSameEMatchTheoremPtr.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.EMatchTheoremPtr\t_private.Lean.Meta.Tactic.Grind.EMatchTheoremPtr.0.Lean.Meta.Grind.isSameEMatchTheoremPtr.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.EMatchTheoremPtr\tLean.Meta.Grind.hashEMatchTheoremPtr.unsafe_1",
    "implemented_by\tMathlib.Tactic.SuccessIfFailWithMsg\t_private.Mathlib.Tactic.SuccessIfFailWithMsg.0.Mathlib.Tactic._aux_Mathlib_Tactic_SuccessIfFailWithMsg___elabRules_Mathlib_Tactic_successIfFailWithMsg_1.unsafe_impl_2\t_private.Mathlib.Tactic.SuccessIfFailWithMsg.0.Mathlib.Tactic._aux_Mathlib_Tactic_SuccessIfFailWithMsg___elabRules_Mathlib_Tactic_successIfFailWithMsg_1.unsafe_1",
    "unsafe\tMathlib.Tactic.SuccessIfFailWithMsg\t_private.Mathlib.Tactic.SuccessIfFailWithMsg.0.Mathlib.Tactic._aux_Mathlib_Tactic_SuccessIfFailWithMsg___elabRules_Mathlib_Tactic_successIfFailWithMsg_1.unsafe_1",
    "unsafe\tMathlib.Tactic.Trace\t_private.Mathlib.Tactic.Trace.0._aux_Mathlib_Tactic_Trace___elabRules_Lean_Parser_Tactic_trace_1.unsafe_1",
    "implemented_by\tMathlib.Tactic.Trace\t_private.Mathlib.Tactic.Trace.0._aux_Mathlib_Tactic_Trace___elabRules_Lean_Parser_Tactic_trace_1.unsafe_impl_2\t_private.Mathlib.Tactic.Trace.0._aux_Mathlib_Tactic_Trace___elabRules_Lean_Parser_Tactic_trace_1.unsafe_1",
    "implemented_by\tMathlib.Util.WhatsNew\t_private.Mathlib.Util.WhatsNew.0.Mathlib.WhatsNew.diffExtension.unsafe_impl_5\t_private.Mathlib.Util.WhatsNew.0.Mathlib.WhatsNew.diffExtension.unsafe_4",
    "unsafe\tMathlib.Util.WhatsNew\t_private.Mathlib.Util.WhatsNew.0.Mathlib.WhatsNew.diffExtension.unsafe_4",
    "unsafe\tLean.Meta.Tactic.Try.Collect\tLean.Meta.Try.Collector.visit",
    "unsafe\tLean.Meta.Tactic.Try.Collect\t_private.Lean.Meta.Tactic.Try.Collect.0.Lean.Meta.Try.Collector.main.go",
    "unsafe\tLean.Meta.Tactic.Try.Collect\t_private.Lean.Meta.Tactic.Try.Collect.0.Lean.Meta.Try.Collector.main.match_1",
    "unsafe\tLean.Meta.Tactic.Try.Collect\tLean.Meta.Try.Collector.Cache",
    "unsafe\tLean.Meta.Tactic.Try.Collect\tLean.Meta.Try.Collector.main",
    "unsafe\tLean.Meta.Tactic.Try.Collect\t_private.Lean.Meta.Tactic.Try.Collect.0.Lean.Meta.Try.collect.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Try.Collect\t_private.Lean.Meta.Tactic.Try.Collect.0.Lean.Meta.Try.collect.unsafe_impl_2\t_private.Lean.Meta.Tactic.Try.Collect.0.Lean.Meta.Try.collect.unsafe_1",
    "unsafe\tLean.Meta.Sym.Simp.SimpM\tLean.Meta.Sym.Simp.Methods.toMethodsRefImpl",
    "implemented_by\tLean.Meta.Sym.Simp.SimpM\tLean.Meta.Sym.Simp.Methods.toMethodsRef\tLean.Meta.Sym.Simp.Methods.toMethodsRefImpl",
    "implemented_by\tLean.Meta.Sym.Simp.SimpM\tLean.Meta.Sym.Simp.MethodsRef.toMethods\tLean.Meta.Sym.Simp.MethodsRef.toMethodsImpl",
    "unsafe\tLean.Meta.Sym.Simp.SimpM\tLean.Meta.Sym.Simp.MethodsRef.toMethodsImpl",
    "implemented_by\tLean.Meta.Sym.DSimp.DSimpM\tLean.Meta.Sym.DSimp.MethodsRef.toMethods\tLean.Meta.Sym.DSimp.MethodsRef.toMethodsImpl",
    "implemented_by\tLean.Meta.Sym.DSimp.DSimpM\tLean.Meta.Sym.DSimp.Methods.toMethodsRef\tLean.Meta.Sym.DSimp.Methods.toMethodsRefImpl",
    "unsafe\tLean.Meta.Sym.DSimp.DSimpM\tLean.Meta.Sym.DSimp.MethodsRef.toMethodsImpl",
    "unsafe\tLean.Meta.Sym.DSimp.DSimpM\tLean.Meta.Sym.DSimp.Methods.toMethodsRefImpl",
    "unsafe\tLean.Elab.Tactic.Grind.Basic\t_private.Lean.Elab.Tactic.Grind.Basic.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.Basic.3052342337._hygCtx._hyg.2",
    "implemented_by\tLean.Elab.Tactic.Try\t_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkTryEvalSuggestStx\t_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkTryEvalSuggestStxUnsafe",
    "unsafe\tLean.Elab.Tactic.Try\t_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkTryEvalSuggestStxUnsafe",
    "implemented_by\tLean.Elab.Tactic.Try\t_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.tryTacticElabAttribute.unsafe_impl_2\t_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.tryTacticElabAttribute.unsafe_1",
    "unsafe\tLean.Elab.Tactic.Try\t_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.tryTacticElabAttribute.unsafe_1",
    "implemented_by\tMathlib.Tactic.NormNum.Core\t_private.Mathlib.Tactic.NormNum.Core.0.Mathlib.Meta.NormNum.mkNormNumExt.unsafe_impl_2\t_private.Mathlib.Tactic.NormNum.Core.0.Mathlib.Meta.NormNum.mkNormNumExt.unsafe_1",
    "unsafe\tMathlib.Tactic.NormNum.Core\t_private.Mathlib.Tactic.NormNum.Core.0.Mathlib.Meta.NormNum.mkNormNumExt.unsafe_1",
    "implemented_by\tMathlib.Tactic.Positivity.Core\t_private.Mathlib.Tactic.Positivity.Core.0.Mathlib.Meta.Positivity.mkPositivityExt.unsafe_impl_2\t_private.Mathlib.Tactic.Positivity.Core.0.Mathlib.Meta.Positivity.mkPositivityExt.unsafe_1",
    "unsafe\tMathlib.Tactic.Positivity.Core\t_private.Mathlib.Tactic.Positivity.Core.0.Mathlib.Meta.Positivity.mkPositivityExt.unsafe_1",
    "implemented_by\tMathlib.Tactic.Linarith.Frontend\t_private.Mathlib.Tactic.Linarith.Frontend.0.Mathlib.Tactic.instEvalExprLinarithConfig.unsafe_impl_2\t_private.Mathlib.Tactic.Linarith.Frontend.0.Mathlib.Tactic.instEvalExprLinarithConfig.unsafe_1",
    "unsafe\tMathlib.Tactic.Linarith.Frontend\t_private.Mathlib.Tactic.Linarith.Frontend.0.Mathlib.Tactic.instEvalExprLinarithConfig.unsafe_1",
    "implemented_by\tMathlib.Tactic.Linarith.Frontend\t_private.Mathlib.Tactic.Linarith.Frontend.0.Mathlib.Tactic.instEvalExprCertificateOracle.unsafe_impl_2\t_private.Mathlib.Tactic.Linarith.Frontend.0.Mathlib.Tactic.instEvalExprCertificateOracle.unsafe_1",
    "unsafe\tMathlib.Tactic.Linarith.Frontend\t_private.Mathlib.Tactic.Linarith.Frontend.0.Mathlib.Tactic.instEvalExprGlobalBranchingPreprocessor.unsafe_1",
    "implemented_by\tMathlib.Tactic.Linarith.Frontend\t_private.Mathlib.Tactic.Linarith.Frontend.0.Mathlib.Tactic.instEvalExprGlobalBranchingPreprocessor.unsafe_impl_2\t_private.Mathlib.Tactic.Linarith.Frontend.0.Mathlib.Tactic.instEvalExprGlobalBranchingPreprocessor.unsafe_1",
    "unsafe\tMathlib.Tactic.Linarith.Frontend\t_private.Mathlib.Tactic.Linarith.Frontend.0.Mathlib.Tactic.instEvalExprCertificateOracle.unsafe_1",
    "unsafe\tMathlib.Algebra.Order.CauSeq.Completion\tCauSeq.Completion.instReprCauchy",
    "unsafe\tMathlib.Basic.Real.Basic\tReal.instRepr",
    "unsafe\tMathlib.Basic.NNReal.Defs\tinstReprNNReal",
    "unsafe\tMathlib.Basic.ENNReal.Basic\tinstReprENNReal",
    "unsafe\tMathlib.Data.Part\tPart.unwrap",
    "unsafe\tMathlib.Data.Part\tPart.unwrap._proof_1",
    "unsafe\tLean.Meta.Canonicalizer\t_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.mkKey.unsafe_8",
    "implemented_by\tLean.Meta.Canonicalizer\t_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.canon.unsafe_impl_2\t_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.canon.unsafe_1",
    "unsafe\tLean.Meta.Canonicalizer\tLean.Meta.Canonicalizer.instHashableExprVisited",
    "unsafe\tLean.Meta.Canonicalizer\tLean.Meta.Canonicalizer.instBEqExprVisited",
    "implemented_by\tLean.Meta.Canonicalizer\t_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.mkKey.unsafe_impl_9\t_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.mkKey.unsafe_8",
    "unsafe\tLean.Meta.Canonicalizer\t_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.mkKey.unsafe_1",
    "implemented_by\tLean.Meta.Canonicalizer\t_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.mkKey.unsafe_impl_2\t_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.mkKey.unsafe_1",
    "unsafe\tMathlib.Basic.Complex.Basic\tComplex.instRepr",
    "unsafe\tMathlib.LinearAlgebra.TensorProduct.Defs\tTensorProduct.instRepr",
    "unsafe\tMathlib.Data.List.Cycle\tCycle.instRepr",
    "unsafe\tMathlib.Data.Multiset.Sort\tMultiset.instRepr",
    "unsafe\tMathlib.Data.Multiset.Sort\tMultiset.instToExprOfToLevel",
    "unsafe\tMathlib.Data.Finset.Sort\tFinset.instRepr",
    "unsafe\tLean.Util.HasConstCache\t_private.Lean.Util.HasConstCache.0.Lean.HasConstCache.containsUnsafe.cache",
    "unsafe\tLean.Util.HasConstCache\tLean.HasConstCache.containsUnsafe",
    "implemented_by\tLean.Util.HasConstCache\tLean.HasConstCache.contains\tLean.HasConstCache.containsUnsafe",
    "implemented_by\tLean.Elab.MutualDef\tLean.Elab.Term.inst._@.Lean.Elab.MutualDef.1607188609._hygCtx._hyg.7\tLean.Elab.Term.instImpl._@.Lean.Elab.MutualDef.1607188609._hygCtx._hyg.7",
    "unsafe\tLean.Elab.MutualDef\tLean.Elab.Term.instImpl._@.Lean.Elab.MutualDef.1607188609._hygCtx._hyg.7",
    "unsafe\tLean.Elab.MutualInductive\t_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.inductiveElabAttr.unsafe_1",
    "implemented_by\tLean.Elab.MutualInductive\t_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.inductiveElabAttr.unsafe_impl_2\t_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.inductiveElabAttr.unsafe_1",
    "unsafe\tMathlib.Tactic.Polynomial.Core\t_private.Mathlib.Tactic.Polynomial.Core.0.Mathlib.Tactic.Polynomial.mkPolynomialExt.unsafe_1",
    "implemented_by\tMathlib.Tactic.Polynomial.Core\t_private.Mathlib.Tactic.Polynomial.Core.0.Mathlib.Tactic.Polynomial.mkPolynomialExt.unsafe_impl_2\t_private.Mathlib.Tactic.Polynomial.Core.0.Mathlib.Tactic.Polynomial.mkPolynomialExt.unsafe_1",
    "unsafe\tMathlib.Data.Sym.Sym2\tSym2.instRepr",
    "implemented_by\tMathlib.Analysis.Real.Pi.Bounds\t_private.Mathlib.Analysis.Real.Pi.Bounds.0.Real.\u00ab_aux_Mathlib_Analysis_Real_Pi_Bounds___elabRules_Real_tacticPi_upper_bound[_,,]_1\u00bb.unsafe_impl_2\t_private.Mathlib.Analysis.Real.Pi.Bounds.0.Real.\u00ab_aux_Mathlib_Analysis_Real_Pi_Bounds___elabRules_Real_tacticPi_upper_bound[_,,]_1\u00bb.unsafe_1",
    "unsafe\tMathlib.Analysis.Real.Pi.Bounds\t_private.Mathlib.Analysis.Real.Pi.Bounds.0.Real.\u00ab_aux_Mathlib_Analysis_Real_Pi_Bounds___elabRules_Real_tacticPi_upper_bound[_,,]_1\u00bb.unsafe_1",
    "implemented_by\tMathlib.Analysis.Real.Pi.Bounds\t_private.Mathlib.Analysis.Real.Pi.Bounds.0.Real.\u00ab_aux_Mathlib_Analysis_Real_Pi_Bounds___elabRules_Real_tacticPi_lower_bound[_,,]_1\u00bb.unsafe_impl_2\t_private.Mathlib.Analysis.Real.Pi.Bounds.0.Real.\u00ab_aux_Mathlib_Analysis_Real_Pi_Bounds___elabRules_Real_tacticPi_lower_bound[_,,]_1\u00bb.unsafe_1",
    "unsafe\tMathlib.Analysis.Real.Pi.Bounds\t_private.Mathlib.Analysis.Real.Pi.Bounds.0.Real.\u00ab_aux_Mathlib_Analysis_Real_Pi_Bounds___elabRules_Real_tacticPi_lower_bound[_,,]_1\u00bb.unsafe_1",
    "partial\tOAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec\tOAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape.Tree._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.Wave\tOAI.NumberTheory.Transcendence.Wave.H._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.Wave\tOAI.NumberTheory.Transcendence.Wave.J._unsafe_rec",
    "partial\tOAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofBox\tOAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box._unsafe_rec",
    "partial\tOAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Install\tOAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.install._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize\t_private.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize.0.OAI.NumberTheory.Transcendence.Tensor.WireGeometry.height._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic\tOAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.height._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Tensor.Diagonal.Disk\tOAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting\t_private.OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting.0.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slots._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.Batcher\tOAI.NumberTheory.Transcendence.Batcher.merge._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.Batcher\tOAI.NumberTheory.Transcendence.Batcher.strides._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.Batcher\tOAI.NumberTheory.Transcendence.Batcher.runStrides._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.Batcher\tOAI.NumberTheory.Transcendence.Batcher.sort._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.Batcher\tOAI.NumberTheory.Transcendence.Batcher.runPhases._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.Batcher\tOAI.NumberTheory.Transcendence.Batcher.phases._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound\t_private.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound.0.OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.deriveCore._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound\t_private.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound.0.OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.derive._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound\t_private.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound.0.OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.num?._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.mixedNormal._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.listMode._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.weight._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.reverse._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.leftRest._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.edges._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.noCols._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.skipCol._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.normal._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.pairAt._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.matchingFintype._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.residual._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.rightRest._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Kernel\tOAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.poleOrder._unsafe_rec",
    "implemented_by\tLean.Compiler.LCNF.CompilerM\tLean.Compiler.LCNF.FunDecl.update\t_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateFunDeclImp",
    "implemented_by\tLean.Compiler.LCNF.CompilerM\tLean.Compiler.LCNF.Param.update\t_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateParamImp",
    "unsafe\tLean.Compiler.LCNF.CompilerM\t_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateLetDeclImp",
    "unsafe\tLean.Compiler.LCNF.CompilerM\t_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateParamBorrowImp",
    "unsafe\tLean.Compiler.LCNF.CompilerM\t_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateFunDeclImp",
    "implemented_by\tLean.Compiler.LCNF.CompilerM\tLean.Compiler.LCNF.LetDecl.update\t_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateLetDeclImp",
    "implemented_by\tLean.Compiler.LCNF.CompilerM\tLean.Compiler.LCNF.Param.updateBorrow\t_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateParamBorrowImp",
    "unsafe\tLean.Compiler.LCNF.CompilerM\t_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateParamImp",
    "implemented_by\tLean.Compiler.LCNF.PassManager\t_private.Lean.Compiler.LCNF.PassManager.0.Lean.Compiler.LCNF.PassInstaller.getPassInstaller\t_private.Lean.Compiler.LCNF.PassManager.0.Lean.Compiler.LCNF.PassInstaller.getPassInstallerUnsafe",
    "unsafe\tLean.Compiler.LCNF.PassManager\t_private.Lean.Compiler.LCNF.PassManager.0.Lean.Compiler.LCNF.PassInstaller.getPassInstallerUnsafe",
    "implemented_by\tLean.Compiler.LCNF.Simp.ConstantFold\t_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.getFolderCore\t_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.getFolderCoreUnsafe",
    "unsafe\tLean.Compiler.LCNF.Simp.ConstantFold\t_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.getFolderCoreUnsafe",
    "implemented_by\tStd.Http.Data.Body.Stream\tStd.Http.Body.inst._@.Std.Http.Data.Body.Stream.2871211244._hygCtx._hyg.19\tStd.Http.Body.instImpl._@.Std.Http.Data.Body.Stream.2871211244._hygCtx._hyg.19",
    "unsafe\tStd.Http.Data.Body.Stream\tStd.Http.Body.instImpl._@.Std.Http.Data.Body.Stream.2871211244._hygCtx._hyg.19",
    "implemented_by\tStd.Http.Server.Connection\tStd.Http.Server.inst._@.Std.Http.Server.Connection.3058719504._hygCtx._hyg.8\tStd.Http.Server.instImpl._@.Std.Http.Server.Connection.3058719504._hygCtx._hyg.8",
    "unsafe\tStd.Http.Server.Connection\tStd.Http.Server.instImpl._@.Std.Http.Server.Connection.3058719504._hygCtx._hyg.8",
    "unsafe\tLean.Elab.Frontend\t_private.Lean.Elab.Frontend.0.Lean.Elab.readModuleArtifactRegions",
    "unsafe\tLean.Elab.Frontend\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_12",
    "unsafe\tLean.Elab.Frontend\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_1",
    "implemented_by\tLean.Elab.Frontend\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_impl_5\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_4",
    "unsafe\tLean.Elab.Frontend\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_4",
    "unsafe\tLean.Elab.Frontend\t_private.Lean.Elab.Frontend.0.Lean.Elab.loadIncrSnapshot",
    "implemented_by\tLean.Elab.Frontend\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_impl_8\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_7",
    "implemented_by\tLean.Elab.Frontend\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_impl_13\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_12",
    "implemented_by\tLean.Elab.Frontend\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_impl_2\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_1",
    "unsafe\tLean.Elab.Frontend\t_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_7",
    "implemented_by\tLean.Meta.Tactic.Cbv.CbvSimproc\tLean.Meta.Tactic.Cbv.getCbvSimprocFromDecl\tLean.Meta.Tactic.Cbv.getCbvSimprocFromDeclImpl",
    "unsafe\tLean.Meta.Tactic.Cbv.CbvSimproc\tLean.Meta.Tactic.Cbv.getCbvSimprocFromDeclImpl",
    "unsafe\tLean.Elab.Tactic.Guard\t_private.Lean.Elab.Tactic.Guard.0.Lean.Elab.Tactic.GuardExpr.evalGuardCmd.unsafe_1",
    "implemented_by\tLean.Elab.Tactic.Guard\t_private.Lean.Elab.Tactic.Guard.0.Lean.Elab.Tactic.GuardExpr.evalGuardCmd.unsafe_impl_2\t_private.Lean.Elab.Tactic.Guard.0.Lean.Elab.Tactic.GuardExpr.evalGuardCmd.unsafe_1",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.arithShiftRight._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.shiftRight._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.hashCode\tStd.Tactic.BVDecide.BVExpr.hashCode._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.shiftLeft\tStd.Tactic.BVDecide.BVExpr.shiftLeft._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.replicate._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.arithShiftRight\tStd.Tactic.BVDecide.BVExpr.arithShiftRight._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.shiftRight\tStd.Tactic.BVDecide.BVExpr.shiftRight._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.bin._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.replicate\tStd.Tactic.BVDecide.BVExpr.replicate._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.shiftLeft._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.un\tStd.Tactic.BVDecide.BVExpr.un._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.extract\tStd.Tactic.BVDecide.BVExpr.extract._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.var._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.casesOn\tStd.Tactic.BVDecide.BVExpr.casesOn._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.append._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.bin\tStd.Tactic.BVDecide.BVExpr.bin._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.un._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.extract._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.append\tStd.Tactic.BVDecide.BVExpr.append._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.const\tStd.Tactic.BVDecide.BVExpr.const._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.const._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.casesOn._override",
    "implemented_by\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.var\tStd.Tactic.BVDecide.BVExpr.var._override",
    "unsafe\tStd.Tactic.BVDecide.Bitblast.BVExpr.Basic\tStd.Tactic.BVDecide.BVExpr.hashCode._override",
    "implemented_by\tLean.Meta.Native\t_private.Lean.Meta.Native.0.Lean.Meta.nativeEqTrue.unsafe_impl_2\t_private.Lean.Meta.Native.0.Lean.Meta.nativeEqTrue.unsafe_1",
    "unsafe\tLean.Meta.Native\t_private.Lean.Meta.Native.0.Lean.Meta.nativeEqTrue.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.Arith.Cutsat.Proof\t_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.caching.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.caching.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.Arith.Cutsat.Proof\t_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.caching.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.Arith.Linear.Proof\t_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.caching.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.caching.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.Arith.Linear.Proof\t_private.Lean.Meta.Tactic.Grind.Arith.Linear.Proof.0.Lean.Meta.Grind.Arith.Linear.caching.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.Arith.CommRing.Proof\t_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.caching.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.Arith.CommRing.Proof\t_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.caching.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Proof.0.Lean.Meta.Grind.Arith.CommRing.caching.unsafe_1",
    "implemented_by\tLean.Meta.Tactic.Grind.AC.Proof\t_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.caching.unsafe_impl_2\t_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.caching.unsafe_1",
    "unsafe\tLean.Meta.Tactic.Grind.AC.Proof\t_private.Lean.Meta.Tactic.Grind.AC.Proof.0.Lean.Meta.Grind.AC.caching.unsafe_1",
    "unsafe\tLean.Elab.Tactic.Grind.SimprocDSL\t_private.Lean.Elab.Tactic.Grind.SimprocDSL.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.SimprocDSL.2342394239._hygCtx._hyg.2",
    "unsafe\tLean.Elab.Tactic.Grind.SimprocDSL\t_private.Lean.Elab.Tactic.Grind.SimprocDSL.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.SimprocDSL.3970955078._hygCtx._hyg.2",
    "unsafe\tLean.Elab.Tactic.Grind.DSimprocDSL\t_private.Lean.Elab.Tactic.Grind.DSimprocDSL.0.Lean.Elab.Tactic.Grind.initFn._@.Lean.Elab.Tactic.Grind.DSimprocDSL.94594544._hygCtx._hyg.2",
    "unsafe\tLean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr\tLean.Elab.Tactic.Do.Internal.VCGen.getFrameProcFromDeclImpl",
    "implemented_by\tLean.Elab.Tactic.Do.Internal.VCGen.FrameProcAttr\tLean.Elab.Tactic.Do.Internal.VCGen.getFrameProcFromDecl\tLean.Elab.Tactic.Do.Internal.VCGen.getFrameProcFromDeclImpl",
    "implemented_by\tLean.Elab.BuiltinEvalCommand\tLean.Elab.Command.elabEvalCore\tLean.Elab.Command.elabEvalCoreUnsafe",
    "unsafe\tLean.Elab.BuiltinEvalCommand\tLean.Elab.Command.elabEvalCoreUnsafe",
    "implemented_by\tLean.Elab.GuardMsgs\tLean.Elab.Tactic.GuardMsgs.inst._@.Lean.Elab.GuardMsgs.1707083452._hygCtx._hyg.8\tLean.Elab.Tactic.GuardMsgs.instImpl._@.Lean.Elab.GuardMsgs.1707083452._hygCtx._hyg.8",
    "unsafe\tLean.Elab.GuardMsgs\tLean.Elab.Tactic.GuardMsgs.instImpl._@.Lean.Elab.GuardMsgs.1707083452._hygCtx._hyg.8",
    "unsafe\tLean.Elab.ErrorExplanation\t_private.Lean.Elab.ErrorExplanation.0.Lean.Elab.ErrorExplanation.elabRegisterErrorExplanation.unsafe_1",
    "implemented_by\tLean.Elab.ErrorExplanation\t_private.Lean.Elab.ErrorExplanation.0.Lean.Elab.ErrorExplanation.elabRegisterErrorExplanation.unsafe_impl_2\t_private.Lean.Elab.ErrorExplanation.0.Lean.Elab.ErrorExplanation.elabRegisterErrorExplanation.unsafe_1",
    "unsafe\tLean.Elab.DocString.Builtin.Postponed\tLean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.Postponed.1858815893._hygCtx._hyg.8",
    "unsafe\tLean.Elab.DocString.Builtin.Postponed\t_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.getHandlerUnsafe",
    "implemented_by\tLean.Elab.DocString.Builtin.Postponed\t_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.getHandler\t_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.getHandlerUnsafe",
    "implemented_by\tLean.Elab.DocString.Builtin.Postponed\tLean.Doc.inst._@.Lean.Elab.DocString.Builtin.Postponed.1706582166._hygCtx._hyg.8\tLean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.Postponed.1706582166._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString.Builtin.Postponed\tLean.Doc.inst._@.Lean.Elab.DocString.Builtin.Postponed.1858815893._hygCtx._hyg.8\tLean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.Postponed.1858815893._hygCtx._hyg.8",
    "unsafe\tLean.Elab.DocString.Builtin.Postponed\tLean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.Postponed.1706582166._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString.Builtin.Keywords\t_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.parserDescrNameHasAtoms\t_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.parserDescrNameHasAtomsUnsafe",
    "unsafe\tLean.Elab.DocString.Builtin.Keywords\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.Keywords.1640796728._hygCtx._hyg.10",
    "implemented_by\tLean.Elab.DocString.Builtin.Keywords\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.Keywords.1640796728._hygCtx._hyg.10\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.Keywords.1640796728._hygCtx._hyg.10",
    "unsafe\tLean.Elab.DocString.Builtin.Keywords\t_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.parserDescrNameHasAtomsUnsafe",
    "implemented_by\tLean.Elab.DocString.Builtin.Keywords\t_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.namedParserHasAtomPrefix\t_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.namedParserHasAtomPrefixUnsafe",
    "unsafe\tLean.Elab.DocString.Builtin.Keywords\t_private.Lean.Elab.DocString.Builtin.Keywords.0.Lean.Doc.namedParserHasAtomPrefixUnsafe",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.1741536020._hygCtx._hyg.10\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.1741536020._hygCtx._hyg.10",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.264819094._hygCtx._hyg.15",
    "implemented_by\tLean.Elab.DocString.Builtin\t_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.inst._@.Lean.Elab.DocString.Builtin.805460910._hygCtx._hyg.7\t_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.805460910._hygCtx._hyg.7",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3165776479._hygCtx._hyg.10",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.3817989530._hygCtx._hyg.14\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3817989530._hygCtx._hyg.14",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3430689252._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.1563348410._hygCtx._hyg.8\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.1563348410._hygCtx._hyg.8",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.933202971._hygCtx._hyg.15",
    "unsafe\tLean.Elab.DocString.Builtin\t_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.Builtin.805460910._hygCtx._hyg.7",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3817989530._hygCtx._hyg.14",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.984454940._hygCtx._hyg.8\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.984454940._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.3372342900._hygCtx._hyg.8\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3372342900._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.3992687814._hygCtx._hyg.8\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3992687814._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.933202971._hygCtx._hyg.15\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.933202971._hygCtx._hyg.15",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.1563348410._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.2108039916._hygCtx._hyg.8\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.2108039916._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.3430689252._hygCtx._hyg.8\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3430689252._hygCtx._hyg.8",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.975656928._hygCtx._hyg.8",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3070054517._hygCtx._hyg.15",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.984454940._hygCtx._hyg.8",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3372342900._hygCtx._hyg.8",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.2108039916._hygCtx._hyg.8",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.1741536020._hygCtx._hyg.10",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.264819094._hygCtx._hyg.15\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.264819094._hygCtx._hyg.15",
    "unsafe\tLean.Elab.DocString.Builtin\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3992687814._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.3070054517._hygCtx._hyg.15\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3070054517._hygCtx._hyg.15",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.975656928._hygCtx._hyg.8\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.975656928._hygCtx._hyg.8",
    "implemented_by\tLean.Elab.DocString.Builtin\tLean.Doc.Data.inst._@.Lean.Elab.DocString.Builtin.3165776479._hygCtx._hyg.10\tLean.Doc.Data.instImpl._@.Lean.Elab.DocString.Builtin.3165776479._hygCtx._hyg.10",
    "unsafe\tLean.Elab.Idbg\t_private.Lean.Elab.Idbg.0.Lean.Idbg.idbgCompileAndEval.unsafe_1",
    "implemented_by\tLean.Elab.Idbg\t_private.Lean.Elab.Idbg.0.Lean.Idbg.idbgCompileAndEval.unsafe_impl_2\t_private.Lean.Elab.Idbg.0.Lean.Idbg.idbgCompileAndEval.unsafe_1",
    "unsafe\tLean.Meta.ExprDefEq\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.typeOccursCheckImp",
    "unsafe\tLean.Meta.ExprDefEq\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.CheckAssignmentQuick.checkImpl.visit",
    "unsafe\tLean.Meta.ExprDefEq\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.typeOccursCheckImp.occursCheck",
    "unsafe\tLean.Meta.ExprDefEq\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.typeOccursCheckImp.visitMVar",
    "unsafe\tLean.Meta.ExprDefEq\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.CheckAssignmentQuick.check.unsafe_1",
    "implemented_by\tLean.Meta.ExprDefEq\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.CheckAssignmentQuick.check.unsafe_impl_2\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.CheckAssignmentQuick.check.unsafe_1",
    "unsafe\tLean.Meta.ExprDefEq\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.typeOccursCheckImp.alreadyVisited",
    "unsafe\tLean.Meta.ExprDefEq\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.typeOccursCheckImp.visit",
    "unsafe\tLean.Meta.ExprDefEq\tLean.Meta.CheckAssignmentQuick.checkImpl",
    "implemented_by\tLean.Meta.ExprDefEq\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.typeOccursCheck.unsafe_impl_2\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.typeOccursCheck.unsafe_1",
    "unsafe\tLean.Meta.ExprDefEq\t_private.Lean.Meta.ExprDefEq.0.Lean.Meta.typeOccursCheck.unsafe_1",
    "unsafe\tLean.Util.TestExtern\tLean.elabTestExtern",
    "unsafe\tLean.Server.FileWorker\tLean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.3439114125._hygCtx._hyg.9",
    "implemented_by\tLean.Server.FileWorker\tLean.Server.FileWorker.inst._@.Lean.Server.FileWorker.3439114125._hygCtx._hyg.9\tLean.Server.FileWorker.instImpl._@.Lean.Server.FileWorker.3439114125._hygCtx._hyg.9",
    "implemented_by\tLean.Linter.CodeQuality.Frontend\t_private.Lean.Linter.CodeQuality.Frontend.0.Lean.Linter.CodeQuality.getPackageCheck.unsafe_impl_2\t_private.Lean.Linter.CodeQuality.Frontend.0.Lean.Linter.CodeQuality.getPackageCheck.unsafe_1",
    "unsafe\tLean.Linter.CodeQuality.Frontend\t_private.Lean.Linter.CodeQuality.Frontend.0.Lean.Linter.CodeQuality.getPackageCheck.unsafe_1",
    "unsafe\tLean.Linter.EnvLinter.Basic\t_private.Lean.Linter.EnvLinter.Basic.0.Lean.Linter.EnvLinter.getEnvLinter.unsafe_1",
    "implemented_by\tLean.Linter.EnvLinter.Basic\t_private.Lean.Linter.EnvLinter.Basic.0.Lean.Linter.EnvLinter.getEnvLinter.unsafe_impl_2\t_private.Lean.Linter.EnvLinter.Basic.0.Lean.Linter.EnvLinter.getEnvLinter.unsafe_1",
    "unsafe\tLean.PostprocessTraces.Basic\t_private.Lean.PostprocessTraces.Basic.0.Lean.Elab.PostprocessTraces.evalPostprocessor.unsafe_1",
    "implemented_by\tLean.PostprocessTraces.Basic\t_private.Lean.PostprocessTraces.Basic.0.Lean.Elab.PostprocessTraces.evalPostprocessor.unsafe_impl_2\t_private.Lean.PostprocessTraces.Basic.0.Lean.Elab.PostprocessTraces.evalPostprocessor.unsafe_1",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.0.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.rawDiv._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.0.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.content._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex.Table.first?._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.0.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.rawScale._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.0.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.Table.pivot.go._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex.combine._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.0.OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.Table.eval.loop._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex.Table.repairCore._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex.coeff._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex\tOAI.NumberTheory.Transcendence.Arith.Scl.Simplex.Table.reduce._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Pack\tOAI.NumberTheory.Transcendence.Arith.Scl.Farkas.Table.term._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Pack\tOAI.NumberTheory.Transcendence.Arith.Scl.instReprSide.repr._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Pack\tOAI.NumberTheory.Transcendence.Arith.Scl.Side.real._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Pack\tOAI.NumberTheory.Transcendence.Arith.Scl.instBEqSide.beq._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Pack\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Pack.0.OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Reps._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Pack\tOAI.NumberTheory.Transcendence.Arith.Scl.Side.fma._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Pack\tOAI.NumberTheory.Transcendence.Arith.Scl.instHashableSide.hash._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Pack\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Pack.0.OAI.NumberTheory.Transcendence.Arith.Scl.Farkas.Table.combine.go._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Rules\tOAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.AppKey\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.AppKey.0.OAI.NumberTheory.Transcendence.Arith.Scl.AppKey.propLike._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.AppKey\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.AppKey.0.OAI.NumberTheory.Transcendence.Arith.Scl.AppKey.key.step._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.AppKey\tOAI.NumberTheory.Transcendence.Arith.Scl.AppKey.key._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\tOAI.NumberTheory.Transcendence.Arith.Scl.Gen.emit._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Generate.0.OAI.NumberTheory.Transcendence.Arith.Scl.Gen.compatible.same._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Generate.0.OAI.NumberTheory.Transcendence.Arith.Scl.Gen.scalar?.both._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\tOAI.NumberTheory.Transcendence.Arith.Scl.Gen.scalar?._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\tOAI.NumberTheory.Transcendence.Arith.Scl.Expand.divide._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\tOAI.NumberTheory.Transcendence.Arith.Scl.Gen.parseSide._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\tOAI.NumberTheory.Transcendence.Arith.Scl.Gen.intern._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\tOAI.NumberTheory.Transcendence.Arith.Scl.Gen.close._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Generate.0.OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.baseReps.dfs._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Generate.0.OAI.NumberTheory.Transcendence.Arith.Scl.Gen.emit.chain._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\tOAI.NumberTheory.Transcendence.Arith.Scl.Monomial.merge._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\tOAI.NumberTheory.Transcendence.Arith.Scl.Monomial.morph._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Generate\tOAI.NumberTheory.Transcendence.Arith.Scl.Expand.repr._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Search.0.OAI.NumberTheory.Transcendence.Arith.Scl.Bounds.pass.go._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\tOAI.NumberTheory.Transcendence.Arith.Scl.Search.solve._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Search.0.OAI.NumberTheory.Transcendence.Arith.Scl.Search.State.infer.go._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\tOAI.NumberTheory.Transcendence.Arith.Scl.Search.gather._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\tOAI.NumberTheory.Transcendence.Arith.Scl.Search.level._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Search.0.OAI.NumberTheory.Transcendence.Arith.Scl.Bounds.accumulate.go._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Search.0.OAI.NumberTheory.Transcendence.Arith.Scl.Search.weight.entries._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\tOAI.NumberTheory.Transcendence.Arith.Scl.Search.State.runFires._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\tOAI.NumberTheory.Transcendence.Arith.Scl.Search.State.transfer._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\tOAI.NumberTheory.Transcendence.Arith.Scl.Search.State.push._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\tOAI.NumberTheory.Transcendence.Arith.Scl.Search.core._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.Search.0.OAI.NumberTheory.Transcendence.Arith.Scl.Span.pivot.go._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Search\tOAI.NumberTheory.Transcendence.Arith.Scl.Search.repair._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Cuts\tOAI.NumberTheory.Transcendence.Arith.Scl.Project.splits._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Cuts\tOAI.NumberTheory.Transcendence.Arith.Scl.Project.project._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl.Cuts\tOAI.NumberTheory.Transcendence.Arith.Scl.Log.search._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.GenericPoint\t_private.OAI.NumberTheory.Transcendence.Shared.GenericPoint.0.OAI.NumberTheory.Transcendence.Shared.GenericPoint.tree._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Shared.GenericPoint\t_private.OAI.NumberTheory.Transcendence.Shared.GenericPoint.0.OAI.NumberTheory.Transcendence.Shared.GenericPoint.Generic.unused?._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl\tOAI.NumberTheory.Transcendence.Arith.Scl.Front.prove._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl\tOAI.NumberTheory.Transcendence.Arith.Scl.Input.wide._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl\tOAI.NumberTheory.Transcendence.Arith.Scl.Input.ingest._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl\tOAI.NumberTheory.Transcendence.Arith.Scl.Input.condition._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.0.OAI.NumberTheory.Transcendence.Arith.Scl.Input.ingest.points._unsafe_rec",
    "partial\tOAI.NumberTheory.Transcendence.Arith.Scl\t_private.OAI.NumberTheory.Transcendence.Arith.Scl.0.OAI.NumberTheory.Transcendence.Arith.Scl.Input.tree.go._unsafe_rec",
    "partial\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Expr\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr.mass._unsafe_rec",
    "partial\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Expr\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr.Forces._unsafe_rec",
    "partial\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Expr\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr.eval._unsafe_rec",
    "partial\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Expr\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr.deg._unsafe_rec",
    "partial\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Expr\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr.Homogeneous._unsafe_rec",
    "partial\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Expr\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Expr.leaves._unsafe_rec",
    "partial\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Definitions\tOAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.iterate._unsafe_rec",
    "unsafe\tBatteries.Data.ByteArray\tByteArray.mapMUnsafe",
    "implemented_by\tBatteries.Data.ByteArray\tByteArray.mapM\tByteArray.mapMUnsafe",
    "unsafe\tBatteries.Data.ByteArray\tByteArray.mapMUnsafe.loop",
    "unsafe\tBatteries.Data.FloatArray\tFloatArray.mapMUnsafe.loop",
    "implemented_by\tBatteries.Data.FloatArray\tFloatArray.mapM\tFloatArray.mapMUnsafe",
    "unsafe\tBatteries.Data.FloatArray\tFloatArray.mapMUnsafe",
    "implemented_by\tBatteries.Data.Vector.Basic\tVector.scanlM\t_private.Batteries.Data.Vector.Basic.0.Vector.scanlMUnsafe",
    "unsafe\tBatteries.Data.Vector.Basic\t_private.Batteries.Data.Vector.Basic.0.Vector.scanlMUnsafe._proof_1",
    "unsafe\tBatteries.Data.Vector.Basic\t_private.Batteries.Data.Vector.Basic.0.Vector.scanlMUnsafe",
    "unsafe\tBatteries.Data.Vector.Basic\t_private.Batteries.Data.Vector.Basic.0.Vector.scanrMUnsafe",
    "implemented_by\tBatteries.Data.Vector.Basic\tVector.scanrM\t_private.Batteries.Data.Vector.Basic.0.Vector.scanrMUnsafe",
    "unsafe\tBatteries.Util.Pickle\twithUnpickle",
    "unsafe\tBatteries.Util.Pickle\tunpickle",
    "implemented_by\tBatteries.Util.Pickle\tpickle.unsafe_impl_2\tpickle.unsafe_1",
    "unsafe\tBatteries.Util.Pickle\tpickle.unsafe_1",
    "unsafe\tMathlib.Data.Seq.Computation\tComputation.run",
    "unsafe\tMathlib.Data.Seq.Defs\tStream'.Seq.forceToList",
    "unsafe\tMathlib.Data.Seq.Defs\tStream'.Seq.toMLList",
    "unsafe\tMathlib.GroupTheory.Perm.Cycle.Concrete\tEquiv.Perm.instRepr",
    "unsafe\tMathlib.Data.Finsupp.Notation\tFinsupp.instRepr",
    "unsafe\tMathlib.Data.DFinsupp.Notation\tDFinsupp.instRepr",
    "unsafe\tMathlib.Data.FP.Basic\tFP.ofRatUp",
    "unsafe\tMathlib.Data.FP.Basic\tFP.nextUpPos",
    "unsafe\tMathlib.Data.FP.Basic\tFP.Float.sub",
    "unsafe\tMathlib.Data.FP.Basic\tFP.nextUpPos._proof_2",
    "unsafe\tMathlib.Data.FP.Basic\tFP.nextUp",
    "unsafe\tMathlib.Data.FP.Basic\tFP.nextDn",
    "unsafe\tMathlib.Data.FP.Basic\tFP.nextDnPos._proof_2",
    "unsafe\tMathlib.Data.FP.Basic\tFP.nextDnPos._proof_1",
    "unsafe\tMathlib.Data.FP.Basic\tFP.ofPosRatDn._proof_1",
    "unsafe\tMathlib.Data.FP.Basic\tFP.Float.instAdd",
    "unsafe\tMathlib.Data.FP.Basic\tFP.Float.add",
    "unsafe\tMathlib.Data.FP.Basic\tFP.Float.instSub",
    "unsafe\tMathlib.Data.FP.Basic\tFP.Float.mul",
    "unsafe\tMathlib.Data.FP.Basic\tFP.ofPosRatDn",
    "unsafe\tMathlib.Data.FP.Basic\tFP.nextDnPos",
    "unsafe\tMathlib.Data.FP.Basic\tFP.ofRat",
    "unsafe\tMathlib.Data.FP.Basic\tFP.ofRatDn",
    "unsafe\tMathlib.Data.FP.Basic\tFP.Float.div",
    "unsafe\tMathlib.Data.PNat.Factors\tPrimeMultiset.instRepr",
    "implemented_by\tMathlib.Lean.CoreM\tCoreM.withImportModules.unsafe_impl_5\tCoreM.withImportModules.unsafe_4",
    "unsafe\tMathlib.Lean.CoreM\tCoreM.withImportModules.unsafe_4",
    "implemented_by\tMathlib.Tactic.Echelon.Core\t_private.Mathlib.Tactic.Echelon.Core.0.Mathlib.Tactic.Echelon.mkBareissExt.unsafe_impl_2\t_private.Mathlib.Tactic.Echelon.Core.0.Mathlib.Tactic.Echelon.mkBareissExt.unsafe_1",
    "unsafe\tMathlib.Tactic.Echelon.Core\t_private.Mathlib.Tactic.Echelon.Core.0.Mathlib.Tactic.Echelon.mkBareissExt.unsafe_1",
    "unsafe\tMathlib.Tactic.Eval\tMathlib.Meta.elabEvalExpr",
    "unsafe\tMathlib.Tactic.FindSyntax\t_private.Mathlib.Tactic.FindSyntax.0.Mathlib.FindSyntax.\u00ab_aux_Mathlib_Tactic_FindSyntax___elabRules_Mathlib_FindSyntax_command#find_syntax_Approx_1\u00bb.unsafe_1",
    "implemented_by\tMathlib.Tactic.FindSyntax\t_private.Mathlib.Tactic.FindSyntax.0.Mathlib.FindSyntax.\u00ab_aux_Mathlib_Tactic_FindSyntax___elabRules_Mathlib_FindSyntax_command#find_syntax_Approx_1\u00bb.unsafe_impl_2\t_private.Mathlib.Tactic.FindSyntax.0.Mathlib.FindSyntax.\u00ab_aux_Mathlib_Tactic_FindSyntax___elabRules_Mathlib_FindSyntax_command#find_syntax_Approx_1\u00bb.unsafe_1",
    "unsafe\tMathlib.Tactic.Inclusion.Core.DiscrTreeExt\t_private.Mathlib.Tactic.Inclusion.Core.DiscrTreeExt.0.DiscrTreeExt.evalDecl.unsafe_1",
    "implemented_by\tMathlib.Tactic.Inclusion.Core.DiscrTreeExt\t_private.Mathlib.Tactic.Inclusion.Core.DiscrTreeExt.0.DiscrTreeExt.evalDecl.unsafe_impl_2\t_private.Mathlib.Tactic.Inclusion.Core.DiscrTreeExt.0.DiscrTreeExt.evalDecl.unsafe_1",
    "unsafe\tMathlib.Tactic.Inclusion.Core.Extensions\t_private.Mathlib.Tactic.Inclusion.Core.Extensions.0.Inclusion.mkInclusionParamDecl.unsafe_1",
    "implemented_by\tMathlib.Tactic.Inclusion.Core.Extensions\t_private.Mathlib.Tactic.Inclusion.Core.Extensions.0.Inclusion.mkInclusionParamDecl.unsafe_impl_2\t_private.Mathlib.Tactic.Inclusion.Core.Extensions.0.Inclusion.mkInclusionParamDecl.unsafe_1",
    "implemented_by\tMathlib.Tactic.Inclusion.Core.Core\tInclusion.compileInclusionCheck.unsafe_impl_2\tInclusion.compileInclusionCheck.unsafe_1",
    "unsafe\tMathlib.Tactic.Inclusion.Core.Core\tInclusion.compileInclusionCheck.unsafe_1",
    "implemented_by\tMathlib.Tactic.ReduceModChar\t_private.Mathlib.Tactic.ReduceModChar.0.Tactic.ReduceModChar._aux_Mathlib_Tactic_ReduceModChar___elabRules_Tactic_ReduceModChar_reduce_mod_char!_1.unsafe_impl_2\t_private.Mathlib.Tactic.ReduceModChar.0.Tactic.ReduceModChar._aux_Mathlib_Tactic_ReduceModChar___elabRules_Tactic_ReduceModChar_reduce_mod_char!_1.unsafe_1",
    "implemented_by\tMathlib.Tactic.ReduceModChar\t_private.Mathlib.Tactic.ReduceModChar.0.Tactic.ReduceModChar._aux_Mathlib_Tactic_ReduceModChar___elabRules_Tactic_ReduceModChar_reduce_mod_char_1.unsafe_impl_2\t_private.Mathlib.Tactic.ReduceModChar.0.Tactic.ReduceModChar._aux_Mathlib_Tactic_ReduceModChar___elabRules_Tactic_ReduceModChar_reduce_mod_char_1.unsafe_1",
    "unsafe\tMathlib.Tactic.Sat.FromLRAT\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_commandLrat_proof_Example_____1.unsafe_4",
    "unsafe\tMathlib.Tactic.Sat.FromLRAT\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_termFrom_lrat____1.unsafe_4",
    "unsafe\tMathlib.Tactic.Sat.FromLRAT\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_commandLrat_proof_Example_____1.unsafe_1",
    "implemented_by\tMathlib.Tactic.Sat.FromLRAT\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_commandLrat_proof_Example_____1.unsafe_impl_5\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_commandLrat_proof_Example_____1.unsafe_4",
    "implemented_by\tMathlib.Tactic.Sat.FromLRAT\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_commandLrat_proof_Example_____1.unsafe_impl_2\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_commandLrat_proof_Example_____1.unsafe_1",
    "implemented_by\tMathlib.Tactic.Sat.FromLRAT\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_termFrom_lrat____1.unsafe_impl_2\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_termFrom_lrat____1.unsafe_1",
    "unsafe\tMathlib.Tactic.Sat.FromLRAT\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_termFrom_lrat____1.unsafe_1",
    "implemented_by\tMathlib.Tactic.Sat.FromLRAT\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_termFrom_lrat____1.unsafe_impl_5\tMathlib.Tactic.Sat._aux_Mathlib_Tactic_Sat_FromLRAT___elabRules_Mathlib_Tactic_Sat_termFrom_lrat____1.unsafe_4",
    "implemented_by\tMathlib.Tactic.Simproc.Divisors\t_private.Mathlib.Tactic.Simproc.Divisors.0.Nat.properDivisors_ofNat.unsafe_impl_2\t_private.Mathlib.Tactic.Simproc.Divisors.0.Nat.properDivisors_ofNat.unsafe_1",
    "unsafe\tMathlib.Tactic.Simproc.Divisors\t_private.Mathlib.Tactic.Simproc.Divisors.0.Nat.properDivisors_ofNat.unsafe_1",
    "implemented_by\tMathlib.Tactic.Simproc.Divisors\t_private.Mathlib.Tactic.Simproc.Divisors.0.Nat.properDivisors_ofNat.unsafe_impl_5\t_private.Mathlib.Tactic.Simproc.Divisors.0.Nat.properDivisors_ofNat.unsafe_4",
    "unsafe\tMathlib.Tactic.Simproc.Divisors\t_private.Mathlib.Tactic.Simproc.Divisors.0.Nat.divisors_ofNat.unsafe_1",
    "implemented_by\tMathlib.Tactic.Simproc.Divisors\t_private.Mathlib.Tactic.Simproc.Divisors.0.Nat.divisors_ofNat.unsafe_impl_2\t_private.Mathlib.Tactic.Simproc.Divisors.0.Nat.divisors_ofNat.unsafe_1",
    "unsafe\tProofWidgets.Presentation.Expr\t_private.ProofWidgets.Presentation.Expr.0.ProofWidgets.evalExprPresenterUnsafe",
    "implemented_by\tProofWidgets.Presentation.Expr\tProofWidgets.evalExprPresenter\t_private.ProofWidgets.Presentation.Expr.0.ProofWidgets.evalExprPresenterUnsafe",
    "unsafe\tProofWidgets.Component.HtmlDisplay\tProofWidgets.HtmlCommand.evalCommandMHtmlUnsafe",
    "implemented_by\tProofWidgets.Component.HtmlDisplay\tProofWidgets.HtmlCommand.evalCommandMHtml\tProofWidgets.HtmlCommand.evalCommandMHtmlUnsafe",
    "partial\tOAI.Probability.Perceptron.Variational.BoundedC1\tOAI.SphericalPerceptronFreeEnergy.parametricHeatJet._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.BoundedC1\tOAI.SphericalPerceptronFreeEnergy.parametricHeatVelocity._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.BoundedC1\tOAI.SphericalPerceptronFreeEnergy.heatBoundaryTerms._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.StableCascade\tOAI.SphericalPerceptronFreeEnergy.cascadeTotalE._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.StableCascade\tOAI.SphericalPerceptronFreeEnergy.StableCascade._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.StableCascade\tOAI.SphericalPerceptronFreeEnergy.cascadeLaw._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.StableMassKernel\tOAI.SphericalPerceptronFreeEnergy.stableDistinctMoment._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.StableTotalBiasedLaw\tOAI.SphericalPerceptronFreeEnergy.stableBlockProbability._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.StableTotalBiasedLaw\tOAI.SphericalPerceptronFreeEnergy.markedDistinctMoment._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.MarkedTotalBiasedLaw\tOAI.SphericalPerceptronFreeEnergy.markedBlockProbability._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.WeightedTotalBiasedLaw\tOAI.SphericalPerceptronFreeEnergy.cascadeShapeProbability._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.WeightedTotalBiasedLaw\tOAI.SphericalPerceptronFreeEnergy.cascadeShapeLikelihood._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.WeightedTotalBiasedLaw\tOAI.SphericalPerceptronFreeEnergy.cascadeVisitCount._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.WeightedTotalBiasedLaw\tOAI.SphericalPerceptronFreeEnergy.CascadeVisitShape.Valid._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.WeightedTotalBiasedLaw\tOAI.SphericalPerceptronFreeEnergy.CascadeVisitShape._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.FocusedShapeProbability\tOAI.SphericalPerceptronFreeEnergy.focusedShapeProbability._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.FocusedShapeProbability\tOAI.SphericalPerceptronFreeEnergy.DecoratedCascade._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.FocusedShapeProbability\tOAI.SphericalPerceptronFreeEnergy.decoratedCascadeTransform._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.FocusedShapeProbability\tOAI.SphericalPerceptronFreeEnergy.decoratedCascadeLaw._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.FocusedShapeProbability\tOAI.SphericalPerceptronFreeEnergy.decoratedWeightedTotalE._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.FocusedShapeProbability\tOAI.SphericalPerceptronFreeEnergy.focusedShapeNumerator._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.DecoratedWeightedTotal\tOAI.SphericalPerceptronFreeEnergy.decoratedTerminalTotalE._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.DecoratedWeightedTotal\tOAI.SphericalPerceptronFreeEnergy.finiteCascadeShifts._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.DecoratedWeightedTotal\tOAI.SphericalPerceptronFreeEnergy.finiteCascadeFractionalIntegrable._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Cascade.DecoratedWeightedTotal\tOAI.SphericalPerceptronFreeEnergy.finiteCascadeLogRecursion._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.ProductMarkLaw\tOAI.SphericalPerceptronFreeEnergy.quadraticCascadeReciprocalSlope._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.ProductMarkLaw\tOAI.SphericalPerceptronFreeEnergy.quadraticCascadeOffset._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Variational.ProductMarkLaw\tOAI.SphericalPerceptronFreeEnergy.quadraticCascadePrecision._unsafe_rec",
    "partial\tOAI.Probability.Perceptron.Sphere.SphereBridge\tOAI.SphericalPerceptronFreeEnergy.decoratedLeafIntegral._unsafe_rec",
    "partial\tOAI.LinearAlgebra.SpectralBooks.SegmentAdditivity\t_private.OAI.LinearAlgebra.SpectralBooks.SegmentAdditivity.0.OAI.LinearAlgebra.SpectralBooks.translates._unsafe_rec"
  ],
  "revision": "0a7d702ba75db81ba09de7600adeefcd637588c1",
  "sources": {
    "abc": "0a3ea6207427faa73d7a11b4b4a56e72d818c62336975290b7a1f26b3c25926b",
    "effective": "f96b17afb1865ee2e3dc53ae407da2210eaba88586c6366625cbc790be47958c",
    "erh": "9fcbdf5ebefc2b3849913cb93220111d56baeba4327edfbb77da23c555aebad5",
    "formal": "9eca27cc991c58d9c2209d55107703ffbc1cf7b3ab8732252624ca6dc91b7ec0",
    "schanuel": "3ff1255027c70295a9534c0edc47a6a2547fd9a70cb2c01d654829645f5fc1aa",
    "vojta": "0b3d3687dddf4c5d506763cf2104154dab01bd68b9ef8382e338bb24972bccaa",
    "zp": "32e267253319e874f84caa7b335f2850938a88c9974363ebd3d073f1302bb704"
  },
  "staged": {
    "Audit": "6b1356cbfd0740cf8fe6e6c887341f5179d441d5c4d574bad697c6ec8fc4dbd9",
    "AuditV2": "f7359a823623a506818b16b70f3d8e911c3b47f86a9ebf7265e4f55bcfc1729e",
    "AuditV3": "dcc4e81eb9acd4fb22f27fa3d499e8653c4061aa3e296e9da1e563258c1c6b52",
    "AuditV4": "e248a949bc8d18678e81ff5293eb0875dd687953521b6f6a43463a6cc39b25dd",
    "Control": "732b08f7ac220aab2ad5fd3dc3c35ca1ffd534ee12909973cb269cec73bdde87",
    "Headers": "7f280fd3f41c2ecc1b760ff99826b71f9cb8cc20565de94b93b3d428462cb6c0",
    "Inventory": "b9c3bb13f848f768587dd52b47a9a5ad0a00215eb05108cec08647cb8fee414e",
    "Matrix": "07015187ce4b548ba12c24930fea9bcbc3b1a3ed0978a3784eeb8ece316d93d2",
    "PortAudit": "e60b8fba07b8e4650fcbd55107a4f0c8108c1f16bc4a1c1407555e31884db9d9",
    "TwistCheck": "d7c949e4ce3b4d4ebb13fd5b3b33245af2ad12d882e7b6b3c2bff5c8c7a352e7",
    "attr-abc": "7792c5e3b1f8dc8a28347bb559dc46d65e72902999c9722f9040e534abb3608d",
    "attr-direct": "458f6d1dc7480b26b4d9d7019503b0d51453995d02fed7e57caaa493fe32d714",
    "attr-effective": "0e531a0fb92fb27b2ec391e8befc800011d5c852756dfc36cb23abb139c4549a",
    "attr-port": "56073e911406901ea61abb15cbe32f948eb3e51ecd6756b9a84a6c4f6298c411",
    "attr-schanuel": "548caeaf2775b7b748fc2e5b7af13b089a39875f6c63b8378ce58e886527d364",
    "attr-vojta": "40e0ff3c0c48d455095084d39cf819c80ba0ea916ad872fd0194960e41fdaecd",
    "attr-written": "f29433acc8383e902afb2e46c14ece7dae4e747891fdd14dfceb746f4647ae64",
    "attr-zp": "182c967ea808b0276b9bf5528c011204e8c347043b2b1c6f1869c98f16470486",
    "bridge": "cd5d3d91ce6e4694ca2a26a21827785298eb39e2f453de3da173d0cb8ab8a9bb",
    "comparison": "6722adec42d3978ccb5b1bc1dc61f5f0679dc02bd7f07b85b2d5c2c42db0b0dd",
    "direct": "9a12d5fc44c69a59e5ac7569c0e98bd91d24ce9a3b86fd5d9a9bcf958e1ac477",
    "measure": "4dd3731b3c4b373bd93213c1d26bd802330e48e1f80f88780daa68816f692e7b",
    "port": "f50780c563666dbb5761d75e76158200e605fb0079eef80af9006836cefe5699",
    "print-abc": "c6182f81fc1c09551057049e1f33bd08ea50fa71f3d4c0e6d230cf4e370c5709",
    "print-effective": "937d9ffb999d0167e1ec88f5ec9c05fb701fa69da0a4ef365e46d6ea000fdd69",
    "print-schanuel": "cbf58c9125398d6bcf0f32e269f531ad6cdc949178a07aab50eb420fdb7c419b",
    "print-vojta": "2f5d2b20503fdcb2363ba587e738dee0a5d634b4be15bc62540db910c5cedfb5",
    "print-zp": "f8638be92ecf733bb753ae293f1c52ead562edb17834e5ed0293fe99d7b26a3d",
    "support": "31a0cc75331cb05ee8a9d2b529fd043acbb55cdeb4e58e65e0919a6b3f30535a"
  },
  "tar_hash": "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8",
  "toolchain": "leanprover/lean4:v4.34.1",
  "total": {
    "graph": "397f52ded5e5f766a29d15fa4be36964462c919d38566dee1356126e648049e3",
    "groups": {
      "LeanSearchClient": 4,
      "OAI": 15225,
      "Qq": 14,
      "aesop": 132,
      "batteries": 192,
      "importGraph": 10,
      "mathlib": 8530,
      "plausible": 13,
      "proofwidgets": 13,
      "toolchain": 2357
    },
    "hits": {
      "LeanSearchClient": {
        "initialize": 3,
        "sorry": 4,
        "sorryAx": 1,
        "syntax": 25
      },
      "OAI": {
        "admit": 80,
        "axiom": 21,
        "axioms": 49,
        "elab": 69,
        "initialize": 11,
        "macro": 322,
        "macro_rules": 2,
        "partial": 250,
        "syntax": 251
      },
      "Qq": {
        "addDecl": 3,
        "elab": 4,
        "macro": 7,
        "macro_rules": 9,
        "partial": 22,
        "sorry": 2,
        "syntax": 16,
        "unsafe": 2
      },
      "aesop": {
        "addDecl": 1,
        "addDeclToUnfold": 1,
        "admit": 1,
        "elab": 42,
        "implemented_by": 11,
        "initialize": 23,
        "macro": 12,
        "modifyEnv": 2,
        "partial": 64,
        "setEnv": 3,
        "sorry": 4,
        "syntax": 67,
        "unsafe": 90
      },
      "batteries": {
        "@[csimp": 19,
        "addDecl": 12,
        "addDeclarationRangesFromSyntax": 3,
        "axiom": 9,
        "axioms": 7,
        "elab": 33,
        "implemented_by": 9,
        "initialize": 26,
        "macro": 21,
        "macro_rules": 15,
        "modifyEnv": 10,
        "partial": 87,
        "setEnv": 1,
        "set_option allowUnsafeReducibility": 1,
        "sorry": 13,
        "syntax": 96,
        "unsafe": 24
      },
      "importGraph": {
        "elab": 5,
        "partial": 4,
        "syntax": 6
      },
      "mathlib": {
        "@[csimp": 16,
        "addAndCompile": 9,
        "addDecl": 21,
        "addDeclToUnfold": 3,
        "addDeclToUnfoldCore": 2,
        "addDeclarationRangesFromSyntax": 7,
        "admit": 56,
        "axiom": 156,
        "axioms": 214,
        "def dedekindZeta": 1,
        "elab": 189,
        "implemented_by": 1,
        "initialize": 203,
        "macro": 217,
        "macro_rules": 99,
        "modifyEnv": 14,
        "native_decide": 6,
        "ofReduceBool": 1,
        "partial": 1484,
        "run_cmd": 11,
        "setEnv": 6,
        "set_option Elab.async": 8,
        "set_option allowUnsafeReducibility": 4,
        "sorry": 137,
        "sorryAx": 13,
        "syntax": 670,
        "unsafe": 201
      },
      "plausible": {
        "admit": 3,
        "elab": 2,
        "initialize": 10,
        "macro": 4,
        "partial": 7,
        "sorry": 1,
        "syntax": 5,
        "unsafe": 2
      },
      "proofwidgets": {
        "addAndCompile": 1,
        "elab": 1,
        "implemented_by": 2,
        "initialize": 3,
        "macro_rules": 1,
        "partial": 7,
        "syntax": 21,
        "unsafe": 2
      },
      "toolchain": {
        "@[csimp": 87,
        "@[extern": 945,
        "addAndCompile": 19,
        "addDecl": 139,
        "addDeclAux": 4,
        "addDeclCheck": 2,
        "addDeclCore": 13,
        "addDeclName": 4,
        "addDeclToUnfold": 11,
        "addDeclToUnfoldCore": 3,
        "addDeclWithoutChecking": 4,
        "addDeclarationRanges": 3,
        "addDeclarationRangesForBuiltin": 6,
        "addDeclarationRangesFromSyntax": 21,
        "addDecls": 2,
        "admit": 26,
        "axiom": 105,
        "axioms": 64,
        "builtin_initialize": 821,
        "elab": 54,
        "extern": 118,
        "implementedBy": 7,
        "implemented_by": 184,
        "initialize": 80,
        "macro": 514,
        "macro_rules": 187,
        "modifyEnv": 215,
        "native_decide": 11,
        "ofReduceBool": 2,
        "ofReduceNat": 2,
        "partial": 1773,
        "run_cmd": 7,
        "run_elab": 4,
        "setEnv": 37,
        "setImplementedBy": 7,
        "set_option allowUnsafeReducibility": 7,
        "sorry": 223,
        "sorryAx": 40,
        "syntax": 1974,
        "trustCompiler": 3,
        "unsafe": 486
      }
    },
    "modules": 26490
  },
  "tree": [
    "3c4f656aec8dc5163e2d477d5c5267c50b92ab56",
    "f33ec8ad156afb31b56b98cce1835c75b6301715"
  ],
  "warnings": {
    "as_written": "ERHBridge.lean:30:2: warning: Try this: \n  letI\u0335\n\nThe goal is a proposition, so `let` is preferred over `letI`.\nThe difference between `let` and `letI` is that `letI` inlines the value.\nBut this is not relevant for proofs because of proof irrelevance.\n\nNote: This linter can be disabled with `set_option linter.style.haveILetI false`\nERHBridge.lean:36:33: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead\n",
    "direct": "DirectArchive_ERH_Bridge.lean:22:2: warning: Try this: \n  letI\u0335\n\nThe goal is a proposition, so `let` is preferred over `letI`.\nThe difference between `let` and `letI` is that `letI` inlines the value.\nBut this is not relevant for proofs because of proof irrelevance.\n\nNote: This linter can be disabled with `set_option linter.style.haveILetI false`\nDirectArchive_ERH_Bridge.lean:28:33: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead\n"
  },
  "zeta": "c8c41167ef70155facaea65575cf4544e4107bc212580edba8a7b26680a0777e",
  "zeta_blob": "fbb43cd6ade0c80a65da6c671ca3297a4cdee7da"
}'''


if __name__ == "__main__":
    main()
