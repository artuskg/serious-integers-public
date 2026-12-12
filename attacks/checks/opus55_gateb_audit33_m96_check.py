#!/usr/bin/env python3
"""Gate-B Lean 4.34.1 Audit #33 verifier for Module #96 and its author consumer (Opus 5.5, auditor-authored).

Stages (run `--stage NAME`, several allowed; the default run is `custody sympy spec deliverables`, with
`receipts` inserted before `deliverables` when `--work` is given):

  custody   Source custody at the pin: the TAR (size, SHA-256, 41 regular .lean members) against the pinned
            blobs and the working tree; Module #96, the consumer, the author report, the prior audit, the
            toolkit and the wiki tools against their pinned blobs and the digests of the brief; HEAD drift since
            the pin, which must not touch an audited input; the full `git status` of tracked files (a tracked
            modification outside the audited inputs is reported with its digest, never touched).
            `STRENGTH_LEDGER.md` and Fable's `a02aeb2` audit (Gate C reading only) are recorded as references.
  toolkit   The pinned toolkit, byte for byte, imported from a `git archive` export of the pin:
            `init-statements` for the archive imports, then `verify-all` (compile, `leanchecker -v`, stored-
            declaration axiom audit) on a staging directory with the pinned `attacks/lean_direct` blobs and the
            consumer, selecting the consumer so that Module #96 and every local import are verified too. Then a
            strict pass in the same toolkit environment: Module #96 and the consumer are compiled again with
            `-DwarningAsError=true` against the toolkit's own objects and replayed with `leanchecker -v`.
  fresh     An independent clean-room rebuild inside `tempfile.TemporaryDirectory()`: the archive files are
            unpacked from the TAR bytes, the local modules are the pinned blobs, the archive objects are
            compiled plainly (each must emit exactly its one `sorry` warning), every local module, Module #96
            and the author consumer are compiled with `-DwarningAsError=true`, and each local object is
            replayed with `leanchecker -v`. A control file proves that the flag is effective. Only the eight
            official packages (Mathlib and its dependencies) are linked from the toolchain cache; nothing local
            or archive-derived is taken from it. The finished objects are copied to `<work>/fresh-lib/attempt-N`.
  walker    The independent kernel-environment walker embedded below (`WALKER_LEAN`), run on Module #96 and on
            the consumer from a durable object directory (default: newest fresh attempt).
  controls  The walker on seven auditor-written modules. The clean one must pass; in each bad one every planted
            violation must be detected: `sorry`; `sorry` in a private theorem and in the compiler-generated
            `eq_def` of a public definition; a custom axiom; `native_decide` (which Lean 4.34.1 compiles to an
            auxiliary axiom `<theorem>._native.native_decide.ax_*`) and `Lean.ofReduceBool` (deprecated in 4.34.1,
            planted through a hypothesis); archive `.statement` dependencies (Erdős–Szemerédi and Artin), an arrow
            between archive statements (Uniform Mordell to Erdős–Szemerédi) and a declaration planted in an
            archive namespace; `implemented_by`, `partial`, `unsafe`.
  consumer  The auditor consumer embedded below (`AUDITOR_CONSUMER_LEAN`), compiled against the fresh objects.
  sympy     Exact arithmetic of the module's numerical claims and an independent finite-group recomputation of
            Block 1: the A5 and SL(2,5) encodings decoded from the pinned source, genuine character tables
            (Burnside-Dixon), induced columns over every subgroup and linear character, cone thresholds by
            exact simplex (needs SymPy; run with `uv run --offline --with sympy python3 -B`).
  spec      Source-level checks of the four theorem blocks against the pinned module and archive text, the
            consumer census, the author report's links and line anchors, and Fable's and the ledger's lines.
  autoimplicit  Diagnostic: Module #96 compiled strictly with `set_option autoImplicit false` inserted after
            its imports (the module itself leaves the Lean default on).
  receipts  Re-check the durable receipts of the Lean stages against the figures quoted in the report.
  deliverables  Links, digests and privacy scan of the audit report, of this script and of the inbox entry.

`--selftest` runs Python unit and mutation tests (always) and, with `--work`, the Lean controls.

Nothing is written inside the repository. Durable receipts go to `--work` (or $GATEB33_WORK).
"""
from __future__ import annotations

import argparse
import cmath
import concurrent.futures
import hashlib
import io
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from fractions import Fraction
from graphlib import TopologicalSorter
from pathlib import Path

sys.dont_write_bytecode = True

REPO = Path(os.environ.get("GATEB33_REPO") or Path(__file__).resolve().parents[2]).resolve()
PIN = "b3b45605bab5ad8cdb3af3a6818b7d3318ea8951"
TAR_REL = "attacks/wave-15r/statements_only.tar"
TAR_BYTES = 346_624
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
STATEMENTS_REL = "statements_only/statements_only"
MODULE = "Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct"
MODULE_REL = f"attacks/lean_direct/{MODULE}.lean"
CONSUMER = "Wave19_M96_Consumer"
CONSUMER_REL = "attacks/wave-19/Wave19_M96_Consumer.lean"
AUTHOR_REPORT_REL = "attacks/wave-19/astra_w19_m96_analytic_e12_torsors_z5_sumproduct_lean.md"
PRIOR_AUDIT_REL = "attacks/wave-17/opus55_gateb_audit32_m95.md"
FABLE_REL = "attacks/wave-19/fable_audit_w19_6p2_four_chasms.md"
TOOLKIT_REL = "tools/lean_4341_toolkit.py"
VALIDATOR_REL = "wiki/tools/validate_wiki.py"
SUBMIT_REL = "wiki/tools/submit_inbox.py"
REPORT_REL = "attacks/wave-19/opus_gateb_audit33_m96.md"
SELF_REL = "attacks/checks/opus55_gateb_audit33_m96_check.py"
AUDITOR_CONSUMER = "GateB33FreshM96"
PRIOR_MODULE = "Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode"

# (bytes, SHA-256) from the brief (byte counts from the author report and the pinned blobs)
EXPECTED_INPUTS = {
    MODULE_REL: (279_556, "2c27ca04cbd88e09b4093436e56e2030b61304e77f9f1383deb5358dc217d84f"),
    CONSUMER_REL: (1_144_167, "99ed85533af7155e346f9c4672effd51384729e36e47e9cc71cafe4d8f69204b"),
    AUTHOR_REPORT_REL: (30_109, "6651b1339e9213fc7cd3bd80c52e5735a337fdd27b90be5a040f40080b7cd5f0"),
    PRIOR_AUDIT_REL: (None, "3943c6d51a3b150e899d539dfc45899d805f992f824ef395886e735416bd46a2"),
}
# objects recorded by the author report
AUTHOR_OBJECTS = {
    MODULE: "dede9d092ab8b77ff496237193f690d5fd3dbf883f81246c4c7a87f1ad3c783a",
    CONSUMER: "0836995555df3ae2f975911f7a70e0ea920db97954f44c6e318076fe7ab0f28a",
}
AUTHOR_OBJECT_BYTES = {MODULE: 28_016_488, CONSUMER: 2_872_496}
CERTIFIED_OBJECTS = {  # Audit #32 sections 4 and 5 (toolkit and fresh objects agree there)
    PRIOR_MODULE: "d57a1ebbc14c2b62e3b250de2b94101e52138710d6aaff2fc96ee7e6f71b109d",
    "Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78":
        "2ebfc052697971417e097610af95cca26b380e5d5ecbee19e299d63420a58c09",
    "Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian":
        "86371d649ac6f62b9494cea4611e1a9819632bb1fce20998ecb78e8be0a158af",
    "Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation":
        "3bed0a5ee857c5bac08ebd2f20c0919f4921f1201cf64bf3eb3952d6549fc12a",
    "DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1":
        "522248b4c4063c52a9db4b8f396dd2aba34d540a50e496153898b9f08a5d19f1",
    "Wave10_CoreEngine_IsDisc_TwoSidedHeight_And_FreyArrow":
        "1f0e7b4173c75b0f62708db67e457d8bd72bd992c765c4c307bd3c0a17f0cd92",
    "Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc":
        "d6687904194644b459209058a2a143bb1cfa91dd42601cee6a484feac266275e",
    "DirectArrow_W12_AllDiscToForms_RemainingPairs":
        "0226d360d38a6febb79ae5d2a227042c7fc5f6868e39d6f3da6f8ef69a1238ae",
    "DirectArrow_W12_Pair3_DiscHeightAt_HeightWith_Unconditional":
        "39a8ee18f5ef782be4fa8717dd57a29dad9e1e4e5dccb25deee6e4f002a59fe0",
    "SharpMordellConjecture": "bef694527e0183b9bd8b06af951e677da1bf7b3a138f593720c00ad1a0c111b8",
    "SzpiroConjectureSharp": "26321aca895bb99927bd975622d574109718f0702410cccd4192718f54383efd",
    "LangSilvermanConjecture": "0d8ab5bfb77c8481c6f473c4e27730669f9ba721a7f55b282719b6fa9fa95401",
    "BombieriLangHeights": "4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0",
    "SzpiroConjecture": "d5e127c9aa63b066d2cb09224140de65595de46780756b1df8844833a525ecef",
    "AbcInequalityRationals": "d6125c756d093a6c503366be4f3a68024a94689b6e7ffab9159cced9a9dfd3db",
    "BogomolovMiyaokaYau": "fff087daa6603644c2ef05c9470a55a85fe5a4078ba362c78d7e7629f60c0541",
    "HeightConjecture": "30077cd15a35b767816f120ddce4c65da207134f3c2ad4f483222d3e347c514d",
}
LEAN_SHA = "1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554"
CHECKER_SHA = "cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35"
LEAN_COMMIT = "5045d0056413266e57c625dcd7c365b10e377c52"
OFFICIAL_PACKAGES = ("Aesop", "Batteries", "ImportGraph", "LeanSearchClient", "Mathlib", "Plausible",
                     "ProofWidgets", "Qq")
STANDARD_AXIOMS = ("Classical.choice", "Quot.sound", "propext")
REFERENCE_RELS = ("STRENGTH_LEDGER.md", FABLE_REL)
FABLE_SHA = "06c2bede4fd0cd6bb0d306a771673fa36b3a155c7caf7b98340f3c21bef7b203"
FORBIDDEN_CONSTANTS = ("sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler")
# The privacy pattern of the brief, assembled from fragments so that this file itself has no hit.
PRIVACY_RE = re.compile("|".join(["/" + "Users" + "/", "/" + "Volumes" + "/", "/" + "tmp" + "/", "/" + r"\." + "vol" + "/",
                                  "sand" + "box:", "artus" + "@", "ly" + "tiq", "perc" + "ivio", "operator" + "@"]), re.I)
WALKER_HEARTBEATS = 1_600_000
H1_SOURCE_REL = "attacks/wave-16/fable_review_w17_phase4_and_listb.md"
INBOX_AGENT = "opus55-audit-33"
# Tracked modifications present in the shared checkout before this audit started (another session's work,
# last modified 2026-12-10); recorded with their digest, never touched.
PREEXISTING_TRACKED_MODS = {
    "private-session-ledger":
        (" M", "a481c92960844bfaee2385bc786d08a8944a141125812a209dfa73331a415211"),
}


# --------------------------------------------------------------------------------------------- utilities

def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git(*args: str, binary: bool = False, check: bool = True):
    p = subprocess.run(["git", "-C", str(REPO), *args], capture_output=True, check=check)
    return p.stdout if binary else p.stdout.decode()


def pin_blob(rel: str) -> bytes:
    return git("show", f"{PIN}:{rel}", binary=True)


def git_blob_id(data: bytes) -> str:
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def now_utc() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def write_json(path: Path, data) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(data, indent=2, sort_keys=True) + "\n"
    path.write_text(text, encoding="utf-8")
    return sha(text.encode())


def tar_members(tar_bytes: bytes) -> tuple[dict[str, bytes], list[list[str]]]:
    """Regular .lean members by basename (in memory, never extracted by tarfile)."""
    members, other = {}, []
    with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:") as tar:
        for m in tar.getmembers():
            if m.isfile():
                name = m.name
                if name.startswith("/") or ".." in Path(name).parts:
                    raise ValueError(f"unsafe TAR member {name!r}")
                members[name] = tar.extractfile(m).read()
            else:
                other.append([m.name, m.type.decode()])
    return members, other


def imports_of(text: str) -> list[str]:
    out = []
    for line in text.splitlines():
        m = re.match(r"\s*import\s+(.+)$", line)
        if m:
            out.extend(m.group(1).split())
        elif line.strip() and not line.strip().startswith(("--", "/-")) and out:
            break
    return out


def sanitize(text: str, *paths: Path) -> str:
    for p in sorted({str(p) for p in paths if p}, key=len, reverse=True):
        text = text.replace(p + "/", "").replace(p, "<dir>")
    return text


class Ctx:
    def __init__(self, work: Path | None):
        self.work = work
        self._kit = None

    def need_work(self) -> Path:
        if self.work is None:
            raise SystemExit("this stage needs --work DIR (or $GATEB33_WORK)")
        for d in ("receipts", "logs", "tmp", "fresh-lib"):
            (self.work / d).mkdir(parents=True, exist_ok=True)
        return self.work

    def toolkit_config(self):
        """Paths of the pinned toolchain, read from the pinned toolkit's configuration constants."""
        if self._kit is None:
            data = pin_blob(TOOLKIT_REL)
            assert data == (REPO / TOOLKIT_REL).read_bytes(), "toolkit differs from its pinned blob"
            ns: dict = {"__name__": "gateb33_toolkit_config", "__file__": str(REPO / TOOLKIT_REL)}
            exec(compile(data, "lean_4341_toolkit.py", "exec"), ns)
            self._kit = ns
        k = self._kit
        return Path(k["DEFAULT_LEAN_BIN"]), Path(k["DEFAULT_CACHE_LIB"])

    def toolkit_config_all(self) -> dict:
        self.toolkit_config()
        return self._kit


def lean_env(lean_bin: Path, lean_path: list[Path]) -> dict:
    return {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, lean_path)),
            "PATH": str(lean_bin.parent) + os.pathsep + os.environ.get("PATH", "")}


def run(argv: list[str], cwd: Path, env: dict, timeout: float) -> tuple[int, float, str]:
    t0 = time.monotonic()
    try:
        p = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
        rc, log = p.returncode, (p.stdout + "\n" + p.stderr).strip()
    except subprocess.TimeoutExpired as exc:
        out = (exc.stdout or b"") + b"\n" + (exc.stderr or b"")
        rc, log = 124, f"TIMEOUT after {timeout}s\n" + (out.decode("utf-8", "replace") if isinstance(out, bytes) else str(out))
    return rc, round(time.monotonic() - t0, 3), log


def count_diags(log: str) -> tuple[int, int]:
    return len(re.findall(r"(?m): warning:", log)), len(re.findall(r"(?m): error:", log))


def link_official_deps(cache_lib: Path, dest: Path) -> list[str]:
    """Symlink only the eight official packages of the pinned Mathlib cache (independent re-implementation)."""
    dest.mkdir(parents=True, exist_ok=True)
    linked = []
    for entry in sorted(cache_lib.iterdir()):
        root = entry.name.split(".", 1)[0]
        if root in OFFICIAL_PACKAGES and (entry.name == root or entry.name.startswith(root + ".")):
            (dest / entry.name).symlink_to(entry)
            linked.append(entry.name)
    return linked


# ----------------------------------------------------------------------------------------------- custody

def stage_custody(ctx: Ctx, label: str = "default") -> dict:
    head = git("rev-parse", "HEAD").strip()
    pin = git("rev-parse", PIN).strip()
    assert pin == PIN
    tar_bytes = (REPO / TAR_REL).read_bytes()
    members, other = tar_members(tar_bytes)
    lean_members = {Path(n).name: d for n, d in members.items() if n.endswith(".lean")}
    pinned = {}
    for row in git("ls-tree", "-r", PIN, "--", STATEMENTS_REL).splitlines():
        meta, path = row.split("\t", 1)
        pinned[Path(path).name] = meta.split()[2]
    disk = {p.name: p.read_bytes() for p in sorted((REPO / STATEMENTS_REL).iterdir()) if p.is_file()}
    rows, bad = [], []
    for name in sorted(set(lean_members) | set(pinned) | set(disk)):
        a = lean_members.get(name)
        b = git("cat-file", "blob", pinned[name], binary=True) if name in pinned else None
        c = disk.get(name)
        ok = a is not None and a == b == c
        if not ok:
            bad.append(name)
        rows.append({"file": name, "bytes": None if a is None else len(a), "lines": None if a is None else a.count(b"\n"),
                     "sha256": None if a is None else sha(a), "pin_blob": pinned.get(name),
                     "tar_eq_pin": a is not None and a == b, "tar_eq_worktree": a is not None and a == c})
    inventory = "".join(f"{r['file']}\t{r['sha256']}\n" for r in rows).encode()

    def describe(rel: str) -> dict:
        p = REPO / rel
        data = p.read_bytes() if p.is_file() else None
        tree = git("ls-tree", PIN, "--", rel).strip()
        blob = tree.split()[2] if tree else None
        pdata = git("cat-file", "blob", blob, binary=True) if blob else None
        d = {"path": rel, "exists": data is not None}
        if data is not None:
            d.update(bytes=len(data), lines=data.count(b"\n"), sha256=sha(data), git_blob=git_blob_id(data),
                     pin_blob=blob, equals_pin=pdata == data, cr=data.count(b"\r"), lf_end=data.endswith(b"\n"))
        exp = EXPECTED_INPUTS.get(rel)
        d["expected"] = exp
        d["ok"] = data is not None and pdata == data and (
            exp is None or ((exp[0] is None or len(data) == exp[0]) and sha(data) == exp[1]))
        return d

    audited = (MODULE_REL, CONSUMER_REL, AUTHOR_REPORT_REL, PRIOR_AUDIT_REL, TOOLKIT_REL, VALIDATOR_REL, SUBMIT_REL)
    tracked = [describe(r) for r in audited]
    # every modified tracked file in the checkout: it must be one of the modifications that predate this audit,
    # with the digest recorded before the first Lean step (this audit never writes a tracked file)
    status_all = git("status", "--porcelain", "--untracked-files=no").splitlines()
    tracked_mods = []
    for line in status_all:
        rel = line[3:]
        data = (REPO / rel).read_bytes() if (REPO / rel).is_file() else None
        tracked_mods.append({"status": line[:2], "path": rel, "sha256": None if data is None else sha(data),
                             "preexisting": PREEXISTING_TRACKED_MODS.get(rel) == (line[:2], None if data is None else sha(data))})
    # reference documents (Gate C reading only): recorded and compared with the pin, drift reported, never fatal
    references = [describe(r) for r in REFERENCE_RELS]
    status = git("status", "--porcelain", "--", STATEMENTS_REL, MODULE_REL, CONSUMER_REL, AUTHOR_REPORT_REL,
                 TOOLKIT_REL, VALIDATOR_REL, SUBMIT_REL, "attacks/lean_direct")
    drift = git("log", "--format=%H %s", f"{PIN}..HEAD").splitlines()
    drift_files = git("diff", "--name-status", PIN, "HEAD").splitlines() if drift else []
    guarded = audited + (TAR_REL, STATEMENTS_REL + "/", "attacks/lean_direct/")
    drift_touching_inputs = [l for l in drift_files
                             if any(f == g or (g.endswith("/") and f.startswith(g)) for f in l.split("\t")[1:] for g in guarded)]
    lean_direct_pin = [p for p in git("ls-tree", "-r", "--name-only", PIN, "--", "attacks/lean_direct").split()
                       if p.endswith(".lean")]
    lean_direct_head = [p for p in git("ls-tree", "-r", "--name-only", "HEAD", "--", "attacks/lean_direct").split()
                        if p.endswith(".lean")]
    rep = {"label": label, "time_utc": now_utc(), "pin": PIN, "head": head,
           "tar": {"bytes": len(tar_bytes), "sha256": sha(tar_bytes), "regular_members": len(members),
                   "lean_members": len(lean_members), "other_members": other},
           "statements": {"rows": rows, "mismatches": bad, "total_bytes": sum(len(v) for v in lean_members.values()),
                          "total_lines": sum(v.count(b"\n") for v in lean_members.values()),
                          "inventory_sha256": sha(inventory), "tar_eq_pin": sum(r["tar_eq_pin"] for r in rows),
                          "tar_eq_worktree": sum(r["tar_eq_worktree"] for r in rows)},
           "tracked": tracked, "references": references, "drift_touching_inputs": drift_touching_inputs,
           "tracked_modifications": tracked_mods,
           "git_status_tracked_paths": status, "drift_commits": drift,
           "drift_name_status": drift_files, "lean_direct_modules_pin": len(lean_direct_pin),
           "lean_direct_modules_head": len(lean_direct_head)}
    ok = (len(tar_bytes) == TAR_BYTES and sha(tar_bytes) == TAR_SHA and len(lean_members) == 41 and not bad
          and len(pinned) == 41 and len(disk) == 41 and all(t["ok"] for t in tracked) and status == ""
          and len(members) == 41 and not drift_touching_inputs and all(m["preexisting"] for m in tracked_mods)
          and len(tracked_mods) == len(PREEXISTING_TRACKED_MODS)
          and any(r["path"] == FABLE_REL and r.get("equals_pin") and r.get("sha256") == FABLE_SHA for r in references))
    rep["ok"] = ok
    print(f"[custody:{label}] pin {PIN[:12]} HEAD {head[:12]} ({len(drift)} commits after the pin)")
    print(f"[custody:{label}] TAR {len(tar_bytes)} B sha256 {sha(tar_bytes)}; {len(members)} regular members, "
          f"{len(lean_members)} .lean; other {other}")
    print(f"[custody:{label}] statements TAR=pin {rep['statements']['tar_eq_pin']}/41, TAR=worktree "
          f"{rep['statements']['tar_eq_worktree']}/41, {rep['statements']['total_bytes']} B, "
          f"{rep['statements']['total_lines']} lines, inventory {rep['statements']['inventory_sha256']}")
    for t in tracked:
        print(f"[custody:{label}] {t['path']}: {t.get('bytes')} B {t.get('sha256')} equals-pin {t.get('equals_pin')} ok {t['ok']}")
    for t in references:
        print(f"[custody:{label}] reference {t['path']}: {t.get('bytes')} B {t.get('sha256')} equals-pin {t.get('equals_pin')}"
              f" (drift reported, not fatal)")
    print(f"[custody:{label}] commits since the pin touching audited inputs: {drift_touching_inputs or 'none'}")
    for m in tracked_mods:
        print(f"[custody:{label}] tracked modification {m['status']!r} {m['path']} sha256 {m['sha256']} "
              f"predates the audit and is unchanged: {m['preexisting']}")
    print(f"[custody:{label}] lean_direct modules: pin {len(lean_direct_pin)}, HEAD {len(lean_direct_head)}; "
          f"git status on tracked inputs {status!r}")
    for line in drift_files:
        print(f"[custody:{label}]   drift {line}")
    if ctx.work is not None:
        ctx.need_work()
        digest = write_json(ctx.work / "receipts" / f"custody_{label}.json", rep)
        print(f"[custody:{label}] receipt sha256 {digest}")
    print(f"[custody:{label}] {'OK' if ok else 'FAILED'}")
    if not ok:
        raise SystemExit(1)
    return rep


# ----------------------------------------------------------------------------------------------- toolkit

def export_pinned_tree(work: Path) -> Path:
    tree = work / "pinned-tree"
    marker = tree / ".gateb33_export.json"
    if marker.is_file() and json.loads(marker.read_text()).get("pin") == PIN:
        return tree
    if tree.exists() and any(tree.iterdir()):
        # re-verify an existing export byte for byte against the pin instead of re-creating it
        pass
    else:
        tree.mkdir(parents=True, exist_ok=True)
        archive = subprocess.run(["git", "-C", str(REPO), "archive", PIN, "tools", STATEMENTS_REL,
                                  "attacks/lean_direct"], capture_output=True, check=True).stdout
        with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as tf:
            tf.extractall(tree, filter="data")
    checked = 0
    for rel in [TOOLKIT_REL] + [p for p in git("ls-tree", "-r", "--name-only", PIN, "--", STATEMENTS_REL,
                                               "attacks/lean_direct").split()]:
        assert (tree / rel).read_bytes() == pin_blob(rel), f"export differs from pin: {rel}"
        checked += 1
    marker.write_text(json.dumps({"pin": PIN, "files_checked": checked, "time_utc": now_utc()}) + "\n")
    return tree


def stage_toolkit(ctx: Ctx) -> dict:
    work = ctx.need_work()
    out_json = work / "receipts" / "toolkit_verify_all.json"
    if out_json.is_file():
        prior = json.loads(out_json.read_text())
        if prior.get("failed") == 0 and prior.get("total"):
            print(f"[toolkit] already complete ({prior['passed']}/{prior['total']}); reusing {out_json.name}")
            return prior
    tree = export_pinned_tree(work)
    staging = work / "toolkit-src"
    staging.mkdir(parents=True, exist_ok=True)
    for rel in git("ls-tree", "-r", "--name-only", PIN, "--", "attacks/lean_direct").split():
        if rel.endswith(".lean"):
            (staging / Path(rel).name).write_bytes(pin_blob(rel))
    (staging / f"{CONSUMER}.lean").write_bytes(pin_blob(CONSUMER_REL))
    kit_path = tree / TOOLKIT_REL
    sys.path.insert(0, str(kit_path.parent))
    import lean_4341_toolkit as kit  # noqa: E402  (the pinned blob, byte for byte)
    assert Path(kit.__file__).resolve() == kit_path.resolve()
    assert kit.REPO_ROOT == tree.resolve(), kit.REPO_ROOT
    kit_sha = sha(kit_path.read_bytes())
    template_sha = sha(kit.STORED_DECL_AUDIT.encode())
    toolwork = work / "toolkit-work"
    runs = work / "toolkit-runs"
    runs.mkdir(parents=True, exist_ok=True)
    archives = sorted({i for i in imports_of(pin_blob(MODULE_REL).decode()) if (tree / STATEMENTS_REL / f"{i}.lean").is_file()})
    # archive imports of the whole local closure
    closure_archives: set[str] = set()
    todo, seen = [MODULE], set()
    local = {Path(p).stem: p for p in git("ls-tree", "-r", "--name-only", PIN, "--", "attacks/lean_direct").split()}
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        for i in imports_of(pin_blob(local[n]).decode()):
            if i in local:
                todo.append(i)
            elif (tree / STATEMENTS_REL / f"{i}.lean").is_file():
                closure_archives.add(i)
    meta = {"toolkit_sha256": kit_sha, "audit_template_sha256": template_sha,
            "audit_heartbeat_line": re.search(r"set_option maxHeartbeats \d+ in", kit.STORED_DECL_AUDIT).group(0),
            "archives_initialised": sorted(closure_archives), "start_utc": now_utc()}
    print(f"[toolkit] pinned toolkit sha256 {kit_sha}; audit template {template_sha}; {meta['audit_heartbeat_line']}")
    t0 = time.monotonic()
    sys.argv = ["toolkit", "--work-dir", str(toolwork), "init-statements", "--jobs", "4", "--modules",
                *sorted(closure_archives)]
    rc_init = kit.main()
    meta["init_seconds"] = round(time.monotonic() - t0, 3)
    meta["init_rc"] = rc_init
    print(f"[toolkit] init-statements rc={rc_init} in {meta['init_seconds']}s", flush=True)
    if rc_init != 0:
        write_json(work / "receipts" / "toolkit_meta.json", meta)
        raise SystemExit(1)
    t1 = time.monotonic()
    sys.argv = ["toolkit", "--work-dir", str(toolwork), "verify-all", str(staging), "--include-untracked",
                "--files", f"{CONSUMER}.lean", "--out-dir", str(runs), "--json-out", str(out_json),
                "--timeout", os.environ.get("GATEB33_TIMEOUT", "5400")]
    rc = kit.main()
    meta.update(verify_seconds=round(time.monotonic() - t1, 3), verify_rc=rc, end_utc=now_utc())
    write_json(work / "receipts" / "toolkit_meta.json", meta)
    print(f"[toolkit] verify-all rc={rc} in {meta['verify_seconds']}s")
    if rc != 0:
        raise SystemExit(1)
    return json.loads(out_json.read_text())


def stage_kitstrict(ctx: Ctx) -> dict:
    """Strict pass in the toolkit environment: Module #96 and the consumer compiled again with
    `-DwarningAsError=true` against the toolkit's own archive objects and its verify-all build of the local
    prerequisites, then replayed with `leanchecker -v`. The objects must equal the verify-all objects."""
    work = ctx.need_work()
    lean_bin, _ = ctx.toolkit_config()
    checker = lean_bin.parent / "leanchecker"
    assert sha(lean_bin.read_bytes()) == LEAN_SHA and sha(checker.read_bytes()) == CHECKER_SHA
    tk = json.loads((work / "receipts" / "toolkit_verify_all.json").read_text())
    assert tk["failed"] == 0 and tk["passed"] == tk["total"]
    rows = {Path(r["file"]).stem: r for r in tk["results"]}
    build_lib = Path(rows[MODULE]["result_file"]).parent.parent.parent / "lib"
    assert (build_lib / f"{MODULE}.olean").is_file(), build_lib
    toolwork = work / "toolkit-work"
    out = {"time_utc": now_utc(), "rows": []}
    with tempfile.TemporaryDirectory(prefix="gateb33_kitstrict_", dir=work / "tmp") as td:
        td = Path(td)
        lib = td / "lib"
        lib.mkdir()
        env = lean_env(lean_bin, [lib, build_lib, toolwork / "lib", toolwork / "pinned-deps"])
        for name, rel in ((MODULE, MODULE_REL), (CONSUMER, CONSUMER_REL)):
            d = td / "src" / name
            d.mkdir(parents=True)
            f = d / f"{name}.lean"
            f.write_bytes(pin_blob(rel))
            rc, dt, log = run([str(lean_bin), "-j4", "-DwarningAsError=true", f"--root={d}", "-o",
                               str(lib / f"{name}.olean"), str(f)], d, env, 7200)
            clean = sanitize(log, d, td, work)
            w, e = count_diags(clean)
            row = {"module": name, "compile_exit": rc, "compile_seconds": dt, "warnings": w, "errors": e,
                   "flags": ["-DwarningAsError=true"], "log_sha256": sha(clean.encode()), "log_bytes": len(clean)}
            (work / "logs" / f"kitstrict_{name}.compile.log").write_text(clean + "\n")
            if rc == 0:
                ob = (lib / f"{name}.olean").read_bytes()
                row.update(olean_sha256=sha(ob), olean_bytes=len(ob),
                           equals_verify_all=sha(ob) == rows[name]["olean_sha256"])
                rrc, rdt, rlog = run([str(checker), "-v", name], d, env, 7200)
                rclean = sanitize(rlog, d, td, work)
                (work / "logs" / f"kitstrict_{name}.replay.log").write_text(rclean + "\n")
                row.update(replay_exit=rrc, replay_seconds=rdt, replay_tail=rclean[-300:])
            row["ok"] = rc == 0 and w == 0 and e == 0 and row.get("replay_exit") == 0 and row.get("equals_verify_all")
            out["rows"].append(row)
            print(f"[kitstrict] {name}: exit {rc} {dt}s w{w} e{e}; replay {row.get('replay_exit')} "
                  f"{row.get('replay_seconds')}s; olean {row.get('olean_sha256')} = verify-all {row.get('equals_verify_all')}",
                  flush=True)
            if rc != 0:
                print(clean[-3000:])
                break
    out["ok"] = len(out["rows"]) == 2 and all(r["ok"] for r in out["rows"])
    digest = write_json(work / "receipts" / "toolkit_strict.json", out)
    print(f"[kitstrict] {'OK' if out['ok'] else 'FAILED'}; receipt {digest}")
    if not out["ok"]:
        raise SystemExit(1)
    return out


# ------------------------------------------------------------------------------------------------- fresh

WARN_CONTROL = "theorem gateb33_warning_control (n : Nat) : True := trivial\n"


def sorry_warning_is_placeholder(log: str, source: bytes, name: str) -> bool:
    """An archive compile must emit exactly one diagnostic: the `sorry` warning of its `statement` theorem."""
    w, e = count_diags(log)
    hits = re.findall(r"(?m)^" + re.escape(name) + r"\.lean:(\d+):(\d+): warning: declaration uses [`']sorry[`']$", log)
    if (w, e) != (1, 0) or len(hits) != 1:
        return False
    line = int(hits[0][0])
    text = source.decode().splitlines()
    return 0 < line <= len(text) and re.match(r"\s*theorem\s+statement\b", text[line - 1]) is not None


def local_closure(extra: dict[str, bytes]) -> tuple[dict[str, bytes], dict[str, str], dict[str, list[str]]]:
    """Sources (pinned blobs / TAR members / extra consumers), kinds and the import graph."""
    tar_bytes = (REPO / TAR_REL).read_bytes()
    assert sha(tar_bytes) == TAR_SHA
    members, _ = tar_members(tar_bytes)
    arch = {Path(n).stem: d for n, d in members.items() if n.endswith(".lean")}
    assert len(arch) == 41
    local = {Path(p).stem: p for p in git("ls-tree", "-r", "--name-only", PIN, "--", "attacks/lean_direct").split()
             if p.endswith(".lean")}
    sources, kinds, graph = {}, {}, {}
    todo = [MODULE]
    while todo:
        n = todo.pop()
        if n in sources:
            continue
        if n in arch:
            sources[n], kinds[n] = arch[n], "archive"
        else:
            sources[n], kinds[n] = pin_blob(local[n]), "local"
        deps = [i for i in imports_of(sources[n].decode()) if i in arch or i in local]
        graph[n] = deps
        todo.extend(deps)
    for name, data in extra.items():
        sources[name] = data
        kinds[name] = "consumer"
        graph[name] = [i for i in imports_of(data.decode()) if i in sources]
        assert all(i in sources for i in imports_of(data.decode()) if not i.startswith(("Mathlib", "Lean"))), name
    return sources, kinds, graph


def stage_fresh(ctx: Ctx, jobs: int = 3, threads: int = 4) -> dict:
    work = ctx.need_work()
    lean_bin, cache_lib = ctx.toolkit_config()
    checker = lean_bin.parent / "leanchecker"
    assert sha(lean_bin.read_bytes()) == LEAN_SHA and sha(checker.read_bytes()) == CHECKER_SHA
    attempts = sorted(work.glob("receipts/fresh_attempt_*.json"))
    attempt = len(attempts) + 1
    extra = {CONSUMER: pin_blob(CONSUMER_REL)}
    if os.environ.get("GATEB33_FRESH_WITH_AUDITOR_CONSUMER") == "1":
        extra[AUDITOR_CONSUMER] = AUDITOR_CONSUMER_LEAN.encode()
    sources, kinds, graph = local_closure(extra)
    order = list(TopologicalSorter(graph).static_order())
    rows: dict[str, dict] = {}
    lock = threading.Lock()
    started = now_utc()
    t_all = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="gateb33_fresh_", dir=work / "tmp") as td:
        td = Path(td)
        src, lib, deps = td / "src", td / "lib", td / "deps"
        src.mkdir()
        lib.mkdir()
        linked = link_official_deps(cache_lib, deps)
        env = lean_env(lean_bin, [lib, deps])
        # control: the warning-as-error flag must turn a warning into a failing compile
        ctl = td / "control"
        ctl.mkdir()
        (ctl / "GateB33WarnControl.lean").write_text(WARN_CONTROL)
        rc_plain, _, log_plain = run([str(lean_bin), str(ctl / "GateB33WarnControl.lean")], ctl, env, 300)
        rc_strict, _, log_strict = run([str(lean_bin), "-DwarningAsError=true", str(ctl / "GateB33WarnControl.lean")],
                                       ctl, env, 300)
        control = {"plain_rc": rc_plain, "plain_diags": count_diags(log_plain), "strict_rc": rc_strict,
                   "strict_diags": count_diags(log_strict)}
        control["ok"] = rc_plain == 0 and count_diags(log_plain) == (1, 0) and rc_strict == 1 and count_diags(log_strict)[1] == 1
        print(f"[fresh] warningAsError control: {control}", flush=True)
        if not control["ok"]:
            raise SystemExit("warningAsError control failed")

        def build(name: str) -> dict:
            kind = kinds[name]
            d = src / name
            d.mkdir()
            f = d / f"{name}.lean"
            f.write_bytes(sources[name])
            flags = [] if kind == "archive" else ["-DwarningAsError=true"]
            argv = [str(lean_bin), f"-j{threads}", *flags, f"--root={d}", "-o", str(lib / f"{name}.olean"), str(f)]
            t_start = now_utc()
            rc, dt, log = run(argv, d, env, 7200)
            clean = sanitize(log, d, td)
            w, e = count_diags(clean)
            row = {"module": name, "kind": kind, "source_sha256": sha(sources[name]), "source_bytes": len(sources[name]),
                   "source_lines": sources[name].count(b"\n"), "flags": flags, "compile_exit": rc,
                   "compile_seconds": dt, "warnings": w, "errors": e, "compile_started_utc": t_start,
                   "compile_log_sha256": sha(clean.encode())}
            (work / "logs" / f"fresh_a{attempt}_{name}.compile.log").write_text(clean + "\n")
            if rc == 0:
                ob = (lib / f"{name}.olean").read_bytes()
                row.update(olean_sha256=sha(ob), olean_bytes=len(ob))
                if kind == "archive":
                    row["sorry_warning_only"] = sorry_warning_is_placeholder(clean, sources[name], name)
                else:
                    rrc, rdt, rlog = run([str(checker), "-v", name], d, env, 7200)
                    rclean = sanitize(rlog, d, td)
                    (work / "logs" / f"fresh_a{attempt}_{name}.replay.log").write_text(rclean + "\n")
                    row.update(replay_exit=rrc, replay_seconds=rdt, replay_log_sha256=sha(rclean.encode()),
                               replay_tail=rclean[-300:])
            print(f"[fresh] {kind:8} {name}: exit {rc} {dt}s w{w} e{e} replay {row.get('replay_exit')} "
                  f"{row.get('replay_seconds')}s olean {row.get('olean_sha256', '-')[:16]}", flush=True)
            if rc != 0:
                print(clean[-4000:], flush=True)
            return row

        pending = dict(graph)
        done: set[str] = set()
        failed: set[str] = set()
        futures = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            while pending or futures:
                ready = [n for n, ds in pending.items() if all(x in done for x in ds)]
                blocked = [n for n, ds in pending.items() if any(x in failed for x in ds)]
                for n in blocked:
                    rows[n] = {"module": n, "kind": kinds[n], "blocked": True}
                    failed.add(n)
                    pending.pop(n)
                for n in sorted(ready, key=lambda x: (kinds[x] != "archive", x)):
                    futures[pool.submit(build, n)] = n
                    pending.pop(n)
                if not futures:
                    break
                finished, _ = concurrent.futures.wait(futures, return_when=concurrent.futures.FIRST_COMPLETED)
                for fut in finished:
                    n = futures.pop(fut)
                    row = fut.result()
                    with lock:
                        rows[n] = row
                    ok = row["compile_exit"] == 0 and (
                        row.get("sorry_warning_only") if row["kind"] == "archive"
                        else (row["warnings"] == 0 and row["errors"] == 0 and row.get("replay_exit") == 0))
                    (done if ok else failed).add(n)
        keep = work / "fresh-lib" / f"attempt-{attempt}"
        keep.mkdir(parents=True, exist_ok=False)
        for p in sorted(lib.iterdir()):
            shutil.copy2(p, keep / p.name)
    total = round(time.monotonic() - t_all, 3)
    summary = {"attempt": attempt, "started_utc": started, "ended_utc": now_utc(), "wall_seconds": total,
               "jobs": jobs, "threads_per_compile": threads, "order": order, "rows": [rows[n] for n in order if n in rows],
               "warning_control": control, "official_dep_entries": len(linked),
               "lean_sha256": LEAN_SHA, "leanchecker_sha256": CHECKER_SHA, "kept_objects": str(keep.relative_to(work)),
               "failed": sorted(failed)}
    for name, ref in CERTIFIED_OBJECTS.items():
        if name in rows and rows[name].get("olean_sha256"):
            rows[name]["equals_certified_audit32"] = rows[name]["olean_sha256"] == ref
    for name, ref in AUTHOR_OBJECTS.items():
        if name in rows and rows[name].get("olean_sha256"):
            rows[name]["equals_author_report"] = rows[name]["olean_sha256"] == ref
    digest = write_json(work / "receipts" / f"fresh_attempt_{attempt}.json", summary)
    print(f"[fresh] attempt {attempt}: wall {total}s, failed {sorted(failed)}; receipt {digest}")
    if failed:
        raise SystemExit(1)
    return summary




# ------------------------------------------------------------------------------------------- durable lib

def verified_fresh_lib(ctx: Ctx) -> tuple[Path, int, dict]:
    """Newest successful fresh attempt; every kept object is re-hashed against its receipt row."""
    work = ctx.need_work()
    attempts = sorted((work / "fresh-lib").glob("attempt-*"), key=lambda p: int(p.name.split("-")[1]))
    for keep in reversed(attempts):
        n = int(keep.name.split("-")[1])
        rec_path = work / "receipts" / f"fresh_attempt_{n}.json"
        if not rec_path.is_file():
            continue
        rec = json.loads(rec_path.read_text())
        if rec.get("failed") != []:
            continue
        for row in rec["rows"]:
            data = (keep / f"{row['module']}.olean").read_bytes()
            if sha(data) != row["olean_sha256"]:
                raise SystemExit(f"kept object {row['module']} of attempt {n} differs from its receipt")
        return keep, n, rec
    raise SystemExit("no successful fresh attempt; run --stage fresh first")


# ------------------------------------------------------------------------------------------------ walker

def archive_names() -> list[str]:
    members, _ = tar_members((REPO / TAR_REL).read_bytes())
    return sorted(Path(n).stem for n in members if n.endswith(".lean"))


def walker_source(target: str, reference: str) -> str:
    return (WALKER_LEAN.replace("ARCHIVE_MODULE_NAMES", ", ".join("`" + a for a in archive_names()))
            .replace("AUDIT_HEARTBEATS", str(WALKER_HEARTBEATS))
            .replace("TARGET_MODULE", target).replace("REFERENCE_MODULE", reference))


def run_walker(ctx: Ctx, libs: list[Path], target: str, reference: str) -> dict:
    lean_bin, cache_lib = ctx.toolkit_config()
    work = ctx.need_work()
    with tempfile.TemporaryDirectory(prefix="gateb33_walk_", dir=work / "tmp") as td:
        td = Path(td)
        link_official_deps(cache_lib, td / "deps")
        src = walker_source(target, reference)
        (td / "GateB33Walk.lean").write_text(src, encoding="utf-8")
        rc, dt, log = run([str(lean_bin), "-j4", "GateB33Walk.lean"], td, lean_env(lean_bin, [*libs, td / "deps"]), 7200)
        log = sanitize(log, td, *libs)
    reports = [json.loads(l[len("GATEB33_WALK "):]) for l in log.splitlines() if l.startswith("GATEB33_WALK ")]
    decls = [l.split("\t")[1:] for l in log.splitlines() if l.startswith("DECL\t")]
    diags = [l for l in log.splitlines() if re.search(r": (error|warning):", l)]
    return {"rc": rc, "seconds": dt, "report": reports[0] if len(reports) == 1 else None, "decls": decls,
            "diagnostics": diags, "walker_sha256": sha(src.encode()), "log_tail": log[-3000:] if rc else ""}


def _axiom_list(text: str) -> list[str]:
    text = text.strip()
    assert text.startswith("[") and text.endswith("]"), text
    return [a.strip() for a in text[1:-1].split(",") if a.strip()]


def walker_problems(r: dict | None, decls: list[list[str]]) -> list[str]:
    """Every violation class the walker can expose; an empty list is a pass."""
    if r is None:
        return ["no-walker-report"]
    p: list[str] = []
    if not r.get("header_table_agrees"):
        p.append("header-table-disagrees")
    if not r.get("header_table_self_consistent"):
        p.append("header-table-inconsistent")
    for k in ("closureA_unresolved", "closureB_unresolved"):
        if r.get(k):
            p.append(f"unresolved:{k}:{r[k]}")
    for k in ("closureA_axioms", "closureB_axioms", "safe_closure_axioms"):
        bad = sorted(set(r.get(k, [])) - set(STANDARD_AXIOMS))
        if bad:
            p.append(f"nonstandard-axiom:{k}:{','.join(bad)}")
    for k in ("closureA_forbidden", "closureB_forbidden"):
        if r.get(k):
            p.append(f"forbidden:{k}:{','.join(r[k])}")
    for k, label in (("closure_archive_statements", "archive-statement"), ("closure_any_statement_named", "statement-named"),
                     ("closure_native_names", "native"), ("flagged", "flagged"),
                     ("non_safe_in_safe_closure", "non-safe-in-safe-closure"),
                     ("archive_namespace_bad", "archive-namespace"), ("walker_vs_collect_mismatches", "collect-mismatch"),
                     ("failed_controls", "placeholder-control-failed"), ("arrow_hits", "arrow"),
                     ("arrow_undecided", "arrow-undecided")):
        if r.get(k):
            p.append(f"{label}:{'; '.join(map(str, r[k]))}")
    for x in r.get("non_safe_referrers", []):
        if not x.get("all_referrers_non_safe"):
            p.append(f"safe-referrer:{x['constant']}")
    if len(r.get("controls", [])) != len(r.get("archive_modules_imported", [])):
        p.append("controls-missing")
    if len(decls) != r.get("owned"):
        p.append(f"decl-lines:{len(decls)}/{r.get('owned')}")
    bad_decls = [d[0] for d in decls if set(_axiom_list(d[3])) - set(STANDARD_AXIOMS)]
    if bad_decls:
        p.append(f"declaration-axioms:{len(bad_decls)}:{','.join(bad_decls[:12])}")
    return p


# expected walker figures (the report quotes them; `receipts` re-checks the durable receipts)
WALK_EXPECT: dict = {
    MODULE: {"owned": 1025, "theorem_constants": 721, "public_theorems": 244, "closure": 87_145, "safe_roots": 1021,
             "safe_closure": 87_141, "non_safe": 4, "archive_namespace": 7, "controls": 11, "arrow_patterns": 2112,
             "arrow_comparisons": 1_522_752, "type_mentions": 139},
    CONSUMER: {"owned": 780, "theorem_constants": 775, "public_theorems": 467, "closure": 87_881, "safe_roots": 780,
               "safe_closure": 87_881, "non_safe": 0, "archive_namespace": 0, "controls": 11, "arrow_patterns": 2112,
               "arrow_comparisons": 1_636_800, "restatements": 755,
               "levels": {"alpha-equivalent": 750, "reducible-defeq": 4, "universe-arity-differs": 1},
               "reference_public": 244, "reference_covered": 244,
               "uncovered": {"generated": 0, "structure_fields": 0, "other": []},
               "not_alpha": ["Wave19.M96.Analytic.CyclicDual.check_cyclic_mass",
                             "Wave19.M96.Analytic.CyclicDual.check_fourier_deficit",
                             "Wave19.M96.Analytic.CyclicDual.check_identity_expansion",
                             "Wave19.M96.Analytic.check_cyclic_inversion", "Wave19.M96.Consumer.orientation_rank_four"]},
}
AUTHOR_WALK = {MODULE: {"owned": 1025, "theorem_constants": 721, "closure": 87_145},
               CONSUMER: {"owned": 780, "theorem_constants": 775, "closure": 87_881}}


def classify_uncovered(names: list[str], structures: list[str]) -> dict:
    """Kernel-public theorems of the reference module that no consumer theorem restates: generated lemmas,
    Prop fields of the module's structures (the walker lists the structures) and the rest."""
    gen = [n for n in names if re.search(r"\.(mk\.inj|mk\.injEq|mk\.sizeOf_spec|eq_def|eq_\d+|congr_simp|ext|ext_iff)$", n)]
    fields = [n for n in names if n not in gen
              and any(n.startswith(s + ".") and "." not in n[len(s) + 1:] for s in structures)]
    rest = sorted(n for n in names if n not in gen and n not in fields)
    return {"generated": len(gen), "structure_fields": len(fields), "other": rest}


def walk_figures(r: dict) -> dict:
    f = {"owned": r["owned"], "theorem_constants": r["theorem_constants"], "public_theorems": len(r["public_theorems"]),
         "closure": r["closureA_size"], "safe_roots": r["safe_roots"], "safe_closure": r["safe_closure_size"],
         "non_safe": len(r["non_safe"]), "archive_namespace": len(r["owned_in_archive_namespace"]),
         "controls": len(r["controls"]), "arrow_patterns": r["arrow_patterns"], "arrow_comparisons": r["arrow_comparisons"]}
    if r["reference"] != r["module"]:
        f.update(restatements=len(r["restatements"]), levels=r["restatement_levels"],
                 reference_public=r["reference_public_theorems"], reference_covered=r["reference_public_covered"],
                 uncovered=classify_uncovered(r["reference_public_uncovered"], r.get("reference_structures", [])),
                 restated_twice=sorted({x["reference"] for x in r["restatements"]
                                        if sum(y["reference"] == x["reference"] for y in r["restatements"]) > 1}),
                 not_alpha=sorted(x["consumer"] for x in r["restatements"] if x["level"] != "alpha-equivalent"))
    else:
        f["type_mentions"] = len(r["type_mentions"])
    return f


def stage_walker(ctx: Ctx) -> dict:
    work = ctx.need_work()
    lib, attempt, _ = verified_fresh_lib(ctx)
    out = {}
    for target, reference in ((MODULE, MODULE), (CONSUMER, MODULE)):
        res = run_walker(ctx, [lib], target, reference)
        r = res["report"]
        problems = walker_problems(r, res["decls"])
        figures = walk_figures(r) if r else {}
        expected = WALK_EXPECT[target]
        drift = {k: (figures.get(k), v) for k, v in expected.items() if figures.get(k) != v}
        author = {k: figures.get(k) == v for k, v in AUTHOR_WALK[target].items()}
        if r and r["closureA_size"] != r["closureB_size"]:
            problems.append("closure-A-B-differ")
        decl_text = "".join("\t".join(d) + "\n" for d in res["decls"])
        (work / "logs" / f"walker_{target}.decl.tsv").write_text(decl_text)
        rec = {"target": target, "reference": reference, "fresh_attempt": attempt, "exit": res["rc"],
               "seconds": res["seconds"], "walker_sha256": res["walker_sha256"], "diagnostics": res["diagnostics"],
               "problems": problems, "figures": figures, "expected_drift": drift, "author_agreement": author,
               "decl_lines_sha256": sha(decl_text.encode()), "report": r, "time_utc": now_utc()}
        rec["ok"] = res["rc"] == 0 and not res["diagnostics"] and not problems and not drift and all(author.values())
        digest = write_json(work / "receipts" / f"walker_{target}.json", rec)
        print(f"[walker] {target}: exit {res['rc']} in {res['seconds']}s; owned {figures.get('owned')}, theorems "
              f"{figures.get('theorem_constants')}, closure {figures.get('closure')}, axioms {r and r['closureA_axioms']}; "
              f"problems {problems}; drift {drift}; receipt {digest}")
        if res["rc"] != 0:
            print(res["log_tail"])
        out[target] = rec
    if not all(v["ok"] for v in out.values()):
        raise SystemExit(1)
    return out


# ---------------------------------------------------------------------------------------------- controls

CONTROL_MODULES = [
    ("GateB33CtlClean", "theorem gateb33_clean (p : Prop) : p ∨ ¬p := Classical.em p\n", []),
    ("GateB33CtlSorry", "theorem gateb33_bad_sorry : (1 : Nat) = 2 := sorry\n",
     [r"^forbidden:closureA_forbidden:.*\bsorryAx\b", r"^nonstandard-axiom:closureA_axioms:.*\bsorryAx\b",
      r"^declaration-axioms:"]),
    # `sorry` hidden in a private theorem and in the compiler-generated equation lemma `eq_def` of a public
    # well-founded definition. Lean 4.34.1 does not abstract a sorry-carrying proof into `_proof_N` (probe:
    # `⟨1, by exact sorry⟩` stores no `_proof_1`, `⟨2, by decide⟩` does), so the generated carrier is `eq_def`
    ("GateB33CtlPrivate",
     "private theorem gateb33_private_sorry : (1 : Nat) = 2 := sorry\n\n"
     "def gateb33_generated : Nat → Nat\n  | 0 => 0\n  | n + 1 => gateb33_generated (n + 1)\ndecreasing_by sorry\n\n"
     "theorem gateb33_public_clean : True := trivial\n",
     [r"^forbidden:closureA_forbidden:.*\bsorryAx\b", r"^declaration-axioms:[0-9]+:.*gateb33_private_sorry",
      r"^declaration-axioms:[0-9]+:.*\bgateb33_generated\.eq_def\b"]),
    ("GateB33CtlAxiom",
     "axiom gateb33_bad_axiom : (1 : Nat) = 2\n\ntheorem gateb33_bad_axiom_use : (1 : Nat) = 2 := gateb33_bad_axiom\n",
     [r"^nonstandard-axiom:closureA_axioms:.*\bgateb33_bad_axiom\b", r"^flagged:.*axiom gateb33_bad_axiom\b"]),
    # Lean 4.34.1 compiles `native_decide` to a dedicated auxiliary axiom `<theorem>._native.native_decide.ax_*`.
    # `Lean.ofReduceBool` is deprecated there and the elaborator cannot unfold the opaque `Lean.reduceBool`, so
    # `Lean.ofReduceBool _ _ rfl` no longer elaborates; the axiom is planted through a hypothesis instead
    ("GateB33CtlNative",
     "theorem gateb33_bad_native : 2 ^ 10 = 1024 := by native_decide\n\n"
     "theorem gateb33_bad_reduce (h : Lean.reduceBool (2 ^ 10 == 1024) = true) : (2 ^ 10 == 1024) = true :=\n"
     "  Lean.ofReduceBool _ _ h\n",
     [r"^nonstandard-axiom:closureA_axioms:.*\bgateb33_bad_native\._native\.native_decide\.ax_",
      r"^native:.*native_decide", r"^flagged:.*axiom gateb33_bad_native\._native",
      r"^forbidden:closureA_forbidden:.*\b(Lean\.ofReduceBool|Lean\.trustCompiler)\b"]),
    # the three archives that Module #96 adds to the closure: Erdős–Szemerédi, Uniform Mordell, Artin
    ("GateB33CtlStatement",
     "import ErdosSzemeredi\nimport UniformMordellCount\nimport ArtinHolomorphy\n\n"
     "theorem gateb33_bad_statement : ErdosSzemeredi.Statement := ErdosSzemeredi.statement\n\n"
     "theorem gateb33_bad_arrow : UniformMordellCount.Statement → ErdosSzemeredi.Statement :=\n"
     "  fun _ => ErdosSzemeredi.statement\n\n"
     "theorem gateb33_bad_artin : ArtinHolomorphy.Statement := ArtinHolomorphy.statement\n\n"
     "theorem ErdosSzemeredi.gateb33_planted : True := trivial\n",
     [r"^archive-statement:.*\bErdosSzemeredi\.statement\b", r"^archive-statement:.*\bArtinHolomorphy\.statement\b",
      r"^arrow:.*\bgateb33_bad_arrow\b", r"^arrow:.*\bgateb33_bad_statement : ErdosSzemeredi\.Statement\b",
      r"^archive-namespace:.*\bgateb33_planted\b", r"^forbidden:closureA_forbidden:.*\bsorryAx\b"]),
    ("GateB33CtlCompiler",
     "unsafe def gateb33_unsafe_impl (n : Nat) : Nat := n\n\n"
     "@[implemented_by gateb33_unsafe_impl]\ndef gateb33_impl (n : Nat) : Nat := n + 1\n\n"
     "partial def gateb33_loop (n : Nat) : Nat := gateb33_loop (n + 1)\n\n"
     "theorem gateb33_impl_use : gateb33_impl 0 = 1 := rfl\n",
     [r"^flagged:.*\bimplemented_by gateb33_impl\b", r"^flagged:.*\bunsafe gateb33_unsafe_impl\b",
      r"^flagged:.*\bgateb33_loop\b"]),
]


def stage_controls(ctx: Ctx) -> dict:
    """The embedded walker on auditor-written modules: the clean one must pass, each bad one must be caught."""
    work = ctx.need_work()
    lean_bin, cache_lib = ctx.toolkit_config()
    lib, attempt, _ = verified_fresh_lib(ctx)
    rows = []
    with tempfile.TemporaryDirectory(prefix="gateb33_ctl_", dir=work / "tmp") as td:
        td = Path(td)
        link_official_deps(cache_lib, td / "deps")
        (td / "lib").mkdir()
        env = lean_env(lean_bin, [td / "lib", lib, td / "deps"])
        for name, source, expect in CONTROL_MODULES:
            d = td / "src" / name
            d.mkdir(parents=True)
            (d / f"{name}.lean").write_text(source, encoding="utf-8")
            rc, dt, log = run([str(lean_bin), f"--root={d}", "-o", str(td / "lib" / f"{name}.olean"), str(d / f"{name}.lean")],
                              d, env, 1800)
            row = {"control": name, "source_sha256": sha(source.encode()), "compile_exit": rc, "compile_seconds": dt,
                   "compile_diagnostics": count_diags(sanitize(log, td))}
            if rc == 0:
                res = run_walker(ctx, [td / "lib", lib], name, name)
                problems = walker_problems(res["report"], res["decls"])
                missing = [e for e in expect if not any(re.search(e, q) for q in problems)]
                row.update(walker_exit=res["rc"], walker_seconds=res["seconds"], problems=problems, expected=expect,
                           missing=missing, ok=res["rc"] == 0 and (problems == [] if not expect else (problems and not missing)))
            else:
                row.update(ok=False, log_tail=sanitize(log, td)[-1500:])
            rows.append(row)
            print(f"[controls] {name}: compile {rc} {row['compile_diagnostics']}; walker {row.get('walker_exit')} "
                  f"{row.get('walker_seconds')}s; problems {row.get('problems')}; missing {row.get('missing')}; ok {row['ok']}",
                  flush=True)
    rec = {"fresh_attempt": attempt, "rows": rows, "ok": all(r["ok"] for r in rows), "time_utc": now_utc()}
    digest = write_json(work / "receipts" / "controls.json", rec)
    print(f"[controls] {sum(r['ok'] for r in rows)}/{len(rows)} controls behave as expected; receipt {digest}")
    if not rec["ok"]:
        raise SystemExit(1)
    return rec


# ---------------------------------------------------------------------------------------------- consumer

CONSUMER_EXPECT = {"GATEB33-LITERAL-OK": 39, "GATEB33-LITERAL-REJECT-OK": 5, "GATEB33-NO-STORED-PROOF-OK": 44,
                   "GATEB33-STORED-PROOF-FOUND-OK": 4}


def stage_consumer(ctx: Ctx) -> dict:
    work = ctx.need_work()
    lean_bin, cache_lib = ctx.toolkit_config()
    checker = lean_bin.parent / "leanchecker"
    lib, attempt, _ = verified_fresh_lib(ctx)
    with tempfile.TemporaryDirectory(prefix="gateb33_cons_", dir=work / "tmp") as td:
        td = Path(td)
        link_official_deps(cache_lib, td / "deps")
        (td / "lib").mkdir()
        f = td / f"{AUDITOR_CONSUMER}.lean"
        f.write_text(AUDITOR_CONSUMER_LEAN, encoding="utf-8")
        env = lean_env(lean_bin, [td / "lib", lib, td / "deps"])
        rc, dt, log = run([str(lean_bin), "-j4", "-DwarningAsError=true", f"--root={td}", "-o",
                           str(td / "lib" / f"{AUDITOR_CONSUMER}.olean"), str(f)], td, env, 3600)
        log = sanitize(log, td, lib)
        w, e = count_diags(log)
        row = {"consumer": AUDITOR_CONSUMER, "source_sha256": sha(AUDITOR_CONSUMER_LEAN.encode()),
               "source_bytes": len(AUDITOR_CONSUMER_LEAN.encode()), "fresh_attempt": attempt, "compile_exit": rc,
               "compile_seconds": dt, "warnings": w, "errors": e,
               "counts": {k: len(re.findall(re.escape(k) + r"\b", log)) for k in CONSUMER_EXPECT},
               "examples": len(re.findall(r"(?m)^example\b", AUDITOR_CONSUMER_LEAN))}
        (work / "logs" / f"{AUDITOR_CONSUMER}.compile.log").write_text(log + "\n")
        if rc == 0:
            row["olean_sha256"] = sha((td / "lib" / f"{AUDITOR_CONSUMER}.olean").read_bytes())
            rrc, rdt, rlog = run([str(checker), "-v", AUDITOR_CONSUMER], td, env, 3600)
            row.update(replay_exit=rrc, replay_seconds=rdt, replay_tail=sanitize(rlog, td, lib)[-200:])
    row["ok"] = (rc == 0 and w == 0 and e == 0 and row.get("replay_exit") == 0 and row["counts"] == CONSUMER_EXPECT)
    row["time_utc"] = now_utc()
    digest = write_json(work / "receipts" / "auditor_consumer.json", row)
    print(f"[consumer] {AUDITOR_CONSUMER}: exit {rc} in {dt}s, w{w} e{e}, replay {row.get('replay_exit')} "
          f"{row.get('replay_seconds')}s; {row['counts']}; examples {row['examples']}; receipt {digest}")
    if not row["ok"]:
        print(log[-4000:])
        raise SystemExit(1)
    return row


# ------------------------------------------------------------------------------------------ finite groups
# Independent recomputation for Block 1. The A5 and SL(2,5) element lists and class tags are decoded from the
# module's own encodings in the pinned source text; the genuine character tables are computed from scratch
# (Burnside-Dixon: common eigenvectors of the class-multiplication matrices, SymPy); the induced-character
# columns are recomputed from every subgroup and every linear character (Frobenius reciprocity); cone
# membership is decided by an exact rational Phase-I simplex (Bland's rule).

def lean_array(text: str, name: str) -> list[int]:
    m = re.search(r"private def " + re.escape(name) + r" : Array Nat := #\[(.*?)\]", text, re.S)
    assert m, name
    return [int(x) for x in re.findall(r"\d+", m.group(1))]


def lean_block(text: str, header: str) -> str:
    """Text of a top-level definition: from its header to the next blank line."""
    i = text.index(header)
    j = text.find("\n\n", i)
    return text[i:j]


def golden_table(block: str) -> list[list[tuple[int, int]]]:
    body = block.split(":=", 1)[1]
    rows = re.findall(r"!\[([^\[\]]*)\]", body)
    out = []
    for r in rows:
        entries = []
        for tok in re.findall(r"⟨\s*-?\d+\s*,\s*-?\d+\s*⟩|-?\d+", r):
            if tok.startswith("⟨"):
                a, b = re.findall(r"-?\d+", tok)
                entries.append((int(a), int(b)))
            else:
                entries.append((int(tok), 0))
        out.append(entries)
    return out


def ints_after(block: str) -> list[int]:
    return [int(x) for x in re.findall(r"-?\d+", block.split(":=", 1)[1])]


def linear_rows(block: str, n: int) -> tuple[list[tuple[int, ...]], bool]:
    """Coefficient vectors of the conjuncts `0 ≤ Σ c * w i`; also whether `w 0 = 0` is a conjunct."""
    body = block.split(":=", 1)[1]
    rows = []
    for conj in re.findall(r"0 ≤ ([^∧]+)", body):
        v = [0] * n
        for coef, idx in re.findall(r"(?:(\d+)\s*\*\s*)?w (\d+)", conj):
            v[int(idx)] += int(coef or 1)
        rows.append(tuple(v))
    return rows, ("w 0 = 0" in body)


def digit(p: int, j: int) -> int:
    return (p // 5**j) % 5


def a5_elements(text: str) -> tuple[list[tuple[int, ...]], list[int], list[int]]:
    words, tags, heads = lean_array(text, "swapWords"), lean_array(text, "a5Tags"), lean_array(text, "a5Heads")
    assert len(words) == 60 and len(tags) == 60 and len(heads) == 5

    def swap(a: int, b: int) -> tuple[int, ...]:
        p = list(range(5))
        p[a], p[b] = b, a
        return tuple(p)

    def mul(f, g):  # Equiv.Perm multiplication: (f * g) x = f (g x)
        return tuple(f[g[x]] for x in range(5))
    elems = []
    for w in words:
        s = [swap(digit(w, 2 * j), digit(w, 2 * j + 1)) for j in range(4)]
        elems.append(mul(mul(mul(s[0], s[1]), s[2]), s[3]))
    return elems, tags, heads


def sl_elements(text: str) -> tuple[list[tuple[int, ...]], list[int], list[int]]:
    codes, tags, heads = lean_array(text, "slCodes"), lean_array(text, "slTags"), lean_array(text, "slHeads")
    assert len(codes) == 120 and len(tags) == 120 and len(heads) == 9
    return [tuple(digit(v, j) for j in range(4)) for v in codes], tags, heads


def perm_mul(f, g):
    return tuple(f[g[x]] for x in range(len(f)))


def mat_mul(a, b):  # 2x2 over Z/5, row-major (a00, a01, a10, a11)
    return ((a[0] * b[0] + a[1] * b[2]) % 5, (a[0] * b[1] + a[1] * b[3]) % 5,
            (a[2] * b[0] + a[3] * b[2]) % 5, (a[2] * b[1] + a[3] * b[3]) % 5)


class Group:
    def __init__(self, elems, mul):
        self.elems = list(elems)
        self.index = {g: i for i, g in enumerate(self.elems)}
        n = len(self.elems)
        self.table = [[self.index[mul(a, b)] for b in self.elems] for a in self.elems]
        self.e = next(i for i in range(n) if all(self.table[i][j] == j for j in range(n)))
        self.inv = [next(j for j in range(n) if self.table[i][j] == self.e) for i in range(n)]
        self.n = n

    def classes(self) -> list[list[int]]:
        seen, out = set(), []
        for g in range(self.n):
            if g in seen:
                continue
            cl = sorted({self.table[self.table[h][g]][self.inv[h]] for h in range(self.n)})
            seen.update(cl)
            out.append(cl)
        return out

    def closure(self, gens) -> frozenset:
        s = {self.e}
        frontier = [self.e]
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.table[x][g]
                    if y not in s:
                        s.add(y)
                        new.append(y)
            frontier = new
        return frozenset(s)

    def subgroups(self) -> list[frozenset]:
        """All subgroups generated by at most two elements (every subgroup of A5 and of SL(2,5) is)."""
        subs = set()
        for a in range(self.n):
            for b in range(a, self.n):
                subs.add(self.closure([a, b]))
        return sorted(subs, key=lambda h: (len(h), sorted(h)))


def char_table(G: "Group", sp):
    """Burnside-Dixon: common eigenvectors of the class-multiplication matrices give the central characters."""
    cls = G.classes()
    k = len(cls)
    where = {g: i for i, c in enumerate(cls) for g in c}
    reps = [c[0] for c in cls]
    a = [[[0] * k for _ in range(k)] for _ in range(k)]  # a[i][j][l] = #{(x, y) in C_i x C_j : x y = rep_l}
    for l, z in enumerate(reps):
        for x in range(G.n):
            y = G.table[G.inv[x]][z]
            a[where[x]][where[y]][l] += 1
    sizes = [len(c) for c in cls]
    for seed in range(1, 40):  # deterministic search for a combination with simple eigenvalues
        M = sp.zeros(k, k)
        for i in range(k):
            coef = (seed * (i * i + 3 * i + 7)) % 23 + 1
            for j in range(k):
                for l in range(k):
                    M[j, l] += coef * a[i][j][l]
        if sp.degree(sp.gcd(M.charpoly().as_expr(), sp.diff(M.charpoly().as_expr()))) == 0:
            break
    else:
        raise AssertionError("no class-algebra combination with simple eigenvalues")
    chars = []
    for val, mult, vecs in M.eigenvects():
        assert mult == 1 and len(vecs) == 1, "generic combination must have simple eigenvalues"
        v = vecs[0]
        idx = next(i for i, c in enumerate(cls) if G.e in c)
        v = v / v[idx]
        deg2 = sp.nsimplify(sp.simplify(G.n / sum(sp.simplify(v[i] * sp.conjugate(v[i])) / sizes[i] for i in range(k))))
        deg = sp.sqrt(deg2)
        chars.append([sp.simplify(deg * v[i] / sizes[i]) for i in range(k)])
    return cls, chars


def golden_value(sp, ab):
    a, b = ab
    return sp.Integer(a) + sp.Integer(b) * (1 + sp.sqrt(5)) / 2


def feasible(cols: list[tuple[int, ...]], v: tuple[int, ...]) -> bool:
    """Exact Phase-I simplex (Bland's rule): is v a nonnegative combination of the columns?"""
    m, n = len(v), len(cols)
    rows = []
    for i in range(m):
        r = [Fraction(c[i]) for c in cols]
        b = Fraction(v[i])
        if b < 0:
            r, b = [-x for x in r], -b
        rows.append(r + [Fraction(int(i == j)) for j in range(m)] + [b])
    basis = [n + i for i in range(m)]
    width = n + m
    obj = [Fraction(0)] * (width + 1)
    for r in rows:  # minimise the sum of the artificials: reduced costs
        for j in range(width + 1):
            obj[j] -= r[j]
    for i in range(m):
        obj[n + i] += 1
    while True:
        enter = next((j for j in range(width) if obj[j] < 0), None)
        if enter is None:
            break
        ratios = [(rows[i][-1] / rows[i][enter], basis[i], i) for i in range(m) if rows[i][enter] > 0]
        if not ratios:
            return True  # cannot happen: the Phase-I objective is bounded below by zero
        _, _, leave = min(ratios)
        piv = rows[leave][enter]
        rows[leave] = [x / piv for x in rows[leave]]
        for i in range(m):
            if i != leave and rows[i][enter] != 0:
                f = rows[i][enter]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[leave])]
        f = obj[enter]
        obj = [a - f * b for a, b in zip(obj, rows[leave])]
        basis[leave] = enter
    return obj[-1] == 0


def linear_characters(G: "Group", H: frozenset):
    hs = sorted(H)
    gens = next([x, y] for x in hs for y in hs if G.closure([x, y]) == H)
    comm = {G.table[G.table[G.inv[x]][G.inv[y]]][G.table[x][y]] for x in hs for y in hs}
    D = G.closure(sorted(comm))
    m = len(H) // len(D)
    out = []
    for s, t in itertools.product(range(m), repeat=2):
        lam = {G.e: 0}
        frontier, ok = [G.e], True
        while frontier and ok:
            new = []
            for x in frontier:
                for g, k in zip(gens, (s, t)):
                    y = G.table[x][g]
                    val = (lam[x] + k) % m
                    if y in lam:
                        if lam[y] != val:
                            ok = False
                            break
                    else:
                        lam[y] = val
                        new.append(y)
                if not ok:
                    break
            frontier = new
        if ok:
            out.append((m, lam))
    assert len(out) == m, (len(H), len(D), len(out))
    return out


def induced_columns(G: "Group", chars_num: list[list[complex]], where: dict):
    """Multiplicity vectors of Ind_H^G(lambda) over every subgroup H and linear character lambda."""
    subs = G.subgroups()
    raw = []
    for H in subs:
        for m, lam in linear_characters(G, H):
            vec = []
            for chi in chars_num:
                z = sum(chi[where[h]] * cmath.exp(-2j * cmath.pi * lam[h] / m) for h in H) / len(H)
                r = round(z.real)
                assert abs(z.real - r) < 1e-9 and abs(z.imag) < 1e-9 and r >= 0, z
                vec.append(r)
            raw.append((len(H), m, all(k == 0 for k in lam.values()), tuple(vec)))
    return subs, raw


def finite_group_checks(sp, text: str, check, maxd: int = 30) -> dict:
    """All Block 1 finite-group checks; `check(label, ok)` records each one. Returns the figures."""
    fig = {}
    a5_vals = golden_table(lean_block(text, "def a5Values"))
    sl_vals = golden_table(lean_block(text, "def slValues"))
    a5_fus = ints_after(lean_block(text, "def a5Fusion"))
    sl_fus = ints_after(lean_block(text, "def binaryFusion"))
    spin = ints_after(lean_block(text, "def spin :"))
    cols20 = ints_after(lean_block(text, "def columns :"))
    a5_raw, _ = linear_rows(lean_block(text, "def a5Raw"), 5)
    sl_raw, _ = linear_rows(lean_block(text, "def binaryRaw"), 9)
    safe, safe0 = linear_rows(lean_block(text, "def safeColumns"), 5)
    proj, proj0 = linear_rows(lean_block(text, "def projColumns"), 5)
    cut = re.search(r"if entire then !\[([\d, ]+)\] i else !\[([\d, ]+)\] i", text)
    cut_entire = [int(x) for x in cut.group(1).split(",")]
    cut_proj = [int(x) for x in cut.group(2).split(",")]
    check("parsed: tables 5x5 and 9x9, fusion 125 and 729 entries, spin 2x9x9, 20 binary columns, "
          "raw 17 and 32 rows, safe 8 and projected 15 columns, both with w 0 = 0",
          [len(r) for r in a5_vals] == [5] * 5 and [len(r) for r in sl_vals] == [9] * 9 and len(a5_fus) == 125
          and len(sl_fus) == 729 and len(spin) == 162 and len(cols20) == 160 and len(a5_raw) == 17
          and len(sl_raw) == 32 and len(safe) == 8 and len(proj) == 15 and safe0 and proj0)
    for label, (elems, tags, heads), mul, size, vals, fus, nchar in (
            ("A5", a5_elements(text), perm_mul, 60, a5_vals, a5_fus, 5),
            ("SL(2,5)", sl_elements(text), mat_mul, 120, sl_vals, sl_fus, 9)):
        if label == "A5":
            def sign(p):
                return (-1) ** sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j])
            ok = len(set(elems)) == 60 and all(sign(p) == 1 for p in elems)
        else:
            ok = len(set(elems)) == 120 and all((m[0] * m[3] - m[1] * m[2]) % 5 == 1 for m in elems)
        check(f"{label}: the module's encoding enumerates {size} distinct elements of the actual group", ok)
        G = Group(elems, mul)
        cls = G.classes()
        tag_sets = sorted(sorted({tags[g] for g in c}) for c in cls)
        check(f"{label}: the module's class tags are constant on the {len(cls)} conjugacy classes and separate them",
              len(cls) == nchar and tag_sets == [[j] for j in range(nchar)])
        check(f"{label}: representative j carries tag j", all(tags[heads[j]] == j for j in range(nchar)))
        mod_cls = [[g for g in range(G.n) if tags[g] == j] for j in range(nchar)]
        gcls, chars = char_table(G, sp)
        where = {g: i for i, c in enumerate(gcls) for g in c}
        genuine = [[ch[where[mod_cls[j][0]]] for j in range(nchar)] for ch in chars]
        modrows = [[golden_value(sp, ab) for ab in row] for row in vals]
        match = [[k for k, gr in enumerate(genuine) if all(sp.simplify(gr[j] - mr[j]) == 0 for j in range(nchar))]
                 for mr in modrows]
        perm = [m[0] for m in match if len(m) == 1]
        check(f"{label}: every tabulated row is exactly one genuine irreducible character (Burnside-Dixon), bijectively",
              all(len(m) == 1 for m in match) and sorted(perm) == list(range(nchar)))
        sizes = [len(c) for c in mod_cls]
        num = [[complex(sp.N(v, 30)) for v in row] for row in modrows]
        ok = True
        N = [[[0] * nchar for _ in range(nchar)] for _ in range(nchar)]
        for i in range(nchar):
            for j in range(nchar):
                for t in range(nchar):
                    z = sum(sizes[c] * num[i][c] * num[j][c] * num[t][c].conjugate() for c in range(nchar)) / size
                    r = round(z.real)
                    ok &= abs(z - r) < 1e-9
                    N[i][j][t] = r
        check(f"{label}: the tabulated fusion table equals the genuine tensor decomposition",
              ok and [N[i][j][t] for i in range(nchar) for j in range(nchar) for t in range(nchar)] == fus)
        modwhere = {g: j for j in range(nchar) for g in mod_cls[j]}
        subs, raw = induced_columns(G, num, modwhere)
        fig[label] = {"elements": size, "classes": nchar, "subgroups": len(subs), "pairs": len(raw),
                      "raw_columns": len({r[3] for r in raw})}
        if label == "A5":
            check("A5: 59 subgroups; raw induced columns over every subgroup and linear character = the 17 rows of a5Raw",
                  len(subs) == 59 and {r[3] for r in raw} == set(a5_raw))
            entire = {r[3][1:] for r in raw if not r[2]}
            projected = {r[3][1:] for r in raw} - {(0, 0, 0, 0)}
            check("A5: nontrivial characters, trivial coordinate dropped = the 8 safe (entire) columns",
                  entire == {s[1:] for s in safe} and all(s[0] == 0 for s in safe))
            check("A5: all characters, trivial coordinate dropped, nonzero = the 15 projected columns",
                  projected == {s[1:] for s in proj} and all(s[0] == 0 for s in proj))
            fig[label].update(entire=len(entire), projected=len(projected))
            for name, cone, table in (("entire", sorted(entire), cut_entire), ("projected", sorted(projected), cut_proj)):
                pattern = []
                for i in range(4):
                    vec = [1, 0, 0, 0, 0]
                    member = []
                    for d in range(1, maxd + 1):
                        vec = [sum(vec[j] * N[i + 1][j][t] for j in range(5)) for t in range(5)]
                        member.append(feasible(cone, tuple(vec[1:])))
                    first = min(d for d in range(1, maxd + 1) if all(member[e - 1] for e in range(d, maxd + 1)))
                    pattern.append(first)
                check(f"A5 {name}: least d with the reduced power in the recomputed cone for all d' in [d,{maxd}] "
                      f"is {pattern} = cutoff table {table}", pattern == table)
                fig[label][f"cutoff_{name}"] = pattern
            best = min(max(b, 0) + max(c, 0) + max(d, 0) for b, c, d in itertools.product(range(-4, 5), repeat=3)
                       if all(r[0] * 0 - r[1] + r[2] * b + r[3] * c + r[4] * d >= 0 for r in {x[3] for x in raw}))
            check("A5: with a simple pole at 3a the recomputed raw tests force at least 2 compensating zeros "
                  "(box [-4,4]^3 minimum 2)", best == 2)
        else:
            check("SL(2,5): 76 subgroups; raw induced columns over every subgroup and linear character = the 32 rows of binaryRaw",
                  len(subs) == 76 and {r[3] for r in raw} == set(sl_raw))
            entire = {r[3][1:] for r in raw if not r[2]}
            given = {tuple(cols20[8 * k:8 * k + 8]) for k in range(20)}
            check("SL(2,5): nontrivial characters, trivial coordinate dropped = the 20 encoded binary columns",
                  entire == given and len(given) == 20)
            spins = [[[spin[81 * s + 9 * j + t] for t in range(9)] for j in range(9)] for s in range(2)]
            check("SL(2,5): spin matrices = genuine fusion with the doublets 2a, 2b",
                  all(spins[s][j][t] == N[1 + s][j][t] for s in range(2) for j in range(9) for t in range(9)))
            pattern = []
            for s in range(2):
                vec = [1] + [0] * 8
                member = []
                for d in range(1, maxd + 1):
                    vec = [sum(vec[j] * N[1 + s][j][t] for j in range(9)) for t in range(9)]
                    member.append(feasible(sorted(entire), tuple(vec[1:])))
                first = min(d for d in range(1, maxd + 1) if all(member[e - 1] for e in range(d, maxd + 1)))
                pattern.append(first)
                fig[label][f"spin{s}_member"] = "".join("1" if x else "0" for x in member)
            check(f"SL(2,5): least d with the reduced doublet power in the recomputed cone for all d' in [d,{maxd}] is "
                  f"{pattern} = 12 for both doublets, and d = 11 is outside", pattern == [12, 12]
                  and all(fig[label][f"spin{s}_member"][10] == "0" for s in range(2)))
            fig[label]["spin_threshold"] = pattern
            rawset = {x[3] for x in raw}
            best = min(max(f, 0) + max(j, 0) for b, c, d, e, f, h, j in itertools.product(range(-2, 3), repeat=7)
                       if all(-r[1] + r[2] * b + r[3] * c + r[4] * d + r[5] * e + r[6] * f + r[7] * h + r[8] * j >= 0
                              for r in rawset))
            check("SL(2,5): with a simple pole at 2a the recomputed raw tests force at least 1 compensating zero "
                  "(box [-2,2]^7 minimum 1)", best == 1)
    return fig


# ------------------------------------------------------------------------------------------------- sympy

def ceil_q(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def weierstrass(a1: int, a2: int, a3: int, a4: int, a6: int) -> dict:
    """Mathlib's `WeierstrassCurve.b₂ … Δ` (Silverman's formulas)."""
    b2 = a1 ** 2 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 ** 2 + 4 * a6
    b8 = a1 ** 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ** 2 - a4 ** 2
    c4 = b2 ** 2 - 24 * b4
    disc = -b2 ** 2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    return {"b2": b2, "b4": b4, "b6": b6, "b8": b8, "c4": c4, "disc": disc}


def vp(p: int, x) -> int:
    """p-adic valuation of a nonzero rational."""
    x = Fraction(x)
    assert x != 0
    v, n, d = 0, abs(x.numerator), x.denominator
    while n % p == 0:
        n, v = n // p, v + 1
    while d % p == 0:
        d, v = d // p, v - 1
    return v


def raynaud_budget(u: int, e: int, eK: int, v: int, Np: int) -> int:
    """`raynaudBudget` with the truncated subtraction of ℕ."""
    return max(u - 1, 0) + Np * e * max(e - 1, 0) * max(1, u * eK * v)


def stage_sympy(ctx: Ctx) -> dict:
    try:
        import sympy as sp
    except ImportError:
        raise SystemExit("SymPy is missing: run with `uv run --offline --with sympy python3 -B` (stage sympy)")
    R, Q = sp.Rational, Fraction
    checks: list[tuple[str, bool]] = []

    def check(label: str, ok) -> None:
        checks.append((label, bool(ok)))

    text = pin_blob(MODULE_REL).decode()
    t0 = time.monotonic()
    groups = finite_group_checks(sp, text, check)
    group_seconds = round(time.monotonic() - t0, 3)
    n_groups = len(checks)
    # Block 1: the cyclic group of order three
    a = sp.symbols("a0:3")

    def cyc3(k: int):
        return sum(a[(k + i) % 3] * a[i] for i in range(3))
    b = {0: 0, 1: -1, 2: 1}  # the module's `if k = 1 then -1 else if k = 2 then 1 else 0`
    check("C3: cyc3Square a 1 = cyc3Square a 2 identically (cyc3_all_squares)", sp.expand(cyc3(1) - cyc3(2)) == 0)
    check("C3: b = (0,-1,1) pairs to 0 with every square, b 0 = 0 and b 1 < 0 (cyclic_three_counterexample)",
          sp.expand(sum(b[k] * cyc3(k) for k in range(3))) == 0 and b[0] == 0 and b[1] < 0)
    check("C3: the square test only sees b(rho) + b(conj rho) = -1 + 1 = 0", b[1] + b[2] == 0)

    # Block 2
    def universal(d: int, span: int = 48) -> bool:
        return all(ceil_q(Q(d * n, 12)) == Q(d * n, 12) for n in range(-span, span + 1))
    check("exact_twelfths: for 0 <= d <= 240, ceil(dn/12) = dn/12 for all |n| <= 48 iff 12 | d",
          all(universal(d) == (d % 12 == 0) for d in range(0, 241)))
    check("least_universal_exponent: the least d >= 6 is 12, and so is the least positive d (the bound 6 is inert)",
          min(d for d in range(6, 241) if universal(d)) == 12 and min(d for d in range(1, 241) if universal(d)) == 12)
    check("sixfold_rounding: ceil(6n/12) - 6n/12 = 0 for even n and 1/2 for odd n (|n| <= 500)",
          all(ceil_q(Q(6 * n, 12)) - Q(6 * n, 12) == (0 if n % 2 == 0 else Q(1, 2)) for n in range(-500, 501)))
    check("e0_at_two: ceil(6*3/4) = 5 > 9/2, 12*3/4 = 9 = ceil(9)",
          ceil_q(Q(18, 4)) == 5 and Q(9, 2) < 5 and 12 * Q(3, 4) == 9 and ceil_q(Q(9)) == 9)
    e0 = weierstrass(0, 0, 0, -2, 0)
    check("e0 = [0,0,0,-2,0], y^2 = x^3 - 2x: b2,b4,b6,b8 = 0,-4,0,-4; c4 = 96; disc = 512 = 2^9 (e0_invariants)",
          (e0["b2"], e0["b4"], e0["b6"], e0["b8"], e0["c4"], e0["disc"]) == (0, -4, 0, -4, 96, 2 ** 9))
    jr = Q(e0["c4"] ** 3, e0["disc"])
    check("e0_slope: v2(disc) - max(0, -v2(c4^3/disc)) = 9 - max(0, -6) = 9, with c4^3/disc = 2^6 * 27",
          jr == 2 ** 6 * 27 and vp(2, e0["disc"]) == 9 and vp(2, jr) == 6 and vp(2, e0["disc"]) - max(0, -vp(2, jr)) == 9)
    t2 = weierstrass(0, 0, 0, 0, 5)
    check("typeIIAtFive = [0,0,0,0,5], y^2 = x^3 + 5: disc = -10800 = -2^4 3^3 5^2, c4 = 0, v5(disc) = 2 (typeII_slope)",
          t2["disc"] == -10800 and t2["c4"] == 0 and vp(5, t2["disc"]) == 2 and sp.factorint(10800) == {2: 4, 3: 3, 5: 2})
    check("two_curve_denominators: for 0 <= d <= 240, (3d/4 and d/6 integral) iff 12 | d; slopes 9/12 = 3/4, 2/12 = 1/6",
          all(((3 * d) % 4 == 0 and d % 6 == 0) == (d % 12 == 0) for d in range(0, 241))
          and Q(9, 12) == Q(3, 4) and Q(2, 12) == Q(1, 6) and sp.ilcm(4, 6) == 12)
    check("twelvefold arithmetic: twelve copies of the one-factor slope n/12 give n (12 * (n/12) = n for |n| <= 100)",
          all(12 * Q(n, 12) == n for n in range(-100, 101)))
    # Block 3
    check("mixed_dyadic_examples: raynaudBudget 2 2 1 1 4 = 17 and raynaudBudget 8 8 1 3 4 = 5383",
          raynaud_budget(2, 2, 1, 1, 4) == 17 and raynaud_budget(8, 8, 1, 3, 4) == 5383)
    check("auditor consumer values: raynaudBudget 3 3 1 1 1 = 20 and raynaudBudget 2 2 2 1 1 = 9",
          raynaud_budget(3, 3, 1, 1, 1) == 20 and raynaud_budget(2, 2, 2, 1, 1) == 9)
    check("mixed_raynaud_index: its printed bound (e-1)+Np e(e-1) max(1, e eK v) is raynaudBudget e e eK v Np "
          "(1 < e <= 9, eK, v, Np <= 4); no dimension parameter enters",
          all(raynaud_budget(e, e, k, v, n) == (e - 1) + n * e * (e - 1) * max(1, e * k * v)
              for e in range(2, 10) for k in range(0, 5) for v in range(0, 5) for n in range(1, 5)))

    def shear(t: tuple, mod: int) -> tuple:
        return (t[0], tuple((x - t[0]) % mod for x in t[1:]))

    def unshear(p: tuple, mod: int) -> tuple:
        return (p[0],) + tuple((e + p[0]) % mod for e in p[1])
    pts = list(itertools.product(range(5), repeat=4))
    check("shear on (Z/5)^4: t -> (t0, t(j+1) - t0) is a bijection onto Z/5 x (Z/5)^3 with inverse (t, e) -> (t, e + t)",
          len({shear(p, 5) for p in pts}) == 625 and all(unshear(shear(p, 5), 5) == p for p in pts))
    check("abelianShear Z Z 2: ![5,7,11] -> (5, ![2,6]) (auditor consumer example)",
          (5, (7 - 5, 11 - 5)) == (5, (2, 6)) and (5, 2 + 5, 6 + 5) == (5, 7, 11))
    ok = True
    for m in range(0, 4):
        for kap in range(1, 4):
            size = kap + m * kap
            J = sp.eye(size)
            for j in range(m):
                for k in range(kap):
                    J[kap + j * kap + k, k] = -1  # row (j, k) of the lower-left block has -1 in column k
            ok &= J.det() == 1
    check("jacobian_one: fromBlocks 1 0 (-pattern) 1 has determinant 1 (m <= 3, #kappa <= 3)", ok)
    # Block 4
    d_, e_, h_ = sp.symbols("delta epsilon eta")
    check("abc_localization exponent: 2+d-(1+d)(e+2h) = 1+(1+d)(1-(e+2h)); the loss from 2+d is (1+d)(e+2h)",
          sp.expand((2 + d_ - (1 + d_) * (e_ + 2 * h_)) - (1 + (1 + d_) * (1 - (e_ + 2 * h_)))) == 0
          and sp.expand((2 + d_) - (2 + d_ - (1 + d_) * (e_ + 2 * h_)) - (1 + d_) * (e_ + 2 * h_)) == 0)
    check("quotient_card: #(gZ / UZ) = U/g for 1 <= g <= 12, g | U <= 144 (residues of gZ mod U)",
          all(len({(g * k) % U for k in range(U)}) == U // g for g in range(1, 13) for U in range(g, 145, g)))
    check("branch_indices / modular_degree: U/g = (h/g)(U/h) and c(U/g) = g((c/g)(h/g)(U/h)) for g | h | U, g | c <= 60",
          all(U // g == (h // g) * (U // h) and c * (U // g) == g * ((c // g) * (h // g) * (U // h))
              for g in range(1, 13) for h in range(g, 61, g) for U in range(h, 61, h) for c in range(g, 61, g)))
    T, G_, N_ = sp.symbols("T G N", positive=True)
    check("exponent_bound: T >= 2 gives T <= 2(T-1), so T^10 (T-1) <= G N^10 implies T^11 <= 2 G N^10 <= 32 G N^10",
          sp.expand(2 * (T - 1) - T - (T - 2)) == 0 and 2 <= 32)
    check("asymmetric/balanced: 2 - 10/11 = 12/11 and N^(12/11) N^(10/11) = N^2",
          2 - R(10, 11) == R(12, 11) and sp.powsimp(N_ ** R(12, 11) * N_ ** R(10, 11)) == N_ ** 2)
    C_ = sp.symbols("C", positive=True)
    check("Elekes calibration (Fable a02aeb2 L114): (27 C^3 N^3)^(1/4) = (3C)^(3/4) N^(3/4) and 27^(1/4) = 3^(3/4)",
          sp.simplify((27 * C_ ** 3 * N_ ** 3) ** R(1, 4) - (3 * C_) ** R(3, 4) * N_ ** R(3, 4)) == 0
          and sp.simplify(sp.Integer(27) ** R(1, 4) - sp.Integer(3) ** R(3, 4)) == 0)
    check("Elekes is stronger: 3/4 < 10/11 (loss) and 2 - 3/4 = 5/4 > 12/11 (growth)",
          R(3, 4) < R(10, 11) and 2 - R(3, 4) == R(5, 4) and R(5, 4) > R(12, 11))
    check("ErdosSzemeredi ThreeSets: clause n needs loss < N^(1/(n+1)); for n >= 1 that exponent is <= 1/2 < 3/4 < 10/11",
          all(R(1, n + 1) <= R(1, 2) < R(3, 4) < R(10, 11) for n in range(1, 50)))
    f5 = range(5)
    count = max(sum(1 for z1 in f5 for z2 in f5 if (al * z1 ** 4 - be * z2 ** 4 - t) % 5 == 0)
                for al in range(1, 5) for be in range(1, 5) for t in range(1, 5))
    check("QuarticBound (ZMod 5) 25 is non-vacuous and true: the largest fibre of a z1^4 - b z2^4 = t (a, b, t != 0) "
          f"over F5 has {count} <= 25 points", count <= 25)
    pat = 11 + 11 + 11 * 10 + 2 * 11 * 10 * 9
    check("arrow patterns 11+11+11*10+2*11*10*9 = 2112; 2112*721 = 1522752; 2112*775 = 1636800",
          pat == 2112 and pat * 721 == 1_522_752 and pat * 775 == 1_636_800)
    failed = [l for l, ok in checks if not ok]
    for label, ok in checks:
        print(f"[sympy] {'ok ' if ok else 'BAD'} {label}")
    print(f"[sympy] finite groups: {groups} ({group_seconds}s)")
    print(f"[sympy] {len(checks) - len(failed)}/{len(checks)} exact checks pass ({n_groups} finite-group checks; "
          f"SymPy {sp.__version__})")
    rec = {"checks": [[l, ok] for l, ok in checks], "failed": failed, "finite_group_checks": n_groups,
           "finite_group_figures": groups, "finite_group_seconds": group_seconds, "quartic_f5_max_fibre": count,
           "sympy": sp.__version__, "time_utc": now_utc()}
    if ctx.work is not None:
        ctx.need_work()
        write_json(ctx.work / "receipts" / "sympy.json", rec)
    if failed:
        raise SystemExit(1)
    return rec


# -------------------------------------------------------------------------------------------------- spec

def strip_comments(text: str) -> str:
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


DECL_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?((?:(?:private|protected|noncomputable|nonrec)\s+)*)"
                     r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom|example)\b")


def census(text: str) -> dict[str, int]:
    c: dict[str, int] = {}
    for line in text.splitlines():
        m = DECL_RE.match(line)
        if m:
            key = f"{m.group(2)} {'private' if 'private' in m.group(1) else 'public'}"
            c[key] = c.get(key, 0) + 1
    return c


def anchor_ok(lines: list[str], line: int, pattern: str) -> bool:
    return 0 < line <= len(lines) and re.search(pattern, lines[line - 1]) is not None


def window(lines: list[str], lo: int, hi: int) -> str:
    return "\n".join(lines[lo - 1:hi])


# Module #96 declarations cited by the report: name -> (line, keyword)
SPEC_ANCHORS = {
    "strict_interior_coordinates": (118, "theorem"), "recover_order_coordinates": (182, "theorem"),
    "strict_irreducible_dual": (202, "theorem"), "interior_of_cyclic_inductions": (785, "theorem"),
    "interior_of_strict_dual": (968, "theorem"), "integral_restriction": (1013, "theorem"),
    "regular_mem_interior": (1059, "theorem"), "scalar_frobenius_factor": (1412, "theorem"),
    "all_abelian_image_tests": (1438, "theorem"), "faithful_sign_zero_pair": (1509, "theorem"),
    "faithful_image_threshold": (287, "theorem"), "representation_threshold": (507, "theorem"),
    "canonical_threshold": (610, "theorem"), "sign_not_projected_induction": (690, "theorem"),
    "image_abelian_threshold": (1102, "theorem"), "positive_faithful_slice": (1138, "theorem"),
    "sign_image_even_boundary": (1478, "theorem"), "step": (1529, "def"), "cutoff": (1536, "def"),
    "safeDual": (1539, "def"), "safeColumns": (1547, "def"), "projDual": (1569, "def"), "projColumns": (1577, "def"),
    "sharp_threshold": (1652, "theorem"), "pole": (1663, "def"), "nonlinear_words": (1682, "theorem"),
    "A5": (1690, "abbrev"), "point_stabilizer_is_A4": (1694, "theorem"), "indTrivial": (1715, "def"),
    "four": (1716, "def"), "four_eq_induced_minus_one": (1718, "theorem"), "combine": (1731, "def"),
    "InCone": (1736, "def"), "primal_iff_dual": (1742, "theorem"), "reducedPower": (1792, "def"),
    "sharp_entire_and_projected": (1803, "theorem"), "spin": (1829, "def"), "columns": (1834, "def"),
    "reduced": (1841, "def"), "spin_tail": (1900, "theorem"), "spin_eleven": (1914, "theorem"),
    "sharp_spin_threshold": (1927, "theorem"), "a5Raw": (1937, "def"), "binaryRaw": (1956, "def"),
    "a5Tower": (1990, "def"), "binaryTower": (1993, "def"), "a5_raw_simple_pole": (2002, "theorem"),
    "a5_attainers": (2006, "theorem"), "binary_raw_simple_pole": (2014, "theorem"),
    "binary_attainer": (2018, "theorem"), "a5Fusion": (2025, "def"), "binaryFusion": (2032, "def"),
    "tables_self_dual": (2045, "theorem"), "critical_self_squares": (2084, "theorem"),
    "all_reducible_squares": (2583, "theorem"), "cyc3Square": (2607, "def"), "cyc3_all_squares": (2609, "theorem"),
    "cyclic_three_counterexample": (4162, "theorem"), "Golden": (2106, "abbrev"), "digit": (2108, "def"),
    "a5Codes": (2112, "def"), "swapWords": (2119, "def"), "permAt": (2133, "def"),
    "alternatingElement": (2135, "def"), "a5Tags": (2156, "def"), "a5Heads": (2161, "def"), "a5Class": (2170, "def"),
    "a5_class_iff": (2186, "theorem"), "a5Values": (2201, "def"), "a5Character": (2210, "def"),
    "a5_tensor_values": (2212, "theorem"), "a5_orthogonal": (2218, "theorem"), "slCodes": (2227, "def"),
    "matAt": (2235, "def"), "binaryElement": (2244, "def"), "slTags": (2275, "def"), "slHeads": (2283, "def"),
    "sl_class_iff": (2311, "theorem"), "slValues": (2326, "def"), "slCharacter": (2339, "def"),
    "sl_tensor_values": (2341, "theorem"), "sl_orthogonal": (2347, "theorem"), "goldenReal": (2362, "def"),
    "realA5": (2367, "def"), "removeMean": (2415, "def"), "actual_projected_powers": (2417, "theorem"),
    "a5ColumnCone": (2435, "def"), "actual_power_threshold": (2438, "theorem"),
    "actual_pole_coordinates": (2451, "theorem"), "symmetric_powers": (2561, "theorem"),
    "ProductChart": (2635, "structure"), "archSqNorm_step": (2716, "theorem"), "archSqNorm_power": (2738, "theorem"),
    "density_measurable": (2827, "theorem"), "ModelObject": (2879, "structure"), "prodModel": (2887, "def"),
    "archSqNorm_prodModel": (2894, "theorem"), "affineModel": (2981, "def"), "affineProduct": (3005, "def"),
    "affineProductChart": (3022, "def"), "affine_product_norm": (3029, "theorem"),
    "IntegralAfterFieldChange": (3041, "def"), "tensorPowerModel": (3052, "def"),
    "archSqNorm_tensorPower": (3059, "theorem"), "twelvefold_arch": (3063, "theorem"),
    "exact_twelfths": (3073, "theorem"), "least_universal_exponent": (3086, "theorem"),
    "sixfold_rounding": (3091, "theorem"), "e0_at_two": (3105, "theorem"), "Admissible": (3155, "def"),
    "cost": (3159, "def"), "literal_ceiling": (3165, "theorem"), "e1_degree_one": (3195, "theorem"),
    "e0": (3331, "def"), "e0_invariants": (3333, "theorem"), "e0_slope": (3337, "theorem"),
    "global_twelvefold": (3350, "theorem"), "UpperDeterminantCover": (3434, "structure"),
    "DeterminantBounds": (3441, "structure"), "literal_determinant_ceiling": (3490, "theorem"),
    "ComponentDivisors": (3642, "def"), "geometric_twelvefold": (3692, "theorem"),
    "tensor_power_global_height": (3703, "theorem"), "vertical_integrality": (3730, "theorem"),
    "VerticalFrames": (3781, "def"), "twelvefold_from_frames": (3805, "theorem"), "ProlongedFrames": (3941, "def"),
    "lower_from_prolonged_frames": (3958, "theorem"), "AttainedCover": (4012, "def"),
    "signedFiniteSum": (4041, "def"), "fixedRelativeHeight": (4054, "def"), "fixed_height_power": (4063, "theorem"),
    "fixed_twelve_at_place": (4094, "theorem"), "twelvefold_fixed_relative_height": (4108, "theorem"),
    "e1_all_valuations": (4136, "theorem"), "typeIIAtFive": (4176, "def"), "typeII_slope": (4178, "theorem"),
    "two_curve_denominators": (4187, "theorem"), "shear": (4210, "def"), "abelianShear": (4218, "def"),
    "jacobian": (4228, "def"), "jacobian_one": (4232, "theorem"), "wedge_lattice_preserved": (4258, "theorem"),
    "raynaudBudget": (4281, "def"), "mixed_budget_covers": (4283, "theorem"), "Stabilizes": (4291, "def"),
    "mixed_index_bound": (4293, "theorem"), "tame_index_one": (4306, "theorem"),
    "mixed_dyadic_examples": (4318, "theorem"), "shear_log_lattice": (4328, "theorem"), "productIso": (4343, "def"),
    "mixed_raynaud_index": (4413, "theorem"), "tame_stabilization": (4437, "theorem"),
    "archiveTorsorPower": (4461, "def"), "torsor_wedge_cost": (4478, "theorem"),
    "semistable_torsor": (4504, "theorem"), "exceptional_rows": (4559, "theorem"), "multiples": (4572, "def"),
    "within": (4573, "def"), "lattice_sequence": (4575, "theorem"), "branch_indices": (4587, "theorem"),
    "modular_degree": (4602, "theorem"), "abc_localization": (4608, "theorem"), "quotient_card": (4643, "theorem"),
    "integral_short_exact": (4676, "theorem"), "QuarticBound": (4703, "def"), "quartic_collision": (4709, "theorem"),
    "energy_bound": (4762, "theorem"), "fifth_product": (4801, "theorem"), "loss": (4816, "def"),
    "lossConstant": (4819, "def"), "exponent_bound": (4821, "theorem"), "asymmetric": (4841, "theorem"),
    "balanced": (4883, "theorem"), "QuarticModels": (4908, "def"), "quartic_bound_of_uniform": (4913, "theorem"),
    "genusThreeBound": (4932, "def"), "uniform_twofold_archive": (4971, "theorem"),
    "quartic_gradient": (4987, "theorem"), "strict_alternative": (4993, "theorem"), "ProjectiveQuartic": (5022, "def"),
    "projective_sum_product": (5051, "theorem"), "manyfold_growth": (5088, "theorem"),
    "pointsOfAffineChart": (5141, "def"), "quartic_adjoint_dimension": (5161, "theorem"),
    "QuarticCharts": (5168, "def"), "models_of_charts": (5175, "theorem"),
    "uniform_from_quartic_charts": (5181, "theorem"),
}
SPEC_ANCHORS_EXTRA = [("InCone", 1838, "def")]  # Binary.InCone (Icosahedral.InCone is at 1736)
CONSUMER_BOUNDARY = {
    "nonlinear_witness_keeps_simple_pole": 1521, "third_power_fails_fourth_admits": 1527,
    "deleted_permutation_boundary": 1537, "compensation_sharp": 1546, "base_zero_and_complex_duals": 1551,
    "zero_dual_boundary": 1555, "affine_shear_integer": 1558, "index_independent_of_dimension": 1564,
    "orientation_rank_four": 1568, "e0_odd_at_two": 1571, "negative_slope": 1576, "e1_six_and_seven": 1582,
    "branch_nontrivial": 1588, "zero_fibre_bound_impossible": 1593, "zero_allowed_in_middle": 1604,
    "localization_log_loss": 1607, "both_spin_doublets_stop_at_twelve": 1618,
    "unrelated_slice_can_pair_to_zero": 1622, "two_actual_slopes_exclude_six": 1627, "actual_lattice_sizes": 1632,
}
ARCHIVE_ANCHORS = [
    ("ErdosSzemeredi", 17, r"^def sums\b"), ("ErdosSzemeredi", 20, r"^def prods\b"),
    ("ErdosSzemeredi", 43, r"^def SumProductWith\b"), ("ErdosSzemeredi", 48, r"^def ManyFoldWith\b"),
    ("ErdosSzemeredi", 52, r"^def ThreeSets\b"), ("ErdosSzemeredi", 54, r"^def ManyTerms\b"),
    ("ErdosSzemeredi", 60, r"^def Statement\b"), ("ErdosSzemeredi", 63, r"^theorem statement : Statement := sorry$"),
    ("LangSilvermanConjecture", 17, r"^structure TopFormModel\b"), ("LangSilvermanConjecture", 39, r"^def placeOrder\b"),
    ("LangSilvermanConjecture", 46, r"^def normalizedLogAbs\b"), ("LangSilvermanConjecture", 53, r"^def InLogLattice\b"),
    ("LangSilvermanConjecture", 75, r"^def finLogNorm\b"), ("LangSilvermanConjecture", 86, r"^def finLogNormSum\b"),
    ("LangSilvermanConjecture", 90, r"^def relFaltingsHeight\b"),
    ("LangSilvermanConjecture", 105, r"^structure AbelianVariety\b"),
    ("LangSilvermanConjecture", 376, r"^def Statement\b"),
    ("UniformMordellCount", 19, r"^def degreeBound\b"), ("UniformMordellCount", 37, r"^structure SmoothCurve\b"),
    ("UniformMordellCount", 56, r"^def genus\b"), ("UniformMordellCount", 62, r"^def UniformPoints\b"),
    ("UniformMordellCount", 70, r"^def Statement\b"),
    ("ArtinHolomorphy", 27, r"^def inertiaInvariants\b"), ("ArtinHolomorphy", 31, r"^def IsFrobeniusAt\b"),
    ("ArtinHolomorphy", 34, r"^def IsEulerFactor\b"), ("ArtinHolomorphy", 57, r"^def Statement\b"),
]
HYGIENE_TOKENS = [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\bnativeDecide\b", r"\baxiom\b", r"\bunsafe\b",
                  r"\bimplemented_by\b", r"\bextern\b", r"\bopaque\b", r"\brun_cmd\b", r"#eval\b", r"\bskipKernelTC\b",
                  r"\bofReduceBool\b", r"\btrustCompiler\b", r"\bdecide\s*:=\s*true\b", r"\bcsimp\b",
                  r"\bdecide \+kernel\b", r"\bpartial\b", r"\bdebug\.skipKernelTC\b"]
# `decide +kernel` asks the kernel itself to evaluate the decision procedure (no compiler, no extra axiom);
# the consumer's one `run_cmd` block is its structural signature table and declares nothing
ALLOWED_TOKENS = {MODULE: {r"\bdecide \+kernel\b": 12}, CONSUMER: {r"\brun_cmd\b": 1}}
DECL_CENSUS = {
    MODULE: {"theorem public": 203, "theorem private": 78, "def public": 117, "def private": 61, "abbrev public": 11,
             "structure public": 6, "instance public": 1},
    CONSUMER: {"theorem public": 223, "theorem private": 1},
}
SET_OPTIONS = {MODULE: [[2101, "set_option maxRecDepth 8192"], [2460, "set_option maxRecDepth 4096"],
                        [2461, "set_option maxHeartbeats 1400000"],
                        [2715, "set_option backward.isDefEq.respectTransparency false in"]],
               CONSUMER: [[5, "set_option autoImplicit false"]]}
# Fable's a02aeb2 audit and the strength ledger: line -> substrings (lines are never printed; H1-safe)
REFERENCE_TEXT = {
    FABLE_REL: [(106, ["### 2.1 The sum", "product bridge"]), (112, ["Its conclusion does not need the premise"]),
                (114, ["T⁴ ≤ 27·C³·N³", "T ≤ (3C)^(3/4)·N^(3/4)"]), (118, ["| Loss bound for T |", "| Status |"]),
                (119, ["|---|---|---|---|"]), (120, ["K_d·N^(10/11)", "N^(12/11)", "Conditional on a uniform point count"]),
                (122, ["(3C)^(3/4)·N^(3/4)", "N^(5/4)", "Line incidences", "Unconditional, every number field"]),
                (124, ["N^(1/2)", "N^(3/2)", "n = 1", "Open"])],
    "STRENGTH_LEDGER.md": [(12, ["## 1. Six Canonical Anchors"]), (13, []), (14, ["| Universal Archive Anchor |"]),
                           (16, ["ANCHOR-ABC"]), (17, ["ANCHOR-AXD"]), (18, ["ANCHOR-ERH"]), (19, ["ANCHOR-ARTIN"]),
                           (20, ["ANCHOR-DED"]), (21, ["ANCHOR-GEOM", "GEOM-INTERFACE"])],
}


def module_definitional(lines: list[str], arch: dict[str, list[str]]) -> dict[str, bool]:
    """Source facts that the report's Gate A reading relies on (pinned text, exact substrings)."""
    w = lambda lo, hi: window(lines, lo, hi)  # noqa: E731
    ls = lambda lo, hi: window(arch["LangSilvermanConjecture"], lo, hi)  # noqa: E731
    es = lambda lo, hi: window(arch["ErdosSzemeredi"], lo, hi)  # noqa: E731
    return {
        "a5Values is a tabulated Golden table": "def a5Values : Fin 5 → Fin 5 → Golden :=" in w(2201, 2201)
        and "![3, 0, -1, ⟨0,1⟩, ⟨1,-1⟩]," in w(2204, 2204),
        "a5Character reads the table through the class tags": "def a5Character (i : Fin 5) (g : Icosahedral.A5) : Golden := "
        "a5Values i (a5Class g)" in w(2210, 2210),
        "slCharacter reads the table through the class tags": "def slCharacter (i : Fin 9) (g : SL(2, ZMod 5)) : Golden := "
        "slValues i (slClass g)" in w(2339, 2339),
        "A5 is Mathlib's alternatingGroup (Fin 5)": "abbrev A5 := alternatingGroup (Fin 5)" in w(1690, 1690),
        "cutoff table (4,4,2,1) entire and (4,4,1,1) projected": "if entire then ![4, 4, 2, 1] i else ![4, 4, 1, 1] i" in w(1537, 1537),
        "Icosahedral.InCone: nonnegative real coefficients": "∃ t, (∀ j, 0 ≤ t j) ∧ combine e t = a" in w(1736, 1736),
        "Binary.InCone: positive common denominator and natural coefficients":
            "∃ q : ℕ, 0 < q ∧ ∃ t : Fin 20 → ℕ, ∀ k, q*v k = ∑ i, t i * columns i k" in w(1839, 1839),
        "reducedPower is the k+1 coordinate of the d-th power from the unit vector":
            "powerOrder i (Pi.single k.succ 1) d 0" in w(1792, 1793),
        "IntegralAfterFieldChange: a domain after every field change": "∀ (U : Type) [Field U] [Algebra L U], "
        "IsDomain (m.ring ⊗[L] U)" in w(3042, 3042),
        "fixedRelativeHeight uses the ground-branch cost": "-(signedFiniteSum (cost m) + ∑ s : L →+* ℂ, "
        "((1/2:ℝ):EReal)*(m.archSqNorm s).log)" in w(4055, 4055),
        "archive relFaltingsHeight uses finLogNormSum": "-(m.finLogNormSum + ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * "
        "ENNReal.log (m.archSqNorm s))" in ls(91, 91),
        "twelvefold_fixed_relative_height: ground, frames, upper and lower hypotheses at every place":
            all(s in w(4108, 4115) for s in (
                "(ground : ∀ w, Nonempty (UpperDeterminantCover (Arch.tensorPowerModel one integral 11).form w (π w) (n w)))",
                "(frames : ∀ w, ProlongedFrames (Arch.tensorPowerModel one integral 11).form w (π w) (n w))",
                "(upper : ∀ w, AttainedCover one w ((n w:ℝ)/12*Real.log (w.asIdeal.absNorm:ℝ)))",
                "(lower : ∀ w, ProlongedFrames one w (π w) (n w))",
                "fixedRelativeHeight (Arch.tensorPowerModel one integral 11).form = 12*one.relFaltingsHeight")),
        "least_universal_exponent ranges over 6 <= d": "IsLeast {d : ℕ | 6 ≤ d ∧ ∀ n : ℤ, (⌈(d : ℝ)*n/12⌉ : ℝ) = "
        "(d : ℝ)*n/12} 12" in w(3087, 3087),
        "shear uses only the two torsor identities": "(cancel : ∀ a b, add (sub a b) b = a) (recover : ∀ v b, "
        "sub (add v b) b = v)" in w(4211, 4211) and "toFun t := (t 0, fun j => sub (t j.succ) (t 0))" in w(4213, 4213),
        "jacobian is the unipotent block matrix": "Matrix.fromBlocks 1 0 (fun j k => if j.2 = k then -1 else 0) 1" in w(4230, 4230),
        "raynaudBudget has no dimension parameter": "def raynaudBudget (u e eK v Np : ℕ) := (u-1) + Np*e*(e-1)*max 1 "
        "(u*eK*v)" in w(4281, 4281),
        "mixed_raynaud_index: supremum, generic and interpolate are hypotheses": all(s in w(4413, 4421) for s in (
            "(supremum : ∀ m, IsLUB (Set.range (localCost m)) (α m))", "(generic : ∀ m, m*s ≤ α m)",
            "(interpolate : ∀ m, e-1 ≤ m → ∀ y : I m, ∃ π b loss : ℝ, 0 ≤ b ∧", "(e-1)+Np*e*(e-1)*max 1 (e*eK*v)")),
        "archiveTorsorPower: action isomorphism over the second factor, no rational point": all(s in w(4461, 4463) for s in (
            "(action : A.toOver ⨯ T ≅ T ⨯ T) (overSecond : action.hom ≫ prod.snd = prod.snd) (m : ℕ)",
            "(∏ᶜ (fun _ : Fin (m+1) => T)) ≅ T ⨯ (∏ᶜ (fun _ : Fin m => A.toOver))")),
        "abc_localization: growth, upper, lower and factorization are hypotheses": all(s in w(4608, 4613) for s in (
            "(growth : N ^ (1+δ) ≤ c) (upper : comp*old ≤ C₁*c^ε)",
            "(lower : C₂*N*c / (Real.log c)^2 ≤ m) (factorization : m = comp*old*newIndex)",
            "(C₂*η^2/C₁) * N ^ (2+δ-(1+δ)*(ε+2*η)) ≤ newIndex")),
        "QuarticBound: uniform bound on finite sets of affine points, all nonzero a, b, t": all(s in w(4703, 4705) for s in (
            "∀ α β t : F, α ≠ 0 → β ≠ 0 → t ≠ 0 → ∀ S : Finset (F × F),", "(∀ z ∈ S, α*z.1^4 - β*z.2^4 = t) → S.card ≤ G")),
        "lossConstant G = max 2 ((32 G)^(1/11))": "def lossConstant (G : ℕ) : ℝ := max 2 ((32*(G:ℝ))^(1/11 : ℝ))" in w(4819, 4819),
        "asymmetric is conditional on QuarticBound": "(quartics : QuarticBound F G)" in w(4841, 4842)
        and "loss A B C ≤ lossConstant G * (N : ℝ)^(10/11 : ℝ)" in w(4844, 4844),
        "balanced: N^(12/11)/K <= max(#(A+A), #(AA))": "(lossConstant G)⁻¹*(A.card : ℝ)^(12/11 : ℝ) ≤ max ((A+A).card : ℝ) "
        "((A*A).card : ℝ)" in w(4885, 4885),
        "quartic_bound_of_uniform takes UniformMordellCount.Statement as a hypothesis":
            "(um : UniformMordellCount.Statement) (models : QuarticModels F)" in w(4914, 4914),
        "QuarticCharts is a Prop-valued hypothesis (smooth completion with chart and adjoint forms)":
            "def QuarticCharts (F : Type) [Field F] : Prop :=" in w(5168, 5168)
            and "Nonempty (D.forms ≃ₗ[F] MvPolynomial.homogeneousSubmodule (Fin 3) F 1)" in w(5173, 5173),
        "uniform_from_quartic_charts: Uniform Mordell and charts are hypotheses":
            "(um : UniformMordellCount.Statement) (charts : QuarticCharts F)" in w(5182, 5182),
        "archive ThreeSets clause: N^(-(1/(n+1)))": "(N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨" in es(46, 46)
        and "def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)" in es(52, 52),
        "archive SumProductWith requires 0 not in A and C (not B)": "(0 : F) ∉ A → (0 : F) ∉ C →" in es(44, 44),
        "scalar_frobenius_factor uses the archive IsEulerFactor": "(factor : IsEulerFactor ρ v P)" in w(1415, 1415),
    }


def author_report_anchors() -> dict:
    text = pin_blob(AUTHOR_REPORT_REL).decode()
    base = Path(AUTHOR_REPORT_REL).parent
    links = re.findall(r"\]\(([^)\s#]+)(?:#L(\d+)(?:-L(\d+))?)?\)", text)
    rows, missing = [], []
    for target, lo, hi in links:
        rel = os.path.normpath(str(base / target))
        present = subprocess.run(["git", "-C", str(REPO), "cat-file", "-e", f"{PIN}:{rel}"], capture_output=True).returncode == 0
        if not present:
            missing.append(rel)
        if not lo:
            continue
        data = pin_blob(rel).decode("utf-8", "replace") if present else None
        lines = data.splitlines() if data is not None else []
        a, b = int(lo), int(hi or lo)
        first = lines[a - 1] if data is not None and 0 < a <= len(lines) else None
        kind = ("declaration" if first is not None and rel.endswith(".lean") and DECL_RE.match(first) else
                "python-def" if first is not None and rel.endswith(".py") and first.startswith("def ") else
                "blank" if first is not None and not first.strip() else "other")
        rows.append({"target": rel, "lines": [a, b], "in_range": data is not None and 0 < a <= b <= len(lines),
                     "kind": kind})
    return {"links": len(links), "anchored": len(rows), "missing_targets": sorted(set(missing)),
            "lean_declaration_anchors": sum(r["kind"] == "declaration" for r in rows),
            "out_of_range": [r for r in rows if not r["in_range"]],
            "non_declaration": [[r["target"], r["lines"][0], r["kind"]] for r in rows if r["kind"] != "declaration"]}


# the author report's anchors that do not sit on a declaration (classified by hand from the pinned text):
# five Fable/ledger/Markdown anchors and one Lean line inside a definition body
AUTHOR_NON_DECLARATION = [
    ["attacks/lean_direct/" + MODULE + ".lean", 1938, "other"],  # body of `Orders.a5Raw` (L1937)
    ["STRENGTH_LEDGER.md", 13, "blank"],  # between the section heading (L12) and the table (L14)
]


def stage_spec(ctx: Ctx) -> dict:
    problems: list[str] = []
    sources = {MODULE: pin_blob(MODULE_REL).decode(), CONSUMER: pin_blob(CONSUMER_REL).decode()}
    rep: dict = {"time_utc": now_utc()}
    for name, text in sources.items():
        stripped = strip_comments(text)
        tokens = {t: len(re.findall(t, stripped)) for t in HYGIENE_TOKENS}
        allowed = ALLOWED_TOKENS.get(name, {})
        bad = {t: n for t, n in tokens.items() if n != allowed.get(t, 0)}
        c = census(text)
        opts = [[i, l.strip()] for i, l in enumerate(text.splitlines(), 1) if l.strip().startswith("set_option")]
        rep[name] = {"bytes": len(text.encode()), "lines": text.count("\n"), "imports": imports_of(text),
                     "census": c, "tokens": {t: n for t, n in tokens.items() if n}, "set_options": opts}
        if bad:
            problems.append(f"{name}: hygiene tokens {bad}")
        if c != DECL_CENSUS[name]:
            problems.append(f"{name}: census {c}")
        if opts != SET_OPTIONS[name]:
            problems.append(f"{name}: set_option lines {opts}")
        print(f"[spec] {name}: {rep[name]['bytes']} B, {rep[name]['lines']} lines, imports {rep[name]['imports']}, "
              f"census {c}, tokens {rep[name]['tokens']}, set_option {opts}")
    lines = sources[MODULE].splitlines()
    decl = r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*{kw}\s+(?:\S+\.)?{name}(?![\w'₀-₉])"
    bad_anchor = [f"{n}:{ln}" for n, (ln, kw) in list(SPEC_ANCHORS.items()) + [(n, (ln, kw)) for n, ln, kw in SPEC_ANCHORS_EXTRA]
                  if not anchor_ok(lines, ln, decl.format(kw=kw, name=re.escape(n)))]
    clines = sources[CONSUMER].splitlines()
    bad_boundary = [n for n, ln in CONSUMER_BOUNDARY.items() if not anchor_ok(clines, ln, rf"^theorem {re.escape(n)}\b")]
    checks_ = sum(1 for l in clines if re.match(r"\s*theorem check_", l))
    boundary_public = [m.group(1) for m in re.finditer(r"(?m)^theorem (\w+)", sources[CONSUMER]) if not m.group(1).startswith("check_")]
    members, _ = tar_members((REPO / TAR_REL).read_bytes())
    arch = {Path(n).stem: d.decode().splitlines() for n, d in members.items()}
    bad_archive = [f"{m}:{ln}" for m, ln, pat in ARCHIVE_ANCHORS if not anchor_ok(arch[m], ln, pat)]
    definitional = module_definitional(lines, arch)
    for k, v in definitional.items():
        if not v:
            problems.append(f"definitional text: {k}")
    refs = {}
    for rel, rows in REFERENCE_TEXT.items():
        rl = pin_blob(rel).decode().splitlines()
        refs[rel] = {str(ln): (all(s in rl[ln - 1] for s in subs) if subs else rl[ln - 1].strip() == "") for ln, subs in rows}
        for ln, ok in refs[rel].items():
            if not ok:
                problems.append(f"reference text {rel}:{ln}")
    authors = author_report_anchors()
    # the archive TAR is an untracked input: its link resolves in the working tree, where custody verifies it
    tar_path = REPO / TAR_REL
    authors["untracked_targets"] = [m for m in authors["missing_targets"] if m == TAR_REL and tar_path.is_file()
                                    and sha(tar_path.read_bytes()) == TAR_SHA]
    authors["missing_targets"] = [m for m in authors["missing_targets"] if m not in authors["untracked_targets"]]
    unexpected = [r for r in authors["non_declaration"] if r[0].endswith(".lean") and r not in AUTHOR_NON_DECLARATION]
    rep.update(spec_anchors=len(SPEC_ANCHORS) + len(SPEC_ANCHORS_EXTRA), bad_spec_anchors=bad_anchor,
               consumer_check_theorems=checks_, consumer_boundary=boundary_public, bad_boundary=bad_boundary,
               archive_anchors=len(ARCHIVE_ANCHORS), bad_archive=bad_archive, definitional=definitional,
               reference_text=refs, author_report=authors)
    if bad_anchor or bad_boundary or bad_archive:
        problems.append(f"anchors: {bad_anchor} {bad_boundary} {bad_archive}")
    if checks_ != 203 or sorted(boundary_public) != sorted(CONSUMER_BOUNDARY):
        problems.append(f"consumer: {checks_} check_ theorems, boundary {boundary_public}")
    if authors["out_of_range"] or authors["missing_targets"] or unexpected:
        problems.append(f"author anchors: out of range {authors['out_of_range']}, missing {authors['missing_targets']}, "
                        f"unexpected {unexpected}")
    print(f"[spec] {rep['spec_anchors']} Module #96 anchors, {len(CONSUMER_BOUNDARY)} consumer boundary theorems, "
          f"{len(ARCHIVE_ANCHORS)} archive anchors checked; bad {bad_anchor + bad_boundary + bad_archive}")
    print(f"[spec] consumer: {checks_} check_ theorems + {len(boundary_public)} boundary theorems")
    print(f"[spec] author report: {authors['links']} links ({len(authors['missing_targets'])} targets missing at the pin, untracked but verified {authors['untracked_targets']}), "
          f"{authors['anchored']} line anchors, {authors['lean_declaration_anchors']} on Lean declarations; "
          f"not on a declaration: {authors['non_declaration']}")
    for k, v in definitional.items():
        print(f"[spec] {'ok ' if v else 'BAD'} {k}")
    for rel, r in refs.items():
        print(f"[spec] reference text {rel}: {sum(r.values())}/{len(r)} anchored lines as expected")
    rep["problems"] = problems
    if ctx.work is not None:
        ctx.need_work()
        write_json(ctx.work / "receipts" / "spec.json", rep)
    print(f"[spec] {'OK' if not problems else 'FAILED ' + str(problems)}")
    if problems:
        raise SystemExit(1)
    return rep


# ------------------------------------------------------------------------------------------ autoimplicit

def stage_autoimplicit(ctx: Ctx) -> dict:
    """Diagnostic: Module #96 does not set `autoImplicit false` (the Lean default `true` applies). A copy with
    `set_option autoImplicit false` inserted after the import block is compiled strictly against the fresh
    objects; success shows that no declaration relies on an auto-bound implicit. The copy is never kept."""
    work = ctx.need_work()
    lean_bin, cache_lib = ctx.toolkit_config()
    lib, attempt, _ = verified_fresh_lib(ctx)
    text = pin_blob(MODULE_REL).decode()
    lines = text.splitlines(keepends=True)
    last_import = max(i for i, l in enumerate(lines) if l.startswith("import "))
    patched = "".join(lines[:last_import + 1]) + "set_option autoImplicit false\n" + "".join(lines[last_import + 1:])
    with tempfile.TemporaryDirectory(prefix="gateb33_ai_", dir=work / "tmp") as td:
        td = Path(td)
        link_official_deps(cache_lib, td / "deps")
        f = td / f"{MODULE}.lean"
        f.write_text(patched, encoding="utf-8")
        env = lean_env(lean_bin, [lib, td / "deps"])
        rc, dt, log = run([str(lean_bin), "-j4", "-DwarningAsError=true", f"--root={td}", str(f)], td, env, 3600)
        log = sanitize(log, td, lib)
    w, e = count_diags(log)
    row = {"module": MODULE, "inserted_after_line": last_import + 1, "patched_sha256": sha(patched.encode()),
           "fresh_attempt": attempt, "exit": rc, "seconds": dt, "warnings": w, "errors": e,
           "log_tail": log[-2000:], "ok": rc == 0 and w == 0 and e == 0, "time_utc": now_utc()}
    digest = write_json(work / "receipts" / "autoimplicit.json", row)
    print(f"[autoimplicit] {MODULE} with autoImplicit false after line {last_import + 1}: exit {rc} in {dt}s, "
          f"w{w} e{e}; receipt {digest}")
    if not row["ok"]:
        print(log[-4000:])
        raise SystemExit(1)
    return row


# ---------------------------------------------------------------------------------------------- receipts

def receipt_figures(ctx: Ctx) -> tuple[dict, bool]:
    """The figures the report quotes, re-read from the durable receipts, and whether every receipt is ok."""
    work = ctx.need_work()
    rd = lambda name: json.loads((work / "receipts" / name).read_text())  # noqa: E731
    tk = rd("toolkit_verify_all.json")
    meta = rd("toolkit_meta.json")
    rows = {Path(r["file"]).stem: r for r in tk["results"]}
    _, attempt, fresh = verified_fresh_lib(ctx)
    frows = {r["module"]: r for r in fresh["rows"]}
    wm, wc = rd(f"walker_{MODULE}.json"), rd(f"walker_{CONSUMER}.json")
    ctl, cons = rd("controls.json"), rd("auditor_consumer.json")
    ks, ai = rd("toolkit_strict.json"), rd("autoimplicit.json")
    # the toolkit's `init-statements` archive objects against the fresh rebuild (all eleven, incl. the three new ones)
    arch_rows = [r for r in fresh["rows"] if r["kind"] == "archive"]
    kit_lib = work / "toolkit-work" / "lib"
    arch_equal = sum((kit_lib / f"{r['module']}.olean").is_file()
                     and sha((kit_lib / f"{r['module']}.olean").read_bytes()) == r["olean_sha256"] for r in arch_rows)
    got = {
        "toolkit passed": (tk["passed"], tk["total"]),
        "toolkit sha256": meta["toolkit_sha256"],
        "toolkit M96 compile/replay/audit s": (rows[MODULE]["seconds"], rows[MODULE]["replay_seconds"], rows[MODULE]["axiom_seconds"]),
        "toolkit M96 decls/theorems/controls": (rows[MODULE]["stored_decls_audited"], rows[MODULE]["theorems_audited"],
                                                rows[MODULE]["positive_controls_checked"]),
        "toolkit consumer compile/replay/audit s": (rows[CONSUMER]["seconds"], rows[CONSUMER]["replay_seconds"],
                                                    rows[CONSUMER]["axiom_seconds"]),
        "toolkit consumer decls/theorems/controls": (rows[CONSUMER]["stored_decls_audited"], rows[CONSUMER]["theorems_audited"],
                                                     rows[CONSUMER]["positive_controls_checked"]),
        "toolkit objects": (rows[MODULE]["olean_sha256"], rows[CONSUMER]["olean_sha256"]),
        "fresh attempt / wall s": (attempt, fresh["wall_seconds"]),
        "fresh M96 compile/replay s": (frows[MODULE]["compile_seconds"], frows[MODULE]["replay_seconds"]),
        "fresh consumer compile/replay s": (frows[CONSUMER]["compile_seconds"], frows[CONSUMER]["replay_seconds"]),
        "fresh objects": (frows[MODULE]["olean_sha256"], frows[CONSUMER]["olean_sha256"]),
        "fresh prerequisites equal Audit #32": sum(bool(r.get("equals_certified_audit32")) for r in fresh["rows"]),
        "walker M96 s / figures": (wm["seconds"], wm["figures"]["owned"], wm["figures"]["closure"]),
        "walker consumer s / figures": (wc["seconds"], wc["figures"]["owned"], wc["figures"]["closure"]),
        "controls ok": (sum(r["ok"] for r in ctl["rows"]), len(ctl["rows"])),
        "auditor consumer": (cons["compile_exit"], cons["warnings"], cons["errors"], cons["replay_exit"], cons["counts"]),
        "auditor consumer s / object": (cons["compile_seconds"], cons["replay_seconds"], cons["olean_sha256"]),
        "kitstrict M96 / consumer compile, replay s, warnings, errors, object = verify-all":
            [[r["compile_seconds"], r["replay_seconds"], r["warnings"], r["errors"], r["equals_verify_all"]]
             for r in sorted(ks["rows"], key=lambda r: r["module"] != MODULE)],
        "autoimplicit off": (ai["exit"], ai["warnings"], ai["errors"], ai["seconds"]),
        "toolkit archive objects = fresh": (arch_equal, len(arch_rows)),
    }
    ok = (tk["failed"] == 0 and wm["ok"] and wc["ok"] and ctl["ok"] and cons["ok"] and ks["ok"] and ai["ok"]
          and arch_equal == len(arch_rows) == 11)
    return got, ok


def stage_receipts(ctx: Ctx) -> dict:
    """Re-read the durable receipts and compare them with the figures quoted in the report."""
    got, receipts_ok = receipt_figures(ctx)
    expected = EXPECTED_FIGURES
    drift = {k: (got[k], expected.get(k)) for k in got if expected.get(k) != _jsonish(got[k])}
    drift.update({k: (None, v) for k, v in expected.items() if k not in got})
    for k, v in got.items():
        print(f"[receipts] {'ok ' if k not in drift else 'BAD'} {k}: {v}")
    ok = not drift and receipts_ok
    if not ok:
        print(f"[receipts] drift {drift}")
        raise SystemExit(1)
    return got


def _jsonish(v):
    return json.loads(json.dumps(v))


# ------------------------------------------------------------------------------------------ deliverables

def h1_patterns() -> list[str]:
    """Spellings of the two sealed holdout curves, built at run time from the pinned source line.

    Nothing derived from that line is printed or written; callers receive only hit counts."""
    review = pin_blob(H1_SOURCE_REL).decode().splitlines()
    line = next(l for l in review if "H1 (Z1)" in l)
    pairs = [(b or "1", c) for b, c in re.findall(r"y\^2=x\^3\+(\d*)x\+(\d+)", line)]
    assert len(pairs) == 2, "expected two holdout equations"
    return h1_spellings(pairs)


def h1_spellings(pairs: list[tuple[str, str]]) -> list[str]:
    pats = []
    for b, c in pairs:
        bx = "" if b == "1" else b
        pats += [rf"x\s*\^\s*3\s*\+\s*{bx}\s*\*?\s*x\s*\+\s*{c}(?![0-9])", rf"x³\s*\+\s*{bx}\s*\*?\s*x\s*\+\s*{c}(?![0-9])",
                 rf"chartY\s*\(?\s*\(?{b}\s*(?::[^)]*)?\)?\s*\)?\s+\(?{c}(?![0-9])", rf"short\s+\(?{b}\)?\s+\(?{c}(?![0-9])",
                 rf"⟨\s*0\s*,\s*0\s*,\s*0\s*,\s*{b}\s*,\s*{c}\s*⟩", rf"\(\s*{b}\s*,\s*{c}\s*\)",
                 rf"B\s*=\s*{b}\s*∧\s*C\s*=\s*{c}(?![0-9])"]
    return pats


def h1_count(text: str, pats: list[str]) -> int:
    return sum(len(re.findall(p, text)) for p in pats)


def deliverable_paths() -> list[Path]:
    paths = [REPO / REPORT_REL, REPO / SELF_REL]
    for d in ("inbox", "archive_inbox"):
        paths += sorted((REPO / "wiki" / d).glob(f"*_{INBOX_AGENT}_*.md"))
    return paths


def link_problems(path: Path) -> tuple[int, int, list[str]]:
    text = path.read_text(encoding="utf-8")
    bad, n_links, n_anchors = [], 0, 0
    for target, lo, hi in re.findall(r"\]\(([^)\s#]+)(?:#L(\d+)(?:-L(\d+))?)?\)", text):
        if re.match(r"[a-z]+:", target):
            continue
        n_links += 1
        p = (path.parent / target).resolve()
        if not p.exists():
            bad.append(f"missing {target}")
            continue
        if lo:
            n_anchors += 1
            n = len(p.read_text(encoding="utf-8", errors="replace").splitlines())
            if not (0 < int(lo) <= int(hi or lo) <= n):
                bad.append(f"anchor out of range {target}#L{lo}")
    return n_links, n_anchors, bad


def stage_deliverables(ctx: Ctx) -> dict:
    problems, rows = [], []
    pats = h1_patterns()
    control = h1_count(pin_blob(H1_SOURCE_REL).decode(), pats)
    self_sha = sha((REPO / SELF_REL).read_bytes()) if (REPO / SELF_REL).is_file() else None
    for p in deliverable_paths():
        if not p.is_file():
            problems.append(f"missing deliverable {p.relative_to(REPO)}")
            continue
        text = p.read_text(encoding="utf-8")
        priv = len(PRIVACY_RE.findall(text))
        h1 = h1_count(text, pats)
        row = {"file": str(p.relative_to(REPO)), "bytes": len(text.encode()), "sha256": sha(text.encode()),
               "privacy_hits": priv, "h1_hits": h1,
               "tracked": git("ls-files", "--", str(p.relative_to(REPO))).strip() != ""}
        if p.suffix == ".md":
            row["links"], row["anchors"], bad = link_problems(p)
            if bad:
                problems.append(f"{row['file']}: {bad}")
        rows.append(row)
        if priv or h1 or row["tracked"]:
            problems.append(f"{row['file']}: privacy {priv}, H1 {h1}, tracked {row['tracked']}")
    report = REPO / REPORT_REL
    if report.is_file() and self_sha and self_sha not in report.read_text(encoding="utf-8"):
        problems.append("the report does not quote this script's SHA-256")
    if control < 1:
        problems.append("H1 positive control found nothing")
    for r in rows:
        print(f"[deliverables] {r['file']}: {r['bytes']} B sha256 {r['sha256']}; privacy {r['privacy_hits']}, "
              f"H1 {r['h1_hits']}, links {r.get('links')}, anchors {r.get('anchors')}, tracked {r['tracked']}")
    print(f"[deliverables] script sha256 {self_sha}; H1 patterns {len(pats)}, positive control hits {control}")
    print(f"[deliverables] {'OK' if not problems else 'FAILED ' + str(problems)}")
    if problems:
        raise SystemExit(1)
    return {"rows": rows, "h1_patterns": len(pats), "h1_control": control}


# ---------------------------------------------------------------------------------------------- selftest

def selftest(ctx: Ctx) -> int:
    results: list[tuple[str, bool]] = []

    def t(label: str, ok) -> None:
        results.append((label, bool(ok)))

    clean = {"module": "M", "reference": "M", "owned": 2, "header_table_agrees": True, "header_table_self_consistent": True,
             "closureA_unresolved": None, "closureB_unresolved": None, "closureA_axioms": ["propext"],
             "closureB_axioms": ["propext"], "safe_closure_axioms": ["propext"], "closureA_forbidden": [],
             "closureB_forbidden": [], "closure_archive_statements": [], "closure_any_statement_named": [],
             "closure_native_names": [], "flagged": [], "non_safe_in_safe_closure": [], "archive_namespace_bad": [],
             "walker_vs_collect_mismatches": [], "failed_controls": [], "arrow_hits": [], "arrow_undecided": [],
             "non_safe_referrers": [], "controls": [], "archive_modules_imported": []}
    decls = [["M.a", "theorem", "public", "[propext]"], ["M.b", "def", "public", "[]"]]
    t("walker_problems: clean report passes", walker_problems(clean, decls) == [])
    mutations = {
        "sorryAx in closure": ({"closureA_axioms": ["propext", "sorryAx"], "closureA_forbidden": ["sorryAx"]}, "forbidden:"),
        "custom axiom": ({"closureB_axioms": ["propext", "M.ax"]}, "nonstandard-axiom:"),
        "archive placeholder": ({"closure_archive_statements": ["X.statement"]}, "archive-statement:"),
        "native name": ({"closure_native_names": ["M.a._nativeDecide_1"]}, "native:"),
        "header mismatch": ({"header_table_agrees": False}, "header-table-disagrees"),
        "unsafe flag": ({"flagged": ["unsafe M.u"]}, "flagged:"),
        "safe referrer of a partial twin": ({"non_safe_referrers": [{"constant": "M.f._unsafe_rec",
                                                                     "all_referrers_non_safe": False}]}, "safe-referrer:"),
        "missing placeholder control": ({"archive_modules_imported": ["X"]}, "controls-missing"),
        "arrow between statements": ({"arrow_hits": ["M.a : X.Statement → Y.Statement (syntactic)"]}, "arrow:"),
        "collectAxioms disagreement": ({"walker_vs_collect_mismatches": ["M.a: walker [] collect [propext]"]}, "collect-mismatch:"),
    }
    for label, (patch, prefix) in mutations.items():
        t(f"walker_problems: {label} is caught", any(q.startswith(prefix) for q in walker_problems({**clean, **patch}, decls)))
    t("walker_problems: declaration with sorryAx is caught",
      any(q.startswith("declaration-axioms:") for q in walker_problems(clean, [decls[0], ["M.b", "def", "public", "[sorryAx]"]])))
    t("walker_problems: missing DECL line is caught", any(q.startswith("decl-lines:") for q in walker_problems(clean, decls[:1])))
    src = b"theorem other : True := trivial\n\ntheorem statement : Statement := sorry\n"
    t("archive sorry warning (backticks) accepted",
      sorry_warning_is_placeholder("X.lean:3:8: warning: declaration uses `sorry`", src, "X"))
    t("archive sorry warning (quotes) accepted", sorry_warning_is_placeholder("X.lean:3:8: warning: declaration uses 'sorry'", src, "X"))
    t("archive sorry warning on another line rejected",
      not sorry_warning_is_placeholder("X.lean:1:8: warning: declaration uses `sorry`", src, "X"))
    t("two warnings rejected", not sorry_warning_is_placeholder(
        "X.lean:3:8: warning: declaration uses `sorry`\nX.lean:1:1: warning: unused variable", src, "X"))
    tokens = ["/" + "Users" + "/", "/" + "Volumes" + "/", "/" + "tmp" + "/", "/" + ".vol" + "/", "sand" + "box:",
              "artus" + "@", "LY" + "TIQ", "Perc" + "ivio", "operator" + "@"]
    t("privacy regex catches each forbidden token (case-insensitive)", all(PRIVACY_RE.search("x " + s + " y") for s in tokens))
    t("privacy regex ignores neutral text", not PRIVACY_RE.search("tempfile.TemporaryDirectory() under the work dir"))
    me = Path(__file__).read_text(encoding="utf-8")
    t("this script has no privacy hits", not PRIVACY_RE.search(me))
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tf:
        info = tarfile.TarInfo("../escape.lean")
        info.size = 1
        tf.addfile(info, io.BytesIO(b"x"))
    try:
        tar_members(buf.getvalue())
        t("unsafe TAR member rejected", False)
    except ValueError:
        t("unsafe TAR member rejected", True)
    t("imports_of parses a header", imports_of("import A\nimport B C\n\n-- c\ntheorem x : True := trivial\n") == ["A", "B", "C"])
    t("strip_comments removes nested comments", strip_comments("a /- b /- c -/ d -/ e -- f\ng").split() == ["a", "e", "g"])
    t("census sees private and public theorems",
      census("theorem a : True := trivial\nprivate theorem b : True := trivial\n") == {"theorem public": 1, "theorem private": 1})
    t("ceil_q: ceil(9/2) = 5, ceil(-9/2) = -4, ceil(9) = 9",
      (ceil_q(Fraction(9, 2)), ceil_q(Fraction(-9, 2)), ceil_q(Fraction(9))) == (5, -4, 9))
    t("weierstrass: y^2 = x^3 - x has disc 64 and c4 = 48; y^2 + y = x^3 - x has disc 37",
      (weierstrass(0, 0, 0, -1, 0)["disc"], weierstrass(0, 0, 0, -1, 0)["c4"], weierstrass(0, 0, 1, -1, 0)["disc"]) == (64, 48, 37))
    t("vp: v2(96) = 5, v5(-10800) = 2, v2(3/8) = -3", (vp(2, 96), vp(5, -10800), vp(2, Fraction(3, 8))) == (5, 2, -3))
    t("raynaud_budget truncates u - 1 and e - 1 at zero", raynaud_budget(0, 0, 1, 1, 1) == 0 and raynaud_budget(1, 1, 1, 1, 1) == 0)
    t("feasible: (1,1) is in cone{(1,0),(0,1)}; (1,-1) is not; (2,3) is in cone{(1,1),(0,1)}",
      feasible([(1, 0), (0, 1)], (1, 1)) and not feasible([(1, 0), (0, 1)], (1, -1)) and feasible([(1, 1), (0, 1)], (2, 3)))
    s3 = Group(list(itertools.permutations(range(3))), perm_mul)
    t("Group: S3 has 3 conjugacy classes and 6 subgroups", len(s3.classes()) == 3 and len(s3.subgroups()) == 6)
    stand_in = h1_spellings([("5", "7")])  # a stand-in pair, never the holdout
    t("H1 spellings catch a stand-in curve in several forms",
      h1_count("y^2 = x^3 + 5x + 7, chartY (5) 7, (5, 7), ⟨0,0,0,5,7⟩", stand_in) >= 4)
    t("H1 spellings ignore a different curve", h1_count("y^2 = x^3 + 5x + 71 and x^3 - x", stand_in) == 0)
    t("H1 source line yields two pairs (count only)", len(h1_patterns()) == 14)
    t("walker template has every placeholder", all(k in WALKER_LEAN for k in ("TARGET_MODULE", "REFERENCE_MODULE",
                                                                              "ARCHIVE_MODULE_NAMES", "AUDIT_HEARTBEATS")))
    t("auditor consumer imports Module #96 and the author consumer",
      imports_of(AUDITOR_CONSUMER_LEAN)[:2] == [MODULE, CONSUMER])
    t("control modules: one clean, six bad", sum(1 for _, _, e in CONTROL_MODULES if not e) == 1 and len(CONTROL_MODULES) == 7)
    try:
        import sympy as sp
    except ImportError:
        sp = None
        print("[selftest] finite-group mutation tests skipped (they need SymPy)")
    if sp is not None:
        text = pin_blob(MODULE_REL).decode()

        def fg(src: str) -> dict:
            got: dict = {}
            try:
                finite_group_checks(sp, src, lambda label, ok: got.__setitem__(label, bool(ok)))
            except Exception as exc:  # a mutation may also break an assertion inside the recomputation
                got["raised"] = type(exc).__name__
            return got

        def flips(old: str, new: str, prefix: str) -> bool:
            assert text.count(old) >= 1, old
            got = fg(text.replace(old, new, 1))
            return "raised" in got or any(not ok for label, ok in got.items() if label.startswith(prefix))
        base = fg(text)
        t("finite groups: the pinned text passes every check", base and all(base.values()) and "raised" not in base)
        t("finite groups: a mutated A5 table entry is rejected",
          flips("![3, 0, -1, ⟨0,1⟩, ⟨1,-1⟩],", "![3, 0, -1, ⟨1,0⟩, ⟨1,-1⟩],", "A5: every tabulated row"))
        t("finite groups: a mutated entire cutoff is rejected", flips("![4, 4, 2, 1] i", "![4, 4, 2, 2] i", "A5 entire"))
        a5raw = lean_block(text, "def a5Raw")
        t("finite groups: a mutated raw A5 inequality is rejected",
          flips(a5raw, a5raw.replace("0 ≤ w 1 + w 2 ∧", "0 ≤ w 1 + w 4 ∧", 1), "A5: 59 subgroups"))
        t("finite groups: a mutated spin entry is rejected",
          flips("![!![0, 1, 0, 0, 0, 0, 0, 0, 0;", "![!![0, 2, 0, 0, 0, 0, 0, 0, 0;", "SL(2,5): spin matrices"))
    t("embedded Lean sources have no privacy hits", not PRIVACY_RE.search(WALKER_LEAN + AUDITOR_CONSUMER_LEAN))
    failed = [l for l, ok in results if not ok]
    for label, ok in results:
        print(f"[selftest] {'ok ' if ok else 'BAD'} {label}")
    print(f"[selftest] python: {len(results) - len(failed)}/{len(results)} pass")
    if failed:
        return 1
    if ctx.work is not None:
        stage_controls(ctx)
        print("[selftest] Lean controls pass")
    else:
        print("[selftest] Lean controls skipped (pass --work to run them)")
    return 0


# ------------------------------------------------------------------------------------------------- main

STAGES = {"custody": None, "toolkit": stage_toolkit, "kitstrict": stage_kitstrict, "fresh": stage_fresh, "walker": stage_walker,
          "controls": stage_controls, "consumer": stage_consumer, "sympy": stage_sympy, "spec": stage_spec,
          "autoimplicit": stage_autoimplicit, "receipts": stage_receipts, "deliverables": stage_deliverables}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--work", type=Path, default=Path(os.environ["GATEB33_WORK"]) if os.environ.get("GATEB33_WORK") else None)
    ap.add_argument("--stage", action="append", choices=sorted(STAGES), default=None)
    ap.add_argument("--label", default="default")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    ctx = Ctx(args.work.resolve() if args.work else None)
    if args.selftest:
        return selftest(ctx)
    stages = args.stage or (["custody", "sympy", "spec"] + (["receipts"] if ctx.work else []) + ["deliverables"])
    for s in stages:
        t0 = time.monotonic()
        if s == "custody":
            stage_custody(ctx, args.label)
        else:
            STAGES[s](ctx)
        print(f"[{s}] stage finished in {round(time.monotonic() - t0, 3)}s", flush=True)
    return 0


# ------------------------------------------------------------------------------- figures quoted in the report

EXPECTED_FIGURES: dict = {
    "toolkit passed": [11, 11],
    "toolkit sha256": "ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9",
    "toolkit M96 compile/replay/audit s": [67.935, 33.162, 6.851],
    "toolkit M96 decls/theorems/controls": [1025, 721, 11],
    "toolkit consumer compile/replay/audit s": [10.522, 4.315, 6.771],
    "toolkit consumer decls/theorems/controls": [780, 775, 11],
    "toolkit objects": ["dede9d092ab8b77ff496237193f690d5fd3dbf883f81246c4c7a87f1ad3c783a", "0836995555df3ae2f975911f7a70e0ea920db97954f44c6e318076fe7ab0f28a"],
    "fresh attempt / wall s": [1, 559.644],
    "fresh M96 compile/replay s": [57.587, 33.247],
    "fresh consumer compile/replay s": [10.373, 4.114],
    "fresh objects": ["dede9d092ab8b77ff496237193f690d5fd3dbf883f81246c4c7a87f1ad3c783a", "0836995555df3ae2f975911f7a70e0ea920db97954f44c6e318076fe7ab0f28a"],
    "fresh prerequisites equal Audit #32": 17,
    "walker M96 s / figures": [103.596, 1025, 87145],
    "walker consumer s / figures": [104.312, 780, 87881],
    "controls ok": [7, 7],
    "auditor consumer": [0, 0, 0, 0, {"GATEB33-LITERAL-OK": 39, "GATEB33-LITERAL-REJECT-OK": 5, "GATEB33-NO-STORED-PROOF-OK": 44, "GATEB33-STORED-PROOF-FOUND-OK": 4}],
    "auditor consumer s / object": [4.752, 3.891, "b0809c805629d4d75ab90d49bb83253e340c52521c8b1618de61a98c970c58ca"],
    "kitstrict M96 / consumer compile, replay s, warnings, errors, object = verify-all": [[55.25, 31.303, 0, 0, True], [10.204, 4.623, 0, 0, True]],
    "autoimplicit off": [0, 0, 0, 82.101],
    "toolkit archive objects = fresh": [11, 11],
}


# ----------------------------------------------------------------------------------------- embedded Lean

WALKER_LEAN = r'''import «TARGET_MODULE»
import Lean

/-!
Gate-B #33 independent kernel-environment walker (auditor-authored).

It reads the kernel environment of the imported object only. It enumerates the constants owned by
the audited module from the kernel constant map and compares them with the module's header table.
It computes two transitive closures from all owned constants:

* closure A follows exactly `ConstantInfo.getUsedConstantsAsSet` (types and bodies);
* closure B adds constructors, recursor rules and the mutual families of inductive types.

It reports the exact axiom union of each closure, every forbidden constant, every archive
`statement` placeholder reached, per-declaration axiom sets (closure B, by fixpoint) against
`Lean.collectAxioms`, and the positive controls: every imported archive placeholder must reach
`sorryAx` under the same walker. In consumer mode it also matches each owned theorem with the
reference-module theorem it restates.
-/

open Lean Elab Command Meta

namespace GateB33Walk

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Edges of closure A: exactly the brief's `ConstantInfo.getUsedConstantsAsSet`. -/
def edgesA (ci : ConstantInfo) : Array Name := ci.getUsedConstantsAsSet.toArray

/-- Edges of closure B: a superset of closure A. -/
def edgesB (ci : ConstantInfo) : Array Name :=
  let base : Array Name := ci.getUsedConstantsAsSet.toArray ++ ci.type.getUsedConstantsAsSet.toArray
  match ci with
  | .defnInfo v => base ++ v.value.getUsedConstantsAsSet.toArray
  | .thmInfo v => base ++ v.value.getUsedConstantsAsSet.toArray
  | .opaqueInfo v => base ++ v.value.getUsedConstantsAsSet.toArray
  | .inductInfo v => base ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => base.push v.induct
  | .recInfo v => v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstantsAsSet.toArray) (base ++ v.all.toArray)
  | _ => base

def lastStr : Name → String
  | .str _ s => s
  | .num _ n => toString n
  | .anonymous => ""

def sortNames (xs : Array Name) : Array Name := xs.qsort Name.lt

/-- Depth-first closure. Returns the visited set and an unresolved name, if any. -/
def closure (kenv : Kernel.Environment) (edges : ConstantInfo → Array Name) (roots : Array Name) :
    Std.HashSet Name × Option Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  let mut missing : Option Name := none
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match kenv.find? n with
      | none => if missing.isNone then missing := some n
      | some ci =>
        for d in edges ci do
          unless seen.contains d do stack := stack.push d
  return (seen, missing)

def axiomsIn (kenv : Kernel.Environment) (s : Std.HashSet Name) : Array Name :=
  sortNames <| s.toArray.filter fun n => match kenv.find? n with
    | some (.axiomInfo _) => true
    | _ => false

def oneLine (s : String) : String := " ".intercalate ((s.splitOn "\n").map (·.trimAscii.toString))

end GateB33Walk

open GateB33Walk in
set_option maxHeartbeats AUDIT_HEARTBEATS in
set_option maxRecDepth 20000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let kenv := env.checked.get
  let target : Name := `«TARGET_MODULE»
  let reference : Name := `«REFERENCE_MODULE»
  let some idx := env.getModuleIdx? target | throwError "audited module {target} is not imported"
  let refIdx? := env.getModuleIdx? reference
  let moduleNames := env.header.moduleNames
  let archives : Array Name := #[ARCHIVE_MODULE_NAMES]
  let imported := archives.filter fun a => (env.getModuleIdx? a).isSome
  let standard : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let forbidden : Array Name := #[`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]
  let isArchiveOwned (c : Name) : Bool := match env.getModuleIdxFor? c with
    | some j => archives.contains moduleNames[j.toNat]!
    | none => false

  -- (1) owned constants from the kernel map, against the header table
  let mut owned : Array Name := #[]
  for (n, _) in kenv.constants.toList do
    if env.getModuleIdxFor? n == some idx then owned := owned.push n
  owned := sortNames owned
  let data := env.header.moduleData[idx.toNat]!
  let table := sortNames data.constNames

  -- (2) kinds, visibility and hygiene flags
  let mut kinds : Std.HashMap String Nat := {}
  let mut theoremConstants := 0
  let mut publicTheorems : Array Name := #[]
  let mut publicDefs : Array Name := #[]
  let mut otherPublic : Array Name := #[]
  let mut privateTheorems := 0
  let mut privateOther := 0
  let mut auxiliary := 0
  let mut flagged : Array String := #[]
  let mut inArchiveNs : Array Name := #[]
  let mut nonSafe : Array Name := #[]
  for n in owned do
    let some ci := kenv.find? n | throwError "missing owned constant {n}"
    let k := kindOf ci
    kinds := kinds.insert k (kinds.getD k 0 + 1)
    if k == "theorem" then theoremConstants := theoremConstants + 1
    let user := (privateToUserName? n).getD n
    if user.isInternalDetail then auxiliary := auxiliary + 1
    else if isPrivateName n then
      if k == "theorem" then privateTheorems := privateTheorems + 1 else privateOther := privateOther + 1
    else if k == "theorem" then publicTheorems := publicTheorems.push n
    else if k == "def" then publicDefs := publicDefs.push n
    else otherPublic := otherPublic.push n
    if k == "axiom" then flagged := flagged.push s!"axiom {n}"
    if k == "opaque" then flagged := flagged.push s!"opaque {n}"
    if ci.isUnsafe then flagged := flagged.push s!"unsafe {n}"
    if ci.isPartial then nonSafe := nonSafe.push n
    if (Compiler.getImplementedBy? env n).isSome then flagged := flagged.push s!"implemented_by {n}"
    if isExtern env n then flagged := flagged.push s!"extern {n}"
    let s := n.toString
    if (s.splitOn "nativeDecide").length > 1 || (s.splitOn "native_decide").length > 1 then
      flagged := flagged.push s!"native {n}"
    if archives.any (·.isPrefixOf n) then inArchiveNs := inArchiveNs.push n

  -- (2b) definition safety: who refers to each non-safe owned constant, and the closure of the safe roots
  let safetyOf (c : Name) : String := match kenv.find? c with
    | some ci => if ci.isUnsafe then "unsafe" else if ci.isPartial then "partial" else "safe"
    | none => "missing"
  let mut nonSafeReferrers : Array Json := #[]
  for t in nonSafe do
    let refs := owned.filter fun n => n != t && match kenv.find? n with
      | some ci => (edgesB ci).contains t
      | none => false
    nonSafeReferrers := nonSafeReferrers.push <| Json.mkObj [("constant", toJson t.toString),
      ("referrers", toJson (refs.map fun r => s!"{r} [{safetyOf r}]")),
      ("all_referrers_non_safe", toJson (refs.all fun r => safetyOf r != "safe"))]
  let safeRoots := owned.filter fun n => safetyOf n == "safe"
  let (cloSafe, _) := closure kenv edgesB safeRoots
  let nonSafeInSafeClosure := sortNames <| cloSafe.toArray.filter fun c => safetyOf c == "unsafe" || safetyOf c == "partial"

  -- (2c) owned constants inside an archive namespace: each must be either a generated equation lemma of
  -- an archive-owned definition whose two sides are definitionally equal, or the `congr_simp` lemma that
  -- Lean realizes for an archive-owned definition, regenerated here with Lean's own generator
  -- (`mkCongrSimpCore?`, as in the reserved-name action) and compared with the stored type and universes
  let mut archiveNsAudit : Array Json := #[]
  let mut archiveNsBad : Array Name := #[]
  let congrOf (base : Name) : MetaM (Option (List Name × Expr)) := do
    let some bci := kenv.find? base | return none
    let f := mkConst base (bci.levelParams.map mkLevelParam)
    let info ← getFunInfo f
    let some thm ← mkCongrSimpCore? f info (← getCongrSimpKinds f info) | return none
    return some (bci.levelParams, thm.type)
  let congrNames := inArchiveNs.filter fun n => lastStr n == "congr_simp"
  for n in inArchiveNs do
    let some ci := kenv.find? n | continue
    let base := n.getPrefix
    let last := lastStr n
    let isCongr := last == "congr_simp"
    let generated := isCongr || last == "eq_def" ||
      (last.startsWith "eq_" && last.length > 3 && (last.toList.drop 3).all Char.isDigit)
    let baseIsArchiveDef := isArchiveOwned base && (match kenv.find? base with | some (.defnInfo _) => true | _ => false)
    let isThm := ci matches .thmInfo _
    let shape ← liftTermElabM <| tryCatchRuntimeEx (do
        if isCongr then
          let some (lps, ty) ← congrOf base | return "no-congr-lemma"
          unless lps == ci.levelParams && ty == ci.type do return "congr-differs"
          -- discrimination: the regenerated lemma of any other flagged base must differ
          for other in congrNames do
            unless other == n do
              if let some (_, ty') ← congrOf other.getPrefix then
                if ty' == ci.type then return "congr-not-discriminating"
          return "regenerated-congr-simp"
        forallTelescope ci.type fun _ body => do
          let some (_, lhs, rhs) := body.eq? | return "not-an-equation"
          unless lhs.getAppFn.constName? == some base do return "lhs-head-differs"
          if (← withoutModifyingState (isDefEq lhs rhs)) then return "defeq-unfolding" else return "not-defeq")
      (fun _ => pure "undecided")
    let ok := isThm && generated && baseIsArchiveDef &&
      (shape == "defeq-unfolding" || shape == "regenerated-congr-simp")
    unless ok do archiveNsBad := archiveNsBad.push n
    archiveNsAudit := archiveNsAudit.push <| Json.mkObj [("constant", toJson n.toString), ("theorem", toJson isThm),
      ("generated_name", toJson generated), ("base", toJson base.toString),
      ("base_is_archive_def", toJson baseIsArchiveDef), ("shape", toJson shape), ("ok", toJson ok)]

  -- (3) closures from every owned constant
  let (cloA, missA) := closure kenv edgesA owned
  let (cloB, missB) := closure kenv edgesB owned
  let axA := axiomsIn kenv cloA
  let axB := axiomsIn kenv cloB
  let forbA := forbidden.filter cloA.contains
  let forbB := forbidden.filter cloB.contains
  let stmtB := sortNames <| cloB.toArray.filter fun c => lastStr c == "statement" && isArchiveOwned c
  let stmtAny := sortNames <| cloB.toArray.filter fun c => lastStr c == "statement"
  let nativeB := sortNames <| cloB.toArray.filter fun c =>
    let s := c.toString
    (s.splitOn "nativeDecide").length > 1 || (s.splitOn "native_decide").length > 1
  let mut archiveUse : Std.HashMap String Nat := {}
  for c in cloB.toArray do
    if let some j := env.getModuleIdxFor? c then
      let m := moduleNames[j.toNat]!
      if archives.contains m then archiveUse := archiveUse.insert m.toString (archiveUse.getD m.toString 0 + 1)

  -- (4) per-declaration axiom sets on closure B by fixpoint, against `Lean.collectAxioms`
  let order := cloB.toArray
  let mut pos : Std.HashMap Name Nat := {}
  for i in [0:order.size] do pos := pos.insert order[i]! i
  let mut axBit : Std.HashMap Name Nat := {}
  for a in axB do axBit := axBit.insert a axBit.size
  -- the controls' closures add `sorryAx`; give it a bit even if the module closure lacks it
  unless axBit.contains `sorryAx do axBit := axBit.insert `sorryAx axBit.size
  if axBit.size > 60 then throwError "too many axioms: {axBit.size}"
  let deps : Array (Array Nat) := order.map fun n => match kenv.find? n with
    | some ci => (edgesB ci).filterMap pos.get?
    | none => #[]
  let mut mask : Array UInt64 := order.map fun n => match axBit.get? n with
    | some b => (1 : UInt64) <<< b.toUInt64
    | none => 0
  let mut changed := true
  let mut passes := 0
  while changed do
    changed := false
    passes := passes + 1
    for i in [0:order.size] do
      let mut m := mask[i]!
      for d in deps[i]! do m := m ||| mask[d]!
      if m != mask[i]! then
        mask := mask.set! i m
        changed := true
  let bitNames : Array Name := sortNames (axBit.toArray.map (·.1))
  let axiomsOf (n : Name) : Array Name :=
    match pos.get? n with
    | none => #[]
    | some i => bitNames.filter fun a => (mask[i]! >>> (axBit.getD a 0).toUInt64) &&& 1 == 1
  let mut collectMismatch : Array String := #[]
  let mut distribution : Std.HashMap String Nat := {}
  let mut declLines : Array String := #[]
  for n in owned do
    let w := axiomsOf n
    let c := sortNames (← Lean.collectAxioms n)
    unless w == c do collectMismatch := collectMismatch.push s!"{n}: walker {w} collect {c}"
    let key := toString w.toList
    distribution := distribution.insert key (distribution.getD key 0 + 1)
    let some ci := kenv.find? n | continue
    let user := (privateToUserName? n).getD n
    let vis := if user.isInternalDetail then "aux" else if isPrivateName n then "private" else "public"
    declLines := declLines.push s!"{n}\t{kindOf ci}\t{vis}\t{w.toList}"

  -- (5) positive controls: every imported archive placeholder reaches `sorryAx`
  let mut controls : Array Json := #[]
  let mut failedControls : Array Name := #[]
  for a in imported do
    let c := a ++ `statement
    let found := kenv.find? c
    let isThm := match found with | some (.thmInfo _) => true | _ => false
    let ownerOk := env.getModuleIdxFor? c == env.getModuleIdx? a
    let (cc, _) := closure kenv edgesA #[c]
    let (ccB, _) := closure kenv edgesB #[c]
    let collected := sortNames (← Lean.collectAxioms c)
    let ok := found.isSome && isThm && ownerOk && cc.contains `sorryAx && ccB.contains `sorryAx
      && collected.contains `sorryAx && !cloB.contains c
    unless ok do failedControls := failedControls.push c
    controls := controls.push <| Json.mkObj [("control", toJson c.toString), ("theorem", toJson isThm),
      ("owner_ok", toJson ownerOk), ("closureA_sorryAx", toJson (cc.contains `sorryAx)),
      ("closureB_sorryAx", toJson (ccB.contains `sorryAx)), ("collect", toJson (collected.map toString)),
      ("in_module_closure", toJson (cloB.contains c)), ("ok", toJson ok)]

  -- (6) stored arrows between archive statements (one premise, two curried premises, a conjunction)
  let stmts := imported.map (· ++ `Statement) |>.filter fun s => (kenv.find? s).isSome
  let mut patterns : Array (String × Expr) := #[]
  for a in stmts do
    patterns := patterns.push (s!"{a}", mkConst a)
    patterns := patterns.push (s!"¬{a}", mkNot (mkConst a))
    for b in stmts do
      if a != b then
        patterns := patterns.push (s!"{a} → {b}", mkForall `h .default (mkConst a) (mkConst b))
        for c in stmts do
          if c != a && c != b then
            patterns := patterns.push (s!"{a} → {b} → {c}",
              mkForall `h .default (mkConst a) (mkForall `h' .default (mkConst b) (mkConst c)))
            patterns := patterns.push (s!"{a} ∧ {b} → {c}",
              mkForall `h .default (mkApp2 (mkConst ``And) (mkConst a) (mkConst b)) (mkConst c))
  let mut arrowHits : Array String := #[]
  let mut arrowUndecided : Array String := #[]
  let mut comparisons := 0
  for n in owned do
    let some ci := kenv.find? n | continue
    unless ci matches .thmInfo _ do continue
    for (label, pat) in patterns do
      comparisons := comparisons + 1
      if ci.type == pat then arrowHits := arrowHits.push s!"{n} : {label} (syntactic)"
      else
        let r ← liftTermElabM <| tryCatchRuntimeEx
          (do let b ← withoutModifyingState (isDefEq ci.type pat); pure (some b)) (fun _ => pure none)
        match r with
        | none => arrowUndecided := arrowUndecided.push s!"{n} vs {label}"
        | some true => arrowHits := arrowHits.push s!"{n} : {label} (defeq)"
        | some false => pure ()

  -- (7) archive constants in stored types
  let mut typeMentions : Array Json := #[]
  for n in owned do
    let some ci := kenv.find? n | continue
    let user := (privateToUserName? n).getD n
    if user.isInternalDetail then continue
    let used := sortNames <| ci.type.getUsedConstantsAsSet.toArray.filter isArchiveOwned
    unless used.isEmpty do
      typeMentions := typeMentions.push <| Json.mkObj [("decl", toJson n.toString),
        ("archive_constants", toJson (used.map toString))]

  -- (8) consumer mode: restatements of reference-module theorems
  let mut restated : Array Json := #[]
  let mut covered : Std.HashSet Name := {}
  let mut levels : Std.HashMap String Nat := {}
  let mut refPublicTheorems : Array Name := #[]
  if let some ridx := refIdx? then
    if ridx != idx then
      for r in env.header.moduleData[ridx.toNat]!.constNames do
        let user := (privateToUserName? r).getD r
        if !user.isInternalDetail && !isPrivateName r then
          if let some (.thmInfo _) := kenv.find? r then refPublicTheorems := refPublicTheorems.push r
      for n in owned do
        let some (.thmInfo v) := kenv.find? n | continue
        let mut body := v.value
        while body.isLambda do body := body.bindingBody!
        let head := body.getAppFn
        let some r := head.constName? | continue
        unless env.getModuleIdxFor? r == some ridx do continue
        let some rci := kenv.find? r | continue
        unless rci matches .thmInfo _ do continue
        let lvl ← if v.levelParams.length != rci.levelParams.length then pure "universe-arity-differs" else do
          let rty := rci.instantiateTypeLevelParams (v.levelParams.map mkLevelParam)
          if rty == v.type then pure "alpha-equivalent"
          else
            let red ← liftTermElabM <| tryCatchRuntimeEx
              (do let b ← withoutModifyingState (withReducible (isDefEq rty v.type)); pure (some b)) (fun _ => pure none)
            if red == some true then pure "reducible-defeq"
            else
              let dft ← liftTermElabM <| tryCatchRuntimeEx
                (do let b ← withoutModifyingState (isDefEq rty v.type); pure (some b)) (fun _ => pure none)
              if dft == some true then pure "default-defeq" else pure "different"
        levels := levels.insert lvl (levels.getD lvl 0 + 1)
        if lvl == "alpha-equivalent" || lvl == "reducible-defeq" then covered := covered.insert r
        restated := restated.push <| Json.mkObj [("consumer", toJson n.toString), ("reference", toJson r.toString),
          ("level", toJson lvl), ("reference_public", toJson (refPublicTheorems.contains r))]
  let refStructures : Array Name := match refIdx? with
    | some ridx => sortNames <| env.header.moduleData[ridx.toNat]!.constNames.filter fun r => isStructure env r
    | none => #[]
  let coveredPublic := refPublicTheorems.filter covered.contains
  let uncoveredPublic := refPublicTheorems.filter fun r => !covered.contains r

  let jsonMap (m : Std.HashMap String Nat) : Json := Json.mkObj (m.toList.map fun (k, v) => (k, toJson v))
  let report := Json.mkObj [
    ("module", toJson target.toString), ("reference", toJson reference.toString),
    ("imports", toJson moduleNames.size),
    ("archive_modules_imported", toJson (imported.map toString)),
    ("owned", toJson owned.size), ("header_table", toJson table.size),
    ("header_table_agrees", toJson (owned == table)),
    ("header_table_self_consistent", toJson (data.constNames == data.constants.map (·.name))),
    ("kinds", jsonMap kinds), ("theorem_constants", toJson theoremConstants),
    ("public_theorems", toJson (publicTheorems.map toString)), ("public_defs", toJson (publicDefs.map toString)),
    ("other_public", toJson (otherPublic.map toString)), ("private_theorems", toJson privateTheorems),
    ("private_other", toJson privateOther), ("auxiliary", toJson auxiliary),
    ("flagged", toJson flagged), ("non_safe", toJson (nonSafe.map toString)),
    ("non_safe_referrers", toJson nonSafeReferrers), ("safe_roots", toJson safeRoots.size),
    ("safe_closure_size", toJson cloSafe.size),
    ("safe_closure_axioms", toJson ((axiomsIn kenv cloSafe).map toString)),
    ("non_safe_in_safe_closure", toJson (nonSafeInSafeClosure.map toString)),
    ("owned_in_archive_namespace", toJson (inArchiveNs.map toString)),
    ("archive_namespace_audit", toJson archiveNsAudit),
    ("archive_namespace_bad", toJson (archiveNsBad.map toString)),
    ("closureA_size", toJson cloA.size), ("closureB_size", toJson cloB.size),
    ("closureA_unresolved", toJson (missA.map toString)), ("closureB_unresolved", toJson (missB.map toString)),
    ("closureA_axioms", toJson (axA.map toString)), ("closureB_axioms", toJson (axB.map toString)),
    ("closure_nonstandard_axioms", toJson ((axB.filter fun a => !standard.contains a).map toString)),
    ("closureA_forbidden", toJson (forbA.map toString)), ("closureB_forbidden", toJson (forbB.map toString)),
    ("closure_archive_statements", toJson (stmtB.map toString)),
    ("closure_any_statement_named", toJson (stmtAny.map toString)),
    ("closure_native_names", toJson (nativeB.map toString)),
    ("closure_archive_use", jsonMap archiveUse),
    ("fixpoint_passes", toJson passes), ("axiom_distribution", jsonMap distribution),
    ("walker_vs_collect_mismatches", toJson collectMismatch),
    ("controls", toJson controls), ("failed_controls", toJson (failedControls.map toString)),
    ("arrow_patterns", toJson patterns.size), ("arrow_comparisons", toJson comparisons),
    ("arrow_hits", toJson arrowHits), ("arrow_undecided", toJson arrowUndecided),
    ("type_mentions", toJson typeMentions),
    ("reference_public_theorems", toJson refPublicTheorems.size),
    ("restatements", toJson restated), ("restatement_levels", jsonMap levels),
    ("reference_public_covered", toJson coveredPublic.size),
    ("reference_structures", toJson (refStructures.map toString)),
    ("reference_public_uncovered", toJson (uncoveredPublic.map toString))]
  for line in declLines do IO.println s!"DECL\t{line}"
  IO.println ("GATEB33_WALK " ++ report.compress)
'''

AUDITOR_CONSUMER_LEAN = r'''import Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct
import Wave19_M96_Consumer
import Lean

/-!
Gate-B #33 auditor consumer for Module #96 (Opus 5.5, auditor-authored).

* `#literal_type c : T` elaborates the closed term `T` written by the auditor and compares it with the
  stored kernel type of `c`, node by node up to binder names. Section variables, `include`d
  hypotheses, instance arguments and universe parameters cannot hide: an extra or missing binder is a
  mismatch. Nothing is unified against `c`.
* `#no_stored_proof M : T` fails if a constant stored by module `M` has a type definitionally equal
  to `T`; an undecided comparison also fails. `#stored_proof_found` is its positive control.
* The `example`s below are fresh kernel-checked proofs from the stored theorems: definitional
  unfoldings of the module's predicates, numeric thresholds on both sides of each cut, a corollary for
  the archive's own height, and concrete non-vacuity instances.
-/

namespace GateB33Tools
open Lean Elab Command Meta

def ownerOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `consumer

/-- Structural equality up to binder names (binder annotations are compared). -/
partial def sameUpToBinderNames : Expr → Expr → Bool
  | .forallE _ d1 b1 i1, .forallE _ d2 b2 i2 =>
      i1 == i2 && sameUpToBinderNames d1 d2 && sameUpToBinderNames b1 b2
  | .lam _ d1 b1 i1, .lam _ d2 b2 i2 =>
      i1 == i2 && sameUpToBinderNames d1 d2 && sameUpToBinderNames b1 b2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ =>
      sameUpToBinderNames t1 t2 && sameUpToBinderNames v1 v2 && sameUpToBinderNames b1 b2
  | .app f1 a1, .app f2 a2 => sameUpToBinderNames f1 f2 && sameUpToBinderNames a1 a2
  | .mdata _ e1, .mdata _ e2 => sameUpToBinderNames e1 e2
  | .proj n1 i1 e1, .proj n2 i2 e2 => n1 == n2 && i1 == i2 && sameUpToBinderNames e1 e2
  | e1, e2 => e1.equal e2

/-- Agreement level of the stored type of theorem `n` with the closed term `t`, or `none` when they
differ. An elaboration failure of `t` is an error, never a mismatch. -/
def literalLevel (n : Name) (t : Syntax) : CommandElabM (Option String) := do
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "unknown constant {n}"
  unless ci matches .thmInfo _ do throwError "{n} is not a theorem"
  liftTermElabM do
    Term.withLevelNames ci.levelParams do
      let e ← Term.elabType t
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar || e.hasFVar then throwError "expected type is not closed: {e}"
      unless (collectLevelParams {} e).params.all ci.levelParams.contains do
        throwError "expected type uses foreign universe parameters"
      if ci.type.equal e then return some "identical"
      if sameUpToBinderNames ci.type e then return some "identical-up-to-binder-names"
      if ← withReducibleAndInstances (isDefEq ci.type e) then return some "reducible-defeq"
      return none

elab "#literal_type " id:ident " : " t:term : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  match ← literalLevel n t with
  | some lvl => logInfo m!"GATEB33-LITERAL-OK[{lvl}] {n} | owner={ownerOf (← getEnv) n}"
  | none => throwError "LITERAL-MISMATCH {n}"

/-- Negative control of `#literal_type`: a deliberately altered statement must be rejected. -/
elab "#literal_type_rejects " id:ident " : " t:term : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  match ← literalLevel n t with
  | some lvl => throwError "UNEXPECTED-LITERAL-MATCH[{lvl}] {n}"
  | none => logInfo m!"GATEB33-LITERAL-REJECT-OK {n}"

def storedProofScan (m : Name) (t : Syntax) : CommandElabM (Nat × Array Name × Array Name) := do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? m | throwError "module {m} is not imported"
  let names := env.header.moduleData[idx.toNat]!.constNames
  liftTermElabM do
    let e ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let mut hits : Array Name := #[]
    let mut undecided : Array Name := #[]
    for n in names do
      let some ci := env.find? n | continue
      if ci.type == e then hits := hits.push n
      else if ci.levelParams.isEmpty then
        let r ← tryCatchRuntimeEx (do let b ← withoutModifyingState (isDefEq ci.type e); pure (some b))
          (fun _ => pure none)
        match r with
        | some true => hits := hits.push n
        | some false => pure ()
        | none => undecided := undecided.push n
    return (names.size, hits, undecided)

elab "#no_stored_proof " m:ident " : " t:term : command => do
  let (scanned, hits, undecided) ← storedProofScan m.getId t
  unless hits.isEmpty do throwError "STORED-PROOF-FOUND {hits}"
  unless undecided.isEmpty do throwError "STORED-PROOF-UNDECIDED {undecided}"
  logInfo m!"GATEB33-NO-STORED-PROOF-OK module={m.getId} scanned={scanned} target={t}"

/-- Positive control of `#no_stored_proof`: a statement that the module does store must be found. -/
elab "#stored_proof_found " m:ident " : " t:term : command => do
  let (scanned, hits, _) ← storedProofScan m.getId t
  if hits.isEmpty then throwError "STORED-PROOF-NOT-FOUND {t}"
  logInfo m!"GATEB33-STORED-PROOF-FOUND-OK module={m.getId} scanned={scanned} hits={hits}"

end GateB33Tools

open LangSilvermanConjecture.Arithmetic.AbelianHeights (TopFormModel InLogLattice placeOrder)
open IsDedekindDomain (HeightOneSpectrum)
open NumberField (RingOfIntegers)
open scoped TensorProduct

/-! ## Block 1: character cones, faithful-image thresholds, A₅ and SL₂(5) tables -/

#literal_type Wave19.M96.Analytic.strict_interior_coordinates :
  ∀ {G : Type u_1} [Group G] [Fintype G] {ι : Type u_2} [Fintype ι] (χ : ι → G → ℂ),
    LinearIndependent ℝ χ → ∀ (w : ι → ℝ), Wave19.M96.Analytic.CyclicDual (∑ i, w i • χ i) →
      (∑ i, w i • χ i) 1 = 0 → ∀ i, w i = 0

#literal_type Wave19.M96.Analytic.regular_mem_interior :
  ∀ {ι : Type u_1} [Fintype ι] {G : Type u_2} [Group G] [Fintype G] (V : ι → Type u_3)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : (i : ι) → Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible],
    (∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j) → (∀ i, ∑ g, (ρ i).character g = 0) →
      (fun i => (Module.finrank ℂ (V i) : ℝ)) ∈ interior (Wave19.M96.Analytic.entireCyclicCone V ρ : Set (ι → ℝ))

#literal_type Wave19.M96.Slice.faithful_image_threshold :
  ∀ {F : Type u_1} [Group F] [Fintype F] (C : Subgroup F) (χ f : F → ℂ) (n γ : ℝ) (d : ℕ),
    ∑ g, f g = 0 → 0 ≤ (f 1).re →
    (∀ g ∈ C, ((χ g / (n : ℂ)) ^ d * (starRingEnd ℂ) (f g)).re = (f 1).re) →
    (∀ g ∉ C, ‖χ g / (n : ℂ)‖ ≤ γ) → 0 ≤ γ →
    (∀ g ∉ C, ‖f g‖ ≤ (1 + C.index) * (f 1).re) →
    ((C.index : ℝ)^2 - 1) * γ^d ≤ 1 →
      0 ≤ Wave19.M96.Slice.pairing (Wave19.M96.Slice.project fun g => (χ g / (n : ℂ)) ^ d) f

#literal_type Wave19.M96.Icosahedral.four_eq_induced_minus_one :
  ∀ g : Wave19.M96.Icosahedral.A5, Wave19.M96.Icosahedral.four g = Wave19.M96.Icosahedral.indTrivial g - 1

#literal_type Wave19.M96.Icosahedral.sharp_entire_and_projected :
  ∀ (e : Bool) (i : Fin 4) (k : ℕ),
    (0 < k ∧ ∀ d ≥ k, Wave19.M96.Icosahedral.InCone e (Wave19.M96.Icosahedral.reducedPower i d)) ↔
      Wave19.M96.Icosahedral.cutoff e i ≤ k

#literal_type Wave19.M96.Binary.sharp_spin_threshold :
  ∀ (i : Fin 2) (k : ℕ), (0 < k ∧ ∀ d ≥ k, Wave19.M96.Binary.InCone (Wave19.M96.Binary.reduced i d 0)) ↔ 12 ≤ k

#literal_type Wave19.M96.Binary.spin_eleven :
  ∀ i : Fin 2, ¬ Wave19.M96.Binary.InCone (Wave19.M96.Binary.reduced i 11 0)

#literal_type Wave19.M96.Orders.a5_raw_simple_pole :
  ∀ (b c d : ℤ), Wave19.M96.Orders.a5Raw ![0, -1, b, c, d] → 2 ≤ max b 0 + max c 0 + max d 0

#literal_type Wave19.M96.Orders.binary_raw_simple_pole :
  ∀ (b c d e f h j : ℤ), Wave19.M96.Orders.binaryRaw ![0, -1, b, c, d, e, f, h, j] → 1 ≤ max f 0 + max j 0

#literal_type Wave19.M96.Orders.critical_self_squares :
  (∀ w : Fin 5 → ℤ, w 0 = 0 →
    (∀ a : Fin 5 → ℤ, (∀ i, 0 ≤ a i) →
      0 ≤ Wave19.M96.Orders.pairOrder (Wave19.M96.Orders.tensorOrders Wave19.M96.Orders.a5Fusion w) a a) →
    ∀ i, 0 ≤ w i) ∧
  (∀ w : Fin 9 → ℤ, w 0 = 0 →
    (∀ a : Fin 9 → ℤ, (∀ i, 0 ≤ a i) →
      0 ≤ Wave19.M96.Orders.pairOrder (Wave19.M96.Orders.tensorOrders Wave19.M96.Orders.binaryFusion w) a a) →
    ∀ i, 0 ≤ w i)

#literal_type Wave19.M96.Orders.cyclic_three_counterexample :
  ∃ b : ZMod 3 → ℤ, b 0 = 0 ∧ b 1 < 0 ∧
    ∀ a : ZMod 3 → ℕ, ∑ k, b k * (Wave19.M96.Orders.cyc3Square a k : ℤ) = 0

#literal_type Wave19.M96.Orders.all_reducible_squares :
  ∀ {R : Type u_1} [CommSemiring R] [StarRing R] (b : R →+ ℤ) (actual : AddSubmonoid R),
    1 ∈ actual → b 1 = 0 → (∀ V ∈ actual, 0 ≤ b (V * star V)) →
      ∀ ρ ∈ actual, 0 ≤ b ρ + b (star ρ)

#literal_type Wave19.M96.TableCharacters.a5_orthogonal :
  ∀ i j : Fin 5,
    (∑ g : Wave19.M96.Icosahedral.A5,
      Wave19.M96.TableCharacters.a5Character i g * Wave19.M96.TableCharacters.a5Character j g) =
      if i = j then 60 else 0

#literal_type Wave19.M96.TableCharacters.sl_orthogonal :
  ∀ i j : Fin 9,
    (∑ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5),
      Wave19.M96.TableCharacters.slCharacter i g * Wave19.M96.TableCharacters.slCharacter j g) =
      if i = j then 120 else 0

#literal_type Wave19.M96.TableCharacters.actual_power_threshold :
  ∀ (entire : Bool) (i : Fin 4) (k : ℕ),
    (0 < k ∧ ∀ d ≥ k, Wave19.M96.TableCharacters.removeMean
        (fun g => Wave19.M96.TableCharacters.realA5 i.succ g ^ d) ∈ Wave19.M96.TableCharacters.a5ColumnCone entire) ↔
      Wave19.M96.Icosahedral.cutoff entire i ≤ k

#literal_type Wave19.M96.TableCharacters.actual_pole_coordinates :
  ∀ i : Fin 5,
    (∑ g, Wave19.M96.TableCharacters.realA5 i g *
      (-Wave19.M96.TableCharacters.realA5 1 g + Wave19.M96.TableCharacters.realA5 2 g +
        Wave19.M96.TableCharacters.realA5 4 g)) = (60 : ℝ) * (![0, -1, 1, 0, 1] i)

/-! ## Block 2: archimedean power law, twelfth-integral slopes, fixed-field height -/

#literal_type Wave19.M96.Arch.twelvefold_arch :
  ∀ {L K : Type} [Field L] [Field K] [Algebra L K] (m : TopFormModel L K 1)
    (h : Wave19.M96.Arch.IntegralAfterFieldChange m) (s : L →+* ℂ),
    (Wave19.M96.Arch.tensorPowerModel m h 11).form.archSqNorm s = (m.archSqNorm s)^12

#literal_type Wave19.M96.Ground.least_universal_exponent :
  IsLeast {d : ℕ | 6 ≤ d ∧ ∀ n : ℤ, (⌈(d : ℝ) * n / 12⌉ : ℝ) = (d : ℝ) * n / 12} 12

#literal_type Wave19.M96.Ground.e0_at_two :
  ⌈(6 : ℝ) * (3/4)⌉ = 5 ∧ (9/2 : ℝ) < 5 ∧ (12 : ℝ) * (3/4) = 9 ∧ ⌈(12 : ℝ) * (3/4)⌉ = 9

#literal_type Wave19.M96.Ground.e0_invariants :
  Wave19.M96.Ground.e0.Δ = (2 : ℚ)^9 ∧ Wave19.M96.Ground.e0.c₄ = 96

#literal_type Wave19.M96.Ground.e0_slope :
  (padicValRat 2 Wave19.M96.Ground.e0.Δ -
    max 0 (-padicValRat 2 (Wave19.M96.Ground.e0.c₄^3 / Wave19.M96.Ground.e0.Δ)) : ℤ) = 9

#literal_type Wave19.M96.Ground.typeII_slope :
  Wave19.M96.Ground.typeIIAtFive.Δ = -10800 ∧ Wave19.M96.Ground.typeIIAtFive.c₄ = 0 ∧
    padicValRat 5 Wave19.M96.Ground.typeIIAtFive.Δ = 2

#literal_type Wave19.M96.Ground.two_curve_denominators :
  ∀ d : ℕ, ((⌈(d : ℝ) * (3/4)⌉ : ℝ) = d * (3/4) ∧ (⌈(d : ℝ) * (1/6)⌉ : ℝ) = d * (1/6)) ↔ 12 ∣ d

#literal_type Wave19.M96.Ground.literal_determinant_ceiling :
  ∀ {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (m : TopFormModel L K g)
    (w : HeightOneSpectrum (RingOfIntegers L)) (π : L), π ≠ 0 → placeOrder w π = 1 →
    ∀ (n : ℤ), Wave19.M96.Ground.DeterminantBounds m w π n → ∀ (b : L), b ≠ 0 →
      ((∀ W : ValuationSubring K, Wave19.M96.Ground.Admissible w W →
          InLogLattice (L' := L) W (algebraMap L K b) (m.formIn L K)) ↔
        ⌈(g : ℝ) * n / 12⌉ ≤ -placeOrder w b)

#literal_type Wave19.M96.Ground.twelvefold_fixed_relative_height :
  ∀ {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (one : TopFormModel L K 1)
    (integral : Wave19.M96.Arch.IntegralAfterFieldChange one)
    (π : HeightOneSpectrum (RingOfIntegers L) → L) (n : HeightOneSpectrum (RingOfIntegers L) → ℤ),
    (∀ w, π w ≠ 0 ∧ placeOrder w (π w) = 1) →
    (∀ w, Nonempty (Wave19.M96.Ground.UpperDeterminantCover
      (Wave19.M96.Arch.tensorPowerModel one integral 11).form w (π w) (n w))) →
    (∀ w, Wave19.M96.Ground.ProlongedFrames (Wave19.M96.Arch.tensorPowerModel one integral 11).form w (π w) (n w)) →
    (∀ w, Wave19.M96.Ground.AttainedCover one w ((n w : ℝ) / 12 * Real.log (Ideal.absNorm w.asIdeal : ℝ))) →
    (∀ w, Wave19.M96.Ground.ProlongedFrames one w (π w) (n w)) →
      Wave19.M96.Ground.fixedRelativeHeight (Wave19.M96.Arch.tensorPowerModel one integral 11).form =
        12 * one.relFaltingsHeight

/-! ## Block 3: torsor shear, cost equality, mixed-Raynaud index -/

#literal_type Wave19.M96.Torsor.jacobian_one :
  ∀ (R : Type u_1) (κ : Type u_2) [CommRing R] [Fintype κ] [DecidableEq κ] (m : ℕ),
    (Wave19.M96.Torsor.jacobian R κ m).det = 1

#literal_type Wave19.M96.Torsor.shear_log_lattice :
  ∀ {L K κ : Type} [Field L] [Field K] [Algebra L K] [Fintype κ] {m g : ℕ}
    (order : Fin g ≃ Wave19.M96.Torsor.Slots κ m) (v : Wave19.M96.Torsor.Slots κ m → KaehlerDifferential L K)
    (W : ValuationSubring K) (c : K),
    InLogLattice W c (exteriorPower.ιMulti K g ((Wave19.M96.Torsor.shearRows v Finset.univ) ∘ order)) ↔
      InLogLattice W c (exteriorPower.ιMulti K g (v ∘ order))

#literal_type Wave19.M96.Torsor.torsor_wedge_cost :
  ∀ {I : Type u_1} {J : Type u_2} (U : I → Type u_3) (V : J → Type u_4) (t : (i : I) → U i → ℝ)
    (p : (j : J) → V j → ℝ) (tLocal : I → ℝ) (pLocal : J → ℝ) (a b s : ℝ) (m : ℕ),
    (∀ i, IsGLB (Set.range (t i)) (tLocal i)) → (∀ j, IsGLB (Set.range (p j)) (pLocal j)) →
    IsLUB (Set.range tLocal) a → IsLUB (Set.range pLocal) b →
    (∀ j, ∃ i, ∀ u : U i, ∃ v : V j, p j v ≤ t i u + m * s) →
    (∀ i, ∃ j, ∀ v : V j, ∃ u : U i, t i u + m * s ≤ p j v) →
      b = a + m * s

section
-- `Nat.find` needs a decidability instance; the module states this theorem under `open scoped Classical`
open scoped Classical
#literal_type Wave19.M96.Torsor.mixed_raynaud_index :
  ∀ (I : ℕ → Type u_1) (localCost : (m : ℕ) → I m → ℝ) (α : ℕ → ℝ) (s : ℝ) {e eK v Np : ℕ},
    1 < e → 0 < Np →
    (∀ m, IsLUB (Set.range (localCost m)) (α m)) → (∀ m : ℕ, m * s ≤ α m) →
    (∀ m, e - 1 ≤ m → ∀ y : I m, ∃ π b loss : ℝ, 0 ≤ b ∧
      (loss ≤ (e : ℝ) * (e - 1) * b ∨ (e : ℝ) * b = π ∧ loss ≤ (e - 1 : ℝ) * e * eK * v * π) ∧
      localCost m y ≤ m * s + loss - ((m - (e - 1) : ℕ) : ℝ) * b / Np) →
    ∃ h : ∃ k, Wave19.M96.Torsor.Stabilizes α s k, Nat.find h ≤ (e - 1) + Np * e * (e - 1) * max 1 (e * eK * v)
end

#literal_type Wave19.M96.Torsor.mixed_dyadic_examples :
  Wave19.M96.Torsor.raynaudBudget 2 2 1 1 4 = 17 ∧ Wave19.M96.Torsor.raynaudBudget 8 8 1 3 4 = 5383

/-! ## Block 4: lattice localization and conditional sum–product -/

#literal_type Wave19.M96.Localization.integral_short_exact :
  ∀ (g h U : ℕ) (gh : g ∣ h) (hU : h ∣ U),
    Function.Injective (Wave19.M96.Localization.includeNew g h U gh) ∧
    Function.Exact (Wave19.M96.Localization.includeNew g h U gh) (Wave19.M96.Localization.reduceMod g h U hU) ∧
    Function.Surjective (Wave19.M96.Localization.reduceMod g h U hU)

#literal_type Wave19.M96.Localization.quotient_card :
  ∀ (g U : ℕ), 0 < g → g ∣ U →
    Nat.card ((Wave19.M96.Localization.multiples g) ⧸ Wave19.M96.Localization.within g U) = U / g

#literal_type Wave19.M96.Localization.abc_localization :
  ∀ (N c δ ε η C₁ C₂ comp old newIndex m : ℝ), 1 ≤ N → 1 < c → 0 < η → ε + 2 * η ≤ 1 → 0 < C₁ → 0 < C₂ →
    0 ≤ newIndex → N ^ (1 + δ) ≤ c → comp * old ≤ C₁ * c ^ ε → C₂ * N * c / (Real.log c)^2 ≤ m →
    m = comp * old * newIndex →
      (C₂ * η^2 / C₁) * N ^ (2 + δ - (1 + δ) * (ε + 2 * η)) ≤ newIndex

#literal_type Wave19.M96.SumProduct.asymmetric :
  ∀ {F : Type u_1} [Field F] (A B C : Finset F) (G N : ℕ), Wave19.M96.SumProduct.QuarticBound F G →
    A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    A.card ≤ N → B.card ≤ N → C.card ≤ N →
      Wave19.M96.SumProduct.loss A B C ≤ Wave19.M96.SumProduct.lossConstant G * (N : ℝ)^(10/11 : ℝ)

section
open scoped Classical Pointwise
#literal_type Wave19.M96.SumProduct.balanced :
  ∀ {F : Type u_1} [Field F] (A : Finset F) (G : ℕ), Wave19.M96.SumProduct.QuarticBound F G →
    A.Nonempty → (0 : F) ∉ A →
      (Wave19.M96.SumProduct.lossConstant G)⁻¹ * (A.card : ℝ)^(12/11 : ℝ) ≤
        max ((A + A).card : ℝ) ((A * A).card : ℝ)
end

#literal_type Wave19.M96.SumProduct.quartic_bound_of_uniform :
  ∀ (F : Type) [Field F] [NumberField F], UniformMordellCount.Statement → Wave19.M96.SumProduct.QuarticModels F →
    Wave19.M96.SumProduct.QuarticBound F
      (UniformMordellCount.Arithmetic.CurveBounds.degreeBound (3 + Module.finrank ℚ F))

#literal_type Wave19.M96.SumProduct.uniform_from_quartic_charts :
  ∀ {F : Type} [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F ≤ d → UniformMordellCount.Statement →
    Wave19.M96.SumProduct.QuarticCharts F → Wave19.M96.SumProduct.QuarticBound F (Wave19.M96.SumProduct.genusThreeBound d)

#literal_type Wave19.M96.SumProduct.uniform_twofold_archive :
  ∀ {F : Type} [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F ≤ d → UniformMordellCount.Statement →
    Wave19.M96.SumProduct.QuarticModels F → ∀ A : Finset F, A.Nonempty → (0 : F) ∉ A →
      (Wave19.M96.SumProduct.lossConstant (Wave19.M96.SumProduct.genusThreeBound d))⁻¹ * (A.card : ℝ)^(12/11 : ℝ) ≤
        max ((ErdosSzemeredi.Corollaries.SumProduct.sums 2 A).card : ℝ)
          ((ErdosSzemeredi.Corollaries.SumProduct.prods 2 A).card : ℝ)

#literal_type Wave19.M96.SumProduct.manyfold_growth :
  ∀ {F : Type} [Field F] (A : Finset F) (G : ℕ), Wave19.M96.SumProduct.QuarticBound F G → ∀ h : ℕ, 2 ≤ A.card →
    (Wave19.M96.SumProduct.lossConstant G)⁻¹ * ((A.card : ℝ) / 2)^(12/11 : ℝ) ≤
      max ((ErdosSzemeredi.Corollaries.SumProduct.sums (2 + h) A).card : ℝ)
        ((ErdosSzemeredi.Corollaries.SumProduct.prods (2 + h) A).card : ℝ)

/-! ## Fresh kernel proofs: unfoldings, both sides of each cut, non-vacuity -/

-- the module's ground-branch height differs from the archive height only in its finite term:
-- `cost` (degree one, the ground field) replaces the archive's infimum `finLogNorm` over all extensions
example {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (m : TopFormModel L K g) :
    m.relFaltingsHeight = -(Wave19.M96.Ground.signedFiniteSum m.finLogNorm +
      ∑ s : L →+* ℂ, ((1/2 : ℝ) : EReal) * (m.archSqNorm s).log) := rfl
example {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (m : TopFormModel L K g) :
    Wave19.M96.Ground.fixedRelativeHeight m = -(Wave19.M96.Ground.signedFiniteSum (Wave19.M96.Ground.cost m) +
      ∑ s : L →+* ℂ, ((1/2 : ℝ) : EReal) * (m.archSqNorm s).log) := rfl
example {L K : Type} [Field L] [Field K] [Algebra L K] (m : TopFormModel L K 1) :
    Wave19.M96.Arch.IntegralAfterFieldChange m = ∀ (U : Type) [Field U] [Algebra L U], IsDomain (m.ring ⊗[L] U) := rfl

-- auditor corollary: under the same hypotheses the archive's own height of the twelvefold is also
-- twelve times the one-copy height (the module proves `finLogNorm = cost` at every place of the twelvefold)
example {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (one : TopFormModel L K 1)
    (integral : Wave19.M96.Arch.IntegralAfterFieldChange one)
    (π : HeightOneSpectrum (RingOfIntegers L) → L) (n : HeightOneSpectrum (RingOfIntegers L) → ℤ)
    (unit : ∀ w, π w ≠ 0 ∧ placeOrder w (π w) = 1)
    (ground : ∀ w, Nonempty (Wave19.M96.Ground.UpperDeterminantCover
      (Wave19.M96.Arch.tensorPowerModel one integral 11).form w (π w) (n w)))
    (frames : ∀ w, Wave19.M96.Ground.ProlongedFrames (Wave19.M96.Arch.tensorPowerModel one integral 11).form w (π w) (n w))
    (upper : ∀ w, Wave19.M96.Ground.AttainedCover one w ((n w : ℝ) / 12 * Real.log (Ideal.absNorm w.asIdeal : ℝ)))
    (lower : ∀ w, Wave19.M96.Ground.ProlongedFrames one w (π w) (n w)) :
    (Wave19.M96.Arch.tensorPowerModel one integral 11).form.relFaltingsHeight = 12 * one.relFaltingsHeight := by
  rw [← Wave19.M96.Ground.twelvefold_fixed_relative_height one integral π n unit ground frames upper lower]
  have loc : (Wave19.M96.Arch.tensorPowerModel one integral 11).form.finLogNorm =
      Wave19.M96.Ground.cost (Wave19.M96.Arch.tensorPowerModel one integral 11).form := by
    funext w
    obtain ⟨D⟩ := ground w
    exact (Wave19.M96.Ground.fixed_twelve_at_place _ w (π w) (unit w).1 (unit w).2 (n w) D (frames w)).1
  change -(Wave19.M96.Ground.signedFiniteSum (Wave19.M96.Arch.tensorPowerModel one integral 11).form.finLogNorm + _) = _
  rw [loc]
  rfl

-- the universal exponent: six and eighteen fail, twenty-four works (both sides of `12 ∣ d`)
example : ¬ (∀ n : ℤ, (⌈((6 : ℕ) : ℝ) * n / 12⌉ : ℝ) = ((6 : ℕ) : ℝ) * n / 12) :=
  fun h => absurd ((Wave19.M96.Ground.exact_twelfths 6).1 h) (by decide)
example : ¬ (∀ n : ℤ, (⌈((18 : ℕ) : ℝ) * n / 12⌉ : ℝ) = ((18 : ℕ) : ℝ) * n / 12) :=
  fun h => absurd ((Wave19.M96.Ground.exact_twelfths 18).1 h) (by decide)
example : ∀ n : ℤ, (⌈((24 : ℕ) : ℝ) * n / 12⌉ : ℝ) = ((24 : ℕ) : ℝ) * n / 12 :=
  (Wave19.M96.Ground.exact_twelfths 24).2 (by decide)
-- the sixfold defect is exactly one half at every odd slope numerator
example : (⌈(6 : ℝ) * (3 : ℤ) / 12⌉ : ℝ) - 6 * (3 : ℤ) / 12 = 1/2 := by
  rw [Wave19.M96.Ground.sixfold_rounding 3]; norm_num
-- the curves are the displayed ones
example : Wave19.M96.Ground.e0 = ⟨0, 0, 0, -2, 0⟩ := rfl
example : Wave19.M96.Ground.typeIIAtFive = ⟨0, 0, 0, 0, 5⟩ := rfl

-- the A₅ cut-offs: entire (4,4,2,1) and projected (4,4,1,1), both sides of one cut
example : (List.ofFn (Wave19.M96.Icosahedral.cutoff true), List.ofFn (Wave19.M96.Icosahedral.cutoff false)) =
    ([4, 4, 2, 1], [4, 4, 1, 1]) := by decide
example : (∀ d ≥ 2, Wave19.M96.Icosahedral.InCone true (Wave19.M96.Icosahedral.reducedPower 2 d)) ∧
    ¬ Wave19.M96.Icosahedral.InCone true (Wave19.M96.Icosahedral.reducedPower 2 1) := by
  have up := ((Wave19.M96.Icosahedral.sharp_entire_and_projected true 2 2).2 (by decide)).2
  refine ⟨up, fun h1 => ?_⟩
  have := (Wave19.M96.Icosahedral.sharp_entire_and_projected true 2 1).1 ⟨by decide, fun d hd => ?_⟩
  · exact absurd this (by decide)
  · rcases Nat.lt_or_ge d 2 with lt | ge
    · obtain rfl : d = 1 := by omega
      exact h1
    · exact up d ge
-- the binary threshold twelve: the twelfth power lies in the cone, the eleventh does not
example : Wave19.M96.Binary.InCone (Wave19.M96.Binary.reduced 0 12 0) ∧
    ¬ Wave19.M96.Binary.InCone (Wave19.M96.Binary.reduced 0 11 0) :=
  ⟨((Wave19.M96.Binary.sharp_spin_threshold 0 12).2 le_rfl).2 12 le_rfl, Wave19.M96.Binary.spin_eleven 0⟩
-- the A₅ order attainer reaches the bound two (a feasible order vector with exactly two compensating zeros)
example : 2 ≤ max (1 : ℤ) 0 + max 1 0 + max 0 0 :=
  Wave19.M96.Orders.a5_raw_simple_pole 1 1 0 Wave19.M96.Orders.a5_attainers.1.1

-- Raynaud budget: the definition and fresh values
example (u e eK v Np : ℕ) :
    Wave19.M96.Torsor.raynaudBudget u e eK v Np = (u - 1) + Np * e * (e - 1) * max 1 (u * eK * v) := rfl
example : Wave19.M96.Torsor.raynaudBudget 3 3 1 1 1 = 20 ∧ Wave19.M96.Torsor.raynaudBudget 2 2 2 1 1 = 9 := by decide
-- the shear on an actual torsor (ℤ acting on itself): (5,7,11) ↦ (5,(2,6)), and back
example : Wave19.M96.Torsor.abelianShear ℤ ℤ 2 ![5, 7, 11] = (5, ![2, 6]) :=
  Prod.ext rfl (funext fun j => by fin_cases j <;> rfl)
example : (Wave19.M96.Torsor.abelianShear ℤ ℤ 2).symm (5, ![2, 6]) = ![5, 7, 11] := by
  rw [Equiv.symm_apply_eq]; exact Prod.ext rfl (funext fun j => by fin_cases j <;> rfl)

-- localization: an actual index
example : Nat.card ((Wave19.M96.Localization.multiples 2) ⧸ Wave19.M96.Localization.within 2 12) = 6 :=
  (Wave19.M96.Localization.quotient_card 2 12 (by decide) (by decide)).trans rfl

-- sum–product: the definitions, and non-vacuity of the point-count hypothesis over a finite field
example (G : ℕ) : Wave19.M96.SumProduct.lossConstant G = max 2 ((32 * (G : ℝ))^(1/11 : ℝ)) := rfl
example (F : Type) [Field F] (G : ℕ) : Wave19.M96.SumProduct.QuarticBound F G =
    ∀ α β t : F, α ≠ 0 → β ≠ 0 → t ≠ 0 → ∀ S : Finset (F × F), (∀ z ∈ S, α * z.1^4 - β * z.2^4 = t) → S.card ≤ G :=
  rfl
instance gateb33_fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
theorem gateb33_quartic_bound_zmod5 : Wave19.M96.SumProduct.QuarticBound (ZMod 5) 25 := by
  intro _ _ _ _ _ _ S _
  exact (Finset.card_le_univ S).trans (le_of_eq (by simp [ZMod.card]))
example (A B C : Finset (ZMod 5)) (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (a0 : (0 : ZMod 5) ∉ A) (c0 : (0 : ZMod 5) ∉ C) :
    Wave19.M96.SumProduct.loss A B C ≤ Wave19.M96.SumProduct.lossConstant 25 * ((5 : ℕ) : ℝ)^(10/11 : ℝ) :=
  Wave19.M96.SumProduct.asymmetric A B C 25 5 gateb33_quartic_bound_zmod5 ha hb hc a0 c0
    ((Finset.card_le_univ A).trans (le_of_eq (ZMod.card 5))) ((Finset.card_le_univ B).trans (le_of_eq (ZMod.card 5)))
    ((Finset.card_le_univ C).trans (le_of_eq (ZMod.card 5)))

/-! ## No stored proof of an archive statement or of its negation -/

#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ErdosSzemeredi.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ ErdosSzemeredi.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : UniformMordellCount.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ UniformMordellCount.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ArtinHolomorphy.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ ArtinHolomorphy.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : LangSilvermanConjecture.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ LangSilvermanConjecture.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : SharpMordellConjecture.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ SharpMordellConjecture.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : SzpiroConjectureSharp.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ SzpiroConjectureSharp.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : BombieriLangHeights.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ BombieriLangHeights.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : SzpiroConjecture.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ SzpiroConjecture.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : AbcInequalityRationals.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ AbcInequalityRationals.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : BogomolovMiyaokaYau.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ BogomolovMiyaokaYau.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : HeightConjecture.Statement
#no_stored_proof Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct : ¬ HeightConjecture.Statement
#no_stored_proof Wave19_M96_Consumer : ErdosSzemeredi.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ ErdosSzemeredi.Statement
#no_stored_proof Wave19_M96_Consumer : UniformMordellCount.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ UniformMordellCount.Statement
#no_stored_proof Wave19_M96_Consumer : ArtinHolomorphy.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ ArtinHolomorphy.Statement
#no_stored_proof Wave19_M96_Consumer : LangSilvermanConjecture.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ LangSilvermanConjecture.Statement
#no_stored_proof Wave19_M96_Consumer : SharpMordellConjecture.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ SharpMordellConjecture.Statement
#no_stored_proof Wave19_M96_Consumer : SzpiroConjectureSharp.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ SzpiroConjectureSharp.Statement
#no_stored_proof Wave19_M96_Consumer : BombieriLangHeights.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ BombieriLangHeights.Statement
#no_stored_proof Wave19_M96_Consumer : SzpiroConjecture.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ SzpiroConjecture.Statement
#no_stored_proof Wave19_M96_Consumer : AbcInequalityRationals.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ AbcInequalityRationals.Statement
#no_stored_proof Wave19_M96_Consumer : BogomolovMiyaokaYau.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ BogomolovMiyaokaYau.Statement
#no_stored_proof Wave19_M96_Consumer : HeightConjecture.Statement
#no_stored_proof Wave19_M96_Consumer : ¬ HeightConjecture.Statement

/-! ## Controls of the two tools -/

-- the scanner finds statements that are stored: two Module #96 theorems, one consumer restatement,
-- and the archive's own `sorry` placeholder of the Erdős–Szemerédi statement
#stored_proof_found Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct :
  Wave19.M96.Torsor.raynaudBudget 2 2 1 1 4 = 17 ∧ Wave19.M96.Torsor.raynaudBudget 8 8 1 3 4 = 5383
#stored_proof_found Wave19_M96_UniversalAnalyticStabilization_E12Height_Torsors_And_Z5SumProduct :
  ∀ i : Fin 2, ¬ Wave19.M96.Binary.InCone (Wave19.M96.Binary.reduced i 11 0)
#stored_proof_found Wave19_M96_Consumer :
  ⌈(6 : ℝ) * (3/4)⌉ = 5 ∧ (9/2 : ℝ) < 5 ∧ (12 : ℝ) * (3/4) = 9 ∧ ⌈(12 : ℝ) * (3/4)⌉ = 9
#stored_proof_found ErdosSzemeredi : ErdosSzemeredi.Statement

-- altered statements must be rejected: a wrong least exponent, a wrong ceiling, a weaker loss
-- exponent, a wrong spin threshold and a dropped hypothesis
#literal_type_rejects Wave19.M96.Ground.least_universal_exponent :
  IsLeast {d : ℕ | 6 ≤ d ∧ ∀ n : ℤ, (⌈(d : ℝ) * n / 12⌉ : ℝ) = (d : ℝ) * n / 12} 6
#literal_type_rejects Wave19.M96.Ground.e0_at_two :
  ⌈(6 : ℝ) * (3/4)⌉ = 4 ∧ (9/2 : ℝ) < 5 ∧ (12 : ℝ) * (3/4) = 9 ∧ ⌈(12 : ℝ) * (3/4)⌉ = 9
#literal_type_rejects Wave19.M96.SumProduct.asymmetric :
  ∀ {F : Type u_1} [Field F] (A B C : Finset F) (G N : ℕ), Wave19.M96.SumProduct.QuarticBound F G →
    A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    A.card ≤ N → B.card ≤ N → C.card ≤ N →
      Wave19.M96.SumProduct.loss A B C ≤ Wave19.M96.SumProduct.lossConstant G * (N : ℝ)^(3/4 : ℝ)
#literal_type_rejects Wave19.M96.Binary.sharp_spin_threshold :
  ∀ (i : Fin 2) (k : ℕ), (0 < k ∧ ∀ d ≥ k, Wave19.M96.Binary.InCone (Wave19.M96.Binary.reduced i d 0)) ↔ 11 ≤ k
#literal_type_rejects Wave19.M96.Ground.twelvefold_fixed_relative_height :
  ∀ {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (one : TopFormModel L K 1)
    (integral : Wave19.M96.Arch.IntegralAfterFieldChange one)
    (π : HeightOneSpectrum (RingOfIntegers L) → L) (n : HeightOneSpectrum (RingOfIntegers L) → ℤ),
    (∀ w, π w ≠ 0 ∧ placeOrder w (π w) = 1) →
    (∀ w, Nonempty (Wave19.M96.Ground.UpperDeterminantCover
      (Wave19.M96.Arch.tensorPowerModel one integral 11).form w (π w) (n w))) →
    (∀ w, Wave19.M96.Ground.ProlongedFrames (Wave19.M96.Arch.tensorPowerModel one integral 11).form w (π w) (n w)) →
    (∀ w, Wave19.M96.Ground.AttainedCover one w ((n w : ℝ) / 12 * Real.log (Ideal.absNorm w.asIdeal : ℝ))) →
      Wave19.M96.Ground.fixedRelativeHeight (Wave19.M96.Arch.tensorPowerModel one integral 11).form =
        12 * one.relFaltingsHeight
'''


if __name__ == "__main__":
    raise SystemExit(main())
