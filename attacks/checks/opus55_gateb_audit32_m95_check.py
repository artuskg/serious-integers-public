#!/usr/bin/env python3
"""Gate-B Lean 4.34.1 Audit #32 verifier for Module #95 and its author consumer (Opus 5.5, auditor-authored).

Stages (run `--stage NAME`, several allowed; the default run is `custody sympy spec deliverables`, with
`receipts` inserted before `deliverables` when `--work` is given):

  custody   Source custody at the pin: the TAR (size, SHA-256, 41 regular .lean members) against the pinned
            blobs and the working tree; Module #95, the consumer, the author report, the toolkit and the wiki
            tools against their pinned blobs and the digests of the brief; HEAD drift since the pin, which must
            not touch an audited input. `STRENGTH_LEDGER.md` (Gate C reading only) is recorded as a reference:
            its drift from the pin is reported but not fatal.
  toolkit   The pinned toolkit, byte for byte, imported from a `git archive` export of the pin:
            `init-statements` for the archive imports, then `verify-all` (compile, `leanchecker -v`, stored-
            declaration axiom audit) on a staging directory with the pinned `attacks/lean_direct` blobs and the
            consumer, selecting the consumer so that Module #95 and every local import are verified too.
  fresh     An independent clean-room rebuild inside `tempfile.TemporaryDirectory()`: the archive files are
            unpacked from the TAR bytes, the local modules are the pinned blobs, the archive objects are
            compiled plainly (each must emit exactly its one `sorry` warning), every local module, Module #95
            and the author consumer are compiled with `-DwarningAsError=true` (the auditor consumer too when
            GATEB32_FRESH_WITH_AUDITOR_CONSUMER=1; by default the `consumer` stage compiles it), and each
            local object is replayed with `leanchecker -v`. A control file proves that the flag is effective.
            Only the eight official packages (Mathlib and its dependencies) are linked from the toolchain cache;
            nothing local or archive-derived is taken from it. The finished objects are copied to
            `<work>/fresh-lib/attempt-N` for the later stages.
  walker    The independent kernel-environment walker embedded below (`WALKER_LEAN`), run on Module #95 and on
            the consumer from a durable object directory (default: newest fresh attempt).
  controls  The walker on six auditor-written modules. The clean one must pass; in each bad one every planted
            violation must be detected: `sorry`; a custom axiom; `native_decide` (which Lean 4.34.1 compiles to
            an auxiliary axiom `<theorem>._native.native_decide.ax_*`) and `Lean.ofReduceBool` (deprecated in
            4.34.1, planted through a hypothesis); archive `.statement` dependencies, an arrow between archive
            statements and a declaration planted in an archive namespace; `implemented_by`, `partial`, `unsafe`.
  consumer  The auditor consumer embedded below (`AUDITOR_CONSUMER_LEAN`), compiled against the fresh objects.
  sympy     Exact arithmetic of the module's numerical claims (needs SymPy; run with `uv run --offline
            --with sympy python3 -B`).
  spec      Source-level checks of the four theorem blocks against the pinned module and archive text.
  receipts  Re-check the durable receipts of the Lean stages against the figures quoted in the report.
  deliverables  Links, digests and privacy scan of the audit report and of this script.

`--selftest` runs Python unit and mutation tests (always) and, with `--work`, the Lean controls.

Nothing is written inside the repository. Durable receipts go to `--work` (or $GATEB32_WORK).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import io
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
from graphlib import TopologicalSorter
from pathlib import Path

sys.dont_write_bytecode = True

REPO = Path(os.environ.get("GATEB32_REPO") or Path(__file__).resolve().parents[2]).resolve()
PIN = "a345d3fdd84c76b0f6ec8ef6885ffab22a9cb57a"
TAR_REL = "attacks/wave-15r/statements_only.tar"
TAR_BYTES = 346_624
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
STATEMENTS_REL = "statements_only/statements_only"
MODULE = "Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode"
MODULE_REL = f"attacks/lean_direct/{MODULE}.lean"
CONSUMER = "Wave17_M95_Consumer"
CONSUMER_REL = "attacks/wave-17/Wave17_M95_Consumer.lean"
AUTHOR_REPORT_REL = "attacks/wave-17/astra_w17_m95_stabilization_valuegroup_archimedean_bmy_lean.md"
PRIOR_AUDIT_REL = "attacks/wave-17/opus55_gateb_audit31_m91_m94.md"
TOOLKIT_REL = "tools/lean_4341_toolkit.py"
VALIDATOR_REL = "wiki/tools/validate_wiki.py"
SUBMIT_REL = "wiki/tools/submit_inbox.py"
REPORT_REL = "attacks/wave-17/opus55_gateb_audit32_m95.md"
SELF_REL = "attacks/checks/opus55_gateb_audit32_m95_check.py"
AUDITOR_CONSUMER = "GateB32FreshM95"

# (bytes, SHA-256) from the brief
EXPECTED_INPUTS = {
    MODULE_REL: (398_486, "2cf347278db0342e8b327510b34f1fe1885f23e5b79427fff30b25fc0692879d"),
    CONSUMER_REL: (132_857, "7777b1e7480877169069a2d69bb5fdf6d2f7725a61dc5327594d0b55406e74c0"),
    AUTHOR_REPORT_REL: (18_773, "4366862ed9d44605610f387144baf6c31e8be53717842d1e1677ff755395c31c"),
}
# objects recorded by the author report and by Audit #31 (#94)
AUTHOR_OBJECTS = {
    MODULE: "d57a1ebbc14c2b62e3b250de2b94101e52138710d6aaff2fc96ee7e6f71b109d",
    CONSUMER: "00669063731b44c0da71cf61f868a6cc97a3b61c823a121ee97049a8a022c6da",
}
CERTIFIED_OBJECTS = {  # Audit #31 section 3 / section 4 (toolkit and fresh objects agree there)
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
REFERENCE_RELS = ("STRENGTH_LEDGER.md",)
FORBIDDEN_CONSTANTS = ("sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler")
# The privacy pattern of the brief, assembled from fragments so that this file itself has no hit.
PRIVACY_RE = re.compile("|".join(["/" + "Users" + "/", "/" + "Volumes" + "/", "/" + "tmp" + "/", "/" + r"\." + "vol" + "/",
                                  "sand" + "box:", "artus" + "@", "ly" + "tiq", "perc" + "ivio", "operator" + "@"]), re.I)
WALKER_HEARTBEATS = 1_600_000
H1_SOURCE_REL = "attacks/wave-16/fable_review_w17_phase4_and_listb.md"
INBOX_AGENT = "opus55-audit-32"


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
            raise SystemExit("this stage needs --work DIR (or $GATEB32_WORK)")
        for d in ("receipts", "logs", "tmp", "fresh-lib"):
            (self.work / d).mkdir(parents=True, exist_ok=True)
        return self.work

    def toolkit_config(self):
        """Paths of the pinned toolchain, read from the pinned toolkit's configuration constants."""
        if self._kit is None:
            data = pin_blob(TOOLKIT_REL)
            assert data == (REPO / TOOLKIT_REL).read_bytes(), "toolkit differs from its pinned blob"
            ns: dict = {"__name__": "gateb32_toolkit_config", "__file__": str(REPO / TOOLKIT_REL)}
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
        d["ok"] = data is not None and pdata == data and (exp is None or (len(data), sha(data)) == exp)
        return d

    audited = (MODULE_REL, CONSUMER_REL, AUTHOR_REPORT_REL, PRIOR_AUDIT_REL, TOOLKIT_REL, VALIDATOR_REL, SUBMIT_REL)
    tracked = [describe(r) for r in audited]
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
           "git_status_tracked_paths": status, "drift_commits": drift,
           "drift_name_status": drift_files, "lean_direct_modules_pin": len(lean_direct_pin),
           "lean_direct_modules_head": len(lean_direct_head)}
    ok = (len(tar_bytes) == TAR_BYTES and sha(tar_bytes) == TAR_SHA and len(lean_members) == 41 and not bad
          and len(pinned) == 41 and len(disk) == 41 and all(t["ok"] for t in tracked) and status == ""
          and len(members) == 41 and not drift_touching_inputs)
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
    marker = tree / ".gateb32_export.json"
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
                "--timeout", os.environ.get("GATEB32_TIMEOUT", "5400")]
    rc = kit.main()
    meta.update(verify_seconds=round(time.monotonic() - t1, 3), verify_rc=rc, end_utc=now_utc())
    write_json(work / "receipts" / "toolkit_meta.json", meta)
    print(f"[toolkit] verify-all rc={rc} in {meta['verify_seconds']}s")
    if rc != 0:
        raise SystemExit(1)
    return json.loads(out_json.read_text())


# ------------------------------------------------------------------------------------------------- fresh

WARN_CONTROL = "theorem gateb32_warning_control (n : Nat) : True := trivial\n"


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
    if os.environ.get("GATEB32_FRESH_WITH_AUDITOR_CONSUMER") == "1":
        extra[AUDITOR_CONSUMER] = AUDITOR_CONSUMER_LEAN.encode()
    sources, kinds, graph = local_closure(extra)
    order = list(TopologicalSorter(graph).static_order())
    rows: dict[str, dict] = {}
    lock = threading.Lock()
    started = now_utc()
    t_all = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="gateb32_fresh_", dir=work / "tmp") as td:
        td = Path(td)
        src, lib, deps = td / "src", td / "lib", td / "deps"
        src.mkdir()
        lib.mkdir()
        linked = link_official_deps(cache_lib, deps)
        env = lean_env(lean_bin, [lib, deps])
        # control: the warning-as-error flag must turn a warning into a failing compile
        ctl = td / "control"
        ctl.mkdir()
        (ctl / "GateB32WarnControl.lean").write_text(WARN_CONTROL)
        rc_plain, _, log_plain = run([str(lean_bin), str(ctl / "GateB32WarnControl.lean")], ctl, env, 300)
        rc_strict, _, log_strict = run([str(lean_bin), "-DwarningAsError=true", str(ctl / "GateB32WarnControl.lean")],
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
            rows[name]["equals_certified_audit31"] = rows[name]["olean_sha256"] == ref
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
    with tempfile.TemporaryDirectory(prefix="gateb32_walk_", dir=work / "tmp") as td:
        td = Path(td)
        link_official_deps(cache_lib, td / "deps")
        src = walker_source(target, reference)
        (td / "GateB32Walk.lean").write_text(src, encoding="utf-8")
        rc, dt, log = run([str(lean_bin), "-j4", "GateB32Walk.lean"], td, lean_env(lean_bin, [*libs, td / "deps"]), 7200)
        log = sanitize(log, td, *libs)
    reports = [json.loads(l[len("GATEB32_WALK "):]) for l in log.splitlines() if l.startswith("GATEB32_WALK ")]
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
        p.append(f"declaration-axioms:{len(bad_decls)}:{','.join(bad_decls[:5])}")
    return p


# expected walker figures (the report quotes them; `receipts` re-checks the durable receipts)
WALK_EXPECT = {
    MODULE: {"owned": 934, "theorem_constants": 700, "public_theorems": 263, "closure": 64_386, "safe_roots": 929,
             "safe_closure": 64_381, "non_safe": 5, "archive_namespace": 1, "controls": 8, "arrow_patterns": 744,
             "arrow_comparisons": 520_800, "type_mentions": 35},
    CONSUMER: {"owned": 237, "theorem_constants": 235, "public_theorems": 232, "closure": 64_635, "safe_roots": 237,
               "safe_closure": 64_635, "non_safe": 0, "archive_namespace": 0, "controls": 8, "arrow_patterns": 744,
               "arrow_comparisons": 174_840, "restatements": 219,
               "levels": {"alpha-equivalent": 216, "reducible-defeq": 3},
               "reference_public": 263, "reference_covered": 218,
               "uncovered": {"generated": 23, "structure_fields": 20, "other": [
                   "Wave17.M95.Arch.power_sfinite",
                   "Wave17.M95.E1.instCharZeroLaurentSeries_wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode"]},
               "restated_twice": ["Wave17.M95.Arch.arbitrary_measure_counterexample"],
               "not_alpha": ["Wave17.M95.Frame.check_full_good_minor", "Wave17.M95.Frame.check_tail_determinant",
                             "Wave17.M95.Frame.check_tail_valuation_bound"]},
}
AUTHOR_WALK = {MODULE: {"owned": 934, "theorem_constants": 700, "closure": 64_386},
               CONSUMER: {"owned": 237, "theorem_constants": 235, "closure": 64_635}}


STRUCTURES_95 = ("Wave17.M95.Frame.RawModel.", "Wave17.M95.Frame.ProductChart.", "Wave17.M95.E1.Factors.",
                 "Wave17.M95.Arch.RealForm.", "Wave17.M95.Arch.System.")


def classify_uncovered(names: list[str]) -> dict:
    """Kernel-public theorems of #95 that no consumer theorem restates: generated lemmas, Prop fields, instances."""
    gen = [n for n in names if re.search(r"\.(mk\.inj|mk\.injEq|mk\.sizeOf_spec|eq_def|congr_simp)$", n)]
    fields = [n for n in names if n not in gen and n.startswith(STRUCTURES_95)]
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
                 uncovered=classify_uncovered(r["reference_public_uncovered"]),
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
    ("GateB32CtlClean", "theorem gateb32_clean (p : Prop) : p ∨ ¬p := Classical.em p\n", []),
    ("GateB32CtlSorry", "theorem gateb32_bad_sorry : (1 : Nat) = 2 := sorry\n",
     [r"^forbidden:closureA_forbidden:.*\bsorryAx\b", r"^nonstandard-axiom:closureA_axioms:.*\bsorryAx\b",
      r"^declaration-axioms:"]),
    ("GateB32CtlAxiom",
     "axiom gateb32_bad_axiom : (1 : Nat) = 2\n\ntheorem gateb32_bad_axiom_use : (1 : Nat) = 2 := gateb32_bad_axiom\n",
     [r"^nonstandard-axiom:closureA_axioms:.*\bgateb32_bad_axiom\b", r"^flagged:.*axiom gateb32_bad_axiom\b"]),
    # Lean 4.34.1 compiles `native_decide` to a dedicated auxiliary axiom `<theorem>._native.native_decide.ax_*`.
    # `Lean.ofReduceBool` is deprecated there and the elaborator cannot unfold the opaque `Lean.reduceBool`, so
    # `Lean.ofReduceBool _ _ rfl` no longer elaborates; the axiom is planted through a hypothesis instead
    ("GateB32CtlNative",
     "theorem gateb32_bad_native : 2 ^ 10 = 1024 := by native_decide\n\n"
     "theorem gateb32_bad_reduce (h : Lean.reduceBool (2 ^ 10 == 1024) = true) : (2 ^ 10 == 1024) = true :=\n"
     "  Lean.ofReduceBool _ _ h\n",
     [r"^nonstandard-axiom:closureA_axioms:.*\bgateb32_bad_native\._native\.native_decide\.ax_",
      r"^native:.*native_decide", r"^flagged:.*axiom gateb32_bad_native\._native",
      r"^forbidden:closureA_forbidden:.*\b(Lean\.ofReduceBool|Lean\.trustCompiler)\b"]),
    ("GateB32CtlStatement",
     "import LangSilvermanConjecture\nimport BogomolovMiyaokaYau\n\n"
     "theorem gateb32_bad_statement : LangSilvermanConjecture.Statement := LangSilvermanConjecture.statement\n\n"
     "theorem gateb32_bad_arrow : LangSilvermanConjecture.Statement → BogomolovMiyaokaYau.Statement :=\n"
     "  fun _ => BogomolovMiyaokaYau.statement\n\n"
     "theorem LangSilvermanConjecture.gateb32_planted : True := trivial\n",
     [r"^archive-statement:.*\bLangSilvermanConjecture\.statement\b", r"^arrow:.*\bgateb32_bad_arrow\b",
      r"^archive-namespace:.*\bgateb32_planted\b", r"^forbidden:closureA_forbidden:.*\bsorryAx\b"]),
    ("GateB32CtlCompiler",
     "unsafe def gateb32_unsafe_impl (n : Nat) : Nat := n\n\n"
     "@[implemented_by gateb32_unsafe_impl]\ndef gateb32_impl (n : Nat) : Nat := n + 1\n\n"
     "partial def gateb32_loop (n : Nat) : Nat := gateb32_loop (n + 1)\n\n"
     "theorem gateb32_impl_use : gateb32_impl 0 = 1 := rfl\n",
     [r"^flagged:.*\bimplemented_by gateb32_impl\b", r"^flagged:.*\bunsafe gateb32_unsafe_impl\b",
      r"^flagged:.*\bgateb32_loop\b"]),
]


def stage_controls(ctx: Ctx) -> dict:
    """The embedded walker on auditor-written modules: the clean one must pass, each bad one must be caught."""
    work = ctx.need_work()
    lean_bin, cache_lib = ctx.toolkit_config()
    lib, attempt, _ = verified_fresh_lib(ctx)
    rows = []
    with tempfile.TemporaryDirectory(prefix="gateb32_ctl_", dir=work / "tmp") as td:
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

CONSUMER_EXPECT = {"GATEB32-LITERAL-OK": 30, "GATEB32-LITERAL-REJECT-OK": 5, "GATEB32-NO-STORED-PROOF-OK": 20,
                   "GATEB32-STORED-PROOF-FOUND-OK": 2}


def stage_consumer(ctx: Ctx) -> dict:
    work = ctx.need_work()
    lean_bin, cache_lib = ctx.toolkit_config()
    checker = lean_bin.parent / "leanchecker"
    lib, attempt, _ = verified_fresh_lib(ctx)
    with tempfile.TemporaryDirectory(prefix="gateb32_cons_", dir=work / "tmp") as td:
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


# ------------------------------------------------------------------------------------------------- sympy

def cost_numerator(d: int) -> int:
    """N(d) of `power_cost`: 8*(2+n)+(4-n) with truncated subtraction, d = n+2."""
    n = d - 2
    return 8 * (2 + n) + max(4 - n, 0)


def stage_sympy(ctx: Ctx) -> dict:
    try:
        import sympy as sp
    except ImportError:
        raise SystemExit("SymPy is missing: run with `uv run --offline --with sympy python3 -B` (stage sympy)")
    R = sp.Rational
    checks: list[tuple[str, bool]] = []

    def check(label: str, ok) -> None:
        checks.append((label, bool(ok)))

    a1, a2, a3, a4, s, t, D, x0, x1, b = sp.symbols("a1 a2 a3 a4 s t D x0 x1 b")
    J = sp.Matrix([[3, -a1, 0], [2 * a2, -a3, -a1], [a4, 0, -a3]])
    det = sp.expand(J.det())
    check("frame determinant 3a3^2-2a1a2a3+a1^2a4", sp.expand(det - (3 * a3**2 - 2 * a1 * a2 * a3 + a1**2 * a4)) == 0)
    check("det + a3^2 = 4a3^2 + a1*(a1*a4 - 2*a2*a3)", sp.expand(det + a3**2 - 4 * a3**2 - a1 * (a1 * a4 - 2 * a2 * a3)) == 0)
    check("residue: det = a3^2 mod (2, a1)", sp.Poly(sp.expand(det.subs(a1, 0) - a3**2), a3).as_expr() == 2 * a3**2)
    check("consumer determinant_sign_integral det(0,0,1,0) = 3", det.subs({a1: 0, a2: 0, a3: 1, a4: 0}) == 3)
    costs = {1: R(7, 8)} | {d: R(cost_numerator(d), 16) for d in range(2, 13)}
    check("costs 5/4, 27/16, 17/8, 41/16, 3", [costs[d] for d in range(2, 7)] == [R(5, 4), R(27, 16), R(17, 8), R(41, 16), 3])
    check("cost (7d+6)/16 for 2<=d<=6", all(costs[d] == R(7 * d + 6, 16) for d in range(2, 7)))
    check("cost d/2 for 6<=d<=12", all(costs[d] == R(d, 2) for d in range(6, 13)))
    check("N(d) = 8d + max(6-d,0)", all(cost_numerator(d) == 8 * d + max(6 - d, 0) for d in range(2, 40)))
    defects = {d: costs[d] - R(d, 2) for d in costs}
    check("defects 3/8,1/4,3/16,1/8,1/16,0", [defects[d] for d in range(1, 7)] == [R(3, 8), R(1, 4), R(3, 16), R(1, 8), R(1, 16), 0])
    check("exact ramp defect d = (6-d)/4 * defect 2", all(defects[d] == R(6 - d, 4) * defects[2] for d in range(2, 7)))
    check("least stabilization dimension 6", min(a for a in range(1, 13) if all(defects[d] == 0 for d in range(a, 13))) == 6)

    def law(d: int, m: int, k: int) -> bool:
        return cost_numerator(d) * m <= 16 * k
    grid = [(2, 4, 5, True), (2, 4, 4, False), (3, 16, 27, True), (3, 16, 26, False), (4, 8, 17, True), (4, 8, 16, False),
            (5, 16, 41, True), (5, 16, 40, False), (5, 2, 6, True), (5, 2, 5, False), (6, 1, 3, True), (6, 1, 2, False),
            (9, 2, 9, True), (9, 2, 8, False)]
    check("threshold grid of the auditor consumer and of fivefold_scalar_cut", all(law(d, m, k) == v for d, m, k, v in grid))
    check("degree-one fivefold cut 41 <= 16k iff k >= 3", all((41 <= 16 * k) == (k >= 3) for k in range(0, 50)))
    # tensor degree one alone (the literal archive predicate for d >= 2) only sees the integral cost ceil(N/16)
    integral = {d: min(k for k in range(0, 100) if law(d, 1, k)) for d in range(2, 13)}
    check("degree-one integral costs ceil(N/16) = 2,2,3,3,3 for d = 2..6",
          [integral[d] for d in range(2, 7)] == [2, 2, 3, 3, 3]
          and all(integral[d] == -(-cost_numerator(d) // 16) for d in integral))
    check("degree-one defects ceil(N/16) - d/2 = 1, 1/2, 1, 1/2, 0 (d = 2..6) and 1/2 at every odd d in 7..12",
          [integral[d] - R(d, 2) for d in range(2, 7)] == [1, R(1, 2), 1, R(1, 2), 0]
          and all(integral[d] - R(d, 2) == (R(1, 2) if d % 2 else 0) for d in range(7, 13)))
    check("integral_fivefold_resolution: 41<=16k iff 5<=2k; 82>80", all((41 <= 16 * k) == (5 <= 2 * k) for k in range(-50, 50))
          and 2 * 41 > 16 * 5)
    check("sixfold: 8 = 2^3 passes and 4 = 2^2 fails (|a|^2 <= |2|^6)", 2 * 3 >= 6 and not 2 * 2 >= 6)
    check("one-curve 7m <= 8k: 2^7 passes and 2^6 fails at m = 8", 7 * 8 <= 8 * 7 and not 7 * 8 <= 8 * 6)
    for d in range(2, 7):
        lhs_low = 4 * t - (d - 2) * t   # branch 4t <= D
        lhs_high = D - (d - 2) * t      # branch D <= 4t
        rhs = R(6 - d, 4) * D
        check(f"ramp d={d}: rhs-lhs = (6-d)(D/4-t) on 4t<=D", sp.expand(rhs - lhs_low - (6 - d) * (D / 4 - t)) == 0)
        check(f"ramp d={d}: rhs-lhs = (d-2)(t-D/4) on D<=4t", sp.expand(rhs - lhs_high - (d - 2) * (t - D / 4)) == 0)
    tt = sp.symbols("tt", nonnegative=True)
    f5 = sp.Min(4 * tt, R(1, 4)) - 3 * tt
    check("optimized_excess d=5 attains 1/16 at t=1/16", f5.subs(tt, R(1, 16)) == R(1, 16)
          and all(f5.subs(tt, R(i, 64)) <= R(1, 16) for i in range(0, 200)))
    q = sp.symbols("q", positive=True)
    check("2^(1-q) * 2^max(q-1,0) = 2^max(1-q,0) on a rational grid",
          all(R(1) - qq + max(qq - 1, 0) == max(1 - qq, 0) for qq in [R(i, 12) for i in range(1, 49)]))
    check("constant 1 for q >= 1 and 2^(1-2/m) for q = 2/m, m >= 3",
          all(max(1 - qq, 0) == 0 for qq in [R(1), R(3, 2), R(2), R(5)])
          and all(max(1 - R(2, m), 0) == 1 - R(2, m) for m in range(3, 30)))
    check("counterexample: (mu{0})^2 != (2 mu{0})^2 for mu{0} in {1,2}", all(w**2 != (2 * w)**2 for w in (1, 2)))
    p = sp.symbols("p")
    for poly, expect in ((x0, x0), (x1, -x1), (x0 * x1, 0), (x0**2, 2 * x0**2)):
        jac = sp.Matrix([[sp.diff(poly, x0), sp.diff(poly, x1)],
                         [sp.diff(x0 * x1 - b, x0), sp.diff(x0 * x1 - b, x1)]]).det()
        check(f"jacobianWith row order: delta({poly}) = {expect}", sp.expand(jac - expect) == 0)
    check("(uv - 8, u, v) = (u, v, 8) in Z[u,v]: (uv - 8) - v*u = -8", sp.expand((x0 * x1 - 8) - x1 * x0) == -8)
    check("length of Z_(2)/(2^3) is v_2(8) = 3; of Z_(2)/(2^m) is m",
          sp.multiplicity(2, 8) == 3 and all(sp.multiplicity(2, 2**m) == m for m in range(1, 20)))
    check("arrow patterns 8+8+8*7+2*8*7*6 = 744; 744*700 = 520800; 744*235 = 174840",
          8 + 8 + 56 + 2 * 336 == 744 and 744 * 700 == 520_800 and 744 * 235 == 174_840)
    check("binomial(d,d) = 1 (top exterior power is a line)", all(sp.binomial(d, d) == 1 for d in range(1, 12)))
    failed = [l for l, ok in checks if not ok]
    for label, ok in checks:
        print(f"[sympy] {'ok ' if ok else 'BAD'} {label}")
    print(f"[sympy] {len(checks) - len(failed)}/{len(checks)} exact checks pass (SymPy {sp.__version__})")
    rec = {"checks": [[l, ok] for l, ok in checks], "failed": failed, "sympy": sp.__version__, "time_utc": now_utc()}
    if ctx.work is not None:
        ctx.need_work()
        write_json(ctx.work / "receipts" / "sympy.json", rec)
    if failed:
        raise SystemExit(1)
    return rec


# -------------------------------------------------------------------------------------------------- spec

# Module #95 declarations cited by the report: name -> (line, keyword)
SPEC_ANCHORS = {
    "dlog": (24, "def"), "ordinary": (26, "def"), "logarithmic": (27, "def"), "ordinary_eq_range": (29, "theorem"),
    "ordinary_le_logarithmic": (56, "theorem"), "LogQuot": (65, "abbrev"), "Gamma": (97, "abbrev"),
    "RelativeGamma": (102, "abbrev"), "valueSurjection_surjective": (115, "theorem"), "unit_torsion_class": (134, "theorem"),
    "tame_equality": (140, "theorem"), "baseValueHom_injective": (180, "theorem"), "canonicalValueMap": (216, "def"),
    "canonicalValueMap_surjective": (220, "theorem"), "dvr_generators": (250, "theorem"),
    "uniformizer_sandwich": (269, "theorem"), "log_residue_dimension": (309, "theorem"),
    "four_lattice_exact": (336, "theorem"), "wedgeMap": (468, "def"), "archive_wedge": (472, "theorem"),
    "dvr_wedge_expansion": (486, "theorem"), "dvr_wedge_killed": (491, "theorem"), "line_quotient_length": (520, "theorem"),
    "top_wedge_one_bit": (564, "theorem"), "inLogLattice_single": (582, "theorem"),
    "prime_to_residue_equality": (609, "theorem"), "base_uniformizer_equality": (619, "theorem"),
    "maximal_ideal_witness": (627, "theorem"), "square_anchor": (643, "theorem"), "curve_anchor": (650, "theorem"),
    "jacobian": (681, "def"), "determinant": (684, "theorem"), "residue_determinant": (689, "theorem"),
    "determinant_mod_maximal": (698, "theorem"), "moving_differentials": (716, "theorem"),
    "loss_accounting": (745, "theorem"), "stabilization_loss": (753, "theorem"), "ramp": (760, "theorem"),
    "defect_ramp": (770, "theorem"), "sharp_values": (782, "theorem"), "archive_determinant_test": (909, "theorem"),
    "optimized_excess": (964, "theorem"), "integral_fivefold_resolution": (972, "theorem"), "System": (992, "structure"),
    "mass": (1006, "def"), "J": (1008, "def"), "one_factor": (1024, "theorem"), "mixed_power": (1115, "theorem"),
    "tensorization": (1123, "theorem"), "RealForm": (1152, "structure"), "power_sfinite": (1165, "instance"),
    "realJ": (1191, "def"), "symmetrized_mass": (1208, "theorem"), "real_bounds": (1225, "theorem"),
    "real_power_bounds": (1246, "theorem"), "real_power_eq": (1252, "theorem"), "pluriform_real_bound": (1269, "theorem"),
    "asymmetric_complex": (1289, "theorem"), "asymmetric_real_two": (1297, "theorem"), "relation": (1327, "def"),
    "hamiltonian": (1331, "def"), "plane_dualising": (1335, "theorem"), "split_derivation": (1361, "theorem"),
    "cokerEquiv": (1437, "def"), "split_length": (1444, "theorem"), "isNode_at_origin": (1470, "theorem"),
    "geometric_node": (1487, "theorem"), "dvr_geometric_node": (1510, "theorem"),
    "dualising_cokernel_length": (1521, "theorem"), "nodeSum_summand": (1531, "theorem"), "nonBorel": (1549, "theorem"),
    "weightedCounting": (1561, "def"), "bad_kernel": (1569, "theorem"), "prod_fallback": (1588, "theorem"),
    "atomSystem": (1594, "abbrev"), "arbitrary_measure_counterexample": (1622, "theorem"),
    "tensorLattice": (1898, "def"), "tensor_determinant_test": (1901, "theorem"), "tensor_one_archive": (1934, "theorem"),
    "dyadic_tensor_threshold": (1941, "theorem"), "stalkLength": (2163, "def"), "closed_stalk_length": (2189, "theorem"),
    "component_comparison": (2217, "theorem"), "tame_vertical_dvr": (2534, "theorem"), "iteratedMass": (2564, "def"),
    "iterated_tensorization": (2607, "theorem"), "iterated_eq_product": (2621, "theorem"),
    "anchor_field_bound": (4206, "theorem"), "corrected_bound": (4493, "theorem"), "curve": (4576, "def"),
    "sharp_chart": (4583, "theorem"), "dvr_wedge_left": (4979, "theorem"), "Factors": (5005, "structure"),
    "factors": (5125, "def"), "powerFactors": (5196, "def"), "invariantForm": (5220, "def"),
    "rational_dimension": (5270, "theorem"), "attained_in_archive": (5277, "theorem"), "nodeSum_single": (5807, "theorem"),
    "dyadic_stabilization": (6276, "theorem"), "finite_flex": (6379, "theorem"), "good_chart": (6529, "theorem"),
    "stabilized_power": (6555, "theorem"), "sixfold_all_valuations": (6611, "theorem"), "component_lower": (6795, "theorem"),
    "stabilized_exact": (6885, "theorem"), "power_cover": (7248, "theorem"), "short_power_upper": (7293, "theorem"),
    "component_necessary": (7323, "theorem"), "fivefold_integral_cut": (7340, "theorem"), "sharp_divisor": (7371, "theorem"),
    "sharp_archive_place": (7390, "theorem"), "dyadicTest": (7411, "def"), "power_scalar_exact": (7420, "theorem"),
    "costSet": (7438, "def"), "fixedFieldCost": (7440, "def"), "one_cost": (7451, "theorem"), "power_cost": (7454, "theorem"),
    "defect": (7457, "def"), "sharp_profile": (7459, "theorem"), "exact_defect_ramp": (7472, "theorem"),
    "stabilization_is_least": (7477, "theorem"),
}
CONSUMER_BOUNDARY = {
    "truly_mixed": 1520, "mixed_half_power": 1533, "asymmetric_real_fails": 1541, "unrestricted_product_fails": 1547,
    "node_three": 1551, "actual_square": 1557, "curve_step": 1566, "determinant_sign_integral": 1573,
    "ramp_has_extremizer": 1577, "length_one_realized": 1581, "omitted_off_diagonal_fails": 1587,
    "actual_sixfold_cut": 1592, "fivefold_scalar_cut": 2125, "five_fails_six_attains": 2132,
}
ARCHIVE_ANCHORS = [
    ("LangSilvermanConjecture", 53, r"^def InLogLattice\b"), ("LangSilvermanConjecture", 75, r"^def finLogNorm\b"),
    ("BogomolovMiyaokaYau", 105, r"^def jacobianWith\b"), ("BogomolovMiyaokaYau", 108, r"^def IsDualising\b"),
    ("BogomolovMiyaokaYau", 211, r"^abbrev NodeRing\b"), ("BogomolovMiyaokaYau", 213, r"^def IsNode\b"),
    ("BogomolovMiyaokaYau", 222, r"^def IsThick\b"), ("BogomolovMiyaokaYau", 224, r"^def Node\b"),
    ("BogomolovMiyaokaYau", 229, r"^def NodeIdentities\b"), ("BogomolovMiyaokaYau", 250, r"^def nodeSum\b"),
]
MATHLIB_ANCHORS = [
    ("Mathlib/MeasureTheory/Measure/Prod.lean", 169, r"The binary product of measures"),
    ("Mathlib/MeasureTheory/Measure/Prod.lean", 170, r"at least one of them is s-finite"),
    ("Mathlib/MeasureTheory/Measure/Prod.lean", 172, r"bind μ fun x : α => map \(Prod\.mk x\) ν"),
    ("Mathlib/MeasureTheory/Measure/Map.lean", 99, r"irreducible_def map"),
    ("Mathlib/MeasureTheory/Measure/Map.lean", 106, r"dirac Classical\.ofNonempty"),
    ("Mathlib/MeasureTheory/Measure/Map.lean", 125, r"theorem map_of_not_aemeasurable_of_ne_zero"),
    ("Mathlib/MeasureTheory/Measure/GiryMonad.lean", 155, r"theorem join_dirac"),
    ("Mathlib/MeasureTheory/Measure/GiryMonad.lean", 228, r"def bind"),
]
DECL_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?((?:(?:private|protected|noncomputable|nonrec)\s+)*)"
                     r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom|example)\b")
HYGIENE_TOKENS = [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\bnativeDecide\b", r"\baxiom\b", r"\bunsafe\b",
                  r"\bimplemented_by\b", r"\bextern\b", r"\bopaque\b", r"\brun_cmd\b", r"#eval\b", r"\bskipKernelTC\b",
                  r"\bofReduceBool\b", r"\btrustCompiler\b", r"\bdecide\s*:=\s*true\b", r"\bcsimp\b"]
DECL_CENSUS = {
    MODULE: {"theorem public": 218, "theorem private": 57, "def public": 83, "def private": 13, "abbrev public": 18,
             "abbrev private": 3, "structure public": 5, "instance public": 1},
    CONSUMER: {"theorem public": 232, "def private": 1, "abbrev private": 1},
}
SET_OPTIONS = {MODULE: [[13, "set_option autoImplicit false"], [3061, "set_option maxHeartbeats 450000 in"]],
               CONSUMER: [[5, "set_option autoImplicit false"]]}
ALLOWED_TOKENS = {CONSUMER: {r"\brun_cmd\b": 1}}  # the consumer's positive-control block declares nothing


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


def author_report_anchors() -> dict:
    text = pin_blob(AUTHOR_REPORT_REL).decode()
    base = Path(AUTHOR_REPORT_REL).parent
    links = re.findall(r"\]\(([^)\s#]+)(?:#L(\d+)(?:-L(\d+))?)?\)", text)
    rows = []
    for target, lo, hi in links:
        if not lo:
            continue
        rel = os.path.normpath(str(base / target))
        present = subprocess.run(["git", "-C", str(REPO), "cat-file", "-e", f"{PIN}:{rel}"], capture_output=True).returncode == 0
        data = pin_blob(rel).decode("utf-8", "replace") if present else None
        lines = data.splitlines() if data is not None else []
        a, b = int(lo), int(hi or lo)
        first = lines[a - 1] if data is not None and 0 < a <= len(lines) else None
        kind = ("declaration" if first is not None and rel.endswith(".lean") and DECL_RE.match(first) else
                "python-def" if first is not None and rel.endswith(".py") and first.startswith("def ") else
                "blank" if first is not None and not first.strip() else "other")
        rows.append({"target": rel, "lines": [a, b], "in_range": data is not None and 0 < a <= b <= len(lines),
                     "kind": kind, "name": (re.findall(r"(?:theorem|def|abbrev|structure|instance)\s+(\S+)", first or "")
                                            or [None])[0]})
    return {"links": len(links), "anchored": len(rows), "rows": rows,
            "lean_declaration_anchors": sum(r["kind"] == "declaration" for r in rows),
            "out_of_range": [r for r in rows if not r["in_range"]],
            "python_def_anchors": sum(r["kind"] == "python-def" for r in rows),
            "non_declaration": [r for r in rows if r["kind"] not in ("declaration",)]}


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
    bad_anchor = [n for n, (ln, kw) in SPEC_ANCHORS.items()
                  if not anchor_ok(lines, ln, rf"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*{kw}\s+(?:\S+\.)?{re.escape(n)}(?![\w'₀-₉])")]
    clines = sources[CONSUMER].splitlines()
    bad_boundary = [n for n, ln in CONSUMER_BOUNDARY.items() if not anchor_ok(clines, ln, rf"^theorem {re.escape(n)}\b")]
    checks_ = sum(1 for l in clines if re.match(r"\s*theorem check_", l))
    boundary_public = [m.group(1) for m in re.finditer(r"(?m)^theorem (\w+)", sources[CONSUMER]) if not m.group(1).startswith("check_")]
    members, _ = tar_members((REPO / TAR_REL).read_bytes())
    arch = {Path(n).stem: d.decode().splitlines() for n, d in members.items()}
    bad_archive = [f"{m}:{ln}" for m, ln, pat in ARCHIVE_ANCHORS if not anchor_ok(arch[m], ln, pat)]
    mathlib = Path(ctx.toolkit_config_all()["DEFAULT_MATHLIB_SRC"])
    bad_mathlib = [f"{rel}:{ln}" for rel, ln, pat in MATHLIB_ANCHORS
                   if not anchor_ok((mathlib / rel).read_text(encoding="utf-8").splitlines(), ln, pat)]
    dyadic = "\n".join(lines[7410:7419])
    definitional = {
        "dyadicTest d=n+2 quantifies over every V with v(2)<1": "∀ V : ValuationSubring P.K, V.valuation 2<1 → (2:P.K)^k∈tensorLattice V (P.D ∘ e) m" in dyadic,
        "dyadicTest d=1 is the #93 logTest of the #94 curve": "Wave16.M93.Native.logTest Wave17.M94.Isogeny.x Wave17.M94.Isogeny.y m (2^k)" in dyadic,
        "finLogNorm infimum over number-field extensions": "⨅ (L' : Type) (_ : Field L') (_ : NumberField L')" in "\n".join(arch["LangSilvermanConjecture"][74:84]),
        "finLogNorm bounded-denominator side condition": "∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O" in "\n".join(arch["LangSilvermanConjecture"][74:84]),
        "Node pairs a geometric point with a thickness": "IsThick f P (q.1 (IsLocalRing.closedPoint _)) q.2}" in "\n".join(arch["BogomolovMiyaokaYau"][223:225]),
        "uniqueness of the thickness is an archive identity, not a definition": "∀ m', IsThick f (f y).asIdeal y m' → m' = m" in "\n".join(arch["BogomolovMiyaokaYau"][228:235]),
        "nodeSum_single assumes a unique node and empty fibres elsewhere": "(one : ∀ z : Node f P.asIdeal, z=q)" in "\n".join(lines[5806:5812]),
        "counterexample product is Mathlib's fallback": "Measure.map_of_not_aemeasurable_of_ne_zero h nz,Measure.join_dirac" in "\n".join(lines[1587:1592]),
    }
    for k, v in definitional.items():
        if not v:
            problems.append(f"definitional text: {k}")
    authors = author_report_anchors()
    rep.update(spec_anchors=len(SPEC_ANCHORS), bad_spec_anchors=bad_anchor, consumer_check_theorems=checks_,
               consumer_boundary=boundary_public, bad_boundary=bad_boundary, archive_anchors=len(ARCHIVE_ANCHORS),
               bad_archive=bad_archive, mathlib_anchors=len(MATHLIB_ANCHORS), bad_mathlib=bad_mathlib,
               definitional=definitional, author_report=authors)
    if bad_anchor or bad_boundary or bad_archive or bad_mathlib:
        problems.append(f"anchors: {bad_anchor} {bad_boundary} {bad_archive} {bad_mathlib}")
    if checks_ != 218 or sorted(boundary_public) != sorted(CONSUMER_BOUNDARY):
        problems.append(f"consumer: {checks_} check_ theorems, boundary {boundary_public}")
    if authors["out_of_range"] or authors["anchored"] != 51 or authors["lean_declaration_anchors"] != 49:
        problems.append(f"author anchors: {authors['anchored']} anchored, {authors['lean_declaration_anchors']} on declarations")
    print(f"[spec] {len(SPEC_ANCHORS)} Module #95 anchors, {len(CONSUMER_BOUNDARY)} consumer boundary theorems, "
          f"{len(ARCHIVE_ANCHORS)} archive and {len(MATHLIB_ANCHORS)} Mathlib anchors checked; bad {bad_anchor + bad_boundary + bad_archive + bad_mathlib}")
    print(f"[spec] consumer: {checks_} check_ theorems + {len(boundary_public)} boundary theorems")
    print(f"[spec] author report: {authors['links']} links, {authors['anchored']} line anchors, "
          f"{authors['lean_declaration_anchors']} on Lean declarations; not on a declaration: "
          f"{[(r['target'], r['lines'][0], r['kind']) for r in authors['non_declaration']]}")
    for k, v in definitional.items():
        print(f"[spec] {'ok ' if v else 'BAD'} {k}")
    rep["problems"] = problems
    if ctx.work is not None:
        ctx.need_work()
        write_json(ctx.work / "receipts" / "spec.json", rep)
    print(f"[spec] {'OK' if not problems else 'FAILED ' + str(problems)}")
    if problems:
        raise SystemExit(1)
    return rep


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
    got = {
        "toolkit passed": (tk["passed"], tk["total"]),
        "toolkit sha256": meta["toolkit_sha256"],
        "toolkit M95 compile/replay/audit s": (rows[MODULE]["seconds"], rows[MODULE]["replay_seconds"], rows[MODULE]["axiom_seconds"]),
        "toolkit M95 decls/theorems/controls": (rows[MODULE]["stored_decls_audited"], rows[MODULE]["theorems_audited"],
                                                rows[MODULE]["positive_controls_checked"]),
        "toolkit consumer compile/replay/audit s": (rows[CONSUMER]["seconds"], rows[CONSUMER]["replay_seconds"],
                                                    rows[CONSUMER]["axiom_seconds"]),
        "toolkit consumer decls/theorems/controls": (rows[CONSUMER]["stored_decls_audited"], rows[CONSUMER]["theorems_audited"],
                                                     rows[CONSUMER]["positive_controls_checked"]),
        "toolkit objects": (rows[MODULE]["olean_sha256"], rows[CONSUMER]["olean_sha256"]),
        "fresh attempt / wall s": (attempt, fresh["wall_seconds"]),
        "fresh M95 compile/replay s": (frows[MODULE]["compile_seconds"], frows[MODULE]["replay_seconds"]),
        "fresh consumer compile/replay s": (frows[CONSUMER]["compile_seconds"], frows[CONSUMER]["replay_seconds"]),
        "fresh objects": (frows[MODULE]["olean_sha256"], frows[CONSUMER]["olean_sha256"]),
        "fresh prerequisites equal Audit #31": sum(bool(r.get("equals_certified_audit31")) for r in fresh["rows"]),
        "walker M95 s / figures": (wm["seconds"], wm["figures"]["owned"], wm["figures"]["closure"]),
        "walker consumer s / figures": (wc["seconds"], wc["figures"]["owned"], wc["figures"]["closure"]),
        "controls ok": (sum(r["ok"] for r in ctl["rows"]), len(ctl["rows"])),
        "auditor consumer": (cons["compile_exit"], cons["warnings"], cons["errors"], cons["replay_exit"], cons["counts"]),
        "auditor consumer s / object": (cons["compile_seconds"], cons["replay_seconds"], cons["olean_sha256"]),
    }
    return got, tk["failed"] == 0 and wm["ok"] and wc["ok"] and ctl["ok"] and cons["ok"]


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
    t("cost numerators: 20,27,34,41,48,56", [cost_numerator(d) for d in range(2, 8)] == [20, 27, 34, 41, 48, 56])
    stand_in = h1_spellings([("5", "7")])  # a stand-in pair, never the holdout
    t("H1 spellings catch a stand-in curve in several forms",
      h1_count("y^2 = x^3 + 5x + 7, chartY (5) 7, (5, 7), ⟨0,0,0,5,7⟩", stand_in) >= 4)
    t("H1 spellings ignore a different curve", h1_count("y^2 = x^3 + 5x + 71 and x^3 - x", stand_in) == 0)
    t("H1 source line yields two pairs (count only)", len(h1_patterns()) == 14)
    t("walker template has every placeholder", all(k in WALKER_LEAN for k in ("TARGET_MODULE", "REFERENCE_MODULE",
                                                                              "ARCHIVE_MODULE_NAMES", "AUDIT_HEARTBEATS")))
    t("auditor consumer imports Module #95 and the author consumer",
      imports_of(AUDITOR_CONSUMER_LEAN)[:2] == [MODULE, CONSUMER])
    t("control modules: one clean, five bad", sum(1 for _, _, e in CONTROL_MODULES if not e) == 1 and len(CONTROL_MODULES) == 6)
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

STAGES = {"custody": None, "toolkit": stage_toolkit, "fresh": stage_fresh, "walker": stage_walker,
          "controls": stage_controls, "consumer": stage_consumer, "sympy": stage_sympy, "spec": stage_spec,
          "receipts": stage_receipts, "deliverables": stage_deliverables}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--work", type=Path, default=Path(os.environ["GATEB32_WORK"]) if os.environ.get("GATEB32_WORK") else None)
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
    "toolkit passed": [10, 10],
    "toolkit sha256": "ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9",
    "toolkit M95 compile/replay/audit s": [68.095, 24.488, 5.803],
    "toolkit M95 decls/theorems/controls": [934, 700, 8],
    "toolkit consumer compile/replay/audit s": [11.41, 4.163, 5.742],
    "toolkit consumer decls/theorems/controls": [237, 235, 8],
    "toolkit objects": ["d57a1ebbc14c2b62e3b250de2b94101e52138710d6aaff2fc96ee7e6f71b109d", "00669063731b44c0da71cf61f868a6cc97a3b61c823a121ee97049a8a022c6da"],
    "fresh attempt / wall s": [2, 438.968],
    "fresh M95 compile/replay s": [52.924, 24.501],
    "fresh consumer compile/replay s": [11.58, 3.93],
    "fresh objects": ["d57a1ebbc14c2b62e3b250de2b94101e52138710d6aaff2fc96ee7e6f71b109d", "00669063731b44c0da71cf61f868a6cc97a3b61c823a121ee97049a8a022c6da"],
    "fresh prerequisites equal Audit #31": 16,
    "walker M95 s / figures": [77.998, 934, 64386],
    "walker consumer s / figures": [72.59, 237, 64635],
    "controls ok": [6, 6],
    "auditor consumer": [0, 0, 0, 0, {"GATEB32-LITERAL-OK": 30, "GATEB32-LITERAL-REJECT-OK": 5, "GATEB32-NO-STORED-PROOF-OK": 20, "GATEB32-STORED-PROOF-FOUND-OK": 2}],
    "auditor consumer s / object": [5.998, 3.885, "4386177136ed6b06cf84c836bc466ea378f935d87818e1638b1379c58f0f650e"],
}


# ----------------------------------------------------------------------------------------- embedded Lean

WALKER_LEAN = r'''import «TARGET_MODULE»
import Lean

/-!
Gate-B #32 independent kernel-environment walker (auditor-authored).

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

namespace GateB32Walk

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

end GateB32Walk

open GateB32Walk in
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

  -- (2c) owned constants inside an archive namespace: each must be a generated equation lemma of an
  -- archive-owned definition whose two sides are definitionally equal
  let mut archiveNsAudit : Array Json := #[]
  let mut archiveNsBad : Array Name := #[]
  for n in inArchiveNs do
    let some ci := kenv.find? n | continue
    let base := n.getPrefix
    let last := lastStr n
    let generated := last == "eq_def" || (last.startsWith "eq_" && last.length > 3 && (last.toList.drop 3).all Char.isDigit)
    let baseIsArchiveDef := isArchiveOwned base && (match kenv.find? base with | some (.defnInfo _) => true | _ => false)
    let isThm := ci matches .thmInfo _
    let shape ← liftTermElabM <| tryCatchRuntimeEx (do
        forallTelescope ci.type fun _ body => do
          let some (_, lhs, rhs) := body.eq? | return "not-an-equation"
          unless lhs.getAppFn.constName? == some base do return "lhs-head-differs"
          if (← withoutModifyingState (isDefEq lhs rhs)) then return "defeq-unfolding" else return "not-defeq")
      (fun _ => pure "undecided")
    let ok := isThm && generated && baseIsArchiveDef && shape == "defeq-unfolding"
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
    ("reference_public_uncovered", toJson (uncoveredPublic.map toString))]
  for line in declLines do IO.println s!"DECL\t{line}"
  IO.println ("GATEB32_WALK " ++ report.compress)
'''

AUDITOR_CONSUMER_LEAN = r'''import Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode
import Wave17_M95_Consumer
import Lean

/-!
Gate-B #32 auditor consumer for Module #95 (Opus 5.5, auditor-authored).

* `#literal_type c : T` elaborates the closed term `T` written by the auditor and compares it with the
  stored kernel type of `c`, node by node up to binder names. Section variables, `include`d
  hypotheses, instance arguments and universe parameters cannot hide: an extra or missing binder is a
  mismatch. Nothing is unified against `c`.
* `#no_stored_proof M : T` fails if a constant stored by module `M` has a type definitionally equal
  to `T`; an undecided comparison also fails.
* The `example`s below are fresh kernel-checked proofs from the stored theorems: definitional
  unfoldings of the module's predicates, numeric thresholds on both sides of each cut, and concrete
  non-vacuity instances.
-/

namespace GateB32Tools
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
  | some lvl => logInfo m!"GATEB32-LITERAL-OK[{lvl}] {n} | owner={ownerOf (← getEnv) n}"
  | none => throwError "LITERAL-MISMATCH {n}"

/-- Negative control of `#literal_type`: a deliberately altered statement must be rejected. -/
elab "#literal_type_rejects " id:ident " : " t:term : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  match ← literalLevel n t with
  | some lvl => throwError "UNEXPECTED-LITERAL-MATCH[{lvl}] {n}"
  | none => logInfo m!"GATEB32-LITERAL-REJECT-OK {n}"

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
  logInfo m!"GATEB32-NO-STORED-PROOF-OK module={m.getId} scanned={scanned} target={t}"

/-- Positive control of `#no_stored_proof`: a statement that the module does store must be found. -/
elab "#stored_proof_found " m:ident " : " t:term : command => do
  let (scanned, hits, _) ← storedProofScan m.getId t
  if hits.isEmpty then throwError "STORED-PROOF-NOT-FOUND {t}"
  logInfo m!"GATEB32-STORED-PROOF-FOUND-OK module={m.getId} scanned={scanned} hits={hits}"

end GateB32Tools

open MeasureTheory KaehlerDifferential
open scoped ENNReal TensorProduct
open LangSilvermanConjecture.Arithmetic.AbelianHeights (InLogLattice)
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve (IsDualising PlaneRing jacobianWith)
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting (NodeRing Node nodeSum IsNode IsThick)

/-! ## Block 1: value groups, logarithmic lattices and the top-wedge bit -/

#literal_type Wave17.M95.ordinary_le_logarithmic :
  ∀ {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F),
    Wave17.M95.ordinary (K := K) W ≤ Wave17.M95.logarithmic W

#literal_type Wave17.M95.canonicalValueMap_surjective :
  ∀ {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F),
    Function.Surjective (Wave17.M95.canonicalValueMap (K := K) W)

#literal_type Wave17.M95.tame_equality :
  ∀ {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F),
    (∀ g : Wave17.M95.RelativeGamma (K := K) W, ∃ n : ℕ, n • g = 0 ∧ IsUnit (n : W)) →
      Wave17.M95.logarithmic (K := K) W = Wave17.M95.ordinary W

#literal_type Wave17.M95.uniformizer_sandwich :
  ∀ {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
    [IsDiscreteValuationRing W] (π : W), Irreducible π →
      Wave17.M95.ordinary (K := K) W ≤ Wave17.M95.logarithmic W ∧
        ∀ x ∈ Wave17.M95.logarithmic (K := K) W, π • x ∈ Wave17.M95.ordinary W

#literal_type Wave17.M95.archive_wedge :
  ∀ {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
    (d : ℕ) (z : ⋀[F]^d Ω[F⁄K]),
      InLogLattice W 1 z ↔
        z ∈ Wave17.M95.Wedge.image (Wave17.M95.wedgeMap W d) (Wave17.M95.logarithmic (K := K) W)

#literal_type Wave17.M95.top_wedge_one_bit :
  ∀ {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
    [IsDiscreteValuationRing W] [FiniteDimensional F Ω[F⁄K]] (d : ℕ),
      Module.finrank F Ω[F⁄K] = d → ∀ (π : W), Irreducible π →
        Module.length W (Wave17.M95.latticeQuotient
          (Wave17.M95.Wedge.image (Wave17.M95.wedgeMap (K := K) W d) (Wave17.M95.logarithmic W))
          (Wave17.M95.Wedge.image (Wave17.M95.wedgeMap (K := K) W d) (Wave17.M95.ordinary W))) ≤ 1

-- the value group and the relative value group are the literal quotients of `Fˣ`
example {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F) :
    Wave17.M95.Gamma W = (Additive Fˣ ⧸ W.unitGroup.toAddSubgroup) := rfl
example {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F) :
    Wave17.M95.logarithmic (K := K) W =
      Submodule.span W (Set.range fun u : Fˣ => (u : F)⁻¹ • KaehlerDifferential.D K F (u : F)) := rfl
example {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F) :
    Wave17.M95.ordinary (K := K) W = Submodule.span W (Set.range fun x : W => KaehlerDifferential.D K F (x : F)) :=
  rfl

/-! ## Block 2: moving frame, sharp divisor, exact costs, stabilization -/

#literal_type Wave17.M95.Frame.determinant :
  ∀ {A : Type u_1} [CommRing A] (a₁ a₂ a₃ a₄ : A),
    (Wave17.M95.Frame.jacobian a₁ a₂ a₃ a₄).det = 3*a₃^2 - 2*a₁*a₂*a₃ + a₁^2*a₄

example (a₁ a₂ a₃ a₄ : ℤ) :
    Wave17.M95.Frame.jacobian a₁ a₂ a₃ a₄ = !![3, -a₁, 0; 2*a₂, -a₃, -a₁; a₄, 0, -a₃] := rfl

#literal_type Wave17.M95.Frame.ramp :
  ∀ (d : ℕ), 2 ≤ d → d ≤ 6 → ∀ (t D : ℝ), min (4*t) D - ((d:ℝ)-2)*t ≤ (6-(d:ℝ))/4*D

#literal_type Wave17.M95.Frame.defect_ramp :
  ∀ (d : ℕ), 2 ≤ d → d ≤ 6 → ∀ (δ₂ δd : ℝ),
    (∀ ε : ℝ, 0 < ε → ∃ t : ℝ, δd ≤ min (4*t) (δ₂+ε) - ((d:ℝ)-2)*t) → δd ≤ (6-(d:ℝ))/4*δ₂

#literal_type Wave17.M95.tensor_one_archive :
  ∀ {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F) {d : ℕ}
    [FiniteDimensional F Ω[F⁄K]], Module.finrank F Ω[F⁄K] = d →
      ∀ (D : Fin d → Derivation K F F) (ω : ⋀[F]^d Ω[F⁄K]), Wave17.M95.determinantCoordinate D ω = 1 →
        ∀ (a : F), a ∈ Wave17.M95.tensorLattice W D 1 ↔ InLogLattice W 1 (a • ω)

example {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F) {d : ℕ}
    (D : Fin d → Derivation K F F) (m : ℕ) :
    Wave17.M95.tensorLattice W D m =
      Submodule.span W (Set.range fun u : Fin m → Fin d → Fˣ => ∏ j, (Wave17.M95.logJacobian D (u j)).det) := rfl

#literal_type Wave17.M95.E1.sharp_divisor :
  ∀ (n : ℕ),
    let P := Wave17.M95.E1.powerFactors n
    ∃ V : ValuationSubring P.K, (∀ c : Wave17.M95.E1.Q₂, algebraMap Wave17.M95.E1.Q₂ P.K c ∈ V ↔ ‖c‖ ≤ 1) ∧
      V.valuation 2 < 1 ∧
      ∀ f : (Fin 2 ⊕ Fin n) → P.Kˣ, V.valuation (Matrix.of fun i j => P.D j (f i)/(f i:P.K)).det^16
        ≤ V.valuation 2^(8*(2+n)+(4-n))

#literal_type Wave17.M95.E1.power_scalar_exact :
  ∀ (n m k : ℕ), Wave17.M95.E1.dyadicTest (n+2) m k ↔ (8*(2+n)+(4-n))*m ≤ 16*k

#literal_type Wave17.M95.E1.one_cost : Wave17.M95.E1.fixedFieldCost 1 = 7/8

#literal_type Wave17.M95.E1.power_cost :
  ∀ (n : ℕ), Wave17.M95.E1.fixedFieldCost (n+2) = ((8*(2+n)+(4-n) : ℕ) : ℝ) / (16:ℝ)

#literal_type Wave17.M95.E1.sharp_profile :
  Wave17.M95.E1.defect 1 = 3/8 ∧ Wave17.M95.E1.defect 2 = 1/4 ∧ Wave17.M95.E1.defect 3 = 3/16 ∧
    Wave17.M95.E1.defect 4 = 1/8 ∧ Wave17.M95.E1.defect 5 = 1/16 ∧ Wave17.M95.E1.defect 6 = 0 ∧
    Wave17.M95.E1.fixedFieldCost 5 = 41/16 ∧ Wave17.M95.E1.fixedFieldCost 6 = 3

#literal_type Wave17.M95.E1.exact_defect_ramp :
  ∀ (d : ℕ), 2 ≤ d → d ≤ 6 → Wave17.M95.E1.defect d = ((6-(d:ℝ))/4) * Wave17.M95.E1.defect 2

#literal_type Wave17.M95.E1.stabilization_is_least :
  IsLeast {a : ℕ | ∀ d, a ≤ d → 1 ≤ d → Wave17.M95.E1.defect d = 0} 6

#literal_type Wave17.M95.E1.fivefold_integral_cut :
  ∀ (k : ℕ),
    let P := Wave17.M95.E1.powerFactors 3
    let e := (finSumFinEquiv (m:=2) (n:=3)).symm
    let ω := exteriorPower.ιMulti P.K 5 (Wave17.M95.E1.invariantForm P ∘ e)
    (∀ W : ValuationSubring P.K, W.valuation 2 < 1 → InLogLattice W 1 ((2:P.K)^k • ω)) ↔ 41 ≤ 16*k

#literal_type Wave17.M95.E1.sixfold_all_valuations :
  let P := Wave17.M95.E1.powerFactors 4
  let e := (finSumFinEquiv (m:=2) (n:=4)).symm
  let ω := exteriorPower.ιMulti P.K 6 (Wave17.M95.E1.invariantForm P ∘ e)
  ∀ V : ValuationSubring P.K, V.valuation 2 < 1 → InLogLattice V 1 ((8:P.K) • ω)

#literal_type Wave17.M95.E1.stabilized_exact :
  ∀ (n : ℕ), 4 ≤ n →
    let P := Wave17.M95.E1.powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (Wave17.M95.E1.invariantForm P ∘ e)
    ∃ V : ValuationSubring P.K, (∀ c : Wave17.M95.E1.Q₂, algebraMap Wave17.M95.E1.Q₂ P.K c ∈ V ↔ ‖c‖ ≤ 1) ∧
      V.valuation 2 < 1 ∧ ∀ a : P.K, InLogLattice V 1 (a • ω) ↔ V.valuation a^2 ≤ V.valuation 2^(2+n)

-- the cost is the infimum of the module's own admissible ratios; dimension `n+2` quantifies over every
-- valuation subring of the generated function field with `v(2) < 1` and uses `tensorLattice`
example (n m k : ℕ) :
    Wave17.M95.E1.dyadicTest (n+2) m k =
      ∀ V : ValuationSubring (Wave17.M95.E1.powerFactors n).K, V.valuation 2 < 1 →
        (2:(Wave17.M95.E1.powerFactors n).K)^k ∈
          Wave17.M95.tensorLattice V ((Wave17.M95.E1.powerFactors n).D ∘ (finSumFinEquiv (m:=2) (n:=n)).symm) m :=
  rfl
example (m k : ℕ) : Wave17.M95.E1.dyadicTest 0 m k = False := rfl
example (d : ℕ) : Wave17.M95.E1.fixedFieldCost d = sInf (Wave17.M95.E1.costSet d) := rfl
example (d : ℕ) : Wave17.M95.E1.costSet d =
    {r : ℝ | ∃ (m k : ℕ), 0 < m ∧ Wave17.M95.E1.dyadicTest d m k ∧ r = (k:ℝ)/m} := rfl
example (d : ℕ) : Wave17.M95.E1.defect d = Wave17.M95.E1.fixedFieldCost d - (d:ℝ)/2 := rfl
example : Wave17.M95.E1.curve = ⟨0, 0, 0, -1, 0⟩ := rfl

-- both sides of every cut, from the stored law (fresh proofs)
example : Wave17.M95.E1.dyadicTest 2 4 5 ∧ ¬ Wave17.M95.E1.dyadicTest 2 4 4 :=
  ⟨(Wave17.M95.E1.power_scalar_exact 0 4 5).2 (by decide), mt (Wave17.M95.E1.power_scalar_exact 0 4 4).1 (by decide)⟩
example : Wave17.M95.E1.dyadicTest 3 16 27 ∧ ¬ Wave17.M95.E1.dyadicTest 3 16 26 :=
  ⟨(Wave17.M95.E1.power_scalar_exact 1 16 27).2 (by decide), mt (Wave17.M95.E1.power_scalar_exact 1 16 26).1 (by decide)⟩
example : Wave17.M95.E1.dyadicTest 4 8 17 ∧ ¬ Wave17.M95.E1.dyadicTest 4 8 16 :=
  ⟨(Wave17.M95.E1.power_scalar_exact 2 8 17).2 (by decide), mt (Wave17.M95.E1.power_scalar_exact 2 8 16).1 (by decide)⟩
example : Wave17.M95.E1.dyadicTest 5 16 41 ∧ ¬ Wave17.M95.E1.dyadicTest 5 16 40 :=
  ⟨(Wave17.M95.E1.power_scalar_exact 3 16 41).2 (by decide), mt (Wave17.M95.E1.power_scalar_exact 3 16 40).1 (by decide)⟩
example : Wave17.M95.E1.dyadicTest 6 1 3 ∧ ¬ Wave17.M95.E1.dyadicTest 6 1 2 :=
  ⟨(Wave17.M95.E1.power_scalar_exact 4 1 3).2 (by decide), mt (Wave17.M95.E1.power_scalar_exact 4 1 2).1 (by decide)⟩
example : Wave17.M95.E1.dyadicTest 9 2 9 ∧ ¬ Wave17.M95.E1.dyadicTest 9 2 8 :=
  ⟨(Wave17.M95.E1.power_scalar_exact 7 2 9).2 (by decide), mt (Wave17.M95.E1.power_scalar_exact 7 2 8).1 (by decide)⟩
-- Tensor degree one alone (for d ≥ 2 the literal archive predicate, by `tensor_one_archive`) only sees the
-- integral cost ⌈N/16⌉: the fivefold needs 2^3 and the sevenfold 2^4 > 2^(7/2), so the defect would stay 1/2
-- at every odd dimension; stabilization at six uses the higher tensor degrees.
example : Wave17.M95.E1.dyadicTest 5 1 3 ∧ ¬ Wave17.M95.E1.dyadicTest 5 1 2 ∧
    Wave17.M95.E1.dyadicTest 7 1 4 ∧ ¬ Wave17.M95.E1.dyadicTest 7 1 3 :=
  ⟨(Wave17.M95.E1.power_scalar_exact 3 1 3).2 (by decide), mt (Wave17.M95.E1.power_scalar_exact 3 1 2).1 (by decide),
   (Wave17.M95.E1.power_scalar_exact 5 1 4).2 (by decide), mt (Wave17.M95.E1.power_scalar_exact 5 1 3).1 (by decide)⟩
example : Wave17.M95.E1.fixedFieldCost 5 > 5/2 ∧ Wave17.M95.E1.defect 5 ≠ 0 := by
  obtain ⟨_, _, _, _, h5, _, c5, _⟩ := Wave17.M95.E1.sharp_profile
  exact ⟨by rw [c5]; norm_num, by rw [h5]; norm_num⟩
example (d : ℕ) (h : 6 ≤ d) : Wave17.M95.E1.fixedFieldCost d = (d:ℝ)/2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
  rw [Wave17.M95.E1.power_cost n, show 4 - n = 0 by omega, Nat.add_zero]
  push_cast; ring
-- the sixfold place of `stabilized_exact` accepts `8` and rejects `4` at degree one (literal archive predicate)
example :
    let P := Wave17.M95.E1.powerFactors 4
    let e := (finSumFinEquiv (m:=2) (n:=4)).symm
    let ω := exteriorPower.ιMulti P.K 6 (Wave17.M95.E1.invariantForm P ∘ e)
    ∃ V : ValuationSubring P.K, InLogLattice V 1 ((8:P.K) • ω) ∧ ¬ InLogLattice V 1 ((4:P.K) • ω) := by
  obtain ⟨V, _, small, test⟩ := Wave17.M95.E1.stabilized_exact 4 (by decide)
  refine ⟨V, (test 8).2 ?_, fun h => ?_⟩
  · rw [show (8:(Wave17.M95.E1.powerFactors 4).K) = 2^3 by norm_num, map_pow, ← pow_mul]
  · have bad := (test 4).1 h
    rw [show (4:(Wave17.M95.E1.powerFactors 4).K) = 2^2 by norm_num, map_pow, ← pow_mul] at bad
    exact (pow_lt_pow_right_of_lt_one₀ (V.valuation.pos_iff.mpr (by norm_num)) small (by decide : 2*2 < 2+4)).not_ge bad

/-! ## Block 3: archimedean tensorization -/

#literal_type Wave17.M95.Arch.tensorization :
  ∀ (S : Wave17.M95.Arch.System.{u, v}) (q : ℝ), 0 < q → ∀ [SFinite S.μ] (n : ℕ),
    Wave17.M95.Arch.J (Wave17.M95.Arch.power S n) q = (Wave17.M95.Arch.J S q)^(n+1)

#literal_type Wave17.M95.Arch.iterated_tensorization :
  ∀ (S : Wave17.M95.Arch.System.{u, v}) (q : ℝ), 0 < q → ∀ (n : ℕ),
    (⨅ v : {v : (Wave17.M95.Arch.power S n).V // (Wave17.M95.Arch.power S n).ev v = 1},
      Wave17.M95.Arch.iteratedMass S q n v) = (Wave17.M95.Arch.J S q)^(n+1)

#literal_type Wave17.M95.Arch.real_bounds :
  ∀ {S : Wave17.M95.Arch.System.{u, v}} (C : Wave17.M95.Arch.RealForm S) (q : ℝ), 0 < q →
    Wave17.M95.Arch.J S q ≤ Wave17.M95.Arch.realJ C q ∧
      Wave17.M95.Arch.realJ C q ≤ (2:ℝ≥0∞)^(max (1-q) 0) * Wave17.M95.Arch.J S q

#literal_type Wave17.M95.Arch.real_power_eq :
  ∀ {S : Wave17.M95.Arch.System.{u, v}} (C : Wave17.M95.Arch.RealForm S) [SFinite S.μ] (q : ℝ), 1 ≤ q →
    ∀ (n : ℕ), Wave17.M95.Arch.realJ (C.power n) q = (Wave17.M95.Arch.J S q)^(n+1)

#literal_type Wave17.M95.Arch.arbitrary_measure_counterexample :
  ∃ μ : Measure ℝ, Wave17.M95.Arch.J (Wave17.M95.Arch.power (Wave17.M95.Arch.atomSystem μ) 1) 1 ≠
    (Wave17.M95.Arch.J (Wave17.M95.Arch.atomSystem μ) 1)^2

example (S : Wave17.M95.Arch.System.{0, 0}) (q : ℝ) (v : S.V) :
    Wave17.M95.Arch.mass S q v = ∫⁻ x, ‖S.sectionAt x v‖ₑ ^ q ∂S.μ := rfl
example (S : Wave17.M95.Arch.System.{0, 0}) (q : ℝ) :
    Wave17.M95.Arch.J S q = ⨅ v : {v : S.V // S.ev v = 1}, Wave17.M95.Arch.mass S q v := rfl
example (S T : Wave17.M95.Arch.System.{0, 0}) : (Wave17.M95.Arch.prod S T).μ = S.μ.prod T.μ := rfl
-- the counterexample's product is Mathlib's fallback value: for a nonzero measure and a kernel that is
-- not a.e. measurable, `Measure.prod` unfolds to `join (dirac Classical.ofNonempty)`
example (μ : Measure ℝ) (nz : μ ≠ 0) (h : ¬ AEMeasurable (fun x : ℝ => μ.map (Prod.mk x)) μ) :
    μ.prod μ = (Classical.ofNonempty : Measure (ℝ × ℝ)) := by
  rw [Measure.prod, Measure.bind, Measure.map_of_not_aemeasurable_of_ne_zero h nz, Measure.join_dirac]

/-! ## Block 4: the split node `uv = π^m` -/

#literal_type Wave17.M95.Node.split_derivation :
  ∀ {A : Type} [CommRing A] (a : A),
    ∃ δ : Derivation A (Wave17.M95.Node.Ring a) (Wave17.M95.Node.Ring a), IsDualising δ ∧
      δ (Wave17.M95.Node.coord a 0) = Wave17.M95.Node.coord a 0 ∧
      δ (Wave17.M95.Node.coord a 1) = -Wave17.M95.Node.coord a 1 ∧
      LinearMap.range δ.liftKaehlerDifferential = Wave17.M95.Node.jacIdeal a

#literal_type Wave17.M95.Node.split_length :
  ∀ {A : Type} [CommRing A] (π : A) [IsDomain A] [IsDiscreteValuationRing A],
    Irreducible π → ∀ (m : ℕ),
      Module.length (Wave17.M95.Node.Ring (π^m)) (Wave17.M95.Node.Coker (π^m)) = m ∧
        Module.length A (Wave17.M95.Node.Coker (π^m)) = m

#literal_type Wave17.M95.Node.dualising_cokernel_length :
  ∀ {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (π : A),
    Irreducible π → ∀ (m : ℕ),
      ∃ δ : Derivation A (NodeRing (π^m)) (NodeRing (π^m)), IsDualising δ ∧
        δ (Wave17.M95.Node.coord (π^m) 0) = Wave17.M95.Node.coord (π^m) 0 ∧
        δ (Wave17.M95.Node.coord (π^m) 1) = -Wave17.M95.Node.coord (π^m) 1 ∧
        Module.length (NodeRing (π^m)) ((NodeRing (π^m)) ⧸ LinearMap.range δ.liftKaehlerDifferential) = m

#literal_type Wave17.M95.Node.nodeSum_single :
  ∀ {E : Type} [Field E] [NumberField E] {X : AlgebraicGeometry.Scheme.{0}}
    (f : X ⟶ AlgebraicGeometry.Spec (.of (NumberField.RingOfIntegers E)))
    (P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) (q : Node f P.asIdeal) (m : ℕ),
    q.1.2 = m → (∀ z : Node f P.asIdeal, z = q) →
      (∀ Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E), Q ≠ P → IsEmpty (Node f Q.asIdeal)) →
        nodeSum f = (m:ℝ) * Real.log (Ideal.absNorm P.asIdeal)

#literal_type Wave17.M95.four_lattice_exact :
  ∀ {R : Type u_1} {E : Type u_2} [CommRing R] [AddCommGroup E] [Module R E]
    (M L : Submodule R E) (h : M ≤ L),
      ∃ j : (L ⧸ M.comap L.subtype) →ₗ[R] E ⧸ M,
        Function.Injective j ∧ Function.Exact j (Submodule.factor h) ∧ Function.Surjective (Submodule.factor h)

-- the module's node ring is the archive's `NodeRing`, and the relation is `X₀X₁ - b`
example {A : Type} [CommRing A] (b : A) : Wave17.M95.Node.Ring b = NodeRing b := rfl
example {A : Type} [CommRing A] (b : A) :
    Wave17.M95.Node.relation b = MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b := rfl
-- jacobianWith has the test polynomial in the first row
example {A : Type} [CommRing A] (f : Fin 1 → MvPolynomial (Fin 2) A) (p : MvPolynomial (Fin 2) A) :
    jacobianWith f p = (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det := rfl
-- non-vacuity at ℤ₂: a literal dualising derivation on `uv = 2³` with cokernel length three
example : ∃ δ : Derivation ℤ_[2] (NodeRing ((2:ℤ_[2])^3)) (NodeRing ((2:ℤ_[2])^3)), IsDualising δ ∧
    Module.length (NodeRing ((2:ℤ_[2])^3)) ((NodeRing ((2:ℤ_[2])^3)) ⧸ LinearMap.range δ.liftKaehlerDifferential) = 3 := by
  obtain ⟨δ, h, _, _, len⟩ := Wave17.M95.Node.dualising_cokernel_length (2:ℤ_[2]) PadicInt.irreducible_p 3
  exact ⟨δ, h, len⟩
example : Module.length ℤ_[2] (Wave17.M95.Node.Coker ((2:ℤ_[2])^3)) = 3 :=
  (Wave17.M95.Node.split_length (2:ℤ_[2]) PadicInt.irreducible_p 3).2

/-! ## No stored proof of an archive statement or of its negation -/

#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : LangSilvermanConjecture.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : ¬ LangSilvermanConjecture.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : BogomolovMiyaokaYau.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : ¬ BogomolovMiyaokaYau.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : SharpMordellConjecture.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : ¬ SharpMordellConjecture.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : SzpiroConjectureSharp.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : ¬ SzpiroConjectureSharp.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : BombieriLangHeights.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : ¬ BombieriLangHeights.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : SzpiroConjecture.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : ¬ SzpiroConjecture.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : AbcInequalityRationals.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : ¬ AbcInequalityRationals.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : HeightConjecture.Statement
#no_stored_proof Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode : ¬ HeightConjecture.Statement
#no_stored_proof Wave17_M95_Consumer : LangSilvermanConjecture.Statement
#no_stored_proof Wave17_M95_Consumer : ¬ LangSilvermanConjecture.Statement
#no_stored_proof Wave17_M95_Consumer : BogomolovMiyaokaYau.Statement
#no_stored_proof Wave17_M95_Consumer : ¬ BogomolovMiyaokaYau.Statement

/-! ## Controls of the two tools -/

-- altered statements must be rejected: a wrong number, a dropped `SFinite` binder, a dropped
-- uniqueness hypothesis and a weakened bound
#literal_type_rejects Wave17.M95.E1.stabilization_is_least :
  IsLeast {a : ℕ | ∀ d, a ≤ d → 1 ≤ d → Wave17.M95.E1.defect d = 0} 5
#literal_type_rejects Wave17.M95.E1.power_scalar_exact :
  ∀ (n m k : ℕ), Wave17.M95.E1.dyadicTest (n+2) m k ↔ (8*(2+n)+(4-n))*m ≤ 15*k
#literal_type_rejects Wave17.M95.Arch.tensorization :
  ∀ (S : Wave17.M95.Arch.System.{u, v}) (q : ℝ), 0 < q → ∀ (n : ℕ),
    Wave17.M95.Arch.J (Wave17.M95.Arch.power S n) q = (Wave17.M95.Arch.J S q)^(n+1)
#literal_type_rejects Wave17.M95.Node.nodeSum_single :
  ∀ {E : Type} [Field E] [NumberField E] {X : AlgebraicGeometry.Scheme.{0}}
    (f : X ⟶ AlgebraicGeometry.Spec (.of (NumberField.RingOfIntegers E)))
    (P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) (q : Node f P.asIdeal) (m : ℕ),
    q.1.2 = m →
      (∀ Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E), Q ≠ P → IsEmpty (Node f Q.asIdeal)) →
        nodeSum f = (m:ℝ) * Real.log (Ideal.absNorm P.asIdeal)
#literal_type_rejects Wave17.M95.Arch.real_bounds :
  ∀ {S : Wave17.M95.Arch.System.{u, v}} (C : Wave17.M95.Arch.RealForm S) (q : ℝ), 0 < q →
    Wave17.M95.Arch.J S q ≤ Wave17.M95.Arch.realJ C q ∧
      Wave17.M95.Arch.realJ C q ≤ Wave17.M95.Arch.J S q

-- the scan finds statements that the module does store
#stored_proof_found Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode :
  IsLeast {a : ℕ | ∀ d, a ≤ d → 1 ≤ d → Wave17.M95.E1.defect d = 0} 6
#stored_proof_found Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode :
  ∃ μ : Measure ℝ, Wave17.M95.Arch.J (Wave17.M95.Arch.power (Wave17.M95.Arch.atomSystem μ) 1) 1 ≠
    (Wave17.M95.Arch.J (Wave17.M95.Arch.atomSystem μ) 1)^2

/-! ## Non-vacuity of `RealForm`: complex conjugation on the one-atom system -/

noncomputable def gateb32RealForm : Wave17.M95.Arch.RealForm (Wave17.M95.Arch.atomSystem (Measure.dirac 0)) where
  conjV := (starLinearEquiv ℂ (A := ℂ)).toLinearMap
  invol z := by simp
  base := id
  preserving := MeasurePreserving.id _
  eval_conj v := by simp [Wave17.M95.Arch.atomSystem]
  section_conj x v := by
    by_cases h : x = 0 <;> simp [Wave17.M95.Arch.atomSystem, h]

example (q : ℝ) (hq : 0 < q) :
    Wave17.M95.Arch.J (Wave17.M95.Arch.atomSystem (Measure.dirac 0)) q ≤ Wave17.M95.Arch.realJ gateb32RealForm q :=
  (Wave17.M95.Arch.real_bounds gateb32RealForm q hq).1
'''


if __name__ == "__main__":
    raise SystemExit(main())
