#!/usr/bin/env python3
"""Inspect source closure. Supply --run, a clean Mathlib checkout and a fresh output path to compile."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parent
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
META = json.loads((BASE / "modules.json").read_text(encoding="utf-8"))


def require(ok, why):
    if not ok:
        raise ValueError(why)


def check_bytes(path, digest):
    require(path.is_file() and not path.is_symlink(), f"Expected a regular file at {path}")
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, f"Hash mismatch at {path}")
    return data


def load(group, root):
    item = META[group]
    modules = {}
    missing = {}
    available = {"Mathlib"}
    for name, checksum in item["external"].items():
        leaf = name.split(".")[-1]
        if leaf in {"ClassGroupsAndFields", "PolynomialValues", "SkolemPositivity"}:
            p = root / "statements_only" / "statements_only" / (leaf + ".lean")
            modules[name] = check_bytes(p, checksum)
        else:
            missing[name] = checksum
        available.add(name)
    for name, digest in item["modules"].items():
        source = BASE / group / (name + ".lean")
        modules[name] = check_bytes(source, digest)
        original = item.get("terminal_lf_restore", {}).get(name)
        if original:
            require(item["mode"] == "source-only", "Replay source modified")
            require(hashlib.sha256(modules[name] + b"\n").hexdigest() == original,
                    "Final line normalization failed for " + name)
        deps = re.findall(r"^(?:public )?import ([\w.]+)\s*$", modules[name].decode(), re.M)
        require(deps and set(deps) <= available, f"Unresolved imports of {name}: {deps}")
        available.add(name)
    if item["mode"] == "replay":
        require(not missing and item["inspect"], f"Incomplete target {group}")
    print(group, item["mode"], "local sources", len(item["modules"]), flush=True)
    for name, checksum in missing.items():
        print("External dependency absent", name, checksum)
    for owner, decls in item["inspect"].items():
        require(owner in modules, owner)
        for name in decls:
            short = name.split(".")[-1]
            require(re.search(r"\btheorem\s+"+re.escape(short)+r"\b", modules[owner].decode()), name)
        print("Inspect", owner, *decls)
    return modules


def audit_source(group):
    targets = META[group]["inspect"]
    lines = ["import " + m for m in targets]
    lines += ["", "set_option autoImplicit false"]
    if group == "wires":
        lines += ["example (K : Type) [Field K] [CharZero K] : Frozen.rate K = 1 := rate_one_charZero K",
                  "example : Frozen.rate ℚ = 1 := rate_rat"]
    else:
        lines += ["example : Row09MasterReduction.SquarefreeHigh ↔ ClassGroupsAndFields.Statement :=",
                  "  Row09MasterReduction.radicalMaster"]
    pairs = []
    for owner, decls in targets.items():
        for name in decls:
            lines += ["#check @" + name, "#print axioms " + name]
            pairs.append("(`" + name + ", `" + owner + ")")
    lines += ["open Lean Elab Command in", "run_cmd do",
              "  let env ← getEnv",
              "  let allowed := #[`propext, `Classical.choice, `Quot.sound]",
              "  let targets : Array (Name × Name) := #[" + ", ".join(pairs) + "]",
              "  for (decl, owner) in targets do",
              '    let some idx := env.getModuleIdx? owner | throwError "missing module {owner}"',
              '    unless env.getModuleIdxFor? decl == some idx do throwError "wrong module for {decl}"',
              '    let some (.thmInfo _) := env.find? decl | throwError "missing theorem {decl}"',
              "    for ax in (← Lean.collectAxioms decl) do",
              '      unless allowed.contains ax do throwError "{decl} depends on {ax}"']
    if group == "fields":
        lines += ["  unless (← Lean.collectAxioms `ClassGroupsAndFields.statement).contains `sorryAx do",
                  '    throwError "missing archive negative control"']
    return "\n".join(lines) + "\n"


def execute(group, modules, base, work):
    require(META[group]["mode"] == "replay", "Source-only component")
    require(not work.exists() and os.pathsep not in str(work), "A fresh output directory is required")
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.34.1", GIT_OPTIONAL_LOCKS="0")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)

    def run(*args, capture=False):
        print("+", *args, flush=True)
        result = subprocess.run(args, cwd=base, env=env, check=True, text=True,
                                stdout=subprocess.PIPE if capture else None)
        if capture:
            return result.stdout.strip()

    require(run("git", "rev-parse", "HEAD", capture=True) == MATHLIB, "Mathlib pin mismatch")
    require(not run("git", "status", "--porcelain", "--untracked-files=no", capture=True), "Mathlib edits")
    require((base / ".lake/build/lib/lean/Mathlib.olean").is_file(), "Prepare Mathlib before replay")
    prefix = Path(run("lake", "env", "lean", "--print-prefix", capture=True))
    lean, checker = (str(prefix / "bin" / s) for s in ("lean", "leanchecker"))
    require(run(lean, "--githash", capture=True) == LEAN, "Lean pin mismatch")
    search = run("lake", "env", "printenv", "LEAN_PATH", capture=True)
    require(search, "Missing Lake path")
    work.mkdir(parents=True)
    env["LEAN_PATH"] = str(work) + os.pathsep + search
    names = []
    for name, data in modules.items():
        p = work.joinpath(*name.split(".")).with_suffix(".lean")
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
        run(lean, "--root=" + str(work), "-o", str(p.with_suffix(".olean")), str(p))
        names.append(name)
    probe = work / "Resolve.lean"
    probe.write_text("""import Lean.CoreM
open Lean
def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for m in mods do
    IO.println (← findOLean m.toName)
""", encoding="utf-8")
    imports = work / "Imports.lean"
    imports.write_text("".join("import " + name + "\n" for name in names), encoding="utf-8")
    deps = run(lean, "--deps", str(imports), capture=True).splitlines()
    lookup = run(lean, "--run", str(probe), *names, capture=True).splitlines()
    for name, found in zip(names, lookup):
        target = work.joinpath(*name.split(".")).with_suffix(".olean")
        require(target.is_file() and target.resolve() == target and found == str(target)
                and str(target) in deps, "Unexpected resolution for " + name)
    require(len(lookup) == len(names), "Incomplete lookup")
    audit = work / "InspectEndpoints.lean"
    audit.write_text(audit_source(group), encoding="utf-8")
    run(lean, "--root=" + str(work), "-o", str(audit.with_suffix(".olean")), str(audit))
    for name in [*META[group]["modules"], "InspectEndpoints"]:
        run(checker, "-v", "--fresh", name)
    print("PASS kernel replay and named axiom checks", group)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dry-run", action="store_true")
    mode.add_argument("--run", choices=["wires", "fields"])
    ap.add_argument("--repository", type=Path, default=BASE.parents[2])
    ap.add_argument("--mathlib", type=Path)
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    if args.dry_run:
        for g in META:
            load(g, args.repository)
            if META[g]["mode"] == "replay":
                print(audit_source(g))
        print("PASS source inventory. No Lean or Lake execution.")
    else:
        require(args.mathlib and args.out, "--run requires --mathlib and --out")
        execute(args.run, load(args.run, args.repository), args.mathlib.resolve(), args.out.resolve())


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as e:
        print("FAIL", e, file=sys.stderr)
        sys.exit(1)
