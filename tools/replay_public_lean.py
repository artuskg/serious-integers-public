#!/usr/bin/env python3
"""Build and replay selected public Lean implications. See LEAN.md."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = Path("statements_only/statements_only")
PROOFS = Path("attacks/lean_direct")
VERSION = "v4.34.1"
LEAN_REV = "5045d0056413266e57c625dcd7c365b10e377c52"
MATHLIB_REV = "d13f23b723b8a846827a245b89c10fc7d3f11612"
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4.git"

# The archive files include the original admitted proofs. Never edit or strip them.
ARCHIVE_SHA256 = {
    "AbcInequalityFields": "6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9",
    "AbcInequalityRationals": "3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af",
    "SzpiroConjectureSharp": "b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9",
    "SzpiroConjecture": "5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d",
    "UniformMordellCountSharp": "1db181196e4639ca695b149fec110603ae04a3df9f9116caba7b37e355166a19",
    "UniformMordellCount": "9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166",
}

# Explicit import closure in build order. Each source is one top-level Lean module.
SZPIRO = "DirectArrow_E09Joint_Complete"
MORDELL = "DirectArrow_Szpiro_UnifMordell"
MODULES = {
    "szpiro": (
        "AbcInequalityFields", "AbcInequalityRationals", "SzpiroConjectureSharp",
        "DirectArrow_W10_E09_OverField_Complete",
        "DirectArrow_W10_E09_BadPrime_LocalIndex_Partial",
        "DirectArrow_W10_E09_OverRationals_Conj12_Complete",
        SZPIRO,
    ),
    "mordell": (
        "SzpiroConjectureSharp", "SzpiroConjecture",
        "UniformMordellCountSharp", "UniformMordellCount", MORDELL,
    ),
}
# Module, theorem, premises followed by conclusion.
THEOREMS = (
    (SZPIRO, "abc_fields_and_rationals_implies_szpiroSharp",
     ("AbcInequalityFields", "AbcInequalityRationals", "SzpiroConjectureSharp")),
    (MORDELL, "szpiroSharp_implies_szpiro", ("SzpiroConjectureSharp", "SzpiroConjecture")),
    (MORDELL, "uniformMordellSharp_implies_uniformMordell",
     ("UniformMordellCountSharp", "UniformMordellCount")),
)
CONSUMER = "PublicReplay"


def sources(target):
    groups = MODULES.values() if target == "all" else [MODULES[target]]
    result = {}
    for module in dict.fromkeys(m for group in groups for m in group):
        path = (ARCHIVE if module in ARCHIVE_SHA256 else PROOFS) / (module + ".lean")
        data = (ROOT / path).read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        print(digest, path)
        if module in ARCHIVE_SHA256 and digest != ARCHIVE_SHA256[module]:
            raise ValueError(f"Archive SHA-256 mismatch for {path}. Check the revision and LF endings.")
        result[module] = data
    return result


def consumer(modules):
    """A standalone Lean file, also printed by --dry-run for manual inspection."""
    lines = ["import " + m for m in modules if m in (SZPIRO, MORDELL)]
    lines.extend(["", "set_option autoImplicit false", ""])
    rows = []
    for owner, name, path in THEOREMS:
        if owner not in modules:
            continue
        sig = " → ".join(m + ".Statement" for m in path)
        witness = "PublicReplay.check_" + name
        lines.extend([f"theorem {witness} : {sig} :=", f"  @{name}",
                      f"#print axioms {name}", ""])
        args = ", ".join("`" + m + ".Statement" for m in path[:-1])
        rows.append(f"(`{name}, `{witness}, `{owner}, [{args}], `{path[-1]}.Statement)")
    controls = ", ".join("`" + m + ".statement" for m in modules if m in ARCHIVE_SHA256)
    lines.extend(["open Lean Elab Command in", "run_cmd do",
                  "  let env ← getEnv",
                  "  let claims : Array (Name × Name × Name × List Name × Name) := #[",
                  "    " + ",\n    ".join(rows) + "]",
                  f"  let controls := #[{controls}]"])
    return "\n".join(lines) + """
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (decl, witness, owner, premises, conclusion) in claims do
    let some idx := env.getModuleIdx? owner | throwError "missing module {owner}"
    unless env.getModuleIdxFor? decl == some idx do
      throwError "wrong source for {decl}"
    let some (.thmInfo info) := env.find? decl | throwError "missing theorem {decl}"
    let mut ty := info.type
    for premise in premises do
      let .forallE _ (.const p []) body .default := ty | throwError "wrong binder in {decl}"
      unless p == premise do throwError "wrong premise in {decl}"
      ty := body
    unless ty == mkConst conclusion do throwError "wrong conclusion in {decl}"
    for n in #[decl, witness] do
      for ax in (← Lean.collectAxioms n) do
        unless allowed.contains ax do throwError "{n} depends on {ax}"
  for n in controls do
    unless env.getModuleIdxFor? n == env.getModuleIdx? n.getPrefix do
      throwError "wrong source for {n}"
    unless (← Lean.collectAxioms n).contains `sorryAx do
      throwError "failed to detect archive placeholder {n}"
  logInfo m!"Checked {claims.size} implications and {controls.size} archive controls"
"""


def check_resolution(run, work, base, names):
    """Check the compiler and the pinned LeanChecker's module lookup before replay."""
    imports = work / "ReplayImports.lean"
    imports.write_text("".join(f"import {name}\n" for name in names), encoding="utf-8")
    deps = run("lean", "--deps", str(imports), cwd=base, capture=True)
    # LeanChecker.lean initializes its own search path and calls findOLean.
    # Exercise that exact lookup under the same sysroot, cwd and environment.
    probe = work / "ReplayLookup.lean"
    probe.write_text("""import Lean.CoreM
open Lean
def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for m in modules do
    IO.println (← findOLean m.toName)
""", encoding="utf-8")
    lookup = run("lean", "--run", str(probe), *names, cwd=base, capture=True)
    expected = [work / (name + ".olean") for name in names]
    compiler = [Path(p) for p in deps.splitlines() if Path(p).stem in names]
    checker = [Path(p) for p in lookup.splitlines()]
    if (compiler != expected or checker != expected or
            any(not p.is_file() or p.resolve() != p for p in expected)):
        raise ValueError(f"Unexpected .olean resolution: expected {expected}, "
                         f"lean found {compiler}, leanchecker lookup found {checker}")
    for path in expected:
        print("Verified lean and leanchecker lookup:", path, flush=True)


def replay(inputs, check, mathlib):
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:" + VERSION)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)

    def run(*args, cwd=None, capture=False):
        print("+", *args, flush=True)
        result = subprocess.run(args, cwd=cwd, env=env, check=True,
                                stdout=subprocess.PIPE if capture else None, text=True)
        if capture:
            return result.stdout.strip()

    if run("lean", "--githash", capture=True) != LEAN_REV:
        raise ValueError(f"Expected Lean {VERSION} at {LEAN_REV}. Check elan and PATH.")
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
    base = (mathlib or cache / "serious-integers" / ("mathlib-" + MATHLIB_REV[:8])).resolve()
    if not mathlib and not base.exists():
        base.parent.mkdir(parents=True, exist_ok=True)
        run("git", "clone", "--depth", "1", "--branch", VERSION, MATHLIB_URL, str(base))
    if run("git", "rev-parse", "HEAD", cwd=base, capture=True) != MATHLIB_REV:
        raise ValueError(f"Expected Mathlib at {MATHLIB_REV} in {base}")
    if run("git", "status", "--porcelain", "--untracked-files=no", cwd=base, capture=True):
        raise ValueError(f"Mathlib has tracked changes in {base}. Use a clean checkout.")
    if not (base / ".lake/build/lib/lean/Mathlib.olean").is_file():
        run("lake", "exe", "cache", "get", cwd=base)
    if run("lake", "env", "lean", "--githash", cwd=base, capture=True) != LEAN_REV:
        raise ValueError("Lake selected a different Lean compiler.")
    # Lake prepends build directories to an inherited LEAN_PATH. Run Lake once
    # to discover the paths, then invoke both tools directly from the same pin.
    lake_path = run("lake", "env", "printenv", "LEAN_PATH", cwd=base, capture=True)
    prefix = run("lake", "env", "lean", "--print-prefix", cwd=base, capture=True)
    bindir = Path(prefix) / "bin"
    if not lake_path or not all((bindir / tool).is_file() for tool in ("lean", "leanchecker")):
        raise ValueError("Missing Lake search path or pinned Lean tools.")
    env["PATH"] = str(bindir) + os.pathsep + env["PATH"]

    with tempfile.TemporaryDirectory(prefix="public-lean-") as tmp:
        work = Path(tmp).resolve()
        if os.pathsep in str(work):
            raise ValueError("The temporary directory contains a search path separator.")
        env["LEAN_PATH"] = str(work) + os.pathsep + lake_path
        pending = []
        for name, contents in {**inputs, CONSUMER: check.encode("utf-8")}.items():
            source = work / (name + ".lean")
            source.write_bytes(contents)
            run("lean", f"--root={work}", "-o", str(source.with_suffix(".olean")),
                str(source), cwd=base)
            pending.append(name)
            if name not in ARCHIVE_SHA256:
                check_resolution(run, work, base, pending)
                pending.clear()
                run("leanchecker", "-v", name, cwd=base)
    print("PASS — compilation, kernel replay, signature and axiom checks completed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", choices=["all", *MODULES], default="all")
    parser.add_argument("--dry-run", action="store_true",
                        help="check local archive hashes and print the consumer without running Lean")
    parser.add_argument("--mathlib", type=Path, help="reuse a clean pinned Mathlib checkout")
    args = parser.parse_args()
    print(f"Lean {VERSION} {LEAN_REV}\nMathlib {MATHLIB_REV}")
    inputs = sources(args.target)
    check = consumer(inputs)
    if args.dry_run:
        print("\nDRY RUN — no compilation or kernel replay. Generated consumer follows.\n")
        print(check)
    else:
        replay(inputs, check, args.mathlib)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"STOP — {error}")
