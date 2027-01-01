#!/usr/bin/env python3
"""Transitive import closure of Frozen.lean inside the two pinned upstream trees.

Reads only text (the `import` header lines) of upstream .lean files.  Nothing
upstream is executed.  Output: one module per line, with the repo tag and the
path, plus a short summary.  No reliance on `assert` (must behave the same
under `python3 -O`).
"""
import os
import re
import sys

EXT = [path withheld]
ROOTS = {
    "gln": os.path.join(EXT, "constantterm-gln"),
    "oai": os.path.join(EXT, "openai-math", "lean"),
}
FROZEN = [path withheld]

IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.«»']+)\s*$")


def header_imports(path):
    """Return the modules imported by the file header (stops at first non-header line)."""
    out = []
    in_block_comment = 0
    with open(path, "r", encoding="utf-8", errors="replace") as fh:
        for raw in fh:
            line = raw.rstrip("\n")
            s = line.strip()
            if in_block_comment:
                in_block_comment += s.count("/-") - s.count("-/")
                if in_block_comment < 0:
                    in_block_comment = 0
                continue
            if s == "" or s.startswith("--"):
                continue
            if s.startswith("/-"):
                in_block_comment = s.count("/-") - s.count("-/")
                if in_block_comment < 0:
                    in_block_comment = 0
                continue
            if s == "module" or s.startswith("prelude"):
                continue
            m = IMPORT_RE.match(line)
            if m:
                out.append(m.group(1))
                continue
            break
    return out


def locate(mod):
    rel = mod.replace(".", os.sep) + ".lean"
    for tag, root in ROOTS.items():
        p = os.path.join(root, rel)
        if os.path.isfile(p):
            return tag, p
    return None, None


def main():
    start = header_imports(FROZEN)
    seen = {}
    external = set()
    stack = list(start)
    edges = {}
    while stack:
        mod = stack.pop()
        if mod in seen or mod in external:
            continue
        tag, path = locate(mod)
        if tag is None:
            external.add(mod)
            continue
        seen[mod] = (tag, path)
        imps = header_imports(path)
        edges[mod] = imps
        for i in imps:
            if i not in seen and i not in external:
                stack.append(i)
    for mod in sorted(seen):
        tag, path = seen[mod]
        print("%s\t%s\t%s" % (tag, mod, path))
    print("# direct imports of Frozen.lean: %d" % len(start), file=sys.stderr)
    print("# upstream modules in closure: %d (gln=%d, oai=%d)" % (
        len(seen),
        sum(1 for v in seen.values() if v[0] == "gln"),
        sum(1 for v in seen.values() if v[0] == "oai"),
    ), file=sys.stderr)
    # external roots (top-level library names) only, to keep the summary short
    tops = sorted({m.split(".")[0] for m in external})
    print("# external (non-upstream) import roots: %s" % ", ".join(tops), file=sys.stderr)
    ext_non_mathlib = sorted(m for m in external if m.split(".")[0] not in (
        "Mathlib", "Lean", "Std", "Batteries", "Aesop", "Qq", "ProofWidgets", "Init", "Plausible", "LeanSearchClient", "ImportGraph", "Archive", "Counterexamples"))
    print("# external modules outside the usual Mathlib stack: %d" % len(ext_non_mathlib), file=sys.stderr)
    for m in ext_non_mathlib[:50]:
        print("#   %s" % m, file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
