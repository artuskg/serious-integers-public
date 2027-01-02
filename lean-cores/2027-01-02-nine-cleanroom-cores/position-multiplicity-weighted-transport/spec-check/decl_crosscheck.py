#!/usr/bin/env python3
"""Cross-check the declarations of each Frozen.lean against its TYPES.txt (read-only).

Usage: SI_BLIND_WORKER=1 python3 -I decl_crosscheck.py <packet_dir>

  1. every structure/def/abbrev/theorem declared in the Lean source has a #check line and a
     #print block in TYPES.txt, and TYPES.txt mentions no declaration the source lacks;
  2. the kind printed by #print agrees with the kind in the source;
  3. the printed proof terms of the adapters are scanned for how the hypothesis `h : Statement`
     is used (which conjuncts of Statement actually reach Consumer), and all printed terms are
     scanned for sorryAx / Lean.ofReduceBool / Classical.choice-style escape hatches by name.
"""
import os
import re
import sys


def source_decls(src):
    ns = []
    out = {}
    examples = 0
    for ln in src.split("\n"):
        m = re.match(r"namespace (\w+)", ln)
        if m:
            ns.append(m.group(1))
            continue
        m = re.match(r"end (\w+)", ln)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
            continue
        m = re.match(r"(structure|def|abbrev|theorem)\s+([A-Za-z_][\w']*)", ln)
        if m:
            out[".".join(ns + [m.group(2)])] = m.group(1)
        if re.match(r"example\b", ln):
            examples += 1
    return out, examples


def types_decls(txt):
    checks = set()
    prints = {}
    for ln in txt.split("\n"):
        m = re.match(r"@?((?:Frozen|Fibre)\.[A-Za-z_][\w']*) :", ln)
        if m:
            checks.add(m.group(1))
        m = re.match(r"(?:@\[reducible\] )?(structure|def|theorem) ((?:Frozen|Fibre)\.[A-Za-z_][\w']*)\b", ln)
        if m:
            kind = m.group(1)
            if ln.startswith("@[reducible] def"):
                kind = "abbrev"
            prints[m.group(2)] = kind
    return checks, prints


def block(txt, header):
    """text of the #print block starting at the line beginning with `header`"""
    lines = txt.split("\n")
    for i, ln in enumerate(lines):
        if ln.startswith(header):
            j = i + 1
            while j < len(lines) and (lines[j].startswith(" ") or lines[j].startswith("fun ")):
                j += 1
            return "\n".join(lines[i:j])
    return ""


def main():
    if os.environ.get("SI_BLIND_WORKER") != "1":
        print("refusing to run: SI_BLIND_WORKER=1 not set")
        return 2
    root = sys.argv[1]
    ok = True
    for c in ("c1", "c2"):
        src = open(os.path.join(root, c, "Frozen.lean"), encoding="utf-8").read()
        txt = open(os.path.join(root, c, "TYPES.txt"), encoding="utf-8").read()
        decls, examples = source_decls(src)
        checks, prints = types_decls(txt)
        print(f"== {c}: {len(decls)} named declarations in source, {examples} `example`s; "
              f"{len(checks)} #check lines, {len(prints)} #print blocks in TYPES.txt ==")
        miss_check = sorted(set(decls) - checks)
        miss_print = sorted(set(decls) - set(prints))
        extra = sorted((checks | set(prints)) - set(decls))
        print("   declared but no #check:", miss_check)
        print("   declared but no #print:", miss_print)
        print("   in TYPES.txt but not declared in source:", extra)
        kinds = sorted((n, decls[n], prints[n]) for n in decls if n in prints and decls[n] != prints[n])
        print("   kind mismatches (name, source, printed):", kinds)
        ok &= not (miss_check or miss_print or extra or kinds)
        for word in ("sorryAx", "sorry", "ofReduceBool", "native_decide", "Classical.choice", "propext", "Quot.sound", "axiom"):
            print(f"   occurrences of {word!r} in TYPES.txt: {txt.count(word)}")
        for name in sorted(n for n in decls if n.endswith(".adapter")):
            b = block(txt, f"theorem {name} ")
            flat = re.sub(r"\s+", " ", b)
            print(f"   -- uses of the Statement hypothesis `h` inside the printed term of {name}:")
            # print every line of the block that applies h (skipping the binder line `fun h n r t ...`)
            for ln in b.split("\n")[2:]:
                if re.search(r"\(h n r t B S|h\.left|h\.right", ln):
                    print("        ", ln.strip())
            print(f"      raw count of `h.left`: {flat.count('h.left')}, `h.right`: {flat.count('h.right')}, "
                  f"`h n r t B S`: {flat.count('h n r t B S')}")
    print("== overall:", "OK" if ok else "PROBLEM", "==")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
