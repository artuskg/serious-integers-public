#!/usr/bin/env python3
"""Cross-check of the declaration lists of Frozen.lean and TYPES.txt.

Arguments: path of Frozen.lean, path of TYPES.txt.

Checks that every declaration of the Lean file has a "#check" line and a
"#print" block in TYPES.txt, that TYPES.txt heads no other Frozen name,
that no "#check" type carries an instance-implicit binder, and lists the
Frozen constants each "#print" block of a statement-level definition
mentions (so that a name resolving to something unexpected would show).
"""
import re
import sys


def main(lean_path, types_path):
    with open(lean_path, "rb") as handle:
        lean = handle.read().decode("utf-8")
    with open(types_path, "rb") as handle:
        types = handle.read().decode("utf-8")
    decl = re.compile(r"^(?:abbrev|def|theorem|structure)\s+([A-Za-z_][A-Za-z_0-9]*)", re.M)
    names = decl.findall(lean)
    print("declarations in Frozen.lean: %d" % len(names))
    lines = types.split("\n")
    heads = []
    for idx, line in enumerate(lines):
        m = re.match(r"^@?Frozen\.([A-Za-z_][A-Za-z_0-9]*) : (.*)$", line)
        if m:
            heads.append((m.group(1), idx, m.group(2)))
    head_names = [h[0] for h in heads]
    problems = 0
    for name in names:
        checks = [h for h in heads if h[0] == name]
        printed = [l for l in lines if re.match(
            r"^(?:@\[reducible\] )?(?:def|theorem|structure) Frozen\.%s\b" % re.escape(name), l)]
        status = "ok" if (len(checks) == 1 and len(printed) == 1) else "PROBLEM"
        if status != "ok":
            problems += 1
        print("  %-15s #check lines: %d  #print heads: %d  %s" % (
            name, len(checks), len(printed), status))
    extra = sorted(set(head_names) - set(names))
    print("names headed in TYPES.txt but not declared in Frozen.lean: %s" % (", ".join(extra) or "none"))
    problems += len(extra)
    order_ok = head_names == names
    print("same order in both files: %s" % ("yes" if order_ok else "NO"))
    if not order_ok:
        problems += 1
    inst = [name for (name, idx, typ) in heads if "[" in typ and "inst" in typ]
    bracket = [name for (name, idx, typ) in heads if re.search(r"\[[A-Z]", typ)]
    print("#check types with an instance-implicit binder: %s" % (", ".join(sorted(set(inst + bracket))) or "none"))
    problems += len(set(inst + bracket))
    bounds = [idx for (_, idx, _) in heads] + [len(lines)]
    for pos, (name, idx, typ) in enumerate(heads):
        if name in ("adapter", "satisfier", "boundary", "excluded"):
            continue
        block = "\n".join(lines[idx:bounds[pos + 1]])
        used = sorted(set(re.findall(r"Frozen\.([A-Za-z_][A-Za-z_0-9.]*)", block)) - {name})
        other = sorted(set(re.findall(r"\b((?:Function|Finset|List|Nat|Fin|Equiv|Subtype|Sigma)\.[A-Za-z_0-9.]+)", block)))
        print("  %-15s uses Frozen: %-40s other qualified: %s" % (
            name, " ".join(used) or "-", " ".join(other) or "-"))
    for word in ("sorry", "sorryAx", "ofReduceBool", "native_decide", "Classical.choice",
                 "propext", "Quot.sound", "unsafe", "implemented_by"):
        hits = types.count(word)
        print("occurrences of %-16s in TYPES.txt: %d" % (word, hits))
    print("problems: %d" % problems)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
