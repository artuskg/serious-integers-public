#!/usr/bin/env python3
"""Byte-level audit of the staged packet (read-only).

Usage: SI_BLIND_WORKER=1 python3 -I byte_audit.py <packet_dir>

Checks, for every file in the packet:
  * SHA-256 against the packet's SHA256SUMS and against the digests quoted in CLAIMS.md
  * inventory of non-ASCII code points (to rule out homoglyph / zero-width / bidi tricks)
  * control characters, CR, tabs, trailing whitespace
and, for the two Lean files:
  * that c2's `namespace Fibre ... end Fibre` block is c1's `namespace Frozen ... end Frozen`
    block with only the namespace name changed
  * the list of import lines
  * every identifier token that is not pure ASCII
"""
import hashlib
import os
import re
import sys
import unicodedata


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    return h.hexdigest()


def main():
    if os.environ.get("SI_BLIND_WORKER") != "1":
        print("refusing to run: SI_BLIND_WORKER=1 not set")
        return 2
    root = sys.argv[1]
    ok = True

    # 1. digests ------------------------------------------------------------
    print("== digests ==")
    sums = {}
    with open(os.path.join(root, "SHA256SUMS"), encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line:
                continue
            digest, name = line.split("  ", 1)
            sums[name] = digest
    print("SHA256SUMS digest:", sha(os.path.join(root, "SHA256SUMS")))
    for name, digest in sums.items():
        got = sha(os.path.join(root, name))
        flag = "OK" if got == digest else "MISMATCH"
        ok &= got == digest
        print(f"  {flag}  {name}  {got}")
    claims = open(os.path.join(root, "CLAIMS.md"), encoding="utf-8").read()
    quoted = re.findall(r"`(c\d/Frozen\.lean)` \(SHA-256 `([0-9a-f]{64})`\)", claims)
    for name, digest in quoted:
        flag = "OK" if sums.get(name) == digest else "MISMATCH"
        ok &= sums.get(name) == digest
        print(f"  CLAIMS.md quotes {name}: {flag}")
    listed = set(sums) | {"SHA256SUMS"}
    present = set()
    for d, _, files in os.walk(root):
        for fn in files:
            present.add(os.path.relpath(os.path.join(d, fn), root))
    print("  files present but not listed:", sorted(present - listed))
    print("  files listed but not present:", sorted(listed - present))

    # 2. character inventory ---------------------------------------------------
    print("== character inventory ==")
    suspicious_cats = {"Cf", "Cc", "Co", "Cn", "Zl", "Zp"}
    for name in sorted(sums):
        raw = open(os.path.join(root, name), "rb").read()
        text = raw.decode("utf-8")  # raises if not valid UTF-8
        nonascii = {}
        bad = []
        for i, ch in enumerate(text):
            if ord(ch) > 127:
                nonascii[ch] = nonascii.get(ch, 0) + 1
            cat = unicodedata.category(ch)
            if cat in suspicious_cats and ch != "\n":
                bad.append((i, hex(ord(ch)), cat))
            if ch in "\u00a0\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u202f\u205f\u3000":
                bad.append((i, hex(ord(ch)), "exotic-space"))
        trailing = sum(1 for ln in text.split("\n") if ln != ln.rstrip())
        print(f"-- {name}: {len(raw)} bytes, {text.count(chr(10))} newlines, "
              f"CR={raw.count(b'\r')}, TAB={raw.count(b'\t')}, lines with trailing ws={trailing}, "
              f"ends with newline={text.endswith(chr(10))}")
        for ch in sorted(nonascii):
            print(f"     U+{ord(ch):04X} x{nonascii[ch]:<3} {unicodedata.name(ch, '?')}")
        if bad:
            ok = False
            print("     SUSPICIOUS:", bad)
        else:
            print("     no control / format / exotic-space characters")

    # 3. Lean-specific ---------------------------------------------------------
    print("== Lean files ==")
    c1 = open(os.path.join(root, "c1/Frozen.lean"), encoding="utf-8").read()
    c2 = open(os.path.join(root, "c2/Frozen.lean"), encoding="utf-8").read()
    for label, src in (("c1", c1), ("c2", c2)):
        print(f"-- {label} imports:")
        for ln in src.split("\n"):
            if ln.startswith("import "):
                print("     ", ln)
        # identifiers containing non-ASCII letters (homoglyph check)
        toks = set(re.findall(r"[^\W\d]\w*", src, flags=re.UNICODE))
        odd = sorted(t for t in toks if any(ord(c) > 127 for c in t))
        print(f"   {label} identifier-like tokens with non-ASCII characters: {odd}")
        print(f"   {label} occurrences of 'sorry': {len(re.findall(r'sorry', src))}, "
              f"'axiom': {len(re.findall(r'axiom', src))}, 'unsafe': {len(re.findall(r'unsafe', src))}, "
              f"'opaque': {len(re.findall(r'opaque', src))}, 'macro': {len(re.findall(r'macro', src))}, "
              f"'notation': {len(re.findall(r'notation', src))}, 'instance': {len(re.findall(r'instance', src))}, "
              f"'attribute': {len(re.findall(r'attribute', src))}, 'set_option': {len(re.findall(r'set_option', src))}, "
              f"'local ': {len(re.findall(r'local ', src))}, 'open ': {len(re.findall(r'open ', src))}")

    # c1 body vs c2 Fibre body
    def block(src, ns):
        m = re.search(rf"^namespace {ns}\n(.*?)^end {ns}\n", src, flags=re.S | re.M)
        return m.group(1)

    b1 = block(c1, "Frozen")
    b2 = block(c2, "Fibre")
    same = b1 == b2
    ok &= same
    print("-- c2 `namespace Fibre` block is byte-identical to c1 `namespace Frozen` block:", same)
    h1 = c1[: c1.index("namespace Frozen")]
    h2 = c2[: c2.index("namespace Fibre")]
    print("-- import headers identical:", h1 == h2)
    print("-- c1 text after `end Frozen`:", repr(c1[c1.index("end Frozen") + len("end Frozen"):]))
    tail2 = c2[c2.index("end Fibre") + len("end Fibre"):]
    print("-- c2 after `end Fibre` starts with:", repr(tail2[:40]))
    print("-- c2 text after final `end Frozen`:", repr(c2[c2.rindex("end Frozen") + len("end Frozen"):]))

    print("== overall:", "OK" if ok else "PROBLEM", "==")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
