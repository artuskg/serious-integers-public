#!/usr/bin/env python3
"""Character inventory of text files given as path arguments.

For each file: strict UTF-8 decode, every code point outside printable
ASCII with its Unicode name, category and count, a flag for invisible or
direction-changing characters, and the line numbers of the two glyphs
that are easy to confuse in Lean (GREEK CAPITAL LETTER SIGMA for sigma
types, N-ARY SUMMATION for finite sums).  Also lists lines that contain
an ASCII minus or slash outside block-comment delimiters and subtype
braces, as a search for truncated subtraction and division.

Only the last two path components are printed.
"""
import os
import sys
import unicodedata


def short(path):
    parts = os.path.normpath(path).split(os.sep)
    return "/".join(parts[-2:])


def main(paths):
    bad = 0
    for path in paths:
        with open(path, "rb") as handle:
            data = handle.read()
        text = data.decode("utf-8")
        print("== %s (%d bytes, %d lines)" % (short(path), len(data), text.count("\n")))
        counts = {}
        for ch in text:
            code = ord(ch)
            if ch == "\n" or 0x20 <= code <= 0x7E:
                continue
            counts[ch] = counts.get(ch, 0) + 1
        for ch in sorted(counts):
            cat = unicodedata.category(ch)
            name = unicodedata.name(ch, "<unnamed>")
            flag = ""
            if cat in ("Cc", "Cf", "Co", "Cs", "Cn", "Mn", "Me", "Zl", "Zp") or cat == "Zs":
                flag = "  <-- invisible/format/space character"
                bad += 1
            print("   U+%04X %-2s x%-4d %s%s" % (ord(ch), cat, counts[ch], name, flag))
        lines = text.split("\n")
        sigma = [str(i + 1) for i, line in enumerate(lines) if "\u03a3" in line]
        nsum = [str(i + 1) for i, line in enumerate(lines) if "\u2211" in line]
        print("   lines with GREEK CAPITAL LETTER SIGMA: %s" % (" ".join(sigma) or "-"))
        print("   lines with N-ARY SUMMATION:            %s" % (" ".join(nsum) or "-"))
        if path.endswith(".lean"):
            hits = []
            for i, line in enumerate(lines):
                probe = line.replace("/-", "").replace("-/", "").replace("//", "")
                if "-" in probe or "/" in probe or "%" in probe:
                    hits.append(i + 1)
            print("   lines with '-', '/' or '%%' outside comment delimiters and subtype braces: %s"
                  % (" ".join(str(h) for h in hits) or "none"))
            words = ["sorry", "admit", "axiom", "native_decide", "unsafe", "opaque", "instance",
                     "open ", "notation", "macro", "syntax", "set_option", "attribute", "local ",
                     "Classical", "noncomputable", "implemented_by", "extern"]
            found = [w.strip() for w in words if w in text]
            print("   escape-hatch keywords present: %s" % (", ".join(found) or "none"))
        trailing = [str(i + 1) for i, line in enumerate(lines) if line != line.rstrip()]
        print("   lines with trailing whitespace: %s" % (" ".join(trailing) or "none"))
    print("invisible/format characters flagged: %d" % bad)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
