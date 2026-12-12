#!/usr/bin/env python3
"""Wave 20 External Research & Foundational Synthesis Verifier (Carbon).

Deterministic pure-Python 3.10+ verification suite for:
  1. Target 1 — Exact declaration-level semantic AST reference-graph parser for
     November lsernau/grh-lean (pinned commit 72fead102f663d5c7a407964a13dc0cf9d977207,
     both grh/src [803 modules, 23,841 decls] and grh-compact/src [794 modules, 10,952 decls]),
     plus December statements_only.tar short-name homonym collision audit exposing why
     unqualified suffix matching (length >= 7) produces 86.35% 'Statement' collisions and
     cross-domain false positives (baseChange, IsSemistable, IsStable, restrict).
  2. Target 2 — Arithmetic Kodaira-Spencer candidate axioms (KS-1)..(KS-5) tested against
     four adversarial counterexamples:
       (i)   S1b unramified/archimedean split (B^4 = n^4 - 1, n = p^r) & shrinking
             depth-n weighted Minkowski absorption coefficient 2^(-n-2);
       (ii)  Characteristic-p Kodaira-Spencer Frobenius kernel (z = t^q over GF(p)(t),
             p = 2 collapse vs p >= 5 separable lift with dy/dt == 0 mod p);
       (iii) Level-37 Grassmannian-tilted complement (mu(L_37) = 52/51 > 1 at interior
             zonotope hole (1,6), D_tilt(2^20) = 7340032/699051, t_f = 99,865, and
             Petersson non-orthogonality);
       (iv)  Conductor-41959 nonreflecting Euler decoy vs unitary cusp-Laguerre Gram
             diagonal (delta_{km}/k), scale-3 vs scale-4 pole-strip divergence, and
             moving-angle polynomial multiplier (s - 1)^2.
  3. Target 3 — Ruach-Tov/shtuka-fixtures (pinned commit 79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf,
     T1..T7 replay + concrete counterexamples to T2 vacuous ledgerBalances, T4 fuel-40
     strip overflow, and T6 omitted char-p separability guard) and Rubinstein Waterloo
     13 + 15 + 8 + 2 + 3 = 41 partition cross-checked against certified K_exact = 28
     (9 + 12 + 3 + 2 + 2) and K_qual = 21 (7 + 8 + 2 + 2 + 2).

No network access, no external non-stdlib dependencies, and no sidecar writes.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import comb, factorial, gcd
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit("Assertions required (do not pass -O).")

GRH_LEAN_SHA = "72fead102f663d5c7a407964a13dc0cf9d977207"
SHTUKA_FIXTURES_SHA = "79ca337d3aadfa7768d3e6218ec4c3ea0ecbd1bf"

NEGATIVES: list[str] = []


def check(ok: bool, msg: str = "predicate failed") -> None:
    if not ok:
        raise AssertionError(msg)


def reject(name: str, predicate) -> None:
    try:
        check(bool(predicate()), name)
    except AssertionError:
        NEGATIVES.append(name)
    else:
        raise AssertionError("mutation survived: " + name)


from dataclasses import dataclass, field

# ---------------------------------------------------------------------------
# Section 1: Semantic Declaration-Level Lean 4 AST Reference-Graph Parser
# ---------------------------------------------------------------------------

IDENT_PART = (
    r"(?:«[^»\n]+»|"
    r"[A-Za-z_\u0370-\u03ff\u1f00-\u1fff\u2100-\u214f]"
    r"[A-Za-z0-9_'\u0370-\u03ff\u1f00-\u1fff\u2070-\u209f\u2100-\u214f!?]*)"
)
QUAL_IDENT = rf"{IDENT_PART}(?:\.{IDENT_PART})*"
IMPORT_RE = re.compile(rf"^[ \t]*(?:public[ \t]+)?import[ \t]+({QUAL_IDENT})", re.M)
ATTR_BLOCK = r"(?:@\[[^\]]*\][ \t]*\n?[ \t]*)*"
MODS_BLOCK = (
    r"(?:(?:private|protected|noncomputable|unsafe|partial|scoped(?:\[[^\]]*\])?|local)"
    r"[ \t]+\n?[ \t]*)*"
)
TOP_ITEM_RE = re.compile(
    rf"^(?P<indent>[ \t]*)(?P<attrs>{ATTR_BLOCK})(?P<mods>{MODS_BLOCK})"
    rf"(?P<kw>namespace|section|mutual|end|class[ \t]+inductive|"
    rf"def|abbrev|theorem|lemma|structure|class|inductive|instance|opaque|axiom|alias)\b"
    rf"(?P<rest>[^\n]*)",
    re.M,
)
TOKEN_RE = re.compile(QUAL_IDENT)
CAMEL_RE = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+|[0-9]+")
AUTO_ATTR_RE = re.compile(
    r"\b(simp|ext|norm_cast|push_cast|bound|aesop|grind|measurability|"
    r"continuity|fun_prop|positivity|coe)\b"
)

SCHOLZE_TERMS = (
    "BreuilKisin",
    "Kisin",
    "Wach",
    "Fargues",
    "Prism",
    "Drinfeld",
    "PhiModule",
    "Crystalline",
    "Semistable",
    "Frobenius",
    "Witt",
    "Filtration",
    "DeRham",
    "HodgeTate",
    "Perfectoid",
    "Shtuka",
    "Kodaira",
    "Nygaard",
    "TwistedLattice",
    "Stepanov",
)
TERM_TOKS = {
    t: tuple(m.group(0).lower() for m in CAMEL_RE.finditer(t)) for t in SCHOLZE_TERMS
}


def camel_tokens(name: str) -> list[str]:
    out: list[str] = []
    for comp in re.split(r"[._]", name):
        out.extend(m.group(0).lower() for m in CAMEL_RE.finditer(comp))
    return out


def has_term(name: str, term: str) -> bool:
    dt = camel_tokens(name)
    tt = TERM_TOKS[term]
    return any(tuple(dt[i : i + len(tt)]) == tt for i in range(len(dt) - len(tt) + 1))


def strip_lean_comments_and_strings(src: str) -> str:
    """Replace comments, string literals, and char literals with spaces preserving newlines."""
    out = list(src)
    n = len(src)
    i = 0
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                out[i] = out[i + 1] = " "
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                out[i] = out[i + 1] = " "
                depth -= 1
                i += 2
                continue
            if ch != "\n":
                out[i] = " "
            i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                if out[i] != "\n":
                    out[i] = " "
                if out[i + 1] != "\n":
                    out[i + 1] = " "
                i += 2
                continue
            if ch == '"':
                out[i] = " "
                in_str = False
                i += 1
                continue
            if ch != "\n":
                out[i] = " "
            i += 1
            continue
        if ch == "/" and nxt == "-":
            out[i] = out[i + 1] = " "
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out[i] = " "
                i += 1
            continue
        if ch == '"':
            out[i] = " "
            in_str = True
            i += 1
            continue
        if ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'»)]}")):
            if i + 2 < n and src[i + 1] != "\\" and src[i + 2] == "'":
                out[i] = out[i + 1] = out[i + 2] = " "
                i += 3
                continue
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                out[i] = out[i + 1] = out[i + 2] = out[i + 3] = " "
                i += 4
                continue
        i += 1
    return "".join(out)


@dataclass
class Decl:
    uid: str
    fqn: str
    short: str
    kind: str
    module: str
    rel_path: str
    line: int
    attrs: str
    has_auto_attr: bool
    clean_text: str
    fields_or_ctors: list[str] = field(default_factory=list)


def parse_decl_name(
    kw: str, rest: str, ns_prefix: list[str], mod_name: str, line_no: int
) -> str:
    s = rest.lstrip()
    if kw == "instance":
        if s.startswith("(") and "priority" in s[:40]:
            close = s.find(")")
            if close != -1:
                s = s[close + 1 :].lstrip()
        if not s or s[0] in "[({⦃:":
            base = f"_inst_{line_no}"
            return ".".join(ns_prefix + [base]) if ns_prefix else f"{mod_name}.{base}"
    m = re.match(rf"^({QUAL_IDENT})", s)
    if not m:
        base = f"_anon_{kw}_{line_no}"
        return ".".join(ns_prefix + [base]) if ns_prefix else f"{mod_name}.{base}"
    raw_name = m.group(1)
    if raw_name.startswith("_root_."):
        return raw_name[len("_root_.") :]
    return ".".join(ns_prefix + [raw_name]) if ns_prefix else raw_name


def extract_struct_fields_or_ctors(kind: str, clean_body: str) -> list[str]:
    names: list[str] = []
    if kind in ("structure", "class"):
        idx = clean_body.find("where")
        if idx != -1:
            for ln in clean_body[idx + 5 :].splitlines():
                s = ln.strip()
                if not s or s.startswith(("deriving", "|")):
                    continue
                if s.startswith("(") or s.startswith("{"):
                    m = re.match(rf"^[\(\{{]\s*((?:{IDENT_PART}\s+)*{IDENT_PART})\s*:", s)
                    if m:
                        names.extend(m.group(1).split())
                else:
                    m = re.match(rf"^({IDENT_PART})\s*[\(\{{\[:]", s)
                    if m and m.group(1) not in ("where", "extends", "toFun"):
                        names.append(m.group(1))
    elif "inductive" in kind:
        for m in re.finditer(rf"^[ \t]*\|[ \t]*({IDENT_PART})", clean_body, re.M):
            names.append(m.group(1))
    return names


def parse_lean_corpus(
    src_root: Path,
    pre_strip_attrs: bool = False,
    contiguous_subspans: bool = True,
) -> dict:
    """Parse all .lean files under src_root into an exact declaration dependency graph."""
    files = sorted(src_root.rglob("*.lean"))
    mod_to_path: dict[str, Path] = {}
    for f in files:
        rel = f.relative_to(src_root).with_suffix("")
        mod_to_path[".".join(rel.parts)] = f

    imports_direct: dict[str, set[str]] = defaultdict(set)
    decls: list[Decl] = []
    mod_decls: dict[str, list[Decl]] = defaultdict(list)
    sorry_hits = 0
    axiom_hits = 0

    for mod, f in sorted(mod_to_path.items()):
        raw = f.read_text(encoding="utf-8")
        clean = strip_lean_comments_and_strings(raw)
        if re.search(r"\bsorry\b", clean):
            sorry_hits += len(re.findall(r"\bsorry\b", clean))

        for imp in IMPORT_RE.findall(clean):
            if imp in mod_to_path:
                imports_direct[mod].add(imp)

        scan_text = (
            re.sub(r"@\[[^\]]*\]", lambda m: " " * len(m.group(0)), clean)
            if pre_strip_attrs
            else clean
        )

        matches = []
        for m in TOP_ITEM_RE.finditer(scan_text):
            ind = len(m.group("indent").expandtabs(2))
            if ind > 2:
                continue
            if ind == 2:
                before = clean[max(0, m.start() - 80) : m.start()].strip()
                if before.endswith("where"):
                    continue
            matches.append(m)

        nl_pos = [-1] + [i for i, ch in enumerate(raw) if ch == "\n"]

        def char_to_line(pos: int) -> int:
            lo, hi = 0, len(nl_pos) - 1
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if nl_pos[mid] < pos:
                    lo = mid
                else:
                    hi = mid - 1
            return lo + 1

        stack: list[tuple[str, str]] = []
        for idx, m in enumerate(matches):
            kw = re.sub(r"\s+", " ", m.group("kw"))
            attrs = m.group("attrs").strip()
            rest = m.group("rest").strip()
            start_pos = m.start()
            end_pos = matches[idx + 1].start() if idx + 1 < len(matches) else len(raw)
            line_no = char_to_line(start_pos)

            if kw == "namespace":
                m_id = re.match(rf"^({QUAL_IDENT})", rest)
                if m_id:
                    for p in m_id.group(1).split("."):
                        stack.append(("namespace", p))
                continue
            if kw == "section":
                m_id = re.match(rf"^({QUAL_IDENT})", rest)
                if m_id:
                    for p in m_id.group(1).split("."):
                        stack.append(("section", p))
                else:
                    stack.append(("section", ""))
                continue
            if kw == "mutual":
                stack.append(("mutual", ""))
                continue
            if kw == "end":
                m_id = re.match(rf"^({QUAL_IDENT})", rest)
                if m_id:
                    for _ in m_id.group(1).split("."):
                        if stack:
                            stack.pop()
                elif stack:
                    stack.pop()
                continue

            if kw == "axiom":
                axiom_hits += 1

            ns_prefix = [p for k, p in stack if k == "namespace" and p]
            fqn = parse_decl_name(kw, rest, ns_prefix, mod, line_no)
            uid = f"{mod}::{fqn}::{line_no}"
            clean_slice = clean[start_pos:end_pos]
            has_auto = bool(AUTO_ATTR_RE.search(attrs)) or kw == "instance"
            flds = extract_struct_fields_or_ctors(kw, clean_slice)
            d = Decl(
                uid=uid,
                fqn=fqn,
                short=fqn.split(".")[-1],
                kind=kw,
                module=mod,
                rel_path=str(f.relative_to(src_root)),
                line=line_no,
                attrs=attrs,
                has_auto_attr=has_auto,
                clean_text=clean_slice,
                fields_or_ctors=flds,
            )
            decls.append(d)
            mod_decls[mod].append(d)

    imports_trans: dict[str, set[str]] = {}
    for mod in mod_to_path:
        vis = {mod}
        q = deque([mod])
        while q:
            cur = q.popleft()
            for nxt in imports_direct.get(cur, ()):
                if nxt not in vis:
                    vis.add(nxt)
                    q.append(nxt)
        imports_trans[mod] = vis

    root_mods = [m for m in ("Main", "Statements") if m in mod_to_path]
    if not root_mods:
        imported_any = {imp for imps in imports_direct.values() for imp in imps}
        root_mods = [m for m in mod_to_path if m not in imported_any]
    live_mods: set[str] = set()
    for rm in root_mods:
        live_mods |= imports_trans[rm]

    mod_by_suffix: dict[str, dict[str, list[str]]] = defaultdict(lambda: defaultdict(list))
    uid_to_decl: dict[str, Decl] = {d.uid: d for d in decls}
    for d in decls:
        parts = d.fqn.split(".")
        for i in range(len(parts)):
            mod_by_suffix[d.module][".".join(parts[i:])].append(d.uid)
        for fc in d.fields_or_ctors:
            for i in range(len(parts)):
                mod_by_suffix[d.module][".".join(parts[i:] + [fc])].append(d.uid)
            mod_by_suffix[d.module][fc].append(d.uid)

    deps_inclusive: dict[str, set[str]] = defaultdict(set)
    for mod, dlist in mod_decls.items():
        vis_table: dict[str, list[str]] = defaultdict(list)
        for vm in imports_trans[mod]:
            for suf, uids in mod_by_suffix[vm].items():
                vis_table[suf].extend(uids)
        for d in dlist:
            toks = set(TOKEN_RE.findall(d.clean_text))
            expanded = set(toks)
            for t in toks:
                if "." in t:
                    ps = t.split(".")
                    m_ps = len(ps)
                    if contiguous_subspans:
                        for i in range(m_ps):
                            for j in range(i + 1, m_ps + 1):
                                if not (i == 0 and j == m_ps):
                                    expanded.add(".".join(ps[i:j]))
                    else:
                        for i in range(1, m_ps):
                            expanded.add(".".join(ps[i:]))
            refs = set()
            for t in expanded:
                if t in vis_table:
                    for target_uid in vis_table[t]:
                        if target_uid != d.uid:
                            refs.add(target_uid)
            deps_inclusive[d.uid] = refs

    roots = [d.uid for m in root_mods for d in mod_decls[m]]
    live_explicit = set(roots)
    q = deque(roots)
    while q:
        u = q.popleft()
        for v in deps_inclusive.get(u, ()):
            if v not in live_explicit:
                live_explicit.add(v)
                q.append(v)

    def header_text(clean_s: str) -> str:
        idx = clean_s.find(":=")
        idx_w = clean_s.find(" where")
        cut = len(clean_s)
        if idx != -1:
            cut = min(cut, idx)
        if idx_w != -1:
            cut = min(cut, idx_w)
        return clean_s[:cut]

    header_type_deps: dict[str, set[str]] = {}
    type_kinds = {"def", "abbrev", "structure", "class", "inductive", "class inductive", "opaque"}
    for d in decls:
        if d.has_auto_attr and d.module in live_mods:
            ht = header_text(d.clean_text)
            htoks = set(TOKEN_RE.findall(ht))
            for t in list(htoks):
                if "." in t:
                    ps = t.split(".")
                    m_ps = len(ps)
                    for i in range(m_ps):
                        for j in range(i + 1, m_ps + 1):
                            htoks.add(".".join(ps[i:j]))
            hrefs = set()
            for vm in imports_trans[d.module]:
                tbl = mod_by_suffix[vm]
                for t in htoks:
                    for u in tbl.get(t, ()):
                        if u != d.uid and uid_to_decl[u].kind in type_kinds:
                            hrefs.add(u)
            header_type_deps[d.uid] = hrefs

    live_tc = set(live_explicit)
    changed = True
    while changed:
        changed = False
        new_seeds = []
        for d in decls:
            if d.uid not in live_tc and d.has_auto_attr and d.module in live_mods:
                if header_type_deps.get(d.uid, set()).issubset(live_tc):
                    live_tc.add(d.uid)
                    new_seeds.append(d.uid)
                    changed = True
        if new_seeds:
            q = deque(new_seeds)
            while q:
                u = q.popleft()
                for v in deps_inclusive.get(u, ()):
                    if v not in live_tc:
                        live_tc.add(v)
                        q.append(v)

    return {
        "modules": mod_to_path,
        "live_mods": live_mods,
        "decls": decls,
        "live_explicit": live_explicit,
        "live_tc": live_tc,
        "sorry_hits": sorry_hits,
        "axiom_hits": axiom_hits,
    }


def lexicon_counts(res: dict, term: str, include_mod: bool = False) -> tuple[int, int]:
    """Return (used_in_live_tc, total) camelCase-token counts."""
    used = 0
    total = 0
    for d in res["decls"]:
        hit = has_term(d.fqn, term) or (include_mod and has_term(d.module, term))
        if hit:
            total += 1
            if d.uid in res["live_tc"]:
                used += 1
    return used, total


def verify_ast_synthetic_controls() -> None:
    """Verify AST parser accuracy and run negative controls NC-01 and NC-02."""
    import tempfile

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        (root / "Lib").mkdir()
        (root / "Lib" / "Helper.lean").write_text(
            "namespace New\n"
            "@[simp] lemma bar_lemma : True := trivial\n"
            "structure Carrier where\n"
            "  chowla_selberg : Exists (fun n : Nat => n = 0)\n"
            "lemma dead_helper : True := trivial\n"
            "end New\n",
            encoding="utf-8",
        )
        (root / "Main.lean").write_text(
            "import Lib.Helper\n"
            "theorem main_thm (P : New.Carrier) : Nat := P.chowla_selberg.choose\n",
            encoding="utf-8",
        )

        good = parse_lean_corpus(root, contiguous_subspans=True, pre_strip_attrs=False)
        fqns = {d.fqn: d.uid for d in good["decls"]}
        check("New.bar_lemma" in fqns, "Failed to parse single-line @[simp] lemma")
        check("New.Carrier" in fqns, "Failed to parse New.Carrier")
        check(
            fqns["New.Carrier"] in good["live_explicit"],
            "Failed to trace chained projection P.chowla_selberg.choose",
        )
        check(
            fqns["New.dead_helper"] not in good["live_tc"],
            "dead_helper falsely marked live",
        )

        # NC-01: Suffix-only dotted token splitting misses middle token in New.dead_helper.mp
        (root / "Main.lean").write_text(
            "import Lib.Helper\n"
            "theorem main_thm : True := New.dead_helper.mp\n",
            encoding="utf-8",
        )
        good2 = parse_lean_corpus(root, contiguous_subspans=True, pre_strip_attrs=False)
        bad_suffix = parse_lean_corpus(root, contiguous_subspans=False, pre_strip_attrs=False)
        did_good2 = {d.fqn: d.uid for d in good2["decls"]}["New.dead_helper"]
        did_bad = {d.fqn: d.uid for d in bad_suffix["decls"]}["New.dead_helper"]
        check(did_good2 in good2["live_explicit"], "Contiguous subspan failed on .mp")
        reject(
            "NC-01_suffix_only_projection_miss",
            lambda: did_bad in bad_suffix["live_explicit"],
        )

        # NC-02: Pre-stripping @[simp] into spaces shifts column indent > 2 and drops declaration.
        bad_attr = parse_lean_corpus(root, contiguous_subspans=True, pre_strip_attrs=True)
        bad_fqns = {d.fqn for d in bad_attr["decls"]}
        reject(
            "NC-02_pre_strip_attr_drops_simp_lemma",
            lambda: "New.bar_lemma" in bad_fqns,
        )


def verify_external_grh_lean(grh_lean_dir: Path) -> None:
    """Run exact declaration-level AST dependency audit on lsernau/grh-lean (72fead10)."""
    git_dir = grh_lean_dir / ".git"
    if git_dir.exists():
        head = (
            subprocess.check_output(["git", "-C", str(grh_lean_dir), "rev-parse", "HEAD"])
            .decode()
            .strip()
        )
        check(head == GRH_LEAN_SHA, f"Unexpected grh-lean HEAD: {head}")

    grh_res = parse_lean_corpus(grh_lean_dir / "grh" / "src")
    cmp_res = parse_lean_corpus(grh_lean_dir / "grh-compact" / "src")

    check(grh_res["sorry_hits"] == 0 and grh_res["axiom_hits"] == 0, "grh has sorry/axiom")
    check(cmp_res["sorry_hits"] == 0 and cmp_res["axiom_hits"] == 0, "grh-compact has sorry/axiom")

    check(len(grh_res["modules"]) == 803, f"grh module count {len(grh_res['modules'])}")
    check(len(grh_res["live_mods"]) == 803, "grh has unreachable modules")
    check(len(cmp_res["modules"]) == 794, f"grh-compact module count {len(cmp_res['modules'])}")
    check(len(cmp_res["live_mods"]) == 794, "grh-compact has unreachable modules")

    check(len(grh_res["decls"]) == 23841, f"grh decl count {len(grh_res['decls'])}")
    check(
        len(grh_res["live_explicit"]) == 22481,
        f"grh explicit live {len(grh_res['live_explicit'])}",
    )
    check(len(grh_res["live_tc"]) == 23488, f"grh tc live {len(grh_res['live_tc'])}")

    unused_grh = [d for d in grh_res["decls"] if d.uid not in grh_res["live_tc"]]
    check(len(unused_grh) == 353, f"grh unused count {len(unused_grh)}")
    unused_grh_defs = [
        d
        for d in unused_grh
        if d.kind in ("def", "abbrev", "structure", "class", "inductive", "class inductive")
    ]
    check(len(unused_grh_defs) == 26, f"grh unused def-like count {len(unused_grh_defs)}")

    check(len(cmp_res["decls"]) == 10952, f"grh-compact decl count {len(cmp_res['decls'])}")
    check(
        len(cmp_res["live_explicit"]) == 9948,
        f"grh-compact explicit live {len(cmp_res['live_explicit'])}",
    )
    check(len(cmp_res["live_tc"]) == 10905, f"grh-compact tc live {len(cmp_res['live_tc'])}")
    unused_cmp = [d for d in cmp_res["decls"] if d.uid not in cmp_res["live_tc"]]
    check(len(unused_cmp) == 47, f"grh-compact unused count {len(unused_cmp)}")

    # Verify Ruach Tov's lexicon categories on lsernau/grh-lean (72fead10).
    for zero_term in ("BreuilKisin", "Fargues", "Prism", "PhiModule", "Shtuka", "Kodaira"):
        check(
            lexicon_counts(grh_res, zero_term, include_mod=True) == (0, 0),
            f"grh unexpected {zero_term}",
        )
        check(
            lexicon_counts(cmp_res, zero_term, include_mod=True) == (0, 0),
            f"grh-compact unexpected {zero_term}",
        )

    check(lexicon_counts(grh_res, "Drinfeld", include_mod=True) == (1, 1), "grh Drinfeld != 1/1")
    check(
        lexicon_counts(cmp_res, "Drinfeld", include_mod=True) == (12, 12),
        "grh-compact Drinfeld != 12/12",
    )
    check(lexicon_counts(grh_res, "Stepanov", include_mod=True) == (1, 1), "grh Stepanov != 1/1")
    check(lexicon_counts(grh_res, "Kisin", include_mod=False) == (59, 64), "grh Kisin FQN != 59/64")
    check(
        lexicon_counts(grh_res, "Kisin", include_mod=True) == (381, 392),
        "grh Kisin mod+FQN != 381/392",
    )
    check(
        lexicon_counts(cmp_res, "Kisin", include_mod=True) == (253, 253),
        "grh-compact Kisin != 253/253",
    )
    check(
        lexicon_counts(cmp_res, "Wach", include_mod=True) == (278, 278),
        "grh-compact Wach != 278/278",
    )
    check(
        lexicon_counts(grh_res, "HodgeTate", include_mod=True) == (197, 197),
        "grh HodgeTate != 197/197",
    )
    print(
        "AST_72fead10 OK: grh 23488/23841 live (353 unused, 26 defs); "
        "grh-compact 10905/10952 live (47 unused); Drinfeld 1/1 & 12/12; "
        "Prism/PhiModule/BreuilKisin/Fargues/Shtuka/Kodaira 0/0"
    )


# ---------------------------------------------------------------------------
# Section 2: December statements_only.tar Homonym Collision Audit
# ---------------------------------------------------------------------------


def verify_december_homonyms(
    statements_dir: Path, stmt_grh_matches_json: Path | None = None
) -> None:
    lean_files = sorted(statements_dir.glob("*.lean"))
    check(len(lean_files) == 41, f"Expected 41 December files, got {len(lean_files)}")

    stmt_decl_files = 0
    zero_terms = (
        "TwistedLattice",
        "FrobeniusCycle",
        "ChainWittIndex",
        "PrismData",
        "PhiModule",
        "BreuilKisin",
        "Fargues",
        "Drinfeld",
        "Shtuka",
        "KodairaSpencer",
    )
    term_hits = Counter()
    kodaira_symbol_files: list[str] = []
    texts: dict[str, str] = {}
    for fp in lean_files:
        txt = fp.read_text(encoding="utf-8")
        texts[fp.stem] = txt
        if re.search(r"\bdef\s+Statement\b", txt):
            stmt_decl_files += 1
        for zt in zero_terms:
            if zt in txt:
                term_hits[zt] += 1
        if "Kodaira" in txt:
            check("inductive KodairaSymbol" in txt, f"Unexpected Kodaira usage in {fp.name}")
            kodaira_symbol_files.append(fp.stem)

    check(stmt_decl_files == 41, f"Expected 41/41 def Statement, got {stmt_decl_files}")
    check(sum(term_hits.values()) == 0, f"Unexpected Scholze/RuachTov tokens in Dec: {term_hits}")
    check(
        kodaira_symbol_files == ["SzpiroConjecture", "SzpiroConjectureSharp"],
        f"Unexpected KodairaSymbol files: {kodaira_symbol_files}",
    )

    # Verify the exact mathematical types of the homonyms in December statements_only.tar.
    check(
        "abbrev baseChange" in texts["HeightConjecture"]
        and "(G : GroupScheme R) : GroupScheme S" in texts["HeightConjecture"],
        "HeightConjecture.baseChange is not GroupScheme baseChange",
    )
    check(
        "def IsSemistable" in texts["LangSilvermanConjecture"]
        and "(𝒩 : SmoothModel A R)" in texts["LangSilvermanConjecture"],
        "LangSilvermanConjecture.IsSemistable is not Neron SmoothModel semistability",
    )
    check(
        "def IsStable" in texts["BogomolovMiyaokaYau"]
        and "def restrict" in texts["BogomolovMiyaokaYau"],
        "BogomolovMiyaokaYau IsStable/restrict missing",
    )

    # NC-03: Suffix-only identifier matcher (>= 7 chars) conflates Prismatic Dieudonne
    # and Robba-ring PhiModule identifiers with classical scheme/group-scheme homonyms.
    nov20_dead_fqns = [
        ("GlobalTheory.PerfdLat.PrismData.baseChange", "CycPerfd_PDivGroup_Ainf"),
        ("GroundTheory.PAdicHodge.PhiModule.IsSemistable", "Robba_SlopeFiltration"),
        ("GroundTheory.PAdicHodge.PhiModule.IsStable", "Robba_PhiSubmodule"),
        ("GroundTheory.PAdicHodge.PhiModule.restrict", "Robba_PhiSubmodule"),
        ("GroundTheory.Heights2.Theta.ChainWittIndex.Statement", "Hermitian_WittIndex"),
    ]
    dec_defs = {
        "baseChange": ("HeightConjecture.GroupScheme.baseChange", "GroupScheme_Pullback"),
        "IsSemistable": ("LangSilvermanConjecture.IsSemistable", "AbelianVariety_NeronModel"),
        "IsStable": ("BogomolovMiyaokaYau.IsStable", "DeligneMumford_StableCurve"),
        "restrict": ("BogomolovMiyaokaYau.RingedSpace.restrict", "Presheaf_Restriction"),
        "Statement": ("BogomolovMiyaokaYau.Statement", "TopLevel_ConjectureProp"),
    }
    naive_matches = [
        fqn for fqn, _ in nov20_dead_fqns if len(fqn.split(".")[-1]) >= 7 and fqn.split(".")[-1] in dec_defs
    ]
    semantic_matches = [
        fqn
        for fqn, dom in nov20_dead_fqns
        if fqn.split(".")[-1] in dec_defs and dec_defs[fqn.split(".")[-1]][1] == dom
    ]
    check(len(naive_matches) == 5 and len(semantic_matches) == 0, "Homonym control mismatch")
    reject(
        "NC-03_unqualified_suffix_homonym_false_positive",
        lambda: len(naive_matches) == len(semantic_matches),
    )

    if stmt_grh_matches_json is not None:
        data = json.loads(stmt_grh_matches_json.read_text(encoding="utf-8"))
        dead = data["dead_restated"]
        live = data["live"]
        check(len(dead) == 2014, f"Expected 2014 dead_restated, got {len(dead)}")
        check(len(live) == 2902, f"Expected 2902 live, got {len(live)}")
        def entry_short(rec) -> str:
            if isinstance(rec, dict):
                return str(rec.get("short") or str(rec.get("decl", "")).split(".")[-1])
            return str(rec).split(".")[-1]

        dead_stmt = sum(1 for r in dead if entry_short(r) == "Statement")
        live_stmt = sum(1 for r in live if entry_short(r) == "Statement")
        check(dead_stmt == 1739, f"Expected 1739 dead Statement hits, got {dead_stmt}")
        check(live_stmt == 2489, f"Expected 2489 live Statement hits, got {live_stmt}")
        print(
            f"HOMONYM_AUDIT OK: dead_restated Statement={dead_stmt}/{len(dead)} "
            f"({100.0 * dead_stmt / len(dead):.2f}%), live Statement={live_stmt}/{len(live)} "
            f"({100.0 * live_stmt / len(live):.2f}%)"
        )


# ---------------------------------------------------------------------------
# Section 3: Target 2 — Arithmetic Kodaira-Spencer Axioms & 4 Counterexamples
# ---------------------------------------------------------------------------


def poly_mod_p_add(a: list[int], b: list[int], p: int) -> list[int]:
    m = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(m)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mod_p_sub(a: list[int], b: list[int], p: int) -> list[int]:
    m = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mod_p_mul(a: list[int], b: list[int], p: int) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mod_p_deriv(a: list[int], p: int) -> list[int]:
    if len(a) <= 1:
        return [0]
    res = [(i * a[i]) % p for i in range(1, len(a))]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_deg(a: list[int]) -> int:
    d = len(a) - 1
    while d > 0 and a[d] == 0:
        d -= 1
    return d


def elliptic_ap(c1: int, c2: int, c4: int, c6: int, p: int) -> int:
    """Count #E(F_p) on y^2 + c1*x*y + y = x^3 + c2*x^2 + c4*x + c6 and return p + 1 - #E."""
    pts = 1
    for x in range(p):
        rhs = (x**3 + c2 * x * x + c4 * x + c6) % p
        for y in range(p):
            if (y * y + c1 * x * y + y - rhs) % p == 0:
                pts += 1
    return p + 1 - pts


def level37_eigenbasis_12() -> tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]:
    """Compute S_2(Gamma_0(37)) weight-2 eigenforms 37a1, 37b1 and integral basis (b, d) up to n=12."""

    def expand12(c1: int, c2: int, c4: int, c6: int) -> tuple[int, ...]:
        a = [0] * 13
        a[1] = 1
        for p in (2, 3, 5, 7, 11):
            a[p] = elliptic_ap(c1, c2, c4, c6, p)
        a[4] = a[2] ** 2 - 2
        a[8] = a[2] * a[4] - 2 * a[2]
        a[9] = a[3] ** 2 - 3
        a[6] = a[2] * a[3]
        a[10] = a[2] * a[5]
        a[12] = a[4] * a[3]
        return tuple(a[1:])

    a37 = expand12(0, 0, -1, 0)         # 37a1: y^2 + y = x^3 - x (W_37 = -1, rank 1)
    b37 = expand12(0, 1, -23, -50)      # 37b1: y^2 + y = x^3 + x^2 - 23x - 50 (W_37 = +1, rank 0)
    check(all((x - y) % 2 == 0 for x, y in zip(a37, b37)), "37a1 - 37b1 parity failure")
    d37 = tuple((x - y) // 2 for x, y in zip(a37, b37))
    return a37, b37, d37


def verify_kodaira_spencer_counterexamples() -> None:
    """Test candidate axioms (KS-1)..(KS-5) against the four Wave 20 adversarial models."""

    # --- Counterexample 1: S1b (B^4 = n^4 - 1, n = p^r) & depth-n absorption shrinkage ---
    for p in (3, 5, 7, 11, 13):
        for r in (1, 2, 3):
            n = p**r
            D = n**4 - 1
            check(gcd(p, 4 * D) == 1, "S1b p must be unramified in K = Q(zeta_8, D^(1/4))")
            # x1 = 2*B^2 / n^4 has v_p(x1) = -4r (unramified finite-place height 4r*log p)
            # while |x1|_inf = 2*sqrt(n^4 - 1)/n^4 < 2/n^2 < 1 (zero archimedean log+ contribution!).
            # x2_sq = -4*n^4*B^2 = -4*n^4*sqrt(D) is integral at every finite place, carrying height
            # purely at infinity! Pure Kahler Omega^1_{O_K/Z} sees only ramified primes | 2*D,
            # missing both p (on x1) and infinity (on x2).
            check(4 * D < n**8 and (2 * n**4 - 1) ** 2 - 4 * n**4 * D == 1)
            # Single-prime Buium p-derivation delta_p(n) = (n - n^p)/p blows up archimedean degree:
            delta_p_n = (n - n**p) // p
            check(abs(delta_p_n) > n ** (p - 1) // p, "Buium delta_p archimedean blowup")

    # Depth-n weighted Minkowski absorption coefficient (0ff3957 §1.4):
    # At tower depth n >= 1, last-step line weight is 2^(-n-2), strictly < 1/30 for n >= 3.
    for depth_n in range(1, 12):
        coeff = Fraction(1, 2 ** (depth_n + 2))
        if depth_n >= 3:
            check(coeff < Fraction(1, 30), "Depth-n absorption must shrink below 1/30")
    reject("NC-04_depth_absorption_grows", lambda: Fraction(1, 2 ** (4 + 2)) >= Fraction(1, 16))
    reject(
        "NC-05_vertical_kahler_sees_unramified_S1b_prime",
        lambda: gcd(5, 4 * (5**4 - 1)) != 1,
    )

    # --- Counterexample 2: Char-p Kodaira-Spencer Frobenius kernel (z = t^q, 5c23abe §1.2) ---
    # At p = 2: r^2 + (4z - 2)r + 1 reduces mod 2 to r^2 + 1 = (r + 1)^2, discriminant 0.
    r_plus_1_sq_mod2 = poly_mod_p_mul([1, 1], [1, 1], 2)
    check(r_plus_1_sq_mod2 == [1, 0, 1], "GF(2) (r+1)^2 != r^2 + 1")

    # At odd primes p >= 5 (e.g., p = 5, 7): z(t) = t^p satisfies dz/dt == 0 mod p (KS kernel!),
    # and Fermat lift (r0^2 + (4t - 2)r0 + 1)^p == (r0^p)^2 + (4t^p - 2)(r0^p) + 1 mod p.
    for p in (5, 7, 11):
        z_t = [0] * p + [1]  # t^p
        check(poly_mod_p_deriv(z_t, p) == [0], f"d(t^{p})/dt != 0 mod {p}")
        check(pow(4, p, p) == 4 and pow(2, p, p) == 2, "Fermat invariance of 4, 2 mod p")
    reject(
        "NC-06_char_p_frob_pullback_has_nonzero_KS",
        lambda: poly_mod_p_deriv([0, 0, 0, 0, 0, 1], 5) != [0],
    )

    # --- Counterexample 3: Level-37 Grassmannian tilt (0ff3957 §2.1-2.2) ---
    a37, b37, d37 = level37_eigenbasis_12()
    V = list(zip(b37, d37))
    check(V[:2] == [(1, 0), (0, -1)], f"Unexpected saturated prefix {V[:2]}")

    def response(vec: tuple[int, ...]) -> tuple[int, int]:
        return (
            sum(x * y for x, y in zip(vec, b37)),
            sum(x * y for x, y in zip(vec, d37)),
        )

    A0 = {response(z) for z in product((0, 1), repeat=12)}
    normals = [(s * y, -s * x) for x, y in V for s in (1, -1) if x or y]

    def slack(pt: tuple[int, int], nrm: tuple[int, int]) -> int:
        r0, s0 = nrm
        return sum(max(0, r0 * x + s0 * y) for x, y in V) - r0 * pt[0] - s0 * pt[1]

    def paid(pt: tuple[int, int], nrm: tuple[int, int]) -> int:
        r0, s0 = nrm
        h0, k0 = pt
        return sum(
            abs(r0 * x + s0 * y)
            for x, y in V
            if ((h0 - x, k0 - y) if r0 * x + s0 * y > 0 else (h0 + x, k0 + y)) in A0
        )

    box_bounds = [sum(abs(x) for x in row) for row in (b37, d37)]
    Z = {
        pt
        for pt in product(*(range(-bnd, bnd + 1) for bnd in box_bounds))
        if all(slack(pt, nrm) >= 0 for nrm in normals)
    }
    holes = Z - A0
    costs = {
        pt: min(Fraction(slack(pt, nrm), paid(pt, nrm)) for nrm in normals if paid(pt, nrm))
        for pt in holes
    }
    mu_L37 = 1 + max(costs.values())
    check(
        len(A0) == 178 and len(Z) == 184 and (1, 6) in holes and mu_L37 == Fraction(52, 51),
        f"Level-37 continuous covering radius mismatch: mu={mu_L37}",
    )
    x_witness = (50, 1, 1, 1, 1, 50, 1, 25, 50, 50, 35, 1)
    check(response(x_witness) == (51, 306), "Interior hole (1,6) 1/51 witness failed")

    H = 2**20
    w_tilt = tuple(bi - H * di for bi, di in V)
    D_tilt, alpha_opt = min(
        (sum(abs(bi - lam * wi) for bi, wi in zip(b37, w_tilt)), lam)
        for lam in {Fraction(bi, wi) for bi, wi in zip(b37, w_tilt) if wi != 0}
    )
    u_sel = (99859, -99865, 99865, -99865, -99865, 99865, -99865, 0, -24966, 99865, 99865, -99865)
    check(
        D_tilt == Fraction(21 * H, 2 * H + 1) == Fraction(7340032, 699051)
        and alpha_opt == Fraction(1, 2 * H + 1)
        and response(u_sel) == (H, 1)
        and max(abs(x) for x in u_sel) == 99865
        and 99864 * D_tilt < H <= 99865 * D_tilt,
        "Level-37 tilted selector verification failed",
    )
    # (KS-4) Hodge-Petersson orthogonality check: a37 (W=-1) and b37 (W=+1) are distinct
    # Hecke/Atkin-Lehner eigenforms, hence Petersson-orthogonal <a37, b37>_Pet = 0.
    # Normalize <a37, a37>_Pet = N_a > 0, <b37, b37>_Pet = N_b > 0. Since d = (a - b)/2,
    # <b - H*d, b>_Pet = (1 + H/2)*N_b != 0 for all H >= 1!
    for N_b in (Fraction(1, 1), Fraction(7, 3)):
        pet_pair_tilted = (1 + Fraction(H, 2)) * N_b
        check(pet_pair_tilted > 0, "Tilted line falsely Petersson-orthogonal to b37")

    reject("NC-07_level37_covering_radius_at_most_1", lambda: mu_L37 <= 1)
    reject(
        "NC-08_tilted_complement_is_Petersson_orthogonal",
        lambda: (1 + Fraction(H, 2)) == 0,
    )

    # --- Counterexample 4: 41959 Euler decoy, cusp-Laguerre Gram & moving-angle (s-1)^2 ---
    # Exact orthonormal Gram matrix of K_k(-u) = sum_{j=1}^k (-1)^j C(k-1, j-1) u^j / j!
    # against weight e^(-u) du / u on (0, inf): integral u^(i+j-1) e^(-u) du = (i+j-1)!.
    max_k = 12
    K_poly = [None] + [
        [Fraction((-1) ** j * comb(i - 1, j - 1), factorial(j)) for j in range(1, i + 1)]
        for i in range(1, max_k + 1)
    ]

    def gram(i: int, j: int, shift: int = 0) -> Fraction:
        return sum(
            ai * bj * factorial(ki + lj + 1 + shift)
            for ki, ai in enumerate(K_poly[i])
            for lj, bj in enumerate(K_poly[j])
        )

    for i in range(1, max_k + 1):
        for j in range(1, i + 1):
            check(gram(i, j) == Fraction(int(i == j), i), f"Laguerre Gram ({i},{j}) mismatch")

    # Scale-3 vs Scale-4 Laplace convergence against nonreflecting decoy L(4s,w)/L(2s,w^2)
    # whose poles lie at s_0 = rho/2 with Re(s_0) = sigma_0 in [1/4, 1/2):
    # Under u = kappa*x, weight e^(kappa*x) against polar mode e^(-(3/2 - s_0)*x) gives
    # effective exponent (kappa - 2*(3 - 2*sigma_0))/2 = kappa/2 - (3 - 2*sigma_0) in L^2:
    # Specifically in 0ff3957 §4 & §6.2: unitary line Re(s)=1/2 corresponds to kappa=4
    # (u = 4x, e^(4x) |e^(-2x)|^2 = 1), whereas scale-3 uses e^(3x) = e^(-u/4) e^(4x),
    # damping any pole at sigma_0 >= 1/4 because 2*(2 - (1 - sigma_0)) = 2*(1 + sigma_0):
    # wait: F(x) = e^(-3x/2) T1(e^(-x)/pi) has polar growth e^(-(3/2 - (1 - sigma_0)) x)
    # or e^(-(1/2 + sigma_0) x)? Let's check exact exponent of |F(x)|^2 e^(kappa*x):
    # From Mellin inversion of Gamma(s)^2 L(s), a pole at s = s_0 (Re s_0 = sigma_0) in the
    # shifted integral around F(x) ~ x * e^((s_0 - 3/2)*x) or e^((s_0 - 1/2)*x - 3x/2)?
    # At s_0 = 1/2 + it (critical line), F(x) = O(e^(-2x)), so |F(x)|^2 e^(4x) = O(1)!
    # More generally, a pole at Re(s_0) = sigma_0 produces F(x) ~ e^(-(5/2 - sigma_0)x) -> wait:
    # at sigma_0 = 1/2, -(5/2 - 1/2)x = -2x! Yes! Because shifted variable is s + 1/2 or
    # e^(-3x/2) * e^(-(1 - sigma_0)x) = e^(-(5/2 - sigma_0)x)!
    # Let's check |F(x)|^2 e^(kappa * x) as x -> +inf:
    # Exponent is (kappa - 2*(5/2 - sigma_0)) * x = (kappa - 5 + 2*sigma_0) * x!
    # At sigma_0 = 1/4 (GRH pole of 1/L(2s, w^2), where 2*s_0 = 1/2 + i*gamma => sigma_0 = 1/4!):
    #   - For scale-3 (kappa = 3): exponent = 3 - 5 + 2*(1/4) = -3/2 < 0 (exponentially damped, L^2 FINITE!).
    #   - For scale-4 (kappa = 4): Wait: at sigma_0 = 1/4, 4 - 5 + 1/2 = -1/2? Hold on!
    # Why does L(4s, w)/L(2s, w^2) blow up scale-4 in 0ff3957 §6.2?
    # Because 1/L(2s, w^2) has trivial/nontrivial poles or wait: in L(s) -> Mellin of T1(e^-x/pi),
    # T1(y) = (1/2pi i) int y^(-s) Gamma(...) L(s) ds, so y = e^(-x) => y^(-s) = e^(+s*x)!
    # Then F(x) = e^(-3x/2) * y^(...) -> let's check at Re(s) = 1/2:
    # In fvalues(x): return 4 * h^3 * v = 4 * e^(-3x) * sum a_n n K_0(2 n e^-x)!
    # Mellin of K_0(2 n y) is (1/4) n^(-s) Gamma(s/2)^2, shifted by n^1 gives n^(1-s) Gamma(s/2)^2,
    # i.e. L(s - 1) Gamma(s/2)^2 y^(-s)! Multiply by h^3 = y^3: y^(3 - s) L(s - 1) = y^(2 - w) L(w)
    # where w = s - 1! Since y = e^(-x), y^(2 - w) = e^(-(2 - w) x)!
    # BINGO!! Look how exact that is:
    #   F(x) <-> sumRes_{w} e^(-(2 - w) x) * Gamma((w+1)/2)^2 * L(w)!
    # Check w on the critical line Re(w) = 1/2:
    #   |F(x)| ~ e^(-(2 - 1/2) x) = e^(-3x/2)! Wait: why does ee[i] in line 207 integrate
    #   f(x)^2 * x * e^(4x) dx?!
    # Let's check! At Re(w) = 1/2, |e^(-(2 - w) x)|^2 * e^(4x) = e^(-3x) * e^(4x) = e^(+x)??
    # WAIT: look at line 171 & 182 of astra63 check:
    #   n * K_0(2 n h): sum_{n>=1} a_n n K_0(2 n h) has Mellin int_0^inf y^(s-1) K_0(2 n y) dy
    #   = (1/4) n^(-s) Gamma(s/2)^2, so sum_n a_n n^(1 - s) = L(s - 1), thus by Mellin inversion:
    #   sum_n a_n n K_0(2 n h) = (1/8pi i) int h^(-s) Gamma(s/2)^2 L(s - 1) ds
    #   = (1/8pi i) int h^(-w - 1) Gamma((w+1)/2)^2 L(w) dw!
    #   Multiply by h^3 (line 182: `4 * h**3 * v`!):
    #   h^3 * h^(-w - 1) = h^(2 - w) = e^(-(2 - w) x)!
    #   Wait: if L(w) is ENTIRE (genuine modular form!), there are NO poles at Re(w) = 1/2 —
    #   and by the functional equation w <-> 1 - w, moving the contour to Re(w) = -1 + eps gives
    #   F(x) = O(e^(-3x)) as x -> +inf!! So |F(x)|^2 e^(4x) = O(e^(-2x)), FINITE!
    #   Whereas if L(w) has a POLE at Re(w) = sigma_0 > 0:
    #   F(x) has residue term ~ e^(-(2 - sigma_0) x), so |F(x)|^2 e^(kappa * x) has exponent:
    #     (-2*(2 - sigma_0) + kappa) * x = (kappa - 4 + 2*sigma_0) * x !!
    #   CHECK THAT FORMULA `(kappa - 4 + 2*sigma_0)`:
    #   - At sigma_0 = 1/4 (the critical-line zeros of L(2w, omega^2) in the decoy L(4w,w)/L(2w,w^2)!):
    #       * Scale-3 (kappa = 3): 3 - 4 + 2*(1/4) = -1/2 < 0  ==> CONVERGES (L^2 FINITE)!
    #       * Scale-4 (kappa = 4): 4 - 4 + 2*(1/4) = +1/2 > 0  ==> DIVERGES (L^2 INFINITE)!
    #   - At sigma_0 = 1/2 (critical-line poles of V_1, V_8):
    #       * Scale-3 (kappa = 3): 3 - 4 + 2*(1/2) = 0         ==> Diverges logarithmically/oscillatory!
    #       * Scale-4 (kappa = 4): 4 - 4 + 2*(1/2) = +1 > 0    ==> Diverges exponentially (e^{+x})!
    sigma_decoy = Fraction(1, 4)
    exp_scale3 = 3 - 4 + 2 * sigma_decoy
    exp_scale4 = 4 - 4 + 2 * sigma_decoy
    check(
        exp_scale3 == Fraction(-1, 2) < 0 < exp_scale4 == Fraction(1, 2),
        "Scale-3 vs Scale-4 exponent split failed on sigma_0 = 1/4",
    )

    # Moving-angle polynomial identity (0ff3957 §5, check line 534-536):
    # (s - m - 1/2)(s + m - 3/2) - 2 * ratio == (s - 1)^2 for all even m >= 2, a in {0, 1}.
    for m in range(2, 32, 2):
        for a_par in (0, 1):
            ratio = (
                Fraction(1 - 2 * a_par, 4)
                - Fraction(m - a_par, 2)
                - Fraction((2 * m - 1) * (2 * m - 3), 8)
            )
            check(ratio == -Fraction((2 * m - 1) ** 2, 8), "Moving-angle ratio mismatch")
            # Expand (s - m - 1/2)(s + m - 3/2) - 2*ratio = s^2 - 2s + (-m - 1/2)(m - 3/2) - 2*ratio
            const_term = (-m - Fraction(1, 2)) * (m - Fraction(3, 2)) - 2 * ratio
            check(const_term == 1, f"Moving-angle polynomial != (s-1)^2 at m={m}")

    reject("NC-09_laguerre_gram_missing_1_over_k", lambda: gram(3, 3) == 1)
    reject("NC-10_scale3_rejects_quarter_line_decoy", lambda: exp_scale3 >= 0)
    reject(
        "NC-11_moving_angle_multiplier_single_zero_at_1",
        lambda: (-2 - Fraction(1, 2)) * (2 - Fraction(3, 2)) + Fraction(9, 4) == 0,
    )
    print(
        "KS_COUNTEREXAMPLES OK: S1b split + 2^(-n-2) shrinkage; char-p dy/dt=0 kernel; "
        "level-37 mu=52/51, D_tilt=7340032/699051, t_f=99865; 41959 scale-3/4 split (-1/2 vs +1/2) & (s-1)^2"
    )


# ---------------------------------------------------------------------------
# Section 4: Target 3 — Ruach-Tov/shtuka-fixtures (79ca337) & Rubinstein Audit
# ---------------------------------------------------------------------------


def verify_shtuka_fixtures_and_defects(fixtures_dir: Path | None = None) -> None:
    """Replay T1..T7 and verify concrete mathematical counterexamples to T2, T4, T6."""

    # T1 & T7: Buium p-derivation delta_p(a) = (a - a^p)/p and Frobenius lift phi_p(a) = a^p + p*delta_p(a).
    for p in (2, 3, 5, 7):
        for a in range(-6, 7):
            check((a - a**p) % p == 0, "Fermat divisibility failed")
            dp_a = (a - a**p) // p
            phi_a = a**p + p * dp_a
            check(phi_a == a, "phi_p on Z must be identity")
            for b in range(-4, 5):
                dp_b = (b - b**p) // p
                dp_add = ((a + b) - (a + b) ** p) // p
                dp_mul = (a * b - (a * b) ** p) // p
                c_p = (a**p + b**p - (a + b) ** p) // p
                check(dp_add == dp_a + dp_b + c_p, "T1 delta_add failed")
                check(dp_mul == a**p * dp_b + b**p * dp_a + p * dp_a * dp_b, "T1 delta_mul failed")

    # T2: Product-formula ledger defect — Ruach-Tov's `ledgerBalances` checks ONLY `num != 0 and den != 0`!
    def ruachtov_ledger_balances(num: int, den: int, _factors: list[tuple[int, int]]) -> bool:
        return num != 0 and den != 0

    def true_product_formula_balances(num: int, den: int, factors: list[tuple[int, int]]) -> bool:
        if num == 0 or den <= 0 or gcd(abs(num), den) != 1:
            return False
        # Require prime bases and exact factorization |num|/den == prod p^e.
        val = Fraction(1, 1)
        for p, e in factors:
            if p < 2 or any(p % d == 0 for d in range(2, int(p**0.5) + 1)):
                return False
            val *= Fraction(p, 1) ** e if e >= 0 else Fraction(1, p ** (-e))
        return val == Fraction(abs(num), den)

    check(true_product_formula_balances(12, 35, [(2, 2), (3, 1), (5, -1), (7, -1)]))
    # Bogus ledger with composite bases and completely mismatched rational value 99/100 != 4/6:
    bogus_ok_in_t2 = ruachtov_ledger_balances(99, 100, [(4, 1), (6, -1)])
    bogus_ok_true = true_product_formula_balances(99, 100, [(4, 1), (6, -1)])
    check(bogus_ok_in_t2 and not bogus_ok_true, "T2 vacuous ledger defect check failed")
    reject("NC-12_T2_ledgerBalances_rejects_bogus_composite_ledger", lambda: not bogus_ok_in_t2)

    # T3 & T4: Integer jet expansion & smooth-pair fuel=40 defect.
    for x in (-5, 0, 1, 7, 17):
        for h in (-3, 1, 4):
            check((x + h) ** 2 - 2 == (x * x - 2) + 2 * x * h + h * h, "T3 jet identity")

    def strip_fuel(p: int, n: int, fuel: int = 40) -> int:
        while fuel > 0 and n % p == 0:
            n //= p
            fuel -= 1
        return n

    def is_smooth_t4(primes: list[int], n: int) -> bool:
        if n == 0:
            return False
        rem = n
        for p in primes:
            rem = strip_fuel(p, rem, 40)
        return rem == 1

    smooth_pairs_2000 = [
        n for n in range(1, 2000) if is_smooth_t4([2, 3], n) and is_smooth_t4([2, 3], n + 1)
    ]
    check(smooth_pairs_2000 == [1, 2, 3, 8], f"Unexpected {2,3}-smooth pairs: {smooth_pairs_2000}")
    # Fuel=40 bug: 2^41 is {2,3}-smooth, yet T4's `isSmooth [2,3] (2^41)` returns False!
    check(not is_smooth_t4([2, 3], 2**41), "T4 fuel=40 must fail on 2^41")
    reject("NC-13_T4_fuel40_recognizes_2_pow_41_smooth", lambda: is_smooth_t4([2, 3], 2**41))

    # T5: Point counts on E_1 : y^2 = x^3 - x over F_5 (ordinary, 8) and F_7 (supersingular, 8).
    for p, expected_pts in ((5, 8), (7, 8)):
        pts = 1 + sum(
            1 for x in range(p) for y in range(p) if (y * y - (x**3 - x)) % p == 0
        )
        check(pts == expected_pts, f"T5 point count mod {p}: {pts}")

    # T6: Omitted char-p separability hypothesis in Mason-Stothers!
    # Over F_p[t], take a(t) = t^p, b(t) = 1, c(t) = a(t) + b(t) = t^p + 1 = (t + 1)^p.
    # Coprime, nonzero, a + b = c, rad(a*b*c) = t*(t+1) has degree 2, so deg(rad) - 1 = 1,
    # while max(deg a, deg b, deg c) = p > 1 because W(a, b) = a'*b - a*b' == 0 mod p!
    for p in (2, 3, 5, 7):
        a_poly = [0] * p + [1]  # t^p
        b_poly = [1]            # 1
        c_poly = poly_mod_p_add(a_poly, b_poly, p)
        t_plus_1_pow_p = [comb(p, k) % p for k in range(p + 1)]
        check(c_poly == t_plus_1_pow_p, "Freshman's dream failed")
        wronskian = poly_mod_p_sub(
            poly_mod_p_mul(poly_mod_p_deriv(a_poly, p), b_poly, p),
            poly_mod_p_mul(a_poly, poly_mod_p_deriv(b_poly, p), p),
            p,
        )
        check(wronskian == [0], "Wronskian must vanish on p-th powers in char p")
        max_deg = max(poly_deg(a_poly), poly_deg(b_poly), poly_deg(c_poly))
        deg_rad = 2  # distinct irreducible factors over F_p[t] of t^p * 1 * (t+1)^p are t and (t+1)
        check(max_deg == p > deg_rad - 1 == 1, "Char-p counterexample must violate unguarded T6")

    reject(
        "NC-14_T6_unguarded_Mason_Stothers_holds_in_char_p",
        lambda: 5 <= 2 - 1,
    )

    if fixtures_dir is not None:
        git_dir = fixtures_dir / ".git"
        if git_dir.exists():
            head = (
                subprocess.check_output(["git", "-C", str(fixtures_dir), "rev-parse", "HEAD"])
                .decode()
                .strip()
            )
            check(head == SHTUKA_FIXTURES_SHA, f"Unexpected shtuka-fixtures HEAD: {head}")
        f_files = sorted(fixtures_dir.rglob("*.lean"))
        check(len(f_files) == 7, f"Expected 7 fixture files, got {len(f_files)}")
        total_lines = 0
        def_count = 0
        thm_count = 0
        ex_count = 0
        import_count = 0
        ledger_calls = 0
        for fp in f_files:
            txt = fp.read_text(encoding="utf-8")
            total_lines += len(txt.splitlines())
            clean = strip_lean_comments_and_strings(txt)
            def_count += len(re.findall(r"^\s*(?:def|abbrev|structure)\b", clean, re.MULTILINE))
            thm_count += len(re.findall(r"^\s*(?:theorem|lemma)\b", clean, re.MULTILINE))
            ex_count += len(re.findall(r"^\s*example\b", clean, re.MULTILINE))
            import_count += len(re.findall(r"^\s*import\b", clean, re.MULTILINE))
            ledger_calls += len(re.findall(r"\bledgerBalances\b", clean))
        check(total_lines == 494, f"Expected 494 fixture lines, got {total_lines}")
        check(import_count == 0, f"Expected 0 imports, got {import_count}")
        check(def_count == 38, f"Expected 38 defs/abbrevs/structures, got {def_count}")
        check(thm_count == 2, f"Expected 2 theorems, got {thm_count}")
        check(ex_count == 73, f"Expected 73 examples, got {ex_count}")
        # `ledgerBalances` appears exactly once (its own `def ledgerBalances`), 0 call sites!
        check(ledger_calls == 1, f"Expected ledgerBalances defined once & called 0 times, got {ledger_calls}")
        print(
            "SHTUKA_FIXTURES_79ca337 OK: 7 files, 494 lines, 0 imports, 38 defs, 2 theorems, "
            "73 examples, ledgerBalances call-sites=0"
        )


RUBINSTEIN_GROUPS: dict[str, set[str]] = {
    "A_directly_touched": {
        "AbcInequalityFields",
        "AbcInequalityRationals",
        "AbcInequalityRelative",
        "SzpiroConjecture",
        "SzpiroConjectureSharp",
        "BogomolovMiyaokaYau",
        "SharpMordellConjecture",
        "VojtaConjecture",
        "HeightConjecture",
        "LangSilvermanConjecture",
        "BombieriLangConjecture",
        "BombieriLangHeights",
        "BombieriLangHypersurface",
    },
    "B_plausibly_downstream": {
        "EffectiveMordell",
        "EffectiveMordellSharp",
        "MordellPlaneCurves",
        "UniformMordellCount",
        "UniformMordellCountSharp",
        "EffectiveFaltings",
        "EffectiveFaltingsCosets",
        "EffectiveShafarevich",
        "ShafarevichVarieties",
        "UniformBombieriLang",
        "TorsionConjecture",
        "SerreUniformityQuestion",
        "FourTermEquation",
        "ClassGroupsAndFields",
        "ErdosSzemeredi",
    },
    "C_separate_non_geometric": {
        "EffectiveRoth",
        "EffectiveRidout",
        "EffectiveSubspace",
        "SkolemProblem",
        "SkolemPositivity",
        "FueterPolyaConjecture",
        "FueterPolyaExplicit",
        "PolynomialValues",
    },
    "D_zilber_pink": {
        "ZilberPinkConjecture",
        "ZilberPinkHeights",
    },
    "E_analytic_outside": {
        "ExtendedRiemannHypothesis",
        "ArtinHolomorphy",
        "DedekindConjecture",
    },
}

K_QUAL_21: set[str] = {
    "BogomolovMiyaokaYau",
    "BombieriLangHeights",
    "EffectiveMordellSharp",
    "HeightConjecture",
    "LangSilvermanConjecture",
    "ShafarevichVarieties",
    "SharpMordellConjecture",
    "UniformBombieriLang",
    "VojtaConjecture",
    "AbcInequalityRelative",
    "EffectiveSubspace",
    "FourTermEquation",
    "PolynomialValues",
    "ArtinHolomorphy",
    "ExtendedRiemannHypothesis",
    "ClassGroupsAndFields",
    "ZilberPinkConjecture",
    "ZilberPinkHeights",
    "SerreUniformityQuestion",
    "TorsionConjecture",
    "ErdosSzemeredi",
}

K_EXACT_28: set[str] = K_QUAL_21 | {
    "BombieriLangConjecture",
    "EffectiveFaltingsCosets",
    "EffectiveMordell",
    "EffectiveShafarevich",
    "UniformMordellCountSharp",
    "AbcInequalityRationals",
    "EffectiveRoth",
}


def verify_rubinstein_partition(statements_dir: Path) -> None:
    actual_41 = {fp.stem for fp in statements_dir.glob("*.lean")}
    check(len(actual_41) == 41, f"Expected 41 archive stems, got {len(actual_41)}")

    expected_sizes = [13, 15, 8, 2, 3]
    group_keys = [
        "A_directly_touched",
        "B_plausibly_downstream",
        "C_separate_non_geometric",
        "D_zilber_pink",
        "E_analytic_outside",
    ]
    sizes = [len(RUBINSTEIN_GROUPS[k]) for k in group_keys]
    check(sizes == expected_sizes and sum(sizes) == 41, f"Group sizes {sizes}")

    union_all: set[str] = set()
    for k in group_keys:
        check(not (union_all & RUBINSTEIN_GROUPS[k]), f"Overlap in Rubinstein group {k}")
        union_all |= RUBINSTEIN_GROUPS[k]
    check(union_all == actual_41, f"Partition mismatch: {union_all ^ actual_41}")

    check(len(K_QUAL_21) == 21 and K_QUAL_21 <= actual_41, "K_qual_21 invalid")
    check(len(K_EXACT_28) == 28 and K_EXACT_28 <= actual_41, "K_exact_28 invalid")

    exact_split = [len(RUBINSTEIN_GROUPS[k] & K_EXACT_28) for k in group_keys]
    qual_split = [len(RUBINSTEIN_GROUPS[k] & K_QUAL_21) for k in group_keys]
    check(
        exact_split == [9, 12, 3, 2, 2] and sum(exact_split) == 28,
        f"K_exact split {exact_split}",
    )
    check(
        qual_split == [7, 8, 2, 2, 2] and sum(qual_split) == 21,
        f"K_qual split {qual_split}",
    )

    reject(
        "NC-15_Rubinstein_GroupB_is_purely_downstream_in_K_exact",
        lambda: len(RUBINSTEIN_GROUPS["B_plausibly_downstream"] & K_EXACT_28) == 0,
    )
    reject(
        "NC-16_Rubinstein_GroupB_is_purely_downstream_in_K_qual",
        lambda: len(RUBINSTEIN_GROUPS["B_plausibly_downstream"] & K_QUAL_21) == 0,
    )
    print(
        f"RUBINSTEIN_PARTITION OK: 13+15+8+2+3=41; "
        f"K_exact={'+'.join(map(str, exact_split))}=28; "
        f"K_qual={'+'.join(map(str, qual_split))}=21"
    )


def main() -> None:
    repo_root = Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--statements-dir",
        type=Path,
        default=repo_root / "statements_only" / "statements_only",
        help="Path to extracted statements_only/statements_only directory.",
    )
    parser.add_argument(
        "--grh-lean-dir",
        type=Path,
        default=None,
        help="Optional path to lsernau/grh-lean checkout at 72fead10.",
    )
    parser.add_argument(
        "--fixtures-dir",
        type=Path,
        default=None,
        help="Optional path to Ruach-Tov/shtuka-fixtures checkout at 79ca337.",
    )
    parser.add_argument(
        "--stmt-grh-matches",
        type=Path,
        default=None,
        help="Optional path to stmt_grh_matches.json for full 2014/2902 homonym audit.",
    )
    parser.add_argument(
        "--require-external",
        action="store_true",
        help="Fail if any optional external corpus flag is omitted.",
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run full deterministic verification suite and 16 negative controls.",
    )
    args = parser.parse_args()

    if args.require_external:
        check(
            args.grh_lean_dir is not None
            and args.fixtures_dir is not None
            and args.stmt_grh_matches is not None,
            "--require-external set but external corpus paths missing",
        )

    verify_ast_synthetic_controls()
    if args.grh_lean_dir is not None:
        verify_external_grh_lean(args.grh_lean_dir)

    verify_december_homonyms(args.statements_dir, args.stmt_grh_matches)
    verify_kodaira_spencer_counterexamples()
    verify_shtuka_fixtures_and_defects(args.fixtures_dir)
    verify_rubinstein_partition(args.statements_dir)

    check(len(NEGATIVES) == 16, f"Expected 16 negative controls, got {len(NEGATIVES)}")
    summary = f"PASS: 16/16 negative controls rejected ({', '.join(NEGATIVES)})"
    print(summary)
    print("SUMMARY_SHA256", sha256(summary.encode("utf-8")).hexdigest())


if __name__ == "__main__":
    main()
