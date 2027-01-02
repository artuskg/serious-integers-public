#!/usr/bin/env python3
"""01_closure_scan.py -- TEXT-ONLY scan for the C1 specification check.

Reads the packet and the two permitted upstream directories strictly as text.
Nothing upstream is imported, compiled or executed.

What it establishes (each as an explicit PASS/FAIL check, never a bare assert,
so the result is identical under `python3 -B` and `python3 -B -O`):

  A. Packet text: Frozen.lean has exactly the four imports CLAIM.md lists;
     Statement / Consumer / adapter have the bodies CLAIM.md describes;
     Statement is elaborated before any `open`; no elaboration-altering
     commands (set_option, notation, macro, instance, attribute, axiom, sorry)
     occur in Frozen.lean.
  B. Transitive import closure of the three non-Mathlib imports, computed from
     import lines only, (i) following every import edge and (ii) following
     only `public import` edges past the first hop.  Reports whether the
     modules CLAIM.md excludes are present.
  C. Where the names that Frozen.Statement unfolds to are declared, and
     whether each has a unique declaration site inside the closure.
  D. Marker scan of the closure with comments stripped: sorry / axiom / admit
     / native_decide / implemented_by / unsafe / opaque / extern, global
     instances of classes that could re-interpret the Statement's notation,
     and notation / macro commands touching its tokens.
"""
import os
import re
import sys

PACKET = [path withheld]
BASE = [path withheld]
GLN_ROOT = BASE + "/constantterm-gln"
OAI_ROOT = BASE + "/openai-math/lean"
GLN_PREFIX = "GaussianModel.Foundations."
OAI_PREFIX = "OAI.NumberTheory.BirchSwinnertonDyer.BSD."
GLN_ALLOWED_DIR = GLN_ROOT + "/GaussianModel/Foundations/"
OAI_ALLOWED_DIR = OAI_ROOT + "/OAI/NumberTheory/BirchSwinnertonDyer/BSD/"

FAILS = []
NOTES = []


def check(cond, label):
    """Explicit check: survives -O (unlike assert)."""
    if cond:
        print("PASS  " + label)
    else:
        print("FAIL  " + label)
        FAILS.append(label)
    return bool(cond)


def note(msg):
    print("NOTE  " + msg)
    NOTES.append(msg)


LIMITS = []


def limit(msg):
    """A coverage limit of this review (something that could not be read or decided).
    It is not a pass: it is counted and repeated in the summary."""
    print("LIMIT " + msg)
    LIMITS.append(msg)


def sha256_file(path):
    import hashlib
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_text(path):
    with open(path, "r", encoding="utf-8") as fh:
        return fh.read()


def strip_comments(src):
    """Blank out Lean comments (nested /- -/ and -- to end of line), keeping
    newlines so that line numbers are preserved.  String literals are kept."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if c == '"':
            in_str = True
            out.append(c)
            i += 1
            continue
        if c == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


IMPORT_RE = re.compile(
    r"^[ \t]*(?:(public|private)[ \t]+)?(?:(meta)[ \t]+)?import[ \t]+(?:(all)[ \t]+)?([^\s]+)[ \t]*$",
    re.M,
)
IMPORT_WORD_RE = re.compile(r"(?<![A-Za-z0-9_.'])import(?![A-Za-z0-9_.'])")


def parse_imports(stripped):
    """Return list of (module, is_public, kind_string) plus anomaly count."""
    res = []
    for m in IMPORT_RE.finditer(stripped):
        vis, meta, allkw, mod = m.group(1), m.group(2), m.group(3), m.group(4)
        kind = " ".join(x for x in [vis, meta, "import", allkw] if x)
        res.append((mod, vis == "public", kind))
    words = len(IMPORT_WORD_RE.findall(stripped))
    return res, words - len(res)


def module_path(mod):
    """Map a module name to a file path if it lies in a permitted directory.
    Returns (status, path) with status in {'gln','oai','external','outside'}."""
    if mod.startswith(GLN_PREFIX):
        return "gln", GLN_ROOT + "/" + mod.replace(".", "/") + ".lean"
    if mod.startswith(OAI_PREFIX):
        return "oai", OAI_ROOT + "/" + mod.replace(".", "/") + ".lean"
    if mod.startswith("GaussianModel") or mod.startswith("OAI"):
        return "outside", None
    return "external", None


def closure(start_mods, public_only_after_first_hop):
    seen = {}
    order = []
    external = {}
    outside = {}
    missing = []
    anomalies = []
    stack = [(m, None) for m in start_mods]
    while stack:
        mod, parent = stack.pop()
        status, path = module_path(mod)
        if status == "external":
            external.setdefault(mod, parent)
            continue
        if status == "outside":
            outside.setdefault(mod, parent)
            continue
        if mod in seen:
            continue
        if not os.path.isfile(path):
            missing.append((mod, parent))
            seen[mod] = None
            continue
        real = os.path.realpath(path)
        allowed_dir = GLN_ALLOWED_DIR if status == "gln" else OAI_ALLOWED_DIR
        if not real.startswith(os.path.realpath(allowed_dir) + os.sep):
            outside.setdefault(mod, parent)
            seen[mod] = None
            continue
        txt = read_text(path)
        stripped = strip_comments(txt)
        imps, anomaly = parse_imports(stripped)
        if anomaly != 0:
            anomalies.append((mod, anomaly))
        # a file is a Lean `module` iff its first token is the keyword `module`; in a non-module file
        # every import is re-exported (classic semantics), in a module only `public import` is.
        first_tok = stripped.split(None, 1)[0] if stripped.split() else ""
        is_module = (first_tok == "module")
        seen[mod] = {"path": path, "status": status, "text": txt, "stripped": stripped, "imports": imps,
                     "is_module": is_module, "parent": parent}
        order.append(mod)
        for (m2, is_pub, _kind) in imps:
            if public_only_after_first_hop and is_module and not is_pub:
                continue
            stack.append((m2, mod))
    return seen, order, external, outside, missing, anomalies


def chain_to(seen, outside, target):
    """one import chain (list of module names) ending at `target`, from parent pointers."""
    chain = [target]
    cur = outside.get(target) if target in outside else (seen[target]["parent"] if seen.get(target) else None)
    guard = 0
    while cur is not None and guard < 10000:
        chain.append(cur)
        cur = seen[cur]["parent"] if seen.get(cur) else None
        guard += 1
    return list(reversed(chain))


def squeeze(s):
    return re.sub(r"\s+", " ", s).strip()


def line_of(text, pos):
    """1-based line number of the first non-whitespace character at or after `pos`.
    (A regex beginning with `^\\s*` can start matching on a blank line above the declaration; comments are
    blanked to spaces, so that run can be long.  The reported line must be the declaration's own.)"""
    n = len(text)
    while pos < n and text[pos] in " \t\r\n":
        pos += 1
    return text.count("\n", 0, pos) + 1


def main():
    print("== A. packet text ==")
    frozen = read_text(PACKET + "/Frozen.lean")
    types = read_text(PACKET + "/TYPES.txt")
    claim = read_text(PACKET + "/CLAIM.md")
    fstripped = strip_comments(frozen)
    fimports, fanom = parse_imports(fstripped)
    expected_imports = [
        "Mathlib",
        "GaussianModel.Foundations.PlanarCrossing.Main",
        "OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Complete",
        "OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl",
    ]
    check([m for (m, _p, _k) in fimports] == expected_imports and fanom == 0,
          "Frozen.lean imports are exactly the four modules CLAIM.md lists, in order")
    check(all(k == "import" for (_m, _p, k) in fimports),
          "Frozen.lean uses plain `import` (no `import all`, no `meta import`)")
    check(not re.search(r"^\s*module\s*$", fstripped, re.M),
          "Frozen.lean is not itself a `module` file")
    for m in expected_imports[1:]:
        check(("`" + m + "`") in claim or m.split("BSD.")[-1] in claim or m in claim,
              "CLAIM.md names import " + m)

    sq = squeeze(fstripped)
    stmt_body = ("def Statement : Prop := GaussianFoundations.Seed.Claim → "
                 "OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ")
    cons_body = ("def Consumer : Prop := "
                 "OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ")
    adap_body = "theorem adapter : Statement → Consumer := fun h => h GaussianFoundations.Seed.claim"
    check(stmt_body in sq, "Frozen.Statement body is `Seed.Claim → HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ`")
    check(cons_body in sq, "Frozen.Consumer body is `HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ`")
    check(adap_body in sq, "Frozen.adapter is `fun h => h GaussianFoundations.Seed.claim`")
    claim_sq = squeeze(claim)
    check("`GaussianFoundations.Seed.Claim` implies "
          "`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ`" in claim_sq,
          "CLAIM.md states the same implication with the same two identifiers and arguments")
    tsq = squeeze(types)
    check("def Frozen.Statement : Prop := GaussianFoundations.Seed.Claim → "
          "OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ" in tsq,
          "TYPES.txt #print of Frozen.Statement agrees with Frozen.lean")
    check("def Frozen.Consumer : Prop := "
          "OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ" in tsq,
          "TYPES.txt #print of Frozen.Consumer agrees with Frozen.lean")
    check("def GaussianFoundations.Seed.Claim : Prop := ¬GaussianFoundations.Seed.CrossingBuilt" in tsq,
          "TYPES.txt: Seed.Claim := ¬ Seed.CrossingBuilt")
    check("fun (P K : Type) [Dist P] [Field K] => ∃ (F : TF P K), F.Modular ∧ F.dist = dist" in tsq,
          "TYPES.txt: HasFlat P K := ∃ F : TF P K, F.Modular ∧ F.dist = dist")

    # the controls CLAIM.md lists, as #check lines of TYPES.txt
    type_lines = [
        "Frozen.adapter : Frozen.Statement → Frozen.Consumer",
        "fun (h : Frozen.Statement) => h GaussianFoundations.Seed.claim",
        "Frozen.satisfier : Frozen.NontrivialCase Frozen.good ∧ Frozen.Hyp Frozen.good",
        "⟨⟨rfl, ⟨rfl, rfl⟩⟩, GaussianFoundations.Seed.claim⟩",
        "Frozen.excluded : ¬Frozen.Hyp Frozen.bad",
        "Frozen.boundary (C : ℝ) (k : ℕ) : Frozen.Fits Frozen.good 1 C k",
        "Frozen.adjacentSquare (k : ℕ) : GaussianFoundations.Seed.IsSquare (2 ^ k) 1 (2 ^ k) 1 1 1 (Frozen.bad k)",
        "Frozen.diagonalSquare (k : ℕ) : GaussianFoundations.Seed.IsSquare 1 1 1 1 (2 ^ k) (2 ^ k) (Frozen.good k)",
        "GaussianFoundations.Seed.claim : GaussianFoundations.Seed.Claim",
        "fun (D : Frozen.Demand) => ¬∀ (δ : ℝ), 0 < δ → ∀ (C : ℝ), ∀ᶠ (k : ℕ) in Filter.atTop, Frozen.Fits D δ C k",
    ]
    for tl in type_lines:
        check(squeeze(tl) in tsq, "TYPES.txt contains: " + tl[:120])
    check("sorry" not in types and "sorryAx" not in types, "TYPES.txt contains no `sorry` / `sorryAx`")
    for (needle, what) in [
            ("example : NontrivialCase bad := ⟨rfl, rfl, rfl⟩", "NontrivialCase bad (anonymous example)"),
            ("example : ¬ Hyp bad := excluded", "¬ Hyp bad re-stated (anonymous example)"),
            ("ofInt ℚ (crossing 2) ∈ nearSpan ℚ (1 / 2) S", "concrete boundary instance k=1, C=1, tolerance 1/2"),
            ("example : Consumer ↔ Dim.Allowed (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) := "
             "(Dim.allowed_iff _).symm", "Consumer ↔ Dim.Allowed dist on EuclideanSpace ℝ (Fin 2)"),
    ]:
        check(squeeze(needle) in sq, "Frozen.lean carries: " + what)

    pos_stmt = fstripped.find("def Statement")
    pos_cons = fstripped.find("def Consumer")
    pos_open = [m.start() for m in re.finditer(r"^\s*open\b", fstripped, re.M)]
    check(pos_stmt >= 0 and pos_cons >= 0 and all(p > pos_cons for p in pos_open),
          "Statement and Consumer are elaborated before every `open` in Frozen.lean "
          "(no scoped notation/instances can reach them)")
    ns_before = re.findall(r"^\s*(namespace|section|variable|universe|open|set_option|local|scoped)\b.*$",
                           fstripped[:pos_stmt], re.M)
    lines_before = [squeeze(l) for l in fstripped[:pos_stmt].splitlines() if squeeze(l)]
    check(lines_before == ["import " + m for m in expected_imports] + ["namespace Frozen"],
          "The only commands before `def Statement` are the four imports and `namespace Frozen`")
    del ns_before
    bad_cmds = {}
    for kw in ["sorry", "axiom", "admit", "native_decide", "unsafe", "opaque", "implemented_by",
               "set_option", "notation", "macro", "syntax", "infix", "infixl", "infixr", "prefix",
               "postfix", "instance", "attribute", "variable", "universe", "local", "scoped",
               "elab", "run_cmd", "initialize", "extern", "partial", "noncomputable"]:
        cnt = len(re.findall(r"(?<![A-Za-z0-9_.'])" + re.escape(kw) + r"(?![A-Za-z0-9_'])", fstripped))
        if cnt:
            bad_cmds[kw] = cnt
    check(bad_cmds == {}, "Frozen.lean contains none of: sorry/axiom/admit/native_decide/unsafe/opaque/"
          "set_option/notation/macro/syntax/instance/attribute/variable/local/scoped  (found: %r)" % (bad_cmds,))

    print()
    print("== B. import closure (text) ==")
    starts = expected_imports[1:]
    seen_all, order_all, ext_all, outside_all, missing_all, anom_all = closure(starts, False)
    seen_pub, order_pub, ext_pub, outside_pub, missing_pub, anom_pub = closure(starts, True)
    gln_all = [m for m in order_all if seen_all[m]["status"] == "gln"]
    oai_all = [m for m in order_all if seen_all[m]["status"] == "oai"]
    gln_pub = [m for m in order_pub if seen_pub[m]["status"] == "gln"]
    oai_pub = [m for m in order_pub if seen_pub[m]["status"] == "oai"]
    print("full closure (every import edge):      GaussianModel.Foundations files = %d, OAI...BSD files = %d"
          % (len(gln_all), len(oai_all)))
    print("public closure (public edges past hop1): GaussianModel.Foundations files = %d, OAI...BSD files = %d"
          % (len(gln_pub), len(oai_pub)))
    check(len(missing_all) == 0, "every in-scope module of the full closure exists as a file (missing: %r)"
          % (missing_all[:5],))
    check(len(anom_all) == 0, "every `import` token in the closure was parsed as an import line (anomalies: %r)"
          % (anom_all[:5],))
    # Modules of the closure that live outside the two directories this reviewer may read.  They are
    # NOT read.  This is a coverage limit of the review (reported as LIMIT, never silently dropped);
    # the checks below bound what the unread modules could change.
    unread = sorted(outside_all)
    if unread:
        limit("%d closure module(s) lie outside the two permitted directories and were NOT read: %r"
              % (len(unread), unread))
    importers_out = {}
    for m in order_all:
        for (m2, _p, k) in seen_all[m]["imports"]:
            if m2 in outside_all:
                importers_out.setdefault(m2, []).append("%s [%s]" % (m.replace(OAI_PREFIX, "BSD:"), k))
    for u in unread:
        print("  unread %s is imported by: %s" % (u, "; ".join(sorted(importers_out.get(u, [])))))
        ch = chain_to(seen_all, outside_all, u)
        print("    one import chain: Frozen -> " + " -> ".join(c.replace(OAI_PREFIX, "BSD:") for c in ch))
        print("    in public closure: %s" % (u in outside_pub))
    n_mod_gln = sum(1 for m in gln_all if seen_all[m]["is_module"])
    n_mod_oai = sum(1 for m in oai_all if seen_all[m]["is_module"])
    print("  `module` files: GaussianModel %d of %d ; OAI...BSD %d of %d"
          % (n_mod_gln, len(gln_all), n_mod_oai, len(oai_all)))
    for label, mod in [("Seed.Claim / Seed.CrossingBuilt (PlanarCrossing.Defs)", GLN_PREFIX + "PlanarCrossing.Defs"),
                       ("Seed.claim (PlanarCrossing.Main)", GLN_PREFIX + "PlanarCrossing.Main"),
                       ("HasFlat / TF.Modular / Ten.Supplies (Flat.LiftDefs)", OAI_PREFIX + "Flat.LiftDefs"),
                       ("TF / TF.dist (Flat.TF)", OAI_PREFIX + "Flat.TF"),
                       ("Ten / Box / Ten.wire (Flat.TensorDefs)", OAI_PREFIX + "Flat.TensorDefs"),
                       ("Dim.allowed_iff (Flat.Dim.Accessor)", OAI_PREFIX + "Flat.Dim.Accessor"),
                       ("Dim.Allowed / euclid (Flat.Dim.Approx)", OAI_PREFIX + "Flat.Dim.Approx")]:
        check(mod in seen_pub and seen_pub[mod] is not None,
              "declaring module of %s is in the PUBLIC closure of Frozen.lean" % label)

    def outside_of(start):
        _s, _o, _e, out, _m, _a = closure([start], False)
        return set(out), set(_s)

    probes = [
        ("GLN PlanarCrossing.Main", GLN_PREFIX + "PlanarCrossing.Main"),
        ("BSD Flat.LiftDefs (declares HasFlat, TF.Modular, Ten.Supplies)", OAI_PREFIX + "Flat.LiftDefs"),
        ("BSD Flat.Lift.Complete", OAI_PREFIX + "Flat.Lift.Complete"),
        ("BSD Flat.Dim.Approx (declares Allowed, euclid, Plane)", OAI_PREFIX + "Flat.Dim.Approx"),
        ("BSD Flat.Dim.Plane.Plane (declares Plane.E, emb, dist_emb)", OAI_PREFIX + "Flat.Dim.Plane.Plane"),
        ("BSD Flat.Dim.GeomImpl", OAI_PREFIX + "Flat.Dim.GeomImpl"),
        ("BSD Flat.Dim.Close (excluded by CLAIM.md)", OAI_PREFIX + "Flat.Dim.Close"),
        ("BSD Flat.Dim.DimFinal (excluded by CLAIM.md)", OAI_PREFIX + "Flat.Dim.DimFinal"),
    ]
    probe_out = {}
    probe_seen = {}
    for (label, mod) in probes:
        o, s = outside_of(mod)
        probe_out[mod] = o
        probe_seen[mod] = s
        print("  closure(%s): %d readable files, unread modules reached: %r" % (label, len(s), sorted(o)))
    check(probe_out[GLN_PREFIX + "PlanarCrossing.Main"] == set(),
          "closure of GaussianModel.Foundations.PlanarCrossing.Main is entirely inside the permitted directory "
          "(every file behind Seed.Claim / Seed.claim was read)")
    check(probe_out[OAI_PREFIX + "Flat.LiftDefs"] == set(),
          "closure of BSD.Flat.LiftDefs is entirely inside the permitted directory "
          "(HasFlat, TF, TF.Modular, Ten.Supplies are elaborated in a fully-read environment)")
    check(probe_out[OAI_PREFIX + "Flat.Lift.Complete"] == set(),
          "closure of BSD.Flat.Lift.Complete is entirely inside the permitted directory")
    print("  unread modules already present when Plane.dist_emb / Plane.symm_dist were elaborated: %r ; not yet: %r"
          % (sorted(set(unread) & probe_out[OAI_PREFIX + "Flat.Dim.Plane.Plane"]),
             sorted(set(unread) - probe_out[OAI_PREFIX + "Flat.Dim.Plane.Plane"])))
    check(set(unread) <= probe_out[OAI_PREFIX + "Flat.Dim.GeomImpl"],
          "every unread module is in the closure of BSD.Flat.Dim.GeomImpl (so all of them were present when "
          "GeomImpl.all_flats : ... HasFlat (EuclideanSpace ℝ (Fin n)) ℚ was elaborated and proved through "
          "Plane.emb.symm / Plane.symm_dist)")
    extra = set(seen_all) - probe_seen[OAI_PREFIX + "Flat.Dim.GeomImpl"]
    extra_bad = [m for m in extra if seen_all[m] is None]
    print("  closure(Frozen) minus closure(GeomImpl): %d modules, all read as text: %s"
          % (len(extra), extra_bad == []))
    check(extra_bad == [] and
          probe_out[OAI_PREFIX + "Flat.Lift.Complete"] == set() and
          probe_out[GLN_PREFIX + "PlanarCrossing.Main"] == set(),
          "everything Frozen.lean imports beyond closure(GeomImpl) is a file that was read "
          "(so any instance Frozen sees and GeomImpl does not is covered by the instance scan below)")
    by_ns = {}
    for m in order_all:
        if m.startswith(GLN_PREFIX):
            key = "GaussianModel.Foundations." + m[len(GLN_PREFIX):].split(".")[0]
        else:
            key = "OAI...BSD." + m[len(OAI_PREFIX):].split(".")[0]
        by_ns[key] = by_ns.get(key, 0) + 1
    print("  read closure files by top namespace: %r" % (sorted(by_ns.items()),))
    check(set(k for k in by_ns if k.startswith("GaussianModel")) == {"GaussianModel.Foundations.PlanarCrossing"},
          "every GaussianModel closure file is under GaussianModel.Foundations.PlanarCrossing")
    check(set(unread) <= probe_out[OAI_PREFIX + "Flat.Dim.DimFinal"],
          "every unread module is in the closure of BSD.Flat.Dim.DimFinal "
          "(import acyclicity => no unread module can import DimFinal / final_hasFlat)")
    check(set(unread) <= probe_out[OAI_PREFIX + "Flat.Dim.Close"],
          "every unread module is in the closure of BSD.Flat.Dim.Close "
          "(import acyclicity => no unread module can import Dim.Close)")
    ext_tops = sorted(set(m.split(".")[0] for m in ext_all))
    print("external (not followed) import roots in full closure: %r" % (ext_tops,))
    check(set(ext_tops) <= {"Mathlib", "Batteries", "Lean", "Std", "Init", "Aesop", "Qq", "ProofWidgets",
                            "Plausible", "LeanSearchClient", "ImportGraph"},
          "all not-followed imports are Lean core / Mathlib-ecosystem roots (no third project module)")
    cross_gln_to_oai = [m for m in gln_all for (m2, _p, _k) in seen_all[m]["imports"] if m2.startswith("OAI")]
    cross_oai_to_gln = [m for m in oai_all for (m2, _p, _k) in seen_all[m]["imports"]
                        if m2.startswith("GaussianModel")]
    check(cross_gln_to_oai == [] and cross_oai_to_gln == [],
          "the two upstream projects do not import each other inside the closure")

    watch = {
        "Dim.Close": OAI_PREFIX + "Flat.Dim.Close",
        "Dim.DimFinal": OAI_PREFIX + "Flat.Dim.DimFinal",
        "Dim.BridgeFinal": OAI_PREFIX + "Flat.Dim.BridgeFinal",
        "Flat.Euclidean": OAI_PREFIX + "Flat.Euclidean",
    }
    for label, mod in watch.items():
        st, p = module_path(mod)
        exists = p is not None and os.path.isfile(p)
        print("watch %-16s exists_upstream=%s in_full_closure=%s in_public_closure=%s"
              % (label, exists, mod in seen_all, mod in seen_pub))
    check(watch["Dim.Close"] not in seen_all, "BSD.Flat.Dim.Close is NOT in the full import closure")
    check(watch["Dim.DimFinal"] not in seen_all, "BSD.Flat.Dim.DimFinal is NOT in the full import closure")
    check(watch["Flat.Euclidean"] not in seen_all, "BSD.Flat.Euclidean is NOT in the full import closure")

    importers = {}
    for m in order_all:
        for (m2, _p, k) in seen_all[m]["imports"]:
            importers.setdefault(m2, []).append((m, k))
    for label in ["Dim.Close", "Dim.DimFinal"]:
        mod = watch[label]
        print("closure files importing %s: %r" % (label, importers.get(mod, [])))

    print()
    print("== C. declaration sites of the names the Statement unfolds to ==")
    decl_specs = [
        ("gln", r"^\s*def\s+Claim\b", "Seed.Claim", 1),
        ("gln", r"^\s*def\s+CrossingBuilt\b", "Seed.CrossingBuilt", 1),
        ("gln", r"^\s*def\s+IsThin\b", "Seed.IsThin", 1),
        ("gln", r"^\s*def\s+IsSquare\b", "Seed.IsSquare", 1),
        ("gln", r"^\s*def\s+crossing\b", "Seed.crossing", 1),
        ("gln", r"^\s*def\s+ofInt\b", "Seed.ofInt", 1),
        ("gln", r"^\s*def\s+nearSpan\b", "Seed.nearSpan", 1),
        ("gln", r"^\s*def\s+Near\b", "Seed.Near", 1),
        ("gln", r"^\s*theorem\s+claim\b", "Seed.claim", 1),
        ("oai", r"^\s*def\s+HasFlat\b", "Flat.HasFlat", 1),
        ("oai", r"^\s*structure\s+TF\b(?!\.)", "Flat.TF", 1),
        ("oai", r"^\s*structure\s+TF\.Modular\b", "Flat.TF.Modular", 1),
        ("oai", r"^\s*def\s+Ten\.Supplies\b", "Flat.Ten.Supplies", 1),
        ("oai", r"^\s*structure\s+Ten\b(?!\.)", "Flat.Ten", 1),
        ("oai", r"^\s*structure\s+Box\b(?!\.)", "Flat.Box", 1),
        ("oai", r"^\s*structure\s+LogVal\b", "Flat.LogVal", 1),
        ("oai", r"^\s*(?:public\s+)?def\s+Allowed\b", "Dim.Allowed", 1),
        ("oai", r"^\s*(?:public\s+)?theorem\s+allowed_iff\b", "Dim.allowed_iff", 1),
        ("oai", r"^\s*structure\s+Step\b", "Dim.Step", 1),
        ("oai", r"^\s*def\s+euclid\b", "Dim.euclid", 1),
        ("oai", r"^\s*structure\s+Format\b", "H.Format", None),
        ("oai", r"final_hasFlat", "mention of final_hasFlat", 0),
    ]
    for (side, pat, label, want) in decl_specs:
        rx = re.compile(pat, re.M)
        hits = []
        for m in order_all:
            info = seen_all[m]
            if info["status"] != side:
                continue
            for mm in rx.finditer(info["stripped"]):
                line = line_of(info["stripped"], mm.start())
                hits.append("%s:%d" % (m.replace(GLN_PREFIX, "GLN:").replace(OAI_PREFIX, "BSD:"), line))
        print("%-26s %d site(s): %s" % (label, len(hits), ", ".join(hits[:8])))
        if want is not None:
            check(len(hits) == want, "closure has exactly %d declaration site(s) for %s" % (want, label))

    # --- verbatim source text of the definitions the Statement unfolds to (whitespace-squeezed) ---
    print()
    print("-- verbatim upstream definition text (whitespace-squeezed), with file hashes --")
    src_files = {
        "GLN Defs": GLN_ROOT + "/GaussianModel/Foundations/PlanarCrossing/Defs.lean",
        "GLN Main": GLN_ROOT + "/GaussianModel/Foundations/PlanarCrossing/Main.lean",
        "BSD LiftDefs": OAI_ALLOWED_DIR + "Flat/LiftDefs.lean",
        "BSD TF": OAI_ALLOWED_DIR + "Flat/TF.lean",
        "BSD TensorDefs": OAI_ALLOWED_DIR + "Flat/TensorDefs.lean",
        "BSD Gate": OAI_ALLOWED_DIR + "Flat/Gate.lean",
        "BSD HFormat": OAI_ALLOWED_DIR + "H/HFormat.lean",
        "BSD Modular": OAI_ALLOWED_DIR + "Flat/Modular.lean",
        "BSD Lift.Complete": OAI_ALLOWED_DIR + "Flat/Lift/Complete.lean",
        "BSD Dim.Approx": OAI_ALLOWED_DIR + "Flat/Dim/Approx.lean",
        "BSD Dim.Accessor": OAI_ALLOWED_DIR + "Flat/Dim/Accessor.lean",
        "BSD Dim.Plane": OAI_ALLOWED_DIR + "Flat/Dim/Plane/Plane.lean",
        "BSD Dim.GeomImpl": OAI_ALLOWED_DIR + "Flat/Dim/GeomImpl.lean",
    }
    src_sq = {}
    for label, p in src_files.items():
        src_sq[label] = squeeze(strip_comments(read_text(p)))
        print("  sha256 %s  %s" % (sha256_file(p), p.replace(BASE, "<external>")))
    verbatim = [
        ("GLN Defs", "def ofInt (K : Type*) [IntCast K] (Z : ι → ℤ) : ι → K := fun i => Z i"),
        ("GLN Defs", "def Near (ε : ℝ) (𝓕 : Finset (ι → ℤ)) (v : ι → ℝ) : Prop := "
                     "∃ u ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set (ι → ℤ))), ∀ i, |v i - u i| ≤ ε"),
        ("GLN Defs", "def nearSpan (K : Type*) [Field K] (ε : ℝ) (𝓕 : Finset (ι → ℤ)) : Submodule K (ι → K) := "
                     "Submodule.span K (ofInt K '' {Z | Near ε 𝓕 (ofInt ℝ Z)})"),
        ("GLN Defs", "def crossing (N : ℕ) (x : Fin 4 → Fin N) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0"),
        ("GLN Defs", "def IsSquare {N : ℕ} (ab bc cd da ac bd : ℕ) (F : (Fin 4 → Fin N) → ℤ) : Prop := "
                     "∃ (A : Fin N → Fin da → Fin ab → Fin ac → Bool) (B : Fin N → Fin ab → Fin bc → Fin bd → Bool) "
                     "(C : Fin N → Fin bc → Fin cd → Fin ac → Bool) (D : Fin N → Fin cd → Fin da → Fin bd → Bool), "
                     "∀ x, F x = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, "
                     "if A (x 0) l i p ∧ B (x 1) i j q ∧ C (x 2) j k p ∧ D (x 3) k l q then 1 else 0"),
        ("GLN Defs", "def IsThin (δ : ℝ) (k : ℕ) (F : (Fin 4 → Fin (2 ^ k)) → ℤ) : Prop := "
                     "∃ (θ : ℝ) (ab bc cd da ac bd : ℕ), 0 ≤ θ ∧ θ ≤ 1 ∧ IsSquare ab bc cd da ac bd F ∧ "
                     "(ab : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧ (cd : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧ "
                     "(bc : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧ (da : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧ "
                     "(ac : ℝ) ≤ 2 ^ (δ * k) ∧ (bd : ℝ) ≤ 2 ^ (δ * k)"),
        ("GLN Defs", "def CrossingBuilt : Prop := ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, "
                     "∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ), (𝓕.card : ℝ) ≤ 2 ^ (δ * k) ∧ "
                     "(∀ F ∈ 𝓕, IsThin δ k F) ∧ ofInt ℚ (crossing (2 ^ k)) ∈ nearSpan ℚ (2 ^ (-(C * k))) 𝓕"),
        ("GLN Defs", "def Claim : Prop := ¬ CrossingBuilt"),
        ("GLN Main", "theorem claim : Claim :="),
        ("BSD LiftDefs", "def HasFlat (P K : Type) [Dist P] [Field K] : Prop := ∃ F : TF P K, F.Modular ∧ F.dist = dist"),
        ("BSD LiftDefs", "structure TF.Modular (F : TF P K) : Prop where triv : F.Triv "
                         "mono {x t : Ten P K} : x.Supplies t → F t ≤ F x"),
        ("BSD LiftDefs", "def Ten.Supplies (x t : Ten P K) : Prop := (t.NZ → x.NZ) ∧ ∀ c : ℝ, 1 < c → ∀ e : ℝ, 0 < e → "
                         "∀ᶠ N : ℕ in atTop, ∀ n ≤ N, Lift.Approx (x^n) (t^n) (c^N) (e^N)"),
        ("BSD LiftDefs", "def Approx (x t : Ten P K) (D r : ℝ) : Prop := ∀ s : K, Combo (Term x t.toBox) D r (s • t.val)"),
        ("BSD LiftDefs", "def Term (x : Ten P K) (b : Box P) (u : b.I → K) : Prop := "
                         "∃ (k : Ker x.toBox b K) (s : K), k.Digital ∧ u = s • k.act x.val"),
        ("BSD LiftDefs", "def Combo {I : Type} (S : (I → K) → Prop) (D r : ℝ) (u : I → K) : Prop := "
                         "∃ (J : Type) (_ : Fintype J) (f : J → I → K), (Fintype.card J : ℝ) ≤ D ∧ (∀ j, S (f j)) ∧ "
                         "Torus r (u - ∑ j, f j)"),
        ("BSD LiftDefs", "def Torus {I : Type} (r : ℝ) (u : I → K) : Prop := ∃ v, Whole (u - v) ∧ Small r v"),
        ("BSD LiftDefs", "def Small {I : Type} (r : ℝ) (u : I → K) : Prop := ∀ i (σ : K →+* ℂ), ‖σ (u i)‖ ≤ r"),
        ("BSD LiftDefs", "def Whole {I : Type} (u : I → K) : Prop := ∀ i, IsIntegral ℤ (u i)"),
        ("BSD TF", "def real (F : TF P K) (t : Ten P K) : ℝ := (F t).unbotD 0"),
        ("BSD TF", "def dist (F : TF P K) (p q : P) : ℝ := F.real (Ten.wire K p q Bool) / Real.log 2"),
        ("BSD TF", "def Triv (F : TF P K) : Prop := F.logVal = LogVal.trivial K"),
        ("BSD TF", "structure TF (P K : Type) [Field K] where toFun : Ten P K → WithBot ℝ logVal : LogVal K "
                   "ne_bot_iff (t) : toFun t ≠ ⊥ ↔ t.NZ scalar (x) : toFun (Ten.scalar x) = logVal x "
                   "mul (t u) : toFun (t * u) = toFun t + toFun u"),
        ("BSD TensorDefs", "((Box.leg p I).prod (Box.leg q I)).tensor fun x => if x.1 = x.2 then 1 else 0"),
        ("BSD Gate", "def digital (K : Type) [Field K] : Gate K where has x := x = 0 ∨ x = 1 ∨ x = -1"),
        ("BSD Dim.Approx", "abbrev Plane (k : ℕ) := Fin k → ℝ"),
        ("BSD Dim.Approx", "def euclid (x y : Plane k) : ℝ := Real.sqrt (∑ i, (x i - y i)^2)"),
        ("BSD Dim.Approx", "public def Allowed {P : Type} (d : P → P → ℝ) : Prop := ∃ F : TF P ℚ, F.Modular ∧ F.dist = d"),
        ("BSD Dim.Approx", "structure Step (k : ℕ) : Prop where pos : 1 ≤ k yes : Allowed (@euclid k) "
                           "no : ¬ Allowed (@euclid (k+1))"),
        ("BSD Dim.Accessor", "public theorem allowed_iff {P : Type} (d : P → P → ℝ) : "
                             "Allowed d ↔ ∃ F : TF P ℚ, F.Modular ∧ F.dist = d := by rfl"),
        ("BSD Dim.Plane", "abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)"),
        ("BSD Dim.Plane", "def emb : Plane k ≃ₗ[ℝ] E k := (WithLp.linearEquiv 2 ℝ (Plane k)).symm"),
        ("BSD Dim.Plane", "@[simp] theorem dist_emb (x y : Plane k) : dist (emb x) (emb y) = euclid x y := by"),
        ("BSD Dim.Plane", "@[simp] theorem symm_dist (x y : E k) : euclid (emb.symm x) (emb.symm y) = dist x y := by"),
        ("BSD Dim.GeomImpl", "theorem all_flats (seed : ∃ F : TF Bool ℚ, F.Modular ∧ F.dist true false = 1) "
                             "(h : ∀ k, ¬ Step k) (n : ℕ) : HasFlat (EuclideanSpace ℝ (Fin n)) ℚ := by"),
        # the proof of all_flats ends by transporting `Allowed (@euclid n)` along Plane.emb.symm, so the
        # `dist` of EuclideanSpace ℝ (Fin n) in its statement is the one Plane.symm_dist equates with the
        # explicit formula sqrt(sum (x i - y i)^2)
        ("BSD Dim.GeomImpl", "have g : Allowed (@euclid n) := by"),
        ("BSD Dim.GeomImpl", "apply (allowed_iff _).mp simpa using pull g Plane.emb.symm"),
    ]
    for (label, frag) in verbatim:
        check(squeeze(frag) in src_sq[label], "%s contains verbatim: %s" % (label, squeeze(frag)[:110]))

    # Frozen's Fits/Hyp are the upstream CrossingBuilt/Claim with crossing (2^k) abstracted to D k:
    fits_m = re.search(r"def Fits \(D : Demand\) \(δ C : ℝ\) \(k : ℕ\) : Prop :=(.*?)def Hyp", sq)
    hyp_m = re.search(r"def Hyp \(D : Demand\) : Prop :=(.*?)example", sq)
    ok_fh = bool(fits_m) and bool(hyp_m)
    if ok_fh:
        fits_body = squeeze(fits_m.group(1))
        hyp_body = squeeze(hyp_m.group(1))
        inlined = hyp_body.replace("Fits D δ C k", fits_body)
        inlined = inlined.replace("∃ S :", "∃ 𝓕 :").replace("(S.card : ℝ)", "(𝓕.card : ℝ)")
        inlined = inlined.replace("∀ F ∈ S,", "∀ F ∈ 𝓕,").replace(") S", ") 𝓕").replace("(D k)", "(crossing (2 ^ k))")
        upstream_built = re.search(r"def CrossingBuilt : Prop := (.*?) def Claim", src_sq["GLN Defs"])
        want = "¬ " + (upstream_built.group(1) if upstream_built else "<missing>")
        print("  Frozen Hyp with Fits inlined and D k := crossing (2 ^ k):")
        print("    " + inlined)
        print("  upstream ¬ CrossingBuilt body:")
        print("    " + want)
        check(inlined == want,
              "Frozen `Hyp` (with `Fits` inlined, D k := crossing (2 ^ k), S renamed 𝓕) is token-for-token the "
              "upstream `¬ CrossingBuilt`")
    else:
        check(False, "could locate Fits / Hyp in Frozen.lean")
    check("example : Hyp good = GaussianFoundations.Seed.Claim := rfl" in sq,
          "Frozen.lean carries `example : Hyp good = Seed.Claim := rfl`")
    check("example : Statement = (Hyp good → Consumer) := rfl" in sq,
          "Frozen.lean carries `example : Statement = (Hyp good → Consumer) := rfl`")

    # every closure line that states something about HasFlat / Allowed euclid (to eyeball for an
    # unconditional proof of the consequent sitting in scope under another name)
    print()
    print("-- closure lines mentioning HasFlat (comments stripped) --")
    hasflat_lines = 0
    for m in order_all:
        info = seen_all[m]
        if info["status"] != "oai":
            continue
        for ln, line in enumerate(info["stripped"].splitlines(), 1):
            if "HasFlat" in line:
                hasflat_lines += 1
                print("  %s:%d: %s" % (m.replace(OAI_PREFIX, "BSD:"), ln, squeeze(line)[:200]))
    print("HasFlat lines in closure: %d" % hasflat_lines)
    check(hasflat_lines == 4,
          "the only closure lines mentioning HasFlat are its definition, HasFlat.pull (2 lines) and the "
          "conditional GeomImpl.all_flats -- no unconditional proof of the consequent in the read closure")
    print("-- closure declaration heads mentioning Allowed / Step / euclid as a conclusion or hypothesis --")
    decl_head = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+)*"
                           r"(theorem|lemma|def|abbrev|structure|instance|example)\b", re.M)
    allowed_rows = []
    for m in order_all:
        info = seen_all[m]
        if info["status"] != "oai":
            continue
        text = info["stripped"]
        starts_ = [mm.start() for mm in decl_head.finditer(text)]
        for idx, st in enumerate(starts_):
            en = starts_[idx + 1] if idx + 1 < len(starts_) else len(text)
            block = text[st:en]
            head = re.split(r":=|\bwhere\b", block, maxsplit=1)[0]
            if re.search(r"\bAllowed\b|\bStep\b", head):
                line = line_of(text, st)
                allowed_rows.append("%s:%d: %s" % (m.replace(OAI_PREFIX, "BSD:"), line, squeeze(head)[:260]))
    for row in allowed_rows:
        print("  " + row)
    print("declaration heads mentioning Allowed/Step: %d" % len(allowed_rows))

    print()
    print("== D. marker scan of the full closure (comments stripped) ==")
    marker_res = {
        "sorry": r"(?<![A-Za-z0-9_.'])sorry(?![A-Za-z0-9_'])",
        "admit": r"(?<![A-Za-z0-9_.'])admit(?![A-Za-z0-9_'])",
        "axiom": r"^\s*(?:private\s+|protected\s+|public\s+)?axiom\b",
        "native_decide": r"native_decide",
        "implemented_by": r"implemented_by",
        "extern": r"@\[\s*extern",
        "unsafe": r"^\s*(?:private\s+|public\s+)?unsafe\b",
        "opaque": r"^\s*(?:private\s+|protected\s+|public\s+)?opaque\b",
        "ofReduceBool": r"ofReduceBool|reduceBool|trustCompiler",
    }
    totals = {"gln": {}, "oai": {}}
    examples = {}
    for m in order_all:
        info = seen_all[m]
        for key, pat in marker_res.items():
            hs = list(re.finditer(pat, info["stripped"], re.M))
            if hs:
                totals[info["status"]][key] = totals[info["status"]].get(key, 0) + len(hs)
                for mm in hs[:3]:
                    line = line_of(info["stripped"], mm.start())
                    examples.setdefault(key, []).append("%s:%d" % (m, line))
    for side in ["gln", "oai"]:
        print("marker totals %s: %r" % (side, totals[side]))
    for key in sorted(examples):
        print("  %s examples: %s" % (key, "; ".join(examples[key][:10])))
    for key in ["sorry", "admit", "axiom", "native_decide", "implemented_by", "extern", "unsafe", "opaque",
                "ofReduceBool"]:
        tot = totals["gln"].get(key, 0) + totals["oai"].get(key, 0)
        check(tot == 0, "closure source text has no `%s` (count %d)" % (key, tot))

    # options and tactics that could bypass or weaken kernel checking upstream
    opt_census = {"gln": {}, "oai": {}}
    for m in order_all:
        info = seen_all[m]
        for mm in re.finditer(r"(?<![A-Za-z0-9_.'])set_option\s+([A-Za-z0-9_.]+)\s+([^\s]+)", info["stripped"]):
            key = mm.group(1) + " " + mm.group(2)
            opt_census[info["status"]][key] = opt_census[info["status"]].get(key, 0) + 1
    for side in ["gln", "oai"]:
        print("set_option census %s: %r" % (side, sorted(opt_census[side].items())))
    all_opts = set(k.split()[0] for side in opt_census for k in opt_census[side])
    danger = sorted(o for o in all_opts if o.startswith("debug.") or "skipKernel" in o or o.startswith("trust")
                    or o in ("autoImplicit", "relaxedAutoImplicit", "sorryAx", "warningAsError"))
    check(danger == [],
          "no upstream `set_option` of the debug.* / skipKernelTC / trust* / autoImplicit family in the closure "
          "(found: %r)" % (danger,))
    bypass = {}
    for m in order_all:
        info = seen_all[m]
        for key, pat in {"bv_decide": r"\bbv_decide\b", "decide +native": r"decide\s*\+native",
                         "decide +kernel": r"decide\s*\+kernel", "csimp": r"@\[\s*csimp",
                         "run_cmd/elab/initialize": r"^\s*(run_cmd|run_meta|initialize|builtin_initialize)\b"}.items():
            c = len(re.findall(pat, info["stripped"], re.M))
            if c:
                bypass[key] = bypass.get(key, 0) + c
    print("compiler-trusting tactic / meta-command census: %r" % (bypass,))
    check(bypass.get("bv_decide", 0) == 0 and bypass.get("decide +native", 0) == 0
          and bypass.get("run_cmd/elab/initialize", 0) == 0,
          "closure source text uses no bv_decide, no `decide +native`, no run_cmd / initialize (nothing that adds "
          "Lean.ofReduceBool or mutates the environment outside declarations)")

    # global instances that could re-interpret tokens of the Statement / hypothesis
    print()
    print("-- instance declarations whose head mentions a notation-bearing class --")
    inst_rx = re.compile(
        r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*((?:local|scoped|private|protected|public|noncomputable|unsafe)[ \t]+)*"
        r"instance\b[^\n]*", re.M)
    susp = re.compile(
        r"\b(Dist|PseudoMetricSpace|MetricSpace|EMetricSpace|Norm|NormedAddCommGroup|SeminormedAddCommGroup|"
        r"InnerProductSpace|Inner|EuclideanSpace|PiLp|WithLp|HPow|Pow|NatCast|IntCast|RatCast|OfNat|OfScientific|"
        r"LE|LT|Preorder|PartialOrder|LinearOrder|Field|DivisionRing|CommRing|Ring|Semiring|Neg|HMul|Mul|HAdd|Add|"
        r"HSub|Sub|Membership|SetLike|Module|SMul|HSMul|Zero|One|Abs|Lattice|Filter|Top|Bot|Fintype|Finite|"
        r"DecidableEq|Decidable|Coe|CoeTC|CoeOut|CoeHead|CoeTail|CoeFun|CoeSort|CoeDep|NeZero|Inhabited|Nonempty)\b")
    inst_rows = []
    inst_count = {"gln": 0, "oai": 0}
    for m in order_all:
        info = seen_all[m]
        for mm in inst_rx.finditer(info["stripped"]):
            inst_count[info["status"]] += 1
            head = squeeze(mm.group(0))
            scoped = bool(re.search(r"\b(local|scoped)\b", head.split("instance")[0]))
            if susp.search(head):
                line = line_of(info["stripped"], mm.start())
                inst_rows.append((info["status"], m, line, scoped, head))
    print("instance commands in closure: gln=%d oai=%d ; with a watched class in the head: %d"
          % (inst_count["gln"], inst_count["oai"], len(inst_rows)))
    for (side, m, line, scoped, head) in inst_rows:
        print("  [%s]%s %s:%d: %s" % (side, " (local/scoped)" if scoped else "",
                                     m.replace(GLN_PREFIX, "GLN:").replace(OAI_PREFIX, "BSD:"), line, head[:210]))

    # Instances that could apply to the carrier types of the Statement.  An instance `C T ...` can only
    # be selected for the Statement's terms if its PRINCIPAL type argument T (the first explicit argument
    # of the class: the carrier of Dist/LE/Field/..., the BASE of Pow/HPow, the scalar-acted type of
    # SMul's second argument is irrelevant here) is one of ℝ, ℚ, ℕ, ℤ, Fin _, a function type,
    # EuclideanSpace / PiLp / WithLp, or a bare type variable.
    arith = (r"Dist|PseudoMetricSpace|MetricSpace|EMetricSpace|Norm|NormedAddCommGroup|SeminormedAddCommGroup|"
             r"Inner|InnerProductSpace|HPow|Pow|NatCast|IntCast|RatCast|OfNat|OfScientific|LE|LT|Preorder|"
             r"PartialOrder|LinearOrder|Field|DivisionRing|CommRing|Ring|Semiring|Neg|HMul|Mul|HAdd|Add|HSub|Sub|"
             r"Zero|One|Abs|Lattice")
    head_rx = re.compile(r":\s*(" + arith + r")\s+(\([^()]*(?:\([^()]*\)[^()]*)*\)|[^\s()]+)")
    numeric_principal = re.compile(
        r"^\(?\s*(ℝ|ℚ|ℕ|ℤ|Real|Rat|Nat|Int|EuclideanSpace\b.*|PiLp\b.*|WithLp\b.*|Fin\b.*|.*→.*)\s*\)?$")
    bare_var = re.compile(r"^[A-Za-zα-ωΑ-Ω𝕜][A-Za-z0-9_']*$")
    declared_types = set()
    for m in order_all:
        for mm in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+|noncomputable\s+)*"
                              r"(?:structure|inductive|class|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_.']*)",
                              seen_all[m]["stripped"], re.M):
            declared_types.add(mm.group(1).split(".")[-1])
    risky = []
    reviewed = []
    for (side, m, line, scoped, head) in inst_rows:
        if scoped:
            continue
        concl = re.split(r":=|\bwhere\b", head)[0]
        mm = head_rx.search(concl)
        if not mm:
            continue
        cls, principal = mm.group(1), mm.group(2).strip()
        inner = principal.strip("()").strip()
        first_tok = inner.split()[0] if inner.split() else inner
        if numeric_principal.match(principal):
            risky.append((side, m, line, head, cls, principal))
        elif bare_var.match(principal) and principal not in declared_types and len(principal) <= 2:
            risky.append((side, m, line, head, cls, principal))
        else:
            reviewed.append((side, m, line, cls, principal, first_tok))
    print("non-scoped arithmetic/order/metric instances, by principal (first) type argument:")
    for (side, m, line, cls, principal, first_tok) in reviewed:
        print("  ok   [%s] %s:%d: %s on %s  (principal head `%s` is an upstream-declared type: %s)"
              % (side, m.replace(GLN_PREFIX, "GLN:").replace(OAI_PREFIX, "BSD:"), line, cls, principal,
                 first_tok, first_tok in declared_types))
    for (side, m, line, head, cls, principal) in risky:
        print("  RISK [%s] %s:%d: %s on %s :: %s" % (side, m, line, cls, principal, head[:200]))
    check(len(risky) == 0,
          "no global upstream instance of an arithmetic/order/metric class whose principal type is ℝ, ℚ, ℕ, ℤ, "
          "Fin _, a function type, EuclideanSpace, PiLp, WithLp or a bare type variable "
          "(nothing in the read files can re-interpret `dist`, `^`, `≤`, casts in the Statement)")
    check(all(ft in declared_types for (_s, _m, _l, _c, _p, ft) in reviewed),
          "every other arithmetic/order/metric instance in the read files is on a type declared upstream "
          "(Box, Ten, Ker, Stock, Zoom, Pre, UL, ...), never on a Mathlib carrier")

    # Class-agnostic pass over EVERY instance command of the read closure (not only the watched classes):
    # an instance of any class -- e.g. NormedField, LinearOrderedField, NormedRing, which would reach
    # `Field ℚ` or `Dist (EuclideanSpace ..)` through parent projections -- can only apply to the
    # Statement's carriers if its principal type is one of those carriers or a bare type variable.
    #
    # Rule used.  An instance `C a1 .. an` can be selected for a term of the Statement only if EVERY explicit
    # argument unifies with a Mathlib/core type occurring there.  So an instance one of whose arguments is
    # headed by an upstream-declared type constant (Box, Ten, Ker, Gate, Zoom, UL, ...) cannot apply,
    # whatever its class.  What remains is classified by where the class is declared:
    #   - a class declared in the read files can reach a Mathlib class only through an `extends` parent;
    #   - a Mathlib/core class on Mathlib-only arguments is a FLAG (fails the check);
    #   - a class NOT declared in the read files (so: in an unread module) on Mathlib-only arguments is a
    #     REVIEW row: its body is inspected and the unread declaration is reported as a coverage limit.
    print()
    print("-- every instance command in the read closure, class-agnostic --")
    OPENERS, CLOSERS = "([{⟨⦃", ")]}⟩⦄"

    def top_cut(s):
        """index of the first depth-0 `:=` or depth-0 keyword `where` (len(s) if none)"""
        depth = 0
        n = len(s)
        i = 0
        while i < n:
            ch = s[i]
            if ch in OPENERS:
                depth += 1
            elif ch in CLOSERS:
                depth -= 1
            elif depth == 0:
                if s.startswith(":=", i):
                    return i
                if s.startswith("where", i):
                    before = s[i - 1] if i > 0 else " "
                    after = s[i + 5] if i + 5 < n else " "
                    if not (before.isalnum() or before in "_.'") and not (after.isalnum() or after in "_.'"):
                        return i
            i += 1
        return n

    def last_top_colon(s):
        depth = 0
        cut = -1
        for idx, ch in enumerate(s):
            if ch in OPENERS:
                depth += 1
            elif ch in CLOSERS:
                depth -= 1
            elif ch == ":" and depth == 0 and s[idx:idx + 2] != ":=":
                cut = idx
        return cut

    def split_top(s):
        out, cur, depth = [], "", 0
        for ch in s:
            if ch in OPENERS:
                depth += 1
            elif ch in CLOSERS:
                depth -= 1
            if ch.isspace() and depth == 0:
                if cur:
                    out.append(cur)
                    cur = ""
            else:
                cur += ch
        if cur:
            out.append(cur)
        return out

    def strip_parens(s):
        s = s.strip()
        while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
            depth = 0
            whole = True
            for idx, ch in enumerate(s):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and idx != len(s) - 1:
                        whole = False
                        break
            if not whole:
                break
            s = s[1:-1].strip()
        return s

    binder_rx = re.compile(r"[\[{(⦃]\s*([^:\[\]{}()⦃⦄,]+?)\s*:(?!=)")

    def binder_names(text):
        names = set()
        for bm in binder_rx.finditer(text):
            for nm in bm.group(1).split():
                names.add(nm)
        return names

    var_cmd_rx = re.compile(r"^[ \t]*variable\b[^\n]*(?:\n[ \t]+[^\n]*)*", re.M)
    file_vars = {}
    for m in order_all:
        vs = set()
        for vm in var_cmd_rx.finditer(seen_all[m]["stripped"]):
            vs |= binder_names(vm.group(0))
        file_vars[m] = vs

    CARRIERS = {"ℝ", "ℚ", "ℕ", "ℤ", "ℂ", "Real", "Rat", "Nat", "Int", "Bool", "Prop", "EuclideanSpace", "PiLp",
                "WithLp", "Fin", "Set", "Finset", "WithBot", "WithTop", "Option", "List", "Multiset", "BitVec",
                "Unit", "PUnit", "Empty", "Sum", "Prod", "Sigma", "Subtype"}

    def classify_arg(a, vars_here):
        """kind in {'upstream','var','term','carrier','compound','subtype-of-*','lib'} and a display head"""
        s = strip_parens(a)
        if s.startswith("{") and "//" in s:
            sm = re.match(r"^\{\s*[^:{}]+:\s*(.+?)\s*//", s)
            if sm:
                k, h = classify_arg(sm.group(1), vars_here)
                return ("upstream" if k == "upstream" else "subtype-of-" + k), "{_ : %s // _}" % h
        if last_top_colon(s) >= 0:
            return "term", s
        toks = split_top(s)
        if not toks:
            return "lib", s
        if any(t in ("→", "×", "⊕", "≃", "→+", "→*") for t in toks):
            return "compound", s
        h = toks[0].lstrip("@")
        base = h.split(".")[0]
        last = h.split(".")[-1]
        if "." not in h and h in vars_here:
            return "var", h
        if "." in h and base in vars_here:
            return ("upstream" if last in declared_types else "lib"), h
        if h in CARRIERS:
            return "carrier", h
        if last in declared_types:
            return "upstream", h
        if len(h) <= 2:
            return "var", h
        return "lib", h

    # classes declared in the read files (class commands, and structures given the `class` attribute)
    class_decl_rx = re.compile(
        r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:public|private|protected|noncomputable)[ \t]+)*"
        r"class[ \t]+(?:abbrev[ \t]+|inductive[ \t]+)?([A-Za-z_][A-Za-z0-9_.']*)", re.M)
    attr_class_rx = re.compile(r"^[ \t]*attribute[ \t]*\[[^\]]*\bclass\b[^\]]*\][ \t]+([^\n]+)", re.M)
    at_class_rx = re.compile(r"@\[[^\]]*\bclass\b[^\]]*\]\s*(?:structure|inductive|def)[ \t]+([A-Za-z_][A-Za-z0-9_.']*)")
    read_classes = {}
    for m in order_all:
        st_txt = seen_all[m]["stripped"]
        for cm in class_decl_rx.finditer(st_txt):
            seg = st_txt[cm.start():cm.start() + 1500]
            head = squeeze(seg[:top_cut(seg)])
            em = re.search(r"\bextends\b(.*)$", head)
            line = line_of(st_txt, cm.start())
            read_classes[cm.group(1).split(".")[-1]] = (m, line, head, squeeze(em.group(1)) if em else "")
        for cm in attr_class_rx.finditer(st_txt):
            line = line_of(st_txt, cm.start())
            for nm in cm.group(1).split():
                read_classes.setdefault(nm.split(".")[-1], (m, line, "attribute [class] " + nm, ""))
        for cm in at_class_rx.finditer(st_txt):
            line = line_of(st_txt, cm.start())
            read_classes.setdefault(cm.group(1).split(".")[-1], (m, line, "@[class] " + cm.group(1), ""))
    print("classes declared in the read closure: %d" % len(read_classes))
    with_ext = []
    for nm in sorted(read_classes):
        (m, line, head, ext) = read_classes[nm]
        print("  class %-12s %s:%d: %s" % (nm, m.replace(GLN_PREFIX, "GLN:").replace(OAI_PREFIX, "BSD:"), line,
                                         head[:150]))
        if ext:
            with_ext.append((nm, ext))
    check(with_ext == [],
          "no class declared in the read closure has an `extends` clause (so none of them carries a parent "
          "projection instance into a Mathlib class such as Dist, MetricSpace, Field, LE)  found: %r" % (with_ext,))

    LIB_CLASSES = {"CoeFun", "CoeSort", "Coe", "CoeOut", "CoeHead", "CoeTail", "CoeTC", "CoeDep",
                   "TopologicalSpace", "T2Space", "CompactSpace", "CompleteSpace", "ContinuousAdd",
                   "Mul", "Pow", "SMul", "Zero", "One", "Add", "LE", "LT", "Preorder", "Top", "Bot", "Membership",
                   "Finite", "Fintype", "Nonempty", "Subsingleton", "Inhabited", "DecidableEq", "Decidable",
                   "CommMonoidWithZero", "CommSemiring", "MetricSpace", "PseudoMetricSpace"}
    all_inst = []
    for m in order_all:
        info = seen_all[m]
        for mm in inst_rx.finditer(info["stripped"]):
            st = mm.start()
            seg = info["stripped"][st:st + 1500]
            cut = top_cut(seg)
            head_full = squeeze(seg[:cut])
            body = seg[cut:]
            line = line_of(info["stripped"], st)
            scoped = bool(re.search(r"\b(local|scoped)\b", head_full.split("instance")[0]))
            all_inst.append((info["status"], m, line, scoped, head_full, body))
    flagged = []
    unparsed = []
    review = []
    unread_rows = []
    verdict_count = {}
    for (side, m, line, scoped, head_full, body) in all_inst:
        where = "%s:%d" % (m.replace(GLN_PREFIX, "GLN:").replace(OAI_PREFIX, "BSD:"), line)
        cpos = last_top_colon(head_full)
        toks = split_top(head_full[cpos + 1:].strip()) if cpos >= 0 else []
        if not toks or not re.match(r"^@?[A-Za-z_][A-Za-z0-9_.']*$", toks[0]):
            unparsed.append((side, m, line, head_full))
            print("  ?        [%s] %s: %s" % (side, where, head_full[:170]))
            continue
        cls = toks[0].lstrip("@")
        args = toks[1:]
        vars_here = file_vars[m] | binder_names(head_full[:cpos])
        kinds = [classify_arg(a, vars_here) for a in args]
        has_up = any(k == "upstream" for (k, _h) in kinds)
        cls_last = cls.split(".")[-1]
        if cls_last in read_classes:
            origin = "class declared in the read files"
        elif cls_last in LIB_CLASSES:
            origin = "Mathlib/core class"
        else:
            origin = "class NOT declared in the read files"
        if scoped:
            verdict = "scoped"
        elif has_up:
            verdict = "ok"
        elif origin == "class declared in the read files":
            verdict = "ok-own"
        elif origin == "Mathlib/core class":
            verdict = "FLAG"
            flagged.append((side, m, line, cls, args))
        else:
            verdict = "REVIEW"
            review.append((side, m, line, cls, args, head_full, body))
        if origin == "class NOT declared in the read files":
            unread_rows.append((side, m, line, cls, args, head_full, body, verdict))
        verdict_count[verdict] = verdict_count.get(verdict, 0) + 1
        print("  %-8s [%s] %s: %s %s   <%s; args: %s>"
              % (verdict, side, where, cls, " ".join(args)[:70], origin,
                 ", ".join("%s=%s" % (k, h[:28]) for (k, h) in kinds) or "none"))
    print("instance commands: %d ; verdicts: %r ; unparsed heads: %d"
          % (len(all_inst), dict(sorted(verdict_count.items())), len(unparsed)))
    print("  legend: ok = some explicit argument is headed by an upstream-declared type, so the instance cannot")
    print("          apply to a Mathlib carrier; ok-own = instance of a class declared in the read files (no")
    print("          `extends`); scoped = local/scoped, and the Statement precedes every `open` of Frozen.lean;")
    print("          FLAG = Mathlib/core class on Mathlib-only arguments; REVIEW = class declared in an unread")
    print("          module, on arguments that are not upstream-headed.")
    check(len(all_inst) == inst_count["gln"] + inst_count["oai"] and len(unparsed) == 0,
          "all %d instance commands of the read closure were parsed (class and every explicit argument)"
          % len(all_inst))
    check(flagged == [],
          "no global upstream instance of a Mathlib/core class (ANY class) has only Mathlib-typed arguments "
          "(ℝ, ℚ, ℕ, ℤ, Fin _, function/product types, EuclideanSpace/PiLp/WithLp, bare type variables): "
          "every such instance has an argument headed by an upstream-declared type")

    # REVIEW rows: instances of classes declared in unread modules, on bare variables / subtypes of variables
    METRIC_FIELDS = {"dist", "edist", "nndist", "norm", "inner", "toDist", "toEDist", "toNorm", "toInner",
                     "toPseudoMetricSpace", "toMetricSpace", "toPseudoEMetricSpace", "toEMetricSpace",
                     "toUniformSpace", "toBornology", "toNormedAddCommGroup", "toSeminormedAddCommGroup"}
    all_unread_cls = sorted({cls.split(".")[-1] for (_s, _m, _l, cls, _a, _h, _b, _v) in unread_rows})
    print("classes used in instance heads but declared neither in the read files nor in the Mathlib/core "
          "list: %r  (%d instance commands)" % (all_unread_cls, len(unread_rows)))
    unread_ok = True
    seen_fields = set()
    for (side, m, line, cls, args, head_full, body, verdict) in unread_rows:
        blk = body.split("\n\n", 1)[0]
        fields = re.findall(r"^  ([A-Za-z_][A-Za-z0-9_']*)\b[^\n]*?:=", blk, re.M)
        uses_with = bool(re.search(r"\bwith\b", blk.split(":=", 1)[0])) or bool(re.search(r"\{[^{}]*\bwith\b", blk))
        bad = sorted(set(fields) & METRIC_FIELDS)
        seen_fields |= set(fields)
        prio = re.search(r"\(\s*priority\s*:=\s*([^()]*)\)", head_full)
        print("  %-6s %s:%d: `%s`%s" % (verdict, m.replace(GLN_PREFIX, "GLN:").replace(OAI_PREFIX, "BSD:"), line,
                                       head_full[:150], "  [priority %s]" % prio.group(1).strip() if prio else ""))
        print("         fields supplied: %r ; metric-data fields among them: %r ; `with`-inheritance: %s"
              % (fields, bad, uses_with))
        if bad or uses_with or not fields:
            unread_ok = False
    check(unread_ok and seen_fields <= {"exists_strong", "exists_mix", "dist_mix_mix_le"},
          "every instance of a class declared in an unread module (%d instance commands) supplies only the "
          "fields exists_strong / exists_mix / dist_mix_mix_le and inherits from no constructed structure: none "
          "of them constructs a `dist`, a norm or an inner product  (fields seen: %r)"
          % (len(unread_rows), sorted(seen_fields)))
    check(sorted({(m.replace(OAI_PREFIX, "BSD:"), cls) for (_s, m, _l, cls, _a, _h, _b) in review})
          == [("BSD:CAT.Convex", "Busemann"), ("BSD:CAT.Convex", "CAT0"), ("BSD:CAT.Hilbert", "CAT0")],
          "the REVIEW instances are exactly: Busemann ↥s and CAT0 ↥s (BSD.CAT.Convex), CAT0 E (BSD.CAT.Hilbert)")
    # metric instances on the carriers of those class instances are declared separately, by a Mathlib class
    sep_metric = sorted({(m.replace(OAI_PREFIX, "BSD:"), c, " ".join(a))
                         for (_s, m, _l, _sc, h, _b) in all_inst
                         for (c, a) in [((split_top(h[last_top_colon(h) + 1:].strip()) or ["?"])[0],
                                         (split_top(h[last_top_colon(h) + 1:].strip()) or ["?"])[1:])]
                         if c in ("MetricSpace", "PseudoMetricSpace")})
    print("  Mathlib metric instances declared in the read closure: %r" % (sep_metric,))
    check(sep_metric == [("BSD:CAT.UL", "MetricSpace", "(UL l o)"), ("BSD:CAT.UL", "PseudoMetricSpace", "(Pre l o)"),
                         ("BSD:CAT.ULCAT", "MetricSpace", "(Zoom r X)")],
          "the only metric structures constructed in the read closure are MetricSpace (UL l o), "
          "PseudoMetricSpace (Pre l o), MetricSpace (Zoom r X): each on an upstream type, each by a Mathlib class")
    if all_unread_cls:
        limit("the classes %s are used by %d instance commands in the read closure but are declared in modules "
              "that could not be read (%s); whether they bundle a metric as a parent structure is therefore not "
              "read from their declarations.  Text evidence against it (checked above): every one of those "
              "instance commands supplies only the fields %s, and the metrics of the carriers Zoom and UL are "
              "constructed by separate MetricSpace instances."
              % (", ".join(all_unread_cls), len(unread_rows), ", ".join(sorted(outside_all)),
                 " / ".join(sorted(seen_fields))))

    # other commands that create or alter instances / unification
    print("-- other instance-producing or resolution-altering commands in the read closure --")
    other_rx = [
        ("attribute [instance]", re.compile(r"^[ \t]*attribute[ \t]*\[[^\]]*\binstance\b[^\]]*\][^\n]*", re.M)),
        ("@[instance] def", re.compile(r"^[ \t]*@\[[^\]]*\binstance\b[^\]]*\][^\n]*", re.M)),
        ("deriving instance", re.compile(r"^[ \t]*deriving[ \t]+instance\b[^\n]*", re.M)),
        ("default_instance", re.compile(r"^[^\n]*\bdefault_instance\b[^\n]*", re.M)),
        ("unif_hint", re.compile(r"^[^\n]*\bunif_hint\b[^\n]*", re.M)),
        ("attribute [reducible/irreducible/semireducible]",
         re.compile(r"^[ \t]*attribute[ \t]*\[[^\]]*\b(?:reducible|irreducible|semireducible)\b[^\]]*\][^\n]*", re.M)),
        ("class abbrev", re.compile(r"^[ \t]*class[ \t]+abbrev\b[^\n]*", re.M)),
    ]
    other_hits = {}
    for (nm, rx) in other_rx:
        other_hits[nm] = []
        for m in order_all:
            st_txt = seen_all[m]["stripped"]
            for om in rx.finditer(st_txt):
                other_hits[nm].append((m, line_of(st_txt, om.start()), squeeze(om.group(0))))
        print("  %-48s %d" % (nm, len(other_hits[nm])))
        for (m, line, txt) in other_hits[nm]:
            print("      %s:%d: %s" % (m.replace(GLN_PREFIX, "GLN:").replace(OAI_PREFIX, "BSD:"), line, txt[:170]))
    check(all(len(other_hits[nm]) == 0 for nm in ("@[instance] def", "deriving instance", "default_instance",
                                                  "unif_hint", "class abbrev")),
          "the read closure contains no `@[instance]` definition, no `deriving instance`, no "
          "`default_instance`, no `unif_hint` and no `class abbrev`")
    # `attribute [instance] S.f`: accepted only when f is an instance-implicit field `[f : C T]` of an
    # upstream structure S and T is a `Type` field of S, i.e. the instance is `C s.T` on a projection of S.
    attr_inst_ok = True
    for (m, line, txt) in other_hits["attribute [instance]"]:
        st_txt = seen_all[m]["stripped"]
        am = re.match(r"^attribute\s*\[\s*instance\s*\]\s+(.+)$", txt)
        targets = am.group(1).split() if am else []
        if not targets:
            attr_inst_ok = False
            print("      UNPARSED attribute command: %s" % txt[:160])
        for tg in targets:
            parts = tg.split(".")
            desc = None
            if len(parts) >= 2:
                sname, fld = parts[-2], parts[-1]
                sm = re.search(r"^[ \t]*structure[ \t]+" + re.escape(sname) + r"\b[^\n]*\n", st_txt, re.M)
                if sm:
                    blk_lines = []
                    for ln in st_txt[sm.end():].split("\n"):
                        if ln.strip() == "" or ln[:1] in (" ", "\t"):
                            blk_lines.append(ln)
                        else:
                            break
                    blk = "\n".join(blk_lines)
                    fm = re.search(r"\[\s*" + re.escape(fld) + r"\s*:\s*([A-Za-z_][A-Za-z0-9_.']*)\s+"
                                   r"([A-Za-z_][A-Za-z0-9_']*)\s*\]", blk)
                    if fm and re.search(r"^[ \t]+" + re.escape(fm.group(2)) + r"[ \t]*:[ \t]*Type\b", blk, re.M) \
                            and fm.group(1) in ("Finite", "Fintype", "Nonempty", "DecidableEq", "Inhabited"):
                        desc = "%s.%s : (s : %s ..) → %s s.%s" % (sname, fld, sname, fm.group(1), fm.group(2))
            if desc is None:
                attr_inst_ok = False
                print("      NOT of the accepted form: %s (%s:%d)" % (tg, m, line))
            else:
                print("      accepted: %s   [%s:%d]" % (desc, m.replace(GLN_PREFIX, "GLN:").replace(OAI_PREFIX, "BSD:"),
                                                      line))
    check(attr_inst_ok,
          "every `attribute [instance]` command in the read closure promotes an instance-implicit field "
          "`[f : Finite/Fintype T]` of an upstream structure, i.e. an instance on a projection `s.T` of that "
          "structure (it cannot apply to ℝ, ℚ, ℕ, ℤ, Fin _, function types or EuclideanSpace)")
    red_hits = other_hits["attribute [reducible/irreducible/semireducible]"]
    check(all(re.match(r"^attribute\s*\[\s*local\b", txt) for (_m, _l, txt) in red_hits),
          "every reducibility attribute command in the read closure is `local` (%d found; it ends with its own "
          "section/file and cannot change how Frozen.lean unfolds anything)" % len(red_hits))
    # completeness of the instance census: every occurrence of the keyword `instance` is accounted for
    accounted = 0
    leftover = []
    for m in order_all:
        st_txt = seen_all[m]["stripped"]
        spans = [(x.start(), x.end()) for x in inst_rx.finditer(st_txt)]
        spans += [(x.start(), x.end()) for x in other_rx[0][1].finditer(st_txt)]
        for km in re.finditer(r"(?<![A-Za-z0-9_.'])instance(?![A-Za-z0-9_'])", st_txt):
            if any(a <= km.start() < b for (a, b) in spans):
                accounted += 1
            else:
                ls = st_txt.rfind("\n", 0, km.start()) + 1
                le = st_txt.find("\n", km.start())
                leftover.append((m, line_of(st_txt, km.start()), squeeze(st_txt[ls:le if le >= 0 else None])))
    print("  occurrences of the keyword `instance` in the read closure: %d accounted for, %d other"
          % (accounted, len(leftover)))
    for (m, line, txt) in leftover:
        print("      other: %s:%d: %s" % (m.replace(GLN_PREFIX, "GLN:").replace(OAI_PREFIX, "BSD:"), line, txt[:170]))
    check(leftover == [],
          "every occurrence of the keyword `instance` in the read closure lies in an instance command or an "
          "`attribute [instance]` command listed above (no instance declaration escaped the census)")
    deriv = []
    for m in order_all:
        st_txt = seen_all[m]["stripped"]
        for dm in re.finditer(r"^[ \t]*deriving[ \t]+(?!instance\b)([^\n]+)", st_txt, re.M):
            deriv.append((m, line_of(st_txt, dm.start()), squeeze(dm.group(1))))
    handlers = sorted({h.strip() for (_m, _l, t) in deriv for h in t.split(",")})
    print("  `deriving` clauses on upstream-declared types: %d ; handlers: %r" % (len(deriv), handlers))
    check(all(h in ("DecidableEq", "Fintype", "Repr", "Inhabited", "BEq", "Hashable", "Ord", "Nonempty")
              for h in handlers),
          "every `deriving` clause in the read closure derives a structural class for the type being declared "
          "(an upstream type), nothing arithmetic or metric")

    # the three metric instances found are on wrapper types: confirm these are structures / plain defs,
    # not reducible abbreviations of an arbitrary type (which could let them fire on EuclideanSpace)
    wrap_specs = [("Zoom", OAI_PREFIX + "CAT.ULCAT", r"^\s*structure\s+Zoom\b"),
                  ("Pre", OAI_PREFIX + "CAT.UL", r"^\s*structure\s+Pre\b"),
                  ("UL", OAI_PREFIX + "CAT.UL", r"^\s*def\s+UL\b(?!\.)")]
    for (nm, mod, pat) in wrap_specs:
        info = seen_all.get(mod)
        ok = bool(info) and bool(re.search(pat, info["stripped"], re.M))
        red = bool(info) and bool(re.search(r"(abbrev\s+" + nm + r"\b|reducible[^\n]*\b" + nm + r"\b)",
                                            info["stripped"]))
        check(ok and not red,
              "metric-instance carrier `%s` is declared as a structure / plain def in %s (not an abbrev, "
              "not marked reducible)" % (nm, mod.replace(OAI_PREFIX, "BSD:")))

    # a bare-variable Dist-like instance (`instance [..] : Dist P`) would also apply to EuclideanSpace
    generic = []
    for (side, m, line, scoped, head) in inst_rows:
        if scoped:
            continue
        concl = re.split(r":=|\bwhere\b", head)[0]
        mm = re.search(r":\s*(Dist|PseudoMetricSpace|MetricSpace|Norm|NormedAddCommGroup|Field)\s+([A-Za-zα-ωΑ-Ω]\w*)\s*$",
                       concl)
        if mm:
            generic.append((side, m, line, head))
    print("non-scoped Dist/Metric/Norm/Field instances on a bare type variable: %d" % len(generic))
    for (side, m, line, head) in generic:
        print("  RISK? [%s] %s:%d: %s" % (side, m, line, head[:210]))
    check(len(generic) == 0, "no global upstream Dist/Metric/Norm/Field instance on a bare type variable")

    print()
    print("-- notation / macro / syntax commands in the closure --")
    nota_rx = re.compile(
        r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*((?:local|scoped|private|protected|public)[ \t]+)*"
        r"(notation3?|infixl?|infixr|infix|prefix|postfix|macro_rules|macro|syntax|elab_rules|elab|"
        r"binder_predicate|declare_syntax_cat|open\s+Lean)\b[^\n]*", re.M)
    stmt_tokens = ["ℝ", "ℚ", "ℕ", "ℤ", "→", "¬", "∀ᶠ", "∃", "∀", "^", "≤", "∈", "∧", "*", "-", "∑", "|",
                   "Fin", "EuclideanSpace", "dist", "↑", "if", "then", "else", "=", "<", "2", "1", "0"]
    nota_rows = []
    nota_count = {"gln": 0, "oai": 0}
    for m in order_all:
        info = seen_all[m]
        for mm in nota_rx.finditer(info["stripped"]):
            nota_count[info["status"]] += 1
            head = squeeze(mm.group(0))
            line = line_of(info["stripped"], mm.start())
            scoped = bool(re.search(r"^(?:@\[[^\]]*\]\s*)*(local|scoped)\b", head))
            quoted = re.findall(r'"([^"]*)"', head)
            touches = sorted(set(t for t in stmt_tokens for q in quoted if q.strip() == t))
            nota_rows.append((info["status"], m, line, scoped, touches, head))
    print("notation-like commands in closure: gln=%d oai=%d" % (nota_count["gln"], nota_count["oai"]))
    for (side, m, line, scoped, touches, head) in nota_rows:
        print("  [%s]%s%s %s:%d: %s" % (side, " (local/scoped)" if scoped else "",
                                       " TOUCHES=%r" % (touches,) if touches else "",
                                       m.replace(GLN_PREFIX, "GLN:").replace(OAI_PREFIX, "BSD:"), line, head[:200]))
    clobber = [(s, m, l, h) for (s, m, l, sc, t, h) in nota_rows if t and not sc]
    check(len(clobber) == 0,
          "no global upstream notation whose token is exactly one of the Statement/hypothesis tokens (found: %r)"
          % ([(m, l) for (_s, m, l, _h) in clobber][:6],))

    frozen_ns = []
    for m in order_all:
        info = seen_all[m]
        for mm in re.finditer(r"(?<![A-Za-z0-9_.'])Frozen(?![A-Za-z0-9_'])", info["stripped"]):
            line = line_of(info["stripped"], mm.start())
            frozen_ns.append("%s:%d" % (m, line))
    check(frozen_ns == [], "no upstream closure file mentions a `Frozen` namespace (no name shadowing possible): %r"
          % (frozen_ns[:5],))
    shadow = []
    for m in order_all:
        info = seen_all[m]
        for mm in re.finditer(r"^\s*(?:def|abbrev|structure|class|inductive|notation|instance)\s+"
                              r"(?:[A-Za-z0-9_.]*\.)?(EuclideanSpace|Real|Rat|Fin)\b", info["stripped"], re.M):
            line = line_of(info["stripped"], mm.start())
            shadow.append("%s:%d" % (m, line))
    check(shadow == [], "no upstream closure declaration named EuclideanSpace / Real / Rat / Fin: %r" % (shadow[:5],))

    print()
    print("== summary ==")
    print("checks failed: %d" % len(FAILS))
    for f in FAILS:
        print("  FAILED: " + f)
    print("coverage limits: %d" % len(LIMITS))
    for lim in LIMITS:
        print("  LIMIT: " + lim)
    print("python optimize flag (sys.flags.optimize) = %d ; dont_write_bytecode = %d"
          % (sys.flags.optimize, sys.flags.dont_write_bytecode))
    if FAILS:
        print("RESULT: FAIL")
        sys.exit(1)
    if LIMITS:
        print("RESULT: PASS (all checks) WITH %d COVERAGE LIMIT(S) -- see LIMIT lines" % len(LIMITS))
    else:
        print("RESULT: PASS")
    sys.exit(0)


if __name__ == "__main__":
    main()
