#!/usr/bin/env python3
"""verify_spec.py -- text and finite-model checks for packet [packet id withheld] (claim C1).

Usage:  python3 -I verify_spec.py <packet_dir>

Read-only on <packet_dir>; writes nothing; prints a log on stdout.
Every check is explicit: the first failed check prints "EXPLICIT FAILURE" on
stderr and the process exits with status 1.  No Lean/Lake is run and no packet
file is executed: packet files are read as text only, and the Lean definitions
are transliterated into Python and exercised on finite models.
"""

import hashlib
import itertools
import os
import random
import re
import sys
import time
import unicodedata
from fractions import Fraction
from math import comb

T0 = time.time()
NCHECK = 0
random.seed(20261231)


def check(name, cond, detail=""):
    global NCHECK
    NCHECK += 1
    line = "[%s] %s" % ("PASS" if cond else "FAIL", name)
    if detail:
        line += " :: " + str(detail)
    print(line, flush=True)
    if not cond:
        sys.stderr.write("EXPLICIT FAILURE: %s :: %s\n" % (name, detail))
        sys.stderr.flush()
        sys.exit(1)


def section(title):
    print("\n=== %s === (t=%.1fs)" % (title, time.time() - T0), flush=True)


# --------------------------------------------------------------------------
# Fields
# --------------------------------------------------------------------------
class GFp:
    def __init__(self, p):
        self.p = p
        self.name = "GF(%d)" % p
        self.zero = 0
        self.one = 1

    def add(self, a, b):
        return (a + b) % self.p

    def sub(self, a, b):
        return (a - b) % self.p

    def mul(self, a, b):
        return (a * b) % self.p

    def inv(self, a):
        if a % self.p == 0:
            raise ZeroDivisionError
        return pow(a, self.p - 2, self.p)

    def elements(self):
        return list(range(self.p))

    def of_int(self, n):
        return n % self.p

    def rand(self):
        return random.randrange(self.p)


class GF4c:
    """GF(4) = GF(2)[w]/(w^2+w+1); 0,1,2,3 encode 0,1,w,w+1."""
    name = "GF(4)"
    zero = 0
    one = 1
    _MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    _INV = (None, 1, 3, 2)

    def add(self, a, b):
        return a ^ b

    def sub(self, a, b):
        return a ^ b

    def mul(self, a, b):
        return self._MUL[a][b]

    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError
        return self._INV[a]

    def elements(self):
        return [0, 1, 2, 3]

    def of_int(self, n):
        return n & 1

    def rand(self):
        return random.randrange(4)


class QQc:
    name = "QQ"
    zero = Fraction(0)
    one = Fraction(1)

    def add(self, a, b):
        return a + b

    def sub(self, a, b):
        return a - b

    def mul(self, a, b):
        return a * b

    def inv(self, a):
        return 1 / a

    def of_int(self, n):
        return Fraction(n)

    def rand(self):
        return Fraction(random.randint(-2, 2))


class ZZc:
    """The ring of integers (only ring operations are used)."""
    name = "ZZ"
    zero = 0
    one = 1

    def add(self, a, b):
        return a + b

    def sub(self, a, b):
        return a - b

    def mul(self, a, b):
        return a * b

    def of_int(self, n):
        return n


F2, F3, F5, F7 = GFp(2), GFp(3), GFp(5), GFp(7)
F4 = GF4c()
QQ = QQc()
ZZ = ZZc()


# --------------------------------------------------------------------------
# Linear algebra
# --------------------------------------------------------------------------
def rank(F, M):
    """Rank of a list-of-rows matrix over the field F (forward elimination)."""
    M = [list(r) for r in M]
    nrows = len(M)
    if nrows == 0:
        return 0
    ncols = len(M[0])
    z = F.zero
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, nrows):
            if M[r][c] != z:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        prow = M[rk]
        inv = F.inv(prow[c])
        for r in range(rk + 1, nrows):
            row = M[r]
            if row[c] != z:
                f = F.mul(row[c], inv)
                M[r] = [F.sub(x, F.mul(f, y)) for x, y in zip(row, prow)]
        rk += 1
        if rk == nrows:
            break
    return rk


def rank_modp(M, p):
    """Fast rank over GF(p) for integer rows already reduced mod p."""
    M = [list(r) for r in M]
    n = len(M)
    if n == 0:
        return 0
    ncols = len(M[0])
    rk = 0
    for c in range(ncols):
        piv = -1
        for r in range(rk, n):
            if M[r][c]:
                piv = r
                break
        if piv < 0:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        prow = M[rk]
        inv = pow(prow[c], p - 2, p)
        for r in range(rk + 1, n):
            row = M[r]
            f = (row[c] * inv) % p
            if f:
                M[r] = [(x - f * y) % p for x, y in zip(row, prow)]
        rk += 1
        if rk == n:
            break
    return rk


def rank_gf2(rows):
    """Rank over GF(2) of rows given as integer bit masks."""
    basis = {}
    rk = 0
    for v in rows:
        while v:
            h = v.bit_length()
            bv = basis.get(h)
            if bv is None:
                basis[h] = v
                rk += 1
                break
            v ^= bv
    return rk


def mat_inv(F, A):
    n = len(A)
    M = [list(A[i]) + [F.one if i == j else F.zero for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if M[r][c] != F.zero:
                piv = r
                break
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        inv = F.inv(M[c][c])
        M[c] = [F.mul(inv, x) for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != F.zero:
                f = M[r][c]
                M[r] = [F.sub(x, F.mul(f, y)) for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


def transpose(A):
    return [list(col) for col in zip(*A)]


def mat_mul(F, A, B):
    n, k, mm = len(A), len(B), len(B[0]) if B else 0
    out = []
    for i in range(n):
        row = []
        for j in range(mm):
            acc = F.zero
            for t in range(k):
                acc = F.add(acc, F.mul(A[i][t], B[t][j]))
            row.append(acc)
        out.append(row)
    return out


# --------------------------------------------------------------------------
# Transliteration of the Frozen.lean definitions
# --------------------------------------------------------------------------
def idx(m):
    """Fin m x Fin m, in a fixed order."""
    return [(i, j) for i in range(m) for j in range(m)]


def as_rows(m, T):
    I = idx(m)
    return [[T(r, s) for s in I] for r in I]


def cut2(B):
    # Lean: def cut₂ B := Matrix.of fun r s => B (r.1, s.2) (s.1, r.2)
    return lambda r, s: B((r[0], s[1]), (s[0], r[1]))


def swapT(F):
    # Lean: def swap K m := Matrix.of fun r s =>
    #         (if r.1 = s.2 then 1 else 0) * (if s.1 = r.2 then 1 else 0)
    return lambda r, s: F.mul(F.one if r[0] == s[1] else F.zero,
                              F.one if s[0] == r[1] else F.zero)


def oneT(F):
    # (1 : Matrix n n K) r s = if r = s then 1 else 0     (Matrix.one_apply)
    return lambda r, s: F.one if r == s else F.zero


def zeroT(F):
    return lambda r, s: F.zero


def subT(F, A, B):
    return lambda r, s: F.sub(A(r, s), B(r, s))


def outerB(F, U, V):
    # B (i,j) (i',j') = U i j' * V i' j ; equivalently cut₂ B = vecMulVec u v
    # with u (i,j') = U i j' and v (i',j) = V i' j.
    return lambda r, s: F.mul(U[r[0]][s[1]], V[s[0]][r[1]])


def trank(F, m, T):
    if m == 0:
        return 0
    return rank(F, as_rows(m, T))


def hyp(F, m, B, cut=cut2):
    # Lean: def Hyp B := 1 ≤ m ∧ (cut₂ B).rank ≤ 1
    return (1 <= m) and (trank(F, m, cut(B)) <= 1)


def teq(m, A, B):
    I = idx(m)
    return all(A(r, s) == B(r, s) for r in I for s in I)


def bit(i):
    # Lean: def bit (i : Bool) : ℤ := if i then 1 else 0
    return 1 if i else 0


def delta(i, j):
    # Lean: def delta (i j : Bool) : ℤ := if i = j then 1 else 0
    return 1 if i == j else 0


def crosses_over(F, I, J, p, q, a, b, c, d):
    """Body of Lean CrossesOver for explicit witnesses (dicts keyed (x, y, k)):
       ∀ i i' j j', (if i = i' ∧ j = j' then 1 else 0)
                    = (∑ k, a i j k * b i' j' k) + (∑ k, c i j' k * d i' j k)"""
    for i in I:
        for i2 in I:
            for j in J:
                for j2 in J:
                    lhs = F.one if (i == i2 and j == j2) else F.zero
                    s1 = F.zero
                    for k in range(p):
                        s1 = F.add(s1, F.mul(a[(i, j, k)], b[(i2, j2, k)]))
                    s2 = F.zero
                    for k in range(q):
                        s2 = F.add(s2, F.mul(c[(i, j2, k)], d[(i2, j, k)]))
                    if lhs != F.add(s1, s2):
                        return False
    return True


def side(s, x, y):
    # Lean: def side s x y := match s with | false => x | true => y
    return y if s else x


def half(F, s, n, A, B):
    # Lean: def half s A B := fun ((i,i'),(j,j')) =>
    #         ∑ k, (A i (side s j j') k : K) * B i' (side s j' j) k
    def plate(z):
        (i, i2), (j, j2) = z
        acc = F.zero
        for k in range(n):
            acc = F.add(acc, F.mul(F.of_int(A[(i, side(s, j, j2), k)]),
                                   F.of_int(B[(i2, side(s, j2, j), k)])))
        return acc
    return plate


def identity_plate(F):
    # Lean: def identity I J K := fun ((i,i'),(j,j')) => if i = i' ∧ j = j' then 1 else 0
    return lambda z: F.one if (z[0][0] == z[0][1] and z[1][0] == z[1][1]) else F.zero


def split_holds(F, I, J, p, q, a, b, c, d):
    # Lean: def Split I J K p q := ∃ a b c d (ℤ-valued),
    #         half false a b + half true c d = identity I J K
    h0 = half(F, False, p, a, b)
    h1 = half(F, True, q, c, d)
    idp = identity_plate(F)
    for i in I:
        for i2 in I:
            for j in J:
                for j2 in J:
                    z = ((i, i2), (j, j2))
                    if F.add(h0(z), h1(z)) != idp(z):
                        return False
    return True


# --------------------------------------------------------------------------
# A. Text checks on the packet (read as text only)
# --------------------------------------------------------------------------
def read_text(path):
    with open(path, "rb") as fh:
        data = fh.read()
    text = data.decode("utf-8")  # strict: invalid UTF-8 raises
    return data, text, text.split("\n")


def norm_ws(s):
    return " ".join(s.split())


ALLOWED_LETTERS = set("ικαℕℤℚℝ")
BAD_CATS = ("Cf", "Cc", "Co", "Cn", "Cs", "Zl", "Zp", "Zs")


def inventory(label, text):
    counts = {}
    for ch in text:
        if ord(ch) > 127:
            counts[ch] = counts.get(ch, 0) + 1
    print("  non-ASCII inventory of %s:" % label)
    for ch in sorted(counts):
        print("    U+%04X %s %-40s x%d" % (ord(ch), unicodedata.category(ch),
                                           unicodedata.name(ch, "?"), counts[ch]))
    bad_fmt = sorted("U+%04X" % ord(ch) for ch in counts if unicodedata.category(ch) in BAD_CATS)
    bad_let = sorted("U+%04X" % ord(ch) for ch in counts
                     if unicodedata.category(ch).startswith("L") and ch not in ALLOWED_LETTERS)
    ctrl = sorted(set("U+%04X" % ord(ch) for ch in text if ord(ch) < 32 and ch != "\n"))
    return bad_fmt, bad_let, ctrl


def text_checks(packet):
    section("A. Text checks (packet read as text only)")
    paths = {
        "CLAIM.md": os.path.join(packet, "CLAIM.md"),
        "Frozen.lean": os.path.join(packet, "Frozen.lean"),
        "TYPES.txt": os.path.join(packet, "TYPES.txt"),
        "refs/CrossingDefs.lean": os.path.join(packet, "refs", "CrossingDefs.lean"),
        "refs/Route.lean": os.path.join(packet, "refs", "Route.lean"),
    }
    files = {}
    for label, path in paths.items():
        data, text, lines = read_text(path)
        files[label] = (text, lines)
        print("  sha256 %s  %s (%d bytes, %d lines)" % (
            hashlib.sha256(data).hexdigest(), label, len(data), len(lines) - (1 if text.endswith("\n") else 0)))

    for label in ("Frozen.lean", "TYPES.txt", "CLAIM.md", "refs/CrossingDefs.lean"):
        bad_fmt, bad_let, ctrl = inventory(label, files[label][0])
        check("A2 %s: no format/invisible/odd-space code points" % label, not bad_fmt, bad_fmt)
        check("A2 %s: no ASCII control characters other than newline" % label, not ctrl, ctrl)
        check("A2 %s: every non-ASCII letter is one of ι κ α ℕ ℤ ℚ ℝ (no homoglyph identifiers)" % label,
              not bad_let, bad_let)

    fz_text, fz = files["Frozen.lean"]
    ty_text, ty = files["TYPES.txt"]
    up_text, up = files["refs/CrossingDefs.lean"]
    rt_text, rt = files["refs/Route.lean"]

    # A3: nothing in Frozen.lean that silently changes meaning or admits proofs
    forbidden = ["sorry", "admit", "axiom", "native_decide", "notation", "macro", "macro_rules",
                 "syntax", "infix", "infixl", "infixr", "prefix", "postfix", "instance",
                 "attribute", "set_option", "variable", "universe", "unsafe", "opaque",
                 "implemented_by", "extern", "elab", "local", "private", "partial", "csimp"]
    hits = []
    for tok in forbidden:
        for n, line in enumerate(fz, 1):
            if re.search(r"(?<![A-Za-z0-9_.])" + re.escape(tok) + r"(?![A-Za-z0-9_])", line):
                hits.append((tok, n))
    check("A3 Frozen.lean: no sorry/axiom/notation/macro/instance/attribute/set_option/variable/...",
          not hits, hits)

    # declaration inventory: each name declared exactly once
    decl_re = re.compile(r"^\s*(?:noncomputable\s+)?(def|abbrev|theorem|lemma|structure|class|inductive)\s+(\S+)")
    decls = []
    ns = []
    for line in fz:
        mns = re.match(r"^namespace\s+(\S+)", line)
        if mns:
            ns.append(mns.group(1))
            continue
        mend = re.match(r"^end\s+(\S+)", line)
        if mend and ns and ns[-1] == mend.group(1):
            ns.pop()
            continue
        md = decl_re.match(line)
        if md:
            decls.append((".".join(ns + [md.group(2)]), md.group(1)))
    names = [d[0] for d in decls]
    print("  declarations:", ", ".join("%s(%s)" % (n, k) for n, k in decls))
    expected = ["Frozen.Tensor", "Frozen.cut₂", "Frozen.Hyp", "Frozen.swap", "Frozen.CrossesOver",
                "Frozen.Crosses", "Frozen.bit", "Frozen.delta", "Frozen.Statement",
                "Frozen.NontrivialCase", "Frozen.good", "Frozen.bad", "Frozen.satisfier",
                "Frozen.excluded", "Frozen.boundary", "Frozen.Route.side", "Frozen.Route.Plate",
                "Frozen.Route.identity", "Frozen.Route.half", "Frozen.Route.Split",
                "Frozen.Route.split_of_crosses", "Frozen.Consumer", "Frozen.adapter"]
    check("A3 Frozen.lean: declaration list is exactly the expected 23 names, each once",
          names == expected, names)
    opens = [norm_ws(l) for l in fz if re.match(r"^\s*open\b", l)]
    check("A3 Frozen.lean: the only `open` is `open scoped Classical in` (before Route.identity)",
          opens == ["open scoped Classical in"], opens)

    # A4: integral crossing predicate vs refs/CrossingDefs.lean:14-19
    up_block = norm_ws("\n".join(up[13:19]))
    fz_block = norm_ws("\n".join(fz[33:39]))
    print("  upstream 14-19 :", up_block)
    print("  frozen   34-39 :", fz_block)
    check("A4 upstream header is `def Crosses (ι κ : Type*) (p q : ℕ) : Prop := by`",
          norm_ws(up[13]) == "def Crosses (ι κ : Type*) (p q : ℕ) : Prop := by", up[13])
    check("A4 frozen header is `def CrossesOver (R : Type) [CommRing R] (ι κ : Type) (p q : ℕ) : Prop := by`",
          norm_ws(fz[33]) == "def CrossesOver (R : Type) [CommRing R] (ι κ : Type) (p q : ℕ) : Prop := by", fz[33])
    up_body = norm_ws("\n".join(up[14:19]))
    fz_body = norm_ws("\n".join(fz[34:39]))
    check("A4 CrossesOver body == upstream Crosses body with ℤ replaced by R (5 lines, ws-normalised)",
          up_body.replace("ℤ", "R") == fz_body and up_body.count("ℤ") == 2,
          "upstream ℤ occurrences=%d" % up_body.count("ℤ"))
    check("A4 `abbrev Crosses (ι κ : Type) (p q : ℕ) : Prop := CrossesOver ℤ ι κ p q`",
          norm_ws(fz[40]) == "abbrev Crosses (ι κ : Type) (p q : ℕ) : Prop := CrossesOver ℤ ι κ p q", fz[40])

    # A5: Route transcriptions vs refs/Route.lean
    check("A5 upstream variables: {P Q K L M : Type}, [Field K], {I J : Type} [Finite I] [Finite J]",
          norm_ws(rt[14]) == "variable {P Q K L M : Type}" and norm_ws(rt[21]) == "variable [Field K]"
          and norm_ws(rt[30]) == "variable {I J : Type} [Finite I] [Finite J]", (rt[14], rt[21], rt[30]))
    check("A5 upstream opens Classical at namespace level (line 20) and is a noncomputable section (line 10)",
          norm_ws(rt[19]) == "open scoped Classical" and norm_ws(rt[9]) == "noncomputable section",
          (rt[19], rt[9]))
    check("A5 side: frozen 102-103 == upstream 25-26 with Sort* -> Type",
          norm_ws("\n".join(rt[24:26])).replace("Sort*", "Type") == norm_ws("\n".join(fz[101:103])),
          norm_ws("\n".join(fz[101:103])))
    check("A5 Plate: frozen 105 == upstream 33", norm_ws(rt[32]) == norm_ws(fz[104]), fz[104])
    check("A5 identity: frozen 107-109 == `open scoped Classical in` + noncomputable + upstream 35-36",
          norm_ws(fz[106]) == "open scoped Classical in"
          and norm_ws("\n".join(fz[107:109])) == "noncomputable " + norm_ws("\n".join(rt[34:36])),
          norm_ws("\n".join(fz[107:109])))
    check("A5 half: frozen 111-114 == upstream 96-98 up to the explicit binder list {I J K : Type} [Field K]",
          norm_ws("\n".join(fz[110:114])).replace("def half {I J K : Type} [Field K] (s", "def half (s")
          == norm_ws("\n".join(rt[95:98])), norm_ws("\n".join(fz[110:114])))
    check("A5 upstream routed (155-164): input `Crosses I J ⌊Real.exp p⌋₊ ⌊Real.exp q⌋₊`, "
          "plates `side s (half false a b) (half true c d)`, identity `C false + C true = identity I J K`",
          norm_ws(rt[155]) == "(h : Crosses I J ⌊Real.exp p⌋₊ ⌊Real.exp q⌋₊) :"
          and norm_ws(rt[157]) == "C false + C true = identity I J K ∧"
          and norm_ws(rt[160]) == "refine ⟨fun s => side s (half false a b) (half true c d),?_,?_⟩"
          and norm_ws(rt[163]) == "simpa [half,identity] using congrArg (Int.cast : ℤ → K) (h i i' j j').symm",
          (rt[155], rt[157], rt[160], rt[163]))
    check("A5 upstream estimate (203-208) takes the same input `Crosses I J ⌊Real.exp p⌋₊ ⌊Real.exp q⌋₊`",
          norm_ws(rt[203]) == "(h : Crosses I J ⌊Real.exp p⌋₊ ⌊Real.exp q⌋₊) :"
          and norm_ws(rt[207]) == "obtain ⟨C,sum,cost⟩ := routed F h", (rt[203], rt[207]))
    check("A5 frozen Split body is the two-plate identity `half false a b + half true c d = identity I J K`",
          norm_ws(fz[117]) == "half false a b + half true c d = identity I J K"
          and norm_ws(fz[116]) == "∃ (a b : I → J → Fin p → ℤ) (c d : I → J → Fin q → ℤ),",
          (fz[116], fz[117]))

    # A6: Statement / Consumer source text vs the #print in TYPES.txt
    def grab(lines, start_pat, stop):
        i0 = None
        for n, line in enumerate(lines):
            if line.strip() == start_pat:
                i0 = n
                break
        if i0 is None:
            return None
        out = []
        for line in lines[i0 + 1:]:
            if stop(line):
                break
            out.append(line)
        return "\n".join(out)

    def norm_expr(s, is_source):
        s = s.replace("Frozen.", "")
        s = s.replace("[inst : Field K]", "[Field K]")
        if is_source:
            s = s.replace("(1 - B).rank", "Matrix.rank (1 - B)")
            s = s.replace("(1 - swap K 3).rank", "Matrix.rank (1 - swap K 3)")
        return re.sub(r"[\s()]", "", s)

    src_stmt = grab(fz, "def Statement : Prop :=", lambda l: l.strip() == "")
    prt_stmt = grab(ty, "def Frozen.Statement : Prop :=", lambda l: l.startswith("def ") or l.startswith("@["))
    check("A6 Statement located in Frozen.lean and in TYPES.txt", bool(src_stmt) and bool(prt_stmt))
    ns_, np_ = norm_expr(src_stmt, True), norm_expr(prt_stmt, False)
    print("  normalised Statement:", ns_)
    check("A6 Statement source == TYPES.txt #print (modulo namespace prefix, whitespace, parentheses, "
          "`.rank` dot-notation and instance binder name)", ns_ == np_, np_)
    src_cons = grab(fz, "def Consumer : Prop :=", lambda l: l.strip() == "")
    prt_cons = grab(ty, "def Frozen.Consumer : Prop :=", lambda l: l.startswith("def ") or l.startswith("@["))
    check("A6 Consumer located in Frozen.lean and in TYPES.txt", bool(src_cons) and bool(prt_cons))
    check("A6 Consumer source == TYPES.txt #print (same normalisation)",
          norm_expr(src_cons, True) == norm_expr(prt_cons, False), norm_expr(prt_cons, False))
    check("A6 TYPES.txt: Statement and Consumer are closed propositions; adapter : Statement → Consumer",
          "Frozen.Statement : Prop" in ty and "Frozen.Consumer : Prop" in ty
          and "Frozen.adapter : Frozen.Statement → Frozen.Consumer" in ty)
    check("A6 TYPES.txt: Matrix.rank is finrank of the range of mulVecLin over [CommSemiring R]",
          "Module.finrank R ↥A.mulVecLin.range" in ty_text and "[Fintype n] → [CommSemiring R]" in ty_text)
    check("A6 TYPES.txt: CrossesOver print has no cast on the indicator side",
          "(if i = i' ∧ j = j' then 1 else 0) = ∑ k : Fin p, a i j k * b i' j' k + ∑ k : Fin q, c i j' k * d i' j k"
          in ty_text)
    check("A6 TYPES.txt: binder types of the quantified indices are (i i' : ι) (j j' : κ)",
          "∀ (i i' : ι) (j j' : κ)," in ty_text)

    # A8: the remaining definitions, source line vs #print line
    pairs = [
        ("Tensor", fz[17], "abbrev Tensor (K : Type) (m : ℕ) := Matrix (Fin m × Fin m) (Fin m × Fin m) K",
         "fun (K : Type) (m : ℕ) => Matrix (Fin m × Fin m) (Fin m × Fin m) K"),
        ("cut₂", fz[21], "Matrix.of fun r s => B (r.1, s.2) (s.1, r.2)",
         "fun {K : Type} {m : ℕ} (B : Frozen.Tensor K m) => Matrix.of fun (r s : Fin m × Fin m) => B (r.1, s.2) (s.1, r.2)"),
        ("Hyp", fz[24], "1 ≤ m ∧ (cut₂ B).rank ≤ 1",
         "fun {K : Type} [Field K] {m : ℕ} (B : Frozen.Tensor K m) => 1 ≤ m ∧ Matrix.rank (Frozen.cut₂ B) ≤ 1"),
        ("swap", fz[28], "(if r.1 = s.2 then 1 else 0) * (if s.1 = r.2 then 1 else 0)",
         "Matrix.of fun (r s : Fin m × Fin m) => (if r.1 = s.2 then 1 else 0) * if s.1 = r.2 then 1 else 0"),
        ("Crosses", fz[40], "abbrev Crosses (ι κ : Type) (p q : ℕ) : Prop := CrossesOver ℤ ι κ p q",
         "fun (ι κ : Type) (p q : ℕ) => Frozen.CrossesOver ℤ ι κ p q"),
        ("bit", fz[42], "def bit (i : Bool) : ℤ := if i then 1 else 0",
         "fun (i : Bool) => if i = true then 1 else 0"),
        ("delta", fz[43], "def delta (i j : Bool) : ℤ := if i = j then 1 else 0",
         "fun (i j : Bool) => if i = j then 1 else 0"),
        ("NontrivialCase", fz[57], "2 ≤ m ∧ B ≠ 0 ∧ B ≠ 1",
         "fun {K : Type} [Field K] {m : ℕ} (B : Frozen.Tensor K m) => 2 ≤ m ∧ B ≠ 0 ∧ B ≠ 1"),
        ("good", fz[59], "def good : Tensor (ZMod 2) 3 := swap (ZMod 2) 3", "Frozen.swap (ZMod 2) 3"),
        ("bad", fz[60], "def bad : Tensor (ZMod 2) 3 := 1", "def Frozen.bad : Frozen.Tensor (ZMod 2) 3 :="),
    ]
    for name, src_line, want_src, want_print in pairs:
        check("A8 %s: source line and TYPES.txt #print agree with the reading in REPORT section 2" % name,
              norm_ws(src_line) == want_src and want_print in ty_text, norm_ws(src_line))
    for sig in ("Frozen.bit (i : Bool) : ℤ", "Frozen.delta (i j : Bool) : ℤ",
                "Frozen.Hyp {K : Type} [Field K] {m : ℕ} (B : Frozen.Tensor K m) : Prop",
                "Frozen.swap (K : Type) [Field K] (m : ℕ) : Frozen.Tensor K m",
                "Frozen.CrossesOver (R : Type) [CommRing R] (ι κ : Type) (p q : ℕ) : Prop",
                "Frozen.Crosses (ι κ : Type) (p q : ℕ) : Prop",
                "Frozen.satisfier : Frozen.NontrivialCase Frozen.good ∧ Frozen.Hyp Frozen.good",
                "Frozen.excluded : ¬Frozen.Hyp Frozen.bad",
                "Frozen.boundary : Frozen.Hyp (Frozen.swap ℚ 1) ∧ Matrix.rank (1 - Frozen.swap ℚ 1) = Nat.choose 1 2"):
        check("A8 TYPES.txt has the signature `%s`" % sig, sig in ty)
    check("A8 TYPES.txt: Route.half prints both integer tables under an explicit cast ↑ into K",
          "∑ k : Fin n, ↑(A i (Frozen.Route.side s j j') k) * ↑(B i' (Frozen.Route.side s j' j) k)" in ty_text)
    check("A8 TYPES.txt: no cast arrow ↑ anywhere in the Statement print",
          "↑" not in prt_stmt)

    # A7: the formulas quoted in CLAIM.md are the formulas of Statement / Consumer
    cl_text, cl = files["CLAIM.md"]
    stmt_ws = norm_ws(src_stmt)
    cons_ws = norm_ws(src_cons).replace("Real.", "")
    ident = "delta i i' * delta j j' = (bit i - bit j) * (bit i' - bit j') + delta i j' * delta i' j"
    check("A7 the Bool identity is character-for-character the same in CLAIM.md item 2 and in Statement",
          ident in cl_text and ident in stmt_ws)
    for tok in ("Crosses Bool Bool 1 1", "CrossesOver K (Fin 3) (Fin 3) 2 1", "Crosses (Fin 3) (Fin 3) 2 1",
                "swap K 3"):
        check("A7 `%s` occurs both in CLAIM.md and in Statement" % tok, tok in cl_text and tok in stmt_ws)
    check("A7 Statement negates exactly the two crossing predicates CLAIM calls false",
          "¬ CrossesOver K (Fin 3) (Fin 3) 2 1 ∧" in stmt_ws and stmt_ws.endswith("¬ Crosses (Fin 3) (Fin 3) 2 1")
          and stmt_ws.count("¬") == 2)
    check("A7 Statement conjunct 1 is `Hyp B → m.choose 2 ≤ (1 - B).rank` and Hyp is `1 ≤ m ∧ (cut₂ B).rank ≤ 1`; "
          "CLAIM item 1 reads `m ≥ 1`, `rank(cut₂ B) ≤ 1`, `rank(I − B) ≥ choose(m, 2)`",
          "Hyp B → m.choose 2 ≤ (1 - B).rank" in stmt_ws and norm_ws(fz[24]) == "1 ≤ m ∧ (cut₂ B).rank ≤ 1"
          and "If `m ≥ 1` and `rank(cut₂ B) ≤ 1`, then `rank(I − B) ≥ choose(m, 2)`." in cl_text, fz[24])
    check("A7 Statement conjunct 4(c) is `(1 - swap K 3).rank = 3`; CLAIM reads `rank(I − swap K 3) = 3`",
          "(1 - swap K 3).rank = 3" in stmt_ws and "`rank(I − swap K 3) = 3`" in cl_text)
    for tok in ("Crosses Bool Bool ⌊exp 0⌋₊ ⌊exp 0⌋₊", "Route.Split Bool Bool K ⌊exp 0⌋₊ ⌊exp 0⌋₊",
                "¬ Crosses (Fin 3) (Fin 3) ⌊exp (log 2)⌋₊ ⌊exp 0⌋₊",
                "Crosses (Fin m) (Fin m) ⌊exp p⌋₊ ⌊exp q⌋₊", "⌊exp q⌋₊ = 1"):
        check("A7 consumer formula `%s` occurs both in CLAIM.md and in Consumer (Real. prefix dropped)" % tok,
              tok in cl_text and tok in cons_ws)
    check("A7 Consumer ends with `m.choose 2 ≤ ⌊exp p⌋₊)` and CLAIM with `choose(m, 2) ≤ ⌊exp p⌋₊`",
          cons_ws.endswith("m.choose 2 ≤ ⌊exp p⌋₊)") and "`choose(m, 2) ≤ ⌊exp p⌋₊`" in cl_text)
    check("A7 adapter destructures Statement as ⟨bound, _, yes, _, no⟩ (conjuncts 2 and 4 are not consumed) "
          "and instantiates `bound ℚ m B hB`",
          any(norm_ws(l) == "rintro ⟨bound, _, yes, _, no⟩" for l in fz)
          and any(norm_ws(l) == "have hl := bound ℚ m B hB" for l in fz))


# --------------------------------------------------------------------------
# B. Self-tests of the arithmetic used below
# --------------------------------------------------------------------------
def self_tests():
    section("B. Self-tests of field arithmetic and rank routines")
    for F in (F2, F3, F4, F5, F7):
        E = F.elements()
        ok = True
        for a in E:
            for b in E:
                ok &= F.add(a, b) == F.add(b, a) and F.mul(a, b) == F.mul(b, a)
                ok &= F.add(F.sub(a, b), b) == a
                for c in E:
                    ok &= F.mul(a, F.mul(b, c)) == F.mul(F.mul(a, b), c)
                    ok &= F.add(a, F.add(b, c)) == F.add(F.add(a, b), c)
                    ok &= F.mul(a, F.add(b, c)) == F.add(F.mul(a, b), F.mul(a, c))
            ok &= F.mul(a, F.one) == a and F.add(a, F.zero) == a
            if a != F.zero:
                ok &= F.mul(a, F.inv(a)) == F.one
        check("B1 %s satisfies the field axioms (exhaustive)" % F.name, ok)
    # rank cross-validation: generic vs modp vs gf2 bitmask
    ok = True
    for _ in range(400):
        n, k = random.randint(1, 9), random.randint(1, 9)
        M = [[random.randrange(2) for _ in range(k)] for _ in range(n)]
        masks = [sum(bitv << c for c, bitv in enumerate(row)) for row in M]
        r1, r2, r3 = rank(F2, M), rank_modp(M, 2), rank_gf2(masks)
        ok &= (r1 == r2 == r3) and rank(F2, transpose(M)) == r1
    check("B2 rank over GF(2): generic == mod-p == bitmask == rank of transpose (400 random)", ok)
    ok = True
    for p, F in ((3, F3), (5, F5), (7, F7)):
        for _ in range(300):
            n, k = random.randint(1, 9), random.randint(1, 9)
            M = [[random.randrange(p) for _ in range(k)] for _ in range(n)]
            ok &= rank(F, M) == rank_modp(M, p) == rank(F, transpose(M))
    check("B2 rank over GF(3), GF(5), GF(7): generic == mod-p == rank of transpose (900 random)", ok)
    ok = True
    for F in (F4, QQ):
        for _ in range(200):
            n, k, r = random.randint(1, 6), random.randint(1, 6), random.randint(0, 3)
            L = [[F.rand() for _ in range(r)] for _ in range(n)]
            R = [[F.rand() for _ in range(k)] for _ in range(r)]
            M = mat_mul(F, L, R) if r > 0 else [[F.zero] * k for _ in range(n)]
            rk = rank(F, M)
            ok &= rk <= r and rk == rank(F, transpose(M))
    check("B2 rank over GF(4), QQ: rank(L*R) <= inner dimension and == rank of transpose (400 random)", ok)
    check("B3 Nat.choose_two_right: n.choose 2 == n * (n - 1) / 2 with truncated ℕ arithmetic, n = 0..300",
          all(comb(n, 2) == (n * max(n - 1, 0)) // 2 for n in range(301)),
          "choose(0,2)=%d choose(1,2)=%d choose(2,2)=%d choose(3,2)=%d" % (comb(0, 2), comb(1, 2), comb(2, 2), comb(3, 2)))


# --------------------------------------------------------------------------
# C. Statement conjuncts 2 and 3
# --------------------------------------------------------------------------
BOOL = [False, True]


def bool_witness():
    a = {(i, j, 0): bit(i) - bit(j) for i in BOOL for j in BOOL}
    b = dict(a)
    c = {(i, j, 0): delta(i, j) for i in BOOL for j in BOOL}
    d = dict(c)
    return a, b, c, d


def conj23():
    section("C. Statement conjunct 2 (Bool identity) and conjunct 3 (Crosses Bool Bool 1 1)")
    bad = []
    for i, i2, j, j2 in itertools.product(BOOL, repeat=4):
        lhs = delta(i, i2) * delta(j, j2)
        rhs = (bit(i) - bit(j)) * (bit(i2) - bit(j2)) + delta(i, j2) * delta(i2, j)
        if lhs != rhs:
            bad.append((i, i2, j, j2, lhs, rhs))
    check("C1 conjunct 2: delta i i' * delta j j' = (bit i - bit j)*(bit i' - bit j') + delta i j' * delta i' j "
          "on all 16 Bool quadruples (ℤ arithmetic, signed)", not bad, bad)
    neg = sorted(set((bit(i) - bit(j)) for i in BOOL for j in BOOL))
    check("C1 the differences bit i - bit j take the value -1 (so ℤ, not truncated ℕ, subtraction is needed)",
          neg == [-1, 0, 1], neg)
    trunc_bad = 0
    for i, i2, j, j2 in itertools.product(BOOL, repeat=4):
        t = max(bit(i) - bit(j), 0) * max(bit(i2) - bit(j2), 0) + delta(i, j2) * delta(i2, j)
        trunc_bad += (t != delta(i, i2) * delta(j, j2))
    check("C1 control: with truncated subtraction the identity would FAIL on some quadruples "
          "(so the ℤ typing of bit/delta is load-bearing)", trunc_bad > 0, "failing quadruples=%d" % trunc_bad)
    a, b, c, d = bool_witness()
    check("C2 conjunct 3: witness a=b=(bit i - bit j), c=d=delta satisfies the CrossesOver ℤ Bool Bool 1 1 body",
          crosses_over(ZZ, BOOL, BOOL, 1, 1, a, b, c, d))
    # the indicator `if i = i' ∧ j = j' then 1 else 0` is delta i i' * delta j j'
    check("C2 indicator (if i = i' ∧ j = j' then 1 else 0) == delta i i' * delta j j' on Bool",
          all((1 if (i == i2 and j == j2) else 0) == delta(i, i2) * delta(j, j2)
              for i, i2, j, j2 in itertools.product(BOOL, repeat=4)))
    # non-triviality of the (1,1) claim: neither (1,0) nor (0,1) nor (0,0) suffices over GF(2)
    # (identity on Bool x Bool has rank 4 on both cuts), checked by exhaustive search over GF(2)
    found10 = False
    for av in itertools.product([0, 1], repeat=4):
        for bv in itertools.product([0, 1], repeat=4):
            a1 = {(i, j, 0): av[2 * bit(i) + bit(j)] for i in BOOL for j in BOOL}
            b1 = {(i, j, 0): bv[2 * bit(i) + bit(j)] for i in BOOL for j in BOOL}
            if crosses_over(F2, BOOL, BOOL, 1, 0, a1, b1, {}, {}):
                found10 = True
            if crosses_over(F2, BOOL, BOOL, 0, 1, {}, {}, a1, b1):
                found10 = True
    check("C2 control: CrossesOver GF(2) Bool Bool 1 0 and 0 1 have no witness (exhaustive), "
          "so `Crosses Bool Bool 1 1` is not a degenerate claim", not found10)


# --------------------------------------------------------------------------
# D. The three given controls
# --------------------------------------------------------------------------
def controls():
    section("D. Given controls: satisfier, excluded, boundary")
    m = 3
    good = swapT(F2)
    bad = oneT(F2)
    # satisfier : NontrivialCase good ∧ Hyp good
    check("D1 satisfier: 2 ≤ 3", 2 <= m)
    check("D1 satisfier: good ≠ 0 (entry ((0,1),(1,0)) of swap is 1)",
          not teq(m, good, zeroT(F2)) and good((0, 1), (1, 0)) == 1)
    check("D1 satisfier: good ≠ 1 (entry ((0,1),(1,0)) of the identity is 0)",
          not teq(m, good, bad) and bad((0, 1), (1, 0)) == 0)
    dvec = lambda r: 1 if r[0] == r[1] else 0
    check("D1 satisfier: cut₂ good == vecMulVec d d with d r = [r.1 = r.2] (the Lean proof term)",
          teq(m, cut2(good), lambda r, s: dvec(r) * dvec(s)))
    rk = trank(F2, m, cut2(good))
    check("D1 satisfier: Hyp good, i.e. 1 ≤ 3 and rank(cut₂ good) ≤ 1 over GF(2)", hyp(F2, m, good), "rank=%d" % rk)
    rk1 = trank(F2, m, subT(F2, oneT(F2), good))
    check("D1 satisfier meets the conclusion of conjunct 1: choose(3,2)=3 ≤ rank(1 - good) (char 2!)",
          comb(3, 2) <= rk1, "rank(1-good)=%d" % rk1)
    check("D1 satisfier: rank(good) itself is 9 (so Hyp is about cut₂, not about cut 1)",
          trank(F2, m, good) == 9)
    # excluded : ¬ Hyp bad
    check("D2 excluded: cut₂ 1 == 1 on Fin 3 × Fin 3 (the Lean proof's rewrite)", teq(m, cut2(bad), bad))
    rkb = trank(F2, m, cut2(bad))
    check("D2 excluded: rank(cut₂ bad) = 9 > 1, hence ¬ Hyp bad", rkb == 9 and not hyp(F2, m, bad), "rank=%d" % rkb)
    rkc = trank(F2, m, subT(F2, oneT(F2), bad))
    check("D2 excluded case really violates the conclusion: rank(1 - bad) = 0 < choose(3,2) = 3 "
          "(the hypothesis is necessary, not decorative)", rkc == 0 and rkc < comb(3, 2), "rank=%d" % rkc)
    # boundary : Hyp (swap ℚ 1) ∧ (1 - swap ℚ 1).rank = Nat.choose 1 2
    sw1 = swapT(QQ)
    check("D3 boundary: swap ℚ 1 == 1 (1×1)", teq(1, sw1, oneT(QQ)))
    check("D3 boundary: Hyp (swap ℚ 1): 1 ≤ 1 and rank(cut₂) ≤ 1", hyp(QQ, 1, sw1),
          "rank(cut₂)=%d" % trank(QQ, 1, cut2(sw1)))
    rk0 = trank(QQ, 1, subT(QQ, oneT(QQ), sw1))
    check("D3 boundary: rank(1 - swap ℚ 1) = choose(1,2) = 0", rk0 == comb(1, 2) == 0, "rank=%d" % rk0)
    check("D3 below the boundary: m = 0 makes Hyp false (1 ≤ 0 fails), so conjunct 1 is silent there, "
          "exactly as CLAIM restricts to m ≥ 1; and choose(0,2)=0 anyway",
          (not hyp(QQ, 0, zeroT(QQ))) and comb(0, 2) == 0)
    check("D3 hypothesis boundary rank(cut₂ B) = 0: B = 0 satisfies Hyp and rank(1 - 0) = m² ≥ choose(m,2), m=1..4",
          all(hyp(QQ, mm, zeroT(QQ)) and trank(QQ, mm, subT(QQ, oneT(QQ), zeroT(QQ))) == mm * mm >= comb(mm, 2)
              for mm in range(1, 5)))


# --------------------------------------------------------------------------
# E. Statement conjunct 4 (b), (c): Hyp (swap K 3) and rank(1 - swap K 3) = 3
# --------------------------------------------------------------------------
def conj4_swap():
    section("E. Conjunct 4(b),(c): Hyp (swap K 3) and rank(1 - swap K 3) = 3 on several fields")
    for F in (F2, F3, F4, F5, F7, QQ):
        sw = swapT(F)
        r_cut = trank(F, 3, cut2(sw))
        r_one = trank(F, 3, subT(F, oneT(F), sw))
        check("E1 %s: Hyp (swap K 3) and rank(1 - swap K 3) = 3" % F.name,
              hyp(F, 3, sw) and r_one == 3, "rank(cut₂ swap)=%d rank(1-swap)=%d" % (r_cut, r_one))
        # swap acts as transposition of the m×m array of coordinates
        I = idx(3)
        ok = True
        for _ in range(20):
            x = {s: F.rand() for s in I}
            y = {}
            for r in I:
                acc = F.zero
                for s in I:
                    acc = F.add(acc, F.mul(sw(r, s), x[s]))
                y[r] = acc
            ok &= all(y[(i, j)] == x[(j, i)] for (i, j) in I)
        check("E1 %s: swap K 3 acts as (x_ij) ↦ (x_ji), i.e. it is the swap/transposition tensor" % F.name, ok)
    for F in (F2, F3, F4, F5, QQ):
        vals = []
        for m in range(1, 6):
            vals.append((m, trank(F, m, subT(F, oneT(F), swapT(F))), comb(m, 2)))
        check("E2 %s: rank(1 - swap K m) = choose(m,2) for m = 1..5 (bound of conjunct 1 is attained)" % F.name,
              all(r == c for _, r, c in vals), vals)


# --------------------------------------------------------------------------
# F/G. Conjunct 1 on finite models; conjunct 4(a) and 5 via the rank reformulation
# --------------------------------------------------------------------------
def int_to_mat(m, X):
    return [[(X >> (m * i + j)) & 1 for j in range(m)] for i in range(m)]


def gf2_tables(m):
    size = 1 << m
    tab = [[0] * size for _ in range(size)]
    for urow in range(size):
        for vcol in range(size):
            mask = 0
            for i2 in range(m):
                if (vcol >> i2) & 1:
                    mask |= urow << (m * i2)
            tab[urow][vcol] = mask
    return tab


def gf2_urows(m, Uint):
    size = (1 << m) - 1
    return [(Uint >> (m * i)) & size for i in range(m)]            # bit j' of entry i = U[i][j']


def gf2_vcols(m, Vint):
    return [sum((((Vint >> (m * i2 + j)) & 1) << i2) for i2 in range(m)) for j in range(m)]  # bit i' = V[i'][j]


def gf2_rank_I_minus_B(m, urows, vcols, tab):
    rows = []
    for i in range(m):
        ti = tab[urows[i]]
        base = m * i
        for j in range(m):
            rows.append(ti[vcols[j]] ^ (1 << (base + j)))
    return rank_gf2(rows)


def enum_gf2(m, Uints, tab):
    hist = {}
    allV = [gf2_vcols(m, Vint) for Vint in range(1 << (m * m))]
    for Uint in Uints:
        ur = gf2_urows(m, Uint)
        for vc in allV:
            rk = gf2_rank_I_minus_B(m, ur, vc, tab)
            hist[rk] = hist.get(rk, 0) + 1
    return hist


def I_minus_B_rows_modp(m, U, V, p):
    rows = []
    for i in range(m):
        Ui = U[i]
        for j in range(m):
            row = [(-Ui[j2] * V[i2][j]) % p for i2 in range(m) for j2 in range(m)]
            row[m * i + j] = (row[m * i + j] + 1) % p
            rows.append(row)
    return rows


def enum_modp(p, m, Us):
    hist = {}
    for U in Us:
        for flat in itertools.product(range(p), repeat=m * m):
            V = [flat[i * m:(i + 1) * m] for i in range(m)]
            rk = rank_modp(I_minus_B_rows_modp(m, U, V, p), p)
            hist[rk] = hist.get(rk, 0) + 1
    return hist


def enum_generic(F, m, Us):
    hist = {}
    one = oneT(F)
    for U in Us:
        for flat in itertools.product(F.elements(), repeat=m * m):
            V = [flat[i * m:(i + 1) * m] for i in range(m)]
            rk = trank(F, m, subT(F, one, outerB(F, U, V)))
            hist[rk] = hist.get(rk, 0) + 1
    return hist


def normal_forms(F, m):
    return [[[F.one if (i == j and i < r) else F.zero for j in range(m)] for i in range(m)]
            for r in range(m + 1)]


def all_mats(F, m):
    for flat in itertools.product(F.elements(), repeat=m * m):
        yield [flat[i * m:(i + 1) * m] for i in range(m)]


def fmt_hist(h):
    return "{" + ", ".join("%d: %d" % (k, h[k]) for k in sorted(h)) + "}"


def conj1_and_obstruction():
    section("F. Conjunct 1 on finite models: every B with rank(cut₂ B) ≤ 1 is B(i,j)(i',j') = U i j' * V i' j")
    # F0: over a field, rank ≤ 1 matrices are exactly outer products; exhaustive on GF(2), 4×4 (m = 2)
    I2 = idx(2)
    outer = set()
    for uv in itertools.product([0, 1], repeat=4):
        for vv in itertools.product([0, 1], repeat=4):
            outer.add(tuple(tuple(uv[a] & vv[b] for b in range(4)) for a in range(4)))
    n_rank_le1 = 0
    all_in = True
    for flat in itertools.product([0, 1], repeat=16):
        M = [list(flat[4 * a:4 * a + 4]) for a in range(4)]
        if rank_modp(M, 2) <= 1:
            n_rank_le1 += 1
            all_in &= tuple(tuple(r) for r in M) in outer
    check("F0 GF(2), 4×4: the matrices of rank ≤ 1 are exactly the outer products u vᵀ "
          "(so enumerating (U,V) enumerates every B satisfying Hyp)",
          all_in and n_rank_le1 == len(outer), "rank≤1 count=%d, distinct outer products=%d" % (n_rank_le1, len(outer)))
    check("F0 outerB/cut₂ agree: cut₂ (outerB U V) (i,j') (i',j) = U i j' * V i' j (random GF(5), m=3)",
          all((lambda U, V: teq(3, cut2(outerB(F5, U, V)), lambda r, s: F5.mul(U[r[0]][r[1]], V[s[0]][s[1]])))(
              [[F5.rand() for _ in range(3)] for _ in range(3)],
              [[F5.rand() for _ in range(3)] for _ in range(3)]) for _ in range(50)))
    check("F0 cut₂ is an involution and fixes the identity: cut₂ (cut₂ B) = B (random QQ, m=3), cut₂ 1 = 1 (m=1..4)",
          all((lambda Bd: teq(3, cut2(cut2(lambda r, s: Bd[(r, s)])), lambda r, s: Bd[(r, s)]))(
              {(r, s): QQ.rand() for r in idx(3) for s in idx(3)}) for _ in range(20))
          and all(teq(mm, cut2(oneT(QQ)), oneT(QQ)) for mm in range(1, 5)))

    # builders agree with the transliteration
    ok = True
    for m in (2, 3, 4):
        tab = gf2_tables(m)
        for _ in range(150):
            Ui, Vi = random.getrandbits(m * m), random.getrandbits(m * m)
            U, V = int_to_mat(m, Ui), int_to_mat(m, Vi)
            g = trank(F2, m, subT(F2, oneT(F2), outerB(F2, U, V)))
            ok &= g == gf2_rank_I_minus_B(m, gf2_urows(m, Ui), gf2_vcols(m, Vi), tab)
            ok &= g == rank_modp(I_minus_B_rows_modp(m, U, V, 2), 2)
    for p, F in ((3, F3), (5, F5), (7, F7)):
        for m in (2, 3):
            for _ in range(100):
                U = [[F.rand() for _ in range(m)] for _ in range(m)]
                V = [[F.rand() for _ in range(m)] for _ in range(m)]
                ok &= as_rows(m, subT(F, oneT(F), outerB(F, U, V))) == I_minus_B_rows_modp(m, U, V, p)
    check("F0 fast builders of 1 - B agree with the direct transliteration (random cross-validation)", ok)

    H = {}

    def record(label, m, hist, tight_expected=True):
        mn = min(hist)
        H[(label, m)] = hist
        check("F1 %s, m=%d: min rank(1 - B) over the enumeration = %d ≥ choose(m,2) = %d%s  hist=%s"
              % (label, m, mn, comb(m, 2), " (attained)" if mn == comb(m, 2) else "", fmt_hist(hist)),
              mn >= comb(m, 2) and (mn == comb(m, 2) or not tight_expected),
              "cases=%d" % sum(hist.values()))

    # full enumerations of all (U,V)
    for m in (1, 2, 3):
        tab = gf2_tables(m)
        record("GF(2) FULL (all U,V)", m, enum_gf2(m, range(1 << (m * m)), tab))
    record("GF(3) FULL (all U,V)", 1, enum_modp(3, 1, list(all_mats(F3, 1))))
    record("GF(3) FULL (all U,V)", 2, enum_modp(3, 2, list(all_mats(F3, 2))))
    record("GF(4) FULL (all U,V)", 2, enum_generic(F4, 2, list(all_mats(F4, 2))))
    # normal-form enumerations: U = diag(1,..,1,0,..,0), V arbitrary.  The substitution X = G Z H conjugates
    # X ↦ U Xᵀ V into Z ↦ (G⁻¹ U Hᵀ) Zᵀ (Gᵀ V H⁻¹), so these cover all (U,V) up to a rank-preserving change
    # of coordinates.
    for m in (2, 3, 4):
        tab = gf2_tables(m)
        nf_ints = [sum(1 << (m * i + i) for i in range(r)) for r in range(m + 1)]
        record("GF(2) NORMAL-FORM (U=diag, all V)", m, enum_gf2(m, nf_ints, tab))
    record("GF(3) NORMAL-FORM (U=diag, all V)", 2, enum_modp(3, 2, normal_forms(F3, 2)))
    record("GF(3) NORMAL-FORM (U=diag, all V)", 3, enum_modp(3, 3, normal_forms(F3, 3)))
    record("GF(4) NORMAL-FORM (U=diag, all V)", 2, enum_generic(F4, 2, normal_forms(F4, 2)))
    record("GF(5) NORMAL-FORM (U=diag, all V)", 2, enum_modp(5, 2, normal_forms(F5, 2)))
    record("GF(7) NORMAL-FORM (U=diag, all V)", 2, enum_modp(7, 2, normal_forms(F7, 2)))
    # compare supports (set of attained ranks): full enumeration vs normal-form enumeration, where both exist
    cmp_ok = True
    detail = []
    for (lab, m) in (("GF(2)", 2), ("GF(2)", 3), ("GF(3)", 2), ("GF(4)", 2)):
        full = H[("%s FULL (all U,V)" % lab, m)]
        nf = H[("%s NORMAL-FORM (U=diag, all V)" % lab, m)]
        cmp_ok &= set(full) == set(nf)
        detail.append((lab, m, sorted(full), sorted(nf)))
    check("F2 normal-form enumeration attains exactly the same set of ranks as the full enumeration "
          "(GF(2) m=2,3; GF(3) m=2; GF(4) m=2)", cmp_ok, detail)

    # exhaustive grid over QQ, m = 2, entries in {-1,0,1}
    hist = {}
    one = oneT(QQ)
    grid = [Fraction(-1), Fraction(0), Fraction(1)]
    for uf in itertools.product(grid, repeat=4):
        U = [uf[0:2], uf[2:4]]
        for vf in itertools.product(grid, repeat=4):
            V = [vf[0:2], vf[2:4]]
            rk = trank(QQ, 2, subT(QQ, one, outerB(QQ, U, V)))
            hist[rk] = hist.get(rk, 0) + 1
    record("QQ grid {-1,0,1}^(4+4)", 2, hist)

    # sampling on larger cases, half structured
    def sample(F, m, mode):
        rm = lambda: [[F.rand() for _ in range(m)] for _ in range(m)]
        if mode == 0:
            return rm(), rm(), None
        if mode in (1, 2):
            while True:
                U = rm()
                Ui = mat_inv(F, U)
                if Ui is not None:
                    break
            V = transpose(Ui)                       # V = U⁻ᵀ  => X = U Xᵀ V  <=>  U⁻¹X symmetric
            if mode == 1:
                return U, V, comb(m, 2)
            lam = F.rand()
            return U, [[F.mul(lam, x) for x in row] for row in V], None
        if mode == 3:
            k = random.randint(0, max(0, m - 1))
            def low():
                if k == 0:
                    return [[F.zero] * m for _ in range(m)]
                L = [[F.rand() for _ in range(k)] for _ in range(m)]
                R = [[F.rand() for _ in range(m)] for _ in range(k)]
                return mat_mul(F, L, R)
            return low(), low(), None
        Iden = [[F.one if i == j else F.zero for j in range(m)] for i in range(m)]
        return Iden, rm(), None

    plan = [(F3, 4, 600), (F4, 3, 1500), (F4, 4, 300), (F5, 3, 1500), (F7, 3, 1000), (F5, 4, 300),
            (QQ, 3, 400), (QQ, 4, 120), (QQ, 5, 20)]
    for F, m, n in plan:
        mn = None
        tight_ok = True
        one = oneT(F)
        hyp_ok = True
        for t in range(n):
            U, V, exact = sample(F, m, t % 5)
            B = outerB(F, U, V)
            if t % 25 == 0:
                hyp_ok &= hyp(F, m, B)
            rk = trank(F, m, subT(F, one, B))
            mn = rk if mn is None else min(mn, rk)
            if exact is not None:
                tight_ok &= (rk == exact)
        check("F3 %s, m=%d: %d sampled B with Hyp: min rank(1 - B) = %d ≥ choose(m,2) = %d; "
              "the family V = U⁻ᵀ gives equality" % (F.name, m, n, mn, comb(m, 2)),
              mn >= comb(m, 2) and tight_ok and hyp_ok)

    section("G. Conjunct 4(a) and conjunct 5 via ranks: CrossesOver K ι κ p 1 ⟺ ∃ c d, rank(1 - B_cd) ≤ p")
    # G1: validate the reformulation by brute force on Fin 2, GF(2): p = 0 and p = 1
    I = [0, 1]
    tab = gf2_tables(2)
    for p in (0, 1):
        brute = False
        for cf in itertools.product([0, 1], repeat=4):
            c = {(i, j, 0): cf[2 * i + j] for i in I for j in I}
            for df in itertools.product([0, 1], repeat=4):
                d = {(i, j, 0): df[2 * i + j] for i in I for j in I}
                if p == 0:
                    if crosses_over(F2, I, I, 0, 1, {}, {}, c, d):
                        brute = True
                else:
                    for af in itertools.product([0, 1], repeat=4):
                        a = {(i, j, 0): af[2 * i + j] for i in I for j in I}
                        for bf in itertools.product([0, 1], repeat=4):
                            b = {(i, j, 0): bf[2 * i + j] for i in I for j in I}
                            if crosses_over(F2, I, I, 1, 1, a, b, c, d):
                                brute = True
                                break
                        if brute:
                            break
                if brute:
                    break
            if brute:
                break
        viarank = any(gf2_rank_I_minus_B(2, gf2_urows(2, Ui), gf2_vcols(2, Vi), tab) <= p
                      for Ui in range(16) for Vi in range(16))
        check("G1 GF(2), Fin 2: brute-force CrossesOver K (Fin 2) (Fin 2) %d 1 is %s and agrees with "
              "∃ c d, rank(1 - B_cd) ≤ %d" % (p, brute, p), brute == viarank and brute == (p >= 1))
    # G2: the obstruction for (Fin 3, Fin 3, 2, 1)
    hist3 = H[("GF(2) FULL (all U,V)", 3)]
    check("G2 GF(2) exhaustive over all 2^18 (c,d): min rank(1 - B_cd) = %d > 2, so ¬ CrossesOver GF(2) (Fin 3) (Fin 3) 2 1; "
          "hist=%s" % (min(hist3), fmt_hist(hist3)), min(hist3) == 3 and sum(hist3.values()) == 1 << 18)
    check("G2 consequence for conjunct 5: an integral witness of Crosses (Fin 3) (Fin 3) 2 1 would reduce mod 2 "
          "to a GF(2) witness; none exists, so ¬ Crosses (Fin 3) (Fin 3) 2 1 over ℤ is true (not merely unrefuted)",
          min(hist3) == 3)
    nf3 = H[("GF(3) NORMAL-FORM (U=diag, all V)", 3)]
    check("G2 GF(3) exhaustive up to change of coordinates: min rank(1 - B_cd) = %d > 2, so ¬ CrossesOver GF(3) (Fin 3) (Fin 3) 2 1"
          % min(nf3), min(nf3) == 3)
    for F, n in ((F4, 2000), (F5, 2000), (F7, 1000), (QQ, 300)):
        one = oneT(F)
        mn = min(trank(F, 3, subT(F, one, outerB(F, [[F.rand() for _ in range(3)] for _ in range(3)],
                                                   [[F.rand() for _ in range(3)] for _ in range(3)])))
                 for _ in range(n))
        check("G2 %s: %d random (c,d): min rank(1 - B_cd) = %d > 2 (no witness for (2,1) found)" % (F.name, n, mn),
              mn >= 3)
    # G3: sharpness -- (3,1) IS attainable, over ℤ, so the constants 2 and 3 in conjuncts 4/5 are the sharp ones
    P, a, b, c, d = crosses_witness(3)
    check("G3 sharpness: explicit integral witness of Crosses (Fin 3) (Fin 3) 3 1 (antisymmetrisers + swap)",
          P == 3 and crosses_over(ZZ, range(3), range(3), 3, 1, a, b, c, d))


def crosses_witness(m):
    pairs = [(u, v) for u in range(m) for v in range(u + 1, m)]
    P = len(pairs)
    a = {}
    for i in range(m):
        for j in range(m):
            for k, (u, v) in enumerate(pairs):
                a[(i, j, k)] = (1 if (i, j) == (u, v) else 0) - (1 if (i, j) == (v, u) else 0)
    b = dict(a)
    c = {(i, j, 0): (1 if i == j else 0) for i in range(m) for j in range(m)}
    d = dict(c)
    return P, a, b, c, d


# --------------------------------------------------------------------------
# H. Own instances
# --------------------------------------------------------------------------
def own_instances():
    section("H. Own instances (not among the given controls)")
    # H1: non-prime field of characteristic 2, twisted swap, tight
    m = 3
    U = [[1, 2, 0], [0, 1, 2], [1, 0, 1]]          # entries in GF(4): 2 = w
    Ui = mat_inv(F4, U)
    check("H1 GF(4): U = [[1,w,0],[0,1,w],[1,0,1]] is invertible", Ui is not None, Ui)
    V = transpose(Ui)
    B = outerB(F4, U, V)
    r_cut = trank(F4, m, cut2(B))
    r_one = trank(F4, m, subT(F4, oneT(F4), B))
    check("H1 GF(4), m=3, B(i,j)(i',j') = U i j' * (U⁻ᵀ) i' j: B ≠ 0, B ≠ 1, B ≠ swap",
          not teq(m, B, zeroT(F4)) and not teq(m, B, oneT(F4)) and not teq(m, B, swapT(F4)))
    check("H1 Hyp B holds (rank(cut₂ B) = %d ≤ 1) and choose(3,2) = 3 ≤ rank(1 - B) = %d, with equality"
          % (r_cut, r_one), hyp(F4, m, B) and comb(3, 2) <= r_one and r_one == 3)
    check("H1 rank of B itself (cut 1) is 9: the instance satisfies Hyp only through the realignment",
          trank(F4, m, B) == 9, trank(F4, m, B))
    # H2: generic rational instance, m = 2
    U = [[Fraction(1), Fraction(2)], [Fraction(3), Fraction(4)]]
    V = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(1)]]
    B = outerB(QQ, U, V)
    r_cut = trank(QQ, 2, cut2(B))
    r_one = trank(QQ, 2, subT(QQ, oneT(QQ), B))
    check("H2 QQ, m=2, U=[[1,2],[3,4]], V=[[0,1],[1,1]]: Hyp B (rank(cut₂ B) = %d) and choose(2,2) = 1 ≤ rank(1 - B) = %d"
          % (r_cut, r_one), hyp(QQ, 2, B) and comb(2, 2) <= r_one)
    # H3: scaled swap over GF(7), m = 4
    lam = 3
    B = lambda r, s: F7.mul(lam, swapT(F7)(r, s))
    r_one = trank(F7, 4, subT(F7, oneT(F7), B))
    check("H3 GF(7), m=4, B = 3·swap: Hyp B and choose(4,2) = 6 ≤ rank(1 - B) = %d" % r_one,
          hyp(F7, 4, B) and comb(4, 2) <= r_one)
    Bm = lambda r, s: F7.mul(6, swapT(F7)(r, s))   # -swap: kernel = antisymmetric arrays, rank = 16 - 6 = 10
    r_m = trank(F7, 4, subT(F7, oneT(F7), Bm))
    check("H3 GF(7), m=4, B = -swap: Hyp B and rank(1 - B) = 10 = 16 - choose(4,2) ≥ 6", hyp(F7, 4, Bm) and r_m == 10, r_m)
    # H4: own excluded instance: identity with one diagonal entry removed
    m = 3
    Bx = lambda r, s: QQ.one if (r == s and r != (0, 0)) else QQ.zero
    r_cut = trank(QQ, m, cut2(Bx))
    r_one = trank(QQ, m, subT(QQ, oneT(QQ), Bx))
    check("H4 own excluded instance over QQ: B = 1 - E_(0,0),(0,0) has rank(1 - B) = %d < 3 and rank(cut₂ B) = %d > 1, "
          "so it violates the conclusion and is correctly rejected by Hyp" % (r_one, r_cut),
          r_one == 1 and r_cut > 1 and not hyp(QQ, m, Bx))
    # H5: smallest nontrivial size
    for F in (F2, F3, QQ):
        sw = swapT(F)
        check("H5 %s, m=2: swap is nontrivial, satisfies Hyp, and rank(1 - swap) = 1 = choose(2,2)" % F.name,
              hyp(F, 2, sw) and not teq(2, sw, oneT(F)) and not teq(2, sw, zeroT(F))
              and trank(F, 2, subT(F, oneT(F), sw)) == 1 == comb(2, 2))


# --------------------------------------------------------------------------
# I. Consumer and adapter replay
# --------------------------------------------------------------------------
def consumer():
    section("I. Consumer and adapter replay")
    a, b, c, d = bool_witness()
    for F in (F2, F3, F4, F5, F7, QQ):
        check("I1 Route.Split Bool Bool %s 1 1: the integral Bool witness, cast into K, satisfies "
              "half false a b + half true c d = identity" % F.name,
              split_holds(F, BOOL, BOOL, 1, 1, a, b, c, d))
    # half false / half true pick the two cuts exactly as in the CrossesOver body
    ok = True
    for _ in range(50):
        A = {(i, j, k): random.randint(-3, 3) for i in range(3) for j in range(3) for k in range(2)}
        Bw = {(i, j, k): random.randint(-3, 3) for i in range(3) for j in range(3) for k in range(2)}
        h0 = half(QQ, False, 2, A, Bw)
        h1 = half(QQ, True, 2, A, Bw)
        for i in range(3):
            for i2 in range(3):
                for j in range(3):
                    for j2 in range(3):
                        z = ((i, i2), (j, j2))
                        ok &= h0(z) == sum(Fraction(A[(i, j, k)] * Bw[(i2, j2, k)]) for k in range(2))
                        ok &= h1(z) == sum(Fraction(A[(i, j2, k)] * Bw[(i2, j, k)]) for k in range(2))
    check("I1 half false A B ((i,i'),(j,j')) = ∑ A i j k * B i' j' k and half true A B = ∑ A i j' k * B i' j k "
          "(the two summands of the crossing predicate, in the same order)", ok)
    # split_of_crosses on random *non*-witnesses: Split over QQ <=> Crosses over ℤ (cast is injective)
    ok = True
    for _ in range(200):
        aa = {(i, j, 0): random.randint(-1, 1) for i in BOOL for j in BOOL}
        bb = {(i, j, 0): random.randint(-1, 1) for i in BOOL for j in BOOL}
        cc = {(i, j, 0): random.randint(-1, 1) for i in BOOL for j in BOOL}
        dd = {(i, j, 0): random.randint(-1, 1) for i in BOOL for j in BOOL}
        ok &= crosses_over(ZZ, BOOL, BOOL, 1, 1, aa, bb, cc, dd) == split_holds(QQ, BOOL, BOOL, 1, 1, aa, bb, cc, dd)
    check("I1 on 200 random integer quadruples: Crosses-body over ℤ holds iff Split-body over QQ holds", ok)

    # attainment witnesses and the adapter's fourth bullet, replayed numerically over QQ
    for m in range(1, 6):
        P, a, b, c, d = crosses_witness(m)
        okc = crosses_over(ZZ, range(m), range(m), P, 1, a, b, c, d)
        I = idx(m)
        A = [[Fraction(a[(r[0], r[1], k)]) for k in range(P)] for r in I]      # Matrix.of fun r k => a r.1 r.2 k
        D = [[Fraction(b[(s[0], s[1], k)]) for s in I] for k in range(P)]      # Matrix.of fun k s => b s.1 s.2 k
        u = lambda r: Fraction(c[(r[0], r[1], 0)])
        v = lambda s: Fraction(d[(s[0], s[1], 0)])
        vec = lambda r, s: u(r) * v(s)                                         # Matrix.vecMulVec u v
        B = cut2(vec)                                                          # let B := cut₂ (vecMulVec u v)
        hB = hyp(QQ, m, B) and teq(m, cut2(B), vec)
        if P > 0:
            AD = mat_mul(QQ, A, D)
            hM = all(subT(QQ, oneT(QQ), B)(r, s) == AD[ri][si] for ri, r in enumerate(I) for si, s in enumerate(I))
        else:
            hM = teq(m, subT(QQ, oneT(QQ), B), zeroT(QQ))
        rk = trank(QQ, m, subT(QQ, oneT(QQ), B))
        check("I2 m=%d: integral witness of Crosses (Fin m) (Fin m) %d 1; adapter replay: Hyp B, 1 - B = A * D, "
              "choose(m,2) = %d ≤ rank(1 - B) = %d ≤ width(A) = %d  (Consumer bullet 3 is tight)"
              % (m, P, comb(m, 2), rk, P), okc and hB and hM and comb(m, 2) <= rk <= P and P == comb(m, 2))
    # generic replay: random integral (a,b,c,d) with Fin P, Fin 1; define B from (c,d); 1 - B = A*D iff Crosses body
    ok = True
    for _ in range(100):
        m, P = 2, random.randint(0, 3)
        a = {(i, j, k): random.randint(-1, 1) for i in range(m) for j in range(m) for k in range(P)}
        b = {(i, j, k): random.randint(-1, 1) for i in range(m) for j in range(m) for k in range(P)}
        c = {(i, j, 0): random.randint(-1, 1) for i in range(m) for j in range(m)}
        d = {(i, j, 0): random.randint(-1, 1) for i in range(m) for j in range(m)}
        I = idx(m)
        vec = lambda r, s: Fraction(c[(r[0], r[1], 0)] * d[(s[0], s[1], 0)])
        B = cut2(vec)
        lhs = crosses_over(ZZ, range(m), range(m), P, 1, a, b, c, d)
        rhs = all(QQ.sub(oneT(QQ)(r, s), B(r, s)) == sum(Fraction(a[(r[0], r[1], k)] * b[(s[0], s[1], k)]) for k in range(P))
                  for r in I for s in I)
        ok &= lhs == rhs
    check("I2 on 100 random integral quadruples (m=2): Crosses body ⟺ (1 - cut₂(vecMulVec u v) = A * D), "
          "i.e. the adapter's matrix encoding is exactly the crossing predicate with q = 1", ok)
    check("I3 Consumer bullet 2 follows from bullet 3 shape: m=3, ⌊exp p⌋₊=2 would need choose(3,2)=3 ≤ 2 (false)",
          not (comb(3, 2) <= 2))
    check("I3 m=2 tightness: Crosses (Fin 2) (Fin 2) 1 1 (transport of the Bool witness) and choose(2,2) = 1 ≤ 1",
          crosses_over(ZZ, range(2), range(2), 1, 1,
                       {(i, j, 0): i - j for i in range(2) for j in range(2)},
                       {(i, j, 0): i - j for i in range(2) for j in range(2)},
                       {(i, j, 0): 1 if i == j else 0 for i in range(2) for j in range(2)},
                       {(i, j, 0): 1 if i == j else 0 for i in range(2) for j in range(2)}) and comb(2, 2) == 1)


# --------------------------------------------------------------------------
# J. Mutations: do the given controls pin the definitions down?
# --------------------------------------------------------------------------
def mutations():
    section("J. Mutations: mis-definitions that the given controls rule out")
    m = 3
    good, bad = swapT(F2), oneT(F2)
    cut1 = lambda B: B
    cut3 = lambda B: (lambda r, s: B((r[0], s[0]), (r[1], s[1])))    # rows (i,i'), columns (j,j')
    cut2t = lambda B: (lambda r, s: B((s[0], r[1]), (r[0], s[1])))   # transpose of cut₂ (same rank)
    check("J1 if cut₂ were cut 1 (identity realignment): Hyp good would FAIL (rank 9) -> `satisfier` rules it out",
          not hyp(F2, m, good, cut=cut1), "rank=%d" % trank(F2, m, cut1(good)))
    check("J2 if cut₂ were the (i,i')|(j,j') realignment: Hyp bad would HOLD (rank 1) -> `excluded` rules it out "
          "(and conjunct 1 would then be false, since rank(1 - bad) = 0)",
          hyp(F2, m, bad, cut=cut3), "rank=%d" % trank(F2, m, cut3(bad)))
    ok = True
    for _ in range(40):
        Bd = {(r, s): F5.rand() for r in idx(3) for s in idx(3)}
        Bf = lambda r, s: Bd[(r, s)]
        ok &= trank(F5, 3, cut2(Bf)) == trank(F5, 3, cut2t(Bf))
    check("J3 the only other reading of 'rows (i,j'), columns (i',j)' (its transpose) has the same rank, "
          "so Hyp is insensitive to it (40 random GF(5) tensors)", ok)
    ones = lambda r, s: 1
    check("J4 if `1` were the all-ones matrix: Hyp bad would HOLD (rank 1) -> `excluded` pins `1` to the identity",
          hyp(F2, m, ones), "rank(cut₂ J)=%d" % trank(F2, m, cut2(ones)))
    kron = lambda r, s: 1 if (r[0] == s[0] and r[1] == s[1]) else 0
    check("J5 if swap were (if r.1 = s.1)(if r.2 = s.2): it would equal 1, so `good ≠ 1` would FAIL -> `satisfier` rules it out",
          teq(m, kron, bad))
    check("J6 constants: with choose(m+1,2) instead of choose(m,2) the boundary case (m=1: 0 vs 1) and "
          "conjunct 4(c) (m=3: 3 vs 6) would both FAIL",
          trank(QQ, 1, subT(QQ, oneT(QQ), swapT(QQ))) != comb(2, 2)
          and trank(QQ, 3, subT(QQ, oneT(QQ), swapT(QQ))) != comb(4, 2))
    check("J7 direction: `rank(1 - B) ≤ choose(m,2)` (reversed inequality) is false on B = 0, m = 3 (9 > 3)",
          trank(QQ, 3, oneT(QQ)) > comb(3, 2))


def numerals():
    section("K. Consumer numerals (floating point, illustration only; the exact facts are "
            "Real.exp_zero, Real.exp_log, Nat.floor_one, Nat.floor_ofNat)")
    import math
    check("K1 exp 0 = 1 exactly, so ⌊exp 0⌋₊ = 1", math.exp(0.0) == 1.0 and math.floor(math.exp(0.0)) == 1)
    check("K1 exp (log 2) = 2 up to rounding (|err| < 1e-12); exactly 2 in ℝ, so ⌊exp (log 2)⌋₊ = 2",
          abs(math.exp(math.log(2.0)) - 2.0) < 1e-12, repr(math.exp(math.log(2.0))))
    fl = lambda x: max(0, math.floor(math.exp(x)))
    check("K2 the hypothesis ⌊exp q⌋₊ = 1 is satisfiable and bounded: q ∈ {0, 0.3, 0.69} give 1; q = -0.01 gives 0; "
          "q = 0.7 gives 2 (so it is the window 0 ≤ q < log 2, i.e. exactly one term on cut 2)",
          [fl(0.0), fl(0.3), fl(0.69), fl(-0.01), fl(0.7)] == [1, 1, 1, 0, 2])
    check("K2 ⌊exp p⌋₊ ranges over every natural number as p varies: p = -1 gives 0, p = log n + 1e-9 gives n (n=1..12)",
          fl(-1.0) == 0 and all(fl(math.log(n) + 1e-9) == n for n in range(1, 13)))


def sketch_lemma():
    section("L. Lemma used in the proof sketch of conjunct 1 (REPORT section 6)")
    # (1 - B) x at row (i,j) equals X_ij - (U Xᵀ V)_ij for X_{i'j'} = x_(i',j')
    ok = True
    for F, m in ((F5, 3), (QQ, 3), (F4, 2)):
        I = idx(m)
        for _ in range(30):
            U = [[F.rand() for _ in range(m)] for _ in range(m)]
            V = [[F.rand() for _ in range(m)] for _ in range(m)]
            X = [[F.rand() for _ in range(m)] for _ in range(m)]
            M = as_rows(m, subT(F, oneT(F), outerB(F, U, V)))
            UXtV = mat_mul(F, mat_mul(F, U, transpose(X)), V)
            for ri, (i, j) in enumerate(I):
                acc = F.zero
                for si, (i2, j2) in enumerate(I):
                    acc = F.add(acc, F.mul(M[ri][si], X[i2][j2]))
                ok &= acc == F.sub(X[i][j], UXtV[i][j])
    check("L1 the matrix 1 - B is the operator X ↦ X - U Xᵀ V on m×m arrays (random GF(5), QQ, GF(4))", ok)
    # change of coordinates X = G Z H turns (U,V) into (G⁻¹ U Hᵀ, Gᵀ V H⁻¹) and preserves the rank
    ok = True
    for F, m in ((F5, 3), (F4, 3), (QQ, 2)):
        for _ in range(30):
            U = [[F.rand() for _ in range(m)] for _ in range(m)]
            V = [[F.rand() for _ in range(m)] for _ in range(m)]
            while True:
                G = [[F.rand() for _ in range(m)] for _ in range(m)]
                Gi = mat_inv(F, G)
                if Gi is not None:
                    break
            while True:
                Hm = [[F.rand() for _ in range(m)] for _ in range(m)]
                Hi = mat_inv(F, Hm)
                if Hi is not None:
                    break
            U2 = mat_mul(F, mat_mul(F, Gi, U), transpose(Hm))
            V2 = mat_mul(F, mat_mul(F, transpose(G), V), Hi)
            ok &= (trank(F, m, subT(F, oneT(F), outerB(F, U, V)))
                   == trank(F, m, subT(F, oneT(F), outerB(F, U2, V2))))
    check("L2 rank(1 - B) is invariant under (U,V) ↦ (G⁻¹ U Hᵀ, Gᵀ V H⁻¹) (random GF(5), GF(4), QQ)", ok)
    # triangular case: a solution of X = U Xᵀ V vanishing on and above the diagonal is zero
    ok = True
    n_cases = 0
    for F, m, n in ((F2, 3, 200), (F3, 3, 200), (F5, 3, 200), (F4, 3, 200), (F5, 4, 100), (QQ, 3, 100), (QQ, 4, 30)):
        I = idx(m)
        sel = [[F.one if s == (a, b) else F.zero for s in I] for a in range(m) for b in range(m) if a <= b]
        for _ in range(n):
            U = [[F.rand() if k <= i else F.zero for k in range(m)] for i in range(m)]   # lower triangular
            V = [[F.rand() if l <= j else F.zero for j in range(m)] for l in range(m)]   # upper triangular
            M = as_rows(m, subT(F, oneT(F), outerB(F, U, V)))
            ok &= rank(F, M + sel) == m * m
            n_cases += 1
    check("L3 U lower triangular, V upper triangular: ker(1 - B) meets {X : X_ab = 0 for a ≤ b} only in 0, "
          "so dim ker ≤ m(m+1)/2 and rank(1 - B) ≥ choose(m,2)  (%d random triangular pairs)" % n_cases, ok)


def main(argv):
    if len(argv) != 2:
        sys.stderr.write("usage: python3 -I verify_spec.py <packet_dir>\n")
        sys.exit(2)
    packet = argv[1]
    print("verify_spec.py  python=%s  packet=%s" % (sys.version.split()[0], packet))
    text_checks(packet)
    self_tests()
    conj23()
    controls()
    conj4_swap()
    conj1_and_obstruction()
    own_instances()
    consumer()
    mutations()
    numerals()
    sketch_lemma()
    print("\nALL %d CHECKS PASSED in %.1fs" % (NCHECK, time.time() - T0), flush=True)


if __name__ == "__main__":
    main(sys.argv)
