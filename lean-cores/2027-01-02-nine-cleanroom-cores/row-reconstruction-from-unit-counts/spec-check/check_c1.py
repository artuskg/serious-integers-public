#!/usr/bin/env python3
"""Finite model checks for packet claim C1.

This script reads no file.  It compares two hand-written encoders:

  LeanModel  : literal transliteration of the definitions in c1/Frozen.lean
               (flip, seg, tiles, Dart, key, span, roots, Local, Balanced,
               Hyp, Linked, Cover, the conclusion of Statement,
               NontrivialCase).
  ClaimModel : written from the prose of c1/CLAIM.md, in a different style
               (interval lists, per-address counts, perfect matchings).

Output sections:
  [1] anchors       good / bad / edge must reproduce the truth values that
                    the frozen theorems satisfier / excluded / boundary state
  [2] own           one positive instance of my own, degenerate positives,
                    and one probe per hypothesis with that hypothesis removed
  [3] differential  LeanModel against ClaimModel, component by component,
                    on tree-generated instances, mutations and random data;
                    also the set {w | Linked r w} against the set of
                    label-reversing pairings of the darts
  [4] mutants       deliberately wrong variants of LeanModel must be told
                    apart from ClaimModel by the same corpus; three variants
                    that change a definition but not the statement must not
  [5] solver check  the mark solver used in [6] against brute force
  [6] exhaustive    bounded search for a counterexample to Statement

Coordinates.  Every "for all n" is evaluated on range(horizon + 3), where
horizon bounds every interval end name+1+sum(children) and every mark
support of the instance.  For n >= horizon all marks, all interval
indicators and all name counts are 0, so each quantified equation reads
0 = 0 and each bound reads 0 <= roots; the finite range is therefore exact
for the faithful encoders.
"""
import copy
import itertools
import random
import sys

FALSE_TRUE = (False, True)
FAILURES = []


def seg(a, b, n):
    """Frozen.seg, used only to write down the three frozen instances."""
    return 1 if (a <= n and n < b) else 0


class Rows(object):
    """Mirror of Frozen.Rows v k.

    source and mark are total functions in Lean.  Here source is either a
    callable or a dict with a default value; mark is either a callable
    together with mark_bound (the callable is 0 from mark_bound on) or a
    dict key -> {n: value} that is 0 elsewhere.
    """

    def __init__(self, v, k, name, root, children, degree, label,
                 source, mark, mark_bound=None, source_default=(0, 0)):
        self.v = v
        self.k = k
        self.name = list(name)
        self.root = list(root)
        self.children = [tuple(c) for c in children]
        self.degree = list(degree)
        self.label = [list(row) for row in label]
        self._source = source
        self._source_default = source_default
        self._mark = mark
        self._mark_bound = mark_bound
        self._check_shape()

    def _check_shape(self):
        assert len(self.name) == self.v
        assert len(self.root) == self.v
        assert len(self.children) == self.v
        assert len(self.degree) == self.v
        assert len(self.label) == self.v
        for i in range(self.v):
            assert type(self.name[i]) is int and self.name[i] >= 0
            assert type(self.root[i]) is bool
            assert all(type(d) is int and d >= 0 for d in self.children[i])
            assert type(self.degree[i]) is int and self.degree[i] >= 0
            assert len(self.label[i]) == self.degree[i]
            for (a, o) in self.label[i]:
                assert 0 <= a < self.k and type(o) is bool
        keys = [(a, o) for a in range(self.k) for o in FALSE_TRUE]
        if callable(self._mark):
            assert self._mark_bound is not None
            for c in keys:
                for n in range(self._mark_bound, self._mark_bound + 64):
                    assert self._mark(c, n) == 0
        else:
            for c, m in self._mark.items():
                assert 0 <= c[0] < self.k and type(c[1]) is bool
                for n, val in m.items():
                    assert type(n) is int and n >= 0
                    assert type(val) is int and val >= 0

    def src(self, c):
        if callable(self._source):
            return self._source(c)
        return self._source.get(c, self._source_default)

    def mk(self, c, n):
        if callable(self._mark):
            return self._mark(c, n)
        return self._mark.get(c, {}).get(n, 0)

    def horizon(self):
        ends = [self.name[i] + 1 + sum(self.children[i]) for i in range(self.v)]
        if callable(self._mark):
            sup = [self._mark_bound]
        else:
            sup = [n + 1 for m in self._mark.values() for n, val in m.items() if val != 0]
        return max(ends + sup + [0])

    def coords(self):
        return range(self.horizon() + 3)


# ---------------------------------------------------------------------------
# Encoder 1: literal transliteration of c1/Frozen.lean
# ---------------------------------------------------------------------------

class LeanModel(object):
    tag = "faithful"

    # def flip {k} (a : Key k) : Key k := (a.1, !a.2)
    def flip(self, c):
        return (c[0], not c[1])

    # def seg (a b n : N) : N := if a <= n /\ n < b then 1 else 0
    def seg(self, a, b, n):
        return 1 if (a <= n and n < b) else 0

    # def tiles (n a : N) : List N -> N
    #   | [] => 0
    #   | d :: ds => seg a (a+d) n + tiles n (a+d) ds
    def tiles(self, n, a, ds):
        if len(ds) == 0:
            return 0
        d = ds[0]
        return self.seg(a, a + d, n) + self.tiles(n, a + d, ds[1:])

    # abbrev Dart := Sigma i, Fin (r.degree i)
    def darts(self, r):
        return [(i, p) for i in range(r.v) for p in range(r.degree[i])]

    # def key (d : Dart r) := r.label d.1 d.2
    def key(self, r, d):
        return r.label[d[0]][d[1]]

    # def span (i) (n) := seg (r.name i) (r.name i + 1 + (r.children i).sum) n
    def span(self, r, i, n):
        return self.seg(r.name[i], r.name[i] + 1 + sum(r.children[i]), n)

    # def roots := sum i, if r.root i then 1 else 0
    def roots(self, r):
        return sum((1 if r.root[i] else 0) for i in range(r.v))

    def keys(self, r):
        return [(a, o) for a in range(r.k) for o in FALSE_TRUE]

    # Local, conjunct 1: roots r <= 1
    def local1(self, r):
        return self.roots(r) <= 1

    # Local, conjunct 2: forall d, r.source (key r d) = (r.name d.1, d.2.val)
    def local2(self, r):
        return all(r.src(self.key(r, d)) == (r.name[d[0]], d[1]) for d in self.darts(r))

    # Local, conjunct 3:
    #   forall i n, (sum a, r.mark (r.label i a) n) = tiles n (r.name i + 1) (r.children i)
    def local3(self, r):
        return all(
            sum(r.mk(r.label[i][a], n) for a in range(r.degree[i]))
            == self.tiles(n, r.name[i] + 1, r.children[i])
            for i in range(r.v) for n in r.coords())

    # Local, conjunct 4:
    #   forall i n, (sum a, r.mark (flip (r.label i a)) n) = if r.root i then 0 else span r i n
    def local4(self, r):
        return all(
            sum(r.mk(self.flip(r.label[i][a]), n) for a in range(r.degree[i]))
            == (0 if r.root[i] else self.span(r, i, n))
            for i in range(r.v) for n in r.coords())

    def Local(self, r):
        return self.local1(r) and self.local2(r) and self.local3(r) and self.local4(r)

    # def Balanced := forall c, (sum d, if key r d = c then 1 else 0)
    #                         = sum d, if flip (key r d) = c then 1 else 0
    def Balanced(self, r):
        ds = self.darts(r)
        return all(
            sum((1 if self.key(r, d) == c else 0) for d in ds)
            == sum((1 if self.flip(self.key(r, d)) == c else 0) for d in ds)
            for c in self.keys(r))

    def Hyp(self, r):
        return self.Local(r) and self.Balanced(r)

    # def Linked (w) := Function.Involutive w /\
    #                   forall d, w d != d /\ key r (w d) = flip (key r d)
    def Linked(self, r, w):
        ds = self.darts(r)
        involutive = all(w[w[d]] == d for d in ds)
        pointwise = all((w[d] != d) and (self.key(r, w[d]) == self.flip(self.key(r, d)))
                        for d in ds)
        return involutive and pointwise

    def linked_functions(self, r, literal=False):
        """All w : Dart -> Dart with Linked r w.

        literal=True walks every function.  Otherwise the candidates for
        w d are cut down by the pointwise conjunct of this same model,
        which loses no Linked function.
        """
        ds = self.darts(r)
        if literal:
            cands = [ds for _ in ds]
        else:
            cands = []
            for d in ds:
                row = []
                for e in ds:
                    if self._pointwise_at(r, {d: e}, d):
                        row.append(e)
                cands.append(row)
        size = 1
        for row in cands:
            size *= len(row)
        assert size <= 200000, "candidate product too large: %d" % size
        out = []
        for choice in itertools.product(*cands):
            w = dict(zip(ds, choice))
            if self.Linked(r, w):
                out.append(w)
        return out

    def _pointwise_at(self, r, w, d):
        return (w[d] != d) and (self.key(r, w[d]) == self.flip(self.key(r, d)))

    # Cover, first conjunct at every n
    def cover_eq(self, r):
        return all(
            sum((1 if n == r.name[i] else 0) for i in range(r.v))
            == sum((self.span(r, i, n) if r.root[i] else 0) for i in range(r.v))
            for n in r.coords())

    # Cover, second conjunct at every n
    def cover_le(self, r):
        return all(
            sum((1 if n == r.name[i] else 0) for i in range(r.v)) <= self.roots(r)
            for n in r.coords())

    def Cover(self, r):
        ok = True
        for n in r.coords():
            named = sum((1 if n == r.name[i] else 0) for i in range(r.v))
            cov = sum((self.span(r, i, n) if r.root[i] else 0) for i in range(r.v))
            ok = ok and (named == cov and named <= self.roots(r))
        return ok

    def injective(self, r):
        return all((r.name[i] != r.name[j]) or (i == j)
                   for i in range(r.v) for j in range(r.v))

    def roots_zero(self, r):
        return (self.roots(r) != 0) or (r.v == 0)

    def exists_unique_linked(self, r):
        return len(self.linked_functions(r)) == 1

    def Conclusion(self, r):
        return (self.Cover(r) and self.injective(r) and self.roots_zero(r)
                and self.exists_unique_linked(r))

    # def NontrivialCase (a : Rows 2 2) := a.degree 0 = 2 /\ a.degree 1 = 2 /\ roots a = 1 /\
    #   a.children 0 = [1] /\ exists d e, d.1 != e.1 /\ key a d = flip (key a e)
    def NontrivialCase(self, r):
        ds = self.darts(r)
        return (r.degree[0] == 2 and r.degree[1] == 2 and self.roots(r) == 1
                and r.children[0] == (1,)
                and any(d[0] != e[0] and self.key(r, d) == self.flip(self.key(r, e))
                        for d in ds for e in ds))

    def vector(self, r):
        return (self.local1(r), self.local2(r), self.local3(r), self.local4(r),
                self.Balanced(r), self.cover_eq(r), self.cover_le(r),
                self.injective(r), self.roots_zero(r), self.exists_unique_linked(r))

    def component(self, r, index):
        fns = (self.local1, self.local2, self.local3, self.local4, self.Balanced,
               self.cover_eq, self.cover_le, self.injective, self.roots_zero,
               self.exists_unique_linked)
        return fns[index](r)


# ---------------------------------------------------------------------------
# Encoder 2: written from the prose of c1/CLAIM.md
# ---------------------------------------------------------------------------

class ClaimModel(object):

    def reversal(self, label):
        address, orientation = label
        if orientation:
            return (address, False)
        return (address, True)

    def root_rows(self, r):
        return [row for row in range(r.v) if r.root[row]]

    def all_darts(self, r):
        out = []
        for row in range(r.v):
            for port in range(r.degree[row]):
                out.append((row, port))
        return out

    def child_intervals(self, a, lengths):
        """Consecutive half-open intervals of the given lengths from a+1."""
        out = []
        left = a + 1
        for length in lengths:
            right = left + length
            out.append((left, right))
            left = right
        return out

    # "Assume at most one root."
    def hyp_roots(self, r):
        return len(self.root_rows(r)) <= 1

    # "Each dart must report a label whose decoded source agrees with its
    #  name and port."
    def hyp_source(self, r):
        for (row, port) in self.all_darts(r):
            decoded_name, decoded_port = r.src(r.label[row][port])
            if decoded_name != r.name[row]:
                return False
            if decoded_port != port:
                return False
        return True

    # "For a row named a with child lengths l1..lh the sum of the
    #  contributions on its darts at n equals the number of consecutive
    #  half-open intervals of these lengths, starting at a+1, that contain n."
    def hyp_contrib(self, r):
        for row in range(r.v):
            intervals = self.child_intervals(r.name[row], r.children[row])
            for n in r.coords():
                total = 0
                for port in range(r.degree[row]):
                    total += r.mk(r.label[row][port], n)
                containing = len([1 for (lo, hi) in intervals if lo <= n < hi])
                if total != containing:
                    return False
        return True

    # "On their reversed labels that sum is zero for a root, and otherwise
    #  the indicator of [a, a+1+sum l)."
    def hyp_reversed(self, r):
        for row in range(r.v):
            a = r.name[row]
            stop = a + 1
            for length in r.children[row]:
                stop += length
            for n in r.coords():
                total = 0
                for port in range(r.degree[row]):
                    total += r.mk(self.reversal(r.label[row][port]), n)
                if r.root[row]:
                    expected = 0
                elif a <= n < stop:
                    expected = 1
                else:
                    expected = 0
                if total != expected:
                    return False
        return True

    # "At each address, the numbers of darts posting the two orientations
    #  are equal."
    def hyp_balanced(self, r):
        posted = [r.label[row][port] for (row, port) in self.all_darts(r)]
        for address in range(r.k):
            if posted.count((address, False)) != posted.count((address, True)):
                return False
        return True

    def root_intervals(self, r):
        out = []
        for row in self.root_rows(r):
            a = r.name[row]
            out.append((a, a + 1 + sum(r.children[row])))
        return out

    # "at every n, the number of rows named n equals the number of root
    #  intervals containing n"
    def concl_eq(self, r):
        intervals = self.root_intervals(r)
        for n in r.coords():
            named = r.name.count(n)
            containing = len([1 for (lo, hi) in intervals if lo <= n < hi])
            if named != containing:
                return False
        return True

    # "... and is at most the number of roots."
    def concl_le(self, r):
        for n in r.coords():
            if r.name.count(n) > len(self.root_rows(r)):
                return False
        return True

    # "The names are injective."
    def concl_inj(self, r):
        return len(set(r.name)) == r.v

    # "Zero roots implies zero rows."
    def concl_zero(self, r):
        if len(self.root_rows(r)) == 0:
            return r.v == 0
        return True

    # "There exists exactly one fixed-point-free involution of the physical
    #  darts sending every label to its reversal."  A fixed-point-free
    #  involution is a partition of the darts into pairs; count the
    #  partitions whose pairs carry mutually reversed labels.
    def pairing_list(self, r):
        darts = self.all_darts(r)
        lab = {d: r.label[d[0]][d[1]] for d in darts}

        def build(rest):
            if not rest:
                return [frozenset()]
            first = rest[0]
            out = []
            for j in range(1, len(rest)):
                other = rest[j]
                if lab[other] == self.reversal(lab[first]) and lab[first] == self.reversal(lab[other]):
                    pair = frozenset((first, other))
                    for tail in build(rest[1:j] + rest[j + 1:]):
                        out.append(tail | frozenset((pair,)))
            return out

        return build(darts)

    def pairings(self, r):
        return len(self.pairing_list(r))

    def concl_unique_involution(self, r):
        return self.pairings(r) == 1

    def vector(self, r):
        return (self.hyp_roots(r), self.hyp_source(r), self.hyp_contrib(r),
                self.hyp_reversed(r), self.hyp_balanced(r), self.concl_eq(r),
                self.concl_le(r), self.concl_inj(r), self.concl_zero(r),
                self.concl_unique_involution(r))


COMPONENTS = ("H1 at most one root", "H2 decoded source", "H3 contributions",
              "H4 reversed contributions", "H5 balance", "Ca rows named n = root cover",
              "Cb rows named n <= roots", "Cc names injective", "Cd no root, no row",
              "Ce exactly one involution")


# ---------------------------------------------------------------------------
# Deliberately wrong variants of LeanModel (section [4])
# ---------------------------------------------------------------------------

class MutTilesFromA(LeanModel):
    tag = "tiles start at a instead of a+1"
    index = 2

    def local3(self, r):
        return all(
            sum(r.mk(r.label[i][a], n) for a in range(r.degree[i]))
            == self.tiles(n, r.name[i], r.children[i])
            for i in range(r.v) for n in r.coords())


class MutTilesNotConsecutive(LeanModel):
    tag = "every child interval starts at a+1"
    index = 2

    def tiles(self, n, a, ds):
        return sum(self.seg(a, a + d, n) for d in ds)


class MutSegClosed(LeanModel):
    tag = "seg closed on the right (n <= b)"
    index = 2

    def seg(self, a, b, n):
        return 1 if (a <= n and n <= b) else 0


class MutSpanShort(LeanModel):
    tag = "span is [a, a+sum) instead of [a, a+1+sum)"
    index = 3

    def span(self, r, i, n):
        return self.seg(r.name[i], r.name[i] + sum(r.children[i]), n)


class MutRootBranchSwapped(LeanModel):
    tag = "reversed sum: span for a root, 0 otherwise"
    index = 3

    def local4(self, r):
        return all(
            sum(r.mk(self.flip(r.label[i][a]), n) for a in range(r.degree[i]))
            == (self.span(r, i, n) if r.root[i] else 0)
            for i in range(r.v) for n in r.coords())


class MutNoFlipInLocal4(LeanModel):
    tag = "reversed sum taken on the labels themselves"
    index = 3

    def local4(self, r):
        return all(
            sum(r.mk(r.label[i][a], n) for a in range(r.degree[i]))
            == (0 if r.root[i] else self.span(r, i, n))
            for i in range(r.v) for n in r.coords())


class MutSourceNameOnly(LeanModel):
    tag = "source compared on the name only"
    index = 1

    def local2(self, r):
        return all(r.src(self.key(r, d))[0] == r.name[d[0]] for d in self.darts(r))


class MutRootsLeTwo(LeanModel):
    tag = "roots <= 2"
    index = 0

    def local1(self, r):
        return self.roots(r) <= 2


class MutBalancedTotals(LeanModel):
    tag = "balance of orientation totals, not per address"
    index = 4

    def Balanced(self, r):
        ds = self.darts(r)
        return (sum(1 for d in ds if not self.key(r, d)[1])
                == sum(1 for d in ds if self.key(r, d)[1]))


class MutCoverNonRoot(LeanModel):
    tag = "cover summed over non-root rows"
    index = 5

    def cover_eq(self, r):
        return all(
            sum((1 if n == r.name[i] else 0) for i in range(r.v))
            == sum((0 if r.root[i] else self.span(r, i, n)) for i in range(r.v))
            for n in r.coords())


class MutCoverChildIntervals(LeanModel):
    tag = "cover by the root's child intervals (tiles)"
    index = 5

    def cover_eq(self, r):
        return all(
            sum((1 if n == r.name[i] else 0) for i in range(r.v))
            == sum((self.tiles(n, r.name[i] + 1, r.children[i]) if r.root[i] else 0)
                   for i in range(r.v))
            for n in r.coords())


class MutCoverLeOne(LeanModel):
    tag = "rows named n <= 1 instead of <= roots"
    index = 6

    def cover_le(self, r):
        return all(
            sum((1 if n == r.name[i] else 0) for i in range(r.v)) <= 1
            for n in r.coords())


class MutRootsZeroConverse(LeanModel):
    tag = "v = 0 -> roots = 0 instead of roots = 0 -> v = 0"
    index = 8

    def roots_zero(self, r):
        return (r.v != 0) or (self.roots(r) == 0)


class MutExistsOnly(LeanModel):
    tag = "exists w instead of exists unique w"
    index = 9

    def exists_unique_linked(self, r):
        return len(self.linked_functions(r)) >= 1


class MutLinkedSameLabel(LeanModel):
    tag = "Linked keeps the label instead of reversing it"
    index = 9

    def Linked(self, r, w):
        ds = self.darts(r)
        involutive = all(w[w[d]] == d for d in ds)
        pointwise = all((w[d] != d) and (self.key(r, w[d]) == self.key(r, d)) for d in ds)
        return involutive and pointwise

    def _pointwise_at(self, r, w, d):
        return (w[d] != d) and (self.key(r, w[d]) == self.key(r, d))


MUTANTS = (MutTilesFromA, MutTilesNotConsecutive, MutSegClosed, MutSpanShort,
           MutRootBranchSwapped, MutNoFlipInLocal4, MutSourceNameOnly, MutRootsLeTwo,
           MutBalancedTotals, MutCoverNonRoot, MutCoverChildIntervals, MutCoverLeOne,
           MutRootsZeroConverse, MutExistsOnly, MutLinkedSameLabel)


# Variants that change a definition without changing what Statement says.

class VarLinkedNotInvolutive(LeanModel):
    """Linked without Function.Involutive.  The predicate is weaker (more
    functions satisfy it when a label is posted twice), yet "exactly one
    function satisfies it" has the same truth value: with N(c) darts
    posting c, the pointwise condition has prod_d N(flip (key d))
    solutions, which is 1 iff every posted label and its reversal are
    posted exactly once, and that is also when exactly one pairing exists."""
    tag = "Linked without Function.Involutive"

    def Linked(self, r, w):
        ds = self.darts(r)
        return all((w[d] != d) and (self.key(r, w[d]) == self.flip(self.key(r, d)))
                   for d in ds)


class VarLinkedNoFixedPointClause(LeanModel):
    """Linked without the clause w d != d.  flip c != c, so the label
    clause already forbids fixed points: the same functions qualify."""
    tag = "Linked without the clause w d != d"

    def Linked(self, r, w):
        ds = self.darts(r)
        involutive = all(w[w[d]] == d for d in ds)
        pointwise = all(self.key(r, w[d]) == self.flip(self.key(r, d)) for d in ds)
        return involutive and pointwise

    def _pointwise_at(self, r, w, d):
        return self.key(r, w[d]) == self.flip(self.key(r, d))


class VarBalancedOneOrientation(LeanModel):
    """Balanced quantified over the keys (a, false) only: one equation per
    address, which is how the claim words it."""
    tag = "Balanced over keys (a,false) only"

    def Balanced(self, r):
        ds = self.darts(r)
        return all(
            sum((1 if self.key(r, d) == c else 0) for d in ds)
            == sum((1 if self.flip(self.key(r, d)) == c else 0) for d in ds)
            for c in self.keys(r) if not c[1])


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def fmt(vec):
    text = "".join("T" if b else "F" for b in vec)
    return text[:5] + "|" + text[5:]


def expect(label, got, want):
    status = "ok" if got == want else "MISMATCH"
    print("  %-62s got=%-5s want=%-5s %s" % (label, got, want, status))
    if got != want:
        FAILURES.append(label)


def show_pairs(w):
    seen = set()
    parts = []
    for d in sorted(w):
        if d in seen:
            continue
        e = w[d]
        seen.add(d)
        seen.add(e)
        parts.append("(%d,%d)<->(%d,%d)" % (d[0], d[1], e[0], e[1]))
    return " ".join(parts) if parts else "(empty function)"


def describe(tag, r, lean, claim, literal_limit=5):
    ds = lean.darts(r)
    print("%s: v=%d k=%d darts=%d" % (tag, r.v, r.k, len(ds)))
    print("  names=%s roots=%s children=%s" % (
        r.name, ["T" if x else "F" for x in r.root], [list(c) for c in r.children]))
    for i in range(r.v):
        print("  row %d labels: %s" % (i, " ".join(
            "(%d,%s)" % (a, "T" if o else "F") for (a, o) in r.label[i]) or "-"))
    lv = lean.vector(r)
    cv = claim.vector(r)
    print("  LeanModel  H1..H5|Ca..Ce = %s" % fmt(lv))
    print("  ClaimModel H1..H5|Ca..Ce = %s" % fmt(cv))
    expect("%s: encoders agree on all ten components" % tag, lv == cv, True)
    table = []
    for n in r.coords():
        named = sum((1 if n == r.name[i] else 0) for i in range(r.v))
        cov = sum((lean.span(r, i, n) if r.root[i] else 0) for i in range(r.v))
        table.append("n=%d:%d/%d" % (n, named, cov))
    print("  rows named n / root cover: %s" % " ".join(table))
    ws = lean.linked_functions(r)
    print("  Linked functions (prefiltered enumeration): %d" % len(ws))
    if len(ds) <= literal_limit:
        wl = lean.linked_functions(r, literal=True)
        print("  Linked functions (all %d functions walked): %d" % (len(ds) ** len(ds), len(wl)))
        expect("%s: literal and prefiltered enumerations agree" % tag, len(wl), len(ws))
    print("  pairings counted by ClaimModel: %d" % claim.pairings(r))
    for w in ws[:3]:
        print("  w = %s" % show_pairs(w))
    return lv, cv


# ---------------------------------------------------------------------------
# [1] the three frozen instances
# ---------------------------------------------------------------------------

def build_good():
    # name := fun i => i.val+1 ; root := fun i => decide (i = 0)
    # children := fun i => if i = 0 then [1] else [] ; degree := fun _ => 2
    # label := fun i p => (p, decide (i = 1))
    # source := fun c => (if c.2 then 2 else 1, c.1.val)
    # mark := fun c n => if c = (0,false) then seg 2 3 n else 0
    return Rows(
        v=2, k=2,
        name=[i + 1 for i in range(2)],
        root=[(i == 0) for i in range(2)],
        children=[((1,) if i == 0 else ()) for i in range(2)],
        degree=[2 for _ in range(2)],
        label=[[(p, (i == 1)) for p in range(2)] for i in range(2)],
        source=lambda c: ((2 if c[1] else 1), c[0]),
        mark=lambda c, n: (seg(2, 3, n) if c == (0, False) else 0),
        mark_bound=3)


def build_bad():
    # name := fun _ => 1 ; root := fun _ => true ; children := fun _ => [1]
    # degree := fun _ => 1 ; label := fun _ p => (p,false)
    # source := fun c => (if c.2 then 2 else 1, c.1.val)
    # mark := fun c n => if c.2 then 0 else seg 2 3 n
    return Rows(
        v=1, k=1,
        name=[1], root=[True], children=[(1,)], degree=[1],
        label=[[(p, False) for p in range(1)]],
        source=lambda c: ((2 if c[1] else 1), c[0]),
        mark=lambda c, n: (0 if c[1] else seg(2, 3, n)),
        mark_bound=3)


def build_edge():
    # name := fun _ => 1 ; root := fun _ => true ; children := fun _ => []
    # degree := fun _ => 2 ; label := fun _ p => (0,decide (p.val = 1))
    # source := fun c => (1, if c.2 then 1 else 0) ; mark := fun _ _ => 0
    return Rows(
        v=1, k=1,
        name=[1], root=[True], children=[()], degree=[2],
        label=[[(0, (p == 1)) for p in range(2)]],
        source=lambda c: (1, (1 if c[1] else 0)),
        mark=lambda c, n: 0,
        mark_bound=0)


def section_anchors(lean, claim):
    print("[1] anchors: the three frozen instances")
    good = build_good()
    lv, cv = describe("good", good, lean, claim)
    expect("satisfier: NontrivialCase good", lean.NontrivialCase(good), True)
    expect("satisfier: Hyp good", lean.Hyp(good), True)
    expect("good: claim hypotheses all hold", all(cv[:5]), True)
    expect("good: Statement conclusion holds", lean.Conclusion(good), True)
    expect("good: claim conclusions all hold", all(cv[5:]), True)
    bad = build_bad()
    lv, cv = describe("bad", bad, lean, claim)
    expect("excluded: Hyp bad", lean.Hyp(bad), False)
    expect("boundary: Local bad", lean.Local(bad), True)
    expect("bad: Balanced bad", lean.Balanced(bad), False)
    expect("bad: only the balance hypothesis fails (claim reading)", cv[:5],
           (True, True, True, True, False))
    expect("bad: Statement conclusion holds", lean.Conclusion(bad), False)
    expect("bad: Cover fails", lean.Cover(bad), False)
    expect("bad: some Linked function exists", len(lean.linked_functions(bad)) >= 1, False)
    edge = build_edge()
    lv, cv = describe("edge", edge, lean, claim)
    expect("boundary: Hyp edge", lean.Hyp(edge), True)
    expect("edge: claim hypotheses all hold", all(cv[:5]), True)
    expect("edge: Statement conclusion holds", lean.Conclusion(edge), True)
    expect("edge: claim conclusions all hold", all(cv[5:]), True)
    print()
    return good, bad, edge


# ---------------------------------------------------------------------------
# [2] instances of my own
# ---------------------------------------------------------------------------

def build_mine():
    """Tree 3 -> (4 -> 5), 6 with a chord 5--6, a loop at 4, a zero-length
    child entry, an unused address, mixed orientation of the parent end and
    physical rows out of name order."""
    T, F = True, False
    return Rows(
        v=4, k=6,
        name=[5, 3, 6, 4],
        root=[F, T, F, F],
        children=[(), (2, 0, 1), (), (1,)],
        degree=[2, 2, 2, 4],
        label=[
            [(2, T), (3, F)],                    # row 0, named 5
            [(0, T), (1, F)],                    # row 1, named 3, the root
            [(1, T), (3, T)],                    # row 2, named 6
            [(0, F), (2, F), (4, F), (4, T)],    # row 3, named 4
        ],
        source={
            (2, T): (5, 0), (3, F): (5, 1),
            (0, T): (3, 0), (1, F): (3, 1),
            (1, T): (6, 0), (3, T): (6, 1),
            (0, F): (4, 0), (2, F): (4, 1), (4, F): (4, 2), (4, T): (4, 3),
        },
        mark={
            (0, T): {4: 1, 5: 1},    # parent end of 3 -> 4, child interval [4,6)
            (1, F): {6: 1},          # parent end of 3 -> 6, child interval [6,7)
            (2, F): {5: 1},          # parent end of 4 -> 5, child interval [5,6)
        })


def build_probes():
    T, F = True, False
    probes = []
    # degenerate positives
    probes.append(("empty group v=0 k=3", Rows(
        v=0, k=3, name=[], root=[], children=[], degree=[], label=[], source={}, mark={}),
        "TTTTT|TTTTT"))
    probes.append(("lone root, k=0, child lengths [0,0]", Rows(
        v=1, k=0, name=[7], root=[T], children=[(0, 0)], degree=[0], label=[[]],
        source={}, mark={}),
        "TTTTT|TTTTT"))
    # one probe per hypothesis: that hypothesis fails, the other four hold,
    # and the conclusion fails
    probes.append(("no H1: two port-free roots, both named 1", Rows(
        v=2, k=0, name=[1, 1], root=[T, T], children=[(), ()], degree=[0, 0],
        label=[[], []], source={}, mark={}),
        "FTTTT|TTFTT"))
    probes.append(("no H2: root with labels F F T T at one address", Rows(
        v=1, k=1, name=[1], root=[T], children=[()], degree=[4],
        label=[[(0, F), (0, F), (0, T), (0, T)]],
        source={(0, F): (1, 0), (0, T): (1, 2)}, mark={}),
        "TFTTT|TTTTF"))
    probes.append(("no H3: rootless loop that pays its own span", Rows(
        v=1, k=1, name=[1], root=[F], children=[()], degree=[2],
        label=[[(0, F), (0, T)]],
        source={(0, F): (1, 0), (0, T): (1, 1)}, mark={(0, F): {1: 1}}),
        "TTFTT|FFTFT"))
    probes.append(("no H4: one port-free row that is not a root", Rows(
        v=1, k=0, name=[1], root=[F], children=[()], degree=[0], label=[[]],
        source={}, mark={}),
        "TTTFT|FFTFT"))
    probes.append(("no H5: two non-root twins named 1, same label", Rows(
        v=2, k=1, name=[1, 1], root=[F, F], children=[(), ()], degree=[1, 1],
        label=[[(0, T)], [(0, T)]],
        source={(0, T): (1, 0)}, mark={(0, F): {1: 1}}),
        "TTTTF|FFFFF"))
    return probes


def section_own(lean, claim):
    print("[2] instances of my own")
    mine = build_mine()
    lv, cv = describe("mine", mine, lean, claim)
    expect("mine: Hyp", lean.Hyp(mine), True)
    expect("mine: claim hypotheses all hold", all(cv[:5]), True)
    expect("mine: Statement conclusion holds", lean.Conclusion(mine), True)
    expect("mine: claim conclusions all hold", all(cv[5:]), True)
    probes = build_probes()
    for tag, r, want in probes:
        lv, cv = describe(tag, r, lean, claim)
        expect("%s: expected pattern %s" % (tag, want), fmt(lv), want)
        if "F" in want[:5]:
            expect("%s: Hyp fails and the conclusion fails" % tag,
                   (lean.Hyp(r), lean.Conclusion(r)), (False, False))
    print()
    return mine, [r for (_, r, _) in probes]


# ---------------------------------------------------------------------------
# [3] differential test
# ---------------------------------------------------------------------------

def tree_spec(rng, max_rows=6, max_extra=3):
    """A rooted ordered tree in preorder numbering with marks as described
    in the last paragraph of the claim, plus unmarked chords and loops."""
    nrows = rng.randint(1, max_rows)
    parent = [None] + [rng.randrange(0, j) for j in range(1, nrows)]
    kids = [[] for _ in range(nrows)]
    for j in range(1, nrows):
        kids[parent[j]].append(j)
    for lst in kids:
        rng.shuffle(lst)
    order = []
    size = [0] * nrows

    def visit(u):
        order.append(u)
        total = 1
        for c in kids[u]:
            total += visit(c)
        size[u] = total
        return total

    visit(0)
    base = rng.randint(0, 3)
    pre = [0] * nrows
    for idx, u in enumerate(order):
        pre[u] = base + idx
    rowof = list(range(nrows))
    rng.shuffle(rowof)
    edges = []
    for c in range(1, nrows):
        u = parent[c]
        edges.append((rowof[u], rowof[c], dict((n, 1) for n in range(pre[c], pre[c] + size[c]))))
    for _ in range(rng.randint(0, max_extra)):
        edges.append((rng.randrange(nrows), rng.randrange(nrows), {}))
    k = len(edges) + rng.randint(0, 2)
    addresses = rng.sample(range(k), len(edges))
    ends = [[] for _ in range(nrows)]
    for (ra, rb, m), addr in zip(edges, addresses):
        o = rng.random() < 0.5
        ends[ra].append(((addr, o), m))
        ends[rb].append(((addr, not o), {}))
    name = [0] * nrows
    root = [False] * nrows
    children = [()] * nrows
    for u in range(nrows):
        i = rowof[u]
        name[i] = pre[u]
        root[i] = (u == 0)
        lens = [size[c] for c in kids[u]]
        if rng.random() < 0.3:
            for _ in range(rng.randint(1, 2)):
                lens.insert(rng.randint(0, len(lens)), 0)
        children[i] = tuple(lens)
    label = []
    source = {}
    mark = {}
    for i in range(nrows):
        rng.shuffle(ends[i])
        label.append([key for (key, _) in ends[i]])
        for p, (key, m) in enumerate(ends[i]):
            source[key] = (name[i], p)
            if m:
                mark[key] = dict(m)
    return dict(v=nrows, k=k, name=name, root=root, children=children,
                degree=[len(x) for x in label], label=label, source=source, mark=mark)


def random_spec(rng):
    v = rng.randint(0, 3)
    k = rng.randint(0, 2)
    keys = [(a, o) for a in range(k) for o in FALSE_TRUE]
    name = [rng.randint(0, 3) for _ in range(v)]
    root = [rng.random() < 0.4 for _ in range(v)]
    children = [tuple(rng.randint(0, 2) for _ in range(rng.randint(0, 2))) for _ in range(v)]
    degree = [(rng.randint(0, 3) if k > 0 else 0) for _ in range(v)]
    label = [[rng.choice(keys) for _ in range(degree[i])] for i in range(v)]
    source = {}
    for i in range(v):
        for p in range(degree[i]):
            if rng.random() < 0.8:
                source[label[i][p]] = (name[i], p)
    for c in keys:
        if rng.random() < 0.2:
            source[c] = (rng.randint(0, 3), rng.randint(0, 2))
    mark = {}
    for c in keys:
        m = {}
        for n in range(7):
            if rng.random() < 0.25:
                m[n] = 1
        if m:
            mark[c] = m
    return dict(v=v, k=k, name=name, root=root, children=children, degree=degree,
                label=label, source=source, mark=mark)


def mutate(rng, spec):
    s = copy.deepcopy(spec)
    v, k = s["v"], s["k"]
    keys = [(a, o) for a in range(k) for o in FALSE_TRUE]
    darts = [(i, p) for i in range(v) for p in range(s["degree"][i])]
    kinds = ["name", "name_copy", "root", "child", "label", "swap", "mark", "source",
             "drop_port", "add_port", "dup_row", "drop_row"]
    rng.shuffle(kinds)
    for kind in kinds:
        if kind == "name" and v > 0:
            i = rng.randrange(v)
            new = s["name"][i] + rng.choice((-1, 1))
            if new < 0:
                new = s["name"][i] + 1
            s["name"][i] = new
            return s, kind
        if kind == "name_copy" and v > 1:
            i, j = rng.sample(range(v), 2)
            if s["name"][i] != s["name"][j]:
                s["name"][i] = s["name"][j]
                return s, kind
        if kind == "root" and v > 0:
            i = rng.randrange(v)
            s["root"][i] = not s["root"][i]
            return s, kind
        if kind == "child" and v > 0:
            i = rng.randrange(v)
            lst = list(s["children"][i])
            roll = rng.random()
            if lst and roll < 0.4:
                j = rng.randrange(len(lst))
                new = lst[j] + rng.choice((-1, 1))
                lst[j] = new if new >= 0 else lst[j] + 1
            elif lst and roll < 0.6:
                lst.pop(rng.randrange(len(lst)))
            else:
                lst.insert(rng.randint(0, len(lst)), rng.randint(1, 2))
            s["children"][i] = tuple(lst)
            return s, kind
        if kind == "label" and darts and len(keys) > 1:
            i, p = rng.choice(darts)
            old = s["label"][i][p]
            s["label"][i][p] = rng.choice([c for c in keys if c != old])
            return s, kind
        if kind == "swap" and len(darts) > 1:
            (i, p), (j, q) = rng.sample(darts, 2)
            if s["label"][i][p] != s["label"][j][q]:
                s["label"][i][p], s["label"][j][q] = s["label"][j][q], s["label"][i][p]
                return s, kind
        if kind == "mark" and keys:
            c = rng.choice(keys)
            top = max([s["name"][i] + 1 + sum(s["children"][i]) for i in range(v)] + [1])
            n = rng.randrange(top + 1)
            m = s["mark"].setdefault(c, {})
            if m.get(n, 0) > 0:
                m[n] = 0 if rng.random() < 0.7 else m[n] + 1
            else:
                m[n] = 1 if rng.random() < 0.8 else 2
            return s, kind
        if kind == "source" and keys:
            c = rng.choice(keys)
            old = s["source"].get(c, (0, 0))
            if rng.random() < 0.5:
                s["source"][c] = (old[0] + 1, old[1])
            else:
                s["source"][c] = (old[0], old[1] + 1)
            return s, kind
        if kind == "drop_port" and darts:
            i = rng.choice([i for i in range(v) if s["degree"][i] > 0])
            s["label"][i].pop()
            s["degree"][i] -= 1
            return s, kind
        if kind == "add_port" and v > 0 and keys:
            i = rng.randrange(v)
            s["label"][i].append(rng.choice(keys))
            s["degree"][i] += 1
            return s, kind
        if kind == "dup_row" and v > 0:
            i = rng.randrange(v)
            s["name"].append(s["name"][i])
            s["root"].append(s["root"][i])
            s["children"].append(s["children"][i])
            s["degree"].append(s["degree"][i])
            s["label"].append(list(s["label"][i]))
            s["v"] = v + 1
            return s, kind
        if kind == "drop_row" and v > 0:
            i = rng.randrange(v)
            for field in ("name", "root", "children", "degree", "label"):
                s[field].pop(i)
            s["v"] = v - 1
            return s, kind
    return s, "none"


PRODUCT_CAP = 20000


def within_cap(spec):
    """Keep the brute-force walk over candidate functions small: the number
    of functions that send every dart to a dart with the reversed label
    (and, for one mutant, to another dart with the same label) must not
    exceed PRODUCT_CAP.  Instances beyond the cap are not put in the
    corpus; this bounds label multiplicities, nothing else."""
    labels = [lab for row in spec["label"] for lab in row]
    reverse = 1
    same = 1
    for lab in labels:
        reverse *= labels.count((lab[0], not lab[1]))
        same *= max(labels.count(lab) - 1, 0)
    return reverse <= PRODUCT_CAP and same <= PRODUCT_CAP


def build_corpus(seed, trees, randoms):
    rng = random.Random(seed)
    corpus = []
    rejected = 0

    def mutated_within_cap(spec):
        nonlocal rejected
        for _ in range(20):
            candidate, kind = mutate(rng, spec)
            if within_cap(candidate):
                return candidate
            rejected += 1
        return spec

    for _ in range(trees):
        spec = tree_spec(rng)
        assert within_cap(spec)
        corpus.append(("tree", Rows(**spec)))
        current = spec
        for depth in range(3):
            current = mutated_within_cap(current)
            corpus.append(("tree+%d" % (depth + 1), Rows(**current)))
    for _ in range(randoms):
        spec = random_spec(rng)
        while not within_cap(spec):
            rejected += 1
            spec = random_spec(rng)
        corpus.append(("random", Rows(**spec)))
        corpus.append(("random+1", Rows(**mutated_within_cap(spec))))
    return corpus, rejected


def section_differential(lean, claim, corpus, extra, rejected):
    print("[3] differential test, LeanModel against ClaimModel")
    print("  candidate instances left out by the enumeration cap (%d): %d" % (
        PRODUCT_CAP, rejected))
    trees = [r for (kind, r) in corpus if kind == "tree"]
    trees_hyp = sum(1 for r in trees if lean.Hyp(r) and all(claim.vector(r)[:5]))
    trees_concl = sum(1 for r in trees if lean.Conclusion(r) and all(claim.vector(r)[5:]))
    print("  tree instances marked as in the last paragraph of the claim: %d" % len(trees))
    print("    rows up to %d, darts up to %d, addresses up to %d" % (
        max(r.v for r in trees), max(len(lean.darts(r)) for r in trees),
        max(r.k for r in trees)))
    expect("tree instances satisfying Hyp (both encoders)", trees_hyp, len(trees))
    expect("tree instances satisfying the conclusion (both encoders)", trees_concl, len(trees))
    by_kind = {}
    agree = [[0, 0] for _ in COMPONENTS]
    mismatches = 0
    hyp_true = 0
    hyp_true_concl_true = 0
    vectors = []
    pairing_counts = []
    set_mismatches = 0
    count_hist = {}
    for kind, r in list(corpus) + [("fixed", x) for x in extra]:
        lv = lean.vector(r)
        cv = claim.vector(r)
        vectors.append(cv)
        lean_sets = set()
        for w in lean.linked_functions(r):
            lean_sets.add(frozenset(frozenset((d, w[d])) for d in w))
        claim_sets = set(claim.pairing_list(r))
        pairing_counts.append(len(claim_sets))
        bucket = min(len(claim_sets), 3)
        count_hist[bucket] = count_hist.get(bucket, 0) + 1
        if lean_sets != claim_sets:
            set_mismatches += 1
        by_kind[kind] = by_kind.get(kind, 0) + 1
        for j in range(len(COMPONENTS)):
            if lv[j] != cv[j]:
                mismatches += 1
                if mismatches <= 5:
                    print("  MISMATCH on %s: lean=%s claim=%s names=%s" % (
                        COMPONENTS[j], fmt(lv), fmt(cv), r.name))
            else:
                agree[j][0 if lv[j] else 1] += 1
        if all(lv[:5]):
            hyp_true += 1
            if all(lv[5:]):
                hyp_true_concl_true += 1
    total = len(vectors)
    print("  instances: %d  (%s)" % (total, ", ".join(
        "%s %d" % (key, by_kind[key]) for key in sorted(by_kind))))
    for j, text in enumerate(COMPONENTS):
        print("  %-30s agree true %5d  agree false %5d" % (text, agree[j][0], agree[j][1]))
    expect("component mismatches over the corpus", mismatches, 0)
    print("  instances by number of label-reversing pairings: none %d, one %d, two %d, more %d" % (
        count_hist.get(0, 0), count_hist.get(1, 0), count_hist.get(2, 0), count_hist.get(3, 0)))
    expect("instances where {w | Linked r w} differs from the set of pairings",
           set_mismatches, 0)
    print("  instances with Hyp: %d; of these with the full conclusion: %d" % (
        hyp_true, hyp_true_concl_true))
    expect("Hyp implies the conclusion on every corpus instance",
           hyp_true == hyp_true_concl_true, True)
    for j in range(len(COMPONENTS)):
        expect("component %s takes both truth values" % COMPONENTS[j][:2],
               agree[j][0] > 0 and agree[j][1] > 0, True)
    print()
    return vectors, pairing_counts


def section_mutants(lean, corpus, extra, vectors, pairing_counts):
    print("[4] mutation test: wrong variants of LeanModel against ClaimModel")
    items = [r for (_, r) in corpus] + list(extra)
    for cls in MUTANTS:
        model = cls()
        j = cls.index
        killed = 0
        for pos, r in enumerate(items):
            if model.component(r, j) != vectors[pos][j]:
                killed += 1
        print("  %-52s component %s: told apart on %5d instances" % (
            cls.tag, COMPONENTS[j][:2], killed))
        expect("mutant detected: %s" % cls.tag, killed > 0, True)
    print("  variants that must leave the truth value of Statement unchanged:")
    model = VarLinkedNotInvolutive()
    truth = 0
    count = 0
    for pos, r in enumerate(items):
        ws = model.linked_functions(r)
        if (len(ws) == 1) != vectors[pos][9]:
            truth += 1
        if len(ws) != pairing_counts[pos]:
            count += 1
    print("  %-52s more functions on %d instances" % (model.tag, count))
    expect("%s: predicate differs somewhere" % model.tag, count > 0, True)
    expect("%s: 'exactly one' changes on" % model.tag, truth, 0)
    model = VarLinkedNoFixedPointClause()
    count = 0
    for pos, r in enumerate(items):
        if len(model.linked_functions(r)) != pairing_counts[pos]:
            count += 1
    expect("%s: function count changes on" % model.tag, count, 0)
    model = VarBalancedOneOrientation()
    count = 0
    for pos, r in enumerate(items):
        if model.Balanced(r) != vectors[pos][4]:
            count += 1
    expect("%s: truth value changes on" % model.tag, count, 0)
    grid = 0
    bad_grid = 0
    for length in range(5):
        for ds in itertools.product(range(4), repeat=length):
            for a in range(6):
                for n in range(a + sum(ds) + 3):
                    grid += 1
                    if lean.tiles(n, a, ds) != lean.seg(a, a + sum(ds), n):
                        bad_grid += 1
    print("  tiles n a ds against seg a (a + sum ds) n on %d argument triples" % grid)
    expect("tiles differs from the indicator of [a, a + sum ds) on", bad_grid, 0)
    print()


# ---------------------------------------------------------------------------
# [5] and [6]: solver for "some (source, mark) satisfies Hyp" on a skeleton
# ---------------------------------------------------------------------------

def achievable_codes(v, k, degree, label, lean):
    """Which right-hand-side patterns can one coordinate n realise?

    Unknowns x_c in N, one per key c.  Equations at a fixed coordinate:
      sum_p x[label i p]        = T_i   (Local, conjunct 3)
      sum_p x[flip (label i p)] = U_i   (Local, conjunct 4)
    with T_i, U_i in {0,1}.  A key that occurs on a left-hand side is at
    most 1 in any solution; a key that occurs on no left-hand side can be
    set to 0.  So x in {0,1}^keys loses no solvable pattern.  The pattern
    is packed as sum_i (T_i + 2 U_i) 4^i.
    """
    keys = [(a, o) for a in range(k) for o in FALSE_TRUE]
    idx = {c: j for j, c in enumerate(keys)}
    lhs3 = [[idx[label[i][p]] for p in range(degree[i])] for i in range(v)]
    lhs4 = [[idx[lean.flip(label[i][p])] for p in range(degree[i])] for i in range(v)]
    out = {}
    for x in itertools.product((0, 1), repeat=len(keys)):
        code = 0
        ok = True
        for i in range(v):
            t = 0
            for j in lhs3[i]:
                t += x[j]
            u = 0
            for j in lhs4[i]:
                u += x[j]
            if t > 1 or u > 1:
                ok = False
                break
            code += (t + 2 * u) * (4 ** i)
        if ok and code not in out:
            out[code] = x
    return out


def row_code(lean, name, root, children, nmax, weight):
    """Per coordinate n < nmax the packed right-hand sides of one row."""
    out = []
    for n in range(nmax):
        t = lean.tiles(n, name + 1, children)
        u = 0 if root else lean.seg(name, name + 1 + sum(children), n)
        assert t in (0, 1) and u in (0, 1)
        out.append((t + 2 * u) * weight)
    return tuple(out)


def skeleton_balanced(lean, keys, flat):
    return all(
        sum((1 if lab == c else 0) for lab in flat)
        == sum((1 if lean.flip(lab) == c else 0) for lab in flat)
        for c in keys)


def source_consistent(name, label, degree, v):
    """Some source satisfies Local conjunct 2 iff darts with equal labels
    have equal (name, port)."""
    seen = {}
    for i in range(v):
        for p in range(degree[i]):
            c = label[i][p]
            val = (name[i], p)
            if seen.setdefault(c, val) != val:
                return False
    return True


def split_labels(flat, degree):
    out = []
    pos = 0
    for d in degree:
        out.append(list(flat[pos:pos + d]))
        pos += d
    return out


def witness_rows(v, k, name, root, children, degree, label, codes, table, nmax):
    keys = [(a, o) for a in range(k) for o in FALSE_TRUE]
    source = {}
    for i in range(v):
        for p in range(degree[i]):
            source[label[i][p]] = (name[i], p)
    mark = {}
    for n in range(nmax):
        x = table[codes[n]]
        for j, c in enumerate(keys):
            if x[j]:
                mark.setdefault(c, {})[n] = x[j]
    return Rows(v=v, k=k, name=list(name), root=list(root), children=list(children),
                degree=list(degree), label=label, source=source, mark=mark)


def row_graph_connected(lean, r, w):
    if r.v == 0:
        return True
    adj = {i: set() for i in range(r.v)}
    for d, e in w.items():
        adj[d[0]].add(e[0])
        adj[e[0]].add(d[0])
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for x in adj[u]:
            if x not in seen:
                seen.add(x)
                stack.append(x)
    return len(seen) == r.v


def search_box(tag, lean, claim, vs, ks, maxdeg, maxname, child_options):
    stats = dict(skeletons=0, balanced=0, source_ok=0, satisfiable=0, counterexamples=0,
                 sat_by_v={}, fibre={}, disconnected=0, max_darts=0)
    nmax = maxname + 1 + max(sum(c) for c in child_options)
    for v in vs:
        root_tuples = [t for t in itertools.product(FALSE_TRUE, repeat=v) if sum(t) <= 1]
        all_root_tuples = 2 ** v
        codes_by_row = []
        for i in range(v):
            table = {}
            for nm in range(maxname + 1):
                for rt in FALSE_TRUE:
                    for ch in child_options:
                        table[(nm, rt, ch)] = row_code(lean, nm, rt, ch, nmax, 4 ** i)
            codes_by_row.append(table)
        per_name = all_root_tuples * (len(child_options) ** v)
        for k in ks:
            keys = [(a, o) for a in range(k) for o in FALSE_TRUE]
            for degree in itertools.product(range(maxdeg + 1), repeat=v):
                total_degree = sum(degree)
                if total_degree > 0 and k == 0:
                    continue
                for flat in itertools.product(keys, repeat=total_degree):
                    stats["skeletons"] += ((maxname + 1) ** v) * per_name
                    if not skeleton_balanced(lean, keys, flat):
                        continue
                    stats["balanced"] += 1
                    label = split_labels(flat, degree)
                    table = achievable_codes(v, k, degree, label, lean)
                    allowed = set(table)
                    for name in itertools.product(range(maxname + 1), repeat=v):
                        if not source_consistent(name, label, degree, v):
                            continue
                        stats["source_ok"] += 1
                        for root in root_tuples:
                            for children in itertools.product(child_options, repeat=v):
                                rows = [codes_by_row[i][(name[i], root[i], children[i])]
                                        for i in range(v)]
                                if v == 0:
                                    codes = tuple(0 for _ in range(nmax))
                                else:
                                    codes = tuple(sum(col) for col in zip(*rows))
                                feasible = True
                                for code in codes:
                                    if code not in allowed:
                                        feasible = False
                                        break
                                if not feasible:
                                    continue
                                stats["satisfiable"] += 1
                                stats["sat_by_v"][v] = stats["sat_by_v"].get(v, 0) + 1
                                r = witness_rows(v, k, name, root, children, degree, label,
                                                 codes, table, nmax)
                                lv = lean.vector(r)
                                cv = claim.vector(r)
                                if not (all(lv[:5]) and all(cv[:5])):
                                    stats["counterexamples"] += 1
                                    print("  SOLVER WITNESS REJECTED: %s %s names=%s" % (
                                        fmt(lv), fmt(cv), list(name)))
                                    continue
                                ws = lean.linked_functions(r)
                                fibre = len(ws) if lean.injective(r) else 0
                                stats["fibre"][fibre] = stats["fibre"].get(fibre, 0) + 1
                                stats["max_darts"] = max(stats["max_darts"], total_degree)
                                if not (all(lv[5:]) and all(cv[5:]) and lean.Conclusion(r)):
                                    stats["counterexamples"] += 1
                                    if stats["counterexamples"] <= 5:
                                        print("  COUNTEREXAMPLE: %s %s names=%s roots=%s "
                                              "children=%s labels=%s" % (
                                                  fmt(lv), fmt(cv), list(name), list(root),
                                                  list(children), label))
                                elif not row_graph_connected(lean, r, ws[0]):
                                    stats["disconnected"] += 1
    print("  box %s: v in %s, k in %s, degree <= %d, names <= %d, %d child lists" % (
        tag, list(vs), list(ks), maxdeg, maxname, len(child_options)))
    print("    skeletons in the box (all root flags):        %d" % stats["skeletons"])
    print("    balanced label tables:                        %d" % stats["balanced"])
    print("    (labels, names) admitting a source:           %d" % stats["source_ok"])
    print("    skeletons admitting (source, mark) with Hyp:  %d  by v: %s" % (
        stats["satisfiable"], " ".join(
            "v=%d:%d" % (key, stats["sat_by_v"][key]) for key in sorted(stats["sat_by_v"]))))
    print("    largest dart count among them:                %d" % stats["max_darts"])
    print("    row-preserving fibre sizes (Wired over Posted): %s" % " ".join(
        "%d:%d" % (key, stats["fibre"][key]) for key in sorted(stats["fibre"])))
    expect("box %s: satisfiable skeletons with a disconnected row graph" % tag,
           stats["disconnected"], 0)
    expect("box %s: counterexamples to Statement" % tag, stats["counterexamples"], 0)
    expect("box %s: every fibre has exactly one element" % tag,
           sorted(stats["fibre"]) in ([1], []), True)
    return stats


def section_solver_check(lean):
    """Brute force over marks with values 0..2 against achievable_codes."""
    print("[5] solver check against brute force over marks")
    v, k, maxdeg, maxname = 2, 1, 1, 1
    child_options = [(), (1,)]
    nmax = maxname + 1 + 1
    keys = [(a, o) for a in range(k) for o in FALSE_TRUE]
    cells = [(c, n) for c in keys for n in range(nmax)]
    checked = 0
    solvable = 0
    disagreements = 0
    for degree in itertools.product(range(maxdeg + 1), repeat=v):
        for flat in itertools.product(keys, repeat=sum(degree)):
            label = split_labels(flat, degree)
            table = achievable_codes(v, k, degree, label, lean)
            for name in itertools.product(range(maxname + 1), repeat=v):
                for root in itertools.product(FALSE_TRUE, repeat=v):
                    for children in itertools.product(child_options, repeat=v):
                        rows = [row_code(lean, name[i], root[i], children[i], nmax, 4 ** i)
                                for i in range(v)]
                        codes = tuple(sum(col) for col in zip(*rows))
                        fast = all(code in table for code in codes)
                        slow = False
                        for values in itertools.product((0, 1, 2), repeat=len(cells)):
                            mark = {}
                            for (c, n), val in zip(cells, values):
                                if val:
                                    mark.setdefault(c, {})[n] = val
                            r = Rows(v=v, k=k, name=list(name), root=list(root),
                                     children=list(children), degree=list(degree),
                                     label=label, source={}, mark=mark)
                            if lean.local3(r) and lean.local4(r):
                                slow = True
                                break
                        checked += 1
                        solvable += 1 if slow else 0
                        if fast != slow:
                            disagreements += 1
    print("  skeletons checked: %d, with solvable marks: %d" % (checked, solvable))
    expect("solver and brute force disagree on", disagreements, 0)
    print()


def section_exhaustive(lean, claim):
    print("[6] bounded exhaustive search for a counterexample to Statement")
    print("  The conclusion of Statement does not mention source or mark, so a")
    print("  skeleton (names, roots, children, degrees, labels) is a counterexample")
    print("  iff some (source, mark) satisfies Hyp and the conclusion fails.")
    box_a = [(), (0,), (1,), (2,), (3,), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)]
    box_b = [(), (1,), (2,), (1, 1)]
    search_box("A", lean, claim, vs=(0, 1, 2), ks=(0, 1, 2), maxdeg=3, maxname=4,
               child_options=box_a)
    search_box("B", lean, claim, vs=(3,), ks=(0, 1, 2), maxdeg=2, maxname=3,
               child_options=box_b)
    search_box("C", lean, claim, vs=(3,), ks=(3,), maxdeg=2, maxname=2,
               child_options=box_b)
    print()


def main(argv):
    quick = "--quick" in argv
    print("check_c1.py  python %d.%d  mode=%s" % (
        sys.version_info[0], sys.version_info[1], "quick" if quick else "full"))
    print("vector layout: H1 H2 H3 H4 H5 | Ca Cb Cc Cd Ce")
    for text in COMPONENTS:
        print("  %s" % text)
    print()
    lean = LeanModel()
    claim = ClaimModel()
    good, bad, edge = section_anchors(lean, claim)
    mine, probes = section_own(lean, claim)
    extra = [good, bad, edge, mine] + probes
    corpus, rejected = build_corpus(20261230, 300 if quick else 2500, 300 if quick else 4000)
    vectors, pairing_counts = section_differential(lean, claim, corpus, extra, rejected)
    section_mutants(lean, corpus, extra, vectors, pairing_counts)
    section_solver_check(lean)
    if quick:
        print("[6] skipped in quick mode")
        print()
    else:
        section_exhaustive(lean, claim)
    if FAILURES:
        print("FAILED EXPECTATIONS: %d" % len(FAILURES))
        for label in FAILURES:
            print("  %s" % label)
        return 1
    print("ALL EXPECTATIONS MET")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
