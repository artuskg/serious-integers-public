#!/usr/bin/env python3
"""Executable finite model of the definitions in c1/Frozen.lean and c2/Frozen.lean.

Usage: SI_BLIND_WORKER=1 python3 -I model_check.py

This is NOT a proof and it does not run Lean.  It is a transcription of the Lean
definitions (Book, Records, Picks, pack, count, Accept, Cover, Layout, Dart, origin,
demand, Pair, Local, Linked, the two Statements and the two Consumers) into Python,
restricted to finite state alphabets and capped multiset cardinalities, used to

  A. re-evaluate the three given test objects of C1 (good / bad / edge);
  B. evaluate instances of my own for C1 (alternative index with an absent tag,
     an empty state type, a tag that can never be present) incl. the Consumer;
  C. sweep small parameter boxes for C1 (is the Statement true there? is the
     hypothesis satisfiable there? is each Book hypothesis load-bearing?);
  D. re-evaluate the three given test objects of C2 (good / bad / edge layouts);
  E. evaluate instances of my own for C2 (cross-tag key collision between two
     alternatives, doubled copies, record-dependent and one-directional tests,
     every directed test on the four darts of the given layout) incl. the Consumer;
  F. random sweep for C2.

Multisets are sorted tuples.  A record family y is y[d][p] = multiset.  A pick c is
c[d] = None | tuple of one state per position.
"""
import itertools
import os
import random
import sys

FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print("   !! CHECK FAILED:", msg)
    return cond


# --------------------------------------------------------------------------------------
# Fibre / C1 definitions
# --------------------------------------------------------------------------------------
class Book:
    """structure Book (n r t : Nat)"""

    def __init__(self, n, r, t, size, anchor, link, hit, roots, top, flux, mark):
        self.n, self.r, self.t = n, r, t
        self.size = size      # Fin n -> Nat
        self.anchor = anchor  # (d) -> Fin (size d)
        self.link = link      # (d) -> set of ordered pairs (p, q): link d p q
        self.hit = hit        # Fin n -> Fin r -> Nat
        self.roots = roots    # Fin n -> Nat
        self.top = top        # Fin n -> Fin r -> Nat
        self.flux = flux      # Fin n -> Fin t -> Int
        self.mark = mark      # Fin t -> Fin r -> Int

    def reachable(self, d):
        """positions p with Relation.ReflTransGen (link d) (anchor d) p"""
        seen = {self.anchor[d]}
        frontier = [self.anchor[d]]
        while frontier:
            p = frontier.pop()
            for (a, b) in self.link[d]:
                if a == p and b not in seen:
                    seen.add(b)
                    frontier.append(b)
        return seen

    def fields(self):
        """truth values of the typing constraints and of the four Prop fields"""
        n, r, t = self.n, self.r, self.t
        nat = lambda v: isinstance(v, int) and v >= 0
        typing = (
            len(self.size) == n and all(nat(s) for s in self.size)
            and all(0 <= self.anchor[d] < self.size[d] for d in range(n))
            and all(0 <= p < self.size[d] and 0 <= q < self.size[d]
                    for d in range(n) for (p, q) in self.link[d])
            and len(self.hit) == n and all(len(row) == r and all(nat(v) for v in row) for row in self.hit)
            and len(self.roots) == n and all(nat(v) for v in self.roots)
            and len(self.top) == n and all(len(row) == r and all(nat(v) for v in row) for row in self.top)
            and len(self.flux) == n and all(len(row) == t for row in self.flux)
            and len(self.mark) == t and all(len(row) == r for row in self.mark)
        )
        return {
            "typing": typing,
            "reach": all(self.reachable(d) == set(range(self.size[d])) for d in range(n)),
            "live": all(any(self.hit[d][x] >= 1 for x in range(r)) for d in range(n)),
            "small": all(self.top[d][x] <= self.roots[d] for d in range(n) for x in range(r)),
            "pieces": all(
                self.hit[d][x] == self.top[d][x] + sum(self.flux[d][a] * self.mark[a][x] for a in range(t))
                for d in range(n) for x in range(r)),
        }

    def wellformed(self):
        return all(self.fields().values())


def multisets(alphabet, maxcard):
    """all multisets over `alphabet` with cardinality <= maxcard, as canonical tuples"""
    out = []
    for k in range(maxcard + 1):
        out.extend(itertools.combinations_with_replacement(alphabet, k))
    return out


def all_records(B, S, maxcard):
    per = []
    for d in range(B.n):
        per.append(list(itertools.product(*[multisets(S[d][p], maxcard) for p in range(B.size[d])])))
    return itertools.product(*per)


def all_picks(B, S):
    """Picks B S = (d) -> Option ((p) -> S d p)"""
    per = []
    for d in range(B.n):
        per.append([None] + list(itertools.product(*[S[d][p] for p in range(B.size[d])])))
    return itertools.product(*per)


def pack(B, c):
    return tuple(
        tuple(() if c[d] is None else (c[d][p],) for p in range(B.size[d]))
        for d in range(B.n))


def count(B, y, d):
    return len(y[d][B.anchor[d]])


def accept(B, y):
    links = all(len(y[d][p]) == len(y[d][q]) for d in range(B.n) for (p, q) in B.link[d])
    roots = sum(count(B, y, d) * B.roots[d] for d in range(B.n)) == 1
    flux = all(sum(count(B, y, d) * B.flux[d][a] for d in range(B.n)) == 0 for a in range(B.t))
    return links and roots and flux


def cover(B, y):
    for x in range(B.r):
        hits = sum(count(B, y, d) * B.hit[d][x] for d in range(B.n))
        tops = sum(count(B, y, d) * B.top[d][x] for d in range(B.n))
        if not (hits == tops and hits <= 1):
            return False
    return True


def fibre_statement_at(B, S, y, pick_index=None):
    """Accept B y -> Cover B y /\\ exists! c, pack B c = y   (evaluated at one y)"""
    acc, cov = accept(B, y), cover(B, y)
    if pick_index is None:
        cs = [c for c in all_picks(B, S) if pack(B, c) == y]
    else:
        cs = pick_index.get(y, [])
    return acc, cov, cs, (not acc) or (cov and len(cs) == 1)


def pick_index_of(B, S):
    idx = {}
    for c in all_picks(B, S):
        idx.setdefault(pack(B, c), []).append(c)
    return idx


def fibre_consumer_at(B, S, ok, maxcard, weight):
    """Expanded ~ NewAccepted via pack, and equal weighted sums (within the cardinality cap)"""
    expanded = [c for c in all_picks(B, S)
                if accept(B, pack(B, c)) and ok(pack(B, c)) and cover(B, pack(B, c))]
    newacc = [y for y in all_records(B, S, maxcard) if accept(B, y) and ok(y)]
    image = [pack(B, c) for c in expanded]
    bij = len(set(image)) == len(image) and set(image) == set(newacc) and len(newacc) == len(set(newacc))
    s1 = sum(weight(pack(B, c)) for c in expanded)
    s2 = sum(weight(y) for y in newacc)
    return len(expanded), len(newacc), bij, s1, s2


# --------------------------------------------------------------------------------------
# Frozen / C2 definitions
# --------------------------------------------------------------------------------------
class Layout:
    """structure Layout (B : Book n r t)"""

    def __init__(self, B, num, pos, src, dst):
        self.B, self.num, self.pos, self.src, self.dst = B, num, pos, src, dst

    def fields(self):
        B = self.B
        key = lambda k: 0 <= k[0] < B.r and isinstance(k[1], int) and k[1] >= 0
        typing = (
            len(self.num) == B.n
            and all(len(self.pos[d]) == self.num[d] == len(self.src[d]) == len(self.dst[d]) for d in range(B.n))
            and all(0 <= self.pos[d][a] < B.size[d] for d in range(B.n) for a in range(self.num[d]))
            and all(key(self.src[d][a]) and key(self.dst[d][a]) for d in range(B.n) for a in range(self.num[d]))
        )
        return {
            "typing": typing,
            "owned": all(B.hit[d][self.src[d][a][0]] >= 1 for d in range(B.n) for a in range(self.num[d])),
            "separate": all(len(set(self.src[d])) == len(self.src[d]) for d in range(B.n)),
        }

    def wellformed(self):
        return all(self.fields().values())


def darts(L, y):
    """structure Dart L y: tag, port, copyNo : Fin (y tag (L.pos tag port)).card"""
    return [(d, a, i) for d in range(L.B.n) for a in range(L.num[d])
            for i in range(len(y[d][L.pos[d][a]]))]


def origin(L, a):
    return L.src[a[0]][a[1]]


def demand(L, a):
    return L.dst[a[0]][a[1]]


def pair(L, T, y, a, b):
    return (a != b and demand(L, a) == origin(L, b) and demand(L, b) == origin(L, a)
            and T(y, a, b) and T(y, b, a))


def local(L, T, y, D=None):
    D = darts(L, y) if D is None else D
    return all(any(pair(L, T, y, a, b) for b in D) for a in D)


def linked_involutions(L, T, y, D=None):
    """all w : Dart -> Dart with Function.Involutive w and forall a, Pair T y a (w a).

    Exact enumeration: any such w has w a among the b with Pair a b, so it suffices to
    range over the product of those candidate lists.  (Cross-checked against the brute
    force over all functions by linked_involutions_bruteforce for small dart sets.)"""
    D = darts(L, y) if D is None else D
    idx = {a: i for i, a in enumerate(D)}
    cand = [[b for b in D if pair(L, T, y, a, b)] for a in D]
    out = []
    for choice in itertools.product(*cand):
        if all(choice[idx[choice[i]]] == D[i] for i in range(len(D))):
            out.append(choice)
    return out


def linked_involutions_bruteforce(L, T, y, D=None):
    D = darts(L, y) if D is None else D
    idx = {a: i for i, a in enumerate(D)}
    out = []
    for choice in itertools.product(D, repeat=len(D)):
        invol = all(choice[idx[choice[i]]] == D[i] for i in range(len(D)))
        matched = all(pair(L, T, y, D[i], choice[i]) for i in range(len(D)))
        if invol and matched:
            out.append(choice)
    return out


def frozen_part2_at(B, L, T, y):
    """Accept B y -> Injective origin /\\ (Local T y -> exists! w, Linked T y w)   (at one y)"""
    D = darts(L, y)
    inj = len({origin(L, a) for a in D}) == len(D)
    loc = local(L, T, y, D)
    ws = linked_involutions(L, T, y, D)
    acc = accept(B, y)
    return acc, inj, loc, ws, (not acc) or (inj and ((not loc) or len(ws) == 1)), D


def frozen_consumer_at(B, S, L, T, ok, maxcard, weight):
    """Indexed ~ Physical with first component pack, and equal weighted sums (within the cap)"""
    indexed = [c for c in all_picks(B, S)
               if accept(B, pack(B, c)) and ok(pack(B, c)) and local(L, T, pack(B, c)) and cover(B, pack(B, c))]
    physical = [(y, w) for y in all_records(B, S, maxcard) if accept(B, y) and ok(y)
                for w in linked_involutions(L, T, y)]
    firsts = [u[0] for u in physical]
    image = [pack(B, c) for c in indexed]
    # an equivalence e with (e c).1 = pack c exists iff the fibre sizes agree record by record
    from collections import Counter
    bij = Counter(image) == Counter(firsts)
    s1 = sum(weight(pack(B, c)) for c in indexed)
    s2 = sum(weight(u[0]) for u in physical)
    return len(indexed), len(physical), bij, s1, s2


# --------------------------------------------------------------------------------------
# objects of the two Lean files
# --------------------------------------------------------------------------------------
BOOL = [False, True]  # canonical order used for multisets over Bool


def test_book():
    return Book(
        n=2, r=2, t=1,
        size=[2, 2], anchor=[0, 0],
        link=[{(p, q) for p in range(2) for q in range(2)} for _ in range(2)],  # fun _ _ _ => True
        hit=[[1 if d == x else 0 for x in range(2)] for d in range(2)],
        roots=[1 if d == 0 else 0 for d in range(2)],
        top=[[1 if d == 0 else 0 for _ in range(2)] for d in range(2)],
        flux=[[-1 if d == 0 else 1] for d in range(2)],
        mark=[[1 if x == 1 else 0 for x in range(2)]],
    )


BITS = [[BOOL, BOOL], [BOOL, BOOL]]
C1_GOOD = tuple(tuple((p == 0,) for p in range(2)) for _ in range(2))          # fun _ p => {decide (p.val = 0)}
C1_BAD = tuple(tuple((True,) if d == 0 else (False, True) for _ in range(2)) for d in range(2))
C1_EDGE = tuple(tuple((False,) for _ in range(2)) for _ in range(2))           # fun _ _ => {false}


def c1_nontrivial(y):
    return y[0][0] == (True,) and y[0][1] == (False,) and y[1][0] == (True,)


def probe_layout(B, other, absent):
    """def layout (q : Probe) : Layout testBook  -- note the truncated Nat subtraction 1 - a"""
    return Layout(
        B,
        num=[2, 2],
        pos=[[0, 0], [0, 0]],
        src=[[(d, a) for a in range(2)] for d in range(2)],
        dst=[[((1 if d == 0 else 0) if other else d,
               2 if absent else (a if other else max(0, 1 - a))) for a in range(2)] for d in range(2)],
    )


TAP = lambda y, a, b: True


def fmt_family(y):
    return "[" + "; ".join(",".join("{" + ",".join(str(s).lower() if isinstance(s, bool) else str(s) for s in m) + "}"
                                    for m in row) for row in y) + "]"


def fmt_pick(c):
    return "(" + ", ".join("none" if f is None else "some" + str(tuple(str(s).lower() if isinstance(s, bool) else s for s in f))
                           for f in c) + ")"


# --------------------------------------------------------------------------------------
def part_A():
    print("=" * 100)
    print("A. C1 given tests (testBook, Bits; good / bad / edge)")
    B = test_book()
    print("   Book fields:", B.fields())
    check(B.wellformed(), "testBook satisfies the Book fields")
    idx = pick_index_of(B, BITS)
    rows = {}
    for name, y in (("good", C1_GOOD), ("bad", C1_BAD), ("edge", C1_EDGE)):
        acc, cov, cs, holds = fibre_statement_at(B, BITS, y, idx)
        k = [count(B, y, d) for d in range(B.n)]
        rows[name] = (acc, cov, cs)
        print(f"   {name:5s} y={fmt_family(y)}  k={k}  NontrivialCase={c1_nontrivial(y)}  "
              f"Accept={acc}  Cover={cov}  #picks with pack=y: {len(cs)}"
              + (f"  pick={fmt_pick(cs[0])}" if len(cs) == 1 else "")
              + f"  Statement-instance holds: {holds}")
        check(holds, f"C1 statement instance at {name}")
    check(c1_nontrivial(C1_GOOD) and rows["good"][0], "C1 satisfier: NontrivialCase good /\\ Hyp good")
    check(not rows["bad"][0], "C1 excluded: not Hyp bad")
    check(rows["edge"][0] and rows["edge"][1], "C1 boundary: Hyp edge /\\ Cover edge")
    # the excluded case is excluded for a reason: the conclusion is false there
    check((not rows["bad"][1]) and len(rows["bad"][2]) == 0,
          "C1 excluded case: conclusion (Cover and a pick) really fails at bad")
    fl = sum(count(B, C1_BAD, d) * B.flux[d][0] for d in range(2))
    rt = sum(count(B, C1_BAD, d) * B.roots[d] for d in range(2))
    print(f"   bad: link test passes, roots sum = {rt} (passes), flux sum = {fl} (fails) -> excluded only by the flux test")
    # every record family over Bool with cardinalities <= 3
    tot = adm = 0
    for y in all_records(B, BITS, 3):
        acc, cov, cs, holds = fibre_statement_at(B, BITS, y, idx)
        tot += 1
        adm += acc
        check(holds, f"C1 statement instance on testBook at {y}")
    print(f"   all {tot} Bool record families on testBook with cardinalities <= 3: {adm} admitted, "
          f"statement instance holds at every one")
    check(adm == 16, "testBook: exactly the 16 families with one state per position are admitted")


def own_book(empty_alt=False):
    """Instance of my own: a root tag and two alternatives with the same table.

    tag 0: 2 positions, anchor = position 1, single directed link 1 -> 0
    tag 1: 2 positions, anchor = position 0, single directed link 0 -> 1
    tag 2: 1 position, no links (reach holds by reflexivity); same table as tag 1
    names x in {0,1}, one channel.  Admission forces k0 = 1 and k1 + k2 = 1.
    """
    B = Book(
        n=3, r=2, t=1,
        size=[2, 2, 1], anchor=[1, 0, 0],
        link=[{(1, 0)}, {(0, 1)}, set()],
        hit=[[1, 0], [0, 1], [0, 1]],
        roots=[1, 0, 0],
        top=[[1, 1], [0, 0], [0, 0]],
        flux=[[-1], [1], [1]],
        mark=[[0, 1]],
    )
    S = [[[0, 1, 2], BOOL], [BOOL, [7]], [[] if empty_alt else ["u", "v"]]]
    return B, S


def part_B():
    print("=" * 100)
    print("B. C1 instances of my own")
    rng = random.Random(20261230)
    for empty_alt in (False, True):
        B, S = own_book(empty_alt)
        label = "B2 (alternative tag 2 has an EMPTY state type)" if empty_alt else "B1 (alternative index, one tag absent)"
        print(f"   -- {label}")
        print("      Book fields:", B.fields())
        check(B.wellformed(), f"{label}: Book fields")
        idx = pick_index_of(B, S)
        tot = adm = 0
        kset = {}
        nonadm_cover_fail = nonadm_pick_fail = nonadm_both_ok = 0
        maxpicks = 0
        for y in all_records(B, S, 2):
            acc, cov, cs, holds = fibre_statement_at(B, S, y, idx)
            tot += 1
            maxpicks = max(maxpicks, len(cs))
            check(holds, f"{label}: statement instance at {y}")
            if acc:
                adm += 1
                k = tuple(count(B, y, d) for d in range(B.n))
                kset[k] = kset.get(k, 0) + 1
                c = cs[0]
                check(all((c[d] is None) == (k[d] == 0) for d in range(B.n)),
                      f"{label}: the unique pick is `none` exactly at absent tags")
            else:
                nonadm_cover_fail += (not cov)
                nonadm_pick_fail += (len(cs) != 1)
                nonadm_both_ok += (cov and len(cs) == 1)
        print(f"      {tot} record families with cardinalities <= 2; admitted: {adm}; anchor-cardinality vectors of the admitted ones: {kset}")
        print(f"      max number of picks packing to one family: {maxpicks} (pack is injective)")
        print(f"      non-admitted families: {tot - adm}; Cover false at {nonadm_cover_fail}; no unique pick at {nonadm_pick_fail}; "
              f"conclusion nevertheless true at {nonadm_both_ok}")
        check(maxpicks <= 1, f"{label}: pack injective")
        if empty_alt:
            check(kset == {(1, 1, 0): 12}, "B2: only the families with tag 2 absent are admitted")
        else:
            check(kset == {(1, 1, 0): 12, (1, 0, 1): 12}, "B1: exactly one alternative is present in each admitted family")
        # one admitted family shown in full
        for y in all_records(B, S, 2):
            if accept(B, y) and (empty_alt or count(B, y, 1) == 0):
                acc, cov, cs, _ = fibre_statement_at(B, S, y, idx)
                print(f"      example admitted family {fmt_family(y)} -> Cover={cov}, unique pick {fmt_pick(cs[0])}")
                break
        # Consumer with an arbitrary extra predicate and an arbitrary integer-valued (hence real) weight
        table = {}
        ok = lambda y: (sum(len(m) for row in y for m in row) + sum(1 for row in y for m in row for s in m if s is True)) % 2 == 0
        weight = lambda y: table.setdefault(y, rng.randint(-1000, 1000))
        ne, nn, bij, s1, s2 = fibre_consumer_at(B, S, ok, 2, weight)
        print(f"      Consumer (ok = parity predicate, random weight): |Expanded|={ne}, |NewAccepted|={nn}, "
              f"pack is a bijection between them: {bij}, weighted sums {s1} = {s2}: {s1 == s2}")
        check(bij and s1 == s2 and ne == nn, f"{label}: Consumer instance")
        ne, nn, bij, s1, s2 = fibre_consumer_at(B, S, lambda y: True, 2, weight)
        print(f"      Consumer (ok = True): |Expanded|={ne}, |NewAccepted|={nn}, bijection: {bij}, sums equal: {s1 == s2}")
        check(bij and s1 == s2 and ne == nn == adm, f"{label}: Consumer instance with ok = True")

    # B3: a tag whose only hit is 2 can never be present
    B = Book(n=2, r=1, t=1, size=[1, 1], anchor=[0, 0], link=[set(), set()],
             hit=[[1], [2]], roots=[1, 0], top=[[1], [0]], flux=[[0], [2]], mark=[[1]])
    S = [[[0, 1]], [[0, 1]]]
    print("   -- B3 (tag 1 has hit 2 at its only name; it can never be present)")
    print("      Book fields:", B.fields())
    check(B.wellformed(), "B3: Book fields")
    idx = pick_index_of(B, S)
    adm = []
    for y in all_records(B, S, 3):
        acc, cov, cs, holds = fibre_statement_at(B, S, y, idx)
        check(holds, f"B3: statement instance at {y}")
        if acc:
            adm.append((y, cs[0]))
    print("      admitted families and their picks:", [(fmt_family(y), fmt_pick(c)) for y, c in adm])
    check(all(c[1] is None for _, c in adm) and len(adm) == 2, "B3: tag 1 absent in every admitted family")


def part_C():
    print("=" * 100)
    print("C. C1 sweeps over small parameter boxes (cardinality level)")

    # C.0  pack: for one tag, #picks packing to a family is 1 iff all cards are 0 or all are 1, else 0
    worst = 0
    cases = 0
    for size in (1, 2):
        for alph in itertools.product(([], [0], [0, 1]), repeat=size):
            B = Book(n=1, r=1, t=0, size=[size], anchor=[0], link=[{(p, q) for p in range(size) for q in range(size)}],
                     hit=[[1]], roots=[1], top=[[1]], flux=[[]], mark=[])
            S = [list(alph)]
            idx = pick_index_of(B, S)
            for y in all_records(B, S, 2):
                cards = [len(m) for m in y[0]]
                expect = 1 if (all(c == 0 for c in cards) or all(c == 1 for c in cards)) else 0
                got = len(idx.get(y, []))
                cases += 1
                worst = max(worst, got)
                check(got == expect, f"pack fibre size at {y} with alphabets {alph}")
    print(f"   C.0 one tag, sizes 1-2, alphabets of 0-2 states, cardinalities <= 2: {cases} families; "
          f"#picks packing to a family is 1 exactly when all cardinalities are 0 or all are 1, else 0 (max seen {worst})")

    # C.1  link/reach: equal cardinalities along links + reach => constant cardinality on the tag
    rel_ok = prof_ok = 0
    for size in (1, 2, 3):
        pairs = [(p, q) for p in range(size) for q in range(size)]
        for anchor in range(size):
            for mask in range(1 << len(pairs)):
                link = {pairs[i] for i in range(len(pairs)) if mask >> i & 1}
                B = Book(n=1, r=1, t=0, size=[size], anchor=[anchor], link=[link],
                         hit=[[1]], roots=[1], top=[[1]], flux=[[]], mark=[])
                if B.reachable(0) != set(range(size)):
                    continue
                rel_ok += 1
                for cards in itertools.product(range(3), repeat=size):
                    if all(cards[p] == cards[q] for (p, q) in link):
                        prof_ok += 1
                        check(len(set(cards)) == 1, f"link-equal but non-constant: size {size} anchor {anchor} link {link} cards {cards}")
    print(f"   C.1 all {rel_ok} (anchor, link) structures on <= 3 positions with reach: every one of the {prof_ok} "
          f"link-equal cardinality profiles in {{0,1,2}}^size is constant")

    # C.2  arithmetic sweep: Accept => Cover and all k(d) <= 1
    def sweep(n, r, t, roots_vals, flux_vals, mark_vals, kmax, sample=None, seed=0):
        rng = random.Random(seed)
        st = dict(books=0, pairs=0, admitted=0, books_with_admitted=0, bad=0, kprofiles=set())
        def one(roots, top, flux, mark):
            hit = [[top[d][x] + sum(flux[d][a] * mark[a][x] for a in range(t)) for x in range(r)] for d in range(n)]
            if any(h < 0 for row in hit for h in row):
                return  # hit must be a natural number
            if not all(any(h >= 1 for h in row) for row in hit):
                return  # live
            st["books"] += 1
            any_adm = False
            for k in itertools.product(range(kmax + 1), repeat=n):
                st["pairs"] += 1
                if sum(k[d] * roots[d] for d in range(n)) != 1:
                    continue
                if any(sum(k[d] * flux[d][a] for d in range(n)) != 0 for a in range(t)):
                    continue
                st["admitted"] += 1
                any_adm = True
                st["kprofiles"].add(tuple(sorted(k)))
                good = all(k[d] <= 1 for d in range(n))
                for x in range(r):
                    hs = sum(k[d] * hit[d][x] for d in range(n))
                    ts = sum(k[d] * top[d][x] for d in range(n))
                    good = good and hs == ts and hs <= 1
                if not good:
                    st["bad"] += 1
            st["books_with_admitted"] += any_adm
        if sample is None:
            for roots in itertools.product(roots_vals, repeat=n):
                tops = [list(itertools.product(range(roots[d] + 1), repeat=r)) for d in range(n)]
                for top in itertools.product(*tops):
                    for flux in itertools.product(itertools.product(flux_vals, repeat=t), repeat=n):
                        for mark in itertools.product(itertools.product(mark_vals, repeat=r), repeat=t):
                            one(roots, top, flux, mark)
        else:
            for _ in range(sample):
                roots = [rng.choice(roots_vals) for _ in range(n)]
                top = [[rng.randint(0, roots[d]) for _ in range(r)] for d in range(n)]
                flux = [[rng.choice(flux_vals) for _ in range(t)] for d in range(n)]
                mark = [[rng.choice(mark_vals) for _ in range(r)] for _ in range(t)]
                one(roots, top, flux, mark)
        return st

    boxes = [
        ("n=1 r=1..2 t=0..2", [(1, r, t, [0, 1, 2], [-2, -1, 0, 1, 2], [-2, -1, 0, 1, 2], 4, None) for r in (1, 2) for t in (0, 1, 2)]),
        ("n=2 r=1 t=0..2", [(2, 1, t, [0, 1, 2], [-2, -1, 0, 1, 2], [-2, -1, 0, 1, 2], 3, None) for t in (0, 1, 2)]),
        ("n=2 r=2 t=0..1", [(2, 2, t, [0, 1, 2], [-2, -1, 0, 1, 2], [-2, -1, 0, 1, 2], 3, None) for t in (0, 1)]),
        ("n=2 r=2 t=2", [(2, 2, 2, [0, 1], [-1, 0, 1], [-1, 0, 1], 3, None)]),
        ("n=3 r=1 t=1", [(3, 1, 1, [0, 1, 2], [-2, -1, 0, 1, 2], [-2, -1, 0, 1, 2], 3, None)]),
        ("n=3 r=2 t=1", [(3, 2, 1, [0, 1], [-1, 0, 1], [-1, 0, 1, 2], 3, None)]),
        ("n=3 r=3 t=2 (random sample)", [(3, 3, 2, [0, 1, 2], [-2, -1, 0, 1, 2], [-2, -1, 0, 1, 2], 3, 150000)]),
        ("n=4 r=2 t=2 (random sample)", [(4, 2, 2, [0, 1, 2], [-2, -1, 0, 1, 2], [-1, 0, 1], 2, 150000)]),
    ]
    for label, specs in boxes:
        tot = dict(books=0, pairs=0, admitted=0, books_with_admitted=0, bad=0, kprofiles=set())
        for i, (n, r, t, rv, fv, mv, kmax, sample) in enumerate(specs):
            st = sweep(n, r, t, rv, fv, mv, kmax, sample, seed=1000 + i)
            for key in ("books", "pairs", "admitted", "books_with_admitted", "bad"):
                tot[key] += st[key]
            tot["kprofiles"] |= st["kprofiles"]
        print(f"   C.2 {label}: books={tot['books']}, (book,k) pairs={tot['pairs']}, admitted={tot['admitted']} "
              f"(in {tot['books_with_admitted']} books), violations of [Cover and all k<=1]={tot['bad']}, "
              f"sorted k-profiles admitted={sorted(tot['kprofiles'])}")
        check(tot["bad"] == 0, f"sweep {label}")
        check(tot["admitted"] > 0, f"sweep {label} is not vacuous")

    # C.3  each Book hypothesis is load-bearing: drop one, exhibit an admitted family violating the conclusion
    print("   C.3 dropping one Book field at a time (these are NOT Books; they show what each field buys):")
    # no `live`: tag 1 has no positive hit; k = (1, 2) is admitted, Cover holds, but no pick exists
    B = Book(n=2, r=1, t=0, size=[1, 1], anchor=[0, 0], link=[set(), set()],
             hit=[[1], [0]], roots=[1, 0], top=[[1], [0]], flux=[[], []], mark=[])
    S = [[[0]], [[0]]]
    y = (((0,),), ((0, 0),))
    acc, cov, cs, holds = fibre_statement_at(B, S, y)
    print(f"      without live : fields={B.fields()}  Accept={acc} Cover={cov} #picks={len(cs)} -> conclusion fails: {not holds}")
    check(acc and cov and len(cs) == 0 and not B.fields()["live"], "live is load-bearing")
    # no `small`: top 2 > roots 1 with hit = top; k = (1,) admitted, hits = 2 > 1
    B = Book(n=1, r=1, t=0, size=[1], anchor=[0], link=[set()],
             hit=[[2]], roots=[1], top=[[2]], flux=[[]], mark=[])
    y = (((0,),),)
    acc, cov, cs, holds = fibre_statement_at(B, [[[0]]], y)
    print(f"      without small: fields={B.fields()}  Accept={acc} Cover={cov} #picks={len(cs)} -> conclusion fails: {not holds}")
    check(acc and not cov and not B.fields()["small"], "small is load-bearing")
    # no `reach`: position 1 not linked; cards (1, 2) admitted, no pick
    B = Book(n=1, r=1, t=0, size=[2], anchor=[0], link=[set()],
             hit=[[1]], roots=[1], top=[[1]], flux=[[]], mark=[])
    y = (((0,), (0, 0)),)
    acc, cov, cs, holds = fibre_statement_at(B, [[[0], [0]]], y)
    print(f"      without reach: fields={B.fields()}  Accept={acc} Cover={cov} #picks={len(cs)} -> conclusion fails: {not holds}")
    check(acc and cov and len(cs) == 0 and not B.fields()["reach"], "reach is load-bearing")
    # no `pieces`: hit unrelated to top/flux; k=(1,1) admitted, hits != tops
    B = Book(n=2, r=1, t=0, size=[1, 1], anchor=[0, 0], link=[set(), set()],
             hit=[[1], [1]], roots=[1, 0], top=[[1], [0]], flux=[[], []], mark=[])
    y = (((0,),), ((0,),))
    acc, cov, cs, holds = fibre_statement_at(B, [[[0]], [[0]]], y)
    print(f"      without pieces: fields={B.fields()}  Accept={acc} Cover={cov} #picks={len(cs)} -> conclusion fails: {not holds}")
    check(acc and not cov and not B.fields()["pieces"], "pieces is load-bearing")
    # size 0 (no anchor): `none` and `some (empty function)` both pack to the empty family -> uniqueness would fail
    print("      without an anchor (size 0): pack none = pack (some emptyfun) = empty family, so `exists!` would fail; "
          "the field anchor : Fin (size d) excludes it")


def part_D():
    print("=" * 100)
    print("D. C2 given tests (layout good / bad / edge on testBook with the family Fibre.good, tap = True)")
    B = test_book()
    y = C1_GOOD
    res = {}
    for name, (other, absent) in (("good", (True, False)), ("bad", (True, True)), ("edge", (False, False)),
                                  ("(4th) other=false absent=true", (False, True))):
        L = probe_layout(B, other, absent)
        check(L.wellformed(), f"layout {name}: Layout fields")
        acc, inj, loc, ws, holds, D = frozen_part2_at(B, L, TAP, y)
        bf = linked_involutions_bruteforce(L, TAP, y, D)
        check(sorted(bf) == sorted(ws), f"layout {name}: involution enumeration agrees with brute force over all {len(D)}^{len(D)} maps")
        res[name] = (acc, inj, loc, ws)
        print(f"   {name}: Layout fields={L.fields()}")
        print(f"      darts (tag,port,copy)={D}")
        print(f"      origin={[origin(L, a) for a in D]}  demand={[demand(L, a) for a in D]}")
        print(f"      Accept={acc}  origin injective={inj}  Local={loc}  #involutions Linked={len(ws)}"
              + (f"  w={dict(zip(D, ws[0]))}" if len(ws) == 1 else "") + f"  Statement-instance holds: {holds}")
        check(holds, f"C2 statement instance at layout {name}")
    check(res["good"][0] and res["good"][2], "C2 satisfier: NontrivialCase good /\\ Hyp good")
    check(not (res["bad"][0] and res["bad"][2]), "C2 excluded: not Hyp bad")
    check(res["bad"][0] and not res["bad"][2] and len(res["bad"][3]) == 0,
          "C2 excluded case fails only through Local, and no involution exists there")
    check(res["edge"][0] and res["edge"][2], "C2 boundary: Hyp edge")
    check(len(res["good"][3]) == 1 and len(res["edge"][3]) == 1, "unique involution at good and edge")


def own_layout(B):
    """Instance of my own on own_book(): the two alternatives (tags 1 and 2) carry the SAME source key.

    tag 0: port 0 at position 0, key (0,0), demands (1,0)      -> edge to whichever alternative is present
           port 1 at position 1, key (0,1), demands (0,2)      -> loop on tag 0 with port 2
           port 2 at position 0, key (0,2), demands (0,1)
    tag 1: port 0 at position 1, key (1,0), demands (0,0)
    tag 2: port 0 at position 0, key (1,0), demands (0,0)      (same key as tag 1: allowed, `separate` is per tag)
    """
    return Layout(
        B,
        num=[3, 1, 1],
        pos=[[0, 1, 0], [1], [0]],
        src=[[(0, 0), (0, 1), (0, 2)], [(1, 0)], [(1, 0)]],
        dst=[[(1, 0), (0, 2), (0, 1)], [(0, 0)], [(0, 0)]],
    )


def part_E():
    print("=" * 100)
    print("E. C2 instances of my own")
    rng = random.Random(4242)
    B, S = own_book(False)
    L = own_layout(B)
    print("   -- E1 (alternatives sharing one source key; own_book with own_layout)")
    print("      Layout fields:", L.fields())
    check(L.wellformed(), "E1: Layout fields")
    tests = {
        "T = True": lambda y, a, b: True,
        "T reads the record (tag 0, position 0 is not {2})": lambda y, a, b: y[0][0] != (2,),
        "T one-directional (a.tag <= b.tag)": lambda y, a, b: a[0] <= b[0],
    }
    for tname, T in tests.items():
        tot = adm = loc_adm = 0
        inj_fail_nonadm = uniq_fail_nonadm = 0
        for y in all_records(B, S, 2):
            acc, inj, loc, ws, holds, D = frozen_part2_at(B, L, T, y)
            tot += 1
            check(holds, f"E1 {tname}: statement instance at {y}")
            if acc:
                adm += 1
                loc_adm += loc
                check(len(D) == 4, "E1: an admitted family has exactly 4 darts")
            else:
                inj_fail_nonadm += (not inj)
                uniq_fail_nonadm += (loc and len(ws) != 1)
        print(f"      {tname}: {tot} families (cards <= 2); admitted {adm}, of which Local holds at {loc_adm}; "
              f"statement instance holds at all.  Among the {tot - adm} non-admitted: origin not injective at {inj_fail_nonadm}, "
              f"Local but not exactly one involution at {uniq_fail_nonadm}")
    # show both admitted shapes and the non-admitted collision explicitly
    T = tests["T = True"]
    shown = set()
    for y in all_records(B, S, 2):
        k = tuple(count(B, y, d) for d in range(B.n))
        cards = tuple(tuple(len(m) for m in row) for row in y)
        uniform = all(len(set(row)) == 1 for row in cards)
        if uniform and k in ((1, 1, 0), (1, 0, 1), (1, 1, 1)) and k not in shown:
            shown.add(k)
            acc, inj, loc, ws, holds, D = frozen_part2_at(B, L, T, y)
            print(f"      k={k}: Accept={acc}  darts={D}  origins={[origin(L, a) for a in D]}  injective={inj}  Local={loc}  "
                  f"#involutions={len(ws)}" + (f"  w={dict(zip(D, ws[0]))}" if len(ws) == 1 else ""))
            if k == (1, 1, 1):
                check((not acc) and (not inj) and loc and len(ws) == 0,
                      "E1: with both alternatives present (not admitted) keys collide, Local holds, no involution exists")
    # Consumer on E1
    table = {}
    weight = lambda y: table.setdefault(y, rng.randint(-1000, 1000))
    for tname, T in tests.items():
        for okname, ok in (("True", lambda y: True), ("tag 1 present", lambda y: len(y[1][0]) == 1)):
            ni, nph, bij, s1, s2 = frozen_consumer_at(B, S, L, T, ok, 2, weight)
            print(f"      Consumer [{tname}; ok = {okname}]: |Indexed|={ni}, |Physical|={nph}, fibrewise bijection over pack: {bij}, "
                  f"weighted sums equal: {s1 == s2}")
            check(bij and s1 == s2 and ni == nph, f"E1 consumer [{tname}; {okname}]")

    print("   -- E2 (testBook, given good layout, but every multiset doubled: k = (2,2), not admitted)")
    B = test_book()
    L = probe_layout(B, True, False)
    y = tuple(tuple((False, True) for _ in range(2)) for _ in range(2))
    acc, inj, loc, ws, holds, D = frozen_part2_at(B, L, TAP, y)
    print(f"      Accept={acc}  #darts={len(D)}  origin injective={inj}  Local={loc}  #involutions={len(ws)}")
    check((not acc) and (not inj) and loc and len(ws) == 4, "E2: doubled copies give 4 involutions and non-injective keys")

    print("   -- E3 (testBook, good family, given good layout: EVERY directed test on the 4 darts, off-diagonal values)")
    y = C1_GOOD
    D = darts(L, y)
    offdiag = [(a, b) for a in D for b in D if a != b]
    n_local = n_ok = 0
    for mask in range(1 << len(offdiag)):
        rel = {offdiag[i] for i in range(len(offdiag)) if mask >> i & 1}
        T = lambda yy, a, b, rel=rel: (a, b) in rel
        loc = local(L, T, y, D)
        ws = linked_involutions(L, T, y, D)
        n_local += loc
        good = (not loc) or len(ws) == 1
        n_ok += good
        if not good:
            check(False, f"E3 test relation {sorted(rel)}")
    print(f"      {1 << len(offdiag)} directed tests; Local holds for {n_local}; [Local -> exactly one involution] holds for {n_ok}")
    check(n_ok == 1 << len(offdiag) and n_local == 256, "E3: all directed tests")
    # diagonal values T y a a are irrelevant because Pair demands a != b
    print("      (values T y a a never matter: Pair requires a != b)")


def part_F():
    print("=" * 100)
    print("F. C2 random sweep (random Books, admitted and non-admitted cardinality vectors, random Layouts and tests)")
    rng = random.Random(777)
    stats = dict(cases=0, admitted=0, adm_nonempty=0, adm_local=0, adm_local_nonempty=0, bad=0,
                 non_adm=0, non_adm_inj_fail=0, non_adm_uniq_fail=0)
    trials = 0
    while stats["admitted"] < 6000 and trials < 2000000:
        trials += 1
        n, r, t = rng.choice([1, 2, 2, 3, 3, 4]), rng.choice([1, 2, 3]), rng.choice([0, 1, 1, 2])
        roots = [rng.choice([0, 0, 1, 1, 2]) for _ in range(n)]
        top = [[rng.randint(0, roots[d]) for _ in range(r)] for d in range(n)]
        flux = [[rng.choice([-2, -1, -1, 0, 1, 1, 2]) for _ in range(t)] for d in range(n)]
        mark = [[rng.choice([-1, 0, 0, 1, 1, 2]) for _ in range(r)] for _ in range(t)]
        hit = [[top[d][x] + sum(flux[d][a] * mark[a][x] for a in range(t)) for x in range(r)] for d in range(n)]
        if any(h < 0 for row in hit for h in row) or not all(any(h >= 1 for h in row) for row in hit):
            continue
        size = [rng.choice([1, 1, 2, 3]) for _ in range(n)]
        anchor = [rng.randrange(size[d]) for d in range(n)]
        link = []
        for d in range(n):  # a random spanning arborescence out of the anchor plus random extra links
            order = [anchor[d]] + rng.sample([p for p in range(size[d]) if p != anchor[d]], size[d] - 1)
            lk = {(rng.choice(order[:i]), order[i]) for i in range(1, size[d])}
            lk |= {(p, q) for p in range(size[d]) for q in range(size[d]) if rng.random() < 0.2}
            link.append(lk)
        B = Book(n, r, t, size, anchor, link, hit, roots, top, flux, mark)
        if not B.wellformed():
            check(False, "generator produced a non-Book")
            continue
        ks = [k for k in itertools.product(range(3), repeat=n)]
        adm_ks = [k for k in ks
                  if sum(k[d] * roots[d] for d in range(n)) == 1
                  and all(sum(k[d] * flux[d][a] for d in range(n)) == 0 for a in range(t))]
        if not adm_ks:
            continue
        # layout
        num, pos, src = [], [], []
        for d in range(n):
            keys = [(x, u) for x in range(r) if hit[d][x] >= 1 for u in range(3)]
            m = rng.choice([0, 1, 1, 2, 2, 3])
            m = min(m, len(keys))
            num.append(m)
            pos.append([rng.randrange(size[d]) for _ in range(m)])
            src.append(rng.sample(keys, m))
        allsrc = [k for d in range(n) for k in src[d]]
        dst = [[(rng.choice(allsrc) if (allsrc and rng.random() < 0.85) else (rng.randrange(r), rng.randrange(4)))
                for _ in range(num[d])] for d in range(n)]
        L = Layout(B, num, pos, src, dst)
        if not L.wellformed():
            check(False, "generator produced a non-Layout")
            continue
        for k in [rng.choice(adm_ks)] + [rng.choice(ks)]:
            y = tuple(tuple((0,) * k[d] for _ in range(size[d])) for d in range(n))
            D = darts(L, y)
            if len(D) > 9:
                continue
            dens = rng.choice([1.0, 1.0, 0.9, 0.6])
            rel = {(a, b) for a in D for b in D if rng.random() < dens}
            T = lambda yy, a, b, rel=rel: (a, b) in rel
            acc, inj, loc, ws, holds, D = frozen_part2_at(B, L, T, y)
            stats["cases"] += 1
            if acc:
                stats["admitted"] += 1
                stats["adm_nonempty"] += len(D) > 0
                stats["adm_local"] += loc
                stats["adm_local_nonempty"] += (loc and len(D) > 0)
                if not holds:
                    stats["bad"] += 1
                    check(False, f"C2 statement instance fails: k={k} book={vars(B)} layout={vars(L)}")
                if len(D) <= 5:
                    check(sorted(linked_involutions_bruteforce(L, T, y, D)) == sorted(ws), "enumeration cross-check")
            else:
                stats["non_adm"] += 1
                stats["non_adm_inj_fail"] += (not inj)
                stats["non_adm_uniq_fail"] += (loc and len(ws) != 1)
    print(f"   {stats}")
    print(f"   admitted cases: {stats['admitted']} (with at least one dart: {stats['adm_nonempty']}; Local holds: {stats['adm_local']}; "
          f"Local with at least one dart: {stats['adm_local_nonempty']}); statement-instance violations: {stats['bad']}")
    print(f"   non-admitted controls: {stats['non_adm']}; origin not injective at {stats['non_adm_inj_fail']}; "
          f"Local but not exactly one involution at {stats['non_adm_uniq_fail']}  (the checker can see failures)")
    check(stats["bad"] == 0 and stats["admitted"] >= 6000, "C2 random sweep")
    check(stats["adm_local_nonempty"] > 100, "C2 random sweep exercises Local with darts")
    check(stats["non_adm_inj_fail"] > 0, "C2 random sweep has teeth")


def main():
    if os.environ.get("SI_BLIND_WORKER") != "1":
        print("refusing to run: SI_BLIND_WORKER=1 not set")
        return 2
    part_A()
    part_B()
    part_C()
    part_D()
    part_E()
    part_F()
    print("=" * 100)
    if FAILS:
        print(f"RESULT: {len(FAILS)} check(s) FAILED")
        for f in FAILS[:50]:
            print("  -", f)
        return 1
    print("RESULT: all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
