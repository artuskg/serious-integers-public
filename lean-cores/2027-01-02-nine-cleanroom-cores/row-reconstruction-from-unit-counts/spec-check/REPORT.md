# REPORT: specification check of claim C1 (`row-reconstruction-from-unit-counts`)

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

Question put: does `Frozen.Statement` say what `c1/CLAIM.md` says, no weaker
and no narrower?

**Answer: yes.** Each of the five hypotheses and each of the five direct
conclusions of the prose has a counterpart of the same strength and scope in
`Frozen.Statement`. The data types impose no restriction the prose does not
state. The closing "in particular" sentence is `Frozen.Consumer`, which the
frozen theorem `adapter` derives from `Statement` and which is equivalent to
two of the four conjuncts of its conclusion. I found no gap. The places where
the prose leaves a choice (what a "root interval" is, how ports are numbered,
what "equivalent, preserving the rows" means) are settled in sections 2 and 5
and do not affect the verdict.

Lean text is transcribed here in ASCII (`forall`, `exists!`, `sum`, `Sigma`,
`<=`, `!=`, `/\`, `->`, `~=` for an equivalence of types, `N` for the
naturals, `x` for the product type, `F`/`T` for the orientations
`false`/`true`). The packet file is the authority for the exact bytes.

## 0. Conditions of the review

- Input: only the packet (`CLAIMS.md`, `c1/CLAIM.md`, `c1/Frozen.lean`,
  `c1/TYPES.txt`). `shasum -a 256 -c SHA256SUMS` passed for all four files,
  and the hash of `c1/Frozen.lean` equals the one printed in `CLAIMS.md`
  (`682895cf...e770`). Log: `packet_sha256_check.log`.
- Lean and lake were not run, as instructed. What the elaborator made of the
  source is taken from `TYPES.txt`. Instances were evaluated by hand and with
  a Python model written by hand from the packet text (`check_c1.py`, which
  reads no file). Its final run met all 98 expectations (`check_c1.log`).
- Nothing outside the packet was read. One deviation from the output rule:
  a self-comparison step wrote a scratch copy of the script's own quick-mode
  output to the system temporary directory instead of the output folder. It
  holds no packet data and was left in place, since deletion was ruled out.

## 1. Dictionary: prose against Lean

Data (first paragraph of the claim)

- D1. "Take any natural v and k." Lean: `forall (v k : N)` at the head of
  `Statement`. No side condition such as `0 < k`; `v = 0` and `k = 0` are
  included (tested in 3.5).
- D2. "v physical rows and k possible edge addresses, each with two
  orientations." Lean: rows are `Fin v`; `Key k := Fin k x Bool`.
- D3. "A row has a natural name, a root flag, a list of child lengths and a
  finite number of ordinary ports." Lean: `name : Fin v -> N`,
  `root : Fin v -> Bool`, `children : Fin v -> List N`,
  `degree : Fin v -> N`.
- D4. "A dart is a row and one of its ports." Lean:
  `Dart r := Sigma i, Fin (r.degree i)`.
- D5. "Its label consists of an address and an orientation." Lean:
  `label : forall i, Fin (degree i) -> Key k`; `key r d := r.label d.1 d.2`.
- D6. "Reversal toggles the orientation." Lean: `flip a := (a.1, !a.2)`.
- D7. "From a label one can read a source name and port and a natural
  contribution at each natural coordinate n." Lean:
  `source : Key k -> N x N` and `mark : Key k -> N -> N`, both fields of
  `Rows`, hence arbitrary and universally quantified together with `r`. This
  is the widest reading of the sentence: any fixed decoder is an instance.

Hypotheses (second paragraph); `Hyp r := Local r /\ Balanced r`

- H1. "Assume at most one root." Lean: `roots r <= 1`, with
  `roots r := sum i, if r.root i then 1 else 0`.
- H2. "Each dart must report a label whose decoded source agrees with its
  name and port." Lean:
  `forall d : Dart r, r.source (key r d) = (r.name d.1, d.2.val)`.
- H3. "For a row named a with child lengths l1,...,lh the sum of the
  contributions on its darts at n equals the number of consecutive half-open
  intervals of these lengths, starting at a+1, that contain n." Lean:
  `forall i n, (sum a, r.mark (r.label i a) n) = tiles n (r.name i + 1) (r.children i)`,
  where `tiles n a [] = 0`,
  `tiles n a (d :: ds) = seg a (a+d) n + tiles n (a+d) ds` and
  `seg a b n = if a <= n /\ n < b then 1 else 0`.
- H4. "On their reversed labels that sum is zero for a root, and otherwise
  the indicator of [a, a+1+sum l)." Lean:
  `forall i n, (sum a, r.mark (flip (r.label i a)) n) = if r.root i then 0 else span r i n`,
  with `span r i n := seg (r.name i) (r.name i + 1 + (r.children i).sum) n`.
- H5. "At each address, the numbers of darts posting the two orientations
  are equal." Lean: `Balanced r := forall c : Key k,`
  `(sum d, if key r d = c then 1 else 0) = sum d, if flip (key r d) = c then 1 else 0`.
  At `c = (a, o)` this says that as many darts post `(a, o)` as post
  `(a, not o)`; the two orientations of an address give the same equation.
- H6. "There is no initial requirement on uniqueness of names or of labels,
  or on the existence of a global pairing." Lean: `Rows` and `Hyp` contain
  none. Confirmed from the inside: `Local` holds for two rows with the same
  name and the same label (probe "twins", 3.5) and for `bad`, which has no
  pairing.

Conclusions (third paragraph)

- Ca. "at every n, the number of rows named n equals the number of root
  intervals containing n". Lean, first conjunct of `Cover r` at every n:
  `(sum i, if n = r.name i then 1 else 0) = (sum i, if r.root i then span r i n else 0)`.
- Cb. "and is at most the number of roots." Lean, second conjunct of
  `Cover r` at every n: `(sum i, if n = r.name i then 1 else 0) <= roots r`.
- Cc. "The names are injective." Lean: `Function.Injective r.name`.
- Cd. "Zero roots implies zero rows." Lean: `roots r = 0 -> v = 0`.
- Ce. "There exists exactly one fixed-point-free involution of the physical
  darts sending every label to its reversal." Lean: `exists! w, Linked r w`
  for `w : Dart r -> Dart r`, with `Linked r w :=`
  `Function.Involutive w /\ forall d, w d != d /\ key r (w d) = flip (key r d)`.
- Cf. "In particular for any further predicate on these data, keeping the
  injectivity check and an explicit such involution is equivalent,
  preserving the rows, to using just the hypotheses and this predicate."
  Lean: `Consumer`, obtained from `Statement` by `adapter` (2.8).

The fourth paragraph of the claim describes the intended application and the
limits of the statement. It adds no hypothesis and no conclusion (section 5).

Result of the comparison:

- Not weaker. `Hyp` assumes nothing beyond H1..H5, each of which the prose
  states, and each conclusion sentence Ca..Ce has a conjunct that says the
  same thing; Cf follows through `adapter`.
- Not narrower. The statement ranges over every `v`, every `k` and every
  `Rows v k`, with arbitrary decoders `source` and `mark`, arbitrary degrees
  and arbitrary child lists; there is no side condition, and the degenerate
  cases (no rows, no addresses, no ports, zero-length children, loops) are
  inside its scope.

## 2. Attacks

### 2.1 Casts

The statement lives entirely in `N`, `N x N`, `Key k` and `Dart r`. The only
coercions are `Fin.val` (the port in H2, and `i.val`, `c.1.val`, `p.val`
inside the three instances), `Bool` used as a proposition (`if r.root i`,
printed `r.root i = true` in `TYPES.txt`) and `Subtype.val` in `Consumer`.
There is no `Nat.cast` and no integer, rational or real type, so no sum can
change value by passing through a cast.

`Fin` numerals do not wrap: `i = 0`, `i = 1` with `i : Fin 2` and
`(0, false) : Key 2` in `good`; `(0, ...) : Key 1` in `edge` and in the proof
of `excluded`; indices `0`, `1 : Fin 2` in `NontrivialCase`. In `edge`,
`decide (p.val = 1)` compares naturals. In `good` and `bad` the label
`(p, ...)` reuses the port `p : Fin (degree i)` as an address; this typechecks
because `degree` is the constant `2 = k` (resp. `1 = k`), an identity of
types, not a truncating conversion.

The port in H2 is the 0-based index `d.2.val`. Because `source` is an
arbitrary function and no conclusion mentions it, the numbering convention
carries no content: a decoder for 1-based ports is turned into one for
0-based ports by shifting its second component.

### 2.2 Truncated subtraction and division

`Frozen.lean` contains no `-`, `/` or `%` outside comment delimiters and
subtype braces (`unicode_inventory.log`). The only arithmetic is `+` on
naturals and comparison. Nothing can truncate.

### 2.3 Quantifier order

`Statement` is

    forall v k (r : Rows v k), Hyp r ->
      Cover r /\ Function.Injective r.name /\ (roots r = 0 -> v = 0) /\ exists! w, Linked r w

- All four conclusions stand under the one implication (the arrow binds
  weaker than `/\`; `TYPES.txt` prints it this way).
- The involution is chosen after `r` (`exists!` inside `forall r`), as in
  the prose. No uniform choice is claimed or stated.
- H3 and H4 are `forall i n`: every row and every natural coordinate,
  including coordinates outside all intervals.
- `Balanced` is `forall c : Key k`: every address in both orientations,
  including unused addresses, where it reads 0 = 0.
- `Cover` is `forall n, (count n = cover n) /\ (count n <= roots r)`. Both
  parts hold at every n; the sums are parenthesised in the source and
  `TYPES.txt` prints the conjunction inside the binder.
- `Linked r w` is `Function.Involutive w /\ forall d, (A d /\ B d)` with
  `A d := w d != d` and `B d := key r (w d) = flip (key r d)`: both pointwise
  clauses are under `forall d`.
- `Consumer` is `forall v k ok, exists e, forall x, (e x).val = x.1.val` with
  `e : Wired v k ok ~= Posted v k ok`. The equivalence may depend on the
  predicate, which is all the prose asks.

### 2.4 Implicit class assumptions

No `#check` type in `TYPES.txt` carries an instance binder
(`types_crosscheck.log`). `Statement` and `Consumer` are closed propositions
and `Rows` is a plain structure of functions. The instances used inside the
definitions are the canonical ones for concrete types: `Fintype` on `Fin v`,
on `Fin (r.degree i)` and on the sigma type `Dart r` (so a sum over darts is
a sum over all pairs of a row and one of its ports); decidable equality on
`Fin k x Bool` and on `N`; decidability of `a <= n /\ n < b`. The choice of a
`Decidable` instance cannot change the value of an `if`.

The file contains no `instance`, `notation`, `macro`, `syntax`, `open`,
`attribute`, `local` or `set_option`, and no `sorry`, `axiom` or
`native_decide` (`unicode_inventory.log`), so nothing in it can redefine
`sum`, `exists!`, `Sigma`, `<=` or `+`. The sigma glyph occurs exactly twice
(`Dart`, `Wired`) and the summation glyph exactly eight times (`roots`, H3,
H4, twice in `Balanced`, three times in `Cover`). No invisible or
direction-changing character occurs in `Frozen.lean` or `CLAIM.md`.

### 2.5 Uniformity of constants

There is no constant to be uniform in. The numerals of the statement are the
root bound `1` in H1, the offsets `+ 1` in H3 and in `span`, and the values
`0`, `1` of indicators. None is existentially quantified and none depends on
`v`, `k` or `r`. The bound in Cb is `roots r`, the instance's own root count,
as in the prose.

### 2.6 Vacuous hypotheses

`Hyp` is satisfiable well beyond trivial cases, is not the conclusion in
disguise, and has no idle conjunct.

- Satisfiable: `good` (two rows joined by two parallel edges, with
  `NontrivialCase`), `edge`, my four-row instance (3.4), all 2,500 generated
  trees with up to 6 rows and 16 darts marked the way the claim's last
  paragraph describes (4.2), and 30,333 skeletons of the bounded search
  (4.3), of which 22,272 have three rows.
- Not the conclusion in disguise: `Local` alone admits duplicate names and
  duplicate labels (twins) and an unpaired dart (`bad`); `Balanced` alone
  says nothing about names. Only the combination forces the conclusion.
- No idle conjunct: for each of H1..H5 there is an instance that satisfies
  the other four and violates the conclusion (3.5). Each hypothesis is
  needed, so none could have been weakened or dropped unnoticed.

### 2.7 Definitions that unfold to something else

`TYPES.txt` heads exactly the 26 declarations of `Frozen.lean`, in the same
order (`types_crosscheck.log`), and each printed body agrees with the source
on reading. Points checked:

- `flip` is `Frozen.flip`, not the core function `flip`: `TYPES.txt` prints
  `Frozen.flip` at every use (`Local`, `Balanced`, `Linked`,
  `NontrivialCase`).
- `tiles n a ds` equals `seg a (a + ds.sum) n`, the indicator of the union of
  the consecutive intervals (induction on `ds`; 22,521 argument triples in
  the script). The count in H3 is therefore 0 or 1 and zero-length entries
  contribute nothing, exactly as in the prose. `#print tiles` shows only the
  compiled recursor form; the instances of `tiles.eq_1` and `tiles.eq_2` that
  the elaborated proofs of `satisfier` and `boundary` invoke agree with the
  two source equations.
- `span` has the bounds of the prose exactly: from `a`, closed, to
  `a + 1 + sum`, open.
- `roots` counts the rows whose flag is `true`; `Cover` counts rows by
  `n = r.name i`.
- `Balanced` over all keys states each address's equation twice. Restricting
  it to the keys `(a, false)` changes its truth value on none of 18,011
  instances.
- `Linked` contains all three properties the prose names. Two of them are
  implied in context (section 5), so their presence neither adds nor removes
  anything.
- `exists! w, P w` is `exists w, P w /\ forall y, P y -> y = w`, with
  equality of functions `Dart r -> Dart r`. On an empty dart set the empty
  function is the one solution, which is also what "exactly one" means there
  in the prose.
- The binders `v k r` in `Statement`, `Posted`, `Wired` and `Consumer` shadow
  the section variables; `TYPES.txt` shows `Statement : Prop` and
  `Consumer : Prop` with no parameter left over.

### 2.8 Does the Statement really feed the Consumer?

`Posted v k ok := { r // Hyp r /\ ok r }`,
`Wired v k ok := Sigma x : { r // Hyp r /\ ok r /\ Function.Injective r.name }, { w // Linked x.val w }`,
`Consumer := forall v k ok, exists e : Wired v k ok ~= Posted v k ok, forall x, (e x).val = x.1.val`.

- It is fed. `adapter : Statement -> Consumer` is proved in the frozen file
  itself and `TYPES.txt` prints its term, without `sorry`. The proof applies
  the hypothesis twice, as `h n m a ha`: injectivity of the forgetful map uses
  `.2.2.2.unique`, the uniqueness half of Ce; surjectivity uses `inj`, which
  is Cc, and the witness `w, hw`, the existence half of Ce.
- It is not provable without what it consumes. Take `Hyp r` and the
  predicate `ok := fun r' => r' = r`. Then `Posted v k ok` has exactly one
  element, so `Wired v k ok` has exactly one element, and that element lies
  over `r`: this is `Function.Injective r.name` together with exactly one
  `w` with `Linked r w`. Hence `Consumer` is equivalent to
  `forall v k r, Hyp r -> Function.Injective r.name /\ exists! w, Linked r w`,
  the conjuncts Cc and Ce of `Statement` (informal argument).
- It is not vacuous: by `satisfier`, `Posted 2 2 (fun _ => True)` contains
  `good`.
- It consumes the same objects: the same `Hyp`, the same `Linked`, the same
  type `Rows v k`. `ok : Rows v k -> Prop` is arbitrary and may inspect
  `source` and `mark` as well, which is "any further predicate on these
  data". Since `Posted` is a subtype, the equation `(e x).val = x.1.val`
  determines `e`: the equivalence is the map that forgets the injectivity
  proof and the involution.
- What it does not consume, the conjuncts `Cover` and `roots r = 0 -> v = 0`,
  are the direct claims Ca, Cb, Cd of the prose and are not part of its "in
  particular" sentence.

## 3. Tests of instances

Vector layout: H1 H2 H3 H4 H5, then Ca Cb Cc Cd Ce. Hand evaluation and both
encoders of `check_c1.py` agree on every line.

| instance | role | H1..H5 | Ca..Ce | `Linked` functions |
|---|---|---|---|---|
| `good` | given satisfier | TTTTT | TTTTT | 1 of 256 |
| `bad` | given excluded case | TTTTF | FTTTF | 0 of 1 |
| `edge` | given boundary case | TTTTT | TTTTT | 1 of 4 |
| mine, 4 rows, 6 addresses | own, positive | TTTTT | TTTTT | 1 |
| empty group, v = 0, k = 3 | own, degenerate | TTTTT | TTTTT | 1 (empty function) |
| lone root, k = 0, child lengths [0,0] | own, degenerate | TTTTT | TTTTT | 1 (empty function) |
| two port-free roots, both named 1 | own, H1 removed | FTTTT | TTFTT | 1 |
| one root, labels F F T T at one address | own, H2 removed | TFTTT | TTTTF | 2 |
| rootless loop paying its own span | own, H3 removed | TTFTT | FFTFT | 1 |
| one port-free row that is not a root | own, H4 removed | TTTFT | FFTFT | 1 |
| two non-root twins named 1, same label | own, H5 removed | TTTTF | FFFFF | 0 |

### 3.1 The satisfier `good`

Row 0 is named 1, is the root, has child lengths [1] and ports labelled
(0,F), (1,F). Row 1 is named 2, is not a root, has no children and ports
labelled (0,T), (1,T). `source (a, o) = (if o then 2 else 1, a)`; `mark` is
`seg 2 3` on (0,F) and 0 elsewhere.

- H1: one root. H2: (0,F) decodes to (1,0), (1,F) to (1,1), (0,T) to (2,0),
  (1,T) to (2,1), each the name and port of the dart that posts it.
- H3: row 0 gives `seg 2 3 n + 0`, and one interval [2,3) of length 1 starts
  at 1+1; row 1 gives 0 and has no interval.
- H4: row 0 is the root and its reversed labels (0,T), (1,T) have mark 0;
  row 1 gives `mark (0,F) + mark (1,F) = seg 2 3 n`, the indicator of
  [2, 2+1+0).
- H5: each of the four keys is posted once.
- `NontrivialCase good`: both degrees are 2, one root, `children 0 = [1]`,
  and the darts (row 0, port 0) and (row 1, port 0) lie on different rows
  with keys (0,F) = flip (0,T).
- Conclusion: the names 1 and 2 fill the root interval [1,3) once each, and
  exactly one of the 256 functions on the four darts is `Linked`: it swaps
  (0,0) with (1,0) and (0,1) with (1,1).

The frozen comment (the first edge joins the rows, the second is parallel
with zero mark) describes this instance correctly, and its marking is the
one of the claim's last paragraph. The hypotheses of the prose and `Hyp` are
both true here for the same reasons, so the satisfier is a satisfier of the
claim and not only of the Lean.

### 3.2 The excluded case `bad`

One root named 1 with child lengths [1] and a single port labelled (0,F),
marked `seg 2 3`. H1..H4 hold (this is `Local bad`, the second half of
`boundary`): the decoded source is (1,0); the mark equals the one child
interval [2,3); the reversed label (0,T) has mark 0. H5 fails at address 0:
one dart posts F and none posts T. `excluded` uses exactly this
(`h.2 (0,false)`), and the prose excludes the instance for the same reason.

The exclusion is needed and not a convenience. The conclusion is false here:
no row is named 2 although the root interval [1,3) contains 2, and a single
dart has no fixed-point-free involution. So `Balanced` cannot be weakened to
make room for `bad`, in the prose or in the Lean.

### 3.3 The boundary case `edge`

One root named 1 without children, two ports labelled (0,F) and (0,T), all
marks 0, `source (0, o) = (1, if o then 1 else 0)`. `Hyp edge` holds (first
half of `boundary`) and so do the five hypotheses of the prose. The
conclusion holds: the name 1 fills the root interval [1,2), and the one
`Linked` function among the four swaps the two ports.

Two things sit on the boundary here and both texts treat them alike: an
edge whose two ends are on the same row (neither text forbids it, and
`Linked` does not require `(w d).1 != d.1`), and an edge with zero mark at
both ends. The other half of `boundary`, `Local bad`, puts the excluded case
exactly one hypothesis outside `Hyp`.

### 3.4 An instance of my own

`mine : Rows 4 6`. A tree 3 -> 4 -> 5 and 3 -> 6 in preorder names that start
at 3 instead of 0 or 1; physical rows out of name order (names 5, 3, 6, 4);
root child lengths [2, 0, 1] with a zero-length entry; the parent end of the
edge 3 -> 4 carries orientation T while the other two parent ends carry F; a
chord 5 -- 6 and a loop at 4, both with zero marks; address 5 unused.

- Labels: row 0 (named 5): (2,T) (3,F). Row 1 (named 3, root): (0,T) (1,F).
  Row 2 (named 6): (1,T) (3,T). Row 3 (named 4): (0,F) (2,F) (4,F) (4,T).
- Marks: (0,T) is 1 on [4,6), (1,F) is 1 on [6,7), (2,F) is 1 on [5,6), all
  else 0. `source` sends each posted key to the name and port of its dart.
- H3 at the root: [4,6) + [6,7), and the intervals of lengths 2, 0, 1 from 4
  are [4,6), [6,6), [6,7). H4 at the row named 4: the reversed labels (0,T),
  (2,T), (4,T), (4,F) give [4,6), the indicator of [4, 4+1+1). The remaining
  rows are checked the same way.
- All ten components are true in both encoders. The names 3..6 fill the root
  interval [3,7) once each. The unique `Linked` function pairs (0,0) with
  (3,1), (0,1) with (2,1), (1,0) with (3,0), (1,1) with (2,0), (3,2) with
  (3,3).

### 3.5 Probes of my own

Degenerate positives. The empty group (v = 0) satisfies `Hyp` and the
conclusion, with the empty function as the one involution. A lone root with
k = 0 and child lengths [0,0] does too: zero-length intervals contain no n in
either text.

One probe per hypothesis: that hypothesis fails, the other four hold, and
the conclusion fails.

- H1 removed: two rows, both roots named 1, no ports. Ca and Cb still hold
  (two rows named 1, two root intervals, two roots); injectivity fails.
- H2 removed: one root named 1 with four ports labelled (0,F), (0,F), (0,T),
  (0,T) and zero marks. Two `Linked` functions exist.
- H3 removed: one non-root row named 1 with a loop (0,F), (0,T) and
  `mark (0,F)` equal to 1 at n = 1 only. H4 is paid by the row's own label;
  there is no root and one row.
- H4 removed: one non-root row named 1 without ports. No root and one row.
- H5 removed: two non-root rows named 1, each with one port labelled (0,T),
  and `mark (0,F)` equal to 1 at n = 1 only. Every conclusion fails.

## 4. Independent checks of the formal statement

### 4.1 Why the statement is true (informal, not kernel-checked)

Let N(c) be the number of darts posting the key c. `Balanced` says
N(c) = N(flip c).

1. For every n, the sum over all darts of `mark (key d) n` equals the sum
   over all darts of `mark (flip (key d)) n`: both are the sum over keys c of
   N(c) * `mark c n`.
2. Group the darts by row and use H3 and H4, with `tiles` = indicator of
   [a+1, a+1+sum) and `span` = that indicator plus the indicator of n = a.
   The total over all rows of (`span` minus [n = name]) equals the total of
   `span` over non-root rows, so the number of rows named n equals the total
   of `span` over root rows. This is Ca; Cb follows because `span <= 1`.
3. With H1 at most one row is named n, for every n: Cc. Without a root no
   row is named n, for every n: Cd.
4. By H2 and Cc equal keys decode to the same row and port, so `key` is
   injective and N(c) <= 1. With N(c) = N(flip c), each dart d has exactly
   one dart posting `flip (key d)`. That map is an involution without fixed
   points, and every `Linked` function equals it: Ce.

H5 is used in step 1, H3 and H4 in step 2, H1 in step 3, H2 in step 4, which
matches the five probes of 3.5.

### 4.2 Two encoders, compared and mutated

`check_c1.py` holds a literal transliteration of the Lean definitions and,
separately, an encoder written from the prose in a different style (interval
lists, per-address counts, pairings instead of functions). Both are run on
18,011 instances: 2,500 generated trees, 7,500 instances one to three
mutations away from them, 8,000 random small instances with and without one
mutation, and the 11 fixed instances of section 3. Thirty-four candidate
instances were left out because their label multiplicities would make the
walk over candidate functions exceed 20,000.

- All ten components agree on every instance, and each component takes each
  truth value at least 2,177 times.
- The set of `w` with `Linked r w` equals the set of label-reversing
  pairings of the darts on every instance (none on 7,177, one on 10,586, two
  on 139, more on 109).
- `Hyp` holds on 5,209 instances and the conclusion holds on all of them.
- Fifteen deliberately wrong variants of the Lean encoder are each told
  apart from the prose encoder by the same corpus:

| component | wrong variant | instances that tell it apart |
|---|---|---|
| H1 | `roots <= 2` | 1,961 |
| H2 | source compared on the name only | 1,557 |
| H3 | intervals start at `a` instead of `a+1` | 5,024 |
| H3 | every child interval starts at `a+1` | 3,194 |
| H3 | `seg` closed on the right | 5,610 |
| H4 | span `[a, a+sum)` | 5,252 |
| H4 | root and non-root branches swapped | 7,381 |
| H4 | sum taken on the labels, not their reversals | 4,403 |
| H5 | orientation totals instead of per address | 924 |
| Ca | cover summed over non-root rows | 6,933 |
| Ca | cover by the root's child intervals | 5,790 |
| Cb | `<= 1` instead of `<= roots` | 3,582 |
| Cd | converse implication | 3,100 |
| Ce | `exists` instead of `exists!` | 248 |
| Ce | label kept instead of reversed | 6,069 |

So the comparison is sensitive to the off-by-one, branch, scope and
quantifier slips a formalisation of this claim could contain, and it finds
none in the frozen definitions.

### 4.3 Bounded exhaustive search for a counterexample

The conclusion of `Statement` mentions neither `source` nor `mark`. A
skeleton (names, root flags, child lists, degrees, labels) is therefore a
counterexample exactly when some `(source, mark)` satisfies `Hyp` and the
conclusion fails. Existence of a source is a consistency test. Existence of
marks is, coordinate by coordinate, a system with right-hand sides 0 or 1,
solved exactly; the solver agrees with brute force over marks with values
0..2 on 576 skeletons, and every witness it returns is checked again with
the literal `Hyp`.

| box | rows | addresses | degree | names | child lists | skeletons | with `Hyp` for some decoder | counterexamples |
|---|---|---|---|---|---|---|---|---|
| A | 0..2 | 0..2 | up to 3 | 0..4 | 10, sums 0..3, zero entries included | 74,520,103 | 8,061 | 0 |
| B | 3 | 0..2 | up to 2 | 0..3 | 4 | 314,736,640 | 1,536 | 0 |
| C | 3 | 3 | up to 2 | 0..2 | 4 | 1,099,104,768 | 20,736 | 0 |

In all 30,333 satisfiable skeletons the names are injective and exactly one
`Linked` function exists: the fibre of `Wired -> Posted` over the instance
has exactly one element, which is what `Consumer` states.

## 5. Observations that are not gaps

1. "Root interval" is not defined in the prose. The Lean takes the interval
   [a, a+1+sum l) of a root row, the interval H4 uses for the other rows.
   The other candidate, the root's child intervals from a+1, would make Ca
   false on the packet's own satisfier (`good` at n = 1: one row is named 1
   and no child interval contains 1) and is one of the variants told apart
   in 4.2. Only one reading is tenable and it is the Lean's.
2. H3 sees the child lengths only through their sum, in the prose as in the
   Lean: consecutive intervals are disjoint and their union is
   [a+1, a+1+sum l). Keeping a list is faithful to the wording and carries no
   extra content.
3. In `Linked`, `w d != d` follows from the label clause because
   `flip c != c` (dropping a clause can only add functions, and the number
   of qualifying functions is unchanged on all 18,011 instances). Dropping
   `Function.Involutive` enlarges the predicate (on 2,563 instances) but
   never changes the truth of `exists! w, Linked r w`:
   the pointwise clause has, as its number of solutions, the product over
   darts d of N(flip (key d)), which is 1 exactly when every posted label
   and its reversal are posted once, and that is exactly when one pairing
   exists. The Lean states all three properties, as the prose does, and
   `Wired` stores a function with all three.
4. Connectivity. Neither text assumes or asserts it. It does follow from the
   hypotheses in either reading: by H4 a non-root row named a has a dart
   whose reversed label has mark 1 at a; some dart posts that label, by H5,
   and it sits, by H3, on a row whose child intervals contain a, hence on a
   row with a smaller name; descending names end at the root. No
   disconnected row graph occurs among the 30,333 satisfiable skeletons.
   This is a consequence shared by both texts, not a difference between
   them, and the claim's sentence speaks of the disk and of planar topology,
   which the Lean does not model at all.
5. The fourth paragraph of the claim is commentary: not formalised and, by
   its own words, not asserted. Its one checkable part, the marking rule
   ("the mark at the parent end of a tree edge is the child interval
   indicator, zero at every other end"), is consistent with `Hyp`: all 2,500
   generated trees marked this way satisfy `Hyp` in both encoders, as do
   `good` and my instance. "The root bound supplied by terminal consumption"
   is H1 taken as a hypothesis, which is how the Lean has it.

## 6. Limits of this review

- Lean was not run. That `Frozen.lean` elaborates, and to what, rests on
  `TYPES.txt`; I checked it against the source by reading and with
  `types_crosscheck.py`, not by recompiling.
- Mathlib was not inspected. `sum`, `exists!`, `Function.Injective`,
  `Function.Involutive`, `Equiv` and the `Fintype` instance on sigma types
  are taken with their standard meaning.
- The Python encoders are my transliterations. They are anchored on the
  truth values that the frozen theorems `satisfier`, `excluded` and
  `boundary` state, and they agree with hand evaluation on the instances of
  section 3.
- Sections 4.2 and 4.3 are evidence about the content of the statement, not
  a proof of it, and the argument in 4.1 is informal. The verdict concerns
  the match between statement and prose, not the existence of a proof.

## 7. Files in the output folder

- `REPORT.md`: this report.
- `check_c1.py`, `check_c1.log`, `check_c1.stderr.log`: the model checks of
  sections 3 and 4 and their final run (98 expectations met, none failed,
  empty error output). A repeat of the full run reproduced the log byte for
  byte.
- `check_c1.attempt1.log`, `check_c1.attempt1.stderr.log`: a first run that
  stopped in section [3] on an assertion of the script itself (a mutated
  instance made the walk over candidate functions too large). The corpus cap
  was added and, because that changes the corpus, the run was repeated from
  the start instead of resumed. The interrupted attempt is kept as it was,
  with the folder path shortened in the traceback.
- `unicode_inventory.py`, `unicode_inventory.log`: character inventory of
  the packet files, search for `-`, `/`, `%` and for escape-hatch keywords.
- `types_crosscheck.py`, `types_crosscheck.log`: declaration lists of
  `Frozen.lean` and `TYPES.txt` compared.
- `packet_sha256_check.log`: checksum verification of the packet.
- `SHA256SUMS`: checksums of the files above.
