# Blind specification check: C1 and C2

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

Packet: [path withheld] The `SHA256SUMS` digest is `6d8ab1456df133edc3dc60cad88d9150d0022c37cd8bdb2a518062c098d6c545` as expected, all seven listed files match it, and the two Lean digests quoted in `CLAIMS.md` match too.

Only the packet was read. Lean was not run. Section 5 says what the verdicts rest on.

## Verdicts

- **C1**: `Frozen.Statement` says what `c1/CLAIM.md` says, no weaker and no narrower.
- **C2**: `Frozen.Statement` says what `c2/CLAIM.md` says, no weaker and no narrower.

One finding lies outside that question and outside the card: line 2 of both Lean files imports `Mathlib.Basic.Real.Basic`, a module I do not believe exists (section 1). It needs a look before anything is kernel-checked against these bytes.

## 1. Outside the card: the import on line 2

Both `c1/Frozen.lean` and `c2/Frozen.lean` have this header:

```
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
```

As far as I know, Mathlib has no `Mathlib/Basic/` directory, the real numbers are in `Mathlib.Data.Real.Basic`, and none of the other five imports brings in the reals. If that is right, these exact bytes stop at the import, so they cannot be what produced `TYPES.txt`, whose `Consumer` mentions `ℝ`.

I could not verify this: the blind rules exclude everything outside the packet, so I did not compile. Mathlib may have changed after my training data, or the build may supply its own module of that name. Compiling either file on its own settles it.

The meaning of `Statement` is not affected, because `ℝ` occurs only in `Consumer`. If the line is corrected to `import Mathlib.Data.Real.Basic`, no declaration changes and everything below still applies, but the file digest changes.

## 2. C1

### 2.1 Claim against Lean

| Claim in words | `c1/Frozen.lean` | Agrees |
|---|---|---|
| A finite catalog of tags d | `d : Fin n`, for every `n` | yes |
| Each tag has a finite set of positions with one anchor | `size : Fin n → ℕ`, `anchor d : Fin (size d)`, which forces at least one position | yes |
| A directed link relation reaching every position from the anchor | `link d : Fin (size d) → Fin (size d) → Prop`, `reach : ∀ d p, Relation.ReflTransGen (link d) (anchor d) p` | yes |
| Each position has its own type of numerical states, possibly empty | `S : (d : Fin n) → Fin (B.size d) → Type`, no class required of `S d p` | yes; Lean allows any type |
| A record family is a multiset of states at every position of every tag, with no bound on cardinalities | `Records B S = (d) → (p) → Multiset (S d p)` | yes |
| Natural hit(d,x), top(d,x), roots(d), with top(d,x) ≤ roots(d) | `hit top : Fin n → Fin r → ℕ`, `roots : Fin n → ℕ`, `small` | yes |
| Each tag has at least one positive hit | `live : ∀ d, ∃ x, 1 ≤ hit d x` | yes |
| Integers flux(d,a) and mark(a,x) | `flux : Fin n → Fin t → ℤ`, `mark : Fin t → Fin r → ℤ` | yes |
| hit(d,x) = top(d,x) + Σ_a flux(d,a) mark(a,x) | `pieces`, an equation in ℤ with `hit` and `top` cast | yes |
| Admitted: linked positions have equal cardinalities; Σ_d k(d) roots(d) = 1; Σ_d k(d) flux(d,a) = 0 for each a; k(d) is the cardinality at the anchor | `Accept`, three conjuncts; `count B y d = (y d (B.anchor d)).card` | yes |
| For every admitted family and x, the total weighted hit equals the total weighted top and is at most one | `Cover B y` | yes |
| A unique function gives each tag absence or one state at every position, and its flattening is the family | `∃! c : Picks B S, pack B c = y`, with `Picks B S = (d) → Option ((p) → S d p)` | yes |
| Absence gives empty multisets throughout the tag, presence gives the singletons | `pack`: `none ↦ 0`, `some f ↦ {f p}` | yes |
| The consumer takes an arbitrary further predicate and gives an equivalence from admitted filtered choices with the cover property to admitted filtered families, the forward map being flattening | `Consumer`: `∃ e : Expanded B S ok ≃ NewAccepted B S ok, ∀ c, (e c).val = pack B c.val` | yes |
| For any finite instances of the two subtypes and any real weight on record families, the weighted sums coincide | `∀ [Fintype (Expanded B S ok)] [Fintype (NewAccepted B S ok)] (w : Records B S → ℝ), ∑ … = ∑ …` | yes |
| The state types are not asked to be finite | no instance binder on `S` anywhere | yes |
| The application paragraph | not formalized; the claim itself calls it separate steps | not in scope |

`Statement` is `∀ n r t B S y, Accept B y → Cover B y ∧ ∃! c, pack B c = y`. The Lean has no hypothesis the claim lacks, and the claim has no conclusion the Lean lacks.

### 2.2 Attacks

- **Casts.** ℕ meets ℤ in two places only. In `pieces`, `hit` and `top` are cast before the integer sum is added. In the flux test of `Accept`, `count` is cast before it is multiplied by `flux`. `TYPES.txt` shows both casts on the natural-number factor, not on a result. The roots test and both `Cover` sums are plain ℕ statements without subtraction, so they mean the same as the integer statements in the claim.
- **Truncated subtraction and division.** There is none in `Book`, `Accept`, `Cover`, `Statement` or `Consumer`. The `-1` in `testBook.flux` is an integer literal.
- **Quantifier order.** The catalog `B` and the state types `S` are fixed before the family `y`. `∃!` ranges over all of `Picks B S`, not over a subtype, so uniqueness is among all choice functions. In `Consumer` the equivalence `e` is chosen before the `Fintype` instances and the weight.
- **Implicit class assumptions.** The file has no instance `variable`. The only instance binders are the two `Fintype` binders in `Consumer`, which the claim states. `Statement` and `Consumer` are closed terms of type `Prop`.
- **Uniformity of constants.** No constant or bound is chosen existentially. The only existential objects are `c`, which is per family as in the claim, and `e`.
- **Vacuous hypotheses.** `Accept` is satisfiable: the given satisfier, my instances, and 37,335 admitted cases in the sweep. Each field of `Book` is load-bearing: dropping `live`, `small`, `reach` or `pieces` alone gives an admitted family where the conclusion fails (`model_check.log`, part C.3). The `anchor` field is what makes `pack` injective; with a tag of size 0, `none` and `some` of the empty function would both pack to the empty family.
- **Definitions that unfold to something else.** I compared every printed definition in `TYPES.txt` with the source and with the words. None differs.
- **Consumer not fed.** `adapter : Statement → Consumer` is in the file. Its printed term applies `h` twice: `(h n r t B S …).right` gives injectivity from the uniqueness half, and `And.casesOn (h n r t B S …)` gives surjectivity from `Cover` and existence. Both conjuncts of the conclusion are used.

### 2.3 Tests

`testBook` has two tags with two positions each, hits equal to the identity matrix, roots (1,0), top 1 at tag 0, flux −1 and +1, and mark 1 at name 1. Its four proof fields hold in the model.

| Object | Anchor cardinalities | `Accept` | `Cover` | Picks `c` with `pack c = y` |
|---|---|---|---|---|
| `good`: `{true}`, `{false}` at both tags | (1,1) | true | true | exactly one: `some (true, false)` at both tags |
| `bad`: `{true}` twice at tag 0, `{true,false}` twice at tag 1 | (1,2) | false | false | none |
| `edge`: `{false}` everywhere | (1,1) | true | true | exactly one: `some (false, false)` at both tags |

- **Satisfier.** `NontrivialCase good ∧ Hyp good` holds. It shows the hypothesis is satisfiable by a family with different states at the two positions.
- **Excluded.** `¬ Hyp bad` holds. `bad` passes the link test and the roots test (sum 1) and fails only the flux test (sum 1, not 0). The conclusion is false at `bad`: at name 1 the weighted hit is 2 and the weighted top is 1, and no pick packs to it. So the excluded case is rightly excluded.
- **Boundary.** `Hyp edge ∧ Cover testBook edge` holds. Equal states at the two positions of a tag are allowed, and the pick is still unique.
- Of the 10,000 Bool families on `testBook` with cardinalities up to 3, exactly 16 are admitted, and the statement holds at every one.

No admitted family on `testBook` has an absent tag, so the given tests never exercise `none`. My instance does.

**Instance of my own** (`model_check.py`, `own_book`). Three tags over two names and one channel. Tag 0 owns the root: hits (1,0), roots 1, tops (1,1), flux −1, two positions with the anchor at position 1 and one directed link 1 → 0. Tags 1 and 2 are two alternatives with the same table: hits (0,1), roots 0, tops (0,0), flux +1. Tag 1 has two positions; tag 2 has one position and no links. Mark is (0,1). The state types differ by position: {0,1,2}, Bool, Bool, a one-element type, and {u,v}.

- Of the 6,480 families with cardinalities up to 2, 24 are admitted: 12 with tag 2 absent and 12 with tag 1 absent. The statement holds at all 6,480. The unique pick is `none` exactly at the absent tag, for example `[{0},{false}; {},{}; {u}]` gives `(some (0, false), none, some (u))`.
- With the state type of tag 2 made empty, 12 families are admitted, all with tag 2 absent, and the pick is still unique.
- A second book in which tag 1 has hit 2 at its only name: that tag is absent in every admitted family.
- Consumer on this instance, with a parity predicate and a random integer weight: 12 choices against 12 families, `pack` a bijection between them, weighted sums 2723 = 2723. With the trivial predicate: 24 against 24.
- The statement is an implication only. The all-empty family, with pick `(none, none, none)`, satisfies the conclusion and is not admitted. The claim does not assert a converse either.

**Sweep.** Over 372,249 small books and 6,919,502 pairs of a book and a cardinality vector, 37,335 pairs are admitted, and `Cover` with all k(d) ≤ 1 holds at every one.

### 2.4 Why the statement is true

Let y be admitted with anchor cardinalities k(d). Multiply `pieces` by k(d) and sum over d. The flux terms vanish by the flux test, so the weighted hit equals the weighted top, which is at most Σ_d k(d) roots(d) = 1 by `small` and the roots test. That is `Cover`. Each tag has a name x with hit at least 1 (`live`), and the weighted hit at x is at most 1, so k(d) ≤ 1. Along a directed path from the anchor the link test preserves the cardinality, so every position of tag d carries exactly k(d) states. The pick is `none` where k(d) = 0 and `some` of the single states where k(d) = 1. `pack` is injective because every tag has a position.

Every hypothesis of the claim is used, and nothing beyond them is needed.

## 3. C2

The block `namespace Fibre … end Fibre` in `c2/Frozen.lean` is byte-identical to the block `namespace Frozen … end Frozen` in `c1/Frozen.lean`, so conclusion 1 of C2 is exactly C1's statement and section 2 carries over.

### 3.1 Claim against Lean, new parts

| Claim in words | `c2/Frozen.lean`, `namespace Frozen` | Agrees |
|---|---|---|
| Tags, positions, anchor, links, states, input, hits, roots, tops, flux, marks, admission | `Fibre.Book`, `Fibre.States`, `Fibre.Records`, `Fibre.Accept` | yes, as in C1 |
| Each tag has finitely many numbered ordinary ports assigned to its positions | `num : Fin n → ℕ`, `pos d : Fin (num d) → Fin (B.size d)` | yes |
| Source keys are pairs (x,u) with u natural | `src d : Fin (num d) → Fin r × ℕ` | yes |
| Positive hit at that x in the same tag | `owned : ∀ d a, 1 ≤ B.hit d (src d a).1` | yes |
| Distinct source keys within the tag | `separate : ∀ d, Function.Injective (src d)` | yes |
| A demanded key at each port | `dst d : Fin (num d) → Fin r × ℕ`, unconstrained | yes |
| Each port has a separate physical dart at every occurrence of its position, indexed by the full multiset cardinality | `Dart L y` with `tag`, `port`, `copyNo : Fin (y tag (L.pos tag port)).card` | yes |
| Stubs are outside this matching | no stubs in the Lean | yes |
| 1. Weighted hit equals weighted top and is at most one; unique choice of absence or one state per position | first conjunct, `Fibre.Statement` | yes |
| 2. Source keys on the physical darts are injective, across all tags and copies | `Function.Injective (origin (L := L) (y := y))`, where `origin a = L.src a.tag a.port` | yes |
| 3. An arbitrary directed predicate tests two darts given the full record family | `T : (y : Records B S) → Dart L y → Dart L y → Prop` | yes |
| Two darts match if distinct, each demands the other's source key, and the predicate holds both ways | `Pair T y a b = a ≠ b ∧ demand a = origin b ∧ demand b = origin a ∧ T y a b ∧ T y b a` | yes |
| If each dart separately has some match, exactly one involution matches all physical darts | `Local T y → ∃! w, Linked T y w`, with `Local = ∀ a, ∃ b, Pair T y a b` and `Linked = Function.Involutive w ∧ ∀ a, Pair T y a (w a)` | yes |
| All three hold for every admitted input | each part is under `Accept B y →` | yes |
| The consumer allows any additional record predicate and gives an equivalence between the admitted, covered, locally matchable indexed choices passing it and the admitted physical families with an actual matching involution passing it | `Indexed L T ok = Expanded B S (fun y => ok y ∧ Local T y)`; `Physical L T ok = (y : NewAccepted B S ok) × { w // Linked T y.val w }`; `∃ e : Indexed L T ok ≃ Physical L T ok` | yes |
| The forward map has exactly the flattened records | `∀ c, (e c).1.val = pack B c.val` | yes |
| Finite weighted sums agree for every real weight on these records | `∀ [Fintype …] [Fintype …] (w : Records B S → ℝ), ∑ c, w (pack B c.val) = ∑ u, w u.1.val` | yes |
| The application paragraph | not formalized; the claim calls it separate | not in scope |

### 3.2 Attacks

- **Casts.** None changes meaning. `copyNo` lies in `Fin` of a multiset cardinality, and keys lie in `Fin r × ℕ`.
- **Truncated subtraction and division.** None in `Layout`, `Dart`, `Pair`, `Local`, `Linked`, `Statement` or `Consumer`. The one natural-number subtraction in the file is `1 - a.val` in the probe `layout`, with `a` in {0,1}, where it never truncates.
- **Quantifier order.** The layout `L` is fixed before the input `y`, as the claim's fixed data require. `T` is bound before `y` but takes `y` as an argument, which loses nothing: for a given y₀ and any relation P on its darts, the test `T y a b := ∃ h : y = y₀, P (h ▸ a) (h ▸ b)` equals P at y₀. Injectivity needs only `Accept`, not `Local`, as in the claim.
- **Implicit class assumptions.** None. The `variable`s `{n r t}`, `{B}`, `{S}` are rebound explicitly in `Statement` and `Consumer`, and both are closed terms of type `Prop`.
- **Uniformity of constants.** None are involved. The involution `w` is per input and per test, as in the claim.
- **Vacuous hypotheses.** `Accept` and `Local` hold together with four darts in the given satisfier and boundary. In the random sweep `Local` holds with at least one dart in 231 admitted cases. Admission is what delivers conclusions 2 and 3: without it the model finds colliding keys, and `Local` with zero or with four involutions (section 3.3).
- **Definitions that unfold to something else.** `origin` and `demand` unfold to `L.src a.tag a.port` and `L.dst a.tag a.port`. `Pair` has the five conjuncts above. `Physical` is a Σ-type carrying the involution as data; since the involution is unique, summing over it is the same as summing over the families that have one, which is what the claim's sums mean.
- **Consumer not fed.** `adapter : Statement → Consumer` is in the file. Its printed term uses `Fibre.adapter h.left`, and `(h.right …).right` twice, once for uniqueness and once for existence of `w`. It never uses `(h.right …).left`: the injectivity conjunct is asserted by `Statement` and not consumed by `Consumer`. That matches the words, where the consumer paragraph does not mention source keys and injectivity is listed as a conclusion in its own right.

### 3.3 Tests

All three probes use `testBook`, the admitted family `Fibre.good`, two ports per tag at position 0 with source key (tag, port number), and the constant-true test `tap`. There are four darts.

| Probe | Demanded key of port a at tag d | `Accept` | Keys injective | `Local` | Involutions |
|---|---|---|---|---|---|
| `good` | (other tag, a) | true | true | true | exactly one: swaps the tags, keeps the port |
| `bad` | (other tag, 2) | true | true | false | none |
| `edge` | (d, other port) | true | true | true | exactly one: swaps the two ports at each tag |

- **Satisfier.** `NontrivialCase good ∧ Hyp good` holds. The matching is two parallel edges, as the file's comment says.
- **Excluded.** `¬ Hyp bad` holds. Admission still holds there; what fails is `Local`, because no dart carries a key with second component 2. No involution exists, so the premise of conclusion 3 is needed. Conclusions 1 and 2 still hold at `bad`.
- **Boundary.** `Hyp edge` holds. Two ports of one tag at one position match each other, a loop at each tag, and the involution is still unique.

The given tests use only the constant-true predicate, never a key shared between tags, and never an absent tag. My instances cover those.

**Instances of my own** (`model_check.py`, `own_layout` and part E).

- On the three-tag book of section 2.3, tag 0 has three ports: one demanding key (1,0), and two that demand each other. Tags 1 and 2 each have one port with the same source key (1,0), demanding tag 0's first key. `separate` is per tag, so the shared key is a legal layout. At all 24 admitted families the keys are injective, `Local` holds, and exactly one involution exists, joining tag 0 to whichever alternative is present.
- With both alternatives present the family is not admitted, the key (1,0) occurs twice, `Local` holds, and no involution exists. So conclusions 2 and 3 depend on admission, as the claim says.
- A test that reads the record (true unless tag 0 has state 2 at position 0) makes `Local` hold at 16 of the 24 admitted families, with exactly one involution at each. A one-directional test makes `Local` hold at none.
- `testBook` with every multiset doubled is not admitted, has 8 darts, colliding keys, `Local`, and 4 involutions. The copy index over the full cardinality is therefore doing real work.
- All 4,096 directed tests on the four darts of the given `good` layout: `Local` holds for 256, and exactly one involution exists at each of those.
- Consumer on the three-tag instance, for the three tests and two predicates: 24 against 24, 12 against 12, 16 against 16, 8 against 8, and 0 against 0 twice; the correspondence respects `pack` and the weighted sums agree every time.

**Random sweep.** 6,000 admitted cases over random books, layouts and tests, 5,032 of them with at least one dart: no violation. Among 3,971 non-admitted controls, keys collide in 2,353 and `Local` holds without exactly one involution in 123, so the checker does see failures.

### 3.4 Why the statement is true

For an admitted input a dart exists only at a present tag, and its copy index lies in `Fin 1`. Two darts with the same key (x,u) sit at tags that both have a positive hit at x, by `owned`. Two different present tags would make the weighted hit at x at least 2, against `Cover`. So the tags agree, `separate` gives the same port, and the copy is forced. With injective keys a dart has at most one partner, because every partner carries the demanded key. Under `Local` the partner map is a function, it is an involution because `Pair` is symmetric, and any other matching map must agree with it.

## 4. Notes that do not change the verdicts

- Finite sets appear as `Fin n`, `Fin r`, `Fin t`, `Fin (size d)`, `Fin (num d)`. Every finite catalog is one of these after numbering, and every hypothesis and conclusion is invariant under renumbering.
- State types live in `Type`, the lowest universe. That covers every numerical state type.
- `Multiset` is Mathlib's finite multiset, which is what the natural-number cardinalities k(d) in the claims require.
- In C2 a copy index is a number below the cardinality, not a chosen occurrence of a state. This is harmless because admitted inputs have at most one state per position.

## 5. What this rests on

- Reading both Lean sources against the claims and against `TYPES.txt`. A script confirms that every declaration has its `#check` line and `#print` block with the right kind: 24 of 24 in C1 and 50 of 50 in C2. The definition bodies were compared by reading.
- The hand proofs in sections 2.4 and 3.4.
- A Python transcription of the definitions, used for the tests and sweeps above. It is not Lean: state types are finite and cardinalities are capped. All of its checks passed.
- Not done: compiling the files, the kernel check, and `#print axioms`. The source contains no `sorry`, `axiom`, `native_decide`, `notation`, `macro`, `instance` or `attribute`, and no control, zero-width or look-alike characters.

Files in this folder:

| File | Contents |
|---|---|
| `byte_audit.py`, `byte_audit.log` | digests, character inventory, import lines, identity of the shared block |
| `decl_crosscheck.py`, `decl_crosscheck.log` | declarations against `TYPES.txt`, and how each adapter uses `Statement` |
| `model_check.py`, `model_check.log` | the finite model: given tests, my instances, sweeps, consumers |

All three scripts were run with `SI_BLIND_WORKER=1` and exit 0.
