# C1 specification check — `gln-crossing-to-rational-plane`

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

## Answer

`Frozen.Statement` says what CLAIM.md says, no weaker and no narrower. It is, token for token, the implication CLAIM.md names:

```lean
def Statement : Prop :=
  GaussianFoundations.Seed.Claim →
    OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ
```

Each side unfolds, through upstream definitions that I compared with TYPES.txt and with the upstream source text, to what the English sentence of CLAIM.md describes. None of the listed attacks found a mismatch. The verdict is `spec_aligned`.

Two limits of this review cannot be carried by the card, so they come first:

1. Three modules of the import closure lie outside the directories I was allowed to read: `OAI.NumberTheory.BirchSwinnertonDyer.Bus`, `.CATBasic` and `.Ray`. Section 6 says what this leaves open and what bounds it.
2. Nothing was compiled or run in Lean. TYPES.txt is taken as the elaborator's output for exactly these bytes. Mathlib could not be read, so its names are taken at their standard meaning.

## 1. Preconditions

| Check | Result |
|---|---|
| Packet integrity | `shasum -a 256 -c SHA256SUMS` in the packet: `CLAIM.md`, `Frozen.lean`, `TYPES.txt` all OK (`078027f4…dabbb7`, `f181f37e…bdd687`, `064a9e3f…6a88ff`) |
| Read | the packet, and upstream files inside the two permitted directories, as text only |
| Not read | `Proof.lean`, project history, prior verdicts, search results, anything outside the two permitted directories |
| Executed | my two Python scripts only; no upstream code and no Lean |

## 2. The Statement against the claim

CLAIM.md's formal sentence is: "`GaussianFoundations.Seed.Claim` implies `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ`". `Frozen.Statement` is that implication with the same two identifiers and the same arguments, and TYPES.txt prints the same term. Statement and Consumer are elaborated directly after the four imports and `namespace Frozen`, before any `open`, so no opened namespace can change how their names resolve.

Unfolded, from the `#print` output in TYPES.txt, which agrees with the upstream source text:

```
Seed.Claim         := ¬ Seed.CrossingBuilt
Seed.CrossingBuilt := ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in atTop,
                        ∃ 𝓕 : Finset ((Fin 4 → Fin (2^k)) → ℤ),
                            (𝓕.card : ℝ) ≤ 2^(δ·k)
                          ∧ (∀ F ∈ 𝓕, IsThin δ k F)
                          ∧ ofInt ℚ (crossing (2^k)) ∈ nearSpan ℚ (2^(−(C·k))) 𝓕
crossing N x       := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0
IsThin δ k F       := ∃ θ : ℝ, ∃ ab bc cd da ac bd : ℕ, 0 ≤ θ ∧ θ ≤ 1 ∧ IsSquare ab bc cd da ac bd F
                        ∧ ab, cd ≤ 2^((θ+δ)·k) ∧ bc, da ≤ 2^((1−θ+δ)·k) ∧ ac, bd ≤ 2^(δ·k)
IsSquare … F       := ∃ Boolean tables A B C D, ∀ x,
                        F x = Σ_{i<ab} Σ_{j<bc} Σ_{k<cd} Σ_{l<da} Σ_{p<ac} Σ_{q<bd}
                              [A (x 0) l i p ∧ B (x 1) i j q ∧ C (x 2) j k p ∧ D (x 3) k l q]
nearSpan K ε 𝓕     := span_K (ofInt K '' {Z : ι → ℤ | ∃ u ∈ span_ℝ (ofInt ℝ '' 𝓕), ∀ i, |Z i − u i| ≤ ε})

HasFlat P K        := ∃ F : TF P K, F.Modular ∧ F.dist = dist          -- with [Dist P] [Field K]
F.Modular          := F.Triv ∧ ∀ x t, x.Supplies t → F t ≤ F x
F.dist p q         := F.real (Ten.wire K p q Bool) / Real.log 2
```

Here `∀ᶠ k in atTop` means "for all sufficiently large k". `IsSquare` says that F is the contraction of a four-vertex Boolean tensor network with one vertex per coordinate of x: four bonds around the cycle (`ab`, `bc`, `cd`, `da`) and two diagonal bonds (`ac`, `bd`).

| CLAIM.md's words | Lean |
|---|---|
| "the planar crossing demand family `crossing (2^k)`" | `crossing (2^k)`, the 0/1 indicator of `x 0 = x 2 ∧ x 1 = x 3` on `Fin 4 → Fin (2^k)` |
| "thin … dictionaries" at slack δ | a finite set 𝓕 with at most `2^(δk)` elements, each `IsThin δ k` |
| "rational near-span" | `ofInt ℚ (crossing (2^k)) ∈ nearSpan ℚ ε 𝓕` |
| "at all positive slacks `δ > 0` and real rates `C`" | `∀ δ : ℝ, 0 < δ → ∀ C : ℝ`, with tolerance `ε = 2^(−(C·k))` |
| "eventually" | `∀ᶠ k in atTop` |
| "does not" | the outer `¬` |
| "a rational … tensor functional on `EuclideanSpace ℝ (Fin 2)`" | `F : TF (EuclideanSpace ℝ (Fin 2)) ℚ` |
| "modular" | `F.Modular` |
| "whose induced metric agrees everywhere with the Euclidean distance" | `F.dist = dist`, an equality of functions `P → P → ℝ` |

The script confirms that `Frozen.Hyp`, with `Fits` inlined and `D k := crossing (2^k)`, is token for token the upstream body of `¬ CrossingBuilt`. `Frozen.lean` itself carries `example : Hyp good = Seed.Claim := rfl` and `example : Statement = (Hyp good → Consumer) := rfl`.

## 3. Attacks

**Casts.** Every cast goes from a smaller type into ℝ or ℚ and is injective: `↑𝓕.card`, `↑k`, `↑ab … ↑bd` into ℝ, and `ofInt ℚ`, `ofInt ℝ` pointwise from ℤ. The powers `2^(δ·↑k)`, `2^((θ+δ)·↑k)` and `2^(−(C·↑k))` are real powers of the real number 2: the proof terms printed in TYPES.txt apply `Real.one_le_rpow`, `Real.rpow_pos_of_pos` and `Real.rpow_natCast` to these very expressions. `2^k` in `Fin (2^k)` is a power of naturals, used only as a size.

**Truncated subtraction and division.** There is none. `1 − θ + δ` has `θ δ : ℝ`. `−(C·k)` is a real negation. The only division in TYPES.txt is `… / Real.log 2`, a real division by a non-zero constant. TYPES.txt contains no `Nat.sub`, `tsub`, `Nat.div`, `%`, floor, ceiling or `toNat`. No arithmetic is done in `Fin (2^k)`, only equality tests. `F.real t := (F t).unbotD 0` substitutes 0 only when `F t = ⊥`. The field `ne_bot_iff : F t ≠ ⊥ ↔ t.NZ`, with `NZ t := t.val ≠ 0`, ties that to a zero tensor, and the wire tensor `Ten.wire ℚ p q Bool` has non-zero entries, so the default never enters `F.dist`.

**Quantifier order.** The hypothesis is `¬ (∀ δ > 0, ∀ C, ∀ᶠ k, ∃ 𝓕, …)`, that is: for some δ > 0 and some C, for infinitely many k, no dictionary fits. This is the reading of "does not eventually admit … at all positive slacks and real rates" that negates the whole block. The other scope, "at every δ and C it fails to hold eventually", is false: `Frozen.boundary : ∀ C k, Fits good 1 C k` is in TYPES.txt, and I re-evaluated its witness for small k (section 4). So only the Lean reading yields a hypothesis that can hold, and it is upstream's `Claim` verbatim.

**Implicit class assumptions.** `HasFlat (P K : Type) [Dist P] [Field K]` takes its two classes as instance arguments. They are resolved, not assumed, so they cannot hide a hypothesis; the question is which instances are found.

- `Field ℚ` is Mathlib's.
- `Dist (EuclideanSpace ℝ (Fin 2))` is the L² distance. Three things support this. First, it is Mathlib's standard instance (`EuclideanSpace` is the L² type, distinct from `Fin 2 → ℝ` with its sup distance). Second, upstream states `Plane.symm_dist : euclid (emb.symm x) (emb.symm y) = dist x y` with `euclid x y = √(Σ (x i − y i)²)`, and proves `GeomImpl.all_flats : … HasFlat (EuclideanSpace ℝ (Fin n)) ℚ` by ending with `apply (allowed_iff _).mp; simpa using pull g Plane.emb.symm`; that step only typechecks if the `dist` in the statement of `all_flats` is the one `symm_dist` equates with the explicit formula. This is an inference from the source text, not a compilation. Third, a census of the 139 upstream files I could read found no instance of a Mathlib class that can apply to ℝ, ℚ, ℕ, ℤ, `Fin _`, a function type or `EuclideanSpace` (section 5). One instance of an upstream class does apply to `EuclideanSpace`; section 6 explains why it cannot supply a different distance.
- No other class enters. The sums in `IsSquare` range over `Fin n` and the `if` conditions are equalities in `Fin n`, both with Mathlib's canonical instances.

**Uniformity of constants.** One δ governs three things at once: the dictionary size `2^(δk)`, the slack in the four cycle-bond bounds, and the two diagonal bonds `2^(δk)`. C governs only the tolerance. θ is chosen per dictionary element, since it is bound inside `IsThin`. The threshold hidden in `∀ᶠ k` may depend on δ and C, and the dictionary may depend on k. Nothing is uniform across δ or C, and CLAIM.md's wording claims nothing more uniform. On the conclusion side one functional F serves all pairs of points.

**Vacuous hypotheses.** The hypothesis is consistent: upstream proves it (`theorem claim : Claim`, `PlanarCrossing/Main.lean` line 17), and the 78 files behind it contain no `sorry`, `axiom`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque` in their source text. I did not re-prove it. The predicate inside it is neither identically true nor identically false: it holds at δ = 1 (boundary), fails at (δ, C, k) = (1/4, 4, 1) (own instance B), and other demand families satisfy it at every δ > 0 (excluded, own instance A). Two parts of the quantification are idle and harmless: for C ≤ 0 the tolerance is at least 1 and the empty dictionary fits, and δ ≥ 1 is covered by the boundary witness. Because the hypothesis is an upstream theorem, `Statement` is equivalent to `Consumer` in this environment; the antecedent restricts nothing, so it cannot make the Statement weaker than the claim.

**Definitions that unfold to something else.** Each of the 20 names checked has exactly one declaration site in the closure: the names the Statement unfolds to, and those behind `Dim.Allowed` and `all_flats`. 36 fragments occur verbatim in the upstream source: everything in the unfolding above, the definitions beneath `Supplies`, and the upstream lines about `euclid` cited in this report. SHA-256 hashes of the 13 source files are in the log. TYPES.txt agrees with them. `HasFlat` unfolds to exactly the existence statement the gloss gives. "Tensor functional" and "modular" are upstream's `TF` and `TF.Modular`; CLAIM.md gives no independent definition to compare them with, so alignment here means that the words name these declarations and nothing else is substituted.

**A Consumer the Statement does not really feed.** `Frozen.Consumer` is the Statement's own consequent, which is what CLAIM.md declares it to be. `adapter := fun h => h GaussianFoundations.Seed.claim` is modus ponens with an upstream theorem: the term uses `h`, contains no `sorry`, and the source files behind `Seed.claim` declare no axiom. The last example of `Frozen.lean` identifies the Consumer with upstream's `Dim.Allowed dist` through `Dim.allowed_iff`.

## 4. Tests

All arithmetic is exact (integers and `Fraction`); `n ≤ 2^(p/q)` is decided as `n^q ≤ 2^p`. The Lean definitions are re-implemented literally from TYPES.txt. 70 checks ran, none failed.

| Case | What was computed | Result |
|---|---|---|
| Satisfier (`good`) | `NontrivialCase good`: values 1, 1, 0 at the three stated points; `good 1 ![0,1,0,1] = 1`, `bad 1 ![0,1,0,1] = 0` | holds. `Hyp good` is asymptotic and was not re-proved |
| Excluded (`bad`) | `NontrivialCase bad`; the `adjacentSquare` witness (bonds `2^k, 1, 2^k, 1, 1, 1`) evaluated by the literal six-fold sum at all 1, 16, 256, 4096 points for k = 0..3; thin bounds at θ = 1 and size bound for δ ∈ {1/1000, 1/7, 1/3, 1/2, 1, 5/2}, k = 0..12 | reproduces `bad k` exactly and every bound holds on the tested range, as `Frozen.excluded` asserts for all k. The same network is not `good k` for k ≥ 1 |
| Boundary (δ = 1) | the `diagonalSquare` witness (bonds `1, 1, 1, 1, 2^k, 2^k`) at all points for k = 0..3; bounds at θ = 0 for k = 0..12; the concrete instance k = 1, C = 1 | reproduces `good k` exactly on the tested range. The diagonal bound is an equality `2^k = 2^(1·k)` and fails for δ = 1 − 1/m (m = 2, 10, 1000), k = 1..12, so δ = 1 is the edge for this witness. Size bound 2 and tolerance 1/2 are as CLAIM.md says |
| Own A: third pairing `x 0 = x 3 ∧ x 1 = x 2` | `NontrivialCase`; network `A = [x 0 = l]`, `B = [x 1 = j]`, `C = [x 2 = j]`, `D = [x 3 = l]` with bonds `1, 2^k, 1, 2^k, 1, 1` at θ = 0, all points for k = 0..3, bounds for k = 0..12 | reproduces the demand exactly. The identity and the bounds `1 ≤ 2^(δk)`, `2^k ≤ 2^((1+δ)k)` hold for every k, so this demand fails `Hyp` like `bad`. Of the three pairings of the four legs only the crossing one is left for the hypothesis |
| Own B: `¬ Fits good (1/4) 4 1`, exhaustive | size bound forces at most one dictionary element; tolerance 1/16; all 729 bond-size tuples in {0,1,2}⁶ tested, larger sizes excluded, 7 admissible tuples with every size ≥ 1 (a zero size gives F = 0); all 147,712 networks enumerated, 2,964 distinct functions | `crossing 2` is not among them and none is a non-zero rational multiple of it. Their entries a, b are at most 4, so (a+b)·(1/16) < 1 forces every integer vector within 1/16 of a real multiple of F to be a rational multiple of F. The near-span is then inside ℚ·F and misses `crossing 2` |
| Own C: role of the size bound | point indicators as networks with all bonds 1, for k = 0, 1, 2; their sum over the support of `crossing` | `crossing (2^k)` is an exact sum of `4^k` thin functions. Only `𝓕.card ≤ 2^(δk)` forbids this dictionary (it fails for every tested δ < 2) |

Own B is a finite probe that the inner predicate has content below the boundary. It is not evidence for `Seed.Claim`, which needs infinitely many k at one fixed (δ, C). A rank bound shows, for 22 further pairs (δ, k) with δk < 1, that no one-element thin dictionary has `crossing (2^k)` in its exact span; it says nothing there about the near-span.

## 5. Import closure and upstream text

The scan reads import lines and source text only. It ran 146 checks, none failed, and it reports 2 coverage limits (section 6).

- `Frozen.lean` imports exactly `Mathlib`, `GaussianModel.Foundations.PlanarCrossing.Main`, `…BSD.Flat.Lift.Complete` and `…BSD.Flat.Dim.GeomImpl`, as CLAIM.md says.
- The closure of the three non-Mathlib imports is 78 files under `GaussianModel.Foundations.PlanarCrossing` and 61 files under `…BSD` (49 `Flat`, 11 `CAT`, 1 `H`), plus the three unread modules. The only other import root is `Mathlib`. The two projects do not import each other.
- `BSD.Flat.Dim.Close`, `BSD.Flat.Dim.DimFinal`, `BSD.Flat.Dim.BridgeFinal` and `BSD.Flat.Euclidean` exist upstream and are not in the closure. `final_hasFlat` is not mentioned in any closure file. This matters: `Dim/DimFinal.lean` contains `theorem final_hasFlat (n : ℕ) : HasFlat (EuclideanSpace ℝ (Fin n)) ℚ`, an unconditional proof of the consequent for every n. Inside the closure the only statements about `HasFlat` are its definition, `HasFlat.pull` and the conditional `GeomImpl.all_flats`.
- No closure module belongs to a `BSD.P1` … `BSD.P8` directory. The label "project-12" in CLAIM.md does not correspond to anything I could identify in the permitted files.
- The 139 read files contain 55 `instance` commands and 3 `attribute [instance]` commands; every occurrence of the keyword is accounted for. 48 have an argument headed by an upstream-declared type (`Box`, `Ten`, `Ker`, `Gate`, `Zoom`, `UL`, …) and so cannot apply to a Mathlib carrier. 2 are instances of classes declared in the read files (`Ctx`, `MixClosed`), neither of which has an `extends` clause. 2 are `scoped`. The remaining 3 are discussed in section 6. The three `attribute [instance]` commands promote a `Finite`/`Fintype` field of an upstream structure. The only metric structures constructed are on `Zoom`, `Pre` and `UL`. There is no `default_instance`, `unif_hint`, `deriving instance` or global reducibility attribute, and the only notation-like commands are 8 tactic macros.

The instance census is a text heuristic over instance heads, not an elaborator.

## 6. What was not checked

1. **Three unread closure modules.** `…BirchSwinnertonDyer.Bus` (imported by `BSD.CAT.Saturation`), `.CATBasic` (imported by `BSD.CAT.Crossing`, `.Midpoint`, `.ULCAT`) and `.Ray` (imported by `BSD.CAT.Rigidity.Sector`) lie outside the permitted directories. Their instances, notations, axioms and own imports are unknown. In particular I cannot exclude that one of them re-proves the consequent under another name or alters instance resolution. What bounds this:
   - `Seed.Claim`, `Seed.claim`, `HasFlat`, `TF`, `TF.Modular` and `Ten.Supplies` are declared upstream in fully read environments: the closures of `PlanarCrossing.Main`, `Flat.LiftDefs` and `Flat.Lift.Complete` reach no unread module. Their bodies therefore cannot depend on anything unread. Only the two instance arguments of `HasFlat` are resolved in `Frozen.lean`'s own environment.
   - All three modules are in the closure of `GeomImpl`, so they were present when upstream elaborated and proved `all_flats`, whose conclusion is the Consumer's proposition with n in place of 2. What `Frozen.lean` imports beyond that closure is 78 files that were read, and the rest of Mathlib.
   - All three are in the closure of `Dim.DimFinal` and of `Dim.Close`, so by acyclicity of imports none of them can import either module.
2. **The classes `CAT0` and `Busemann`.** They are declared in the unread modules, so I could not read whether they bundle a metric as a parent structure. Three of their instances are on a bare type variable or a subtype of one: `CAT0 E` for inner product spaces (`CAT/Hilbert.lean` line 26, low priority), and `Busemann ↥s`, `CAT0 ↥s` (`CAT/Convex.lean` lines 149, 167). The first unifies with `EuclideanSpace ℝ (Fin 2)`. Text evidence that this is harmless: all six instances of these classes in the read files supply only the fields `exists_strong`, `exists_mix`, `dist_mix_mix_le`, under an ambient `[MetricSpace X]` or normed structure, and the metrics of the carriers `Zoom` and `UL` are constructed by separate `MetricSpace` instances. So none of them constructs a distance; at most they could expose the ambient one again.
3. **Mathlib.** Not readable. `EuclideanSpace`, `Real.rpow`, `Filter.atTop`, `Submodule.span`, `WithBot`, `Finset` and the instances on ℝ and ℚ are taken at their standard meaning.
4. **Pins.** Lean 4.34.1, Mathlib `d13f23b7` and the two commit hashes in CLAIM.md cannot be verified from the permitted files.
5. **Compilation.** Not done. That `Frozen.lean` elaborates, and the instance terms it resolves, are taken from TYPES.txt. TYPES.txt prints no axiom listing.
6. **`Seed.Claim` itself** was not re-proved.
7. **`Proof.lean`** was not seen, so whether the proof imports modules beyond this closure is out of view.

## 7. Observations that are not gaps in C1

- CLAIM.md attributes `NontrivialCase bad` to `Frozen.excluded` and the concrete instance k = 1, C = 1 to `Frozen.boundary`. Both facts are in `Frozen.lean`, but as anonymous `example`s (lines 43 and 107–110); the named theorems prove `¬ Hyp bad` and `∀ C k, Fits good 1 C k`.
- The English gloss does not spell out the dictionary-size bound `𝓕.card ≤ 2^(δk)`. Own instance C shows the bound is essential: without it the inner predicate holds for every δ, C and k, the hypothesis would be false and the sentence vacuous. So if the gloss were read without the bound, the Lean statement would be the stronger of the two, never the weaker. The formal sentence of CLAIM.md is exact either way.
- `NontrivialCase` tests non-constancy at k = 1 only.
- Since the hypothesis is an upstream theorem, proving the Statement is as hard as proving the Consumer. The import restriction in CLAIM.md is what keeps `final_hasFlat` out of reach of these bytes.

## 8. Runs and files

Both scripts were run under `nice -n 19 python3 -B …/tools/memcap.py --limit-mb 8000 --`, once with `-B` and once with `-B -O` (plus `-I`). All four runs exit 0; each pair of logs differs in one line, the interpreter-flags line; stderr is empty; the scripts contain no bare `assert`. Peak memory stayed under 56 MB.

While I developed the scan it exited 1 four times. Each failure was a defect or an over-strict expectation of the scan, or the coverage limit of section 6, and none concerned the Statement; `RUNS.txt` lists them with the corrections.

One write went outside the output directory: a stdout copy of two trial runs at `/tmp/t5c15_probe_out.txt`, made by a shell redirect. It holds scan output only and was left in place because `rm` is not permitted. The harness also stored two oversized command outputs under its own session directory. The packet and the upstream directories were not modified.

| File | Content |
|---|---|
| `01_closure_scan.py`, `01_closure_scan.B.log`, `01_closure_scan.BO.log` | text-only scan: packet, import closure, declaration sites, markers, instances |
| `02_controls_exact.py`, `02_controls_exact.B.log`, `02_controls_exact.BO.log` | exact tests of the controls and the three own instances |
| `RUNS.txt` | exact commands, exit codes, failure checks, development history |
| `memcap_receipts.jsonl` | 16 receipts; numbers 13–16 are the definitive batch |
| `stderr_final_runs.txt` | stderr of the definitive batch (empty) |
| `SHA256SUMS` | detached checksums of all files above and of this report |
