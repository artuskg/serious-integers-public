# Spec check C1 — does `Frozen.Statement` say what `CLAIM.md` says?

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

Packet: [path withheld] (`CLAIM.md`, `Frozen.lean`, `TYPES.txt`; the packet's `SHA256SUMS` verifies).

## Answer

**Yes. `Frozen.Statement` says what `CLAIM.md` says, no weaker and no narrower.**

- The Lean definition (`Frozen.lean:26-28`) is token-for-token the formal line of the claim:
  `GaussianFoundations.Seed.Claim → ∀ N : ℕ, OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin N)) ℚ`.
- Every definition it mentions unfolds to what the prose paraphrase describes (table below).
- None of the listed attacks finds a weakening.
- The given satisfier, excluded case and boundary cases behave as described, and so do my own instances.

I found no gap. The notes in "Remarks that are not gaps" are about wording and control quality only.

What this rests on: I did not run Lean (executing upstream code was not allowed). Lean-side facts are read from `Frozen.lean`, from `TYPES.txt`, and from the text of the pinned upstream sources. Numeric facts come from two helper scripts in `scripts/`.

## What the statement unfolds to

Hypothesis, `GaussianFoundations.Seed.Claim` (upstream `constantterm-gln/GaussianModel/Foundations/PlanarCrossing/Defs.lean:7-39`, identical to `TYPES.txt:374-421`):

```
¬ ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in atTop,
    ∃ S : Finset ((Fin 4 → Fin (2^k)) → ℤ),
      (S.card : ℝ) ≤ 2^(δ·k) ∧ (∀ F ∈ S, IsThin δ k F) ∧
      (crossing (2^k) cast to ℚ) ∈ nearSpan ℚ (2^(-(C·k))) S
```

Conclusion, `∀ N, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ` (upstream `openai-math/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/LiftDefs.lean:76-77`, `TF.lean:112-118`):

```
∀ N : ℕ, ∃ F : TF (EuclideanSpace ℝ (Fin N)) ℚ,
    F.Modular ∧ (fun p q => F.real (Ten.wire ℚ p q Bool) / Real.log 2) = dist
```

| Prose in `CLAIM.md` | Lean object | Checked against |
|---|---|---|
| "planar crossing demand family `crossing (2^k)`" | `crossing N x = if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0` | `Defs.lean:20`, `TYPES.txt:409-410` |
| "does not eventually admit … at all positive slacks δ > 0 and real rates C" | `¬ ∀ δ, 0 < δ → ∀ C, ∀ᶠ k, ∃ S, …` | `Defs.lean:34-39` |
| "thin" | `IsThin δ k F`: some θ ∈ [0,1] and six bond sizes with `IsSquare`, planar bonds ≤ 2^((θ+δ)k) and 2^((1-θ+δ)k), diagonal bonds ≤ 2^(δk) | `Defs.lean:22-32` |
| "rational near-span dictionaries" | finset `S` of at most 2^(δk) integer tensors; target in the ℚ-span of integer tensors within 2^(-Ck) (sup norm) of the real span of `S` | `Defs.lean:11-15` |
| "rational modular tensor functional" | `F : TF P ℚ` with `F.Modular` (trivial log-valuation, monotone under `Supplies`) | `TF.lean:87-96`, `LiftDefs.lean:55-62` |
| "induced metric" | `TF.dist F p q = F.real (wire ℚ p q Bool) / Real.log 2` | `TF.lean:117-118` |
| "agrees everywhere with the Euclidean distance" | `F.dist = dist`, an equality of functions `P → P → ℝ` | `LiftDefs.lean:76-77` |

## Attack list

| Attack | Finding |
|---|---|
| Casts | Only injective casts occur: ℕ→ℝ (`S.card`, bond sizes, `k`) and ℤ→ℚ, ℤ→ℝ (`ofInt`). `2 ^ (δ * k)`, `2 ^ (-(C * k))` and the `IsThin` bounds are real powers with real base (`TYPES.txt` prints the exponent as `δ * ↑k`; `Frozen.Fits._proof_1 : (1 + 1).AtLeastTwo` is the side condition of a numeral `2` outside ℕ). `Fin (2 ^ k)` is a natural power. Numerals `0 1 : Fin (2^1)` and `0..3 : Fin 4` do not wrap. |
| Truncated subtraction and division | `1 - θ + δ` is real. `1 / 2` in the concrete example is real, because it fills the `ε : ℝ` argument of `nearSpan`. `F.dist` divides by `Real.log 2`, which is not zero. `F.real` is `WithBot.unbotD 0`, which only replaces ⊥; `F t = ⊥` exactly for the zero tensor (`TF.ne_bot_iff`), and a wire tensor has entries equal to 1, so nothing is truncated inside `F.dist`. There is no natural-number subtraction or division anywhere in the statement. |
| Quantifier order | Hypothesis: `¬(∀δ>0 ∀C ∀ᶠk ∃S)`, so the threshold in `k` may depend on (δ, C), and the dictionary, each member's θ and its bond sizes may depend on `k`. Conclusion: `∀N ∃F`. Both match the claim. |
| Implicit class assumptions | `Statement` is a closed `Prop`; its only binder is `N`. `HasFlat` takes `[Dist P] [Field K]`. For `P = EuclideanSpace ℝ (Fin N)` this is Mathlib's L² distance (evidence below); `K = ℚ` uses the standard field. |
| Uniformity of constants | Nothing is demanded uniformly that the prose does not demand: `F` may depend on `N`, and δ, C are fixed before `k`. |
| Vacuous hypotheses | `Seed.Claim` is inhabited by the upstream theorem `Seed.claim` (`PlanarCrossing/Main.lean:17-20`). So the antecedent is true and `Statement` is equivalent to `Consumer` (`adapter` one way, `fun h _ => h` the other). The parametrised `Hyp` is not trivially true either: it fails for `bad` and for my own `swap`. |
| Definitions unfolding to something else | None found. Every `#print` in `TYPES.txt` agrees with the upstream source text for `Claim`, `CrossingBuilt`, `IsThin`, `IsSquare`, `crossing`, `ofInt`, `nearSpan`, `Near`, `HasFlat`, `TF.Modular`, `Ten.Supplies`, `TF.dist`, `TF.real`, `H.Base`, `allowed_iff`, `HasFlat.pull`, `exists_modular_bool`, `flat_global`, `flat_height`. |
| A Consumer the Statement does not feed | `Consumer` is syntactically the conclusion of `Statement`. `adapter := fun h => h Seed.claim` uses `h`. The upstream `Lift.flat_global` and `Lift.flat_height` take exactly `∀ n, HasFlat (EuclideanSpace ℝ (Fin n)) ℚ` as their `dim` argument (`Lift/Mesh.lean:234-239, 267-271`), with the same remaining hypotheses as the examples at `Frozen.lean:152-164`. |

Evidence that `dist` is the Euclidean distance (the one thing `TYPES.txt` cannot show, since it hides instance arguments):

- **No competing instance.** In the 365 upstream modules that `Frozen.lean` imports transitively, the only `Dist` or metric instances are on the upstream types `Pre`, `UL`, `Zoom`, `Tripod` and `Direction`. Four are structures and `UL` is a plain definition, so none can apply to `EuclideanSpace`. There is no global term-level notation (only tactic syntax and file-local notations), and the only declarations named `dist` are `TF.dist` and a lemma `Aligns.dist`, both inside sub-namespaces, so neither can capture the bare `dist` in `HasFlat`.
- **The root `dist` is the one used.** `TYPES.txt:337-345` prints the proof term of `Frozen.boundary` with upstream names fully qualified. Its goal reads `_ = dist x y` and is closed with Mathlib's `dist_self y`.
- **Upstream agrees.** `Lift.flat_global h E K` accepts `h : Consumer` where upstream expects its own `dim` hypothesis.

## Tests

Numeric results are from `scripts/controls_check.py` (42 checks, 0 failed, identical output under `python3 -B` and `python3 -B -O`; log in `logs/controls_check.B.log`). The import facts are from `scripts/import_closure.py` (`logs/import_closure.B.tsv`). It re-implements `crossing`, `IsSquare` and the `IsThin` bounds exactly, in integers and fractions.

**Given satisfier, `good = crossing (2^k)`.**
- `NontrivialCase good` holds: values 1, 1, 0 at the three test points, and 1 at `![0,1,0,1]` where `bad` gives 0.
- `Hyp good` is `Seed.Claim` by `rfl` (`Frozen.lean:54`) and is supplied by the upstream theorem. I did not re-prove that theorem. Its 78-file import closure contains no `sorry`, `axiom`, `native_decide`, `opaque`, `unsafe`, kernel-skipping option or declaration-adding meta code.
- Finite consistency check of my own: at `k = 1` and any slack 0 ≤ δ < 1/2, every thin shape fits inside bond sizes (2,1,2,1,1,1) or (1,2,1,2,1,1). Exhaustive search over all 65,536 Boolean tensor choices in each of the two shapes shows `crossing 2` is not representable in either, while `bad 1` is representable in the first.

**Given excluded case, `bad` (pairs 0–1 and 2–3).**
- `NontrivialCase bad` holds (1, 1, 0).
- The packet's witness `IsSquare (2^k) 1 (2^k) 1 1 1 (bad k)` reproduces `bad` on every input for `k = 0..3`.
- Its thin bounds hold with θ = 1 for δ ∈ {1/100, 1/4, 1/2, 1, 5} and `k = 0..8`.
- So `Fits bad δ C k` holds for every δ > 0, C and k, which gives `¬ Hyp bad` as `Frozen.excluded` states.

**Given boundary cases.**
- `diagonalBoundary` (slack δ = 1): the witness `IsSquare 1 1 1 1 (2^k) (2^k) (good k)` reproduces `crossing` for `k = 0..3` and is thin at δ = 1, θ = 0 for `k = 0..8`. This particular witness is tight: it fails the diagonal bound at δ = 99/100 (checked for `k = 1..8`).
- The concrete instance has tolerance `2^(-(1·1)) = 1/2` and size bound `2^(1·1) = 2`, as the claim says.
- `boundary` (`N = 0`): read on paper. `EuclideanSpace ℝ (Fin 0)` has one point; pulling the upstream Boolean functional back along a constant map gives `F.dist x y = G.dist true true = 0 = dist x y`. So `∀ N` includes the degenerate case and is true there.

**Own instances.**
1. *The other planar pairing*, `swap k x = if x 0 = x 3 ∧ x 1 = x 2 then 1 else 0`. It passes `NontrivialCase` (1, 1, 0). The witness `IsSquare 1 (2^k) 1 (2^k) 1 1` reproduces it for `k = 0..3` and is thin with θ = 0. So `¬ Hyp swap`: `IsThin` covers both planar orientations, and `Hyp` rejects both planar pairings while the packet only shows one.
2. *Intermediate slack.* An explicit single thin tensor equals `crossing (2^k)` exactly at (k = 2, δ = 1/2) with bond sizes (4,2,1,2,2,2), and at (k = 3, δ = 1/3) with (4,4,4,4,2,2), both with θ = 1/2. Both identities were enumerated on all inputs. Hence `Fits good (1/2) C 2` and `Fits good (1/3) C 3` for every C. This confirms that the hypothesis must be read as "not for all slacks", as the Lean has it: "for every slack, not" already fails at δ = 1/3, 1/2 and 1.
3. *Where the hypothesis has content* (paper derivation; only the bound arithmetic was run). The same routing gives an exact single thin tensor whenever δ ≥ 1/4 and the sizes are integers, for example k = 8, δ = 1/4 with sizes (64,64,64,64,4,4). Below δ = 1/4 a single thin tensor cannot be exact, because `crossing` has rank N² across both cuts {0,1}|{2,3} and {0,3}|{1,2} (confirmed for N = 2, 4), while a thin tensor has rank at most 2^((2-2θ+4δ)k) and 2^((2θ+4δ)k) across them. So the upstream theorem is doing real work only for small δ.

## Consumer, adapter and import bullets of the claim

| Bullet | Result |
|---|---|
| `Consumer` is `∀ N, HasFlat (EuclideanSpace ℝ (Fin N)) ℚ` | Matches `Frozen.lean:30-31`. |
| `adapter` feeds `Seed.claim` | Matches `Frozen.lean:33`. |
| `atBase` specialises at `N = 4`; `H.Base` is `EuclideanSpace ℝ (Fin 4)` | Matches `Frozen.lean:148`; upstream `H/Placement.lean:324` is `abbrev Base := EuclideanSpace ℝ (Fin 4)`. |
| Compatibility with `flat_global` and `flat_height`, remaining hypotheses unchanged | Matches; signatures compared with `Lift/Mesh.lean`. |
| Imports only `Mathlib`, the gln main module and 20 OAI modules at lines 3–22 | Matches: 22 import lines, 20 of them OAI. |
| None of `Dim.Close`, `DimFinal`, `Dim.GeomImpl`, `Dim.BridgeFinal`, `final_hasFlat`, `dim_induction` | Holds transitively too. All four files exist upstream under `BSD/Flat/Dim/`, none is among the 365 modules of the import closure, and neither declaration name occurs in the closure. No theorem in the closure concludes `HasFlat` for a Euclidean space; the closure's `Dim.Step` only assumes the equivalent `Allowed (@euclid k)` as a field. |
| "no project-12 modules" | Not checked. I could not map "project-12" to module names from the permitted inputs. All 287 OAI modules in the closure are under `OAI.NumberTheory.BirchSwinnertonDyer`. |

## Remarks that are not gaps

- **Scope of "not" in the prose.** "does not eventually admit … at all positive slacks δ > 0 and real rates C" can be parsed more than one way in English. The formal line fixes it as `¬(∀δ>0 ∀C ∀ᶠk ∃S …)`. The reading "fails at every slack" would make the antecedent false (the packet's own δ = 1 control), hence the sentence vacuous, so it cannot be the intended one. The other alternative, one threshold in `k` shared by all δ and C, gives an antecedent that the Lean one implies, so it is also true in the pinned environment. With either tenable reading the statement has the strength of `Consumer`.
- **The antecedent restricts nothing.** Because `Seed.Claim` is already a theorem, the statement has the strength of `Consumer`. The claim discloses this by describing the adapter.
- **The concrete instance (k = 1, C = 1, tolerance 1/2) does not isolate the δ = 1 boundary.** At tolerance ≥ 1/2 every 0/1-valued demand, including `bad`, fits at any slack δ ≥ 0 with the one-element dictionary containing the all-ones tensor, since each entry is within 1/2 of 1/2. The general theorem `diagonalBoundary` (all C, all k) is the real control.
- **Non-positive rates are trivial.** For C ≤ 0 the tolerance is at least 1 and the empty dictionary works (upstream `Near.of_small`). This is harmless under the `∀ C` inside the negation.
- **Attribution.** `Frozen.excluded` proves only `¬ Hyp bad`; `NontrivialCase bad` is the separate anonymous example at `Frozen.lean:61`. "Nonconstant" is tested at `k = 1` only.

## Not verified

- I did not compile `Frozen.lean`; that the `rfl` and `Iff.rfl` examples elaborate is taken from the packet.
- The repository commit hashes in the claim, and the Mathlib revision of `openai-math`. Both `lean-toolchain` files say `v4.34.1`, and gln's `lakefile.toml` pins Mathlib `d13f23b723b8…`.
- The truth of the upstream theorem `Seed.claim` beyond the text scan and the finite checks above.

## Inputs read and how the helpers were run

- Packet: all four files.
- Upstream Lean text, read only: gln `PlanarCrossing/{Defs,Main}.lean` and the lemma statements of `ApproximateSpans.lean`; OAI `BSD/Flat/{LiftDefs,TF,TensorDefs,LiftAPI,Modular,CrossingDefs}.lean`, `BSD/Flat/Dim/Accessor.lean`, parts of `BSD/Flat/Lift/Mesh.lean`, `BSD/Flat/Geometry.lean`, `BSD/Flat/Dim/Approx.lean`, `BSD/H/Placement.lean`, and declaration lines of `BSD/CAT/{UL,ULCAT}.lean` and `Ray.lean`; plus line-pattern scans over the 365 closure files (import headers, instance and notation declarations, `sorry`/`axiom` and similar words, uses of `HasFlat`, `Allowed`, `euclid`, `dist`).
- Outside the strict letter of "Lean files referenced by `Frozen.lean`", flagged for transparency:
  - both `lean-toolchain` files and the first 60 lines of gln's `lakefile.toml`;
  - directory listings of `external/`, of the two repository roots and of two upstream folders (no other repository there was opened);
  - one early instance-declaration scan that ran over all of gln's `GaussianModel/` before the import closure was computed. It printed about 40 instance lines from modules outside the closure; none is used here.
- No project history, search or memory was consulted, and no upstream code was executed.
- Helpers ran in an isolated environment under `python3 -B -I <script>` and `python3 -B -O -I <script>` (and a second `-O` rerun). All three outputs are byte-identical for each helper. `-I` was added because the helpers read untrusted text. Python 3.15.3.

Files in this directory: `REPORT.md`, `scripts/import_closure.py`, `scripts/controls_check.py`, `logs/` (all three runs of each helper, plus `closure_paths.txt`), and `SHA256SUMS`.
