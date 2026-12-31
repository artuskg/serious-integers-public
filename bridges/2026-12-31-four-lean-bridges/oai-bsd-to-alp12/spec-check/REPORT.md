# REPORT — specification check, `oai-bsd-to-alp12` specification check

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

Audit isolation: only `CLAIM.md`, `Frozen.lean`, `TYPES.txt`, `SHA256SUMS` were read; no Lean or Lake was run; every shell command ran with offline environment isolation; nothing was written outside this directory.
The three packet hashes verify, and the hash quoted in `CLAIM.md` is the hash of the staged `Frozen.lean`.

## 1. Result

`Frozen.Statement` says what C1 says, no weaker and no narrower. No attack below found a mismatch.

The claim is worded in Lean identifiers, so the comparison is exact at the level of constants. The work was therefore to check that those constants resolve as the claim says and unfold to statements with content.

## 2. Claim against Lean, sentence by sentence

| `CLAIM.md` C1 | `Frozen.lean` / `TYPES.txt` | Finding |
|---|---|---|
| "If the Euclidean plane `EuclideanSpace R (Fin 2)` admits a rational tensor flat `HasFlat (EuclideanSpace R (Fin 2)) Q`" | hypothesis of `Statement`: `HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ`, with `HasFlat P K := ∃ F : TF P K, F.Modular ∧ F.dist = dist` | character-identical after `R`→`ℝ`, `Q`→`ℚ`; `HasFlat` is the OAI constant |
| "then `ArithmeticProofFramework.DyadicCycleLowerBound` holds" | conclusion of `Statement` | same constant |
| "applying this implication to `…Flat.Dim.final_hasFlat 2`" | `h (Dim.final_hasFlat 2)`; `Dim.final_hasFlat 2 : HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ` | the theorem's type is literally the hypothesis |
| "supplies the unchanged downstream consumer `Nonempty …LiouvilleFlatCertificate` via `…nonempty_liouvilleFlatCertificate`" | `Consumer := Nonempty ArithmeticProofFramework.LiouvilleFlatCertificate`; `adapter := fun h => …nonempty_liouvilleFlatCertificate (h (Dim.final_hasFlat 2))` | same constants, same route |

`Statement` and `Consumer` are closed `Prop`s: no parameters, no instance arguments, no `variable`.
`Frozen.lean` has no `notation`, `macro`, `instance`, `attribute`, `set_option`, `axiom` or `sorry`, and no local declaration shadows a name used by `Statement`, `Consumer` or `adapter`. The only `open` in scope for them is the OAI `Flat` namespace.

## 3. Attacks

**Casts.** Every cast goes up into ℝ: `J` and `N` (ℕ→ℝ) in the guard, the indicator and the carry `Z x` (ℤ→ℝ), the table entries (`SignType`→ℝ). None goes down. `edgeValue` (`contract x = -1/4`) pins both the sign cast and the real quotient; recomputed.

**Truncated subtraction and division.** The only ℕ-subtraction is `N - p` in the table's index type `Fin (2 ^ (N - p))`, guarded by the field `hp : p ≤ N`. `1 / 2 ^ (C * N)`, `1 / 2 ^ (2 * C * N)` and `… / 2 ^ t.h` are real divisions: the arguments have type ℝ (`HasDyadicCycleApproximation : ℕ → ℕ → ℝ → ℝ → Prop`) and no cast is printed around the quotients. The reading matters: under ℕ-division θ = acc = 0 for `C·N ≥ 1`, and `J = 0, Z = 0` would be a witness at every `N`, making the binder false. The printed form is the real one.

**Quantifier order.** `∃ δ C, 0 < δ ∧ ∃ᶠ N in atTop, ∀ J, ↑J ≤ 2 ^ (δ * ↑N) → ¬ ∃ t Z, ∀ x, |θ·ind x − Σ_j contract (t j) x − Z x| ≤ acc`, with θ = 2^(−CN), acc = 2^(−2CN). The constants δ and C are fixed before `N`; `J`, the tables and the carry are chosen after `N`; the failing point `x` after those. That is the order a lower bound needs. The bound holds for infinitely many `N` (`∃ᶠ`), not for all large `N`, and for some `C`, not all. C1 cites the constant by name and adds no wording that says otherwise.

**Implicit class assumptions.** `HasFlat` takes only `[Dist P] [Field K]`, resolved at closed types. `adapter` type-checks `h (Dim.final_hasFlat 2)`, so the instances inside `Statement` are definitionally those of the upstream theorem. The example using `dist_pos` needs the metric-space structure, so the `Dist` is the metric one on `EuclideanSpace ℝ (Fin 2)`. `twoLog` uses `padicValRat`, so `ℚ` is `Rat`.

**Uniformity of constants.** Three corners were tested and none gives a free satisfier:
- `C = 0` is self-defeating: θ = acc = 1 and `J = 0, Z = ind` is a witness at every `N`.
- `0 < δ` is load-bearing: `J = 0` never suffices when `C·N ≥ 1` (dist(θ, ℤ) = θ > θ²), so δ ≤ 0 would make the bound trivial.
- δ ≥ 1 is impossible (section 5A), so the binder can only hold with 0 < δ < 1.

**Vacuous hypotheses.** The hypothesis is the type of an upstream theorem whose axiom footprint (through `flatSatisfier` and `adapter`) is `propext, Classical.choice, Quot.sound`. It is true, so `Statement` is not vacuous. Over the pinned trees `Statement` is equivalent to `DyadicCycleLowerBound` itself; it cannot be discharged without proving that bound.

**Definitions that unfold to something else.** `HasFlat P K` is the existence of a tensor functional that is modular (trivial log-valuation on scalars, monotone under `Supplies`) and whose wire distance equals `dist`; that is "admits a flat". `DyadicCycleLowerBound` is an exponential lower bound on the number of signed four-cycle tables needed to approximate `2^(−CN)·oppositePairIndicator` modulo integers to `2^(−2CN)`; that is what its name says. Section 5 shows its inner predicate is neither always true nor always false.

**Consumer not really fed.** The conclusion of `Statement` is exactly the sole hypothesis of `nonempty_liouvilleFlatCertificate`, and `adapter` uses `h`. No further hypothesis enters.

## 4. The given controls, recomputed

Exact rational arithmetic, transcribed from the `#print` output (`check_given_controls.py`, 15/15; `check_flat_controls.py`, 13/13).

| Control | Recomputed | Holds |
|---|---|---|
| `edgeValue` | numerator −4 over 2⁴: `contract x = −1/4` at all 16 points | yes |
| `tight` | residual with `Z = good` is exactly 1/4 at all 16 points | yes |
| `satisfier` | `good 0 = 1`, `good ![0,0,1,0] = 0`, `contract 0 < 0`, `Hyp good` | yes |
| `excluded` | `Hyp bad` fails: residual 3/4 at the four points with indicator 1 | yes |
| `boundary` | θ = 1/2, acc = 1/4 are the binder's values at `N = C = 1`; witness `(edgeTable, good)` passes with equality | yes |
| `flatSatisfier` | `Classical.choose_spec` of the upstream theorem; type-level only, not recomputable here | by type |
| `flatExcluded` | `twoLog 2 = −1 < 0 = twoLog 1`, while scalar 2 supplies 1 (½·2 = 1); monotonicity would need 0 ≤ −1 | yes |

For `badFlat`, the `LogVal` laws of `twoLog` and the `TF` fields (`ne_bot_iff`, `scalar`, `mul`, `act_le`, `add_bound` with C = 0) hold on 4000–20000 random rational cases each. Tensors were modelled as finite rational families, because `Ten`, `Box` and `Ker` are not printed.

Two remarks on what the controls cover:
- `excluded` rejects a witness, not an instance. With `edgeTable` the carry is forced (`Z = good` is the unique function satisfying `Hyp`), but the instance `HasDyadicCycleApproximation 1 1 (1/2) (1/4)` also has carry-free witnesses, for example the all-(+1) table with `p = 0, h = 4, Z = 0`. So "the carry is essential at N = C = 1" is true of this table only.
- None of the given controls shows the predicate failing for an instance. Section 5B supplies that.

## 5. Instances of my own

`check_own_instances.py`, 52/52.

**A. Exact witnesses with `J = 2^N`, for every `N` and `C`.** On bits, `[x0=x2][x1=x3] = [x0=x3][x1=x2] + ε(x0,x1)·ε(x2,x3)`, with ε the antisymmetric symbol. Taking the product over the `N` bit positions and expanding gives one term per subset `S` of positions. The term for `S` is a single table with `p = |S|`: bonds `a, b` carry the `S`-bits, bonds `c, d` the rest, all entries in {−1, 0, 1}. With `h = C·N` and `Z = 0` the `2^N` tables give `θ·ind` exactly. So `HasDyadicCycleApproximation N (2^N) (1/2^(C·N)) (1/2^(2·C·N))` holds for all `N, C`. Verified with the literal contraction at `N = 1, 2, 3` (16, 256, 4096 points), residual 0. Consequence: for δ ≥ 1 the guard admits `J = 2^N` at every `N` and the body fails everywhere. The binder is falsifiable and confines δ to (0, 1).

**B. Exhaustive search over all single tables at `N = 1`.** The contraction factors through 313 realisable 2×2 Gram matrices (factorisation checked against the literal contraction on 600 random tables); `h` was scanned past an analytic cut-off.

| `C` | θ, acc | Witnesses with `J ≤ 1` | Meaning |
|---|---|---|---|
| 1 | 1/2, 1/4 | 1152 (in factorised form), 80 of them carry-free; every one has max residual exactly 1/4 | the given boundary is sharp: with `<` in place of `≤` the instance would fail |
| 2 | 1/4, 1/16 | none | binder body true at `N = 1` for any δ < 1 |
| 3 | 1/8, 1/64 | none | same |
| 4 | 1/16, 1/256 | none | same |

With A, the minimal `J` at `N = 1` is 1 for `C = 1` and 2 for `C = 2, 3, 4`. The inner predicate therefore discriminates: true at the boundary, false one step away.

**C. Corners.** `J = 0` fails for all `C, N` in 1..4 and 1..3; `C = 0` and `N = 0` always admit a witness; the ℕ-division misreading gives the trivial witness described in section 3.

## 6. What the packet cannot show

None of these changes the verdict, because C1 names the same constants the Statement uses.

- `TYPES.txt` prints the binder as `∃ δ C, …` without binder types. From the cast arrows, `C : ℕ` (no arrow on `N` in `C * N`) and δ is not ℕ (arrow on `N` in `δ * ↑N`). The printed form does not separate δ : ℝ from δ : ℤ. By 5A an integer δ would make the bound false, so ℝ is the only reading under which it can hold.
- Not printed: `Ten`, `Box`, `Ker`, `LogVal`, `Ten.wire`, `TF.real`, `Ker.Digital` on the flat side; `Flat`, `LabelledTensor`, `EuclideanPlane`, `HasSAdicApproximations` and the body of `nonempty_liouvilleFlatCertificate` on the consumer side. Whether the downstream lemma needs its hypothesis cannot be seen.
- `flatSatisfier` is the upstream theorem restated, not independent evidence that a flat exists.
- The module `P.Framework.TensorValuations.DyadicCycleApproximation` named in C1 appears nowhere in `Frozen.lean` or `TYPES.txt`; only the constant's full name does.
- `CLAIM.md` calls the second tree `alp-tree@d4095ece`; the comment in `Frozen.lean` calls it `alpoge-anon-claude@d4095ece`. Same short hash, different label.
- Axiom footprints are printed for `flatSatisfier`, `flatExcluded` and `adapter` only. `Proof.lean` is not in the packet, so the footprint of the proof of `Statement` is unknown here.

## 7. Files and reproduction

| File | Content |
|---|---|
| `cyclelib.py` | indicator, literal contraction, residuals, transcribed from `TYPES.txt` |
| `check_given_controls.py` / `.log` / `.O.log` | given table controls, 15 checks |
| `check_own_instances.py` / `.log` / `.O.log` | own instances, 52 checks |
| `check_flat_controls.py` / `.log` / `.O.log` | arithmetic of the flat-side negative control, 13 checks |
| `scan_packet_text.py` / `.log` / `.O.log` | hashes, hidden characters, shadowing, token match, 24 checks |
| `SHA256SUMS` | detached hashes of everything above and of this report |

Commands, run in this directory: `nice -n 19 python3 -B <script>.py` and the same with `-B -O`; the scan additionally takes `-I` and the packet directory as its argument. All four scripts exit 0 in both modes and the two logs of each are byte-identical. No script contains a statement that `-O` strips.
