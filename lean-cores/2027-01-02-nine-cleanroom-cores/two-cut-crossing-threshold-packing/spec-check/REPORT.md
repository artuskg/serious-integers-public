# T5 blind specification check — `two-cut-crossing-threshold-packing`, claim C1

> **AI disclosure:** This specification check and its supporting scripts were produced by an AI model (separate from the AI model that wrote the Lean proof). We claim no human peer review for any result here.

**Verdict: `Frozen.Statement` says what `CLAIM.md` says — no weaker, no narrower.**
Every clause of C1 is carried by a conjunct of the Statement with the same hypotheses,
the same quantifier order and the same strictness. Where the two differ, the Statement is
the stronger one (explicit witnesses, `Packed` in place of bare crossing).

Scope of this check: only `CLAIM.md`, `Frozen.lean`, `TYPES.txt` and the 12 files under
`refs/` were read, the refs strictly as text. Lean, Lake and upstream code were not run.

`Frozen.lean` hashes to `55de37314de22a0adbccafc4afc70987c2065e958ece7f34ba581c2e1e495671`,
the value stated in `CLAIM.md`. The other two inputs as read: `CLAIM.md`
`fcf45dea923c6d1ebda5abc4dbc8860ea2d91377a193142a98d6a9d1100f1f53`, `TYPES.txt`
`7b4769bf727b13f6a1ef35ceaf5e08a75d060947554d5b734a671a76fb718bae`.

## 1. Clause map

`Statement` is a conjunction of eight parts, S1–S8 in source order.
`AtScale t u p q n` unfolds to
`Crosses (Fin ⌈exp(n·t)⌉₊) (Fin ⌈exp(n·u)⌉₊) ⌊exp(n·p)⌋₊ ⌊exp(n·q)⌋₊`, with `n : ℕ` cast to `ℝ`
inside `exp` — the sizes and budgets the claim names.
`Hyp ⟨t,u,p,q⟩` is `0<t ∧ 0<u ∧ 0<p ∧ 0<q ∧ ∃ᶠ n in atTop, AtScale t u p q n`.

| Claim clause | Statement | Result |
|---|---|---|
| 1a. Under `HasFlat` on the Euclidean plane over ℚ, crossings at arbitrarily large `n` force `(t+u)² ≤ p²+q²` | S1: `HasFlat Plane ℚ → ∀ t u p q, Hyp ⟨t,u,p,q⟩ → (t+u)^2 ≤ p^2+q^2` | same. `∃ᶠ … atTop` is "arbitrarily large `n`", the weakest hypothesis the claim allows |
| 1b. For `t = u`, the greatest lower bound of `p²+q²` over positive crossing pairs (frequently or eventually) is `4t²` | S1 at `u = t` with S2's `(t+t)^2 = 4*t^2`, plus S2's approximants | same. Lower bound holds for the frequently-set (hence the eventually-set); approximants lie in the eventually-set (hence the frequently-set). The lower-bound half is under `HasFlat`, as the claim's item 1 is |
| 1c. Feasible pairs approach `4t²` from above with no external supplier | S2: `∀ t>0, ∀ ε>0, ∃ p q, 0<p ∧ 0<q ∧ 4t² < p²+q² < 4t²+ε ∧ ∀ᶠ n, AtScale t t p q n` | same. No `HasFlat`, no `QuadraticSupply`; both bounds strict; `∀ε ∃p q` in the right order |
| 1d. Under `QuadraticSupply`, every positive pair with `p²+q² > 4t²` crosses eventually | S3 | same |
| 2a. For `t ≠ u`, `max(p,q) > t+u`, `p,q > 0`: one cut eventually carries both inputs | S4: `… t ≠ u → t+u < max p q → 0 < min p q → ∀ᶠ n, Packed t u p q n` | same. `Packed` = `AtScale` ∧ (capacity `T·U ≤` one budget, the other budget `≥ 1`, and `Crosses` with the other rank `0`) |
| 2b. For every unequal positive `(t,u)` some positive `(p,q)` crosses eventually with `(t+u)² < p²+q² < 2(t²+u²)` | S5 | same, and the witness is additionally `Packed` with `t+u < max p q` |
| 3. At `t=u=1`, `p=q=29/20`, `CAT.CrossingIneq` fails on `(ℝ², ℓ∞)` and `(ℝ², ℓ¹)` | S6: `2*(1²+1²) < (29/20)²+(29/20)²`; S7: `supPoints.StrictGap 400 (7989/20)`; S8: `taxicabPoints.StrictGap 800 (7989/10)` | same. `StrictGap` contains `¬ CAT.CrossingIneq X` literally, and pins the failure to these parameters by explicit points and values |

## 2. Attacks

- **Casts.** All rates, `ε`, `29/20`, `7989/20`, `7989/10` and the point coordinates are real
  (`(1:ℝ)` forces S6; `StrictGap` takes `L R : ℝ`; `SupPlane = ℝ × ℝ`). `-1/2` is `(-1)/2`.
  Natural numbers appear only as `⌈·⌉₊`, `⌊·⌋₊`, `Fin` sizes and in `T * U ≤ P`.
- **Truncated subtraction / division.** None. No `ℕ` subtraction or division anywhere in the
  Statement; `Crosses` is over `ℤ`.
- **Quantifier order.** S2 is `∀ t, ∀ ε, ∃ p q, ∀ᶠ n`; S4 `∀ t u p q, ∀ᶠ n`; S5 `∀ t u, ∃ p q, ∀ᶠ n`;
  S1 puts the supplier outside `∀ t u p q`. `CrossingIneq` is `∀ {t u p q} … ∀ points`, so its
  negation is one parameter tuple and one configuration, which S6–S8 supply.
- **Implicit class assumptions.** `Statement : Prop` is closed. Instances are resolved at fixed
  types: `Dist (EuclideanSpace ℝ (Fin 2))`, `Field ℚ`, the product (sup) metric on `ℝ × ℝ`, and the
  `WithLp 1` metric, whose distance is `|Δ₁|+|Δ₂|` by the `WithLp.prod_dist_eq_add` line of
  `TYPES.txt`. `Frozen.lean` declares no instance, notation, macro, attribute or option, so no
  surface symbol is redefined (text scan).
- **Uniformity of constants.** The claim asserts none and the Statement needs none; thresholds in
  `∀ᶠ n` are pointwise in the rates, as claimed. `TF.add_bound` has the upstream `∃ C` per finite set.
- **Vacuous hypotheses.** `Hyp` is satisfiable (`satisfier`). S4/S5 hypotheses are satisfiable
  (own instance below). `HasFlat Plane ℚ` and `QuadraticSupply` are hypotheses whose upstream
  counterparts are theorems with matching signatures (`final_hasFlat`, `eventually_crosses`);
  see Limits.
- **Definitions that unfold to something else.** None found. `Hyp`, `AtScale`, `Packed`,
  `StrictGap`, `Points.lhs/first/second`, `Plane`, `SupPlane`, `TaxicabPlane`, `bits` read as
  described; `first`/`second` reproduce the two arguments of `max` in `CrossingIneq` term for term.
  Bare `dist` in `HasFlat`, `CrossingIneq` and `Points.*` is the metric distance, not `TF.dist`.
- **Consumer.** `adapter : Statement → Consumer` is a complete term (no `sorry`, `admit`, `axiom`
  token in the file) and uses all eight conjuncts: S1 → exclusion below the bound and the lower half
  of `IsGLB`; S2 → the upper half; S3 → `Route.Input` above the threshold and at `(1,1,29/20,29/20)`;
  S4 → `PackedInput` in general and in both orientations at `(2,1/10,211/100,1/100)`;
  S5 → the gap; S6–S8 → `¬ DualInput` on both planes. `Route.Input` is `AtScale` plus its image in
  every field, i.e. the hypothesis and first conclusion of upstream `routed` at the rounded sizes.
  `DualInput` is the last premise of upstream `dual` at the `K, i, j` of `flux`.

## 3. Mirror fidelity (text comparison against `refs/`)

`mirror_diff.py` extracts each mirrored declaration from both sides and compares normalised text.
Of 54 declarations, 46 are identical, including `Crosses`, `CAT.CrossingIneq`, `H.Format`,
`Box`, `Ten`, `Ker`, `LogVal`, `HasFlat`, every `Lift.*` definition and `Route.half`.
The other 8 differ only as follows, none changing meaning:

- `TF`, `TF.real`, `TF.Modular`, `Ten.Supplies`, `Ker.In`: upstream notation written out
  (`logVal x` → `logVal.toFun x`, `t * u` → `t.prod u`, `F t` → `F.toFun t`, `x^n` → `x.power n`,
  `· ∈ S` → `S.has ·`), each matching the upstream `CoeFun`/`Mul`/`Pow`/`Membership` instance.
  `Ker.In` also spells out as binders the `{b c : Box P} [CommGroupWithZero K]` that upstream
  takes from section variables.
- `Box.prod`, `Box.pi`: the `Finite` proof is passed explicitly, because Frozen does not register
  `Box.finite` as an instance. `Finite` is a proposition, so the value is the same.
- `Gate.digital`: namespace prefix only.

`QuadraticSupply` has the hypotheses and conclusion of `eventually_crosses`
(`refs/Flat/CrossingAPI.lean:16-21`); `Plane` is the type of `final_hasFlat 2`
(`refs/Flat/Dim/DimFinal.lean:14`).

## 4. Tests

All four scripts pass under `python3 -B` and `python3 -B -O` with identical output
(156 checks, 0 failures). Arithmetic is exact (integers, rationals) except where marked.

**Satisfier `good = (5,1,7,1)·log 2`.** `t ≠ u`, `6 < 7`, `36 < 50 < 52`, all rates positive.
Sizes are `T = 32ⁿ, U = 2ⁿ, P = 128ⁿ, Q = 2ⁿ`, so `T·U = 64ⁿ ≤ P`. The witness of
`dyadic_control` satisfies the literal `Crosses` identity by brute force at `n = 0, 1`
(`(T,U,P,Q) = (32,2,128,2)`), as do both single-cut forms. It meets the hypotheses of S1, S4 and
is a witness of the shape S5 asks for.

**Excluded `bad = (5,1,7,0)·log 2`.** `0 < q` fails, so `¬ Hyp bad`; `0 < min p q` fails, so S4
does not apply either. It still crosses at every `n`. Note `Q = ⌊exp 0⌋ = 1`, not `0`: this
control probes the positivity hypothesis, not a zero-rank cut.

**Boundary.** `edge = (5,1,6,1)·log 2` has `T·U = 64ⁿ = P` exactly and `t+u = max p q`, so S4's
strict hypothesis fails while crossing holds at every `n`; with one unit of rank less the natural
witness fails (negative control). `(5,5,6,8)`: `100 = 100`, neither `p²+q² < 4t²` nor
`2(t²+u²) < p²+q²`, and `max(p,q) = 8 < 10`, so S1, S3 and S4 are all silent — consistent with a
greatest lower bound that is approached, not asserted attained.

**Metric clause.** Transcribing `lhs`, `first`, `second` literally: sup plane `400`, `7989/20`,
`7989/20`; taxicab plane `800`, `7989/10`, `7989/10`; premise `4 < 841/200`. Both strict gaps
hold, so the `CrossingIneq` conclusion fails on both planes. The taxicab points are the images of
the sup points under `(s,t) ↦ (s+t, s−t)` and all 64 pairwise distances double. For the Consumer:
`i = j = 2·dist a b`, so both disjuncts of `DualInput` fail at `29/20 < 2`.

**Own instance `(t,u,p,q) = (1, 2, 61/20, 1/10)`** (not dyadic; rounded sizes certified by an
integer enclosure of `exp` and cross-checked against `decimal`).
- Hypotheses of S4 hold (`3 < 3.05`); it lies in the gap of S5: `9 < 9.3125 < 10`.
- For `n = 0..40` the capacity `T·U ≤ P` fails at exactly `n = 1` (`3·8 = 24 > 21`), and an
  explicit inequality certifies it for every `n ≥ 10`. So `Packed` holds eventually but not always.
- At `n = 1`, `AtScale` nevertheless holds: `Crosses (Fin 3) (Fin 8) 21 1` is verified over all
  576 index quadruples using 18 first-cut columns and one second-cut column. So `Packed` is
  strictly stronger than "crosses", and the second-cut index pattern `c i j' · d i' j` matters.
- With the budgets exchanged, `(1, 2, 1/10, 61/20)`, the same holds in the other orientation.

**Further instances.** Symmetric `(1, 1, 2001/1000, 1/100)` realises S2 at `ε = 1/100`
(`4 < 4.004101 < 4.01`); single-cut capacity fails for `n = 1..5` and holds from `n = 6` on.
The Consumer's tuple `(2, 1/10, 211/100, 1/100)` has capacity at `n = 10, 13` but not at
`n = 11, 12, 14`, and always from `n = 15` (checked to 80, certified from 20).

## 5. Observations that do not change the verdict

1. **The lower bound is conditional, as claimed.** The lower half of the greatest-lower-bound
   statement holds under `HasFlat Plane ℚ` only. I read the claim's item 1 that way: it opens with
   "Under `HasFlat`", and marks the other two halves "without an external supplier" and "under
   `QuadraticSupply`". The Consumer states the same condition. A reader who took the
   greatest-lower-bound sentence as unconditional would not be supported by this Statement.
2. **S3 adds nothing to its supplier.** It is `QuadraticSupply` at `u = t`. The claim says the
   same thing, so they agree; the content of 1d is entirely upstream's.
3. **"Direct packing" is not written into S2.** S2 certifies only that the symmetric
   approximants cross. Single-cut packing for `t = u` is nonetheless a consequence of the
   Statement: apply S4 to `(t, u′)` with `t < u′ < p − t` and restrict the second input
   (upstream `Crosses.embedding`, `refs/Flat/CrossingDefs.lean:21-27`, not mirrored). No content
   is lost.
4. **"The larger budget" is not named by `Packed`.** Its disjunction says some budget has
   capacity. If `q ≤ p` then `Q ≤ P`, so capacity passes to the larger one, and a single-cut
   witness exists whenever `T·U ≤` rank. Same content.
5. **Redundant fields.** In `Packed` each `Crosses … 0` clause follows from its capacity
   inequality; S2's two identities are ring identities; the `¬ CrossingIneq` field of `StrictGap`
   follows from its other four fields and S6. The Consumer discards that field and uses the
   numeric gap. Harmless.
6. **`(t+u)²` is necessary, not sufficient, when `t ≠ u`.** `(1, 2, 29/10, 6/5)` has
   `9 < 9.85 < 10` but `max(p,q) < t+u`, and the Euclidean inequality fails at an explicit
   configuration (decimal arithmetic, margin 0.024). So clause 2b is rightly existential, and the
   Statement claims no more. This is an illustration; the step from the metric inequality to
   crossings uses upstream's routing estimate, which was not checked.
7. **"Metric separation" is the two failures only.** Neither claim nor Statement asserts
   `CrossingIneq` for the Euclidean plane. As an illustration, the same eight sup points satisfy
   the inequality in the Euclidean metric at `p = q = 29/20` and violate it at `7/5`.

## 6. Limits

- Lean was not run. Whether `Frozen.lean` compiles under Lean 4.34.1 with Mathlib `d13f23b7`, and
  whether a proof of `Statement` exists, is outside this check. `TYPES.txt` was taken as the
  elaborated form; it agrees with the source wherever compared.
- `HasFlat Plane ℚ` and `QuadraticSupply` are hypotheses. That they are non-vacuous rests on
  upstream `final_hasFlat` and `eventually_crosses`, whose statements were read but whose proofs
  are not in the packet.
- That `ℝ × ℝ` carries the sup metric and `EuclideanSpace` the ℓ² metric by default is standard
  Mathlib behaviour, supported here by the `Prod.dist_eq` and `EuclideanSpace.dist_eq` lines of
  `TYPES.txt`, not by running Lean.

## 7. Files

- `test_controls.py` — satisfier, excluded, boundary; brute-force `Crosses`; tiny mod-2 searches (47 checks)
- `test_metric.py` — S6–S8 and `DualInput` in exact rationals; Euclidean illustrations (23 checks)
- `test_own_instance.py` — own, mirrored, symmetric and Consumer instances (21 checks)
- `mirror_diff.py` — text comparison of mirrored declarations against `refs/` (65 checks)
- `*.B.log`, `*.BO.log` — output of each script under `-B` and `-B -O`
- `SHA256SUMS` — detached checksums of everything above and this report

Commands, from any directory, with `OUT` this folder and `PKT` the packet folder:

```
SI_BLIND_WORKER=1 nice -n 19 python3 -B    $OUT/test_controls.py
SI_BLIND_WORKER=1 nice -n 19 python3 -B -O $OUT/test_controls.py
```

and likewise for `test_metric.py` and `test_own_instance.py`. `mirror_diff.py` reads packet
files, so it was run isolated, `python3 -I -B [-O] $OUT/mirror_diff.py $PKT`.
