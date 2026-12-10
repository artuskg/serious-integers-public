# W12-L1 · Six marked disc-to-forms bounds

Use live Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`) and Mathlib v4.34.1 (`d13f23b723b8a846827a245b89c10fc7d3f11612`). The sole attachment is `statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, 346,624 bytes and 41 Lean members. Compile the original `SharpMordellConjecture.lean` unchanged (SHA-256 `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283`). The research pin is `0542c1887ec4a74b54991255230857f1ab32dc09`. Use only `import Mathlib` and `import SharpMordellConjecture` in the answer.

## Locked Gate-A v3 declarations

Deliver a module named `Wave12_Marked_Disc_To_Forms.lean`. Preserve the three target abbreviations in the compiled seed byte-for-byte. Their bodies are the independently checked specifications. The completed module must satisfy all three fresh-consumer checks.

    example : W12Marked.TargetPositive := W12Marked.positive_disc_to_forms
    example : W12Marked.TargetLine := W12Marked.line_height_to_divisor_forms
    example : W12Marked.TargetSix := W12Marked.six_marked_receivers

`TargetPositive` has just the marked pair-height leaf as its geometric hypothesis. `TargetLine` has just the line-height leaf, and achieves zero additive loss. `TargetSix` takes the two displayed families and returns the six printed positions below. This is an internal reduction with zero change to the 31-generator graph. The unmarked `HeightWith` at line 670 and the application to rational abc are assigned elsewhere.

| Original line | Receiving estimate |
|---|---|
| 671 | `PoleHeightAt`, positive genus, `ack 19 (s+5) + 4*s`. Construct the whole extended tuple satisfying `SamePoints` before varying the tensor degree. |
| 674 | `CanonicalHeightWith` on every stated base change with a lifted origin, `ack 19 (s+5) + 4*s`. |
| 677 | `DivisorFormsAt 0 n s` for every split and `2 ≤ n ≤ s`. The locked line theorem already reaches the budget `ack 16 (s+5)`. |
| 678 | `DivisorFormsAt g n s`, positive genus, every split, `ack 19 (s+5) + 4*s`. |
| 593, 594 | The two arms of `DivisorForms`, at `nestedBound 24 s + 4*s` and `nestedBound 23 s + 4*s`. The seed assembles these by monotonicity from the preceding Ackermann bounds. |

## Proof obligations

1. Read lines 144–158, 178–193, 218–231, 294–295, 332–355, 369–393, 413–449 and 542–594. For positive genus obtain the reduced vanishing ideal in the ring of functions regular away from the origin. Its quotient has dimension equal to the sum of the residue degrees. The injective split tuple enumerates all geometric marks. The cardinality and degree equalities in `CanonicalHeightWith` make each closed mark rational downstairs. For `DivisorFormsAt` allow nonrational marks downstairs. Construct the expansion/ideal when they are absent from the conclusion’s hypotheses. A rational smooth origin admits a uniformizer and a completed-local-ring expansion. Identify the supplied pullback and lifted point over the target field.
2. Use the actual finite linear combinations witnessing the pole orders `2*g` and `2*g+1`, over the disc field. The corresponding functions have only the origin as a pole and generate the function field because its index over their generated subfield divides both pole degrees. Justify scalar extension, analytic realization, and extension of the map across apparent poles. The normalized tails on radius 1/8 have modulus at most 1/7. Their ratio gives a coordinate whose deviation from the identity is at most 1/24 there. The Cauchy bound on radius 1/16 makes the derivative error at most 2/3, giving injectivity. Mark evaluations of these same witnesses have modulus at most one. The seed’s strict inequality excludes every mark on the punctured inner disc. Derive off-mark regularity from `IsPolarForm` or `pluriforms`, respectively.
3. At every infinite place and every embedding inducing it, compare the literal character sum or scheme-point sum with the integral on this embedded disc. Handle branch values and poles of the mass presentation, and verify nonzero central evaluation. Submean gives `|a₀ μ^m|^(2/m) π/256 ≤ 1`. At finite places the leading term dominates on the entire punctured open unit disc. Restrict the Gauss valuation, extend it to the required Laurent field for `IsIntegralForm`, and apply the actual logarithmic-derivative inequality. A regular pullback on the whole disc permits the limit of multiplicative radius norms as the radius increases to one. Gauss norm one alone allows `1/(πᵥ−z)`, whose constant is nonintegral.
4. The existential disc field and the arbitrarily supplied target field can differ. Work in a common number field over the base. Identify the two enumerations there up to permutation. Transport every embedding, finite valuation and integral witness. Track archimedean multiplicities, local degrees above each finite place and finite nonunit support. A change of uniformizer contributes a nonzero global scalar whose logs cancel. After division by the extension degree the bound is `m [E:F] (h + [F:ℚ] log(256/π)/2)`, and `[F:ℚ] ≤ s`. The base-field discriminant and prime sum stay those in `bound S`.
5. In genus zero with a rational origin, construct a coordinate with a simple pole there and the monic reduced divisor polynomial from the original pair. Prove the rationality/coordinate bridge for the archive’s Kähler-differential definition of genus. Over each supplied split write the distinct roots as αᵢ. At each place use a difference λ of maximal absolute value, keeping one global parameter `1/(u−α₁)`. The chart `u=α₁+λ/z` embeds the unit disc off all marks. The local bounds give a global upper bound `m diffHeight(α) − (m/2)[E:ℚ] log π`. Use the supplied `LineHeightWith` and divide by its literal relative rank. For exactly two marks, finite archimedean mass forces each polar order ≤ m−1, and the allowed pluriform bundle has degree ≤ −2. Explain that empty test family while retaining all n ≥ 3. A nonsplit test is the reduced divisor of `u(u²+1)` at a rational origin at infinity, split over the quadratic field containing a square root of −1.

The local and global geometric comparisons are proof obligations. In particular, a proof with a free scalar-extension, mass-domination, good-reduction, genus-zero-coordinate or local estimates hypothesis misses the locked types. Line 594 also has a separate scheme-to-ring route from `PairHeightDiagonal`; this task obtains that printed receiver from the stronger Ackermann budget. The GLB lemma below applies under the strict stability inequality. The line target includes the two-mark case independently.

A concrete test of the marked exclusion lemma takes complex `z=1/32`, `k=1`, `a=32`, and `b=1`. The normalized tail is zero. If its bound is dropped, `a=b=1` supplies a collision of values.

## Compiled starter

Source SHA-256 including its final LF is `5015d0a73fdfc63e0f1adbf6923501be7b4fddb24b5e6ca681cb0d5ec5e9f76e`.

The fence contains the entire verified starter, including the conditional assembly, the marked local estimate and the field-normalized GLB inequality. The two geometric bridge proofs belong in the completed module.

```lean
import Mathlib
import SharpMordellConjecture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace W12Marked

open NumberField Module
open scoped LaurentSeries
open SharpMordellConjecture.Arithmetic
open SharpMordellConjecture.Arithmetic.SmoothCurve
open SharpMordellConjecture.Arithmetic.MilnorWood

abbrev TargetPositive : Prop :=
  ∀ s g n : ℕ, 0 < g → g + n ≤ s →
    PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) →
    PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s) ∧
    CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1))
      (ack 19 (s + 5) + 4 * s) ∧
    DivisorFormsAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

abbrev TargetLine : Prop :=
  ∀ s n : ℕ, 2 ≤ n → n ≤ s →
    LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5)) →
    DivisorFormsAt 0 n s (1 / (s + 1)) (ack 16 (s + 5))

abbrev TargetSix : Prop :=
  (∀ s n : ℕ, n ≤ s →
    LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) →
  (∀ s g n : ℕ, 0 < g → g + n ≤ s →
    PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5))) →
  (∀ s g n : ℕ, 0 < g → g + n ≤ s →
    PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧
    CanonicalAckermannBounds ∧ DivisorAckermannBounds ∧ DivisorForms

theorem avoids_bounded_mark {z a b : ℂ} {k : ℕ}
    (hk : 1 ≤ k) (hr : ‖z‖ < 1 / 16)
    (htail : ‖z ^ k * a - 1‖ ≤ ‖z‖ / (1 - ‖z‖)) (hb : ‖b‖ ≤ 1) :
    a ≠ b := by
  rintro rfl
  have hz := norm_nonneg z
  have htail' : ‖z ^ k * a - 1‖ < 1 / 2 := htail.trans_lt
    ((div_lt_iff₀ (by linarith : 0 < 1 - ‖z‖)).2 (by linarith))
  have hpow : ‖z‖ ^ k ≤ ‖z‖ := by
    simpa using pow_le_pow_of_le_one hz (by linarith : ‖z‖ ≤ 1) hk
  have hprod : ‖z ^ k * a‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) hb).trans hpow
  have htri := norm_add_le (1 - z ^ k * a) (z ^ k * a)
  rw [sub_add_cancel, norm_one, norm_sub_rev (1 : ℂ)] at htri
  linarith

theorem arch_loss_lt_four : Real.log (256 / Real.pi) / 2 < 4 := by
  have hquot : (256 : ℝ) / Real.pi ≤ 256 :=
    div_le_self (by norm_num) (by linarith [Real.pi_gt_three])
  have hlog := Real.log_le_log (by positivity) hquot
  have h256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h256] at hlog
  linarith [Real.log_two_lt_d9]

theorem reindex_divisor_disc {F E : Type} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} {n g : ℕ} {χ : Fin n → A →ₐ[F] E}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (e : Equiv.Perm (Fin n)) :
    IsDivisorDisc g (χ ∘ e) v ι μ ↔ IsDivisorDisc g χ v ι μ := by
  constructor
  · rintro ⟨hμ, hi, h⟩
    refine ⟨hμ, hi, fun k hk => ?_⟩
    obtain ⟨c, f, hcf, ho, hl, hc, he⟩ := h k hk
    exact ⟨c, f, hcf, ho, hl, hc, fun i => by simpa using he (e.symm i)⟩
  · rintro ⟨hμ, hi, h⟩
    refine ⟨hμ, hi, fun k hk => ?_⟩
    obtain ⟨c, f, hcf, ho, hl, hc, he⟩ := h k hk
    exact ⟨c, f, hcf, ho, hl, hc, fun i => he (e i)⟩

theorem diameter_at_glb (hL : SharpMordellConjecture.Least)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (P : Pair F) (hst : 2 < 2 * P.C.genus + P.degree)
    {u : P.C.field} {f : Polynomial F} {n : ℕ} (α : Fin n → E)
    (hp : P.IsPolynomial u f)
    (hs : f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i))) :
    diffHeight α / (finrank ℚ E : ℝ) ≤ discHeight F P := by
  apply (hL F P hst).2
  intro h hh
  have hd : 0 < (finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos
  apply (div_le_iff₀ hd).2
  simpa only [mul_comm h] using hh.1 E u f n α hp hs

private theorem jump_ge {G : ℕ → ℕ} (hg : ∀ x, x < G x) (x : ℕ) :
    G x ≤ VojtaInequality.EffectiveForm.jump G x := by
  have hmono := Function.monotone_iterate_of_id_le (f := G) (fun a => (hg a).le)
  have h99 : G x ≤ G^[99] x := hmono (by decide : 1 ≤ 99) x
  have hpos : 1 ≤ G^[99] x := by have := hg x; omega
  exact hmono hpos x

private theorem iterated_jump_ge (r : ℕ) {G : ℕ → ℕ} (hg : ∀ x, x < G x) (x : ℕ) :
    G x ≤ VojtaInequality.EffectiveForm.jump^[r] G x := by
  induction r generalizing G with
  | zero => exact le_rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply]
      exact (jump_ge hg x).trans (ih (fun a => (hg a).trans_le (jump_ge hg a)))

theorem ack_le_nested (m r s : ℕ) (hm : m ≤ 21) : ack m (s + 5) ≤ nestedBound r s := by
  apply (ack_mono_left (s + 5) (show m ≤ 4 * s + 21 by omega)).trans
  apply iterated_jump_ge (G := fun b => ack (4 * b + 21) (b + 5))
  intro x
  exact (by omega : x ≤ x + 5).trans_lt (lt_ack_right _ _)

private theorem forms_mono {g n s : ℕ} {ε B B' : ℝ} (hBB : B ≤ B')
    (H : DivisorFormsAt g n s ε B) : DivisorFormsAt g n s ε B' := by
  intro F E _ _ _ _ _ P σ S hd hg hgood m hm t u a u' a' ht hu hu' hs
  apply (H F E P σ S hd hg hgood m hm t u a u' a' ht hu hu' hs).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold bound
  linarith

theorem assemble_six (positive : TargetPositive) (line : TargetLine) : TargetSix := by
  intro L H
  have atPos := fun s g n hg hgn => positive s g n hg hgn (H s g n hg hgn)
  have atLine := fun s n hn hns => line s n hn hns (L s n hns)
  refine ⟨fun s g n hg hgn => (atPos s g n hg hgn).1,
    fun s g n hg hgn => (atPos s g n hg hgn).2.1, ?_, ?_⟩
  · intro s n
    exact ⟨fun hn hns => forms_mono (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 4 * s)) (atLine s n hn hns),
      fun g hg hgn => (atPos s g n hg hgn).2.2⟩
  · intro s n
    constructor
    · intro hn hns
      have h : ((ack 16 (s + 5) : ℕ) : ℝ) ≤ nestedBound 24 s := by
        exact_mod_cast ack_le_nested 16 24 s (by decide)
      exact forms_mono (by linarith) (atLine s n hn hns)
    · intro g hg hgn
      have h : ((ack 19 (s + 5) : ℕ) : ℝ) ≤ nestedBound 23 s := by
        exact_mod_cast ack_le_nested 19 23 s (by decide)
      exact forms_mono (add_le_add h le_rfl) (atPos s g n hg hgn).2.2

end W12Marked
```

## Return contract

### Strict Specification Integrity & Formal Verification Rules
1. **Direct Archive Imports ONLY:** Place the exact, byte-for-byte unmodified archived `statements_only/statements_only/*.lean` files into your Lake project and `import` them directly. Do NOT edit a single character of those files, and do NOT re-declare simplified or standalone copies of `Statement` or its definitions.
2. **Zero `sorryAx` & Zero Custom Axioms:** Never reference `Foo.statement` (which is a `sorry` placeholder). Take `h : Foo.Statement` as an explicit hypothesis so `#print axioms` on every exported theorem contains ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
3. **Mandatory Non-Vacuity & Falsifiability Witnesses (for any custom structure/predicate):** If you introduce any custom structure or predicate not already in `statements_only/`, you MUST prove two companion theorems in the same `.lean` file:
   - `exists_nontrivial_satisfier`: exhibits a concrete nontrivial instance satisfying all hypotheses.
   - `exists_counterexample_without_key_hyp`: exhibits a concrete bad instance (e.g., zero/trivial weight, pole-bearing Euler product, nonsmooth partner, non-Hecke ratio) refuting the predicate when the key hypothesis is dropped.
4. **Locked Interface Compliance (when a pre-dispatch `.lean` stub is supplied):** Import and satisfy the locked signature-only stub verbatim without weakening any hypothesis or conclusion.
5. **Individual Downloads ONLY & Zero External Connectors:** Output individual `.lean`, `.setup.json`, and `.md` files only (NO `.zip` bundles), and **NEVER** invoke any GitHub connector, external tool, PR, branch, or remote repository action.

Here the pre-dispatch lock is the literal type text inside the seed. The only output file requested is the completed Lean module delivered inline. Take exactly the hypotheses in the locked propositions.

Compile the completed source at the pinned versions, replay the emitted module by name with `leanchecker -v`, and check the locked types from a fresh importer against the specifications above. Preserve both implicit-argument settings and use positive heartbeat limits at most 800,000. Require zero errors and zero warnings. Include `#print axioms` for the exported results and verify every stored declaration uses only `propext`, `Classical.choice` and `Quot.sound`, with zero `sorryAx` and zero transitive dependencies on any archive lowercase `statement`. Use definitions from the unmodified imports. Exclude added axioms, proof placeholders, unsafe shortcuts or new hypotheses in the locked types.

Return the entire module in **one closed Markdown code fence tagged `lean`**, with no text outside it. Put the live compile/replay result in a short Lean comment, using module names only. If a locked theorem stays open, identify its exact missing implication in that comment and include only the results that actually compiled. A partial return receives credit only for those proved declarations.
