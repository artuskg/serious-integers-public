# W10-10 · Bad-prime index of the literal nonsingular-reduction subgroup

On live Lean `4.34.1` prove `badPrime_localIndex_le_ord : BadIndexGoal` as defined in the seed below. For every nonsingular globally minimal integral model `W` and every `p ∣ W.Δ`, bound the **archive's** `localIndex (W.baseChange ℤ_[p])` by `W.Δ.natAbs.factorization p`. This local theorem has no ABC, Tate-witness, coset-cover, finite-index, or reduction-classification hypothesis. It is independent of the rational ABC proof in W10-09.

## Input and acceptance

Verify the raw `statements_only.tar` SHA-256 before extraction. The required value is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Keep the 41 Lean members read-only. Use only the attached archive and the installed Lean `4.34.1` / Mathlib `v4.34.1` (commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). Read `SzpiroConjectureSharp.lean` lines 39–41, 146–201, 221–233 and 241–247. W10-09 and the prior campaign modules are unavailable as imports.

Use local `lean` directly. No `lake`, `elan`, `curl`, network, dependency downloads, external repositories or repo connectors, or `.zip`. Compile your exact final candidate against the unmodified archive with warnings as errors. Require **0 errors, 0 warnings, 0 `sorry`** in the candidate. Use no `admit`, custom axioms, native decision axioms, unchecked declarations or linter suppression. Use positive heartbeat limits with `maxHeartbeats ≤ 1600000`. Run `#print axioms` for the main theorem and all claimed lemmas. Accept only `propext`, `Classical.choice` and `Quot.sound`. Exclude all archive placeholders from the transitive dependencies. Precompile the archive separately so its own `statement := sorry` diagnostic is attributed correctly.

## What the subgroup measures

Write `U=W.baseChange ℤ_[p]`, `G=(U.baseChange ℚ_[p]).toAffine.Point`, `S=nonsingularPoints U` and `H=AddSubgroup.closure S`. The closure is algebraic. The infinity constructor `.zero` belongs to `S`. For `.some x y h` with integral `x` the monic equation in `y` forces `‖y‖≤1`. The two strict norm tests in `S` are exactly the vanishing modulo `p` of `F_y=2y+a₁x+a₃` and `F_x=a₁y−(3x²+2a₂x+a₄)`. The reduced point already satisfies the equation. If `x` is nonintegral, primitive projective coordinates have `Z=0` in the residue field. The projective equation forces `X=0` and the point is the smooth `[0:1:0]`. Thus, on a minimal model, the literal `S` is the classical set `E⁰(ℚ_p)`. To use its subgroup or specialization properties in Lean, establish the connection on these constructors.

For an integral change with unit scale, carry `.some` through `(X,Y) ↦ (u²X+r,u³Y+u²sX+t)` and keep infinity fixed. Check the reduction criterion in both directions. The pinned `WeierstrassCurve.Affine.equation_iff_variableChange` and `nonsingular_iff_variableChange` specifically translate `(x,y)` to `(0,0)` with `(u,r,s,t)=(1,x,0,y)`. For a general unit change use its coefficient formulas and the invertible Jacobian. If you move a coset proof between models you also need addition compatibility or must do the subtraction in the original model. In `Affine/Point` use `Point.neg_some` and the distinct-`x`, opposite and tangent cases `Point.add_of_X_ne`, `Point.add_of_Y_eq` and `Point.add_self_of_Y_ne`. `Affine/Formula` supplies the slopes, `addX` and `addY`. Their denominator conditions matter at 2-torsion and at primes 2 and 3. For local minimality of the integer model, a positive-valuation scale between integral models forces integral shifts by monic equations for `r,s,t`. Descend those shifts modulo `p⁶`, divide the integer shifted coefficients by `p¹,p²,p³,p⁴,p⁶`, and contradict global minimality.

## Construct the finite cover

Use the checked `index_le_of_labels` from the seed. Supply a finite type `L` of cardinality at most `d=v_p(Δ)`, a label for every `P:G`, and a proof that equal labels give `P−Q∈H`. Sending a quotient class to the label of its chosen representative is then **injective**. Labels may distinguish several points of the same coset. Equivalently give `rep : Fin m → G`, `m≤d`, and `∀ P, ∃ i, P−rep i∈H`. This is a **surjection from the representative indices onto `G/H`**. Differences in `S` suffice by `AddSubgroup.subset_closure`. For a specialization homomorphism `φ` into a finite group, `ker φ≤H` suffices via the surjection `G/ker φ→G/H`. A homomorphism merely killing `S` establishes the opposite inclusion. Prove finiteness geometrically or by a cover. Infinite quotients also have `Nat.card = 0`.

Classically one can label by the geometric multiplicity-one component met by the section in the minimal proper regular model. The smooth locus gives the Néron specialization homomorphism. Two sections on the same component differ by a section reducing to the identity component, hence by a point of `S`. Only components met by rational sections matter for the upper bound. Over the finite residue field, Lang's theorem on the connected smooth group and Hensel lifting give the classical equality with the Frobenius-fixed component group. The proof must implement the specialization map or prove the equal-label subtraction statement directly. Alternatively derive labels directly on normalized charts and check the equal-label subtraction with the point formulas. The finite label table is a target for those proofs.

| Minimal symbol | Geometric component-group size | Rational index | Lower bound for `d` |
|---|---:|---|---:|
| `I_n, n≥1` | `n` | `n` if split, `gcd(n,2)` if nonsplit | `d=n` |
| II | 1 | 1 | 2 |
| III | 2 | 2 | 3 |
| IV | 3 | 1 or 3 | 4 |
| `I_n*, n≥0` | 4 | at most 4 | `n+6` |
| IV* | 3 | 1 or 3 | 8 |
| III* | 2 | 2 | 9 |
| II* | 1 | 1 | 10 |

The geometric counts are the multiplicity-one components of the Kodaira fibers. Frobenius can permute them. For nonsplit `I_n` it acts by inversion. A type-IV example with rational index 1 is `y²=x³+50` at 5. Its residual `Y²−2` has no root in `𝔽₅`. Wild excess raises the possible discriminant order. In particular neither the archive's `κ.componentCount` (all geometric components) nor an Ogg witness alone identifies `H` or its index.

Begin with the representative, label and first bad-prime lemmas in the seed. The quotient lemmas take care of cardinal arithmetic. The theorem `index_one_of_not_sq_dvd` already proves the good case **and every `d=1` bad case**. For an integral point reducing to a singular point, two partials divisible by `p` force `p²∣Δ` by the displayed ring certificate. For a further additive check, in a normalized type-II chart reducing to `y²=x³` the only singular point is the origin, also in characteristics 2 and 3. A lift would have `p∣x,y` and the equation would force `p²∣a₆`, impossible. Establish the compatibility under unit changes if using this for arbitrary models.

For a proof via regular charts, resolve the unique singular point, show every section meets the smooth locus on a multiplicity-one component, and prove the specialization/difference assertion on the literal `G`. For a proof via chord formulas, partition the sections along the same charts and prove equal-label subtraction lands in `H` for **both** split and nonsplit fibers. A table of types, an unconnected component group, or the cardinality comparison alone leaves this assertion open.

## Assemble Conjunct 3 after the point bound

Export the numeric implication for any `B>0` with `(|Δ|:ℝ)≤B¹²`. For good primes the checked seed gives index one. The natural-valued Tamagawa factors therefore have multiplicative support in `|Δ|.primeFactors`. Convert the archive's natural `finprod` to that finite product before casting. For `e=v_p(|Δ|)≥1` and `k≥1`, the local theorem gives `c_p≤e`. If `p≥2^k` then `c_p^k≤(2^e)^k≤p^e`. If `p<2^k`, write `e=kq+r`, `r<k`. Then `e≤k(q+1)≤k·2^q`, hence `c_p^k≤k^k·2^e≤(2k)^k p^e`. There are at most `2^k` small primes. Multiply, use `∏ p^e=|Δ|`, take the positive `k`th root, and conclude `(tamagawaProduct W : ℝ) ≤ (2*k)^(2^k) * B^(12/k : ℝ)`. This gives a reusable implication from the first two literal conjuncts to full `OverRationals` once their proof is available. Keep the standalone theorem about bad primes unconditional. Classify any partial result by its actual model restrictions and by the specific missing coset lemma.

## Compiled starting file and return format

Extend the seed below. Report the observed archive hash, Lean version, exit code, diagnostic counts, final theorem names and axiom union. End with **exactly one closed Lean code fence** (three backticks followed by `lean`, closed by three backticks), containing the complete standalone module and its `#print axioms` commands. If geometry remains open, give the strongest new compiled model class and the first unresolved assertion. Reserve the full endpoint name for the unconditional result.

```lean
import SzpiroConjectureSharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace W1010
theorem index_le_of_representatives {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    {m : ℕ} (rep : Fin m → G) (cover : ∀ P, ∃ i, P - rep i ∈ H) :
    H.index ≤ m := by
  let f : Fin m → G ⧸ H := fun i => QuotientAddGroup.mk (rep i)
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨i, hi⟩ := cover P
    exact ⟨i, (QuotientAddGroup.eq_iff_sub_mem.mpr hi).symm⟩
  rw [AddSubgroup.index_eq_card]
  simpa using Nat.card_le_card_of_surjective f hs
theorem index_le_of_labels {G L : Type*} [AddCommGroup G] [Finite L]
    (H : AddSubgroup G) (label : G → L)
    (same : ∀ P Q, label P = label Q → P - Q ∈ H) : H.index ≤ Nat.card L := by
  rw [AddSubgroup.index_eq_card]
  let f : G ⧸ H → L := fun q => label q.out
  apply Nat.card_le_card_of_injective f
  intro q q' he
  have h : (QuotientAddGroup.mk q.out : G ⧸ H) = QuotientAddGroup.mk q'.out :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (same _ _ he)
  exact q.out_eq.symm.trans (h.trans q'.out_eq)

open SzpiroConjectureSharp.Corollaries
variable {p : ℕ} [Fact p.Prime]

private theorem norm_y_le_one_of_equation (W : WeierstrassCurve ℤ_[p])
    {x y : ℚ_[p]} (he : (W.baseChange ℚ_[p]).toAffine.Equation x y)
    (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  let X : ℤ_[p] := ⟨x, hx⟩
  let A : ℤ_[p] := W.a₁ * X + W.a₃
  let R : ℤ_[p] := X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆
  have hE : y ^ 2 + (A : ℚ_[p]) * y = (R : ℚ_[p]) := by
    have hA : (A : ℚ_[p]) = (W.a₁ : ℚ_[p]) * x + (W.a₃ : ℚ_[p]) := rfl
    have hR : (R : ℚ_[p]) =
        x ^ 3 + (W.a₂ : ℚ_[p]) * x ^ 2 + (W.a₄ : ℚ_[p]) * x + (W.a₆ : ℚ_[p]) := rfl
    rw [hA, hR]
    have he' := (WeierstrassCurve.Affine.equation_iff _ _).mp he
    change y ^ 2 + (W.a₁ : ℚ_[p]) * x * y + (W.a₃ : ℚ_[p]) * y =
      x ^ 3 + (W.a₂ : ℚ_[p]) * x ^ 2 + (W.a₄ : ℚ_[p]) * x + (W.a₆ : ℚ_[p]) at he'
    simpa only [add_mul, add_assoc] using he'
  by_contra hy'
  have hy : 1 < ‖y‖ := lt_of_not_ge hy'
  have hAy : ‖(A : ℚ_[p]) * y‖ ≤ ‖y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg y) A.property
  have hsq : ‖y‖ < ‖y ^ 2‖ := by
    rw [norm_pow]
    nlinarith
  have hn : ‖y ^ 2 + (A : ℚ_[p]) * y‖ = ‖y ^ 2‖ := by
    rw [Padic.add_eq_max_of_ne (ne_of_gt (hAy.trans_lt hsq)),
      max_eq_left (hAy.trans hsq.le)]
  have hR : ‖(R : ℚ_[p])‖ ≤ 1 := R.property
  rw [← hE, hn, norm_pow] at hR
  nlinarith

private theorem square_dvd_disc_of_singular_affine_point_mod
    {R : Type*} [CommRing R] (W : WeierstrassCurve R) (q x y : R)
    (hcurve : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
      x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    (hy : q ∣ 2 * y + W.a₁ * x + W.a₃)
    (hx : q ∣ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) :
    q ^ 2 ∣ W.Δ := by
  rcases hy with ⟨u, hu⟩
  rcases hx with ⟨v, hv⟩
  have ha₆ : W.a₆ = y ^ 2 + W.a₁ * x * y + W.a₃ * y -
      x ^ 3 - W.a₂ * x ^ 2 - W.a₄ * x := by
    linear_combination -hcurve
  have ha₃ : W.a₃ = q * u - 2 * y - W.a₁ * x := by
    linear_combination hu
  have ha₄ : W.a₄ = W.a₁ * y - 3 * x ^ 2 - 2 * W.a₂ * x - q * v := by
    linear_combination -hv
  refine ⟨-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 2 *
      ((W.a₂ + 3 * x) * u ^ 2 + W.a₁ * u * v - v ^ 2) -
      8 * q * (W.a₁ * u - 2 * v) ^ 3 - 27 * q ^ 2 * u ^ 4 +
      9 * q * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) *
        (W.a₁ * u - 2 * v) * u ^ 2, ?_⟩
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [ha₆, ha₃, ha₄]
  ring

theorem index_one_of_not_sq_dvd (W : WeierstrassCurve ℤ_[p])
    (hΔ : ¬ (p : ℤ_[p]) ^ 2 ∣ W.Δ) : localIndex W = 1 := by
  have hall : nonsingularPoints W = Set.univ := by
    apply Set.eq_univ_of_forall
    intro P x y h _ hs
    let X : ℤ_[p] := ⟨x, hs.1⟩
    let Y : ℤ_[p] := ⟨y, norm_y_le_one_of_equation W h.1 hs.1⟩
    have he : W.toAffine.Equation X Y :=
      (WeierstrassCurve.Affine.map_equation W
        (f := PadicInt.Coe.ringHom) Subtype.val_injective X Y).mp h.1
    exact hΔ (square_dvd_disc_of_singular_affine_point_mod W p X Y
      ((WeierstrassCurve.Affine.equation_iff X Y).mp he)
      ((PadicInt.norm_lt_one_iff_dvd _).mp hs.2.1)
      ((PadicInt.norm_lt_one_iff_dvd _).mp hs.2.2))
  simp [localIndex, hall]

abbrev BadIndexGoal : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W →
    ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ →
      SzpiroConjectureSharp.Corollaries.localIndex (W.baseChange ℤ_[p]) ≤
        W.Δ.natAbs.factorization p
end W1010
#print axioms W1010.index_le_of_representatives
#print axioms W1010.index_one_of_not_sq_dvd
#print axioms W1010.index_le_of_labels
```
