import Mathlib
import BombieriLangHeights
import SharpMordellConjecture
import BogomolovMiyaokaYau

/-!
# Genus-one discs, heights and Frey curves

The Weierstrass presentation uses coordinates with leading terms t⁻² and −t⁻³.
All local and adelic predicates are the archive declarations. The explicit curves share
this tangent normalization. The final Frey bound takes the diagonal conjecture as a hypothesis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
open scoped LaurentSeries PowerSeries BigOperators
open NumberField SharpMordellConjecture.Arithmetic.MilnorWood

namespace Wave10Certification
section CoordinateRing
open Polynomial
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {A : Subalgebra F F⸨X⸩}

private abbrev L {K : Type} [Field K] := algebraMap K K⸨X⸩

private theorem poly_order {K : Type} [Field K] (x : K⸨X⸩)
    (hx : x.order = -2) (p : K[X]) (hp : p ≠ 0) :
    (aeval x p).orderTop = ((-2 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  have hr : (aeval x (C p.leadingCoeff * X^p.natDegree)).orderTop =
      ((-2 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_mul, aeval_C, map_pow, aeval_X, HahnSeries.orderTop_mul,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.orderTop_single (leadingCoeff_ne_zero.mpr hp), WithTop.coe_zero, zero_add,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero _ hx'), HahnSeries.order_pow, hx]
    congr 1
    simp [mul_comm]
  have he := congrArg (aeval x) p.eraseLead_add_C_mul_X_pow
  rw [map_add] at he
  rw [← he]
  by_cases hz : p.eraseLead = 0
  · simpa [hz] using hr
  · have hi := poly_order x hx p.eraseLead hz
    have hd := p.lt_natDegree_of_mem_eraseLead_support (natDegree_mem_support_of_nonzero hz)
    rw [HahnSeries.orderTop_add_eq_right, hr]
    rw [hr, hi, WithTop.coe_lt_coe]
    omega
termination_by p.natDegree
decreasing_by exact p.lt_natDegree_of_mem_eraseLead_support (Polynomial.natDegree_mem_support_of_nonzero hz)

private theorem small_pole {K : Type} [Field K] (x y : K⸨X⸩)
    (hx : x.order = -2) (hy : y.order = -3) (p q : K[X]) (k : ℕ) (hk : k ≤ 3)
    (ho : (aeval x p + aeval x q*y).order = -(k : ℤ)) (hk' : 0 < k) :
    ∃ a b c : K, aeval x p + aeval x q*y = L a*x + L b + L c*y ∧ (k = 2 → c = 0) := by
  let f := aeval x p + aeval x q*y
  have hf : f ≠ 0 := by intro h; change f.order = _ at ho; simp [h] at ho; omega
  have ht : f.orderTop = ((-(k:ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]; exact_mod_cast ho
  have bounds : p.natDegree ≤ 1 ∧ (q = 0 ∨ (q.natDegree = 0 ∧ k = 3)) := by
    by_cases hq : q = 0
    · refine ⟨?_, Or.inl hq⟩
      by_cases hp : p = 0
      · simp [hp]
      · simp only [f,hq,map_zero,zero_mul,add_zero,poly_order x hx p hp,WithTop.coe_eq_coe] at ht
        omega
    · have hy' : y ≠ 0 := by rintro rfl; simp at hy
      have hqy : (aeval x q*y).orderTop = ((-2*(q.natDegree:ℤ)-3 : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul, poly_order x hx q hq,
          ← HahnSeries.order_eq_orderTop_of_ne_zero hy', hy, ← WithTop.coe_add]; rfl
      by_cases hp : p = 0
      · simp only [f,hp,map_zero,zero_add,hqy,WithTop.coe_eq_coe] at ht
        exact ⟨by simp [hp], Or.inr ⟨by omega,by omega⟩⟩
      · have hpo := poly_order x hx p hp
        change (aeval x p + aeval x q*y).orderTop = _ at ht
        by_cases hlt : -2*(p.natDegree:ℤ) < -2*(q.natDegree:ℤ)-3
        · rw [HahnSeries.orderTop_add_eq_left (by rw [hpo,hqy]; exact_mod_cast hlt),
            hpo,WithTop.coe_eq_coe] at ht
          omega
        · have hgt : -2*(q.natDegree:ℤ)-3 < -2*(p.natDegree:ℤ) := by omega
          rw [HahnSeries.orderTop_add_eq_right (by rw [hpo,hqy]; exact_mod_cast hgt),
            hqy,WithTop.coe_eq_coe] at ht
          exact ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
  obtain ⟨a,b,hab⟩ := exists_eq_X_add_C_of_natDegree_le_one bounds.1
  rcases bounds.2 with hq|⟨hd,hk₃⟩
  · exact ⟨a,b,0, by simp [hab,hq,L],by simp⟩
  · refine ⟨a,b,q.coeff 0,?_,by omega⟩
    conv_lhs => rw [hab,eq_C_of_natDegree_eq_zero hd]
    simp [L]

private theorem span_normal_form (x y : A) (ι : A →ₐ[F] E⸨X⸩)
    (hgen : ∀ f : A, ∃ p q : F[X], f = aeval x p + aeval x q * y)
    {f : E⸨X⸩} (hf : f ∈ Submodule.span E (Set.range ι)) :
    ∃ p q : E[X], f = aeval (ι x) p + aeval (ι x) q * ι y := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    obtain ⟨p,q,h⟩ := hgen a
    refine ⟨p.map (algebraMap F E),q.map (algebraMap F E),?_⟩
    rw [h,map_add,map_mul]
    have hc : (algebraMap E E⸨X⸩).comp (algebraMap F E) =
        ι.toRingHom.comp (algebraMap F A) := by
      apply RingHom.ext
      intro t
      change algebraMap E E⸨X⸩ (algebraMap F E t) = ι (algebraMap F A t)
      rw [ι.commutes,LaurentSeries.algebraMap_apply,HahnSeries.algebraMap_apply' ℤ,
          PowerSeries.algebraMap_apply,HahnSeries.ofPowerSeries_C]
    exact congrArg₂ (· + ·) (map_aeval_eq_aeval_map hc p x)
      (congrArg (· * ι y) (map_aeval_eq_aeval_map hc q x))
  | zero => exact ⟨0,0,by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p,q,rfl⟩ := hf
    obtain ⟨r,s,rfl⟩ := hg
    exact ⟨p+r,q+s,by simp only [map_add]; ring⟩
  | smul a f _ hf =>
    obtain ⟨p,q,rfl⟩ := hf
    exact ⟨C a*p,C a*q,by simp only [map_mul,aeval_C,LaurentSeries.algebraMap_apply,← HahnSeries.C_mul_eq_smul]; ring⟩

end CoordinateRing
section Coefficients
variable {E : Type} [Field E]
open PowerSeries

private theorem series_equation (W : WeierstrassCurve E) (f g : E⸨X⸩)
    (hf : f.order = -2) (hg : g.order = -3)
    (he : g^2 + algebraMap E _ W.a₁ * f*g + algebraMap E _ W.a₃*g =
      f^3 + algebraMap E _ W.a₂ * f^2 + algebraMap E _ W.a₄ * f + algebraMap E _ W.a₆) :
    let P := f.powerSeriesPart
    let Q := g.powerSeriesPart
    Q^2 + (C W.a₁ * (P*Q))*X^1 + (C W.a₃*Q)*X^3 =
      P^3 + (C W.a₂ * P^2)*X^2 + (C W.a₄*P)*X^4 + C W.a₆ * X^6 := by
  dsimp only
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  simp only [map_add,map_mul,map_pow,LaurentSeries.ofPowerSeries_powerSeriesPart,hf,hg,
    neg_neg,HahnSeries.ofPowerSeries_X,HahnSeries.ofPowerSeries_C]
  let t : E⸨X⸩ := HahnSeries.single 1 1
  have hpow (n : ℕ) : t^n = HahnSeries.single (n:ℤ) 1 := by
    simp [t,HahnSeries.single_pow]
  have h₂ : (HahnSeries.single (2:ℤ) (1:E)) = t^2 := (hpow 2).symm
  have h₃ : (HahnSeries.single (3:ℤ) (1:E)) = t^3 := (hpow 3).symm
  rw [h₂,h₃]
  change (t^3*g)^2 + _ + _ = _
  simp only [← LaurentSeries.algebraMap_apply]
  linear_combination t^6 * he

private theorem product_coeff (R S : E⟦X⟧) (n : ℕ) :
    coeff n (R*S) = ∑ i ∈ Finset.range (n+1), coeff i R * coeff (n-i) S := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem coefficient_rows (W : WeierstrassCurve E) (P Q : E⟦X⟧)
    (h : Q^2 + (C W.a₁ * (P*Q))*X^1 + (C W.a₃*Q)*X^3 =
      P^3 + (C W.a₂ * P^2)*X^2 + (C W.a₄*P)*X^4 + C W.a₆ * X^6) (n : ℕ) :
    coeff n (Q^2) + (if 1 ≤ n then W.a₁ * coeff (n-1) (P*Q) else 0) +
      (if 3 ≤ n then W.a₃ * coeff (n-3) Q else 0) =
    coeff n (P^3) + (if 2 ≤ n then W.a₂ * coeff (n-2) (P^2) else 0) +
      (if 4 ≤ n then W.a₄ * coeff (n-4) P else 0) + (if n=6 then W.a₆ else 0) := by
  have h' := congrArg (coeff n) h
  simp only [map_add] at h'
  rw [coeff_C_mul_X_pow] at h'
  simpa only [coeff_mul_X_pow',coeff_C_mul] using h'

end Coefficients
section Invariants
open PowerSeries
variable {E : Type} [Field E]

private theorem coefficients_of_equation (W : WeierstrassCurve E) (P Q : E⟦X⟧)
    (hP : coeff 0 P = 1) (hQ : coeff 0 Q = 1)
    (h : Q^2 + (C W.a₁ * (P*Q))*X^1 + (C W.a₃*Q)*X^3 =
      P^3 + (C W.a₂ * P^2)*X^2 + (C W.a₄*P)*X^4 + C W.a₆ * X^6) :
    W.a₁ = coeff 1 (P^3) - coeff 1 (Q^2) ∧
    W.a₂ = coeff 2 (Q^2) + W.a₁ * coeff 1 (P*Q) - coeff 2 (P^3) ∧
    W.a₃ = coeff 3 (P^3) + W.a₂ * coeff 1 (P^2) - coeff 3 (Q^2) - W.a₁ * coeff 2 (P*Q) ∧
    W.a₄ = coeff 4 (Q^2) + W.a₁ * coeff 3 (P*Q) + W.a₃ * coeff 1 Q -
      coeff 4 (P^3) - W.a₂ * coeff 2 (P^2) ∧
    W.a₆ = coeff 6 (Q^2) + W.a₁ * coeff 5 (P*Q) + W.a₃ * coeff 3 Q -
      coeff 6 (P^3) - W.a₂ * coeff 4 (P^2) - W.a₄ * coeff 2 P := by
  have hPQ : coeff 0 (P*Q) = 1 := by simp [product_coeff,hP,hQ]
  have hP₂ : coeff 0 (P^2) = 1 := by simp [pow_two,product_coeff,hP]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    first
    | (have he := coefficient_rows W P Q h 1; norm_num [hPQ] at he; linear_combination he)
    | (have he := coefficient_rows W P Q h 2; norm_num [hP₂] at he; linear_combination -he)
    | (have he := coefficient_rows W P Q h 3; norm_num [hQ] at he; linear_combination he)
    | (have he := coefficient_rows W P Q h 4; norm_num [hP] at he; linear_combination -he)
    | (have he := coefficient_rows W P Q h 6; norm_num at he; linear_combination -he)

/-- The monic Laurent coefficients determine the invariant without uniformization. -/
private theorem four_jet_identity (W : WeierstrassCurve E) (P Q : E⟦X⟧)
    (hP : coeff 0 P = 1) (hQ : coeff 0 Q = 1)
    (h : Q^2 + (C W.a₁ * (P*Q))*X^1 + (C W.a₃*Q)*X^3 =
      P^3 + (C W.a₂ * P^2)*X^2 + (C W.a₄*P)*X^4 + C W.a₆ * X^6) :
    W.c₄ = 144 * coeff 4 P - 96 * coeff 4 Q +
      (4*coeff 2 Q + 3*(coeff 1 P)^2 - 4*coeff 1 Q*coeff 1 P)^2 +
      24*coeff 3 P*(4*coeff 1 Q-3*coeff 1 P) := by
  obtain ⟨h1,h2,h3,h4,_⟩ := coefficients_of_equation W P Q hP hQ h
  rw [WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄,h4,h3,h2,h1]
  simp only [pow_succ,pow_zero,one_mul,product_coeff,Finset.sum_range_succ,
    Finset.sum_range_zero,Nat.reduceSub,Nat.reduceAdd,hP,hQ]
  ring

private theorem integral_invariants (O : Subring E) (W : WeierstrassCurve E) (P Q : E⟦X⟧)
    (hP : coeff 0 P = 1) (hQ : coeff 0 Q = 1)
    (p : ∀ n, coeff n P ∈ O) (q : ∀ n, coeff n Q ∈ O)
    (h : Q^2 + (C W.a₁ * (P*Q))*X^1 + (C W.a₃*Q)*X^3 =
      P^3 + (C W.a₂ * P^2)*X^2 + (C W.a₄*P)*X^4 + C W.a₆ * X^6) : W.c₄ ∈ O ∧ W.Δ ∈ O := by
  have mulClosed {U V : E⟦X⟧} (u : ∀ n, coeff n U ∈ O) (v : ∀ n, coeff n V ∈ O)
      (n : ℕ) : coeff n (U*V) ∈ O := by
    rw [coeff_mul]
    exact O.sum_mem (fun i _ => O.mul_mem (u i.1) (v i.2))
  have pp (n : ℕ) : coeff n (P^2) ∈ O := by simpa [pow_two] using mulClosed p p n
  have qq (n : ℕ) : coeff n (Q^2) ∈ O := by simpa [pow_two] using mulClosed q q n
  have ppp (n : ℕ) : coeff n (P^3) ∈ O := by simpa [pow_succ] using mulClosed pp p n
  have pq := mulClosed p q
  obtain ⟨h1,h2,h3,h4,h6⟩ := coefficients_of_equation W P Q hP hQ h
  have a1 : W.a₁ ∈ O := h1 ▸ O.sub_mem (ppp 1) (qq 1)
  have a2 : W.a₂ ∈ O := h2 ▸ O.sub_mem (O.add_mem (qq 2) (O.mul_mem a1 (pq 1))) (ppp 2)
  have a3 : W.a₃ ∈ O := by
    rw [h3]; exact O.sub_mem (O.sub_mem (O.add_mem (ppp 3) (O.mul_mem a2 (pp 1))) (qq 3)) (O.mul_mem a1 (pq 2))
  have a4 : W.a₄ ∈ O := by
    rw [h4]; exact O.sub_mem (O.sub_mem (O.add_mem (O.add_mem (qq 4) (O.mul_mem a1 (pq 3)))
      (O.mul_mem a3 (q 1))) (ppp 4)) (O.mul_mem a2 (pp 2))
  have a6 : W.a₆ ∈ O := by
    rw [h6]; exact O.sub_mem (O.sub_mem (O.sub_mem (O.add_mem (O.add_mem (qq 6) (O.mul_mem a1 (pq 5)))
      (O.mul_mem a3 (q 3))) (ppp 6)) (O.mul_mem a2 (pp 4))) (O.mul_mem a4 (p 2))
  let W₀ : WeierstrassCurve O := ⟨⟨_,a1⟩,⟨_,a2⟩,⟨_,a3⟩,⟨_,a4⟩,⟨_,a6⟩⟩
  have he : W₀.map O.subtype = W := rfl
  rw [← he,WeierstrassCurve.map_c₄,WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.property,W₀.Δ.property⟩

end Invariants
section Discs
open Polynomial
variable {F E : Type} [Field F] [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}

private theorem change_point {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : WeierstrassCurve.VariableChange K) (x y : K)
    (h : (C • W).toAffine.Equation x y) :
    W.toAffine.Equation (C.u^2*x+C.r) (C.u^3*y+C.u^2*C.s*x+C.t) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
  simp only [WeierstrassCurve.variableChange_a₁,WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃,WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆,Units.val_inv_eq_inv_val] at h
  linear_combination (norm := (field_simp; ring)) (C.u:K)^6*h

private theorem scaled_coeff (r : E) (z : E⸨X⸩) (i : ℤ) :
    (L r * z).coeff i = r*z.coeff i := by
  rw [LaurentSeries.algebraMap_apply,HahnSeries.C_mul_eq_smul]; rfl

private theorem const_coeff (r : E) (i : ℤ) (hi : i ≠ 0) : (L r).coeff i = 0 := by
  simp [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,hi]

private theorem change_chart (W : WeierstrassCurve F) (x y : A)
    (hW : (W.map (algebraMap F A)).toAffine.Equation x y)
    (hgen : ∀ a : A, ∃ p q : F[X], a = aeval x p + aeval x q*y)
    (hx : x.val.order = -2 ∧ x.val.leadingCoeff = 1)
    (hy : y.val.order = -3 ∧ y.val.leadingCoeff = -1)
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E} (hd : IsDisc 1 v ι μ) :
    ∃ (V : WeierstrassCurve E) (f g : E⸨X⸩),
      V.c₄ = μ^4 * algebraMap F E W.c₄ ∧ V.Δ = μ^12 * algebraMap F E W.Δ ∧
      (V.map L).toAffine.Equation f g ∧
      (f.order = -2 ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1) ∧
      (g.order = -3 ∧ g.leadingCoeff = 1 ∧ ∀ n, v (g.coeff n) ≤ 1) ∧
      (∀ i : ℤ, i ≠ 0 → (ι x).coeff i = 0 → f.coeff i = 0) ∧
      (∀ i : ℤ, i ≠ 0 → (ι x).coeff i = 0 → (ι y).coeff i = 0 → g.coeff i = 0) := by
  have hX := hd.2.1 x
  have hY := hd.2.1 y
  rw [hx.1,hx.2,map_one,mul_one] at hX
  rw [hy.1,hy.2,map_neg,map_one,mul_neg_one] at hY
  obtain ⟨f,hf,hfo,hfl,hfb⟩ := hd.2.2 2 (by decide)
  obtain ⟨g,hg,hgo,hgl,hgb⟩ := hd.2.2 3 (by decide)
  norm_num at hfo hgo
  obtain ⟨p,q,hpq⟩ := span_normal_form x y ι hgen hf
  obtain ⟨a,b,c,hf',hc⟩ := small_pole (ι x) (ι y) hX.1 hY.1 p q 2 (by decide)
    (hpq ▸ hfo) (by decide)
  have hf₁ : f = L a*(ι x) + L b := by simpa [hc rfl] using hpq.trans hf'
  obtain ⟨p',q',hpq'⟩ := span_normal_form x y ι hgen hg
  obtain ⟨e,d,l,hg',_⟩ := small_pole (ι x) (ι y) hX.1 hY.1 p' q' 3 (by decide)
    (hpq' ▸ hgo) (by decide)
  have hg₁ := hpq'.trans hg'
  have xf : (ι x).coeff (-2) = μ^(-2:ℤ) := by simpa only [HahnSeries.leadingCoeff_eq,hX.1] using hX.2
  have yf : (ι y).coeff (-3) = -(μ^(-3:ℤ)) := by simpa only [HahnSeries.leadingCoeff_eq,hY.1] using hY.2
  have xlow : (ι x).coeff (-3) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order (hX.1 ▸ (by decide : (-3:ℤ)< -2))
  have fc : f.coeff (-2) = 1 := by rw [← hfo,← HahnSeries.leadingCoeff_eq,hfl]
  have gc : g.coeff (-3) = 1 := by rw [← hgo,← HahnSeries.leadingCoeff_eq,hgl]
  have eqf := congrArg (fun t : E⸨X⸩ => t.coeff (-2)) hf₁
  have eqg := congrArg (fun t : E⸨X⸩ => t.coeff (-3)) hg₁
  change f.coeff (-2) = _ at eqf
  change g.coeff (-3) = _ at eqg
  simp only [fc,HahnSeries.coeff_add,scaled_coeff,xf,const_coeff _ _ (by decide : (-2:ℤ) ≠ 0),add_zero] at eqf
  simp only [gc,HahnSeries.coeff_add,scaled_coeff,yf,xlow,mul_zero,
    const_coeff _ _ (by decide : (-3:ℤ) ≠ 0),zero_add] at eqg
  norm_num at eqf eqg
  have ha : a = μ^2 := by field_simp [hd.1] at eqf; linear_combination -eqf
  have hl : l = (-μ)^3 := by field_simp [hd.1] at eqg; linear_combination eqg
  let D : WeierstrassCurve.VariableChange E := ⟨Units.mk0 (-μ) (neg_ne_zero.mpr hd.1),b,e/(-μ)^2,d⟩
  let V := D⁻¹ • W.map (algebraMap F E)
  have hv : D • V = W.map (algebraMap F E) := smul_inv_smul D _
  refine ⟨V,f,g,?_,?_,?_,⟨hfo,hfl,hfb⟩,⟨hgo,hgl,hgb⟩,?_,?_⟩
  · rw [show V.c₄ = _ from WeierstrassCurve.variableChange_c₄ ..,WeierstrassCurve.map_c₄]
    simp [D,WeierstrassCurve.VariableChange.inv_def]; left; ring
  · rw [show V.Δ = _ from WeierstrassCurve.variableChange_Δ ..,WeierstrassCurve.map_Δ]
    simp [D,WeierstrassCurve.VariableChange.inv_def]; left; ring
  · have he : ((W.map (algebraMap F E)).map L).toAffine.Equation (ι x) (ι y) := by
      have hc' : L.comp (algebraMap F E) = ι.toRingHom.comp (algebraMap F A) := by
        apply RingHom.ext
        intro t
        change algebraMap E E⸨X⸩ (algebraMap F E t) = ι (algebraMap F A t)
        rw [ι.commutes,LaurentSeries.algebraMap_apply,HahnSeries.algebraMap_apply' ℤ,
          PowerSeries.algebraMap_apply,HahnSeries.ofPowerSeries_C]
      rw [WeierstrassCurve.map_map,hc',← WeierstrassCurve.map_map]
      exact hW.map ι.toRingHom
    rw [← hv,← WeierstrassCurve.map_variableChange] at he
    have hh := change_point (V.map L) (D.map L) (ι x) (ι y) he
    have hf₂ : f = (D.map L).u^2*ι x + (D.map L).r := by
      rw [hf₁,ha]; simp [D,WeierstrassCurve.VariableChange.map,L]
    have hg₂ : g = (D.map L).u^3*ι y + (D.map L).u^2*(D.map L).s*ι x + (D.map L).t := by
      rw [hg₁,hl]
      simp [D,WeierstrassCurve.VariableChange.map,L,map_div₀]
      field_simp [hd.1]
      ring
    rw [hf₂,hg₂]; exact hh
  · intro i hi xi
    simp [hf₁,HahnSeries.coeff_add,scaled_coeff,const_coeff _ i hi,xi]
  · intro i hi xi yi
    simp [hg₁,HahnSeries.coeff_add,scaled_coeff,const_coeff _ i hi,xi,yi]

end Discs
/-- Substitution of a nonzero scalar multiple of the parameter in a Laurent expansion. -/
def scaleParameter {K : Type} [Field K] (u : Kˣ) (f : K⸨X⸩) : K⸨X⸩ where
  coeff n := (u:K)^n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn hn' => hn (by simp [hn'])

private theorem fourth_symmetry_zeros {K : Type} [Field K] [CharZero K] (U V : K⸨X⸩)
    (u : Kˣ) (hu : (u:K)^2 = -1) (r s t : K)
    (hsx : scaleParameter u U = -U+algebraMap K _ r)
    (hsy : scaleParameter u V = algebraMap K _ (u:K)*V+algebraMap K _ s*U+algebraMap K _ t) :
    U.coeff (-1) = 0 ∧ U.coeff 1 = 0 ∧ V.coeff (-1) = 0 := by
  have hi : (u:K)⁻¹ = -(u:K) := by
    apply mul_left_cancel₀ u.ne_zero
    rw [mul_inv_cancel₀ u.ne_zero,mul_neg,←pow_two,hu,neg_neg]
  have hp : (u:K) ≠ 1 := by intro e; rw [e] at hu; norm_num at hu
  have hm : (u:K) ≠ -1 := by intro e; rw [e] at hu; norm_num at hu
  have hxi (n : ℤ) (hn : n ≠ 0) (hz : (u:K)^n ≠ -1) : U.coeff n = 0 := by
    have e := congrArg (fun f : K⸨X⸩ => f.coeff n) hsx
    change (u:K)^n * U.coeff n = _ at e
    rw [HahnSeries.coeff_add,HahnSeries.coeff_neg,const_coeff _ n hn,add_zero] at e
    apply (mul_eq_zero.mp (show ((u:K)^n-(-1))*U.coeff n=0 by linear_combination e)).resolve_left
    exact sub_ne_zero.mpr hz
  have h₁ := hxi (-1) (by decide) (by simpa [hi] using hp)
  have h₃ := hxi 1 (by decide) (by simpa using hm)
  refine ⟨h₁,h₃,?_⟩
  have e := congrArg (fun f : K⸨X⸩ => f.coeff (-1)) hsy
  change (u:K)^(-1:ℤ) * V.coeff (-1) = _ at e
  simp only [HahnSeries.coeff_add,scaled_coeff,const_coeff _ _ (by decide : (-1:ℤ)≠0),
    add_zero,h₁,mul_zero,zpow_neg_one,hi] at e
  have z : (u:K)*V.coeff (-1) = 0 := by linear_combination -e/2
  exact (mul_eq_zero.mp z).resolve_left u.ne_zero

section Estimates
open Polynomial

private theorem abs_four_jets {K : Type} [Field K] [NumberField K] (v : InfinitePlace K)
    (a b c d u w : K) (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (hd : v d ≤ 1) (hu : v u ≤ 1) (hw : v w ≤ 1) :
    let H := 144*d - 96*w + (4*b+3*a^2-4*u*a)^2 + 24*c*(4*u-3*a)
    v.1 H ≤ 529 ∧ (a = 0 → c = 0 → v.1 H ≤ 256) ∧ (a = 0 → c = 0 → b = 0 → v.1 H ≤ 240) := by
  dsimp only
  have tri := v.1.add_le
  have sub := v.1.sub_le_add
  have natv (n : ℕ) : v.1 (n : K) = n := v.map_natCast n
  have v3 : v.1 (3:K) = 3 := natv 3
  have v4 : v.1 (4:K) = 4 := natv 4
  have v24 : v.1 (24:K) = 24 := natv 24
  have v96 : v.1 (96:K) = 96 := natv 96
  have v144 : v.1 (144:K) = 144 := natv 144
  change v.1 _ ≤ _ at ha hb hc hd hu hw
  have base : v.1 (144*d-96*w) ≤ 240 := by
    apply (sub ..).trans
    simp only [map_mul,v144,v96]
    linarith
  have inner : v.1 (4*b+3*a^2-4*u*a) ≤ 11 := by
    apply (sub ..).trans
    apply (add_le_add_left (tri ..) _).trans
    simp only [map_mul,map_pow,v3,v4]
    nlinarith [sq_nonneg (v.1 a),pow_le_one₀ (v.1.nonneg a) ha (n:=2),
      (mul_le_mul_of_nonneg_right hu (v.1.nonneg a)).trans (by simpa using ha)]
  have tail : v.1 (4*u-3*a) ≤ 7 := by
    apply (sub ..).trans
    simp only [map_mul,v4,v3]; linarith
  refine ⟨?_,?_,?_⟩
  · apply (tri ..).trans
    apply (add_le_add_left (tri ..) _).trans
    simp only [map_pow,map_mul,v24]
    calc
      v.1 (144*d-96*w) + v.1 (4*b+3*a^2-4*u*a)^2 + 24*v.1 c*v.1 (4*u-3*a) ≤ 240+11^2+24*1*7 := by gcongr
      _ = 529 := by norm_num
  · rintro rfl rfl
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,sub_zero,zero_mul]
    apply (tri ..).trans
    simp only [map_pow,map_mul,v4]
    calc
      v.1 (144*d-96*w) + (4*v.1 b)^2 ≤ 240+(4*1)^2 := by gcongr
      _ = 256 := by norm_num
  · rintro rfl rfl rfl
    simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,sub_zero,zero_mul] using base

variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField E]
variable {A : Subalgebra F F⸨X⸩} (W : WeierstrassCurve F) (x y : A)
    (hW : (W.map (algebraMap F A)).toAffine.Equation x y)
    (hgen : ∀ a : A, ∃ p q : F[X], a = aeval x p + aeval x q*y)
    (hx : x.val.order = -2 ∧ x.val.leadingCoeff = 1)
    (hy : y.val.order = -3 ∧ y.val.leadingCoeff = -1)

include hW hgen hx hy

/-- At any finite place, the monic order-two and order-three archive witnesses give an integral model. -/
theorem finite_disc_invariants (v : FinitePlace E) {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsDisc 1 v.1 ι μ) :
    v (μ^4 * algebraMap F E W.c₄) ≤ 1 ∧ v (μ^12 * algebraMap F E W.Δ) ≤ 1 := by
  obtain ⟨V,f,g,hc,hD,eq,⟨hf,lf,bf⟩,⟨hg,lg,bg⟩,fx,gy⟩ := change_chart W x y hW hgen hx hy h
  let O : Subring E := {
    carrier := {a | v a ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := fun {a b} ha hb => (v.add_le a b).trans (max_le ha hb)
    neg_mem' := fun {a} ha => by simpa using ha
    mul_mem' := fun {a b} ha hb => by
      change v (a*b) ≤ 1
      rw [map_mul]; exact (mul_le_mul_of_nonneg_right ha (v.1.nonneg b)).trans (by rw [one_mul]; exact hb) }
  rw [← hc,← hD]
  change V.c₄ ∈ O ∧ V.Δ ∈ O
  apply integral_invariants O V f.powerSeriesPart g.powerSeriesPart
  · simpa [LaurentSeries.powerSeriesPart_coeff,← HahnSeries.leadingCoeff_eq] using lf
  · simpa [LaurentSeries.powerSeriesPart_coeff,← HahnSeries.leadingCoeff_eq] using lg
  · intro n; change v (PowerSeries.coeff n f.powerSeriesPart) ≤ 1
    rw [LaurentSeries.powerSeriesPart_coeff]; exact bf _
  · intro n; change v (PowerSeries.coeff n g.powerSeriesPart) ≤ 1
    rw [LaurentSeries.powerSeriesPart_coeff]; exact bg _
  · exact series_equation V f g hf hg (((V.map L).toAffine.equation_iff f g).mp eq)

/-- At an infinite place the universal constant is 529. -/
theorem infinite_disc_bounds (v : InfinitePlace E) {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsDisc 1 v.1 ι μ) :
    let D := v μ ^ 4 * v (algebraMap F E W.c₄)
    D ≤ 529 ∧ ((ι x).coeff (-1) = 0 → (ι x).coeff 1 = 0 → D ≤ 256) ∧
    ((ι x).coeff (-1) = 0 → (ι x).coeff 1 = 0 → (ι y).coeff (-1) = 0 → D ≤ 240) := by
  dsimp only
  obtain ⟨V,f,g,hc,_,eq,⟨hf,lf,bf⟩,⟨hg,lg,bg⟩,fx,gy⟩ := change_chart W x y hW hgen hx hy h
  let P := f.powerSeriesPart
  let Q := g.powerSeriesPart
  have p : PowerSeries.coeff 0 P = 1 := by
    simpa [P,LaurentSeries.powerSeriesPart_coeff,← HahnSeries.leadingCoeff_eq] using lf
  have q : PowerSeries.coeff 0 Q = 1 := by
    simpa [Q,LaurentSeries.powerSeriesPart_coeff,← HahnSeries.leadingCoeff_eq] using lg
  have H := four_jet_identity V P Q p q
    (series_equation V f g hf hg (((V.map L).toAffine.equation_iff f g).mp eq))
  have bp (n : ℕ) : v.1 (PowerSeries.coeff n P) ≤ 1 := by
    rw [show P = f.powerSeriesPart from rfl,LaurentSeries.powerSeriesPart_coeff]; exact bf _
  have bq (n : ℕ) : v.1 (PowerSeries.coeff n Q) ≤ 1 := by
    rw [show Q = g.powerSeriesPart from rfl,LaurentSeries.powerSeriesPart_coeff]; exact bg _
  have b := abs_four_jets v _ _ _ _ _ _ (bp 1) (bq 2) (bp 3) (bp 4) (bq 1) (bq 4)
  rw [← map_pow,← map_mul,← hc,H]
  have pp (n : ℕ) : PowerSeries.coeff n P = f.coeff (-2+(n:ℤ)) := by
    rw [show P = f.powerSeriesPart from rfl,LaurentSeries.powerSeriesPart_coeff,hf]
  have qq (n : ℕ) : PowerSeries.coeff n Q = g.coeff (-3+(n:ℤ)) := by
    rw [show Q = g.powerSeriesPart from rfl,LaurentSeries.powerSeriesPart_coeff,hg]
  refine ⟨b.1,?_,?_⟩
  · intro h₁ h₃
    apply b.2.1 <;> rw [pp] <;> norm_num
    · exact fx _ (by decide) h₁
    · exact fx _ (by decide) h₃
  · intro h₁ h₃ h₂
    apply b.2.2
    · rw [pp]; exact fx _ (by decide) h₁
    · rw [pp]; exact fx _ (by decide) h₃
    · rw [qq]; exact gy _ (by decide) h₁ h₂

/-- Inversion fixes the Weierstrass x-coordinate. Commutation with T ↦ −T gives 256. -/
theorem involution_disc_bound (v : InfinitePlace E) {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsDisc 1 v.1 ι μ) (hs : scaleParameter (-1) (ι x) = ι x) :
    v μ ^ 4 * v (algebraMap F E W.c₄) ≤ 256 := by
  apply (infinite_disc_bounds W x y hW hgen hx hy v h).2.1
  · have e := congrArg (fun f : E⸨X⸩ => f.coeff (-1)) hs
    change ((-1:E)^(-1:ℤ))*(ι x).coeff (-1) = _ at e
    norm_num at e
    linear_combination -e/2
  · have e := congrArg (fun f : E⸨X⸩ => f.coeff 1) hs
    change ((-1:E)^(1:ℤ))*(ι x).coeff 1 = _ at e
    norm_num at e
    linear_combination -e/2

/-- Commutation with a fourth-root rotation in general Weierstrass coordinates gives 240.
The translation and shear terms allow changes of origin in the affine coordinates. -/
theorem order_four_disc_bound (v : InfinitePlace E) {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsDisc 1 v.1 ι μ) (u : Eˣ) (hu : (u:E)^2 = -1) (r s t : E)
    (hsx : scaleParameter u (ι x) = -(ι x)+algebraMap E _ r)
    (hsy : scaleParameter u (ι y) = algebraMap E _ (u:E)*(ι y)+algebraMap E _ s*(ι x)+algebraMap E _ t) :
    v μ ^ 4 * v (algebraMap F E W.c₄) ≤ 240 := by
  obtain ⟨h₁,h₂,h₃⟩ := fourth_symmetry_zeros _ _ u hu r s t hsx hsy
  exact (infinite_disc_bounds W x y hW hgen hx hy v h).2.2 h₁ h₂ h₃

/-- Equivariance may be tested after the chosen embedding into the complex numbers,
including when the field of the original real disc contains no fourth root of unity of order four. -/
theorem complex_order_four_disc_bound (v : InfinitePlace E) {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsDisc 1 v.1 ι μ) (u : ℂˣ) (hu : (u:ℂ)^2 = -1) (r s t : ℂ)
    (hsx : scaleParameter u ((ι x).map v.embedding) = -((ι x).map v.embedding)+algebraMap ℂ _ r)
    (hsy : scaleParameter u ((ι y).map v.embedding) =
      algebraMap ℂ _ (u:ℂ)*((ι y).map v.embedding)+algebraMap ℂ _ s*((ι x).map v.embedding)+algebraMap ℂ _ t) :
    v μ ^ 4 * v (algebraMap F E W.c₄) ≤ 240 := by
  obtain ⟨h₁,h₂,h₃⟩ := fourth_symmetry_zeros _ _ u hu r s t hsx hsy
  exact (infinite_disc_bounds W x y hW hgen hx hy v h).2.2
    ((map_eq_zero v.embedding).mp h₁) ((map_eq_zero v.embedding).mp h₂) ((map_eq_zero v.embedding).mp h₃)

end Estimates
section Adelic
open Polynomial

private theorem finite_gcd {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (r : K) (c d : ℤ) (hc : v (r^4*(c:K)) ≤ 1) (hd : v (r^12*(d:K)) ≤ 1) :
    v (r^12 * (Int.gcd (c^3) d : K)) ≤ 1 := by
  let a := Int.gcdA (c^3) d
  let b := Int.gcdB (c^3) d
  have hab : (Int.gcd (c^3) d : K) = (c:K)^3*(a:K)+(d:K)*(b:K) := by
    dsimp only [a,b]
    exact_mod_cast Int.gcd_eq_gcd_ab (c^(3:ℕ)) d
  have vi (n : ℤ) : v (n:K) ≤ 1 :=
    (show IsNonarchimedean v.1 from v.add_le).apply_intCast_le_one
      (by simp) (map_one v.1) (fun z => map_neg_eq_map v.1 z)
  rw [hab,show r^12*((c:K)^3*(a:K)+(d:K)*(b:K)) =
    (r^4*(c:K))^3*(a:K)+(r^12*(d:K))*(b:K) by ring]
  apply (v.add_le ..).trans
  apply max_le
  · rw [map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (v.1.nonneg _) hc) (v.1.nonneg _)).trans
      (by rw [one_mul]; exact vi a)
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hd (v.1.nonneg _)).trans (by rw [one_mul]; exact vi b)

private theorem finite_logs {K : Type} [Field K] [NumberField K] (G : ℕ) (hG : 0 < G) :
    (∑ᶠ v : FinitePlace K, Real.log (v (G:K))) =
      -(Module.finrank ℚ K:ℝ)*Real.log G := by
  have hn : (G:K) ≠ 0 := by exact_mod_cast hG.ne'
  have pf := NumberField.prod_abs_eq_one hn
  have nz := pf.trans_ne one_ne_zero
  have h := congrArg Real.log pf
  rw [Real.log_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
    Real.log_prod (f:=fun v : InfinitePlace K => (v (G:K))^v.mult)
      (fun i _ => pow_ne_zero _ ((map_ne_zero i.1).mpr hn)),
    Real.log_finprod (fun (v : FinitePlace K) => FinitePlace.pos_iff.mpr hn),Real.log_one] at h
  simp only [Real.log_pow,InfinitePlace.map_natCast,← Finset.sum_mul,
    ← Nat.cast_sum,InfinitePlace.sum_mult_eq] at h
  linarith

private theorem adelic_log_bound {K : Type} [Field K] [NumberField K] (c : ℤ) (hc : c ≠ 0)
    (G : ℕ) (hG : 0 < G) (μ : InfinitePlace K → K) (ν : FinitePlace K → K)
    (hm : ∀ v, μ v ≠ 0) (hn : ∀ v, ν v ≠ 0)
    (hf : {v : FinitePlace K | v (ν v) ≠ 1}.Finite)
    (hi : ∀ v : InfinitePlace K, v (μ v)^4 * v (c:K) ≤ 529)
    (hfin : ∀ v : FinitePlace K, v ((ν v)^12*(G:K)) ≤ 1) :
    12*(∑ v : InfinitePlace K, v.mult*Real.log (v (μ v)) +
      ∑ᶠ v : FinitePlace K, Real.log (v (ν v))) ≤
      (Module.finrank ℚ K:ℝ)*(3*Real.log 529-3*Real.log |(c:ℝ)|+Real.log G) := by
  have ha (v : InfinitePlace K) : 4*Real.log (v (μ v)) ≤ Real.log 529 - Real.log |(c:ℝ)| := by
    have hpos := v.1.pos (hm v)
    have hcv : v (c:K) = |(c:ℝ)| := by rw [v.map_intCast,Int.norm_eq_abs]
    have cp : 0 < |(c:ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
    have h := hi v
    rw [hcv] at h
    have hh := Real.log_le_log (mul_pos (pow_pos hpos _) cp) h
    rw [Real.log_mul (pow_ne_zero _ hpos.ne') cp.ne',Real.log_pow] at hh
    change 4*Real.log (v (μ v)) + Real.log |(c:ℝ)| ≤ Real.log 529 at hh
    linarith only [hh]
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun (v : InfinitePlace K) _ =>
    mul_le_mul_of_nonneg_left (ha v) (Nat.cast_nonneg v.mult : (0:ℝ) ≤ v.mult))
  simp only [show ∀ v : InfinitePlace K, (v.mult:ℝ)*(4*Real.log (v (μ v))) =
    4*(v.mult*Real.log (v (μ v))) from fun _ => by ring,← Finset.mul_sum,
    ← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq] at ht
  have gne : (G:K) ≠ 0 := by exact_mod_cast hG.ne'
  have h₁ : Function.HasFiniteSupport (fun v : FinitePlace K => Real.log (v (ν v))) :=
    hf.subset (by intro i hi' h; exact hi' (by simp [h]))
  have h₂ : Function.HasFiniteSupport (fun v : FinitePlace K => Real.log (v (G:K))) :=
    (FinitePlace.hasFiniteMulSupport gne).subset (by intro i hi' h; exact hi' (by simp [h]))
  have hp (v : FinitePlace K) : 12*Real.log (v (ν v)) ≤ -Real.log (v (G:K)) := by
    have nz := (mul_ne_zero (pow_ne_zero 12 (hn v)) gne)
    have hh := Real.log_le_log (v.1.pos nz) (hfin v)
    rw [map_mul,map_pow,Real.log_mul (pow_ne_zero _ (v.1.pos (hn v)).ne') (v.1.pos gne).ne',
      Real.log_pow,Real.log_one] at hh
    change 12*Real.log (v (ν v)) + Real.log (v (G:K)) ≤ 0 at hh
    linarith only [hh]
  have hsum := finsum_le_finsum (f:=fun v : FinitePlace K => 12*Real.log (v (ν v)))
    (g:=fun v => -Real.log (v (G:K))) (h₁.mul_right (fun _ => 12)) h₂.neg hp
  rw [← mul_finsum,finsum_neg_distrib,finite_logs G hG] at hsum
  linarith

end Adelic
section Rational
open Polynomial
variable {A : Subalgebra ℚ ℚ⸨X⸩} (W : WeierstrassCurve ℚ) (x y : A)
    (hW : (W.map (algebraMap ℚ A)).toAffine.Equation x y)
    (hgen : ∀ a : A, ∃ p q : ℚ[X], a = aeval x p + aeval x q*y)
    (hx : x.val.order = -2 ∧ x.val.leadingCoeff = 1)
    (hy : y.val.order = -3 ∧ y.val.leadingCoeff = -1)

include hW hgen hx hy

/-- The product formula applies over the very number field chosen by the HeightLe witness. -/
theorem height_gcd_lower (c d : ℤ) (hc : c ≠ 0) (hC : W.c₄ = c) (hD : W.Δ = d)
    {h : ℝ} (H : HeightLe 1 A h) :
    3*Real.log |(c:ℝ)| ≤ 12*h + Real.log (Int.gcd (c^3) d) + 3*Real.log 529 := by
  obtain ⟨K,_,_,alg,μ,ν,hμ,hν,hf,hh⟩ := H
  obtain rfl : alg = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  have inf (v : InfinitePlace K) : v (μ v)^4*v (c:K) ≤ 529 := by
    obtain ⟨ι,hi⟩ := hμ v
    simpa only [hC,map_intCast] using (infinite_disc_bounds W x y hW hgen hx hy v hi).1
  have fin (v : FinitePlace K) : v ((ν v)^12*(Int.gcd (c^3) d : K)) ≤ 1 := by
    obtain ⟨ι,hi⟩ := hν v
    have ht := finite_disc_invariants W x y hW hgen hx hy v hi
    simp only [hC,hD,map_intCast] at ht
    exact finite_gcd v _ c d ht.1 ht.2
  have hG := Int.gcd_pos_of_ne_zero_left d (pow_ne_zero 3 hc)
  have H := adelic_log_bound c hc _ hG μ ν (fun v => (hμ v).choose_spec.1)
    (fun v => (hν v).choose_spec.1) hf inf fin
  have rank : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  apply le_of_not_gt
  intro contra
  have contr := mul_lt_mul_of_pos_left contra rank
  linarith only [H,hh,contr]

/-- The diagonal at g = s = 1 applies directly to the archive's pointed curve and good places. -/
theorem diagonal_c4 (hd : PointHeightDiagonal) (S : Finset (FinitePlace ℚ))
    (hp : IsPointedCurve 1 A) (hg : ∀ v ∉ S, GoodReduction 1 A v.1)
    (c d : ℤ) (hc : c ≠ 0) (hC : W.c₄ = c) (hD : W.Δ = d) :
    3*Real.log |(c:ℝ)| ≤ 18*primeSum (S : Set (FinitePlace ℚ)) +
      Real.log (Int.gcd (c^3) d) + 12*(nestedBound 22 1:ℝ) + 3*Real.log 529 := by
  have H := hd.2 1 1 (by decide) le_rfl ℚ (by simp) A S hp hg
  have ht := height_gcd_lower W x y hW hgen hx hy c d hc hC hD H
  have hdisc := NumberField.rootDiscr_rat
  rw [NumberField.rootDiscr_def,Module.finrank_self] at hdisc
  have hD₁ : |(NumberField.discr ℚ : ℝ)| = 1 := by
    simpa only [Nat.cast_one,inv_one,Real.rpow_one,Int.cast_abs] using hdisc
  rw [hD₁,Real.log_one,add_zero] at ht
  norm_num only [Nat.cast_one] at ht
  linarith only [ht]
end Rational
section RationalPlaces
open NumberField
private theorem rat_mk_maximal (v : FinitePlace ℚ) :
    FinitePlace.mk v.maximalIdeal = v := by
  exact (FinitePlace.equivHeightOneSpectrum (K := ℚ)).symm_apply_apply v

private theorem rat_finite_eval (v : FinitePlace ℚ) (q : ℚ) :
    v q = ‖FinitePlace.embedding v.maximalIdeal q‖ := by
  calc
    v q = (FinitePlace.mk v.maximalIdeal) q := by rw [rat_mk_maximal]
    _ = _ := FinitePlace.mk_apply v.maximalIdeal q

private theorem rat_integral_cast (z : ℤ) :
    (algebraMap (𝓞 ℚ) ℚ) (Rat.ringOfIntegersEquiv.symm z) = (z : ℚ) := by
  rw [← Rat.ringOfIntegersEquiv_apply_coe, RingEquiv.apply_symm_apply]

private theorem rat_finite_lt_int (v : FinitePlace ℚ) (z : ℤ) :
    v (z : ℚ) < 1 ↔ Rat.ringOfIntegersEquiv.symm z ∈ v.maximalIdeal.asIdeal := by
  have H := FinitePlace.norm_lt_one_iff_mem ℚ v.maximalIdeal (Rat.ringOfIntegersEquiv.symm z)
  rw [← rat_finite_eval, rat_integral_cast] at H
  exact H
private def placePrime (v : FinitePlace ℚ) : ℕ :=
  Ideal.absNorm v.maximalIdeal.asIdeal

private theorem rat_integer_finrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
  let e : (𝓞 ℚ) ≃ₗ[ℤ] ℤ := { Rat.ringOfIntegersEquiv.toAddEquiv with
    map_smul' := fun r x => map_zsmul Rat.ringOfIntegersEquiv r x }
  exact e.finrank_eq.trans (Module.finrank_self ℤ)

private theorem rat_absNorm_span_nat (p : ℕ) :
    Ideal.absNorm (Ideal.span ({(p : 𝓞 ℚ)} : Set (𝓞 ℚ))) = p := by
  have hn : Algebra.norm ℤ (p : 𝓞 ℚ) = (p : ℤ) := by
    have hc : algebraMap ℤ (𝓞 ℚ) (p : ℤ) = (p : 𝓞 ℚ) := by simp
    rw [← hc, Algebra.norm_algebraMap, rat_integer_finrank, pow_one]
  have H : Ideal.absNorm (Ideal.span ({(p : 𝓞 ℚ)} : Set (𝓞 ℚ))) =
      (Algebra.norm ℤ (p : 𝓞 ℚ)).natAbs := by
    exact Ideal.absNorm_span_singleton (p : 𝓞 ℚ)
  rw [H,hn]; simp

private theorem place_data (v : FinitePlace ℚ) :
    (placePrime v).Prime ∧
    (∀ m : ℕ, v (m : ℚ) < 1 ↔ placePrime v ∣ m) ∧
    v.maximalIdeal.asIdeal = Ideal.span ({(placePrime v : 𝓞 ℚ)} : Set (𝓞 ℚ)) := by
  classical
  let e : (𝓞 ℚ) ≃+* ℤ := Rat.ringOfIntegersEquiv
  let I : Ideal (𝓞 ℚ) := v.maximalIdeal.asIdeal
  let J : Ideal ℤ := Ideal.comap e.symm.toRingHom I
  have hIprime : I.IsPrime := v.maximalIdeal.isPrime
  have : I.IsPrime := hIprime
  have hJprime : J.IsPrime := by
    change (Ideal.comap e.symm.toRingHom I).IsPrime
    infer_instance
  have hIne : I ≠ ⊥ := v.maximalIdeal.ne_bot
  have hJne : J ≠ ⊥ := by
    intro hJ
    apply hIne
    apply le_antisymm ?_ bot_le
    intro x hx
    have hxJ : e x ∈ J := by
      change e.symm (e x) ∈ I
      simpa only [RingEquiv.symm_apply_apply] using hx
    rw [hJ] at hxJ
    have hx0 : e x = 0 := by simpa using hxJ
    have hxzero : x = 0 := e.injective (by simpa only [map_zero] using hx0)
    simp [hxzero]
  obtain ⟨z, hz⟩ : ∃ z : ℤ, J = Ideal.span ({z} : Set ℤ) := by
    exact (inferInstance : Submodule.IsPrincipal J).principal
  have hz0 : z ≠ 0 := by
    intro H
    apply hJne
    rw [hz, H]
    simp
  have hzPrime : Prime z := by
    have H : (Ideal.span ({z} : Set ℤ)).IsPrime := hz ▸ hJprime
    exact (Ideal.span_singleton_prime hz0).mp H
  let p : ℕ := z.natAbs
  have hp : p.Prime := by
    change z.natAbs.Prime
    exact Int.prime_iff_natAbs_prime.mp hzPrime
  have hpz : (p : ℤ) = z ∨ (p : ℤ) = -z := by
    dsimp [p]
    cases z with
    | ofNat n => exact Or.inl rfl
    | negSucc n => exact Or.inr rfl
  have hJp : J = Ideal.span ({(p : ℤ)} : Set ℤ) := by
    rw [hz]
    rcases hpz with H | H
    · rw [H]
    · rw [H]
      apply le_antisymm
      · apply Ideal.span_le.mpr
        intro x hx
        have hx' : x = z := Set.mem_singleton_iff.mp hx
        subst x
        change _ ∈ Ideal.span _
        rw [Ideal.mem_span_singleton]
        exact ⟨-1, by ring⟩
      · apply Ideal.span_le.mpr
        intro x hx
        have hx' : x = -z := Set.mem_singleton_iff.mp hx
        subst x
        change _ ∈ Ideal.span _
        rw [Ideal.mem_span_singleton]
        exact ⟨-1, by ring⟩
  have hmemI (x : 𝓞 ℚ) : x ∈ I ↔ (p : ℤ) ∣ e x := by
    have H : e x ∈ J ↔ x ∈ I := by
      change e.symm (e x) ∈ I ↔ x ∈ I
      rw [RingEquiv.symm_apply_apply]
    rw [← H, hJp, Ideal.mem_span_singleton]
  have hIspan : I = Ideal.span ({e.symm (p : ℤ)} : Set (𝓞 ℚ)) := by
    ext x
    rw [hmemI, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨e.symm k, e.injective ?_⟩
      simpa only [map_mul, RingEquiv.apply_symm_apply] using hk
    · rintro ⟨k, hk⟩
      refine ⟨e k, ?_⟩
      simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg e hk
  have hcast : e.symm (p : ℤ) = (p : 𝓞 ℚ) := by simp
  have hIspan' : I = Ideal.span ({(p : 𝓞 ℚ)} : Set (𝓞 ℚ)) := by
    rw [hIspan, hcast]
  have hpnorm : placePrime v = p := by
    change Ideal.absNorm I = p
    rw [hIspan', rat_absNorm_span_nat]
  have hdvd (m : ℕ) : v (m : ℚ) < 1 ↔ p ∣ m := by
    calc
      v (m : ℚ) < 1 ↔ e.symm (m : ℤ) ∈ I := by
        simpa only [Int.cast_natCast] using rat_finite_lt_int v (m : ℤ)
      _ ↔ (p : ℤ) ∣ (m : ℤ) := by rw [hmemI, RingEquiv.apply_symm_apply]
      _ ↔ p ∣ m := by
        exact Int.natCast_dvd_natCast
  rw [hpnorm]
  exact ⟨hp, hdvd, hIspan'⟩

private theorem spectrum_ext
    {P Q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    (h : P.asIdeal = Q.asIdeal) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private theorem placePrime_injective : Function.Injective placePrime := by
  intro v w h
  have hI : v.maximalIdeal.asIdeal = w.maximalIdeal.asIdeal := by
    rw [(place_data v).2.2, (place_data w).2.2, h]
  have hs := spectrum_ext hI
  calc
    v = FinitePlace.mk v.maximalIdeal := (rat_mk_maximal v).symm
    _ = FinitePlace.mk w.maximalIdeal := congrArg (fun P => FinitePlace.mk P) hs
    _ = w := rat_mk_maximal w

private abbrev placeSubFintype (S : Finset ℕ) : Fintype {v : FinitePlace ℚ // placePrime v ∈ S} := by
  classical
  let f : {v : FinitePlace ℚ // placePrime v ∈ S} → {p : ℕ // p ∈ S} :=
    fun v => ⟨placePrime v.val, v.property⟩
  have hf : Function.Injective f := by
    intro v w H
    apply Subtype.ext
    apply placePrime_injective
    exact congrArg Subtype.val H
  exact Fintype.ofInjective f hf

private def placeSet (S : Finset ℕ) : Finset (FinitePlace ℚ) := by
  classical
  letI := placeSubFintype S
  exact (@Finset.univ {v : FinitePlace ℚ // placePrime v ∈ S} _).image Subtype.val

private theorem mem_placeSet (S : Finset ℕ) (v : FinitePlace ℚ) :
    v ∈ placeSet S ↔ placePrime v ∈ S := by
  classical
  let _ := placeSubFintype S
  change v ∈ (@Finset.univ {v : FinitePlace ℚ // placePrime v ∈ S} _).image Subtype.val ↔ placePrime v ∈ S
  constructor
  · intro H
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp H
    rw [← hu]
    exact u.property
  · intro H
    exact Finset.mem_image.mpr ⟨⟨v, H⟩, Finset.mem_univ _, rfl⟩

private theorem mem_support (m : ℕ) (hm : m ≠ 0) (v : FinitePlace ℚ) :
    v ∈ placeSet m.primeFactors ↔ v (m : ℚ) < 1 := by
  rw [mem_placeSet, (place_data v).2.1]
  simp [Nat.mem_primeFactors, (place_data v).1, hm]

private theorem support_log_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ v ∈ placeSet S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) ≤
      Real.log (∏ p ∈ S, (p : ℝ)) := by
  classical
  let T := placeSet S
  have hsub : T.image placePrime ⊆ S := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_placeSet S v).mp hv
  have hsum : (∑ p ∈ T.image placePrime, Real.log (p : ℝ)) =
      ∑ v ∈ T, Real.log (placePrime v : ℝ) := by
    apply Finset.sum_image
    intro v _ w _ H
    exact placePrime_injective H
  have hle : (∑ p ∈ T.image placePrime, Real.log (p : ℝ)) ≤
      ∑ p ∈ S, Real.log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    apply Real.log_nonneg
    exact_mod_cast (hS p hp).one_le
  have hlog : Real.log (∏ p ∈ S, (p : ℝ)) = ∑ p ∈ S, Real.log (p : ℝ) := by
    apply Real.log_prod
    intro p hp
    exact_mod_cast (hS p hp).ne_zero
  change (∑ v ∈ T, Real.log (placePrime v : ℝ)) ≤ _
  rw [← hsum, hlog]
  exact hle

end RationalPlaces
section Frey
open Polynomial UniqueFactorizationMonoid
variable {A : Subalgebra ℚ ℚ⸨X⸩} (W : WeierstrassCurve ℚ) (x y : A)
    (hW : (W.map (algebraMap ℚ A)).toAffine.Equation x y)
    (hgen : ∀ a : A, ∃ p q : ℚ[X], a = aeval x p + aeval x q*y)
    (hx : x.val.order = -2 ∧ x.val.leadingCoeff = 1)
    (hy : y.val.order = -3 ∧ y.val.leadingCoeff = -1)

include hW hgen hx hy

/-- Use the radical of the integer supporting bad reduction, with each rational prime counted once. -/
theorem diagonal_radical (H : PointHeightDiagonal) (N : ℕ) (hN : N ≠ 0)
    (hp : IsPointedCurve 1 A)
    (good : ∀ v : FinitePlace ℚ, v (N:ℚ) = 1 → GoodReduction 1 A v.1)
    (c d : ℤ) (hc : c ≠ 0) (hC : W.c₄ = c) (hD : W.Δ = d) :
    3*Real.log |(c:ℝ)| ≤ 18*Real.log (↑(radical N : ℕ) : ℝ) + Real.log (Int.gcd (c^3) d) +
      12*(nestedBound 22 1:ℝ) + 3*Real.log 529 := by
  let S := placeSet N.primeFactors
  have hg (v : FinitePlace ℚ) (hv : v ∉ S) : GoodReduction 1 A v.1 := by
    apply good
    have le : v (N:ℚ) ≤ 1 := (show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one
      (by simp) (map_one v.1)
    exact le_antisymm le (le_of_not_gt fun h => hv ((mem_support N hN v).2 h))
  have h := diagonal_c4 W x y hW hgen hx hy H S hp hg c d hc hC hD
  have B := support_log_le N.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  rw [primeSum,finsum_mem_coe_finset] at h
  rw [Nat.radical_eq_prod_primeFactors,Nat.cast_prod]
  linarith only [h,B]

/-- The quadratic invariant bounds all three entries. The constant absorbs the three elementary
square estimates. The good-reduction hypothesis is stated in the archive's own predicate. -/
theorem frey_triple (H : PointHeightDiagonal) (a b : ℤ) (hab : a*b*(a+b) ≠ 0)
    (hp : IsPointedCurve 1 A)
    (good : ∀ v : FinitePlace ℚ, v ((a*b*(a+b)).natAbs:ℚ) = 1 → GoodReduction 1 A v.1)
    (c d : ℤ) (hC : W.c₄ = c) (hD : W.Δ = d)
    (hQ : a^2+a*b+b^2 ≤ |c|) (hss : Int.gcd (c^3) d = 1) :
    max (max |(a:ℝ)| |(b:ℝ)|) |(a:ℝ)+(b:ℝ)| ≤
      46*Real.exp (2*(nestedBound 22 1:ℝ))*(↑(radical (a*b*(a+b)).natAbs:ℕ):ℝ)^3 := by
  let R : ℝ := (↑(radical (a*b*(a+b)).natAbs:ℕ):ℝ)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast Nat.radical_pos (a*b*(a+b)).natAbs
  have ha : a ≠ 0 := by intro e; simp [e] at hab
  have hpos : 0 < a^2+a*b+b^2 := by nlinarith [sq_nonneg (a+2*b),sq_pos_of_ne_zero ha]
  have hc : c ≠ 0 := by rintro rfl; simp at hQ; omega
  have Q : (a:ℝ)^2+a*b+(b:ℝ)^2 ≤ |(c:ℝ)| := by exact_mod_cast hQ
  have h := diagonal_radical W x y hW hgen hx hy H _ (Int.natAbs_ne_zero.mpr hab) hp good c d hc hC hD
  rw [hss,Nat.cast_one,Real.log_one,add_zero] at h
  have cp : 0 < |(c:ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  let T : ℝ := Real.exp (2*(nestedBound 22 1:ℝ))
  have tpos : 0 < T := Real.exp_pos _
  have hb' : |(c:ℝ)| ≤ 529*T^2*R^6 := by
    apply (Real.log_le_log_iff cp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow,show Real.log T = 2*(nestedBound 22 1:ℝ) from Real.log_exp _]
    change 3*Real.log |(c:ℝ)| ≤ 18*Real.log R+12*(nestedBound 22 1:ℝ)+3*Real.log 529 at h
    push_cast
    linarith only [h]
  have bd (z : ℝ) (hz : z^2 ≤ 4*|(c:ℝ)|) : |z| ≤ 46*T*R^3 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith only [hz,hb']
  apply max_le
  · apply max_le
    · exact bd _ (by nlinarith [sq_nonneg ((a:ℝ)+2*b),sq_nonneg (a:ℝ)])
    · exact bd _ (by nlinarith [sq_nonneg (2*(a:ℝ)+b),sq_nonneg (b:ℝ)])
  · exact bd _ (by nlinarith [sq_nonneg ((a:ℝ)-b),sq_nonneg ((a:ℝ)+b)])

end Frey
namespace E0

/-! The concrete Catalan chart and smooth coordinate ring follow the pinned Wave 10 construction. -/
variable {F : Type} [Field F]

/-- Catalan generating series before substitution. -/
def catSeries (F : Type) [Field F] : PowerSeries F :=
  PowerSeries.mk fun n => (catalan n : F)

private theorem cat_eq : catSeries F = 1 + (catSeries F ^ 2) * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp [catSeries]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by simp), zero_add,
      ← pow_one (PowerSeries.X : PowerSeries F), PowerSeries.coeff_mul_X_pow]
    simp only [sq, PowerSeries.coeff_mul, catSeries,
      PowerSeries.coeff_mk, catalan_succ', Nat.cast_sum, Nat.cast_mul]

private def branch (F : Type) [Field F] : PowerSeries F := 1 - catSeries F * PowerSeries.X

private theorem branch_sq : branch F ^ 2 = branch F - PowerSeries.X := by
  unfold branch
  linear_combination -PowerSeries.X * (congrArg (fun p : PowerSeries F => p) (cat_eq (F := F)))

/-- The degree-zero unit in the Catalan chart, with parameter q = 2 μ⁴. -/
def discUnit (q : F) : F⸨X⸩ :=
  ((PowerSeries.expand 4 (by decide) (PowerSeries.rescale (-q) (branch F)) : PowerSeries F) : F⸨X⸩)

def mon (i : ℤ) : F⸨X⸩ := HahnSeries.single i 1

private theorem mon_mul (i j : ℤ) : (mon i : F⸨X⸩) * mon j = mon (i+j) := by
  simp [mon, HahnSeries.single_mul_single]

private theorem unit_sq (q : F) :
    discUnit q ^ 2 = discUnit q + algebraMap F F⸨X⸩ q * mon 4 := by
  let h := congrArg (fun p : PowerSeries F =>
    ((PowerSeries.expand 4 (by decide) (PowerSeries.rescale (-q) p) : PowerSeries F) : F⸨X⸩))
    (branch_sq (F := F))
  simpa [discUnit, map_sub, PowerSeries.rescale_X, PowerSeries.expand_X, PowerSeries.expand_C,
    PowerSeries.coe_X, PowerSeries.coe_C, PowerSeries.coe_mul, PowerSeries.coe_pow,
    PowerSeries.coe_sub, LaurentSeries.algebraMap_apply, HahnSeries.single_pow, mon] using h

/-- μ²x(μt), −μ³y(μt), and their common pole translates. -/
def window (d : ℕ) (q : F) : F⸨X⸩ := mon (-(d : ℤ)) * discUnit q

theorem window_square (q : F) :
    window 2 q ^ 2 = window 4 q + algebraMap F F⸨X⸩ q := by
  unfold window
  rw [mul_pow, unit_sq, mul_add, sq, mon_mul, mul_left_comm, mon_mul]
  simp [mon]

def x : ℚ⸨X⸩ := window 2 2
def y : ℚ⸨X⸩ := -window 3 2

private theorem window_product (i j : ℕ) (q : F) :
    mon (-(i : ℤ)) * window j q = window (i+j) q := by
  rw [window, ← mul_assoc, mon_mul]
  simp [window, add_comm]

theorem curve_equation : y ^ 2 = x ^ 3 - 2*x := by
  have h₁ : mon (-1) * x = window 3 (2 : ℚ) := window_product 1 2 2
  have h₂ : mon (-2) * x = window 4 (2 : ℚ) := window_product 2 2 2
  have hs : x ^ 2 = window 4 (2 : ℚ) + 2 := by simpa [x] using window_square (2 : ℚ)
  have hm : (mon (-1) : ℚ⸨X⸩) ^ 2 = mon (-2) := by rw [sq, mon_mul]; rfl
  rw [y, neg_sq, ← h₁, mul_pow, hm]
  linear_combination -x * (hs.trans (congrArg (· + 2) h₂.symm))

private theorem coeff_branch_succ (n : ℕ) :
    PowerSeries.coeff (n+1) (branch F) = -(catalan n : F) := by
  rw [branch, map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by simp), zero_sub,
    ← pow_one (PowerSeries.X : PowerSeries F), PowerSeries.coeff_mul_X_pow]
  simp [catSeries]

private theorem coeff_branch_zero : PowerSeries.coeff 0 (branch F) = 1 := by
  simp [branch]

private theorem unit_coeff (q : F) (n : ℤ) : (discUnit q).coeff n =
    if n < 0 then 0 else if 4 ∣ n.natAbs then
      (-q)^(n.natAbs/4) * PowerSeries.coeff (n.natAbs/4) (branch F) else 0 := by
  simp only [discUnit, PowerSeries.coeff_coe, PowerSeries.coeff_expand, PowerSeries.coeff_rescale]

private theorem unit_zero (q : F) : (discUnit q).coeff 0 = 1 := by
  simp [unit_coeff, coeff_branch_zero]

private theorem window_coeff (d : ℕ) (q : F) (i : ℤ) :
    (window d q).coeff i = (discUnit q).coeff (i+d) := by
  simp [window, mon, HahnSeries.coeff_single_mul]

private theorem order_of_first {f : F⸨X⸩} {i : ℤ} (hi : f.coeff i ≠ 0)
    (h : ∀ j < i, f.coeff j = 0) : f.order = i := by
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hi)
  by_contra! hlt
  have hz := h _ hlt
  rw [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq_zero] at hz
  simp [hz] at hi

theorem window_initial (d : ℕ) (q : F) :
    (window d q).order = -(d : ℤ) ∧ (window d q).leadingCoeff = 1 := by
  have hc : (window d q).coeff (-(d:ℤ)) = 1 := by simp [window_coeff, unit_zero]
  have ho := order_of_first (hc ▸ one_ne_zero) (fun j hj => by
    rw [window_coeff, unit_coeff, ite_eq_left_iff.mpr (by omega)])
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hc]⟩

open Polynomial in
abbrev Coord := QuadraticAlgebra ℚ[X] (X^3 - 2*X) 0

open Polynomial in
def Xc : Coord := .C X
def Yc : Coord := ⟨0,1⟩

open Polynomial in
def pointMap {S : Type} [CommRing S] [Algebra ℚ S] (u v : S)
    (h : v^2 = u^3 - 2*u) : Coord →ₐ[ℚ] S where
  toFun z := aeval u z.re + aeval u z.im * v
  map_zero' := by simp
  map_one' := by change aeval u 1 + aeval u 0 * v = 1; simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      map_sub, map_pow, aeval_X, map_ofNat, zero_mul, add_zero]
    linear_combination -(aeval u a.im * aeval u b.im) * h
  commutes' r := by change aeval u (C r) + aeval u 0 * v = _; simp

private theorem pointMap_X {S : Type} [CommRing S] [Algebra ℚ S] (u v : S) (h) :
    pointMap u v h Xc = u := by simp [pointMap, Xc]

private theorem pointMap_Y {S : Type} [CommRing S] [Algebra ℚ S] (u v : S) (h) :
    pointMap u v h Yc = v := by simp [pointMap, Yc]

def embed : Coord →ₐ[ℚ] ℚ⸨X⸩ := pointMap x y curve_equation
def A : Subalgebra ℚ ℚ⸨X⸩ := embed.range

private theorem window_mem (k : ℕ) (hk : k ∈ Set.Icc 2 4) : window k (2 : ℚ) ∈ A := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · exact ⟨Xc, pointMap_X ..⟩
  · refine ⟨-Yc, ?_⟩
    change embed (-Yc) = _
    rw [map_neg, embed, pointMap_Y, y, neg_neg]
  · refine ⟨Xc^2 - 2, ?_⟩
    change embed (Xc^2 - 2) = _
    rw [map_sub, map_pow, map_ofNat, embed, pointMap_X, x, window_square]
    simp

private def twistSeries {S : Type} [Field S] [Algebra F S] (μ : S) (_hμ : μ ≠ 0)
    (f : F⸨X⸩) : S⸨X⸩ where
  coeff i := μ^i * algebraMap F S (f.coeff i)
  isPWO_support' := f.isPWO_support.mono fun i hi => by
    exact fun he => hi (by simp [he])

private theorem twist_support {S : Type} [Field S] [Algebra F S] (μ : S) (hμ : μ ≠ 0)
    (f : F⸨X⸩) : (twistSeries μ hμ f).support = f.support := by
  ext i
  simp [HahnSeries.mem_support, twistSeries, zpow_ne_zero i hμ]

private def chartHom {S : Type} [Field S] [Algebra ℚ S] (μ : S) (hμ : μ ≠ 0) :
    ℚ⸨X⸩ →+* S⸨X⸩ where
  toFun := twistSeries μ hμ
  map_zero' := by ext i; simp [twistSeries]
  map_one' := by
    ext i
    by_cases hi : i = 0 <;> simp [twistSeries, HahnSeries.coeff_one, hi]
  map_add' f g := by
    ext i
    change μ^i * algebraMap ℚ S (f.coeff i + g.coeff i) = _
    rw [map_add, mul_add]
    rfl
  map_mul' f g := by
    ext i
    change μ ^ i * algebraMap ℚ S ((f*g).coeff i) = _
    rw [HahnSeries.coeff_mul, map_sum, Finset.mul_sum, HahnSeries.coeff_mul]
    have H : Finset.antidiagonal (twistSeries μ hμ f).isPWO_support
        (twistSeries μ hμ g).isPWO_support i =
        Finset.antidiagonal f.isPWO_support g.isPWO_support i := by
      ext ij
      simp only [Finset.mem_antidiagonal, twist_support]
    rw [H]
    apply Finset.sum_congr rfl
    intro ij hij
    have he := (Finset.mem_antidiagonal.mp hij).2.2
    change _ = (μ ^ ij.1 * _) * (μ ^ ij.2 * _)
    rw [← he, zpow_add₀ hμ, map_mul]
    ring

def chart {S : Type} [Field S] [Algebra ℚ S] (μ : S) (hμ : μ ≠ 0) :
    ℚ⸨X⸩ →ₐ[ℚ] S⸨X⸩ where
  __ := chartHom μ hμ
  commutes' r := RingHom.congr_fun (Subsingleton.elim ((chartHom μ hμ).comp (algebraMap ℚ _))
    (algebraMap ℚ _)) r

private theorem chart_initial {S : Type} [Field S] [Algebra ℚ S] (μ : S) (hμ : μ ≠ 0)
    (f : ℚ⸨X⸩) :
    (chart μ hμ f).order = f.order ∧ (chart μ hμ f).leadingCoeff =
      μ ^ f.order * algebraMap ℚ S f.leadingCoeff := by
  by_cases hf : f = 0
  · simp [hf]
  have hc : f.coeff f.order ≠ 0 := by
    rwa [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_ne_zero]
  have ho : (chart μ hμ f).order = f.order := by
    apply order_of_first
    · change μ^f.order * algebraMap ℚ S (f.coeff f.order) ≠ 0
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero (algebraMap ℚ S)).mpr hc)
    · intro j hj
      change μ^j * algebraMap ℚ S (f.coeff j) = 0
      simp [HahnSeries.coeff_eq_zero_of_lt_order hj]
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, HahnSeries.leadingCoeff_eq]; rfl⟩

private theorem unit_four (q : F) (j : ℕ) :
    (discUnit q).coeff (4*(j:ℤ)) = (-q)^j * PowerSeries.coeff j (branch F) := by
  rw [unit_coeff]
  simp [Int.natAbs_mul]

private theorem unit_away (q : F) (i : ℤ) (hi : ¬∃ j : ℕ, i = 4*(j:ℤ)) :
    (discUnit q).coeff i = 0 := by
  rw [unit_coeff]
  split_ifs with hn hd
  · rfl
  · obtain ⟨j,hj⟩ := hd
    exfalso
    apply hi
    exact ⟨j, by omega⟩
  · rfl

private theorem chart_window {S : Type} [Field S] [Algebra ℚ S] (μ : S) (hμ : μ ≠ 0)
    (k : ℕ) : μ^k • chart μ hμ (window k 2) = window k (2*μ^4) := by
  ext i
  change μ^k * (μ^i * algebraMap ℚ S ((window k 2).coeff i)) = _
  simp only [window_coeff, ← mul_assoc, ← zpow_natCast μ k, ← zpow_add₀ hμ]
  rw [add_comm (k:ℤ) i]
  by_cases hi : ∃ j : ℕ, i+k = 4*(j:ℤ)
  · obtain ⟨j,hj⟩ := hi
    rw [hj, unit_four, unit_four, map_mul, map_pow, map_neg, map_ofNat,
      show (4:ℤ)*(j:ℤ) = ((4*j:ℕ):ℤ) by push_cast; rfl, zpow_natCast, pow_mul,
      show -(2*μ^4) = μ^4*(-2) by ring, mul_pow]
    have hc : algebraMap ℚ S (PowerSeries.coeff j (branch ℚ)) = PowerSeries.coeff j (branch S) := by
      cases j with
      | zero => simp [coeff_branch_zero]
      | succ j => simp [coeff_branch_succ]
    rw [hc]; ring
  · simp [unit_away _ _ hi]

private theorem window_bound (v : AbsoluteValue F ℝ) (q : F)
    (hb : ∀ j : ℕ, v q ^ (j+1) * v (catalan j : F) ≤ 1) (k : ℕ) (i : ℤ) :
    v ((window k q).coeff i) ≤ 1 := by
  rw [window_coeff]
  by_cases hi : ∃ j : ℕ, i+k = 4*(j:ℤ)
  · obtain ⟨j,hj⟩ := hi
    rw [hj, unit_four]
    cases j with
    | zero => simp [coeff_branch_zero]
    | succ j => simpa [coeff_branch_succ] using hb j
  · simp [unit_away _ _ hi]

theorem isDisc_of_catalan {S : Type} [Field S] [Algebra ℚ S] (v : AbsoluteValue S ℝ)
    (μ : S) (hμ : μ ≠ 0) (hb : ∀ j : ℕ, v (2*μ^4)^(j+1) * v (catalan j : S) ≤ 1) :
    IsDisc 1 v ((chart μ hμ).comp A.val) μ := by
  refine ⟨hμ, fun f => chart_initial μ hμ f.1, ?_⟩
  intro k hk
  let b : A := ⟨window k 2, window_mem k hk⟩
  refine ⟨window k (2*μ^4), ?_, (window_initial ..).1, (window_initial ..).2, window_bound v _ hb k⟩
  rw [← chart_window μ hμ k]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)


private theorem x_nonzero : x ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp
  (by rw [x, (window_initial ..).2]; exact one_ne_zero)

private theorem y_nonzero : y ≠ 0 := neg_ne_zero.mpr (HahnSeries.leadingCoeff_ne_zero.mp
  (by rw [(window_initial ..).2]; exact one_ne_zero))

open Polynomial in
private theorem eval_order (p : ℚ[X]) (hp : p ≠ 0) :
    (aeval x p).orderTop = ((-2 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hr : (aeval x (C p.leadingCoeff * X^p.natDegree)).orderTop =
      ((-2 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_mul, aeval_C, map_pow, aeval_X, HahnSeries.orderTop_mul,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.orderTop_single (leadingCoeff_ne_zero.mpr hp), WithTop.coe_zero, zero_add,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero _ x_nonzero),
      HahnSeries.order_pow, x, (window_initial ..).1]
    congr 1
    simp [mul_comm]
  have he := congrArg (aeval x) p.eraseLead_add_C_mul_X_pow
  rw [map_add] at he
  rw [← he]
  by_cases hz : p.eraseLead = 0
  · simpa [hz] using hr
  · have hi := eval_order p.eraseLead hz
    have hd := p.lt_natDegree_of_mem_eraseLead_support (natDegree_mem_support_of_nonzero hz)
    rw [HahnSeries.orderTop_add_eq_right, hr]
    rw [hr, hi, WithTop.coe_lt_coe]
    omega
termination_by p.natDegree
decreasing_by exact p.lt_natDegree_of_mem_eraseLead_support (Polynomial.natDegree_mem_support_of_nonzero hz)

private theorem y_order : y.orderTop = ((-3:ℤ) : WithTop ℤ) := by
  rw [y, HahnSeries.orderTop_neg, ← HahnSeries.order_eq_orderTop_of_ne_zero (neg_ne_zero.mp y_nonzero),
    (window_initial ..).1]
  rfl

/-- The two parity classes of nonzero Laurent normal forms. -/
private theorem normal_order (z : Coord) (hz : z ≠ 0) :
    ∃ n : ℕ, (embed z).orderTop = ((-2*(n:ℤ) : ℤ) : WithTop ℤ) ∨
      (embed z).orderTop = ((-2*(n:ℤ)-3 : ℤ) : WithTop ℤ) := by
  change ∃ n : ℕ, (Polynomial.aeval x z.re + Polynomial.aeval x z.im*y).orderTop = _ ∨
    (Polynomial.aeval x z.re + Polynomial.aeval x z.im*y).orderTop = _
  by_cases hq : z.im = 0
  · have hp : z.re ≠ 0 := fun h => hz (QuadraticAlgebra.ext h hq)
    exact ⟨_, Or.inl (by simpa [hq] using eval_order _ hp)⟩
  · have hqy : (Polynomial.aeval x z.im * y).orderTop =
        ((-2*(z.im.natDegree:ℤ)-3 : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, eval_order _ hq, y_order, ← WithTop.coe_add]; rfl
    by_cases hp : z.re = 0
    · exact ⟨_, Or.inr (by simpa [hp] using hqy)⟩
    · have hpo := eval_order _ hp
      by_cases hlt : -2*(z.re.natDegree:ℤ) < -2*(z.im.natDegree:ℤ)-3
      · exact ⟨_, Or.inl ((HahnSeries.orderTop_add_eq_left (by rw [hpo,hqy]; exact_mod_cast hlt)).trans hpo)⟩
      · have hgt : -2*(z.im.natDegree:ℤ)-3 < -2*(z.re.natDegree:ℤ) := by omega
        exact ⟨_, Or.inr ((HahnSeries.orderTop_add_eq_right (by rw [hpo,hqy]; exact_mod_cast hgt)).trans hqy)⟩

private theorem embed_injective : Function.Injective embed := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra hn
  obtain ⟨n,h|h⟩ := normal_order z hn <;> rw [hz, HahnSeries.orderTop_zero] at h <;> exact WithTop.top_ne_coe h

def coordEquiv : Coord ≃ₐ[ℚ] A := AlgEquiv.ofInjective embed embed_injective
private theorem pointed_orders (f : ℚ⸨X⸩) (hf : f ∈ A) : f.order ≤ 0 ∧ f.order ≠ -1 := by
  obtain ⟨z,rfl⟩ := hf
  change (embed z).order ≤ 0 ∧ (embed z).order ≠ -1
  by_cases he : embed z = 0
  · simp [he]
  have hz : z ≠ 0 := fun h => he (by simp [h])
  obtain ⟨n,h|h⟩ := normal_order z hz <;>
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero he, WithTop.coe_eq_coe] at h <;> omega

private theorem gap_set : {k : ℕ | ∀ f ∈ A, f.order ≠ -(k:ℤ)} = {1} := by
  ext k
  constructor
  · intro h
    by_contra hk
    have hne : k ≠ 1 := hk
    by_cases hev : Even k
    · obtain ⟨j,hj⟩ := hev
      exact h (x^j) (A.pow_mem (window_mem 2 (by decide)) _) (by
        rw [HahnSeries.order_pow, x, (window_initial ..).1]; simp; omega)
    · have hn : k = 2*((k-3)/2)+3 := by rw [Nat.even_iff] at hev; omega
      let j := (k-3)/2
      have hy' : y ∈ A := ⟨Yc, pointMap_Y ..⟩
      exact h (x^j*y) (A.mul_mem (A.pow_mem (window_mem 2 (by decide)) _) hy') (by
        rw [HahnSeries.order_mul (pow_ne_zero _ x_nonzero) y_nonzero,
          HahnSeries.order_pow, x, (window_initial ..).1]
        have ho := y_order
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero y_nonzero, WithTop.coe_eq_coe] at ho
        simp [ho, j]; omega)
  · rintro (rfl : k = 1)
    exact fun f hf => (pointed_orders f hf).2


private theorem C_aeval (p : Polynomial ℚ) : Polynomial.aeval Xc p = (.C p : Coord) := by
  let f := IsScalarTower.toAlgHom ℚ (Polynomial ℚ) Coord
  change Polynomial.aeval (f Polynomial.X) p = f p
  rw [Polynomial.aeval_algHom, AlgHom.comp_apply, Polynomial.aeval_X_left_apply]

private theorem coord_hom_ext {B : Type} [CommRing B] [Algebra ℚ B] (f g : Coord →ₐ[ℚ] B)
    (hx : f Xc = g Xc) (hy : f Yc = g Yc) : f = g := by
  ext1 z
  have hz : z = Polynomial.aeval Xc z.re + Polynomial.aeval Xc z.im * Yc := by
    rw [C_aeval,C_aeval]
    apply QuadraticAlgebra.ext <;> simp [Yc]
  rw [hz, map_add, map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, hx, hy]

private theorem smooth_coord : Algebra.Smooth ℚ Coord := by
  refine ⟨?_, Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.trans (S := Polynomial ℚ) inferInstance inferInstance)⟩
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI f
  let π := Ideal.Quotient.mkₐ ℚ I
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (f Xc)
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (f Yc)
  change π u = f Xc at hu
  change π v = f Yc at hv
  have hc : Yc^2 = Xc^3-2*Xc := by
    apply QuadraticAlgebra.ext <;> simp [Xc, Yc, pow_succ, -QuadraticAlgebra.C_ofNat,
      show (2 : Coord) = QuadraticAlgebra.C 2 by rfl]
  let e := v^2-u^3+2*u
  have he : π e = 0 := by
    simp only [e, map_add, map_sub, map_pow, map_mul, map_ofNat, hu, hv]
    have h := congrArg f hc
    simp only [map_sub, map_pow, map_mul, map_ofNat] at h
    linear_combination h
  have heI := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp he
  have he2 : e^2 = 0 := by
    have h : e*e ∈ I^2 := by rw [sq]; exact Ideal.mul_mem_mul heI heI
    rwa [hI, Ideal.mem_bot, ← sq] at h
  let d := algebraMap ℚ B (1/16)
  have hd : 16*d = 1 := calc
    _ = algebraMap ℚ B (16*(1/16)) := by rw [map_mul,map_ofNat]
    _ = 1 := by norm_num
  let a := 2*d*(3*u^2-2*2)
  let b := 9*d*u*v
  have hlin : (3*u^2-2)*a - 2*v*b = 1 - 18*d*u*e := by
    dsimp [a,b,e]; linear_combination hd
  have hc' : (v+e*b)^2 = (u+e*a)^3-2*(u+e*a) := by
    apply sub_eq_zero.mp
    calc
      _ = e-e*((3*u^2-2)*a-2*v*b)+e^2*(b^2-3*u*a^2-e*a^3) := by dsimp [e]; ring
      _ = 0 := by rw [hlin,he2]; linear_combination (18*d*u)*he2
  refine ⟨pointMap (u+e*a) (v+e*b) hc', coord_hom_ext _ _ ?_ ?_⟩
  · change π (pointMap _ _ hc' Xc) = _
    rw [pointMap_X, map_add, map_mul, he, zero_mul, add_zero, hu]
  · change π (pointMap _ _ hc' Yc) = _
    rw [pointMap_Y, map_add, map_mul, he, zero_mul, add_zero, hv]

theorem pointed : IsPointedCurve 1 A := by
  let _ := smooth_coord
  exact ⟨Algebra.Smooth.of_equiv coordEquiv, fun f hf => (pointed_orders f hf).1,
    by rw [gap_set, Set.encard_singleton]; rfl⟩
private theorem fourth_root_field : ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (a : K), a^4 = 2 := by
  let r := Real.sqrt (Real.sqrt 2)
  have hr : r^4 = 2 := by
    dsimp [r]; rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  have hi : IsIntegral ℚ r := ⟨Polynomial.X^4 - Polynomial.C 2,
    Polynomial.monic_X_pow_sub_C _ (by decide), by simp [hr]⟩
  let L := IntermediateField.adjoin ℚ {r}
  let _ : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hi
  let _ : NumberField L := {}
  exact ⟨L, inferInstance, inferInstance, ⟨r, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    Subtype.ext hr⟩

private theorem root_norm {K : Type} [Field K] [NumberField K] (a : K) (ha : a^4=2)
    (v : InfinitePlace K) : v a ^ 4 = 2 := by
  rw [← map_pow, ha]; exact v.map_natCast 2

private theorem finite_disc_data {K : Type} [Field K] [NumberField K] (a : K) (ha : a^4=2)
    (v : FinitePlace K) :
    (∀ j : ℕ, v (2*(a⁻¹)^4)^(j+1)*v (catalan j : K) ≤ 1) ∧
    (∀ k ∈ Set.Icc 2 4, v (2*(a⁻¹)^k) ≤ 1) := by
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  have H (n : ℕ) : v (n:K) ≤ 1 :=
    (show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one (map_zero_le v.1 1) (map_one v.1)
  have hv : v a ≤ 1 := by
    have he : v a ^ 4 ≤ 1 := by rw [← map_pow, ha]; exact H 2
    exact le_of_not_gt fun hg => (one_lt_pow₀ hg (by decide : 4 ≠ 0)).not_ge he
  constructor
  · intro j
    simpa [← ha, ← mul_pow, hn] using H (catalan j)
  · intro k hk
    have e : a^(4-k)*a^k=a^4 := by rw [← pow_add, Nat.sub_add_cancel hk.2]
    rw [← ha, ← e, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hn), map_pow]
    exact pow_le_one₀ (apply_nonneg v.1 _) hv

end E0
namespace E0
open Polynomial

def W : WeierstrassCurve ℚ := ⟨0,0,0,-2,0⟩
private abbrev xA : A := coordEquiv Xc
private abbrev yA : A := coordEquiv Yc

private theorem wx0 : xA.val = x := pointMap_X x y curve_equation
private theorem wy0 : yA.val = y := pointMap_Y x y curve_equation
private theorem initial_x : xA.val.order = -2 ∧ xA.val.leadingCoeff = 1 := by
  rw [wx0]; exact window_initial 2 2
private theorem initial_y : yA.val.order = -3 ∧ yA.val.leadingCoeff = -1 := by
  rw [wy0,y,HahnSeries.order_neg,HahnSeries.leadingCoeff_neg]
  simp [(window_initial 3 (2:ℚ)).1,(window_initial 3 (2:ℚ)).2]

private theorem presentation (a : A) : ∃ p q : ℚ[X], a = aeval xA p + aeval xA q*yA := by
  obtain ⟨z,rfl⟩ := coordEquiv.surjective a
  refine ⟨z.re,z.im,?_⟩
  rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply,← map_mul,← map_add]
  congr 1
  rw [C_aeval,C_aeval]; apply QuadraticAlgebra.ext <;> simp [Yc]

private theorem equation : (W.map (algebraMap ℚ A)).toAffine.Equation xA yA := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have e : yA^2 = xA^3-2*xA := by
    apply Subtype.ext
    change yA.val^2 = xA.val^3-2*xA.val
    rw [wx0,wy0]; exact curve_equation
  norm_num [W,WeierstrassCurve.map]
  rw [show algebraMap ℚ A (2:ℚ) = 2 from map_ofNat ..]
  linear_combination e

/-- Every adelic disc family on the concrete curve satisfies this lower bound. -/
theorem height_lower {h : ℝ} (H : HeightLe 1 A h) :
    -(1/4:ℝ)*Real.log (529/96) - (3/4:ℝ)*Real.log 2 ≤ h := by
  have hC : W.c₄ = (96:ℤ) := by norm_num [W,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
  have hD : W.Δ = (512:ℤ) := by norm_num [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  have hb := height_gcd_lower W xA yA equation presentation initial_x initial_y 96 512 (by decide) hC hD H
  have hgcd : Int.gcd ((96:ℤ)^3) 512 = 512 := by decide
  rw [hgcd] at hb
  norm_num only [Int.cast_ofNat,Nat.cast_ofNat,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 96)] at hb
  rw [show (512:ℝ) = 2^9 by norm_num,Real.log_pow] at hb
  rw [Real.log_div (by norm_num) (by norm_num)]
  norm_num only [Nat.cast_ofNat] at hb
  linarith only [hb]
end E0
namespace E0
open Polynomial
variable {K : Type} [Field K]

private theorem lc_power (z : K⸨X⸩) (n : ℕ) : (z^n).leadingCoeff = z.leadingCoeff^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,HahnSeries.leadingCoeff_mul,ih,pow_succ]

private theorem lc_poly (z : K⸨X⸩) (ho : z.order = -2) (p : K[X]) (hp : p ≠ 0) :
    (aeval z p).leadingCoeff = p.leadingCoeff*z.leadingCoeff^p.natDegree := by
  let t := C p.leadingCoeff * X^p.natDegree
  have ht : t ≠ 0 := mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)) (pow_ne_zero _ X_ne_zero)
  have deg : t.natDegree = p.natDegree := by simp [t,leadingCoeff_ne_zero.mpr hp]
  have eql : p = p.eraseLead+t := p.eraseLead_add_C_mul_X_pow.symm
  have lead : (aeval z p).leadingCoeff = (aeval z t).leadingCoeff := by
    rw [eql,map_add]
    by_cases hz : p.eraseLead = 0
    · simp [hz]
    · apply HahnSeries.leadingCoeff_add_eq_right
      rw [poly_order z ho p.eraseLead hz,poly_order z ho t ht,deg,WithTop.coe_lt_coe]
      have hd := p.lt_natDegree_of_mem_eraseLead_support (natDegree_mem_support_of_nonzero hz)
      omega
  rw [lead]
  simp only [t,map_mul,aeval_C,map_pow,aeval_X,HahnSeries.leadingCoeff_mul,lc_power,
    LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.leadingCoeff_of_single]

private theorem equal_order {f g : K⸨X⸩} (e : f.orderTop = g.orderTop) : f.order = g.order := by
  by_cases hf : f = 0
  · subst f
    have hg := HahnSeries.orderTop_eq_top.mp (e.symm.trans HahnSeries.orderTop_zero)
    rw [hg]
  · have hg : g ≠ 0 := by rintro rfl; exact hf (HahnSeries.orderTop_eq_top.mp (e.trans HahnSeries.orderTop_zero))
    exact WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hf).trans
      (e.trans (HahnSeries.order_eq_orderTop_of_ne_zero hg).symm))

private theorem compare_points (X₁ Y₁ X₂ Y₂ : K⸨X⸩) (h₁ : X₁.order = -2)
    (h₂ : X₂.order = -2) (j₁ : Y₁.order = -3) (j₂ : Y₂.order = -3)
    (lx : X₁.leadingCoeff = X₂.leadingCoeff) (ly : Y₁.leadingCoeff = Y₂.leadingCoeff)
    (p q : K[X]) :
    let u := aeval X₁ p + aeval X₁ q*Y₁
    let v := aeval X₂ p + aeval X₂ q*Y₂
    u.order = v.order ∧ u.leadingCoeff = v.leadingCoeff := by
  dsimp only
  have yord (y : K⸨X⸩) (hy : y.order = -3) : y.orderTop = ((-3:ℤ) : WithTop ℤ) := by
    have hn : y ≠ 0 := by rintro rfl; simp at hy
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hn,hy]
  have addord (s t : K⸨X⸩) (h : s.orderTop < t.orderTop) :
      (s+t).order = s.order ∧ (s+t).leadingCoeff = s.leadingCoeff := by
    have e := HahnSeries.orderTop_add_eq_left h
    exact ⟨equal_order e,HahnSeries.leadingCoeff_add_eq_left h⟩
  have compareP (r : K[X]) : (aeval X₁ r).orderTop = (aeval X₂ r).orderTop ∧
      (aeval X₁ r).leadingCoeff = (aeval X₂ r).leadingCoeff := by
    by_cases hr : r = 0
    · simp [hr]
    · exact ⟨(poly_order X₁ h₁ r hr).trans (poly_order X₂ h₂ r hr).symm,
        by rw [lc_poly X₁ h₁ r hr,lc_poly X₂ h₂ r hr,lx]⟩
  have P := compareP p
  have Q := compareP q
  have R : (aeval X₁ q*Y₁).orderTop = (aeval X₂ q*Y₂).orderTop := by
    rw [HahnSeries.orderTop_mul,HahnSeries.orderTop_mul,Q.1,yord _ j₁,yord _ j₂]
  have S : (aeval X₁ q*Y₁).leadingCoeff = (aeval X₂ q*Y₂).leadingCoeff := by
    rw [HahnSeries.leadingCoeff_mul,HahnSeries.leadingCoeff_mul,Q.2,ly]
  by_cases hz : p = 0
  · simp only [hz,map_zero,zero_add]; exact ⟨equal_order R,S⟩
  by_cases hq : q = 0
  · simp only [hq,map_zero,zero_mul,add_zero]; exact ⟨equal_order P.1,P.2⟩
  have ne : (aeval X₁ p).orderTop ≠ (aeval X₁ q*Y₁).orderTop := by
    rw [HahnSeries.orderTop_mul,poly_order X₁ h₁ p hz,poly_order X₁ h₁ q hq,
      yord _ j₁,← WithTop.coe_add,ne_eq,WithTop.coe_eq_coe]; omega
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨a,b⟩ := addord _ _ lt
    obtain ⟨c,d⟩ := addord _ _ (P.1 ▸ R ▸ lt : (aeval X₂ p).orderTop < (aeval X₂ q*Y₂).orderTop)
    rw [a,b,c,d]; exact ⟨equal_order P.1,P.2⟩
  · obtain ⟨a,b⟩ := addord _ _ gt
    obtain ⟨c,d⟩ := addord _ _ (P.1 ▸ R ▸ gt : (aeval X₂ q*Y₂).orderTop < (aeval X₂ p).orderTop)
    rw [add_comm (aeval X₁ p),add_comm (aeval X₂ p),a,b,c,d]
    exact ⟨equal_order R,S⟩

variable [Algebra ℚ K]

private theorem initial_of_point (ι : A →ₐ[ℚ] K⸨X⸩) (μ : K) (hn : μ ≠ 0)
    (hx : (ι xA).order = -2 ∧ (ι xA).leadingCoeff = μ^(-2:ℤ))
    (hy : (ι yA).order = -3 ∧ (ι yA).leadingCoeff = -(μ^(-3:ℤ))) (a : A) :
    (ι a).order = a.val.order ∧ (ι a).leadingCoeff = μ^a.val.order * algebraMap ℚ K a.val.leadingCoeff := by
  let ψ := (chart μ hn).comp A.val
  have hs (a : A) : (ψ a).order = a.val.order ∧
      (ψ a).leadingCoeff = μ^a.val.order * algebraMap ℚ K a.val.leadingCoeff := chart_initial μ hn a.val
  have Hx := hs xA
  have Hy := hs yA
  rw [initial_x.1,initial_x.2,map_one,mul_one] at Hx
  rw [initial_y.1,initial_y.2,map_neg,map_one,mul_neg_one] at Hy
  obtain ⟨p,q,ha⟩ := presentation a
  have imageForm (φ : A →ₐ[ℚ] K⸨X⸩) : φ a = aeval (φ xA) (p.map (algebraMap ℚ K)) +
      aeval (φ xA) (q.map (algebraMap ℚ K))*φ yA := by
    have cp : (algebraMap K K⸨X⸩).comp (algebraMap ℚ K) =
        φ.toRingHom.comp (algebraMap ℚ A) := Subsingleton.elim .. 
    rw [ha,map_add,map_mul]; exact congrArg₂ (· + ·) (map_aeval_eq_aeval_map cp p xA)
      (congrArg (· * φ yA) (map_aeval_eq_aeval_map cp q xA))
  have c := compare_points (ι xA) (ι yA) (ψ xA) (ψ yA) hx.1 Hx.1 hy.1 Hy.1
    (hx.2.trans Hx.2.symm) (hy.2.trans Hy.2.symm) (p.map (algebraMap ℚ K)) (q.map (algebraMap ℚ K))
  change _ ∧ _ at c
  have e : (ι a).order = (ψ a).order ∧ (ι a).leadingCoeff = (ψ a).leadingCoeff := by
    rw [imageForm ι,imageForm ψ]; exact c
  exact ⟨e.1.trans (hs a).1,e.2.trans (hs a).2⟩

end E0
namespace E0
variable {K : Type} [Field K] [Algebra ℚ K]

private theorem span_product (ι : A →ₐ[ℚ] K⸨X⸩) {u w : K⸨X⸩}
    (hu : u ∈ Submodule.span K (Set.range ι)) (hw : w ∈ Submodule.span K (Set.range ι)) :
    u*w ∈ Submodule.span K (Set.range ι) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,rfl⟩ := hu
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b,rfl⟩ := hw
      exact Submodule.subset_span ⟨a*b,map_mul ι a b⟩
    | zero => simp
    | add _ _ _ _ h j => simpa [mul_add] using Submodule.add_mem _ h j
    | smul c w _ h =>
      have H := (Submodule.span K (Set.range ι)).smul_mem c h
      rw [← HahnSeries.C_mul_eq_smul] at H ⊢
      convert H using 1; ring
  | zero => simp
  | add _ _ _ _ h j => simpa [add_mul] using Submodule.add_mem _ h j
  | smul c u _ h =>
    have H := (Submodule.span K (Set.range ι)).smul_mem c h
    rw [← HahnSeries.C_mul_eq_smul] at H ⊢
    rwa [mul_assoc]

/-- Build an archive disc from monic bounded generators in a translated Weierstrass chart. -/
private theorem disc_from_equation (v : AbsoluteValue K ℝ) (μ : K) (hn : μ ≠ 0)
    (f g : K⸨X⸩) (r s t B : K)
    (hf : f.order = -2 ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1)
    (hg : g.order = -3 ∧ g.leadingCoeff = 1 ∧ ∀ n, v (g.coeff n) ≤ 1)
    (hb : ∀ n, v ((f^2-L B).coeff n) ≤ 1)
    (he : let u := L (μ^(-2:ℤ))*f+L r
          let w := L (-(μ^(-3:ℤ)))*g+L s*f+L t
          w^2 = u^3-2*u) :
    ∃ ι : A →ₐ[ℚ] K⸨X⸩, IsDisc 1 v ι μ := by
  let u := L (μ^(-2:ℤ))*f+L r
  let w := L (-(μ^(-3:ℤ)))*g+L s*f+L t
  let ι := (pointMap u w he).comp coordEquiv.symm.toAlgHom
  have ix : ι xA = u := by simp [ι,xA,pointMap_X]
  have iy : ι yA = w := by simp [ι,yA,pointMap_Y]
  have f₂ : f.coeff (-2) = 1 := by simpa only [HahnSeries.leadingCoeff_eq,hf.1] using hf.2.1
  have g₃ : g.coeff (-3) = 1 := by simpa only [HahnSeries.leadingCoeff_eq,hg.1] using hg.2.1
  have fl (n : ℤ) (h : n < -2) : f.coeff n = 0 := HahnSeries.coeff_eq_zero_of_lt_order (hf.1 ▸ h)
  have gl (n : ℤ) (h : n < -3) : g.coeff n = 0 := HahnSeries.coeff_eq_zero_of_lt_order (hg.1 ▸ h)
  have uc : u.coeff (-2) = μ^(-2:ℤ) := by
    simp only [u,HahnSeries.coeff_add,scaled_coeff,f₂,mul_one,const_coeff _ _ (by decide : (-2:ℤ)≠0),add_zero]
  have wc : w.coeff (-3) = -(μ^(-3:ℤ)) := by
    simp only [w,HahnSeries.coeff_add,scaled_coeff,g₃,fl _ (by decide : (-3:ℤ)< -2),mul_zero,mul_one,
      const_coeff _ _ (by decide : (-3:ℤ)≠0),add_zero]
  have uo : u.order = -2 := order_of_first (uc.trans_ne (zpow_ne_zero _ hn)) (by
    intro j hj; simp only [u,HahnSeries.coeff_add,scaled_coeff,fl j hj,const_coeff _ j (by omega),mul_zero,add_zero])
  have wo : w.order = -3 := order_of_first (wc.trans_ne (neg_ne_zero.mpr (zpow_ne_zero _ hn))) (by
    intro j hj; simp only [w,HahnSeries.coeff_add,scaled_coeff,fl j (by omega),gl j hj,const_coeff _ j (by omega),mul_zero,add_zero])
  refine ⟨ι,hn,initial_of_point ι μ hn (ix ▸ ⟨uo,by rwa [HahnSeries.leadingCoeff_eq,uo]⟩)
    (iy ▸ ⟨wo,by rwa [HahnSeries.leadingCoeff_eq,wo]⟩),?_⟩
  let S := Submodule.span K (Set.range ι)
  have inC (b : K) : L b ∈ S := by
    have hv := S.smul_mem b (Submodule.subset_span (s:=Set.range ι) ⟨1,map_one ι⟩)
    simpa only [← HahnSeries.C_mul_eq_smul,mul_one,L,LaurentSeries.algebraMap_apply] using hv
  have scale (b : K) {z : K⸨X⸩} (h : z ∈ S) : L b*z ∈ S := span_product ι (inC b) h
  have fu : L (μ^(-2:ℤ))*f ∈ S := by
    have H := S.sub_mem (Submodule.subset_span ⟨xA,ix⟩) (inC r)
    simpa [u] using H
  have ff : f ∈ S := by
    have H := scale ((μ^(-2:ℤ))⁻¹) fu
    simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ (zpow_ne_zero _ hn),map_one,one_mul] using H
  have gw : L (-(μ^(-3:ℤ)))*g ∈ S := by
    have H := S.sub_mem (S.sub_mem (Submodule.subset_span ⟨yA,iy⟩) (inC t)) (scale s ff)
    simpa [w] using H
  have gg : g ∈ S := by
    have H := scale ((-(μ^(-3:ℤ)))⁻¹) gw
    simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ (neg_ne_zero.mpr (zpow_ne_zero _ hn)),map_one,one_mul] using H
  have fne : f ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hf.2.1.trans_ne one_ne_zero)
  have sqo : (f^2).order = -4 := by rw [HahnSeries.order_pow,hf.1]; decide
  have sql : (f^2).leadingCoeff = 1 := by rw [lc_power,hf.2.1,one_pow]
  have fc : (f^2-L B).coeff (-4) = 1 := by
    simp only [HahnSeries.coeff_sub,const_coeff _ _ (by decide : (-4:ℤ)≠0),sub_zero]
    simpa only [HahnSeries.leadingCoeff_eq,sqo] using sql
  have fo := order_of_first (fc.trans_ne one_ne_zero) (by
    intro j hj; rw [HahnSeries.coeff_sub,const_coeff _ j (by omega),
      HahnSeries.coeff_eq_zero_of_lt_order (sqo ▸ hj),sub_zero])
  intro k hk
  have h₁ := hk.1
  have h₂ := hk.2
  interval_cases k
  · exact ⟨f,ff,hf⟩
  · exact ⟨g,gg,hg⟩
  · exact ⟨_,S.sub_mem (by simpa [pow_two] using span_product ι ff ff) (inC B),fo,
      by rwa [HahnSeries.leadingCoeff_eq,fo],hb⟩
end E0
namespace E0
variable {K : Type} [Field K] [NumberField K]

/-- The square root with constant coefficient one of 1 + T^4. -/
private def rootSeries : K⸨X⸩ := 2*discUnit (1/4:K)-1

private theorem root_sq : (rootSeries : K⸨X⸩)^2 = 1+mon 4 := by
  have e := unit_sq (1/4:K)
  have h : algebraMap K K⸨X⸩ (1/4:K) = (1/4:K⸨X⸩) := by rw [map_div₀,map_one,map_ofNat]
  rw [h] at e
  unfold rootSeries
  have : CharZero K⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=K)).injective
  linear_combination (norm := ring_nf) 4*e

omit [NumberField K] in
private theorem root_coeff (i : ℤ) : (rootSeries : K⸨X⸩).coeff i =
    2*(discUnit (1/4:K)).coeff i - (if i=0 then 1 else 0) := by
  unfold rootSeries
  rw [two_mul,HahnSeries.coeff_sub,HahnSeries.coeff_add,two_mul,HahnSeries.coeff_one]
  split_ifs <;> rfl

private theorem root_initial : (rootSeries : K⸨X⸩).coeff 0 = 1 ∧
    (rootSeries : K⸨X⸩).coeff 4 = 1/2 ∧ ∀ i < 0, (rootSeries : K⸨X⸩).coeff i = 0 := by
  refine ⟨by rw [root_coeff,unit_zero]; norm_num,?_,?_⟩
  · rw [root_coeff,show (4:ℤ) = 4*((1:ℕ):ℤ) by norm_num,unit_four]
    norm_num [coeff_branch_succ]
  · intro i hi; simp [root_coeff,unit_coeff,hi,hi.ne]

omit [NumberField K] in
private theorem root_other (v : InfinitePlace K) (i : ℤ) (hi : i ≠ 0) :
    v.1 ((rootSeries : K⸨X⸩).coeff i) ≤ 1/2 := by
  rw [root_coeff,ite_eq_right_iff.mpr (fun h => (hi h).elim),sub_zero,map_mul,show v.1 (2:K)=2 from v.map_natCast 2]
  by_cases h : ∃ j : ℕ, i = 4*(j:ℤ)
  · obtain ⟨j,rfl⟩ := h
    cases j with
    | zero => simp at hi
    | succ j =>
      rw [unit_four,coeff_branch_succ,map_mul,map_pow,map_neg_eq_map,map_neg_eq_map,
        map_div₀,map_one,show v.1 (4:K)=4 from v.map_natCast 4,show v.1 (catalan j : K)=_ from v.map_natCast _]
      have hc : (catalan j : ℝ) ≤ 4^j := by exact_mod_cast
        (catalan_eq_centralBinom_div j ▸ (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow j))
      calc
        2*((1/4:ℝ)^(j+1)*(catalan j:ℝ)) ≤ 2*((1/4:ℝ)^(j+1)*4^j) := by gcongr
        _ = 1/2 := by rw [pow_succ,mul_right_comm,← mul_pow]; norm_num
  · rw [unit_away _ _ h,map_zero,mul_zero]; norm_num

omit [NumberField K] in
private theorem pair_coeff_bound (v : InfinitePlace K) {i j : ℤ} (hij : i ≠ j) (n : ℤ) :
    v.1 (((mon i + mon j : K⸨X⸩)).coeff n) ≤ 1 := by
  by_cases h : n = i <;> by_cases t : n = j
  · exact False.elim (hij (h.symm.trans t))
  all_goals simp [mon,HahnSeries.coeff_add,h,t,hij,Ne.symm hij]

/-- Exact archimedean certificate, with quartic radius 2. -/
theorem algebraic_infinite_disc (v : InfinitePlace K) (a : K) (ha : a^4=2) :
    ∃ ι : A →ₐ[ℚ] K⸨X⸩, IsDisc 1 v.1 ι a := by
  have hn : a ≠ 0 := by rintro rfl; norm_num at ha
  let f : K⸨X⸩ := mon (-2) + mon 2
  let g : K⸨X⸩ := (mon (-3)-mon 1)*rootSeries
  have m0 : (mon 0 : K⸨X⸩) = 1 := rfl
  have f4 : f^2 - L (2:K) = (mon (-4)+mon 4 : K⸨X⸩) := by
    rw [show L (2:K) = 2 from map_ofNat ..]
    simp [f,pow_two,mul_add,add_mul,mon_mul,m0]; ring
  have eq : g^2 = f^3 - 4*f := by
    rw [show g^2 = (mon (-3)-mon 1)^2 * (rootSeries : K⸨X⸩)^2 from mul_pow ..,root_sq]
    simp [f,pow_succ,sub_mul,mul_sub,add_mul,mul_add,mon_mul,m0]; ring
  have fc : f.coeff (-2) = 1 := by simp [f,mon,HahnSeries.coeff_add]
  have fo : f.order = -2 := order_of_first (fc.trans_ne one_ne_zero) (by
    intro n h; simp [f,mon,HahnSeries.coeff_add,h.ne,show n≠2 by omega])
  have gc (n : ℤ) : g.coeff n = (rootSeries : K⸨X⸩).coeff (n+3)-rootSeries.coeff (n-1) := by
    simp [g,sub_mul,mon,HahnSeries.coeff_sub,HahnSeries.coeff_single_mul]
  have gc₃ : g.coeff (-3) = 1 := by rw [gc]; norm_num [root_initial.1,root_initial.2.2]
  have go : g.order = -3 := order_of_first (gc₃.trans_ne one_ne_zero) (by
    intro n h; rw [gc,root_initial.2.2 _ (by omega),root_initial.2.2 _ (by omega),sub_zero])
  apply disc_from_equation v.1 a hn f g 0 0 0 2
  · refine ⟨fo,by rwa [HahnSeries.leadingCoeff_eq,fo],?_⟩
    exact pair_coeff_bound v (by decide : (-2:ℤ) ≠ 2)
  · refine ⟨go,by rwa [HahnSeries.leadingCoeff_eq,go],?_⟩
    intro n
    by_cases h₃ : n = -3
    · subst n; rw [gc₃,map_one]
    by_cases h₁ : n = 1
    · subst n; rw [gc]; norm_num [root_initial.1,root_initial.2.1,map_div₀,
        show v.1 (2:K)=2 from v.map_natCast 2,show (1/2:K)-1= -(1/2) by ring]
    · rw [gc]
      apply (v.1.sub_le_add ..).trans
      linarith only [root_other v (n+3) (by omega),root_other v (n-1) (by omega)]
  · rw [f4]; exact pair_coeff_bound v (by decide : (-4:ℤ) ≠ 4)
  · dsimp only
    have mapA : L a^4 = (2:K⸨X⸩) := by rw [← map_pow,ha,map_ofNat]
    have an : L a ≠ 0 := (map_ne_zero _).mpr hn
    simp only [map_zero,map_neg,map_zpow₀,zero_mul,add_zero,neg_mul,neg_sq,mul_pow]
    rw [eq]
    norm_num
    field_simp [an]
    linear_combination 2*f*mapA

end E0
namespace E0
section FlexSeries
/-- The integral parameter expansion for Y² + a X Y + b Y = X³. -/
private def flexCoeff {R : Type} [CommRing R] (a b : R) : ℕ → R
  | 0 => -a
  | n+1 => -a*flexCoeff a b n -
      ∑ i : Fin (n+1), flexCoeff a b i * flexCoeff a b (n-i) - (if n=1 then b else 0)
termination_by n => n
decreasing_by all_goals omega

private def flexPart {R : Type} [CommRing R] (a b : R) : PowerSeries R :=
  PowerSeries.mk (flexCoeff a b)

open PowerSeries in
private theorem flexPart_eq {R : Type} [CommRing R] (a b : R) :
    let F := flexPart a b
    F = -C a - (C a*F+F^2)*X - C b*X^2 := by
  dsimp only
  ext n
  cases n with
  | zero => simp [flexPart,flexCoeff,coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [map_sub,map_sub,map_neg,coeff_C,ite_eq_right_iff.mpr (by omega),neg_zero,
      show (C a*flexPart a b+flexPart a b^2)*X = (C a*flexPart a b+flexPart a b^2)*X^1 by rw [pow_one],
      coeff_mul_X_pow,map_add,coeff_C_mul,coeff_C_mul_X_pow,pow_two,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [flexPart,coeff_mk]
    rw [flexCoeff]
    have sumEq := Fin.sum_univ_eq_sum_range (fun i : ℕ => flexCoeff a b i * flexCoeff a b (n-i)) (n+1)
    rw [sumEq]
    have hiff : n+1=2 ↔ n=1 := by omega
    rw [if_congr hiff rfl rfl]
    ring

open PowerSeries in
private theorem flex_unit_eq {R : Type} [CommRing R] (a b : R) :
    let F := 1+flexPart a b*X
    F^2 = (1-C a*X)*F-C b*X^3 := by
  linear_combination X*(flexPart_eq a b)

open PowerSeries in
private theorem local_flex_chart {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (A₁ A₃ : K) (ha : v A₁ ≤ 1) (hb : v A₃ ≤ 1) :
    ∃ f g : K⸨X⸩,
    (f.order = -2 ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1) ∧
    (g.order = -3 ∧ g.leadingCoeff = 1 ∧ ∀ n, v (g.coeff n) ≤ 1) ∧
    (∀ n, v ((f^2).coeff n) ≤ 1) ∧
    g^2-L A₁*f*g-L A₃*g=f^3 := by
  let O : Subring K := {
    carrier := {a | v a ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := fun {a b} ha hb => (v.add_le a b).trans (max_le ha hb)
    neg_mem' := fun {a} ha => by simpa using ha
    mul_mem' := fun {a b} ha hb => by
      change v (a*b) ≤ 1
      rw [map_mul]; exact (mul_le_mul_of_nonneg_right ha (v.1.nonneg b)).trans (by rw [one_mul]; exact hb) }
  let a : O := ⟨A₁,ha⟩
  let b : O := ⟨A₃,hb⟩
  let p : O⟦X⟧ := 1+flexPart a b*X
  let φ := (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map O.subtype)
  let z : K⸨X⸩ := φ p
  have hz : z^2 = (1-L A₁*mon 1)*z - L A₃*mon 3 := by
    have e := congrArg φ (flex_unit_eq a b)
    change φ (p^2) = φ ((1-C a*X)*p-C b*X^3) at e
    dsimp only [z,φ]
    norm_num only [φ,RingHom.comp_apply,map_pow,map_sub,map_mul,map_one,map_C,map_X,
      HahnSeries.ofPowerSeries_C,HahnSeries.ofPowerSeries_X,HahnSeries.ofPowerSeries_X_pow,
      ← LaurentSeries.algebraMap_apply,HahnSeries.single_pow,nsmul_eq_mul,mul_one,one_pow,mon,a,b,Nat.cast_ofNat] at e
    exact e
  have hcoeff (s : O⟦X⟧) (n : ℤ) : v ((φ s).coeff n) ≤ 1 := by
    change v (((PowerSeries.map O.subtype s : K⟦X⟧) : K⸨X⸩).coeff n) ≤ 1
    rw [PowerSeries.coeff_coe]
    split_ifs
    · simp
    · rw [coeff_map]; exact (coeff _ s).property
  have hz0 : z.coeff 0 = 1 := by
    change (((PowerSeries.map O.subtype p : K⟦X⟧):K⸨X⸩).coeff 0) = 1
    rw [PowerSeries.coeff_coe]; norm_num only [Int.lt_irrefl,ite_false,Int.natAbs_zero,coeff_map]
    simp [p,coeff_zero_eq_constantCoeff]
  have hneg (i : ℤ) (hi : i < 0) : z.coeff i = 0 := by
    change (((PowerSeries.map O.subtype p : K⟦X⟧):K⸨X⸩).coeff i) = 0
    simp [PowerSeries.coeff_coe,hi]
  have data (n : ℤ) :
      (mon n*z).order = n ∧ (mon n*z).leadingCoeff = 1 ∧ ∀ i, v ((mon n*z).coeff i) ≤ 1 := by
    have c (i : ℤ) : (mon n*z).coeff i = z.coeff (i-n) := by simp [mon,HahnSeries.coeff_single_mul]
    have co : (mon n*z).coeff n = 1 := by rw [c,sub_self,hz0]
    have ord := order_of_first (co.trans_ne one_ne_zero) (by intro j h; rw [c,hneg _ (by omega)])
    exact ⟨ord,by rwa [HahnSeries.leadingCoeff_eq,ord],fun i => by rw [c]; exact hcoeff p _⟩
  refine ⟨mon (-2)*z,mon (-3)*z,data _,data _,?_,?_⟩
  · intro n
    rw [mul_pow,show (mon (-2):K⸨X⸩)^2 = mon (-4) by rw [pow_two,mon_mul]; rfl,← map_pow φ]
    simp only [mon,HahnSeries.coeff_single_mul,one_mul]
    exact hcoeff (p^2) (n-(-4))
  · let T : K⸨X⸩ := mon (-1)
    have hT : T ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have two : (mon (-2):K⸨X⸩) = T^2 := by dsimp [T]; rw [pow_two,mon_mul]; rfl
    have three : (mon (-3):K⸨X⸩) = T^3 := by rw [pow_succ,← two,show T = mon (-1) from rfl,mon_mul]; rfl
    have one : (mon 1:K⸨X⸩) = T⁻¹ := by
      apply eq_inv_of_mul_eq_one_left; rw [show T = mon (-1) from rfl,mon_mul]; rfl
    have pos3 : (mon 3:K⸨X⸩) = (mon 1)^3 := by
      simp only [pow_succ,pow_zero,one_mul,mon_mul]; rfl
    rw [pos3,one] at hz
    rw [two,three]
    linear_combination (norm := (field_simp; ring)) -(T^6*z)*hz

end FlexSeries
end E0
namespace E0
private theorem flex_field :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (a r s t : K),
    a^4=2 ∧ 3*(r^2-2)^2=16 ∧ s^2=3*r ∧ 2*s*t=3*r^2-2 ∧ t^2=r^3-2*r := by
  classical
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (2:AlgebraicClosure ℚ) (by decide : 0 < 4)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (3:AlgebraicClosure ℚ) (by decide : 0 < 2)
  have dn : d ≠ 0 := by intro h; norm_num [h] at hd
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (2+4/d:AlgebraicClosure ℚ) (by decide : 0 < 2)
  have p : 3*(r^2-2)^2=16 := by rw [hr,add_sub_cancel_left]; rw [div_pow,hd]; norm_num
  have rn : r ≠ 0 := by intro h; norm_num [h] at p
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (3*r:AlgebraicClosure ℚ) (by decide : 0 < 2)
  have sn : s ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hs; exact (mul_ne_zero (by norm_num) rn) hs.symm
  let t := (3*r^2-2)/(2*s)
  have ht : 2*s*t=3*r^2-2 := by exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) sn)
  have hq : t^2 = r^3-2*r := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (by norm_num : (2:AlgebraicClosure ℚ) ≠ 0) sn)))
    rw [← mul_pow,ht]
    linear_combination -p - 4*(r^3-2*r)*hs
  let S : Finset (AlgebraicClosure ℚ) := {a,r,s,t}
  let K := IntermediateField.adjoin ℚ (S:Set (AlgebraicClosure ℚ))
  let _ : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun v _ => Algebra.IsIntegral.isIntegral v)
  let _ : NumberField K := {}
  have inK (x : AlgebraicClosure ℚ) (h : x ∈ S) : x ∈ K := IntermediateField.subset_adjoin _ _ h
  exact ⟨K,inferInstance,inferInstance,⟨a,inK a (by simp [S])⟩,⟨r,inK r (by simp [S])⟩,
    ⟨s,inK s (by simp [S])⟩,⟨t,inK t (by simp [S])⟩,Subtype.ext ha,Subtype.ext p,
    Subtype.ext hs,Subtype.ext ht,Subtype.ext hq⟩

private theorem flex_integrality {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (a r s t : K) (ha : a^4=2) (hp : 3*(r^2-2)^2=16) (hs : s^2=3*r)
    (ht : t^2=r^3-2*r) (hv : v (2:K) < 1) :
    v (2*s/a^3) ≤ 1 ∧ v (2*t/(a^3)^3) ≤ 1 := by
  have natv (n : ℕ) : v.1 (n:K) ≤ 1 :=
    (show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one (by simp) (map_one v.1)
  have hn : a ≠ 0 := by rintro rfl; norm_num at ha
  have apos := v.1.pos hn
  have h2 : v.1 (2:K) = v.1 a ^ 4 := by rw [← map_pow,ha]
  have v₃ : v.1 (3:K) = 1 := by
    apply le_antisymm (natv 3)
    have H := v.add_le (3:K) (-2)
    rw [show (3:K)+ -2 = 1 by ring,map_one,map_neg_eq_map] at H
    exact (le_max_iff.mp H).resolve_right (not_le_of_gt hv)
  have small : v.1 a ≤ 1 := by
    apply le_of_not_gt; intro lt
    exact hv.le.not_gt ((one_lt_pow₀ lt (by decide : 4≠0)).trans_eq h2.symm)
  have hr2 : v.1 (r^2-2)=v.1 a^8 := by
    have e := congrArg v.1 hp
    change v.1 (3*(r^2-2)^2)=v.1 16 at e
    rw [map_mul,v₃,one_mul,map_pow,show (16:K) = 2^4 by norm_num,map_pow,h2] at e
    apply (pow_left_inj₀ (v.1.nonneg _) (by positivity) (by decide : 2≠0)).mp
    simpa only [← pow_mul] using e
  have hr : v.1 r ≤ v.1 a^2 := by
    apply (pow_le_pow_iff_left₀ (v.1.nonneg _) (by positivity) (by decide : 2≠0)).mp
    rw [← map_pow,show r^2 = (r^2-2)+2 by ring]
    apply (show v.1 ((r^2-2)+2) ≤ max (v.1 (r^2-2)) (v.1 2) from v.add_le ..).trans
    rw [h2,hr2,← pow_mul]
    exact max_le (pow_le_pow_of_le_one (v.1.nonneg _) small (by decide)) le_rfl
  have hsr : v.1 s ≤ 1 := by
    have e := congrArg v.1 hs
    change v.1 (s^2)=v.1 (3*r) at e
    rw [map_pow,map_mul,v₃,one_mul] at e
    have h := e.le.trans (hr.trans (pow_le_one₀ (v.1.nonneg _) small))
    nlinarith only [h,sq_nonneg (v.1 s-1)]
  have htt : v.1 t ≤ v.1 a^5 := by
    apply (pow_le_pow_iff_left₀ (v.1.nonneg _) (by positivity) (by decide : 2≠0)).mp
    rw [← map_pow,ht,show r^3-2*r = r*(r^2-2) by ring,map_mul,hr2]
    calc
      _ ≤ v.1 a^2*v.1 a^8 := by gcongr
      _ = _ := by ring
  change v.1 _ ≤ 1 ∧ v.1 _ ≤ 1
  simp only [map_div₀,map_mul,map_pow,h2]
  constructor
  · apply (div_le_one (by positivity)).2
    calc
      _ ≤ v.1 a^4*1 := by gcongr
      _ ≤ v.1 a^3 := by rw [mul_one]; exact pow_le_pow_of_le_one (v.1.nonneg _) small (by decide)
  · apply (div_le_one (by positivity)).2
    calc
      _ ≤ v.1 a^4*v.1 a^5 := by gcongr
      _ = _ := by ring

end E0
namespace E0
private theorem flex_translate {k : Type} [Field k] (u r s t f g : k) (hu : u ≠ 0)
    (hs : s^2=3*r) (hst : 2*s*t=3*r^2-2) (ht : t^2=r^3-2*r)
    (eq : g^2-(2*s/u)*f*g-(2*t/u^3)*g=f^3) :
    (-(u^3)*g+(u^2*s)*f+t)^2 = (u^2*f+r)^3-2*(u^2*f+r) := by
  linear_combination (norm := (field_simp; ring)) u^6*eq+(u^4*f^2)*hs+(u^2*f)*hst+ht

private theorem finite_optimal {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (a r s t : K) (ha : a^4=2) (hp : 3*(r^2-2)^2=16) (hs : s^2=3*r)
    (hst : 2*s*t=3*r^2-2) (ht : t^2=r^3-2*r) :
    ∃ ι : A →ₐ[ℚ] K⸨X⸩, IsDisc 1 v.1 ι ((a^3)⁻¹) := by
  have hn : a ≠ 0 := by rintro rfl; norm_num at ha
  let u := a^3
  have hu : u ≠ 0 := pow_ne_zero _ hn
  by_cases h₂ : v (2:K) < 1
  · obtain ⟨hA,hB⟩ := flex_integrality v a r s t ha hp hs ht h₂
    obtain ⟨f,g,hf,hg,hb,he⟩ := local_flex_chart v (2*s/u) (2*t/u^3) hA hB
    apply disc_from_equation v.1 u⁻¹ (inv_ne_zero hu) f g r (u^2*s) t 0 hf hg (by intro n; rw [map_zero,sub_zero]; exact hb n)
    dsimp only
    have nh : L u ≠ 0 := (map_ne_zero _).mpr hu
    have e₁ := congrArg L hs
    have e₂ := congrArg L hst
    have e₃ := congrArg L ht
    change _ = _ at e₁ e₂ e₃
    simp only [map_pow,map_mul,map_sub,map_ofNat] at e₁ e₂ e₃
    simp only [map_div₀,map_mul,map_ofNat,map_pow] at he
    have R := flex_translate (L u) (L r) (L s) (L t) f g nh e₁ e₂ e₃ he
    have e2 : (u⁻¹)^(-2:ℤ) = u^2 := by simp
    have e3 : (u⁻¹)^(-3:ℤ) = u^3 := by simp
    simp only [e2,e3,map_neg,map_mul,map_pow]
    exact R
  · have natv (n : ℕ) : v.1 (n:K) ≤ 1 :=
      (show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one (by simp) (map_one v.1)
    have h₂' : v.1 (2:K)=1 := le_antisymm (natv 2) (le_of_not_gt h₂)
    have h₄ : v.1 a^4=1 := by rw [← map_pow,ha,h₂']
    have hva : v.1 a=1 := (pow_left_inj₀ (v.1.nonneg a) zero_le_one (by decide : 4≠0)).mp (by simpa using h₄)
    refine ⟨_,isDisc_of_catalan v.1 _ (inv_ne_zero hu) ?_⟩
    intro j
    simpa only [map_mul,map_pow,map_inv₀,h₂',u,hva,one_pow,inv_one,one_mul] using natv (catalan j)

/-- A single finite field of constants contains both charts. At infinity μ⁴=2,
and at the dyadic places ν has the maximal discriminant-permitted size. -/
theorem height_upper : HeightLe 1 A (-Real.log 2) := by
  obtain ⟨K,_,_,a,r,s,t,ha,hp,hs,hst,ht⟩ := flex_field
  have hn : a ≠ 0 := by rintro rfl; norm_num at ha
  have hν : (a^3)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hn)
  refine ⟨K,inferInstance,inferInstance,inferInstance,fun _ => a,fun _ => (a^3)⁻¹,
    fun v => algebraic_infinite_disc v a ha,fun v => finite_optimal v a r s t ha hp hs hst ht,
    FinitePlace.hasFiniteMulSupport hν,?_⟩
  have hp' := NumberField.prod_abs_eq_one hν
  have nz := hp'.trans_ne one_ne_zero
  have eq := congrArg Real.log hp'
  rw [Real.log_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
      Real.log_prod (f:=fun v : InfinitePlace K => (v ((a^3)⁻¹))^v.mult)
        (fun v _ => pow_ne_zero _ ((map_ne_zero v.1).mpr hν)),
      Real.log_finprod (fun (v : FinitePlace K) => FinitePlace.pos_iff.mpr hν),Real.log_one] at eq
  have hlog (v : InfinitePlace K) : Real.log (v a) = Real.log 2/4 := by
    have h := congrArg Real.log (root_norm a ha v)
    rw [Real.log_pow] at h; norm_num at h; linarith
  simp only [Real.log_pow,map_inv₀,map_pow,Real.log_inv,hlog] at eq ⊢
  simp only [← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq] at eq ⊢
  norm_num only [Nat.cast_ofNat] at eq ⊢
  linarith only [eq]

/-- The scaling invariant at every finite place of every constant extension of E0. -/
theorem finite_scale_bound {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    {ι : A →ₐ[ℚ] K⸨X⸩} {ν : K} (H : IsDisc 1 v.1 ι ν) :
    v ν^4*v (2:K)^3 ≤ 1 := by
  have d : W.Δ = 512 := by
    norm_num [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  have h := (finite_disc_invariants W xA yA equation presentation initial_x initial_y v H).2
  rw [d,map_ofNat,show (512:K) = (2:K)^9 by norm_num,map_mul,map_pow,map_pow] at h
  apply le_of_not_gt
  intro e
  have a := one_lt_pow₀ e (by decide : 3 ≠ 0)
  rw [mul_pow,←pow_mul,←pow_mul] at a
  exact h.not_gt a

/-- In a single number field every finite-place maximum is attained. Comparing fields
uses the ratio of logarithms with the local value of 2. -/
theorem finite_scale_attained :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ν : K), ∀ v : FinitePlace K,
      (∃ ι : A →ₐ[ℚ] K⸨X⸩, IsDisc 1 v.1 ι ν) ∧ v ν^4*v (2:K)^3 = 1 ∧
      ∀ (τ : K) (j : A →ₐ[ℚ] K⸨X⸩), IsDisc 1 v.1 j τ → v τ ≤ v ν := by
  obtain ⟨K,_,_,a,r,s,t,ha,hp,hs,hst,ht⟩ := flex_field
  refine ⟨K,inferInstance,inferInstance,(a^3)⁻¹,fun v => ?_⟩
  have an : a≠0 := by rintro rfl; norm_num at ha
  have av : v a ≠ 0 := (map_ne_zero v.1).mpr an
  have a4 : v a^4=v (2:K) := by rw [←map_pow,ha]
  have eq : v ((a^3)⁻¹)^4*v (2:K)^3 = 1 := by
    rw [map_inv₀,map_pow,←a4]
    field_simp
  refine ⟨finite_optimal v a r s t ha hp hs hst ht,eq,?_⟩
  intro τ j hj
  have h := finite_scale_bound v hj
  rw [←eq] at h
  have p : 0 < v (2:K)^3 := pow_pos (FinitePlace.pos_iff.mpr (by norm_num)) _
  exact (pow_le_pow_iff_left₀ (v.1.nonneg _) (v.1.nonneg _) (by decide : 4≠0)).mp
    ((mul_le_mul_iff_left₀ p).mp h)

/-- Fable's stated linear-chart T3 threshold follows from the stronger algebraic certificate. -/
theorem linear_height_upper :
    HeightLe 1 A (-(1/8:ℝ)*Real.log (15/4) - (3/4:ℝ)*Real.log 2) := by
  obtain ⟨K,_,_,_,μ,ν,hi,hf,hs,hh⟩ := height_upper
  refine ⟨K,inferInstance,inferInstance,inferInstance,μ,ν,hi,hf,hs,hh.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 15/4) (by norm_num : (15/4:ℝ) ≤ 2^2)
  rw [Real.log_pow] at h; norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

/-- An exact comparison requiring only the indicated lower bound on the period area. -/
theorem separates_stable_expression {h area : ℝ} (H : HeightLe 1 A h)
    (_ha : 0 < area) (harea : 529/96 < area^2) :
    -(1/2:ℝ)*Real.log area-(3/4:ℝ)*Real.log 2 < h := by
  have e := Real.log_lt_log (by norm_num : (0:ℝ)<529/96) harea
  rw [Real.log_pow] at e
  norm_num only [Nat.cast_ofNat] at e
  linarith only [height_lower H,e]
end E0
section GaussExtension
open Polynomial
open scoped nonZeroDivisors NNReal

/-- Extend a valuation ring through a field embedding, retaining its exact restriction. -/
private theorem extend_valuation {K M Γ : Type} [Field K] [Field M] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (j : K →+* M) :
    ∃ O : ValuationSubring M, v.IsEquiv (O.valuation.comap j) := by
  let V := v.valuationSubring
  let f := j.comp V.subtype
  obtain ⟨O,h,i⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨O,Valuation.isEquiv_of_val_le_one (fun a => ?_)⟩
  change v a ≤ 1 ↔ O.valuation (j a) ≤ 1
  rw [O.valuation_le_one_iff]
  constructor
  · exact fun ha => h (⟨a,ha⟩ : V)
  · intro ha
    by_contra! H
    have hn : a ≠ 0 := by rintro rfl; simp at H
    have hs : v a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ H
    let b : V := ⟨a⁻¹,hs.le⟩
    let g := f.codRestrict O.toSubring h
    have : IsLocalHom g := i
    have hunit : IsUnit (g b) := IsUnit.of_mul_eq_one (⟨j a,ha⟩ : O) (by
      apply Subtype.ext; change j a⁻¹ * j a = 1; simp [hn])
    have hu : IsUnit b := IsUnit.of_map g b hunit
    have hv := (V.valuation_eq_one_iff b).mp hu
    exact hs.ne (v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mpr hv)

private abbrev dyadic := Rat.AbsoluteValue.padic 2

private theorem dyadic_na : IsNonarchimedean dyadic := by
  intro q r
  change (padicNorm 2 (q+r):ℝ) ≤ max (padicNorm 2 q:ℝ) (padicNorm 2 r:ℝ)
  exact_mod_cast (padicNorm.nonarchimedean (p:=2) (q:=q) (r:=r))

private def gaussV : Valuation ℚ[X] ℝ≥0 where
  toFun p := ⟨p.gaussNorm dyadic 1, p.gaussNorm_nonneg _ zero_le_one⟩
  map_zero' := NNReal.eq (by change Polynomial.gaussNorm dyadic 1 0 = 0; simp)
  map_one' := NNReal.eq (by change Polynomial.gaussNorm dyadic 1 1 = 1; exact ((Polynomial.gaussNorm_C dyadic (1:ℝ) (1:ℚ)).trans (map_one dyadic)))
  map_mul' p q := NNReal.eq (Polynomial.gaussNorm_mul dyadic_na zero_lt_one p q)
  map_add_le_max' p q := Polynomial.isNonarchimedean_gaussNorm dyadic dyadic_na zero_le_one p q

/-- A Gauss extension on a transcendental Laurent element compares all polynomials by their coefficients. -/
private theorem gauss_extension (z : ℚ⸨X⸩) (hi : Function.Injective (aeval z : ℚ[X] →ₐ[ℚ] ℚ⸨X⸩)) :
    ∃ O : ValuationSubring ℚ⸨X⸩, ∀ p q : ℚ[X],
      O.valuation (aeval z p) ≤ O.valuation (aeval z q) ↔
      p.gaussNorm dyadic 1 ≤ q.gaussNorm dyadic 1 := by
  let K := FractionRing ℚ[X]
  have hS : ℚ[X]⁰ ≤ gaussV.supp.primeCompl := by
    intro p hp
    change gaussV p ≠ 0
    intro hz
    have e : p.gaussNorm dyadic 1 = 0 := congrArg NNReal.toReal hz
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hp) ((Polynomial.gaussNorm_eq_zero_iff dyadic p
      (fun _ => dyadic.eq_zero.mp) zero_lt_one).mp e)
  let u := gaussV.extendToLocalization hS K
  let j : K →+* ℚ⸨X⸩ := IsFractionRing.lift (K:=K) (g:=(aeval z : ℚ[X] →ₐ[ℚ] ℚ⸨X⸩).toRingHom) hi
  obtain ⟨O,H⟩ := extend_valuation u j
  refine ⟨O,fun p q => ?_⟩
  have E := (H (algebraMap ℚ[X] K p) (algebraMap ℚ[X] K q)).symm
  simp only [Valuation.comap_apply,j,IsFractionRing.lift_algebraMap,u,
    Valuation.extendToLocalization_apply_map_apply] at E
  exact E
end GaussExtension
namespace E0
private theorem deriv_single (n : ℤ) (a : ℚ) :
    LaurentSeries.derivative ℚ (HahnSeries.single n a : ℚ⸨X⸩) =
      HahnSeries.single (n-1) (n*a) := by
  simp [LaurentSeries.derivative, zsmul_eq_mul]

private abbrev D := LaurentSeries.derivative ℚ (V := ℚ)

private theorem D_coeff (f : ℚ⸨X⸩) (n : ℤ) : (D f).coeff n =
    ((n:ℚ)+1)*f.coeff (n+1) := by
  simp [D, zsmul_eq_mul]

private theorem D_shift (i : ℤ) (f : ℚ⸨X⸩) :
    D (mon i * f) = (i:ℚ) • (mon (i-1)*f) + mon i * D f := by
  ext n
  simp only [D_coeff, HahnSeries.coeff_add, HahnSeries.coeff_smul, mon,
    HahnSeries.coeff_single_mul, one_mul, smul_eq_mul]
  rw [show n+1-i = n-(i-1) by omega, show n-i+1 = n-(i-1) by omega]
  push_cast
  ring

private theorem D_series (p : PowerSeries ℚ) :
    D (p : ℚ⸨X⸩) = (PowerSeries.derivative p : PowerSeries ℚ) := by
  ext n
  rcases n with n|n
  · simp only [D_coeff, Int.ofNat_eq_natCast, ← Nat.cast_one (R:=ℤ),
      ← Nat.cast_add, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast; ring
  · cases n with
    | zero => simp [PowerSeries.coeff_coe]
    | succ n => simp [PowerSeries.coeff_coe, show Int.negSucc (n+1)+1 < 0 by omega]

private theorem D_mul (f g : ℚ⸨X⸩) : D (f*g) = f*D g + g*D f := by
  have pure (p q : PowerSeries ℚ) : D ((p : ℚ⸨X⸩)*(q : ℚ⸨X⸩)) =
      (p : ℚ⸨X⸩)*D (q : ℚ⸨X⸩)+(q : ℚ⸨X⸩)*D (p : ℚ⸨X⸩) := by
    rw [← PowerSeries.coe_mul, D_series, Derivation.leibniz]
    simp only [smul_eq_mul, PowerSeries.coe_add, PowerSeries.coe_mul, D_series]
  have aux (i j : ℤ) (p q : PowerSeries ℚ) :
      D ((mon i * (p:ℚ⸨X⸩))*(mon j*(q:ℚ⸨X⸩))) =
        (mon i * (p:ℚ⸨X⸩))*D (mon j*(q:ℚ⸨X⸩))+(mon j*(q:ℚ⸨X⸩))*D (mon i * (p:ℚ⸨X⸩)) := by
    rw [mul_mul_mul_comm,mon_mul,D_shift,D_shift,D_shift,pure]
    have H (q : ℚ) (v : ℚ⸨X⸩) : q • v = HahnSeries.C q * v := by
      ext n; simp only [HahnSeries.C_apply, HahnSeries.coeff_single_mul, HahnSeries.coeff_smul,
        sub_zero, smul_eq_mul]
    simp only [H,Int.cast_add,map_add]
    have h1 : (mon i : ℚ⸨X⸩)*mon (j-1) = mon (i+j-1) := by rw [mon_mul]; congr 1; omega
    have h2 : (mon j : ℚ⸨X⸩)*mon (i-1) = mon (i+j-1) := by rw [mon_mul]; congr 1; omega
    linear_combination -(HahnSeries.C (j:ℚ))*(p:ℚ⸨X⸩)*(q:ℚ⸨X⸩)*h1 -
      (HahnSeries.C (i:ℚ))*(p:ℚ⸨X⸩)*(q:ℚ⸨X⸩)*h2 -
      ((p:ℚ⸨X⸩)*D (q:ℚ⸨X⸩)+(q:ℚ⸨X⸩)*D (p:ℚ⸨X⸩))*(mon_mul (F:=ℚ) i j)
  simpa only [mon,LaurentSeries.single_order_mul_powerSeriesPart] using
    aux f.order g.order f.powerSeriesPart g.powerSeriesPart

private def formalD : Derivation ℤ ℚ⸨X⸩ ℚ⸨X⸩ where
  toFun := D
  map_add' := D.map_add
  map_smul' n f := by
    rw [Algebra.smul_def]
    change D (algebraMap ℤ ℚ⸨X⸩ n * f) = n • D f
    rw [show algebraMap ℤ ℚ⸨X⸩ n = (n:ℚ⸨X⸩) from map_intCast _ n]
    have hn : (n:ℚ⸨X⸩) = HahnSeries.single 0 (n:ℚ) := (map_intCast (HahnSeries.C : ℚ →+* ℚ⸨X⸩) n).symm
    have hz : D (n:ℚ⸨X⸩) = 0 := by rw [hn]; simpa only [Int.cast_zero,zero_mul,map_zero] using deriv_single 0 (n:ℚ)
    rw [D_mul,hz,mul_zero,add_zero,zsmul_eq_mul]
  map_one_eq_zero' := by
    change D 1 = 0
    simpa only [HahnSeries.single_zero_one, Int.cast_zero, zero_mul, map_zero] using deriv_single 0 1
  leibniz' := fun f g => D_mul f g

local instance : CharZero ℚ⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=ℚ)).injective
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

/-- Coefficient of the invariant differential dx/(2y) in the t chart. -/
def w : ℚ⸨X⸩ := D x/(2*y)

private theorem wx : formalD x = 2*y*w := by
  change D x = 2*y*(D x/(2*y))
  field_simp [y_nonzero]

private theorem wy : formalD y = (3*x^2-2)*w := by
  have h := congrArg formalD curve_equation
  simp only [map_sub, Derivation.leibniz_pow, Derivation.leibniz, show formalD 2 = 0 from formalD.map_natCast 2,
    nsmul_eq_mul, smul_eq_mul, mul_zero, add_zero] at h
  norm_num at h
  apply mul_left_cancel₀ (show 2*y ≠ 0 from mul_ne_zero (by norm_num) y_nonzero)
  rw [wx] at h
  linear_combination h

theorem w_initial : w.order = 0 ∧ w.coeff 0 = 1 := by
  have hx := (window_initial 2 (2:ℚ))
  have hc : x.coeff (-2) = 1 := by rw [x,window_coeff]; norm_num [unit_zero]
  have hdc : (D x).coeff (-3) = -2 := by rw [D_coeff]; norm_num [hc]
  have hdo : (D x).order = -3 := by
    apply order_of_first (hdc.trans_ne (by decide))
    intro j hj
    rw [D_coeff,HahnSeries.coeff_eq_zero_of_lt_order (show j+1 < x.order by rw [x,hx.1]; omega),mul_zero]
  have hyc : (2*y).leadingCoeff = -2 := by
    rw [HahnSeries.leadingCoeff_mul, y, HahnSeries.leadingCoeff_neg, (window_initial ..).2]
    rw [show (2:ℚ⸨X⸩) = HahnSeries.single 0 (2:ℚ) from (map_ofNat HahnSeries.C 2).symm,
      HahnSeries.leadingCoeff_of_single]; norm_num
  have hdn : D x ≠ 0 := fun h => by rw [h] at hdc; norm_num at hdc
  have hw : w ≠ 0 := div_ne_zero hdn (mul_ne_zero (by norm_num) y_nonzero)
  have H : w*(2*y) = D x := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) y_nonzero)
  have ho := congrArg HahnSeries.order H
  rw [HahnSeries.order_mul hw (mul_ne_zero (by norm_num) y_nonzero),
    HahnSeries.order_mul (by norm_num) y_nonzero, hdo, y, HahnSeries.order_neg, (window_initial ..).1] at ho
  have h2o : (2:ℚ⸨X⸩).order = 0 := by
    rw [show (2:ℚ⸨X⸩) = HahnSeries.single 0 (2:ℚ) from (map_ofNat HahnSeries.C 2).symm,
      HahnSeries.order_single (by norm_num)]
  rw [h2o] at ho
  have hw0 : w.order = 0 := by omega
  have hl := congrArg HahnSeries.leadingCoeff H
  rw [HahnSeries.leadingCoeff_mul, hyc, HahnSeries.leadingCoeff_eq (x:=D x), hdo, hdc,
    HahnSeries.leadingCoeff_eq,hw0] at hl
  exact ⟨hw0, by linarith⟩


private theorem w_ne : w ≠ 0 := fun h => by
  have H := w_initial.2
  simp [h] at H

private def parameter := -x/y
private def plusTwo := x^2+2
private def rate (u : ℚ⸨X⸩) := formalD u / (u*w)

private theorem plus_ne : plusTwo ≠ 0 := by
  let p : Polynomial ℚ := Polynomial.X^2+2
  have hp : p ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num [p] at this
  have ho := eval_order p hp
  have he : Polynomial.aeval x p = plusTwo := by simp only [p,plusTwo,map_add,map_pow,Polynomial.aeval_X,map_ofNat]
  intro h
  rw [he,h,HahnSeries.orderTop_zero] at ho
  exact WithTop.top_ne_coe ho

private theorem rate_y : rate y = (3*x^2-2)/y := by
  rw [rate,wy]; field_simp [w_ne,y_nonzero]

private theorem rate_plus : rate plusTwo = 4*x*y/plusTwo := by
  have h : formalD plusTwo = 2*x*formalD x := by
    simp [plusTwo,show formalD 2 = 0 from formalD.map_natCast 2,
      nsmul_eq_mul, smul_eq_mul, mul_assoc]
  rw [rate,h,wx]; field_simp [w_ne,plus_ne]; ring

private theorem rate_t : rate parameter = -plusTwo/y := by
  have ht : parameter ≠ 0 := div_ne_zero (neg_ne_zero.mpr x_nonzero) y_nonzero
  rw [rate, div_eq_iff (mul_ne_zero ht w_ne)]
  simp only [parameter, plusTwo, Derivation.leibniz_div, map_neg, smul_eq_mul, wx, wy]
  field_simp [y_nonzero]
  linear_combination -2*w*curve_equation

theorem logarithmic_product : rate parameter * rate plusTwo = -4*x := by
  rw [rate_t,rate_plus]; field_simp [plus_ne,y_nonzero]

private theorem log_threshold (O : ValuationSubring ℚ⸨X⸩) :
    ∃ u ∈ Subfield.closure (A : Set ℚ⸨X⸩), O.valuation 2 ^ 5 ≤ O.valuation (rate u) ^ 4 := by
  let v := O.valuation
  let R := max (v (rate parameter)) (max (v (rate plusTwo)) (v (rate y)))
  have h₂ : v 2 ≤ 1 := (O.valuation_le_one_iff _).mpr (natCast_mem O 2)
  have h₃ : v 3 ≤ 1 := (O.valuation_le_one_iff _).mpr (natCast_mem O 3)
  have hR : v 2 ^ 5 ≤ R ^ 4 := by
    by_cases h : v 2 ≤ v x ^ 2
    · have Hb : v (rate parameter) * v (rate plusTwo) = v 2 ^ 2 * v x := by
        rw [← map_mul, logarithmic_product, map_mul, v.map_neg, ← map_pow]
        norm_num
      calc
        v 2 ^ 5 = v 2 ^ 4 * v 2 := pow_succ _ 4
        _ ≤ v 2 ^ 4 * v x ^ 2 := by gcongr
        _ = (v (rate parameter)*v (rate plusTwo))^2 := by rw [Hb,mul_pow,← pow_mul]
        _ ≤ (R*R)^2 := by
          gcongr
          · exact le_max_left ..
          · exact (le_max_left ..).trans (le_max_right ..)
        _ = R^4 := by rw [← sq,← pow_mul]
    · have hl := lt_of_not_ge h
      have hu : v x ≤ 1 := by
        by_contra! hn
        exact (one_lt_pow₀ hn (by decide : 2 ≠ 0)).not_ge (hl.le.trans h₂)
      have Hx : v (x^2-2) = v 2 := v.map_sub_eq_of_lt_right (by rwa [map_pow])
      have Hy : v (3*x^2-2) = v 2 := by
        apply v.map_sub_eq_of_lt_right
        rw [map_mul,map_pow]
        exact ((mul_le_mul_left h₃ _).trans_eq (one_mul _)).trans_lt hl
      have Hy₁ : v y ≤ 1 := by
        have He := congrArg v (show y^2=x*(x^2-2) by linear_combination curve_equation)
        rw [map_pow,map_mul,Hx] at He
        by_contra! hn
        exact (one_lt_pow₀ hn (by decide : 2 ≠ 0)).not_ge
          (He.le.trans (mul_le_one' hu h₂))
      have hz : v 2 ≤ v (rate y) := by
        rw [rate_y, map_div₀, Hy, le_div_iff₀ (v.pos_iff.mpr y_nonzero)]
        simpa only [mul_one] using mul_le_mul_right Hy₁ (v 2)
      calc
        v 2 ^ 5 ≤ v 2 ^ 4 := pow_le_pow_of_le_one (zero_le) h₂ (by decide)
        _ ≤ R^4 := by gcongr; exact (hz.trans (le_max_right ..)).trans (le_max_right ..)
  let K := Subfield.closure (A : Set ℚ⸨X⸩)
  have hx : x ∈ K := Subfield.subset_closure (window_mem 2 (by decide))
  have hy : y ∈ K := Subfield.subset_closure (show y ∈ A from ⟨Yc, pointMap_Y ..⟩)
  have ht : parameter ∈ K := K.div_mem (K.neg_mem hx) hy
  have hb : plusTwo ∈ K := K.add_mem (K.pow_mem hx 2) (natCast_mem K 2)
  rcases max_choice (v (rate parameter)) (max (v (rate plusTwo)) (v (rate y))) with h|h
  · exact ⟨_,ht, h ▸ hR⟩
  · rcases max_choice (v (rate plusTwo)) (v (rate y)) with h'|h'
    · exact ⟨_,hb,(h.trans h') ▸ hR⟩
    · exact ⟨_,hy,(h.trans h') ▸ hR⟩

/-- Sufficiency for every valuation subring, including arbitrary rank. -/
theorem integral_at_ceiling (v : AbsoluteValue ℚ ℝ) (m k : ℕ) (hk : 5*m ≤ 4*k) :
    IsIntegralForm m A ((2:ℚ⸨X⸩)^k*w^m) v := by
  intro O _
  obtain ⟨u,hu,h⟩ := log_threshold O
  have h₂ : O.valuation 2 ≤ 1 := (O.valuation_le_one_iff _).mpr (natCast_mem O 2)
  have hc : O.valuation 2 ^ k ≤ O.valuation (rate u)^m := by
    by_contra! hn
    have H := pow_lt_pow_left₀ hn (zero_le) (by decide : 4 ≠ 0)
    have hb := (pow_le_pow_of_le_one (zero_le) h₂ hk).trans (by
      rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (zero_le) h m :
      O.valuation 2 ^ (5*m) ≤ O.valuation (rate u) ^ (4*m))
    rw [← pow_mul,← pow_mul,Nat.mul_comm m 4,Nat.mul_comm k 4] at H
    exact H.not_ge hb
  refine ⟨u,hu,?_⟩
  change O.valuation _ ≤ O.valuation (formalD u / u)^m
  have he : formalD u / u = rate u * w := by
    unfold rate
    by_cases hu' : u=0
    · simp [hu']
    · field_simp [hu',w_ne]
  rw [he,map_mul,map_pow,map_pow,map_mul,mul_pow]
  exact mul_le_mul_left hc _


private theorem x_mem : x ∈ A := ⟨Xc, pointMap_X ..⟩
private theorem y_mem : y ∈ A := ⟨Yc, pointMap_Y ..⟩

private def bezX : A := ⟨(algebraMap ℚ ℚ⸨X⸩ (-(9/16)))*(x*y),
  A.mul_mem (A.algebraMap_mem _) (A.mul_mem x_mem y_mem)⟩
private def bezY : A := ⟨(algebraMap ℚ ℚ⸨X⸩ (1/8))*(3*x^2-4),
  A.mul_mem (A.algebraMap_mem _) (A.sub_mem (A.mul_mem (natCast_mem A 3) (A.pow_mem x_mem 2))
    (natCast_mem A 4))⟩

private theorem differential_frame : w = bezX.val * D x + bezY.val * D y := by
  change w = bezX.val * formalD x + bezY.val * formalD y
  rw [wx,wy]
  simp only [bezX,bezY,map_neg,map_div₀,map_ofNat,map_one]
  linear_combination (9/8:ℚ⸨X⸩)*x*w*curve_equation

private abbrev products (m : ℕ) : Submodule A ℚ⸨X⸩ :=
  Submodule.span A (Set.range fun a : Fin m → A => ∏ i, D (a i).val)

private theorem times_derivative (m : ℕ) (a : A) {f : ℚ⸨X⸩} (h : f ∈ products m) :
    D a.val * f ∈ products (m+1) := by
  refine Submodule.span_induction (p := fun f _ => D a.val*f ∈ products (m+1)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨c,rfl⟩
    apply Submodule.subset_span
    exact ⟨Fin.cons a c, by simp [Fin.prod_univ_succ]⟩
  · simp
  · intro f g _ _ hf hg
    rw [mul_add]
    exact Submodule.add_mem _ hf hg
  · intro s f _ hf
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hf

theorem pluriform (m : ℕ) : IsPluriform m A (w^m) := by
  constructor
  · intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    simpa only [HahnSeries.order_pow,w_initial.1,smul_zero] using hn
  · change w^m ∈ products m
    induction m with
    | zero =>
      exact Submodule.subset_span ⟨(fun i : Fin 0 => i.elim0), by simp⟩
    | succ m hm =>
      rw [pow_succ']
      nth_rw 1 [differential_frame]
      rw [add_mul,mul_assoc,mul_assoc]
      exact (products _).add_mem ((products _).smul_mem bezX (times_derivative m ⟨x,x_mem⟩ hm))
        ((products _).smul_mem bezY (times_derivative m ⟨y,y_mem⟩ hm))

theorem pluriform_constant (m : ℕ) : (w^m).coeff 0 = 1 := by
  have ho : (w^m).order = 0 := by simp [HahnSeries.order_pow,w_initial.1]
  rw [← ho,← HahnSeries.leadingCoeff_eq]
  have hl : w.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq,w_initial.1,w_initial.2]
  clear ho
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,HahnSeries.leadingCoeff_mul,hl,ih,mul_one]


private def delta : Derivation ℤ ℚ⸨X⸩ ℚ⸨X⸩ := w⁻¹ • formalD

private theorem delta_mem (f : A) : delta f.val ∈ A := by
  have dx : delta x = 2*y := by
    rw [delta,Derivation.smul_apply,smul_eq_mul,wx]; field_simp [w_ne]
  have dy : delta y = 3*x^2-2 := by
    rw [delta,Derivation.smul_apply,smul_eq_mul,wy]; field_simp [w_ne]
  have hC (q : ℚ) : delta (algebraMap ℚ ℚ⸨X⸩ q) = 0 := by
    rw [delta,Derivation.smul_apply,smul_eq_mul,LaurentSeries.algebraMap_apply]
    change w⁻¹ * (D (HahnSeries.single 0 q)) = 0
    simp only [D,deriv_single,Int.cast_zero,zero_mul,map_zero,mul_zero]
  have px (p : Polynomial ℚ) : Polynomial.aeval x p ∈ A := by
    use (QuadraticAlgebra.C p : Coord)
    change Polynomial.aeval x p + Polynomial.aeval x 0*y = _
    simp
  have hx' : delta x ∈ A := dx ▸ A.mul_mem (natCast_mem A 2) y_mem
  have hy' : delta y ∈ A := dy ▸ A.sub_mem (A.mul_mem (natCast_mem A 3) (A.pow_mem x_mem 2)) (natCast_mem A 2)
  have dp (p : Polynomial ℚ) : delta (Polynomial.aeval x p) ∈ A := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add]; exact A.add_mem hp hq
    | monomial n c =>
      rw [Polynomial.aeval_monomial,Derivation.leibniz,hC,smul_zero,add_zero,smul_eq_mul]
      apply A.mul_mem (A.algebraMap_mem _)
      rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
      exact A.mul_mem (natCast_mem A n) (A.mul_mem (A.pow_mem x_mem _) hx')
  obtain ⟨p,hp⟩ := f.property
  change embed p = f.val at hp
  rw [← hp]
  change delta (Polynomial.aeval x p.re+Polynomial.aeval x p.im*y) ∈ _
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact A.add_mem (dp _) (A.add_mem (A.mul_mem (px _) hy') (A.mul_mem y_mem (dp _)))

private theorem regular_constant (f : A) (hn : 0 ≤ f.val.order) :
    f.val = algebraMap ℚ ℚ⸨X⸩ (f.val.coeff 0) := by
  let c := f.val.coeff 0
  let z := f.val - algebraMap ℚ ℚ⸨X⸩ c
  have hz : z ∈ A := A.sub_mem f.property (A.algebraMap_mem _)
  apply sub_eq_zero.mp
  change z = 0
  by_contra h
  have hle := (pointed_orders z hz).1
  have he : z.coeff z.order ≠ 0 := by rwa [← HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_ne_zero]
  apply he
  change (f.val-algebraMap ℚ ℚ⸨X⸩ c).coeff z.order = 0
  rw [HahnSeries.coeff_sub,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
  rcases lt_or_eq_of_le hle with hl|he
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (hl.trans_le hn)]
    simp [hl.ne]
  · simp [he,c]

/-- All archive pluriforms on this chart are scalar multiples of the invariant generator. -/
theorem classify_pluriform (m : ℕ) (η : ℚ⸨X⸩) (hη : IsPluriform m A η) :
    ∃ c : ℚ, η = algebraMap ℚ ℚ⸨X⸩ c * w^m := by
  have dw (a : A) : D a.val = delta a.val*w := by
    change formalD a.val = (w⁻¹ * formalD a.val)*w
    field_simp [w_ne]
  have rep : ∃ a : A, η = a.val*w^m := by
    refine Submodule.span_induction (p:=fun g _ => ∃ a : A, g=a.val*w^m) ?_ ?_ ?_ ?_ hη.2
    · rintro _ ⟨b,rfl⟩
      refine ⟨∏ i, (⟨_,delta_mem (b i)⟩ : A), ?_⟩
      change (∏ i, D (b i).val) = _; simp only [dw,Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change _ = A.val (∏ i, (⟨_,delta_mem (b i)⟩ : A))*w^m
      rw [map_prod]; rfl
    · exact ⟨0,by simp⟩
    · rintro f g _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a+b,by simp [add_mul]⟩
    · rintro s f _ ⟨a,rfl⟩
      exact ⟨s*a,by change s.val*(a.val*w^m)=(s.val*a.val)*w^m; ring⟩
  obtain ⟨a,ha⟩ := rep
  by_cases hz : a.val = 0
  · exact ⟨0,by simp [ha,hz]⟩
  have hn : η ≠ 0 := ha ▸ mul_ne_zero hz (pow_ne_zero _ w_ne)
  have ho : 0 ≤ η.order := by
    by_contra! hn'
    have he := hη.1 _ hn'
    rw [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq_zero] at he
    exact hn he
  rw [ha,HahnSeries.order_mul hz (pow_ne_zero _ w_ne),HahnSeries.order_pow,
    w_initial.1,smul_zero,add_zero] at ho
  exact ⟨_,ha.trans (congrArg (· * w^m) (regular_constant a ho))⟩


private theorem scalar_coeff (c : ℚ) (m : ℕ) (n : ℤ) :
    (algebraMap ℚ ℚ⸨X⸩ c * w^m).coeff n = c*(w^m).coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul,sub_zero]

private theorem scalar_pluriform (c : ℚ) (m : ℕ) :
    IsPluriform m A (algebraMap ℚ ℚ⸨X⸩ c * w^m) := by
  refine ⟨fun n hn => by rw [scalar_coeff,(pluriform m).1 n hn,mul_zero], ?_⟩
  exact (products m).smul_mem (algebraMap ℚ A c) (pluriform m).2

/-- The scalar-family reduction preserves every archive place and both local tests. -/
theorem formsLe_iff_scalars (m : ℕ) (h : ℝ) :
    FormsLe m A h ↔ ∀ (c : InfinitePlace ℚ → ℚ) (d : FinitePlace ℚ → ℚ),
      (∀ v, c v ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
        HasUnitMass m A (algebraMap ℚ ℚ⸨X⸩ (c v)*w^m) σ) →
      (∀ v, d v ≠ 0 ∧ IsIntegralForm m A (algebraMap ℚ ℚ⸨X⸩ (d v)*w^m) v.1) →
      {v : FinitePlace ℚ | v (d v) ≠ 1}.Finite →
      ∑ v : InfinitePlace ℚ, v.mult * Real.log (v (c v)) +
        ∑ᶠ v : FinitePlace ℚ, Real.log (v (d v)) ≤ h := by
  have hc (q : ℚ) : (algebraMap ℚ ℚ⸨X⸩ q*w^m).coeff 0 = q := by
    rw [scalar_coeff,pluriform_constant,mul_one]
  constructor
  · intro H c d hi hf hs
    simpa only [hc] using H (fun v => algebraMap ℚ ℚ⸨X⸩ (c v)*w^m)
      (fun v => algebraMap ℚ ℚ⸨X⸩ (d v)*w^m)
      (fun v => ⟨scalar_pluriform .., (hc _).trans_ne (hi v).1, (hi v).2⟩)
      (fun v => ⟨scalar_pluriform .., (hc _).trans_ne (hf v).1, (hf v).2⟩)
      (by simpa only [hc] using hs)
  · intro H η θ hi hf hs
    have rep (f : ℚ⸨X⸩) (hp : IsPluriform m A f) :
        f = algebraMap ℚ ℚ⸨X⸩ (f.coeff 0)*w^m := by
      obtain ⟨q,hq⟩ := classify_pluriform m f hp
      rw [hq,hc]
    apply H _ _ _ _ hs
    · intro v
      exact ⟨(hi v).2.1, by rw [← rep _ (hi v).1]; exact (hi v).2.2⟩
    · intro v
      exact ⟨(hf v).2.1, by rw [← rep _ (hf v).1]; exact (hf v).2.2⟩


/-- Gauss coordinate on the concrete Laurent realization of the elliptic function field. -/
def zGauss : ℚ⸨X⸩ := (x^2+2)/(4*x)

theorem gauss_equations : x^2-4*zGauss*x+2 = 0 ∧ y^2 = 4*x*(zGauss*x-1) := by
  rw [zGauss]
  constructor
  · field_simp [x_nonzero]; ring
  · rw [curve_equation]; field_simp [x_nonzero]; ring

/-- Differential numerators in the valuation basis, with the archive's Laurent derivative. -/
theorem gauss_differentials :
    D zGauss = w*(y*(1-4*zGauss^2+zGauss*x)) ∧
    D x = w*(2*y) ∧ D y = w*(12*zGauss*x-8) ∧
    D (x*y) = w*((80*zGauss^2-16)*x-40*zGauss) := by
  change formalD zGauss = _ ∧ formalD x = _ ∧ formalD y = _ ∧ formalD (x*y) = _
  have hfour : formalD 4 = 0 := formalD.map_natCast 4
  have htwo : formalD 2 = 0 := formalD.map_natCast 2
  refine ⟨?_,wx.trans (mul_comm ..),?_,?_⟩
  · simp only [zGauss,Derivation.leibniz_div,Derivation.leibniz_pow,Derivation.leibniz,map_add,
      htwo,hfour,wx,smul_eq_mul,nsmul_eq_mul]
    field_simp [x_nonzero]; ring
  · rw [wy,zGauss]; field_simp [x_nonzero]; ring
  · rw [Derivation.leibniz,wx,wy,zGauss]
    simp only [smul_eq_mul]
    field_simp [x_nonzero]
    linear_combination 32*x*w*curve_equation

end E0
namespace E0
open Polynomial
local instance : CharZero ℚ⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=ℚ)).injective
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

private def δ : Derivation ℚ ℚ⸨X⸩ ℚ⸨X⸩ where
  toFun u := w⁻¹ * formalD u
  map_add' _ _ := by rw [map_add,mul_add]
  map_smul' q f := by
    let d : ℚ⸨X⸩ →+ ℚ⸨X⸩ := {
      toFun u := w⁻¹ * formalD u
      map_zero' := by simp
      map_add' _ _ := by rw [map_add,mul_add] }
    exact @map_rat_smul _ _ _ _ (Algebra.toModule (R:=ℚ) (A:=ℚ⸨X⸩)) _ _ _ _ d q f
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change w⁻¹*formalD (a*b) = a*(w⁻¹*formalD b)+b*(w⁻¹*formalD a)
    rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring

private theorem δ_eqns : δ zGauss = y*(1-4*zGauss^2+zGauss*x) ∧
    δ x = 2*y ∧ δ y = 12*zGauss*x-8 := by
  have ⟨hz,hx,hy,_⟩ := gauss_differentials
  change w⁻¹ * D zGauss = _ ∧ w⁻¹ * D x = _ ∧ w⁻¹ * D y = _
  simp only [hz,hx,hy,inv_mul_cancel_left₀ w_ne,true_and]

private theorem gauss_injective : Function.Injective (aeval zGauss : ℚ[X] →ₐ[ℚ] ℚ⸨X⸩) := by
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  by_contra hn
  have zn : zGauss.order = -2 := by
    have o : (x^2+2).orderTop = (x^2).orderTop := by
      apply HahnSeries.orderTop_add_eq_left
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero _ x_nonzero),HahnSeries.order_pow,
        x,(window_initial 2 (2:ℚ)).1]
      rw [show (2:ℚ⸨X⸩) = HahnSeries.single 0 (2:ℚ) from (map_ofNat HahnSeries.C 2).symm,
        HahnSeries.orderTop_single (by norm_num)]
      decide
    have n : x^2+2 ≠ 0 := by
      intro e; rw [e,HahnSeries.orderTop_zero] at o
      exact (HahnSeries.orderTop_ne_top.mpr (pow_ne_zero _ x_nonzero)) o.symm
    have hd : (4:ℚ⸨X⸩)*x ≠ 0 := mul_ne_zero (by norm_num) x_nonzero
    have hzn : zGauss ≠ 0 := div_ne_zero n hd
    have e := congrArg HahnSeries.order (show zGauss*(4*x) = x^2+2 from div_mul_cancel₀ _ hd)
    have t : (x^2+2).order = (x^2).order := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero n,← HahnSeries.order_eq_orderTop_of_ne_zero
        (pow_ne_zero _ x_nonzero),WithTop.coe_eq_coe] at o; exact o
    rw [HahnSeries.order_mul hzn hd,HahnSeries.order_mul (by norm_num) x_nonzero,
      show (4:ℚ⸨X⸩) = HahnSeries.single 0 (4:ℚ) from (map_ofNat HahnSeries.C 4).symm,
      HahnSeries.order_single (by norm_num),t,HahnSeries.order_pow] at e
    have xo := (window_initial 2 (2:ℚ)).1
    change x.order = -2 at xo
    rw [xo] at e; norm_num at e; omega
  have H := poly_order zGauss zn p hn
  rw [hp,HahnSeries.orderTop_zero] at H
  exact WithTop.top_ne_coe H

private abbrev piG := y/2

/-- At the dyadic Gauss valuation, all polynomial values have integral dyadic order,
and ordinary polynomial differentiation does not enlarge the Gauss norm. -/
private theorem gauss_data :
    ∃ O : ValuationSubring ℚ⸨X⸩,
      (∀ a, algebraMap ℚ ℚ⸨X⸩ a ∈ O ↔ dyadic a ≤ 1) ∧
      O.valuation 2 < 1 ∧ O.valuation zGauss = 1 ∧
      (∀ p : ℚ[X], O.valuation (aeval zGauss p.derivative) ≤ O.valuation (aeval zGauss p)) ∧
      (∀ p : ℚ[X], aeval zGauss p ≠ 0 → ∃ n : ℤ, O.valuation (aeval zGauss p) = O.valuation 2 ^ n) := by
  obtain ⟨O,H⟩ := gauss_extension zGauss gauss_injective
  have cn (q r : ℚ) : O.valuation (algebraMap ℚ ℚ⸨X⸩ q) ≤ O.valuation (algebraMap ℚ ℚ⸨X⸩ r) ↔ dyadic q ≤ dyadic r := by
    simpa only [aeval_C,Polynomial.gaussNorm_C] using H (C q) (C r)
  have const (q : ℚ) := cn q 1
  simp only [map_one] at const
  have H₂ := cn 1 2
  simp only [map_one,map_ofNat] at H₂
  have d₂ : dyadic 2 = (2:ℝ)⁻¹ := by
    change ((padicNorm 2 2:ℚ):ℝ) = _
    rw [show padicNorm 2 2 = (2:ℚ)⁻¹ from padicNorm.padicNorm_p (p:=2) (by decide)]
    norm_num
  have two : O.valuation 2 < 1 := lt_of_not_ge fun h => by
    have h' := H₂.mp h; rw [d₂] at h'; norm_num at h'
  have eq (p q : ℚ[X]) : O.valuation (aeval zGauss p) = O.valuation (aeval zGauss q) ↔
      p.gaussNorm dyadic 1 = q.gaussNorm dyadic 1 := by
    simp only [le_antisymm_iff,H]
  refine ⟨O,fun q => (O.valuation_le_one_iff _).symm.trans (const q),two,?_,?_,?_⟩
  · have b := eq X (C 1)
    rw [show (X:ℚ[X]) = monomial 1 1 from (monomial_one_one_eq_X).symm,
      Polynomial.gaussNorm_monomial,Polynomial.gaussNorm_C] at b
    simpa using b.mpr (by simp)
  · intro p; apply (H _ _).2
    obtain ⟨i,e⟩ := p.derivative.exists_eq_gaussNorm dyadic 1
    rw [e,one_pow,mul_one,coeff_derivative,map_mul]
    have hn : dyadic (↑(i+1):ℚ) ≤ 1 := dyadic_na.apply_natCast_le_one (by simp) (map_one _)
    have hp := p.le_gaussNorm dyadic (c:=1) zero_le_one (i+1)
    simp only [one_pow,mul_one] at hp
    calc
      _ ≤ dyadic (p.coeff (i+1))*1 := mul_le_mul_of_nonneg_left (by simpa using hn) (dyadic.nonneg _)
      _ ≤ _ := by simpa using hp
  · intro p hp
    obtain ⟨i,e⟩ := p.exists_eq_gaussNorm dyadic 1
    simp only [one_pow,mul_one] at e
    have hi : p.coeff i ≠ 0 := by
      intro hh
      rw [hh,map_zero] at e
      have := (Polynomial.gaussNorm_eq_zero_iff dyadic p (fun _ => dyadic.eq_zero.mp) zero_lt_one).mp e
      simp [this] at hp
    let n := padicValRat 2 (p.coeff i)
    refine ⟨n,?_⟩
    have hq : dyadic (p.coeff i) = dyadic ((2:ℚ)^n) := by
      rw [map_zpow₀,d₂,inv_zpow']
      change ((padicNorm 2 (p.coeff i):ℚ):ℝ) = _
      rw [padicNorm.eq_zpow_of_nonzero hi,Rat.cast_zpow]; norm_num [n]
    have E := (eq p (C ((2:ℚ)^n))).mpr (by rw [e,Polynomial.gaussNorm_C,hq])
    simpa only [aeval_C,map_zpow₀,map_ofNat] using E
end E0
namespace E0
local instance : CharZero ℚ⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=ℚ)).injective
private theorem gauss_weights (O : ValuationSubring ℚ⸨X⸩) (h₂ : O.valuation 2 < 1)
    (hz : O.valuation zGauss = 1) :
    let v := O.valuation
    let q := v piG
    0 < q ∧ q < 1 ∧ v 2 = q^4 ∧ v x = q^2 ∧ v y = q^5 ∧
    v (δ zGauss) ≤ q^5 ∧ v (δ x) ≤ q^5*v x ∧ v (δ y) ≤ q^5*v y := by
  let v := O.valuation
  let q := v piG
  have tv : 0 < v 2 := v.pos_iff.mpr (by norm_num)
  have fq : v 4 = v 2^2 := by rw [← map_pow]; norm_num
  have eq : x^2 = 4*zGauss*x-2 := by linear_combination gauss_equations.1
  have vx₁ : v x ≤ 1 := by
    by_contra! ht
    have B := v.map_sub (4*zGauss*x) 2
    rw [←eq,map_pow,map_mul,map_mul,hz,mul_one,fq] at B
    have l := mul_le_mul_left (pow_le_one₀ zero_le h₂.le (n:=2)) (v x)
    have R : max (v 2^2 * v x) (v 2) ≤ v x := max_le (by simpa using l) (h₂.le.trans ht.le)
    exact (lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht).not_ge (by simpa only [sq] using B.trans R)
  have x₂ : v x^2 = v 2 := by
    rw [←map_pow,eq]; apply v.map_sub_eq_of_lt_right
    rw [map_mul,map_mul,hz,mul_one,fq]
    calc
      _ ≤ v 2^2 * 1 := mul_le_mul_right vx₁ _
      _ < _ := by rw [mul_one,sq]; exact mul_lt_of_lt_one_right tv h₂
  have xl : v x < 1 := by
    apply lt_of_le_of_ne vx₁; intro e
    exact h₂.ne.symm (by simpa [e] using x₂)
  have unit : v (zGauss*x-1) = 1 := by
    rw [v.map_sub_eq_of_lt_right (by rwa [map_mul,hz,one_mul,map_one]),map_one]
  have πsq : piG^2 = x*(zGauss*x-1) := by
    change (y/2)^2 = _
    rw [div_pow,gauss_equations.2]; ring
  have q₂ : q^2 = v x := by
    change v piG^2 = _; rw [←map_pow,πsq,map_mul,unit,mul_one]
  have qp : 0 < q := v.pos_iff.mpr (div_ne_zero y_nonzero (by norm_num))
  have q₁ : q < 1 := by
    apply lt_of_not_ge; intro h
    exact xl.not_ge (q₂ ▸ one_le_pow_of_one_le' h 2)
  have q₄ : v 2 = q^4 := calc
    _ = (q^2)^2 := by rw [q₂,x₂]
    _ = _ := by rw [←pow_mul]
  have q₅ : v y = q^5 := by
    have e : y = 2*piG := by dsimp [piG]; ring
    calc
      _ = v 2*v piG := by rw [←map_mul,←e]
      _ = q^5 := by rw [q₄,pow_succ q 4]
  have δz : v (δ zGauss) ≤ q^5 := by
    rw [δ_eqns.1,map_mul,q₅]
    apply mul_le_of_le_one_right'
    apply (v.map_add _ _).trans
    apply max_le
    · apply (v.map_sub _ _).trans
      rw [map_one,map_mul,map_pow,hz,one_pow,mul_one,fq]
      exact max_le le_rfl (pow_le_one₀ zero_le h₂.le)
    · rw [map_mul,hz,one_mul]; exact vx₁
  have lev (i j : ℕ) (h : j ≤ i) : q^i ≤ q^j := pow_le_pow_of_le_one zero_le q₁.le h
  refine ⟨qp,q₁,q₄,q₂.symm,q₅,δz,?_,?_⟩
  · rw [δ_eqns.2.1,map_mul,q₄,q₅,←q₂,←pow_add,←pow_add]
    exact lev _ _ (by decide)
  · rw [δ_eqns.2.2,q₅,←pow_add]
    apply (v.map_sub _ _).trans
    apply max_le
    · have h₃ : v 3 ≤ 1 := (O.valuation_le_one_iff _).mpr (natCast_mem O 3)
      rw [map_mul,map_mul,hz,mul_one,show (12:ℚ⸨X⸩) = 3*2^2 by norm_num,map_mul,map_pow,q₄,←q₂]
      calc
        _ ≤ (1*(q^4)^2)*q^2 := by gcongr
        _ = _ := by simp only [one_mul,←pow_mul,←pow_add]; rfl
    · rw [show (8:ℚ⸨X⸩) = 2^3 by norm_num,map_pow,q₄,←pow_mul]
      exact lev _ _ (by decide)
end E0
namespace E0
open Polynomial
local instance : CharZero ℚ⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=ℚ)).injective
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

private theorem quadratic_block (P : ℚ[X]) : ∃ p q : ℚ[X],
    aeval x P = aeval zGauss p + aeval zGauss q*x := by
  induction P using Polynomial.induction_on with
  | C c => exact ⟨C c,0,by simp⟩
  | add f g hf hg =>
    obtain ⟨p,q,e⟩ := hf
    obtain ⟨r,s,h⟩ := hg
    exact ⟨p+r,q+s,by rw [map_add,e,h,map_add,map_add]; ring⟩
  | monomial n c ih =>
    obtain ⟨p,q,e⟩ := ih
    refine ⟨-2*q,p+4*X*q,?_⟩
    rw [pow_succ,mul_assoc,←mul_assoc (C c),map_mul,e,aeval_X]
    simp only [map_mul,map_neg,map_ofNat,map_add,aeval_X]
    linear_combination (aeval zGauss q)*gauss_equations.1

private theorem noncancel (O : ValuationSubring ℚ⸨X⸩) (a b : ℚ⸨X⸩)
    (h : a ≠ 0 → b ≠ 0 → O.valuation a ≠ O.valuation b) :
    O.valuation (a+b) = max (O.valuation a) (O.valuation b) := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  rcases eq_or_ne b 0 with rfl|hb
  · simp
  rcases lt_or_gt_of_ne (h ha hb) with lt|gt
  · rw [O.valuation.map_add_eq_of_lt_right lt,max_eq_right lt.le]
  · rw [O.valuation.map_add_eq_of_lt_left gt,max_eq_left gt.le]

private theorem bound_closed (O : ValuationSubring ℚ⸨X⸩) (r : O.ValueGroup) :
    let v := O.valuation
    let good := fun f : ℚ⸨X⸩ => v (δ f) ≤ r*v f
    (∀ a b, good a → good b → v (a+b) = max (v a) (v b) → good (a+b)) ∧
    (∀ a b, good a → good b → good (a*b)) ∧ (∀ a b, good a → good b → good (a/b)) := by
  let v := O.valuation
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro a b h j e
    rw [map_add,e]
    apply (v.map_add _ _).trans
    exact max_le (h.trans (mul_le_mul_right (le_max_left ..) r))
      (j.trans (mul_le_mul_right (le_max_right ..) r))
  · intro a b h j
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_mul]
    apply (v.map_add _ _).trans
    rw [map_mul,map_mul]
    exact max_le ((mul_le_mul_right j (v a)).trans_eq (by dsimp only [v]; ac_rfl))
      ((mul_le_mul_right h (v b)).trans_eq (by dsimp only [v]; ac_rfl))
  · intro a b h j
    rcases eq_or_ne b 0 with rfl|hb
    · simp
    rw [Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_pow,map_inv₀,map_div₀]
    have hm : v (b*(δ a)-a*(δ b)) ≤ v b * (r*v a) := by
      apply (v.map_sub _ _).trans
      rw [map_mul,map_mul]
      exact max_le (mul_le_mul_right h (v b)) ((mul_le_mul_right j (v a)).trans_eq (by dsimp only [v]; ac_rfl))
    apply (mul_le_mul_right hm ((v b)⁻¹ ^ 2)).trans_eq
    have hn := (map_ne_zero v).mpr hb
    simp only [pow_two,div_eq_mul_inv]
    calc
      _ = ((v b)⁻¹*v b)*((v b)⁻¹*(r*v a)) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ hn,one_mul]; ac_rfl

/-- Every rational function in the archive's allowed subfield obeys the same logarithmic derivative bound. -/
private theorem gauss_forces (O : ValuationSubring ℚ⸨X⸩) (h₂ : O.valuation 2 < 1)
    (hz : O.valuation zGauss = 1)
    (hd : ∀ p : ℚ[X], O.valuation (aeval zGauss p.derivative) ≤ O.valuation (aeval zGauss p))
    (hv : ∀ p : ℚ[X], aeval zGauss p ≠ 0 → ∃ n : ℤ, O.valuation (aeval zGauss p) = O.valuation 2 ^ n)
    (u : ℚ⸨X⸩) (hu : u ∈ Subfield.closure (A : Set ℚ⸨X⸩)) :
    O.valuation (δ u) ≤ O.valuation piG^5 * O.valuation u := by
  let v := O.valuation
  let q := v piG
  let good := fun u : ℚ⸨X⸩ => v (δ u) ≤ q^5*v u
  obtain ⟨qp,ql,v2,vx,vy,dz,dx,dy⟩ := gauss_weights O h₂ hz
  have inj : Function.Injective (fun n : ℤ => q^n) := (zpow_right_strictAnti₀ qp ql).injective
  obtain ⟨add,mul,div⟩ := bound_closed O (q^5)
  have dp (p : ℚ[X]) : good (aeval zGauss p) := by
    change v (δ (aeval zGauss p)) ≤ q^5*v (aeval zGauss p)
    rw [Derivation.map_aeval,smul_eq_mul,map_mul,mul_comm]
    exact mul_le_mul' dz (hd p)
  have ep (p : ℚ[X]) (hp : aeval zGauss p ≠ 0) : ∃ n : ℤ, v (aeval zGauss p) = q^(4*n) := by
    obtain ⟨n,en⟩ := hv p hp
    exact ⟨n,by rw [en,v2,zpow_mul]; rfl⟩
  have block (P : ℚ[X]) : good (aeval x P) ∧
      (aeval x P ≠ 0 → ∃ n : ℤ, v (aeval x P) = q^(2*n)) := by
    obtain ⟨p,s,e⟩ := quadratic_block P
    let a := aeval zGauss p
    let b := aeval zGauss s*x
    have eb (hb : b ≠ 0) : ∃ n : ℤ, v b = q^(4*n+2) := by
      obtain ⟨n,h⟩ := ep s (left_ne_zero_of_mul hb)
      exact ⟨n,by rw [show v b = v (aeval zGauss s)*v x from map_mul ..,h,vx,zpow_add₀ qp.ne']; rfl⟩
    have nc := noncancel O a b (by
      intro ha hb eq
      obtain ⟨m,hm⟩ := ep p ha
      obtain ⟨n,hn⟩ := eb hb
      have := inj ((hm.symm.trans eq).trans hn); omega)
    change aeval x P = a+b at e
    rw [e]
    refine ⟨add _ _ (dp p) (mul _ _ (dp s) dx) nc,?_⟩
    intro hn
    have ne : v (a+b) ≠ 0 := (map_ne_zero v).mpr hn
    rcases le_total (v a) (v b) with h|h
    · rw [nc,max_eq_right h] at ne ⊢
      obtain ⟨n,bn⟩ := eb ((map_ne_zero v).mp ne)
      exact ⟨2*n+1,bn.trans (by congr 1; ring)⟩
    · rw [nc,max_eq_left h] at ne ⊢
      obtain ⟨n,an⟩ := ep p ((map_ne_zero v).mp ne)
      exact ⟨2*n,an.trans (by congr 1; ring)⟩
  have inA (f : A) : good f.val := by
    obtain ⟨P,Q,h⟩ := presentation f
    have e := congrArg Subtype.val h
    change f.val = A.val (aeval xA P) + A.val (aeval xA Q)*yA.val at e
    rw [← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply] at e
    change f.val = aeval xA.val P + aeval xA.val Q*yA.val at e
    rw [wx0,wy0] at e
    rw [e]
    apply add _ _ (block P).1 (mul _ _ (block Q).1 dy)
    apply noncancel
    intro ha hb h
    obtain ⟨i,hi⟩ := (block P).2 ha
    obtain ⟨j,hj⟩ := (block Q).2 (left_ne_zero_of_mul hb)
    have odd : v (aeval x Q*y) = q^(2*j+5) := by rw [map_mul,hj,vy,zpow_add₀ qp.ne']; rfl
    have := inj ((hi.symm.trans h).trans odd); omega
  obtain ⟨a,ha,b,hb,rfl⟩ := Subfield.mem_closure_iff.mp hu
  have sub : Subring.closure (A : Set ℚ⸨X⸩) ≤ A.toSubring := Subring.closure_le.mpr (fun _ h => h)
  exact div _ _ (inA ⟨a,sub ha⟩) (inA ⟨b,sub hb⟩)

/-- The exact dyadic threshold for the literal existential over rational logarithmic derivatives. -/
theorem dyadic_iff (m k : ℕ) :
    IsIntegralForm m A ((2:ℚ⸨X⸩)^k*w^m) (Rat.AbsoluteValue.padic 2) ↔ 5*m ≤ 4*k := by
  refine ⟨?_,integral_at_ceiling _ _ _⟩
  intro h
  obtain ⟨O,hv,h₂,hz,hd,hp⟩ := gauss_data
  obtain ⟨u,hu,hh⟩ := h O hv
  let v := O.valuation
  let q := v piG
  obtain ⟨qp,ql,v2,_,_,_,_,_⟩ := gauss_weights O h₂ hz
  have rateBound : v (δ u / u) ≤ q^5 := by
    rcases eq_or_ne u 0 with rfl|hn
    · simp
    rw [map_div₀, div_le_iff₀ (v.pos_iff.mpr hn)]
    exact gauss_forces O h₂ hz hd hp u hu
  have de : LaurentSeries.derivative ℚ u / u = (δ u/u)*w := by
    change formalD u/u = ((w⁻¹*formalD u)/u)*w
    rw [div_eq_mul_inv,div_eq_mul_inv]
    calc
      _ = (w⁻¹*w)*(formalD u*u⁻¹) := by rw [inv_mul_cancel₀ w_ne,one_mul]
      _ = _ := by ring
  rw [de,map_mul,map_pow,map_pow,map_mul,mul_pow] at hh
  have b := (mul_le_mul_iff_left₀ (pow_pos (v.pos_iff.mpr w_ne) m)).mp hh
  have B := b.trans (pow_le_pow_left₀ zero_le rateBound m)
  change v 2^k ≤ (q^5)^m at B
  rw [v2,←pow_mul,←pow_mul] at B
  exact (pow_right_strictAnti₀ qp ql).le_iff_ge.mp B

/-- At two, dx/y fails the archive test and twice dx/y passes. -/
theorem dx_div_y_at_two :
    ¬ IsIntegralForm 1 A (LaurentSeries.derivative ℚ x / y) (Rat.AbsoluteValue.padic 2) ∧
    IsIntegralForm 1 A (2*(LaurentSeries.derivative ℚ x / y)) (Rat.AbsoluteValue.padic 2) := by
  have e : LaurentSeries.derivative ℚ x/y = 2*w := by
    change formalD x/y = 2*w
    rw [wx]; field_simp [y_nonzero]
  rw [e]
  have hn := (dyadic_iff 1 1).not.mpr (by decide)
  have hy := (dyadic_iff 1 2).mpr (by decide)
  exact ⟨by simpa using hn,by simpa [pow_two,mul_assoc] using hy⟩
end E0
namespace E0
/-- A coarse exact period bound suffices for strict height separation. -/
theorem area_bound :
    5/2 < Real.Gamma (1/4)^4 / (8*Real.sqrt 2*Real.pi) := by
  have πlo := Real.pi_gt_d2
  have πhi := Real.pi_lt_d2
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have sqπ := Real.sq_sqrt Real.pi_pos.le
  have sπ : Real.sqrt Real.pi < 9/5 := by nlinarith
  have s₂ : Real.sqrt 2 < 71/50 := by nlinarith
  have g₂ := Real.convexOn_Gamma.2 (show (1/2:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  norm_num only [smul_eq_mul,show (1/2:ℝ)*(1/2)+(1/2)*1 = 3/4 by norm_num,
    Real.Gamma_one_half_eq,Real.Gamma_one,mul_one] at g₂
  have g₃ : Real.Gamma (3/4) ≤ 7/5 := by linarith
  have r := Real.Gamma_mul_Gamma_one_sub (1/4)
  rw [show (1:ℝ)-1/4=3/4 by norm_num,show Real.pi*(1/4)=Real.pi/4 by ring,Real.sin_pi_div_four] at r
  have eq := (eq_div_iff (by positivity)).mp r
  have pos₁ := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/4)
  have pos₃ := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/4)
  have g₁ : 31/10 < Real.Gamma (1/4) := by
    by_contra! h
    have hh : Real.pi ≤ (31/10:ℝ)*(7/5)*(71/50/2) := calc
      _ = _ := eq.symm
      _ ≤ _ := by gcongr
    linarith
  apply (lt_div_iff₀ (by positivity)).2
  calc
    _ ≤ (5/2:ℝ)*(8*(71/50)*(315/100)) := by gcongr; linarith
    _ < (31/10:ℝ)^4 := by norm_num
    _ < _ := pow_lt_pow_left₀ g₁ (by norm_num) (by decide)

end E0
section Envelope
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting

/-- The minimizer is a positive real degree, including the endpoint at 1. -/
theorem rho_real_envelope {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) :
    IsLeast ((fun e : ℝ => (2*g-2)*(1-1/e)+3*s/e^2) '' Set.Ici 1) (rho g s) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have G : 0 < (g:ℝ)-1 := by linarith
  unfold rho
  split_ifs with h
  · refine ⟨⟨1,by simp,by norm_num⟩,?_⟩
    rintro _ ⟨e,he,rfl⟩
    change 1 ≤ e at he
    have he' : 0 < e := by linarith
    have u₀ : 0 ≤ 1/e := by positivity
    have u₁ : 1/e ≤ 1 := (div_le_one he').2 he
    have hp := mul_nonneg (sub_nonneg.mpr u₁) (show
      0 ≤ 2*((g:ℝ)-1)-3*s*(1/e+1) by nlinarith [mul_nonneg hs (sub_nonneg.mpr u₁)])
    convert (show 3*s ≤ (2*(g:ℝ)-2)*(1-1/e)+3*s*(1/e)^2 by nlinarith) using 1; ring
  · have T : 0 < 3*s := by linarith
    have hs' : s ≠ 0 := by linarith
    refine ⟨⟨3*s/((g:ℝ)-1),(le_div_iff₀ G).2 (by linarith),?_⟩,?_⟩
    · field_simp; ring
    · rintro _ ⟨e,he,rfl⟩
      change 1 ≤ e at he
      have he' : 0 < e := by linarith
      have ident : (2*(g:ℝ)-2)*(1-1/e)+3*s/e^2 -
          (2*g-2-((g:ℝ)-1)^2/(3*s)) = (3*s-((g:ℝ)-1)*e)^2/(3*s*e^2) := by
        field_simp; ring
      apply sub_nonneg.mp
      rw [ident]; positivity

/-- Before the real minimizing degree, a second base change gives the same envelope. -/
theorem rho_tower {g : ℕ} (hg : 2 ≤ g) {s e : ℝ} (he : 1 ≤ e)
    (hk : e*((g:ℝ)-1) ≤ 3*s) :
    (2*g-2)*(1-1/e)+rho g (s/e)/e = rho g s := by
  have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
  have G : 0 < (g:ℝ)-1 := by linarith
  have he' : 0 < e := by linarith
  have hs : 0 < s := by nlinarith [mul_le_mul_of_nonneg_right he G.le]
  have h₁ : (g:ℝ)-1 ≤ 3*(s/e) := by rw [← mul_div_assoc,le_div_iff₀ he']; nlinarith
  have h₂ : (g:ℝ)-1 ≤ 3*s := by nlinarith [mul_le_mul_of_nonneg_right he G.le]
  have formula (t : ℝ) (ht : (g:ℝ)-1 ≤ 3*t) :
      rho g t = 2*g-2-((g:ℝ)-1)^2/(3*t) := by
    unfold rho
    split_ifs with h
    · have eq := le_antisymm h ht
      rw [eq]
      field_simp; ring
    · rfl
  rw [formula _ h₁, formula _ h₂]
  field_simp; ring

/-- Integral degrees can miss the minimum, already for genus two and s = 1/2. -/
theorem rho_integer_strict (n : ℕ) (hn : 0 < n) :
    rho 2 (1/2) < (2:ℝ)*(1-1/n) + 3*(1/2:ℝ)/(n:ℝ)^2 := by
  have hne : (2:ℝ)*n-3 ≠ 0 := by
    intro h
    have H : (2:ℝ)*n = 3 := by linarith
    have : 2*n=3 := by exact_mod_cast H
    omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  norm_num [rho]
  field_simp
  nlinarith [sq_pos_of_ne_zero hne]

/-- Integer degrees attain the real envelope exactly in the endpoint case or when the
interior minimizing degree is itself an integer. -/
theorem rho_integer_attainment {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) :
    (∃ n : ℕ, 0<n ∧ (2*g-2)*(1-1/(n:ℝ))+3*s/(n:ℝ)^2 = rho g s) ↔
      3*s ≤ (g:ℝ)-1 ∨ ∃ n : ℕ, 0<n ∧ (n:ℝ)=3*s/((g:ℝ)-1) := by
  have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
  have gp : 0 < (g:ℝ)-1 := by linarith
  by_cases h : 3*s ≤ (g:ℝ)-1
  · exact ⟨fun _ => Or.inl h,fun _ => ⟨1,by decide,by simp [rho,h]⟩⟩
  · have sp : 0<s := lt_of_le_of_ne hs (by intro z; apply h; rw [←z]; linarith)
    have id (n : ℕ) (hn : 0<n) :
        (2*g-2)*(1-1/(n:ℝ))+3*s/(n:ℝ)^2 - rho g s =
        (3*s-((g:ℝ)-1)*n)^2/(3*s*(n:ℝ)^2) := by
      have np : 0<(n:ℝ) := by exact_mod_cast hn
      rw [rho,ite_eq_right h]
      field_simp
      ring
    constructor
    · rintro ⟨n,hn,eq⟩
      have e := id n hn
      rw [eq,sub_self] at e
      have np : 0<(n:ℝ) := by exact_mod_cast hn
      have nz : 3*s*(n:ℝ)^2≠0 := by positivity
      have zz := (div_eq_zero_iff.mp e.symm).resolve_right nz
      have o := (pow_eq_zero_iff (by decide : 2≠0)).mp zz
      refine Or.inr ⟨n,hn,(eq_div_iff gp.ne').mpr ?_⟩
      linarith only [o]
    · rintro (z|⟨n,hn,eq⟩)
      · exact (h z).elim
      · refine ⟨n,hn,sub_eq_zero.mp ?_⟩
        rw [id n hn,eq]
        field_simp
        ring

/-- At genus one and positive s the real infimum has no finite minimizing degree. -/
theorem rho_genus_one_nonattainment {s e : ℝ} (hs : 0<s) (he : 1 ≤ e) :
    rho 1 s < (2*(1:ℝ)-2)*(1-1/e)+3*s/e^2 := by
  have he' : 0<e := by linarith
  calc
    rho 1 s = 0 := by
      rw [rho,ite_eq_right (by push_cast; linarith)]
      norm_num
    _ < 3*s/e^2 := by positivity
    _ = _ := by ring
end Envelope
namespace E0

/-- Both endpoints refer to the same pointed Laurent algebra. -/
theorem two_sided :
    IsPointedCurve 1 A ∧ HeightLe 1 A (-Real.log 2) ∧
    ∀ h, HeightLe 1 A h → -(1/4:ℝ)*Real.log (529/96)-(3/4:ℝ)*Real.log 2 ≤ h :=
  ⟨pointed,height_upper,fun _ => height_lower⟩

/-- Every admissible height, and its infimum, strictly exceeds the given stable CM expression. -/
theorem disc_infimum_separation :
    let area := Real.Gamma (1/4)^4 / (8*Real.sqrt 2*Real.pi)
    let H := {h : ℝ | HeightLe 1 A h};
    -(1/2:ℝ)*Real.log area-(3/4:ℝ)*Real.log 2 < sInf H ∧ sInf H ≤ -Real.log 2 := by
  let area := Real.Gamma (1/4)^4 / (8*Real.sqrt 2*Real.pi)
  let H := {h : ℝ | HeightLe 1 A h}
  let lo := -(1/4:ℝ)*Real.log (529/96)-(3/4:ℝ)*Real.log 2
  have lb : ∀ h ∈ H, lo ≤ h := fun _ hh => height_lower hh
  have hmem : -Real.log 2 ∈ H := height_upper
  have f : lo ≤ sInf H := le_csInf ⟨_,hmem⟩ lb
  have ar : 5/2 < area := area_bound
  have e := Real.log_lt_log (by norm_num : (0:ℝ)<529/96)
    (show (529/96:ℝ) < area^2 by nlinarith)
  rw [Real.log_pow] at e
  norm_num only [Nat.cast_ofNat] at e
  constructor
  · apply lt_of_lt_of_le _ f
    change -(1/2:ℝ)*Real.log area-(3/4:ℝ)*Real.log 2 < lo
    dsimp only [lo]
    linarith only [e]
  · exact csInf_le ⟨_,lb⟩ hmem

end E0

theorem statement_to_diagonal (h : SharpMordellConjecture.Statement) : PointHeightDiagonal :=
  h.2.2.2.2.2.2.2.1

namespace IntegralExpansion
open E0 (mon)
private def integralSeries (O : Subring ℚ) : Subring ℚ⸨X⸩ where
  carrier := {f | ∀ n, f.coeff n ∈ O}
  zero_mem' n := by simp
  one_mem' n := by rw [HahnSeries.coeff_one]; split_ifs <;> simp
  neg_mem' h n := by rw [HahnSeries.coeff_neg]; exact O.neg_mem (h n)
  add_mem' h j n := O.add_mem (h n) (j n)
  mul_mem' h j n := by rw [HahnSeries.coeff_mul]; exact O.sum_mem fun t _ => O.mul_mem (h t.1) (j t.2)

private theorem mon_integral (O : Subring ℚ) (n : ℤ) : mon n ∈ integralSeries O := by
  intro i
  simp only [mon,HahnSeries.coeff_single]; split_ifs <;> simp

end IntegralExpansion
namespace IntegralExpansion
open Polynomial
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ
private theorem constant_integral (O : Subring ℚ) (c : ℚ) (hc : c ∈ O) : L c ∈ integralSeries O := by
  intro n
  rw [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single]
  split_ifs <;> simp_all

private theorem leading_integral (O : Subring ℚ) {f : ℚ⸨X⸩} (hf : f ∈ integralSeries O) :
    f.leadingCoeff ∈ O := by rw [HahnSeries.leadingCoeff_eq]; exact hf _

private theorem coefficient_descent (O : Subring ℚ) (S : Subring ℚ⸨X⸩)
    (u v : ℚ⸨X⸩) (hx : u.order = -2 ∧ u.leadingCoeff=1) (hy : v.order = -3 ∧ v.leadingCoeff= -1)
    (ou : u ∈ integralSeries O) (ov : v ∈ integralSeries O) (su : u ∈ S) (sv : v ∈ S)
    (hc : ∀ c ∈ O, L c ∈ S) (p q : ℚ[X]) (hi : aeval u p + aeval u q*v ∈ integralSeries O) :
    aeval u p + aeval u q*v ∈ S := by
  let I := integralSeries O
  have vn : v ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (hy.2.trans_ne (by norm_num))
  have pv (s : ℚ[X]) (hs : s ≠ 0) : (aeval u s).leadingCoeff = s.leadingCoeff := by
    rw [E0.lc_poly u hx.1 s hs,hx.2,one_pow,mul_one]
  have ov' : v.orderTop = ((-3:ℤ):WithTop ℤ) := by
    rw [←HahnSeries.order_eq_orderTop_of_ne_zero vn,hy.1]
  have qv (s : ℚ[X]) (hs : s ≠ 0) :
      (aeval u s*v).orderTop = ((-2*(s.natDegree:ℤ)-3:ℤ):WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul,poly_order u hx.1 s hs,ov',←WithTop.coe_add]; rfl
  have part (T : Subring ℚ⸨X⸩) (ut : u ∈ T) (s : ℚ[X]) (ct : L s.leadingCoeff ∈ T) :
      aeval u (C s.leadingCoeff*X^s.natDegree) ∈ T := by
    rw [map_mul,aeval_C,map_pow,aeval_X]; exact T.mul_mem ct (T.pow_mem ut _)
  by_cases hpq : p=0 ∧ q=0
  · simp [hpq.1,hpq.2]
  by_cases h : (aeval u p).orderTop < (aeval u q*v).orderTop
  · have pn : p ≠ 0 := by rintro rfl; simp at h
    have l := leading_integral O hi
    rw [HahnSeries.leadingCoeff_add_eq_left h,pv _ pn] at l
    let t := C p.leadingCoeff*X^p.natDegree
    have split : aeval u p = aeval u p.eraseLead + aeval u t := by rw [←map_add,p.eraseLead_add_C_mul_X_pow]
    have bnd := part I ou p (constant_integral _ _ l)
    have src := part S su p (hc _ l)
    have hrem : aeval u p.eraseLead + aeval u q*v ∈ I := by
      have z := I.sub_mem hi bnd
      rwa [split,add_right_comm,add_sub_cancel_right] at z
    have mem := coefficient_descent O S u v hx hy ou ov su sv hc p.eraseLead q hrem
    rw [split,add_right_comm]
    exact S.add_mem mem src
  · have qn : q ≠ 0 := by
      rintro rfl; simp only [map_zero,zero_mul,HahnSeries.orderTop_zero] at h
      apply hpq
      exact ⟨by
        by_contra hp
        rw [poly_order u hx.1 p hp] at h
        exact h (WithTop.coe_lt_top _),rfl⟩
    have strict : (aeval u q*v).orderTop < (aeval u p).orderTop := by
      by_cases pn : p=0
      · simp only [pn,map_zero,HahnSeries.orderTop_zero,qv _ qn,WithTop.coe_lt_top]
      · rw [poly_order u hx.1 p pn,qv _ qn,WithTop.coe_lt_coe] at h ⊢
        omega
    have l := leading_integral O hi
    rw [HahnSeries.leadingCoeff_add_eq_right strict,HahnSeries.leadingCoeff_mul,pv _ qn,hy.2,mul_neg_one] at l
    have c := (O.neg_mem_iff).mp l
    let t := C q.leadingCoeff*X^q.natDegree
    have split : aeval u q*v = aeval u q.eraseLead*v + aeval u t*v := by
      rw [←add_mul,←map_add,q.eraseLead_add_C_mul_X_pow]
    have bnd := I.mul_mem (part I ou q (constant_integral _ _ c)) ov
    have src := S.mul_mem (part S su q (hc _ c)) sv
    have hrem : aeval u p + aeval u q.eraseLead*v ∈ I := by
      have z := I.sub_mem hi bnd
      rwa [split,←add_assoc,add_sub_cancel_right] at z
    have mem := coefficient_descent O S u v hx hy ou ov su sv hc p q.eraseLead hrem
    rw [split,←add_assoc]
    exact S.add_mem mem src
termination_by p.support.card+q.support.card
decreasing_by all_goals first | exact Nat.add_lt_add_right (eraseLead_support_card_lt ..) _ | exact Nat.add_lt_add_left (eraseLead_support_card_lt ..) _ | (have := p.eraseLead_support_card_lt (by assumption); omega) | (have := q.eraseLead_support_card_lt (by assumption); omega)

end IntegralExpansion

namespace WeierstrassModel
open PowerSeries
private def implicitCoeff {R : Type} [CommRing R] (G : Polynomial (PowerSeries R)) : ℕ → R
  | 0 => 1
  | n+1 => coeff n (G.eval (PowerSeries.mk (fun j => if _h : j ≤ n then implicitCoeff G j else 0)))
termination_by n => n

private theorem implicit_series {R : Type} [CommRing R] (G : Polynomial (PowerSeries R)) :
    ∃ U : PowerSeries R, constantCoeff U = 1 ∧ U = 1 + X*G.eval U := by
  let U := PowerSeries.mk (implicitCoeff G)
  have init : constantCoeff U=1 := by rw [←coeff_zero_eq_constantCoeff_apply]; simp [U,implicitCoeff]
  refine ⟨U,init,?_⟩
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply,map_add,map_mul,constantCoeff_X,
      zero_mul,add_zero,map_one] using init
  | succ n =>
    let T := PowerSeries.mk (fun j => if _h : j ≤ n then implicitCoeff G j else 0)
    have dv : (X : PowerSeries R)^(n+1) ∣ T-U := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      simp [T,U,show j≤n by omega]
    have eq := X_pow_dvd_iff.mp (dv.trans (Polynomial.sub_dvd_eval_sub T U G)) n (by omega)
    rw [map_sub,sub_eq_zero] at eq
    rw [map_add,coeff_succ_X_mul,coeff_one,ite_eq_right (by omega : n+1 ≠ 0),zero_add]
    simpa only [T,U,PowerSeries.coeff_mk,implicitCoeff] using eq

/-- Integral expansions in the tangent parameter t = −x/y for every integral equation. -/
private theorem integer_expansion (W : WeierstrassCurve ℤ) :
    ∃ U V : PowerSeries ℤ, constantCoeff U = 1 ∧ constantCoeff V = 1 ∧ V*U=1 ∧
      U = 1 + C W.a₁*X*U + C W.a₂*X^2*U + C W.a₃*X^3*U^2 +
        C W.a₄*X^4*U^2 + C W.a₆*X^6*U^3 := by
  let Z : Polynomial (PowerSeries ℤ) := Polynomial.X
  let c := Polynomial.C (R:=PowerSeries ℤ)
  let G := c (C W.a₁)*Z + c (C W.a₂*X)*Z + c (C W.a₃*X^2)*Z^2 +
    c (C W.a₄*X^3)*Z^2+c (C W.a₆*X^5)*Z^3
  obtain ⟨U,hU,eq⟩ := implicit_series G
  let V := U.invOfUnit 1
  refine ⟨U,V,hU,by simp [V,constantCoeff_invOfUnit],invOfUnit_mul U 1 hU,?_⟩
  simp only [G,c,Z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at eq
  linear_combination eq
end WeierstrassModel


namespace WeierstrassModel
open Polynomial
private abbrev rhs {R : Type} [CommRing R] (W : WeierstrassCurve R) : R[X] :=
  X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆
private abbrev lin {R : Type} [CommRing R] (W : WeierstrassCurve R) : R[X] := -(C W.a₁*X+C W.a₃)
private abbrev Coord {R : Type} [CommRing R] (W : WeierstrassCurve R) := QuadraticAlgebra R[X] (rhs W) (lin W)
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)
private abbrev Xc : Coord W := .C X
private abbrev Yc : Coord W := ⟨0,1⟩

private abbrev F {S : Type} [CommRing S] (φ : R →+* S) (x y : S) :=
  y^2+φ W.a₁*x*y+φ W.a₃*y-(x^3+φ W.a₂*x^2+φ W.a₄*x+φ W.a₆)
private abbrev Fx {S : Type} [CommRing S] (φ : R →+* S) (x y : S) :=
  φ W.a₁*y-(3*x^2+2*φ W.a₂*x+φ W.a₄)
private abbrev Fy {S : Type} [CommRing S] (φ : R →+* S) (x y : S) :=
  2*y+φ W.a₁*x+φ W.a₃

private def pointMap {S : Type} [CommRing S] [Algebra R S] (u v : S)
    (h : F W (algebraMap R S) u v = 0) : Coord W →ₐ[R] S where
  toFun z := aeval u z.re + aeval u z.im*v
  map_zero' := by simp
  map_one' := by change aeval u 1+aeval u 0*v=1; simp
  map_add' c d := by simp; ring
  map_mul' c d := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,map_neg,map_pow,
      aeval_X,aeval_C]
    dsimp only [F] at h
    linear_combination -(aeval u c.im*aeval u d.im)*h
  commutes' r := by change aeval u (C r)+aeval u 0*v = _; simp

private theorem pointX {S : Type} [CommRing S] [Algebra R S] (u v : S) (h) :
    pointMap W u v h (Xc W) = u := by simp [pointMap,Xc]
private theorem pointY {S : Type} [CommRing S] [Algebra R S] (u v : S) (h) :
    pointMap W u v h (Yc W) = v := by simp [pointMap,Yc]

private theorem normal (z : Coord W) : z = aeval (Xc W) z.re + aeval (Xc W) z.im*Yc W := by
  have cv (p : R[X]) : aeval (Xc W) p = (.C p : Coord W) := by
    let f := IsScalarTower.toAlgHom R R[X] (Coord W)
    change aeval (f X) p = f p
    rw [Polynomial.aeval_algHom,AlgHom.comp_apply,Polynomial.aeval_X_left_apply]
  rw [cv,cv]; apply QuadraticAlgebra.ext <;> simp [Yc]

private theorem ext_hom {S : Type} [CommRing S] [Algebra R S] (f g : Coord W →ₐ[R] S)
    (hx : f (Xc W) = g (Xc W)) (hy : f (Yc W) = g (Yc W)) : f = g := by
  ext z
  rw [normal W z,map_add,map_mul,map_add,map_mul,←aeval_algHom_apply,←aeval_algHom_apply,
    ←aeval_algHom_apply,←aeval_algHom_apply,hx,hy]

private theorem coord_eq : F W (algebraMap R (Coord W)) (Xc W) (Yc W) = 0 := by
  have cast (r : R) : algebraMap R (Coord W) r = QuadraticAlgebra.C (C r) := rfl
  apply QuadraticAlgebra.ext <;> simp [F,cast,Xc,Yc,pow_succ,rhs,lin]

private theorem gradient_coprime (unit : IsUnit W.Δ) :
    IsCoprime (Fx W (algebraMap R (Coord W)) (Xc W) (Yc W)) (Fy W (algebraMap R (Coord W)) (Xc W) (Yc W)) := by
  let φ := algebraMap R (Coord W)
  let x := Xc W
  let y := Yc W
  let dx := Fx W φ x y
  let dy := Fy W φ x y
  let J := Ideal.span ({dx,dy} : Set (Coord W))
  change ∃ a b : Coord W, a*dx+b*dy=1
  apply Ideal.mem_span_pair.mp
  suffices J=⊤ by change (1:Coord W) ∈ J; rw [this]; trivial
  by_contra h
  obtain ⟨M,hM,inc⟩ := Ideal.exists_le_maximal J h
  have : M.IsMaximal := hM
  let π := Ideal.Quotient.mk M
  let j := π.comp φ
  have eq : (W.map j).toAffine.Equation (π x) (π y) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change π y^2 + j W.a₁*π x*π y + j W.a₃*π y = π x^3+j W.a₂*π x^2+j W.a₄*π x+j W.a₆
    apply sub_eq_zero.mp
    simpa only [F,map_sub,map_add,map_mul,map_pow,map_zero,j,RingHom.comp_apply,x,y,φ] using congrArg π (coord_eq W)
  have ns := ((W.map j).toAffine.nonsingular_iff' _ _).mp
    (((W.map j).toAffine.equation_iff_nonsingular_of_Δ_ne_zero (by rw [W.map_Δ]; exact (unit.map j).ne_zero)).mp eq)
  have zeroX : π dx = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (inc (Ideal.subset_span (by simp)))
  have zeroY : π dy = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (inc (Ideal.subset_span (by simp)))
  simp only [dx,dy,Fx,Fy,map_sub,map_pow,map_mul,map_add,map_ofNat] at zeroX zeroY
  exact ns.2.elim (fun neq => neq zeroX) (fun neq => neq zeroY)

private theorem smooth (unit : IsUnit W.Δ) : Algebra.Smooth R (Coord W) := by
  have : Module.FinitePresentation R[X] (Coord W) := Module.finitePresentation_of_projective _ _
  refine ⟨?_,Algebra.FinitePresentation.trans R R[X] (Coord W)⟩
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro S _ _ I hI f
  let φ := algebraMap R S
  let π := Ideal.Quotient.mkₐ R I
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (f (Xc W))
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (f (Yc W))
  change π u = _ at hu
  change π v = _ at hv
  let e := F W φ u v
  have he : π e=0 := by
    simpa only [e,F,map_sub,map_add,map_mul,map_pow,hu,hv,AlgHom.commutes,φ,map_zero]
      using congrArg f (coord_eq W)
  have ei : e ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp he
  have kill (z : S) (hz : z ∈ I) : e*z=0 := by
    have p := Ideal.mul_mem_mul ei hz
    change e*z ∈ I*I at p
    rwa [←sq,hI,Ideal.mem_bot] at p
  obtain ⟨A,B,id⟩ := gradient_coprime W unit
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (f A)
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f B)
  change π a = _ at ha
  change π b = _ at hb
  let g := a*Fx W φ u v+b*Fy W φ u v
  have gi : g-1 ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp (show π (g-1)=0 by
    rw [map_sub,map_one,sub_eq_zero]
    simpa only [g,Fx,Fy,map_add,map_sub,map_mul,map_pow,map_ofNat,AlgHom.commutes,φ,hu,hv,ha,hb,map_one]
      using congrArg f id)
  have fe : F W φ (u-e*a) (v-e*b)=0 := by
    calc
      _ = e-e*g + e^2*(b^2+φ W.a₁*a*b-(3*u+φ W.a₂)*a^2+e*a^3) := by
        have h : F W φ u v=e := rfl
        dsimp only [F,g,Fx,Fy] at h ⊢
        linear_combination h
      _ = 0 := by rw [show e^2=0 by rw [sq,kill e ei],zero_mul,add_zero]; linear_combination -(kill _ gi)
  refine ⟨pointMap W (u-e*a) (v-e*b) fe,ext_hom W _ _ ?_ ?_⟩
  · change π (pointMap W _ _ fe _) = _
    rw [pointX]; simp only [map_sub,map_mul,he,zero_mul,sub_zero,hu]
  · change π (pointMap W _ _ fe _) = _
    rw [pointY]; simp only [map_sub,map_mul,he,zero_mul,sub_zero,hv]
end WeierstrassModel


namespace WeierstrassModel
open E0 (mon)
private abbrev powerLift : PowerSeries ℤ →+* ℚ⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ ℚ).comp (PowerSeries.map (Int.castRingHom ℚ))
private theorem lift_C (c : ℤ) : powerLift (PowerSeries.C c) = (c : ℚ⸨X⸩) := by
  simp only [powerLift,RingHom.comp_apply,PowerSeries.map_C,HahnSeries.ofPowerSeries_C,Int.coe_castRingHom]
  exact map_intCast (HahnSeries.C (Γ:=ℤ) (R:=ℚ)) _
private theorem lift_X : powerLift PowerSeries.X = E0.mon 1 := by
  simp only [powerLift,RingHom.comp_apply,PowerSeries.map_X,HahnSeries.ofPowerSeries_X,E0.mon]
private theorem lift_coeff (P : PowerSeries ℤ) (n : ℤ) : (powerLift P).coeff n =
    if n<0 then 0 else ((PowerSeries.coeff n.natAbs P : ℤ):ℚ) := by
  simp only [powerLift,RingHom.comp_apply,PowerSeries.coeff_coe,PowerSeries.coeff_map,Int.coe_castRingHom]
private theorem liftIntegral (O : Subring ℚ) (P : PowerSeries ℤ) :
    powerLift P ∈ IntegralExpansion.integralSeries O := by
  intro n; rw [lift_coeff]; split_ifs
  · exact O.zero_mem
  · exact intCast_mem O _

private theorem integral_chart (W : WeierstrassCurve ℤ) :
    ∃ x y : ℚ⸨X⸩, F W (Int.castRingHom ℚ⸨X⸩) x y = 0 ∧
      (x.order = -2 ∧ x.leadingCoeff=1) ∧ (y.order = -3 ∧ y.leadingCoeff= -1) ∧
      ∀ O : Subring ℚ, x ∈ IntegralExpansion.integralSeries O ∧ y ∈ IntegralExpansion.integralSeries O := by
  obtain ⟨U,V,hU,hV,vu,eq⟩ := integer_expansion W
  let T := E0.mon 1 (F:=ℚ)
  let p := powerLift U
  let q := powerLift V
  have h : q*p=1 := (map_mul powerLift V U).symm.trans ((congrArg powerLift vu).trans (map_one _))
  have pn : p ≠ 0 := right_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have qn : q ≠ 0 := left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have qp : q = p⁻¹ := by rw [←mul_inv_cancel_right₀ pn q,h,one_mul]
  have Tn : T ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let x := E0.mon (-2)*q
  let y := -(E0.mon (-3)*q)
  have invMon (n : ℕ) : (E0.mon (-(n:ℤ)) : ℚ⸨X⸩) = (T^n)⁻¹ := by
    apply mul_right_cancel₀ (pow_ne_zero n Tn)
    rw [inv_mul_cancel₀ (pow_ne_zero _ Tn)]
    simp only [T,E0.mon,HahnSeries.single_pow,one_pow,HahnSeries.single_mul_single,mul_one]
    rw [show n • (1:ℤ) = (n:ℤ) by simp,neg_add_cancel]; rfl
  have E := congrArg powerLift eq
  simp only [map_add,map_mul,map_one,map_pow,lift_C,lift_X] at E
  change p = 1+ (W.a₁:ℚ⸨X⸩)*T*p+(W.a₂:ℚ⸨X⸩)*T^2*p+(W.a₃:ℚ⸨X⸩)*T^3*p^2+
    (W.a₄:ℚ⸨X⸩)*T^4*p^2+(W.a₆:ℚ⸨X⸩)*T^6*p^3 at E
  have q0 : q.coeff 0=1 := by
    change (powerLift V).coeff 0=1
    rw [lift_coeff]; simp only [lt_irrefl,ite_false,Int.natAbs_zero,PowerSeries.coeff_zero_eq_constantCoeff_apply,hV,Int.cast_one]
  have qo : q.order=0 := E0.order_of_first (q0.trans_ne one_ne_zero) (by
    intro j hj; change (powerLift V).coeff j=0; rw [lift_coeff,ite_eq_left hj])
  have ql : q.leadingCoeff=1 := by rwa [HahnSeries.leadingCoeff_eq,qo]
  have init (i : ℤ) : (E0.mon i*q).order=i ∧ (E0.mon i*q).leadingCoeff=1 := by
    rw [E0.mon,HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) qn,HahnSeries.leadingCoeff_mul,qo,add_zero,ql,mul_one]
    simp [HahnSeries.order_single]
  refine ⟨x,y,?_,?_,?_,?_⟩
  · dsimp only [F,x,y,Int.coe_castRingHom]
    rw [show (E0.mon (-2) : ℚ⸨X⸩) = (T^2)⁻¹ from invMon 2,
      show (E0.mon (-3) : ℚ⸨X⸩) = (T^3)⁻¹ from invMon 3,qp]
    field_simp [pn,Tn]
    linear_combination E
  · exact init (-2)
  · rw [show y = -(E0.mon (-3)*q) from rfl,HahnSeries.order_neg,HahnSeries.leadingCoeff_neg,(init (-3)).1,(init (-3)).2]
    exact ⟨rfl,rfl⟩
  · intro O; let I := IntegralExpansion.integralSeries O
    exact ⟨I.mul_mem (IntegralExpansion.mon_integral O _) (liftIntegral O V),
      I.neg_mem (I.mul_mem (IntegralExpansion.mon_integral O _) (liftIntegral O V))⟩
end WeierstrassModel

namespace WeierstrassModel
open Polynomial
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

private theorem normal_poles (x y : ℚ⸨X⸩) (hx : x.order = -2) (hy : y.order = -3)
    (p q : ℚ[X]) (h : p≠0 ∨ q≠0) :
    ∃ n : ℕ, (aeval x p+aeval x q*y).orderTop = ((-2*(n:ℤ):ℤ):WithTop ℤ) ∨
      (aeval x p+aeval x q*y).orderTop = ((-2*(n:ℤ)-3:ℤ):WithTop ℤ) := by
  by_cases hq : q=0
  · exact ⟨_,Or.inl (by simpa [hq] using poly_order x hx p (h.resolve_right (not_not.mpr hq)))⟩
  have yn : y≠0 := fun e => by simp [e] at hy
  have yo : y.orderTop = ((-3:ℤ):WithTop ℤ) := by rw [←HahnSeries.order_eq_orderTop_of_ne_zero yn,hy]
  have hqy : (aeval x q*y).orderTop = ((-2*(q.natDegree:ℤ)-3:ℤ):WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul,poly_order x hx q hq,yo,←WithTop.coe_add]; rfl
  by_cases hp : p=0
  · exact ⟨_,Or.inr (by simpa [hp] using hqy)⟩
  have hpo := poly_order x hx p hp
  by_cases lt : -2*(p.natDegree:ℤ) < -2*(q.natDegree:ℤ)-3
  · exact ⟨_,Or.inl ((HahnSeries.orderTop_add_eq_left (by rw [hpo,hqy]; exact_mod_cast lt)).trans hpo)⟩
  · have gt : -2*(q.natDegree:ℤ)-3 < -2*(p.natDegree:ℤ) := by omega
    exact ⟨_,Or.inr ((HahnSeries.orderTop_add_eq_right (by rw [hpo,hqy]; exact_mod_cast gt)).trans hqy)⟩

private theorem normal_zero (x y : ℚ⸨X⸩) (hx : x.order = -2) (hy : y.order = -3) (p q : ℚ[X])
    (h : aeval x p+aeval x q*y=0) : p=0 ∧ q=0 := by
  by_contra! fail
  obtain ⟨n,e|e⟩ := normal_poles x y hx hy p q (by tauto) <;>
    rw [h,HahnSeries.orderTop_zero] at e <;> exact WithTop.top_ne_coe e

private theorem genus_data (W : WeierstrassCurve ℚ) (nonsing : W.Δ ≠ 0)
    (x y : ℚ⸨X⸩) (eq : F W (algebraMap ℚ _) x y=0)
    (hx : x.order = -2 ∧ x.leadingCoeff=1) (hy : y.order = -3 ∧ y.leadingCoeff= -1) :
    ∃ (A : Subalgebra ℚ ℚ⸨X⸩) (X Y : A), X.val=x ∧ Y.val=y ∧
      (W.map (algebraMap ℚ A)).toAffine.Equation X Y ∧
      (∀ f : A, ∃ p q : ℚ[X], f=aeval X p+aeval X q*Y) ∧ IsPointedCurve 1 A := by
  let j := pointMap W x y eq
  let A := j.range
  have inj : Function.Injective j := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z H
    obtain ⟨e,d⟩ := normal_zero x y hx.1 hy.1 z.re z.im H
    exact QuadraticAlgebra.ext e d
  let i : Coord W ≃ₐ[ℚ] A := AlgEquiv.ofInjective j inj
  let X₀ := i (Xc W)
  let Y₀ := i (Yc W)
  have xe : X₀.val=x := pointX W x y eq
  have ye : Y₀.val=y := pointY W x y eq
  refine ⟨A,X₀,Y₀,xe,ye,?_,?_,?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    apply sub_eq_zero.mp
    change F W (algebraMap ℚ A) X₀ Y₀=0
    simpa only [F,map_sub,map_add,map_mul,map_pow,AlgEquiv.commutes,map_zero,X₀,Y₀]
      using congrArg i (coord_eq W)
  · intro f; obtain ⟨z,rfl⟩ := i.surjective f
    exact ⟨z.re,z.im,(congrArg i (normal W z)).trans (by
      rw [map_add,map_mul,←aeval_algHom_apply,←aeval_algHom_apply])⟩
  · have := smooth W nonsing.isUnit
    have poles (f : ℚ⸨X⸩) (hf : f ∈ A) : f.order ≤ 0 ∧ f.order ≠ -1 := by
      obtain ⟨z,e⟩ := hf
      change aeval x z.re + aeval x z.im*y = f at e
      by_cases fz : f=0
      · simp [fz]
      have nz : z.re≠0 ∨ z.im≠0 := by by_contra! no; simp [no.1,no.2] at e; exact fz e.symm
      obtain ⟨n,h|h⟩ := normal_poles x y hx.1 hy.1 _ _ nz <;>
        rw [e,←HahnSeries.order_eq_orderTop_of_ne_zero fz,WithTop.coe_eq_coe] at h <;> omega
    refine ⟨Algebra.Smooth.of_equiv i,fun f hf => (poles f hf).1,?_⟩
    suffices B : {k : ℕ | ∀ f ∈ A, f.order ≠ -(k:ℤ)} = {1} by rw [B,Set.encard_singleton]; rfl
    have xx : x ∈ A := xe ▸ X₀.property
    have yy : y ∈ A := ye ▸ Y₀.property
    ext k
    constructor
    · intro h; by_contra bad
      have hne : k ≠ 1 := bad
      by_cases ev : Even k
      · obtain ⟨n,hn⟩ := ev
        exact h (x^n) (A.pow_mem xx _) (by rw [HahnSeries.order_pow,hx.1]; simp; omega)
      · have rep : k=2*((k-3)/2)+3 := by rw [Nat.even_iff] at ev; omega
        let n := (k-3)/2
        exact h (x^n*y) (A.mul_mem (A.pow_mem xx _) yy) (by
          rw [HahnSeries.order_mul (pow_ne_zero _ (HahnSeries.leadingCoeff_ne_zero.mp (hx.2.trans_ne one_ne_zero)))
            (HahnSeries.leadingCoeff_ne_zero.mp (hy.2.trans_ne (by norm_num))),HahnSeries.order_pow,hx.1,hy.1]
          simp [n]; omega)
    · rintro (rfl : k=1); exact fun f hf => (poles f hf).2
end WeierstrassModel

namespace WeierstrassModel
open Polynomial
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

private theorem good_at_unit_discriminant (W : WeierstrassCurve ℤ) {A : Subalgebra ℚ ℚ⸨X⸩} (X₀ Y₀ : A)
    (hE : F W (Int.castRingHom ℚ⸨X⸩) X₀.val Y₀.val = 0)
    (gen : ∀ f : A, ∃ p q : ℚ[X], f = aeval X₀ p + aeval X₀ q*Y₀)
    (hx : X₀.val.order = -2 ∧ X₀.val.leadingCoeff=1)
    (hy : Y₀.val.order = -3 ∧ Y₀.val.leadingCoeff= -1)
    (integ : ∀ O : Subring ℚ, X₀.val ∈ IntegralExpansion.integralSeries O ∧ Y₀.val ∈ IntegralExpansion.integralSeries O)
    (v : FinitePlace ℚ) (hΔ : v (W.Δ:ℚ) = 1) : GoodReduction 1 A v.1 := by
  let O : Subring ℚ := {
    carrier := {q | v q ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := fun h => by simpa using h
    add_mem' := fun {x y} h k => (v.add_le x y).trans (max_le h k)
    mul_mem' := fun {x y} h k => by
      change v (x*y) ≤ 1
      rw [map_mul]; exact (mul_le_mul_of_nonneg_right h (v.1.nonneg y)).trans (by rw [one_mul]; exact k) }
  let I := IntegralExpansion.integralSeries O
  let W' := W.map (Int.castRingHom O)
  have ringEq : F W' (algebraMap O A) X₀ Y₀ = 0 := by
    apply Subtype.ext
    simp only [F,W',WeierstrassCurve.map,Int.coe_castRingHom,map_intCast,Subalgebra.coe_sub,Subalgebra.coe_add,
      Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_zero] 
    exact hE
  let j := pointMap W' X₀ Y₀ ringEq
  let B := j.range
  have jx : j (Xc W') = X₀ := pointX ..
  have jy : j (Yc W') = Y₀ := pointY ..
  have evalP (p : O[X]) : (aeval X₀ p).val = aeval X₀.val (p.map O.subtype) := by
    induction p using Polynomial.induction_on with
    | C c => simp only [aeval_C,map_C]; rfl
    | add f g hf hg => simp only [Polynomial.map_add,map_add,Subalgebra.coe_add,hf,hg]
    | monomial n c ih =>
      rw [pow_succ,←mul_assoc,map_mul,aeval_X,Subalgebra.coe_mul,ih]
      simp only [Polynomial.map_mul,map_X,map_mul,aeval_X]
  have jp (z : Coord W') : (j z).val =
      aeval X₀.val (z.re.map O.subtype)+aeval X₀.val (z.im.map O.subtype)*Y₀.val := by
    change (aeval X₀ z.re).val+(aeval X₀ z.im).val*Y₀.val=_
    rw [evalP,evalP]
  have ji : Function.Injective j := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z he
    obtain ⟨p,q⟩ := normal_zero X₀.val Y₀.val hx.1 hy.1 _ _ ((jp z).symm.trans (congrArg Subtype.val he))
    apply QuadraticAlgebra.ext
    · exact (Polynomial.map_injective O.subtype O.subtype_injective) (by simpa using p)
    · exact (Polynomial.map_injective O.subtype O.subtype_injective) (by simpa using q)
  obtain ⟨sx,sy⟩ := integ O
  have ieval (p : O[X]) : aeval X₀.val (p.map O.subtype) ∈ I := by
    induction p using Polynomial.induction_on with
    | C c => rw [map_C,aeval_C]; exact IntegralExpansion.constant_integral O c c.property
    | add f g hf hg => simpa only [Polynomial.map_add,map_add] using I.add_mem hf hg
    | monomial n c ih =>
      rw [pow_succ,←mul_assoc,Polynomial.map_mul,map_X,map_mul,aeval_X]; exact I.mul_mem ih sx
  have eqI (f : A) : f ∈ B ↔ f.val ∈ I := by
    constructor
    · rintro ⟨z,rfl⟩
      change (j z).val ∈ I
      rw [jp]; exact I.add_mem (ieval _) (I.mul_mem (ieval _) sy)
    · intro hi
      let k := A.val.toRingHom.comp j.toRingHom
      let S := k.range
      have cx : X₀.val ∈ S := ⟨Xc W',congrArg Subtype.val jx⟩
      have cy : Y₀.val ∈ S := ⟨Yc W',congrArg Subtype.val jy⟩
      have cc (t : ℚ) (ht : t ∈ O) : L t ∈ S :=
        ⟨algebraMap O _ ⟨t,ht⟩,congrArg Subtype.val (j.commutes ⟨t,ht⟩)⟩
      obtain ⟨p,q,he⟩ := gen f
      have e : aeval X₀.val p + aeval X₀.val q * Y₀.val = f.val := by
        rw [he]; exact (congrArg₂ (·+·) (aeval_algHom_apply A.val X₀ p)
          (congrArg (·*Y₀.val) (aeval_algHom_apply A.val X₀ q)))
      obtain ⟨z,hz⟩ := IntegralExpansion.coefficient_descent O S X₀.val Y₀.val hx hy sx sy cx cy cc p q (e ▸ hi)
      exact ⟨z,Subtype.ext (hz.trans e)⟩
  have disc : IsDisc 1 v.1 A.val (1:ℚ) := by
    refine ⟨one_ne_zero,fun f => ⟨rfl,by simp⟩,?_⟩
    intro k hk
    have mem (f : A) : f.val ∈ Submodule.span ℚ (Set.range A.val) := Submodule.subset_span ⟨f,rfl⟩
    have h1 := hk.1
    have h2 := hk.2
    interval_cases k
    · exact ⟨X₀.val,mem _,hx.1,hx.2,sx⟩
    · exact ⟨-Y₀.val,mem (-Y₀),by rw [HahnSeries.order_neg]; exact hy.1,
        by rw [HahnSeries.leadingCoeff_neg,hy.2,neg_neg],I.neg_mem sy⟩
    · exact ⟨X₀.val^2,mem (X₀^2),by rw [HahnSeries.order_pow,hx.1]; decide,
        by rw [pow_two,HahnSeries.leadingCoeff_mul,hx.2,mul_one],I.pow_mem sx 2⟩
  have span : Submodule.span ℚ (B : Set A) = ⊤ := by
    apply top_unique
    intro f _
    obtain ⟨p,q,e⟩ := gen f
    have xB : X₀ ∈ B := ⟨_,jx⟩
    have yB : Y₀ ∈ B := ⟨_,jy⟩
    have block (p : ℚ[X]) (y : A) (hy : y ∈ B) :
        aeval X₀ p*y ∈ Submodule.span ℚ (B : Set A) := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add,add_mul]; exact Submodule.add_mem _ hp hq
      | monomial n c =>
        rw [←C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,mul_assoc,←Algebra.smul_def]
        exact Submodule.smul_mem _ c (Submodule.subset_span (B.mul_mem (B.pow_mem xB _) hy))
    rw [e]; exact Submodule.add_mem _ (by simpa using block p 1 B.one_mem) (block q Y₀ yB)
  have ud : IsUnit W'.Δ := by
    rw [show W'.Δ=(W.Δ:O) from W.map_Δ _]
    have hn : (W.Δ:ℚ)≠0 := by intro h; rw [h,map_zero] at hΔ; exact zero_ne_one hΔ
    exact IsUnit.of_mul_eq_one ⟨(W.Δ:ℚ)⁻¹,show v ((W.Δ:ℚ)⁻¹) ≤ 1 by rw [map_inv₀,hΔ,inv_one]⟩
      (Subtype.ext (mul_inv_cancel₀ hn))
  have := smooth W' ud
  exact ⟨A.val,1,O,B,disc,fun _ => Iff.rfl,eqI,span,Algebra.Smooth.of_equiv (AlgEquiv.ofInjective j ji)⟩
end WeierstrassModel

namespace WeierstrassModel
open Polynomial UniqueFactorizationMonoid
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

/-- Every nonsingular integral Weierstrass equation has an archive-literal pointed germ over
the rationals with good reduction at every prime at which its discriminant is a unit. -/
theorem integral_pointed_good (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0) :
    let Wq := W.map (Int.castRingHom ℚ)
    ∃ (A : Subalgebra ℚ ℚ⸨X⸩) (x y : A),
      (Wq.map (algebraMap ℚ A)).toAffine.Equation x y ∧
      (∀ f : A, ∃ p q : ℚ[X], f=aeval x p+aeval x q*y) ∧
      (x.val.order = -2 ∧ x.val.leadingCoeff = 1) ∧
      (y.val.order = -3 ∧ y.val.leadingCoeff = -1) ∧ IsPointedCurve 1 A ∧
      ∀ v : FinitePlace ℚ, v (W.Δ:ℚ) = 1 → GoodReduction 1 A v.1 := by
  let Wq := W.map (Int.castRingHom ℚ)
  obtain ⟨u,v,eq,hu,hv,integral⟩ := integral_chart W
  have eqQ : F Wq (algebraMap ℚ _) u v = 0 := by
    simpa only [Wq,F,WeierstrassCurve.map,Int.coe_castRingHom,map_intCast] using eq
  have hD : Wq.Δ ≠ 0 := by rw [show Wq.Δ=(W.Δ:ℚ) from W.map_Δ _]; exact_mod_cast hd
  obtain ⟨A,x,y,xe,ye,hE,gen,pt⟩ := genus_data Wq hD u v eqQ hu hv
  subst u; subst v
  exact ⟨A,x,y,hE,gen,hu,hv,pt,good_at_unit_discriminant W x y eq gen hu hv integral⟩

private theorem of_bad_support (D : PointHeightDiagonal) (W : WeierstrassCurve ℤ)
    (hd : W.Δ ≠ 0) (hc : W.c₄ ≠ 0) (N : ℕ) (hn : N ≠ 0)
    (inc : ∀ v : FinitePlace ℚ, v (N:ℚ) = 1 → v (W.Δ:ℚ) = 1) :
    3*Real.log |(W.c₄:ℝ)| ≤ 18*Real.log (↑(radical N : ℕ):ℝ) +
      Real.log (Int.gcd (W.c₄^3) W.Δ) + 12*(nestedBound 22 1:ℝ)+3*Real.log 529 := by
  obtain ⟨A,x,y,hE,gen,hx,hy,pt,good⟩ := integral_pointed_good W hd
  exact diagonal_radical (W.map (Int.castRingHom ℚ)) x y hE gen hx hy D N hn pt
    (fun v h => good v (inc v h)) _ _ hc (W.map_c₄ _) (W.map_Δ _)

/-- The conductor-support inequality. The hypothesis on N involves only integer prime
divisibility. For a globally minimal equation one takes the common bad-prime support. -/
theorem integral_model_radical (D : PointHeightDiagonal) (W : WeierstrassCurve ℤ)
    (hd : W.Δ ≠ 0) (hc : W.c₄ ≠ 0) (N : ℕ) (hn : N ≠ 0)
    (support : ∀ p : ℕ, p.Prime → p ∣ W.Δ.natAbs → p ∣ N) :
    3*Real.log |(W.c₄:ℝ)| ≤ 18*Real.log (↑(radical N : ℕ):ℝ) +
      Real.log (Int.gcd (W.c₄^3) W.Δ) + 12*(nestedBound 22 1:ℝ)+3*Real.log 529 := by
  apply of_bad_support D W hd hc N hn
  intro v h
  have va (z : ℤ) : v (z.natAbs:ℚ) = v (z:ℚ) := by
    cases z with
    | ofNat k => rfl
    | negSucc k => rw [Int.negSucc_eq,Int.cast_neg,map_neg_eq_map]; rfl
  rw [←va]
  apply le_antisymm ((show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one (by simp) (map_one v.1))
  apply le_of_not_gt
  intro hbad
  have hn' := ((place_data v).2.1 N).mpr (support _ (place_data v).1 (((place_data v).2.1 _).mp hbad))
  exact hn'.ne h

/-- Unconditional specialization of the support in the preceding implication to the discriminant. -/
theorem discriminant_radical (D : PointHeightDiagonal) (W : WeierstrassCurve ℤ)
    (hd : W.Δ ≠ 0) (hc : W.c₄ ≠ 0) :
    3*Real.log |(W.c₄:ℝ)| ≤ 18*Real.log (↑(radical W.Δ.natAbs : ℕ):ℝ) +
      Real.log (Int.gcd (W.c₄^3) W.Δ) + 12*(nestedBound 22 1:ℝ)+3*Real.log 529 :=
  integral_model_radical D W hd hc _ (Int.natAbs_ne_zero.mpr hd) (fun _ _ h => h)
end WeierstrassModel
namespace FreyModel
open UniqueFactorizationMonoid

private theorem coprime_quad (a b : ℤ) (h : IsCoprime a b) :
    IsCoprime (a^2+a*b+b^2) (a*b*(a+b)) := by
  have ha : IsCoprime (a^2+a*b+b^2) a := by
    convert (h.symm.pow_left (m:=2)).add_mul_left_left (a+b) using 1; ring
  have hb : IsCoprime (a^2+a*b+b^2) b := by
    convert (h.pow_left (m:=2)).add_mul_left_left (a+b) using 1; ring
  have hc : IsCoprime a (a+b) := by
    simpa [add_comm] using h.add_mul_left_right 1
  have hs : IsCoprime (a^2+a*b+b^2) (a+b) := by
    convert (hc.pow_left (m:=2)).add_mul_left_left b using 1; ring
  exact (ha.mul_right hb).mul_right hs

/-- The powers of two introduced by the integral model disappear in the height inequality. -/
theorem gcd_dvd_4096 (a b : ℤ) (h : IsCoprime a b) :
    Int.gcd ((16*(a^2+a*b+b^2))^3) (16*(a*b*(a+b))^2) ∣ 4096 := by
  obtain ⟨r,s,he⟩ := (coprime_quad a b h).pow (m:=3) (n:=2)
  apply Int.gcd_dvd_iff.mpr
  refine ⟨r,256*s,?_⟩
  push_cast
  linear_combination -4096*he

private theorem even_product (a b : ℤ) : 2 ∣ a*b*(a+b) := by
  apply even_iff_two_dvd.mp
  rcases Int.even_or_odd a with ha|ha
  · exact (ha.mul_right b).mul_right _
  rcases Int.even_or_odd b with hb|hb
  · exact (hb.mul_left a).mul_right _
  exact (ha.add_odd hb).mul_left _

private theorem unit_of_factor (v : FinitePlace ℚ) {n z : ℤ} (h : v (n.natAbs:ℚ)=1) (hz : z ∣ n) :
    v (z:ℚ) = 1 := by
  have vi (i : ℕ) : v (i:ℚ) ≤ 1 := (show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one
    (by simp) (map_one v.1)
  have castAbs : v (z.natAbs:ℚ) = v (z:ℚ) := by
    cases z with
    | ofNat k => rfl
    | negSucc k =>
      rw [Int.negSucc_eq,Int.cast_neg,map_neg_eq_map]; rfl
  rw [←castAbs]
  obtain ⟨c,hc⟩ := Int.natAbs_dvd_natAbs.mpr hz
  apply le_antisymm (vi _)
  calc
    1 = v (n.natAbs:ℚ) := h.symm
    _ = v (z.natAbs:ℚ)*v (c:ℚ) := by rw [hc,Nat.cast_mul,map_mul]
    _ ≤ v (z.natAbs:ℚ)*1 := mul_le_mul_of_nonneg_left (vi _) (v.1.nonneg _)
    _ = _ := mul_one _

end FreyModel
namespace FreyModel
open UniqueFactorizationMonoid
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

/-- Explicit radical-cubed consequence for every nondegenerate primitive integer triple. -/
theorem primitive_triple (H : PointHeightDiagonal) (a b : ℤ)
    (hn : a*b*(a+b) ≠ 0) (hab : IsCoprime a b) :
    max (max |(a:ℝ)| |(b:ℝ)|) |(a:ℝ)+(b:ℝ)| ≤
      46*Real.exp (2*(nestedBound 22 1:ℝ))*(↑(radical (a*b*(a+b)).natAbs:ℕ):ℝ)^3 := by
  let Q := a^2+a*b+b^2
  let N := a*b*(a+b)
  let W : WeierstrassCurve ℤ := ⟨0,b-a,0,-a*b,0⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hQ : 0 < Q := by dsimp [Q]; nlinarith [sq_nonneg (a+2*b),sq_pos_of_ne_zero ha]
  have hC : W.c₄ = 16*Q := by
    simp only [W,Q,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
    ring
  have hD : W.Δ = 16*N^2 := by
    simp only [W,N,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have he : (16*Q:ℤ) ≠ 0 := by positivity
  have hΔ : W.Δ ≠ 0 := by rw [hD]; exact mul_ne_zero (by decide) (pow_ne_zero _ hn)
  have h₄ : W.c₄ ≠ 0 := hC.trans_ne he
  have support (v : FinitePlace ℚ) (hv : v (N.natAbs:ℚ)=1) : v (W.Δ:ℚ)=1 := by
    have hn' := unit_of_factor v hv (dvd_refl N)
    have h2 : v (2:ℚ) = 1 := unit_of_factor v hv (even_product a b)
    rw [hD,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,show (16:ℚ)=2^4 by norm_num,map_mul,map_pow,map_pow,h2,hn',one_pow,one_pow,mul_one]
  have Hc := WeierstrassModel.of_bad_support H W hΔ h₄ N.natAbs (Int.natAbs_ne_zero.mpr hn) support
  rw [hC,hD] at Hc
  let R : ℝ := (↑(radical N.natAbs:ℕ):ℝ)
  let G := Int.gcd ((16*Q)^3) (16*N^2)
  change 3*Real.log |((16*Q:ℤ):ℝ)| ≤ 18*Real.log R+Real.log (G:ℝ)+12*(nestedBound 22 1:ℝ)+3*Real.log 529 at Hc
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hcG : 0 < G := Int.gcd_pos_of_ne_zero_left _ (pow_ne_zero 3 he)
  have Gbd : G ≤ 4096 := Nat.le_of_dvd (by decide) (gcd_dvd_4096 a b hab)
  have gcdLog : Real.log (G:ℝ) ≤ 3*Real.log 16 := by
    change Real.log (G:ℝ) ≤ ((3:ℕ):ℝ)*Real.log 16
    rw [← Real.log_pow,show (16:ℝ)^3=4096 by norm_num]
    exact Real.log_le_log (by exact_mod_cast hcG) (by exact_mod_cast Gbd)
  rw [Int.cast_mul,Int.cast_ofNat,abs_of_pos (mul_pos (by norm_num) hQr),Real.log_mul (by norm_num) hQr.ne'] at Hc
  have hR : 0 < R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
  let T := Real.exp (2*(nestedBound 22 1:ℝ))
  have tpos : 0 < T := Real.exp_pos _
  have Qbd : (Q:ℝ) ≤ 529*T^2*R^6 := by
    apply (Real.log_le_log_iff hQr (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow,show Real.log T = 2*(nestedBound 22 1:ℝ) from Real.log_exp _]
    push_cast
    linarith only [Hc,gcdLog]
  have bd (z : ℝ) (hz : z^2 ≤ 4*(Q:ℝ)) : |z| ≤ 46*T*R^3 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]; nlinarith only [hz,Qbd]
  have Qr : (Q:ℝ) = (a:ℝ)^2+a*b+(b:ℝ)^2 := by simp [Q]
  apply max_le
  · apply max_le
    · exact bd _ (by rw [Qr]; nlinarith [sq_nonneg ((a:ℝ)+2*b),sq_nonneg (a:ℝ)])
    · exact bd _ (by rw [Qr]; nlinarith [sq_nonneg (2*(a:ℝ)+b),sq_nonneg (b:ℝ)])
  · exact bd _ (by rw [Qr]; nlinarith [sq_nonneg ((a:ℝ)-b),sq_nonneg ((a:ℝ)+b)])
end FreyModel
namespace E0
open scoped NNReal

private def coefficientVal (v : FinitePlace ℚ) : Valuation ℚ ℝ≥0 where
  toFun q := ⟨v q,v.1.nonneg q⟩
  map_zero' := NNReal.eq (map_zero v.1)
  map_one' := NNReal.eq (map_one v.1)
  map_mul' a b := NNReal.eq (map_mul v.1 a b)
  map_add_le_max' a b := v.add_le a b

private def seriesMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    HahnSeries ℤ R →+* HahnSeries ℤ S where
  toFun a := a.map f
  map_zero' := HahnSeries.map_zero f.toMonoidWithZeroHom.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

private theorem dominate_reduction {K D : Type} [Field K] [Field D] (R : Subring K) (r : R →+* D) :
    ∃ B : ValuationSubring K, R ≤ B.toSubring ∧ ∀ z : R, B.valuation z.val = 1 ↔ r z ≠ 0 := by
  let P := RingHom.ker r
  have : P.IsPrime := RingHom.ker_isPrime r
  let M := LocalSubring.ofPrime R P
  obtain ⟨B,hB⟩ := M.exists_le_valuationSubring
  let i := Subring.inclusion hB.1
  have : IsLocalHom i := hB.2
  refine ⟨B,(LocalSubring.le_ofPrime R P).trans hB.1,fun z => ?_⟩
  have h := B.valuation_eq_one_iff (i (algebraMap R M.toSubring z))
  exact h.symm.trans ((isUnit_map_iff i _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ P _))

private abbrev localSeries (v : FinitePlace ℚ) :=
  IntegralExpansion.integralSeries (coefficientVal v).valuationSubring.toSubring

private theorem coefficient_valuation (v : FinitePlace ℚ) :
    ∃ B : ValuationSubring ℚ⸨X⸩,
      (∀ q, L q ∈ B ↔ v q ≤ 1) ∧ localSeries v ≤ B.toSubring ∧
      ∀ z : localSeries v, B.valuation z.val = 1 ↔ ∃ i, v (z.val.coeff i) = 1 := by
  let V := (coefficientVal v).valuationSubring
  let R := localSeries v
  let incl := seriesMap V.subtype
  have inj : Function.Injective incl := by
    intro a b e
    apply HahnSeries.ext; funext i; apply Subtype.ext
    exact congrArg (fun f : ℚ⸨X⸩ => f.coeff i) e
  let liftF (z : R) : HahnSeries ℤ V :=
    ⟨fun i => ⟨z.val.coeff i,z.property i⟩,z.val.isPWO_support.mono (fun n hn he => hn (Subtype.ext he))⟩
  have left (z : R) : incl (liftF z) = z.val := rfl
  let j : R →+* HahnSeries ℤ V := {
    toFun := liftF
    map_zero' := inj ((left 0).trans (map_zero incl).symm)
    map_one' := inj ((left 1).trans (map_one incl).symm)
    map_add' a b := inj (by rw [map_add,left,left,left]; rfl)
    map_mul' a b := inj (by rw [map_mul,left,left,left]; rfl) }
  let r := (seriesMap (IsLocalRing.residue V)).comp j
  obtain ⟨B,hB,unit⟩ := dominate_reduction R r
  have units (z : R) : B.valuation z.val = 1 ↔ ∃ i, v (z.val.coeff i) = 1 := by
    rw [unit]
    have coef (i : ℤ) : (r z).coeff i ≠ 0 ↔ v (z.val.coeff i)=1 := by
      change IsLocalRing.residue V ((liftF z).coeff i) ≠ 0 ↔ _
      rw [IsLocalRing.residue_ne_zero_iff_isUnit,V.valuation_eq_one_iff,
        ← (coefficientVal v).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one]
      exact NNReal.coe_inj.symm
    constructor
    · intro h; by_contra! n
      apply h; ext i; exact not_ne_iff.mp (fun hi => n i ((coef i).mp hi))
    · rintro ⟨i,hi⟩ he
      have := (coef i).mpr hi; simp [he] at this
  have constIn (q : ℚ) (hq : v q ≤ 1) : L q ∈ R := by
    intro n
    change v ((L q).coeff n) ≤ 1
    by_cases hn : n=0
    · subst n; simpa only [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_same] using hq
    · rw [show (L q).coeff n=0 by simp only [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single,ite_eq_right hn],map_zero]; norm_num
  refine ⟨B,fun q => ⟨?_,fun h => hB (constIn q h)⟩,hB,units⟩
  intro hq
  by_contra! H
  have ne : q ≠ 0 := by rintro rfl; rw [map_zero] at H; linarith
  have hi : v q⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ H
  let z : R := ⟨L q⁻¹,constIn _ hi.le⟩
  have hu : B.valuation z.val = 1 := by
    apply (B.valuation_eq_one_iff ⟨z.val,hB z.property⟩).mp
    exact IsUnit.of_mul_eq_one ⟨L q,hq⟩ (Subtype.ext (show L q⁻¹*L q=1 by rw [←map_mul,inv_mul_cancel₀ ne,map_one]))
  obtain ⟨i,he⟩ := (units z).mp hu
  change v ((L q⁻¹).coeff i)=1 at he
  by_cases e : i=0
  · subst i; rw [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_same] at he; exact hi.ne he
  · rw [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single,ite_eq_right e,map_zero] at he; exact zero_ne_one he

private theorem coefficient_max (v : FinitePlace ℚ) {f : ℚ⸨X⸩} (hf : f ∈ localSeries v) (hn : f ≠ 0) :
    ∃ i, f.coeff i ≠ 0 ∧ ∀ j, v (f.coeff j) ≤ v (f.coeff i) := by
  let p : ℝ := (v.maximalIdeal.asIdeal.absNorm:ℝ)
  have hp : 1 < p := by dsimp [p]; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have discrete (q : ℚ) (hq : q ≠ 0) : ∃ n : ℤ, v q = p^n := by
    rw [←FinitePlace.norm_embedding_eq,FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ ((v.maximalIdeal.valuation ℚ).ne_zero_iff.mpr hq),NNReal.coe_zpow]
    exact ⟨_,rfl⟩
  let P := fun n : ℤ => ∃ i, v (f.coeff i) = p^n
  have nz : f.coeff f.order ≠ 0 := by rwa [←HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_ne_zero]
  obtain ⟨n,he⟩ := discrete _ nz
  obtain ⟨k,⟨i,hi⟩,maximal⟩ := Int.exists_greatest_of_bdd (P:=P)
    ⟨0,fun k ⟨j,hj⟩ => (zpow_le_zpow_iff_right₀ hp).mp (by rw [zpow_zero,←hj]; exact hf j)⟩ ⟨n,_,he⟩
  refine ⟨i,fun hz => ?_,fun j => ?_⟩
  · rw [hz,map_zero] at hi; exact (zpow_ne_zero _ (zero_lt_one.trans hp).ne') hi.symm
  · by_cases hz : f.coeff j=0
    · rw [hz,map_zero]; exact v.1.nonneg _
    obtain ⟨l,hl⟩ := discrete _ hz
    rw [hl,hi]
    exact zpow_le_zpow_right₀ hp.le (maximal l ⟨j,hl⟩)
end E0

namespace E0
open Polynomial
local instance : CharZero ℚ⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=ℚ)).injective
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

private theorem finite_window (v : FinitePlace ℚ) (d : ℕ) : window d (2:ℚ) ∈ localSeries v := by
  let V := (coefficientVal v).valuationSubring
  intro n
  rw [window_coeff,unit_coeff]
  split_ifs <;> try exact V.zero_mem
  apply V.toSubring.mul_mem (V.toSubring.pow_mem (V.toSubring.neg_mem (natCast_mem _ 2)) _)
  cases (n+(d:ℤ)).natAbs/4 with
  | zero => rw [coeff_branch_zero]; exact V.one_mem
  | succ k => rw [coeff_branch_succ]; exact V.toSubring.neg_mem (natCast_mem _ _)

private theorem bounded_derivative (v : FinitePlace ℚ) {f : ℚ⸨X⸩} (h : f ∈ localSeries v) :
    D f ∈ localSeries v := by
  let V := (coefficientVal v).valuationSubring
  intro n
  rw [D_coeff]
  exact V.toSubring.mul_mem (V.toSubring.add_mem (intCast_mem _ _) V.one_mem) (h _)

private theorem finite_scalar_le (v : FinitePlace ℚ) (hv : v (2:ℚ)=1) (m : ℕ) (c : ℚ)
    (H : IsIntegralForm m A (L c*w^m) v.1) : v c ≤ 1 := by
  let R := localSeries v
  obtain ⟨B,hc,inc,units⟩ := coefficient_valuation v
  let val := B.valuation
  have sx : x ∈ R := finite_window v 2
  have sy : y ∈ R := R.neg_mem (finite_window v 3)
  have yinit := window_initial 3 (2:ℚ)
  have yu : val y = 1 := (units ⟨y,sy⟩).mpr ⟨-3,by
    change v ((-window 3 (2:ℚ)).coeff (-3))=1
    rw [HahnSeries.coeff_neg,map_neg_eq_map,← (show (window 3 (2:ℚ)).order = -3 from yinit.1),
      ← HahnSeries.leadingCoeff_eq,yinit.2,map_one]⟩
  have dx : val (D x) = 1 := (units ⟨D x,bounded_derivative v sx⟩).mpr ⟨-3,by
    have xi := window_initial 2 (2:ℚ)
    have e : x.coeff (-2) = 1 := by
      rw [←show x.order = -2 from xi.1, ←HahnSeries.leadingCoeff_eq]; exact xi.2
    change v ((D x).coeff (-3)) = 1
    rw [D_coeff]; norm_num only [Int.cast_neg,Int.cast_ofNat,show (-3:ℤ)+1 = -2 by decide,
      show (-3:ℚ)+1=-2 by norm_num,e,mul_one,map_neg_eq_map,hv]⟩
  have u2 : val 2 = 1 := by
    apply (B.valuation_eq_one_iff ⟨2,natCast_mem B.toSubring 2⟩).mp
    exact IsUnit.of_mul_eq_one ⟨(2:ℚ⸨X⸩)⁻¹,by
      have he := (hc ((2:ℚ)⁻¹)).mpr (by rw [map_inv₀,hv,inv_one])
      simpa only [map_inv₀,map_ofNat] using he⟩ (Subtype.ext (mul_inv_cancel₀ (by norm_num)))
  have wu : val w = 1 := by
    change val (D x/(2*y))=1
    rw [map_div₀,map_mul,u2,yu,dx,one_mul,div_one]
  have dz (z : ℚ⸨X⸩) (hz : z ∈ R) : val (D z) ≤ val z := by
    by_cases h0 : z=0
    · subst z; change val (formalD 0) ≤ _; simp
    obtain ⟨i,hi,bd⟩ := coefficient_max v hz h0
    let r := (z.coeff i)⁻¹
    let Z := L r*z
    have vpos : 0 < v (z.coeff i) := v.1.pos hi
    have hZ : Z ∈ R := by
      intro j
      change v ((L r*z).coeff j) ≤ 1
      rw [scaled_coeff,map_mul,show v r = (v (z.coeff i))⁻¹ from map_inv₀ v.1 _,inv_mul_le_iff₀ vpos,mul_one]
      exact bd j
    have unitZ : val Z = 1 := (units ⟨Z,hZ⟩).mpr ⟨i,by
      change v ((L r*z).coeff i) = 1
      rw [scaled_coeff,show r*z.coeff i=1 from inv_mul_cancel₀ hi,map_one]⟩
    have zbound := (B.valuation_le_one_iff _).mpr (inc (bounded_derivative v hZ))
    have dv : D Z = L r * D z := by
      ext k; change (D (L r*z)).coeff k = _
      rw [D_coeff,scaled_coeff,scaled_coeff,D_coeff]; ring
    change val (D Z) ≤ 1 at zbound
    rw [←unitZ,dv,show Z = L r*z from rfl,map_mul,map_mul] at zbound
    exact (mul_le_mul_iff_right₀ (val.pos_iff.mpr ((_root_.map_ne_zero L).mpr (inv_ne_zero hi)))).mp zbound
  let S := Subfield.closure (R : Set ℚ⸨X⸩)
  have rational (q : ℚ) : L q ∈ S := by
    change algebraMap ℚ ℚ⸨X⸩ q ∈ S
    simp
  have eS (p : ℚ[X]) : aeval x p ∈ S := by
    induction p using Polynomial.induction_on with
    | C c => rw [aeval_C]; exact rational _
    | add _ _ h k => rw [map_add]; exact S.add_mem h k
    | monomial n c ih =>
      rw [pow_succ,←mul_assoc,map_mul,aeval_X]; exact S.mul_mem ih (Subfield.subset_closure sx)
  have inS : Subfield.closure (A : Set ℚ⸨X⸩) ≤ S := by
    apply Subfield.closure_le.mpr
    rintro z ⟨f,rfl⟩
    exact S.add_mem (eS _) (S.mul_mem (eS _) (Subfield.subset_closure sy))
  obtain ⟨u,hu,he⟩ := H B hc
  have rate (a : ℚ⸨X⸩) (ha : a ∈ R) : val (D a/a) ≤ 1 := by
    by_cases e : a=0
    · simp [e]
    rw [map_div₀,div_le_one₀ (val.pos_iff.mpr e)]
    exact dz a ha
  have vr : val (D u/u) ≤ 1 := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Subfield.mem_closure_iff.mp (inS hu)
    have sub : Subring.closure (R : Set ℚ⸨X⸩) ≤ R := Subring.closure_le.mpr fun _ h => h
    rcases eq_or_ne a 0 with rfl|hna
    · simp
    rcases eq_or_ne b 0 with rfl|hnb
    · simp
    have eq : D (a/b)/(a/b) = D a/a-D b/b := by
      change formalD (a/b)/(a/b)=formalD a/a-formalD b/b
      rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp [hna,hnb]
    rw [eq]
    exact (val.map_sub _ _).trans (max_le (rate a (sub ha)) (rate b (sub hb)))
  change val (L c*w^m) ≤ val (D u/u)^m at he
  rw [map_mul,map_pow,wu,one_pow,mul_one] at he
  exact (hc c).mp ((B.valuation_le_one_iff _).mp (he.trans (pow_le_one₀ zero_le vr)))
end E0

namespace E0
local instance : CharZero ℚ⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=ℚ)).injective
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

private theorem scalar_integral_mono (m : ℕ) (v : AbsoluteValue ℚ ℝ) {c d : ℚ} (hd : d ≠ 0)
    (le : v c ≤ v d) (H : IsIntegralForm m A (L d*w^m) v) : IsIntegralForm m A (L c*w^m) v := by
  intro O hO
  obtain ⟨u,hu,hy⟩ := H O hO
  have mem := (hO (c/d)).mpr (by rw [map_div₀,div_le_one₀ (v.pos hd)]; exact le)
  have hle := (O.valuation_le_one_iff _).mpr mem
  rw [map_div₀,map_div₀,div_le_one₀ (O.valuation.pos_iff.mpr ((map_ne_zero L).mpr hd))] at hle
  refine ⟨u,hu,le_trans ?_ hy⟩
  simp only [map_mul]
  exact mul_le_mul_left hle _

/-- All rational multiples, including those with an odd denominator, obey the sharp dyadic test. -/
theorem dyadic_scalar_iff (m : ℕ) (hm : 0 < m) (c : ℚ) (hc : c ≠ 0) :
    IsIntegralForm m A (algebraMap ℚ ℚ⸨X⸩ c*w^m) (Rat.AbsoluteValue.padic 2) ↔
      (Rat.AbsoluteValue.padic 2) c ≤ (Rat.AbsoluteValue.padic 2) ((2:ℚ)^((5*m+3)/4)) := by
  let k := (5*m+3)/4
  let p := Rat.AbsoluteValue.padic 2
  have p2 : p (2:ℚ) = (2:ℝ)⁻¹ := by
    change ((padicNorm 2 2:ℚ):ℝ) = _
    rw [show padicNorm 2 2 = (2:ℚ)⁻¹ from padicNorm.padicNorm_p (p:=2) (by decide)]
    norm_num
  have power (n : ℕ) : p ((2:ℚ)^n) = (2:ℝ)^(-(n:ℤ)) := by rw [map_pow,p2,inv_pow,zpow_neg,zpow_natCast]
  have pc : p c = (2:ℝ)^(-padicValRat 2 c) := by
    change ((padicNorm 2 c:ℚ):ℝ) = _
    rw [padicNorm.eq_zpow_of_nonzero hc,Rat.cast_zpow]; norm_num
  change IsIntegralForm m A (L c*w^m) p ↔ p c ≤ p ((2:ℚ)^k)
  constructor
  · intro H; by_contra! Hc
    have bad : padicValRat 2 c < (k:ℤ) := by
      rw [pc,power,zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)] at Hc; omega
    have hle : p ((2:ℚ)^(k-1)) ≤ p c := by
      rw [power,pc,zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)]
      dsimp [k] at *; omega
    have h := scalar_integral_mono m p hc hle H
    simp only [map_pow,map_ofNat] at h
    have := (dyadic_iff m (k-1)).mp h
    dsimp [k] at this; omega
  · intro le
    have h := (dyadic_iff m k).mpr (by dsimp [k]; omega)
    exact scalar_integral_mono m p (pow_ne_zero _ (by decide)) le (by simpa only [map_pow,map_ofNat] using h)

private theorem abs_at_two (v : FinitePlace ℚ) (h : v (2:ℚ) < 1) : v.1 = Rat.AbsoluteValue.padic 2 := by
  have char (t : FinitePlace ℚ) (ht : t (2:ℚ) < 1) : placePrime t = 2 := by
    have D := (place_data t).2.1 2
    have d : placePrime t ∣ 2 := D.mp ht
    exact ((Nat.dvd_prime Nat.prime_two).mp d).resolve_left ((place_data t).1.ne_one)
  have uniq (t : FinitePlace ℚ) (ht : t ≠ v) : t (2:ℚ)=1 := by
    apply le_antisymm ((show IsNonarchimedean t.1 from t.add_le).apply_natCast_le_one (n:=2) (by simp) (map_one t.1))
    exact le_of_not_gt fun lt => ht (placePrime_injective ((char t lt).trans (char v h).symm))
  have logp := finite_logs (K:=ℚ) 2 (by decide)
  rw [finsum_eq_single _ v (by intro t ht; rw [show ((2:ℕ):ℚ)=2 by rfl,uniq t ht,Real.log_one])] at logp
  have v2 : v (2:ℚ)=(2:ℝ)⁻¹ := by
    apply (Real.log_injOn_pos.eq_iff (show 0 < v (2:ℚ) from FinitePlace.pos_iff.mpr (by decide)) (show 0<(2:ℝ)⁻¹ by norm_num)).mp
    simpa only [Nat.cast_ofNat,Module.finrank_self,Nat.cast_one,neg_mul,one_mul,Real.log_inv] using logp
  apply Rat.AbsoluteValue.eq_on_nat_iff_eq.mp
  refine @induction_on_primes (fun n => v.1 (n:ℚ) = (Rat.AbsoluteValue.padic 2) (n:ℚ)) (by simp) (by simp) ?_
  intro p a hp ih
  rw [Nat.cast_mul,map_mul,map_mul,ih]
  congr 1
  by_cases he : p=2
  · subst p; refine v2.trans ?_
    rw [Nat.cast_ofNat,Rat.AbsoluteValue.padic_eq_padicNorm,
      show padicNorm 2 2 = (2:ℚ)⁻¹ from padicNorm.padicNorm_p (p:=2) (by decide)]
    norm_num
  have D : ¬2 ∣ p := by
    intro hd; exact he (hp.eq_one_or_self_of_dvd 2 hd |>.resolve_left (by decide)).symm
  have norm : v (p:ℚ)=1 := by
    apply le_antisymm ((show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one (by simp) (map_one v.1))
    exact le_of_not_gt fun lt => D (char v h ▸ ((place_data v).2.1 p).mp lt)
  refine norm.trans ?_
  rw [Rat.AbsoluteValue.padic_eq_padicNorm,(padicNorm.nat_eq_one_iff (p:=2) p).mpr D,Rat.cast_one]

end E0

namespace E0
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

/-- The complete scalar lattice at every rational finite place. -/
theorem finite_scalar_iff (v : FinitePlace ℚ) (m : ℕ) (hm : 0 < m) (c : ℚ) (hc : c ≠ 0) :
    IsIntegralForm m A (algebraMap ℚ ℚ⸨X⸩ c*w^m) v.1 ↔ v c ≤ v ((2:ℚ)^((5*m+3)/4)) := by
  by_cases h₂ : v (2:ℚ) = 1
  · constructor
    · intro H
      rw [map_pow,h₂,one_pow]
      exact finite_scalar_le v h₂ m c H
    · intro H
      apply scalar_integral_mono m v.1 (pow_ne_zero _ (by decide)) H
      simpa only [map_pow,map_ofNat] using integral_at_ceiling v.1 m ((5*m+3)/4) (by omega)
  have hv : v (2:ℚ) ≤ 1 := (show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one (n:=2) (by simp) (map_one v.1)
  have he := abs_at_two v (lt_of_le_of_ne hv h₂)
  change IsIntegralForm m A (algebraMap ℚ ℚ⸨X⸩ c*w^m) v.1 ↔ v.1 c ≤ v.1 _
  rw [he]; exact dyadic_scalar_iff m hm c hc

/-- The finite contribution to FormsLe is attained. This equivalence leaves precisely
the archimedean unit-mass test, for all of its permitted presentations. -/
theorem formsLe_iff_mass (m : ℕ) (hm : 0 < m) (h : ℝ) :
    FormsLe m A (h-(((5*m+3)/4:ℕ):ℝ)*Real.log 2) ↔
      ∀ c : InfinitePlace ℚ → ℚ,
        (∀ v, c v ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass m A (L (c v)*w^m) σ) →
        ∑ v : InfinitePlace ℚ, v.mult*Real.log (v (c v)) ≤ h := by
  let k := (5*m+3)/4
  let d : ℚ := 2^k
  have hd : d ≠ 0 := pow_ne_zero _ (by decide)
  have lg : (∑ᶠ v : FinitePlace ℚ, Real.log (v d)) = -(k:ℝ)*Real.log 2 := by
    have e := finite_logs (K:=ℚ) (2^k) (pow_pos (by decide) _)
    simpa only [d,Nat.cast_pow,Nat.cast_ofNat,Module.finrank_self,Nat.cast_one,neg_mul,one_mul,Real.log_pow] using e
  rw [formsLe_iff_scalars]
  constructor
  · intro H c hi
    have b := H c (fun _ => d) hi (fun v => ⟨hd,(finite_scalar_iff v m hm d hd).mpr le_rfl⟩)
      (FinitePlace.hasFiniteMulSupport hd)
    rw [lg] at b
    change _ ≤ h-(k:ℝ)*Real.log 2 at b
    linarith
  · intro H c ds hi hf hs
    have logle (v : FinitePlace ℚ) := Real.log_le_log (v.1.pos (hf v).1) ((finite_scalar_iff v m hm (ds v) (hf v).1).mp (hf v).2)
    have st : Function.HasFiniteSupport (fun v : FinitePlace ℚ => Real.log (v (ds v))) :=
      hs.subset (by intro v hv he; exact hv (by simp [he]))
    have sd : Function.HasFiniteSupport (fun v : FinitePlace ℚ => Real.log (v d)) :=
      (FinitePlace.hasFiniteMulSupport hd).subset (by intro v hv he; exact hv (by simp [he]))
    have b := finsum_le_finsum st sd logle
    rw [lg] at b
    change _ ≤ h-(k:ℝ)*Real.log 2
    linarith only [b,H c hi]

end E0

namespace E0

/-- Fable's positive-degree forms bound follows from the archimedean mass estimate alone. -/
theorem fable_forms_of_mass (m : ℕ) (hm : 0 < m) (area : ℝ)
    (mass : ∀ c : InfinitePlace ℚ → ℚ,
      (∀ v, c v ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
        HasUnitMass m A (algebraMap ℚ ℚ⸨X⸩ (c v)*w^m) σ) →
      ∑ v : InfinitePlace ℚ, v.mult*Real.log (v (c v)) ≤ -(m:ℝ)/2*Real.log area) :
    FormsLe m A (-(m:ℝ)/2*Real.log area-(((5*m+3)/4:ℕ):ℝ)*Real.log 2) ∧
    FormsLe m A (-(m:ℝ)/2*Real.log area-(((3*m+3)/4:ℕ):ℝ)*Real.log 2) := by
  have sharp := (formsLe_iff_mass m hm (-(m:ℝ)/2*Real.log area)).mpr mass
  refine ⟨sharp,?_⟩
  intro a b ha hb hs
  apply (sharp a b ha hb hs).trans
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact_mod_cast (show (3*m+3)/4 ≤ (5*m+3)/4 by omega)

/-- The two dyadic corrections differ in every positive degree, including multiples of four. -/
theorem strict_forms_correction (m : ℕ) (hm : 0 < m) (area : ℝ) :
    -(m:ℝ)/2*Real.log area-(((5*m+3)/4:ℕ):ℝ)*Real.log 2 <
    -(m:ℝ)/2*Real.log area-(((3*m+3)/4:ℕ):ℝ)*Real.log 2 := by
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_right _ (Real.log_pos (by norm_num))
  have hk : (3*m+3)/4 < (5*m+3)/4 := by
    by_cases h : m = 1
    · subst m; decide
    · omega
  exact_mod_cast hk

end E0

end Wave10Certification
namespace Wave10Certification.E0
open Polynomial
local instance : CharZero ℚ⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=ℚ)).injective
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

def invariantD (f : Coord) : Coord :=
  ⟨2*f.im.derivative*(X^3-2*X)+f.im*(3*X^2-2), 2*f.re.derivative⟩

theorem chart_derivative (f : Coord) :
    LaurentSeries.derivative ℚ (embed f) = w*embed (invariantD f) := by
  have dx : δ x = 2*y := δ_eqns.2.1
  have dy : δ y = 3*x^2-2 := by
    change w⁻¹*formalD y=_; rw [wy]; field_simp [w_ne]
  have eq : δ (embed f) = embed (invariantD f) := by
    change δ (aeval x f.re+aeval x f.im*y)=aeval x (2*f.im.derivative*(X^3-2*X)+f.im*(3*X^2-2))+
      aeval x (2*f.re.derivative)*y
    rw [map_add,Derivation.leibniz,δ.map_aeval,δ.map_aeval,dx,dy]
    simp only [smul_eq_mul,map_add,map_sub,map_pow,map_mul,map_ofNat,aeval_X]
    rw [←curve_equation]; ring
  change w⁻¹ * formalD (embed f) = _ at eq
  rw [← eq]; change formalD (embed f) = _; field_simp [w_ne]

def evalAt (z Y : ℂ) (e : Y^2=z^3-2*z) : A →ₐ[ℚ] ℂ :=
  (pointMap z Y e).comp coordEquiv.symm.toAlgHom

theorem eval_presentation {m : ℕ} {c : ℚ} (φ a b : A)
    (he : b.val*(algebraMap ℚ ℚ⸨X⸩ c*w^m) = a.val*(LaurentSeries.derivative ℚ φ.val)^m)
    (z Y : ℂ) (e : Y^2=z^3-2*z) :
    evalAt z Y e b*(c:ℂ)=evalAt z Y e a*(pointMap z Y e (invariantD (coordEquiv.symm φ)))^m := by
  have hv (p : A) : embed (coordEquiv.symm p)=p.val := congrArg Subtype.val (coordEquiv.apply_symm_apply p)
  have ec : coordEquiv.symm b * algebraMap ℚ Coord c = coordEquiv.symm a*(invariantD (coordEquiv.symm φ))^m := by
    apply embed_injective
    rw [map_mul,map_mul,map_pow,AlgHom.commutes,hv,hv]
    apply mul_right_cancel₀ (pow_ne_zero m w_ne)
    rw [← hv φ,chart_derivative,mul_pow] at he
    linear_combination he
  have hc : algebraMap ℚ ℂ c = (c:ℂ) := RingHom.congr_fun (Subsingleton.elim _ (Rat.castHom ℂ)) c
  simpa only [evalAt,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,map_mul,map_pow,AlgHom.commutes,hc] using
    congrArg (pointMap z Y e) ec

def normPolynomial (f : Coord) : ℚ[X] := f.re^2-f.im^2*(X^3-2*X)

theorem normPolynomial_ne {f : Coord} (hf : f ≠ 0) : normPolynomial f ≠ 0 := by
  intro e
  let f' : Coord := ⟨f.re,-f.im⟩
  have hf' : f'≠0 := by
    intro h; apply hf; apply QuadraticAlgebra.ext
    · have hr := congrArg (fun u : Coord => u.re) h
      exact hr
    · have he : -f.im = 0 := congrArg (fun u : Coord => u.im) h
      exact neg_eq_zero.mp he
  have prod : embed f * embed f' = 0 := by
    have he := congrArg (aeval x) e
    change aeval x (f.re^2 - f.im^2*(X^3-2*X))=aeval x 0 at he
    simp only [map_sub,map_mul,map_pow,map_ofNat,aeval_X,map_zero,←curve_equation] at he
    change (aeval x f.re+aeval x f.im*y)*(aeval x f.re+aeval x (-f.im)*y)=0
    rw [map_neg]; linear_combination he
  exact (mul_ne_zero ((map_ne_zero_iff _ embed_injective).mpr hf)
    ((map_ne_zero_iff _ embed_injective).mpr hf')) prod
end Wave10Certification.E0
namespace Wave10Certification.E0
open scoped ENNReal
local instance : CharZero ℚ⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=ℚ)).injective
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ
private theorem fiber_curve {T : ℂ} (χ : A →+* ℂ) (hT : χ xA = T) :
    χ yA ^ 2 = T^3 - 2*T := by
  have h : yA^2 = xA^3-2*xA := Subtype.ext (by
    change yA.val^2 = xA.val^3-2*xA.val
    rw [wx0,wy0,curve_equation])
  simpa only [map_sub,map_mul,map_pow,map_ofNat,hT] using congrArg χ h

private def fiberEquiv (σ : ℚ →+* ℂ) (T : ℂ) :
    {χ : A →+* ℂ // χ.comp (algebraMap ℚ A) = σ ∧ χ xA = T} ≃
    {Y : ℂ // Y^2 = T^3-2*T} where
  toFun χ := ⟨χ.val yA, fiber_curve χ.val χ.property.2⟩
  invFun Y := ⟨((pointMap T Y.val Y.property).comp coordEquiv.symm.toAlgHom).toRingHom,
    Subsingleton.elim _ _, by simp [xA,pointMap_X]⟩
  left_inv χ := by
    apply Subtype.ext
    have hY := fiber_curve χ.val χ.property.2
    have H : (χ.val.toRatAlgHom.comp coordEquiv.toAlgHom) = pointMap T (χ.val yA) hY :=
      coord_hom_ext _ _ ((χ.property.2).trans (pointMap_X T (χ.val yA) hY).symm)
        (pointMap_Y T (χ.val yA) hY).symm
    ext a
    obtain ⟨z,rfl⟩ := coordEquiv.surjective a
    exact (by simpa using (AlgHom.congr_fun H z).symm)
  right_inv Y := Subtype.ext (by simp [yA,pointMap_Y])

open MeasureTheory in
/-- A fixed mass presentation with the archive's entire fiber replaced by the two-sheet equation. -/
theorem unitMass_of_x_integral (m : ℕ) (c : ℚ) (σ : ℚ →+* ℂ)
    (h : ∫⁻ T : ℂ, ∑' Y : {Y : ℂ // Y^2 = T^3-2*T},
      ‖σ c/(2*Y.val)^m‖ₑ ^ (2/m:ℝ) ≤ 1) :
    HasUnitMass m A (algebraMap ℚ ℚ⸨X⸩ c*w^m) σ := by
  let a := algebraMap ℚ A c
  let b := (2*yA)^m
  have hb : b.val = (2*y)^m := by
    change (2*yA.val)^m = _; rw [wy0]
  have hn : b ≠ 0 := by
    intro h'
    have hh : b.val = 0 := congrArg Subtype.val h'
    rw [hb] at hh
    exact pow_ne_zero _ (mul_ne_zero (by norm_num) y_nonzero) hh
  refine ⟨xA,a,b,hn,?_,?_⟩
  · change b.val*(algebraMap ℚ ℚ⸨X⸩ c*w^m) = (algebraMap ℚ ℚ⸨X⸩ c)*(formalD xA.val)^m
    rw [hb,wx0,wx,mul_pow]; ring
  · apply le_trans (le_of_eq (MeasureTheory.lintegral_congr (fun T => ?_))) h
    let e := fiberEquiv σ T
    rw [← e.tsum_eq (fun Y => ‖σ c/(2*Y.val)^m‖ₑ ^ (2/m:ℝ))]
    apply tsum_congr
    intro χ
    have hc : χ.val a = σ c := RingHom.congr_fun χ.property.1 c
    change ‖χ.val a/χ.val ((2*yA)^m)‖ₑ ^ (2/m:ℝ) = ‖σ c/(2*χ.val yA)^m‖ₑ ^ (2/m:ℝ)
    rw [hc,map_pow,map_mul,map_ofNat]
theorem fiber_tsum_le (a : ℂ) (c : ℝ≥0∞) :
    (∑' _Y : {Y : ℂ // Y^2=a}, c) ≤ 2*c := by
  classical
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0<2)
  let f := fun Y : {Y : ℂ // Y^2=a} => decide (Y.val=r)
  have inj : Function.Injective f := by
    intro Y Z he
    have cases' (S : {Y : ℂ // Y^2=a}) := sq_eq_sq_iff_eq_or_eq_neg.mp (S.property.trans hr.symm)
    rcases cases' Y with h|h <;> rcases cases' Z with g|g
    · exact Subtype.ext (h.trans g.symm)
    · exact Subtype.ext (h.trans (by simpa [f,h] using he.symm : Z.val=r).symm)
    · exact Subtype.ext ((by simpa [f,g] using he : Y.val=r).trans g.symm)
    · exact Subtype.ext (h.trans g.symm)
  calc
    _ ≤ ∑' _ : Bool, c := ENNReal.summable.tsum_le_tsum_of_inj f inj (fun _ _ => zero_le)
      (fun _ => le_rfl) ENNReal.summable
    _ = _ := by simp [tsum_fintype,two_mul]
end Wave10Certification.E0

section
open scoped LaurentSeries ENNReal BigOperators
open NumberField SharpMordellConjecture.Arithmetic.MilnorWood MeasureTheory Set
namespace Wave10Certification.E0
open Filter in
private theorem zeroDegreeMass (q : ℚ) (σ : ℚ →+* ℂ) :
    HasUnitMass 0 A (algebraMap ℚ ℚ⸨X⸩ q * w^0) σ := by
  refine ⟨0,algebraMap ℚ A q,1,one_ne_zero,by simp,?_⟩
  have ae : ∀ᵐ T : ℂ, T ≠ 0 := Measure.ae_ne _ _
  apply le_trans (le_of_eq (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_))
  · simp
  filter_upwards [ae] with T ht
  have : IsEmpty {χ : A →+* ℂ // χ.comp (algebraMap ℚ A) = σ ∧ χ 0 = T} :=
    ⟨fun χ => ht (χ.property.2.symm.trans (map_zero _))⟩
  exact tsum_empty

/-- With degree zero the constant chart is allowed, so no finite forms bound exists. -/
theorem no_degree_zero_forms (h : ℝ) : ¬ FormsLe 0 A h := by
  intro H
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp h)
  have hn' : (0:ℝ)<n := (Real.exp_pos h).trans hn
  have hnq : (n:ℚ)≠0 := by exact_mod_cast (show n≠0 by exact_mod_cast hn'.ne')
  have hh := (formsLe_iff_scalars 0 h).mp H (fun _ => (n:ℚ)) (fun _ => (1:ℚ))
    (fun _ => ⟨hnq,fun σ _ => zeroDegreeMass n σ⟩)
    (fun v => ⟨one_ne_zero,by simpa only [map_one,pow_zero,one_mul] using integral_at_ceiling v.1 0 0 (by decide)⟩)
    (by simp)
  simp only [map_one,Real.log_one,finsum_zero,add_zero,InfinitePlace.map_natCast,
    ← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq,Module.finrank_self,Nat.cast_one,one_mul] at hh
  exact (Real.lt_log_iff_exp_lt hn').mpr hn |>.not_ge hh
end Wave10Certification.E0
end

section
open scoped ENNReal BigOperators
open MeasureTheory Set Filter
namespace Wave10Certification.E0
theorem beta_lintegral {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    ∫⁻ t : ℝ in Ioo 0 1, ENNReal.ofReal (t^(p-1)*(1-t)^(q-1)) =
      ENNReal.ofReal (Real.Gamma p*Real.Gamma q/Real.Gamma (p+q)) := by
  let G := fun t : ℝ => (t:ℂ)^((p:ℂ)-1)*(1-(t:ℂ))^((q:ℂ)-1)
  let g := fun t : ℝ => t^(p-1)*(1-t)^(q-1)
  have cast (t : ℝ) (ht : t ∈ Ioo 0 1) : (g t:ℂ) = G t := by
    dsimp [G,g]
    rw [Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast; rfl
  have hp' : 0 < (p:ℂ).re := hp
  have hq' : 0 < (q:ℂ).re := hq
  have I : IntegrableOn G (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp (Complex.betaIntegral_convergent hp' hq')
  have ae := ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))
  have i : IntegrableOn g (Ioo 0 1) := I.re.congr (ae.mono fun t ht => by
    change (G t).re = g t; rw [← cast t ht]; rfl)
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] g :=
    ae.mono fun t ht => mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  rw [show (fun t : ℝ => ENNReal.ofReal (t^(p-1)*(1-t)^(q-1))) = (fun t => ENNReal.ofReal (g t)) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal i nonneg]
  congr 1
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,show (∫ t in Ioo 0 1, (g t:ℂ)) = (∫ t in Ioo 0 1, G t) from
    integral_congr_ae (ae.mono cast)]
  have b := Complex.betaIntegral_eq_Gamma_mul_div (p:ℂ) (q:ℂ) hp' hq'
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo] at b
  convert b using 1
  simp only [Complex.ofReal_div,Complex.ofReal_mul,← Complex.ofReal_add,Complex.Gamma_ofReal]

end Wave10Certification.E0
end

section
open scoped ENNReal BigOperators
open MeasureTheory Set
namespace Wave10Certification.E0
theorem mixture_substitution (A B p q : ℝ) (hA : 0<A) (hB : 0<B) (hp : 0<p) (hq : 0<q) :
    ∫⁻ t : ℝ in Ioo 0 1, ENNReal.ofReal (t^(p-1)*(1-t)^(q-1)/(t*A+(1-t)*B)^(p+q)) =
    ENNReal.ofReal (Real.Gamma p*Real.Gamma q/Real.Gamma (p+q)/(A^p*B^q)) := by
  let M := fun (a b t : ℝ) => t*a+(1-t)*b
  let f := fun (a b t : ℝ) => t*a/M a b t
  have mpos {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : t ∈ Ioo 0 1) : 0<M a b t :=
    add_pos (mul_pos ht.1 ha) (mul_pos (sub_pos.mpr ht.2) hb)
  have fm {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : t ∈ Ioo 0 1) : f a b t ∈ Ioo 0 1 :=
    ⟨div_pos (mul_pos ht.1 ha) (mpos ha hb ht),(div_lt_one (mpos ha hb ht)).mpr
      (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ht.2) hb))⟩
  have inv {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : t ∈ Ioo 0 1) : f b a (f a b t)=t := by
    have u := (mpos hb ha (fm ha hb ht)).ne'
    apply (div_eq_iff u).mpr
    change (t*a/M a b t)*b = t*((t*a/M a b t)*b+(1-(t*a/M a b t))*a)
    field_simp [(mpos ha hb ht).ne']; dsimp [M]; ring
  have image : f A B '' Ioo 0 1 = Ioo 0 1 :=
    Subset.antisymm (image_subset_iff.mpr fun _ h => fm hA hB h)
      (fun t ht => ⟨_,fm hB hA ht,inv hB hA ht⟩)
  have inj : InjOn (f A B) (Ioo 0 1) :=
    fun t ht s hs e => (inv hA hB ht).symm.trans ((congrArg (f B A) e).trans (inv hA hB hs))
  have deriv (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivWithinAt (f A B) (A*B/(M A B t)^2) (Ioo 0 1) t := by
    have d := ((hasDerivAt_id t).mul_const A).div
      (((hasDerivAt_id t).mul_const A).add (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const B))
      (mpos hA hB ht).ne'
    apply d.hasDerivWithinAt.congr_deriv
    dsimp [M]; ring
  let g := fun t : ℝ => t^(p-1)*(1-t)^(q-1)/(A^p*B^q)
  have change := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo deriv inj (fun t => ENNReal.ofReal (g t))
  have pos : 0<A^p*B^q := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  rw [image] at change
  calc
    _ = ∫⁻ t in Ioo 0 1, ENNReal.ofReal |A*B/(M A B t)^2| * ENNReal.ofReal (g (f A B t)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hm := mpos hA hB ht
      have hc : 1-f A B t = (1-t)*B/M A B t := by dsimp [f]; field_simp [hm.ne']; dsimp [M]; ring
      dsimp only
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hA.le hB.le) (sq_nonneg _)),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change _ = A*B/(M A B t)^2*((f A B t)^(p-1)*(1-f A B t)^(q-1)/(A^p*B^q))
      rw [hc,show f A B t=t*A/M A B t from rfl,
        Real.div_rpow (mul_nonneg ht.1.le hA.le) hm.le,Real.div_rpow (mul_nonneg (sub_nonneg.mpr ht.2.le) hB.le) hm.le,
        Real.mul_rpow ht.1.le hA.le,Real.mul_rpow (sub_nonneg.mpr ht.2.le) hB.le,
        Real.rpow_sub hm,Real.rpow_sub hm,Real.rpow_sub hA,Real.rpow_sub hB,Real.rpow_one,Real.rpow_one,Real.rpow_one,
        show t*A+(1-t)*B=M A B t from rfl,Real.rpow_add hm]
      field_simp [hm.ne',hA.ne',hB.ne',(Real.rpow_pos_of_pos hm p).ne',(Real.rpow_pos_of_pos hm q).ne',
        (Real.rpow_pos_of_pos hA p).ne',(Real.rpow_pos_of_pos hB q).ne']
    _ = _ := by
      rw [← change]
      simp only [g,div_eq_mul_inv,ENNReal.ofReal_mul' (inv_nonneg.mpr pos.le)]
      rw [lintegral_mul_const'' _ (by fun_prop),beta_lintegral hp hq,div_eq_mul_inv]
end Wave10Certification.E0
end

section
open scoped ENNReal BigOperators
open MeasureTheory Set
namespace Wave10Certification.E0
theorem plane_radial (a : ℝ) (ha : 0<a) (c : ℂ) :
    ∫⁻ z : ℂ, ENNReal.ofReal ((‖z-c‖^2+a)^(-(5/4):ℝ)) = ENNReal.ofReal (4*Real.pi*a^(-(1/4):ℝ)) := by
  let r := fun t : ℝ => (t^2+a)^(-(5/4):ℝ)
  let f := fun t : ℝ => t*r t
  let u := fun t : ℝ => t^2+a
  have U : u '' Ioi 0 = Ioi a := by
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩; change a < s^2+a; nlinarith [sq_pos_of_pos (mem_Ioi.mp hs)]
    · intro ht; have d := sub_pos.mpr (mem_Ioi.mp ht)
      exact ⟨Real.sqrt (t-a),Real.sqrt_pos.mpr d,by dsimp [u]; rw [Real.sq_sqrt d.le]; ring⟩
  have I : InjOn u (Ioi 0) := by
    intro t ht s hs eq; dsimp [u] at eq; exact (sq_eq_sq₀ (mem_Ioi.mp ht).le (mem_Ioi.mp hs).le).mp (by linarith)
  have D (t : ℝ) (_ : t ∈ Ioi 0) : HasDerivWithinAt u (2*t) (Ioi 0) t := by
    convert (((hasDerivAt_id t).pow 2).add_const a).hasDerivWithinAt using 1 <;> simp [u]
  have i := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi D I (fun t : ℝ => t^(-(5/4):ℝ)/2)
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi D I (fun t : ℝ => t^(-(5/4):ℝ)/2)
  rw [U] at i e
  have eq : EqOn (fun t : ℝ => |2*t| • (u t^(-(5/4):ℝ)/2)) f (Ioi 0) := by
    intro t ht; dsimp [f,r,u]; rw [abs_of_pos (mul_pos (by norm_num) (mem_Ioi.mp ht))]; ring
  have ip : IntegrableOn f (Ioi 0) := (integrableOn_congr_fun eq measurableSet_Ioi).mp
    (i.mp ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5/4):ℝ)< -1) ha).div_const 2))
  rw [setIntegral_congr_fun measurableSet_Ioi eq,integral_div,integral_Ioi_rpow_of_lt (by norm_num) ha] at e
  have ir : Integrable (fun z : ℂ => r ‖z‖) := by
    rw [integrable_fun_norm_addHaar]
    simpa only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul] using ip
  have hnn : 0 ≤ᵐ[volume] (fun z : ℂ => r ‖z-c‖) :=
    .of_forall fun z => Real.rpow_nonneg (by positivity) _
  change (∫⁻ z : ℂ, ENNReal.ofReal (r ‖z-c‖)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (ir.comp_sub_right c) hnn,
    show (∫ z : ℂ, r ‖z-c‖)=(∫ z : ℂ, r ‖z‖) from integral_sub_right_eq_self (fun z : ℂ => r ‖z‖) c,
    integral_fun_norm_addHaar]
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul]
  change ENNReal.ofReal ((2:ℕ) • (volume.real (Metric.ball (0:ℂ) 1)*(∫ t in Ioi 0, f t)))=_
  rw [← e,Measure.real,Complex.volume_ball]
  norm_num [NNReal.coe_real_pi]
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  congr 1; ring
end Wave10Certification.E0
end

section
open scoped ENNReal BigOperators
open MeasureTheory Set Filter
namespace Wave10Certification.E0
def betaWeight (z : ℂ) : ℝ := 1/((‖z‖^2)^(3/4:ℝ)*(‖z-1‖^2)^(1/2:ℝ))
theorem beta_plane :
    ∫⁻ z : ℂ, ENNReal.ofReal (betaWeight z) = ENNReal.ofReal (Real.Gamma (1/4)^4/(2*Real.pi)) := by
  let C := Real.Gamma (3/4)*Real.Gamma (1/2)/Real.Gamma (5/4)
  let D := Real.Gamma (1/2)*Real.Gamma (1/4)/Real.Gamma (3/4)
  have cp : 0<C := by dsimp [C]; positivity
  let w := fun t : ℝ => t^(-(1/4):ℝ)*(1-t)^(-(1/2):ℝ)
  let F := fun (z : ℂ) (t : ℝ) => ENNReal.ofReal (w t / (t*‖z‖^2+(1-t)*‖z-1‖^2)^(5/4:ℝ))
  have inner (z : ℂ) (hz : z ≠ 0) (hz' : z ≠ 1) :
      ∫⁻ t in Ioo 0 1, F z t = ENNReal.ofReal C * ENNReal.ofReal (betaWeight z) := by
    have h := mixture_substitution (‖z‖^2) (‖z-1‖^2) (3/4) (1/2)
      (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz'))) (by norm_num) (by norm_num)
    norm_num only [show (3/4:ℝ)-1 = -(1/4) by norm_num,show (1/2:ℝ)-1 = -(1/2) by norm_num,
      show (3/4:ℝ)+1/2 = 5/4 by norm_num] at h
    rw [← ENNReal.ofReal_mul cp.le]
    convert h using 1
    dsimp [C,betaWeight]; ring
  have outer (t : ℝ) (ht : t ∈ Ioo 0 1) : (∫⁻ z : ℂ, F z t) =
      ENNReal.ofReal (4*Real.pi) * ENNReal.ofReal (t^(-(1/2):ℝ)*(1-t)^(-(3/4):ℝ)) := by
    have hu := sub_pos.mpr ht.2
    have hv := mul_pos ht.1 hu
    have wn : 0 ≤ w t := mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg hu.le _)
    have eq (z : ℂ) : t*‖z‖^2+(1-t)*‖z-1‖^2 = ‖z-((1-t:ℝ):ℂ)‖^2 + t*(1-t) := by
      simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.one_im,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im]; ring
    have same (z : ℂ) : F z t = ENNReal.ofReal (w t) *
        ENNReal.ofReal ((‖z-((1-t:ℝ):ℂ)‖^2+t*(1-t))^(-(5/4):ℝ)) := by
      dsimp only [F]; rw [eq,Real.rpow_neg (by positivity),← ENNReal.ofReal_mul wn,div_eq_mul_inv]
    simp_rw [same]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,plane_radial _ hv,
      ← ENNReal.ofReal_mul wn,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [w]
    rw [Real.mul_rpow ht.1.le hu.le]
    rw [show (-(1/2):ℝ)= -(1/4) + -(1/4) by norm_num,
      show (-(3/4):ℝ)= (-(1/4)+ -(1/4)) + -(1/4) by norm_num,
      Real.rpow_add ht.1]
    simp only [Real.rpow_add hu]
    ring
  have int : ENNReal.ofReal C * (∫⁻ z : ℂ, ENNReal.ofReal (betaWeight z)) =
      ENNReal.ofReal (4*Real.pi)*ENNReal.ofReal D := by
    calc
      _ = ∫⁻ z : ℂ, ENNReal.ofReal C * ENNReal.ofReal (betaWeight z) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ z : ℂ, ∫⁻ t in Ioo 0 1, F z t := lintegral_congr_ae (by
        filter_upwards [Measure.ae_ne volume (0:ℂ),Measure.ae_ne volume (1:ℂ)] with z hz hz'
        exact (inner z hz hz').symm)
      _ = ∫⁻ t in Ioo 0 1, ∫⁻ z : ℂ, F z t := lintegral_lintegral_swap (by dsimp [F,w,Function.uncurry]; fun_prop)
      _ = _ := by
        rw [setLIntegral_congr_fun measurableSet_Ioo outer,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        convert beta_lintegral (p:=1/2) (q:=1/4) (by norm_num) (by norm_num) using 1 <;> norm_num [D]
  have q := Real.Gamma_mul_Gamma_one_sub (1/4)
  norm_num only [show (1:ℝ)-1/4=3/4 by norm_num,show Real.pi*(1/4)=Real.pi/4 by ring,
    Real.sin_pi_div_four] at q
  have q' := (eq_div_iff (by positivity)).mp q
  have step := Real.Gamma_add_one (by norm_num : (1/4:ℝ)≠0)
  norm_num only [show (1/4:ℝ)+1=5/4 by norm_num] at step
  have Γ₁ := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/4)
  have Γ₂ := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/2)
  have Γ₃ := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/4)
  have sn := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have val : 4*Real.pi*D=C*(Real.Gamma (1/4)^4/(2*Real.pi)) := by
    dsimp [C,D]
    rw [step,←q']
    field_simp [Γ₁.ne',Γ₂.ne',Γ₃.ne',(Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']
    linear_combination sn
  rw [← ENNReal.ofReal_mul (by positivity),val,ENNReal.ofReal_mul cp.le] at int
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr cp) ENNReal.ofReal_ne_top).mp int
end Wave10Certification.E0
end

section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace Wave10Certification.E0
theorem complex_chart_jacobian {f d : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivAt f (d x) x) (hi : InjOn f s) (g : ℂ → ℝ≥0∞) :
    ∫⁻ t in f '' s, g t = ∫⁻ x in s, ENNReal.ofReal (‖d x‖^2)*g (f x) := by
  let L := fun x => (ContinuousLinearMap.toSpanSingleton ℂ (d x)).restrictScalars ℝ
  have D (x : ℂ) (hx : x ∈ s) : HasFDerivWithinAt f (L x) s x :=
    ((hd x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs D hi]
  apply setLIntegral_congr_fun hs
  intro x _
  have he : (L x).det=‖d x‖^2 := by
    change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ (d x)).toLinearMap.restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
    change Complex.normSq ((ContinuousLinearMap.toSpanSingleton ℂ (d x)).det)=_
    rw [ContinuousLinearMap.det_toSpanSingleton,Complex.normSq_eq_norm_sq]
  dsimp only
  rw [he,abs_of_nonneg (sq_nonneg _)]

private theorem tsum_lintegral_lower (G : ℕ → ℂ → ℝ≥0∞) :
    ∑' n, ∫⁻ t, G n t ≤ ∫⁻ t, ∑' n, G n t := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have b : ∑ i ∈ Finset.range n, ∫⁻ t, G i t ≤ ∫⁻ t, ∑ i ∈ Finset.range n, G i t := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (add_le_add ih (le_refl _)).trans (le_lintegral_add _ _)
  exact b.trans (lintegral_mono fun _ => ENNReal.sum_le_tsum _)

/-- Counting all branches gives at least the integral in each source chart.
The weights in the fibres may be arbitrary nonnegative functions. -/
theorem sheet_area {f d : ℂ → ℂ} (s : Set ℂ) (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasStrictDerivAt f (d x) x ∧ d x ≠ 0) (w : ℂ → ℝ≥0∞) :
    (∫⁻ x in s, ENNReal.ofReal (‖d x‖^2)*w x) ≤
      ∫⁻ t : ℂ, ∑' x : {x : ℂ // x∈s ∧ f x=t}, w x := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|hse
  · simp
  let : Nonempty s := hse.to_subtype
  have localInj (x : s) : ∃ U : Set ℂ, IsOpen U ∧ x.val ∈ U ∧ InjOn f U := by
    let D := hd x x.property
    have loc := D.1.eventually_left_inverse D.2
    obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp loc
    exact ⟨U,ho,hx,fun a ha b hb e => (hu ha).symm.trans ((congrArg _ e).trans (hu hb))⟩
  choose U openU hU injU using localInj
  obtain ⟨seq,cover⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover U openU
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hU _⟩)
  let V := fun n => U (seq n) ∩ s
  let P := disjointed V
  have mP (n : ℕ) : MeasurableSet (P n) := MeasurableSet.disjointed (fun i => (openU _).measurableSet.inter hs) n
  have sub (n : ℕ) : P n ⊆ V n := disjointed_subset _ _
  have inc (n : ℕ) : P n ⊆ s := (sub n).trans inter_subset_right
  have inj (n : ℕ) : InjOn f (P n) := (injU _).mono ((sub n).trans inter_subset_left)
  have cov : (⋃ n, P n) = s := by
    rw [show P=disjointed V from rfl,iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cover hx)
    exact mem_iUnion.mpr ⟨n,hn,hx⟩
  let G := fun (n : ℕ) (t : ℂ) => ∑' x : {x : ℂ // x∈P n ∧ f x=t}, w x
  have row (n : ℕ) : (∫⁻ x in P n, ENNReal.ofReal (‖d x‖^2)*w x) ≤ ∫⁻ t, G n t := by
    apply le_trans _ (setLIntegral_le_lintegral (f '' P n) (G n))
    rw [complex_chart_jacobian (mP n) (fun x hx => (hd x (inc n hx)).1.hasDerivAt) (inj n)]
    apply le_of_eq
    apply setLIntegral_congr_fun (mP n)
    intro x hx
    dsimp only
    congr 1
    let q : {z : ℂ // z∈P n ∧ f z=f x} := ⟨x,hx,rfl⟩
    have all (z : {z : ℂ // z∈P n ∧ f z=f x}) : z=q := Subtype.ext (inj n z.property.1 hx z.property.2)
    change w x = ∑' z : {z : ℂ // z∈P n ∧ f z=f x}, w z
    symm
    exact tsum_eq_single q fun z h => (h (all z)).elim
  calc
    _ = ∑' n, ∫⁻ x in P n, ENNReal.ofReal (‖d x‖^2)*w x := by
      conv_lhs => rw [← cov]
      exact lintegral_iUnion mP (disjoint_disjointed V) _
    _ ≤ ∑' n, ∫⁻ t, G n t := ENNReal.tsum_le_tsum row
    _ ≤ ∫⁻ t, ∑' n, G n t := tsum_lintegral_lower G
    _ ≤ _ := by
      apply lintegral_mono
      intro t
      let lift : (Σ n, {x : ℂ // x∈P n ∧ f x=t}) → {x : ℂ // x∈s ∧ f x=t} :=
        fun ⟨n,x⟩ => ⟨x.val,inc n x.property.1,x.property.2⟩
      have injLift : Function.Injective lift := by
        rintro ⟨n,x⟩ ⟨k,y⟩ eq
        have ex : x.val=y.val := congrArg Subtype.val eq
        have nk : n=k := by
          by_contra h
          exact disjoint_left.mp (disjoint_disjointed V h) x.property.1 (ex ▸ y.property.1)
        subst k
        congr 1
        exact Subtype.ext ex
      dsimp only [G]
      rw [← ENNReal.tsum_sigma]
      exact ENNReal.tsum_comp_le_tsum_of_injective injLift (fun x => w x)
end Wave10Certification.E0
end

section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace Wave10Certification.E0
theorem sheet_family {I P : Type} [Fintype I] (s : I → Set ℂ) (χ : I → ℂ → P)
    (φ : P → ℂ) (w : P → ℝ≥0∞) (admissible : P → Prop) (d : I → ℂ → ℂ)
    (hs : ∀ i, MeasurableSet (s i))
    (hd : ∀ i z, z ∈ s i → HasStrictDerivAt (fun u => φ (χ i u)) (d i z) z ∧ d i z ≠ 0)
    (ha : ∀ i z, admissible (χ i z))
    (hi : ∀ i j z t, z∈s i → t∈s j → χ i z=χ j t → i=j ∧ z=t) :
    (∑ i, ∫⁻ z in s i, ENNReal.ofReal (‖d i z‖^2)*w (χ i z)) ≤
      ∫⁻ t, ∑' h : {h : P // admissible h ∧ φ h=t}, w h := by
  classical
  let G := fun (i : I) (t : ℂ) =>
    ∑' z : {z : ℂ // z∈s i ∧ φ (χ i z)=t}, w (χ i z)
  have addInt (S : Finset I) : (∑ i ∈ S, ∫⁻ t, G i t) ≤ ∫⁻ t, ∑ i ∈ S, G i t := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S h ih =>
      simp only [Finset.sum_insert h]
      exact (add_le_add (le_refl _) ih).trans (le_lintegral_add _ _)
  refine (Finset.sum_le_sum (fun i _ => sheet_area (s i) (hs i) (hd i) (fun z => w (χ i z)))).trans
    ((addInt Finset.univ).trans (lintegral_mono ?_))
  intro t
  let lift : (Σ i, {z : ℂ // z∈s i ∧ φ (χ i z)=t}) → {h : P // admissible h ∧ φ h=t} :=
    fun ⟨i,z⟩ => ⟨χ i z,ha i z,z.property.2⟩
  have inj : Function.Injective lift := by
    rintro ⟨i,z⟩ ⟨j,u⟩ e
    obtain ⟨rfl,he⟩ := hi i j z u z.property.1 u.property.1 (congrArg Subtype.val e)
    congr 1; exact Subtype.ext he
  change ∑ i, G i t ≤ _
  rw [show (∑ i, G i t) = ∑' i, G i t from (tsum_fintype _).symm]
  dsimp only [G]; rw [← ENNReal.tsum_sigma]
  exact ENNReal.tsum_comp_le_tsum_of_injective inj (fun x => w x)
end Wave10Certification.E0
end

section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
namespace Wave10Certification.E0
/-- The area of dx/(2y) in the two-sheet x-coordinate presentation. -/
theorem cubic_area :
    (∫⁻ z : ℂ, ENNReal.ofReal (‖z^3-2*z‖⁻¹)) =
      ENNReal.ofReal (Real.Gamma (1/4)^4/(4*Real.sqrt 2*Real.pi)) := by
  classical
  let S := {z : ℂ | 0<z.re ∨ (z.re=0 ∧ 0<z.im)}
  let T := {z : ℂ | -z∈S}
  have mS : MeasurableSet S := by dsimp [S]; measurability
  have mT : MeasurableSet T := mS.preimage measurable_neg
  have sep (z : ℂ) (p : z∈S) (q : -z∈S) : False := by
    change 0<z.re ∨ z.re=0 ∧ 0<z.im at p
    change 0< -z.re ∨ -z.re=0 ∧ 0< -z.im at q
    rcases p with p|⟨p,h⟩ <;> rcases q with q|⟨q,h'⟩ <;> linarith
  have union : S∪T=({0}:Set ℂ)ᶜ := by
    ext z
    change (0<z.re ∨ z.re=0 ∧ 0<z.im) ∨ (0<(-z).re ∨ (-z).re=0 ∧ 0<(-z).im) ↔ z≠0
    simp only [Complex.neg_re,Complex.neg_im]
    constructor
    · intro h eq; subst z; norm_num at h
    · intro hn
      by_cases hr : z.re=0
      · have hi : z.im≠0 := fun h => hn (Complex.ext (by simpa using hr) (by simpa using h))
        rcases lt_or_gt_of_ne hi with h|h
        · exact Or.inr (Or.inr ⟨by simp [hr],by linarith⟩)
        · exact Or.inl (Or.inr ⟨hr,h⟩)
      · rcases lt_or_gt_of_ne hr with h|h
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (Or.inl h)
  let f := fun z : ℂ => z^2/2
  have fd (z : ℂ) : HasDerivAt f z z := by
    apply ((hasDerivAt_pow 2 z).div_const 2).congr_deriv
    norm_num
  have domain (U : Set ℂ) (same : U=S ∨ U=T) :
      InjOn f U ∧ f '' U = ({0}:Set ℂ)ᶜ := by
    have chooseSign (z : ℂ) (nz : z≠0) : z∈U ∨ -z∈U := by
      have h : z∈S∪T := union ▸ nz
      rcases same with rfl|rfl
      · exact h
      · exact h.elim (fun h => Or.inr (by simpa [T] using h)) Or.inl
    have dis (z : ℂ) (h₁ : z∈U) (h₂ : -z∈U) : False := by
      rcases same with rfl|rfl
      · exact sep z h₁ h₂
      · apply sep (-z) h₁
        exact h₂
    refine ⟨?_,?_⟩
    · intro a ha b hb e
      have he : a^2=b^2 := by dsimp [f] at e; linear_combination 2*e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with eq|eq
      · exact eq
      · exact False.elim (dis b hb (eq ▸ ha))
    · ext u
      constructor
      · rintro ⟨z,hz,rfl⟩
        change z^2/2≠0
        apply div_ne_zero (pow_ne_zero _ _) (by norm_num)
        rintro rfl
        exact dis 0 hz (by simpa using hz)
      · intro hu
        let z := Complex.sqrt (2*u)
        have sq : z^2=2*u := by dsimp [z,Complex.sqrt]; rw [←Complex.cpow_nat_mul]; norm_num
        have nz : z≠0 := fun e => (show u≠0 from hu) (by simpa [e] using sq.symm)
        rcases chooseSign z nz with h|h
        · exact ⟨z,h,by dsimp [f]; rw [sq]; ring⟩
        · exact ⟨-z,h,by dsimp [f]; rw [neg_sq,sq]; ring⟩
  let B := fun z : ℂ => ENNReal.ofReal (betaWeight z)
  let H := fun z : ℂ => ENNReal.ofReal (‖z‖^2)*B (f z)
  have integral (U : Set ℂ) (same : U=S ∨ U=T) (meas : MeasurableSet U) :
      ∫⁻ z in U, H z = ∫⁻ u, B u := by
    obtain ⟨inj,img⟩ := domain U same
    have jac := complex_chart_jacobian meas (fun z _ => fd z) inj B
    rw [img,restrict_compl_singleton] at jac
    exact jac.symm
  have e : (∫⁻ z, H z) = (∫⁻ u, B u)+(∫⁻ u, B u) := by
    have both := lintegral_union (μ:=volume) (f:=H) mT (disjoint_left.mpr (fun z => sep z) : Disjoint S T)
    rw [union,restrict_compl_singleton,integral S (Or.inl rfl) mS,integral T (Or.inr rfl) mT] at both
    exact both
  have k (z : ℂ) : H z = ENNReal.ofReal (4*Real.sqrt 2)*ENNReal.ofReal (‖z^3-2*z‖⁻¹) := by
    dsimp only [H,B,f,betaWeight]
    rw [←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    have u : z^2/2-1=(z^2-2)/2 := by ring
    have hi : z^3-2*z=z*(z^2-2) := by ring
    rw [u,hi,norm_mul,norm_div,norm_div,Complex.norm_ofNat,norm_pow]
    have p (v : ℝ) (hv : 0≤v) : ((v^2/2)^2)^(3/4:ℝ)=v^3/(2*Real.sqrt 2) := by
      rw [←Real.rpow_natCast_mul (div_nonneg (sq_nonneg _) (by norm_num)),Real.div_rpow (sq_nonneg _) (by norm_num),
        ←Real.rpow_natCast_mul hv]
      norm_num only [show ((2:ℕ):ℝ)*(2*(3/4))=3 by norm_num]
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one,←Real.sqrt_eq_rpow]
      norm_num
    rw [p _ (norm_nonneg _),←Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity)]
    by_cases hz : ‖z‖=0
    · simp [hz]
    by_cases hr : ‖z^2-2‖=0
    · simp [hr]
    field_simp [hz,hr,(Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'] ; norm_num
  simp_rw [k] at e
  change _=(∫⁻ u : ℂ, ENNReal.ofReal (betaWeight u)) + _ at e
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,beta_plane] at e
  have cpos : 0<(4*Real.sqrt 2:ℝ) := by positivity
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr cpos) ENNReal.ofReal_ne_top).mp
  rw [e,← ENNReal.ofReal_mul cpos.le,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; field_simp; norm_num
end Wave10Certification.E0
end

section
open MeasureTheory Set
open scoped ENNReal
namespace Wave10Certification.E0
def cubic (z : ℂ) : ℂ := z^3-2*z
def signedRoot (part sign : Bool) (z : ℂ) : ℂ :=
  let y := if part then Complex.sqrt (cubic z) else Complex.I*Complex.sqrt (-(cubic z))
  if sign then y else -y
def chartSide (part : Bool) : Set ℂ := if part then {z | 0≤(cubic z).re} else {z | (cubic z).re<0}
theorem root_squared (part sign : Bool) (z : ℂ) : signedRoot part sign z ^ 2 = cubic z := by
  have sq (a : ℂ) : Complex.sqrt a ^2=a := by
    rw [Complex.sqrt,←Complex.cpow_nat_mul]; norm_num
  cases part <;> cases sign <;> simp [signedRoot,sq,mul_pow,Complex.I_sq]
theorem root_derivative (part sign : Bool) (z : ℂ) (hs : z∈chartSide part) (hn : cubic z≠0) :
    HasStrictDerivAt (signedRoot part sign) ((3*z^2-2)/(2*signedRoot part sign z)) z := by
  have dc : HasStrictDerivAt cubic (3*z^2-2) z := by
    convert ((hasStrictDerivAt_pow 3 z).sub ((hasStrictDerivAt_id z).const_mul (2:ℂ))) using 1
    · rfl
    · norm_num
  have nz : signedRoot part sign z≠0 := fun e => hn (by rw [←root_squared part sign,e,zero_pow (by decide)])
  have diff : ∃ d : ℂ, HasStrictDerivAt (signedRoot part sign) d z := by
    cases part with
    | true =>
      have re : 0≤(cubic z).re := hs
      have u : cubic z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        rcases re.lt_or_eq with a|a
        · exact Or.inl a
        refine Or.inr (fun e => hn (Complex.ext (by simpa using a.symm) (by simpa using e)))
      have d := (Complex.hasStrictDerivAt_sqrt u).comp z dc
      cases sign
      · exact ⟨_,d.neg⟩
      · exact ⟨_,d⟩
    | false =>
      have re : (cubic z).re<0 := hs
      have u : -(cubic z) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using neg_pos.mpr re))
      have d := ((Complex.hasStrictDerivAt_sqrt u).comp z dc.neg).const_mul Complex.I
      cases sign
      · exact ⟨_,d.neg⟩
      · exact ⟨_,d⟩
  obtain ⟨d,hd⟩ := diff
  have h := hd.pow 2
  rw [show signedRoot part sign ^ 2=cubic from funext (root_squared part sign)] at h
  have he := h.hasDerivAt.unique dc.hasDerivAt
  apply hd.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) nz)).mpr
  norm_num at he; linear_combination he

theorem chart_side_measurable (part : Bool) : MeasurableSet (chartSide part) := by
  cases part <;> dsimp [chartSide,cubic] <;> measurability

theorem norm_weight (m : ℕ) (hm : 0 < m) (Y D u c : ℂ)
    (he : u*D^m=c) :
    ENNReal.ofReal (‖D/(2*Y)‖^2)*‖u‖ₑ^(2/m:ℝ) =
      ENNReal.ofReal (‖c‖^(2/m:ℝ)/(4*‖Y‖^2)) := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have R : ‖c‖^(2/m:ℝ) = ‖u‖^(2/m:ℝ)*‖D‖^2 := by
    rw [←he,norm_mul,norm_pow,Real.mul_rpow (norm_nonneg _) (pow_nonneg (norm_nonneg _) _),
      ← Real.rpow_natCast_mul (norm_nonneg _),show (m:ℝ)*(2/m)=2 by field_simp]
    norm_num
  rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),←ENNReal.ofReal_mul (sq_nonneg _),R]
  congr 1
  simp only [norm_div,norm_mul,Complex.norm_ofNat]
  ring
end Wave10Certification.E0
end

section
open scoped LaurentSeries ENNReal BigOperators
open NumberField SharpMordellConjecture.Arithmetic.MilnorWood MeasureTheory Set Polynomial Filter
namespace Wave10Certification.E0
def character (i : Bool × Bool) (z : ℂ) : A →+* ℂ :=
  (evalAt z (signedRoot i.1 i.2 z) (root_squared i.1 i.2 z)).toRingHom

theorem nonzero_evaluation (b : A) (z Y : ℂ) (e : Y^2=z^3-2*z)
    (hb : aeval z (normPolynomial (coordEquiv.symm b))≠0) : evalAt z Y e b≠0 := by
  let f := coordEquiv.symm b
  have h : aeval z (normPolynomial f)=(evalAt z Y e b)*(aeval z f.re-aeval z f.im*Y) := by
    change aeval z (f.re^2-f.im^2*(X^3-2*X))=(aeval z f.re+aeval z f.im*Y)*_
    simp only [map_sub,map_mul,map_pow,map_ofNat,aeval_X,←e]; ring
  intro hz
  exact hb (h.trans (by rw [hz,zero_mul]))

def regularX (b : A) : Set ℂ := {z | cubic z≠0 ∧ aeval z (normPolynomial (coordEquiv.symm b))≠0}

theorem regularX_measurable (b : A) : MeasurableSet (regularX b) := by
  apply MeasurableSet.inter
  · change MeasurableSet {z : ℂ | cubic z ≠ 0}
    exact (isClosed_eq (by unfold cubic; fun_prop : Continuous cubic) continuous_const).measurableSet.compl
  · exact (isClosed_eq (normPolynomial (coordEquiv.symm b)).continuous_aeval continuous_const).measurableSet.compl

theorem regularX_full (b : A) (hb : b≠0) : ∀ᵐ z : ℂ, z∈regularX b := by
  have finite (p : ℚ[X]) (hp : p≠0) : ∀ᵐ z : ℂ, aeval z p≠0 := by
    have nz := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hp
    have F := Polynomial.finite_setOfPred_isRoot nz
    have h := compl_mem_ae_iff.mpr (F.measure_zero (volume : Measure ℂ))
    filter_upwards [h] with z hz
    exact (by simpa only [mem_compl_iff,mem_ofPred_eq,IsRoot,eval_map,aeval_def] using hz)
  have hc : (X^3-2*X : ℚ[X])≠0 := by
    intro he
    have := congrArg (aeval (1:ℚ)) he
    norm_num at this
  have nf := normPolynomial_ne (f:=coordEquiv.symm b) (by simpa using hb)
  filter_upwards [finite _ hc,finite _ nf] with z hz hn
  exact ⟨by simpa only [map_sub,map_mul,map_ofNat,map_pow,aeval_X,cubic] using hz,hn⟩

def chartSlope (φ : A) (i : Bool × Bool) (z : ℂ) : ℂ :=
  pointMap z _ (root_squared i.1 i.2 z) (invariantD (coordEquiv.symm φ))/(2*signedRoot i.1 i.2 z)
theorem coordinate_slope (φ : A) (i : Bool × Bool) (z : ℂ) (hs : z∈chartSide i.1) (hn : cubic z≠0) :
    HasStrictDerivAt (fun t => character i t φ) (chartSlope φ i z) z := by
  let f := coordEquiv.symm φ
  let Y := signedRoot i.1 i.2 z
  have y0 : Y≠0 := fun he => hn (by rw [←root_squared i.1 i.2 z,show signedRoot i.1 i.2 z=0 from he,zero_pow (by decide)])
  have dy := root_derivative i.1 i.2 z hs hn
  have d := (f.re.hasStrictDerivAt_aeval z).add ((f.im.hasStrictDerivAt_aeval z).mul dy)
  apply d.congr_deriv
  change aeval z f.re.derivative+(aeval z f.im.derivative*Y+aeval z f.im*((3*z^2-2)/(2*Y)))=
    (aeval z (2*f.im.derivative*(X^3-2*X)+f.im*(3*X^2-2))+aeval z (2*f.re.derivative)*Y)/(2*Y)
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,aeval_X]
  field_simp [y0]
  have eq : Y^2=z^3-2*z := root_squared i.1 i.2 z
  linear_combination (norm:=ring_nf) 2*(aeval z f.im.derivative)*eq

theorem chart_char_injective (b : A) (i j : Bool × Bool) (z t : ℂ)
    (hz : z∈regularX b ∩ chartSide i.1) (ht : t∈regularX b ∩ chartSide j.1)
    (he : character i z=character j t) : i=j ∧ z=t := by
  have ex (n : Bool × Bool) (u : ℂ) : character n u (coordEquiv Xc) = u := by
    simp [character,evalAt,pointMap,Xc]
  have ey (n : Bool × Bool) (u : ℂ) : character n u (coordEquiv Yc) = signedRoot n.1 n.2 u := by
    simp [character,evalAt,pointMap,Yc]
  have zt := RingHom.congr_fun he (coordEquiv Xc)
  rw [ex,ex] at zt
  subst t
  have y := RingHom.congr_fun he (coordEquiv Yc)
  rw [ey,ey] at y
  have side (p q : Bool) (hp : z∈chartSide p) (hq : z∈chartSide q) : p=q := by
    cases p <;> cases q <;> first | rfl | exact ((not_lt_of_ge (show 0≤(cubic z).re from hp)) hq).elim |
      exact ((not_lt_of_ge (show 0≤(cubic z).re from hq)) hp).elim
  have si := side _ _ hz.2 ht.2
  rw [←si] at y
  refine ⟨Prod.ext si ?_,rfl⟩
  have ny : signedRoot i.1 i.2 z≠0 := fun eq => hz.1.1 (by rw [←root_squared i.1 i.2 z,eq,zero_pow (by decide)])
  let v := if i.1 then Complex.sqrt (cubic z) else Complex.I*Complex.sqrt (-(cubic z))
  change (if i.2 then v else -v) = (if j.2 then v else -v) at y
  change (if i.2 then v else -v) ≠0 at ny
  cases a : i.2 <;> cases k : j.2 <;> first | rfl | (
    simp only [a,k,Bool.false_eq_true,ite_false,ite_true] at y ny
    exfalso; apply ny; linear_combination y/2)
end Wave10Certification.E0
end

section
open scoped LaurentSeries ENNReal BigOperators
open NumberField SharpMordellConjecture.Arithmetic.MilnorWood MeasureTheory Set Filter
namespace Wave10Certification.E0
def periodArea : ℝ := Real.Gamma (1/4)^4/(8*Real.sqrt 2*Real.pi)

theorem mass_necessary (m : ℕ) (hm : 0 < m) (c : ℚ) (hc : c ≠ 0) (σ : ℚ →+* ℂ)
    (H : HasUnitMass m A (algebraMap ℚ ℚ⸨X⸩ c*w^m) σ) :
    ‖(c:ℂ)‖^(2/m:ℝ)*periodArea ≤ 1 := by
  classical
  obtain ⟨φ,a,b,hb,he,lim⟩ := H
  let s := fun i : Bool × Bool => regularX b ∩ chartSide i.1
  let J := fun (i : Bool × Bool) (z : ℂ) =>
    pointMap z _ (root_squared i.1 i.2 z) (invariantD (coordEquiv.symm φ))
  let W := fun χ : A →+* ℂ => ‖χ a/χ b‖ₑ^(2/m:ℝ)
  let C := ‖(c:ℂ)‖^(2/m:ℝ)
  let F := fun z : ℂ => ENNReal.ofReal (C/4)*ENNReal.ofReal (‖cubic z‖⁻¹)
  have Cpos : 0<C := Real.rpow_pos_of_pos (norm_pos_iff.mpr (by exact_mod_cast hc)) _
  have v (i : Bool × Bool) (z : ℂ) (hz : z ∈ s i) :
      character i z b≠0 ∧ J i z ≠0 ∧ (character i z a/character i z b)*(J i z)^m=(c:ℂ) := by
    have B := nonzero_evaluation b z _ (root_squared i.1 i.2 z) hz.1.2
    have E := eval_presentation φ a b he z _ (root_squared i.1 i.2 z)
    change character i z b ≠ 0 at B
    change character i z b*(c:ℂ)=character i z a*(J i z)^m at E
    refine ⟨B,?_,?_⟩
    · intro e
      rw [e,zero_pow hm.ne',mul_zero] at E
      exact (mul_ne_zero B (by exact_mod_cast hc : (c:ℂ)≠0)) E
    · field_simp [B]; linear_combination -E
  have y0 (i : Bool × Bool) (z : ℂ) (hz : z∈s i) : signedRoot i.1 i.2 z≠0 :=
    fun e => hz.1.1 (by rw [←root_squared i.1 i.2 z,e,zero_pow (by decide)])
  have jac (i : Bool × Bool) (z : ℂ) (hz : z∈s i) :
      ENNReal.ofReal (‖chartSlope φ i z‖^2)*W (character i z)=F z := by
    have heq := norm_weight m hm (signedRoot i.1 i.2 z) (J i z) _ (c:ℂ) (v i z hz).2.2
    have eq : ‖signedRoot i.1 i.2 z‖^2=‖cubic z‖ := by rw [←norm_pow,root_squared]
    change ENNReal.ofReal (‖J i z/(2*signedRoot i.1 i.2 z)‖^2)*‖character i z a/character i z b‖ₑ^_=_
    rw [heq,eq]
    dsimp only [F,C]; rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have sm (i : Bool × Bool) : MeasurableSet (s i) :=
    (regularX_measurable b).inter (chart_side_measurable i.1)
  have h := sheet_family s character (fun χ => χ φ) W
    (fun χ => χ.comp (algebraMap ℚ A) = σ) (chartSlope φ) sm
    (fun i z hz => ⟨coordinate_slope φ i z hz.2 hz.1.1,
      div_ne_zero (v i z hz).2.1 (mul_ne_zero (by norm_num) (y0 i z hz))⟩)
    (fun _ _ => Subsingleton.elim ..) (chart_char_injective b)
  have bound := h.trans lim
  have r (i : Bool × Bool) : (∫⁻ z in s i, ENNReal.ofReal (‖chartSlope φ i z‖^2)*W (character i z))=
      ∫⁻ z in s i, F z := setLIntegral_congr_fun (sm i) (jac i)
  simp_rw [r] at bound
  have split : (∫⁻ z in regularX b ∩ chartSide true, F z)+(∫⁻ z in regularX b ∩ chartSide false, F z)=
      ∫⁻ z, F z := by
    have dis : Disjoint (regularX b ∩ chartSide true) (regularX b ∩ chartSide false) :=
      disjoint_left.mpr fun z h k => (not_lt_of_ge (show 0≤(cubic z).re from h.2)) (show (cubic z).re<0 from k.2)
    have un : regularX b ∩ chartSide true ∪ regularX b ∩ chartSide false = regularX b := by
      ext z
      by_cases ht : 0≤(cubic z).re <;> simp [chartSide,ht,lt_of_not_ge,not_lt]
    rw [←lintegral_union (sm (false,true)) dis,un,Measure.restrict_eq_self_of_ae_mem (regularX_full b hb)]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,s] at bound
  rw [add_add_add_comm,split] at bound
  change (∫⁻ z : ℂ, F z)+(∫⁻ z : ℂ, F z) ≤ 1 at bound
  have eval : (∫⁻ z : ℂ, F z) = ENNReal.ofReal (C/4*(Real.Gamma (1/4)^4/(4*Real.sqrt 2*Real.pi))) := by
    dsimp only [F,cubic]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,cubic_area,ENNReal.ofReal_mul (by positivity)]
  rw [eval,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_one] at bound
  have real := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ)≤1)).mp bound
  change C*periodArea ≤ 1
  convert real using 1
  dsimp only [periodArea]
  ring
end Wave10Certification.E0
end

section
open scoped LaurentSeries ENNReal BigOperators
open NumberField SharpMordellConjecture.Arithmetic.MilnorWood MeasureTheory
namespace Wave10Certification.E0
theorem mass_sufficient (m : ℕ) (hm : 0 < m) (c : ℚ) (σ : ℚ →+* ℂ)
    (h : ‖(c:ℂ)‖^(2/m:ℝ)*periodArea ≤ 1) :
    HasUnitMass m A (algebraMap ℚ ℚ⸨X⸩ c*w^m) σ := by
  apply unitMass_of_x_integral
  let C := ‖(c:ℂ)‖^(2/m:ℝ)
  have Cn : 0≤C := Real.rpow_nonneg (norm_nonneg _) _
  have sc : σ c=(c:ℂ) := RingHom.congr_fun (Subsingleton.elim σ (Rat.castHom ℂ)) c
  have hb (T : ℂ) : (∑' Y : {Y : ℂ // Y^2=T^3-2*T}, ‖σ c/(2*Y.val)^m‖ₑ^(2/m:ℝ)) ≤
      ENNReal.ofReal (C/2)*ENNReal.ofReal (‖T^3-2*T‖⁻¹) := by
    let v := ENNReal.ofReal (C/(4*‖T^3-2*T‖))
    have ht (Y : {Y : ℂ // Y^2=T^3-2*T}) : ‖σ c/(2*Y.val)^m‖ₑ^(2/m:ℝ) = v := by
      by_cases hn : Y.val=0
      · have e : T^3-2*T=0 := by rw [←Y.property,hn,zero_pow (by decide)]
        simp [hn,e,v,zero_pow hm.ne',ENNReal.zero_rpow_of_pos (by positivity : (0:ℝ)<2/m)]
      have n := mul_ne_zero (by norm_num : (2:ℂ)≠0) hn
      have hw := norm_weight m hm Y.val (2*Y.val) ((c:ℂ)/(2*Y.val)^m) (c:ℂ)
        (div_mul_cancel₀ _ (pow_ne_zero _ n))
      have eq : ‖Y.val‖^2=‖T^3-2*T‖ := by rw [←norm_pow,Y.property]
      rw [div_self n,norm_one,one_pow,ENNReal.ofReal_one,one_mul,eq] at hw
      rw [sc]; exact hw
    calc
      _ = ∑' _Y : {Y : ℂ // Y^2=T^3-2*T}, v := tsum_congr ht
      _ ≤ 2*v := fiber_tsum_le _ _
      _ = _ := by
        dsimp only [v]; rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  apply (lintegral_mono hb).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,cubic_area,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  convert h using 1; dsimp [periodArea,C]; ring

/-- The unit-mass predicate, including its existential choice of presentation, is exact. -/
theorem mass_log_iff (m : ℕ) (hm : 0 < m) (c : ℚ) (hc : c≠0) (σ : ℚ →+* ℂ) :
    HasUnitMass m A (algebraMap ℚ ℚ⸨X⸩ c*w^m) σ ↔ Real.log ‖c‖ ≤ -(m:ℝ)/2*Real.log periodArea := by
  rw [show HasUnitMass m A (algebraMap ℚ ℚ⸨X⸩ c*w^m) σ ↔ ‖(c:ℂ)‖^(2/m:ℝ)*periodArea≤1 from
    ⟨mass_necessary m hm c hc σ,mass_sufficient m hm c σ⟩,Complex.norm_ratCast,← Real.norm_eq_abs, Rat.norm_cast_real]
  have ca : 0<‖c‖ := norm_pos_iff.mpr hc
  have ar : 0<periodArea := by dsimp [periodArea]; positivity
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  rw [←Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos ca _) ar) zero_lt_one,
    Real.log_mul (Real.rpow_pos_of_pos ca _).ne' ar.ne',Real.log_rpow ca,Real.log_one]
  constructor
  · intro e
    have E := mul_le_mul_of_nonneg_left e mp.le
    rw [mul_add,←mul_assoc,show (m:ℝ)*(2/m)=2 by field_simp,mul_zero] at E
    linarith
  · intro e
    have E := mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 2/m)
    rw [show 2/(m:ℝ)*(-(m:ℝ)/2*Real.log periodArea) = -Real.log periodArea by field_simp] at E
    linarith

/-- The exact lower endpoint of FormsLe on the pointed rational curve, in every positive degree. -/
theorem formsLe_exact (m : ℕ) (hm : 0 < m) (h : ℝ) :
    FormsLe m A h ↔ -(m:ℝ)/2*Real.log periodArea-(((5*m+3)/4:ℕ):ℝ)*Real.log 2 ≤ h := by
  let k := (((5*m+3)/4:ℕ):ℝ)*Real.log 2
  let u := -(m:ℝ)/2*Real.log periodArea
  change FormsLe m A h ↔ u-k≤h
  conv_lhs => rw [show h=(h+k)-k by ring]
  rw [formsLe_iff_mass m hm (h+k)]
  have sum (z : ℝ) : (∑ v : InfinitePlace ℚ, (v.mult:ℝ)*z) = z := by
    rw [←Finset.sum_mul,←Nat.cast_sum,InfinitePlace.sum_mult_eq,Module.finrank_self,Nat.cast_one,one_mul]
  have normv (v : InfinitePlace ℚ) (c : ℚ) : v c=‖c‖ := by simpa only [Rat.cast_id] using v.map_ratCast c
  constructor
  · intro H
    by_contra! bad
    have lt : Real.exp (h+k) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
    obtain ⟨c,cl,cu⟩ := exists_rat_btwn lt
    have cp : 0<(c:ℝ) := (Real.exp_pos _).trans cl
    have hn : ‖c‖=(c:ℝ) := by rw [← Rat.norm_cast_real,Real.norm_eq_abs,abs_of_pos cp]
    have hlo := (Real.lt_log_iff_exp_lt cp).mpr cl
    have hup := (Real.log_lt_iff_lt_exp cp).mpr cu
    have cq : c≠0 := by exact_mod_cast cp.ne'
    have hh := H (fun _ => c) (fun _ => ⟨cq,fun σ _ => (mass_log_iff m hm c cq σ).mpr (hn ▸ hup.le)⟩)
    simp only [normv,hn,sum] at hh
    linarith
  · intro ub c hmass
    calc
      _ ≤ ∑ v : InfinitePlace ℚ, v.mult*u := Finset.sum_le_sum fun v _ => by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [normv]
        exact (mass_log_iff m hm (c v) (hmass v).1 v.embedding).mp ((hmass v).2 _ v.mk_embedding)
      _ ≤ _ := by rw [sum]; linarith

/-- Fable's upper bound and the sharper T3 forms endpoint specialize the same lattice. -/
theorem fable_forms (m : ℕ) (hm : 0 < m) :
    FormsLe m A (-(m:ℝ)/2*Real.log periodArea-(((3*m+3)/4:ℕ):ℝ)*Real.log 2) :=
  (formsLe_exact m hm _).mpr (strict_forms_correction m hm periodArea).le

theorem t3_forms : FormsLe 1 A (-(1/2:ℝ)*Real.log periodArea-2*Real.log 2) := by
  apply (formsLe_exact 1 (by decide) _).mpr
  norm_num

/-- Fable's weaker bound agrees with the stable expression exactly in degrees divisible by four. -/
theorem fable_bound_vs_stable (m : ℕ) :
    let B := -(m:ℝ)/2*Real.log periodArea-(((3*m+3)/4:ℕ):ℝ)*Real.log 2
    let H := -(1/2:ℝ)*Real.log periodArea-(3/4:ℝ)*Real.log 2
    B ≤ m*H ∧ (B = m*H ↔ 4 ∣ m) := by
  let k := (3*m+3)/4
  have low : 3*m ≤ 4*k := by dsimp [k]; omega
  have div : 4*k=3*m ↔ 4∣m := by dsimp [k]; omega
  have lr : (3:ℝ)*m ≤ 4*(k:ℝ) := by exact_mod_cast low
  have pos := Real.log_pos (by norm_num : (1:ℝ)<2)
  let B := -(m:ℝ)/2*Real.log periodArea-(k:ℝ)*Real.log 2
  let H := -(1/2:ℝ)*Real.log periodArea-(3/4:ℝ)*Real.log 2
  change B ≤ m*H ∧ (B=m*H ↔ 4∣m)
  have difference : (m:ℝ)*H-B = ((4*(k:ℝ)-3*m)/4)*Real.log 2 := by dsimp [B,H]; ring
  refine ⟨sub_nonneg.mp (difference ▸ mul_nonneg (div_nonneg (sub_nonneg.mpr lr) (by norm_num)) pos.le),?_⟩
  constructor
  · intro e
    rw [e,sub_self] at difference
    have z := (mul_eq_zero.mp difference.symm).resolve_right pos.ne'
    have eq : (4:ℝ)*k=3*m := by linarith
    exact div.mp (by exact_mod_cast eq)
  · intro d
    have eq : (4:ℝ)*k=3*m := by exact_mod_cast div.mpr d
    rw [eq,sub_self,zero_div,zero_mul] at difference
    exact (sub_eq_zero.mp difference).symm

end Wave10Certification.E0
end

section
open scoped LaurentSeries BigOperators
open NumberField SharpMordellConjecture.Arithmetic.MilnorWood
namespace Wave10Certification.E0
/-- The archive's norm-normalized finite absolute values grow under ramification.
These are literal discs with arbitrarily large raw dyadic radii in finite extensions. -/
theorem raw_dyadic_radii (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (v : FinitePlace K) (ν : K)
      (ι : A →ₐ[ℚ] K⸨X⸩), v (2:K) < 1 ∧ IsDisc 1 v.1 ι ν ∧ (2:ℝ)^(n+1) ≤ v ν := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (2:AlgebraicClosure ℚ) (by omega : 0 < (n+1)*4)
  let K := IntermediateField.adjoin ℚ ({b}:Set (AlgebraicClosure ℚ))
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral b)
  let _ : NumberField K := {}
  let t : K := ⟨b,IntermediateField.subset_adjoin _ _ (Set.mem_singleton b)⟩
  have ht : t^((n+1)*4)=(2:K) := Subtype.ext hb
  have tn : t ≠ 0 := by intro e; simp [e] at ht
  obtain ⟨v,hv⟩ : ∃ v : FinitePlace K, v (2:K)<1 := by
    by_contra! H
    have natv (v : FinitePlace K) (k : ℕ) : v.1 (k:K) ≤ 1 :=
      (show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one (by simp) (map_one v.1)
    have allv (v : FinitePlace K) : v (2:K)=1 := le_antisymm
      (natv v 2) (H v)
    have pf := NumberField.prod_abs_eq_one (by norm_num : (2:K)≠0)
    simp only [allv,finprod_one,mul_one,show ∀ v : InfinitePlace K, v (2:K)=2 from fun v => v.map_natCast 2,
      Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq] at pf
    exact (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (Module.finrank_pos (R:=ℚ) (M:=K)).ne').ne' pf
  have vt : v t < 1 := by
    by_contra! he
    have h := one_le_pow₀ he (n:=(n+1)*4)
    rw [←map_pow,ht] at h
    exact hv.not_ge h
  have hi : 1 < v t⁻¹ := by rw [map_inv₀]; exact (one_lt_inv₀ (v.1.pos tn)).mpr vt
  have hi' : 2 ≤ v t⁻¹ := by
    rw [←FinitePlace.norm_embedding_eq v] at hi ⊢
    exact FinitePlace.two_le_norm_of_one_lt_norm K _ hi
  let ν := (t^(n+1))⁻¹
  have nn : ν ≠ 0 := inv_ne_zero (pow_ne_zero _ tn)
  have q : 2*ν^4 = (1:K) := by
    dsimp [ν]; rw [inv_pow,←pow_mul,ht]; norm_num
  have hd := isDisc_of_catalan v.1 ν nn (fun j => by
    rw [q,map_one,one_pow,one_mul]
    exact (show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one (by simp) (map_one v.1))
  refine ⟨K,inferInstance,inferInstance,v,ν,_,hv,hd,?_⟩
  change (2:ℝ)^(n+1) ≤ v ((t^(n+1))⁻¹)
  rw [←inv_pow,map_pow]
  exact pow_le_pow_left₀ (by norm_num) hi' _
end Wave10Certification.E0
end


section
open scoped BigOperators LaurentSeries
open NumberField Module Real SharpMordellConjecture.Arithmetic.MilnorWood
namespace Wave10Certification
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private theorem ratio_finite_logs {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0)
    (n : ℕ) (hn : n≠0) (a : 𝓞 K) (ha : (n:K)*x=a) :
    (∑ᶠ v : FinitePlace K, Real.posLog (v x)) =
    (finrank ℚ K:ℝ)*Real.log n-Real.log (Ideal.span {(n:𝓞 K),a}).absNorm := by
  let t := ![(n:𝓞 K),a]
  have nz : t ≠ 0 := by
    intro ht
    have z := congrFun ht (0:Fin 2)
    change (n:𝓞 K)=0 at z
    exact hn (by exact_mod_cast z)
  have coeff (v : FinitePlace K) : (⨆ i, v ((t i:𝓞 K):K)) = v (n:K)*max 1 (v x) := by
    have e : v ((t 1:𝓞 K):K) = v (n:K)*v x := by change v (a:K)=_; rw [←ha,map_mul]
    have d : v ((t 0:𝓞 K):K) = v (n:K) := by simp [t]
    rw [mul_max_of_nonneg 1 (v x) (show 0 ≤ v (n:K) from v.1.nonneg _),mul_one]
    apply le_antisymm
    · apply ciSup_le; intro i
      fin_cases i
      · exact d.trans_le (le_max_left ..)
      · exact e.trans_le (le_max_right ..)
    · apply max_le
      · exact d.symm.le.trans (Finite.le_ciSup (f:=fun i => v ((t i:𝓞 K):K)) 0)
      · exact e.symm.le.trans (Finite.le_ciSup (f:=fun i => v ((t i:𝓞 K):K)) 1)
  have h := NumberField.absNorm_mul_finprod_finitePlace_eq_one nz
  simp only [coeff] at h
  change (↑(Ideal.span (Set.range ![(n:𝓞 K),a])).absNorm:ℝ)*_ = 1 at h
  rw [Matrix.range_cons_cons_empty] at h
  have N := h.trans_ne one_ne_zero
  have lp := congrArg Real.log h
  have vp (v : FinitePlace K) : 0 < v (n:K) := v.1.pos (by exact_mod_cast hn)
  have mx (v : FinitePlace K) : 0 < max 1 (v x) := zero_lt_one.trans_le (le_max_left ..)
  rw [Real.log_mul (left_ne_zero_of_mul N) (right_ne_zero_of_mul N),
    Real.log_finprod (fun v => mul_pos (vp v) (mx v)),Real.log_one] at lp
  have fl : Function.HasFiniteSupport (fun v : FinitePlace K => Real.log (v (n:K))) :=
    (FinitePlace.hasFiniteMulSupport (show (n:K)≠0 by exact_mod_cast hn)).subset
      (fun v h e => h (by simp [e]))
  have fm : Function.HasFiniteSupport (fun v : FinitePlace K => Real.posLog (v x)) :=
    (FinitePlace.hasFiniteMulSupport hx).subset (fun v h e => h (by simp [e]))
  simp_rw [Real.log_mul (vp _).ne' (mx _).ne', ←Real.posLog_eq_log_max_one (le_of_lt (FinitePlace.pos_iff.mpr hx))] at lp
  rw [finsum_add_distrib fl fm] at lp
  have l := finite_logs (K:=K) n (Nat.pos_of_ne_zero hn)
  linarith only [lp,l]

private theorem finite_part_base_change (x : F) (hx : x≠0) :
    (∑ᶠ v : FinitePlace E, Real.posLog (v (algebraMap F E x))) =
    (finrank F E:ℝ)*(∑ᶠ v : FinitePlace F, Real.posLog (v x)) := by
  obtain ⟨n,hn,a,ha,_⟩ := NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  let a' := algebraMap (𝓞 F) (𝓞 E) a
  have hE : (n:E)*algebraMap F E x = (a':E) := by
    change (n:E)*algebraMap F E x = algebraMap F E (a:F)
    simpa only [map_mul,map_natCast] using congrArg (algebraMap F E) ha
  rw [ratio_finite_logs x hx n hn a ha,
    ratio_finite_logs _ ((map_ne_zero _).mpr hx) n hn a' hE]
  have m : Ideal.span {(n:𝓞 E),a'} =
      (Ideal.span {(n:𝓞 F),a}).map (algebraMap (𝓞 F) (𝓞 E)) := by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_natCast]
  rw [m,Ideal.absNorm_algebraMap,Nat.cast_pow,Real.log_pow,
    ←IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E,←Module.finrank_mul_finrank ℚ F E]
  push_cast
  ring

private theorem local_modular_sum {K : Type} [Field K] [NumberField K]
    (C Z : K) (hC : C≠0) (hZ : Z≠0) (μ : InfinitePlace K → K) (ν : FinitePlace K → K)
    (hm : ∀ v, μ v ≠ 0) (hn : ∀ v, ν v ≠ 0) (hs : {v : FinitePlace K | v (ν v) ≠ 1}.Finite)
    (hi : ∀ v : InfinitePlace K, v (μ v)^4*v C ≤ 529)
    (hc : ∀ v : FinitePlace K, v (ν v)^4*v C ≤ 1)
    (hd : ∀ v : FinitePlace K, v (ν v)^12*v C^3*v Z ≤ 1) :
    (∑ᶠ v : FinitePlace K, posLog (v Z)) +
      12*((∑ v : InfinitePlace K, v.mult*Real.log (v (μ v)))+(∑ᶠ v : FinitePlace K, Real.log (v (ν v)))) ≤
      3*(Module.finrank ℚ K:ℝ)*Real.log 529 := by
  have A (v : InfinitePlace K) : 4*Real.log (v (μ v))+Real.log (v C) ≤ Real.log 529 := by
    have p := Real.log_le_log (mul_pos (pow_pos (v.1.pos (hm v)) _) (v.1.pos hC)) (hi v)
    rw [Real.log_mul (pow_ne_zero _ (v.1.pos (hm v)).ne') (v.1.pos hC).ne',Real.log_pow] at p
    exact_mod_cast p
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun (v : InfinitePlace K) _ =>
    mul_le_mul_of_nonneg_left (A v) (Nat.cast_nonneg v.mult : (0:ℝ)≤v.mult))
  simp only [mul_add,Finset.sum_add_distrib,show ∀ v : InfinitePlace K, (v.mult:ℝ)*(4*Real.log (v (μ v))) =
    4*(v.mult*Real.log (v (μ v))) from fun _ => by ring,←Finset.mul_sum,←Finset.sum_mul,
    ←Nat.cast_sum,InfinitePlace.sum_mult_eq] at b
  have F (v : FinitePlace K) :
      12*Real.log (v (ν v)) +3*Real.log (v C)+Real.posLog (v Z) ≤ 0 := by
    have c : (v (ν v)^4*v C)^3 ≤ 1 := pow_le_one₀ (mul_nonneg (pow_nonneg (v.1.nonneg _) _) (v.1.nonneg _)) (hc v)
    rw [mul_pow,←pow_mul] at c
    have pv : 0 < v (ν v) := v.1.pos (hn v)
    have pc : 0 < v C := v.1.pos hC
    have pm : 0 < max 1 (v Z) := zero_lt_one.trans_le (le_max_left ..)
    have hh : v (ν v)^12*v C^3*max 1 (v Z) ≤ 1 := by
      rw [mul_max_of_nonneg 1 (v Z) (mul_nonneg (pow_nonneg pv.le 12) (pow_nonneg pc.le 3)),mul_one]
      exact max_le c (hd v)
    have h := Real.log_le_log (mul_pos (mul_pos (pow_pos pv _) (pow_pos pc _)) pm) hh
    rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ pv.ne') (pow_ne_zero _ pc.ne')) pm.ne',
      Real.log_mul (pow_ne_zero _ pv.ne') (pow_ne_zero _ pc.ne'),Real.log_pow,Real.log_pow,Real.log_one,
      ←Real.posLog_eq_log_max_one (show 0 ≤ v Z from v.1.nonneg Z)] at h
    exact_mod_cast h
  have fν : Function.HasFiniteSupport (fun v : FinitePlace K => Real.log (v (ν v))) :=
    hs.subset (fun _ h e => h (by simp [e]))
  have fC : Function.HasFiniteSupport (fun v : FinitePlace K => Real.log (v C)) :=
    (FinitePlace.hasFiniteMulSupport hC).subset (fun _ h e => h (by simp [e]))
  have fZ : Function.HasFiniteSupport (fun v : FinitePlace K => Real.posLog (v Z)) :=
    (FinitePlace.hasFiniteMulSupport hZ).subset (fun _ h e => h (by simp [e]))
  have f₁ : Function.HasFiniteSupport (fun v : FinitePlace K => 12*Real.log (v (ν v))) := fν.mul_right (fun _ => (12:ℝ))
  have f₂ : Function.HasFiniteSupport (fun v : FinitePlace K => 3*Real.log (v C)) := fC.mul_right (fun _ => (3:ℝ))
  have B := finsum_le_finsum (f:=fun v : FinitePlace K => 12*Real.log (v (ν v))+3*Real.log (v C)+Real.posLog (v Z)) (g:=fun _ => (0:ℝ)) ((f₁.add f₂).add fZ) (Function.hasFiniteSupport_zero (α:=FinitePlace K) (M:=ℝ)) F
  rw [finsum_add_distrib (f:=fun v : FinitePlace K => 12*Real.log (v (ν v))+3*Real.log (v C)) (f₁.add f₂) fZ,finsum_add_distrib f₁ f₂,←mul_finsum,←mul_finsum] at B
  have pf := NumberField.prod_abs_eq_one hC
  have N := pf.trans_ne one_ne_zero
  have L := congrArg Real.log pf
  rw [Real.log_mul (left_ne_zero_of_mul N) (right_ne_zero_of_mul N),Real.log_one,
    Real.log_prod (f:=fun v : InfinitePlace K => (v C)^v.mult) (fun v _ => pow_ne_zero _ (v.1.pos hC).ne'),
    Real.log_finprod (fun v : FinitePlace K => (show 0<v C from v.1.pos hC))] at L
  simp only [Real.log_pow] at L
  simp only [finsum_zero] at B
  linarith only [b,B,L]

open Polynomial in
/-- The modular lower bound over any number field. Mathlib's field height and the
archive's height both acquire the degree of the base over the rationals. -/
theorem modular_height_lower {F : Type} [Field F] [NumberField F] {A : Subalgebra F F⸨X⸩}
    (W : WeierstrassCurve F) [W.IsElliptic] (x y : A)
    (hW : (W.map (algebraMap F A)).toAffine.Equation x y)
    (hgen : ∀ a : A, ∃ p q : F[X], a = aeval x p + aeval x q*y)
    (hx : x.val.order = -2 ∧ x.val.leadingCoeff = 1)
    (hy : y.val.order = -3 ∧ y.val.leadingCoeff = -1)
    (hc : W.c₄ ≠ 0) {h : ℝ} (H : HeightLe 1 A h) :
    Height.logHeight₁ W.j - (∑ v : InfinitePlace F, v.mult * Real.posLog (v W.j⁻¹)) -
      3*(Module.finrank ℚ F:ℝ)*Real.log 529 ≤ 12*h := by
  obtain ⟨K,_,_,_,μ,ν,hμ,hν,hs,hh⟩ := H
  let C := algebraMap F K W.c₄
  let Z := algebraMap F K W.j⁻¹
  have cn : C≠0 := (_root_.map_ne_zero _).mpr hc
  have jn : W.j≠0 := mt W.j_eq_zero_iff.mp hc
  have zn : Z≠0 := (_root_.map_ne_zero _).mpr (inv_ne_zero jn)
  have eq : C^3*Z=algebraMap F K W.Δ := by
    dsimp only [C,Z]
    rw [←map_pow,←map_mul,W.j_eq]
    congr 1
    field_simp
  have inf (v : InfinitePlace K) : v (μ v)^4*v C ≤ 529 := by
    obtain ⟨ι,hι⟩ := hμ v
    exact (infinite_disc_bounds W x y hW hgen hx hy v hι).1
  have fin (v : FinitePlace K) := finite_disc_invariants W x y hW hgen hx hy v (hν v).choose_spec
  have F₁ (v : FinitePlace K) : v (ν v)^4*v C ≤ 1 := by simpa only [map_mul,map_pow] using (fin v).1
  have F₂ (v : FinitePlace K) : v (ν v)^12*v C^3*v Z ≤ 1 := by
    simpa only [←eq,map_mul,map_pow,mul_assoc] using (fin v).2
  have b := local_modular_sum C Z cn zn μ ν (fun v => (hμ v).choose_spec.1)
    (fun v => (hν v).choose_spec.1) hs inf F₁ F₂
  rw [show Z=algebraMap F K W.j⁻¹ from rfl,finite_part_base_change W.j⁻¹ (inv_ne_zero jn),
    ←Module.finrank_mul_finrank ℚ F K,Nat.cast_mul] at b
  rw [←Height.logHeight₁_inv W.j,NumberField.logHeight₁_eq]
  apply le_of_not_gt
  intro contra
  have bad := mul_lt_mul_of_pos_left contra (show (0:ℝ)<Module.finrank F K by exact_mod_cast Module.finrank_pos)
  linarith only [b,hh,bad]
end Wave10Certification
end

#print axioms Wave10Certification.finite_disc_invariants
#print axioms Wave10Certification.infinite_disc_bounds
#print axioms Wave10Certification.involution_disc_bound
#print axioms Wave10Certification.order_four_disc_bound
#print axioms Wave10Certification.complex_order_four_disc_bound
#print axioms Wave10Certification.height_gcd_lower
#print axioms Wave10Certification.diagonal_c4
#print axioms Wave10Certification.diagonal_radical
#print axioms Wave10Certification.frey_triple
#print axioms Wave10Certification.E0.window_square
#print axioms Wave10Certification.E0.curve_equation
#print axioms Wave10Certification.E0.window_initial
#print axioms Wave10Certification.E0.isDisc_of_catalan
#print axioms Wave10Certification.E0.pointed
#print axioms Wave10Certification.E0.height_lower
#print axioms Wave10Certification.E0.algebraic_infinite_disc
#print axioms Wave10Certification.E0.height_upper
#print axioms Wave10Certification.E0.finite_scale_bound
#print axioms Wave10Certification.E0.finite_scale_attained
#print axioms Wave10Certification.E0.linear_height_upper
#print axioms Wave10Certification.E0.separates_stable_expression
#print axioms Wave10Certification.E0.w_initial
#print axioms Wave10Certification.E0.logarithmic_product
#print axioms Wave10Certification.E0.integral_at_ceiling
#print axioms Wave10Certification.E0.pluriform
#print axioms Wave10Certification.E0.pluriform_constant
#print axioms Wave10Certification.E0.classify_pluriform
#print axioms Wave10Certification.E0.formsLe_iff_scalars
#print axioms Wave10Certification.E0.gauss_equations
#print axioms Wave10Certification.E0.gauss_differentials
#print axioms Wave10Certification.E0.dyadic_iff
#print axioms Wave10Certification.E0.dx_div_y_at_two
#print axioms Wave10Certification.E0.area_bound
#print axioms Wave10Certification.rho_real_envelope
#print axioms Wave10Certification.rho_tower
#print axioms Wave10Certification.rho_integer_strict
#print axioms Wave10Certification.rho_integer_attainment
#print axioms Wave10Certification.rho_genus_one_nonattainment
#print axioms Wave10Certification.E0.two_sided
#print axioms Wave10Certification.E0.disc_infimum_separation
#print axioms Wave10Certification.statement_to_diagonal
#print axioms Wave10Certification.WeierstrassModel.integral_pointed_good
#print axioms Wave10Certification.WeierstrassModel.integral_model_radical
#print axioms Wave10Certification.WeierstrassModel.discriminant_radical
#print axioms Wave10Certification.FreyModel.gcd_dvd_4096
#print axioms Wave10Certification.FreyModel.primitive_triple
#print axioms Wave10Certification.E0.dyadic_scalar_iff
#print axioms Wave10Certification.E0.finite_scalar_iff
#print axioms Wave10Certification.E0.formsLe_iff_mass
#print axioms Wave10Certification.E0.fable_forms_of_mass
#print axioms Wave10Certification.E0.strict_forms_correction
#print axioms Wave10Certification.E0.chart_derivative
#print axioms Wave10Certification.E0.eval_presentation
#print axioms Wave10Certification.E0.normPolynomial_ne
#print axioms Wave10Certification.E0.unitMass_of_x_integral
#print axioms Wave10Certification.E0.fiber_tsum_le
#print axioms Wave10Certification.E0.no_degree_zero_forms
#print axioms Wave10Certification.E0.beta_lintegral
#print axioms Wave10Certification.E0.mixture_substitution
#print axioms Wave10Certification.E0.plane_radial
#print axioms Wave10Certification.E0.beta_plane
#print axioms Wave10Certification.E0.complex_chart_jacobian
#print axioms Wave10Certification.E0.sheet_area
#print axioms Wave10Certification.E0.sheet_family
#print axioms Wave10Certification.E0.cubic_area
#print axioms Wave10Certification.E0.root_squared
#print axioms Wave10Certification.E0.root_derivative
#print axioms Wave10Certification.E0.chart_side_measurable
#print axioms Wave10Certification.E0.norm_weight
#print axioms Wave10Certification.E0.nonzero_evaluation
#print axioms Wave10Certification.E0.regularX_measurable
#print axioms Wave10Certification.E0.regularX_full
#print axioms Wave10Certification.E0.coordinate_slope
#print axioms Wave10Certification.E0.chart_char_injective
#print axioms Wave10Certification.E0.mass_necessary
#print axioms Wave10Certification.E0.mass_sufficient
#print axioms Wave10Certification.E0.mass_log_iff
#print axioms Wave10Certification.E0.formsLe_exact
#print axioms Wave10Certification.E0.fable_forms
#print axioms Wave10Certification.E0.t3_forms
#print axioms Wave10Certification.E0.fable_bound_vs_stable
#print axioms Wave10Certification.E0.raw_dyadic_radii
#print axioms Wave10Certification.modular_height_lower
