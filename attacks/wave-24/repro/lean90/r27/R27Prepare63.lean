import R27Jets62

/-! Finite transverse preparation. The correction works in the nilpotent old
neighbourhood. No convergence, splitting, or squarefree assumption is needed. -/
noncomputable section
namespace Orbits63
open Polynomial Blowup60 Origin62
set_option maxHeartbeats 1400000

variable {E : Type} [Field E]
abbrev A (E : Type) [Field E] := (PowerSeries E)[X]
abbrev s (E : Type) [Field E] : A E := C PowerSeries.X
abbrev M (E : Type) [Field E] : Ideal (A E) := centre PowerSeries.X
abbrev atZero (E : Type) [Field E] : A E →+* E :=
  PowerSeries.constantCoeff.comp (evalRingHom 0)

theorem memS : s E ∈ M E := Ideal.subset_span (by simp [s])
theorem memV : X ∈ M E := Ideal.subset_span (by simp)

theorem kerZero : RingHom.ker (atZero E) = M E := by
  apply le_antisymm
  · intro p h
    have e : PowerSeries.constantCoeff (p.eval 0) = 0 := h
    obtain ⟨a,ha⟩ := PowerSeries.X_dvd_iff.mpr e
    have t : p - C (p.eval 0) ∈ M E :=
      Ideal.mem_of_dvd _ (by simpa using X_sub_C_dvd_sub_C_eval (p := p) (a := 0)) memV
    exact ((M E).sub_mem_iff_left (show C (p.eval 0) ∈ M E by
      rw [ha,map_mul]; exact Ideal.mul_mem_right _ _ memS)).mp t
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl) <;> apply RingHom.mem_ker.mpr <;> simp [atZero]

variable {D k L : ℕ} {f z : A E}

theorem invertJet (h : f ∉ M E) (D : ℕ) :
    ∃ a : A E, 1 - a * f ∈ M E ^ D := by
  have ne : atZero E f ≠ 0 := by
    intro e; apply h; rw [← kerZero]; exact RingHom.mem_ker.mpr e
  let v : A E := C (PowerSeries.C (atZero E f)⁻¹)
  have hv : 1 - v*f ∈ M E := by
    rw [← kerZero,RingHom.mem_ker,map_sub,map_one,map_mul,
      show atZero E v = (atZero E f)⁻¹ by simp [v,atZero],inv_mul_cancel₀ ne,sub_self]
  obtain ⟨a,ha⟩ := sub_dvd_pow_sub_pow (1 : A E) (1-v*f) D
  rw [one_pow,sub_sub_cancel] at ha
  refine ⟨v*a,?_⟩
  rw [mul_right_comm v a f,← ha,sub_sub_cancel]
  exact Ideal.pow_mem_pow hv _

/-- The transverse coefficient suffices even when there are arbitrarily
many higher terms. The factor inverted here is a unit only on the old jet. -/
theorem firstApprox (hf : f ∈ M E ^ k)
    (top : PowerSeries.constantCoeff (f.coeff k) ≠ 0) (D : ℕ) :
    ∃ a : A E, X^k - s E*a ∈ Ideal.span {f} ⊔ M E ^ D := by
  let g := f /ₘ X^k
  let r := f %ₘ X^k
  have split : r + X^k*g = f := modByMonic_add_div f (X^k)
  have dg : r.degree < (X^k : A E).degree := degree_modByMonic_lt _ (monic_X_pow k)
  rw [degree_X_pow] at dg
  have gc : g.coeff 0 = f.coeff k := by
    conv => rhs; rw [← split,coeff_add,coeff_eq_zero_of_degree_lt dg,zero_add]
    simp [coeff_X_pow_mul']
  have gu : g ∉ M E := by
    rw [← kerZero,RingHom.mem_ker]
    change PowerSeries.constantCoeff (g.eval 0) ≠ 0
    rw [← coeff_zero_eq_eval_zero,gc]; exact top
  have div : s E ∣ r := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    by_cases hi : i < k
    · have e : r.coeff i = f.coeff i := by
        conv => rhs; rw [← split,coeff_add,coeff_X_pow_mul']; simp [show ¬ k ≤ i by omega]
      rw [e]
      exact (dvd_pow_self _ (by omega : k-i ≠ 0)).trans
        (lowerCoeff PowerSeries.X_ne_zero (divide hf) hi.le)
    rw [coeff_eq_zero_of_degree_lt (dg.trans_le (by exact_mod_cast le_of_not_gt hi : (k:WithBot ℕ) ≤ i))]
    exact dvd_zero _
  obtain ⟨b,hb⟩ := div
  obtain ⟨u,hu⟩ := invertJet gu D
  refine ⟨-(u*b),?_⟩
  have eq : X^k - s E * -(u*b) = u*f + X^k*(1-u*g) := by
    rw [← split,hb]; ring
  rw [eq]
  exact Submodule.mem_sup.mpr ⟨u*f,Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
    _,Ideal.mul_mem_left _ _ hu,rfl⟩

theorem degreeS (b : A E) : (s E*b).degree ≤ b.degree := by
  rw [s,degree_mul,degree_C PowerSeries.X_ne_zero,zero_add]

/-- Each iteration improves the s-adic error, keeping the correction
strictly below degree k. -/
theorem reduce {J : Ideal (A E)} {a : A E} (h : X^k - s E*a ∈ J)
    (n : ℕ) (b : A E) :
    ∃ r c : A E, r.degree < (k : WithBot ℕ) ∧ b - (r + s E^n*c) ∈ J := by
  induction n generalizing b with
  | zero => exact ⟨0,b,by simp,by simp⟩
  | succ n ih =>
    let g := b /ₘ X^k
    let r := b %ₘ X^k
    have split : r + X^k*g = b := modByMonic_add_div _ _
    have dr : r.degree < (k : WithBot ℕ) := by
      simpa only [degree_X_pow] using degree_modByMonic_lt b (monic_X_pow k)
    obtain ⟨t,c,dt,ht⟩ := ih (a*g)
    refine ⟨r+s E*t,c,(degree_add_le _ _).trans_lt (max_lt dr ((degreeS _).trans_lt dt)),?_⟩
    have eq : b - (r+s E*t + s E^(n+1)*c) =
        g*(X^k-s E*a) + s E*(a*g-(t+s E^n*c)) := by
      rw [← split,pow_succ]; ring
    rw [eq]
    exact J.add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ ht)

theorem prepare [Algebra ℚ E] (le : k ≤ L) (hf : f ∈ M E ^ k)
    (top : PowerSeries.constantCoeff (f.coeff k) ≠ 0) :
    ∃ p : A E, p.Monic ∧ p.natDegree = k ∧ p ∈ M E ^ k ∧
      Ideal.span {p} ⊔ M E ^ (L+1) = Ideal.span {f} ⊔ M E ^ (L+1) := by
  let J := Ideal.span {f} ⊔ M E ^ (L+1)
  obtain ⟨a,ha⟩ := firstApprox hf top (L+1)
  obtain ⟨r,c,dr,hr⟩ := reduce ha (L+1) a
  let p := X^k - s E*r
  have d : (s E*r).degree < (k : WithBot ℕ) := (degreeS _).trans_lt dr
  have hp : p.coeff k = 1 := by
    rw [show p = _ from rfl,coeff_sub,coeff_eq_zero_of_degree_lt d]; simp
  have dp : p.natDegree = k := by
    have pd : p.degree ≤ (k : WithBot ℕ) :=
      degree_sub_le _ _ |>.trans (max_le (degree_X_pow _).le d.le)
    exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_degree_le.mpr pd)
      (by rw [hp]; exact one_ne_zero)
  have mon : p.Monic := by rw [Monic,leadingCoeff,dp,hp]
  have pj : p ∈ J := by
    have b : s E^(L+1)*c ∈ J :=
      (show M E^(L+1) ≤ J from le_sup_right) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow memS _))
    have e : p = (X^k-s E*a) + s E*((a-(r+s E^(L+1)*c)) + s E^(L+1)*c) := by
      unfold p; ring
    rw [e]
    exact J.add_mem ha (Ideal.mul_mem_left _ _ (J.add_mem hr b))
  have pk : p ∈ M E^k :=
    (show J ≤ M E^k from sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hf)
      (Ideal.pow_le_pow_right (by omega))) pj
  refine ⟨p,mon,dp,pk,le_antisymm
    (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr pj) le_sup_right)
    (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right)⟩
  obtain ⟨t,ht,b,hb,hp'⟩ := Submodule.mem_sup.mp pj
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp ht
  subst t
  have nu : u ∉ M E := by
    intro h
    apply exactOrder (series E) mon dp pk
    rw [← hp']
    exact Ideal.add_mem _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hf h)
      ((Ideal.pow_le_pow_right (by omega : k+1 ≤ L+1)) hb)
  obtain ⟨v,hv⟩ := invertJet nu (L+1)
  have eq : f = v*p + ((1-v*u)*f-v*b) := by rw [← hp']; ring
  exact Submodule.mem_sup.mpr ⟨v*p,Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
    _,Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hv) (Ideal.mul_mem_left _ _ hb),eq.symm⟩
end Orbits63
