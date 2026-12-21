import R27Intersection68Freeze
import R27Intersection68

noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000

namespace R27Intersection68Controls
open Intersection68Freeze
open R27Intersection68

theorem orders : Intersection68Freeze.Orders := @R27Intersection68.simultaneous
theorem localTest : Intersection68Freeze.LocalTest := @R27Intersection68.localLength

abbrev origin : R →+* ℚ := MvPolynomial.eval ![(0:ℚ),0]
abbrev m : Ideal R := Ideal.span {x,y}

theorem transverse : ¬ x ∣ y := by
  rintro ⟨d,hd⟩
  have h := congrArg (MvPolynomial.eval ![(0:ℚ),1]) hd
  simp [x,y] at h

theorem relative : IsRelPrime x y := by
  intro a ha hb
  obtain ⟨r,hr⟩ := ha
  rcases (show Prime x from MvPolynomial.X_prime).irreducible.isUnit_or_isUnit hr with u|u
  · exact u
  obtain ⟨k,hk⟩ := (show r ∣ (1 : R) from u.dvd)
  exact (transverse (dvd_trans (show x ∣ a from ⟨k,by rw [hr,mul_assoc,← hk,mul_one]⟩) hb)).elim

theorem originKernel : RingHom.ker origin = m := by
  have atOrigin (r : R) : r - MvPolynomial.C (origin r) ∈ m := by
    induction r using MvPolynomial.induction_on with
    | C c => simp [origin]
    | add p q hp hq =>
      rw [map_add,map_add,add_sub_add_comm]
      exact m.add_mem hp hq
    | mul_X p i _ =>
      have zero : origin (MvPolynomial.X i) = 0 := by fin_cases i <;> simp [origin]
      rw [map_mul,zero,mul_zero,map_zero,sub_zero]
      exact m.mul_mem_left p (Ideal.subset_span (by fin_cases i <;> simp [x,y]))
  apply le_antisymm
  · intro r hr
    have h := atOrigin r
    rw [RingHom.mem_ker.mp hr,map_zero,sub_zero] at h
    exact h
  apply Ideal.span_le.mpr
  rintro r (rfl|hr)
  · simp [RingHom.mem_ker,origin,x]
  rw [Set.mem_singleton_iff.mp hr]
  simp [RingHom.mem_ker,origin,y]

theorem maximal : m.IsMaximal := by
  rw [← originKernel]
  exact RingHom.ker_isMaximal_of_surjective origin fun c => ⟨MvPolynomial.C c,by simp [origin]⟩

theorem simple : Module.length R (R ⧸ m) = 1 :=
  Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr maximal.1)

theorem legal : Intersection68Freeze.Legal := by
  refine ⟨relative,maximal,?_,simple⟩
  change residual (x^2) (x*y) = m
  rw [sq,R27Intersection68.cancel (show x ≠ 0 from MvPolynomial.X_ne_zero _),residualEq relative]

theorem near : Intersection68Freeze.Near := by
  refine ⟨by simp [x],by simp [x],?_⟩
  exact (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Or.inl (by rw [one_mul]; exact dvd_mul_right _ _)))

theorem nonvacuous : (∃ d : R, d ≠ 0 ∧ ¬ IsUnit d ∧ d ∣ x^2 ∧ d ∣ x*y) ∧
    origin x = 0 ∧ origin y = 0 ∧ IsRelPrime x y ∧
    Module.length R (R ⧸ residual (x^2) (x*y)) = 1 ∧
    Module.length R (R ⧸ residual x (x*y)) = 0 := by
  refine ⟨⟨x,MvPolynomial.X_ne_zero _,(show Prime x from MvPolynomial.X_prime).not_isUnit,
    dvd_pow_self _ (by decide),dvd_mul_right _ _⟩,by simp [origin,x],by simp [origin,y],relative,?_,?_⟩
  · rw [show residual (x^2) (x*y) = m from legal.2.2.1]; exact simple
  rw [show residual x (x*y) = ⊤ from near.2.2]
  exact Module.length_eq_zero

abbrev tangentIdeal : Ideal R := Ideal.span {x^2,y}

theorem tangentKernel (r : R) : r*x ∈ tangentIdeal ↔ r ∈ m := by
  constructor
  · intro h
    obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp h
    have dv : x ∣ b*y := by
      refine ⟨r-a*x,?_⟩
      linear_combination eq
    obtain ⟨c,rfl⟩ := ((show Prime x from MvPolynomial.X_prime).dvd_or_dvd dv).resolve_right transverse
    refine Ideal.mem_span_pair.mpr ⟨a,c,?_⟩
    apply mul_right_cancel₀ (show x ≠ 0 from MvPolynomial.X_ne_zero _)
    linear_combination eq
  intro h
  obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp h
  exact Ideal.mem_span_pair.mpr ⟨a,b*x,by linear_combination x * eq⟩

theorem tangent : Module.length R (R ⧸ tangentIdeal) = 2 := by
  have le : tangentIdeal ≤ m := by
    apply Ideal.span_le.mpr
    rintro r (rfl|hr)
    · rw [sq]; exact m.mul_mem_left x (Ideal.subset_span (by simp))
    rw [Set.mem_singleton_iff.mp hr]
    exact Ideal.subset_span (by simp)
  let f := tangentIdeal.mkQ.comp (LinearMap.mulRight R x)
  have k (r : R) : f r = 0 ↔ r ∈ m := by
    change tangentIdeal.mkQ (r*x) = 0 ↔ _
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ,tangentKernel]
  let i := m.liftQ f (fun r h => (k r).mpr h)
  let q := (Ideal.Quotient.factorₐ R le).toLinearMap
  have inj : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    intro v
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective v
    exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr ((k r).mp h)
  have sur : Function.Surjective q := Ideal.Quotient.factor_surjective le
  have ex : Function.Exact i q := by
    intro v
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective v
    change Ideal.Quotient.mk m r = 0 ↔ ∃ t, i t = Ideal.Quotient.mk tangentIdeal r
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp h
      refine ⟨Ideal.Quotient.mk m a,?_⟩
      change Ideal.Quotient.mk tangentIdeal (a*x) = _
      rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_pair.mpr ⟨0,-b,by linear_combination -e⟩
    rintro ⟨t,ht⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (Ideal.Quotient.mk tangentIdeal r) = 0
    rw [← ht]
    change Ideal.Quotient.mk m (a*x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (m.mul_mem_left _ (Ideal.subset_span (by simp)))
  rw [Module.length_eq_add_of_exact i q inj sur ex,simple]
  norm_num

theorem support : ∀ J : Ideal R, J.IsPrime → (tangentIdeal ≤ J ↔ m ≤ J) := by
  intro J hj
  constructor
  · intro h
    apply Ideal.span_le.mpr
    rintro r (rfl|hr)
    · exact hj.mem_of_pow_mem (n := 2) (h (Ideal.subset_span (by simp)))
    rw [Set.mem_singleton_iff.mp hr]
    exact h (Ideal.subset_span (by simp))
  intro h
  apply Ideal.span_le.mpr
  rintro r (rfl|hr)
  · rw [sq]; exact J.mul_mem_left x (h (Ideal.subset_span (by simp)))
  rw [Set.mem_singleton_iff.mp hr]
  exact h (Ideal.subset_span (by simp))

theorem integerCheck : (∃ z : ℚ, 2*z = 1) ∧ ¬(2:ℤ) ∣ 1 ∧ ¬(0:ℤ) ∣ 1 := by
  exact ⟨⟨1/2,by norm_num⟩,by norm_num,by norm_num⟩

theorem moving (tails : Tails) (w : NumericalWork tails) : Intersection68Freeze.Moving tails :=
  R27Intersection68.moving tails w

theorem target (tails : Tails) (w : NumericalWork tails) (post : ConnectedWork tails) :
    Intersection68Freeze.Target tails := R27Intersection68.incidenceWork tails w post

theorem bridge : Intersection68Freeze.Bridge := R27Intersection68.bridge
theorem consumer : Intersection68Freeze.Consumer := R27Intersection68.consumer
theorem selected : Intersection68Freeze.Selected := R27Intersection68.selected

theorem strongest (tails : Tails) (w : NumericalWork tails) (post : ConnectedWork tails)
    (payment : R27Composed67.GeometricInput tails) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual tails) : PolynomialValues.Statement :=
  R27Intersection68.strongest tails w post payment tv planes

theorem strongestSelected (w : NumericalWork R27Transverse67.tails67)
    (post : ConnectedWork R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  R27Intersection68.strongestSelected w post payment tv planes

end R27Intersection68Controls
end
