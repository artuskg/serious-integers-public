import R27Line65Targets
import R27Line65

noncomputable section
namespace R27Line65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

namespace Control

theorem goal : Freeze.Exact ↔ Descent := exactReduction
theorem bind (d : Descent) : Freeze.Exact := geometric d
theorem all (d : Descent) : Freeze.Uniform := by
  intro f hn y hy path
  exact uniform y hy path d

theorem linear : Freeze.Legal := by
  unfold Freeze.Legal
  intro f x
  obtain ⟨_,_,_,⟨a⟩,next⟩ := R27Canonical64.linear
  obtain ⟨y,_,_,st,zero,hy,path,old⟩ := next a
  let t := Classical.choice (Trace.history Origin62.legal path)
  refine ⟨y,hy,path,st,zero,old,fun n => ?_⟩
  obtain ⟨r,gt,hr,_⟩ := arbitrarilyLarge y hy t n
  exact ⟨r,gt,hr,(everyLevel f Origin62.legal r).1,laws y hy t r hr⟩

theorem miss : Freeze.Miss := by
  refine ⟨origin_obstruction,2,-2,-1,-1,mem_nonZeroDivisors_iff_ne_zero.mpr (by decide),?_⟩
  decide

theorem overlap :
    ∃ u v t s : ℤ, u ∈ (ℤ)⁰ ∧ v ∈ (ℤ)⁰ ∧ u*t = v ∧ v*s = u ∧ t*s = 1 ∧
      u ≠ v ∧ (u : ZMod 2) = 0 ∧ (v : ZMod 2) = 0 ∧
      s^((2:ℕ)+1-2) * v^((2:ℕ)+1-2) = u^((2:ℕ)+1-2) ∧
      ¬ IsUnit u ∧ ¬ IsUnit v := by
  refine ⟨2,-2,-1,-1,mem_nonZeroDivisors_iff_ne_zero.mpr (by decide),
    mem_nonZeroDivisors_iff_ne_zero.mpr (by decide),?_⟩
  decide

/- The two *actual* saturated charts of (X,Y), on the arc (Z,2Z).
Their common exceptional equation remains a nonunit. The two changes
are different even on the exceptional point. -/
open Polynomial in
theorem reesArc :
    ∃ (A : Subring Kxy) (I : Ideal A) (u v : A) (hu : u ∈ I) (hv : v ∈ I)
      (φ : A →+* ℚ[X]) (g : Rees.C I u →+* ℚ[X]) (l : Rees.C I v →+* ℚ[X]),
      g.comp (Rees.base I u) = φ ∧ l.comp (Rees.base I v) = φ ∧
      φ u = X ∧ φ v = 2*X ∧ ¬ IsUnit (φ u) ∧
      g (Rees.coeff I u v hv) = 2 ∧ 2 * l (Rees.coeff I v u hu) = 1 ∧
      g (Rees.coeff I u v hv) ≠ l (Rees.coeff I v u hu) := by
  let A := inc.range
  let e : BinaryPolynomial ≃+* A :=
    RingEquiv.ofBijective inc.rangeRestrict
      ⟨fun _ _ h => IsFractionRing.injective _ _ (congrArg Subtype.val h),inc.rangeRestrict_surjective⟩
  let u := e (MvPolynomial.X 0)
  let v := e (MvPolynomial.X 1)
  let φ : A →+* ℚ[X] := (MvPolynomial.eval₂Hom (C : ℚ →+* ℚ[X])
    ![X,2*X]).comp e.symm.toRingHom
  have h (i : Fin 2) : φ (e (MvPolynomial.X i)) = ![X,2*X] i := by
    change (MvPolynomial.eval₂Hom (C : ℚ →+* ℚ[X]) ![X,2*X]) (e.symm (e _)) = _
    rw [RingEquiv.symm_apply_apply,MvPolynomial.eval₂Hom_X']
  have a : φ u = X := h 0
  have b : φ v = 2 * X := h 1
  let I := Ideal.span ({u,v} : Set A)
  have hu : u ∈ I := Ideal.subset_span (by simp)
  have hv : v ∈ I := Ideal.subset_span (by simp)
  have nu : u.val ≠ 0 := by
    intro bad
    have t : u = 0 := Subtype.ext bad
    exact X_ne_zero ((a.symm.trans (congrArg φ t)).trans (map_zero _))
  have nv : v.val ≠ 0 := by
    intro bad
    have t : v = 0 := Subtype.ext bad
    exact mul_ne_zero (by norm_num : (2 : ℚ[X]) ≠ 0) X_ne_zero
      ((b.symm.trans (congrArg φ t)).trans (map_zero _))
  have eq : Ideal.span {φ v} = Ideal.span {φ u} := by
    have unit : IsUnit (2 : ℚ[X]) := by
      have z := (show IsUnit (2 : ℚ) by norm_num).map (C : ℚ →+* ℚ[X])
      rw [map_ofNat] at z
      exact z
    rw [b,a,← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr unit,Ideal.top_mul]
  have gen : Ideal.map φ I = Ideal.span {φ u} := by
    rw [show I = Ideal.span ({u,v} : Set A) from rfl,Ideal.map_span,Set.image_insert_eq,
      Set.image_singleton]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro z (rfl|hz)
      · exact Ideal.subset_span (Set.mem_singleton _)
      rw [← eq]
      exact Ideal.subset_span hz
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  have ru : φ u ∈ (ℚ[X])⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (a.symm ▸ X_ne_zero)
  have rv : φ v ∈ (ℚ[X])⁰ := by
    rw [b,mem_nonZeroDivisors_iff_ne_zero]
    exact mul_ne_zero (by norm_num) X_ne_zero
  obtain ⟨g,hg,_⟩ := Rees.lift I u φ hu nu ru gen
  obtain ⟨l,hl,_⟩ := Rees.lift I v φ hv nv rv (gen.trans eq.symm)
  have bad : ¬ IsUnit (φ u) := by
    intro unit
    have z := unit.map (evalRingHom (0 : ℚ))
    rw [a] at z
    simp at z
  have gv : g (Rees.coeff I u v hv) = 2 := by
    apply (mul_cancel_left_mem_nonZeroDivisors ru).mp
    have go (z : A) : g (Rees.base I u z) = φ z := DFunLike.congr_fun hg z
    rw [← go,← map_mul,Rees.clears I u nu v hv,go,go,a,b,mul_comm]
  have inv := Rees.two I u φ hu nu ru v hv nv g l hg hl
  rw [gv] at inv
  refine ⟨A,I,u,v,hu,hv,φ,g,l,hg,hl,a,b,bad,gv,inv,?_⟩
  rw [gv]
  intro hyp
  rw [← hyp] at inv
  norm_num at inv

theorem historyMiss : (∀ r : ℕ, ∃ a : ℕ, a > r) ∧ ¬ ∃ a : ℕ, ∀ r : ℕ, a > r :=
  ⟨fun r => ⟨r+1,Nat.lt_succ_self r⟩,fun ⟨a,h⟩ => (lt_irrefl a) (h a)⟩

theorem consumer : Freeze.Consumer :=
  fun tv => applicationAtLine tv R27Canonical64.further

theorem finalApplication (tv : Row27.TVSpec) (d : Descent) (a : Analysis d)
    (sectors : R27Smooth62.SectorWork target
      (sectorT R27Canonical64.further (endFromData (R27Line65.work d a))))
    (planes : R27Smooth62.PlaneWork target
      (planeT R27Canonical64.further (endFromData (R27Line65.work d a)))) :
    PolynomialValues.Statement := R27Line65.application tv d a sectors planes

end Control
end R27Line65
