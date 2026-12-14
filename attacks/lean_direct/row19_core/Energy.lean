import row19_core.Gram

/-! Full paths dominate restricted Gram paths. The right labels form a single product fibre. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Row19
variable {F : Type} [CommMonoid F]

def RegularOn (A : Finset F) : Prop := ∀ z ∈ A, Function.Injective (fun x => x*z)

def FibreBound (A : Finset F) (p U : ℕ) : Prop :=
  ∀ x : F, #{v ∈ tuples A p | ∏ i, v i = x} ≤ U

def paths (A C : Finset F) (p : ℕ) (z : F) :=
  ∑ u ∈ tuples A p, ∑ v ∈ tuples A p, ∑ w ∈ C,
    if (∏ i, u i)*z = (∏ i, v i)*w then 1 else 0

theorem paths_step (A C : Finset F) (p : ℕ) (z : F) :
    paths A C (p+1) z =
    ∑ a ∈ A, ∑ b ∈ A, ∑ u ∈ tuples A p, ∑ v ∈ tuples A p, ∑ w ∈ C,
      if a*(∏ i, u i)*z = b*(∏ i, v i)*w then 1 else 0 := by
  unfold paths
  simp only [sum_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  exact sum_congr rfl fun _ _ => sum_comm

theorem gram_paths {A C : Finset F} (ha : RegularOn A) (p : ℕ) {z : F} (hz : z ∈ C) :
    (gram A C)^[p] (fun _ => 1) z ≤ paths A C p z := by
  induction p generalizing z with
  | zero =>
    have he : tuples A 0 = {fun i => Fin.elim0 i} := by
      ext f
      rw [mem_singleton, tuples, Fintype.mem_piFinset]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => Fin.elim0 i⟩
    simp [paths, he, hz]
  | succ p ih =>
    rw [Function.iterate_succ_apply', paths_step]
    unfold gram liftCount
    refine sum_le_sum fun a _ => sum_le_sum fun b hb => ?_
    by_cases h : ∃ w ∈ C, b*w = a*z
    · obtain ⟨w,hw,he⟩ := h
      rw [sum_eq_single_of_mem w hw, ite_eq_left he]
      · apply (ih hw).trans
        unfold paths
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun y _ => ?_
        by_cases h' : (∏ i, u i)*w = (∏ i, v i)*y
        · have hh : a*(∏ i, u i)*z = b*(∏ i, v i)*y := by
            calc
              _ = (∏ i, u i)*(a*z) := by ac_rfl
              _ = b*((∏ i, u i)*w) := by rw [← he]; ac_rfl
              _ = _ := by rw [h']; ac_rfl
          rw [ite_eq_left hh, ite_eq_left h']
        · simp [h']
      · intro w' _ hne
        exact ite_eq_right fun eq => hne (ha b hb (by simp only [mul_comm _ b, eq, he]))
    · rw [sum_eq_zero (fun w hw => ite_eq_right (fun e => h ⟨w,hw,e⟩))]
      exact Nat.zero_le _

theorem paths_bound {A C : Finset F} {p U : ℕ} (hc : RegularOn C)
    (hu : FibreBound A p U) (z : F) : paths A C p z ≤ #A^p * (#C*U) := by
  unfold paths
  rw [← card_tuples, ← sum_const_nat (s := tuples A p) (m := #C*U) (f := fun _ => #C*U)
    (fun _ _ => rfl)]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm, ← sum_const_nat (s := C) (m := U) (f := fun _ => U) (fun _ _ => rfl)]
  refine sum_le_sum fun w hw => ?_
  rw [sum_boole, Nat.cast_id]
  by_cases h : ∃ t, (∏ i, u i)*z = t*w
  · obtain ⟨t,ht⟩ := h
    apply le_trans _ (hu t)
    apply card_le_card
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv, hc w hw (he.symm.trans ht)⟩
  · rw [filter_false_of_mem (fun v _ e => h ⟨_,e⟩), card_empty]
    exact Nat.zero_le _

/-- The exact integer-power mixed energy inequality, including the diagonal. -/
theorem energy_pow {A C : Finset F} (ha : RegularOn A) (hc : RegularOn C)
    {p U : ℕ} (hp : 0 < p) (hu : FibreBound A p U) :
    energy A C ^ p ≤ #A ^ p * #C ^ (p+1) * U := by
  apply (energy_moment A C hp).trans
  calc
    _ ≤ #C ^ (p-1) * ∑ _z ∈ C, #A^p * (#C*U) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun z hz => (gram_paths ha p hz).trans (paths_bound hc hu z))
    _ = _ := by
      have hC : #C ^ p = #C ^ (p-1) * #C := by rw [← pow_succ, Nat.sub_add_cancel hp]
      rw [sum_const, smul_eq_mul, pow_succ, hC]
      ring

theorem group_energy_pow {G : Type} [CommGroup G] {A C : Finset G}
    {p U : ℕ} (hp : 0 < p) (hu : FibreBound A p U) :
    energy A C ^ p ≤ #A ^ p * #C ^ (p+1) * U :=
  energy_pow (fun _ _ _ _ e => mul_right_cancel e) (fun _ _ _ _ e => mul_right_cancel e) hp hu

theorem regular_field {K : Type} [Field K] {A : Finset K} (ha : 0 ∉ A) : RegularOn A :=
  fun _ hz _ _ e => mul_right_cancel₀ (fun eq => ha (eq ▸ hz)) e

end Row19
