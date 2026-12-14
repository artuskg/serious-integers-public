import row19_core.Growth

/-! The non-box decoder starts with the popular positions' finite consequences:
a large set of entries, and at most P candidate joint labels for each input pair. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Row19

variable {F ι : Type} [Field F] {A C V : Finset F}

def hits (V C : Finset F) (x : F) := ∑ z ∈ C, reps V C (x*z)

def bad (A C : Finset F) (X : ℝ) :=
  A.filter fun x => (#C : ℝ) * X / 4 < hits (A.erase x) C x

def compatibleBin (A C : Finset F) (ν : F → ι) (z : F) (i : ι) :=
  {w ∈ C | ν w = i ∧ ∃ x ∈ A, ∃ y ∈ A, x*z = y*w}

def Candidates (A C V : Finset F) (ν : F → ι) (P : ℕ) : Prop :=
  ∀ x ∈ A, ∀ z ∈ C, ∃ D : Finset ι, #D ≤ P ∧
    ∀ y ∈ V, ∀ w ∈ C, x*z = y*w → ν w ∈ D

theorem candidates_hits (hv : V ⊆ A) (hz : 0 ∉ C) {ν : F → ι} {P : ℕ} {r : F → ℕ}
    (h : Candidates A C V ν P) (hr : ∀ z ∈ C, ∀ i, #(compatibleBin A C ν z i) ≤ r z)
    (x : F) (hx : x ∈ A) : hits V C x ≤ P * ∑ z ∈ C, r z := by
  rw [mul_sum]
  refine sum_le_sum fun z hz' => ?_
  obtain ⟨D,hd,hw⟩ := h x hx z hz'
  rw [reps_card]
  calc
    _ ≤ #(D.biUnion (compatibleBin A C ν z)) := by
      apply card_le_card_of_injOn Prod.snd
      · intro q hq
        obtain ⟨hm,he⟩ := mem_filter.mp hq
        obtain ⟨hy,hc⟩ := mem_product.mp hm
        exact mem_biUnion.mpr ⟨_,hw _ hy _ hc he.symm,
          mem_filter.mpr ⟨hc,rfl,x,hx,_,hv hy,he.symm⟩⟩
      · intro q hq q' hq' he
        obtain ⟨hm,he₁⟩ := mem_filter.mp hq
        have he₂ := (mem_filter.mp hq').2
        have hn : q.2 ≠ 0 := fun e => hz (e ▸ (mem_product.mp hm).2)
        exact Prod.ext (mul_right_cancel₀ hn (by rw [he₁,he,he₂])) he
    _ ≤ ∑ i ∈ D, #(compatibleBin A C ν z i) := card_biUnion_le
    _ ≤ ∑ _i ∈ D, r z := sum_le_sum fun i _ => hr z hz' i
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hd

theorem sum_hits (V C : Finset F) : ∑ x ∈ V, hits V C x = energy V C := by
  have h := gram_dot V C (fun _ => 1) (fun _ => 1)
  simp only [dotN, gram, one_mul] at h
  rw [sum_comm] at h
  simpa only [hits, energy, reps, sq] using h

theorem swap_hits (V W C : Finset F) : ∑ x ∈ W, hits V C x = ∑ y ∈ V, hits W C y := by
  unfold hits reps liftCount
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm (s := C)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [eq_comm]

theorem hits_mono {S T : Finset F} (hst : S ⊆ T) (C : Finset F) (x : F) :
    hits S C x ≤ hits T C x := by
  unfold hits
  refine sum_le_sum fun z _ => ?_
  rw [reps_card,reps_card]
  exact card_le_card (filter_subset_filter _ (product_subset_product hst (Subset.refl C)))

theorem hits_split (hv : V ⊆ A) (C : Finset F) (x : F) :
    hits A C x = hits (A \ V) C x + hits V C x := by
  unfold hits reps liftCount
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (sum_sdiff hv).symm

theorem decode_product {M : ℕ} (hv : V ⊆ A) (hbig : 3 * #A < 4 * #V)
    (hc : C.Nonempty) (hm : ∀ x ∈ A, hits V C x ≤ M) :
    3 * #A * #C^2 < 4 * #(A*C) * M := by
  have hv' : 0 < #V := by omega
  have hc' := card_pos.mpr hc
  have he : energy V C ≤ #V * M := by
    rw [← sum_hits, ← sum_const_nat (s := V) (m := M) (f := fun _ => M) (fun _ _ => rfl)]
    exact sum_le_sum fun x hx => hm x (hv hx)
  have h : #V * #C^2 ≤ #(A*C) * M := by
    apply Nat.le_of_mul_le_mul_left _ hv'
    calc
      _ = (#V * #C)^2 := by ring
      _ ≤ #(V*C) * energy V C := energy_cs _ _
      _ ≤ #(A*C) * (#V * M) :=
        Nat.mul_le_mul (card_le_card (mul_subset_mul hv (Subset.refl C))) he
      _ = _ := by ring
  exact (Nat.mul_lt_mul_of_pos_right hbig (pow_pos hc' 2)).trans_le (by
    rw [mul_assoc, mul_assoc 4]; exact Nat.mul_le_mul_left _ h)

theorem decode_bad {M : ℕ} {X : ℝ} (hv : V ⊆ A) (hbig : 3 * #A < 4 * #V)
    (hm : ∀ x ∈ A, hits V C x ≤ M) (hM : 0 < M) (hprice : 8 * (M : ℝ) ≤ #C * X) :
    2 * #(bad A C X) < #A := by
  let U := bad A C X ∩ V
  have hu : U ⊆ V := inter_subset_right
  have hcross (x : F) (hx : x ∈ U) : M ≤ hits (A \ V) C x := by
    obtain ⟨hx',hvx⟩ := mem_inter.mp hx
    have he := (mem_filter.mp hx').2
    have hle := hits_mono (erase_subset x A) C x
    rw [hits_split hv C x] at hle
    have he' : 2 * M < hits (A.erase x) C x := by
      have hl : 2 * (M : ℝ) < hits (A.erase x) C x := by linarith
      exact_mod_cast hl
    have := hm x (hv hvx)
    omega
  have bound : #U ≤ #(A \ V) := by
    apply Nat.le_of_mul_le_mul_right _ hM
    calc
      _ = ∑ _x ∈ U, M := by simp
      _ ≤ ∑ x ∈ U, hits (A \ V) C x := sum_le_sum hcross
      _ ≤ ∑ x ∈ V, hits (A \ V) C x := sum_le_sum_of_subset hu
      _ = ∑ x ∈ A \ V, hits V C x := swap_hits _ _ _
      _ ≤ ∑ _x ∈ A \ V, M := sum_le_sum fun x hx => hm x (mem_sdiff.mp hx).1
      _ = _ := by simp
  have sub : bad A C X ⊆ U ∪ (A \ V) := by
    intro x hx
    by_cases h : x ∈ V
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,h⟩)
  have h₁ := (card_le_card sub).trans (card_union_le _ _)
  have h₂ := card_sdiff_add_card_eq_card hv
  omega

/-- (D) in cleared form with M = c r̄ P. The weak price still gives strict conclusions. -/
theorem decoder {ν : F → ι} {P : ℕ} {r : F → ℕ} {X : ℝ} (hc : C.Nonempty) (hz : 0 ∉ C)
    (hv : V ⊆ A) (hbig : 3 * #A < 4 * #V) (h : Candidates A C V ν P)
    (hr : ∀ z ∈ C, ∀ i, #(compatibleBin A C ν z i) ≤ r z)
    (hprice : 8 * ((P * ∑ z ∈ C, r z : ℕ) : ℝ) ≤ #C * X) :
    3 * #A * #C^2 < 4 * #(A*C) * (P * ∑ z ∈ C, r z) ∧ 2 * #(bad A C X) < #A := by
  have hm := candidates_hits hv hz h hr
  have H := decode_product hv hbig hc hm
  exact ⟨H, decode_bad hv hbig hm (Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at H; omega)
    hprice⟩

end Row19
