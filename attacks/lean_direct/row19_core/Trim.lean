import row19_core.Energy

/-! Exact independent pair deletion. Reservations are themselves pairs and cost no extra slots. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Row19
variable {α β γ : Type}

def load (S : Finset α) (f : α → β) (y : β) := #{x ∈ S | f x = y}

def tail (S : Finset α) (f : α → β) (k : ℕ) := ∑ y ∈ S.image f, (load S f y - k)

def Fits (S : Finset α) (f : α → β) (k : ℕ) := ∀ y, load S f y ≤ k

theorem load_mono {R S : Finset α} (hr : R ⊆ S) (f : α → β) (y : β) :
    load R f y ≤ load S f y := card_le_card (filter_subset_filter _ hr)

theorem sum_load {R S : Finset α} (hr : R ⊆ S) (f : α → β) :
    ∑ y ∈ S.image f, load R f y = #R := by
  exact (card_eq_sum_card_fiberwise (f := f) (s := R) (t := S.image f)
    (fun x hx => mem_image_of_mem f (hr hx))).symm

theorem tail_minimal {K S : Finset α} {f : α → β} {k : ℕ} (hs : K ⊆ S)
    (hk : Fits K f k) : tail S f k + #K ≤ #S := by
  rw [← sum_load hs f, ← sum_load (Subset.refl S) f, tail, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have := hk y
  have := load_mono hs f y
  omega

theorem tail_attained {R S : Finset α} {f : α → β} {k : ℕ} (hs : R ⊆ S)
    (hr : Fits R f k) :
    ∃ K, R ⊆ K ∧ K ⊆ S ∧ Fits K f k ∧ tail S f k + #K = #S := by
  have per (y : β) : ∃ u, {x ∈ R | f x = y} ⊆ u ∧ u ⊆ {x ∈ S | f x = y} ∧
      #u = min (load S f y) k :=
    exists_subsuperset_card_eq (filter_subset_filter _ hs)
      (le_min (load_mono hs f y) (hr y)) (min_le_left _ _)
  choose pieces hR hS hcard using per
  let K := S.filter fun x => x ∈ pieces (f x)
  have hk : K ⊆ S := filter_subset _ _
  have size (y : β) : load K f y = min (load S f y) k := by
    have eq : K.filter (fun x => f x = y) = pieces y := by
      ext x
      constructor
      · intro hx
        have he := (mem_filter.mp hx).2
        rw [← he]
        exact (mem_filter.mp (show x ∈ K from (mem_filter.mp hx).1)).2
      · intro hx
        obtain ⟨hsx,he⟩ := mem_filter.mp (hS y hx)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hsx, he.symm ▸ hx⟩,he⟩
    rw [load, eq, hcard]
  refine ⟨K, fun x hx => mem_filter.mpr ⟨hs hx, hR _ (mem_filter.mpr ⟨hx,rfl⟩)⟩, hk,
    fun y => (size y).le.trans (min_le_right _ _), ?_⟩
  rw [← sum_load hk f, ← sum_load (Subset.refl S) f, tail, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [size]; omega

theorem tail_refine (S : Finset α) (f : α → β) (g : β → γ) (k : ℕ) :
    tail S f k ≤ tail S (g ∘ f) k := by
  have hem : Fits ∅ (g ∘ f) k := fun y => by simp [load]
  obtain ⟨K,_,hs,hk,he⟩ := tail_attained (empty_subset S) hem
  have hf : Fits K f k := by
    intro y
    apply le_trans _ (hk (g y))
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, congrArg g he⟩
  exact Nat.le_of_add_le_add_right ((tail_minimal hs hf).trans he.ge)

variable {F : Type} [Field F]

def cell (leaf : F → β) (q : F × F) := (leaf q.2, q.1*q.2)

/-- Each multiplier retains a pair even if different multipliers delete different inputs. -/
theorem trim_iff {A C : Finset F} (ha : A.Nonempty) (hz : 0 ∉ A)
    (leaf : F → β) {k : ℕ} (hk : 1 ≤ k) :
    8 * tail (A ×ˢ C) (cell leaf) k ≤ #A * #C ↔
      ∃ K ⊆ A ×ˢ C, Fits K (cell leaf) k ∧ (∀ z ∈ C, ∃ x, (x,z) ∈ K) ∧
        8 * (#A * #C - #K) ≤ #A * #C := by
  constructor
  · intro h
    obtain ⟨a,hea⟩ := ha
    have hn : a ≠ 0 := fun e => hz (e ▸ hea)
    have hr : ({a} ×ˢ C) ⊆ A ×ˢ C := by
      intro q hq
      simp only [mem_product, mem_singleton] at hq
      exact mem_product.mpr ⟨hq.1.symm ▸ hea,hq.2⟩
    have hf : Fits ({a} ×ˢ C) (cell leaf) k := by
      intro y
      apply le_trans _ hk
      apply card_le_one.mpr
      intro p hp q hq
      simp only [mem_filter, mem_product, mem_singleton] at hp hq
      have he := congrArg Prod.snd (hp.2.trans hq.2.symm)
      simp only [cell, hp.1.1, hq.1.1] at he
      exact Prod.ext (hp.1.1.trans hq.1.1.symm) (mul_left_cancel₀ hn he)
    obtain ⟨K,hrk,hks,hfk,hcard⟩ := tail_attained hr hf
    rw [card_product] at hcard
    refine ⟨K,hks,hfk,fun z hez => ⟨a, hrk (by simp [hez])⟩, ?_⟩
    omega
  · rintro ⟨K,hks,hfk,_,hcard⟩
    have h := tail_minimal hks hfk
    rw [card_product] at h
    omega

theorem tail_energy (A C : Finset F) (k : ℕ) :
    4*k * tail (A ×ˢ C) (fun q => q.1*q.2) k ≤ energy A C := by
  have him : (A ×ˢ C).image (fun q => q.1*q.2) = A*C := by
    ext x; simp [mem_mul]; grind
  rw [tail, him, mul_sum, energy]
  apply sum_le_sum
  intro x _
  rw [reps_card]
  change 4*k * (load (A ×ˢ C) (fun q => q.1*q.2) x - k) ≤
    load (A ×ˢ C) (fun q => q.1*q.2) x ^ 2
  generalize load _ _ _ = r
  by_cases h : k ≤ r
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    nlinarith [sq_nonneg ((k : ℤ) - a)]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

end Row19
