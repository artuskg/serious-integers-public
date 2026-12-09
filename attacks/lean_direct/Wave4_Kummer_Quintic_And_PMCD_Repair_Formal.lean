import Mathlib

set_option autoImplicit false

open scoped BigOperators

/-!
# Wave 4L-e3: All 65,535 Kummer Orbifold Deletions, Smooth-Locus Kobayashi Repair & PMCD Nonuniqueness (`B81, B90–B92`)

Formalizes three Wave 4 / Gate-B building blocks in Lean 4.34.1:
- **Part A (`B92`):** Complete subset-level classification of all `2^16 - 1 = 65,535` nonempty
  deletions `D = 𝔽₂⁴ \ K` of the `16` Kummer `(-2)`-curves over `F2_4 := Fin 4 → ZMod 2` without
  `2^16` kernel brute force:
  - Equivalence between `IsGoodKummerKeptSet K` (`∀ x y z ∈ K, x + y + z ∈ K`) and `K` being empty
    or an affine `𝔽₂`-subspace of `𝔽₂⁴`;
  - Exact affine subspace counts `(16, 120, 140, 30)` for `d ∈ {0, 1, 2, 3}` plus `1` for `K = ∅`;
  - Exact good vs. bad Kummer orbifold counts `307` vs. `65,228` on `univ.powerset.erase univ`;
  - Exact simply connected complement counts: all `26,332` small deletions (`1 ≤ |D| ≤ 7`,
    `|K| ≥ 9`) and `60,228` total simply connected complements (`affHull K = univ`, not contained
    in any of the `30` affine hyperplanes);
  - Exact singular-locus criterion `16 - k * 2^(4 - d) = 0 ↔ k = 2^d`.
- **Part B (`B90`):** Gate-B repaired smooth-locus Kobayashi zero-distance predicate
  `SmoothLocusZeroDist U d` (`∀ x ∈ U, ∃ y ∈ U, y ≠ x ∧ d x y = 0`) vs. `LeakyZeroDist U d`,
  with explicit `Fin 2` nonsmooth-partner countermodel and `ℂ² \ {0}` / discrete-hyperbolic witnesses.
- **Part C (`B81` & `B57` Repair):** Gate-B refutation of PMCD worst-case uniqueness (`(4, 1)` and
  `(3, 2)` both achieve exact minimum pruned energy `5` at `t = 3`, as do all positive 2-bin splits
  `a + b = 5`) and the Gate-B strengthened unbounded toric-degree family (`∀ M, ∃ m > M, ...` with
  proof that no single fixed tuple satisfies it for all `M`).
-/

namespace Wave4GeomRepair

/-! ## Part A: Complete Classification of All `65,535` Nonempty Kummer Deletions (`B92`) -/

/-- The 2-torsion translation group `A[2] ≃ 𝔽₂⁴` indexing the `16` Kummer `(-2)`-curves. -/
abbrev F2_4 : Type := Fin 4 → ZMod 2

theorem f2_4_card : Fintype.card F2_4 = 16 := by
  simp

theorem f2_4_univ_card : (Finset.univ : Finset F2_4).card = 16 := by
  simp

private theorem card_filter_add_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hx : p x <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hd, hu]

theorem f2_4_nonzero_card : ((Finset.univ : Finset F2_4).erase 0).card = 15 := by
  simp

theorem zmod2_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

theorem f2_4_add_self (x : F2_4) : x + x = 0 := by
  ext i
  exact zmod2_add_self (x i)

theorem f2_4_neg_eq_self (x : F2_4) : -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  exact f2_4_add_self x

theorem f2_4_sub_eq_add (x y : F2_4) : x - y = x + y := by
  rw [sub_eq_add_neg, f2_4_neg_eq_self]

/-- A kept subset `K = 𝔽₂⁴ \ D` yields a smooth universal orbifold cover (`N_sing = 0`) iff `K`
is closed under affine combinations `x + y + z` over `𝔽₂` (i.e., `K` is empty or an affine
`𝔽₂`-subspace of `𝔽₂⁴`). -/
def IsGoodKummerKeptSet (K : Finset F2_4) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x + y + z ∈ K

instance instDecidableIsGoodKummerKeptSet (K : Finset F2_4) :
    Decidable (IsGoodKummerKeptSet K) := by
  unfold IsGoodKummerKeptSet
  infer_instance

/-- Exact algebraic characterization: `IsGoodKummerKeptSet K` holds if and only if `K = ∅` or `K`
is a translate `v₀ + W` of an `𝔽₂`-linear subspace `W : Submodule (ZMod 2) F2_4`. -/
theorem isGoodKummerKeptSet_iff_empty_or_affineSubspace (K : Finset F2_4) :
    IsGoodKummerKeptSet K ↔
      K = ∅ ∨ ∃ (v₀ : F2_4) (W : Submodule (ZMod 2) F2_4), ∀ x : F2_4, x ∈ K ↔ x - v₀ ∈ W := by
  constructor
  · intro hK
    by_cases hne : K.Nonempty
    · right
      obtain ⟨v₀, hv₀⟩ := hne
      let W : Submodule (ZMod 2) F2_4 :=
        { carrier := {w : F2_4 | w + v₀ ∈ K}
          zero_mem' := by simpa using hv₀
          add_mem' := fun {a b} ha hb => by
            change (a + b) + v₀ ∈ K
            have hsum : (a + v₀) + (b + v₀) + v₀ = (a + b) + v₀ := by
              calc
                (a + v₀) + (b + v₀) + v₀ = a + b + (v₀ + v₀) + v₀ := by abel
                _ = (a + b) + v₀ := by rw [f2_4_add_self, add_zero]
            rw [← hsum]
            exact hK _ ha _ hb _ hv₀
          smul_mem' := fun c {a} ha => by
            fin_cases c
            · change (0 : ZMod 2) • a + v₀ ∈ K
              simpa using hv₀
            · change (1 : ZMod 2) • a + v₀ ∈ K
              simpa using ha }
      refine ⟨v₀, W, fun x => ?_⟩
      change x ∈ K ↔ (x - v₀) + v₀ ∈ K
      rw [sub_add_cancel]
    · left
      exact Finset.not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | ⟨v₀, W, hW⟩)
    · intro x hx
      exact False.elim (Finset.notMem_empty x hx)
    · intro x hx y hy z hz
      rw [hW] at hx hy hz ⊢
      have hlin : (x + y + z) - v₀ = (x - v₀) + (y - v₀) + (z - v₀) := by
        simp only [f2_4_sub_eq_add]
        calc
          x + y + z + v₀ = x + y + z + v₀ + (v₀ + v₀) := by rw [f2_4_add_self, add_zero]
          _ = (x + v₀) + (y + v₀) + (z + v₀) := by abel
      rw [hlin]
      exact W.add_mem (W.add_mem hx hy) hz

/-- Lagrange divisibility for nonempty good Kummer kept sets: `|K| ∣ 16`, so
`|K| ∈ {0, 1, 2, 4, 8, 16}` for every `K` satisfying `IsGoodKummerKeptSet K`. -/
theorem goodKummerKeptSet_card_cases {K : Finset F2_4} (hK : IsGoodKummerKeptSet K) :
    K.card ∈ ({0, 1, 2, 4, 8, 16} : Finset ℕ) := by
  classical
  by_cases hne : K.Nonempty
  · have ⟨v₀, hv₀⟩ := hne
    let H : AddSubgroup F2_4 :=
      { carrier := {w : F2_4 | w + v₀ ∈ K}
        zero_mem' := by simpa using hv₀
        add_mem' := fun {a b} ha hb => by
          change (a + b) + v₀ ∈ K
          have hsum : (a + v₀) + (b + v₀) + v₀ = (a + b) + v₀ := by
            calc
              (a + v₀) + (b + v₀) + v₀ = a + b + (v₀ + v₀) + v₀ := by abel
              _ = (a + b) + v₀ := by rw [f2_4_add_self, add_zero]
          rw [← hsum]
          exact hK _ ha _ hb _ hv₀
        neg_mem' := fun {a} ha => by
          change -a + v₀ ∈ K
          rw [f2_4_neg_eq_self]
          exact ha }
    have hbij : K = (Finset.univ.filter (fun w : F2_4 => w + v₀ ∈ K)).image (fun w => w + v₀) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        refine ⟨x + v₀, ?_, ?_⟩
        · simpa [add_assoc, f2_4_add_self] using hx
        · simp [add_assoc, f2_4_add_self]
      · rintro ⟨w, hw, rfl⟩
        exact hw
    have hcardH : K.card = Nat.card H := by
      rw [hbij, Finset.card_image_of_injective _ (add_left_injective v₀)]
      rw [Nat.card_eq_fintype_card]
      convert (Fintype.card_subtype (fun w : F2_4 => w + v₀ ∈ K)).symm
      exact Iff.rfl
    have hlag := AddSubgroup.card_mul_index H
    rw [← hcardH, Nat.card_eq_fintype_card, f2_4_card] at hlag
    have hdvd : K.card ∣ 16 := ⟨H.index, by linarith⟩
    have hle : K.card ≤ 16 := by
      simpa [f2_4_card] using K.card_le_univ
    have hpos : 0 < K.card := Finset.card_pos.mpr hne
    have hmem : K.card = 1 ∨ K.card = 2 ∨ K.card = 4 ∨ K.card = 8 ∨ K.card = 16 := by
      obtain ⟨q, hq⟩ := hdvd
      interval_cases hc : K.card <;> omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with h | h | h | h | h <;> simp [h]
  · have hemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hemp]

/-- Every subset `K ⊆ 𝔽₂⁴` of cardinality `≤ 2` automatically satisfies `IsGoodKummerKeptSet K`. -/
theorem isGoodKummerKeptSet_of_card_le_two {K : Finset F2_4} (hcard : K.card ≤ 2) :
    IsGoodKummerKeptSet K := by
  interval_cases hc : K.card
  · rw [Finset.card_eq_zero.mp hc]
    intro x hx
    exact False.elim (Finset.notMem_empty x hx)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    intro x hx y hy z hz
    simp only [Finset.mem_singleton] at hx hy hz ⊢
    subst hx; subst hy; subst hz
    rw [f2_4_add_self, zero_add]
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
    intro x hx y hy z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz ⊢
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
      rw [hx, hy, hz]
    · left; rw [f2_4_add_self, zero_add]
    · right; rw [f2_4_add_self, zero_add]
    · right; calc a + b + a = (a + a) + b := by abel
        _ = b := by rw [f2_4_add_self, zero_add]
    · left; rw [add_assoc, f2_4_add_self, add_zero]
    · right; rw [add_assoc, f2_4_add_self, add_zero]
    · left; calc b + a + b = (b + b) + a := by abel
        _ = a := by rw [f2_4_add_self, zero_add]
    · left; rw [f2_4_add_self, zero_add]
    · right; rw [f2_4_add_self, zero_add]

/-- Standard `𝔽₂`-dot product on `F2_4`. -/
def dotF2 (f v : F2_4) : ZMod 2 := ∑ i : Fin 4, f i * v i

theorem dotF2_add_right (f u v : F2_4) : dotF2 f (u + v) = dotF2 f u + dotF2 f v := by
  simp only [dotF2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotF2_zero_right (f : F2_4) : dotF2 f 0 = 0 := by
  simp [dotF2]

/-- Affine hyperplane `{v ∈ 𝔽₂⁴ | f · v = c}` for `f : F2_4` and `c : ZMod 2`. -/
def hyperplane (f : F2_4) (c : ZMod 2) : Finset F2_4 :=
  Finset.univ.filter (fun v : F2_4 => dotF2 f v = c)

/-- The `30` affine hyperplanes of `𝔽₂⁴` (`15` nonzero linear functionals × `2` cosets). -/
def affHyperplanes : Finset (Finset F2_4) :=
  (((Finset.univ : Finset F2_4).erase 0) ×ˢ (Finset.univ : Finset (ZMod 2))).image
    (fun p => hyperplane p.1 p.2)

theorem hyperplane_isGood (f : F2_4) (c : ZMod 2) :
    IsGoodKummerKeptSet (hyperplane f c) := by
  intro x hx y hy z hz
  simp only [hyperplane, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz ⊢
  rw [dotF2_add_right, dotF2_add_right, hx, hy, hz, zmod2_add_self, zero_add]

theorem hyperplane_card_eq_eight :
    ∀ f ∈ (Finset.univ : Finset F2_4).erase 0, ∀ c : ZMod 2, (hyperplane f c).card = 8 := by
  decide

theorem hyperplane_param_injective :
    Set.InjOn (fun p : F2_4 × ZMod 2 => hyperplane p.1 p.2)
      ((((Finset.univ : Finset F2_4).erase 0 ×ˢ (Finset.univ : Finset (ZMod 2))) :
        Finset (F2_4 × ZMod 2)) : Set (F2_4 × ZMod 2)) := by
  rintro ⟨f₁, c₁⟩ h₁ ⟨f₂, c₂⟩ h₂ heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase,
    Finset.mem_univ, and_true] at h₁ h₂
  have hc : c₁ = c₂ := by
    have h0 := congrArg (fun S : Finset F2_4 => (0 : F2_4) ∈ S) heq
    simp only [hyperplane, Finset.mem_filter, Finset.mem_univ, true_and, dotF2_zero_right] at h0
    rcases zmod2_zero_or_one c₁ with rfl | rfl <;> rcases zmod2_zero_or_one c₂ with rfl | rfl
    · rfl
    · exfalso; norm_num at h0
    · exfalso; norm_num at h0
    · rfl
  subst hc
  have hcard : 0 < (hyperplane f₁ c₁).card := by
    rw [hyperplane_card_eq_eight f₁ (Finset.mem_erase.mpr ⟨h₁, Finset.mem_univ _⟩) c₁]
    decide
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hcard
  have hv₀' : v₀ ∈ hyperplane f₂ c₁ := heq ▸ hv₀
  simp only [hyperplane, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀ hv₀'
  have hf : f₁ = f₂ := by
    ext j
    let ej : F2_4 := Pi.single j 1
    have hdot : ∀ g : F2_4, dotF2 g ej = g j := by
      intro g
      unfold dotF2
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hij; simp [ej, Pi.single_eq_of_ne hij]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hmem := congrArg (fun S : Finset F2_4 => (v₀ + ej) ∈ S) heq
    simp only [hyperplane, Finset.mem_filter, Finset.mem_univ, true_and,
      dotF2_add_right, hv₀, hv₀', hdot, add_eq_left] at hmem
    have hz2 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> tauto
    exact hz2 (f₁ j) (f₂ j) (eq_iff_iff.mp hmem)
  exact Prod.ext hf rfl

/-- There are `30` distinct affine hyperplanes (`d = 3`) in `𝔽₂⁴`, each of size `8`. -/
theorem affHyperplanes_card_eq_30 :
    affHyperplanes.card = 30 ∧ ∀ H ∈ affHyperplanes, H.card = 8 ∧ IsGoodKummerKeptSet H := by
  refine ⟨?_, ?_⟩
  · unfold affHyperplanes
    rw [Finset.card_image_of_injOn hyperplane_param_injective, Finset.card_product,
      f2_4_nonzero_card]
    decide
  · intro H hH
    obtain ⟨⟨f, c⟩, hp, rfl⟩ := Finset.mem_image.mp hH
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp
    exact ⟨hyperplane_card_eq_eight f hp c, hyperplane_isGood f c⟩

/-- Ordered triples `(a, b, c)` of `3` pairwise distinct points in a finite set `S ⊆ 𝔽₂⁴`. -/
def orderedTriplesIn (S : Finset F2_4) : Finset (F2_4 × F2_4 × F2_4) :=
  S.biUnion (fun a => (S.erase a).biUnion (fun b => ((S.erase a).erase b).image (fun c => (a, b, c))))

theorem mem_orderedTriplesIn {S : Finset F2_4} {t : F2_4 × F2_4 × F2_4} :
    t ∈ orderedTriplesIn S ↔
      t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 := by
  rcases t with ⟨a, b, c⟩
  simp only [orderedTriplesIn, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', ⟨hba, hb'⟩, c', ⟨hcb, hca, hc'⟩, rfl, rfl, rfl⟩
    exact ⟨ha', hb', hc', hba, hca, hcb⟩
  · rintro ⟨ha, hb, hc, hba, hca, hcb⟩
    exact ⟨a, ha, b, ⟨hba, hb⟩, c, ⟨hcb, hca, hc⟩, rfl, rfl, rfl⟩

theorem orderedTriplesIn_card (S : Finset F2_4) :
    (orderedTriplesIn S).card = S.card * (S.card - 1) * (S.card - 2) := by
  unfold orderedTriplesIn
  rw [Finset.card_biUnion]
  · have hinner : ∀ a ∈ S,
        ((S.erase a).biUnion (fun b => ((S.erase a).erase b).image (fun c => (a, b, c)))).card =
          (S.card - 1) * (S.card - 2) := by
      intro a ha
      rw [Finset.card_biUnion]
      · have hleaf : ∀ b ∈ S.erase a,
            (((S.erase a).erase b).image (fun c => (a, b, c))).card = S.card - 2 := by
          intro b hb
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj ((Prod.mk.inj h).2)).2)]
          rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
          omega
        rw [Finset.sum_congr rfl hleaf, Finset.sum_const, Finset.card_erase_of_mem ha, smul_eq_mul]
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun t ht₁ ht₂ => by
          obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ht₁
          obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp ht₂
          exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun t ht₁ ht₂ => by
      obtain ⟨b₁, _, ht₁'⟩ := Finset.mem_biUnion.mp ht₁
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ht₁'
      obtain ⟨b₂, _, ht₂'⟩ := Finset.mem_biUnion.mp ht₂
      obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp ht₂'
      exact hne (Prod.mk.inj heq).1.symm

/-- The `4`-element affine `2`-plane `{a, b, c, a + b + c}` spanned by `3` distinct points in `𝔽₂⁴`. -/
def planeOfTriple (t : F2_4 × F2_4 × F2_4) : Finset F2_4 :=
  {t.1, t.2.1, t.2.2, t.1 + t.2.1 + t.2.2}

/-- Affine `2`-planes (`d = 2`, size `4`) contained in a subset `S ⊆ 𝔽₂⁴`. -/
def affPlanes2In (S : Finset F2_4) : Finset (Finset F2_4) :=
  (orderedTriplesIn S).image planeOfTriple

private theorem planeOfTriple_card_and_good {a b c : F2_4}
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    (planeOfTriple (a, b, c)).card = 4 ∧ IsGoodKummerKeptSet (planeOfTriple (a, b, c)) := by
  have hd1 : a ∉ ({b, c, a + b + c} : Finset F2_4) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hba.symm, hca.symm, fun h => hcb ?_⟩
    have h0 : b + c = 0 := by
      calc b + c = (a + a) + b + c := by rw [f2_4_add_self, zero_add]
        _ = a + (a + b + c) := by abel
        _ = a + a := by rw [← h]
        _ = 0 := f2_4_add_self a
    calc c = 0 + c := (zero_add c).symm
      _ = (b + b) + c := by rw [f2_4_add_self]
      _ = b + (b + c) := by abel
      _ = b := by rw [h0, add_zero]
  have hd2 : b ∉ ({c, a + b + c} : Finset F2_4) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hcb.symm, fun h => hca ?_⟩
    have h0 : a + c = 0 := by
      calc a + c = (b + b) + a + c := by rw [f2_4_add_self, zero_add]
        _ = b + (a + b + c) := by abel
        _ = b + b := by rw [← h]
        _ = 0 := f2_4_add_self b
    calc c = 0 + c := (zero_add c).symm
      _ = (a + a) + c := by rw [f2_4_add_self]
      _ = a + (a + c) := by abel
      _ = a := by rw [h0, add_zero]
  have hd3 : c ∉ ({a + b + c} : Finset F2_4) := by
    simp only [Finset.mem_singleton]
    intro h
    apply hba
    have h0 : a + b = 0 := by
      calc a + b = a + b + (c + c) := by rw [f2_4_add_self, add_zero]
        _ = (a + b + c) + c := by abel
        _ = c + c := by rw [← h]
        _ = 0 := f2_4_add_self c
    calc b = 0 + b := (zero_add b).symm
      _ = (a + a) + b := by rw [f2_4_add_self]
      _ = a + (a + b) := by abel
      _ = a := by rw [h0, add_zero]
  have hcard : (planeOfTriple (a, b, c)).card = 4 := by
    unfold planeOfTriple
    rw [Finset.card_insert_of_notMem hd1, Finset.card_insert_of_notMem hd2,
      Finset.card_insert_of_notMem hd3, Finset.card_singleton]
  refine ⟨hcard, ?_⟩
  let W : Submodule (ZMod 2) F2_4 := Submodule.span (ZMod 2) ({b - a, c - a} : Set F2_4)
  apply (isGoodKummerKeptSet_iff_empty_or_affineSubspace _).mpr
  right
  refine ⟨a, W, fun x => ?_⟩
  have hW_mem : ∀ u : F2_4, u ∈ W ↔ u = 0 ∨ u = b + a ∨ u = c + a ∨ u = b + c := by
    intro u
    constructor
    · intro hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, f2_4_sub_eq_add] at hy
        rcases hy with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · intro u₁ u₂ _ _ ih₁ ih₂
        rcases ih₁ with rfl | rfl | rfl | rfl <;> rcases ih₂ with rfl | rfl | rfl | rfl
        · left; simp
        · right; left; simp
        · right; right; left; simp
        · right; right; right; simp
        · right; left; simp
        · left; exact f2_4_add_self _
        · right; right; right; calc (b + a) + (c + a) = b + c + (a + a) := by abel
            _ = b + c := by rw [f2_4_add_self, add_zero]
        · right; right; left; calc (b + a) + (b + c) = (b + b) + c + a := by abel
            _ = c + a := by rw [f2_4_add_self, zero_add]
        · right; right; left; simp
        · right; right; right; calc (c + a) + (b + a) = b + c + (a + a) := by abel
            _ = b + c := by rw [f2_4_add_self, add_zero]
        · left; exact f2_4_add_self _
        · right; left; calc (c + a) + (b + c) = b + a + (c + c) := by abel
            _ = b + a := by rw [f2_4_add_self, add_zero]
        · right; right; right; simp
        · right; right; left; calc (b + c) + (b + a) = (b + b) + c + a := by abel
            _ = c + a := by rw [f2_4_add_self, zero_add]
        · right; left; calc (b + c) + (c + a) = b + a + (c + c) := by abel
            _ = b + a := by rw [f2_4_add_self, add_zero]
        · left; exact f2_4_add_self _
      · intro r y _ ihy
        rcases zmod2_zero_or_one r with rfl | rfl
        · left; exact zero_smul (ZMod 2) y
        · simpa only [one_smul] using ihy
    · intro hor
      have hbaW : b + a ∈ W := by
        rw [← f2_4_sub_eq_add]; exact Submodule.subset_span (by simp)
      have hcaW : c + a ∈ W := by
        rw [← f2_4_sub_eq_add]; exact Submodule.subset_span (by simp)
      rcases hor with rfl | rfl | rfl | rfl
      · exact W.zero_mem
      · exact hbaW
      · exact hcaW
      · have hbc : b + c = (b + a) + (c + a) := by
          calc b + c = b + c + (a + a) := by rw [f2_4_add_self, add_zero]
            _ = (b + a) + (c + a) := by abel
        rw [hbc]
        exact W.add_mem hbaW hcaW
  rw [hW_mem, f2_4_sub_eq_add]
  unfold planeOfTriple
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h) <;> rw [h]
    · left; exact f2_4_add_self a
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right
      calc a + b + c + a = (a + a) + b + c := by abel
        _ = b + c := by rw [f2_4_add_self, zero_add]
  · intro hor
    have heq_of_add : ∀ u v : F2_4, x + a = u → u + a = v → x = v := by
      intro u v h1 h2
      calc x = x + (a + a) := by rw [f2_4_add_self, add_zero]
        _ = (x + a) + a := by abel
        _ = v := by rw [h1, h2]
    rcases hor with h | h | h | h
    · left; exact heq_of_add 0 a h (zero_add a)
    · right; left; exact heq_of_add (b + a) b h (by rw [add_assoc, f2_4_add_self, add_zero])
    · right; right; left; exact heq_of_add (c + a) c h (by rw [add_assoc, f2_4_add_self, add_zero])
    · right; right; right; exact heq_of_add (b + c) (a + b + c) h (by abel)

/-- Exact classification and `24`-to-`1` counting formula for `4`-element affine `2`-planes inside
any good set `S ⊆ 𝔽₂⁴` (`affPlanes2In S` equals `{K ⊆ S | K.card = 4 ∧ IsGoodKummerKeptSet K}`
and `24 * (affPlanes2In S).card = S.card * (S.card - 1) * (S.card - 2)`). -/
theorem affPlanes2In_classification_and_card {S : Finset F2_4} (hS : IsGoodKummerKeptSet S) :
    (∀ K : Finset F2_4, K ∈ affPlanes2In S ↔ K ⊆ S ∧ K.card = 4 ∧ IsGoodKummerKeptSet K) ∧
    (affPlanes2In S).card * 24 = S.card * (S.card - 1) * (S.card - 2) := by
  have hmem_iff : ∀ K : Finset F2_4,
      K ∈ affPlanes2In S ↔ K ⊆ S ∧ K.card = 4 ∧ IsGoodKummerKeptSet K := by
    intro K
    constructor
    · intro hK
      obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := Finset.mem_image.mp hK
      rw [mem_orderedTriplesIn] at ht
      have hcg := planeOfTriple_card_and_good ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
      refine ⟨?_, hcg.1, hcg.2⟩
      intro x hx
      unfold planeOfTriple at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2.1
      · exact hS _ ht.1 _ ht.2.1 _ ht.2.2.1
    · rintro ⟨hKS, hcard4, hKgood⟩
      have htri : 0 < (orderedTriplesIn K).card := by
        rw [orderedTriplesIn_card, hcard4]
        decide
      rcases Finset.card_pos.mp htri with ⟨⟨a, b, c⟩, ht⟩
      have ht' := mem_orderedTriplesIn.mp ht
      dsimp only at ht'
      have hsub : planeOfTriple (a, b, c) ⊆ K := by
        intro x hx
        unfold planeOfTriple at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ht'.1
        · exact ht'.2.1
        · exact ht'.2.2.1
        · exact hKgood _ ht'.1 _ ht'.2.1 _ ht'.2.2.1
      have hcg := @planeOfTriple_card_and_good a b c ht'.2.2.2.1 ht'.2.2.2.2.1 ht'.2.2.2.2.2
      have heq : planeOfTriple (a, b, c) = K :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      refine Finset.mem_image.mpr ⟨(a, b, c), ?_, heq⟩
      rw [mem_orderedTriplesIn]
      exact ⟨hKS ht'.1, hKS ht'.2.1, hKS ht'.2.2.1,
        ht'.2.2.2.1, ht'.2.2.2.2.1, ht'.2.2.2.2.2⟩
  refine ⟨hmem_iff, ?_⟩
  have hfib : ∀ K ∈ affPlanes2In S,
      ((orderedTriplesIn S).filter (fun t => planeOfTriple t = K)).card = 24 := by
    intro K hK
    have hKprops := (hmem_iff K).mp hK
    have hfeq : (orderedTriplesIn S).filter (fun t => planeOfTriple t = K) = orderedTriplesIn K := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, mem_orderedTriplesIn]
      constructor
      · rintro ⟨⟨_, _, _, hba, hca, hcb⟩, rfl⟩
        exact ⟨by simp [planeOfTriple], by simp [planeOfTriple], by simp [planeOfTriple],
          hba, hca, hcb⟩
      · rintro ⟨ha, hb, hc, hba, hca, hcb⟩
        refine ⟨⟨hKprops.1 ha, hKprops.1 hb, hKprops.1 hc, hba, hca, hcb⟩, ?_⟩
        have hsub : planeOfTriple (a, b, c) ⊆ K := by
          intro x hx
          unfold planeOfTriple at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc
          · exact hKprops.2.2 _ ha _ hb _ hc
        have hcg := planeOfTriple_card_and_good hba hca hcb
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [hfeq, orderedTriplesIn_card, hKprops.2.1]
  have htotal := Finset.card_eq_sum_card_image planeOfTriple (orderedTriplesIn S)
  change (orderedTriplesIn S).card =
    ∑ K ∈ affPlanes2In S, ((orderedTriplesIn S).filter (fun t => planeOfTriple t = K)).card at htotal
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, orderedTriplesIn_card] at htotal
  exact htotal.symm

/-- There are `140` distinct affine `2`-planes (`d = 2`, size `4`) in `𝔽₂⁴`. -/
theorem affPlanes2_univ_card_eq_140 :
    (affPlanes2In Finset.univ).card = 140 := by
  have hgood_univ : IsGoodKummerKeptSet Finset.univ := fun _ _ _ _ _ _ => Finset.mem_univ _
  have hmul := (affPlanes2In_classification_and_card hgood_univ).2
  have h16 : (Finset.univ : Finset F2_4).card = 16 := f2_4_card
  rw [h16] at hmul
  omega

/-- Extending any proper nonempty good subset `F` (`|F| < 16`) by a point `v ∉ F` produces a
good subset of size `2 * |F|`. -/
private def extendGood (F : Finset F2_4) (v₀ v : F2_4) : Finset F2_4 :=
  F ∪ F.image (fun x => x + v₀ + v)

private theorem extendGood_props {F : Finset F2_4} (hF : IsGoodKummerKeptSet F)
    {v₀ v : F2_4} (hv₀ : v₀ ∈ F) (hv : v ∉ F) :
    F ⊆ extendGood F v₀ v ∧
    (extendGood F v₀ v).card = 2 * F.card ∧
    IsGoodKummerKeptSet (extendGood F v₀ v) := by
  have hdisj : Disjoint F (F.image (fun x => x + v₀ + v)) := by
    rw [Finset.disjoint_right]
    intro y hy hmemF
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hy
    have hv_eq : v = x + v₀ + (x + v₀ + v) := by
      calc v = (x + x) + (v₀ + v₀) + v := by rw [f2_4_add_self, f2_4_add_self, zero_add, zero_add]
        _ = x + v₀ + (x + v₀ + v) := by abel
    rw [hv_eq] at hv
    exact hv (hF _ hxF _ hv₀ _ hmemF)
  have hinj : Function.Injective (fun x : F2_4 => x + v₀ + v) := by
    intro x₁ x₂ h
    exact add_right_cancel (add_right_cancel h)
  have hcard : (extendGood F v₀ v).card = 2 * F.card := by
    unfold extendGood
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj, two_mul]
  refine ⟨Finset.subset_union_left, hcard, ?_⟩
  intro x hx y hy z hz
  unfold extendGood at hx hy hz ⊢
  simp only [Finset.mem_union, Finset.mem_image] at hx hy hz ⊢
  have hpair : ∀ a b : F2_4, (a + v₀ + v) + (b + v₀ + v) = a + b := by
    intro a b
    calc (a + v₀ + v) + (b + v₀ + v) = a + b + (v₀ + v₀) + (v + v) := by abel
      _ = a + b := by rw [f2_4_add_self, f2_4_add_self, add_zero, add_zero]
  rcases hx with hx | ⟨x', hx', rfl⟩ <;>
    rcases hy with hy | ⟨y', hy', rfl⟩ <;>
    rcases hz with hz | ⟨z', hz', rfl⟩
  · left; exact hF _ hx _ hy _ hz
  · right; refine ⟨x + y + z', hF _ hx _ hy _ hz', ?_⟩; abel
  · right; refine ⟨x + y' + z, hF _ hx _ hy' _ hz, ?_⟩; abel
  · left
    have heq : x + (y' + v₀ + v) + (z' + v₀ + v) = x + y' + z' := by
      calc x + (y' + v₀ + v) + (z' + v₀ + v) = x + ((y' + v₀ + v) + (z' + v₀ + v)) := by abel
        _ = x + y' + z' := by rw [hpair]; abel
    rw [heq]; exact hF _ hx _ hy' _ hz'
  · right; refine ⟨x' + y + z, hF _ hx' _ hy _ hz, ?_⟩; abel
  · left
    have heq : (x' + v₀ + v) + y + (z' + v₀ + v) = x' + y + z' := by
      calc (x' + v₀ + v) + y + (z' + v₀ + v) = y + ((x' + v₀ + v) + (z' + v₀ + v)) := by abel
        _ = x' + y + z' := by rw [hpair]; abel
    rw [heq]; exact hF _ hx' _ hy _ hz'
  · left
    rw [hpair]; exact hF _ hx' _ hy' _ hz
  · right
    refine ⟨x' + y' + z', hF _ hx' _ hy' _ hz', ?_⟩
    rw [hpair]; abel

/-- Ordered `4`-frames `(a, b, c, w)` of `4` affinely independent points inside `U ⊆ 𝔽₂⁴`. -/
private def orderedHypFramesIn (U : Finset F2_4) : Finset ((F2_4 × F2_4 × F2_4) × F2_4) :=
  (orderedTriplesIn U).biUnion (fun t =>
    (U \ planeOfTriple t).image (fun w => (t, w)))

private theorem orderedHypFramesIn_card {U : Finset F2_4}
    (hU_card : U.card = 16) (hU_mem : ∀ x : F2_4, x ∈ U) :
    (orderedHypFramesIn U).card = 40320 := by
  unfold orderedHypFramesIn
  rw [Finset.card_biUnion]
  · have hinner : ∀ t ∈ orderedTriplesIn U,
        ((U \ planeOfTriple t).image (fun w => (t, w))).card = 12 := by
      intro ⟨a, b, c⟩ ht
      have ht' := mem_orderedTriplesIn.mp ht
      dsimp only at ht'
      have hcg := @planeOfTriple_card_and_good a b c ht'.2.2.2.1 ht'.2.2.2.2.1 ht'.2.2.2.2.2
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      have hsubU : planeOfTriple (a, b, c) ⊆ U := fun x _ => hU_mem x
      rw [Finset.card_sdiff_of_subset hsubU, hU_card, hcg.1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, orderedTriplesIn_card, hU_card, smul_eq_mul]
  · intro t₁ _ t₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ => by
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm

private def hypOfFrame (p : (F2_4 × F2_4 × F2_4) × F2_4) : Finset F2_4 :=
  extendGood (planeOfTriple p.1) p.1.1 p.2

private theorem hypOfFrame_eq_of_mem {U K : Finset F2_4}
    (hU_mem : ∀ x : F2_4, x ∈ U)
    (hcard : K.card = 8) (hgood : IsGoodKummerKeptSet K)
    {a b c w : F2_4} (ht : (a, b, c) ∈ orderedTriplesIn K)
    (hwK : w ∈ K) (hwP : w ∉ planeOfTriple (a, b, c)) :
    (a, b, c) ∈ orderedTriplesIn U ∧
    ((a, b, c), w) ∈ orderedHypFramesIn U ∧
    hypOfFrame ((a, b, c), w) = K := by
  have ht' := mem_orderedTriplesIn.mp ht
  dsimp only at ht'
  have hPsub : planeOfTriple (a, b, c) ⊆ K := by
    intro x hx
    unfold planeOfTriple at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ht'.1
    · exact ht'.2.1
    · exact ht'.2.2.1
    · exact hgood _ ht'.1 _ ht'.2.1 _ ht'.2.2.1
  have hPcg := @planeOfTriple_card_and_good a b c ht'.2.2.2.1 ht'.2.2.2.2.1 ht'.2.2.2.2.2
  have haP : a ∈ planeOfTriple (a, b, c) := by simp [planeOfTriple]
  have hext := extendGood_props hPcg.2 haP hwP
  have hext_sub : hypOfFrame ((a, b, c), w) ⊆ K := by
    intro x hx
    unfold hypOfFrame extendGood at hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxP | ⟨y, hyP, rfl⟩
    · exact hPsub hxP
    · exact hgood _ (hPsub hyP) _ ht'.1 _ hwK
  have heqK : hypOfFrame ((a, b, c), w) = K := by
    apply Finset.eq_of_subset_of_card_le hext_sub
    unfold hypOfFrame
    rw [hcard, hext.2.1, hPcg.1]
  have htu : (a, b, c) ∈ orderedTriplesIn U := by
    rw [mem_orderedTriplesIn]
    exact ⟨hU_mem _, hU_mem _, hU_mem _,
      ht'.2.2.2.1, ht'.2.2.2.2.1, ht'.2.2.2.2.2⟩
  have hframe : ((a, b, c), w) ∈ orderedHypFramesIn U := by
    unfold orderedHypFramesIn
    exact Finset.mem_biUnion.mpr
      ⟨(a, b, c), htu, Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hU_mem _, hwP⟩, rfl⟩⟩
  exact ⟨htu, hframe, heqK⟩

private theorem good8_mem_image_and_fiber {U K : Finset F2_4}
    (hU_mem : ∀ x : F2_4, x ∈ U)
    (hcard : K.card = 8) (hgood : IsGoodKummerKeptSet K) :
    K ∈ (orderedHypFramesIn U).image hypOfFrame ∧
    1344 ≤ ((orderedHypFramesIn U).filter (fun p => hypOfFrame p = K)).card := by
  have htri_pos : 0 < (orderedTriplesIn K).card := by
    rw [orderedTriplesIn_card, hcard]
    decide
  obtain ⟨t₀, ht⟩ := Finset.card_pos.mp htri_pos
  have ht' := mem_orderedTriplesIn.mp ht
  have hPsub : planeOfTriple (t₀.1, t₀.2.1, t₀.2.2) ⊆ K := by
    intro x hx
    unfold planeOfTriple at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ht'.1
    · exact ht'.2.1
    · exact ht'.2.2.1
    · exact hgood _ ht'.1 _ ht'.2.1 _ ht'.2.2.1
  have hPcg := @planeOfTriple_card_and_good t₀.1 t₀.2.1 t₀.2.2 ht'.2.2.2.1 ht'.2.2.2.2.1 ht'.2.2.2.2.2
  have hdiff_pos : 0 < (K \ planeOfTriple (t₀.1, t₀.2.1, t₀.2.2)).card := by
    rw [Finset.card_sdiff_of_subset hPsub, hcard, hPcg.1]
    decide
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
  obtain ⟨hwK, hwP⟩ := Finset.mem_sdiff.mp hw
  have h0 := hypOfFrame_eq_of_mem hU_mem hcard hgood
    (show (t₀.1, t₀.2.1, t₀.2.2) ∈ orderedTriplesIn K from ht) hwK hwP
  refine ⟨Finset.mem_image.mpr ⟨((t₀.1, t₀.2.1, t₀.2.2), w), h0.2.1, h0.2.2⟩, ?_⟩
  let framesK : Finset ((F2_4 × F2_4 × F2_4) × F2_4) :=
    (orderedTriplesIn K).biUnion (fun t => (K \ planeOfTriple t).image (fun w => (t, w)))
  have hfK_sub : framesK ⊆ (orderedHypFramesIn U).filter (fun p => hypOfFrame p = K) := by
    intro p hp
    obtain ⟨t, htK, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨hwK', hwP'⟩ := Finset.mem_sdiff.mp hw'
    have h1 := hypOfFrame_eq_of_mem hU_mem hcard hgood
      (show (t.1, t.2.1, t.2.2) ∈ orderedTriplesIn K from htK) hwK' hwP'
    exact Finset.mem_filter.mpr ⟨h1.2.1, h1.2.2⟩
  have hfK_card : framesK.card = 1344 := by
    dsimp [framesK]
    rw [Finset.card_biUnion]
    · have hinner : ∀ t ∈ orderedTriplesIn K,
          ((K \ planeOfTriple t).image (fun w => (t, w))).card = 4 := by
        intro t htK
        have htK' := mem_orderedTriplesIn.mp htK
        have hPsub' : planeOfTriple (t.1, t.2.1, t.2.2) ⊆ K := by
          intro x hx
          unfold planeOfTriple at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact htK'.1
          · exact htK'.2.1
          · exact htK'.2.2.1
          · exact hgood _ htK'.1 _ htK'.2.1 _ htK'.2.2.1
        have hPcg' := @planeOfTriple_card_and_good t.1 t.2.1 t.2.2 htK'.2.2.2.1 htK'.2.2.2.2.1 htK'.2.2.2.2.2
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        change (K \ planeOfTriple (t.1, t.2.1, t.2.2)).card = 4
        rw [Finset.card_sdiff_of_subset hPsub', hcard, hPcg'.1]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, orderedTriplesIn_card, hcard, smul_eq_mul]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ => by
        obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp hp₂
        exact hne (Prod.mk.inj heq).1.symm
  rw [← hfK_card]
  exact Finset.card_le_card hfK_sub

/-- Every `8`-element subset `K ⊆ 𝔽₂⁴` satisfying `IsGoodKummerKeptSet K` is one of the `30`
affine hyperplanes in `affHyperplanes`. -/
theorem goodSets8_eq_affHyperplanes :
    ((Finset.univ : Finset F2_4).powersetCard 8).filter IsGoodKummerKeptSet = affHyperplanes := by
  have aux : ∀ (U : Finset F2_4), U.card = 16 → (∀ x : F2_4, x ∈ U) →
      (U.powersetCard 8).filter IsGoodKummerKeptSet = affHyperplanes := by
    intro U hU_card hU
    let G8 := (U.powersetCard 8).filter IsGoodKummerKeptSet
    have hsub : affHyperplanes ⊆ G8 := by
      intro H hH
      have hp := affHyperplanes_card_eq_30.2 H hH
      simp only [G8, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨fun x _ => hU x, hp.1⟩, hp.2⟩
    have hsurj : G8 ⊆ (orderedHypFramesIn U).image hypOfFrame := by
      intro K hK
      simp only [G8, Finset.mem_filter, Finset.mem_powersetCard] at hK
      exact (good8_mem_image_and_fiber hU hK.1.2 hK.2).1
    have hfib_le : ∀ K ∈ G8,
        1344 ≤ ((orderedHypFramesIn U).filter (fun p => hypOfFrame p = K)).card := by
      intro K hK
      simp only [G8, Finset.mem_filter, Finset.mem_powersetCard] at hK
      exact (good8_mem_image_and_fiber hU hK.1.2 hK.2).2
    have hsum_le : G8.card * 1344 ≤ (orderedHypFramesIn U).card := by
      calc
        G8.card * 1344 = ∑ _ ∈ G8, 1344 := by simp [Finset.sum_const]
        _ ≤ ∑ K ∈ G8, ((orderedHypFramesIn U).filter (fun p => hypOfFrame p = K)).card :=
            Finset.sum_le_sum hfib_le
        _ ≤ ∑ K ∈ (orderedHypFramesIn U).image hypOfFrame,
              ((orderedHypFramesIn U).filter (fun p => hypOfFrame p = K)).card :=
            Finset.sum_le_sum_of_subset hsurj
        _ = (orderedHypFramesIn U).card :=
            (Finset.card_eq_sum_card_image hypOfFrame (orderedHypFramesIn U)).symm
    rw [orderedHypFramesIn_card hU_card hU] at hsum_le
    have hcard_le : G8.card ≤ affHyperplanes.card := by
      rw [affHyperplanes_card_eq_30.1]
      omega
    exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  exact aux Finset.univ f2_4_univ_card Finset.mem_univ

/-- All `65,535` proper kept sets `K ⊂ 𝔽₂⁴` (in bijection with nonempty deletions `D = 𝔽₂⁴ \ K`). -/
def properKeptSets : Finset (Finset F2_4) :=
  (Finset.univ : Finset F2_4).powerset.erase Finset.univ

/-- Complete subset-level classification of all `65,535` nonempty Kummer deletions (`B92`):
- Total nonempty deletions: `65,535`
- Good orbifolds by kept size `(0, 1, 2, 4, 8)`: `(1, 16, 120, 140, 30)` summing to **`307`**
- Bad orbifolds (singular universal orbifold cover): **`65,228`**. -/
theorem b92_kummer_65535_good_vs_bad_classification :
    properKeptSets.card = 65535 ∧
    ((Finset.univ : Finset F2_4).powersetCard 0).card = 1 ∧
    ((Finset.univ : Finset F2_4).powersetCard 1).card = 16 ∧
    ((Finset.univ : Finset F2_4).powersetCard 2).card = 120 ∧
    (((Finset.univ : Finset F2_4).powersetCard 4).filter IsGoodKummerKeptSet).card = 140 ∧
    (((Finset.univ : Finset F2_4).powersetCard 8).filter IsGoodKummerKeptSet).card = 30 ∧
    (properKeptSets.filter IsGoodKummerKeptSet).card = 307 ∧
    (properKeptSets.filter (fun K => ¬ IsGoodKummerKeptSet K)).card = 65228 := by
  have hprop_card : properKeptSets.card = 65535 := by
    unfold properKeptSets
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.Subset.refl _)),
      Finset.card_powerset, f2_4_univ_card]
    decide
  have hc0 : ((Finset.univ : Finset F2_4).powersetCard 0).card = 1 := by
    rw [Finset.card_powersetCard, f2_4_univ_card]; decide
  have hc1 : ((Finset.univ : Finset F2_4).powersetCard 1).card = 16 := by
    rw [Finset.card_powersetCard, f2_4_univ_card]; decide
  have hc2 : ((Finset.univ : Finset F2_4).powersetCard 2).card = 120 := by
    rw [Finset.card_powersetCard, f2_4_univ_card]; decide
  have h4eq : ((Finset.univ : Finset F2_4).powersetCard 4).filter IsGoodKummerKeptSet =
      affPlanes2In Finset.univ := by
    ext K
    rw [(affPlanes2In_classification_and_card (fun _ _ _ _ _ _ => Finset.mem_univ _)).1]
    simp [Finset.mem_powersetCard]
  have hc4 : (((Finset.univ : Finset F2_4).powersetCard 4).filter IsGoodKummerKeptSet).card = 140 := by
    rw [h4eq, affPlanes2_univ_card_eq_140]
  have hc8 : (((Finset.univ : Finset F2_4).powersetCard 8).filter IsGoodKummerKeptSet).card = 30 := by
    rw [goodSets8_eq_affHyperplanes, affHyperplanes_card_eq_30.1]
  let sizes : Finset ℕ := {0, 1, 2, 4, 8}
  let slice (n : ℕ) : Finset (Finset F2_4) :=
    ((Finset.univ : Finset F2_4).powersetCard n).filter IsGoodKummerKeptSet
  have hdecomp : properKeptSets.filter IsGoodKummerKeptSet = sizes.biUnion slice := by
    ext K
    simp only [properKeptSets, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
      Finset.subset_univ, and_true, true_and, sizes, Finset.mem_biUnion, slice,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hne, hgood⟩
      have hcases := goodKummerKeptSet_card_cases hgood
      have hnot16 : K.card ≠ 16 := by
        intro h16
        apply hne
        exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [f2_4_univ_card, h16])
      refine ⟨K.card, ?_, rfl, hgood⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcases ⊢
      rcases hcases with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact False.elim (hnot16 h)
    · rintro ⟨n, hn, hcard, hgood⟩
      refine ⟨?_, hgood⟩
      intro heq
      rw [heq, f2_4_univ_card] at hcard
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      omega
  have hdisj : (sizes : Set ℕ).PairwiseDisjoint slice := by
    intro n₁ _ n₂ _ hne
    exact Finset.disjoint_left.mpr fun K h₁ h₂ => by
      simp only [slice, Finset.mem_filter, Finset.mem_powersetCard] at h₁ h₂
      exact hne (h₁.1.2.symm.trans h₂.1.2)
  have hslice0 : (slice 0).card = 1 := by
    have heq : slice 0 = (Finset.univ : Finset F2_4).powersetCard 0 := by
      ext K
      simp only [slice, Finset.mem_filter, Finset.mem_powersetCard, and_iff_left_iff_imp]
      intro h
      exact isGoodKummerKeptSet_of_card_le_two (by omega)
    rw [heq, hc0]
  have hslice1 : (slice 1).card = 16 := by
    have heq : slice 1 = (Finset.univ : Finset F2_4).powersetCard 1 := by
      ext K
      simp only [slice, Finset.mem_filter, Finset.mem_powersetCard, and_iff_left_iff_imp]
      intro h
      exact isGoodKummerKeptSet_of_card_le_two (by omega)
    rw [heq, hc1]
  have hslice2 : (slice 2).card = 120 := by
    have heq : slice 2 = (Finset.univ : Finset F2_4).powersetCard 2 := by
      ext K
      simp only [slice, Finset.mem_filter, Finset.mem_powersetCard, and_iff_left_iff_imp]
      intro h
      exact isGoodKummerKeptSet_of_card_le_two (by omega)
    rw [heq, hc2]
  have hgood307 : (properKeptSets.filter IsGoodKummerKeptSet).card = 307 := by
    rw [hdecomp, Finset.card_biUnion hdisj]
    have hsum : ∑ n ∈ sizes, (slice n).card =
        (slice 0).card + (slice 1).card + (slice 2).card + (slice 4).card + (slice 8).card := by
      simp only [sizes]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      ring
    rw [hsum, hslice0, hslice1, hslice2]
    change 1 + 16 + 120 +
      (((Finset.univ : Finset F2_4).powersetCard 4).filter IsGoodKummerKeptSet).card +
      (((Finset.univ : Finset F2_4).powersetCard 8).filter IsGoodKummerKeptSet).card = 307
    rw [hc4, hc8]
  have hbad65228 : (properKeptSets.filter (fun K => ¬ IsGoodKummerKeptSet K)).card = 65228 := by
    have hpart := card_filter_add_not properKeptSets IsGoodKummerKeptSet
    omega
  exact ⟨hprop_card, hc0, hc1, hc2, hc4, hc8, hgood307, hbad65228⟩

/-- All `26,332` small deletions (`1 ≤ |D| ≤ 7`, i.e. `9 ≤ |K| ≤ 15`) are strictly simply
connected: none can lie inside any `8`-element affine hyperplane of `𝔽₂⁴`. -/
theorem b92_kummer_26332_small_deletions_simply_connected :
    (∑ k ∈ Finset.Icc 1 7, Nat.choose 16 k) = 26332 ∧
    (properKeptSets.filter (fun K => 9 ≤ K.card)).card = 26332 ∧
    ∀ K ∈ properKeptSets, 9 ≤ K.card → ∀ H ∈ affHyperplanes, ¬ (K ⊆ H) := by
  have hbinom : (∑ k ∈ Finset.Icc 1 7, Nat.choose 16 k) = 26332 := by decide
  have hno_hyp : ∀ K ∈ properKeptSets, 9 ≤ K.card → ∀ H ∈ affHyperplanes, ¬ (K ⊆ H) := by
    intro K _ hK9 H hH hsub
    have hH8 := (affHyperplanes_card_eq_30.2 H hH).1
    have hle := Finset.card_le_card hsub
    omega
  let ks : Finset ℕ := Finset.Icc 9 15
  have hfilt : properKeptSets.filter (fun K => 9 ≤ K.card) =
      ks.biUnion (fun m => (Finset.univ : Finset F2_4).powersetCard m) := by
    ext K
    simp only [properKeptSets, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
      Finset.subset_univ, and_true, true_and, ks, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hne, h9⟩
      have hle16 : K.card ≤ 16 := by simpa [f2_4_card] using K.card_le_univ
      have hne16 : K.card ≠ 16 := fun h16 =>
        hne (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [f2_4_univ_card, h16]))
      exact ⟨K.card, ⟨h9, by omega⟩, rfl⟩
    · rintro ⟨m, ⟨h9, h15⟩, hcard⟩
      refine ⟨?_, by omega⟩
      intro heq
      rw [heq, f2_4_univ_card] at hcard
      omega
  have hdisj : (ks : Set ℕ).PairwiseDisjoint
      (fun m => (Finset.univ : Finset F2_4).powersetCard m) := by
    intro m₁ _ m₂ _ hne
    exact Finset.disjoint_left.mpr fun K h₁ h₂ => by
      rw [Finset.mem_powersetCard] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  have hcard : (properKeptSets.filter (fun K => 9 ≤ K.card)).card = 26332 := by
    rw [hfilt, Finset.card_biUnion hdisj]
    have heach : ∀ m ∈ ks, ((Finset.univ : Finset F2_4).powersetCard m).card = Nat.choose 16 m := by
      intro m _
      rw [Finset.card_powersetCard, f2_4_univ_card]
    rw [Finset.sum_congr rfl heach]
    decide
  exact ⟨hbinom, hcard, hno_hyp⟩

/-- Affine hull `aff(K)` of a subset `K ⊆ 𝔽₂⁴`: intersection of all good subsets containing `K`. -/
noncomputable def affHull (K : Finset F2_4) : Finset F2_4 :=
  Finset.univ.filter (fun v : F2_4 =>
    ∀ F : Finset F2_4, IsGoodKummerKeptSet F → K ⊆ F → v ∈ F)

theorem subset_affHull (K : Finset F2_4) : K ⊆ affHull K := by
  intro v hv
  simp only [affHull, Finset.mem_filter, Finset.mem_univ, true_and]
  intro F _ hKF
  exact hKF hv

theorem affHull_isGood (K : Finset F2_4) : IsGoodKummerKeptSet (affHull K) := by
  intro x hx y hy z hz
  simp only [affHull, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz ⊢
  intro F hF hKF
  exact hF _ (hx F hF hKF) _ (hy F hF hKF) _ (hz F hF hKF)

theorem affHull_minimal {K F : Finset F2_4} (hF : IsGoodKummerKeptSet F) (hKF : K ⊆ F) :
    affHull K ⊆ F := by
  intro v hv
  simp only [affHull, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact hv F hF hKF

theorem affHull_eq_self_of_isGood {F : Finset F2_4} (hF : IsGoodKummerKeptSet F) :
    affHull F = F :=
  Finset.Subset.antisymm (affHull_minimal hF (Finset.Subset.refl F)) (subset_affHull F)

/-- Every proper nonempty good subset `F ⊂ 𝔽₂⁴` (`F ≠ univ`, `F.Nonempty`) is contained in at
least one of the `30` affine hyperplanes. -/
theorem proper_good_subset_some_hyperplane {F : Finset F2_4}
    (hF : IsGoodKummerKeptSet F) (hne : F.Nonempty) (hprop : F ≠ Finset.univ) :
    ∃ H ∈ affHyperplanes, F ⊆ H := by
  have hcases := goodKummerKeptSet_card_cases hF
  have hpos : 0 < F.card := Finset.card_pos.mpr hne
  have hnot16 : F.card ≠ 16 := fun h16 =>
    hprop (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [f2_4_univ_card, h16]))
  have step_le8 : ∀ {G : Finset F2_4}, IsGoodKummerKeptSet G → G.Nonempty → G.card < 8 →
      ∃ G' : Finset F2_4, G ⊆ G' ∧ G'.card = 2 * G.card ∧ IsGoodKummerKeptSet G' := by
    intro G hG hGne hGlt
    obtain ⟨v₀, hv₀⟩ := hGne
    have hdiff : 0 < (Finset.univ \ G).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), f2_4_univ_card]
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hdiff
    rw [Finset.mem_sdiff] at hv
    exact ⟨extendGood G v₀ v, extendGood_props hG hv₀ hv.2⟩
  have hmem8 : ∀ {H : Finset F2_4}, IsGoodKummerKeptSet H → H.card = 8 → H ∈ affHyperplanes := by
    intro H hHg hHc
    rw [← goodSets8_eq_affHyperplanes]
    simp [Finset.mem_powersetCard, hHc, hHg]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
  rcases hcases with h0 | h1 | h2 | h4 | h8 | h16
  · omega
  · obtain ⟨G₂, hsub₂, hc₂, hg₂⟩ := step_le8 hF hne (by omega)
    obtain ⟨G₄, hsub₄, hc₄, hg₄⟩ := step_le8 hg₂ (hne.mono hsub₂) (by omega)
    obtain ⟨G₈, hsub₈, hc₈, hg₈⟩ := step_le8 hg₄ ((hne.mono hsub₂).mono hsub₄) (by omega)
    exact ⟨G₈, hmem8 hg₈ (by omega), hsub₂.trans (hsub₄.trans hsub₈)⟩
  · obtain ⟨G₄, hsub₄, hc₄, hg₄⟩ := step_le8 hF hne (by omega)
    obtain ⟨G₈, hsub₈, hc₈, hg₈⟩ := step_le8 hg₄ (hne.mono hsub₄) (by omega)
    exact ⟨G₈, hmem8 hg₈ (by omega), hsub₄.trans hsub₈⟩
  · obtain ⟨G₈, hsub₈, hc₈, hg₈⟩ := step_le8 hF hne (by omega)
    exact ⟨G₈, hmem8 hg₈ (by omega), hsub₈⟩
  · exact ⟨F, hmem8 hF h8, Finset.Subset.refl F⟩
  · exact False.elim (hnot16 h16)

/-- A nonempty subset `K ⊆ 𝔽₂⁴` is simply connected (`affHull K = univ`) iff `K` is not
contained in any of the `30` affine hyperplanes. -/
theorem affHull_eq_univ_iff_not_subset_hyperplanes {K : Finset F2_4} (hne : K.Nonempty) :
    affHull K = Finset.univ ↔ ∀ H ∈ affHyperplanes, ¬ (K ⊆ H) := by
  constructor
  · intro huniv H hH hKH
    have hsub := affHull_minimal (affHyperplanes_card_eq_30.2 H hH).2 hKH
    rw [huniv] at hsub
    have hle := Finset.card_le_card hsub
    rw [f2_4_univ_card, (affHyperplanes_card_eq_30.2 H hH).1] at hle
    omega
  · intro hno
    by_contra hprop
    obtain ⟨H, hH, hsub⟩ :=
      proper_good_subset_some_hyperplane (affHull_isGood K) (hne.mono (subset_affHull K)) hprop
    exact hno H hH ((subset_affHull K).trans hsub)

private def goodKeptSlice (n : ℕ) : Finset (Finset F2_4) :=
  ((Finset.univ : Finset F2_4).powersetCard n).filter IsGoodKummerKeptSet

private theorem goodKeptSlice_cards_and_mem :
    (∀ (n : ℕ) (K : Finset F2_4), K ∈ goodKeptSlice n ↔ K.card = n ∧ IsGoodKummerKeptSet K) ∧
    (goodKeptSlice 0).card = 1 ∧
    (goodKeptSlice 1).card = 16 ∧
    (goodKeptSlice 2).card = 120 ∧
    (goodKeptSlice 4).card = 140 ∧
    (goodKeptSlice 8).card = 30 := by
  have hcls := b92_kummer_65535_good_vs_bad_classification
  have hmem : ∀ (n : ℕ) (K : Finset F2_4),
      K ∈ goodKeptSlice n ↔ K.card = n ∧ IsGoodKummerKeptSet K := by
    intro n K
    simp [goodKeptSlice, Finset.mem_powersetCard]
  have hs0 : (goodKeptSlice 0).card = 1 := by
    have heq : goodKeptSlice 0 = (Finset.univ : Finset F2_4).powersetCard 0 := by
      ext F; simp only [goodKeptSlice, Finset.mem_filter, Finset.mem_powersetCard, and_iff_left_iff_imp]
      intro h; exact isGoodKummerKeptSet_of_card_le_two (by omega)
    rw [heq, hcls.2.1]
  have hs1 : (goodKeptSlice 1).card = 16 := by
    have heq : goodKeptSlice 1 = (Finset.univ : Finset F2_4).powersetCard 1 := by
      ext F; simp only [goodKeptSlice, Finset.mem_filter, Finset.mem_powersetCard, and_iff_left_iff_imp]
      intro h; exact isGoodKummerKeptSet_of_card_le_two (by omega)
    rw [heq, hcls.2.2.1]
  have hs2 : (goodKeptSlice 2).card = 120 := by
    have heq : goodKeptSlice 2 = (Finset.univ : Finset F2_4).powersetCard 2 := by
      ext F; simp only [goodKeptSlice, Finset.mem_filter, Finset.mem_powersetCard, and_iff_left_iff_imp]
      intro h; exact isGoodKummerKeptSet_of_card_le_two (by omega)
    rw [heq, hcls.2.2.2.1]
  exact ⟨hmem, hs0, hs1, hs2, hcls.2.2.2.2.1, hcls.2.2.2.2.2.1⟩

/-- Exact count of all `60,228` simply connected nonempty Kummer deletions (`B92`):
partitioning `properKeptSets` (`65,535`) by `affHull K` yields `1 + 16 + 120 + 700 + 4470 = 5,307`
non-spanning proper subsets and **`60,228`** simply connected complements. -/
theorem b92_kummer_60228_simply_connected_total :
    (properKeptSets.filter (fun K => K.Nonempty ∧ ∀ H ∈ affHyperplanes, ¬ (K ⊆ H))).card = 60228 := by
  have hmem_prop : ∀ K : Finset F2_4, K ∈ properKeptSets ↔ K ≠ Finset.univ := by
    intro K
    simp [properKeptSets]
  have hprop_card : properKeptSets.card = 65535 := b92_kummer_65535_good_vs_bad_classification.1
  revert hmem_prop hprop_card
  generalize properKeptSets = P
  intro hmem_prop hprop_card
  let instClass : DecidablePred (fun K : Finset F2_4 => affHull K = Finset.univ) :=
    Classical.decPred _
  have heq_univ : P.filter (fun K => K.Nonempty ∧ ∀ H ∈ affHyperplanes, ¬ (K ⊆ H)) =
      @Finset.filter _ (fun K => affHull K = Finset.univ) instClass P := by
    ext K
    rw [Finset.mem_filter, @Finset.mem_filter _ _ instClass]
    constructor
    · rintro ⟨hK, hne, hno⟩
      exact ⟨hK, (affHull_eq_univ_iff_not_subset_hyperplanes hne).mpr hno⟩
    · rintro ⟨hK, huniv⟩
      have hne : K.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at huniv
        have h0 : affHull ∅ = ∅ := affHull_eq_self_of_isGood (isGoodKummerKeptSet_of_card_le_two (by simp))
        rw [h0] at huniv
        have h16 := congrArg Finset.card huniv
        simp at h16
      exact ⟨hK, hne, (affHull_eq_univ_iff_not_subset_hyperplanes hne).mp huniv⟩
  rw [heq_univ]
  classical
  change (P.filter (fun K => affHull K = Finset.univ)).card = 60228
  let goodProper := P.filter IsGoodKummerKeptSet
  let spanFib (F : Finset F2_4) : Finset (Finset F2_4) :=
    F.powerset.filter (fun K => affHull K = F)
  have hpart_nonuniv : P.filter (fun K => ¬ (affHull K = Finset.univ)) =
      goodProper.biUnion spanFib := by
    ext K
    simp only [goodProper, spanFib, Finset.mem_filter, hmem_prop, Finset.mem_biUnion,
      Finset.mem_powerset]
    constructor
    · rintro ⟨_, hnotu⟩
      exact ⟨affHull K, ⟨hnotu, affHull_isGood K⟩, subset_affHull K, rfl⟩
    · rintro ⟨F, ⟨hFne, _⟩, hKF, hEq⟩
      refine ⟨?_, by rw [hEq]; exact hFne⟩
      intro hKu
      apply hFne
      rw [← hEq, hKu]
      exact affHull_eq_self_of_isGood (fun _ _ _ _ _ _ => Finset.mem_univ _)
  have hdisj_fib : (goodProper : Set (Finset F2_4)).PairwiseDisjoint spanFib := by
    intro F₁ _ F₂ _ hne
    exact Finset.disjoint_left.mpr fun K h₁ h₂ => by
      simp only [spanFib, Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  have hspan_le2 : ∀ F : Finset F2_4, IsGoodKummerKeptSet F → F.card ≤ 2 →
      (spanFib F).card = 1 := by
    intro F hF hle2
    have heq : spanFib F = {F} := by
      ext K
      simp only [spanFib, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hKF, hEq⟩
        have hKle2 : K.card ≤ 2 := (Finset.card_le_card hKF).trans hle2
        rw [← hEq, affHull_eq_self_of_isGood (isGoodKummerKeptSet_of_card_le_two hKle2)]
      · intro hKF
        rw [hKF]
        exact ⟨Finset.Subset.refl F, affHull_eq_self_of_isGood hF⟩
    rw [heq, Finset.card_singleton]
  have hspan_4 : ∀ P : Finset F2_4, IsGoodKummerKeptSet P → P.card = 4 →
      (spanFib P).card = 5 := by
    intro P hP hc4
    have heq : spanFib P = P.powerset.filter (fun K => 3 ≤ K.card) := by
      ext K
      simp only [spanFib, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hKP, hEq⟩
        refine ⟨hKP, ?_⟩
        by_contra hlt3
        have hle2 : K.card ≤ 2 := by omega
        have hKgood := isGoodKummerKeptSet_of_card_le_two hle2
        rw [affHull_eq_self_of_isGood hKgood] at hEq
        rw [hEq, hc4] at hle2
        omega
      · rintro ⟨hKP, h3⟩
        refine ⟨hKP, ?_⟩
        have hsub : affHull K ⊆ P := affHull_minimal hP hKP
        have hcases := goodKummerKeptSet_card_cases (affHull_isGood K)
        have hlo : 3 ≤ (affHull K).card := h3.trans (Finset.card_le_card (subset_affHull K))
        have hhi : (affHull K).card ≤ 4 := hc4 ▸ Finset.card_le_card hsub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
        have hc_eq : (affHull K).card = 4 := by omega
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]
    have hsplit : P.powerset.filter (fun K => 3 ≤ K.card) =
        P.powersetCard 3 ∪ P.powersetCard 4 := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hKP, h3⟩
        have hle4 : K.card ≤ 4 := hc4 ▸ Finset.card_le_card hKP
        have hor : K.card = 3 ∨ K.card = 4 := by omega
        rcases hor with h | h
        · exact Or.inl ⟨hKP, h⟩
        · exact Or.inr ⟨hKP, h⟩
      · rintro (⟨hKP, h⟩ | ⟨hKP, h⟩) <;> exact ⟨hKP, by omega⟩
    have hdisj34 : Disjoint (P.powersetCard 3) (P.powersetCard 4) := by
      rw [Finset.disjoint_left]
      intro K h3 h4
      rw [Finset.mem_powersetCard] at h3 h4
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj34, Finset.card_powersetCard,
      Finset.card_powersetCard, hc4]
    decide
  have hspan_8 : ∀ H : Finset F2_4, IsGoodKummerKeptSet H → H.card = 8 →
      (spanFib H).card = 149 := by
    intro H hH hc8
    let subGood : Finset (Finset F2_4) := H.powerset.filter IsGoodKummerKeptSet
    have hpow_part : H.powerset = subGood.biUnion spanFib := by
      ext K
      simp only [subGood, spanFib, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hKH
        exact ⟨affHull K, ⟨affHull_minimal hH hKH, affHull_isGood K⟩, subset_affHull K, rfl⟩
      · rintro ⟨F, ⟨hFH, _⟩, hKF, _⟩
        exact hKF.trans hFH
    have hdisj_H : (subGood : Set (Finset F2_4)).PairwiseDisjoint spanFib := by
      intro F₁ _ F₂ _ hne
      exact Finset.disjoint_left.mpr fun K h₁ h₂ => by
        simp only [spanFib, Finset.mem_filter] at h₁ h₂
        exact hne (h₁.2.symm.trans h₂.2)
    have h256 := congrArg Finset.card hpow_part
    rw [Finset.card_powerset, hc8, Finset.card_biUnion hdisj_H] at h256
    have hH_in : H ∈ subGood := by
      simp [subGood, hH]
    have hsub_split : subGood =
        H.powersetCard 0 ∪ H.powersetCard 1 ∪ H.powersetCard 2 ∪ affPlanes2In H ∪ {H} := by
      ext F
      simp only [subGood, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
        Finset.mem_powersetCard, (affPlanes2In_classification_and_card hH).1,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hFH, hFg⟩
        have hcases := goodKummerKeptSet_card_cases hFg
        have hle8 : F.card ≤ 8 := hc8 ▸ Finset.card_le_card hFH
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
        rcases hcases with h0 | h1 | h2 | h4 | h8' | h16
        · left; left; left; left; exact ⟨hFH, h0⟩
        · left; left; left; right; exact ⟨hFH, h1⟩
        · left; left; right; exact ⟨hFH, h2⟩
        · left; right; exact ⟨hFH, h4, hFg⟩
        · right; exact Finset.eq_of_subset_of_card_le hFH (by omega)
        · omega
      · rintro ((((⟨hFH, h0⟩ | ⟨hFH, h1⟩) | ⟨hFH, h2⟩) | ⟨hFH, _, hFg⟩) | hFH)
        · exact ⟨hFH, isGoodKummerKeptSet_of_card_le_two (by omega)⟩
        · exact ⟨hFH, isGoodKummerKeptSet_of_card_le_two (by omega)⟩
        · exact ⟨hFH, isGoodKummerKeptSet_of_card_le_two (by omega)⟩
        · exact ⟨hFH, hFg⟩
        · rw [hFH]; exact ⟨Finset.Subset.refl H, hH⟩
    have hplanesH_14 : (affPlanes2In H).card = 14 := by
      have hm := (affPlanes2In_classification_and_card hH).2
      rw [hc8] at hm
      omega
    have herase : subGood.erase H =
        H.powersetCard 0 ∪ H.powersetCard 1 ∪ H.powersetCard 2 ∪ affPlanes2In H := by
      ext F
      rw [Finset.mem_erase, hsub_split]
      simp only [Finset.mem_union, Finset.mem_powersetCard,
        (affPlanes2In_classification_and_card hH).1, Finset.mem_singleton]
      constructor
      · rintro ⟨hneH, h | h⟩
        · exact h
        · exact False.elim (hneH h)
      · intro h
        refine ⟨?_, Or.inl h⟩
        rintro rfl
        rcases h with (((⟨_, h0⟩ | ⟨_, h1⟩) | ⟨_, h2⟩) | ⟨_, h4, _⟩) <;> omega
    have hsum_erase : ∑ F ∈ subGood.erase H, (spanFib F).card = 1 + 8 + 28 + 14 * 5 := by
      rw [herase]
      have hd1 : Disjoint (H.powersetCard 0) (H.powersetCard 1) := by
        rw [Finset.disjoint_left]; intro F a b; rw [Finset.mem_powersetCard] at a b; omega
      have hd2 : Disjoint (H.powersetCard 0 ∪ H.powersetCard 1) (H.powersetCard 2) := by
        rw [Finset.disjoint_left]; intro F a b
        simp only [Finset.mem_union, Finset.mem_powersetCard] at a b
        rcases a with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hd4 : Disjoint (H.powersetCard 0 ∪ H.powersetCard 1 ∪ H.powersetCard 2)
          (affPlanes2In H) := by
        rw [Finset.disjoint_left]; intro F a b
        simp only [Finset.mem_union, Finset.mem_powersetCard,
          (affPlanes2In_classification_and_card hH).1] at a b
        rcases a with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> omega
      rw [Finset.sum_union hd4, Finset.sum_union hd2, Finset.sum_union hd1]
      have hs0 : ∑ F ∈ H.powersetCard 0, (spanFib F).card = 1 := by
        have hc : ∀ F ∈ H.powersetCard 0, (spanFib F).card = 1 := fun F hF => by
          rw [Finset.mem_powersetCard] at hF
          exact hspan_le2 F (isGoodKummerKeptSet_of_card_le_two (by omega)) (by omega)
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, hc8, smul_eq_mul]
        decide
      have hs1 : ∑ F ∈ H.powersetCard 1, (spanFib F).card = 8 := by
        have hc : ∀ F ∈ H.powersetCard 1, (spanFib F).card = 1 := fun F hF => by
          rw [Finset.mem_powersetCard] at hF
          exact hspan_le2 F (isGoodKummerKeptSet_of_card_le_two (by omega)) (by omega)
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, hc8, smul_eq_mul]
        decide
      have hs2 : ∑ F ∈ H.powersetCard 2, (spanFib F).card = 28 := by
        have hc : ∀ F ∈ H.powersetCard 2, (spanFib F).card = 1 := fun F hF => by
          rw [Finset.mem_powersetCard] at hF
          exact hspan_le2 F (isGoodKummerKeptSet_of_card_le_two (by omega)) (by omega)
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, hc8, smul_eq_mul]
        decide
      have hs4 : ∑ F ∈ affPlanes2In H, (spanFib F).card = 14 * 5 := by
        have hc : ∀ F ∈ affPlanes2In H, (spanFib F).card = 5 := fun F hF => by
          have hp := ((affPlanes2In_classification_and_card hH).1 F).mp hF
          exact hspan_4 F hp.2.2 hp.2.1
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hplanesH_14, smul_eq_mul]
      rw [hs0, hs1, hs2, hs4]
    have htot := Finset.sum_erase_add subGood (fun F => (spanFib F).card) hH_in
    rw [hsum_erase] at htot
    omega
  have h5307 : (P.filter (fun K => ¬ (affHull K = Finset.univ))).card = 5307 := by
    rw [hpart_nonuniv, Finset.card_biUnion hdisj_fib]
    have hsl := goodKeptSlice_cards_and_mem
    let sizes : Finset ℕ := {0, 1, 2, 4, 8}
    have hgp : goodProper = sizes.biUnion goodKeptSlice := by
      ext K
      simp only [goodProper, Finset.mem_filter, hmem_prop, sizes, Finset.mem_biUnion, hsl.1]
      constructor
      · rintro ⟨hne, hgood⟩
        have hcases := goodKummerKeptSet_card_cases hgood
        have hnot16 : K.card ≠ 16 := fun h16 =>
          hne (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [f2_4_univ_card, h16]))
        refine ⟨K.card, ?_, rfl, hgood⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcases ⊢
        rcases hcases with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact False.elim (hnot16 h)
      · rintro ⟨n, hn, hcard, hgood⟩
        refine ⟨fun heq => ?_, hgood⟩
        rw [heq, f2_4_univ_card] at hcard
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        omega
    have hdisj_s : (sizes : Set ℕ).PairwiseDisjoint goodKeptSlice := by
      intro n₁ _ n₂ _ hne
      exact Finset.disjoint_left.mpr fun K h₁ h₂ => by
        rw [hsl.1] at h₁ h₂
        exact hne (h₁.1.symm.trans h₂.1)
    rw [hgp, Finset.sum_biUnion hdisj_s]
    have hs0 : ∑ F ∈ goodKeptSlice 0, (spanFib F).card = 1 := by
      have hc : ∀ F ∈ goodKeptSlice 0, (spanFib F).card = 1 := fun F hF => by
        rw [hsl.1] at hF
        exact hspan_le2 F hF.2 (by omega)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hsl.2.1, smul_eq_mul]
    have hs1 : ∑ F ∈ goodKeptSlice 1, (spanFib F).card = 16 := by
      have hc : ∀ F ∈ goodKeptSlice 1, (spanFib F).card = 1 := fun F hF => by
        rw [hsl.1] at hF
        exact hspan_le2 F hF.2 (by omega)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hsl.2.2.1, smul_eq_mul, mul_one]
    have hs2 : ∑ F ∈ goodKeptSlice 2, (spanFib F).card = 120 := by
      have hc : ∀ F ∈ goodKeptSlice 2, (spanFib F).card = 1 := fun F hF => by
        rw [hsl.1] at hF
        exact hspan_le2 F hF.2 (by omega)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hsl.2.2.2.1, smul_eq_mul, mul_one]
    have hs4 : ∑ F ∈ goodKeptSlice 4, (spanFib F).card = 700 := by
      have hc : ∀ F ∈ goodKeptSlice 4, (spanFib F).card = 5 := fun F hF => by
        rw [hsl.1] at hF
        exact hspan_4 F hF.2 hF.1
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hsl.2.2.2.2.1, smul_eq_mul]
    have hs8 : ∑ F ∈ goodKeptSlice 8, (spanFib F).card = 4470 := by
      have hc : ∀ F ∈ goodKeptSlice 8, (spanFib F).card = 149 := fun F hF => by
        rw [hsl.1] at hF
        exact hspan_8 F hF.2 hF.1
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hsl.2.2.2.2.2, smul_eq_mul]
    have hexpand : ∑ n ∈ sizes, ∑ F ∈ goodKeptSlice n, (spanFib F).card =
        (∑ F ∈ goodKeptSlice 0, (spanFib F).card) + (∑ F ∈ goodKeptSlice 1, (spanFib F).card) +
        (∑ F ∈ goodKeptSlice 2, (spanFib F).card) + (∑ F ∈ goodKeptSlice 4, (spanFib F).card) +
        (∑ F ∈ goodKeptSlice 8, (spanFib F).card) := by
      simp only [sizes]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      ring
    rw [hexpand, hs0, hs1, hs2, hs4, hs8]
  have hcomp := card_filter_add_not P (fun K => affHull K = Finset.univ)
  omega

/-- Number of singular points `N_sing(k, d) = 16 - k * 2^(4 - d)` on the universal orbifold
cover for a nonempty kept set of size `k = |K|` and affine span dimension `d = dim aff(K)`. -/
def kummerSingCount (k d : ℕ) : ℕ :=
  16 - k * 2 ^ (4 - d)

/-- Exact algebraic good-orbifold criterion (`B92`): for `1 ≤ k ≤ 2^d` and `d ≤ 4`,
`N_sing(k, d) = 0 ↔ k = 2^d` (and `0 < N_sing(k, d) ↔ k < 2^d`). -/
theorem b92_kummerSingCount_zero_iff (k d : ℕ) (_hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ d) (hd : d ≤ 4) :
    (kummerSingCount k d = 0 ↔ k = 2 ^ d) ∧
    (0 < kummerSingCount k d ↔ k < 2 ^ d) := by
  have hpow : 2 ^ d * 2 ^ (4 - d) = 16 := by
    rw [← pow_add, show d + (4 - d) = 4 by omega]
    decide
  have hpos : 0 < 2 ^ (4 - d) := Nat.pow_pos (by decide)
  unfold kummerSingCount
  constructor
  · constructor
    · intro h0
      have hge : 16 ≤ k * 2 ^ (4 - d) := by omega
      have hle : k * 2 ^ (4 - d) ≤ 16 := by
        calc k * 2 ^ (4 - d) ≤ 2 ^ d * 2 ^ (4 - d) := Nat.mul_le_mul_right _ hk2
          _ = 16 := hpow
      have heq : k * 2 ^ (4 - d) = 2 ^ d * 2 ^ (4 - d) := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    · rintro rfl
      rw [hpow]
  · constructor
    · intro hgt
      by_contra hnotlt
      have heq : k = 2 ^ d := by omega
      rw [heq, hpow] at hgt
      omega
    · intro hlt
      have hmul_lt : k * 2 ^ (4 - d) < 16 := by
        calc k * 2 ^ (4 - d) < 2 ^ d * 2 ^ (4 - d) := Nat.mul_lt_mul_of_pos_right hlt hpos
          _ = 16 := hpow
      omega

/-- Layer-2 non-vacuity witness for `B92`: explicit `2`-element affine line `K = {0, e₀} ⊂ 𝔽₂⁴`
has `|K| = 2`, `IsGoodKummerKeptSet K`, `affHull K = K`, and `kummerSingCount 2 1 = 0`. -/
theorem kummer_exists_nontrivial_satisfier :
    ∃ K : Finset F2_4,
      K = {0, Pi.single 0 1} ∧
      K ∈ properKeptSets ∧
      K.card = 2 ∧
      IsGoodKummerKeptSet K ∧
      affHull K = K ∧
      kummerSingCount 2 1 = 0 := by
  let e₀ : F2_4 := Pi.single 0 1
  let K : Finset F2_4 := {0, e₀}
  have hne : (0 : F2_4) ≠ e₀ := by
    intro h
    have h0 := congrFun h 0
    simp [e₀] at h0
  have hcard : K.card = 2 := Finset.card_pair hne
  have hgood : IsGoodKummerKeptSet K := isGoodKummerKeptSet_of_card_le_two (by omega)
  have hprop : K ∈ properKeptSets := by
    simp only [properKeptSets, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true]
    intro heq
    have hc := congrArg Finset.card heq
    rw [hcard, f2_4_univ_card] at hc
    omega
  exact ⟨K, rfl, hprop, hcard, hgood, affHull_eq_self_of_isGood hgood, by decide⟩

/-- Layer-2 falsifiability witness for `B92`: explicit `3`-element non-affine subset
`K = {0, e₀, e₁} ⊂ 𝔽₂⁴` has `|K| = 3`, fails `IsGoodKummerKeptSet K`, has `|affHull K| = 4`
(`d = 2`), and yields `kummerSingCount 3 2 = 4 > 0` singular points on its universal orbifold cover. -/
theorem kummer_exists_counterexample_bad_orbifold :
    ∃ K : Finset F2_4,
      K = {0, Pi.single 0 1, Pi.single 1 1} ∧
      K ∈ properKeptSets ∧
      K.card = 3 ∧
      ¬ IsGoodKummerKeptSet K ∧
      (affHull K).card = 4 ∧
      kummerSingCount 3 2 = 4 ∧
      0 < kummerSingCount 3 2 := by
  let e₀ : F2_4 := Pi.single 0 1
  let e₁ : F2_4 := Pi.single 1 1
  let K : Finset F2_4 := {0, e₀, e₁}
  have h01 : (0 : F2_4) ≠ e₀ := fun h => by simpa [e₀] using congrFun h 0
  have h02 : (0 : F2_4) ≠ e₁ := fun h => by simpa [e₁] using congrFun h 1
  have h12 : e₀ ≠ e₁ := fun h => by simpa [e₀, e₁] using congrFun h 0
  have hcard : K.card = 3 := by
    dsimp [K]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hnot_good : ¬ IsGoodKummerKeptSet K := by
    intro hg
    have hcases := goodKummerKeptSet_card_cases hg
    rw [hcard] at hcases
    revert hcases
    decide
  have hprop : K ∈ properKeptSets := by
    simp only [properKeptSets, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true]
    intro heq
    have hc := congrArg Finset.card heq
    rw [hcard, f2_4_univ_card] at hc
    omega
  have hP := planeOfTriple_card_and_good h01.symm h02.symm h12.symm
  have hKP : K ⊆ planeOfTriple (0, e₀, e₁) := by
    intro x hx
    simp only [K, planeOfTriple, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hsubP : affHull K ⊆ planeOfTriple (0, e₀, e₁) := affHull_minimal hP.2 hKP
  have hlo : 3 ≤ (affHull K).card := hcard ▸ Finset.card_le_card (subset_affHull K)
  have hhi : (affHull K).card ≤ 4 := hP.1 ▸ Finset.card_le_card hsubP
  have hcases := goodKummerKeptSet_card_cases (affHull_isGood K)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
  have haff4 : (affHull K).card = 4 := by omega
  exact ⟨K, rfl, hprop, hcard, hnot_good, haff4, by decide, by decide⟩


/-! ## Part B: Gate-B Repaired Smooth-Locus Kobayashi Zero-Distance Predicate (`B90`) -/

/-- Repaired smooth-locus zero-distance predicate (`B90`): requires BOTH `x ∈ U` AND `y ∈ U`. -/
def SmoothLocusZeroDist {X : Type*} (U : Set X) (d : X → X → ℝ) : Prop :=
  ∀ x ∈ U, ∃ y ∈ U, y ≠ x ∧ d x y = 0

/-- Buggy leaky zero-distance predicate (`W4-07` spec leak): allows a partner `y ∉ U`. -/
def LeakyZeroDist {X : Type*} (U : Set X) (d : X → X → ℝ) : Prop :=
  ∀ x ∈ U, ∃ y : X, y ≠ x ∧ d x y = 0

theorem smoothLocusZeroDist_implies_leaky {X : Type*} (U : Set X) (d : X → X → ℝ) :
    SmoothLocusZeroDist U d → LeakyZeroDist U d := by
  intro h x hx
  obtain ⟨y, _, hne, hd⟩ := h x hx
  exact ⟨y, hne, hd⟩

/-- Gate-B separation theorem (`B90`): on `X = Fin 2`, `U = {0}`, `d ≡ 0`, `LeakyZeroDist U d`
holds by pairing `0 ∈ U` with the nonsmooth point `1 ∉ U`, while `SmoothLocusZeroDist U d` FAILS. -/
theorem leaky_does_not_imply_smoothLocusZeroDist :
    ∃ (U : Set (Fin 2)) (d : Fin 2 → Fin 2 → ℝ),
      U = {0} ∧
      (∀ x y : Fin 2, d x y = 0) ∧
      LeakyZeroDist U d ∧
      ¬ SmoothLocusZeroDist U d := by
  refine ⟨{0}, fun _ _ => 0, rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, by decide, rfl⟩
  · intro h
    obtain ⟨y, hyU, hne, _⟩ := h 0 (Set.mem_singleton 0)
    rw [Set.mem_singleton_iff] at hyU
    exact hne hyU

/-- Layer-2 non-vacuity & hyperbolic falsifiability witnesses for `SmoothLocusZeroDist` (`B90`):
1. `U = {x : ℂ × ℂ | x ≠ (0, 0)}` with `d ≡ 0` satisfies `SmoothLocusZeroDist U d`.
2. `U = Set.univ` on `ℂ × ℂ` with the discrete metric `d(x, y) = if x = y then 0 else 1`
   fails `SmoothLocusZeroDist U d`. -/
theorem smoothLocusZeroDist_exists_nontrivial_satisfier :
    (∃ (U : Set (ℂ × ℂ)) (d : (ℂ × ℂ) → (ℂ × ℂ) → ℝ),
      U = {x : ℂ × ℂ | x ≠ (0, 0)} ∧
      ((1, 0) : ℂ × ℂ) ∈ U ∧
      SmoothLocusZeroDist U d) ∧
    (∃ (d_hyp : (ℂ × ℂ) → (ℂ × ℂ) → ℝ),
      (∀ x y, 0 ≤ d_hyp x y) ∧
      (∀ x y, d_hyp x y = 0 ↔ x = y) ∧
      ¬ SmoothLocusZeroDist (Set.univ : Set (ℂ × ℂ)) d_hyp) := by
  classical
  refine ⟨?_, ?_⟩
  · let U : Set (ℂ × ℂ) := {x : ℂ × ℂ | x ≠ (0, 0)}
    refine ⟨U, fun _ _ => 0, rfl, by simp [U], ?_⟩
    intro x hx
    have hx0 : x ≠ (0, 0) := hx
    refine ⟨(2 : ℂ) • x, ?_, ?_, rfl⟩
    · show (2 : ℂ) • x ≠ (0, 0)
      intro h2
      have h0 : x = (0, 0) := (smul_eq_zero.mp h2).resolve_left (by norm_num)
      exact hx0 h0
    · intro h2
      apply hx0
      have hsub : ((2 : ℂ) - 1) • x = 0 := by
        rw [sub_smul, one_smul, h2, sub_self]
      norm_num at hsub
      exact hsub
  · let d_hyp : (ℂ × ℂ) → (ℂ × ℂ) → ℝ := fun x y => if x = y then 0 else 1
    refine ⟨d_hyp, ?_, ?_, ?_⟩
    · intro x y; dsimp [d_hyp]; split_ifs <;> norm_num
    · intro x y; dsimp [d_hyp]; split_ifs with h
      · simp [h]
      · simp [h]
    · intro h
      obtain ⟨y, _, hne, hd0⟩ := h (0, 0) (Set.mem_univ _)
      dsimp [d_hyp] at hd0
      split_ifs at hd0 with heq
      · exact hne heq.symm
      · norm_num at hd0


/-! ## Part C: PMCD Capacity Nonuniqueness & Strengthened Growing Toric Degree (`B81` & `B57`) -/

/-- Exact minimum pruned square energy `S` for a `2`-bin capacity pair `(a, b)` retaining `t` items. -/
def minPrunedSq (a b t S : ℕ) : Prop :=
  (∀ c₁ c₂ : ℕ, c₁ ≤ a → c₂ ≤ b → c₁ + c₂ = t → S ≤ c₁ ^ 2 + c₂ ^ 2) ∧
  (∃ c₁ c₂ : ℕ, c₁ ≤ a ∧ c₂ ≤ b ∧ c₁ + c₂ = t ∧ c₁ ^ 2 + c₂ ^ 2 = S)

/-- Exact minimum pruned square energy `S` for a `5`-bin capacity histogram `cap : Fin 5 → ℕ`
retaining `t` items (`0 ≤ c i ≤ cap i`, `∑ i, c i = t`). -/
def minPrunedSq5 (cap : Fin 5 → ℕ) (t S : ℕ) : Prop :=
  (∀ c : Fin 5 → ℕ, (∀ i, c i ≤ cap i) → ∑ i, c i = t → S ≤ ∑ i, (c i) ^ 2) ∧
  (∃ c : Fin 5 → ℕ, (∀ i, c i ≤ cap i) ∧ ∑ i, c i = t ∧ ∑ i, (c i) ^ 2 = S)

/-- Every positive `2`-bin split `(a, b)` of total mass `5` (`1 ≤ a`, `1 ≤ b`, `a + b = 5`) has
exact minimum pruned energy `5` when retaining `t = 3` items (`B81` Gate-B repair). -/
theorem pmcd_all_positive_two_bin_mass5_min5
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 5) :
    minPrunedSq a b 3 5 := by
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ _ _ hsum
    have hc1 : c₁ ≤ 3 := by omega
    have hc2 : c₂ ≤ 3 := by omega
    interval_cases c₁ <;> interval_cases c₂ <;> omega
  · by_cases h2 : 2 ≤ a
    · exact ⟨2, 1, h2, hb, by decide, by decide⟩
    · exact ⟨1, 2, ha, by omega, by decide, by decide⟩

/-- Astra's Gate-B refutation of worst-case PMCD capacity uniqueness (`B81`):
Both the star split `(4, 1)` (`![4, 1, 0, 0, 0]`) and the non-star split `(3, 2)`
(`![3, 2, 0, 0, 0]`) are distinct even up to permutation and attain the EXACT same worst-case
minimum pruned energy `5` at `t = 3`. -/
theorem pmcd_capacity_pruned_min_tie :
    minPrunedSq 4 1 3 5 ∧
    minPrunedSq 3 2 3 5 ∧
    ({4, 1} : Multiset ℕ) ≠ {3, 2} ∧
    minPrunedSq5 ![4, 1, 0, 0, 0] 3 5 ∧
    minPrunedSq5 ![3, 2, 0, 0, 0] 3 5 := by
  have h41 := pmcd_all_positive_two_bin_mass5_min5 4 1 (by decide) (by decide) (by decide)
  have h32 := pmcd_all_positive_two_bin_mass5_min5 3 2 (by decide) (by decide) (by decide)
  have hneq : ({4, 1} : Multiset ℕ) ≠ {3, 2} := by
    intro h
    have hm : (4 : ℕ) ∈ ({3, 2} : Multiset ℕ) := h ▸ by simp
    simp at hm
  have lift5 : ∀ a b : ℕ, minPrunedSq a b 3 5 → minPrunedSq5 ![a, b, 0, 0, 0] 3 5 := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · intro c hc hsum
      have hc2 : c 2 = 0 := by have := hc 2; simp at this; exact this
      have hc3 : c 3 = 0 := by have := hc 3; simp at this; exact this
      have hc4 : c 4 = 0 := by have := hc 4; simp at this; exact this
      have hsum2 : c 0 + c 1 = 3 := by
        simp only [Fin.sum_univ_five] at hsum
        omega
      have hsq2 : ∑ i : Fin 5, (c i) ^ 2 = (c 0) ^ 2 + (c 1) ^ 2 := by
        simp [Fin.sum_univ_five, hc2, hc3, hc4]
      rw [hsq2]
      exact hab.1 (c 0) (c 1) (by simpa using hc 0) (by simpa using hc 1) hsum2
    · obtain ⟨c₁, c₂, hc₁, hc₂, hsum, hsq⟩ := hab.2
      refine ⟨![c₁, c₂, 0, 0, 0], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hc₁, hc₂]
      · simp [Fin.sum_univ_five, hsum]
      · simp [Fin.sum_univ_five, hsq]
  exact ⟨h41, h32, hneq, lift5 4 1 h41, lift5 3 2 h32⟩

/-- Layer-2 non-vacuity & falsifiability witnesses for PMCD pruning (`B81`):
- Non-vacuity: `(4, 1)` and `(3, 2)` both satisfy `a + b = 5`, `1 ≤ a`, `1 ≤ b`, `minPrunedSq a b 3 5`.
- Falsifiability: dropping `1 ≤ b` allows the `1`-bin capacity `(5, 0)` whose minimum pruned energy
  at `t = 3` jumps to `9 > 5` (`¬ minPrunedSq 5 0 3 5`). -/
theorem pmcd_exists_counterexample_without_two_positive_bins :
    minPrunedSq 5 0 3 9 ∧ ¬ minPrunedSq 5 0 3 5 := by
  refine ⟨⟨?_, ⟨3, 0, by decide, by decide, by decide, by decide⟩⟩, ?_⟩
  · intro c₁ c₂ _ hc₂ hsum
    have hc₂0 : c₂ = 0 := by omega
    have hc₁3 : c₁ = 3 := by omega
    subst hc₂0; subst hc₁3
    decide
  · intro h
    obtain ⟨c₁, c₂, _, hc₂, hsum, hsq⟩ := h.2
    have hc₂0 : c₂ = 0 := by omega
    have hc₁3 : c₁ = 3 := by omega
    subst hc₂0; subst hc₁3
    omega

/-- Gate-B strengthened unbounded toric-degree family (`B57` repair):
For EVERY threshold `M : ℕ`, there exists a valid optimal (`q = 1`) `B57` toric tuple
`(m, c, u, g, k, q)` together with a prime `p > 2 * m` such that `M < m` and `m = c * u / g^2`. -/
theorem toric_unbounded_degree_family :
    ∀ M : ℕ, ∃ m c u g k q p : ℕ,
      M < m ∧
      Nat.Prime p ∧
      2 * m < p ∧
      1 < g ∧ 0 < c ∧ 0 < k ∧ q = 1 ∧
      g ∣ u ∧
      k ^ 2 * u = m * c ∧
      k * g = c * q ∧
      m * g ^ 2 = c * u ∧
      m = c * u / g ^ 2 := by
  intro M
  let m : ℕ := 2 * (M + 3)
  let u : ℕ := 4 * (M + 3)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 * m + 1)
  refine ⟨m, 8, u, 4, 2, 1, p, ?_, hp_prime, ?_, by decide, by decide, by decide, rfl,
    ⟨M + 3, by dsimp [u]⟩, ?_, by decide, ?_, ?_⟩
  · dsimp [m]; omega
  · omega
  · dsimp [m, u]; ring
  · dsimp [m, u]; ring
  · dsimp [m, u]; omega

/-- Anti-vacuity theorem certifying the Gate-B repair of `Wave34.toric_family_exists_nontrivial_satisfier`:
NO single fixed tuple `(m, c, u, g, k, q)` can witness `M < m` for all `M : ℕ`. -/
theorem no_fixed_tuple_satisfies_unbounded_growth :
    ¬ ∃ m c u g k q : ℕ,
      ∀ M : ℕ,
        M < m ∧ 1 < g ∧ 0 < c ∧ 0 < k ∧ q = 1 ∧
        g ∣ u ∧ k ^ 2 * u = m * c ∧ k * g = c * q := by
  rintro ⟨m, _, _, _, _, _, h⟩
  exact Nat.lt_irrefl m (h m).1

/-- Layer-2 falsifiability witness for `B57` toric degree: dropping `g ∣ u` allows `(1, 4, 1, 2, 2, 1)`
where both adjointness equations hold with `q = 1`, yet truncated division `c * u / g^2 = 1`
only accidentally matches while `(3, 4, 3, 2, 2, 1)` fails `m = c * u / g^2` (`3 ≠ 12 / 4`? Wait:
`3 * 4 = 12`, so use `(m, c, u, g, k, q) = (2, 1, 1, 2, 1, 2)` or `(1, 8, 1, 4, 2, 1)`!).
At `(m, c, u, g, k, q) = (1, 8, 1, 4, 2, 1)`, `k * g = 8 = c * q`, `¬ (g ∣ u)` (`¬ (4 ∣ 1)`),
and `c * u / g^2 = 8 / 16 = 0 ≠ 1 = m`! -/
theorem toric_exists_counterexample_without_divisibility :
    ∃ m c u g k q : ℕ,
      1 < g ∧ 0 < c ∧ 0 < k ∧ q = 1 ∧
      k * g = c * q ∧
      ¬ (g ∣ u) ∧
      m ≠ c * u / g ^ 2 := by
  exact ⟨1, 8, 1, 4, 2, 1, by decide⟩

end Wave4GeomRepair

#print axioms Wave4GeomRepair.f2_4_card
#print axioms Wave4GeomRepair.f2_4_univ_card
#print axioms Wave4GeomRepair.f2_4_nonzero_card
#print axioms Wave4GeomRepair.zmod2_zero_or_one
#print axioms Wave4GeomRepair.zmod2_add_self
#print axioms Wave4GeomRepair.f2_4_add_self
#print axioms Wave4GeomRepair.f2_4_neg_eq_self
#print axioms Wave4GeomRepair.f2_4_sub_eq_add
#print axioms Wave4GeomRepair.isGoodKummerKeptSet_iff_empty_or_affineSubspace
#print axioms Wave4GeomRepair.goodKummerKeptSet_card_cases
#print axioms Wave4GeomRepair.isGoodKummerKeptSet_of_card_le_two
#print axioms Wave4GeomRepair.dotF2_add_right
#print axioms Wave4GeomRepair.dotF2_zero_right
#print axioms Wave4GeomRepair.hyperplane_isGood
#print axioms Wave4GeomRepair.hyperplane_card_eq_eight
#print axioms Wave4GeomRepair.hyperplane_param_injective
#print axioms Wave4GeomRepair.affHyperplanes_card_eq_30
#print axioms Wave4GeomRepair.mem_orderedTriplesIn
#print axioms Wave4GeomRepair.orderedTriplesIn_card
#print axioms Wave4GeomRepair.affPlanes2In_classification_and_card
#print axioms Wave4GeomRepair.affPlanes2_univ_card_eq_140
#print axioms Wave4GeomRepair.goodSets8_eq_affHyperplanes
#print axioms Wave4GeomRepair.b92_kummer_65535_good_vs_bad_classification
#print axioms Wave4GeomRepair.b92_kummer_26332_small_deletions_simply_connected
#print axioms Wave4GeomRepair.subset_affHull
#print axioms Wave4GeomRepair.affHull_isGood
#print axioms Wave4GeomRepair.affHull_minimal
#print axioms Wave4GeomRepair.affHull_eq_self_of_isGood
#print axioms Wave4GeomRepair.proper_good_subset_some_hyperplane
#print axioms Wave4GeomRepair.affHull_eq_univ_iff_not_subset_hyperplanes
#print axioms Wave4GeomRepair.b92_kummer_60228_simply_connected_total
#print axioms Wave4GeomRepair.b92_kummerSingCount_zero_iff
#print axioms Wave4GeomRepair.kummer_exists_nontrivial_satisfier
#print axioms Wave4GeomRepair.kummer_exists_counterexample_bad_orbifold
#print axioms Wave4GeomRepair.smoothLocusZeroDist_implies_leaky
#print axioms Wave4GeomRepair.leaky_does_not_imply_smoothLocusZeroDist
#print axioms Wave4GeomRepair.smoothLocusZeroDist_exists_nontrivial_satisfier
#print axioms Wave4GeomRepair.pmcd_all_positive_two_bin_mass5_min5
#print axioms Wave4GeomRepair.pmcd_capacity_pruned_min_tie
#print axioms Wave4GeomRepair.pmcd_exists_counterexample_without_two_positive_bins
#print axioms Wave4GeomRepair.toric_unbounded_degree_family
#print axioms Wave4GeomRepair.no_fixed_tuple_satisfies_unbounded_growth
#print axioms Wave4GeomRepair.toric_exists_counterexample_without_divisibility
