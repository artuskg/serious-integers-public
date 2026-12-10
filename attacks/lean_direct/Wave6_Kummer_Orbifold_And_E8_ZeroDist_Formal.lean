import Mathlib
import BombieriLangHeights

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-
Wave6_Kummer_Orbifold_And_E8_ZeroDist_Formal.lean

Offline, uncompiled source candidate.

Supplied:
* Concrete crystallographic group and normal-closure quotient.
* Actual affine-span direction and dimension interfaces.
* Finite census with ordinary decide certificates.
* Positive and negative concrete witnesses.
* Explicit entire curves and imported Hyperbolic.Chain certificates.
* Concrete weighted and crystallographic set quotients.

Not supplied:
* Analytic quotient atlases.
* Identification with the geometric orbifold fundamental group.
* Partial Kummer resolutions and extension across retained exceptional curves.
* Identification with intrinsic Kobayashi pseudodistances.

The imported arithmetic statement is never referenced.
-/

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace Wave6ConcreteGroup

abbrev F2 := ZMod 2
abbrev Lattice := Fin 4 → ℤ
abbrev Nodes := Fin 4 → F2

def Gamma : Type := Lattice × F2

theorem f2_cases (e : F2) : e = 0 ∨ e = 1 := by
  revert e
  decide

def twist (e : F2) (v : Lattice) : Lattice :=
  if e = 0 then v else -v

theorem twist_add (e : F2) (u v : Lattice) :
    twist e (u + v) = twist e u + twist e v := by
  by_cases h : e = 0
  · simp [twist, h]
  · simp [twist, h]
    abel

theorem twist_comp (e d : F2) (v : Lattice) :
    twist (e + d) v = twist e (twist d v) := by
  have h11 : (1 : F2) + 1 = 0 := by decide
  rcases f2_cases e with rfl | rfl <;>
    rcases f2_cases d with rfl | rfl
  · simp [twist]
  · simp [twist]
  · simp [twist]
  · simp [twist, h11]

instance : Group Gamma where
  one := (0, 0)
  mul g h := (g.1 + twist g.2 h.1, g.2 + h.2)
  inv g := (twist (-g.2) (-g.1), -g.2)
  mul_assoc := by
    rintro ⟨u, e⟩ ⟨v, d⟩ ⟨w, c⟩
    change ((u + twist e v) + twist (e + d) w, (e + d) + c) =
      (u + twist e (v + twist d w), e + (d + c))
    simp only [twist_add, twist_comp, add_assoc]
  one_mul := by
    rintro ⟨v, e⟩
    change ((0 : Lattice) + twist 0 v, (0 : F2) + e) = (v, e)
    simp [twist]
  mul_one := by
    rintro ⟨v, e⟩
    change (v + twist e 0, e + (0 : F2)) = (v, e)
    simp [twist]
  inv_mul_cancel := by
    rintro ⟨v, e⟩
    apply Prod.ext
    · change twist (-e) (-v) + twist (-e) v = 0
      rw [← twist_add]
      simp [twist]
    · change -e + e = 0
      exact neg_add_cancel e

@[simp] theorem mul_first (g h : Gamma) :
    (g * h).1 = g.1 + twist g.2 h.1 := rfl

@[simp] theorem mul_second (g h : Gamma) :
    (g * h).2 = g.2 + h.2 := rfl

@[simp] theorem inv_first (g : Gamma) :
    (g⁻¹).1 = twist (-g.2) (-g.1) := rfl

@[simp] theorem inv_second (g : Gamma) :
    (g⁻¹).2 = -g.2 := rfl

@[simp] theorem one_first : (1 : Gamma).1 = 0 := rfl

@[simp] theorem one_second : (1 : Gamma).2 = 0 := rfl

def lift (a : Nodes) : Lattice :=
  fun i => if a i = 0 then 0 else 1

def reflection (a : Nodes) : Gamma := (lift a, 1)

def translation (u : Lattice) : Gamma := (u, 0)

theorem reflection_mul_self (a : Nodes) :
    reflection a * reflection a = 1 := by
  apply Prod.ext
  · change lift a + twist 1 (lift a) = 0
    simp [twist]
  · change (1 : F2) + 1 = 0
    decide

theorem reflection_ne_one (a : Nodes) : reflection a ≠ 1 := by
  intro h
  have hparity : (1 : F2) = 0 := congrArg Prod.snd h
  exact one_ne_zero hparity

theorem reflection_order_two (a : Nodes) : orderOf (reflection a) = 2 := by
  have hpow : reflection a ^ 2 = 1 := by
    simpa only [pow_two] using reflection_mul_self a
  have hd : orderOf (reflection a) ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact False.elim (reflection_ne_one a (orderOf_eq_one_iff.mp h))
  · exact h

theorem conjugate_reflection_product (u : Lattice) (a : Nodes) :
    translation u * reflection a * (translation u)⁻¹ * reflection a =
      translation (u + u) := by
  apply Prod.ext
  · simp only [mul_first, mul_second, inv_first, inv_second]
    simp [translation, reflection, twist]; abel
  · simp only [mul_second, inv_second]
    simp only [translation, reflection]
    decide

def keptNormal (K : Set Nodes) : Subgroup Gamma :=
  Subgroup.normalClosure (reflection '' K)

def keptDirection (K : Set Nodes) (a0 : Nodes) : Submodule F2 Nodes :=
  Submodule.span F2 ((fun a : Nodes => a - a0) '' K)

def unitNode : Nodes := fun i => if i = 0 then 1 else 0

theorem unitNode_ne_zero : unitNode ≠ 0 := by
  intro h
  have hi := congrFun h (0 : Fin 4)
  norm_num [unitNode] at hi

theorem singleton_not_addSubgroup :
    ¬ ∃ H : AddSubgroup Nodes, (H : Set Nodes) = {unitNode} := by
  rintro ⟨H, hH⟩
  have hz : (0 : Nodes) ∈ ({unitNode} : Set Nodes) := by
    rw [← hH]
    exact H.zero_mem
  exact unitNode_ne_zero (Set.mem_singleton_iff.mp hz).symm

def singletonAffineRelation (x y : Nodes) : Prop :=
  x - y ∈ ({unitNode} : Set Nodes)

theorem singletonAffineRelation_not_reflexive :
    ¬ Std.Refl singletonAffineRelation := by
  intro h
  have hz := h.refl (0 : Nodes)
  change (0 : Nodes) - 0 ∈ ({unitNode} : Set Nodes) at hz
  rw [sub_self, Set.mem_singleton_iff] at hz
  exact unitNode_ne_zero hz.symm

theorem node_card : Fintype.card Nodes = 16 := by simp [Nodes, F2]

theorem four_deleted_twelve_kept (D : Finset Nodes) (hD : D.card = 4) :
    (Dᶜ).card = 12 := by
  rw [Finset.card_compl, node_card, hD]

theorem four_deleted_not_contained_in_four_nodes
    (D P : Finset Nodes) (hD : D.card = 4) (hP : P.card ≤ 4) :
    ¬ Dᶜ ⊆ P := by
  intro h
  have hle := Finset.card_le_card h
  have hc := four_deleted_twelve_kept D hD
  omega

def reduceTwo (v : Lattice) : Nodes := fun i => (v i : F2)

@[simp] theorem reduceTwo_zero : reduceTwo 0 = 0 := by
  ext i
  simp [reduceTwo]

theorem reduceTwo_add (u v : Lattice) :
    reduceTwo (u + v) = reduceTwo u + reduceTwo v := by
  ext i
  simp [reduceTwo]

theorem reduceTwo_sub (u v : Lattice) :
    reduceTwo (u - v) = reduceTwo u - reduceTwo v := by
  ext i
  simp [reduceTwo]

theorem node_neg (a : Nodes) : -a = a := by
  have hf : ∀ t : F2, -t = t := by decide
  ext i
  exact hf (a i)

theorem reduceTwo_twist (e : F2) (v : Lattice) :
    reduceTwo (twist e v) = reduceTwo v := by
  by_cases he : e = 0
  · simp [twist, he]
  · have hn : reduceTwo (-v) = -reduceTwo v := by
      ext i
      simp [reduceTwo]
    simp [twist, he, hn, node_neg]

theorem reduceTwo_lift (a : Nodes) : reduceTwo (lift a) = a := by
  have hf : ∀ t : F2,
      (((if t = 0 then (0 : ℤ) else 1) : ℤ) : F2) = t := by decide
  ext i
  exact hf (a i)

theorem translation_mul (u v : Lattice) :
    translation u * translation v = translation (u + v) := by
  apply Prod.ext
  · rw [mul_first]
    simp [translation, twist]
  · rw [mul_second]
    simp [translation]

theorem reflection_pair (a b : Nodes) :
    reflection a * reflection b = translation (lift a - lift b) := by
  apply Prod.ext
  · rw [mul_first]
    simp [reflection, translation, twist, sub_eq_add_neg]
  · rw [mul_second]
    simp only [reflection, translation]
    decide

instance keptNormal_normal (K : Set Nodes) : (keptNormal K).Normal := by
  unfold keptNormal
  infer_instance

theorem kept_reflection_mem (K : Set Nodes) (a : Nodes) (ha : a ∈ K) :
    reflection a ∈ keptNormal K := by
  exact Subgroup.subset_normalClosure (Set.mem_image_of_mem reflection ha)

theorem double_translation_mem (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K)
    (u : Lattice) : translation (u + u) ∈ keptNormal K := by
  have hr := kept_reflection_mem K a0 ha0
  have hc : translation u * reflection a0 * (translation u)⁻¹ ∈ keptNormal K :=
    (inferInstance : (keptNormal K).Normal).conj_mem
      (reflection a0) hr (translation u)
  have hm := (keptNormal K).mul_mem hc hr
  rwa [conjugate_reflection_product] at hm

theorem even_translation_mem (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K)
    (v : Lattice) (hv : reduceTwo v = 0) : translation v ∈ keptNormal K := by
  have he : ∀ i : Fin 4, ∃ u : ℤ, v i = 2 * u := by
    intro i
    have hi : (v i : F2) = 0 := congrFun hv i
    have hd : (2 : ℤ) ∣ v i := by
      simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hi
    obtain ⟨u, hu⟩ := hd
    exact ⟨u, hu⟩
  choose u hu using he
  have hvu : v = u + u := by
    ext i
    change v i = u i + u i
    rw [hu i]
    ring
  rw [hvu]
  exact double_translation_mem K a0 ha0 u

def keptReduction (K : Set Nodes) : Submodule F2 Nodes where
  carrier := {a | ∃ v : Lattice, reduceTwo v = a ∧ translation v ∈ keptNormal K}
  zero_mem' := by
    refine ⟨0, reduceTwo_zero, ?_⟩
    exact (keptNormal K).one_mem
  add_mem' := by
    rintro a b ⟨u, hu, hNu⟩ ⟨v, hv, hNv⟩
    refine ⟨u + v, ?_, ?_⟩
    · rw [reduceTwo_add, hu, hv]
    · rw [← translation_mul]
      exact (keptNormal K).mul_mem hNu hNv
  smul_mem' := by
    intro c a ha
    rcases f2_cases c with rfl | rfl
    · refine ⟨0, ?_, (keptNormal K).one_mem⟩
      simp
    · simpa only [one_smul] using ha

theorem keptDirection_le_reduction (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    keptDirection K a0 ≤ keptReduction K := by
  apply Submodule.span_le.mpr
  rintro a ⟨b, hb, rfl⟩
  refine ⟨lift b - lift a0, ?_, ?_⟩
  · rw [reduceTwo_sub, reduceTwo_lift, reduceTwo_lift]
  · rw [← reflection_pair]
    exact (keptNormal K).mul_mem
      (kept_reflection_mem K b hb) (kept_reflection_mem K a0 ha0)

theorem translation_mem_of_direction (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K)
    (v : Lattice) (hv : reduceTwo v ∈ keptDirection K a0) :
    translation v ∈ keptNormal K := by
  obtain ⟨u, hu, hNu⟩ := keptDirection_le_reduction K a0 ha0 hv
  have hEven : reduceTwo (v - u) = 0 := by
    rw [reduceTwo_sub, hu, sub_self]
  have hNe := even_translation_mem K a0 ha0 (v - u) hEven
  have hm := (keptNormal K).mul_mem hNe hNu
  rw [translation_mul, sub_add_cancel] at hm
  exact hm

def orbifoldMap (K : Set Nodes) (a0 : Nodes) :
    Gamma →* Multiplicative (Nodes ⧸ keptDirection K a0) where
  toFun g := Multiplicative.ofAdd
    ((keptDirection K a0).mkQ (reduceTwo g.1 + g.2 • a0))
  map_one' := by
    change (keptDirection K a0).mkQ (reduceTwo 0 + (0 : F2) • a0) = 0
    simp
  map_mul' := by
    intro g h
    change (keptDirection K a0).mkQ
      (reduceTwo (g.1 + twist g.2 h.1) + (g.2 + h.2) • a0) =
      (keptDirection K a0).mkQ (reduceTwo g.1 + g.2 • a0) +
      (keptDirection K a0).mkQ (reduceTwo h.1 + h.2 • a0)
    rw [← map_add]
    congr 1
    rw [reduceTwo_add, reduceTwo_twist, add_smul]
    abel

theorem orbifoldMap_ker_iff (K : Set Nodes) (a0 : Nodes) (g : Gamma) :
    g ∈ (orbifoldMap K a0).ker ↔
      reduceTwo g.1 + g.2 • a0 ∈ keptDirection K a0 := by
  change (keptDirection K a0).mkQ (reduceTwo g.1 + g.2 • a0) = 0 ↔ _
  change reduceTwo g.1 + g.2 • a0 ∈
    LinearMap.ker (keptDirection K a0).mkQ ↔ _
  rw [Submodule.ker_mkQ]

theorem keptNormal_le_orbifoldMap_ker (K : Set Nodes) (a0 : Nodes) :
    keptNormal K ≤ (orbifoldMap K a0).ker := by
  have hs : reflection '' K ⊆ (orbifoldMap K a0).ker := by
    rintro g ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, orbifoldMap_ker_iff]
    change reduceTwo (lift a) + (1 : F2) • a0 ∈ keptDirection K a0
    rw [reduceTwo_lift, one_smul]
    have hspan : a - a0 ∈ keptDirection K a0 :=
      Submodule.subset_span (Set.mem_image_of_mem (fun b : Nodes => b - a0) ha)
    simpa only [sub_eq_add_neg, node_neg] using hspan
  change Subgroup.normalClosure (reflection '' K) ≤ (orbifoldMap K a0).ker
  exact Subgroup.normalClosure_le_normal hs

theorem orbifoldMap_ker_le_keptNormal (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (orbifoldMap K a0).ker ≤ keptNormal K := by
  intro g hg
  rw [orbifoldMap_ker_iff] at hg
  rcases f2_cases g.2 with he | he
  · have hv : reduceTwo g.1 ∈ keptDirection K a0 := by
      simpa [he] using hg
    have hg_eq : g = translation g.1 := by
      apply Prod.ext
      · rfl
      · exact he
    rw [hg_eq]
    exact translation_mem_of_direction K a0 ha0 g.1 hv
  · have hv : reduceTwo (g.1 - lift a0) ∈ keptDirection K a0 := by
      rw [reduceTwo_sub, reduceTwo_lift, sub_eq_add_neg, node_neg]
      simpa [he] using hg
    have ht := translation_mem_of_direction K a0 ha0 (g.1 - lift a0) hv
    have hr := kept_reflection_mem K a0 ha0
    have hm := (keptNormal K).mul_mem ht hr
    have heq : translation (g.1 - lift a0) * reflection a0 = g := by
      apply Prod.ext
      · rw [mul_first]
        simp [translation, reflection, twist]
      · rw [mul_second]
        simp only [translation, reflection, zero_add]
        exact he.symm
    rwa [heq] at hm

theorem orbifoldMap_ker_eq (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (orbifoldMap K a0).ker = keptNormal K := by
  exact le_antisymm (orbifoldMap_ker_le_keptNormal K a0 ha0)
    (keptNormal_le_orbifoldMap_ker K a0)

theorem orbifoldMap_surjective (K : Set Nodes) (a0 : Nodes) :
    Function.Surjective (orbifoldMap K a0) := by
  intro q
  obtain ⟨a, ha⟩ := (Submodule.mkQ_surjective (keptDirection K a0))
    (Multiplicative.toAdd q)
  refine ⟨translation (lift a), ?_⟩
  change (keptDirection K a0).mkQ (reduceTwo (lift a) + (0 : F2) • a0) =
    Multiplicative.toAdd q
  simpa only [reduceTwo_lift, zero_smul, add_zero] using ha

noncomputable def orbifoldQuotientEquiv (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    Gamma ⧸ keptNormal K ≃* Multiplicative (Nodes ⧸ keptDirection K a0) := by
  suffices ∀ (N : Subgroup Gamma) [N.Normal], N = (orbifoldMap K a0).ker →
      Gamma ⧸ N ≃* Multiplicative (Nodes ⧸ keptDirection K a0) from
    this (keptNormal K) (orbifoldMap_ker_eq K a0 ha0).symm
  rintro N _ rfl
  exact QuotientGroup.quotientKerEquivOfSurjective (orbifoldMap K a0)
    (orbifoldMap_surjective K a0)

theorem keptDirection_le_change_anchor (K : Set Nodes) (a0 b0 : Nodes)
    (ha0 : a0 ∈ K) :
    keptDirection K a0 ≤ keptDirection K b0 := by
  apply Submodule.span_le.mpr
  rintro v ⟨a, ha, rfl⟩
  have ha' : a - b0 ∈ keptDirection K b0 :=
    Submodule.subset_span (Set.mem_image_of_mem (fun b : Nodes => b - b0) ha)
  have ha0' : a0 - b0 ∈ keptDirection K b0 :=
    Submodule.subset_span (Set.mem_image_of_mem (fun b : Nodes => b - b0) ha0)
  have heq : a - a0 = (a - b0) - (a0 - b0) := by abel
  change a - a0 ∈ keptDirection K b0
  rw [heq]
  exact (keptDirection K b0).sub_mem ha' ha0'

theorem keptDirection_independent_anchor (K : Set Nodes) (a0 b0 : Nodes)
    (ha0 : a0 ∈ K) (hb0 : b0 ∈ K) :
    keptDirection K a0 = keptDirection K b0 :=
  le_antisymm (keptDirection_le_change_anchor K a0 b0 ha0)
    (keptDirection_le_change_anchor K b0 a0 hb0)

theorem reflection_mem_keptNormal_iff (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K)
    (b : Nodes) :
    reflection b ∈ keptNormal K ↔ b - a0 ∈ keptDirection K a0 := by
  rw [← orbifoldMap_ker_eq K a0 ha0, orbifoldMap_ker_iff]
  change reduceTwo (lift b) + (1 : F2) • a0 ∈ keptDirection K a0 ↔ _
  simp only [reduceTwo_lift, one_smul, sub_eq_add_neg, node_neg]

theorem quotient_reflection_eq_one_iff (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K)
    (b : Nodes) :
    (QuotientGroup.mk' (keptNormal K)) (reflection b) = 1 ↔
      b - a0 ∈ keptDirection K a0 := by
  have hq : (QuotientGroup.mk' (keptNormal K)) (reflection b) = 1 ↔
      reflection b ∈ keptNormal K :=
    QuotientGroup.eq_one_iff _
  exact hq.trans (reflection_mem_keptNormal_iff K a0 ha0 b)

def affineKeptHull (K : Set Nodes) (a0 : Nodes) : Set Nodes :=
  {b | b - a0 ∈ keptDirection K a0}

theorem kept_subset_affineKeptHull (K : Set Nodes) (a0 : Nodes) :
    K ⊆ affineKeptHull K a0 := by
  intro b hb
  exact Submodule.subset_span
    (Set.mem_image_of_mem (fun a : Nodes => a - a0) hb)

theorem quotient_reflection_ne_one_iff (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K)
    (b : Nodes) :
    (QuotientGroup.mk' (keptNormal K)) (reflection b) ≠ 1 ↔
      b ∉ affineKeptHull K a0 :=
  not_congr (quotient_reflection_eq_one_iff K a0 ha0 b)

theorem all_deleted_reflections_survive_iff (K : Set Nodes) (a0 : Nodes)
    (ha0 : a0 ∈ K) :
    (∀ b : Nodes, b ∉ K →
      (QuotientGroup.mk' (keptNormal K)) (reflection b) ≠ 1) ↔
      K = affineKeptHull K a0 := by
  constructor
  · intro hs
    apply Set.Subset.antisymm (kept_subset_affineKeptHull K a0)
    intro b hb
    by_contra hbk
    exact hs b hbk ((quotient_reflection_eq_one_iff K a0 ha0 b).2 hb)
  · intro hK b hbk hzero
    have hh : b ∈ affineKeptHull K a0 :=
      (quotient_reflection_eq_one_iff K a0 ha0 b).1 hzero
    rw [hK] at hbk
    exact hbk hh

def affineClosed (K : Set Nodes) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x - y + z ∈ K

theorem affineKeptHull_closed (K : Set Nodes) (a0 : Nodes) :
    affineClosed (affineKeptHull K a0) := by
  intro x hx y hy z hz
  change x - y + z - a0 ∈ keptDirection K a0
  have heq : x - y + z - a0 = (x - a0) - (y - a0) + (z - a0) := by abel
  rw [heq]
  exact (keptDirection K a0).add_mem
    ((keptDirection K a0).sub_mem hx hy) hz

def translatedAffineClosed (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K)
    (hK : affineClosed K) : Submodule F2 Nodes where
  carrier := {v | a0 + v ∈ K}
  zero_mem' := by simpa using ha0
  add_mem' := by
    intro u v hu hv
    have h := hK (a0 + u) hu a0 ha0 (a0 + v) hv
    have heq : (a0 + u) - a0 + (a0 + v) = a0 + (u + v) := by abel
    rwa [heq] at h
  smul_mem' := by
    intro c v hv
    rcases f2_cases c with rfl | rfl
    · simpa using ha0
    · simpa using hv

theorem affineClosed_eq_hull (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K)
    (hK : affineClosed K) : K = affineKeptHull K a0 := by
  apply Set.Subset.antisymm (kept_subset_affineKeptHull K a0)
  have hspan : keptDirection K a0 ≤ translatedAffineClosed K a0 ha0 hK := by
    apply Submodule.span_le.mpr
    rintro v ⟨b, hb, rfl⟩
    change a0 + (b - a0) ∈ K
    have heq : a0 + (b - a0) = b := by abel
    rwa [heq]
  intro b hb
  have h := hspan hb
  change a0 + (b - a0) ∈ K at h
  have heq : a0 + (b - a0) = b := by abel
  rwa [heq] at h

theorem affineClosed_iff_eq_hull (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    affineClosed K ↔ K = affineKeptHull K a0 := by
  constructor
  · exact affineClosed_eq_hull K a0 ha0
  · intro h
    rw [h]
    exact affineKeptHull_closed K a0

theorem all_deleted_reflections_survive_iff_affineClosed
    (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (∀ b : Nodes, b ∉ K →
      (QuotientGroup.mk' (keptNormal K)) (reflection b) ≠ 1) ↔
      affineClosed K :=
  (all_deleted_reflections_survive_iff K a0 ha0).trans
    (affineClosed_iff_eq_hull K a0 ha0).symm

def integerTranslation (n : ℤ) : Gamma :=
  translation (fun i => if i = 0 then n else 0)

theorem integerTranslation_injective : Function.Injective integerTranslation := by
  intro m n h
  have hi := congrArg (fun g : Gamma => g.1 (0 : Fin 4)) h
  simpa [integerTranslation, translation] using hi

theorem gamma_infinite : Infinite Gamma :=
  Infinite.of_injective integerTranslation integerTranslation_injective

theorem nodes_finrank : Module.finrank F2 Nodes = 4 := by
  simp [Nodes, F2]

theorem quotient_finrank (K : Set Nodes) (a0 : Nodes) :
    Module.finrank F2 (Nodes ⧸ keptDirection K a0) =
      4 - Module.finrank F2 (keptDirection K a0) := by
  have h := Submodule.finrank_quotient_add_finrank (keptDirection K a0)
  rw [nodes_finrank] at h
  omega

noncomputable def quotientCoordinatesLinear (K : Set Nodes) (a0 : Nodes) :
    (Nodes ⧸ keptDirection K a0) ≃ₗ[F2]
      (Fin (4 - Module.finrank F2 (keptDirection K a0)) → F2) := by
  rw [← quotient_finrank K a0]
  exact (Module.finBasis F2 (Nodes ⧸ keptDirection K a0)).equivFun

noncomputable def quotientCoordinates (K : Set Nodes) (a0 : Nodes) :
    Multiplicative (Nodes ⧸ keptDirection K a0) ≃*
      Multiplicative (Fin (4 - Module.finrank F2 (keptDirection K a0)) → F2) where
  toFun q := Multiplicative.ofAdd
    (quotientCoordinatesLinear K a0 (Multiplicative.toAdd q))
  invFun v := Multiplicative.ofAdd
    ((quotientCoordinatesLinear K a0).symm (Multiplicative.toAdd v))
  left_inv q := by
    change (quotientCoordinatesLinear K a0).symm
      (quotientCoordinatesLinear K a0 (Multiplicative.toAdd q)) =
        Multiplicative.toAdd q
    exact (quotientCoordinatesLinear K a0).symm_apply_apply _
  right_inv v := by
    change quotientCoordinatesLinear K a0
      ((quotientCoordinatesLinear K a0).symm (Multiplicative.toAdd v)) =
        Multiplicative.toAdd v
    exact (quotientCoordinatesLinear K a0).apply_symm_apply _
  map_mul' q r := by
    change quotientCoordinatesLinear K a0
      (Multiplicative.toAdd q + Multiplicative.toAdd r) =
        quotientCoordinatesLinear K a0 (Multiplicative.toAdd q) +
        quotientCoordinatesLinear K a0 (Multiplicative.toAdd r)
    exact (quotientCoordinatesLinear K a0).map_add _ _

noncomputable def orbifoldVectorEquiv (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    Gamma ⧸ keptNormal K ≃*
      Multiplicative (Fin (4 - Module.finrank F2 (keptDirection K a0)) → F2) :=
  (orbifoldQuotientEquiv K a0 ha0).trans (quotientCoordinates K a0)

theorem orbifoldQuotient_card (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    Nat.card (Gamma ⧸ keptNormal K) =
      2 ^ (4 - Module.finrank F2 (keptDirection K a0)) := by
  calc
    Nat.card (Gamma ⧸ keptNormal K) =
      Nat.card (Multiplicative
        (Fin (4 - Module.finrank F2 (keptDirection K a0)) → F2)) :=
      Nat.card_congr (orbifoldVectorEquiv K a0 ha0).toEquiv
    _ = 2 ^ (4 - Module.finrank F2 (keptDirection K a0)) := by
      change Nat.card (Fin (4 - Module.finrank F2 (keptDirection K a0)) → F2) = _
      simp [Nat.card_eq_fintype_card, F2]

theorem orbifoldQuotient_subsingleton_iff (K : Set Nodes) (a0 : Nodes)
    (ha0 : a0 ∈ K) :
    Subsingleton (Gamma ⧸ keptNormal K) ↔ keptDirection K a0 = ⊤ := by
  let e := orbifoldQuotientEquiv K a0 ha0
  constructor
  · intro hsub
    apply top_unique
    intro a _
    have he : e.symm
        (Multiplicative.ofAdd ((keptDirection K a0).mkQ a)) = e.symm 1 :=
      @Subsingleton.elim _ hsub _ _
    have hz : (keptDirection K a0).mkQ a = 0 := e.symm.injective he
    have hk : a ∈ LinearMap.ker (keptDirection K a0).mkQ := hz
    simpa only [Submodule.ker_mkQ] using hk
  · intro htop
    have hz : ∀ q : Multiplicative (Nodes ⧸ keptDirection K a0), q = 1 := by
      intro q
      obtain ⟨a, ha⟩ := (Submodule.mkQ_surjective (keptDirection K a0))
        (Multiplicative.toAdd q)
      change Multiplicative.toAdd q = 0
      rw [← ha]
      change a ∈ LinearMap.ker (keptDirection K a0).mkQ
      rw [Submodule.ker_mkQ, htop]
      trivial
    exact ⟨fun x y => e.injective ((hz (e x)).trans (hz (e y)).symm)⟩

theorem keptDirection_singleton (a0 : Nodes) :
    keptDirection ({a0} : Set Nodes) a0 = ⊥ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro a ⟨b, hb, rfl⟩
    have hb' : b = a0 := Set.mem_singleton_iff.mp hb
    subst b
    simp
  · exact bot_le

theorem singleton_quotient_card (a0 : Nodes) :
    Nat.card (Gamma ⧸ keptNormal ({a0} : Set Nodes)) = 16 := by
  rw [orbifoldQuotient_card ({a0} : Set Nodes) a0 (by simp),
    keptDirection_singleton, finrank_bot]
  norm_num

def coordinateNode (i : Fin 4) : Nodes := fun j => if j = i then 1 else 0

def simplexKept : Finset Nodes :=
  {0, coordinateNode 0, coordinateNode 1, coordinateNode 2, coordinateNode 3}

def triangleKept : Finset Nodes := {0, coordinateNode 0, coordinateNode 1}

theorem coordinate_decomposition (a : Nodes) :
    a = ∑ i : Fin 4, a i • coordinateNode i := by
  ext j
  fin_cases j <;> simp [coordinateNode]

theorem simplex_direction_top :
    keptDirection (simplexKept : Set Nodes) 0 = ⊤ := by
  have hb : ∀ i : Fin 4,
      coordinateNode i ∈ keptDirection (simplexKept : Set Nodes) 0 := by
    intro i
    apply Submodule.subset_span
    refine ⟨coordinateNode i, ?_, by simp⟩
    fin_cases i <;> simp [simplexKept]
  apply top_unique
  intro a ha
  rw [coordinate_decomposition a]
  exact (keptDirection (simplexKept : Set Nodes) 0).sum_mem
    (fun i _ => (keptDirection (simplexKept : Set Nodes) 0).smul_mem (a i) (hb i))

theorem simplex_card : simplexKept.card = 5 := by decide

theorem simplex_bad_parallelogram :
    coordinateNode 0 ∈ simplexKept ∧
    (0 : Nodes) ∈ simplexKept ∧
    coordinateNode 1 ∈ simplexKept ∧
    coordinateNode 0 - 0 + coordinateNode 1 ∉ simplexKept := by decide

theorem simplex_quotient_trivial :
    Subsingleton (Gamma ⧸ keptNormal (simplexKept : Set Nodes)) :=
  (orbifoldQuotient_subsingleton_iff
    (simplexKept : Set Nodes) 0 (by simp [simplexKept])).2
    simplex_direction_top

theorem simplex_quotient_card :
    Nat.card (Gamma ⧸ keptNormal (simplexKept : Set Nodes)) = 1 := by
  rw [orbifoldQuotient_card (simplexKept : Set Nodes) 0 (by simp [simplexKept]),
    simplex_direction_top, finrank_top, nodes_finrank]
  norm_num

def coordinatePlane : Submodule F2 Nodes where
  carrier := {a | a 2 = 0 ∧ a 3 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    constructor
    · simp [ha.1, hb.1]
    · simp [ha.2, hb.2]
  smul_mem' := by
    intro c a ha
    constructor
    · simp [ha.1]
    · simp [ha.2]

def planeLinearEquiv : coordinatePlane ≃ₗ[F2] (F2 × F2) where
  toFun a := (a.1 0, a.1 1)
  invFun p := ⟨(fun i => if i = 0 then p.1 else if i = 1 then p.2 else 0), by
    constructor <;> norm_num⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    fin_cases i
    · simp
    · simp
    · change 0 = a.1 2
      exact a.2.1.symm
    · change 0 = a.1 3
      exact a.2.2.symm
  right_inv p := by
    apply Prod.ext <;> simp
  map_add' a b := rfl
  map_smul' c a := rfl

theorem coordinatePlane_finrank : Module.finrank F2 coordinatePlane = 2 := by
  simpa using planeLinearEquiv.finrank_eq

theorem triangle_direction_plane :
    keptDirection (triangleKept : Set Nodes) 0 = coordinatePlane := by
  have hb : ∀ i : Fin 4, i = 0 ∨ i = 1 →
      coordinateNode i ∈ keptDirection (triangleKept : Set Nodes) 0 := by
    intro i hi
    apply Submodule.subset_span
    refine ⟨coordinateNode i, ?_, by simp⟩
    rcases hi with rfl | rfl <;> simp [triangleKept]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro a ⟨b, hbK, rfl⟩
    have hb' : b = 0 ∨ b = coordinateNode 0 ∨ b = coordinateNode 1 := by
      simpa [triangleKept] using hbK
    rcases hb' with rfl | rfl | rfl <;>
      norm_num [coordinatePlane, coordinateNode]
  · intro a ha
    have hdecomp : a = a 0 • coordinateNode 0 + a 1 • coordinateNode 1 := by
      ext i
      fin_cases i
      · simp [coordinateNode]
      · simp [coordinateNode]
      · simpa [coordinateNode] using ha.1
      · simpa [coordinateNode] using ha.2
    rw [hdecomp]
    exact (keptDirection (triangleKept : Set Nodes) 0).add_mem
      ((keptDirection (triangleKept : Set Nodes) 0).smul_mem
        (a 0) (hb 0 (Or.inl rfl)))
      ((keptDirection (triangleKept : Set Nodes) 0).smul_mem
        (a 1) (hb 1 (Or.inr rfl)))

theorem triangle_card : triangleKept.card = 3 := by decide

theorem triangle_bad_parallelogram :
    coordinateNode 0 ∈ triangleKept ∧
    (0 : Nodes) ∈ triangleKept ∧
    coordinateNode 1 ∈ triangleKept ∧
    coordinateNode 0 - 0 + coordinateNode 1 ∉ triangleKept := by decide

theorem triangle_affine_dimension :
    Module.finrank F2 (keptDirection (triangleKept : Set Nodes) 0) = 2 := by
  rw [triangle_direction_plane, coordinatePlane_finrank]

theorem triangle_quotient_card :
    Nat.card (Gamma ⧸ keptNormal (triangleKept : Set Nodes)) = 4 := by
  have h := orbifoldQuotient_card
    (triangleKept : Set Nodes) 0 (by simp [triangleKept])
  simpa [triangle_affine_dimension] using h

theorem triangle_deleted_card : (triangleKeptᶜ).card = 13 := by
  rw [Finset.card_compl, node_card, triangle_card]

theorem triangle_not_affineClosed : ¬ affineClosed (triangleKept : Set Nodes) := by
  intro h
  have hw := triangle_bad_parallelogram
  exact hw.2.2.2 (h _ hw.1 0 hw.2.1 _ hw.2.2.1)

theorem simplex_not_affineClosed : ¬ affineClosed (simplexKept : Set Nodes) := by
  intro h
  have hw := simplex_bad_parallelogram
  exact hw.2.2.2 (h _ hw.1 0 hw.2.1 _ hw.2.2.1)

theorem simplex_deleted_card : (simplexKeptᶜ).card = 11 := by
  rw [Finset.card_compl, node_card, simplex_card]

theorem triangle_kills_deleted_reflection :
    coordinateNode 0 + coordinateNode 1 ∉ triangleKept ∧
      (QuotientGroup.mk' (keptNormal (triangleKept : Set Nodes)))
        (reflection (coordinateNode 0 + coordinateNode 1)) = 1 := by
  constructor
  · simpa using triangle_bad_parallelogram.2.2.2
  · apply (quotient_reflection_eq_one_iff
      (triangleKept : Set Nodes) 0 (by simp [triangleKept]) _).2
    rw [triangle_direction_plane]
    norm_num [coordinatePlane, coordinateNode]

theorem simplex_kills_deleted_reflection :
    coordinateNode 0 + coordinateNode 1 ∉ simplexKept ∧
      (QuotientGroup.mk' (keptNormal (simplexKept : Set Nodes)))
        (reflection (coordinateNode 0 + coordinateNode 1)) = 1 := by
  constructor
  · simpa using simplex_bad_parallelogram.2.2.2
  · exact @Subsingleton.elim _ simplex_quotient_trivial _ _

def planeKept : Finset Nodes :=
  Finset.univ.filter (fun a => a 2 = 0 ∧ a 3 = 0)

theorem planeKept_card : planeKept.card = 4 := by decide

theorem plane_deleted_card : (planeKeptᶜ).card = 12 := by
  rw [Finset.card_compl, node_card, planeKept_card]

theorem planeKept_zero : (0 : Nodes) ∈ planeKept := by
  simp [planeKept]

theorem planeKept_affineClosed : affineClosed (planeKept : Set Nodes) := by
  intro x hx y hy z hz
  have hx' : x 2 = 0 ∧ x 3 = 0 := by simpa [planeKept] using hx
  have hy' : y 2 = 0 ∧ y 3 = 0 := by simpa [planeKept] using hy
  have hz' : z 2 = 0 ∧ z 3 = 0 := by simpa [planeKept] using hz
  simp [planeKept, hx'.1, hx'.2, hy'.1, hy'.2, hz'.1, hz'.2]

theorem plane_direction_plane :
    keptDirection (planeKept : Set Nodes) 0 = coordinatePlane := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro a ⟨b, hb, rfl⟩
    have hb' : b ∈ coordinatePlane := by
      simpa [planeKept, coordinatePlane] using hb
    simpa using hb'
  · intro a ha
    apply Submodule.subset_span
    refine ⟨a, ?_, by simp⟩
    simpa [planeKept, coordinatePlane] using ha

theorem plane_affine_dimension :
    Module.finrank F2 (keptDirection (planeKept : Set Nodes) 0) = 2 := by
  rw [plane_direction_plane, coordinatePlane_finrank]

theorem plane_quotient_card :
    Nat.card (Gamma ⧸ keptNormal (planeKept : Set Nodes)) = 4 := by
  have h := orbifoldQuotient_card (planeKept : Set Nodes) 0 planeKept_zero
  simpa [plane_affine_dimension] using h

theorem plane_all_deleted_reflections_survive :
    ∀ b : Nodes, b ∉ (planeKept : Set Nodes) →
      (QuotientGroup.mk' (keptNormal (planeKept : Set Nodes))) (reflection b) ≠ 1 :=
  (all_deleted_reflections_survive_iff_affineClosed
    (planeKept : Set Nodes) 0 planeKept_zero).2 planeKept_affineClosed

def affineSubspaceOfClosed (K : Set Nodes) (hK : affineClosed K) :
    AffineSubspace F2 Nodes where
  carrier := K
  smul_vsub_vadd_mem' c {x y z} hx hy hz := by
    rcases f2_cases c with rfl | rfl
    · simpa only [zero_smul, zero_vadd] using hz
    · simpa only [vsub_eq_sub, vadd_eq_add, one_smul] using hK x hx y hy z hz

theorem affineSubspace_affineClosed (A : AffineSubspace F2 Nodes) :
    affineClosed (A : Set Nodes) := by
  intro x hx y hy z hz
  simpa only [vsub_eq_sub, vadd_eq_add, one_smul, SetLike.mem_coe] using
    A.smul_vsub_vadd_mem (1 : F2) hx hy hz

theorem affineClosed_iff_affineSubspace (K : Set Nodes) :
    affineClosed K ↔ ∃ A : AffineSubspace F2 Nodes, (A : Set Nodes) = K := by
  constructor
  · intro hK
    exact ⟨affineSubspaceOfClosed K hK, rfl⟩
  · rintro ⟨A, rfl⟩
    exact affineSubspace_affineClosed A

def affineHullSubspace (K : Set Nodes) (a0 : Nodes) : AffineSubspace F2 Nodes :=
  affineSubspaceOfClosed (affineKeptHull K a0) (affineKeptHull_closed K a0)

theorem affineHull_minimal (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K)
    (A : AffineSubspace F2 Nodes) (hKA : K ⊆ (A : Set Nodes)) :
    affineHullSubspace K a0 ≤ A := by
  have hm : keptDirection K a0 ≤ keptDirection (A : Set Nodes) a0 :=
    Submodule.span_mono (Set.image_mono hKA)
  have hA : (A : Set Nodes) = affineKeptHull (A : Set Nodes) a0 :=
    affineClosed_eq_hull (A : Set Nodes) a0 (hKA ha0) (affineSubspace_affineClosed A)
  intro b hb
  have h : b ∈ affineKeptHull (A : Set Nodes) a0 := hm hb
  rwa [← hA] at h

theorem affineSpan_eq_affineHullSubspace (K : Set Nodes) (a0 : Nodes)
    (ha0 : a0 ∈ K) :
    affineSpan F2 K = affineHullSubspace K a0 := by
  apply le_antisymm
  · exact (affineSpan_le).2 (kept_subset_affineKeptHull K a0)
  · exact affineHull_minimal K a0 ha0 (affineSpan F2 K) (subset_affineSpan F2 K)

theorem affineSpan_coe_eq_hull (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (affineSpan F2 K : Set Nodes) = affineKeptHull K a0 := by
  rw [affineSpan_eq_affineHullSubspace K a0 ha0]
  rfl

theorem affineHullSubspace_direction (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (affineHullSubspace K a0).direction = keptDirection K a0 := by
  have h0 : a0 ∈ affineHullSubspace K a0 :=
    kept_subset_affineKeptHull K a0 ha0
  apply le_antisymm
  · intro v hv
    have hp : v +ᵥ a0 ∈ affineHullSubspace K a0 :=
      (affineHullSubspace K a0).vadd_mem_of_mem_direction hv h0
    change v + a0 - a0 ∈ keptDirection K a0 at hp
    simpa using hp
  · apply Submodule.span_le.mpr
    rintro v ⟨a, ha, rfl⟩
    have hA : a ∈ affineHullSubspace K a0 :=
      kept_subset_affineKeptHull K a0 ha
    exact (affineHullSubspace K a0).vsub_mem_direction hA h0

theorem affineSpan_direction_eq (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (affineSpan F2 K).direction = keptDirection K a0 := by
  rw [affineSpan_eq_affineHullSubspace K a0 ha0]
  exact affineHullSubspace_direction K a0 ha0

noncomputable def orbifoldAffineDimensionEquiv (K : Set Nodes) (a0 : Nodes)
    (ha0 : a0 ∈ K) :
    Gamma ⧸ keptNormal K ≃*
      Multiplicative
        (Fin (4 - Module.finrank F2 (affineSpan F2 K).direction) → F2) := by
  rw [affineSpan_direction_eq K a0 ha0]
  exact orbifoldVectorEquiv K a0 ha0

theorem orbifoldAffineDimension_card (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    Nat.card (Gamma ⧸ keptNormal K) =
      2 ^ (4 - Module.finrank F2 (affineSpan F2 K).direction) := by
  rw [affineSpan_direction_eq K a0 ha0]
  exact orbifoldQuotient_card K a0 ha0

theorem all_deleted_reflections_survive_iff_affineSubspace
    (K : Set Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (∀ b : Nodes, b ∉ K →
      (QuotientGroup.mk' (keptNormal K)) (reflection b) ≠ 1) ↔
      ∃ A : AffineSubspace F2 Nodes, (A : Set Nodes) = K :=
  (all_deleted_reflections_survive_iff_affineClosed K a0 ha0).trans
    (affineClosed_iff_affineSubspace K)

end Wave6ConcreteGroup

namespace Wave6ConcreteGroup

theorem keptNormal_empty : keptNormal (∅ : Set Nodes) = ⊥ := by
  simp [keptNormal]

noncomputable def emptyQuotientEquiv :
    Gamma ⧸ keptNormal (∅ : Set Nodes) ≃* Gamma := by
  have hk : keptNormal (∅ : Set Nodes) = (MonoidHom.id Gamma).ker := by
    rw [keptNormal_empty]
    ext g
    simp
  suffices ∀ (N : Subgroup Gamma) [N.Normal], N = (MonoidHom.id Gamma).ker →
      Gamma ⧸ N ≃* Gamma from this _ hk
  rintro N _ rfl
  exact QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.id Gamma)
    (fun g => ⟨g, rfl⟩)

theorem empty_quotient_infinite :
    Infinite (Gamma ⧸ keptNormal (∅ : Set Nodes)) :=
  @Infinite.of_injective _ _ gamma_infinite emptyQuotientEquiv.symm
    emptyQuotientEquiv.symm.injective

theorem empty_all_reflections_survive (b : Nodes) :
    (QuotientGroup.mk' (keptNormal (∅ : Set Nodes))) (reflection b) ≠ 1 := by
  intro h
  have hm : reflection b ∈ keptNormal (∅ : Set Nodes) :=
    (QuotientGroup.eq_one_iff _).mp h
  rw [keptNormal_empty] at hm
  exact reflection_ne_one b (by simpa using hm)

theorem all_deleted_reflections_survive_iff_affineSubspace_all (K : Set Nodes) :
    (∀ b : Nodes, b ∉ K →
      (QuotientGroup.mk' (keptNormal K)) (reflection b) ≠ 1) ↔
      ∃ A : AffineSubspace F2 Nodes, (A : Set Nodes) = K := by
  classical
  by_cases hK : K.Nonempty
  · obtain ⟨a0, ha0⟩ := hK
    exact all_deleted_reflections_survive_iff_affineSubspace K a0 ha0
  · have he : K = ∅ := by
      ext b
      constructor
      · intro hb
        exact False.elim (hK ⟨b, hb⟩)
      · intro hb
        exact False.elim hb
    subst K
    constructor
    · intro _
      exact ⟨⊥, rfl⟩
    · intro _ b _
      exact empty_all_reflections_survive b

end Wave6ConcreteGroup

namespace Wave6FiniteWitnesses

abbrev F := ZMod 2
abbrev V := Fin 4 → F

theorem f_cases (c : F) : c = 0 ∨ c = 1 := by
  revert c
  decide

def TernaryClosed (K : Finset V) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a - b + c ∈ K

def affineSubspaceOfTernaryClosed
    (K : Finset V) (hK : TernaryClosed K) : AffineSubspace F V where
  carrier := (K : Set V)
  smul_vsub_vadd_mem' c {p₁ p₂ p₃} h₁ h₂ h₃ := by
    change p₁ ∈ K at h₁
    change p₂ ∈ K at h₂
    change p₃ ∈ K at h₃
    change c • (p₁ - p₂) + p₃ ∈ K
    rcases f_cases c with rfl | rfl
    · simpa only [zero_smul, zero_add] using h₃
    · simpa only [one_smul] using hK p₁ h₁ p₂ h₂ p₃ h₃

theorem ternaryClosed_iff_affineSubspace (K : Finset V) :
    TernaryClosed K ↔
      ∃ A : AffineSubspace F V, (A : Set V) = (K : Set V) := by
  constructor
  · intro hK
    exact ⟨affineSubspaceOfTernaryClosed K hK, rfl⟩
  · rintro ⟨A, hA⟩
    intro p₁ h₁ p₂ h₂ p₃ h₃
    have h₁A : p₁ ∈ A := by
      change p₁ ∈ (A : Set V)
      rw [hA]
      exact h₁
    have h₂A : p₂ ∈ A := by
      change p₂ ∈ (A : Set V)
      rw [hA]
      exact h₂
    have h₃A : p₃ ∈ A := by
      change p₃ ∈ (A : Set V)
      rw [hA]
      exact h₃
    have hm := A.smul_vsub_vadd_mem (1 : F) h₁A h₂A h₃A
    change (1 : F) • (p₁ - p₂) + p₃ ∈ (A : Set V) at hm
    rw [hA] at hm
    simpa only [one_smul, Finset.mem_coe] using hm

end Wave6FiniteWitnesses

namespace Wave6FiniteCensus

open Wave6FiniteWitnesses

def BinaryClosed (S : Finset V) : Prop :=
  0 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S

def spanStep (S : Finset V) (v : V) : Finset V :=
  S ∪ S.image (fun x => x + v)

theorem twice_eq_zero : ∀ v : V, v + v = 0 := by
  intro v
  funext i
  exact (by decide : ∀ x : F, x + x = 0) (v i)

theorem neg_eq_self : ∀ v : V, -v = v := by
  intro v
  funext i
  exact (by decide : ∀ x : F, -x = x) (v i)

theorem spanStep_closed (S : Finset V) (v : V) (hS : BinaryClosed S) :
    BinaryClosed (spanStep S v) := by
  constructor
  · exact Finset.mem_union.mpr (Or.inl hS.1)
  · intro x hx y hy
    change x ∈ S ∪ S.image (fun z => z + v) at hx
    change y ∈ S ∪ S.image (fun z => z + v) at hy
    change x + y ∈ S ∪ S.image (fun z => z + v)
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_union.mpr (Or.inl (hS.2 x hx y hy))
      · rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
        apply Finset.mem_union.mpr
        right
        exact Finset.mem_image.mpr ⟨x + y', hS.2 x hx y' hy', by abel⟩
    · rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_union.mp hy with hy | hy
      · apply Finset.mem_union.mpr
        right
        exact Finset.mem_image.mpr ⟨x' + y, hS.2 x' hx' y hy, by abel⟩
      · rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
        have he : (x' + v) + (y' + v) = x' + y' := by
          calc
            (x' + v) + (y' + v) = (x' + y') + (v + v) := by abel
            _ = x' + y' := by rw [twice_eq_zero v, add_zero]
        rw [he]
        exact Finset.mem_union.mpr (Or.inl (hS.2 x' hx' y' hy'))

theorem subset_spanStep (S : Finset V) (v : V) : S ⊆ spanStep S v := by
  intro x hx
  exact Finset.mem_union.mpr (Or.inl hx)

theorem generator_mem_spanStep (S : Finset V) (v : V) (h0 : 0 ∈ S) :
    v ∈ spanStep S v := by
  apply Finset.mem_union.mpr
  right
  exact Finset.mem_image.mpr ⟨0, h0, zero_add v⟩

theorem spanStep_minimal (S : Finset V) (v : V) (A : Submodule F V)
    (hS : (S : Set V) ⊆ (A : Set V)) (hv : v ∈ A) :
    (spanStep S v : Set V) ⊆ (A : Set V) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hS hx
  · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact A.add_mem (hS hy) hv

def spanAux (S : Finset V) : List V → Finset V
  | [] => S
  | v :: vs => spanAux (spanStep S v) vs

theorem spanAux_closed (S : Finset V) (vs : List V) (hS : BinaryClosed S) :
    BinaryClosed (spanAux S vs) := by
  revert hS
  induction vs generalizing S with
  | nil => intro hS; exact hS
  | cons v vs ih =>
      intro hS
      exact ih (spanStep S v) (spanStep_closed S v hS)

theorem subset_spanAux (S : Finset V) (vs : List V) : S ⊆ spanAux S vs := by
  induction vs generalizing S with
  | nil => exact fun _ hx => hx
  | cons v vs ih =>
      intro x hx
      exact ih (spanStep S v) (subset_spanStep S v hx)

theorem generators_mem_spanAux (S : Finset V) (vs : List V)
    (hS : BinaryClosed S) : ∀ v ∈ vs, v ∈ spanAux S vs := by
  revert hS
  induction vs generalizing S with
  | nil => simp
  | cons v vs ih =>
      intro hS x hx
      rcases List.mem_cons.mp hx with h | h
      · subst x
        exact subset_spanAux (spanStep S v) vs
          (generator_mem_spanStep S v hS.1)
      · exact ih (spanStep S v) (spanStep_closed S v hS) x h

theorem spanAux_minimal (S : Finset V) (vs : List V) (A : Submodule F V)
    (hS : (S : Set V) ⊆ (A : Set V)) (hvs : ∀ v ∈ vs, v ∈ A) :
    (spanAux S vs : Set V) ⊆ (A : Set V) := by
  revert hS hvs
  induction vs generalizing S with
  | nil => intro hS hvs; exact hS
  | cons v vs ih =>
      intro hS hvs
      apply ih (spanStep S v)
      · exact spanStep_minimal S v A hS (hvs v (by simp))
      · intro x hx
        exact hvs x (List.mem_cons_of_mem v hx)

def binarySubmodule (S : Finset V) (hS : BinaryClosed S) : Submodule F V where
  carrier := (S : Set V)
  zero_mem' := hS.1
  add_mem' := by
    intro x y hx hy
    exact hS.2 x hx y hy
  smul_mem' := by
    intro c x hx
    rcases f_cases c with rfl | rfl
    · simpa only [zero_smul, Finset.mem_coe] using hS.1
    · simpa only [one_smul] using hx

theorem singleton_zero_closed : BinaryClosed ({0} : Finset V) := by
  refine ⟨Finset.mem_singleton_self 0, ?_⟩
  intro x hx y hy
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, add_zero]
  exact Finset.mem_singleton_self 0

def affineHullOfList : List V → Finset V
  | [] => ∅
  | a :: xs =>
      (spanAux {0} (xs.map (fun x => x - a))).image (fun v => v + a)

theorem translate_binary_closed (S : Finset V) (hS : BinaryClosed S) (a : V) :
    TernaryClosed (S.image (fun v => v + a)) := by
  intro x hx y hy z hz
  rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
  rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
  rcases Finset.mem_image.mp hz with ⟨z', hz', rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨x' + y' + z', hS.2 (x' + y') (hS.2 x' hx' y' hy') z' hz', ?_⟩
  calc
    (x' + y' + z') + a = (x' - y' + z') + a := by
      rw [sub_eq_add_neg, neg_eq_self y']
    _ = (x' + a) - (y' + a) + (z' + a) := by abel

theorem affineHullOfList_closed (xs : List V) :
    TernaryClosed (affineHullOfList xs) := by
  cases xs with
  | nil => simp [affineHullOfList, TernaryClosed]
  | cons a xs =>
      exact translate_binary_closed _
        (spanAux_closed {0} _ singleton_zero_closed) a

theorem mem_affineHullOfList (xs : List V) :
    ∀ x ∈ xs, x ∈ affineHullOfList xs := by
  cases xs with
  | nil => simp
  | cons a xs =>
      intro x hx
      change x ∈
        (spanAux {0} (xs.map (fun y => y - a))).image (fun v => v + a)
      rcases List.mem_cons.mp hx with h | h
      · subst x
        exact Finset.mem_image.mpr
          ⟨0, (spanAux_closed {0} _ singleton_zero_closed).1, zero_add a⟩
      · apply Finset.mem_image.mpr
        refine ⟨x - a, ?_, sub_add_cancel x a⟩
        apply generators_mem_spanAux {0} _ singleton_zero_closed
        exact List.mem_map.mpr ⟨x, h, rfl⟩

def linearAt (A : AffineSubspace F V) (a : V) (ha : a ∈ A) : Submodule F V where
  carrier := {v | v + a ∈ A}
  zero_mem' := by
    change (0 : V) + a ∈ A
    simpa only [zero_add] using ha
  add_mem' := by
    intro x y hx hy
    change (x + y) + a ∈ A
    have hm := A.smul_vsub_vadd_mem (1 : F) hx ha hy
    change (1 : F) • ((x + a) - a) + (y + a) ∈ A at hm
    simpa only [one_smul, add_sub_cancel_right, add_assoc] using hm
  smul_mem' := by
    intro c x hx
    change c • x + a ∈ A
    have hm := A.smul_vsub_vadd_mem c hx ha ha
    change c • ((x + a) - a) + a ∈ A at hm
    simpa only [add_sub_cancel_right] using hm

theorem affineHullOfList_minimal (xs : List V) (A : AffineSubspace F V)
    (hxs : ∀ x ∈ xs, x ∈ A) :
    (affineHullOfList xs : Set V) ⊆ (A : Set V) := by
  cases xs with
  | nil => simp [affineHullOfList]
  | cons a xs =>
      have ha : a ∈ A := hxs a (by simp)
      have hlin :
          (spanAux {0} (xs.map (fun x => x - a)) : Set V) ⊆
            (linearAt A a ha : Set V) := by
        apply spanAux_minimal
        · intro v hv
          have hv0 : v = 0 := Finset.mem_singleton.mp hv
          subst v
          change 0 + a ∈ A
          simpa only [zero_add] using ha
        · intro v hv
          rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
          change x - a + a ∈ A
          simpa only [sub_add_cancel] using hxs x (List.mem_cons_of_mem a hx)
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      exact hlin hv

def point (n : Fin 16) : V :=
  fun i => if n.val.testBit i.val then 1 else 0

def firstEight : List V :=
  [point 0, point 1, point 2, point 3, point 4, point 5, point 6, point 7]

def lastEight : List V :=
  [point 8, point 9, point 10, point 11, point 12, point 13, point 14, point 15]

abbrev prefixKept (n : ℕ) : Finset V :=
  let s0 : Finset V := ∅
  let s1 := if n.testBit 0 then insert (point 0) s0 else s0
  let s2 := if n.testBit 1 then insert (point 1) s1 else s1
  let s3 := if n.testBit 2 then insert (point 2) s2 else s2
  let s4 := if n.testBit 3 then insert (point 3) s3 else s3
  let s5 := if n.testBit 4 then insert (point 4) s4 else s4
  let s6 := if n.testBit 5 then insert (point 5) s5 else s5
  let s7 := if n.testBit 6 then insert (point 6) s6 else s6
  let s8 := if n.testBit 7 then insert (point 7) s7 else s7
  s8

def allPoints : List V := firstEight ++ lastEight

theorem allPoints_complete : ∀ v : V, v ∈ allPoints := by decide

theorem allPoints_nodup : allPoints.Nodup := by decide

def keptList (K : Finset V) : List V :=
  allPoints.filter (fun v => decide (v ∈ K))

theorem mem_keptList (K : Finset V) (v : V) :
    v ∈ keptList K ↔ v ∈ K := by
  simp [keptList, allPoints_complete v]

def affineHull (K : Finset V) : Finset V :=
  affineHullOfList (keptList K)

theorem affineHull_closed (K : Finset V) : TernaryClosed (affineHull K) :=
  affineHullOfList_closed (keptList K)

theorem subset_affineHull (K : Finset V) : K ⊆ affineHull K := by
  intro v hv
  exact mem_affineHullOfList (keptList K) v ((mem_keptList K v).mpr hv)

theorem affineHull_minimal (K : Finset V) (A : AffineSubspace F V)
    (hK : (K : Set V) ⊆ (A : Set V)) :
    (affineHull K : Set V) ⊆ (A : Set V) := by
  apply affineHullOfList_minimal
  intro v hv
  exact hK ((mem_keptList K v).mp hv)

theorem affineHull_eq_self_iff (K : Finset V) :
    affineHull K = K ↔ TernaryClosed K := by
  constructor
  · intro h
    simpa only [h] using affineHull_closed K
  · intro h
    apply Finset.Subset.antisymm
    · exact affineHull_minimal K (affineSubspaceOfTernaryClosed K h)
        (fun _ hx => hx)
    · exact subset_affineHull K

theorem affineHull_eq_self_iff_actual_affine_subspace (K : Finset V) :
    affineHull K = K ↔
      ∃ A : AffineSubspace F V, (A : Set V) = (K : Set V) := by
  rw [affineHull_eq_self_iff, ternaryClosed_iff_affineSubspace]

def extensions (S : Finset V) : List V → List (Finset V)
  | [] => [S]
  | v :: vs => extensions S vs ++ extensions (insert v S) vs

def tally {M : Type*} [Add M] (score : Finset V → M)
    (S : Finset V) : List V → M
  | [] => score S
  | v :: vs => tally score S vs + tally score (insert v S) vs

theorem tally_append {M : Type*} [Add M] (score : Finset V → M)
    (S : Finset V) (xs ys : List V) :
    tally score S (xs ++ ys) = tally (fun T => tally score T ys) S xs := by
  induction xs generalizing S with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, tally, ih]

theorem tally_eq_list_sum {M : Type*} [AddMonoid M]
    (score : Finset V → M) (S : Finset V) (xs : List V) :
    tally score S xs = ((extensions S xs).map score).sum := by
  induction xs generalizing S with
  | nil => simp [tally, extensions]
  | cons x xs ih => simp [tally, extensions, ih]

theorem mem_extensions (S T : Finset V) (xs : List V) :
    T ∈ extensions S xs ↔ S ⊆ T ∧ T ⊆ S ∪ xs.toFinset := by
  induction xs generalizing S with
  | nil =>
      simp only [extensions, List.mem_singleton, List.toFinset_nil,
        Finset.union_empty]
      constructor
      · intro h
        subst T
        exact ⟨fun _ hx => hx, fun _ hx => hx⟩
      · intro h
        exact Finset.Subset.antisymm h.2 h.1
  | cons a xs ih =>
      simp only [extensions, List.mem_append, ih, List.toFinset_cons]
      constructor
      · rintro (⟨hS, hT⟩ | ⟨hS, hT⟩)
        · refine ⟨hS, ?_⟩
          intro x hx
          rcases Finset.mem_union.mp (hT hx) with hxS | hxR
          · exact Finset.mem_union.mpr (Or.inl hxS)
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem hxR))
        · refine ⟨fun x hx => hS (Finset.mem_insert_of_mem hx), ?_⟩
          intro x hx
          rcases Finset.mem_union.mp (hT hx) with hxI | hxR
          · rcases Finset.mem_insert.mp hxI with hxa | hxS
            · subst x
              exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self a _))
            · exact Finset.mem_union.mpr (Or.inl hxS)
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem hxR))
      · rintro ⟨hS, hT⟩
        by_cases ha : a ∈ T
        · right
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with hxa | hxS
            · subst x
              exact ha
            · exact hS hxS
          · intro x hx
            rcases Finset.mem_union.mp (hT hx) with hxS | hxI
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem hxS))
            · rcases Finset.mem_insert.mp hxI with hxa | hxR
              · subst x
                exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self a S))
              · exact Finset.mem_union.mpr (Or.inr hxR)
        · left
          refine ⟨hS, ?_⟩
          intro x hx
          rcases Finset.mem_union.mp (hT hx) with hxS | hxI
          · exact Finset.mem_union.mpr (Or.inl hxS)
          · rcases Finset.mem_insert.mp hxI with hxa | hxR
            · subst x
              exact False.elim (ha hx)
            · exact Finset.mem_union.mpr (Or.inr hxR)

theorem extensions_nodup (S : Finset V) (xs : List V) (hn : xs.Nodup)
    (hfresh : ∀ x ∈ xs, x ∉ S) : (extensions S xs).Nodup := by
  revert hn hfresh
  induction xs generalizing S with
  | nil => simp [extensions]
  | cons a xs ih =>
      intro hn hfresh
      rcases List.nodup_cons.mp hn with ⟨ha, hn⟩
      have h₁ : (extensions S xs).Nodup :=
        ih S hn (fun x hx => hfresh x (List.mem_cons_of_mem a hx))
      have h₂ : (extensions (insert a S) xs).Nodup := by
        apply ih (insert a S) hn
        intro x hx hxI
        rcases Finset.mem_insert.mp hxI with hxa | hxS
        · subst x
          exact ha hx
        · exact hfresh x (List.mem_cons_of_mem a hx) hxS
      change List.Pairwise (fun T U : Finset V => T ≠ U)
        (extensions S xs ++ extensions (insert a S) xs)
      apply List.pairwise_append.mpr
      refine ⟨h₁, h₂, ?_⟩
      intro T hT U hU hTU
      have hT' := (mem_extensions S T xs).mp hT
      have hU' := (mem_extensions (insert a S) U xs).mp hU
      have haU : a ∈ U := hU'.1 (Finset.mem_insert_self a S)
      have haT : a ∈ T := by
        rw [hTU]
        exact haU
      rcases Finset.mem_union.mp (hT'.2 haT) with haS | haR
      · exact hfresh a (by simp) haS
      · exact ha (List.mem_toFinset.mp haR)

def allKeptList : List (Finset V) := extensions ∅ allPoints

theorem allKeptList_nodup : allKeptList.Nodup := by
  apply extensions_nodup ∅ allPoints allPoints_nodup
  simp

theorem allKeptList_complete (K : Finset V) : K ∈ allKeptList := by
  apply (mem_extensions ∅ K allPoints).mpr
  refine ⟨Finset.empty_subset K, ?_⟩
  intro x hx
  exact Finset.mem_union.mpr
    (Or.inr (List.mem_toFinset.mpr (allPoints_complete x)))

theorem allKeptList_toFinset :
    allKeptList.toFinset = (Finset.univ : Finset (Finset V)) := by
  ext K
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  exact allKeptList_complete K

theorem indicator_sum_card {α : Type*} [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (xs : List α) (hn : xs.Nodup) :
    (xs.map (fun x => if P x then 1 else 0)).sum =
      (xs.toFinset.filter P).card := by
  revert hn
  induction xs with
  | nil => simp
  | cons a xs ih =>
      intro hn
      rcases List.nodup_cons.mp hn with ⟨ha, hn⟩
      by_cases hp : P a
      · have hfa : a ∉ xs.toFinset.filter P := by
          intro hm
          exact ha (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.filter_insert, hp, ↓reduceIte, ih hn,
          Finset.card_insert_of_notMem hfa, Nat.add_comm]
      · simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.filter_insert, hp, ↓reduceIte, ih hn, zero_add]

abbrev Counts := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def classPred (j : Fin 6) (K : Finset V) : Prop :=
  match j.val with
  | 0 => K ≠ Finset.univ
  | 1 => K ≠ Finset.univ ∧ affineHull K = K
  | 2 => K ≠ Finset.univ ∧ affineHull K ≠ K ∧ (affineHull K).card = 4
  | 3 => K ≠ Finset.univ ∧ affineHull K ≠ K ∧ (affineHull K).card = 8
  | 4 => K ≠ Finset.univ ∧ affineHull K ≠ K ∧ (affineHull K).card = 16
  | _ => K ≠ Finset.univ ∧ affineHull K ≠ K ∧
      (affineHull K).card ≠ 4 ∧ (affineHull K).card ≠ 8 ∧
      (affineHull K).card ≠ 16

instance classPred_decidable (j : Fin 6) (K : Finset V) :
    Decidable (classPred j K) := by
  unfold classPred
  split <;> infer_instance

def contribution (K : Finset V) : Counts :=
  (if classPred 0 K then 1 else 0,
   if classPred 1 K then 1 else 0,
   if classPred 2 K then 1 else 0,
   if classPred 3 K then 1 else 0,
   if classPred 4 K then 1 else 0,
   if classPred 5 K then 1 else 0)

def coordinate (j : Fin 6) (C : Counts) : ℕ :=
  match j.val with
  | 0 => C.1
  | 1 => C.2.1
  | 2 => C.2.2.1
  | 3 => C.2.2.2.1
  | 4 => C.2.2.2.2.1
  | _ => C.2.2.2.2.2

theorem coordinate_add (j : Fin 6) (C D : Counts) :
    coordinate j (C + D) = coordinate j C + coordinate j D := by
  fin_cases j <;> rfl

theorem coordinate_contribution (j : Fin 6) (K : Finset V) :
    coordinate j (contribution K) = if classPred j K then 1 else 0 := by
  fin_cases j <;> rfl

theorem coordinate_tally (j : Fin 6) (S : Finset V) (xs : List V) :
    coordinate j (tally contribution S xs) =
      tally (fun K => if classPred j K then 1 else 0) S xs := by
  induction xs generalizing S with
  | nil => exact coordinate_contribution j S
  | cons x xs ih => simp only [tally, coordinate_add, ih]

def classFamily (j : Fin 6) : Finset (Finset V) :=
  (Finset.univ : Finset (Finset V)).filter (classPred j)

theorem classFamily_card (j : Fin 6) :
    (classFamily j).card = coordinate j (tally contribution ∅ allPoints) := by
  rw [coordinate_tally, tally_eq_list_sum]
  change (classFamily j).card =
    (allKeptList.map (fun K => if classPred j K then 1 else 0)).sum
  rw [indicator_sum_card (classPred j) allKeptList allKeptList_nodup,
    allKeptList_toFinset]
  rfl

private theorem v_card : Fintype.card V = 16 := by simp [V, F]

private theorem zmod2_eq_of_iff_eq (x y c : F) (h : x = c ↔ y = c) : x = y := by
  revert x y c h
  decide

private theorem ternaryClosed_of_card_le_two (K : Finset V) (hK : K.card ≤ 2) :
    TernaryClosed K := by
  intro a ha b hb c hc
  by_cases hab : a = b
  · subst hab
    simpa using hc
  by_cases hbc : b = c
  · subst hbc
    simpa using ha
  by_cases hac : a = c
  · subst hac
    have he : a - b + a = b := by
      calc
        a - b + a = (a + a) - b := by abel
        _ = 0 - b := by rw [twice_eq_zero a]
        _ = -b := zero_sub b
        _ = b := neg_eq_self b
    rw [he]
    exact hb
  have hsub : ({a, b, c} : Finset V) ⊆ K := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

private theorem affineHull_eq_self_of_card_le_two (K : Finset V) (hK : K.card ≤ 2) :
    affineHull K = K :=
  (affineHull_eq_self_iff K).mpr (ternaryClosed_of_card_le_two K hK)

private theorem affineHull_empty : affineHull (∅ : Finset V) = ∅ :=
  affineHull_eq_self_of_card_le_two ∅ (by simp)

private theorem affineHull_mono {K L : Finset V} (hKL : K ⊆ L) :
    affineHull K ⊆ affineHull L := by
  intro x hx
  exact affineHull_minimal K
    (affineSubspaceOfTernaryClosed (affineHull L) (affineHull_closed L))
    (fun y hy => subset_affineHull L (hKL hy)) hx

private theorem ternaryClosed_card_eq_two_pow (H : Finset V) (hH : TernaryClosed H)
    (a : V) (ha : a ∈ H) :
    H.card = 2 ^ Module.finrank F (linearAt (affineSubspaceOfTernaryClosed H hH) a ha) := by
  classical
  let A := affineSubspaceOfTernaryClosed H hH
  let S := linearAt A a ha
  have e1 : {b : V // b ∈ H} ≃ S :=
    { toFun := fun b => ⟨b.1 - a, by change (b.1 - a) + a ∈ H; simp [b.2]⟩
      invFun := fun v => ⟨v.1 + a, v.2⟩
      left_inv := fun b => Subtype.ext (sub_add_cancel b.1 a)
      right_inv := fun v => Subtype.ext (add_sub_cancel_right v.1 a) }
  have e2 : S ≃ (Fin (Module.finrank F S) → F) := (Module.finBasis F S).equivFun.toEquiv
  calc
    H.card = Nat.card {b : V // b ∈ H} := by simp [Nat.card_eq_fintype_card]
    _ = Nat.card S := Nat.card_congr e1
    _ = Nat.card (Fin (Module.finrank F S) → F) := Nat.card_congr e2
    _ = 2 ^ Module.finrank F S := by simp [Nat.card_eq_fintype_card, F]

private theorem ternaryClosed_card_cases (H : Finset V) (hH : TernaryClosed H)
    (hne : H.Nonempty) :
    H.card = 1 ∨ H.card = 2 ∨ H.card = 4 ∨ H.card = 8 ∨ H.card = 16 := by
  obtain ⟨a, ha⟩ := hne
  have hc := ternaryClosed_card_eq_two_pow H hH a ha
  have hr : Module.finrank F (linearAt (affineSubspaceOfTernaryClosed H hH) a ha) ≤ 4 := by
    have hV : Module.finrank F V = 4 := by simp [V]
    simpa [hV] using Submodule.finrank_le (linearAt (affineSubspaceOfTernaryClosed H hH) a ha)
  generalize Module.finrank F (linearAt (affineSubspaceOfTernaryClosed H hH) a ha) = r at hc hr
  interval_cases r <;> simp [hc]

private theorem affineHull_card_three_eq {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    affineHull ({a, b, c} : Finset V) = {a, b, c, a - b + c} ∧
      a - b + c ∉ ({a, b, c} : Finset V) := by
  let d : V := a - b + c
  have hda : d ≠ a := by
    intro h
    apply hbc
    have h1 : a + (c - b) = a + 0 := by
      calc
        a + (c - b) = a - b + c := by abel
        _ = a := h
        _ = a + 0 := by simp
    exact (sub_eq_zero.mp (add_left_cancel h1)).symm
  have hdb : d ≠ b := by
    intro h
    apply hac
    have h1 : a + c = 0 := by
      calc
        a + c = d + b := by dsimp [d]; abel
        _ = b + b := by rw [h]
        _ = 0 := twice_eq_zero b
    calc
      a = a + (c + c) := by rw [twice_eq_zero c, add_zero]
      _ = (a + c) + c := by abel
      _ = c := by rw [h1, zero_add]
  have hdc : d ≠ c := by
    intro h
    apply hab
    have h1 : (a - b) + c = 0 + c := by simpa [d] using h
    exact sub_eq_zero.mp (add_right_cancel h1)
  have hd_not : d ∉ ({a, b, c} : Finset V) := by
    simp [hda, hdb, hdc]
  have hclosed : TernaryClosed ({a, b, c, d} : Finset V) := by
    let ψ : F × F → V := fun p => a + p.1 • (b - a) + p.2 • (c - a)
    have h00 : ψ (0, 0) = a := by simp [ψ]
    have h10 : ψ (1, 0) = b := by simp [ψ]
    have h01 : ψ (0, 1) = c := by simp [ψ]
    have h11 : ψ (1, 1) = d := by
      simp only [ψ, one_smul, d, sub_eq_add_neg, neg_eq_self]
      calc
        a + (b + a) + (c + a) = (a + a) + ((a + b) + c) := by abel
        _ = (a + b) + c := by rw [twice_eq_zero a, zero_add]
    have hmem : ∀ x ∈ ({a, b, c, d} : Finset V), ∃ p : F × F, x = ψ p := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), h00.symm⟩
      · exact ⟨(1, 0), h10.symm⟩
      · exact ⟨(0, 1), h01.symm⟩
      · exact ⟨(1, 1), h11.symm⟩
    intro x hx y hy z hz
    obtain ⟨p, rfl⟩ := hmem x hx
    obtain ⟨q, rfl⟩ := hmem y hy
    obtain ⟨r, rfl⟩ := hmem z hz
    have hcomb : ψ p - ψ q + ψ r = ψ (p - q + r) := by
      dsimp [ψ]
      simp only [sub_smul, add_smul]
      abel
    rw [hcomb]
    rcases f_cases (p - q + r).1 with h1 | h1 <;>
      rcases f_cases (p - q + r).2 with h2 | h2
    · have hpqr : p - q + r = (0, 0) := Prod.ext h1 h2
      rw [hpqr, h00]; simp
    · have hpqr : p - q + r = (0, 1) := Prod.ext h1 h2
      rw [hpqr, h01]; simp
    · have hpqr : p - q + r = (1, 0) := Prod.ext h1 h2
      rw [hpqr, h10]; simp
    · have hpqr : p - q + r = (1, 1) := Prod.ext h1 h2
      rw [hpqr, h11]; simp
  refine ⟨Finset.Subset.antisymm ?_ ?_, hd_not⟩
  · intro x hx
    exact affineHull_minimal ({a, b, c} : Finset V)
      (affineSubspaceOfTernaryClosed {a, b, c, d} hclosed)
      (by
        intro y hy
        change y ∈ ({a, b, c, d} : Finset V)
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))) hx
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact subset_affineHull _ (by simp)
    · exact subset_affineHull _ (by simp)
    · exact subset_affineHull _ (by simp)
    · exact affineHull_closed _ a (subset_affineHull _ (by simp))
        b (subset_affineHull _ (by simp)) c (subset_affineHull _ (by simp))

private theorem affineHull_of_card_three (K : Finset V) (hK : K.card = 3) :
    affineHull K ≠ K ∧ (affineHull K).card = 4 := by
  rcases Finset.card_eq_three.mp hK with ⟨a, b, c, hab, hac, hbc, rfl⟩
  obtain ⟨heq, hnot⟩ := affineHull_card_three_eq hab hac hbc
  have hne : affineHull ({a, b, c} : Finset V) ≠ {a, b, c} := by
    intro h
    apply hnot
    rw [← h, heq]
    simp
  have hcard : (affineHull ({a, b, c} : Finset V)).card = 4 := by
    rw [heq]
    have h4 : ({a, b, c, a - b + c} : Finset V) = insert (a - b + c) {a, b, c} := by
      ext x
      simp [or_comm, or_assoc]
    rw [h4, Finset.card_insert_of_notMem hnot,
      Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  exact ⟨hne, hcard⟩

theorem unclassified_count_zero : (classFamily 5).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro K hK
  have hp := (Finset.mem_filter.mp hK).2
  change K ≠ Finset.univ ∧ affineHull K ≠ K ∧
    (affineHull K).card ≠ 4 ∧ (affineHull K).card ≠ 8 ∧
    (affineHull K).card ≠ 16 at hp
  by_cases hE : K = ∅
  · subst hE
    exact hp.2.1 affineHull_empty
  · have hne : (affineHull K).Nonempty :=
      (Finset.nonempty_iff_ne_empty.mpr hE).mono (subset_affineHull K)
    rcases ternaryClosed_card_cases (affineHull K) (affineHull_closed K) hne with
      hc | hc | hc | hc | hc
    · have hle : K.card ≤ 2 := by
        have := Finset.card_le_card (subset_affineHull K)
        omega
      exact hp.2.1 (affineHull_eq_self_of_card_le_two K hle)
    · have hle : K.card ≤ 2 := by
        have := Finset.card_le_card (subset_affineHull K)
        omega
      exact hp.2.1 (affineHull_eq_self_of_card_le_two K hle)
    · exact hp.2.2.1 hc
    · exact hp.2.2.2.1 hc
    · exact hp.2.2.2.2 hc

theorem nonempty_deletion_count : (classFamily 0).card = 65535 := by
  have heq : classFamily 0 = (Finset.univ : Finset (Finset V)).erase Finset.univ := by
    ext K
    simp [classFamily, classPred]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, v_card]
  decide

theorem bad_hull_card_four_count : (classFamily 2).card = 560 := by
  have heq : classFamily 2 = Finset.powersetCard 3 (Finset.univ : Finset V) := by
    ext K
    simp only [classFamily, classPred, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨_, hne, h4⟩
      have hlt : K.card < 4 := by
        rw [← h4]
        exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨subset_affineHull K, hne.symm⟩)
      by_contra h3
      have hle : K.card ≤ 2 := by omega
      exact hne (affineHull_eq_self_of_card_le_two K hle)
    · intro h3
      obtain ⟨hne, h4⟩ := affineHull_of_card_three K h3
      refine ⟨?_, hne, h4⟩
      intro hu
      have hc : (Finset.univ : Finset V).card = 16 := by rw [Finset.card_univ, v_card]
      rw [hu] at h3
      omega
  rw [heq, Finset.card_powersetCard, Finset.card_univ, v_card]
  decide

private def affineOfCard (m : ℕ) : Finset (Finset V) :=
  (Finset.univ : Finset (Finset V)).filter (fun K => affineHull K = K ∧ K.card = m)

private theorem planes_in_subset_card (H : Finset V) (hH : TernaryClosed H) :
    4 * ((affineOfCard 4).filter (fun P => P ⊆ H)).card = (H.powersetCard 3).card := by
  let S := (affineOfCard 4).filter (fun P => P ⊆ H)
  let T := H.powersetCard 3
  have hmaps : ∀ K ∈ T, affineHull K ∈ S := by
    intro K hK
    rcases Finset.mem_powersetCard.mp hK with ⟨hKH, h3⟩
    obtain ⟨_, h4⟩ := affineHull_of_card_three K h3
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (affineHull_eq_self_iff _).mpr (affineHull_closed K), h4⟩, ?_⟩
    have hsub := affineHull_mono hKH
    rwa [(affineHull_eq_self_iff H).mpr hH] at hsub
  have hfib : ∀ P ∈ S, (T.filter (fun K => affineHull K = P)).card = 4 := by
    intro P hP
    rcases Finset.mem_filter.mp hP with ⟨hP4, hPH⟩
    rcases (Finset.mem_filter.mp hP4).2 with ⟨hPcl, hPc4⟩
    have hfeq : T.filter (fun K => affineHull K = P) = P.powersetCard 3 := by
      ext K
      simp only [T, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hK3⟩, hKP⟩
        refine ⟨?_, hK3⟩
        rw [← hKP]
        exact subset_affineHull K
      · rintro ⟨hKP, hK3⟩
        refine ⟨⟨hKP.trans hPH, hK3⟩, ?_⟩
        obtain ⟨_, h4⟩ := affineHull_of_card_three K hK3
        have hsub : affineHull K ⊆ P := by
          have := affineHull_mono hKP
          rwa [hPcl] at this
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [hfeq, Finset.card_powersetCard, hPc4]
    decide
  have hsum := Finset.card_eq_sum_card_fiberwise (f := affineHull) (s := T) (t := S) hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum.symm

private def hyperplane (w : V) (c : F) : Finset V :=
  (Finset.univ : Finset V).filter (fun v => (∑ i : Fin 4, w i * v i) = c)

private theorem hyperplane_mem_affine8 (w : V) (hw : w ≠ 0) (c : F) :
    hyperplane w c ∈ affineOfCard 8 := by
  have hcl : TernaryClosed (hyperplane w c) := by
    intro a ha b hb d hd
    simp only [hyperplane, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd ⊢
    have heq : (∑ i : Fin 4, w i * (a - b + d) i) =
        (∑ i : Fin 4, w i * a i) - (∑ i : Fin 4, w i * b i) + (∑ i : Fin 4, w i * d i) := by
      simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [heq, ha, hb, hd]
    ring
  have hex : ∃ k : Fin 4, w k = 1 := by
    by_contra hall
    apply hw
    funext i
    rcases f_cases (w i) with h0 | h1
    · exact h0
    · exact False.elim (hall ⟨i, h1⟩)
  obtain ⟨k, hk⟩ := hex
  let ek : V := fun i => if i = k then 1 else 0
  have hek : (∑ i : Fin 4, w i * ek i) = 1 := by simp [ek, hk]
  have hcard_eq : (hyperplane w 0).card = (hyperplane w 1).card := by
    apply Finset.card_bij (fun v _ => v + ek)
    · intro v hv
      simp only [hyperplane, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have heq : (∑ i : Fin 4, w i * (v + ek) i) =
          (∑ i : Fin 4, w i * v i) + (∑ i : Fin 4, w i * ek i) := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [heq, hv, hek, zero_add]
    · intro v₁ _ v₂ _ h
      exact add_right_cancel h
    · intro u hu
      refine ⟨u + ek, ?_, by rw [add_assoc, twice_eq_zero, add_zero]⟩
      simp only [hyperplane, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have heq : (∑ i : Fin 4, w i * (u + ek) i) =
          (∑ i : Fin 4, w i * u i) + (∑ i : Fin 4, w i * ek i) := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [heq, hu, hek]
      decide
  have hpart : hyperplane w 0 ∪ hyperplane w 1 = Finset.univ := by
    ext v
    simp only [hyperplane, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h01 : ∀ x : F, x = 0 ∨ x = 1 := by decide
    exact h01 _
  have hdisj : Disjoint (hyperplane w 0) (hyperplane w 1) := by
    apply Finset.disjoint_left.mpr
    intro v h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    exact zero_ne_one (e0.symm.trans e1)
  have hsum : (hyperplane w 0).card + (hyperplane w 1).card = 16 := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, v_card]
  have h8 : (hyperplane w c).card = 8 := by
    have h01 : ∀ x : F, x = 0 ∨ x = 1 := by decide
    rcases h01 c with rfl | rfl <;> omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (affineHull_eq_self_iff _).mpr hcl, h8⟩

private theorem hyperplane_inj {w₁ w₂ : V} (_hw₁ : w₁ ≠ 0) (_hw₂ : w₂ ≠ 0) {c₁ c₂ : F}
    (h : hyperplane w₁ c₁ = hyperplane w₂ c₂) : w₁ = w₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by
    have h0 : (0 : V) ∈ hyperplane w₁ c₁ ↔ (0 : V) ∈ hyperplane w₂ c₂ := by rw [h]
    simp only [hyperplane, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero] at h0
    exact zmod2_eq_of_iff_eq c₁ c₂ 0 (by simpa [eq_comm] using h0)
  subst hc
  refine ⟨?_, rfl⟩
  funext i
  let ei : V := fun j => if j = i then 1 else 0
  have hei : ei ∈ hyperplane w₁ c₁ ↔ ei ∈ hyperplane w₂ c₁ := by rw [h]
  have heval : ∀ w : V, (∑ j : Fin 4, w j * ei j) = w i := fun w => by
    simp [ei]
  simp only [hyperplane, Finset.mem_filter, Finset.mem_univ, true_and, heval] at hei
  exact zmod2_eq_of_iff_eq (w₁ i) (w₂ i) c₁ hei

private theorem affineOfCard_eight_eq :
    affineOfCard 8 =
      (((Finset.univ : Finset V).erase 0) ×ˢ (Finset.univ : Finset F)).image
        (fun p => hyperplane p.1 p.2) := by
  ext H
  constructor
  · intro hH
    rcases (Finset.mem_filter.mp hH).2 with ⟨hHcl, hH8⟩
    have htc : TernaryClosed H := (affineHull_eq_self_iff H).mp hHcl
    have hne : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    let S : Submodule F V := linearAt (affineSubspaceOfTernaryClosed H htc) a ha
    have hpow := ternaryClosed_card_eq_two_pow H htc a ha
    have hdimS : Module.finrank F S = 3 := by
      have hr : Module.finrank F S ≤ 4 := by
        have hV : Module.finrank F V = 4 := by simp [V]
        simpa [hV] using Submodule.finrank_le S
      generalize Module.finrank F S = r at hpow hr
      interval_cases r <;> omega
    have hdimQ : Module.finrank F (V ⧸ S) = 1 := by
      have hadd := Submodule.finrank_quotient_add_finrank S
      have hV : Module.finrank F V = 4 := by simp [V]
      omega
    let b := Module.finBasisOfFinrankEq F (V ⧸ S) hdimQ
    let φ : V →ₗ[F] F := (b.coord 0).comp S.mkQ
    have hφ_ne : φ ≠ 0 := by
      intro h0
      obtain ⟨v0, hv0⟩ := (Submodule.mkQ_surjective S) (b 0)
      have h1 : φ v0 = 1 := by
        change b.coord 0 (S.mkQ v0) = 1
        rw [hv0]
        simp [b]
      rw [h0] at h1
      exact one_ne_zero h1.symm
    have hSle : S ≤ LinearMap.ker φ := by
      intro x hx
      have h0 : S.mkQ x = 0 := by
        rw [← Submodule.ker_mkQ S] at hx
        exact hx
      change b.coord 0 (S.mkQ x) = 0
      rw [h0, map_zero]
    have hker_eq : S = LinearMap.ker φ := by
      have hne_top : LinearMap.ker φ ≠ ⊤ := by
        intro htop
        apply hφ_ne
        apply LinearMap.ext
        intro x
        have : x ∈ LinearMap.ker φ := by rw [htop]; trivial
        exact this
      have hlt : Module.finrank F (LinearMap.ker φ) < Module.finrank F V :=
        Submodule.finrank_lt hne_top
      have hV : Module.finrank F V = 4 := by simp [V]
      exact Submodule.eq_of_le_of_finrank_le hSle (by omega)
    let w : V := fun i => φ (fun j => if j = i then 1 else 0)
    let c : F := φ a
    have hφ_eq : ∀ v : V, φ v = ∑ i : Fin 4, w i * v i := by
      intro v
      have hv : v = ∑ i : Fin 4, v i • (fun j : Fin 4 => if j = i then (1 : F) else 0) := by
        funext j
        simp [Finset.sum_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hφ_ne
      apply LinearMap.ext
      intro v
      have hw_i : ∀ i, w i = 0 := fun i => congrFun hw0 i
      simp [hφ_eq v, hw_i]
    have hHeq : H = hyperplane w c := by
      ext v
      simp only [hyperplane, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem : v ∈ H ↔ v - a ∈ S := by
        constructor
        · intro hv
          change (v - a) + a ∈ H
          rwa [sub_add_cancel]
        · intro hv
          change (v - a) + a ∈ H at hv
          rwa [sub_add_cancel] at hv
      rw [hmem, hker_eq, LinearMap.mem_ker, map_sub, sub_eq_zero, hφ_eq v]
    rw [hHeq]
    exact Finset.mem_image.mpr ⟨(w, c),
      Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_univ w⟩, Finset.mem_univ c⟩,
      rfl⟩
  · intro hH
    rcases Finset.mem_image.mp hH with ⟨⟨w, c⟩, hp, rfl⟩
    have hw : w ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    exact hyperplane_mem_affine8 w hw c

private theorem affineOfCard_eight_card : (affineOfCard 8).card = 30 := by
  rw [affineOfCard_eight_eq, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ, v_card]
    decide
  · rintro ⟨w₁, c₁⟩ h₁ ⟨w₂, c₂⟩ h₂ heq
    have hw₁ : w₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp h₁).1).1
    have hw₂ : w₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp h₂).1).1
    obtain ⟨rfl, rfl⟩ := hyperplane_inj hw₁ hw₂ heq
    rfl

private theorem affineOfCard_zero_card : (affineOfCard 0).card = 1 := by
  have heq : affineOfCard 0 = {∅} := by
    ext K
    simp only [affineOfCard, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨affineHull_empty, rfl⟩
  rw [heq, Finset.card_singleton]

private theorem affineOfCard_one_card : (affineOfCard 1).card = 16 := by
  have heq : affineOfCard 1 = Finset.powersetCard 1 (Finset.univ : Finset V) := by
    ext K
    simp only [affineOfCard, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨affineHull_eq_self_of_card_le_two K (by omega), h⟩⟩
  rw [heq, Finset.card_powersetCard, Finset.card_univ, v_card]
  decide

private theorem affineOfCard_two_card : (affineOfCard 2).card = 120 := by
  have heq : affineOfCard 2 = Finset.powersetCard 2 (Finset.univ : Finset V) := by
    ext K
    simp only [affineOfCard, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨affineHull_eq_self_of_card_le_two K (by omega), h⟩⟩
  rw [heq, Finset.card_powersetCard, Finset.card_univ, v_card]
  decide

private theorem affineOfCard_four_card : (affineOfCard 4).card = 140 := by
  have hT : TernaryClosed (Finset.univ : Finset V) := fun _ _ _ _ _ _ => Finset.mem_univ _
  have h := planes_in_subset_card Finset.univ hT
  have hfilt : (affineOfCard 4).filter (fun P => P ⊆ Finset.univ) = affineOfCard 4 := by
    ext P; simp
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, v_card] at h
  have h560 : Nat.choose 16 3 = 560 := by decide
  omega

theorem good_kept_count : (classFamily 1).card = 307 := by
  have hdisj : ∀ m n : ℕ, m ≠ n → Disjoint (affineOfCard m) (affineOfCard n) := by
    intro m n hmn
    apply Finset.disjoint_left.mpr
    intro K hm hn
    have h1 := (Finset.mem_filter.mp hm).2.2
    have h2 := (Finset.mem_filter.mp hn).2.2
    omega
  have hunion : classFamily 1 =
      affineOfCard 0 ∪ (affineOfCard 1 ∪ (affineOfCard 2 ∪ (affineOfCard 4 ∪ affineOfCard 8))) := by
    ext K
    simp only [classFamily, classPred, affineOfCard, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hcl⟩
      by_cases hE : K = ∅
      · exact Or.inl ⟨hcl, by simp [hE]⟩
      · have hne' : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
        rcases ternaryClosed_card_cases K ((affineHull_eq_self_iff K).mp hcl) hne' with
          hc | hc | hc | hc | hc
        · exact Or.inr (Or.inl ⟨hcl, hc⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hcl, hc⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hcl, hc⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hcl, hc⟩)))
        · exfalso
          apply hne
          exact Finset.eq_univ_of_card K (by rw [v_card, hc])
    · rintro (⟨hcl, hc⟩ | ⟨hcl, hc⟩ | ⟨hcl, hc⟩ | ⟨hcl, hc⟩ | ⟨hcl, hc⟩) <;>
        refine ⟨?_, hcl⟩ <;>
        intro hu <;>
        have h16 : (Finset.univ : Finset V).card = 16 := by rw [Finset.card_univ, v_card]
      all_goals rw [hu] at hc; omega
  rw [hunion,
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_right]
      exact ⟨hdisj 0 1 (by decide), hdisj 0 2 (by decide),
        hdisj 0 4 (by decide), hdisj 0 8 (by decide)⟩),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_right]
      exact ⟨hdisj 1 2 (by decide), hdisj 1 4 (by decide), hdisj 1 8 (by decide)⟩),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_right]
      exact ⟨hdisj 2 4 (by decide), hdisj 2 8 (by decide)⟩),
    Finset.card_union_of_disjoint (hdisj 4 8 (by decide)),
    affineOfCard_zero_card, affineOfCard_one_card, affineOfCard_two_card,
    affineOfCard_four_card, affineOfCard_eight_card]

private theorem fiberwise_eight_helper (S3 S8 : Finset (Finset V))
    (h8 : S8.card = 30)
    (hmaps : ∀ K ∈ S3, affineHull K ∈ S8)
    (hfib : ∀ H ∈ S8, (S3.filter (fun K => affineHull K = H)).card = 148) :
    S3.card = 4440 := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := affineHull) (s := S3) (t := S8) hmaps
  have hcongr : (∑ H ∈ S8, ({K ∈ S3 | affineHull K = H}).card) = ∑ _H ∈ S8, 148 := by
    apply Finset.sum_congr rfl
    intro H hH
    exact hfib H hH
  rw [hcongr, Finset.sum_const, smul_eq_mul, h8] at hsum
  exact hsum

theorem bad_hull_card_eight_count : (classFamily 3).card = 4440 := by
  have hmaps : ∀ K ∈ classFamily 3, affineHull K ∈ affineOfCard 8 := by
    intro K hK
    have hp := (Finset.mem_filter.mp hK).2
    change K ≠ Finset.univ ∧ affineHull K ≠ K ∧ (affineHull K).card = 8 at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (affineHull_eq_self_iff _).mpr (affineHull_closed K), hp.2.2⟩
  have hfib : ∀ H ∈ affineOfCard 8,
      ((classFamily 3).filter (fun K => affineHull K = H)).card = 148 := by
    intro H hH
    rcases (Finset.mem_filter.mp hH).2 with ⟨hHcl, hH8⟩
    have hHtc : TernaryClosed H := (affineHull_eq_self_iff H).mp hHcl
    let F_good := (classFamily 3).filter (fun K => affineHull K = H)
    let F_planes := (affineOfCard 4).filter (fun P => P ⊆ H)
    have hplanes14 : F_planes.card = 14 := by
      have hp : 4 * F_planes.card = (H.powersetCard 3).card :=
        planes_in_subset_card H hHtc
      have h56 : (H.powersetCard 3).card = 56 := by
        rw [Finset.card_powersetCard, hH8]; decide
      rw [h56] at hp
      exact (fun (n : ℕ) (h : 4 * n = 56) => (by omega : n = 14)) F_planes.card hp
    have hpart : H.powerset =
        {H} ∪ (H.powersetCard 0 ∪ (H.powersetCard 1 ∪
          (H.powersetCard 2 ∪ (H.powersetCard 3 ∪ (F_planes ∪ F_good))))) := by
      ext K
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_powersetCard, F_planes, F_good, affineOfCard, classFamily, classPred,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hKH
        by_cases hEq : K = H
        · exact Or.inl hEq
        by_cases h0 : K.card = 0
        · exact Or.inr (Or.inl ⟨hKH, h0⟩)
        by_cases h1 : K.card = 1
        · exact Or.inr (Or.inr (Or.inl ⟨hKH, h1⟩))
        by_cases h2 : K.card = 2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hKH, h2⟩)))
        by_cases h3 : K.card = 3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hKH, h3⟩))))
        have hsub : affineHull K ⊆ H := by
          have := affineHull_mono hKH
          rwa [hHcl] at this
        have hle8 : (affineHull K).card ≤ 8 := by
          rw [← hH8]
          exact Finset.card_le_card hsub
        have hge4 : 4 ≤ K.card := by omega
        have hKge4 : 4 ≤ (affineHull K).card :=
          hge4.trans (Finset.card_le_card (subset_affineHull K))
        have hne : (affineHull K).Nonempty :=
          Finset.card_pos.mp (by omega)
        rcases ternaryClosed_card_cases (affineHull K) (affineHull_closed K) hne with
          hc | hc | hc | hc | hc
        · omega
        · omega
        · have hKeq : affineHull K = K :=
            (Finset.eq_of_subset_of_card_le (subset_affineHull K) (by omega)).symm
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hKeq, hKeq ▸ hc⟩, hKH⟩)))))
        · have hHullH : affineHull K = H :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          have hK_ne_univ : K ≠ Finset.univ := by
            intro hu
            have h16 : (Finset.univ : Finset V).card = 16 := by rw [Finset.card_univ, v_card]
            have := Finset.card_le_card hKH
            rw [hu] at this
            omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hK_ne_univ, by rw [hHullH]; exact Ne.symm hEq, hc⟩, hHullH⟩)))))
        · omega
      · rintro (rfl | ⟨hKH, _⟩ | ⟨hKH, _⟩ | ⟨hKH, _⟩ | ⟨hKH, _⟩ | ⟨_, hKH⟩ | ⟨_, hHullH⟩)
        · exact Finset.Subset.refl _
        · exact hKH
        · exact hKH
        · exact hKH
        · exact hKH
        · exact hKH
        · rw [← hHullH]
          exact subset_affineHull K
    have hdisj_all :
        ({H} : Finset (Finset V)).card +
        ((H.powersetCard 0).card +
          ((H.powersetCard 1).card +
            ((H.powersetCard 2).card +
              ((H.powersetCard 3).card + (F_planes.card + F_good.card))))) =
        H.powerset.card := by
      have hd6 : Disjoint F_planes F_good := by
        apply Finset.disjoint_left.mpr
        intro K hP hG
        have hP4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
        have hG8 := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
        change K ≠ Finset.univ ∧ affineHull K ≠ K ∧ (affineHull K).card = 8 at hG8
        exact hG8.2.1 hP4.1
      have hd5 : Disjoint (H.powersetCard 3) (F_planes ∪ F_good) := by
        rw [Finset.disjoint_union_right]
        constructor
        · apply Finset.disjoint_left.mpr
          intro K h3 hP
          have hc3 := (Finset.mem_powersetCard.mp h3).2
          have hc4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.2
          omega
        · apply Finset.disjoint_left.mpr
          intro K h3 hG
          have hc3 := (Finset.mem_powersetCard.mp h3).2
          have h4 := (affineHull_of_card_three K hc3).2
          have hG8 := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
          change K ≠ Finset.univ ∧ affineHull K ≠ K ∧ (affineHull K).card = 8 at hG8
          omega
      have hd_card_le2 : ∀ m ≤ 2, Disjoint (H.powersetCard m) (F_planes ∪ F_good) := by
        intro m hm
        rw [Finset.disjoint_union_right]
        constructor
        · apply Finset.disjoint_left.mpr
          intro K hmK hP
          have hcm := (Finset.mem_powersetCard.mp hmK).2
          have hc4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.2
          omega
        · apply Finset.disjoint_left.mpr
          intro K hmK hG
          have hcm := (Finset.mem_powersetCard.mp hmK).2
          have hcl := affineHull_eq_self_of_card_le_two K (by omega)
          have hG8 := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
          change K ≠ Finset.univ ∧ affineHull K ≠ K ∧ (affineHull K).card = 8 at hG8
          exact hG8.2.1 hcl
      have hd_pc : ∀ m n, m ≠ n → Disjoint (H.powersetCard m) (H.powersetCard n) := by
        intro m n hmn
        apply Finset.disjoint_left.mpr
        intro K hm hn
        have h1 := (Finset.mem_powersetCard.mp hm).2
        have h2 := (Finset.mem_powersetCard.mp hn).2
        omega
      have hd_H : Disjoint ({H} : Finset (Finset V))
          (H.powersetCard 0 ∪ (H.powersetCard 1 ∪
            (H.powersetCard 2 ∪ (H.powersetCard 3 ∪ (F_planes ∪ F_good))))) := by
        simp only [Finset.disjoint_singleton_left, Finset.mem_union, not_or]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; have := (Finset.mem_powersetCard.mp h).2; omega
        · intro h; have := (Finset.mem_powersetCard.mp h).2; omega
        · intro h; have := (Finset.mem_powersetCard.mp h).2; omega
        · intro h; have := (Finset.mem_powersetCard.mp h).2; omega
        · intro h; have := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2; omega
        · intro h
          have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          change H ≠ Finset.univ ∧ affineHull H ≠ H ∧ (affineHull H).card = 8 at hG
          exact hG.2.1 hHcl
      rw [hpart,
        Finset.card_union_of_disjoint hd_H,
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_right]
          exact ⟨hd_pc 0 1 (by decide), hd_pc 0 2 (by decide), hd_pc 0 3 (by decide),
            (Finset.disjoint_union_right.mp (hd_card_le2 0 (by decide))).1,
            (Finset.disjoint_union_right.mp (hd_card_le2 0 (by decide))).2⟩),
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_right]
          exact ⟨hd_pc 1 2 (by decide), hd_pc 1 3 (by decide),
            (Finset.disjoint_union_right.mp (hd_card_le2 1 (by decide))).1,
            (Finset.disjoint_union_right.mp (hd_card_le2 1 (by decide))).2⟩),
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_right]
          exact ⟨hd_pc 2 3 (by decide),
            (Finset.disjoint_union_right.mp (hd_card_le2 2 (by decide))).1,
            (Finset.disjoint_union_right.mp (hd_card_le2 2 (by decide))).2⟩),
        Finset.card_union_of_disjoint hd5,
        Finset.card_union_of_disjoint hd6]
    have hpow8 : H.powerset.card = 256 := by
      rw [Finset.card_powerset, hH8]; decide
    have hpc0 : (H.powersetCard 0).card = 1 := by
      rw [Finset.card_powersetCard, hH8]; decide
    have hpc1 : (H.powersetCard 1).card = 8 := by
      rw [Finset.card_powersetCard, hH8]; decide
    have hpc2 : (H.powersetCard 2).card = 28 := by
      rw [Finset.card_powersetCard, hH8]; decide
    have hpc3 : (H.powersetCard 3).card = 56 := by
      rw [Finset.card_powersetCard, hH8]; decide
    rw [Finset.card_singleton, hpow8, hpc0, hpc1, hpc2, hpc3, hplanes14] at hdisj_all
    exact (fun (n : ℕ) (h : 1 + (1 + (8 + (28 + (56 + (14 + n))))) = 256) =>
      (by omega : n = 148)) F_good.card hdisj_all
  exact fiberwise_eight_helper (classFamily 3) (affineOfCard 8)
    affineOfCard_eight_card hmaps hfib

theorem bad_hull_card_sixteen_count : (classFamily 4).card = 60228 := by
  have hunion : classFamily 0 =
      classFamily 1 ∪ (classFamily 2 ∪ (classFamily 3 ∪ classFamily 4)) := by
    ext K
    simp only [classFamily, classPred, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_cases hcl : affineHull K = K
      · exact Or.inl ⟨hne, hcl⟩
      by_cases h4 : (affineHull K).card = 4
      · exact Or.inr (Or.inl ⟨hne, hcl, h4⟩)
      by_cases h8 : (affineHull K).card = 8
      · exact Or.inr (Or.inr (Or.inl ⟨hne, hcl, h8⟩))
      by_cases h16 : (affineHull K).card = 16
      · exact Or.inr (Or.inr (Or.inr ⟨hne, hcl, h16⟩))
      exfalso
      have h5 : K ∈ classFamily 5 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ K, hne, hcl, h4, h8, h16⟩
      have he : classFamily 5 = ∅ := Finset.card_eq_zero.mp unclassified_count_zero
      rw [he] at h5
      exact Finset.notMem_empty K h5
    · rintro (⟨hne, _⟩ | ⟨hne, _, _⟩ | ⟨hne, _, _⟩ | ⟨hne, _, _⟩) <;> exact hne
  have hd12 : Disjoint (classFamily 1) (classFamily 2) := by
    apply Finset.disjoint_left.mpr
    intro K h1 h2
    exact (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.2
  have hd13 : Disjoint (classFamily 1) (classFamily 3) := by
    apply Finset.disjoint_left.mpr
    intro K h1 h3
    exact (Finset.mem_filter.mp h3).2.2.1 (Finset.mem_filter.mp h1).2.2
  have hd14 : Disjoint (classFamily 1) (classFamily 4) := by
    apply Finset.disjoint_left.mpr
    intro K h1 h4
    exact (Finset.mem_filter.mp h4).2.2.1 (Finset.mem_filter.mp h1).2.2
  have hd23 : Disjoint (classFamily 2) (classFamily 3) := by
    apply Finset.disjoint_left.mpr
    intro K h2 h3
    have hc2 := (Finset.mem_filter.mp h2).2.2.2
    have hc3 := (Finset.mem_filter.mp h3).2.2.2
    omega
  have hd24 : Disjoint (classFamily 2) (classFamily 4) := by
    apply Finset.disjoint_left.mpr
    intro K h2 h4
    have hc2 := (Finset.mem_filter.mp h2).2.2.2
    have hc4 := (Finset.mem_filter.mp h4).2.2.2
    omega
  have hd34 : Disjoint (classFamily 3) (classFamily 4) := by
    apply Finset.disjoint_left.mpr
    intro K h3 h4
    have hc3 := (Finset.mem_filter.mp h3).2.2.2
    have hc4 := (Finset.mem_filter.mp h4).2.2.2
    omega
  have hcard : (classFamily 0).card =
      (classFamily 1).card + ((classFamily 2).card +
        ((classFamily 3).card + (classFamily 4).card)) := by
    rw [hunion,
      Finset.card_union_of_disjoint (by simp only [Finset.disjoint_union_right]; exact ⟨hd12, hd13, hd14⟩),
      Finset.card_union_of_disjoint (by simp only [Finset.disjoint_union_right]; exact ⟨hd23, hd24⟩),
      Finset.card_union_of_disjoint hd34]
  rw [nonempty_deletion_count, good_kept_count, bad_hull_card_four_count,
    bad_hull_card_eight_count] at hcard
  omega

theorem mem_good_kept_iff (K : Finset V) :
    K ∈ classFamily 1 ↔ K ≠ Finset.univ ∧
      ∃ A : AffineSubspace F V, (A : Set V) = (K : Set V) := by
  simp only [classFamily, Finset.mem_filter, Finset.mem_univ, true_and]
  change (K ≠ Finset.univ ∧ affineHull K = K) ↔ _
  rw [affineHull_eq_self_iff_actual_affine_subspace]

def badFamily : Finset (Finset V) := classFamily 0 \ classFamily 1

theorem good_subset_all : classFamily 1 ⊆ classFamily 0 := by
  intro K hK
  have hg := (Finset.mem_filter.mp hK).2
  change K ≠ Finset.univ ∧ affineHull K = K at hg
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ K, hg.1⟩

theorem bad_kept_count : badFamily.card = 65228 := by
  rw [badFamily, Finset.card_sdiff_of_subset good_subset_all,
    nonempty_deletion_count, good_kept_count]

def nontrivialBadFamily : Finset (Finset V) :=
  classFamily 2 ∪ classFamily 3

theorem bad_four_disjoint_bad_eight :
    Disjoint (classFamily 2) (classFamily 3) := by
  apply Finset.disjoint_left.mpr
  intro K h4 h8
  have hp4 := (Finset.mem_filter.mp h4).2
  have hp8 := (Finset.mem_filter.mp h8).2
  change K ≠ Finset.univ ∧ affineHull K ≠ K ∧
    (affineHull K).card = 4 at hp4
  change K ≠ Finset.univ ∧ affineHull K ≠ K ∧
    (affineHull K).card = 8 at hp8
  have hc4 := hp4.2.2
  have hc8 := hp8.2.2
  omega

theorem nontrivial_bad_count : nontrivialBadFamily.card = 5000 := by
  rw [nontrivialBadFamily,
    Finset.card_union_of_disjoint bad_four_disjoint_bad_eight,
    bad_hull_card_four_count, bad_hull_card_eight_count]

theorem bad_hull_card_cases (K : Finset V) (hK : K ∈ badFamily) :
    (affineHull K).card = 4 ∨ (affineHull K).card = 8 ∨
      (affineHull K).card = 16 := by
  rcases Finset.mem_sdiff.mp hK with ⟨hall, hgood⟩
  have hp : K ≠ Finset.univ := (Finset.mem_filter.mp hall).2
  have hn : affineHull K ≠ K := by
    intro he
    apply hgood
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ K, hp, he⟩
  by_cases h4 : (affineHull K).card = 4
  · exact Or.inl h4
  by_cases h8 : (affineHull K).card = 8
  · exact Or.inr (Or.inl h8)
  by_cases h16 : (affineHull K).card = 16
  · exact Or.inr (Or.inr h16)
  have hu : K ∈ classFamily 5 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ K, hp, hn, h4, h8, h16⟩
  have he : classFamily 5 = ∅ := Finset.card_eq_zero.mp unclassified_count_zero
  rw [he] at hu
  exact False.elim (Finset.notMem_empty K hu)

def complement (K : Finset V) : Finset V := Finset.univ \ K

theorem mem_complement (K : Finset V) (v : V) :
    v ∈ complement K ↔ v ∉ K := by
  simp [complement]

theorem complement_complement (K : Finset V) :
    complement (complement K) = K := by
  ext v
  simp only [mem_complement, not_not]

theorem complement_nonempty_iff (K : Finset V) :
    (complement K).Nonempty ↔ K ≠ Finset.univ := by
  constructor
  · rintro ⟨v, hv⟩ hK
    have hn := (mem_complement K v).mp hv
    apply hn
    rw [hK]
    exact Finset.mem_univ v
  · intro hK
    by_contra hn
    apply hK
    ext v
    simp only [Finset.mem_univ, iff_true]
    by_contra hv
    exact hn ⟨v, (mem_complement K v).mpr hv⟩

def deletionComplementEquiv :
    {K : Finset V // K ≠ Finset.univ} ≃ {D : Finset V // D.Nonempty} where
  toFun K := ⟨complement K.val, (complement_nonempty_iff K.val).mpr K.property⟩
  invFun D := ⟨complement D.val,
    (complement_nonempty_iff (complement D.val)).mp (by
      rw [complement_complement]
      exact D.property)⟩
  left_inv K := by
    apply Subtype.ext
    exact complement_complement K.val
  right_inv D := by
    apply Subtype.ext
    exact complement_complement D.val

end Wave6FiniteCensus

namespace Wave6CensusRank

open Wave6ConcreteGroup

theorem census_hull_coe_eq_affineSpan (K : Finset Nodes) :
    (Wave6FiniteCensus.affineHull K : Set Nodes) =
      (affineSpan F2 (K : Set Nodes) : Set Nodes) := by
  apply Set.Subset.antisymm
  · exact Wave6FiniteCensus.affineHull_minimal K
      (affineSpan F2 (K : Set Nodes)) (subset_affineSpan F2 (K : Set Nodes))
  · have hle : affineSpan F2 (K : Set Nodes) ≤
        Wave6FiniteWitnesses.affineSubspaceOfTernaryClosed
          (Wave6FiniteCensus.affineHull K)
          (Wave6FiniteCensus.affineHull_closed K) :=
      (affineSpan_le).2 (Wave6FiniteCensus.subset_affineHull K)
    exact hle

theorem census_hull_coe_eq_group_hull
    (K : Finset Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (Wave6FiniteCensus.affineHull K : Set Nodes) =
      affineKeptHull (K : Set Nodes) a0 := by
  rw [census_hull_coe_eq_affineSpan]
  exact affineSpan_coe_eq_hull (K : Set Nodes) a0 ha0

def censusHullDirectionEquiv (K : Finset Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    {b : Nodes // b ∈ Wave6FiniteCensus.affineHull K} ≃
      keptDirection (K : Set Nodes) a0 where
  toFun b := ⟨b.1 - a0, by
    have hb : b.1 ∈ (Wave6FiniteCensus.affineHull K : Set Nodes) := b.2
    rw [census_hull_coe_eq_group_hull K a0 ha0] at hb
    exact hb⟩
  invFun v := ⟨v.1 + a0, by
    have hv : v.1 + a0 ∈ affineKeptHull (K : Set Nodes) a0 := by
      change v.1 + a0 - a0 ∈ keptDirection (K : Set Nodes) a0
      rw [add_sub_cancel_right]
      exact v.2
    rw [← census_hull_coe_eq_group_hull K a0 ha0] at hv
    exact hv⟩
  left_inv b := by
    apply Subtype.ext
    change b.1 - a0 + a0 = b.1
    exact sub_add_cancel _ _
  right_inv v := by
    apply Subtype.ext
    change v.1 + a0 - a0 = v.1
    exact add_sub_cancel_right _ _

noncomputable def finiteSubmoduleCoordinates (S : Submodule F2 Nodes) :
    S ≃ (Fin (Module.finrank F2 S) → F2) :=
  (Module.finBasis F2 S).equivFun.toEquiv

theorem submodule_card_eq_two_pow_finrank (S : Submodule F2 Nodes) :
    Nat.card S = 2 ^ Module.finrank F2 S := by
  calc
    Nat.card S = Nat.card (Fin (Module.finrank F2 S) → F2) :=
      Nat.card_congr (finiteSubmoduleCoordinates S)
    _ = 2 ^ Module.finrank F2 S := by
      simp [Nat.card_eq_fintype_card, F2]

theorem census_hull_card_eq_two_pow_finrank
    (K : Finset Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (Wave6FiniteCensus.affineHull K).card =
      2 ^ Module.finrank F2 (affineSpan F2 (K : Set Nodes)).direction := by
  rw [affineSpan_direction_eq (K : Set Nodes) a0 ha0]
  calc
    (Wave6FiniteCensus.affineHull K).card =
        Nat.card {b : Nodes // b ∈ Wave6FiniteCensus.affineHull K} := by
      simp [Nat.card_eq_fintype_card]
    _ = Nat.card (keptDirection (K : Set Nodes) a0) :=
      Nat.card_congr (censusHullDirectionEquiv K a0 ha0)
    _ = 2 ^ Module.finrank F2 (keptDirection (K : Set Nodes) a0) :=
      submodule_card_eq_two_pow_finrank _

theorem census_hull_card_pow_iff_finrank
    (K : Finset Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) (d : ℕ) (hd : d ≤ 4) :
    (Wave6FiniteCensus.affineHull K).card = 2 ^ d ↔
      Module.finrank F2 (affineSpan F2 (K : Set Nodes)).direction = d := by
  rw [census_hull_card_eq_two_pow_finrank K a0 ha0]
  have hrle :
      Module.finrank F2 (affineSpan F2 (K : Set Nodes)).direction ≤ 4 := by
    simpa only [nodes_finrank] using
      (Submodule.finrank_le (affineSpan F2 (K : Set Nodes)).direction)
  generalize hr :
    Module.finrank F2 (affineSpan F2 (K : Set Nodes)).direction = r at hrle ⊢
  interval_cases r <;> interval_cases d <;> norm_num

theorem census_hull_card_four_iff_finrank_two
    (K : Finset Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (Wave6FiniteCensus.affineHull K).card = 4 ↔
      Module.finrank F2 (affineSpan F2 (K : Set Nodes)).direction = 2 := by
  have h := census_hull_card_pow_iff_finrank K a0 ha0 2 (by decide)
  norm_num at h
  exact h

theorem census_hull_card_eight_iff_finrank_three
    (K : Finset Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (Wave6FiniteCensus.affineHull K).card = 8 ↔
      Module.finrank F2 (affineSpan F2 (K : Set Nodes)).direction = 3 := by
  have h := census_hull_card_pow_iff_finrank K a0 ha0 3 (by decide)
  norm_num at h
  exact h

theorem census_hull_card_sixteen_iff_finrank_four
    (K : Finset Nodes) (a0 : Nodes) (ha0 : a0 ∈ K) :
    (Wave6FiniteCensus.affineHull K).card = 16 ↔
      Module.finrank F2 (affineSpan F2 (K : Set Nodes)).direction = 4 := by
  have h := census_hull_card_pow_iff_finrank K a0 ha0 4 (by decide)
  norm_num at h
  exact h

theorem census_bad_nonempty (K : Finset Nodes)
    (hbad : Wave6FiniteCensus.affineHull K ≠ K) : K.Nonempty := by
  rcases Finset.eq_empty_or_nonempty K with h0 | hne
  · subst K
    exfalso
    apply hbad
    simp [Wave6FiniteCensus.affineHull, Wave6FiniteCensus.keptList,
      Wave6FiniteCensus.affineHullOfList]
  · exact hne

noncomputable def actualDimensionFamily (d : ℕ) : Finset (Finset Nodes) := by
  classical
  exact (Finset.univ : Finset (Finset Nodes)).filter (fun K =>
    K ≠ Finset.univ ∧ Wave6FiniteCensus.affineHull K ≠ K ∧
      Module.finrank F2 (affineSpan F2 (K : Set Nodes)).direction = d)

theorem class_two_eq_actualDimension :
    Wave6FiniteCensus.classFamily 2 = actualDimensionFamily 2 := by
  classical
  ext K
  simp only [Wave6FiniteCensus.classFamily, actualDimensionFamily,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change (K ≠ Finset.univ ∧ Wave6FiniteCensus.affineHull K ≠ K ∧
    (Wave6FiniteCensus.affineHull K).card = 4) ↔ _
  by_cases hb : Wave6FiniteCensus.affineHull K = K
  · simp [hb]
  · obtain ⟨a0, ha0⟩ := census_bad_nonempty K hb
    rw [census_hull_card_four_iff_finrank_two K a0 ha0]

theorem class_three_eq_actualDimension :
    Wave6FiniteCensus.classFamily 3 = actualDimensionFamily 3 := by
  classical
  ext K
  simp only [Wave6FiniteCensus.classFamily, actualDimensionFamily,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change (K ≠ Finset.univ ∧ Wave6FiniteCensus.affineHull K ≠ K ∧
    (Wave6FiniteCensus.affineHull K).card = 8) ↔ _
  by_cases hb : Wave6FiniteCensus.affineHull K = K
  · simp [hb]
  · obtain ⟨a0, ha0⟩ := census_bad_nonempty K hb
    rw [census_hull_card_eight_iff_finrank_three K a0 ha0]

theorem class_four_eq_actualDimension :
    Wave6FiniteCensus.classFamily 4 = actualDimensionFamily 4 := by
  classical
  ext K
  simp only [Wave6FiniteCensus.classFamily, actualDimensionFamily,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change (K ≠ Finset.univ ∧ Wave6FiniteCensus.affineHull K ≠ K ∧
    (Wave6FiniteCensus.affineHull K).card = 16) ↔ _
  by_cases hb : Wave6FiniteCensus.affineHull K = K
  · simp [hb]
  · obtain ⟨a0, ha0⟩ := census_bad_nonempty K hb
    rw [census_hull_card_sixteen_iff_finrank_four K a0 ha0]

theorem actual_dimension_two_count :
    (actualDimensionFamily 2).card = 560 := by
  rw [← class_two_eq_actualDimension]
  exact Wave6FiniteCensus.bad_hull_card_four_count

theorem actual_dimension_three_count :
    (actualDimensionFamily 3).card = 4440 := by
  rw [← class_three_eq_actualDimension]
  exact Wave6FiniteCensus.bad_hull_card_eight_count

theorem actual_dimension_four_count :
    (actualDimensionFamily 4).card = 60228 := by
  rw [← class_four_eq_actualDimension]
  exact Wave6FiniteCensus.bad_hull_card_sixteen_count

theorem mem_actualDimensionFamily_iff (K : Finset Nodes) (d : ℕ) :
    K ∈ actualDimensionFamily d ↔
      K ≠ Finset.univ ∧
      (¬ ∃ A : AffineSubspace F2 Nodes, (A : Set Nodes) = (K : Set Nodes)) ∧
      Module.finrank F2 (affineSpan F2 (K : Set Nodes)).direction = d := by
  classical
  simp only [actualDimensionFamily, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Wave6FiniteCensus.affineHull_eq_self_iff_actual_affine_subspace K]

end Wave6CensusRank

namespace Wave6CensusGroupOrders

open Wave6ConcreteGroup Wave6CensusRank Wave6FiniteCensus

theorem actualDimension_group_card (K : Finset Nodes) (d : ℕ)
    (hK : K ∈ actualDimensionFamily d) :
    Nat.card (Gamma ⧸ keptNormal (K : Set Nodes)) = 2 ^ (4 - d) := by
  classical
  have hh := (Finset.mem_filter.mp hK).2
  change K ≠ Finset.univ ∧ affineHull K ≠ K ∧
    Module.finrank F2 (affineSpan F2 (K : Set Nodes)).direction = d at hh
  obtain ⟨a0, ha0⟩ := census_bad_nonempty K hh.2.1
  rw [orbifoldAffineDimension_card (K : Set Nodes) a0 ha0, hh.2.2]

theorem class_two_group_card (K : Finset Nodes) (hK : K ∈ classFamily 2) :
    Nat.card (Gamma ⧸ keptNormal (K : Set Nodes)) = 4 := by
  rw [class_two_eq_actualDimension] at hK
  have hc := actualDimension_group_card K 2 hK
  norm_num at hc
  exact hc

theorem class_three_group_card (K : Finset Nodes) (hK : K ∈ classFamily 3) :
    Nat.card (Gamma ⧸ keptNormal (K : Set Nodes)) = 2 := by
  rw [class_three_eq_actualDimension] at hK
  have hc := actualDimension_group_card K 3 hK
  norm_num at hc
  exact hc

theorem class_four_group_card (K : Finset Nodes) (hK : K ∈ classFamily 4) :
    Nat.card (Gamma ⧸ keptNormal (K : Set Nodes)) = 1 := by
  rw [class_four_eq_actualDimension] at hK
  have hc := actualDimension_group_card K 4 hK
  norm_num at hc
  exact hc

theorem mem_nontrivialBadFamily_iff_group_card (K : Finset Nodes) :
    K ∈ nontrivialBadFamily ↔ K ≠ Finset.univ ∧ affineHull K ≠ K ∧
      1 < Nat.card (Gamma ⧸ keptNormal (K : Set Nodes)) := by
  classical
  constructor
  · intro hK
    rcases Finset.mem_union.mp hK with h2 | h3
    · have hh := (Finset.mem_filter.mp h2).2
      change K ≠ Finset.univ ∧ affineHull K ≠ K ∧
        (affineHull K).card = 4 at hh
      refine ⟨hh.1, hh.2.1, ?_⟩
      rw [class_two_group_card K h2]
      decide
    · have hh := (Finset.mem_filter.mp h3).2
      change K ≠ Finset.univ ∧ affineHull K ≠ K ∧
        (affineHull K).card = 8 at hh
      refine ⟨hh.1, hh.2.1, ?_⟩
      rw [class_three_group_card K h3]
      decide
  · rintro ⟨hp, hb, hn⟩
    have hbad : K ∈ badFamily := by
      apply Finset.mem_sdiff.mpr
      constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ K, hp⟩
      · intro hg
        have hh := (Finset.mem_filter.mp hg).2
        change K ≠ Finset.univ ∧ affineHull K = K at hh
        exact hb hh.2
    rcases bad_hull_card_cases K hbad with h4 | h8 | h16
    · apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ K, hp, hb, h4⟩)
    · apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ K, hp, hb, h8⟩)
    · have hK4 : K ∈ classFamily 4 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ K, hp, hb, h16⟩
      rw [class_four_group_card K hK4] at hn
      omega

theorem mem_nontrivialBadFamily_iff_actual (K : Finset Nodes) :
    K ∈ nontrivialBadFamily ↔ K ≠ Finset.univ ∧
      (¬ ∃ A : AffineSubspace F2 Nodes, (A : Set Nodes) = (K : Set Nodes)) ∧
      1 < Nat.card (Gamma ⧸ keptNormal (K : Set Nodes)) := by
  rw [mem_nontrivialBadFamily_iff_group_card]
  simp only [ne_eq, affineHull_eq_self_iff_actual_affine_subspace]

noncomputable def actualNontrivialBadFamily : Finset (Finset Nodes) := by
  classical
  exact (Finset.univ : Finset (Finset Nodes)).filter (fun K =>
    K ≠ Finset.univ ∧
      (¬ ∃ A : AffineSubspace F2 Nodes, (A : Set Nodes) = (K : Set Nodes)) ∧
      1 < Nat.card (Gamma ⧸ keptNormal (K : Set Nodes)))

theorem actualNontrivialBadFamily_eq :
    actualNontrivialBadFamily = nontrivialBadFamily := by
  classical
  ext K
  simp only [actualNontrivialBadFamily, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (mem_nontrivialBadFamily_iff_actual K).symm

theorem actual_nontrivial_bad_count :
    actualNontrivialBadFamily.card = 5000 := by
  rw [actualNontrivialBadFamily_eq]
  exact nontrivial_bad_count

end Wave6CensusGroupOrders

namespace Wave6DiscChains

open BombieriLangHeights.Arithmetic.Hyperbolic

def discRadius (δ : ℝ) : ℝ :=
  (Real.exp δ - 1) / (Real.exp δ + 1)

theorem discRadius_spec (δ : ℝ) (hδ : 0 < δ) :
    0 < discRadius δ ∧ discRadius δ < 1 ∧
      Real.log ((1 + discRadius δ) / (1 - discRadius δ)) = δ := by
  have he : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ
  have hd : 0 < Real.exp δ + 1 := by positivity
  have hr0 : 0 < discRadius δ := by
    exact div_pos (sub_pos.mpr he) hd
  have hr1 : discRadius δ < 1 := by
    apply (div_lt_one hd).mpr
    linarith
  have hratio :
      (1 + discRadius δ) / (1 - discRadius δ) = Real.exp δ := by
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr hr1))).mpr
    dsimp [discRadius]
    field_simp [ne_of_gt hd]; ring
  refine ⟨hr0, hr1, ?_⟩
  rw [hratio, Real.log_exp]

theorem entire_step {N : ℕ} {S : Set (Space N)}
    (f : ℂ → Space N) (hf : Differentiable ℂ f)
    (hS : ∀ z, f z ∈ S) (u v : ℂ)
    (L δ : ℝ) (hδ : 0 < δ) (p : Space N)
    (hstart : Chain S L p (f u)) :
    Chain S (L + δ) p (f v) := by
  obtain ⟨hr0, hr1, hrlog⟩ := discRadius_spec δ hδ
  let a : ℂ := (discRadius δ : ℂ)
  have hnorm : ‖a‖ = discRadius δ := by
    simp [a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have ha : a ≠ 0 := by
    intro h
    have hh := hnorm
    rw [h, norm_zero] at hh
    exact (ne_of_gt hr0) hh.symm
  have ha1 : ‖a‖ < 1 := by
    simpa only [hnorm] using hr1
  have hcost : Real.log ((1 + ‖a‖) / (1 - ‖a‖)) = δ := by
    simpa only [hnorm] using hrlog
  let X : ℂ → Space N := fun z => f (u + (v - u) * (z / a))
  have hX : Differentiable ℂ X := by
    exact hf.comp (by fun_prop)
  have hX0 : X 0 = f u := by
    simp [X]
  have hXa : X a = f v := by
    change f (u + (v - u) * (a / a)) = f v
    congr 1
    rw [div_self ha]
    ring
  have hbegin : Chain S L p (X 0) := by
    rw [hX0]
    exact hstart
  have hnew := Chain.step (S := S) L p X a 1 hX.differentiableOn
    (fun z _ => hS (u + (v - u) * (z / a))) ha1 one_ne_zero hbegin
  simpa only [hcost, one_smul, hXa] using hnew

def ThreeEntireCurves {N : ℕ} (S : Set (Space N)) (p q : Space N) : Prop :=
  ∃ f g h : ℂ → Space N,
    Differentiable ℂ f ∧ Differentiable ℂ g ∧ Differentiable ℂ h ∧
    (∀ s, f s ∈ S) ∧ (∀ s, g s ∈ S) ∧ (∀ s, h s ∈ S) ∧
    f 0 = p ∧ f 1 = g 0 ∧ g 1 = h 0 ∧ h 1 = q

theorem short_chains_of_three_entire_curves {N : ℕ}
    {S : Set (Space N)} {p q : Space N}
    (hcurves : ThreeEntireCurves S p q) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, L < ε ∧ Chain S L p q := by
  rcases hcurves with
    ⟨f, g, h, hf, hg, hh, hfS, hgS, hhS, hf0, hfg, hgh, hh1⟩
  intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hzero : Chain S 0 p p := by
    simpa only [one_smul] using Chain.refl (S := S) p 1 one_ne_zero
  have hstart : Chain S 0 p (f 0) := by
    simpa only [hf0] using hzero
  have hfirst := entire_step f hf hfS 0 1 0 δ hδ p hstart
  have hsecondStart : Chain S (0 + δ) p (g 0) := by
    rw [← hfg]
    exact hfirst
  have hsecond :=
    entire_step g hg hgS 0 1 (0 + δ) δ hδ p hsecondStart
  have hthirdStart : Chain S ((0 + δ) + δ) p (h 0) := by
    rw [← hgh]
    exact hsecond
  have hthird :=
    entire_step h hh hhS 0 1 ((0 + δ) + δ) δ hδ p hthirdStart
  refine ⟨((0 + δ) + δ) + δ, ?_, ?_⟩
  · dsimp [δ]
    linarith
  · simpa only [hh1] using hthird

def EntireLink {N : ℕ} (S : Set (Space N)) (p q : Space N) : Prop :=
  ∃ f : ℂ → Space N, Differentiable ℂ f ∧ (∀ s, f s ∈ S) ∧
    f 0 = p ∧ f 1 = q

theorem constant_link {N : ℕ} {S : Set (Space N)}
    (p : Space N) (hp : p ∈ S) : EntireLink S p p := by
  exact ⟨fun _ => p, differentiable_const p, fun _ => hp, rfl, rfl⟩

theorem three_links {N : ℕ} {S : Set (Space N)}
    {p r s q : Space N} (h1 : EntireLink S p r)
    (h2 : EntireLink S r s) (h3 : EntireLink S s q) :
    ThreeEntireCurves S p q := by
  rcases h1 with ⟨f, hf, hfS, hf0, hf1⟩
  rcases h2 with ⟨g, hg, hgS, hg0, hg1⟩
  rcases h3 with ⟨h, hh, hhS, hh0, hh1⟩
  exact ⟨f, g, h, hf, hg, hh, hfS, hgS, hhS, hf0,
    hf1.trans hg0.symm, hg1.trans hh0.symm, hh1⟩

theorem chain_length_nonnegative {N : ℕ} {S : Set (Space N)}
    {L : ℝ} {p q : Space N} (h : Chain S L p q) : 0 ≤ L := by
  induction h with
  | refl p c hc => exact le_rfl
  | step L p X a c hX hS ha hc hprevious ih =>
      have hden : 0 < 1 - ‖a‖ := sub_pos.mpr ha
      have hratio : 1 ≤ (1 + ‖a‖) / (1 - ‖a‖) := by
        apply (le_div_iff₀ hden).mpr
        have hn := norm_nonneg a
        linarith
      exact add_nonneg ih (Real.log_nonneg hratio)

end Wave6DiscChains

namespace Wave6KummerCover

open BombieriLangHeights.Arithmetic.Hyperbolic Wave6DiscChains

def Safe (A B : Set ℂ) : Set (Space 2) :=
  {p | p 0 ∉ A ∨ p 1 ∉ B}

theorem eta_two (p : Space 2) : ![p 0, p 1] = p := by
  funext i
  fin_cases i <;> rfl

theorem horizontal_link (A B : Set ℂ) (z z' w : ℂ) (hw : w ∉ B) :
    EntireLink (Safe A B) ![z, w] ![z', w] := by
  refine ⟨fun s => ![(1 - s) * z + s * z', w], ?_, ?_, ?_, ?_⟩
  · apply differentiable_pi.mpr
    intro i
    (fin_cases i <;> simp); fun_prop
  · intro s
    exact Or.inr hw
  · funext i
    fin_cases i <;> simp
  · funext i
    fin_cases i <;> simp

theorem vertical_link (A B : Set ℂ) (z w w' : ℂ) (hz : z ∉ A) :
    EntireLink (Safe A B) ![z, w] ![z, w'] := by
  refine ⟨fun s => ![z, (1 - s) * w + s * w'], ?_, ?_, ?_, ?_⟩
  · apply differentiable_pi.mpr
    intro i
    (fin_cases i <;> simp); fun_prop
  · intro s
    exact Or.inl hz
  · funext i
    fin_cases i <;> simp
  · funext i
    fin_cases i <;> simp

theorem safe_three_entire_curves (A B : Set ℂ) (a b : ℂ)
    (ha : a ∉ A) (hb : b ∉ B) (p q : Space 2)
    (hp : p ∈ Safe A B) (hq : q ∈ Safe A B) :
    ThreeEntireCurves (Safe A B) p q := by
  have hqv : ![q 0, q 1] ∈ Safe A B := by
    simpa only [eta_two] using hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have h := three_links
      (vertical_link A B (p 0) (p 1) b hp)
      (horizontal_link A B (p 0) (q 0) b hb)
      (vertical_link A B (q 0) b (q 1) hq)
    simpa only [eta_two] using h
  · have h := three_links
      (vertical_link A B (p 0) (p 1) (q 1) hp)
      (horizontal_link A B (p 0) (q 0) (q 1) hq)
      (constant_link ![q 0, q 1] hqv)
    simpa only [eta_two] using h
  · have h := three_links
      (horizontal_link A B (p 0) (q 0) (p 1) hp)
      (vertical_link A B (q 0) (p 1) (q 1) hq)
      (constant_link ![q 0, q 1] hqv)
    simpa only [eta_two] using h
  · have h := three_links
      (horizontal_link A B (p 0) a (p 1) hp)
      (vertical_link A B a (p 1) (q 1) ha)
      (horizontal_link A B a (q 0) (q 1) hq)
    simpa only [eta_two] using h

def HalfPeriods (τ : ℂ) : Set ℂ :=
  {z | ∃ m n : ℤ, 2 * z = (m : ℂ) + (n : ℂ) * τ}

theorem one_third_safe (τ : ℂ) (hτ : τ.im ≠ 0) :
    (1 / 3 : ℂ) ∉ HalfPeriods τ := by
  rintro ⟨m, n, h⟩
  have hi := congrArg Complex.im h
  norm_num [Complex.mul_im] at hi
  have hn : n = 0 := hi.resolve_right hτ
  subst n
  have hr := congrArg Complex.re h
  have hmR : (2 : ℝ) = 3 * (m : ℝ) := by
    norm_num at hr
    linarith
  have hm : (2 : ℤ) = 3 * m := by exact_mod_cast hmR
  omega

theorem kummer_cover_short_chains (τ₁ τ₂ : ℂ)
    (hτ₁ : τ₁.im ≠ 0) (hτ₂ : τ₂.im ≠ 0)
    (p q : Space 2)
    (hp : p ∈ Safe (HalfPeriods τ₁) (HalfPeriods τ₂))
    (hq : q ∈ Safe (HalfPeriods τ₁) (HalfPeriods τ₂)) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, L < ε ∧
      Chain (Safe (HalfPeriods τ₁) (HalfPeriods τ₂)) L p q := by
  apply short_chains_of_three_entire_curves
  exact safe_three_entire_curves
    (HalfPeriods τ₁) (HalfPeriods τ₂)
    (1 / 3) (1 / 3)
    (one_third_safe τ₁ hτ₁) (one_third_safe τ₂ hτ₂) p q hp hq

end Wave6KummerCover

namespace Wave6KummerQuotient

open Wave6ConcreteGroup Wave6KummerCover Wave6DiscChains
open BombieriLangHeights.Arithmetic.Hyperbolic

noncomputable section

def latticePoint (τ₁ τ₂ : ℂ) : Lattice →+ Space 2 where
  toFun v := ![(v 0 : ℂ) + (v 1 : ℂ) * τ₁,
    (v 2 : ℂ) + (v 3 : ℂ) * τ₂]
  map_zero' := by
    funext i
    fin_cases i <;> simp
  map_add' v w := by
    funext i
    fin_cases i <;> simp <;> ring

def flip (e : F2) (p : Space 2) : Space 2 :=
  if e = 0 then p else -p

theorem flip_add (e : F2) (p q : Space 2) :
    flip e (p + q) = flip e p + flip e q := by
  by_cases he : e = 0
  · simp [flip, he]
  · simp [flip, he]
    abel

theorem flip_comp (e d : F2) (p : Space 2) :
    flip (e + d) p = flip e (flip d p) := by
  have h11 : (1 : F2) + 1 = 0 := by decide
  rcases f2_cases e with rfl | rfl <;>
    rcases f2_cases d with rfl | rfl
  · simp [flip]
  · simp [flip]
  · simp [flip]
  · simp [flip, h11]

theorem latticePoint_twist (τ₁ τ₂ : ℂ) (e : F2) (v : Lattice) :
    latticePoint τ₁ τ₂ (twist e v) = flip e (latticePoint τ₁ τ₂ v) := by
  by_cases he : e = 0 <;> simp [twist, flip, he]

def act (τ₁ τ₂ : ℂ) (g : Gamma) (p : Space 2) : Space 2 :=
  latticePoint τ₁ τ₂ g.1 + flip g.2 p

theorem act_one (τ₁ τ₂ : ℂ) (p : Space 2) :
    act τ₁ τ₂ 1 p = p := by
  simp [act, flip]

theorem act_mul (τ₁ τ₂ : ℂ) (g h : Gamma) (p : Space 2) :
    act τ₁ τ₂ (g * h) p = act τ₁ τ₂ g (act τ₁ τ₂ h p) := by
  simp only [act, mul_first, mul_second, map_add, latticePoint_twist,
    flip_add, flip_comp]
  abel

theorem half_shift_iff (τ : ℂ) (m n : ℤ) (z : ℂ) :
    ((m : ℂ) + (n : ℂ) * τ + z) ∈ HalfPeriods τ ↔
      z ∈ HalfPeriods τ := by
  constructor
  · rintro ⟨r, s, h⟩
    refine ⟨r - 2 * m, s - 2 * n, ?_⟩
    push_cast
    linear_combination h
  · rintro ⟨r, s, h⟩
    refine ⟨2 * m + r, 2 * n + s, ?_⟩
    push_cast
    linear_combination h

theorem half_neg_iff (τ z : ℂ) :
    -z ∈ HalfPeriods τ ↔ z ∈ HalfPeriods τ := by
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨-m, -n, ?_⟩
    push_cast
    linear_combination -h
  · rintro ⟨m, n, h⟩
    refine ⟨-m, -n, ?_⟩
    push_cast
    linear_combination -h

theorem act_safe_iff (τ₁ τ₂ : ℂ) (g : Gamma) (p : Space 2) :
    act τ₁ τ₂ g p ∈ Safe (HalfPeriods τ₁) (HalfPeriods τ₂) ↔
      p ∈ Safe (HalfPeriods τ₁) (HalfPeriods τ₂) := by
  by_cases he : g.2 = 0 <;>
    simp [Safe, act, latticePoint, flip, he, half_shift_iff, half_neg_iff,
      Matrix.vecHead, Matrix.vecTail]

abbrev SafeCover (τ₁ τ₂ : ℂ) :=
  {p : Space 2 // p ∈ Safe (HalfPeriods τ₁) (HalfPeriods τ₂)}

instance (τ₁ τ₂ : ℂ) : MulAction Gamma (SafeCover τ₁ τ₂) where
  smul g p :=
    ⟨act τ₁ τ₂ g p.val, (act_safe_iff τ₁ τ₂ g p.val).mpr p.property⟩
  one_smul p := by
    apply Subtype.ext
    exact act_one τ₁ τ₂ p.val
  mul_smul g h p := by
    apply Subtype.ext
    exact act_mul τ₁ τ₂ g h p.val

theorem lattice_pair_zero (τ : ℂ) (hτ : τ.im ≠ 0) (m n : ℤ)
    (h : (m : ℂ) + (n : ℂ) * τ = 0) : m = 0 ∧ n = 0 := by
  have hi := congrArg Complex.im h
  have hnτ : (n : ℝ) * τ.im = 0 := by
    simpa [Complex.mul_im] using hi
  have hnR : (n : ℝ) = 0 :=
    (mul_eq_zero.mp hnτ).resolve_right hτ
  have hn : n = 0 := by exact_mod_cast hnR
  subst n
  have hmC : (m : ℂ) = 0 := by simpa using h
  have hm : m = 0 := by exact_mod_cast hmC
  exact ⟨hm, rfl⟩

theorem latticePoint_eq_zero (τ₁ τ₂ : ℂ) (hτ₁ : τ₁.im ≠ 0)
    (hτ₂ : τ₂.im ≠ 0) (v : Lattice)
    (h : latticePoint τ₁ τ₂ v = 0) : v = 0 := by
  have h01 : (v 0 : ℂ) + (v 1 : ℂ) * τ₁ = 0 := by
    simpa [latticePoint] using congrFun h 0
  have h23 : (v 2 : ℂ) + (v 3 : ℂ) * τ₂ = 0 := by
    simpa [latticePoint] using congrFun h 1
  obtain ⟨h0, h1⟩ := lattice_pair_zero τ₁ hτ₁ (v 0) (v 1) h01
  obtain ⟨h2, h3⟩ := lattice_pair_zero τ₂ hτ₂ (v 2) (v 3) h23
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

theorem act_free (τ₁ τ₂ : ℂ) (hτ₁ : τ₁.im ≠ 0) (hτ₂ : τ₂.im ≠ 0)
    (g : Gamma) (p : Space 2)
    (hp : p ∈ Safe (HalfPeriods τ₁) (HalfPeriods τ₂))
    (hfix : act τ₁ τ₂ g p = p) : g = 1 := by
  rcases g with ⟨v, e⟩
  by_cases he : e = 0
  · have hh : latticePoint τ₁ τ₂ v + p = p := by
      simpa [act, flip, he] using hfix
    have hvp : latticePoint τ₁ τ₂ v = 0 := by
      calc
        latticePoint τ₁ τ₂ v =
            (latticePoint τ₁ τ₂ v + p) - p := by abel
        _ = p - p := by rw [hh]
        _ = 0 := sub_self p
    have hv := latticePoint_eq_zero τ₁ τ₂ hτ₁ hτ₂ v hvp
    apply Prod.ext
    · exact hv
    · exact he
  · have h0 : 2 * p 0 = (v 0 : ℂ) + (v 1 : ℂ) * τ₁ := by
      have hh : (v 0 : ℂ) + (v 1 : ℂ) * τ₁ - p 0 = p 0 := by
        simpa [act, latticePoint, flip, he, sub_eq_add_neg] using congrFun hfix 0
      linear_combination -hh
    have h1 : 2 * p 1 = (v 2 : ℂ) + (v 3 : ℂ) * τ₂ := by
      have hh : (v 2 : ℂ) + (v 3 : ℂ) * τ₂ - p 1 = p 1 := by
        simpa [act, latticePoint, flip, he, sub_eq_add_neg] using congrFun hfix 1
      linear_combination -hh
    rcases hp with hp | hp
    · exact False.elim (hp ⟨v 0, v 1, h0⟩)
    · exact False.elim (hp ⟨v 2, v 3, h1⟩)

theorem safe_cover_action_free (τ₁ τ₂ : ℂ) (hτ₁ : τ₁.im ≠ 0)
    (hτ₂ : τ₂.im ≠ 0) (g : Gamma) (p : SafeCover τ₁ τ₂)
    (h : g • p = p) : g = 1 :=
  act_free τ₁ τ₂ hτ₁ hτ₂ g p.val p.property (congrArg Subtype.val h)

def OrbitRel {τ₁ τ₂ : ℂ} (p q : SafeCover τ₁ τ₂) : Prop :=
  ∃ g : Gamma, g • p = q

theorem orbitRel_refl {τ₁ τ₂ : ℂ} (p : SafeCover τ₁ τ₂) :
    OrbitRel p p :=
  ⟨1, one_smul Gamma p⟩

theorem orbitRel_symm {τ₁ τ₂ : ℂ} {p q : SafeCover τ₁ τ₂}
    (h : OrbitRel p q) : OrbitRel q p := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [← hg, inv_smul_smul]

theorem orbitRel_trans {τ₁ τ₂ : ℂ} {p q r : SafeCover τ₁ τ₂}
    (h : OrbitRel p q) (h' : OrbitRel q r) : OrbitRel p r := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨k * g, ?_⟩
  rw [mul_smul, hg, hk]

def orbitSetoid (τ₁ τ₂ : ℂ) : Setoid (SafeCover τ₁ τ₂) where
  r := OrbitRel
  iseqv := ⟨orbitRel_refl, orbitRel_symm, orbitRel_trans⟩

def KummerAllSetModel (τ₁ τ₂ : ℂ) :=
  Quotient (orbitSetoid τ₁ τ₂)

def classOf {τ₁ τ₂ : ℂ} (p : SafeCover τ₁ τ₂) :
    KummerAllSetModel τ₁ τ₂ :=
  Quotient.mk (orbitSetoid τ₁ τ₂) p

theorem classOf_eq_iff {τ₁ τ₂ : ℂ} (p q : SafeCover τ₁ τ₂) :
    classOf p = classOf q ↔ ∃ g : Gamma, g • p = q :=
  ⟨@Quotient.exact _ (orbitSetoid τ₁ τ₂) p q,
   @Quotient.sound _ (orbitSetoid τ₁ τ₂) p q⟩

theorem every_representative_pair_short_chains (τ₁ τ₂ : ℂ)
    (hτ₁ : τ₁.im ≠ 0) (hτ₂ : τ₂.im ≠ 0) (p q : SafeCover τ₁ τ₂) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, L < ε ∧
      Chain (Safe (HalfPeriods τ₁) (HalfPeriods τ₂)) L p.val q.val :=
  kummer_cover_short_chains τ₁ τ₂ hτ₁ hτ₂
    p.val q.val p.property q.property

end

end Wave6KummerQuotient

namespace Wave6E8

abbrev V4 := Fin 4 → ℂ

def E8Cone (p : V4) : Prop :=
  p 3 ^ 2 = p 2 ^ 3 + p 0 * p 1 ^ 5

def E8RegularCone (p : V4) : Prop :=
  E8Cone p ∧ (p 1 ≠ 0 ∨ p 2 ≠ 0 ∨ p 3 ≠ 0)

def E8JacobianZero (p : V4) : Prop :=
  -(p 1 ^ 5) = 0 ∧ -(5 * p 0 * p 1 ^ 4) = 0 ∧
  -(3 * p 2 ^ 2) = 0 ∧ 2 * p 3 = 0

theorem partial_x (x y z w : ℂ) :
    HasDerivAt (fun q : ℂ => w ^ 2 - z ^ 3 - q * y ^ 5) (-(y ^ 5)) x := by
  simpa using ((hasDerivAt_id x).mul_const (y ^ 5)).const_sub (w ^ 2 - z ^ 3)

theorem partial_y (x y z w : ℂ) :
    HasDerivAt (fun q : ℂ => w ^ 2 - z ^ 3 - x * q ^ 5)
      (-(5 * x * y ^ 4)) y := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (((hasDerivAt_id y).pow 5).const_mul x).const_sub (w ^ 2 - z ^ 3)

theorem partial_z (x y z w : ℂ) :
    HasDerivAt (fun q : ℂ => w ^ 2 - q ^ 3 - x * y ^ 5)
      (-(3 * z ^ 2)) z := by
  simpa using (((hasDerivAt_const z (w ^ 2)).sub
    ((hasDerivAt_id z).pow 3)).sub_const (x * y ^ 5))

theorem partial_w (x y z w : ℂ) :
    HasDerivAt (fun q : ℂ => q ^ 2 - z ^ 3 - x * y ^ 5) (2 * w) w := by
  simpa using
    (((hasDerivAt_id w).pow 2).sub_const (z ^ 3)).sub_const (x * y ^ 5)

theorem jacobian_zero_iff (p : V4) :
    E8JacobianZero p ↔ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 := by
  constructor
  · intro h
    have hy5 : p 1 ^ 5 = 0 := by simpa using h.1
    have hy : p 1 = 0 := by
      by_contra hn
      exact (pow_ne_zero 5 hn) hy5
    have hz2 : p 2 ^ 2 = 0 := by
      have hh : (3 : ℂ) * p 2 ^ 2 = 0 := by simpa using h.2.2.1
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    have hz : p 2 = 0 := by
      by_contra hn
      exact (pow_ne_zero 2 hn) hz2
    have hw : p 3 = 0 :=
      (mul_eq_zero.mp h.2.2.2).resolve_left (by norm_num)
    exact ⟨hy, hz, hw⟩
  · rintro ⟨hy, hz, hw⟩
    simp [E8JacobianZero, hy, hz, hw]

theorem unique_nonzero_jacobian_orbit (p : V4) (hp : p ≠ 0)
    (hj : E8JacobianZero p) :
    ∃ c : ℂ, c ≠ 0 ∧ p = ![c, 0, 0, 0] := by
  obtain ⟨hy, hz, hw⟩ := (jacobian_zero_iff p).mp hj
  have hx : p 0 ≠ 0 := by
    intro hh
    apply hp
    funext i
    fin_cases i <;> simp [hh, hy, hz, hw]
  refine ⟨p 0, hx, ?_⟩
  funext i
  fin_cases i <;> simp [hy, hz, hw]

theorem singular_positive_witness :
    E8Cone ![1, 0, 0, 0] ∧ E8JacobianZero ![1, 0, 0, 0] := by
  norm_num [E8Cone, E8JacobianZero]

theorem nonsingular_positive_witness :
    E8RegularCone ![0, 1, 0, 0] ∧ ¬ E8JacobianZero ![0, 1, 0, 0] := by
  norm_num [E8RegularCone, E8Cone, E8JacobianZero]

theorem boundary_nonsingular_witness :
    E8RegularCone ![0, 0, 1, 1] := by
  norm_num [E8RegularCone, E8Cone]

theorem boundary_nonzero (p : V4) (hp : E8RegularCone p) (hy : p 1 = 0) :
    p 2 ≠ 0 ∧ p 3 ≠ 0 := by
  have hz : p 2 ≠ 0 := by
    rcases hp.2 with hn | hn | hn
    · exact False.elim (hn hy)
    · exact hn
    · intro hz
      have hw2 : p 3 ^ 2 = 0 := by
        simpa [E8Cone, hy, hz] using hp.1
      exact (pow_ne_zero 2 hn) hw2
  have hw : p 3 ≠ 0 := by
    intro hw
    have hz3 : p 2 ^ 3 = 0 := by
      have hh := hp.1
      dsimp [E8Cone] at hh
      simpa [hy, hw] using hh.symm
    exact (pow_ne_zero 3 hz) hz3
  exact ⟨hz, hw⟩

def bridge (p : V4) (s : ℂ) : V4 :=
  let c := p 0 / (2 * p 3)
  ![p 0 + c ^ 2 * s ^ 5, s, p 2, p 3 + c * s ^ 5]

theorem bridge_identity (x z w c s : ℂ) (h : w ^ 2 = z ^ 3)
    (hc : 2 * w * c = x) :
    (w + c * s ^ 5) ^ 2 =
      z ^ 3 + (x + c ^ 2 * s ^ 5) * s ^ 5 := by
  linear_combination h + s ^ 5 * hc

theorem bridge_coefficient (x w : ℂ) (hw : w ≠ 0) :
    2 * w * (x / (2 * w)) = x := by
  field_simp [hw]

theorem bridge_regular (p : V4) (hp : E8RegularCone p) (hy : p 1 = 0)
    (s : ℂ) : E8RegularCone (bridge p s) := by
  obtain ⟨hz, hw⟩ := boundary_nonzero p hp hy
  constructor
  · change (p 3 + p 0 / (2 * p 3) * s ^ 5) ^ 2 =
      p 2 ^ 3 + (p 0 + (p 0 / (2 * p 3)) ^ 2 * s ^ 5) * s ^ 5
    apply bridge_identity
    · simpa [E8Cone, hy] using hp.1
    · exact bridge_coefficient (p 0) (p 3) hw
  · exact Or.inr (Or.inl hz)

theorem bridge_zero (p : V4) (hy : p 1 = 0) : bridge p 0 = p := by
  funext i
  fin_cases i <;> simp [bridge, hy]

theorem bridge_differentiable (p : V4) : Differentiable ℂ (bridge p) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [bridge]

def e8Param (y u v : ℂ) : V4 :=
  ![y * (v ^ 2 - u ^ 3), y, y ^ 2 * u, y ^ 3 * v]

theorem param_on_cone (y u v : ℂ) : E8Cone (e8Param y u v) := by
  dsimp [E8Cone, e8Param]
  ring

theorem x_normalization (x y z w : ℂ) (hy : y ≠ 0)
    (h : w ^ 2 = z ^ 3 + x * y ^ 5) :
    y * ((w / y ^ 3) ^ 2 - (z / y ^ 2) ^ 3) = x := by
  calc
    y * ((w / y ^ 3) ^ 2 - (z / y ^ 2) ^ 3) =
        y * ((w ^ 2 - z ^ 3) / y ^ 6) := by
          field_simp [hy]
    _ = y * ((x * y ^ 5) / y ^ 6) := by
      rw [h]
      ring
    _ = x := by
      field_simp [hy]

theorem param_recover (p : V4) (hp : E8Cone p) (hy : p 1 ≠ 0) :
    e8Param (p 1) (p 2 / p 1 ^ 2) (p 3 / p 1 ^ 3) = p := by
  funext i
  fin_cases i
  · change p 1 * ((p 3 / p 1 ^ 3) ^ 2 - (p 2 / p 1 ^ 2) ^ 3) = p 0
    exact x_normalization (p 0) (p 1) (p 2) (p 3) hy hp
  · rfl
  · change p 1 ^ 2 * (p 2 / p 1 ^ 2) = p 2
    field_simp [hy]
  · change p 1 ^ 3 * (p 3 / p 1 ^ 3) = p 3
    field_simp [hy]

def lerp (a b s : ℂ) : ℂ :=
  (1 - s) * a + s * b

theorem lerp_zero (a b : ℂ) : lerp a b 0 = a := by
  simp [lerp]

theorem lerp_one (a b : ℂ) : lerp a b 1 = b := by
  simp [lerp]

def interiorY (p q : V4) (s : ℂ) : ℂ :=
  p 1 * Complex.exp (s * Complex.log (q 1 / p 1))

theorem interiorY_zero (p q : V4) :
    interiorY p q 0 = p 1 := by
  simp [interiorY]

theorem interiorY_one (p q : V4) (hp : p 1 ≠ 0) (hq : q 1 ≠ 0) :
    interiorY p q 1 = q 1 := by
  simp only [interiorY, one_mul, Complex.exp_log (div_ne_zero hq hp)]
  field_simp [hp]

theorem interiorY_ne_zero (p q : V4) (hp : p 1 ≠ 0) (s : ℂ) :
    interiorY p q s ≠ 0 :=
  mul_ne_zero hp (Complex.exp_ne_zero _)

def interiorCurve (p q : V4) (s : ℂ) : V4 :=
  e8Param (interiorY p q s)
    (lerp (p 2 / p 1 ^ 2) (q 2 / q 1 ^ 2) s)
    (lerp (p 3 / p 1 ^ 3) (q 3 / q 1 ^ 3) s)

theorem interior_regular (p q : V4) (hp : p 1 ≠ 0) (s : ℂ) :
    E8RegularCone (interiorCurve p q s) := by
  exact ⟨param_on_cone _ _ _, Or.inl (interiorY_ne_zero p q hp s)⟩

theorem interior_zero (p q : V4) (hp : E8Cone p) (hy : p 1 ≠ 0) :
    interiorCurve p q 0 = p := by
  simpa only [interiorCurve, interiorY_zero, lerp_zero] using
    param_recover p hp hy

theorem interior_one (p q : V4) (hp : p 1 ≠ 0)
    (hq : E8Cone q) (hy : q 1 ≠ 0) :
    interiorCurve p q 1 = q := by
  simpa only [interiorCurve, interiorY_one p q hp hy, lerp_one] using
    param_recover q hq hy

theorem interior_differentiable (p q : V4) :
    Differentiable ℂ (interiorCurve p q) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [interiorCurve, e8Param, interiorY, lerp] <;> fun_prop

def entryCurve (p : V4) (s : ℂ) : V4 :=
  if p 1 = 0 then bridge p s else p

theorem entry_zero (p : V4) : entryCurve p 0 = p := by
  by_cases hy : p 1 = 0
  · simpa [entryCurve, hy] using bridge_zero p hy
  · simp [entryCurve, hy]

theorem entry_regular (p : V4) (hp : E8RegularCone p) (s : ℂ) :
    E8RegularCone (entryCurve p s) := by
  by_cases hy : p 1 = 0
  · simpa [entryCurve, hy] using bridge_regular p hp hy s
  · simpa [entryCurve, hy] using hp

theorem entry_one_y (p : V4) :
    entryCurve p 1 1 ≠ 0 := by
  by_cases hy : p 1 = 0 <;> simp [entryCurve, bridge, hy]

theorem entry_differentiable (p : V4) :
    Differentiable ℂ (entryCurve p) := by
  by_cases hy : p 1 = 0
  · have heq : entryCurve p = bridge p := by
      funext s
      simp [entryCurve, hy]
    rw [heq]
    exact bridge_differentiable p
  · have heq : entryCurve p = fun _ => p := by
      funext s
      simp [entryCurve, hy]
    rw [heq]
    exact differentiable_const p

theorem three_entire_curves (p q : V4)
    (hp : E8RegularCone p) (hq : E8RegularCone q) :
    ∃ f g h : ℂ → V4,
      Differentiable ℂ f ∧ Differentiable ℂ g ∧ Differentiable ℂ h ∧
      (∀ s, E8RegularCone (f s)) ∧
      (∀ s, E8RegularCone (g s)) ∧
      (∀ s, E8RegularCone (h s)) ∧
      f 0 = p ∧ f 1 = g 0 ∧ g 1 = h 0 ∧ h 1 = q := by
  let a := entryCurve p 1
  let b := entryCurve q 1
  refine ⟨entryCurve p, interiorCurve a b, (fun s => entryCurve q (1 - s)),
    entry_differentiable p, interior_differentiable a b, ?_,
    entry_regular p hp, ?_, ?_, entry_zero p, ?_, ?_, ?_⟩
  · exact (entry_differentiable q).comp (by fun_prop)
  · exact fun s => interior_regular a b (entry_one_y p) s
  · exact fun s => entry_regular q hq (1 - s)
  · exact (interior_zero a b
      (entry_regular p hp 1).1 (entry_one_y p)).symm
  · simpa only [sub_zero] using
      interior_one a b (entry_one_y p)
        (entry_regular q hq 1).1 (entry_one_y q)
  · simpa only [sub_self] using entry_zero q

def weightedScale (c : ℂ) (p : V4) : V4 :=
  ![c * p 0, c * p 1, c ^ 2 * p 2, c ^ 3 * p 3]

theorem weightedScale_one (p : V4) :
    weightedScale 1 p = p := by
  funext i
  fin_cases i <;> simp [weightedScale]

theorem weightedScale_mul (c d : ℂ) (p : V4) :
    weightedScale c (weightedScale d p) =
      weightedScale (c * d) p := by
  funext i
  fin_cases i <;> simp [weightedScale] <;> ring

theorem weightedScale_cone (c : ℂ) (p : V4) (hp : E8Cone p) :
    E8Cone (weightedScale c p) := by
  dsimp [E8Cone, weightedScale] at *
  linear_combination c ^ 6 * hp

theorem weightedScale_ne_zero (c : ℂ) (hc : c ≠ 0)
    (p : V4) (hp : p ≠ 0) :
    weightedScale c p ≠ 0 := by
  intro hh
  apply hp
  funext i
  fin_cases i
  · have he := congrFun hh 0
    change c * p 0 = 0 at he
    exact (mul_eq_zero.mp he).resolve_left hc
  · have he := congrFun hh 1
    change c * p 1 = 0 at he
    exact (mul_eq_zero.mp he).resolve_left hc
  · have he := congrFun hh 2
    change c ^ 2 * p 2 = 0 at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hc)
  · have he := congrFun hh 3
    change c ^ 3 * p 3 = 0 at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 3 hc)

theorem weightedScale_jacobian_iff (c : ℂ) (hc : c ≠ 0) (p : V4) :
    E8JacobianZero (weightedScale c p) ↔ E8JacobianZero p := by
  rw [jacobian_zero_iff, jacobian_zero_iff]
  change (c * p 1 = 0 ∧ c ^ 2 * p 2 = 0 ∧ c ^ 3 * p 3 = 0) ↔
    p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0
  simp [mul_eq_zero, hc, pow_ne_zero 2 hc, pow_ne_zero 3 hc]

theorem coefficient_eq_one (u a : ℂ) (ha : a ≠ 0) (h : u * a = a) :
    u = 1 := by
  have hh : (u - 1) * a = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right ha)

theorem weightedScale_free (c : ℂ) (p : V4) (hp : E8Cone p)
    (hn : p ≠ 0) (hs : weightedScale c p = p) : c = 1 := by
  by_cases hx : p 0 = 0
  · by_cases hy : p 1 = 0
    · have hz : p 2 ≠ 0 := by
        intro hz
        have hw2 : p 3 ^ 2 = 0 := by
          simpa [E8Cone, hy, hz] using hp
        have hw : p 3 = 0 := by
          by_contra hh
          exact (pow_ne_zero 2 hh) hw2
        apply hn
        funext i
        fin_cases i <;> simp [hx, hy, hz, hw]
      have hw : p 3 ≠ 0 := by
        intro hw
        have hz3 : p 2 ^ 3 = 0 := by
          have hh := hp
          dsimp [E8Cone] at hh
          simpa [hy, hw] using hh.symm
        exact (pow_ne_zero 3 hz) hz3
      have h2 : c ^ 2 = 1 := by
        apply coefficient_eq_one (c ^ 2) (p 2) hz
        simpa [weightedScale] using congrFun hs 2
      have h3 : c ^ 3 = 1 := by
        apply coefficient_eq_one (c ^ 3) (p 3) hw
        simpa [weightedScale] using congrFun hs 3
      calc
        c = c ^ 2 * c := by rw [h2]; simp
        _ = c ^ 3 := by ring
        _ = 1 := h3
    · apply coefficient_eq_one c (p 1) hy
      simpa [weightedScale] using congrFun hs 1
  · apply coefficient_eq_one c (p 0) hx
    simpa [weightedScale] using congrFun hs 0

abbrev NonzeroE8Cone :=
  {p : V4 // E8Cone p ∧ p ≠ 0}

instance : MulAction ℂˣ NonzeroE8Cone where
  smul c p := ⟨weightedScale (c : ℂ) p.val,
    weightedScale_cone (c : ℂ) p.val p.property.1,
    weightedScale_ne_zero (c : ℂ) (Units.ne_zero c) p.val p.property.2⟩
  one_smul p := by
    apply Subtype.ext
    exact weightedScale_one p.val
  mul_smul c d p := by
    apply Subtype.ext
    exact (weightedScale_mul (c : ℂ) (d : ℂ) p.val).symm

theorem units_action_free (c : ℂˣ) (p : NonzeroE8Cone)
    (h : c • p = p) : c = 1 := by
  apply Units.ext
  exact weightedScale_free (c : ℂ) p.val p.property.1 p.property.2
    (congrArg Subtype.val h)

def WeightedRel (p q : NonzeroE8Cone) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ weightedScale c p.val = q.val

theorem weightedRel_iff_units (p q : NonzeroE8Cone) :
    WeightedRel p q ↔ ∃ c : ℂˣ, c • p = q := by
  constructor
  · rintro ⟨c, hc, hs⟩
    exact ⟨Units.mk0 c hc, Subtype.ext hs⟩
  · rintro ⟨c, hs⟩
    exact ⟨(c : ℂ), Units.ne_zero c, congrArg Subtype.val hs⟩

theorem weightedRel_refl (p : NonzeroE8Cone) :
    WeightedRel p p :=
  ⟨1, one_ne_zero, weightedScale_one p.val⟩

theorem weightedRel_symm {p q : NonzeroE8Cone}
    (h : WeightedRel p q) : WeightedRel q p := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [← he, weightedScale_mul]
  simpa [hc] using weightedScale_one p.val

theorem weightedRel_trans {p q r : NonzeroE8Cone}
    (h : WeightedRel p q) (h' : WeightedRel q r) :
    WeightedRel p r := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨d, hd, he'⟩ := h'
  refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
  rw [← weightedScale_mul, he, he']

def weightedSetoid : Setoid NonzeroE8Cone where
  r := WeightedRel
  iseqv := ⟨weightedRel_refl, weightedRel_symm, weightedRel_trans⟩

def WeightedE8 := Quotient weightedSetoid

def singularLift : NonzeroE8Cone :=
  ⟨![1, 0, 0, 0], singular_positive_witness.1, by
    intro h
    have hh := congrFun h 0
    norm_num at hh⟩

def weightedClass (p : NonzeroE8Cone) : WeightedE8 :=
  Quotient.mk weightedSetoid p

def singularClass : WeightedE8 :=
  weightedClass singularLift

theorem singular_class_unique (p : NonzeroE8Cone)
    (hj : E8JacobianZero p.val) :
    weightedClass p = singularClass := by
  symm
  apply Quotient.sound
  change WeightedRel singularLift p
  obtain ⟨c, hc, he⟩ :=
    unique_nonzero_jacobian_orbit p.val p.property.2 hj
  refine ⟨c, hc, ?_⟩
  rw [he]
  funext i
  fin_cases i <;> simp [weightedScale, singularLift]

theorem singular_class_iff (p : NonzeroE8Cone) :
    weightedClass p = singularClass ↔ E8JacobianZero p.val := by
  constructor
  · intro he
    have hr : WeightedRel p singularLift := Quotient.exact he
    obtain ⟨c, hc, hs⟩ := hr
    apply (weightedScale_jacobian_iff c hc p.val).mp
    rw [hs]
    exact singular_positive_witness.2
  · exact singular_class_unique p

theorem regular_iff_not_jacobian (p : V4) (hp : E8Cone p) :
    E8RegularCone p ↔ ¬ E8JacobianZero p := by
  classical
  simp only [E8RegularCone, hp, true_and, jacobian_zero_iff]
  tauto

theorem regular_class_iff (p : NonzeroE8Cone) :
    E8RegularCone p.val ↔ weightedClass p ≠ singularClass := by
  exact (regular_iff_not_jacobian p.val p.property.1).trans
    (not_congr (singular_class_iff p).symm)

end Wave6E8

namespace Wave6E8

open BombieriLangHeights.Arithmetic.Hyperbolic

theorem e8_cone_short_chains (p q : V4)
    (hp : E8RegularCone p) (hq : E8RegularCone q) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, L < ε ∧
      Chain {r : V4 | E8RegularCone r} L p q := by
  apply Wave6DiscChains.short_chains_of_three_entire_curves
  exact three_entire_curves p q hp hq

theorem every_regular_representative_pair_short_chains
    (p q : NonzeroE8Cone)
    (hp : weightedClass p ≠ singularClass)
    (hq : weightedClass q ≠ singularClass) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, L < ε ∧
      Chain {r : V4 | E8RegularCone r} L p.val q.val := by
  exact e8_cone_short_chains p.val q.val
    ((regular_class_iff p).mpr hp)
    ((regular_class_iff q).mpr hq)

end Wave6E8

end
