import Mathlib
import GaussianModel.AbcAndZeta.WittVanishing.JetElimination.Main
import OAI.NumberTheory.ABC.Zero.Statement

namespace Frozen

open OAI.NumberTheory.ABC.Witt

open Filter
open scoped NNReal

def UnitElimination : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}
    {Q : WittJet.JetRing K (fun _ : Unit => m + 1)} [CharP K p] [PerfectField K] [Infinite K]
    {A θ : ℕ}, 0 < A → 0 < θ → Q ≠ 0 →
    WittJet.eliminationDegree 1 m A < p →
    Q ∈ WittJet.totalWeightLE p K _ (A * θ) →
    ∃ h : MvPolynomial Unit K, h ≠ 0 ∧ h.totalDegree ≤ WittJet.eliminationDegree 1 m A ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] [CharP S p]
        (v : Valuation S ℝ≥0) [v.IsTrivialOn K] {x : Unit → WittVector p S} {σ ρ : ℝ},
        0 ≤ σ → 0 ≤ ρ → (∀ i, v.WittSizeLE K (m + 1) σ (x i)) →
        v.HasOrderAt x (θ : ℝ) ((θ : ℝ) * ((A : ℝ) * σ - ρ)) Q →
        MvPolynomial.aeval (fun i => WittJet.firstCoordPow (m + 1) (x i)) h ∈
          v.ball K (((WittJet.eliminationDegree 1 m A : ℝ) * σ - ρ) * (p : ℝ) ^ m)

theorem supply : UnitElimination := by
  intro p _ K _ m Q _ _ _ A θ hA hθ hQ hp hdeg
  simpa only [Fintype.card_unit] using
    WittJet.jet_elimination (p := p) (ι := Unit) (m := m) hA hθ hQ
      (by simpa only [Fintype.card_unit] using hp) hdeg

def DirectBound : Prop :=
  (∀ (s : ℕ) [NeZero s] (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]
      (f : WP Unit s K), f ≠ 0 → Deg (wt p) 0 f →
      ∀ z : Unit → W p s K, ¬ Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f)) ∧
  (∀ (s : ℕ) [NeZero s] (A : ℕ), 0 < A →
    3 * (s * A + 2) ^ (s + 1) < (8 * A) ^ (2 ^ s) ∧
    ∀ (p : ℕ) [Fact p.Prime], 3 * (s * A + 2) ^ (s + 1) < p →
      ∀ {K : Type} [Field K] [CharP K p] (f : WP Unit s K),
        f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ S : Finset K, S.card ≤ 3 * (s * A + 2) ^ (s + 1) ∧
          ∀ z : Unit → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            (z ()).slot 0 ∈ S)

def DivisorBound : Prop :=
  ∀ (s : ℕ) [NeZero s] (A θ p : ℕ) [Fact p.Prime],
    0 < A → 0 < θ → (s * A + 2) ^ s < p →
    ∀ {K : Type} [Field K] [CharP K p] (f : WP Unit s K),
      f ≠ 0 → Deg (wt p) (↑(A * θ) : ℝ) f →
      ∃ S : Finset K, S.card ≤ (s * A + 2) ^ (s + 1) ∧
        ∀ z : Unit → W p s K, Low (wt p) (θ : ℝ) (shift z f) →
          (z ()).slot 0 ∈ S

def Statement : Prop := (UnitElimination → DirectBound) ∧ DivisorBound

def Consumer : Prop := OAI.NumberTheory.ABC.Zero.BadBound

theorem boundT1 (h : Statement) : DirectBound := h.1 supply

theorem boundT4 (h : Statement) : DivisorBound := h.2

theorem adapter : Statement → Consumer := by
  intro h s _ A
  filter_upwards [eventually_gt_atTop (3 * (s * A + 2) ^ (s + 1))] with p hp
  intro _ K _ _ _ f hf hd
  obtain rfl | hA := Nat.eq_zero_or_pos A
  · refine ⟨∅, by simp, fun z hz => ?_⟩
    exact ((boundT1 h).1 s p f hf (by simpa using hd) z hz).elim
  obtain ⟨hlt,hcover⟩ := (boundT1 h).2 s A hA
  obtain ⟨S,hS,hz⟩ := hcover p hp f hf hd
  exact ⟨S, hS.trans hlt.le, hz⟩

theorem badBound (h : Statement) : OAI.NumberTheory.ABC.Zero.BadBound := adapter h

noncomputable section
open MvPolynomial

theorem prime193 : Fact (Nat.Prime 193) := ⟨by norm_num⟩

abbrev Poly := WP Unit 2 (ZMod 193)

def point : Unit → W 193 2 (ZMod 193) := fun _ => ⟨fun _ => 1⟩

def topSlot : Poly := X ((), 1)

def extra : Unit × Fin 2 →₀ ℕ :=
  Finsupp.single ((), 0) 1 + Finsupp.single ((), 1) 1

def overJet : Poly := monomial extra 1

section
variable [Fact (Nat.Prime 193)]

def back (f : Poly) : Poly := shift (-point) f
def atPoint (f : Poly) : Poly := shift point f

theorem slotShift (z : Unit → W 193 2 (ZMod 193)) (i : Unit) (j : Fin 2) :
    shift z (X (i, j)) = (W.map C (z i) + wx i).slot j := by
  rw [shift, waeval, aeval_X]

theorem shiftCancel (z : Unit → W 193 2 (ZMod 193)) (f : Poly) :
    shift z (shift (-z) f) = f := by
  have h : (shift z).comp (shift (-z)) = AlgHom.id (ZMod 193) Poly := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    have hx : W.map (shift z) (wx i) = W.map C (z i) + wx i := by
      apply W.ext
      intro k
      exact slotShift z i k
    have hc : W.map (shift z) (W.map C ((-z) i)) = -W.map C (z i) := by
      rw [Pi.neg_apply, map_neg, map_neg]
      apply congrArg Neg.neg
      apply W.ext
      intro k
      simp only [W.slot_map, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
    rw [AlgHom.comp_apply, slotShift, ← W.slot_map (shift z), map_add, hc, hx,
      neg_add_cancel_left]
    rfl
  exact DFunLike.congr_fun h f

theorem shiftDegree (z : Unit → W 193 2 (ZMod 193)) {f : Poly} {d : ℝ}
    (hf : Deg (wt 193) d f) : Deg (wt 193) d (shift z f) := by
  let w : Unit × Fin 2 → ℝ := wt 193
  let F := weightLE (ZMod 193) w
  have g : SetLike.GradedMonoid F := gradedMonoid_weightLE w
  have mono : Monotone F := fun _ _ h => weightLE_mono h
  apply mem_weightLE.mp
  unfold shift waeval
  refine aeval_mem_of_mem_weightLE F mono ?_ (mem_weightLE.mpr hf)
  rintro ⟨i,j⟩
  obtain ⟨x,hx⟩ := W.ofFull_surjective (W.map C (z i) : W 193 2 Poly)
  obtain ⟨y,hy⟩ := W.ofFull_surjective (wx i : W 193 2 Poly)
  have a : WittVector.IsIsobaricBelow F 2 1 x := by
    intro n hn
    rw [← W.slot_ofFull x (⟨n, hn⟩ : Fin 2), hx, W.slot_map]
    apply mono (show (0 : ℝ) ≤ 193 ^ n • (1 : ℝ) by positivity)
    exact SetLike.algebraMap_mem_graded F _
  have b : WittVector.IsIsobaricBelow F 2 1 y := by
    intro n hn
    rw [← W.slot_ofFull y (⟨n, hn⟩ : Fin 2), hy]
    have e : (193 : ℕ) ^ n • (1 : ℝ) = w (i, ⟨n, hn⟩) := by
      simp [w, wt]
    rw [e]
    exact X_mem_weightLE (w := w) (i, ⟨n, hn⟩)
  have t := a.add b j.val j.isLt
  rw [← W.slot_ofFull (x + y) j, map_add, hx, hy] at t
  simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, w, wt] using t

theorem back_spec (f : Poly) :
    atPoint (back f) = f ∧ (f ≠ 0 → back f ≠ 0) ∧
    ∀ d : ℝ, Deg (wt 193) d (back f) ↔ Deg (wt 193) d f := by
  have h : shift point (back f) = f := shiftCancel point f
  refine ⟨h, fun hf hz => hf ?_, fun d => ⟨fun hd => ?_, shiftDegree (-point)⟩⟩
  · rw [← h, hz, map_zero]
  · simpa only [h] using shiftDegree point hd

end

def good : Poly := @back prime193 topSlot
def bad : Poly := @back prime193 overJet

def Hyp (f : Poly) : Prop :=
  Nat.Prime 193 ∧ CharP (ZMod 193) 193 ∧ 0 < (1 : ℕ) ∧
  3 * (2 * 1 + 2) ^ (2 + 1) < (193 : ℕ) ∧ f ≠ 0 ∧
  Deg (wt 193) ((1 : ℝ) * (193 : ℝ) ^ (2 - 1 : ℕ)) f

def NontrivialCase (f : Poly) : Prop :=
  (point ()).slot 0 = 1 ∧ (point ()).slot 0 ≠ 0 ∧ @atPoint prime193 f = topSlot ∧
  Low (wt 193) 193 (@atPoint prime193 f) ∧ ¬ Low (wt 193) 194 (@atPoint prime193 f)

theorem satisfierAt [Fact (Nat.Prime 193)] : NontrivialCase good ∧ Hyp good := by
  obtain ⟨he, hn, hd⟩ := @back_spec prime193 topSlot
  have w : Finsupp.weight (wt 193) (Finsupp.single ((), (1 : Fin 2)) (1 : ℕ)) = 193 := by
    norm_num [Finsupp.weight_single, wt]
  constructor
  · unfold NontrivialCase good
    rw [he]
    refine ⟨rfl, show (1 : ZMod 193) ≠ 0 from one_ne_zero, rfl, ?_, ?_⟩
    · intro m hm
      rw [topSlot, support_X, Finset.mem_singleton] at hm
      subst m
      exact w.ge
    · intro h
      have h' := h (Finsupp.single ((), (1 : Fin 2)) 1) (by simp [topSlot])
      change 194 ≤ Finsupp.weight (wt 193) (Finsupp.single ((), (1 : Fin 2)) (1 : ℕ)) at h'
      rw [w] at h'
      norm_num at h'
  · refine ⟨prime193.out, inferInstance, by decide, by decide, hn (X_ne_zero _), ?_⟩
    apply (hd _).mpr
    intro m hm
    rw [topSlot, support_X, Finset.mem_singleton] at hm
    subst m
    simpa only [show 2 - 1 = (1 : ℕ) by decide, pow_one, one_mul] using w.le

theorem satisfier : NontrivialCase good ∧ Hyp good := @satisfierAt prime193

example : NontrivialCase good ∧ Hyp good := satisfier

theorem testCover [Fact (Nat.Prime 193)] (h : Statement) :
    (∃ S : Finset (ZMod 193), S.card ≤ 192 ∧ (1 : ZMod 193) ∈ S) ∧
    (∃ S : Finset (ZMod 193), S.card ≤ 64 ∧ (1 : ZMod 193) ∈ S) := by
  have data := satisfier.2
  have hlow : Low (wt 193) 193 (shift point good) := satisfier.1.2.2.2.1
  constructor
  · obtain ⟨S,hs,hz⟩ := ((boundT1 h).2 2 1 data.2.2.1).2 193 data.2.2.2.1 good
      data.2.2.2.2.1 (by simpa using! data.2.2.2.2.2)
    exact ⟨S, hs, hz point (by simpa using! hlow)⟩
  · obtain ⟨S,hs,hz⟩ := boundT4 h 2 1 193 193 (by decide) (by decide) (by decide) good
      data.2.2.2.2.1 (by norm_num; simpa using! data.2.2.2.2.2)
    exact ⟨S, hs, hz point (by simpa using! hlow)⟩

example (h : Statement) :
    (∃ S : Finset (ZMod 193), S.card ≤ 192 ∧ (1 : ZMod 193) ∈ S) ∧
    (∃ S : Finset (ZMod 193), S.card ≤ 64 ∧ (1 : ZMod 193) ∈ S) :=
  @testCover prime193 h

theorem overweightAt [Fact (Nat.Prime 193)] : bad ≠ 0 ∧ @atPoint prime193 bad = overJet ∧
    Low (wt 193) 193 (@atPoint prime193 bad) ∧ Deg (wt 193) 194 bad ∧
    ¬ Deg (wt 193) 193 bad := by
  have hw : Finsupp.weight (wt 193) extra = 194 := by
    rw [extra, map_add, Finsupp.weight_single, Finsupp.weight_single, one_smul, one_smul]
    norm_num [wt]
  have hs : overJet.support = {extra} := by rw [overJet, support_monomial, ite_eq_right one_ne_zero]
  have hm : extra ∈ overJet.support := by rw [hs]; exact Finset.mem_singleton_self _
  obtain ⟨he, hn, hd⟩ := @back_spec prime193 overJet
  unfold bad
  rw [he]
  refine ⟨hn (fun hz => ?_), rfl, ?_, (hd 194).mpr ?_, fun h => ?_⟩
  · rw [hz] at hm
    simp at hm
  · intro m hm'
    rw [hs, Finset.mem_singleton] at hm'
    subst m
    exact (show (193 : ℝ) ≤ 194 by norm_num).trans hw.ge
  · intro m hm'
    rw [hs, Finset.mem_singleton] at hm'
    subst m
    exact hw.le
  · have hi := ((hd 193).mp h) extra hm
    change Finsupp.weight (wt 193) extra ≤ 193 at hi
    rw [hw] at hi
    norm_num at hi

theorem overweight : bad ≠ 0 ∧ @atPoint prime193 bad = overJet ∧
    Low (wt 193) 193 (@atPoint prime193 bad) ∧ Deg (wt 193) 194 bad ∧
    ¬ Deg (wt 193) 193 bad := @overweightAt prime193

theorem excluded : ¬ Hyp bad := fun h => overweight.2.2.2.2 (by
  simpa only [show 2 - 1 = (1 : ℕ) by decide, pow_one, one_mul] using h.2.2.2.2.2)

example : ¬ Hyp bad := excluded

theorem boundary :
    (1 : WP Unit 1 (ZMod 2)) ≠ 0 ∧ Deg (wt 2) 0 (1 : WP Unit 1 (ZMod 2)) ∧
    ∃ S : Finset (ZMod 2), S.card ≤ (8 * 0) ^ (2 ^ 1) ∧
      ∀ z : Unit → W 2 1 (ZMod 2), Low (wt 2) ((2 : ℝ) ^ (1 - 1 : ℕ))
        (shift z (1 : WP Unit 1 (ZMod 2))) → (z ()).slot 0 ∈ S := by
  refine ⟨one_ne_zero, ?_, ∅, by simp, ?_⟩
  · simp [Deg, OnSupp]
  · intro z hz
    rw [map_one] at hz
    have h := hz 0 (by simp)
    norm_num at h

example : ∃ S : Finset (ZMod 2), S.card ≤ 0 ∧
    ∀ z : Unit → W 2 1 (ZMod 2), Low (wt 2) 1 (shift z (1 : WP Unit 1 (ZMod 2))) →
      (z ()).slot 0 ∈ S := by
  simpa only [show (8 * 0 : ℕ) ^ (2 ^ 1) = 0 by decide,
    show 1 - 1 = (0 : ℕ) by decide, pow_zero] using boundary.2.2

end

end Frozen
