import R09Incidence81

noncomputable section
namespace R09Incidence81
open R09 Finset
open scoped Classical

/- The fixed chart is an integral isomorphism, including on the return trip. -/
theorem chartMaps (L : Chart) (b : Frame) :
    let T := integralCoord.trans b.integral
    LinearMap.ker T.toLinearMap = ⊥ ∧ LinearMap.range T.toLinearMap = ⊤ ∧
    (∀ z, T.symm z = unpack (b.integral.symm z)) ∧
    (∀ a v : R09Cover72.Vec, L (liftZ (T v)) ∈ plane L b (coord a) ↔
      R09Cover72.dot a v = 0) := by
  intro T
  refine ⟨LinearMap.ker_eq_bot.mpr T.injective,LinearMap.range_eq_top.mpr T.surjective,
    fun _ => rfl,?_⟩
  intro a v
  rw [(planeLaw L ∅ b (coord a)).2.1]
  change dot (coord a) (b.integral.symm (b.integral (coord v))) = 0 ↔ _
  rw [LinearEquiv.symm_apply_apply,coordDot]

theorem divisorWindow (L : Chart) (S : Finset Z) (b : Frame) (A : E)
    (ht : Transfer L S b A) :
    2 * Real.sqrt (weight A) ≤ 350 * Real.sqrt S.card ∧
    ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * Real.sqrt (weight A) → m.divisors.card ≤ dStar S.card := by
  have hs := sqrtScale _ _ (weightNonneg A ht.1) (Nat.cast_nonneg _) ht.2.2.2.2.2.1
  have hw : 2 * Real.sqrt (weight A) ≤ 350 * Real.sqrt S.card := by linarith
  refine ⟨hw,?_⟩
  intro m hm hi
  exact le_sup (f := fun n : ℕ => n.divisors.card)
    (mem_Icc.mpr ⟨hm,Nat.le_floor (hi.trans hw)⟩)

/- Squaring only nonnegative quantities avoids division even at zero. -/
theorem scale141 (W V : ℝ) (hw : 0 ≤ W) (hv : 0 ≤ V) (h : W ≤ 19683 * V) :
    Real.sqrt W ≤ 141 * Real.sqrt V := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hw,Real.sq_sqrt hv]
  linarith

theorem scaleCost (W V : ℝ) (D : ℕ) (hw : 0 ≤ W) (hv : 0 ≤ V) (h : W ≤ 19683 * V) :
    242 * cost W D ≤ 410000 * cost V D := by
  apply le_of_sq_le_sq _ (by unfold cost; positivity)
  rw [mul_pow,mul_pow,costSq _ _ hw,costSq _ _ hv]
  have q := mul_le_mul h (scale141 W V hw hv h) (Real.sqrt_nonneg _) (by positivity)
  have r := mul_le_mul_of_nonneg_left q (show 0 ≤ (D : ℝ)^3 by positivity)
  nlinarith only [r,show 0 ≤ (D : ℝ)^3 * (V * Real.sqrt V) by positivity]

theorem chargeSections (L : Chart) (S : Finset Z) (b : Frame) (A : E) (N : Finset Z)
    (ht : Transfer L S b A) :
    ((planes L b N).card : ℝ) ≤ N.card ∧
    (∑ P ∈ planes L b N, (realCount L S P : ℝ)) ≤ ∑ a ∈ N, (sectionSize (box A) id a : ℝ) ∧
    (∑ P ∈ planes L b N, Real.sqrt (realCount L S P)) ≤
      ∑ a ∈ N, Real.sqrt (sectionSize (box A) id a) := by
  have bound (a : Z) : (realCount L S (plane L b a) : ℝ) ≤ sectionSize (box A) id a :=
    Nat.cast_le.mpr (ht.2.2.2.2.2.2 a).2
  refine ⟨Nat.cast_le.mpr card_image_le,?_,?_⟩
  · exact (chargeImage L b N (fun P => (realCount L S P : ℝ)) (fun _ => by positivity)).trans
      (sum_le_sum fun a _ => bound a)
  · exact (chargeImage L b N (fun P => Real.sqrt (realCount L S P)) (fun _ => by positivity)).trans
      (sum_le_sum fun a _ => Real.sqrt_le_sqrt (bound a))

theorem elongatedImage (L : Chart) (S : Finset Z) (b : Frame) (A : E) (N : Finset Z)
    (ht : Transfer L S b A) (hn : Family A (dStar S.card) N) (he : 4 * A 1 * A 2 < A 0) :
    ((planes L b N).card : ℝ) ≤ 9 * A 1 * A 2 ∧
      (∑ P ∈ planes L b N, (realCount L S P : ℝ)) ≤ 54 * weight A := by
  obtain ⟨c,s,_⟩ := chargeSections L S b A N ht
  obtain ⟨p,q⟩ := hn.2.2.2.2.2 he
  exact ⟨c.trans p,s.trans q⟩

theorem planeGains (L : Chart) (S : Finset Z) (b : Frame) (A : E) (N : Finset Z)
    (ht : Transfer L S b A) (hw : weight A ≤ 19683 * S.card)
    (hn : Family A (dStar S.card) N) : Gains L S b A N := by
  obtain ⟨c,s,t⟩ := chargeSections L S b A N ht
  obtain ⟨_,_,hc,hs,hr,_⟩ := hn
  have w := weightNonneg A ht.1
  have v := Nat.cast_nonneg (α := ℝ) S.card
  rw [mul_assoc,← costPower _ _ w] at hr
  have small := t.trans hr
  refine ⟨(c.trans hc).trans ?_,s.trans hs,small,
    small.trans (scaleCost _ _ _ w v hw)⟩
  linarith only [scale141 _ _ w v hw]

theorem fixed (L : Chart) (S : Finset Z) (b : Frame) (A : E) (ht : Transfer L S b A) :
    ∃ N, Result L S b A N ∧ PlaneCosts L S b A N ∧ Family A (dStar S.card) N := by
  obtain ⟨N,h⟩ := simultaneousCover A (dStar S.card) ht.1 (divisorWindow L S b A ht).2
  have r := transferCover L S b A N ht h.1
  exact ⟨N,r,deduplicate L S b A N r,h⟩

theorem application : EndToEnd := by
  intro K L S hK pts hf
  obtain ⟨b,A,ht,hw,inv,_⟩ := R09.application K L S hK pts hf
  obtain ⟨N,r,p,f⟩ := fixed L S b A ht
  exact ⟨b,A,N,pts,ht,hw,inv,r,p,f,planeGains L S b A N ht hw f⟩

theorem fromBody (K : Set E) (L : Chart) (body : Body K) (v : I → Z)
    (hv : ∀ i, L (liftZ (v i)) ∈ K) (hi : LinearIndependent ℝ (fun i => L (liftZ (v i)))) :
    ∃ S b A N, Joint K L S b A N := by
  obtain ⟨S,h⟩ := finitePoints K L body
  exact ⟨S,application K L S body h (fullFromIndependent K L S h v hv hi)⟩

theorem closedFinal : ClosedFinal := by
  intro K L S hK pts hf
  obtain ⟨b,A,N,_,ht,hw,inv,r,p,_⟩ := application K L S hK pts hf
  exact ⟨b,A,ht,hw,inv,N,r,p⟩

theorem closedBody : ClosedBody := by
  intro K L hK v hv hi
  obtain ⟨S,b,A,N,pts,ht,hw,inv,r,p,_⟩ := fromBody K L hK v hv hi
  exact ⟨S,b,A,pts,ht,hw,inv,N,r,p⟩

theorem adapterApplied : ClosedBody := consumer incidence

end R09Incidence81
