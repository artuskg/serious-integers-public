import R09Span84

noncomputable section
namespace R09Span84
open R09 Finset
open scoped Classical

theorem origin (K : Set E) (h : Body K) : (0:E) ∈ K := by
  obtain ⟨z,hz⟩ := h.2.2.2
  have hz' : z ∈ K := interior_subset hz
  have hm := h.2.1 hz' (h.2.2.1 z hz') (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa using hm

theorem positive {K : Set E} {L : Chart} {S : Finset Z} (h : Body K) (p : Points K L S) :
    1 ≤ S.card := by
  apply card_pos.mpr
  refine ⟨0,(p 0).mpr ?_⟩
  rw [show liftZ 0 = 0 by funext i; simp [liftZ],map_zero]
  exact origin K h

theorem singleCharges {L : Chart} {S : Finset Z} {a : Z} (h : Single L S a) :
    (planes L stdB {a}).card = 1 ∧
    (∑ P ∈ planes L stdB {a}, (realCount L S P : ℝ)) = (S.card : ℝ) ∧
    (∑ P ∈ planes L stdB {a}, Real.sqrt (realCount L S P)) = Real.sqrt S.card := by
  simp [h.2.2.1,h.2.2.2.2]

theorem low (L : Chart) (S : Finset Z) (c m r : ℝ) (hc : 1 ≤ c) (vpos : 1 ≤ S.card)
    (h : ¬ Full S) : ∃ b N, All L S b N c m r := by
  obtain ⟨a,ha⟩ := deficientPlane L S h
  obtain ⟨cnt,mass,roots⟩ := singleCharges ha
  have hv : (1:ℝ) ≤ S.card := by exact_mod_cast vpos
  have hs : 1 ≤ Real.sqrt S.card := by
    simpa using Real.sqrt_le_sqrt hv
  refine ⟨stdB,{a},vpos,ha.2.1,⟨?_,?_,?_⟩,fun _ => ⟨rfl,a,rfl,ha⟩,
    fun hf => (h hf).elim⟩
  · rw [cnt,Nat.cast_one]
    exact hs.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hc)
  · rw [mass]
    exact le_max_left _ _
  · rw [roots]
    exact le_max_left _ _

theorem high {L : Chart} {S : Finset Z} {b : Frame} {N : Finset Z} {c m r : ℝ}
    (vpos : 1 ≤ S.card) (hf : Full S) (hl : Laws L S b N) (he : Exact L S b N c m r) :
    All L S b N c m r :=
  ⟨vpos,hl,⟨he.1,he.2.1.trans (le_max_right _ _),he.2.2.trans (le_max_right _ _)⟩,
    fun h => (h hf).elim,fun _ => he⟩

theorem rescale {L : Chart} {S : Finset Z} {b : Frame} {A : E} {N : Finset Z}
    {c m r : ℝ} (hm : 0 ≤ m) (hw : weight A ≤ 19683 * S.card)
    (hc : ((planes L b N).card : ℝ) ≤ c * Real.sqrt S.card)
    (hs : (∑ P ∈ planes L b N, (realCount L S P : ℝ)) ≤
      m * weight A * (dStar S.card : ℝ)^3)
    (hr : (∑ P ∈ planes L b N, Real.sqrt (realCount L S P)) ≤
      r * cost S.card (dStar S.card)) : Exact L S b N c m r := by
  refine ⟨hc,hs.trans ?_,hr⟩
  rw [mul_assoc m 19683]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hm) (by positivity)

theorem allRanks (inc : Incidence) (K : Set E) (L : Chart) (S : Finset Z)
    (h : Body K) (p : Points K L S) : Accepted L S := by
  have hv := positive h p
  by_cases hf : Full S
  · obtain ⟨b,A,ht,hw,inv,finish⟩ := R09.application K L S h p hf
    obtain ⟨N,res,pc⟩ := finish inc
    have law := laws L S b N res.2.1.1 pc.1
    have e : Exact L S b N 40000 1100 1200000 :=
      rescale (by norm_num) hw pc.2.2.1 pc.2.2.2.1 pc.2.2.2.2.2
    exact ⟨b,N,high hv hf law e,fun _ => ⟨A,ht,hw,inv,res,pc⟩⟩
  · obtain ⟨b,N,hl⟩ := low L S 40000 1100 1200000 (by norm_num) hv hf
    exact ⟨b,N,hl,fun f => (hf f).elim⟩

theorem bodyOnly (inc : Incidence) (K : Set E) (L : Chart) (h : Body K) :
    ∃ S, Points K L S ∧ Accepted L S := by
  obtain ⟨S,p⟩ := finitePoints K L h
  exact ⟨S,p,allRanks inc K L S h p⟩

/- [HYP] The full branch on this input is the sole extra premise. -/
theorem sharp (K : Set E) (L : Chart) (S : Finset Z) (h : Body K) (p : Points K L S)
    (hyp : SharpFull L S) : ∃ b N, All L S b N 15228 539 410000 := by
  have hv := positive h p
  by_cases hf : Full S
  · obtain ⟨b,N,hl,he⟩ := hyp hf
    exact ⟨b,N,high hv hf hl he⟩
  · exact low L S 15228 539 410000 (by norm_num) hv hf

/- [HYP] A local projection of the Joint/Gains fields. No T81 imports. -/
theorem projectSharp (L : Chart) (S : Finset Z)
    (hyp : Full S → ∃ b A N, weight A ≤ 19683 * S.card ∧ Result L S b A N ∧
      PlaneCosts L S b A N ∧ ((planes L b N).card : ℝ) ≤ 15228 * Real.sqrt S.card ∧
      (∑ P ∈ planes L b N, (realCount L S P : ℝ)) ≤ 539 * weight A * (dStar S.card : ℝ)^3 ∧
      (∑ P ∈ planes L b N, Real.sqrt (realCount L S P)) ≤
        410000 * cost S.card (dStar S.card)) : SharpFull L S := by
  intro hf
  obtain ⟨b,A,N,hw,res,pc,c,s,r⟩ := hyp hf
  exact ⟨b,N,laws L S b N res.2.1.1 pc.1,rescale (by norm_num) hw c s r⟩

theorem target : Frozen :=
  ⟨characterization,bounded,deficientPlane,uniformPlane,allRanks,bodyOnly,sharp⟩

theorem applied : Consumption := consume target

end R09Span84
