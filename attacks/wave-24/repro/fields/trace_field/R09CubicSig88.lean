import R09CubicSig88Freeze

open scoped NumberField BigOperators Classical
open NumberField R09Trace80
namespace R09CubicSig88

variable {F : Type} [Field F] [NumberField F] {δ σ τ z : F} {I B : FI F}
  {x y : RealPlace F}

theorem memS : x ∈ S σ ↔ negatives σ x = true := by simp [S]

theorem oppositeBits (hd : δ ≠ 0) :
    Opp δ x y ↔ negatives δ x ≠ negatives δ y := by
  have hx := (map_ne_zero_iff x x.injective).mpr hd
  have hy := (map_ne_zero_iff y y.injective).mpr hd
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · simp [Opp,negatives,hx,hy,not_lt.mpr hx.le,not_lt.mpr hy.le]
  · simp [Opp,negatives,hx,hy,not_lt.mpr hy.le]
  · simp [Opp,negatives,hx,hy,not_lt.mpr hx.le]
  · simp [Opp,negatives,hx,hy,not_lt.mpr hx.le,not_lt.mpr hy.le]

/-- The only field congruence needed. No use of the norm component. -/
theorem signedMask (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (hs : FiniteUnramified σ) :
    4 ∣ ∑ x ∈ S σ, line (negatives δ x) := by
  rw [S, Finset.sum_filter]
  exact (R09Field85.atPairing F σ δ I hs hd hi).2.2

/-- Count each negative line by subtracting two from its initial contribution of one. -/
theorem maskCard (hc : Fintype.card (RealPlace F) ≤ 3)
    (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (hs : FiniteUnramified σ) : (S σ).card = 0 ∨ (S σ).card = 2 := by
  have hb := (Finset.card_le_univ (S σ)).trans hc
  have h := signedMask hd hi hs
  have hl (b : Bool) : line b = 1 - 2 * (if b then (1 : ℤ) else 0) := by
    cases b <;> decide
  simp only [hl,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,mul_one] at h
  omega

theorem oppositePair (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (hs : FiniteUnramified σ) (hne : x ≠ y) (hp : S σ = {x,y}) : Opp δ x y := by
  have h := signedMask hd hi hs
  rw [hp,Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at h
  apply (oppositeBits hd).mpr
  intro he
  rw [he] at h
  cases hv : negatives δ y <;> rw [hv] at h <;> revert h <;> decide

theorem classify (hc : Fintype.card (RealPlace F) ≤ 3)
    (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (hs : FiniteUnramified σ) : Shape δ σ := by
  rcases maskCard hc hd hi hs with h | h
  · exact Or.inl (Finset.card_eq_zero.mp h)
  obtain ⟨x,y,hne,hp⟩ := Finset.card_eq_two.mp h
  exact Or.inr ⟨x,y,hne,hp,oppositePair hd hi hs hne hp⟩

theorem scaledSquare (hi : principal δ * delta F = I^2) (hb : principal z = B^2) :
    principal (δ*z) * delta F = (I*B)^2 := by
  have h : principal (δ*z) = principal δ * principal z :=
    (FractionalIdeal.spanSingleton_mul_spanSingleton δ z).symm
  rw [h,mul_right_comm,hi,hb,mul_pow]

theorem equalFlips (a b c d : Bool) (h : a ≠ b) (k : xor a c ≠ xor b d) : c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem transportAll (hc : Fintype.card (RealPlace F) ≤ 3)
    (hd : δ ≠ 0) (hi : principal δ * delta F = I^2) : Transport δ I := by
  intro z B hz hb
  have hd' := mul_ne_zero hd hz
  have hi' := scaledSquare hi hb
  refine ⟨hd',hi',?_⟩
  intro σ hs
  refine ⟨classify hc hd' hi' hs,?_⟩
  intro x y hne hp
  have h := oppositePair hd hi hs hne hp
  have k := oppositePair hd' hi' hs hne hp
  have ht := (oppositeBits hd').mp k
  rw [signs_mul hd hz] at ht
  exact ⟨h,k,equalFlips _ _ _ _ ((oppositeBits hd).mp h) ht⟩

theorem pairwiseMasks (hc : Fintype.card (RealPlace F) ≤ 3)
    (hd : δ ≠ 0) (hi : principal δ * delta F = I^2) : PairwiseUnique F := by
  intro σ τ hs ht hσ hτ
  obtain ⟨x,y,hne,hp,_⟩ := (classify hc hd hi hs).resolve_left hσ
  have ct := (maskCard hc hd hi ht).resolve_left (mt Finset.card_eq_zero.mp hτ)
  obtain ⟨B,hB⟩ := R09Trace80.idealSquare τ ht
  have hz := ((transportAll hc hd hi τ B ht.1 hB).2.2 σ hs).2 x y hne hp
  have he : x ∈ S τ ↔ y ∈ S τ := by rw [memS,memS,hz.2.2]
  rw [hp]
  by_cases hx : x ∈ S τ
  · apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr (he.mp hx)⟩
    · rw [Finset.card_pair hne,ct]
  · have hy := mt he.mpr hx
    have hdj : Disjoint ({x,y} : Finset (RealPlace F)) (S τ) := by
      apply Finset.disjoint_left.mpr
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hx
      · exact hy
    have hu := (Finset.card_le_univ ({x,y} ∪ S τ)).trans hc
    rw [Finset.card_union_of_disjoint hdj,Finset.card_pair hne,ct] at hu
    omega

theorem oneEmpty (F : Type) [Field F] [NumberField F] :
    FiniteUnramified (1 : F) ∧ S (1 : F) = ∅ :=
  ⟨⟨one_ne_zero,Or.inl IsSquare.one⟩,by simp [S,negatives]⟩

theorem fixedPair (hc : Fintype.card (RealPlace F) ≤ 3)
    (hd : δ ≠ 0) (hi : principal δ * delta F = I^2) (hl : Live F) : Fixed δ := by
  obtain ⟨σ,hs,hn⟩ := hl
  obtain ⟨x,y,hne,hp,ho⟩ := (classify hc hd hi hs).resolve_left hn
  refine ⟨x,y,hne,⟨σ,hs,hp⟩,?_,?_⟩
  · intro T
    constructor
    · rintro ⟨τ,ht,rfl⟩
      exact or_iff_not_imp_left.mpr fun h =>
        (pairwiseMasks hc hd hi τ σ ht hs h hn).trans hp
    · rintro (rfl | rfl)
      · exact ⟨1,(oneEmpty F).1,(oneEmpty F).2⟩
      · exact ⟨σ,hs,hp⟩
  · have allZ (z : F) (B : FI F) (hz : z ≠ 0) (hb : principal z = B^2) :
        Opp (δ*z) x y ∧ negatives z x = negatives z y ∧ Mixed (δ*z) := by
      have h := ((transportAll hc hd hi z B hz hb).2.2 σ hs).2 x y hne hp
      exact ⟨h.2.1,h.2.2,x,y,hne,h.2.1⟩
    refine ⟨ho,allZ,?_⟩
    intro τ ht
    obtain ⟨B,hB⟩ := R09Trace80.idealSquare τ ht
    exact ⟨⟨B,hB⟩,allZ τ B ht.1 hB⟩

theorem liveWorks (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (h : Fixed δ) : Works δ I ∧ Adjusted δ I := by
  obtain ⟨x,y,hne,_,_,ho,_,hτ⟩ := h
  have hw : Works δ I := ⟨hd,hi,⟨x,y,hne,ho⟩,fun τ ht => (hτ τ ht).2.2.2⟩
  refine ⟨hw,1,1,one_ne_zero,?_,δ,I,(mul_one δ).symm,(mul_one I).symm,hw⟩
  rw [principal,FractionalIdeal.spanSingleton_one,one_pow]

theorem emptyWorks (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (he : EmptyFamily F) (hz : z ≠ 0) (hb : principal z = B^2)
    (hm : Mixed (δ*z)) : Works (δ*z) (I*B) := by
  have ha := mul_ne_zero hd hz
  refine ⟨ha,scaledSquare hi hb,hm,?_⟩
  intro τ ht
  obtain ⟨x,y,hne,ho⟩ := hm
  have hf (w : RealPlace F) : negatives τ w = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hw : w ∈ S τ := memS.mpr h
    rw [he τ ht] at hw
    exact Finset.notMem_empty _ hw
  refine ⟨x,y,hne,(oppositeBits (mul_ne_zero ha ht.1)).mpr ?_⟩
  rw [signs_mul ha ht.1]
  simpa only [twisted,hf,Bool.xor_false] using (oppositeBits ha).mp ho

/-- Flip precisely one coordinate relative to the base sign vector. -/
theorem patternSupply (hd : δ ≠ 0) (h3 : Fintype.card (RealPlace F) = 3)
    (hp : Patterns F) : Supply δ := by
  obtain ⟨x,y,hne⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card (RealPlace F) by omega)
  let b : RealPlace F → Bool := fun w => if w = x then !(negatives δ w) else negatives δ w
  obtain ⟨z,B,hz,hb,hs⟩ := hp b
  refine ⟨z,B,hz,hb,x,y,hne,(oppositeBits (mul_ne_zero hd hz)).mpr ?_⟩
  rw [signs_mul hd hz,hs]
  simp [twisted,b,Ne.symm hne]

theorem result : Target := by
  intro F _ _ hc δ I hd hi
  have hlive (hl : Live F) : Fixed δ ∧ Works δ I ∧ Adjusted δ I := by
    have h := fixedPair hc hd hi hl
    exact ⟨h,liveWorks hd hi h⟩
  have dichotomy : EmptyFamily F ∨ Fixed δ := by
    by_cases he : EmptyFamily F
    · exact Or.inl he
    · apply Or.inr
      apply fixedPair hc hd hi
      unfold EmptyFamily at he
      push Not at he
      obtain ⟨τ,ht,hn⟩ := he
      exact ⟨τ,ht,hn.ne_empty⟩
  have choose (h : EmptyFamily F → Supply δ) : Adjusted δ I := by
    rcases dichotomy with he | hf
    · obtain ⟨z,B,hz,hb,hm⟩ := h he
      exact ⟨z,B,hz,hb,δ*z,I*B,rfl,rfl,emptyWorks hd hi he hz hb hm⟩
    · exact (liveWorks hd hi hf).2
  refine ⟨fun _ hs => classify hc hd hi hs,transportAll hc hd hi,pairwiseMasks hc hd hi,
    oneEmpty F,dichotomy,hlive,fun he _ _ hz hb hm => emptyWorks hd hi he hz hb hm,
    ?_,choose,?_⟩
  · intro _ h3 hp
    have hz := patternSupply hd h3 hp
    exact ⟨hz,choose fun _ => hz⟩
  · intro h
    exact choose fun he => patternSupply hd (h he).1 (h he).2

theorem byDegree : DegreeTarget :=
  fun F _ _ hF => result F ((R09Field85.realCount F).trans hF)

end R09CubicSig88

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 4000000
#check @R09CubicSig88.memS
#print R09CubicSig88.memS
#print axioms R09CubicSig88.memS
#check @R09CubicSig88.oppositeBits
#print R09CubicSig88.oppositeBits
#print axioms R09CubicSig88.oppositeBits
#check @R09CubicSig88.signedMask
#print R09CubicSig88.signedMask
#print axioms R09CubicSig88.signedMask
#check @R09CubicSig88.maskCard
#print R09CubicSig88.maskCard
#print axioms R09CubicSig88.maskCard
#check @R09CubicSig88.oppositePair
#print R09CubicSig88.oppositePair
#print axioms R09CubicSig88.oppositePair
#check @R09CubicSig88.classify
#print R09CubicSig88.classify
#print axioms R09CubicSig88.classify
#check @R09CubicSig88.scaledSquare
#print R09CubicSig88.scaledSquare
#print axioms R09CubicSig88.scaledSquare
#check @R09CubicSig88.equalFlips
#print R09CubicSig88.equalFlips
#print axioms R09CubicSig88.equalFlips
#check @R09CubicSig88.transportAll
#print R09CubicSig88.transportAll
#print axioms R09CubicSig88.transportAll
#check @R09CubicSig88.pairwiseMasks
#print R09CubicSig88.pairwiseMasks
#print axioms R09CubicSig88.pairwiseMasks
#check @R09CubicSig88.oneEmpty
#print R09CubicSig88.oneEmpty
#print axioms R09CubicSig88.oneEmpty
#check @R09CubicSig88.fixedPair
#print R09CubicSig88.fixedPair
#print axioms R09CubicSig88.fixedPair
#check @R09CubicSig88.liveWorks
#print R09CubicSig88.liveWorks
#print axioms R09CubicSig88.liveWorks
#check @R09CubicSig88.emptyWorks
#print R09CubicSig88.emptyWorks
#print axioms R09CubicSig88.emptyWorks
#check @R09CubicSig88.patternSupply
#print R09CubicSig88.patternSupply
#print axioms R09CubicSig88.patternSupply
#check @R09CubicSig88.result
#print R09CubicSig88.result
#print axioms R09CubicSig88.result
#check @R09CubicSig88.byDegree
#print R09CubicSig88.byDegree
#print axioms R09CubicSig88.byDegree
