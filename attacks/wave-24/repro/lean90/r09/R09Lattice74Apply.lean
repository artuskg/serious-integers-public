import R09Lattice74

noncomputable section
namespace R09
open Finset
open scoped Classical

theorem applyByMinima : Conclusion := by
  exact consumer byMinima

theorem applyFull (inc : Incidence) (K : Set E) (L : Chart) (S : Finset Z)
    (body : Body K) (pts : Points K L S) (hf : Full S) :
    ∃ b A N, Result L S b A N := by
  exact completeConsumer fullTransfer inc K L S body pts hf

theorem basisInverse (L : Chart) (b : Frame) (z : Z) (n : Z) :
    L (liftZ z) = lin3 (liftZ n) (axes L b) ↔ n = b.integral.symm z := by
  rw [← recon]
  constructor
  · intro e
    have eq : b.integral n = z := by
      funext i
      have a := congrFun (L.injective e) i
      unfold liftZ at a
      exact_mod_cast a.symm
    rw [← eq,LinearEquiv.symm_apply_apply]
  · intro he
    rw [he,LinearEquiv.apply_symm_apply]

theorem basisLaw (L : Chart) (b : Frame) :
    (∀ i, axes L b i = L (liftZ (b.integral (u i)))) ∧
    LinearIndependent ℝ (axes L b) ∧
    (∀ z, ∃! n : Z, L (liftZ z) = lin3 (liftZ n) (axes L b)) := by
  refine ⟨fun i => by rw [← b.agree]; rfl,?_,?_⟩
  · have e : unitVec = ⇑(Pi.basisFun ℝ I) := by
      funext i j
      simp [unitApply,Pi.basisFun_apply,Pi.single_apply]
    have h : LinearIndependent ℝ unitVec := e.symm ▸ (Pi.basisFun ℝ I).linearIndependent
    exact (h.map' b.realMap.toLinearMap (LinearMap.ker_eq_bot.mpr b.realMap.injective)).map'
      L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
  · intro z
    exact ⟨b.integral.symm z,(basisInverse L b z _).mpr rfl,
      fun n e => (basisInverse L b z n).mp e⟩

theorem finitePoints (K : Set E) (L : Chart) (h : Body K) :
    ∃ S, Points K L S := by
  obtain ⟨r,hr⟩ := (h.1.image L.symm.toLinearMap.continuous_of_finiteDimensional).isBounded.subset_closedBall (0 : E)
  refine ⟨(box (fun _ => max 0 r)).filter (fun z => L (liftZ z) ∈ K),?_⟩
  intro z
  rw [mem_filter,and_iff_right_of_imp]
  intro hz
  have hb : liftZ z ∈ Metric.closedBall (0:E) r :=
    hr ⟨_,hz,LinearEquiv.symm_apply_apply L (liftZ z)⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hb
  exact (memBox _ (fun _ => le_max_left (0:ℝ) r) z).mpr fun i =>
    (norm_le_pi_norm (liftZ z) i).trans (hb.trans (le_max_right _ _))

def realCount (L : Chart) (S : Finset Z) (P : Submodule ℝ E) : ℕ :=
  (S.filter fun z => L (liftZ z) ∈ P).card
def planes (L : Chart) (b : Frame) (N : Finset Z) : Finset (Submodule ℝ E) :=
  N.image (plane L b)

def PlaneCosts (L : Chart) (S : Finset Z) (b : Frame) (A : E) (N : Finset Z) : Prop :=
  (∀ z ∈ S, ∃ P ∈ planes L b N, L (liftZ z) ∈ P) ∧
  (∀ P ∈ planes L b N, Module.finrank ℝ P = 2 ∧
    ∃ a ∈ N, primitive a ∧ P = plane L b a ∧
      (∀ z, L (liftZ z) ∈ P ↔ dot a (b.integral.symm z) = 0) ∧
      realCount L S P ≤ sectionSize (box A) id a) ∧
  ((planes L b N).card : ℝ) ≤ 40000 * Real.sqrt S.card ∧
  (∑ P ∈ planes L b N, (realCount L S P : ℝ)) ≤ 1100 * weight A * (dStar S.card : ℝ)^3 ∧
  (∑ P ∈ planes L b N, Real.sqrt (realCount L S P)) ≤ 488 * cost (weight A) (dStar S.card) ∧
  (∑ P ∈ planes L b N, Real.sqrt (realCount L S P)) ≤
    1200000 * cost S.card (dStar S.card)

theorem chargeImage (L : Chart) (b : Frame) (N : Finset Z) (g : Submodule ℝ E → ℝ)
    (hg : ∀ P, 0 ≤ g P) :
    ∑ P ∈ planes L b N, g P ≤ ∑ a ∈ N, g (plane L b a) := by
  unfold planes
  induction N using Finset.induction_on with
  | empty => simp
  | @insert a N ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases e : plane L b a ∈ N.image (plane L b)
    · rw [insert_eq_of_mem e]
      exact ih.trans (le_add_of_nonneg_left (hg _))
    · rw [sum_insert e]
      exact add_le_add le_rfl ih

theorem deduplicate (L : Chart) (S : Finset Z) (b : Frame) (A : E) (N : Finset Z)
    (h : Result L S b A N) : PlaneCosts L S b A N := by
  obtain ⟨ht,hn,_,cov,rk,cnt,s,e,g⟩ := h
  have sum := chargeImage L b N (fun P => (realCount L S P : ℝ)) (fun _ => by positivity)
  have root := chargeImage L b N (fun P => Real.sqrt (realCount L S P)) (fun _ => by positivity)
  refine ⟨?_,?_,(Nat.cast_le.mpr card_image_le).trans cnt,sum.trans s,root.trans e,root.trans g⟩
  · intro z hz
    obtain ⟨a,ha,he⟩ := cov z hz
    exact ⟨_,mem_image_of_mem (plane L b) ha,he⟩
  · intro P hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact ⟨(rk a ha).1,a,ha,hn.1 a ha,rfl,(planeLaw L S b a).2.1,(rk a ha).2⟩

theorem atFixedBasis (L : Chart) (S : Finset Z) (b : Frame) (A : E)
    (ht : Transfer L S b A) (inc : Incidence) :
    ∃ N, Result L S b A N ∧ PlaneCosts L S b A N := by
  have wb := ht.2.2.2.2.2.1
  obtain ⟨a,c,d⟩ := ht.1
  have hw : 0 ≤ weight A := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have sqr := sqrtScale _ _ hw (Nat.cast_nonneg _) wb
  obtain ⟨N,hn⟩ := inc A (dStar S.card) ht.1 (by
    intro m hm hi
    exact le_sup (f := fun n : ℕ => n.divisors.card)
      (mem_Icc.mpr ⟨hm,Nat.le_floor (by linarith : (m : ℝ) ≤ 350 * Real.sqrt S.card)⟩))
  have h := transferCover L S b A N ht hn
  exact ⟨N,h,deduplicate L S b A N h⟩

def Final : Prop :=
  ∀ (K : Set E) (L : Chart) (S : Finset Z), Body K → Points K L S → Full S →
    ∃ b A, Transfer L S b A ∧ weight A ≤ 19683 * S.card ∧
      (∀ z n, L (liftZ z) = lin3 (liftZ n) (axes L b) ↔ n = b.integral.symm z) ∧
      (Incidence → ∃ N, Result L S b A N ∧ PlaneCosts L S b A N)

theorem application : Final := by
  intro K L S body pts hf
  obtain ⟨v,b,_,_,_,hw,ht⟩ := simultaneous K L S body pts hf
  exact ⟨b,widths v b,ht,hw,basisInverse L b,atFixedBasis L S b _ ht⟩


/- An end-to-end example in addition to the pre-proof geometric controls. -/
def nine : E := fun _ => 9
def pairs : Finset Z := ((side 9) ×ˢ (side 9)).image fun p => ![p.1,p.2,0]
def trial : Finset Z := pairs.filter primitive

theorem trialSize : trial.card ≤ 361 := by
  have e : (side 9).card = 19 := by norm_num [side,Int.card_Icc]
  have h : pairs.card ≤ ((side 9) ×ˢ (side 9)).card := card_image_le
  exact (card_filter_le _ _).trans (h.trans (by rw [card_product,e]))

theorem trialMem (p q : ℤ) (a : p ∈ side 9) (b : q ∈ side 9)
    (h : primitive ![p,q,0]) : ![p,q,0] ∈ trial := by
  apply mem_filter.mpr
  exact ⟨mem_image.mpr ⟨(p,q),mem_product.mpr ⟨a,b⟩,rfl⟩,h⟩

theorem quotientSide (g x q : ℤ) (hg : 0 < g) (hx : x ∈ side 9) (e : x = g * q) :
    q ∈ side 9 := by
  have pos : (1:ℝ) ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  rw [memSide _ (by norm_num),e,Int.cast_mul,abs_mul,abs_of_pos (by exact_mod_cast hg : (0:ℝ) < g)] at hx
  exact (memSide _ (by norm_num) _).mpr ((le_mul_of_one_le_left (abs_nonneg _) pos).trans hx)

theorem trialCovers (z : Z) (hz : z ∈ box nine) : ∃ a ∈ trial, dot a z = 0 := by
  have hm : ∀ i, z i ∈ side 9 := Fintype.mem_piFinset.mp hz
  let x := z 0
  let y := z 1
  by_cases e : x = 0 ∧ y = 0
  · have hp : primitive ![1,0,0] := by
      constructor
      · intro he
        have h := congrFun he 0
        norm_num at h
      · intro d hd
        exact isUnit_of_dvd_one (hd 0)
    refine ⟨_,trialMem 1 0 (by norm_num [side]) (by norm_num [side]) hp,?_⟩
    simp [dot,Fin.sum_univ_three,show z 0 = 0 from e.1]
  let g : ℤ := Int.gcd x y
  have hg : 0 < g := by
    have hn : Int.gcd x y ≠ 0 := fun h => e (Int.gcd_eq_zero_iff.mp h)
    unfold g
    exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨p,hp⟩ := Int.gcd_dvd_left x y
  obtain ⟨q,hq⟩ := Int.gcd_dvd_right x y
  have bez : 1 = p * Int.gcdA x y + q * Int.gcdB x y := by
    apply mul_left_cancel₀ hg.ne'
    rw [mul_one,mul_add,← mul_assoc,← mul_assoc]
    change g = g*p * Int.gcdA x y + g*q * Int.gcdB x y
    have eg : g = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
    exact eg.trans (by rw [show g*p = x from hp.symm, show g*q = y from hq.symm])
  have hm' : primitive ![q,-p,0] := by
    constructor
    · intro he
      have a : q = 0 := congrFun he 0
      have b : -p = 0 := congrFun he 1
      have c : p = 0 := neg_eq_zero.mp b
      norm_num [a,c] at bez
    · intro d hd
      have dp' : d ∣ p := dvd_neg.mp (hd 1)
      have dq : d ∣ q := hd 0
      apply isUnit_of_dvd_one
      rw [bez]
      exact dvd_add (dvd_mul_of_dvd_left dp' _) (dvd_mul_of_dvd_left dq _)
  have hq' := quotientSide g y q hg (hm 1) hq
  have hp' : -p ∈ side 9 := by
    have h := quotientSide g x p hg (hm 0) hp
    rw [memSide _ (by norm_num)] at h ⊢
    simpa using h
  refine ⟨_,trialMem q (-p) hq' hp' hm',?_⟩
  rw [dot,Fin.sum_univ_three]
  change q*x + -p*y + 0*z 2 = 0
  rw [show x = g*p from hp, show y = g*q from hq]
  ring

theorem divisorGuard : 2 ≤ dStar grid.card := by
  have h : (1:ℝ) ≤ grid.card := by
    exact_mod_cast (show 1 ≤ grid.card from card_pos.mpr ⟨_,gridUnit 0⟩)
  have g : 1 ≤ Real.sqrt grid.card := by
    nlinarith [Real.sqrt_nonneg (grid.card:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) grid.card)]
  have hm : (2:ℕ) ∈ Finset.Icc 1 ⌊350 * Real.sqrt grid.card⌋₊ :=
    mem_Icc.mpr ⟨by decide,Nat.le_floor (by push_cast; linarith)⟩
  exact le_trans (by decide : 2 ≤ (2:ℕ).divisors.card)
    (le_sup (f := fun m : ℕ => m.divisors.card) hm)

theorem trialCover : NormalCover nine (dStar grid.card) trial := by
  have cnt : (trial.card:ℝ) ≤ 361 := by exact_mod_cast trialSize
  have w : weight nine = 729 := by norm_num [nine,weight]
  refine ⟨fun _ ha => (mem_filter.mp ha).2,trialCovers,?_,?_⟩
  · have q : Real.sqrt (weight nine) = 27 := by
      rw [w]
      norm_num
    rw [q]
    linarith
  · have e : ((box nine).card:ℝ) = 6859 := by
      rw [boxCount]
      norm_num [nine,side,Int.card_Icc,weight]
    have bound (a : Z) (_ : a ∈ trial) : (sectionSize (box nine) id a : ℝ) ≤ 6859 :=
      (Nat.cast_le.mpr (card_filter_le _ _)).trans e.le
    have lim := sum_le_sum bound
    rw [sum_const,nsmul_eq_mul] at lim
    have h : (2:ℝ)^3 ≤ (dStar grid.card:ℝ)^3 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast divisorGuard) _
    rw [w]
    linarith

theorem cubeResult : Result stdL grid stdB nine trial ∧ PlaneCosts stdL grid stdB nine trial := by
  have ht : Transfer stdL grid stdB nine := by
    apply makeTransfer
    · norm_num [nine,orderedBox]
    · intro z hz
      change z ∈ box nine
      have hin := (memBox (fun _ => 1) (by intro i; norm_num) z).mp hz
      exact (memBox nine (by intro i; norm_num [nine]) z).mpr fun i =>
        (hin i).trans (by norm_num [nine])
    · have h : (1:ℝ) ≤ grid.card := by
        exact_mod_cast (show 1 ≤ grid.card from card_pos.mpr ⟨_,gridUnit 0⟩)
      unfold weight nine
      linarith
  have t := transferCover stdL grid stdB nine trial ht trialCover
  exact ⟨t,deduplicate stdL grid stdB nine trial t⟩


theorem costPower (x : ℝ) (D : ℕ) (hx : 0 ≤ x) :
    cost x D = (D:ℝ)^(3/2:ℝ) * x^(3/4:ℝ) := by
  have e : x * Real.sqrt x = Real.sqrt x ^ 3 := by
    rw [pow_succ,Real.sq_sqrt hx]
  unfold cost
  rw [e,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) D),
    ← Real.rpow_natCast_mul (Real.sqrt_nonneg x),Real.sqrt_eq_rpow,← Real.rpow_mul hx]
  norm_num

theorem fullFromIndependent (K : Set E) (L : Chart) (S : Finset Z) (pts : Points K L S)
    (v : I → Z) (hv : ∀ i, L (liftZ (v i)) ∈ K)
    (hi : LinearIndependent ℝ (fun i => L (liftZ (v i)))) : Full S := by
  have hl : LinearIndependent ℝ (tri v) := LinearIndependent.of_comp L.toLinearMap hi
  have hu : IsUnit (Matrix.of (tri v)) := Matrix.linearIndependent_rows_iff_isUnit.mp hl
  exact ⟨v,fun i => (pts _).mpr (hv i),(hu.map (Matrix.detMonoidHom : Matrix I I ℝ →* ℝ)).ne_zero⟩

theorem fromBody (K : Set E) (L : Chart) (body : Body K) (v : I → Z)
    (hv : ∀ i, L (liftZ (v i)) ∈ K) (hi : LinearIndependent ℝ (fun i => L (liftZ (v i)))) :
    ∃ (S : Finset Z) (b : Frame) (A : E), Points K L S ∧ Transfer L S b A ∧
      weight A ≤ 19683 * S.card ∧
      (∀ z n, L (liftZ z) = lin3 (liftZ n) (axes L b) ↔ n = b.integral.symm z) ∧
      (Incidence → ∃ N, Result L S b A N ∧ PlaneCosts L S b A N) := by
  obtain ⟨S,h⟩ := finitePoints K L body
  obtain ⟨b,A,t⟩ := application K L S body h (fullFromIndependent K L S h v hv hi)
  exact ⟨S,b,A,h,t⟩

end R09
