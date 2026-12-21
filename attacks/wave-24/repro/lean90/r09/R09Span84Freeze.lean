import R09Lattice74Apply

noncomputable section
namespace R09Span84
open R09 Finset
open scoped Classical

def cross (x y : Z) : Z :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

def content (x : Z) : ℕ := Int.gcd (x 0) (Int.gcd (x 1) (x 2) : ℤ)

def InBox (S : Finset Z) (H : ℕ) : Prop :=
  ∀ z ∈ S, ∀ i : I, |z i| ≤ (H : ℤ)

def Short (H : ℕ) (a : Z) : Prop :=
  ∀ i : I, |a i| ≤ ((max 1 (2 * H^2) : ℕ) : ℤ)

def Normal (S : Finset Z) (a : Z) : Prop :=
  primitive a ∧ ∀ z ∈ S, dot a z = 0

def Laws (L : Chart) (S : Finset Z) (b : Frame) (N : Finset Z) : Prop :=
  (∀ a ∈ N, primitive a ∧ PlaneLaw L S b a) ∧
  (∀ z ∈ S, ∃ P ∈ planes L b N, L (liftZ z) ∈ P) ∧
  (∀ P ∈ planes L b N, Module.finrank ℝ P = 2 ∧
    ∀ a ∈ N, P = plane L b a → ∀ z, L (liftZ z) ∈ P ↔ dot a (b.integral.symm z) = 0)

def Single (L : Chart) (S : Finset Z) (a : Z) : Prop :=
  Normal S a ∧ Laws L S stdB {a} ∧ planes L stdB {a} = {plane L stdB a} ∧
  Module.finrank ℝ (plane L stdB a) = 2 ∧ realCount L S (plane L stdB a) = S.card

def Charges (L : Chart) (S : Finset Z) (b : Frame) (N : Finset Z)
    (count mass roots : ℝ) : Prop :=
  ((planes L b N).card : ℝ) ≤ count * Real.sqrt S.card ∧
  (∑ P ∈ planes L b N, (realCount L S P : ℝ)) ≤ mass ∧
  (∑ P ∈ planes L b N, Real.sqrt (realCount L S P)) ≤ roots

def Exact (L : Chart) (S : Finset Z) (b : Frame) (N : Finset Z)
    (c m r : ℝ) : Prop :=
  Charges L S b N c (m * 19683 * S.card * (dStar S.card : ℝ)^3)
    (r * cost S.card (dStar S.card))

def All (L : Chart) (S : Finset Z) (b : Frame) (N : Finset Z)
    (c m r : ℝ) : Prop :=
  1 ≤ S.card ∧ Laws L S b N ∧
  Charges L S b N c (max (S.card : ℝ) (m * 19683 * S.card * (dStar S.card : ℝ)^3))
    (max (Real.sqrt S.card) (r * cost S.card (dStar S.card))) ∧
  (¬ Full S → b = stdB ∧ ∃ a, N = {a} ∧ Single L S a) ∧
  (Full S → Exact L S b N c m r)

def Retain (L : Chart) (S : Finset Z) (b : Frame) (N : Finset Z) : Prop :=
  Full S → ∃ A, Transfer L S b A ∧ weight A ≤ 19683 * S.card ∧
    (∀ z n, L (liftZ z) = lin3 (liftZ n) (axes L b) ↔ n = b.integral.symm z) ∧
    Result L S b A N ∧ PlaneCosts L S b A N

def Accepted (L : Chart) (S : Finset Z) : Prop :=
  ∃ b N, All L S b N 40000 1100 1200000 ∧ Retain L S b N

/- [HYP] Only the full-branch geometric output on this input. -/
def SharpFull (L : Chart) (S : Finset Z) : Prop :=
  Full S → ∃ b N, Laws L S b N ∧ Exact L S b N 15228 539 410000

def Frozen : Prop :=
  (∀ S, ¬ Full S ↔ ∃ a, Normal S a) ∧
  (∀ S H, InBox S H → (¬ Full S ↔ ∃ a, Normal S a ∧ Short H a)) ∧
  (∀ (L : Chart) S, ¬ Full S → ∃ a, Single L S a) ∧
  (∀ S H, InBox S H → ¬ Full S → ∃ a, Short H a ∧ ∀ L, Single L S a) ∧
  (Incidence → ∀ K L S, Body K → Points K L S → Accepted L S) ∧
  (Incidence → ∀ K L, Body K → ∃ S, Points K L S ∧ Accepted L S) ∧
  (∀ K L S, Body K → Points K L S → SharpFull L S →
    ∃ b N, All L S b N 15228 539 410000)

theorem rival : ∀ K L S, Body K → Points K L S → Full S →
    ∃ b A, Transfer L S b A ∧ weight A ≤ 19683 * S.card ∧
      (∀ z n, L (liftZ z) = lin3 (liftZ n) (axes L b) ↔ n = b.integral.symm z) ∧
      (Incidence → ∃ N, Result L S b A N ∧ PlaneCosts L S b A N) := R09.application

/- A uniform bounded normal is chosen before the chart. The two downstream
   interfaces share S. The hypothetical full output is only needed for the second. -/
def Consumption : Prop :=
  ∀ K L, Body K → Incidence → ∃ S, Points K L S ∧ Accepted L S ∧
    (SharpFull L S → ∃ b N, All L S b N 15228 539 410000) ∧
    (∀ H, InBox S H → ¬ Full S → ∃ a, Short H a ∧ Single L S a)

theorem consume (t : Frozen) : Consumption := by
  intro K L h i
  obtain ⟨S,p,g⟩ := t.2.2.2.2.2.1 i K L h
  refine ⟨S,p,g,t.2.2.2.2.2.2 K L S h p,?_⟩
  intro H hb hd
  obtain ⟨a,hs,ha⟩ := t.2.2.2.1 S H hb hd
  exact ⟨a,hs,ha L⟩

def halfCube : Set E := Metric.closedBall (0 : E) (1/2)
def w : Z := ![1,-1,1]
def x : Z := ![2,2,0]
def y : Z := ![0,2,2]
def v : Z := ![2,4,6]
def ell : Finset Z := {v,-v,0}
def xy : Finset Z := {x,y}
def triple : Finset Z := {u 0,u 1,u 2}

theorem pw : primitive w :=
  ⟨fun e => one_ne_zero (congrFun e 0 : (1:ℤ) = 0), fun _ hd => isUnit_of_dvd_one (hd 0)⟩

theorem smallW : Short 0 w := by
  intro i
  fin_cases i <;> norm_num [w]

theorem emptyZero :
    InBox ∅ 0 ∧ ¬ Full ∅ ∧ Normal ∅ w ∧
    InBox {0} 0 ∧ ¬ Full {0} ∧ Normal {0} w ∧ Short 0 w ∧
    ¬ primitive 0 ∧ ¬ ∃ a : Z, primitive a ∧ ∀ i, |a i| ≤ 0 := by
  refine ⟨by simp [InBox],?_,⟨pw,by simp⟩,by simp [InBox],?_,
    ⟨pw,by simp [dot]⟩,smallW,fun h => h.1 rfl,?_⟩
  · rintro ⟨t,ht,_⟩
    simpa using ht 0
  · rintro ⟨t,ht,hn⟩
    have e (i : I) : t i = 0 := mem_singleton.mp (ht i)
    exact hn (by simp [Δ, Matrix.det_fin_three,e,liftZ])
  · rintro ⟨a,ha,h⟩
    exact ha.1 (funext fun i => abs_nonpos_iff.mp (h i))

theorem halfControl : Body halfCube ∧ Points halfCube stdL {0} ∧ ¬ Full {0} ∧
    InBox {0} 0 ∧ Single stdL {0} w ∧ Short 0 w := by
  have hn := emptyZero.2.2.2.2.2.1
  have law := planeLaw stdL {0} stdB w
  have rank := law.2.2.2 pw.1
  have hp : planes stdL stdB {w} = {plane stdL stdB w} := by simp [planes]
  refine ⟨⟨isCompact_closedBall _ _,convex_closedBall _ _,?_,
    ⟨0,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))⟩⟩,
    ?_,emptyZero.2.2.2.2.1,emptyZero.2.2.2.1,⟨hn,⟨?_,?_,?_⟩,hp,rank,?_⟩,smallW⟩
  · intro z hz
    simpa [halfCube,Metric.mem_closedBall] using hz
  · intro z
    change z ∈ ({0} : Finset Z) ↔ liftZ z ∈ Metric.closedBall (0:E) (1/2)
    rw [mem_singleton,Metric.mem_closedBall,dist_zero_right]
    constructor
    · rintro rfl
      norm_num [show liftZ 0 = 0 by ext; simp [liftZ]]
    · intro h
      have hz : liftZ z = 0 := by
        by_contra he
        linarith [noShort z he]
      funext i
      exact_mod_cast (show (z i : ℝ) = 0 from congrFun hz i)
  · intro a ha
    rw [mem_singleton] at ha
    exact ha.symm ▸ (show primitive w ∧ PlaneLaw stdL {0} stdB w from ⟨pw,law⟩)
  · intro z hz
    exact ⟨_,mem_image_of_mem (plane stdL stdB) (mem_singleton_self w),
      (law.2.1 z).mpr (hn.2 z hz)⟩
  · intro P hP
    rw [hp,mem_singleton] at hP
    refine ⟨hP.symm ▸ rank,?_⟩
    intro a _ e
    rw [e]
    exact (planeLaw _ {0} _ _).2.1
  · unfold realCount
    rw [filter_true_of_mem (fun z hz => (law.2.1 z).mpr (hn.2 z hz))]

theorem splitRequired :
    ¬ (∀ K L S, Body K → Points K L S → Full S) ∧
    ¬ (∀ L b a, primitive a → Module.finrank ℝ (plane L b a) = 1) := by
  refine ⟨fun h => halfControl.2.2.1 (h _ _ _ halfControl.1 halfControl.2.1),?_⟩
  intro h
  have e := h stdL stdB w pw
  rw [(planeLaw stdL {0} stdB w).2.2.2 pw.1] at e
  contradiction

theorem lineControl :
    InBox ell 6 ∧ ¬ Full ell ∧ cross v (-v) = 0 ∧
    cross v (u 2) = ![4,-2,0] ∧ Normal ell ![2,-1,0] ∧ Short 6 ![2,-1,0] := by
  have p : primitive ![2,-1,0] := by
    refine ⟨fun e => one_ne_zero (show (1:ℤ) = 0 by
      have h := congrFun e 1
      norm_num at h),fun _ hd => isUnit_of_dvd_one (dvd_neg.mp (hd 1))⟩
  refine ⟨?_,?_,?_,?_,⟨p,?_⟩,?_⟩
  · intro z hz i
    simp only [ell,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> fin_cases i <;> norm_num [v]
  · rintro ⟨t,ht,hn⟩
    have e (i : I) : t i 1 = 2 * t i 0 := by
      have h := ht i
      simp only [ell,mem_insert,mem_singleton] at h
      rcases h with h|h|h <;> rw [h] <;> norm_num [v]
    apply hn
    simp only [Δ,Matrix.det_fin_three,Matrix.of_apply,liftZ,e,Int.cast_mul,Int.cast_ofNat]
    ring
  · funext i
    fin_cases i <;> norm_num [cross,v]
  · funext i
    fin_cases i <;> norm_num [cross,v,u,Pi.single_apply]
  · intro z hz
    simp only [ell,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> norm_num [v,dot,Fin.sum_univ_three]
  · intro i
    fin_cases i <;> norm_num

theorem pairControl :
    InBox xy 2 ∧ ¬ Full xy ∧ cross x y = ![4,-4,4] ∧ content (cross x y) = 4 ∧
    cross x y = (4:ℤ) • w ∧ ¬ primitive (cross x y) ∧ Normal xy w ∧ Short 2 w := by
  have e : cross x y = ![4,-4,4] := by
    funext i
    fin_cases i <;> norm_num [cross,x,y]
  refine ⟨?_,?_,e,by rw [e]; decide,?_,?_,⟨pw,?_⟩,?_⟩
  · intro z hz i
    simp only [xy,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> fin_cases i <;> norm_num [x,y]
  · rintro ⟨t,ht,hn⟩
    have eq (i : I) : t i 1 = t i 0 + t i 2 := by
      have h := ht i
      simp only [xy,mem_insert,mem_singleton] at h
      rcases h with h|h <;> rw [h] <;> norm_num [x,y]
    apply hn
    simp only [Δ,Matrix.det_fin_three,Matrix.of_apply,liftZ,eq,Int.cast_add]
    ring
  · rw [e]
    funext i
    fin_cases i <;> norm_num [w]
  · rw [e]
    intro h
    have h4 := h.2 4 (by intro i; fin_cases i <;> norm_num)
    norm_num [Int.isUnit_iff] at h4
  · intro z hz
    simp only [xy,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> norm_num [x,y,w,dot,Fin.sum_univ_three]
  · intro i
    fin_cases i <;> norm_num [w]

theorem basisControl :
    Δ (fun i => liftZ (u i)) = 1 ∧ Full triple ∧ ¬ ∃ a, Normal triple a := by
  have e : Δ unitVec = 1 := by norm_num [Δ,Matrix.det_fin_three,unitApply]
  have mem (i : I) : u i ∈ triple := by fin_cases i <;> simp [triple]
  refine ⟨e,⟨u,mem,show Δ unitVec ≠ 0 by rw [e]; norm_num⟩,?_⟩
  rintro ⟨a,ha,h⟩
  apply ha.1
  funext i
  simpa [u,dot,Pi.single_apply] using h (u i) (mem i)

theorem signControl :
    primitive w ∧ primitive (-w) ∧ ({w,-w} : Finset Z).card = 2 ∧
    plane stdL stdB w = plane stdL stdB (-w) ∧
    (planes stdL stdB {w,-w}).card = 1 ∧
    (∑ P ∈ planes stdL stdB {w,-w}, realCount stdL xy P) = 2 ∧
    (∑ P ∈ planes stdL stdB {w,-w}, Real.sqrt (realCount stdL xy P)) = Real.sqrt 2 := by
  have ne : w ≠ -w := by
    intro h
    have e := congrFun h 0
    norm_num [w] at e
  have pn : primitive (-w) :=
    ⟨neg_ne_zero.mpr pw.1,fun d hd => pw.2 d (fun i => dvd_neg.mp (hd i))⟩
  have f : form stdL stdB (-w) = -form stdL stdB w := by
    ext t
    simp [form,Fin.sum_univ_three]
    ring
  have ep : plane stdL stdB w = plane stdL stdB (-w) := by
    ext t
    simp [plane,f]
  have single : planes stdL stdB {w,-w} = {plane stdL stdB w} := by simp [planes,← ep]
  have cnt : realCount stdL xy (plane stdL stdB w) = 2 := by
    have h := pairControl.2.2.2.2.2.2.1
    have cov (z : Z) (hz : z ∈ xy) : stdL (liftZ z) ∈ plane stdL stdB w :=
      ((planeLaw stdL xy stdB w).2.1 z).mpr (h.2 z hz)
    have d : x ≠ y := by
      intro he
      have q := congrFun he 0
      norm_num [x,y] at q
    unfold realCount
    rw [filter_true_of_mem cov]
    simp [xy,d]
  exact ⟨pw,pn,by simp [ne],ep,by simp [single],by simp [single,cnt],by simp [single,cnt]⟩

/- The third output coordinate is decisive even at H = 0. -/
theorem omittedOutput :
    Normal {0} ![1,0,2] ∧ (∀ i : I, i ≠ 2 → |(![1,0,2] : Z) i| ≤ 1) ∧
    ¬ Short 0 ![1,0,2] := by
  refine ⟨⟨⟨fun e => one_ne_zero (congrFun e 0 : (1:ℤ) = 0),
    fun _ h => isUnit_of_dvd_one (h 0)⟩,by simp [dot]⟩,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro h
    have q := h 2
    norm_num at q

/- Omitting the third input bound can force the first normal coordinate above 2. -/
def skew : Finset Z := {![1,0,3],![0,1,0]}

theorem omittedInput :
    (∀ z ∈ skew, ∀ i : I, i ≠ 2 → |z i| ≤ 1) ∧ ¬ InBox skew 1 ∧ ¬ Full skew ∧
    ¬ ∃ a, Normal skew a ∧ Short 1 a := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz i
    simp only [skew,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> fin_cases i <;> norm_num
  · intro h
    have q := h ![1,0,3] (by simp [skew]) 2
    norm_num at q
  · rintro ⟨t,ht,hn⟩
    have e (i : I) : t i 2 = 3 * t i 0 := by
      have h := ht i
      simp only [skew,mem_insert,mem_singleton] at h
      rcases h with h|h <;> rw [h] <;> norm_num
    apply hn
    simp only [Δ,Matrix.det_fin_three,Matrix.of_apply,liftZ,e,Int.cast_mul,Int.cast_ofNat]
    ring
  · rintro ⟨a,⟨ha,h⟩,hs⟩
    have p := h ![1,0,3] (by simp [skew])
    have q := h ![0,1,0] (by simp [skew])
    have r := hs 0
    norm_num [dot,Fin.sum_univ_three,abs_le] at p q r
    apply ha.1
    funext i
    change a i = 0
    fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> omega

end R09Span84
