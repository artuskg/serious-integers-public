import R09Lattice74Freeze

noncomputable section
namespace R09
open Finset

theorem memSide (r : ℝ) (hr : 0 ≤ r) (z : ℤ) :
    z ∈ side r ↔ |(z : ℝ)| ≤ r := by
  rw [side,mem_Icc,← abs_le,← Int.natCast_natAbs,Int.ofNat_le,Nat.le_floor_iff hr]
  simp

theorem memBox (A : E) (ha : ∀ i, 0 ≤ A i) (z : Z) :
    z ∈ box A ↔ ∀ i, |(z i : ℝ)| ≤ A i := by
  rw [box,Fintype.mem_piFinset]
  exact forall_congr' fun i => memSide _ (ha i) _

theorem sideBound (r : ℝ) : r ≤ ((side r).card : ℝ) ∧ 1 ≤ ((side r).card : ℝ) := by
  have e : (side r).card = 2 * ⌊r⌋₊ + 1 := by
    rw [side,Int.card_Icc]
    omega
  rw [e]
  push_cast
  constructor <;> linarith [Nat.lt_floor_add_one r,Nat.cast_nonneg (α := ℝ) ⌊r⌋₊]

theorem boxCount (A : E) :
    ((box A).card : ℝ) = weight (fun i => ((side (A i)).card : ℝ)) := by
  simp [box,Fintype.card_piFinset,Fin.prod_univ_succ,weight,mul_assoc]

theorem weightMono (x y : E) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    weight x ≤ weight y := by
  exact mul_le_mul (mul_le_mul (h 0) (h 1) (hx 1) ((hx 0).trans (h 0))) (h 2) (hx 2)
    (mul_nonneg ((hx 0).trans (h 0)) ((hx 1).trans (h 1)))

theorem boxLower (A : E) (ha : ∀ i, 0 ≤ A i) : weight A ≤ ((box A).card : ℝ) := by
  rw [boxCount]
  exact weightMono _ _ ha fun i => (sideBound _).1

theorem reverseCount (b : Frame) (S : Finset Z) (A : E)
    (h : ∀ n ∈ box A, b.integral n ∈ S) : (box A).card ≤ S.card :=
  Finset.card_le_card_of_injOn b.integral h b.integral.injective.injOn

theorem sectionCount (L : Chart) (S : Finset Z) (b : Frame) (A : E)
    (h : ∀ z ∈ S, b.integral.symm z ∈ box A) (a : Z) :
    PlaneLaw L S b a ∧ planeSize L S b a ≤ sectionSize (box A) id a := by
  have law := planeLaw L S b a
  refine ⟨law,?_⟩
  rw [law.2.2.1]
  apply Finset.card_le_card_of_injOn b.integral.symm _ b.integral.symm.injective.injOn
  intro z hz
  obtain ⟨hs,he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨h z hs,he⟩

theorem makeTransfer (L : Chart) (S : Finset Z) (b : Frame) (A : E)
    (ho : orderedBox A) (hout : ∀ z ∈ S, b.integral.symm z ∈ box A)
    (hw : weight A ≤ 729 * (81/2) * S.card) : Transfer L S b A :=
  ⟨ho, b.integral.apply_symm_apply, b.integral.symm_apply_apply, hout, hw,
    by linarith [Nat.cast_nonneg (α := ℝ) S.card], sectionCount L S b A hout⟩

def lin3 (r : E) (x : I → E) : E := r 0 • x 0 + r 1 • x 1 + r 2 • x 2

theorem mapLin (e : Chart) (r : E) (x : I → E) :
    e (lin3 r x) = lin3 r (fun i => e (x i)) := by
  simp only [lin3,map_add,map_smul]

theorem linStd (x : E) : lin3 x unitVec = x := by
  funext i
  fin_cases i <;> simp [lin3,unitApply]

theorem recon (L : Chart) (b : Frame) (n : Z) :
    L (liftZ (b.integral n)) = lin3 (liftZ n) (axes L b) := by
  rw [← b.agree, ← linStd (liftZ n),mapLin,mapLin,linStd]
  rfl

theorem posAxes (K : Set E) (L : Chart) (F : E → ℝ) (b : Frame) (g : Gauge K F) (i : I) :
    0 < F (axes L b i) := by
  apply g.definite
  have h : unitVec i ≠ 0 := fun e => by
    have := congrFun e i
    simp [unitApply] at this
  simp [axes,h]

theorem innerPositive (K : Set E) (L : Chart) (F : E → ℝ) (b : Frame) (g : Gauge K F)
    (i : I) : 0 < inner L F b i :=
  one_div_pos.mpr (mul_pos (by norm_num) (posAxes K L F b g i))

theorem innerIn (K : Set E) (L : Chart) (S : Finset Z) (F : E → ℝ) (b : Frame)
    (h : Points K L S) (g : Gauge K F) (n : Z) (hn : n ∈ box (inner L F b)) :
    b.integral n ∈ S := by
  rw [h, ← g.unit,recon,lin3]
  have m := (memBox _ (fun i => (innerPositive K L F b g i).le) n).mp hn
  have q (i : I) : F (liftZ n i • axes L b i) ≤ 1/3 := by
    rw [g.homogeneous]
    have e := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 3) (posAxes K L F b g i))).mp (m i)
    unfold liftZ
    linarith
  have hsum := g.triangle (liftZ n 0 • axes L b 0) (liftZ n 1 • axes L b 1)
  exact (g.triangle _ _).trans (by linarith [q 0,q 1,q 2])

def replace (v : I → E) (i : I) (y : E) : I → E := Function.update v i y

theorem cramer (v : I → E) (r : E) (i : I) :
    Δ (replace v i (lin3 r v)) = r i * Δ v := by
  fin_cases i <;> simp [Δ,Matrix.det_fin_three,replace,Function.update,lin3] <;> ring

theorem lpos (l : E) (hl : Ordered l) (i : I) : 0 < l i := by
  obtain ⟨a,b,c,_⟩ := hl
  fin_cases i <;> simp <;> linarith

theorem cutOrder (l : E) (hl : Ordered l) : orderedBox (cut l) := by
  obtain ⟨a,b,c,d⟩ := hl
  exact ⟨div_le_div_of_nonneg_left (by norm_num) a b,
    div_le_div_of_nonneg_left (by norm_num) (a.trans_le b) c,
    (le_div_iff₀ ((a.trans_le b).trans_le c)).mpr (by linarith)⟩

theorem outerDet (L : Chart) (F : E → ℝ) (l : E) (b : Frame) (vol : ℝ)
    (hl : Ordered l) (hb : BasisBound L F l b) (hv : VolumeBound L F l b vol)
    (nn : ∀ x, 0 ≤ F x) (r : E) (hy : F (lin3 r (axes L b)) ≤ 1) (i : I) :
    |r i| ≤ cut l i := by
  obtain ⟨hv0,hm,hd⟩ := hv
  obtain ⟨h0,h1,h2⟩ := hb
  have p0 := lpos l hl 0
  have p1 := lpos l hl 1
  have p2 := lpos l hl 2
  have lo := mul_le_mul_of_nonneg_left hd (abs_nonneg (r i))
  have up := hm (replace (axes L b) i (lin3 r (axes L b)))
  rw [cramer,abs_mul] at up
  have h := lo.trans up
  let k : E := ![l 0,l 1,3/2 * l 2]
  have hb' (j : I) : F (axes L b j) ≤ k j := by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have hm' : weight (fun j => F (replace (axes L b) i (lin3 r (axes L b)) j)) ≤
      Function.update k i 1 0 * Function.update k i 1 1 * Function.update k i 1 2 := by
    apply weightMono _ (Function.update k i 1) (fun j => nn _)
    intro j
    by_cases e : j = i
    · simpa [replace,e] using hy
    · simpa [replace,e] using hb' j
  have hh := h.trans (mul_le_mul_of_nonneg_left hm' (by positivity))
  apply (le_div_iff₀ (lpos l hl i)).mpr
  fin_cases i
  · apply le_of_mul_le_mul_left _ (show 0 < vol * l 1 * l 2 by positivity)
    simp [k,Function.update,weight] at hh ⊢
    linarith
  · apply le_of_mul_le_mul_left _ (show 0 < vol * l 0 * l 2 by positivity)
    simp [k,Function.update,weight] at hh ⊢
    linarith
  · apply le_of_mul_le_mul_left _ (show 0 < vol * l 0 * l 1 by positivity)
    simp [k,Function.update,weight] at hh ⊢
    linarith [show 0 < vol * l 0 * l 1 by positivity]


theorem volumeRatio (K : Set E) (L : Chart) (F : E → ℝ) (l : E) (b : Frame) (g : Gauge K F)
    (hl : Ordered l) (hb : BasisBound L F l b) :
    weight (cut l) ≤ 729 * (81/2) * weight (inner L F b) := by
  have a0 := posAxes K L F b g 0
  have a1 := posAxes K L F b g 1
  have a2 := posAxes K L F b g 2
  have p0 := lpos l hl 0
  have p1 := lpos l hl 1
  have p2 := lpos l hl 2
  obtain ⟨h0,h1,h2⟩ := hb
  have hh := mul_le_mul (mul_le_mul h0 h1 a1.le p0.le) h2 a2.le (by positivity)
  unfold weight cut inner
  field_simp
  linarith

theorem bridge : Bridge := by
  intro K L S F l b vol pts g hl hb hv
  have hi := innerIn K L S F b pts g
  have hm := boxLower _ (fun i => (innerPositive K L F b g i).le)
  have hc := reverseCount b S _ hi
  refine ⟨hi,hm,hc,makeTransfer L S b _ (cutOrder l hl) ?_ ?_⟩
  · intro z hz
    rw [memBox (cut l) (fun i => div_nonneg (by norm_num) (lpos l hl i).le)]
    have hy := (g.unit _).mpr ((pts z).mp hz)
    have he := recon L b (b.integral.symm z)
    rw [LinearEquiv.apply_symm_apply] at he
    rw [he] at hy
    exact outerDet L F l b vol hl hb hv g.nonneg (liftZ (b.integral.symm z)) hy
  · exact (volumeRatio K L F l b g hl hb).trans
      (mul_le_mul_of_nonneg_left (hm.trans (Nat.cast_le.mpr hc)) (by norm_num))

theorem byMinima : Target := by
  rintro K L S _ pts _ ⟨F,l,b,v,g,m,hb,hv⟩
  exact ⟨b,cut l,(bridge K L S F l b v pts g m.1 hb hv).2.2.2⟩


/-! A second proof avoids the two estimates from geometry of numbers. We reduce
the coordinate rows evaluated on a maximal lattice triple in the body. -/

def coords (v : I → E) (y : E) : E := fun i => Δ (replace v i y) / Δ v

theorem solve (v : I → E) (y : E) (h : Δ v ≠ 0) : lin3 (coords v y) v = y := by
  funext i
  simp only [lin3,coords,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  fin_cases i <;> simp [Δ,Matrix.det_fin_three,replace,Function.update] <;> ring

def tri (v : I → Z) : I → E := fun i => liftZ (v i)
def MaximalTriple (S : Finset Z) (v : I → Z) : Prop :=
  (∀ i, v i ∈ S) ∧ Δ (tri v) ≠ 0 ∧
  ∀ z ∈ S, ∀ i, |coords (tri v) (liftZ z) i| ≤ 1

theorem maximal (S : Finset Z) (hf : Full S) : ∃ v, MaximalTriple S v := by
  obtain ⟨w,hw,hd⟩ := hf
  let T : Finset (I → Z) := Fintype.piFinset (fun _ => S)
  have ht : w ∈ T := Fintype.mem_piFinset.mpr hw
  obtain ⟨v,hv,hmax⟩ := exists_max_image T (fun v => |Δ (tri v)|) ⟨w,ht⟩
  have hp : 0 < |Δ (tri v)| := (abs_pos.mpr hd).trans_le (hmax w ht)
  have hm : ∀ i, v i ∈ S := Fintype.mem_piFinset.mp hv
  refine ⟨v,hm,abs_pos.mp hp,?_⟩
  intro z hz i
  rw [coords,abs_div,div_le_iff₀ hp,one_mul]
  have e : replace (tri v) i (liftZ z) = tri (Function.update v i z) := by
    funext j
    by_cases h : j = i <;> simp [tri,replace,h]
  rw [e]
  apply hmax
  apply Fintype.mem_piFinset.mpr
  intro j
  by_cases h : j = i <;> simp [h,hz,hm]

def dp (x y : E) := x 0*y 0 + x 1*y 1 + x 2*y 2
def sq (x : E) := dp x x
def tax (x : E) := |x 0| + |x 1| + |x 2|
def rows (v : I → Z) (b : Frame) (i : I) : E := fun j => b.realMap.symm (tri v j) i
def energy (v : I → Z) (b : Frame) := ∏ i, sq (rows v b i)
def widths (v : I → Z) (b : Frame) : E := fun i => max 9 (tax (rows v b i))

theorem invAgree (b : Frame) (z : Z) : b.realMap.symm (liftZ z) = liftZ (b.integral.symm z) := by
  apply b.realMap.injective
  rw [LinearEquiv.apply_symm_apply,b.agree,LinearEquiv.apply_symm_apply]

theorem rowEval (v : I → Z) (b : Frame) (r : E) (i : I) :
    b.realMap.symm (lin3 r (tri v)) i = dp r (rows v b i) := by
  rw [mapLin]
  rfl

theorem rowPos (v : I → Z) (b : Frame) (h : Δ (tri v) ≠ 0) (i : I) :
    0 < sq (rows v b i) := by
  let r := coords (tri v) (b.realMap (unitVec i))
  have q := rowEval v b r i
  dsimp only [r] at q
  simp only [solve _ _ h,LinearEquiv.symm_apply_apply,unitApply,↓reduceIte] at q
  generalize rows v b i = x at *
  change 1 = dp r x at q
  by_contra! hn
  unfold sq dp at hn
  have e0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
  have e1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 2)]
  have e2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  simp [dp,e0,e1,e2] at q

theorem energyNat (v : I → Z) (b : Frame) : ∃ n : ℕ, energy v b = n := by
  let c (i j : I) := b.integral.symm (v j) i
  let m (i : I) := (c i 0)^2 + (c i 1)^2 + (c i 2)^2
  have eq (i : I) : sq (rows v b i) = ((m i).toNat : ℝ) := by
    have hm : 0 ≤ m i := by unfold m; positivity
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hm]
    simp only [sq,dp,rows,tri,invAgree,liftZ,m,c]
    push_cast
    ring
  exact ⟨∏ i, (m i).toNat,by simp only [energy,eq,Nat.cast_prod]⟩

def MinimalRows (v : I → Z) (b : Frame) := ∀ d, energy v b ≤ energy v d

theorem minimumRows (v : I → Z) : ∃ b, MinimalRows v b := by
  classical
  let P (n : ℕ) := ∃ b, energy v b = n
  have h : ∃ n, P n := by
    obtain ⟨n,e⟩ := energyNat v stdB
    exact ⟨n,stdB,e⟩
  obtain ⟨b,hb⟩ := Nat.find_spec h
  refine ⟨b,fun d => ?_⟩
  obtain ⟨m,hm⟩ := energyNat v d
  rw [hb,hm]
  exact Nat.cast_le.mpr (Nat.find_min' h (show P m from ⟨d,hm⟩))

def permFrame (b : Frame) (p : Equiv.Perm I) : Frame where
  integral := (LinearEquiv.funCongrLeft ℤ ℤ p).symm.trans b.integral
  realMap := (LinearEquiv.funCongrLeft ℝ ℝ p).symm.trans b.realMap
  agree := by
    intro n
    change b.realMap (liftZ (fun i => n (p.symm i))) = _
    exact b.agree _

theorem sortedMinimum (v : I → Z) : ∃ b, MinimalRows v b ∧ orderedBox (widths v b) := by
  obtain ⟨b,hb⟩ := minimumRows v
  let p := Tuple.sort (fun i => -(widths v b i))
  have hp : Monotone (fun i => -(widths v b (p i))) := Tuple.monotone_sort (fun i => -(widths v b i))
  refine ⟨permFrame b p,?_,?_,?_,le_max_left _ _⟩
  · intro d
    change (∏ i, sq (rows v b (p i))) ≤ energy v d
    rw [Equiv.prod_comp p (fun i => sq (rows v b i))]
    exact hb d
  · exact neg_le_neg_iff.mp (hp (show (0:I) ≤ 1 by decide))
  · exact neg_le_neg_iff.mp (hp (show (1:I) ≤ 2 by decide))

def pivot (R : Type) [CommRing R] (i j k : I) (s t : ℤ) :
    (I → R) →ₗ[R] (I → R) where
  toFun x a := if a = i then -x i + (s : R)*x j + (t : R)*x k else x a
  map_add' := by intros; funext a; simp only [Pi.add_apply]; split <;> ring
  map_smul' := by intros; funext a; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; split <;> ring

def pivotEquiv (R : Type) [CommRing R] (i j k : I) (s t : ℤ) (hj : j ≠ i) (hk : k ≠ i) :
    (I → R) ≃ₗ[R] (I → R) :=
  LinearEquiv.ofInvolutive (pivot R i j k s t) (by
    intro x
    funext a
    by_cases ha : a = i <;> simp [pivot,hj,hk,ha]
    ring)

def pivotFrame (b : Frame) (i j k : I) (s t : ℤ) (hj : j ≠ i) (hk : k ≠ i) : Frame where
  integral := (pivotEquiv ℤ i j k s t hj hk).symm.trans b.integral
  realMap := (pivotEquiv ℝ i j k s t hj hk).symm.trans b.realMap
  agree := by
    intro n
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,← b.agree]
    congr 1
    funext a
    change pivot ℝ i j k s t (liftZ n) a = (pivot ℤ i j k s t n a : ℝ)
    simp [pivot,liftZ,apply_ite Int.cast]

def Reduced (w : I → E) : Prop :=
  ∀ i j k : I, j ≠ i → k ≠ i → ∀ s t : ℤ,
    sq (w i) ≤ sq (-(w i) + (s:ℝ) • w j + (t:ℝ) • w k)

theorem reduced (v : I → Z) (b : Frame) (h : Δ (tri v) ≠ 0) (hb : MinimalRows v b) :
    Reduced (rows v b) := by
  intro i j k hj hk s t
  let d := pivotFrame b i j k s t hj hk
  have e (a : I) (ha : a ≠ i) : rows v d a = rows v b a := by
    funext l
    change pivot ℝ i j k s t (b.realMap.symm (tri v l)) a = _
    simp [pivot,ha,rows]
  have ei : rows v d i = -(rows v b i) + (s:ℝ) • rows v b j + (t:ℝ) • rows v b k := by
    funext l
    change pivot ℝ i j k s t (b.realMap.symm (tri v l)) i = _
    simp [pivot,rows]
  have m := hb d
  unfold energy at m
  have sub : ∏ a ∈ univ.erase i, sq (rows v d a) = ∏ a ∈ univ.erase i, sq (rows v b a) :=
    prod_congr rfl fun a ha => by rw [e a (mem_erase.mp ha).1]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun a => sq (rows v d a))
    (mem_univ i),sub,ei] at m
  exact le_of_mul_le_mul_right m (prod_pos fun a _ => rowPos v b h a)


theorem dpSymm (x y : E) : dp x y = dp y x := by unfold dp; ring

theorem pairCut (w : I → E) (h : Reduced w) (i j : I) (hne : i ≠ j) :
    2 * |dp (w i) (w j)| ≤ sq (w j) := by
  have h₁ := h i j j hne.symm hne.symm 1 0
  have h₂ := h i j j hne.symm hne.symm (-1) 0
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2),abs_le]
  norm_num [sq,dp] at h₁ h₂ ⊢
  constructor <;> linarith

theorem tripleCut (w : I → E) (h : Reduced w) (i j k : I) (hj : j ≠ i) (hk : k ≠ i)
    (hn : dp (w j) (w k) * dp (w k) (w i) * dp (w i) (w j) < 0) :
    2 * (|dp (w j) (w k)| + |dp (w k) (w i)| + |dp (w i) (w j)|) ≤ sq (w j) + sq (w k) := by
  let p := dp (w j) (w k)
  let q := dp (w k) (w i)
  let r := dp (w i) (w j)
  let a := sq (w j) + sq (w k)
  have h₁ : 2 * (-p + q + r) ≤ a := by
    have m := h i j k hj hk 1 1
    norm_num [p,q,r,a,sq,dp] at m ⊢
    linarith
  have h₂ : 2 * (p - q + r) ≤ a := by
    have m := h i j k hj hk 1 (-1)
    norm_num [p,q,r,a,sq,dp] at m ⊢
    linarith
  have h₃ : 2 * (p + q - r) ≤ a := by
    have m := h i j k hj hk (-1) 1
    norm_num [p,q,r,a,sq,dp] at m ⊢
    linarith
  have h₄ : 2 * (-p - q - r) ≤ a := by
    have m := h i j k hj hk (-1) (-1)
    norm_num [p,q,r,a,sq,dp] at m ⊢
    linarith
  change p*q*r < 0 at hn
  change 2 * (|p| + |q| + |r|) ≤ a
  rcases mul_neg_iff.mp hn with ⟨hpq,hr⟩ | ⟨hpq,hr⟩
  · rcases mul_pos_iff.mp hpq with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · rw [abs_of_pos hp,abs_of_pos hq,abs_of_neg hr]
      linarith
    · rw [abs_of_neg hp,abs_of_neg hq,abs_of_neg hr]
      linarith
  · rcases mul_neg_iff.mp hpq with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · rw [abs_of_pos hp,abs_of_neg hq,abs_of_pos hr]
      linarith
    · rw [abs_of_neg hp,abs_of_pos hq,abs_of_pos hr]
      linarith

theorem gramIdentity (w : I → E) :
    Δ w ^ 2 = sq (w 0) * sq (w 1) * sq (w 2) -
      sq (w 0) * dp (w 1) (w 2)^2 - sq (w 1) * dp (w 2) (w 0)^2 -
      sq (w 2) * dp (w 0) (w 1)^2 + 2 * dp (w 1) (w 2) * dp (w 2) (w 0) * dp (w 0) (w 1) := by
  simp only [Δ,Matrix.det_fin_three,Matrix.of_apply,sq,dp]
  ring

theorem crossBound (x y r : ℝ) (h : 2 * |r| ≤ x) (k : 2 * |r| ≤ y) :
    4 * r^2 ≤ x*y ∧ (6 * |r| ≤ x + y → 8*r^2 ≤ x*y) := by
  have hm := mul_le_mul h k (by positivity) (by linarith [abs_nonneg r])
  constructor
  · nlinarith [sq_abs r]
  · intro e
    have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)
    have t := mul_le_mul_of_nonneg_left e (abs_nonneg r)
    nlinarith [sq_abs r]

theorem gramArithmetic (a b c p q r : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (pb : 2*|p| ≤ b) (pc : 2*|p| ≤ c) (qc : 2*|q| ≤ c) (qa : 2*|q| ≤ a)
    (ra : 2*|r| ≤ a) (rb : 2*|r| ≤ b)
    (cutSum : p*q*r < 0 → 6*(|p|+|q|+|r|) ≤ 2*(a+b+c)) :
    a*b*c ≤ 8*(a*b*c - a*p^2 - b*q^2 - c*r^2 + 2*p*q*r) := by
  obtain ⟨hp,hp'⟩ := crossBound b c p pb pc
  obtain ⟨hq,hq'⟩ := crossBound c a q qc qa
  obtain ⟨hr,hr'⟩ := crossBound a b r ra rb
  have ep := mul_le_mul_of_nonneg_left hp ha.le
  have eq := mul_le_mul_of_nonneg_left hq hb.le
  have er := mul_le_mul_of_nonneg_left hr hc.le
  rcases le_or_gt 0 (p*q*r) with h | h
  · linarith [mul_pos (mul_pos ha hb) hc]
  have e := cutSum h
  have l := mul_le_mul (mul_le_mul pb qc (by positivity) hb.le) ra (by positivity) (by positivity)
  have x : -(p*q*r) ≤ |p| * |q| * |r| := by rw [← abs_mul,← abs_mul,abs_of_neg h]
  have alt : 6*|p| ≤ b+c ∨ 6*|q| ≤ c+a ∨ 6*|r| ≤ a+b := by by_contra! bad; linarith
  rcases alt with s|s|s
  · linarith [mul_le_mul_of_nonneg_left (hp' s) ha.le]
  · linarith [mul_le_mul_of_nonneg_left (hq' s) hb.le]
  · linarith [mul_le_mul_of_nonneg_left (hr' s) hc.le]

theorem gram (w : I → E) (h : Reduced w) (hs : ∀ i, 0 < sq (w i)) :
    sq (w 0) * sq (w 1) * sq (w 2) ≤ 8 * Δ w ^ 2 := by
  rw [gramIdentity]
  have rev (i j : I) (hne : i ≠ j) : 2*|dp (w i) (w j)| ≤ sq (w i) := by
    rw [dpSymm]
    exact pairCut w h j i hne.symm
  refine gramArithmetic _ _ _ _ _ _ (hs 0) (hs 1) (hs 2) (rev 1 2 (by decide))
    (pairCut w h 1 2 (by decide)) (rev 2 0 (by decide)) (pairCut w h 2 0 (by decide))
    (rev 0 1 (by decide)) (pairCut w h 0 1 (by decide)) ?_
  intro hn
  have x := tripleCut w h 0 1 2 (by decide) (by decide) hn
  have y := tripleCut w h 1 2 0 (by decide) (by decide) (by linarith)
  have z := tripleCut w h 2 0 1 (by decide) (by decide) (by linarith)
  linarith


def cp (x y : E) : E :=
  ![x 1*y 2 - x 2*y 1,x 2*y 0 - x 0*y 2,x 0*y 1 - x 1*y 0]

def cof (w : I → E) : I → E := ![cp (w 1) (w 2),cp (w 2) (w 0),cp (w 0) (w 1)]

theorem cofactor (w : I → E) (i j : I) :
    dp (cof w i) (w j) = if j = i then Δ w else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [dp,cof,cp,Δ,Matrix.det_fin_three] <;> ring

theorem taxNN (x : E) : 0 ≤ tax x := by unfold tax; positivity

theorem taxBound (x : E) : tax x ^ 2 ≤ 3 * sq x := by
  have e (a : ℝ) := sq_abs a
  unfold tax sq dp
  nlinarith [sq_nonneg (|x 0| - |x 1|),sq_nonneg (|x 1| - |x 2|),
    sq_nonneg (|x 2| - |x 0|),e (x 0),e (x 1),e (x 2)]

theorem cpBound (x y : E) : sq (cp x y) ≤ sq x * sq y := by
  have e : sq (cp x y) + dp x y ^ 2 = sq x * sq y := by
    simp [cp,sq,dp]
    ring
  linarith [sq_nonneg (dp x y)]

theorem minorBound (x y z : E) (d : ℝ) (h : sq x * sq y * sq z ≤ 8 * d^2) :
    tax x * tax (cp y z) ≤ 9 * |d| := by
  have k : 0 ≤ sq x := by unfold sq dp; nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have m := mul_le_mul (taxBound x)
    ((taxBound (cp y z)).trans (mul_le_mul_of_nonneg_left (cpBound y z) (by norm_num)))
    (sq_nonneg _) (by positivity)
  have q : (tax x * tax (cp y z))^2 ≤ (9 * |d|)^2 := by
    rw [mul_pow,mul_pow,sq_abs]
    linarith [sq_nonneg d]
  nlinarith [abs_nonneg d]

theorem allMinors (w : I → E) (h : Reduced w) (hs : ∀ i, 0 < sq (w i)) (i : I) :
    tax (w i) * tax (cof w i) ≤ 9 * |Δ w| := by
  have d := gram w h hs
  fin_cases i
  · exact minorBound (w 0) (w 1) (w 2) _ d
  · exact minorBound (w 1) (w 2) (w 0) _ (by linarith)
  · exact minorBound (w 2) (w 0) (w 1) _ (by linarith)

theorem taxTri (x y : E) : tax (x+y) ≤ tax x + tax y := by
  simp only [tax,Pi.add_apply]
  linarith [abs_add_le (x 0) (y 0),abs_add_le (x 1) (y 1),abs_add_le (x 2) (y 2)]

theorem taxScale (s : ℝ) (x : E) : tax (s • x) = |s| * tax x := by
  simp only [tax,Pi.smul_apply,smul_eq_mul,abs_mul]
  ring

def back (w : I → E) (n : E) : E := lin3 (fun i => n i / Δ w) (cof w)

theorem dpLinear (r : E) (w : I → E) (x : E) :
    dp (lin3 r w) x = r 0 * dp (w 0) x + r 1 * dp (w 1) x + r 2 * dp (w 2) x := by
  simp [lin3,dp]
  ring

theorem inverseRows (w : I → E) (n : E) (h : Δ w ≠ 0) (i : I) :
    dp (back w n) (w i) = n i := by
  rw [back,dpLinear,cofactor,cofactor,cofactor]
  fin_cases i <;> simp [div_mul_cancel₀ _ h]

theorem backSmall (w : I → E) (n : E) (h : Reduced w) (hs : ∀ i, 0 < sq (w i))
    (hn : ∀ i, |n i| ≤ tax (w i) / 27) : tax (back w n) ≤ 1 := by
  have d : 0 < |Δ w| := by
    have u := (mul_pos (mul_pos (hs 0) (hs 1)) (hs 2)).trans_le (gram w h hs)
    apply abs_pos.mpr
    intro he
    norm_num [he] at u
  have q (i : I) : tax ((n i / Δ w) • cof w i) ≤ 1/3 := by
    rw [taxScale,abs_div,div_mul_eq_mul_div,div_le_iff₀ d]
    have m := mul_le_mul_of_nonneg_right (hn i) (taxNN (cof w i))
    linarith [allMinors w h hs i]
  have s := taxTri ((n 0 / Δ w) • cof w 0) ((n 1 / Δ w) • cof w 1)
  exact (taxTri _ _).trans (by linarith [q 0,q 1,q 2])

theorem bodyConvex (K : Set E) (h : Body K) (x : I → E) (hx : ∀ i, x i ∈ K)
    (r : E) (hr : tax r ≤ 1) : lin3 r x ∈ K := by
  have z : (0 : E) ∈ K := by
    have e := h.2.1 (hx 0) (h.2.2.1 _ (hx 0)) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa using e
  let u' : I → E := fun i => if 0 ≤ r i then x i else -x i
  have hu (i : I) : u' i ∈ K := by
    unfold u'
    split
    · exact hx i
    · exact h.2.2.1 _ (hx i)
  have hs (i : I) : |r i| • u' i = r i • x i := by
    unfold u'
    split
    · rename_i hi
      rw [abs_of_nonneg hi]
    · rename_i hi
      rw [abs_of_neg (not_le.mp hi),neg_smul,smul_neg,neg_neg]
  let f : Fin 4 → ℝ := ![|r 0|,|r 1|,|r 2|,1-tax r]
  let g : Fin 4 → E := ![u' 0,u' 1,u' 2,0]
  have hf (i : Fin 4) (_ : i ∈ univ) : 0 ≤ f i := by
    fin_cases i <;> simp [f,sub_nonneg.mpr hr]
  have hg (i : Fin 4) (_ : i ∈ univ) : g i ∈ K := by
    fin_cases i <;> simp [g,hu,z]
  have he : ∑ i, f i = 1 := by simp [f,tax,Fin.sum_univ_succ]; ring
  have y := h.2.1.sum_mem hf he hg
  simpa [g,f,Fin.sum_univ_succ,hs,lin3,add_assoc] using y


theorem dpBound (r x : E) (hr : ∀ i, |r i| ≤ 1) : |dp r x| ≤ tax x := by
  have h (i : I) : |r i * x i| ≤ |x i| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hr i)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (h 0) (h 1))) (h 2))

theorem outerDirect (S : Finset Z) (v : I → Z) (hm : MaximalTriple S v) (b : Frame)
    (z : Z) (hz : z ∈ S) : b.integral.symm z ∈ box (widths v b) := by
  apply (memBox (widths v b) (fun i => le_trans (by norm_num : (0:ℝ) ≤ 9) (le_max_left _ _)) _).mpr
  intro i
  have he := rowEval v b (coords (tri v) (liftZ z)) i
  rw [solve _ _ hm.2.1,invAgree] at he
  change |liftZ (b.integral.symm z) i| ≤ max 9 (tax (rows v b i))
  rw [he]
  exact le_max_of_le_right (dpBound _ _ (hm.2.2 z hz))

def small (v : I → Z) (b : Frame) : E := fun i => tax (rows v b i) / 27

theorem innerDirect (K : Set E) (L : Chart) (S : Finset Z) (v : I → Z)
    (h : Body K) (pts : Points K L S) (hm : MaximalTriple S v) (b : Frame)
    (hb : MinimalRows v b) (n : Z) (hn : n ∈ box (small v b)) : b.integral n ∈ S := by
  let w := rows v b
  have red := reduced v b hm.2.1 hb
  have hs := rowPos v b hm.2.1
  have hd : Δ w ≠ 0 := by
    have e := (mul_pos (mul_pos (hs 0) (hs 1)) (hs 2)).trans_le (gram w red hs)
    intro he
    norm_num [he] at e
  have hl := (memBox (small v b) (fun i => div_nonneg (taxNN _) (by norm_num)) n).mp hn
  let r := back w (liftZ n)
  have hr : tax r ≤ 1 := backSmall w (liftZ n) red hs hl
  have e : liftZ (b.integral n) = lin3 r (tri v) := by
    apply b.realMap.symm.injective
    rw [← b.agree,LinearEquiv.symm_apply_apply]
    funext i
    rw [rowEval]
    exact (inverseRows w (liftZ n) hd i).symm
  rw [pts,e,mapLin]
  exact bodyConvex K h _ (fun i => (pts _).mp (hm.1 i)) _ hr

theorem widthCount (v : I → Z) (b : Frame) :
    weight (widths v b) ≤ 19683 * ((box (small v b)).card : ℝ) := by
  let t : E := fun i => ((side (small v b i)).card : ℝ)
  have above (i : I) : widths v b i ≤ 27 * t i := by
    obtain ⟨lo,one⟩ := sideBound (small v b i)
    change max 9 (tax (rows v b i)) ≤ 27 * ((side (small v b i)).card : ℝ)
    change tax (rows v b i) / 27 ≤ _ at lo
    exact max_le (by linarith) (by linarith)
  have bound := weightMono (widths v b) (fun i => 27 * t i)
    (fun i => le_trans (by norm_num : (0:ℝ) ≤ 9) (le_max_left _ _)) above
  rw [boxCount]
  refine bound.trans (le_of_eq ?_)
  change 27 * t 0 * (27 * t 1) * (27 * t 2) = 19683 * (t 0 * t 1 * t 2)
  ring

theorem simultaneous (K : Set E) (L : Chart) (S : Finset Z) (h : Body K)
    (pts : Points K L S) (hf : Full S) :
    ∃ v b, MaximalTriple S v ∧ MinimalRows v b ∧
      (∀ n ∈ box (small v b), b.integral n ∈ S) ∧
      weight (widths v b) ≤ 19683 * S.card ∧ Transfer L S b (widths v b) := by
  obtain ⟨v,hm⟩ := maximal S hf
  obtain ⟨b,hb,ho⟩ := sortedMinimum v
  have hi := innerDirect K L S v h pts hm b hb
  have hc := reverseCount b S _ hi
  have hw : weight (widths v b) ≤ 19683 * S.card :=
    (widthCount v b).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num))
  exact ⟨v,b,hm,hb,hi,hw,makeTransfer L S b _ ho (outerDirect S v hm b)
    (by linarith [Nat.cast_nonneg (α := ℝ) S.card])⟩

theorem fullTransfer : FullTarget := by
  intro K L S body pts hf
  obtain ⟨v,b,_,_,_,_,ht⟩ := simultaneous K L S body pts hf
  exact ⟨b,widths v b,ht⟩

end R09
