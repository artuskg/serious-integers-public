import Mathlib
/-! A chart L identifies the lattice with the integral points of R^3.
All changes of coordinates below preserve this integer lattice in both directions. -/
noncomputable section
namespace R09
open Finset
abbrev I := Fin 3
abbrev E := I → ℝ
abbrev Z := I → ℤ
abbrev Chart := E ≃ₗ[ℝ] E

def liftZ (z : Z) : E := fun i => z i
def u (i : I) : Z := Pi.single i 1
def unitVec (i : I) : E := liftZ (u i)
def Δ (v : I → E) : ℝ := (Matrix.of v).det

def Body (K : Set E) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧ (interior K).Nonempty

def Points (K : Set E) (L : Chart) (S : Finset Z) : Prop :=
  ∀ z, z ∈ S ↔ L (liftZ z) ∈ K

def Full (S : Finset Z) : Prop :=
  ∃ v : I → Z, (∀ i, v i ∈ S) ∧ Δ (fun i => liftZ (v i)) ≠ 0

structure Frame where
  integral : Z ≃ₗ[ℤ] Z
  realMap : Chart
  agree : ∀ n, realMap (liftZ n) = liftZ (integral n)

def axes (L : Chart) (b : Frame) (i : I) : E := L (b.realMap (unitVec i))

structure Gauge (K : Set E) (F : E → ℝ) : Prop where
  unit : ∀ x, F x ≤ 1 ↔ x ∈ K
  nonneg : ∀ x, 0 ≤ F x
  definite : ∀ x, x ≠ 0 → 0 < F x
  homogeneous : ∀ (r : ℝ) x, F (r • x) = |r| * F x
  triangle : ∀ x y, F (x + y) ≤ F x + F y

def Ordered (l : E) : Prop := 0 < l 0 ∧ l 0 ≤ l 1 ∧ l 1 ≤ l 2 ∧ l 2 ≤ 1

def Minima (L : Chart) (F : E → ℝ) (l : E) : Prop :=
  Ordered l ∧
  (∃ v : I → Z, LinearIndependent ℝ (fun i => L (liftZ (v i))) ∧
    ∀ i, F (L (liftZ (v i))) ≤ l i) ∧
  ∀ k : I, ∀ w : Fin (k.val + 1) → Z, LinearIndependent ℝ (fun i => L (liftZ (w i))) →
    ∃ j, l k ≤ F (L (liftZ (w j)))

def weight (x : E) := x 0 * x 1 * x 2
def cut (l : E) : E := fun i => 9 / l i

def BasisBound (L : Chart) (F : E → ℝ) (l : E) (b : Frame) : Prop :=
  F (axes L b 0) ≤ l 0 ∧ F (axes L b 1) ≤ l 1 ∧ F (axes L b 2) ≤ 3 / 2 * l 2

def VolumeBound (L : Chart) (F : E → ℝ) (l : E) (b : Frame) (vol : ℝ) : Prop :=
  0 < vol ∧
  (∀ y : I → E, |Δ y| ≤ 3 / 4 * vol * weight (fun i => F (y i))) ∧
  vol * weight l / 8 ≤ |Δ (axes L b)|

def Estimates (K : Set E) (L : Chart) : Prop :=
  ∃ (F : E → ℝ) (l : E) (b : Frame) (vol : ℝ),
    Gauge K F ∧ Minima L F l ∧ BasisBound L F l b ∧ VolumeBound L F l b vol

def side (r : ℝ) := Finset.Icc (-(⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ)
def box (A : E) : Finset Z := Fintype.piFinset fun i => side (A i)
def orderedBox (A : E) : Prop := A 1 ≤ A 0 ∧ A 2 ≤ A 1 ∧ 9 ≤ A 2

def dot (a z : Z) : ℤ := ∑ i, a i * z i
def primitive (a : Z) : Prop := a ≠ 0 ∧ ∀ d : ℤ, (∀ i, d ∣ a i) → IsUnit d
def sectionSize (S : Finset Z) (f : Z → Z) (a : Z) : ℕ :=
  (S.filter fun z => dot a (f z) = 0).card
def form (L : Chart) (b : Frame) (a : Z) : E →ₗ[ℝ] ℝ :=
  ∑ i, (a i : ℝ) • ((LinearMap.proj i : E →ₗ[ℝ] ℝ).comp
    (b.realMap.symm.toLinearMap.comp L.symm.toLinearMap))

def plane (L : Chart) (b : Frame) (a : Z) := LinearMap.ker (form L b a)
open scoped Classical in
def planeSize (L : Chart) (S : Finset Z) (b : Frame) (a : Z) : ℕ :=
  (S.filter fun z => L (liftZ z) ∈ plane L b a).card

def PlaneLaw (L : Chart) (S : Finset Z) (b : Frame) (a : Z) : Prop :=
  (∀ z, form L b a (L (liftZ z)) = (dot a (b.integral.symm z) : ℝ)) ∧
  (∀ z, L (liftZ z) ∈ plane L b a ↔ dot a (b.integral.symm z) = 0) ∧
  planeSize L S b a = sectionSize S b.integral.symm a ∧
  (a ≠ 0 → Module.finrank ℝ (plane L b a) = 2)

def Transfer (L : Chart) (S : Finset Z) (b : Frame) (A : E) : Prop :=
  orderedBox A ∧
  (∀ z, b.integral (b.integral.symm z) = z) ∧
  (∀ n, b.integral.symm (b.integral n) = n) ∧
  (∀ z ∈ S, b.integral.symm z ∈ box A) ∧
  weight A ≤ 729 * (81 / 2) * S.card ∧ weight A ≤ 30000 * S.card ∧
  (∀ a, PlaneLaw L S b a ∧ planeSize L S b a ≤ sectionSize (box A) id a)

def inner (L : Chart) (F : E → ℝ) (b : Frame) : E :=
  fun i => 1 / (3 * F (axes L b i))

def Bridge : Prop :=
  ∀ (K : Set E) (L : Chart) (S : Finset Z) (F : E → ℝ) (l : E) (b : Frame) (vol : ℝ),
    Points K L S → Gauge K F → Ordered l → BasisBound L F l b → VolumeBound L F l b vol →
    (∀ n ∈ box (inner L F b), b.integral n ∈ S) ∧
    weight (inner L F b) ≤ ((box (inner L F b)).card : ℝ) ∧
    (box (inner L F b)).card ≤ S.card ∧ Transfer L S b (cut l)

def Target : Prop :=
  ∀ (K : Set E) (L : Chart) (S : Finset Z), Body K → Points K L S → Full S →
    Estimates K L → ∃ b A, Transfer L S b A

def GeometricInput : Prop :=
  ∀ (K : Set E) (L : Chart) (S : Finset Z), Body K → Points K L S → Full S → Estimates K L

def FullTarget : Prop :=
  ∀ (K : Set E) (L : Chart) (S : Finset Z), Body K → Points K L S → Full S →
    ∃ b A, Transfer L S b A

def dStar (V : ℕ) : ℕ :=
  (Finset.Icc 1 ⌊350 * Real.sqrt V⌋₊).sup fun m => m.divisors.card

def NormalCover (A : E) (D : ℕ) (N : Finset Z) : Prop :=
  (∀ a ∈ N, primitive a) ∧ (∀ n ∈ box A, ∃ a ∈ N, dot a n = 0) ∧
  (N.card : ℝ) ≤ 216 * Real.sqrt (weight A) ∧
  (∑ a ∈ N, (sectionSize (box A) id a : ℝ)) ≤ 1100 * weight A * (D : ℝ)^3

def Incidence : Prop :=
  ∀ (A : E) (D : ℕ), orderedBox A →
    (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * Real.sqrt (weight A) → m.divisors.card ≤ D) →
    ∃ N, NormalCover A D N

def cost (x : ℝ) (D : ℕ) := Real.sqrt ((D : ℝ)^3) * Real.sqrt (x * Real.sqrt x)
def Result (L : Chart) (S : Finset Z) (b : Frame) (A : E) (N : Finset Z) : Prop :=
  Transfer L S b A ∧ NormalCover A (dStar S.card) N ∧
  2 * Real.sqrt (weight A) ≤ 350 * Real.sqrt S.card ∧
  (∀ z ∈ S, ∃ a ∈ N, L (liftZ z) ∈ plane L b a) ∧
  (∀ a ∈ N, Module.finrank ℝ (plane L b a) = 2 ∧
    planeSize L S b a ≤ sectionSize (box A) id a) ∧
  (N.card : ℝ) ≤ 40000 * Real.sqrt S.card ∧
  (∑ a ∈ N, (planeSize L S b a : ℝ)) ≤ 1100 * weight A * (dStar S.card : ℝ)^3 ∧
  (∑ a ∈ N, Real.sqrt (planeSize L S b a)) ≤ 488 * cost (weight A) (dStar S.card) ∧
  (∑ a ∈ N, Real.sqrt (planeSize L S b a)) ≤ 1200000 * cost S.card (dStar S.card)

def Conclusion : Prop :=
  Incidence → ∀ (K : Set E) (L : Chart) (S : Finset Z), Body K → Points K L S →
    Full S → Estimates K L → ∃ b A N, Result L S b A N

theorem sqrtScale (W V : ℝ) (hw : 0 ≤ W) (hv : 0 ≤ V) (h : W ≤ 30000 * V) :
    Real.sqrt W ≤ 175 * Real.sqrt V := by
  have e : (175 * Real.sqrt V)^2 = 30625 * V := by
    rw [mul_pow, Real.sq_sqrt hv]
    ring
  nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg V]

theorem costSq (x : ℝ) (D : ℕ) (hx : 0 ≤ x) :
    cost x D ^ 2 = (D : ℝ)^3 * (x * Real.sqrt x) := by
  unfold cost
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

theorem costTransfer (N : Finset Z) (f : Z → ℕ) (W V : ℝ) (D : ℕ)
    (hw : 0 ≤ W) (hv : 0 ≤ V) (h : W ≤ 30000 * V)
    (hc : (N.card : ℝ) ≤ 216 * Real.sqrt W)
    (hs : (∑ a ∈ N, (f a : ℝ)) ≤ 1100 * W * (D : ℝ)^3) :
    (∑ a ∈ N, Real.sqrt (f a)) ≤ 488 * cost W D ∧
    (∑ a ∈ N, Real.sqrt (f a)) ≤ 1200000 * cost V D := by
  have cu := Finset.sum_mul_sq_le_sq_mul_sq N (fun _ => (1 : ℝ)) (fun a => Real.sqrt (f a))
  simp only [one_mul, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), sum_const, nsmul_eq_mul,
    mul_one] at cu
  have key : (∑ a ∈ N, Real.sqrt (f a))^2 ≤ (488 * cost W D)^2 := by
    refine cu.trans ((mul_le_mul hc hs (by positivity) (by positivity)).trans ?_)
    rw [mul_pow, costSq _ _ hw]
    nlinarith [show 0 ≤ (D : ℝ)^3 * (W * Real.sqrt W) by positivity]
  have hn (x : ℝ) : 0 ≤ cost x D := by unfold cost; positivity
  have small : (∑ a ∈ N, Real.sqrt (f a)) ≤ 488 * cost W D := by
    nlinarith [hn W]
  refine ⟨small, small.trans ?_⟩
  have big : (488 * cost W D)^2 ≤ (1200000 * cost V D)^2 := by
    rw [mul_pow, mul_pow, costSq _ _ hw, costSq _ _ hv]
    have q := mul_le_mul h (sqrtScale W V hw hv h) (Real.sqrt_nonneg _) (by positivity)
    have r := mul_le_mul_of_nonneg_left q (show 0 ≤ (D : ℝ)^3 by positivity)
    nlinarith [show 0 ≤ (D : ℝ)^3 * (V * Real.sqrt V) by positivity]
  nlinarith [hn V]

theorem transferCover (L : Chart) (S : Finset Z) (b : Frame) (A : E) (N : Finset Z)
    (ht : Transfer L S b A) (hn : NormalCover A (dStar S.card) N) :
    Result L S b A N := by
  have ht0 := ht
  have hn0 := hn
  obtain ⟨⟨h1,h2,h3⟩,_,_,inside,_,bound,law⟩ := ht
  obtain ⟨prim,cov,cnt,inc⟩ := hn
  have hw : 0 ≤ weight A := by
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have sq := sqrtScale _ _ hw (Nat.cast_nonneg _) bound
  have sum : (∑ a ∈ N, (planeSize L S b a : ℝ)) ≤ 1100 * weight A * (dStar S.card : ℝ)^3 :=
    (sum_le_sum fun a _ => Nat.cast_le.mpr (law a).2).trans inc
  refine ⟨ht0, hn0, by linarith, ?_, ?_, by linarith [Real.sqrt_nonneg (S.card : ℝ)], sum,
    costTransfer N (planeSize L S b) _ _ _ hw (Nat.cast_nonneg _) bound cnt sum⟩
  · intro z hz
    obtain ⟨a,ha,he⟩ := cov _ (inside z hz)
    exact ⟨a,ha,((law a).1.2.1 z).mpr he⟩
  · intro a ha
    exact ⟨(law a).1.2.2.2 (prim a ha).1,(law a).2⟩

theorem consumer (produce : Target) : Conclusion := by
  intro inc K L S body pts full estimates
  obtain ⟨b,A,ht⟩ := produce K L S body pts full estimates
  have ht0 := ht
  obtain ⟨⟨h1,h2,h3⟩,_,_,_,_,bound,_⟩ := ht0
  have hw : 0 ≤ weight A := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have sq := sqrtScale _ _ hw (Nat.cast_nonneg _) bound
  obtain ⟨N,hn⟩ := inc A (dStar S.card) ht.1 (by
    intro m hm hi
    exact le_sup (f := fun n : ℕ => n.divisors.card)
      (mem_Icc.mpr ⟨hm,Nat.le_floor (by linarith : (m : ℝ) ≤ 350 * Real.sqrt S.card)⟩))
  exact ⟨b,A,N,transferCover _ _ _ _ _ ht hn⟩


theorem completeConsumer (produce : FullTarget) (inc : Incidence) (K : Set E)
    (L : Chart) (S : Finset Z) (body : Body K) (pts : Points K L S) (full : Full S) :
    ∃ b A N, Result L S b A N := by
  obtain ⟨b,A,ht⟩ := produce K L S body pts full
  have ht0 := ht
  obtain ⟨⟨h1,h2,h3⟩,_,_,_,_,bound,_⟩ := ht0
  have hw : 0 ≤ weight A := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have sq := sqrtScale _ _ hw (Nat.cast_nonneg _) bound
  obtain ⟨N,hn⟩ := inc A (dStar S.card) ht.1 (by
    intro m hm hi
    exact le_sup (f := fun n : ℕ => n.divisors.card)
      (mem_Icc.mpr ⟨hm,Nat.le_floor (by linarith : (m : ℝ) ≤ 350 * Real.sqrt S.card)⟩))
  exact ⟨b,A,N,transferCover _ _ _ _ _ ht hn⟩

theorem pullback (L : Chart) (b : Frame) (a z : Z) :
    form L b a (L (liftZ z)) = (dot a (b.integral.symm z) : ℝ) := by
  have inv : b.realMap.symm (liftZ z) = liftZ (b.integral.symm z) := by
    apply b.realMap.injective
    rw [LinearEquiv.apply_symm_apply,b.agree,LinearEquiv.apply_symm_apply]
  simp [form, LinearMap.sum_apply,inv,dot,liftZ]

theorem planeLaw (L : Chart) (S : Finset Z) (b : Frame) (a : Z) : PlaneLaw L S b a := by
  classical
  have h (z : Z) : L (liftZ z) ∈ plane L b a ↔ dot a (b.integral.symm z) = 0 := by
    rw [plane,LinearMap.mem_ker,pullback,Int.cast_eq_zero]
  refine ⟨pullback L b a,h,?_,?_⟩
  · unfold planeSize sectionSize
    congr 1
    ext z
    simp only [mem_filter,h]
  · intro ha
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h0
      exact ha (funext h0)
    have ne : form L b a ≠ 0 := by
      intro he
      have q := pullback L b a (b.integral (u i))
      rw [he,LinearMap.zero_apply,LinearEquiv.symm_apply_apply] at q
      simp [dot,u,Pi.single_apply] at q
      exact hi (by exact_mod_cast q.symm)
    have hr : LinearMap.range (form L b a) = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      obtain ⟨x,hx⟩ : ∃ x, form L b a x ≠ 0 := by
        by_contra! h0
        exact ne (LinearMap.ext h0)
      intro y
      exact ⟨(y / form L b a x) • x, by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]⟩
    have r := (form L b a).finrank_range_add_finrank_ker
    rw [hr] at r
    have hh : 1 + Module.finrank ℝ (LinearMap.ker (form L b a)) = 3 := by simpa [E, I] using r
    unfold plane
    omega

theorem primitivePlane (L : Chart) (S : Finset Z) (b : Frame) (a : Z) (ha : primitive a) :
    Module.finrank ℝ (plane L b a) = 2 ∧
      ∀ z, L (liftZ z) ∈ plane L b a ↔ dot a (b.integral.symm z) = 0 :=
  ⟨(planeLaw L S b a).2.2.2 ha.1,(planeLaw L S b a).2.1⟩

/- Closed controls. The unit cube meets all geometric premises simultaneously. -/
def stdL : Chart := LinearEquiv.refl ℝ E
def stdB : Frame := ⟨LinearEquiv.refl ℤ Z, stdL, fun _ => rfl⟩
def cube := Metric.closedBall (0 : E) 1
def grid : Finset Z := box (fun _ => 1)

theorem unitApply (i j : I) : unitVec i j = if j = i then 1 else 0 := by
  simp [unitVec,liftZ,u,Pi.single_apply]

theorem cubeBody : Body cube := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_,
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))⟩⟩
  intro x hx
  simpa [cube,Metric.mem_closedBall] using hx

theorem cubePoints : Points cube stdL grid := by
  intro z
  change z ∈ grid ↔ liftZ z ∈ Metric.closedBall (0 : E) 1
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  simp only [grid, box, Fintype.mem_piFinset, side, mem_Icc, Nat.floor_one, Nat.cast_one,
    liftZ,Real.norm_eq_abs,abs_le]
  exact forall_congr' fun i => by norm_cast

theorem gridUnit (i : I) : u i ∈ grid := by
  simp only [grid,box,Fintype.mem_piFinset,side,mem_Icc,Nat.floor_one,Nat.cast_one,u,Pi.single_apply]
  intro j
  split <;> norm_num

theorem fullGrid : Full grid := by
  refine ⟨u,gridUnit,?_⟩
  change Δ unitVec ≠ 0
  norm_num [Δ, Matrix.det_fin_three, unitApply]

theorem noShort (z : Z) (hz : liftZ z ≠ 0) : 1 ≤ ‖liftZ z‖ := by
  obtain ⟨i,hi⟩ : ∃ i, liftZ z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have hn : z i ≠ 0 := by exact_mod_cast (show (z i : ℝ) ≠ 0 from hi)
  apply le_trans _ (norm_le_pi_norm (liftZ z) i)
  rw [Real.norm_eq_abs]
  change 1 ≤ |(z i : ℝ)|
  exact_mod_cast (show 1 ≤ |z i| by have := abs_pos.mpr hn; omega)

theorem endpoint : Minima stdL (fun x => ‖x‖) (fun _ => 1) ∧ cut (fun _ => 1) 2 = 9 := by
  refine ⟨⟨by norm_num [Ordered],⟨u,?_,?_⟩,?_⟩, by norm_num [cut]⟩
  · have e : (fun i => stdL (liftZ (u i))) = ⇑(Pi.basisFun ℝ I) := by
      funext i j
      change unitVec i j = _
      simp [unitApply, Pi.basisFun_apply, Pi.single_apply]
    rw [e]
    exact (Pi.basisFun ℝ I).linearIndependent
  · intro i
    have h := (cubePoints _).mp (gridUnit i)
    simpa [cube, Metric.mem_closedBall] using h
  · intro k w hw
    exact ⟨0,noShort (w 0) (hw.ne_zero 0)⟩

theorem detCube (v : I → E) : |Δ v| ≤ 3 / 4 * 8 * weight (fun i => ‖v i‖) := by
  have h (i j k : I) : |v 0 i * v 1 j * v 2 k| ≤ ‖v 0‖ * ‖v 1‖ * ‖v 2‖ := by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (norm_le_pi_norm (v 0) i) (norm_le_pi_norm (v 1) j)
      (abs_nonneg _) (norm_nonneg _)) (norm_le_pi_norm (v 2) k) (abs_nonneg _) (by positivity)
  simp only [Δ,Matrix.det_fin_three,Matrix.of_apply,weight]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp (h 0 1 2)).1,(abs_le.mp (h 0 1 2)).2,
    (abs_le.mp (h 0 2 1)).1,(abs_le.mp (h 0 2 1)).2,(abs_le.mp (h 1 0 2)).1,
    (abs_le.mp (h 1 0 2)).2,(abs_le.mp (h 1 2 0)).1,(abs_le.mp (h 1 2 0)).2,
    (abs_le.mp (h 2 0 1)).1,(abs_le.mp (h 2 0 1)).2,(abs_le.mp (h 2 1 0)).1,
    (abs_le.mp (h 2 1 0)).2]

theorem legal : Body cube ∧ Points cube stdL grid ∧ Full grid ∧ Estimates cube stdL := by
  refine ⟨cubeBody,cubePoints,fullGrid,fun x => ‖x‖,fun _ => 1,stdB,8,
    ⟨?_,norm_nonneg,fun _ => norm_pos_iff.mpr,?_,norm_add_le⟩,endpoint.1,?_,
    ⟨by norm_num,detCube,?_⟩⟩
  · intro x
    simp [cube, Metric.mem_closedBall]
  · intro r x
    rw [norm_smul,Real.norm_eq_abs]
  · have h (i : I) : ‖axes stdL stdB i‖ ≤ 1 := by
      change ‖stdL (liftZ (u i))‖ ≤ 1
      simpa [cube,Metric.mem_closedBall] using (cubePoints _).mp (gridUnit i)
    exact ⟨h 0,h 1,(h 2).trans (by norm_num)⟩
  · change (8:ℝ) * (1 * 1 * 1) / 8 ≤ |Δ unitVec|
    norm_num [Δ,Matrix.det_fin_three,unitApply]

def thin : Set E := cube ∩ {x | |x 2| ≤ 1 / 2}
def flatGrid : Finset Z := grid.filter (fun z => z 2 = 0)

theorem thinBody : Body thin := by
  refine ⟨cubeBody.1.inter_right (isClosed_le (by fun_prop) continuous_const),
    cubeBody.2.1.inter ?_,?_,⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩⟩
  · intro x hx y hy a b ha hb hab
    change |x 2| ≤ 1 / 2 at hx
    change |y 2| ≤ 1 / 2 at hy
    change |a * x 2 + b * y 2| ≤ 1 / 2
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith
  · intro x hx
    exact ⟨cubeBody.2.2.1 _ hx.1,by simpa using (show |x 2| ≤ 1/2 from hx.2)⟩
  · apply Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith),
      (norm_le_pi_norm x 2).trans hx.le⟩

theorem rankTwo : Body thin ∧ Points thin stdL flatGrid ∧ u 0 ∈ flatGrid ∧
    u 1 ∈ flatGrid ∧ LinearIndependent ℝ ![unitVec 0, unitVec 1] ∧ ¬ Full flatGrid := by
  refine ⟨thinBody,?_,mem_filter.mpr ⟨gridUnit _,by simp [u]⟩,
    mem_filter.mpr ⟨gridUnit _,by simp [u]⟩,?_,?_⟩
  · intro z
    rw [flatGrid,mem_filter,cubePoints]
    apply and_congr_right
    intro _
    change z 2 = 0 ↔ |(z 2 : ℝ)| ≤ 1/2
    rw [abs_le]
    constructor
    · intro h
      norm_num [h]
    · intro h
      have a : (-1:ℤ) < z 2 := by exact_mod_cast (show (-1:ℝ) < z 2 by linarith)
      have b : z 2 < (1:ℤ) := by exact_mod_cast (show (z 2:ℝ) < 1 by linarith)
      omega
  · have li := (Pi.basisFun ℝ I).linearIndependent
    have e : ![unitVec 0, unitVec 1] = (Pi.basisFun ℝ I) ∘ (Fin.castSucc : Fin 2 → I) := by
      funext i j
      fin_cases i <;> simp [unitApply, Pi.basisFun_apply, Pi.single_apply]
    rw [e]
    exact li.comp _ (Fin.castSucc_injective _)
  · rintro ⟨v,h,hn⟩
    have e (i : I) : v i 2 = 0 := (mem_filter.mp (h i)).2
    exact hn (by simp [Δ,Matrix.det_fin_three,liftZ,e])

theorem fractional : side (1/3) = {0} ∧ box (fun _ => 1/3) = {0} := by
  have h : ⌊(1:ℝ)/3⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have g : side (1/3) = {0} := by unfold side; rw [h]; simp
  refine ⟨g,?_⟩
  ext z
  simp only [box,Fintype.mem_piFinset,g,mem_singleton]
  exact ⟨fun hz => funext hz,fun hz i => by rw [hz]; rfl⟩

theorem permutation :
    let l : E := ![1,1/4,1/2]
    let p : Equiv.Perm I := Equiv.swap 0 1 * Equiv.swap 1 2
    ¬ orderedBox (cut l) ∧ Ordered (l ∘ p) ∧ orderedBox (cut (l ∘ p)) ∧
    weight (cut (l ∘ p)) = weight (cut l) := by
  have e : ![(1:ℝ),1/4,1/2] ∘ (Equiv.swap (0:I) 1 * Equiv.swap 1 2 : Equiv.Perm I) =
      ![1/4,1/2,1] := by
    funext i
    fin_cases i <;> rfl
  dsimp only
  rw [e]
  norm_num [orderedBox,cut,Ordered,weight]

theorem translated : unitVec 0 ∈ Metric.closedBall (unitVec 0) 1 ∧
    -unitVec 0 ∉ Metric.closedBall (unitVec 0) 1 ∧ ¬ Body (Metric.closedBall (unitVec 0) 1) := by
  have h := Metric.mem_closedBall_self (x := unitVec 0) (by norm_num : (0:ℝ) ≤ 1)
  have m : -unitVec 0 ∉ Metric.closedBall (unitVec 0) 1 := by
    intro hm
    rw [Metric.mem_closedBall,dist_eq_norm] at hm
    have t := (norm_le_pi_norm (-unitVec 0 - unitVec 0) 0).trans hm
    norm_num [unitApply] at t
  exact ⟨h,m,fun hb => m (hb.2.2.1 _ h)⟩
end R09
