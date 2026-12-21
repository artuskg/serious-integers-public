import R27Sector66Places
import R27Sector66Targets
noncomputable section
namespace R27Sector66.Driver
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65
open R27Smooth62 R27Terminal63 R27Canonical64
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

def start : ℕ → ℕ
  | 0 => 0
  | n+1 => start n + n + 1

theorem startFormula (n : ℕ) : (start n:ℝ) = (1/2:ℝ) * n * (n+1) := by
  induction n with
  | zero => simp [start]
  | succ n h => rw [start]; push_cast; rw [h]; ring

theorem consecutive (n : ℕ) : ∃ i j : ℕ, j ≤ i ∧ n = start i + j := by
  have e : ∃ i : ℕ, n < start (i+1) := ⟨n,by rw [start]; omega⟩
  let i := Nat.find e
  have high : n < start (i+1) := Nat.find_spec e
  have low : start i ≤ n := by
    by_cases iz : i = 0
    · simp [iz,start]
    have h := Nat.find_min e (show i - 1 < i by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
    omega
  rw [start] at high
  exact ⟨i,n-start i,by omega,by omega⟩

theorem uncouple (i j k l : ℕ) (h : j ≤ i) (g : l ≤ k)
    (eq : start i+j = start k+l) : i = k ∧ j = l := by
  have mono : StrictMono start := strictMono_nat_of_lt_succ fun n => by rw [start]; omega
  have lt (a b c : ℕ) (le : b ≤ a) (z : a < c) : start a+b < start c :=
    lt_of_lt_of_le (show start a+b < start (a+1) by rw [start]; omega) (mono.monotone z)
  rcases lt_trichotomy i k with t|t|t
  · have := lt i j k h t
    omega
  · subst k
    exact ⟨rfl,Nat.add_left_cancel eq⟩
  have := lt k l i g t
  omega

abbrev angle : ℝ := Real.arctan 1

theorem coneIff (z : Plane) : z ∈ cone 0 angle ↔ 0 ≤ z.2 ∧ z.2 ≤ z.1 := by
  change ((z.1:ℝ),(z.2:ℝ)) ∈ PolynomialValues.Arithmetic.Deduction.AnySector.sector 0 angle ↔ _
  have pos : 0 < angle := Real.arctan_pos.mpr one_pos
  have hw : angle-0 ≤ Real.pi := by
    rw [angle,Real.arctan_one]
    linarith [Real.pi_pos]
  rw [short_arc pos hw]
  have a : 0 < 1 / Real.sqrt (1+(1:ℝ)^2) := by positivity
  simp only [angle,Real.sin_zero,Real.cos_zero,mul_one,mul_zero,sub_zero,
    Real.cos_arctan,Real.sin_arctan,sub_nonneg,mul_le_mul_iff_of_pos_right a]
  exact_mod_cast Iff.rfl

theorem wedgePoints (z : Plane) (hz : z ∈ cone 0 angle) :
    ∃ i j : ℕ, j ≤ i ∧ z = ((i:ℤ),(j:ℤ)) := by
  obtain ⟨h,k⟩ := (coneIff z).mp hz
  exact ⟨z.1.toNat,z.2.toNat,by omega,Prod.ext (by change z.1 = (z.1.toNat:ℤ); omega) (by change z.2 = (z.2.toNat:ℤ); omega)⟩

theorem evaluate (i j : ℕ) :
    Row27.value (liftRat Frozen.triangle) ((i:ℤ),(j:ℤ)) = ((start i + j : ℕ) : ℝ) := by
  rw [lifted_value,Nat.cast_add,startFormula]
  simp [Frozen.triangle,integerEvaluation,evaluation]

theorem arc : ArcPair 0 angle (liftRat Frozen.triangle) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,j,_,rfl⟩ := wedgePoints z hz
    exact ⟨start i+j,(evaluate i j).symm⟩
  · intro z hz w hw he
    obtain ⟨i,j,h,rfl⟩ := wedgePoints z hz
    obtain ⟨k,l,g,rfl⟩ := wedgePoints w hw
    have eq := (evaluate i j).symm.trans (he.trans (evaluate k l))
    obtain ⟨rfl,rfl⟩ := uncouple i j k l h g (Nat.cast_injective (R := ℝ) eq)
    rfl
  rintro _ ⟨n,rfl⟩
  obtain ⟨i,j,h,rfl⟩ := consecutive n
  exact ⟨((i:ℤ),(j:ℤ)),(coneIff _).mpr (by simpa),evaluate i j⟩

theorem degreeTwo : Frozen.triangle.totalDegree = 2 := by
  let x : R := MvPolynomial.X 0
  let c : R := MvPolynomial.C (1/2 : ℚ)
  have nx : x ≠ 0 := MvPolynomial.X_ne_zero _
  have nc : c ≠ 0 := by norm_num [c]
  have one : (x+1).totalDegree = 1 := by
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by simp [x])]
    simp [x]
  have xn : x+1 ≠ 0 := fun z => by simp [z] at one
  have eq : (c*x*(x+1)).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero nc nx) xn,
      MvPolynomial.totalDegree_mul_of_isDomain nc nx,one]
    simp [x,c]
  change (c*x*(x+1)+MvPolynomial.X 1).totalDegree = 2
  rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by rw [eq]; simp),eq]

theorem generate : Generates (MvPolynomial.X 0) Frozen.triangle 1 := by
  intro i
  fin_cases i
  · exact ⟨Polynomial.C Polynomial.X,by simp⟩
  refine ⟨Polynomial.X - Polynomial.C
    (Polynomial.C (1/2 : ℚ) * Polynomial.X * (Polynomial.X + 1)),?_⟩
  simp [Frozen.triangle]

theorem legal : Frozen.Legal :=
  ⟨Real.arctan_pos.mpr one_pos,(coneIff _).mpr (by norm_num),(coneIff _).mpr (by norm_num),
    degreeTwo,generate,arc⟩

def sumSq : R := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

def ray (a : L) : A := MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1

theorem genuineSwap :
    ∃ a : L, a^2 = -1 ∧ ¬Associated (ray a) (ray (-a)) ∧
      extend L sumSq = ray a * ray (-a) ∧
      (∀ σ : L ≃ₐ[ℚ] L, (act σ (ray a) = ray a ∧ act σ (ray (-a)) = ray (-a)) ∨
        (act σ (ray a) = ray (-a) ∧ act σ (ray (-a)) = ray a)) ∧
      (∃ σ : L ≃ₐ[ℚ] L, act σ (ray a) = ray (-a)) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1:L) (by decide : 0 < 2)
  have ne : a ≠ -a := by
    intro e
    have z : a = 0 := by linear_combination e/2
    simp [z] at ha
  have sep : ¬Associated (ray a) (ray (-a)) := by
    intro h
    have eq := normalizedEq (x := ![(1:L),0]) h (by simp [ray]) (by simp [ray])
    have u := congrArg (MvPolynomial.eval ![(0:L),1]) eq
    exact ne (by simpa [ray] using u)
  have sign (σ : L ≃ₐ[ℚ] L) : σ a = a ∨ σ a = -a :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,ha,map_neg,map_one])
  have mapRay (σ : L ≃ₐ[ℚ] L) (b : L) : act σ (ray b) = ray (σ b) := by
    simp [ray,act]
  have ex : ∃ σ : L ≃ₐ[ℚ] L, σ a ≠ a := by
    by_contra! all
    obtain ⟨c,hc⟩ := (IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed a).mpr all))
    have eq : c^2 = (-1:ℚ) := (algebraMap ℚ L).injective (by rw [map_pow,hc,ha,map_neg,map_one])
    nlinarith [sq_nonneg c]
  refine ⟨a,ha,sep,?_,?_,?_⟩
  · have e : (MvPolynomial.C a : A)^2 = -1 := by rw [← map_pow,ha,map_neg,map_one]
    simp only [sumSq,extend,map_add,map_pow,MvPolynomial.map_X,ray,map_neg]
    linear_combination (MvPolynomial.X (1 : Fin 2))^2 * e
  · intro σ
    rw [mapRay,mapRay,map_neg]
    rcases sign σ with s|s
    · exact Or.inl (by rw [s]; simp)
    exact Or.inr (by rw [s,neg_neg]; simp)
  obtain ⟨σ,h⟩ := ex
  exact ⟨σ,by rw [mapRay,(sign σ).resolve_left h]⟩

theorem near : Frozen.Near := by
  obtain ⟨a,_,sep,e,both,swap⟩ := genuineSwap
  have ex : Exchange sumSq 1 := by
    refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,0,1,ray a,ray (-a),
      one_ne_zero,?_,fun e => sep (e ▸ Associated.refl _),both,swap⟩
    simpa using e
  exact ⟨ex,fun _ _ _ h => sectorExchange h ex⟩

section Cubic
open LaurentPolynomial

/-- A genuine multiplicative generic fibre, including a repeated component.
The distinguished exponent is the first coordinate. -/
def cubic : R := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1
abbrev t0 : Kt := algebraMap (Polynomial L) Kt Polynomial.X
abbrev coeffMap : L →+* Kt := (algebraMap (Polynomial L) Kt).comp Polynomial.C
def toLP : A →+* LP :=
  MvPolynomial.eval₂Hom (C.comp coeffMap) ![T 1,C t0 * T (-2)]

theorem xImage : toLP (MvPolynomial.X 0) = T 1 := by
  rw [toLP,MvPolynomial.eval₂Hom_X']; rfl

theorem yImage : toLP (MvPolynomial.X 1) = C t0 * T (-2) := by
  rw [toLP,MvPolynomial.eval₂Hom_X']; rfl

theorem parameter (p : Polynomial L) :
    toLP (pol cubic p) = C (algebraMap (Polynomial L) Kt p) := by
  have base : toLP (extend L cubic) = C t0 := by
    simp only [cubic,extend,map_mul,map_pow,MvPolynomial.map_X,xImage,yImage]
    rw [pow_two,mul_left_comm,← T_add,← T_add,show (1:ℤ)+1 + -2 = 0 by decide,T_zero,mul_one]
  have eq : toLP.comp (pol cubic) = C.comp (algebraMap (Polynomial L) Kt) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [pol,toLP,coeffMap]
    simp [pol,base,t0]
  exact DFunLike.congr_fun eq p

theorem planeInj : Function.Injective toLP := by
  let j := algebraMap A (FractionRing A)
  have inj : Function.Injective j := IsFractionRing.injective _ _
  let r := j.comp (pol cubic)
  have ok : nonZeroDivisors (Polynomial L) ≤ Submonoid.comap r
      (nonZeroDivisors (FractionRing A)) := by
    intro q hq
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    apply (map_ne_zero_iff j inj).mpr
    intro e
    change pol cubic q = 0 at e
    have h := parameter q
    rw [e,map_zero] at h
    exact ((isUnit_iff_ne_zero.mpr
      (RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hq))).map C).ne_zero h.symm
  let b := RatFunc.liftRingHom r ok
  let x := Units.mk0 (j (MvPolynomial.X 0))
    ((map_ne_zero_iff j inj).mpr (MvPolynomial.X_ne_zero _))
  let ev := LaurentPolynomial.eval₂ b x
  have t : b t0 = (x.val)^2 * j (MvPolynomial.X 1) := by
    rw [show b t0 = r Polynomial.X from RatFunc.liftRingHom_algebraMap r ok _]
    simp [r,pol,extend,cubic,x]
  have back : ev.comp toLP = j := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ev (toLP _) = _
      rw [toLP,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
      change LaurentPolynomial.eval₂ b x (C _) = _
      rw [eval₂_C]
      change RatFunc.liftRingHom r ok (algebraMap (Polynomial L) Kt (Polynomial.C a)) = _
      rw [RatFunc.liftRingHom_algebraMap]
      simp [r,pol]
    intro i
    rw [RingHom.comp_apply]
    fin_cases i
    · change ev (toLP (MvPolynomial.X 0)) = _
      rw [xImage]
      exact (eval₂_T_n b x 1).trans (pow_one _)
    change ev (toLP (MvPolynomial.X 1)) = _
    rw [yImage,map_mul]
    change LaurentPolynomial.eval₂ b x (C t0) * LaurentPolynomial.eval₂ b x (T (-↑(2:ℕ))) = _
    rw [eval₂_C,t,eval₂_T_neg_n,mul_right_comm,← mul_pow,Units.mul_inv,one_pow,one_mul]
    rfl
  exact fun _ _ h => inj (by rw [← back]; exact congrArg ev h)

theorem planeClear (w : LP) :
    ∃ (P : A) (q : Polynomial L), q ≠ 0 ∧ toLP P = w * toLP (pol cubic q) := by
  induction w using LaurentPolynomial.induction_on with
  | h_C a =>
    refine ⟨pol cubic a.num,a.denom,a.denom_ne_zero,?_⟩
    rw [parameter,parameter,← map_mul]
    exact congrArg C ((div_eq_iff (RatFunc.algebraMap_ne_zero a.denom_ne_zero)).mp a.num_div_denom)
  | h_add h k =>
    obtain ⟨P,p,hp,e⟩ := h
    obtain ⟨Q,q,hq,g⟩ := k
    refine ⟨P * pol cubic q + Q * pol cubic p,p*q,mul_ne_zero hp hq,?_⟩
    rw [map_add,map_mul,map_mul,e,g,map_mul,map_mul]
    ring
  | h_C_mul_T n a h =>
    obtain ⟨P,p,hp,e⟩ := h
    exact ⟨P * MvPolynomial.X 0,p,hp,by rw [map_mul,xImage,e,T_add]; ring⟩
  | h_C_mul_T_Z n a h =>
    obtain ⟨P,p,hp,e⟩ := h
    have inv : toLP (MvPolynomial.X 0 * MvPolynomial.X 1) =
        T (-1) * toLP (pol cubic Polynomial.X) := by
      rw [map_mul,xImage,yImage,mul_left_comm,← T_add,parameter,mul_comm]
      rfl
    refine ⟨P * (MvPolynomial.X 0 * MvPolynomial.X 1),p*Polynomial.X,
      mul_ne_zero hp Polynomial.X_ne_zero,?_⟩
    rw [map_mul,inv,e,map_mul,map_mul,T_sub]
    ring

def cubicChart : LaurentChart cubic := ⟨toLP,planeInj,parameter,planeClear⟩

theorem cubicTest : cubic.totalDegree = 3 ∧ Multiplicative cubic ∧ Vertical cubic ∧
    ∀ s t : ℝ, s < t → ¬ArcPair s t (liftRat cubic) := by
  have nx (i : Fin 2) : (MvPolynomial.X i : R) ≠ 0 := MvPolynomial.X_ne_zero _
  have eq : cubic.totalDegree = 3 := by
    rw [cubic,MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ (nx 0)) (nx 1),
      pow_two,MvPolynomial.totalDegree_mul_of_isDomain (nx 0) (nx 0)]
    simp
  have g := genericOfChart cubicChart
  refine ⟨eq,g,verticalOfGeneric g,fun s t hs arc => ?_⟩
  have pr : Prime cubic := by simpa using primeLevel hs arc 0
  rcases pr.irreducible.isUnit_or_isUnit (show cubic = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 from rfl) with a|a
  · have v := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp
      ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp a)).2
    simp at v
  have v := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp a).2
  simp at v
end Cubic

theorem consumeFrozen (goal : Frozen.Goal) (tv : TVSpec) (tails : Tails)
    (planes : R27Smooth62.PlaneWork target (planeT further (endGoal tails))) :
    PolynomialValues.Statement :=
  R27Sector65.application tv tails (goal tails) planes

theorem targetFrom (work : ∀ tails : Tails, Geometry tails) : Frozen.Goal :=
  fun tails => reduce tails (work tails)

theorem finalApplication (tv : TVSpec) (tails : Tails) (work : Geometry tails)
    (planes : R27Smooth62.PlaneWork target (planeT further (endGoal tails))) :
    PolynomialValues.Statement :=
  R27Sector66.application tv tails work planes
theorem strongest (tv : TVSpec) (tails : Tails) (work : Frontier tails)
    (planes : R27Smooth62.PlaneWork target (planeT further (endGoal tails))) :
    PolynomialValues.Statement :=
  R27Sector66.applyFrontier tv tails work planes

end R27Sector66.Driver
