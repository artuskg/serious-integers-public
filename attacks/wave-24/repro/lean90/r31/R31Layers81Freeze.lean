import R31Pivots76Apply

/-!
Signed interface 81-R31-LAYERS. The sole project import is R31Pivots76Apply.
The rival on these same inputs is its noHorizontalCollision (only one Y-term),
or the general necessary test requiring a separate exclusion of Collision.
Even after the latter, one collision does not show failure of Pivots.
The controls below live in the scalar component. They assert no reachable request.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Layers81
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69 R31Seven70
open R31Repair67 (Sq)
open R31Supply72.Apply (Pivots)
open R31Newton67 (Lat axis chi)
open R31Pivots76 (Collision Simple AllCollide PresentedCusp IsSeed)
open scoped Classical
variable {K k : Type} [Field K] [Field k] {α : K} {q : Request} {σ : K →+* ℂ}

structure Sparse (K : Type) [Field K] where
  r : ℕ
  pos : 0 < r
  e : Fin r → ℕ
  c : Fin r → K
  inj : Function.Injective e
  nz : ∀ i, c i ≠ 0

namespace Sparse
variable (U : Sparse K)
def poly : Polynomial K := ∑ i, Polynomial.C (U.c i) * Polynomial.X ^ U.e i
def atX (φ : K →+* k) (t : k) := ∑ i, φ (U.c i) * t ^ U.e i
def logD (φ : K →+* k) (t : k) := ∑ i, (U.e i : k) * (φ (U.c i) * t ^ U.e i)
def sep (V : Sparse K) : Prop :=
  ∀ (L : Type) [Field L] (φ : K →+* L) (t : L), t ≠ 0 → U.atX φ t = 0 → V.atX φ t ≠ 0
def start : Fin U.r := ⟨0,U.pos⟩
end Sparse

structure Layers (K : Type) [Field K] where
  a : K
  b : K
  n : ℕ
  ha : a ≠ 0
  hb : b ≠ 0
  hn : 0 < n
  u : Sparse K
  v : Sparse K

def Bezout (P Q : Polynomial K) : Prop :=
  ∃ (A B : Polynomial K) (r : ℕ), A * P + B * Q = Polynomial.X ^ r

namespace Layers
variable (D : Layers K)
abbrev I := Fin (1 + (D.u.r + D.v.r))
def pack : (Fin 1 ⊕ (Fin D.u.r ⊕ Fin D.v.r)) ≃ D.I :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
def ig : D.I := D.pack (.inl 0)
def iu (i : Fin D.u.r) : D.I := D.pack (.inr (.inl i))
def iv (i : Fin D.v.r) : D.I := D.pack (.inr (.inr i))
def G (i : D.I) : Lat 3 :=
  Sum.elim (fun _ => axis 2) (Sum.elim
    (fun j => (D.u.e j : ℤ) • axis 0)
    (fun j => (D.v.e j : ℤ) • axis 0 + (D.n : ℤ) • axis 1)) (D.pack.symm i)
def coef (i : D.I) : K :=
  Sum.elim (fun _ => D.a) (Sum.elim D.u.c D.v.c) (D.pack.symm i)

@[simp] theorem Gg : D.G D.ig = axis 2 := by simp [G,ig]
@[simp] theorem Gu (i) : D.G (D.iu i) = (D.u.e i : ℤ) • axis 0 := by simp [G,iu]
@[simp] theorem Gv (i) : D.G (D.iv i) =
    (D.v.e i : ℤ) • axis 0 + (D.n : ℤ) • axis 1 := by simp [G,iv]
@[simp] theorem cg : D.coef D.ig = D.a := by simp [coef,ig]
@[simp] theorem cu (i) : D.coef (D.iu i) = D.u.c i := by simp [coef,iu]
@[simp] theorem cv (i) : D.coef (D.iv i) = D.v.c i := by simp [coef,iv]

theorem casesI {P : D.I → Prop} (g : P D.ig) (u : ∀ i, P (D.iu i))
    (v : ∀ i, P (D.iv i)) (l : D.I) : P l := by
  obtain ⟨i,rfl⟩ := D.pack.surjective l
  rcases i with i | (i | i)
  · rw [Subsingleton.elim i 0]
    exact g
  · exact u i
  · exact v i

theorem splitSum {M : Type} [AddCommMonoid M] (f : D.I → M) :
    ∑ i, f i = f D.ig + ((∑ i, f (D.iu i)) + ∑ i, f (D.iv i)) := by
  rw [← Equiv.sum_comp D.pack f, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
  rfl

/-- Literal dx 0 b at index 0 is X 0 - C b. Original rows must therefore be
composed with X + C b when expressed in the translated variable. -/
def graph : RingP K :=
  C D.a * X 2 + (∑ i, C (D.u.c i) * (X 0 - C D.b) ^ D.u.e i) +
    X 1 ^ D.n * ∑ i, C (D.v.c i) * (X 0 - C D.b) ^ D.v.e i

def AwayZero : Prop :=
  D.u.atX (RingHom.id K) (-D.b) * D.v.atX (RingHom.id K) (-D.b) ≠ 0
def Tests : Prop :=
  D.AwayZero ∧ Simple D.u.e D.u.c ∧ Simple D.v.e D.v.c ∧ D.u.sep D.v
def Certificate : Prop :=
  D.AwayZero ∧ Bezout D.u.poly (Polynomial.X * Polynomial.derivative D.u.poly) ∧
  Bezout D.v.poly (Polynomial.X * Polynomial.derivative D.v.poly) ∧ Bezout D.u.poly D.v.poly
def Encoding : Prop :=
  (∀ i, D.coef i ≠ 0) ∧ (∀ i, 0 ≤ D.G i) ∧
  D.graph = R31Roots72.form 0 D.b D.G D.coef
end Layers

def originalGraph (a : K) (n : ℕ) (P Q : Polynomial K) : RingP K :=
  C a * X 2 + Polynomial.eval₂RingHom C (X 0) P + X 1 ^ n * Polynomial.eval₂RingHom C (X 0) Q

def OriginalTarget : Prop :=
  ∀ {L : Type} [Field L] [CharZero L] (a b : L) (n : ℕ) (P Q : Polynomial L),
    a ≠ 0 → b ≠ 0 → 0 < n → P.eval 0 ≠ 0 → Q.eval 0 ≠ 0 →
    IsCoprime P Q → Squarefree P → Squarefree Q →
    ∃ D : Layers L, D.a = a ∧ D.b = b ∧ D.n = n ∧
      D.u.poly = P.comp (Polynomial.X + Polynomial.C b) ∧
      D.v.poly = Q.comp (Polynomial.X + Polynomial.C b) ∧
      D.graph = originalGraph a n P Q ∧ D.Certificate

def ScalarTarget : Prop :=
  ∀ {L : Type} [Field L] [CharZero L] (D : Layers L),
    D.Encoding ∧ ((¬ Collision 0 D.G D.coef D.b) ↔ D.Tests) ∧ (D.Certificate → D.Tests)
def Target : Prop := ScalarTarget ∧ OriginalTarget

def Presented (α : K) (q : Request) : Prop :=
  ∃ D : Layers K, readP α (graphP q) = D.graph ∧ D.Tests

def Remaining : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → readP o.α (ask a).2.2.2.1.1 ≠ 0 →
    (∀ c, readP o.α (graphP (ask a)) = cuspPoly o.K c → Prepared o.α (ask a) c →
      ¬ IsSeed a → ¬ PresentedCusp o.α (ask a) c →
      Pivots o.α (ask a) (pointRows o.K (ask a) c)) ∧
    ((∀ c, readP o.α (graphP (ask a)) ≠ cuspPoly o.K c) → AllCollide o.α (ask a) →
      ¬ Presented o.α (ask a) → Pivots o.α (ask a) [1])


/-- Independent literal types for replay. In particular the genuine inequality
and the common observation field are present at the width consumer. -/
def PivotContract : Prop :=
  ∀ {L : Type} [Field L] {β : L} {u : Request} {τ : L →+* ℂ}, Target → ∀ [CharZero L],
    Isolates (fieldQ u) (τ β) → dimQ u = 3 → Fits (dimQ u) (graphP u) →
    Presented β u → Pivots β u [1]

def WidthContract : Prop :=
  ∀ {L : Type} [Field L] {β : L} {u : Request} {τ : L →+* ℂ}, Target → ∀ [NumberField L],
    InputData τ β u → dimQ u = 3 → (∀ c, readP β (graphP u) ≠ cuspPoly L c) →
    Presented β u →
    Pivots β u [1] ∧ R31Incidence71.Supply β u [1] ∧ Incidence β u [1] ∧ Widths β u

def AdapterContract : Prop := Target → (Remaining ↔ R31Pivots76.Apply.Remaining)
def RequestContract : Prop :=
  ∀ {L : Type} [Field L] {β : L} {u : Request} {τ : L →+* ℂ} [NumberField L],
    InputData τ β u → dimQ u = 3 → (∀ c, readP β (graphP u) ≠ cuspPoly L c) →
    Presented β u →
    Pivots β u [1] ∧ R31Incidence71.Supply β u [1] ∧ Incidence β u [1] ∧ Widths β u
def OriginalRequestContract : Prop :=
  ∀ {L : Type} [Field L] {β : L} {u : Request} {τ : L →+* ℂ} [NumberField L],
    InputData τ β u → dimQ u = 3 → (∀ c, readP β (graphP u) ≠ cuspPoly L c) →
    ∀ (a b : L) (n : ℕ) (P Q : Polynomial L),
    a ≠ 0 → b ≠ 0 → 0 < n → P.eval 0 ≠ 0 → Q.eval 0 ≠ 0 →
    IsCoprime P Q → Squarefree P → Squarefree Q → readP β (graphP u) = originalGraph a n P Q →
    Pivots β u [1] ∧ R31Incidence71.Supply β u [1] ∧ Incidence β u [1] ∧ Widths β u
def RemainingContract : Prop := Remaining ↔ R31Pivots76.Apply.Remaining
def GlobalContract : Prop := Remaining ↔ Guarded @Pivots
def EndpointContract : Prop :=
  R31Image68.OnRoots @R31Roots72.Apply.Remaining → R31Children72.Residual →
    Remaining → R31Frames72.Construction → solveSpec → R31Pivots76.Apply.Endpoint

namespace Freeze
theorem pivot (answer : Target) [CharZero K] (hc : Isolates (fieldQ q) (σ α))
    (hd : dimQ q = 3) (fit : Fits (dimQ q) (graphP q)) (data : Presented α q) :
    Pivots α q [1] := by
  obtain ⟨D,eq,ok⟩ := data
  obtain ⟨⟨nz,nn,hform⟩,iff,_⟩ := answer.1 D
  by_contra no
  exact iff.mpr ok (R31Pivots76.necessary hc fit no 3 hd 0 D.b D.hb _ D.ig D.G D.coef
    nz nn (eq.trans hform))

theorem consumer (answer : Target) [NumberField K] (hi : InputData σ α q)
    (hd : dimQ q = 3) (miss : ∀ c, readP α (graphP q) ≠ cuspPoly K c)
    (data : Presented α q) :
    Pivots α q [1] ∧ R31Incidence71.Supply α q [1] ∧ Incidence α q [1] ∧ Widths α q := by
  have h := pivot answer hi.isolated hd hi.boundedGraph data
  exact ⟨h,R31Pivots76.Apply.singleWidths hi hd miss h⟩

theorem adapter (answer : Target) : Remaining ↔ R31Pivots76.Apply.Remaining := by
  constructor
  · intro h f a aw st req bad hd ns nb o act nz
    let := o.fld
    let := o.nf
    obtain ⟨first,other⟩ := h f a aw st req bad hd ns nb act nz
    refine ⟨first,fun miss hit => ?_⟩
    by_cases data : Presented o.α (ask a)
    · exact (consumer answer o.input hd miss data).1
    exact other miss hit data
  intro h f a aw st req bad hd ns nb o act nz
  let := o.fld
  obtain ⟨first,other⟩ := h f a aw st req bad hd ns nb act nz
  exact ⟨first,fun miss hit _ => other miss hit⟩

/- Rational component controls. The next rows are in increasing degree order. -/
abbrev lin (c : ℚ) (hc : c ≠ 0) : Sparse ℚ :=
  ⟨2,by decide,Fin.val,![c,1],Fin.val_injective,by intro i; fin_cases i <;> simp [hc]⟩
abbrev quad (c d : ℚ) (hc : c ≠ 0) (hd : d ≠ 0) : Sparse ℚ :=
  ⟨3,by decide,Fin.val,![c,d,1],Fin.val_injective,by intro i; fin_cases i <;> simp [hc,hd]⟩
abbrev sample (U V : Sparse ℚ) : Layers ℚ := ⟨1,1,1,one_ne_zero,one_ne_zero,by decide,U,V⟩
abbrev good : Layers ℚ := sample (lin 2 (by norm_num)) (quad 3 2 (by norm_num) (by norm_num))
abbrev shared : Layers ℚ := sample (lin 2 (by norm_num)) (lin 2 (by norm_num))
abbrev omitted : Layers ℚ := sample (lin 1 one_ne_zero) (lin 2 (by norm_num))
abbrev doubleRoot : Layers ℚ :=
  sample (quad 4 4 (by norm_num) (by norm_num)) (lin 3 (by norm_num))

theorem encoded :
    good.a = 1 ∧ good.b = 1 ∧ good.n = 1 ∧ good.u.r = 2 ∧ good.v.r = 3 ∧
    good.G good.ig = axis 2 ∧ good.coef good.ig = 1 ∧
    (∀ i : Fin 2, good.G (good.iu i) = (i.val : ℤ) • axis 0 ∧
      good.coef (good.iu i) = ![2,1] i) ∧
    (∀ i : Fin 3, good.G (good.iv i) = (i.val : ℤ) • axis 0 + axis 1 ∧
      good.coef (good.iv i) = ![3,2,1] i) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,good.Gg,good.cg,fun i => ⟨good.Gu i,good.cu i⟩,fun i => ?_⟩
  exact ⟨(good.Gv i).trans (by change (i.val : ℤ) • axis (0 : Fin 3) + (1:ℤ) • axis 1 = _; rw [one_smul]),good.cv i⟩


theorem goodEncoding : good.Encoding := by
  constructor
  · refine good.casesI ?_ ?_ ?_
    · rw [good.cg]; exact good.ha
    · intro i; rw [good.cu]; exact good.u.nz i
    · intro i; rw [good.cv]; exact good.v.nz i
  constructor
  · refine good.casesI ?_ ?_ ?_
    · rw [good.Gg]; exact R31Roots72.axisNN _
    · intro i; rw [good.Gu]; exact smul_nonneg (Int.natCast_nonneg _) (R31Roots72.axisNN _)
    · intro i
      rw [good.Gv]
      exact add_nonneg (smul_nonneg (Int.natCast_nonneg _) (R31Roots72.axisNN _))
        (smul_nonneg (Int.natCast_nonneg _) (R31Roots72.axisNN _))
  rw [R31Roots72.form,good.splitSum]
  simp only [Layers.Gg,Layers.Gu,Layers.Gv,Layers.cg,Layers.cu,Layers.cv,Layers.graph]
  norm_num [good,sample,lin,quad,Fin.sum_univ_two,Fin.sum_univ_three,R31Newton67.mono,R31Newton67.down,
    Fin.prod_univ_succ,axis,Pi.single_apply,Finset.mul_sum,R31Roots72.dx]
  ring

attribute [local simp] good lin quad sample shared omitted doubleRoot Fin.sum_univ_two Fin.sum_univ_three
  Sparse.atX Sparse.logD Sparse.poly Layers.AwayZero

theorem goodPolys :
    good.u.poly = Polynomial.X + 2 ∧
    good.v.poly = Polynomial.X^2 + 2 * Polynomial.X + 3 := by
  constructor <;> simp [Polynomial.C_ofNat] <;> ring

theorem scaled (m : ℕ) (h : m ≠ 0) :
    Polynomial.C ((m : ℚ)⁻¹) * (m : Polynomial ℚ) = 1 := by
  rw [← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ) m, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h), map_one]

theorem legal : good.Certificate := by
  refine ⟨by (simp; norm_num),
    ⟨0,1,1,?_⟩,⟨Polynomial.C ((4:ℚ)⁻¹) * (2 * Polynomial.X),
      -(Polynomial.C ((4:ℚ)⁻¹) * (Polynomial.X+1)),1,?_⟩,
    ⟨-(Polynomial.C ((3:ℚ)⁻¹) * Polynomial.X),Polynomial.C ((3:ℚ)⁻¹),0,?_⟩⟩
  · rw [goodPolys.1]
    simp
  · rw [goodPolys.2]
    have e : Polynomial.C ((4:ℚ)⁻¹) * 4 = 1 := by simpa using scaled 4 (by decide)
    simp [Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.C_ofNat]
    linear_combination Polynomial.X * e
  · rw [goodPolys.1,goodPolys.2]
    have e : Polynomial.C ((3:ℚ)⁻¹) * 3 = 1 := by simpa using scaled 3 (by decide)
    linear_combination e

theorem charTransport (φ : ℚ →+* k) : CharZero k := by
  constructor
  intro m n h
  apply (Nat.cast_injective (R := ℚ))
  apply φ.injective
  simpa only [map_natCast] using h

theorem legalTests : good.Tests := by
  refine ⟨legal.1,?_,?_,?_⟩
  · intro L fld φ t ht _
    simpa [good,sample,lin,Fin.sum_univ_two,Fin.sum_univ_three] using ht
  · intro L fld φ t ht h e
    let := charTransport φ
    simp at h e
    apply mul_ne_zero (show (4:L) ≠ 0 by norm_num) ht
    linear_combination 2*t*h - (t+1)*e
  intro L fld φ t _ h e
  let := charTransport φ
  simp at h e
  apply (show (3:L) ≠ 0 by norm_num)
  linear_combination e - t*h

/-- A genuine t^r factor with a nonconstant residual linear polynomial. -/
abbrev shiftedLine (r : ℕ) : Sparse ℚ :=
  ⟨2,by decide,fun i => r + i.val,![2,1],
   fun _ _ h => Fin.ext (Nat.add_left_cancel h),by intro i; fin_cases i <;> norm_num⟩
abbrev factored (r : ℕ) : Layers ℚ := sample (shiftedLine r) (lin 3 (by norm_num))

attribute [local simp] shiftedLine factored

theorem boundary (r : ℕ) (hr : 2 ≤ r) :
    (factored r).u.poly = Polynomial.X^r * (Polynomial.X+2) ∧
    Polynomial.X^2 ∣ (factored r).u.poly ∧
    (factored r).u.atX (RingHom.id ℚ) 0 = 0 ∧ (factored r).Tests := by
  have eq : (factored r).u.poly = Polynomial.X^r * (Polynomial.X+2) := by
    simp [pow_succ,Polynomial.C_ofNat]
    ring
  refine ⟨eq,by rw [eq]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _,?_,?_,?_,?_,?_⟩
  · simp [Sparse.atX,factored,sample,shiftedLine,Fin.sum_univ_two,
      zero_pow (show r ≠ 0 by omega),pow_succ]
  · have nz : (-1:ℚ)^r ≠ 0 := pow_ne_zero _ (by norm_num)
    simp [pow_succ]
    norm_num
    intro h; apply nz; linarith
  · intro L fld φ t ht h e
    simp [pow_succ] at h e
    apply mul_ne_zero (pow_ne_zero r ht) ht
    linear_combination e - (r:L)*h
  · intro L fld φ t ht _
    simpa [factored,sample,lin,Fin.sum_univ_two,Fin.sum_univ_three] using ht
  intro L fld φ t ht h e
  simp [pow_succ] at h e
  apply pow_ne_zero r ht
  linear_combination t^r*e - h

/-- Finite rational control evaluator only. Fix n=b=1, l the first U term,
Z=1 and weights (0,w,1). No scalar target or pivot premise. -/
def sampleWeight (w : ℤ) : Lat 3 →ₗ[ℤ] ℤ :=
  w • LinearMap.proj 1 + LinearMap.proj 2

theorem rationalFace (D : Layers ℚ) (hn : D.n = 1) (hb : D.b = 1)
    (t y : ℚ) (w : ℤ) (ht : t ≠ 0) (hy : y ≠ 0) (hw : 0 ≤ w)
    (hu : D.u.atX (RingHom.id ℚ) t = 0)
    (hv : (if w = 0 then y else 0) * D.v.atX (RingHom.id ℚ) t = 0)
    (hd : t = -1 ∨ D.u.logD (RingHom.id ℚ) t +
      (if w = 0 then y else 0) * D.v.logD (RingHom.id ℚ) t = 0) :
    Collision 0 D.G D.coef D.b := by
  let W := sampleWeight w
  let l := D.iu D.u.start
  let x : Fin 3 → ℚ := ![t,y,1]
  let m : ℚ := if w = 0 then y else 0
  have hx : ∀ i, x i ≠ 0 := by intro i; fin_cases i <;> simp [x,ht,hy]
  have wg : W (D.G D.ig) = 1 := by simp [W,sampleWeight,axis]
  have wu (i) : W (D.G (D.iu i)) = 0 := by simp [W,sampleWeight,axis]
  have wv (i) : W (D.G (D.iv i)) = w := by simp [W,sampleWeight,axis,hn]
  have wl : W (D.G l) = 0 := wu _
  have wzero : W (axis 0) = 0 := by simp [W,sampleWeight,axis]
  let z := fun i => if W (D.G i) = W (D.G l) then D.coef i * chi x (D.G i) else 0
  have zg : z D.ig = 0 := by simp only [z,wg,wl,one_ne_zero,ite_false]
  have zu (i) : z (D.iu i) = D.u.c i * t ^ D.u.e i := by
    unfold z
    rw [wu,wl,ite_eq_left rfl]
    simp only [Layers.cu,Layers.Gu,R31Newton67.chi_smul,
      R31Newton67.chi_axis,zpow_natCast]
    rfl
  have zv (i) : z (D.iv i) = m * (D.v.c i * t ^ D.v.e i) := by
    unfold z
    rw [wv,wl]
    simp only [Layers.cv,Layers.Gv,R31Newton67.chi_add hx,R31Newton67.chi_smul,
      R31Newton67.chi_axis,zpow_natCast,hn,pow_one]
    change (if w = 0 then D.v.c i * (t ^ D.v.e i * y) else 0) = _
    unfold m
    split <;> ring
  refine ⟨ℚ,inferInstance,RingHom.id ℚ,x,W,l,hx,?_,?_,?_,?_⟩
  · rw [wl]
    exact D.casesI (by rw [wg]; decide) (fun i => by rw [wu]) (fun i => by rw [wv]; exact hw)
  · change z l ≠ 0
    unfold l
    rw [zu]
    exact mul_ne_zero (D.u.nz _) (pow_ne_zero _ ht)
  · change ∑ i, z i = 0
    change ∑ i, D.u.c i * t ^ D.u.e i = 0 at hu
    change m * ∑ i, D.v.c i * t ^ D.v.e i = 0 at hv
    rw [D.splitSum]
    simp only [zg,zu,zv,← Finset.mul_sum,hu,hv,add_zero]
  intro j guard
  change ∑ i, (D.G i j : ℚ) * z i = 0
  rw [D.splitSum]
  fin_cases j
  · have ne : t ≠ -1 := by simpa [x,hb,wzero] using guard rfl
    have h := hd.resolve_left ne
    simp only [Sparse.logD,RingHom.id_apply,Finset.mul_sum] at h
    simpa [zg,zu,zv,axis,m,mul_left_comm,Finset.mul_sum] using h
  · simp only [Sparse.atX,RingHom.id_apply,Finset.mul_sum] at hv
    simpa [zg,zu,zv,axis,m,hn] using hv
  · simp [zg,axis]

theorem commonCollision :
    shared.AwayZero ∧ Simple shared.u.e shared.u.c ∧ Simple shared.v.e shared.v.c ∧
    ¬ shared.u.sep shared.v ∧ Collision 0 shared.G shared.coef shared.b := by
  refine ⟨by (simp; norm_num),
    legalTests.2.1,legalTests.2.1,?_,?_⟩
  · intro h
    exact h ℚ (RingHom.id ℚ) (-2) (by norm_num)
      (by simp)
      (by simp)
  apply rationalFace shared rfl rfl (-2) (-1) 0 <;>
    simp

theorem omittedCollision :
    ¬ omitted.AwayZero ∧ omitted.u.logD (RingHom.id ℚ) (-1) = -1 ∧
    sampleWeight 1 (axis 0) = 0 ∧ (-1 : ℚ) = -(RingHom.id ℚ) omitted.b ∧
    Collision 0 omitted.G omitted.coef omitted.b := by
  refine ⟨?_,?_,by simp [sampleWeight,axis],rfl,?_⟩
  · simp
  · simp
  apply rationalFace omitted rfl rfl (-1) 1 1 <;>
    simp

theorem repeatedCollision :
    doubleRoot.u.poly = (Polynomial.X+2)^2 ∧ doubleRoot.AwayZero ∧
    ¬ Simple doubleRoot.u.e doubleRoot.u.c ∧ Collision 0 doubleRoot.G doubleRoot.coef doubleRoot.b := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [Polynomial.C_ofNat]
    ring
  · (simp; norm_num)
  · intro h
    exact h ℚ (RingHom.id ℚ) (-2) (by norm_num)
      (by (simp; norm_num))
      (by (simp; norm_num))
  apply rationalFace doubleRoot rfl rfl (-2) 1 1 <;>
    (simp <;> norm_num)


theorem omittedOtherTests :
    Simple omitted.u.e omitted.u.c ∧ Simple omitted.v.e omitted.v.c ∧ omitted.u.sep omitted.v := by
  refine ⟨?_,legalTests.2.1,?_⟩
  · intro L fld φ t ht _
    simpa [omitted,sample,lin,Fin.sum_univ_two,Fin.sum_univ_three] using ht
  intro L fld φ t _ h e
  simp at h e
  apply (one_ne_zero : (1 : L) ≠ 0)
  linear_combination e - h

theorem repeatedOtherTests :
    Simple doubleRoot.v.e doubleRoot.v.c ∧ doubleRoot.u.sep doubleRoot.v := by
  constructor
  · intro L fld φ t ht _
    simpa [doubleRoot,sample,lin,Fin.sum_univ_two,Fin.sum_univ_three] using ht
  intro L fld φ t _ h e
  simp at h e
  apply (one_ne_zero : (1 : L) ≠ 0)
  linear_combination h - (t+1)*e

end Freeze
end R31Layers81
end
