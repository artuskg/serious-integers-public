import R31Pivots76Apply

/-! Three nonempty rows in a translated variable. The field maps in the tests
are the same kind of maps as those quantified over in Collision. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Three84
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
open R31Newton67 (Lat axis chi chi_add chi_smul chi_axis down)
open R31Pivots76 (Collision AllCollide PresentedCusp necessary IsSeed)
variable {K k : Type} [Field K] [Field k] {α : K} {q : Request} {σ : K →+* ℂ}

structure Line (K : Type) [Field K] where
  size : ℕ
  pos : 0 < size
  e : Fin size → ℕ
  c : Fin size → K
  distinct : Function.Injective e
  live : ∀ i, c i ≠ 0

namespace Line
variable (R : Line K)
def first : Fin R.size := ⟨0,R.pos⟩
def poly : Polynomial K := ∑ i, Polynomial.C (R.c i) * Polynomial.X ^ R.e i
def extreme (high : Bool) (i : Fin R.size) : Prop :=
  ∀ l, if high then R.e l ≤ R.e i else R.e i ≤ R.e l
end Line

def valAt (φ : K →+* k) (t : k) (P : Polynomial K) : k := P.eval₂ φ t
def slope (φ : K →+* k) (t : k) (P : Polynomial K) : k := valAt φ t (Polynomial.derivative P)
def SimpleNZ (P : Polynomial K) : Prop :=
  ∀ (k : Type) [Field k] (φ : K →+* k) (t : k), t ≠ 0 → valAt φ t P = 0 → slope φ t P ≠ 0

structure Three (K : Type) [Field K] where
  a : K
  b : K
  n : ℕ
  ha : a ≠ 0
  hb : b ≠ 0
  hn : 0 < n
  u : Line K
  v : Line K
  w : Line K

def exp3 (e s : ℕ) : Lat 3 := (e:ℤ) • axis 0 + (s:ℤ) • axis 1

namespace Three
variable (D : Three K)
abbrev I := Fin (1 + (D.u.size + (D.v.size + D.w.size)))
def pack : (Fin 1 ⊕ Fin D.u.size ⊕ Fin D.v.size ⊕ Fin D.w.size) ≃ D.I :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv
def g : D.I := D.pack (.inl 0)
def iu (i : Fin D.u.size) : D.I := D.pack (.inr (.inl i))
def iv (i : Fin D.v.size) : D.I := D.pack (.inr (.inr (.inl i)))
def iw (i : Fin D.w.size) : D.I := D.pack (.inr (.inr (.inr i)))
def G (l : D.I) : Lat 3 :=
  Sum.elim (fun _ => axis 2) (Sum.elim (fun i => exp3 (D.u.e i) 0)
    (Sum.elim (fun i => exp3 (D.v.e i) D.n) (fun i => exp3 (D.w.e i) (2*D.n)))) (D.pack.symm l)
def coeff (l : D.I) : K :=
  Sum.elim (fun _ => D.a) (Sum.elim D.u.c (Sum.elim D.v.c D.w.c)) (D.pack.symm l)

@[simp] theorem Gg : D.G D.g = axis 2 := by simp [G,g]
@[simp] theorem Gu (i) : D.G (D.iu i) = exp3 (D.u.e i) 0 := by simp [G,iu]
@[simp] theorem Gv (i) : D.G (D.iv i) = exp3 (D.v.e i) D.n := by simp [G,iv]
@[simp] theorem Gw (i) : D.G (D.iw i) = exp3 (D.w.e i) (2*D.n) := by simp [G,iw]
@[simp] theorem cg : D.coeff D.g = D.a := by simp [coeff,g]
@[simp] theorem cu (i) : D.coeff (D.iu i) = D.u.c i := by simp [coeff,iu]
@[simp] theorem cv (i) : D.coeff (D.iv i) = D.v.c i := by simp [coeff,iv]
@[simp] theorem cw (i) : D.coeff (D.iw i) = D.w.c i := by simp [coeff,iw]

theorem casesI {P : D.I → Prop} (hg : P D.g) (hu : ∀ i, P (D.iu i))
    (hv : ∀ i, P (D.iv i)) (hw : ∀ i, P (D.iw i)) (l : D.I) : P l := by
  obtain ⟨i,rfl⟩ := D.pack.surjective l
  rcases i with i | i | i | i
  · fin_cases i; exact hg
  · exact hu i
  · exact hv i
  · exact hw i

theorem splitSum {M : Type} [AddCommMonoid M] (f : D.I → M) :
    ∑ l, f l = f D.g + ((∑ i, f (D.iu i)) + ((∑ i, f (D.iv i)) + ∑ i, f (D.iw i))) := by
  rw [← Equiv.sum_comp D.pack f]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_one,g,iu,iv,iw]

def graph : RingP K :=
  let E := Polynomial.eval₂RingHom (C : K →+* RingP K) (X 0 - C D.b)
  let y : RingP K := X 1 ^ D.n
  C D.a * X 2 + E D.u.poly + y * E D.v.poly + y^2 * E D.w.poly

def Encoding : Prop := (∀ l, D.coeff l ≠ 0) ∧ (∀ l, 0 ≤ D.G l) ∧
  D.graph = R31Roots72.form 0 D.b D.G D.coeff
def Separate : Prop :=
  ∀ (k : Type) [Field k] (φ : K →+* k) (t : k), t ≠ 0 →
    valAt φ t D.u.poly = 0 → valAt φ t D.w.poly ≠ 0
def Certificate : Prop :=
  ∃ (A B : Polynomial K) (r : ℕ), A * D.u.poly + B * D.w.poly = Polynomial.X ^ r
def delta : Polynomial K :=
  D.v.poly ^ 2 - Polynomial.C 4 * (D.u.poly * D.w.poly)
def Outer : Prop := SimpleNZ D.u.poly ∧ SimpleNZ D.w.poly ∧
  D.u.poly.eval (-D.b) * D.w.poly.eval (-D.b) ≠ 0
def Shift : Prop := D.delta.eval (-D.b) ≠ 0
def Regular : Prop :=
  ∀ (k : Type) [Field k] (φ : K →+* k) (t : k), t ≠ 0 →
    valAt φ t D.u.poly * valAt φ t D.w.poly ≠ 0 → valAt φ t D.delta = 0 →
      slope φ t D.delta ≠ 0
def EndTest (high : Bool) : Prop :=
  ∀ i j l, D.u.extreme high i → D.v.extreme high j → D.w.extreme high l →
    D.u.e i + D.w.e l = 2 * D.v.e j → D.v.c j ^ 2 ≠ 4 * D.u.c i * D.w.c l
def Interior : Prop := D.Outer ∧ D.Shift ∧ D.Regular
def Tests : Prop := D.Interior ∧ D.EndTest false ∧ D.EndTest true
def Full : Prop :=
  ∀ (k : Type) [Field k] (φ : K →+* k) (t y : k), t ≠ 0 → y ≠ 0 →
    valAt φ t D.u.poly + y * valAt φ t D.v.poly + y^2 * valAt φ t D.w.poly = 0 →
    valAt φ t D.v.poly + 2*y * valAt φ t D.w.poly = 0 →
    t ≠ -φ D.b ∧ slope φ t D.u.poly + y * slope φ t D.v.poly + y^2 * slope φ t D.w.poly ≠ 0
end Three

def Target : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (D : Three K),
    D.Encoding ∧ (D.Certificate → D.Separate) ∧
    (D.Separate → (¬ Collision 0 D.G D.coeff D.b ↔ D.Tests))

/-- Even imposing the full smoothness and permission tests explicitly,
besides every non-end test, does not suffice. -/
def Rival : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (D : Three K), D.Separate →
    D.Interior → D.Full → ¬ Collision 0 D.G D.coeff D.b

def PresentedThree (α : K) (q : Request) : Prop :=
  ∃ D : Three K, D.Separate ∧ D.Tests ∧ readP α (graphP q) = D.graph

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
      ¬ PresentedThree o.α (ask a) → Pivots o.α (ask a) [1])

def PivotContract : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {α : K} {q : Request} {σ : K →+* ℂ},
    Isolates (fieldQ q) (σ α) → dimQ q = 3 → Fits (dimQ q) (graphP q) →
    PresentedThree α q → Pivots α q [1]
def WidthContract : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {α : K} {q : Request} {σ : K →+* ℂ},
    InputData σ α q → dimQ q = 3 → (∀ c, readP α (graphP q) ≠ cuspPoly K c) →
      PresentedThree α q → Pivots α q [1] ∧ R31Incidence71.Supply α q [1] ∧
        Incidence α q [1] ∧ Widths α q
def Consumer : Prop := PivotContract ∧ WidthContract ∧
  (Remaining ↔ R31Pivots76.Apply.Remaining) ∧ (Remaining ↔ Guarded @Pivots) ∧
  (Remaining ↔ Guarded @R31Incidence71.Supply) ∧
  (Remaining → Guarded @R31Incidence71.Supply ∧ Guarded @Incidence ∧ Bounded ∧
    Need ∧ SurfaceInput ∧ Outside)

namespace Freeze
theorem pivot (ans : Target) : PivotContract := by
  intro K fld ch α q σ hc hd fit pres
  obtain ⟨D,sep,tests,eq⟩ := pres
  obtain ⟨⟨nz,nn,ident⟩,_,iff⟩ := ans K D
  by_contra no
  exact (iff sep).mpr tests (necessary hc fit no 3 hd 0 D.b D.hb _ D.g D.G D.coeff nz nn
    (eq.trans ident))

theorem width (ans : Target) : WidthContract := by
  intro K fld nf α q σ hi hd miss pres
  have p := pivot ans hi.isolated hd hi.boundedGraph pres
  exact ⟨p,R31Pivots76.Apply.singleWidths hi hd miss p⟩

theorem adapter (ans : Target) : Remaining ↔ R31Pivots76.Apply.Remaining := by
  constructor
  · intro r f a aw st req bad hd ns nb o act nz
    let := o.fld
    let := o.nf
    obtain ⟨first,other⟩ := r f a aw st req bad hd ns nb act nz
    refine ⟨first,fun miss ac => ?_⟩
    by_cases pres : PresentedThree o.α (ask a)
    · exact pivot ans o.input.isolated hd o.input.boundedGraph pres
    exact other miss ac pres
  intro r f a aw st req bad hd ns nb o act nz
  let := o.fld
  obtain ⟨first,other⟩ := r f a aw st req bad hd ns nb act nz
  exact ⟨first,fun miss ac _ => other miss ac⟩

theorem consumer (ans : Target) : Consumer :=
  ⟨pivot ans,width ans,adapter ans,(adapter ans).trans R31Pivots76.Apply.iffOriginal,
    (adapter ans).trans R31Pivots76.Apply.supplyIff,
    fun h => R31Pivots76.Apply.application ((adapter ans).mp h)⟩

/- Rational controls. No control below takes Target as a hypothesis. -/
abbrev single (e : ℕ) (c : ℚ) (hc : c ≠ 0) : Line ℚ :=
  ⟨1,by decide,fun _ => e,fun _ => c,fun _ _ _ => Subsingleton.elim _ _,fun _ => hc⟩
abbrev straight : Line ℚ :=
  ⟨2,by decide,Fin.val,fun _ => 1,Fin.val_injective,fun _ => one_ne_zero⟩
abbrev curved : Line ℚ :=
  ⟨3,by decide,Fin.val,![5/4,-2,1],Fin.val_injective,by intro i; fin_cases i <;> norm_num⟩
abbrev unitRow := single 0 1 one_ne_zero
abbrev standard (n : ℕ) (hn : 0 < n) : Three ℚ :=
  ⟨1,2,n,one_ne_zero,by norm_num,hn,straight,unitRow,unitRow⟩
abbrev good := standard 1 (by decide)
abbrev higher := standard 3 (by decide)
abbrev low : Three ℚ := { good with v := single 0 2 (by norm_num) }
abbrev mid : Three ℚ := { good with u := curved }
abbrev off : Three ℚ := { good with b := 3/4, hb := by norm_num }
abbrev top : Three ℚ := { good with v := single 1 2 (by norm_num), w := single 1 1 one_ne_zero }

theorem charLift [CharZero K] (φ : K →+* k) : CharZero k := by
  constructor
  intro m n eq
  apply Nat.cast_injective (R := K)
  apply φ.injective
  simpa only [map_natCast] using eq

theorem straightPoly : straight.poly = 1 + Polynomial.X := by
  norm_num [straight,Line.poly,Fin.sum_univ_succ]
theorem singlePoly (e : ℕ) (c : ℚ) (hc : c ≠ 0) :
    (single e c hc).poly = Polynomial.C c * Polynomial.X ^ e := by
  simp [single,Line.poly]
theorem unitPoly : unitRow.poly = 1 := by simp [unitRow,singlePoly]
theorem curvedPoly : curved.poly =
    Polynomial.C (1/4) + (Polynomial.X - 1)^2 := by
  have h : Polynomial.C (5/4 : ℚ) = Polynomial.C (1/4 : ℚ) + 1 := by
    rw [← map_one (Polynomial.C : ℚ →+* Polynomial ℚ),← map_add]
    norm_num
  norm_num [curved,Line.poly,Fin.sum_univ_succ,h,Polynomial.C_ofNat]
  ring

theorem standardPolys (n : ℕ) (hn : 0 < n) :
    (standard n hn).u.poly = 1 + Polynomial.X ∧ (standard n hn).v.poly = 1 ∧
    (standard n hn).w.poly = 1 ∧ (standard n hn).delta =
      1 - Polynomial.C 4 * (1 + Polynomial.X) := by
  exact ⟨straightPoly,unitPoly,unitPoly,by
    simp [Three.delta,straightPoly,unitPoly]⟩
theorem lowPolys : low.u.poly = 1 + Polynomial.X ∧ low.v.poly = 2 ∧ low.w.poly = 1 ∧
    low.delta = -(Polynomial.C 4 * Polynomial.X) := by
  have v : low.v.poly = 2 := by norm_num [low,singlePoly,Polynomial.C_ofNat]
  exact ⟨straightPoly,v,unitPoly,by
    rw [Three.delta,v,show low.u.poly = 1 + Polynomial.X from straightPoly,
      show low.w.poly = 1 from unitPoly]
    norm_num [Polynomial.C_ofNat]
    ring⟩
theorem midPolys : mid.u.poly = Polynomial.C (1/4) + (Polynomial.X - 1)^2 ∧
    mid.v.poly = 1 ∧ mid.w.poly = 1 ∧ mid.delta =
      -(Polynomial.C 4 * (Polynomial.X - 1)^2) := by
  refine ⟨curvedPoly,unitPoly,unitPoly,?_⟩
  have h : (Polynomial.C 4 : Polynomial ℚ) * Polynomial.C (1/4) = 1 := by
    rw [← map_mul]; norm_num
  rw [Three.delta,show mid.u.poly = _ from curvedPoly,show mid.v.poly = _ from unitPoly,
    mul_one,mul_add,h,one_pow]
  ring
theorem offPolys : off.u.poly = 1 + Polynomial.X ∧ off.v.poly = 1 ∧ off.w.poly = 1 ∧
    off.delta = 1 - Polynomial.C 4 * (1 + Polynomial.X) :=
  standardPolys 1 (by decide)
theorem topPolys : top.u.poly = 1 + Polynomial.X ∧ top.v.poly = 2 * Polynomial.X ∧
    top.w.poly = Polynomial.X ∧ top.delta = -(Polynomial.C 4 * Polynomial.X) := by
  have v : top.v.poly = 2 * Polynomial.X := by norm_num [top,singlePoly,Polynomial.C_ofNat]
  have w : top.w.poly = Polynomial.X := by norm_num [top,singlePoly,Polynomial.C_ofNat]
  exact ⟨straightPoly,v,w,by
    rw [Three.delta,v,w,show top.u.poly = 1 + Polynomial.X from straightPoly]
    norm_num [Polynomial.C_ofNat]
    ring⟩

theorem unitOuter (D : Three ℚ) (hu : D.u.poly = 1 + Polynomial.X)
    (hw : D.w.poly = 1) (hb : 1 + -D.b ≠ 0) :
    D.Certificate ∧ D.Separate ∧ D.Outer := by
  refine ⟨⟨0,1,0,by simp [hw]⟩,?_,?_,?_,?_⟩
  · intro k fld φ t _ _; simp [hw,valAt]
  · intro k fld φ t _ _; simp [hu,slope,valAt]
  · intro k fld φ t _ root; simp [hw,valAt] at root
  · simpa [hu,hw] using hb

theorem linearRegular (D : Three ℚ) (hd : D.delta = 1 - Polynomial.C 4 * (1 + Polynomial.X)) :
    D.Regular := by
  intro k fld φ t _ _ _
  let := charLift φ
  norm_num [hd,slope,valAt,Polynomial.derivative_mul,Polynomial.eval₂_mul]

theorem throughZero (D : Three ℚ) (hd : D.delta = -(Polynomial.C 4 * Polynomial.X)) :
    D.Shift ∧ D.Regular := by
  constructor
  · unfold Three.Shift
    norm_num [hd,D.hb]
  intro k fld φ t _ _ _
  let := charLift φ
  norm_num [hd,slope,valAt,Polynomial.derivative_mul,Polynomial.eval₂_mul]

theorem standardTests (n : ℕ) (hn : 0 < n) :
    (standard n hn).Certificate ∧ (standard n hn).Separate ∧ (standard n hn).Tests := by
  obtain ⟨hu,_,hw,hd⟩ := standardPolys n hn
  obtain ⟨cert,sep,outer⟩ := unitOuter (standard n hn) hu hw (by norm_num [standard])
  refine ⟨cert,sep,⟨outer,?_,linearRegular _ hd⟩,?_,?_⟩
  · unfold Three.Shift
    rw [hd]; norm_num [standard]
  all_goals
    intro i j l _ _ _ _
    norm_num [standard,straight,unitRow,single]

theorem legal : good.Certificate ∧ good.Separate ∧ good.Tests := standardTests 1 (by decide)
theorem vertical : 1 < higher.n ∧ higher.Certificate ∧ higher.Separate ∧ higher.Tests :=
  ⟨by decide,standardTests 3 (by decide)⟩

theorem lowOnly : low.Certificate ∧ low.Separate ∧ low.Interior ∧ low.Full ∧
    ¬ low.EndTest false ∧ low.EndTest true := by
  obtain ⟨hu,hv,hw,hd⟩ := lowPolys
  obtain ⟨cert,sep,outer⟩ := unitOuter low hu hw (by norm_num [low,good,standard])
  refine ⟨cert,sep,⟨outer,throughZero _ hd⟩,?_,?_,?_⟩
  · intro k fld φ t y ht _ f v
    let := charLift φ
    norm_num [hu,hv,hw,valAt] at f v
    have ey : y = -1 := by linear_combination v / 2
    exfalso
    apply ht
    rw [ey] at f
    linear_combination f
  · intro endtest
    apply endtest low.u.first low.v.first low.w.first
    · intro l; exact Nat.zero_le _
    · intro l; exact le_rfl
    · intro l; exact le_rfl
    · rfl
    · norm_num [low,good,standard,straight,single,unitRow]
  intro i j l h _ _ eq
  have m := h (⟨1,by decide⟩)
  change 1 ≤ i.val at m
  change i.val + 0 = 2 * 0 at eq
  omega

theorem topOnly : top.Certificate ∧ top.Separate ∧ top.Interior ∧
    top.EndTest false ∧ ¬ top.EndTest true := by
  obtain ⟨hu,_,hw,hd⟩ := topPolys
  refine ⟨⟨0,1,1,by simp [hw]⟩,?_,⟨⟨?_,?_,?_⟩,throughZero _ hd⟩,?_,?_⟩
  · intro k fld φ t ht _; simpa [hw,valAt] using ht
  · intro k fld φ t _ _; simp [hu,slope,valAt]
  · intro k fld φ t _ _; simp [hw,slope,valAt]
  · rw [hu,hw]; norm_num [top,good,standard]
  · intro i j l h _ _ eq
    have m := h top.u.first
    change i.val ≤ 0 at m
    change i.val + 1 = 2 * 1 at eq
    omega
  intro endtest
  apply endtest ⟨1,by decide⟩ top.v.first top.w.first
  · intro l; change l.val ≤ 1; have h : l.val < 2 := l.isLt; omega
  · intro l; exact le_rfl
  · intro l; exact le_rfl
  · rfl
  · norm_num [top,good,standard,straight,single]

theorem midOnly : mid.Certificate ∧ mid.Separate ∧ mid.Outer ∧ mid.Shift ∧
    mid.EndTest false ∧ mid.EndTest true ∧
    valAt (RingHom.id ℚ) 1 mid.u.poly * valAt (RingHom.id ℚ) 1 mid.w.poly ≠ 0 ∧
    valAt (RingHom.id ℚ) 1 mid.delta = 0 ∧ slope (RingHom.id ℚ) 1 mid.delta = 0 ∧
    ¬ mid.Regular := by
  obtain ⟨hu,_,hw,hd⟩ := midPolys
  have nz : valAt (RingHom.id ℚ) 1 mid.u.poly * valAt (RingHom.id ℚ) 1 mid.w.poly ≠ 0 := by
    norm_num [hu,hw,valAt,Polynomial.eval₂_pow]
  have z : valAt (RingHom.id ℚ) 1 mid.delta = 0 := by
    norm_num [hd,valAt,Polynomial.eval₂_mul,Polynomial.eval₂_pow]
  have dz : slope (RingHom.id ℚ) 1 mid.delta = 0 := by
    norm_num [hd,slope,valAt,Polynomial.derivative_mul,Polynomial.derivative_pow,
      Polynomial.eval₂_mul,Polynomial.eval₂_pow]
  refine ⟨⟨0,1,0,by simp [hw]⟩,?_,⟨?_,?_,?_⟩,?_,?_,?_,nz,z,dz,
    fun reg => reg ℚ (RingHom.id ℚ) 1 one_ne_zero nz z dz⟩
  · intro k fld φ t _ _; simp [hw,valAt]
  · intro k fld φ t _ root van
    let := charLift φ
    norm_num [hu,valAt,slope,Polynomial.derivative_pow,Polynomial.eval₂_mul,
      Polynomial.eval₂_pow] at root van
    have et : t = 1 := sub_eq_zero.mp van
    rw [et] at root
    norm_num at root
  · intro k fld φ t _ root; simp [hw,valAt] at root
  · rw [hu,hw]; norm_num [mid,good,standard]
  · unfold Three.Shift; rw [hd]; norm_num [mid,good,standard]
  all_goals
    intro i j l _ _ _ eq
    change i.val + 0 = 2 * 0 at eq
    have e : i = mid.u.first := Fin.ext (show i.val = 0 by omega)
    rw [e]
    norm_num [mid,good,standard,unitRow,single,curved,Line.first]

theorem offOnly : off.Certificate ∧ off.Separate ∧ off.Outer ∧ ¬ off.Shift ∧ off.Regular ∧
    off.EndTest false ∧ off.EndTest true ∧ off.delta.eval (-off.b) = 0 ∧
    (Polynomial.derivative off.delta).eval (-off.b) ≠ 0 ∧
    (-off.b) * ((Polynomial.derivative off.u.poly).eval (-off.b) +
      (-1/2) * (Polynomial.derivative off.v.poly).eval (-off.b) +
      (-1/2)^2 * (Polynomial.derivative off.w.poly).eval (-off.b)) ≠ 0 := by
  obtain ⟨hu,hv,hw,hd⟩ := offPolys
  obtain ⟨cert,sep,outer⟩ := unitOuter off hu hw (by norm_num [off])
  have z : off.delta.eval (-off.b) = 0 := by rw [hd]; norm_num [off]
  refine ⟨cert,sep,outer,fun h => h z,linearRegular _ hd,legal.2.2.2.1,
    legal.2.2.2.2,z,?_,?_⟩
  · rw [hd]; norm_num [Polynomial.derivative_mul,off]
  rw [hu,hv]; norm_num [off]

/-- Unpacked certificates for the four rational faces, retaining the actual
index and the quantifier over allowed moments. -/
def wt (h : ℤ) : Lat 3 →ₗ[ℤ] ℤ :=
  h • LinearMap.proj 0 + LinearMap.proj 2
def pt (t s : ℚ) : Fin 3 → ℚ := ![t,s,1]
def zQ (D : Three ℚ) (t s : ℚ) (h m : ℤ) (i : D.I) :=
  if wt h (D.G i) = m then D.coeff i * chi (pt t s) (D.G i) else 0
def FaceQ (D : Three ℚ) (t s : ℚ) (h m : ℤ) (l : D.I) : Prop :=
  (∀ j, pt t s j ≠ 0) ∧ wt h (D.G l) = m ∧ (∀ i, m ≤ wt h (D.G i)) ∧
  zQ D t s h m l ≠ 0 ∧ (∑ i, zQ D t s h m i) = 0 ∧
  ∀ j, (j = 0 → wt h (axis 0) ≠ 0 ∨ pt t s 0 ≠ -D.b) →
    ∑ i, (D.G i j : ℚ) * zQ D t s h m i = 0

theorem actual {D : Three ℚ} {t s : ℚ} {h m : ℤ} {l : D.I} (face : FaceQ D t s h m l) :
    Collision 0 D.G D.coeff D.b := by
  obtain ⟨hx,rfl,lower,nz,zero,flat⟩ := face
  exact ⟨ℚ,inferInstance,RingHom.id ℚ,pt t s,wt h,l,hx,lower,nz,zero,flat⟩

theorem chiQ {t s : ℚ} (hx : ∀ j, pt t s j ≠ 0) (e r : ℕ) :
    chi (pt t s) (exp3 e r) = t^e * s^r := by
  rw [exp3,chi_add hx,chi_smul,chi_smul,chi_axis,chi_axis,zpow_natCast,zpow_natCast]
  rfl
theorem weightQ (e r : ℕ) (h : ℤ) : wt h (exp3 e r) = h * e := by
  simp [wt,exp3,axis]
theorem graphQ (h : ℤ) : wt h (axis 2) = 1 := by simp [wt,axis]

theorem lowFace : FaceQ low 1 (-1) 1 0 (low.iu low.u.first) := by
  have hx : ∀ j, pt 1 (-1) j ≠ 0 := by intro j; fin_cases j <;> norm_num [pt]
  refine ⟨hx,?_,?_,?_,?_,?_⟩
  · rw [Three.Gu,weightQ]; norm_num [low,good,standard,Line.first,straight,curved]
  · refine low.casesI ?_ ?_ ?_ ?_
    · rw [Three.Gg,graphQ]; decide
    · intro i; rw [Three.Gu,weightQ]
      change Fin 2 at i
      fin_cases i <;> norm_num [low,good,standard,straight,curved]
    · intro i; rw [Three.Gv,weightQ]; norm_num [low,good,standard,unitRow,single]
    · intro i; rw [Three.Gw,weightQ]; norm_num [low,good,standard,unitRow,single]
  · rw [zQ,Three.Gu,Three.cu,weightQ,chiQ hx]
    norm_num [low,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · rw [Three.splitSum]
    simp only [zQ,Three.Gg,Three.Gu,Three.Gv,Three.Gw,Three.cg,Three.cu,Three.cv,
      Three.cw,graphQ,weightQ,chiQ hx]
    norm_num [low,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  intro j hj
  rw [Three.splitSum]
  simp only [zQ,Three.Gg,Three.Gu,Three.Gv,Three.Gw,Three.cg,Three.cu,Three.cv,
    Three.cw,graphQ,weightQ,chiQ hx]
  fin_cases j
  · norm_num [low,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · norm_num [low,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · norm_num [low,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]

theorem lowCollision : Collision 0 low.G low.coeff low.b := actual lowFace

theorem topFace : FaceQ top 1 (-1) (-1) (-1) (top.iu ⟨1,by decide⟩) := by
  have hx : ∀ j, pt 1 (-1) j ≠ 0 := by intro j; fin_cases j <;> norm_num [pt]
  refine ⟨hx,?_,?_,?_,?_,?_⟩
  · rw [Three.Gu,weightQ]; norm_num [top,good,standard,Line.first,straight,curved]
  · refine top.casesI ?_ ?_ ?_ ?_
    · rw [Three.Gg,graphQ]; decide
    · intro i; rw [Three.Gu,weightQ]
      change Fin 2 at i
      fin_cases i <;> norm_num [top,good,standard,straight,curved]
    · intro i; rw [Three.Gv,weightQ]; norm_num [top,good,standard,unitRow,single]
    · intro i; rw [Three.Gw,weightQ]; norm_num [top,good,standard,unitRow,single]
  · rw [zQ,Three.Gu,Three.cu,weightQ,chiQ hx]
    norm_num [top,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · rw [Three.splitSum]
    simp only [zQ,Three.Gg,Three.Gu,Three.Gv,Three.Gw,Three.cg,Three.cu,Three.cv,
      Three.cw,graphQ,weightQ,chiQ hx]
    rw [Fin.sum_univ_two]
    norm_num [top,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  intro j hj
  rw [Three.splitSum]
  simp only [zQ,Three.Gg,Three.Gu,Three.Gv,Three.Gw,Three.cg,Three.cu,Three.cv,
    Three.cw,graphQ,weightQ,chiQ hx]
  fin_cases j
  · norm_num [top,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · norm_num [top,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · norm_num [top,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]

theorem topCollision : Collision 0 top.G top.coeff top.b := actual topFace

theorem midFace : FaceQ mid 1 (-1/2) 0 0 (mid.iu mid.u.first) := by
  have hx : ∀ j, pt 1 (-1/2) j ≠ 0 := by intro j; fin_cases j <;> norm_num [pt]
  refine ⟨hx,?_,?_,?_,?_,?_⟩
  · rw [Three.Gu,weightQ]; norm_num [mid,good,standard,Line.first,straight,curved]
  · refine mid.casesI ?_ ?_ ?_ ?_
    · rw [Three.Gg,graphQ]; decide
    · intro i; rw [Three.Gu,weightQ]
      change Fin 3 at i
      fin_cases i <;> norm_num [mid,good,standard,straight,curved]
    · intro i; rw [Three.Gv,weightQ]; norm_num [mid,good,standard,unitRow,single]
    · intro i; rw [Three.Gw,weightQ]; norm_num [mid,good,standard,unitRow,single]
  · rw [zQ,Three.Gu,Three.cu,weightQ,chiQ hx]
    norm_num [mid,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · rw [Three.splitSum]
    simp only [zQ,Three.Gg,Three.Gu,Three.Gv,Three.Gw,Three.cg,Three.cu,Three.cv,
      Three.cw,graphQ,weightQ,chiQ hx]
    norm_num [mid,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  intro j hj
  rw [Three.splitSum]
  simp only [zQ,Three.Gg,Three.Gu,Three.Gv,Three.Gw,Three.cg,Three.cu,Three.cv,
    Three.cw,graphQ,weightQ,chiQ hx]
  fin_cases j
  · norm_num [mid,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · norm_num [mid,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · norm_num [mid,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]

theorem midCollision : Collision 0 mid.G mid.coeff mid.b := actual midFace

theorem offFace : FaceQ off (-3/4) (-1/2) 0 0 (off.iu off.u.first) := by
  have hx : ∀ j, pt (-3/4) (-1/2) j ≠ 0 := by intro j; fin_cases j <;> norm_num [pt]
  refine ⟨hx,?_,?_,?_,?_,?_⟩
  · rw [Three.Gu,weightQ]; norm_num [off,good,standard,Line.first,straight,curved]
  · refine off.casesI ?_ ?_ ?_ ?_
    · rw [Three.Gg,graphQ]; decide
    · intro i; rw [Three.Gu,weightQ]
      change Fin 2 at i
      fin_cases i <;> norm_num [off,good,standard,straight,curved]
    · intro i; rw [Three.Gv,weightQ]; norm_num [off,good,standard,unitRow,single]
    · intro i; rw [Three.Gw,weightQ]; norm_num [off,good,standard,unitRow,single]
  · rw [zQ,Three.Gu,Three.cu,weightQ,chiQ hx]
    norm_num [off,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · rw [Three.splitSum]
    simp only [zQ,Three.Gg,Three.Gu,Three.Gv,Three.Gw,Three.cg,Three.cu,Three.cv,
      Three.cw,graphQ,weightQ,chiQ hx]
    norm_num [off,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  intro j hj
  rw [Three.splitSum]
  simp only [zQ,Three.Gg,Three.Gu,Three.Gv,Three.Gw,Three.cg,Three.cu,Three.cv,
    Three.cw,graphQ,weightQ,chiQ hx]
  fin_cases j
  · have impossible := hj rfl
    norm_num [wt,axis,pt,off] at impossible
  · norm_num [off,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]
  · norm_num [off,good,standard,straight,curved,unitRow,single,Line.first,Fin.sum_univ_succ,exp3,axis]

theorem offCollision : Collision 0 off.G off.coeff off.b := actual offFace

theorem missing :
    ¬ ((0 : Fin 3) = 0 → wt 0 (axis 0) ≠ 0 ∨ pt (-3/4) (-1/2) 0 ≠ -off.b) ∧
    ∑ i, (off.G i 0 : ℚ) * zQ off (-3/4) (-1/2) 0 0 i = -3/4 := by
  constructor
  · norm_num [wt,axis,pt,off]
  have hx := offFace.1
  rw [Three.splitSum]
  simp only [zQ,Three.Gg,Three.Gu,Three.Gv,Three.Gw,Three.cg,Three.cu,Three.cv,
    Three.cw,graphQ,weightQ,chiQ hx]
  norm_num [off,good,standard,straight,unitRow,single,Fin.sum_univ_succ,exp3,axis]

theorem refuteRival : ¬ Rival :=
  fun r => r ℚ low lowOnly.2.1 lowOnly.2.2.1 lowOnly.2.2.2.1 lowCollision

/- Check the graph and guards for the rational examples before using
any assertion about the collision criterion. -/
open R31Newton67 (mono mono_axis)
open R31Roots72 (dx axisNN monAxisPower)

theorem rationalMon (b : ℚ) (e r : ℕ) :
    mono (dx 0 b) (down (exp3 e r)) = (X 0 - C b)^e * X 1^r := by
  have h1 : 0 ≤ (e:ℤ) • axis (0:Fin 3) := smul_nonneg (Int.natCast_nonneg _) (axisNN _)
  have h2 : 0 ≤ (r:ℤ) • axis (1:Fin 3) := smul_nonneg (Int.natCast_nonneg _) (axisNN _)
  rw [exp3,show down ((e:ℤ) • axis (0:Fin 3) + (r:ℤ) • axis (1:Fin 3)) =
      down ((e:ℤ) • axis (0:Fin 3)) + down ((r:ℤ) • axis (1:Fin 3)) from
    funext (fun i => Int.toNat_add (h1 i) (h2 i)), R31Newton67.mono_add,monAxisPower,monAxisPower]
  simp [dx]

theorem rationalEncoding (D : Three ℚ) : D.Encoding := by
  have nn (e r : ℕ) : 0 ≤ exp3 e r := add_nonneg
    (smul_nonneg (Int.natCast_nonneg _) (axisNN _))
    (smul_nonneg (Int.natCast_nonneg _) (axisNN _))
  refine ⟨D.casesI (by rw [Three.cg]; exact D.ha) (fun i => by rw [Three.cu]; exact D.u.live i)
    (fun i => by rw [Three.cv]; exact D.v.live i) (fun i => by rw [Three.cw]; exact D.w.live i),
    D.casesI (by rw [Three.Gg]; exact axisNN _) (fun i => by rw [Three.Gu]; exact nn _ _)
    (fun i => by rw [Three.Gv]; exact nn _ _) (fun i => by rw [Three.Gw]; exact nn _ _),?_⟩
  rw [R31Roots72.form,Three.splitSum]
  simp only [Three.Gg,Three.Gu,Three.Gv,Three.Gw,Three.cg,Three.cu,Three.cv,Three.cw,
    rationalMon,mono_axis,Three.graph,Line.poly,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow,
    pow_zero,mul_one,show dx (0:Fin 3) D.b 2 = X 2 by simp [dx],← mul_assoc,
    ← Finset.sum_mul,show (X 1 : RingP ℚ) ^ (2*D.n) = (X 1 ^ D.n)^2 by rw [mul_comm,pow_mul]]
  ring

theorem encoded : good.Encoding ∧ higher.Encoding ∧ low.Encoding ∧ mid.Encoding ∧
    off.Encoding ∧ top.Encoding :=
  ⟨rationalEncoding _,rationalEncoding _,rationalEncoding _,rationalEncoding _,
    rationalEncoding _,rationalEncoding _⟩

end Freeze
end R31Three84
