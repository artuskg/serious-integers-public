import R31Supply72Apply
import R31Roots72Apply
import R31Children72Apply
import R31Frames72Apply

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots76.Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69 R31Seven70
open R31Repair67 (Sq)
open R31Image68 (rel Laurent)
open R31Model69 (column scalar)
open R31Supply72.Apply (Pivots)
variable {K : Type} [Field K] {α : K} {q : Request} {σ : K →+* ℂ}

def Product (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∃ (L : List (Laurent α q)), (∃ z ∈ L, IsUnit z) ∧
    ∃ (F : Type) (_ : Field F) (t : Laurent α q →+* F), Function.Injective t ∧
      let B := blocks α q H L
      ∀ (i : Fin B.length) (j : ℕ), j < dimQ q+1 → B[i.val]?.getD 0 ≠ 0 → column α q j ≠ 0 →
        R31Histories70.ChartTest t B.length (fun k => B[k]?.getD 0) (i.val,j)

def Target : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → readP o.α (ask a).2.2.2.1.1 ≠ 0 →
    (∀ c, readP o.α (graphP (ask a)) = cuspPoly o.K c → Prepared o.α (ask a) c →
      Product o.α (ask a) (pointRows o.K (ask a) c)) ∧
    ((∀ c, readP o.α (graphP (ask a)) ≠ cuspPoly o.K c) → Product o.α (ask a) [1])

theorem exactType : Target ↔ Guarded @Pivots := Iff.rfl

def Output : Prop := Guarded @Incidence ∧ Bounded ∧ Need ∧ SurfaceInput ∧ Outside

theorem consumer (p : Target) : Guarded @R31Incidence71.Supply ∧
    Guarded @Incidence ∧ Bounded ∧ Need ∧ SurfaceInput ∧ Outside :=
  ⟨R31Supply72.Apply.characterization.mp (exactType.mp p),
    R31Supply72.Apply.atPivots (exactType.mp p)⟩

def testList (α : K) (q : Request) : List (Laurent α q) := [1,column α q 1,0]

def Allowed (α : K) (q : Request) (B : List (Laurent α q)) (i j : ℕ) : Prop :=
  i < B.length ∧ j < dimQ q+1 ∧ B[i]?.getD 0 ≠ 0 ∧ column α q j ≠ 0

/-- The live and rejected pivots use the same nonconstant product list and column. -/
def Exercise (α : K) (q : Request) (H : Rows K q) (n : ℕ) : Prop :=
  let L := testList α q
  let B := blocks α q H L
  L ≠ [] ∧ (∃ z ∈ L, IsUnit z) ∧ B.length = n ∧
    IsUnit (B[0]?.getD 0) ∧ B[1]?.getD 0 = B[0]?.getD 0 * column α q 1 ∧
    B[1]?.getD 0 ≠ B[0]?.getD 0 ∧ Allowed α q B 1 3 ∧
    2 < B.length ∧ B[2]?.getD 0 = 0 ∧ ¬ Allowed α q B 2 3 ∧
    (¬ ∃ w, w * B[2]?.getD 0 = B[1]?.getD 0) ∧
    ¬ Allowed α q B n 3 ∧ ¬ Allowed α q B 1 4

theorem exercise (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (a : Small K (dimQ q+1)) (H : Rows K q)
    (u : IsUnit (Ideal.Quotient.mk (rel α q) a)) :
    Exercise α q (a :: H) (blocks α q (a :: H) (testList α q)).length := by
  have dom := R31Histories70.domain hc
  let z := Ideal.Quotient.mk (rel α q) a
  let x := column α q 1
  have ux := R31Supply72.Apply.columnUnit hc hd 1 (by decide)
  have nz : z*x ≠ 0 := (u.mul ux).ne_zero
  have ne : x ≠ 1 := by
    let t := algebraMap (Laurent α q) (FractionRing (Laurent α q))
    let : Algebra K (FractionRing (Laurent α q)) := (t.comp (scalar α q)).toAlgebra
    have e := R31Roots72.moved (R31Roots72.shiftIndependent hc hd t
      (IsFractionRing.injective _ _) (fun _ => rfl) 0 1) 0
    intro h
    apply e
    change t (x - scalar α q 1) = 0
    rw [h,map_one,sub_self,map_zero]
  have diff : z*x ≠ z := fun h => ne (mul_left_cancel₀ u.ne_zero (h.trans (mul_one _).symm))
  let B := blocks α q (a :: H) (testList α q)
  have h0 : B[0]?.getD 0 = z := mul_one z
  have h1 : B[1]?.getD 0 = z*x := rfl
  have h2 : B[2]?.getD 0 = 0 := mul_zero z
  have len : 2 < B.length := Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
  refine ⟨by simp [testList],⟨1,by simp [testList],isUnit_one⟩,rfl,?_,?_,?_,
    ⟨by change 1 < B.length; omega,by omega,h1.trans_ne nz,
      (R31Supply72.Apply.columnUnit hc hd 3 (by decide)).ne_zero⟩,
    len,h2,fun h => h.2.2.1 h2,?_,fun h => (lt_irrefl _ h.1),fun h => ?_⟩
  · exact h0.symm ▸ (show IsUnit z from u)
  · exact h1.trans (congrArg (· * x) h0.symm)
  · exact fun e => diff (h1.symm.trans (e.trans h0))
  · rintro ⟨w,e⟩
    exact (h1.trans_ne nz) (e.symm.trans ((congrArg (w * ·) h2).trans (mul_zero w)))
  have out := h.2.1
  omega

theorem singleton (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) :
    Exercise α q [1] 3 :=
  exercise hc hd 1 [] (by rw [map_one]; exact isUnit_one)

theorem point (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) (c : Bool) :
    Exercise α q (pointRows K q c) 12 := by
  let i : Fin (dimQ q) := ⟨min 2 (dimQ q),by omega⟩
  have u : IsUnit (Ideal.Quotient.mk (rel α q) (X i.castSucc)) := by
    rw [R31Supply72.Apply.variableValue]
    exact R31Supply72.Apply.columnUnit hc hd _ (by omega)
  exact exercise hc hd (X i.castSucc) (pointRows K q c).tail u

def NoUnit (α : K) (q : Request) : Prop :=
  let L : List (Laurent α q) := [0]
  L ≠ [] ∧ (¬ ∃ z ∈ L, IsUnit z) ∧ blocks α q [1] L = [0] ∧
    ∀ i : Fin (blocks α q [1] L).length, ∀ j, ¬ Allowed α q (blocks α q [1] L) i.val j

theorem noUnit (hc : Isolates (fieldQ q) (σ α)) : NoUnit α q := by
  have dom := R31Histories70.domain hc
  unfold NoUnit
  simp [blocks,Allowed]

open R31PlaneDriver69 (witness block present6 graph blockPos reading guards)
def Live : Prop :=
  live witness = true ∧ 0 < period56 witness ∧
    let a := seedState witness 0
    Away a ∧ (¬ ∃ j, j ∈ execute silent (serve service) discriminant a) ∧
    ∃ req : Required silent a, Bad req ∧ dimQ (ask a) = 3 ∧ ¬ Sq req ∧ ¬ SmallBox req ∧
      let o := observed req
      letI := o.fld
      Actual o.α (ask a) ∧ readP o.α (ask a).2.2.2.1.1 ≠ 0 ∧
      (block:o.K)^2 ≠ 0 ∧ readP o.α (graphP (ask a)) = graph ((block:o.K)^2) ∧
      (∀ c, readP o.α (graphP (ask a)) ≠ cuspPoly o.K c) ∧
      Exercise o.α (ask a) [1] 3 ∧ NoUnit o.α (ask a)

theorem notCusp [CharZero K] (a : K) (c : Bool) : graph a ≠ cuspPoly K c := by
  intro h
  have e := congrArg (MvPolynomial.eval (fun i : ℕ => if i = 0 then (1:K) else 0)) h
  cases c <;> norm_num [graph,cuspPoly,centreU] at e

theorem legal : Live := by
  have hk := period_pos witness
  have req := R31Faces66.requiredPair present6 silent 0 hk
  let o := observed req
  let := o.fld
  let := o.nf
  obtain ⟨hd,hg⟩ := reading 0 o.input
  have ha : (block:o.K)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr blockPos.ne')
  have g := guards _ ha
  rw [← hg] at g
  have act := R31Centres67.actual o.input
  refine ⟨pair_live present6 (Example.shape _) rfl,hk,?_,silence req,req,g.1,hd,?_,g.2,
    act,zeroExcluded hd act g.1,ha,hg,?_,singleton o.input.isolated hd,noUnit o.input.isolated⟩
  · apply R31Faces66.different o.input
    intro M _
    rw [hg]
    simp only [graph,map_add,map_mul,map_pow,map_sub,eval_C,eval_X,map_one,zero_sub,
      neg_sq,one_pow,mul_one,add_zero]
    intro e
    have he : ((R31PlaneDriver69.block^2+Moving.P*M : ℕ) : o.K) = 0 := by
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,e]; ring
    have ne : 0 < R31PlaneDriver69.block^2+Moving.P*M := Nat.add_pos_left (pow_pos blockPos _) _
    exact (Nat.cast_ne_zero.mpr ne.ne') he
  · rintro ⟨_,p,_,hp⟩
    apply g.2
    refine ⟨_,_,_,_,hp.trans (Eq.trans ?_ (nodeBox p 1 1))⟩
    simp [R31Repair67.square,node]
  exact fun c h => notCusp _ c (hg.symm.trans h)

theorem near :
    ∃ (L : Type) (_ : Field L) (β : L) (u : Request),
      let B := blocks β u [1] (testList β u)
      Allowed β u B 1 3 ∧ 2 < B.length ∧ B[2]?.getD 0 = 0 ∧ ¬ Allowed β u B 2 3 ∧
      (¬ ∃ w : Laurent β u, w * B[2]?.getD 0 = B[1]?.getD 0) ∧ NoUnit β u := by
  obtain ⟨_,_,_,_,req,_,_,_,_,_,_,_,_,_,ex,nu⟩ := legal
  let o := observed req
  let := o.fld
  obtain ⟨_,_,_,_,_,_,ok,ix,z,bad,no,_⟩ := ex
  exact ⟨o.K,o.fld,o.α,_,ok,ix,z,bad,no,nu⟩

theorem preparedTest [NumberField K] (input : InputData σ α q) (c : Bool) :
    let u := R31PlaneDriver69.test q c
    Actual α u ∧ dimQ u = 3 ∧ readP α (graphP u) = cuspPoly K c ∧
      Prepared α u c ∧ Exercise α u (pointRows K u c) 12 ∧
      Exercise α u [1] 3 ∧ NoUnit α u := by
  intro u
  obtain ⟨act,hd,eq,prep,_⟩ := R31PlaneDriver69.actualStress input c
  have iso : Isolates (fieldQ u) (σ α) := input.isolated
  exact ⟨act,hd,eq,prep,point iso hd c,singleton iso hd,noUnit iso⟩

/-- The prepared cusp observations are component controls. -/
theorem boundary :
    ∃ (L : Type) (_ : Field L) (β : L) (u : Bool → Request), ∀ c,
      Actual β (u c) ∧ dimQ (u c) = 3 ∧ readP β (graphP (u c)) = cuspPoly L c ∧
      Prepared β (u c) c ∧ Exercise β (u c) (pointRows L (u c) c) 12 ∧
      Exercise β (u c) [1] 3 ∧ NoUnit β (u c) := by
  let o := observed (R31Faces66.requiredPair present6 silent 0 (period_pos witness))
  let := o.fld
  let := o.nf
  exact ⟨o.K,o.fld,o.α,_,preparedTest o.input⟩
end R31Pivots76.Freeze
end
