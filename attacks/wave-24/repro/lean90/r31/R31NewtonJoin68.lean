import R31FanFreeze67
import R31Fan67
import R31Newton67
import R31Centres67
import R31Repair67

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66

namespace R31NewtonJoin68
open R31Fan67

theorem column (q : Request) (W : List Words) (j : Ix q W) :
    R31Newton67.beta (dimQ q) (columns q W) j = betaZ q W j := by
  funext i
  simp only [R31Newton67.beta,R31Newton67.cutExp,betaZ,beta,expo_apply]

theorem power (d : ℕ) (e : R31Faces66.Power) :
    R31Newton67.cutExp d e = powerZ d e := by
  funext i
  rfl

theorem basis {d : ℕ} (i : Fin d) : unitVec i = Pi.single i (1 : ℤ) := by
  funext j
  simp [unitVec,Pi.single_apply]

/-- The balance is integral, even at a column strictly between two vertices. -/
theorem balance (q : Request) (W : List Words) (w : Ix q W) (n : ℕ) (u : Ix q W → ℕ)
    (h : ∀ i, (∑ j, u j * beta q W j i) = n * beta q W w i) :
    ∑ j, (u j : ℤ) • betaZ q W j = (n : ℤ) • betaZ q W w := by
  funext i
  simpa only [Finset.sum_apply,Pi.smul_apply,betaZ,smul_eq_mul,Nat.cast_sum,Nat.cast_mul]
    using congrArg (Nat.cast : ℕ → ℤ) (h i)

theorem transfer {K : Type} [Field K] (α : K) (q : Request) (W : List Words)
    (h : Data q (readP α (graphP q)).support W) : R31Newton67.Table α q W := by
  intro w
  obtain ⟨v,e,N,b,n,u,inj,sep,slots,axes,mem,graph,pos,total,used,bal⟩ := h w
  refine ⟨⟨v,⟨e,inj⟩,sep,N,b,mem,?_,?_,?_,n,pos,u,total,used,?_⟩⟩
  · intro j
    rw [column,column]
    exact slots j
  · intro i
    rw [column,column,← basis]
    exact axes i
  · intro a ha
    rw [power,power]
    exact graph a ha
  · simp only [column]
    exact balance q W w n u bal

theorem supply : R31Newton67.Supply := by
  intro f a _ _ req _
  let r := observed req
  let := r.fld
  obtain ⟨_,_,W,hw,data,_,_⟩ := realized f a req
  exact ⟨W,hw,transfer r.α (ask a) W data⟩

theorem clearing : Clearing := by
  intro f a _ _ req good
  let r := observed req
  let := r.fld
  let := r.nf
  exact fun W hw data => R31Newton67.charts r.input good W hw (transfer r.α (ask a) W data)

theorem viaSupply : NewtonStep := R31Newton67.newton supply
theorem newton : NewtonStep := to_newton realized clearing

theorem originalConsumer (rr : ResidualRoots) (rc : ResidualChildren) (hs : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Endpoint67.consume R31Newton67.charts supply rr rc hs

end R31NewtonJoin68

namespace R31Fan67

/-- Positions 1 and 2 are distinct copies of the same exponent.
    Both take the midpoint balance with endpoints 0 and 3. -/
theorem middleData : Data testQ {0} middle := by
  let z : Fin 4 → ℕ := ![0,1,1,2]
  let c : Fin 4 → Fin 1 → ℤ := fun j _ => z j
  have asc (j : Fin 4) : 0 ≤ c j - c 0 := by
    intro i
    change (0 : ℤ) ≤ (z j : ℤ) - 0
    simp
  have edge (i : Fin 1) : c 1 - c 0 = unitVec i := by
    funext l
    simp [unitVec,Subsingleton.elim l i,c,z]
  have desc (j : Fin 4) : 0 ≤ -(c j - c 3) := by
    intro i
    change (0 : ℤ) ≤ -((z j : ℤ) - 2)
    fin_cases j <;> decide
  have edge' (i : Fin 1) : -(c 1 - c 3) = unitVec i := by
    funext l
    norm_num [unitVec,Subsingleton.elim l i,c,z]
  have counts : ∀ (j : Ix testQ middle) (i : Fin (dimQ testQ)),
      beta testQ middle j i = z j := by
    change ∀ (j : Fin 4) (i : Fin 1), beta testQ middle j i = z j
    intro j i
    fin_cases j <;> fin_cases i <;> rfl
  have bc (j : Ix testQ middle) : betaZ testQ middle j = c j :=
    funext fun i => congrArg (Nat.cast : ℕ → ℤ) (counts j i)
  unfold Data
  simp only [bc,counts]
  change ∀ w : Fin 4, ∃ (v : Fin 4) (e : Fin 1 → Fin 4) (N : Iso 1)
    (b : R31Faces66.Power) (n : ℕ) (u : Fin 4 → ℕ),
    Function.Injective e ∧ (∀ i, e i ≠ v) ∧
    (∀ j, 0 ≤ N (c j - c v)) ∧ (∀ i, N (c (e i) - c v) = unitVec i) ∧
    b ∈ ({0} : Finset R31Faces66.Power) ∧
    (∀ a ∈ ({0} : Finset R31Faces66.Power), 0 ≤ N (powerZ 1 a - powerZ 1 b)) ∧
    0 < n ∧ ∑ j, u j = n ∧ 0 < u v ∧ ∀ _ : Fin 1, ∑ j, u j * z j = n * z w
  intro w
  by_cases h : w = 3
  · subst w
    refine ⟨3,fun _ => 1,signs (fun _ => true),0,2,![0,0,0,2],
      fun i j _ => Subsingleton.elim i j,fun _ => (by decide : (1 : Fin 4) ≠ 3),
      desc,edge',by simp,?_,by decide,?_,by decide,?_⟩
    · simp
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four,z]
  let u : Fin 4 → ℕ := if w = 0 then ![2,0,0,0] else ![1,0,0,1]
  refine ⟨0,fun _ => 1,LinearEquiv.refl ℤ _,0,2,u,
    fun i j _ => Subsingleton.elim i j,fun _ => (by decide : (1 : Fin 4) ≠ 0),
    asc,edge,by simp,?_,by decide,?_,?_,?_⟩
  · simp
  · unfold u
    split <;> simp [Fin.sum_univ_four]
  · unfold u
    split <;> decide
  · fin_cases w <;> first | contradiction | norm_num [u,z,Fin.sum_univ_four]

theorem legalTest : LegalTest := by
  have dim : dimQ testQ = 1 := rfl
  refine ⟨?_,rfl,middleData,?_,?_⟩
  · simp [Legal,middle,dim]
  · intro data
    obtain ⟨_,_,_,b,_,_,_,_,_,_,hb,_⟩ := data ⟨0,by change 0 < 4; decide⟩
    exact Finset.notMem_empty b hb
  · simp [Legal,dim]

theorem seedGood {d : Datum} {W : List Words} {n : ℕ} {b : Bool}
    (h : GoodSeed d W n b) : SeedTest d False := by
  refine ⟨h.1,?_⟩
  intro f k hk
  obtain ⟨req,away,all⟩ := h.2 f k hk
  refine ⟨req,away,fun r => ⟨realized f _ r,iff_false_intro ?_⟩⟩
  exact (all r).2.2.2.2.1

theorem nearMiss : NearMiss := by
  refine ⟨⟨observeOffGrid.1,?_⟩,observeOffGrid⟩
  intro f k hk
  obtain ⟨req,away,all⟩ := observeOffGrid.2 f k hk
  exact ⟨req,away,fun r => ⟨realized f _ r,iff_true_intro (all r).2.2⟩⟩

theorem tests : Tests :=
  ⟨legalTest,seedGood observeFixed,seedGood observeZero,nearMiss⟩

theorem finalConsumer : FinalConsumer := fun producer => ⟨consumeFan producer,tests⟩

end R31Fan67
end
