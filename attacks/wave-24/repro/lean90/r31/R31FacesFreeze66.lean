import R31Join65
import R31Lift65
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Faces66
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Assembly64 (OtherRequests)
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {f : Solver} {a : State}

abbrev Power := ℕ →₀ ℕ
def wt (w : ℕ → ℤ) (e : Power) : ℤ := e.sum fun i n => (n : ℤ) * w i

def Dep (S : Finset Power) (b : Power → F) : Prop :=
  (∑ e ∈ S, b e) = 0 ∧ ∀ i : ℕ, (∑ e ∈ S, b e * (e i : F)) = 0

def Independent (g : RingP K) : Prop :=
  ∀ (E : Type) [Field E] (_ : K →+* E) (S : Finset Power), S ⊆ g.support →
    ∀ b : Power → E, Dep S b → ∀ e ∈ S, b e = 0

def Singular (g : RingP K) : Prop :=
  ∃ (w : ℕ → ℤ) (c : ℤ) (S : Finset Power), S.Nonempty ∧ S ⊆ g.support ∧
    (∀ e ∈ g.support, c ≤ wt w e ∧ (wt w e = c → e ∈ S)) ∧
    (∀ e ∈ S, wt w e = c) ∧
    ∃ (E : Type) (_ : Field E) (φ : K →+* E) (x : ℕ → E), (∀ i, x i ≠ 0) ∧
      Dep S (fun e => φ (g.coeff e) * e.prod (fun i n => x i ^ n))

def Bad (req : Required f a) : Prop :=
  let r := observed req
  letI := r.fld
  Singular (readP r.α (graphP (ask a)))

def Legal (q : Request) (W : List Words) : Prop :=
  W ≠ [] ∧ ∀ w ∈ W, ∀ i ∈ w, i < dimQ q

def monW (K : Type) [Field K] (w : Words) : RingP K := (w.map X).prod
def columns (q : Request) (W : List Words) : List Words :=
  W.flatMap fun w => w :: (List.range (dimQ q)).map (fun i => w ++ [i])

def Normal (α : K) (q : Request) (s : Spec) : Prop :=
  ∃ (E : Type) (_ : Field E) (τ : RingP K →+* E), RingHom.ker τ = ideal α [torusEq q] ∧
    (∀ j < widthQ q s, U τ α q s j ≠ 0) ∧
    ∀ v ∈ pivots q s, ∃ ρ : RingP K →+* E,
      (∀ c, ρ (C c) = τ (C c)) ∧
      (∀ j < widthQ q s, ρ (X j) = U τ α q s j / U τ α q s (slot q v)) ∧
      RingHom.ker ρ = ideal α (baseI q s v)

def Pack (α : K) (q : Request) (W : List Words) (s : Spec) : Prop :=
  (∀ p ∈ s.1.1, Fits (dimQ q+1) p) ∧ s.1.1.map (readP α) = W.map (monW K) ∧
  Closure α q s ∧ widthQ q s = W.length * (dimQ q+1) ∧
  (pivots q s).length = widthQ q s ∧
  (embedP q s).map (readP α) = (columns q W).map (monW K) ∧ Normal α q s

def Menu (α : K) (q : Request) (W : List Words) : Prop :=
  ∃ H : List (Small K (dimQ q+1)), H ≠ [] ∧ spanOne α q H ∧ H.map inc = W.map (monW K) ∧
    ∃ h e : Polys, Pack α q W ((h,e),[],0)

/-- Local polynomial data in the ordinary ambient ring. The two divisibilities
    live in the normalized ring after clearing powers of D. -/
def LocalData (I : Ideal (RingP K)) (m d : ℕ) (B : RingP K) : Prop :=
  ∀ J : Ideal (RingP K), J.IsPrime → I ≤ J →
    ∃ (D : RingP K) (R L T : List (RingP K)),
      D ∉ J ∧ R.length + d = m ∧ (L ++ T).length = d ∧
      (∀ p ∈ D :: (R ++ (L ++ T)), ∃ z : Small K m, inc z = p) ∧
      (∀ p ∈ R, p ∈ I) ∧
      (∀ p ∈ I, ∃ n : ℕ, D^n * p ∈ Ideal.span {z | z ∈ R}) ∧
      (∀ P : Ideal (RingP K), P.IsPrime → I ≤ P → D ∉ P →
        let A := RingP K ⧸ P
        let x : ℕ → A := fun i => Ideal.Quotient.mk P (X i)
        ∀ y : ℕ → A, (∀ p ∈ R ++ (L ++ T),
          aeval (R31Model59.tangent x y) p = aeval (R31Model59.tangent x (fun _ => 0)) p) →
          ∀ i < m, y i = 0) ∧
      (∃ (n : ℕ) (u : RingP K), D^n * B - u * L.prod ∈ I) ∧
      (∃ (n k : ℕ) (u : RingP K), D^n * L.prod^k - u * B ∈ I)

def Charts (α : K) (q : Request) : Prop :=
  ∃ W : List Words, Legal q W ∧
    ∀ h e : Polys, let s : Spec := ((h,e),[],0)
      Pack α q W s → ∀ v ∈ pivots q s,
        LocalData (ideal α (baseI q s v)) (widthQ q s) (dimQ q) (readP α (boundary q v))

def SiteStep : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] {β : L} {ι : L →+* ℂ} {u : Request},
    InputData ι β u → Charts β u → LocalProblem β u

def NewtonStep : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, ¬ Bad req →
    @Charts (observed req).K (observed req).fld (observed req).α (ask a)

def Criterion : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, ¬ Bad req → Here req

def List12 : List Words := [[],[2],[1]]
def List24 : List Words := [[2],[0],[0,2],[0,1],[0,0],[0,0,1]]
def fixed := Example.datum
def zeroD := Moving.datum 0
def offGrid := dataOf Moving.coeffs (Moving.seq 1 1) 0

def GoodSeed (d : Datum) (W : List Words) (n : ℕ) (moving : Bool) : Prop :=
  live d = true ∧ ∀ (f : Solver) (k : ℕ), k < period56 d →
    Required f (seedState d k) ∧ Away (seedState d k) ∧
    ∀ req : Required f (seedState d k),
      let r := observed req
      letI := r.fld
      let q := ask (seedState d k)
      let g := readP r.α (graphP q)
      dimQ q = 3 ∧
      g = (if moving then C (Moving.P : r.K) * X 0 * (1 + X 1) else 1 + X 1) + X 2 ∧
      readP r.α q.2.2.2.1.2 = (if moving then C (Moving.P : r.K) * X 0 * X 1 else X 1) ∧
      Independent g ∧ ¬ Bad req ∧ W.length * (dimQ q + 1) = n ∧ Menu r.α q W

def Miss : Prop :=
  live offGrid = true ∧ ∀ (f : Solver) (k : ℕ), k < period56 offGrid →
    Required f (seedState offGrid k) ∧ Away (seedState offGrid k) ∧
    ∀ req : Required f (seedState offGrid k),
      let r := observed req
      letI := r.fld
      let q := ask (seedState offGrid k)
      dimQ q = 3 ∧ readP r.α (graphP q) =
        (C (Moving.P : r.K) * X 0 - 1) * (1 + X 1) + X 2 ∧ Bad req

def ResidualRoots : Prop := ∀ f : Solver, Partrec f → Positive f →
  ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
    ∀ req : Required f (seedState d k), Bad req → Here req

def ResidualChildren : Prop := ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ a ∈ openState (install (payload (false,i))),
    Away a → (¬ ∃ j', j' ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → Here req

def FinalUse : Prop := NewtonStep → NineInput → OtherMoving →
    ResidualRoots → ResidualChildren → solveSpec → Result

def StrongUse : Prop := NewtonStep → NineInput → OtherMoving →
    ResidualRoots → ResidualChildren → solveSpec →
    Result ∧ ∃ f : Solver, Partrec f ∧
      (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
        ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
      R31Assembly64.Assembly f ∧ AllAt f ∧ R31Assembly64.Remaining f ∧
      (let r := observed (live_request f 1)
       letI := r.fld
       LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
      (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r)

def Target : Prop :=
  (∀ {L : Type} [Field L] {g : RingP L}, Independent g → ¬ Singular g) ∧
  (∀ {L : Type} [Field L] [NumberField L] {β : L} {ι : L →+* ℂ} {u : Request},
    InputData ι β u → ∀ W, Legal u W → Menu β u W) ∧
  GoodSeed fixed List12 12 false ∧ GoodSeed zeroD List24 24 true ∧ Miss ∧
  SiteStep ∧ (NewtonStep → Criterion) ∧
  (Criterion → (Roots ↔ ResidualRoots) ∧ (Children ↔ ResidualChildren) ∧
    (OtherRequests ↔ OtherMoving ∧ ResidualRoots ∧ ResidualChildren)) ∧ FinalUse ∧ StrongUse

def FullGoal : Prop := Criterion ∧ Roots ∧ Children

def Consume := Target → FinalUse ∧ StrongUse

#check (GoodSeed fixed List12 12 false)
#check (GoodSeed zeroD List24 24 true)
#check Miss
#check FullGoal
#check Target
#check (Target → FinalUse ∧ StrongUse)
#check Consume
#check R31Join65.apply_reduced
end R31Faces66
end
