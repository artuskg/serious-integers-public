import R31Centres67
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Arrangement68
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion)
open R31Centres67
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : R31Query57.Request}
  {H G : Rows K q} {v : Pivot} {f : Solver} {a : State}

/-- Lifted forms on the homogeneous base. The first argument is the h-coordinate. -/
def lin (p : RingP K) (h : K) (x : ℕ → K) : K :=
  MvPolynomial.eval x p + (h-1) * MvPolynomial.eval (fun _ => 0) p

def locus (n : ℕ) (A : List (RingP K)) : Set (K × (ℕ → K)) :=
  {z | (z.1 ≠ 0 ∨ ∃ i < n, z.2 i ≠ 0) ∧ ∀ p ∈ A, lin p z.1 z.2 = 0}

def axes (K : Type) [Field K] (n : ℕ) : List (RingP K) := 1 :: (List.range n).map X

/-- Mark only proper, nonempty intersections with at least one non-coordinate member.
    A zero product has no active centres. Constants different from zero lift to h. -/
def marked (n : ℕ) (L A : List (RingP K)) : Prop :=
  L.prod ≠ 0 ∧ A ∈ (axes K n ++ L).sublists ∧ (locus n A).Nonempty ∧
  ∃ p ∈ A, (∀ c ∈ axes K n, locus n [p] ≠ locus n [c]) ∧
    ∃ r ∈ A, locus n [p] ≠ locus n [r]

def Schedule (n : ℕ) (L : List (RingP K)) (S : List (List (RingP K))) : Prop :=
  (∀ A ∈ S, marked n L A) ∧
  (∀ A, marked n L A → locus n A ∈ S.map (locus n)) ∧
  (S.map (locus n)).Nodup ∧ S.Pairwise (fun A B => ¬ locus n B ⊆ locus n A)

def splitList (α : K) (q : R31Query57.Request) (L : List (RingP K)) : Prop :=
  readP α q.2.2.2.1.1 = L.prod ∧
  ∀ p ∈ L, p.totalDegree ≤ 1 ∧ ∀ i ∈ p.vars, i < dimQ q - 1

def shrink (q : R31Query57.Request) (p : RingP K) : Small K (dimQ q+1) :=
  rename (restrictIndex (dimQ q)) p

def wordsOf (B : List (RingP K)) : ℕ → List (RingP K)
  | 0 => [1]
  | m+1 => B.flatMap (fun b => (wordsOf B m).map (b * ·))

/-- On h=U=1. The first entry is the distinguished duplicate T times all base X's.
    The fibre has weight D. Every remaining coordinate is dressed to the same twist. -/
def raw (q : R31Query57.Request) (A : List (RingP K)) : List (RingP K) :=
  let n := dimQ q - 1
  let B := axes K n
  let D := degreeP (graphP q)
  let gen := X n :: A.flatMap (fun p => (wordsOf B (D-1)).map (p * ·))
  productX K (dimQ q) :: gen.flatMap (fun z => (wordsOf B n).map (z * ·))

def packet (q : R31Query57.Request) (A : List (RingP K)) : Rows K q :=
  (raw q A).map (shrink q)

def startRows (q : R31Query57.Request) (L : List (RingP K)) : Rows K q :=
  packet q (axes K (dimQ q - 1) ++ L)

def sizeQ (q : R31Query57.Request) (H : Rows K q) := H.length * (dimQ q + 1)

def atRow (q : R31Query57.Request) (G : Rows K q) (k : ℕ) : RingP K :=
  inc (G[k]?.getD 0)

/-- A single list of equations in each old chart, with one common scale on the torus. -/
def Reads (α : K) (q : R31Query57.Request) (H G : Rows K q) (v : Pivot)
    (c : ℕ → RingP K) : Prop :=
  ∀ (E : Type) [Field E] (τ ρ : RingP K →+* E), Ratio α q H v τ ρ →
    ∃ u : E, u ≠ 0 ∧ ∀ j < G.length, ρ (c j) * u = τ (atRow q G j)

def ChartsFor (α : K) (q : R31Query57.Request) (H G : Rows K q) : Prop :=
  ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q + 1 → ∃ c, Reads α q H G v c

def crossSlot (q : R31Query57.Request) (w a k j : ℕ) :=
  (a*w+k)*(dimQ q+1)+j

def joined (w : ℕ) (v : Pivot) (k : ℕ) : Pivot := (v.1*w+k,v.2)

def sliceHom (K : Type) [Field K] (q : R31Query57.Request) (m w k : ℕ) :
    RingP K →+* RingP K :=
  eval₂Hom C fun i => if i < m then
    X (crossSlot q w (i / (dimQ q + 1)) k (i % (dimQ q + 1))) else X i

def numer (q : R31Query57.Request) (m w k : ℕ) (c : ℕ → RingP K) (i : ℕ) : RingP K :=
  let b := i / (dimQ q+1)
  if i < m then X (slot q (b / w,i % (dimQ q+1))) * c (b % w) else X i * c k

def relations (φ : RingP K →+* RingP K) (D : RingP K) (N : ℕ → RingP K)
    (I : Ideal (RingP K)) : Ideal (RingP K) :=
  I.map φ ⊔ Ideal.span (Set.range (fun i => φ D * X i - φ (N i)))

def Saturated (φ : RingP K →+* RingP K) (D : RingP K) (N : ℕ → RingP K)
    (I J : Ideal (RingP K)) : Prop :=
  ∀ p, p ∈ J ↔ ∃ n : ℕ, φ D ^ n * p ∈ relations φ D N I

/-- No restriction to proper image ideals or nonzero generator pivots. -/
def Transform (α : K) (q : R31Query57.Request) (H G : Rows K q) : Prop :=
  ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q + 1 →
    ∀ c, Reads α q H G v c → ∀ k < G.length,
      let φ := sliceHom K q (sizeQ q H) G.length k
      let N := numer q (sizeQ q (tensorRows q H G)) G.length k c
      ∀ I J, ImageIdeal α q H v I →
        ImageIdeal α q (tensorRows q H G) (joined G.length v k) J →
        Saturated φ (c k) N I J

def SequenceLaw (α : K) (q : R31Query57.Request) (H : Rows K q)
    (S : List (Rows K q)) : Prop :=
  ∀ P G T, S = P ++ G :: T →
    let W := grow q H P
    PowerRow q W ∧ PowerRow q G ∧ Extend q W (tensorRows q W G) ∧
    ChartsFor α q W G ∧ Transform α q W G

/-- Geometric continuation only after the specified flat prefix, beginning with
    the orders on the resulting model. -/
def Tail (α : K) (q : R31Query57.Request) (H : Rows K q) : Prop :=
  ∃ (M : Type) (phase : M → Stage) (rows : M → Rows K q) (x : M) (orders : List ℕ),
    rows x = H ∧ phase x = Stage.monomial orders ∧
    (∀ y, phase y ≠ Stage.done →
      ∃ z, Extend q (rows y) (rows z) ∧ Move (phase y) (phase z)) ∧
    (∀ y, phase y = Stage.done → Correction α q (rows y))

def PrefixResult (α : K) (q : R31Query57.Request) (L : List (RingP K))
    (S : List (List (RingP K))) : Prop :=
  let H := startRows q L
  let B := S.map (packet q)
  PowerRow q H ∧ (∀ A ∈ S, (packet q A).map inc = raw q A) ∧
  SequenceLaw α q H B ∧
  PowerRow q (grow q H B) ∧ NoBase α q (grow q H B) ∧
  (Tail α q (grow q H B) →
    Tower α q H ∧ ProjectRows α q ∧ ProjectiveData α q ∧ Simultaneous α q ∧ LocalProblem α q)

def PrefixLaw : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {b : E} {ι : E →+* ℂ} {u : R31Query57.Request},
    InputData ι b u → ∀ L, splitList b u L →
    (∃ S, Schedule (dimQ u - 1) L S) ∧
      ∀ S, Schedule (dimQ u - 1) L S → PrefixResult b u L S

def Remaining : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ∃ L S, splitList r.α (ask a) L ∧ Schedule (dimQ (ask a)-1) L S ∧
        Tail r.α (ask a) (grow (ask a) (startRows (ask a) L) (S.map (packet (ask a))))

def Strong : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ProjectRows r.α (ask a) ∧ Simultaneous r.α (ask a) ∧ LocalProblem r.α (ask a)

def FinalUse : Prop :=
  SplitFallback → PlaneFallback → Criterion → HighRoots → HighChildren →
    solveSpec → R31ShiftFreeze66.Full

def KernelLaw : Prop :=
  ∀ {E : Type} [Field E] (b : E) (u : R31Query57.Request) (W B : Rows E u),
    Transform b u W B ∧ ∀ v : Pivot, ∃! I, ImageIdeal b u W v I

def FactorLaw : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {b : E} {ι : E →+* ℂ} {u : R31Query57.Request},
    InputData ι b u → ∀ L, splitList b u L → ∀ v : Pivot,
    let D := degreeP (graphP u)
    let h : RingP E := X (slot u (v.1,0))
    readP b (graphHom u v) =
      h^(D-L.prod.totalDegree) * (L.map (fun p => homAt u v p.totalDegree p)).prod +
        h^(D-1) * X (liftIndex u v (dimQ u-1))

def InverseLaw : Prop :=
  ∀ {E M : Type} [Field E] [Field M] {b : E} {u : R31Query57.Request}
    (W : Rows E u) (v : Pivot), v.1 < W.length → v.2 < dimQ u + 1 →
    ∀ (τ ρ : RingP E →+* M), Ratio b u W v τ ρ →
    let y := ρ (X (slot u (v.1,0)))
    y * τ (coordP E v.2) = 1 ∧
    ∀ j < dimQ u, ρ (X (slot u (v.1,j+1))) = y * τ (X j)

/-- Direction classes over the blown-up intersection. -/
def Separation : Prop :=
  ∀ {E V W : Type} [Field E] [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (π : V →ₗ[E] W) (A B : Submodule E V),
    LinearMap.ker π ≤ A ⊓ B →
    A.map π ⊓ B.map π = (A ⊓ B).map π ∧
      (LinearMap.ker π = A ⊓ B → ∀ w ∈ A.map π ⊓ B.map π, w = 0)

/-- r is the arbitrary remaining factor, including old boundary powers.
    Passing equations are kept as a list, with repetitions. -/
def Lifted : Prop :=
  ∀ {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    (a : V →ₗ[E] E) (L : List (V →ₗ[E] E)) (e t r : E) (w : V),
    let u := a w * (L.map (fun l => l w)).prod * r
    e*t + a (e • w) * (L.map (fun l => l (e • w))).prod * r =
      e * (t + e^L.length * u) ∧
    (e = 0 → L ≠ [] → t + e^L.length * u = 0 → t = 0) ∧
    (e ≠ 0 → ∀ x : E, x = e * (t + e^L.length * u) → x / e = t + e^L.length * u)

def Padding : Prop :=
  ∀ {E : Type} [Field E] (L : List (RingP E)) (D : ℕ),
    L.prod.totalDegree ≤ D → L.prod ≠ 0 →
    let m := (L.map (fun p => p.totalDegree)).sum
    m ≤ D ∧ ∀ (h : E) (x : ℕ → E),
      h^(D-m) * (L.map (fun p => h^p.totalDegree * MvPolynomial.eval x p)).prod = h^D * MvPolynomial.eval x L.prod

end R31Arrangement68
end
