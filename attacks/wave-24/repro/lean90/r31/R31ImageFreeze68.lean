import R31Repair67
import R31Centres67
/-! Affine charts of an embedded modification, with the ordered sections restricted
to the torus. No generating equations, tangent complements or minors are supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Image68
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Singular Criterion)
open R31Repair67 (AtImage Image Sq CrossingFibers entryAt ratio grad stack SmallInc)
open R31Centres67 (Split HighRoots HighChildren)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {m d : ℕ} {v : Pivot} {f : Solver} {a : State}

/-- Relative differential in the full residue field of the ambient closed point. -/
def jet (M : Ideal (Small K m)) (p : Small K m) (j : Fin m) : Small K m ⧸ M :=
  Ideal.Quotient.mk M (pderiv j p)

def rowsAt (M : Ideal (Small K m)) (D : Set (Small K m)) :=
  Submodule.span (Small K m ⧸ M) (jet M '' D)

def axes (B : List (Small K m × ℕ)) := B.map Prod.fst
def divisorPowers (B : List (Small K m × ℕ)) :=
  B.map fun z => z.1 ^ (z.2+1)

/-- Equality of Cartier equations in the local ring of the affine chart. -/
def LocallyAssociated (I M : Ideal (Small K m)) [M.IsPrime] (b w : Small K m) : Prop :=
  let π := Ideal.Quotient.mk I
  let U := M.primeCompl.map π
  let j := algebraMap (Small K m ⧸ I) (Localization U)
  ∃ e : Localization U, IsUnit e ∧ j (π b) = e * j (π w)

/-- Smooth chart of relative dimension d, with independent passing branches.
The branch numerators and multiplicities are defined over the point itself. -/
def StrictChart (I : Ideal (Small K m)) (d : ℕ) (b : Small K m) : Prop :=
  Algebra.FormallySmooth K (Small K m ⧸ I) ∧
  ∀ (M : Ideal (Small K m)) [M.IsMaximal], I ≤ M →
    let k := Small K m ⧸ M
    let N := rowsAt M (I : Set (Small K m))
    Module.finrank k N + d = m ∧
    ∃ B : List (Small K m × ℕ), (∀ l ∈ axes B, l ∈ M) ∧
      Module.finrank k (N ⊔ rowsAt M {p | p ∈ axes B} : Submodule k (Fin m → k)) =
        Module.finrank k N + (axes B).length ∧
      LocallyAssociated I M b (divisorPowers B).prod

def PrimeSupport {A : Type} [CommRing A] (j : Small K m →+* A)
    (b : Small K m) (L : List (Small K m)) : Prop :=
  IsDomain A ∧ (∀ l ∈ L, Prime (j l)) ∧
    (Ideal.span {j b}).radical = Ideal.span {j L.prod}

/-- Reduced Cartier support in a local domain, with prime strict branches.
No multiplicities, unit or divisor identity are supplied. -/
def SupportAt (I M : Ideal (Small K m)) [M.IsPrime] (b : Small K m)
    (L : List (Small K m)) : Prop :=
  let π := Ideal.Quotient.mk I
  let U := M.primeCompl.map π
  let A := Localization U
  let j := (algebraMap (Small K m ⧸ I) A).comp π
  PrimeSupport (A := A) j b L

def ReducedChart (I : Ideal (Small K m)) (d : ℕ) (b : Small K m) : Prop :=
  Algebra.FormallySmooth K (Small K m ⧸ I) ∧
  ∀ (M : Ideal (Small K m)) [M.IsMaximal], I ≤ M →
    let k := Small K m ⧸ M
    let N := rowsAt M (I : Set (Small K m))
    Module.finrank k N + d = m ∧
    ∃ L : List (Small K m), (∀ l ∈ L, l ∈ M) ∧
      Module.finrank k (N ⊔ rowsAt M {p | p ∈ L} : Submodule k (Fin m → k)) =
        Module.finrank k N + L.length ∧ SupportAt I M b L

def trim (K : Type) [Field K] (m : ℕ) : RingP K →+* Small K m :=
  eval₂Hom C fun i => if h : i < m then X ⟨i,h⟩ else 0

abbrev rel (α : K) (q : Request) :=
  Ideal.comap (SmallInc K (dimQ q+1)) (ideal α [torusEq q])
abbrev Laurent (α : K) (q : Request) := Small K (dimQ q+1) ⧸ rel α q

def sectionAt (H : List (Laurent α q)) (i : ℕ) : Laurent α q :=
  (H[i/(dimQ q+1)]?.getD 0) *
    Ideal.Quotient.mk (rel α q) (trim K (dimQ q+1) (coordP K (i%(dimQ q+1))))

/-- Restriction from an affine closed image to its schematically dense torus open.
The coordinates are specified before division. -/
def Restricts {T : Type} [CommRing T] (c : K →+* T) (z : ℕ → T)
    (w : T) (I : Ideal (Small K m)) : Prop :=
  let j := algebraMap T (Localization.Away w)
  let π := Ideal.Quotient.mk I
  ∃ ι : (Small K m ⧸ I) →+* Localization.Away w, Function.Injective ι ∧
    (∀ a, ι (π (C a)) = j (c a)) ∧ ∀ i : Fin m, ι (π (X i)) * j w = j (z i.val)

/-- Embedded model input. Ordered generating sections on T, and the affine
ideals of its normalized Segre charts. No coded tape, field or ratio kernel. -/
def Model (α : K) (q : Request) : Prop :=
  ∃ H : List (Laurent α q), Ideal.span {z | z ∈ H} = ⊤ ∧
    ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 →
      sectionAt H (slot q v) ≠ 0 →
      let m := H.length * (dimQ q+1)
      ∃ I : Ideal (Small K m),
        Restricts ((Ideal.Quotient.mk (rel α q)).comp C) (sectionAt H)
          (sectionAt H (slot q v)) I ∧
        ReducedChart I (dimQ q) (trim K m (readP α (boundary q v)))

def AtModel (req : Required f a) : Prop :=
  @Model (observed req).K (observed req).fld (observed req).α (ask a)

def High (P : ∀ {g : Solver} {a : State}, Required g a → Prop) {g : Solver} {b : State} (req : Required g b) :=
  4 ≤ dimQ (ask b) → ¬ Split req → P req
def OnRoots (P : ∀ {g : Solver} {a : State}, Required g a → Prop) :=
  R31Repair67.AtRoots (@High @P)
def OnChildren (P : ∀ {g : Solver} {a : State}, Required g a → Prop) :=
  R31Repair67.AtChildren (@High @P)

def Multiplicities : Prop := ∀ {L : Type} [Field L] {n r : ℕ} {I : Ideal (Small L n)}
  {b : Small L n}, ReducedChart I r b → StrictChart I r b
def Fibres : Prop := ∀ {L : Type} [Field L] {n r : ℕ} {I : Ideal (Small L n)}
  {b : Small L n}, StrictChart I r b → CrossingFibers I r b
def Comparison : Prop := ∀ {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ}
  {β : L} {u : Request}, InputData ι β u → Model β u → Image β u
def Endpoint : Prop := Criterion → R31Centres67.PlaneFallback → R31Centres67.SplitFallback →
  OnRoots @AtModel → OnChildren @AtModel → solveSpec → R31ShiftFreeze66.Full
def Bridge : Prop :=
  (OnRoots @AtModel → OnRoots @AtImage) ∧ (OnChildren @AtModel → OnChildren @AtImage) ∧
  (OnRoots @AtImage → HighRoots) ∧ (OnChildren @AtImage → HighChildren)
def Goal68 : Prop := OnRoots @AtImage ∧ OnChildren @AtImage
def Target : Prop := (Multiplicities ∧ Fibres) ∧ Comparison ∧ Bridge

def testBase : RingP ℚ := (X 0 - 1)^2 + X 1 + X 2
def sampleWord : Poly :=
  [([0,0],[(1,1)]),([0],[(-2,1)]),([],[(1,1)]),([1],[(1,1)]),([2],[(1,1)])]
def sampleQ : Request := ((movingQ 1).1,[],4,(sampleWord,atom 1),0)
def Escapes : Prop := dimQ sampleQ = 4 ∧ R31Centres67.Actual (0:ℚ) sampleQ ∧
  readP (0:ℚ) (graphP sampleQ) = testBase + X 3 ∧
  R31Faces66.Singular (readP (0:ℚ) (graphP sampleQ)) ∧
  ¬ R31Centres67.Arrangement (0:ℚ) sampleQ ∧
  ¬ ∃ L : List (RingP ℚ), testBase = L.prod ∧ ∀ p ∈ L, p.totalDegree ≤ 1
def quad : Small ℚ 1 := X 0 ^ 2 + 1
def DoublePoint : Prop :=
  (∃ M : Ideal (Small ℚ 1), M.IsMaximal ∧ quad ∈ M ∧
    ∀ x : Fin 1 → ℚ, M ≠ RingHom.ker (MvPolynomial.eval x)) ∧
  CrossingFibers (⊥ : Ideal (Small ℚ 1)) 1 (quad ^ 2)
def ZeroPivot : Prop :=
  ∀ (L : Type) [Field L] (τ : RingP ℚ →+* L),
    let H : List (RingP ℚ) := [0,1]
    τ (entryAt H 4 0) = 0 ∧ τ (entryAt H 4 5) ≠ 0 ∧
      ratio τ H 4 0 (X 5) * τ (entryAt H 4 0) ≠ τ (entryAt H 4 5)
def Tests : Prop := Escapes ∧ DoublePoint ∧ ZeroPivot

namespace Freeze
def RootsLiteral (P : ∀ {g : Solver} {b : State}, Required g b → Prop) : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
    ∀ req : Required f (seedState d k), Bad req → ¬ Sq req →
      4 ≤ dimQ (ask (seedState d k)) → ¬ Split req → P req
def ChildrenLiteral (P : ∀ {g : Solver} {b : State}, Required g b → Prop) : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ b ∈ openState (install (payload (false,i))),
    Away b → (¬ ∃ j', j' ∈ execute f (serve service) discriminant b) →
    ∀ req : Required f b, Bad req → ¬ Sq req →
      4 ≤ dimQ (ask b) → ¬ Split req → P req

def Legal : Prop := DoublePoint ∧ R31Centres67.Legal
def Near : Prop := ZeroPivot ∧ R31Centres67.Near
def Consume : Prop := Target → Endpoint
def Direct : Prop := Goal68 → Criterion → R31Centres67.PlaneFallback →
  R31Centres67.SplitFallback → solveSpec → R31ShiftFreeze66.Full
theorem UseTarget (h : Target) : Endpoint :=
  fun good p s r c hs =>
    R31Centres67.application ⟨R31Centres67.roots p s,R31Centres67.children p s⟩ good
      (h.2.2.2.2.1 (h.2.2.1 r)) (h.2.2.2.2.2 (h.2.2.2.1 c)) hs
#check (UseTarget : Consume)
#check (R31Centres67.legal : R31Centres67.Legal)
#check (R31Centres67.near : R31Centres67.Near)
#check (R31Repair67.general : R31Repair67.General)
#check (fun h : OnRoots @AtImage => (h : RootsLiteral @AtImage))
#check (fun h : OnChildren @AtImage => (h : ChildrenLiteral @AtImage))
#check (fun h : RootsLiteral @AtModel => (h : OnRoots @AtModel))
#check (fun h : ChildrenLiteral @AtModel => (h : OnChildren @AtModel))
set_option pp.universes true
set_option pp.explicit true
#print R31Repair67.AtRoots
#print R31Repair67.AtChildren
#print R31Repair67.Remainder
#print R31Repair67.Image
#print R31Repair67.CrossingFibers
#print RootsLiteral
#print ChildrenLiteral
#print High
#print OnRoots
#print OnChildren
#print AtModel
#print Goal68
#print Target
#print Multiplicities
#print ReducedChart
#print SupportAt
#print PrimeSupport
#print Fibres
#print Comparison
#print Bridge
#print Model
#print Restricts
#print StrictChart
#print LocallyAssociated
#print Legal
#print Near
#print Tests
#print ZeroPivot
#print DoublePoint
#print Escapes
#print Consume
#print Direct
#print Endpoint
#print R31ShiftFreeze66.Full
#print UseTarget
#print axioms UseTarget
end Freeze

end R31Image68
end
