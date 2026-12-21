import R31Faces66
import R31Shift66
import R31ShiftFreeze66
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Centres67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData ResidualRoots ResidualChildren Criterion)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {f : Solver} {a : State}

/- Row-major Segre coordinates, without the choice of a word or an equation tape. -/
abbrev Rows (K : Type) [Field K] (q : Request) := List (Small K (dimQ q + 1))

def segre (q : Request) (H : Rows K q) : List (RingP K) :=
  (H.map inc).flatMap fun z => z :: (List.range (dimQ q)).map (fun i => z * X i)

def entry (q : Request) (H : Rows K q) (j : ℕ) := (segre q H)[j]?.getD 0

def NoBase (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∀ J : Ideal (RingP K), J.IsPrime → readP α (torusEq q) ∈ J →
    ∃ z ∈ H, inc z ∉ J

def tensorRows (q : Request) (H G : Rows K q) : Rows K q :=
  H.flatMap fun z => G.map (fun w => z * w)

def grow (q : Request) (H : Rows K q) (L : List (Rows K q)) : Rows K q :=
  L.foldl (tensorRows q) H

/-- A field point of a dehomogenized graph image. The tail variables are arbitrary.
    The variables of the torus need not be generic. -/
def Ratio (α : K) (q : Request) (H : Rows K q) (v : Pivot)
    (τ ρ : RingP K →+* F) : Prop :=
  τ (readP α (torusEq q)) = 0 ∧ τ (entry q H (slot q v)) ≠ 0 ∧
  (∀ c, ρ (C c) = τ (C c)) ∧
  ∀ i < H.length * (dimQ q+1), ρ (X i) * τ (entry q H (slot q v)) = τ (entry q H i)

def ImageIdeal (α : K) (q : Request) (H : Rows K q) (v : Pivot)
    (I : Ideal (RingP K)) : Prop :=
  ∀ p, p ∈ I ↔ ∀ (L : Type) [Field L] (τ ρ : RingP K →+* L),
    Ratio α q H v τ ρ → ρ p = 0

def OnImages (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q + 1 →
    ∀ I : Ideal (RingP K), ImageIdeal α q H v I → (1 : RingP K) ∉ I →
    LocalData I (H.length * (dimQ q + 1)) (dimQ q) (readP α (boundary q v))

def ProjectRows (α : K) (q : Request) : Prop :=
  ∃ H : Rows K q, H ≠ [] ∧ NoBase α q H ∧ OnImages α q H

def Simultaneous (α : K) (q : Request) : Prop :=
  ∃ H : Rows K q, H ≠ [] ∧ spanOne α q H ∧
    ∃ (L : Type) (_ : Field L) (τ : RingP K →+* L),
      RingHom.ker τ = ideal α [torusEq q] ∧
      ∀ h e : Polys, h.map (readP α) = H.map inc →
        let t : Spec := ((h,e),[],0)
        Closure α q t → ∀ v ∈ pivots q t,
        let I := ideal α (baseI q t v)
        ImageIdeal α q H v I ∧ ((1 : RingP K) ∉ I →
          (∃ ρ : RingP K →+* L, Ratio α q H v τ ρ ∧ RingHom.ker ρ = I) ∧
          LocalData I (widthQ q t) (dimQ q) (readP α (boundary q v)))

def ProjectionLaw : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] {β : L} {ι : L →+* ℂ} {u : Request},
    InputData ι β u → (ProjectRows β u ↔ ProjectiveData β u) ∧
      (ProjectRows β u → Simultaneous β u ∧ LocalProblem β u)

/-- A product of affine linear factors over the observed field. Repetitions,
    coordinate factors and constants are allowed. Homogenization may add h's. -/
def Arrangement (α : K) (q : Request) : Prop :=
  ∃ L : List (RingP K), readP α q.2.2.2.1.1 = L.prod ∧
    ∀ p ∈ L, p.totalDegree ≤ 1 ∧ ∀ i ∈ p.vars, i < dimQ q - 1

def Split (req : Required f a) : Prop :=
  @Arrangement (observed req).K (observed req).fld (observed req).α (ask a)

def Covered (req : Required f a) : Prop := dimQ (ask a) = 3 ∨ Split req

def Actual (α : K) (q : Request) : Prop :=
  3 ≤ dimQ q ∧ 1 ≤ degreeP (graphP q) ∧
  (readP α (graphP q)).totalDegree ≤ degreeP (graphP q) ∧
  readP α (graphP q) = readP α q.2.2.2.1.1 + X (dimQ q - 1) ∧
  pderiv (dimQ q - 1) (readP α (graphP q)) = 1 ∧
  Good (dimQ q - 2) q.2.2.2.1.1

def Projection : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → Covered req →
      let r := observed req
      letI := r.fld
      Actual r.α (ask a) → ProjectRows r.α (ask a)

def PlaneFallback : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 →
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a)

def SplitFallback : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → 4 ≤ dimQ (ask a) → Split req →
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a)

def HighRoots : Prop := ∀ f : Solver, Partrec f → Positive f →
  ∀ (d : Datum) (k : ℕ), live d = true → k < period56 d → Away (seedState d k) →
    (¬ ∃ j, j ∈ execute f (serve service) discriminant (seedState d k)) →
    ∀ req : Required f (seedState d k), Bad req → 4 ≤ dimQ (ask (seedState d k)) →
      ¬ Split req → Here req

def HighChildren : Prop := ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ j ∈ runOnce f (serve service) discriminant (install (payload t)),
  ∀ i ∈ (Ready.run (planOf j)).2, ∀ a ∈ openState (install (payload (false,i))),
    Away a → (¬ ∃ j', j' ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → 4 ≤ dimQ (ask a) → ¬ Split req → Here req

def Reduction : Prop :=
  (ResidualRoots ↔ HighRoots) ∧ (ResidualChildren ↔ HighChildren)

def Application : Prop := Criterion → HighRoots → HighChildren → solveSpec → R31ShiftFreeze66.Full

def FullTarget : Prop := PlaneFallback ∧ SplitFallback ∧ Reduction ∧ Application
def Legal : Prop := ∀ f : Solver, live R31Faces66.offGrid = true ∧
  0 < period56 R31Faces66.offGrid ∧ Away (seedState R31Faces66.offGrid 0) ∧
  ∃ req : Required f (seedState R31Faces66.offGrid 0),
    Bad req ∧ dimQ (ask (seedState R31Faces66.offGrid 0)) = 3
def Near : Prop := ∀ f : Solver, live R31Faces66.fixed = true ∧
  0 < period56 R31Faces66.fixed ∧ Away (seedState R31Faces66.fixed 0) ∧
  ∃ req : Required f (seedState R31Faces66.fixed 0),
    ¬ Bad req ∧ dimQ (ask (seedState R31Faces66.fixed 0)) = 3

/- Adapted local charts. 'none' indexes the fibre. The remaining tangential
   coordinates are parameters of B and may be taken in the coefficient ring. -/
section Local
variable {ι R : Type} [Fintype ι] [CommRing R]

def scaleDir (e : R) (w : Option ι → R) : Option ι → R := fun j => e * w j
def fibre (w : Option ι → R) := w none
def base (w : Option ι → R) : ι → R := fun i => w (some i)
def value (B : ι → (ι → R) → R) (u : ι → R) : R := ∑ i, u i * B i u
def remnant (B : ι → (ι → R) → R) (e : R) (w : Option ι → R) : R :=
  ∑ i, base w i * B i (base (scaleDir e w))
def strict (B : ι → (ι → R) → R) (e : R) (w : Option ι → R) := fibre w + remnant B e w

def Substitution : Prop :=
  ∀ {ι R : Type} [Fintype ι] [CommRing R] (B : ι → (ι → R) → R) (e : R)
    (w : Option ι → R),
    value B (base (scaleDir e w)) = e * remnant B e w ∧
    fibre (scaleDir e w) + value B (base (scaleDir e w)) = e * strict B e w ∧
    (∀ k, base w k = 1 → base (scaleDir e w) k = e) ∧
    (fibre w = 1 → fibre (scaleDir e w) = e ∧ strict B e w = 1 + remnant B e w)

def Overlap : Prop :=
  ∀ {ι R : Type} [Fintype ι] [CommRing R] (B : ι → (ι → R) → R) (e : R)
    (w : Option ι → R) (c : Rˣ) (k : Option ι), w k = c →
      let w' := scaleDir (↑c⁻¹ : R) w
      w' k = 1 ∧ scaleDir (e*c) w' = scaleDir e w ∧ scaleDir (↑c : R) w' = w ∧
      remnant B (e*c) w' = ↑c⁻¹ * remnant B e w ∧
      strict B (e*c) w' = ↑c⁻¹ * strict B e w

def TorusInverse : Prop :=
  ∀ {ι R : Type} [CommRing R] (z : Option ι → R), IsUnit (fibre z) →
    ∃! w : Option ι → R, fibre w = 1 ∧ scaleDir (fibre z) w = z

def Transverse : Prop :=
  ∀ {ι L : Type} [Fintype ι] [DecidableEq ι] [Field L] (B : ι → (ι → L) → L)
    (w : Option ι → L), fibre w = 1 → strict B 0 w = 0 →
    ∃ i, base w i ≠ 0 ∧ B i (fun _ => 0) ≠ 0 ∧
      ∀ δ : L, strict B 0 (fun j => w j + if j = some i then δ else 0) =
        δ * B i (fun _ => 0)

def Orders : Prop :=
  ∀ {R : Type} [CommRing R] [IsDomain R] (e g h : R) (m : ℕ),
    e ≠ 0 → e * g = e^(m+1) * h →
    g = e^m * h ∧ ∀ J : Ideal R, J.IsPrime →
      (g ∈ J ↔ h ∈ J ∨ (0 < m ∧ e ∈ J))

def LocalLaws := Substitution ∧ Overlap ∧ TorusInverse ∧ Transverse ∧ Orders
end Local

/- Twice the arithmetic genus margin is A² + A.K + 2b.
   Contact weight is the sum over geometric points. Multiplicities in the last
   phase count prime components over the ground field. -/
inductive Stage
  | plane (b : ℕ) (sq can : ℤ)
  | flats (n : ℕ)
  | contacts (cost : ℕ)
  | monomial (orders : List ℕ)
  | done

open Stage in
inductive Move : Stage → Stage → Prop
  | singular (b d m : ℕ) (s k : ℤ) (hd : 0 < d) (hm : 2 ≤ m)
      (lower : 0 ≤ (s - (d:ℤ)*m^2) + (k + (d:ℤ)*m) + 2*b) :
      Move (plane b s k) (plane b (s - (d:ℤ)*m^2) (k + (d:ℤ)*m))
  | smooth (b : ℕ) (s k : ℤ) (w : ℕ) : Move (plane b s k) (contacts w)
  | flat (n : ℕ) : Move (flats (n+1)) (flats n)
  | arranged (L : List ℕ) : Move (flats 0) (monomial L)
  | tangent (r d m : ℕ) (hd : 0 < d) (hm : 2 ≤ m) :
      Move (contacts (r+d*(2*m+1))) (contacts (r+d*(2*m)))
  | crossing (r d m : ℕ) (hd : 0 < d) (hm : 2 ≤ m) :
      Move (contacts (r+d*(2*(m+1)))) (contacts (r+d*(2*m)))
  | ordinary (r d : ℕ) (hd : 0 < d) : Move (contacts (r+d*4)) (contacts r)
  | adapted (L : List ℕ) : Move (contacts 0) (monomial L)
  | strip (L R : List ℕ) (m : ℕ) :
      Move (monomial (L ++ (m+1)::R)) (monomial (L ++ m::R))
  | finished (L : List ℕ) (h : L.sum = 0) : Move (monomial L) done

def Descent : Prop :=
  ∀ {M : Type} (phase : M → Stage) (blow : M → M → Prop),
    (∀ x, phase x ≠ Stage.done → ∃ y, blow x y ∧ Move (phase x) (phase y)) →
    ∀ x, ∃ y, Relation.ReflTransGen blow x y ∧ phase y = Stage.done

def Cusp : Prop :=
  (∀ {R : Type} [CommRing R] (u w a b t : R),
    u*t + ((u*w)^2-u^3) = u*(t+u*(w^2-u)) ∧
    w*t + w*a*(w^2-w*a) = w*(t+w*a*(w-a)) ∧
    w*t + w*(w*b)*(w-w*b) = w*(t+w^2*b*(1-b)) ∧
    (u*w)^2-u^3 = u^2*(w^2-u) ∧
    w*t + (w^2-(w*a)^3) = w*(t+w*(1-w*a^3)) ∧
    u*t + u*((u*w)^2-u) = u*(t+u*(u*w^2-1)) ∧
    a*t + (a*b)*a*((a*b)-a) = a*(t+a^2*b*(b-1)) ∧
    t + ((t*w)^2-(t*u)^3) = t*(1+t*w^2-t^2*u^3) ∧
    t + t*u*((t*w)^2-t*u) = t*(1+t*u*(t*w^2-u)) ∧
    t + (t*w)*(t*a)*(t*w-t*a) = t*(1+t^2*w*a*(w-a)) ∧
    w^2*b*(1-b) = w*(w*(b*(1-b))) ∧
    t+t*b = t*(1+b)) ∧
  Relation.ReflTransGen Move (.plane 1 9 (-9)) .done

def ClosedCentre : Prop :=
  (∀ x : ℚ, x^2 + 1 ≠ 0) ∧ Complex.I ≠ -Complex.I ∧
  (∀ x : ℂ, x^2 + 1 = 0 ↔ x = Complex.I ∨ x = -Complex.I) ∧
  Move (.plane 1 36 (-18)) (.plane 1 28 (-14))

def Misses : Prop :=
  (∃ v w : Fin 2 → ℚ, v ≠ w ∧ v 0 = 1 ∧ w 0 = 1 ∧
    ((fun i => (0:ℚ)*v i), (1:ℚ)) = ((fun i => (0:ℚ)*w i), (1:ℚ))) ∧
  (∀ e t : ℚ, e = 0 → 1 + e*t + e^2 ≠ 0)

/- A finite projective row construction. Old coordinates times homogeneous
   generators represent the closed graph of a blowup. A tensor step records a
   generator which is a character on the original torus. Phase changes may keep H. -/
def PowerRow (q : Request) (H : Rows K q) : Prop :=
  ∃ z ∈ H, ∃ n : ℕ, inc z = productX K (dimQ q) ^ n

def Extend (q : Request) (H H' : Rows K q) : Prop :=
  H' = H ∨ ∃ G : Rows K q, PowerRow q G ∧ H' = tensorRows q H G

def Correction (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∃ (V Λ : Type) (valOf : Λ → ℤ) (edges : V → Finset (R31Faces66.Edge Λ))
    (rows : V → Rows K q) (start : V),
    rows start = H ∧
    (∀ x, ∀ e ∈ edges x, 0 < valOf e.1 ∧ valOf e.2 < 0) ∧
    (∀ x, ∀ e ∈ edges x, ∃ y, Extend q (rows x) (rows y) ∧
      R31Faces66.Star valOf (edges x) (edges y) e) ∧
    (∀ x, edges x = ∅ → OnImages α q (rows x))

def Tower (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∃ (M : Type) (phase : M → Stage) (rows : M → Rows K q) (start : M),
    rows start = H ∧
    (∀ x, phase x ≠ Stage.done →
      ∃ y, Extend q (rows x) (rows y) ∧ Move (phase x) (phase y)) ∧
    (∀ x, phase x = Stage.done → Correction α q (rows x))

def TowerLaw : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] {β : L} {ι : L →+* ℂ} {u : Request},
    InputData ι β u → ∀ H : Rows L u, PowerRow u H → Tower β u H →
    (∃ G : List (Rows L u), (∀ W ∈ G, PowerRow u W) ∧
      PowerRow u (grow u H G) ∧ spanOne β u (grow u H G) ∧ OnImages β u (grow u H G)) ∧
    ProjectRows β u ∧ Simultaneous β u ∧ LocalProblem β u

def Milestone : Prop :=
  LocalLaws ∧ Descent ∧ Cusp ∧ ClosedCentre ∧ Misses ∧ ProjectionLaw ∧ TowerLaw ∧
  (Projection ↔ PlaneFallback ∧ SplitFallback) ∧ (Projection → FullTarget)

end R31Centres67
end
