import R31Tail69
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Refine70
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Star gap peak dropPeak)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Repair67 (SmallInc)
open R31Image68 (trim)
open R31Centres67 (entry)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ}
  {q : R31Query57.Request} {H G : Rows K q} {τ : RingP K →+* F}
def linP (K : Type) [Field K] : RingP K := X 0 - 1
def repeatP (K : Type) [Field K] (n : ℕ) := List.replicate (n+2) (linP K)
def extra (K : Type) [Field K] (q : R31Query57.Request) :=
  block q (linP K * X 1)
def before (q : R31Query57.Request) (n : ℕ) (S : List (List (RingP K))) :=
  let L := repeatP K n
  grow q (grow q (startRows q L) (S.map (packet q))) (strips q L)
def XX (t : RingP K →+* F) := t (X 0)
def YY (t : RingP K →+* F) := t (X 1)
def BB (t : RingP K →+* F) := t (X 2)
def TT (t : RingP K →+* F) := t (X 3)
def PP (t : RingP K →+* F) := XX t - 1
def VV (t : RingP K →+* F) := PP t / YY t
def ZZ (t : RingP K →+* F) := TT t / PP t
def WW (t : RingP K →+* F) := PP t ^ 2 / TT t
def SS (t : RingP K →+* F) := XX t * BB t
def bareCoords (t : RingP K →+* F) := [YY t,VV t,ZZ t,WW t,BB t - 1]
def coords (t : RingP K →+* F) (k : ℕ) : Fin 4 → F :=
  if k = 0 then ![ZZ t, YY t / ZZ t, VV t, BB t - 1]
  else ![YY t, ZZ t / YY t, WW t, BB t - 1]

/-- The field point and the *finite* contraction of every original image ideal.
    Testing containment in all K-subrings over 1/s specifies the generated algebra. -/
def Contract (α : K) (q : R31Query57.Request) (H : Rows K q) (i : ℕ)
    (t ρ : RingP K →+* F) (U : List F) : Prop :=
  i < H.length ∧ Ratio α q H (i,0) t ρ ∧
  (∃ J, ImageIdeal α q H (i,0) J) ∧
  (∀ J, ImageIdeal α q H (i,0) J → (1 : RingP K) ∉ J ∧
    Ideal.comap (SmallInc K (sizeQ q H)) J =
      RingHom.ker (ρ.comp (SmallInc K (sizeQ q H)))) ∧
  ∀ A : Subring F, (∀ c, t (C c) ∈ A) → (SS t)⁻¹ ∈ A →
    ((∀ j < sizeQ q H, ρ (X j) ∈ A) ↔ ∀ u ∈ U, u ∈ A)

def opp {R : Type} [CommRing R] (n k : ℕ) (c u d : R) : R :=
  (c*u*d)^n * (if k = 0 then u*d else d)
def polar (K : Type) [Field K] (n k : ℕ) : Small K 4 := opp n k (X 0) (X 1) (X 2)
def locusUnit {R : Type} [CommRing R] (c u d a : R) := (1+c*u*d)*(1+a)
/-- Independent cotangent vectors over every extension, including at ratio -1.
    Only coefficients supported on passing axes are permitted. -/
def Test (K : Type) [Field K] (n k : ℕ) : Prop :=
  ∀ {E : Type} [Field E] (f : Small K 4 →+* E),
    let c := f (X 0)
    let u := f (X 1)
    let d := f (X 2)
    let s := locusUnit c u d (f (X 3))
    s ≠ 0 →
    ((s * (c^3*u^2*d) = 0 ↔ c = 0 ∨ u = 0 ∨ d = 0) ∧
    ∀ (l : Fin 4 → E) (b : E), l 3 = 0 → (∀ i, l i * f (X i) = 0) →
      b * (1 + f (polar K n k)) = 0 →
      (∀ i, l i + b * f (pderiv i (polar K n k)) = 0) → l = 0 ∧ b = 0)

def Chart (α : K) (q : R31Query57.Request) (n : ℕ) (H : Rows K q)
    (i : ℕ) (t : RingP K →+* F) (k : ℕ) : Prop :=
  let B := tensorRows q H (extra K q)
  let j := i*2+k
  let V := tensorRows q B (block q (repeatP K n).prod)
  let e := coords t k
  let c := e 0
  let u := e 1
  let d := e 2
  Function.Injective (eval₂Hom (t.comp C) e) ∧
  (if k = 0 then YY t = c*u ∧ WW t = u*d else ZZ t = c*u ∧ VV t = u*d) ∧
  SS t = locusUnit c u d (e 3) ∧
  (∃ ρ : RingP K →+* F, Contract α q V (j*2) t ρ [c,u,d,e 3] ∧
    ρ (X (slot q ((i*2+(1-k))*2,0))) = u ∧
    ρ (readP α (divisorP q (j*2,0))) = SS t * (c^3*u^2*d) ∧
    ρ (other q (j,0) 0) = PP t ^ n * WW t ∧
    ρ (other q (j,0) 0) = opp n k c u d) ∧ Test K n k

def LocalGoal : Prop :=
  ∀ {K : Type} [Field K] {α : K} {σ : K →+* ℂ} {q : R31Query57.Request},
    Isolates (fieldQ q) (σ α) → dimQ q = 4 → ∀ n (S : List (List (RingP K))),
    Schedule 3 (repeatP K n) S →
    PowerRow q (extra K q) ∧
    atRow q (extra K q) 0 = X 0 * X 1 * X 2 * X 3 ∧
    atRow q (extra K q) 1 = X 0 * X 1 * X 2 * (linP K * X 1) ∧
    ∃ (F : Type) (_ : Field F) (t : RingP K →+* F),
      RingHom.ker t = ideal α [torusEq q] ∧ SS t ≠ 0 ∧ ZZ t * WW t = YY t * VV t ∧
      let H := before q n S
      ∃ i, (∃ ρ, Contract α q (tensorRows q H (block q (repeatP K n).prod))
        (i*2) t ρ (bareCoords t)) ∧ ∀ k < 2, Chart α q n H i t k
abbrev Ray := ℕ × (ℕ → ℤ)
abbrev Cell := Finset Ray
abbrev Cover := Finset Cell
abbrev Pair := Ray × Ray
open scoped Classical
def ordAt (i : ℕ) (a : Ray) := a.2 i
def corners (D : Cover) (i : ℕ) : Finset Pair :=
  D.biUnion fun U => (U ×ˢ U).filter (fun e => 0 < ordAt i e.1 ∧ ordAt i e.2 < 0)
def weight (i : ℕ) (e : Pair) : ℕ :=
  let a := (ordAt i e.1).natAbs
  let b := (ordAt i e.2).natAbs
  (max a b)^2 + min a b
def highest (D : Cover) (i : ℕ) (e : Pair) : Prop :=
  e ∈ corners D i ∧ ∀ f ∈ corners D i, weight i f ≤ weight i e
def exceptional (D : Cover) (e : Pair) : Ray :=
  ((D.biUnion id).sup Prod.fst + 1, fun i => ordAt i e.1 + ordAt i e.2)
def subdivide (D : Cover) (e : Pair) : Cover :=
  let w := exceptional D e
  D.biUnion fun U => if e.1 ∈ U ∧ e.2 ∈ U then
    {insert w (U.erase e.1),insert w (U.erase e.2)} else {U}
def Step (D E : Cover) : Prop := ∃ i e, highest D i e ∧ E = subdivide D e
def Comparable (D : Cover) (i : ℕ) : Prop := ∀ U ∈ D,
  (∀ a ∈ U, 0 ≤ ordAt i a) ∨ (∀ a ∈ U, ordAt i a ≤ 0)
def Simultaneous : Prop :=
  ∀ D : Cover, ∀ tasks : List ℕ, ∃ E, Relation.ReflTransGen Step D E ∧
    (∀ i, Comparable D i → Comparable E i) ∧ ∀ i ∈ tasks, Comparable E i
def PowerList (q : R31Query57.Request) (B : List (Rows K q)) :=
  ∀ G ∈ B, PowerRow q G
/-- All proper nonempty projective intersections of the fixed linear list.
    The order is used only for fresh integer identifiers. -/
def flats (n : ℕ) (L : List (RingP K)) : Finset (Set (K × (ℕ → K))) :=
  (((axes K n ++ L).sublists.toFinset.image (locus n)).filter
    fun X => X.Nonempty ∧ X ≠ locus n [])
def pencils (q : R31Query57.Request) (L : List (RingP K)) (i : ℕ) : List (RingP K) :=
  let D := degreeP (graphP q)
  let A := L.take i
  if i = 0 then List.replicate (D-1) 1 else
    List.replicate (D - A.prod.totalDegree) 1 ++ A.filter (fun p => decide (p.totalDegree ≠ 0))
def ordersAt (q : R31Query57.Request) (L : List (RingP K)) (Z : Set (K × (ℕ → K))) (i : ℕ) : ℤ :=
  1 - (((pencils q L i).filter (fun p => decide (Z ⊆ locus (dimQ q-1) [p]))).length : ℤ)
def arrangement (q : R31Query57.Request) (L : List (RingP K)) : Cover :=
  let T := flats (dimQ q - 1) L
  let f := fun Z => (T.toList.idxOf Z + 1, ordersAt q L Z)
  let chains := T.powerset.filter (fun U => ∀ X ∈ U, ∀ Y ∈ U, X ⊆ Y ∨ Y ⊆ X)
  chains.image fun U => insert (0,fun _ => (1:ℤ)) (U.image f)
def jobs (K : Type) [Field K] (L : List (RingP K)) := List.range (L.length + 1)
/-- Realization of the fixed arrangement. The invariant binds every cell to
    one common list of actual rows. A step includes both children on all affected cells. -/
def Geometry (α : K) (q : R31Query57.Request) (W : Rows K q) (L : List (RingP K)) : Prop :=
  let D := arrangement q L
  let tasks := jobs K L
  ∃ (I : Cover → List (Rows K q) → Prop),
    (∃ B, PowerList q B ∧ I D B) ∧
    (∀ E B, I E B → ∀ i e, highest E i e →
      ∃ G, PowerRow q G ∧ I (subdivide E e) (B ++ [G])) ∧
    ∀ E B, I E B → (∀ i ∈ tasks, Comparable E i) →
      EndFrames α q (grow q W (strips q L ++ B)) L.prod
def Bridge : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ∀ L S, splitList r.α (ask a) L → Schedule (dimQ (ask a)-1) L S →
        Geometry r.α (ask a) (grow (ask a) (startRows (ask a) L)
          (S.map (packet (ask a)))) L
end R31Refine70
end
