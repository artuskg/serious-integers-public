import R31Rows69
import R31Model69
import R31Arrangement68

/-! Affine data before choosing generators of the image ideal. -/
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Seven70
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69
open R31Repair67 (Sq)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
open R31Model69 (Strict scalar column poly)
variable {K F T A : Type} [Field K] [Field F] [CommRing T] [CommRing A]
  {q : Request} {α : K} {n m : ℕ}

def normalized (m : ℕ) (c : K →+* T) (z : ℕ → T) (w : T) :
    Small K m →+* Localization.Away w :=
  let j := algebraMap T (Localization.Away w)
  eval₂Hom (j.comp c) fun i => j (z i.val) * IsLocalization.Away.invSelf w

def ExactCharts (α : K) (q : Request) (W : Rows K q) : Prop :=
  let L := W.map (Ideal.Quotient.mk (rel α q))
  let z := sectionAt L
  let m := W.length * (dimQ q+1)
  ∀ v : Pivot, v.1 < W.length → v.2 < dimQ q+1 →
    let w := z (slot q v)
    w ≠ 0 →
    let I := RingHom.ker (normalized m (scalar α q) z w)
    Restricts (scalar α q) z w I ∧
    ReducedChart I (dimQ q) (trim K m (readP α (boundary q v)))

def blocks (α : K) (q : Request) (H : Rows K q) (L : List (Laurent α q)) :=
  H.flatMap fun h => L.map fun x => Ideal.Quotient.mk (rel α q) h * x

def pairMap (K : Type) [Field K] [Algebra K A] (r l : ℕ) (R D : ℕ → A) :
    MvPolynomial (Fin r ⊕ Fin l) K →ₐ[K] A :=
  aeval (Sum.elim (fun i : Fin r => R i.val) (fun j : Fin l => D j.val))

abbrev ChartRule (K : Type) [Field K] :=
  ∀ (A : Type) [CommRing A] [Algebra K A], ℕ → ℕ → (ℕ → A) → (ℕ → A) → Prop

def generated (K : Type) [Field K] : ChartRule K :=
  fun (A : Type) [CommRing A] [Algebra K A] r l R D => Function.Surjective (pairMap K r l R D)

/-- The strict support test is on the projection only, with no Segre variables.
R and D are the two normalized rows in the affine algebra. -/
def Charts (α : K) (q : Request) (B : List (Laurent α q)) (rule : ChartRule K) : Prop :=
  ∃ (F : Type) (_ : Field F) (t : Laurent α q →+* F), Function.Injective t ∧
  ∀ v : Pivot, v.1 < B.length → v.2 < dimQ q+1 →
    sectionAt B (slot q v) ≠ 0 →
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A)
      (R D : ℕ → A) (ι : A →+* F),
      R v.1 = 1 ∧ D v.2 = 1 ∧ rule A B.length (dimQ q+1) R D ∧
      Function.Injective ι ∧ (∀ a, ι (algebraMap K A a) = t (scalar α q a)) ∧
      (∀ i < B.length, ι (R i) * t (B[v.1]?.getD 0) = t (B[i]?.getD 0)) ∧
      (∀ j < dimQ q+1, ι (D j) * t (column α q v.2) = t (column α q j)) ∧
      Strict K (dimQ q) (aeval D (readP α (boundary q (0,0))))

def Embedded (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∃ (β : Laurent α q) (L : List (Laurent α q)), IsUnit β ∧
    Charts α q (blocks α q H (β :: L)) (generated K)

/-- J cuts out affine normalizations of the forbidden projective incidence,
for example the union of the coordinate-one slices. The origin is excluded.
Its prime chains have at most five strict inclusions. -/
def Five (J : Ideal (Small K n)) : Prop :=
  ∃ rank : Ideal (Small K n) → ℕ,
    (∀ P : Ideal (Small K n), P.IsPrime → J ≤ P → (∃ i, X i ∉ P) ∧ rank P ≤ 5) ∧
    ∀ P Q : Ideal (Small K n), P.IsPrime → Q.IsPrime → J ≤ P → P < Q → rank P < rank Q

def lin (c : K →+* T) (Y : Fin n → T) (u : Fin n → K) := ∑ i, c (u i) * Y i
def form (u : Fin n → K) : Small K n := lin C X u

def Avoid (J : Ideal (Small K n)) (U : List (Fin n → K)) : Prop :=
  ∀ P : Ideal (Small K n), P.IsPrime → J ≤ P → ∃ u ∈ U, form u ∉ P

/-- Only containment of the normalized direction in the incidence is needed.
A common scalar rescaling of the direction makes no difference. -/
def Hits (J : Ideal (Small K n)) (c : K →+* F) (v : Fin n → F) : Prop :=
  ∃ P : Ideal (Small K n), P.IsPrime ∧ J ≤ P ∧
    ∀ u : Fin n → K, lin c v u = 0 → form u ∈ P

def Secants [Algebra K A] (J : Ideal (Small K n)) (Y : Fin n → A) (l : ℕ)
    (D : ℕ → A) : Prop :=
  ∀ (k : Type) [Field k] (s t : A →+* k), s ≠ t →
    (∀ a : K, s (algebraMap K A a) = t (algebraMap K A a)) →
    (∀ j < l, s (D j) = t (D j)) →
    Hits J (s.comp (algebraMap K A)) (fun i => s (Y i) - t (Y i))

def Tangents [Algebra K A] (J : Ideal (Small K n)) (Y : Fin n → A) (l : ℕ)
    (D : ℕ → A) : Prop :=
  ∀ (k : Type) [Field k] (s : A →+* k) (δ : A → k), (∃ a, δ a ≠ 0) →
    (∀ a b, δ (a+b) = δ a + δ b) →
    (∀ a b, δ (a*b) = s a * δ b + s b * δ a) →
    (∀ a : K, δ (algebraMap K A a) = 0) → (∀ j < l, δ (D j) = 0) →
    Hits J (s.comp (algebraMap K A)) (fun i => δ (Y i))

/-- Finiteness, not surjectivity, of the affine projection map. The selected
linear forms are entries in the normalized pivot block. Y consists of the
original sections in that frame. -/
def finiteProjection (J : Ideal (Small K n)) (U : List (Fin n → K)) : ChartRule K :=
  fun (A : Type) [CommRing A] [Algebra K A] r l R D =>
    (pairMap K r l R D).toRingHom.Finite ∧
    ∃ Y : Fin n → A, (∀ u ∈ U, ∃ i < r, R i = lin (algebraMap K A) Y u) ∧
      Secants J Y l D ∧ Tangents J Y l D

def Incidence (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∃ (n : ℕ) (J : Ideal (Small K n)) (β : Laurent α q) (Y : Fin n → Laurent α q),
    Five J ∧ IsUnit β ∧
    ∀ U : List (Fin n → K), U.length = 6 → Avoid J U →
      Charts α q (blocks α q H (β :: U.map (lin (scalar α q) Y))) (finiteProjection J U)

abbrev ModelRule := ∀ {K : Type} [Field K], K → (q : Request) → Rows K q → Prop

def Guarded (P : ModelRule) : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → readP o.α (ask a).2.2.2.1.1 ≠ 0 →
    (∀ c, readP o.α (graphP (ask a)) = cuspPoly o.K c → Prepared o.α (ask a) c →
      P o.α (ask a) (pointRows o.K (ask a) c)) ∧
    ((∀ c, readP o.α (graphP (ask a)) ≠ cuspPoly o.K c) → P o.α (ask a) [1])

def Cleared (α : K) (q : Request) (β : Laurent α q) (L : List (Laurent α q))
    (G : Rows K q) : Prop :=
  ∃ (d : ℕ) (p : Small K (dimQ q)) (V : List (Small K (dimQ q))) (u : Laurent α q),
    IsUnit u ∧ G = (p :: V).map (fun x => rename Fin.castSucc x) ∧
    inc (rename Fin.castSucc p : Small K (dimQ q+1)) = productX K (dimQ q)^d ∧
    G.map (Ideal.Quotient.mk (rel α q)) = (β :: L).map (fun x => u*x)

def Output (α : K) (q : Request) (H G : Rows K q) : Prop :=
  PowerRow q G ∧ ExactCharts α q (tensorRows q H G) ∧ OrderedCharts α q (tensorRows q H G)

def Widths (α : K) (q : Request) : Prop :=
  (∀ c, readP α (graphP q) = cuspPoly K c → Prepared α q c →
    ∃ G : Rows K q, G.length = 7 ∧ Output α q (pointRows K q c) G ∧
      (tensorRows q (pointRows K q c) G).length * (dimQ q+1) = 112) ∧
  ((∀ c, readP α (graphP q) ≠ cuspPoly K c) →
    ∃ W : Rows K q, W.length = 7 ∧ PowerRow q W ∧ ExactCharts α q W ∧
      OrderedCharts α q W ∧ W.length * (dimQ q+1) = 28)

def Bounded : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → readP o.α (ask a).2.2.2.1.1 ≠ 0 → Widths o.α (ask a)
end R31Seven70
end
