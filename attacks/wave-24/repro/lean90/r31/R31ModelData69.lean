import R31Image68
/-! Intrinsic affine data and the mathematical comparison problem. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Model69
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68

variable {K A B k : Type} [Field K] [CommRing A] [CommRing B] [Field k]
  {m n d : ℕ} {α : K} {q : Request}

/-- A projective point presented by a polynomial tuple regular in the torus local
rings. A raw tuple may vanish simultaneously, even at every point of a divisor. -/
def RegularTuple {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    (n : ℕ) (G : ℕ → S) : Prop :=
  (∃ i < n, φ (G i) ≠ 0) ∧
  ∀ (M : Ideal T) [M.IsMaximal], ∃ i < n, G i ≠ 0 ∧
    ∀ j < n, ∃ u, φ u ∉ M ∧ G i ∣ u * G j

def ordered {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    (n : ℕ) (H : ℕ → S) : List T := (List.range n).map (fun i => φ (H i))

def Normalize : Prop :=
  ∀ {S T : Type} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] [CommRing T]
    (φ : S →+* T) (n : ℕ) (G : ℕ → S), RegularTuple φ n G →
    ∃ (g : S) (H : ℕ → S), φ g ≠ 0 ∧ (∀ i < n, G i = g * H i) ∧
      Ideal.span {z | z ∈ ordered φ n H} = ⊤

/-- Intrinsic description of a basis for relative differentials at a closed point.
The last field is the universal property tested on arbitrary vector spaces. -/
def DerivAt [Algebra K A] (ρ : A →+* k) {V : Type} [AddCommGroup V] [Module k V]
    (D : A → V) : Prop :=
  (∀ a : K, D (algebraMap K A a) = 0) ∧ (∀ a b, D (a+b) = D a + D b) ∧
  ∀ a b, D (a*b) = ρ a • D b + ρ b • D a

def Cotangent (K : Type) [Field K] [Algebra K A] (ρ : A →+* k) (D : A → Fin d → k) : Prop :=
  DerivAt (K := K) ρ D ∧ Submodule.span k (Set.range D) = ⊤ ∧
  ∀ (V : Type) [AddCommGroup V] [Module k V] (δ : A → V), DerivAt (K := K) ρ δ →
    ∃ L : (Fin d → k) →ₗ[k] V, ∀ a, L (D a) = δ a

def Free : List (B × (Fin d → k)) → Prop
  | [] => True
  | x :: xs => x.2 ∉ Submodule.span k (Prod.snd '' {z | z ∈ xs}) ∧ Free xs

/-- Each local prime is given in the chart ring as a fraction. The covector
is evaluated over the original residue field. No ambient polynomial is given. -/
def Branches (ρ : A →+* k) (D : A → Fin d → k) (j : A →+* B) (b : A)
    (E : List (B × (Fin d → k))) : Prop :=
  (∀ z ∈ E, Prime z.1 ∧ ∃ a u, ρ u ≠ 0 ∧ j a = z.1 * j u ∧
    ρ a = 0 ∧ D a = ρ u • z.2) ∧
  E.Pairwise (fun x y => ¬ y.1 ∣ x.1) ∧ Free E ∧
  ∀ (P : Ideal B) [P.IsPrime], j b ∈ P ↔ ∃ z ∈ E, z.1 ∈ P

/-- Local ring specified by its map, invertible denominators and fractions. -/
def Strict (K : Type) [Field K] [Algebra K A] (d : ℕ) (b : A) : Prop :=
  Algebra.FormallySmooth K A ∧
  ∀ (k : Type) [Field k] (ρ : A →+* k), Function.Surjective ρ →
    ∃ D : A → Fin d → k, Cotangent K ρ D ∧
    ∀ (B : Type) [CommRing B] [IsDomain B] (j : A →+* B) (r : B →+* k),
      Function.Injective j → (∀ a, r (j a) = ρ a) →
      (∀ u, ρ u ≠ 0 → IsUnit (j u)) →
      (∀ x, ∃ a u, ρ u ≠ 0 ∧ x * j u = j a) →
      ∃ E, Branches ρ D j b E

def SmoothTransfer : Prop :=
  ∀ {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {m d : ℕ}
    (e : Small K m →ₐ[K] A), Function.Surjective e → ∀ b, Strict K d (e b) →
      ReducedChart (RingHom.ker e.toRingHom) d b

/-- Two ordinary affine systems of generators, before Segre. -/
def PairChart (K : Type) [Field K] [Algebra K A] (n l : ℕ) (v : Pivot) (R C' : ℕ → A) : Prop :=
  R v.1 = 1 ∧ C' v.2 = 1 ∧
  Function.Surjective (aeval (R := K) (Sum.elim (fun i : Fin n => R i.val)
    (fun j : Fin l => C' j.val)) : MvPolynomial (Fin n ⊕ Fin l) K →ₐ[K] A)

def segre (K : Type) [Field K] [Algebra K A] (n l : ℕ) (R C' : ℕ → A) :
    Small K (n*l) →ₐ[K] A := aeval fun i : Fin (n*l) => R (i.val / l) * C' (i.val % l)

def FiniteSurjection : Prop :=
  ∀ {K A : Type} [Field K] [CommRing A] [Algebra K A] {n l : ℕ} {v : Pivot} {R C' : ℕ → A},
    v.1 < n → v.2 < l → PairChart K n l v R C' → Function.Surjective (segre K n l R C')

def Restriction : Prop :=
  ∀ {K A F T : Type} [Field K] [CommRing A] [Algebra K A] [Field F] [CommRing T] {m : ℕ}
    (e : Small K m →ₐ[K] A) (ι : A →+* F) (t : T →+* F) (c : K →+* T)
    (z : ℕ → T) (w : T), Function.Injective ι → Function.Injective t → w ≠ 0 →
    (∀ a, ι (e (C a)) = t (c a)) → (∀ i : Fin m, ι (e (X i)) * t w = t (z i.val)) →
      Restricts c z w (RingHom.ker e.toRingHom)

def poly (α : K) (q : Request) : Small K (dimQ q) →+* Laurent α q :=
  (Ideal.Quotient.mk (R31Image68.rel α q)).comp (rename Fin.castSucc).toRingHom
def scalar (α : K) (q : Request) : K →+* Laurent α q :=
  (Ideal.Quotient.mk (R31Image68.rel α q)).comp C
def column (α : K) (q : Request) (i : ℕ) : Laurent α q :=
  Ideal.Quotient.mk (R31Image68.rel α q) (trim K (dimQ q+1) (coordP K i))

/-- Affine input from an integral projective modification with its entire torus
unchanged. Generic compatibility is only in the common field, before cancellation. -/
def Modification (α : K) (q : Request) : Prop :=
  ∃ (n : ℕ) (G : ℕ → Small K (dimQ q)), RegularTuple (poly α q) n G ∧
  ∃ (F : Type) (_ : Field F) (t : Laurent α q →+* F), Function.Injective t ∧
  ∀ v : Pivot, v.1 < n → v.2 < dimQ q + 1 →
    poly α q (G v.1) * column α q v.2 ≠ 0 →
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A)
      (R C' : ℕ → A) (ι : A →+* F),
      PairChart K n (dimQ q+1) v R C' ∧ Function.Injective ι ∧
      (∀ a, ι (algebraMap K A a) = t (scalar α q a)) ∧
      (∀ i < n, ι (R i) * t (poly α q (G v.1)) = t (poly α q (G i))) ∧
      (∀ i < dimQ q+1, ι (C' i) * t (column α q v.2) = t (column α q i)) ∧
      Strict K (dimQ q) (segre K n (dimQ q+1) R C'
        (trim K (n*(dimQ q+1)) (readP α (boundary q v))))

def AtModification {f : Solver} {a : State} (req : Required f a) : Prop :=
  @Modification (observed req).K (observed req).fld (observed req).α (ask a)

def Realization : Prop := ∀ {K : Type} [Field K] {α : K} {q : Request},
  Modification α q → Model α q
def Goal : Prop := OnRoots @AtModel ∧ OnChildren @AtModel
def Transport : Prop := OnRoots @AtModification → OnChildren @AtModification → Goal
def Target : Prop := Normalize ∧ FiniteSurjection ∧ Restriction ∧ SmoothTransfer ∧
  Realization ∧ Transport

end R31Model69
end
