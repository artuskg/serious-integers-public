import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

noncomputable section
namespace Frozen
open Filter

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/CrossingDefs.lean:12-19 -/

/-- Integral two-cut decomposition of the product of two wires,
with the ranks `p` and `q` bounding the respective summands. -/
def Crosses (ι κ : Type*) (p q : ℕ) : Prop := by
  classical
  exact ∃ (a b : ι → κ → Fin p → ℤ) (c d : ι → κ → Fin q → ℤ),
    ∀ i i' j j',
      (if i = i' ∧ j = j' then 1 else 0) =
        (∑ k, a i j k * b i' j' k) + (∑ k, c i j' k * d i' j k)

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/CAT/Crossing.lean:11-19 -/
namespace CAT

/-- Metric inequality from the two shifted rank bounds.
`a b c d` are hubs. -/
def CrossingIneq (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ {t u p q : ℝ}, 0 < t → 0 < u → 0 < p → 0 < q →
    2 * (t^2 + u^2) < p^2 + q^2 →
    ∀ x x' y y' a b c d : X,
      t * dist x x' + u * dist y y' ≤
        max (t * (dist x a + dist x' b) + u * (dist y a + dist y' b) + p * dist a b)
            (t * (dist x c + dist x' d) + u * (dist y' c + dist y d) + q * dist c d)

end CAT

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/HFormat.lean:32-77,113-115,177-187,197-202,212-224,241-258,276,363-364 -/
namespace H

structure Format (P I : Type*) where
  agrees : P → I → I → Prop
  equivalence (p : P) : Equivalence (agrees p)
  sep {i j} : (∀ p, agrees p i j) → i = j
  exists_mix (s : Set P) (i j) :
    ∃ k, (∀ p ∈ s, agrees p k i) ∧ (∀ p ∉ s, agrees p k j)
  finite (i j) : {p | ¬ agrees p i j}.Finite

namespace Format

variable {P Q I J K : Type*}

section
variable (F : Format P I)

theorem refl (p : P) (i : I) : F.agrees p i i := (F.equivalence p).refl i

theorem symm {p : P} {i j} (h : F.agrees p i j) : F.agrees p j i :=
  (F.equivalence p).symm h

theorem trans {p : P} {i j k} (h : F.agrees p i j) (h' : F.agrees p j k) :
    F.agrees p i k := (F.equivalence p).trans h h'

/-- Sets containing all positions with nontrivial alphabet -/
def On (t : Set P) : Prop := ∀ p ∉ t, ∀ i j, F.agrees p i j

/-- Splice, taking from `i` on `s` and `j` elsewhere. -/
def mix (s : Set P) (i j : I) : I := (F.exists_mix s i j).choose

theorem mix_in {s} {p} (h : p ∈ s) {i j} : F.agrees p (F.mix s i j) i :=
  (F.exists_mix s i j).choose_spec.1 p h

theorem mix_out {s} {p} (h : p ∉ s) {i j} : F.agrees p (F.mix s i j) j :=
  (F.exists_mix s i j).choose_spec.2 p h

/-- Function depends only on coordinate at `p` -/
def Local (p : P) {A : Sort*} (f : I → A) : Prop :=
  ∀ ⦃i j⦄, F.agrees p i j → f i = f j

end

/-- Single leg -/
def leg (p : P) (I : Type*) : Format P I where
  agrees q i j := p = q → i = j
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h g e => (h e).trans (g e)⟩
  sep h := h p rfl
  exists_mix s i j := by
    by_cases hp : p ∈ s
    · exact ⟨i, fun _ _ _ => rfl, by rintro _ h rfl; exact (h hp).elim⟩
    · exact ⟨j, by rintro _ h rfl; exact (hp h).elim, fun _ _ _ => rfl⟩
  finite _ _ := (Set.finite_singleton p).subset fun q h =>
    (of_not_not fun hp => h (fun e => (hp e.symm).elim))

/-- Trivial, e.g. tuple type Unit -/
def tiny (P I : Type*) [Subsingleton I] : Format P I where
  agrees _ _ _ := True
  equivalence _ := ⟨fun _ => True.intro, fun _ => True.intro, fun _ _ => True.intro⟩
  sep _ := Subsingleton.elim ..
  exists_mix _ i _ := ⟨i, by simp⟩
  finite _ _ := by simp

/-- Binary product -/
def prod (F : Format P I) (G : Format P J) : Format P (I × J) where
  agrees p a b := F.agrees p a.1 b.1 ∧ G.agrees p a.2 b.2
  equivalence _ :=
    ⟨fun _ => ⟨F.refl .., G.refl ..⟩,
     fun h => ⟨F.symm h.1,G.symm h.2⟩,
     fun h k => ⟨F.trans h.1 k.1,G.trans h.2 k.2⟩⟩
  sep h := Prod.ext (F.sep fun p => (h p).1) (G.sep fun p => (h p).2)
  exists_mix s a b :=
    ⟨(F.mix s a.1 b.1,G.mix s a.2 b.2),
     fun _ hp => ⟨F.mix_in hp,G.mix_in hp⟩,
     fun _ hp => ⟨F.mix_out hp,G.mix_out hp⟩⟩
  finite i j :=
    ((F.finite i.1 j.1).union (G.finite i.2 j.2)).subset fun _ h => not_and_or.mp h

section
variable {L : Type*} [Finite L] {ι : L → Type*}

/-- Finite indexed product -/
def pi (F : ∀ l, Format P (ι l)) : Format P (∀ l, ι l) where
  agrees p a b := ∀ l, (F l).agrees p (a l) (b l)
  equivalence _ :=
    ⟨fun _ l => (F l).refl ..,
     fun h l => (F l).symm (h l),
     fun h g l => (F l).trans (h l) (g l)⟩
  sep h := funext fun l => (F l).sep fun p => h p l
  exists_mix s a b :=
    ⟨fun l => (F l).mix s (a l) (b l),
     fun _ hp l => (F l).mix_in hp,
     fun _ hp l => (F l).mix_out hp⟩
  finite a b := by
    simpa only [not_forall, _root_.Set.ofPred_exists] using
      Set.finite_iUnion fun l => (F l).finite (a l) (b l)

/-- Legs at the indicated positions -/
def legs (x : L → P) : Format P (∀ l, ι l) := pi (fun l => leg (x l) (ι l))

end

def Sep (F : Format P I) {R : Type*} [CommMonoid R] (u : I → R) : Prop :=
  ∀ s i j, u (F.mix s i j) * u (F.mix s j i) = u i * u j

end Format
end H

namespace Flat
open H
variable {P K L : Type}

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/TensorDefs.lean:37-47,59-66,84-109,118-175,211-218,229-241 -/

/-- Finite ambient array format -/
structure Box (P : Type) where
  I : Type
  [finite : Finite I]
  fmt : Format P I

/-- Finite placed tensor -/
structure Ten (P K : Type) extends Box P where
  val : I → K

namespace Box

def of {I : Type} [Finite I] (f : Format P I) : Box P := ⟨I, f⟩

/-- Box with given values -/
abbrev tensor (b : Box P) (u : b.I → K) : Ten P K := ⟨b,u⟩

abbrev On (b : Box P) (s : Finset P) : Prop := b.fmt.On (s : Set P)

def unit (P : Type) : Box P := ⟨Unit,Format.tiny P Unit⟩

theorem finiteProd {I J : Type} [Finite I] [Finite J] : Finite (I × J) := inferInstance

def prod (b c : Box P) : Box P :=
  @Box.mk P _ (@finiteProd _ _ b.finite c.finite) (b.fmt.prod c.fmt)

def pi [Finite L] (b : L → Box P) : Box P :=
  @Box.mk P _ (@Pi.finite L (fun l => (b l).I) _ (fun l => (b l).finite))
    (Format.pi fun l => (b l).fmt)

def leg (p : P) (I : Type) [Finite I] : Box P := of (Format.leg p I)

def legs [Finite L] (x : L → P) (ι : L → Type)
    [∀ l, Finite (ι l)] : Box P := of (Format.legs (ι := ι) x)

end Box

namespace Ten

def NZ [Zero K] (t : Ten P K) : Prop := t.val ≠ 0

def scalar (x : K) : Ten P K :=
  (Box.unit P).tensor (fun _ => x)

def prod [Mul K] (t u : Ten P K) : Ten P K :=
  ⟨t.toBox.prod u.toBox,fun i => t.val i.1 * u.val i.2⟩

def pi [CommMonoid K] [Finite L] (t : L → Ten P K) : Ten P K :=
  ⟨Box.pi (fun l => (t l).toBox), fun i => ∏ᶠ l, (t l).val (i l)⟩

def power [CommMonoid K] (t : Ten P K) (n : ℕ) : Ten P K := pi (fun _ : Fin n => t)

end Ten

/-- Separable kernel from one box to another -/
structure Ker (b c : Box P) (K : Type) [CommMonoid K] where
  val : b.I → c.I → K
  sep : (b.fmt.prod c.fmt).Sep (fun z => val z.1 z.2)

/-- Kernel action -/
def Ker.act {b c : Box P} [CommSemiring K] (k : Ker b c K) (u : b.I → K) :
    c.I → K := fun j => ∑ᶠ i, u i * k.val i j

open Classical in
/-- Indicator of constant labels with one symbol in `I` per position in `s`. -/
def Ten.diag (K : Type) [Zero K] [One K]
    (s : Finset P) (I : Type) [Finite I] : Ten P K :=
  (Box.legs ((↑) : s → P) (fun _ => I)).tensor fun x =>
    if ∃ i, x = fun _ => i then (1:K) else 0

open Classical in
def Ten.wire (K : Type) [Zero K] [One K]
    (p q : P) (I : Type) [Finite I] : Ten P K :=
  ((Box.leg p I).prod (Box.leg q I)).tensor fun x => if x.1 = x.2 then 1 else 0

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Gate.lean:51-60,86-91,137 -/

structure Gate (K : Type) [CommGroupWithZero K] where
  has : K → Prop
  zero_mem : has 0
  one_mem : has 1
  mul_mem {x y} : has x → has y → has (x*y)
  ratio_mem {x y} : has x → has y → has (x⁻¹*y) ∨ has (y⁻¹*x)

def Gate.digital (K : Type) [Field K] : Gate K where
  has x := x = 0 ∨ x = 1 ∨ x = -1
  zero_mem := Or.inl rfl
  one_mem := Or.inr (Or.inl rfl)
  mul_mem := by rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) <;> simp
  ratio_mem := by rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) <;> simp

def Ker.In {b c : Box P} [CommGroupWithZero K] (k : Ker b c K) (S : Gate K) : Prop :=
  ∀ i j, S.has (k.val i j)

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/TF.lean:22-32,46-61,87-98,111-121 -/

/-- Nonarchimedean log absolute value -/
structure LogVal (K : Type) [Field K] where
  toFun : K → WithBot ℝ
  map_zero : toFun 0 = ⊥
  map_one : toFun 1 = 0
  map_mul (x y) : toFun (x*y) = toFun x + toFun y
  map_add_le_max (x y) : toFun (x+y) ≤ max (toFun x) (toFun y)

namespace LogVal

open Classical in
/-- Trivial log absolute value -/
def trivial (K : Type) [Field K] : LogVal K where
  toFun x := if x = 0 then ⊥ else 0
  map_zero := by simp
  map_one := by simp
  map_mul x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0 <;> simp [hx,hy]
  map_add_le_max x y := by
    by_cases hx : x = 0
    · simp [hx]
    simp only [_root_.ite_eq_right hx]
    apply le_trans _ (le_max_left ..)
    split <;> simp

end LogVal

structure TF (P K : Type) [Field K] where
  toFun : Ten P K → WithBot ℝ
  logVal : LogVal K
  ne_bot_iff (t) : toFun t ≠ ⊥ ↔ t.NZ
  scalar (x) : toFun (Ten.scalar x) = logVal.toFun x
  mul (t u) : toFun (t.prod u) = toFun t + toFun u
  act_le {b c : Box P} (k : Ker b c K) (h : ∀ i j, logVal.toFun (k.val i j) ≤ 0) (u : b.I → K) :
    toFun (c.tensor (k.act u)) ≤ toFun (b.tensor u)
  add_bound (s : Finset P) : ∃ C : ℝ, ∀ (b : Box P), b.On s → ∀ u v : b.I → K,
    toFun (b.tensor (u+v)) ≤ max (toFun (b.tensor u)) (toFun (b.tensor v)) + C

variable [Field K]

namespace TF

/-- Real value (or zero when tensor zero). -/
def real (F : TF P K) (t : Ten P K) : ℝ := (F.toFun t).unbotD 0

def width (F : TF P K) (s : Finset P) : ℝ :=
  F.real (Ten.diag K s Bool) / Real.log 2

def dist (F : TF P K) (p q : P) : ℝ :=
  F.real (Ten.wire K p q Bool) / Real.log 2

/-- Functional for the trivial valuation -/
def Triv (F : TF P K) : Prop := F.logVal = LogVal.trivial K

end TF

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/LiftDefs.lean:21-62,75-77 -/

/-- `0,±1` coefficients. The gate API gives local factorizations. -/
abbrev Ker.Digital {b c : Box P} (k : Ker b c K) : Prop :=
  k.In (Gate.digital K)

namespace Lift

/-- Archimedean bound, entrywise, at all embeddings. -/
def Small {I : Type} (r : ℝ) (u : I → K) : Prop :=
  ∀ i (σ : K →+* ℂ), ‖σ (u i)‖ ≤ r

def Whole {I : Type} (u : I → K) : Prop :=
  ∀ i, IsIntegral ℤ (u i)

/-- Error modulo algebraic integers. -/
def Torus {I : Type} (r : ℝ) (u : I → K) : Prop :=
  ∃ v, Whole (u - v) ∧ Small r v

/-- The array `u` is (approximately, modulo algebraic integers) a
sum of ≤ `D` elements of `S`. -/
def Combo {I : Type} (S : (I → K) → Prop) (D r : ℝ) (u : I → K) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : J → I → K),
    (Fintype.card J : ℝ) ≤ D ∧ (∀ j, S (f j)) ∧ Torus r (u - ∑ j, f j)

/-- Scalar multiple of a digital restriction. -/
def Term (x : Ten P K) (b : Box P) (u : b.I → K) : Prop :=
  ∃ (k : Ker x.toBox b K) (s : K), k.Digital ∧ u = s • k.act x.val

/-- Single-power criterion with given term-count and precision budgets. -/
def Approx (x t : Ten P K) (D r : ℝ) : Prop :=
  ∀ s : K, Combo (Term x t.toBox) D r (s • t.val)

end Lift

/-- Modular supply, torus variant. -/
def Ten.Supplies (x t : Ten P K) : Prop :=
  (t.NZ → x.NZ) ∧ ∀ c : ℝ, 1 < c → ∀ e : ℝ, 0 < e →
    ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, Lift.Approx (x.power n) (t.power n) (c^N) (e^N)

/-- A modular tensor functional respects supply. -/
structure TF.Modular (F : TF P K) : Prop where
  triv : F.Triv
  mono {x t : Ten P K} : x.Supplies t → F.toFun t ≤ F.toFun x

/-- There is a modular functional with the target distance geometry. -/
def HasFlat (P K : Type) [Dist P] [Field K] : Prop :=
  ∃ F : TF P K, F.Modular ∧ F.dist = dist

end Flat

open Flat

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/DimFinal.lean:14-15
   final_hasFlat 2 is the supplier of the Euclidean premise. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev SupPlane := ℝ × ℝ
abbrev TaxicabPlane := WithLp 1 (ℝ × ℝ)

def AtScale (t u p q : ℝ) (n : ℕ) : Prop :=
  Crosses (Fin ⌈Real.exp (n*t)⌉₊) (Fin ⌈Real.exp (n*u)⌉₊)
    ⌊Real.exp (n*p)⌋₊ ⌊Real.exp (n*q)⌋₊

structure Rates where
  t : ℝ
  u : ℝ
  p : ℝ
  q : ℝ

def Hyp (r : Rates) : Prop :=
  0 < r.t ∧ 0 < r.u ∧ 0 < r.p ∧ 0 < r.q ∧
    ∃ᶠ n : ℕ in atTop, AtScale r.t r.u r.p r.q n

/-- Both original budgets are retained. The unused cut has a zero-column representation. -/
def Packed (t u p q : ℝ) (n : ℕ) : Prop :=
  let T := ⌈Real.exp (n*t)⌉₊
  let U := ⌈Real.exp (n*u)⌉₊
  let P := ⌊Real.exp (n*p)⌋₊
  let Q := ⌊Real.exp (n*q)⌋₊
  AtScale t u p q n ∧
    ((T * U ≤ P ∧ 1 ≤ Q ∧ Crosses (Fin T) (Fin U) P 0) ∨
     (T * U ≤ Q ∧ 1 ≤ P ∧ Crosses (Fin T) (Fin U) 0 Q))

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/CrossingAPI.lean:16-22
   The sufficient condition in eventually_crosses is used for all directions
   strictly above the symmetric threshold. -/
def QuadraticSupply : Prop :=
  ∀ {t u p q : ℝ}, 0 < t → 0 < u → 0 < p → 0 < q →
    2 * (t^2 + u^2) < p^2 + q^2 →
    ∀ᶠ n : ℕ in atTop, AtScale t u p q n

structure Points (X : Type) where
  x : X
  x' : X
  y : X
  y' : X
  a : X
  b : X
  c : X
  d : X

def supPoints : Points SupPlane :=
  ⟨(100, 0), (-100, 0), (0, 100), (0, -100),
   (1/2, 1/2), (-1/2, -1/2), (1/2, -1/2), (-1/2, 1/2)⟩

/-- Images under (s,t) ↦ (s+t,s-t), which doubles the sup distances. -/
def taxicabPoints : Points TaxicabPlane :=
  ⟨WithLp.toLp 1 (100, 100), WithLp.toLp 1 (-100, -100),
   WithLp.toLp 1 (100, -100), WithLp.toLp 1 (-100, 100),
   WithLp.toLp 1 (1, 0), WithLp.toLp 1 (-1, 0),
   WithLp.toLp 1 (0, 1), WithLp.toLp 1 (0, -1)⟩

namespace Points
variable {X : Type} [PseudoMetricSpace X]

def lhs (z : Points X) (t u : ℝ) : ℝ :=
  t * dist z.x z.x' + u * dist z.y z.y'

def first (z : Points X) (t u p : ℝ) : ℝ :=
  t * (dist z.x z.a + dist z.x' z.b) + u * (dist z.y z.a + dist z.y' z.b) + p * dist z.a z.b

def second (z : Points X) (t u q : ℝ) : ℝ :=
  t * (dist z.x z.c + dist z.x' z.d) + u * (dist z.y' z.c + dist z.y z.d) + q * dist z.c z.d

def StrictGap (z : Points X) (L R : ℝ) : Prop :=
  z.lhs 1 1 = L ∧ z.first 1 1 (29/20) = R ∧ z.second 1 1 (29/20) = R ∧
    R < L ∧ ¬ CAT.CrossingIneq X

end Points

/-- Sharpness means that feasible budgets approach the threshold from above.
Attainment on the circle is left open. -/
def Statement : Prop :=
  (HasFlat Plane ℚ → ∀ t u p q : ℝ, Hyp ⟨t,u,p,q⟩ → (t+u)^2 ≤ p^2 + q^2) ∧
  (∀ t : ℝ, 0 < t →
    (t+t)^2 = 4*t^2 ∧ 4*t^2 = 2*(t^2+t^2) ∧
    ∀ ε : ℝ, 0 < ε → ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
      4*t^2 < p^2 + q^2 ∧ p^2 + q^2 < 4*t^2 + ε ∧
      ∀ᶠ n : ℕ in atTop, AtScale t t p q n) ∧
  (QuadraticSupply → ∀ t p q : ℝ, 0 < t → 0 < p → 0 < q →
    4*t^2 < p^2 + q^2 → ∀ᶠ n : ℕ in atTop, AtScale t t p q n) ∧
  (∀ t u p q : ℝ, 0 < t → 0 < u → t ≠ u → t+u < max p q → 0 < min p q →
    ∀ᶠ n : ℕ in atTop, Packed t u p q n) ∧
  (∀ t u : ℝ, 0 < t → 0 < u → t ≠ u →
    ∃ p q : ℝ, t+u < max p q ∧ 0 < min p q ∧
      (t+u)^2 < p^2 + q^2 ∧ p^2 + q^2 < 2*(t^2 + u^2) ∧
      ∀ᶠ n : ℕ in atTop, Packed t u p q n) ∧
  (2 * ((1:ℝ)^2 + 1^2) < (29/20)^2 + (29/20)^2) ∧
  supPoints.StrictGap 400 (7989/20) ∧ taxicabPoints.StrictGap 800 (7989/10)

/- Both inputs cross for every n with the same wire sizes and first budget.
Only the second rate changes to zero. -/
def bits (j : ℕ) : ℝ := j * Real.log 2

def good : Rates := ⟨bits 5, bits 1, bits 7, bits 1⟩
def bad : Rates := ⟨bits 5, bits 1, bits 7, bits 0⟩
def edge : Rates := ⟨bits 5, bits 1, bits 6, bits 1⟩

def NontrivialCase (r : Rates) : Prop :=
  r.t ≠ r.u ∧ r.t + r.u < max r.p r.q ∧
    (r.t + r.u)^2 < r.p^2 + r.q^2 ∧ r.p^2 + r.q^2 < 2 * (r.t^2 + r.u^2) ∧
    ∀ n : ℕ, AtScale r.t r.u r.p r.q n

theorem exp_bits (n j : ℕ) : Real.exp (n * bits j) = (((2^j)^n : ℕ) : ℝ) := by
  unfold bits
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  simp

theorem dyadic_control (n j k : ℕ) (hj : 6 ≤ j) :
    AtScale (bits 5) (bits 1) (bits j) (bits k) n := by
  classical
  simp only [AtScale, exp_bits, Nat.ceil_natCast, Nat.floor_natCast]
  have h : (2^5)^n * (2^1)^n ≤ (2^j)^n := by
    rw [← mul_pow, ← pow_add]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hj) n
  let e := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let δ := fun i j k => if k = e (i,j) then (1:ℤ) else 0
  refine ⟨δ, δ, 0, 0, ?_⟩
  intro i i' j j'
  simp [δ, e.injective.eq_iff, eq_comm (a := i'), eq_comm (a := j')]

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h : ∀ n : ℕ, AtScale good.t good.u good.p good.q n :=
    fun n => dyadic_control n 7 1 (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_, h⟩, ?_, ?_, ?_, ?_, (Eventually.of_forall h).frequently⟩
  · norm_num [good, bits]
  · apply lt_max_of_lt_left
    norm_num [good, bits]
    linarith
  · norm_num [good, bits]
    nlinarith [sq_pos_of_pos hl]
  · norm_num [good, bits]
    nlinarith [sq_pos_of_pos hl]
  all_goals
    norm_num [good, bits]
    positivity

example : NontrivialCase good ∧ Hyp good := satisfier

theorem excluded : ¬ Hyp bad := by
  intro h
  simpa [bad, bits] using h.2.2.2.1

example : ¬ Hyp bad := excluded

example : ∀ n : ℕ, AtScale bad.t bad.u bad.p bad.q n :=
  fun n => dyadic_control n 7 0 (by decide)

/-- Exact product capacity for all n, and the positive symmetric 6-8-10 endpoint
with both strict inequalities excluded. -/
def Endpoint : Prop :=
  Hyp edge ∧ edge.t + edge.u = max edge.p edge.q ∧
  (∀ n : ℕ, ⌈Real.exp (n * edge.t)⌉₊ * ⌈Real.exp (n * edge.u)⌉₊ =
    ⌊Real.exp (n * edge.p)⌋₊ ∧ AtScale edge.t edge.u edge.p edge.q n) ∧
  (5 + 5 : ℝ)^2 = 6^2 + 8^2 ∧ ¬ ((6:ℝ)^2 + 8^2 < 4 * 5^2) ∧
  ¬ (2 * ((5:ℝ)^2 + 5^2) < 6^2 + 8^2)

theorem boundary : Endpoint := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h : ∀ n : ℕ, AtScale edge.t edge.u edge.p edge.q n :=
    fun n => dyadic_control n 6 1 le_rfl
  refine ⟨⟨?_, ?_, ?_, ?_, (Eventually.of_forall h).frequently⟩, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [edge, bits]
    positivity
  · norm_num [edge, bits]
    positivity
  · norm_num [edge, bits]
    positivity
  · norm_num [edge, bits]
    positivity
  · norm_num [edge, bits]
    rw [max_eq_left (by linarith)]
    ring
  · intro n
    refine ⟨?_, h n⟩
    simp only [edge, exp_bits, Nat.ceil_natCast, Nat.floor_natCast, ← mul_pow, ← pow_add]
  all_goals norm_num

example : Endpoint := boundary

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/CrossingImpl/Route.lean:24-36,96-98,155-170,203-208,238-248
   Input to routed, together with its integral-to-field identity at the actual
   rounded sizes. The functional cost bounds on the plates are separate. -/
namespace Route

def side {α : Sort*} (s : Bool) (x y : α) : α :=
  match s with | false => x | true => y

variable {I J K : Type} [Field K]

abbrev Plate (I J K : Type) := ((I × I) × (J × J)) → K

open scoped Classical in
def identity (I J K : Type) [Zero K] [One K] : Plate I J K :=
  fun ((i,i'),(j,j')) => if i = i' ∧ j = j' then 1 else 0

def half (s : Bool) {n : ℕ} (A B : I → J → Fin n → ℤ) : Plate I J K :=
  fun ((i,i'),(j,j')) =>
    ∑ k, (A i (side s j j') k : K) * B i' (side s j' j) k

def Split (I J K : Type) [Field K] (p q : ℕ) : Prop :=
  ∃ (a b : I → J → Fin p → ℤ) (c d : I → J → Fin q → ℤ),
    half false a b + half true c d = identity I J K

theorem split_of_crosses {p q : ℕ} (h : Crosses I J p q) : Split I J K p q := by
  obtain ⟨a,b,c,d,h⟩ := h
  refine ⟨a,b,c,d,?_⟩
  funext z
  rcases z with ⟨⟨i,i'⟩,j,j'⟩
  simpa [half, side, identity] using congrArg (Int.cast : ℤ → K) (h i i' j j').symm

def Input (t u p q : ℝ) (n : ℕ) : Prop :=
  AtScale t u p q n ∧
  ∀ (K : Type) [Field K], Split (Fin ⌈Real.exp (n*t)⌉₊) (Fin ⌈Real.exp (n*u)⌉₊) K
    ⌊Real.exp (n*p)⌋₊ ⌊Real.exp (n*q)⌋₊

theorem input_of_crosses {t u p q : ℝ} {n : ℕ}
    (h : AtScale t u p q n) : Input t u p q n :=
  ⟨h, fun _ _ => split_of_crosses h⟩

/-- A single active cut, with both integer arrays on the other cut identically
zero at the original rounded rank. -/
def OneCut (T U P Q : ℕ) : Prop := by
  classical
  exact ∃ (a b : Fin T → Fin U → Fin P → ℤ) (c d : Fin T → Fin U → Fin Q → ℤ),
    ((T * U ≤ P ∧ 1 ≤ Q ∧ c = 0 ∧ d = 0) ∨ (T * U ≤ Q ∧ 1 ≤ P ∧ a = 0 ∧ b = 0)) ∧
    ∀ i i' j j',
      (if i = i' ∧ j = j' then 1 else 0) =
        (∑ k, a i j k * b i' j' k) + (∑ k, c i j' k * d i' j k)

def PackedInput (t u p q : ℝ) (n : ℕ) : Prop :=
  Input t u p q n ∧
  OneCut ⌈Real.exp (n*t)⌉₊ ⌈Real.exp (n*u)⌉₊ ⌊Real.exp (n*p)⌋₊ ⌊Real.exp (n*q)⌋₊

theorem input_of_packed {t u p q : ℝ} {n : ℕ}
    (h : Packed t u p q n) : PackedInput t u p q n := by
  refine ⟨input_of_crosses h.1, ?_⟩
  rcases h.2 with ⟨hP,hQ,a,b,c,d,eq⟩ | ⟨hQ,hP,a,b,c,d,eq⟩
  · refine ⟨a,b,0,0,Or.inl ⟨hP,hQ,rfl,rfl⟩,?_⟩
    intro i i' j j'
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simpa [hi,hj] using eq i i' j j'
  · refine ⟨0,0,c,d,Or.inr ⟨hQ,hP,rfl,rfl⟩,?_⟩
    intro i i' j j'
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simpa [hi,hj] using eq i i' j j'

end Route

/- ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/CAT/Rigidity/Flux.lean:27-31,52-71
   The last premise of dual at the i,j in flux. The two metric examples
   also negate the CrossingIneq hypothesis in
   ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/CAT/CrossingIneq/Rigidity.lean:12-14.
   No converse of that implication is asserted. -/
namespace CAT.Rigidity
variable {X : Type} [MetricSpace X]

def DualInput (z : Points X) (t u : ℝ) : Prop :=
  let K := t * dist z.x z.x' + u * dist z.y z.y'
  let i := K - (t * (dist z.x z.a + dist z.x' z.b) + u * (dist z.y z.a + dist z.y' z.b))
  let j := K - (t * (dist z.x z.c + dist z.x' z.d) + u * (dist z.y' z.c + dist z.y z.d))
  ∀ p > 0, ∀ q > 0, 2*(t^2+u^2) < p^2+q^2 → i ≤ p * dist z.a z.b ∨ j ≤ q * dist z.c z.d

theorem blocks_dual {z : Points X} {L R : ℝ}
    (hs : 2 * ((1:ℝ)^2 + 1^2) < (29/20)^2 + (29/20)^2)
    (h : z.StrictGap L R) : ¬ DualInput z 1 1 := by
  intro H
  obtain ⟨hl,h₁,h₂,hlt,_⟩ := h
  unfold Points.lhs at hl
  unfold Points.first at h₁
  unfold Points.second at h₂
  rcases H (29/20) (by norm_num) (29/20) (by norm_num) hs with e | e
  · exact (not_le_of_gt hlt) (hl ▸ h₁ ▸ sub_le_iff_le_add'.mp e)
  · exact (not_le_of_gt hlt) (hl ▸ h₂ ▸ sub_le_iff_le_add'.mp e)

end CAT.Rigidity

def SymmetricBudgets (t : ℝ) : Set ℝ :=
  {v | ∃ p q : ℝ, Hyp ⟨t,t,p,q⟩ ∧ p^2 + q^2 = v}

def Consumer : Prop :=
  (HasFlat Plane ℚ → ∀ t u p q : ℝ, 0 < t → 0 < u → 0 < p → 0 < q →
    p^2 + q^2 < (t+u)^2 → ∀ᶠ n : ℕ in atTop, ¬ Route.Input t u p q n) ∧
  (HasFlat Plane ℚ → ∀ t : ℝ, 0 < t → IsGLB (SymmetricBudgets t) (4*t^2)) ∧
  (QuadraticSupply → ∀ t p q : ℝ, 0 < t → 0 < p → 0 < q →
    4*t^2 < p^2 + q^2 → ∀ᶠ n : ℕ in atTop, Route.Input t t p q n) ∧
  (QuadraticSupply → ∀ᶠ n : ℕ in atTop, Route.Input 1 1 (29/20) (29/20) n) ∧
  (∀ t u p q : ℝ, 0 < t → 0 < u → t ≠ u → t+u < max p q → 0 < min p q →
    ∀ᶠ n : ℕ in atTop, Route.PackedInput t u p q n) ∧
  (∀ t u : ℝ, 0 < t → 0 < u → t ≠ u →
    ∃ p q : ℝ, t+u < max p q ∧ 0 < min p q ∧
      (t+u)^2 < p^2 + q^2 ∧ p^2 + q^2 < 2*(t^2+u^2) ∧
      ∀ᶠ n : ℕ in atTop, Route.PackedInput t u p q n) ∧
  (∀ᶠ n : ℕ in atTop, Route.PackedInput 2 (1/10) (211/100) (1/100) n ∧
    Route.PackedInput 2 (1/10) (1/100) (211/100) n) ∧
  ¬ CAT.Rigidity.DualInput supPoints 1 1 ∧ ¬ CAT.Rigidity.DualInput taxicabPoints 1 1

theorem adapter : Statement → Consumer := by
  rintro ⟨lower, sharp, above, pack, gap, strict, supGap, taxicabGap⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, CAT.Rigidity.blocks_dual strict supGap,
    CAT.Rigidity.blocks_dual strict taxicabGap⟩
  · intro flat t u p q ht hu hp hq hlt
    by_contra h
    have freq : ∃ᶠ n : ℕ in atTop, Route.Input t u p q n := h
    exact (not_le_of_gt hlt) (lower flat t u p q ⟨ht,hu,hp,hq,freq.mono fun _ hn => hn.1⟩)
  · intro flat t ht
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p,q,h,rfl⟩
      rw [← (sharp t ht).1]
      exact lower flat t t p q h
    · intro b hb
      by_contra! h
      obtain ⟨p,q,hp,hq,_,hlt,ev⟩ := (sharp t ht).2.2 (b - 4*t^2) (sub_pos.mpr h)
      have hle : b ≤ p^2 + q^2 := hb ⟨p,q,⟨ht,ht,hp,hq,ev.frequently⟩,rfl⟩
      linarith only [hle,hlt]
  · intro supply t p q ht hp hq hs
    exact (above supply t p q ht hp hq hs).mono fun _ h => Route.input_of_crosses h
  · intro supply
    have ev := above supply 1 (29/20) (29/20) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact ev.mono fun _ h => Route.input_of_crosses h
  · intro t u p q ht hu hne hm hpos
    exact (pack t u p q ht hu hne hm hpos).mono fun _ h => Route.input_of_packed h
  · intro t u ht hu hne
    obtain ⟨p,q,hm,hpos,hlo,hhi,ev⟩ := gap t u ht hu hne
    exact ⟨p,q,hm,hpos,hlo,hhi,ev.mono fun _ h => Route.input_of_packed h⟩
  · have a := pack 2 (1/10) (211/100) (1/100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [lt_max_iff]) (by norm_num [lt_min_iff])
    have b := pack 2 (1/10) (1/100) (211/100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [lt_max_iff]) (by norm_num [lt_min_iff])
    exact (a.and b).mono fun _ h =>
      ⟨Route.input_of_packed h.1, Route.input_of_packed h.2⟩

end Frozen
