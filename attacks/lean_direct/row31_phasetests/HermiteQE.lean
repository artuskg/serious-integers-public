import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

namespace Row31.Hermite

/-- Bound variables use de Bruijn indices. Integer literals suffice after clearing
positive denominators. Complex quantities require two real coordinates. -/
inductive Term where
  | var (i : ℕ)
  | lit (n : ℤ)
  | add (a b : Term)
  | mul (a b : Term)
  | neg (a : Term)
  deriving Repr, DecidableEq

inductive Formula where
  | zero (t : Term)
  | pos (t : Term)
  | neg (p : Formula)
  | conj (p q : Formula)
  | ex (p : Formula)
  deriving Repr, DecidableEq

def Term.val {K : Type} [CommRing K] (v : ℕ → K) : Term → K
  | .var i => v i
  | .lit n => n
  | .add a b => a.val v + b.val v
  | .mul a b => a.val v * b.val v
  | .neg a => -a.val v

def evalFormula (v : ℕ → ℝ) : Formula → Prop
  | .zero t => t.val v = 0
  | .pos t => 0 < t.val v
  | .neg p => ¬ evalFormula v p
  | .conj p q => evalFormula v p ∧ evalFormula v q
  | .ex p => ∃ x : ℝ, evalFormula (fun i => Nat.casesOn i x v) p

def truth (p : Formula) : Prop := evalFormula (fun _ => 0) p

/-- The sign alphabet in the order minus, zero, plus. Exponents use the same
three indices, but represent 0, 1, 2 respectively. -/
def node (s : Fin 3) : ℤ := (s.val : ℤ) - 1

/-- Twice the inverse Vandermonde, so every calculation of a count is integral. -/
def inv2 (s j : Fin 3) : ℤ :=
  (![![0,-1,1], ![2,0,-2], ![0,1,1]] : Fin 3 → Fin 3 → ℤ) s j

theorem single (s t : Fin 3) :
    ∑ j : Fin 3, inv2 s j * node t ^ j.val = if s = t then 2 else 0 := by
  fin_cases s <;> fin_cases t <;> decide

abbrev Vec (q : ℕ) := Fin q → Fin 3

variable {q : ℕ}

def entry (a t : Vec q) : ℤ := ∏ i, node (t i) ^ (a i).val
def inverse (s a : Vec q) : ℤ := ∏ i, inv2 (s i) (a i)

/-- Includes the empty tuple, repeated signs and zero nodes with exponent zero. -/
theorem tensor (s t : Vec q) :
    ∑ a : Vec q, inverse s a * entry a t = if s = t then (2 : ℤ)^q else 0 := by
  simp only [inverse,entry,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (j : Fin 3) => inv2 (s i) j * node (t i) ^ j.val)]
  simp_rw [single]
  by_cases h : s = t
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def recover (m : Vec q → ℤ) (s : Vec q) : ℤ := ∑ a, inverse s a * m a

/-- The input may be any finite set of real roots. It is unnecessary to sort
the roots or compute representatives, provided their signed moments are known. -/
theorem count_identity {α : Type*} (roots : Finset α) (signs : α → Vec q)
    (moments : Vec q → ℤ) (hm : ∀ a, moments a = ∑ x ∈ roots, entry a (signs x)) (s : Vec q) :
    recover moments s = (2 : ℤ)^q * (roots.filter fun x => s = signs x).card := by
  unfold recover
  simp_rw [hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [tensor]
  rw [← Finset.sum_filter]
  simp [mul_comm]

theorem realizes_iff {α : Type*} (roots : Finset α) (signs : α → Vec q)
    (moments : Vec q → ℤ) (hm : ∀ a, moments a = ∑ x ∈ roots, entry a (signs x)) (s : Vec q) :
    0 < recover moments s ↔ ∃ x ∈ roots, s = signs x := by
  rw [count_identity roots signs moments hm, mul_pos_iff_of_pos_left (by positivity),
    Int.natCast_pos, Finset.card_pos]
  simp [Finset.Nonempty]

section Trace
open Polynomial

/-- Mathematical trace form on the quotient. The matrix implementation below
uses the power basis and computes its entries by remainder arithmetic. -/
noncomputable def tracePair (T g : ℝ[X]) (u v : AdjoinRoot T) : ℝ :=
  Algebra.trace ℝ (AdjoinRoot T) (AdjoinRoot.mk T g * u * v)

theorem trace_symmetric (T g : ℝ[X]) (u v : AdjoinRoot T) :
    tracePair T g u v = tracePair T g v u := by unfold tracePair; rw [mul_right_comm]

theorem complex_block (a b x y : ℝ) :
    2 * (((⟨a,b⟩ : ℂ) * (⟨x,y⟩ : ℂ)^2).re) = 2*a*x^2 - 4*b*x*y - 2*a*y^2 := by
  simp only [sq,Complex.mul_re,Complex.mul_im]
  ring

/-- A nonzero complex summand has opposite signs, including the pure imaginary case. -/
theorem complex_det {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    2*a*(-2*a) - (-2*b)^2 < 0 := by
  rcases h with h|h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg a, sq_nonneg b]

end Trace

section Pivot
variable {K : Type} [Field K]

/-- The off-diagonal pivot is the form on the sum of the two basis vectors. -/
lemma off_diagonal [CharZero K] {b : K} (hb : b ≠ 0) : 0 + b + b + 0 ≠ 0 := by
  simpa [two_mul] using mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) hb

/-- Schur complement by symmetric congruence, with its division guard. -/
lemma pivot_identity {a : K} (ha : a ≠ 0) (x y b c t : K) :
    a*x*y + b*y + c*x + t =
      a * (x+b/a) * (y+c/a) + (t-b*c/a) := by
  field_simp
  ring

lemma clear_guard {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (n : L) {d : L} (hd : d ≠ 0) : 0 < n/d ↔ 0 < n*d := by
  rw [← mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hd)]
  field_simp

end Pivot

/-! Executable rational univariate backend. Coefficients are stored in ascending
order. All degree drops are respected before a leading coefficient is used. -/
namespace RatBackend

abbrev Poly := List ℚ
abbrev Mat := List (List ℚ)

def trim (p : Poly) : Poly := (p.reverse.dropWhile (· == 0)).reverse
def coeff (p : Poly) (i : ℕ) : ℚ := p[i]?.getD 0
def scale (x : ℚ) (p : Poly) : Poly := p.map (x * ·)
def add (p q : Poly) : Poly :=
  trim ((List.range (max p.length q.length)).map fun i => coeff p i + coeff q i)
def mul (p q : Poly) : Poly :=
  p.foldr (fun a r => add (scale a q) (0 :: r)) []
def derivative (p : Poly) : Poly :=
  trim ((List.range (p.length-1)).map fun i => (i+1 : ℕ) * coeff p (i+1))

def normalize (p : Poly) : Poly :=
  let t := trim p
  let a := t.getLast?.getD 0
  if a = 0 then [] else scale a⁻¹ t

def divideAux (q : Poly) (a : ℚ) : ℕ → Poly → Poly × Poly
  | 0, p => ([],p)
  | n+1, p =>
    if a = 0 ∨ q.length > p.length then ([],p) else
    let b := (p.getLast?.getD 0) / a
    let e := p.length - q.length
    let h := List.replicate e 0 ++ [b]
    let t := divideAux q a n (add p (scale (-b) (List.replicate e 0 ++ q)))
    (add h t.1,t.2)

def divide (p q : Poly) : Poly × Poly :=
  let t := trim q
  divideAux t (t.getLast?.getD 0) p.length (trim p)

def euclid : ℕ → Poly → Poly → Poly
  | 0, p, _ => normalize p
  | n+1, p, q =>
    if trim q = [] then normalize p else euclid n q (divide p q).2

def squarefree (p : Poly) : Poly :=
  let t := trim p
  if t = [] then [] else
  normalize (divide t (euclid (t.length+1) t (derivative t))).1

def shiftBy (g : Poly) (k : ℕ) : Poly := List.replicate k 0 ++ g

/-- Sum the diagonal entries of multiplication by g in the power basis. -/
def trace (t g : Poly) : ℚ :=
  ((List.range (t.length-1)).map fun k => coeff (divide (shiftBy g k) t).2 k).sum

def matrix (t g : Poly) : Mat :=
  let r := List.range (t.length-1)
  r.map fun i => r.map fun j => trace t (shiftBy g (i+j))

def atIJ (A : Mat) (i j : ℕ) : ℚ := coeff (A[i]?.getD []) j

def pivot (A : Mat) : Option (ℕ × ℕ) :=
  let r := List.range A.length
  match r.find? (fun i => atIJ A i i != 0) with
  | some i => some (i,i)
  | none => (r.flatMap fun i => r.map (i,·)).find? fun p => atIJ A p.1 p.2 != 0

/-- When the diagonal vanishes, use e_i + e_j in place of e_i, retain e_j,
then eliminate the chosen coordinate by the Schur complement. -/
def schur (A : Mat) (i j : ℕ) : ℚ × Mat :=
  let r := (List.range A.length).filter (· != i)
  let col := fun k => atIJ A k i + if i = j then 0 else atIJ A k j
  let a := col i + if i = j then 0 else col j
  if a = 0 then (0,[]) else
  (a,r.map fun k => r.map fun m => atIJ A k m - col k * col m / a)

def sign (x : ℚ) : ℤ := if x < 0 then -1 else if x = 0 then 0 else 1

def inertia : ℕ → Mat → ℤ
  | 0, _ => 0
  | n+1, A =>
    match pivot A with
    | none => 0
    | some (i,j) =>
      let next := schur A i j
      sign next.1 + inertia n next.2

def signature (t g : Poly) : ℤ :=
  let A := matrix t g
  inertia A.length A

/-- Given a desired sign at each input polynomial, combine the three possible
exponents recursively. This is the doubled inverse matrix from `tensor`. -/
def query (t : Poly) : List (Poly × Fin 3) → Poly → ℤ
  | [], g => signature t g
  | (p,s)::ps, g =>
    inv2 s 0 * query t ps g + inv2 s 1 * query t ps (mul g p) +
    inv2 s 2 * query t ps (mul (mul g p) p)

def tailSign (minus : Bool) (p : Poly) : ℤ :=
  let t := trim p
  let a := sign (t.getLast?.getD 0)
  if minus && (t.length-1) % 2 == 1 then -a else a

/-- Existence of a prescribed conjunction of signs in one real variable.
Constant and zero polynomials are retained in every sign test. -/
def realizes (ps : List (Poly × Fin 3)) : Bool :=
  let tail := fun b => ps.all fun p => tailSign b p.1 == node p.2
  if tail true || tail false then true else
  let h := ps.foldl (fun g p => if (trim p.1).length ≤ 1 then g else mul g p.1) [1]
  if h.length ≤ 1 then false else
  let t := squarefree (mul h (derivative h))
  decide (0 < query t ps [1])

end RatBackend
end Row31.Hermite
