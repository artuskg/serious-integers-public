import row31_phasetests.Small
import row31_phasetests.Symbolic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

/-! Construction of the five sentences, using real pairs. All data arithmetic
is over integers. Indices below a presentation block belong to its inner tests.
Every complex inverse on the unit circle is represented by conjugation. -/
namespace Row31.Phase.Encode
open Row31.Hermite

def ok : Formula := .zero (.lit 0)
def fail : Formula := .pos (.lit 0)
def both (p q : Formula) : Formula := .conj p q
def either (p q : Formula) : Formula := .neg (.conj (.neg p) (.neg q))
def implies (p q : Formula) : Formula := .neg (.conj p (.neg q))
def allOf {α : Type} (l : List α) (p : α → Formula) := l.foldr (fun i r => both (p i) r) ok
def someOf {α : Type} (l : List α) (p : α → Formula) := l.foldr (fun i r => either (p i) r) fail
def bind (n : ℕ) (p : Formula) : Formula := Nat.repeat Formula.ex n p
def universal (n : ℕ) (p : Formula) := Formula.neg (bind n (.neg p))
def sub (a b : Term) := plus a (minus b)
def eq (a b : Term) := Formula.zero (sub a b)
def le (a b : Term) := Formula.neg (.pos (sub a b))
def lt (a b : Term) := Formula.pos (sub b a)
def number (n : ℕ) := Term.lit n
def total (xs : List Term) := xs.foldr plus (.lit 0)

abbrev Z := Term × Term

def real (x : Term) : Z := (x,.lit 0)
def one : Z := real (.lit 1)
def pair (n : ℕ) : Z := (.var n,.var (n+1))
def bar (a : Z) : Z := (a.1,minus a.2)
def add (a b : Z) : Z := (plus a.1 b.1,plus a.2 b.2)
def mul (a b : Z) : Z :=
  (sub (times a.1 b.1) (times a.2 b.2),plus (times a.1 b.2) (times a.2 b.1))
def power (a : Z) (n : ℕ) : Z := Nat.repeat (mul a) n one
def zpower (a : Z) (e : ℤ) : Z := power (if e < 0 then bar a else a) e.natAbs
def equal (a b : Z) := both (eq a.1 b.1) (eq a.2 b.2)
def norm2 (a : Z) := plus (times a.1 a.1) (times a.2 a.2)
def nz (a : Z) := Formula.pos (norm2 a)
def sum (xs : List Z) := xs.foldr add (real (.lit 0))
def product (xs : List Z) := xs.foldr mul one

/-- (degree, dominant) at each index. A degree j consumes j+1 slots.
The fuel bound also accounts for polynomials of degree zero. -/
abbrev Pattern := List (ℕ × Bool)

def shapes : ℕ → ℕ → List Pattern
  | 0, _ => [[]]
  | n+1, left => [] :: (List.range left).flatMap fun j =>
      [true,false].flatMap fun b => (shapes n (left-(j+1))).map ((j,b) :: ·)

def idx (p : Pattern) := List.range p.length
def deg (p : Pattern) (i : ℕ) := (p[i]?.getD (0,false)).1
def dom (p : Pattern) := (idx p).filter fun i => (p[i]?.getD (0,false)).2
def top (p : Pattern) := (dom p).foldl (fun a i => max a (deg p i)) 0

/-- Slot 0 is rho, 1 its reciprocal, 2 and 3 the optional unit multiplier.
Each term uses two slots per base and two per complex coefficient. -/
def width (k : ℕ) (p : Pattern) := 4 + 2*(k+1)*p.length
def base (k off i : ℕ) := pair (off+4+2*(k+1)*i)
def coeff (k off : ℕ) (p : Pattern) (i j : ℕ) : Z :=
  if j ≤ deg p i then pair (off+4+2*(k+1)*i+2*(j+1)) else real (.lit 0)
def poly (k off : ℕ) (p : Pattern) (i : ℕ) (x : Term) : Z :=
  (List.range (deg p i + 1)).foldr
    (fun j z => add (coeff k off p i j) (mul (real x) z)) (real (.lit 0))

def presentation (d : Datum) (p : Pattern) : Formula :=
  let k := d.1.1.length
  let ρ := Term.var 0
  let r2 := times ρ ρ
  both (.pos ρ) (both (eq (times ρ (.var 1)) (.lit 1)) (both
    (allOf (idx p) fun i =>
      let b := base k 0 i
      both (nz b) (both (nz (coeff k 0 p i (deg p i))) (both
        (if i ∈ dom p then eq (norm2 b) r2 else lt (norm2 b) r2)
        (allOf (List.range i) fun j => .neg (equal b (base k 0 j))))))
    (allOf (List.range (2*k)) fun m =>
      equal (sum ((idx p).map fun i => mul (poly k 0 p i (number m)) (power (base k 0 i) m)))
        (real (.lit (value d m))))))

def fixed (k : ℕ) (p : Pattern) (b : ℕ) : Formula :=
  both (equal (base k 0 b) (real (.var 0))) (.pos (coeff k 0 p b (top p)).1)

def vectors (B : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n+1 =>
    let rest := vectors B n
    (List.range (2*B+1)).flatMap fun j => rest.map ((Int.ofNat j - Int.ofNat B) :: ·)

def mono (p : Pattern) (z : ℕ → Z) (e : List ℤ) :=
  product ((idx p).map fun i => zpower (z i) (e[i]?.getD 0))

def w (i : ℕ) := pair (2*i)

def torus (d : Datum) (p : Pattern) (off : ℕ) : Formula :=
  let z := fun i => if i ∈ dom p then
    mul (base d.1.1.length off i) (real (.var (off+1))) else one
  both (allOf (idx p) fun i => eq (norm2 (w i)) (.lit 1))
    (allOf (vectors (radius d p.length) p.length) fun e =>
      implies (equal (mono p z e) one) (equal (mono p w e) one))

def linear (p : Pattern) (c : ℕ → Z) :=
  total ((dom p).map fun i => (mul (c i) (w i)).1)

def lead (d : Datum) (p : Pattern) : Formula :=
  let off := 2*p.length
  bind off (both (torus d p off)
    (lt (linear p (fun i => coeff d.1.1.length off p i (top p))) (.lit 0)))

def stable (d : Datum) (p : Pattern) (cut : Option ℕ) : Formula :=
  let n := 2*p.length
  let x := Term.var n
  let y := (cut.map number).getD (.var (n+1))
  let off := n+1+(if cut.isSome then 0 else 1)
  let φ := universal (n+1) (implies (both (le y x) (torus d p off))
    (le (.lit 0) (linear p (fun i => poly d.1.1.length off p i x))))
  if cut.isSome then φ else .ex φ

def critical (k : ℕ) (p : Pattern) : Formula :=
  if (dom p).length != 3 || (dom p).any (fun j => deg p j != 1) then fail else
  someOf (dom p) fun i => someOf (dom p) fun j => someOf (dom p) fun h =>
    if i = j ∨ i = h ∨ j = h then fail else
    let A := (coeff k 0 p i 1).1
    let ν := pair 2
    let twice := mul (real (.lit 2))
    let t := mul (twice (coeff k 0 p j 0)) (bar ν)
    let E := plus (coeff k 0 p i 0).1 t.1
    let price := times (.lit 7) A
    let test := either (lt E (.lit 0))
      (both (.zero E) (either (le price t.2) (le price (minus t.2))))
    allOf [fixed k p i, equal (base k 0 h) (bar (base k 0 j)),
      equal (coeff k 0 p h 0) (bar (coeff k 0 p j 0)),
      equal (coeff k 0 p h 1) (bar (coeff k 0 p j 1)),eq (norm2 ν) (.lit 1),
      equal (twice (coeff k 0 p j 1)) (mul (real (minus A)) ν),test] id

def question (d : Datum) (p : Pattern) : ℕ → Formula
  | 0 => .neg (someOf (dom p) (fixed d.1.1.length p))
  | 1 => both (someOf (dom p) (fixed d.1.1.length p)) (lead d p)
  | 2 => both (someOf (dom p) (fixed d.1.1.length p)) (stable d p none)
  | 3 => critical d.1.1.length p
  | n+4 => both (someOf (dom p) (fixed d.1.1.length p)) (stable d p (some n))

def sentence (d : Datum) (q : ℕ) : Formula :=
  let k := d.1.1.length
  someOf (shapes k k) fun p =>
    if (dom p).isEmpty then fail else
    bind (width k p) (both (presentation d p) (question d p q))

def run (d : Datum) (q : ℕ) : Bool := evalBool (sentence d q)

/-- Precise remaining interface from finite polynomial constraints to syntax. -/
def Reflection : Prop :=
  ∀ d, CheckP5.guard d → ∀ n, truth (sentence d n) ↔ query d n

theorem run_correct (cells : Sym.CellSpec) (h : Reflection) : Correct run :=
  fun d hg n => (evalBool_spec cells (sentence d n)).symm.trans (h d hg n)

end Row31.Phase.Encode
