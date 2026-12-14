import row31_phasetests.HermiteQE

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2200000

/-! Symbolic elimination over integer terms. A computation takes a continuation
returning a quantifier-free formula. Tests whose values depend on the remaining
variables construct both guarded continuations. Constants are evaluated eagerly. -/
namespace Row31.Hermite

def plus : Term → Term → Term
  | .lit a, .lit b => .lit (a+b)
  | .lit 0, b => b
  | a, .lit 0 => a
  | a, b => .add a b

def times : Term → Term → Term
  | .lit a, .lit b => .lit (a*b)
  | .lit 0, _ | _, .lit 0 => .lit 0
  | .lit 1, b => b
  | a, .lit 1 => a
  | a, b => .mul a b

def minus : Term → Term
  | .lit a => .lit (-a)
  | a => .neg a

theorem val_plus {K : Type} [CommRing K] (v : ℕ → K) (a b : Term) :
    (plus a b).val v = a.val v + b.val v := by
  unfold plus
  split <;> simp [Term.val]

theorem val_times {K : Type} [CommRing K] (v : ℕ → K) (a b : Term) :
    (times a b).val v = a.val v * b.val v := by
  unfold times
  split <;> simp [Term.val]

theorem val_minus {K : Type} [CommRing K] (v : ℕ → K) (a : Term) :
    (minus a).val v = -a.val v := by
  cases a <;> simp [minus,Term.val]

inductive QF where
  | flag (b : Bool)
  | atom (p : Term) (s : Fin 3)
  | both (p q : QF)
  | either (p q : QF)
  | flip (p : QF)
  deriving Repr

def signOf {K : Type} [Zero K] [LinearOrder K] (x : K) : Fin 3 :=
  if x < 0 then 0 else if x = 0 then 1 else 2

def QF.eval {K : Type} [CommRing K] [LinearOrder K] (v : ℕ → K) : QF → Bool
  | .flag b => b
  | .atom p s => signOf (p.val v) == s
  | .both p q => p.eval v && q.eval v
  | .either p q => p.eval v || q.eval v
  | .flip p => !(p.eval v)

def QF.meet : QF → QF → QF
  | .flag true, x | x, .flag true => x
  | .flag false, _ | _, .flag false => .flag false
  | x,y => .both x y

def QF.join : QF → QF → QF
  | .flag false, x | x, .flag false => x
  | .flag true, _ | _, .flag true => .flag true
  | x,y => .either x y

theorem QF.eval_meet (v : ℕ → ℝ) (a b : QF) :
    (a.meet b).eval v = (a.eval v && b.eval v) := by
  unfold meet
  split <;> simp [eval]

theorem QF.eval_join (v : ℕ → ℝ) (a b : QF) :
    (a.join b).eval v = (a.eval v || b.eval v) := by
  unfold join
  split <;> simp [eval]

namespace Sym

def Branch (α : Type) := (α → QF) → QF

instance : Monad Branch where
  pure a := fun k => k a
  bind m f := fun k => m (fun x => f x k)

def branch (t : Term) (s : Fin 3) : Branch Bool := fun k =>
  match t with
  | .lit a => k (signOf a == s)
  | _ => QF.join (QF.meet (.atom t s) (k true)) (QF.meet (.flip (.atom t s)) (k false))

lemma sign_int (a : ℤ) : signOf (a : ℝ) = signOf a := by
  simp only [signOf,Int.cast_lt_zero,Int.cast_eq_zero]

theorem branch_eval (v : ℕ → ℝ) (t : Term) (s : Fin 3) (k : Bool → QF) :
    (branch t s k).eval v = (k (signOf (t.val v) == s)).eval v := by
  have aux (b : Bool) : ((b && (k true).eval v) || (!b && (k false).eval v)) = (k b).eval v := by cases b <;> simp
  cases t with
  | lit a => simp [branch,Term.val,sign_int]
  | _ =>
    simp only [branch,QF.eval_join,QF.eval_meet,QF.eval]
    exact aux _

/-- Denominators are kept symbolically. Only a nonzero pivot or nonzero
leading coefficient reaches inv. Sign tests clear the denominator by its square. -/
structure Frac where
  num : Term
  den : Term := .lit 1
  deriving Repr

def scalar (n : ℤ) : Frac := { num := .lit n }
def fadd (a b : Frac) : Frac :=
  ⟨plus (times a.num b.den) (times b.num a.den),times a.den b.den⟩
def fneg (a : Frac) : Frac := ⟨minus a.num,a.den⟩
def fmul (a b : Frac) : Frac := ⟨times a.num b.num,times a.den b.den⟩
def finv (a : Frac) : Frac := ⟨a.den,a.num⟩
def zero (a : Frac) := branch a.num 1
def positive (a : Frac) := branch (times a.num a.den) 2
def fsign (a : Frac) : Branch ℤ := fun k =>
  zero a (fun b => if b then k 0 else positive a (fun c => if c then k 1 else k (-1)))

noncomputable def Frac.val (v : ℕ → ℝ) (x : Frac) := x.num.val v / x.den.val v

theorem fsign_eval (v : ℕ → ℝ) (a : Frac) (ha : a.den.val v ≠ 0) (k : ℤ → QF) :
    (fsign a k).eval v = (k (node (signOf (a.val v)))).eval v := by
  change (branch a.num 1 (fun b => if b then k 0 else
    branch (times a.num a.den) 2 (fun c => if c then k 1 else k (-1)))).eval v = _
  rw [branch_eval]
  by_cases h : a.num.val v = 0
  · simp [h,signOf,Frac.val,node]
  have hz : a.val v ≠ 0 := div_ne_zero h ha
  have hn : signOf (a.num.val v) ≠ 1 := by
    unfold signOf
    split_ifs <;> decide
  simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte]
  rw [branch_eval,val_times]
  have hp : 0 < a.val v ↔ 0 < a.num.val v * a.den.val v := clear_guard _ ha
  rcases lt_or_gt_of_ne hz with hx|hx
  · have h' : a.num.val v * a.den.val v < 0 := lt_of_le_of_ne
      (le_of_not_gt (mt hp.mpr hx.not_gt)) (mul_ne_zero h ha)
    simp [signOf,hx,h',node]
  · have h' := hp.mp hx
    simp [signOf,hx.not_gt,hx.ne',h'.not_gt,h'.ne',node]

abbrev Poly := List Frac

def coeff (p : Poly) (i : ℕ) := p[i]?.getD (scalar 0)
def add (p q : Poly) := (List.range (max p.length q.length)).map fun i => fadd (coeff p i) (coeff q i)
def scale (a : Frac) (p : Poly) := p.map (fmul a)
def mul (p q : Poly) : Poly := p.foldr (fun a t => add (scale a q) (scalar 0 :: t)) []
def deriv (p : Poly) := (List.range (p.length-1)).map fun (i : ℕ) => fmul (scalar (Int.ofNat i + 1)) (coeff p (i+1))
def shift (p : Poly) (n : ℕ) : Poly := List.replicate n (scalar 0) ++ p

def expand : Term → Poly
  | .lit n => [scalar n]
  | .var 0 => [scalar 0,scalar 1]
  | .var (i+1) => [{num := .var i}]
  | .neg t => (expand t).map fneg
  | .add a b => add (expand a) (expand b)
  | .mul a b => mul (expand a) (expand b)

def trimRev : Poly → Branch Poly
  | [] => pure []
  | a::p => do
    if ← zero a then trimRev p else return (a::p).reverse

def trim (p : Poly) := trimRev p.reverse

def monic (p : Poly) : Branch Poly := do
  let t ← trim p
  match t.getLast? with
  | none => return []
  | some a => return scale (finv a) t

/-- q is monic and nonempty. Remove exactly one leading slot per step,
including a zero slot. No extra sign branch is needed in monic division. -/
def divAux (q : Poly) : ℕ → Poly → Poly × Poly
  | 0, p => ([],p)
  | n+1, p =>
    if q.length > p.length ∨ q.length = 0 then ([],p) else
    let a := coeff p (p.length-1)
    let e := p.length - q.length
    let r := (add p (scale (fneg a) (shift q e))).take (p.length-1)
    let v := divAux q n r
    (add (shift [a] e) v.1,v.2)

def divide (p q : Poly) := divAux q p.length p

def gcd : ℕ → Poly → Poly → Branch Poly
  | 0, p, _ => monic p
  | n+1, p, q => do
    let t ← monic q
    if t.isEmpty then monic p else gcd n t (divide p t).2

def squarefree (p : Poly) : Branch Poly := do
  let t ← trim p
  let g ← gcd (t.length+1) t (deriv t)
  monic (divide t g).1

def trace (t g : Poly) : Frac :=
  (List.range (t.length-1)).foldl (fun a k => fadd a (coeff (divide (shift g k) t).2 k)) (scalar 0)

abbrev Mat := List (List Frac)
def atIJ (A : Mat) (i j : ℕ) := coeff (A[i]?.getD []) j

def pick (A : Mat) : List (ℕ × ℕ) → Branch (Option (ℕ × ℕ))
  | [] => pure none
  | (i,j)::xs => do
    if ← zero (atIJ A i j) then pick A xs else return some (i,j)

def inertia : ℕ → Mat → Branch ℤ
  | 0, _ => pure 0
  | n+1, A => do
    let r := List.range A.length
    let some (i,j) ← pick A ((r.map fun i => (i,i)) ++
      r.flatMap fun i => r.map (i,·)) | return 0
    let col := fun k => if i = j then atIJ A k i else fadd (atIJ A k i) (atIJ A k j)
    let a := if i = j then col i else fadd (col i) (col j)
    let s ← fsign a
    if s = 0 then return 0
    let left := r.filter (· != i)
    let D := left.map fun k => left.map fun m =>
      fadd (atIJ A k m) (fneg (fmul (fmul (col k) (col m)) (finv a)))
    return s + (← inertia n D)

def signature (t g : Poly) : Branch ℤ :=
  let r := List.range (t.length-1)
  inertia r.length (r.map fun i => r.map fun j => trace t (shift g (i+j)))

def moments (t : Poly) : List (Poly × Fin 3) → Poly → Branch ℤ
  | [], g => signature t g
  | (p,s)::ps,g => do
    let a ← if inv2 s 0 = 0 then pure 0 else moments t ps g
    let b ← if inv2 s 1 = 0 then pure 0 else moments t ps (mul g p)
    let c ← moments t ps (mul (mul g p) p)
    return inv2 s 0 * a + inv2 s 1 * b + inv2 s 2 * c

abbrev Clause := List (Term × Fin 3)
abbrev DNF := List Clause

def tensorClauses (a b : DNF) : DNF := a.flatMap fun p => b.map (p ++ ·)

def clauses : QF → Bool → DNF
  | .flag t,b => if t = b then [[]] else []
  | .atom p s,true => [[(p,s)]]
  | .atom p s,false => (([0,1,2] : List (Fin 3)).filter (· != s)).map fun t => [(p,t)]
  | .both p q,true => tensorClauses (clauses p true) (clauses q true)
  | .both p q,false => clauses p false ++ clauses q false
  | .either p q,true => clauses p true ++ clauses q true
  | .either p q,false => tensorClauses (clauses p false) (clauses q false)
  | .flip p,b => clauses p (!b)

def matchesAt (v : ℕ → ℝ) (c : Clause) : Prop :=
  ∀ a ∈ c, signOf (a.1.val v) = a.2

def holdsAt (v : ℕ → ℝ) (cs : DNF) : Prop := ∃ c ∈ cs, matchesAt v c

lemma holds_append (v : ℕ → ℝ) (a b : DNF) :
    holdsAt v (a ++ b) ↔ holdsAt v a ∨ holdsAt v b := by
  simp only [holdsAt,List.mem_append]
  grind

lemma holds_tensor (v : ℕ → ℝ) (a b : DNF) :
    holdsAt v (tensorClauses a b) ↔ holdsAt v a ∧ holdsAt v b := by
  simp only [holdsAt,tensorClauses,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨p,hp,q,hq,rfl⟩,h⟩
    exact ⟨⟨p,hp,fun t ht => h t (List.mem_append_left _ ht)⟩,
      ⟨q,hq,fun t ht => h t (List.mem_append_right _ ht)⟩⟩
  · rintro ⟨⟨p,hp,h⟩,⟨q,hq,g⟩⟩
    exact ⟨_,⟨p,hp,q,hq,rfl⟩,fun t ht => (List.mem_append.mp ht).elim (h t) (g t)⟩

theorem clauses_spec (v : ℕ → ℝ) (p : QF) (b : Bool) :
    holdsAt v (clauses p b) ↔ p.eval v = b := by
  induction p generalizing b with
  | flag t => cases t <;> cases b <;> simp [clauses,holdsAt,matchesAt,QF.eval]
  | atom p s =>
    cases b
    · generalize he : signOf (p.val v) = j
      fin_cases j <;> fin_cases s <;> simp [clauses,holdsAt,matchesAt,QF.eval,he]
    · simp [clauses,holdsAt,matchesAt,QF.eval]
  | both p q hp hq =>
    cases b <;> simp [clauses,holds_tensor,holds_append,hp,hq,QF.eval]
    grind
  | either p q hp hq =>
    cases b <;> simp [clauses,holds_tensor,holds_append,hp,hq,QF.eval,Bool.or_eq_false_iff]
  | flip p hp => cases b <;> simp [clauses,hp,QF.eval]

def process : List (Poly × Fin 3) → Branch (List (Poly × Fin 3))
  | [] => pure []
  | (p,s)::ps => do return ((← trim p),s) :: (← process ps)

def tail (minusEnd : Bool) : List (Poly × Fin 3) → Branch Bool
  | [] => pure true
  | (p,s)::ps => do
    let a ← fsign (p.getLast?.getD (scalar 0))
    let b := if minusEnd && (p.length-1) % 2 == 1 then -a else a
    if b = node s then tail minusEnd ps else return false

def realize (c : Clause) : Branch Bool := do
  let ps ← process (c.map fun a => (expand a.1,a.2))
  if ← tail false ps then return true
  if ← tail true ps then return true
  let h := ps.foldl (fun g p => if p.1.length ≤ 1 then g else mul g p.1) [scalar 1]
  if h.length ≤ 1 then return false
  -- A single genuinely linear polynomial is surjective after the degree branch.
  if ps.length = 1 ∧ h.length = 2 then return true
  let t ← squarefree (mul h (deriv h))
  return decide (0 < (← moments t ps [scalar 1]))

def cell (c : Clause) : QF := realize c QF.flag

def anyCell : DNF → QF
  | [] => .flag false
  | a::as => QF.join (cell a) (anyCell as)

/-- The only univariate semantic premise in the recursion. -/
def CellSpec : Prop :=
  ∀ (c : Clause) (v : ℕ → ℝ), (cell c).eval v = true ↔
    ∃ x : ℝ, matchesAt (fun i => Nat.casesOn i x v) c

theorem any_spec (h : CellSpec) (v : ℕ → ℝ) (cs : DNF) :
    (anyCell cs).eval v = true ↔ ∃ x : ℝ, holdsAt (fun i => Nat.casesOn i x v) cs := by
  induction cs with
  | nil => simp [anyCell,QF.eval,holdsAt]
  | cons c cs ih =>
    rw [anyCell,QF.eval_join,Bool.or_eq_true,h,ih]
    simp only [holdsAt,List.mem_cons]
    grind

def eliminate : Formula → QF
  | .zero t => .atom t 1
  | .pos t => .atom t 2
  | .neg p => .flip (eliminate p)
  | .conj p q => .both (eliminate p) (eliminate q)
  | .ex p => anyCell (clauses (eliminate p) true)

theorem eliminate_spec (h : CellSpec) (p : Formula) (v : ℕ → ℝ) :
    (eliminate p).eval v = true ↔ evalFormula v p := by
  induction p generalizing v with
  | zero t =>
    simp only [eliminate,QF.eval,evalFormula,beq_iff_eq,signOf]
    split_ifs <;> norm_num <;> grind
  | pos t =>
    simp only [eliminate,QF.eval,evalFormula,beq_iff_eq,signOf]
    split_ifs <;> norm_num <;> grind
  | neg p ih => simp [eliminate,QF.eval,evalFormula,← ih]
  | conj p q ih jh => simp [eliminate,QF.eval,evalFormula,ih,jh]
  | ex p ih => simp only [eliminate,any_spec h,clauses_spec,ih,evalFormula]

lemma ground_term (a : Term) : a.val (fun _ => (0 : ℝ)) = ((a.val (fun _ => (0 : ℤ)) : ℤ) : ℝ) := by
  induction a <;> simp [Term.val, *]

lemma ground (p : QF) : p.eval (fun _ => (0 : ℤ)) = p.eval (fun _ => (0 : ℝ)) := by
  induction p with
  | atom t s => rw [QF.eval,QF.eval,ground_term,sign_int]
  | _ => simp [QF.eval, *]

end Sym

def evalBool (p : Formula) := (Sym.eliminate p).eval (fun _ => (0 : ℤ))

theorem evalBool_spec (h : Sym.CellSpec) (p : Formula) : truth p ↔ evalBool p = true := by
  rw [evalBool,Sym.ground,Sym.eliminate_spec h]
  rfl

end Row31.Hermite
