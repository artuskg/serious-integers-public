import R31Target57
import R31Graph57

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Recipes58
open Polynomial R31Effective R31Expand56 R31Producer57 R31Relations57 R31Places57
open R31Walk57 R31Roots57 R31Query57 R31Target57
open Row31 Row31.Machine Row31.Ladder OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Solvers

abbrev Words := List ℕ
abbrev Polys := List Poly
abbrev Task := Polys × Poly
abbrev Tape := List Polys

def unitP : Poly := [([],[(1,1)])]
def atom (i : ℕ) : Poly := [([i],[(1,1)])]
def getP (a : Polys) (j : ℕ) := a[j]?.getD []
def cleanC (a : Coeff) := !(a.any fun v => same v.2 0)
def clean (m : ℕ) (p : Poly) := !(p.any fun v =>
  (v.1.any fun i => !(below i m)) || !(cleanC v.2))
def neat (m : ℕ) (a : Polys) := !(a.any fun p => !(clean m p))
def degreeP (a : Poly) := a.foldr (fun u l => max u.1.length l) 0
def homog (a : Poly) := !(a.any fun u => !(same u.1.length (degreeP a)))
def minusP (p : Poly) := p.map fun a => (a.1,a.2.map fun b => (-b.1,b.2))
def subP (p q : Poly) := p ++ minusP q
def coeffMul (c : FieldCode) (a b : Coeff) :=
  emit c (mulF (decodeF c a) (decodeF c b))
def mulP (c : FieldCode) (p q : Poly) : Poly :=
  p.flatMap fun a => q.map fun b => (a.1 ++ b.1,coeffMul c a.2 b.2)
def prodP (c : FieldCode) (p : Polys) := p.foldr (mulP c) unitP
def power (c : FieldCode) (p : Poly) (l : ℕ) := Nat.repeat (mulP c p) l unitP
def substP (c : FieldCode) (a : Polys) (p : Poly) : Poly :=
  p.flatMap fun t => mulP c [([],t.2)] (prodP c (t.1.map (getP a)))
def crossP (c : FieldCode) (p q : Polys) := p.flatMap fun a => q.map (mulP c a)
def dotP (c : FieldCode) (p q : Polys) :=
  (List.range p.length).flatMap fun i => mulP c (getP p i) (getP q i)

-- Use the existing coefficient collector, with a lossless key for a sorted word.
def insertN (i : ℕ) (w : Words) :=
  w.filter (fun j => below j i) ++ (i :: w.filter (fun j => !(below j i)))
def ordered (w : Words) := w.foldr insertN []
def keys (p : Poly) : Terms := p.map fun t => ((0,Encodable.encode (ordered t.1),0),t.2)
def vanishes (c : FieldCode) (p : Poly) := (survivors c (keys p)).isEmpty
def proves (c : FieldCode) (t : Task) (l : Polys) :=
  same t.1.length l.length && !(l.any fun a => a.any fun b => !(cleanC b.2)) &&
    vanishes c (subP t.2 (dotP c t.1 l))
def checks (c : FieldCode) (ts : List Task) (w : Tape) :=
  same ts.length w.length && !((List.range ts.length).any fun i =>
    !(proves c (ts[i]?.getD ([],[])) (w[i]?.getD [])))

local instance pEmit : Prog emit := fromComp₂ emit_comp
local instance pDecode : Prog decodeF := arithmetic_prog.2.2.2.2.2.2
local instance pMulF : Prog mulF := arithmetic_prog.2.2.2.1
local instance pEncode : Prog (@Encodable.encode Words _) := fromComp Computable.encode
local instance pSurv : Prog survivors := collect_prog.2.1
local instance alg_atom : Prog atom := by unfold atom; code_proof
local instance alg_getP : Prog getP := by unfold getP; code_proof
local instance alg_cleanC : Prog cleanC := by unfold cleanC; code_proof
local instance alg_clean : Prog clean := by unfold clean; code_proof
local instance alg_neat : Prog neat := by unfold neat; code_proof
local instance alg_degreeP : Prog degreeP := by unfold degreeP; code_proof
local instance alg_homog : Prog homog := by unfold homog; code_proof
local instance alg_minusP : Prog minusP := by unfold minusP; code_proof
local instance alg_subP : Prog subP := by unfold subP; code_proof
local instance alg_coeffMul : Prog coeffMul := by unfold coeffMul; code_proof
local instance alg_mulP : Prog mulP := by unfold mulP; code_proof
local instance alg_prodP : Prog prodP := by unfold prodP; code_proof
local instance alg_power : Prog power := by unfold power; code_proof
local instance alg_substP : Prog substP := by unfold substP; code_proof
local instance alg_crossP : Prog crossP := by unfold crossP; code_proof
local instance alg_dotP : Prog dotP := by unfold dotP; code_proof
local instance alg_insertN : Prog insertN := by unfold insertN; code_proof
local instance alg_ordered : Prog ordered := by unfold ordered; code_proof
local instance alg_keys : Prog keys := by unfold keys; code_proof
local instance alg_vanishes : Prog vanishes := by unfold vanishes; code_proof
local instance alg_proves : Prog proves := by unfold proves; code_proof
local instance alg_checks : Prog checks := by unfold checks; code_proof

variable {z : ℂ} {c : FieldCode}

theorem ordered_perm (w : Words) : (ordered w).Perm w := by
  induction w with
  | nil => exact List.Perm.refl _
  | cons i w ih =>
    change (insertN i (ordered w)).Perm _
    unfold insertN
    exact (List.perm_middle.trans
      ((List.filter_append_perm (fun j => below j i) _).cons i)).trans (ih.cons i)

theorem group_zero (hc : Isolates c z) {p : Poly} (h : vanishes c p = true)
    (xs : List ℂ) : p.eval z xs = 0 := by
  have hs : survivors c (keys p) = [] := List.isEmpty_iff.mp h
  let key := fun w : Words => ((0,Encodable.encode (ordered w),0) : Key)
  let S := ((keys p).map Prod.fst).toFinset
  let v := fun w : Words => (w.map fun i => xs[i]?.getD 0).prod
  let V := fun j : Key => v ((Encodable.decode (α := Words) j.2.1).getD [])
  have hv (w : Words) : V (key w) = v w := by
    simp only [V,key,Encodable.encodek,Option.getD_some,v]
    exact ((ordered_perm w).map _).prod_eq
  have he (l : Poly) (hh : ∀ a ∈ l, key a.1 ∈ S) :
      l.eval z xs = ∑ j ∈ S, sumAt (keys l) z j * V j := by
    induction l with
    | nil => simp [Poly.eval,sumAt,keys]
    | cons a l ih =>
      have ha := hh a List.mem_cons_self
      change a.2.eval z * v a.1 + Poly.eval l z xs =
        ∑ j ∈ S, ((if j = key a.1 then a.2.eval z else 0) + sumAt (keys l) z j) * V j
      rw [ih (fun b hb => hh b (List.mem_cons_of_mem _ hb))]
      simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
        ite_eq_left ha,hv]
  have allKeys (a) (ha : a ∈ p) : key a.1 ∈ S := by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(key a.1,a.2),
      List.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩)
  rw [he p allKeys]
  apply Finset.sum_eq_zero
  intro j _
  have hx : sumAt (keys p) z j = 0 := by
    by_contra hn
    have hm := (survival hc _ _).mpr hn
    simp [hs] at hm
  rw [hx,zero_mul]

theorem mul_eval (hc : Isolates c z) (p q : Poly) (xs : List ℂ) :
    (mulP c p q).eval z xs = p.eval z xs * q.eval z xs := by
  have hm (a b : Coeff) : (coeffMul c a b).eval z = a.eval z * b.eval z :=
    (emit_spec hc (readMul (decodeF_spec hc _) (decodeF_spec hc _))).1
  induction p with
  | nil => simp [mulP,Poly.eval]
  | cons a p ih =>
    rw [mulP,List.flatMap_cons,Poly.eval,List.map_append,List.sum_append]
    change _ + (mulP c p q).eval z xs = (a.2.eval z * (a.1.map fun i => xs[i]?.getD 0).prod + Poly.eval p z xs) * Poly.eval q z xs
    rw [ih,add_mul]
    congr 1
    rw [Poly.eval,List.map_map,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply,hm,List.map_append,List.prod_append]
    ring

theorem sub_eval (p q : Poly) (xs : List ℂ) :
    (subP p q).eval z xs = p.eval z xs - q.eval z xs := by
  have he (a : Coeff) : Coeff.eval (a.map fun b => (-b.1,b.2)) z = -a.eval z := by
    induction a with
    | nil => simp [Coeff.eval]
    | cons b a ih =>
      simp only [Coeff.eval,List.map_cons,List.foldr_cons,Int.cast_neg,neg_div,
        neg_add] at *
      rw [ih,mul_neg]
  rw [subP,Poly.eval,List.map_append,List.sum_append,sub_eq_add_neg]
  congr 1
  induction q with
  | nil => simp [minusP,Poly.eval]
  | cons a q ih =>
    simp only [minusP,Poly.eval,List.map_cons,List.sum_cons,he,neg_mul,neg_add] at *
    rw [ih]

theorem ideal_sound (hc : Isolates c z) {t : Task} {l : Polys} (h : proves c t l = true)
    (xs : List ℂ) (hx : ∀ p ∈ t.1, p.eval z xs = 0) : t.2.eval z xs = 0 := by
  simp only [proves,Bool.and_eq_true] at h
  have he := group_zero hc h.2 xs
  rw [sub_eval,sub_eq_zero] at he
  rw [he,dotP,List.flatMap_def,Poly.eval,List.map_flatten,List.sum_flatten]
  simp only [List.map_map]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  change (mulP c (getP t.1 i) (getP l i)).eval z xs = 0
  rw [mul_eval hc,hx,zero_mul]
  simp [getP,List.mem_range.mp hi]

-- Differentiation deletes each occurrence in turn, including repeated letters.
def cutWord (a : Words) (i : ℕ) := R31Disc57.deleteColumn a i
def partialP (j : ℕ) (p : Poly) : Poly :=
  p.flatMap fun t => ((List.range t.1.length).filter fun i =>
    same (R31Disc57.col t.1 i) j).map fun i => (cutWord t.1 i,t.2)
def jac (m : ℕ) (p : Poly) := (List.range m).map fun i => partialP i p
abbrev Minor := Poly × Words
def expansion (c : FieldCode) (row : Polys) (s : Minor) :=
  (List.range s.2.length).map fun i =>
    (mulP c s.1 (mulP c [([],[(R31Disc57.signAt i,1)])]
      (getP row (R31Disc57.col s.2 i))),cutWord s.2 i)
def detP (c : FieldCode) (rows : List Polys) :=
  (rows.foldl (fun l a => l.flatMap (expansion c a))
    [(unitP,List.range rows.length)]).flatMap Prod.fst

-- H, homogeneous graph generators, extra log sections, common twist.
abbrev Spec := (Polys × Polys) × Polys × ℕ
-- Principal open, regular equations, boundary parameters, remaining parameters,
-- local coefficients in the indicated frame (one per positive section).
abbrev Site := (Poly × Polys) × (Polys × Polys) × Polys
abbrev Atlas := List (List Site)
abbrev Cert := (Spec × Atlas) × Tape × ℕ
abbrev Pivot := ℕ × ℕ

def fieldQ (q : Request) := q.1.2.1
def dimQ (q : Request) := q.2.2.1
def shiftP (q : Request) := atom (dimQ q - 1)
def graphP (q : Request) := q.2.2.2.1.1 ++ shiftP q
def basics (q : Request) := [graphP q,shiftP q,q.2.2.2.1.2]
def errorPlus (q : Request) := unitP :: (List.range (dimQ q)).map atom
def pivots (q : Request) (s : Spec) : List Pivot :=
  (List.range s.1.1.length).flatMap fun b => (List.range (dimQ q+1)).map fun i => (b,i)
def slot (q : Request) (v : Pivot) := v.1 * (dimQ q+1) + v.2
def widthQ (q : Request) (s : Spec) := s.1.1.length * (dimQ q + 1)
def embedP (q : Request) (s : Spec) := crossP (fieldQ q) s.1.1 (errorPlus q)
def forms (q : Request) (s : Spec) : Polys :=
  (List.range s.1.1.length).map fun b => (graphP q).map fun t =>
    (List.range (dimQ q+1) ++ List.replicate (degreeP (graphP q) - t.1.length) 0 ++
      t.1.map (fun i => i+1) |>.map (fun j => slot q (b,j)),t.2)
def nextWords (m : ℕ) (l : List Words) :=
  l.flatMap fun w => ((List.range m).filter fun i => !(w.any fun j => below j i)).map
    fun i => i :: w
def negatives (q : Request) (s : Spec) :=
  (Nat.repeat (nextWords (widthQ q s)) s.2.2 [[]]).map fun w =>
    prodP (fieldQ q) (w.map (getP (embedP q s)))
def positives (q : Request) (s : Spec) :=
  crossP (fieldQ q) (basics q) (negatives q s) ++ s.2.1
def denomC (a : Coeff) := a.foldr (fun t k => t.2 * k) 1
def denomP (a : Poly) := a.foldr (fun t k => denomC t.2 * k) 1
def primeGuard (q : Request) (s : Spec) (w : Tape) :=
  2 * separator (fieldQ q) q.1.2.2.1 * separator (fieldQ q) q.1.2.2.2.2.1 *
  denomC q.2.1 * (basics q ++ s.1.1 ++ forms q s ++ embedP q s ++
    (w.flatMap fun a => a)).foldr (fun a k => denomP a * k) 1
def extract (q : Request) (u : Cert) : Recipes :=
  let s := u.1.1
  ((positives q s,negatives q s),(errorPlus q,[unitP]),
    [[(Int.ofNat (primeGuard q s u.2.1),1)]],embedP q s,forms q s)

local instance pCol : Prog R31Disc57.col := by unfold R31Disc57.col; code_proof
local instance pDelete : Prog R31Disc57.deleteColumn := by unfold R31Disc57.deleteColumn; code_proof
local instance pSign : Prog R31Disc57.signAt := by unfold R31Disc57.signAt; code_proof
local instance pSep : Prog separator := separator_prog
local instance alg_cutWord : Prog cutWord := by unfold cutWord; code_proof
local instance alg_partialP : Prog partialP := by unfold partialP; code_proof
local instance alg_jac : Prog jac := by unfold jac; code_proof
local instance alg_expansion : Prog expansion := by unfold expansion; code_proof
local instance alg_detP : Prog detP := by unfold detP; code_proof
local instance alg_fieldQ : Prog fieldQ := by unfold fieldQ; code_proof
local instance alg_dimQ : Prog dimQ := by unfold dimQ; code_proof
local instance alg_shiftP : Prog shiftP := by unfold shiftP; code_proof
local instance alg_graphP : Prog graphP := by unfold graphP; code_proof
local instance alg_basics : Prog basics := by unfold basics; code_proof
local instance alg_errorPlus : Prog errorPlus := by unfold errorPlus; code_proof
local instance alg_pivots : Prog pivots := by unfold pivots; code_proof
local instance alg_slot : Prog slot := by unfold slot; code_proof
local instance alg_widthQ : Prog widthQ := by unfold widthQ; code_proof
local instance alg_embedP : Prog embedP := by unfold embedP; code_proof
local instance alg_forms : Prog forms := by unfold forms; code_proof
local instance alg_nextWords : Prog nextWords := by unfold nextWords; code_proof
local instance alg_negatives : Prog negatives := by unfold negatives; code_proof
local instance alg_positives : Prog positives := by unfold positives; code_proof
local instance alg_denomC : Prog denomC := by unfold denomC; code_proof
local instance alg_denomP : Prog denomP := by unfold denomP; code_proof
local instance alg_primeGuard : Prog primeGuard := by unfold primeGuard; code_proof
local instance alg_extract : Prog extract := by unfold extract; dsimp only; code_proof

-- All ideal tests are literal linear combinations in polynomial rings.
-- Variable m is the inverse of the principal-open function.
-- Variable m+1 is the inverse of the coordinate product on a graph chart.
def inIdeal (a b : Polys) : List Task := b.map fun p => (a,p)
def inverseEq (c : FieldCode) (p : Poly) (j : ℕ) := subP (mulP c p (atom j)) unitP
def torusEq (q : Request) :=
  subP (prodP (fieldQ q) ((List.range (dimQ q+1)).map atom)) unitP
def onTorus (q : Request) (s : Spec) : List Task :=
  let u := embedP q s
  let r := torusEq q
  [(r :: u,unitP),
    (r :: inverseEq (fieldQ q) (graphP q) (dimQ q+1) ::
      (forms q s).map (substP (fieldQ q) u),unitP)] ++
    inIdeal [r] (s.1.2.map (substP (fieldQ q) u))
def baseI (q : Request) (s : Spec) (v : Pivot) :=
  subP (atom (slot q v)) unitP :: s.1.2
def rankOne (q : Request) (s : Spec) (v : Pivot) :=
  (pivots q s).map fun j => subP (atom (slot q j))
    (mulP (fieldQ q) (atom (slot q (v.1,j.2))) (atom (slot q (j.1,v.2))))
def y0 (q : Request) (v : Pivot) := atom (slot q (v.1,0))
def tailY (q : Request) (v : Pivot) :=
  (List.range (dimQ q)).map fun j => atom (slot q (v.1,j+1))
def divisorP (q : Request) (v : Pivot) :=
  prodP (fieldQ q) (y0 q v :: tailY q v)
def back (q : Request) (s : Spec) (v : Pivot) :=
  let f := mulP (fieldQ q)
  let w := atom (widthQ q s+1)
  let t := tailY q v
  t.map (f (f (prodP (fieldQ q) t) w)) ++
    [f (power (fieldQ q) (y0 q v) (dimQ q+1)) w]
def torusI (q : Request) (s : Spec) (v : Pivot) :=
  inverseEq (fieldQ q) (divisorP q v) (widthQ q s+1) :: baseI q s v
def forward (q : Request) (s : Spec) (v : Pivot) :=
  (embedP q s).map (substP (fieldQ q) (back q s v))
def roundTrip (q : Request) (s : Spec) (v : Pivot) :=
  let u := forward q s v
  (List.range (widthQ q s)).map fun j => subP (getP u j)
    (mulP (fieldQ q) (atom j) (getP u (slot q v)))
def siteI (q : Request) (s : Spec) (v : Pivot) (l : Site) :=
  inverseEq (fieldQ q) l.1.1 (widthQ q s) :: baseI q s v
def frameJ (q : Request) (s : Spec) (l : Site) := detP (fieldQ q)
  ((l.1.2 ++ l.2.1.1 ++ l.2.1.2).map (jac (widthQ q s)))
def logRow (c : FieldCode) (m : ℕ) (y a : Poly) :=
  (List.range m).map fun i => subP (mulP c y (partialP i a)) (mulP c a (partialP i y))
def pullJ (q : Request) (s : Spec) (v : Pivot) (l : Site) :=
  detP (fieldQ q) (l.1.2.map (jac (widthQ q s)) ++
    (tailY q v).map (logRow (fieldQ q) (widthQ q s) (y0 q v)))
def graphHom (q : Request) (v : Pivot) : Poly :=
  (graphP q).map fun t => ((List.replicate (degreeP (graphP q) - t.1.length) 0 ++
    t.1.map (fun i => i+1)).map (fun j => slot q (v.1,j)),t.2)
def boundary (q : Request) (v : Pivot) :=
  mulP (fieldQ q) (divisorP q v) (graphHom q v)
def reducedP (q : Request) (l : Site) := prodP (fieldQ q) l.2.1.1

-- In the function field compare p*(omega/g) with a*(dw/E)*U_k^e.
-- The single determinant quotient records the orientation of both wedges.
def factorLeft (q : Request) (s : Spec) (v : Pivot) (l : Site) :=
  prodP (fieldQ q) [reducedP q l,pullJ q s v l,
    power (fieldQ q) (y0 q v) (degreeP (graphP q))]
def factorRight (q : Request) (s : Spec) (v : Pivot) (l : Site) :=
  prodP (fieldQ q) [frameJ q s l,power (fieldQ q) (y0 q v) (dimQ q),
    prodP (fieldQ q) (tailY q v),graphHom q v,
    power (fieldQ q) (getP (forward q s v) (slot q v)) s.2.2]
def divisionEq (q : Request) (s : Spec) (v : Pivot) (l : Site) (i : ℕ) :=
  subP (mulP (fieldQ q) (factorLeft q s v l)
    (substP (fieldQ q) (back q s v) (getP (positives q s) i)))
    (mulP (fieldQ q) (factorRight q s v l) (getP l.2.2 i))
def localTasks (q : Request) (s : Spec) (v : Pivot) (l : Site) (k : ℕ) : List Task :=
  let a := siteI q s v l
  let inv := inverseEq (fieldQ q) l.1.1 (widthQ q s)
  let b := boundary q v
  let e := reducedP q l
  inIdeal a l.1.2 ++ inIdeal (inv :: l.1.2) (baseI q s v) ++
    [(frameJ q s l :: a,unitP),(e :: a,b),(b :: a,power (fieldQ q) e (k+1)),
     (l.2.2 ++ a,unitP)] ++
    inIdeal (inv :: torusI q s v) ((List.range (positives q s).length).map
      (divisionEq q s v l))
def chartTasks (q : Request) (s : Spec) (v : Pivot) (ls : List Site) (k : ℕ) : List Task :=
  let a := baseI q s v
  [(ls.map (fun l => l.1.1) ++ a,unitP)] ++ inIdeal a (rankOne q s v) ++
    inIdeal (torusI q s v) (roundTrip q s v) ++ ls.flatMap fun l => localTasks q s v l k
def atChart (a : Atlas) (i : ℕ) := a[i]?.getD []
def obligations (q : Request) (s : Spec) (a : Atlas) (k : ℕ) :=
  onTorus q s ++ (List.range (pivots q s).length).flatMap fun i =>
    chartTasks q s ((pivots q s)[i]?.getD (0,0)) (atChart a i) k
def siteOK (q : Request) (s : Spec) (l : Site) :=
  let m := widthQ q s
  let w := l.2.1.1 ++ l.2.1.2
  same (l.1.2.length + dimQ q) m && same w.length (dimQ q) &&
  same l.2.2.length (positives q s).length && neat m (l.1.1 :: (l.1.2 ++ w)) &&
  neat (m+1) l.2.2
def shaped (q : Request) (s : Spec) (a : Atlas) :=
  !(s.1.1.isEmpty) && same a.length (pivots q s).length &&
  neat (dimQ q+1) (s.1.1 ++ s.2.1) && neat (widthQ q s) s.1.2 &&
  !(s.1.2.any fun p => !(homog p)) && !(a.any fun ls => ls.any fun l => !(siteOK q s l))
def admissible (q : Request) :=
  same (Encodable.encode q) (Encodable.encode (ask q.1)) && below 0 q.2.2.2.2 && cleanC q.2.1 &&
    neat (dimQ q - 1) [q.2.2.2.1.1,q.2.2.2.1.2]
local instance alg_inIdeal : Prog inIdeal := by unfold inIdeal; code_proof
local instance alg_inverseEq : Prog inverseEq := by unfold inverseEq; code_proof
local instance alg_torusEq : Prog torusEq := by unfold torusEq; code_proof
local instance alg_onTorus : Prog onTorus := by unfold onTorus; dsimp only; code_proof
local instance alg_baseI : Prog baseI := by unfold baseI; code_proof
local instance alg_rankOne : Prog rankOne := by unfold rankOne; code_proof
local instance alg_y0 : Prog y0 := by unfold y0; code_proof
local instance alg_tailY : Prog tailY := by unfold tailY; code_proof
local instance alg_divisorP : Prog divisorP := by unfold divisorP; code_proof
local instance alg_back : Prog back := by unfold back; dsimp only; code_proof
local instance alg_torusI : Prog torusI := by unfold torusI; code_proof
local instance alg_forward : Prog forward := by unfold forward; code_proof
local instance alg_roundTrip : Prog roundTrip := by unfold roundTrip; dsimp only; code_proof
local instance alg_siteI : Prog siteI := by unfold siteI; code_proof
local instance alg_frameJ : Prog frameJ := by unfold frameJ; code_proof
local instance alg_logRow : Prog logRow := by unfold logRow; code_proof
local instance alg_pullJ : Prog pullJ := by unfold pullJ; code_proof
local instance alg_graphHom : Prog graphHom := by unfold graphHom; code_proof
local instance alg_boundary : Prog boundary := by unfold boundary; code_proof
local instance alg_reducedP : Prog reducedP := by unfold reducedP; code_proof
local instance alg_factorLeft : Prog factorLeft := by unfold factorLeft; code_proof
local instance alg_factorRight : Prog factorRight := by unfold factorRight; code_proof
local instance alg_divisionEq : Prog divisionEq := by unfold divisionEq; code_proof
local instance alg_localTasks : Prog localTasks := by unfold localTasks; dsimp only; code_proof
local instance alg_chartTasks : Prog chartTasks := by unfold chartTasks; dsimp only; code_proof
local instance alg_atChart : Prog atChart := by unfold atChart; code_proof
local instance alg_obligations : Prog obligations := by unfold obligations; code_proof
local instance alg_siteOK : Prog siteOK := by unfold siteOK; dsimp only; code_proof
local instance alg_shaped : Prog shaped := by unfold shaped; code_proof
local instance pAsk : Prog ask := fromComp ask_comp
local instance pCodeQ : Prog (@Encodable.encode Request _) := fromComp Computable.encode
local instance alg_admissible : Prog admissible := by unfold admissible; code_proof

def goalsFor (q : Request) (u : Cert) := obligations q u.1.1 u.1.2 u.2.2
def verify (q : Request) (u : Cert) :=
  admissible q && shaped q u.1.1 u.1.2 &&
  below 0 (primeGuard q u.1.1 u.2.1) &&
  checks (fieldQ q) (goalsFor q u) u.2.1
def Equations (q : Request) (h : Recipes) : Prop :=
  ∃ u : Cert, verify q u = true ∧ h = extract q u
def Certified (q : Request) := ∃ u, verify q u = true
def decodeCert (m : ℕ) := (Encodable.decode (α := Cert) m).getD default
def trial58 (q : Request) (m : ℕ) := verify q (decodeCert m)
def choose58 (q : Request) := Nat.rfind fun m => Part.some (trial58 q m)
def finish58 (q : Request) (m : ℕ) := extract q (decodeCert m)
def service : Provider := fun q => Part.map (finish58 q) (choose58 q)

local instance pGoals : Prog goalsFor := by unfold goalsFor; code_proof
theorem verify_comp : Computable₂ verify := by
  apply toComp₂
  unfold verify
  code_proof

theorem service_partrec : Partrec service := by
  have hd : Computable decodeCert :=
    Computable.option_getD Computable.decode (Computable.const default)
  have : Prog decodeCert := fromComp hd
  have : Prog verify := fromComp₂ verify_comp
  have ht : Computable₂ trial58 := by apply toComp₂; unfold trial58; code_proof
  have hr : Computable₂ finish58 := by apply toComp₂; unfold finish58; code_proof
  exact (Partrec.rfind ht.partrec₂).map hr

theorem served_partrec : Partrec (serve service) := serve_partrec service_partrec

theorem before_answer {q : Request} {h : Recipes} (hh : h ∈ service q) : Equations q h := by
  obtain ⟨hd,he⟩ := hh
  have hm : (choose58 q).get hd ∈ choose58 q := ⟨hd,rfl⟩
  exact ⟨_,(Part.mem_some_iff.mp (Nat.mem_rfind.mp hm).1).symm,he.symm⟩

theorem terminates {q : Request} (h : Certified q) :
    ∃ a ∈ service q, Equations q a := by
  have hex : ∃ m, trial58 q m = true := by
    obtain ⟨u,hu⟩ := h
    exact ⟨Encodable.encode u,by rwa [trial58,decodeCert,Encodable.encodek,Option.getD_some]⟩
  have hq : Nat.find hex ∈ choose58 q := Nat.mem_rfind.mpr
    ⟨Part.mem_some_iff.mpr (Nat.find_spec hex).symm,
      fun hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hex hm)).symm⟩
  exact ⟨_,Part.mem_map (finish58 q) hq,before_answer (Part.mem_map (finish58 q) hq)⟩

theorem exact_domain (q : Request) : (∃ a, a ∈ service q) ↔ Certified q := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨u,hu,_⟩ := before_answer ha
    exact ⟨u,hu⟩
  · intro h
    obtain ⟨a,ha,_⟩ := terminates h
    exact ⟨a,ha⟩

theorem every_equation {q : Request} {u : Cert} (hc : Isolates (fieldQ q) z)
    (hu : verify q u = true) {t : Task} (ht : t ∈ goalsFor q u)
    (xs : List ℂ) (hx : ∀ p ∈ t.1, p.eval z xs = 0) : t.2.eval z xs = 0 := by
  simp only [verify,checks,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false] at hu
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem ht
  have h := hu.2.2 i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi,Option.getD_some,he] at h
  exact ideal_sound hc (Bool.eq_true_of_not_eq_false h) xs hx

theorem unit_ideal {q : Request} {u : Cert} (hc : Isolates (fieldQ q) z)
    (hu : verify q u = true) {a b : Polys} (ht : (a ++ b,unitP) ∈ goalsFor q u)
    (xs : List ℂ) (hx : ∀ p ∈ b, p.eval z xs = 0) :
    ∃ p ∈ a, p.eval z xs ≠ 0 := by
  by_contra! h
  have he : unitP.eval z xs = 0 := every_equation hc hu ht xs (by
    intro p hp
    exact (List.mem_append.mp hp).elim (h p) (hx p))
  simp [unitP,Poly.eval,Coeff.eval] at he

theorem chart_in {q : Request} {u : Cert} {i : ℕ} (hi : i < (pivots q u.1.1).length)
    {t : Task} (ht : t ∈ chartTasks q u.1.1 ((pivots q u.1.1)[i]?.getD (0,0))
      (atChart u.1.2 i) u.2.2) : t ∈ goalsFor q u :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,ht⟩)

theorem cover_and_generate {q : Request} {u : Cert} (hc : Isolates (fieldQ q) z)
    (hu : verify q u = true) (i : ℕ) (hi : i < (pivots q u.1.1).length) :
    let s := u.1.1
    let v := (pivots q s)[i]?.getD (0,0)
    let ls := atChart u.1.2 i
    (∀ xs : List ℂ, (∀ p ∈ baseI q s v, p.eval z xs = 0) →
      ∃ l ∈ ls, l.1.1.eval z xs ≠ 0) ∧
    ∀ l ∈ ls, ∀ xs : List ℂ, (∀ p ∈ siteI q s v l, p.eval z xs = 0) →
      Poly.eval (frameJ q s l) z xs ≠ 0 ∧ ∃ p ∈ l.2.2, p.eval z xs ≠ 0 := by
  intro s v ls
  constructor
  · intro xs hx
    have ht : (ls.map (fun l => l.1.1) ++ baseI q s v,unitP) ∈ goalsFor q u := by
      apply chart_in hi
      simp only [chartTasks,List.mem_append,List.mem_singleton]
      exact .inl (.inl (.inl rfl))
    obtain ⟨p,hp,he⟩ := unit_ideal hc hu ht xs hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact ⟨l,hl,he⟩
  · intro l hl xs hx
    have inc (t : Task) (ht : t ∈ localTasks q s v l u.2.2) : t ∈ goalsFor q u :=
      chart_in hi (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,ht⟩))
    have hj : ([frameJ q s l] ++ siteI q s v l,unitP) ∈ goalsFor q u :=
      inc _ (by simp [localTasks])
    have hg : (l.2.2 ++ siteI q s v l,unitP) ∈ goalsFor q u :=
      inc _ (by simp [localTasks])
    obtain ⟨p,hp,he⟩ := unit_ideal hc hu hj xs hx
    rw [List.mem_singleton] at hp
    exact ⟨hp ▸ he,unit_ideal hc hu hg xs hx⟩

theorem exact_request {q : Request} {h : Recipes} (hh : h ∈ service q) :
    q = ask q.1 ∧ 0 < q.2.2.2.2 ∧
    (R31Effective.Code.packet (fill q h)).1.1 = minimal (fieldQ q) ∧
    (R31Effective.Code.packet (fill q h)).2 = (1,1,q.2.2.2.2) ∧
    ∃ u, verify q u = true ∧ h = extract q u ∧
      u.1.2.length = (pivots q u.1.1).length ∧ 0 < primeGuard q u.1.1 u.2.1 := by
  obtain ⟨u,hu,he⟩ := before_answer hh
  have ha := hu
  simp only [verify,admissible,shaped,Bool.and_eq_true,same,below,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨hq,hd⟩,_⟩,_⟩,⟨⟨⟨⟨⟨_,hl⟩,_⟩,_⟩,_⟩,_⟩⟩,hg⟩,_⟩ := ha
  have eq := Encodable.encode_injective hq
  refine ⟨eq,hd,congrArg (fun a : Request => a.2.1) eq,?_,u,hu,he,hl,hg⟩
  exact Prod.ext rfl (Prod.ext rfl (Nat.sub_add_cancel hd))

open R31Expand56.Ready Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Positivity SkolemPositivity.Arithmetic.Roth.Subspace

def Required (f : Solver) (a : State) :=
  (∃ t, R31Roots57.Path f (serve service) R31Disc57.discriminant t ∧
    a ∈ openState (install (payload t))) ∧ alone a.1.2.1 = false ∧ Observed a none

def Coverage (f : Solver) := ∀ a, Required f a → Certified (ask a)

-- No partial-function membership, path extension or returned cut in the test.
-- This separate interpretation concerns *every* accepted certificate.
def Interprets (f : Solver) :=
  ∀ a, Required f a → ∀ h, Equations (ask a) h →
    ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
      (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
      (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
      (p : ℕ → K[X]) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Fixed σ α z c o ambient V v → Local σ z c o ambient V v a.1 a.2 p b G g →
    ∃ (P : Problem) (β : P.K), P.Encoded β (R31Effective.Code.packet (fill (ask a) h)) ∧
    ∀ (q : Poly) (C : ℤ), 0 < C → P.b = 1 →
      ∀ patch, P.patches = [patch] → (R31Effective.Code.equation (r+2)).Encodes β patch →
        (patch.outside β q : Set P.X).Nonempty → P.Correct (P.exception β patch q) C →
        Invoice σ z V v a.1 a.2 p b g q (NumberField.discr K).natAbs C.toNat

theorem supplies {f : Solver} (hcov : Coverage f) (hi : Interprets f) :
    Provides f (serve service) := by
  intro t ht a ha hn K hK hN σ α z c o n ambient V v p b G r g hf hx
  have req : Required f a :=
    ⟨⟨t,ht,ha⟩,hn,K,hK,hN,σ,α,z,c,o,n,ambient,V,v,p,b,G,r,g,hf,hx,by simp⟩
  obtain ⟨h,hh,he⟩ := terminates (hcov a req)
  obtain ⟨P,β,hp,hbill⟩ := hi a req h he K hK hN σ α z c o n ambient V v p b G r g hf hx
  exact from_correct hx hh hp hbill

theorem consumer
    (hc : ∀ f : Solver, Partrec f → Positive f → Coverage f)
    (hi : ∀ f : Solver, Partrec f → Positive f → Interprets f) :
    solveSpec → SkolemPositivity.Statement := by
  intro h
  obtain ⟨f,hf,hs⟩ := positive_iff.mp h
  obtain ⟨B,hB,_,hcut⟩ :=
    cutoff_normalized hf hs service_partrec (supplies (hc f hf hs) (hi f hf hs))
  exact Frozen.direct ⟨B,hB,hcut⟩

theorem live_request (f : Solver) (M : ℕ) : Required f (seedState (Moving.datum M) 0) := by
  let d := Moving.datum M
  have hl : live d = true := (Moving.witness M).1
  refine ⟨⟨_,.root d 0 hl (period_pos d),by rw [(open_root d 0).1]; exact Part.mem_some _⟩,
    ?_,root_fixed hl 0 none (by simp)⟩
  obtain ⟨z,γ,R,hr⟩ := extracted hl
  have h := Moving.presentation M
  obtain ⟨e,he⟩ := same_form h hr.1
  have hd (i : Fin 2) : (e i).val ∈ Encode.dom (obtainTicket d).1 := by
    have hh : i ∈ dominantIndices (Example.bases Moving.P) := by
      rw [Example.shape]
      simp
    rw [congrArg Encode.dom hr.2.1]
    apply (Encode.profile_dom γ R _).mpr
    simpa only [dominantIndices,Finset.mem_filter,Finset.mem_univ,(he i).1,
      same_radius h hr.1] using hh
  change alone (Encode.dom (obtainTicket d).1) = false
  by_contra hh
  have allEq (i : Fin 2) : (e i).val = R31Successors57.firstOf (Encode.dom (obtainTicket d).1) := by
    by_contra hne
    apply hh
    simp only [alone,Bool.not_eq_false',List.any_eq_true]
    exact ⟨_,hd i,by simp [same,hne]⟩
  exact (show (0 : Fin 2) ≠ 1 by decide) (e.injective (Fin.ext ((allEq 0).trans (allEq 1).symm)))

theorem nonvacuous (f : Solver) (M : ℕ) (hc : Coverage f) :
    ∃ h ∈ service (ask (seedState (Moving.datum M) 0)),
      Equations (ask (seedState (Moving.datum M) 0)) h :=
  terminates (hc _ (live_request f M))

end R31Recipes58

namespace R31Recipes58
open Polynomial R31Expand56 R31Producer57 R31Relations57 R31Places57 R31Walk57
open R31Roots57 R31Query57 R31Target57 Row31 Row31.Machine Row31.Ladder
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers

theorem actual_data (a : State) (u : Cert) :
    let q := ask a
    let s := u.1.1
    fill q (extract q u) = R31Graph57.Request.data (minimal a.2.1) (dimQ q)
      (positives q s) (negatives q s) (embedP q s) (forms q s) (primeGuard q s u.2.1)
      (dim a.2.1) a.1.2.2.1 (R31Query57.allowance a.2.1 a.2.2.1 a.2.2.2.2.1) := by
  rfl

theorem positive_codes {l : Coeff} (h : ∀ t ∈ l, 0 < t.2) : cleanC l = true := by
  simp only [cleanC,Bool.not_eq_true',List.any_eq_false,same,decide_eq_true_eq]
  exact fun t ht => (h t ht).ne'

theorem good_clean {r : ℕ} {p : Poly} (h : R31Query57.Good r p) :
    clean (r+2-1) p = true := by
  simp only [clean,Bool.not_eq_true',List.any_eq_false,Bool.or_eq_true,not_or]
  intro t ht
  obtain ⟨hl,hd⟩ := h t ht
  refine ⟨?_,by simp [positive_codes hd]⟩
  simp only [List.any_eq_true,not_exists,not_and,Bool.not_eq_true',below]
  intro i hi
  have := hl i hi
  simp [this]

theorem preconditions {f : Solver} {a : State} (h : Required f a) :
    admissible (ask a) = true ∧ ∃ z, Isolates (fieldQ (ask a)) z := by
  obtain ⟨_,hn,K,hK,hN,σ,α,z,c,o,n,ambient,V,v,p,b,G,r,g,hf,hx,_⟩ := h
  obtain ⟨hm,hd,h1,h2,_,ht,_⟩ := ask_spec hf.1 hx hn
  refine ⟨?_,z,by change Isolates a.2.1 z; rw [hx.1]; exact hf.1.1⟩
  change (ask a).2.1 = minimal c at hm
  change dimQ (ask a) = r+2 at hd
  unfold admissible
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨decide_eq_true rfl,decide_eq_true ht⟩,hm.symm ▸
    positive_codes (minimal_spec hf.1.1).2.1⟩,?_⟩
  rw [hd]
  have hp : clean (r+2-1) (ask a).2.2.2.1.1 = true := good_clean h1
  have hj : clean (r+2-1) (ask a).2.2.2.1.2 = true := good_clean h2
  simp [neat]
  exact ⟨hp,hj⟩

-- The remaining algebra can be supplied as simultaneous coefficient equalities.
-- No index of a successful trial or bound on the enumeration is requested.
def Combination (c : FieldCode) (t : Task) (l : Polys) :=
  t.1.length = l.length ∧ (∀ p ∈ l, ∀ b ∈ p, ∀ d ∈ b.2, 0 < d.2) ∧
  ∀ z, Isolates c z → ∀ j, sumAt (keys (subP t.2 (dotP c t.1 l))) z j = 0

def Algebraic (q : Request) :=
  ∃ (s : Spec) (a : Atlas) (k : ℕ) (w : Tape),
    shaped q s a = true ∧ 0 < primeGuard q s w ∧
    let ts := obligations q s a k
    ts.length = w.length ∧ ∀ i < ts.length,
      Combination (fieldQ q) (ts[i]?.getD ([],[])) (w[i]?.getD [])

theorem combination_iff {c : FieldCode} {z : ℂ} (hc : Isolates c z) (t : Task) (l : Polys) :
    Combination c t l ↔ proves c t l = true := by
  have hv (p : Poly) :
      (∀ w, Isolates c w → ∀ j, sumAt (keys p) w j = 0) ↔ vanishes c p = true := by
    rw [vanishes,List.isEmpty_iff]
    constructor
    · intro h
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      exact (survival hc _ _).mp hj (h z hc j)
    · intro he w hw j
      by_contra hn
      have hm := (survival hw _ _).mpr hn
      simp [he] at hm
  have hd (a : Coeff) : cleanC a = true ↔ ∀ d ∈ a, 0 < d.2 := by
    simp [cleanC,same,Nat.pos_iff_ne_zero]
  simp only [Combination,hv,proves,Bool.and_eq_true,same,decide_eq_true_eq,and_assoc]
  have hx : (!(l.any fun a => a.any fun b => !(cleanC b.2))) = true ↔
      ∀ p ∈ l, ∀ b ∈ p, ∀ d ∈ b.2, 0 < d.2 := by simp [hd]
  rw [hx]

theorem certification_iff {f : Solver} {a : State} (h : Required f a) :
    Certified (ask a) ↔ Algebraic (ask a) := by
  obtain ⟨ha,z,hz⟩ := preconditions h
  have he (u : Cert) : verify (ask a) u = true ↔
      shaped (ask a) u.1.1 u.1.2 = true ∧ 0 < primeGuard (ask a) u.1.1 u.2.1 ∧
      (goalsFor (ask a) u).length = u.2.1.length ∧
      ∀ i < (goalsFor (ask a) u).length, Combination (fieldQ (ask a))
        ((goalsFor (ask a) u)[i]?.getD ([],[])) (u.2.1[i]?.getD []) := by
    simp only [verify,checks,ha,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,
      List.mem_range,Bool.not_eq_false,combination_iff hz,same,below,decide_eq_true_eq,
      true_and,and_assoc]
  constructor
  · rintro ⟨⟨⟨s,b⟩,w,k⟩,hu⟩
    exact ⟨s,b,k,w,(he _).mp hu⟩
  · rintro ⟨s,b,k,w,hu⟩
    exact ⟨((s,b),w,k),(he _).mpr hu⟩

theorem from_algebra
    (hc : ∀ f : Solver, Partrec f → Positive f → ∀ a, Required f a → Algebraic (ask a))
    (hi : ∀ f : Solver, Partrec f → Positive f → Interprets f) :
    solveSpec → SkolemPositivity.Statement :=
  consumer (fun f hp hs a ha => (certification_iff ha).mpr (hc f hp hs a ha)) hi

end R31Recipes58

namespace R31Recipes58
open R31Expand56 R31Query57 R31Walk57 Row31.Machine OAI.NumberTheory.EffectiveVojta
variable {q : Request} {u : Cert} {z : ℂ}

theorem two_units (hc : Isolates (fieldQ q) z) (hu : verify q u = true) :
    let s := u.1.1
    let y := embedP q s
    (∀ xs : List ℂ, (torusEq q).eval z xs = 0 → ∃ p ∈ y, p.eval z xs ≠ 0) ∧
    ∀ xs : List ℂ, (torusEq q).eval z xs = 0 →
      (inverseEq (fieldQ q) (graphP q) (dimQ q+1)).eval z xs = 0 →
      ∃ p ∈ (forms q s).map (substP (fieldQ q) y), p.eval z xs ≠ 0 := by
  intro s y
  have useUnit (a b : Polys) (h : (a ++ b,unitP) ∈ goalsFor q u) (xs : List ℂ)
      (hx : ∀ p ∈ a, p.eval z xs = 0) : ∃ p ∈ b, p.eval z xs ≠ 0 := by
    by_contra! he
    have hz : unitP.eval z xs = 0 := every_equation hc hu h xs (by
      intro p hp
      exact (List.mem_append.mp hp).elim (hx p) (he p))
    simp [unitP,Poly.eval,Coeff.eval] at hz
  constructor
  · intro xs hx
    apply useUnit [torusEq q] y (List.mem_append_left _ List.mem_cons_self) xs
    simpa using hx
  · intro xs hx hy
    apply useUnit [torusEq q,inverseEq (fieldQ q) (graphP q) (dimQ q+1)] _
      (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) xs
    simp [hx,hy]

theorem division_sound (hc : Isolates (fieldQ q) z) (hu : verify q u = true)
    (i : ℕ) (hi : i < (pivots q u.1.1).length) :
    let s := u.1.1
    let v := (pivots q s)[i]?.getD (0,0)
    ∀ l ∈ atChart u.1.2 i, ∀ j < (positives q s).length, ∀ xs : List ℂ,
    (∀ p ∈ inverseEq (fieldQ q) l.1.1 (widthQ q s) :: torusI q s v, p.eval z xs = 0) →
    Poly.eval (factorLeft q s v l) z xs *
      (substP (fieldQ q) (back q s v) (getP (positives q s) j)).eval z xs =
    Poly.eval (factorRight q s v l) z xs * (getP l.2.2 j).eval z xs := by
  intro s v l hl j hj xs hx
  have ht : (inverseEq (fieldQ q) l.1.1 (widthQ q s) :: torusI q s v,
      divisionEq q s v l j) ∈ goalsFor q u := by
    apply chart_in hi
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,List.mem_append_right _
      (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,rfl⟩)⟩)
  have he : Poly.eval (divisionEq q s v l j) z xs = 0 := every_equation hc hu ht xs hx
  rwa [divisionEq,sub_eval,mul_eval hc,mul_eval hc,sub_eq_zero] at he

theorem reject_change {a : State} (hne : q.1 = a) (h : q ≠ ask a) :
    ¬Certified q := by
  intro hc
  obtain ⟨_,hh,_⟩ := terminates hc
  exact h ((exact_request hh).1.trans (congrArg ask hne))

theorem reject_omission (hl : u.1.2.length ≠ (pivots q u.1.1).length) :
    verify q u = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [verify,shaped,Bool.and_eq_true,same,decide_eq_true_eq] at h
  exact hl h.1.1.2.1.1.1.1.2

theorem controls :
    (partialP 1 [([1,0,1],[(1,1)])]) = [([0,1],[(1,1)]),([1,0],[(1,1)])] ∧
    clean 3 [([1,0,1],[(1,1)])] = true ∧ clean 3 [([1,0,1],[(1,0)])] = false ∧
    (nextWords 2 (nextWords 2 [[]])).length = 3 ∧
    (nextWords 4 (nextWords 4 [[]])).length = 10 := by decide

end R31Recipes58
