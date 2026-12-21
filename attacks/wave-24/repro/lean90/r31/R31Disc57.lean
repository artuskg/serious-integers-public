import R31Roots57

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000
noncomputable section
namespace R31Disc57
open Matrix Module NumberField R31Expand56 R31Producer57 R31Relations57 R31Finite57
open R31Pullback57 Row31 Row31.Machine OAI.NumberTheory.EffectiveVojta
open scoped NumberField

/- Finite Laplace expansion on a list of unfinished minors. -/
abbrev Task := ℤ × ℕ × List ℕ
def col (s : List ℕ) (i : ℕ) := s[i]?.getD 0
def deleteColumn (s : List ℕ) (j : ℕ) :=
  (List.range (s.length-1)).map (fun i => col s (bif below i j then i else i+1))
def signAt (j : ℕ) := Nat.repeat (fun a : ℤ => -a) j 1
def branch (A : Rows) (x : Task) (j : ℕ) : Task :=
  (x.1 * (signAt j * coord (matrixRow A x.2.1) (col x.2.2 j)),
    x.2.1+1,deleteColumn x.2.2 j)
def splitOne (A : Rows) (x : Task) := (List.range x.2.2.length).map (branch A x)
def step (A : Rows) (l : List Task) := l.flatMap (splitOne A)
def tally (l : List Task) := l.foldr (fun u a => u.1 + a) 0
def result (A : Rows) (n : ℕ) (l : List Task) := tally (Nat.repeat (step A) n l)
def detCode (A : Rows) (n : ℕ) := result A n [(1,0,List.range n)]

theorem det_prog : Prog detCode := by
  have : Prog coord := by unfold coord; code_proof
  have : Prog matrixRow := by unfold matrixRow; code_proof
  have : Prog col := by unfold col; code_proof
  have : Prog deleteColumn := by unfold deleteColumn; code_proof
  have : Prog signAt := by unfold signAt; code_proof
  have : Prog branch := by unfold branch; code_proof
  have : Prog splitOne := by unfold splitOne; code_proof
  have : Prog step := by unfold step; code_proof
  have : Prog tally := by unfold tally; code_proof
  have : Prog result := by unfold result; code_proof
  have he : Prog detCode := by unfold detCode; code_proof
  exact he

theorem repeat_push {α : Type} (f : α → α) (n : ℕ) (x : α) :
    Nat.repeat f (n+1) x = Nat.repeat f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem sign_eq (j : ℕ) : signAt j = (-1:ℤ)^j := by
  induction j with
  | zero => simp [signAt,Nat.repeat]
  | succ j ih =>
    change -signAt j = _
    rw [ih,pow_succ,mul_neg_one]

theorem result_add (A : Rows) (n : ℕ) (l t : List Task) :
    result A n (l ++ t) = result A n l + result A n t := by
  induction n generalizing l t with
  | zero =>
    change tally (l ++ t) = tally l + tally t
    induction l with
    | nil => simp [tally]
    | cons a l ih =>
      change a.1 + tally (l ++ t) = a.1 + tally l + tally t
      rw [ih,add_assoc]
  | succ n ih =>
    simp only [result,repeat_push,step,List.flatMap_append]
    exact ih _ _

theorem result_sum (A : Rows) (n : ℕ) (l : List Task) :
    result A n l = (l.map fun x => result A n [x]).sum := by
  induction l with
  | nil =>
    have h : Nat.repeat (step A) n [] = [] := by
      induction n with
      | zero => rfl
      | succ n ih => rw [repeat_push]; exact ih
    rw [result,h]
    rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,← ih,← result_add]
    rfl

def view (A : Rows) (x : Task) (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  of fun i j => coord (matrixRow A (x.2.1+i.val)) (col x.2.2 j.val)

theorem minor_eq (A : Rows) (x : Task) (d : ℕ) (h : x.2.2.length = d+1)
    (j : Fin (d+1)) :
    view A (branch A x j.val) d = (view A x (d+1)).submatrix Fin.succ j.succAbove := by
  ext i k
  have he : col (deleteColumn x.2.2 j.val) k.val = col x.2.2 (j.succAbove k).val := by
    have hk : k.val < x.2.2.length-1 := by rw [h,Nat.add_sub_cancel]; exact k.isLt
    rw [show col (deleteColumn x.2.2 j.val) k.val = _ from
      congrArg (fun v : Option ℕ => v.getD 0)
        (List.getElem?_map (l := List.range (x.2.2.length-1))
          (f := fun i => col x.2.2 (bif below i j.val then i else i+1)) (i := k.val)),
      List.getElem?_range hk,Option.map_some,Option.getD_some]
    rcases lt_or_ge k.castSucc j with hl|hl
    · rw [Fin.succAbove_of_castSucc_lt _ _ hl,below,decide_eq_true (show k.val < j.val from hl)]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ hl,below,decide_eq_false (show ¬ k.val < j.val from not_lt.mpr hl)]
      rfl
  simp only [view,branch,of_apply,submatrix_apply,he,Fin.val_succ]
  rw [add_assoc,add_comm 1]

theorem result_det (A : Rows) (x : Task) (d : ℕ) (h : x.2.2.length = d) :
    result A d [x] = x.1 * (view A x d).det := by
  induction d generalizing x with
  | zero => rw [det_fin_zero,mul_one]; exact add_zero _
  | succ d ih =>
    rw [result,repeat_push]
    change result A d (step A [x]) = _
    rw [step,List.flatMap_cons,List.flatMap_nil,List.append_nil,result_sum,splitOne,h,List.map_map,
      ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,← Fin.sum_univ_eq_sum_range,
      det_succ_row_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (branch A x j.val).2.2.length = d := by simp [branch,deleteColumn,h]
    rw [Function.comp_apply,ih _ hj,minor_eq _ _ _ h]
    simp only [branch,sign_eq,view,of_apply,Fin.val_zero,add_zero,mul_assoc]

theorem det_spec (A : Rows) (n : ℕ) : detCode A n = (of (matrix A n n)).det := by
  rw [detCode,result_det _ _ _ List.length_range,one_mul]
  congr 1
  ext i j
  simp [view,matrix,coord,col]

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev Mult (n : ℕ) := Fin n → Fin n → Square n
def correctTable (b : Fin n → 𝓞 K) (T : Mult n) :=
  ∀ i j k, (b i * b j) * b k = ∑ l, T i j l k • b l
def gram (T : Mult n) : Square n := of (fun i j => (T i j).trace)
def combination (b : Fin n → 𝓞 K) (a : Fin n → ℤ) : 𝓞 K := ∑ i, a i • b i
def divisible (b : Fin n → 𝓞 K) (a : Fin n → ℤ) (p : ℕ) :=
  IsIntegral ℤ ((combination b a : K) / (p : K))
def Saturated (b : Fin n → 𝓞 K) (q : ℕ) :=
  ∀ p : ℕ, 2 ≤ p → p ≤ q → ∀ a : Fin n → ℤ, (∀ i, 0 ≤ a i ∧ a i < p) →
    divisible b a p → a = 0

variable (B : Basis (Fin n) ℤ (𝓞 K)) (b : Fin n → 𝓞 K)

omit [NumberField K] in
theorem coordinates (a : Fin n → ℤ) (i : Fin n) :
    B.repr (combination b a) i = (B.toMatrix b *ᵥ a) i := by
  simp only [combination,map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,
    smul_eq_mul,mulVec,dotProduct,Basis.toMatrix_apply,mul_comm]

theorem divisible_iff (a : Fin n → ℤ) {p : ℕ} (hp : 0 < p) :
    divisible b a p ↔ ∀ i, (p : ℤ) ∣ (B.toMatrix b *ᵥ a) i := by
  have hn : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have eq : divisible b a p ↔ ∃ y : 𝓞 K, combination b a = (p : ℤ) • y := by
    constructor
    · intro h
      refine ⟨⟨_,h⟩,?_⟩
      apply Subtype.ext
      change (combination b a : K) = (p : ℤ) • ((combination b a : K) / (p : K))
      rw [zsmul_eq_mul,Int.cast_natCast,mul_div_cancel₀ _ hn]
    · rintro ⟨y,he⟩
      rw [divisible,he]
      change IsIntegral ℤ (((p : ℤ) • (y : K)) / (p : K))
      rw [zsmul_eq_mul,Int.cast_natCast,mul_div_cancel_left₀ _ hn]
      exact y.property
  rw [eq]
  constructor
  · rintro ⟨y,he⟩ i
    rw [← coordinates,he,map_smul,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    choose c hc using h
    refine ⟨B.equivFun.symm c,B.equivFun.injective ?_⟩
    rw [map_smul,LinearEquiv.apply_symm_apply]
    funext i
    rw [Basis.equivFun_apply,coordinates,hc]
    rfl

theorem basis_clean (q : ℕ) : Saturated B q := by
  intro p hp _ a ha h
  funext i
  have hi := (divisible_iff B B a (by omega : 0 < p)).mp h i
  rw [Basis.toMatrix_self,one_mulVec] at hi
  have hm := Int.emod_eq_zero_of_dvd hi
  rw [Int.emod_eq_of_lt (ha i).1 (ha i).2] at hm
  exact hm

theorem prime_good {q : ℕ} (h : Saturated b q) (p : ℕ) (hp : Nat.Prime p) (hle : p ≤ q) :
    ¬ p ∣ (B.toMatrix b).det.natAbs := by
  let _ : Fact p.Prime := ⟨hp⟩
  let A := B.toMatrix b
  let φ := Int.castRingHom (ZMod p)
  let M := φ.mapMatrix A
  have ker (x : Fin n → ZMod p) (hx : M *ᵥ x = 0) : x = 0 := by
    let a : Fin n → ℤ := fun i => (x i).val
    have ha (i) : (a i : ZMod p) = x i := by simp [a]
    have hd : divisible b a p := by
      rw [divisible_iff B _ _ hp.pos]
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have he : (M *ᵥ x) i = 0 := congrFun hx i
      change (↑((A *ᵥ a) i) : ZMod p) = 0
      simpa [M,φ,mulVec,dotProduct,ha] using he
    have hz := h p hp.two_le hle a (fun i => ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (x i).val_lt⟩) hd
    funext i
    rw [← ha,hz]
    simp
  have hi : Function.Injective M.mulVec := fun x y he => sub_eq_zero.mp
    (ker (x-y) (by rw [mulVec_sub,he,sub_self]))
  have hdet := ((isUnit_iff_isUnit_det M).mp (mulVec_injective_iff_isUnit.mp hi)).ne_zero
  intro hd
  apply hdet
  rw [show M = _ from rfl,← RingHom.map_det]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd A.det p).mpr
    (Int.natAbs_dvd_natAbs.mp (by rwa [Int.natAbs_natCast]))

theorem trace_same {A X Y : Square n} (ha : A.det ≠ 0) (h : X * A = A * Y) :
    X.trace = Y.trace := by
  apply mul_left_cancel₀ ha
  calc
    _ = (X * (A * A.adjugate)).trace := by
      rw [mul_adjugate,mul_smul_comm,mul_one,trace_smul,smul_eq_mul]
    _ = ((A.adjugate * A) * Y).trace := by
      rw [← Matrix.mul_assoc,h,trace_mul_comm,← Matrix.mul_assoc]
    _ = _ := by rw [adjugate_mul,smul_mul_assoc,one_mul,trace_smul,smul_eq_mul]

omit [NumberField K] in
theorem change_table {T : Mult n} (h : correctTable b T) (i j : Fin n) :
    Algebra.leftMulMatrix B (b i * b j) * B.toMatrix b = B.toMatrix b * T i j := by
  ext u k
  let f := Algebra.lmul ℤ (𝓞 K) (b i*b j)
  have he := congrArg (fun x => B.repr (f x) u) (B.sum_repr (b k))
  have hh : f (b k) = combination b (fun l => T i j l k) := h i j k
  change B.repr (f (∑ t, B.repr (b k) t • B t)) u = B.repr (f (b k)) u at he
  rw [hh,coordinates] at he
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul] at he
  rw [Algebra.leftMulMatrix_apply,mul_apply,mul_apply]
  simp only [Basis.toMatrix_apply,LinearMap.toMatrix_apply]
  simpa only [f,mulVec,dotProduct,Basis.toMatrix_apply,mul_comm] using he

omit [NumberField K] in
theorem table_gram {T : Mult n} (h : correctTable b T) (ha : (B.toMatrix b).det ≠ 0) :
    gram T = Algebra.traceMatrix ℤ b := by
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,Algebra.trace_eq_matrix_trace B]
  exact (trace_same ha (change_table B b h i j)).symm

theorem discr_identity :
    Algebra.discr ℤ b = (B.toMatrix b).det ^ 2 * NumberField.discr K := by
  have he : vecMul B ((B.toMatrix b).map (algebraMap ℤ (𝓞 K))) = b := by
    funext i
    change (∑ j, B j * algebraMap ℤ (𝓞 K) (B.repr (b i) j)) = _
    conv_rhs => rw [← B.sum_repr (b i)]
    apply Finset.sum_congr rfl
    intro j _
    rw [zsmul_eq_mul,algebraMap_int_eq,mul_comm]
    rfl
  have ht := Algebra.discr_of_matrix_vecMul B (B.toMatrix b)
  rwa [he,NumberField.discr_eq_discr K B] at ht

include B in
theorem table_exact {T : Mult n} (h : correctTable b T)
    (hs : Saturated b (2 + (gram T).det.natAbs)) :
    (gram T).det = NumberField.discr K := by
  let A := B.toMatrix b
  have ha : A.det ≠ 0 := by
    intro he
    exact prime_good B b hs 2 Nat.prime_two (by omega) (by change 2 ∣ A.det.natAbs; simp [he])
  have eq : (gram T).det = A.det ^ 2 * NumberField.discr K := by
    rw [table_gram B b h ha,← Algebra.discr_def]
    exact discr_identity B b
  have hn : (gram T).det ≠ 0 := by rw [eq]; exact mul_ne_zero (pow_ne_zero _ ha) (discr_ne_zero _)
  have hd : A.det.natAbs ∣ (gram T).det.natAbs := by
    rw [eq,Int.natAbs_mul,Int.natAbs_pow,sq]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hu : A.det.natAbs = 1 := by
    by_contra hh
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hh
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (hpd.trans hd)
    exact prime_good B b hs p hp (by omega) hpd
  have h1 : A.det ^ 2 = 1 := by
    have hx := Int.natAbs_sq A.det
    rw [hu] at hx
    exact hx.symm
  rwa [h1,one_mul] at eq

def canonical (B : Basis (Fin n) ℤ (𝓞 K)) : Mult n :=
  fun i j => Algebra.leftMulMatrix B (B i * B j)

omit [NumberField K] in
theorem table_complete : correctTable B (canonical B) := by
  intro i j k
  simp only [canonical,Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
  exact (B.sum_repr _).symm

theorem basis_exists_fin (K : Type) [Field K] [NumberField K] (hD : n = finrank ℚ K) :
    Nonempty (Basis (Fin n) ℤ (𝓞 K)) := by
  let B := RingOfIntegers.basis K
  have he := finrank_eq_card_basis B
  rw [RingOfIntegers.rank,← hD] at he
  exact ⟨B.reindex (Fintype.equivFinOfCardEq he.symm)⟩

/- The witness consists solely of rational lists for candidate basis
elements and integer matrices for multiplication by each pair product. -/
abbrev BasisCode := List Coeff
abbrev Tables := List (List Rows)
abbrev TicketD := BasisCode × Tables
def sourceAt (L : BasisCode) (i : ℕ) := L[i]?.getD []
def basisAt (c : FieldCode) (L : BasisCode) (i : ℕ) := decodeF c (sourceAt L i)
def op (U : Tables) (i j : ℕ) := (U[i]?.getD [])[j]?.getD []
def act (U : Tables) (n : ℕ) : Mult n :=
  fun i j => (of (matrix (op U i.val j.val) n n))ᵀ
def encodeOps (T : Mult n) : Tables :=
  List.ofFn fun i => List.ofFn fun j => encodeMatrix (fun k l => T i j l k)
def traceAt (A : Rows) (n : ℕ) :=
  (List.range n).foldr (fun i a => coord (matrixRow A i) i + a) 0
def traceRows (U : Tables) (n : ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => traceAt (op U i j) n
def delta (U : Tables) (n : ℕ) := (detCode (traceRows U n) n).natAbs
def linear (c : FieldCode) (L : BasisCode) (n : ℕ) (a : List ℤ) :=
  (List.range n).foldr (fun i y => addF (mulF (intF (coord a i)) (basisAt c L i)) y) (intF 0)
def tripleTest (c : FieldCode) (L : BasisCode) (U : Tables) (n i j k : ℕ) :=
  equalF c (mulF (mulF (basisAt c L i) (basisAt c L j)) (basisAt c L k))
    (linear c L n (matrixRow (op U i j) k))
def allN (n : ℕ) (p : ℕ → Bool) := !((List.range n).any fun i => !(p i))
def tableTest (c : FieldCode) (L : BasisCode) (U : Tables) (n : ℕ) :=
  allN n fun i => allN n fun j => allN n (tripleTest c L U n i j)
def divides (c : FieldCode) (L : BasisCode) (n p : ℕ) (a : List ℤ) :=
  integral c (mulF (linear c L n a) (invF c (natF p)))
def smallRow (n p : ℕ) (a : List ℤ) :=
  allN n fun i => !negative (coord a i) && negative (coord a i + -(Int.ofNat p))
def zeroRow (n : ℕ) (a : List ℤ) := allN n fun i => same (coord a i) 0
def badRow (c : FieldCode) (L : BasisCode) (n p : ℕ) (a : List ℤ) :=
  smallRow n p a && divides c L n p a && !(zeroRow n a)
def saturated (c : FieldCode) (L : BasisCode) (n q : ℕ) :=
  allN (q+1) fun p => below p 2 || !((rows p n).any (badRow c L n p))
def verifyD (c : FieldCode) (W : TicketD) :=
  let n := R31Walk57.dim c
  (allN n fun i => integral c (basisAt c W.1 i)) && tableTest c W.1 W.2 n &&
    saturated c W.1 n (2+delta W.2 n)

theorem prog : Prog delta ∧ Prog verifyD := by
  obtain ⟨hi,ha,_,hm,hv,he,hd⟩ := arithmetic_prog
  have : Prog R31Walk57.dim := R31Walk57.jobs_prog.1
  have : Prog coord := by unfold coord; code_proof
  have : Prog matrixRow := by unfold matrixRow; code_proof
  have : Prog sourceAt := by unfold sourceAt; code_proof
  have : Prog basisAt := by unfold basisAt; code_proof
  have : Prog op := by unfold op; code_proof
  have : Prog traceAt := by unfold traceAt; code_proof
  have : Prog traceRows := by unfold traceRows; code_proof
  have : Prog detCode := det_prog
  have hg : Prog delta := by unfold delta; code_proof
  have : Prog linear := by unfold linear; code_proof
  have : Prog tripleTest := by unfold tripleTest; code_proof
  have : Prog tableTest := by unfold tableTest allN; code_proof
  have : Prog natF := local_prog.1
  have : Prog integral := integral_prog
  have : Prog divides := by unfold divides; code_proof
  have : Prog smallRow := by unfold smallRow allN; code_proof
  have : Prog zeroRow := by unfold zeroRow allN; code_proof
  have : Prog badRow := by unfold badRow; code_proof
  have : Prog digits := by unfold digits; code_proof
  have : Prog rows := by unfold rows; code_proof
  have : Prog saturated := by unfold saturated allN; code_proof
  have ht : Prog verifyD := by unfold verifyD allN; dsimp only; code_proof
  exact ⟨hg,ht⟩

theorem read_ops (T : Mult n) : act (encodeOps T) n = T := by
  funext i j
  ext k l
  simp [act,op,encodeOps,matrix_io]

theorem trace_eq (U : Tables) (i j : Fin n) :
    traceAt (op U i.val j.val) n = (act U n i j).trace := by
  let f := fun t => coord (matrixRow (op U i.val j.val) t) t
  have he : (List.range n).foldr (fun t a => f t + a) 0 = ((List.range n).map f).sum := by
    generalize List.range n = l
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (f a + ·) ih
  unfold traceAt
  rw [he,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,← Fin.sum_univ_eq_sum_range]
  rfl

theorem delta_eq (U : Tables) (n : ℕ) : delta U n = (gram (act U n)).det.natAbs := by
  rw [delta,det_spec]
  have he : of (matrix (traceRows U n) n n) = gram (act U n) := by
    ext i j
    simpa [matrix,matrixRow,traceRows,gram,i.isLt,j.isLt] using trace_eq U i j
  rw [he]

variable {σ : K →+* ℂ} {α : K} {c : FieldCode} {z : ℂ} {L : BasisCode}

theorem allN_iff (p : ℕ → Bool) : allN n p = true ↔ ∀ i : Fin n, p i.val = true := by
  simp only [allN,Bool.not_eq_true']
  constructor
  · intro h i
    by_contra he
    exact Bool.eq_false_iff.mp h (List.any_eq_true.mpr ⟨i.val,List.mem_range.mpr i.isLt,
      by simp [he]⟩)
  · intro h
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨i,hi,hb⟩ := List.any_eq_true.mp he
    rw [h ⟨i,List.mem_range.mp hi⟩] at hb
    contradiction

def Written (σ : K →+* ℂ) (z : ℂ) (c : FieldCode) (L : BasisCode) (b : Fin n → 𝓞 K) :=
  ∀ i, Reads z (basisAt c L i.val) (σ (b i : K))

omit [NumberField K] in
theorem linear_read (hc : Isolates c z) (h : Written σ z c L b) (a : List ℤ) :
    Reads z (linear c L n a) (σ (combination b (fun i => coord a i.val) : K)) := by
  let f := fun i => mulF (intF (coord a i)) (basisAt c L i)
  let v := fun i => ((coord a i : ℤ) : ℂ) * (sourceAt L i).eval z
  have hv (i : Fin n) : (sourceAt L i.val).eval z = σ (b i : K) := by
    exact fr_unique (decodeF_spec hc _) (h i)
  have hh (s : List ℕ) (hs : ∀ i ∈ s, i < n) :
      Reads z (s.foldr (fun i y => addF (f i) y) (intF 0)) (s.map v).sum := by
    induction s with
    | nil => simpa using readInt (z := z) 0
    | cons i s ih =>
      have hi : i < n := hs i List.mem_cons_self
      rw [List.map_cons,List.sum_cons,show v i = (coord a i : ℂ) * (sourceAt L i).eval z from rfl,
        show (sourceAt L i).eval z = _ from hv ⟨i,hi⟩]
      exact readAdd (readMul (readInt _) (h ⟨i,hi⟩))
        (ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)))
  have he := hh (List.range n) (fun _ h => List.mem_range.mp h)
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,← Fin.sum_univ_eq_sum_range] at he
  have eq : (∑ i : Fin n, v i.val) = σ (combination b (fun i => coord a i.val) : K) := by
    change _ = (σ.comp (algebraMap (𝓞 K) K)) (∑ i, coord a i.val • b i)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold v
    rw [hv,zsmul_eq_mul,map_mul,map_intCast]
    rfl
  rwa [eq] at he

omit [NumberField K] in
theorem tests (hc : Isolates c z) (h : Written σ z c L b) (U : Tables) :
    tableTest c L U n = true ↔ correctTable b (act U n) := by
  simp only [tableTest,allN_iff,correctTable]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro k
  rw [tripleTest,equalF_spec hc (readMul (readMul (h i) (h j)) (h k))
    (linear_read b hc h _),← map_mul,← map_mul,σ.injective.eq_iff]
  have hinj : Function.Injective (fun t : 𝓞 K => (t : K)) := fun _ _ he => Subtype.ext he
  exact (show ((↑(b i * b j * b k) : K) = ↑(∑ l, act U n i j l k • b l)) ↔
    b i * b j * b k = ∑ l, act U n i j l k • b l from hinj.eq_iff)

theorem divides_iff (hc : Isolates c z) (h : Written σ z c L b) (p : ℕ) (a : List ℤ) :
    divides c L n p a = true ↔ divisible b (fun i => coord a i.val) p := by
  rw [divides,divisible]
  apply integral_spec hc
  rw [map_div₀,div_eq_mul_inv]
  exact readMul (linear_read b hc h a) (readInv hc (nat_read z σ p))

theorem small_iff (p : ℕ) (a : List ℤ) :
    smallRow n p a = true ↔ ∀ i : Fin n, 0 ≤ coord a i.val ∧ coord a i.val < p := by
  rw [smallRow,allN_iff]
  apply forall_congr'
  intro i
  simp [negative,← sub_eq_add_neg]

theorem zero_iff (a : List ℤ) :
    zeroRow n a = true ↔ (fun i : Fin n => coord a i.val) = 0 := by
  rw [zeroRow,allN_iff,funext_iff]
  simp [same]

theorem saturated_spec (hc : Isolates c z) (h : Written σ z c L b) (q : ℕ) :
    saturated c L n q = true ↔ Saturated b q := by
  have eq (p : ℕ) (a : List ℤ) :
      badRow c L n p a = true ↔
      ((∀ i : Fin n, 0 ≤ coord a i.val ∧ coord a i.val < p) ∧
      divisible b (fun i => coord a i.val) p) ∧ (fun i : Fin n => coord a i.val) ≠ 0 := by
    rw [badRow,Bool.and_eq_true,Bool.and_eq_true,small_iff,divides_iff b hc h,
      Bool.not_eq_true',Bool.eq_false_iff,ne_eq,zero_iff]
  rw [saturated,allN_iff]
  constructor
  · intro hs p hp hq a ha hd
    have hh := hs ⟨p,Nat.lt_succ_of_le hq⟩
    simp only [below,decide_eq_false (show ¬p < 2 from not_lt.mpr hp),Bool.false_or,
      Bool.not_eq_true'] at hh
    by_contra hn
    apply Bool.eq_false_iff.mp hh
    refine List.any_eq_true.mpr ⟨List.ofFn a,?_,?_⟩
    · have hmem := rows_mem p (List.ofFn a) (by
        intro u hu
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
        have h := ha i
        omega)
      simpa only [List.length_ofFn] using hmem
    · have he : (fun i : Fin n => coord (List.ofFn a) i.val) = a := by
        funext i; simp [coord]
      rw [eq,he]
      exact ⟨⟨by simpa [coord] using ha,hd⟩,hn⟩
  · intro hs i
    rw [Bool.or_eq_true]
    by_cases h2 : i.val < 2
    · exact .inl (decide_eq_true h2)
    right
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro hm
    obtain ⟨a,_,he⟩ := List.any_eq_true.mp hm
    obtain ⟨⟨ha,hd⟩,hn⟩ := (eq _ _).mp he
    exact hn (hs i.val (le_of_not_gt h2) (Nat.le_of_lt_succ i.isLt) _ ha hd)

theorem valid_basis (hc : Isolates c z) (hs : σ α = z) (L : BasisCode) :
    (allN n fun i => integral c (basisAt c L i)) = true ↔
      ∃ b : Fin n → 𝓞 K, Written σ z c L b := by
  rw [allN_iff]
  constructor
  · intro h
    have hv (i : Fin n) :
        Reads z (basisAt c L i.val) (σ ((sourceAt L i.val).eval α)) := by
      rw [map_scalar hs]
      exact decodeF_spec hc _
    exact ⟨fun i => ⟨_,(integral_spec hc (hv i)).mp (h i)⟩,hv⟩
  · rintro ⟨b,h⟩ i
    exact (integral_spec hc (h i)).mpr (b i).property

theorem sound (hc : Isolates c z) (hs : σ α = z) (hD : R31Walk57.dim c = finrank ℚ K)
    {W : TicketD} (h : verifyD c W = true) :
    delta W.2 (R31Walk57.dim c) = (NumberField.discr K).natAbs := by
  simp only [verifyD,Bool.and_eq_true] at h
  obtain ⟨⟨hl,ht⟩,hsat⟩ := h
  obtain ⟨b,hb⟩ := (valid_basis hc hs W.1).mp hl
  obtain ⟨B⟩ := basis_exists_fin K hD
  have h1 := (tests b hc hb W.2).mp ht
  have h2 := (saturated_spec b hc hb _).mp hsat
  rw [delta_eq] at h2 ⊢
  rw [table_exact B b h1 h2]

open IntermediateField R31Walk57

theorem complete (hc : Isolates c z) : ∃ W, verifyD c W = true := by
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := (acceptedField hc).2
  let _ : NumberField ℚ⟮z⟯ := NumberField.mk
  let σ := R31Relations57.place z
  have hs : σ (AdjoinSimple.gen ℚ z) = z := rfl
  have hD : dim c = finrank ℚ ℚ⟮z⟯ := by
    rw [dim,(field_interface hc).2.2,Nat.add_sub_cancel]
  obtain ⟨B⟩ := basis_exists_fin ℚ⟮z⟯ hD
  have hex (i : Fin (dim c)) : ∃ l : Coeff, l.eval z = σ (B i : ℚ⟮z⟯) := by
    obtain ⟨a,ha⟩ := writeFr ℚ⟮z⟯ (AdjoinSimple.gen ℚ z) (field_interface hc).1.2
      (x := σ (B i : ℚ⟮z⟯)) (B i : ℚ⟮z⟯).property
    exact ⟨_,(emit_spec hc ha).1⟩
  choose l hl using hex
  let L := List.ofFn l
  have hw : Written σ z c L B := by
    intro i
    rw [← hl i]
    simpa [basisAt,sourceAt,L] using decodeF_spec hc (l i)
  refine ⟨(L,encodeOps (canonical B)),?_⟩
  simp only [verifyD,Bool.and_eq_true]
  refine ⟨⟨(valid_basis hc hs _).mpr ⟨B,hw⟩,(tests _ hc hw _).mpr ?_⟩,
    (saturated_spec _ hc hw _).mpr (basis_clean B _)⟩
  rw [read_ops]
  exact table_complete B

def decodeD (m : ℕ) := (Encodable.decode (α := TicketD) m).getD ([],[])
def trialD (c : FieldCode) (m : ℕ) := verifyD c (decodeD m)
def search (c : FieldCode) := Nat.rfind fun m => Part.some (trialD c m)
def resultD (c : FieldCode) (m : ℕ) := delta (decodeD m).2 (dim c)
def discriminant (c : FieldCode) : Part ℕ := Part.map (resultD c) (search c)

theorem disc_partrec : Partrec discriminant := by
  have hd : Computable decodeD := Computable.option_getD Computable.decode (Computable.const ([],[]))
  have : Prog decodeD := fromComp hd
  have : Prog dim := jobs_prog.1
  obtain ⟨hp,hv⟩ := prog
  have ht : Computable₂ trialD := by apply toComp₂; unfold trialD; code_proof
  have hr : Computable₂ resultD := by apply toComp₂; unfold resultD; code_proof
  exact (Partrec.rfind ht.partrec₂).map hr

theorem disc_spec (hc : Isolates c z) (hs : σ α = z) (hD : dim c = finrank ℚ K) :
    (NumberField.discr K).natAbs ∈ discriminant c := by
  have hex : ∃ m, trialD c m = true := by
    obtain ⟨W,hW⟩ := complete hc
    exact ⟨Encodable.encode W,by rwa [trialD,decodeD,Encodable.encodek,Option.getD_some]⟩
  have hmin := Nat.find_spec hex
  have hq : Nat.find hex ∈ search c := Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr hmin.symm,
    fun hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hex hm)).symm⟩
  rw [← sound hc hs hD (W := decodeD (Nat.find hex)) hmin]
  exact Part.mem_map _ hq

open Polynomial R31Roots57 R31Effective R31Successors57 R31Expand56.Ready Row31.Ladder

/- No arithmetic oracle in this interface. An observation is either the
empty requirement or one hit at its original time m. -/
def GeometryOnly (enc : Geometry) (a : State) (hit : Option ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → K[X]) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Scene σ α z c o ambient V ∧ Local σ z c o ambient V v a.1 a.2 p b G g ∧
    (∀ m ∈ hit, small (target v V a.2) a.1 p b m) ∧
    (alone a.1.2.1 = false → Geometric enc σ z V v a.1 a.2 p b g)

def AlongGeometry (f : Solver) (enc : Geometry) :=
  ∀ t, Path f enc discriminant t → ∀ a ∈ openState (install (payload t)),
    ∀ hit, Realized a hit → GeometryOnly enc a hit

variable {f : Solver} {enc : Geometry}

theorem supplied (h : AlongGeometry f enc) : Along f enc discriminant := by
  intro t ht a ha hit hr
  obtain ⟨K,hK,hN,σ,α,z,c,o,n,ambient,V,v,p,b,G,r,g,hs,hx,hh,hg⟩ := h t ht a ha hit hr
  refine ⟨K,hK,hN,σ,α,z,c,o,n,ambient,V,v,p,b,G,r,g,hs,hx,hh,fun hn => ⟨?_,hg hn⟩⟩
  rw [hx.1]
  exact disc_spec hs.1 hs.2.1 (scene_dim hs)

theorem cutoff_with_geometry (hf : Partrec f) (hs : Positive f)
    (he : Partrec enc) (h : AlongGeometry f enc) :
    ∃ B : Datum → ℕ, Computable B ∧
      (∀ d, B d ∈ PFun.fix (walkStep (prepared (runOnce f enc discriminant))) (beginWork first d)) ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false :=
  cutoff_on_paths hf hs he disc_partrec (supplied h)

end R31Disc57
