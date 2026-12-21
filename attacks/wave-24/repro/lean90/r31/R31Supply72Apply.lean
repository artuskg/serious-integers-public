import R31Supply72
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Supply72.Apply
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 hiding Frame
open R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69
open R31Repair67 (Sq)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
open R31Model69 (Strict scalar column poly)
open R31Seven70
open R31Incidence71 (Frame LocalData LocalRatio Jet Ray Supply Denom)
variable {K F A k : Type} [Field K] [Field F] [CommRing A] [Field k]
open R31Histories70 (PrimeHere Parameters Crosses)
open R31Model69 (DerivAt)
open scoped Pointwise ENat
variable {B U : Type} [CommRing B] [CommRing U] {d n l : ℕ} {q : Request} {α : K}
variable {σ : K →+* ℂ} {H : Rows K q} {G : ℕ → Laurent α q} {t : Laurent α q →+* F}
  {j : ℕ} {p i₀ : Fin n}

/- The only local geometric input in this reduction is the old biprojective
ChartTest. The prescribed map is recorded by a row of products, for example
the tensor of H with a tuple for the further modification. -/
def Carries (H : Rows K q) (n : ℕ) (G : ℕ → Laurent α q) : Prop :=
  ∀ i < n, G i ≠ 0 → ∃ m ∈ H, Ideal.Quotient.mk (rel α q) m ≠ 0 ∧
    ∀ a ∈ H, ∃ k < n, G k * Ideal.Quotient.mk (rel α q) m =
      G i * Ideal.Quotient.mk (rel α q) a

def Graph (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∃ (n : ℕ) (G : ℕ → Laurent α q) (i₀ : Fin n), IsUnit (G i₀.val) ∧ Carries H n G ∧
    ∃ (F : Type) (_ : Field F) (t : Laurent α q →+* F), Function.Injective t ∧
      ∀ (i : Fin n) (j : ℕ), j < dimQ q+1 → G i.val ≠ 0 → column α q j ≠ 0 →
        R31Histories70.ChartTest t n G (i.val,j)

theorem tensorCarries (α : K) (q : Request) (H L : Rows K q) :
    let B := (tensorRows q H L).map (Ideal.Quotient.mk (rel α q))
    Carries H B.length (fun i => B[i]?.getD 0) := by
  intro B i hi nzi
  have mem : B[i]?.getD 0 ∈ B := by
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨x,hx,ex⟩ := List.mem_map.mp mem
  obtain ⟨m,hm,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  rw [map_mul] at ex
  refine ⟨m,hm,left_ne_zero_of_mul (ex.trans_ne nzi),?_⟩
  intro a ha
  have mem' : Ideal.Quotient.mk (rel α q) (a*l) ∈ B :=
    List.mem_map_of_mem (List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hl⟩)
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp mem'
  refine ⟨k.val,k.isLt,?_⟩
  dsimp only
  rw [List.getElem?_eq_getElem k.isLt,Option.getD_some,← ex]
  change B.get k * _ = _
  rw [hk,map_mul]
  ring

/- No interpretation of the homogenized graph as a torus-only test. -/
theorem supports [Algebra K A] (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (v : Pivot) (c : ℕ → A) (P : Ideal A) [P.IsPrime] :
    R31Histories70.support α q v c P ↔ supp α q c P := by
  let e : RingP K →+* A := eval₂Hom (algebraMap K A) (fun i => c (i % (dimQ q+1)))
  have test (w : Pivot) : e (readP α (boundary q w)) ∈ P ↔
      R31Histories70.support α q w c P := true_support hc w (P.comap e) inferInstance
  have ex (i : ℕ) (hi : i < dimQ q+1) :
      e (X (slot q (v.1,i))) = e (X (slot q (0,i))) := by simp [e,slot,Nat.mod_eq_of_lt hi]
  rw [← test v,supp,← test (0,0)]
  suffices h : e (readP α (boundary q v)) = e (readP α (boundary q (0,0))) by rw [h]
  rw [boundary,boundary,read_mul hc,read_mul hc,map_mul,map_mul]
  congr 1
  · rw [R31Histories70.rowProduct hc,R31Histories70.rowProduct hc]
    exact congrArg List.prod (List.map_congr_left fun i hi => ex i (List.mem_range.mp hi))
  simp only [graphHom,R31Atlas59.readP,List.map_map,Function.comp_def,word_eval,
    map_list_sum,map_mul,map_list_prod]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  apply congrArg (_ * ·)
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  apply ex
  rcases List.mem_append.mp hi with h|h
  · rw [(List.mem_replicate.mp h).2];exact Nat.succ_pos _
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  exact Nat.succ_lt_succ ((fit z hz).1 k hk)

theorem replaceSupport [Algebra K A] (hc : Isolates (fieldQ q) (σ α))
    (fit : Fits (dimQ q) (graphP q)) (v : Pivot) (c : ℕ → A)
    (cr : Crosses K (dimQ q) (R31Histories70.support α q v c)) :
    Crosses K (dimQ q) (supp α q c) := by
  refine ⟨cr.1,?_⟩
  intro k fld s onto
  obtain ⟨x,I,par,mark,law⟩ := cr.2 k s onto
  exact ⟨x,I,par,mark,fun P hp le => (supports hc fit v c P).symm.trans (law P le)⟩

/- An auxiliary algebra with denominators nonzero at s. This lets us handle
any Laurent section without introducing an artificial inverse variable. -/
def Rat (s : B →+* k) (S : Subring B) (ι : B →+* F) : Subring F where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, s b ≠ 0 ∧ x * ι b = ι a}
  one_mem' := ⟨1,S.one_mem,1,S.one_mem,by simp,by simp⟩
  zero_mem' := ⟨0,S.zero_mem,1,S.one_mem,by simp,by simp⟩
  neg_mem' := by
    rintro x ⟨a,ha,b,hb,nb,e⟩
    exact ⟨-a,S.neg_mem ha,b,hb,nb,by rw [neg_mul,e,map_neg]⟩
  add_mem' := by
    rintro x y ⟨a,ha,b,hb,nb,e⟩ ⟨c,hc,d,hd,nd,f⟩
    refine ⟨a*d+c*b,S.add_mem (S.mul_mem ha hd) (S.mul_mem hc hb),b*d,S.mul_mem hb hd,
      by rw [map_mul];exact mul_ne_zero nb nd,?_⟩
    rw [map_mul,map_add,map_mul,map_mul,← e,← f]
    ring
  mul_mem' := by
    rintro x y ⟨a,ha,b,hb,nb,e⟩ ⟨c,hc,d,hd,nd,f⟩
    exact ⟨a*c,S.mul_mem ha hc,b*d,S.mul_mem hb hd,by rw [map_mul];exact mul_ne_zero nb nd,
      by rw [map_mul,mul_mul_mul_comm,e,f,map_mul]⟩

theorem reduceRat {s : B →+* k} {S : Subring B} {ι : B →+* F}
    (ii : Function.Injective ι) {x : B} (h : ι x ∈ Rat s S ι) : LocalRatio s S x := by
  obtain ⟨a,ha,b,hb,nb,e⟩ := h
  rw [← map_mul] at e
  exact ⟨b,hb,nb,(ii e).symm ▸ ha⟩

theorem variableValue (i : Fin (dimQ q)) :
    Ideal.Quotient.mk (rel α q) (X i.castSucc) = column α q (i.val+1) := by
  simp [R31Model69.column,coordP,trim]
  rfl

theorem torus [Algebra K B] (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ι : B →+* F) (ii : Function.Injective ι) (co : ∀ a, ι (algebraMap K B a) = t (scalar α q a))
    (b : ℕ → B) (cb : ∀ i < dimQ q+1, ι (b i) = cols t j i)
    (s : B →+* k) (S : Subring B) (sc : ∀ a : K, algebraMap K B a ∈ S)
    (cm : ∀ i < dimQ q+1, b i ∈ S) (ns : ∀ i < dimQ q+1, s (b i) ≠ 0) :
    ∀ x, t x ∈ Rat s S ι := by
  have ratio (i m : ℕ) (hi : i < dimQ q+1) (hm : m < dimQ q+1)
      (x : Laurent α q) (e : x * column α q m = column α q i) : t x ∈ Rat s S ι := by
    refine ⟨_,cm i hi,_,cm m hm,ns m hm,?_⟩
    rw [cb m hm,cb i hi,cols,cols,← mul_div_assoc,← map_mul,e]
  let π := Ideal.Quotient.mk (rel α q)
  have xy (i : Fin (dimQ q)) : t (π (X i.castSucc)) ∈ Rat s S ι := by
    rw [show π (X i.castSucc) = column α q (i.val+1) from variableValue i]
    apply ratio (i.val+1) 0 (by omega) (Nat.succ_pos _)
    rw [R31Resolve71.columnZero,mul_one]
  have inv (i : Fin (dimQ q)) : ∃ a ∈ Rat s S ι, a * t (π (X i.castSucc)) = 1 := by
    have hb := ns (i.val+1) (by omega)
    have ne : t (column α q (i.val+1)) ≠ 0 := by
      intro z
      have h := cb _ (show i.val+1 < dimQ q+1 by omega)
      rw [cols,z,zero_div] at h
      exact hb (by rw [ii (h.trans (map_zero ι).symm),map_zero])
    refine ⟨(t (column α q (i.val+1)))⁻¹,⟨_,cm 0 (Nat.succ_pos _),_,cm _ (Nat.succ_lt_succ i.isLt),hb,?_⟩,?_⟩
    · rw [cb 0 (Nat.succ_pos _),cb _ (Nat.succ_lt_succ i.isLt),cols,cols,R31Resolve71.columnZero,map_one]
      rw [← mul_div_assoc,inv_mul_cancel₀ ne]
    rw [show π (X i.castSucc) = column α q (i.val+1) from variableValue i]
    exact inv_mul_cancel₀ ne
  have last : t (π (X (Fin.last (dimQ q)))) ∈ Rat s S ι := by
    choose a ha ea using inv
    let P := ∏ i : Fin (dimQ q), t (π (X i.castSucc))
    have e : P * t (π (X (Fin.last (dimQ q)))) = 1 := by
      have h := R31Dim62.laurent _ Ideal.Quotient.mk_surjective (R31Seven70.torusPresentation hc hd)
      have h' := congrArg t h.1
      simpa [P,R31Dim62.firstMap,R31Dim62.den,π,map_prod] using h'
    have y : (∏ i, a i) * P = 1 := by
      rw [show P = ∏ i : Fin (dimQ q), t (π (X i.castSucc)) from rfl,← Finset.prod_mul_distrib]
      simp [ea]
    have id : t (π (X (Fin.last (dimQ q)))) = ∏ i, a i := by
      calc
        _ = (∏ i, a i) * P * t (π (X (Fin.last (dimQ q)))) := by rw [y,one_mul]
        _ = _ := by rw [mul_assoc,e,mul_one]
    rw [id]
    exact (Rat s S ι).prod_mem fun i _ => ha i
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change t (π p) ∈ _
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨_,sc a,1,S.one_mem,by simp,by rw [map_one,mul_one,co];rfl⟩
  | add a b ha hb => rw [map_add,map_add];exact (Rat s S ι).add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul,map_mul]
    apply (Rat s S ι).mul_mem ha
    exact Fin.lastCases last xy i
theorem columnUnit (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (j : ℕ) (hj : j < 4) : IsUnit (column α q j) := by
  let π := (Ideal.Quotient.mk (rel α q)).comp (trim K (dimQ q+1))
  have z : π (readP α (torusEq q)) = 0 := by
    rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
    change inc (trim K (dimQ q+1) (readP α (torusEq q))) ∈ ideal α [torusEq q]
    have eq : inc (trim K (dimQ q+1) (readP α (torusEq q))) = readP α (torusEq q) := by
      rw [torus_read hc,hd]
      norm_num [inc,trim,productX,show List.range 3 = [0,1,2] by decide]
    rw [eq]
    exact gen α List.mem_cons_self
  rw [torus_read hc,show productX K (dimQ q) = productX K 3 from congrArg (productX K) hd,
    map_sub,map_mul,map_one,sub_eq_zero] at z
  have h := IsUnit.of_mul_eq_one _ z
  rw [productX,show List.range 3 = [0,1,2] by decide] at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_mul,
    IsUnit.mul_iff] at h
  change IsUnit (π (coordP K j))
  interval_cases j
  · simp [coordP]
  · exact h.1
  · exact h.2.1
  exact h.2.2.1


/-- Add the distinguished boundary section and copies of every original
section times the fourth powers of each of the four projective columns. -/
abbrev Slots (n : ℕ) := Fin (n*4+1)
def idx (i : Fin n) (j : Fin 4) : Slots n := (finProdFinEquiv (i,j)).succ
def owner (i₀ : Fin n) : Slots n → Fin n :=
  Fin.cases i₀ (fun k => (finProdFinEquiv.symm k).1)
def weight (c : ℕ → A) : Slots n → A :=
  Fin.cases (c 0*c 1*c 2*c 3) (fun k => c (finProdFinEquiv.symm k).2.val ^ 4)
def wide (i₀ : Fin n) (G : ℕ → Laurent α q) (p : Slots n) :=
  G (owner i₀ p).val * weight (column α q) p

theorem indexed (i₀ i : Fin n) (j : Fin 4) (G : ℕ → Laurent α q) :
    wide i₀ G (idx i j) = G i.val * column α q j.val ^ 4 := by
  simp only [wide,weight,owner,idx,Fin.cases_succ,Equiv.symm_apply_apply]

theorem initial (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) (un : IsUnit (G i₀.val)) :
    IsUnit (wide i₀ G 0) := by
  change IsUnit (G i₀.val * (column α q 0 * column α q 1 * column α q 2 * column α q 3))
  exact un.mul ((((columnUnit hc hd 0 (by decide)).mul (columnUnit hc hd 1 (by decide))).mul
    (columnUnit hc hd 2 (by decide))).mul (columnUnit hc hd 3 (by decide)))

theorem weightMem {c : ℕ → A} {S : Subring A} (h : ∀ i < 4, c i ∈ S)
    (v : Slots n) : weight c v ∈ S := by
  refine Fin.cases ?_ (fun k => ?_) v
  · exact S.mul_mem (S.mul_mem (S.mul_mem (h 0 (by decide)) (h 1 (by decide)))
      (h 2 (by decide))) (h 3 (by decide))
  exact S.pow_mem (h _ (finProdFinEquiv.symm k).2.isLt) 4

theorem weightEq (hd : dimQ q = 3) (ι : B →+* F)
    {b : ℕ → B} (cb : ∀ l < dimQ q+1, ι (b l) = cols t j l)
    (nj : t (column α q j) ≠ 0) (v : Slots n) :
    ι (weight b v) * t (column α q j) ^ 4 = t (weight (column α q) v) := by
  have e (i) (hi : i < 4) : ι (b i) * t (column α q j) = t (column α q i) := by
    rw [cb i (by omega),cols,div_mul_cancel₀ _ nj]
  refine Fin.cases ?_ (fun k => ?_) v
  · change ι (b 0*b 1*b 2*b 3) * _ = t (column α q 0 * column α q 1 * column α q 2 * column α q 3)
    simp only [map_mul]
    rw [← e 0 (by decide),← e 1 (by decide),← e 2 (by decide),← e 3 (by decide)]
    ring
  let a := (finProdFinEquiv.symm k).2
  change ι (b a.val ^ 4) * _ = t (column α q a.val ^ 4)
  rw [map_pow,map_pow,← mul_pow,e _ a.isLt]

theorem weightRatio (hd : dimQ q = 3) (nj : t (column α q j) ≠ 0)
    (p : Slots n) (ng : t (G (owner i₀ p).val) ≠ 0) {r : Fin 4} (hr : r.val = j) :
    t (wide i₀ G p) / t (wide i₀ G (idx (owner i₀ p) r)) = weight (cols t j) p := by
  rw [indexed,hr,map_mul,map_pow,div_eq_iff (mul_ne_zero ng (pow_ne_zero 4 nj))]
  have e := weightEq (n := n) hd (RingHom.id F) (b := cols t j) (fun _ _ => rfl) nj p
  change weight (cols t j) p * t (column α q j) ^ 4 = t (weight (column α q) p) at e
  rw [wide,map_mul,← e,mul_left_comm]

section Generated
variable {W : Slots n → B} {b : ℕ → B} {ι : B →+* F}
  {r : Fin 4} {h : Small K (dimQ q+1)} {V : Small K (dimQ q+1) → B}

def OriginalRow (t : Laurent α q →+* F) (G : ℕ → Laurent α q) (p i : Fin n) :=
  t (G i.val) / t (G p.val)

theorem pivotCoordinates (hd : dimQ q = 3) (ii : Function.Injective ι)
    (cb : ∀ l < dimQ q+1, ι (b l) = cols t r.val l)
    (ng : t (G p.val) ≠ 0) (nj : t (column α q r.val) ≠ 0)
    (ew : ∀ v, ι (W v) * t (wide i₀ G (idx p r)) = t (wide i₀ G v)) :
    (∀ i, ι (W (idx i r)) = OriginalRow t G p i) ∧
    ∀ v, W v = W (idx (owner i₀ v) r) * weight b v := by
  have orig (i) : ι (W (idx i r)) * t (G p.val) = t (G i.val) := by
    have e := ew (idx i r)
    rw [indexed,indexed,map_mul,map_mul,map_pow,← mul_assoc] at e
    exact mul_right_cancel₀ (pow_ne_zero 4 nj) e
  refine ⟨fun i => (eq_div_iff ng).mpr (orig i),?_⟩
  intro v
  apply ii
  have n := mul_ne_zero ng (pow_ne_zero 4 nj)
  apply mul_right_cancel₀ n
  have e := ew v
  rw [indexed,map_mul,map_pow] at e
  rw [e,map_mul,mul_mul_mul_comm,orig,weightEq hd ι cb nj]
  exact map_mul t _ _

theorem prescribed (it : Function.Injective t) (carry : Carries H n G)
    (ii : Function.Injective ι) (orig : ∀ i, ι (W (idx i r)) = OriginalRow t G p i)
    (ev : ∀ g ∈ H, ι (V g) = rows t h g) (ng : G p.val ≠ 0)
    (nh : Ideal.Quotient.mk (rel α q) h ≠ 0) (hh : h ∈ H) :
    ∀ a ∈ H, ∃ i k, IsUnit (W (idx k r)) ∧ V a * W (idx k r) = W (idx i r) := by
  obtain ⟨m,mm,nm,law⟩ := carry p.val p.isLt ng
  have nz := (map_ne_zero_iff t it).mpr ng
  have mr := (map_ne_zero_iff t it).mpr nm
  have hr := (map_ne_zero_iff t it).mpr nh
  let π := Ideal.Quotient.mk (rel α q)
  have ratio (a) (ha : a ∈ H) : ∃ i : Fin n, ι (W (idx i r)) = t (π a) / t (π m) := by
    obtain ⟨i,hi,eq⟩ := law a ha
    refine ⟨⟨i,hi⟩,?_⟩
    rw [orig,OriginalRow,div_eq_div_iff nz mr,mul_comm (t (π a)),← map_mul,← map_mul]
    exact congrArg t eq
  obtain ⟨k,hk⟩ := ratio h hh
  intro a ha
  obtain ⟨i,hi⟩ := ratio a ha
  refine ⟨i,k,?_,ii ?_⟩
  · apply IsUnit.of_mul_eq_one _ (show W (idx k r) * V m = 1 from ii ?_)
    rw [map_mul,hk,ev _ mm,rows,map_one]
    change t (π h) / t (π m) * (t (π m) / t (π h)) = 1
    have h1 : t (π h) ≠ 0 := hr
    have h2 : t (π m) ≠ 0 := mr
    field_simp
  rw [map_mul,hk,hi,ev _ ha,rows]
  change t (π a) / t (π h) * (t (π h) / t (π m)) = _
  have h1 : t (π h) ≠ 0 := hr
  have h2 : t (π m) ≠ 0 := mr
  field_simp
end Generated

/-- A local ratio on the torus follows directly from the column algebra
and the distinguished unit. The base vanishing is detected by the product. -/
theorem regularWide [Algebra K B] (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (unit : IsUnit (G i₀.val)) (ι : B →+* F) (ii : Function.Injective ι)
    (sc : ∀ a, ι (algebraMap K B a) = t (scalar α q a))
    (b : ℕ → B) (cb : ∀ i < dimQ q+1, ι (b i) = cols t j i)
    (W : Slots n → B) (w : Slots n) (nw : t (wide i₀ G w) ≠ 0)
    (ew : ∀ v, ι (W v) * t (wide i₀ G w) = t (wide i₀ G v))
    (edge : ∃ x, W 0 = x * (b 0*b 1*b 2*b 3))
    (T : List B) (extra : ∀ a ∈ T, ∃ i l, IsUnit (W l) ∧ a * W l = W i) :
    Regular K 0 W b (dimQ q+1) T := by
  intro k fld s
  have all (live : s (W 0) ≠ 0) (i) (hi : i < dimQ q+1) : s (b i) ≠ 0 := by
    obtain ⟨x,e⟩ := edge
    rw [e,map_mul,map_mul,map_mul,map_mul] at live
    have nz := right_ne_zero_of_mul live
    have h : i < 4 := by omega
    interval_cases i
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul nz))
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul nz))
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul nz)
    exact right_ne_zero_of_mul nz
  have ratios (S : Subring B) (base : ∀ a : K, algebraMap K B a ∈ S)
      (colsIn : ∀ i < dimQ q+1, b i ∈ S) (ns : ∀ i < dimQ q+1, s (b i) ≠ 0) :
      s (W 0) ≠ 0 ∧ ∀ v, LocalRatio s S (W v) := by
    have lt := torus hc hd ι ii sc b cb s S base colsIn ns
    obtain ⟨x,hx⟩ := (initial hc hd unit).exists_right_inv
    have ex : ι (W 0) * t (wide i₀ G w * x) = 1 := by
      rw [map_mul,← mul_assoc,ew,← map_mul,hx,map_one]
    obtain ⟨a,ha,c,hc',nc,e⟩ := lt (wide i₀ G w * x)
    have inv : W 0 * a = c := ii (by rw [map_mul,← e,← mul_assoc,ex,one_mul])
    have nz : s (W 0) * s a ≠ 0 := by rw [← map_mul,inv];exact nc
    have enter0 : ι (W 0) ∈ Rat s S ι := ⟨c,hc',a,ha,right_ne_zero_of_mul nz,by rw [← map_mul,inv]⟩
    refine ⟨left_ne_zero_of_mul nz,?_⟩
    intro v
    apply reduceRat ii
    have scale : ι (W v) = ι (W 0)*t (x * wide i₀ G v) := by
      apply mul_right_cancel₀ nw
      rw [ew,map_mul]
      calc
        _ = (ι (W 0)*t (wide i₀ G w * x)) * t (wide i₀ G v) := by rw [ex,one_mul]
        _ = _ := by rw [map_mul];ring
    rw [scale]
    exact (Rat s S ι).mul_mem enter0 (lt _)
  constructor
  · constructor
    · intro z
      by_contra! nz
      exact (ratios ⊤ (by simp) (by simp) nz).1 z
    rintro ⟨i,hi,z⟩
    exact Classical.byContradiction fun h => all h i hi z
  intro S base col
  refine ⟨fun live => (ratios S base col (all live)).2,?_⟩
  intro incl a ha
  obtain ⟨i,l,un,h⟩ := extra a ha
  exact ⟨_,incl l,(un.map s).ne_zero,by rw [h];exact incl i⟩

/-- The generated chart localizes the old coordinate chart by inverting
the required row ratio. No additional smoothness hypothesis is imposed. -/
theorem crossWide [Algebra K B]
    (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q)) (hd : dimQ q = 3)
    (ι : B →+* F) (ii : Function.Injective ι) (sc : ∀ a, ι (algebraMap K B a) = t (scalar α q a))
    (r : Fin 4) (b : ℕ → B) (cb : ∀ i < dimQ q+1, ι (b i) = cols t r.val i)
    (W : Slots n → B) (orig : ∀ i, ι (W (idx i r)) = OriginalRow t G p i)
    (fact : ∀ v, W v = W (idx (owner i₀ v) r) * weight b v)
    (T : List B) (extra : ∀ a ∈ T, ∃ i k, IsUnit (W (idx k r)) ∧
      a * W (idx k r) = W (idx i r))
    (gen : Gen K W b (dimQ q+1) T)
    (test : R31Histories70.ChartTest t n G (p.val,r.val)) :
    Crosses K (dimQ q) (supp α q b) := by
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  have co (a) : algebraMap K F a = t (scalar α q a) := rfl
  let v := (p.val,r.val)
  let e := R31Histories70.pairMap t n G v
  let c := fun i => e.rangeRestrict (R31Histories70.colVar K n (dimQ q+1) i)
  let l := e.range.val.toRingHom
  have lc (i) (hi : i < dimQ q+1) : l (c i) = cols t r.val i := by
    change e (R31Histories70.colVar K n (dimQ q+1) i) = _
    simp [e,v,R31Histories70.pairMap,R31Histories70.colVar,hi,cols]
  let a := fun i : Fin n => e.rangeRestrict (X (Sum.inl i))
  have la (i : Fin n) : l (a i) = OriginalRow t G p i := by
    change e (X (Sum.inl i)) = _
    simp [e,v,R31Histories70.pairMap,OriginalRow]
  have im : ∀ x, l x ∈ ι.range := by
    rintro ⟨_,w,rfl⟩
    change e w ∈ ι.range
    induction w using MvPolynomial.induction_on with
    | C k => exact ⟨_,(sc k).trans ((co k).symm.trans (e.commutes k).symm)⟩
    | add x y hx hy => rw [map_add];exact ι.range.add_mem hx hy
    | mul_X x i hx =>
      rw [map_mul]
      apply ι.range.mul_mem hx
      rcases i with i|i
      · exact ⟨_,(orig i).trans (la i).symm⟩
      exact ⟨b i.val,by simp [e,v,R31Histories70.pairMap,cb _ i.isLt,cols]⟩
  have same (k) : l (algebraMap K e.range k) = ι (algebraMap K B k) := by
    rw [sc,← co];rfl
  obtain ⟨f,hf⟩ := factorThrough l ι ii same im
  have rows' (i) : f (a i) = W (idx i r) := ii (by rw [hf,la,orig])
  have cols' (i) (hi : i < dimQ q+1) : f (c i) = b i := ii (by rw [hf,lc _ hi,cb _ hi])
  have op : OpenMap f := by
    refine ⟨fun x y h => Subtype.ext (show l x = l y by rw [← hf,← hf,h]),?_⟩
    let R := fractions f
    have ent (x) : f x ∈ R := ⟨x,1,by simp,by simp⟩
    have col (i) (hi : i < dimQ q+1) : b i ∈ R := by rw [← cols' _ hi];exact ent _
    apply gen R (fun k => by rw [← f.commutes];exact ent _) col
    · intro i
      rw [fact,← rows']
      exact R.mul_mem (ent _) (weightMem (fun l hl => col l (by omega)) i)
    intro x hx
    obtain ⟨i,k,u,eq⟩ := extra x hx
    exact ⟨a i,a k,by rw [rows'];exact u,by rw [rows',rows'];exact eq⟩
  have ft := finiteGen gen
  have cr := replaceSupport hc fit v c (show Crosses K (dimQ q)
    (R31Histories70.support α q v c) from test)
  refine ⟨smooth op cr.1,?_⟩
  intro k fld s onto
  have same' : (fun P : Ideal B => supp α q c (P.comap f.toRingHom)) = supp α q b := by
    funext P
    apply propext
    exact suppEq f (AlgHom.id K B) c b cols' P
  change At K s (dimQ q) (supp α q b)
  rw [← same']
  exact ascend op (cr.2 _ _ (restrictSurjective op onto))

/-- Convert the old charts to source data at the distinguished copies with
column index j. Each other slot over j is a polynomial multiple of one. -/
theorem fromChart (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (hd : dimQ q = 3) (unit : IsUnit (G i₀.val)) (carry : Carries H n G)
    (it : Function.Injective t) (test : ∀ (i : Fin n) (j : ℕ), j < dimQ q+1 →
      G i.val ≠ 0 → column α q j ≠ 0 → R31Histories70.ChartTest t n G (i.val,j)) :
    ∀ h ∈ H, ∀ j < dimQ q+1, ∀ w, Source H 0 (wide i₀ G) t h j w none := by
  intro h hh j hj w nh nj nw
  let r : Fin 4 := ⟨j,by omega⟩
  let p := owner i₀ w
  have ng : G p.val ≠ 0 := left_ne_zero_of_mul nw
  have nr : column α q r.val ≠ 0 := nj
  have ne : wide i₀ G (idx p r) ≠ 0 := by
    have dom : IsDomain (Laurent α q) := Function.Injective.isDomain t it
    rw [indexed]
    exact mul_ne_zero ng (pow_ne_zero 4 nr)
  have nz := (map_ne_zero_iff t it).mpr ne
  have nt := (map_ne_zero_iff t it).mpr nr
  have np := (map_ne_zero_iff t it).mpr ng
  refine ⟨idx p r,ne,?_,?_⟩
  · obtain ⟨B,ring,dom,alg,W,b,V,ι,ii,sc,ew,cb,ev,gen⟩ :=
      generatedOpen H (wide i₀ G) t h j _ nz
    obtain ⟨orig,fact⟩ := pivotCoordinates (r := r) (p := p) (G := G) (i₀ := i₀) (t := t) (W := W) hd ii cb np nt ew
    have extra : ∀ a ∈ H.map V, ∃ i k, IsUnit (W (idx k r)) ∧
        a * W (idx k r) = W (idx i r) := by
      intro a ha
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
      exact prescribed (p := p) (r := r) (W := W) (V := V) it carry ii orig ev ng nh hh g hg
    refine ⟨B,ring,dom,alg,W,b,H.map V,ι,ii,sc,ew,cb,?_,gen,?_,?_,fun _ e => by cases e⟩
    · rw [List.map_map]
      exact List.map_inj_left.mpr ev
    · refine regularWide hc hd unit ι ii sc b cb W _ nz ew ⟨_,fact 0⟩ _ ?_
      intro a ha
      obtain ⟨i,k,u,e⟩ := extra a ha
      exact ⟨_,_,u,e⟩
    exact crossWide (i₀ := i₀) (G := G) (p := p) hc fit hd ι ii sc r b cb W orig fact _ extra gen (test p j hj ng nj)
  intro S _ col
  rw [weightRatio (i₀ := i₀) (G := G) (j := j) hd nt w np (r := r) rfl]
  exact weightMem (fun i hi => col i (by omega)) w

theorem widen (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (hd : dimQ q = 3) (g : Graph α q H) : Original α q H := by
  obtain ⟨n,G,i₀,unit,carry,F,fld,t,it,test⟩ := g
  exact ⟨_,0,wide i₀ G,initial hc hd unit,F,fld,t,it,fromChart hc fit hd unit carry it test⟩

theorem build (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (hd : dimQ q = 3) (g : Graph α q H) : Supply α q H :=
  supply hc hd (widen hc fit hd g)

theorem toSupply (g : Guarded @Graph) : Guarded @R31Incidence71.Supply := by
  intro f a aw st req bad hd ns nb o act nz
  let := o.fld
  let := o.nf
  obtain ⟨first,second⟩ := g f a aw st req bad hd ns nb act nz
  exact ⟨fun c eq prep => build o.input.isolated o.input.boundedGraph hd (first c eq prep),
    fun miss => build o.input.isolated o.input.boundedGraph hd (second miss)⟩

theorem atOriginal (old : Guarded @Original) :
    Guarded @Incidence ∧ Bounded ∧ Need ∧ SurfaceInput ∧ Outside :=
  consume (guarded old)

theorem atGraph (g : Guarded @Graph) :
    Guarded @Incidence ∧ Bounded ∧ Need ∧ SurfaceInput ∧ Outside :=
  consume (toSupply g)

theorem lastStep (roots : R31Image68.OnRoots @R31Resolve71.Elsewhere)
    (children : R31Image68.OnChildren @R31Resolve71.Elsewhere)
    (g : Guarded @Graph) (frames : R31Bridge71.Frames) (hs : solveSpec) :
    Bounded ∧ Need ∧ SurfaceInput ∧ Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  strongest roots children (toSupply g) frames hs

theorem oneCarries (α : K) (q : Request) (n : ℕ) (G : ℕ → Laurent α q) :
    Carries [1] n G := by
  intro i hi nz
  refine ⟨1,List.mem_singleton_self _,?_,?_⟩
  · rw [map_one]
    intro e
    exact nz (by rw [← mul_one (G i),e,mul_zero])
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact ⟨i,hi,rfl⟩


/-- Only coordinate opens in the product of the prescribed row with
an arbitrary list including one torus unit. The chart algebra is canonical. -/
def Pivots (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∃ (L : List (Laurent α q)), (∃ z ∈ L, IsUnit z) ∧
    ∃ (F : Type) (_ : Field F) (t : Laurent α q →+* F), Function.Injective t ∧
      let B := blocks α q H L
      ∀ (i : Fin B.length) (j : ℕ), j < dimQ q+1 → B[i.val]?.getD 0 ≠ 0 → column α q j ≠ 0 →
        R31Histories70.ChartTest t B.length (fun k => B[k]?.getD 0) (i.val,j)

theorem productCarries (α : K) (q : Request) (H : Rows K q) (L : List (Laurent α q)) :
    let B := blocks α q H L
    Carries H B.length (fun i => B[i]?.getD 0) := by
  intro B i hi nz
  have mem : B[i]?.getD 0 ∈ B := by
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨m,hm,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨x,hx,e⟩ := List.mem_map.mp mem
  refine ⟨m,hm,left_ne_zero_of_mul (e.trans_ne nz),?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (show Ideal.Quotient.mk (rel α q) a * x ∈ B from
    List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
  refine ⟨k.val,k.isLt,?_⟩
  dsimp only
  rw [List.getElem?_eq_getElem k.isLt,Option.getD_some,← e]
  change B.get k * _ = _
  rw [hk]
  ring

theorem graphOfPivots (unit : ∃ a ∈ H, IsUnit (Ideal.Quotient.mk (rel α q) a))
    (piv : Pivots α q H) : Graph α q H := by
  obtain ⟨L,⟨z,hz,uz⟩,F,fld,t,it,tests⟩ := piv
  obtain ⟨a,ha,ua⟩ := unit
  let B := blocks α q H L
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show Ideal.Quotient.mk (rel α q) a * z ∈ B from
    List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨z,hz,rfl⟩⟩)
  refine ⟨B.length,fun k => B[k]?.getD 0,i,?_,productCarries α q H L,F,fld,t,it,tests⟩
  dsimp only
  rw [List.getElem?_eq_getElem i.isLt,Option.getD_some]
  change IsUnit (B.get i)
  rw [hi]
  exact ua.mul uz

theorem cuspUnit (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) (closed : Bool) :
    ∃ a ∈ pointRows K q closed, IsUnit (Ideal.Quotient.mk (rel α q) a) := by
  let i : Fin (dimQ q) := ⟨min 2 (dimQ q),by omega⟩
  refine ⟨X i.castSucc,List.mem_cons_self,?_⟩
  rw [variableValue]
  exact columnUnit hc hd _ (by omega)

theorem guardedGraph (piv : Guarded @Pivots) : Guarded @Graph := by
  intro f a aw st req bad hd ns nb o act nz
  let := o.fld
  let := o.nf
  obtain ⟨first,second⟩ := piv f a aw st req bad hd ns nb act nz
  exact ⟨fun c eq prep => graphOfPivots (cuspUnit o.input.isolated hd c) (first c eq prep),
    fun miss => graphOfPivots ⟨1,by simp,by rw [map_one];exact isUnit_one⟩ (second miss)⟩

section Back
variable {Y : Fin n → Laurent α q}

theorem testOfOpen (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (it : Function.Injective t) {D : List (Frame K n)}
    (all : ∀ h ∈ H, ∀ j < dimQ q+1, Ideal.Quotient.mk (rel α q) h ≠ 0 → column α q j ≠ 0 →
      R31Incidence71.Opens H D i₀ Y t h j)
    (B : List (Laurent α q)) (eqB : B = blocks α q H ((List.finRange n).map Y))
    (i : Fin B.length) (j : ℕ) (hj : j < dimQ q+1)
    (nz : B[i.val]?.getD 0 ≠ 0) (nj : column α q j ≠ 0) :
    R31Histories70.ChartTest t B.length (fun k => B[k]?.getD 0) (i.val,j) := by
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  let G := fun k : ℕ => B[k]?.getD 0
  let π := Ideal.Quotient.mk (rel α q)
  have mem (p : Fin B.length) : G p.val ∈ B := by
    rw [show G p.val = B[p.val]?.getD 0 from rfl,List.getElem?_eq_getElem p.isLt,Option.getD_some]
    exact List.getElem_mem _
  have split (p : Fin B.length) : ∃ h ∈ H, ∃ k, G p.val = π h * Y k := by
    have m : G p.val ∈ blocks α q H ((List.finRange n).map Y) :=
      (congrArg (fun L => G p.val ∈ L) eqB).mp (mem p)
    obtain ⟨a,ha,ha'⟩ := List.mem_flatMap.mp m
    obtain ⟨u,hu,e⟩ := List.mem_map.mp ha'
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨a,ha,k,e.symm⟩
  obtain ⟨h,hh,p,ep⟩ := split i
  have nh := left_ne_zero_of_mul (ep.symm.trans_ne nz)
  have np := right_ne_zero_of_mul (ep.symm.trans_ne nz)
  obtain ⟨A,ring,dom,alg,Z,b,T,ι,ii,sc,ez,eb,et,loc,cr⟩ :=
    all h hh j hj nh nj _ (R31Incidence71.originalDenom i₀ p Y) np
  let v := (i.val,j)
  let e := R31Histories70.pairMap t B.length G v
  let l := e.range.val.toRingHom
  let c := fun a => e.rangeRestrict (R31Histories70.colVar K B.length (dimQ q+1) a)
  have lc (a) (ha : a < dimQ q+1) : l (c a) = ι (b a) := by
    change e (R31Histories70.colVar K B.length (dimQ q+1) a) = _
    simp only [R31Histories70.colVar,dite_eq_left ha,e,R31Histories70.pairMap,aeval_X,Sum.elim_inr]
    exact ((eq_div_iff ((map_ne_zero_iff t it).mpr nj)).mpr (eb _ ha)).symm
  have ng : t (G i.val) ≠ 0 := (map_ne_zero_iff t it).mpr nz
  have lr (r : Fin B.length) (a) (ha : a ∈ H) (k) (er : G r.val = π a * Y k) :
      e (X (Sum.inl r)) = ι (T a * Z k) := by
    change R31Histories70.pairMap t B.length G (i.val,j) _ = _
    simp only [R31Histories70.pairMap,aeval_X,Sum.elim_inl]
    symm
    apply (eq_div_iff ng).mpr
    rw [ep,er,map_mul,map_mul,map_mul,mul_mul_mul_comm,ez]
    exact congrArg (· * t (Y k)) (et a ha)
  have enter (a) (ha : a ∈ H) (k) : ι (T a * Z k) ∈ l.range := by
    obtain ⟨r,hr⟩ := List.mem_iff_get.mp (show π a * Y k ∈ B from by
      rw [eqB]
      exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨Y k,List.mem_map_of_mem (by simp),rfl⟩⟩)
    refine ⟨e.rangeRestrict (X (Sum.inl r)),lr r a ha k ?_⟩
    simp only [G,List.getElem?_eq_getElem r.isLt,Option.getD_some]
    exact hr
  have h1 : T h = 1 := ii (mul_right_cancel₀ ((map_ne_zero_iff t it).mpr nh)
    (by rw [et _ hh,map_one,one_mul]))
  have p1 : Z p = 1 := ii (mul_right_cancel₀ ((map_ne_zero_iff t it).mpr np)
    (by rw [ez,map_one,one_mul]))
  have co (a) : ι (algebraMap K A a) = l (algebraMap K e.range a) := sc a
  have im : ∀ x, ι x ∈ l.range := by
    apply loc.1 (l.range.comap ι) (fun a => ⟨_,(co a).symm⟩)
      (fun a ha => ⟨_,lc a ha⟩)
    · intro k
      change ι (Z k) ∈ l.range
      simpa only [h1,one_mul] using enter h hh k
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    change ι (T a) ∈ l.range
    simpa only [p1,mul_one] using enter a ha p
  have li : Function.Injective l := Subtype.val_injective
  obtain ⟨f,hf⟩ := factorThrough ι l li co im
  have sur : Function.Surjective f := by
    rintro ⟨_,w,rfl⟩
    suffices h : e w ∈ ι.range by
      obtain ⟨x,hx⟩ := h
      exact ⟨x,li ((hf x).trans hx)⟩
    induction w using MvPolynomial.induction_on with
    | C a => exact ⟨_,(sc a).trans (e.commutes a).symm⟩
    | add x y hx hy => rw [map_add];exact ι.range.add_mem hx hy
    | mul_X x r hx =>
      rw [map_mul]
      apply ι.range.mul_mem hx
      rcases r with r|r
      · obtain ⟨a,ha,k,er⟩ := split r
        exact ⟨_,(lr r a ha k er).symm⟩
      refine ⟨b r.val,?_⟩
      have lr := (lc r.val r.isLt).symm
      change ι (b r.val) = e (R31Histories70.colVar K B.length (dimQ q+1) r.val) at lr
      simpa only [R31Histories70.colVar,dite_eq_left r.isLt] using lr
  have op : OpenMap f := by
    refine ⟨fun x y h => ii (by rw [← hf,← hf,h]),?_⟩
    intro y
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨x,1,by simp,by simp⟩
  have col (a) (ha : a < dimQ q+1) : f (b a) = c a := li ((hf _).trans (lc _ ha).symm)
  change Crosses K (dimQ q) (R31Histories70.support α q v c)
  refine ⟨smooth op cr.1,?_⟩
  intro k fld s onto
  have so : Function.Surjective (s.comp f.toRingHom) := onto.comp sur
  obtain ⟨x,I,par,mark,law⟩ := ascend op (cr.2 k _ so)
  refine ⟨x,I,par,mark,?_⟩
  intro P hp le
  exact (supports hc fit v c P).trans
    ((suppEq f (AlgHom.id K e.range) b c col P).symm.trans (law P le))

theorem pivotsOfSupply (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (full : Supply α q H) : Pivots α q H := by
  obtain ⟨n,D,i₀,Y,unit,F,field,t,it,all⟩ := full
  refine ⟨(List.finRange n).map Y,⟨_,List.mem_map_of_mem (by simp),unit⟩,F,field,t,it,?_⟩
  exact testOfOpen hc fit it (D := D) (i₀ := i₀) (Y := Y) (H := H)
    (fun h hh j hj nh nj z hz nz => all h hh z hz j hj nh nz nj) _ rfl

theorem characterization : Guarded @Pivots ↔ Target := by
  refine ⟨fun h => toSupply (guardedGraph h),?_⟩
  intro h f a aw st req bad hd ns nb o act nz
  let := o.fld
  let := o.nf
  obtain ⟨first,second⟩ := h f a aw st req bad hd ns nb act nz
  exact ⟨fun c eq prep => pivotsOfSupply o.input.isolated o.input.boundedGraph (first c eq prep),
    fun miss => pivotsOfSupply o.input.isolated o.input.boundedGraph (second miss)⟩

theorem atPivots (p : Guarded @Pivots) :
    Guarded @Incidence ∧ Bounded ∧ Need ∧ SurfaceInput ∧ Outside :=
  consume (characterization.mp p)

end Back

section Diagonal
open R31Histories70.Checks
def single (α : K) (q : Request) := wide (n := 1) 0 (fun _ => (1 : Laurent α q))

theorem sampleData (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (fit : Fits (dimQ q) (graphP q)) (diag : Diagonal α q) (it : Function.Injective t) :
    ∃ D, ∀ h ∈ ([1] : Rows K q), ∀ j < dimQ q+1, Ideal.Quotient.mk (rel α q) h ≠ 0 →
      column α q j ≠ 0 → R31Incidence71.Opens [1] D 0 (single α q) t h j := by
  have unit : IsUnit (single α q 0) := initial hc hd isUnit_one
  apply sameTuple hc hd unit it
  exact fromChart hc fit hd isUnit_one (oneCarries α q 1 _) it (fun i j hj _ _ =>
    diagonalTest hc diag (i.val,j) hj t it)

/-- Two genuinely distinct coordinates. The allowed form 1+x^4 is nonzero
even in characteristic two. -/
theorem sampleLine (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) :
    let Y := single α q
    let a := idx (n := 1) 0 0
    let b := idx (n := 1) 0 1
    Y a = 1 ∧ Y b ≠ 0 ∧ Y b ≠ Y a ∧ Denom Y 0 (Y a + Y b) ∧ Y a + Y b ≠ 0 := by
  intro Y a b
  have dom := R31Histories70.domain hc
  have ha : Y a = 1 := by
    change wide _ _ (idx _ _) = _
    rw [indexed]
    simp [R31Resolve71.columnZero]
  have hb : Y b = column α q 1 ^ 4 := by
    change wide _ _ (idx _ _) = _
    rw [indexed,one_mul]
    rfl
  have inj := (R31Dim62.laurent _ Ideal.Quotient.mk_surjective (torusPresentation hc hd)).2.1
  let i : Fin (dimQ q) := ⟨0,by omega⟩
  let f := R31Dim62.firstMap (n := dimQ q) (Ideal.Quotient.mk (rel α q))
  have h : f (X i) = column α q 1 := (congrArg (Ideal.Quotient.mk (rel α q))
    (rename_X Fin.castSucc i)).trans (variableValue i)
  have diff : Y b ≠ Y a := by
    rw [ha,hb,← h,← map_pow,← map_one f]
    intro e
    have ee := congrArg (MvPolynomial.eval (0 : Fin (dimQ q) → K)) (inj e)
    simp at ee
  refine ⟨ha,by rw [hb];exact pow_ne_zero 4 (columnUnit hc hd 1 (by decide)).ne_zero,diff,?_,?_⟩
  · let axis := fun (v i : Slots 1) => if i = v then (1 : K) else 0
    refine Or.inr ⟨fun i => axis a i + axis b i,?_⟩
    simp [lin,axis,add_mul,Finset.sum_add_distrib,apply_ite (scalar α q),ite_mul]
  rw [ha,hb,← h,← map_pow,← map_one f,← map_add,← map_zero f]
  intro e
  have ee := congrArg (MvPolynomial.eval (0 : Fin (dimQ q) → K)) (inj e)
  simp at ee

/-- Nonvacuity of the actual simultaneous family. Recover the chart at 1
inside the polynomial ring, then test at (0,1,1) with the first derivative. -/
theorem sampleNormal (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (it : Function.Injective t) {D : List (Frame K (1*4+1))}
    (op : R31Incidence71.Opens [1] D 0 (single α q) t 1 0) :
    D ≠ [] ∧ ∃ v, Jet D (RingHom.id K) v ∧ v 0 = 1 := by
  have dom := R31Histories70.domain hc
  let a := idx (n := 1) 0 0
  have one : single α q a = 1 := (sampleLine hc hd).1
  obtain ⟨A,rg,d,alg,W,b,T,ι,ii,sc,ew,cb,et,loc,_⟩ :=
    op _ (R31Incidence71.originalDenom 0 a _) (one.trans_ne one_ne_zero)
  have col (i) (hi : i < dimQ q+1) : ι (b i) = t (column α q i) := by
    simpa only [R31Resolve71.columnZero,map_one,mul_one] using cb i hi
  have val (i) : ι (W i) = t (single α q i) := by simpa only [one,map_one,mul_one] using ew i
  let f := t.comp (poly α q)
  have inj : Function.Injective f := it.comp
    (R31Dim62.laurent _ Ideal.Quotient.mk_surjective (torusPresentation hc hd)).2.1
  have ex (i : Fin (dimQ q)) : f (X i) = t (column α q (i.val+1)) :=
    congrArg t ((congrArg (Ideal.Quotient.mk (rel α q)) (rename_X Fin.castSucc i)).trans
      (variableValue i))
  have co (a : K) : ι (algebraMap K A a) = f (algebraMap K (Small K (dimQ q)) a) := by
    rw [sc]
    change _ = t (Ideal.Quotient.mk (rel α q) (rename Fin.castSucc (C a)))
    rw [rename_C]
    rfl
  have colMem (i) (hi : i < dimQ q+1) : t (column α q i) ∈ f.range := by
    cases i with
    | zero => rw [R31Resolve71.columnZero,map_one];exact f.range.one_mem
    | succ i => exact ⟨_,ex ⟨i,by omega⟩⟩
  have wMem (i : Slots 1) : ι (W i) ∈ f.range := by
    rw [val,single,wide,map_mul,map_one,one_mul]
    refine Fin.cases ?_ (fun k => ?_) i
    · change t (column α q 0 * column α q 1 * column α q 2 * column α q 3) ∈ f.range
      simp only [map_mul]
      exact f.range.mul_mem (f.range.mul_mem (f.range.mul_mem (colMem 0 (by omega))
        (colMem 1 (by omega))) (colMem 2 (by omega))) (colMem 3 (by omega))
    let j := (finProdFinEquiv.symm k).2
    change t (column α q j.val ^ 4) ∈ f.range
    rw [map_pow]
    exact f.range.pow_mem (colMem j.val (by omega)) _
  have im : ∀ x, ι x ∈ f.range := by
    apply loc.1 (f.range.comap ι) (fun a => ⟨_,(co a).symm⟩)
      (fun i hi => by change ι (b i) ∈ f.range;rw [col i hi];exact colMem i hi) wMem
    intro x hx
    have e : x = T 1 := by simpa using hx
    change ι x ∈ f.range
    have u : ι (T 1) = 1 := by simpa using et 1 (by simp)
    rw [e,u]
    exact f.range.one_mem
  obtain ⟨g,hg⟩ := factorThrough ι f inj co im
  let x : Fin (dimQ q) := ⟨0,by omega⟩
  let y : Fin (dimQ q) := ⟨1,by omega⟩
  let z : Fin (dimQ q) := ⟨2,by omega⟩
  have eq : g (W 0) = X x * X y * X z := by
    apply inj
    rw [hg,val]
    change t (1 * (column α q 0 * column α q 1 * column α q 2 * column α q 3)) = _
    rw [R31Resolve71.columnZero,one_mul,one_mul,map_mul,map_mul,map_mul,map_mul,ex,ex,ex]
  let s := MvPolynomial.eval (fun i : Fin (dimQ q) => if i = x then (0:K) else 1)
  let δ := fun a => s (pderiv x a)
  have hd' : DerivAt (K := K) s δ :=
    ⟨fun _ => by simp [δ],fun _ _ => by simp [δ],fun _ _ => by simp [δ]⟩
  let ρ := s.comp g.toRingHom
  have zero : ρ (W 0) = 0 := by
    change s (g (W 0)) = 0
    simp [eq,s]
  have der := pull g hd'
  obtain ⟨ray,jet⟩ := (loc.2 K ρ).2.2 zero
  obtain ⟨l,mem,_⟩ := ray
  refine ⟨fun h => by rw [h] at mem; exact List.not_mem_nil mem,fun i => δ (g (W i)),?_,?_⟩
  · have c : ρ.comp (algebraMap K A) = RingHom.id K := by
      ext a
      change s (g (algebraMap K A a)) = a
      simp [s]
    rw [← c]
    exact jet (fun x => δ (g x)) der.2.1 der.2.2 der.1
  have yx : y ≠ x := fun h => by have := congrArg Fin.val h; simp [x,y] at this
  have zx : z ≠ x := fun h => by have := congrArg Fin.val h; simp [x,z] at this
  simp [δ,eq,s,yx,zx]

theorem diagonal (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (fit : Fits (dimQ q) (graphP q)) (diag : Diagonal α q) (it : Function.Injective t) :
    Supply α q [1] ∧
      ∃ D, D ≠ [] ∧ (∃ v, Jet D (RingHom.id K) v ∧ v 0 = 1) ∧
      ∀ j < dimQ q+1, R31Incidence71.Opens [1] D 0 (single α q) t 1 j := by
  have dom := R31Histories70.domain hc
  obtain ⟨D,h⟩ := sampleData hc hd fit diag it
  have all (j) (hj : j < dimQ q+1) := h 1 (by simp) j hj (by simp)
    (columnUnit hc hd j (by omega)).ne_zero
  obtain ⟨ne,jet⟩ := sampleNormal hc hd it (all 0 (Nat.succ_pos _))
  refine ⟨⟨_,D,0,single α q,initial hc hd isUnit_one,F,inferInstance,t,it,?_⟩,D,ne,jet,all⟩
  intro a ha z hz j hj na nz nj
  exact h a ha j hj na nj z hz nz

theorem instanceQ :
    ∃ c : FieldCode, let q := diagonalQ c 2
      Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) ∧ dimQ q = 3 ∧
      readP (0:ℚ) q.2.2.2.1.1 ≠ 0 ∧ Supply (0:ℚ) q [1] ∧
      ∃ (F : Type) (_ : Field F) (t : Laurent (0:ℚ) q →+* F), Function.Injective t ∧
        ∃ D, D ≠ [] ∧ (∃ v, Jet D (RingHom.id ℚ) v ∧ v 0 = 1) ∧
          ∀ j < dimQ q+1, R31Incidence71.Opens [1] D 0 (single (0:ℚ) q) t 1 j := by
  obtain ⟨c,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from
    (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  let q := diagonalQ c 2
  have iso : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero];exact hc
  have dom := R31Histories70.domain iso
  have fit : Fits (dimQ q) (graphP q) := by
    change Fits 3 [([],[(1,1)]),([0],[(1,1)]),([1],[(1,1)]),([2],[(1,1)])]
    simp [Fits]
  let t := algebraMap (Laurent (0:ℚ) q) (FractionRing (Laurent (0:ℚ) q))
  have it : Function.Injective t := IsFractionRing.injective _ _
  obtain ⟨s,w⟩ := diagonal iso rfl fit (diagonalRead c 2 0) it
  refine ⟨c,iso,rfl,?_,s,_,inferInstance,t,it,w⟩
  intro zero
  have e := congrArg (MvPolynomial.eval (0 : ℕ → ℚ)) zero
  change MvPolynomial.eval _ (readP (0:ℚ)
    [([],[(1,1)]),([0],[(1,1)]),([1],[(1,1)])]) = _ at e
  simp [R31Atlas59.readP,word_eval,Coeff.eval] at e

end Diagonal
end R31Supply72.Apply
end
