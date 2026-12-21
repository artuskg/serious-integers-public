import R31PlaneData68
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Plane68
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion Singular)
open R31Centres67
open R31Repair67 (Sq)
variable {K F : Type} [Field K] [Field F] {α p r z : K} {σ : K →+* ℂ} {q u : Request}
  {s t : Spec} {v : Pivot} {f : Solver} {a : State} {H G : Rows K q}

open R31Shift66 (scale UnitsAt Moves scale_X scale_C)
open R31Repair67 (entryAt entry_read paddingRad radScalar)
open R31Faces66 (bX bY bT bXY Power wt Dep)

section Support
variable {A B U D : K}

theorem boxCoeff (A B U D : K) (e : Power) :
    (box A B U D).coeff e =
      (if 0 = e then A else 0) + (if bX = e then B else 0) +
      ((if bY = e then U else 0) + (if bXY = e then D else 0)) +
      (if bT = e then 1 else 0) := by
  simp only [box,R31Faces66.cadd,MvPolynomial.coeff_C_mul,X,monomial_mul_monomial,
    MvPolynomial.coeff_monomial,bT,bXY,bX,bY,mul_one,mul_ite,mul_zero]
  rw [C_apply,MvPolynomial.coeff_monomial]
  rfl

def corners : Finset Power := {0,bX,bY,bXY,bT}

theorem supportBox (A B U D : K) : (box A B U D).support ⊆ corners := by
  intro e he
  by_contra h
  simp only [corners,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  apply mem_support_iff.mp he
  rw [boxCoeff]
  simp [Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2.1,Ne.symm h.2.2.2.1,Ne.symm h.2.2.2.2]

theorem distinct : (0 : Power) ≠ bX ∧ (0 : Power) ≠ bY ∧ (0 : Power) ≠ bXY ∧ (0 : Power) ≠ bT ∧ bX ≠ bY ∧ bX ≠ bXY ∧ bX ≠ bT ∧ bY ≠ bXY ∧ bY ≠ bT ∧ bXY ≠ bT := by
  have e01 : (0 : Power) ≠ bX := fun h => by
    simpa [bX,bY,bT,bXY] using congrArg (fun w : Power => w 0) h
  have e02 : (0 : Power) ≠ bY := fun h => by
    simpa [bX,bY,bT,bXY] using congrArg (fun w : Power => w 1) h
  have e03 : (0 : Power) ≠ bXY := fun h => by
    simpa [bX,bY,bT,bXY] using congrArg (fun w : Power => w 0) h
  have e04 : (0 : Power) ≠ bT := fun h => by
    simpa [bX,bY,bT,bXY] using congrArg (fun w : Power => w 2) h
  have e12 : bX ≠ bY := fun h => by
    simpa [bX,bY,bT,bXY] using congrArg (fun w : Power => w 0) h
  have e13 : bX ≠ bXY := fun h => by
    simpa [bX,bY,bT,bXY] using congrArg (fun w : Power => w 1) h
  have e14 : bX ≠ bT := fun h => by
    simpa [bX,bY,bT,bXY] using congrArg (fun w : Power => w 0) h
  have e23 : bY ≠ bXY := fun h => by
    simpa [bX,bY,bT,bXY] using congrArg (fun w : Power => w 0) h
  have e24 : bY ≠ bT := fun h => by
    simpa [bX,bY,bT,bXY] using congrArg (fun w : Power => w 1) h
  have e34 : bXY ≠ bT := fun h => by
    simpa [bX,bY,bT,bXY] using congrArg (fun w : Power => w 0) h
  exact ⟨e01,e02,e03,e04,e12,e13,e14,e23,e24,e34⟩

theorem cornerEval (A B U D : K) :
    (box A B U D).coeff 0 = A ∧ (box A B U D).coeff bX = B ∧
    (box A B U D).coeff bY = U ∧ (box A B U D).coeff bXY = D ∧
    (box A B U D).coeff bT = 1 := by
  obtain ⟨e01,e02,e03,e04,e12,e13,e14,e23,e24,e34⟩ := distinct
  simp [boxCoeff,e01,e02,e03,e04,e12,e13,e14,e23,e24,e34,e01.symm,e02.symm,e03.symm,e04.symm,e12.symm,e13.symm,e14.symm,e23.symm,e24.symm,e34.symm]

theorem cornersSum (w : Power → K) :
    ∑ e ∈ corners, w e = w 0 + (w bX + (w bY + (w bXY + w bT))) := by
  obtain ⟨e01,e02,e03,e04,e12,e13,e14,e23,e24,e34⟩ := distinct
  simp [corners,e01,e02,e03,e04,e12,e13,e14,e23,e24,e34]

/-- Extend a face relation by zero to the five possible slots.
    The t equation forces zero and every nontrivial relation uses the entire rectangle. -/
theorem rankOneFace (h : Singular (box A B U D)) :
    A ≠ 0 ∧ B ≠ 0 ∧ U ≠ 0 ∧ D ≠ 0 ∧ A*D = B*U := by
  classical
  obtain ⟨_,_,S,⟨e,he⟩,sub,_,_,E,k,φ,x,hx,dep⟩ := h
  let b := fun j : Power => φ ((box A B U D).coeff j) * j.prod (fun i n => x i ^ n)
  let w := fun j : Power => if j ∈ S then b j else 0
  have ss : S ⊆ corners := sub.trans (supportBox _ _ _ _)
  have sum (u : Power → E) : ∑ j ∈ S, b j * u j =
      w 0 * u 0 + (w bX * u bX + (w bY * u bY + (w bXY * u bXY + w bT * u bT))) := by
    rw [← cornersSum (fun j => w j * u j)]
    calc
      _ = ∑ j ∈ S, w j * u j := Finset.sum_congr rfl (fun j hj => by simp [w,hj])
      _ = _ := Finset.sum_subset ss (by intro j _ hn; simp [w,hn])
  have s₀ : w 0 + (w bX + (w bY + (w bXY + w bT))) = 0 := by
    simpa only [mul_one] using (sum (fun _ => 1)).symm.trans (by simpa only [mul_one] using dep.1)
  have eq (i : ℕ) := (sum (fun j => (j i : E))).symm.trans (dep.2 i)
  have et : w bT = 0 := by simpa [bT,bXY,bX,bY] using eq 2
  have ex : w bX + w bXY = 0 := by simpa [bT,bXY,bX,bY] using eq 0
  have ey : w bY + w bXY = 0 := by simpa [bT,bXY,bX,bY] using eq 1
  have e₀ : w 0 = w bXY := by linear_combination s₀ - ex - ey - et
  have nz : w bXY ≠ 0 := by
    intro hz
    have hn : w e ≠ 0 := by
      simp only [w,ite_eq_left he,b]
      exact mul_ne_zero ((map_ne_zero φ).mpr (mem_support_iff.mp (sub he)))
        (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i)))
    have hm := ss he
    simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hm
    rw [hz,add_zero] at ex ey
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · exact hn (e₀.trans hz)
    · exact hn ex
    · exact hn ey
    · exact hn hz
    · exact hn et
  have ww (j : Power) (hj : w j ≠ 0) : w j = b j ∧ (box A B U D).coeff j ≠ 0 := by
    by_cases h : j ∈ S
    · exact ⟨ite_eq_left h,mem_support_iff.mp (sub h)⟩
    exact False.elim (hj (ite_eq_right h))
  obtain ⟨ha,hb,hu,hd,_⟩ := cornerEval A B U D
  obtain ⟨w0,na⟩ := ww 0 (by rwa [e₀])
  obtain ⟨wx,nb⟩ := ww bX (by rw [eq_neg_of_add_eq_zero_left ex];exact neg_ne_zero.mpr nz)
  obtain ⟨wy,nu⟩ := ww bY (by rw [eq_neg_of_add_eq_zero_left ey];exact neg_ne_zero.mpr nz)
  obtain ⟨wxy,nd⟩ := ww bXY nz
  rw [ha] at na
  rw [hb] at nb
  rw [hu] at nu
  rw [hd] at nd
  refine ⟨na,nb,nu,nd,φ.injective ?_⟩
  have det : w 0 * w bXY = w bX * w bY := by
    rw [e₀,eq_neg_of_add_eq_zero_left ex,eq_neg_of_add_eq_zero_left ey,neg_mul_neg]
  rw [w0,wxy,wx,wy] at det
  simp only [b,ha,hb,hu,hd] at det
  rw [bXY,Finsupp.prod_add_index (by simp) (by intros; rw [pow_add])] at det
  simp [bX,bY] at det
  apply mul_right_cancel₀ (mul_ne_zero (hx 0) (hx 1))
  rw [map_mul,map_mul]
  linear_combination det

theorem classify (h : Singular (box A B U D)) :
    ∃ p r z : K, p ≠ 0 ∧ r ≠ 0 ∧ z ≠ 0 ∧ box A B U D = node p r z := by
  obtain ⟨ha,hb,hu,_,hd⟩ := rankOneFace h
  refine ⟨-B/A,U/A,(-A)⁻¹,div_ne_zero (neg_ne_zero.mpr hb) ha,div_ne_zero hu ha,
    inv_ne_zero (neg_ne_zero.mpr ha),?_⟩
  have e₁ : (-A)*(-B/A) = B := by field_simp
  have e₂ : A*(U/A) = U := by field_simp
  have e₃ : B*(U/A) = D := by field_simp; linear_combination -hd
  have c₁ := congrArg (C : K →+* RingP K) e₁
  have c₂ := congrArg (C : K →+* RingP K) e₂
  have c₃ := congrArg (C : K →+* RingP K) e₃
  rw [map_mul] at c₁ c₂ c₃
  have hc : C (-A) * C (U/A) = -(C U : RingP K) := by rw [map_neg,neg_mul,c₂]
  rw [box,node,inv_inv]
  linear_combination -(X 0 * (1 + C (U/A) * X 1)) * c₁ +
    X 1 * hc -
    (X 0 * X 1) * c₃ + (1:RingP K) * (map_neg (C : K →+* RingP K) A)
end Support

/-- Three independent base and fibre scalings. The last slot compensates
    exactly for their product in the torus equation. -/
def changeT (p r z : K) (i : ℕ) :=
  if i = 0 then p else if i = 1 then r else if i = 2 then z else
    if i = 3 then (p*r*z)⁻¹ else 1
def colT (p r z : K) (j : ℕ) :=
  if j = 1 then p else if j = 2 then r else if j = 3 then z else 1
def changeV (p r z : K) (m : ℕ) (v : Pivot) (i : ℕ) :=
  if i < m then colT p r z (i%4) / colT p r z v.2 else 1

theorem changeUnit (hp : p ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0) : UnitsAt (changeT p r z) := by
  intro i
  unfold changeT
  split_ifs <;> simp [hp,hr,hz]

theorem colUnit (hp : p ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0) (j : ℕ) : colT p r z j ≠ 0 := by
  unfold colT
  split_ifs <;> simp [hp,hr,hz]

theorem slotUnit (hp : p ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0) (m : ℕ) (v : Pivot) :
    UnitsAt (changeV p r z m v) := by
  intro i
  unfold changeV
  split
  · exact div_ne_zero (colUnit hp hr hz _) (colUnit hp hr hz _)
  exact one_ne_zero

/-- Clearing by an arbitrary common torus unit μ is allowed. In the actual
    application μ is nonconstant and is zero on the coordinate boundary. -/
structure Bridge (σ : K →+* ℂ) (α p r z : K) (u q : Request) (s t : Spec)
    (μ : RingP K) [NumberField K] : Prop where
  src : InputData σ α u
  dst : InputData σ α q
  ds : dimQ u = 3
  dt : dimQ q = 3
  hp : p ≠ 0
  hr : r ≠ 0
  hz : z ≠ 0
  enc : t.1.1.map (readP α) = (s.1.1.map (readP α)).map (fun x => μ * scale (changeT p r z) x)
  cs : Closure α u s
  ct : Closure α q t
  unit : ∀ (F : Type) [Field F] (τ : RingP K →+* F), RingHom.ker τ = ideal α [torusEq q] → τ μ ≠ 0

section Transport
variable [NumberField K] {μ : RingP K} (d : Bridge σ α p r z u q s t μ)
include d

theorem Bridge.len : s.1.1.length = t.1.1.length := by
  simpa using (congrArg List.length d.enc).symm

theorem Bridge.width : widthQ u s = widthQ q t := by rw [widthQ,widthQ,d.ds,d.dt,d.len]

theorem Bridge.piv : pivots u s = pivots q t := by rw [pivots,pivots,d.ds,d.dt,d.len]

theorem Bridge.torus : Moves (changeT p r z) (ideal α [torusEq u]) (ideal α [torusEq q]) := by
  apply R31Shift66.Trans.moves (changeUnit d.hp d.hr d.hz)
  simp only [R31Shift66.Trans,List.map_cons,List.map_nil,List.cons.injEq,and_true,
    torus_read d.dst.isolated,torus_read d.src.isolated,d.dt,d.ds]
  have h : C (p*r*z) * C ((p*r*z)⁻¹) = (1 : RingP K) := by
    rw [← map_mul,mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero d.hp d.hr) d.hz),map_one]
  simp only [mul_inv_rev,map_mul] at h
  norm_num [productX,show List.range 3 = [0,1,2] from rfl,changeT]
  linear_combination -(X 0 * X 1 * X 2 * X 3) * h

theorem Bridge.embed {i : ℕ} (hi : i < widthQ q t) :
    μ * scale (changeT p r z) (readP α (getP (embedP u s) i)) =
      C (colT p r z (i%4)) * readP α (getP (embedP q t) i) := by
  have hs : i < widthQ u s := by rwa [d.width]
  rw [entry_read d.src.isolated hs,entry_read d.dst.isolated hi,d.enc,d.ds,d.dt]
  have hcol (j) (h : j < 4) : scale (changeT p r z) (coordP K j) = C (colT p r z j) * coordP K j := by
    interval_cases j <;> norm_num [coordP,colT,changeT]
  have ha : i/4 < s.1.1.length := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
    rw [widthQ,d.ds] at hs
    exact hs
  simp only [entryAt,show 3+1 = (4 : ℕ) by rfl,List.getElem?_map,map_mul,
    hcol _ (Nat.mod_lt _ (by decide : 0 < 4))]
  rw [List.getElem?_eq_getElem ha]
  simp only [Option.map_some,Option.getD_some]
  ring

/-- The two normalized closure ideals correspond, with free tails and
    zero pivots included. Cancellation of μ occurs only inside the torus field. -/
theorem Bridge.kernel (hv : v ∈ pivots q t) :
    Moves (changeV p r z (widthQ q t) v) (ideal α (baseI u s v)) (ideal α (baseI q t v)) := by
  have vs : v ∈ pivots u s := by rwa [d.piv]
  obtain ⟨F,k,τ,ht⟩ := torus_field d.dst.isolated
  let τ' := τ.comp (scale (changeT p r z))
  have ht' : RingHom.ker τ' = ideal α [torusEq u] := by
    ext x
    rw [d.torus x,← ht]
    simp only [RingHom.mem_ker,τ',RingHom.comp_apply]
  let n := widthQ q t
  let j := slot q v
  let w := changeV p r z n v
  have hj : j < n := by simpa only [embed_len] using at_slot hv
  have jm : j%4 = v.2 := by
    have h := (pivot_bound hv).2
    rw [d.dt] at h
    unfold j slot
    rw [d.dt]
    omega
  have js : slot u v = j := by unfold j;rw [slot,slot,d.dt,d.ds]
  have ne := d.unit F τ ht
  have val (i : ℕ) (h : i < n) :
      U τ' α u s i = (τ μ)⁻¹ * (τ (C (colT p r z (i%4))) * U τ α q t i) := by
    unfold U atT τ'
    rw [RingHom.comp_apply,← map_mul,← d.embed h,map_mul,inv_mul_cancel_left₀ ne]
  have nz : τ (C (colT p r z v.2)) ≠ 0 :=
    (map_ne_zero_iff (τ.comp C) (τ.comp C).injective).mpr (colUnit d.hp d.hr d.hz _)
  by_cases hz : U τ α q t j = 0
  · have h₀ := (empty_pivot d.dst.isolated ht d.ct hv hz).1
    have h₁ := (empty_pivot d.src.isolated ht' d.cs vs (by rw [js,val j hj,hz,mul_zero,mul_zero])).1
    rw [(Ideal.eq_top_iff_one _).mpr h₀,(Ideal.eq_top_iff_one _).mpr h₁]
    intro x
    simp
  let ρ := eval₂Hom (τ.comp C) (fun i => U τ α q t i / U τ α q t j)
  have rc (b : K) : ρ (C b) = τ (C b) := by simp [ρ]
  have rx (i : ℕ) (_ : i < n) : ρ (X i) * U τ α q t j = U τ α q t i := by
    simp [ρ,div_mul_cancel₀ _ hz]
  have kt := saturated d.dst ht d.ct hv hz rc rx
  let b := ρ.comp (scale w)
  have bc (a : K) : b (C a) = τ' (C a) := by simp [b,τ',rc]
  have bx (i : ℕ) (h : i < widthQ u s) :
      b (X i) * U τ' α u s (slot u v) = U τ' α u s i := by
    rw [d.width] at h
    rw [js,val j hj,val i h,jm]
    change i < n at h
    simp only [b,RingHom.comp_apply,scale_X,map_mul,rc,w,changeV,ite_eq_left h]
    have e : τ (C (colT p r z (i%4) / colT p r z v.2)) * τ (C (colT p r z v.2)) =
        τ (C (colT p r z (i%4))) := by
      rw [← map_mul,← map_mul,div_mul_cancel₀ _ (colUnit d.hp d.hr d.hz _)]
    rw [mul_left_comm _ (τ μ)⁻¹,mul_mul_mul_comm,e,rx i h]
  have ks := saturated d.src ht' d.cs vs
    (by rw [js,val j hj,jm];exact mul_ne_zero (inv_ne_zero ne) (mul_ne_zero nz hz)) bc bx
  have fs := base_fits d.cs vs
  rw [d.width] at fs ks
  exact R31Shift66.fittedKernel (n := n) (slotUnit d.hp d.hr d.hz _ v) fs (base_fits d.ct hv) ks kt

theorem Bridge.normal (hv : v ∈ pivots q t) {j : ℕ} (hj : j < 4) :
    changeV p r z (widthQ q t) v (v.1*4+j) = colT p r z j * (colT p r z v.2)⁻¹ := by
  have h := slot_lt (pivot_bound hv).1 (show j < dimQ q+1 by rw [d.dt];exact hj)
  rw [slot,d.dt] at h
  rw [changeV,ite_eq_left h,show (v.1*4+j)%4 = j by omega,div_eq_mul_inv]
end Transport

def divForm (p r z : K) (v : Pivot) : RingP K :=
  let h := X (v.1*4)
  let x := X (v.1*4+1)
  let y := X (v.1*4+2)
  let t₀ := X (v.1*4+3)
  h*x*y*t₀*(C z*h*t₀ + (C p*x-h)*(h+C r*y))

theorem nodeBox (p r z : K) : node p r z = box (-z⁻¹) (z⁻¹*p) (-(z⁻¹*r)) (z⁻¹*p*r) := by
  simp only [node,box,map_neg,map_mul]
  ring

theorem lowerDegree (hp : p ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0)
    (hg : readP α (graphP q) = node p r z) : 2 ≤ degreeP (graphP q) := by
  have hxy : bXY ∈ (readP α (graphP q)).support := by
    rw [hg,nodeBox,mem_support_iff,(cornerEval _ _ _ _).2.2.2.1]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hz) hp) hr
  have h := (le_totalDegree hxy).trans (true_degree α (graphP q))
  change Finsupp.degree bXY ≤ degreeP (graphP q) at h
  rw [show bXY = expo [0,1] by simp [bXY,bX,bY,expo],expo_len] at h
  exact h

/-- Read at the syntactic degree. Coordinate powers are retained in this identity. -/
theorem paddedNode (hi : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (hp : p ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0)
    (hg : readP α (graphP q) = node p r z) (v : Pivot) :
    readP α (boundary q v) = C z⁻¹ * (X (v.1*4) ^ (degreeP (graphP q)-2) * divForm p r z v) := by
  let W : Words → RingP K := fun w => (w.map X).prod
  have h : readP α (graphP q) =
      C (-z⁻¹) * W [] + C (z⁻¹*p) * W [0] + C (-(z⁻¹*r)) * W [1] +
      C (z⁻¹*p*r) * W [0,1] + C 1 * W [2] := by
    rw [hg]
    simp [node,W]
    ring
  obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le (lowerDegree hp hr hz hg)
  rw [boundary,read_mul hi,divisorP,read_prod hi,graphHom,padded,h,
    hom_add,hom_add,hom_add,hom_add]
  unfold W
  rw [hom_word,hom_word,hom_word,hom_word,hom_word,en,Nat.add_comm 2 n]
  simp [y0,tailY,hd,show List.range 3 = [0,1,2] from rfl,read_atom,liftIndex,slot,
    divForm,pow_add]
  have inv : C z⁻¹ * C z = (1 : RingP K) := by rw [← map_mul,inv_mul_cancel₀ hz,map_one]
  linear_combination -(X (v.1*4)^n * X (v.1*4)^2 * X (v.1*4+1) *
    X (v.1*4+2) * X (v.1*4+3)^2) * inv

section Gluing
variable [NumberField K] {μ : RingP K} (d : Bridge σ α p r z u q s t μ)
include d

theorem Bridge.radical (hv : v ∈ pivots q t) (deg : degreeP (graphP u) = 4)
    (hs : readP α (graphP u) = C (1:K) * (X 0 - 1) * (1 + X 1) + X 2)
    (hg : readP α (graphP q) = node p r z) :
    (Ideal.span {scale (changeV p r z (widthQ q t) v) (readP α (boundary u v))}).radical =
    (Ideal.span {readP α (boundary q v)}).radical := by
  have hs' : readP α (graphP u) = C (1:K) * (X 0 - C (1:K)) * (1 + X 1) + X 2 := by
    simpa only [map_one] using hs
  have hscale : scale (changeV p r z (widthQ q t) v) (readP α (boundary u v)) =
      C (p*r*z*(colT p r z v.2)⁻¹^8) * (X (v.1*4)^2 * divForm p r z v) := by
    rw [R31Shift66.contact d.src.isolated d.ds deg hs']
    simp only [map_mul,map_pow,map_add,map_sub,map_one,scale_X,
      d.normal hv (j := 0) (by decide),d.normal hv (j := 1) (by decide),
      d.normal hv (j := 2) (by decide),d.normal hv (j := 3) (by decide)]
    norm_num [colT,divForm]
    ring
  have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero d.hp d.hr) d.hz)
    (pow_ne_zero 8 (inv_ne_zero (colUnit d.hp d.hr d.hz v.2)))
  have div : (X (v.1*4) : RingP K) ∣ divForm p r z v := by
    unfold divForm
    exact (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans
      (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  rw [hscale,paddedNode d.dst.isolated d.dt d.hp d.hr d.hz hg,
    radScalar hne,radScalar (inv_ne_zero d.hz),paddingRad div,paddingRad div]

theorem Bridge.localData (hv : v ∈ pivots q t) (deg : degreeP (graphP u) = 4)
    (hs : readP α (graphP u) = C (1:K) * (X 0 - 1) * (1 + X 1) + X 2)
    (hg : readP α (graphP q) = node p r z)
    (av : Avoid α (baseI u s v) (Frame α u s v)) :
    LocalData (ideal α (baseI q t v)) (widthQ q t) (dimQ q) (readP α (boundary q v)) := by
  have vs : v ∈ pivots u s := by rwa [d.piv]
  exact (R31Repair67.changeCover d.src d.dst d.cs d.ct vs hv (d.ds.trans d.dt.symm)
    d.width (slotUnit d.hp d.hr d.hz _ v) (d.kernel hv) (d.radical hv deg hs hg) av).1
end Gluing

def multiplier (z : K) : RingP K := C z⁻¹ * X 0 * X 1

theorem multiplierUnit (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (hz : z ≠ 0) (τ : RingP K →+* F) (ht : RingHom.ker τ = ideal α [torusEq q]) :
    τ (multiplier z) ≠ 0 := by
  have h : τ (readP α (torusEq q)) = 0 := by
    rw [← RingHom.mem_ker,ht]
    exact gen α List.mem_cons_self
  rw [torus_read hc,hd,map_sub,map_one,sub_eq_zero] at h
  simp only [productX,show List.range 3 = [0,1,2] from rfl,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,map_mul] at h
  have hh : τ (X 0) ≠ 0 ∧ τ (X 1) ≠ 0 :=
    ⟨fun he => by simp [he] at h,fun he => by simp [he] at h⟩
  have hn : τ (C z⁻¹) ≠ 0 := (map_ne_zero_iff (τ.comp C) (τ.comp C).injective).mpr (inv_ne_zero hz)
  rw [multiplier,map_mul,map_mul]
  exact mul_ne_zero (mul_ne_zero hn hh.1) hh.2

theorem orderedPencil (hd : dimQ q = 3) (p r : K) (hz : z ≠ 0) :
    (lastRows q p r z).map inc =
      (aux12 (X 0) (X 1) (X 2)).map (fun x => multiplier z * scale (changeT p r z) x) := by
  have e : C z⁻¹ * C z = (1 : RingP K) := by rw [← map_mul,inv_mul_cancel₀ hz,map_one]
  have h : multiplier z * (C z * X 2) = X 0 * X 1 * X 2 := by
    unfold multiplier
    linear_combination (X 0 * X 1 * X 2) * e
  simp [lastRows,baseRows,pencil,tensorRows,inc,hd,aux12,changeT,multiplier] at h ⊢
  repeat' apply And.intro
  all_goals first | ring1 | linear_combination -h | linear_combination -(C r * X 1) * h |
    linear_combination -(C p * X 0) * h | linear_combination -(C p * X 0 * C r * X 1) * h

theorem characters (hd : dimQ q = 3) (p r z : K) :
    PowerRow q (baseRows q p r) ∧ PowerRow q (pencil q p r z) := by
  constructor
  · refine ⟨1,?_,0,by simp [inc]⟩
    simp [baseRows,tensorRows]
  refine ⟨_,List.mem_cons_self,1,?_⟩
  simp [inc,hd,productX,show List.range 3 = [0,1,2] from rfl]
  ring

/-- One source encoding suffices. The destination is quantified over every
    encoding with the same ordered readings and Closure, regardless of fit. -/
theorem allPivots [NumberField K] (hi : InputData σ α (ask a)) (hd : dimQ (ask a) = 3)
    (hp : p ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0) (hg : readP α (graphP (ask a)) = node p r z) :
    OnImages α (ask a) (lastRows (ask a) p r z) := by
  obtain ⟨u,hu,du,deg,gs,js⟩ := R31Shift66.normalized hi hd 1
  rw [Nat.cast_one] at gs js
  obtain ⟨s,src,av⟩ := R31Shift66.normalizedMenu hu du deg one_ne_zero gs js
  let q := ask a
  let W := lastRows q p r z
  obtain ⟨h,_,eq,e,cl⟩ := one_encoding hi W
  let t : Spec := ((h,e),[],0)
  have len : h.length = W.length := by simpa using congrArg List.length eq
  have enc : t.1.1.map (readP α) =
      (s.1.1.map (readP α)).map (fun x => multiplier z * scale (changeT p r z) x) := by
    rw [src.ha]
    exact eq.trans (orderedPencil hd p r hz)
  have d : Bridge σ α p r z u q s t (multiplier z) :=
    ⟨hu,hi,du,hd,hp,hr,hz,enc,src.cl,cl,fun _ _ τ ht => multiplierUnit hi.isolated hd hz τ ht⟩
  intro v hb hj I im _
  have hv : v ∈ pivots q t := List.mem_flatMap.mpr
    ⟨v.1,List.mem_range.mpr (hb.trans_eq len.symm),List.mem_map.mpr ⟨v.2,List.mem_range.mpr hj,rfl⟩⟩
  have vs : v ∈ pivots u s := by rwa [d.piv]
  have cov : Avoid α (baseI u s v) (Frame α u s v) := by
    intro J hJ sub
    obtain ⟨l,hl,hn⟩ := av v vs J hJ sub
    exact ⟨l,hl.1.1,hn⟩
  have iden := uniqueImage im (imageIdeal (s := t) hi eq cl hv)
  have data := d.localData hv deg gs hg cov
  have hw : widthQ q t = W.length * (dimQ q + 1) := congrArg (· * (dimQ q + 1)) len
  rw [hw,← iden] at data
  exact data

theorem sameRows [NumberField K] (hi : InputData σ α q) (onI : OnImages α q H) :
    AllEnc α q H := by
  obtain ⟨L,k,τ,ht,all⟩ := independent_base hi
  refine ⟨L,k,τ,ht,?_⟩
  intro h e eq t cl v hv I
  have len : h.length = H.length := by simpa using congrArg List.length eq
  have iden := imageIdeal (H := H) hi eq cl hv
  refine ⟨iden,?_⟩
  intro proper
  obtain ⟨ρ,co,norm,unit,ker⟩ := (all t cl v hv).resolve_left proper
  have tor : τ (readP α (torusEq q)) = 0 := by
    rw [← RingHom.mem_ker,ht]
    exact gen α List.mem_cons_self
  refine ⟨⟨ρ,(ratioIff (s := t) (H := H) hi.isolated eq τ ρ).mpr
    ⟨tor,unit,co,norm⟩,ker⟩,?_⟩
  obtain ⟨hb,hj⟩ := pivot_bound hv
  have hw : widthQ q t = H.length * (dimQ q + 1) := congrArg (· * (dimQ q + 1)) len
  rw [hw]
  exact onI v (hb.trans_eq len) hj I iden proper

/-- On the finite chart discard only a common projective scalar.  The
    centre ideal still contains the fibre parameter, even above b=0. -/
theorem liftedIdeal {R : Type} [CommRing R] (b y t₀ : R) :
    Ideal.span ({t₀,b,b*y} : Set R) = Ideal.span ({t₀,b} : Set R) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl|rfl|h)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    obtain rfl := Set.mem_singleton_iff.mp h
    exact Ideal.mul_mem_right y _ (Ideal.subset_span (by simp))
  apply Ideal.span_mono
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
  tauto

/-- Both charts of the marked line blowup, including inherited orders and
    the new exceptional order. The exceptional graph on the t chart misses
    both b/t=0 and the old branch y=-1. -/
theorem liftedOrders {R : Type} [CommRing R] (e w y : R) (i j : ℕ) :
    (e*w)^i * e^j * (e*w + e*(1+y)) =
      e^(i+j+1) * w^i * (w+1+y) ∧
    e^i * (e*w)^j * (e + e*w*(1+y)) =
      e^(i+j+1) * w^j * (1+w*(1+y)) ∧
    (1+w*(1+y) = 0 → IsUnit w ∧ IsUnit (1+y)) := by
  refine ⟨by ring,by ring,?_⟩
  intro h
  have he : w * (-(1+y)) = 1 := by linear_combination -h
  have hf : (1+y) * (-w) = 1 := by linear_combination -h
  exact ⟨.of_mul_eq_one _ he,.of_mul_eq_one _ hf⟩

theorem projected (h : OnImages α q H) : Correction α q H := by
  refine ⟨Unit,Unit,fun _ => 0,fun _ => ∅,fun _ => H,(),rfl,?_,?_,fun _ _ => h⟩
  · simp
  simp

/-- A single (+1,-1) edge of the pencil: the new difference is zero.
    Keep the uncontracted ratio block, including its redundant y coordinate. -/
theorem pencilCorrection (e : Extend q H G) (onI : OnImages α q G) :
    Correction α q H := by
  let rows : Bool → Rows K q := fun b => if b then G else H
  let E : Bool → Finset (R31Faces66.Edge Bool) := fun b => if b then ∅ else {(true,false)}
  let label : Bool → ℤ := fun b => if b then 1 else -1
  refine ⟨Bool,Bool,label,E,rows,false,rfl,?_,?_,?_⟩
  · intro b x hx
    cases b
    · obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨by decide,by decide⟩
    · simp [E] at hx
  · intro b x hx
    cases b
    · obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨true,e,by simp [R31Faces66.Star,E,label]⟩
    · simp [E] at hx
  intro b h
  cases b
  · simp [E] at h
  exact onI

/-- Paths retain actual row factors. A chain ends only with a correction
    for those same rows. -/
inductive Chain (α : K) (q : Request) : Stage → Rows K q → Prop
  | finish {W} : Correction α q W → Chain α q .done W
  | step {i j W V} : Move i j → Extend q W V → Chain α q j V → Chain α q i W

theorem realizeChain {i : Stage} (h : Chain α q i H) : Tower α q H := by
  let M := {u : Stage × Rows K q // Chain α q u.1 u.2}
  refine ⟨M,fun x => x.val.1,fun x => x.val.2,⟨(i,H),h⟩,rfl,?_,?_⟩
  · rintro ⟨⟨i,W⟩,hj⟩ hn
    change Chain α q i W at hj
    cases hj with
    | finish _ => exact False.elim (hn rfl)
    | @step i j W V m e tail => exact ⟨⟨(j,V),tail⟩,e,m⟩
  rintro ⟨⟨i,W⟩,hj⟩ hd
  change i = .done at hd
  change Chain α q i W at hj
  subst i
  cases hj with
  | finish h => exact h
  | step m _ _ => cases m

theorem stripChain (e : Extend q H G) (onI : OnImages α q G) :
    Chain α q (.monomial [1]) H :=
  .step (.strip [] [] 0) e (.step (.finished [0] rfl) (.inl rfl) (.finish (projected onI)))

theorem resolveNode [NumberField K] (hi : InputData σ α (ask a)) (hd : dimQ (ask a) = 3)
    (hp : p ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0) (hg : readP α (graphP (ask a)) = node p r z) :
    Realized α (ask a) p r z := by
  let W := baseRows (ask a) p r
  let V := lastRows (ask a) p r z
  obtain ⟨pw,pg⟩ := characters hd p r z
  have ext : Extend (ask a) W V := .inr ⟨_,pg,rfl⟩
  have power : PowerRow (ask a) V := powerTensor pw pg
  have hv := allPivots hi hd hp hr hz hg
  have model := realizeChain (stripChain ext hv)
  obtain ⟨_,proj,sim,loc⟩ := towerLaw hi W pw model
  exact ⟨rfl,rfl,pw,pg,ext,power,(powerFree hi.isolated power).2,hv,sameRows hi hv,
    projected hv,model,proj,sim,forgetRatios sim,loc⟩

theorem boxLaw : BoxLaw := by
  intro L k nf β ι a hi hd g bad boxH
  obtain ⟨A,B,U,D,h⟩ := boxH
  rw [h] at bad
  obtain ⟨p,r,z,hp,hr,hz,eq⟩ := classify bad
  exact ⟨p,r,z,hp,hr,hz,h.trans eq,resolveNode hi hd hp hr hz (h.trans eq)⟩

/-- The converse uses no field extension. -/
theorem nodeSingular (hp : p ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0) : Singular (node p r z) := by
  rw [nodeBox]
  let g := box (-z⁻¹) (z⁻¹*p) (-(z⁻¹*r)) (z⁻¹*p*r)
  let S : Finset Power := {0,bX,bY,bXY}
  let w : ℕ → ℤ := fun i => if i = 2 then 1 else 0
  let x : ℕ → K := fun i => if i = 0 then p⁻¹ else if i = 1 then -r⁻¹ else 1
  have sw (e : Power) (he : e ∈ S) : wt w e = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · simp [wt]
    · simp [wt,bX,w]
    · simp [wt,bY,w]
    · unfold wt bXY
      rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
      simp [bX,bY,w]
  obtain ⟨c0,c1,c2,c3,_⟩ := cornerEval (-z⁻¹) (z⁻¹*p) (-(z⁻¹*r)) (z⁻¹*p*r)
  change Singular g
  refine ⟨w,0,S,⟨0,by simp [S]⟩,?_,?_,sw,K,inferInstance,RingHom.id K,x,?_,?_⟩
  · intro e he
    apply mem_support_iff.mpr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp [g,c0,c1,c2,c3,hp,hr,hz]
  · intro e he
    have h : e ∈ S ∨ e = bT := by
      have hm := supportBox _ _ _ _ he
      simp only [S,corners,Finset.mem_insert,Finset.mem_singleton] at hm ⊢
      tauto
    rcases h with h|rfl
    · exact ⟨(sw _ h).ge,fun _ => h⟩
    simp [wt,bT,w]
  · intro i
    unfold x
    split_ifs <;> simp [hp,hr]
  let b := fun e : Power => (RingHom.id K) (g.coeff e) * e.prod (fun i n => x i ^ n)
  have f0 : b 0 = -z⁻¹ := by simp [b,g,c0]
  have f1 : b bX = z⁻¹ := by
    unfold b g
    rw [c1]
    simp [bX,x,hp]
  have f2 : b bY = z⁻¹ := by
    unfold b g
    rw [c2]
    simp [bY,x,hr]
  have f3 : b bXY = -z⁻¹ := by
    unfold b g
    rw [c3,bXY,Finsupp.prod_add_index (by simp) (by intros; rw [pow_add])]
    simp [bX,bY,x]
    field_simp
  have sum (u : Power → K) : ∑ e ∈ S, u e = u 0 + (u bX + (u bY + u bXY)) := by
    obtain ⟨e01,e02,e03,_,e12,e13,_,e23,_,_⟩ := distinct
    simp [S,e01,e02,e03,e12,e13,e23]
  change Dep S b
  constructor
  · rw [sum,f0,f1,f2,f3]
    ring
  intro i
  rw [sum,f0,f1,f2,f3,bXY,Finsupp.add_apply,Finsupp.zero_apply,Nat.cast_zero,Nat.cast_add]
  ring

theorem boxTest {g : RingP K} (hb : InBox g) :
    Singular g ↔ ∃ p r z : K, p ≠ 0 ∧ r ≠ 0 ∧ z ≠ 0 ∧ g = node p r z := by
  obtain ⟨A,B,U,D,rfl⟩ := hb
  refine ⟨classify,?_⟩
  rintro ⟨p,r,z,hp,hr,hz,he⟩
  rw [he]
  exact nodeSingular hp hr hz

/-- Live controls with a symbolic nowhere-defined solver. -/
theorem silence (req : Required silent a) :
    ¬ ∃ j, j ∈ execute silent (serve service) discriminant a := by
  rintro ⟨j,hj⟩
  simp only [R31Walk57.execute,req.2.1,Bool.cond_false] at hj
  obtain ⟨_,hret,_⟩ := Part.mem_bind_iff.mp hj
  obtain ⟨_,_,hn⟩ := Part.mem_bind_iff.mp hret
  exact hn.elim (fun h _ => h)

def lineTwo : Polynomial ℂ := Polynomial.C (Moving.P : ℂ) * Polynomial.X - Polynomial.C 2

theorem sampleClass (L : ℕ) (hl : 0 < L) : IsClassForm (Moving.seq 1 2) L 0
    (Example.bases L) (fun _ => Polynomial.C (L : ℂ) * Polynomial.X - Polynomial.C 2) := by
  obtain ⟨h1,h2,_⟩ := Moving.form L 0 hl
  refine ⟨h1,h2,?_,?_⟩
  · intro i he
    have hx := congrArg (fun q : Polynomial ℂ => q.coeff 0) he
    norm_num at hx
  intro m
  rw [Nat.add_zero,Moving.seq,Int.cast_mul,Example.trace,expPolySum,Fin.sum_univ_two,pow_mul,pow_mul]
  simp [Example.bases,mul_add]

theorem sampleForm : Presented sample (Example.bases Moving.P) (fun _ => lineTwo) := by
  obtain ⟨H,h⟩ := Moving.recurrent 1 2
  exact ⟨4,H,Moving.coeffs,Moving.seq 1 2,0,h,Moving.pos,rfl,sampleClass Moving.P Moving.pos,by decide⟩

theorem sampleRead [NumberField K] (k : ℕ) (hi : InputData σ α (ask (seedState sample k))) :
    let q := ask (seedState sample k)
    dimQ q = 3 ∧ readP α (graphP q) = (C (Moving.P : K)*X 0 - C 2) * (1+X 1) + X 2 := by
  have he : MvPolynomial.map σ (C (Moving.P : K) * X 0 - C 2) =
      Polynomial.eval₂RingHom C (X 0) lineTwo := by
    rw [lineTwo,map_sub,map_sub,map_mul,map_mul,map_X,map_C,map_C,map_natCast,map_ofNat]
    change _ = Polynomial.eval₂ C (X 0) (Polynomial.C (Moving.P : ℂ)) *
      Polynomial.eval₂ C (X 0) Polynomial.X - Polynomial.eval₂ C (X 0) (Polynomial.C 2)
    rw [Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_C]
  have h := R31Faces66.descend sampleForm k hi _ he
  exact ⟨h.1,h.2.1⟩

theorem sampleNode [CharZero K] (m : K) :
    (C m * X 0 - C 2) * (1 + X 1) + X 2 = node (m/2) 1 ((2:K)⁻¹) := by
  have h : C (2:K) * C (m/2) = (C m : RingP K) := by
    rw [← map_mul,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)]
  rw [node,inv_inv,map_one,one_mul]
  linear_combination -(X 0 * (1 + X 1)) * h

theorem liveSample (f : Solver) (k : ℕ) (hk : k < period56 sample) :
    Required f (seedState sample k) ∧ Away (seedState sample k) ∧
    ∀ req : Required f (seedState sample k),
      Bad req ∧ dimQ (ask (seedState sample k)) = 3 ∧ SmallBox req ∧ ¬ Sq req := by
  have req := R31Faces66.requiredPair sampleForm f k hk
  refine ⟨req,?_,?_⟩
  · let o := observed req
    let := o.fld
    let := o.nf
    apply R31Faces66.different o.input
    intro M hm
    rw [(sampleRead k o.input).2]
    simp only [map_add,map_mul,map_sub,eval_C,eval_X,mul_zero,zero_sub,add_zero,
      mul_one,map_one,neg_mul,ne_eq,neg_inj]
    intro e
    have eq : (2:ℕ) = Moving.P * M := Nat.cast_injective (R := o.K) (by rw [Nat.cast_ofNat,Nat.cast_mul,e])
    have lg : 3 ≤ Moving.P :=
      show Nat.factorial 2 + 1 ≤ (torsionBound (Nat.factorial 4)).factorial from
        le_trans (show Nat.factorial 2+1 ≤ Nat.factorial 3 by decide) (Nat.factorial_le (by decide))
    have le := Nat.mul_le_mul lg hm
    rw [← eq] at le
    exact (by decide : ¬ 3 * 1 ≤ 2) le
  intro h
  let o := observed h
  let := o.fld
  let := o.nf
  obtain ⟨hd,hg⟩ := sampleRead k o.input
  refine ⟨?_,hd,?_,?_⟩
  · change Singular (readP o.α (graphP (ask (seedState sample k))))
    rw [hg,sampleNode]
    exact nodeSingular (div_ne_zero (Nat.cast_ne_zero.mpr Moving.pos.ne') (by norm_num))
      one_ne_zero (inv_ne_zero (by norm_num))
  · exact ⟨_,_,_,_,hg.trans ((sampleNode _).trans (nodeBox _ _ _))⟩
  rintro ⟨_,p,_,hp⟩
  have eq := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:o.K))) (hg.symm.trans hp)
  simp only [R31Repair67.square,map_add,map_mul,map_sub,eval_C,eval_X,mul_zero,zero_sub,
    add_zero,mul_one,map_one] at eq
  norm_num at eq

theorem legalCase : LegalCase := by
  have hk := period_pos sample
  obtain ⟨req,aw,all⟩ := liveSample silent 0 hk
  exact ⟨pair_live sampleForm (Example.shape _) rfl,hk,aw,silence req,req,all req⟩

theorem nearCase : NearCase := by
  have hk := period_pos R31Faces66.offGrid
  obtain ⟨req,aw,all⟩ := R31Faces66.observeOffGrid.2 silent 0 hk
  let o := observed req
  let := o.fld
  let := o.nf
  obtain ⟨hd,hg,bad⟩ := all req
  have g : readP o.α (graphP (ask (seedState R31Faces66.offGrid 0))) = node (Moving.P:o.K) 1 1 := by
    simpa only [node,inv_one,map_one,one_mul] using hg
  exact ⟨R31Faces66.observeOffGrid.1,hk,aw,silence req,req,bad,hd,⟨_,_,_,_,g.trans (nodeBox _ _ _)⟩,
    ⟨hd,(Moving.P:o.K),Nat.cast_ne_zero.mpr Moving.pos.ne',hg⟩⟩

section Successor
/-- The two test centres have equations (u(x),y-1) over the ground field.
    The extra coordinate xyt belongs to the lifted ideal (t,u,y-1). -/
def centreU {R : Type} [CommRing R] (closed : Bool) (x : R) := if closed then x^2+1 else x-1
def cuspPoly (K : Type) [Field K] (closed : Bool) : RingP K :=
  X 2 + ((X 1 - 1)^2 - (centreU closed (X 0))^3)
def pointRows (K : Type) [Field K] (q : Request) (closed : Bool) : Rows K q :=
  let x : Small K (dimQ q+1) := X 0
  let y : Small K (dimQ q+1) := X ⟨min 1 (dimQ q),by omega⟩
  let t₀ : Small K (dimQ q+1) := X ⟨min 2 (dimQ q),by omega⟩
  [t₀,centreU closed x,y-1,x*y*t₀]

def exc {R : Type} [CommRing R] (closed : Bool) (k : ℕ) (x y t₀ : R) :=
  [t₀,centreU closed x,y-1,x*y*t₀][k]?.getD 0
def residual {R : Type} [CommRing R] (e w u v : R) := w + e*(v^2 - e*u^3)
def before (closed : Bool) : Stage := if closed then .plane 1 36 (-18) else .plane 1 9 (-9)
def after (closed : Bool) : Stage := if closed then .plane 1 28 (-14) else .plane 1 5 (-7)

theorem centreIdeal {R : Type} [CommRing R] (closed : Bool) (x y t₀ : R) :
    Ideal.span ({t₀,centreU closed x,y-1,x*y*t₀} : Set R) =
    Ideal.span ({t₀,centreU closed x,y-1} : Set R) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl|rfl|rfl|h)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    obtain rfl := Set.mem_singleton_iff.mp h
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  apply Ideal.span_mono
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz ⊢
  tauto

theorem firstStep (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) (closed : Bool) :
    let W := pointRows K q closed
    Move (before closed) (after closed) ∧ PowerRow q W ∧ NoBase α q W ∧
    Extend q [1] W ∧ (Chain α q (after closed) W → Tower α q [1]) := by
  intro W
  have step : Move (before closed) (after closed) := by
    cases closed
    · exact .singular 1 1 2 9 (-9) (by decide) (by decide) (by decide)
    exact closedCentre.2.2.2
  have pw : PowerRow q W := by
    refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)),1,?_⟩
    simp [inc,hd,productX,show List.range 3 = [0,1,2] from rfl]
    ring
  have e : Extend q [1] W := .inr ⟨W,pw,by simp [tensorRows]⟩
  exact ⟨step,pw,(powerFree hc pw).2,e,fun next => realizeChain (.step step e next)⟩

/-- At column zero the ordinary homogeneous polynomial specializes to
    the read graph, even if some of the longest words cancel. -/
theorem finiteRead [NumberField K] (hi : InputData σ α q) (k : ℕ)
    (τ ρ : RingP K →+* F) (co : ∀ c, ρ (C c) = τ (C c))
    (h : ρ (X (slot q (k,0))) = 1)
    (hx : ∀ i < dimQ q, ρ (X (slot q (k,i+1))) = τ (X i)) :
    ρ (readP α (graphHom q (k,0))) = τ (readP α (graphP q)) := by
  rw [graphHom,R31Atlas59.readP,R31Atlas59.readP,map_list_sum,map_list_sum,
    List.map_map,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have eq : a.1.map (fun i => ρ (X (slot q (k,i+1)))) = a.1.map (fun i => τ (X i)) :=
    List.map_congr_left fun i he => hx i ((hi.boundedGraph _ ha).1 _ he)
  simp only [Function.comp_apply,word_eval,map_mul,map_list_prod,List.map_map,
    Function.comp_def,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate,co,h,one_pow,one_mul,eq]

/-- Equations in the literal normalized image ring, before taking radicals.
    The four first-column pivots include the redundant power generator.
    w,u,v are respectively the fibre and two base ratios. -/
def PointEquations (α : K) (q : Request) (closed : Bool) (k : ℕ)
    (I : Ideal (RingP K)) : Prop :=
  let x : RingP K := X (k*4+1)
  let y : RingP K := X (k*4+2)
  let t₀ : RingP K := X (k*4+3)
  let e := exc closed k x y t₀
  let w : RingP K := X 0
  let u : RingP K := X 4
  let v : RingP K := X 8
  X (k*4)-1 ∈ I ∧ t₀-e*w ∈ I ∧ centreU closed x-e*u ∈ I ∧ y-1-e*v ∈ I ∧
    X 12-x*y*w ∈ I ∧
    readP α (graphHom q (k,0)) - e * residual e w u v ∈ I ∧
    readP α (boundary q (k,0)) - x*y*e^2*w * residual e w u v ∈ I

theorem pointEquations [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (closed : Bool) (hg : readP α (graphP q) = cuspPoly K closed)
    {k : ℕ} (hk : k < 4) {I : Ideal (RingP K)}
    (im : ImageIdeal α q (pointRows K q closed) (k,0) I) :
    PointEquations α q closed k I := by
  let W := pointRows K q closed
  let P := entry q W (slot q (k,0))
  have val (L : Type) [Field L] (τ ρ : RingP K →+* L) (pt : Ratio α q W (k,0) τ ρ) :
      let x := ρ (X (k*4+1))
      let y := ρ (X (k*4+2))
      let t₀ := ρ (X (k*4+3))
      let e := exc closed k x y t₀
      let w := ρ (X 0)
      let u := ρ (X 4)
      let v := ρ (X 8)
      ρ (X (k*4)) = 1 ∧ t₀ = e*w ∧ centreU closed x = e*u ∧ y-1 = e*v ∧
        ρ (X 12) = x*y*w ∧
        ρ (readP α (graphHom q (k,0))) = e * residual e w u v ∧
        ρ (readP α (boundary q (k,0))) = x*y*e^2*w * residual e w u v := by
    intro x y t₀ e w u v
    obtain ⟨_,nz,co,prod⟩ := pt
    have len : W.length * (dimQ q + 1) = 16 := by change 4 * (dimQ q + 1) = 16;rw [hd]
    rw [len] at prod
    have h₀ : ρ (X (slot q (k,0))) = 1 :=
      mul_right_cancel₀ nz ((prod _ (by rw [slot,hd];omega)).trans (one_mul _).symm)
    have h : ρ (X (k*4)) = 1 := by simpa only [slot,hd,Nat.add_zero] using h₀
    have hc (i : ℕ) (hh : i < 3) : ρ (X (k*4+(i+1))) = τ (X i) := by
      apply mul_right_cancel₀ nz
      rw [prod _ (by omega),← map_mul]
      apply congrArg τ
      interval_cases k <;> interval_cases i <;>
        simp [W,pointRows,R31Centres67.entry,R31Centres67.segre,slot,hd,show List.range 3 = [0,1,2] from rfl,mul_comm]
    have hx : x = τ (X 0) := hc 0 (by decide)
    have hy : y = τ (X 1) := hc 1 (by decide)
    have ht : t₀ = τ (X 2) := hc 2 (by decide)
    have pe : τ P = e := by
      unfold e
      rw [hx,hy,ht]
      unfold P
      interval_cases k <;> cases closed <;>
        simp [W,pointRows,R31Centres67.entry,R31Centres67.segre,slot,hd,show List.range 3 = [0,1,2] from rfl,exc,inc,centreU]
    have hn : e ≠ 0 := pe ▸ (show τ P ≠ 0 from nz)
    change ∀ i < 16, ρ (X i) * τ P = τ (entry q W i) at prod
    rw [pe] at prod
    have eqT : t₀ = e*w := by
      rw [ht,mul_comm,show w = ρ (X 0) from rfl,prod _ (by decide)]
      simp [W,pointRows,R31Centres67.entry,R31Centres67.segre,hd,inc]
    have eqU : centreU closed x = e*u := by
      rw [hx,mul_comm,show u = ρ (X 4) from rfl,prod _ (by decide)]
      cases closed <;>
        simp [W,pointRows,R31Centres67.entry,R31Centres67.segre,hd,show List.range 3 = [0,1,2] from rfl,inc,centreU]
    have eqV : y-1 = e*v := by
      rw [hy,mul_comm,show v = ρ (X 8) from rfl,prod _ (by decide)]
      simp [W,pointRows,R31Centres67.entry,R31Centres67.segre,hd,show List.range 3 = [0,1,2] from rfl,inc]
    have eqG : ρ (readP α (graphHom q (k,0))) = e * residual e w u v := by
      have hh := finiteRead hi k τ ρ co h₀ (by simp only [hd,slot]; exact hc)
      rw [hh,hg,cuspPoly,map_add,map_sub,map_pow,map_sub,map_one,map_pow,
        show τ (centreU closed (X 0)) = centreU closed x by rw [hx];cases closed <;> simp [centreU],
        ← ht,← hy,eqT,eqV,eqU,residual]
      ring
    refine ⟨h,eqT,eqU,eqV,?_,eqG,?_⟩
    · apply mul_right_cancel₀ hn
      rw [prod _ (by decide),mul_assoc (x*y),mul_comm w e,← eqT,hx,hy,ht]
      simp [W,pointRows,R31Centres67.entry,R31Centres67.segre,hd,show List.range 3 = [0,1,2] from rfl,inc]
    rw [boundary,read_mul hi.isolated,map_mul,eqG,divisorP,read_prod hi.isolated,
      y0,tailY,hd,show List.range 3 = [0,1,2] from rfl]
    simp only [List.map_cons,List.map_nil,read_atom,List.prod_cons,List.prod_nil,mul_one,
      map_mul,slot,hd,Nat.add_zero,h,one_mul]
    change x * (y*t₀) * _ = _
    rw [eqT]
    ring
  unfold PointEquations
  dsimp only
  have transfer (L : Type) [Field L] (τ ρ : RingP K →+* L) (pt : Ratio α q W (k,0) τ ρ) :=
    val L τ ρ pt
  repeat' apply And.intro
  all_goals
    apply (im _).mpr
    intro L kL τ ρ pt
    have H := transfer L τ ρ pt
    dsimp only at H
    obtain ⟨h,h1,h2,h3,h4,h5,h6⟩ := H
    have hu (a : RingP K) : ρ (centreU closed a) = centreU closed (ρ a) := by
      cases closed <;> simp [centreU]
    have he (x y t₀ : RingP K) :
        ρ (exc closed k x y t₀) = exc closed k (ρ x) (ρ y) (ρ t₀) := by
      interval_cases k <;> simp [exc,hu]
    simp only [map_sub,map_one,map_mul,map_pow,residual,map_add,hu,he,sub_eq_zero]
    first | exact h | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
end Successor

/-- An explicit torus point witnesses properness at all sixteen pivots.
    This test is independent of any hypothesis on the graph. -/
theorem pointNonempty [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (closed : Bool) (k j : ℕ) (hk : k < 4) (hj : j < 4)
    (I : Ideal (RingP K)) (im : ImageIdeal α q (pointRows K q closed) (k,j) I) :
    (1 : RingP K) ∉ I := by
  let a : ℕ → K := fun i => if i < 2 then 2 else if i = 3 then (4:K)⁻¹ else 1
  let τ : RingP K →+* K := MvPolynomial.eval a
  let W := pointRows K q closed
  have tor : τ (readP α (torusEq q)) = 0 := by
    rw [torus_read hi.isolated,hd]
    norm_num [τ,a,productX,show List.range 3 = [0,1,2] from rfl]
  have ne : τ (R31Centres67.entry q W (slot q (k,j))) ≠ 0 := by
    interval_cases k <;> interval_cases j <;> cases closed <;>
      norm_num [τ,a,W,pointRows,R31Centres67.entry,R31Centres67.segre,slot,hd,
        show List.range 3 = [0,1,2] from rfl,centreU,inc]
  let ρ : RingP K →+* K := MvPolynomial.eval
    (fun i => τ (R31Centres67.entry q W i) / τ (R31Centres67.entry q W (slot q (k,j))))
  have pt : Ratio α q W (k,j) τ ρ := by
    refine ⟨tor,ne,fun b => by simp [ρ,τ],?_⟩
    intro i _
    rw [show ρ (X i) = _ by unfold ρ;rw [eval_X],div_mul_cancel₀ _ ne]
  intro one
  exact one_ne_zero ((map_one ρ).symm.trans ((im 1).mp one K τ ρ pt))

theorem cutTest [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (closed : Bool) (hg : readP α (graphP q) = cuspPoly K closed) :
    ∃ h e : Polys, let s : Spec := ((h,e),[],0)
      Closure α q s ∧ s.1.1.map (readP α) = (pointRows K q closed).map inc ∧
      ∀ k < 4, ∀ j < 4, let I := ideal α (baseI q s (k,j))
        ImageIdeal α q (pointRows K q closed) (k,j) I ∧ (1 : RingP K) ∉ I ∧
          (j = 0 → PointEquations α q closed k I) := by
  obtain ⟨h,_,eq,e,cl⟩ := one_encoding hi (pointRows K q closed)
  have len : h.length = 4 := by simpa [pointRows] using congrArg List.length eq
  refine ⟨h,e,cl,eq,?_⟩
  intro k hk j hj I
  let s : Spec := ((h,e),[],0)
  have hv : (k,j) ∈ pivots q s := List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr (hk.trans_eq len.symm),List.mem_map.mpr
      ⟨j,List.mem_range.mpr (by rw [hd];exact hj),rfl⟩⟩
  have img := imageIdeal (s := s) (H := pointRows K q closed) hi eq cl hv
  refine ⟨img,pointNonempty hi hd closed k j hk hj I img,?_⟩
  rintro rfl
  exact pointEquations hi hd closed hg hk img

/-- A K-closed point over a number field is a full orbit. The genus update
    uses the actual count of its points over the algebraic closure. -/
theorem orbitMove [NumberField K] (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
    (b m : ℕ) (s k : ℤ) (hm : 2 ≤ m)
    (lower : 0 ≤ (s - (Module.finrank K E:ℤ)*m^2) + (k + (Module.finrank K E:ℤ)*m) + 2*b) :
    let δ := Fintype.card (E →ₐ[K] AlgebraicClosure K)
    let s' := s - (δ:ℤ)*m^2
    let k' := k + (δ:ℤ)*m
    δ = Module.finrank K E ∧ Move (.plane b s k) (.plane b s' k') ∧
    s + k + 2*(b:ℤ) - (s' + k' + 2*b) = (δ:ℤ)*m*((m:ℤ)-1) ∧
    cost (.plane b s' k') < cost (.plane b s k) := by
  dsimp only
  rw [AlgHom.card]
  have step := Move.singular b (Module.finrank K E) m s k (Module.finrank_pos) hm lower
  exact ⟨rfl,step,orbitDrop _ _ _ _ _,((decreases step).resolve_left (lt_irrefl _)).2⟩

/-- Remove the coordinate support first, then reduce. This definition uses
    vanishing at all primes on the open torus and contracts back to the base. -/
def reducedAway {R : Type} [CommRing R] (c f : R) : Ideal R :=
  ⨅ J : Ideal R, ⨅ (_ : J.IsPrime), ⨅ (_ : c ∉ J), ⨅ (_ : f ∈ J), J

theorem deleteFirst {R : Type} [CommRing R] (c f u : R) (n k : ℕ)
    (hu : u ∣ c^n) : reducedAway c (u*f^(k+1)) = reducedAway c f := by
  have iffAt (J : Ideal R) (prime : J.IsPrime) (out : c ∉ J) :
      u*f^(k+1) ∈ J ↔ f ∈ J := by
    have h : u ∉ J := fun hm => out (prime.mem_of_pow_mem n (J.mem_of_dvd hu hm))
    exact ⟨fun he => prime.mem_of_pow_mem _ ((prime.mem_or_mem he).resolve_left h),
      fun he => J.mul_mem_left _ (by rw [pow_succ];exact J.mul_mem_left _ he)⟩
  ext x
  simp only [reducedAway,Ideal.mem_iInf]
  exact ⟨fun h J p o he => h J p o ((iffAt J p o).mpr he),
    fun h J p o he => h J p o ((iffAt J p o).mp he)⟩

theorem deletePadding (p r : K) (n : ℕ) (h x y : RingP K) :
    reducedAway (h*x*y) (h^n * ((C p*x-h)*(h+C r*y))) =
      reducedAway (h*x*y) ((C p*x-h)*(h+C r*y)) := by
  simpa only [zero_add,pow_one] using
    (deleteFirst (h*x*y) ((C p*x-h)*(h+C r*y)) (h^n) n 0
      (pow_dvd_pow_of_dvd ((dvd_mul_right _ _).trans (dvd_mul_right _ _)) n))

/-- The unresolved terminal test uses only finite polynomial rings at
    closed points of a single ratio calculation over one torus field. -/
def Fibres (α : K) (q : Request) (W : Rows K q) : Prop :=
  ∃ (L : Type) (_ : Field L) (τ : RingP K →+* L), RingHom.ker τ = ideal α [torusEq q] ∧
    ∀ v : Pivot, v.1 < W.length → v.2 < dimQ q+1 →
      τ (entryAt (W.map inc) (dimQ q) (slot q v)) ≠ 0 →
      let m := W.length * (dimQ q+1)
      let ρ := R31Repair67.ratio τ (W.map inc) (dimQ q) (slot q v)
      ∃ b : Small K m, inc b = readP α (boundary q v) ∧
        R31Repair67.CrossingFibers (RingHom.ker (finiteMap ρ m)) (dimQ q) b

theorem terminal [NumberField K] (hi : InputData σ α q) (fib : Fibres α q H) :
    OnImages α q H ∧ AllEnc α q H := by
  suffices onI : OnImages α q H from ⟨onI,sameRows hi onI⟩
  obtain ⟨L,k,τ,ht,localize⟩ := fib
  obtain ⟨h,_,eq,e,cl⟩ := one_encoding hi H
  let s : Spec := ((h,e),[],0)
  have len : h.length = H.length := by simpa using congrArg List.length eq
  intro v ha hj I im proper
  have hv : v ∈ pivots q s := List.mem_flatMap.mpr
    ⟨v.1,List.mem_range.mpr (ha.trans_eq len.symm),List.mem_map.mpr ⟨v.2,List.mem_range.mpr hj,rfl⟩⟩
  have iden := uniqueImage im (imageIdeal (s := s) hi eq cl hv)
  rw [iden] at proper ⊢
  have hn : U τ α q s (slot q v) ≠ 0 :=
    fun hz => proper (empty_pivot hi.isolated ht cl hv hz).1
  have nz := hn
  have lt : slot q v < widthQ q s := by simpa only [embed_len] using at_slot hv
  have ew : s.1.1.map (readP α) = H.map inc := eq
  rw [U,atT,entry_read hi.isolated lt,ew] at nz
  obtain ⟨b,hb,hf⟩ := localize v ha hj nz
  have ker := (R31Repair67.imageKernel hi ht cl hv hn).1
  rw [ew] at ker
  have w : widthQ q s = H.length * (dimQ q+1) := congrArg (· * (dimQ q+1)) len
  have ff := base_fits cl hv
  rw [w] at ff ker
  rw [← hb]
  exact R31Repair67.conormal hi ff (fun z => by rw [ker];rfl) hf

/-- The exceptional correction keeps both orders. Only terminal finite
    fibres must be supplied. There is no requested list of normalized tapes. -/
def Pairs (α : K) (q : Request) (W : Rows K q) : Prop :=
  ∃ (V Λ : Type) (orders : Λ → ℕ × ℕ) (edges : V → Finset (R31Faces66.Edge Λ))
    (rows : V → Rows K q) (start : V),
    let val := fun i => ((orders i).1 : ℤ) - (orders i).2
    rows start = W ∧
    (∀ x, ∀ e ∈ edges x, (orders e.2).1 < (orders e.2).2 ∧ (orders e.1).2 < (orders e.1).1) ∧
    (∀ x, ∀ e ∈ edges x, ∃ y, Extend q (rows x) (rows y) ∧
      R31Faces66.Star val (edges x) (edges y) e) ∧
    (∀ x, edges x = ∅ → Fibres α q (rows x))

theorem correct [NumberField K] (hi : InputData σ α q) (hp : Pairs α q H) :
    Correction α q H := by
  obtain ⟨V,Λ,o,e,w,x,rfl,sign,step,stop⟩ := hp
  refine ⟨V,Λ,fun i => ((o i).1:ℤ) - (o i).2,e,w,x,rfl,?_,step,?_⟩
  · intro y a ha
    obtain ⟨neg,pos⟩ := sign y a ha
    dsimp
    omega
  exact fun y he => (terminal hi (stop y he)).1

def Initial (α : K) (q : Request) (P : Stage → Rows K q → Prop) : Prop :=
  (∀ c, readP α (graphP q) = cuspPoly K c → P (after c) (pointRows K q c)) ∧
  ((∀ c, readP α (graphP q) ≠ cuspPoly K c) → ∃ i W, PowerRow q W ∧ P i W)
def Successors (q : Request) (P : Stage → Rows K q → Prop) : Prop :=
  ∀ i W, P i W → i ≠ .done → ∃ j V, Move i j ∧ Extend q W V ∧ P j V
def Surface (α : K) (q : Request) : Prop :=
  ∃ P : Stage → Rows K q → Prop, Initial α q P ∧ Successors q P ∧
    ∀ W, P .done W → Pairs α q W

theorem inductChain [NumberField K] (hi : InputData σ α q)
    {P : Stage → Rows K q → Prop} (step : Successors q P)
    (stop : ∀ W, P .done W → Pairs α q W) {i : Stage} (h : P i H) :
    Chain α q i H := by
  let M := {a : Stage × Rows K q // P a.1 a.2}
  let phase : M → Stage := fun a => a.val.1
  let rows : M → Rows K q := fun a => a.val.2
  let blow := fun x y => Extend q (rows x) (rows y) ∧ Move (phase x) (phase y)
  let start : M := ⟨(i,H),h⟩
  have next (x : M) (ne : phase x ≠ Stage.done) :
      ∃ y, blow x y ∧ Move (phase x) (phase y) := by
    obtain ⟨j,V,m,e,hv⟩ := step _ _ x.property ne
    exact ⟨⟨(j,V),hv⟩,⟨e,m⟩,m⟩
  obtain ⟨y,path,done⟩ := descent phase blow next start
  have pull (x y : M) (u : Relation.ReflTransGen blow x y) :
      Chain α q (phase y) (rows y) → Chain α q (phase x) (rows x) := by
    induction u with
    | refl => exact id
    | tail _ last ih => exact fun h => ih (.step last.2 last.1 h)
  apply pull start y path
  have hy : P (phase y) (rows y) := y.property
  rw [done] at hy ⊢
  exact .finish (correct hi (stop _ hy))

theorem surfaceModel [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (surface : Surface α q) : ∃ W : Rows K q, PowerRow q W ∧ Tower α q W := by
  obtain ⟨P,⟨test,other⟩,step,stop⟩ := surface
  by_cases ht : ∃ c, readP α (graphP q) = cuspPoly K c
  · obtain ⟨c,hc⟩ := ht
    have first := firstStep hi.isolated hd c
    exact ⟨[1],⟨1,List.mem_cons_self,0,by simp [inc]⟩,
      first.2.2.2.2 (inductChain hi step stop (test c hc))⟩
  obtain ⟨i,W,hw,init⟩ := other (not_exists.mp ht)
  exact ⟨W,hw,realizeChain (inductChain hi step stop init)⟩

/-- Restrict the remaining geometric input to nonzero, non-multiaffine
    base polynomials in the very same reading. -/
def SurfaceInput : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → readP o.α (ask a).2.2.2.1.1 ≠ 0 → Surface o.α (ask a)

theorem zeroBox (hd : dimQ q = 3) (act : Actual α q) (hz : readP α q.2.2.2.1.1 = 0) :
    InBox (readP α (graphP q)) := by
  refine ⟨0,0,0,0,?_⟩
  rw [act.2.2.2.1,hz,hd]
  simp [box]

theorem boxModel [NumberField K] (hi : InputData σ α (ask a)) (hd : dimQ (ask a) = 3)
    (bad : Singular (readP α (graphP (ask a)))) (sm : InBox (readP α (graphP (ask a)))) :
    ∃ W : Rows K (ask a), PowerRow (ask a) W ∧ Tower α (ask a) W ∧ Correction α (ask a) W := by
  obtain ⟨p,r,z,_,_,_,_,_,_,pw,_,e,_,_,onI,_,_,tower,_⟩ := boxLaw hi hd bad sm
  exact ⟨_,pw,tower,pencilCorrection e onI⟩

theorem supply (geo : SurfaceInput) : Supplier := by
  intro f a aw st req bad hd ns o act
  let := o.fld
  let := o.nf
  by_cases sm : SmallBox req
  · obtain ⟨W,h,t,_⟩ := boxModel o.input hd bad sm
    exact ⟨W,h,t⟩
  exact surfaceModel o.input hd (geo f a aw st req bad hd ns sm act
    (fun h => sm (zeroBox hd act h)))

theorem fromSupplier (models : Supplier) : Target := by
  intro f a aw st req bad hd ns
  let o := observed req
  let := o.fld
  let := o.nf
  obtain ⟨W,pw,tower⟩ := models f a aw st req bad hd ns (actual o.input)
  exact (projectionLaw o.input).1.mp (towerLaw o.input W pw tower).2.1

theorem boxAt (req : Required f a) (bad : Bad req) (hd : dimQ (ask a) = 3) (sm : SmallBox req) :
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a) ∧ Here req := by
  let o := observed req
  let := o.fld
  let := o.nf
  obtain ⟨W,pw,_,corr⟩ := boxModel o.input hd bad sm
  have t := realizeChain (Chain.finish corr)
  obtain ⟨_,_,sim,loc⟩ := towerLaw o.input W pw t
  exact ⟨forgetRatios sim,loc⟩

theorem sampleSolved (f : Solver) (k : ℕ) (hk : k < period56 sample)
    (req : Required f (seedState sample k)) :
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask (seedState sample k)) ∧
    Here req ∧ ¬ Sq req := by
  obtain ⟨bad,hd,sm,ns⟩ := (liveSample f k hk).2.2 req
  exact ⟨(boxAt req bad hd sm).1,(boxAt req bad hd sm).2,ns⟩

theorem outsideIff : Outside ↔ Target := by
  constructor
  · intro out f a aw st req bad hd ns
    by_cases sm : SmallBox req
    · exact (boxAt req bad hd sm).1
    exact out f a aw st req bad hd ns sm
  exact fun h f a aw st req bad hd ns _ => h f a aw st req bad hd ns

theorem joint : Joint := by
  intro t f a aw st req bad hd
  by_cases sq : Sq req
  · exact (R31Repair67.sqHere req sq).1
  exact t f a aw st req bad hd sq

theorem planeIff : Outside ↔ PlaneFallback :=
  ⟨fun h => joint (outsideIff.mp h),fun h f a aw st req b d _ _ => h f a aw st req b d⟩

theorem consumer : Consumer := by
  intro h sp
  exact R31Centres67.application ⟨roots (joint h) sp,children (joint h) sp⟩

theorem endUse : EndUse := by
  intro h sp good ro ch hs
  exact (consumer h sp (R31Faces66.criterion good) ro ch hs).1.2.2.2

theorem strongest (out : Outside) (sp : SplitFallback) (crit : Criterion)
    (ro : HighRoots) (ch : HighChildren) (hs : solveSpec) : R31ShiftFreeze66.Full :=
  consumer (outsideIff.mp out) sp crit ro ch hs

theorem fromSurface (geo : SurfaceInput) : PlaneFallback := joint (fromSupplier (supply geo))

theorem controls : LegalCase ∧ NearCase ∧ Cusp ∧ ClosedCentre :=
  ⟨legalCase,nearCase,cusp,closedCentre⟩

theorem reduction : (Supplier → Target) ∧ (Outside ↔ Target) ∧ Joint :=
  ⟨fromSupplier,outsideIff,joint⟩

theorem zeroExcluded (hd : dimQ q = 3) (act : Actual α q)
    (bad : Singular (readP α (graphP q))) : readP α q.2.2.2.1.1 ≠ 0 := by
  intro hz
  have eq : readP α (graphP q) = box (0:K) 0 0 0 := by
    rw [act.2.2.2.1,hz,hd]
    simp [box]
  rw [eq] at bad
  exact (rankOneFace bad).1 rfl

theorem alreadyDone [NumberField K] (hi : InputData σ α q) (power : PowerRow q H)
    (fib : Fibres α q H) : Tower α q H ∧ AllEnc α q H ∧ ProjectiveData α q := by
  obtain ⟨onI,all⟩ := terminal hi fib
  have tower := realizeChain (Chain.finish (projected onI))
  exact ⟨tower,all,forgetRatios (towerLaw hi H power tower).2.2.1⟩

/-- The degree-two centre as a field, not two independent rational centres. -/
def quadraticU : Polynomial ℚ := Polynomial.X^2 + Polynomial.C 1

theorem quadraticIrred : Irreducible quadraticU := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [quadraticU,Polynomial.natDegree_X_pow_add_C]
    decide
  intro x hx
  apply closedCentre.1 x
  simpa [Polynomial.IsRoot.def,quadraticU] using hx

theorem quadraticOrbit :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : FiniteDimensional ℚ E) (x : E),
      x^2+1 = 0 ∧ (2*x)*(-x/2) = 1 ∧ Module.finrank ℚ E = 2 ∧
      Fintype.card (E →ₐ[ℚ] AlgebraicClosure ℚ) = 2 ∧
      Move (before true) (after true) ∧ cost (before true) - cost (after true) = 4 := by
  let : Fact (Irreducible quadraticU) := ⟨quadraticIrred⟩
  let E := AdjoinRoot quadraticU
  let pb := AdjoinRoot.powerBasis quadraticIrred.ne_zero
  let : FiniteDimensional ℚ E := Module.Finite.of_basis pb.basis
  have dim : Module.finrank ℚ E = 2 := by
    rw [show Module.finrank ℚ E = pb.dim from pb.finrank]
    exact Polynomial.natDegree_X_pow_add_C
  let x : E := AdjoinRoot.root quadraticU
  have hx : x^2+1 = 0 := by
    have he := AdjoinRoot.mk_self (f := quadraticU)
    change AdjoinRoot.mk quadraticU (Polynomial.X^2 + Polynomial.C (1:ℚ)) = 0 at he
    rw [map_add,map_pow,AdjoinRoot.mk_X,map_one,map_one] at he
    exact he
  have orb := orbitMove (K := ℚ) E 1 2 36 (-18) (by decide) (by rw [dim];decide)
  dsimp only at orb
  have hδ := orb.1.trans dim
  rw [hδ] at orb
  exact ⟨E,inferInstance,inferInstance,inferInstance,x,hx,
    (conjugateChart x 1 0 0 (by ring)).2 hx,dim,hδ,orb.2.1,by decide⟩

/-- Tracing the strict curve on the first and second base charts shows
    the contact order 2 survives the first tangent blowup as 1+1. -/
theorem tangentTrace {R : Type} [CommRing R] [IsDomain R] (w a b : R) (hw : w ≠ 0) :
    (w^2-w*a = 0 ↔ a = w) ∧ (w-w*b = 0 ↔ b = 1) ∧
    (w^2 : R) = w*w ∧ residual w 0 1 a = w*(a^2-w) ∧
    w * (w*b) * (w-w*b) = w * (w^2*b*(1-b)) := by
  refine ⟨?_,?_,by ring,by simp [residual],by ring⟩
  · rw [sq,sub_eq_zero,mul_right_inj' hw,eq_comm]
  rw [sub_eq_zero,eq_comm]
  exact ⟨fun h => mul_left_cancel₀ hw (h.trans (mul_one _).symm),by rintro rfl;rw [mul_one]⟩

end R31Plane68
end
