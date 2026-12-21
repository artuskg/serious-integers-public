import R31Plan64
import R31Corner63
import R31Pivots63
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31General64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {l : Site} {τ : RingP K →+* F} {i : Patch F}

open R31Model59 TrivSqZeroExt

def rep (j : ℕ) (z : RingP K) : RingP K →+* RingP K :=
  eval₂Hom C (fun k => if k = j then z else X k)

@[simp] theorem repX (j k : ℕ) (z : RingP K) :
    rep j z (X k) = if k = j then z else X k := by simp [rep]

@[simp] theorem repC (j : ℕ) (z : RingP K) (a : K) :
    rep j z (C a) = C a := by simp [rep]

theorem factor (j : ℕ) (z w : RingP K) : ∃ b, w = rep j z w + (X j-z)*b := by
  induction w using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp⟩
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,by rw [map_add]; linear_combination hx + hy⟩
  | mul_X a k h =>
    obtain ⟨x,hx⟩ := h
    by_cases e : k = j
    · subst k
      refine ⟨x*X j + rep j z a,?_⟩
      rw [map_mul,repX,ite_eq_left rfl]
      linear_combination X j * hx
    refine ⟨x*X k,?_⟩
    rw [map_mul,repX,ite_eq_right e]
    linear_combination X k * hx

theorem atRep {A : Type} [CommRing A] (r : RingP K →+* A)
    (j : ℕ) (z : RingP K) (h : r (X j) = r z) (w : RingP K) :
    r (rep j z w) = r w := by
  obtain ⟨b,hb⟩ := factor j z w
  exact (by simpa only [map_add,map_mul,map_sub,h,sub_self,zero_mul,add_zero] using
    (congrArg r hb).symm)

def swing (p m : K) : RingP K := -(C p * (X 1 - C m) * (1 + X 2))

theorem swing_ne (p m : K) (hp : p ≠ 0) : swing p m ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun j => if j = 1 then m+1 else 0)) h
  simp [swing,hp] at he

theorem head_eq [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (cl : Closure α q s) (hlen : s.1.1.length = 1)
    (hunit : ∀ (L : Type) (_ : Field L) (t : RingP K →+* L),
      RingHom.ker t = ideal α [torusEq q] → t (readP α (getP s.1.1 0)) ≠ 0) :
    ideal α (baseI q s (0,0)) = RingHom.ker (rep 0 (1 : RingP K)) := by
  let D := productX K (dimQ q)
  let L := FractionRing (RingP K)
  let j := algebraMap (RingP K) L
  have hj : Function.Injective j := IsFractionRing.injective _ _
  let t := ins j (dimQ q) D
  have ht : RingHom.ker t = ideal α [torusEq q] := by
    have hd' : D ≠ 0 := by
      intro he
      have h := congrArg (MvPolynomial.eval (fun _ : ℕ => (1:K))) he
      simp [D,productX,map_list_prod,List.map_map,Function.comp_def,List.map_const'] at h
    have hf : t D = j D := by
      simp [t,D,hd,productX,show List.range 3 = [0,1,2] from rfl,ins_X]
    have hn := (map_ne_zero_iff j hj).mpr hd'
    refine le_antisymm (inverse_kernel j _ D hn _ ?_ ?_) ?_
    · intro x hx
      rw [RingHom.mem_ker,map_eq_zero_iff _ hj] at hx
      rw [hx];exact zero_mem _
    · rw [show D * X (dimQ q) - 1 = readP α (torusEq q) from (torus_read hi.isolated).symm]
      exact gen α List.mem_cons_self
    apply (below_ideal _ _ _).mpr
    intro p h
    obtain rfl := List.mem_singleton.mp h
    rw [RingHom.mem_ker,torus_read hi.isolated,map_sub,map_mul,map_one,hf]
    simp [t,ins_X,mul_inv_cancel₀ hn]
  let pr := eval₂Hom (C : K →+* RingP K) (coordP K)
  let r := j.comp pr
  have h0 : 0 < s.1.1.length := by omega
  have hv : (0,0) ∈ pivots q s := by simp [pivots,hlen]
  have hv0 : slot q (0,0) = 0 := by simp [slot]
  have hvj (k) (hk : k < dimQ q+1) :
      U t α q s k = t (readP α (getP s.1.1 0)) * t (coordP K k) := by
    have H := column hi.isolated h0 hk
    simp only [slot,Nat.zero_mul,Nat.zero_add] at H
    rw [U,atT,H,map_mul]
  have hU : U t α q s (slot q (0,0)) = t (readP α (getP s.1.1 0)) := by
    rw [hv0,hvj _ (Nat.zero_lt_succ _),coordP,map_one,mul_one]
  have hn := hU.symm ▸ hunit L inferInstance t ht
  have hC (k : K) : r (C k) = t (C k) := by simp [r,pr,t]
  have hX (k) (hk : k < widthQ q s) : r (X k) * U t α q s (slot q (0,0)) = U t α q s k := by
    rw [widthQ,hlen,one_mul] at hk
    rw [hU,hvj k hk,mul_comm]
    have h : r (X k) = t (coordP K k) := by
      cases k with
      | zero => simp [r,pr,coordP]
      | succ k => simp [r,pr,coordP,t,ins_X,(Nat.lt_of_succ_lt_succ hk).ne]
    rw [h]
  have sub := (saturated hi ht cl hv hn hC hX).1
  have re : (rename Nat.succ).toRingHom.comp pr = rep 0 (1 : RingP K) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [pr]
    intro k;cases k <;> simp [pr,coordP]
  apply le_antisymm
  · intro w hw
    have hz : pr w = 0 := (map_eq_zero_iff j hj).mp (RingHom.mem_ker.mp (sub hw))
    rw [RingHom.mem_ker,← re,RingHom.comp_apply,hz,map_zero]
  have h : X 0 - (1 : RingP K) ∈ ideal α (baseI q s (0,0)) := by
    have e := gen α (ps := baseI q s (0,0)) List.mem_cons_self
    rwa [read_sub,read_atom,read_one,hv0] at e
  intro w hw
  obtain ⟨b,hb⟩ := factor 0 1 w
  rw [RingHom.mem_ker] at hw
  rw [hb,hw,zero_add]
  exact Ideal.mul_mem_right _ _ h

theorem contact_eq (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (hl : degreeP (graphP q) = 4) (p m : K)
    (hg : readP α (graphP q) = C p * (X 0 - C m) * (1 + X 1) + X 2) :
    rep 0 1 (readP α (boundary q (0,0))) = X 1 * X 2 * X 3 * (X 3 - swing p m) := by
  let W : Words → RingP K := fun w => (w.map X).prod
  have h : readP α (graphP q) =
      C p * W [0] + C (-(p*m)) * W [] + C p * W [0,1] + C (-(p*m)) * W [1] + C 1 * W [2] := by
    rw [hg];simp [W];ring
  rw [boundary,read_mul hc,divisorP,read_prod hc,graphHom,padded,hl,h,
    hom_add,hom_add,hom_add,hom_add]
  unfold W
  rw [hom_word,hom_word,hom_word,hom_word,hom_word]
  simp [y0,tailY,hd,show List.range 3 = [0,1,2] from rfl,read_atom,liftIndex,slot,swing]
  ring

def pr (K : Type) [Field K] := rep 0 (1 : RingP K)
def branch (z : RingP K) := (rep 3 z).comp (pr K)

theorem site_map (hc : Isolates (fieldQ q) (σ α))
    (he : ideal α (baseI q s (0,0)) = RingHom.ker (pr K))
    (hw : widthQ q s = 4) (a : Frame α q s (0,0) l)
    (r : RingP K →+* F) (h : r (X 0) = 1) (hn : r (readP α l.1.1) ≠ 0) :
    ideal α (siteI q s (0,0) l) ≤ RingHom.ker (ins r 4 (readP α l.1.1)) := by
  let d := readP α l.1.1
  apply (below_ideal _ _ _).mpr
  intro w hmem
  rw [RingHom.mem_ker]
  rcases List.mem_cons.mp hmem with rfl|h'
  · have fit := a.ambient _ List.mem_cons_self
    rw [inverseEq,read_sub,read_mul hc,read_atom,read_one,hw,map_sub,map_mul,map_one,
      ins_read r _ (le_of_eq hw) fit,ins_X,ite_eq_left rfl,mul_inv_cancel₀ hn,sub_self]
  have hh := gen α (ps := baseI q s (0,0)) h'
  rw [he,RingHom.mem_ker,pr] at hh
  rw [← atRep (ins r 4 d) 0 1 (by simp [ins_X,h]) _,hh,map_zero]

theorem branch_row (hc : Isolates (fieldQ q) (σ α))
    (he : ideal α (baseI q s (0,0)) = RingHom.ker (pr K))
    (hw : widthQ q s = 4) (a : Frame α q s (0,0) l)
    (p m : K) (hB : pr K (readP α (boundary q (0,0))) =
      X 1 * X 2 * X 3 * (X 3 - swing p m))
    (hn : MvPolynomial.eval (atCollision m) (readP α l.1.1) ≠ 0)
    (z : RingP K) (hz : z = 0 ∨ z = swing p m) :
    ∃ b ∈ l.2.1.1, branch z (readP α b) = 0 := by
  let L := FractionRing (RingP K)
  let j := algebraMap (RingP K) L
  have hj : Function.Injective j := IsFractionRing.injective _ _
  let r := j.comp (branch z)
  have hr : r (X 0) = 1 := by simp [r,branch,pr]
  let d := readP α l.1.1
  let ev0 := MvPolynomial.eval (atCollision m)
  have hz0 : ev0 (X 3) = ev0 z := by
    rcases hz with rfl|rfl <;> simp [ev0,atCollision,swing]
  have hd : r d ≠ 0 := by
    intro h
    have e : branch z d = 0 := (map_eq_zero_iff j hj).mp h
    apply hn
    change ev0 d = 0
    have g := congrArg ev0 e
    rwa [branch,RingHom.comp_apply,atRep ev0 3 _ hz0,pr,atRep ev0 0 1 (by simp [ev0,atCollision]),
      map_zero] at g
  let u := ins r 4 d
  have base := site_map hc he hw a r hr hd
  have hb : u (readP α (boundary q (0,0))) = 0 := by
    rw [← atRep u 0 1 (by simp [u,ins_X,hr]) _,← show pr K = rep 0 (1 : RingP K) from rfl,hB]
    have hix (k : ℕ) (hk : k ≠ 4) : u (X k) = r (X k) := by simp [u,ins_X,hk]
    have hci (c : K) : u (C c) = r (C c) := ins_C _ _ _ _
    simp only [swing,map_mul,map_sub,map_neg,map_add,map_one,hci,hix 1 (by decide),
      hix 2 (by decide),hix 3 (by decide)]
    rcases hz with rfl|rfl <;> simp [r,branch,pr,swing]
  have sub : ideal α (boundary q (0,0) :: siteI q s (0,0) l) ≤ RingHom.ker u := by
    apply (below_ideal _ _ _).mpr
    intro w h
    rcases List.mem_cons.mp h with rfl|h
    · exact RingHom.mem_ker.mpr hb
    exact base (gen _ h)
  have red := RingHom.mem_ker.mp (a.support _ (RingHom.ker_isPrime u) sub)
  rw [reducedP,read_prod hc,map_list_prod,List.prod_eq_zero_iff] at red
  obtain ⟨w,hw',h⟩ := List.mem_map.mp red
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hw'
  have fit := a.ambient b (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hb')))
  change ins r 4 d (readP α b) = 0 at h
  rw [ins_read r d (le_of_eq hw) fit] at h
  exact ⟨b,hb',(map_eq_zero_iff j hj).mp h⟩

def slope (m : K) (y : ℕ → K) (b : RingP K) :=
  (aeval (tangent (atCollision m) y) b).snd

theorem row_slope (p m : K) (z : RingP K) (hz : z = 0 ∨ z = swing p m)
    (b : RingP K) (h : branch z b = 0) :
    ∃ c : K, (∀ y : ℕ → K, y 0 = 0 → slope m y b = y 3 * c) ∧
      (z = 0 → branch (swing p m) b = 0 → p ≠ 0 → c = 0) := by
  obtain ⟨u,hu⟩ := factor 3 z (pr K b)
  change rep 3 z (pr K b) = 0 at h
  rw [h,zero_add] at hu
  let e := MvPolynomial.eval (atCollision m)
  refine ⟨e u,?_,?_⟩
  · intro y hy
    let a := aeval (R := K) (tangent (atCollision m) y)
    have h0 : a (X 0) = a (1 : RingP K) := by
      rw [aeval_X,map_one]; exact TrivSqZeroExt.ext (by simp [atCollision]) (by simpa using hy)
    have he : (a u).fst = e u := by
      clear hu
      induction u using MvPolynomial.induction_on with
      | C c => simp [a,e];rfl
      | add x t hx ht => rw [map_add,map_add,fst_add,hx,ht]
      | mul_X x k hx => rw [map_mul,map_mul,fst_mul,hx,aeval_X,eval_X,tangent_fst]
    have hz' : a z = 0 := by
      rcases hz with rfl|rfl
      · exact map_zero _
      have ha : (algebraMap K (DualNumber K) m).fst = m := rfl
      apply TrivSqZeroExt.ext <;> simp [swing,a,atCollision,snd_mul,smul_eq_mul,ha]
    change (a.toRingHom b).snd = _
    rw [← atRep a.toRingHom 0 1 h0 b,← show pr K = rep 0 (1 : RingP K) from rfl,hu]
    change (a ((X 3-z)*u)).snd = _
    rw [map_mul,map_sub,hz',sub_zero,snd_mul,he,aeval_X,tangent_fst,tangent_snd,
      op_smul_eq_mul,smul_eq_mul]
    simp [atCollision]
  intro hzero he hp
  subst z
  rw [sub_zero] at hu
  rw [branch,RingHom.comp_apply,hu,map_mul,repX,ite_eq_left rfl] at he
  have hkill := (mul_eq_zero.mp he).resolve_left (swing_ne p m hp)
  rw [← atRep e 3 (swing p m) (by simp [e,swing,atCollision]) u,hkill,map_zero]

theorem prescribe (hc : Isolates (fieldQ q) (σ α))
    (he : ideal α (baseI q s (0,0)) = RingHom.ker (pr K))
    (hd : dimQ q = 3) (hw : widthQ q s = 4) (a : Frame α q s (0,0) l)
    (m : K) (hn : MvPolynomial.eval (atCollision m) (readP α l.1.1) ≠ 0)
    (b : Poly) (hb : b ∈ l.2.1.1) :
    ∃ y : ℕ → K, y 0 = 0 ∧ slope m y (readP α b) = 1 ∧
      ∀ c ∈ l.2.1.1, c ≠ b → slope m y (readP α c) = 0 := by
  let x := atCollision m
  let r := MvPolynomial.eval x
  let d := readP α l.1.1
  let u := ins r 4 d
  have sub := site_map hc he hw a r (by simp [r,x,atCollision]) hn
  have non : u (readP α (frameJ q s l)) ≠ 0 := by
    obtain ⟨p,hp,h⟩ := a.etale _ (RingHom.ker_isPrime u) sub
    obtain rfl := List.mem_singleton.mp hp
    exact fun e => h (RingHom.mem_ker.mpr e)
  let z := fun i => u (X i)
  have hz (i : ℕ) (hi : i < 4) : z i = x i := by simp [z,u,ins_X,hi.ne,r]
  have hr : (aeval z).toRingHom = u := by
    apply MvPolynomial.ringHom_ext
    · intro k; simp [u,r]
    intro k; simp [z]
  have hj : IsUnit (ev α z (detP (fieldQ q) ((equations l).map (jac (widthQ q s))))) := by
    rw [← Ar.word_map]
    exact isUnit_iff_ne_zero.mpr (by change (aeval z).toRingHom _ ≠ 0;rw [hr];exact non)
  have len : (equations l).length = widthQ q s := by
    rw [equations,List.append_assoc,List.length_append,a.params,a.codim]
  have one : l.1.2.length = 1 := by have := a.codim; omega
  obtain ⟨w,hw'⟩ := List.length_eq_one_iff.mp one
  have wf := a.ambient w (by simp [hw'])
  have hwp : pr K (readP α w) = 0 := by
    let L := FractionRing (RingP K)
    let j := algebraMap (RingP K) L
    have hj' : Function.Injective j := IsFractionRing.injective _ _
    let v := j.comp (pr K)
    have hn' : v d ≠ 0 := by
      intro e
      have h : rep 0 1 d = 0 := (map_eq_zero_iff j hj').mp e
      apply hn
      change r d = 0
      rw [← atRep r 0 1 (by simp [r,x,atCollision]) d,h,map_zero]
    have s' := site_map hc he hw a v (by simp [v,pr]) hn'
    have e := RingHom.mem_ker.mp (s' (Ideal.Quotient.eq_zero_iff_mem.mp
      (a.restrict w (by simp [hw']))))
    rw [ins_read v d (le_of_eq hw) wf] at e
    exact (map_eq_zero_iff j hj').mp e
  obtain ⟨g,hg⟩ := factor 0 1 (readP α w)
  change rep 0 1 (readP α w) = 0 at hwp
  rw [hwp,zero_add] at hg
  have realizeVec (B : ℕ → K) :
      ∃ y : ℕ → K, ∀ i < widthQ q s, slope m y (readP α (getP (equations l) i)) = B i := by
    obtain ⟨y,_,hy⟩ := solve_tangent hc _ _ _ len hj B
    refine ⟨y,fun i hi => ?_⟩
    have hf := a.ambient (getP (equations l) i) (List.mem_cons_of_mem _ (by
      rw [← List.append_assoc]; change getP (equations l) i ∈ equations l
      rw [getP,List.getElem?_eq_getElem (len.symm ▸ hi),Option.getD_some]
      exact List.getElem_mem _))
    rw [slope,Ar.word_map,ev_bound (fits_clean hf) (y := tangent z y)
      (fun k hk => by simp only [tangent,hz k (by omega),x])]
    exact hy _ hi
  have hzero (y : ℕ → K) :
      slope m y (readP α (getP (equations l) 0)) = y 0 * r g := by
    have h : getP (equations l) 0 = w := by simp [equations,hw',getP]
    have hf : (aeval (tangent x y) g).fst = r g := by
      clear hg
      induction g using MvPolynomial.induction_on with
      | C c => simp [r];rfl
      | add b c e f => rw [map_add,map_add,fst_add,e,f]
      | mul_X b j e => rw [map_mul,map_mul,fst_mul,e,aeval_X,eval_X,tangent_fst]
    rw [h,slope,hg,map_mul,map_sub,map_one,aeval_X,snd_mul,op_smul_eq_mul,smul_eq_mul]
    rw [show atCollision m = x from rfl,hf]
    simp [x,atCollision]
  have pos : 0 < widthQ q s := by omega
  have hne : r g ≠ 0 := by
    obtain ⟨y,h⟩ := realizeVec (fun _ => 1)
    have e := h 0 pos
    rw [hzero] at e
    exact right_ne_zero_of_mul_eq_one e
  have hpos (i) (hi : i < l.2.1.1.length) :
      i+1 < widthQ q s ∧ getP (equations l) (i+1) = l.2.1.1[i] := by
    have ha := a.params
    rw [List.length_append] at ha
    refine ⟨by omega,?_⟩
    simp [equations,hw',getP,List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
  obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨y,hy⟩ := realizeVec (fun i => if i = k+1 then 1 else 0)
  have e := hy 0 pos
  rw [hzero,ite_eq_right (by omega)] at e
  refine ⟨y,(mul_eq_zero.mp e).resolve_right hne,?_,?_⟩
  · have hh := hy _ (hpos k hk).1
    rwa [(hpos k hk).2,ek,ite_eq_left rfl] at hh
  intro c hc' hcb
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hc'
  have hik : i ≠ k := by rintro rfl;exact hcb (ei.symm.trans ek)
  have hh := hy _ (hpos i hi).1
  rwa [(hpos i hi).2,ei,ite_eq_right (by omega)] at hh

theorem no_frame (hc : Isolates (fieldQ q) (σ α))
    (he : ideal α (baseI q s (0,0)) = RingHom.ker (pr K))
    (hd : dimQ q = 3) (hw : widthQ q s = 4)
    (p m : K) (hp : p ≠ 0)
    (hB : pr K (readP α (boundary q (0,0))) = X 1 * X 2 * X 3 * (X 3 - swing p m)) :
    Miss α q s m := by
  let J := RingHom.ker (MvPolynomial.eval (atCollision m))
  have hJ : J.IsPrime := RingHom.ker_isPrime _
  have sub : ideal α (baseI q s (0,0)) ≤ J := by
    rw [he]
    intro w h
    rw [RingHom.mem_ker,pr] at h
    change MvPolynomial.eval (atCollision m) w = 0
    rw [← atRep (MvPolynomial.eval (atCollision m)) 0 1 (by simp [atCollision]) w,h,map_zero]
  have stop (l : Site) (a : Frame α q s (0,0) l) : readP α l.1.1 ∈ J := by
    by_contra hn
    have ne : MvPolynomial.eval (atCollision m) (readP α l.1.1) ≠ 0 :=
      fun e => hn (RingHom.mem_ker.mpr e)
    have H := branch_row hc he hw a p m hB ne
    obtain ⟨b,hb,eb⟩ := H 0 (.inl rfl)
    obtain ⟨c,hc',ec⟩ := H (swing p m) (.inr rfl)
    obtain ⟨u,hu,hu'⟩ := row_slope p m 0 (.inl rfl) _ eb
    obtain ⟨v,hv,_⟩ := row_slope p m _ (.inr rfl) _ ec
    obtain ⟨y,hy,hb1,hc0⟩ := prescribe hc he hd hw a m ne b hb
    rw [hu y hy] at hb1
    by_cases h : c = b
    · subst c
      exact right_ne_zero_of_mul_eq_one hb1 (hu' rfl ec hp)
    have e := hc0 c hc' h
    rw [hv y hy] at e
    obtain ⟨w,hw',hw1,_⟩ := prescribe hc he hd hw a m ne c hc'
    rw [hv w hw'] at hw1
    exact (mul_ne_zero (left_ne_zero_of_mul_eq_one hb1) (right_ne_zero_of_mul_eq_one hw1)) e
  refine ⟨hJ,sub,stop,?_⟩
  intro h
  obtain ⟨l,d,n⟩ := h J hJ sub
  exact n (stop l d.frame)
end R31General64
end

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31General64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {l : Site} {τ : RingP K →+* F} {i : Patch F}

open R31Model59 TrivSqZeroExt R31Glue63.LocalRows

/-- The leading Jacobian rows are unchanged. The lower log rows are
polynomials in the pivot slots. No inverse slot is used here. -/
theorem pull_inside (a : LocalRows τ α q s v l i) (hc : Isolates (fieldQ q) (σ α)) :
    Inside i.R a.P := by
  rintro (x|t) u
  · rw [a.same];exact a.inM _ _
  let z := slot q (v.1,0)
  let d := slot q (v.1,t.val+1)
  have entry : a.P (.inr t) u =
        a.y * a.ρ (readP α (partialP (finSumFinEquiv u).val (atom d))) -
        a.ρ (X d) * a.ρ (readP α (partialP (finSumFinEquiv u).val (atom z))) := by
    have hx := a.ix u
    simp [P,array,pulls,tailY,logRow,getP,hx,y0,read_sub,read_mul hc,read_atom,y,z,d]
  have deriv (k : ℕ) (hk : k < widthQ q s) :
      a.ρ (readP α (partialP (finSumFinEquiv u).val (atom k))) ∈ i.R := by
    rw [← diff_read a.cut a.ρ (fun c => (a.cutC c).trans (a.point.co c).symm)
      (fun t h => a.cutX t h.le) (show Fits (widthQ q s) (atom k) by simp [Fits,atom,hk])]
    exact a.cut_mem _
  have hb := (pivot_bound a.point.valid).1
  have hz : z < widthQ q s := R31Resolve60.slot_lt hb (Nat.zero_lt_succ _)
  have hd : d < widthQ q s := R31Resolve60.slot_lt hb (Nat.succ_lt_succ t.isLt)
  rw [entry]
  exact i.R.sub_mem (i.R.mul_mem (a.atX _ hz) (deriv _ hd))
    (i.R.mul_mem (a.atX _ hd) (deriv _ hz))

/-- A general open control on any normalized pivot above affine space. -/
theorem open_test [NumberField K] (hi : InputData σ α q)
    (cl : Closure α q s) (a : LocalRows τ α q s (0,0) l i)
    (hd : a.B = R31Resolve60.tag i i) : Test α q s (0,0) l := by
  have hc := hi.isolated
  have hy : a.y = 1 := by simpa [coordP] using a.y_unit hc
  have d : a.ρ (readP α (denom q s (0,0) l)) = a.M.det * a.B := by
    have hy' : a.ρ (X (slot q (0,0))) = 1 := hy
    rw [denom,B,boundary,read_mul hc,divisorP,read_prod hc,read_prod hc]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,map_mul,
      read_pow hc,map_pow,y0,read_atom,hy',one_pow,one_mul,a.evalM hc]
    rw [read_prod hc]
  have hd' : a.B ≠ 0 := by rw [hd];exact div_ne_zero i.hh (pow_ne_zero _ i.hu)
  have hn : a.ρ (readP α (denom q s (0,0) l)) ≠ 0 := by
    rw [d];exact mul_ne_zero (a.etale hc cl).1.ne_zero hd'
  have hm : (a.ρ (readP α (denom q s (0,0) l)))⁻¹ ∈ i.R := by
    rw [d,hd,mul_inv_rev];exact i.R.mul_mem (a.selfInv hc) (a.etale hc cl).2
  have hL : a.ρ (readP α (factorLeft q s (0,0) l)) ∈ i.R := by
    rw [factorLeft,read_prod hc]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,map_mul,
      read_pow hc,map_pow,y0,read_atom,a.evalP hc]
    have he : a.E ∈ i.R := a.cutE hc ▸ a.cut_mem _
    exact i.R.mul_mem he (i.R.mul_mem (pull_inside a hc).det (i.R.pow_mem (show a.y ∈ i.R by rw [hy];exact i.R.one_mem) _))
  refine ⟨a.frame,?_⟩
  intro p hp
  have hr : atT τ α p ∈ i.R := by
    have fit : Fits (dimQ q) p := by
      obtain ⟨_,r,_,_,_,_,_,_,_,h,_,hg,_⟩ := hi.basis
      simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl
      · exact hi.boundedGraph
      · simp [Fits,shiftP,atom,h]
      intro t ht;exact ⟨fun j hj => by have := (hg t ht).1 _ hj;omega,(hg t ht).2⟩
    have hh : reg τ (dimQ q) ≤ i.R := by
      apply reg_le τ a.const
      intro k hk
      have H := Nat.succ_lt_succ hk
      have eq := a.col hc (k+1) H
      rw [hy,one_mul,coordP] at eq
      rw [← eq]
      exact a.atX _ (R31Resolve60.slot_lt (pivot_bound a.point.valid).1 H)
    exact hh (of_fit _ fit)
  have hh := i.R.mul_mem hm (i.R.mul_mem hL hr)
  rw [a.ringEq] at hh
  obtain ⟨z,hz⟩ := hh
  change a.ρ (inc z) = _ at hz
  refine ⟨z,?_⟩
  rw [← a.kernel,RingHom.mem_ker,map_sub,map_mul,map_mul,hz,
      read_back hc (basic_fit hi p hp) a.point.co (a.point.backEq hc),← mul_assoc,
      mul_inv_cancel₀ hn,one_mul,sub_self]

theorem lift_rows [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (avail : Ar.available τ α q s v) (d : Frame α q s v l)
    {J : Ideal (RingP K)} (hj : J.IsPrime) (sub : ideal α (baseI q s v) ≤ J)
    (hn : readP α l.1.1 ∉ J) : ∃ i, Nonempty (LocalRows τ α q s v l i) := by
  rcases avail with hem|⟨r,pt,_,pick⟩
  · exact ((Ideal.ne_top_iff_one J).mp hj.ne_top (sub hem)).elim
  have hf := d.ambient _ List.mem_cons_self
  have hs : r (readP α l.1.1) ≠ 0 := by
    obtain ⟨x,hx⟩ := on_width (K := K) (α := α) hf
    rw [← hx] at hn ⊢
    exact fun e => hn (sub ((saturated hi ht cl pt.valid pt.hu pt.co pt.norm).2 x e))
  obtain ⟨ψ,a,hk,fix,_⟩ := pick l hf hs
  have ne : ψ (readP α l.1.1) ≠ 0 := by
    rw [read_congr ψ r (fun k => (a.co k).trans (pt.co k).symm) fix hf]
    exact hs
  let u := U τ α q s (slot q v)
  let n := degreeP l.1.1 + 1
  let p : Patch F := ⟨reg ψ (widthQ q s+1),u,1,ψ (readP α l.1.1)*u^n,n,a.hu,
    one_ne_zero,mul_ne_zero ne (pow_ne_zero _ a.hu)⟩
  exact ⟨p,⟨ψ,a,d,rfl,rfl,mul_div_cancel_right₀ _ (pow_ne_zero _ a.hu),hk,Nat.lt_succ_self _⟩⟩

def affine (d : Poly) : Site :=
  ((d,[subP (atom 0) unitP]),([], [atom 1,atom 2,atom 3]),[])

theorem affine_frame (hc : Isolates (fieldQ q) (σ α))
    (hd : dimQ q = 3) (hw : widthQ q s = 4)
    (he : ideal α (baseI q s (0,0)) = RingHom.ker (pr K))
    (d : Poly) (hf : Fits 4 d)
    (ed : readP α d = pr K (readP α (boundary q (0,0)))) :
    Frame α q s (0,0) (affine d) := by
  let l := affine d
  have cut : ideal α l.1.2 = ideal α (baseI q s (0,0)) := by
    rw [he]
    apply le_antisymm
    · apply (below_ideal _ _ _).mpr
      intro p h
      obtain rfl := List.mem_singleton.mp h
      simp [read_sub,read_atom,read_one,pr,RingHom.mem_ker]
    intro w h
    have h0 := gen α (ps := l.1.2) List.mem_cons_self
    change readP α (subP (atom 0) unitP) ∈ _ at h0
    rw [read_sub,read_atom,read_one] at h0
    obtain ⟨b,hb⟩ := factor 0 1 w
    rw [RingHom.mem_ker,pr] at h
    rw [hb,h,zero_add]
    exact Ideal.mul_mem_right _ _ h0
  have hs : ideal α (baseI q s (0,0)) ≤ ideal α (siteI q s (0,0) l) :=
    fun x hx => (cons_ideal _ _ _ _).mpr ⟨0,x,hx,by simp⟩
  have er : readP α (reducedP q l) = 1 := read_one α
  refine ⟨by rw [hd,hw];rfl,hd.symm,?_,?_,?_,?_,?_,?_⟩
  · rw [hw]
    intro b hb
    simp only [affine,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,false_or] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl
    · exact hf
    all_goals simp [Fits,subP,atom,minusP,unitP]
  · intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hs (cut ▸ gen α hb))
  · intro b hb
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (cons_ideal _ _ _ _).mpr ⟨0,_,cut.symm ▸ gen α hb,by simp⟩
  · intro J hj _
    refine ⟨_,List.mem_cons_self,?_⟩
    rw [frameJ,hw]
    intro h
    let A := RingP K ⧸ J
    let π := Ideal.Quotient.mkₐ K J
    let x := fun i : ℕ => π (X i)
    have hπ : aeval x = π := by apply MvPolynomial.algHom_ext; intro i;rw [aeval_X]
    have hz : ev α x (detP (fieldQ q) ((equations l).map (jac 4))) = 0 := by
      rw [← Ar.word_map,hπ]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    obtain ⟨y,⟨k,hk,hn⟩,e⟩ := Ar.jac_zero hc x (equations l) rfl hz
    apply hn
    have H : ∀ p ∈ equations l,
        aeval (tangent x y) (readP α p) = aeval (tangent x (fun _ => 0)) (readP α p) := e
    change k < 4 at hk
    interval_cases k
    · have h0 := H (subP (atom 0) unitP) (by simp [equations,l,affine])
      rw [read_sub,read_atom,read_one,map_sub,map_one,map_sub,map_one,sub_left_inj,aeval_X,aeval_X] at h0
      exact (tangent_snd x y 0).symm.trans ((congrArg TrivSqZeroExt.snd h0).trans (tangent_snd _ _ _))
    all_goals
      first | have H' := H (atom 1) (by simp [equations,l,affine]); rw [read_atom,aeval_X,aeval_X] at H'; exact (tangent_snd x y _).symm.trans ((congrArg TrivSqZeroExt.snd H').trans (tangent_snd _ _ _))
            | have H' := H (atom 2) (by simp [equations,l,affine]); rw [read_atom,aeval_X,aeval_X] at H'; exact (tangent_snd x y _).symm.trans ((congrArg TrivSqZeroExt.snd H').trans (tangent_snd _ _ _))
            | have H' := H (atom 3) (by simp [equations,l,affine]); rw [read_atom,aeval_X,aeval_X] at H'; exact (tangent_snd x y _).symm.trans ((congrArg TrivSqZeroExt.snd H').trans (tangent_snd _ _ _))
  · apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (cons_ideal _ _ _ _).mpr ⟨readP α (boundary q (0,0)),0,zero_mem _,by rw [er,mul_one,add_zero]⟩
  intro J hj sub
  have sub' : ideal α (siteI q s (0,0) l) ≤ J :=
    fun x hx => sub ((cons_ideal _ _ _ _).mpr ⟨0,x,hx,by simp⟩)
  have inv := sub' (gen α List.mem_cons_self)
  rw [inverseEq,read_sub,read_one,read_mul hc] at inv
  have hd' : readP α d ∉ J := avoid_factor hj inv
  have he' : readP α (boundary q (0,0)) - readP α d ∈ ideal α (baseI q s (0,0)) := by
    rw [he,RingHom.mem_ker,map_sub,← ed]
    rw [ed]; exact sub_eq_zero.mpr (atRep (pr K) 0 1 (by simp [pr]) _).symm
  exact (hd' (by simpa only [sub_sub_cancel] using J.sub_mem (sub (gen α List.mem_cons_self)) (sub' (hs he')))).elim

theorem control [NumberField K] (hi : InputData σ α q) (cl : Closure α q s)
    (hd : dimQ q = 3) (hw : widthQ q s = 4) (hv : (0,0) ∈ pivots q s)
    (fit : ∀ w ∈ s.1.1, Fits (dimQ q+1) w)
    (he : ideal α (baseI q s (0,0)) = RingHom.ker (pr K))
    (p m : K) (hm : m ≠ 0)
    (hB : pr K (readP α (boundary q (0,0))) = X 1 * X 2 * X 3 * (X 3 - swing p m)) :
    Control α q s := by
  let b : Small K 4 := X 1 * X 2 * X 3 * (X 3 + C p * (X 1-C m) * (1+X 2))
  obtain ⟨d,hf,ed⟩ := write_small hi.isolated hi.primitive.2 b
  have eq : readP α d = pr K (readP α (boundary q (0,0))) := by
    rw [ed,hB];simp [b,inc,swing]
  let l := affine d
  have frame := affine_frame hi.isolated hd hw he d hf eq
  let x := fun k : ℕ => if k = 1 then m else if k = 2 then -1 else 1
  let J := RingHom.ker (MvPolynomial.eval x)
  have hj : J.IsPrime := RingHom.ker_isPrime _
  have sub : ideal α (baseI q s (0,0)) ≤ J := by
    rw [he]
    intro w h
    rw [RingHom.mem_ker,pr] at h
    change MvPolynomial.eval x w = 0
    rw [← atRep (MvPolynomial.eval x) 0 1 (by simp [x]) w,h,map_zero]
  have hn : readP α d ∉ J := by
    simp [J,RingHom.mem_ker,eq,hB,x,swing,hm]
  obtain ⟨L,k,t,ht,hp⟩ := pivot_fields hi
  obtain ⟨i,⟨a⟩⟩ := lift_rows hi ht cl (hp s fit cl _ hv) frame hj sub hn
  refine ⟨J,hj,sub,l,open_test hi cl a ?_,hn⟩
  rw [a.principal]
  change a.ρ (readP α (boundary q (0,0))) = a.ρ (readP α d)
  have h0 : a.ρ (X 0) = 1 := by
    have h := a.y_unit hi.isolated
    simpa [y,slot,coordP] using h
  rw [eq];exact (atRep a.ρ 0 1 (by rw [h0,map_one]) _).symm

theorem singleton [NumberField K] (hi : InputData σ α q)
    (hd : dimQ q = 3) (p m : K) (hp : p ≠ 0) (hm : m ≠ 0)
    (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - C m) * (1 + X 1) + X 2)
    (H : List (Small K (dimQ q+1))) (hn : H.length = 1) (hs : spanOne α q H)
    (h : Polys) (fit : ∀ w ∈ h, Fits (dimQ q+1) w)
    (enc : h.map (readP α) = H.map inc)
    (e : Polys) (cl : Closure α q ((h,e),[],0)) :
    let s : Spec := ((h,e),[],0)
    (0,0) ∈ pivots q s ∧ widthQ q s = 4 ∧ Control α q s ∧ Miss α q s m := by
  intro s
  have len : h.length = 1 := by simpa only [List.length_map,hn] using congrArg List.length enc
  have hv : (0,0) ∈ pivots q s := by simp [pivots,s,len]
  have hw : widthQ q s = 4 := by simp [widthQ,s,len,hd]
  have hu (L : Type) (_ : Field L) (t : RingP K →+* L)
      (ht : RingHom.ker t = ideal α [torusEq q]) :
      t (readP α (getP h 0)) ≠ 0 := by
    intro h0
    have sub : Ideal.span (insert (readP α (torusEq q))
        (Set.range (fun j : Fin H.length => inc (H.get j)))) ≤ RingHom.ker t := by
      apply Ideal.span_le.mpr
      rintro w (rfl|⟨j,rfl⟩)
      · rw [ht];exact gen _ List.mem_cons_self
      have mem : inc (H.get j) ∈ h.map (readP α) := by rw [enc];exact List.mem_map.mpr ⟨_,List.get_mem _ j,rfl⟩
      obtain ⟨u,hu,he⟩ := List.mem_map.mp mem
      obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp len
      rw [hb,List.mem_singleton] at hu
      rw [hb,getP,List.getElem?_cons_zero,Option.getD_some,← hu,he] at h0
      exact RingHom.mem_ker.mpr h0
    exact one_ne_zero ((map_one t).symm.trans (RingHom.mem_ker.mp (sub hs)))
  have he := head_eq hi hd cl len hu
  have hB := contact_eq hi.isolated hd hl p m hg
  exact ⟨hv,hw,control hi cl hd hw hv fit he p m hm hB,no_frame hi.isolated he hd hw p m hp hB⟩

theorem family : Family := by
  intro f M hM
  let r := observed (live_request f M)
  let := r.fld
  let := r.nf
  let q := movingQ M
  have hi : InputData r.σ r.α (movingQ M) := r.input
  obtain ⟨hl,hg,_⟩ := moving_graph hi
  have allH := singleton hi (moving_rank hi).1 (Moving.P : r.K) (M : r.K)
    (Nat.cast_ne_zero.mpr Moving.pos.ne') (Nat.cast_ne_zero.mpr hM.ne') hl hg
  constructor
  · let H : List (Small r.K (dimQ q+1)) := [1]
    have hs : spanOne r.α q H := by
      apply Ideal.subset_span
      right
      exact ⟨⟨0,by simp [H]⟩,by simp [H,inc]⟩
    obtain ⟨h,fit,enc,e,cl⟩ := one_encoding hi H
    exact ⟨H,by simp [H],rfl,hs,h,fit,enc,e,cl,allH H rfl hs h fit enc e cl⟩
  intro H hn hs h fit enc e cl
  exact (allH H hn hs h fit enc e cl).2.2.2

theorem liveTwo : LiveTwo := by
  intro hs
  obtain ⟨f,hf,hpos⟩ := solver_interface.mp hs
  let r := observed (live_request f 2)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 2) := r.input
  have ht := (family f 2 (by decide)).1
  refine ⟨f,hf,hpos,live_request f 2,by simpa only [Nat.cast_ofNat] using ht,?_⟩
  intro h
  have e := (moving_graph hi).2.1.symm.trans h
  have hh := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:r.K))) e
  have hp : (Moving.P : r.K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  simp only [map_add,map_mul,map_sub,eval_C,eval_X,map_one,Nat.cast_ofNat] at hh
  exact hp (by linear_combination -hh)


/-- Algebraic logarithmic step. The only differential axioms needed here
are product, preservation of the ring and tangency to the reduced contact. -/
theorem radical_log {R : Subring F} {E x : F}
    (hE : E ∈ R) (ne : E ≠ 0) (red : Reduced R E) (hx : x ∈ R)
    (support : ∃ n : ℕ, ∃ y ∈ R, E^n = x*y)
    (D : F → F) (dr : ∀ a ∈ R, D a ∈ R)
    (mul : ∀ a ∈ R, ∀ b ∈ R, D (a*b) = D a * b + a * D b)
    (tang : ∃ c ∈ R, D E = E*c) :
    D x / x ∈ R := by
  obtain ⟨n,y,hy,he⟩ := support
  obtain ⟨c,hc,dc⟩ := tang
  have nx : x ≠ 0 := left_ne_zero_of_mul (he ▸ pow_ne_zero n ne : x*y ≠ 0)
  have dp (r : ℕ) : ∃ a ∈ R, D (E^r) = E^r*a := by
    induction r with
    | zero => exact ⟨D 1,dr 1 R.one_mem,by rw [pow_zero,one_mul]⟩
    | succ r ih =>
      obtain ⟨a,ha,ea⟩ := ih
      exact ⟨a+c,R.add_mem ha hc,by rw [pow_succ,mul _ (R.pow_mem hE _) _ hE,ea,dc]; ring⟩
  have lower (k : ℕ) (z : F) (hz : z ∈ R) (eq : E^(k+1) * D x = x*z) :
      ∃ t ∈ R, E^k * D x = x*t := by
    have iter (r : ℕ) : ∃ a ∈ R, ∃ b ∈ R, E^r*a = x*(z^r + E*b) := by
      induction r with
      | zero => exact ⟨x,hx,0,R.zero_mem,by ring⟩
      | succ r ih =>
        obtain ⟨a,ha,b,hb,ab⟩ := ih
        obtain ⟨d,hd,de⟩ := dp r
        let s := z^r + E*b
        have hs : s ∈ R := R.add_mem (R.pow_mem hz _) (R.mul_mem hE hb)
        have diff := congrArg D ab
        rw [mul _ (R.pow_mem hE _) _ ha,mul _ hx _ hs,de] at diff
        refine ⟨E^k * (d*a+D a),R.mul_mem (R.pow_mem hE _) (R.add_mem (R.mul_mem hd ha)
          (dr _ ha)), z*b+E^k*D s,R.add_mem (R.mul_mem hz hb) (R.mul_mem (R.pow_mem hE _)
          (dr _ hs)),?_⟩
        unfold s
        rw [pow_succ] at eq
        linear_combination E^(k+1) * diff + (z^r+E*b)*eq
    obtain ⟨a,ha,b,hb,ab⟩ := iter (n+1)
    have e : z^(n+1) = (y*a-b)*E := by
      rw [pow_succ,he] at ab
      apply mul_left_cancel₀ nx
      linear_combination -ab
    obtain ⟨t,ht,et⟩ := red _ hz _ ⟨_,R.sub_mem (R.mul_mem hy ha) hb,e⟩
    refine ⟨t,ht,mul_right_cancel₀ ne ?_⟩
    rw [pow_succ,et] at eq
    linear_combination eq
  have down (k : ℕ) (z : F) (hz : z ∈ R) (eq : E^k * D x = x*z) :
      D x / x ∈ R := by
    induction k generalizing z with
    | zero =>
      rw [pow_zero,one_mul] at eq
      rw [eq,mul_div_cancel_left₀ _ nx];exact hz
    | succ k ih =>
      obtain ⟨t,ht,et⟩ := lower k z hz eq
      exact ih t ht et
  exact down n (y*D x) (R.mul_mem hy (dr _ hx)) (by rw [he,mul_assoc])

/-- The two-row local rival on both affine blowup charts. These are
polynomial identities, including on the exceptional locus. -/
theorem rival {A : Type} [CommRing A] (m p u j k : A) :
    let x := m+u
    let y := m+u*j
    let a := j+p*(1+k)
    let b := 1+p*j*(1+k)
    Matrix.det !![1,0,0; 0,0,1; j,u,0] = -u ∧
    Matrix.det !![j,u,0; 0,0,1; 1,0,0] = u ∧
    x*k*(u*j)*(u*j+p*(x-m)*(1+k)) = u^2*x*k*j*a ∧
    y*k*u*(u+p*(y-m)*(1+k)) = u^2*y*k*b ∧
    -(u*j+p*(x-m)*(1+k)) = u*(-a) ∧ -(u*j) = u*(-j) ∧
    -(p*(x-m)*k) = u*(-p*k) ∧
    u+p*(y-m)*(1+k) = u*b ∧ u = u*1 ∧ p*(y-m)*k = u*(p*j*k) := by
  intro x y a b
  dsimp only [x,y,a,b]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Matrix.det_fin_three]
  · simp [Matrix.det_fin_three]
  all_goals ring

theorem two_rows [NumberField K] (hi : InputData σ α q)
    (hd : dimQ q = 3) (m : K) :
    ∃ H : List (Small K (dimQ q+1)), H.length = 2 ∧
      H.map inc = [X 2,X 0 - C m] ∧ spanOne α q H ∧
      ∃ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) ∧ h.map (readP α) = H.map inc ∧
        ∃ e : Polys, Closure α q ((h,e),[],0) ∧ widthQ q ((h,e),[],0) = 8 := by
  let H : List (Small K (dimQ q+1)) := [X ⟨2,by omega⟩,X 0 - C m]
  have enc : H.map inc = [X 2,X 0 - C m] := by simp [H,inc]
  obtain ⟨h,fit,eh,e,cl⟩ := one_encoding hi H
  have hl : h.length = 2 := by simpa [H] using congrArg List.length eh
  refine ⟨H,rfl,enc,?_,h,fit,eh,e,cl,by simp [widthQ,hd,hl]⟩
  let I : Ideal (RingP K) := Ideal.span (insert (readP α (torusEq q))
    (Set.range (fun j : Fin H.length => inc (H.get j))))
  have h0 : readP α (torusEq q) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hx : (X 2 : RingP K) ∈ I := by
    apply Ideal.subset_span
    right
    exact ⟨⟨0,by simp [H]⟩,by simp [H,inc]⟩
  rw [torus_read hi.isolated,hd,show productX K 3 = productX K 2 * X 2 from by
    rw [productX,List.range_succ,List.map_append,List.prod_append]; simp [productX]] at h0
  change (1 : RingP K) ∈ I
  simpa only [sub_sub_cancel] using I.sub_mem (I.mul_mem_right (X 3) (I.mul_mem_left (productX K 2) hx)) h0

section Reach
open R31Roots57 R31Disc57 R31Expand56.Ready

/-- An actual edge supplies its own answer. No termination assumption for the
parent search or putative children is used. -/
theorem path_observed {f : Solver} (hr : Partrec f) (hp : Positive f)
    {t : Tag} (ht : R31Roots57.Path f (serve service) discriminant t) :
    StateAt t none := by
  induction ht with
  | root d s hd _ => exact root_event hd s none (by simp)
  | @edge t ht j hj i hi ih =>
    obtain ⟨a,ha,_,K,hK,hN,σ,α,z,c,o,n,ambient,V,v,p,b,G,r,g,hfixed,hx,_⟩ := ih
    obtain ⟨a',ha',hex⟩ := Part.mem_bind_iff.mp hj
    have ee := Part.mem_unique ha' ha
    subst a'
    have geom (hn : alone a.1.2.1 = false) :
        Geometric (serve service) σ z V v a.1 a.2 p b g := by
      have hrun : j ∈ execute f (serve service) discriminant a := hex
      simp only [R31Walk57.execute,hn,Bool.cond_false] at hrun
      obtain ⟨_,hret,_⟩ := Part.mem_bind_iff.mp hrun
      obtain ⟨_,hdata,_⟩ := Part.mem_bind_iff.mp hret
      obtain ⟨dom,_⟩ := hdata
      have hs : ∃ h, h ∈ service (ask a) :=
        ⟨(service (ask a)).get dom,dom,rfl⟩
      obtain ⟨h,hh⟩ := hs
      obtain ⟨u,hu,he⟩ := before_answer hh
      have build := R31Differentials61.builders (R31Dim62.fields R31Finsect62.finiteSections)
      obtain ⟨M,hM⟩ := build f hr hp t ht a ha hn K hK hN σ α z c o n ambient V v p b G r g
        hfixed hx u hu
      rw [he] at hh
      refine ⟨fill (ask a) (extract (ask a) u),Part.mem_map (fill (ask a)) hh,rfl,
        (ask_spec hfixed.1 hx hn).2.1,
        M.problem (R31Realize58.excluded K (R31Packet59.guard (ask a) u))
          a.1.2.2.1 (R31Realize58.quotaAt c o a.2) (R31Realize58.quota_pos c o a.2),α,?_⟩
      exact R31Packet59.invoiced hfixed hx hn hu hM
    obtain ⟨j',hj',children,_⟩ :=
      paid (disc := discriminant) (enc := serve service) hfixed.1 hx hp
        (fun _ => by rw [hx.1];exact disc_spec hfixed.1.1 hfixed.1.2.1 (scene_dim hfixed.1)) geom
    have hjj := Part.mem_unique hj' hex
    subst j'
    exact keep_fixed hfixed (children i hi).1

theorem domain_iff {f : Solver} (hr : Partrec f) (hp : Positive f) (a : State) :
    Required f a ↔
      (∃ t, R31Roots57.Path f (serve service) discriminant t ∧
        a ∈ openState (install (payload t))) ∧ alone a.1.2.1 = false := by
  refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
  rintro ⟨⟨t,ht,ha⟩,hn⟩
  obtain ⟨a',ha',_,ho⟩ := path_observed hr hp ht
  exact ⟨⟨t,ht,ha⟩,hn,Part.mem_unique ha' ha ▸ ho⟩

/-- A simultaneous lower bound, before any prime or site is chosen. -/
theorem required_width (h : Uniform) (f : Solver) (hr : Partrec f) (hp : Positive f)
    (M : ℕ) (hm : 0 < M) :
    let r := observed (live_request f M)
    letI := r.fld
    let q := movingQ M
    ∃ H : List (Small r.K (dimQ q+1)), 1 < H.length ∧ spanOne r.α q H ∧
      ∃ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) ∧ h.map (readP r.α) = H.map inc ∧
        ∃ e : Polys, let s : Spec := ((h,e),[],0)
          Closure r.α q s ∧ 8 ≤ widthQ q s ∧
          ∀ v ∈ pivots q s, Avoid r.α (baseI q s v) (Test r.α q s v) := by
  let r := observed (live_request f M)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ M) := r.input
  obtain ⟨H,hn,hs,w,fit,enc,e,cl,sites⟩ := h f hr hp _ (live_request f M)
  have hw : w.length = H.length := by simpa using congrArg List.length enc
  have hn' : 1 < H.length := by
    by_contra hh
    have he : H.length = 1 := by have := List.length_pos_iff.mpr hn;omega
    have miss := (family f M hm).2 H he hs w fit enc e cl
    apply miss.2.2.2
    apply sites
    simp [pivots,hw,he]
  refine ⟨H,hn',hs,w,fit,enc,e,cl,?_,sites⟩
  simp only [widthQ,hw,(moving_rank hi).1];omega

theorem conditional (h : Uniform) (hs : solveSpec) : SkolemPositivity.Statement :=
  R31Glue63.endpoint h hs
end Reach
end R31General64
end



open Lean in
run_cmd do
  let ods ← getOptionDecls
  for (name, d) in ods.toList do
    if name.toString.startsWith "pp." then IO.println s!"{name} {d.defValue} {d.descr}"
#check Lean.ConstantInfo.getUsedConstantsAsSet
#check Lean.Environment.getModuleIdxFor?
set_option maxHeartbeats 500000000
open Lean in
run_cmd do
  let env ← getEnv
  let mods : Array Name := #[`SkolemPositivity, `Persistence, `Frozen, `EVDefinitions, `EVInterface, `R31Effective, `R31Expand56, `R31Plane56, `R31Bounds56, `R31Graph57, `R31Producer57, `R31Relations57, `R31Places57, `R31Gaps57, `R31Finite57, `R31Pullback57, `R31Successors57, `R31Walk57, `R31Roots57, `R31Disc57, `R31Query57, `R31Target57, `R31Recipes58, `R31Realize58, `R31Atlas59, `R31Model59, `R31Packet59, `R31Resolve60, `R31Proj60, `R31Lines60, `R31Application60, `R31Differentials61, `R31Dim62, `R31Finsect62, `R31Construct62, `R31CornerJoin63, `R31Corner63, `R31Pivots63, `R31Glue63, `R31Plan64, `R31General64]
  let heads : Array Name := #[`R31General64.singleton, `R31General64.head_eq, `R31General64.contact_eq, `R31General64.branch_row, `R31General64.row_slope, `R31General64.prescribe, `R31General64.open_test, `R31General64.family, `R31General64.liveTwo, `R31General64.domain_iff, `R31General64.path_observed, `R31General64.required_width, `R31General64.no_frame, `R31General64.control, `R31General64.rival, `R31General64.two_rows, `R31General64.radical_log, `R31General64.conditional, `R31Glue63.endpoint, `R31Glue63.selected]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  IO.println "ALLOWED_AXIOMS=[propext, Classical.choice, Quot.sound]"
  let mut counts : Std.HashMap Name Nat := {}
  let mut errors := 0
  let mut count := 0
  for (n,_) in env.constants do
    let m := match env.getModuleIdxFor? n with
      | none => env.mainModule
      | some idx => env.header.moduleNames[idx.toNat]!
    if !mods.contains m then continue
    let ax ← collectAxioms n
    counts := counts.insert m (counts.getD m 0 + 1)
    count := count + 1
    IO.println s!"DECL {m} {n} {ax}"
    for a in ax do
      if !allowed.contains a then
        errors := errors + 1
        IO.println s!"BAD {m} {n} {a}"
        unless n == `SkolemPositivity.statement && a == `sorryAx do
          throwError "non-archive axiom violation"
  for m in mods do
    let c := counts.getD m 0
    IO.println s!"MODULE {m} {c}"
    if c == 0 then throwError "missing module {m}"
  IO.println s!"CHECKED_DECLS={count} BAD_AXIOMS={errors}"
  for h in heads do
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := #[h]
    let mut localCounts : Std.HashMap Name Nat := {}
    let mut bad := 0
    let mut ax : Array Name := #[]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "unresolved declaration {n}"
      let m := match env.getModuleIdxFor? n with
        | none => env.mainModule
        | some idx => env.header.moduleNames[idx.toNat]!
      if mods.contains m then
        localCounts := localCounts.insert m (localCounts.getD m 0 + 1)
        IO.println s!"DEP {h} {m} {n}"
      if n == `SkolemPositivity.statement then throwError "archive dependency"
      if let .axiomInfo _ := ci then
        ax := ax.push n
        if !allowed.contains n then bad := bad + 1
      for dep in ci.getUsedConstantsAsSet do
        if !seen.contains dep then todo := todo.push dep
    for m in mods do
      IO.println s!"REACHED {h} {m} {localCounts.getD m 0}"
    IO.println s!"HEAD {h} CLOSURE={seen.size} AXIOMS={ax} BAD_AXIOMS={bad}"
    if bad > 0 then throwError "bad dependency {h}"
