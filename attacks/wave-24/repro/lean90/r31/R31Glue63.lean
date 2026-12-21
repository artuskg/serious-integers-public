import R31Construct62
import R31Dim62
import R31Finsect62

/-! Mixed chart changes on the actual normalized pivot rings.
The first four sections work before a frame multiplier has been chosen.
The remaining input Test has only Frame and three finite-width divisions. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Glue63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v w : Pivot} {l b : Site} {τ ρ : RingP K →+* F}
  {i j : Patch F} {m n : ℕ} {R S : Subring F}

theorem incl (R : Subring F) (h : F) : R ≤ away R h :=
  fun _ hx => Subring.subset_closure (Set.mem_insert_of_mem _ hx)

theorem invert (R : Subring F) (h : F) : h⁻¹ ∈ away R h :=
  Subring.subset_closure (Set.mem_insert _ _)

theorem leAway {h : F} (h₁ : R ≤ S) (h₂ : h⁻¹ ∈ S) : away R h ≤ S := by
  apply Subring.closure_le.mpr
  rintro x (rfl|hx)
  · exact h₂
  exact h₁ hx

theorem reg_le (r : RingP K →+* F) (hc : ∀ k, r (C k) ∈ R)
    (hx : ∀ t < m, r (X t) ∈ R) : reg r m ≤ R := by
  rintro _ ⟨p,rfl⟩
  induction p using MvPolynomial.induction_on with
  | C k => simpa [finiteMap] using hc k
  | add a b ha hb => rw [map_add]; exact R.add_mem ha hb
  | mul_X p j h =>
    rw [map_mul]
    exact R.mul_mem h (by simpa [finiteMap] using hx j j.isLt)

theorem of_fit (r : RingP K →+* F) {p : Poly} (hp : Fits m p) :
    r (readP α p) ∈ reg r m := by
  obtain ⟨x,hx⟩ := on_width (α := α) hp
  exact ⟨x,congrArg r hx⟩

theorem u_mem (hc : Isolates (fieldQ q) (σ α))
    (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) (t) (ht : t < widthQ q s) :
    U τ α q s t ∈ reg τ (dimQ q+1) := by
  rw [← embed_len] at ht
  exact of_fit _ (embed_fit hc fit _ (by simp [getP,ht]))

/-- The normalization and the extra inverse are the entire finite image. -/
structure LocalRows (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec)
    (v : Pivot) (l : Site) (i : Patch F) where
  ρ : RingP K →+* F
  point : Point τ ρ α q s v
  frame : Frame α q s v l
  coord : i.u = U τ α q s (slot q v)
  ringEq : i.R = reg ρ (widthQ q s + 1)
  principal : tag i i = ρ (readP α l.1.1)
  kernel : RingHom.ker ρ = ideal α (both q s v l)
  pad : degreeP l.1.1 < i.d

namespace LocalRows
variable (a : LocalRows τ α q s v l i)
include a

theorem bound : slot q v < widthQ q s := by
  simpa only [embed_len] using at_slot a.point.valid

theorem norm (t) (ht : t < widthQ q s) : a.ρ (X t) = U τ α q s t / i.u := by
  rw [eq_div_iff i.hu,a.coord]
  exact a.point.norm _ ht

theorem const (k : K) : τ (C k) ∈ i.R := by
  rw [a.ringEq,← a.point.co]; exact Ar.c_reg _ _ _

theorem atX (t) (ht : t < widthQ q s) : a.ρ (X t) ∈ i.R := by
  rw [a.ringEq]
  exact in_reg _ (Nat.lt_succ_of_lt ht)

theorem normal (t) (ht : t < widthQ q s) : U τ α q s t / i.u ∈ i.R :=
  a.norm t ht ▸ a.atX t ht

theorem site : ideal α (siteI q s v l) ≤ RingHom.ker a.ρ := by
  rw [a.kernel]
  apply (below_ideal _ _ _).mpr
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact gen _ List.mem_cons_self
  exact gen _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))

theorem invSite (hc : Isolates (fieldQ q) (σ α)) :
    a.ρ (X (widthQ q s)) = (tag i i)⁻¹ := by
  have h := RingHom.mem_ker.mp (a.site (gen α List.mem_cons_self))
  rw [inverseEq,read_sub,read_mul hc,read_one,read_atom,map_sub,map_mul,map_one,
    sub_eq_zero,← a.principal] at h
  exact eq_inv_of_mul_eq_one_right h

theorem generators (hc : Isolates (fieldQ q) (σ α)) (hC : ∀ k, τ (C k) ∈ S)
    (hX : ∀ t < widthQ q s, U τ α q s t / i.u ∈ S)
    (hs : (tag i i)⁻¹ ∈ S) : i.R ≤ S := by
  rw [a.ringEq]
  apply reg_le
  · intro k; rw [a.point.co]; exact hC _
  intro t ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|h
  · rwa [a.invSite hc]
  rw [a.norm t h]
  exact hX _ h

theorem selfInv (hc : Isolates (fieldQ q) (σ α)) : (tag i i)⁻¹ ∈ i.R := by
  rw [← a.invSite hc,a.ringEq]
  exact in_reg _ (Nat.lt_succ_self _)

theorem pivot (c : LocalRows τ α q s w b j) : i.u / j.u ∈ j.R := by
  rw [a.coord]; exact c.normal _ a.bound

theorem tu (hc : Isolates (fieldQ q) (σ α)) (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) :
    i.u ∈ reg τ (dimQ q+1) := by
  rw [a.coord]; exact u_mem hc fit _ a.bound

/-- A word of length e contributes exactly d-e powers of the pivot. -/
theorem powered (r : F) (hr : r ∈ S) (hC : ∀ k, τ (C k) ∈ S)
    (hX : ∀ t < widthQ q s, a.ρ (X t) * r ∈ S)
    (d : ℕ) (hd : degreeP l.1.1 ≤ d) : tag i i * r ^ d ∈ S := by
  rw [a.principal,R31Atlas59.readP,map_list_sum,← List.sum_map_mul_right]
  apply Subring.list_sum_mem
  intro y hy
  obtain ⟨_,hh,rfl⟩ := List.mem_map.mp hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hh
  have he := (degree_ge ht).trans hd
  have hm := reg_prod (R := S) (f := fun k => a.ρ (X k) * r)
    (fun k hk => hX k ((a.frame.ambient _ List.mem_cons_self t ht).1 k hk))
  rw [List.prod_map_mul,List.map_const',List.prod_replicate] at hm
  rw [word_eval,map_mul,a.point.co,map_list_prod,List.map_map,
    show r ^ d = r ^ t.1.length * r ^ (d-t.1.length) by
      rw [← pow_add,Nat.add_sub_of_le he],mul_assoc,← mul_assoc _ (r ^ t.1.length)]
  exact S.mul_mem (hC _) (S.mul_mem hm (S.pow_mem hr _))

theorem padded (r : F) (hr : r ∈ S) (hC : ∀ k, τ (C k) ∈ S)
    (hX : ∀ t < widthQ q s, a.ρ (X t) * r ∈ S) :
    ∃ z ∈ S, tag i i * r ^ i.d = z * r := by
  have h := a.pad
  refine ⟨_,a.powered r hr hC hX (i.d-1) (by omega),?_⟩
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ i.d)]

theorem factor (c : LocalRows τ α q s w b j) : ∃ z ∈ j.R, tag i j = z * (i.u / j.u) := by
  have h (t) (ht : t < widthQ q s) : a.ρ (X t) * (i.u / j.u) ∈ j.R := by
    rw [← mul_div_assoc,a.norm t ht,div_mul_cancel₀ _ i.hu]
    exact c.normal t ht
  rw [show tag i j = tag i i * (i.u / j.u)^i.d by
    rw [R31Resolve60.tag,R31Resolve60.tag,div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ i.hu)]]
  exact a.padded _ (a.pivot c) c.const h

theorem tagMem (c : LocalRows τ α q s w b j) : tag i j ∈ j.R := by
  obtain ⟨z,hz,he⟩ := a.factor c
  rw [he]; exact j.R.mul_mem hz (a.pivot c)

theorem torFactor (hc : Isolates (fieldQ q) (σ α)) (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) :
    ∃ z ∈ reg τ (dimQ q+1), i.h = z * i.u := by
  have hx (t) (ht : t < widthQ q s) : a.ρ (X t) * i.u ∈ reg τ (dimQ q+1) := by
    rw [a.norm t ht,div_mul_cancel₀ _ i.hu]
    exact u_mem hc fit _ ht
  have h := a.padded _ (a.tu hc fit) (fun k => Ar.c_reg τ k _) hx
  rwa [R31Resolve60.tag,div_mul_cancel₀ _ (pow_ne_zero _ i.hu)] at h

theorem th (hc : Isolates (fieldQ q) (σ α)) (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) :
    i.h ∈ reg τ (dimQ q+1) := by
  obtain ⟨_,hz,h⟩ := a.torFactor hc fit
  rw [h]; exact Subring.mul_mem _ hz (a.tu hc fit)

theorem torRing (hc : Isolates (fieldQ q) (σ α)) (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) :
    i.u⁻¹ ∈ away (reg τ (dimQ q+1)) i.h ∧ i.R ≤ away (reg τ (dimQ q+1)) i.h := by
  let T := reg τ (dimQ q+1)
  let B := away T i.h
  have sub := incl T i.h
  obtain ⟨z,hz,he⟩ := a.torFactor hc fit
  have hu : i.u⁻¹ ∈ B := by
    have h : z * i.h⁻¹ = i.u⁻¹ := by rw [← div_eq_mul_inv,div_eq_iff i.hh,he]; field_simp [i.hu]
    rw [← h]; exact B.mul_mem (sub hz) (invert T i.h)
  refine ⟨hu,a.generators hc (fun k => sub (Ar.c_reg _ _ _)) ?_ ?_⟩
  · intro t ht
    rw [div_eq_mul_inv]; exact B.mul_mem (sub (u_mem hc fit _ ht)) hu
  rw [R31Resolve60.tag,inv_div,div_eq_mul_inv]
  exact B.mul_mem (B.pow_mem (sub (a.tu hc fit)) _) (invert T _)

theorem reciprocal (c : LocalRows τ α q s w b j) :
    j.u / i.u ∈ away j.R (tag i j) := by
  obtain ⟨z,hz,he⟩ := a.factor c
  have ht : tag i j ≠ 0 := div_ne_zero i.hh (pow_ne_zero _ j.hu)
  have e : j.u / i.u = z * (tag i j)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff ht,he]; field_simp [i.hu,j.hu]
  rw [e]; exact Subring.mul_mem _ (incl _ _ hz) (invert _ _)

theorem across (hc : Isolates (fieldQ q) (σ α)) (c : LocalRows τ α q s w b j) :
    i.R ≤ away j.R (tag i j) := by
  let B := away j.R (tag i j)
  have sub := incl j.R (tag i j)
  apply a.generators hc (fun k => sub (c.const k))
  · intro t ht
    rw [show U τ α q s t / i.u = U τ α q s t / j.u * (j.u / i.u) by field_simp [i.hu,j.hu]]
    exact B.mul_mem (sub (c.normal t ht)) (a.reciprocal c)
  rw [show (tag i i)⁻¹ = (i.u / j.u)^i.d * (tag i j)⁻¹ by
    rw [R31Resolve60.tag,R31Resolve60.tag,inv_div,inv_div,div_pow]; field_simp [i.hh,i.hu,j.hu]]
  exact B.mul_mem (B.pow_mem (sub (a.pivot c)) _) (invert _ _)

theorem common (hc : Isolates (fieldQ q) (σ α)) (c : LocalRows τ α q s w b j) :
    away j.R (tag i j) = away i.R (tag j i) := by
  have one {i j : Patch F} {v w : Pivot} {l b : Site}
      (d : LocalRows τ α q s v l i) (e : LocalRows τ α q s w b j) :
      away j.R (tag i j) ≤ away i.R (tag j i) := by
    apply leAway (e.across hc d)
    rw [show (tag i j)⁻¹ = (j.u / i.u)^i.d * (tag i i)⁻¹ by
      rw [R31Resolve60.tag,R31Resolve60.tag,inv_div,inv_div,div_pow]; field_simp [i.hh,i.hu,j.hu]]
    exact incl _ _ (i.R.mul_mem (i.R.pow_mem (e.pivot d) _) (d.selfInv hc))
  exact le_antisymm (one a c) (one c a)
end LocalRows
end R31Glue63
end

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Glue63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v w : Pivot} {l b : Site} {τ ρ : RingP K →+* F}
  {i j : Patch F} {m n : ℕ} {R S : Subring F}

/-- Radicality of the principal ideal in R, in explicit element form. -/
def Reduced (R : Subring F) (e : F) : Prop :=
  ∀ x ∈ R, ∀ n : ℕ, (∃ z ∈ R, x ^ n = z * e) → ∃ z ∈ R, x = z * e

theorem Reduced.localize {e h : F} (rad : Reduced R e) (hh : h ∈ R) (hn : h ≠ 0) :
    Reduced (away R h) e := by
  intro x hx n hex
  obtain ⟨z,hz,he⟩ := hex
  obtain ⟨a,ha⟩ := remove_pole hh hn hx
  obtain ⟨b,hb⟩ := remove_pole hh hn hz
  let k := a+b
  have power : ∃ w ∈ R, (h^k*x)^(n+1) = w * e := by
    by_cases hn0 : n = 0
    · subst n
      rw [pow_zero] at he
      refine ⟨(h^b*z) * (h^a*x),R.mul_mem (hb b le_rfl) (ha a le_rfl),?_⟩
      calc
        _ = h^(a+b)*x*(z*e) := by rw [← he,pow_one,mul_one]
        _ = _ := by rw [pow_add]; ring
    refine ⟨(h^k*x) * (h^(k*n)*z),R.mul_mem (ha k (by unfold k;omega))
      (hb _ (le_trans (show b ≤ k by unfold k;omega) (Nat.le_mul_of_pos_right _ (by omega)))),?_⟩
    rw [pow_succ',mul_pow,← pow_mul,he]; ring
  obtain ⟨w,hw,heq⟩ := rad _ (ha k (by unfold k;omega)) _ power
  refine ⟨h⁻¹^k*w,Subring.mul_mem _ (Subring.pow_mem _ (invert _ _) _) (incl _ _ hw),?_⟩
  rw [mul_assoc,← heq,← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hn),one_mul]

namespace LocalRows
variable (a : LocalRows τ α q s v l i)

def cut (a : LocalRows τ α q s v l i) : RingP K →+* F :=
  eval₂Hom (τ.comp C) (fun t => if t ≤ widthQ q s then a.ρ (X t) else 0)
def y (a : LocalRows τ α q s v l i) := a.ρ (X (slot q (v.1,0)))
def E (a : LocalRows τ α q s v l i) := a.ρ (readP α (reducedP q l))
def B (a : LocalRows τ α q s v l i) := a.ρ (readP α (boundary q v))
include a
theorem cutC (k : K) : a.cut (C k) = τ (C k) := by simp [cut]
theorem cutX (t) (ht : t ≤ widthQ q s) : a.cut (X t) = a.ρ (X t) := by simp [cut,ht]

theorem cut_mem (p : RingP K) : a.cut p ∈ i.R := by
  induction p using MvPolynomial.induction_on with
  | C k => rw [a.cutC]; exact a.const _
  | add _ _ ha hb => rw [map_add]; exact i.R.add_mem ha hb
  | mul_X _ t h =>
    rw [map_mul]; apply i.R.mul_mem h
    by_cases ht : t ≤ widthQ q s
    · rw [a.cutX t ht,a.ringEq]; exact in_reg _ (Nat.lt_succ_of_le ht)
    simp [cut,ht]

theorem cut_read {p : Poly} (hf : Fits (widthQ q s) p) :
    a.cut (readP α p) = a.ρ (readP α p) :=
  read_congr _ _ (fun k => (a.cutC k).trans (a.point.co k).symm)
    (fun t ht => a.cutX t ht.le) hf _

theorem cut_site (hc : Isolates (fieldQ q) (σ α)) (cl : Closure α q s) :
    ideal α (siteI q s v l) ≤ RingHom.ker a.cut := by
  apply (below_ideal _ _ _).mpr
  intro p hp
  rw [RingHom.mem_ker,← RingHom.mem_ker.mp (a.site (gen _ hp))]
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [inverseEq,read_sub,read_mul hc,read_one,read_atom,map_sub,map_mul,map_one,
      map_sub,map_mul,map_one,a.cut_read (a.frame.ambient _ List.mem_cons_self),
      a.cutX _ le_rfl]
  exact a.cut_read (base_fits cl a.point.valid _ hp)

theorem cutE (hc : Isolates (fieldQ q) (σ α)) :
    a.cut (readP α (reducedP q l)) = a.E := by
  rw [E,reducedP,read_prod hc,map_list_prod,map_list_prod,List.map_map,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun _ hp =>
    a.cut_read (a.frame.ambient _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ hp)))))

theorem col (hc : Isolates (fieldQ q) (σ α)) (t) (ht : t < dimQ q+1) :
    a.ρ (X (slot q (v.1,t))) = a.y * τ (coordP K t) := by
  have hb := (pivot_bound a.point.valid).1
  have hz := slot_lt (q := q) hb (Nat.zero_lt_succ _)
  rw [y,a.norm _ (slot_lt hb ht),a.norm _ hz,U,U,atT,atT,column hc hb ht,
    column hc hb (Nat.zero_lt_succ _),coordP,mul_one,map_mul]
  ring

theorem y_unit (hc : Isolates (fieldQ q) (σ α)) : a.y * τ (coordP K v.2) = 1 := by
  rw [← a.col hc _ (pivot_bound a.point.valid).2,a.norm _ a.bound,← a.coord,div_self i.hu]

theorem y_ne (hc : Isolates (fieldQ q) (σ α)) : a.y ≠ 0 :=
  left_ne_zero_of_mul_eq_one (a.y_unit hc)

theorem colChange (hc : Isolates (fieldQ q) (σ α)) (c : LocalRows τ α q s w b j) :
    c.y / a.y ∈ j.R := by
  rw [div_eq_mul_inv,← eq_inv_of_mul_eq_one_right (a.y_unit hc),
    ← c.col hc _ (pivot_bound a.point.valid).2]
  exact c.atX _ (slot_lt (pivot_bound c.point.valid).1 (pivot_bound a.point.valid).2)

theorem graph [NumberField K] (hi : InputData σ α q)
    {r : RingP K →+* F} (hC : ∀ k, r (C k) = τ (C k))
    (hx : ∀ t < widthQ q s, r (X t) = a.ρ (X t)) :
    r (readP α (graphHom q v)) = a.y ^ degreeP (graphP q) * atT τ α (graphP q) := by
  rw [graphHom,atT,R31Atlas59.readP,R31Atlas59.readP,map_list_sum,map_list_sum,
    ← List.sum_map_mul_left,List.map_map,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hprod : t.1.map (fun k => r (X (slot q (v.1,k+1)))) =
      t.1.map (fun k => a.y * τ (X k)) := by
    apply List.map_congr_left
    intro k hk
    have h := Nat.succ_lt_succ ((hi.boundedGraph _ ht).1 _ hk)
    rw [hx _ (slot_lt (pivot_bound a.point.valid).1 h),a.col hi.isolated _ h,coordP]
  have h0 : r (X (slot q (v.1,0))) = a.y :=
    hx _ (slot_lt (pivot_bound a.point.valid).1 (Nat.zero_lt_succ _))
  simp only [Function.comp_apply,word_eval,map_mul,map_list_prod,List.map_map,
    Function.comp_def,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate,hC,h0]
  rw [hprod,List.prod_map_mul,List.map_const',List.prod_replicate,
    ← mul_assoc (a.y ^ _),← pow_add,Nat.sub_add_cancel (degree_ge ht)]
  ring

theorem cutB [NumberField K] (hi : InputData σ α q) :
    a.cut (readP α (boundary q v)) = a.B := by
  rw [B,boundary,read_mul hi.isolated,map_mul,map_mul,
    a.cut_read (divisor_fit hi.isolated a.point.valid),
    a.graph hi a.cutC (fun t ht => a.cutX t ht.le),a.graph hi a.point.co (fun _ _ => rfl)]

theorem tail (hc : Isolates (fieldQ q) (σ α)) :
    a.ρ (readP α (prodP (fieldQ q) (tailY q v))) = a.y ^ dimQ q * τ (productX K (dimQ q)) := by
  rw [read_prod hc,tailY,map_list_prod,List.map_map,List.map_map]
  simp only [Function.comp_def,read_atom]
  have h := List.map_congr_left (l := List.range (dimQ q))
    (fun t ht => a.col hc (t+1) (Nat.succ_lt_succ (List.mem_range.mp ht)))
  rw [h,List.prod_map_mul,List.map_const',List.prod_replicate,List.length_range]
  simp only [productX,coordP,map_list_prod,List.map_map,Function.comp_def]

theorem boundary_value [NumberField K] (hi : InputData σ α q) :
    a.B = a.y ^ (dimQ q + 1 + degreeP (graphP q)) * τ (productX K (dimQ q)) *
      atT τ α (graphP q) := by
  have h : a.ρ (readP α (divisorP q v)) = a.y * (a.y ^ dimQ q * τ (productX K (dimQ q))) := by
    rw [← a.tail hi.isolated,divisorP,read_prod hi.isolated,read_prod hi.isolated,
      List.map_cons,List.prod_cons,map_mul,y0,read_atom]; rfl
  rw [B,boundary,read_mul hi.isolated,map_mul,h,a.graph hi a.point.co (fun _ _ => rfl),
    pow_add,pow_succ]; ring

theorem contact [NumberField K] (hi : InputData σ α q) (cl : Closure α q s) :
    (∃ z ∈ i.R, a.B = z * a.E) ∧ ∃ n : ℕ, ∃ z ∈ i.R, a.E ^ n = z * a.B := by
  have hc := hi.isolated
  obtain ⟨d,hd⟩ := site_power hc a.frame
  have he : readP α (power (fieldQ q) (reducedP q l) (d+1)) ∈
      ideal α (boundary q v :: siteI q s v l) := hd d le_rfl
  rw [read_pow hc] at he
  obtain ⟨z,t,ht,hz⟩ := (cons_ideal _ _ _ _).mp he
  obtain ⟨x,y,hy,hx⟩ := (cons_ideal _ _ _ _).mp (Ideal.Quotient.eq_zero_iff_mem.mp a.frame.divides)
  have H := congrArg a.cut hx
  have G := congrArg a.cut hz
  rw [map_add,map_mul,RingHom.mem_ker.mp (a.cut_site hc cl hy),add_zero,a.cutE hc,a.cutB hi] at H
  rw [map_add,map_mul,map_pow,RingHom.mem_ker.mp (a.cut_site hc cl ht),add_zero,a.cutE hc,a.cutB hi] at G
  exact ⟨⟨_,a.cut_mem _,H⟩,d+1,_,a.cut_mem _,G⟩

theorem branches [NumberField K] (hi : InputData σ α q) (cl : Closure α q s)
    (c : LocalRows τ α q s w b j) (rad : Reduced i.R a.E) :
    ∃ z ∈ away j.R (tag i j), c.E = z * a.E := by
  have hc := hi.isolated
  let S := away j.R (tag i j)
  have sub := incl j.R (tag i j)
  have rad' : Reduced S a.E := by
    unfold S; rw [a.common hc c]
    exact rad.localize (c.tagMem a) (div_ne_zero j.hh (pow_ne_zero _ i.hu))
  obtain ⟨z,hz,he⟩ := (a.contact hi cl).1
  obtain ⟨n,t,ht,he'⟩ := (c.contact hi cl).2
  let d := dimQ q + 1 + degreeP (graphP q)
  have hb : c.B = (c.y / a.y) ^ d * a.B := by
    rw [a.boundary_value hi,c.boundary_value hi,div_pow]
    unfold d
    field_simp [a.y_ne hc]
  refine rad' _ (sub (c.cutE hc ▸ c.cut_mem _)) n
    ⟨t * ((c.y/a.y)^d * z),S.mul_mem (sub ht) (S.mul_mem
      (S.pow_mem (sub (a.colChange hc c)) _) (a.across hc c hz)),?_⟩
  rw [he',hb,he]; ring

theorem graph_div [NumberField K] (hi : InputData σ α q) (cl : Closure α q s)
    (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) :
    ∃ z ∈ away (reg τ (dimQ q+1)) i.h, atT τ α (graphP q) = z * a.E := by
  have hc := hi.isolated
  let T := reg τ (dimQ q+1)
  have hv : τ (coordP K v.2) ∈ T := by
    have h := (pivot_bound a.point.valid).2
    cases he : v.2 with
    | zero => simp [coordP]
    | succ k => rw [he] at h; exact in_reg τ (show k < dimQ q+1 by omega)
  have hp := a.point.tor
  rw [torus_read hc,map_sub,map_mul,map_one,sub_eq_zero] at hp
  obtain ⟨z,hz,h⟩ := (a.contact hi cl).1
  let d := dimQ q + 1 + degreeP (graphP q)
  let u := τ (coordP K v.2)^d * τ (X (dimQ q))
  have hu : u ∈ T := T.mul_mem (T.pow_mem hv _) (in_reg τ (Nat.lt_succ_self _))
  refine ⟨u*z,Subring.mul_mem _ (incl T _ hu) ((a.torRing hc fit).2 hz),?_⟩
  rw [mul_assoc,← h,a.boundary_value hi]
  have hy := a.y_unit hc
  calc
    _ = (a.y * τ (coordP K v.2)) ^ d * (τ (productX K (dimQ q)) * τ (X (dimQ q))) *
        atT τ α (graphP q) := by rw [hy,hp,one_pow,one_mul,one_mul]
    _ = _ := by rw [mul_pow]; unfold u d; ring
end LocalRows
end R31Glue63
end

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Glue63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v w : Pivot} {l b : Site} {τ ρ : RingP K →+* F}
  {i j : Patch F} {m n : ℕ} {R S : Subring F}

open TrivSqZeroExt R31Model59
/-- Logarithmic direction k on the Laurent presentation. Inverse slot n
has derivative minus itself. -/
def euler (k : Fin n) (p : RingP K) :=
  X k.val * pderiv k.val p - X n * pderiv n p

theorem product_der (t d : ℕ) :
    X t * pderiv t (productX K d) = if t < d then productX K d else 0 := by
  induction d with
  | zero => simp [productX]
  | succ d ih =>
    rw [show productX K (d+1) = productX K d * X d by simp [productX,List.range_succ],
      pderiv_mul,mul_add,← mul_assoc,ih]
    by_cases h : d = t
    · subst d; simp; ring
    rw [pderiv_X_of_ne h]
    by_cases ht : t < d
    · simp [ht, Nat.lt_succ_of_lt ht]
    simp [ht,show ¬ t < d+1 by omega]

def pair (x y : F) : DualNumber F := ⟨x,y⟩

def jet (τ : RingP K →+* F) (k : Fin n) : RingP K →+* DualNumber F where
  toFun p := pair (τ p) (τ (euler k p))
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp [euler];rfl)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp [euler];rfl)
  map_add' p r := by
    apply TrivSqZeroExt.ext (map_add _ _ _)
    change τ (euler k (p+r)) = τ (euler k p) + τ (euler k r)
    simp only [euler,map_add,map_sub,map_mul]; ring
  map_mul' p r := by
    apply TrivSqZeroExt.ext (map_mul _ _ _)
    rw [snd_mul,op_smul_eq_mul,smul_eq_mul]
    change τ (euler k (p*r)) = τ p * τ (euler k r) + τ (euler k p) * τ r
    simp only [euler,pderiv_mul,map_add,map_sub,map_mul]; ring

theorem jet_ker (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (k : Fin (dimQ q)) :
    RingHom.ker τ ≤ RingHom.ker (jet τ k) := by
  rw [ht]
  apply (below_ideal _ _ _).mpr
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  apply RingHom.mem_ker.mpr
  have hv : readP α (torusEq q) ∈ RingHom.ker τ := ht.symm ▸ gen _ List.mem_cons_self
  refine TrivSqZeroExt.ext ?_ ?_
  · exact RingHom.mem_ker.mp hv
  change τ (euler k _) = 0
  suffices euler k (readP α (torusEq q)) = 0 by rw [this,map_zero]
  rw [torus_read hc,euler,map_sub,map_sub,pderiv_mul,pderiv_mul,
    pderiv_X_of_ne k.isLt.ne',pderiv_X_self]
  simp only [show pderiv k.val (1 : RingP K) = 0 by simp,show pderiv (dimQ q) (1 : RingP K) = 0 by simp,sub_zero,mul_add,← mul_assoc _ (pderiv _ _),product_der]
  simp [k.isLt]; ring

theorem jet_regular (k : Fin n) {p : Poly} (hp : Fits (n+1) p) :
    (jet τ k (readP α p)).snd ∈ reg τ (n+1) := by
  let T := reg τ (n+1)
  have h (x : Small K (n+1)) : (jet τ k (inc x)).snd ∈ T := by
    induction x using MvPolynomial.induction_on with
    | C c => change τ (euler k (inc (C c))) ∈ T; simp [inc,euler]
    | add a b ha hb =>
      rw [show inc (a+b) = inc a + inc b by simp [inc],map_add,snd_add]
      exact T.add_mem ha hb
    | mul_X a i ha =>
      rw [show inc (a*X i) = inc a * X i.val by simp [inc],map_mul,snd_mul,op_smul_eq_mul,smul_eq_mul]
      apply T.add_mem
      · apply T.mul_mem (show τ (inc a) ∈ T from ⟨a,rfl⟩)
        change τ (euler k (X i.val)) ∈ T
        rw [euler,pderiv_X,pderiv_X,Pi.single_apply,Pi.single_apply,map_sub,map_mul,map_mul]
        apply T.sub_mem
        · exact T.mul_mem (in_reg _ (Nat.lt_succ_of_lt k.isLt)) (by split <;> simp)
        exact T.mul_mem (in_reg _ (Nat.lt_succ_self _)) (by split <;> simp)
      exact T.mul_mem ha (in_reg τ i.isLt)
  obtain ⟨x,hx⟩ := on_width (α := α) hp
  rw [← hx]; exact h x

theorem graph_ne [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) : atT τ α (graphP q) ≠ 0 := by
  obtain ⟨_,r,_,_,_,_,_,_,_,hd,_,_,_,_,h,_⟩ := hi.basis
  let k : Fin (dimQ q) := ⟨r+1,by omega⟩
  have hn : pderiv (dimQ q) (readP α (graphP q)) = 0 := by
    obtain ⟨x,hx⟩ := on_width (α := α) hi.boundedGraph
    rw [← hx]
    clear hx
    induction x using MvPolynomial.induction_on with
    | C c => simp [inc]
    | add a b ha hb => rw [show inc (a+b) = inc a + inc b by simp [inc],map_add,ha,hb,add_zero]
    | mul_X a i ha =>
      rw [show inc (a*X i) = inc a * X i.val by simp [inc],pderiv_mul,
        pderiv_X_of_ne i.isLt.ne,ha,zero_mul,mul_zero,add_zero]
  intro hz
  have e := congrArg TrivSqZeroExt.snd (RingHom.mem_ker.mp
    (jet_ker hi.isolated ht k (RingHom.mem_ker.mpr hz)))
  change τ (euler k (readP α (graphP q))) = 0 at e
  rw [euler,hn,show k.val = r+1 from rfl,h,mul_one,mul_zero,sub_zero] at e
  exact tor_nonzero hi.isolated ht _ k.isLt e

def V (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (t : ℕ) (k : Fin (dimQ q)) :=
  (jet τ k (readP α (getP (embedP q s) t))).snd

namespace LocalRows
variable (a : LocalRows τ α q s v l i)

def velocity (a : LocalRows τ α q s v l i) (t : ℕ) (k : Fin (dimQ q)) :=
  (V τ α q s t k - a.ρ (X t) * V τ α q s (slot q v) k) / i.u

def lift (a : LocalRows τ α q s v l i) (k : Fin (dimQ q)) : RingP K →+* DualNumber F :=
  eval₂Hom ((jet τ k).comp C) (fun t => pair (a.ρ (X t)) (a.velocity t k))

include a
theorem liftX (k : Fin (dimQ q)) (t) :
    a.lift k (X t) = (pair (a.ρ (X t)) (a.velocity t k) : DualNumber F) := by simp [lift]

theorem liftC (k : Fin (dimQ q)) (c : K) : a.lift k (C c) = jet τ k (C c) := by simp [lift]

theorem liftNorm (k : Fin (dimQ q)) (t) (ht : t < widthQ q s) :
    a.lift k (X t) * jet τ k (readP α (getP (embedP q s) (slot q v))) =
    jet τ k (readP α (getP (embedP q s) t)) := by
  rw [a.liftX]
  apply TrivSqZeroExt.ext
  · exact a.point.norm t ht
  rw [snd_mul,op_smul_eq_mul,smul_eq_mul]
  change a.ρ (X t) * V τ α q s (slot q v) k + a.velocity t k * U τ α q s (slot q v) =
    V τ α q s t k
  rw [← a.coord,velocity,div_mul_cancel₀ _ i.hu]; ring

theorem twist_relation (hc : Isolates (fieldQ q) (σ α)) (k : Fin (dimQ q))
    {p : Poly} (hp : Fits (widthQ q s) p) (hh : ∀ t ∈ p, t.1.length = degreeP p) :
    jet τ k (readP α (substP (fieldQ q) (embedP q s) p)) =
      a.lift k (readP α p) * jet τ k (readP α (getP (embedP q s) (slot q v))) ^ degreeP p := by
  let Y := fun t => jet τ k (readP α (getP (embedP q s) t))
  rw [read_subst hc,show readP α p = (p.map fun t => monomial (expo t.1) (t.2.eval α)).sum from rfl,
    map_list_sum,map_list_sum,← List.sum_map_mul_right]
  apply congrArg List.sum
  simp only [List.map_map]
  apply List.map_congr_left
  intro t ht
  have hw : (t.1.map Y).prod = a.lift k (t.1.map X).prod * Y (slot q v) ^ degreeP p := by
    rw [map_list_prod,List.map_map,← hh t ht]
    have eq : t.1.map Y = t.1.map (fun j => a.lift k (X j) * Y (slot q v)) :=
      List.map_congr_left (fun j hj => (a.liftNorm k _ ((hp _ ht).1 j hj)).symm)
    rw [eq,List.prod_map_mul,List.map_const',List.prod_replicate]; rfl
  simp only [Function.comp_apply,word_eval,map_mul,a.liftC,map_list_prod (jet τ k),List.map_map]
  exact (congrArg (jet τ k (C (t.2.eval α)) * ·) hw).trans (mul_assoc _ _ _).symm

theorem lift_zero (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (k : Fin (dimQ q)) (p) (hp : p ∈ l.1.2) : a.lift k (readP α p) = 0 := by
  have hu : IsUnit (jet τ k (readP α (getP (embedP q s) (slot q v)))) :=
    isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr a.point.hu)
  have base : ideal α (baseI q s v) ≤ RingHom.ker (a.lift k) := by
    apply (below_ideal _ _ _).mpr
    intro f hf
    rw [RingHom.mem_ker]
    rcases List.mem_cons.mp hf with rfl|hf
    · rw [read_sub,read_atom,read_one,map_sub,map_one,sub_eq_zero]
      apply hu.mul_left_cancel
      rw [mul_comm,a.liftNorm k _ a.bound,mul_one]
    obtain ⟨⟨hfit,hdeg⟩,hz⟩ := cl.1 _ hf
    have he := Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [← ht] at he
    have e := RingHom.mem_ker.mp (jet_ker hc ht k he)
    rw [a.twist_relation hc k hfit hdeg] at e
    exact (hu.pow _).mul_right_cancel (e.trans (zero_mul _).symm)
  have hs : IsUnit (a.lift k (readP α l.1.1)) := by
    apply isUnit_iff_isUnit_fst.mpr
    have eq : (fstHom F F F).toRingHom.comp (a.lift k) = a.ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c; rw [RingHom.comp_apply,a.liftC,a.point.co]; rfl
      intro t; rw [RingHom.comp_apply,a.liftX]; rfl
    change IsUnit (((fstHom F F F).toRingHom.comp (a.lift k)) (readP α l.1.1))
    rw [eq,← a.principal]
    exact isUnit_iff_ne_zero.mpr (div_ne_zero i.hh (pow_ne_zero _ i.hu))
  let m := widthQ q s
  let r := eval₂Hom ((jet τ k).comp C) (fun t => if t = m then ↑hs.unit⁻¹ else a.lift k (X t))
  have fixed {f : Poly} (h : Fits m f) : r (readP α f) = a.lift k (readP α f) := by
    apply read_congr _ _ _ _ h
    · intro c; simp [r,a.liftC]
    intro t h; simp [r,h.ne]
  have sub : ideal α (siteI q s v l) ≤ RingHom.ker r := by
    apply (below_ideal _ _ _).mpr
    intro f hf
    rw [RingHom.mem_ker]
    rcases List.mem_cons.mp hf with rfl|hf
    · rw [inverseEq,read_sub,read_mul hc,read_atom,read_one,map_sub,map_mul,map_one,
        fixed (a.frame.ambient _ List.mem_cons_self),sub_eq_zero]
      simp [r,m]
    rw [fixed (base_fits cl a.point.valid _ hf)]
    exact RingHom.mem_ker.mp (base (gen _ hf))
  rw [← fixed (a.frame.ambient _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))]
  exact RingHom.mem_ker.mp (sub (Ideal.Quotient.eq_zero_iff_mem.mp (a.frame.restrict p hp)))

theorem vel_tor (hc : Isolates (fieldQ q) (σ α)) (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p)
    (t) (ht : t < widthQ q s) (k : Fin (dimQ q)) :
    a.velocity t k ∈ away (reg τ (dimQ q+1)) i.h := by
  let T := reg τ (dimQ q+1)
  have hv (u) (hu : u < widthQ q s) : V τ α q s u k ∈ away T i.h := by
    rw [← R31Resolve60.embed_len] at hu
    exact incl T _ (jet_regular _ (embed_fit hc fit _ (by simp [getP,hu])))
  rw [velocity,div_eq_mul_inv]
  obtain ⟨hu,h⟩ := a.torRing hc fit
  exact Subring.mul_mem _ (Subring.sub_mem _ (hv _ ht) (Subring.mul_mem _ (h (a.atX _ ht))
    (hv _ a.bound))) hu

theorem vel_change (c : LocalRows τ α q s w b j) (t) (ht : t < widthQ q s) (k : Fin (dimQ q)) :
    a.velocity t k = (j.u / i.u) *
      (c.velocity t k - a.ρ (X t) * c.velocity (slot q v) k) := by
  rw [velocity,velocity,velocity,a.norm t ht,c.norm _ ht,c.norm _ a.bound,← a.coord]
  field_simp [i.hu,j.hu]
  ring

theorem vel_log (hc : Isolates (fieldQ q) (σ α)) (t k : Fin (dimQ q)) :
    a.y * a.velocity (slot q (v.1,t.val+1)) k -
      a.ρ (X (slot q (v.1,t.val+1))) * a.velocity (slot q (v.1,0)) k =
      if t = k then a.y * a.ρ (X (slot q (v.1,t.val+1))) else 0 := by
  have hb := (pivot_bound a.point.valid).1
  have hj := Nat.succ_lt_succ t.isLt
  have h0 := Nat.zero_lt_succ (dimQ q)
  have hh : a.lift k (X (slot q (v.1,t.val+1))) =
      a.lift k (X (slot q (v.1,0))) * jet τ k (X t.val) := by
    have hu : IsUnit (jet τ k (readP α (getP (embedP q s) (slot q v)))) :=
      isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr a.point.hu)
    apply hu.mul_right_cancel
    rw [mul_right_comm _ (jet τ k (X t.val)),a.liftNorm _ _ (slot_lt hb hj),
      a.liftNorm _ _ (slot_lt hb h0),column hc hb hj,column hc hb h0,coordP,coordP,mul_one,map_mul]
  rw [a.liftX,a.liftX] at hh
  have e := congrArg TrivSqZeroExt.snd hh
  rw [snd_mul,op_smul_eq_mul,smul_eq_mul] at e
  change a.velocity _ k = a.y * τ (euler k (X t.val)) + a.velocity _ k * τ (X t.val) at e
  rw [e,a.col hc _ hj,coordP,euler,pderiv_X_of_ne t.isLt.ne,mul_zero,sub_zero]
  by_cases h : t = k
  · subst t; rw [ite_eq_left rfl,pderiv_X_self,mul_one]; ring
  rw [ite_eq_right h,pderiv_X_of_ne (show t.val ≠ k.val from fun h' => h (Fin.ext h')),mul_zero,map_zero]; ring
end LocalRows
end R31Glue63
end

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Glue63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v w : Pivot} {l b : Site} {τ ρ : RingP K →+* F}
  {i j : Patch F} {m n : ℕ} {R S : Subring F}

open Matrix
section Algebra
variable {A B D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def Inside (R : Subring F) (M : Matrix A B F) : Prop := ∀ x y, M x y ∈ R

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem Inside.mono {M : Matrix A B F} (h : Inside R M) (s : R ≤ S) : Inside S M :=
  fun x y => s (h x y)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem Inside.mul {M : Matrix A B F} {N : Matrix B D F} (h : Inside R M) (k : Inside R N) :
    Inside R (M*N) := by
  intro x y
  rw [Matrix.mul_apply]
  exact R.sum_mem fun t _ => R.mul_mem (h x t) (k t y)

theorem Inside.det {M : Matrix A A F} (h : Inside R M) : M.det ∈ R := by
  let N : Matrix A A R := Matrix.of fun x y => ⟨M x y,h x y⟩
  have e : R.subtype.mapMatrix N = M := rfl
  rw [← e,← RingHom.map_det]; exact N.det.property

theorem Inside.inv {M : Matrix A A F} (h : Inside R M) (u : M.det⁻¹ ∈ R) :
    Inside R M⁻¹ := by
  intro x y
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  apply R.mul_mem u
  apply Inside.det
  intro i j
  by_cases hi : i = y
  · subst i
    rw [Matrix.updateRow_self,Pi.single_apply]; split <;> simp
  rw [Matrix.updateRow_ne hi]
  exact h i j

/-- Both ordered arrays have the same conormal rows. No permutation is
introduced when passing to the last block. -/
theorem wedge_algebra (M P : Matrix (A ⊕ B) (A ⊕ B) F)
    (X : Matrix (A ⊕ B) B F) (J W : Matrix B B F) (u : IsUnit M.det)
    (eq : ∀ x, P (.inl x) = M (.inl x))
    (hM : M * X = Matrix.fromRows 0 J) (hP : P * X = Matrix.fromRows 0 W) :
    P.det * J.det = M.det * W.det := by
  let C : Matrix (A ⊕ B) (A ⊕ B) F := P * M⁻¹
  have h : C * M = P := by rw [show C = _ from rfl,Matrix.mul_assoc,nonsing_inv_mul M u,mul_one]
  have top (x : A) (y) : C (.inl x) y = (1 : Matrix (A ⊕ B) (A ⊕ B) F) (.inl x) y := by
    change (P * M⁻¹) _ _ = _
    have e : (P * M⁻¹) (.inl x) y = (M * M⁻¹) (.inl x) y := by
      rw [Matrix.mul_apply,Matrix.mul_apply,eq]
    rw [e,mul_nonsing_inv M u]
  have h11 : C.toBlocks₁₁ = 1 := by
    ext x y
    change C (.inl x) (.inl y) = _
    rw [top]; simp [Matrix.one_apply]
  have h12 : C.toBlocks₁₂ = 0 := by
    ext x y
    change C (.inl x) (.inr y) = _
    rw [top]; simp
  have hd : C.det = C.toBlocks₂₂.det := by
    have hh := Matrix.fromBlocks_toBlocks C
    rw [h11,h12] at hh
    exact (congrArg Matrix.det hh.symm).trans (by rw [det_fromBlocks_zero₁₂,det_one,one_mul])
  have he := (Matrix.mul_assoc C M X).symm.trans ((congrArg (· * X) h).trans hP)
  rw [hM] at he
  have bot : C.toBlocks₂₂ * J = W := by
    ext x y
    have e := congrArg (fun D => D (Sum.inr x) y) he
    simpa [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.toBlocks₂₂] using e
  rw [← h,Matrix.det_mul,hd,← bot,Matrix.det_mul]; ring
end Algebra

open R31Model59 TrivSqZeroExt
abbrev Ix (q : Request) (l : Site) := Fin l.1.2.length ⊕ Fin (dimQ q)
abbrev pos {q : Request} {l : Site} (x : Ix q l) := (finSumFinEquiv x).val

/-- Literal entries of the encoded matrix, simultaneously reindexed. -/
def array (r : RingP K →+* F) (α : K) (q : Request) (l : Site) (L : List Polys) :
    Matrix (Ix q l) (Ix q l) F :=
  Matrix.of fun x y => r (readP α (getP (L[(finSumFinEquiv x).val]?.getD []) (finSumFinEquiv y).val))

theorem encoded (hc : Isolates (fieldQ q) (σ α)) (r : RingP K →+* F)
    (h : l.1.2.length + dimQ q = widthQ q s) (L : List Polys) (hL : L.length = widthQ q s) :
    r (readP α (detP (fieldQ q) L)) = (array r α q l L).det := by
  let : Algebra K F := (r.comp C).toAlgebra
  let x : ℕ → F := fun t => r (X t)
  have he (p : Poly) : r (readP α p) = ev α x p := by
    simp only [R31Atlas59.readP,ev,map_list_sum,List.map_map,Function.comp_def,word_eval,map_mul,
      map_list_prod]; rfl
  rw [he,eval_det hc _ _ _ hL]
  let e := R31Lines60.Conormal.both (q := q) (l := l) h
  rw [← Matrix.det_submatrix_equiv_self e]
  apply congrArg Matrix.det
  ext i j
  exact (he _).symm

theorem diff_read (r r' : RingP K →+* F) (co : ∀ c, r (C c) = r' (C c))
    (hx : ∀ t < m, r (X t) = r' (X t)) {p : Poly} (hp : Fits m p) (t) :
    r (readP α (partialP t p)) = r' (readP α (partialP t p)) := by
  apply read_congr _ _ co hx
  intro x h
  obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hh
  refine ⟨?_,(hp a ha).2⟩
  rw [cut_eq (List.mem_range.mp (List.mem_filter.mp hk).1)]
  exact fun i hi => (hp a ha).1 _ (List.mem_of_mem_eraseIdx hi)

namespace LocalRows
variable (a : LocalRows τ α q s v l i)
def rows (q : Request) (s : Spec) (l : Site) :=
  (l.1.2 ++ l.2.1.1 ++ l.2.1.2).map (jac (widthQ q s))
def pulls (q : Request) (s : Spec) (v : Pivot) (l : Site) :=
  l.1.2.map (jac (widthQ q s)) ++ (tailY q v).map (logRow (fieldQ q) (widthQ q s) (y0 q v))
def M (a : LocalRows τ α q s v l i) := array a.ρ α q l (rows q s l)
def P (a : LocalRows τ α q s v l i) := array a.ρ α q l (pulls q s v l)
def D (a : LocalRows τ α q s v l i) : Matrix (Ix q l) (Fin (dimQ q)) F :=
  Matrix.of fun x k => a.velocity (finSumFinEquiv x).val k
def J (a : LocalRows τ α q s v l i) := (a.M * a.D).submatrix Sum.inr id
def W (a : LocalRows τ α q s v l i) :=
  Matrix.diagonal fun t : Fin (dimQ q) => a.y * a.ρ (X (slot q (v.1,t.val+1)))

include a
theorem ix (x : Ix q l) : (finSumFinEquiv x).val < widthQ q s :=
  (R31Lines60.Conormal.both (l := l) (q := q) a.frame.codim x).isLt

theorem len : (l.1.2 ++ l.2.1.1 ++ l.2.1.2).length = widthQ q s := by
  rw [List.append_assoc,List.length_append,a.frame.params,a.frame.codim]

theorem evalM (hc : Isolates (fieldQ q) (σ α)) :
    a.ρ (readP α (frameJ q s l)) = a.M.det :=
  encoded hc _ a.frame.codim (rows q s l) (by rw [rows,List.length_map,a.len])

theorem evalP (hc : Isolates (fieldQ q) (σ α)) :
    a.ρ (readP α (pullJ q s v l)) = a.P.det :=
  encoded hc _ a.frame.codim (pulls q s v l) (by
    simp only [pulls,List.length_append,List.length_map,tailY,List.length_range,a.frame.codim])

theorem row_entry (r : RingP K →+* F) (x y : Ix q l) :
    array r α q l (rows q s l) x y =
      r (readP α (partialP (finSumFinEquiv y).val
        (getP (l.1.2 ++ l.2.1.1 ++ l.2.1.2) (finSumFinEquiv x).val))) := by
  have h := a.ix y
  have e := a.ix x
  rw [← a.len] at e
  simp only [array,rows,Matrix.of_apply,List.getElem?_map,List.getElem?_eq_getElem e,
    Option.map_some,Option.getD_some,getP,jac,List.getElem?_range h]

theorem row_fit (x : Ix q l) :
    Fits (widthQ q s) (getP (l.1.2 ++ l.2.1.1 ++ l.2.1.2) (finSumFinEquiv x).val) := by
  have e := a.ix x
  rw [← a.len] at e
  apply a.frame.ambient _ (List.mem_cons_of_mem _ _)
  rw [← List.append_assoc]
  rw [getP,List.getElem?_eq_getElem e,Option.getD_some]; exact List.getElem_mem _

theorem at_cut (x y : Ix q l) :
    array a.cut α q l (rows q s l) x y = a.M x y := by
  rw [M,a.row_entry,a.row_entry]
  exact diff_read _ _ (fun k => (a.cutC k).trans (a.point.co k).symm)
    (fun _ h => a.cutX _ h.le) (a.row_fit x) _

theorem inM : Inside i.R a.M := by
  intro x y; rw [← a.at_cut]; exact a.cut_mem _

theorem etale (hc : Isolates (fieldQ q) (σ α)) (cl : Closure α q s) :
    IsUnit a.M.det ∧ a.M.det⁻¹ ∈ i.R := by
  have hm : (1 : RingP K) ∈ ideal α (frameJ q s l :: siteI q s v l) := by
    have h : readP α unitP ∈ ideal α (frameJ q s l :: siteI q s v l) := one_gen a.frame.etale
    rwa [read_one] at h
  obtain ⟨z,t,ht,he⟩ := (cons_ideal _ _ _ _).mp hm
  have h := congrArg a.cut he
  rw [map_one,map_add,map_mul,RingHom.mem_ker.mp (a.cut_site hc cl ht),add_zero,
    show frameJ q s l = detP (fieldQ q) (rows q s l) from rfl,
    encoded (l := l) hc _ a.frame.codim (rows q s l) (by rw [rows,List.length_map,a.len]),
    show array a.cut α q l (rows q s l) = a.M from Matrix.ext a.at_cut] at h
  exact ⟨IsUnit.of_mul_eq_one (a.cut z) ((mul_comm _ _).trans h.symm),eq_inv_of_mul_eq_one_left h.symm ▸ a.cut_mem z⟩

theorem same (x : Fin l.1.2.length) : a.P (.inl x) = a.M (.inl x) := by
  funext y
  simp only [P,M,array,Matrix.of_apply,finSumFinEquiv_apply_left,Fin.val_castAdd,
    pulls,rows,List.map_append,List.append_assoc,List.getElem?_append_left
      (show x.val < (l.1.2.map (jac (widthQ q s))).length by simp)]

theorem chain_rule (p : Poly) (hf : Fits (widthQ q s) p) (k : Fin (dimQ q)) :
    (a.lift k (readP α p)).snd = ∑ t : Ix q l,
      a.ρ (readP α (partialP (finSumFinEquiv t).val p)) * a.D t k := by
  let : Algebra K F := (τ.comp C).toAlgebra
  let x : ℕ → F := fun t => a.ρ (X t)
  let y : ℕ → F := fun t => if t < widthQ q s then a.velocity t k else 0
  have he (u : Poly) : a.ρ (readP α u) = ev α x u := by
    simp only [R31Atlas59.readP,ev,map_list_sum,List.map_map,Function.comp_def,word_eval,map_mul,
      map_list_prod,a.point.co]; rfl
  have hl : a.lift k (readP α p) = ev α (tangent x y) p := by
    rw [← Ar.word_map]
    apply read_congr _ (aeval (tangent x y)).toRingHom _ _ hf
    · intro c
      rw [a.liftC,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
      refine TrivSqZeroExt.ext rfl ?_
      change τ (euler k (C c)) = 0
      simp [euler]
    intro t ht
    change _ = aeval (tangent x y) (X t)
    rw [aeval_X,a.liftX]
    apply TrivSqZeroExt.ext
    · rw [tangent_fst]; rfl
    rw [tangent_snd]; simp only [y,ht,↓reduceIte]; rfl
  rw [hl,R31Model59.differential α x y (m := widthQ q s) (fun t h => by simp [y,Nat.not_lt.mpr h]),
    ← Equiv.sum_comp (R31Lines60.Conormal.both (l := l) (q := q) a.frame.codim)]
  apply Finset.sum_congr rfl
  intro t _
  rw [he]; change _ * y (finSumFinEquiv t).val = _
  simp only [y,a.ix t,↓reduceIte]; rfl

theorem projected (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    a.M * a.D = Matrix.fromRows 0 a.J := by
  ext x k
  cases x with
  | inr t => rfl
  | inl x =>
    have e := a.chain_rule _ (a.row_fit (.inl x)) k
    simp only [finSumFinEquiv_apply_left,Fin.val_castAdd,getP,List.append_assoc,
      List.getElem?_append_left x.isLt] at e
    have hm : (l.1.2[x.val]?.getD []) ∈ l.1.2 := by simp
    rw [a.lift_zero hc ht cl k _ hm] at e
    rw [Matrix.mul_apply]
    simp only [M,a.row_entry,finSumFinEquiv_apply_left,Fin.val_castAdd,getP,List.append_assoc,
      List.getElem?_append_left x.isLt]
    exact e.symm

theorem atom_grad (t : ℕ) (ht : t < widthQ q s) (k : Fin (dimQ q)) :
    (∑ x : Ix q l, a.ρ (readP α (partialP (finSumFinEquiv x).val (atom t))) * a.D x k) =
    a.velocity t k := by
  rw [← a.chain_rule _ (by simp [Fits,atom,ht]),read_atom,a.liftX]; rfl

theorem pulled (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    a.P * a.D = Matrix.fromRows 0 a.W := by
  have h := a.projected hc ht cl
  ext x k
  cases x with
  | inl x => rw [Matrix.mul_apply,a.same,← Matrix.mul_apply,h]; rfl
  | inr t =>
    have hb := (pivot_bound a.point.valid).1
    let z := slot q (v.1,0)
    let d := slot q (v.1,t.val+1)
    have entry (x : Ix q l) : a.P (.inr t) x =
        a.y * a.ρ (readP α (partialP (finSumFinEquiv x).val (atom d))) -
        a.ρ (X d) * a.ρ (readP α (partialP (finSumFinEquiv x).val (atom z))) := by
      have hx := a.ix x
      simp [P,array,pulls,tailY,logRow,getP,hx,y0,read_sub,read_mul hc,read_atom,y,z,d]
    rw [Matrix.mul_apply]
    simp only [entry,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [a.atom_grad _ (slot_lt hb (Nat.succ_lt_succ t.isLt)),a.atom_grad _ (slot_lt hb (Nat.zero_lt_succ _))]
    change _ = a.W t k
    rw [W,Matrix.diagonal_apply]; exact a.vel_log hc t k
end LocalRows
end R31Glue63
end

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Glue63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v w : Pivot} {l b : Site} {τ ρ : RingP K →+* F}
  {i j : Patch F} {m n : ℕ} {R S : Subring F}

open Matrix
namespace LocalRows
variable (a : LocalRows τ α q s v l i)
include a

theorem detW (hc : Isolates (fieldQ q) (σ α)) :
    a.W.det = a.y ^ dimQ q * a.ρ (readP α (prodP (fieldQ q) (tailY q v))) := by
  rw [W,Matrix.det_diagonal,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,read_prod hc,tailY,map_list_prod,List.map_map,List.map_map]
  simp only [Function.comp_def,read_atom]
  rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range,← Fin.prod_univ_eq_prod_range]

theorem w_ne (hc : Isolates (fieldQ q) (σ α)) : a.W.det ≠ 0 := by
  have ht := a.point.tor
  rw [torus_read hc,map_sub,map_mul,map_one,sub_eq_zero] at ht
  rw [a.detW hc,a.tail hc]
  exact mul_ne_zero (pow_ne_zero _ (a.y_ne hc))
    (mul_ne_zero (pow_ne_zero _ (a.y_ne hc)) (left_ne_zero_of_mul_eq_one ht))

theorem quotient (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    a.P.det * a.J.det = a.M.det * a.W.det :=
  wedge_algebra _ _ _ _ _ (a.etale hc cl).1 a.same (a.projected hc ht cl) (a.pulled hc ht cl)

theorem j_unit (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    IsUnit a.J.det := by
  have h := mul_ne_zero (a.etale hc cl).1.ne_zero (a.w_ne hc)
  rw [← a.quotient hc ht cl] at h
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)


/-- The ordered numerator does not vanish identically. This uses only Frame,
the actual normalized point, and its kernel, before choosing a multiplier. -/
theorem numerator [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    a.ρ (readP α (factorLeft q s v l)) ≠ 0 := by
  have hc := hi.isolated
  have h := mul_ne_zero (a.etale hc cl).1.ne_zero (a.w_ne hc)
  rw [← a.quotient hc ht cl] at h
  have hp := a.point.tor
  rw [torus_read hc,map_sub,map_mul,map_one,sub_eq_zero] at hp
  have hn : a.B ≠ 0 := by
    rw [a.boundary_value hi]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (a.y_ne hc)) (left_ne_zero_of_mul_eq_one hp))
      (graph_ne hi ht)
  obtain ⟨z,_,he⟩ := (a.contact hi cl).1
  rw [he] at hn
  rw [factorLeft,read_prod hc]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_mul,mul_one,read_pow hc,
    map_pow,a.evalP hc,y0,read_atom]
  exact mul_ne_zero (right_ne_zero_of_mul hn) (mul_ne_zero (left_ne_zero_of_mul h)
    (pow_ne_zero _ (a.y_ne hc)))
end LocalRows

structure Chart (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec)
    (v : Pivot) (l : Site) (i : Patch F) extends LocalRows τ α q s v l i where
  jacobian : ρ (readP α (factorLeft q s v l)) = ρ (readP α (denom q s v l)) * i.δ
  logRegular : ∀ p ∈ basics q, i.δ * atT τ α p ∈ i.R

def Chart.toLocalFrame (a : Chart τ α q s v l i) : LocalFrame τ α q s v l i :=
  ⟨a.ρ,a.point,a.kernel.le,a.frame,a.coord,a.ringEq,a.principal,a.jacobian,a.logRegular⟩

open LocalRows
namespace Chart
variable (a : Chart τ α q s v l i)
include a
/-- The coded degree is retained. This identity is cleared before any
specialization and has no inverse of the graph. -/
theorem cleared [NumberField K] (hi : InputData σ α q) :
    a.E * a.P.det * a.y ^ degreeP (graphP q) =
      a.M.det * a.W.det * (a.y ^ degreeP (graphP q) * atT τ α (graphP q)) * i.δ := by
  have hc := hi.isolated
  have e := a.jacobian
  rw [factorLeft,denom,read_prod hc,read_prod hc] at e
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_pow hc,map_mul,
    map_pow,mul_one,a.evalP hc,a.evalM hc,a.graph hi a.point.co (fun _ _ => rfl)] at e
  rw [a.detW hc]
  unfold E
  rw [y0,read_atom] at e
  unfold y at *
  simpa only [mul_assoc] using e

theorem oriented [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    a.E = a.J.det * atT τ α (graphP q) * i.δ := by
  have hc := hi.isolated
  have h : a.P.det ≠ 0 := by
    have e := mul_ne_zero (a.etale hc cl).1.ne_zero (a.w_ne hc)
    rw [← a.quotient hc ht cl] at e
    exact left_ne_zero_of_mul e
  apply mul_right_cancel₀ h
  apply mul_right_cancel₀ (pow_ne_zero (degreeP (graphP q)) (a.y_ne hc))
  rw [a.cleared hi,← a.quotient hc ht cl]
  ring

theorem normalized_rows (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    Inside i.R (a.D * a.J⁻¹) := by
  obtain ⟨hu,hv⟩ := a.etale hc cl
  have eq : a.D * a.J⁻¹ = a.M⁻¹ * Matrix.fromRows 0 (1 : Matrix (Fin (dimQ q)) _ F) := by
    rw [← mul_nonsing_inv a.J (a.j_unit hc ht cl)]
    have e := congrArg (· * a.J⁻¹) (a.projected hc ht cl)
    rw [Matrix.fromRows_mul,Matrix.zero_mul] at e
    rw [← e]
    exact (by rw [Matrix.mul_assoc a.M a.D,← Matrix.mul_assoc a.M⁻¹ a.M,nonsing_inv_mul a.M hu,Matrix.one_mul] :
      a.D * a.J⁻¹ = a.M⁻¹ * ((a.M * a.D) * a.J⁻¹))
  rw [eq]
  apply (a.inM.inv hv).mul
  rintro (x|x) y
  · exact i.R.zero_mem
  change (1 : Matrix (Fin (dimQ q)) (Fin (dimQ q)) F) x y ∈ i.R
  rw [Matrix.one_apply]; split <;> simp

theorem change_rows (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (c : Chart τ α q s w b j) : Inside (away j.R (tag i j)) (a.D * c.J⁻¹) := by
  let S := away j.R (tag i j)
  let h (t) (u) := ∑ k, c.velocity t k * c.J⁻¹ k u
  have mem (t) (ht' : t < widthQ q s) (u) : h t u ∈ S := by
    let e := R31Lines60.Conormal.both (q := q) (l := b) c.frame.codim
    obtain ⟨x,hx⟩ := e.surjective ⟨t,ht'⟩
    have he : (finSumFinEquiv x).val = t := congrArg Fin.val hx
    have H := c.normalized_rows hc ht cl x u
    rw [Matrix.mul_apply] at H
    simp only [D,Matrix.of_apply,he] at H
    exact incl _ _ H
  intro x u
  let t := (finSumFinEquiv x).val
  have hx := a.ix x
  have e : (a.D * c.J⁻¹) x u =
      (j.u/i.u) * (h t u - a.ρ (X t) * h (slot q v) u) := by
    rw [Matrix.mul_apply]
    simp only [D,Matrix.of_apply,a.vel_change c.toLocalRows _ hx,mul_assoc,sub_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rfl
  rw [e]
  exact S.mul_mem (a.reciprocal c.toLocalRows) (S.sub_mem (mem _ hx _)
    (S.mul_mem (a.across hc c.toLocalRows (a.atX t hx)) (mem _ a.bound _)))

theorem change_matrix (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (c : Chart τ α q s w b j) :
    Inside (away j.R (tag i j)) (a.J * c.J⁻¹) := by
  have h := (a.inM.mono (a.across hc c.toLocalRows)).mul (a.change_rows hc ht cl c)
  rw [← Matrix.mul_assoc,a.projected hc ht cl,Matrix.fromRows_mul] at h
  exact fun x y => h (.inr x) y

theorem inverse_maps (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (c : Chart τ α q s w b j) :
    Inside (away j.R (tag i j)) (a.J * c.J⁻¹) ∧
    Inside (away j.R (tag i j)) (c.J * a.J⁻¹) ∧
    (a.J * c.J⁻¹) * (c.J * a.J⁻¹) = 1 ∧ (c.J * a.J⁻¹) * (a.J * c.J⁻¹) = 1 := by
  refine ⟨a.change_matrix hc ht cl c,?_,?_,?_⟩
  · rw [a.common hc c.toLocalRows]; exact c.change_matrix hc ht cl a
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc c.J⁻¹,nonsing_inv_mul _ (c.j_unit hc ht cl),
      Matrix.one_mul,mul_nonsing_inv _ (a.j_unit hc ht cl)]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc a.J⁻¹,nonsing_inv_mul _ (a.j_unit hc ht cl),
    Matrix.one_mul,mul_nonsing_inv _ (c.j_unit hc ht cl)]

theorem tor [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) : i.δ⁻¹ ∈ away (reg τ (dimQ q+1)) i.h := by
  have hc := hi.isolated
  let S := away (reg τ (dimQ q+1)) i.h
  have Dm : Inside S a.D := fun x k => a.vel_tor hc fit _ (a.ix x) k
  have Jm : Inside S a.J := fun x k =>
    ((a.inM.mono (a.torRing hc fit).2).mul Dm) (.inr x) k
  obtain ⟨z,hz,he⟩ := a.graph_div hi cl fit
  rw [a.oriented hi ht cl] at he
  have h : z * a.J.det * i.δ = 1 := by
    apply mul_left_cancel₀ (graph_ne hi ht)
    rw [mul_one]
    exact (by linear_combination -he)
  rw [← eq_inv_of_mul_eq_one_left h]
  exact S.mul_mem hz Jm.det

theorem overlap [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (c : Chart τ α q s w b j) (rad : Reduced i.R a.E) :
    j.δ / i.δ ∈ away j.R (tag i j) := by
  have hc := hi.isolated
  obtain ⟨z,hz,h⟩ := a.branches hi cl c.toLocalRows rad
  have hJ := (a.inverse_maps hc ht cl c).1.det
  rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv] at hJ
  rw [a.oriented hi ht cl,c.oriented hi ht cl] at h
  have e : j.δ / i.δ = z * (a.J.det * c.J.det⁻¹) := by
    rw [div_eq_iff i.hδ]
    apply mul_left_cancel₀ (mul_ne_zero (c.j_unit hc ht cl).ne_zero (graph_ne hi ht))
    rw [h]
    field_simp [(c.j_unit hc ht cl).ne_zero]
  rw [e]; exact Subring.mul_mem _ hz hJ
end Chart

def Constructed (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (i : Patch F) : Prop :=
  ∃ (v : Pivot) (l : Site) (a : Chart τ α q s v l i), Reduced i.R a.E

theorem mixed [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q])
    (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) (cl : Closure α q s)
    (L : List (Patch F)) (h : ∀ i ∈ L, Constructed τ α q s i) :
    Compatible (reg τ (dimQ q+1)) L := by
  have hc := hi.isolated
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i h'
    obtain ⟨_,_,a,_⟩ := h i h'
    exact a.tu hc fit
  · intro i h'
    obtain ⟨_,_,a,_⟩ := h i h'
    exact a.th hc fit
  · intro i h'
    obtain ⟨_,_,a,_⟩ := h i h'
    exact a.tor hi ht cl fit
  · intro i h' j h''
    obtain ⟨_,_,a,_⟩ := h i h'
    obtain ⟨_,_,c,_⟩ := h j h''
    exact a.pivot c.toLocalRows
  · intro i h' j h''
    obtain ⟨_,_,a,_⟩ := h i h'
    obtain ⟨_,_,c,_⟩ := h j h''
    exact a.tagMem c.toLocalRows
  intro i h' j h''
  obtain ⟨_,_,a,rad⟩ := h i h'
  obtain ⟨_,_,c,_⟩ := h j h''
  exact a.overlap hi ht cl c rad


open R31Model59 in
theorem Chart.reduced [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (a : Chart τ α q s v l i) : Reduced i.R a.E := by
  let hc := hi.isolated
  let : Algebra K F := (τ.comp C).toAlgebra
  let Q := patch q s l
  let m := Q.n
  let x : ℕ → F := fun t => if t < m then a.ρ (X t) else 0
  let z := Q.point α
  have hd : Fits m l.1.1 := a.frame.ambient _ List.mem_cons_self
  have eval (p : Poly) : a.ρ (readP α p) = ev α (fun t => a.ρ (X t)) p := by
    simp only [R31Atlas59.readP,ev,map_list_sum,List.map_map,Function.comp_def,word_eval,map_mul,
      map_list_prod,a.point.co]; rfl
  have between (p : Poly) (hp : Fits m p) : ev α x p = a.ρ (readP α p) :=
    (ev_bound (fits_clean hp) (fun t h => show x t = a.ρ (X t) by simp [x,h])).trans (eval p).symm
  have hz : ev α x Q.den = R31Resolve60.tag i i :=
    (between l.1.1 hd).trans a.principal.symm
  have hn : R31Resolve60.tag i i ≠ 0 := div_ne_zero i.hh (pow_ne_zero _ i.hu)
  have hQ : Q.Holds α x := by
    refine ⟨fun t h => by simp [x,Nat.not_lt.mpr (show m ≤ t from h)],?_,
      hz.symm ▸ isUnit_iff_ne_zero.mpr hn⟩
    intro p hp
    rw [between p (a.frame.ambient _
      (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))]
    exact RingHom.mem_ker.mp (a.site (Ideal.Quotient.eq_zero_iff_mem.mp (a.frame.restrict p hp)))
  obtain ⟨f,hf⟩ := Q.lift_point hQ
  have hmap (p : Small K m) : f (Q.incl α p) = a.ρ (inc p) := by
    induction p using MvPolynomial.induction_on with
    | C k =>
      rw [show inc (C k : Small K m) = C k by simp [inc],a.point.co]
      change (f.comp (Q.incl α)) (C k) = _
      rw [show (C k : Small K m) = algebraMap K (Small K m) k from rfl,AlgHom.commutes]; rfl
    | add p r hp hr => rw [show inc (p+r) = inc p + inc r by simp [inc],map_add,map_add,map_add,hp,hr]
    | mul_X p t hp =>
      rw [show inc (p*X t) = inc p * X t.val by simp [inc],map_mul,map_mul,map_mul,hp,
        ← Q.point_x]
      exact congrArg (a.ρ (inc p) * ·) ((congrFun hf t.val).trans (ite_eq_left t.isLt))
  let δ := (Q.generic α).2.2
  let r := (aeval (R := K) (fun t => if t = m then (↑δ.unit⁻¹ : Q.RingOn α) else z t)).toRingHom
  have fixed (p : Poly) (hp : Fits m p) : r (readP α p) = ev α z p := by
    change aeval _ _ = _
    rw [Ar.word_map]
    exact ev_bound (fits_clean hp) (fun _ h => ite_eq_right h.ne)
  have kill : ideal α (inverseEq (fieldQ q) l.1.1 m :: l.1.2) ≤ RingHom.ker r := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    rw [RingHom.mem_ker]
    rcases List.mem_cons.mp hp with rfl|hp
    · rw [inverseEq,read_sub,read_mul hc,read_atom,read_one,map_sub,map_mul,map_one,
        fixed _ hd,sub_eq_zero]
      have hm : r (X m) = ↑δ.unit⁻¹ := by simp [r]
      rw [hm]; exact δ.mul_val_inv
    rw [fixed _ (a.frame.ambient _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))]
    exact (Q.generic α).2.1 _ hp
  have base : ideal α (baseI q s v) ≤ RingHom.ker r :=
    (below_ideal _ _ _).mpr fun p hp =>
      kill (Ideal.Quotient.eq_zero_iff_mem.mp (a.frame.defineChart p hp))
  have point (p : Small K m) : r (inc p) = Q.incl α p := by
    induction p using MvPolynomial.induction_on with
    | C k =>
      rw [show inc (C k : Small K m) = C k by simp [inc]]
      change aeval _ (C k) = _
      rw [aeval_C,show (C k : Small K m) = algebraMap K (Small K m) k from rfl,AlgHom.commutes]
    | add p s hp hs =>
      rw [show inc (p+s) = inc p + inc s by simp [inc],map_add,map_add,hp,hs]
    | mul_X p t hp =>
      rw [show inc (p*X t) = inc p * X t.val by simp [inc],map_mul,map_mul,hp,← Q.point_x]
      congr 1
      simp [r,t.isLt.ne,z]
  let g := algebraMap (Q.Base α) (Q.RingOn α)
  have lift_base (p : Q.Base α) : ∃ u : Small K m, g p = Q.incl α u := by
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective p
    exact ⟨u,rfl⟩
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro p hp
    obtain ⟨⟨u,t⟩,he⟩ := IsLocalization.surj (Submonoid.powers (Q.baseDen α)) p
    change p * g t = g u at he
    obtain ⟨u',hu'⟩ := lift_base u
    rw [hu'] at he
    have h0 : finiteMap a.ρ (widthQ q s) u' = 0 := by
      change a.ρ (inc u') = 0
      rw [← hmap,← he,map_mul,hp,zero_mul]
    have h1 := (saturated hi ht cl a.point.valid a.point.hu a.point.co a.point.norm).2 u' h0
    apply (IsLocalization.map_units (Q.RingOn α) t).mul_right_cancel
    rw [zero_mul]
    exact he.trans ((point _).symm.trans (RingHom.mem_ker.mp (base h1)))
  have den : f (g (Q.baseDen α)) = R31Resolve60.tag i i := by
    have e : ev α z Q.den = g (Q.baseDen α) := Q.coord_eval α _
    rw [← e,map_ev,show f ∘ z = x from hf,hz]
  have image (p : Q.RingOn α) : f p ∈ i.R := by
    obtain ⟨⟨u,⟨t,n,hn'⟩⟩,he⟩ := IsLocalization.surj (Submonoid.powers (Q.baseDen α)) p
    change Q.baseDen α ^ n = t at hn'
    subst t
    change p * g (Q.baseDen α ^ n) = g u at he
    obtain ⟨u',hu⟩ := lift_base u
    have e := congrArg f he
    rw [map_mul,map_pow,map_pow,den,hu,hmap] at e
    rw [← eq_div_iff (pow_ne_zero _ hn)] at e
    rw [e,div_eq_mul_inv,← inv_pow]
    apply i.R.mul_mem _ (i.R.pow_mem (a.selfInv hc) _)
    exact (reg_le a.ρ (fun k => by rw [a.point.co]; exact a.const k) a.atX)
      (show a.ρ (inc u') ∈ reg a.ρ (widthQ q s) from ⟨u',rfl⟩)
  have onto : i.R ≤ f.toRingHom.range := by
    apply a.generators hc
    · intro k; exact ⟨algebraMap K _ k,f.commutes k⟩
    · intro t ht'
      rw [← a.norm t ht']
      exact ⟨z t,(congrFun hf t).trans (ite_eq_left ht')⟩
    refine ⟨↑δ.unit⁻¹,?_⟩
    apply eq_inv_of_mul_eq_one_right
    rw [← den]
    change f (g (Q.baseDen α)) * f _ = _
    rw [← map_mul,show g (Q.baseDen α) = ev α z Q.den from (Q.coord_eval _ _).symm,
      δ.mul_val_inv,map_one]
  let ps := R31Proj60.ordered l
  let L := Q.eqs ++ ps
  have el : L = l.1.2 ++ l.2.1.1 ++ l.2.1.2 := (List.append_assoc _ _ _).symm
  have len : L.length = m := el.symm ▸ a.len
  have hj : f (R31Proj60.jacobian α z m L).det = a.M.det := by
    rw [R31Proj60.jac_map,show f ∘ z = x from hf]
    change (R31Proj60.jacobian α x (widthQ q s) L).det = a.M.det
    rw [← Matrix.det_submatrix_equiv_self (R31Lines60.Conormal.both (q := q) (l := l) a.frame.codim)]
    apply congrArg Matrix.det
    ext t u
    rw [M,a.row_entry,el]
    change ev α x (partialP _ _) = _
    rw [eval]
    exact ev_bound (R31Differentials61.clean_deriv (fits_clean (a.row_fit t)) _)
      (fun _ h => ite_eq_left h)
  have hu : IsUnit (R31Proj60.jacobian α z m L).det := by
    obtain ⟨y,hy⟩ := onto (a.etale hc cl).2
    change f y = _ at hy
    apply IsUnit.of_mul_eq_one y
    apply inj
    rw [map_mul,hj,hy,map_one,mul_inv_cancel₀ (a.etale hc cl).1.ne_zero]
  have H := R31Proj60.coordinates_radical (R31Proj60.parameters Q ps α).toRingHom
    (R31Proj60.parameter_etale Q ps α len hu) (Finset.univ.map (R31Proj60.dIndex l))
  rw [Finset.prod_map] at H
  let E := (l.2.1.1.map (ev α z)).prod
  have rad : (Ideal.span {E}).IsRadical := by
    unfold E z
    rw [R31Proj60.first_parameters]
    exact H
  have hE : f E = a.E := by
    unfold E
    rw [LocalRows.E,reducedP,read_prod hc,map_list_prod,map_list_prod,List.map_map,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_apply,map_ev,show f ∘ z = x from hf]
    exact between _ (a.frame.ambient _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ hp))))
  intro t ht' n h
  obtain ⟨u,hu',he⟩ := h
  obtain ⟨t',h₁⟩ := onto ht'
  obtain ⟨u',h₂⟩ := onto hu'
  change f t' = t at h₁
  change f u' = u at h₂
  have h₃ : t'^n ∈ Ideal.span {E} := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨u',inj ?_⟩
    rw [map_pow,h₁,map_mul,h₂,hE,he,mul_comm]
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (rad ⟨n,h₃⟩)
  exact ⟨f w,image _,by rw [← h₁,hw,map_mul,hE,mul_comm]⟩


/-- The separate radicality hypothesis is unnecessary. -/
theorem mixed_frames [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q])
    (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) (cl : Closure α q s)
    (L : List (Patch F)) (h : ∀ i ∈ L, ∃ v l, Nonempty (Chart τ α q s v l i)) :
    Compatible (reg τ (dimQ q+1)) L := by
  apply mixed hi ht fit cl
  intro i hi'
  obtain ⟨v,l,⟨a⟩⟩ := h i hi'
  exact ⟨v,l,a,a.reduced hi ht cl⟩

def padPatch (i : Patch F) (n : ℕ) : Patch F :=
  ⟨i.R,i.u,i.δ,i.h*i.u^n,i.d+n,i.hu,i.hδ,mul_ne_zero i.hh (pow_ne_zero n i.hu)⟩

theorem pad_self (i : Patch F) (n : ℕ) :
    tag (padPatch i n) (padPatch i n) = tag i i := by
  change i.h * i.u^n / i.u^(i.d+n) = i.h / i.u^i.d
  rw [pow_add,mul_div_mul_right _ _ (pow_ne_zero n i.hu)]

theorem repad (a : LocalFrame τ α q s v l i) (hk : RingHom.ker a.ρ = ideal α (both q s v l))
    (n) (hn : degreeP l.1.1 < i.d+n) :
    Nonempty (Chart τ α q s v l (padPatch i n)) :=
  ⟨⟨⟨a.ρ,a.point,a.frame,a.coord,a.ringEq,(pad_self i n).trans a.principal,hk,hn⟩,
    a.jacobian,a.logRegular⟩⟩

/-- All local input is about words and ideals over the original K.
Only m, never m+1, can occur in a local section. -/
structure Test (α : K) (q : Request) (s : Spec) (v : Pivot) (l : Site) : Prop where
  frame : Frame α q s v l
  sections : ∀ p ∈ basics q, ∃ z : Small K (widthQ q s+1),
    readP α (factorLeft q s v l) * readP α (substP (fieldQ q) (back q s v) p) -
      readP α (denom q s v l) * inc z ∈ ideal α (both q s v l)

theorem realize [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (avail : Ar.available τ α q s v) (d : Test α q s v l)
    {J : Ideal (RingP K)} (hj : J.IsPrime) (sub : ideal α (baseI q s v) ≤ J)
    (hn : readP α l.1.1 ∉ J) : ∃ i, Nonempty (Chart τ α q s v l i) := by
  rcases avail with hem|⟨r,pt,_,pick⟩
  · exact ((Ideal.ne_top_iff_one J).mp hj.ne_top (sub hem)).elim
  have hf := d.frame.ambient _ List.mem_cons_self
  have hs : r (readP α l.1.1) ≠ 0 := by
    obtain ⟨x,hx⟩ := on_width (K := K) (α := α) hf
    rw [← hx] at hn ⊢
    exact fun e => hn (sub ((saturated hi ht cl pt.valid pt.hu pt.co pt.norm).2 x e))
  obtain ⟨ψ,a,hk,fix,_⟩ := pick l hf hs
  have ne : ψ (readP α l.1.1) ≠ 0 := by
    rw [read_congr ψ r (fun k => (a.co k).trans (pt.co k).symm) fix hf]
    exact hs
  let A := ψ (readP α (factorLeft q s v l))
  let B := ψ (readP α (denom q s v l))
  have ha : A ≠ 0 := by
    let u := U τ α q s (slot q v)
    let n := degreeP l.1.1 + 1
    let p : Patch F := ⟨reg ψ (widthQ q s+1),u,1,ψ (readP α l.1.1)*u^n,n,a.hu,
      one_ne_zero,mul_ne_zero ne (pow_ne_zero _ a.hu)⟩
    let c : LocalRows τ α q s v l p :=
      ⟨ψ,a,d.frame,rfl,rfl,mul_div_cancel_right₀ _ (pow_ne_zero _ a.hu),hk,Nat.lt_succ_self _⟩
    exact c.numerator hi ht cl
  have sec (p) (hp : p ∈ basics q) : ∃ z : Small K (widthQ q s+1), A * atT τ α p = B * ψ (inc z) := by
    obtain ⟨z,hz⟩ := d.sections p hp
    rw [← hk,RingHom.mem_ker,map_sub,map_mul,map_mul,sub_eq_zero,
      read_back hi.isolated (basic_fit hi p hp) a.co (a.backEq hi.isolated)] at hz
    exact ⟨z,hz⟩
  have hb : B ≠ 0 := by
    obtain ⟨z,hz⟩ := sec _ List.mem_cons_self
    intro he
    rw [he,zero_mul] at hz
    exact mul_ne_zero ha (graph_ne hi ht) hz
  let u := U τ α q s (slot q v)
  let n := degreeP l.1.1 + 1
  let p : Patch F := ⟨reg ψ (widthQ q s+1),u,A/B,ψ (readP α l.1.1)*u^n,n,a.hu,
    div_ne_zero ha hb,mul_ne_zero ne (pow_ne_zero _ a.hu)⟩
  refine ⟨p,⟨⟨⟨ψ,a,d.frame,rfl,rfl,?_,hk,Nat.lt_succ_self _⟩,?_,?_⟩⟩⟩
  · exact mul_div_cancel_right₀ _ (pow_ne_zero _ a.hu)
  · exact (mul_div_cancel₀ A hb).symm
  intro f hf'
  obtain ⟨z,hz⟩ := sec f hf'
  refine ⟨z,?_⟩
  change ψ (inc z) = A / B * atT τ α f
  rw [div_mul_eq_mul_div,hz,mul_div_cancel_left₀ _ hb]

/-- An intrinsic, one-encoding problem. No generic fields, overlaps, twists,
solver results or global sections occur in this input. -/
def LocalProblem (α : K) (q : Request) : Prop :=
  ∃ (H : List (Small K (dimQ q+1))), H ≠ [] ∧
    (1 : RingP K) ∈ Ideal.span (insert (readP α (torusEq q))
      (Set.range (fun j : Fin H.length => inc (H.get j)))) ∧
    ∃ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) ∧ h.map (readP α) = H.map inc ∧
      ∃ e : Polys, Closure α q ((h,e),[],0) ∧
        ∀ v ∈ pivots q ((h,e),[],0), Avoid α (baseI q ((h,e),[],0) v) (Test α q ((h,e),[],0) v)

theorem reduce_one {f : Solver} {a : State} (req : Required f a) :
    let r := observed req
    letI := r.fld
    LocalProblem r.α (ask a) → Relative r.α (ask a) := by
  let r := observed req
  let := r.fld
  let := r.nf
  let q := ask a
  obtain ⟨F,k,t,ht,hp⟩ := observed_pivots req
  intro _ h
  obtain ⟨H,hn,h1,h,fit,enc,e,cl,sites⟩ := h
  let s : Spec := ((h,e),[],0)
  have av (v) (hv : v ∈ pivots q s) : Ar.available t r.α q s v :=
    (hp s fit cl v hv).2.2
  let P := fun i : Patch F => ∃ v l, Nonempty (Chart t r.α q s v l i)
  have g : Geometry t r.α q s := by
    refine ⟨P,?_,mixed_frames r.input ht fit cl,?_⟩
    · intro v hv J hj sub
      obtain ⟨l,d,hl⟩ := sites v hv J hj sub
      obtain ⟨i,⟨c⟩⟩ := realize r.input ht cl (av v hv) d hj sub hl
      exact ⟨l,⟨i,⟨v,l,⟨c⟩⟩,⟨c.toLocalFrame⟩⟩,hl⟩
    intro v hv
    rcases av v hv with h|⟨ρ,pt,hk,_⟩
    · exact Or.inl h
    exact Or.inr ⟨ρ,pt,hk.le⟩
  exact relative_of_one (s := s) r.input.isolated ht hn h1 enc cl g

def Uniform : Prop :=
  ∀ f : Solver, Partrec f → Positive f → ∀ a, ∀ req : Required f a,
    @LocalProblem (observed req).K (observed req).fld (observed req).α (ask a)

theorem construct (h : Uniform) : Construct :=
  fun f hf hs a req => reduce_one req (h f hf hs a req)

theorem simultaneous [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p)
    (av : ∀ v ∈ pivots q s, Ar.available τ α q s v)
    (sites : ∀ v ∈ pivots q s, Avoid α (baseI q s v) (Test α q s v)) :
    ∃ L : List (Patch F), (∀ v ∈ pivots q s, Covers τ α q s (· ∈ L) v) ∧
      Compatible (reg τ (dimQ q+1)) L ∧ ∃ n : ℕ, ∀ i ∈ L,
      ∃ x ∈ reg τ (dimQ q+1), (∀ j ∈ L, valueAt j n x ∈ j.R) ∧
      ∃ k : ℕ, valueAt i n x = tag i i ^ k := by
  let P := fun i : Patch F => ∃ v l, Nonempty (Chart τ α q s v l i)
  have cover (v) (hv : v ∈ pivots q s) : Covers τ α q s P v := by
    intro J hj sub
    obtain ⟨l,d,hl⟩ := sites v hv J hj sub
    obtain ⟨i,⟨c⟩⟩ := realize hi ht cl (av v hv) d hj sub hl
    exact ⟨l,⟨i,⟨v,l,⟨c⟩⟩,⟨c.toLocalFrame⟩⟩,hl⟩
  obtain ⟨L,hL,hc⟩ := select_all cover
  have hm := mixed_frames hi ht fit cl L hL
  exact ⟨L,hc,hm,twist hm⟩

theorem selected (h : Uniform) :
    Partrec service ∧ ∀ f : Solver, Partrec f → Positive f → ∀ a, Required f a →
      let q := ask a
      Algebraic q ∧ ∃ h ∈ service q, Equations q h ∧ ∃ u : Cert, verify q u = true ∧
        h = extract q u ∧ fill q h = R31Graph57.Request.data (minimal a.2.1) (dimQ q)
          (positives q u.1.1) (negatives q u.1.1) (embedP q u.1.1) (forms q u.1.1)
          (primeGuard q u.1.1 u.2.1) (dim a.2.1) a.1.2.2.1
          (R31Query57.allowance a.2.1 a.2.2.1 a.2.2.2.2.1) :=
  R31Resolve60.application (construct h)

theorem strict (h : Uniform) (hs : solveSpec) : Frozen.Statement :=
  R31Dim62.strict R31Finsect62.finiteSections (construct h) hs

theorem endpoint (h : Uniform) (hs : solveSpec) : SkolemPositivity.Statement :=
  Frozen.direct (strict h hs)

end R31Glue63
end

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Glue63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v w : Pivot} {l b : Site} {τ ρ : RingP K →+* F}
  {i j : Patch F} {m n : ℕ} {R S : Subring F}

theorem Chart.test [NumberField K] (hi : InputData σ α q)
    (a : Chart τ α q s v l i) : Test α q s v l := by
  have hc := hi.isolated
  refine ⟨a.frame,?_⟩
  intro p hp
  have h := a.logRegular p hp
  rw [a.ringEq] at h
  obtain ⟨z,hz⟩ := h
  change a.ρ (inc z) = _ at hz
  exact ⟨z,by rw [← a.kernel,RingHom.mem_ker,map_sub,map_mul,map_mul,hz,a.jacobian,
    read_back hc (basic_fit hi p hp) a.point.co (a.point.backEq hc),mul_assoc,sub_self]⟩

/-- The visible collision prime obstructs inverting the exceptional slope
before restriction. The extra inverse slot of the generic point is immaterial. -/
theorem Chart.no_inverse [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (a : Chart τ α q s v l i) {t : ℕ} (h : t < widthQ q s) (hne : a.ρ (X t) ≠ 0)
    {I : Ideal (RingP K)} (hp : I.IsPrime) (hs : ideal α (siteI q s v l) ≤ I)
    (hu : readP α l.1.1 ∉ I) (hz : X t ∈ I) : (a.ρ (X t))⁻¹ ∉ i.R := by
  let m := widthQ q s
  let d := readP α l.1.1
  let A := reg a.ρ m
  have sub : i.R ≤ away A (a.ρ d) := by
    apply a.generators hi.isolated
    · intro k; rw [← a.point.co]; exact incl _ _ (Ar.c_reg _ _ _)
    · intro u h'; rw [← a.norm _ h']; exact incl _ _ (in_reg _ h')
    rw [a.principal]; exact invert _ _
  have hd : a.ρ d ≠ 0 := by
    rw [show d = _ from rfl,← a.principal]; exact div_ne_zero i.hh (pow_ne_zero _ i.hu)
  obtain ⟨w,hw⟩ := on_width (K := K) (α := α) (a.frame.ambient _ List.mem_cons_self)
  have hm : a.ρ d ∈ A := ⟨w,congrArg a.ρ hw⟩
  intro hin
  obtain ⟨k,hk⟩ := remove_pole hm hd (sub hin)
  obtain ⟨p,hp'⟩ := hk k le_rfl
  change a.ρ (inc p) = a.ρ d ^ k * (a.ρ (X t))⁻¹ at hp'
  let z : Small K m := w^k-p*X ⟨t,h⟩
  have he : inc z = d^k-inc p*X t := by simp [z,inc] at hw ⊢; rw [hw]
  have h0 : finiteMap a.ρ m z = 0 := by
    change a.ρ (inc z) = 0
    rw [he,map_sub,map_mul,map_pow,hp',mul_assoc,inv_mul_cancel₀ hne,mul_one,sub_self]
  have hbase := (saturated hi ht cl a.point.valid a.point.hu a.point.co a.point.norm).2 z h0
  have hI : inc z ∈ I := hs ((cons_ideal _ _ _ _).mpr ⟨0,_,hbase,by simp⟩)
  rw [he] at hI
  apply hu
  apply hp.mem_of_pow_mem k
  simpa only [sub_add_cancel] using I.add_mem hI (I.mul_mem_left (inc p) hz)

def normRing (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (u : F) :=
  Subring.closure (Set.range (fun k : K => τ (C k)) ∪
    Set.range (fun t : Fin (widthQ q s) => U τ α q s t.val / u))

/-- Ar0 and the t-pivot open As0, with j=t/(x-1) and r=1/j.
The latter parameters are t,r,1+p*r*(1+y). -/
theorem pair_transition [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (hd : dimQ q = 3) (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    {p : K} (ar : Ar.here τ p i) (a : LocalFrame τ α q s (1,0) l i)
    (hk : RingHom.ker a.ρ = ideal α (both q s (1,0) l))
    {I : Ideal (RingP K)} (hp : I.IsPrime) (hs : ideal α (siteI q s (1,0) l) ≤ I)
    (hu : readP α l.1.1 ∉ I) (hz : X 0 ∈ I) :
    let t := τ (X 2)
    let r := i.u/t
    let xy := τ (X 0) * τ (X 1)
    let n := degreeP l.1.1 + 1
    Nonempty (Chart τ α q s (1,0) l (padPatch i n)) ∧ Test α q s (1,0) l ∧
    U τ α q s 5 ^ 2 = U τ α q s 4 * U τ α q s 29 ∧
    ∃ b : Patch F, b.u = t ∧ b.h = xy*i.u*t^3 ∧ b.d = 4 ∧
      b.R = away (normRing τ α q s t) (xy*r) ∧
      b.R = away i.R (t/i.u) ∧ b ≠ i ∧ Compatible (reg τ (dimQ q+1)) [i,b] ∧
      b.δ/i.δ = -(t/i.u) ∧ i.δ/b.δ = -r ∧ i.δ/b.δ ∉ i.R := by
  intro t r xy n
  let hc := hi.isolated
  obtain ⟨hm,_,h4,coords⟩ := Ar.coordinates hc hd ha
  obtain ⟨_,h0,h5,_⟩ := Ar.pivot_values hc hd ha τ
  let c : Chart τ α q s (1,0) l (padPatch i n) :=
    ⟨⟨a.ρ,a.point,a.frame,a.coord,a.ringEq,(pad_self i n).trans a.principal,
      hk,show degreeP l.1.1 < i.d+n by unfold n; omega⟩,a.jacobian,a.logRegular⟩
  have test := c.test hi
  have hsq : U τ α q s 5 ^ 2 = U τ α q s 4 * U τ α q s 29 := by
    rw [h5,U,U,atT,atT,coords 4 (by decide),coords 29 (by decide)]
    norm_num [aux12,Ar.z4]; ring
  refine ⟨⟨c⟩,test,hsq,?_⟩
  let T := reg τ (dimQ q+1)
  let j := t/i.u
  let B := away i.R j
  let C₀ := normRing τ α q s t
  have nt : t ≠ 0 := tor_nonzero hc ht _ (by omega : 2 < dimQ q)
  have nj : j ≠ 0 := div_ne_zero nt i.hu
  have nr : r ≠ 0 := div_ne_zero i.hu nt
  have njr : j * r = 1 := by unfold j r; field_simp [i.hu,nt]
  have hj : a.ρ (X 0) = j := by
    have h := a.point.norm 0 (by omega)
    rw [← a.coord,h0] at h
    exact (eq_div_iff i.hu).mpr h
  have hjR : j ∈ i.R := hj ▸ (show a.ρ (X 0) ∈ i.R from c.atX 0 (by omega))
  have hrR : r ∉ i.R := by
    have h := c.no_inverse hi ht cl (by omega : 0 < widthQ q s)
      (show a.ρ (X 0) ≠ 0 by rw [hj];exact nj) hp hs hu hz
    change (a.ρ (X 0))⁻¹ ∉ i.R at h
    rwa [hj,show j⁻¹ = r by rw [show j = _ from rfl,inv_div]] at h
  have er : j⁻¹ = r := (eq_inv_of_mul_eq_one_right njr).symm
  have hr : r ∈ B := er ▸ invert i.R j
  have nxy : xy ≠ 0 :=
    mul_ne_zero (tor_nonzero hc ht 0 (by omega)) (tor_nonzero hc ht 1 (by omega))
  have hxy : xy ∈ i.R := ar.2.2.2.2
  have hxy' : xy⁻¹ ∈ i.R := by
    have h := c.selfInv hc
    rw [pad_self,R31Resolve60.tag,ar.2.1,ar.2.2.1,mul_div_cancel_right₀ _ (pow_ne_zero _ i.hu)] at h
    exact h
  have slots (u) (h : u < widthQ q s) : U τ α q s u / t ∈ C₀ :=
    Subring.subset_closure (Or.inr ⟨⟨u,h⟩,rfl⟩)
  have base : xy ∈ C₀ := by
    have h1 := slots 1 (by omega)
    have h2 := slots 2 (by omega)
    rw [U,atT,coords 1 (by decide)] at h1
    rw [U,atT,coords 2 (by decide)] at h2
    norm_num [aux12,Ar.z4] at h1 h2
    rw [mul_comm, mul_div_cancel_right₀ _ nt] at h1 h2
    exact C₀.mul_mem h1 h2
  have rc : r ∈ C₀ := by
    unfold r; rw [a.coord]; exact slots _ c.bound
  have be : B = away C₀ (xy*r) := by
    let S := away C₀ (xy*r)
    have js : j ∈ S := by
      rw [show j = xy * (xy*r)⁻¹ by rw [mul_inv_rev,← mul_assoc,mul_comm xy,
        mul_assoc,mul_inv_cancel₀ nxy,mul_one,← er,inv_inv]]
      exact S.mul_mem (incl _ _ base) (invert _ _)
    apply le_antisymm
    · apply leAway _ (by rw [er]; exact incl _ _ rc)
      change (padPatch i n).R ≤ S
      apply c.generators hc
      · intro k; exact incl _ _ (Subring.subset_closure (Or.inl ⟨k,rfl⟩))
      · intro u hu'
        change U τ α q s u / i.u ∈ S
        rw [show U τ α q s u / i.u = U τ α q s u / t * j by unfold j;field_simp [nt,i.hu]]
        exact S.mul_mem (incl _ _ (slots u hu')) js
      rw [pad_self,R31Resolve60.tag,ar.2.1,ar.2.2.1,mul_div_cancel_right₀ _ (pow_ne_zero _ i.hu)]
      change xy⁻¹ ∈ S
      rw [show xy⁻¹ = r * (xy*r)⁻¹ by field_simp [nxy,nr]]
      exact S.mul_mem (incl _ _ rc) (invert _ _)
    apply leAway
    · apply Subring.closure_le.mpr
      rintro _ (⟨k,rfl⟩|⟨u,rfl⟩)
      · exact incl _ _ (c.const k)
      change U τ α q s u / t ∈ B
      rw [show U τ α q s u / t = U τ α q s u / i.u * r by unfold r;field_simp [nt,i.hu]]
      exact B.mul_mem (incl _ _ (c.normal _ u.isLt)) hr
    rw [mul_inv_rev,← er,inv_inv]
    exact incl _ _ (i.R.mul_mem hjR hxy')
  let b : Patch F := ⟨B,t,-j*i.δ,xy*i.u*t^3,4,nt,mul_ne_zero (neg_ne_zero.mpr nj) i.hδ,
    mul_ne_zero (mul_ne_zero nxy i.hu) (pow_ne_zero _ nt)⟩
  have e1 : b.δ / i.δ = -j := mul_div_cancel_right₀ _ i.hδ
  have e2 : i.δ / b.δ = -r := by rw [← inv_div,e1,inv_neg,er]
  have fail : i.δ / b.δ ∉ i.R := by
    rw [e2]; exact fun h => hrR (by simpa using i.R.neg_mem h)
  have nb : b ≠ i := fun e => fail (by rw [e,div_self i.hδ]; exact i.R.one_mem)
  refine ⟨b,rfl,rfl,rfl,be,rfl,nb,?_,e1,e2,fail⟩
  have ut : i.u ∈ T := by rw [ar.1];exact T.sub_mem (in_reg _ (by omega : 0 < dimQ q+1)) T.one_mem
  have tt : t ∈ T := in_reg _ (by omega : 2 < dimQ q+1)
  have xt : xy ∈ T := T.mul_mem (in_reg _ (by omega : 0 < dimQ q+1))
    (in_reg _ (by omega : 1 < dimQ q+1))
  have it : i.h ∈ T := by rw [ar.2.1];exact T.mul_mem xt (T.pow_mem ut _)
  have bt : b.h ∈ T := T.mul_mem (T.mul_mem xt ut) (T.pow_mem tt 3)
  have idt : i.δ⁻¹ ∈ T := by
    rw [ar.2.2.2.1,inv_neg,inv_inv]; exact T.neg_mem (T.mul_mem (Ar.c_reg _ _ _) xt)
  have bdt : b.δ⁻¹ ∈ away T b.h := by
    have ty : t⁻¹ ∈ away T b.h := by
      rw [show t⁻¹ = xy*i.u*t^2*b.h⁻¹ by
        change _ = _ * (xy*i.u*t^3)⁻¹
        field_simp [nt,nxy,i.hu]]
      exact Subring.mul_mem _ (incl _ _ (T.mul_mem (T.mul_mem xt ut) (T.pow_mem tt 2))) (invert _ _)
    change (-j*i.δ)⁻¹ ∈ _
    rw [mul_inv_rev,inv_neg,er,show r = i.u*t⁻¹ from div_eq_mul_inv _ _]
    exact Subring.mul_mem _ (incl _ _ idt) (Subring.neg_mem _ (Subring.mul_mem _ (incl _ _ ut) ty))
  have hb : tag b i = xy * j^3 := by
    change xy*i.u*t^3/i.u^4 = xy*(t/i.u)^3
    field_simp [i.hu]
  have hi' : tag i b = xy * r^2 := by
    rw [R31Resolve60.tag,ar.2.1,ar.2.2.1]
    change xy*i.u^2/t^2 = xy*(i.u/t)^2
    rw [div_pow,mul_div_assoc]
  have other : i.δ / b.δ ∈ away i.R (tag b i) := by
    rw [e2]
    apply Subring.neg_mem
    rw [show r = xy*j^2*(tag b i)⁻¹ by rw [hb,← er];field_simp [nxy,nj]]
    exact Subring.mul_mem _ (incl _ _ (i.R.mul_mem hxy (i.R.pow_mem hjR 2))) (invert _ _)
  have self : tag b b = xy*r := by
    change xy*i.u*t^3/t^4 = xy*(i.u/t)
    field_simp [nt]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact ut
    exact tt
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact it
    exact bt
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact incl _ _ idt
    exact bdt
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro u h v k; rcases h with h|h <;> rcases k with k|k <;> subst u <;> subst v
    · rw [div_self i.hu];exact i.R.one_mem
    · exact hr
    · exact hjR
    rw [div_self b.hu];exact b.R.one_mem
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro u h v k; rcases h with h|h <;> rcases k with k|k <;> subst u <;> subst v
    · rw [R31Resolve60.tag,ar.2.1,ar.2.2.1,mul_div_cancel_right₀ _ (pow_ne_zero _ i.hu)]; exact hxy
    · rw [hi'];exact B.mul_mem (incl _ _ hxy) (B.pow_mem hr 2)
    · rw [hb];exact i.R.mul_mem hxy (i.R.pow_mem hjR 3)
    rw [self]; exact B.mul_mem (incl _ _ hxy) hr
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro u h v k; rcases h with h|h <;> rcases k with k|k <;> subst u <;> subst v
  · rw [div_self i.hδ]; exact Subring.one_mem _
  · rw [e1];exact incl _ _ (B.neg_mem (incl _ _ hjR))
  · exact other
  rw [div_self b.hδ]; exact Subring.one_mem _

/-- The actual selected field, graph, auxiliary list and two different pivots. -/
theorem moving_pair (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    let q := movingQ 1
    let H := movingH r.K q
    degreeP (graphP q) = 4 ∧ H.length = 12 ∧
    (∃ h : Polys, (∀ p ∈ h, Fits (dimQ q+1) p) ∧ h.map (readP r.α) = H.map inc ∧
      ∃ e : Polys, Closure r.α q ((h,e),[],0)) ∧
    ∃ (F : Type) (_ : Field F) (τ : RingP r.K →+* F),
      RingHom.ker τ = ideal r.α [torusEq q] ∧
      ∀ h : Polys, (∀ z ∈ h, Fits (dimQ q+1) z) → h.map (readP r.α) = H.map inc →
      ∀ e : Polys, Closure r.α q ((h,e),[],0) →
      let s : Spec := ((h,e),[],0)
      U τ r.α q s 5 ^ 2 = U τ r.α q s 4 * U τ r.α q s 29 ∧
      ∃ (l : Site) (i b : Patch F), Test r.α q s (1,0) l ∧
        Nonempty (Chart τ r.α q s (1,0) l (padPatch i (degreeP l.1.1 + 1))) ∧
        i.u = τ (X 0)-1 ∧ i.d = 2 ∧ b.u = τ (X 2) ∧
        b.h = τ (X 0)*τ (X 1)*i.u*τ (X 2)^3 ∧ b.d = 4 ∧
        b.R = away (normRing τ r.α q s b.u) (τ (X 0)*τ (X 1)*(i.u/b.u)) ∧
        b.R = away i.R (b.u/i.u) ∧ b ≠ i ∧ Compatible (reg τ (dimQ q+1)) [i,b] ∧
        b.δ/i.δ = -(b.u/i.u) ∧ i.δ/b.δ = -(i.u/b.u) ∧ i.δ/b.δ ∉ i.R := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 1) := r.input
  have hd := (moving_rank hi).1
  obtain ⟨len,he,_⟩ := moving_span hi.isolated hd
  obtain ⟨F,k,t,ht,_,_,_,all⟩ := Ar.observed_local f
  refine ⟨(moving_graph hi).1,len,one_encoding hi _,F,k,t,ht,?_⟩
  intro h fit enc e cl s
  obtain ⟨_,_,⟨l,_,_,⟨i,ar,a,hk⟩,I,hp,hs,hu,_,_,hz,_⟩,_⟩ := all h fit enc e cl
  obtain ⟨c,d,sq,b,bt,bh,bd,br,be,bn,ok,ab,ba,fail⟩ :=
    pair_transition hi ht cl hd (enc.trans he) ar a hk hp hs hu hz
  exact ⟨sq,l,i,b,d,c,ar.1,ar.2.2.1,bt,bh,bd,by rw [bt]; exact br,by rw [bt];exact be,
    bn,ok,by rw [bt];exact ab,by rw [bt];exact ba,fail⟩

/-- In Ar coordinates (u,j,gamma), the As parameters are
(u*j,1/j,gamma/j). The formulas below remain true when u=gamma=0. -/
theorem exceptional (u j γ : F) (hj : j ≠ 0) :
    Matrix.det !![j,u,0; 0,-(j⁻¹)^2,0; 0,-γ*(j⁻¹)^2,j⁻¹] = -(j⁻¹)^2 ∧
    (u*j)*(γ/j) = j⁻¹ * (u*j*γ) ∧
    -(j⁻¹)^2 * (-j) = j⁻¹ := by
  rw [Matrix.det_fin_three]
  constructor
  · simp; field_simp
  constructor <;> field_simp

theorem exceptional_point (p : ℚ) (hp : p ≠ 0) :
    let u : ℚ := 0
    let j := p
    let y : ℚ := -2
    let t := u*j
    let γ := j+p*(1+y)
    let r := j⁻¹
    let γ' := 1+p*r*(1+y)
    u = 0 ∧ t = 0 ∧ (1+u)*y ≠ 0 ∧ (1+u)*y*r ≠ 0 ∧ γ = 0 ∧ γ' = 0 ∧
    Matrix.det !![j,u,0; 0,-(j⁻¹)^2,0; 0,-γ*(j⁻¹)^2,j⁻¹] ≠ 0 := by
  intro u j y t γ r γ'
  refine ⟨rfl,by simp [t,u],by norm_num [u,y],by simp [u,y,r,j,hp],?_,?_,?_⟩
  · unfold γ j y; ring
  · unfold γ' r j y; field_simp; ring
  rw [(exceptional u j γ hp).1]
  exact neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hp))

/-- Full homogenization degree of s=X_1, evaluated at [0:1].
No pivot factor can survive at that point. -/
theorem full_degree_miss (K : Type) [Field K] (α : K) :
    let x : ℕ → K := fun i => if i = 1 then 1 else 0
    let ev₀ := MvPolynomial.eval x
    degreeP (atom 1) = 1 ∧
      ev₀ (readP α (padAt 0 (atom 1))) = 1 ∧ ev₀ (X 0) = 0 ∧
      (¬ ∃ z : K, ev₀ (readP α (padAt 0 (atom 1))) = z * ev₀ (X 0)) ∧
      ev₀ (X 0 * readP α (padAt 0 (atom 1))) = 0 ∧
      (¬ ∃ i : Patch K, i.u = ev₀ (X 0)) := by
  intro x ev₀
  have h : padAt 0 (atom 1) = atom 1 := rfl
  simp only [h,read_atom,ev₀,map_mul,eval_X,x]
  norm_num [degreeP,atom]
  exact fun i => i.hu
end R31Glue63
end
