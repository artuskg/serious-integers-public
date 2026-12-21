import R31Transport64
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31SeedB65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F}

/- Four charts in the order of the guarded obligation.
   The free slots are I,J,T. In the first three charts the row at L
   reads (1-a)L = S. At I10 the third factor starts with 1. -/
inductive Chart where | b0 | ra | rc | i10
  deriving DecidableEq
open Chart
variable {e : Chart}
def pick {Z : Type} (e : Chart) (a b c d : Z) : Z :=
  match e with | b0 => a | ra => b | rc => c | i10 => d
def V (e : Chart) : Pivot := pick e (7,1) (11,2) (11,1) (6,3)
def off (e : Chart) := pick e 28 44 44 24
def ii (e : Chart) := pick e 5 22 33 3
def jj (e : Chart) := pick e 41 45 46 39
def kk (e : Chart) := pick e 31 47 47 25
def ll (e : Chart) := pick e 25 38 37 27
def I (e : Chart) (x : ℕ → A) := x (ii e)
def J (e : Chart) (x : ℕ → A) := x (jj e)
def T (e : Chart) (x : ℕ → A) := x (kk e)
def L (e : Chart) (x : ℕ → A) := x (ll e)
def a0 (e : Chart) (i j : A) := pick e i i (i*j) 0
def W (e : Chart) (i j : A) := 1-a0 e i j
def S (e : Chart) (i k : A) := pick e k (i*k) (i*k) 1
def H (e : Chart) (i j k : A) := pick e i (i*j) (i*j) (k*i)
def R (e : Chart) (_i j k : A) := pick e 1 j 1 k
def Y (e : Chart) (i j k : A) := pick e (i*j) 1 j (k*i*j)
def Z (e : Chart) (k : A) := pick e k k k 1
def fac (a c d l m n : A) :=
  [a*c*l,a*c*m,a*c*n,a*d*l,a*d*m,a*d*n,c*l,c*m,c*n,d*l,d*m,d*n]
def fa (e : Chart) (i j k l : A) :=
  pick e (fac i 1 j l 1 j) (fac i (i*j) 1 l (i*j) 1)
    (fac (i*j) i 1 l i 1) (fac i 1 j 1 (k*(1-i)) (k*(1-i)*j))
def zz (e : Chart) (i j k : A) := [H e i j k,R e i j k,Y e i j k,Z e k]
def form (e : Chart) (i j k l : A) (z : ℕ) :=
  (fa e i j k l)[z/4]?.getD 0 * (zz e i j k)[z%4]?.getD 0
def dep (e : Chart) := (List.range 48).filter fun z =>
  decide (z ≠ ii e ∧ z ≠ jj e ∧ z ≠ kk e)
def rows (e : Chart) (x : ℕ → A) (z : ℕ) :=
  let i := I e x
  let j := J e x
  let k := T e x
  x z - form e i j k (S e i k + a0 e i j * L e x) z
def Sol (e : Chart) (x : ℕ → A) := ∀ z ∈ dep e, rows e x z = 0
theorem dep_lt {z : ℕ} (h : z ∈ dep e) : z < 48 :=
  List.mem_range.mp (List.mem_filter.mp h).1
theorem dep_len (e : Chart) : (dep e).length = 45 := by cases e <;> decide
theorem map_form (f : A →+* B) (e : Chart) (i j k l : A) (z : ℕ) :
    f (form e i j k l z) = form e (f i) (f j) (f k) (f l) z := by
  rw [form,map_mul,R31Pivots63.get_map,R31Pivots63.get_map]
  cases e <;> simp [form,fa,zz,H,R,Y,Z,pick,fac]
theorem map_rows (f : A →+* B) (e : Chart) (x : ℕ → A) (z : ℕ) :
    f (rows e x z) = rows e (fun i => f (x i)) z := by
  cases e <;> simp [rows,map_form,I,J,T,L,S,a0,pick]

theorem recover (x : ℕ → A) (i j k l : A)
    (hl : W e i j * l = S e i k) (h : ∀ z < 48, x z = form e i j k l z) :
    I e x = i ∧ J e x = j ∧ T e x = k ∧ L e x = l ∧ Sol e x := by
  have aux : I e x = i ∧ J e x = j ∧ T e x = k ∧ L e x = l := by
    rw [I,J,T,L,h (ii e) (by cases e <;> decide),h (jj e) (by cases e <;> decide),
      h (kk e) (by cases e <;> decide),h (ll e) (by cases e <;> decide)]
    cases e <;> norm_num [ii,jj,kk,ll,form,fa,fac,zz,H,R,Y,Z,S,W,a0,pick] at hl ⊢
    exact hl.symm
  obtain ⟨a,b,c,d⟩ := aux
  have eq : S e i k + a0 e i j * l = l := by rw [← hl,W];ring
  refine ⟨a,b,c,d,fun z hz => ?_⟩
  simp only [rows,a,b,c,d,eq,h z (dep_lt hz),sub_self]

theorem solve {x : ℕ → A} (h : Sol e x) :
    (∀ z < 48, x z = form e (I e x) (J e x) (T e x) (L e x) z) ∧
    W e (I e x) (J e x)*L e x = S e (I e x) (T e x) := by
  have aux := sub_eq_zero.mp (h (ll e) (by cases e <;> decide))
  have he : L e x = S e (I e x) (T e x) + a0 e (I e x) (J e x)*L e x := by
    cases e <;> norm_num [L,ll,S,a0,form,fa,fac,zz,H,R,Y,Z,pick] at aux ⊢ <;> exact aux
  refine ⟨fun z hz => ?_,by unfold W;linear_combination he⟩
  by_cases hd : z ∈ dep e
  · have g := sub_eq_zero.mp (h z hd)
    rw [← he] at g
    exact g
  simp [dep,hz] at hd
  rcases (show z = ii e ∨ z = jj e ∨ z = kk e by tauto) with rfl|rfl|rfl <;>
    cases e <;> norm_num [ii,jj,kk,I,J,T,form,fa,fac,zz,H,R,Y,Z,pick]

theorem unique {x y : ℕ → A} (hx : Sol e x) (hy : Sol e y)
    (hw : IsUnit (W e (I e x) (J e x)))
    (hi : I e x = I e y) (hj : J e x = J e y) (ht : T e x = T e y) :
    ∀ z < 48, x z = y z := by
  obtain ⟨a,b⟩ := solve hx
  obtain ⟨d,f⟩ := solve hy
  rw [← hi,← hj,← ht] at f
  have hl := hw.mul_left_cancel (b.trans f.symm)
  intro z hz
  rw [a z hz,d z hz,hi,hj,ht,hl]

open R31Pivots63 (bounded vars Uval tor_vals)
theorem inc_rows {z : ℕ} (h : z < 48) :
    inc (rows e (vars K) z) = rows e (X : ℕ → RingP K) z := by
  let f := (rename (Fin.val : Fin 48 → ℕ) (R := K)).toRingHom
  have hv (z) (hz : z < 48) : f (vars K z) = X z := bounded hz
  change f _ = _
  rw [map_rows]
  simp only [rows,I,J,T,L,hv _ h,hv (ii e) (by cases e <;> decide),
    hv (jj e) (by cases e <;> decide),hv (kk e) (by cases e <;> decide),
    hv (ll e) (by cases e <;> decide)]
theorem width (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (e : Chart) :
    widthQ q s = 48 ∧ V e ∈ pivots q s ∧
    (∀ j, slot q ((V e).1,j) = off e+j) ∧ slot q (V e) = off e+(V e).2 := by
  have len : s.1.1.length = 12 := by simpa [aux12] using congrArg List.length ha
  refine ⟨(Ar.coordinates hc hd ha).1,?_,?_,?_⟩
  · rw [pivots,len,hd]; cases e <;> decide
  · cases e <;> simp [slot,hd,V,off,pick]
  · cases e <;> simp [slot,hd,V,off,pick]


def A0 (e : Chart) (x y t : F) :=
  pick e (x*(x-1)) (x*y*((x-1)*y)) (x*y*((x-1)*y)) (x*t)
def B0 (e : Chart) (x y t : F) := pick e x y x t
def U0 (e : Chart) (x y t : F) := A0 e x y t * B0 e x y t
def ti (e : Chart) (x y : F) := pick e (1/x) (1/x) (1/y) (1/x)
def tj (e : Chart) (x y : F) := pick e y (x/y) (y/x) y
def tk (e : Chart) (x y t : F) := pick e (t/x) (t/y) (t/x) (x/t)
def tl (e : Chart) (x y t : F) := pick e (t/(x-1)) (t/((x-1)*y)) (t/((x-1)*y)) 1
def Tor (e : Chart) (x y t : F) :=
  x ≠ 0 ∧ y ≠ 0 ∧ t ≠ 0 ∧ (e ≠ i10 → x-1 ≠ 0)
theorem forward (e : Chart) (x y t : F) (h : Tor e x y t) :
    U0 e x y t ≠ 0 ∧ W e (ti e x y) (tj e x y) * tl e x y t =
      S e (ti e x y) (tk e x y t) := by
  obtain ⟨hx,hy,ht,hn⟩ := h
  cases e
  all_goals try specialize hn (by decide)
  all_goals simp [U0,A0,B0,W,a0,S,ti,tj,tk,tl,pick,hx,hy,ht,hn] <;> field_simp

theorem scaled (e : Chart) (x y t : F) (h : Tor e x y t) (z : ℕ) :
    form e (ti e x y) (tj e x y) (tk e x y t) (tl e x y t) z * U0 e x y t =
      ((aux12 x y t)[z/4]?.getD 0) * ((Ar.z4 x y t)[z%4]?.getD 0) := by
  obtain ⟨hx,hy,ht,hn⟩ := h
  let f := fa e (ti e x y) (tj e x y) (tk e x y t) (tl e x y t)
  let g := zz e (ti e x y) (tj e x y) (tk e x y t)
  have hf : f.map (fun a => a*A0 e x y t) = aux12 x y t := by
    cases e
    all_goals try specialize hn (by decide)
    all_goals
      simp only [f,fa,fac,ti,tj,tk,tl,pick,A0,aux12,List.map_cons,List.map_nil,List.cons.injEq]
      repeat' apply And.intro
      all_goals first | trivial | field_simp
  have hg : g.map (fun a => a*B0 e x y t) = Ar.z4 x y t := by
    cases e <;> simp [g,zz,H,R,Y,Z,ti,tj,tk,pick,B0,Ar.z4,hx,hy,ht] <;>
      repeat' apply And.intro
    all_goals field_simp
  rw [← hf,← hg,List.getElem?_map,List.getElem?_map]
  change f[z/4]?.getD 0 * g[z%4]?.getD 0 * (A0 e x y t * B0 e x y t) = _
  cases f[z/4]? <;> cases g[z%4]? <;>
    simp only [Option.map_some,Option.map_none,Option.getD_some,Option.getD_none] <;> ring

theorem param (e : Chart) (i j k : F) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hw : W e i j ≠ 0) :
    ∃ x y t, Tor e x y t ∧ ti e x y = i ∧ tj e x y = j ∧ tk e x y t = k := by
  cases e
  · refine ⟨1/i,j,k/i,⟨by simp [hi],hj,by simp [hi,hk],fun _ => ?_⟩,?_⟩
    · rw [div_sub_one hi];exact div_ne_zero hw hi
    simp [ti,tj,tk,pick,hi]
  · refine ⟨1/i,1/(i*j),k/(i*j),⟨by simp [hi],by simp [hi,hj],by simp [hi,hj,hk],fun _ => ?_⟩,?_⟩
    · rw [div_sub_one hi];exact div_ne_zero hw hi
    simp only [ti,tj,tk,pick];refine ⟨?_,?_,?_⟩ <;> field_simp
  · refine ⟨1/(i*j),1/i,k/(i*j),⟨by simp [hi,hj],by simp [hi],by simp [hi,hj,hk],fun _ => ?_⟩,?_⟩
    · rw [div_sub_one (mul_ne_zero hi hj)];exact div_ne_zero hw (mul_ne_zero hi hj)
    simp only [ti,tj,tk,pick];refine ⟨?_,?_,?_⟩ <;> field_simp
  · refine ⟨1/i,j,1/(i*k),⟨by simp [hi],hj,by simp [hi,hk],fun h => (h rfl).elim⟩,?_⟩
    simp only [ti,tj,tk,pick];refine ⟨?_,trivial,?_⟩ <;> field_simp

theorem pivotval (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (t : RingP K →+* F) (e : Chart) :
    U t α q s (slot q (V e)) = U0 e (t (X 0)) (t (X 1)) (t (X 2)) := by
  rw [(width hc hd ha e).2.2.2,Uval hc hd ha t _ (by cases e <;> decide)]
  cases e <;> norm_num [off,aux12,Ar.z4,U0,A0,B0,pick,V]
theorem normal (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (kt : RingHom.ker τ = ideal α [torusEq q]) (e : Chart) :
    U τ α q s (slot q (V e)) ≠ 0 ∧
    Sol e (fun z => U τ α q s z / U τ α q s (slot q (V e))) := by
  obtain ⟨hx,hy,ht,hn⟩ := tor_vals hc hd kt

  have h : Tor e (τ (X 0)) (τ (X 1)) (τ (X 2)) := ⟨hx,hy,ht,fun _ => hn⟩
  obtain ⟨hu,hl⟩ := forward _ _ _ _ h
  rw [pivotval hc hd ha]
  refine ⟨hu,(recover _ _ _ _ _ hl ?_).2.2.2.2⟩
  intro z hz
  rw [div_eq_iff hu,Uval hc hd ha _ _ hz]
  exact (scaled _ _ _ _ h z).symm

/- Push homogeneous closure along the generic substitution. Specialize via
   the exact kernel of the one inverse, including nonreduced algebras. -/
theorem reverse (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (r : RingP K →+* A)
    (hs : Sol e (fun z => r (X z))) (v0 : A)
    (hv0 : W e (I e (fun z => r (X z))) (J e (fun z => r (X z))) * v0 = 1) :
    ideal α (baseI q s (V e)) ≤ RingHom.ker r := by
  let G := FractionRing (RingP K)
  let u := algebraMap (RingP K) G
  have inj : Function.Injective u := IsFractionRing.injective _ _
  let i := u (X 0)
  let j := u (X 1)
  let k := u (X 2)
  let w : RingP K := W e (X 0) (X 1)
  have hi : i ≠ 0 := (map_ne_zero_iff u inj).mpr (X_ne_zero _)
  have hj : j ≠ 0 := (map_ne_zero_iff u inj).mpr (X_ne_zero _)
  have hk : k ≠ 0 := (map_ne_zero_iff u inj).mpr (X_ne_zero _)
  have hw : u w ≠ 0 := by
    rw [map_ne_zero_iff _ inj]
    intro h
    have hg := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:K))) h

    cases e <;> simp [w,W,a0,pick] at hg
  have hwa : W e i j = u w := by cases e <;> simp [W,i,j,w,a0,pick]
  have hn : W e i j ≠ 0 := hwa.symm ▸ hw
  let l := S e i k * (u w)⁻¹
  obtain ⟨x,y,t,tor0,tx,ty,tt⟩ := param e i j k hi hj hk hn
  obtain ⟨nu,hl⟩ := forward _ _ _ _ tor0
  rw [tx,ty,tt] at hl
  have tl' : tl e x y t = l := by
    apply mul_left_cancel₀ hn
    rw [hl,show l = _ from rfl,hwa,mul_left_comm,mul_inv_cancel₀ hw,mul_one]
  have ⟨dx,dy,dt,_⟩ := tor0
  let b := eval₂Hom (u.comp C) (fun z : ℕ =>
      if z = 0 then x else if z = 1 then y else if z = 2 then t else (x*y*t)⁻¹)
  have tor : ideal α [torusEq q] ≤ RingHom.ker b := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [RingHom.mem_ker,torus_read hc,hd,map_sub,map_mul,map_one]
    have hv : b (productX K 3) = x*y*t := by
      simp [b,productX,show List.range 3 = [0,1,2] from rfl,mul_assoc]
    rw [hv,show b (X 3) = (x*y*t)⁻¹ by simp [b],mul_inv_cancel₀
      (mul_ne_zero (mul_ne_zero dx dy) dt),sub_self]
  let l' : RingP K := S e (X 0) (X 2) * X 3
  let g := eval₂Hom C (form e (X 0) (X 1) (X 2) l')
  let f := (ins u 3 w).comp g
  have hf (c : K) : f (C c) = b (C c) := by simp [f,g,b]
  have hv := pivotval hc hd ha b e
  have hb : U b α q s (slot q (V e)) = U0 e x y t := by rw [hv];simp [b]
  obtain ⟨hm,hv',_,_⟩ := width hc hd ha e
  have hnorm (z) (hz : z < widthQ q s) : f (X z) * U b α q s (slot q (V e)) = U b α q s z := by
    rw [hm] at hz
    have hl' : ins u 3 w l' = l := by cases e <;> norm_num [l',l,ins_X,k,i,S,pick]
    rw [hb,Uval hc hd ha _ _ hz,RingHom.comp_apply,show g (X z) = _ from eval₂Hom_X' _ _ _,
      map_form,hl']
    simp only [ins_X,show (0:ℕ) ≠ 3 by decide,show (1:ℕ) ≠ 3 by decide,show (2:ℕ) ≠ 3 by decide,
      ite_false]
    rw [show b (X 0) = x by simp [b],show b (X 1) = y by simp [b],show b (X 2) = t by simp [b]]
    have eq := scaled e x y t tor0 z
    rw [tx,ty,tt,tl'] at eq
    exact eq
  have left : ideal α (baseI q s (V e)) ≤ RingHom.ker f := by
    apply (below_ideal _ _ _).mpr
    intro a ha'
    rw [RingHom.mem_ker]
    rcases List.mem_cons.mp ha' with rfl|h
    · rw [read_sub,read_atom,read_one,map_sub,map_one,sub_eq_zero]
      have z := at_slot hv'
      rw [embed_len] at z
      exact mul_right_cancel₀ (hb.symm ▸ nu : U b α q s (slot q (V e)) ≠ 0)
        ((hnorm _ z).trans (one_mul _).symm)
    obtain ⟨⟨hf',hh⟩,h0⟩ := cl.1 _ h
    have he := RingHom.mem_ker.mp (tor (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    rw [homogeneous_subst hc hf hnorm hf' hh,hb] at he
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ nu)
  let a := fun z : ℕ => r (X z)

  obtain ⟨hsol,hll⟩ := solve hs
  let c := eval₂Hom (r.comp C) (fun z : ℕ => if z = 0 then I e a else if z = 1 then J e a else
      if z = 2 then T e a else v0)
  have ck : RingHom.ker (ins u 3 w) ≤ RingHom.ker c := by
    apply inverse_kernel u 3 w hw
    · intro z hz
      rw [RingHom.mem_ker,map_eq_zero_iff _ inj] at hz
      rw [hz];exact zero_mem _
    rw [RingHom.mem_ker,map_sub,map_mul,map_one,sub_eq_zero]
    cases e <;> simpa [w,c,W,a0,pick,a] using hv0
  have cg (z) (hz : z < widthQ q s) : (c.comp g) (X z) = r (X z) := by
    have he : c l' = L e a := by
      have hh : c (S e (X 0) (X 2)) = S e (I e a) (T e a) := by cases e <;> simp [S,pick,c]
      rw [show l' = _ from rfl,map_mul,hh,show c (X 3) = v0 by simp [c],← hll,
        mul_right_comm,show W e (I e a) (J e a)*v0 = 1 from hv0,one_mul]
    rw [RingHom.comp_apply,show g (X z) = _ from eval₂Hom_X' _ _ _,map_form,he,
      show c (X 0) = I e a by simp [c],show c (X 1) = J e a by simp [c],
      show c (X 2) = T e a by simp [c]]
    exact (hsol z (hm ▸ hz)).symm
  apply (below_ideal _ _ _).mpr
  intro p hp
  rw [RingHom.mem_ker,← read_congr (c.comp g) r (fun a => by simp [c,g]) cg
    (base_fits cl hv' p hp) α]
  exact RingHom.mem_ker.mp (ck (show g (readP α p) ∈ RingHom.ker (ins u 3 w) from left (gen α hp)))

theorem equations [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (e : Chart) (r : RingP K →+* A)
    (h : ideal α (baseI q s (V e)) ≤ RingHom.ker r) : Sol e (fun z => r (X z)) := by
  intro z hz
  obtain ⟨F,f,t,ht⟩ := torus_field hi.isolated
  obtain ⟨hn,hs⟩ := normal hi.isolated hd ha ht e
  let b := eval₂Hom (t.comp C) (fun z => U t α q s z / U t α q s (slot q (V e)))
  obtain ⟨hm,hv,_⟩ := width hi.isolated hd ha e
  have hk := (saturated hi ht cl hv hn (r := b) (fun _ => by simp [b])
    (fun _ _ => by simp [b,div_mul_cancel₀ _ hn])).2
  rw [hm] at hk
  rw [← map_rows r e X,← inc_rows (dep_lt hz)]
  apply RingHom.mem_ker.mp
  apply h
  apply hk
  change b (inc _) = 0
  rw [inc_rows (dep_lt hz),map_rows]
  simpa only [b,eval₂Hom_X'] using hs z hz

end R31SeedB65

end

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31SeedB65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F}

open Chart R31Pivots63.Mode
open R31Pivots63 (Mode)
variable {e : Chart} {m : Mode}
def G (e : Chart) (p i j k : A) := pick e
  (k+p*(1-i)*(1+j)) (i*k+p*(1-i)*(1+i*j))
  (i*k+p*(1-i*j)*(1+i)) (1+k*p*(1-i)*(1+j))
def Gi (e : Chart) (p i j k : A) := pick e
  (-p*(1+j)) (k-p*(1+i*j)+p*(1-i)*j)
  (k-p*j*(1+i)+p*(1-i*j)) (-k*p*(1+j))
def Gj (e : Chart) (p i _j k : A) := pick e
  (p*(1-i)) (p*(1-i)*i) (-p*i*(1+i)) (k*p*(1-i))
def Gk (e : Chart) (p i j _k : A) := pick e 1 i i (p*(1-i)*(1+j))
def mid (m : Mode) (j g : A) := match m with | middle => g | _ => j
def lst (m : Mode) (k g : A) := match m with | last => g | _ => k
def E (e : Chart) (m : Mode) (p i j k : A) := i * mid m j (G e p i j k) * lst m k (G e p i j k)
def M (e : Chart) (m : Mode) (p i j k : A) := match m with
  | plain => 1
  | last => Gk e p i j k
  | middle => Gj e p i j k

def omitted (m : Mode) (j k g : A) := match m with
  | plain => g
  | last => k
  | middle => j
def D (e : Chart) (m : Mode) (p i j k : A) :=
  W e i j * (omitted m j k (G e p i j k) * M e m p i j k)
theorem map_D (f : A →+* B) (e : Chart) (m : Mode) (p i j k : A) :
    f (D e m p i j k) = D e m (f p) (f i) (f j) (f k) := by
  cases e <;> cases m <;> simp [D,G,Gk,Gj,W,a0,pick,omitted,M]

theorem columns {x : ℕ → A} (h : Sol e x) :
    let i := I e x
    let j := J e x
    let k := T e x
    x (off e+0) = H e i j k ∧ x (off e+1) = R e i j k ∧ x (off e+2) = Y e i j k ∧
    x (off e+3) = Z e k := by
  intro i j k
  have he := (solve h).1
  rw [he (off e+0) (by cases e <;> decide),he (off e+1) (by cases e <;> decide),
      he (off e+2) (by cases e <;> decide),he (off e+3) (by cases e <;> decide)]
  cases e <;> norm_num [off,form,fa,fac,zz,H,R,Y,Z,i,j,k,pick]

def Bnd (e : Chart) (p i j k : A) :=
  contact8 p (H e i j k) (R e i j k) (Y e i j k) (Z e k)
def ei (e : Chart) := pick e 5 3 3 5
def ej (e : Chart) := pick e 1 5 5 1
def ek (e : Chart) := pick e 1 1 1 6
theorem bnd (e : Chart) (p i j k : A) :
    Bnd e p i j k = i^(ei e)*j^(ej e)*k^(ek e)*G e p i j k := by
  cases e <;> norm_num [Bnd,contact8,H,R,Y,Z,ei,ej,ek,pick,G] <;> ring
theorem divides (e : Chart) (m : Mode) (p i j k : A) (u : A)
    (hu : D e m p i j k*u = 1) :
    E e m p i j k ∣ Bnd e p i j k ∧ Bnd e p i j k ∣ E e m p i j k ^ 6 := by
  let g := G e p i j k
  have hb : Bnd e p i j k ∣ (i*j*k*g)^6 := by
    rw [bnd]
    refine ⟨i^(6-ei e)*j^(6-ej e)*k^(6-ek e)*g^5,?_⟩
    cases e <;> norm_num [g,ei,ej,ek,pick] <;> ring
  have hD : i*j*k*g ∣ E e m p i j k := by
    refine ⟨W e i j * M e m p i j k * u,?_⟩
    calc
      _ = E e m p i j k * (D e m p i j k*u) := by rw [hu,mul_one]
      _ = _ := by cases m <;> simp only [E,lst,mid,D,g,omitted] <;> ring
  refine ⟨?_,hb.trans (pow_dvd_pow_of_dvd hD 6)⟩
  rw [bnd]
  have hh : E e m p i j k ∣ i*j*k*G e p i j k := by
    exact ⟨omitted m j k g,by cases m <;> simp only [E,lst,mid,omitted,g] <;> ring⟩
  exact hh.trans ⟨i^(ei e-1)*j^(ej e-1)*k^(ek e-1),by cases e <;> norm_num [ei,ej,ek,pick] <;> ring⟩

open R31Model59 TrivSqZeroExt Matrix
variable {p : K} {l : Site}
def siteP (e : Chart) (m : Mode) (p : A) (x : ℕ → A) := D e m p (I e x) (J e x) (T e x)
def pars (e : Chart) (m : Mode) (p : A) (x : ℕ → A) :=
  let i := I e x
  let j := J e x
  let k := T e x
  let g := G e p i j k
  [i,mid m j g,lst m k g]
structure Cut (α : K) (e : Chart) (m : Mode) (p : K) (l : Site) : Prop where
  eqs : l.1.2.map (readP α) = (dep e).map (rows e X)
  par : l.2.1.1.map (readP α) = pars e m (C p) X
  nil : l.2.1.2 = []
  site : readP α l.1.1 = siteP e m (C p) X
  fits : ∀ a ∈ l.1.1 :: (l.1.2 ++ (l.2.1.1 ++ l.2.1.2)), Fits 48 a
theorem Cut.len (h : Cut α e m p l) : l.1.2.length = 45 ∧ l.2.1.1.length = 3 := by
  have ha := congrArg List.length h.eqs
  have hb := congrArg List.length h.par
  simp only [List.length_map,dep_len] at ha hb
  exact ⟨ha,hb⟩
theorem map_pars (f : A →+* B) (e : Chart) (m : Mode) (p : A) (x : ℕ → A) :
    (pars e m p x).map f = pars e m (f p) (fun z => f (x z)) := by
  cases e <;> cases m <;> simp [pars,I,J,T,mid,lst,G,pick]
theorem map_site (f : A →+* B) (e : Chart) (m : Mode) (p : A) (x : ℕ → A) :
    f (siteP e m p x) = siteP e m (f p) (fun z => f (x z)) := by
  cases e <;> simp [siteP,map_D,I,J,T]
theorem dual_sol [Algebra K A] (cut : Cut α e m p l) (x y : ℕ → A)
    (h : Sol e x) (hy : ∀ a ∈ l.1.2, (ev α (tangent x y) a).snd = 0) :
    Sol e (tangent x y) := by
  intro z hz
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (show rows e (X : ℕ → RingP K) z ∈ l.1.2.map (readP α)
    by rw [cut.eqs];exact List.mem_map.mpr ⟨z,hz,rfl⟩)
  have eq (w : ℕ → DualNumber A) : ev α w a = rows e w z := by
    rw [← Ar.word_map,he]
    let f := (aeval w : RingP K →ₐ[K] DualNumber A).toRingHom
    change f _ = _
    rw [map_rows]
    simp [f]
  rw [← eq]
  apply TrivSqZeroExt.ext
  · rw [tangent_base,← Ar.word_map,he]
    let f := (aeval x : RingP K →ₐ[K] A).toRingHom
    change f _ = 0
    rw [map_rows]
    simpa [f] using h z hz
  · exact hy _ ha

abbrev Mat (A : Type) := Matrix (Fin 3) (Fin 3) A
def Pmat (e : Chart) (m : Mode) (p i j k : A) : Mat A :=
  match m with
  | plain => 1
  | last => !![1,0,0;0,1,0;Gi e p i j k,Gj e p i j k,Gk e p i j k]
  | middle => !![1,0,0;Gi e p i j k,Gj e p i j k,Gk e p i j k;0,0,1]
theorem Pdet (e : Chart) (m : Mode) (p i j k : A) :
    (Pmat e m p i j k).det = M e m p i j k := by
  cases m <;> simp [Pmat,M,Matrix.det_fin_three]
def vel (e : Chart) (w : ℕ → DualNumber A) : Fin 3 → A :=
  ![(I e w).snd,(J e w).snd,(T e w).snd]
theorem fstIJT (e : Chart) (x y : ℕ → A) :
    (I e (tangent x y)).fst = I e x ∧ (J e (tangent x y)).fst = J e x ∧
      (T e (tangent x y)).fst = T e x := by cases e <;> simp [I,J,T]
theorem par_diff (e : Chart) (m : Mode) (p : A) (x y : ℕ → A) :
    let w := tangent x y
    let H := Pmat e m p (I e x) (J e x) (T e x)
    let r := pars e m (inl p) w
    ∀ a : Fin 3, ((r[a.val]?.getD 0) : DualNumber A).snd = (H *ᵥ vel e w) a := by
  intro w H r a
  obtain ⟨hi,hj,hk⟩ := fstIJT e x y
  have hg : (G e (inl p) (I e w) (J e w) (T e w)).snd =
      Gi e p (I e x) (J e x) (T e x) * (I e w).snd +
      Gj e p (I e x) (J e x) (T e x) * (J e w).snd +
      Gk e p (I e x) (J e x) (T e x) * (T e w).snd := by
    cases e <;> simp [G,Gi,Gj,Gk,pick,w,snd_mul,hi,hj,hk] <;> ring
  cases m
  · change _ = ((1 : Mat A) *ᵥ vel e w) a
    rw [Matrix.one_mulVec]
    fin_cases a <;> rfl
  all_goals fin_cases a <;>
    norm_num [H,r,pars,Pmat,mid,lst,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,vel,hg]
  all_goals ring

theorem etale [IsDomain A] [Algebra K A] (hc : Isolates (fieldQ q) (σ α))
    (cut : Cut α e m p l) (x : ℕ → A) (hs : Sol e x)
    (hd : siteP e m (algebraMap K A p) x ≠ 0) :
    ev α x (detP (fieldQ q) ((l.1.2 ++ l.2.1.1).map (jac 48))) ≠ 0 := by

  have hw : W e (I e x) (J e x) ≠ 0 := left_ne_zero_of_mul hd
  have hM : M e m (algebraMap K A p) (I e x) (J e x) (T e x) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hd)
  intro hz
  obtain ⟨y,⟨z,hz,hn⟩,he⟩ := Ar.jac_zero hc x _ (m := 48)
    (by rw [List.length_append,cut.len.1,cut.len.2]) hz
  have he' (a) (ha : a ∈ l.1.2 ++ l.2.1.1) : (ev α (tangent x y) a).snd = 0 := by
    have h := he _ ha
    rw [Ar.word_map,Ar.word_map] at h
    rw [h,differential α x (fun _ => 0) (m := 48) (fun _ _ => rfl)]
    simp
  have hy := dual_sol cut x y hs (fun a ha => he' a (List.mem_append_left _ ha))
  have h0 : Sol e (tangent x (fun _ => 0)) := by
    apply dual_sol cut x _ hs
    intro a _
    rw [differential α x _ (m := 48) (fun _ _ => rfl)]
    simp
  have hv : vel e (tangent x y) = 0 := by
    by_contra hv
    apply hM
    rw [← Pdet]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨_,hv,funext fun a => ?_⟩
    rw [← par_diff]
    let f := (aeval (tangent x y) : RingP K →ₐ[K] DualNumber A).toRingHom
    have hp : pars e m (inl (algebraMap K A p)) (tangent x y) =
        (l.2.1.1.map (readP α)).map f := by
      rw [cut.par,map_pars]
      simp [f,IsScalarTower.algebraMap_apply K A (DualNumber A),TrivSqZeroExt.algebraMap_eq_inl]
    rw [hp,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem (show a.val < l.2.1.1.length by
      rw [cut.len.2];exact a.isLt)]
    change (aeval (tangent x y) (readP α _)).snd = 0
    rw [Ar.word_map]
    exact he' _ (List.mem_append_right _ (List.getElem_mem _))

  have hi : I e (tangent x y) = I e (tangent x (fun _ => 0)) :=
    by
      apply TrivSqZeroExt.ext
      · rfl
      simpa [vel,I] using congrFun hv 0
  have hj : J e (tangent x y) = J e (tangent x (fun _ => 0)) :=
    by
      apply TrivSqZeroExt.ext
      · rfl
      simpa [vel,J] using congrFun hv 1
  have hk : T e (tangent x y) = T e (tangent x (fun _ => 0)) :=
    by
      apply TrivSqZeroExt.ext
      · rfl
      simpa [vel,T] using congrFun hv 2
  obtain ⟨a,b⟩ := solve hy
  obtain ⟨c,d⟩ := solve h0
  rw [hi,hj,hk] at b
  have hl : L e (tangent x y) = L e (tangent x (fun _ => 0)) := by
    apply TrivSqZeroExt.ext
    · rfl
    apply mul_left_cancel₀ hw
    have q0 := congrArg TrivSqZeroExt.snd (b.trans d.symm)
    cases e <;> simpa [W,a0,pick,snd_mul,I,J,L] using q0
  have hv' : tangent x y z = tangent x (fun _ => 0) z := by
    rw [a z hz,c z hz,hi,hj,hk,hl]
  exact hn (by simpa using congrArg TrivSqZeroExt.snd hv')

def Log (e : Chart) (i j k : A) : Mat A := pick e
  !![-1,0,0;0,i^2,0;-k,0,i]
  !![-j^2,0,0;-j,-i,0;-j*k,-i*k,i*j]
  !![-j,-i,0;-j^2,0,0;-j*k,-i*k,i*j]
  !![-k^2,0,0;0,k^2*i^2,0;-k,0,-i]
def eps (e : Chart) : A := pick e (-1) 1 (-1) 1
def rac (e : Chart) (i j k : A) := pick e i (i^2*j) (i^2*j) (k*i)
theorem log_det (e : Chart) (i j k : A) :
    (Log e i j k).det = eps e * pick e (i^3) (i^2*j^3) (i^2*j^3) (k^4*i^3) := by
  cases e <;> norm_num [Log,eps,pick,Matrix.det_fin_three] <;> ring
theorem log_diff (x y : ℕ → A) (h : Sol e (tangent x y)) (a : Fin 3) :
    x (off e + 0) * y (off e + (a.val+1)) - x (off e + (a.val+1)) * y (off e + 0) =
    (Log e (I e x) (J e x) (T e x) *ᵥ vel e (tangent x y)) a := by
  obtain ⟨u,v,w,z⟩ := columns h
  obtain ⟨hi,hj,hk⟩ := fstIJT e x y
  have components (r : ℕ) (d : DualNumber A) (h : tangent x y r = d) :
      x r = d.fst ∧ y r = d.snd := ⟨by simpa using congrArg TrivSqZeroExt.fst h,
        by simpa using congrArg TrivSqZeroExt.snd h⟩
  obtain ⟨u1,u2⟩ := components _ _ u
  obtain ⟨v1,v2⟩ := components _ _ v
  obtain ⟨w1,w2⟩ := components _ _ w
  obtain ⟨z1,z2⟩ := components _ _ z
  fin_cases a
  · change x _ * y (off e + 1) - x (off e + 1) * y _ = _
    rw [u1,u2,v1,v2]
    cases e <;> simp [Log,H,R,pick,snd_mul,hi,hj,hk,Matrix.mulVec,dotProduct,vel,Fin.sum_univ_succ] <;> ring
  · change x _ * y (off e + 2) - x (off e + 2) * y _ = _
    rw [u1,u2,w1,w2]
    cases e <;> simp [Log,H,Y,pick,snd_mul,hi,hj,hk,Matrix.mulVec,dotProduct,vel,Fin.sum_univ_succ] <;> ring
  · change x _ * y (off e + 3) - x (off e + 3) * y _ = _
    rw [u1,u2,z1,z2]
    cases e <;> simp [Log,H,Z,pick,snd_mul,hi,hj,hk,Matrix.mulVec,dotProduct,vel,Fin.sum_univ_succ] <;> ring


open R31Pivots63 (ix bt bottom vector act actLog)
section
variable [Algebra K F]
theorem ordered (hc : Isolates (fieldQ q) (σ α))
    (cut : Cut α e m p l) (x : ℕ → F) (hs : Sol e x)
    (hd : siteP e m (algebraMap K F p) x ≠ 0) :
    let pp := l.1.2.map (jac 48) ++
      ((List.range 3).map fun a => atom (off e + (a+1))).map
        (logRow (fieldQ q) 48 (atom (off e + 0)))
    let ff := (l.1.2 ++ l.2.1.1).map (jac 48)
    M e m (algebraMap K F p) (I e x) (J e x) (T e x) * ev α x (detP (fieldQ q) pp) =
      (Log e (I e x) (J e x) (T e x)).det * ev α x (detP (fieldQ q) ff) := by
  intro pp ff
  let N := Ar.full α x pp
  let B := Ar.full α x ff
  have hlen : (l.1.2.map (jac 48)).length = 45 := by rw [List.length_map,cut.len.1]
  have hF : ev α x (detP (fieldQ q) ff) = B.det :=
    eval_det hc _ _ 48 (by simp [ff,cut.len.1,cut.len.2])
  have hN : ev α x (detP (fieldQ q) pp) = N.det :=
    eval_det hc _ _ 48 (by simp [pp,cut.len.1])
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (hF ▸ etale hc cut x hs hd)
  let R := B⁻¹
  have hr : B * R = 1 := Matrix.mul_nonsing_inv B hu
  let y := vector R
  let C0 : Mat F := Matrix.of fun i a => vel e (tangent x (y a)) i
  let H := Pmat e m (algebraMap K F p) (I e x) (J e x) (T e x)
  let A0 := Log e (I e x) (J e x) (T e x)
  have top (i : ix) (hi : i.val < 45) (j : ix) : (N*R) i j = (1 : Ar.Sq F) i j := by
    rw [← hr,mul_apply,mul_apply]
    have hi' : i.val < (l.1.2.map (jac 48)).length := by omega
    simp only [N,B,Ar.full,pp,ff,Matrix.of_apply,List.map_append,List.getElem?_append_left hi']
  have hsol (a : Fin 3) : Sol e (tangent x (y a)) := by
    apply dual_sol cut x _ hs
    intro w hw
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
    have ht := (List.getElem?_eq_some_iff.mp hi).choose
    have hlt : i < 45 := cut.len.1 ▸ ht
    let j : ix := ⟨i,by omega⟩
    have hj : ff[j.val]? = some (jac 48 w) := by
      rw [show ff = _ from rfl,List.getElem?_map,List.getElem?_append_left ht,hi];rfl
    have hne : j ≠ bt a := by simp [j,bt,Fin.ext_iff];omega
    rw [show y = _ from rfl,← act x ff j w hj R,show Ar.full α x ff = B from rfl,hr,
      Matrix.one_apply,ite_eq_right hne]
  have hp : (B*R).submatrix bt bt = H*C0 := by
    ext i a
    have hpar : pars e m (inl (algebraMap K F p)) (tangent x (y a)) =
        (l.2.1.1.map (readP α)).map
          (aeval (tangent x (y a)) : RingP K →ₐ[K] DualNumber F).toRingHom := by
      rw [cut.par,map_pars]
      simp [IsScalarTower.algebraMap_apply K F (DualNumber F),TrivSqZeroExt.algebraMap_eq_inl]
    have hlt : i.val < l.2.1.1.length := by rw [cut.len.2];exact i.isLt
    have hj : ff[(bt i).val]? = some (jac 48 (l.2.1.1[i.val])) := by
      simp [ff,bt,cut.len.1,hlt]
    rw [submatrix_apply,show B = _ from rfl,act _ _ _ _ hj]
    change _ = (H *ᵥ vel e (tangent x (y a))) i
    rw [show H = _ from rfl,← par_diff,hpar,List.getElem?_map,List.getElem?_map,
      List.getElem?_eq_getElem hlt,← Ar.word_map]
    rfl
  have hn : (N*R).submatrix bt bt = A0*C0 := by
    ext i a
    have hj : pp[(bt i).val]? = some (logRow (fieldQ q) 48 (atom (off e+0))
        (atom (off e+(i.val+1)))) := by
      simp [pp,bt,List.getElem?_append_right (by rw [hlen];omega :
        (l.1.2.map (jac 48)).length ≤ 45+i.val),hlen,i.isLt]
    rw [submatrix_apply,show N = _ from rfl,actLog hc _ _ _ _ _ hj]
    exact log_diff x (y a) (hsol a) i
  have a := bottom (N*R) top
  have b := bottom (B*R) (by rw [hr];intros;rfl)
  rw [hn,Matrix.det_mul,Matrix.det_mul] at a
  rw [hp,Matrix.det_mul,Matrix.det_mul,show H = _ from rfl,Pdet] at b
  have hu' : R.det ≠ 0 := by
    have hh := congrArg Matrix.det hr
    rw [Matrix.det_mul,Matrix.det_one] at hh
    exact right_ne_zero_of_mul (hh.symm ▸ one_ne_zero)
  rw [hF,hN]
  apply mul_right_cancel₀ hu'
  rw [mul_assoc,mul_assoc _ B.det,a,b]
  change _ = A0.det * _
  ring
end

end R31SeedB65

end

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31SeedB65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F}

open Chart R31Model59
open R31Pivots63 (Mode bounded vars Uval tor_vals)
open R31Glue63
open R31Transport64 (Data Seed fitH)
variable {e : Chart} {m : Mode} {p : K} {l : Site} {r : RingP K →+* F}
theorem makeCut [NumberField K] (hi : InputData σ α q) (e : Chart) (m : Mode) (p : K) :
    ∃ l, Cut α e m p l := by
  let f := (rename (Fin.val : Fin 48 → ℕ) (R := K)).toRingHom
  let x : ℕ → RingP K := fun z => f (vars K z)
  have hx (z) (hz : z < 48) : x z = X z := bounded hz
  have h : I e x = I e X ∧ J e x = J e X ∧ T e x = T e X := by

    exact ⟨hx (ii e) (by cases e <;> decide),hx (jj e) (by cases e <;> decide),
      hx (kk e) (by cases e <;> decide)⟩
  choose a hf he using fun z => write_small hi.isolated hi.primitive.2 (rows e (vars K) z)
  choose b fb eb using fun z : Small K 48 => write_small hi.isolated hi.primitive.2 z
  let r := pars e m (C p) (vars K)
  let d := siteP e m (C p) (vars K)
  let l : Site := ((b d,(dep e).map a),(r.map b,[]),[])
  have hr : r.map f = pars e m (C p) X := by
    rw [show r = _ from rfl,map_pars,show f (C p) = C p by simp [f]]
    change pars _ _ _ x = _
    rw [pars,pars,h.1,h.2.1,h.2.2]
  refine ⟨l,?_,?_,rfl,?_,?_⟩
  · change ((dep e).map a).map (readP α) = _
    rw [List.map_map]
    exact List.map_congr_left (fun z hz => (he z).trans (inc_rows (dep_lt hz)))
  · change (r.map b).map (readP α) = _
    rw [List.map_map,← hr]
    exact List.map_congr_left (fun z _ => eb z)
  · change readP α (b d) = _
    rw [eb]
    change f (siteP _ _ _ _) = _
    rw [map_site,show f (C p) = C p by simp [f]]
    change siteP _ _ _ x = _
    rw [siteP,siteP,h.1,h.2.1,h.2.2]
  intro z hz
  simp only [l,List.append_nil,List.mem_cons,List.mem_append] at hz
  rcases hz with rfl|hz|hz
  · exact fb _
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact hf w
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
  exact fb w

theorem Cut.ideal_eq [NumberField K] (cut : Cut α e m p l)
    (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s) :
    ideal α (inverseEq (fieldQ q) l.1.1 (widthQ q s) :: l.1.2) =
      ideal α (siteI q s (V e) l) := by
  have hc {B : Type} [CommRing B] (r : RingP K →+* B) :
      ideal α l.1.2 ≤ RingHom.ker r ↔ Sol e (fun z => r (X z)) := by
    rw [below_ideal]
    constructor
    · intro h z hz
      obtain ⟨w,hw,he⟩ := List.mem_map.mp (show rows e (X : ℕ → RingP K) z ∈
        l.1.2.map (readP α) by rw [cut.eqs];exact List.mem_map.mpr ⟨z,hz,rfl⟩)
      rw [← map_rows r e X,← he]; exact h _ hw
    intro hs w hw
    obtain ⟨z,hz,he⟩ := List.mem_map.mp (show readP α w ∈ (dep e).map (rows e X) by
      rw [← cut.eqs];exact List.mem_map.mpr ⟨w,hw,rfl⟩)
    rw [RingHom.mem_ker,← he,map_rows]
    exact hs z hz

  let inv := inverseEq (fieldQ q) l.1.1 (widthQ q s)
  have aux (Q : Ideal (RingP K)) :
      ideal α (inv :: l.1.2) ≤ Q ↔ ideal α (siteI q s (V e) l) ≤ Q := by
    let r := Ideal.Quotient.mk Q
    have hq : RingHom.ker r = Q := by ext;rw [RingHom.mem_ker,Ideal.Quotient.eq_zero_iff_mem]
    have split (a : Polys) : ideal α (inv :: a) ≤ Q ↔
        r (readP α inv) = 0 ∧ ideal α a ≤ RingHom.ker r := by
      conv_lhs => rhs; rw [← hq]
      simp only [below_ideal,List.forall_mem_cons,RingHom.mem_ker]
    change _ ↔ ideal α (inv :: baseI q s (V e)) ≤ Q
    rw [split,split,hc]
    refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,equations hi hd ha cl e r h.2⟩⟩
    have hu := h.1
    unfold inv at hu
    rw [inverseEq,read_sub,read_mul hi.isolated,read_one,read_atom,
      cut.site,map_sub,map_mul,map_site,map_one,sub_eq_zero,siteP,D,mul_assoc] at hu
    exact reverse hi.isolated hd ha cl r h.2 _ hu
  exact le_antisymm ((aux _).mpr le_rfl) ((aux _).mp le_rfl)

theorem Cut.reduced (cut : Cut α e m p l) (hc : Isolates (fieldQ q) (σ α))
    (r : RingP K →+* A) :
    let x := fun z => r (X z)
    r (readP α (reducedP q l)) = E e m (r (C p)) (I e x) (J e x) (T e x) := by
  intro x
  rw [reducedP,read_prod hc,cut.par,map_list_prod,map_pars]
  simp only [pars,List.prod_cons,List.prod_nil,mul_one,E,mul_assoc,x]

theorem boundary_value (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (r : RingP K →+* A) (hs : Sol e (fun z => r (X z))) :
    let x := fun z => r (X z)
    r (readP α (boundary q (V e))) = Bnd e (r (C p)) (I e x) (J e x) (T e x) := by
  intro x
  obtain ⟨a,b,c,d⟩ := columns hs
  rw [exact_contact hc hd hl p hg]
  simp only [(width hc hd ha e).2.2.1,contact8,map_mul,map_sub,map_add,map_pow,a,b,c,d]
  rfl

theorem Cut.frame [NumberField K] (cut : Cut α e m p l)
    (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2) :
    Frame α q s (V e) l ∧ (readP α (reducedP q l))^6 ∈
      ideal α (boundary q (V e) :: siteI q s (V e) l) := by
  have hw := (width hi.isolated hd ha e).1
  have hI := cut.ideal_eq hi hd ha cl
  let R := ideal α (siteI q s (V e) l)
  let π := Ideal.Quotient.mk R
  have sub : ideal α (baseI q s (V e)) ≤ R :=
    fun z hz => (cons_ideal _ _ _ _).mpr ⟨0,z,hz,by simp⟩
  have eq : Sol e (fun z => π (X z)) :=
    equations hi hd ha cl e π fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (sub h)
  have un : siteP e m (π (C p)) (fun z => π (X z)) * π (X (widthQ q s)) = 1 := by
    have h : π (readP α (inverseEq (fieldQ q) l.1.1 (widthQ q s))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (gen α List.mem_cons_self)
    rwa [inverseEq,read_sub,read_mul hi.isolated,read_one,read_atom,cut.site,
      map_sub,map_mul,map_site,map_one,sub_eq_zero] at h
  have lift (w : Poly) (z : RingP K) (h : π (readP α w) ∣ π z) :
      z ∈ ideal α (w :: siteI q s (V e) l) := by
    obtain ⟨a,ha'⟩ := h
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine (cons_ideal _ _ _ _).mpr ⟨b,z-b*readP α w,?_,by ring⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (z-b*readP α w) = 0
    rw [map_sub,map_mul,ha',mul_comm,sub_self]
  have hD := divides e m (π (C p)) _ _ _ _ un
  have hE := cut.reduced hi.isolated π
  have hB := boundary_value hi.isolated hd ha hl hg π eq
  have h6 : (readP α (reducedP q l))^6 ∈ ideal α (boundary q (V e) :: siteI q s (V e) l) :=
    lift _ _ (by rw [map_pow,hB,hE];exact hD.2)
  refine ⟨⟨by rw [cut.len.1,hd,hw],by rw [cut.nil,List.append_nil,cut.len.2,hd],
    by rw [hw];exact cut.fits,?_,?_,?_,?_,?_⟩,h6⟩
  · intro w hw'

    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← hI]
    exact gen α (List.mem_cons_of_mem _ hw')
  · intro w hw'
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hI]
    exact sub (gen α hw')
  · intro Q hQ hsub
    refine ⟨_,List.mem_cons_self,?_⟩
    let A := RingP K ⧸ Q
    let f := Ideal.Quotient.mkₐ K Q
    let x := fun i : ℕ => f (X i)
    have hf : aeval x = f := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
    have hs : Sol e x := equations hi hd ha cl e f.toRingHom
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (sub h))
    have hn : siteP e m (algebraMap K A p) x ≠ 0 := by
      have h : f.toRingHom (readP α (inverseEq (fieldQ q) l.1.1 (widthQ q s))) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (gen α List.mem_cons_self))
      rw [inverseEq,read_sub,read_mul hi.isolated,read_one,read_atom,cut.site,
        map_sub,map_mul,map_site,map_one,sub_eq_zero] at h
      rw [show f.toRingHom (C p) = algebraMap K A p from f.commutes p] at h
      exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
    intro hz
    apply etale hi.isolated cut x hs hn
    rw [← Ar.word_map,hf]
    rw [frameJ,cut.nil,List.append_nil,hw] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (lift _ _ (by rw [hB,hE];exact hD.1))
  · intro Q hQ hs
    exact hQ.mem_of_pow_mem 6 (hs h6)


def delta (e : Chart) (i j k u : A) := (eps e : A)*W e i j*u*rac e i j k
theorem cleared (e : Chart) (m : Mode) (p i j k u n b : F)
    (hu : D e m p i j k * u = 1)
    (h : M e m p i j k*n = (Log e i j k).det*b) :
    E e m p i j k * n * (H e i j k)^4 =
      b*(H e i j k)^2*Bnd e p i j k * delta e i j k u := by
  have nd : D e m p i j k ≠ 0 := left_ne_zero_of_mul (hu.symm ▸ one_ne_zero)
  have nm : M e m p i j k ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul nd)
  have pair : E e m p i j k * omitted m j k (G e p i j k) = i*j*k*G e p i j k := by
    cases m <;> simp only [E,mid,lst,omitted] <;> ring
  have sign : (i*j*k*G e p i j k) * (Log e i j k).det * H e i j k ^ 4 =
      (H e i j k)^2 * Bnd e p i j k * (eps e : F) * rac e i j k := by
    rw [log_det,bnd]
    cases e <;> norm_num [ei,ej,ek,H,eps,rac,pick] <;> ring
  apply mul_left_cancel₀ nm
  apply mul_right_cancel₀ nd
  calc
    _ = (E e m p i j k * omitted m j k (G e p i j k)) * (Log e i j k).det *
          H e i j k ^ 4 * (b * W e i j * M e m p i j k) := by
        rw [D]
        linear_combination (E e m p i j k * (H e i j k)^4 * W e i j *
          omitted m j k (G e p i j k) * M e m p i j k) * h
    _ = _ := by
      rw [pair,sign,delta]
      linear_combination -(M e m p i j k * b * (H e i j k)^2 * Bnd e p i j k *
        (eps e : F) * rac e i j k * W e i j) * hu

theorem Cut.jac (cut : Cut α e m p l) (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hs : Sol e (fun z => r (X z)))
    (hu : r (X 48) * r (readP α l.1.1) = 1) :
    let x := fun z => r (X z)
    r (readP α (factorLeft q s (V e) l)) = r (readP α (denom q s (V e) l)) *
      delta e (I e x) (J e x) (T e x) (r (X 48)) := by
  intro x
  let : Algebra K F := (r.comp C).toAlgebra
  have hx : (aeval x : RingP K →ₐ[K] F).toRingHom = r := by
    apply MvPolynomial.ringHom_ext
    · intro a; change aeval x (C a) = _;rw [aeval_C];rfl
    intro z;change aeval x (X z) = _;rw [aeval_X]
  have he (a : Poly) : r (readP α a) = ev α x a := (DFunLike.congr_fun hx _).symm.trans
    (Ar.word_map x a)
  obtain ⟨hw,_,hz,_⟩ := width hc hd ha e
  have hy : r (readP α (y0 q (V e))) = H e (I e x) (J e x) (T e x) := by
    rw [y0,read_atom,hz]
    exact (columns hs).1
  have hb : r (readP α (denom q s (V e) l)) = r (readP α (frameJ q s l)) *
      (H e (I e x) (J e x) (T e x))^2 * Bnd e (r (C p)) (I e x) (J e x) (T e x) := by
    rw [← boundary_value hc hd ha hl hg r hs,← hy,denom,boundary,divisorP,
      read_mul hc,read_prod hc,read_prod hc,hd]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_pow hc,read_prod hc,
      map_mul,map_pow,map_one]
    ring
  rw [mul_comm,cut.site,map_site] at hu
  have nd : siteP e m (algebraMap K F p) x ≠ 0 := left_ne_zero_of_mul (hu.symm ▸ one_ne_zero)
  have hJ : M e m (r (C p)) (I e x) (J e x) (T e x) * r (readP α (pullJ q s (V e) l)) =
      (Log e (I e x) (J e x) (T e x)).det * r (readP α (frameJ q s l)) := by
    rw [he,he,pullJ,frameJ,cut.nil,List.append_nil,hw,tailY,y0,hd,hz]
    simp only [hz]
    exact ordered hc cut x hs nd
  rw [hb,factorLeft,read_prod hc]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_pow hc,hl,
    map_mul,map_pow,hy,mul_one,cut.reduced hc]
  rw [← mul_assoc]
  exact cleared e m _ _ _ _ _ _ _ hu hJ


def jp (e : Chart) (p i j k : A) := pick e (p*(1-i)*j) (p*(1-i))
  (p*(1-i*j)) (p*k*(1-i)*j)
def sp (e : Chart) (i k : A) := pick e k (i*k) (i*k) 1
theorem products (e : Chart) (x y t p : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) :
    let i := ti e x y
    let j := tj e x y
    let k := tk e x y t
    rac e i j k*(p*(x-1)*(1+y)+t) = G e p i j k ∧
    rac e i j k*t = sp e i k ∧ rac e i j k*(p*(x-1)*y) = jp e p i j k := by
  intro i j k
  cases e <;> simp only [i,j,k,rac,G,sp,jp,ti,tj,tk,pick] <;>
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem regular (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (kt : RingHom.ker τ = ideal α [torusEq q]) (pt : Point τ r α q s (V e))
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1) :
    let x := fun z => r (X z)
    ∀ a ∈ basics q, delta e (I e x) (J e x) (T e x) (r (X 48))*atT τ α a ∈ reg r 49 := by
  intro x a ha'
  obtain ⟨dx,dy,dt,dn⟩ := tor_vals hc hd kt
  have tor : Tor e (τ (X 0)) (τ (X 1)) (τ (X 2)) := ⟨dx,dy,dt,fun _ => dn⟩
  have hv (z) (hz : z < 48) : x z = form e (ti e (τ (X 0)) (τ (X 1)))
      (tj e (τ (X 0)) (τ (X 1))) (tk e (τ (X 0)) (τ (X 1)) (τ (X 2)))
      (tl e (τ (X 0)) (τ (X 1)) (τ (X 2))) z := by
    apply mul_right_cancel₀ pt.hu
    change r (X z) * _ = _
    rw [pt.norm z ((width hc hd ha e).1.symm ▸ hz),pivotval hc hd ha,Uval hc hd ha _ z hz]
    exact (scaled e _ _ _ tor z).symm
  obtain ⟨u,v,w,_⟩ := recover x _ _ _ _ (forward _ _ _ _ tor).2 hv
  have h := products e _ _ _ (τ (C p)) dx dy dt
  dsimp only at h
  rw [← u,← v,← w] at h
  obtain ⟨g,t,b⟩ := h
  let R := reg r 49
  have hi : I e x ∈ R := in_reg r (show ii e < 49 by cases e <;> decide)
  have hj' : J e x ∈ R := in_reg r (show jj e < 49 by cases e <;> decide)
  have hk : T e x ∈ R := in_reg r (show kk e < 49 by cases e <;> decide)
  have hp : τ (C p) ∈ R := by rw [← pt.co];exact Ar.c_reg r p _
  have ha0 := R.sub_mem R.one_mem hi
  have hb0 := R.sub_mem R.one_mem (R.mul_mem hi hj')
  have he : (eps e : F) ∈ R := by
    cases e <;> first | exact R.neg_mem R.one_mem | exact R.one_mem
  have hw : W e (I e x) (J e x) ∈ R := by
    cases e
    · exact ha0
    · exact ha0
    · exact hb0
    · simp [W,a0,pick,R]
  rw [delta,mul_assoc]
  apply R.mul_mem (R.mul_mem (R.mul_mem he hw) (in_reg r (show 48 < 49 by decide)))
  simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at ha'
  unfold atT
  rcases ha' with rfl|rfl|rfl
  · rw [hg,map_add,map_mul,map_mul,map_sub,map_one,map_add,map_one,g]
    cases e
    · exact R.add_mem hk (R.mul_mem (R.mul_mem hp ha0) (R.add_mem R.one_mem hj'))
    · exact R.add_mem (R.mul_mem hi hk) (R.mul_mem (R.mul_mem hp ha0)
        (R.add_mem R.one_mem (R.mul_mem hi hj')))
    · exact R.add_mem (R.mul_mem hi hk) (R.mul_mem (R.mul_mem hp hb0) (R.add_mem R.one_mem hi))
    · exact R.add_mem R.one_mem (R.mul_mem (R.mul_mem (R.mul_mem hk hp) ha0) (R.add_mem R.one_mem hj'))
  · rw [shiftP,hd,read_atom,t]
    cases e <;> first | exact hk | exact R.mul_mem hi hk | exact R.one_mem
  · rw [hj,map_mul,map_mul,map_sub,map_one,b]
    cases e
    · exact R.mul_mem (R.mul_mem hp ha0) hj'
    · exact R.mul_mem hp ha0
    · exact R.mul_mem hp hb0
    · exact R.mul_mem (R.mul_mem (R.mul_mem hp hk) ha0) hj'

theorem atCut [NumberField K] (h : Data σ α p q s)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (e : Chart)
    (av : Ar.available τ α q s (V e)) (Q : Ideal (RingP K)) (hQ : Q.IsPrime)
    (hsub : ideal α (baseI q s (V e)) ≤ Q)
    (m : Mode) (hm : siteP e m (Ideal.Quotient.mk Q (C p))
      (fun i => Ideal.Quotient.mk Q (X i)) ≠ 0) :
    ∃ l, Seed α q s (V e) l ∧ readP α l.1.1 ∉ Q := by
  let r := Ideal.Quotient.mk Q
  obtain ⟨l,cut⟩ := makeCut h.hi e m p
  have hn : readP α l.1.1 ∉ Q := by
    intro hz
    have hh : r (readP α l.1.1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [cut.site,map_site] at hh
    exact hm hh
  rcases av with he|⟨t,pt,_,choosePt⟩
  · exact ((Ideal.ne_top_iff_one Q).mp hQ.ne_top (hsub he)).elim
  obtain ⟨fr,pow6⟩ := cut.frame h.hi h.hd h.ha h.cl h.hl h.hg
  have hs : t (readP α l.1.1) ≠ 0 := by
    obtain ⟨y,hy⟩ := on_width (α := α) (fitH fr)
    rw [← hy] at hn ⊢
    exact fun e => hn (hsub ((saturated h.hi ht h.cl pt.valid pt.hu pt.co pt.norm).2 y e))
  obtain ⟨ψ,b,hk,_,inv⟩ := choosePt l (fitH fr) hs
  rw [h.hw] at inv
  have sol := equations h.hi h.hd h.ha h.cl e ψ
    (saturated h.hi ht h.cl b.valid b.hu b.co b.norm).1
  have jac := cut.jac h.hi.isolated h.hd h.ha h.hl h.hg sol inv
  have test : Test α q s (V e) l := by
    refine ⟨fr,?_⟩
    intro f hf
    have hr := regular h.hi.isolated h.hd h.ha ht b h.hg hj f hf
    rw [← show widthQ q s + 1 = 49 by rw [h.hw]] at hr
    obtain ⟨z,hz⟩ := hr
    change ψ (inc z) = _ at hz
    exact ⟨z,by rw [← hk,RingHom.mem_ker,map_sub,map_mul,map_mul,hz,jac,
      read_back h.hi.isolated (basic_fit h.hi f hf) b.co (b.backEq h.hi.isolated),mul_assoc,sub_self]⟩
  refine ⟨l,⟨⟨test,pow6⟩,?_⟩,hn⟩
  rw [cut.eqs,(width h.hi.isolated h.hd h.ha e).2.2.2]

  refine List.mem_map.mpr ⟨off e+(V e).2,by cases e <;> decide,?_⟩
  cases e <;> norm_num [off,V,rows,form,fa,fac,zz,H,R,Y,Z,pick]

end R31SeedB65

end

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31SeedB65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F}

open Chart R31Pivots63.Mode R31Glue63
open R31Pivots63 (Mode)
open R31Transport64 (Data Outside Guard Seed)
variable {p : K}

theorem split29 [IsDomain A] (p i j k : A) (hp : p ≠ 0) (hi : i = 0)
    (h47 : j^2*k = 0) :
    (G b0 p i j k ≠ 0 ∧ D b0 plain p i j k ≠ 0) ∨
    (G b0 p i j k = 0 ∧ k ≠ 0 ∧ j = 0 ∧ M b0 last p i j k = 1 ∧ D b0 last p i j k ≠ 0) ∨
    (G b0 p i j k = 0 ∧ k = 0 ∧ j = -1 ∧ M b0 middle p i j k = p ∧
      D b0 middle p i j k ≠ 0) := by
  by_cases hg : G b0 p i j k = 0
  case neg =>
    exact Or.inl ⟨hg,by simp only [D,M,omitted,mul_one];exact mul_ne_zero (by simp [W,a0,pick,hi]) hg⟩
  by_cases hk : k = 0
  case neg =>
    have hj : j = 0 := by by_contra h; exact (mul_ne_zero (pow_ne_zero 2 h) hk) h47
    exact Or.inr (Or.inl ⟨hg,hk,hj,rfl,by simp [D,W,a0,M,omitted,Gk,pick,hi,hk]⟩)
  have h : 1 + j = 0 := by simpa [G,pick,hi,hk,hp] using hg
  have hj : j = -1 := by linear_combination h
  exact Or.inr (Or.inr ⟨hg,hk,hj,by simp [M,Gj,pick,hi],
    by simp [D,W,a0,M,omitted,Gj,pick,hi,hj,hp]⟩)

theorem fibre29 [NumberField K] (h : Data σ α p q s) (hp : p ≠ 0)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (ht : RingHom.ker τ = ideal α [torusEq q])
    (av : Ar.available τ α q s (V b0)) (Q : Ideal (RingP K)) (hq : Q.IsPrime)
    (sub : ideal α (baseI q s (V b0)) ≤ Q) (out : Outside Q) (gd : Guard Q 29) :
    ∃ l, Seed α q s (V b0) l ∧ readP α l.1.1 ∉ Q := by
  let r := Ideal.Quotient.mk Q
  let x := fun i : ℕ => r (X i)
  have hs : Sol b0 x := equations h.hi h.hd h.ha h.cl b0 r fun _ he =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (sub he)
  have hi : I b0 x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (gd.1 (by decide))
  have hw : x 47 = J b0 x ^ 2 * T b0 x := by
    rw [(solve hs).1 47 (by decide)]
    norm_num [form,fa,fac,zz,Z,pick,pow_two]
  have h47 : J b0 x ^ 2 * T b0 x = 0 := hw ▸
    (show x 47 = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr out.2.2)
  have hp' : r (C p) ≠ 0 := (map_ne_zero_iff (r.comp C) (r.comp C).injective).mpr hp
  have ok := atCut h hj ht b0 av Q hq sub
  rcases split29 _ _ _ _ hp' hi h47 with a|b|c
  · exact ok plain a.2
  · exact ok last b.2.2.2.2
  exact ok middle c.2.2.2.2

theorem pairR (e : Chart) (he : e = ra ∨ e = rc) (x : ℕ → A) (hs : Sol e x)
    (ga : x (pick e 0 22 21 0) = 0) (gc : x (pick e 0 34 33 0) = 0)
    (hz : x 47 = 0) (p : A) :
    I e x = 0 ∧ T e x = 0 ∧ W e (I e x) (J e x) = 1 ∧
      G e p (I e x) (J e x) (T e x) = p := by
  rcases he with rfl|rfl
  · have ha : I ra x = 0 := ga
    have hc : I ra x * J ra x = 0 := by
      change x 34 = 0 at gc
      rw [(solve hs).1 34 (by decide)] at gc
      simpa [form,fa,fac,zz,Y,pick] using gc
    have hk : T ra x = 0 := hz
    refine ⟨ha,hk,by simp [W,a0,pick,ha],?_⟩
    change I ra x * T ra x + p * (1-I ra x) * (1+I ra x * J ra x) = p
    rw [hc,ha,hk];ring
  · have hc : I rc x = 0 := gc
    have ha : I rc x * J rc x = 0 := by
      change x 21 = 0 at ga
      rw [(solve hs).1 21 (by decide)] at ga
      simpa [form,fa,fac,zz,R,pick] using ga
    have hk : T rc x = 0 := hz
    refine ⟨hc,hk,by simp [W,a0,pick,ha],?_⟩
    change I rc x * T rc x + p * (1-I rc x * J rc x) * (1+I rc x) = p
    rw [ha,hc,hk];ring

theorem fibresR [NumberField K] (h : Data σ α p q s) (hp : p ≠ 0)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (e : Chart) (he : e = ra ∨ e = rc)
    (av : Ar.available τ α q s (V e)) (Q : Ideal (RingP K)) (hq : Q.IsPrime)
    (sub : ideal α (baseI q s (V e)) ≤ Q) (out : Outside Q) (gd : Guard Q (pick e 0 46 45 0)) :
    ∃ l, Seed α q s (V e) l ∧ readP α l.1.1 ∉ Q := by
  let r := Ideal.Quotient.mk Q
  let x := fun i : ℕ => r (X i)
  have hs : Sol e x := equations h.hi h.hd h.ha h.cl e r fun _ hm =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (sub hm)
  have hp' : r (C p) ≠ 0 := (map_ne_zero_iff (r.comp C) (r.comp C).injective).mpr hp
  have ga : x (pick e 0 22 21 0) = 0 := by
    rcases he with rfl|rfl <;> exact Ideal.Quotient.eq_zero_iff_mem.mpr (gd.1 (by decide))
  have gc : x (pick e 0 34 33 0) = 0 := by
    rcases he with rfl|rfl <;> exact Ideal.Quotient.eq_zero_iff_mem.mpr (gd.2 (by decide))
  obtain ⟨_,_,hw,hg⟩ := pairR e he x hs ga gc (Ideal.Quotient.eq_zero_iff_mem.mpr out.2.2) (r (C p))
  apply atCut h hj ht e av Q hq sub plain
  change D e plain (r (C p)) (I e x) (J e x) (T e x) ≠ 0
  rwa [D,M,omitted,hw,hg,one_mul,mul_one]

open R31Transport64 in
theorem redirect [NumberField K] (h : Data σ α p q s) (hp : p ≠ 0)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (ht : RingHom.ker τ = ideal α [torusEq q])
    (av : ∀ v ∈ pivots q s, Ar.available τ α q s v)
    (hv : v ∈ pivots q s) (Q : Ideal (RingP K)) (hq : Q.IsPrime)
    (sub : ideal α (baseI q s v) ≤ Q) (out : Outside Q)
    (h5 : X 5 ∈ Q) (h29 : X 29 ∉ Q) :
    ∃ l, Seed α q s v l ∧ readP α l.1.1 ∉ Q ∧
      ∃ rs, l.1.2 = subP (atom (slot q v)) unitP :: rs := by
  let w := V b0
  have hw := (width h.hi.isolated h.hd h.ha b0).2.1
  have hn : X (slot q w) ∉ Q := by rw [show w = _ from rfl,(width h.hi.isolated h.hd h.ha b0).2.2.2];exact h29
  let G := FractionRing (RingP K ⧸ Q)
  let a := algebraMap (RingP K ⧸ Q) G
  let r := a.comp (Ideal.Quotient.mk Q)
  have ker : RingHom.ker r = Q := by
    ext x
    rw [RingHom.mem_ker,show r = _ from rfl,RingHom.comp_apply,
      map_eq_zero_iff a (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
  have hx : r (X (slot q w)) ≠ 0 := by rw [Ne,← RingHom.mem_ker,ker];exact hn
  have hz : R31Transport64.Z α r (baseI q s v) := by rw [R31Transport64.Z,ker];exact sub
  let t := R31Transport64.norm r (r (X (slot q w)))⁻¹
  have bs : R31Transport64.Z α t (baseI q s w) := (moveBase h.cl r _ (mul_inv_cancel₀ hx)).mpr ((splitBase r).mp hz).2
  have keep (k : ℕ) (m : X k ∈ Q) : X k ∈ RingHom.ker t := by
    have z : r (X k) = 0 := RingHom.mem_ker.mp (ker.symm ▸ m)
    rw [RingHom.mem_ker];simp [t,R31Transport64.norm,z]

  obtain ⟨l,sd,hs⟩ := fibre29 h hp hj ht (av w hw) _ (RingHom.ker_isPrime t) bs
    ⟨keep _ out.1,keep _ out.2.1,keep _ out.2.2⟩ ⟨fun _ => keep _ h5,fun h => by omega⟩
  obtain ⟨b,u,z,ne⟩ := prepare h hv hw sd r hx hz hs
  have nb : readP α b.1.1 ∉ Q := by rw [← ker];exact ne
  obtain ⟨fr,pow6⟩ := frame h ht (av v hv) hv hw sd.1 z
  obtain ⟨i,⟨src⟩⟩ := realize h.hi ht h.cl (av w hw) sd.1.1 (RingHom.ker_isPrime t) bs hs
  obtain ⟨j,⟨dst⟩⟩ := localRows h.hi ht h.cl (av v hv) fr Q hq sub nb

  obtain ⟨rs,_,eq⟩ := z.rows
  refine ⟨b,⟨⟨sections h.hi ht h.cl src dst (inverseTag h.hi.isolated h.cl src dst z),pow6⟩,
    ?_⟩,nb,_,eq⟩
  rw [eq,R31Transport64.rebase,List.map_cons,read_sub,read_atom,read_one]
  exact List.mem_cons_self

theorem fibre27 [NumberField K] (h : Data σ α p q s) (hp : p ≠ 0)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (ht : RingHom.ker τ = ideal α [torusEq q])
    (av : ∀ v ∈ pivots q s, Ar.available τ α q s v)
    (Q : Ideal (RingP K)) (hq : Q.IsPrime)
    (sub : ideal α (baseI q s (V i10)) ≤ Q) (out : Outside Q) (gd : Guard Q 27) :
    ∃ l, Seed α q s (V i10) l ∧ readP α l.1.1 ∉ Q := by
  let r := Ideal.Quotient.mk Q
  let x := fun i : ℕ => r (X i)
  have hs : Sol i10 x := equations h.hi h.hd h.ha h.cl i10 r fun _ he =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (sub he)
  have hi : I i10 x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (gd.1 (by decide))
  have w29 : x 29 = T i10 x ^ 2 := by
    rw [(solve hs).1 29 (by decide),hi]
    norm_num [form,fa,fac,zz,R,pick,pow_two]
  have hv := (width h.hi.isolated h.hd h.ha i10).2.1
  by_cases hk : T i10 x = 0
  · have hg : G i10 (r (C p)) (I i10 x) (J i10 x) (T i10 x) = 1 := by simp [G,pick,hk]
    apply atCut h hj ht i10 (av _ hv) Q hq sub plain
    change D i10 plain (r (C p)) (I i10 x) (J i10 x) (T i10 x) ≠ 0
    simp only [D,omitted,M,hg];simp [W,a0,pick]
  have h5 : X 5 ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change x 5 = 0
    rw [(solve hs).1 5 (by decide),hi]
    norm_num [form,fa,fac,pick]
  have h29 : X 29 ∉ Q := fun a => (pow_ne_zero 2 hk) (w29.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr a))
  obtain ⟨l,sd,hn,_⟩ := redirect h hp hj ht av hv Q hq sub out h5 h29
  exact ⟨l,sd,hn⟩

theorem seedsB (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    letI := r.nf
    let q := movingQ 1
    ∀ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) →
      s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) → Closure r.α q s →
      ∀ w ∈ pivots q s, slot q w ∈ ([29,46,45,27] : List ℕ) →
        ∀ Q : Ideal (RingP r.K), Q.IsPrime → ideal r.α (baseI q s w) ≤ Q →
          Outside Q → Guard Q (slot q w) → ∃ l, Seed r.α q s w l ∧ readP r.α l.1.1 ∉ Q := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  let q := movingQ 1
  intro _ _ s fit ha cl w hw hn Q hQ sub out gd
  have hi := r.input
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,hj⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg hj
  have h : Data r.σ r.α (Moving.P : r.K) q s := ⟨hi,hd,ha,cl,hl,hg⟩
  have hp : (Moving.P : r.K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  obtain ⟨F,k,t,ht,g⟩ := pivot_fields hi
  have av := g s fit cl
  have he : ∃ e, w = V e := by
    obtain ⟨a,_,hb⟩ := List.mem_flatMap.mp hw
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hb
    have hlt := List.mem_range.mp hj'
    change j < dimQ q + 1 at hlt
    simp only [slot,List.mem_cons,List.not_mem_nil,or_false] at hn
    rw [h.hd] at hn hlt
    rcases hn with en|en|en|en
    · exact ⟨b0,Prod.ext (by change a = 7;omega) (by change j = 1;omega)⟩
    · exact ⟨ra,Prod.ext (by change a = 11;omega) (by change j = 2;omega)⟩
    · exact ⟨rc,Prod.ext (by change a = 11;omega) (by change j = 1;omega)⟩
    · exact ⟨i10,Prod.ext (by change a = 6;omega) (by change j = 3;omega)⟩
  obtain ⟨e,rfl⟩ := he
  rw [(width h.hi.isolated h.hd h.ha e).2.2.2] at gd
  cases e
  · exact fibre29 h hp hj ht (av _ hw) Q hQ sub out gd
  · exact fibresR h hp hj ht ra (.inl rfl) (av _ hw) Q hQ sub out gd
  · exact fibresR h hp hj ht rc (.inr rfl) (av _ hw) Q hQ sub out gd
  · exact fibre27 h hp hj ht av Q hQ sub out gd

end R31SeedB65

end
