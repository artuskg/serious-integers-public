import R31Transport64
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31SeedA65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63 R31Transport64
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ r : RingP K →+* F} {l : Site}

open R31Pivots63 (vars bounded get_map Uval tor_vals)

/-- In ar the flags select X instead of i, and g' instead of j respectively. -/
inductive Kind where
  | ar (a g : Bool)
  | s0 | s1 | u0 | u1
open Kind
variable {e : Kind}

def V : Kind → Pivot
  | ar _ _ => (5,2) | s0 => (0,0) | s1 => (3,2) | u0 => (0,3) | u1 => (3,3)
def θ (e : Kind) := (V e).1*4+(V e).2
def off (e : Kind) := (V e).1*4
def iSlot : Kind → ℕ
  | ar _ _ => 46 | s0 => 3 | s1 => 15 | u0 => 27 | u1 => 39
def jSlot : Kind → ℕ
  | ar _ _ => 14 | s0 => 4 | s1 => 22 | u0 => 15 | u1 => 3
def kSlot : Kind → ℕ
  | ar _ _ => 10 | s0 => 12 | s1 => 2 | u0 => 0 | u1 => 14
def shift : Kind → A
  | ar _ _ => 1 | _ => 0
def I (e : Kind) (x : ℕ → A) := x (iSlot e) - shift e
def J (e : Kind) (x : ℕ → A) := x (jSlot e)
def T (e : Kind) (x : ℕ → A) := x (kSlot e)

def fac (b c d l m n : A) :=
  [c*l,c*m,c*n,d*l,d*m,d*n,b*c*l,b*c*m,b*c*n,b*d*l,b*d*m,b*d*n]
def seg (b c d l m n h y t : A) (z : ℕ) :=
  ((fac b c d l m n)[z/4]?.getD 0) * (([h,b*h,y,t] : List A)[z%4]?.getD 0)
def form (e : Kind) (i j k : A) : ℕ → A :=
  match e with
  | ar _ _ => seg (1+i) k 1 j k 1 k 1 (i*j)
  | s0 => seg (1+i*j) 1 k 1 j (j*k) 1 k i
  | s1 => seg (1+i*j) k 1 1 (j*k) j k 1 i
  | u0 => seg i 1 j 1 (k*(i-1)) (k*(i-1)*j) k (k*j) 1
  | u1 => seg i j 1 1 (k*(i-1)*j) (k*(i-1)) (k*j) k 1
def dep (e : Kind) := (List.range 48).filter fun z =>
  decide (z ≠ iSlot e ∧ z ≠ jSlot e ∧ z ≠ kSlot e)
def rows (e : Kind) (x : ℕ → A) (z : ℕ) := x z - form e (I e x) (J e x) (T e x) z
def Sol (e : Kind) (x : ℕ → A) := ∀ z ∈ dep e, rows e x z = 0

theorem dep_lt {z : ℕ} (h : z ∈ dep e) : z < 48 :=
  List.mem_range.mp (List.mem_filter.mp h).1
theorem dep_len (e : Kind) : (dep e).length = 45 := by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide
theorem map_seg (f : A →+* B) (b c d l m n h y t : A) (z : ℕ) :
    f (seg b c d l m n h y t z) = seg (f b) (f c) (f d) (f l) (f m) (f n) (f h) (f y) (f t) z := by
  rw [seg,map_mul,get_map,get_map]
  simp only [seg,fac,List.map_cons,List.map_nil,map_mul]
theorem map_form (f : A →+* B) (e : Kind) (i j k : A) (z : ℕ) :
    f (form e i j k z) = form e (f i) (f j) (f k) z := by
  cases e <;> simp [form,map_seg]
theorem map_I (f : A →+* B) (e : Kind) (x : ℕ → A) :
    f (I e x) = I e (fun z => f (x z)) := by cases e <;> simp [I,shift]
theorem map_rows (f : A →+* B) (e : Kind) (x : ℕ → A) (z : ℕ) :
    f (rows e x z) = rows e (fun i => f (x i)) z := by
  rw [rows,map_sub,map_form,map_I];rfl

theorem coords (e : Kind) (i j k : A) :
    form e i j k (iSlot e) = i + shift e ∧ form e i j k (jSlot e) = j ∧
    form e i j k (kSlot e) = k ∧ form e i j k (θ e) = 1 := by
  cases e <;> norm_num [form,seg,fac,iSlot,jSlot,kSlot,θ,V,shift,add_comm]

theorem recover (x : ℕ → A) (i j k : A) (h : ∀ z < 48, x z = form e i j k z) :
    I e x = i ∧ J e x = j ∧ T e x = k ∧ Sol e x := by
  obtain ⟨a,b,c,_⟩ := coords e i j k
  have hi : I e x = i := by rw [I,h _ (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide),a,add_sub_cancel_right]
  have hj : J e x = j := (h _ (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide)).trans b
  have hk : T e x = k := (h _ (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide)).trans c
  refine ⟨hi,hj,hk,fun z hz => ?_⟩
  rw [rows,hi,hj,hk,h z (dep_lt hz),sub_self]

theorem solve {x : ℕ → A} (h : Sol e x) :
    ∀ z < 48, x z = form e (I e x) (J e x) (T e x) z := by
  intro z hz
  obtain ⟨a,b,c,_⟩ := coords e (I e x) (J e x) (T e x)
  by_cases u : z = iSlot e
  · rw [u,a,I,sub_add_cancel]
  by_cases v : z = jSlot e
  · rw [v,b];rfl
  by_cases w : z = kSlot e
  · rw [w,c];rfl
  exact sub_eq_zero.mp (h z (by simp [dep,hz,u,v,w]))

theorem unique {x y : ℕ → A} (hx : Sol e x) (hy : Sol e y)
    (hi : I e x = I e y) (hj : J e x = J e y) (ht : T e x = T e y) :
    ∀ z < 48, x z = y z := by
  intro z hz
  rw [solve hx z hz,solve hy z hz,hi,hj,ht]

theorem same (x y : ℕ → A) (hx : ∀ z < 48, x z = y z) (e : Kind) :
    I e x = I e y ∧ J e x = J e y ∧ T e x = T e y := by
  unfold I J T
  rw [hx _ (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide),hx (jSlot e) (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide),
    hx (kSlot e) (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide)]
  exact ⟨rfl,rfl,rfl⟩

theorem inc_rows {z : ℕ} (h : z < 48) :
    inc (rows e (vars K) z) = rows e (X : ℕ → RingP K) z := by
  let f := (rename (Fin.val : Fin 48 → ℕ) (R := K)).toRingHom
  have hv (z) (hz : z < 48) : f (vars K z) = X z := bounded hz
  obtain ⟨a,b,c⟩ := same _ _ hv e
  change f _ = _
  rw [map_rows,rows,rows,a,b,c,hv _ h]

theorem width (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (e : Kind) :
    widthQ q s = 48 ∧ V e ∈ pivots q s ∧
    (∀ j, slot q ((V e).1,j) = off e+j) ∧ slot q (V e) = θ e := by
  have len : s.1.1.length = 12 := by simpa [aux12] using congrArg List.length ha
  refine ⟨(Ar.coordinates hc hd ha).1,?_,?_,?_⟩
  · rw [pivots,len,hd]; cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide
  · simp [slot,hd,off]
  · simp [slot,hd,θ]

/-- Scaling all 48 columns in the original order, including repetitions. -/
theorem scale (x y t c d l m n h v w R S D : F)
    (hc : c*R=1) (hd : d*R=y) (hl : l*S=t) (hm : m*S=x-1) (hn : n*S=(x-1)*y)
    (hh : h*D=1) (hv : v*D=y) (hw : w*D=t) (z : ℕ) :
    seg x c d l m n h v w z * (R*S*D) =
    ((aux12 x y t)[z/4]?.getD 0) * ((Ar.z4 x y t)[z%4]?.getD 0) := by
  have hlst : (fac x c d l m n).map (fun a => a*(R*S)) = aux12 x y t := by
    simp only [fac,aux12,List.map_cons,List.map_nil,List.cons.injEq]
    repeat' apply And.intro
    · calc
        _ = (c*R)*(l*S) := by ring
        _ = _ := by rw [hc,hl]; ring
    · calc
        _ = (c*R)*(m*S) := by ring
        _ = _ := by rw [hc,hm]; ring
    · calc
        _ = (c*R)*(n*S) := by ring
        _ = _ := by rw [hc,hn]; ring
    · calc
        _ = (d*R)*(l*S) := by ring
        _ = _ := by rw [hd,hl]
    · calc
        _ = (d*R)*(m*S) := by ring
        _ = _ := by rw [hd,hm]
    · calc
        _ = (d*R)*(n*S) := by ring
        _ = _ := by rw [hd,hn]
    · calc
        _ = x*(c*R)*(l*S) := by ring
        _ = _ := by rw [hc,hl]; ring
    · calc
        _ = x*(c*R)*(m*S) := by ring
        _ = _ := by rw [hc,hm]; ring
    · calc
        _ = x*(c*R)*(n*S) := by ring
        _ = _ := by rw [hc,hn]; ring
    · calc
        _ = x*(d*R)*(l*S) := by ring
        _ = _ := by rw [hd,hl]
    · calc
        _ = x*(d*R)*(m*S) := by ring
        _ = _ := by rw [hd,hm]
    · calc
        _ = x*(d*R)*(n*S) := by ring
        _ = _ := by rw [hd,hn]
    · trivial
  have hz : [h,x*h,v,w].map (fun a => a*D) = Ar.z4 x y t := by
    simp [Ar.z4,hh,hv,hw,mul_assoc]
  rw [seg,← hlst,← hz,List.getElem?_map,List.getElem?_map]
  cases (fac x c d l m n)[z/4]? <;> cases ([h,x*h,v,w] : List F)[z%4]? <;>
    simp only [Option.map_some,Option.map_none,Option.getD_some,Option.getD_none] <;> ring

def Scaled (e : Kind) (i j k x y t : F) :=
  ∃ D : F, D ≠ 0 ∧ ∀ z, form e i j k z * D =
    ((aux12 x y t)[z/4]?.getD 0) * ((Ar.z4 x y t)[z%4]?.getD 0)

theorem fromTorus (e : Kind) (x y t : F) (hy : y ≠ 0) (ht : t ≠ 0) (hn : x-1 ≠ 0) :
    ∃ i j k : F, Scaled e i j k x y t := by
  cases e
  · refine ⟨x-1,t/((x-1)*y),y⁻¹,y*((x-1)*y)*y,by simp [hy,hn],fun z => ?_⟩
    rw [form,show 1+(x-1)=x by ring]
    apply scale <;> field_simp
  · refine ⟨t,(x-1)/t,y,1*t*1,by simp [ht],fun z => ?_⟩
    rw [form,show 1+t*((x-1)/t)=x by field_simp;ring]
    apply scale <;> field_simp
  · refine ⟨t/y,(x-1)*y/t,y⁻¹,y*t*y,by simp [ht,hy],fun z => ?_⟩
    rw [form,show 1+t/y*((x-1)*y/t)=x by field_simp;ring]
    apply scale <;> field_simp
  · refine ⟨x,y,t⁻¹,1*t*t,by simp [ht],fun z => ?_⟩
    rw [form]
    apply scale <;> field_simp
  · refine ⟨x,y⁻¹,y/t,y*t*t,by simp [ht,hy],fun z => ?_⟩
    rw [form]
    apply scale <;> field_simp

theorem toTorus (e : Kind) (i j k : F) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (ha : 1+i ≠ 0) (hb : 1+i*j ≠ 0) :
    ∃ x y t : F, x ≠ 0 ∧ y ≠ 0 ∧ t ≠ 0 ∧ Scaled e i j k x y t := by
  cases e
  · refine ⟨1+i,k⁻¹,i*j/k,ha,by simp [hk],by simp [hi,hj,hk],
      k⁻¹*(i/k)*k⁻¹,by simp [hi,hk],fun z => ?_⟩
    rw [form]
    apply scale <;> field_simp <;> ring
  · refine ⟨1+i*j,k,i,hb,hk,hi,1*i*1,by simp [hi],fun z => ?_⟩
    rw [form]
    apply scale <;> field_simp <;> ring
  · refine ⟨1+i*j,k⁻¹,i/k,hb,by simp [hk],by simp [hi,hk],
      k⁻¹*(i/k)*k⁻¹,by simp [hi,hk],fun z => ?_⟩
    rw [form]
    apply scale <;> field_simp <;> ring
  · refine ⟨i,j,k⁻¹,hi,hj,by simp [hk],1*k⁻¹*k⁻¹,by simp [hk],fun z => ?_⟩
    rw [form]
    apply scale <;> field_simp
  · refine ⟨i,j⁻¹,(k*j)⁻¹,hi,by simp [hj],by simp [hk,hj],
      j⁻¹*(k*j)⁻¹*(k*j)⁻¹,by simp [hk,hj],fun z => ?_⟩
    rw [form]
    apply scale <;> field_simp

theorem normalized (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (b : RingP K →+* F) {i j k : F} (h : Scaled e i j k (b (X 0)) (b (X 1)) (b (X 2))) :
    U b α q s (slot q (V e)) ≠ 0 ∧
    ∀ z < 48, form e i j k z * U b α q s (slot q (V e)) = U b α q s z := by
  obtain ⟨D,hn,hD⟩ := h
  have H (z) (hz : z < 48) : form e i j k z * D = U b α q s z :=
    (hD z).trans (Uval hc hd ha b z hz).symm
  have he := H (θ e) (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide)
  rw [(coords e i j k).2.2.2,one_mul] at he
  rw [(width hc hd ha e).2.2.2,← he]
  exact ⟨hn,H⟩

theorem normal (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (kt : RingHom.ker τ = ideal α [torusEq q]) (e : Kind) :
    U τ α q s (slot q (V e)) ≠ 0 ∧
    Sol e (fun z => U τ α q s z / U τ α q s (slot q (V e))) := by
  obtain ⟨_,hy,ht,hn⟩ := tor_vals hc hd kt
  obtain ⟨i,j,k,H⟩ := fromTorus e _ _ _ hy ht hn
  obtain ⟨hu,h⟩ := normalized hc hd ha τ H
  exact ⟨hu,(recover _ i j k (e := e) fun z hz => (div_eq_iff hu).mpr (h z hz).symm).2.2.2⟩

theorem reverse (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (r : RingP K →+* A)
    (hs : Sol e (fun z => r (X z))) :
    ideal α (baseI q s (V e)) ≤ RingHom.ker r := by
  let G := FractionRing (RingP K)
  let u := algebraMap (RingP K) G
  have inj : Function.Injective u := IsFractionRing.injective _ _
  let i := u (X 0)
  let j := u (X 1)
  let k := u (X 2)
  have hi : i ≠ 0 := (map_ne_zero_iff u inj).mpr (X_ne_zero _)
  have hj : j ≠ 0 := (map_ne_zero_iff u inj).mpr (X_ne_zero _)
  have hk : k ≠ 0 := (map_ne_zero_iff u inj).mpr (X_ne_zero _)
  have h1 : 1+i ≠ 0 := by
    rw [show 1+i = u (1+X 0) by simp [i],map_ne_zero_iff _ inj]
    intro h
    have he := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:K))) h
    simp at he
  have h2 : 1+i*j ≠ 0 := by
    rw [show 1+i*j = u (1+X 0*X 1) by simp [i,j],map_ne_zero_iff _ inj]
    intro h
    have he := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:K))) h
    simp at he
  obtain ⟨x,y,t,dx,dy,dt,hx⟩ := toTorus e _ _ _ hi hj hk h1 h2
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
  obtain ⟨nu,hscl⟩ := normalized hc hd ha b (e := e) (i := i) (j := j) (k := k)
    (by simpa [b] using hx)
  let g := eval₂Hom C (form e (X 0) (X 1) (X 2) : ℕ → RingP K)
  let f := u.comp g
  have hf (c : K) : f (C c) = b (C c) := by simp [f,g,b]
  obtain ⟨hm,hv,_,_⟩ := width hc hd ha e
  have hnorm (z) (hz : z < widthQ q s) : f (X z) * U b α q s (slot q (V e)) = U b α q s z := by
    rw [hm] at hz
    rw [RingHom.comp_apply,show g (X z) = _ from eval₂Hom_X' _ _ _,map_form]
    exact hscl z hz
  have left : ideal α (baseI q s (V e)) ≤ RingHom.ker f := by
    apply (below_ideal _ _ _).mpr
    intro a ha'
    rw [RingHom.mem_ker]
    rcases List.mem_cons.mp ha' with rfl|h
    · rw [read_sub,read_atom,read_one,map_sub,map_one,sub_eq_zero]
      have z := at_slot hv
      rw [embed_len] at z
      exact mul_right_cancel₀ nu ((hnorm _ z).trans (one_mul _).symm)
    obtain ⟨⟨hf',hh⟩,h0⟩ := cl.1 _ h
    have he := RingHom.mem_ker.mp (tor (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    rw [homogeneous_subst hc hf hnorm hf' hh] at he
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ nu)
  let a := fun z : ℕ => r (X z)
  let c := eval₂Hom (r.comp C) (fun z : ℕ => if z = 0 then I e a else if z = 1 then J e a else T e a)
  have cg (z) (hz : z < widthQ q s) : (c.comp g) (X z) = r (X z) := by
    rw [RingHom.comp_apply,show g (X z) = _ from eval₂Hom_X' _ _ _,map_form,
      show c (X 0) = I e a by simp [c],show c (X 1) = J e a by simp [c],
      show c (X 2) = T e a by simp [c]]
    exact (solve hs z (hm ▸ hz)).symm
  apply (below_ideal _ _ _).mpr
  intro p hp
  rw [RingHom.mem_ker,← read_congr (c.comp g) r (fun a => by simp [c,g]) cg
    (base_fits cl hv p hp) α]
  have z : u (g (readP α p)) = 0 := left (gen α hp)
  rw [RingHom.comp_apply,(map_eq_zero_iff _ inj).mp z,map_zero]

theorem equations [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (e : Kind) (r : RingP K →+* A) :
    ideal α (baseI q s (V e)) ≤ RingHom.ker r ↔ Sol e (fun z => r (X z)) := by
  refine ⟨fun h z hz => ?_,reverse hi.isolated hd ha cl r⟩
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
end R31SeedA65
end
