import R31Construct62
set_option autoImplicit false
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
def Goal (S : Pivot → Prop) (f : Solver) : Prop :=
  let r := observed (live_request f 1)
  letI := r.fld
  let q := movingQ 1
  let H := movingH r.K q
  ∃ (F : Type) (_ : Field F) (τ : RingP r.K →+* F),
    RingHom.ker τ = ideal r.α [torusEq q] ∧
    ∀ h : Polys, (∀ z ∈ h, Fits (dimQ q+1) z) → h.map (readP r.α) = H.map inc →
    ∀ e : Polys, Closure r.α q ((h,e),[],0) →
    let s : Spec := ((h,e),[],0)
    (∀ v ∈ pivots q s, Ar.available τ r.α q s v) ∧
    ∃ patches : Patch F → Prop, ∀ v ∈ pivots q s, S v → Covers τ r.α q s patches v
#check @LocalFrame
#check @Covers
#check @relative_of_one
#check @fifth_row
end R31Pivots63
end

/- Rings -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


/- false = I11 with l=1, true = Rs with n=1. These are entire pivots. -/
def V (e : Bool) : Pivot := if e then (11,3) else (9,3)
def off (e : Bool) : ℕ := if e then 44 else 36
def U0 (e : Bool) (x y t : A) := x*y*(if e then (x-1)*y else t)*t
def fac (a c l n : A) :=
  [a*c*l,a*c*(c*n),a*c*n,a*l,a*(c*n),a*n,c*l,c*(c*n),c*n,l,c*n,n]
def seg (a c l n h b d : A) (z : ℕ) :=
  ((fac a c l n)[z/4]?.getD 0) * (([h,b,d,1] : List A)[z%4]?.getD 0)
def form (e : Bool) (i j k l : A) :=
  if e then seg (i*k) (j*k) l 1 (i*j*k) j i
  else seg i j 1 ((1-i)*k) (i*j*k) (j*k) (i*k)
def I (e : Bool) (x : ℕ → A) := if e then x 46 else x 15
def J (e : Bool) (x : ℕ → A) := if e then x 45 else x 27
def T (e : Bool) (x : ℕ → A) := if e then (1-x 23)*x 39 else x 47+x 38
def L (e : Bool) (x : ℕ → A) := if e then x 39 else 1
def W (e : Bool) (i k : A) := if e then 1-i*k else 1
def dep (e : Bool) := (List.range 48).filter fun z => if e then
  decide (z ≠ 45 ∧ z ≠ 46 ∧ z ≠ 39) else decide (z ≠ 15 ∧ z ≠ 27 ∧ z ≠ 47)
def rows (e : Bool) (x : ℕ → A) (z : ℕ) :=
  x z - form e (I e x) (J e x) (T e x) (L e x) z
def Sol (e : Bool) (x : ℕ → A) := ∀ z ∈ dep e, rows e x z = 0
theorem dep_lt {z : ℕ} (h : z ∈ dep e) : z < 48 :=
  List.mem_range.mp (List.mem_filter.mp h).1
theorem dep_len (e : Bool) : (dep e).length = 45 := by cases e <;> decide
theorem get_map (f : A →+* B) (xs : List A) (n : ℕ) :
    f (xs[n]?.getD 0) = (xs.map f)[n]?.getD 0 := by
  rw [List.getElem?_map]; cases xs[n]? <;> simp
theorem map_seg (f : A →+* B) (a c l n h b d : A) (z : ℕ) :
    f (seg a c l n h b d z) = seg (f a) (f c) (f l) (f n) (f h) (f b) (f d) z := by
  rw [seg,map_mul,get_map,get_map]
  simp only [seg,fac,List.map_cons,List.map_nil,map_mul,map_one]
theorem map_form (f : A →+* B) (e : Bool) (i j k l : A) (z : ℕ) :
    f (form e i j k l z) = form e (f i) (f j) (f k) (f l) z := by
  cases e <;> simp [form,map_seg]
theorem map_rows (f : A →+* B) (e : Bool) (x : ℕ → A) (z : ℕ) :
    f (rows e x z) = rows e (fun i => f (x i)) z := by
  cases e <;> simp [rows,map_form,I,J,T,L]
theorem recover (x : ℕ → A) (i j k l : A)
    (hl : if e then (1-i*k)*l = k else l = 1)
    (h : ∀ z < 48, x z = form e i j k l z) :
    I e x = i ∧ J e x = j ∧ T e x = k ∧ L e x = l ∧ Sol e x := by
  have aux : I e x = i ∧ J e x = j ∧ T e x = k ∧ L e x = l := by
    cases e <;> norm_num [I,J,T,L,h 15 (by decide),h 27 (by decide),h 45 (by decide),
      h 46 (by decide),h 47 (by decide),h 38 (by decide),h 23 (by decide),h 39 (by decide),
      form,seg,fac] at hl ⊢
    · exact ⟨by ring,hl.symm⟩
    · exact hl
  obtain ⟨a,b,c,d⟩ := aux
  refine ⟨a,b,c,d,fun z hz => ?_⟩
  rw [rows,a,b,c,d,h z (dep_lt hz),sub_self]

theorem solve {x : ℕ → A} (h : Sol e x) :
    (∀ z < 48, x z = form e (I e x) (J e x) (T e x) (L e x) z) ∧
    (if e then (1-I e x*T e x)*L e x = T e x else L e x = 1) ∧
    W e (I e x) (T e x) * (if e then 1+L e x*I e x else 1) = 1 := by
  have he (z) (hz : z ∈ dep e) := sub_eq_zero.mp (h z hz)
  cases e
  · refine ⟨fun z hz => ?_,rfl,one_mul _⟩
    by_cases hd : z ∈ dep false
    · exact he z hd
    have hm := he 38 (by decide)
    simp [dep,hz] at hd
    rcases (show z = 15 ∨ z = 27 ∨ z = 47 by omega) with rfl|rfl|rfl <;>
      norm_num [I,J,T,L,form,seg,fac] at hm ⊢
    linear_combination -hm
  · have hm := he 23 (by decide)
    norm_num [I,J,T,L,form,seg,fac] at hm
    refine ⟨fun z hz => ?_,?_,?_⟩
    · by_cases hd : z ∈ dep true
      · exact he z hd
      simp [dep,hz] at hd
      rcases (show z = 45 ∨ z = 46 ∨ z = 39 by omega) with rfl|rfl|rfl <;>
        norm_num [I,J,T,L,form,seg,fac]
    · simp [I,T,L,← hm]
    · simp only [W,ite_true,I,T,L,← hm]
      linear_combination -hm

theorem unique {x y : ℕ → A} (hx : Sol e x) (hy : Sol e y)
    (hi : I e x = I e y) (hj : J e x = J e y) (ht : T e x = T e y) :
    ∀ z < 48, x z = y z := by
  obtain ⟨a,b,c⟩ := solve hx
  obtain ⟨d,f,_⟩ := solve hy
  have hl : L e x = L e y := by
    rw [hi,ht] at b c
    split at b <;> rename_i hh
    · rw [ite_eq_left hh] at f
      rw [W,ite_eq_left hh] at c
      exact (IsUnit.of_mul_eq_one _ c).mul_left_cancel (b.trans f.symm)
    · rw [ite_eq_right hh] at f
      exact b.trans f.symm
  intro z hz
  rw [a z hz,d z hz,hi,hj,ht,hl]

def vars (K : Type) [Field K] (z : ℕ) : Small K 48 := X (Ar.idx z)
theorem bounded {z : ℕ} (h : z < 48) : inc (vars K z) = X z := by
  simp [inc,vars,Ar.idx,min_eq_left (by omega : z ≤ 47)]
theorem inc_rows {z : ℕ} (h : z < 48) :
    inc (rows e (vars K) z) = rows e (X : ℕ → RingP K) z := by
  let f := (rename (Fin.val : Fin 48 → ℕ) (R := K)).toRingHom
  have hv (z) (hz : z < 48) : f (vars K z) = X z := bounded hz
  change f _ = _
  rw [map_rows]
  cases e <;> simp only [rows,I,J,T,L,ite_true,Bool.false_eq_true,ite_false,hv _ h,
    hv 15 (by decide),hv 27 (by decide),hv 47 (by decide),hv 38 (by decide),
    hv 23 (by decide),hv 39 (by decide),hv 45 (by decide),hv 46 (by decide)]

theorem width (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (e : Bool) :
    widthQ q s = 48 ∧ V e ∈ pivots q s ∧
    (∀ j, slot q ((V e).1,j) = off e+j) ∧ slot q (V e) = off e+3 := by
  have len : s.1.1.length = 12 := by simpa [aux12] using congrArg List.length ha
  refine ⟨(Ar.coordinates hc hd ha).1,?_,?_,?_⟩
  · rw [pivots,len,hd]; cases e <;> decide
  · cases e <;> simp [slot,hd,V,off]
  · cases e <;> simp [slot,hd,V,off]

theorem scale (x y t a c l n h b d D : F) (ha : a*x=1) (hc : c*y=1)
    (hl : l*D=t) (hn : n*D=(x-1)*y) (hh : h*t=1) (hb : b*t=x) (hd : d*t=y)
    (z : ℕ) :
    seg a c l n h b d z * (x*y*D*t) =
    ((aux12 x y t)[z/4]?.getD 0) * ((Ar.z4 x y t)[z%4]?.getD 0) := by
  have m : c*n*D=x-1 := by rw [mul_assoc,hn,mul_left_comm,hc,mul_one]
  have hlst : (fac a c l n).map (fun r => r*(x*y*D)) = aux12 x y t := by
    simp only [fac,aux12,List.map_cons,List.map_nil,List.cons.injEq]
    repeat' apply And.intro
    · calc
        _ = (a*x)*(c*y)*(l*D) := by ring
        _ = _ := by rw [ha,hc,hl]; ring
    · calc
        _ = (a*x)*(c*y)*(c*n*D) := by ring
        _ = _ := by rw [ha,hc,m]; ring
    · calc
        _ = (a*x)*(c*y)*(n*D) := by ring
        _ = _ := by rw [ha,hc,hn]; ring
    · calc
        _ = (a*x)*(y)*(l*D) := by ring
        _ = _ := by rw [ha,hl]; ring
    · calc
        _ = (a*x)*(y)*(c*n*D) := by ring
        _ = _ := by rw [ha,m]; ring
    · calc
        _ = (a*x)*(y)*(n*D) := by ring
        _ = _ := by rw [ha,hn]; ring
    · calc
        _ = (x)*(c*y)*(l*D) := by ring
        _ = _ := by rw [hc,hl]; ring
    · calc
        _ = (x)*(c*y)*(c*n*D) := by ring
        _ = _ := by rw [hc,m]; ring
    · calc
        _ = (x)*(c*y)*(n*D) := by ring
        _ = _ := by rw [hc,hn]; ring
    · calc
        _ = (x)*(y)*(l*D) := by ring
        _ = _ := by rw [hl]
    · calc
        _ = (x)*(y)*(c*n*D) := by ring
        _ = _ := by rw [m]
    · calc
        _ = (x)*(y)*(n*D) := by ring
        _ = _ := by rw [hn]
    · trivial
  have hz : [h,b,d,1].map (fun r => r*t) = Ar.z4 x y t := by simp [Ar.z4,hh,hb,hd]
  rw [seg,← hlst,← hz,List.getElem?_map,List.getElem?_map]
  cases (fac a c l n)[z/4]? <;> cases ([h,b,d,1] : List F)[z%4]? <;>
    simp only [Option.map_some,Option.map_none,Option.getD_some,Option.getD_none] <;> ring


def ab (e : Bool) (i k : A) := if e then i*k else i
theorem scaled (e : Bool) (i j k l : F)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hl : if e then (1-i*k)*l = k else l = 1) (x y t : F)
    (hx : ab e i k*x=1) (hy : ab e j k*y=1) (ht : i*j*k*t=1) (z : ℕ) :
    form e i j k l z * U0 e x y t =
      ((aux12 x y t)[z/4]?.getD 0) * ((Ar.z4 x y t)[z%4]?.getD 0) := by
  cases e <;> simp only [ab,U0,form,Bool.false_eq_true,ite_false,ite_true] at *
  · apply scale _ _ _ _ _ _ _ _ _ _ _ hx hy (one_mul _) _ ht
    · apply mul_left_cancel₀ hi
      linear_combination ht - hx
    · apply mul_left_cancel₀ hj
      linear_combination ht - hy
    · apply mul_left_cancel₀ (mul_ne_zero hi hj)
      linear_combination (1-i)*ht - (j*y)*hx - (1-i)*hy
  · apply scale _ _ _ _ _ _ _ _ _ _ _ hx hy _ (one_mul _) ht
    · apply mul_left_cancel₀ (mul_ne_zero hi hk)
      linear_combination ht - hx
    · apply mul_left_cancel₀ (mul_ne_zero hj hk)
      linear_combination ht - hy
    · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hi hj) hk) hk)
      linear_combination -k*ht + (l*j*k*y)*hx + (1-i*k)*l*hy + hl

theorem Uval (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (t : RingP K →+* F) (z : ℕ) (hz : z < 48) :
    U t α q s z = ((aux12 (t (X 0)) (t (X 1)) (t (X 2)))[z/4]?.getD 0) *
      ((Ar.z4 (t (X 0)) (t (X 1)) (t (X 2)))[z%4]?.getD 0) := by
  rw [U,atT,(Ar.coordinates hc hd ha).2.2.2 z hz,map_mul,get_map,get_map]
  simp only [aux12,Ar.z4,List.map_cons,List.map_nil,map_mul,map_sub,map_one]

theorem pivotval (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (t : RingP K →+* F) (e : Bool) :
    U t α q s (slot q (V e)) = U0 e (t (X 0)) (t (X 1)) (t (X 2)) := by
  rw [(width hc hd ha e).2.2.2,Uval hc hd ha t _ (by cases e <;> decide)]
  cases e <;> norm_num [off,aux12,Ar.z4,U0]

theorem tor_vals (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (kt : RingHom.ker τ = ideal α [torusEq q]) :
    τ (X 0) ≠ 0 ∧ τ (X 1) ≠ 0 ∧ τ (X 2) ≠ 0 ∧ τ (X 0)-1 ≠ 0 := by
  refine ⟨tor_nonzero hc kt 0 (by omega),tor_nonzero hc kt 1 (by omega),
    tor_nonzero hc kt 2 (by omega),?_⟩
  obtain ⟨G,g,j,t,_,_,_,_,_,hn,hD⟩ := Ar.ar_point K
  have tor : ideal α [torusEq q] ≤ RingHom.ker t := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [RingHom.mem_ker,torus_read hc,hd]
    exact hD
  intro h
  have h' : X 0 - 1 ∈ RingHom.ker τ := by rw [RingHom.mem_ker,map_sub,map_one,h]
  rw [kt] at h'
  have hh := RingHom.mem_ker.mp (tor h')
  rw [map_sub,map_one] at hh
  exact hn hh

theorem tor_param (e : Bool) (x y t : F) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0)
    (hn : x-1 ≠ 0) :
    U0 e x y t ≠ 0 ∧
    ∃ i j k l : F, i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧
    (if e then (1-i*k)*l = k else l = 1) ∧ ab e i k*x = 1 ∧ ab e j k*y = 1 ∧ i*j*k*t = 1 := by
  cases e <;> simp only [U0,ab,Bool.false_eq_true,ite_true,ite_false]
  · refine ⟨by simp [hx,hy,ht],x⁻¹,y⁻¹,x*y/t,1,inv_ne_zero hx,inv_ne_zero hy,div_ne_zero (mul_ne_zero hx hy) ht,
      rfl,inv_mul_cancel₀ hx,inv_mul_cancel₀ hy,?_⟩
    field_simp
  · refine ⟨by exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) (mul_ne_zero hn hy)) ht,
      y/t,x/t,t/(x*y),t/((x-1)*y),div_ne_zero hy ht,div_ne_zero hx ht,div_ne_zero ht (mul_ne_zero hx hy),?_,?_,?_,?_⟩ <;>
      field_simp

end R31Pivots63
end

/- Kernel -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


theorem normal (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (kt : RingHom.ker τ = ideal α [torusEq q]) (e : Bool) :
    U τ α q s (slot q (V e)) ≠ 0 ∧
    Sol e (fun z => U τ α q s z / U τ α q s (slot q (V e))) := by
  obtain ⟨hx,hy,ht,hn⟩ := tor_vals hc hd kt
  obtain ⟨hu,i,j,k,l,hi,hj,hk,hl,a,b,c⟩ := tor_param e _ _ _ hx hy ht hn
  rw [pivotval hc hd ha]
  refine ⟨hu,(recover _ i j k l hl ?_).2.2.2.2⟩
  intro z hz
  rw [div_eq_iff hu,Uval hc hd ha _ _ hz]
  exact (scaled e i j k l hi hj hk hl _ _ _ a b c z).symm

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
  let w : RingP K := W e (X 0) (X 2)
  have hi : i ≠ 0 := (map_ne_zero_iff u inj).mpr (X_ne_zero _)
  have hj : j ≠ 0 := (map_ne_zero_iff u inj).mpr (X_ne_zero _)
  have hk : k ≠ 0 := (map_ne_zero_iff u inj).mpr (X_ne_zero _)
  have hw : u w ≠ 0 := by
    rw [map_ne_zero_iff _ inj]
    intro h
    have hg := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:K))) h
    cases e <;> simp [w,W] at hg
  let l := if e then k * (u w)⁻¹ else 1
  have hl : if e then (1-i*k)*l = k else l = 1 := by
    cases e
    · rfl
    · change (1-i*k)*(k*(u w)⁻¹) = k
      rw [show 1-i*k = u w by simp [w,W,i,k],mul_left_comm,mul_inv_cancel₀ hw,mul_one]
  let x := (ab e i k)⁻¹
  let y := (ab e j k)⁻¹
  let t := (i*j*k)⁻¹
  have na : ab e i k ≠ 0 := by cases e <;> simp [ab,hi,hk]
  have nb : ab e j k ≠ 0 := by cases e <;> simp [ab,hj,hk]
  have nt : i*j*k ≠ 0 := mul_ne_zero (mul_ne_zero hi hj) hk
  have dx : x ≠ 0 := inv_ne_zero na
  have dy : y ≠ 0 := inv_ne_zero nb
  have dt : t ≠ 0 := inv_ne_zero nt
  have nu : U0 e x y t ≠ 0 := by
    have ax : ab e i k * x = 1 := mul_inv_cancel₀ na
    cases e
    · simp [U0,dx,dy,dt]
    · have nx : x-1 ≠ 0 := by
        intro h
        rw [sub_eq_zero.mp h,mul_one] at ax
        apply hw
        simp [w,W,show u (X 0)*u (X 2) = 1 from ax]
      simp [U0,dx,dy,dt,nx]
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
  let l' : RingP K := if e then X 2 * X 3 else 1
  let g := eval₂Hom C (form e (X 0) (X 1) (X 2) l')
  let f := (ins u 3 w).comp g
  have hf (c : K) : f (C c) = b (C c) := by simp [f,g,b]
  have hv := pivotval hc hd ha b e
  have hb : U b α q s (slot q (V e)) = U0 e x y t := by rw [hv];simp [b]
  obtain ⟨hm,hv',_,_⟩ := width hc hd ha e
  have hnorm (z) (hz : z < widthQ q s) : f (X z) * U b α q s (slot q (V e)) = U b α q s z := by
    rw [hm] at hz
    have hl' : ins u 3 w l' = l := by cases e <;> norm_num [l',l,ins_X,k]
    rw [hb,Uval hc hd ha _ _ hz,RingHom.comp_apply,show g (X z) = _ from eval₂Hom_X' _ _ _,
      map_form,hl']
    simp only [ins_X,show (0:ℕ) ≠ 3 by decide,show (1:ℕ) ≠ 3 by decide,show (2:ℕ) ≠ 3 by decide,
      ite_false]
    rw [show b (X 0) = x by simp [b],show b (X 1) = y by simp [b],show b (X 2) = t by simp [b]]
    exact scaled e i j k l hi hj hk hl x y t (mul_inv_cancel₀ na) (mul_inv_cancel₀ nb)
      (mul_inv_cancel₀ nt) z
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
  obtain ⟨hsol,hll,hww⟩ := solve hs
  let c := eval₂Hom (r.comp C) (fun z : ℕ => if z = 0 then I e a else if z = 1 then J e a else
      if z = 2 then T e a else if e then 1+L e a*I e a else 1)
  have ck : RingHom.ker (ins u 3 w) ≤ RingHom.ker c := by
    apply inverse_kernel u 3 w hw
    · intro z hz
      rw [RingHom.mem_ker,map_eq_zero_iff _ inj] at hz
      rw [hz];exact zero_mem _
    rw [RingHom.mem_ker,map_sub,map_mul,map_one,sub_eq_zero]
    cases e
    · simp [w,c,W]
    · simpa [w,c,W,a] using hww
  have cg (z) (hz : z < widthQ q s) : (c.comp g) (X z) = r (X z) := by
    have he : c l' = L e a := by
      cases e
      · simp [l',L]
      · change c (X 2 * X 3) = L true a
        have hm : (1-I true a*T true a)*L true a = T true a := hll
        have hw' : (1-I true a*T true a)*(1+L true a*I true a) = 1 := hww
        rw [map_mul,show c (X 2) = T true a by simp [c],
          show c (X 3) = 1 + L true a * I true a by simp [c],← hm]
        linear_combination L true a * hw'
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
    (cl : Closure α q s) (e : Bool) (r : RingP K →+* A) :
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

end R31Pivots63
end


/- Open -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


inductive Mode where | plain | last | middle
open Mode
variable {m : Mode}
def G (e : Bool) (p i j k : A) :=
  if e then k+p*(1-i*k)*(1+j*k) else 1+k*p*(1-i)*(1+j)
def Gi (e : Bool) (p _i j k : A) :=
  if e then -p*k*(1+j*k) else -k*p*(1+j)
def Gj (e : Bool) (p i _j k : A) :=
  if e then p*(1-i*k)*k else k*p*(1-i)
def Gk (e : Bool) (p i j k : A) :=
  if e then 1-p*i*(1+j*k)+p*(1-i*k)*j else p*(1-i)*(1+j)
def mid (m : Mode) (j g : A) := match m with | middle => g | _ => j
def lst (m : Mode) (k g : A) := match m with | last => g | _ => k
def E (e : Bool) (m : Mode) (p i j k : A) := i * mid m j (G e p i j k) * lst m k (G e p i j k)
def M (e : Bool) (m : Mode) (p i j k : A) := match m with
  | plain => 1
  | last => Gk e p i j k
  | middle => Gj e p i j k
def D (e : Bool) (m : Mode) (p i j k : A) := match m with
  | plain => G e p i j k
  | last => k*Gk e p i j k
  | middle => j*Gj e p i j k
theorem choose_open [IsDomain A] (e : Bool) (p i j k : A) (hp : p ≠ 0)
    (hw : W e i k ≠ 0) : ∃ m, D e m p i j k ≠ 0 := by
  by_cases hg : G e p i j k = 0
  · cases e
    · refine ⟨last,?_⟩
      change k * (p*(1-i)*(1+j)) ≠ 0
      change 1+k*p*(1-i)*(1+j) = 0 at hg
      intro h
      apply one_ne_zero (α := A)
      linear_combination hg - h
    · change k+p*(1-i*k)*(1+j*k) = 0 at hg
      have hk : k ≠ 0 := by intro h; rw [h] at hg; simp [hp] at hg
      by_cases hj : j = 0
      · subst j
        refine ⟨last,mul_ne_zero hk ?_⟩
        change 1-p*i*(1+0*k)+p*(1-i*k)*0 ≠ 0
        intro h
        apply hp
        linear_combination hg - k*h
      exact ⟨middle,mul_ne_zero hj (mul_ne_zero (mul_ne_zero hp hw) hk)⟩
  exact ⟨plain,hg⟩

theorem map_D (f : A →+* B) (e : Bool) (m : Mode) (p i j k : A) :
    f (D e m p i j k) = D e m (f p) (f i) (f j) (f k) := by
  cases e <;> cases m <;> simp [D,G,Gk,Gj]
theorem map_E (f : A →+* B) (e : Bool) (m : Mode) (p i j k : A) :
    f (E e m p i j k) = E e m (f p) (f i) (f j) (f k) := by
  cases e <;> cases m <;> simp [E,G,mid,lst]
def Y (e : Bool) (j k : A) := if e then j else j*k
theorem columns {x : ℕ → A} (h : Sol e x) :
    let i := I e x
    let j := J e x
    let k := T e x
    x (off e+0) = i*j*k ∧ x (off e+1) = Y e j k ∧ x (off e+2) = Y e i k ∧
    x (off e+3) = 1 := by
  intro i j k
  have he := (solve h).1
  change x (off e+0) = _ ∧ x (off e+1) = _ ∧ x (off e+2) = _ ∧ x (off e+3) = _
  rw [he _ (by cases e <;> decide),he (off e+1) (by cases e <;> decide),
      he (off e+2) (by cases e <;> decide),he (off e+3) (by cases e <;> decide)]
  cases e <;> norm_num [off,form,seg,fac,Y,i,j,k]
def Bnd (e : Bool) (p i j k : A) :=
  contact8 p (i*j*k) (Y e j k) (Y e i k) 1
theorem bnd (e : Bool) (p i j k : A) :
    Bnd e p i j k = i^5*j^5*k^(if e then 3 else 6)*G e p i j k := by
  cases e <;> norm_num [Bnd,contact8,Y,G] <;> ring
theorem divides (e : Bool) (m : Mode) (p i j k : A) (u : A)
    (hu : D e m p i j k*u = 1) :
    E e m p i j k ∣ Bnd e p i j k ∧ Bnd e p i j k ∣ E e m p i j k ^ 6 := by
  let g := G e p i j k
  have hb : Bnd e p i j k ∣ (i*j*k*g)^6 := by
    rw [bnd]
    refine ⟨i*j*k^(if e then 3 else 0)*g^5,?_⟩
    cases e <;> norm_num [g] <;> ring
  have hD : i*j*k*g ∣ E e m p i j k := by
    refine ⟨M e m p i j k * u,?_⟩
    calc
      _ = E e m p i j k * (D e m p i j k*u) := by rw [hu,mul_one]
      _ = _ := by cases m <;> simp only [M,E,lst,mid,D,g] <;> ring
  refine ⟨?_,hb.trans (pow_dvd_pow_of_dvd hD 6)⟩
  rw [bnd]
  have hh : E e m p i j k ∣ i*j*k*G e p i j k := by
    cases m
    · exact ⟨_,rfl⟩
    · exact ⟨k,by simp only [E,lst,mid];ring⟩
    · exact ⟨j,by simp only [E,lst,mid];ring⟩
  exact hh.trans ⟨i^4*j^4*k^(if e then 2 else 5),by cases e <;> norm_num <;> ring⟩

end R31Pivots63
end


/- Diff -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


open Mode R31Model59 TrivSqZeroExt Matrix
variable {m : Mode} {p : K} {l : Site}
def siteP (e : Bool) (m : Mode) (p : A) (x : ℕ → A) := D e m p (I e x) (J e x) (T e x)
def pars (e : Bool) (m : Mode) (p : A) (x : ℕ → A) :=
  let i := I e x
  let j := J e x
  let k := T e x
  let g := G e p i j k
  [i,mid m j g,lst m k g]
structure Cut (α : K) (e : Bool) (m : Mode) (p : K) (l : Site) : Prop where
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
theorem map_pars (f : A →+* B) (e : Bool) (m : Mode) (p : A) (x : ℕ → A) :
    (pars e m p x).map f = pars e m (f p) (fun z => f (x z)) := by
  cases e <;> cases m <;> simp [pars,I,J,T,mid,lst,G]
theorem map_site (f : A →+* B) (e : Bool) (m : Mode) (p : A) (x : ℕ → A) :
    f (siteP e m p x) = siteP e m (f p) (fun z => f (x z)) := by
  cases e <;> simp [siteP,map_D,I,J,T]
theorem map_T (f : A →+* B) (e : Bool) (x : ℕ → A) :
    f (T e x) = T e (fun z => f (x z)) := by cases e <;> simp [T]
theorem map_I (f : A →+* B) (e : Bool) (x : ℕ → A) :
    f (I e x) = I e (fun z => f (x z)) := by cases e <;> rfl
theorem map_J (f : A →+* B) (e : Bool) (x : ℕ → A) :
    f (J e x) = J e (fun z => f (x z)) := by cases e <;> rfl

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
def Pmat (e : Bool) (m : Mode) (p i j k : A) : Mat A :=
  match m with
  | plain => 1
  | last => !![1,0,0;0,1,0;Gi e p i j k,Gj e p i j k,Gk e p i j k]
  | middle => !![1,0,0;Gi e p i j k,Gj e p i j k,Gk e p i j k;0,0,1]
theorem Pdet (e : Bool) (m : Mode) (p i j k : A) :
    (Pmat e m p i j k).det = M e m p i j k := by
  cases m <;> simp [Pmat,M,Matrix.det_fin_three]
def vel (e : Bool) (w : ℕ → DualNumber A) : Fin 3 → A :=
  ![(I e w).snd,(J e w).snd,(T e w).snd]
theorem fstIJT (e : Bool) (x y : ℕ → A) :
    (I e (tangent x y)).fst = I e x ∧ (J e (tangent x y)).fst = J e x ∧
      (T e (tangent x y)).fst = T e x := by cases e <;> simp [I,J,T]
theorem par_diff (e : Bool) (m : Mode) (p : A) (x y : ℕ → A) :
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
    cases e <;> simp [G,Gi,Gj,Gk,w,snd_mul,hi,hj,hk] <;> ring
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
  have hM : M e m (algebraMap K A p) (I e x) (J e x) (T e x) ≠ 0 := by
    cases m
    · exact one_ne_zero
    · exact right_ne_zero_of_mul hd
    · exact right_ne_zero_of_mul hd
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
  have hsol := unique hy h0
  obtain ⟨a,b,c⟩ := fstIJT e x y
  obtain ⟨d,f,g⟩ := fstIJT e x (fun _ => 0)
  have ht0 : (T e (tangent x (fun _ => 0))).snd = 0 := by
    cases e <;> simp [T,snd_mul]
  have hv' := hsol (TrivSqZeroExt.ext (a.trans d.symm) (by
      cases e <;> simpa [vel,I] using congrFun hv 0))
    (TrivSqZeroExt.ext (b.trans f.symm) (by cases e <;> simpa [vel,J] using congrFun hv 1))
    (TrivSqZeroExt.ext (c.trans g.symm) (by rw [ht0];exact congrFun hv 2)) z hz
  exact hn (by simpa using congrArg TrivSqZeroExt.snd hv')

end R31Pivots63
end


/- Det -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


open Mode R31Model59 TrivSqZeroExt Matrix
variable {m : Mode} {p : K} {l : Site}
def Log (e : Bool) (i j k : A) : Mat A :=
  if e then !![-j^2*k,0,-i*j^2;0,-i^2*k,-i^2*j;-j*k,-i*k,-i*j]
  else !![-j^2*k^2,0,0;0,-i^2*k^2,0;-j*k,-i*k,-i*j]
def eps (e : Bool) : A := if e then 1 else -1
theorem log_det (e : Bool) (i j k : A) :
    (Log e i j k).det = eps e * i^3*j^3*k^(if e then 2 else 4) := by
  cases e <;> norm_num [Log,eps,Matrix.det_fin_three] <;> ring
theorem log_diff (x y : ℕ → A) (h : Sol e (tangent x y)) (a : Fin 3) :
    x (off e + 0) * y (off e + (a.val+1)) - x (off e + (a.val+1)) * y (off e + 0) =
    (Log e (I e x) (J e x) (T e x) *ᵥ vel e (tangent x y)) a := by
  obtain ⟨u,v,w,z⟩ := columns h
  obtain ⟨hi,hj,hk⟩ := fstIJT e x y
  have H (r : ℕ) (d : DualNumber A) (h : tangent x y r = d) :
      x r = d.fst ∧ y r = d.snd := ⟨by simpa using congrArg TrivSqZeroExt.fst h,
        by simpa using congrArg TrivSqZeroExt.snd h⟩
  obtain ⟨u1,u2⟩ := H _ _ u
  obtain ⟨v1,v2⟩ := H _ _ v
  obtain ⟨w1,w2⟩ := H _ _ w
  obtain ⟨z1,z2⟩ := H _ _ z
  fin_cases a
  · change x _ * y (off e + 1) - x (off e + 1) * y _ = _
    rw [u1,u2,v1,v2]
    cases e <;> simp [Log,Y,snd_mul,hi,hj,hk,Matrix.mulVec,dotProduct,vel,Fin.sum_univ_succ] <;> ring
  · change x _ * y (off e + 2) - x (off e + 2) * y _ = _
    rw [u1,u2,w1,w2]
    cases e <;> simp [Log,Y,snd_mul,hi,hj,hk,Matrix.mulVec,dotProduct,vel,Fin.sum_univ_succ] <;> ring
  · change x _ * y (off e + 3) - x (off e + 3) * y _ = _
    rw [u1,u2,z1,z2]
    cases e <;> simp [Log,snd_mul,hi,hj,hk,Matrix.mulVec,dotProduct,vel,Fin.sum_univ_succ] <;> ring

abbrev ix := Fin 48
def bt (i : Fin 3) : ix := ⟨45+i.val,by omega⟩
theorem bottom (B : Ar.Sq F) (h : ∀ i : ix, i.val < 45 → ∀ j, B i j = (1 : Ar.Sq F) i j) :
    B.det = (B.submatrix bt bt).det := by
  let r : (Fin 45 ⊕ Fin 3) ≃ ix := finSumFinEquiv
  let a := fun i : Fin 45 => r (.inl i)
  have ha (i : Fin 45) : (a i).val < 45 := i.isLt
  have H : B.submatrix r r = Matrix.fromBlocks (1 : Matrix (Fin 45) (Fin 45) F)
      (0 : Matrix (Fin 45) (Fin 3) F) (B.submatrix bt a) (B.submatrix bt bt) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        rw [submatrix_apply,h _ (ha i)]
        simp [Matrix.one_apply,a]
      | inr j =>
        rw [submatrix_apply,h _ (ha i)]
        simp [a]
    | inr i => cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self r B,H,Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one,one_mul]

section
variable [Algebra K F]
def vector (B : Ar.Sq F) (a : Fin 3) (z : ℕ) : F :=
  if h : z < 48 then B ⟨z,h⟩ (bt a) else 0
theorem act (x : ℕ → F) (rs : List Polys) (i : ix) (p : Poly)
    (h : rs[i.val]? = some (jac 48 p)) (B : Ar.Sq F) (a : Fin 3) :
    (Ar.full α x rs * B) i (bt a) = (ev α (tangent x (vector B a)) p).snd := by
  rw [differential α x _ (m := 48) (fun j hj => by simp [vector,Nat.not_lt.mpr hj]),mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [Ar.full,h,R31Model59.row,jac,getP,j.isLt,vector]

theorem actLog (hc : Isolates (fieldQ q) (σ α)) (x : ℕ → F)
    (rs : List Polys) (i : ix) (b d : ℕ)
    (h : rs[i.val]? = some (logRow (fieldQ q) 48 (atom b) (atom d)))
    (B : Ar.Sq F) (a : Fin 3) :
    (Ar.full α x rs * B) i (bt a) = x b * vector B a d - x d * vector B a b := by
  rw [mul_apply]
  simp only [Ar.full,Matrix.of_apply,h,Option.getD_some,R31Model59.row,getP,logRow,
    List.getElem?_map,List.getElem?_range,Fin.is_lt,Option.map_some,ev_sub,ev_mul hc,
    Ar.dir_atom,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  have aux (z : ℕ) : (∑ j : ix, (Ar.dir z j : F) * B j (bt a)) = vector B a z := by
    by_cases hz : z < 48
    · have eq (j : ix) : z = j.val ↔ (⟨z,hz⟩ : ix) = j := ⟨fun t => Fin.ext t,fun t => congrArg Fin.val t⟩
      simp [Ar.dir,eq,vector,hz]
    · simp [Ar.dir,vector,hz,show ∀ j : ix, z ≠ j.val from fun j => by omega]
  rw [aux,aux]
  simp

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

end R31Pivots63
end


/- Frame -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


open Mode R31Model59
variable {m : Mode} {p : K} {l : Site}
theorem makeCut [NumberField K] (hi : InputData σ α q) (e : Bool) (m : Mode) (p : K) :
    ∃ l, Cut α e m p l := by
  let f := (rename (Fin.val : Fin 48 → ℕ) (R := K)).toRingHom
  let x : ℕ → RingP K := fun z => f (vars K z)
  have hx (z) (hz : z < 48) : x z = X z := bounded hz
  have h : I e x = I e X ∧ J e x = J e X ∧ T e x = T e X := by
    cases e <;> simp [I,J,T,hx 15 (by decide),hx 27 (by decide),hx 45 (by decide),
      hx 46 (by decide),hx 23 (by decide),hx 39 (by decide),hx 47 (by decide),hx 38 (by decide)]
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
    ideal α l.1.2 = ideal α (baseI q s (V e)) := by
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
  have aux (Q : Ideal (RingP K)) :
      ideal α l.1.2 ≤ Q ↔ ideal α (baseI q s (V e)) ≤ Q := by
    have hq : RingHom.ker (Ideal.Quotient.mk Q) = Q := by
      ext;rw [RingHom.mem_ker,Ideal.Quotient.eq_zero_iff_mem]
    conv_lhs => rhs; rw [← hq]
    conv_rhs => rhs; rw [← hq]
    rw [hc,equations hi hd ha cl]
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
    (equations hi hd ha cl e π).mp fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (sub h)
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
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (sub (hI ▸ gen α hw'))
  · intro w hw'
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (cons_ideal _ _ _ _).mpr ⟨0,_,hI.symm ▸ gen α hw',by simp⟩
  · intro Q hQ hsub
    refine ⟨_,List.mem_cons_self,?_⟩
    let A := RingP K ⧸ Q
    let f := Ideal.Quotient.mkₐ K Q
    let x := fun i : ℕ => f (X i)
    have hf : aeval x = f := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
    have hs : Sol e x := (equations hi hd ha cl e f.toRingHom).mp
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

end R31Pivots63
end


/- Local -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


open Mode R31Model59
variable {m : Mode} {p : K} {l : Site} {r : RingP K →+* F}
def extK (e : Bool) (k : A) := if e then k else 1
def delta (e : Bool) (i j k u : A) := (eps e : A)*(i*j*k*extK e k)*u
theorem cleared (e : Bool) (m : Mode) (p i j k u n b : F)
    (hu : D e m p i j k * u = 1)
    (h : M e m p i j k*n = (Log e i j k).det*b) :
    E e m p i j k * n * (i*j*k)^4 =
      b*(i*j*k)^2*Bnd e p i j k * delta e i j k u := by
  have nd : D e m p i j k ≠ 0 := left_ne_zero_of_mul (hu.symm ▸ one_ne_zero)
  have nm : M e m p i j k ≠ 0 := by
    cases m
    · exact one_ne_zero
    · exact right_ne_zero_of_mul nd
    · exact right_ne_zero_of_mul nd
  apply mul_left_cancel₀ nm
  apply mul_right_cancel₀ nd
  calc
    _ = E e m p i j k * ((Log e i j k).det*b) * (i*j*k)^4 * D e m p i j k := by rw [← h];ring
    _ = M e m p i j k * (b*(i*j*k)^2*Bnd e p i j k * ((eps e : F)*(i*j*k*extK e k))) := by
      rw [log_det,bnd]
      cases e <;> cases m <;> norm_num [M,D,E,mid,lst,eps,extK] <;> ring
    _ = _ := by
      unfold delta
      linear_combination -(M e m p i j k * (b*(i*j*k)^2*Bnd e p i j k * ((eps e : F)*(i*j*k*extK e k)))) * hu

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
  have hy : r (readP α (y0 q (V e))) = I e x*J e x*T e x := by
    rw [y0,read_atom,hz]
    exact (columns hs).1
  have hb : r (readP α (denom q s (V e) l)) = r (readP α (frameJ q s l)) *
      (I e x*J e x*T e x)^2 * Bnd e (r (C p)) (I e x) (J e x) (T e x) := by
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

theorem point_values (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (kt : RingHom.ker τ = ideal α [torusEq q]) (pt : Point τ r α q s (V e)) :
    let x := fun z => r (X z)
    let i := I e x
    let j := J e x
    let k := T e x
    i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ ab e i k*τ (X 0) = 1 ∧ ab e j k*τ (X 1) = 1 ∧
      i*j*k*τ (X 2) = 1 := by
  obtain ⟨a,b,c,d⟩ := tor_vals hc hd kt
  obtain ⟨_,i,j,k,l,hi,hj,hk,hl,hx,hy,ht⟩ := tor_param e _ _ _ a b c d
  have hv (z) (hz : z < 48) : r (X z) = form e i j k l z := by
    apply mul_right_cancel₀ pt.hu
    rw [pt.norm z ((width hc hd ha e).1.symm ▸ hz),pivotval hc hd ha,Uval hc hd ha _ z hz]
    exact (scaled e i j k l hi hj hk hl _ _ _ hx hy ht z).symm
  obtain ⟨u,v,w,_⟩ := recover (fun z => r (X z)) i j k l hl hv
  dsimp only
  rw [u,v,w]
  exact ⟨hi,hj,hk,hx,hy,ht⟩

theorem products (e : Bool) (i j k p x y t : F)
    (hx : ab e i k*x = 1) (hy : ab e j k*y = 1) (ht : i*j*k*t = 1) :
    i*j*k*extK e k*(p*(x-1)*(1+y)+t) = G e p i j k ∧
      i*j*k*extK e k*(p*(x-1)*y) = p*(if e then W e i k else (1-i)*k) := by
  cases e <;> simp only [ab,W,G,extK,ite_true,Bool.false_eq_true,ite_false] at *
  · constructor
    · linear_combination ht + j*k*p*(1+y)*hx + k*p*(1-i)*hy
    · linear_combination j*k*p*y*hx + k*p*(1-i)*hy
  · constructor
    · linear_combination k*ht + j*k*p*(1+y)*hx + p*(1-i*k)*hy
    · linear_combination j*k*p*y*hx + p*(1-i*k)*hy

theorem regular (hd : dimQ q = 3) (pt : Point τ r α q s (V e))
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (hx : ab e (I e (fun z => r (X z))) (T e (fun z => r (X z))) * τ (X 0) = 1)
    (hy : ab e (J e (fun z => r (X z))) (T e (fun z => r (X z))) * τ (X 1) = 1)
    (ht : I e (fun z => r (X z)) * J e (fun z => r (X z)) * T e (fun z => r (X z)) * τ (X 2) = 1) :
    let x := fun z => r (X z)
    ∀ a ∈ basics q, delta e (I e x) (J e x) (T e x) (r (X 48))*atT τ α a ∈ reg r 49 := by
  intro x a ha
  let R := reg r 49
  have hv (n) (h : n < 49) : x n ∈ R := in_reg r h
  have hijk : I e x ∈ R ∧ J e x ∈ R ∧ T e x ∈ R := by
    cases e
    · exact ⟨hv 15 (by decide),hv 27 (by decide),R.add_mem (hv 47 (by decide)) (hv 38 (by decide))⟩
    · exact ⟨hv 46 (by decide),hv 45 (by decide),
        R.mul_mem (R.sub_mem R.one_mem (hv 23 (by decide))) (hv 39 (by decide))⟩
  obtain ⟨a1,b1,c1⟩ := hijk
  have hu : (eps e : F) * r (X 48) ∈ R := R.mul_mem
    (by cases e;exact R.neg_mem R.one_mem;exact R.one_mem) (hv 48 (by decide))
  have hp : τ (C p) ∈ R := by rw [← pt.co];exact Ar.c_reg r p _
  have hw : W e (I e x) (T e x) ∈ R := by
    cases e;exact R.one_mem;exact R.sub_mem R.one_mem (R.mul_mem a1 c1)
  rw [delta,mul_right_comm _ (I e x*J e x*T e x*extK e (T e x)),mul_assoc]
  apply R.mul_mem hu
  obtain ⟨g,b⟩ := products e _ _ _ (τ (C p)) _ _ _ hx hy ht
  simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at ha
  unfold atT
  rcases ha with rfl|rfl|rfl
  · rw [hg,map_add,map_mul,map_mul,map_sub,map_one,map_add,map_one,g]
    cases e
    · exact R.add_mem R.one_mem (R.mul_mem (R.mul_mem (R.mul_mem c1 hp) (R.sub_mem R.one_mem a1))
        (R.add_mem R.one_mem b1))
    · exact R.add_mem c1 (R.mul_mem (R.mul_mem hp hw) (R.add_mem R.one_mem (R.mul_mem b1 c1)))
  · rw [shiftP,hd,read_atom,mul_right_comm _ (extK _ _),ht,one_mul]
    cases e;exact R.one_mem;exact c1
  · rw [hj,map_mul,map_mul,map_sub,map_one,b]
    exact R.mul_mem hp (by cases e;exact R.mul_mem (R.sub_mem R.one_mem a1) c1;exact hw)

end R31Pivots63
end


/- Cover -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


variable {m : Mode} {p : K} {l : Site} {r : RingP K →+* F}
def Made (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (p : K)
    (i : Patch F) : Prop :=
  ∃ (e : Bool) (m : Mode) (l : Site), Cut α e m p l ∧
    (readP α (reducedP q l))^6 ∈ ideal α (boundary q (V e) :: siteI q s (V e) l) ∧
    ∃ a : LocalFrame τ α q s (V e) l i,
      RingHom.ker a.ρ = ideal α (both q s (V e) l) ∧
      i.d = degreeP (padAt (slot q (V e)) l.1.1)+1 ∧
      i.h = i.u * atT τ α (substP (fieldQ q) (embedP q s) (padAt (slot q (V e)) l.1.1))

theorem on_open [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (kt : RingHom.ker τ = ideal α [torusEq q])
    (av : Ar.available τ α q s (V e)) (cut : Cut α e m p l)
    (Q : Ideal (RingP K)) (hQ : Q.IsPrime) (hsub : ideal α (baseI q s (V e)) ≤ Q)
    (hn : readP α l.1.1 ∉ Q) :
    ∃ i, Made τ α q s p i ∧ Nonempty (LocalFrame τ α q s (V e) l i) := by
  obtain ⟨hw,hv,_⟩ := width hi.isolated hd ha e
  obtain ⟨hf,h6⟩ := cut.frame hi hd ha cl hl hg
  rcases av with h | ⟨r,a,_,pick⟩
  · exact (hQ.ne_top ((Ideal.eq_top_iff_one _).mpr (hsub h))).elim
  have fit := hf.ambient _ List.mem_cons_self
  have nd : r (readP α l.1.1) ≠ 0 := by
    intro hz
    obtain ⟨b,hb⟩ := on_width (α := α) fit
    apply hn
    rw [← hb]
    exact hsub ((saturated hi kt cl hv a.hu a.co a.norm).2 b (show r (inc b) = 0 by rw [hb,hz]))
  obtain ⟨ρ,pt,ker,_,inv⟩ := pick l fit nd
  rw [hw] at inv
  have nρ : ρ (X 48) ≠ 0 := left_ne_zero_of_mul (inv.symm ▸ one_ne_zero)
  have ns : ρ (readP α l.1.1) ≠ 0 := right_ne_zero_of_mul (inv.symm ▸ one_ne_zero)
  let x := fun z => ρ (X z)
  have hs : Sol e x := (equations hi hd ha cl e ρ).mp (saturated hi kt cl hv pt.hu pt.co pt.norm).1
  obtain ⟨a1,b1,c1,ax,ay,at'⟩ := point_values hi.isolated hd ha kt pt
  let δ := delta e (I e x) (J e x) (T e x) (ρ (X 48))
  have nδ : δ ≠ 0 := mul_ne_zero (mul_ne_zero (by cases e;exact neg_ne_zero.mpr one_ne_zero;exact one_ne_zero)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero a1 b1) c1) (by cases e;exact one_ne_zero;exact c1))) nρ
  let u := U τ α q s (slot q (V e))
  let d := degreeP (padAt (slot q (V e)) l.1.1)+1
  let i : Patch F := ⟨reg ρ 49,u,δ,ρ (readP α l.1.1)*u^d,d,pt.hu,nδ,
    mul_ne_zero ns (pow_ne_zero _ pt.hu)⟩
  let li : LocalFrame τ α q s (V e) l i := by
    refine ⟨ρ,pt,ker.le,hf,rfl,by rw [hw],?_,cut.jac hi.isolated hd ha hl hg hs inv,
      regular hd pt hg hj ax ay at'⟩
    exact mul_div_cancel_right₀ _ (pow_ne_zero d pt.hu)
  refine ⟨i,⟨e,m,l,cut,h6,li,ker,rfl,?_⟩,⟨li⟩⟩
  have hb := at_slot hv
  rw [embed_len] at hb
  have hone : ρ (X (slot q (V e))) = 1 := mul_right_cancel₀ pt.hu
    ((pt.norm _ hb).trans (one_mul _).symm)
  obtain ⟨hfit,hh⟩ := pad_shape hb fit
  change ρ (readP α l.1.1) * u ^ (degreeP _ + 1) = u * τ _
  rw [homogeneous_subst hi.isolated pt.co pt.norm hfit hh,pad_value ρ hone,pow_succ]
  unfold u
  ring

theorem covers [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1) (hp : p ≠ 0)
    (kt : RingHom.ker τ = ideal α [torusEq q])
    (av : Ar.available τ α q s (V e)) :
    Covers τ α q s (Made τ α q s p) (V e) := by
  intro Q hQ hsub
  let f := Ideal.Quotient.mk Q
  let x := fun i : ℕ => f (X i)
  have hs : Sol e x := (equations hi hd ha cl e f).mp fun _ h =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hsub h)
  have hw := (solve hs).2.2
  have hp' : f (C p) ≠ 0 := (map_ne_zero_iff (f.comp C) (f.comp C).injective).mpr hp
  obtain ⟨m,hm⟩ := choose_open e (f (C p)) (I e x) (J e x) (T e x) hp'
    (left_ne_zero_of_mul (hw.symm ▸ one_ne_zero))
  obtain ⟨l,cut⟩ := makeCut hi e m p
  have hn : readP α l.1.1 ∉ Q := by
    intro hz
    have hh : f (readP α l.1.1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [cut.site,map_site] at hh
    exact hm hh
  exact ⟨l,on_open hi hd ha cl hl hg hj kt av cut Q hQ hsub hn,hn⟩

def Two (v : Pivot) := v = V false ∨ v = V true
theorem selected (f : Solver) : Goal Two f := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  let q := movingQ 1
  have hi : InputData r.σ r.α q := r.input
  obtain ⟨hd,_,hl,hg,hj,_,_,hH,_⟩ := observed_moving f
  obtain ⟨F,k,t,ht,_,_,_,h⟩ := Ar.observed_local f
  refine ⟨F,k,t,ht,?_⟩
  intro w fit he a cl s
  have av := (h w fit he a cl).1
  refine ⟨av,Made t r.α q s (Moving.P : r.K),?_⟩
  intro v hv htwo
  rcases htwo with rfl|rfl <;>
    exact covers hi hd (he.trans hH) cl hl hg hj (Nat.cast_ne_zero.mpr Moving.pos.ne') ht (av _ hv)

end R31Pivots63
end


/- Inc -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


namespace Inc
structure Address where
  a : Fin 2
  b : Fin 2
  c : Fin 3
  d : Fin 4
def pos (w : Address) := (w.a.val*6+w.b.val*3+w.c.val)*4+w.d.val
theorem lt (w : Address) : pos w < 48 := by unfold pos;omega
def corner (w : Address) (x : Address → A) :=
  let a := x {w with a := 0}
  let b := x {w with a := 1}
  let c := x {w with b := 0}
  let d := x {w with b := 1}
  let l := x {w with c := 0}
  let m := x {w with c := 1}
  let n := x {w with c := 2}
  let h := x {w with d := 0}
  let i := x {w with d := 1}
  let j := x {w with d := 2}
  let k := x {w with d := 3}
  [b*h-a*i,d*h-c*j,d*m-c*n,l*(i-h)-m*k,l*(b-a)*j-a*n*k]
def prod (w v : Address) (x : Address → A) :=
  x {w with a := v.a} * x {w with b := v.b} * x {w with c := v.c} * x {w with d := v.d}
def X2 (x : A) (a : Fin 2) : A := if a = 0 then 1 else x
def D3 (x y t : A) (c : Fin 3) : A := if c = 0 then t else if c = 1 then x-1 else (x-1)*y
def Z4 (x y t : A) (d : Fin 4) : A :=
  if d = 0 then 1 else if d = 1 then x else if d = 2 then y else t
def col (x y t : A) (w : Address) :=
  X2 x w.a * X2 y w.b * D3 x y t w.c * Z4 x y t w.d
theorem colval (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (t : RingP K →+* F) (w : Address) :
    U t α q s (pos w) = col (t (X 0)) (t (X 1)) (t (X 2)) w := by
  rw [Uval hc hd ha _ _ (lt w)]
  obtain ⟨a,b,c,d⟩ := w
  have hl (x y t : F) : (aux12 x y t)[a.val*6+b.val*3+c.val]?.getD 0 =
      X2 x a * X2 y b * D3 x y t c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [aux12,X2,D3]
  have hr (x y t : F) : (Ar.z4 x y t)[d.val]?.getD 0 = Z4 x y t d := by
    fin_cases d <;> norm_num [Ar.z4,Z4]
  unfold pos
  simp only [show ((a.val*6+b.val*3+c.val)*4+d.val)/4 = a.val*6+b.val*3+c.val by omega,
    show ((a.val*6+b.val*3+c.val)*4+d.val)%4 = d.val by omega,hl,hr,col]

theorem corner_scale (w : Address) (z : Address → F) (x y t a b c d : F)
    (ha : ∀ i, z {w with a := i} = a * X2 x i)
    (hb : ∀ i, z {w with b := i} = b * X2 y i)
    (hc : ∀ i, z {w with c := i} = c * D3 x y t i)
    (hd : ∀ i, z {w with d := i} = d * Z4 x y t i) :
    corner w z = [0,0,0,0,0] := by
  simp only [corner,ha,hb,hc,hd,List.cons.injEq]
  norm_num [X2,D3,Z4]
  repeat' apply And.intro
  all_goals ring

theorem on_torus (x y t : F) (w : Address) (hn : col x y t w ≠ 0) :
    let z := fun v => col x y t v / col x y t w
    z w = 1 ∧ (∀ v, z v = prod w v z) ∧ corner w z = [0,0,0,0,0] := by
  intro z
  refine ⟨div_self hn,fun v => ?_,?_⟩
  · calc
      _ = z v * (col x y t w * (col x y t w)⁻¹)^3 := by rw [mul_inv_cancel₀ hn,one_pow,mul_one]
      _ = _ := by simp only [prod,z,col,div_eq_mul_inv];ring
  · apply corner_scale w z x y t
      (X2 y w.b * D3 x y t w.c * Z4 x y t w.d / col x y t w)
      (X2 x w.a * D3 x y t w.c * Z4 x y t w.d / col x y t w)
      (X2 x w.a * X2 y w.b * Z4 x y t w.d / col x y t w)
      (X2 x w.a * X2 y w.b * D3 x y t w.c / col x y t w)
    all_goals intro i; simp only [z,col,div_eq_mul_inv]; ring

theorem every [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (hv : v ∈ pivots q s)
    (r : RingP K →+* A) (hr : ideal α (baseI q s v) ≤ RingHom.ker r) :
    let z := fun v => r (X (pos v))
    ∃ w : Address, pos w = slot q v ∧ z w = 1 ∧
      (∀ b, z b = prod w b z) ∧ corner w z = [0,0,0,0,0] := by
  intro z
  have hw : widthQ q s = 48 := (Ar.coordinates hi.isolated hd ha).1
  have h := at_slot hv
  rw [embed_len,hw] at h
  let n := slot q v
  have hn : n < 48 := h
  let w : Address := ⟨⟨n/24,by omega⟩,⟨n/12%2,by omega⟩,⟨n/4%3,by omega⟩,⟨n%4,by omega⟩⟩
  have he : pos w = slot q v := by
    have eq : ∀ u : Fin 48, (u.val/24*6+u.val/12%2*3+u.val/4%3)*4+u.val%4=u.val := by decide
    exact eq ⟨n,hn⟩
  obtain ⟨F,f,t,ht⟩ := torus_field hi.isolated
  obtain ⟨hx,hy,ht',hu⟩ := tor_vals hi.isolated hd ht
  let x := t (X 0)
  let y := t (X 1)
  let T0 := t (X 2)
  have nz : col x y T0 w ≠ 0 := by
    have na : X2 x w.a ≠ 0 := by unfold X2;split;exact one_ne_zero;exact hx
    have nb : X2 y w.b ≠ 0 := by unfold X2;split;exact one_ne_zero;exact hy
    have nc : D3 x y T0 w.c ≠ 0 := by unfold D3;split_ifs;exact ht';exact hu;exact mul_ne_zero hu hy
    have nd : Z4 x y T0 w.d ≠ 0 := by unfold Z4;split_ifs;exact one_ne_zero;exact hx;exact hy;exact ht'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero na nb) nc) nd
  have un : U t α q s (slot q v) ≠ 0 := by rw [← he,colval hi.isolated hd ha];exact nz
  let a := eval₂Hom (t.comp C) (fun b => U t α q s b / U t α q s (slot q v))
  have hk := (saturated hi ht cl hv un (r := a) (fun _ => by simp [a])
    (fun _ _ => by simp [a,div_mul_cancel₀ _ un])).2
  rw [hw] at hk
  let u := fun b => col x y T0 b / col x y T0 w
  let Xs := fun b => vars K (pos b)
  have az (b) : a (inc (Xs b)) = u b := by
    rw [bounded (lt b)]
    simp only [a,eval₂Hom_X',← he,colval hi.isolated hd ha]
    rfl
  have rz (b) : r (inc (Xs b)) = z b := by rw [bounded (lt b)]
  let f0 := (rename (Fin.val : Fin 48 → ℕ) (R := K)).toRingHom
  have test (p : Small K 48) (hp : a (f0 p) = 0) : r (f0 p) = 0 := hr (hk p hp)
  obtain ⟨p1,p2,p3⟩ := on_torus x y T0 w nz
  have a0 (b) : a (f0 (Xs b)) = u b := az b
  have r0 (b) : r (f0 (Xs b)) = z b := rz b
  change u w = 1 at p1
  change ∀ b, u b = prod w b u at p2
  change corner w u = _ at p3
  refine ⟨w,he,?_,fun b => ?_,?_⟩
  · have eq := test (Xs w-1) (by rw [map_sub,map_one,map_sub,map_one,a0,p1,sub_self])
    rwa [map_sub,map_one,map_sub,map_one,r0,sub_eq_zero] at eq
  · have eq := test (Xs b-prod w b Xs) (by
      simp only [prod,map_sub,map_mul,a0,sub_eq_zero];exact p2 b)
    simp only [prod,map_sub,map_mul,r0,sub_eq_zero] at eq
    exact eq
  · have ma : ((corner w Xs).map f0).map a = corner w u := by
      simp only [corner,List.map_cons,List.map_nil,map_mul,map_sub,a0]
    have mr : ((corner w Xs).map f0).map r = corner w z := by
      simp only [corner,List.map_cons,List.map_nil,map_mul,map_sub,r0]
    rw [← mr]
    have hc := ma.trans p3
    simp only [corner,List.map_cons,List.map_nil,List.cons.injEq] at hc ⊢
    exact ⟨test _ hc.1,test _ hc.2.1,test _ hc.2.2.1,test _ hc.2.2.2.1,
      test _ hc.2.2.2.2.1,trivial⟩
end Inc

end R31Pivots63
end


/- Twelve -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


namespace Inc
def sites : List ℕ := [0,14,4,22,29,46,45,47,3,15,27,39]
theorem through [IsDomain A] (a b c d l m n h i j k : A)
    (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0)
    (hd : l ≠ 0 ∨ m ≠ 0 ∨ n ≠ 0)
    (hz : h ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0)
    (u : b*h-a*i = 0) (v : d*h-c*j = 0) (w : d*m-c*n = 0)
    (f : l*(i-h)-m*k = 0) (g : l*(b-a)*j-a*n*k = 0) :
    (a*c*l*h ≠ 0 ∨ a*d*l*j ≠ 0 ∨ a*c*m*h ≠ 0 ∨ a*d*n*j ≠ 0) ∨
    (b*c*m*i ≠ 0 ∧ a = 0) ∨
    ((b*d*n*j ≠ 0 ∨ b*d*n*i ≠ 0 ∨ b*d*n*k ≠ 0) ∧ a = 0 ∧ c = 0) ∨
    (a*c*l*k ≠ 0 ∨ a*d*l*k ≠ 0 ∨ b*c*l*k ≠ 0 ∧ a = 0 ∨ b*d*l*k ≠ 0 ∧ a = 0) := by
  have cc (hc : c ≠ 0) : l ≠ 0 ∨ m ≠ 0 := by
    by_cases hm : m = 0
    · have hn : n = 0 := by simpa [hm,hc] using w
      simpa [hm,hn] using hd
    exact Or.inr hm
  have dd (hd' : d ≠ 0) : l ≠ 0 ∨ n ≠ 0 := by
    by_cases hn : n = 0
    · have hm : m = 0 := by simpa [hn,hd'] using w
      simpa [hm,hn] using hd
    exact Or.inr hn
  have inf (hl : l ≠ 0) (hk : k ≠ 0) :
      a*c*l*k ≠ 0 ∨ a*d*l*k ≠ 0 ∨ b*c*l*k ≠ 0 ∧ a = 0 ∨ b*d*l*k ≠ 0 ∧ a = 0 := by
    by_cases ha : a = 0
    · have hb := hab.resolve_left (not_not.mpr ha)
      rcases hcd with hc|hc <;> simp [ha,hb,hc,hl,hk]
    rcases hcd with hc|hc <;> simp [ha,hc,hl,hk]
  by_cases ha : a = 0
  · have hb := hab.resolve_left (not_not.mpr ha)
    have hh : h = 0 := by simpa [ha,hb] using u
    by_cases hc : c = 0
    · have hd' := hcd.resolve_left (not_not.mpr hc)
      rcases dd hd' with hl|hn
      · have hi : i = 0 := by
          have hm : m = 0 := by simpa [hc,hd'] using w
          simpa [hl,hh,hm] using f
        have hj : j = 0 := by simpa [hl,ha,hb] using g
        have hk : k ≠ 0 := by simpa [hh,hi,hj] using hz
        exact Or.inr (Or.inr (Or.inr (inf hl hk)))
      · refine Or.inr (Or.inr (Or.inl ⟨?_,ha,hc⟩))
        rcases hz with h|hi|hj|hk
        · exact (h hh).elim
        · exact Or.inr (Or.inl (by simp [hb,hd',hn,hi]))
        · exact Or.inl (by simp [hb,hd',hn,hj])
        · exact Or.inr (Or.inr (by simp [hb,hd',hn,hk]))
    have hj : j = 0 := by simpa [hh,hc] using v
    by_cases hi : i = 0
    · have hk : k ≠ 0 := by simpa [hh,hi,hj] using hz
      have hm : m = 0 := by simpa [hi,hh,hk] using f
      exact Or.inr (Or.inr (Or.inr (inf ((cc hc).resolve_right (not_not.mpr hm)) hk)))
    have hm : m ≠ 0 := by
      intro h
      have hl := (cc hc).resolve_right (not_not.mpr h)
      simp [h,hh,hl,hi] at f
    exact Or.inr (Or.inl ⟨by simp [hb,hc,hm,hi],ha⟩)
  by_cases hh : h = 0
  · have hi : i = 0 := by simpa [ha,hh] using u
    by_cases hj : j = 0
    · have hk : k ≠ 0 := by simpa [hh,hi,hj] using hz
      have hm : m = 0 := by simpa [hi,hh,hk] using f
      have hn : n = 0 := by simpa [hj,ha,hk] using g
      exact Or.inr (Or.inr (Or.inr (inf (by simpa [hm,hn] using hd) hk)))
    have hc : c = 0 := by simpa [hh,hj] using v
    have hd' := hcd.resolve_left (not_not.mpr hc)
    left
    rcases dd hd' with hl|hn
    · exact Or.inr (Or.inl (by simp [ha,hd',hl,hj]))
    · exact Or.inr (Or.inr (Or.inr (by simp [ha,hd',hn,hj])))
  have hc : c ≠ 0 := by
    intro h
    have hd' := hcd.resolve_left (not_not.mpr h)
    simp [hd',hh,h] at v
  left
  rcases cc hc with hl|hm
  · exact Or.inl (by simp [ha,hc,hl,hh])
  exact Or.inr (Or.inr (Or.inl (by simp [ha,hc,hm,hh])))

theorem twelve [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (hv : v ∈ pivots q s)
    (Q : Ideal (RingP K)) (hQ : Q.IsPrime) (hsub : ideal α (baseI q s v) ≤ Q) :
    ∃ z ∈ sites, X z ∉ Q := by
  let r := Ideal.Quotient.mk Q
  let x := fun b => r (X (pos b))
  obtain ⟨w,_,hw,hp,he⟩ := every hi hd ha cl hv r
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (hsub h))
  let a := fun i => x {w with a := i}
  let b := fun i => x {w with b := i}
  let c := fun i => x {w with c := i}
  let d := fun i => x {w with d := i}
  have ua : a w.a = 1 := hw
  have ub : b w.b = 1 := hw
  have uc : c w.c = 1 := hw
  have ud : d w.d = 1 := hw
  have nz (u : Fin 2 → RingP K ⧸ Q) (i : Fin 2) (h : u i = 1) : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    fin_cases i
    · exact Or.inl (h.symm ▸ one_ne_zero)
    · exact Or.inr (h.symm ▸ one_ne_zero)
  have nc : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
    have : ∀ i, c i = 1 → c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      intro i;fin_cases i <;> simp <;> intro h <;> simp [h]
    exact this _ uc
  have nd : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 ∨ d 3 ≠ 0 := by
    have : ∀ i, d i = 1 → d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 ∨ d 3 ≠ 0 := by
      intro i;fin_cases i <;> simp <;> intro h <;> simp [h]
    exact this _ ud
  simp only [corner,List.cons.injEq] at he
  have H := through _ _ _ _ _ _ _ _ _ _ _ (nz a _ ua) (nz b _ ub) nc nd he.1 he.2.1 he.2.2.1
    he.2.2.2.1 he.2.2.2.2.1
  have give (A B : Fin 2) (C : Fin 3) (D : Fin 4) (hs : pos ⟨A,B,C,D⟩ ∈ sites)
      (hn : a A*b B*c C*d D ≠ 0) : ∃ z ∈ sites, X z ∉ Q := by
    refine ⟨_,hs,fun h => hn ?_⟩
    exact (hp ⟨A,B,C,D⟩).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rcases H with (h|h|h|h)|⟨h,_⟩|⟨(h|h|h),_⟩|(h|h|⟨h,_⟩|⟨h,_⟩)
  · exact give 0 0 0 0 (by decide) h
  · exact give 0 1 0 2 (by decide) h
  · exact give 0 0 1 0 (by decide) h
  · exact give 0 1 2 2 (by decide) h
  · exact give 1 0 1 1 (by decide) h
  · exact give 1 1 2 2 (by decide) h
  · exact give 1 1 2 1 (by decide) h
  · exact give 1 1 2 3 (by decide) h
  · exact give 0 0 0 3 (by decide) h
  · exact give 0 1 0 3 (by decide) h
  · exact give 1 0 0 3 (by decide) h
  · exact give 1 1 0 3 (by decide) h
end Inc

end R31Pivots63
end


/- Final -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v : Pivot}
  {τ : RingP K →+* F} {e : Bool}


theorem nonclosed [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (p : K) (hp : p ≠ 0) (e : Bool) :
    ∃ (Q Q' : Ideal (RingP K)), Q.IsPrime ∧ Q'.IsPrime ∧ Q < Q' ∧
      ideal α (baseI q s (V e)) ≤ Q ∧ T e X ∈ Q ∧ I e X ∉ Q ∧ J e X ∉ Q ∧
      X (off e) ∈ Q ∧ siteP e .plain (C p) X ∉ Q := by
  let i : RingP K := X 0
  let j : RingP K := X 1
  let x := form e i j 0 (if e then 0 else 1)
  let f := eval₂Hom C x
  let g := (MvPolynomial.eval (fun _ => (0:K))).comp f
  have a : (if e then (1-i*0)*(if e then 0 else 1) = 0 else (if e then (0:RingP K) else 1) = 1) := by
    cases e <;> simp
  obtain ⟨h1,h2,h3,_,hs⟩ := recover (e := e) (fun z => f (X z)) i j 0
    (if e then 0 else 1) a (by intro z _;simp [f,x])
  have hv : f (I e X) = i := (map_I _ _ _).trans h1
  have hj : f (J e X) = j := (map_J _ _ _).trans h2
  have ht : f (T e X) = 0 := (map_T _ _ _).trans h3
  have ni : I e X ∉ RingHom.ker f := by rw [RingHom.mem_ker,hv];exact X_ne_zero _
  have nj : J e X ∉ RingHom.ker f := by rw [RingHom.mem_ker,hj];exact X_ne_zero _
  refine ⟨RingHom.ker f,RingHom.ker g,RingHom.ker_isPrime _,RingHom.ker_isPrime _,
    ⟨fun z hz => ?_,fun h => ni (h ?_)⟩,(equations hi hd ha cl e f).mpr hs,
    RingHom.mem_ker.mpr ht,ni,nj,?_,?_⟩
  · rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp hz,map_zero]
  · rw [RingHom.mem_ker,RingHom.comp_apply,hv];simp [i]
  · have h := (columns hs).1
    rw [h3,mul_zero] at h
    exact h
  · rw [RingHom.mem_ker,map_site,siteP,h1,h2,h3]
    cases e <;> simp [D,G,f,hp]

theorem intersect (p : K) (hp : p ≠ 0) [CharZero K] :
    let k := -(2*p)⁻¹
    G false p 0 1 k = 0 ∧ D false .plain p 0 1 k = 0 ∧
    D false .last p 0 1 k ≠ 0 ∧ E false .last p 0 1 k = 0 := by
  intro k
  have h : k*p*(1-0)*(1+1) = -1 := by unfold k;field_simp;ring
  change 1+_ = _ ∧ 1+_ = _ ∧ k*(p*(1-0)*(1+1)) ≠ 0 ∧ 0*_ * _ = (0:K)
  rw [← mul_assoc,← mul_assoc,h]
  simp

theorem thick (K : Type) [Field K] :
    ∃ (A : Type) (_ : CommRing A) (k : A), k^6 = 0 ∧ k^5 ≠ 0 ∧
      Bnd false 1 1 1 k = 0 ∧ E false .plain 1 1 1 k ^ 5 ≠ 0 := by
  let x : RingP K := X 0
  let Q := Ideal.span ({x^6} : Set (RingP K))
  let f := Ideal.Quotient.mk Q
  have h6 : f x^6 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h5 : f x^5 ≠ 0 := by
    rw [← map_pow,Ne,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    simpa [x] using (six_sharp K).2
  refine ⟨RingP K ⧸ Q,inferInstance,f x,h6,h5,?_,?_⟩
  · simp [bnd,h6]
  · simpa [E,mid,lst] using h5

/-- Exact residual obligation for the specified encoding. -/
def Residual (τ : RingP K →+* F) (α : K) (q : Request) (s : Spec) (p : K) : Prop :=
  ∃ P : Patch F → Prop, (∀ i, Made τ α q s p i → P i) ∧
    (∀ v ∈ pivots q s, ¬Two v → Covers τ α q s P v) ∧
    ∀ L : List (Patch F), (∀ i ∈ L, P i) → Compatible (reg τ (dimQ q+1)) L

theorem splice [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    {p : K} (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1) (hp : p ≠ 0)
    (kt : RingHom.ker τ = ideal α [torusEq q]) (av : ∀ v ∈ pivots q s, Ar.available τ α q s v)
    (rest : Residual τ α q s p) : Relative α q := by
  obtain ⟨P,hP,hrest,ht⟩ := rest
  obtain ⟨h1,h2,h3⟩ := moving_span hi.isolated hd
  have hn : movingH K q ≠ [] := fun h => (by decide : (12:ℕ) ≠ 0)
    (h1.symm.trans (congrArg List.length h))
  refine relative_of_one hi.isolated kt hn h3 (ha.trans h2.symm) cl ⟨P,?_,ht,?_⟩
  · intro v hv
    by_cases h : Two v
    · have hh : Covers τ α q s (Made τ α q s p) v := by
        rcases h with rfl|rfl <;> exact covers hi hd ha cl hl hg hj hp kt (av _ hv)
      intro Q hQ hsub
      obtain ⟨l,⟨i,hm,hi'⟩,hn'⟩ := hh Q hQ hsub
      exact ⟨l,⟨i,hP _ hm,hi'⟩,hn'⟩
    exact hrest _ hv h
  intro v hv
  rcases av _ hv with h|⟨r,a,k,_⟩
  · exact Or.inl h
  exact Or.inr ⟨r,a,k.le⟩

theorem one_request {f : Solver} {a : State} (req : Required f a) :
    let r := observed req
    letI := r.fld
    let q := ask a
    ∃ (F : Type) (_ : Field F) (τ : RingP r.K →+* F),
    RingHom.ker τ = ideal r.α [torusEq q] ∧
    ∀ (s : Spec), (∀ z ∈ s.1.1, Fits (dimQ q+1) z) → Closure r.α q s →
    ∀ v ∈ pivots q s, Ar.available τ r.α q s v := by
  obtain ⟨F,k,t,ht,h⟩ := observed_pivots req
  exact ⟨F,k,t,ht,fun s fit cl v hv => (h s fit cl v hv).2.2⟩

def Applied (α : K) (q : Request) (p : K) :=
  ∃ (F : Type) (_ : Field F) (τ : RingP K →+* F),
    RingHom.ker τ = ideal α [torusEq q] ∧
    ∃ (h e : Polys), (∀ z ∈ h, Fits (dimQ q+1) z) ∧ h.map (readP α) = (movingH K q).map inc ∧
      let s : Spec := ((h,e),[],0)
      Closure α q s ∧
      (∀ b, V b ∈ pivots q s ∧ Covers τ α q s (Made τ α q s p) (V b)) ∧
      (Residual τ α q s p → Relative α q)

theorem uniform [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    {p : K} (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1) (hp : p ≠ 0)
    (u : ∃ (F : Type) (_ : Field F) (τ : RingP K →+* F),
      RingHom.ker τ = ideal α [torusEq q] ∧
      ∀ (s : Spec), (∀ z ∈ s.1.1, Fits (dimQ q+1) z) → Closure α q s →
      ∀ v ∈ pivots q s, Ar.available τ α q s v) : Applied α q p := by
  obtain ⟨F,k,t,ht,g⟩ := u
  obtain ⟨h,fit,eq,e,cl⟩ := one_encoding hi (movingH K q)
  let s : Spec := ((h,e),[],0)
  have ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2) :=
    eq.trans (moving_span hi.isolated hd).2.1
  have av : ∀ v ∈ pivots q s, Ar.available t α q s v := g s fit cl
  refine ⟨F,k,t,ht,h,e,fit,eq,cl,fun b => ?_,splice hi hd ha cl hl hg hj hp ht av⟩
  have hv := (width hi.isolated hd ha b).2.1
  exact ⟨hv,covers hi hd ha cl hl hg hj hp ht (av _ hv)⟩

theorem specialize [NumberField K] (hi : InputData σ α (movingQ 1)) :
    Applied α (movingQ 1) (Moving.P : K) := by
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,hj⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg hj
  exact uniform hi hd hl hg hj (Nat.cast_ne_zero.mpr Moving.pos.ne') (pivot_fields hi)

theorem application (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    Applied r.α (movingQ 1) (Moving.P : r.K) := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 1) := r.input
  exact specialize hi
end R31Pivots63
end
