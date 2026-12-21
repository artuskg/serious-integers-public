import R31Join65
import R31SeedA65
import R31SeedB65
import R31Lift65

/- Positive translates, entirely over the field of the given reading. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Shift66
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Join65 (Here Start OtherMoving Roots Children NineInput Result)

variable {K F : Type} [Field K] [Field F] {α p m : K} {σ : K →+* ℂ}
  {q u : Request} {s t : Spec} {v : Pivot} {l b : Site}

section Normal
open R31Successors57 hiding Request Frame
open R31Expand56.Ready
def pair0 (c : FieldCode) (P : ℕ) :=
  let a := intF (-(P : ℤ))
  let b := intF P
  let z := intF 0
  let e := emit c
  let d := fun w => emit c (mulF (intF 1) w)
  ([([],e a),([0],e b),([1],e a),([0,1],e b),([0,0,1],e z),([0,0,0,1],e z)],
   [([1],d a),([0,1],d b),([0,0,1],d z),([0,0,0,1],d z)])

def normalState (a : State) (P : ℕ) : State :=
  let z := [intF (-(P : ℤ)),intF P]
  (([],[0,1],a.1.2.2.1,0),a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,[],
    [([0],z),([1],z ++ [intF 0,intF 0])])

theorem pair0_eq (a : State) (P : ℕ) (hd : dimQ (ask a) = 3) :
    (ask (normalState a P)).2.2.2.1 = pair0 a.2.1 P := by
  change a.2.2.2.2.1.length + 2 = 3 at hd
  change pair a.2.1 (normalState a P).1 (normalState a P).2.2.2.2.2.2 a.2.2.2.2.1.length = _
  rw [show a.2.2.2.2.1.length = 1 by omega]
  rfl

theorem normalWords {c : FieldCode} (hc : Isolates c (σ α)) (P : ℕ) :
    let w := pair0 c P
    Good 1 w.1 ∧ Good 1 w.2 ∧ degreeP (w.1 ++ atom 2) = 4 ∧
    readP α w.1 = C (P : K) * (X 0 - 1) * (1 + X 1) ∧
    readP α w.2 = C (P : K) * (X 0 - 1) * X 1 := by
  have he (i : ℤ) : (emit c (intF i)).eval α = (i : K) := by
    apply σ.injective
    rw [cast_coeff,map_intCast]
    exact (emit_spec hc (readInt i)).1
  have hd (i : ℤ) : (emit c (mulF (intF 1) (intF i))).eval α = (i : K) := by
    apply σ.injective
    rw [cast_coeff,map_intCast]
    simpa using (emit_spec hc (readMul (readInt 1) (readInt i))).1
  have ce (i : ℤ) := (emit_spec hc (readInt i)).2.1
  have cd (i : ℤ) := (emit_spec hc (readMul (readInt 1) (readInt i))).2.1
  refine ⟨?_,?_,rfl,?_,?_⟩
  · simp [Good,pair0]
    exact ⟨fun a b => ce _ (a,b),fun a b => ce _ (a,b),fun a b => ce _ (a,b),
      fun a b => ce _ (a,b),fun a b => ce _ (a,b)⟩
  · simp [Good,pair0]
    exact ⟨fun a b => cd _ (a,b),fun a b => cd _ (a,b),fun a b => cd _ (a,b)⟩
  · simp [pair0,R31Atlas59.readP,word_eval,he]; ring
  · simp [pair0,R31Atlas59.readP,word_eval,hd]; ring

theorem normalized [NumberField K] {a : State} (hi : InputData σ α (ask a))
    (hd : dimQ (ask a) = 3) (P : ℕ) :
    ∃ u : Request, InputData σ α u ∧ dimQ u = 3 ∧ degreeP (graphP u) = 4 ∧
      readP α (graphP u) = C (P : K) * (X 0 - 1) * (1 + X 1) + X 2 ∧
      readP α u.2.2.2.1.2 = C (P : K) * (X 0 - 1) * X 1 := by
  let u := ask (normalState a P)
  have du : dimQ u = 3 := hd
  have eq : u.2.2.2.1 = pair0 (fieldQ (ask a)) P := pair0_eq a P hd
  have words := normalWords hi.isolated P
  rw [← eq] at words
  obtain ⟨h₁,h₂,hl,hg,hj⟩ := words
  have graph : graphP u = R31Realize58.graphWord 1 u.2.2.2.1.1 := by
    rw [graphP,shiftP,du];rfl
  have fit := graph_fits (q := u) (r := 1) du h₁
  refine ⟨u,?_,du,by rw [graphP,shiftP,du];exact hl,?_,hj⟩
  · have ad := hi.admiss
    simp only [admissible,Bool.and_eq_true] at ad
    refine ⟨?_,hi.isolated,hi.primitive,⟨hi.guards.den,hi.guards.orig,hi.guards.cur,
      fun w hw => (fit w hw).2,fun w hw => (h₂ w hw).2⟩,fit,?_⟩
    · simp only [admissible,Bool.and_eq_true]
      refine ⟨⟨⟨decide_eq_true rfl,ad.1.1.2⟩,ad.1.2⟩,?_⟩
      rw [du]
      simpa [neat] using And.intro (good_clean h₁) (good_clean h₂)
    obtain ⟨n,r,x,g,fx,bx,fg,bg,_,dr,_⟩ := hi.basis
    obtain rfl : r = 1 := by omega
    refine ⟨n,1,x,g,fx,bx,fg,bg,by decide,du,h₁,h₂,graph,?_,?_,0,by decide,?_⟩
    · rw [graph];exact R31Realize58.graph_eval h₁ α
    · rw [graph];exact transverse α 1 h₁
    rw [hj,hg]
    simp only [pderiv_mul,map_sub,map_add,pderiv_C,pderiv_X_self,
      pderiv_X_of_ne (show (0:ℕ) ≠ 0+1 by decide),show pderiv (0+1:ℕ) (1:RingP K) = 0 by simp,
      mul_zero,zero_mul,sub_zero,zero_add,add_zero,mul_one]
    ring
  rw [graphP,shiftP,du,read_append,hg,read_atom]
end Normal

section NormalMenu
open R31Transport64 (Nine NineProblem Data Strong)
open R31SeedB65 (V)
open R31SeedB65.Chart

/-- The seed lemmas are instantiated at the same field and torus as the normalized request. -/
theorem normalizedNine [NumberField K] (hi : InputData σ α u) (hd : dimQ u = 3)
    (hl : degreeP (graphP u) = 4) (hp : p ≠ 0)
    (hg : readP α (graphP u) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α u.2.2.2.1.2 = C p * (X 0 - 1) * X 1) :
    NineProblem α u := by
  intro s fit ha cl w hw hn
  obtain ⟨F,k,τ,ht,hav⟩ := pivot_fields hi
  have av := hav s fit cl
  have d : Data σ α p u s := ⟨hi,hd,ha,cl,hl,hg⟩
  by_cases h : slot u w ∈ ([0,14,22,3,15] : List ℕ)
  · have a : R31SeedA65.Input σ α p u s τ := ⟨d,hp,hj,ht,av⟩
    exact R31SeedA65.five a w hw h
  intro Q hQ sub out gd
  have he : ∃ e, w = V e := by
    obtain ⟨a,_,hb⟩ := List.mem_flatMap.mp hw
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hb
    have hlt := List.mem_range.mp hj'
    change j < dimQ u + 1 at hlt
    simp only [slot,hd,List.mem_cons,List.not_mem_nil,or_false] at hn h hlt
    have : (a=7 ∧ j=1) ∨ (a=11 ∧ j=2) ∨ (a=11 ∧ j=1) ∨ (a=6 ∧ j=3) := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨b0,rfl⟩
    · exact ⟨ra,rfl⟩
    · exact ⟨rc,rfl⟩
    · exact ⟨i10,rfl⟩
  obtain ⟨e,rfl⟩ := he
  rw [(R31SeedB65.width hi.isolated hd ha e).2.2.2] at gd
  cases e
  · exact R31SeedB65.fibre29 d hp hj ht (av _ hw) Q hQ sub out gd
  · exact R31SeedB65.fibresR d hp hj ht ra (.inl rfl) (av _ hw) Q hQ sub out gd
  · exact R31SeedB65.fibresR d hp hj ht rc (.inr rfl) (av _ hw) Q hQ sub out gd
  · exact R31SeedB65.fibre27 d hp hj ht av Q hQ sub out gd

theorem normalizedMenu [NumberField K] (hi : InputData σ α u) (hd : dimQ u = 3)
    (hl : degreeP (graphP u) = 4) (hp : p ≠ 0)
    (hg : readP α (graphP u) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α u.2.2.2.1.2 = C p * (X 0 - 1) * X 1) :
    ∃ s : Spec, Data σ α p u s ∧
      ∀ v ∈ pivots u s, Avoid α (baseI u s v) (Strong α u s v) := by
  obtain ⟨F,k,τ,ht,hav⟩ := pivot_fields hi
  obtain ⟨h,fit,eq,e,cl⟩ := one_encoding hi (movingH K u)
  let s : Spec := ((h,e),[],0)
  have ha := eq.trans (moving_span hi.isolated hd).2.1
  have d : Data σ α p u s := ⟨hi,hd,ha,cl,hl,hg⟩
  exact ⟨s,d,R31Transport64.suffice d hp hj ht (hav s fit cl)
    (normalizedNine hi hd hl hp hg hj s fit ha cl)⟩
end NormalMenu

section Diagonal
def scale (f : ℕ → K) : RingP K →+* RingP K :=
  eval₂Hom C (fun i => C (f i) * X i)

@[simp] theorem scale_C (f : ℕ → K) (x : K) : scale f (C x) = C x := by simp [scale]
@[simp] theorem scale_X (f : ℕ → K) (i : ℕ) : scale f (X i) = C (f i) * X i := by simp [scale]

def UnitsAt (f : ℕ → K) := ∀ i, f i ≠ 0
variable {f : ℕ → K}
theorem UnitsAt.inv (hf : UnitsAt f) : UnitsAt f⁻¹ :=
  fun i => inv_ne_zero (hf i)

theorem undo (hf : UnitsAt f) (w : RingP K) : scale f⁻¹ (scale f w) = w := by
  have e : (scale f⁻¹).comp (scale f) = RingHom.id (RingP K) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    intro i
    rw [RingHom.comp_apply,scale_X,map_mul,scale_C,scale_X,Pi.inv_apply,← mul_assoc,
      ← map_mul C,mul_inv_cancel₀ (hf i),map_one,one_mul,RingHom.id_apply]
  exact DFunLike.congr_fun e w

theorem surj (hf : UnitsAt f) : Function.Surjective (scale f) := by
  intro w
  exact ⟨scale f⁻¹ w,by simpa using undo hf.inv w⟩

theorem fitted (f : ℕ → K) {n : ℕ} (x : Small K n) :
    ∃ y : Small K n, scale f (inc x) = inc y := by
  induction x using MvPolynomial.induction_on with
  | C a => exact ⟨C a,by simp [inc]⟩
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,by simp only [inc,map_add] at *; rw [hx,hy]⟩
  | mul_X a i ha =>
    obtain ⟨y,hy⟩ := ha
    exact ⟨y*(C (f i.val)*X i),by simp only [inc,map_mul] at *; rw [hy];simp⟩

theorem rewriteWord [NumberField K] (hi : InputData σ α q) (f : ℕ → K)
    {n : ℕ} {w : Poly} (hw : Fits n w) :
    ∃ a : Poly, Fits n a ∧ readP α a = scale f (readP α w) := by
  obtain ⟨x,hx⟩ := on_width (α := α) hw
  obtain ⟨y,hy⟩ := fitted f x
  rw [← hx,hy]
  exact write_small hi.isolated hi.primitive.2 y

def Trans (α : K) (f : ℕ → K) (a b : Polys) :=
  b.map (readP α) = (a.map (readP α)).map (scale f)

theorem rewriteList [NumberField K] (hi : InputData σ α q) (f : ℕ → K)
    {n : ℕ} {ws : Polys} (hw : ∀ w ∈ ws, Fits n w) :
    ∃ a : Polys, (∀ z ∈ a, Fits n z) ∧ Trans α f ws a := by
  induction ws with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons w ws ih =>
    obtain ⟨a,ha,he⟩ := rewriteWord hi f (hw w List.mem_cons_self)
    obtain ⟨b,hb,hb'⟩ := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    exact ⟨a::b,List.forall_mem_cons.mpr ⟨ha,hb⟩,by simp only [Trans,List.map_cons,he];rw [hb']⟩

def Moves (f : ℕ → K) (I J : Ideal (RingP K)) := ∀ x, x ∈ I ↔ scale f x ∈ J

variable {I J L N : Ideal (RingP K)} {ps rs : Polys}
theorem Moves.rev (hf : UnitsAt f) (h : Moves f I J) : Moves f⁻¹ J I := by
  intro x
  rw [h (scale f⁻¹ x),show scale f (scale f⁻¹ x) = x by simpa using undo hf.inv x]

theorem Moves.le (hf : UnitsAt f) (h : Moves f I J) (g : Moves f L N)
    (sub : I ≤ L) : J ≤ N := by
  intro x hx
  obtain ⟨a,rfl⟩ := surj hf x
  exact (g a).mp (sub ((h a).mpr hx))

theorem Moves.cons (hf : UnitsAt f) (h : Moves f (ideal α ps) (ideal α rs))
    {a b : Poly} (e : readP α b = scale f (readP α a)) :
    Moves f (ideal α (a::ps)) (ideal α (b::rs)) := by
  intro x
  rw [cons_ideal,cons_ideal,e]
  constructor
  · rintro ⟨w,y,hy,rfl⟩
    exact ⟨scale f w,scale f y,(h y).mp hy,by rw [map_add,map_mul]⟩
  rintro ⟨w,y,hy,he⟩
  obtain ⟨w,rfl⟩ := surj hf w
  obtain ⟨y,rfl⟩ := surj hf y
  refine ⟨w,y,(h y).mpr hy,?_⟩
  apply (Function.LeftInverse.injective (show Function.LeftInverse (scale f⁻¹) (scale f) from undo hf))
  rw [map_add,map_mul,he]

theorem Moves.unitCons (hf : UnitsAt f) (h : Moves f (ideal α ps) (ideal α rs))
    {a b : Poly} {k : K} (hk : k ≠ 0) (e : readP α b = C k * scale f (readP α a)) :
    Moves f (ideal α (a::ps)) (ideal α (b::rs)) := by
  intro x
  rw [cons_ideal,cons_ideal,e]
  constructor
  · rintro ⟨w,y,hy,rfl⟩
    refine ⟨scale f w * C k⁻¹,scale f y,(h y).mp hy,?_⟩
    rw [map_add,map_mul,mul_assoc (scale f w),← mul_assoc (C k⁻¹),← map_mul C,inv_mul_cancel₀ hk,map_one,one_mul]
  rintro ⟨w,y,hy,he⟩
  obtain ⟨w,hw⟩ := surj hf (w * C k)
  obtain ⟨y,rfl⟩ := surj hf y
  refine ⟨w,y,(h y).mpr hy,?_⟩
  apply (Function.LeftInverse.injective (show Function.LeftInverse (scale f⁻¹) (scale f) from undo hf))
  rw [map_add,map_mul,hw,mul_assoc,he]

theorem Trans.moves (hf : UnitsAt f) (h : Trans α f ps rs) :
    Moves f (ideal α ps) (ideal α rs) := by
  induction ps generalizing rs with
  | nil =>
    have e : rs = [] := List.map_eq_nil_iff.mp h
    subst rs
    intro x
    have inj := Function.LeftInverse.injective (show Function.LeftInverse (scale f⁻¹) (scale f) from undo hf)
    simp [ideal,map_eq_zero_iff _ inj]
  | cons a ps ih =>
    cases rs with
    | nil => simp [Trans] at h
    | cons b rs =>
      simp only [Trans,List.map_cons,List.cons.injEq] at h
      exact Moves.cons hf (ih h.2) h.1

theorem Trans.append {ws zs : Polys} (h : Trans α f ps rs) (j : Trans α f ws zs) :
    Trans α f (ps ++ ws) (rs ++ zs) := by simp only [Trans,List.map_append] at *;rw [h,j]

theorem Trans.len (h : Trans α f ps rs) : rs.length = ps.length := by
  simpa using congrArg List.length h

theorem Trans.get (h : Trans α f ps rs) (i : ℕ) (hi : i < ps.length) :
    readP α (getP rs i) = scale f (readP α (getP ps i)) := by
  have hi' : i < rs.length := by rwa [h.len]
  have e := congrArg (fun a => a[i]?) h
  simpa [getP,hi,hi'] using e

theorem zeroIdeal : AllZero α ps rs ↔ ideal α rs ≤ ideal α ps := by
  simp only [AllZero,Vanish,below_ideal,Ideal.Quotient.eq_zero_iff_mem]
end Diagonal

section Weights
def shifted {A : Type} [CommRing A] (m x y t : A) : List A :=
  let b := x-m
  [t,b,b*y,y*t,y*b,y*(b*y),x*t,x*b,x*(b*y),x*y*t,x*y*b,x*y*(b*y)]
def rows (q : Request) (m : K) : List (Small K (dimQ q+1)) :=
  shifted (C m) (X 0) (X ⟨min 1 (dimQ q),by omega⟩) (X ⟨dimQ q-1,by omega⟩)

theorem rowSpan (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) (m : K) :
    let H := rows q m
    H ≠ [] ∧ H.map inc = shifted (C m) (X 0) (X 1) (X 2) ∧ R31General64.spanOne α q H := by
  intro H
  refine ⟨List.cons_ne_nil _ _,by simp [H,rows,inc,hd,shifted],?_⟩
  let I : Ideal (RingP K) := Ideal.span (insert (readP α (torusEq q))
    (Set.range (fun j : Fin H.length => inc (H.get j))))
  have h : readP α (torusEq q) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have ht : (X 2 : RingP K) ∈ I := by
    apply Ideal.subset_span
    right
    refine ⟨⟨0,by change 0 < 12; decide⟩,?_⟩
    change inc (X (⟨dimQ q-1,by omega⟩ : Fin (dimQ q+1)) : Small K (dimQ q+1)) = _
    simp [inc,hd]
  rw [torus_read hc,hd,show productX K 3 = productX K 2 * X 2 from by
    rw [productX,List.range_succ,List.map_append,List.prod_append]; simp [productX]] at h
  change (1 : RingP K) ∈ I
  simpa only [sub_sub_cancel] using I.sub_mem (I.mul_mem_right (X 3) (I.mul_mem_left (productX K 2) ht)) h

def tor (m : K) (i : ℕ) : K := if i=0 ∨ i=2 then m else if i=3 then (m^2)⁻¹ else 1
def lam (m : K) (j : ℕ) : K := if j=1 ∨ j=3 then m else 1
def rho (m : K) (a : ℕ) : K := if a<6 then m else m^2
def wt (m : K) (i : ℕ) : K := rho m (i/4)*lam m (i%4)
def change (m : K) (v : Pivot) (i : ℕ) : K :=
  if i < 48 then wt m i / wt m (v.1*4+v.2) else 1

theorem torUnit (hm : m ≠ 0) : UnitsAt (tor m) := by
  intro i;unfold tor;split_ifs <;> simp [hm]
theorem lamUnit (hm : m ≠ 0) (j : ℕ) : lam m j ≠ 0 := by unfold lam; split <;> simp [hm]
theorem rhoUnit (hm : m ≠ 0) (a : ℕ) : rho m a ≠ 0 := by
  unfold rho;split <;> simp [hm]
theorem wtUnit (hm : m ≠ 0) : UnitsAt (wt m) :=
  fun _ => mul_ne_zero (rhoUnit hm _) (lamUnit hm _)
theorem changeUnit (hm : m ≠ 0) (v : Pivot) : UnitsAt (change m v) := by
  intro i;unfold change;split
  · exact div_ne_zero (wtUnit hm _) (wtUnit hm _)
  exact one_ne_zero

theorem wtAt (m : K) (a j : ℕ) (hj : j < 4) :
    wt m (a*4+j) = rho m a * lam m j := by
  rw [wt,show (a*4+j)/4 = a by omega,show (a*4+j)%4 = j by omega]

theorem rowChange (m : K) {a : ℕ} (ha : a < 12) :
    scale (tor m) ((shifted (C m) (X 0) (X 1) (X 2))[a]?.getD 0) =
      C (rho m a) * ((aux12 (X 0) (X 1) (X 2))[a]?.getD 0) := by
  interval_cases a <;> norm_num [shifted,aux12,rho,tor] <;> ring

theorem colChange (m : K) {j : ℕ} (hj : j < 4) :
    scale (tor m) (coordP K j) = C (lam m j) * coordP K j := by
  interval_cases j <;> norm_num [coordP,lam,tor]

structure Pairing [NumberField K] (σ : K →+* ℂ) (α p m : K) (u q : Request) (s t : Spec) : Prop where
  src : R31Transport64.Data σ α p u s
  dst : InputData σ α q
  dim : dimQ q = 3
  degree : degreeP (graphP q) = 4
  graph : readP α (graphP q) = C p * (X 0 - C m) * (1 + X 1) + X 2
  enc : t.1.1.map (readP α) = shifted (C m) (X 0) (X 1) (X 2)
  closure : Closure α q t
  nz : m ≠ 0

variable [NumberField K] (d : Pairing σ α p m u q s t)
include d
theorem Pairing.size : s.1.1.length = 12 ∧ t.1.1.length = 12 :=
  ⟨by simpa [aux12] using congrArg List.length d.src.ha,
   by simpa [shifted] using congrArg List.length d.enc⟩

theorem Pairing.width : widthQ q t = 48 := by rw [widthQ,d.size.2,d.dim]
theorem Pairing.piv : pivots q t = pivots u s := by rw [pivots,pivots,d.size.1,d.size.2,d.dim,d.src.hd]

theorem Pairing.embed {i : ℕ} (hi : i < 48) :
    scale (tor m) (readP α (getP (embedP q t) i)) = C (wt m i) * readP α (getP (embedP u s) i) := by
  let a := i/4
  let j := i%4
  have ha : a < 12 := by unfold a;omega
  have hj : j < 4 := by unfold j;omega
  have hat : a < t.1.1.length := d.size.2.symm ▸ ha
  have has : a < s.1.1.length := d.size.1.symm ▸ ha
  have e : i = a*4+j := by unfold a j;omega
  have et := column d.dst.isolated hat (show j < dimQ q + 1 by rw [d.dim];exact hj)
  have es := column d.src.hi.isolated has (show j < dimQ u + 1 by rw [d.src.hd];exact hj)
  simp only [slot,d.dim,d.src.hd] at et es
  have re := rowChange m ha
  rw [← d.enc,← d.src.ha] at re
  simp only [List.getElem?_map,List.getElem?_eq_getElem hat,List.getElem?_eq_getElem has,
    Option.map_some,Option.getD_some] at re
  rw [e,et,es,wtAt _ _ _ hj,map_mul,colChange _ hj,map_mul]
  simp only [getP,List.getElem?_eq_getElem hat,List.getElem?_eq_getElem has,Option.getD_some,re]
  ring
end Weights

section Saturation
set_option maxHeartbeats 240000
theorem smallPull {n : ℕ} {a b : Polys} (f : ℕ → K) (r r' : RingP K →+* F)
    (comm : ∀ x, r' (scale f x) = r x)
    (ha : ∀ p ∈ a, Fits n p)
    (ka : ideal α a ≤ RingHom.ker r)
    (kb : ∀ x : Small K n, finiteMap r' n x = 0 → inc x ∈ ideal α b) :
    ∀ x ∈ ideal α a, scale f x ∈ ideal α b := by
  have ab : ideal α a ≤ Ideal.comap (scale f) (ideal α b) := by
    apply (below_ideal _ _ _).mpr
    intro w hw
    rw [Ideal.mem_comap]
    obtain ⟨x,hx⟩ := on_width (α := α) (ha w hw)
    obtain ⟨y,hy⟩ := fitted f x
    rw [← hx,hy]
    apply kb
    have val (z : Small K n) : finiteMap r' n z = r' (inc z) := rfl
    rw [val,← hy,comm,hx]
    exact RingHom.mem_ker.mp (ka (gen _ hw))
  exact fun _ hx => Ideal.mem_comap.mp (ab hx)

/-- Two finite-width kernel computations suffice, even with the free polynomial tail. -/
theorem fittedKernel {n : ℕ} {a b : Polys} {f : ℕ → K} {r : RingP K →+* F}
    (hf : UnitsAt f)
    (ha : ∀ p ∈ a, Fits n p) (hb : ∀ p ∈ b, Fits n p)
    (ka : ideal α a ≤ RingHom.ker (r.comp (scale f)) ∧
      ∀ x : Small K n, finiteMap (r.comp (scale f)) n x = 0 → inc x ∈ ideal α a)
    (kb : ideal α b ≤ RingHom.ker r ∧
      ∀ x : Small K n, finiteMap r n x = 0 → inc x ∈ ideal α b) :
    Moves f (ideal α a) (ideal α b) := by
  have e (x : RingP K) : (r.comp (scale f)) (scale f⁻¹ x) = r x := by
    rw [RingHom.comp_apply,show scale f (scale f⁻¹ x) = x by simpa using undo hf.inv x]
  intro x
  refine ⟨smallPull f (r.comp (scale f)) r (fun _ => rfl) ha ka.1 kb.2 x,fun h => ?_⟩
  have hh := smallPull f⁻¹ r (r.comp (scale f)) e hb kb.1 ka.2 _ h
  rwa [undo hf] at hh

variable [NumberField K] (d : Pairing σ α p m u q s t)
include d

theorem Pairing.torus : Moves (tor m) (ideal α [torusEq q]) (ideal α [torusEq u]) := by
  apply Trans.moves (torUnit d.nz)
  simp only [Trans,List.map_cons,List.map_nil,List.cons.injEq,and_true,
    torus_read d.dst.isolated,torus_read d.src.hi.isolated,d.dim,d.src.hd]
  have h : C (m^2 : K) * C ((m^2)⁻¹) = (1 : RingP K) := by
    rw [← map_mul,mul_inv_cancel₀ (pow_ne_zero _ d.nz),map_one]
  rw [map_pow] at h
  norm_num [productX,show List.range 3 = [0,1,2] from rfl,tor]
  linear_combination -(X 0 * X 1 * X 2 * X 3) * h

/-- The two saturated base ideals correspond for every pivot, in the common
torus field. Quotient identifications use the ambient inverse as well. -/
theorem Pairing.kernel (hv : v ∈ pivots q t) :
    Moves (change m v) (ideal α (baseI q t v)) (ideal α (baseI u s v)) := by
  have hv' : v ∈ pivots u s := by rwa [← d.piv]
  obtain ⟨F,k,τ,ht⟩ := torus_field d.src.hi.isolated
  let τ' := τ.comp (scale (tor m))
  have ht' : RingHom.ker τ' = ideal α [torusEq q] := by
    ext x
    rw [d.torus x,← ht];simp only [RingHom.mem_ker,τ',RingHom.comp_apply]
  let j := v.1*4+v.2
  have jt : slot q v = j := by rw [slot,d.dim]
  have js : slot u v = j := by rw [slot,d.src.hd]
  have hj : j < 48 := by have h := at_slot hv; rwa [embed_len,d.width,jt] at h
  have val (i : ℕ) (hi : i < 48) :
      U τ' α q t i = τ (C (wt m i)) * U τ α u s i := by
    unfold U atT τ'
    rw [RingHom.comp_apply,d.embed hi,map_mul]
  have unit (i : ℕ) : τ (C (wt m i)) ≠ 0 :=
    (map_ne_zero_iff (τ.comp C) (τ.comp C).injective).mpr (wtUnit d.nz i)
  by_cases hz : U τ α u s j = 0
  · have h₀ := (empty_pivot d.src.hi.isolated ht d.src.cl hv' (by rwa [js])).1
    have h₁ := (empty_pivot d.dst.isolated ht' d.closure hv (by rw [jt,val j hj,hz,mul_zero])).1
    rw [(Ideal.eq_top_iff_one _).mpr h₀,(Ideal.eq_top_iff_one _).mpr h₁]
    intro x;simp
  let r := eval₂Hom (τ.comp C) (fun i => U τ α u s i / U τ α u s j)
  have rc (a : K) : r (C a) = τ (C a) := by simp [r]
  have rx (i : ℕ) (_ : i < widthQ u s) :
      r (X i) * U τ α u s (slot u v) = U τ α u s i := by
    simp [r,js,div_mul_cancel₀ _ hz]
  have ks := saturated d.src.hi ht d.src.cl hv' (by rwa [js]) rc rx
  let b := r.comp (scale (change m v))
  have bc (a : K) : b (C a) = τ' (C a) := by simp [b,τ',rc]
  have bx (i : ℕ) (hi : i < widthQ q t) :
      b (X i) * U τ' α q t (slot q v) = U τ' α q t i := by
    rw [d.width] at hi
    have rr := rx i (by rwa [d.src.hw])
    rw [js] at rr
    rw [jt,val j hj,val i hi]
    simp only [b,RingHom.comp_apply,scale_X,map_mul,rc,change,ite_eq_left hi]
    change τ (C (wt m i / wt m j)) * r (X i) * _ = _
    have h : τ (C (wt m i / wt m j)) * τ (C (wt m j)) = τ (C (wt m i)) := by
      rw [← map_mul,← map_mul,div_mul_cancel₀ _ (wtUnit d.nz j)]
    rw [mul_mul_mul_comm,h,rr]
  have kt := saturated d.dst ht' d.closure hv (by rw [jt,val j hj];exact mul_ne_zero (unit _) hz) bc bx
  have fa := base_fits d.closure hv
  have fb := base_fits d.src.cl hv'
  rw [d.width] at kt fa
  rw [d.src.hw] at ks fb
  exact fittedKernel (n := 48) (changeUnit d.nz v) fa fb kt ks
end Saturation

section Contact
theorem contact (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - C m) * (1 + X 1) + X 2) (v : Pivot) :
    let Z := fun j => (X (v.1*4+j) : RingP K)
    readP α (boundary q v) = Z 0 ^ 3 * Z 1 * Z 2 * Z 3 *
      (Z 0 * Z 3 + C p * (Z 1 - C m * Z 0) * (Z 0 + Z 2)) := by
  intro Z
  let W : Words → RingP K := fun w => (w.map X).prod
  have h : readP α (graphP q) =
      C p * W [0] + C (-(p*m)) * W [] + C p * W [0,1] + C (-(p*m)) * W [1] + C 1 * W [2] := by
    rw [hg];simp [W];ring
  rw [boundary,read_mul hc,divisorP,read_prod hc,graphHom,padded,hl,h,
    hom_add,hom_add,hom_add,hom_add]
  unfold W
  rw [hom_word,hom_word,hom_word,hom_word,hom_word]
  simp [y0,tailY,hd,show List.range 3 = [0,1,2] from rfl,read_atom,liftIndex,slot,Z]
  ring

variable [NumberField K] (d : Pairing σ α p m u q s t)
include d
theorem Pairing.boundaryScale (hv : v ∈ pivots q t) :
    scale (change m v) (readP α (boundary q v)) =
      C (m^3 * (lam m v.2)⁻¹^8) * readP α (boundary u v) := by
  obtain ⟨ha,hj⟩ := pivot_bound hv
  rw [d.size.2] at ha
  rw [d.dim] at hj
  have ew (i : ℕ) (hi : i < 4) :
      change m v (v.1*4+i) = lam m i * (lam m v.2)⁻¹ := by
    rw [change,ite_eq_left (show v.1*4+i < 48 by omega),wtAt _ _ _ hi,wtAt _ _ _ hj,
      mul_div_mul_left _ _ (rhoUnit d.nz _),div_eq_mul_inv]
  have hg : readP α (graphP u) = C p * (X 0 - C (1:K)) * (1 + X 1) + X 2 := by
    rw [map_one]; exact d.src.hg
  rw [contact d.dst.isolated d.dim d.degree d.graph,contact d.src.hi.isolated d.src.hd d.src.hl hg]
  simp only [map_mul,map_pow,map_add,map_sub,map_one,scale_C,scale_X,
    ew 0 (by decide),ew 1 (by decide),ew 2 (by decide),ew 3 (by decide)]
  norm_num [lam]
  ring
end Contact

section Jacobian
open R31Model59 (ev tangent tangent_snd tangent_fst differential eval_det)
open TrivSqZeroExt
open Matrix (diagonal det_mul det_diagonal)
abbrev Idx := Fin 48
def direction (K : Type) [Field K] (j : Idx) (i : ℕ) : RingP K :=
  if i = j.val then 1 else 0
def diffAt (j : Idx) (a : RingP K) : RingP K :=
  (aeval (tangent (fun i => X i) (direction K j)) a).snd

theorem partialRead (α : K) (p : Poly) (j : Idx) :
    readP α (partialP j.val p) = diffAt j (readP α p) := by
  have hy (i : ℕ) (h : 48 ≤ i) : direction K j i = 0 := by
    simp [direction,show i ≠ j.val by omega]
  rw [← R31Join65.decode,diffAt,Ar.word_map,differential α _ _ hy]
  simp [direction,Fin.val_inj]

theorem diffMul (j : Idx) (a b : RingP K) :
    diffAt j (a*b) = a * diffAt j b + diffAt j a * b := by
  let x := tangent (fun i => X i) (direction K j)
  have h : (fstHom K (RingP K) (RingP K)).comp (aeval x) = AlgHom.id K (RingP K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X]
    exact tangent_fst _ _ _
  have e (w : RingP K) : (aeval x w).fst = w := DFunLike.congr_fun h w
  change (aeval x (a*b)).snd = _
  rw [map_mul,snd_mul,e,e,smul_eq_mul,op_smul_eq_mul]
  rfl

theorem diffC (j : Idx) (a : K) : diffAt j (C a) = 0 := by
  rw [diffAt,aeval_C];rfl

theorem diffX (j : Idx) (i : ℕ) : diffAt j (X i : RingP K) = direction K j i := by
  rw [diffAt,aeval_X,tangent_snd]

theorem diffScale (f : ℕ → K) (j : Idx) (w : RingP K) :
    diffAt j (scale f w) = scale f (diffAt j w) * C (f j.val) := by
  have add (a b : RingP K) : diffAt j (a+b) = diffAt j a + diffAt j b := by
    simp [diffAt]
  induction w using MvPolynomial.induction_on with
  | C a => rw [scale_C,diffC,map_zero,zero_mul]
  | add a b ha hb => rw [map_add,add,add,ha,hb,map_add,add_mul]
  | mul_X a i ha =>
    rw [map_mul,scale_X,diffMul,diffMul j (C _),diffC,diffX,ha,
      diffMul,diffX,map_add,map_mul,map_mul,scale_X]
    by_cases eq : i = j.val
    · subst i; simp [direction];ring
    simp [direction,eq];ring

def jacMat (α : K) (ws : Polys) : Matrix Idx Idx (RingP K) :=
  Matrix.of fun i j => diffAt j (readP α (getP ws i.val))

theorem jacDet (hc : Isolates (fieldQ q) (σ α)) (ws : Polys) (hn : ws.length = 48) :
    readP α (detP (fieldQ q) (ws.map (jac 48))) = (jacMat α ws).det := by
  rw [← R31Join65.decode,eval_det hc _ _ 48 (by simp [hn])]
  congr 1;ext i j
  simp [jacMat,R31Model59.row,jac,getP,show i.val < ws.length by rw [hn];exact i.isLt,
    R31Join65.decode,partialRead]

theorem jacScale (hc : Isolates (fieldQ u) (σ α)) (hd : Isolates (fieldQ q) (σ α))
    {f : ℕ → K} {ws zs : Polys} (h : Trans α f ws zs) (hw : ws.length = 48) :
    readP α (detP (fieldQ q) (zs.map (jac 48))) =
      scale f (readP α (detP (fieldQ u) (ws.map (jac 48)))) *
        C (∏ j : Idx, f j.val) := by
  have e : jacMat α zs = (jacMat α ws).map (scale f) *
      diagonal (fun j => C (f j.val)) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal,Matrix.map_apply]
    change diffAt j (readP α (getP zs i.val)) =
      scale f (diffAt j (readP α (getP ws i.val))) * C (f j.val)
    rw [h.get _ (by rw [hw];exact i.isLt),diffScale]
  rw [jacDet hd _ (h.len.trans hw),jacDet hc _ hw,e,det_mul,det_diagonal,
    RingHom.map_det,map_prod]
  rfl
end Jacobian

section Sites
variable {f : ℕ → K}
structure Recode (α : K) (f : ℕ → K) (l b : Site) : Prop where
  fits : ∀ w ∈ b.1.1 :: (b.1.2 ++ (b.2.1.1 ++ b.2.1.2)), Fits 48 w
  denom : readP α b.1.1 = scale f (readP α l.1.1)
  eqs : Trans α f l.1.2 b.1.2
  red : Trans α f l.2.1.1 b.2.1.1
  rest : Trans α f l.2.1.2 b.2.1.2

theorem recode [NumberField K] (hi : InputData σ α q) (h : Frame α u s v l)
    (hw : widthQ u s = 48) (f : ℕ → K) : ∃ b, Recode α f l b := by
  have a := h.ambient
  rw [hw] at a
  simp only [List.forall_mem_cons,List.forall_mem_append] at a
  obtain ⟨w,fw,ew⟩ := rewriteWord hi f a.1
  obtain ⟨rs,fr,er⟩ := rewriteList hi f a.2.1
  obtain ⟨ps,fp,ep⟩ := rewriteList hi f a.2.2.1
  obtain ⟨xs,fx,ex⟩ := rewriteList hi f a.2.2.2
  refine ⟨((w,rs),(ps,xs),[]),⟨?_,ew,er,ep,ex⟩⟩
  simp only [List.forall_mem_cons,List.forall_mem_append]
  exact ⟨fw,fr,fp,fx⟩

theorem scalarMem {J : Ideal (RingP K)} {k : K} (hk : k ≠ 0) (a : RingP K) :
    C k * a ∈ J ↔ a ∈ J := by
  refine ⟨fun h => ?_,fun h => J.mul_mem_left _ h⟩
  have g := J.mul_mem_left (C k⁻¹) h
  rwa [← mul_assoc,← map_mul C,inv_mul_cancel₀ hk,map_one,one_mul] at g

theorem moveFrame [NumberField K] (hi : InputData σ α u) (hj : InputData σ α q)
    (ds : dimQ u = 3) (dt : dimQ q = 3) (ws : widthQ u s = 48) (wt' : widthQ q t = 48)
    (hf : UnitsAt f) (fix : f 48 = 1)
    (base : Moves f (ideal α (baseI u s v)) (ideal α (baseI q t v)))
    {k : K} (hk : k ≠ 0) (contact' : readP α (boundary q v) = C k * scale f (readP α (boundary u v)))
    (h : Frame α u s v l) (a : Recode α f l b)
    (pow6 : readP α (reducedP u l) ^ 6 ∈ ideal α (boundary u v :: siteI u s v l)) :
    Frame α q t v b ∧ readP α (reducedP q b) ^ 6 ∈ ideal α (boundary q v :: siteI q t v b) := by
  have dn : readP α (inverseEq (fieldQ q) b.1.1 (widthQ q t)) =
      scale f (readP α (inverseEq (fieldQ u) l.1.1 (widthQ u s))) := by
    rw [inverseEq,inverseEq,read_sub,read_sub,read_mul hi.isolated,read_mul hj.isolated,
      read_one,read_atom,read_atom,ws,wt',map_sub,map_one,map_mul,scale_X,fix,map_one,
      one_mul,a.denom]
  have site : Moves f (ideal α (siteI u s v l)) (ideal α (siteI q t v b)) :=
    base.cons hf dn
  have red : readP α (reducedP q b) = scale f (readP α (reducedP u l)) := by
    rw [reducedP,reducedP,read_prod hj.isolated,read_prod hi.isolated,map_list_prod]
    exact congrArg List.prod a.red
  constructor
  case right =>
    rw [red,← map_pow]
    exact ((site.unitCons hf hk contact') _).mp pow6
  have co := h.codim
  have pa := h.params
  rw [ds,ws] at co
  rw [ds] at pa
  refine ⟨by rw [a.eqs.len,dt,wt',co],by rw [(a.red.append a.rest).len,dt,pa],
    by rw [wt'];exact a.fits,?_,?_,?_,?_,?_⟩
  · exact zeroIdeal.mpr (Moves.le hf (a.eqs.moves hf) site (zeroIdeal.mp h.restrict))
  · exact zeroIdeal.mpr (Moves.le hf base ((a.eqs.moves hf).cons hf dn) (zeroIdeal.mp h.defineChart))
  · intro J hJ sub
    have sub' : ideal α (siteI u s v l) ≤ Ideal.comap (scale f) J :=
      fun x hx => sub ((site x).mp hx)
    obtain ⟨w,hw,hn⟩ := h.etale _ (hJ.comap (scale f)) sub'
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨_,List.mem_cons_self,fun hz => hn ?_⟩
    have len : (l.1.2 ++ l.2.1.1 ++ l.2.1.2).length = 48 := by
      rw [List.append_assoc,List.length_append,pa,co]
    change scale f (readP α (frameJ u s l)) ∈ J
    rw [frameJ,ws]
    have ne : (∏ j : Idx, f j.val) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hf _
    rw [frameJ,wt',jacScale hi.isolated hj.isolated ((a.eqs.append a.red).append a.rest) len,
      mul_comm,scalarMem ne] at hz
    exact hz
  · apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [contact',scalarMem hk]
    exact ((site.cons hf red) _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h.divides)
  intro J hJ sub
  rw [red]
  have kmap := site.unitCons hf hk contact'
  exact h.support (Ideal.comap (scale f) J) (hJ.comap (scale f))
    (fun x hx => sub ((kmap x).mp hx))
end Sites

section Transport
variable [NumberField K] (d : Pairing σ α p m u q s t)
include d
theorem Pairing.sites (fit : ∀ w ∈ t.1.1, Fits (dimQ q+1) w)
    (src : ∀ v ∈ pivots u s, Avoid α (baseI u s v) (R31Transport64.Strong α u s v))
    (v : Pivot) (hv : v ∈ pivots q t) :
    Avoid α (baseI q t v) (R31Transport64.Strong α q t v) := by
  let f := (change m v)⁻¹
  have hf : UnitsAt f := (changeUnit d.nz v).inv
  have fix : f 48 = 1 := by simp [f,change]
  have base := Moves.rev (changeUnit d.nz v) (d.kernel hv)
  let k := m^3 * (lam m v.2)⁻¹^8
  have hk : k ≠ 0 := mul_ne_zero (pow_ne_zero _ d.nz)
    (pow_ne_zero _ (inv_ne_zero (lamUnit d.nz _)))
  have hb : readP α (boundary q v) = C k * scale f (readP α (boundary u v)) := by
    have e := congrArg (scale f) (d.boundaryScale hv)
    rw [show scale f (scale (change m v) _) = _ from undo (changeUnit d.nz v) _,
      map_mul,scale_C] at e
    exact e
  intro J hJ sub
  have sub' : ideal α (baseI u s v) ≤ Ideal.comap (scale f) J :=
    fun x hx => sub ((base x).mp hx)
  obtain ⟨l,⟨g,pow6⟩,avoid⟩ :=
    src v (by rwa [← d.piv]) _ (hJ.comap (scale f)) sub'
  obtain ⟨b,a⟩ := recode d.dst g.1 d.src.hw f
  obtain ⟨fr,six⟩ := moveFrame d.src.hi d.dst d.src.hd d.dim d.src.hw d.width hf fix base hk hb
    g.1 a pow6
  refine ⟨b,⟨(R31Lift65.pointwise d.dst fit d.closure hv).mp fr,six⟩,?_⟩
  rw [a.denom]
  exact avoid
end Transport

/-- A simultaneous width-48 menu. In addition to the tests we retain
the sixth-power support identities and a common finite family of charts. -/
def Menu (α m : K) (q : Request) : Prop :=
  let H := rows q m
  H ≠ [] ∧ H.map inc = shifted (C m) (X 0) (X 1) (X 2) ∧
    R31General64.spanOne α q H ∧
    ∃ h e : Polys, let t : Spec := ((h,e),[],0)
      (∀ z ∈ h, Fits (dimQ q+1) z) ∧ h.map (readP α) = H.map inc ∧ Closure α q t ∧
      widthQ q t = 48 ∧ degreeP (graphP q) = 4 ∧
      (∀ v ∈ pivots q t, Avoid α (baseI q t v) (R31Transport64.Strong α q t v)) ∧
      ∃ (L : Type) (_ : Field L) (τ : RingP K →+* L),
        RingHom.ker τ = ideal α [torusEq q] ∧
        ∃ P : List (Patch L), (∀ v ∈ pivots q t, Covers τ α q t (· ∈ P) v) ∧
          R31Assembly64.Common (reg τ (dimQ q+1)) P

theorem menu [NumberField K] {a : State} (hi : InputData σ α (ask a))
    (hd : dimQ (ask a) = 3) (hl : degreeP (graphP (ask a)) = 4)
    (P : ℕ) (hp : 0 < P) (hm : m ≠ 0)
    (hg : readP α (graphP (ask a)) = C (P : K) * (X 0 - C m) * (1 + X 1) + X 2) :
    Menu α m (ask a) := by
  obtain ⟨u,hu,du,lu,gu,ju⟩ := normalized hi hd P
  have np : (P : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  obtain ⟨s,ds,sites⟩ := normalizedMenu hu du lu np gu ju
  obtain ⟨nn,rowsEq,span⟩ := rowSpan hi.isolated hd m
  obtain ⟨h,fit,eq,e,cl⟩ := one_encoding hi (rows (ask a) m)
  let t : Spec := ((h,e),[],0)
  have pair : Pairing σ α (P : K) m u (ask a) s t := ⟨ds,hi,hd,hl,hg,eq.trans rowsEq,cl,hm⟩
  have all := pair.sites fit sites
  refine ⟨nn,rowsEq,span,h,e,fit,eq,cl,pair.width,hl,all,?_⟩
  apply R31Lift65.simultaneous hi fit cl
  intro v hv J hj sub
  obtain ⟨l,g,ne⟩ := all v hv J hj sub
  exact ⟨l,g.1.1,ne⟩

theorem Menu.localProblem (h : Menu α m q) : LocalProblem α q := by
  obtain ⟨nn,_,span,w,e,fit,eq,cl,_,_,all,_⟩ := h
  refine ⟨rows q m,nn,span,w,fit,eq,e,cl,?_⟩
  intro v hv J hj sub
  obtain ⟨l,g,ne⟩ := all v hv J hj sub
  exact ⟨l,g.1,ne⟩

theorem movingMenu [NumberField K] {M : ℕ} (hi : InputData σ α (movingQ M))
    (hm : 0 < M) : Menu α (M : K) (movingQ M) :=
  menu hi (moving_rank hi).1 (moving_graph hi).1 Moving.P Moving.pos
    (Nat.cast_ne_zero.mpr hm.ne') (moving_graph hi).2.1

theorem positive (f : Solver) (M : ℕ) (hm : 0 < M) (req : Required f (Start M)) :
    Here req := by
  let r := observed req
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ M) := r.input
  exact (movingMenu hi hm).localProblem

theorem otherMoving : OtherMoving := fun f _ _ M hm => positive f M (by omega)

theorem otherRequests (r : Roots) (c : Children) : R31Assembly64.OtherRequests :=
  R31Join65.split_requests otherMoving r c

/-- The normalized construction also applies to the original request at one. -/
theorem atOne : NineInput := by
  intro f _ _
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 1) := r.input
  obtain ⟨hl,hg,hj⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg hj
  exact normalizedNine hi (moving_rank hi).1 hl (Nat.cast_ne_zero.mpr Moving.pos.ne') hg hj

theorem application (r : Roots) (c : Children) (hs : solveSpec) :
    Result ∧ ∃ f : Solver, Partrec f ∧
      (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
        ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
      R31Assembly64.Assembly f ∧ R31Join65.AllAt f ∧ R31Assembly64.Remaining f ∧
      (let r := observed (live_request f 1)
       letI := r.fld
       LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
      (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r) :=
  R31Join65.apply_original atOne (otherRequests r c) hs

theorem endpoint (r : Roots) (c : Children) (hs : solveSpec) : SkolemPositivity.Statement :=
  (application r c hs).1.2.2.2


end R31Shift66
end
