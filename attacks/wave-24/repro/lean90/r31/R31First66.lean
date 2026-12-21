import R31FirstSpec66
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31First66
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Join65
open R31Model59 (ev tangent)
variable {K F R S : Type} [Field K] [Field F] [CommRing R] [CommRing S]
  {α m p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {l : Site}

open Face
variable {i : Face} {c : Bool} {z : ℕ → R}
theorem map_eqns (f : R →+* S) (c : Bool) (m : R) (z : ℕ → R) :
    (eqns c m z).map f = eqns c (f m) (f ∘ z) := by
  cases c <;> simp [eqns,first,second,av,map_ofNat]
theorem map_den (f : R →+* S) (i : Face) (m p : R) (z : ℕ → R) :
    f (den i m p z) = den i (f m) (f p) (f ∘ z) := by
  cases i <;> simp [den,gv,tv,bv,lv,wv,dv,av,map_ofNat]
theorem map_edge (f : R →+* S) (i : Face) (m p : R) (z : ℕ → R) :
    (edge i m p z).map f = edge i (f m) (f p) (f ∘ z) := by
  cases i <;> simp [edge,gv,wv,av,map_ofNat]
theorem map_free (f : R →+* S) (i : Face) (m : R) (z : ℕ → R) :
    (free i m z).map f = free i (f m) (f ∘ z) := by
  cases i <;> simp [free,av]
theorem map_J (f : R →+* S) (i : Face) (m p : R) (z : ℕ → R) :
    f (signedJ i m p z) = signedJ i (f m) (f p) (f ∘ z) := by
  cases i <;> simp [signedJ,tv,bv,lv,dv,map_ofNat]
theorem map_pull (f : R →+* S) (i : Face) (m : R) (z : ℕ → R) :
    f (signedPull i m z) = signedPull i (f m) (f ∘ z) := by
  cases i <;> simp [signedPull,corrected,map_ofNat]

theorem writeFace [NumberField K] (hi : InputData σ α q) (m p : K) (i : Face) :
    ∃ l, WordsAt α m p i l := by
  let x : ℕ → Small K 12 := fun j => X ⟨min j 11,by omega⟩
  choose w fw ew using fun a : Small K 12 => write_small hi.isolated hi.primitive.2 a
  let r := eqns (corrected i) (C m) x
  let b := edge i (C m) (C p) x
  let u := free i (C m) x
  let d := den i (C m) (C p) x
  refine ⟨((w d,r.map w),(b.map w,u.map w),[]),?_,?_,?_,?_,?_⟩
  · rw [ew]
    cases i <;> simp [d,den,gv,tv,bv,lv,wv,av,dv,x,inc,map_ofNat]
  · change (r.map w).map (readP α) = _
    rw [List.map_map,show readP α ∘ w = inc from funext ew]
    cases i <;> simp [r,eqns,corrected,first,second,av,x,inc,map_ofNat]
  · change (b.map w).map (readP α) = _
    rw [List.map_map,show readP α ∘ w = inc from funext ew]
    cases i <;> simp [b,edge,gv,wv,av,x,inc,map_ofNat]
  · change (u.map w).map (readP α) = _
    rw [List.map_map,show readP α ∘ w = inc from funext ew]
    cases i <;> simp [u,free,av,x,inc]
  intro a ha
  simp only [List.mem_cons,List.mem_append] at ha
  rcases ha with rfl|ha|ha|ha
  · exact fw _
  all_goals obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha; exact fw v

def Sol (c : Bool) (m : R) (z : ℕ → R) :=
  z 0 = 1 ∧ z 5 = z 4*z 1 ∧ z 6 = z 4*z 2 ∧ z 7 = z 4*z 3 ∧
    z 9 = z 8*z 1 ∧ z 10 = z 8*z 2 ∧ z 11 = z 8*z 3 ∧
    first c m (z 1) (z 2) (z 3) (z 4) (z 8) = 0 ∧
    second m (z 1) (z 3) (z 4) (z 8) = 0

theorem realizes (a : WordsAt α m p i l) (r : RingP K →+* R) :
    (∀ w ∈ l.1.2, r (readP α w) = 0) ↔ Sol (corrected i) (r (C m)) (r ∘ X) := by
  have h : (∀ w ∈ l.1.2, r (readP α w) = 0) ↔
      ∀ v ∈ (l.1.2.map (readP α)).map r, v = 0 := by simp
  rw [h,a.rows,map_eqns]
  simp [eqns,Sol,sub_eq_zero]

theorem genericRows {a : F} {x : ℕ → F} (hu : x 1 * x 3 ≠ 0) (h0 : x 0 = 1)
    (h : ∀ j ∈ deps, x j * (x 1 * x 3) = rhs a (x 1) (x 2) (x 3) j) :
    Sol c a x := by
  have r4 := h 4 (by decide)
  have r8 := h 8 (by decide)
  simp [rhs,seg,Triple] at r4 r8
  have f : x 3*x 4 = (x 1-a)*(x 2-1) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hu)
    linear_combination r4
  have g : second a (x 1) (x 3) (x 4) (x 8) = 0 := by
    unfold second av
    linear_combination r8 - (a+1)*(x 1-a)*f
  refine ⟨h0,?_,?_,?_,?_,?_,?_,?_,g⟩
  · apply mul_right_cancel₀ hu
    have t := h 5 (by decide)
    simp [rhs,seg,Triple] at t
    linear_combination t - x 1*r4
  · apply mul_right_cancel₀ hu
    have t := h 6 (by decide)
    simp [rhs,seg,Triple] at t
    linear_combination t - x 2*r4
  · apply mul_right_cancel₀ hu
    have t := h 7 (by decide)
    simp [rhs,seg,Triple] at t
    linear_combination t - x 3*r4
  · apply mul_right_cancel₀ hu
    have t := h 9 (by decide)
    simp [rhs,seg,Triple] at t
    linear_combination t - x 1*r8
  · apply mul_right_cancel₀ hu
    have t := h 10 (by decide)
    simp [rhs,seg,Triple] at t
    linear_combination t - x 2*r8
  · apply mul_right_cancel₀ hu
    have t := h 11 (by decide)
    simp [rhs,seg,Triple] at t
    linear_combination t - x 3*r8
  cases c
  · exact sub_eq_zero.mpr f
  apply mul_left_cancel₀ (right_ne_zero_of_mul hu)
  simp only [first,ite_true,mul_zero]
  unfold second at g
  linear_combination 3*a*(x 1-a-1)*f - (x 2-1)*g

theorem inside [NumberField K] (hi : InputData σ α q) (h : SetUp α m q s)
    (a : WordsAt α m p i l) : ideal α l.1.2 ≤ ideal α (baseI q s (0,0)) := by
  obtain ⟨F,k,τ,ht,av⟩ := pivot_fields hi
  have hv := h.sizes.2.2.2
  have hw := h.sizes.2.1
  rcases av s h.2.1 h.2.2.2 _ hv with empty | ⟨r,pt,_⟩
  · rw [(Ideal.eq_top_iff_one _).mpr empty];exact le_top
  have slot0 : slot q (0,0) = 0 := by simp [slot]
  have nrm (j : ℕ) (hj : j < 12) :
      r (X j) * (τ (X 0) * τ (X 2)) = rhs (τ (C m)) (τ (X 0)) (τ (X 1)) (τ (X 2)) j := by
    have n := pt.norm j (hw.symm ▸ hj)
    rw [slot0,U,U,atT,atT,segre hi.isolated h,segre hi.isolated h,natural,natural] at n
    simpa [rhs,seg,Triple] using n
  have hn := pt.hu
  rw [slot0,U,atT,segre hi.isolated h,natural] at hn
  have hu : τ (X 0) * τ (X 2) ≠ 0 := by simpa [rhs,seg,Triple] using hn
  have e0 : r (X 0) = 1 := mul_right_cancel₀ hu (by simpa [rhs,seg,Triple] using nrm 0 (by decide))
  have e1 : r (X 1) = τ (X 0) := mul_right_cancel₀ hu (by
    rw [nrm 1 (by decide)];simp [rhs,seg,Triple,mul_comm])
  have e2 : r (X 2) = τ (X 1) := mul_right_cancel₀ hu (by
    rw [nrm 2 (by decide)];simp [rhs,seg,Triple,mul_comm])
  have e3 : r (X 3) = τ (X 2) := mul_right_cancel₀ hu (by
    rw [nrm 3 (by decide)];simp [rhs,seg,Triple,mul_comm])
  have kill : ∀ w ∈ l.1.2, r (readP α w) = 0 := by
    rw [realizes a]
    apply genericRows _ e0
    · intro j hj
      simp only [Function.comp_apply,e1,e2,e3,pt.co]
      exact nrm j ((by decide : ∀ i ∈ deps, i < 12) j hj)
    · simpa only [Function.comp_apply,e1,e3] using hu
  apply (below_ideal _ _ _).mpr
  intro w hw'
  have fit := a.fits w (List.mem_cons_of_mem _ (List.mem_append_left _ hw'))
  obtain ⟨x,hx⟩ := on_width (α := α) (m := widthQ q s) (hw.symm ▸ fit)
  rw [← hx]
  apply (saturated hi ht h.2.2.2 hv pt.hu pt.co pt.norm).2
  change r (inc x) = 0
  rw [hx,kill w hw']


/- Polynomial charts, with an explicit inverse for the principal factor.
   Only this auxiliary calculation uses an inverse, outside the site words. -/
def pack (x y t u v : R) : ℕ → R := fun j =>
  [1,x,y,t,u,u*x,u*y,u*t,v,v*x,v*y,v*t][j]?.getD 0

theorem pack_map (f : R →+* S) (x y t u v : R) :
    f ∘ pack x y t u v = pack (f x) (f y) (f t) (f u) (f v) := by
  funext j
  have hh : ([1,x,y,t,u,u*x,u*y,u*t,v,v*x,v*y,v*t].map f)[j]?.getD 0 =
      f (pack x y t u v j) := by
    rw [pack,List.getElem?_map]
    cases ([1,x,y,t,u,u*x,u*y,u*t,v,v*x,v*y,v*t] : List R)[j]? <;> simp
  simpa [pack] using hh.symm

def PairOK (m : R) (z : ℕ → R) :=
  z 3*z 4 = (z 1-m)*(z 2-1) ∧ second m (z 1) (z 3) (z 4) (z 8) = 0

theorem segre_pack {a x y t u v : R} (h : PairOK a (pack x y t u v)) (j : ℕ) (hj : j ∈ deps) :
    pack x y t u v j * (x*t) = rhs a x y t j := by
  change t*u = (x-a)*(y-1) ∧ second a x t u v = 0 at h
  obtain ⟨h,g⟩ := h
  unfold second av at g
  have hu : u*(x*t) = (x-a)*x*(y-1) := by linear_combination x*h
  have hv : v*(x*t) = (a+1)*t+(a+1)*(x-a)^2*(y-1)+3*a*(x-a)*(x-a-1) := by
    linear_combination g + (a+1)*(x-a)*h
  simp only [deps,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rhs,seg,Triple,pack]
  · exact hu
  · linear_combination x*hu
  · linear_combination y*hu
  · linear_combination t*hu
  · exact hv
  · linear_combination x*hv
  · linear_combination y*hv
  · linear_combination t*hv

theorem torus_dense [Algebra K R] [IsDomain R] (hi : Isolates (fieldQ q) (σ α))
    (h : SetUp α m q s) {x y t u v : R}
    (hs : PairOK (algebraMap K R m) (pack x y t u v)) (hne : x*y*t ≠ 0) :
    ∀ w ∈ baseI q s (0,0), ev α (pack x y t u v) w = 0 := by
  let D := FractionRing R
  let f := IsScalarTower.toAlgHom K R D
  have hf : Function.Injective f := IsFractionRing.injective R D
  have ht : IsUnit (f x * f y * f t) := by
    rw [← map_mul,← map_mul]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff f hf).mpr hne)
  have g (j : ℕ) (hj : j ∈ deps) :
      pack (f x) (f y) (f t) (f u) (f v) j * (f x*f t) =
      rhs (algebraMap K D m) (f x) (f y) (f t) j := by
    have e := congrArg f (segre_pack hs j hj)
    rw [map_mul,map_mul,← Function.comp_apply (f := f) (g := pack x y t u v),
      show f ∘ pack x y t u v = _ from pack_map f.toRingHom x y t u v] at e
    have hn := natural f.toRingHom (algebraMap K R m) x y t j
    exact e.trans (hn.trans (by simp))
  intro w hw
  apply hf
  rw [map_zero,R31Model59.map_ev,show f ∘ pack x y t u v = _ from pack_map f.toRingHom x y t u v]
  exact from_rows hi h _ rfl ht g w hw

inductive Chart where | one | two | three | four
open Chart
def chart : Face → Chart
  | xt => one
  | btg | bty => two
  | lw | dd => three
  | xb => four

def loc : Chart → R → R → R → R → R
  | Chart.one,_,a,_,c' => a*c'
  | two,m',a,b,_ => (m'+1)*(a-m')*b
  | three,m',a,_,c' => m'+c'*a
  | four,m',a,_,c' => m'+1+c'*a

def form (j : Chart) (m a b c w : R) : ℕ → R :=
  match j with
  | Chart.one =>
    let u := (a-m)*(b-1)*a*w
    let v := ((m+1)*c+(m+1)*(a-m)^2*(b-1)+3*m*(a-m)*(a-m-1))*w
    pack a b c u v
  | two =>
    let u := (b*tv m a c-3*m*(a-m)*(a-m-1))*w
    let y := 1+b*u*((m+1)*b*w)
    pack a y b u c
  | three =>
    let x := m+c*a
    let u := a*(b-1)
    pack x b c u ((m+1+(m+1)*(x-m)*u+3*m*(x-m-1)*a)*w)
  | four =>
    let x := m+1+c*a
    let u := (x-m)*b
    pack x (1+c*b) c u ((m+1+(m+1)*(x-m)*u+3*m*(x-m)*a)*w)

theorem map_loc (f : R →+* S) (j : Chart) (m a b c : R) :
    f (loc j m a b c) = loc j (f m) (f a) (f b) (f c) := by
  cases j <;> simp [loc]
theorem map_form (f : R →+* S) (j : Chart) (m a b c w : R) :
    f ∘ form j m a b c w = form j (f m) (f a) (f b) (f c) (f w) := by
  cases j <;> simp only [form,pack_map,tv,map_add,map_sub,map_mul,map_one,map_pow,map_ofNat]

theorem form_ok (j : Chart) (m a b c w : R) (hw : loc j m a b c * w = 1) :
    PairOK m (form j m a b c w) := by
  cases j <;> simp only [loc] at hw <;> simp [PairOK,form,pack,second,av,tv] <;> constructor
  · linear_combination (a-m)*(b-1)*hw
  · linear_combination ((m+1)*c+3*m*(a-m)*(a-m-1))*hw
  · linear_combination -b*((b*(a*c-(m+1))-3*m*(a-m)*(a-m-1))*w)*hw
  · linear_combination -(b*(a*c-(m+1))-3*m*(a-m)*(a-m-1))*hw
  · ring
  · linear_combination c*(m+1+(m+1)*(c*a)*(a*(b-1))+3*m*(c*a-1)*a)*hw
  · ring
  · linear_combination c*(m+1+(m+1)*(1+c*a)*((1+c*a)*b)+3*m*(1+c*a)*a)*hw


def xyz (z : ℕ → R) := z 1*z 2*z 3
theorem anchor (j : Chart) (m : K) (hk : m+1 ≠ 0) :
    ∃ a b c w : K, loc j m a b c * w = 1 ∧ xyz (form j m a b c w) ≠ 0 := by
  cases j
  · exact ⟨m+1,1,1,(m+1)⁻¹,by simp [loc,xyz,form,pack,hk]⟩
  · exact ⟨m+1,1,1,(m+1)⁻¹,by simp [loc,xyz,form,tv,pack,hk]⟩
  · exact ⟨1,1,1,(m+1)⁻¹,by simp [loc,xyz,form,pack,hk]⟩
  · exact ⟨0,0,1,(m+1)⁻¹,by simp [loc,xyz,form,pack,hk]⟩

theorem specialize_form [Algebra K R] (j : Chart) (a b c w : R)
    (hw : loc j (algebraMap K R m) a b c * w = 1)
    {B : Type} [CommRing B] [Algebra (RingP K) B] [Algebra K B] [IsScalarTower K (RingP K) B]
    [IsLocalization.Away (loc j (C m) (X 0) (X 1) (X 2)) B]
    (v : B) (hv : algebraMap (RingP K) B (loc j (C m) (X 0) (X 1) (X 2)) * v = 1) :
    let t := algebraMap (RingP K) B
    ∃ f : B →ₐ[K] R, f ∘ form j (t (C m)) (t (X 0)) (t (X 1)) (t (X 2)) v =
      form j (algebraMap K R m) a b c w := by
  intro t
  let D : RingP K := loc j (C m) (X 0) (X 1) (X 2)
  let x : ℕ → R := fun i => if i = 0 then a else if i = 1 then b else c
  let g : RingP K →ₐ[K] R := aeval x
  have hg : g D = loc j (algebraMap K R m) a b c := by
    change g.toRingHom _ = _
    rw [show D = _ from rfl,map_loc]
    simp [x,g]
  have hu : IsUnit (g D) := hg.symm ▸ IsUnit.of_mul_eq_one _ hw
  have hgu : ∀ y : Submonoid.powers D, IsUnit (g y.val) := by
    rintro ⟨_,n,rfl⟩
    rw [map_pow];exact hu.pow n
  let f : B →ₐ[K] R := IsLocalization.liftAlgHom hgu
  have hf (r : RingP K) : f (t r) = g r := by
    unfold f t
    rw [IsLocalization.liftAlgHom_apply,IsLocalization.lift_eq]
    rfl
  have hv' : f v = w := by
    apply hu.mul_left_cancel
    rw [← hf,← map_mul,show t D * v = 1 from hv,map_one,hf,hg,hw]
  refine ⟨f,?_⟩
  change f.toRingHom ∘ _ = _
  rw [map_form]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hf,hv']
  simp [g,x]

theorem universal [Algebra K R] (hi : Isolates (fieldQ q) (σ α)) (h : SetUp α m q s)
    (hk : m+1 ≠ 0) (j : Chart) (a b c w : R) (hw : loc j (algebraMap K R m) a b c * w = 1) :
    ∀ r ∈ baseI q s (0,0), ev α (form j (algebraMap K R m) a b c w) r = 0 := by
  let D : RingP K := loc j (C m) (X 0) (X 1) (X 2)
  obtain ⟨a₀,b₀,c₀,w₀,inv₀,nz⟩ := anchor j m hk
  have nd : D ≠ 0 := by
    let x : ℕ → K := fun i => if i = 0 then a₀ else if i = 1 then b₀ else c₀
    have e : eval x D = loc j m a₀ b₀ c₀ := by
      rw [show D = _ from rfl,map_loc]
      simp [x]
    intro h0
    rw [h0,map_zero] at e
    exact (IsUnit.of_mul_eq_one _ inv₀).ne_zero e.symm
  let B := Localization.Away D
  let : IsDomain B := IsLocalization.Away.isDomain B nd
  let t := algebraMap (RingP K) B
  obtain ⟨v,hv⟩ := (show IsUnit (t D) from IsLocalization.Away.algebraMap_isUnit D).exists_right_inv
  let z := form j (t (C m)) (t (X 0)) (t (X 1)) (t (X 2)) v
  obtain ⟨f₀,h₀⟩ := specialize_form (m := m) j a₀ b₀ c₀ w₀ inv₀ v hv
  have hn : xyz z ≠ 0 := by
    intro n
    apply nz
    change _ = form j m a₀ b₀ c₀ w₀ at h₀
    rw [← h₀]
    change f₀ (z 1) * f₀ (z 2) * f₀ (z 3) = 0
    rw [← map_mul,← map_mul,show z 1*z 2*z 3 = 0 from n,map_zero]
  have e : t (C m) = algebraMap K B m := (IsScalarTower.algebraMap_apply K (RingP K) B m).symm
  have ok : PairOK (algebraMap K B m) z := by
    rw [← e]
    apply form_ok
    simpa only [D,map_loc] using hv
  have kill : ∀ r ∈ baseI q s (0,0), ev α z r = 0 := by
    unfold z at *
    cases j <;> exact torus_dense hi h ok hn
  obtain ⟨f,hf⟩ := specialize_form (m := m) j a b c w hw v hv
  intro r hr
  rw [← hf,← R31Model59.map_ev,kill r hr,map_zero]


def Models (j : Chart) (m x y t u v : R) :=
  ∃ a b c w, loc j m a b c * w = 1 ∧ form j m a b c w = pack x y t u v

section Solve
variable {d x y t u v : R}

theorem modelOne (hu : IsUnit (x*t)) (f : t*u = (x-d)*(y-1)) (g : second d x t u v = 0) :
    Models Chart.one d x y t u v := by
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  refine ⟨x,y,t,w,hw,?_⟩
  unfold second av at g
  simp only [form]
  congr 1
  · linear_combination u*hw - x*w*f
  · linear_combination v*hw - w*g - w*(d+1)*(x-d)*f

theorem modelTwo (hk : IsUnit (d+1)) (hb : IsUnit (x-d)) (ht : IsUnit t)
    (f : t*u = (x-d)*(y-1)) (g : second d x t u v = 0) :
    Models two d x y t u v := by
  obtain ⟨w,hw⟩ := ((hk.mul hb).mul ht).exists_right_inv
  refine ⟨x,t,v,w,hw,?_⟩
  unfold second av at g
  have eu : (t*tv d x v-3*d*(x-d)*(x-d-1))*w = u := by
    unfold tv
    linear_combination w*g + u*hw
  simp only [form,eu]
  congr 1
  linear_combination (d+1)*t*w*f + (y-1)*hw

theorem solveUnit {a : R} (ha : IsUnit a) (b : R) : ∃ w, a*w = b := by
  obtain ⟨w,hw⟩ := ha.exists_right_inv
  exact ⟨w*b,by rw [← mul_assoc,hw,one_mul]⟩

theorem modelThree (hh : IsUnit (3*d)) (hx : IsUnit x) (hb : IsUnit (x-d-1))
    (f : first true d x y t u v = 0) (g : second d x t u v = 0) :
    Models three d x y t u v := by
  have hu := hh.mul hb
  obtain ⟨a,ha⟩ := solveUnit hu (av d x u v)
  obtain ⟨w,hw⟩ := hx.exists_right_inv
  have ex : d+t*a = x := by
    apply hu.mul_left_cancel
    unfold second at g
    linear_combination t*ha + g
  have eu : a*(y-1) = u := by
    apply hu.mul_left_cancel
    simp only [first,ite_true] at f
    linear_combination (y-1)*ha - f
  refine ⟨a,y,t,w,by rw [loc,ex,hw],?_⟩
  simp only [form,ex,eu]
  congr 1
  unfold av at ha
  linear_combination w*ha + v*hw

theorem modelFour (hh : IsUnit (3*d)) (hx : IsUnit x) (hb : IsUnit (x-d))
    (f : t*u = (x-d)*(y-1)) (g : second d x t u v = 0) :
    Models four d x y t u v := by
  have hu := hh.mul hb
  obtain ⟨a,ha⟩ := solveUnit hu (av d x u v)
  obtain ⟨b,eb⟩ := solveUnit hb u
  obtain ⟨w,hw⟩ := hx.exists_right_inv
  have ex : d+1+t*a = x := by
    apply hu.mul_left_cancel
    unfold second at g
    linear_combination t*ha + g
  have ey : 1+t*b = y := by
    apply hb.mul_left_cancel
    linear_combination t*eb + f
  refine ⟨a,b,t,w,by rw [loc,ex,hw],?_⟩
  simp only [form,ex,ey,eb]
  congr 1
  unfold av at ha
  linear_combination w*ha + v*hw
end Solve

theorem reverseRows [Algebra K R] (hi : Isolates (fieldQ q) (σ α)) (h : SetUp α m q s)
    (hk : m+1 ≠ 0) (hh : 3*m ≠ 0) {p : R}
    (hz : Sol (corrected i) (algebraMap K R m) z) (hd : IsUnit (den i (algebraMap K R m) p z)) :
    ∀ r ∈ baseI q s (0,0), ev α z r = 0 := by
  obtain ⟨e0,e5,e6,e7,e9,e10,e11,f,g⟩ := hz
  let d := algebraMap K R m
  have h3 : IsUnit (3*d) := by simpa [d,map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (algebraMap K R)
  have h1 : IsUnit (d+1) := by simpa [d] using (isUnit_iff_ne_zero.mpr hk).map (algebraMap K R)
  have hm : Models (chart i) d (z 1) (z 2) (z 3) (z 4) (z 8) := by
    cases i <;> simp only [den,IsUnit.mul_iff] at hd
    · exact modelOne (hd.1.mul hd.2) (sub_eq_zero.mp f) g
    · exact modelTwo h1 hd.1.1.1 hd.1.1.2 (sub_eq_zero.mp f) g
    · exact modelTwo h1 hd.1.1.1 hd.1.1.2 (sub_eq_zero.mp f) g
    · exact modelThree h3 hd.1.1.1 hd.1.1.2 f g
    · exact modelThree h3 hd.1.1 hd.1.2 f g
    · exact modelFour h3 hd.1.1.1.1 hd.1.1.1.2 (sub_eq_zero.mp f) g
  obtain ⟨a,b,c,w,hw,he⟩ := hm
  have kill := universal hi h hk (chart i) a b c w hw
  rw [he] at kill
  intro r hr
  have fit : Fits (widthQ q s) r := by
    rcases List.mem_cons.mp hr with rfl|hr
    · simp [Fits,subP,minusP,atom,unitP,slot,h.sizes.2.1]
    exact (h.2.2.2.1 _ hr).1.1
  rw [h.sizes.2.1] at fit
  refine (R31Model59.ev_bound (fits_clean fit) ?_).trans (kill r hr)
  intro j hj
  interval_cases j <;> simp [pack,e0,e5,e6,e7,e9,e10,e11]


theorem consSub (α : K) (v : Poly) (u : Polys) :
    ideal α u ≤ ideal α (v :: u) := fun x hx => (cons_ideal _ _ _ _).mpr ⟨0,x,hx,by simp⟩

theorem siteUnit (hi : Isolates (fieldQ q) (σ α)) (a : WordsAt α m p i l)
    (r : RingP K →+* R) (n : ℕ)
    (hu : r (readP α (inverseEq (fieldQ q) l.1.1 n)) = 0) :
    IsUnit (den i (r (C m)) (r (C p)) (r ∘ X)) := by
  rw [inverseEq,read_sub,read_mul hi,read_one,a.site,map_sub,map_one,sub_eq_zero,map_mul,map_den] at hu
  exact IsUnit.of_mul_eq_one _ hu

theorem idealEquality [NumberField K] (hi : InputData σ α q) (h : SetUp α m q s)
    (hk : m+1 ≠ 0) (hh : 3*m ≠ 0) (a : WordsAt α m p i l) : Identical α q s l := by
  let t := inverseEq (fieldQ q) l.1.1 (widthQ q s)
  let I := ideal α (t :: l.1.2)
  have back : ideal α (baseI q s (0,0)) ≤ I := by
    let π := Ideal.Quotient.mkₐ K I
    let x := fun j : ℕ => π (X j)
    have hπ : aeval x = π := by apply MvPolynomial.algHom_ext; intro j;rw [aeval_X]
    have hz := (realizes a π.toRingHom).mp (fun _ hw =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (consSub α t _ (gen α hw)))
    have hd := siteUnit hi.isolated a π.toRingHom (widthQ q s)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (gen α List.mem_cons_self))
    apply (below_ideal _ _ _).mpr
    intro w hw
    have e := reverseRows (z := x) (p := π (C p)) hi.isolated h hk hh hz hd w hw
    rw [← Ar.word_map,hπ] at e
    exact Ideal.Quotient.eq_zero_iff_mem.mp e
  have incl {a b : Polys} (h' : ideal α a ≤ ideal α (t :: b)) :
      ideal α (t :: a) ≤ ideal α (t :: b) := by
    apply (below_ideal _ _ _).mpr
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact gen α List.mem_cons_self
    exact h' (gen α hw)
  exact le_antisymm (incl ((inside hi h a).trans (consSub _ _ _))) (incl back)


open Matrix
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
def cols : Fin 5 → Fin 12 := ![1,2,3,4,8]
def last5 : Fin 5 → Fin 12 := fun i => ⟨i.val+7,by omega⟩
def strip {n : ℕ} (M : Mat (n+1) R) (k : Fin (n+1)) : Mat n R :=
  M.submatrix Fin.succ k.succAbove

theorem peel {n : ℕ} (M : Mat (n+1) R) (k : Fin (n+1))
    (h : ∀ i, M i k = if i = 0 then 1 else 0) :
    M.det = (-1)^k.val * (strip M k).det := by
  rw [det_succ_column M k,Finset.sum_eq_single 0]
  · simp [h,strip]
  · intro i _ hi
    simp [h,hi]
  · simp

theorem reduce12 (M : Mat 12 R) (h0 : ∀ j, M 0 j = if j = 0 then 1 else 0)
    (h5 : ∀ r, M r 5 = if r = 1 then 1 else 0)
    (h6 : ∀ r, M r 6 = if r = 2 then 1 else 0)
    (h7 : ∀ r, M r 7 = if r = 3 then 1 else 0)
    (h9 : ∀ r, M r 9 = if r = 4 then 1 else 0)
    (h10 : ∀ r, M r 10 = if r = 5 then 1 else 0)
    (h11 : ∀ r, M r 11 = if r = 6 then 1 else 0) :
    M.det = -(M.submatrix last5 cols).det := by
  have start : M.det = (strip M 0).det := by
    rw [det_succ_row_zero,Finset.sum_eq_single 0]
    · simp [h0,strip]
    · intro j _ hj
      simp [h0,hj]
    · simp
  let M1 := strip M 0
  have a1 : ∀ r, M1 r 4 = if r = 0 then 1 else 0 := by
    intro r
    fin_cases r <;> exact h5 _
  let M2 := strip M1 4
  have a2 : ∀ r, M2 r 4 = if r = 0 then 1 else 0 := by
    intro r
    fin_cases r <;> exact h6 _
  let M3 := strip M2 4
  have a3 : ∀ r, M3 r 4 = if r = 0 then 1 else 0 := by
    intro r
    fin_cases r <;> exact h7 _
  let M4 := strip M3 4
  have a4 : ∀ r, M4 r 5 = if r = 0 then 1 else 0 := by
    intro r
    fin_cases r <;> exact h9 _
  let M5 := strip M4 5
  have a5 : ∀ r, M5 r 5 = if r = 0 then 1 else 0 := by
    intro r
    fin_cases r <;> exact h10 _
  let M6 := strip M5 5
  have a6 : ∀ r, M6 r 5 = if r = 0 then 1 else 0 := by
    intro r
    fin_cases r <;> exact h11 _
  have bot : strip M6 5 = M.submatrix last5 cols := by
    ext r c
    fin_cases c <;> rfl
  rw [start]
  change M1.det = _
  rw [peel M1 4 a1,
    peel M2 4 a2,
    peel M3 4 a3,
    peel M4 5 a4,
    peel M5 5 a5,
    peel M6 5 a6,bot]
  norm_num

/- Oriented column reduction only uses the first row and columns absent
    from the last five equations. In particular the log rows can use column zero. -/
open TrivSqZeroExt
def dir (j : Fin 12) (n : ℕ) : R := if n = j.val then 1 else 0
def dataRows (pull : Bool) (i : Face) (m p : R) (z : ℕ → R) :=
  eqns (corrected i) m z ++
    (if pull then [z 1,z 2,z 3] else edge i m p z ++ free i m z)
def slope (pull : Bool) (i : Face) (m p : R) (z : ℕ → R) (j : Fin 12) (r : ℕ) :=
  ((dataRows pull i (inl m) (inl p) (tangent z (dir j)))[r]?.getD 0).snd

theorem orient (M : Mat 12 R) (pull : Bool) (i : Face) (m p : R) (z : ℕ → R)
    (h : ∀ r j, r.val < 9 ∨ j.val ≠ 0 → M r j = slope pull i m p z j r.val) :
    M.det = -(Matrix.of fun r j : Fin 5 => slope pull i m p z (cols j) (last5 r).val).det := by
  have absent (j : Fin 12) (j1 : j.val ≠ 1) (j2 : j.val ≠ 2) (j3 : j.val ≠ 3)
      (j4 : j.val ≠ 4) (j8 : j.val ≠ 8) (r : Fin 12) (hr : 7 ≤ r.val) :
      slope pull i m p z j r.val = 0 := by
    have en : (dataRows pull i (inl m) (inl p) (tangent z (dir j)))[r.val]? =
        (dataRows pull i (inl m) (inl p) (tangent z (fun _ => 0)))[r.val]? := by
      have d (n) (hn : n ≠ j.val) : tangent z (dir j) n = tangent z (fun _ => 0) n := by
        simp [tangent,dir,hn]
      have e : r.val = 7+(r.val-7) := by omega
      rw [e]
      simp only [dataRows,eqns,List.cons_append,List.nil_append,Nat.add_comm 7,
        List.getElem?_cons_succ,d 1 j1.symm,d 2 j2.symm,d 3 j3.symm,d 4 j4.symm,d 8 j8.symm]
      cases i <;> simp only [edge,free,d 1 j1.symm,d 2 j2.symm,d 3 j3.symm,d 4 j4.symm,d 8 j8.symm]
    rw [slope,en]
    have hzero : dataRows pull i (inl m) (inl p) (tangent z (fun _ => 0)) =
        (dataRows pull i m p z).map (inl : R → DualNumber R) := by
      cases i <;> cases pull <;> simp [dataRows,eqns,first,second,edge,free,gv,wv,av,
        corrected,tangent,← inl_mul,← inl_add,← inl_sub,← inl_one,show (3 : DualNumber R) = inl (3 : R) from rfl]
    rw [hzero,List.getElem?_map]
    cases (dataRows pull i m p z)[r.val]? <;> simp
  have red : M.det = -(M.submatrix last5 cols).det := by
    apply reduce12
    · intro j
      rw [h _ _ (Or.inl (by decide))]
      fin_cases j <;> norm_num [slope,dataRows,eqns,dir]
    all_goals
      intro r
      rw [h _ _ (Or.inr (by decide))]
      by_cases hr : 7 ≤ r.val
      · rw [absent _ (by decide) (by decide) (by decide) (by decide) (by decide) r hr]
        simp [Fin.ext_iff]
        omega
      · have lt : r.val < 7 := by omega
        simp only [Fin.ext_iff]
        interval_cases r.val <;> norm_num [slope,dataRows,eqns,snd_mul,dir]
  rw [red]
  congr 2
  ext r j
  exact h _ _ (Or.inr (by fin_cases j <;> decide))


theorem det5 (M : Mat 5 R) :
    M.det = ((-1)^(2:ℕ) * M 2 0 * ((-1)^(2:ℕ) * M 3 1 * (M 0 2*M 1 3*M 4 4 - M 0 2*M 1 4*M 4 3 - M 0 3*M 1 2*M 4 4 + M 0 3*M 1 4*M 4 2 + M 0 4*M 1 2*M 4 3 - M 0 4*M 1 3*M 4 2) +
  (-1)^(3:ℕ) * M 3 2 * (M 0 1*M 1 3*M 4 4 - M 0 1*M 1 4*M 4 3 - M 0 3*M 1 1*M 4 4 + M 0 3*M 1 4*M 4 1 + M 0 4*M 1 1*M 4 3 - M 0 4*M 1 3*M 4 1) +
  (-1)^(4:ℕ) * M 3 3 * (M 0 1*M 1 2*M 4 4 - M 0 1*M 1 4*M 4 2 - M 0 2*M 1 1*M 4 4 + M 0 2*M 1 4*M 4 1 + M 0 4*M 1 1*M 4 2 - M 0 4*M 1 2*M 4 1) +
  (-1)^(5:ℕ) * M 3 4 * (M 0 1*M 1 2*M 4 3 - M 0 1*M 1 3*M 4 2 - M 0 2*M 1 1*M 4 3 + M 0 2*M 1 3*M 4 1 + M 0 3*M 1 1*M 4 2 - M 0 3*M 1 2*M 4 1) + 0) +
  (-1)^(3:ℕ) * M 2 1 * ((-1)^(2:ℕ) * M 3 0 * (M 0 2*M 1 3*M 4 4 - M 0 2*M 1 4*M 4 3 - M 0 3*M 1 2*M 4 4 + M 0 3*M 1 4*M 4 2 + M 0 4*M 1 2*M 4 3 - M 0 4*M 1 3*M 4 2) +
  (-1)^(3:ℕ) * M 3 2 * (M 0 0*M 1 3*M 4 4 - M 0 0*M 1 4*M 4 3 - M 0 3*M 1 0*M 4 4 + M 0 3*M 1 4*M 4 0 + M 0 4*M 1 0*M 4 3 - M 0 4*M 1 3*M 4 0) +
  (-1)^(4:ℕ) * M 3 3 * (M 0 0*M 1 2*M 4 4 - M 0 0*M 1 4*M 4 2 - M 0 2*M 1 0*M 4 4 + M 0 2*M 1 4*M 4 0 + M 0 4*M 1 0*M 4 2 - M 0 4*M 1 2*M 4 0) +
  (-1)^(5:ℕ) * M 3 4 * (M 0 0*M 1 2*M 4 3 - M 0 0*M 1 3*M 4 2 - M 0 2*M 1 0*M 4 3 + M 0 2*M 1 3*M 4 0 + M 0 3*M 1 0*M 4 2 - M 0 3*M 1 2*M 4 0) + 0) +
  (-1)^(4:ℕ) * M 2 2 * ((-1)^(2:ℕ) * M 3 0 * (M 0 1*M 1 3*M 4 4 - M 0 1*M 1 4*M 4 3 - M 0 3*M 1 1*M 4 4 + M 0 3*M 1 4*M 4 1 + M 0 4*M 1 1*M 4 3 - M 0 4*M 1 3*M 4 1) +
  (-1)^(3:ℕ) * M 3 1 * (M 0 0*M 1 3*M 4 4 - M 0 0*M 1 4*M 4 3 - M 0 3*M 1 0*M 4 4 + M 0 3*M 1 4*M 4 0 + M 0 4*M 1 0*M 4 3 - M 0 4*M 1 3*M 4 0) +
  (-1)^(4:ℕ) * M 3 3 * (M 0 0*M 1 1*M 4 4 - M 0 0*M 1 4*M 4 1 - M 0 1*M 1 0*M 4 4 + M 0 1*M 1 4*M 4 0 + M 0 4*M 1 0*M 4 1 - M 0 4*M 1 1*M 4 0) +
  (-1)^(5:ℕ) * M 3 4 * (M 0 0*M 1 1*M 4 3 - M 0 0*M 1 3*M 4 1 - M 0 1*M 1 0*M 4 3 + M 0 1*M 1 3*M 4 0 + M 0 3*M 1 0*M 4 1 - M 0 3*M 1 1*M 4 0) + 0) +
  (-1)^(5:ℕ) * M 2 3 * ((-1)^(2:ℕ) * M 3 0 * (M 0 1*M 1 2*M 4 4 - M 0 1*M 1 4*M 4 2 - M 0 2*M 1 1*M 4 4 + M 0 2*M 1 4*M 4 1 + M 0 4*M 1 1*M 4 2 - M 0 4*M 1 2*M 4 1) +
  (-1)^(3:ℕ) * M 3 1 * (M 0 0*M 1 2*M 4 4 - M 0 0*M 1 4*M 4 2 - M 0 2*M 1 0*M 4 4 + M 0 2*M 1 4*M 4 0 + M 0 4*M 1 0*M 4 2 - M 0 4*M 1 2*M 4 0) +
  (-1)^(4:ℕ) * M 3 2 * (M 0 0*M 1 1*M 4 4 - M 0 0*M 1 4*M 4 1 - M 0 1*M 1 0*M 4 4 + M 0 1*M 1 4*M 4 0 + M 0 4*M 1 0*M 4 1 - M 0 4*M 1 1*M 4 0) +
  (-1)^(5:ℕ) * M 3 4 * (M 0 0*M 1 1*M 4 2 - M 0 0*M 1 2*M 4 1 - M 0 1*M 1 0*M 4 2 + M 0 1*M 1 2*M 4 0 + M 0 2*M 1 0*M 4 1 - M 0 2*M 1 1*M 4 0) + 0) +
  (-1)^(6:ℕ) * M 2 4 * ((-1)^(2:ℕ) * M 3 0 * (M 0 1*M 1 2*M 4 3 - M 0 1*M 1 3*M 4 2 - M 0 2*M 1 1*M 4 3 + M 0 2*M 1 3*M 4 1 + M 0 3*M 1 1*M 4 2 - M 0 3*M 1 2*M 4 1) +
  (-1)^(3:ℕ) * M 3 1 * (M 0 0*M 1 2*M 4 3 - M 0 0*M 1 3*M 4 2 - M 0 2*M 1 0*M 4 3 + M 0 2*M 1 3*M 4 0 + M 0 3*M 1 0*M 4 2 - M 0 3*M 1 2*M 4 0) +
  (-1)^(4:ℕ) * M 3 2 * (M 0 0*M 1 1*M 4 3 - M 0 0*M 1 3*M 4 1 - M 0 1*M 1 0*M 4 3 + M 0 1*M 1 3*M 4 0 + M 0 3*M 1 0*M 4 1 - M 0 3*M 1 1*M 4 0) +
  (-1)^(5:ℕ) * M 3 3 * (M 0 0*M 1 1*M 4 2 - M 0 0*M 1 2*M 4 1 - M 0 1*M 1 0*M 4 2 + M 0 1*M 1 2*M 4 0 + M 0 2*M 1 0*M 4 1 - M 0 2*M 1 1*M 4 0) + 0) + 0) := by
  have ex (B : Mat 4 R) := Matrix.det_succ_row (n := 3) B 2
  rw [Matrix.det_succ_row (n := 4) M 2]
  simp only [ex,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty]
  simp only [add_zero,add_assoc]
  rfl


set_option maxHeartbeats 16000000 in
theorem minors (pull : Bool) (i : Face) (m p : R) (z : ℕ → R) :
    -(Matrix.of fun r j : Fin 5 => slope pull i m p z (cols j) (last5 r).val).det =
      if pull then signedPull i m z else signedJ i m p z := by
  rw [det5]
  cases pull <;> cases i <;>
    norm_num [Matrix.of_apply,slope,cols,last5,dataRows,eqns,edge,free,first,second,corrected,
      av,gv,wv,lv,bv,dv,tv,signedJ,signedPull,snd_mul,dir,
      show (3 : DualNumber R).snd = 0 from rfl,show (3 : DualNumber R).fst = 3 from rfl] <;> ring


def ordinary (pull : Bool) (l : Site) :=
  l.1.2 ++ if pull then [atom 1,atom 2,atom 3] else l.2.1.1 ++ l.2.1.2
def jacList (pull : Bool) (q : Request) (l : Site) :=
  if pull then l.1.2.map (jac 12) ++ [atom 1,atom 2,atom 3].map (logRow (fieldQ q) 12 (atom 0))
  else (ordinary false l).map (jac 12)

theorem lengths (a : WordsAt α m p i l) :
    l.1.2.length = 9 ∧ (l.2.1.1 ++ l.2.1.2).length = 3 := by
  have u := congrArg List.length a.rows
  have v := congrArg List.length a.branch
  have w := congrArg List.length a.fill
  simp only [List.length_map] at u v w
  rw [List.length_append,u,v,w]
  cases i <;> exact ⟨rfl,rfl⟩

section Diff
variable [Algebra K R]
open R31Model59

theorem directPartial (z : ℕ → R) (a : Poly) (j : Fin 12) :
    ev α z (partialP j.val a) = (ev α (tangent z (dir j)) a).snd := by
  have hy (k : ℕ) (h : 12 ≤ k) : (dir j k : R) = 0 := by simp [dir,show k ≠ j.val by omega]
  rw [differential α z _ hy]
  simp [dir,Fin.val_inj]

theorem readRows (a : WordsAt α m p i l) (z : ℕ → R) (pull : Bool) (j : Fin 12) :
    (ordinary pull l).map (ev α (tangent z (dir j))) =
      dataRows pull i (inl (algebraMap K R m)) (inl (algebraMap K R p)) (tangent z (dir j)) := by
  let t := tangent z (dir j)
  let f := (aeval t : RingP K →ₐ[K] DualNumber R).toRingHom
  have h : ev α t = f ∘ readP α := funext fun w => (Ar.word_map t w).symm
  have he : f ∘ X = t := funext fun _ => aeval_X _ _
  have hc (x : K) : f (C x) = inl (algebraMap K R x) := by
    simp [f,IsScalarTower.algebraMap_apply K R (DualNumber R),TrivSqZeroExt.algebraMap_eq_inl]
  change (ordinary pull l).map (ev α t) = _
  rw [h,← List.map_map,ordinary,List.map_append,a.rows,List.map_append,map_eqns,hc,he]
  cases pull
  · simp only [Bool.false_eq_true,ite_false,List.map_append,a.branch,a.fill,map_edge,
      map_free,hc,he,dataRows];rfl
  · simp [dataRows,read_atom,show ∀ n, f (X n) = t n from fun n => congrFun he n,t]

theorem logEntry (hc : Isolates (fieldQ q) (σ α)) (z : ℕ → R) (h : z 0 = 1)
    (j : Fin 12) (hj : j.val ≠ 0) (b : Poly) :
    row α z (logRow (fieldQ q) 12 (atom 0) b) j.val =
      (ev α (tangent z (dir j)) b).snd := by
  simp [R31Model59.row,getP,logRow,j.isLt,ev_sub,ev_mul hc,directPartial,dir,h,hj.symm]

theorem determinant (hc : Isolates (fieldQ q) (σ α)) (a : WordsAt α m p i l)
    (z : ℕ → R) (hz : z 0 = 1) (pull : Bool) :
    ev α z (detP (fieldQ q) (jacList pull q l)) =
      if pull then signedPull i (algebraMap K R m) z else
        signedJ i (algebraMap K R m) (algebraMap K R p) z := by
  obtain ⟨hlen,hpar⟩ := lengths a
  have len : (jacList pull q l).length = 12 := by
    cases pull <;> simp only [jacList,ordinary,Bool.false_eq_true,ite_false,ite_true,
      List.length_map,List.length_append,List.length_cons,List.length_nil,hlen]
    rw [List.length_append] at hpar
    omega
  rw [eval_det hc z _ 12 len,← minors pull i (algebraMap K R m) (algebraMap K R p) z]
  apply orient
  intro r j h
  rw [slope,← readRows a,List.getElem?_map]
  simp only [Matrix.of_apply]
  have olen : (ordinary pull l).length = 12 := by
    cases pull <;> rw [ordinary,List.length_append,hlen] <;> simp [hpar]
  have ord :
      row α z (((ordinary pull l).map (jac 12))[r.val]?.getD []) j.val =
        (((ordinary pull l)[r.val]?).map (ev α (tangent z (dir j))) |>.getD 0).snd := by
    have hr : r.val < (ordinary pull l).length := olen.symm ▸ r.isLt
    simp [List.getElem?_eq_getElem hr,R31Model59.row,getP,jac,j.isLt,directPartial]
  cases pull
  · exact ord
  by_cases hr : r.val < 9
  · have h1 : r.val < (l.1.2.map (jac 12)).length := by rw [List.length_map,hlen];exact hr
    rw [← ord]
    simp only [jacList,ordinary,ite_true,List.map_append,List.getElem?_append_left h1]
  have hj := h.resolve_left hr
  have h1 : (l.1.2.map (jac 12)).length ≤ r.val := by rw [List.length_map,hlen];omega
  have h2 : l.1.2.length ≤ r.val := by omega
  simp only [jacList,ordinary,ite_true,List.getElem?_append_right h1,List.getElem?_append_right h2,
    List.length_map,List.getElem?_map]
  have h3 : r.val-l.1.2.length < [atom 1,atom 2,atom 3].length := by
    simp only [List.length_cons,List.length_nil];omega
  rw [List.getElem?_eq_getElem h3]
  exact logEntry hc z hz j hj _
end Diff


theorem supportLemma {E B a b f : R} (ha : IsUnit a) (hb : IsUnit b) (hf : f ∣ E)
    (e : B*a = E*f*b) : E ∣ B ∧ B ∣ E^2 := by
  constructor
  · apply ha.dvd_mul_right.mp
    rw [e,mul_assoc]
    exact dvd_mul_right _ _
  have h : B ∣ E*f := hb.dvd_mul_right.mp (e ▸ dvd_mul_right B a)
  rw [sq]
  exact h.trans (mul_dvd_mul_left E hf)

theorem boundaryPair {m p : R} (hh : IsUnit (3*m)) (h : Sol (corrected i) m z)
    (hu : IsUnit (den i m p z)) :
    let E := (edge i m p z).prod
    let B := cut m p z
    E ∣ B ∧ B ∣ E^2 := by
  intro E B
  have g := h.2.2.2.2.2.2.2.2
  unfold second at g
  have eq : gv m p (z 1) (z 2) (z 3) * (3*m*(z 1-m-1)) =
      z 3 * wv m p (z 1) (z 2) (z 4) (z 8) := by
    unfold gv wv
    linear_combination -p*(1+z 2)*g
  cases i <;> simp only [den,IsUnit.mul_iff] at hu
  · apply supportLemma isUnit_one (hu.1.mul hu.2) (one_dvd _)
    simp [B,E,edge,R31Join65.cut,gv]; ring
  · apply supportLemma isUnit_one (hu.1.1.2.mul hu.1.2) (one_dvd _)
    simp [B,E,edge,R31Join65.cut,gv]; ring
  · apply supportLemma isUnit_one (hu.1.1.2.mul hu.1.2) (one_dvd _)
    simp [B,E,edge,R31Join65.cut,gv]; ring
  · apply supportLemma (hh.mul hu.1.1.2) (hu.1.1.1.mul hu.2) (f := z 3)
    · simp [E,edge]
    simp only [B,E,R31Join65.cut,edge,List.prod_cons,List.prod_nil,mul_one]
    unfold gv at eq
    linear_combination z 1*z 2*z 3*eq
  · apply supportLemma (hh.mul hu.1.2) hu.1.1 (f := z 3)
    · simp [E,edge]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    simp only [B,E,R31Join65.cut,edge,List.prod_cons,List.prod_nil,mul_one]
    unfold gv at eq
    linear_combination z 1*z 2*z 3*eq
  · apply supportLemma isUnit_one ((hu.1.1.1.1.mul hu.1.1.2).mul hu.1.2) (one_dvd _)
    simp [B,E,edge,R31Join65.cut,gv]; ring

theorem unitJ {m p : R} (hh : IsUnit (3*m)) (hu : IsUnit (den i m p z)) :
    IsUnit (signedJ i m p z) := by
  cases i <;> simp only [den,IsUnit.mul_iff] at hu
  · exact (hu.1.mul (hu.2.pow 2)).neg
  · exact hu.1.1.2.mul hu.2
  · exact (hu.1.1.2.mul hu.2).neg
  · exact (((hu.1.1.1.mul hh).mul hu.1.1.2).mul hu.1.2).neg
  · exact (((hu.1.1.mul hh).mul hu.1.2).mul hu.2).neg
  · exact ((hu.1.1.1.1.mul hu.1.1.1.2).mul hu.2).neg


theorem signedSite [NumberField K] (hi : InputData σ α q) (h : SetUp α m q s)
    (hh : 3*m ≠ 0) (a : WordsAt α m p i l)
    (B : R31General64.pr K (readP α (boundary q (0,0))) = cut (C m) (C p) X) :
    Signed α m p q s i l := by
  let I := ideal α (siteI q s (0,0) l)
  let A := RingP K ⧸ I
  let r := Ideal.Quotient.mk I
  let z : ℕ → A := r ∘ X
  have hr : aeval z = Ideal.Quotient.mkₐ K I := by
    apply MvPolynomial.algHom_ext;intro j;rw [aeval_X];rfl
  have re (w : Poly) : r (readP α w) = ev α z w := by
    rw [← Ar.word_map,hr];rfl
  have hz : Sol (corrected i) (r (C m)) z :=
    (realizes a r).mp (fun _ hw => Ideal.Quotient.eq_zero_iff_mem.mpr
      (consSub _ _ _ (inside hi h a (gen α hw))))
  have hd := siteUnit hi.isolated a r (widthQ q s)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (gen α List.mem_cons_self))
  have hh' : IsUnit (3*r (C m)) := by
    simpa [map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (r.comp C)
  have fj : r (readP α (frameJ q s l)) = r (signedJ i (C m) (C p) X) := by
    rw [re,map_J,frameJ,h.sizes.2.1,List.append_assoc]
    exact determinant hi.isolated a z hz.1 false
  refine ⟨fj,?_,?_,?_⟩
  · change IsUnit (r _)
    rw [fj,map_J]
    exact unitJ hh' hd
  · change r _ = r _
    have htail : tailY q (0,0) = [atom 1,atom 2,atom 3] := by
      simp [tailY,h.1,slot,show List.range 3 = [0,1,2] from rfl]
    have hstart : y0 q (0,0) = atom 0 := by simp [y0,slot]
    rw [re,map_pull,pullJ,h.sizes.2.1,htail,hstart]
    exact determinant hi.isolated a z hz.1 true
  have eb : r (readP α (boundary q (0,0))) = cut (r (C m)) (r (C p)) z := by
    have eq : r (X 0) = r 1 := hz.1.trans (map_one r).symm
    rw [← R31General64.atRep r 0 1 eq,show R31General64.rep 0 (1 : RingP K) = R31General64.pr K from rfl,B]
    simp [R31Join65.cut,z]
  have er : r (readP α (reducedP q l)) = (edge i (r (C m)) (r (C p)) z).prod := by
    rw [reducedP,read_prod hi.isolated,a.branch,map_list_prod,map_edge]
  change r _ ∣ r _ ∧ r _ ∣ (r _)^2
  rw [eb,er]
  exact boundaryPair hh' hz hd


theorem dvdIdeal {A : Type} [CommRing A] (I J : Ideal A) (sub : I ≤ J) {a b : A}
    (h : Ideal.Quotient.mk I a ∣ Ideal.Quotient.mk I b) (ha : a ∈ J) : b ∈ J := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [← map_mul,← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem] at ht
  simpa using J.add_mem (sub ht) (J.mul_mem_right w ha)

theorem makeFrame (h : SetUp α m q s) (a : WordsAt α m p i l)
    (he : Identical α q s l) (hj : Signed α m p q s i l) :
    Frame α q s (0,0) l := by
  let I := ideal α (siteI q s (0,0) l)
  obtain ⟨_,hu,_,hd,hs⟩ := hj
  obtain ⟨len,par⟩ := lengths a
  have hw := h.sizes.2.1
  unfold Identical at he
  refine ⟨by rw [len,h.1,hw],par.trans h.1.symm,hw.symm ▸ a.fits,?_,?_,?_,?_,?_⟩
  · intro b hb
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← he]
    exact gen α (List.mem_cons_of_mem _ hb)
  · intro b hb
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [he]
    exact gen α (List.mem_cons_of_mem _ hb)
  · intro J hJ sub
    refine ⟨_,List.mem_cons_self,fun bad => ?_⟩
    exact (Ideal.ne_top_iff_one J).mp hJ.ne_top
      (dvdIdeal I J sub (b := 1) hu.dvd bad)
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (dvdIdeal I _ (consSub _ _ _) hd (gen _ List.mem_cons_self))
  intro J hJ sub
  rw [← map_pow] at hs
  exact hJ.mem_of_pow_mem 2 (dvdIdeal I J ((consSub _ _ _).trans sub) hs (sub (gen _ List.mem_cons_self)))

theorem localSite [NumberField K] (hi : InputData σ α q) (h : SetUp α m q s)
    (hk : m+1 ≠ 0) (hh : 3*m ≠ 0) (a : WordsAt α m p i l)
    (B : R31General64.pr K (readP α (boundary q (0,0))) = cut (C m) (C p) X) :
    Identical α q s l ∧ Signed α m p q s i l ∧ Frame α q s (0,0) l ∧ Test α q s (0,0) l := by
  have e := idealEquality hi h hk hh a
  have j := signedSite hi h hh a B
  have fr := makeFrame h a e j
  exact ⟨e,j,fr,(R31Lift65.pointwise hi h.2.1 h.2.2.2 h.sizes.2.2.2).mp fr⟩


section Cover
variable [IsDomain R] {m p : R}
structure Scalars (m p : R) : Prop where
  shift : m ≠ 0
  coeff : m+1 ≠ 0
  h : 3*m ≠ 0
  prime : p ≠ 0
  sum : m+p ≠ 0
  sum2 : 2*m+p ≠ 0
  two : (2 : R) ≠ 0

theorem atZeroX (sc : Scalars m p) (hz : Sol false m z) (hx : z 1 = 0) :
    den btg m p z ≠ 0 ∨ den bty m p z ≠ 0 := by
  have f := hz.2.2.2.2.2.2.2.1
  have g := hz.2.2.2.2.2.2.2.2
  simp only [first,Bool.false_eq_true,ite_false,hx] at f
  unfold second av at g
  rw [hx] at g
  have hb : z 1-m ≠ 0 := by rw [hx,zero_sub];exact neg_ne_zero.mpr sc.shift
  have ht : z 3 ≠ 0 := by
    intro e
    apply mul_ne_zero (mul_ne_zero sc.h (neg_ne_zero.mpr sc.shift)) (neg_ne_zero.mpr sc.coeff)
    rw [e] at g
    linear_combination -g
  by_cases hy : z 2 = 0
  · left
    have ht' : z 3 = -(2*m^2) := by
      rw [hy] at f
      apply mul_left_cancel₀ sc.coeff
      linear_combination -g + (m+1)*m*f
    have hg : gv m p (z 1) (z 2) (z 3) = -m*(2*m+p) := by
      rw [gv,hx,hy,ht'];ring
    have hv : tv m (z 1) (z 8) = -(m+1) := by simp [tv,hx]
    rw [den,hg,hv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb ht) (mul_ne_zero (neg_ne_zero.mpr sc.shift)
      sc.sum2)) (neg_ne_zero.mpr sc.coeff)
  right
  have eb : bv m p (z 1) (z 8) = -(m+1)*m*(m+p) := by
    rw [bv,tv,hx];ring
  rw [den,eb]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb ht) hy)
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr sc.coeff) sc.shift) sc.sum)

theorem atCollision (sc : Scalars m p) (ht : z 3 = 0) (hb : z 1-m = 0) :
    den lw m p z ≠ 0 ∨ den dd m p z ≠ 0 := by
  have hx : z 1 ≠ 0 := (sub_eq_zero.mp hb).symm ▸ sc.shift
  have h1 : z 1-m-1 ≠ 0 := by simp [hb]
  have hl : lv m (z 1) ≠ 0 := by simpa [lv,hb] using sc.h
  by_cases hw : wv m p (z 1) (z 2) (z 4) (z 8) = 0
  · right
    have hy : 1+z 2 ≠ 0 := by
      intro he
      simp [wv,he,hb,sc.h] at hw
    have hd : dv m p (z 1) (z 2) (z 3) ≠ 0 := by
      rw [dv,ht,mul_zero,zero_add]
      exact mul_ne_zero (mul_ne_zero sc.prime hl) hy
    exact mul_ne_zero (mul_ne_zero hx h1) hd
  exact Or.inl (mul_ne_zero (mul_ne_zero (mul_ne_zero hx h1) hl) hw)

theorem atOne (sc : Scalars m p) (hz : Sol false m z) (ht : z 3 = 0)
    (hb : z 1-m = 1) : den xb m p z ≠ 0 := by
  have f := hz.2.2.2.2.2.2.2.1
  have hy : z 2 = 1 := by
    simp only [first,Bool.false_eq_true,ite_false,ht,hb] at f
    linear_combination -f
  have hx : z 1 ≠ 0 := by
    rw [show z 1 = m+1 by linear_combination hb]
    exact sc.coeff
  have hl : lv m (z 1) = 3*m := by rw [lv,hb];ring
  have hg : gv m p (z 1) (z 2) (z 3) = 2*p := by rw [gv,ht,hb,hy];ring
  rw [den,hl,hg,hb,hy,mul_one,mul_one]
  exact mul_ne_zero (mul_ne_zero hx (mul_ne_zero sc.two sc.prime)) sc.h

theorem residue (sc : Scalars m p) (hz : Sol false m z) : ∃ i, den i m p z ≠ 0 := by
  by_cases hx : z 1 = 0
  · rcases atZeroX sc hz hx with h|h
    · exact ⟨btg,h⟩
    exact ⟨bty,h⟩
  by_cases ht : z 3 = 0
  · have g := hz.2.2.2.2.2.2.2.2
    rw [second,ht,zero_mul,zero_sub,neg_eq_zero,mul_assoc] at g
    have b := (mul_eq_zero.mp (show 3*m*((z 1-m)*(z 1-m-1)) = 0 by
      linear_combination g)).resolve_left sc.h
    rcases mul_eq_zero.mp b with hb|hb
    · rcases atCollision sc ht hb with h|h
      · exact ⟨lw,h⟩
      exact ⟨dd,h⟩
    exact ⟨xb,atOne sc hz ht (sub_eq_zero.mp hb)⟩
  exact ⟨xt,mul_ne_zero hx ht⟩
end Cover


theorem numeric [CharZero K] (M : ℕ) (hm : 0 < M) : Scalars (M : K) (Moving.P : K) := by
  have hp := Moving.pos
  exact ⟨Nat.cast_ne_zero.mpr hm.ne',by exact_mod_cast (show M+1 ≠ 0 by omega),
    by exact_mod_cast (show 3*M ≠ 0 by omega),Nat.cast_ne_zero.mpr hp.ne',
    by exact_mod_cast (show M+Moving.P ≠ 0 by omega),
    by exact_mod_cast (show 2*M+Moving.P ≠ 0 by omega),by norm_num⟩

theorem scalars_map [Nontrivial R] (f : K →+* R) (h : Scalars m p) : Scalars (f m) (f p) := by
  have n (a : K) (ha : a ≠ 0) : f a ≠ 0 := (map_ne_zero_iff f f.injective).mpr ha
  exact ⟨n _ h.shift,by simpa using n _ h.coeff,by simpa [map_ofNat] using n _ h.h,
    n _ h.prime,by simpa using n _ h.sum,by simpa [map_ofNat] using n _ h.sum2,
    by simpa [map_ofNat] using n _ h.two⟩

theorem allSix [NumberField K] (hi : InputData σ α q) (h : SetUp α m q s)
    (sc : Scalars m p)
    (B : R31General64.pr K (readP α (boundary q (0,0))) = cut (C m) (C p) X) :
    Six α m p q s := by
  choose L code using writeFace hi m p
  refine ⟨L,fun j => ⟨code j,localSite hi h sc.coeff sc.h (code j) B⟩,?_⟩
  intro J hJ sub
  let r := Ideal.Quotient.mk J
  have hz : Sol false (r (C m)) (r ∘ X) :=
    (realizes (code xt) r).mp (fun _ hw => Ideal.Quotient.eq_zero_iff_mem.mpr
      (sub (inside hi h (code xt) (gen α hw))))
  obtain ⟨j,ne⟩ := residue (scalars_map (r.comp C) sc) hz
  refine ⟨j,fun hj => ne ?_⟩
  have hv : r (readP α (L j).1.1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
  rw [(code j).site,map_den] at hv
  exact hv

theorem direct : Direct := by
  intro K k nf α σ M hm hi s h
  obtain ⟨hl,hg,_⟩ := moving_graph hi
  apply allSix hi h (numeric M hm)
  simpa only [R31General64.pr,R31Join65.cut,R31General64.swing,sub_neg_eq_add]
    using R31General64.contact_eq hi.isolated h.1 hl (Moving.P : K) (M : K) hg

theorem eleven : Remainder12 ↔ Eleven := by
  constructor
  · intro b f hr hp M hm
    dsimp only
    intro h e z v hv hn J hj sub
    exact b f hr hp M hm h e z v hv J hj sub (fun he => (hn he).elim)
  intro b f hr hp M hm
  let r := observed (live_request f M)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ M) := r.input
  dsimp only
  intro h e z
  obtain ⟨L,ok,cov⟩ := direct (by omega) hi _ z
  intro v hv J hj sub _
  by_cases he : v = (0,0)
  · subst v
    obtain ⟨j,ne⟩ := cov J hj sub
    exact ⟨L j,(ok j).2.2.2.2,ne⟩
  exact b f hr hp M hm h e z v hv he J hj sub

theorem target : Target := ⟨direct,eleven⟩
theorem application : Consumer66 :=
  fun n e r c hs => apply_window n (eleven.mpr e) r c hs
theorem strongest : Strong66 :=
  fun n e r c hs => apply_original n (split_requests (moving_other (eleven.mpr e)) r c) hs


/-- Genuine primes outside the old open. Vary the exceptional parameter
    freely at x=m, y=-1, t=0 without changing the presentation or site. -/
theorem collision [NumberField K] (hi : InputData σ α q) (h : SetUp α m q s)
    (sc : Scalars m p) (a : WordsAt α m p lw l) (u : K) :
    ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (baseI q s (0,0)) ≤ J ∧
      X 1 - C m ∈ J ∧ X 2 + 1 ∈ J ∧ X 3 ∈ J ∧ X 4 + C (2*u) ∈ J ∧
      cut (C m) (C p) X ∈ J ∧ readP α l.1.1 ∉ J := by
  let z := form three m u (-1) 0 m⁻¹
  let π := eval z
  have hz : loc three (algebraMap K K m) u (-1) 0 * m⁻¹ = 1 := by simp [loc,sc.shift]
  have kill : ∀ w ∈ baseI q s (0,0), ev α z w = 0 :=
    universal hi.isolated h sc.coeff three u (-1) 0 m⁻¹ hz
  have le : ideal α (baseI q s (0,0)) ≤ RingHom.ker π := by
    apply (below_ideal _ _ _).mpr
    intro w hw
    have he := kill w hw
    rw [← Ar.word_map] at he
    exact he
  refine ⟨RingHom.ker π,RingHom.ker_isPrime π,le,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [RingHom.mem_ker,π,a.site,den,lv,wv,R31Join65.cut,z,form,pack,sc.h,sc.shift]
  all_goals ring

theorem observedSix (f : Solver) (M : ℕ) (hm : 0 < M) :
    let r := observed (live_request f M)
    letI := r.fld
    let q := movingQ M
    let m := (M : r.K)
    let p := (Moving.P : r.K)
    ∃ h e : Polys, let s : Spec := ((h,e),[],0)
      SetUp r.α m q s ∧ widthQ q s = 12 ∧ (pivots q s).length = 12 ∧
      Six r.α m p q s ∧ Avoid r.α (baseI q s (0,0)) (Test r.α q s (0,0)) ∧
      ((∀ v ∈ pivots q s, v ≠ (0,0) → Avoid r.α (baseI q s v) (Test r.α q s v)) →
        Twelve f M) := by
  let r := observed (live_request f M)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ M) := r.input
  obtain ⟨h,e,H,w,n,_,lift⟩ := moving_window f M hm
  have six := direct hm hi _ H
  have cover : Avoid r.α (baseI (movingQ M) ((h,e),[],0) (0,0))
      (Test r.α (movingQ M) ((h,e),[],0) (0,0)) := by
    obtain ⟨L,ok,cov⟩ := six
    intro J hj sub
    obtain ⟨j,ne⟩ := cov J hj sub
    exact ⟨L j,(ok j).2.2.2.2,ne⟩
  refine ⟨h,e,H,w,n,six,cover,fun other => lift ?_⟩
  intro v hv J hj sub _
  by_cases he : v = (0,0)
  · subst v;exact cover J hj sub
  exact other v hv he J hj sub

end R31First66
end
