import R27Refine69Paths

/-! Real lifts, centred exceptional coordinates, and evaluation on the selected affine piece. -/
noncomputable section
namespace R27Germs70
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter R27Lists67 R27Model68 EndCharts64
open R27Refine69 R27Refine69.Paths Blowup60
open scoped Topology Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
attribute [local instance] Seat59.IntegralPlane.smooth Seat59.IntegralPlane.proper
  Seat59.IntegralPlane.integral Seat59.IntegralPlane.project Seat59.IntegralPlane.op
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 6500
local instance : NumberField ground := ⟨⟩

namespace Extension
variable {X Y Z : View}
abbrev realBase := spMap (algebraMap ℚ ℝ)
abbrev space (X : View) := pullback X.π realBase
abbrev down (X : View) : space X ⟶ X.X := pullback.fst _ _
abbrev scalar (X : View) : space X ⟶ sp ℝ := pullback.snd _ _

theorem square (a : Y.X ⟶ X.X) :
    ∃ u : space Y ⟶ space X, IsPullback (down Y) u a (down X) ∧ u ≫ scalar X = scalar Y := by
  have w : (down Y ≫ a) ≫ X.π = scalar Y ≫ realBase := R27Smooth62.ratUnique _ _
  let u : space Y ⟶ space X := pullback.lift _ _ w
  have left : u ≫ down X = down Y ≫ a := pullback.lift_fst _ _ _
  have right : u ≫ scalar X = scalar Y := pullback.lift_snd _ _ _
  have h : IsPullback (down Y) (u ≫ scalar X) (a ≫ X.π) realBase := by
    rw [right,R27Smooth62.ratUnique (a ≫ X.π) Y.π]
    exact IsPullback.of_hasPullback _ _
  exact ⟨u,h.of_bot left.symm (IsPullback.of_hasPullback _ _),right⟩

theorem liftBlow (a : Y.X ⟶ X.X) (I : X.X.IdealSheafData) (h : Blows I a) :
    ∃ u : space Y ⟶ space X, IsPullback (down Y) u a (down X) ∧ u ≫ scalar X = scalar Y ∧
      Blows (I.comap (down X)) u := by
  have : Flat realBase := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (by infer_instance))
  have : Flat (down X) := inferInstanceAs (Flat (pullback.fst X.π realBase))
  have : IsAffineHom (down X) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback X.π realBase).flip (by infer_instance)
  obtain ⟨u,s,b⟩ := square (X := X) (Y := Y) a
  exact ⟨u,s,b,Origin62.Fibre.baseChange h (down X) s⟩

/-- A real chart history still remembers each original closed centre. -/
inductive History : (X Y : View) → (Y.X ⟶ X.X) → Prop where
  | nil (X : View) : History X X (𝟙 _)
  | step {X Y Z : View} (a : Y.X ⟶ X.X) (t : Z.X ⟶ Y.X) (e : Y.i ≫ a = X.i)
      (u : space Y ⟶ space X) (sq : IsPullback (down Y) u a (down X))
      (base : u ≫ scalar X = scalar Y)
      (kind : IsIso a ∨ ∃ p, Place X p ∧ Blows (vanishing {p}) a ∧
        Blows ((vanishing {p}).comap (down X)) u) (tail : History Y Z t) : History X Z (t ≫ a)

theorem extend (h : Chain X Y) (a : Y.X ⟶ X.X) (e : Y.i ≫ a = X.i) : History X Y a := by
  induction h with
  | id X =>
    rw [Paths.unique (X := X) (Y := X) a (𝟙 _) e (Category.comp_id _)]
    exact .nil _
  | @more X Y Z j tail ih =>
    obtain ⟨t,ht⟩ := tail.dom
    have along (b : Y.X ⟶ X.X) (hb : Y.i ≫ b = X.i) : a = t ≫ b :=
      Paths.unique (X := X) (Y := Z) _ _ e (by rw [← Category.assoc,ht,hb])
    rcases j with ⟨⟨b,hb⟩,⟨d,hd⟩⟩|⟨p,hp,b,hb,bl⟩
    · let iso : Y.X ≅ X.X := ⟨b,d,
        Paths.unique (X := Y) (Y := Y) _ _ (by rw [← Category.assoc,hb,hd]) (Category.comp_id _),
        Paths.unique (X := X) (Y := X) _ _ (by rw [← Category.assoc,hd,hb]) (Category.comp_id _)⟩
      obtain ⟨u,s,r⟩ := square (X := X) (Y := Y) b
      rw [along b hb]
      exact .step b t hb u s r (.inl iso.isIso_hom) (ih t ht)
    obtain ⟨u,s,r,c⟩ := liftBlow (X := X) (Y := Y) b _ bl
    rw [along b hb]
    exact .step b t hb u s r (.inr ⟨p,hp,bl,c⟩) (ih t ht)

theorem plane {a : Y.X ⟶ X.X} (h : History X Y a) (y : Y.X) :
    a y ∈ Set.range X.i ↔ y ∈ Set.range Y.i := by
  induction h with
  | nil => rfl
  | @step X Y Z a t e u sq base kind tail ih =>
    rw [Scheme.Hom.comp_apply,← ih]
    constructor
    · rintro ⟨v,hv⟩
      have val : a (Y.i v) = a (t y) := by rw [← Scheme.Hom.comp_apply,e,hv]
      rcases kind with iso|⟨p,hp,b,_⟩
      · exact ⟨v,a.homeomorph.injective val⟩
      have ne : a (t y) ≠ p := fun k => hp.2 ⟨v,hv.trans k⟩
      have bl : Blow X p Y := ⟨hp,a,e,b⟩
      obtain ⟨d,ed,uniq,_⟩ := bl.alone ne
      rw [Paths.unique (X := X) (Y := Y) d a ed e] at uniq
      exact ⟨v,uniq.unique val rfl⟩
    rintro ⟨v,hv⟩
    exact ⟨v,by rw [← hv,← Scheme.Hom.comp_apply,e]⟩

variable {f A B : BinaryPolynomial} {Y₀ : Seat59.Fixed f} {T : Tests}
theorem travel {X : Stage f} {a : X.G.X ⟶ Y₀.G.X} (h : Travel.Path Y₀ X a) :
    Chain (see Y₀.G) (see X.G) := by
  induction h with
  | start => exact .id _
  | @more X a _ s ih =>
    have b : Blow (see X.G) s.p (see s.nextStage.G) :=
      ⟨⟨s.closed,s.out⟩,s.M.a,by change s.nextG.base.ι ≫ s.M.a = _; rw [s.plane];exact s.M.plane,s.M.generic⟩
    exact ih.trans b.chain

theorem actual (past : Chain origin (see Y₀.G)) (U : Selected.Input Y₀ A B T)
    (D : Refinement U) :
    History origin (see D.X.G) (D.g ≫ U.N.a ≫ U.ρ) ∧
    ∀ y : D.X.G.X, D.a y ∉ Set.range Y₀.G.base.ι →
      (D.g ≫ U.N.a ≫ U.ρ) y ∉ Set.range Origin62.model.base.ι := by
  have p : D.X.G.base.ι ≫ D.g ≫ U.N.a ≫ U.ρ = Origin62.model.base.ι := by
    erw [← Category.assoc,D.plane,← Category.assoc,U.N.plane,U.plane]
  have h := extend (past.trans (travel D.path)) _ p
  refine ⟨h,fun y out mem => ?_⟩
  obtain ⟨v,hv⟩ := (plane h y).mp mem
  apply out
  exact ⟨v,by
    change D.X.G.base.ι v = y at hv
    have e : D.X.G.base.ι ≫ D.a = Y₀.G.base.ι := by erw [← D.above,← Category.assoc,D.plane,U.N.plane]
    rw [← hv];exact congrArg (fun g : sp BinaryPolynomial ⟶ Y₀.G.X => g v) e.symm⟩
end Extension

namespace Centre
/-- Over a simple real root, the cofactor isolates that component even from
the non-real conjugates. The open has a unit at the distinguished point. -/
theorem isolate (p : Polynomial ℝ) (r : ℝ) (root : p.eval r = 0)
    (simple : p.derivative.eval r ≠ 0) :
    ∃ q : Polynomial ℝ, q.eval r ≠ 0 ∧ p = (Polynomial.X - Polynomial.C r) * q ∧
      ∀ (A : Type) [CommRing A] [Algebra ℝ A] (x : A),
        Polynomial.aeval x p = 0 → IsUnit (Polynomial.aeval x q) → x = algebraMap ℝ A r := by
  obtain ⟨q,h⟩ := Polynomial.dvd_iff_isRoot.mpr (show p.IsRoot r from root)
  refine ⟨q,?_,h,?_⟩
  · rw [h,Polynomial.derivative_mul] at simple
    simpa using simple
  intro A _ _ x hx unit
  rw [h,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C] at hx
  obtain ⟨d,hd⟩ := unit.exists_right_inv
  apply sub_eq_zero.mp
  simpa only [mul_assoc,hd,mul_one,zero_mul] using congrArg (· * d) hx

/-- On the *actual* local chart, either ordered pair uses a regular
generator. Centre the ratio by its real residue, without lifting any
rational closed point. -/
theorem direction {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℝ A]
    (atR : A →ₐ[ℝ] ℝ) (x y : A) (hx : atR x = 0) (hy : atR y = 0)
    (e : A) (reg : e ∈ A⁰) (ideal : Ideal.span {x,y} = Ideal.span {e}) :
    ∃ (s t : A) (c : ℝ), s ∈ A⁰ ∧ atR s = 0 ∧ atR t = 0 ∧
      Ideal.span {s} = Ideal.span {e} ∧
      ((x = s ∧ y = s * (t + algebraMap ℝ A c)) ∨ (x = s * (t + algebraMap ℝ A c) ∧ y = s)) := by
  have gen (x y : A) (h : Ideal.span {x,y} = Ideal.span {e}) :
      ∃ a b : A, x = e*a ∧ y = e*b ∧ (IsUnit a ∨ IsUnit b) := by
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (show x ∈ Ideal.span {e} by rw [← h]; exact Ideal.subset_span (by simp))
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (show y ∈ Ideal.span {e} by rw [← h]; exact Ideal.subset_span (by simp))
    have m : e ∈ Ideal.span {x,y} := by rw [h];exact Ideal.subset_span (by simp)
    obtain ⟨u,v,eq⟩ := Ideal.mem_span_pair.mp m
    have one : u*a+v*b = 1 := by
      apply (mul_cancel_left_mem_nonZeroDivisors reg).mp
      rw [ha,hb] at eq
      linear_combination eq
    refine ⟨a,b,ha,hb,?_⟩
    by_contra! bad
    have mem : u*a+v*b ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.maximalIdeal A).add_mem ((IsLocalRing.maximalIdeal A).mul_mem_left u bad.1)
        ((IsLocalRing.maximalIdeal A).mul_mem_left v bad.2)
    rw [one] at mem
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr mem)
  have branch (x y a b : A) (ha : x = e*a) (hb : y = e*b) (ua : IsUnit a) :
      ∃ (t : A) (c : ℝ), x ∈ A⁰ ∧ atR t = 0 ∧ Ideal.span {x} = Ideal.span {e} ∧
        y = x * (t + algebraMap ℝ A c) := by
    obtain ⟨d,hd⟩ := ua.exists_right_inv
    let c := atR (d*b)
    refine ⟨d*b - algebraMap ℝ A c,c,by rw [ha]; exact mul_mem reg ua.mem_nonZeroDivisors,?_,?_,?_⟩
    · rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
    · rw [ha,mul_comm,Ideal.span_singleton_mul_left_unit ua]
    rw [sub_add_cancel,ha,hb, mul_assoc,← mul_assoc a,hd,one_mul]
  obtain ⟨a,b,ha,hb,u⟩ := gen x y ideal
  rcases u with ua|ub
  · obtain ⟨t,c,r,k,g,v⟩ := branch x y a b ha hb ua
    exact ⟨x,t,c,r,hx,k,g,.inl ⟨rfl,v⟩⟩
  obtain ⟨t,c,r,k,g,v⟩ := branch y x b a hb ha ub
  exact ⟨y,t,c,r,hy,k,g,.inr ⟨v,rfl⟩⟩

/-- The ratio construction on the real blowup itself. The two parameters
need only generate the centre ideal in the target stalk. -/
theorem onBlow {X Y : Scheme.{0}} (I : X.IdealSheafData) (g : Y ⟶ X) (h : Blows I g)
    (y : Y) [Algebra ℝ (O y)] (ρ : O y →ₐ[ℝ] ℝ)
    (x₁ x₂ : O (g y)) (gen : idealAt I (g y) = Ideal.span {x₁,x₂})
    (zero : ∀ t ∈ idealAt I (g y), ρ ((g.stalkMap y).hom t) = 0) :
    ∃ (s t : O y) (c : ℝ), s ∈ (O y)⁰ ∧ ρ s = 0 ∧ ρ t = 0 ∧
      Ideal.span {s} = idealAt (I.comap g) y ∧
      (((g.stalkMap y).hom x₁ = s ∧ (g.stalkMap y).hom x₂ = s * (t + algebraMap ℝ (O y) c)) ∨
       ((g.stalkMap y).hom x₁ = s * (t + algebraMap ℝ (O y) c) ∧ (g.stalkMap y).hom x₂ = s)) := by
  obtain ⟨e,reg,eq⟩ := Origin62.Division.generator _ h.cartier y
  rw [eq]
  apply direction ρ _ _ (zero x₁ (by rw [gen];exact Ideal.subset_span (by simp)))
    (zero x₂ (by rw [gen];exact Ideal.subset_span (by simp))) e reg
  rw [← eq,Successor63.pull_eq,gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
end Centre

namespace Words
open MvPolynomial
open R27Model68.Chart (ev ι L)
abbrev Pol := R27Model68.Chart.R
def axes (b : Bool) : Axes := ⟨true,b⟩

theorem secondPrime : Prime (ι (X 1)) := by
  have pr : Prime (X 1 : Pol) := X_prime
  have h : Ideal.span {X 1} ≤ Chart.m := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    simp [ev]
  have dis : Disjoint (Chart.D : Set Pol) (Ideal.span {X 1} : Ideal Pol) :=
    Set.disjoint_left.mpr fun _ hu hx => hu (h hx)
  have p := IsLocalization.isPrime_of_isPrime_disjoint Chart.D L _
    ((Ideal.span_singleton_prime pr.ne_zero).mpr pr) dis
  rw [Ideal.map_span,Set.image_singleton] at p
  exact (Ideal.span_singleton_prime ((map_ne_zero_iff ι Chart.injective).mpr pr.ne_zero)).mp p

abbrev params (b : Bool) : R27Lists67.Parameters (axes b) 0 where
  R := L
  x := ι (X 0)
  y := if b then ι (X 1) else 1
  px := .inr Chart.prime
  py := by cases b; exact .inl isUnit_one; exact .inr secondPrime
  val := Chart.val
  cont := Chart.C.cont
  one := Chart.C.one
  mul := Chart.prod
  left := Chart.C.left
  right := by
    cases b
    · exact Chart.C.right
    simpa [axes,Axes.a,ax,ev] using Chart.poly (X 1)

variable {b d : Bool} {p q : Pol}
def supported (b : Bool) (p : Pol) := (params b).Supported (ι p)
theorem product (hp : supported b p) (hq : supported b q) : supported b (p*q) := by
  obtain ⟨m,n,h⟩ := hp
  obtain ⟨i,j,k⟩ := hq
  refine ⟨m+i,n+j,?_⟩
  rw [map_mul,pow_add,pow_add,mul_mul_mul_comm]
  exact mul_dvd_mul h k

theorem unit (h : ev 0 p ≠ 0) : supported b p :=
  ⟨0,0,(IsLocalization.map_units L (⟨p,h⟩ : Chart.D)).dvd⟩

theorem nonzero (hp : supported b p) :
    ∀ᶠ t in 𝓝 (0 : XY), (axes b).ok t → ev t p ≠ 0 := by
  have h : (params b).Vertical (fun t => ev t p) := by
    refine ⟨ι p,1,hp,⟨0,0,one_dvd _⟩,?_⟩
    filter_upwards [Chart.poly p,(params b).one] with t h k _
    rw [k,mul_one]; exact h.symm
  exact live ((params b).verticalUnit h)

theorem vertical (hp : supported b p) : (params b).Vertical (fun t => ev t p) := by
  refine ⟨ι p,1,hp,⟨0,0,one_dvd _⟩,?_⟩
  filter_upwards [Chart.poly p,(params b).one] with t h k _
  rw [k,mul_one]; exact h.symm

theorem inverse (hp : supported b p) : (params b).Vertical (fun t => (ev t p)⁻¹) := by
  refine ⟨1,ι p,⟨0,0,one_dvd _⟩,hp,?_⟩
  filter_upwards [Chart.poly p,(params b).one,nonzero hp] with t h k hn ok
  rw [k]
  rw [h,inv_mul_cancel₀ (hn ok)]

/-- Coordinates at every successive centre are translated to zero. -/
def pairAt (p q : Pol) (t : XY) : XY := (ev t p,ev t q)
structure Tracks (b d : Bool) (p q : Pol) : Prop where
  left : ev 0 p = 0
  right : ev 0 q = 0
  fst : supported b p
  snd : d = true → supported b q
  route : (params b).Route (pairAt p q)

theorem initialTrack (b : Bool) : Tracks b b (X 0) (X 1) := by
  have e : pairAt (X 0) (X 1) = id := by ext <;> simp [pairAt,ev]
  refine ⟨by simp [ev],by simp [ev],⟨1,0,by simp [params]⟩,?_,e.symm ▸ .origin⟩
  rintro rfl
  exact ⟨0,1,by simp [params]⟩

def next (d rev : Bool) (c : ℝ) : Bool := (d || rev) && decide (c = 0)
def order (rev : Bool) (t : XY) := if rev then Prod.swap t else t
def fan (rev : Bool) (c : ℝ) (t : XY) := order rev (t.1,t.1*(t.2+c))
def top (rev : Bool) (c : ℝ) (t : XY) := order rev (t.1⁻¹,t.1⁻¹*(t.2+c))
def sign (rev : Bool) : ℝ := if rev then -1 else 1

theorem shift {g : XY → XY} (h : (params b).Route g) (c : ℝ) :
    (params b).Route (fun t => ((g t).1,(g t).2+c)) := by
  simpa only [sub_neg_eq_add,Function.comp_def,Prod.swap] using
    R27Lists67.Parameters.Route.swap (.shift (-c) (.swap h))

theorem orient {g : XY → XY} (h : (params b).Route g) (rev : Bool) :
    (params b).Route (order rev ∘ g) := by
  cases rev
  · exact h
  exact .swap h

theorem pass {rev : Bool} {c : ℝ} (h : Tracks b (next d rev c) p q) :
    ∃ x y : Pol, Tracks b d x y ∧ pairAt x y = fan rev c ∘ pairAt p q := by
  let r := p*(q+C c)
  have route : (params b).Route (fan rev c ∘ pairAt p q) :=
    orient (.exceptional (shift h.route c) (vertical h.fst)) rev
  have needed (act : d = true ∨ rev = true) : supported b r := by
    apply product h.fst
    by_cases z : c = 0
    · rw [z,map_zero,add_zero]
      apply h.snd
      rcases act with e|e <;> simp [next,e,z]
    exact unit (by rw [map_add,h.right,zero_add]; simpa [ev] using z)
  have zero : ev 0 r = 0 := by simp [r,h.left]
  cases rev
  · have eq : pairAt p r = fan false c ∘ pairAt p q := by
      ext <;> simp [pairAt,r,fan,order,ev]
    exact ⟨p,r,⟨h.left,zero,h.fst,fun e => needed (.inl e),eq.symm ▸ route⟩,eq⟩
  have eq : pairAt r p = fan true c ∘ pairAt p q := by
    ext <;> simp [pairAt,r,fan,order,ev]
  exact ⟨r,p,⟨zero,h.left,needed (.inr rfl),fun _ => h.fst,eq.symm ▸ route⟩,eq⟩

/-- The third index is the signed Jacobian and the fourth the old
infinity equation pulled to the last chart. -/
inductive Trace : Bool → (XY → XY) → (XY → ℝ) → (XY → ℝ) → Prop where
  | start (rev : Bool) (c : ℝ) :
      Trace false (top rev c) (fun t => sign rev * (t.1⁻¹ * turnJ t.1)) Prod.fst
  | more {d r J H} (rev : Bool) (c : ℝ) : Trace d r J H →
      Trace (next d rev c) (r ∘ fan rev c)
        (fun t => J (fan rev c t) * (sign rev * t.1)) (H ∘ fan rev c)

variable {r : XY → XY} {J H : XY → ℝ}

theorem through (word : Trace d r J H) (h : Tracks b d p q) :
    (params b).Route (r ∘ pairAt p q) ∧
    ∃ a, supported b a ∧ (∀ t, H (pairAt p q t) = ev t a) := by
  induction word generalizing p q with
  | start rev c =>
    exact ⟨orient (.exceptional (.reciprocal (shift h.route c) (vertical h.fst))
      (inverse h.fst)) rev,p,h.fst,fun _ => rfl⟩
  | more rev c _ ih =>
    obtain ⟨x,y,t,e⟩ := pass h
    rw [Function.comp_assoc,← e]
    obtain ⟨path,a,s,eq⟩ := ih t
    refine ⟨path,a,s,fun v => ?_⟩
    rw [e] at eq
    exact eq v

theorem route (word : Trace b r J H) :
    (params b).Route r ∧ ∃ a, supported b a ∧ (∀ t, H t = ev t a) := by
  have e : pairAt (X 0) (X 1) = id := by ext <;> simp [pairAt,ev]
  simpa only [e,Function.comp_id,id_eq] using through word (initialTrack b)

theorem monomial (word : Trace b r J H) :
    ∃ (p : Pol) (u : L) (i j : ℕ), (∀ t, H t = ev t p) ∧ IsUnit u ∧
      ι p = u * (params b).x^i * (params b).y^j := by
  obtain ⟨p,h,e⟩ := (route word).2
  obtain ⟨u,i,j,a,k⟩ := (params b).factor h
  exact ⟨p,u,i,j,e,a,k⟩

def Jet (g : XY → XY) (t : XY) (k : ℝ) : Prop :=
  ∃ a : Der, HasFDerivAt g a t ∧ a.det = k

theorem chain {g h : XY → XY} {t : XY} {u v : ℝ} (a : Jet g (h t) u) (b : Jet h t v) :
    Jet (g ∘ h) t (u*v) := by
  obtain ⟨l,hl,rfl⟩ := a
  obtain ⟨k,hk,rfl⟩ := b
  exact ⟨l.comp k,hl.comp t hk,LinearMap.det_comp l.toLinearMap k.toLinearMap⟩

theorem ordered (rev : Bool) (t : XY) : Jet (order rev) t (sign rev) := by
  cases rev
  · exact ⟨ContinuousLinearMap.id ℝ XY,hasFDerivAt_id _,LinearMap.det_id⟩
  obtain ⟨_,_,d,e⟩ := eswap
  exact ⟨d t,(e t).2⟩

theorem blown (t : XY) : Jet blow t t.1 :=
  ⟨_,blowD t,by simp [matDet]⟩

theorem translation (c : ℝ) (t : XY) : Jet (fun u => (u.1,u.2+c)) t 1 := by
  have e : (fun u : XY => (u.1,u.2+c)) = fun u => u + (0,c) := by ext <;> simp
  rw [e]
  exact ⟨_,(hasFDerivAt_id t).add_const (0,c),LinearMap.det_id⟩

theorem fanJet (rev : Bool) (c : ℝ) (t : XY) :
    Jet (fan rev c) t (sign rev * t.1) := by
  have h := chain (blown _) (translation c t)
  rw [mul_one] at h
  exact chain (ordered rev _) h

theorem topJet (rev : Bool) (c : ℝ) (t : XY) (ok : t.1 ≠ 0) :
    Jet (top rev c) t (sign rev * (t.1⁻¹ * turnJ t.1)) := by
  have e : Jet turn (t.1,t.2+c) (turnJ t.1) := ⟨_,turnD _ ok,by simp [matDet]⟩
  have h := chain e (translation c t)
  rw [mul_one] at h
  exact chain (ordered rev _) (chain (blown _) h)

theorem okFan {rev : Bool} {c : ℝ} :
    ∀ᶠ t in 𝓝 (0 : XY), (axes (next d rev c)).ok t → (axes d).ok (fan rev c t) := by
  have active : ∀ᶠ t in 𝓝 (0 : XY), (d = true ∨ rev = true) →
      (axes (next d rev c)).ok t → t.2+c ≠ 0 := by
    by_cases z : c = 0
    · filter_upwards with t h ht
      rcases h with e|e <;> simpa [axes,Axes.a,ax,next,z,e] using ht.2
    have nz : (0 : XY).2+c ≠ 0 := by simpa using z
    filter_upwards [(continuous_snd.add (continuous_const (y := c))).continuousAt.eventually_ne nz]
      with t h _ _ using h
  filter_upwards [active] with t a ok
  have x : t.1 ≠ 0 := ok.1
  cases rev
  · cases d
    · exact ⟨x,one_ne_zero⟩
    exact ⟨x,mul_ne_zero x (a (.inl rfl) ok)⟩
  cases d
  · exact ⟨mul_ne_zero x (a (.inr rfl) ok),one_ne_zero⟩
  exact ⟨mul_ne_zero x (a (.inr rfl) ok),x⟩

theorem signed (word : Trace b r J H) :
    ∀ᶠ t in 𝓝 (0 : XY), (axes b).ok t → (fderiv ℝ r t).det = J t ∧ H t ≠ 0 := by
  suffices h : ∀ᶠ t in 𝓝 (0 : XY), (axes b).ok t → Jet r t (J t) ∧ H t ≠ 0 by
    filter_upwards [h] with t ht ok
    obtain ⟨⟨_,a,k⟩,s⟩ := ht ok
    exact ⟨by rw [a.fderiv,k],s⟩
  induction word with
  | start rev c => exact Eventually.of_forall fun t ok => ⟨topJet rev c t ok.1,ok.1⟩
  | @more d r J H rev c _ ih =>
    have f : Continuous (fan rev c) := by cases rev <;> unfold fan order <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
    have z : fan rev c 0 = 0 := by cases rev <;> ext <;> simp [fan,order]
    have h : Tendsto (fan rev c) (𝓝 0) (𝓝 0) := by
      have tend := f.continuousAt (x := 0)
      unfold ContinuousAt at tend
      rwa [z] at tend
    filter_upwards [h.eventually ih,okFan (d := d) (rev := rev) (c := c)] with t ht o ok
    obtain ⟨a,n⟩ := ht (o ok)
    exact ⟨chain a (fanJet rev c t),n⟩
end Words

namespace Reading
open MvPolynomial Words
open R27Model68.Chart (L ι ev)
variable {F : Type} [Field F] {K : IntermediateField ℚ ℂ}

def substitute (k : ℂ →+* F) (x : Fin 2 → F) : R27Lists67.Poly K →+* F :=
  eval₂Hom (k.comp K.val.toRingHom) x
def evF (k : ℂ →+* F) (x : Fin 2 → F) : Pol →+* F :=
  eval₂Hom (k.comp Complex.ofRealHom) x

/-- Split the coefficients additively. The inductive multiplication
is by a variable, never by taking real parts of a product. -/
theorem split (k : ℂ →+* F) (x : Fin 2 → F) (P : R27Lists67.Poly K) :
    ∃ a b : Pol, (∀ t : XY, evaluate K t P = (ev t a : ℂ) + ev t b * Complex.I) ∧
      substitute k x P = evF k x a + evF k x b * k Complex.I := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C (c:ℂ).re,C (c:ℂ).im,fun t => ?_,?_⟩
    · simp [evaluate,ev]
    simp only [substitute,evF,eval₂Hom_C,RingHom.comp_apply]
    exact (congrArg k (Complex.re_add_im (c:ℂ)).symm).trans (by rw [map_add,map_mul];rfl)
  | add A B ha hb =>
    obtain ⟨a,b,e,h⟩ := ha
    obtain ⟨c,d,f,g⟩ := hb
    refine ⟨a+c,b+d,fun t => ?_,?_⟩
    · rw [map_add,e,f,map_add,map_add,Complex.ofReal_add,Complex.ofReal_add];ring
    rw [map_add,h,g,map_add,map_add];ring
  | mul_X P i ih =>
    obtain ⟨a,b,e,h⟩ := ih
    refine ⟨a*X i,b*X i,fun t => ?_,?_⟩
    · rw [map_mul,e,map_mul,map_mul,Complex.ofReal_mul,Complex.ofReal_mul]
      have z : evaluate K t (X i) = (ev t (X i) : ℂ) := by fin_cases i <;> simp [evaluate,ev]
      rw [z]; ring
    rw [map_mul,h,map_mul,map_mul]
    simp only [substitute,evF,eval₂Hom_X']
    ring

theorem descend (k : ℂ →+* F) (x : Fin 2 → F) (P : R27Lists67.Poly K)
    (f : XY → ℝ) (read : ∀ t, evaluate K t P = (f t : ℂ)) :
    ∃ a : Pol, (∀ t, f t = ev t a) ∧ substitute k x P = evF k x a := by
  obtain ⟨a,b,e,h⟩ := split k x P
  have z (t : XY) : ev t b = 0 := by
    simpa using congrArg Complex.im ((e t).symm.trans (read t))
  have zero : b = 0 := by
    apply MvPolynomial.funext
    intro t
    have d : ![t 0,t 1] = t := by ext i; fin_cases i <;> rfl
    simpa only [ev,d,map_zero] using z (t 0,t 1)
  refine ⟨a,fun t => ?_,?_⟩
  · simpa using congrArg Complex.re ((read t).symm.trans (e t))
  simpa [zero] using h

variable {b : Bool} {r : XY → XY} {k : ℂ →+* F} {x : Fin 2 → F} {j : L →+* F}
def Fraction (b : Bool) (j : L →+* F) (z : F) (f : XY → ℝ) : Prop :=
  ∃ a d : Pol, supported b d ∧ z * j (ι d) = j (ι a) ∧
    ∀ t, ev t d ≠ 0 → f t * ev t d = ev t a

theorem all (hc : ∀ c : ℝ, j (ι (C c)) = k c)
    (vars : ∀ i, Fraction b j (x i) (fun t => ![(r t).1,(r t).2] i)) (a : Pol) :
    Fraction b j (evF k x a) (fun t => ev (r t) a) := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c,1,unit (by simp),?_,fun t _ => ?_⟩
    · simp [evF,hc]
    simp [ev]
  | add A B ha hb =>
    obtain ⟨a,d,h,e,u⟩ := ha
    obtain ⟨a',d',h',e',u'⟩ := hb
    refine ⟨a*d'+a'*d,d*d',product h h',?_,fun t ht => ?_⟩
    · simp only [map_mul,map_add,← e,← e']; ring
    rw [map_mul] at ht
    simp only [map_mul,map_add,← u t (left_ne_zero_of_mul ht),← u' t (right_ne_zero_of_mul ht)]
    ring
  | mul_X A i ha =>
    obtain ⟨a,d,h,e,u⟩ := ha
    obtain ⟨a',d',h',e',u'⟩ := vars i
    refine ⟨a*a',d*d',product h h',?_,fun t ht => ?_⟩
    · have eq : evF k x (X i) = x i := eval₂Hom_X' _ _ _
      simp only [map_mul,eq,← e,← e'];ring
    rw [map_mul] at ht
    have eq : ev (r t) (X i) = ![(r t).1,(r t).2] i := eval_X _
    simp only [map_mul,eq,← u t (left_ne_zero_of_mul ht),← u' t (right_ne_zero_of_mul ht)]
    ring

theorem evaluateFraction {f : XY → ℝ} {z : F} (inj : Function.Injective j)
    (h : Fraction b j z f) :
    (∃ a d : L, j d ≠ 0 ∧ z * j d = j a) ∧
    ∀ a d : L, z * j d = j a → (params b).Ratio f a d := by
  obtain ⟨p,q,s,e,atq⟩ := h
  obtain ⟨m,n,dvd⟩ := s
  have nz : ι q ≠ 0 := by
    intro zero
    rw [zero,zero_dvd_iff] at dvd
    have nx : (params b).x ≠ 0 := Chart.prime.ne_zero
    have ny : (params b).y ≠ 0 := (params b).py.elim IsUnit.ne_zero Prime.ne_zero
    exact mul_ne_zero (pow_ne_zero _ nx) (pow_ne_zero _ ny) dvd
  refine ⟨⟨_,_,(map_ne_zero_iff j inj).mpr nz,e⟩,fun a d ha => ?_⟩
  have eq : a * ι q = d * ι p := inj (by rw [map_mul,map_mul,← ha,← e];ring)
  have supp : supported b q := ⟨m,n,dvd⟩
  filter_upwards [Chart.prod a (ι q),Chart.prod d (ι p),Chart.poly p,Chart.poly q,nonzero supp]
    with t h₁ h₂ hp hq ht ok
  rw [eq,h₂,hp,hq] at h₁
  apply mul_right_cancel₀ (ht ok)
  rw [← h₁,← atq t (ht ok)];ring

open Seat58
variable {S : Scheme.{0}} {T : Tests} {D : Graph.Descent T} {p : S ⟶ Origin62.model.X}
  {H J : XY → ℝ}

/-- Only the two plane coordinates, the graph stalk and the coefficient
extension have to be identified. No indexed reading law is assumed. -/
structure Model (p : S ⟶ Origin62.model.X) (z : S) (b : Bool) (r : XY → XY) (H : XY → ℝ) where
  R : Type
  F : Type
  [ring : CommRing R]
  [loc : IsLocalRing R]
  [field : Field F]
  φ : O z →+* L
  j : L →+* R
  i : R →+* F
  l : Kxy →+* F
  k : ℂ →+* R
  inj : Function.Injective i
  compatible : ∀ t, i (j (φ ((p.stalkMap z).hom t))) = l (Differential.atField Graph.base (p z) t)
  constants : ∀ c : ℝ, j (ι (C c)) = k c
  re : R → L
  one : re 1 = 1
  linear : ∀ x a, re (x * j a) = re x * a
  wall : ∀ t : O (p z), idealAt (show Origin62.model.X.IdealSheafData from R27Initial66.Wall) (p z) = Ideal.span {t} →
    ∀ a : Pol, (∀ u, H u = ev u a) → φ ((p.stalkMap z).hom t) ∣ ι a
  plane : ∀ i₀ : Fin 2, Fraction b (i.comp j) (l (Seat58.inc (X i₀))) (fun t => ![(r t).1,(r t).2] i₀)
attribute [local instance] Model.ring Model.loc Model.field

theorem coordinates (h : Graph.Resolved D p) (z : S) (word : Words.Trace b r J H)
    (M : Model p z b r H) : Nonempty (Graph.Coordinates h z (params b) r) := by
  let x : Fin 2 → M.F := fun i => M.l (Seat58.inc (X i))
  let k := M.i.comp M.k
  let j := M.i.comp M.j
  have ret (a) : M.re (M.j a) = a := by simpa [M.one] using M.linear 1 a
  have inj : Function.Injective j := M.inj.comp (Function.LeftInverse.injective ret)
  have hc (c : ℝ) : j (ι (C c)) = k c := congrArg M.i (M.constants c)
  have read (m) := descend k x (D.P m) (T m) (D.read m)
  have lifted (m : Fin 3) : Fraction b j (substitute k x (D.P m)) (T m ∘ r) := by
    obtain ⟨a,e,eq⟩ := read m
    have u := all (b := b) (r := r) (x := x) hc M.plane a
    have w : T m ∘ r = fun t => ev (r t) a := funext (fun t => e _)
    exact show Fraction b j (substitute k x (D.P m)) (T m ∘ r) by rw [w,eq];exact u
  refine ⟨⟨M.R,M.F,M.φ,M.j,M.i,substitute k x,M.l,M.k.comp D.K.val.toRingHom,
    M.inj,M.compatible,?_,?_,M.re,M.one,M.linear,?_,fun m => (evaluateFraction inj (lifted m)).1,
    fun m => (evaluateFraction inj (lifted m)).2⟩⟩
  · intro P
    have law : (substitute (K := D.K) k x).comp (MvPolynomial.map (algebraMap ℚ D.K)) =
        M.l.comp Seat58.inc := by
      apply MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _)
      intro i
      simp only [RingHom.comp_apply,MvPolynomial.map_X,substitute,eval₂Hom_X',x]
    exact DFunLike.congr_fun law P
  · intro a
    simp [substitute,k]
  intro t ht
  obtain ⟨a,⟨m,n,dvd⟩,eq⟩ := (Words.route word).2
  exact ⟨m,n,(M.wall t ht a eq).trans dvd⟩
end Reading


namespace ComplexChart
open MvPolynomial Words
open R27Model68.Chart (L ι ev)
abbrev B := MvPolynomial (Fin 2) ℂ
abbrev cv (t : XY) : B →+* ℂ := MvPolynomial.eval ![(t.1:ℂ),(t.2:ℂ)]
abbrev m := RingHom.ker (cv 0)
local instance : m.IsPrime := RingHom.ker_isPrime _
abbrev S := Localization.AtPrime m
abbrev incl := algebraMap B S
abbrev inc : Pol →+* B := MvPolynomial.map Complex.ofRealHom
def k : ℂ →+* S := incl.comp C
abbrev i := k Complex.I

theorem val (p : Pol) (t : XY) : cv t (inc p) = (ev t p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [inc,cv,ev]
  | add p q h g => rw [map_add,map_add,h,g,map_add,Complex.ofReal_add]
  | mul_X p j h =>
    rw [map_mul,map_mul,h,map_mul,Complex.ofReal_mul]
    fin_cases j <;> simp [cv,inc,ev]

theorem units (d : Chart.D) : IsUnit ((incl.comp inc) d) := by
  have n : ev 0 d.val ≠ 0 := d.property
  have h : cv 0 (inc d.val) ≠ 0 := by rw [val]; exact_mod_cast n
  exact IsLocalization.map_units S (⟨inc d.val,h⟩ : m.primeCompl)

def j : L →+* S := IsLocalization.lift units
theorem poly (p : Pol) : j (ι p) = incl (inc p) := IsLocalization.lift_eq units p
theorem constants (c : ℝ) : j (ι (C c)) = k c := by rw [poly]; simp [inc,k]

theorem decompose (p : B) : ∃ a b : Pol, p = inc a + inc b * C Complex.I := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c.re,C c.im,?_⟩
    simp only [inc,MvPolynomial.map_C,Complex.ofRealHom_eq_coe]
    rw [← map_mul,← map_add,Complex.re_add_im]
  | add p q h g =>
    obtain ⟨a,b,rfl⟩ := h
    obtain ⟨c,d,rfl⟩ := g
    exact ⟨a+c,b+d,by rw [map_add,map_add];ring⟩
  | mul_X p z h =>
    obtain ⟨a,b,rfl⟩ := h
    refine ⟨a*X z,b*X z,?_⟩
    rw [map_mul,map_mul,show inc (X z) = X z from MvPolynomial.map_X _ _]
    ring

theorem uniquePoly {a b : Pol} (eq : incl (inc a) + incl (inc b) * i = 0) : a = 0 := by
  have inj : Function.Injective incl :=
    IsLocalization.injective S m.primeCompl_le_nonZeroDivisors
  have zero : inc a + inc b * C Complex.I = 0 := inj (by rw [map_add,map_mul,map_zero];exact eq)
  apply MvPolynomial.funext
  intro t
  have h := congrArg (cv (t 0,t 1)) zero
  rw [map_add,map_mul,val,val,eval_C,map_zero] at h
  have d : ![t 0,t 1] = t := by ext z;fin_cases z <;> rfl
  simpa [ev,d] using congrArg Complex.re h

theorem unique {a b : L} (eq : j a + j b * i = 0) : a = 0 := by
  let d := Chart.den a
  let e := Chart.den b
  have ea : a * ι d = ι (Chart.num a) := IsLocalization.sec_spec Chart.D a
  have eb : b * ι e = ι (Chart.num b) := IsLocalization.sec_spec Chart.D b
  have h : incl (inc (Chart.num a * e)) + incl (inc (Chart.num b * d)) * i = 0 := by
    rw [← poly,← poly,map_mul ι,map_mul ι,← ea,← eb]
    simp only [map_mul]
    linear_combination j (ι d) * j (ι e) * eq
  have ne : e ≠ 0 := fun z => Chart.nz b (by rw [show Chart.den b = 0 from z,map_zero])
  have n : Chart.num a = 0 := (mul_eq_zero.mp (uniquePoly h)).resolve_right ne
  have nd : d ≠ 0 := fun z => Chart.nz a (by rw [show Chart.den a = 0 from z,map_zero])
  rw [n,map_zero] at ea
  exact (mul_eq_zero.mp ea).resolve_right ((map_ne_zero_iff _ Chart.injective).mpr nd)

theorem splitPoly (p : B) : ∃ a b : L, incl p = j a + j b * i := by
  obtain ⟨a,b,rfl⟩ := decompose p
  exact ⟨ι a,ι b,by rw [poly,poly,map_add,map_mul];rfl⟩

theorem split (u : S) : ∃ a b : L, u = j a + j b * i := by
  obtain ⟨⟨p,d⟩,e⟩ := IsLocalization.surj m.primeCompl u
  change u * incl d.val = incl p at e
  obtain ⟨c,f,h⟩ := decompose d.val
  have nz : ev 0 (c*c+f*f) ≠ 0 := by
    have ne : cv 0 d.val ≠ 0 := d.property
    rw [h,map_add,map_mul,val,val,eval_C] at ne
    rw [map_add,map_mul,map_mul]
    intro bad
    have a : ev 0 c = 0 := by nlinarith [sq_nonneg (ev 0 f)]
    have b : ev 0 f = 0 := by nlinarith [sq_nonneg (ev 0 c)]
    exact ne (by rw [a,b];simp)
  have un : IsUnit (ι (c*c+f*f)) := IsLocalization.map_units L (⟨_,nz⟩ : Chart.D)
  obtain ⟨v,hv⟩ := un.exists_right_inv
  obtain ⟨a,b,ab⟩ := splitPoly (p*(inc c - inc f * C Complex.I))
  have ii : i*i = -1 := by rw [← map_mul,Complex.I_mul_I,map_neg,map_one]
  have mult : incl d.val * incl (inc c - inc f * C Complex.I) = j (ι (c*c+f*f)) := by
    rw [h,poly]
    simp only [map_add,map_mul,map_sub]
    change (_ + _ * i) * (_ - _ * i) = _
    linear_combination -(incl (inc f))^2 * ii
  rw [map_mul,← e,mul_assoc,mult] at ab
  refine ⟨a*v,b*v,?_⟩
  rw [map_mul,map_mul]
  calc
    u = (u * j (ι (c*c+f*f))) * j v := by rw [mul_assoc,← map_mul,hv,map_one,mul_one]
    _ = _ := by rw [ab];ring

def re (x : S) : L := (split x).choose
theorem retract (x : S) (a b : L) (eq : x = j a + j b * i) : re x = a := by
  obtain ⟨c,h⟩ := (split x).choose_spec
  apply sub_eq_zero.mp
  apply unique (b := c-b)
  rw [map_sub,map_sub]
  change j (re x) - j a + (j c - j b) * i = _
  change x = j (re x) + j c * i at h
  linear_combination eq - h

theorem one : re 1 = 1 := retract _ _ 0 (by simp)
theorem linear (x : S) (a : L) : re (x*j a) = re x * a := by
  obtain ⟨c,h⟩ := (split x).choose_spec
  change x = j (re x) + j c * i at h
  apply retract _ _ (c*a)
  rw [map_mul,map_mul]
  linear_combination j a * h

abbrev emb (A : Type) [CommRing A] [IsDomain A] := algebraMap A (FractionRing A)
theorem faithful (A : Type) [CommRing A] [IsDomain A] : Function.Injective (emb A) :=
  IsFractionRing.injective _ _
theorem extendField {A F : Type} [CommRing A] [IsDomain A] [Field F] (g : A →+* F)
    (h : Function.Injective g) : ∃ f : FractionRing A →+* F, ∀ a, f (emb A a) = g a :=
  ⟨IsFractionRing.lift h,IsFractionRing.lift_algebraMap h⟩
abbrev frac := FractionRing S
abbrev send := emb S
theorem inj : Function.Injective (send.comp j) := by
  have hj : Function.Injective j := (injective_iff_map_eq_zero _).mpr fun a h =>
    unique (b := 0) (by simp [h])
  exact (faithful S).comp hj

def fieldMap : FractionRing L →+* frac := (extendField _ inj).choose
theorem onReal (a : L) : fieldMap (ComplexChart.emb L a) = send (j a) :=
  (extendField _ inj).choose_spec a
end ComplexChart

namespace Reading
open Seat58 MvPolynomial Words
open R27Model68.Chart (L ι ev)
variable {S : Scheme.{0}} {T : Tests} {D : Graph.Descent T} {p : S ⟶ Origin62.model.X}
  {b : Bool} {r : XY → XY} {J H : XY → ℝ}

/-- Purely real local chart identification. -/
structure Anchor (p : S ⟶ Origin62.model.X) (z : S) (b : Bool) (r : XY → XY) (H : XY → ℝ) where
  φ : O z →+* L
  l : Kxy →+* FractionRing L
  compatible : ∀ t, ComplexChart.emb L (φ ((p.stalkMap z).hom t)) =
    l (Differential.atField Graph.base (p z) t)
  wall : ∀ t : O (p z), idealAt (show Origin62.model.X.IdealSheafData from R27Initial66.Wall) (p z) = Ideal.span {t} →
    ∀ a : Pol, (∀ u, H u = ev u a) → φ ((p.stalkMap z).hom t) ∣ ι a
  plane : ∀ i : Fin 2, Fraction b (ComplexChart.emb L)
    (l (Seat58.inc (X i))) (fun t => ![(r t).1,(r t).2] i)

open ComplexChart in
def model {z : S} (a : Anchor p z b r H) : Model p z b r H where
  R := ComplexChart.S
  F := frac
  φ := a.φ
  j := j
  i := send
  l := fieldMap.comp a.l
  k := k
  inj := faithful ComplexChart.S
  compatible t := (onReal _).symm.trans (congrArg fieldMap (a.compatible t))
  constants := constants
  re := re
  one := one
  linear := linear
  wall := a.wall
  plane i := by
    obtain ⟨u,d,hd,e,f⟩ := a.plane i
    refine ⟨u,d,hd,?_,f⟩
    have h := congrArg fieldMap e
    rw [map_mul,onReal,onReal] at h
    exact h
end Reading

namespace Piecewise
variable {R : Type} [CommRing R]

/-- Restrict only points fixed by conjugation. -/
def real (q : R →+* ℂ) (hq : RealPoint q) : R →+* ℝ where
  toFun a := (q a).re
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp
  map_mul' a b := by
    apply Complex.ofReal_injective
    have fixed (a : R) : ((q a).re : ℂ) = q a := Complex.conj_eq_iff_re.mp (hq a)
    rw [Complex.ofReal_mul,fixed,fixed,fixed,map_mul]

theorem factor (q : R →+* ℂ) (hq : RealPoint q) :
    spMap Complex.ofRealHom ≫ spMap (real q hq) = spMap q := by
  have e : Complex.ofRealHom.comp (real q hq) = q := RingHom.ext fun a => Complex.conj_eq_iff_re.mp (hq a)
  unfold spMap
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,e]

variable [Algebra ℚ R]
abbrev Tensor (R : Type) [CommRing R] [Algebra ℚ R] := ℝ ⊗[ℚ] R
def read (a : Tensor R) (y : R →+* ℂ) : ℂ :=
  Algebra.TensorProduct.lift (R := ℚ) (Algebra.ofId ℝ ℂ) y.toRatAlgHom
    (fun _ _ => Commute.all _ _) a

theorem finite (a : Tensor R) : ∃ l : List (ℂ × R), ∀ y, Scalar.read l y = read a y := by
  induction a using TensorProduct.inductionOn with
  | tmul c r => exact ⟨[((c:ℂ),r)],by simp [Scalar.read,read]⟩
  | add a b ha hb =>
    obtain ⟨l,e⟩ := ha
    obtain ⟨m,h⟩ := hb
    refine ⟨l ++ m,fun y => ?_⟩
    rw [show Scalar.read (l++m) y = Scalar.read l y + Scalar.read m y by simp [Scalar.read],e,h]
    exact (map_add _ _ _).symm

theorem continuous (a : Tensor R) : Continuous (read a) := by
  obtain ⟨l,h⟩ := finite a
  rw [← funext h]; exact Scalar.readContinuous l

def coord (a d : Tensor R) (y : R →+* ℂ) : ℝ := (read a y / read d y).re

def point (a b d : Tensor R) (y : R →+* ℂ) : XY := (coord a d y,coord b d y)

theorem regular (a b d : Tensor R) {y : R →+* ℂ} (nz : read d y ≠ 0) :
    ContinuousAt (point a b d) y := by
  have e (p : Tensor R) : ContinuousAt (coord p d) y :=
    Complex.continuous_re.continuousAt.comp (((continuous p).continuousAt).div
      (continuous d).continuousAt nz)
  exact (e a).prodMk (e b)

theorem evaluateReal (a : Tensor R) (y : R →+* ℂ) (h : RealPoint y) :
    ((read a y).re : ℂ) = read a y := by
  induction a using TensorProduct.inductionOn with
  | tmul c r =>
    have e : ((y r).re : ℂ) = y r := Complex.conj_eq_iff_re.mp (h r)
    simp [read,e]
  | add a b ha hb =>
    have e : read (a+b) y = read a y + read b y := map_add _ _ _
    rw [e,Complex.add_re,Complex.ofReal_add,ha,hb]

theorem zeroCoord (a d : Tensor R) (y : R →+* ℂ) (h : RealPoint y) (nz : read d y ≠ 0) :
    coord a d y = 0 ↔ read a y = 0 := by
  have e : ((coord a d y : ℝ) : ℂ) = read a y / read d y := by
    have t := Complex.ofReal_div (read a y).re (read d y).re
    rw [evaluateReal a y h,evaluateReal d y h] at t
    unfold coord
    rw [← t,Complex.ofReal_re]
  rw [← Complex.ofReal_eq_zero,e,div_eq_zero_iff]
  simp [nz]

variable {f : BinaryPolynomial} {s : Surface f}
  (F : LogFrame s) (P : Piece s) (v : InfinitePlace ground)

/-- Section comparisons in the same fibre. Ω is the coordinate two-form.
The first comparison uses the whole-plane normalization. The second
uses a coefficient for the regular logarithmic section in the box. -/
def Match (y : P.R →+* ℂ) (z : Plane) (κ : ℚ) (J a : ℝ) (c : ℂ) : Prop :=
  let p := spMap y ≫ P.i
  let x := supp p
  letI := (Scheme.stalkClosedPointTo p).hom.toAlgebra
  ∃ (hx : x ∈ F.U) (Ω : ℂ ⊗[O x] stalk s.L x),
    (((level f z - s.r : ℝ) : ℂ) ⊗ₜ[O x] germ s.L F.frame x hx) =
      ((J : ℂ) * (κ : ℂ)) • Ω ∧
    (((a : ℂ) * c) ⊗ₜ[O x] germ s.L P.s x (P.inside _)) = (κ : ℂ) • Ω

theorem matchValue {y : P.R →+* ℂ} {z : Plane} (hov : Over P v y z)
    {κ : ℚ} {J a : ℝ} {c d : ℂ} (nd : d ≠ 0) (eq : Match F P y z κ J a (c/d)) :
    ((level f z - s.r : ℝ) : ℂ) * v.embedding (F.a z) * d =
      ((J*a : ℝ) : ℂ) * c * frameValue F P y := by
  let p := spMap y ≫ P.i
  let x := supp p
  let _ := (Scheme.stalkClosedPointTo p).hom.toAlgebra
  obtain ⟨hx,Ω,h₁,h₂⟩ := eq
  rw [mul_smul,← h₂,TensorProduct.smul_tmul',smul_eq_mul] at h₁
  let mapF := (TensorProduct.rid (O x) ℂ).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : ℂ →ₗ[O x] ℂ) (F.b x).toLinearMap)
  have readF (u : ℂ) (m : stalk s.L x) :
      mapF (u ⊗ₜ[O x] m) = (Scheme.stalkClosedPointTo p).hom (F.b x m) * u := by
    simp only [mapF,LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.rid_tmul,LinearMap.id_apply,LinearEquiv.coe_coe]
    rfl
  have h := congrArg mapF h₁
  rw [readF,readF] at h
  have ext : v.embedding (F.a z) = OAI.NumberTheory.Vojta.value F.b F.frame p hx :=
    (congrArg v.embedding (F.coord z)).trans
      (sameValue v.embedding (s.pt z).val p hov.symm F.b F.frame (F.inside z) hx)
  change OAI.NumberTheory.Vojta.value F.b F.frame p hx * _ = frameValue F P y * _ at h
  rw [ext,mul_comm _ (OAI.NumberTheory.Vojta.value _ _ _ _),h,Complex.ofReal_mul]
  field_simp

/-- These data are local to the given affine piece. All tensor functions
share the same ring and all identities use the same point. -/
def Input {S : Scheme.{0}} {T : Tests} {D : Graph.Descent T} {p : S ⟶ Origin62.model.X}
    (_h : Graph.Resolved D p) (g : s.X ⟶ S) (q : P.R →+* ℂ) : Prop :=
  ∃ (_alg : Algebra ℚ P.R) (b : Bool) (r : XY → XY) (J H : XY → ℝ),
    Words.Trace b r J H ∧ Nonempty (Reading.Anchor p (supp ((spMap q ≫ P.i) ≫ g)) b r H) ∧
    ∃ (x y d a e : Tensor P.R) (κ : ℚ), κ ≠ 0 ∧ read d q ≠ 0 ∧ read e q ≠ 0 ∧
      read x q = 0 ∧ read y q = 0 ∧
      ∀ᶠ t in 𝓝 q, RealPoint t →
        (read x t = 0 → read y t = 0 → t = q) ∧
        ∀ z, Over P v t z →
          let u := point x y d t
          (Words.axes b).ok u ∧ r u = Area58.start.p z ∧
          Match F P t z κ (J u) (((Words.axes b).a u).1 * ((Words.axes b).a u).2) (read a t / read e t)

theorem localAt {S : Scheme.{0}} {T : Tests} {D : Graph.Descent T} {p : S ⟶ Origin62.model.X}
    (h : Graph.Resolved D p) (g : s.X ⟶ S) (q : P.R →+* ℂ) (realq : RealPoint q)
    (data : Input F P v h g q) : Graph.Local h g F P v q := by
  obtain ⟨alg,b,r,J,H,w,⟨M⟩,x,y,d,a,e,κ,_,nd,ne,xq,yq,laws⟩ := data
  let u := point x y d
  have z : u q = 0 := Prod.ext ((zeroCoord x d q realq nd).mpr xq) ((zeroCoord y d q realq nd).mpr yq)
  have lim : Tendsto u (𝓝 q) (𝓝 0) := by rw [← z];exact regular x y d nd
  obtain ⟨l,hl⟩ := finite a
  obtain ⟨m,hm⟩ := finite e
  refine ⟨Words.axes b,0,Words.params b,r,u,l,m,(Words.route w).1,Reading.coordinates h _ w (Reading.model M),
    z,by rw [hm];exact ne,?_⟩
  filter_upwards [laws,(continuous d).continuousAt.eventually_ne nd,
    (continuous e).continuousAt.eventually_ne ne,lim.eventually (Words.signed w)] with t ht dt et jet
  refine ⟨regular x y d dt,?_,?_⟩
  · intro rt eq
    exact (ht rt).1 ((zeroCoord x d t rt dt).mp (congrArg Prod.fst eq))
      ((zeroCoord y d t rt dt).mp (congrArg Prod.snd eq))
  intro j hov
  obtain ⟨ok,map,matchEq⟩ := (ht (liftReal hov)).2 j hov
  refine ⟨ok,map,?_⟩
  rw [hl,hm,volume,(jet ok).1]
  exact matchValue F P v hov et matchEq
end Piecewise

section SelectedSamples
variable {f A B : BinaryPolynomial} {Y : Seat59.Fixed f} {T : Tests}

def At (geom : Paths.Geometry Y) (one : Y.G.B = 1) (s : Selected.Start Y)
    (U : Selected.Input Y A B T) : Prop :=
  let D := (geom.2 A B T U).choose
  let W := Selected.tuple (Travel.carry Y one s.1 s.2 D.path)
  ∀ big : Big D.X.G.π D.X.bundle, let X : Surface f := ⟨Travel.area D.X,big⟩
    let F := Seat59.comparison X W.W W.atlas W.metric
    ∀ (L : Boxes X) (v : InfinitePlace ground) (i : L.I) (q : (L.P i).R →+* ℂ),
      q ∈ (L.P i).K → supp ((spMap q ≫ (L.P i).i) ≫ D.a) ∉ R27Tail65.Affine.U Y.G.base.ι →
      (∀ z₀, ∃ᶠ y in 𝓝 q, ∃ z, Over (L.P i) v y z ∧ z ≠ z₀) →
      Extension.History origin (see D.X.G) (D.g ≫ U.N.a ≫ U.ρ) →
      supp ((spMap q ≫ (L.P i).i) ≫ D.g ≫ U.N.a ≫ U.ρ) ∉ Set.range Origin62.model.base.ι →
      ∀ qR : (L.P i).R →+* ℝ, spMap Complex.ofRealHom ≫ spMap qR = spMap q →
      Piecewise.Input F (L.P i) v U.resolved D.g q

theorem chartAt (hist : Chain origin (see Y.G)) (geom : Paths.Geometry Y) (one : Y.G.B = 1)
    (s : Selected.Start Y) (U : Selected.Input Y A B T) (data : At geom one s U) :
    Paths.ChartAt geom one s U := by
  let D := (geom.2 A B T U).choose
  obtain ⟨history,outside⟩ := Extension.actual hist U D
  intro big X F L v i q hq out lim
  have real := limitReal lim
  have off : D.a (supp (spMap q ≫ (L.P i).i)) ∉ Set.range Y.G.base.ι := by
    rintro ⟨w,hw⟩
    exact out ⟨w,trivial,hw⟩
  exact Piecewise.localAt F (L.P i) v U.resolved D.g q real
    (data big L v i q hq out lim history (outside _ off) (Piecewise.real q real) (Piecewise.factor q real))

def Pieces (Y : Seat59.Fixed f) : Prop :=
  ∀ (geom : Paths.Geometry Y) (s : Selected.Start Y) (h : SimultaneousAt Y) (_ : Y.big) (G : Area58.Lattice),
    Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 →
    elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (Area58.start.p z),plain B (Area58.start.p z)) = G.p z) →
    let make := (Selected.inputs Y s h A B).choose_spec.choose_spec
    (∀ o : OrbitList (axesList f A B), At geom h.1 s (make _ o).choose) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
        Coefficients D → ∀ o : OrbitList (productList f A B D), At geom h.1 s (make _ o).choose

theorem charts (tails : R27Canonical64.Tails) (work : OnChoice tails (@Pieces)) :
    OnChoice tails (@Paths.Charts) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf geom s h big G reach A B k hk el same
  have hist := Paths.past tails cap f hf ns ng np nb nm cl gi cmp sm sf
  obtain ⟨a,b⟩ := work cap f hf ns ng np nb nm cl gi cmp sm sf geom s h big G reach A B k hk el same
  exact ⟨fun o => chartAt hist geom h.1 s _ (a o),
    fun D ht hr hc he co o => chartAt hist geom h.1 s _ (b D ht hr hc he co o)⟩
end SelectedSamples
end R27Germs70
end
