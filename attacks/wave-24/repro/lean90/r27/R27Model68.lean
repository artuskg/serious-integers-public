import R27Lists67BaseChange
noncomputable section
namespace R27Model68
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Canonical64 R27Terminal63 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Seat54 R27Lists67
open scoped Topology Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 5500
local instance : NumberField ground := ⟨⟩

open Origin62 Blowup60
attribute [local instance] Seat59.IntegralPlane.smooth Seat59.IntegralPlane.proper
  Seat59.IntegralPlane.integral Seat59.IntegralPlane.project Seat59.IntegralPlane.op
variable {f : BinaryPolynomial}

def centreIdeal (Q : BinaryPolynomial) : Origin62.model.X.IdealSheafData :=
  if h : 0 < Q.totalDegree then (Origin62.projective61 Q h).1.Z else ⊤

theorem centreAway (Q : BinaryPolynomial) (w : sp BinaryPolynomial) :
    model.base.ι w ∉ (centreIdeal Q).support := by
  by_cases h : 0 < Q.totalDegree
  · erw [centreIdeal,dite_eq_left h]
    exact fun u => (projective61 Q h).1.infinity _ u ⟨w,rfl⟩
  erw [centreIdeal,dite_eq_right h,(Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl]
  exact id

theorem stalkProd {S : Scheme.{0}} (I J : S.IdealSheafData) (z : S) :
    idealAt (I * J) z = idealAt I z * idealAt J z := by
  obtain ⟨U,h,hz,_⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : S.Opens) from trivial)
  erw [idealAt_affine _ _ ⟨U,h⟩ hz,Scheme.IdealSheafData.ideal_mul,Pi.mul_apply,Ideal.map_mul,
    idealAt_affine I _ ⟨U,h⟩ hz,idealAt_affine J _ ⟨U,h⟩ hz]

/-- A regular principal product over a local domain has principal factors. -/
theorem splitProd {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    (I J : Ideal R) {e : R} (ne : e ≠ 0) (eq : I * J = Ideal.span {e}) :
    (∃ a, a ≠ 0 ∧ I = Ideal.span {a}) ∧ (∃ b, b ≠ 0 ∧ J = Ideal.span {b}) := by
  let m := IsLocalRing.maximalIdeal R
  have div (x) (hx : x ∈ I) (y) (hy : y ∈ J) : e ∣ x*y :=
    Ideal.mem_span_singleton.mp (eq ▸ Ideal.mul_mem_mul hx hy : x*y ∈ Ideal.span {e})
  have ex : ∃ x ∈ I, ∃ y ∈ J, ∃ u : R, IsUnit u ∧ x*y = e*u := by
    by_contra! no
    have lt : I*J ≤ Ideal.span {e} * m := by
      apply Ideal.mul_le.mpr
      intro x hx y hy
      obtain ⟨u,hu⟩ := div x hx y hy
      rw [hu]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton e))
        (show u ∈ m from fun h => no x hx y hy u h hu)
    rw [eq] at lt
    obtain ⟨t,ht,he⟩ := Ideal.mem_span_singleton_mul.mp
      (lt (Ideal.subset_span (Set.mem_singleton e)))
    exact ht (isUnit_iff_exists_inv.mpr ⟨1,by
      rw [mul_one]; exact mul_left_cancel₀ ne (by rw [mul_one];exact he)⟩)
  obtain ⟨x,hx,y,hy,u,hu,hxy⟩ := ex
  have nxy : x*y ≠ 0 := hxy.symm ▸ mul_ne_zero ne hu.ne_zero
  have nx := left_ne_zero_of_mul nxy
  have ny := right_ne_zero_of_mul nxy
  have d : x*y ∣ e := by
    rw [hxy]
    exact mul_dvd_mul_left _ (show u ∣ 1 from hu.dvd) |>.trans (by simp)
  refine ⟨⟨x,nx,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hx)⟩,
    ⟨y,ny,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hy)⟩⟩
  · intro a ha
    exact Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_right ny).mp (d.trans (div a ha y hy)))
  intro b hb
  exact Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_left nx).mp (d.trans (div x hx b hb)))

/-- A single proper modification of both the chosen compactification and its
integral model. We keep the morphisms, not just an abstract isomorphism of fibres. -/
structure Joint (G : Seat59.IntegralPlane) (I : G.X.IdealSheafData) where
  S : Scheme.{0}
  T : Scheme.{0}
  a : S ⟶ G.X
  p : T ⟶ G.Y
  j : S ⟶ T
  w : sp BinaryPolynomial ⟶ S
  v : sp (Seat58.OpenPlane G.B) ⟶ T
  proper : IsProper a
  project : IsProper p
  generic : Blows I a
  integral : Blows (I.map G.j) p
  square : IsPullback j a p G.j
  rational : IsPullback (𝟙 _) w G.base.ι a
  whole : IsPullback (𝟙 _) v G.u p
  openQ : IsOpenImmersion w
  openZ : IsOpenImmersion v
  domain : AlgebraicGeometry.IsIntegral S
  total : AlgebraicGeometry.IsIntegral T
  dim : topologicalKrullDim S = 2
  plane : w ≫ a = G.base.ι
  compare : spMap (Seat58.genericPlane G.pos) ≫ v = w ≫ j

theorem joint (G : Seat59.IntegralPlane) (total : AlgebraicGeometry.IsIntegral G.Y)
    (I : G.X.IdealSheafData) (off : ∀ w, G.base.ι w ∉ I.support) : Nonempty (Joint G I) := by
  have noeth := LocallyOfFiniteType.isLocallyNoetherian G.p
  have fj := Fibre.flatGeneric G
  have aj := Fibre.affineGeneric G
  have zunit : (I.map G.j).comap G.u = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_map]
    have dis : G.j '' (I.support : Set G.X) ⊆ (Set.range G.u)ᶜ := by
      rintro _ ⟨x,hx,rfl⟩ h
      obtain ⟨w,rfl⟩ := G.base.inside x h
      exact off w hx
    have cl := closure_minimal dis G.u.isOpenEmbedding.isOpen_range.isClosed_compl
    exact bot_unique (fun y hy => (cl hy ⟨y,rfl⟩).elim)
  let i : sp BinaryPolynomial ⟶ G.X := G.base.ι
  have hi : IsOpenImmersion i := G.base.openPlane
  have qunit : I.comap i = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    exact bot_unique (fun w hw => (off w hw).elim)
  obtain ⟨r⟩ := Global.field G.u (Seat58.inc.comp (Seat58.genericPlane G.pos))
    ((IsFractionRing.injective _ _).comp (Global.injectPlane _))
  obtain ⟨t⟩ := Global.field i Seat58.inc (IsFractionRing.injective _ _)
  obtain ⟨T,p,hp,b⟩ := Global.construct r (I.map G.j)
  obtain ⟨v,hv,sv⟩ := unchangedOpen b G.u zunit
  let sq := IsPullback.of_hasPullback p G.j
  have c := Fibre.baseChange b G.j sq
  rw [Fibre.recover] at c
  let S := pullback p G.j
  let a : S ⟶ G.X := pullback.snd p G.j
  let j : S ⟶ T := pullback.fst p G.j
  have ha : IsProper a := MorphismProperty.of_isPullback (P := @IsProper) sq hp
  obtain ⟨w,hw,sw⟩ := unchangedOpen c i qunit
  have plane : w ≫ a = G.base.ι := sw.w.symm.trans (Category.id_comp _)
  have alg : IsDomain (Seat58.OpenPlane G.B) :=
    Function.Injective.isDomain (Seat58.genericPlane G.pos) (Global.injectPlane _)
  refine ⟨⟨S,T,a,p,j,w,v,ha,hp,c,b,sq,sw,sv,hw,hv,Integral.integral t c sw,
    Integral.integral r b sv,Integral.dimension t c w (a ≫ G.π),plane,?_⟩⟩
  let d := spMap (Seat58.genericPlane G.pos)
  have h : (I.map G.j).comap (d ≫ G.u) = ⊤ := by
    rw [Scheme.IdealSheafData.comap_comp,zunit,Scheme.IdealSheafData.comap_top]
  apply (b.universal (d ≫ G.u) (.inl h)).unique
  · rw [Category.assoc,sv.w.symm,Category.id_comp]
  rw [Category.assoc,show j ≫ p = a ≫ G.j from sq.w,← Category.assoc,plane]
  exact G.base.square.symm

def baseNet (A B f : BinaryPolynomial) := centreIdeal A * centreIdeal B * centreIdeal f

theorem simultaneous (G : Seat59.IntegralPlane) (total : AlgebraicGeometry.IsIntegral G.Y)
    (ρ : G.X ⟶ model.X) (plane : G.base.ι ≫ ρ = model.base.ι) (A B f : BinaryPolynomial) :
    Nonempty (Joint G ((baseNet A B f).comap ρ)) := by
  apply joint G total
  intro w
  rw [baseNet,Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_mul,
    Scheme.IdealSheafData.support_mul]
  change ¬ ((ρ (G.base.ι w) ∈ (centreIdeal A).support ∨
    ρ (G.base.ι w) ∈ (centreIdeal B).support) ∨ ρ (G.base.ι w) ∈ (centreIdeal f).support)
  erw [← Scheme.Hom.comp_apply,plane]
  exact not_or.mpr ⟨not_or.mpr ⟨centreAway A w,centreAway B w⟩,centreAway f w⟩

variable {G : Seat59.IntegralPlane} {ρ : G.X ⟶ model.X} {A B : BinaryPolynomial}

theorem splitThree {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    (F : BinaryPolynomial → Ideal R) {e : R} (ne : e ≠ 0)
    (he : F A * F B * F f = Ideal.span {e}) (Q : BinaryPolynomial) (hq : Q ∈ [A,B,f]) :
    ∃ u, u ≠ 0 ∧ F Q = Ideal.span {u} := by
  obtain ⟨⟨u,nu,hu⟩,hf⟩ := splitProd _ _ ne he
  obtain ⟨ha,hb⟩ := splitProd _ _ nu hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with h|h|h
  · rw [h]; exact ha
  · rw [h]; exact hb
  rw [h]; exact hf

theorem principal (M : Joint G ((baseNet A B f).comap ρ)) (Q : BinaryPolynomial)
    (hq : Q ∈ [A,B,f]) (z : M.S) : ∃ e : O z, e ≠ 0 ∧
      idealAt ((centreIdeal Q).comap (M.a ≫ ρ)) z = Ideal.span {e} := by
  have := M.domain
  obtain ⟨e,reg,he⟩ := Division.generator _ M.generic.cartier z
  rw [← Scheme.IdealSheafData.comap_comp,Successor63.pull_eq] at he
  change Ideal.map ((M.a ≫ ρ).stalkMap z).hom
    (idealAt (centreIdeal A * centreIdeal B * centreIdeal f) ((M.a ≫ ρ) z)) = Ideal.span {e} at he
  rw [stalkProd,stalkProd,Ideal.map_mul,Ideal.map_mul] at he
  rw [Successor63.pull_eq]
  exact splitThree (fun P => Ideal.map ((M.a ≫ ρ).stalkMap z).hom
    (idealAt (centreIdeal P) ((M.a ≫ ρ) z))) (nonZeroDivisors.ne_zero reg) he Q hq

theorem primitive {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] (r : Fin 2 → R)
    {e : R} (ne : e ≠ 0) (h : Ideal.span (Set.range r) = Ideal.span {e}) :
    ∃! d : Fin 2 → R, (∀ i, r i = e * d i) ∧ (IsUnit (d 0) ∨ IsUnit (d 1)) := by
  have div (i) : e ∣ r i := Ideal.mem_span_singleton.mp
    (h ▸ (show r i ∈ Ideal.span (Set.range r) from Ideal.subset_span ⟨i,rfl⟩))
  choose d hd using div
  refine ⟨d,⟨hd,?_⟩,fun b hb => funext fun i =>
    mul_left_cancel₀ ne ((hb.1 i).symm.trans (hd i))⟩
  have pair : Set.range r = {r 0,r 1} := by
    ext z
    simp only [Set.mem_range,Fin.exists_fin_two,Set.mem_insert_iff,Set.mem_singleton_iff,eq_comm]
  have mem : e ∈ Ideal.span (Set.range r) := by rw [h]; exact Ideal.subset_span rfl
  rw [pair] at mem
  obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp mem
  have hu : IsUnit (a*d 0+b*d 1) := by
    rw [show a*d 0+b*d 1 = 1 by
      apply mul_left_cancel₀ ne
      rw [mul_one]
      rw [hd,hd] at eq
      exact (show e * (a * d 0 + b * d 1) = a * (e * d 0) + b * (e * d 1) by ring).trans eq]
    exact isUnit_one
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).imp
    isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right

def Normalized {Q : BinaryPolynomial} (x : State Q) {S : Scheme.{0}} (a : S ⟶ x.G.X)
    (z : S) (e : O z) : Prop :=
  ∀ b : stalk x.L (a z) ≃ₗ[O (a z)] O (a z), ∃! d : Fin 2 → O z,
    (∀ i, (a.stalkMap z).hom (b (germ x.L (x.s i) (a z) trivial)) =
      e * d i) ∧ (IsUnit (d 0) ∨ IsUnit (d 1))

theorem normalize {Q : BinaryPolynomial} (x : State Q) {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (a : S ⟶ x.G.X) (z : S) (e : O z) (ne : e ≠ 0)
    (h : idealAt (x.Z.comap a) z = Ideal.span {e}) : Normalized x a z e := by
  intro b
  apply primitive _ ne
  rw [Successor63.pull_eq,Successor.allFrames x _ b,Ideal.map_span,← Set.range_comp] at h
  exact h

/-- Exact orders on the selected base (zero for the unit ideal) and a
primitive pair in every frame upstairs. The product graph can be singular. -/
theorem ordered (M : Joint G ((baseNet A B f).comap ρ)) (Q : BinaryPolynomial)
    (hq : Q ∈ [A,B,f]) (pos : 0 < Q.totalDegree) (z : M.S) :
    let x := (projective61 Q pos).1
    let p := M.a z
    let H := idealAt ((centreIdeal Q).comap ρ) p
    (∃ k : ℕ, H ≤ IsLocalRing.maximalIdeal (O p)^k ∧
      ¬ H ≤ IsLocalRing.maximalIdeal (O p)^(k+1)) ∧
    ∃ e : O z, e ≠ 0 ∧ idealAt ((centreIdeal Q).comap (M.a ≫ ρ)) z = Ideal.span {e} ∧
      Normalized x (M.a ≫ ρ) z e := by
  intro x p H
  have := M.domain
  have := LocallyOfFiniteType.isLocallyNoetherian G.π
  obtain ⟨e,ne,he⟩ := principal M Q hq z
  refine ⟨?_,e,ne,he,?_⟩
  · have hn : H ≠ ⊥ := by
      intro h
      rw [Scheme.IdealSheafData.comap_comp,Successor63.pull_eq] at he
      change Ideal.map _ H = _ at he
      rw [h,Ideal.map_bot] at he
      exact ne (Ideal.span_singleton_eq_bot.mp he.symm)
    by_cases le : H ≤ IsLocalRing.maximalIdeal (O p)
    · obtain ⟨k,_,lo,hi⟩ := sharpOrder H hn le
      exact ⟨k,lo,hi⟩
    exact ⟨0,by simp,by simpa⟩
  have hc : centreIdeal Q = (projective61 Q pos).1.Z := by
    unfold centreIdeal
    exact dite_eq_left pos
  rw [hc] at he
  exact normalize x (M.a ≫ ρ) z e ne he

namespace Chart
open MvPolynomial
abbrev R := MvPolynomial (Fin 2) ℝ
def ev (t : XY) : R →+* ℝ := MvPolynomial.eval ![t.1,t.2]
theorem ct (p : R) : Continuous (fun t => ev t p) := by
  have c : Continuous (fun t : XY => ![t.1,t.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    exact continuous_snd
  exact (MvPolynomial.continuous_eval p).comp c
abbrev m := RingHom.ker (ev 0)
local instance : m.IsPrime := RingHom.ker_isPrime _
abbrev D := m.primeCompl
abbrev L := Localization.AtPrime m
abbrev ι := algebraMap R L
abbrev num (a : L) := (IsLocalization.sec D a).1
abbrev den (a : L) : R := (IsLocalization.sec D a).2.val
def val (a : L) (t : XY) := ev t (num a) / ev t (den a)

theorem nz (a : L) : ev 0 (den a) ≠ 0 := (IsLocalization.sec D a).2.property

theorem injective : Function.Injective ι :=
  IsLocalization.injective L m.primeCompl_le_nonZeroDivisors

theorem vrep (a : L) (p d : R) (nd : ev 0 d ≠ 0) (eq : a * ι d = ι p) :
    ∀ᶠ t in 𝓝 (0 : XY), val a t = ev t p / ev t d := by
  have h : num a * d = p * den a := by
    apply injective
    rw [map_mul,map_mul,← IsLocalization.sec_spec D a,← eq,mul_right_comm]
  filter_upwards [(ct (den a)).continuousAt.eventually_ne (nz a),
    (ct d).continuousAt.eventually_ne nd] with t hu hv
  exact (div_eq_div_iff hu hv).mpr (by rw [← map_mul,← map_mul,h])

theorem poly (p : R) : ∀ᶠ t in 𝓝 (0 : XY), val (ι p) t = ev t p := by
  simpa only [map_one,div_one] using vrep (ι p) p 1 (by simp) (by simp)

theorem prod (a b : L) :
    ∀ᶠ t in 𝓝 (0 : XY), val (a*b) t = val a t * val b t := by
  have nd : ev 0 (den a * den b) ≠ 0 := by rw [map_mul];exact mul_ne_zero (nz a) (nz b)
  have h : a*b * ι (den a * den b) = ι (num a * num b) := by
    rw [map_mul,map_mul,mul_mul_mul_comm,IsLocalization.sec_spec D a,IsLocalization.sec_spec D b]
  filter_upwards [vrep _ _ _ nd h] with t ht
  rw [ht,map_mul,map_mul,← div_mul_div_comm]; rfl

theorem prime : Prime (ι (X 0)) := by
  have hh : Prime (X 0 : R) := X_prime
  have h : Ideal.span {X 0} ≤ m := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    simp [ev]
  have dis : Disjoint (D : Set R) (Ideal.span {X 0} : Ideal R) :=
    Set.disjoint_left.mpr fun _ hu hx => hu (h hx)
  have p := IsLocalization.isPrime_of_isPrime_disjoint D L _
    ((Ideal.span_singleton_prime hh.ne_zero).mpr hh) dis
  rw [Ideal.map_span,Set.image_singleton] at p
  exact (Ideal.span_singleton_prime ((map_ne_zero_iff ι injective).mpr hh.ne_zero)).mp p

def edge : Axes := ⟨true,false⟩
def C : R27Lists67.Parameters edge 0 where
  R := L
  x := ι (X 0)
  y := 1
  px := .inr prime
  py := .inl isUnit_one
  val := val
  cont a := (ct (num a)).continuousAt.div (ct (den a)).continuousAt (nz a)
  one := by simpa using poly 1
  mul := prod
  left := by simpa [ev,edge,Axes.a,ax] using poly (X 0)
  right := by simpa [edge,Axes.a,ax] using poly 1

abbrev g := turn ∘ (id : XY → XY)

theorem route : C.Route g := by
  refine .reciprocal .origin ⟨C.x,1,⟨1,0,by simp⟩,⟨0,0,one_dvd _⟩,?_⟩
  filter_upwards [C.left,C.one] with t h k _
  rw [h,k,mul_one]
  rfl

theorem pencil (h : XY → ℝ) (p : R) (d : ℕ) (unit : ev 0 p ≠ 0 ∨ d = 0)
    (clear : ∀ t : XY, t.1 ≠ 0 → h t * t.1^d = ev t p) : C.Pencil h := by
  refine ⟨ι p,C.x^d,?_,⟨d,0,by simp⟩,?_⟩
  · rcases unit with u|rfl
    · exact .inl (IsLocalization.map_units L (⟨p,u⟩ : D))
    exact .inr (by rw [pow_zero]; exact isUnit_one)
  filter_upwards [poly p,C.powers C.x d,C.left] with t hp hd hx ok
  rw [hd,hx]
  exact (clear t ok.1).trans hp.symm

abbrev X₀ : BinaryPolynomial := X 0
abbrev X₁ : BinaryPolynomial := X 1
def sumSq : BinaryPolynomial := X₀^2 + X₁^2
theorem third : C.Pencil (plain sumSq ∘ g) := by
  apply pencil _ (1 + X 1 ^ 2 * X 0 ^ 2) 2 (.inl (by simp [ev]))
  intro t ht
  simp [ev,plain,Faces59.readAt,liftRat,sumSq,X₀,X₁,g,turn]
  field_simp

theorem axesFor (Q : BinaryPolynomial) (hq : C.Pencil (plain Q ∘ g)) :
    ∀ i, C.Pencil (axesList Q X₁ X₀ i ∘ g) := by
  intro i
  fin_cases i
  · apply pencil _ (X 1) 0 (.inr rfl)
    intro t _
    simp [ev,plain,Faces59.readAt,liftRat,X₁,axesList,g,turn]
  · apply pencil _ 1 1 (.inl (by simp))
    intro t ht
    simp [ev,plain,Faces59.readAt,liftRat,X₀,axesList,g,turn,ht]
  exact hq

theorem shiftedFor (Q : BinaryPolynomial) (hq : C.Pencil (plain Q ∘ g)) (D : PairData)
    (ht : D.t = 0) : ∀ i, C.Pencil (productList Q X₁ X₀ D i ∘ g) := by
  let a : R := X 1 * X 0 - MvPolynomial.C D.c - MvPolynomial.C D.r * X 0
  let b : R := X 1 * X 0 - MvPolynomial.C D.c'
  have ha : ev 0 a ≠ 0 := by simp [a,ev,D.ic.ne_zero]
  have hb : ev 0 b ≠ 0 := by simp [b,ev,D.ic'.ne_zero]
  intro i
  fin_cases i
  · apply pencil _ (a*b) 2 (.inl (by rw [map_mul]; exact mul_ne_zero ha hb))
    intro t hn
    simp [a,b,ev,plain,Faces59.readAt,liftRat,X₀,X₁,productList,R27Plane65.pair,g,turn,ht]
    field_simp
  · apply pencil _ b 1 (.inl hb)
    intro t hn
    simp [b,ev,plain,Faces59.readAt,liftRat,X₀,X₁,productList,R27Plane65.pair,g,turn,ht]
    field_simp
  exact hq

theorem signed (t : XY) (h : edge.ok t) :
    volume edge (fun u => (fderiv ℝ g u).det) t * t.1 = -1 := by
  have hn : t.1 ≠ 0 := h.1
  change (fderiv ℝ turn t).det * (t.1 * 1) * t.1 = -1
  rw [(turnD t hn).fderiv,matDet]
  simp [turnJ]
  field_simp
end Chart

namespace Rays
open R27Tail65 EndCharts64

def ray (b c n : ℕ) : Plane := (n,(b:ℤ)*n+c)
def read (z : Plane) : BinaryPolynomial →+* ℂ := (Rat.castHom ℂ).comp (evalZ z)
def lead (Q : BinaryPolynomial) (b : ℕ) : ℂ := (Rat.castHom ℂ) ((Origin62.leading Q).eval (b:ℚ))

theorem slopes (Q : BinaryPolynomial) (hQ : Q ≠ 0) :
    ∀ᶠ b : ℕ in atTop, lead Q b ≠ 0 := by
  have h : Origin62.leading Q ≠ 0 := by
    by_cases hd : 0 < Q.totalDegree
    · exact leading_ne Q hd
    have e := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (not_lt.mp hd))
    have nc : Q.coeff 0 ≠ 0 := by
      intro hc
      exact hQ (e.trans (by rw [hc,map_zero]))
    have hn := atInfinity Q 0
    conv_lhs at hn => rw [e]
    simp [Origin62.homogeneous,MvPolynomial.support_C,nc] at hn
    exact fun hz => nc (hn.trans (by rw [hz,Polynomial.eval_zero]))
  have fin := (Polynomial.finite_setOfPred_isRoot h).preimage
    (Nat.cast_injective (R := ℚ)).injOn
  obtain ⟨N,H⟩ := fin.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  simp only [lead,Rat.coe_castHom]
  exact_mod_cast (show (Origin62.leading Q).eval (n:ℚ) ≠ 0 from fun e => (not_le.mpr hn) (H e))

theorem leadingLimit (Q : BinaryPolynomial) (b c : ℕ) :
    Tendsto (fun n : ℕ => read (ray b c n) Q / (n:ℂ)^Q.totalDegree)
      atTop (𝓝 (lead Q b)) := by
  let P := MvPolynomial.map (Rat.castHom ℂ) (homogeneous Q)
  let path := fun u : ℂ => ![1,(b:ℂ)+c*u,u]
  have cont : Continuous path := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [path] <;> fun_prop
  have hi : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h := ((MvPolynomial.continuous_eval P).comp cont).continuousAt.tendsto.comp hi
  have base : MvPolynomial.eval (path 0) P = lead Q b := by
    unfold P lead
    rw [← Origin62.atInfinity]
    have eq : path 0 = (Rat.castHom ℂ) ∘ (![1,(b:ℚ),0] : Fin 3 → ℚ) := by
      funext i; fin_cases i <;> simp [path]
    rw [eq]
    exact (MvPolynomial.map_eval (Rat.castHom ℂ) _ _).symm
  rw [← base]
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  change MvPolynomial.eval (path (n:ℂ)⁻¹) P = _
  unfold P read
  rw [Origin62.homogeneous]
  conv_rhs => lhs; rw [MvPolynomial.as_sum Q]
  simp only [map_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp only [map_mul,map_pow,MvPolynomial.map_X,MvPolynomial.map_C,MvPolynomial.eval_X,
    MvPolynomial.eval_C,path,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    RingHom.comp_apply,evalZ,ray,Rat.coe_castHom,Int.cast_natCast,Int.cast_add,Int.cast_mul,
    Rat.cast_natCast,Rat.cast_mul,Rat.cast_add,one_pow,one_mul]
  rw [show (![1,(b:ℂ)+c*(n:ℂ)⁻¹,(n:ℂ)⁻¹] : Fin 3 → ℂ) 2 = (n:ℂ)⁻¹ from rfl]
  have le := Origin62.bound Q hd
  rw [show (b:ℂ)+c*(n:ℂ)⁻¹ = ((b:ℂ)*n+c)/n by field_simp,div_pow,inv_pow]
  rw [show (n:ℂ)^Q.totalDegree = (n:ℂ)^d 0 * (n:ℂ)^d 1 *
      (n:ℂ)^(Q.totalDegree-(d 0+d 1)) by rw [← pow_add,← pow_add,Nat.add_sub_of_le le]]
  field_simp

theorem shiftLaw (Q : BinaryPolynomial) :
    ∀ᶠ b : ℕ in atTop, ∃ k : ℕ → ℂ, Tendsto k atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, read (ray b 1 n) Q = k n * read (ray b 0 n) Q := by
  by_cases hQ : Q = 0
  · subst Q
    exact Eventually.of_forall fun _ => ⟨fun _ => 1,tendsto_const_nhds,by simp⟩
  filter_upwards [slopes Q hQ] with b hb
  have h := (leadingLimit Q b 1).div (leadingLimit Q b 0) hb
  rw [div_self hb] at h
  refine ⟨_,h,?_⟩
  filter_upwards [(leadingLimit Q b 0).eventually_ne hb,eventually_gt_atTop 0] with n hn hn'
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  have nz : read (ray b 0 n) Q ≠ 0 := fun h0 => hn (by rw [h0,zero_div])
  simp only [Pi.div_apply]
  field_simp

theorem safe (Q : BinaryPolynomial) (hQ : Q ≠ 0) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      read (ray b 0 n) Q ≠ 0 ∧ read (ray b 1 n) Q ≠ 0 := by
  filter_upwards [slopes Q hQ] with b hb
  filter_upwards [(leadingLimit Q b 0).eventually_ne hb,(leadingLimit Q b 1).eventually_ne hb]
    with n h0 h1
  exact ⟨fun e => h0 (by rw [e,zero_div]),fun e => h1 (by rw [e,zero_div])⟩

variable {s : Surface f}

theorem point (s : Surface f) (v : InfinitePlace ground) (z : Plane) :
    atPoint s v z = spMap (read z) ≫ s.ι := by
  change spMap v.embedding ≫ (spMap ((algebraMap ℚ ground).comp (evalZ z)) ≫ s.ι) = _
  rw [← Category.assoc]
  unfold spMap
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,← RingHom.comp_assoc,
    RingHom.ext_rat (v.embedding.comp (algebraMap ℚ ground)) (Rat.castHom ℂ)]
  rfl

/-- Simultaneous domain for the entire affine piece. Each regular function
has an individual clearing exponent. -/
theorem domain (op : IsOpenImmersion s.ι) (P : Piece s) (v : InfinitePlace ground)
    (pt : Nonempty (P.R →+* ℂ)) :
    ∃ D : BinaryPolynomial, D ≠ 0 ∧
      (∀ z : Plane, read z D ≠ 0 → ∃ q, Over P v q z) ∧
      ∀ a : P.R, ∃ (N : BinaryPolynomial) (m : ℕ),
        ∀ z : Plane, read z D ≠ 0 → ∀ q, Over P v q z →
          q a = read z N / read z D ^ m := by
  have hu : IsAffineOpen (Affine.U s.ι) := (isAffineOpen_top _).image_of_isOpenImmersion _
  obtain ⟨q⟩ := pt
  have inhabited : (Affine.U P.i : Set s.X).Nonempty :=
    ⟨supp (spMap q ≫ P.i),_,trivial,rfl⟩
  obtain ⟨w,hw⟩ := s.dense.exists_mem_open (Affine.U P.i).isOpen inhabited
  obtain ⟨d,k,hd⟩ := hu.exists_basicOpen_le (V := Affine.U P.i) ⟨_,hw⟩ ⟨_,trivial,rfl⟩
  let D := (Affine.sec s.ι).symm d
  have nz : D ≠ 0 := by
    intro he
    have hz : d = 0 := (Affine.sec s.ι).symm.injective (he.trans (map_zero _).symm)
    rw [hz,Scheme.basicOpen_zero] at hd
    exact hd
  refine ⟨D,nz,?_,?_⟩
  · intro z hn
    apply Compact.factor P.i
    rw [point]
    exact k ((Compact.principal s.ι d (read z)).mpr hn)
  intro a
  obtain ⟨m,hm⟩ := clearOn hu d (res k (Affine.sec P.i a))
  obtain ⟨c,hc,_⟩ := hm m le_rfl
  refine ⟨(Affine.sec s.ι).symm c,m,?_⟩
  intro z hn y hy
  have h := (Compact.principal s.ι d (read z)).mpr hn
  have e : spMap y ≫ P.i = spMap (read z) ≫ s.ι := hy.trans (point s v z)
  have val (p : sp ℂ ⟶ s.X) (eq : spMap y ≫ P.i = p) (hp : supp p ∈ Affine.U P.i) :
      Compact.atField p (atO _ _ hp (Affine.sec P.i a)) = y a := by
    subst p
    rw [Compact.evaluate,RingEquiv.symm_apply_apply]
  apply (eq_div_iff (pow_ne_zero m hn)).mpr
  unfold D
  rw [← Compact.evaluate s.ι c (read z) (s.X.basicOpen_le d h),hc _ h,map_mul,map_pow,at_res,
    Compact.evaluate,val _ e,mul_comm]

abbrev l : Filter ℕ := R27Tail65.Compact.l

theorem transfer (D N : BinaryPolynomial) (hD : D ≠ 0) (m : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ x : ℂ,
      Tendsto (fun n => read (ray b 0 n) N / read (ray b 0 n) D ^ m) l (𝓝 x) →
      Tendsto (fun n => read (ray b 1 n) N / read (ray b 1 n) D ^ m) l (𝓝 x) := by
  filter_upwards [shiftLaw D,shiftLaw N,safe D hD] with b hd hn ok x hx
  obtain ⟨d,ld,ed⟩ := hd
  obtain ⟨p,lp,ep⟩ := hn
  have h := ((lp.div (ld.pow m) (by simp)).mono_left (Ultrafilter.of_le _)).mul hx
  rw [one_pow,div_one,one_mul] at h
  apply h.congr'
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [ed,ep,ok] with n he he' _
  simp only [Pi.div_apply,he,he',mul_pow,div_mul_div_comm]

theorem gens (P : Piece s) : ∃ (_ : Algebra ℚ P.R) (F : Finset P.R),
    Algebra.adjoin ℚ (F : Set P.R) = ⊤ := by
  have := s.proper
  obtain ⟨u,hu⟩ := Spec.map_surjective (P.i ≫ s.π)
  have ty : LocallyOfFiniteType (Spec.map u) := hu.symm ▸ (inferInstance :
    LocallyOfFiniteType (P.i ≫ s.π))
  let alg := u.hom.toAlgebra
  have ft : RingHom.FiniteType u.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ty
  have fg : Algebra.FiniteType ℚ P.R := ft
  exact ⟨alg,fg.out⟩

theorem test (P : Piece s) [Algebra ℚ P.R] (F : Finset P.R)
    (gen : Algebra.adjoin ℚ (F : Set P.R) = ⊤)
    (y : ℕ → (P.R →+* ℂ)) (q : P.R →+* ℂ)
    (h : ∀ a ∈ F, Tendsto (fun n => y n a) l (𝓝 (q a))) : Tendsto y l (𝓝 q) := by
  have ind : Topology.IsInducing (fun p : P.R →+* ℂ => (p : P.R → ℂ)) := ⟨rfl⟩
  apply ind.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro a
  change Tendsto (fun n => y n a) l (𝓝 (q a))
  have mem : a ∈ Algebra.adjoin ℚ (F : Set P.R) := gen.symm ▸
    (show a ∈ (⊤ : Subalgebra ℚ P.R) from trivial)
  induction mem using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r =>
    have eq (w : P.R →+* ℂ) : w (algebraMap ℚ P.R r) = (r:ℂ) :=
      DFunLike.congr_fun (RingHom.ext_rat (w.comp (algebraMap ℚ P.R)) (Rat.castHom ℂ)) r
    simp only [eq]; exact tendsto_const_nhds
  | add a b _ _ u v => simp only [map_add]; exact u.add v
  | mul a b _ _ u v => simp only [map_mul]; exact u.mul v

theorem selectSeq {α : Type} [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ᶠ n in l, ∃ a, p n a) : ∃ y : ℕ → α, ∀ᶠ n in l, p n (y n) := by
  let y (n : ℕ) := if h : ∃ a, p n a then h.choose else Classical.arbitrary α
  refine ⟨y,h.mono fun n hn => ?_⟩
  rw [show y n = hn.choose by unfold y; rw [dite_eq_left hn]]
  exact hn.choose_spec

def Hits (P : Piece s) (v : InfinitePlace ground) (b c : ℕ) (q : P.R →+* ℂ) : Prop :=
  ∃ y : ℕ → (P.R →+* ℂ), Tendsto y l (𝓝 q) ∧ ∀ᶠ n in l, Over P v (y n) (ray b c n)

theorem sameLimit (op : IsOpenImmersion s.ι) (P : Piece s) (v : InfinitePlace ground) :
    ∀ᶠ b : ℕ in atTop, (∀ᶠ n in l, ∃ y ∈ P.K, Over P v y (ray b 0 n)) →
      ∃ q ∈ P.K, Hits P v b 0 q ∧ Hits P v b 1 q := by
  by_cases pt : Nonempty (P.R →+* ℂ)
  swap
  · refine Eventually.of_forall fun b h => ?_
    obtain ⟨_,y,_⟩ := h.exists
    exact (pt ⟨y⟩).elim
  obtain ⟨D,hd,get,coeff⟩ := domain op P v pt
  choose N m eval using coeff
  obtain ⟨alg,F,gen⟩ := gens P
  have all := (eventually_all_finite F.finite_toSet).mpr
    (fun a _ => transfer D (N a) hd (m a))
  filter_upwards [safe D hd,all] with b safe₀ trans₀ h
  have ok := safe₀.filter_mono (show l ≤ atTop from Ultrafilter.of_le _)
  obtain ⟨y,hy⟩ := selectSeq h
  obtain ⟨w,hw⟩ := selectSeq (ok.mono fun n hn => get _ hn.2)
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have mem : (↑(u.map y) : Filter (P.R →+* ℂ)) ≤ 𝓟 P.K :=
    le_principal_iff.mpr (show ∀ᶠ n in l, y n ∈ P.K from hy.mono fun _ hn => hn.1)
  obtain ⟨q,hq,t⟩ := P.compact.ultrafilter_le_nhds (u.map y) mem
  have ty : Tendsto y l (𝓝 q) := t
  refine ⟨q,hq,⟨y,ty,hy.mono fun _ hn => hn.2⟩,w,?_,hw⟩
  apply test P F gen
  intro a ha
  have lim : Tendsto (fun n => y n a) l (𝓝 (q a)) :=
    (evalContinuous a).continuousAt.tendsto.comp ty
  have h0 := lim.congr' ((hy.and ok).mono fun n hn => eval a _ hn.2.1 _ hn.1.2)
  exact (trans₀ a ha _ h0).congr' ((hw.and ok).mono fun n hn =>
    (eval a _ hn.2.2 _ hn.1).symm)

theorem collide (op : IsOpenImmersion s.ι) (A : Boxes s) (v : InfinitePlace ground) :
    ∀ᶠ b : ℕ in atTop, ∃ (i : A.I) (q : (A.P i).R →+* ℂ),
      q ∈ (A.P i).K ∧ Hits (A.P i) v b 0 q ∧ Hits (A.P i) v b 1 q := by
  have ev := eventually_all.mpr fun i => sameLimit op (A.P i) v
  filter_upwards [ev] with b hb
  have h : ∀ᶠ n in l, ∃ i, ∃ y ∈ (A.P i).K, Over (A.P i) v y (ray b 0 n) := by
    refine Eventually.of_forall fun n => ?_
    obtain ⟨i,y,hy,e⟩ := A.cover (s.pt (ray b 0 n)) v
    exact ⟨i,y,hy,e.symm⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp h.frequently
  exact ⟨i,hb i (Ultrafilter.frequently_iff_eventually.mp hi)⟩

def shearA (b : ℕ) : BinaryPolynomial := MvPolynomial.X 1 - MvPolynomial.C (b:ℚ) * MvPolynomial.X 0
def shearB : BinaryPolynomial := MvPolynomial.X 0
theorem shearRead (b : ℕ) (x : XY) :
    (plain (shearA b) x,plain shearB x) = (x.2 - b*x.1,x.1) := by
  simp [plain,Faces59.readAt,liftRat,shearA,shearB]

theorem reading (b c n : ℕ) :
    plain (shearA b) (start.p (ray b c n)) = c := by
  have h := congrArg Prod.fst (shearRead b (start.p (ray b c n)))
  simpa [Area58.start,ray] using h

theorem fails (Y : Seat59.Fixed f) (F : LogFrame s) (a : s.X ⟶ Y.G.X)
    (ha : s.ι ≫ a = Y.G.base.ι) (op : IsOpenImmersion s.ι) (A : Boxes s)
    (v : InfinitePlace ground) :
    ∀ᶠ b : ℕ in atTop, ¬ Scalar.Patches (Y := Y) F a
      (axesList f (shearA b) shearB) := by
  filter_upwards [collide op A v] with b bad
  obtain ⟨i,q,hq,h0,h1⟩ := bad
  let P := A.P i
  let T := axesList f (shearA b) shearB
  have seen (c : ℕ) (hit : Hits P v b c q) :
      ∃ᶠ y in 𝓝 q, ∃ z, Over P v y z ∧ T 0 (start.p z) = (c:ℝ) := by
    obtain ⟨y,t,e⟩ := hit
    exact t.frequently (e.mono fun n hn => ⟨ray b c n,hn,reading b c n⟩).frequently
  have z0 := seen 0 h0
  have z1 := seen 1 h1
  have out : supp ((spMap q ≫ P.i) ≫ a) ∉ Affine.U Y.G.base.ι := by
    intro inside
    obtain ⟨z,only⟩ := finiteCentre (Y := Y) a ha P v q inside
    obtain ⟨_,⟨u,hu,eu⟩,only₀⟩ := (z0.and_eventually only).exists
    obtain ⟨_,⟨w,hw,ew⟩,only₁⟩ := (z1.and_eventually only).exists
    rw [only₀ _ hu] at eu
    rw [only₁ _ hw] at ew
    exact Nat.zero_ne_one (Nat.cast_injective (eu.symm.trans ew))
  exact fun patch => obstruct (Y := Y) (a := a) F T A v i q hq out
    0 (0:ℕ) (1:ℕ) (by norm_num) z0 z1 (Scalar.boundary patch)
end Rays

theorem shearReach (b : ℕ) :
    Area58.reach (Area58.start.swap.move b 1) ∧
    |(-1 : ℝ)| = 1 ∧ elementary
      (fun x => (plain (Rays.shearA b) x,plain Rays.shearB x)) (-1) ∧
    ∀ z, (plain (Rays.shearA b) (Area58.start.p z),plain Rays.shearB (Area58.start.p z)) =
      (Area58.start.swap.move b 1).p z := by
  refine ⟨?_,by norm_num,?_,?_⟩
  · intro P _ sw step
    simpa only [Area58.step,lt_self_iff_false,ite_false] using
      step _ sw (b:ℚ) 1 0 0
  · simp only [Rays.shearRead]
    simpa [Function.comp_def] using ecomp eswap (eshear (b:ℝ) 1)
  intro z
  rw [Rays.shearRead]
  simp [Lattice.move,Lattice.swap,Shears57.shear]

theorem collision (Y : Seat59.Fixed f) (h : Y.big) :
    ∃ G : Lattice, Area58.reach G ∧ ∃ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 ∧
      elementary (fun x => (plain A x,plain B x)) k ∧
      (∀ z, (plain A (Area58.start.p z),plain B (Area58.start.p z)) = G.p z) ∧
      OrbitList (axesList f A B) ∧
      ¬ Scalar.Patches (Y := Y) (Y.strip h) (𝟙 Y.G.X) (axesList f A B) := by
  have n : Nonempty (InfinitePlace ground) := by
    by_contra! hn
    have e : (∑ u : InfinitePlace ground, u.mult) = Module.finrank ℚ ground :=
      InfinitePlace.sum_mult_eq
    rw [degreeOne,Finset.sum_of_isEmpty] at e
    contradiction
  obtain ⟨b,hb⟩ := (Rays.fails Y (Y.strip h) (𝟙 Y.G.X) (Category.comp_id _) Y.G.base.openPlane
    Y.C.patches (Classical.choice n)).exists
  obtain ⟨r,k,el,same⟩ := shearReach b
  exact ⟨_,r,_,_,_,k,el,same,axesOrbit _ _ _,hb⟩

section Sections
open Module

/-- The readout can be chosen to recover a prescribed injection, even when
the new space of sections strictly grows. No integral splitting is claimed. -/
theorem readout {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (W : Submodule ℚ BinaryPolynomial) (φ : W →ₗ[ℚ] V) (inj : Function.Injective φ) :
    ∃ r : V →ₗ[ℚ] BinaryPolynomial, Function.Injective r ∧ ∀ p, r (φ p) = p.val := by
  let n := finrank ℚ V
  have := Seat58.boxFinite n
  have le : finrank ℚ V ≤ finrank ℚ (Seat58.Box n) := by
    rw [Seat58.boxRank]
    change n ≤ (n+1)^2
    nlinarith
  obtain ⟨u,hu⟩ := finrank_le_iff_exists_linearMap.mp le
  let j := (Seat58.Box n).subtype.comp u
  have hj : Function.Injective j := Subtype.val_injective.comp hu
  let g := j.comp φ
  have hg : Function.Injective g := hj.comp inj
  let e := (LinearEquiv.ofInjective g hg).symm
  have : Module.Finite ℚ W := Module.Finite.of_injective φ inj
  have : Module.Finite ℚ (LinearMap.range g) := Module.Finite.of_injective e.toLinearMap e.injective
  obtain ⟨a,ha⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨a.toLinearMap.comp j,a.injective.comp hj,fun p => ?_⟩
  have eq := ha (LinearEquiv.ofInjective g hg p)
  rw [show e (LinearEquiv.ofInjective g hg p) = p from (LinearEquiv.ofInjective g hg).symm_apply_apply p] at eq
  exact eq.symm

def Ranks (Y : Seat59.Fixed f) (X : Area58.Base f) : Prop :=
  topologicalKrullDim X.X = topologicalKrullDim Y.G.X ∧
  ∀ j : ℕ, let L := tensorPow (logCanonicalBundle X.π X.Δ) j
    letI := globals X.π L
    Module.Finite ℚ Γ(L,⊤) ∧ finrank ℚ (Y.adj.W j) ≤ finrank ℚ Γ(L,⊤)

theorem rankCriterion (Y : Seat59.Fixed f) (X : Area58.Base f) :
    Extends Y X ↔ Ranks Y X := by
  constructor
  · intro h
    refine ⟨h.1,fun j => ?_⟩
    let L := tensorPow (logCanonicalBundle X.π X.Δ) j
    let _ := globals X.π L
    have fin : Module.Finite ℚ Γ(L,⊤) := (h.2 j).1
    obtain ⟨φ,inj⟩ := liftSections h j
    exact ⟨fin,LinearMap.finrank_le_finrank_of_injective inj⟩
  intro h
  refine ⟨h.1,fun j => ?_⟩
  let L := tensorPow (logCanonicalBundle X.π X.Δ) j
  let _ := globals X.π L
  have fin : Module.Finite ℚ Γ(L,⊤) := (h.2 j).1
  have : Module.Finite ℚ (Y.adj.W j) := by
    have := Seat58.boxFinite (Y.adj.D*j)
    exact Module.Finite.of_injective (Submodule.inclusion (Y.adj.limit j))
      (Submodule.inclusion_injective _)
  obtain ⟨φ,inj⟩ := finrank_le_iff_exists_linearMap.mp (h.2 j).2
  obtain ⟨r,hr,idn⟩ := readout (Y.adj.W j) φ inj
  exact ⟨fin,r.toAddMonoidHom,hr,fun p hp => ⟨φ ⟨p,hp⟩,idn _⟩⟩

/-- Integral stalk calculation. e counts the complete reduced boundary.
The map is the power of the discrepancy section in the indicated frames. -/
theorem discrepancy {R : Type} [CommRing R] [IsDomain R] (u : R) (hu : u ≠ 0)
    (e j : ℕ) (he : e = 1 ∨ e = 2) :
    let d := (u^(2-e))^j
    let F := LinearMap.mulLeft R d
    let I := Ideal.span {d}
    F.ker = ⊥ ∧ F.range = I ∧ Function.Surjective (Ideal.Quotient.mk I) ∧
      (∀ x, Ideal.Quotient.mk I x = 0 ↔ ∃ y, F y = x) ∧
      (e = 2 → F = LinearMap.id) ∧ (e = 1 → I = Ideal.span {u^j}) := by
  intro d F I
  have ran : F.range = I := by
    ext x
    rw [LinearMap.mem_range,Ideal.mem_span_singleton]
    exact ⟨fun ⟨y,hy⟩ => ⟨y,hy.symm⟩,fun ⟨y,hy⟩ => ⟨y,hy.symm⟩⟩
  refine ⟨LinearMap.ker_eq_bot.mpr (logInject hu e j he).2,ran,
    Ideal.Quotient.mk_surjective,fun x => ?_,?_,?_⟩
  · rw [Ideal.Quotient.eq_zero_iff_mem,← ran]; rfl
  · rintro rfl
    apply LinearMap.ext
    intro x
    change ((u^(2-2))^j) * x = x
    simp
  rintro rfl
  simp [I,d]
end Sections

section Patches
open R27Tail65
variable {s : Surface f}

theorem compactAt (P : Piece s) (q : P.R →+* ℂ) :
    ∃ K : Set (P.R →+* ℂ), IsCompact K ∧ K ∈ 𝓝 q := by
  obtain ⟨alg,F,gen⟩ := Rays.gens P
  obtain ⟨r,hr⟩ := (F.finite_toSet.image (fun a => ‖q a‖)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt r
  refine ⟨Compact.box F n,Compact.compactBox F gen n,?_⟩
  change ∀ᶠ y in 𝓝 q, ∀ a ∈ (F : Set P.R), ‖y a‖ ≤ n
  apply (eventually_all_finite F.finite_toSet).mpr
  intro a ha
  have lt : ‖q a‖ < n := lt_of_le_of_lt (hr ⟨a,ha,rfl⟩) hn
  exact ((evalContinuous a).norm.continuousAt.eventually (gt_mem_nhds lt)).mono
    fun _ hy => le_of_lt hy

/-- All topological conditions are germ conditions. The domain of a
coordinate may be shrunk after choosing the functions. -/
def GermAt (F : LogFrame s) (T : Tests) (P : Piece s) (v : InfinitePlace ground)
    (q : P.R →+* ℂ) : Prop :=
  ∃ (I : Axes) (w : XY) (C : R27Lists67.Parameters I w) (g : XY → XY)
    (u : (P.R →+* ℂ) → XY) (a b : List (ℂ × P.R)),
    C.Route g ∧ (∀ i, C.Pencil (T i ∘ g)) ∧ u q = w ∧ Scalar.read b q ≠ 0 ∧
    ∀ᶠ y in 𝓝 q, ContinuousAt u y ∧ (RealPoint y → u y = w → y = q) ∧
      ∀ z, Over P v y z → I.ok (u y) ∧ g (u y) = Area58.start.p z ∧
      ((level f z - s.r : ℝ) : ℂ) * v.embedding (F.a z) * Scalar.read b y =
        (volume I (fun t => (fderiv ℝ g t).det) (u y) : ℂ) * Scalar.read a y * frameValue F P y

theorem germCriterion (F : LogFrame s) (T : Tests) (P : Piece s) (v : InfinitePlace ground)
    (q : P.R →+* ℂ) : Scalar.PatchAt F T P v q ↔ GermAt F T P v q := by
  constructor
  · rintro ⟨I,w,C,g,u,K,a,b,r,d,_,nb,c,eq,one,nz,h⟩
    refine ⟨I,w,C,g,u,a,b,r,d,eq,nz,?_⟩
    filter_upwards [h,eventually_eventually_nhds.mpr nb] with y hy ny
    exact ⟨c.continuousAt ny,one y (mem_of_mem_nhds ny),fun z e => hy (liftReal e) z e⟩
  rintro ⟨I,w,C,g,u,a,b,r,d,eq,nz,h⟩
  obtain ⟨K,ck,nb⟩ := compactAt P q
  have ind : Topology.IsInducing (fun p : P.R →+* ℂ => (p : P.R → ℂ)) := ⟨rfl⟩
  have reg : RegularSpace (P.R →+* ℂ) := ind.regularSpace
  obtain ⟨V,nv,cv,sub⟩ := exists_mem_nhds_isClosed_subset h
  refine ⟨I,w,C,g,u,K ∩ V,a,b,r,d,ck.inter_right cv,inter_mem nb nv,?_,eq,?_,nz,?_⟩
  · exact fun _ hy => (sub hy.2).1.continuousWithinAt
  · exact fun _ hy => (sub hy.2).2.1
  exact h.mono fun _ hy _ => hy.2.2

def Germs {Y : Seat59.Fixed f} (F : LogFrame s) (a : s.X ⟶ Y.G.X) (T : Tests) : Prop :=
  ∀ (A : Boxes s) (v : InfinitePlace ground) (i : A.I) (q : (A.P i).R →+* ℂ),
    q ∈ (A.P i).K → supp ((spMap q ≫ (A.P i).i) ≫ a) ∉ Affine.U Y.G.base.ι →
    (∀ z₀, ∃ᶠ y in 𝓝 q, ∃ z, Over (A.P i) v y z ∧ z ≠ z₀) →
    GermAt F T (A.P i) v q

theorem allGerms {Y : Seat59.Fixed f} (F : LogFrame s) (a : s.X ⟶ Y.G.X) (T : Tests) :
    Scalar.Patches (Y := Y) F a T ↔ Germs (Y := Y) F a T :=
  ⟨fun h A v i q hq out lim => (germCriterion ..).mp (h A v i q hq out lim (limitReal lim)),
    fun h A v i q hq out lim _ => (germCriterion ..).mpr (h A v i q hq out lim)⟩

end Patches

/-- A single rational model with rank comparison and local sample identities.
It can be the original model. Its integral and metric data precede every B. -/
def Supply (Y : Seat59.Fixed f) (T : Tests) : Prop :=
  ∃ (X : Area58.Base f) (a : X.X ⟶ Y.G.X), X.r = Y.r ∧ X.ι ≫ a = Y.G.base.ι ∧
    a ≫ Y.G.π = X.π ∧ Ranks Y X ∧
    ∃ (m : Model X.π (logCanonicalBundle X.π X.Δ))
      (b : StalkCoordinates (logCanonicalBundle X.π X.Δ))
      (W : Seat59.Whole m X.ι) (D : Seat58.Atlas m b) (H : Hermitian X.π b),
      ∀ B : Big X.π (logCanonicalBundle X.π X.Δ),
        Germs (Y := Y) (Seat59.comparison ⟨X,B⟩ W D H) a T

theorem ownRanks (Y : Seat59.Fixed f) : Ranks Y Y.area := by
  refine ⟨rfl,fun j => ?_⟩
  let L := tensorPow Y.bundle j
  let _ := globals Y.G.π L
  have := Seat58.boxFinite (Y.adj.D*j)
  have : Module.Finite ℚ (Y.adj.W j) := Module.Finite.of_injective
    (Submodule.inclusion (Y.adj.limit j)) (Submodule.inclusion_injective _)
  let e := Y.adj.extend j
  have fin : Module.Finite ℚ Γ(L,⊤) := Module.Finite.of_injective e.symm.toLinearMap e.symm.injective
  exact ⟨fin,e.finrank_eq.le⟩

theorem atStrip (Y : Seat59.Fixed f) (h : Y.big) (T : Tests) :
    Scalar.ModelAt Y h (Y.strip h) T ↔ Supply Y T := by
  constructor
  · rintro (old|⟨X,a,l,p,q,r,m,b,W,D,H,g⟩)
    · refine ⟨Y.area,𝟙 Y.G.X,rfl,Category.comp_id _,Category.id_comp _,ownRanks Y,
        Y.model,Y.C.frames.basis,Y.C.whole,Y.C.transport.atlas,Y.C.metric.metric,?_⟩
      intro B
      exact (allGerms (Y := Y) (Y.strip h) (𝟙 Y.G.X) T).mp old
    exact ⟨X,a,l,p,q,(rankCriterion Y X).mp r,m,b,W,D,H,
      fun B => (allGerms (Y := Y) _ _ _).mp (g B)⟩
  rintro ⟨X,a,l,p,q,r,m,b,W,D,H,g⟩
  exact .inr ⟨X,a,l,p,q,(rankCriterion Y X).mpr r,m,b,W,D,H,
    fun B => (allGerms (Y := Y) _ _ _).mpr (g B)⟩

/-- A proof of Build must refine for some actual admissible axes list.
The slope is chosen after the original surface, frame and compact cover. -/
theorem mustRefine (Y : Seat59.Fixed f) (h : Y.big) (work : Scalar.Build Y) :
    ∃ G : Lattice, Area58.reach G ∧ ∃ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 ∧
      elementary (fun x => (plain A x,plain B x)) k ∧
      (∀ z, (plain A (Area58.start.p z),plain B (Area58.start.p z)) = G.p z) ∧
      Supply Y (axesList f A B) ∧
      ¬ Scalar.Patches (Y := Y) (Y.strip h) (𝟙 Y.G.X) (axesList f A B) := by
  obtain ⟨G,hg,A,B,k,hk,el,same,orbit,no⟩ := collision Y h
  exact ⟨G,hg,A,B,k,hk,el,same,(atStrip Y h _).mp ((work h G hg A B k hk el same).1 orbit),no⟩

namespace Chart

/-- Two charts of the base ideal (s,t) for t/s. The right chart
interchanges the axes. All equalities hold over any commutative ring. -/
theorem exceptional {R : Type} [CommRing R] (u v : R) :
    Ideal.span {u*v,u} = Ideal.span {u} ∧ Ideal.span {u,u*v} = Ideal.span {u} ∧
    (u*v,u) = u • (v,(1:R)) ∧ (u,u*v) = u • ((1:R),v) := by
  have h : Ideal.span {u,u*v} = Ideal.span {u} := by
    rw [Ideal.span_insert,sup_eq_left,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  exact ⟨Ideal.span_pair_comm.trans h,h,by simp,by simp⟩

def old (p : XY) : XY := blow (turn p)
theorem resolve (t : XY) (h : edge.ok t) :
    old (blow t) = g t ∧ (blow t).2 = t.1 * t.2 ∧
    volume edge (fun u => (fderiv ℝ g u).det) t * t.1 = -1 := by
  have hn : t.1 ≠ 0 := h.1
  exact ⟨by simp [old,blow,turn,g,hn],rfl,signed t h⟩

/-- The integer branches really occur. In the old coordinates the two
limits coincide, but the new second coordinate distinguishes every c. -/
theorem samples (c : ℕ) :
    let path := fun n : ℕ => (((n:ℝ)⁻¹,(c:ℝ)) : XY)
    Tendsto path atTop (𝓝 (0,(c:ℝ))) ∧
    Tendsto (blow ∘ path) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, edge.ok (path n) ∧
      g (path n) = Area58.start.p (n,c) ∧ old (blow (path n)) = g (path n) := by
  intro path
  have lim : Tendsto path atTop (𝓝 (0,(c:ℝ))) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).prodMk_nhds
      tendsto_const_nhds
  have cb : Continuous blow := by unfold blow; fun_prop
  refine ⟨lim,?_,?_⟩
  · simpa [show blow (0,(c:ℝ)) = 0 by simp [blow]] using
      (cb.tendsto (0,(c:ℝ))).comp lim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ok : edge.ok (path n) := by simp [Axes.ok,Axes.a,edge,ax,path,hn.ne']
  exact ⟨ok,by simp [path,g,turn,Area58.start],(resolve _ ok).1⟩

variable {s : Surface f}
def uv (P : Piece s) (x y : P.R) (q : P.R →+* ℂ) : XY := ((q x).re,(q y).re)

/-- The data that must come from the map and the frame on this chart.
No compact box, inverse, Jacobian, unit factorization or metric law is an input. -/
def Sheet (F : LogFrame s) (P : Piece s) (v : InfinitePlace ground) (q : P.R →+* ℂ)
    (x y : P.R) : Prop :=
  q x = 0 ∧ q y = 0 ∧
  ∀ᶠ a in 𝓝 q, (RealPoint a → a x = 0 → a y = 0 → a = q) ∧
    ∀ z, Over P v a z → (a x).re * (z.1:ℝ) = 1 ∧ (a y).re = z.2 ∧
      (a x) * (((level f z - s.r : ℝ) : ℂ) * v.embedding (F.a z)) = -frameValue F P a

theorem patch (F : LogFrame s) (P : Piece s) (v : InfinitePlace ground)
    (q : P.R →+* ℂ) (x y : P.R) (d : Sheet F P v q x y)
    (T : Tests) (tests : ∀ i, C.Pencil (T i ∘ g)) : Scalar.PatchAt F T P v q := by
  obtain ⟨hx,hy,h⟩ := d
  apply (germCriterion ..).mpr
  refine ⟨edge,0,C,g,uv P x y,[(1,1)],[(1,1)],route,tests,
    by simp [uv,hx,hy],by simp [Scalar.readOne],?_⟩
  have ct : Continuous (uv P x y) :=
    (Complex.continuous_re.comp (evalContinuous x)).prodMk
      (Complex.continuous_re.comp (evalContinuous y))
  filter_upwards [h] with a ha
  have re (real : RealPoint a) (r : P.R) : ((a r).re : ℂ) = a r :=
    Complex.conj_eq_iff_re.mp (real r)
  refine ⟨ct.continuousAt,?_,?_⟩
  · intro real e
    exact ha.1 real (by rw [← re real x,show (a x).re = 0 from congrArg Prod.fst e];simp)
      (by rw [← re real y,show (a y).re = 0 from congrArg Prod.snd e];simp)
  intro z hz
  obtain ⟨p,r,fr⟩ := ha.2 z hz
  have hn : (a x).re ≠ 0 := left_ne_zero_of_mul (p.symm ▸ one_ne_zero : (a x).re * z.1 ≠ 0)
  have ok : edge.ok (uv P x y a) := ⟨hn,one_ne_zero⟩
  refine ⟨ok,Prod.ext (inv_eq_of_mul_eq_one_right p) r,?_⟩
  have k := congrArg Complex.ofReal (signed _ ok)
  simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one,uv,re (liftReal hz)] at k
  have nz : a x ≠ 0 := fun he => hn (by rw [he];rfl)
  simp only [Scalar.readOne,map_one,mul_one]
  apply mul_left_cancel₀ nz
  rw [fr,← mul_assoc,mul_comm (a x),uv,k,neg_one_mul]

theorem both (F : LogFrame s) (P : Piece s) (v : InfinitePlace ground)
    (q : P.R →+* ℂ) (x y : P.R) (d : Sheet F P v q x y) (hf : C.Pencil (plain f ∘ g)) :
    Scalar.PatchAt F (axesList f X₁ X₀) P v q ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c →
        IsAlgebraic ℚ D.c' → Scalar.PatchAt F (productList f X₁ X₀ D) P v q := by
  exact ⟨patch F P v q x y d _ (axesFor f hf),fun D ht _ _ _ =>
    patch F P v q x y d _ (shiftedFor f hf D ht)⟩
end Chart


section Products
variable {I : Axes} {w : XY} (C : R27Lists67.Parameters I w)

/-- Real scalar linear combinations in the local ring are only required as
germs. An arithmetic direction concerns the actual leading pair. -/
def AffineGerms : Prop :=
  (∀ a, C.val a w ≠ 0 → IsUnit a) ∧
  ∀ a b d : C.R, ∀ c r : ℝ, ∃ u : C.R,
    ∀ᶠ t in 𝓝 w, C.val u t = C.val a t - c * C.val b t - r * C.val d t

def Direction (a b d : C.R) : Prop :=
  C.Supported d ∧ (IsUnit d ∨ (C.val d w = 0 ∧
    (C.val a w ≠ 0 ∨ C.val b w ≠ 0) ∧
    (C.val b w = 0 ∨ ∃ q : ℚ, C.val a w = q * C.val b w)))

/-- A rational limiting slope avoids both real quadratic slopes. The
numerators are tested before multiplication, with the same denominator. -/
theorem translateUnit (regular : AffineGerms C) (a b d : C.R) (dir : Direction C a b d)
    (c r : ℝ) (irr : Irrational c) (X Y : XY → ℝ)
    (x : C.Ratio X a d) (y : C.Ratio Y b d) :
    ∃ u, (IsUnit d ∨ IsUnit u) ∧ C.Ratio (fun t => X t - c * Y t - r) u d := by
  obtain ⟨u,h⟩ := regular.2 a b d c r
  refine ⟨u,?_,?_⟩
  · rcases dir.2 with unit|⟨zero,nz,slope⟩
    · exact .inl unit
    right
    apply regular.1
    rw [h.self_of_nhds,zero,mul_zero,sub_zero]
    by_cases hb : C.val b w = 0
    · rw [hb,mul_zero,sub_zero]
      exact nz.resolve_right (not_not.mpr hb)
    obtain ⟨q,hq⟩ := slope.resolve_left hb
    intro eq
    have e := mul_right_cancel₀ hb (hq.symm.trans (sub_eq_zero.mp eq))
    exact irr ⟨q,e⟩
  filter_upwards [h,x,y] with t ht hx hy ok
  rw [ht,← hx ok,← hy ok]
  ring

theorem productPencils (regular : AffineGerms C) (a b d : C.R) (dir : Direction C a b d)
    (g : XY → XY) (x : C.Ratio (plain A ∘ g) a d) (y : C.Ratio (plain B ∘ g) b d)
    (z : C.Pencil (plain f ∘ g)) (D : PairData) (ht : D.t = 0) :
    ∀ i, C.Pencil (productList f A B D i ∘ g) := by
  obtain ⟨u,hu,ru⟩ := translateUnit C regular a b d dir D.c D.r D.ic _ _ x y
  obtain ⟨v,hv,rv⟩ := translateUnit C regular a b d dir D.c' 0 D.ic' _ _ x y
  have denom : C.Supported (d*d) := by
    obtain ⟨m,n,k⟩ := dir.1
    exact ⟨m+m,n+n,by rw [pow_add,pow_add,mul_mul_mul_comm];exact mul_dvd_mul k k⟩
  intro i
  fin_cases i
  · refine ⟨u*v,d*d,?_,denom,?_⟩
    · by_cases hd : IsUnit d
      · exact .inr (hd.mul hd)
      exact .inl ((hu.resolve_left hd).mul (hv.resolve_left hd))
    filter_upwards [ru,rv,C.mul u v,C.mul d d] with t eu ev ep eq ok
    change ((plain A (g t) - D.c * plain B (g t) - D.r) *
      (plain A (g t) - D.c' * plain B (g t) - D.t)) * C.val (d*d) t = _
    rw [ht,eq,ep,mul_mul_mul_comm]
    exact congrArg₂ (· * ·) (eu ok) (ev ok)
  · refine ⟨v,d,hv.symm,dir.1,?_⟩
    filter_upwards [rv] with t ev ok
    change (plain A (g t) - D.c' * plain B (g t) - D.t) * C.val d t = _
    rw [ht]
    exact ev ok
  exact z
end Products

/-- The same projection of this very trace is available in both branches.
The integral model has B=1 even before the new simultaneous blowup. -/
def Starts (Y : Seat59.Fixed f) : Prop :=
  Y.G.B = 1 ∧ AlgebraicGeometry.IsIntegral Y.G.Y ∧
    ∃ ρ : Y.G.X ⟶ model.X, Y.G.base.ι ≫ ρ = model.base.ι ∧
      ∀ A B, Nonempty (Joint Y.G ((baseNet A B f).comap ρ))

theorem onTrace {U : Tower f} (z : Reached U) (t : Trace z.y) (m : Meeting z t) :
    let Y := if Squarefree (f - (z.fixed.r:BinaryPolynomial)) ∧ z.fixed.big then z.fixed
      else Meeting.A z t m
    Starts Y := by
  have hg : z.y.G.B = 1 := z.y.full
  have ready := simultaneous z.y.G z.y.total t.map t.plane
  dsimp only
  split
  · exact ⟨hg,z.y.total,t.map,t.plane,fun A B => ready A B f⟩
  exact ⟨hg,z.y.total,t.map,t.plane,fun A B => ready A B f⟩

def Each (Y : Seat59.Fixed f) : Prop :=
  ∀ (_ : Y.big) (G : Lattice), Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ),
    |k| = 1 → elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (Area58.start.p z),plain B (Area58.start.p z)) = G.p z) →
    (OrbitList (axesList f A B) → Supply Y (axesList f A B)) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
        Coefficients D → OrbitList (productList f A B D) → Supply Y (productList f A B D)

theorem listsAt (Y : Seat59.Fixed f) : Scalar.Build Y ↔ Each Y := by
  constructor
  · intro w h G hg A B k hk el same
    obtain ⟨u,v⟩ := w h G hg A B k hk el same
    exact ⟨fun o => (atStrip Y h _).mp (u o),fun D ht hr hc hd co o =>
      (atStrip Y h _).mp (v D ht hr hc hd co o)⟩
  intro w h F G hg A B k hk el same
  obtain ⟨u,v⟩ := w h G hg A B k hk el same
  exact ⟨fun o => (atStrip Y h _).mpr (u o),fun D ht hr hc hd co o =>
    (atStrip Y h _).mpr (v D ht hr hc hd co o)⟩

def OnChoice (tails : R27Canonical64.Tails)
    (work : ∀ {f : BinaryPolynomial}, Seat59.Fixed f → Prop) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal tails) cap f hf ns ng np nb nm)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    let Y := if Squarefree (f - (z.fixed.r:BinaryPolynomial)) ∧ z.fixed.big then z.fixed
      else Meeting.A z t (meet z t hd)
    Squarefree (f - (Y.r:BinaryPolynomial)) → work Y

theorem axesFirst (tails : R27Canonical64.Tails) : OnChoice tails (@Starts) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  exact onTrace z t (meet z t hd)

theorem selectedIff (tails : R27Canonical64.Tails) :
    Scalar.Selected tails ↔ OnChoice tails (@Each) := by
  constructor
  · intro w cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
    exact (listsAt Y).mp (w cap f hf ns ng np nb nm cl gi cmp sm sf)
  intro w cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  exact (listsAt Y).mpr (w cap f hf ns ng np nb nm cl gi cmp sm sf)

theorem application (tv : TVSpec) (tails : R27Canonical64.Tails)
    (front : R27Sector66.Frontier tails) (low : R27Lists67.Escape tails)
    (work : OnChoice tails (@Each)) : PolynomialValues.Statement :=
  Scalar.applyAt tv tails front low ((selectedIff tails).mpr work)

theorem strongest (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67)
    (work : OnChoice R27Lists67.tails67 (@Each)) : PolynomialValues.Statement :=
  application tv R27Lists67.tails67 front low work


namespace Pull
open R27Line65 EndCharts64 R27Terminal63.Critical Seat59 Seat58
set_option maxHeartbeats 3500000
variable {X S : Scheme.{0}} (a : S ⟶ X) {M L : X.Modules} {N B : S.Modules}

/-- It suffices to realize the prescribed image of one local basis near
each point upstairs. The neighbourhoods need not be inverse images. -/
def FrameImage (b : StalkCoordinates M) (c : StalkCoordinates N)
    (d : ∀ z : S, O z) : Prop :=
  ∀ z : S, ∃ (U : X.Opens) (e : SheafOfModules.unit _ ≅ SheafOfModules.over M U)
    (V : S.Opens) (i : V ≤ a ⁻¹ᵁ U), z ∈ V ∧ ∃ t : Γ(N,V),
    ∀ y (h : y ∈ V), c y (germ N t y h) =
      d y * (a.stalkMap y).hom (b (a y) (germ M (Frames.frame M U e) (a y) (i h)))

def Carries (b : StalkCoordinates M) (c : StalkCoordinates N)
    (d : ∀ z : S, O z) : Prop :=
  ∀ (U : X.Opens) (s : Γ(M,U)), ∃ t : Γ(N,a ⁻¹ᵁ U),
    ∀ y (h : y ∈ a ⁻¹ᵁ U), c y (germ N t y h) =
      d y * (a.stalkMap y).hom (b (a y) (germ M s (a y) h))

variable {b : StalkCoordinates M} {c : StalkCoordinates N} {d : ∀ z : S, O z}

theorem carry (law : FrameImage a b c d) : Carries a b c d := by
  intro U s
  let r := fun y : ↥(a ⁻¹ᵁ U) => (c y.val).symm
    (d y.val * (a.stalkMap y.val).hom (b (a y.val) (germ M s (a y.val) y.property)))
  suffices sol : ∃ t : Γ(N,a ⁻¹ᵁ U), ∀ y (h : y ∈ a ⁻¹ᵁ U), germ N t y h = r ⟨y,h⟩ by
    obtain ⟨t,ht⟩ := sol
    exact ⟨t,fun y h => (c y).eq_symm_apply.mp (ht y h)⟩
  apply realizeByGerms N r
  rintro ⟨z,hz⟩
  obtain ⟨W,e,V,i,hv,t,ht⟩ := law z
  let T := U ⊓ W
  let l : T ≤ U := inf_le_left
  let k : T ≤ W := inf_le_right
  obtain ⟨p,hp⟩ := (Frames.bij M W e k).surjective (cutM M l s)
  let Z := (a ⁻¹ᵁ T) ⊓ V
  let j : Z ≤ V := inf_le_right
  let q : Z ≤ a ⁻¹ᵁ T := inf_le_left
  refine ⟨Z,fun _ h => l (q h),⟨⟨hz,i hv⟩,hv⟩,
    res q ((a.app T).hom p) • cutM N j t,fun y h => ?_⟩
  apply (c y).injective
  dsimp only [r]
  rw [LinearEquiv.apply_symm_apply,gsmul,gcut,map_smul,smul_eq_mul,ht,at_res,
    ← gcut M l (a y) (q h),← hp]
  erw [Frames.at_times M W e k (a y) (q h) p,map_smul,smul_eq_mul,map_mul]
  erw [a.germ_stalkMap_apply]
  exact mul_left_comm _ _ _

theorem times {u : StalkCoordinates L} {v : StalkCoordinates B} {k : ∀ z : S, O z}
    (h : Carries a b c d) (g : Carries a u v k) (l : IsLine L) (r : IsLine B) :
    ∃ (w : StalkCoordinates (tensor M L)) (t : StalkCoordinates (tensor N B)),
      Carries a w t (fun z => d z * k z) := by
  obtain ⟨P⟩ := lawsOfLine _ l
  obtain ⟨Q⟩ := lawsOfLine _ r
  refine ⟨P.step b u,Q.step c v,?_⟩
  intro U s
  let w := fun y : ↥(a ⁻¹ᵁ U) => (Q.step c v y.val).symm
    (d y.val * k y.val * (a.stalkMap y.val).hom
      (P.step b u (a y.val) (germ _ s (a y.val) y.property)))
  suffices sol : ∃ t : Γ(tensor N B,a ⁻¹ᵁ U), ∀ y (p : y ∈ a ⁻¹ᵁ U), germ _ t y p = w ⟨y,p⟩ by
    obtain ⟨t,ht⟩ := sol
    exact ⟨t,fun y p => (Q.step c v y).eq_symm_apply.mp (ht y p)⟩
  apply realizeByGerms _ w
  rintro ⟨z,hz⟩
  obtain ⟨V,i,hv,A,D,e⟩ := splitNear l U s (a z) hz
  obtain ⟨t,ht⟩ := h V A
  obtain ⟨p,hp⟩ := g V D
  refine ⟨a ⁻¹ᵁ V,fun _ hx => i hx,hv,pairSec N B t p,fun y hy => ?_⟩
  apply (Q.step c v y).injective
  dsimp only [w]
  erw [LinearEquiv.apply_symm_apply,← e (a y) hy,Q.pairFormula,P.pairFormula,ht,hp,map_mul]
  ring

theorem powers (h : Carries a b c d) (l : IsLine M) (r : IsLine N) (j : ℕ) :
    IsLine (tensorPow M j) ∧
    ∃ (w : StalkCoordinates (tensorPow M j)) (t : StalkCoordinates (tensorPow N j)),
      Carries a w t (fun z => d z ^ j) := by
  induction j with
  | zero =>
    obtain ⟨P⟩ := lawsOfLine _ l
    obtain ⟨Q⟩ := lawsOfLine _ r
    refine ⟨fun _ => ⟨⊤,trivial,⟨Iso.refl _⟩⟩,P.unit,Q.unit,carry a ?_⟩
    intro z
    refine ⟨⊤,Iso.refl _,a ⁻¹ᵁ ⊤,le_rfl,trivial,(1 : Γ(S,a ⁻¹ᵁ ⊤)),fun y hy => ?_⟩
    have eq : Frames.frame (tensorPow M 0) ⊤ (Iso.refl _) = (1 : Γ(X,⊤)) := rfl
    erw [eq,P.unit_one ⊤ (a y) trivial,Q.unit_one _ y hy]
    simp
  | succ j ih =>
    obtain ⟨line,w,t,ht⟩ := ih
    have eq {T : Scheme.{0}} (A : T.Modules) : tensorPow A (j+1) = tensor (tensorPow A j) A :=
      Function.iterate_succ_apply' (fun C => tensor C A) j _
    rw [eq,eq]
    refine ⟨tensorLine line l,?_⟩
    simpa only [pow_succ] using times a ht h l r


theorem denseTest [AlgebraicGeometry.IsIntegral X] (i : sp BinaryPolynomial ⟶ S)
    (hi : DenseRange (i ≫ a)) [IsOpenImmersion (i ≫ a)] (line : IsLine M)
    {s t : Γ(M,⊤)}
    (eq : ∀ y : S, (a.stalkMap y).hom (b (a y) (germ M s (a y) trivial)) =
      (a.stalkMap y).hom (b (a y) (germ M t (a y) trivial))) : s = t := by
  apply germ_ext M
  intro x hx
  obtain ⟨V,hv,⟨e⟩⟩ := line x
  obtain ⟨p,hp⟩ := hi.exists_mem_open V.isOpen ⟨x,hv⟩
  let z := (i ≫ a) p
  have same : germ M s z trivial = germ M t z trivial := by
    apply (b z).injective
    apply (ConcreteCategory.bijective_of_isIso ((i ≫ a).stalkMap p)).injective
    dsimp only [z]
    rw [Scheme.Hom.stalkMap_comp]
    exact congrArg (i.stalkMap p).hom (eq (i p))
  let l : V ≤ ⊤ := le_top
  obtain ⟨v,hv'⟩ := (Frames.bij M V e.symm le_rfl).surjective (cutM M l s)
  obtain ⟨w,hw⟩ := (Frames.bij M V e.symm le_rfl).surjective (cutM M l t)
  obtain ⟨q,hq⟩ := R27Line65.coord M e.symm z hp
  have E : germ M (Frames.times M V e.symm le_rfl v) z hp =
      germ M (Frames.times M V e.symm le_rfl w) z hp := by
    rw [hv',hw,gcut,gcut]; exact same
  rw [Frames.at_times,Frames.at_times] at E
  have H := congrArg q E
  rw [map_smul,map_smul,hq,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at H
  have vw : v = w := germ_injective_of_isIntegral _ z hp H
  rw [← gcut M l x hv,← hv',vw,hw,gcut]

theorem injection [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral S]
    (π : X ⟶ sp ℚ) (σ : S ⟶ sp ℚ) (i : sp BinaryPolynomial ⟶ S)
    (hi : DenseRange (i ≫ a)) [IsOpenImmersion (i ≫ a)] (line : IsLine M)
    (h : Carries a b c d) (n : ∀ z, d z ≠ 0) :
    letI := globals π M
    letI := globals σ N
    ∃ F : Γ(M,⊤) →ₗ[ℚ] Γ(N,⊤), Function.Injective F ∧ ∀ s y,
      c y (germ N (F s) y trivial) =
        d y * (a.stalkMap y).hom (b (a y) (germ M s (a y) trivial)) := by
  let _ := globals π M
  let _ := globals σ N
  have top (s : Γ(M,⊤)) : ∃ t : Γ(N,⊤), ∀ y (k : y ∈ (⊤ : S.Opens)),
      c y (germ N t y k) = d y * (a.stalkMap y).hom (b (a y) (germ M s (a y) trivial)) := by
    simpa only [Scheme.Hom.preimage_top] using h ⊤ s
  choose t ht using top
  let F : Γ(M,⊤) →ₗ[ℚ] Γ(N,⊤) := AddMonoidHom.toRatLinearMap
    { toFun := t
      map_zero' := by
        apply germ_ext N
        intro x hx
        apply (c x).injective
        rw [ht]
        simp [germ]
      map_add' := by
        intro z w
        apply germ_ext N
        intro x hx
        apply (c x).injective
        rw [ht,show germ N (t z + t w) x hx = germ N (t z) x hx + germ N (t w) x hx
          from map_add (N.presheaf.germ ⊤ x hx).hom _ _,map_add,ht,ht,
          show germ M (z+w) (a x) trivial = germ M z (a x) trivial + germ M w (a x) trivial
          from map_add (M.presheaf.germ ⊤ (a x) trivial).hom _ _,map_add,map_add,mul_add] }
  refine ⟨F,fun z w e => ?_,fun s y => ht s y trivial⟩
  apply denseTest a (b := b) i hi line
  intro y
  apply mul_left_cancel₀ (n y)
  rw [← ht z y trivial,← ht w y trivial,show t z = t w from e]


/-- The exponent is for the full reduced boundary. Off the exceptional
divisor use u = 1. An invertible change of coordinates is allowed. -/
def Weight {T : Scheme.{0}} (u : ∀ z : T, O z) (e : T → ℕ) (d : ∀ z : T, O z) : Prop :=
  ∀ z, u z ≠ 0 ∧ (e z = 1 ∨ e z = 2) ∧ ∃ v : O z, IsUnit v ∧ d z = v * u z^(2-e z)

theorem weightNe [AlgebraicGeometry.IsIntegral S] {u : ∀ z : S, O z} {e : S → ℕ} (h : Weight u e d) (z : S) (j : ℕ) :
    d z ^ j ≠ 0 := by
  obtain ⟨hu,_,v,hv,r⟩ := h z
  rw [r]
  exact pow_ne_zero _ (mul_ne_zero hv.ne_zero (pow_ne_zero _ hu))

variable (Y : Seat59.Fixed f) (Z : Area58.Base f) (p : Z.X ⟶ Y.G.X)

abbrev logZ := logCanonicalBundle Z.π Z.Δ

variable (u : ∀ z : Z.X, O z) (e : Z.X → ℕ)

def LocalLaw : Prop :=
  ∃ (b : StalkCoordinates Y.bundle) (c : StalkCoordinates (logZ Z)) (d : ∀ z : Z.X, O z),
    Weight u e d ∧ FrameImage p b c d

theorem sections (plane : Z.ι ≫ p = Y.G.base.ι) (law : LocalLaw Y Z p u e) (j : ℕ) :
    letI := globals Y.G.π (tensorPow Y.bundle j)
    letI := globals Z.π (tensorPow (logZ Z) j)
    ∃ F : Γ(tensorPow Y.bundle j,⊤) →ₗ[ℚ] Γ(tensorPow (logZ Z) j,⊤), Function.Injective F := by
  have := Z.integral
  have : IsOpenImmersion (Z.ι ≫ p) := by rw [plane]; exact Y.G.base.openPlane
  have hd : DenseRange (Z.ι ≫ p) := by rw [plane]; exact Y.G.base.dense
  obtain ⟨b,c,d,w,h⟩ := law
  obtain ⟨l,B,C,t⟩ := powers p (carry p h) Y.isLine Z.line j
  obtain ⟨F,inj,_⟩ := injection p Y.G.π Z.π Z.ι hd l t (fun z => weightNe w z j)
  exact ⟨F,inj⟩

def FinitePowers : Prop :=
  ∀ j : ℕ, letI := globals Z.π (tensorPow (logZ Z) j)
    Module.Finite ℚ Γ(tensorPow (logZ Z) j,⊤)

theorem extend (plane : Z.ι ≫ p = Y.G.base.ι) (law : LocalLaw Y Z p u e)
    (dim : topologicalKrullDim Z.X = 2) (fin : FinitePowers Z) : R27Lists67.Extends Y Z := by
  refine ⟨dim.trans Y.adj.dim.symm,fun j => ?_⟩
  let _ := globals Y.G.π (tensorPow Y.bundle j)
  let _ := globals Z.π (tensorPow (logZ Z) j)
  have : Module.Finite ℚ Γ(tensorPow (logZ Z) j,⊤) := fin j
  obtain ⟨F,inj⟩ := sections Y Z p u e plane law j
  let J := F.comp (Y.adj.extend j).toLinearMap
  obtain ⟨r,hr,back⟩ := readout (Y.adj.W j) J (inj.comp (Y.adj.extend j).injective)
  exact ⟨fin j,r.toAddMonoidHom,hr,fun q hq => ⟨J ⟨q,hq⟩,back _⟩⟩
end Pull

namespace Joint
open Seat59
set_option maxHeartbeats 4600000
variable {I : G.X.IdealSheafData} (M : Joint G I)

theorem family : IsPullback M.j (M.a ≫ G.π) (M.p ≫ G.p) (spMap (algebraMap (𝓞 ℚ) ℚ)) :=
  M.square.paste_vert G.generic

theorem structural : M.w ≫ M.a ≫ G.π = spMap (algebraMap ℚ BinaryPolynomial) := by
  rw [← Category.assoc,M.plane]
  exact G.base.baseEq

def countModel : CountingModel (M.a ≫ G.π) :=
  let _ := M.project
  counting (M.p ≫ G.p) M.j M.family

def boundary (Q : BinaryPolynomial) (r : ℕ) : M.S.IdealSheafData :=
  let _ := M.openQ
  let U := PrimeSpectrum.basicOpen (Q - r)
  .vanishingIdeal ⟨(M.w '' (U : Set (PrimeSpectrum BinaryPolynomial)))ᶜ,
    (M.w.isOpenEmbedding.isOpenMap _ U.isOpen).isClosed_compl⟩

theorem trace (Q : BinaryPolynomial) (r : ℕ) (q : PrimeSpectrum BinaryPolynomial) :
    M.w q ∈ (M.boundary Q r).support ↔ Q - r ∈ q.asIdeal := by
  have := M.openQ
  change M.w q ∈ ((M.boundary Q r).support : Set M.S) ↔ _
  rw [boundary,Scheme.IdealSheafData.coe_support_vanishingIdeal]
  constructor
  · exact fun h => by
      by_contra he
      exact h ⟨q,(PrimeSpectrum.mem_basicOpen _ _).mpr he,rfl⟩
  rintro h ⟨x,hx,he⟩
  obtain rfl := M.w.isOpenEmbedding.injective he
  exact (PrimeSpectrum.mem_basicOpen _ _).mp hx h

theorem reduced (Q : BinaryPolynomial) (r : ℕ) :
    (M.boundary Q r).radical = M.boundary Q r := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  unfold boundary
  apply congrArg Scheme.IdealSheafData.vanishingIdeal
  exact SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

theorem inside (x : M.S) (h : M.j x ∈ Set.range M.v) : x ∈ Set.range M.w := by
  obtain ⟨t,ht⟩ := h
  have hx : G.j (M.a x) ∈ Set.range G.u := by
    refine ⟨t,?_⟩
    rw [← Scheme.Hom.comp_apply,← M.square.w,Scheme.Hom.comp_apply,← ht,
      ← Scheme.Hom.comp_apply,← M.whole.w,Category.id_comp]
  obtain ⟨q,hq⟩ := G.base.inside _ hx
  obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback M.rational q x hq
  exact ⟨z,hz⟩

def chart (Q : BinaryPolynomial) (r : ℕ) :
    Seat57.Chart M.countModel M.w (M.boundary Q r).support Q r (Seat58.OpenPlane G.B) :=
  ⟨M.v,M.openZ,Seat58.genericPlane G.pos,IsLocalization.Away.lift_eq _ (Seat58.rationalUnit G.pos),
    M.compare,M.inside,fun q => (M.trace Q r q).mp⟩


open EndCharts64 R27Tail65 Seat58 Seat57
attribute [local instance] Joint.openZ Joint.openQ Joint.domain Joint.proper Joint.project

theorem polar (h : ∃ H : Net G.X, Polar H) : ∃ H : Net M.S, Polar H := by
  obtain ⟨H,p⟩ := h
  let i : sp BinaryPolynomial ⟶ G.X := G.base.ι
  have : IsOpenImmersion i := G.base.openPlane
  obtain ⟨r⟩ := Global.field i Seat58.inc (IsFractionRing.injective _ _)
  have sep : IsSeparated ((M.a ≫ G.π) ≫ terminal.from _) := inferInstance
  rw [show (M.a ≫ G.π) ≫ terminal.from _ = terminal.from M.S from Subsingleton.elim _ _] at sep
  have := QuasiCompact.compactSpace_of_compactSpace (M.a ≫ G.π)
  exact stepPolar r _ M.generic H p

def Present (L : M.S.Modules) : Prop :=
  ∃ D : Net M.T, M.v.opensRange ≤ D.U D.o ∧ Nonempty (L ≅ (D.back M.j).L)

structure Package (L : M.S.Modules) where
  m : Model (M.a ≫ G.π) L
  b : StalkCoordinates L
  W : Whole m M.w
  atlas : Seat58.Atlas m b
  metric : Hermitian (M.a ≫ G.π) b

theorem package (one : G.B = 1) (pol : ∃ H : Net M.S, Polar H)
    (L : M.S.Modules) (pres : M.Present L) : Nonempty (M.Package L) := by
  obtain ⟨D,plane,⟨u⟩⟩ := pres
  let C := D.back M.j
  obtain ⟨F,_⟩ := Frames.localFrames L (isoLine C u)
  let b := F.basis
  let e := fun x => (matching C u b x).choose
  let s := fun i => u.inv.app _ (C.base i)
  have matchAt : ∀ i x hx, e x (germ L (s i) x hx) = C.f i x :=
    fun i x => (matching C u b x).choose_spec i
  let φ := pointIso L C e s matchAt
  let η := D.pullIso M.j ≪≫ φ.symm
  let m : Model (M.a ≫ G.π) L := ⟨M.T,M.p ≫ G.p,inferInstance,M.j,M.family,D.L,D.line,η⟩
  have sq : (Scheme.Modules.pullbackPushforwardAdjunction M.j).homEquiv _ _ η.hom =
      D.up M.j ≫ (Scheme.Modules.pushforward M.j).map φ.inv :=
    (Adjunction.homEquiv_naturality_right _ (D.targetMap M.j) φ.inv).trans
      (congrArg (· ≫ _) (D.forward M.j))
  have bc (i : D.I) {U : M.T.Opens} (h : U ≤ D.U i) (x : M.S)
      (hx : x ∈ M.j ⁻¹ᵁ U) : Generates L (restrictSection m (D.basis i h)) x hx := by
    let V := M.j ⁻¹ᵁ U
    have eq : φ.hom.app V (restrictSection m (D.basis i h)) =
        C.basis i (show V ≤ C.U i from fun _ p => h p) := by
      have p : restrictSection m (D.basis i h) = φ.inv.app V ((D.up M.j).app U (D.basis i h)) :=
        congrArg (fun g : D.L ⟶ Net.push M.j L => g.app U (D.basis i h)) sq
      rw [p,D.anchorUp]
      exact ConcreteCategory.congr_hom
        (((SheafOfModules.evaluation _ (Opposite.op V)).mapIso φ).inv_hom_id) _
    apply (coordUnit e _ _ _).mpr
    have atx : e x (germ L (restrictSection m (D.basis i h)) x hx) = C.f i x := by
      refine (congrArg (fun t : C.M V => t.val ⟨x,hx⟩) eq).trans ?_
      change atO V x hx 1 * C.f i x = _
      rw [map_one,one_mul]
    rw [atx]
    exact C.unit i x (h hx)
  let A := transfer m b (refineNet D).frames (fun z => bc _ ((refineNet D).sub z))
  have hu : IsUnit ((RingHom.id ZPlane) (G.B:ZPlane)) := by simp [one]
  let w : OpenPlane G.B →+* ZPlane := IsLocalization.Away.lift (G.B:ZPlane) hu
  have hw : toQ.comp w = genericPlane G.pos := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (G.B:ZPlane))
    apply RingHom.ext
    intro P
    simp only [w,RingHom.comp_apply,IsLocalization.Away.lift_eq,genericPlane,RingHom.id_apply]
  have wholeEq : spMap toQ ≫ spMap w ≫ M.v = M.w ≫ M.j := by
    rw [← Category.assoc,← M.compare]
    unfold spMap
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hw]
  let W : Whole m M.w := ⟨_,D.basis D.o plane,D.generates _ plane,bc _ plane,
    spMap w ≫ M.v,fun _ => ⟨_,rfl⟩,wholeEq⟩
  obtain ⟨H,h⟩ := pol
  have := QuasiCompact.compactSpace_of_compactSpace (M.a ≫ G.π)
  let metric := gauge b e (M.a ≫ G.π) (Classical.choice (R27Tail65.lists h C))
    (fun _ t => readLocal _ _ _ _ matchAt t)
  exact ⟨m,b,W,A.atlas,metric.metric⟩


theorem backPresent (D : Net G.Y) (full : G.u.opensRange ≤ D.U D.o) :
    M.Present ((D.back M.p).back M.j).L := by
  refine ⟨D.back M.p,?_,⟨Iso.refl _⟩⟩
  intro x hx
  obtain ⟨y,rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
  apply full
  apply Scheme.Hom.mem_opensRange.mpr
  exact ⟨y,by rw [← Scheme.Hom.comp_apply,← M.whole.w,Category.id_comp]⟩

end Joint

open EndCharts64 R27Tail65

/-- An actual integral system on each simultaneous modification.
This is the old twist pulled back. Identifying the new logarithmic
bundle requires its own presentation. -/
def Equipped (Y : Seat59.Fixed f) : Prop :=
  Y.G.B = 1 ∧ ∃ (ρ : Y.G.X ⟶ model.X) (D : Net Y.G.Y), Y.G.base.ι ≫ ρ = model.base.ι ∧
    Y.G.u.opensRange ≤ D.U D.o ∧
    ∀ A B, ∃ M : Joint Y.G ((baseNet A B f).comap ρ),
      (∃ H : Net M.S, Polar H) ∧ Nonempty (M.Package ((D.back M.p).back M.j).L) ∧
      (∀ L : M.S.Modules, M.Present L → Nonempty (M.Package L)) ∧
      (∀ q : PrimeSpectrum BinaryPolynomial, M.w q ∈ (M.boundary f Y.r).support ↔
        f - Y.r ∈ q.asIdeal)

theorem equip (Y : Seat59.Fixed f) (h : Starts Y) (D : Net Y.G.Y)
    (full : Y.G.u.opensRange ≤ D.U D.o) (pol : ∃ H : Net Y.G.X, Polar H) :
    Equipped Y := by
  obtain ⟨one,_,ρ,plane,modif⟩ := h
  refine ⟨one,ρ,D,plane,full,fun A B => ?_⟩
  obtain ⟨M⟩ := modif A B
  have q := M.polar pol
  exact ⟨M,q,M.package one q _ (M.backPresent D full),M.package one q,M.trace f Y.r⟩

theorem equipped (tails : R27Canonical64.Tails) : OnChoice tails (@Equipped) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  obtain ⟨D,H,full⟩ := EndCharts64.build (y := z.y) hd z.valid
  have pol := polarization H
  have st := onTrace z t (meet z t hd)
  unfold Y
  split <;> rename_i g
  · rw [ite_eq_left g] at st
    exact equip _ st D full pol
  rw [ite_eq_right g] at st
  exact equip _ st D full pol



namespace Joint
set_option maxHeartbeats 3800000
attribute [local instance] Joint.openZ Joint.openQ Joint.domain Joint.proper Joint.project
variable (Y : Seat59.Fixed f) {I : Y.G.X.IdealSheafData} (M : Joint Y.G I)
abbrev log := logCanonicalBundle (M.a ≫ Y.G.π) (M.boundary f Y.r)

def surfaceBase (sm : Smooth (M.a ≫ Y.G.π)) (nc : HasNormalCrossings (M.boundary f Y.r))
    (pres : M.Present (log Y M)) : Area58.Base f where
  r := Y.r
  genuine := Y.genuine
  X := M.S
  π := M.a ≫ Y.G.π
  smooth := sm
  proper := inferInstance
  integral := M.domain
  ι := M.w
  compat := M.structural
  dense := M.w.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  Δ := M.boundary f Y.r
  nc := nc
  line := by
    obtain ⟨D,_,⟨u⟩⟩ := pres
    exact isoLine _ u
  M := M.countModel
  B := Y.G.B
  positive := Y.G.pos
  A := Seat58.OpenPlane Y.G.B
  localizes := inferInstance
  chart := M.chart f Y.r

/-- Sufficient local input in the case this graph is already smooth.
All real equations are for the very same generated package. -/
theorem useGraph (one : Y.G.B = 1) (pol : ∃ H : Net M.S, Polar H)
    (sm : Smooth (M.a ≫ Y.G.π)) (nc : HasNormalCrossings (M.boundary f Y.r))
    (pres : M.Present (log Y M)) (u : ∀ z : M.S, O z) (e : M.S → ℕ)
    (law : Pull.LocalLaw Y (surfaceBase Y M sm nc pres) M.a u e)
    (fin : Pull.FinitePowers (surfaceBase Y M sm nc pres))
    (h : Y.big) (T : Tests) :
    let X := surfaceBase Y M sm nc pres
    let P := Classical.choice (M.package one pol _ pres)
    (∀ B : Big X.π (log Y M),
      Germs (Y := Y) (Seat59.comparison ⟨X,B⟩ P.W P.atlas P.metric) M.a T) →
      Scalar.ModelAt Y h (Y.strip h) T := by
  intro X P work
  have ext := Pull.extend Y X M.a u e M.plane law M.dim fin
  exact .inr ⟨X,M.a,rfl,M.plane,rfl,ext,P.m,P.b,P.W,P.atlas,P.metric,
    fun B => (allGerms (Y := Y) _ _ _).mpr (work B)⟩
end Joint

namespace Twist
open Seat58 Seat59 R27Line65
set_option maxHeartbeats 4200000
variable {X S : Scheme.{0}}

/-- Net of an existing line, without a choice of a general fibre. -/
theorem present [Nonempty X] (L : X.Modules) (F : LocalFrames L) :
    ∃ D : Net X, Nonempty (L ≅ D.L) := by
  let b := F.basis
  let f := fun i x : X => if hx : x ∈ F.U i then b x (germ L (F.t i) x hx) else 1
  have eq (i x : X) (h : x ∈ F.U i) : b x (germ L (F.t i) x h) = f i x := by
    simp only [f,dite_eq_left h]
  have unit (i x : X) (h : x ∈ F.U i) : IsUnit (f i x) := by
    rw [← eq i x h]
    exact (coordUnit b _ _ _).mp (F.gen i x h)
  have change (i j : X) : ∃ r : Γ(X,F.U i ⊓ F.U j), ∀ x (h : x ∈ F.U i ⊓ F.U j),
      f i x = atO _ x h r * f j x := by
    let U := F.U i ⊓ F.U j
    let z := fun x : ↥U => f i x.val * Ring.inverse (f j x.val)
    suffices sol : ∃ r : Γ(X,U), ∀ x (h : x ∈ U), atO U x h r = z ⟨x,h⟩ by
      obtain ⟨r,hr⟩ := sol
      refine ⟨r,fun x h => ?_⟩
      rw [hr]
      dsimp only [z]
      rw [mul_assoc,Ring.inverse_mul_cancel _ (unit j x h.2),mul_one]
    apply realizeFunctions z
    rintro ⟨x,hx⟩
    obtain ⟨V,k,l,hv,r,hr⟩ := spreadScalar L (F.t j) (F.t i) x hx.2 hx.1 (F.gen j x hx.2)
    refine ⟨V,le_inf l k,hv,r,fun y h => ?_⟩
    have H : f i y = atO V y h r * f j y := by
      rw [← eq i y (l h),← eq j y (k h),← gcut L l y h,← gcut L k y h]
      change cutM L l (F.t i) = r • cutM L k (F.t j) at hr
      rw [hr,gsmul,map_smul,smul_eq_mul]
    dsimp only [z]
    rw [H,mul_assoc,Ring.mul_inverse_cancel _ (unit j y (k h)),mul_one]
  let D : Net X := ⟨X,F.U,Classical.arbitrary _,fun x => ⟨x,F.mem x⟩,f,unit,change⟩
  exact ⟨D,⟨pointIso L D b F.t eq⟩⟩

/-- Coherent exceptional equation in the coordinates of O(E).
Every actual local generator, including a nonunit, gives the same section. -/
def Positive (J : S.IdealSheafData) (E : Net S) (w : ∀ z : S, O z) : Prop :=
  ∀ i : E.I, ∃ r : Γ(S,E.U i), ∀ z (h : z ∈ E.U i),
    w z = E.f i z * atO _ z h r ∧ atO _ z h r ≠ 0 ∧ idealAt J z = Ideal.span {atO _ z h r}

theorem effective [AlgebraicGeometry.IsIntegral S] [IsAffineHom (pullback.diagonal (terminal.from S))]
    (J : S.IdealSheafData) (eff : IsEffectiveCartier J) :
    ∃ (E : Net S) (w : ∀ z : S, O z), Positive J E w := by
  obtain ⟨o,_⟩ := covered J eff (Classical.arbitrary S)
  let E := (excPlus J eff o).val
  obtain ⟨k,_,hu,hr⟩ := exceptionalChange J eff o
  choose i hi using covered J eff
  let w := fun z => E.f (k (i z)) z * atO _ z (hi z) (i z).r
  refine ⟨E,w,fun j => ?_⟩
  obtain ⟨l,rfl⟩ := k.surjective j
  have a : E.U (k l) ≤ l.U := (hu l).le
  refine ⟨res a l.r,fun z h => ?_⟩
  have hz : z ∈ E.U (k (i z)) ⊓ E.U (k l) := ⟨(hu (i z)).symm ▸ hi z,h⟩
  rw [at_res]
  refine ⟨?_,l.nz z (a h),?_⟩
  · dsimp only [w]
    rw [E.tr_spec _ _ z hz,mul_right_comm,hr (i z) l z (hi z) (a h) hz,mul_comm]
  rw [idealAt_affine J z l.V (a h),l.eqn,Ideal.map_span,Set.image_singleton]

variable {J : S.IdealSheafData} {E : Net S} {w : ∀ z : S, O z}

theorem twistMap (p : S ⟶ X) (D : Net X) (pos : Positive J E w)
    {L : X.Modules} {N : S.Modules} (u : L ≅ D.L) (n : ℕ)
    (v : N ≅ ((D.back p).prod (E.pow n)).L) :
    ∃ (b : StalkCoordinates L) (c : StalkCoordinates N),
      Pull.Carries p b c (fun z => w z ^ n) := by
  let A := (D.back p).prod (E.pow n)
  obtain ⟨F,_⟩ := Frames.localFrames L (isoLine D u)
  obtain ⟨G,_⟩ := Frames.localFrames N (isoLine A v)
  let b := fun x => (matching D u F.basis x).choose
  let c := fun z => (matching A v G.basis z).choose
  let s := fun i => u.inv.app _ (D.base i)
  let t := fun i => v.inv.app _ (A.base i)
  have hs : ∀ i x hx, b x (germ L (s i) x hx) = D.f i x :=
    fun i x => (matching D u F.basis x).choose_spec i
  have ht : ∀ i x hx, c x (germ N (t i) x hx) = A.f i x :=
    fun i x => (matching A v G.basis x).choose_spec i
  refine ⟨b,c,fun U a => ?_⟩
  let V := p ⁻¹ᵁ U
  let y := fun z : ↥V => w z.val ^ n * (p.stalkMap z.val).hom
    (b (p z.val) (germ L a (p z.val) z.property))
  have ok : y ∈ A.pieces V := by
    rintro ⟨i,j⟩
    obtain ⟨q,hq⟩ := readLocal L D b s hs a i
    obtain ⟨r,hr⟩ := pos j
    let W := V ⊓ A.U (i,j)
    let l : W ≤ p ⁻¹ᵁ (U ⊓ D.U i) := fun _ h => ⟨h.1,h.2.1⟩
    let k : W ≤ E.U j := fun _ h => h.2.2
    refine ⟨res l ((p.app _).hom q) * (res k r)^n,fun z h m => ?_⟩
    have hz : z ∈ W := ⟨h,m⟩
    change w z ^ n * (p.stalkMap z).hom (b (p z) (germ L a (p z) h)) =
      atO W z hz _ * ((p.stalkMap z).hom (D.f i (p z)) * E.f j z ^ n)
    have e : b (p z) (germ L a (p z) h) = atO (U ⊓ D.U i) (p z) (l hz) q * D.f i (p z) :=
      hq (p z) h m.1
    erw [e,(hr z m.2).1,map_mul (atO W z hz),map_pow,at_res,at_res,map_mul,
      p.germ_stalkMap_apply,mul_pow]
    ring
  obtain ⟨r,hr⟩ := (pointBij N A c t ht V).surjective ⟨y,ok⟩
  exact ⟨r,fun z h => congrArg (fun g : A.M V => g.val ⟨z,h⟩) hr⟩
end Twist

namespace Twist
open Seat58 Seat59 R27Line65
set_option maxHeartbeats 4000000
variable {S : Scheme.{0}} {J : S.IdealSheafData} {E : Net S} {w : ∀ z : S, O z}

theorem generator [AlgebraicGeometry.IsIntegral S] (pos : Positive J E w) (z : S) :
    w z ≠ 0 ∧ idealAt J z = Ideal.span {w z} := by
  obtain ⟨i,h⟩ := E.cover z
  obtain ⟨r,hr⟩ := pos i
  obtain ⟨eq,n,H⟩ := hr z h
  have unit := E.unit i z h
  rw [H,eq]
  refine ⟨mul_ne_zero unit.ne_zero n,?_⟩
  ext x
  rw [Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨Ring.inverse (E.f i z) * t,?_⟩
    rw [mul_mul_mul_comm,Ring.mul_inverse_cancel _ unit,one_mul,ht]
  exact fun h' => dvd_trans (dvd_mul_left _ _) h'

variable (Y : Seat59.Fixed f) {I : Y.G.X.IdealSheafData} (M : Joint Y.G I)
attribute [local instance] Joint.domain Joint.proper

/-- Actual signed twists on the simultaneous graph. We take the Cartier
exceptional ideal of the joint blowup with its scheme multiplicities.
An equality to the new log bundle is not asserted. -/
def Comparison (D : Net Y.G.X) (C : Net M.S) (w : ∀ z : M.S, O z) : Prop :=
  Nonempty (Y.bundle ≅ D.L) ∧ Positive (I.comap M.a) C w ∧
  (∀ z, w z ≠ 0 ∧ idealAt (I.comap M.a) z = Ideal.span {w z}) ∧
  ∀ e : ℕ, e = 1 ∨ e = 2 →
  ∀ (N : M.S.Modules), Nonempty (N ≅ ((D.back M.a).prod (C.pow (2-e))).L) →
  ∀ j : ℕ, letI := globals Y.G.π (tensorPow Y.bundle j)
    letI := globals (M.a ≫ Y.G.π) (tensorPow N j)
    ∃ (b : StalkCoordinates (tensorPow Y.bundle j)) (c : StalkCoordinates (tensorPow N j))
      (F : Γ(tensorPow Y.bundle j,⊤) →ₗ[ℚ] Γ(tensorPow N j,⊤)), Function.Injective F ∧
      ∀ s z, c z (germ _ (F s) z trivial) = (w z ^ (2-e))^j *
        (M.a.stalkMap z).hom (b (M.a z) (germ _ s (M.a z) trivial))

theorem compare : ∃ (D : Net Y.G.X) (C : Net M.S) (w : ∀ z : M.S, O z),
    Comparison Y M D C w := by
  obtain ⟨D,⟨u⟩⟩ := present Y.bundle Y.C.frames
  have sep : IsSeparated ((M.a ≫ Y.G.π) ≫ terminal.from _) := inferInstance
  rw [show (M.a ≫ Y.G.π) ≫ terminal.from _ = terminal.from M.S from Subsingleton.elim _ _] at sep
  obtain ⟨C,w,pos⟩ := effective _ M.generic.cartier
  refine ⟨D,C,w,⟨u⟩,pos,generator pos,?_⟩
  rintro e _ N ⟨v⟩ j
  obtain ⟨b,c,t⟩ := twistMap M.a D pos u (2-e) v
  obtain ⟨l,B,H,g⟩ := Pull.powers M.a t Y.isLine (isoLine _ v) j
  have : IsOpenImmersion (M.w ≫ M.a) := by rw [M.plane]; exact Y.G.base.openPlane
  have hd : DenseRange (M.w ≫ M.a) := by rw [M.plane]; exact Y.G.base.dense
  exact ⟨B,H,Pull.injection M.a Y.G.π (M.a ≫ Y.G.π) M.w hd l g
    (fun z => pow_ne_zero _ (pow_ne_zero _ (generator pos z).1))⟩

theorem graphExtends (sm : Smooth (M.a ≫ Y.G.π)) (nc : HasNormalCrossings (M.boundary f Y.r))
    (pres : M.Present (Joint.log Y M)) (fin : Pull.FinitePowers (Joint.surfaceBase Y M sm nc pres))
    {D : Net Y.G.X} {C : Net M.S} {w : ∀ z : M.S, O z} (cp : Comparison Y M D C w)
    (e : ℕ) (he : e = 1 ∨ e = 2)
    (eq : Nonempty (Joint.log Y M ≅ ((D.back M.a).prod (C.pow (2-e))).L)) :
    R27Lists67.Extends Y (Joint.surfaceBase Y M sm nc pres) := by
  let X := Joint.surfaceBase Y M sm nc pres
  apply (rankCriterion Y X).mpr
  refine ⟨M.dim.trans Y.adj.dim.symm,fun j => ?_⟩
  let _ := globals Y.G.π (tensorPow Y.bundle j)
  let _ := globals (M.a ≫ Y.G.π) (tensorPow (Joint.log Y M) j)
  have : Module.Finite ℚ Γ(tensorPow (Joint.log Y M) j,⊤) := fin j
  obtain ⟨_,_,F,inj,_⟩ := cp.2.2.2 e he (Joint.log Y M) eq j
  let A := F.comp (Y.adj.extend j).toLinearMap
  have ia : Function.Injective A := inj.comp (Y.adj.extend j).injective
  have le := LinearMap.finrank_le_finrank_of_injective ia
  exact ⟨fin j,le⟩
end Twist

/-- The same graph carries the three primitive pencils, the exact level,
the integral frame construction and both possible section comparisons. -/
def SimultaneousAt (Y : Seat59.Fixed f) : Prop :=
  Y.G.B = 1 ∧ ∃ (ρ : Y.G.X ⟶ model.X) (D : Net Y.G.Y), Y.G.base.ι ≫ ρ = model.base.ι ∧
    Y.G.u.opensRange ≤ D.U D.o ∧
    ∀ A B, ∃ M : Joint Y.G ((baseNet A B f).comap ρ),
      (∃ H : Net M.S, Polar H) ∧ Nonempty (M.Package ((D.back M.p).back M.j).L) ∧
      (∀ L : M.S.Modules, M.Present L → Nonempty (M.Package L)) ∧
      (∀ q : PrimeSpectrum BinaryPolynomial, M.w q ∈ (M.boundary f Y.r).support ↔
        f - Y.r ∈ q.asIdeal) ∧
      (∀ Q ∈ [A,B,f], ∀ z : M.S, ∃ g : O z, g ≠ 0 ∧
        idealAt ((centreIdeal Q).comap (M.a ≫ ρ)) z = Ideal.span {g}) ∧
      ∃ (P : Net Y.G.X) (C : Net M.S) (w : ∀ z : M.S, O z), Twist.Comparison Y M P C w

theorem selectedGraph (tails : R27Canonical64.Tails) : OnChoice tails (@SimultaneousAt) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  obtain ⟨one,ρ,D,plane,full,build⟩ :=
    equipped tails cap f hf ns ng np nb nm cl gi cmp sm sf
  refine ⟨one,ρ,D,plane,full,fun A B => ?_⟩
  obtain ⟨M,pol,old,anyL,lev⟩ := build A B
  exact ⟨M,pol,old,anyL,lev,principal M,Twist.compare Y M⟩

end R27Model68
end
