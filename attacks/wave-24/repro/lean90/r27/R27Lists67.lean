import R27Lists67Data
noncomputable section
namespace R27Lists67
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
local instance : NumberField ground := ⟨⟩

/-- Remove one passing axis from a divisibility certificate. This also
works when the coordinate has been replaced by the inactive factor 1. -/
theorem peel {R : Type} [CommRing R] [IsDomain R] {p a z : R}
    (hp : IsUnit p ∨ Prime p) (d : a ∣ p*z) :
    (∃ b, a = p*b ∧ b ∣ z) ∨ a ∣ z := by
  obtain ⟨c,hc⟩ := d
  have nz : p ≠ 0 := hp.elim IsUnit.ne_zero Prime.ne_zero
  have h : p ∣ a*c := ⟨z,hc.symm⟩
  rcases hp.elim (fun u => Or.inl (show p ∣ a from u.dvd)) (fun r => r.dvd_or_dvd h) with d|d
  · obtain ⟨b,rfl⟩ := d
    exact .inl ⟨b,rfl,c,mul_left_cancel₀ nz (hc.trans (mul_assoc p b c))⟩
  obtain ⟨b,rfl⟩ := d
  exact .inr ⟨b,mul_left_cancel₀ nz (hc.trans (mul_left_comm a p b))⟩

namespace Parameters
variable {I : Axes} {w : XY} (C : Parameters I w)

theorem factor {a : C.R} (d : C.Supported a) :
    ∃ (u : C.R) (i j : ℕ), IsUnit u ∧ a = u * C.x^i * C.y^j := by
  obtain ⟨m,n,h⟩ := d
  induction m generalizing a with
  | zero =>
    rw [pow_zero,one_mul] at h
    induction n generalizing a with
    | zero =>
      rw [pow_zero] at h
      exact ⟨a,0,0,isUnit_of_dvd_one h,by simp⟩
    | succ n ih =>
      rw [pow_succ'] at h
      rcases peel C.py h with ⟨b,rfl,d⟩|d
      · obtain ⟨u,i,j,hu,rfl⟩ := ih d
        exact ⟨u,i,j+1,hu,by rw [pow_succ]; ring⟩
      exact ih d
  | succ m ih =>
    rw [pow_succ',mul_assoc] at h
    rcases peel C.px h with ⟨b,rfl,d⟩|d
    · obtain ⟨u,i,j,hu,rfl⟩ := ih d
      exact ⟨u,i+1,j,hu,by rw [pow_succ]; ring⟩
    exact ih d

theorem unitValue {a : C.R} (h : IsUnit a) : C.val a w ≠ 0 := by
  obtain ⟨b,e⟩ := h.exists_right_inv
  have m := (C.mul a b).self_of_nhds
  rw [e,C.one.self_of_nhds] at m
  exact left_ne_zero_of_mul (m.symm ▸ one_ne_zero : C.val a w * C.val b w ≠ 0)

theorem powers (a : C.R) (i : ℕ) :
    ∀ᶠ t in 𝓝 w, C.val (a^i) t = C.val a t ^ i := by
  induction i with
  | zero => simpa only [pow_zero] using C.one
  | succ i ih =>
    filter_upwards [ih,C.mul (a^i) a] with t ht h
    rw [pow_succ,pow_succ,h,ht]

theorem expand {a : C.R} (h : C.Supported a) :
    ∃ (u : XY → ℝ) (i j : ℕ), ContinuousAt u w ∧ u w ≠ 0 ∧
    ∀ᶠ t in 𝓝 w, C.val a t = u t * (I.a t).1^i * (I.a t).2^j := by
  obtain ⟨u,i,j,hu,rfl⟩ := C.factor h
  refine ⟨C.val u,i,j,C.cont u,C.unitValue hu,?_⟩
  filter_upwards [C.mul (u*C.x^i) (C.y^j),C.mul u (C.x^i),C.powers C.x i,
    C.powers C.y j,C.left,C.right] with t m n p q l r
  rw [m,n,p,q,l,r]

theorem monomial {a : C.R} (h : C.Supported a) : AxisUnit I w (C.val a) := by
  obtain ⟨u,i,j,c,n,h⟩ := C.expand h
  refine ⟨u,i,j,c,n,?_⟩
  filter_upwards [h] with t ht _
  rwa [zpow_natCast,zpow_natCast]

theorem verticalUnit {g : XY → ℝ} (h : C.Vertical g) : AxisUnit I w g := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  have v := C.monomial hb
  obtain ⟨u,i,j,c,n,r⟩ := times (C.monomial ha) (invert v)
  refine ⟨u,i,j,c,n,?_⟩
  filter_upwards [r,live v,e] with t ht hn he ok
  rw [← ht ok,← he ok,mul_inv_cancel_right₀ (hn ok)]

/-- The finite reading includes its zeros. A pole uses the reciprocal
unit and the actual nonnegative orders of the two active coordinates. -/
theorem clearPencil {g : XY → ℝ} (h : C.Pencil g) : Cleared I w g := by
  obtain ⟨a,b,h,d,e⟩ := h
  rcases h with ha|hb
  · obtain ⟨u,i,j,c,n,r⟩ := C.expand d
    refine .inr ⟨i,j,fun t => C.val a t / u t,(C.cont a).div c n,
      div_ne_zero (C.unitValue ha) n,?_⟩
    filter_upwards [r,c.eventually_ne n,e] with t ht hn he ok
    apply (eq_div_iff hn).mpr
    rw [← he ok,ht]
    ring
  have n := C.unitValue hb
  refine .inl ⟨fun t => C.val a t / C.val b t,(C.cont a).div (C.cont b) n,?_⟩
  filter_upwards [(C.cont b).eventually_ne n,e] with t hn he ok
  exact (eq_div_iff hn).mpr (he ok)

theorem wordOfRoute {g : XY → XY} (h : C.Route g) : ∃ J, Word I w g J := by
  induction h with
  | origin => exact ⟨_,.base⟩
  | shift c _ ih =>
    obtain ⟨J,r⟩ := ih
    have e : elementary (fun p : XY => (p.1-c,p.2)) 1 := by
      simpa only [pow_zero,mul_one] using eshear c 0
    exact ⟨_,.post r e⟩
  | swap _ ih =>
    obtain ⟨J,r⟩ := ih
    exact ⟨_,.post r eswap⟩
  | reciprocal _ v ih =>
    obtain ⟨J,r⟩ := ih
    exact ⟨_,.inv r (C.verticalUnit v)⟩
  | exceptional _ v ih =>
    obtain ⟨J,r⟩ := ih
    exact ⟨_,.exc r (C.verticalUnit v)⟩

end Parameters

section Real
variable {f : BinaryPolynomial} {s : Surface f} {P : Piece s} {v : InfinitePlace ground}
  {q y : P.R →+* ℂ} {z : Plane}

theorem evalContinuous {R : Type} [CommRing R] (a : R) :
    Continuous (fun p : R →+* ℂ => p a) :=
  (continuous_apply a).comp (continuous_induced_dom (f := fun p : R →+* ℂ => (p : R → ℂ)))

theorem closedReal (R : Type) [CommRing R] : IsClosed {p : R →+* ℂ | RealPoint p} := by
  simp only [RealPoint,Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_eq (evalContinuous a).star (evalContinuous a)

/-- Conjugate the actual lift, using the rational evaluation before
cancelling the open immersion. No assertion of real density is involved. -/
theorem liftReal (e : Over P v y z) : RealPoint y := by
  let c := starRingEnd ℂ
  let r := v.embedding.comp (algebraMap ℚ ground)
  have fixed : c.comp (r.comp (evalZ z)) = r.comp (evalZ z) := by
    rw [← RingHom.comp_assoc,RingHom.ext_rat (c.comp r) r]
  have comp {A B : Type} [CommRing A] [CommRing B] (a : B →+* ℂ) (b : A →+* B) :
      spMap a ≫ spMap b = spMap (a.comp b) := by
    unfold spMap
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  have point : atPoint s v z = spMap (r.comp (evalZ z)) ≫ s.ι := by
    change spMap v.embedding ≫ (spMap ((algebraMap ℚ ground).comp (evalZ z)) ≫ s.ι) = _
    rw [← Category.assoc,comp]
  have eq : spMap (c.comp y) ≫ P.i = spMap y ≫ P.i := by
    rw [← comp,Category.assoc,show spMap y ≫ P.i = _ from e,point,← Category.assoc,comp,fixed]
  have h : c.comp y = y := congrArg CommRingCat.Hom.hom
    (congrArg Quiver.Hom.unop (Scheme.Spec.map_injective ((cancel_mono P.i).mp eq)))
  exact fun a => DFunLike.congr_fun h a

theorem limitReal (lim : ∀ z₀, ∃ᶠ y in 𝓝 q, ∃ z, Over P v y z ∧ z ≠ z₀) :
    RealPoint q := by
  apply (closedReal P.R).mem_of_frequently_of_tendsto _ (tendsto_id (α := P.R →+* ℂ))
  exact (lim 0).mono fun _ h => liftReal h.choose_spec.1

/-- A section of the parameter map on a prescribed subset, continuous
at the single distinguished fibre. Compactness rules out distant returns. -/
theorem recover {A : Type} [TopologicalSpace A] {q : A} {w : XY}
    {K S : Set A} {u : A → XY} (ck : IsCompact K) (cu : ContinuousOn u K)
    (one : ∀ y ∈ K, u y = w → y = q)
    (sub : S ⊆ K) (inj : Set.InjOn u S) :
    ∃ ξ : XY → A, ξ w = q ∧ ContinuousAt ξ w ∧ ∀ y ∈ S, ξ (u y) = y := by
  let ξ := fun t : XY => if h : ∃ y ∈ S, u y = t then h.choose else q
  have dich (t : XY) : ξ t = q ∨ (ξ t ∈ S ∧ u (ξ t) = t) := by
    unfold ξ
    split
    · rename_i h
      exact .inr h.choose_spec
    exact .inl rfl
  have atw : ξ w = q := (dich w).elim id (fun h => one _ (sub h.1) h.2)
  refine ⟨ξ,atw,?_,?_⟩
  · rw [ContinuousAt,atw]
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨U,uv,op,qu⟩ := mem_nhds_iff.mp hV
    have closed := ((ck.diff op).image_of_continuousOn (cu.mono Set.sdiff_subset)).isClosed
    have out : w ∉ u '' (K \ U) := by
      rintro ⟨y,⟨hy,n⟩,e⟩
      exact n ((one _ hy e).symm ▸ qu)
    filter_upwards [closed.isOpen_compl.mem_nhds out] with t ht
    change ξ t ∈ V
    apply uv
    rcases dich t with h|h
    · rwa [h]
    exact by_contra fun bad => ht ⟨ξ t,⟨sub h.1,bad⟩,h.2⟩
  intro y hy
  have h : ∃ x ∈ S, u x = u y := ⟨y,hy,rfl⟩
  unfold ξ
  rw [dite_eq_left h]
  exact inj h.choose_spec.1 hy h.choose_spec.2

theorem inverseOnSamples {u : (P.R →+* ℂ) → XY} {w : XY} {K : Set (P.R →+* ℂ)}
    (ck : IsCompact K) (nb : K ∈ 𝓝 q) (cu : ContinuousOn u K)
    (one : ∀ y ∈ K, RealPoint y → u y = w → y = q) (g : XY → XY)
    (law : ∀ᶠ y in 𝓝 q, ∀ z, Over P v y z → g (u y) = start.p z) :
    ∃ ξ : XY → (P.R →+* ℂ), ξ w = q ∧ ContinuousAt ξ w ∧
      ∀ᶠ y in 𝓝 q, ∀ z, Over P v y z → ξ (u y) = y := by
  let S := {y ∈ K | ∃ z, Over P v y z ∧ g (u y) = start.p z}
  have sub : S ⊆ K ∩ {p | RealPoint p} := fun _ h => ⟨h.1,liftReal h.2.choose_spec.1⟩
  have inj : Set.InjOn u S := by
    rintro a ⟨_,z,ha,ea⟩ b ⟨_,r,hb,eb⟩ e
    have same := start.inj (ea.symm.trans ((congrArg g e).trans eb))
    subst r
    have eq := (cancel_mono P.i).mp (show spMap a ≫ P.i = spMap b ≫ P.i from
      Eq.trans ha (Eq.symm hb))
    exact congrArg CommRingCat.Hom.hom (congrArg Quiver.Hom.unop (Scheme.Spec.map_injective eq))
  obtain ⟨ξ,hξ,cξ,r⟩ := recover (ck.inter_right (closedReal P.R))
    (cu.mono Set.inter_subset_left) (fun y h => one y h.1 h.2) sub inj
  refine ⟨ξ,hξ,cξ,?_⟩
  filter_upwards [nb,law] with y hy h z hz
  exact r y ⟨hy,z,hz,h z hz⟩

theorem chartWord (F : LogFrame s) (T : Tests) (P : Piece s)
    (v : InfinitePlace ground) (q : P.R →+* ℂ) (l : LocalChart F T P v q) :
    BoundaryWord F start.p T P v q := by
  obtain ⟨I,w,C,g,u,K,a,b,path,tests,ck,nb,cu,uq,one,nz,h⟩ := l
  obtain ⟨J,word⟩ := C.wordOfRoute path
  obtain ⟨_,_,d,det,der⟩ := sound word
  obtain ⟨ξ,eq,cξ,inv⟩ := inverseOnSamples (v := v) ck nb cu one g (by
    filter_upwards [h] with y hy z hz
    exact (hy (liftReal hz) z hz).2.1)
  have ca : ContinuousAt (fun t => ξ t a) w := (evalContinuous a).continuousAt.comp cξ
  have cb : ContinuousAt (fun t => ξ t b) w := (evalContinuous b).continuousAt.comp cξ
  have n : ξ w b ≠ 0 := by rwa [eq]
  have cont := cu.continuousAt nb
  have tend : Tendsto u (𝓝 q) (𝓝 w) := uq ▸ cont
  refine ⟨I,w,g,J,u,ξ,fun t => ξ t a / ξ t b,word,fun i => C.clearPencil (tests i),
    cont,uq,cξ,ca.div cb n,?_⟩
  filter_upwards [h,inv,(evalContinuous b).continuousAt.eventually_ne nz,
    tend.eventually der] with y hy iy ny dy z hz
  obtain ⟨ok,read,vol⟩ := hy (liftReal hz) z hz
  refine ⟨ok,read,iy z hz,?_⟩
  unfold Coeff
  rw [iy z hz]
  unfold volume at vol ⊢
  dsimp only at vol
  rw [(dy ok).2.fderiv,det] at vol
  apply mul_right_cancel₀ ny
  rw [vol]
  field_simp

theorem boundaryOfReal {Y : Seat59.Fixed f} {F : LogFrame s} {a : s.X ⟶ Y.G.X}
    {T : Tests} (h : RealCharts (Y := Y) F a T) :
    Boundary (Y := Y) F a start.p T := by
  intro A v i q hq out lim
  exact chartWord F T _ v q (h A v i q hq out lim (limitReal lim))
end Real

/-- There is one field for the pair, the shifted product, all rational
coefficients and every conjugate. No uniform field across shifts is needed. -/
theorem normalField (D : PairData) (r : IsAlgebraic ℚ D.r)
    (c : IsAlgebraic ℚ D.c) (d : IsAlgebraic ℚ D.c') : Coefficients D := by
  let A := algebraicClosure ℚ ℂ
  let i : ℝ →ₐ[ℚ] ℂ := (algebraMap ℝ ℂ).toRatAlgHom
  let x : A := ⟨_,mem_algebraicClosure_iff.mpr (c.algHom i)⟩
  let y : A := ⟨_,mem_algebraicClosure_iff.mpr (d.algHom i)⟩
  let z : A := ⟨_,mem_algebraicClosure_iff.mpr (r.algHom i)⟩
  let S : Set A := {x,y,z}
  let E := IntermediateField.adjoin ℚ S
  have fs : S.Finite := by simp [S]
  let _ := fs.fintype
  let _ : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun a _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral)
  let K := IntermediateField.normalClosure ℚ E A
  have inside : S ⊆ (K : Set A) := fun _ h =>
    IntermediateField.le_normalClosure E (IntermediateField.subset_adjoin ℚ S h)
  let _ : Normal ℚ K := IsNormalClosure.normal (K := E)
  let e := K.equivMap A.val
  refine ⟨K.map A.val,Module.Finite.equiv e.toLinearEquiv,Normal.of_algEquiv e,
    (K.mem_map).mpr ⟨x,inside (by simp [S]),rfl⟩,
    (K.mem_map).mpr ⟨y,inside (by simp [S]),rfl⟩,
    (K.mem_map).mpr ⟨z,inside (by simp [S]),rfl⟩⟩

section Refinement
variable {f : BinaryPolynomial} {Y : Seat59.Fixed f} {X : Area58.Base f}

/-- Extract a linear injection from existence of extensions and
uniqueness on the dense open. No splitting or surjectivity is used. -/
theorem liftSections (h : Extends Y X) (j : ℕ) :
    let L := tensorPow (logCanonicalBundle X.π X.Δ) j
    letI := globals X.π L
    ∃ φ : Y.adj.W j →ₗ[ℚ] Γ(L,⊤), Function.Injective φ := by
  intro L
  let _ := globals X.π L
  obtain ⟨_,read,inj,ext⟩ := h.2 j
  choose sec law using fun p : Y.adj.W j => ext p.val p.property
  let lift : Y.adj.W j →+ Γ(L,⊤) :=
    { toFun := sec
      map_zero' := inj (by rw [law,map_zero]; rfl)
      map_add' := fun p q => inj (by rw [map_add,law,law,law]; rfl) }
  refine ⟨lift.toRatLinearMap,fun p q eq => Subtype.ext ?_⟩
  change sec p = sec q at eq
  rw [← law p,← law q,eq]

theorem keepBig (h : Extends Y X) (b : Y.big) :
    Big X.π (logCanonicalBundle X.π X.Δ) := by
  obtain ⟨d,e,c,g⟩ := b
  refine ⟨d,h.1.trans e,c,g.mono fun j hj => hj.trans (Nat.mul_le_mul_left c ?_)⟩
  rw [Y.adj.rank]
  let L := tensorPow (logCanonicalBundle X.π X.Δ) j
  let _ := globals X.π L
  let _ : Module.Finite ℚ Γ(L,⊤) := (h.2 j).1
  obtain ⟨φ,inj⟩ := liftSections h j
  exact LinearMap.finrank_le_finrank_of_injective inj

/-- One and two old branches in the a-chart b=a t. The old product is
a^e times the strict part. The new product has a single exceptional a.
The equality is polynomial and does not cancel at a=0. -/
theorem logPull {R : Type} [CommRing R] (a t : R) (e : ℕ) (he : e = 1 ∨ e = 2) :
    a * (a * t^(e-1)) = a^(2-e) * (a * (a*t)^(e-1)) := by
  rcases he with rfl|rfl <;> norm_num

theorem logInject {R : Type} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0)
    (e j : ℕ) (he : e = 1 ∨ e = 2) :
    (2-e:ℕ)+e = 2 ∧ Function.Injective (fun b : R => (a^(2-e))^j*b) := by
  exact ⟨by omega,fun _ _ eq => mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ ha)) eq⟩

theorem integralFrame (s : Surface f) (m : Model s.π s.L) (b : StalkCoordinates s.L)
    (W : Seat59.Whole m s.ι) (D : Seat58.Atlas m b) (H : Hermitian s.π b) :
    let F := Seat59.comparison s W D H
    F.Q = 1 ∧ ∀ z w e, Seat57.Frame m b (s.pt z) w e →
      algebraMap ground (Kv w) (F.a z / e) ∈ Ov w ∧
      algebraMap ground (Kv w) (e / F.a z) ∈ Ov w :=
  ⟨rfl,fun z w e h => W.compare s.compat D z w e h⟩

theorem resolve {h : Y.big} {F : LogFrame (Y.surface h)} {T : Tests}
    (work : GeometryAt Y h F T) : Resolution Y T := by
  rcases work with a|⟨X,a,eq,plane,base,extend,m,b,W,D,H,r⟩
  · exact onSelected h F T (boundaryOfReal a)
  have B := keepBig extend h
  exact ⟨⟨X,B⟩,Seat59.comparison ⟨X,B⟩ W D H,a,fun _ => eq,plane,base,
    boundaryOfReal (r B)⟩

theorem lists (work : Family Y) (h : Y.big) (F : LogFrame (Y.surface h)) : ListsAt Y := by
  intro G hg A B k hk el same
  obtain ⟨a,b⟩ := work h F G hg A B k hk el same
  refine ⟨resolve a,?_⟩
  intro D ht hr hc hd
  exact resolve (b D ht hr hc hd (normalField D hr hc hd))

theorem realChartsAt (work : Family Y) (h : Y.big) (F : LogFrame (Y.surface h)) : ChartsAt Y :=
  charts (lists work h F)
end Refinement

section Orbit
abbrev Poly (K : IntermediateField ℚ ℂ) := MvPolynomial (Fin 2) K
def evaluate (K : IntermediateField ℚ ℂ) (x : XY) : Poly K →+* ℂ :=
  MvPolynomial.eval₂Hom K.val.toRingHom ![(x.1:ℂ),(x.2:ℂ)]

def rational (K : IntermediateField ℚ ℂ) (P : BinaryPolynomial) : Poly K :=
  MvPolynomial.map (algebraMap ℚ K) P

theorem rationalRead (K : IntermediateField ℚ ℂ) (P : BinaryPolynomial) (x : XY) :
    evaluate K x (rational K P) = (plain P x : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evaluate,rational,plain,Faces59.readAt,liftRat]
  | add P Q h k =>
    unfold evaluate rational plain Faces59.readAt liftRat at *
    simp only [map_add,Complex.ofReal_add,h,k]
  | mul_X P i h =>
    unfold evaluate rational plain Faces59.readAt liftRat at *
    simp only [map_mul,MvPolynomial.map_X,MvPolynomial.eval_X,Complex.ofReal_mul,h]
    fin_cases i <;> simp

/-- A finite invariant family containing the three readings with their
indices retained even if two polynomials coincide. -/
def OrbitList (T : Tests) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ K) (_ : Normal ℚ K)
    (P : Fin 3 → Poly K) (L : Finset (Poly K)),
    (∀ i x, evaluate K x (P i) = (T i x : ℂ)) ∧
    (∀ i, P i ∈ L) ∧ (∀ Q, Q ∈ L ↔ ∃ (σ : K ≃ₐ[ℚ] K) (i : Fin 3),
      MvPolynomial.map σ.toAlgHom.toRingHom (P i) = Q) ∧
    (∀ Q ∈ L, ∀ σ : K ≃ₐ[ℚ] K, MvPolynomial.map σ.toAlgHom.toRingHom Q ∈ L)

theorem orbitOf {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] [Normal ℚ K]
    {T : Tests} (P : Fin 3 → Poly K) (eq : ∀ i x, evaluate K x (P i) = (T i x : ℂ)) :
    OrbitList T := by
  let h := fun a : (K ≃ₐ[ℚ] K) × Fin 3 => MvPolynomial.map a.1.toAlgHom.toRingHom (P a.2)
  let L := (Set.finite_range h).toFinset
  have mem (Q) : Q ∈ L ↔ ∃ (σ : K ≃ₐ[ℚ] K) (i : Fin 3),
      MvPolynomial.map σ.toAlgHom.toRingHom (P i) = Q := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun ⟨⟨σ,i⟩,e⟩ => ⟨σ,i,e⟩,fun ⟨σ,i,e⟩ => ⟨(σ,i),e⟩⟩
  refine ⟨K,inferInstance,inferInstance,P,L,eq,?_,mem,?_⟩
  · intro i
    refine (mem _).mpr ⟨AlgEquiv.refl,i,?_⟩
    change MvPolynomial.map (RingHom.id K) (P i) = _
    ext d; simp [MvPolynomial.coeff_map]
  intro Q hQ σ
  obtain ⟨τ,i,rfl⟩ := (mem Q).mp hQ
  refine (mem _).mpr ⟨τ.trans σ,i,?_⟩
  rw [MvPolynomial.map_map]
  rfl

theorem axesOrbit (f A B : BinaryPolynomial) : OrbitList (axesList f A B) := by
  let K : IntermediateField ℚ ℂ := ⊥
  apply orbitOf (K := K) ![rational K A,rational K B,rational K f]
  intro i x
  fin_cases i <;> exact rationalRead K _ x

theorem productOrbit (f A B : BinaryPolynomial) (D : PairData) (ht : D.t = 0)
    (field : Coefficients D) : OrbitList (productList f A B D) := by
  obtain ⟨K,fin,nor,hc,hd,hr⟩ := field
  let c : K := ⟨_,hc⟩
  let d : K := ⟨_,hd⟩
  let r : K := ⟨_,hr⟩
  let U := rational K A - MvPolynomial.C c * rational K B - MvPolynomial.C r
  let V := rational K A - MvPolynomial.C d * rational K B
  apply orbitOf (K := K) ![U*V,V,rational K f]
  intro i x
  have const (a : K) : evaluate K x (MvPolynomial.C a) = (a : ℂ) := by simp [evaluate]
  fin_cases i
  · change evaluate K x (U*V) =
      (((plain A x-D.c*plain B x-D.r)*(plain A x-D.c'*plain B x-D.t) : ℝ) : ℂ)
    simp [U,V,ht,map_mul,map_sub,const,rationalRead,c,d,r]
  · change evaluate K x V = ((plain A x-D.c'*plain B x-D.t : ℝ) : ℂ)
    simp [V,ht,map_mul,map_sub,const,rationalRead,d]
  exact rationalRead K _ x
end Orbit

section Assembly
open R27Canonical64 R27Terminal63 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Seat54
variable {f : BinaryPolynomial} {U : Blowup60.Tower f}

/-- Expose the common level rather than just its guard. -/
def ExactList (Y : Seat59.Fixed f) (T : Tests) : Prop :=
  OrbitList T ∧ ∃ (s : Surface f) (F : LogFrame s) (a : s.X ⟶ Y.G.X),
    s.r = Y.r ∧ s.ι ≫ a = Y.G.base.ι ∧ a ≫ Y.G.π = s.π ∧
    Boundary (Y := Y) F a start.p T

theorem exactList {Y : Seat59.Fixed f} {T : Tests}
    (sf : Squarefree (f - (Y.r : BinaryPolynomial))) (family : OrbitList T)
    (r : Resolution Y T) : ExactList Y T := by
  obtain ⟨s,F,a,guard,p,q,d⟩ := r
  exact ⟨family,s,F,a,guard sf,p,q,d⟩

theorem ExactList.resolution {Y : Seat59.Fixed f} {T : Tests}
    (r : ExactList Y T) : Resolution Y T := by
  obtain ⟨_,s,F,a,eq,p,q,d⟩ := r
  exact ⟨s,F,a,fun _ => eq,p,q,d⟩

theorem atLevel (Y : Seat59.Fixed f) (sf : Squarefree (f - (Y.r:BinaryPolynomial)))
    (work : Family Y) (h : Y.big) (F : LogFrame (Y.surface h))
    (G : Lattice) (hg : Area58.reach G) (A B : BinaryPolynomial) (k : ℝ) (hk : |k| = 1)
    (el : elementary (fun x => (plain A x,plain B x)) k)
    (same : ∀ z, (plain A (start.p z),plain B (start.p z)) = G.p z) :
    ExactList Y (axesList f A B) ∧ ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r →
      IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' → ExactList Y (productList f A B D) := by
  obtain ⟨a,b⟩ := work h F G hg A B k hk el same
  refine ⟨exactList sf (axesOrbit f A B) (resolve a),?_⟩
  intro D ht hr hc hd
  have field := normalField D hr hc hd
  exact exactList sf (productOrbit f A B D ht field) (resolve (b D ht hr hc hd field))

theorem needs (Y : Seat59.Fixed f) (sf : Squarefree (f - (Y.r:BinaryPolynomial)))
    (work : Family Y) : Needs Y := by
  intro h F G hg A B k hk el same
  obtain ⟨a,b⟩ := atLevel Y sf work h F G hg A B k hk el same
  exact ⟨a.resolution,fun D ht hr hc hd => (b D ht hr hc hd).resolution⟩

theorem universal (work : Geometry) (Y : Seat59.Fixed f)
    (sf : Squarefree (f - (Y.r:BinaryPolynomial))) : Needs Y :=
  needs Y sf (work Y sf)

theorem selectedLevel (z : Reached U) (t : Trace z.y) (m : Meeting z t) :
    let A := if Squarefree (f - (z.fixed.r:BinaryPolynomial)) ∧ z.fixed.big then z.fixed
      else Meeting.A z t m
    Squarefree (f - (A.r:BinaryPolynomial)) ∧ A.G = z.fixed.G ∧
      (Squarefree (f - (z.fixed.r:BinaryPolynomial)) → z.fixed.big → A = z.fixed) := by
  intro A
  unfold A
  split
  · rename_i yes
    exact ⟨yes.1,rfl,fun _ _ => rfl⟩
  rename_i no
  exact ⟨m.reduced,rfl,fun sf b => (no ⟨sf,b⟩).elim⟩

theorem atOne (z : Reached U) (t : Trace z.y) (m : Meeting z t)
    (work : Chosen z t m) : AtOne z t m := by
  unfold Chosen at work
  unfold AtOne
  split
  · rename_i yes
    rw [ite_eq_left yes] at work
    exact needs z.fixed yes.1 work
  rename_i no
  rw [ite_eq_right no] at work
  exact needs (Meeting.A z t m) m.reduced work

theorem chosenOf (work : Geometry) (z : Reached U) (t : Trace z.y) (m : Meeting z t) :
    Chosen z t m := by
  unfold Chosen
  split
  · rename_i yes
    exact work z.fixed yes.1
  exact work (Meeting.A z t m) m.reduced

theorem finish (z : Reached U) (t : Trace z.y) (hd : 0 < f.totalDegree)
    (work : Chosen z t (meet z t hd)) (escape : ¬z.fixed.big → Low z.fixed → ¬LinearGrowth z) :
    (∀ h : z.fixed.big, LogFrame (z.fixed.surface h) → ChartsAt z.fixed) ∧
    (¬z.fixed.big → Low z.fixed → OnePower z) :=
  finishOne z t hd _ (atOne z t _ work) escape

theorem guarded (tails : Tails) (work : Geometry) : Guarded tails := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t
  exact chosenOf work z t (meet z t hd)

theorem residual (tails : Tails) (work : Guarded tails) (low : Escape tails) : Residual tails := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t
  exact ⟨atOne z t (meet z t hd) (work cap f hf ns ng np nb nm cl gi cmp sm),
    low cap f hf ns ng np nb nm cl gi cmp sm⟩

theorem remaining67 (tails : Tails) (work : Guarded tails) (low : Escape tails) :
    R27Plane65.Remaining tails := discharge tails (residual tails work low)

theorem planes67 (tails : Tails) (work : Guarded tails) (low : Escape tails) :
    PlaneWork target (planeT further (endGoal tails)) :=
  finalPlanes tails (residual tails work low)

theorem tails67 : R27Canonical64.Tails :=
  R27Tail65.tails (R27Line65.exactReduction.mpr (R27Initial66.descend @R27Step66.successor))

theorem joinSector (tails : Tails) (a : SectorPart tails true) (b : SectorPart tails false) :
    R27Sector66.Frontier tails := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res obs neg
  have both : (R27Sector65.Composed z.fixed → R27Sector65.Ruled f) ∧
      (R27Sector65.PlaneCoordinate f → R27Sector65.LastStep s t f) :=
    a s t f hs hd hi hu ns arc cl gi cmp sm miss small res obs neg
  refine ⟨?_,both.2⟩
  by_cases comp : R27Sector65.Composed z.fixed
  · exact both.1 comp
  have other : ¬R27Sector65.Composed z.fixed → R27Sector65.Ruled f :=
    b s t f hs hd hi hu ns arc cl gi cmp sm miss small res obs neg
  exact other comp

theorem assemble (tv : TVSpec) (tails : Tails) (sectors : R27Sector66.Frontier tails)
    (r : Residual tails) : PolynomialValues.Statement :=
  finalApplication tv tails (R27Sector66.sectorFromFrontier tails sectors) r

theorem application (tv : TVSpec) (tails : Tails) (sectors : R27Sector66.Frontier tails)
    (low : Escape tails) (work : Guarded tails) : PolynomialValues.Statement :=
  assemble tv tails sectors (residual tails work low)

theorem strongest (tv : TVSpec) (sectors : R27Sector66.Frontier tails67)
    (low : Escape tails67) (work : Guarded tails67) : PolynomialValues.Statement :=
  application tv tails67 sectors low work

theorem splitApplication (tv : TVSpec) (a : SectorPart tails67 true) (b : SectorPart tails67 false)
    (low : Escape tails67) (work : Guarded tails67) : PolynomialValues.Statement :=
  strongest tv (joinSector tails67 a b) low work
end Assembly
end R27Lists67
end

noncomputable section
namespace R27Lists67
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 260000
local instance : NumberField ground := ⟨⟩
variable {f : BinaryPolynomial} {s : Surface f}

/-- The exceptional coefficient on either affine blowup chart, in the
chart's own ordered coordinates. Swapping the output changes both signs. -/
theorem logJacobian (p : XY) (e : ℕ) (he : e = 1 ∨ e = 2) :
    (fderiv ℝ blow p).det * (p.1 * p.2^(e-1)) =
      p.1^(2-e) * ((blow p).1 * (blow p).2^(e-1)) := by
  rw [(blowD p).fderiv,matDet]
  simpa only [one_mul,zero_mul,sub_zero,blow] using logPull p.1 p.2 e he

/-- The signed coefficient products agree at an overlap, without dividing
by the level or assuming that either local frame has the same basis. -/
theorem overlap (F : LogFrame s) (P Q : Piece s) (v : InfinitePlace ground)
    (z : Plane) (y : P.R →+* ℂ) (x : Q.R →+* ℂ)
    {I I' : Axes} {J J' : XY → ℝ} {a b : ℂ} {t u : XY}
    (e : Over P v y z) (e' : Over Q v x z)
    (r : Coeff F P v I J z y t a) (r' : Coeff F Q v I' J' z x u b) :
    (volume I J t : ℂ) * a * frameValue F P y =
      (volume I' J' u : ℂ) * b * frameValue F Q x ∧
    |volume I J t| * (‖a‖ * normFrame F P y) =
      |volume I' J' u| * (‖b‖ * normFrame F Q x) :=
  ⟨Eq.trans (Eq.symm r) r',(density F P v e r).symm.trans (density F Q v e' r')⟩

/-- A necessary test for trying the identity surface first. At a shared
limit, a single reading cannot repeatedly take two distinct finite values. -/
theorem separate (F : LogFrame s) (T : Tests) (P : Piece s) (v : InfinitePlace ground)
    (q : P.R →+* ℂ) (i : Fin 3) (r : BoundaryWord F start.p T P v q) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ c : ℝ,
      (∃ᶠ y in 𝓝 q, ∃ z, Over P v y z ∧ T i (start.p z) = c) → c * b = a := by
  obtain ⟨I,w,g,J,u,ξ,k,_,read,cu,eq,_,_,near⟩ := r
  suffices ∃ a b : XY → ℝ, ContinuousAt a w ∧ ContinuousAt b w ∧
      (a w ≠ 0 ∨ b w ≠ 0) ∧ ∀ᶠ t in 𝓝 w, I.ok t → T i (g t) * b t = a t by
    obtain ⟨a,b,ca,cb,h,law⟩ := this
    refine ⟨a w,b w,h,?_⟩
    intro c freq
    by_contra fail
    have away := ((continuousAt_const (y := c) |>.mul cb).sub ca).eventually_ne
      (sub_ne_zero.mpr fail)
    have lim : Tendsto u (𝓝 q) (𝓝 w) := eq ▸ cu
    obtain ⟨y,⟨z,hy,hz⟩,ny,ly,ay⟩ :=
      (freq.and_eventually (near.and (lim.eventually (law.and away)))).exists
    obtain ⟨ok,back,_,_⟩ := ny z hy
    exact ay (sub_eq_zero.mpr (by rw [← hz,← back]; exact ly ok))
  rcases read i with ⟨a,ca,h⟩|⟨m,n,a,ca,nz,h⟩
  · exact ⟨a,fun _ => 1,ca,continuousAt_const,.inr one_ne_zero,
      h.mono fun t ht ok => (mul_one _).trans (ht ok)⟩
  refine ⟨a,fun t => (I.a t).1^m * (I.a t).2^n,ca,?_,.inl nz,?_⟩
  · rcases I with ⟨l,r⟩
    cases l <;> cases r <;> simp only [Axes.a,ax,ite_true,Bool.false_eq_true,ite_false] <;>
      fun_prop
  filter_upwards [h] with t ht ok
  rw [← mul_assoc]
  exact ht ok

theorem obstruct {Y : Seat59.Fixed f} {a : s.X ⟶ Y.G.X} (F : LogFrame s)
    (T : Tests) (A : Boxes s) (v : InfinitePlace ground) (j : A.I)
    (q : (A.P j).R →+* ℂ) (hq : q ∈ (A.P j).K)
    (out : supp ((spMap q ≫ (A.P j).i) ≫ a) ∉ R27Tail65.Affine.U Y.G.base.ι)
    (i : Fin 3) (c d : ℝ) (ne : c ≠ d)
    (hc : ∃ᶠ y in 𝓝 q, ∃ z, Over (A.P j) v y z ∧ T i (start.p z) = c)
    (hd : ∃ᶠ y in 𝓝 q, ∃ z, Over (A.P j) v y z ∧ T i (start.p z) = d) :
    ¬ Boundary (Y := Y) F a start.p T := by
  intro h
  have lim : ∀ z₀, ∃ᶠ y in 𝓝 q, ∃ z, Over (A.P j) v y z ∧ z ≠ z₀ := by
    intro z₀
    by_cases e : T i (start.p z₀) = c
    · exact hd.mono fun _ ⟨z,l,r⟩ => ⟨z,l,fun k => ne (e.symm.trans (k ▸ r))⟩
    exact hc.mono fun _ ⟨z,l,r⟩ => ⟨z,l,fun k => e (k ▸ r)⟩
  obtain ⟨x,b,nz,e⟩ := separate F T _ v q i (h A v j q hq out lim)
  have nb : b ≠ 0 := by
    intro z
    rw [z] at nz
    exact (nz.resolve_right (not_not.mpr rfl)) ((e c hc).symm.trans (by rw [z,mul_zero]))
  exact ne (mul_right_cancel₀ nb ((e c hc).trans (e d hd).symm))
end R27Lists67
end
