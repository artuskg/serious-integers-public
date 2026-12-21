import R27Germs70Origin

/-! Comparison of the two actual sections by means of their common generic fibre. -/
noncomputable section
namespace R27Germs70
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter R27Lists67 R27Model68 EndCharts64
open R27Refine69 Blowup60
open R27Tail65 hiding ev
attribute [local instance] MvPolynomial.gradedAlgebra Origin62.integralPlane
open scoped Topology Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
attribute [local instance] Seat59.IntegralPlane.smooth Seat59.IntegralPlane.proper
  Seat59.IntegralPlane.integral Seat59.IntegralPlane.project Seat59.IntegralPlane.op
  Differential.Site.smooth Differential.Site.proper Differential.Site.integral Differential.Site.op
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 6500
local instance : NumberField ground := ⟨⟩

namespace Normalize
open Origin62 Seat58 R27Line65
open R27Refine69.Differential (Site before logPair K differentials jac jacVal volPair)
variable {f : BinaryPolynomial}

/-- A single rational reading which is regular everywhere on the plane is
a polynomial. Glue the actual local representatives using injectivity. -/
theorem polynomial (x : Site) (b : Kxy)
    (h : ∀ z : x.X, z ∈ Differential.planeU x → ∃ t : O z, Differential.atField x z t = b) :
    ∃ p : BinaryPolynomial, inc p = b := by
  choose w hw using h
  let w' : ∀ z : ↥(Differential.planeU x), O z.val := fun z => w z.val z.property
  have e : ∀ z : ↥(Differential.planeU x), ∃ (V : x.X.Opens) (i : V ≤ Differential.planeU x), z.val ∈ V ∧
      ∃ s : Γ(x.X,V), ∀ y (h : y ∈ V), atO V y h s = w' ⟨y,i h⟩ := by
    intro z
    obtain ⟨U,p,a,ha⟩ := x.X.presheaf.exists_germ_eq (x := z.val) (w' z)
    let i : U ⊓ Differential.planeU x ≤ U := inf_le_left
    refine ⟨_,inf_le_right,⟨p,z.property⟩,res i a,fun y hy => ?_⟩
    apply Differential.atField_inj x y
    rw [at_res,Differential.atRead,← Differential.atRead x z.val U p]
    exact (congrArg (Differential.atField x z.val) ha).trans
      ((hw z.val z.property).trans (hw _ _).symm)
  obtain ⟨a,ha⟩ := realizeFunctions w' e
  let h₀ := Differential.inside x (Differential.plane_ne x)
  refine ⟨(onPatch x.ι).symm a,?_⟩
  rw [← Differential.planeRead x,RingEquiv.apply_symm_apply,← Differential.atRead x _ _ h₀,ha]
  exact hw _ _

theorem globalUnit (x : Site) (b : Kxy)
    (h : ∀ z : x.X, z ∈ Differential.planeU x → ∃ t : O z, IsUnit t ∧ Differential.atField x z t = b) :
    ∃ p : BinaryPolynomial, IsUnit p ∧ inc p = b := by
  obtain ⟨p,hp⟩ := polynomial x b (fun z k => (h z k).imp fun _ e => e.2)
  have inv (z : x.X) (k : z ∈ Differential.planeU x) : ∃ t : O z, Differential.atField x z t = b⁻¹ := by
    obtain ⟨t,u,e⟩ := h z k
    obtain ⟨w,hw⟩ := u.exists_right_inv
    have l := congrArg (Differential.atField x z) hw
    rw [map_mul,map_one,e] at l
    exact ⟨w,eq_inv_of_mul_eq_one_right l⟩
  obtain ⟨q,hq⟩ := polynomial x _ inv
  have nb : b ≠ 0 := by
    obtain ⟨t,u,e⟩ := h _ (Differential.inside x (Differential.plane_ne x))
    rw [← e];exact (u.map _).ne_zero
  refine ⟨p,isUnit_iff_exists_inv.mpr ⟨q,?_⟩,hp⟩
  apply IsFractionRing.injective BinaryPolynomial Kxy
  change inc (p*q) = Seat58.inc 1
  rw [map_mul,hp,hq,mul_inv_cancel₀ nb,map_one]

theorem cutOnPlane (Z : Stage f) (sf : Squarefree (f-(Z.r:BinaryPolynomial)))
    (z : Z.G.X) (h : z ∈ Differential.planeU (before Z)) :
    idealAt (Closed.levelD Z) z =
      Ideal.span {atO _ z h (onPatch Z.G.base.ι (f-Z.r))} := by
  let j := Z.G.base.ι
  let p : BinaryPolynomial := f-Z.r
  let U := PrimeSpectrum.basicOpen p
  let V : Z.G.X.Opens := j ''ᵁ U
  have ht : Closed.levelD Z = vanishing (X := Z.G.X) (V : Set Z.G.X)ᶜ := by
    unfold Closed.levelD Seat59.divisor vanishing
    apply congrArg Scheme.IdealSheafData.vanishingIdeal
    apply SetLike.coe_injective
    erw [TopologicalSpace.Closeds.coe_closure,V.isOpen.isClosed_compl.closure_eq]
    rfl
  have rad : (Ideal.span {onPatch j p}).IsRadical := by
    intro a ha
    obtain ⟨n,hn⟩ := ha
    rw [Ideal.mem_span_singleton] at hn ⊢
    have k := map_dvd (onPatch j).symm hn
    rw [RingEquiv.symm_apply_apply,map_pow] at k
    have l := map_dvd (onPatch j) (sf.isRadical n _ k)
    rwa [RingEquiv.apply_symm_apply] at l
  rw [ht]
  refine principalBoundary (patch j) V (onPatch j p) rad ?_ z h
  intro x hx
  rw [restriction j p x hx]
  change x ∈ j '' (U : Set (PrimeSpectrum BinaryPolynomial)) ↔ _
  exact ⟨fun ⟨y,k,e⟩ => ⟨y,e,(PrimeSpectrum.mem_basicOpen p y).mp k⟩,
    fun ⟨y,e,k⟩ => ⟨y,(PrimeSpectrum.mem_basicOpen p y).mpr k,e⟩⟩

abbrev xy (x : Site) (c : StalkCoordinates (K x)) :=
  jac x c (inc (MvPolynomial.X 0)) (inc (MvPolynomial.X 1))

theorem oriented (x : Site) (c : StalkCoordinates (K x)) (z : x.X) (h : z ∈ Differential.planeU x) :
    ∃ u : O z, IsUnit u ∧ xy x c = Differential.atField x z u * Differential.vol x c z := by
  let v (j : Fin 2) := onPatch x.ι (MvPolynomial.X j)
  have gen := R27Initial66.wedgeGenerates _ _
    (R27Initial66.chartDifferentials x.π (patch x.ι).property (onPatch x.ι)) z h
  have eq : Differential.form x (v 0) (v 1) =
      (R27Canonical64.Forms.elementary (differentials x)).app _ (fun j => R27Initial66.diff x.π (v j)) := by
    apply congrArg ((R27Canonical64.Forms.elementary (differentials x)).app _)
    funext j
    fin_cases j <;> rfl
  refine ⟨c z (germ _ (Differential.form x (v 0) (v 1)) z h),
    (coordUnit c _ z h).mp (by rw [eq];exact gen),?_⟩
  have k := jacVal x c z h (v 0) (v 1)
  unfold v at k
  rw [Differential.atRead,Differential.atRead,Differential.planeRead,Differential.planeRead] at k
  exact k

variable (Z : Stage f) (A : Differential.Data (before Z) (Closed.levelD Z))
  (E : Z.bundle ≅ logPair (before Z) (Closed.levelD Z))

abbrev mass {U : Z.G.X.Opens} (s : Γ(Z.bundle,U)) (h : Nonempty U) :=
  Differential.readG (before Z) A.total (germ _ (E.hom.app _ s) _ (Differential.inside (before Z) h))

theorem localMass {U : Z.G.X.Opens} (s : Γ(Z.bundle,U)) (z : Z.G.X) (h : z ∈ U)
    (g : Generates Z.bundle s z h) :
    ∃ u : O z, IsUnit u ∧ mass Z A E s ⟨⟨z,h⟩⟩ =
      Differential.atField (before Z) z u * (Differential.vol (before Z) A.c z *
        Differential.vol (before Z) A.d z) := by
  have gen := R27Step66.isoGen E.symm s z h g
  refine ⟨_,(coordUnit A.total (E.hom.app _ s) z h).mp gen,?_⟩
  exact (Differential.value (before Z) A.total z h (E.hom.app _ s)).trans
    (congrArg (_ * ·) (volPair _ A.c A.d A.laws z))

theorem whole (T : Travel.Tuple Z) (big : Big Z.G.π Z.bundle) :
    let F := Seat59.comparison (Assembly.surface Z big) T.W T.atlas T.metric
    Differential.planeU (before Z) ≤ F.U := by
  intro F z hz
  obtain ⟨w,_,rfl⟩ := hz
  change T.m.j (Z.G.base.ι w) ∈ T.W.V
  erw [← Scheme.Hom.comp_apply,← T.W.sq]
  exact T.W.inV _

theorem normalize (sf : Squarefree (f-(Z.r:BinaryPolynomial)))
    {U : Z.G.X.Opens} (s : Γ(Z.bundle,U)) (onPlane : Differential.planeU (before Z) ≤ U)
    (g : ∀ z h, Generates Z.bundle s z h) :
    ∃ p : BinaryPolynomial, IsUnit p ∧ inc (f-Z.r) *
      mass Z A E s ⟨⟨_,onPlane (Differential.inside (before Z) (Differential.plane_ne (before Z)))⟩⟩ =
      inc p * xy (before Z) A.c * A.base := by
  let x := before Z
  let U₀ := Differential.planeU x
  let ne : Nonempty U := ⟨⟨_,onPlane (Differential.inside x (Differential.plane_ne x))⟩⟩
  let a := inc (f-Z.r) * mass Z A E s ne
  let b := xy x A.c * A.base
  obtain ⟨lat⟩ := Differential.lattice x A.c (Differential.ξ x)
  have nb : b ≠ 0 := mul_ne_zero (R27Step66.normal_ne lat) A.base_ne
  have loc (z : x.X) (h : z ∈ U₀) : ∃ t : O z, IsUnit t ∧ Differential.atField x z t = a / b := by
    obtain ⟨u,hu,eu⟩ := oriented x A.c z h
    obtain ⟨w,hw,ew⟩ := localMass Z A E s z (onPlane h) (g _ _)
    obtain ⟨v,hv,ev⟩ := Division.generators (A.spec z).2
      ((A.spec z).1.symm.trans (cutOnPlane Z sf z h))
    obtain ⟨l,hl⟩ := hu.exists_right_inv
    have lv : inc (f-Z.r) = Differential.atField x z (A.cut z * v) := by
      erw [← ev,Differential.atRead x,Differential.planeRead x]
    refine ⟨v*w*l,(hv.mul hw).mul (isUnit_of_mul_isUnit_right (hl.symm ▸ isUnit_one)),?_⟩
    apply (eq_div_iff nb).mpr
    have one := congrArg (Differential.atField x z) hl
    rw [map_mul,map_one] at one
    change Differential.atField x z _ * (xy x A.c * A.base) = inc (f-Z.r) * mass Z A E s ne
    rw [lv,ew,eu,← A.sectionAt z,map_mul,map_mul,map_mul]
    linear_combination (Differential.atField x z v * Differential.atField x z w *
      Differential.atField x z (A.cut z) * Differential.vol x A.c z * Differential.vol x A.d z) * one
  obtain ⟨p,u,e⟩ := globalUnit x _ loc
  exact ⟨p,u,((eq_div_iff nb).mp e).symm.trans (mul_assoc _ _ _).symm⟩
end Normalize

namespace Bracket
open R27Step66 (Symbol Lattice)
open R27Model68.Chart (L ι ev)
open MvPolynomial Words AffinePoint
variable {R : Type} [CommRing R]

/-- Two tangent directions give an alternating biderivation. -/
def det (D E : R → R) (x y : R) := D x * E y - D y * E x
def minor (J : Symbol R) (a b : R) : Symbol R where
  j := det (fun x => J.j x a) (fun x => J.j x b)
  add := by intros;unfold det;dsimp only;rw [J.add,J.add];ring
  mul := by intros;unfold det;dsimp only;rw [J.mul,J.mul];ring
  alt := by intros;exact sub_self _
  skew := by intros;unfold det;ring

theorem plucker {i : R →+* Seat58.Kxy} {J : Symbol Seat58.Kxy} {v : Seat58.Kxy}
    (T : Lattice i J v) (inj : Function.Injective i) (a b : R)
    (u : IsUnit (T.symb.j a b)) (p q : R) :
    (minor T.symb a b).j p q = T.symb.j a b * T.symb.j p q := by
  let P := minor J (i a) (i b)
  let x := Seat58.inc (X 0)
  let y := Seat58.inc (X 1)
  let t := P.j x y / J.j x y
  have e := R27Step66.compareJac P J t (div_mul_cancel₀ _ (R27Step66.normal_ne T)).symm
  have nz : J.j (i a) (i b) ≠ 0 := by rw [T.eq];exact mul_ne_zero (u.map i).ne_zero T.nz
  have et : t = J.j (i a) (i b) := by
    apply mul_right_cancel₀ nz
    rw [← e]
    change J.j (i a) (i a) * J.j (i b) (i b) - J.j (i b) (i a) * J.j (i a) (i b) = _
    rw [J.alt,J.alt,J.skew (i b) (i a)];ring
  have eq := e (i p) (i q)
  change J.j (i p) (i a) * J.j (i q) (i b) - J.j (i q) (i a) * J.j (i p) (i b) = _ at eq
  rw [et,T.eq,T.eq,T.eq,T.eq,T.eq,T.eq] at eq
  apply inj
  apply mul_right_cancel₀ (pow_ne_zero 2 T.nz)
  change i (_ * _ - _ * _) * _ = _
  simp only [map_sub,map_mul]
  linear_combination eq

structure Direction where
  d : L → L
  add : ∀ a b, d (a+b) = d a + d b
  mul : ∀ a b, d (a*b) = a * d b + b * d a
  zero : ∀ c, d (ι (C c)) = 0

theorem isUnitDual {u : DualNumber L} (h : IsUnit u.fst) : IsUnit u := by
  obtain ⟨v,hv⟩ := h.exists_right_inv
  refine isUnit_iff_exists_inv.mpr ⟨⟨v,-v*v*u.snd⟩,TrivSqZeroExt.ext hv ?_⟩
  change u.fst * (-v*v*u.snd) + u.snd * v = 0
  linear_combination -v * u.snd * hv

variable {f : BinaryPolynomial} {s : Surface f} (P : Piece s) [Algebra ℚ P.R]
  {q : Point P.R} (B : RingAt q)
  (φ : O (suppAt P q) →+* L)
  (aff : ∀ a : Γ(s.X,Affine.U P.i), φ (atO _ _ (inside P q) a) =
      B.τ (rational P.R ((Affine.sec P.i).symm a)))

include aff in
theorem tangent (S : Symbol (O (suppAt P q))) (a : O (suppAt P q)) :
    ∃ D : Direction, ∀ b, D.d (φ b) = φ (S.j b a) := by
  let d := R27Step66.tangent φ (fun t => φ (S.j t a))
    (by intros;rw [S.add,map_add]) (by intros;rw [S.mul,map_add,map_mul,map_mul])
  let g := d.comp ((atO _ _ (inside P q)).comp (Affine.sec P.i).toRingHom)
  let k := (TrivSqZeroExt.inlHom L L).comp Transition.k
  let _ := (k.comp (algebraMap ℚ ℝ)).toAlgebra
  have := R27Canonical64.Forms.rationalTower ℚ (DualNumber L)
  let F := (Algebra.TensorProduct.lift (R := ℚ) k.toRatAlgHom g.toRatAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom
  have tm (c : ℝ) (a : P.R) : F (c ⊗ₜ[ℚ] a) = k c * g a := by simp [F]
  let pr := (TrivSqZeroExt.fstHom L L L).toRingHom
  have fst (u : Piecewise.Tensor P.R) : pr (F u) = B.τ u := by
    induction u using TensorProduct.inductionOn with
    | tmul c b =>
      rw [tm,map_mul]
      change ι (C c) * φ (atO _ _ _ (Affine.sec P.i b)) = _
      rw [aff,RingEquiv.symm_apply_apply,← B.constants,← map_mul,AffinePoint.rational]
      simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  let _ := B.τ.toAlgebra
  have := B.localization
  have unit (u : good q) : IsUnit (F u.val) := by
    apply isUnitDual
    change IsUnit (pr (F u.val))
    rw [fst]
    exact IsLocalization.map_units L u
  let t : L →+* DualNumber L := IsLocalization.lift unit
  have eq (u) : t (B.τ u) = F u := IsLocalization.lift_eq unit u
  have comp : pr.comp t = RingHom.id L := by
    apply IsLocalization.ringHom_ext (good q)
    apply RingHom.ext
    intro u
    change pr (t (B.τ u)) = B.τ u
    rw [eq,fst]
  have base (u) : (t u).fst = u := DFunLike.congr_fun comp u
  have back : t.comp φ = d := by
    have hu : IsAffineOpen (Affine.U P.i) := (isAffineOpen_top _).image_of_isOpenImmersion _
    let x : Affine.U P.i := ⟨_,inside P q⟩
    let p := (hu.primeIdealOf x).asIdeal
    let st := (atO _ _ (inside P q)).toAlgebra
    have loc : IsLocalization.AtPrime (O (suppAt P q)) p := hu.isLocalization_stalk x
    apply IsLocalization.ringHom_ext p.primeCompl
    apply RingHom.ext
    intro u
    change t (φ (atO _ _ (inside P q) u)) = d (atO _ _ (inside P q) u)
    rw [aff,eq]
    change F ((1:ℝ) ⊗ₜ[ℚ] ((Affine.sec P.i).symm u)) = _
    rw [tm,map_one,one_mul]
    change d (atO _ _ _ ((Affine.sec P.i) ((Affine.sec P.i).symm u))) = _
    rw [RingEquiv.apply_symm_apply]
  refine ⟨⟨fun x => (t x).snd,?_,?_,?_⟩,fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun back x)⟩
  · intro x y;rw [map_add];rfl
  · intro x y;rw [map_mul]
    change (t x).fst * (t y).snd + (t x).snd * (t y).fst = _
    rw [base,base,mul_comm _ y]
  intro c
  rw [← B.constants,eq,tm,map_one,mul_one];rfl

def wedge (D E : Direction) (u v : L) := det D.d E.d u v
theorem wedge_one (D E : Direction) (a : L) : wedge D E 1 a = 0 := by
  have h (d : Direction) : d.d 1 = 0 := by simpa using d.zero 1
  simp [wedge,det,h]

theorem wedge_scale (D E : Direction) (p q : L) (c : ℝ) :
    wedge D E p (p * (q + ι (C c))) = p * wedge D E p q := by
  unfold wedge det
  rw [D.mul,E.mul,D.add,E.add,D.zero,E.zero];ring

theorem wedge_flip (D E : Direction) (p q : L) :
    wedge D E p q = -wedge D E q p := by unfold wedge det;ring

def tri (W : R → R → R) (h x y : R) := h*W x y + x*W y h + y*W h x

theorem jacobian (S : Symbol R) (h x y : R) :
    tri S.j h (h*x) (h*y) = h^3 * S.j x y := by
  unfold tri
  rw [S.mul,S.mul (h) y h,S.skew h (h*y),S.mul h y h,S.alt,
    S.skew y h,S.skew x (h*y),S.mul h y x,S.skew y x,S.skew h x,S.skew h (h*x),S.mul h x h,S.alt]
  ring

theorem volume {i : R →+* Seat58.Kxy} {J : Symbol Seat58.Kxy} {v : Seat58.Kxy}
    (T : Lattice i J v) (h x y : R)
    (hx : i h * Seat58.inc (X 0) = i x) (hy : i h * Seat58.inc (X 1) = i y) :
    i (tri T.symb.j h x y) * v = i h ^ 3 * J.j (Seat58.inc (X 0)) (Seat58.inc (X 1)) := by
  rw [← jacobian]
  unfold tri
  rw [hx,hy,T.eq,T.eq,T.eq]
  simp only [map_add,map_mul];ring

include aff in
theorem extend {J : Symbol Seat58.Kxy} {v : Seat58.Kxy}
    {i : O (suppAt P q) →+* Seat58.Kxy}
    (T : Lattice i J v) (inj : Function.Injective i) :
    ∃ (D E : Direction) (u : L), IsUnit u ∧ ∀ a b,
      wedge D E (φ a) (φ b) = u * φ (T.symb.j a b) := by
  obtain ⟨a,b,hab⟩ := T.prim
  obtain ⟨D,d⟩ := tangent P B φ aff T.symb a
  obtain ⟨E,e⟩ := tangent P B φ aff T.symb b
  refine ⟨D,E,_,hab.map φ,fun x y => ?_⟩
  have eq := congrArg φ (plucker T inj a b hab x y)
  change φ (_ * _ - _ * _) = _ at eq
  rw [map_mul,map_sub,map_mul,map_mul] at eq
  unfold wedge det
  rw [d,e,d,e];exact eq
end Bracket

namespace Cleared
open Words R27Germs70.Bracket MvPolynomial
open R27Model68.Chart (L ι ev)
variable {b d : Bool} {p q : Pol} {r : XY → XY} {J H : XY → ℝ}
  (D E : Direction)

theorem moved {x y : Pol} {rev : Bool} {c : ℝ}
    (e : pairAt x y = fan rev c ∘ pairAt p q) :
    wedge D E (ι x) (ι y) = ι (C (Words.sign rev) * p) * wedge D E (ι p) (ι q) := by
  have u (a b : Pol) (h : pairAt x y = pairAt a b) : x = a ∧ y = b :=
    ⟨History.samePoly fun t => congrArg Prod.fst (congrFun h t),
     History.samePoly fun t => congrArg Prod.snd (congrFun h t)⟩
  cases rev
  · obtain ⟨rfl,rfl⟩ := u p (p*(q+C c)) (e.trans (by ext <;> simp [fan,order,pairAt,ev]))
    simp only [map_mul,map_add,Words.sign,Bool.false_eq_true,↓reduceIte,map_one,one_mul]
    exact wedge_scale D E _ _ _
  obtain ⟨rfl,rfl⟩ := u (p*(q+C c)) p (e.trans (by ext <;> simp [fan,order,pairAt,ev]))
  rw [wedge_flip]
  simp only [map_mul,map_add,Words.sign,↓reduceIte,map_neg,map_one,neg_mul,one_mul,wedge_scale]
  ring

theorem track (word : Trace d r J H) (h : Tracks b d p q) :
    ∃ (m : Homogeneous b (r ∘ pairAt p q) (H ∘ pairAt p q)) (j : Pol),
      (∀ t, H (pairAt p q t) ≠ 0 → ev t j = H (pairAt p q t)^3 * J (pairAt p q t)) ∧
      tri (wedge D E) (ι m.den) (ι (m.num 0)) (ι (m.num 1)) = ι j * wedge D E (ι p) (ι q) := by
  induction word generalizing p q with
  | start rev c =>
    let N : Fin 2 → Pol := if rev then ![q+C c,1] else ![1,q+C c]
    have plane : ∀ t, (Prod.fst ∘ pairAt p q) t ≠ 0 → ∀ j,
        entry ((top rev c ∘ pairAt p q) t) j * (Prod.fst ∘ pairAt p q) t = ev t (N j) := by
      intro t nt j
      change ev t p ≠ 0 at nt
      cases rev <;> fin_cases j <;> simp [entry,N,top,order,pairAt,ev] <;>
        unfold ev at nt <;> field_simp
    refine ⟨⟨p,N,h.fst,fun _ => rfl,plane⟩,C (-Words.sign rev),fun t nt => ?_,?_⟩
    · change ev t p ≠ 0 at nt
      change ev t (C _) = ev t p ^ 3 * (_ * ((ev t p)⁻¹ * turnJ (ev t p)))
      rw [show ev t (C (-Words.sign rev)) = -Words.sign rev by simp [ev],turnJ]
      field_simp
    have e1 (l) : wedge D E l 1 = 0 := by rw [wedge_flip,wedge_one,neg_zero]
    have sh (x y : L) : wedge D E x (y + ι (C c)) = wedge D E x y := by
      simp [Bracket.wedge,Bracket.det,D.add,E.add,D.zero,E.zero]
    cases rev <;> simp [N,tri,wedge_one,e1,Words.sign,sh]
    all_goals first | ring1 | rw [wedge_flip,sh];ring
  | @more d r J H rev c w ih =>
    obtain ⟨x,y,k,e⟩ := pass h
    obtain ⟨m,j,eval,mul⟩ := ih k
    have eq : pairAt x y = fan rev c ∘ pairAt p q := e
    rw [Function.comp_assoc,Function.comp_assoc,← e]
    refine ⟨m,j*(C (Words.sign rev)*p),fun t ht => ?_,?_⟩
    · have E₀ := eval t
      rw [e,Function.comp_apply] at E₀
      rw [map_mul,E₀ ht,map_mul,show ev t (C (Words.sign rev)) = Words.sign rev by simp [ev]]
      change _ = H (fan rev c (pairAt p q t))^3 *
        (J (fan rev c (pairAt p q t)) * (Words.sign rev * ev t p))
      ring
    rw [mul,moved D E eq,map_mul ι j,mul_assoc]

theorem jac (word : Trace b r J H) (n : Homogeneous b r H) :
    ∃ (j : Pol), (∀ t, H t ≠ 0 → ev t j = H t^3 * J t) ∧
      tri (wedge D E) (ι n.den) (ι (n.num 0)) (ι (n.num 1)) =
        ι j * wedge D E (ι (X 0)) (ι (X 1)) := by
  have h := track D E word (initialTrack b)
  have e : pairAt (X 0) (X 1) = id := by ext <;> simp [pairAt,ev]
  rw [e,Function.comp_id,Function.comp_id] at h
  obtain ⟨m,j,k,w⟩ := h
  obtain ⟨e1,e2⟩ := History.unique n m
  exact ⟨j,k,by rw [e1,e2,w]⟩

/-- Detect an active axis by reducing modulo that coordinate. -/
theorem axis (p : Pol) (i : Fin 2)
    (h : ∀ a : Fin 2 → ℝ, a i = 0 → MvPolynomial.eval a p = 0) : X i ∣ p := by
  let m : Ideal Pol := Ideal.span {X i}
  let π := Ideal.Quotient.mk m
  let v : Fin 2 → Pol := fun j => if j = i then 0 else X j
  let a : Pol →+* Pol := eval₂Hom C v
  have eq : π.comp a = π := by
    apply MvPolynomial.ringHom_ext'
    · ext c; simp [a]
    intro j
    by_cases e : j = i
    · subst j
      have hz : π (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      simp [a,v,hz]
    simp [a,v,e]
  have zero : a p = 0 := by
    apply MvPolynomial.funext
    intro y
    have compare : (MvPolynomial.eval y).comp a =
        MvPolynomial.eval (fun j => if j = i then 0 else y j) := by
      apply MvPolynomial.ringHom_ext'
      · ext c; simp [a]
      intro j
      by_cases e : j = i <;> simp [a,v,e]
    rw [map_zero]
    exact (DFunLike.congr_fun compare p).trans (h _ (by simp))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π p = 0
  exact (DFunLike.congr_fun eq p).symm.trans (by simp [zero])

theorem distinct : ¬ ι (X 1) ∣ ι (X 0) := by
  rintro ⟨a,ha⟩
  have t : (X 0)*Chart.den a = X 1 * Chart.num a := by
    apply Chart.injective
    rw [map_mul,map_mul,ha,mul_assoc,IsLocalization.sec_spec Chart.D a]
  have dvd := (show Prime (X 1 : Pol) from X_prime).dvd_or_dvd
    (show X 1 ∣ X 0 * Chart.den a from ⟨_,t⟩)
  have hd : ¬ (X 1 : Pol) ∣ Chart.den a := by
    rintro ⟨p,e⟩
    apply Chart.nz a
    simp [e,ev]
  have h := dvd.resolve_right hd
  obtain ⟨k,hk⟩ := h
  have e := congrArg (ev (1,0)) hk
  simp [ev] at e

def axesPoly (b : Bool) : Pol := X 0 * (if b then X 1 else 1)

theorem axesValue (b : Bool) (t : XY) :
    ev t (axesPoly b) = ((axes b).a t).1 * ((axes b).a t).2 := by
  cases b <;> simp [axesPoly,axes,Axes.a,ax,ev]

theorem cut (word : Trace b r J H) (n : Homogeneous b r H) (a : L)
    (mem : ∃ l : ℕ, ι n.den ∣ a^l) : ι (axesPoly b) ∣ a := by
  obtain ⟨l,hl⟩ := mem
  have div (i : Fin 2) (pr : Prime (ι (X i)))
      (act : ∀ t, (axes b).ok t → entry t i ≠ 0) : ι (X i) ∣ a := by
    apply pr.dvd_of_dvd_pow (n := l)
    refine Dvd.dvd.trans ?_ hl
    apply map_dvd ι
    apply axis
    intro y hy
    let t : XY := (y 0,y 1)
    have Y : ![t.1,t.2] = y := by ext j;fin_cases j <;> rfl
    change MvPolynomial.eval y n.den = 0
    have e : H t = 0 := by
      by_contra hn
      exact act t (necessary word t hn) (by rw [entry,Y,hy])
    rw [n.wall,ev,Y] at e
    exact e
  have left := div 0 Chart.prime (fun _ ht => ht.1)
  cases b
  · simpa [axesPoly] using left
  have right := div 1 secondPrime (fun _ ht => ht.2)
  obtain ⟨k,rfl⟩ := left
  have h := (secondPrime.dvd_or_dvd right).resolve_left distinct
  simp only [axesPoly,↓reduceIte,map_mul]
  exact mul_dvd_mul_left _ h

end Cleared

namespace Log
open Normalize AffinePoint Words MvPolynomial
open R27Model68.Chart (L ι ev)
open R27Refine69.Differential (before logPair)
open Seat58 (inc Kxy)
variable {f : BinaryPolynomial} {Z : Stage f} {big : Big Z.G.π Z.bundle}
  (A : Differential.Data (before Z) (Closed.levelD Z))
  (E : Z.bundle ≅ logPair (before Z) (Closed.levelD Z))

/-- Return from the generic reading to a relation in the actual stalk.
The multipliers here need not be units. -/
theorem restore {U V : Z.G.X.Opens} (s : Γ(Z.bundle,U)) (t : Γ(Z.bundle,V))
    (z : Z.G.X) (hu : z ∈ U) (hv : z ∈ V) (a b : O z)
    (eq : Differential.atField (before Z) z a * mass Z A E s ⟨⟨z,hu⟩⟩ =
      Differential.atField (before Z) z b * mass Z A E t ⟨⟨z,hv⟩⟩) :
    a • germ _ s z hu = b • germ _ t z hv := by
  let x := before Z
  let M := logPair x (Closed.levelD Z)
  have line : IsLine M := R27Canonical64.tensorLine (Differential.canonical x).1
    (Differential.boundarySpec x _ Z.crossing).1
  have rel : a • germ M (E.hom.app _ s) z hu = b • germ M (E.hom.app _ t) z hv := by
    apply Differential.imageInj x A.total line z
    rw [Differential.imageMul,Differential.imageMul,Differential.onGerm,Differential.onGerm]
    exact eq
  obtain ⟨l,hl⟩ := R27Line65.liftMap E.inv z
  have back {U : Z.G.X.Opens} (s : Γ(Z.bundle,U)) (h : z ∈ U) :
      l (germ M (E.hom.app U s) z h) = germ Z.bundle s z h := by
    rw [hl]
    exact congrArg (fun t => germ Z.bundle t z h) (ConcreteCategory.congr_hom
      (((SheafOfModules.evaluation _ (Opposite.op U)).mapIso E).hom_inv_id) s)
  have e := congrArg l rel
  rw [map_smul,map_smul,back,back] at e
  exact e

variable (P : Piece (Assembly.surface Z big)) [Algebra ℚ P.R]
  {q : Point P.R} (B : RingAt q) (a : Z.G.X ⟶ Origin62.model.X)
  (pl : Z.G.base.ι ≫ a = Origin62.model.base.ι)
  {b : Bool} {r : XY → XY} {J H : XY → ℝ} (tr : Trace b r J H) (n : Homogeneous b r H)

open R27Initial66 (den)
set_option maxHeartbeats 1400000
include pl tr in
theorem coefficient
    (img : Projective.Images a (suppAt P q) (AffinePoint.stalk P B).choose n) :
    let z : Z.G.X := suppAt P q
    let h := (a.stalkMap z).hom (atO _ _ img.mem (den img.i))
    let i := Differential.atField (before Z) z
    let φ := (AffinePoint.stalk P B).choose
    ∃ (u : O z) (j : Pol) (c : L),
      i u * mass Z A E P.s ⟨⟨z,P.inside _⟩⟩ =
        i h ^ 3 * Normalize.xy (before Z) A.c * A.base ∧
      φ u = ι (j * Cleared.axesPoly b) * c ∧
      ∀ t, H t ≠ 0 → ev t j = H t^3 * J t := by
  intro z h i φ
  let X₀ := before Z
  let num := fun k => (a.stalkMap z).hom (atO _ _ img.mem (Projective.numerator img.i k))
  have wall : φ h = ι n.den := img.wall
  have coords : ∀ k, φ (num k) = ι (n.num k) := img.coords
  have cut : ι (Cleared.axesPoly b) ∣ φ (A.cut z) := by
    apply Cleared.cut tr n
    have l := Paths.Poles.support Z a pl z (atO _ _ img.mem (den img.i))
      (R27Initial66.reduced img.i _ img.mem)
    have m : A.cut z ∈ idealAt (Closed.levelD Z) z :=
      (A.spec z).1.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨k,hk⟩ := l m
    have hk' : h ∣ A.cut z ^ k := Ideal.mem_span_singleton.mp hk
    exact ⟨k,by erw [← wall,← map_pow φ];exact map_dvd φ hk'⟩
  let ar : Differential.Arrow Graph.base X₀ := ⟨a,pl.trans Origin62.actualOpen⟩
  have gen (k) : i h * inc (X k) = i (num k) := by
    have e := Differential.readPull ar z (atO _ _ img.mem (den img.i))
    have u := Differential.readPull ar z (atO _ _ img.mem (Projective.numerator img.i k))
    exact (congrArg (· * inc (X k)) e).trans ((Projective.generic _ k _ img.mem).trans u.symm)
  obtain ⟨T⟩ := Differential.lattice X₀ A.c z
  obtain ⟨D,F,g,ug,eq⟩ := Bracket.extend P B φ (AffinePoint.stalk P B).choose_spec.2
    T (Differential.atField_inj X₀ z)
  obtain ⟨j,val,mul⟩ := Cleared.jac D F tr n
  let t := Bracket.tri T.symb.j h (num 0) (num 1)
  have div : ι j ∣ φ t := by
    have e : g * φ t = ι j * Bracket.wedge D F (ι (X 0)) (ι (X 1)) := by
      rw [← mul,← wall,← coords,← coords]
      unfold t Bracket.tri
      erw [eq,eq,eq,map_add φ,map_add φ,map_mul φ,map_mul φ,map_mul φ]
      ring
    obtain ⟨v,hv⟩ := ug.exists_right_inv
    exact ⟨Bracket.wedge D F (ι (X 0)) (ι (X 1)) * v,by rw [← mul_assoc,← e,mul_comm g,mul_assoc,hv,mul_one]⟩
  have jac : i t * Differential.vol X₀ A.c z = i h ^ 3 * Normalize.xy X₀ A.c :=
    Bracket.volume T h _ _ (gen 0) (gen 1)
  obtain ⟨p,up,ep⟩ := localMass Z A E P.s z (P.inside _) (P.frame _ _)
  obtain ⟨s,hs⟩ := up.exists_right_inv
  let u := t*A.cut z*s
  have div' : ι (j * Cleared.axesPoly b) ∣ φ u := by
    unfold u
    erw [map_mul,map_mul φ,map_mul φ]
    exact dvd_mul_of_dvd_left (mul_dvd_mul div cut) _
  obtain ⟨c,hc⟩ := div'
  refine ⟨u,j,c,?_,hc,val⟩
  have one := congrArg i hs
  rw [map_mul,map_one] at one
  change i (t*A.cut z*s) * _ = i h^3 * Normalize.xy X₀ A.c * A.base
  erw [ep,← jac,← A.sectionAt z,map_mul i,map_mul i]
  linear_combination (i t * i (A.cut z) * Differential.vol X₀ A.c z * Differential.vol X₀ A.d z) * one

/-- A regular scalar in the rational stalk can have arbitrary real
chart value. Evaluation works on an actual neighbourhood of q. -/
theorem evaluate (w : Pair B) (rq : RealPoint q) {V : Z.G.X.Opens}
    (k : suppAt P q ∈ V) (s : Γ(Z.G.X,V)) :
    ∀ᶠ y in 𝓝 q, RealPoint y → ∃ hy : suppAt P y ∈ V,
      Compact.atField (spMap y ≫ P.i) (atO _ _ hy s) =
        (Chart.val ((AffinePoint.stalk P B).choose (atO _ _ k s)) (w.u y) : ℂ) := by
  let φ := (AffinePoint.stalk P B).choose
  have aff := (AffinePoint.stalk P B).choose_spec.2
  have hu : IsAffineOpen (Affine.U P.i) := (isAffineOpen_top _).image_of_isOpenImmersion _
  obtain ⟨d,l,hd⟩ := hu.exists_basicOpen_le (V := V) ⟨_,k⟩ (inside P q)
  obtain ⟨m,hm⟩ := clearOn hu d (res l s)
  obtain ⟨c,hc,_⟩ := hm m le_rfl
  let C₀ := (Affine.sec P.i).symm c
  let D₀ := (Affine.sec P.i).symm d
  have nz : q D₀ ≠ 0 := (Compact.principal P.i d _).mp hd
  let t := φ (atO _ _ k s)
  obtain ⟨u,v,hn,he⟩ := represent B t
  have clear := congrArg φ (hc _ hd)
  erw [map_mul,map_pow,at_res] at clear
  have eqv (b : P.R) : lift B (B.τ (rational P.R b)) = ↑(fun y : Point P.R => y b) := by
    rw [onTensor]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => by simp [Piecewise.read,AffinePoint.rational]
  change φ (atO _ _ (inside P q) c) = φ (atO _ _ (inside P q) d)^m * t at clear
  unfold φ at clear
  rw [aff,aff] at clear
  have cl := congrArg (lift B) clear
  rw [map_mul,map_pow,eqv,eqv,division u v hn t he] at cl
  have law := eventually_nhdsWithin_iff.mp (Germ.coe_eq.mp cl)
  have ct : Continuous (fun y : Point P.R => y D₀) :=
    (continuous_apply D₀).comp (continuous_induced_dom (f := fun y : Point P.R => (y : P.R → ℂ)))
  filter_upwards [ct.continuousAt.eventually_ne nz,law,AffinePoint.evaluation w rq t u v hn he]
    with y ny hy he' ry
  have hy' := (Compact.principal P.i d y).mpr ny
  refine ⟨l hy',?_⟩
  apply mul_left_cancel₀ (pow_ne_zero m ny)
  have val : y C₀ = y D₀ ^ m * Compact.atField (spMap y ≫ P.i) (atO _ _ (l hy') s) := by
    unfold C₀ D₀
    erw [← Compact.evaluate P.i c y (Z.G.X.basicOpen_le d hy'),hc _ hy',map_mul,map_pow,
      at_res,Compact.evaluate]
    rfl
  exact val.symm.trans ((hy ry).trans (congrArg (y D₀ ^ m * ·) (he' ry)))

theorem integral {x : Differential.Site} (z : Plane) (p : sp ℂ ⟶ x.X)
    (hp : p = spMap (Rays.read z) ≫ x.ι) :
    ∃ h : supp p ∈ Differential.planeU x, ∀ r : BinaryPolynomial,
      Compact.atField p (atO _ _ h (Origin62.onPatch x.ι r)) = (integerEvaluation r z : ℂ) := by
  subst p
  have hx : supp (spMap (Rays.read z) ≫ x.ι) ∈ Differential.planeU x := ⟨_,trivial,rfl⟩
  refine ⟨hx,fun r => ?_⟩
  have e := Compact.evaluate x.ι (Affine.sec _ r) (Rays.read z) hx
  rw [RingEquiv.symm_apply_apply] at e
  exact e

/-- This tensor identity is proved before applying the fixed frame
coordinates. Only the nonzero infinity equation is cancelled. -/
theorem fibre {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Algebra R ℂ] (s t : M) (w u : R) (h : w • s = u • t)
    (d v j k a c : ℂ) (nd : d ≠ 0)
    (eq : algebraMap R ℂ w = d*v) (eq' : algebraMap R ℂ u = k*(d*j*a*c)) :
    v ⊗ₜ[R] s = (j*k) • ((a*c) ⊗ₜ[R] t) := by
  have m (x : R) (r : M) : (1:ℂ) ⊗ₜ[R] (x • r) = (algebraMap R ℂ x) ⊗ₜ[R] r := by
    rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]
  have e := congrArg (fun r : M => (1:ℂ) ⊗ₜ[R] r) h
  rw [m,m,eq,eq'] at e
  calc
    _ = d⁻¹ • ((d*v) ⊗ₜ[R] s) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,inv_mul_cancel_left₀ nd]
    _ = _ := by
      rw [e,TensorProduct.smul_tmul',TensorProduct.smul_tmul',smul_eq_mul,smul_eq_mul]
      congr 1
      field_simp
end Log

namespace Log
open Normalize AffinePoint Words MvPolynomial
open R27Model68.Chart (L ι ev)
open R27Refine69.Differential (before)
open R27Initial66 (den patchOf)
open Seat58 (inc)
variable {f : BinaryPolynomial} {Z : Stage f} {big : Big Z.G.π Z.bundle}

/-- The universal plane comparison and the actual local coefficient,
with the same nonzero rational unit in both section identities. -/
theorem law (sf : Squarefree (f-(Z.r:BinaryPolynomial))) (T : Travel.Tuple Z)
    (P : Piece (Assembly.surface Z big)) (v : InfinitePlace ground)
    (a : Z.G.X ⟶ Origin62.model.X) (pl : Z.G.base.ι ≫ a = Origin62.model.base.ι)
    (q : Point P.R) (rq : RealPoint q) :
    Assembly.LogLaw (Seat59.comparison (Assembly.surface Z big) T.W T.atlas T.metric) P v a q := by
  let X₀ := before Z
  let F := Seat59.comparison (Assembly.surface Z big) T.W T.atlas T.metric
  obtain ⟨A⟩ := Differential.data X₀ (Closed.levelD Z) Z.crossing
  obtain ⟨E⟩ := Differential.chosen X₀ (Closed.levelD Z) Z.crossing
  have full : Differential.planeU X₀ ≤ F.U := Normalize.whole Z T big
  obtain ⟨p,hp,normalEq⟩ := Normalize.normalize Z A E sf F.frame full F.generates
  obtain ⟨k,_,pk⟩ := LocalRingChart.constant p hp
  intro alg B b r J H tr n img
  obtain ⟨img⟩ := img
  let z : Z.G.X := suppAt P q
  let w := Classical.choice (pair B)
  let φ := (AffinePoint.stalk P B).choose
  have aff := (AffinePoint.stalk P B).choose_spec.2
  obtain ⟨u,j,c,rat,poly,det⟩ := coefficient A E P B a pl tr n img
  obtain ⟨V,hv,t,ht⟩ := Z.G.X.presheaf.exists_germ_eq (x := z) u
  change atO V z hv t = u at ht
  let U := a ⁻¹ᵁ (patchOf img.i)
  let d := (a.app (patchOf img.i)).hom (den img.i)
  have hu : z ∈ U := img.mem
  have eq : atO U z hu d = (a.stalkMap z).hom (atO _ _ img.mem (den img.i)) :=
    (a.germ_stalkMap_apply _ _ _ _).symm
  have wall : φ (atO U z hu d) = ι n.den := (congrArg φ eq).trans img.wall
  have tend : Tendsto w.u (𝓝 q) (𝓝 0) := by
    rw [← w.center rq]; exact Piecewise.regular _ _ _ w.nd
  have scalar : ∀ᶠ l in 𝓝 (0:XY), Chart.val (ι (C (k:ℝ))*c) l = k * Chart.val c l := by
    filter_upwards [Chart.prod (ι (C (k:ℝ))) c,Chart.poly (C (k:ℝ))] with l h e
    rw [h,e];simp [ev]
  have localValue : ∀ᶠ l in 𝓝 (0:XY), (axes b).ok l →
      Chart.val (φ u) l = H l ^ 3 * J l * (((axes b).a l).1 * ((axes b).a l).2) * Chart.val c l := by
    filter_upwards [Chart.prod (ι (j * Cleared.axesPoly b)) c,Chart.poly (j * Cleared.axesPoly b),
      signed tr] with l h e hs ok
    rw [show φ u = _ from poly,h,e,map_mul,det l (hs ok).2,Cleared.axesValue]
  refine ⟨p,hp,ι (C (k:ℝ))*c,?_⟩
  filter_upwards [evaluate P B w rq hv t,readSection P w aff hu d _ wall,
    Projective.plane P w aff a pl v tr n img,tend.eventually localValue,
    tend.eventually scalar,tend.eventually (signed tr)] with y hy hd hpl hval hs hj ry m hm
  obtain ⟨vy,ty⟩ := hy ry
  obtain ⟨uy,dy⟩ := hd ry
  obtain ⟨ok,_⟩ := hpl ry m hm
  let l := w.u y
  let x : Z.G.X := suppAt P y
  let Y := spMap y ≫ P.i
  have im : Y = spMap (Rays.read m) ≫ X₀.ι := hm.trans (Rays.point _ _ _)
  obtain ⟨ox,ev₀⟩ := integral (x := X₀) m Y im
  have op : IsOpenImmersion X₀.ι := X₀.op
  let input (r : BinaryPolynomial) : O x := atO _ x ox (Origin62.onPatch X₀.ι r)
  let δ : O x := atO U x uy d
  let τ : O x := atO V x vy t
  let ρ : O x →+* Seat58.Kxy := Differential.atField X₀ x
  have origin (r : BinaryPolynomial) : ρ (input r) = inc r :=
    (Differential.atRead X₀ _ _ ox _).trans (Differential.planeRead _ _)
  have denEq : ρ δ = Differential.atField X₀ z (atO U z hu d) :=
    (Differential.atRead X₀ x _ uy d).trans (Differential.atRead X₀ z _ hu d).symm
  have numEq : ρ τ = Differential.atField X₀ z u :=
    (Differential.atRead X₀ x _ vy t).trans ((Differential.atRead X₀ z _ hv t).symm.trans
      (congrArg (Differential.atField X₀ z) ht))
  have gem : (δ^3 * input (f-Z.r)) • germ Z.bundle F.frame x (full ox) =
      (input p * τ) • germ Z.bundle P.s x (P.inside _) := by
    apply restore A E
    change ρ _ * _ = ρ _ * _
    rw [map_mul,map_pow,map_mul,origin,origin,denEq,numEq,eq,mul_assoc,normalEq,
      mul_assoc (inc p) (Differential.atField X₀ z u)]
    erw [rat]
    ring
  have dz : (H l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hj ok).2
  let axis := ((axes b).a l).1 * ((axes b).a l).2
  let readY : O x →+* ℂ := Compact.atField Y
  have valδ : readY δ = (H l : ℂ) := by rw [n.wall];exact dy
  have valτ : readY τ = (H l : ℂ)^3 * (J l : ℂ) * (axis : ℂ) * (Chart.val c l : ℂ) := by
    rw [ht] at ty
    rw [show readY τ = (Chart.val (φ u) l : ℂ) from ty,hval ok]
    simp only [axis,Complex.ofReal_mul,Complex.ofReal_pow];rfl
  have a₀ : readY (δ^3 * input (f-Z.r)) = (H l : ℂ)^3 * ((level f m-Z.r : ℝ) : ℂ) := by
    rw [map_mul,map_pow,valδ,show readY (input (f-Z.r)) = _ from ev₀ _]
    change _ * (((evalZ m) (f-Z.r) : ℚ) : ℂ) = _
    rw [map_sub,map_natCast]
    simp [level,integerEvaluation,PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation,evalZ]
  have a₁ : readY (input p * τ) = (integerEvaluation p m : ℂ) *
      ((H l : ℂ)^3 * (J l : ℂ) * (axis : ℂ) * (Chart.val c l : ℂ)) := by
    rw [map_mul,show readY (input p) = _ from ev₀ p,valτ]
  let _ := readY.toAlgebra
  let Ω : ℂ ⊗[O x] stalk Z.bundle x :=
    ((axis : ℂ) * (Chart.val c l : ℂ)) ⊗ₜ[O x] germ Z.bundle P.s x (P.inside _)
  have first : (((level f m - Z.r : ℝ) : ℂ) ⊗ₜ[O x] germ Z.bundle F.frame x (full ox)) =
      ((J l : ℂ) * (integerEvaluation p m : ℂ)) • Ω :=
    fibre (R := O x) (M := stalk Z.bundle x) _ _ _ _ gem _ _ _ _ _ _ (pow_ne_zero 3 dz) a₀ a₁
  have second : (((axis : ℂ) * (Chart.val (ι (C (k:ℝ))*c) l : ℂ)) ⊗ₜ[O x]
      germ Z.bundle P.s x (P.inside _)) = (integerEvaluation p m : ℂ) • Ω := by
    unfold Ω
    rw [TensorProduct.smul_tmul',smul_eq_mul,hs,pk]
    simp only [Complex.ofReal_mul,Complex.ofReal_ratCast]
    congr 1
    ring
  exact ⟨full ox,Ω,first,second⟩

variable {A B : BinaryPolynomial} {Y : Seat59.Fixed f} {T : Tests}

theorem sample (sf : Squarefree (f-(Y.r:BinaryPolynomial)))
    (geom : Paths.Geometry Y) (one : Y.G.B = 1) (s : Selected.Start Y)
    (U : Selected.Input Y A B T) : Assembly.Sample geom one s U := by
  let D := (geom.2 A B T U).choose
  have ready := Travel.carry Y one s.1 s.2 D.path
  have red : Squarefree (f-(D.X.r:BinaryPolynomial)) := by rw [ready.2.2.2.1];exact sf
  have pl : D.X.G.base.ι ≫ D.g ≫ U.N.a ≫ U.ρ = Origin62.model.base.ι := by
    erw [← Category.assoc,D.plane,← Category.assoc,U.N.plane,U.plane]
  intro big X F L v i q _ _ lim _ _ _ _
  exact law red (Selected.tuple ready) (L.P i) v _ pl q (limitReal lim)

theorem comparison (tails : R27Canonical64.Tails) : OnChoice tails (@Assembly.Comparison) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf geom s h big G reach A B k hk el same
  exact ⟨fun _ => sample sf geom h.1 s _,fun _ _ _ _ _ _ _ => sample sf geom h.1 s _⟩

theorem charts (tails : R27Canonical64.Tails) : OnChoice tails (@Paths.Charts) :=
  Assembly.charts tails (comparison tails)
end Log
end R27Germs70
end
