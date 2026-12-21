import R27Germs70

/-! From real local rings on the given piece to the actual projective coordinate readings.
The remaining log section comparison is stated separately. -/
noncomputable section
namespace R27Germs70
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter R27Lists67 R27Model68 EndCharts64
open R27Refine69 Blowup60
open R27Tail65 hiding ev
open scoped Topology Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 6500
local instance : NumberField ground := ⟨⟩

namespace AffinePoint
open Piecewise Words MvPolynomial
open R27Model68.Chart (L ι ev)
variable {R : Type} [CommRing R] [Algebra ℚ R]
abbrev Point (R : Type) [CommRing R] := R →+* ℂ
abbrev atY (y : Point R) : Tensor R →+* ℂ :=
  (Algebra.TensorProduct.lift (R := ℚ) (Algebra.ofId ℝ ℂ) y.toRatAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom
local instance pointPrime (q : Point R) : (RingHom.ker (atY q)).IsPrime := RingHom.ker_isPrime _
abbrev good (q : Point R) := (RingHom.ker (atY q)).primeCompl
abbrev near (q : Point R) := 𝓝[{y | RealPoint y}] q
def tensorValues (q : Point R) : Tensor R →+* Germ (near q) ℂ :=
  (Germ.coeRingHom (near q)).comp (RingHom.pi atY)

/-- A local chart identifies the real scalar extension localized at the
**given point**, with the real polynomial local ring at zero. -/
structure RingAt (q : Point R) where
  τ : Tensor R →+* L
  localization : let _ := τ.toAlgebra; IsLocalization (good q) L
  constants : ∀ c : ℝ, τ (c ⊗ₜ[ℚ] (1:R)) = ι (C c)

variable {q : Point R} (A : RingAt q)
theorem units (d : good q) : IsUnit (tensorValues q d) := by
  have n : read d.val q ≠ 0 := d.property
  refine isUnit_iff_exists_inv.mpr ⟨↑(fun y => (read d.val y)⁻¹ : Point R → ℂ),?_⟩
  apply Germ.coe_eq.mpr
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
    ((Piecewise.continuous d.val).continuousAt.eventually_ne n)] with y hy
  exact mul_inv_cancel₀ hy

def lift (A : RingAt q) : L →+* Germ (near q) ℂ :=
  let _ := A.τ.toAlgebra
  have := A.localization
  IsLocalization.lift (units (q := q))

theorem onTensor (a : Tensor R) : lift A (A.τ a) = ↑(read a) := by
  let _ := A.τ.toAlgebra
  have := A.localization
  exact IsLocalization.lift_eq (units (q := q)) a

theorem represent (l : L) : ∃ a d : Tensor R, read d q ≠ 0 ∧ l * A.τ d = A.τ a := by
  let _ := A.τ.toAlgebra
  have := A.localization
  obtain ⟨⟨a,d⟩,e⟩ := IsLocalization.surj (good q) l
  exact ⟨a,d.val,d.property,e⟩

/-- One common denominator for the two parameters, with both numerators
vanishing at the actual point. -/
structure Pair (A : RingAt q) where
  x : Tensor R
  y : Tensor R
  d : Tensor R
  nd : read d q ≠ 0
  xq : read x q = 0
  yq : read y q = 0
  first : ι (X 0) * A.τ d = A.τ x
  second : ι (X 1) * A.τ d = A.τ y

theorem pair : Nonempty (Pair A) := by
  obtain ⟨a,d,nd,ha⟩ := represent A (ι (X 0))
  obtain ⟨b,e,ne,hb⟩ := represent A (ι (X 1))
  have zero (x d : Tensor R) (p : L) (hp : Prime p) (eq : p * A.τ d = A.τ x) :
      read x q = 0 := by
    by_contra n
    let _ := A.τ.toAlgebra
    have := A.localization
    have u : IsUnit (A.τ x) := IsLocalization.map_units L (⟨x,n⟩ : good q)
    rw [← eq] at u
    exact hp.not_isUnit (isUnit_of_mul_isUnit_left u)
  have mult (c d : Tensor R) : read (c*d) q = read c q * read d q := map_mul (atY q) _ _
  exact ⟨⟨a*e,b*d,d*e,by rw [mult];exact mul_ne_zero nd ne,
    by rw [mult,zero a d _ Chart.prime ha,zero_mul],
    by rw [mult,zero b e _ Words.secondPrime hb,zero_mul],
    by rw [map_mul,map_mul,← mul_assoc,ha],
    by rw [mul_comm d e,map_mul,map_mul,← mul_assoc,hb]⟩⟩

variable {A} (w : Pair A)
abbrev Pair.u (w : Pair A) := Piecewise.point w.x w.y w.d
theorem Pair.center (rq : RealPoint q) : w.u q = 0 :=
  Prod.ext ((zeroCoord w.x w.d q rq w.nd).mpr w.xq) ((zeroCoord w.y w.d q rq w.nd).mpr w.yq)

theorem division (a d : Tensor R) (n : read d q ≠ 0) (l : L)
    (eq : l * A.τ d = A.τ a) :
    lift A l = ↑(fun y => read a y / read d y : Point R → ℂ) := by
  have unit : IsUnit (lift A (A.τ d)) := by
    rw [onTensor];exact units (q := q) ⟨d,n⟩
  apply unit.mul_left_inj.mp
  rw [← map_mul,eq,onTensor,onTensor]
  apply Germ.coe_eq.mpr
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
    ((Piecewise.continuous d).continuousAt.eventually_ne n)] with y hy
  exact (div_mul_cancel₀ _ hy).symm

theorem oneVar (a d : Tensor R) (n : read d q ≠ 0) (l : L)
    (eq : l * A.τ d = A.τ a) :
    lift A l = ↑(fun y => (coord a d y : ℂ) : Point R → ℂ) := by
  rw [division a d n l eq]
  apply Germ.coe_eq.mpr
  filter_upwards [self_mem_nhdsWithin] with y hy
  have e := Complex.ofReal_div (read a y).re (read d y).re
  rw [evaluateReal a y hy,evaluateReal d y hy] at e
  change _ = ((read a y / read d y).re : ℂ)
  rw [← e,Complex.ofReal_re]

theorem polynomial (p : Pol) :
    lift A (ι p) = ↑(fun y => (ev (w.u y) p : ℂ) : Point R → ℂ) := by
  have vars (j : Fin 2) :
      lift A (ι (X j)) = ↑(fun y => (ev (w.u y) (X j) : ℂ) : Point R → ℂ) := by
    fin_cases j
    · simp only [ev,eval_X,Fin.zero_eta,Matrix.cons_val_zero]
      exact oneVar _ _ w.nd _ w.first
    simp [ev]
    exact oneVar _ _ w.nd _ w.second
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← A.constants,onTensor]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => by simp [Piecewise.read,ev]
  | add p s h k =>
    rw [map_add,map_add,h,k]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => (Complex.ofReal_add _ _).symm.trans
      (congrArg Complex.ofReal (map_add (ev (w.u y)) p s).symm)
  | mul_X p j h =>
    rw [map_mul,map_mul,h,vars]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => (Complex.ofReal_mul _ _).symm.trans
      (congrArg Complex.ofReal (map_mul (ev (w.u y)) p (X j)).symm)

theorem evaluation (rq : RealPoint q) (l : L) (a d : Tensor R)
    (n : read d q ≠ 0) (eq : l * A.τ d = A.τ a) :
    ∀ᶠ y in 𝓝 q, RealPoint y → read a y / read d y = (Chart.val l (w.u y) : ℂ) := by
  have h : l * ι (Chart.den l) = ι (Chart.num l) := IsLocalization.sec_spec Chart.D l
  have e := congrArg (lift A) h
  rw [map_mul,division a d n l eq,polynomial w,polynomial w] at e
  have ht : Tendsto w.u (𝓝 q) (𝓝 0) := by rw [← w.center rq]; exact regular _ _ _ w.nd
  have eventually := eventually_nhdsWithin_iff.mp (Germ.coe_eq.mp e)
  filter_upwards [eventually,ht.eventually ((Chart.ct _).continuousAt.eventually_ne (Chart.nz l))]
    with y hy ny ry
  rw [Chart.val,Complex.ofReal_div]
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr ny)).mpr (hy ry)

theorem scalar (rq : RealPoint q) (a : R) :
    ∀ᶠ y in 𝓝 q, RealPoint y → y a = (Chart.val (A.τ ((1:ℝ) ⊗ₜ[ℚ] a)) (w.u y) : ℂ) := by
  let u : Tensor R := (1:ℝ) ⊗ₜ[ℚ] a
  have h : ∀ y : Point R, read (1 : Tensor R) y = 1 := fun y => map_one (atY y)
  filter_upwards [evaluation w rq (A.τ u) u 1 (by rw [h];exact one_ne_zero)
    (by rw [map_one,mul_one])] with y hy ry
  have e := hy ry
  rw [h,div_one] at e
  simpa [u,Piecewise.read] using e

theorem finiteTest {f : BinaryPolynomial} {s : Surface f} (P : Piece s) :
    ∃ F : Finset P.R, ∀ y q : Point P.R, (∀ a ∈ F, y a = q a) → y = q := by
  obtain ⟨alg,F,gen⟩ := Rays.gens P
  refine ⟨F,fun y q h => RingHom.ext fun a => ?_⟩
  have mem : a ∈ Algebra.adjoin ℚ (F : Set P.R) := gen.symm ▸
    (show a ∈ (⊤ : Subalgebra ℚ P.R) from trivial)
  induction mem using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r =>
    exact DFunLike.congr_fun (RingHom.ext_rat (y.comp (algebraMap ℚ P.R))
      (q.comp (algebraMap ℚ P.R))) r
  | add a b _ _ u v => rw [map_add,map_add,u,v]
  | mul a b _ _ u v => rw [map_mul,map_mul,u,v]

theorem separate (rq : RealPoint q)
    (test : ∃ F : Finset R, ∀ y q : Point R, (∀ a ∈ F, y a = q a) → y = q) :
    ∀ᶠ y in 𝓝 q, RealPoint y → read w.x y = 0 → read w.y y = 0 → y = q := by
  obtain ⟨F,det⟩ := test
  have all : ∀ᶠ y in 𝓝 q, ∀ a ∈ F, RealPoint y →
      y a = (Chart.val (A.τ ((1:ℝ) ⊗ₜ[ℚ] a)) (w.u y) : ℂ) :=
    (eventually_all_finset F).mpr fun a _ => scalar w rq a
  filter_upwards [all,(Piecewise.continuous w.d).continuousAt.eventually_ne w.nd] with y h n ry x z
  have eq : w.u y = w.u q := by
    rw [w.center rq]
    exact Prod.ext ((zeroCoord _ _ _ ry n).mpr x) ((zeroCoord _ _ _ ry n).mpr z)
  exact det _ _ fun a ha => by rw [h a ha ry,eq,all.self_of_nhds a ha rq]
end AffinePoint

namespace AffinePoint
open Piecewise Words MvPolynomial
open R27Model68.Chart (L ι ev)
variable {R : Type} [CommRing R] [Algebra ℚ R] {q : Point R}
abbrev rational (R : Type) [CommRing R] [Algebra ℚ R] : R →+* Tensor R :=
  Algebra.TensorProduct.includeRight.toRingHom

/-- Multiplication by a nonzero rational function on the integral affine
piece stays injective on the real tensor ring. No integrality assumption
on the scalar extension is needed. -/
theorem regularTensor [IsDomain R] (a : R) (ha : a ≠ 0) (u : Tensor R)
    (zero : u * rational R a = 0) : u = 0 := by
  let m := LinearMap.mulRight ℚ a
  have inj : Function.Injective m := fun _ _ h => mul_right_cancel₀ ha h
  have mono : Function.Injective (m.lTensor ℝ) := Module.Flat.lTensor_preserves_injective_linearMap m inj
  apply mono
  have eq (t : Tensor R) : m.lTensor ℝ t = t * rational R a := by
    induction t using TensorProduct.inductionOn with
    | tmul r b =>
      change r ⊗ₜ[ℚ] (b*a) = (r ⊗ₜ[ℚ] b) * ((1:ℝ) ⊗ₜ[ℚ] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one]
    | add x y h k => rw [map_add,h,k,add_mul]
  rw [eq,zero,map_zero]

theorem inject [IsDomain R] (A : RingAt q) : Function.Injective (A.τ.comp (rational R)) := by
  let _ := A.τ.toAlgebra
  have := A.localization
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  by_contra n
  have e : algebraMap (Tensor R) L (rational R a) = algebraMap (Tensor R) L 0 :=
    h.trans (map_zero _).symm
  obtain ⟨u,hu⟩ := (IsLocalization.eq_iff_exists (good q) L).mp e
  rw [mul_zero] at hu
  have non : atY q u.val ≠ 0 := u.property
  exact non (by rw [regularTensor a n u.val hu,map_zero])

variable {f : BinaryPolynomial} {s : Surface f} (P : Piece s)
abbrev suppAt (y : Point P.R) := supp (spMap y ≫ P.i)
abbrev inside (y : Point P.R) : suppAt P y ∈ Affine.U P.i := ⟨_,trivial,rfl⟩

variable [Algebra ℚ P.R] {q₀ : Point P.R} (B : RingAt q₀)

/-- The map on the rational stalk is forced by the real chart. The prime
used here is the actual support of q over the rationals. -/
theorem stalk :
    ∃ φ : O (suppAt P q₀) →+* L, Function.Injective φ ∧
      ∀ a : Γ(s.X,Affine.U P.i), φ (atO _ _ (inside P q₀) a) =
        B.τ (rational P.R ((Affine.sec P.i).symm a)) := by
  let x := suppAt P q₀
  have := s.integral
  have ne : Nonempty (Affine.U P.i) := ⟨⟨x,inside P q₀⟩⟩
  have : IsDomain P.R := Function.Injective.isDomain _ (Affine.sec P.i).injective
  have hu : IsAffineOpen (Affine.U P.i) := (isAffineOpen_top _).image_of_isOpenImmersion _
  let t : Affine.U P.i := ⟨x,inside P q₀⟩
  let p := (hu.primeIdealOf t).asIdeal
  let alg := (atO _ x (inside P q₀)).toAlgebra
  have loc : IsLocalization.AtPrime (O x) p := hu.isLocalization_stalk t
  let g := (B.τ.comp (rational P.R)).comp (Affine.sec P.i).symm.toRingHom
  have inj : Function.Injective g := (inject B).comp (Affine.sec P.i).symm.injective
  have unit (a : p.primeCompl) : IsUnit (g a) := by
    have ua : IsUnit (atO _ x (inside P q₀) a.val) := IsLocalization.map_units (O x) a
    have val := ua.map (Compact.atField (spMap q₀ ≫ P.i))
    rw [Compact.evaluate] at val
    have h : atY q₀ (rational P.R ((Affine.sec P.i).symm a.val)) ≠ 0 := by
      simpa [atY,rational] using val.ne_zero
    let _ := B.τ.toAlgebra
    have := B.localization
    exact IsLocalization.map_units L (⟨_,h⟩ : good q₀)
  let φ : O x →+* L := IsLocalization.lift unit
  have eq (a) : φ (algebraMap _ (O x) a) = g a := IsLocalization.lift_eq unit _
  refine ⟨φ,?_,eq⟩
  apply IsLocalization.injective_of_map_algebraMap_zero (M := p.primeCompl)
  intro a h
  rw [eq] at h
  rw [inj (h.trans (map_zero g).symm),map_zero]

/-- Clear a section on one principal neighbourhood and evaluate the
resulting polynomial formula on nearby real points. -/
theorem readSection {B : RingAt q₀} (w : Pair B)
    {φ : O (suppAt P q₀) →+* L}
    (aff : ∀ a : Γ(s.X,Affine.U P.i), φ (atO _ _ (inside P q₀) a) =
      B.τ (rational P.R ((Affine.sec P.i).symm a)))
    {V : s.X.Opens} (h : suppAt P q₀ ∈ V) (a : Γ(s.X,V))
    (p : Pol) (eq : φ (atO _ _ h a) = ι p) :
    ∀ᶠ y in 𝓝 q₀, RealPoint y → ∃ hy : suppAt P y ∈ V,
      Compact.atField (spMap y ≫ P.i) (atO _ _ hy a) = (ev (w.u y) p : ℂ) := by
  have hu : IsAffineOpen (Affine.U P.i) := (isAffineOpen_top _).image_of_isOpenImmersion _
  obtain ⟨d,k,hd⟩ := hu.exists_basicOpen_le (V := V) ⟨_,h⟩ (inside P q₀)
  obtain ⟨m,hm⟩ := clearOn hu d (res k a)
  obtain ⟨c,hc,_⟩ := hm m le_rfl
  let C := (Affine.sec P.i).symm c
  let D := (Affine.sec P.i).symm d
  have nz : q₀ D ≠ 0 := (Compact.principal P.i d _).mp hd
  have clear := congrArg φ (hc _ hd)
  rw [map_mul,map_pow,at_res,aff,aff,eq] at clear
  have ct : Continuous (fun y : Point P.R => y D) :=
    (continuous_apply D).comp (continuous_induced_dom (f := fun y : Point P.R => (y : P.R → ℂ)))
  have eqv (b : P.R) : lift B (B.τ (rational P.R b)) = ↑(fun y : Point P.R => y b) := by
    rw [onTensor]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => by simp [Piecewise.read,rational]
  have cl := congrArg (lift B) clear
  rw [map_mul,map_pow,eqv,eqv,polynomial w] at cl
  have law := eventually_nhdsWithin_iff.mp (Germ.coe_eq.mp cl)
  filter_upwards [ct.continuousAt.eventually_ne nz,law] with y ny hy ry
  have hy' := (Compact.principal P.i d y).mpr ny
  refine ⟨k hy',?_⟩
  apply mul_left_cancel₀ (pow_ne_zero m ny)
  have val : y C = y D ^ m * Compact.atField (spMap y ≫ P.i) (atO _ _ (k hy') a) := by
    unfold C D
    rw [← Compact.evaluate P.i c y (s.X.basicOpen_le d hy'),hc _ hy',map_mul,map_pow,
      at_res,Compact.evaluate]
  exact val.symm.trans (hy ry)
end AffinePoint

namespace Words
open MvPolynomial
open R27Model68.Chart (L ι ev)
variable {b d : Bool} {p q : Pol} {r : XY → XY} {J H : XY → ℝ}
abbrev entry (t : XY) (j : Fin 2) := ![t.1,t.2] j
/-- Homogeneous coordinate polynomials for the original projective plane. -/
structure Homogeneous (b : Bool) (r : XY → XY) (H : XY → ℝ) where
  den : Pol
  num : Fin 2 → Pol
  live : supported b den
  wall : ∀ t, H t = ev t den
  plane : ∀ t, H t ≠ 0 → ∀ j, entry (r t) j * H t = ev t (num j)

theorem clearWord (word : Trace d r J H) (h : Tracks b d p q) :
    Nonempty (Homogeneous b (r ∘ pairAt p q) (H ∘ pairAt p q)) := by
  induction word generalizing p q with
  | start rev c =>
    let N : Fin 2 → Pol := if rev then ![q+C c,1] else ![1,q+C c]
    refine ⟨⟨p,N,h.fst,fun _ => rfl,fun t nt j => ?_⟩⟩
    change ev t p ≠ 0 at nt
    cases rev <;> fin_cases j <;> simp [entry,N,top,order,pairAt,ev] <;>
      unfold ev at nt <;> field_simp
  | more rev c _ ih =>
    obtain ⟨x,y,k,e⟩ := pass h
    rw [Function.comp_assoc,Function.comp_assoc,← e]
    exact ih k

theorem normalized (word : Trace b r J H) : Nonempty (Homogeneous b r H) := by
  have eq : pairAt (X 0) (X 1) = id := by ext <;> simp [pairAt,ev]
  simpa only [eq,Function.comp_id] using clearWord word (initialTrack b)

theorem necessary (w : Trace b r J H) (t : XY) (h : H t ≠ 0) : (axes b).ok t := by
  induction w generalizing t with
  | start rev c => exact ⟨h,one_ne_zero⟩
  | @more d r J H rev c _ ih =>
    have e := ih (fan rev c t) h
    by_cases hc : c = 0
    · subst c
      cases d <;> cases rev <;>
        simp [axes,Axes.ok,Axes.a,ax,fan,order,next] at e ⊢ <;> tauto
    cases d <;> cases rev <;>
      simp [axes,Axes.ok,Axes.a,ax,fan,order,next,hc] at e ⊢ <;> tauto
end Words


namespace Transition
local instance : Chart.m.IsPrime := RingHom.ker_isPrime _
open Words MvPolynomial IsLocalRing
open R27Model68.Chart (L ι ev)
abbrev k : ℝ →+* L := ι.comp C
abbrev u : L := ι (X 0)
abbrev v : L := ι (X 1)

theorem atZero :
    ∃ e : L →+* ℝ, IsLocalHom e ∧ e.comp k = RingHom.id _ ∧ e u = 0 ∧ e v = 0 := by
  have unit (d : Chart.D) : IsUnit (ev 0 d.val) := isUnit_iff_ne_zero.mpr d.property
  let e : L →+* ℝ := IsLocalization.lift unit
  have read (p : Pol) : e (ι p) = ev 0 p := IsLocalization.lift_eq unit p
  have c (r) : e (k r) = r := (read _).trans (eval_C _)
  exact ⟨e,IsLocalHom.of_surjective e (fun r => ⟨_,c r⟩),RingHom.ext c,
    by rw [u,read];simp [ev],by rw [v,read];simp [ev]⟩

theorem generate : maximalIdeal L = Ideal.span {u,v} := by
  have m : Chart.m = Ideal.span {X 0,X 1} := by
    let J : Ideal Pol := Ideal.span {X 0,X 1}
    have sub (p : Pol) : p - C (ev 0 p) ∈ J := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [ev]
      | add p q h g =>
        rw [map_add,map_add,add_sub_add_comm]
        exact J.add_mem h g
      | mul_X p j h =>
        have mem : X j ∈ J := by apply Ideal.subset_span; fin_cases j <;> simp
        have z : ev 0 (X j) = 0 := by fin_cases j <;> simp [ev]
        rw [map_mul,z,mul_zero,map_zero,sub_zero]
        exact J.mul_mem_left _ mem
    refine le_antisymm (fun p h => ?_) (Ideal.span_le.mpr ?_)
    · have e : ev 0 p = 0 := h
      simpa only [e,map_zero,sub_zero] using sub p
    rintro _ (rfl|h)
    · show ev 0 (X 0) = 0
      simp [ev]
    rw [Set.mem_singleton_iff] at h
    subst h
    show ev 0 (X 1) = 0
    simp [ev]
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Chart.m L]
  exact (congrArg (Ideal.map ι) m).trans (by rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton])

theorem ext {B : Type} [CommRing B] {f g : L →+* B}
    (hc : ∀ c, f (k c) = g (k c)) (hx : f u = g u) (hy : f v = g v) : f = g := by
  apply IsLocalization.ringHom_ext Chart.D
  apply MvPolynomial.ringHom_ext' (RingHom.ext hc)
  intro j
  fin_cases j
  · exact hx
  exact hy

theorem substitute {B : Type} [CommRing B] [IsLocalRing B] (a : ℝ →+* B)
    (e : B →+* ℝ) [IsLocalHom e] (c : e.comp a = RingHom.id ℝ)
    (x y : B) (hx : e x = 0) (hy : e y = 0) :
    ∃ r : L →+* B, IsLocalHom r ∧ (∀ z, r (k z) = a z) ∧ r u = x ∧ r v = y := by
  let g : Pol →+* B := eval₂Hom a ![x,y]
  have read : e.comp g = ev 0 := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro z
      change e (g (C z)) = ev 0 (C z)
      rw [show g (C z) = a z from eval₂Hom_C _ _ _]
      exact (DFunLike.congr_fun c z).trans (eval_C _).symm
    intro j
    fin_cases j <;> simp [g,ev,hx,hy]
  have unit (d : Chart.D) : IsUnit (g d.val) := by
    rw [← isUnit_map_iff e,isUnit_iff_ne_zero]
    exact (DFunLike.congr_fun read d.val).symm ▸ (show ev 0 d.val ≠ 0 from d.property)
  let r : L →+* B := IsLocalization.lift unit
  have image (p : Pol) : r (ι p) = g p := IsLocalization.lift_eq unit p
  have ru : r u = x := by rw [u,image];simp [g]
  have rv : r v = y := by rw [v,image];simp [g]
  have loc : IsLocalHom r := by
    apply ((local_hom_TFAE r).out 1 3).mpr
    rw [generate,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,ru,rv]
    have mem (t : B) (h : e t = 0) : t ∈ maximalIdeal B := fun ht => (ht.map e).ne_zero h
    exact Ideal.span_le.mpr (Set.insert_subset (mem x hx) (Set.singleton_subset_iff.mpr (mem y hy)))
  exact ⟨r,loc,fun z => (image _).trans (eval₂Hom_C _ _ _),ru,rv⟩

def across (rev : Bool) (c : ℝ) (a b : L) : L × L :=
  if rev then (a*(b+k c),a) else (a,a*(b+k c))

theorem change (rev : Bool) (c : ℝ) :
    ∃ f : L →+* L, (∀ z, f (k z) = k z) ∧ (f u,f v) = across rev c u v ∧
    ∀ p : Pol, ∃ q : Pol, f (ι p) = ι q ∧ ∀ t, ev t q = ev (fan rev c t) p := by
  obtain ⟨e,loc,h,hx,hy⟩ := atZero
  let a := across rev c u v
  have x : e a.1 = 0 := by cases rev <;> simp [a,across,hx]
  have y : e a.2 = 0 := by cases rev <;> simp [a,across,hx]
  obtain ⟨f,_,hc,hu,hv⟩ := substitute k e h _ _ x y
  have vars (j : Fin 2) : ∃ q : Pol, f (ι (X j)) = ι q ∧ ∀ t, ev t q = ev (fan rev c t) (X j) := by
    let N : Fin 2 → Pol := if rev then ![X 0*(X 1+C c),X 0] else ![X 0,X 0*(X 1+C c)]
    refine ⟨N j,?_,?_⟩
    · fin_cases j
      · change f u = _
        rw [hu]
        cases rev <;> simp [a,across,N,u,v,k]
      change f v = _
      rw [hv]
      cases rev <;> simp [a,across,N,u,v,k]
    intro t
    cases rev <;> fin_cases j <;> simp [ev,N,fan,order]
  refine ⟨f,hc,Prod.ext hu hv,fun p => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C z => exact ⟨C z,hc z,fun t => by simp [ev]⟩
  | add p q hp hq =>
    obtain ⟨a,ha,e⟩ := hp
    obtain ⟨b,hb,d⟩ := hq
    exact ⟨a+b,by rw [map_add,map_add,ha,hb,map_add],fun t => by rw [map_add,e,d,map_add]⟩
  | mul_X p j hp =>
    obtain ⟨a,ha,e⟩ := hp
    obtain ⟨b,hb,d⟩ := vars j
    exact ⟨a*b,by rw [map_mul,map_mul,ha,hb,map_mul],fun t => by rw [map_mul,e,d,map_mul]⟩

/-- At a point of the simple centre on the actual real blowup, one of the
two centred polynomial local rings is the new stalk. The universal property
gives one inverse. The exceptional parameter is regular, so the value on the
ratio and hence the other inverse are forced. -/
theorem step {X Y : Scheme.{0}} {I : X.IdealSheafData} {g : Y ⟶ X}
    (bl : Blows I g) (y : Y) (old : O (g y) ≃+* L)
    (centre : idealAt I (g y) = maximalIdeal (O (g y)))
    (ρ : O y →+* ℝ)
    (rc : ∀ c, ρ ((g.stalkMap y).hom (old.symm (k c))) = c) :
    ∃ (rev : Bool) (c : ℝ) (new : O y ≃+* L),
      ∀ p : Pol, ∃ q : Pol, new ((g.stalkMap y).hom (old.symm (ι p))) = ι q ∧
        ∀ t, ev t q = ev (fan rev c t) p := by
  let d := (g.stalkMap y).hom
  let k' := d.comp (old.symm.toRingHom.comp k)
  let _ := k'.toAlgebra
  let r : O y →ₐ[ℝ] ℝ := { ρ with commutes' := rc }
  have loc : IsLocalHom ρ := IsLocalHom.of_surjective ρ (fun c => ⟨_,rc c⟩)
  have gen : idealAt I (g y) = Ideal.span {old.symm u,old.symm v} := by
    have mapped : (maximalIdeal L).map old.symm.toRingHom = maximalIdeal (O (g y)) := by
      apply le_antisymm
      · exact Ideal.map_le_iff_le_comap.mpr fun a ha h => ha ((MulEquiv.isUnit_map old.symm).mp h)
      intro a ha
      have mem : old a ∈ maximalIdeal L := fun h => ha ((MulEquiv.isUnit_map old).mp h)
      exact (old.symm_apply_apply a) ▸ Ideal.mem_map_of_mem old.symm.toRingHom mem
    rw [centre,← mapped,generate,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    rfl
  have zero (t) (ht : t ∈ idealAt I (g y)) : r (d t) = 0 := by
    rw [centre] at ht
    by_contra h
    exact ht ((isUnit_map_iff d t).mp ((isUnit_map_iff ρ (d t)).mp (isUnit_iff_ne_zero.mpr h)))
  obtain ⟨s,t,c,_,hs,ht,_,which⟩ := Centre.onBlow I g bl y r _ _ gen zero
  obtain ⟨a,la,ac,au,av⟩ := substitute k' ρ (RingHom.ext rc) s t hs ht
  obtain ⟨rev,hx,hy⟩ : ∃ rev : Bool, d (old.symm u) = a (across rev c u v).1 ∧
      d (old.symm v) = a (across rev c u v).2 := by
    rcases which with ⟨x,z⟩|⟨x,z⟩
    · exact ⟨false,x.trans au.symm,by simp only [across,Bool.false_eq_true,↓reduceIte,map_mul,map_add,au,av,ac];exact z⟩
    exact ⟨true,by simp only [across,↓reduceIte,map_mul,map_add,au,av,ac];exact x,z.trans au.symm⟩
  obtain ⟨f,hc,hf,polys⟩ := change rev c
  have fu := congrArg Prod.fst hf
  have fv := congrArg Prod.snd hf
  change f u = _ at fu
  change f v = _ at fv
  let i := f.comp old.toRingHom
  have eq : a.comp f = d.comp old.symm.toRingHom := by
    apply Transition.ext
    · intro z
      rw [RingHom.comp_apply,hc,ac];rfl
    · rw [RingHom.comp_apply,fu];exact hx.symm
    rw [RingHom.comp_apply,fv];exact hy.symm
  have triangle : a.comp i = d := by
    apply RingHom.ext
    intro x
    exact (DFunLike.congr_fun eq (old x)).trans (congrArg d (old.symm_apply_apply x))
  have overEq (x : L) : i (old.symm x) = f x := by simp [i]
  have cart : (idealAt I (g y)).map i = Ideal.span {u} := by
    rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,overEq,overEq,fu,fv]
    cases rev
    · exact Ideal.span_pair_eq_span_left_iff_dvd.mpr (dvd_mul_right _ _)
    rw [Set.pair_comm]
    exact Ideal.span_pair_eq_span_left_iff_dvd.mpr (dvd_mul_right _ _)
  obtain ⟨j,aj,jd⟩ := Successor63.retract bl y i a triangle
    ⟨u,mem_nonZeroDivisors_iff_ne_zero.mpr Chart.prime.ne_zero,cart⟩
  have back (x : L) : j (d (old.symm x)) = f x :=
    (DFunLike.congr_fun jd (old.symm x)).trans (overEq x)
  have onF (x : L) : j (a (f x)) = f x :=
    (congrArg j (DFunLike.congr_fun eq x)).trans (back x)
  have onK (z) : j (a (k z)) = k z := by simpa only [hc] using onF (k z)
  have onU : j (a u) = u ∧ j (a (u * (v+k c))) = u * (v+k c) := by
    have h₁ := onF u
    have h₂ := onF v
    rw [fu] at h₁
    rw [fv] at h₂
    cases rev
    · exact ⟨h₁,h₂⟩
    exact ⟨h₂,h₁⟩
  have onV : j (a v) = v := by
    have h := onU.2
    rw [map_mul,map_add,map_mul,map_add,onU.1,onK] at h
    exact add_right_cancel (mul_left_cancel₀ Chart.prime.ne_zero h)
  have ja : j.comp a = RingHom.id L := Transition.ext onK onU.1 onV
  let e := RingEquiv.ofRingHom j a ja aj
  refine ⟨rev,c,e,fun p => ?_⟩
  obtain ⟨q,h,qv⟩ := polys p
  exact ⟨q,(back _).trans h,qv⟩
end Transition

namespace Projective
open Origin62 R27Initial66 Words AffinePoint
open R27Model68.Chart (L ι ev)
attribute [local instance] MvPolynomial.gradedAlgebra Origin62.integralPlane

abbrev numerator (i : Fin 3) (j : Fin 2) := coordOf i ((2 : Fin 3).succAbove j)

theorem overlap (i : Fin 3) (j : Fin 2) (x : Q) (hi : x ∈ patchOf i) (hv : x ∈ V) :
    atO _ x hi (den i) * atO _ x hv (varOf 2 j) = atO _ x hi (numerator i j) := by
  have e := ratioOn i ((2 : Fin 3).succAbove j)
  rw [show coordOf 2 ((2 : Fin 3).succAbove j) = varOf 2 j from
    congrArg (onPatch (std (R := ℚ) 2).embed) ((std 2).var j)] at e
  have h := congrArg (atO (V ⊓ patchOf i) x ⟨hv,hi⟩) e
  have hx : x ∈ V ⊓ patchOf i := ⟨hv,hi⟩
  exact (congrArg₂ (· * ·) (at_res inf_le_right x hx (den i))
    (at_res inf_le_left x hx (varOf 2 j))).symm.trans
      ((map_mul (atO _ x hx) _ _).symm.trans (h.trans (at_res inf_le_right x hx (numerator i j))))

theorem generic (i : Fin 3) (j : Fin 2) (x : Q) (hi : x ∈ patchOf i) :
    Differential.atField Graph.base x (atO _ x hi (den i)) * Seat58.inc (MvPolynomial.X j) =
      Differential.atField Graph.base x (atO _ x hi (numerator i j)) := by
  let z := Differential.ξ Graph.base
  have hv : z ∈ V := genericChart 2
  have hz : z ∈ patchOf i := genericChart i
  have eq : Differential.readRing Graph.base V ⟨⟨z,hv⟩⟩ (varOf 2 j) =
      Seat58.inc (MvPolynomial.X j) := Differential.planeRead Graph.base _
  rw [Differential.atRead,Differential.atRead,← eq]
  change Differential.rho Graph.base (atO _ z hz (den i)) *
    Differential.rho Graph.base (atO _ z hv (varOf 2 j)) =
    Differential.rho Graph.base (atO _ z hz (numerator i j))
  rw [← map_mul,overlap]

/-- Read the actual rational plane over the sample. The denominator
does not vanish on that plane, since it cuts precisely the wall. -/
theorem integral (z : Plane) (i : Fin 3) (a : sp ℂ ⟶ Q)
    (plane : a = spMap (Rays.read z) ≫ (std 2).embed) (h : supp a ∈ patchOf i) :
    Compact.atField a (atO _ _ h (den i)) ≠ 0 ∧
      ∀ j, Compact.atField a (atO _ _ h (den i)) * (entry (Area58.start.p z) j : ℂ) =
        Compact.atField a (atO _ _ h (numerator i j)) := by
  subst a
  let a := spMap (Rays.read z) ≫ (std 2).embed
  have hv : supp a ∈ V := ⟨_,trivial,rfl⟩
  have hz : supp a ∈ Zchart := (coverEq 2).le hv
  have unit : IsUnit (atO _ _ h (den i)) :=
    (Q.mem_basicOpen (den i) _ h).mp ((zOpen (std i) _ h).mp hz)
  refine ⟨(unit.map (Compact.atField a)).ne_zero,fun j => ?_⟩
  have v : Compact.atField a (atO _ _ hv (varOf 2 j)) = (entry (Area58.start.p z) j : ℂ) := by
    have e := Compact.evaluate (std (R := ℚ) 2).embed
      (Affine.sec _ (MvPolynomial.X j)) (Rays.read z) hv
    rw [RingEquiv.symm_apply_apply] at e
    refine e.trans ?_
    fin_cases j <;> simp [Rays.read,evalZ,entry,Area58.start]
  rw [← v,← map_mul,overlap]

variable {f : BinaryPolynomial} {s : Surface f} {S : Scheme.{0}} {p : S ⟶ model.X}
  {g : s.X ⟶ S} {b : Bool} {r : XY → XY} {H J : XY → ℝ}

abbrev site (s : Surface f) (op : IsOpenImmersion s.ι) : Paths.View :=
  ⟨s.X,s.π,s.proper,s.integral,s.ι,op⟩

/-- Three regular functions in a standard patch. -/
structure Images {Z : Scheme.{0}} (a : Z ⟶ model.X) (x : Z) (φ : O x →+* L)
    (n : Homogeneous b r H) where
  i : Fin 3
  mem : a x ∈ patchOf i
  wall : φ ((a.stalkMap x).hom (atO _ _ mem (den i))) = ι n.den
  coords : ∀ j, φ ((a.stalkMap x).hom (atO _ _ mem (numerator i j))) = ι (n.num j)

theorem extendField (base : Differential.Site) (z : base.X) (u : O z →+* L)
    (inj : Function.Injective u) :
    ∃ l : Seat58.Kxy →+* FractionRing L, ∀ t, ComplexChart.emb L (u t) =
      l (Differential.atField base z t) := by
  have := base.integral
  let k := (ComplexChart.emb L).comp u
  have kinj := (ComplexChart.faithful L).comp inj
  let field : base.X.functionField →+* FractionRing L := IsFractionRing.lift (g := k) kinj
  refine ⟨field.comp (Differential.fieldMap base).toRingHom,fun v => ?_⟩
  change k v = field (Differential.fieldMap base ((Differential.fieldMap base).symm
      (algebraMap (O z) base.X.functionField v)))
  rw [RingEquiv.apply_symm_apply]
  exact (IsFractionRing.lift_algebraMap kinj v).symm

theorem anchor (op : IsOpenImmersion s.ι) (pl : s.ι ≫ g ≫ p = model.base.ι)
    (x : s.X) (φ : O x →+* L) (faith : Function.Injective φ)
    (n : Homogeneous b r H) (img : Images (g ≫ p) x φ n) :
    Nonempty (Reading.Anchor p (g x) b r H) := by
  let a := g ≫ p
  let u := φ.comp (a.stalkMap x).hom
  have inj : Function.Injective u := faith.comp (Paths.inject (X := Paths.origin) (Y := site s op) a pl x)
  obtain ⟨l,comp⟩ := extendField Graph.base (a x) u inj
  have up (v : O (a x)) : φ ((g.stalkMap x).hom ((p.stalkMap (g x)).hom v)) = u v := by
    unfold u a
    rw [Scheme.Hom.stalkMap_comp];rfl
  refine ⟨⟨φ.comp (g.stalkMap x).hom,l,fun t => (congrArg (ComplexChart.emb L) (up t)).trans (comp t),?_,?_⟩⟩
  · intro t ht d hd
    have div : t ∣ atO _ _ img.mem (den img.i) := by
      apply Ideal.mem_span_singleton.mp
      rw [← ht]
      exact (R27Initial66.reduced img.i _ img.mem).symm ▸ Ideal.subset_span (Set.mem_singleton _)
    have same : n.den = d := by
      apply MvPolynomial.funext
      intro y
      have e : ![y 0,y 1] = y := by ext j;fin_cases j <;> rfl
      simpa only [ev,e] using (n.wall (y 0,y 1)).symm.trans (hd (y 0,y 1))
    change φ ((g.stalkMap x).hom ((p.stalkMap (g x)).hom t)) ∣ ι d
    have e : u (atO _ _ img.mem (den img.i)) = ι d := img.wall.trans (congrArg ι same)
    exact (dvd_of_eq (up t)).trans ((map_dvd u div).trans (dvd_of_eq e))
  intro j
  refine ⟨n.num j,n.den,n.live,?_,fun t hn => by rw [← n.wall]; exact n.plane t (by rwa [n.wall]) j⟩
  have e := congrArg l (generic img.i j _ img.mem)
  let D := atO _ _ img.mem (den img.i)
  let N := atO _ _ img.mem (numerator img.i j)
  rw [mul_comm]
  exact (congrArg (fun z => ComplexChart.emb L z * l (Seat58.inc (MvPolynomial.X j)))
    img.wall.symm).trans ((congrArg (· * l (Seat58.inc (MvPolynomial.X j))) (comp D)).trans
      ((map_mul l _ _).symm.trans (e.trans ((comp N).symm.trans (congrArg _ (img.coords j))))))

variable (P : Piece s) [Algebra ℚ P.R] {q : Point P.R}
  {B : RingAt q} (w : Pair B) {φ : O (suppAt P q) →+* L}

theorem pull (aff : ∀ a : Γ(s.X,Affine.U P.i), φ (atO _ _ (inside P q) a) =
      B.τ (rational P.R ((Affine.sec P.i).symm a))) (a : s.X ⟶ Q)
    {V₀ : Q.Opens} (h : a (suppAt P q) ∈ V₀) (t : Γ(Q,V₀))
    (m : Pol) (eq : φ ((a.stalkMap _).hom (atO _ _ h t)) = ι m) :
    ∀ᶠ y in 𝓝 q, RealPoint y → ∃ hy : supp ((spMap y ≫ P.i) ≫ a) ∈ V₀,
      Compact.atField ((spMap y ≫ P.i) ≫ a) (atO _ _ hy t) = (ev (w.u y) m : ℂ) := by
  have e : φ (atO _ _ (show suppAt P q ∈ a ⁻¹ᵁ V₀ from h) ((a.app _).hom t)) = ι m :=
    (congrArg φ (a.germ_stalkMap_apply V₀ _ h t).symm).trans eq
  filter_upwards [readSection P w aff h ((a.app V₀).hom t) m e] with y hy ry
  obtain ⟨hv,e'⟩ := hy ry
  exact ⟨hv,(pushValue _ _ t hv).symm.trans e'⟩

theorem plane (aff : ∀ a : Γ(s.X,Affine.U P.i), φ (atO _ _ (inside P q) a) =
      B.τ (rational P.R ((Affine.sec P.i).symm a))) (a : s.X ⟶ Q)
    (pl : s.ι ≫ a = model.base.ι) (v : InfinitePlace ground)
    (tr : Trace b r J H) (n : Homogeneous b r H) (img : Images a (suppAt P q) φ n) :
    ∀ᶠ y in 𝓝 q, RealPoint y → ∀ z, Over P v y z →
      (axes b).ok (w.u y) ∧ r (w.u y) = Area58.start.p z := by
  have coord := Filter.eventually_all.mpr fun j =>
    pull P w aff a img.mem (numerator img.i j) _ (img.coords j)
  filter_upwards [pull P w aff a img.mem (den img.i) _ img.wall,coord] with y hy nums ry z hov
  obtain ⟨hi,eq⟩ := hy ry
  have base : (spMap y ≫ P.i) ≫ a = spMap (Rays.read z) ≫ (std 2).embed := by
    rw [show spMap y ≫ P.i = _ from hov,Rays.point,Category.assoc,pl,actualOpen]
  obtain ⟨nz,h⟩ := integral z _ _ base hi
  rw [eq,← n.wall] at nz
  have non : H (w.u y) ≠ 0 := Complex.ofReal_ne_zero.mp nz
  have entryEq (j : Fin 2) : entry (r (w.u y)) j = entry (Area58.start.p z) j := by
    obtain ⟨_,value⟩ := nums j ry
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ nz
    have read := h j
    rw [eq,← n.wall,value] at read
    rw [← Complex.ofReal_mul,mul_comm,n.plane _ non j,read]
  exact ⟨necessary tr _ non,Prod.ext (entryEq 0) (entryEq 1)⟩
end Projective


namespace History
open Words Paths Extension Projective
open R27Model68.Chart (L ι ev)
open scoped Classical
open CategoryTheory.Limits
variable {X Y Z : View}
def scalarAt (X : View) (z : space X) : ℝ →+* O z :=
  (Spec.preimage ((space X).fromSpecStalk z ≫ scalar X)).hom

theorem scalarDown (g : space Y ⟶ space X) (e : g ≫ scalar X = scalar Y)
    (y : space Y) (c : ℝ) : (g.stalkMap y).hom (scalarAt X (g y) c) = scalarAt Y y c := by
  have h : Spec.preimage ((space X).fromSpecStalk (g y) ≫ scalar X) ≫ g.stalkMap y =
      Spec.preimage ((space Y).fromSpecStalk y ≫ scalar Y) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_preimage,← Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc,e]
  exact ConcreteCategory.congr_hom h c

def Real (X : View) (z : space X) (e : O z →+* ℝ) := ∀ c, e (scalarAt X z c) = c

def Good (X : View) (a : X.X ⟶ Origin62.model.X) : Prop :=
  ∀ z : space X, ∀ e : O z →+* ℝ, Real X z e →
    a (down X z) ∉ Set.range Origin62.model.base.ι →
    ∃ (E : O z ≃+* L) (_ : ∀ c, E (scalarAt X z c) = Transition.k c)
      (b : Bool) (r : XY → XY) (J H : XY → ℝ) (_ : Trace b r J H)
      (n : Homogeneous b r H), Nonempty (Images (down X ≫ a) z E.toRingHom n)

/-- The local scheme-theoretic statement about the scalar-extended
centre. Off the centre its ideal is the unit ideal. -/
def Simple : Prop :=
  ∀ (X : View) (p : X.X), Place X p → ∀ (z : space X) (e : O z →+* ℝ), Real X z e →
    let I := (vanishing {p}).comap (down X)
    idealAt I z = ⊤ ∨ idealAt I z = IsLocalRing.maximalIdeal (O z)

def Initial : Prop := Good origin (𝟙 _)


theorem isolateFinite {K B : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    [CommRing B] (j : K →+* B) (k : ℝ →+* B) (e : B →+* ℝ)
    (ek : e.comp k = RingHom.id ℝ) (units : ∀ x, e x ≠ 0 → IsUnit x) (x : K) :
    j x = k (e (j x)) := by
  let _ := k.toAlgebra
  let i := e.comp j
  let y := i x
  have int : IsIntegral ℚ y := (Algebra.IsIntegral.isIntegral x).map i.toRatAlgHom
  let p := minpoly ℚ y
  let P := p.map (algebraMap ℚ ℝ)
  have root : P.eval y = 0 := by
    rw [show P = _ from rfl,Polynomial.eval_map,← Polynomial.aeval_def]
    exact minpoly.aeval _ _
  have simple : P.derivative.eval y ≠ 0 := by
    rw [show P = _ from rfl,Polynomial.derivative_map,Polynomial.eval_map,← Polynomial.aeval_def]
    have mp : 0 < p.natDegree := minpoly.natDegree_pos int
    intro h
    have nz : p.derivative ≠ 0 := mt Polynomial.derivative_eq_zero.mp mp.ne'
    exact (Polynomial.natDegree_derivative_lt mp.ne').not_ge
      (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ y h) nz)
  obtain ⟨q,nq,_,unique⟩ := Centre.isolate P y root simple
  have overEq : Polynomial.aeval x p = 0 := by
    apply i.injective
    change i.toRatAlgHom (Polynomial.aeval x p) = _
    rw [← Polynomial.aeval_algHom_apply,map_zero]
    exact minpoly.aeval _ _
  have zero : Polynomial.aeval (j x) P = 0 := by
    rw [Polynomial.aeval_def,show P = _ from rfl,Polynomial.eval₂_map]
    have e₀ := congrArg j overEq
    rw [Polynomial.aeval_def,Polynomial.hom_eval₂,map_zero] at e₀
    rw [RingHom.ext_rat ((algebraMap ℝ B).comp (algebraMap ℚ ℝ)) (j.comp (algebraMap ℚ K))]
    exact e₀
  apply unique B (j x) zero
  apply units
  rw [Polynomial.aeval_def,Polynomial.hom_eval₂,show e.comp (algebraMap ℝ B) = _ from ek]
  exact nq

theorem scalarSpec (X : View) (z : space X) :
    spMap (scalarAt X z) = (space X).fromSpecStalk z ≫ scalar X :=
  Spec.map_preimage _

theorem determine (X : View) (z : space X) {B : Type} [CommRing B]
    (a b : O z →+* B)
    (h : a.comp ((down X).stalkMap z).hom = b.comp ((down X).stalkMap z).hom)
    (r : a.comp (scalarAt X z) = b.comp (scalarAt X z)) : a = b := by
  have eq : spMap a = spMap b := by
    apply (cancel_mono ((space X).fromSpecStalk z)).mp
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ down X = (_ ≫ _) ≫ down X
      rw [Category.assoc,Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc,← Category.assoc]
      exact congrArg (· ≫ X.X.fromSpecStalk (down X z))
        (by rw [spMap,spMap,← Spec.map_comp,← Spec.map_comp];exact congrArg Spec.map (CommRingCat.hom_ext h))
    change (_ ≫ _) ≫ scalar X = (_ ≫ _) ≫ scalar X
    rw [Category.assoc,Category.assoc,← scalarSpec,spMap,spMap,spMap,← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext r)
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective eq)

theorem residue (X : View) (p : X.X) (hp : IsClosed ({p} : Set X.X)) :
    ∃ a : Algebra ℚ (IsLocalRing.ResidueField (O p)),
      @Module.Finite ℚ (IsLocalRing.ResidueField (O p)) _ _ a.toModule := by
  have := X.proper
  have : IsClosedImmersion (X.X.fromSpecResidueField p) :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.range_fromSpecResidueField];exact hp)
  have ty : LocallyOfFiniteType (X.X.fromSpecResidueField p ≫ X.π) := inferInstance
  obtain ⟨m,hm⟩ := Spec.map_surjective (X.X.fromSpecResidueField p ≫ X.π)
  rw [← hm] at ty
  have tf : m.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ty
  exact ⟨m.hom.toAlgebra,RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr tf⟩

/-- Over a closed rational point, the extension of the maximal ideal
at a real point has no other component or infinitesimal thickening. -/
theorem simple : Simple := by
  intro X p hp z e re
  dsimp only
  rw [Successor63.pull_eq]
  by_cases same : down X z = p
  swap
  · left
    rw [Origin62.offSupport,Ideal.map_top]
    change down X z ∉ ((vanishing {p}).support : Set X.X)
    rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal,
      TopologicalSpace.Closeds.coe_closure,hp.1.closure_eq]
    exact same
  subst p
  right
  rw [Origin62.Division.atClosed _ hp.1]
  obtain ⟨alg,fin⟩ := residue X _ hp.1
  let d := ((down X).stalkMap z).hom
  let m := IsLocalRing.maximalIdeal (O (down X z))
  let J := m.map d
  have le : J ≤ IsLocalRing.maximalIdeal (O z) :=
    Ideal.map_le_iff_le_comap.mpr fun a h u => h ((isUnit_map_iff d a).mp u)
  have loc : IsLocalHom e := IsLocalHom.of_surjective _ (fun c => ⟨_,re c⟩)
  have kernel (t : O z) (h : t ∈ IsLocalRing.maximalIdeal (O z)) : e t = 0 := by
    by_contra n
    exact h ((isUnit_map_iff e t).mp (isUnit_iff_ne_zero.mpr n))
  let π := Ideal.Quotient.mk J
  let e' := Ideal.Quotient.lift J e (fun a h => kernel a (le h))
  let k := π.comp (scalarAt X z)
  let j : IsLocalRing.ResidueField (O (down X z)) →+* (O z ⧸ J) :=
    Ideal.Quotient.lift m (π.comp d) (fun a h => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem d h))
  have unit (w : O z ⧸ J) (n : e' w ≠ 0) : IsUnit w := by
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ((isUnit_map_iff e t).mp (isUnit_iff_ne_zero.mpr n)).map π
  have eq : π = k.comp e := by
    apply determine
    · exact RingHom.ext fun t => isolateFinite j k e' (RingHom.ext re) unit (IsLocalRing.residue _ t)
    exact RingHom.ext fun c => (congrArg k (re c)).symm
  refine le_antisymm le fun t h => Ideal.Quotient.eq_zero_iff_mem.mp ?_
  change π t = 0
  rw [eq,RingHom.comp_apply,kernel t h,map_zero]

theorem off {S T : Scheme.{0}} {I : S.IdealSheafData} {g : T ⟶ S} (h : Blows I g)
    (y : T) (empty : idealAt I (g y) = ⊤) : Function.Bijective (g.stalkMap y).hom := by
  let m := (g.stalkMap y).hom
  obtain ⟨j,a,b⟩ := Successor63.retract h y (RingHom.id _) m (RingHom.comp_id _)
    ⟨1,one_mem _,by rw [empty,Ideal.map_top,Ideal.span_singleton_one]⟩
  exact ⟨Function.LeftInverse.injective (g := j) (fun x => DFunLike.congr_fun b x),
    fun x => ⟨j x,DFunLike.congr_fun a x⟩⟩

theorem samePoly {p q : Pol} (h : ∀ t, ev t p = ev t q) : p = q := by
  apply MvPolynomial.funext
  intro y
  have e : ![y 0,y 1] = y := by ext j;fin_cases j <;> rfl
  simpa only [ev,e] using h (y 0,y 1)

theorem unique {b : Bool} {r : XY → XY} {H : XY → ℝ}
    (n m : Homogeneous b r H) : n.den = m.den ∧ n.num = m.num := by
  have ne : n.den ≠ 0 := by
    obtain ⟨i,j,h⟩ := n.live
    intro z
    rw [z,map_zero,zero_dvd_iff] at h
    have u : (params b).x ≠ 0 := Chart.prime.ne_zero
    have v : (params b).y ≠ 0 := (params b).py.elim IsUnit.ne_zero Prime.ne_zero
    exact mul_ne_zero (pow_ne_zero _ u) (pow_ne_zero _ v) h
  refine ⟨samePoly fun t => (n.wall t).symm.trans (m.wall t),?_⟩
  funext j
  apply mul_left_cancel₀ ne
  apply samePoly
  intro t
  rw [map_mul,map_mul,← n.wall]
  by_cases z : H t = 0
  · rw [z,zero_mul,zero_mul]
  rw [← n.plane _ z,← m.plane _ z]

theorem link (a : X.X ⟶ Origin62.model.X) (carry : Good X a)
    (m : Y.X ⟶ X.X) (g : space Y ⟶ space X)
    (sq : IsPullback (down Y) g m (down X)) (base : g ≫ scalar X = scalar Y)
    (simple : Simple)
    (kind : IsIso m ∨ ∃ p, Place X p ∧ Blows (vanishing {p}) m ∧
        Blows ((vanishing {p}).comap (down X)) g) :
    Good Y (m ≫ a) := by
  intro y e re out
  have back (c : ℝ) : e ((g.stalkMap y).hom (scalarAt X (g y) c)) = c := by
    rw [scalarDown g base]; exact re c
  have swap : down Y ≫ m ≫ a = g ≫ down X ≫ a := by rw [← Category.assoc,sq.w,Category.assoc]
  have outside : a (down X (g y)) ∉ Set.range Origin62.model.base.ι := by
    change (g ≫ down X ≫ a) y ∉ _
    rw [← swap]
    exact out
  obtain ⟨E,sc,b,r,J,H,tr,n,⟨img⟩⟩ := carry _ (e.comp (g.stalkMap y).hom) back outside
  rw [swap]
  let t := down X ≫ a
  have old (z : O (t (g y))) :
      ((g ≫ t).stalkMap y).hom z = (g.stalkMap y).hom ((t.stalkMap (g y)).hom z) := by
    rw [Scheme.Hom.stalkMap_comp];rfl
  have choose : Function.Bijective (g.stalkMap y).hom ∨ ∃ I, Blows I g ∧
      idealAt I (g y) = IsLocalRing.maximalIdeal (O (g y)) := by
    rcases kind with iso|⟨p,hp,_,bl⟩
    · have : IsOpenImmersion g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq
        (inferInstanceAs (IsOpenImmersion m))
      exact .inl (ConcreteCategory.bijective_of_isIso _)
    rcases simple X p hp _ (e.comp (g.stalkMap y).hom) back with unit|cen
    · exact .inl (off bl y unit)
    exact .inr ⟨_,bl,cen⟩
  rcases choose with bij|⟨I,bl,cen⟩
  · let D := RingEquiv.ofBijective (g.stalkMap y).hom bij
    let F := D.symm.trans E
    have read (x) : F ((g.stalkMap y).hom x) = E x := congrArg E (D.symm_apply_apply x)
    refine ⟨F,fun c => ?_,b,r,J,H,tr,n,⟨⟨img.i,img.mem,?_,fun j => ?_⟩⟩⟩
    · rw [← scalarDown g base,read,sc]
    · exact (congrArg F (old _)).trans ((read _).trans img.wall)
    exact (congrArg F (old _)).trans ((read _).trans (img.coords j))
  have real (c : ℝ) : e ((g.stalkMap y).hom (E.symm (Transition.k c))) = c := by
    rw [← sc,E.symm_apply_apply];exact back c
  obtain ⟨rev,c,F,law⟩ := Transition.step bl y E cen e real
  have pass (x : O (g y)) (p : Pol) (eq : E x = ι p) :
      ∃ q : Pol, F ((g.stalkMap y).hom x) = ι q ∧ ∀ z, ev z q = ev (fan rev c z) p := by
    have e₁ := law p
    rw [← eq,E.symm_apply_apply] at e₁
    exact e₁
  obtain ⟨d,ed,wd⟩ := pass _ n.den img.wall
  choose N he hn using fun j => pass _ (n.num j) (img.coords j)
  have next := Trace.more rev c tr
  have live : supported (Words.next b rev c) d := by
    obtain ⟨p,hp,k⟩ := (route next).2
    have eq : p = d := samePoly (fun z => (k z).symm.trans ((n.wall _).trans (wd z).symm))
    exact eq ▸ hp
  let n' : Homogeneous (Words.next b rev c) (r ∘ fan rev c) (H ∘ fan rev c) :=
    ⟨d,N,live,fun z => (n.wall _).trans (wd z).symm,
      fun z hz j => (n.plane _ hz j).trans (hn j z).symm⟩
  refine ⟨F,fun a => ?_,_,_,_,_,next,n',⟨⟨img.i,img.mem,?_,fun j => ?_⟩⟩⟩
  · obtain ⟨p,hp,ep⟩ := pass _ (MvPolynomial.C a) (sc a)
    have eq : p = MvPolynomial.C a := samePoly fun z => by rw [ep];simp [ev]
    rw [← scalarDown g base,hp,eq];rfl
  · exact (congrArg F (old _)).trans ed
  exact (congrArg F (old _)).trans (he j)

theorem along {m : Y.X ⟶ X.X} (history : Extension.History X Y m) (simple : Simple)
    (a : X.X ⟶ Origin62.model.X) (h : Good X a) : Good Y (m ≫ a) := by
  induction history with
  | nil => rwa [Category.id_comp]
  | step m t _ g sq base kind _ ih =>
    rw [Category.assoc]
    exact ih _ (link a h m g sq base simple kind)

theorem actual {a : Y.X ⟶ Origin62.model.X} (history : Extension.History origin Y a)
    (seed : Initial) (simple : Simple) : Good Y a := by
  simpa only [Category.comp_id] using along history simple _ seed
end History


namespace InitialChart
open History Extension Paths Words Projective Transition
open R27Model68.Chart (L ι ev)
open CategoryTheory.Limits Origin62 R27Initial66 IsLocalRing
attribute [local instance] MvPolynomial.gradedAlgebra Origin62.integralPlane
variable {X : View}

theorem retract (z : space X) {W : Type} [CommRing W] [IsLocalRing W]
    (j : O (down X z) →+* W) (b : ℝ →+* W) (r : W →+* O z) [IsLocalHom r]
    (left : r.comp j = ((down X).stalkMap z).hom) (right : r.comp b = scalarAt X z) :
    ∃ l : O z →+* W, r.comp l = RingHom.id _ ∧ l.comp ((down X).stalkMap z).hom = j ∧
      l.comp (scalarAt X z) = b := by
  let a := spMap j ≫ X.X.fromSpecStalk (down X z)
  let f : sp W ⟶ space X := pullback.lift a (spMap b) (R27Smooth62.ratUnique _ _)
  have fst : f ≫ down X = a := pullback.lift_fst _ _ _
  have snd : f ≫ scalar X = spMap b := pullback.lift_snd _ _ _
  have eq : spMap r ≫ f = (space X).fromSpecStalk z := by
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ down X = _ ≫ down X
      rw [Category.assoc,fst,show a = _ from rfl,← Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk]
      have h : spMap r ≫ spMap j = Spec.map ((down X).stalkMap z) := by
        rw [spMap,spMap,← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext left)
      rw [h]
    change (_ ≫ _) ≫ scalar X = _ ≫ scalar X
    rw [Category.assoc,snd,← scalarSpec,spMap,spMap,spMap,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext right)
  have pt : f (closedPoint W) = z := by
    have p : spMap r (closedPoint (O z)) = closedPoint W := comap_closedPoint r
    erw [← p,← Scheme.Hom.comp_apply,eq,Scheme.fromSpecStalk_closedPoint]
  have ex : ∃ l : O z →+* W, spMap l ≫ (space X).fromSpecStalk z = f := by
    rw [← pt]
    exact ⟨(Scheme.stalkClosedPointTo f).hom,Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩
  obtain ⟨l,hl⟩ := ex
  have inv : spMap r ≫ spMap l = 𝟙 (sp (O z)) := by
    apply (cancel_mono ((space X).fromSpecStalk z)).mp
    rw [Category.assoc,hl,eq,Category.id_comp]
  have downEq : spMap l ≫ Spec.map ((down X).stalkMap z) = spMap j := by
    apply (cancel_mono (X.X.fromSpecStalk (down X z))).mp
    rw [Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc,hl,fst]
  have scalarEq : spMap l ≫ spMap (scalarAt X z) = spMap b := by
    rw [scalarSpec,← Category.assoc,hl,snd]
  rw [spMap,spMap,← Spec.map_comp,← Spec.map_id] at inv
  rw [spMap,spMap,← Spec.map_comp] at downEq
  rw [spMap,spMap,spMap,← Spec.map_comp] at scalarEq
  exact ⟨l,congrArg CommRingCat.Hom.hom (Spec.map_injective inv),
    congrArg CommRingCat.Hom.hom (Spec.map_injective downEq),
    congrArg CommRingCat.Hom.hom (Spec.map_injective scalarEq)⟩

theorem rational {S : Scheme.{0}} {R : Type} [CommRing R] (i : sp R ⟶ S) [IsOpenImmersion i]
    (x : S) (h : x ∈ Affine.U i)
    {B W : Type} [CommRing B] [CommRing W] [IsLocalRing B] [IsLocalRing W]
    (j : R →+* W) (r : W →+* B) [IsLocalHom r] (d : O x →+* B)
    (e : ∀ p, r (j p) = d (atO _ x h (Affine.sec i p))) :
    ∃ l : O x →+* W, r.comp l = d ∧ ∀ p, l (atO _ x h (Affine.sec i p)) = j p := by
  have hu : IsAffineOpen (Affine.U i) := (isAffineOpen_top _).image_of_isOpenImmersion _
  let t : Affine.U i := ⟨x,h⟩
  let p := (hu.primeIdealOf t).asIdeal
  let alg := (atO _ x h).toAlgebra
  have loc : IsLocalization.AtPrime (O x) p := hu.isLocalization_stalk t
  let g := j.comp (Affine.sec i).symm.toRingHom
  have agree (a) : r (g a) = d (atO _ x h a) := by
    exact (e ((Affine.sec i).symm a)).trans (by rw [RingEquiv.apply_symm_apply])
  have unit (a : p.primeCompl) : IsUnit (g a) := by
    rw [← isUnit_map_iff r,agree]
    exact (IsLocalization.map_units (O x) a).map d
  let l : O x →+* W := IsLocalization.lift unit
  have val (a) : l (atO _ x h a) = g a := IsLocalization.lift_eq unit _
  refine ⟨l,?_,fun a => ?_⟩
  · apply IsLocalization.ringHom_ext p.primeCompl
    exact RingHom.ext fun a => (congrArg r (val a)).trans (agree a)
  rw [val]
  exact congrArg j ((Affine.sec i).symm_apply_apply a)

theorem seed : Initial := by
  intro z e real outside
  let x : Q := down origin z
  have out : x ∉ V := by
    rintro ⟨w,_,hw⟩
    exact outside ⟨w,by rw [actualOpen];exact hw⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, x ∈ patchOf i := by
    obtain ⟨i,y,h⟩ := (coordCover ℚ).exists_eq x
    exact ⟨i,y,trivial,h⟩
  have idx : i = 0 ∨ i = 1 := by
    fin_cases i
    · exact .inl rfl
    · exact .inr rfl
    exact (out hi).elim
  let d := ((down origin).stalkMap z).hom
  let A := (atO _ x hi).comp (onPatch (std i).embed).toRingHom
  let y := d (A (MvPolynomial.X 0))
  let s := d (A (MvPolynomial.X 1))
  let c := e y
  have denEq : den i = varOf i 1 := by
    rcases idx with rfl|rfl
    · exact congrArg (onPatch (std (R := ℚ) 0).embed) ((std 0).var 1)
    exact congrArg (onPatch (std (R := ℚ) 1).embed) ((std 1).var 1)
  have le : IsLocalHom e := IsLocalHom.of_surjective e (fun c => ⟨_,real c⟩)
  have zero : e s = 0 := by
    by_contra h
    have unit : IsUnit (atO _ x hi (den i)) := by
      rw [denEq]
      exact (isUnit_map_iff d _).mp ((isUnit_map_iff e _).mp (isUnit_iff_ne_zero.mpr h))
    apply out
    exact (coverEq 2).ge ((zOpen (std i) x hi).mpr ((Q.mem_basicOpen (den i) x hi).mpr unit))
  obtain ⟨r,lr,rc,ru,rv⟩ := substitute (scalarAt origin z) e (RingHom.ext real) s
    (y - scalarAt origin z c) zero (by rw [map_sub,real];exact sub_self _)
  let j : BinaryPolynomial →+* L := MvPolynomial.eval₂Hom (k.comp (Rat.castHom ℝ)) ![v+k c,u]
  have agree : r.comp j = d.comp A := by
    apply MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _)
    intro l
    fin_cases l
    · change r (j (MvPolynomial.X 0)) = y
      rw [show j (MvPolynomial.X 0) = v + k c from MvPolynomial.eval₂Hom_X' _ _ _,map_add,rv,rc,sub_add_cancel]
    change r (j (MvPolynomial.X 1)) = s
    rw [show j (MvPolynomial.X 1) = u from MvPolynomial.eval₂Hom_X' _ _ _,ru]
  obtain ⟨j',eq,vals⟩ := rational (std (R := ℚ) i).embed x hi j r d (DFunLike.congr_fun agree)
  obtain ⟨l,rl,ld,lc⟩ := retract z j' k r eq (RingHom.ext rc)
  have pull (p : BinaryPolynomial) : l (d (A p)) = j p :=
    (DFunLike.congr_fun ld _).trans (vals p)
  have onK (a) : l (scalarAt origin z a) = k a := DFunLike.congr_fun lc a
  have onS : l s = u := (pull _).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  have onY : l y = v + k c := (pull _).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  have lr' : l.comp r = RingHom.id _ := by
    apply Transition.ext
    · intro a;rw [RingHom.comp_apply,rc,onK];rfl
    · rw [RingHom.comp_apply,ru,onS];rfl
    rw [RingHom.comp_apply,rv,map_sub,onY,onK,add_sub_cancel_right];rfl
  let E := RingEquiv.ofRingHom l r lr' rl
  let rev := decide (i = 1)
  let N : Fin 2 → Pol := if rev then ![MvPolynomial.X 1+MvPolynomial.C c,1]
    else ![1,MvPolynomial.X 1+MvPolynomial.C c]
  let n : Homogeneous false (top rev c) Prod.fst :=
    ⟨MvPolynomial.X 0,N,⟨1,0,by simp [params]⟩,fun t => by simp [ev],by
      intro t h j
      change t.1 ≠ 0 at h
      cases hr : rev <;> fin_cases j <;> simp [N,hr,entry,ev,top,order] <;> field_simp⟩
  refine ⟨E,onK,_,_,_,_,Trace.start rev c,n,?_⟩
  rw [Category.comp_id]
  refine ⟨⟨i,hi,?_,fun j => ?_⟩⟩
  · change l (d (atO _ x hi (den i))) = u
    rw [denEq];exact onS
  change l (d (atO _ x hi (numerator i j))) = ι (N j)
  have unit (hj : numerator i j = 1) : l (d (atO _ x hi (numerator i j))) = 1 := by
    rw [hj,map_one]
    exact (congrArg l (map_one d)).trans (map_one l)
  have var (hj : numerator i j = varOf i 0) : l (d (atO _ x hi (numerator i j))) = v + k c := by
    rw [hj];exact onY
  fin_cases j <;> rcases idx with rfl|rfl
  · simpa [N,rev] using unit ((congrArg (onPatch (std (R := ℚ) 0).embed) (std 0).unit).trans (map_one _))
  · simpa [N,rev,k,v] using var (congrArg (onPatch (std (R := ℚ) 1).embed) ((std 1).var 0))
  · simpa [N,rev,k,v] using var (congrArg (onPatch (std (R := ℚ) 0).embed) ((std 0).var 0))
  simpa [N,rev] using unit ((congrArg (onPatch (std (R := ℚ) 1).embed) (std 1).unit).trans (map_one _))
end InitialChart


namespace RealPiece
open AffinePoint Words Paths Extension
open R27Model68.Chart (L)
open IsLocalRing CategoryTheory.Limits
variable {X : View} {R : Type} [CommRing R] [Algebra ℚ R]

theorem identify (i : sp R ⟶ X.X) [IsOpenImmersion i] (q : Point R)
    (z : space X) (e : O z →+* ℝ) (re : History.Real X z e)
    (h : down X z ∈ Affine.U i)
    (read : ∀ a, ((e (((down X).stalkMap z).hom (atO _ _ h (Affine.sec i a))) : ℝ) : ℂ) = q a)
    (E : O z ≃+* L) (sc : ∀ c, E (History.scalarAt X z c) = Transition.k c) :
    ∃ B : RingAt q, ∀ a : Γ(X.X,Affine.U i), E (((down X).stalkMap z).hom (atO _ _ h a)) =
      B.τ (rational R ((Affine.sec i).symm a)) := by
  let d := ((down X).stalkMap z).hom
  let m := d.comp ((atO _ _ h).comp (Affine.sec i).toRingHom)
  let b := History.scalarAt X z
  let _ := (b.comp (algebraMap ℚ ℝ)).toAlgebra
  let F := (Algebra.TensorProduct.lift (R := ℚ) b.toRatAlgHom m.toRatAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom
  have on (c : ℝ) (a : R) : F (c ⊗ₜ[ℚ] a) = b c * m a := by simp [F]
  have value (p : Piecewise.Tensor R) : ((e (F p) : ℝ) : ℂ) = atY q p := by
    induction p using TensorProduct.inductionOn with
    | tmul c a =>
      rw [on,map_mul,Complex.ofReal_mul,show e (b c) = c from re c,show ((e (m a) : ℝ) : ℂ) = q a from read a]
      simp [atY]
    | add x y hx hy => rw [map_add,map_add,Complex.ofReal_add,hx,hy,map_add]
  let P := RingHom.ker (atY q)
  have : P.IsPrime := RingHom.ker_isPrime _
  let W := Localization.AtPrime P
  let t := algebraMap (Piecewise.Tensor R) W
  have loc : IsLocalHom e := IsLocalHom.of_surjective e (fun c => ⟨_,re c⟩)
  have unit (u : P.primeCompl) : IsUnit (F u.val) := by
    rw [← isUnit_map_iff e,isUnit_iff_ne_zero,← Complex.ofReal_ne_zero,value]
    exact u.property
  let r : W →+* O z := IsLocalization.lift unit
  have eq (a) : r (t a) = F a := IsLocalization.lift_eq unit a
  have lr : IsLocalHom r := by
    apply ((local_hom_TFAE r).out 1 3).mpr
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P W,Ideal.map_map,Ideal.map_le_iff_le_comap]
    intro a ha hunit
    have n : e (r (t a)) ≠ 0 := (hunit.map e).ne_zero
    rw [eq,← Complex.ofReal_ne_zero,value] at n
    exact n ha
  let c := t.comp (Algebra.TensorProduct.includeLeft : ℝ →ₐ[ℚ] Piecewise.Tensor R).toRingHom
  let j := t.comp (rational R)
  have rc (x) : r (c x) = b x := by
    change r (t (x ⊗ₜ[ℚ] (1:R))) = _
    rw [eq,on,map_one,mul_one]
  have rj (a) : r (j a) = d (atO _ _ h (Affine.sec i a)) := by
    change r (t ((1:ℝ) ⊗ₜ[ℚ] a)) = _
    rw [eq,on,map_one,one_mul];rfl
  obtain ⟨base,rb,vals⟩ := InitialChart.rational i _ h j r d rj
  obtain ⟨l,rl,ld,lc⟩ := InitialChart.retract z base c r rb (RingHom.ext rc)
  have recover (a : Piecewise.Tensor R) : l (F a) = t a := by
    induction a using TensorProduct.inductionOn with
    | tmul x a =>
      have bl : l (b x) = c x := DFunLike.congr_fun lc x
      have ml : l (m a) = j a := (DFunLike.congr_fun ld _).trans (vals a)
      rw [on,map_mul,bl,ml]
      change t (x ⊗ₜ[ℚ] (1:R)) * t ((1:ℝ) ⊗ₜ[ℚ] a) = _
      rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  let τ := E.toRingHom.comp F
  have locL : let _ := τ.toAlgebra; IsLocalization (good q) L := by
    let _ := τ.toAlgebra
    refine ⟨⟨fun a => (unit a).map E,?_,?_⟩⟩
    · intro x
      obtain ⟨u,hu⟩ := IsLocalization.surj P.primeCompl (l (E.symm x))
      have a := congrArg r hu
      change r (l (E.symm x) * t u.2) = r (t u.1) at a
      rw [map_mul,eq,eq,show r (l (E.symm x)) = E.symm x from DFunLike.congr_fun rl _] at a
      have v := congrArg E a
      rw [map_mul,RingEquiv.apply_symm_apply] at v
      exact ⟨u,v⟩
    intro x y hxy
    have mxy : F x = F y := E.injective hxy
    apply IsLocalization.exists_of_eq (S := W)
    exact (recover x).symm.trans ((congrArg l mxy).trans (recover y))
  refine ⟨⟨τ,locL,fun a => ?_⟩,fun a => ?_⟩
  · change E (F _) = _
    rw [on,map_one,mul_one];exact sc a
  change _ = E (F ((1:ℝ) ⊗ₜ[ℚ] (Affine.sec i).symm a))
  rw [on,map_one,one_mul]
  simp [m,d]
end RealPiece


namespace RealPiece
open AffinePoint Words Paths Extension
open R27Model68.Chart (L)
open IsLocalRing CategoryTheory.Limits
variable {X : View} {R : Type} [CommRing R]

theorem realMap {A : Type} [CommRing A] (e : A →+* ℝ) (b : ℝ →+* A)
    (h : spMap e ≫ spMap b = 𝟙 _) : ∀ c, e (b c) = c := by
  rw [spMap,spMap,← Spec.map_comp,← Spec.map_id] at h
  have eq : e.comp b = RingHom.id ℝ := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  exact fun c => DFunLike.congr_fun eq c

theorem lift (i : sp R ⟶ X.X) [IsOpenImmersion i] (q : Point R)
    (qR : R →+* ℝ) (factor : spMap Complex.ofRealHom ≫ spMap qR = spMap q) :
    ∃ (z : space X) (e : O z →+* ℝ), History.Real X z e ∧ down X z = supp (spMap q ≫ i) ∧
      ∃ h : down X z ∈ Affine.U i, ∀ a,
        ((e (((down X).stalkMap z).hom (atO _ _ h (Affine.sec i a))) : ℝ) : ℂ) = q a := by
  let m := spMap qR ≫ i
  let f : sp ℝ ⟶ space X := pullback.lift m (𝟙 _) (R27Smooth62.ratUnique _ _)
  have fst : f ≫ down X = m := pullback.lift_fst _ _ _
  have snd : f ≫ scalar X = 𝟙 _ := pullback.lift_snd _ _ _
  let z := supp f
  let e := (Scheme.stalkClosedPointTo f).hom
  have sq : spMap e ≫ (space X).fromSpecStalk z = f := Scheme.Spec_stalkClosedPointTo_fromSpecStalk f
  have real : History.Real X z e := by
    have eq : spMap e ≫ spMap (History.scalarAt X z) = 𝟙 _ := by
      rw [History.scalarSpec,← Category.assoc,sq,snd]
    exact realMap e (History.scalarAt X z) eq
  have image : down X z = supp m := by
    change (f ≫ down X) (closedPoint ℝ) = _
    rw [fst]
  have suppEq : supp m = supp (spMap q ≫ i) := by
    rw [← factor,Category.assoc]
    exact congrArg (fun t : sp ℝ => m t) (Subsingleton.elim _ _)
  have h : down X z ∈ Affine.U i := by rw [image];exact ⟨_,trivial,rfl⟩
  refine ⟨z,e,real,image.trans suppEq,h,fun a => ?_⟩
  have onRing : spMap (e.comp ((down X).stalkMap z).hom) ≫ X.X.fromSpecStalk (down X z) = m := by
    have comp : spMap (e.comp ((down X).stalkMap z).hom) = spMap e ≫ Spec.map ((down X).stalkMap z) := by
      rw [spMap,spMap,← Spec.map_comp];rfl
    rw [comp,Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc,sq,fst]
  have evalAt (x : X.X) (eq : x = supp m) (r : O x →+* ℝ)
      (base : spMap r ≫ X.X.fromSpecStalk x = m) (hx : x ∈ Affine.U i) :
      r (atO _ _ hx (Affine.sec i a)) = qR a := by
    subst x
    have val : spMap r = spMap (Compact.atField m) :=
      (cancel_mono (X.X.fromSpecStalk (supp m))).mp
        (base.trans (Scheme.Spec_stalkClosedPointTo_fromSpecStalk m).symm)
    have eqr : r = Compact.atField m := congrArg CommRingCat.Hom.hom (Spec.map_injective val)
    rw [eqr]
    exact (Compact.evaluate i (Affine.sec i a) qR hx).trans
      (congrArg qR ((Affine.sec i).symm_apply_apply a))
  have qa : Complex.ofRealHom.comp qR = q := by
    rw [spMap,spMap,spMap,← Spec.map_comp] at factor
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective factor)
  exact (congrArg Complex.ofReal (evalAt _ image _ onRing h)).trans (DFunLike.congr_fun qa a)

end RealPiece

namespace LocalRingChart
open AffinePoint Words Piecewise
open R27Model68.Chart (L ι ev)
variable {f : BinaryPolynomial} {s : Surface f} {S : Scheme.{0}} {p : S ⟶ Origin62.model.X}
  {g : s.X ⟶ S} {T : Tests} {D : Graph.Descent T}
  (F : LogFrame s) (P : Piece s) (v : InfinitePlace ground)

/-- The coefficient is a regular element of the same chart ring.
The two comparisons must use the same whole-plane unit. -/
def Sections {b : Bool} {r : XY → XY} {J H : XY → ℝ} (_tr : Trace b r J H)
    [Algebra ℚ P.R] {q : Point P.R} {B : RingAt q} (w : Pair B) : Prop :=
  ∃ (unitPoly : BinaryPolynomial) (_ : IsUnit unitPoly) (c : L),
    ∀ᶠ y in 𝓝 q, RealPoint y → ∀ z, Over P v y z →
      let t := w.u y
      Piecewise.Match F P y z (integerEvaluation unitPoly z) (J t)
        (((axes b).a t).1 * ((axes b).a t).2) (Chart.val c t : ℂ)

/-- The only input on the graph side is the composite map to the original
plane. There is no choice of a map out of the graph stalk or its field. -/
def Need (a : s.X ⟶ Origin62.model.X) (q : Point P.R) : Prop :=
  ∃ (_ : Algebra ℚ P.R) (B : RingAt q) (b : Bool) (r : XY → XY) (J H : XY → ℝ)
    (tr : Trace b r J H),
    Nonempty (Projective.Images a (suppAt P q) (AffinePoint.stalk P B).choose
      (Classical.choice (normalized tr))) ∧
    Sections F P v tr (Classical.choice (pair B))

theorem constant (u : BinaryPolynomial) (hu : IsUnit u) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ z : Plane, integerEvaluation u z = k := by
  obtain ⟨k,h,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  exact ⟨k,h.ne_zero,fun z => by simp [e,integerEvaluation,PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation]⟩

theorem supply (h : Graph.Resolved D p) (op : IsOpenImmersion s.ι)
    (pl : s.ι ≫ g ≫ p = Origin62.model.base.ι)
    (q : Point P.R) (rq : RealPoint q) (data : Need F P v (g ≫ p) q) :
    Piecewise.Input F P v h g q := by
  obtain ⟨alg,B,b,r,J,H,tr,⟨img⟩,u,hu,c,sec⟩ := data
  let n := Classical.choice (normalized tr)
  let φ := (AffinePoint.stalk P B).choose
  obtain ⟨faith,aff⟩ := (AffinePoint.stalk P B).choose_spec
  let w := Classical.choice (pair B)
  obtain ⟨k,kn,eqk⟩ := constant u hu
  obtain ⟨a,e,en,eq⟩ := represent B c
  refine ⟨alg,b,r,J,H,tr,Projective.anchor op pl (suppAt P q) φ faith n img,
    w.x,w.y,w.d,a,e,k,kn,w.nd,en,w.xq,w.yq,?_⟩
  filter_upwards [sec,separate w rq (finiteTest P),Projective.plane P w aff (g ≫ p) pl v tr n img,
    AffinePoint.evaluation w rq c a e en eq] with y hs unique hp hc ry
  refine ⟨unique ry,fun z hov => ⟨(hp ry z hov).1,(hp ry z hov).2,?_⟩⟩
  have m := hs ry z hov
  rw [eqk] at m
  rw [hc ry]
  exact m
end LocalRingChart

namespace LocalRingChart
open Paths
variable {f A B : BinaryPolynomial} {Y : Seat59.Fixed f} {T : Tests}

def AtPoint (geom : Paths.Geometry Y) (one : Y.G.B = 1) (s : Selected.Start Y)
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
      Need F (L.P i) v (D.g ≫ U.N.a ≫ U.ρ) q

theorem atPoint (geom : Paths.Geometry Y) (one : Y.G.B = 1) (s : Selected.Start Y)
    (U : Selected.Input Y A B T) (h : AtPoint geom one s U) : At geom one s U := by
  let D := (geom.2 A B T U).choose
  have pl : D.X.G.base.ι ≫ D.g ≫ U.N.a ≫ U.ρ = Origin62.model.base.ι := by
    erw [← Category.assoc,D.plane,← Category.assoc,U.N.plane,U.plane]
  intro big X F L v i q hq out lim hist off qR factor
  exact supply F (L.P i) v U.resolved D.X.G.base.openPlane pl q (limitReal lim)
    (h big L v i q hq out lim hist off qR factor)

def RealCharts (Y : Seat59.Fixed f) : Prop :=
  ∀ (geom : Paths.Geometry Y) (s : Selected.Start Y) (h : SimultaneousAt Y) (_ : Y.big) (G : Area58.Lattice),
    Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 →
    elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (Area58.start.p z),plain B (Area58.start.p z)) = G.p z) →
    let make := (Selected.inputs Y s h A B).choose_spec.choose_spec
    (∀ o : OrbitList (axesList f A B), AtPoint geom h.1 s (make _ o).choose) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
        Coefficients D → ∀ o : OrbitList (productList f A B D), AtPoint geom h.1 s (make _ o).choose

theorem parts (tails : R27Canonical64.Tails) (work : OnChoice tails (@RealCharts)) :
    OnChoice tails (@Pieces) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf geom s h big G reach A B k hk el same
  obtain ⟨a,b⟩ := work cap f hf ns ng np nb nm cl gi cmp sm sf geom s h big G reach A B k hk el same
  exact ⟨fun o => atPoint geom h.1 s _ (a o),
    fun D ht hr hc he co o => atPoint geom h.1 s _ (b D ht hr hc he co o)⟩

theorem chosen (tails : R27Canonical64.Tails) (work : OnChoice tails (@RealCharts)) :
    OnChoice tails (@Paths.Charts) := charts tails (parts tails work)
end LocalRingChart

namespace Assembly
open AffinePoint Words Paths LocalRingChart
open R27Model68.Chart (L)
variable {f : BinaryPolynomial} {X : Stage f} {big : Big X.G.π X.bundle}
abbrev surface (X : Stage f) (big : Big X.G.π X.bundle) : Surface f := ⟨Travel.area X,big⟩

/-- Identify the real stalk of the given piece with its tensor localization.
Require the comparison only for fields of coordinates with the actual three
projective readings. This obligation does not supply a word or a graph map. -/
def Compare (X : Stage f) (big : Big X.G.π X.bundle)
    (F : LogFrame (surface X big)) (P : Piece (surface X big)) (v : InfinitePlace ground)
    (a : X.G.X ⟶ Origin62.model.X) (q : Point P.R) : Prop :=
  ∃ (z : Extension.space (see X.G)) (e : O z →+* ℝ),
    History.Real _ z e ∧ Extension.down (see X.G) z = suppAt P q ∧
    ∀ E : O z ≃+* L, (∀ c, E (History.scalarAt _ z c) = Transition.k c) →
    ∃ (_ : Algebra ℚ P.R) (B : RingAt q),
      (∀ (t : O (suppAt P q)) (u : O (Extension.down (see X.G) z)), HEq t u →
        (AffinePoint.stalk P B).choose t = E (((Extension.down (see X.G)).stalkMap z).hom u)) ∧
      ∀ (b : Bool) (r : XY → XY) (J H : XY → ℝ) (tr : Trace b r J H) (n : Homogeneous b r H),
        Nonempty (Projective.Images (Extension.down (see X.G) ≫ a) z E.toRingHom n) →
          Sections F P v tr (Classical.choice (pair B))

theorem transfer {Z W : Scheme.{0}} (d : Z ⟶ W) (a : W ⟶ Origin62.model.X)
    (z : Z) (x : W) (hx : d z = x)
    (E : O z ≃+* L) (φ : O x →+* L)
    (eq : ∀ (t : O x) (u : O (d z)), HEq t u → φ t = E ((d.stalkMap z).hom u))
    {b : Bool} {r : XY → XY} {H : XY → ℝ} (n m : Homogeneous b r H)
    (h : Nonempty (Projective.Images (d ≫ a) z E.toRingHom n)) :
    Nonempty (Projective.Images a x φ m) := by
  subst x
  obtain ⟨img⟩ := h
  obtain ⟨hd,hn⟩ := History.unique n m
  have pull (t : O (a (d z))) :
      φ ((a.stalkMap (d z)).hom t) = E (((d ≫ a).stalkMap z).hom t) := by
    rw [Scheme.Hom.stalkMap_comp]
    exact eq _ _ HEq.rfl
  refine ⟨⟨img.i,img.mem,?_,fun j => ?_⟩⟩
  · erw [pull,← hd];exact img.wall
  erw [pull,← hn];exact img.coords j


/-- Only the regular log section comparisons. The word, chart and readings
are now input to this last comparison, and the conclusion asks for the two log identities. -/
def LogLaw (F : LogFrame (surface X big)) (P : Piece (surface X big)) (v : InfinitePlace ground)
    (a : X.G.X ⟶ Origin62.model.X) (q : Point P.R) : Prop :=
  ∀ (_ : Algebra ℚ P.R) (B : RingAt q) (b : Bool) (r : XY → XY) (J H : XY → ℝ)
    (tr : Trace b r J H) (n : Homogeneous b r H),
    Nonempty (Projective.Images a (suppAt P q) (AffinePoint.stalk P B).choose n) →
      Sections F P v tr (Classical.choice (pair B))

theorem extOnPiece {T : Scheme.{0}} {R : Type} [CommRing R]
    (i : sp R ⟶ T) [IsOpenImmersion i] (x : T) (hx : x ∈ Affine.U i)
    (φ ψ : O x →+* L)
    (h : ∀ u : Γ(T,Affine.U i), φ (atO _ x hx u) = ψ (atO _ x hx u)) : φ = ψ := by
  have hu : IsAffineOpen (Affine.U i) := (isAffineOpen_top _).image_of_isOpenImmersion _
  let t : Affine.U i := ⟨x,hx⟩
  let p := (hu.primeIdealOf t).asIdeal
  let st := (atO _ x hx).toAlgebra
  have loc : IsLocalization.AtPrime (O x) p := hu.isLocalization_stalk t
  apply IsLocalization.ringHom_ext p.primeCompl
  exact RingHom.ext h

theorem compare (F : LogFrame (surface X big)) (P : Piece (surface X big)) (v : InfinitePlace ground)
    (a : X.G.X ⟶ Origin62.model.X) (q : Point P.R) (qR : P.R →+* ℝ)
    (factor : spMap Complex.ofRealHom ≫ spMap qR = spMap q)
    (law : LogLaw F P v a q) : Compare X big F P v a q := by
  have op : IsOpenImmersion (show sp P.R ⟶ (see X.G).X from P.i) := P.op
  obtain ⟨z,e,re,hz,h,read⟩ := RealPiece.lift (X := see X.G) P.i q qR factor
  refine ⟨z,e,re,hz,fun E sc => ?_⟩
  obtain ⟨alg,_,_⟩ := Rays.gens P
  obtain ⟨B,aff⟩ := RealPiece.identify (X := see X.G) P.i q z e re h read E sc
  have compat (x : X.G.X) (eq : Extension.down (see X.G) z = x)
      (φ : O x →+* L) (hx : x ∈ Affine.U P.i)
      (ag : ∀ u : Γ(X.G.X,Affine.U P.i), φ (atO _ _ hx u) =
        B.τ (rational P.R ((Affine.sec P.i).symm u))) :
      ∀ (t : O x) (u : O (Extension.down (see X.G) z)), HEq t u →
        φ t = E (((Extension.down (see X.G)).stalkMap z).hom u) := by
    subst x
    have same : φ = E.toRingHom.comp ((Extension.down (see X.G)).stalkMap z).hom := by
      exact extOnPiece P.i _ hx _ _ (fun u => (ag u).trans (aff u).symm)
    intro t u he
    rw [same,eq_of_heq he];rfl
  have same := compat _ hz _ (inside P q) (AffinePoint.stalk P B).choose_spec.2
  refine ⟨alg,B,same,fun b r J H tr n img => law alg B b r J H tr n ?_⟩
  exact transfer _ _ z _ hz E _ same n n img

theorem join (seed : History.Initial) (simple : History.Simple)
    (F : LogFrame (surface X big)) (P : Piece (surface X big)) (v : InfinitePlace ground)
    (a : X.G.X ⟶ Origin62.model.X) (q : Point P.R)
    (history : Extension.History origin (see X.G) a)
    (out : a (suppAt P q) ∉ Set.range Origin62.model.base.ι)
    (comp : Compare X big F P v a q) : Need F P v a q := by
  obtain ⟨z,e,re,hz,convert⟩ := comp
  obtain ⟨E,sc,b,r,J,H,tr,n,img⟩ :=
    History.actual history seed simple z e re (by rw [hz];exact out)
  obtain ⟨alg,B,aff,sections⟩ := convert E sc
  exact ⟨alg,B,b,r,J,H,tr,transfer _ _ z _ hz E _ aff n _ img,sections _ _ _ _ tr n img⟩

variable {A B : BinaryPolynomial} {Y : Seat59.Fixed f} {T : Tests}
def Sample (geom : Paths.Geometry Y) (one : Y.G.B = 1) (s : Selected.Start Y)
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
      LogLaw F (L.P i) v (D.g ≫ U.N.a ≫ U.ρ) q


theorem sample (seed : History.Initial) (simple : History.Simple)
    (geom : Paths.Geometry Y) (one : Y.G.B = 1) (s : Selected.Start Y)
    (U : Selected.Input Y A B T) (h : Sample geom one s U) : AtPoint geom one s U := by
  intro big X F L v i q hq out lim hist off qR factor
  exact join seed simple F (L.P i) v _ q hist off (compare F _ _ _ q qR factor (h big L v i q hq out lim hist off qR factor))

def Comparison (Y : Seat59.Fixed f) : Prop :=
  ∀ (geom : Paths.Geometry Y) (s : Selected.Start Y) (h : SimultaneousAt Y) (_ : Y.big) (G : Area58.Lattice),
    Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 →
    elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (Area58.start.p z),plain B (Area58.start.p z)) = G.p z) →
    let make := (Selected.inputs Y s h A B).choose_spec.choose_spec
    (∀ o : OrbitList (axesList f A B), Sample geom h.1 s (make _ o).choose) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
        Coefficients D → ∀ o : OrbitList (productList f A B D), Sample geom h.1 s (make _ o).choose

theorem models (seed : History.Initial) (simple : History.Simple) (tails : R27Canonical64.Tails) (work : OnChoice tails (@Comparison)) :
    OnChoice tails (@RealCharts) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf geom s h big G reach A B k hk el same
  obtain ⟨a,b⟩ := work cap f hf ns ng np nb nm cl gi cmp sm sf geom s h big G reach A B k hk el same
  exact ⟨fun o => sample seed simple geom h.1 s _ (a o),
    fun D ht hr hc he co o => sample seed simple geom h.1 s _ (b D ht hr hc he co o)⟩


theorem charts (tails : R27Canonical64.Tails) (work : OnChoice tails (@Comparison)) :
    OnChoice tails (@Paths.Charts) := chosen tails (models InitialChart.seed History.simple tails work)
end Assembly
end R27Germs70
end
