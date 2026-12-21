import R27Surface57
import Split55

noncomputable section
namespace Seat58
open Row27 Seat54 Seat56 Seat57 Filter
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector
open CategoryTheory AlgebraicGeometry NumberField
open OAI.NumberTheory.Vojta
open scoped Classical TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
local instance : NumberField ground := ⟨⟩
set_option autoImplicit false
set_option maxHeartbeats 1800000

section Polynomials
open MvPolynomial

abbrev Box (k : ℕ) := restrictDegree (Fin 2) ℚ k

theorem boxRank (k : ℕ) : Module.finrank ℚ (Box k) = (k+1)^2 := by
  let S : Set (Fin 2 →₀ ℕ) := {a | ∀ i, a i ≤ k}
  let e : S ≃ (Fin 2 → Fin (k+1)) :=
    { toFun := fun a i => ⟨a.val i, Nat.lt_succ_of_le (a.property i)⟩
      invFun := fun u => ⟨Finsupp.equivFunOnFinite.symm (fun i => (u i).val), by
        intro i
        rw [← Finsupp.equivFunOnFinite_apply, Equiv.apply_symm_apply]
        exact Nat.le_of_lt_succ (u i).isLt⟩
      left_inv := fun a => by
        apply Subtype.ext
        exact Finsupp.equivFunOnFinite.symm_apply_apply a.val
      right_inv := fun u => by
        funext i
        apply Fin.ext
        exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j => (u j).val)) i }
  let _ := Fintype.ofEquiv _ e.symm
  exact (Module.finrank_eq_card_basis (basisRestrictSupport ℚ S)).trans
    ((Fintype.card_congr e).trans (by simp))

theorem boxIff (P : BinaryPolynomial) (k : ℕ) :
    P ∈ Box k ↔ ∀ i, degreeOf i P ≤ k := by
  simp only [Box, mem_restrictDegree, degreeOf_le_iff]
  exact ⟨fun h i a ha => h a ha i, fun h a ha i => h i a ha⟩

theorem boxFinite (k : ℕ) : Module.Finite ℚ (Box k) :=
  Module.finite_of_finrank_pos (by rw [boxRank]; positivity)

/-- The kernel of (P,Q) ↦ P + gQ detects a section divisible by the fibre equation. -/
theorem divisible {W : Submodule ℚ BinaryPolynomial} {k : ℕ} {g : BinaryPolynomial}
    (bd : W ≤ Box k)
    (large : (k + g.totalDegree + 1)^2 < Module.finrank ℚ W + (k+1)^2) :
    ∃ Q : BinaryPolynomial, Q ≠ 0 ∧ g * Q ∈ W := by
  let F := W.subtype.coprod ((LinearMap.mulLeft ℚ g).comp (Box k).subtype)
  have hf (x : W × Box k) : F x ∈ Box (k + g.totalDegree) := by
    apply (boxIff _ _).mpr
    intro i
    change degreeOf i (x.1.val + g * x.2.val) ≤ _
    apply (degreeOf_add_le _ _ _).trans
    refine max_le (le_trans ((boxIff _ _).mp (bd x.1.property) i) (Nat.le_add_right _ _)) ?_
    rw [Nat.add_comm k]
    exact (degreeOf_mul_le _ _ _).trans
      (Nat.add_le_add (degreeOf_le_totalDegree _ _) ((boxIff _ _).mp x.2.property i))
  let T := F.codRestrict _ hf
  let _ := boxFinite k
  let _ := boxFinite (k + g.totalDegree)
  let _ : Module.Finite ℚ W := Module.Finite.of_injective (Submodule.inclusion bd)
    (Submodule.inclusion_injective bd)
  by_contra! no
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨P,Q⟩ h
    have eq : P.val + g * Q.val = 0 := congrArg Subtype.val h
    have he := eq_neg_of_add_eq_zero_left eq
    have hz : Q.val = 0 := by
      by_contra hn
      apply no Q.val hn
      rw [← neg_neg (g * Q.val), ← he]
      exact W.neg_mem P.property
    rw [hz,mul_zero,neg_zero] at he
    exact Prod.ext (Subtype.ext he) (Subtype.ext hz)
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod,boxRank,boxRank] at h
  exact large.not_ge h

theorem width {j d D C N : ℕ} (hj : C * (2*D*d + 2*d + d^2) < j)
    (hN : j^2 ≤ C * N) : (D*j + d + 1)^2 < N + (D*j+1)^2 := by
  have pos : 0 < j := lt_of_le_of_lt (Nat.zero_le _) hj
  have aux : (2*D*d + 2*d + d^2)*j < N := by
    by_contra! h
    have a := hN.trans (Nat.mul_le_mul_left C h)
    rw [← mul_assoc] at a
    exact (Nat.mul_lt_mul_of_pos_right hj pos).not_ge (by simpa [sq] using a)
  have b : 2*d + d^2 ≤ (2*d + d^2)*j := Nat.le_mul_of_pos_right _ pos
  nlinarith only [aux,b]

end Polynomials

variable {X : Scheme.{0}} {π : X ⟶ sp ℚ} {L : X.Modules}
  {f : BinaryPolynomial} {r : ℕ} {ι : sp BinaryPolynomial ⟶ X}
  {hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial)}
  {m : Model π L} {b : StalkCoordinates L} {H : Hermitian π b}

abbrev Kxy := FractionRing BinaryPolynomial
abbrev inc := algebraMap BinaryPolynomial Kxy

/-- Regularity of adjoint polynomials at the generic points of the boundary.
The chosen plane frame is recorded by its coefficients a along those points. -/
structure Adjoint (π : X ⟶ sp ℚ) (L : X.Modules) (f : BinaryPolynomial) (r : ℕ) where
  I : Type
  R : I → Subring Kxy
  a : I → Kxy
  inverse : ∀ i, (inc (f - r))⁻¹ ∈ R i
  W : ℕ → Submodule ℚ BinaryPolynomial
  extend : ∀ j, letI := globals π (tensorPow L j); W j ≃ₗ[ℚ] Γ(tensorPow L j, ⊤)
  regular : ∀ j P, P ∈ W j ↔ ∀ i, inc P * (a i)^j ∈ R i
  D : ℕ
  limit : ∀ j, W j ≤ Box (D*j)
  dim : topologicalKrullDim X = 2

theorem Adjoint.rank (A : Adjoint π L f r) (j : ℕ) :
    dimensionOfSections π (tensorPow L j) = Module.finrank ℚ (A.W j) := by
  let _ := globals π (tensorPow L j)
  exact (A.extend j).finrank_eq.symm

theorem Adjoint.pair (A : Adjoint π L f r) (big : Big π L) (hg : f - r ≠ 0) :
    ∃ j : ℕ, 0 < j ∧ ∃ Q : BinaryPolynomial, Q ≠ 0 ∧ Q ∈ A.W j ∧ f*Q ∈ A.W j := by
  obtain ⟨d,hd,C,h⟩ := big
  have he : d = 2 := by
    have e := hd.symm.trans A.dim
    exact_mod_cast e
  subst d
  let g := f - r
  obtain ⟨j,hj,hl⟩ := (h.and_eventually (eventually_gt_atTop
    (C * (2*A.D*g.totalDegree + 2*g.totalDegree + g.totalDegree^2)))).exists
  rw [A.rank] at hj
  obtain ⟨Q,hQ,hP⟩ := divisible (g := g) (A.limit j) (width hl hj)
  have hn : inc g ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr hg
  have hq : Q ∈ A.W j := by
    apply (A.regular _ _).mpr
    intro i
    have hp := (A.regular _ _).mp hP i
    rw [map_mul,mul_assoc] at hp
    exact (show (inc g)⁻¹ * (inc g * (inc Q * A.a i ^ j)) = inc Q * A.a i ^ j
      from inv_mul_cancel_left₀ hn _) ▸ (A.R i).mul_mem (A.inverse i) hp
  refine ⟨j,lt_of_le_of_lt (Nat.zero_le _) hl,Q,hQ,hq,?_⟩
  have hsum := (A.W j).add_mem hP ((A.W j).smul_mem (r : ℚ) hq)
  rw [Algebra.smul_def,map_natCast,show g * Q + r*Q = f*Q by unfold g; ring] at hsum
  exact hsum

open MonoidalCategory in
def pairSec (M L : X.Modules) {U : X.Opens} (s : Γ(M,U)) (t : Γ(L,U)) :
    Γ(tensor M L,U) :=
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (presheaf M ⊗ presheaf L :)
  η.app (Opposite.op U) (s ⊗ₜ[Γ(X,U)] t)

def powerSec (L : X.Modules) {U : X.Opens} (s : Γ(L,U)) :
    (j : ℕ) → Γ(tensorPow L j,U) :=
  Nat.rec (motive := fun j => (Γ(tensorPow L j,U) : Type)) (1 : Γ(X,U)) fun j prev =>
    let e : tensorPow L (j+1) = tensor (tensorPow L j) L :=
      Function.iterate_succ_apply' (fun M => tensor M L) j _
    e.symm ▸ pairSec _ _ prev s

structure PowerBasis (b : StalkCoordinates L) (j : ℕ) where
  β : StalkCoordinates (tensorPow L j)
  pure : ∀ (U : X.Opens) (s : Γ(L,U)) (x : X) (h : x ∈ U),
    β x (germ _ (powerSec L s j) x h) = (b x (germ _ s x h))^j

theorem PowerBasis.eval {j : ℕ} (B : PowerBasis b j) {U : X.Opens} (s : Γ(L,U))
    (p : Pt π ground) (h : supp p.val ∈ U) :
    OAI.NumberTheory.Vojta.value B.β (powerSec L s j) p.val h =
      (OAI.NumberTheory.Vojta.value b s p.val h)^j := by
  unfold OAI.NumberTheory.Vojta.value
  rw [B.pure]
  exact map_pow (Scheme.stalkClosedPointTo p.val).hom _ _

theorem liftPoint (m : Model π L) (p : Pt π ground) (w : Primes ground) :
    ∃! y, Extends m p w y := by
  let g := spMap (algebraMap ground (Kv w)) ≫ p.val ≫ m.j
  let t := (Int.castRingHom (Ov w)).comp Rat.ringOfIntegersEquiv.toRingHom
  have hg : g ≫ m.base = spMap (Ov w).subtype ≫ spMap t := by
    unfold g
    rw [Category.assoc, Category.assoc, m.genericFibre.w, ← Category.assoc p.val,
      p.property]
    unfold spMap
    rw [← Spec.map_comp,← Spec.map_comp,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext
    intro a
    obtain ⟨n,rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
    rw [show Rat.ringOfIntegersEquiv.symm n = (n : 𝓞 ℚ) by
      simp]
    simp only [map_intCast]
  let sq : ValuativeCommSq m.base := ⟨Ov w,Kv w,g,spMap t,⟨hg⟩⟩
  have hc := m.proper.toUniversallyClosed
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let _ := hc.1 sq
  let _ := m.proper
  exact ⟨sq.commSq.lift,sq.commSq.fac_left,fun y h =>
    dvrUnique (K := Kv w) m.base y _ (h.trans sq.commSq.fac_left.symm)⟩

theorem unitAt {Y : Scheme.{0}} {N : Y.Modules} (c : StalkCoordinates N)
    {U : Y.Opens} (s : Γ(N,U)) {R : Type} [CommRing R] [IsLocalRing R]
    (y : sp R ⟶ Y) (h : supp y ∈ U) (hg : Generates N s (supp y) h) :
    IsUnit (OAI.NumberTheory.Vojta.value c s y h) := by
  apply IsUnit.map (Scheme.stalkClosedPointTo y).hom
  let e := c (supp y)
  have ht : e.symm 1 ∈ Submodule.span (O (supp y)) {germ N s (supp y) h} := by
    rw [show Submodule.span _ _ = ⊤ from hg]
    trivial
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ht
  have h' := congrArg e ha
  rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul] at h'
  exact isUnit_iff_exists_inv.mpr ⟨a,(mul_comm _ _).trans h'⟩

/-- A finite trivializing atlas and the scalar identifying the two generic fibres.
No order, unit transition, positivity or section bound is part of these data. -/
structure Atlas (m : Model π L) (b : StalkCoordinates L) where
  I : Type
  fin : Fintype I
  U : I → m.Y.Opens
  cover : ∀ y : m.Y, ∃ i, y ∈ U i
  s : ∀ i, Γ(m.ext,U i)
  gen : ∀ i z hz, Generates m.ext (s i) z hz
  c : StalkCoordinates m.ext
  compare : ∀ (p : Pt π ground) (w : Primes ground) y, Extends m p w y →
    ∃ z : Kv w, z ≠ 0 ∧ ∀ (V : m.Y.Opens) (h : supp y ∈ V) (t : Γ(m.ext,V)),
      ∃ hx, algebraMap ground (Kv w)
        (OAI.NumberTheory.Vojta.value b (restrictSection m t) p.val hx) =
        z * ((OAI.NumberTheory.Vojta.value c t y h : Ov w) : Kv w)

attribute [local instance] Atlas.fin

def Atlas.reading (T : Atlas m b) (p : Pt π ground) (i : T.I) : ground :=
  if h : supp p.val ∈ m.j ⁻¹ᵁ T.U i then
    OAI.NumberTheory.Vojta.value b (restrictSection m (T.s i)) p.val h else 0

theorem Atlas.reference (T : Atlas m b) (p : Pt π ground) (w : Primes ground) :
    ∃ e ∈ Set.range (T.reading p), Frame m b p w e := by
  obtain ⟨y,hy,_⟩ := liftPoint m p w
  obtain ⟨i,hi⟩ := T.cover (supp y)
  obtain ⟨_,_,comp⟩ := T.compare p w y hy
  obtain ⟨hx,_⟩ := comp (T.U i) hi (T.s i)
  exact ⟨_,Set.mem_range_self i,y,hy,T.U i,hi,T.s i,T.gen i,hx,dite_eq_left hx⟩

theorem Atlas.nonzero (T : Atlas m b) {p : Pt π ground} {w : Primes ground} {e : ground}
    (he : Frame m b p w e) : e ≠ 0 := by
  obtain ⟨y,hy,V,h,t,ht,hx,rfl⟩ := he
  obtain ⟨z,hz,comp⟩ := T.compare p w y hy
  obtain ⟨_,eq⟩ := comp V h t
  intro h0
  rw [h0,map_zero] at eq
  exact mul_ne_zero hz ((unitAt T.c t y h (ht _ h)).map (Ov w).subtype).ne_zero eq.symm

theorem Atlas.transition (T : Atlas m b) {p : Pt π ground} {w : Primes ground} {e a : ground}
    (he : Frame m b p w e) (ha : Frame m b p w a) :
    ∃ u : (Ov w)ˣ, algebraMap ground (Kv w) a = algebraMap ground (Kv w) e * (u.val : Kv w) := by
  obtain ⟨y,hy,V,h,t,ht,hx,rfl⟩ := he
  obtain ⟨y',hy',V',h',t',ht',hx',rfl⟩ := ha
  have heq := (liftPoint m p w).unique hy' hy
  subst y'
  obtain ⟨z,_,comp⟩ := T.compare p w y hy
  obtain ⟨_,e₁⟩ := comp V h t
  obtain ⟨_,e₂⟩ := comp V' h' t'
  let u := (unitAt T.c t y h (ht _ h)).unit
  let v := (unitAt T.c t' y h' (ht' _ h')).unit
  refine ⟨u⁻¹*v,?_⟩
  rw [e₁,e₂,mul_assoc]
  congr 1
  change (Ov w).subtype v.val = (Ov w).subtype u.val * (Ov w).subtype (u⁻¹*v).val
  rw [← map_mul,← Units.val_mul, mul_inv_cancel_left]

def Atlas.frames (T : Atlas m b) (p : Pt π ground) : Frames m b p := by
  choose e hr hf using T.reference p
  refine ⟨e,(Set.finite_range (T.reading p)).subset (Set.range_subset_iff.mpr hr),
    fun w => T.nonzero (hf w),hf,?_⟩
  intro w y hy V h t ht
  obtain ⟨_,_,comp⟩ := T.compare p w y hy
  obtain ⟨hx,_⟩ := comp V h t
  exact ⟨hx,T.transition (hf w) ⟨y,hy,V,h,t,ht,hx,rfl⟩⟩

open scoped nonZeroDivisors
abbrev positive (R : Type) [CommRing R] := (ℕ⁰).map (Nat.castRingHom R)
abbrev RatChart (R : Type) [CommRing R] := Localization (positive R)

theorem clearOne {R : Type} [CommRing R] (a : RatChart R) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ n : ℕ, d ∣ n → ∃ z : R, (n : RatChart R)*a = algebraMap R _ z := by
  obtain ⟨⟨z,s⟩,he⟩ := IsLocalization.surj (positive R) a
  obtain ⟨d,hd,eq⟩ := Submonoid.mem_map.mp s.property
  change (d:R) = s.val at eq
  change a * algebraMap R _ s.val = algebraMap R _ z at he
  rw [← eq,map_natCast,mul_comm] at he
  refine ⟨d,mem_nonZeroDivisors_iff_ne_zero.mp hd,?_⟩
  rintro _ ⟨k,rfl⟩
  refine ⟨k*z,?_⟩
  rw [Nat.cast_mul,mul_comm (d : RatChart R),mul_assoc,he,map_mul,map_natCast]

theorem clearAtlas {I : Type} [Fintype I] {R : I → Type} [∀ i, CommRing (R i)]
    (a : ∀ i, RatChart (R i)) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ i, ∃ z : R i, (d : RatChart (R i))*a i = algebraMap (R i) _ z := by
  choose d hd h using fun i => clearOne (a i)
  exact ⟨∏ i, d i,Finset.prod_ne_zero_iff.mpr (fun i _ => hd i),
    fun i => h i _ (Finset.dvd_prod_of_mem d (Finset.mem_univ i))⟩

theorem sectionScale {N : X.Modules} (c : StalkCoordinates N)
    (s : Γ(N,⊤)) (n : ℕ) (p : Pt π ground) :
    sectionAt c (n • s) p = n * sectionAt c s p := by
  unfold sectionAt OAI.NumberTheory.Vojta.value germ
  simp only [map_nsmul, nsmul_eq_mul]
  exact (map_mul (Scheme.stalkClosedPointTo p.val).hom _ _).trans
    (congrArg (· * _) (map_natCast (Scheme.stalkClosedPointTo p.val).hom n))

def chartMap {Y : Scheme.{0}} {w : Primes ground} {U : Y.Opens}
    (y : sp (Ov w) ⟶ Y) (h : supp y ∈ U) : Γ(Y,U) →+* Ov w :=
  (Scheme.stalkClosedPointTo y).hom.comp (Y.presheaf.germ U (supp y) h).hom

theorem invertNat {R F : Type} [CommRing R] [Field F] [CharZero F]
    (φ : R →+* F) (s : positive R) : IsUnit (φ s.val) := by
  obtain ⟨n,hn,he⟩ := Submonoid.mem_map.mp s.property
  change (n:R) = s.val at he
  rw [← he,map_natCast]
  exact IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn))

local instance completions (w : Primes ground) : CharZero (Kv w) :=
  ⟨fun a b h => by
    apply Nat.cast_injective (R := ground)
    apply (algebraMap ground (Kv w)).injective
    rwa [map_natCast,map_natCast]⟩

def genericMap {Y : Scheme.{0}} {w : Primes ground} {U : Y.Opens}
    (y : sp (Ov w) ⟶ Y) (h : supp y ∈ U) : RatChart Γ(Y,U) →+* Kv w :=
  IsLocalization.lift (invertNat ((Ov w).subtype.comp (chartMap y h)))

/-- Local coefficients on the generic fibre in actual powers of the restricted frames. -/
structure Expansion (T : Atlas m b) {j : ℕ} (B : PowerBasis b j) where
  coord : Γ(tensorPow L j,⊤) → ∀ i, RatChart Γ(m.Y,T.U i)
  formula : ∀ (s : Γ(tensorPow L j,⊤)) (p : Pt π ground) (w : Primes ground)
    y, Extends m p w y → ∀ i (hi : supp y ∈ T.U i), ∃ hx,
    algebraMap ground (Kv w) (sectionAt B.β s p) =
      genericMap y hi (coord s i) * algebraMap ground (Kv w)
        (OAI.NumberTheory.Vojta.value B.β (powerSec L (restrictSection m (T.s i)) j) p.val hx)

theorem Expansion.integral {T : Atlas m b} {j : ℕ} {B : PowerBasis b j}
    (E : Expansion T B) (s : Γ(tensorPow L j,⊤)) (n : ℕ)
    (hc : ∀ i, ∃ z : Γ(m.Y,T.U i), (n : RatChart Γ(m.Y,T.U i))*E.coord s i =
      algebraMap Γ(m.Y,T.U i) _ z) (p : Pt π ground) (w : Primes ground) (e : ground)
    (he : Frame m b p w e) :
    algebraMap ground (Kv w) (sectionAt B.β (n • s) p / e ^ j) ∈ Ov w := by
  obtain ⟨y,hy,_⟩ := liftPoint m p w
  obtain ⟨i,hi⟩ := T.cover (supp y)
  obtain ⟨hx,eq⟩ := E.formula s p w y hy i hi
  rw [B.eval _ p] at eq
  let a := OAI.NumberTheory.Vojta.value b (restrictSection m (T.s i)) p.val hx
  have ha : Frame m b p w a := ⟨y,hy,_,hi,T.s i,T.gen i,hx,rfl⟩
  obtain ⟨u,hu⟩ := T.transition he ha
  obtain ⟨z,hz⟩ := hc i
  have ec := congrArg (genericMap y hi) hz
  rw [map_mul,map_natCast] at ec
  have ev : genericMap y hi (algebraMap Γ(m.Y,T.U i) _ z) = ((chartMap y hi z : Ov w) : Kv w) :=
    IsLocalization.lift_eq (invertNat ((Ov w).subtype.comp (chartMap y hi))) z
  rw [ev] at ec
  have hn := (map_ne_zero_iff (algebraMap ground (Kv w))
    (algebraMap ground (Kv w)).injective).mpr (T.nonzero he)
  rw [map_div₀,sectionScale,map_mul,map_natCast,eq,map_pow,map_pow,hu,mul_pow,← mul_assoc,ec,
    mul_comm ((algebraMap ground (Kv w)) e ^ j),← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  exact mul_mem (chartMap y hi z).property (pow_mem u.val.property _)

theorem Expansion.both {T : Atlas m b} {j : ℕ} {B : PowerBasis b j}
    (E : Expansion T B) (s t : Γ(tensorPow L j,⊤)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ a ∈ ({s,t} : Set _), ∀ p : Pt π ground, ∀ w e, Frame m b p w e →
      algebraMap ground (Kv w) (sectionAt B.β (n • a) p / e ^ j) ∈ Ov w := by
  let R := fun q : Bool × T.I => (Γ(m.Y,T.U q.2) : Type)
  let c := fun q : Bool × T.I => E.coord (if q.1 then s else t) q.2
  obtain ⟨n,hn,h⟩ := clearAtlas (R := R) c
  refine ⟨n,hn,?_⟩
  rintro a (rfl|ha)
  · exact E.integral a n (fun i => h (true,i))
  · obtain rfl := Set.mem_singleton_iff.mp ha
    exact E.integral a n (fun i => h (false,i))

structure Patch (π : X ⟶ sp ℚ) (L : X.Modules) where
  U : X.Opens
  s : Γ(L,U)
  frame : ∀ x hx, Generates L s x hx
  R : Type
  ring : CommRing R
  i : sp R ⟶ X
  op : IsOpenImmersion i
  inside : ∀ y, i y ∈ U
  σ : sp ℂ ⟶ sp ℚ
  K : Set (R →+* ℂ)
  compact : letI : TopologicalSpace (R →+* ℂ) :=
              .induced (fun p => (p : R → ℂ)) inferInstance
            IsCompact K
  base : ∀ q ∈ K, (spMap q ≫ i) ≫ π = σ

attribute [local instance] Patch.ring Patch.op

def Patch.Contains (P : Patch π L) (p : Pt π ground) (v : InfinitePlace ground) :=
  ∃ q ∈ P.K, spMap v.embedding ≫ p.val = spMap q ≫ P.i

def Patch.Regular (P : Patch π L) {j : ℕ} (B : PowerBasis b j) (t : Γ(tensorPow L j,⊤)) :=
  ∃ a : P.R, ∀ (p : Pt π ground) (v : InfinitePlace ground) (q : P.R →+* ℂ), q ∈ P.K →
    spMap v.embedding ≫ p.val = spMap q ≫ P.i →
    v.embedding (sectionAt B.β t p) =
      q a * OAI.NumberTheory.Vojta.value B.β (powerSec L P.s j) (spMap q ≫ P.i) (P.inside _)

theorem Patch.bound (H : Hermitian π b) (P : Patch π L) {j : ℕ} {B : PowerBasis b j}
    {t : Γ(tensorPow L j,⊤)} (ht : P.Regular B t) :
    ∃ C : ℝ, ∀ (p : Pt π ground) (v : InfinitePlace ground), P.Contains p v →
      H.scale (spMap v.embedding ≫ p.val) ^ j * ‖v.embedding (sectionAt B.β t p)‖ ≤ C := by
  obtain ⟨a,ha⟩ := ht
  let _ : TopologicalSpace (P.R →+* ℂ) := .induced (fun p => (p : P.R → ℂ)) inferInstance
  let u (q : P.R →+* ℂ) := OAI.NumberTheory.Vojta.value b P.s (spMap q ≫ P.i) (P.inside _)
  let normFrame (q : P.R →+* ℂ) := H.scale (spMap q ≫ P.i) * ‖u q‖
  have hc : ContinuousOn normFrame P.K :=
    (H.continuous P.U P.s P.frame P.R P.i P.inside P.σ).mono P.base
  have he : Continuous (fun q : P.R →+* ℂ => q a) :=
    (continuous_apply a).comp (continuous_induced_dom (f := fun q : P.R →+* ℂ => (q : P.R → ℂ)))
  obtain ⟨C,hC⟩ := P.compact.bddAbove_image ((hc.pow j).mul he.norm.continuousOn)
  refine ⟨C,?_⟩
  rintro p v ⟨q,hq,eq⟩
  have hv : OAI.NumberTheory.Vojta.value B.β (powerSec L P.s j)
      (spMap q ≫ P.i) (P.inside _) = (u q)^j := by
    exact (congrArg (Scheme.stalkClosedPointTo (spMap q ≫ P.i)).hom
      (B.pure P.U P.s _ (P.inside _))).trans
        (map_pow (Scheme.stalkClosedPointTo (spMap q ≫ P.i)).hom _ _)
  rw [ha p v q hq eq,eq,hv,norm_mul,norm_pow,mul_comm ‖q a‖,← mul_assoc,← mul_pow]
  exact hC ⟨q,hq,rfl⟩

structure Archimedean (π : X ⟶ sp ℚ) (L : X.Modules) where
  I : Type
  fin : Fintype I
  P : I → Patch π L
  cover : ∀ p v, ∃ i, (P i).Contains p v

attribute [local instance] Archimedean.fin

theorem Archimedean.bound (H : Hermitian π b) (A : Archimedean π L) {j : ℕ}
    {B : PowerBasis b j} {t : Γ(tensorPow L j,⊤)} (ht : ∀ i, (A.P i).Regular B t) :
    ∃ C : ℝ, ∀ (p : Pt π ground) (v : InfinitePlace ground),
      H.scale (spMap v.embedding ≫ p.val) ^ j * ‖v.embedding (sectionAt B.β t p)‖ ≤ C := by
  choose C hc using fun i => (A.P i).bound H (ht i)
  obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
  refine ⟨M,fun p v => ?_⟩
  obtain ⟨i,hi⟩ := A.cover p v
  exact (hc i p v hi).trans (hM (Set.mem_range_self _))

/-- Three explicit adjoints suffice. No growth or finite generation hypothesis. -/
def Triangle (A : Adjoint π L f r) :=
  ∃ m : ℕ, 0 < m ∧ ∃ Q : BinaryPolynomial, Q ≠ 0 ∧ Q ∈ A.W m ∧
    ∀ i, Q * MvPolynomial.X i ∈ A.W m

theorem Adjoint.multiply (A : Adjoint π L f r) {j k : ℕ} {P Q : BinaryPolynomial}
    (hp : P ∈ A.W j) (hq : Q ∈ A.W k) : P*Q ∈ A.W (j+k) := by
  apply (A.regular _ _).mpr
  intro i
  rw [map_mul,pow_add,mul_mul_mul_comm]
  exact mul_mem ((A.regular _ _).mp hp i) ((A.regular _ _).mp hq i)

theorem Adjoint.raise (A : Adjoint π L f r) {j : ℕ} {P : BinaryPolynomial}
    (hp : P ∈ A.W j) (a : ℕ) : P^a ∈ A.W (j*a) := by
  apply (A.regular _ _).mpr
  intro i
  rw [map_pow,pow_mul,← mul_pow]
  exact pow_mem ((A.regular _ _).mp hp i) _

theorem Adjoint.block (A : Adjoint π L f r) {m : ℕ} {Q : BinaryPolynomial}
    (hq : Q ∈ A.W m) (hx : ∀ i, Q * MvPolynomial.X i ∈ A.W m)
    (n : ℕ) {P : BinaryPolynomial} (hp : P ∈ Box n) :
    Q^(2*n) * P ∈ A.W (m*(2*n)) := by
  have h := (MvPolynomial.mem_restrictDegree _ P n).mp hp
  rw [MvPolynomial.as_sum P,Finset.mul_sum]
  apply Submodule.sum_mem
  intro u hu
  let k := 2*n - (u 0 + u 1)
  have ek : u 0 + u 1 + k = 2*n := by
    dsimp [k]
    have := h u hu 0
    have := h u hu 1
    omega
  have hr := A.multiply (A.multiply (A.raise (hx 0) (u 0)) (A.raise (hx 1) (u 1))) (A.raise hq k)
  rw [← mul_add,← mul_add,ek,mul_pow,mul_pow] at hr
  have hs := (A.W _).smul_mem (P.coeff u) hr
  rw [MvPolynomial.smul_eq_C_mul] at hs
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,
    ← ek,pow_add,pow_add]
  rw [← ek] at hs
  convert hs using 1
  ring

theorem Adjoint.big (A : Adjoint π L f r) (test : Triangle A) : Big π L := by
  obtain ⟨m,hm,Q,hne,hq,hx⟩ := test
  refine ⟨2,by simpa using A.dim,(m*2)^2,frequently_atTop.mpr ?_⟩
  intro n
  let F := (LinearMap.mulLeft ℚ (Q^(2*n))).comp (Box n).subtype
  let T := F.codRestrict (A.W (m*(2*n))) (fun P => A.block hq hx n P.property)
  have hi : Function.Injective T := by
    intro P P' e
    exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ hne)
      (show Q^(2*n) * P.val = Q^(2*n) * P'.val from congrArg Subtype.val e))
  let _ := boxFinite (A.D*(m*(2*n)))
  let _ := Module.Finite.of_injective (Submodule.inclusion (A.limit (m*(2*n))))
    (Submodule.inclusion_injective _)
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [boxRank] at h
  refine ⟨m*(2*n),by exact le_trans (by omega : n ≤ 2*n) (Nat.le_mul_of_pos_left _ hm),?_⟩
  rw [A.rank,← mul_assoc,mul_pow]
  rw [← mul_assoc] at h
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans h)

structure Realization (A : Adjoint π L f r) (ι : sp BinaryPolynomial ⟶ X)
    (T : Atlas m b) (P : Archimedean π L) (j : ℕ) where
  B : PowerBasis b j
  finite : Expansion T B
  regular : ∀ t i, (P.P i).Regular B t
  plane : ∀ (p : Pt π ground) (q : BinaryPolynomial →+* ground), p.val = spMap q ≫ ι →
    ∃ c : ground, c ≠ 0 ∧ ∀ Q : A.W j,
      sectionAt B.β (A.extend j Q) p = c^j * q Q.val

theorem fixedZeros {A : Adjoint π L f r} {T : Atlas m b} {P : Archimedean π L} {j : ℕ}
    (R : Realization A ι T P j) [IsOpenImmersion ι] (Q : A.W j) (hQ : Q.val ≠ 0)
    (n : ℕ) (hn : n ≠ 0) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ p : Pt π ground,
      sectionAt R.B.β (n • A.extend j Q) p = 0 → supp (geometric p).val ∈ Z := by
  let U := (PrimeSpectrum.basicOpen Q.val : Set (PrimeSpectrum BinaryPolynomial))
  refine ⟨(ι '' U)ᶜ,(ι.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen Q.val).isOpen).isClosed_compl,?_,?_⟩
  · have h : (⊥ : PrimeSpectrum BinaryPolynomial) ∈ U :=
      (PrimeSpectrum.mem_basicOpen _ _).mpr (by rw [PrimeSpectrum.asIdeal_bot,Ideal.mem_bot]; exact hQ)
    intro e
    exact (show ι (⊥ : PrimeSpectrum BinaryPolynomial) ∈ (ι '' U)ᶜ by rw [e]; trivial) ⟨_,h,rfl⟩
  intro p hp
  rintro ⟨x,hx,he⟩
  let o := IsLocalRing.closedPoint (AlgebraicClosure ℚ)
  let a := spMap ground.val.toRingHom o
  have hy : Set.range p.val ⊆ Set.range ι := by
    rintro _ ⟨z,rfl⟩
    rw [show z = a from Subsingleton.elim (α := PrimeSpectrum ground) _ _]
    exact ⟨x,he⟩
  obtain ⟨q,hq⟩ := Spec.map_surjective (IsOpenImmersion.lift ι p.val hy)
  have eq : p.val = spMap q.hom ≫ ι := by
    rw [← IsOpenImmersion.lift_fac ι p.val hy,← hq]
    rfl
  obtain ⟨c,hc,hval⟩ := R.plane p q.hom eq
  rw [sectionScale,hval] at hp
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (Nat.cast_ne_zero.mpr hn))).resolve_left
    (pow_ne_zero j hc)
  have heq : x = spMap q.hom a := by
    apply ι.isOpenEmbedding.injective
    change ι x = (spMap q.hom ≫ ι) a
    rw [← eq]
    exact he
  apply (PrimeSpectrum.mem_basicOpen _ _).mp hx
  rw [heq]
  change q.hom Q.val ∈ (show PrimeSpectrum ground from a).asIdeal
  rw [hz]
  exact Ideal.zero_mem _

/-- The second section is cleared too, although the consumer only asks for the first. -/
theorem makeSections {A : Adjoint π L f r} {T : Atlas m b} {P : Archimedean π L}
    (H : Hermitian π b) [IsOpenImmersion ι] (hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial))
    (big : Big π L) (hg : f - r ≠ 0) (data : ∀ j : ℕ, 0 < j → Nonempty (Realization A ι T P j)) :
    ∃ j : ℕ, 0 < j ∧ ∃ S : Sections m b H ι hι f j,
      (∃ B : PowerBasis b j, S.β = B.β) ∧
      ∀ p : Pt π ground, ∀ w e, Frame m b p w e →
        algebraMap ground (Kv w) (sectionAt S.β S.s₁ p / e ^ j) ∈ Ov w := by
  obtain ⟨j,hj,Q,hq,h₀,h₁⟩ := A.pair big hg
  obtain ⟨R⟩ := data j hj
  let s := A.extend j ⟨Q,h₀⟩
  let t := A.extend j ⟨f*Q,h₁⟩
  obtain ⟨n,hn,hi⟩ := R.finite.both s t
  obtain ⟨Z,hc,hp,hz⟩ := fixedZeros R ⟨Q,h₀⟩ hq n hn
  obtain ⟨K,hK⟩ := P.bound H (R.regular (n • s))
  obtain ⟨J,hJ⟩ := P.bound H (R.regular (n • t))
  have ratio (z : Plane) : sectionAt R.B.β (n • t) (point ι hι z) =
      sectionAt R.B.β (n • s) (point ι hι z) * algebraMap ℚ ground (evalZ z f) := by
    obtain ⟨c,_,hc'⟩ := R.plane (point ι hι z) ((algebraMap ℚ ground).comp (evalZ z)) rfl
    unfold s t
    rw [sectionScale,sectionScale,hc',hc']
    simp only [RingHom.comp_apply,map_mul]
    ring
  have bound : ∀ p : Pt π ground, ∀ v : InfinitePlace ground, ∀ a ∈ ({n • s,n • t} : Set _),
      H.scale (spMap v.embedding ≫ p.val) ^ j * ‖v.embedding (sectionAt R.B.β a p)‖ ≤
        max 1 (max K J) := by
    intro p v a ha
    rcases Set.mem_insert_iff.mp ha with h|h
    · rw [h]
      exact (hK p v).trans (le_max_left _ _ |>.trans (le_max_right _ _))
    · rw [Set.mem_singleton_iff.mp h]
      exact (hJ p v).trans (le_max_right _ _ |>.trans (le_max_right _ _))
  exact ⟨j,hj,⟨R.B.β,n • s,n • t,Z,hc,hp,hz,ratio,T.frames,hi s (by simp),_,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),bound⟩,⟨R.B,rfl⟩,hi t (by simp)⟩

abbrev OpenPlane (B : ℕ) := Localization.Away (B : ZPlane)

theorem rationalUnit {B : ℕ} (hB : B ≠ 0) : IsUnit (toQ B) := by
  rw [map_natCast,← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ℚ)) B]
  exact (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hB)).map _

def genericPlane {B : ℕ} (hB : B ≠ 0) : OpenPlane B →+* BinaryPolynomial :=
  IsLocalization.Away.lift _ (rationalUnit hB)

structure Base where
  X : Scheme.{0}
  π : X ⟶ sp ℚ
  smooth : Smooth π
  proper : IsProper π
  integral : IsIntegral X
  ι : sp BinaryPolynomial ⟶ X
  openPlane : IsOpenImmersion ι
  baseEq : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial)
  dense : DenseRange ι
  M : CountingModel π
  B : ℕ
  pos : B ≠ 0
  u : sp (OpenPlane B) ⟶ M.Y
  op : IsOpenImmersion u
  square : spMap (genericPlane pos) ≫ u = ι ≫ M.j
  inside : ∀ x, M.j x ∈ Set.range u → x ∈ Set.range ι

structure Fibre (G : Base) (f : BinaryPolynomial) (r : ℕ) where
  Δ : G.X.IdealSheafData
  nc : HasNormalCrossings Δ
  line : IsLine (logCanonicalBundle G.π Δ)
  trace : ∀ q : PrimeSpectrum BinaryPolynomial, G.ι q ∈ Δ.support → f - r ∈ q.asIdeal
  A : Adjoint G.π (logCanonicalBundle G.π Δ) f r
  growth : Big G.π (logCanonicalBundle G.π Δ) ∨ Triangle A
  m : Model G.π (logCanonicalBundle G.π Δ)
  b : StalkCoordinates (logCanonicalBundle G.π Δ)
  H : Hermitian G.π b
  T : Atlas m b
  P : Archimedean G.π (logCanonicalBundle G.π Δ)
  data : ∀ j : ℕ, 0 < j → Nonempty (Realization A G.ι T P j)

def Fibre.chart {G : Base} (F : Fibre G f r) : Seat57.Chart G.M G.ι F.Δ.support f r (OpenPlane G.B) :=
  ⟨G.u,G.op,genericPlane G.pos,IsLocalization.Away.lift_eq _ (rationalUnit G.pos),
    G.square,G.inside,F.trace⟩

theorem common {G : Base} (F : Fibre G f r) (hg : f - r ≠ 0) :
    ∃ (H₀ : BinaryPolynomial) (j : ℕ), H₀ ≠ 0 ∧ 0 < j ∧ BigData f H₀ r j := by
  let _ := G.openPlane
  let _ := G.smooth
  let _ := G.proper
  let _ := G.integral
  have big := F.growth.elim id F.A.big
  obtain ⟨j,hj,S,_⟩ := makeSections F.H G.baseEq big hg F.data
  obtain ⟨H₀,h₀,h⟩ := bigBranch G.pos hj G.dense F.nc F.line big F.chart S
  exact ⟨H₀,j,h₀,h⟩

/-- Finite exclusions can be combined before specializing either power. -/
theorem chooseShift {G : Base} (bad : Fin 3 → Set ℕ) (finite : ∀ i, (bad i).Finite)
    (good : ∀ r : ℕ, (∀ i, r ∉ bad i) → Nonempty (Fibre G f r)) :
    ∃ r : ℕ, (∀ i, r ∉ bad i) ∧ f - r ≠ 0 ∧ Nonempty (Fibre G f r) := by
  have one : {r : ℕ | f = (r : BinaryPolynomial)}.Finite :=
    Set.Subsingleton.finite (fun _ ha _ hb => Nat.cast_injective (ha.symm.trans hb))
  obtain ⟨r,hr⟩ := (one.union (Set.finite_iUnion finite)).exists_notMem
  have h (i) : r ∉ bad i := fun hi => hr (Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩))
  exact ⟨r,h,sub_ne_zero.mpr (fun he => hr (Or.inl he)),good _ h⟩

def Construction : Prop :=
  ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, Row27.value (liftRat f) z = (a:ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (Row27.value (liftRat f)) → ArcPair s t (liftRat f) →
    ∃ (G : Base) (r : ℕ), Nonempty (Fibre G f r)

theorem surface (build : Construction) : SurfaceInput := by
  intro s t f hst hd hi hu hs hp
  obtain ⟨G,r,⟨F⟩⟩ := build s t f hst hd hi hu hs hp
  have hg : f - r ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he,← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ℚ)) r,
      MvPolynomial.totalDegree_C] at hd
    omega
  obtain ⟨H₀,j,h⟩ := common F hg
  exact ⟨H₀,r,j,h⟩

theorem covers (build : Construction) : CoverArithmetic :=
  Seat56.directCover (surface build) Split55.resolvePlane

theorem assembled (tv : TVSpec) (build : Construction) (cnt : RemainingCounts) :
    PolynomialValues.Statement :=
  Seat56.directStatement tv (surface build) Split55.resolvePlane cnt

end Seat58
end
