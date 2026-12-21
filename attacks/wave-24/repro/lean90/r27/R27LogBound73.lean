import R27LogBound73Freeze
import R27Marked71

/-! A logarithmic vector field on the selected connected leaf. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 R27Connected71 Polynomial IntermediateField IsLocalRing
open R27Step66 (Symbol Lattice tangent)
open R27Smooth62 (pencil Reached)
open R27Terminal63 (target)
open EndCharts64 (atField atField_inj)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] Extension.op Extension.sep Seat58.Base.openPlane
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500
namespace R27LogBound73
local notation "F" => R27Pencil59.K
variable {f : R} {U : Blowup60.Tower f}

section Derivatives
variable (J : Symbol F)

theorem pairBasis {t w : F} (tr : Transcendental ℚ t) (tw : Transcendental ℚ⟮t⟯ w) :
    IsTranscendenceBasis ℚ ![t,w] :=
  (R27Trace70.independentPair tr tw).isTranscendenceBasis_of_trdeg_le
    (Origin62.Integral.trdeg.trans_lt (by simp)) (by simpa using Origin62.Integral.trdeg)

theorem onBase (t : F) (a : F) (ha : a ∈ ℚ⟮t⟯) : J.j a t = 0 := by
  let g := tangent (RingHom.id F) (fun x => J.j x t) (fun x y => J.add x y t)
    (fun x y => J.mul x y t)
  let l := TrivSqZeroExt.inlHom F F
  have equal : g a = l a := by
    induction ha using IntermediateField.adjoin_induction with
    | mem x h => obtain rfl := Set.mem_singleton_iff.mp h; exact TrivSqZeroExt.ext rfl (J.alt _)
    | algebraMap x => exact DFunLike.congr_fun (RingHom.ext_rat (g.comp (algebraMap ℚ F))
        (l.comp (algebraMap ℚ F))) x
    | add x y _ _ xh yh => rw [map_add,map_add,xh,yh]
    | mul x y _ _ xh yh => rw [map_mul,map_mul,xh,yh]
    | inv x _ xh =>
      by_cases h : x = 0
      · rw [h,inv_zero,map_zero,map_zero]
      exact left_inv_eq_right_inv (by rw [← map_mul,inv_mul_cancel₀ h,map_one] : g x⁻¹ * g x = 1)
        (by rw [xh,← map_mul,mul_inv_cancel₀ h,map_one])
  exact congrArg TrivSqZeroExt.snd equal

/-- A derivation killing a transcendence basis vanishes by separability. -/
theorem determined {t w : F} (tb : IsTranscendenceBasis ℚ ![t,w])
    (v : F) (ht : J.j t v = 0) (hw : J.j w v = 0) (b : F) : J.j b v = 0 := by
  let E := IntermediateField.adjoin ℚ (Set.range ![t,w])
  let g := tangent (RingHom.id F) (fun x => J.j x v) (fun x y => J.add x y v)
    (fun x y => J.mul x y v)
  let l := TrivSqZeroExt.inlHom F F
  have agree (a : F) (ha : a ∈ E) : g a = l a := by
    induction ha using IntermediateField.adjoin_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      fin_cases i
      · exact TrivSqZeroExt.ext rfl ht
      exact TrivSqZeroExt.ext rfl hw
    | algebraMap x => exact DFunLike.congr_fun (RingHom.ext_rat (g.comp (algebraMap ℚ F))
        (l.comp (algebraMap ℚ F))) x
    | add x y _ _ xh yh => rw [map_add,map_add,xh,yh]
    | mul x y _ _ xh yh => rw [map_mul,map_mul,xh,yh]
    | inv x _ xh =>
      by_cases h : x = 0
      · rw [h,inv_zero,map_zero,map_zero]
      exact left_inv_eq_right_inv (by rw [← map_mul,inv_mul_cancel₀ h,map_one] : g x⁻¹ * g x = 1)
        (by rw [xh,← map_mul,mul_inv_cancel₀ h,map_one])
  let g' : F →ₐ[E] DualNumber F := { g with commutes' := fun a => agree a a.property }
  let l' : F →ₐ[E] DualNumber F := { l with commutes' := fun _ => rfl }
  let π := (TrivSqZeroExt.fstHom F F F).toRingHom
  have nil : IsNilpotent (RingHom.ker π) := ⟨2,TrivSqZeroExt.kerIdeal_sq F F⟩
  have : Algebra.IsAlgebraic E F := tb.isAlgebraic_field
  have := Algebra.FormallyEtale.of_isSeparable E F
  have eq : g' = l' := by
    apply Algebra.FormallyUnramified.ext _ nil
    intro a
    apply Ideal.Quotient.eq.mpr
    change π (g' a - l' a) = 0
    rw [map_sub,sub_eq_zero]
    rfl
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (congrArg AlgHom.toRingHom eq) b)

theorem jacNe {t w : F} (tr : Transcendental ℚ t) (tw : Transcendental ℚ⟮t⟯ w)
    (prim : J.j (inc (MvPolynomial.X 0)) (inc (MvPolynomial.X 1)) ≠ 0) : J.j w t ≠ 0 := by
  intro bad
  have tb := pairBasis tr tw
  have a := determined J tb t (J.alt _) bad
  have b := determined J tb w (by rw [J.skew,bad,neg_zero]) (J.alt _)
  apply prim
  exact determined J tb _ (by rw [J.skew,a,neg_zero]) (by rw [J.skew,b,neg_zero]) _
end Derivatives

section Leaf
variable (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    (d : Connected.Data p (pencil target z))
local notation "P" => pencil target z
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "r" => pullback.snd d.map (eta (P))
local notation "ι" => Connected.embed d.t d.tr

def loc (x : L) : O (l x) ≃+* O x := by
  have := (projected (P) d.map).1
  have := (projected (P) d.map).2
  let h := ((l).stalkMap x).hom
  let _ := h.toAlgebra
  have : Module.Flat (O (l x)) (O x) := Flat.stalkMap l x
  have : IsLocalHom (algebraMap (O (l x)) (O x)) :=
    inferInstanceAs (IsLocalHom ((l).stalkMap x).hom)
  have : Module.FaithfullyFlat (O (l x)) (O x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact RingEquiv.ofBijective h
    ⟨RingHom.FaithfullyFlat.injective (f := h) this,SurjectiveOnStalks.stalkMap_surjective l x⟩

abbrev k (x : L) : T →+* O x :=
  ((R27Smooth62.baseIso T (r x)).hom ≫ (r).stalkMap x).hom

def i (x : L) : O x →+* F := (atField z.y (l x)).comp (loc z d x).symm.toRingHom

theorem inj (x : L) : Function.Injective (i z d x) :=
  (atField_inj z.y _).comp (loc z d x).symm.injective

theorem image (x : L) (a : O (l x)) : i z d x (loc z d x a) = atField z.y _ a :=
  congrArg (atField z.y _) ((loc z d x).symm_apply_apply a)

theorem residueMap (x : L) : (residue (O x)).comp (k z d x) = res d x := by
  have e : (R27Smooth62.baseIso T (r x)).hom ≫ (r).stalkMap x ≫ (L).residue x =
      Spec.preimage ((L).fromSpecResidueField x ≫ r) := by
    apply Spec.map_injective
    rw [Spec.map_preimage,Spec.map_comp,Spec.map_comp,R27Smooth62.baseSpec,Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.fromSpecResidueField,Category.assoc]
  exact congrArg CommRingCat.Hom.hom e

theorem scalars (x : L) : (i z d x).comp (k z d x) = ι := by
  have a : spMap (k z d x) = (L).fromSpecStalk x ≫ r := by
    unfold k
    change Spec.map (_ ≫ _) = _
    rw [Spec.map_comp,R27Smooth62.baseSpec,Scheme.SpecMap_stalkMap_fromSpecStalk]
  have b : spMap (i z d x) ≫ (L).fromSpecStalk x ≫ l = spMap inc ≫ z.fixed.G.base.ι := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc]
    erw [Chart.specComp,show (i z d x).comp ((l).stalkMap x).hom = atField z.y (l x) from
      RingHom.ext (image z d x),R27Marks69.genericMap]
    rfl
  have e : spMap ((i z d x).comp (k z d x)) ≫ eta (P) = spMap (ι) ≫ eta (P) := by
    rw [← Chart.specComp,a,Category.assoc,Category.assoc,← pullback.condition,
      ← Category.assoc _ (l),← Category.assoc,b]
    erw [Category.assoc,d.generic]
    rw [R27Transverse67.eta,← Category.assoc,Chart.specComp,
      show (ι).comp rationalInc = (aeval (R := ℚ) d.t).toRingHom from RingHom.ext
        (Connected.embedEq d.t d.tr)]
  apply IsLocalization.ringHom_ext ℚ[X]⁰
  rw [R27Transverse67.eta,← Category.assoc,← Category.assoc,Chart.specComp,Chart.specComp] at e
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).mp e))

theorem frac (x : L) (a : F) : ∃ b c, i z d x c ≠ 0 ∧ a * i z d x c = i z d x b := by
  have := (atField_inj z.y (l x)).isDomain (atField z.y (l x))
  obtain ⟨u,v,hv,e⟩ := IsFractionRing.div_surjective (O (l x))
    (show FF z.fixed from (EndCharts64.rho z.y).symm a)
  have eq := congrArg (EndCharts64.rho z.y) e
  erw [map_div₀,RingEquiv.apply_symm_apply] at eq
  have ne := (map_ne_zero_iff _ (atField_inj z.y (l x))).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hv)
  refine ⟨loc z d x u,loc z d x v,by rw [image]; exact ne,?_⟩
  rw [image,image]
  exact (eq_div_iff ne).mp eq.symm

def Hor (x : L) : Prop := ringKrullDim (O (l x)) = 1

theorem other (x : L) (h : ¬Hor z d x) (a : F) : a ∈ (i z d x).range := by
  have ne : ¬closure ({l x} : Set z.fixed.G.X) ⊆ {l x} := fun le =>
    aboveGeneric (P) d.map x ((le.antisymm subset_closure) ▸ isClosed_closure)
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp ne
  have sp := specializes_iff_mem_closure.mpr hy
  have lt : y < l x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) fun le =>
    ny ((Scheme.le_iff_specializes.mp le).antisymm sp).eq
  have up : Order.coheight (l x) ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans (upper (Y := z.fixed) y))
  have zero : Order.coheight (l x) = 0 := by
    by_contra nz
    exact h ((ringKrullDim_stalk_eq_coheight _).trans (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (up.antisymm (Order.one_le_iff_ne_zero.mpr nz))))
  have e : l x = genericPoint z.fixed.G.X :=
    ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp zero)
      (Scheme.le_iff_specializes.mpr (genericPoint_specializes (l x))))).antisymm
        (genericPoint_specializes _)).eq
  suffices t : a ∈ (atField z.y (l x)).range by
    obtain ⟨b,hb⟩ := t
    exact ⟨loc z d x b,(image z d x b).trans hb⟩
  rw [e]
  exact ⟨(EndCharts64.rho z.y).symm a,(R27Step66.atGeneric z.y _).trans
    ((EndCharts64.rho z.y).apply_symm_apply a)⟩

theorem constant (full : ∀ a : F, IsAlgebraic ℚ⟮p.q⟯ a ↔ a ∈ ℚ⟮d.t⟯)
    (a : F) (reg : ∀ x, a ∈ (i z d x).range) : ∃ c : T, ι c = a := by
  let _ := (ι).toAlgebra
  apply fieldClosed p d.t d.tr full a
  apply _root_.IsIntegral.isAlgebraic
  apply (R27Trace70.valuativeIntegral a).mpr
  intro V base
  obtain ⟨x,hx⟩ := Division.centred z d V base
  obtain ⟨b,rfl⟩ := reg x
  exact hx ((loc z d x).symm b)

theorem domain (x : L) : IsDomain (O x) := (inj z d x).isDomain (i z d x)

theorem dvrAt (x : L) (hx : Hor z d x) : letI := domain z d x; IsDiscreteValuationRing (O x) := by
  have := domain z d x
  have := Extension.regularSurface z.fixed (l x)
  have := IsRegularLocalRing.of_ringEquiv (loc z d x)
  exact dvr ((ringKrullDim_eq_of_ringEquiv (loc z d x)).symm.trans hx)

end Leaf

section Local
variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

theorem uniform : ∃ π : A, maximalIdeal A = Ideal.span {π} ∧ π ≠ 0 := by
  obtain ⟨π,h⟩ := (Submodule.isPrincipal_iff _).mp
    (IsPrincipalIdealRing.principal (maximalIdeal A))
  exact ⟨π,h,fun e => IsDiscreteValuationRing.not_isField A
    (isField_iff_maximalIdeal_eq.mpr (h.trans (Ideal.span_singleton_eq_bot.mpr e)))⟩

variable (j : A →+* F) (hj : Function.Injective j)
  (fr : ∀ a : F, ∃ b c, j c ≠ 0 ∧ a * j c = j b)

include fr in
theorem clearPole (π : A) (gen : maximalIdeal A = Ideal.span {π}) (a : F) :
    ∃ n : ℕ, a * j π ^ n ∈ j.range := by
  obtain ⟨b,c,nc,h⟩ := fr a
  obtain ⟨n,u,hu,e⟩ := Successor63.pure gen (show c ≠ 0 from fun eq => nc (by rw [eq,map_zero]))
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  rw [e,map_mul,map_pow,← mul_assoc] at h
  refine ⟨n,b*v,?_⟩
  rw [map_mul,← h,mul_assoc,← map_mul,hv,map_one,mul_one]

include hj fr in
theorem either (a : F) : a ∈ j.range ∨ a⁻¹ ∈ j.range := by
  obtain ⟨b,c,nc,h⟩ := fr a
  have nz : c ≠ 0 := fun z => nc (z.symm ▸ map_zero j)
  have D : IsDiscreteValuationRing A := inferInstance
  have : ValuationRing A := ((IsDiscreteValuationRing.TFAE A (IsDiscreteValuationRing.not_isField A)).out 1 2).mp D
  obtain ⟨w,he|he⟩ := ValuationRing.cond b c
  · right
    have hw := he.symm
    have ne : a ≠ 0 := fun z => nz (by rw [hw,show b = 0 from hj (by rw [← h,z,zero_mul,map_zero]),zero_mul])
    exact ⟨w,mul_left_cancel₀ ne (mul_right_cancel₀ nc (by
      rw [mul_inv_cancel₀ ne,one_mul,mul_right_comm,h,← map_mul,← hw]))⟩
  left
  have hw := he.symm
  exact ⟨w,mul_right_cancel₀ nc (by rw [h,hw,map_mul,mul_comm])⟩

variable {J : Symbol F} {v : F} (H : Lattice j J v) (t : A)

/- A regular input has a logarithmic derivative after multiplying by
any nonunit. The exponent is unrestricted. -/
include H in
theorem regularLog (a c : A) (nc : c ∈ maximalIdeal A) (na : j a ≠ 0) :
    ∃ b, j c * J.j (j a) (j t) = j a * (j b * v) := by
  obtain ⟨π,g,np⟩ := uniform (A := A)
  obtain ⟨n,u,hu,e⟩ := Successor63.pure g (show a ≠ 0 from fun eq => na (by rw [eq,map_zero]))
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (g.le nc)
  let s := H.symb
  refine ⟨r * (n * s.j π t + π * s.j u t * w),?_⟩
  have pw := R27Marked71.bracketPower J (j π) (j t) n
  have inv := congrArg j hw
  rw [map_mul,map_one] at inv
  rw [H.eq] at pw
  rw [hr,e,map_mul,map_mul,map_pow,J.mul,H.eq,map_mul,map_add,map_mul,map_natCast,map_mul,map_mul]
  unfold s
  linear_combination j r * j u * pw - j r * j π * j π ^ n * j (H.symb.j u t) * v * inv

include fr H in
theorem localLog (a : F) (na : a ≠ 0) (c : A)
    (cut : c ∈ maximalIdeal A ∨ ∃ u, IsUnit u ∧ j u = a) :
    ∃ b, j c * (J.j a (j t) / a) = j b * v := by
  rcases cut with hc|⟨u,hu,rfl⟩
  · obtain ⟨q,r,nr,h⟩ := fr a
    have nq : j q ≠ 0 := h ▸ mul_ne_zero na nr
    obtain ⟨b,hb⟩ := regularLog j H t q c hc nq
    obtain ⟨b',hb'⟩ := regularLog j H t r c hc nr
    refine ⟨b-b',mul_right_cancel₀ nr ?_⟩
    rw [← h,J.mul] at hb
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_eq_iff na,map_sub]
    linear_combination hb - a * hb'
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  refine ⟨c * H.symb.j u t * w,?_⟩
  have e := congrArg j hw
  rw [map_mul,map_one] at e
  rw [← mul_div_assoc,div_eq_iff na,H.eq,map_mul,map_mul]
  linear_combination -j c * j (H.symb.j u t) * v * e

end Local


section Mass
set_option maxHeartbeats 1500000
open R27Refine69 (initial)
open R27Refine69.Differential (before logPair)
open R27Germs70.Normalize (mass localMass)
open R27Refine69
variable {Y : Seat59.Fixed f} (p : R27Transverse67.Pair Y) (h : Numerical p)
local notation "Z" => R27Refine69.initial Y
local notation "S" => R27Refine69.Differential.before (R27Refine69.initial Y)
local notation "I" => R27Refine69.Closed.levelD (R27Refine69.initial Y)
local notation "G" => Y.C.frames
local notation "η" => Differential.ξ (S)
local notation "ρ" => Differential.rho (S)


theorem scaleAt (W : R27Refine69.Stage f)
    (a : Differential.Data (before W) (Closed.levelD W))
    (e : W.bundle ≅ logPair (before W) (Closed.levelD W))
    (b : StalkCoordinates W.bundle) :
    ∃ scale : Seat58.Kxy, ∀ (V : W.G.X.Opens) (s : Γ(W.bundle,V)) (ne : Nonempty V),
      mass W a e s ne = Differential.rho (before W)
        (b (Differential.ξ (before W)) (germ W.bundle s _ (Differential.inside (before W) ne))) * scale := by
  let x := Differential.ξ (before W)
  obtain ⟨g,hg⟩ := R27Line65.liftMap e.hom x
  refine ⟨Differential.rho (before W) (a.total x (g ((b x).symm 1))),?_⟩
  intro V s ne
  let t := germ W.bundle s x (Differential.inside (before W) ne)
  have eq : (b x t) • (b x).symm 1 = t := by
    rw [← map_smul,smul_eq_mul,mul_one,LinearEquiv.symm_apply_apply]
  unfold R27Germs70.Normalize.mass Differential.readG
  rw [← hg]
  change Differential.rho (before W) (a.total x (g t)) = _
  apply (congrArg (fun v => Differential.rho (before W) (a.total x (g v))) eq.symm).trans
  rw [map_smul,map_smul,smul_eq_mul,map_mul]

/-- One generic scalar for the actual power section. In a stalk where
the section generates, its ratio to the m-th power of the logarithmic
frame is a unit, with the same scalar in all stalks. -/
theorem powerMass (atlas : R27Refine69.Differential.Data (S) (I)) :
    ∃ s : F, ∀ x : Y.G.X, IsUnit (localRead p (realized p h).frame p.u x) →
      ∃ u : O x, IsUnit u ∧
        s = Differential.atField (S) x u *
          (Differential.vol (S) atlas.c x * Differential.vol (S) atlas.d x)^p.m := by
  let E := Classical.choice (Differential.chosen (S) (I) Y.C.crossing)
  obtain ⟨scale,hscale⟩ := scaleAt (Z) atlas E (G).basis
  let raw := localRead p (realized p h).frame p.u
  refine ⟨ρ (raw (η)) * scale^p.m,?_⟩
  intro x gen
  obtain ⟨V,j,hx,a,he⟩ := display p (realized p h).frame p.u x
  let t := (G).t x
  let b := (G).basis (η) (germ Y.bundle t (η) (j (Differential.inside (S) ⟨⟨x,hx⟩⟩)))
  have eq : mass (Z) atlas E t ⟨⟨x,(G).mem x⟩⟩ = ρ b * scale := hscale _ t _
  obtain ⟨w,uw,lm⟩ := localMass (Z) atlas E t x ((G).mem x) ((G).gen x x _)
  let c := EndCharts64.atO V x hx a
  rw [he x hx] at gen
  have uc : IsUnit c := isUnit_of_mul_isUnit_left gen
  refine ⟨c * w^p.m,uc.mul (uw.pow _),?_⟩
  have generic : ρ (raw (η)) = Differential.atField (S) x c * (ρ b)^p.m := by
    unfold raw c
    rw [he _ (Differential.inside (S) ⟨⟨x,hx⟩⟩),map_mul,map_pow]
    exact congrArg (· * (ρ b)^p.m) (Differential.atRead (S) x V hx a).symm
  rw [generic,mul_assoc,← mul_pow,← eq,lm,map_mul,map_pow,mul_pow,mul_pow,mul_assoc]

end Mass


section Connection
variable (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    (d : Connected.Data p (pencil target z))
local notation "P" => pencil target z
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "ι" => Connected.embed d.t d.tr
open R27Refine69
local notation "Z" => R27Refine69.initial z.fixed
local notation "S" => Differential.before (Z)
local notation "I" => Closed.levelD (Z)
local notation "w₀" => inc (f - (z.fixed.r:R))

theorem closedBase (full : ∀ a : F, IsAlgebraic ℚ⟮p.q⟯ a ↔ a ∈ ℚ⟮d.t⟯)
    (a : F) (alg : IsAlgebraic ℚ⟮d.t⟯ a) : ∃ c, ι c = a := by
  let E := ℚ⟮d.t⟯
  let m := IntermediateField.inclusion
    (show ℚ⟮p.q⟯ ≤ E from adjoin_simple_le_iff.mpr (Connected.factor d))
  let _ := m.toRingHom.toAlgebra
  have : IsScalarTower ℚ⟮p.q⟯ E F := IsScalarTower.of_algebraMap_eq' rfl
  have algE : Algebra.IsAlgebraic ℚ⟮p.q⟯ E := by
    apply Algebra.isAlgebraic_def.mpr
    intro b
    apply (isAlgebraic_algebraMap_iff E.val.injective).mp
    exact (full b).mpr b.property
  have := Algebra.IsAlgebraic.isIntegral (K := ℚ⟮p.q⟯) (A := E)
  exact (rangeEmbed _ d.tr _).mp ((full a).mp
    (isIntegral_trans (R := ℚ⟮p.q⟯) a alg.isIntegral).isAlgebraic)

theorem transW (reg : R27Classification58.Regular f) : Transcendental ℚ⟮d.t⟯ (w₀) := by
  have out : d.t ∉ ℚ⟮inc f⟯ :=
    fun h => p.outside (adjoin_simple_le_iff.mpr h (Connected.factor d))
  have hi := R27Pencil59.transverse reg out
  have ht := hi.transcendental_adjoin (i := 0) (s := {(1 : Fin 2)}) (by decide)
  rw [Set.image_singleton] at ht
  intro bad
  have b : _root_.IsIntegral ℚ⟮d.t⟯ (inc f) := by
    rw [show inc f = (w₀) + (z.fixed.r : F) by rw [map_sub,map_natCast,sub_add_cancel]]
    exact bad.isIntegral.add (isIntegral_natCast _)
  exact ht (IntermediateField.isAlgebraic_adjoin_iff.mp b.isAlgebraic)

theorem unmarked (x : L) (hx : x ∉ cut d) : ∃ u, IsUnit u ∧ i z d x u = w₀ := by
  have mem : l x ∈ z.fixed.G.base.ι '' (PrimeSpectrum.basicOpen (f - (z.fixed.r:R)) :
      Set (PrimeSpectrum R)) := by
    apply not_not.mp
    change l x ∉ ((Seat59.divisor z.fixed.G.base f z.fixed.r).support : Set z.fixed.G.base.X) at hx
    rwa [Seat59.support] at hx
  obtain ⟨q,hq,eq⟩ := mem
  let j := z.fixed.G.base.ι
  let b := Origin62.onPatch j (f - (z.fixed.r:R))
  have h : l x ∈ (Origin62.patch j).val := ⟨q,trivial,eq⟩
  have ub : l x ∈ z.fixed.G.X.basicOpen b :=
    (Origin62.restriction j _ _ h).mpr ⟨q,eq,(PrimeSpectrum.mem_basicOpen _ _).mp hq⟩
  refine ⟨loc z d x (EndCharts64.atO _ _ h b),
    ((z.fixed.G.X.mem_basicOpen b _ h).mp ub).map _,?_⟩
  refine (image z d x _).trans ?_
  exact (EndCharts64.atRead z.y _ _ h _).trans (EndCharts64.planeRead z.y _)

theorem cutLocal (atlas : Differential.Data (S) (I)) (x : L) (hx : x ∈ cut d) :
    loc z d x (atlas.cut (l x)) ∈ maximalIdeal (O x) := by
  let y := l x
  have supp : y ∈ (I).support := hx
  have le : idealAt (I) y ≤ maximalIdeal (O y) := by
    refine iSup_le fun V => iSup_le fun hV => Ideal.map_le_iff_le_comap.mpr ?_
    intro b hb
    have q := (Scheme.IdealSheafData.mem_support_iff.mp supp) V
    have u := (z.fixed.G.X.mem_zeroLocus_iff _ _).mp q b hb
    exact fun hu => u ((z.fixed.G.X.mem_basicOpen b _ hV).mpr hu)
  rw [(atlas.spec y).1] at le
  exact fun h => (le (Ideal.subset_span (Set.mem_singleton _))) ((MulEquiv.isUnit_map (loc z d x)).mp h)

theorem logFrame (h : Numerical p) (units : UnitsOnLeaf p h d)
    (atlas : Differential.Data (S) (I)) :
    ∃ s : F, ∀ x : L, Hor z d x →
      ∃ (u c : O x) (v : F), IsUnit u ∧
        Nonempty (Lattice (i z d x) (Differential.bracket (S) atlas.c) v) ∧
        (x ∈ cut d → c ∈ maximalIdeal (O x)) ∧
        s * (i z d x c)^p.m = i z d x u * v^p.m := by
  obtain ⟨s,hs⟩ := powerMass p h atlas
  refine ⟨s / atlas.base^p.m,fun x hx => ?_⟩
  let y := l x
  obtain ⟨u,hu,e⟩ := hs y (units ⟨y,hx⟩ x rfl).1
  obtain ⟨H⟩ := Differential.lattice (S) atlas.c y
  refine ⟨loc z d x u,loc z d x (atlas.cut y),Differential.vol (S) atlas.c y,hu.map _,
    R27Marked71.carry (loc z d x) (image z d x) H,cutLocal z d atlas x,?_⟩
  rw [image,image,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ atlas.base_ne),e,
    ← atlas.sectionAt y,mul_pow,mul_pow]
  change _ * (Differential.atField (S) y (atlas.cut y))^p.m =
    Differential.atField (S) y u * _ * _
  ring

end Connection


section Flow
variable (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    (d : Connected.Data p (pencil target z))
local notation "P" => pencil target z
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "ι" => Connected.embed d.t d.tr

structure Flow where
  D : F → F
  add : ∀ a b, D (a+b) = D a + D b
  mul : ∀ a b, D (a*b) = a * D b + b * D a
  base : ∀ c, D (ι c) = 0
  ker : ∀ a, D a = 0 → ∃ c, ι c = a
  localD : ∀ x : L, Hor z d x → ∀ a : O x, ∃ b : O x, D (i z d x a) = i z d x b ∧
    (x ∈ cut d → b ∈ maximalIdeal (O x))

theorem logUnit {A : Type} [CommRing A] (j : A →+* F)
    {u b c : A} (hu : IsUnit u) {v s α : F} (nv : v ≠ 0)
    {m : ℕ} (pos : 0 < m)
    (e : s * j c ^ m = j u * v ^ m) (eq : j c * α = j b * v) :
    ∃ a, j a = α^m / s ∧ (IsUnit a → IsUnit b) := by
  have ns := left_ne_zero_of_mul (e.symm ▸ mul_ne_zero (hu.map j).ne_zero (pow_ne_zero m nv) :
    s * j c ^ m ≠ 0)
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  have inv := congrArg j hr
  rw [map_mul,map_one] at inv
  refine ⟨r*b^m,?_,fun unit => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
    (dvd_pow_self _ pos.ne') _) unit⟩
  have h := congrArg (· ^ m) eq
  rw [mul_pow,mul_pow] at h
  rw [map_mul,map_pow,eq_div_iff ns]
  apply mul_right_cancel₀ (pow_ne_zero m nv)
  calc
    _ = (j r * s) * (j b ^ m * v ^ m) := by ring
    _ = (j u * j r) * (α ^ m * v ^ m) := by rw [← h]; linear_combination j r * α^m * e
    _ = _ := by rw [inv,one_mul]

/-- Properness makes the m-th power comparison a scalar. Its nonzero
value in each horizontal DVR forces the logarithmic coefficient to be a
unit without extracting a root in the ground field. -/
theorem operator (h : Numerical p) (units : UnitsOnLeaf p h d)
    (reg : R27Classification58.Regular f)
    (full : ∀ a : F, IsAlgebraic ℚ⟮p.q⟯ a ↔ a ∈ ℚ⟮d.t⟯) :
    ∃ D : Flow z d, D.D (inc (f - (z.fixed.r:R))) = inc (f - (z.fixed.r:R)) := by
  let X₀ := R27Refine69.Differential.before (R27Refine69.initial z.fixed)
  obtain ⟨atlas⟩ := R27Refine69.Differential.data X₀ _ z.fixed.C.crossing
  let J := R27Refine69.Differential.bracket X₀ atlas.c
  obtain ⟨H⟩ := R27Refine69.Differential.lattice X₀ atlas.c (genericPoint z.fixed.G.X)
  have prim := R27Step66.normal_ne H
  let w := inc (f - (z.fixed.r:R))
  have nw : w ≠ 0 := Seat59.inc_ne z.fixed.genuine
  have nz : J.j w d.t ≠ 0 := jacNe J d.tr (transW z d reg) prim
  let α := J.j w d.t / w
  have na : α ≠ 0 := div_ne_zero nz nw
  obtain ⟨s,hs⟩ := logFrame z d h units atlas
  have coeff (x : L) (hx : Hor z d x) :
      ∃ (b c : O x) (v : F), Nonempty (Lattice (i z d x) J v) ∧
        (x ∈ cut d → c ∈ maximalIdeal (O x)) ∧ i z d x c * α = i z d x b * v ∧
        ∃ a, i z d x a = α^p.m / s ∧ (IsUnit a → IsUnit b) := by
    obtain ⟨u,c,v,hu,⟨M⟩,hc,e⟩ := hs x hx
    have := domain z d x
    have := dvrAt z d x hx
    have cd : c ∈ maximalIdeal (O x) ∨ ∃ u, IsUnit u ∧ i z d x u = w :=
      (em (x ∈ cut d)).imp hc (unmarked z d x)
    let t := k z d x (rationalInc X)
    have et : i z d x t = d.t := (DFunLike.congr_fun (scalars z d x) _).trans
      ((Connected.embedEq d.t d.tr X).trans (aeval_X _))
    obtain ⟨b,hb⟩ := localLog (i z d x) (frac z d x) M t w nw c cd
    rw [et] at hb
    exact ⟨b,c,v,⟨M⟩,hc,hb,logUnit _ hu M.nz p.pos e hb⟩
  obtain ⟨q,hq⟩ := constant z d full (α^p.m / s) (by
    intro x
    by_cases hx : Hor z d x
    · obtain ⟨_,_,_,_,_,_,a,ha,_⟩ := coeff x hx
      exact ⟨a,ha⟩
    exact other z d x hx _)
  let D := fun a => J.j a d.t / α
  refine ⟨⟨D,fun a b => by unfold D; rw [J.add,add_div],
    fun a b => by unfold D; rw [J.mul,add_div,mul_div_assoc,mul_div_assoc],
    fun c => by unfold D; rw [onBase J _ _ ((rangeEmbed _ d.tr _).mpr ⟨c,rfl⟩),zero_div],
    ?_,?_⟩,?_⟩
  · intro a ha
    apply closedBase z d full
    by_contra bad
    exact div_ne_zero (jacNe J d.tr bad prim) na ha
  · intro x hx a
    obtain ⟨b,c,v,⟨M⟩,hc,eq,u,hu,unit⟩ := coeff x hx
    have ns : s ≠ 0 := by
      obtain ⟨j,c',v',hj,⟨H'⟩,_,e⟩ := hs x hx
      exact left_ne_zero_of_mul (e.symm ▸ mul_ne_zero (hj.map _).ne_zero
        (pow_ne_zero _ H'.nz) : s * i z d x c' ^ p.m ≠ 0)
    have nq : q ≠ 0 := fun he => div_ne_zero (pow_ne_zero p.m na) ns (by rw [← hq,he,map_zero])
    have un : u = k z d x q := inj z d x (hu.trans (hq.symm.trans
      (DFunLike.congr_fun (scalars z d x) q).symm))
    obtain ⟨r,hr⟩ := (unit (un.symm ▸ (isUnit_iff_ne_zero.mpr nq).map (k z d x))).exists_right_inv
    let t := k z d x (rationalInc X)
    have et : i z d x t = d.t := (DFunLike.congr_fun (scalars z d x) _).trans
      ((Connected.embedEq d.t d.tr X).trans (aeval_X _))
    refine ⟨c * (r * M.symb.j a t),?_,fun cutx => Ideal.mul_mem_right _ _ (hc cutx)⟩
    have inv := congrArg (i z d x) hr
    rw [map_mul,map_one] at inv
    change J.j _ _ / α = _
    rw [div_eq_iff na,← et,M.eq,map_mul,map_mul]
    linear_combination -i z d x r * i z d x (M.symb.j a t) * eq -
      i z d x (M.symb.j a t) * v * inv
  change J.j w d.t / α = w
  rw [div_eq_iff na,mul_comm w,show α = J.j w d.t / w from rfl,div_mul_cancel₀ _ nw]

end Flow



section Poles
set_option maxHeartbeats 430000
variable (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    (d : Connected.Data p (pencil target z))
local notation "P" => pencil target z
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "ι" => Connected.embed d.t d.tr

theorem scalarAt (x : L) (a : T) : i z d x (k z d x a) = ι a :=
  DFunLike.congr_fun (scalars z d x) a

theorem scalarRes (x : L) (a : T) : residue (O x) (k z d x a) = res d x a :=
  DFunLike.congr_fun (residueMap z d x) a

theorem uniformAt (x : L) (hx : x ∈ cut d) :
    ∃ π : O x, maximalIdeal (O x) = Ideal.span {π} ∧ i z d x π ≠ 0 := by
  have := domain z d x
  have := dvrAt z d x (cutCurve d x hx)
  obtain ⟨π,g,np⟩ := uniform (A := O x)
  exact ⟨π,g,(map_ne_zero_iff _ (inj z d x)).mpr np⟩

variable [Algebra T F] (act : algebraMap T F = Connected.embed d.t d.tr)
    (H : Set (genericLeaf (pencil target z) d.map)) (π : ∀ x : H, O x.val)

def space (n : ℕ) : Submodule T F where
  carrier := {b | (∀ x, x ∉ H → b ∈ (i z d x).range) ∧
    ∀ x : H, b * (i z d x.val (π x))^n ∈ (i z d x.val).range}
  zero_mem' := ⟨fun x _ => zero_mem _,fun x => by rw [zero_mul]; exact zero_mem _⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨fun x hx => add_mem (ha.1 x hx) (hb.1 x hx),fun x => by
      rw [add_mul]; exact add_mem (ha.2 x) (hb.2 x)⟩
  smul_mem' := by
    intro c b hb
    have base (x : L) : algebraMap T F c ∈ (i z d x).range := by
      rw [act]; exact ⟨_,scalarAt z d x c⟩
    rw [Algebra.smul_def]
    exact ⟨fun x hx => mul_mem (base x) (hb.1 x hx), fun x => by
      rw [mul_assoc]; exact mul_mem (base _) (hb.2 x)⟩

local notation "V" => space z d act H π

theorem leading (n : ℕ) (x : H)
    (gen : maximalIdeal (O x.val) = Ideal.span {π x}) (np : i z d x.val (π x) ≠ 0) :
    letI := (res d x.val).toAlgebra
    ∃ g : (V (n+1)) →ₗ[T] (L).residueField x.val, ∀ b, g b = 0 →
      b.val * (i z d x.val (π x))^n ∈ (i z d x.val).range := by
  let _ := (res d x.val).toAlgebra
  let j := i z d x.val
  let r : O x.val →+* (L).residueField x.val := residue (O x.val)
  have reg (b : V (n+1)) : ∃ a, j a = b.val * j (π x)^(n+1) := b.property.2 x
  choose a ha using reg
  refine ⟨{ toFun := fun b => r (a b)
            map_add' := ?_
            map_smul' := ?_ },?_⟩
  · intro b c
    rw [← map_add]
    apply congrArg r
    apply inj z d x.val
    change j _ = j _
    rw [ha,map_add,ha,ha,Submodule.coe_add,add_mul]
  · intro t b
    have eq : a (t • b) = k z d x.val t * a b := by
      apply inj z d x.val
      change j _ = j _
      rw [ha,map_mul,ha,Submodule.coe_smul_of_tower,Algebra.smul_def,act,mul_assoc]
      exact congrArg (· * _) (scalarAt z d x.val t).symm
    change r (a (t • b)) = t • r (a b)
    rw [eq,map_mul,Algebra.smul_def]
    exact congrArg (· * _) (scalarRes z d x.val t)
  intro b hb
  have mem := (residue_eq_zero_iff (a b)).mp (show r (a b) = 0 from hb)
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (gen.le mem)
  refine ⟨u,mul_right_cancel₀ np ?_⟩
  have eq := ha b
  rw [hu,map_mul,pow_succ,← mul_assoc] at eq
  exact (mul_comm _ _).trans eq

theorem finiteSpace (sub : H ⊆ cut d)
    (uniforms : ∀ x : H, maximalIdeal (O x.val) = Ideal.span {π x} ∧ i z d x.val (π x) ≠ 0)
    (full : ∀ a : F, IsAlgebraic ℚ⟮p.q⟯ a ↔ a ∈ ℚ⟮d.t⟯)
    (n : ℕ) : Module.Finite T (V n) := by
  have : Finite H := Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp (cutFinite d)).subset sub)
  induction n with
  | zero =>
    have le : V 0 ≤ LinearMap.range (Algebra.linearMap T F) := by
      intro b hb
      obtain ⟨c,hc⟩ := constant z d full b (by
        intro x
        by_cases hx : x ∈ H
        · simpa using hb.2 ⟨x,hx⟩
        exact hb.1 x hx)
      exact ⟨c,by change algebraMap T F c = b; rwa [act]⟩
    exact Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
  | succ n ih =>
    let _ : ∀ x : H, Algebra T ((L).residueField x.val) := fun x => (res d x.val).toAlgebra
    have : ∀ x : H, Module.Finite T ((L).residueField x.val) :=
      fun x => finiteResidue d _ (sub x.property)
    choose g hg using fun x => leading z d act H π n x (uniforms x).1 (uniforms x).2
    let φ := LinearMap.pi g
    obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective (V n).subtype
      (LinearMap.ker_eq_bot.mpr (V n).subtype_injective)
    let m := φ.prod (q.comp (V (n+1)).subtype)
    apply Module.Finite.of_injective m
    apply (injective_iff_map_eq_zero m).mpr
    intro b hb
    let c : V n := ⟨b.val,b.property.1,fun x => hg x b (congrFun (congrArg Prod.fst hb) x)⟩
    have r : q b.val = c := LinearMap.congr_fun hq c
    have s : q b.val = 0 := congrArg Prod.snd hb
    exact Subtype.ext (congrArg (fun a : V n => a.val) (r.symm.trans s))

variable (D : Flow z d)

omit [Algebra T F] in
theorem derivativeAt (x : L) {a : F} (ha : a ∈ (i z d x).range) :
    D.D a ∈ (i z d x).range := by
  by_cases hx : Hor z d x
  · obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,e,_⟩ := D.localD x hx a
    exact ⟨b,e.symm⟩
  exact other z d x hx _

omit [Algebra T F] in
theorem preserves (x : L) (hx : x ∈ cut d) (t : O x)
    (gen : maximalIdeal (O x) = Ideal.span {t}) (n : ℕ) (a : F)
    (ha : a * i z d x t ^ n ∈ (i z d x).range) :
    D.D a * i z d x t ^ n ∈ (i z d x).range := by
  obtain ⟨b,hb,van⟩ := D.localD x (cutCurve d x hx) t
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (gen.le (van hx))
  rw [hq,map_mul] at hb
  have pow (m : ℕ) : ∃ c : O x, D.D (i z d x t ^ m) = i z d x t ^ m * i z d x c := by
    induction m with
    | zero => exact ⟨0,by rw [pow_zero,map_zero,mul_zero,← map_one (ι),D.base]⟩
    | succ m ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨q+c,?_⟩
      rw [pow_succ,D.mul,hc,hb,map_add]
      ring
  obtain ⟨c,hc⟩ := pow n
  have r := derivativeAt z d D x ha
  rw [D.mul,hc,← mul_assoc] at r
  rw [mul_comm]
  have r' := sub_mem r (mul_mem ha (show i z d x c ∈ (i z d x).range from ⟨_,rfl⟩))
  rwa [add_sub_cancel_left] at r'

theorem bounded (sub : H ⊆ cut d)
    (gen : ∀ x : H, maximalIdeal (O x.val) = Ideal.span {π x})
    {b : F} (hb : ∀ x, x ∉ H → b ∈ (i z d x).range) : ∃ n, b ∈ V n := by
  have : Finite H := Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp (cutFinite d)).subset sub)
  let _ := Fintype.ofFinite H
  have poles (x : H) : ∃ n : ℕ, b * i z d x.val (π x) ^ n ∈ (i z d x.val).range := by
    have := domain z d x.val
    have := dvrAt z d x.val (cutCurve d _ (sub x.property))
    exact clearPole _ (frac z d x.val) _ (gen x) b
  choose n hn using poles
  refine ⟨Finset.univ.sup n,hb,fun x => ?_⟩
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ x))
  rw [e,pow_add,← mul_assoc]
  exact mul_mem (hn x) (pow_mem (show i z d x.val (π x) ∈ (i z d x.val).range from ⟨_,rfl⟩) _)

def acting (sub : H ⊆ cut d)
    (gen : ∀ x : H, maximalIdeal (O x.val) = Ideal.span {π x}) (n : ℕ) :
    Module.End T (V n) where
  toFun b := ⟨D.D b.val,fun x hx => derivativeAt z d D x (b.property.1 x hx),
    fun x => preserves z d D _ (sub x.property) (π x) (gen x) n b.val (b.property.2 x)⟩
  map_add' a b := Subtype.ext (D.add _ _)
  map_smul' t b := by
    apply Subtype.ext
    change D.D (t • b.val) = t • D.D b.val
    rw [Algebra.smul_def,Algebra.smul_def,act,D.mul,D.base,mul_zero,add_zero]

include D in
omit [Algebra T F] in
theorem commonValue (sub : H ⊆ cut d)
    (full : ∀ a : F, IsAlgebraic ℚ⟮p.q⟯ a ↔ a ∈ ℚ⟮d.t⟯)
    (b : F) (hb : ∀ x, x ∉ H → b ∈ (i z d x).range) :
    ∃ c : T, ∀ x ∈ cut d, x ∉ H → ∃ a, i z d x a = b ∧ residue (O x) a = res d x c := by
  by_cases test : ∃ x ∈ cut d, x ∉ H
  case neg => exact ⟨0,fun x hx nx => (test ⟨x,hx,nx⟩).elim⟩
  obtain ⟨x,hx,nx⟩ := test
  let _ := (ι).toAlgebra
  choose t ht using fun y : H => uniformAt z d y.val (sub y.property)
  have gen := fun y => (ht y).1
  obtain ⟨n,hn⟩ := bounded z d rfl H t sub gen hb
  let W := space z d rfl H t n
  let E := acting z d rfl H t D sub gen n
  have : Module.Finite T W := finiteSpace z d rfl H t sub ht full n
  have triv (a : W) (ha : E (E a) = 0) : E a = 0 := by
    obtain ⟨c,hc⟩ := D.ker (D.D a.val) (congrArg Subtype.val ha)
    obtain ⟨u,hu⟩ := a.property.1 x nx
    obtain ⟨v,hv,mv⟩ := D.localD x (cutCurve d x hx) u
    rw [hu] at hv
    have eq : k z d x c = v := inj z d x ((scalarAt z d x c).trans (hc.trans hv))
    have zero : c = 0 := (res d x).injective (by
      rw [map_zero,← scalarRes z d x,eq]; exact (residue_eq_zero_iff _).mpr (mv hx))
    exact Subtype.ext (hc.symm.trans (by rw [zero,map_zero]; rfl))
  let w : W := ⟨b,hn⟩
  obtain ⟨q,hq⟩ := onRange (k := T) (E := W) E triv w
  obtain ⟨c,hc⟩ := D.ker (w-E q).val (congrArg Subtype.val
    (show E (w-E q) = 0 by rw [map_sub,hq,sub_self]))
  change ι c = b - D.D q.val at hc
  refine ⟨c,fun y hy ny => ?_⟩
  obtain ⟨u,hu⟩ := q.property.1 y ny
  obtain ⟨v,hv,mv⟩ := D.localD y (cutCurve d y hy) u
  refine ⟨k z d y c + v,?_,?_⟩
  · rw [map_add,scalarAt,← hv,hu,hc,sub_add_cancel]
  rw [map_add,(residue_eq_zero_iff _).mpr (mv hy),add_zero,scalarRes]

end Poles

section Denominator
variable (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    (d : Connected.Data p (pencil target z))
local notation "P" => pencil target z
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "ι" => Connected.embed d.t d.tr

theorem polynomialIn (u : F) (a : F) (ha : a ∈ Algebra.adjoin ℚ (Set.range ![d.t,u])) :
    ∃ Q : T[X], eval₂ (ι) u Q = a := by
  induction ha using Algebra.adjoin_induction with
  | mem a h =>
    obtain ⟨j,rfl⟩ := h
    fin_cases j
    · exact ⟨C (rationalInc X), (eval₂_C _ _).trans
        ((Connected.embedEq d.t d.tr X).trans (aeval_X _))⟩
    exact ⟨X,eval₂_X _ _⟩
  | algebraMap r =>
    exact ⟨C (algebraMap ℚ T r),(eval₂_C _ _).trans (DFunLike.congr_fun
      (RingHom.ext_rat ((ι).comp (algebraMap ℚ T)) (algebraMap ℚ F)) r)⟩
  | add a b _ _ ha hb =>
    obtain ⟨g,hg⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨g+q,by rw [eval₂_add,hg,hq]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g,hg⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨g*q,by rw [eval₂_mul,hg,hq]⟩

theorem integralAt (u : F) (x : L) (reg : u ∈ (i z d x).range) (a : F)
    (ha : _root_.IsIntegral (Algebra.adjoin ℚ (Set.range ![d.t,u])) a) : a ∈ (i z d x).range := by
  obtain ⟨v,rfl⟩ := reg
  suffices h : a ∈ (atField z.y (l x)).range by
    obtain ⟨b,hb⟩ := h
    exact ⟨loc z d x b,(image z d x b).trans hb⟩
  apply normalAt z (l x) a
  intro W hW
  apply (R27Trace70.valuativeIntegral a).mp ha W
  intro c
  obtain ⟨g,hg⟩ := polynomialIn z d _ c.val c.property
  change c.val ∈ W
  rw [← hg,← scalars z d x,← hom_eval₂]
  exact hW _

/-- Clear poles away from the cut with a single polynomial. At points
where u is a unit the removed power of X costs no denominator. -/
theorem clearAway (u : F) (tr : Transcendental ℚ⟮d.t⟯ u) (b : F) :
    ∃ Q : T[X], Q.coeff 0 ≠ 0 ∧ ∀ x : L, u ∈ (i z d x).range → u⁻¹ ∈ (i z d x).range →
      eval₂ (ι) u Q * b ∈ (i z d x).range := by
  let B := Algebra.adjoin ℚ (Set.range ![d.t,u])
  have alg : Algebra.IsAlgebraic B F := (pairBasis d.tr tr).isAlgebraic
  obtain ⟨c,nc,hi⟩ := ((Algebra.isAlgebraic_def.mp alg) b).exists_integral_multiple
  rw [Algebra.smul_def] at hi
  change _root_.IsIntegral B (c.val * b) at hi
  obtain ⟨g,hg⟩ := polynomialIn z d u c.val c.property
  have ng : g ≠ 0 := fun e => nc (Subtype.ext (hg.symm.trans (by rw [e,eval₂_zero]; rfl)))
  obtain ⟨Q,hQ,nQ⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ng 0
  simp only [map_zero,sub_zero] at hQ nQ
  refine ⟨Q,fun e => nQ (X_dvd_iff.mpr e),fun x hx inv => ?_⟩
  have mem := integralAt z d u x hx (c.val*b) hi
  rw [← hg,hQ,eval₂_mul,eval₂_pow,eval₂_X,mul_assoc] at mem
  have nu : u ≠ 0 := fun e => tr (by rw [e]; exact isAlgebraic_zero)
  have r := mul_mem (pow_mem inv (g.rootMultiplicity 0)) mem
  rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nu)] at r

end Denominator


section Sides
variable (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    (d : Connected.Data p (pencil target z))
local notation "P" => pencil target z
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "ι" => Connected.embed d.t d.tr
variable (D : Flow z d)

abbrev down (x : L) : T →+* ResidueField (O x) := (residue (O x)).comp (k z d x)

structure Side (u : F) : Prop where
  tr : Transcendental ℚ⟮d.t⟯ u
  off : ∀ x : L, x ∉ cut d → u ∈ (i z d x).range ∧ u⁻¹ ∈ (i z d x).range
  van : ∀ x ∈ cut d, ∀ a, i z d x a = u → residue (O x) a = 0

theorem inverseUnit {A : Type} [CommRing A] (j : A →+* F) (a : A) (ha : IsUnit a) :
    ∃ b : A, j b = (j a)⁻¹ ∧ IsUnit b := by
  obtain ⟨b,hb⟩ := ha.exists_right_inv
  have e := congrArg j hb
  rw [map_mul,map_one] at e
  exact ⟨b,mul_left_cancel₀ (ha.map j).ne_zero (e.trans (mul_inv_cancel₀ (ha.map j).ne_zero).symm),
    isUnit_of_mul_isUnit_right (by rw [hb]; exact isUnit_one : IsUnit (a*b))⟩

theorem sides (reg : R27Classification58.Regular f)
    (eig : D.D (inc (f - (z.fixed.r:R))) = inc (f - (z.fixed.r:R))) :
    Side z d (inc (f - (z.fixed.r:R))) ∧ Side z d (inc (f - (z.fixed.r:R)))⁻¹ := by
  let w := inc (f - (z.fixed.r:R))
  have nw : w ≠ 0 := Seat59.inc_ne z.fixed.genuine
  have inv : D.D w⁻¹ = -w⁻¹ := by
    have eq := D.mul w w⁻¹
    change D.D w = w at eig
    have one : D.D 1 = 0 := by rw [← map_one (ι),D.base]
    rw [eig,mul_inv_cancel₀ nw,one,inv_mul_cancel₀ nw] at eq
    apply mul_left_cancel₀ nw
    rw [mul_neg,mul_inv_cancel₀ nw]
    exact eq_neg_of_add_eq_zero_left eq.symm
  have off (x : L) (hx : x ∉ cut d) : w ∈ (i z d x).range ∧ w⁻¹ ∈ (i z d x).range := by
    obtain ⟨a,ha,e⟩ := unmarked z d x hx
    obtain ⟨b,hb,_⟩ := inverseUnit (i z d x) a ha
    exact ⟨⟨a,e⟩,b,hb.trans (congrArg Inv.inv e)⟩
  have tw := transW z d reg
  refine ⟨⟨tw,off,?_⟩,⟨fun h => tw (by simpa using h.inv),
    fun x hx => ⟨(off x hx).2,by rw [inv_inv]; exact (off x hx).1⟩,?_⟩⟩
  · intro x hx a ha
    obtain ⟨b,hb,mb⟩ := D.localD x (cutCurve d x hx) a
    rw [ha,eig] at hb
    rw [inj z d x (ha.trans hb)]
    exact (residue_eq_zero_iff _).mpr (mb hx)
  intro x hx a ha
  obtain ⟨b,hb,mb⟩ := D.localD x (cutCurve d x hx) a
  rw [ha,inv] at hb
  have e : a = -b := inj z d x (by rw [map_neg,← hb,neg_neg]; exact ha)
  rw [e,map_neg,(residue_eq_zero_iff _).mpr (mb hx),neg_zero]

include D in
theorem agree (full : ∀ a : F, IsAlgebraic ℚ⟮p.q⟯ a ↔ a ∈ ℚ⟮d.t⟯)
    {u : F} (side : Side z d u) (b : F) (hb : ∀ x ∈ cut d, b ∈ (i z d x).range) :
    ∃ c : T, ∀ x ∈ cut d, u ∈ (i z d x).range → ∀ a, i z d x a = b →
      residue (O x) a = down z d x c := by
  obtain ⟨Q,nQ,hQ⟩ := clearAway z d u side.tr b
  let H := {x : L | x ∈ cut d ∧ u ∉ (i z d x).range}
  have sub : H ⊆ cut d := fun _ h => h.1
  have regular (x : L) (hx : x ∉ H) : eval₂ (ι) u Q * b ∈ (i z d x).range := by
    by_cases h : x ∈ cut d
    · obtain ⟨v,hv⟩ := show u ∈ (i z d x).range from Classical.byContradiction fun no => hx ⟨h,no⟩
      apply mul_mem _ (hb x h)
      exact ⟨eval₂ (k z d x) v Q,by rw [hom_eval₂,scalars,hv]⟩
    exact hQ x (side.off x h).1 (side.off x h).2
  obtain ⟨c,hc⟩ := commonValue z d H D sub full _ regular
  refine ⟨c / Q.coeff 0,fun x hx hu a ha => ?_⟩
  obtain ⟨y,hy,ey⟩ := hc x hx (fun he => he.2 hu)
  obtain ⟨v,hv⟩ := hu
  have e : y = eval₂ (k z d x) v Q * a := inj z d x (by
    rw [hy,map_mul,hom_eval₂,scalars,hv,ha])
  have ey : residue (O x) y = down z d x c := ey.trans (scalarRes z d x c).symm
  rw [e,map_mul,hom_eval₂,side.van x hx v hv,eval₂_at_zero] at ey
  rw [map_div₀,eq_div_iff ((map_ne_zero_iff _ (down z d x).injective).mpr nQ),mul_comm]
  exact ey

end Sides


section Recover
variable (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    (d : Connected.Data p (pencil target z))
local notation "P" => pencil target z
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "ι" => Connected.embed d.t d.tr

theorem avoid (b : F) :
    ∃ c : T, ∀ x ∈ cut d, ∀ a, i z d x a = b + ι c → IsUnit a := by
  let bad := fun x : L => {c : T | ∃ a, i z d x a = b + ι c ∧ residue (O x) a = 0}
  have finite (x : L) : (bad x).Finite := by
    apply Set.Subsingleton.finite
    rintro s ⟨a,ha,ra⟩ t ⟨b',hb,rb⟩
    have e : a - b' = k z d x (s-t) := inj z d x (by
      rw [map_sub,ha,hb,scalarAt,map_sub,add_sub_add_left_eq_sub])
    have zero : down z d x (s-t) = 0 := by
      change residue (O x) (k z d x (s-t)) = 0
      rw [← e,map_sub,ra,rb,sub_zero]
    exact sub_eq_zero.mp ((down z d x).injective (zero.trans (map_zero _).symm))
  obtain ⟨c,hc⟩ := ((Set.finite_coe_iff.mp (cutFinite d)).biUnion
    (t := bad) (fun x _ => finite x)).exists_notMem
  exact ⟨c,fun x hx a ha => (residue_ne_zero_iff_isUnit a).mp fun ra =>
    hc (Set.mem_biUnion hx ⟨a,ha,ra⟩)⟩

theorem chart (x : L) (hx : x ∈ cut d) (a : F) :
    a ∈ (i z d x).range ∨ a⁻¹ ∈ (i z d x).range := by
  have := domain z d x
  have := dvrAt z d x (cutCurve d x hx)
  exact either _ (inj z d x) (frac z d x) a

variable (D : Flow z d)
include D in
/-- All stalks in a single chart at the cut give the same local subring,
and every residue there comes from the base. The shift is simultaneous
at the entire cut, including places in the opposite chart. -/
theorem recover (full : ∀ a : F, IsAlgebraic ℚ⟮p.q⟯ a ↔ a ∈ ℚ⟮d.t⟯)
    {u : F} (side : Side z d u) (x : L) (hx : x ∈ cut d) (rx : u ∈ (i z d x).range)
    (a : O x) : (∃ c : T, residue (O x) a = down z d x c) ∧
      ∀ y ∈ cut d, u ∈ (i z d y).range → i z d x a ∈ (i z d y).range := by
  let b := i z d x a
  obtain ⟨c,hc⟩ := avoid z d b
  let g := (b + ι c)⁻¹
  have reg (y : L) (hy : y ∈ cut d) : g ∈ (i z d y).range := by
    rcases chart z d y hy (b + ι c) with ⟨v,hv⟩|h
    · obtain ⟨q,hq,_⟩ := inverseUnit (i z d y) v (hc y hy v hv)
      exact ⟨q,hq.trans (congrArg Inv.inv hv)⟩
    exact h
  obtain ⟨q,hq⟩ := agree z d D full side g reg
  have e : i z d x (a + k z d x c) = b + ι c := by rw [map_add,scalarAt]
  obtain ⟨v,hv,uv⟩ := inverseUnit (i z d x) _ (hc x hx _ e)
  rw [e] at hv
  have ev := hq x hx rx v hv
  have nq : q ≠ 0 := fun eq => (residue_ne_zero_iff_isUnit v).mpr uv
    (by rw [ev,eq,map_zero])
  have atEach (y : L) (hy : y ∈ cut d) (ry : u ∈ (i z d y).range) :
      ∃ w, i z d y w = b + ι c ∧ residue (O y) w = down z d y q⁻¹ := by
    obtain ⟨m,hm⟩ := reg y hy
    have em := hq y hy ry m hm
    have um : IsUnit m := (residue_ne_zero_iff_isUnit m).mp
      (em.symm ▸ (map_ne_zero_iff _ (down z d y).injective).mpr nq)
    obtain ⟨w,hw,_⟩ := inverseUnit (i z d y) m um
    have one : m*w = 1 := inj z d y (by rw [map_mul,hw,mul_inv_cancel₀ (um.map _).ne_zero,map_one])
    refine ⟨w,by rw [hw,hm]; exact inv_inv _,?_⟩
    apply mul_left_cancel₀ ((residue_ne_zero_iff_isUnit m).mpr um)
    rw [← map_mul,one,map_one,em,← map_mul,mul_inv_cancel₀ nq,map_one]
  constructor
  · obtain ⟨w,hw,rw'⟩ := atEach x hx rx
    have eq : w = a + k z d x c := inj z d x (hw.trans e.symm)
    rw [eq,map_add] at rw'
    refine ⟨q⁻¹ - c,?_⟩
    rw [map_sub]
    exact eq_sub_of_add_eq rw'
  intro y hy ry
  obtain ⟨w,hw,_⟩ := atEach y hy ry
  exact ⟨w - k z d y c,by rw [map_sub,hw,scalarAt,add_sub_cancel_right]⟩


open TopologicalSpace
theorem centers (x y : L) (hy : y ∈ cut d)
    (le : (i z d x).range ≤ (i z d y).range) : x = y := by
  let a : z.y.G.X := l x
  let b : z.y.G.X := l y
  have contains (r : O a) : atField z.y a r ∈ (atField z.y b).range := by
    obtain ⟨v,hv⟩ := le (show atField z.y a r ∈ (i z d x).range from ⟨_,image z d x r⟩)
    exact ⟨(loc z d y).symm v,hv⟩
  obtain ⟨u,hu⟩ := R27Marks69.liftInto z.y b (atField z.y a) contains
  have dom := Chart.dominant (atField z.y b) (atField_inj z.y b)
  have e : z.y.G.X.fromSpecStalk b = spMap u ≫ z.y.G.X.fromSpecStalk a := by
    apply ext_of_isDominant_of_isSeparated z.y.G.π (R27Smooth62.ratUnique _ _) (spMap (atField z.y b))
    rw [← Category.assoc (spMap (atField z.y b)) (spMap u),Chart.specComp,hu,
      R27Marks69.genericMap,R27Marks69.genericMap]
  have sp : b ⤳ a := by
    change b ∈ {v | v ⤳ a}
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨spMap u (IsLocalRing.closedPoint (O b)),
      (congrArg (fun g : sp (O b) ⟶ z.y.G.X => g (IsLocalRing.closedPoint (O b))) e.symm).trans
        Scheme.fromSpecStalk_closedPoint⟩
  have := (projected (P) d.map).1
  have sp' : y ⤳ x := (l).isEmbedding.isInducing.specializes_iff.mp sp
  exact Set.mem_singleton_iff.mp (sp'.mem_closed (cutClosed d y hy) (Set.mem_singleton _))

local notation "J" => LeafPoint (P) d.map

include D in
theorem oneChart (full : ∀ a : F, IsAlgebraic ℚ⟮p.q⟯ a ↔ a ∈ ℚ⟮d.t⟯)
    {u : F} (side : Side z d u) (v w : J)
    (hv : supp d v ∈ cut d) (hw : supp d w ∈ cut d)
    (rv : u ∈ (i z d (supp d v)).range) (rw' : u ∈ (i z d (supp d w)).range) :
    v = w := by
  obtain ⟨x,e,rfl⟩ := liftAll d v
  obtain ⟨y,g,rfl⟩ := liftAll d w
  rw [liftSupp] at hv hw rv rw'
  have recov := recover z d D full side x hv rv
  have eq : x = y := centers z d x y hw (by
    rintro _ ⟨a,rfl⟩
    exact (recov a).2 y hw rw')
  subst y
  let _ := (res d x).toAlgebra
  have onto : Function.Surjective (res d x) := by
    intro t
    obtain ⟨a,ha⟩ := residue_surjective (R := O x) (show ResidueField (O x) from t)
    obtain ⟨c,hc⟩ := (recov a).1
    exact ⟨c,(scalarRes z d x c).symm.trans (hc.symm.trans ha)⟩
  have same : e = g := by
    apply AlgHom.ext
    intro t
    obtain ⟨c,rfl⟩ := onto t
    exact (e.commutes c).trans (g.commutes c).symm
  rw [same]

end Recover


section Count
variable (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    (d : Connected.Data p (pencil target z))
local notation "P" => pencil target z
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "ι" => Connected.embed d.t d.tr
local notation "J" => LeafPoint (P) d.map

/-- Direct geometric count. Each chart has at most one marked geometric
point, including the residue embedding. This uses no rationality premise. -/
theorem geometricBound (h : Numerical p) (units : UnitsOnLeaf p h d)
    (reg : R27Classification58.Regular f)
    (full : ∀ a : F, IsAlgebraic ℚ⟮p.q⟯ a ↔ a ∈ ℚ⟮d.t⟯) :
    Connected.hits d + Connected.infinity d ≤ 2 := by
  obtain ⟨D,eig⟩ := operator z d h units reg full
  obtain ⟨left,right⟩ := sides z d D reg eig
  let w := inc (f - (z.fixed.r:R))
  let b := fun x : L => decide (w ∈ (i z d x).range)
  have same (x y : J) (hx : supp d x ∈ cut d) (hy : supp d y ∈ cut d)
      (eq : b (supp d x) = b (supp d y)) : x = y := by
    have iff : w ∈ (i z d (supp d x)).range ↔ w ∈ (i z d (supp d y)).range := by
      exact decide_eq_decide.mp eq
    by_cases r : w ∈ (i z d (supp d x)).range
    · exact oneChart z d D full left x y hx hy r (iff.mp r)
    exact oneChart z d D full right x y hx hy ((chart z d _ hx w).resolve_left r)
      ((chart z d _ hy w).resolve_left (mt iff.mpr r))
  let H := {x : J // LevelPoint (P) d.map x}
  let B := {x : J // BoundaryPoint (P) d.map x}
  let point : H ⊕ B → J := Sum.elim Subtype.val Subtype.val
  have ok (x : H ⊕ B) : supp d (point x) ∈ cut d := by
    cases x with
    | inl v => exact ((levelIff d v.val).mp v.property).1
    | inr v => exact ((boundaryIff d v.val).mp v.property).1
  have inj : Function.Injective (fun x : H ⊕ B => b (supp d (point x))) := by
    intro x y e
    have eq := same _ _ (ok x) (ok y) e
    cases x <;> cases y
    · exact congrArg Sum.inl (Subtype.ext eq)
    · rename_i u v
      change u.val = v.val at eq
      exact (separateMarks (P) d.map v.val v.property (eq ▸ u.property)).elim
    · rename_i u v
      change u.val = v.val at eq
      exact (separateMarks (P) d.map u.val u.property (eq.symm ▸ v.property)).elim
    exact congrArg Sum.inr (Subtype.ext eq)
  have : Finite H := (weighted d).1.1
  have : Finite B := (weighted d).2.1
  have bnd := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_sum] at bnd
  exact bnd.trans (by simp)

end Count

theorem lower (z : Reached U) {p : R27Transverse67.Pair z.fixed} (h : Numerical p)
    (W : Stage p (pencil target z) h) (units : UnitsOnLeaf p h W.d)
    (reg : R27Classification58.Regular f) : Lower W.d h W.ep := by
  have b := geometricBound z W.d h units reg W.full
  unfold Lower
  rw [W.moving.2,← W.degreeHit,← W.degreeBoundary]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)

theorem work : Freeze.Target := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb p h free stage units
  exact lower z h (Classical.choice stage) units (domainRegular f _ ns)

end R27LogBound73
end
