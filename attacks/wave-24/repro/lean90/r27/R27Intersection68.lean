import R27Transverse67Incidence
import R27Composed67

noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000

namespace R27Intersection68
open IsLocalRing
variable {f : R} {Y : Seat59.Fixed f} (p : R27Transverse67.Pair Y)
/-! Divisors on the actual surface. The coefficient is a unit times a
regular function on a neighbourhood, with no choice of rational point. -/

theorem ofGenerator {X : Scheme.{0}} {M : X.Modules} {U : X.Opens} (b : StalkCoordinates M)
    (w : Γ(M,U)) (x : X) (hx : x ∈ U) (h : OAI.NumberTheory.Vojta.Generates M w x hx) :
    IsUnit (b x (germ M w x hx)) := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
    (show (b x).symm 1 ∈ Submodule.span (O x) {germ M w x hx} by rw [h]; trivial)
  have e := congrArg (b x) hr
  rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul] at e
  exact isUnit_of_dvd_one ⟨r,by rw [mul_comm,e]⟩

variable (B : R27Transverse67.Frame p) (u : Sec Y p.m)

theorem display (x : Y.G.X) :
    ∃ U : Y.G.X.Opens, ∃ i : U ≤ Y.C.frames.U x, x ∈ U ∧ ∃ a : Γ(Y.G.X,U),
      ∀ y (hy : y ∈ U), localRead p B u y = (Y.G.X.presheaf.germ U y hy).hom a *
        (Y.C.frames.basis y (germ Y.bundle (Y.C.frames.t x) y (i hy))) ^ p.m := by
  let F := Y.C.frames
  let M := tensorPow Y.bundle p.m
  let w := Seat58.powerSec Y.bundle (F.t x) p.m
  have unit (y : Y.G.X) (hy : y ∈ F.U x) : IsUnit (B.β y (germ M w y hy)) :=
    (B.pure _ _ _ _).symm ▸ (ofGenerator F.basis (F.t x) y hy (F.gen x y hy)).pow p.m
  have gen : OAI.NumberTheory.Vojta.Generates M w x (F.mem x) := by
    apply top_unique
    intro z _
    obtain ⟨r,hr⟩ := (show B.β x (germ M w x (F.mem x)) ∣ B.β x z from (unit x (F.mem x)).dvd)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r,(B.β x).injective ?_⟩
    rw [map_smul,smul_eq_mul,mul_comm,← hr]
  obtain ⟨U,i,k,hx,a,ea⟩ := EndCharts64.spreadScalar M w u x (F.mem x) trivial gen
  refine ⟨U,i,hx,a,fun y hy => ?_⟩
  rw [← B.pure]
  unfold localRead
  have h := congrArg (fun t : Γ(M,U) => germ M t y hy) ea
  change germ M _ y hy = germ M _ y hy at h
  unfold germ at h
  erw [M.presheaf.germ_res_apply (homOfLE k) y hy u,
    M.val.germ_smul (R := Y.G.X.presheaf) y U hy _ _,
    M.presheaf.germ_res_apply (homOfLE i) y hy w] at h
  exact (congrArg (B.β y) h).trans (map_smul (B.β y) _ _)

theorem coordinates (x : Y.G.X) :
    ∃ U : Y.G.X.Opens, x ∈ U ∧ ∃ a : Γ(Y.G.X,U),
      ∀ y (hy : y ∈ U), ∃ c : O y, IsUnit c ∧
        localRead p B u y = (Y.G.X.presheaf.germ U y hy).hom a * c := by
  obtain ⟨U,i,hx,t,e⟩ := display p B u x
  refine ⟨U,hx,t,fun y hy => ⟨_,?_,e y hy⟩⟩
  exact (ofGenerator Y.C.frames.basis _ y (i hy) (Y.C.frames.gen x y _)).pow _

attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper

theorem zeroIff (x : Y.G.X) :
    localRead p B u x = 0 ↔ localRead p B u (genericPoint Y.G.X) = 0 := by
  obtain ⟨U,hx,a,h⟩ := coordinates p B u x
  have he := (genericPoint_specializes x).mem_open U.isOpen hx
  obtain ⟨c,hc,ec⟩ := h x hx
  obtain ⟨d,hd,ed⟩ := h _ he
  rw [ec,ed,mul_eq_zero,mul_eq_zero,or_iff_left hc.ne_zero,or_iff_left hd.ne_zero,
    (map_eq_zero_iff _ (germ_injective_of_isIntegral _ _ hx)),
    (map_eq_zero_iff _ (germ_injective_of_isIntegral _ _ he))]

theorem nowhereZeroGerm (h : read Y p.m u ≠ 0) (x : Y.G.X) :
    localRead p B u x ≠ 0 := by
  intro z
  have e : u = 0 := by
    apply EndCharts64.germ_ext
    intro y hy
    have v := (zeroIff p B u y).mpr ((zeroIff p B u x).mp z)
    apply (B.β y).injective
    unfold germ
    rw [map_zero,map_zero]
    exact v
  apply h
  rw [e]
  exact map_zero (Y.C.E.read p.m)

theorem badClosed : IsClosed {x : Y.G.X | ¬ IsUnit (localRead p B u x)} := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U,hxU,a,h⟩ := coordinates p B u x
  refine ⟨_,?_,(Y.G.X.basicOpen a).isOpen,?_⟩
  · intro y hy
    have hyU := Y.G.X.basicOpen_le a hy
    obtain ⟨c,hc,ec⟩ := h y hyU
    exact not_not.mpr (ec.symm ▸ ((Y.G.X.mem_basicOpen a y hyU).mp hy).mul hc)
  obtain ⟨c,_,ec⟩ := h x hxU
  have hu : IsUnit (localRead p B u x) := not_not.mp hx
  rw [ec] at hu
  exact (Y.G.X.mem_basicOpen a x hxU).mpr (isUnit_of_mul_isUnit_left hu)

open TopologicalSpace in
theorem finiteCurves (S : Set Y.G.X) (cl : IsClosed S) (proper : genericPoint Y.G.X ∉ S) :
    {x : R27Transverse67.Curve Y | x.val ∈ S}.Finite := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.G.π
  have := (isNoetherian_iff Y.G.X).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian Y.G.π,inferInstance⟩
  have : NoetherianSpace Y.G.X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  have : NoetherianSpace ↥S := Topology.IsInducing.subtypeVal.noetherianSpace
  let I := ↥(irreducibleComponents ↥S)
  have : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let Z (i : I) : Set Y.G.X := Subtype.val '' i.val
  have ir (i : I) : IsIrreducible (Z i) := i.property.1.image Subtype.val continuous_subtype_val.continuousOn
  have closed (i : I) : IsClosed (Z i) :=
    cl.isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents _ i.property)
  let g (i : I) := (ir i).genericPoint
  have gg (i : I) : IsGenericPoint (g i) (Z i) := (ir i).isGenericPoint_genericPoint (closed i)
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply (Set.finite_range g).subset
  rintro _ ⟨x,hx,rfl⟩
  let z : ↥S := ⟨x.val,hx⟩
  let i : I := ⟨_,irreducibleComponent_mem_irreducibleComponents z⟩
  have le : x.val ≤ g i := Scheme.le_iff_specializes.mpr
    ((gg i).specializes ⟨z,mem_irreducibleComponent,rfl⟩)
  refine ⟨i,((Scheme.le_iff_specializes.mp le).antisymm (Scheme.le_iff_specializes.mp ?_)).eq⟩
  by_contra h
  have step := Order.coheight_add_one_le (lt_of_le_not_ge le h)
  have height : Order.coheight x.val = 1 := WithBot.coe_eq_coe.mp
    ((ringKrullDim_stalk_eq_coheight x.val).symm.trans x.property)
  rw [height] at step
  have mx := Order.coheight_eq_zero.mp (show Order.coheight (g i) = 0 by
    by_contra ne
    have : (1:ℕ∞) + 1 ≤ 1 := (add_le_add_left (Order.one_le_iff_ne_zero.mpr ne) 1).trans step
    norm_num at this)
  have e := ((Scheme.le_iff_specializes.mp
    (mx (Scheme.le_iff_specializes.mpr (genericPoint_specializes (g i))))).antisymm
      (genericPoint_specializes _)).eq
  obtain ⟨z,_,eq⟩ := (gg i).mem
  exact proper ((eq.trans e) ▸ z.property)

theorem dvr {A : Type} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    (dim : ringKrullDim A = 1) : IsDiscreteValuationRing A := by
  have d := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans dim
  have r : (maximalIdeal A).spanFinrank = 1 := by exact_mod_cast d
  obtain ⟨gen,ne⟩ := (Submodule.spanFinrank_eq_one_iff _).mp r
  exact ((IsDiscreteValuationRing.TFAE _ (mt isField_iff_maximalIdeal_eq.mp ne)).out 1 5).mpr gen

theorem orders (h : read Y p.m u ≠ 0) : ∃ a : Effective Y, OrdersAt p B u a := by
  have ord (x : R27Transverse67.Curve Y) :
      ∃ n : ℕ, Ideal.span {localRead p B u x.val} = maximalIdeal (O x.val) ^ n := by
    have := Extension.regularSurface Y x.val
    have D := dvr x.property
    have all : ∀ I : Ideal (O x.val), I ≠ ⊥ → ∃ n : ℕ, I = maximalIdeal (O x.val) ^ n :=
      ((IsDiscreteValuationRing.TFAE (O x.val) (IsDiscreteValuationRing.not_isField _)).out 1 7).mp D
    exact all _ (mt Ideal.span_singleton_eq_bot.mp (nowhereZeroGerm p B u h _))
  choose n hn using ord
  have ng : IsUnit (localRead p B u (genericPoint Y.G.X)) :=
    isUnit_iff_ne_zero.mpr (nowhereZeroGerm p B u h _)
  have fin : (Function.support n).Finite := by
    apply (finiteCurves _ (badClosed p B u) (not_not.mpr ng)).subset
    intro x hx hu
    have e := (hn x).symm.trans (Ideal.span_singleton_eq_top.mpr hu)
    have := Extension.regularSurface Y x.val
    have := dvr x.property
    have v := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (O x.val) (n x)
    rw [e,Module.length_eq_zero] at v
    exact hx (by exact_mod_cast v.symm)
  exact ⟨Finsupp.ofSupportFinite n fin,hn⟩

theorem simultaneous (p : R27Transverse67.Pair Y) :
    ∃ (B : R27Transverse67.Frame p) (a b : Effective Y), OrdersAt p B p.u a ∧ OrdersAt p B p.v b := by
  obtain ⟨B⟩ := Y.C.equations.tensor.powers Y.C.frames.basis p.m
  obtain ⟨a,ha⟩ := orders p B p.u p.un
  obtain ⟨b,hb⟩ := orders p B p.v p.vn
  exact ⟨B,a,b,ha,hb⟩

/-! The sum of the two colon ideals is invariant under cancellation of
any nonzero common factor. It is defined without choosing local gcds. -/
section Residual
variable {A : Type} [CommRing A]

def residual (a b : A) : Ideal A := Ideal.span {r : A | a ∣ r * b ∨ b ∣ r * a}

theorem cancel [IsDomain A] {d : A} (nd : d ≠ 0) (a b : A) :
    residual (d * a) (d * b) = residual a b := by
  unfold residual
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq,mul_left_comm r d,mul_dvd_mul_iff_left nd]

theorem residualEq [DecompositionMonoid A] {a b : A} (rel : IsRelPrime a b) :
    residual a b = Ideal.span {a,b} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro r h
    rcases h with l|l
    · exact Ideal.mem_of_dvd _ (rel.dvd_of_dvd_mul_right l) (Ideal.subset_span (by simp))
    exact Ideal.mem_of_dvd _ (rel.symm.dvd_of_dvd_mul_right l) (Ideal.subset_span (by simp))
  apply Ideal.span_mono
  rintro r (rfl|h)
  · exact Or.inl (dvd_mul_right _ _)
  rw [Set.mem_singleton_iff.mp h]
  exact Or.inr (dvd_mul_right _ _)

theorem properIff [IsLocalRing A] (a b : A) :
    residual a b ≠ ⊤ ↔ ¬(a ∣ b ∨ b ∣ a) := by
  constructor
  · intro ht h
    exact ht ((Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (show a ∣ 1*b ∨ b ∣ 1*a by simpa using h)))
  intro h ht
  have sub : residual a b ≤ maximalIdeal A := by
    apply Ideal.span_le.mpr
    intro r hr
    change ¬ IsUnit r
    intro u
    apply h
    rcases hr with l|l
    · exact Or.inl (l.trans (by simpa using mul_dvd_mul (show r ∣ 1 from u.dvd) (dvd_refl b)))
    exact Or.inr (l.trans (by simpa using mul_dvd_mul (show r ∣ 1 from u.dvd) (dvd_refl a)))
  exact (maximalIdeal.isMaximal A).ne_top (top_unique (ht ▸ sub))

/-- Clearing a single denominator witnesses that the corresponding prime
does not contain the residual ideal. -/
theorem avoidsPrime [IsDomain A] (P : Ideal A) [P.IsPrime] (a b : A)
    (cmp : let i := algebraMap A (Localization.AtPrime P)
           i a ∣ i b ∨ i b ∣ i a) : ¬residual a b ≤ P := by
  let i := algebraMap A (Localization.AtPrime P)
  have clear (u v : A) (h : i u ∣ i v) : ∃ r : A, r ∉ P ∧ u ∣ r * v := by
    obtain ⟨c,eq⟩ := h
    obtain ⟨⟨w,s⟩,hw⟩ := IsLocalization.surj P.primeCompl c
    change c * i s.val = i w at hw
    refine ⟨_,s.property,w,IsLocalization.injective (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors ?_⟩
    change i (s.val * v) = i (u * w)
    rw [map_mul,map_mul,eq,← hw]
    ring
  intro le
  rcases cmp with h|h
  · obtain ⟨r,n,d⟩ := clear a b h
    exact n (le (Ideal.subset_span (Or.inl d)))
  obtain ⟨r,n,d⟩ := clear b a h
  exact n (le (Ideal.subset_span (Or.inr d)))

theorem colength [IsNoetherianRing A] (J : Ideal A) (proper : J ≠ ⊤)
    (support : ∀ P : Ideal A, P.IsPrime → J ≤ P → P.IsMaximal) :
    0 < Module.length A (A ⧸ J) ∧ Module.length A (A ⧸ J) < ⊤ := by
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr proper
  refine ⟨Module.length_pos,?_⟩
  have art : IsArtinianRing (A ⧸ J) := by
    rw [isArtinianRing_iff_krullDimLE_zero,Ring.krullDimLE_zero_iff]
    intro P hp
    let q := Ideal.Quotient.mk J
    have mx := support (P.comap q) (Ideal.comap_isPrime q P) (by
      intro x hx
      change q x ∈ P
      rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact P.zero_mem)
    apply Ideal.isMaximal_iff.mpr
    refine ⟨(Ideal.isMaximal_iff.mp mx).1 ∘ ?_,?_⟩
    · intro h
      change q 1 ∈ P
      rwa [map_one]
    intro K x le hx mem
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    have e : q 1 ∈ K := (Ideal.isMaximal_iff.mp mx).2 (K.comap q) a
      (Ideal.comap_mono le) hx mem
    rwa [map_one] at e
  rw [Module.length_eq_of_surjective (R := A ⧸ J) (S := A) Ideal.Quotient.mk_surjective]
  exact lt_top_iff_ne_top.mpr (Module.length_ne_top_iff.mpr ((isArtinianRing_iff_isFiniteLength _).mp art))

end Residual

theorem compareAbove (x y : Y.G.X) (lt : x < y) (a b : O y) : a ∣ b ∨ b ∣ a := by
  have eq := Y.C.dim
  rw [Origin62.dimStalk] at eq
  have dim : (Order.coheight x : WithBot ℕ∞) ≤ 2 :=
    (ringKrullDim_stalk_eq_coheight x).symm.le.trans
      ((le_iSup (fun z : Y.G.X => ringKrullDim (O z)) x).trans eq.le)
  have up : Order.coheight x ≤ 2 := WithBot.coe_le_coe.mp dim
  have one : Order.coheight y ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans up)
  by_cases z : Order.coheight y = 0
  · have e : y = genericPoint Y.G.X :=
      ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp z)
        (Scheme.le_iff_specializes.mpr (genericPoint_specializes y)))).antisymm
          (genericPoint_specializes _)).eq
    subst y
    by_cases ha : a = 0
    · exact Or.inr (ha ▸ dvd_zero _)
    exact Or.inl (isUnit_iff_ne_zero.mpr ha).dvd
  have := Extension.regularSurface Y y
  have dimY : ringKrullDim (O y) = 1 :=
    (ringKrullDim_stalk_eq_coheight y).trans
      (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
        (one.antisymm (Order.one_le_iff_ne_zero.mpr z)))
  have D := dvr dimY
  have : ValuationRing (O y) :=
    ((IsDiscreteValuationRing.TFAE _ (IsDiscreteValuationRing.not_isField _)).out 1 2).mp D
  obtain ⟨c,h|h⟩ := ValuationRing.cond a b
  · exact Or.inl ⟨c,h.symm⟩
  exact Or.inr ⟨c,h.symm⟩

theorem closedSupport (x : Y.G.X) (a b : O x) (P : Ideal (O x)) (hp : P.IsPrime)
    (le : residual a b ≤ P) : P.IsMaximal := by
  by_contra n
  let z : PrimeSpectrum (O x) := ⟨P,hp⟩
  let j := Y.G.X.fromSpecStalk x
  have lt : x < j z := by
    have sp : j z ⤳ x := by
      change j z ∈ {y | y ⤳ x}
      rw [← show Set.range j = {y | y ⤳ x} from Scheme.range_fromSpecStalk]
      exact ⟨z,rfl⟩
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) fun h => n ?_
    have e := (sp.antisymm (Scheme.le_iff_specializes.mp h)).eq
    have hz := j.isEmbedding.injective (e.trans Scheme.fromSpecStalk_closedPoint.symm)
    have same : P = maximalIdeal (O x) := congrArg PrimeSpectrum.asIdeal hz
    rw [same]
    infer_instance
  apply avoidsPrime P a b _ le
  let e := (Spec.stalkIso (.of (O x)) z).commRingCatIsoToRingEquiv
  let φ : O (j z) →+* Localization.AtPrime P := e.toRingHom.comp (j.stalkMap z).hom
  have sur : Function.Surjective φ := e.surjective.comp (SurjectiveOnStalks.stalkMap_surjective j z)
  let i := algebraMap (O x) (Localization.AtPrime P)
  obtain ⟨u,hu⟩ := sur (i a)
  obtain ⟨v,hv⟩ := sur (i b)
  change i a ∣ i b ∨ i b ∣ i a
  rw [← hu,← hv]
  exact (compareAbove x (j z) lt u v).imp (map_dvd φ) (map_dvd φ)

theorem localLength (x : Y.G.X) (bad : ¬PrincipalPair p B x) :
    let J := residual (localRead p B p.u x) (localRead p B p.v x)
    0 < Module.length (O x) (O x ⧸ J) ∧ Module.length (O x) (O x ⧸ J) < ⊤ := by
  have := Extension.regularSurface Y x
  exact colength _ ((properIff _ _).mpr bad) (closedSupport x _ _)

/-! A directional failure of divisibility persists at a height-one point.
The two parameter calculation is essential here. A general nonunit need
not cut out a residual component of the correct member. -/
section Saturation
variable {A : Type} [CommRing A] [IsDomain A]

def den (a b : A) : Ideal A where
  carrier := {r | a ∣ r * b}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change a ∣ (x+y)*b
    rw [add_mul]
    exact dvd_add hx hy
  smul_mem' := by
    intro r x h
    change a ∣ r*x*b
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right h _

theorem avoidPower {u v w : A} (hu : Prime u) (ne : ¬u ∣ v) (m : ℕ) (h : u^m ∣ v*w) :
    u^m ∣ w := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    rw [pow_succ'] at h
    obtain ⟨c,rfl⟩ := (hu.dvd_or_dvd ((dvd_mul_right _ _).trans h)).resolve_left ne
    rw [mul_left_comm v u,mul_dvd_mul_iff_left hu.ne_zero] at h
    rw [pow_succ',mul_dvd_mul_iff_left hu.ne_zero]
    exact ih h

theorem punctured [IsNoetherianRing A] [IsLocalRing A] (dim : ringKrullDim A = 2)
    {u v : A} (gen : maximalIdeal A = Ideal.span {u,v}) {a b : A} (hn : a ≠ 0)
    (bad : ¬a ∣ b) : ∃ P : Ideal A, P.IsPrime ∧ ¬P.IsMaximal ∧ den a b ≤ P := by
  by_contra! h
  have sub : maximalIdeal A ≤ (den a b).radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro P ⟨le,hp⟩
    exact (eq_maximalIdeal (by by_contra n; exact h P hp n le)).ge
  obtain ⟨m,c,hc⟩ := sub (show u ∈ maximalIdeal A by rw [gen]; exact Ideal.subset_span (by simp))
  obtain ⟨n,d,hd⟩ := sub (show v ∈ maximalIdeal A by rw [gen]; exact Ideal.subset_span (by simp))
  change u ^ m * b = a * c at hc
  change v ^ n * b = a * d at hd
  have prime := (Ideal.span_singleton_prime (Successor63.regular_pair dim gen).1).mp
    (Successor63.branch_prime dim gen)
  have rel : v^n*c = u^m*d := by
    apply mul_left_cancel₀ hn
    rw [mul_left_comm a (v^n),← hc,mul_left_comm a (u^m),← hd,mul_left_comm]
  obtain ⟨t,ht⟩ := avoidPower prime (Successor63.not_power dim gen n) m
    (show u^m ∣ v^n*c from ⟨_,rel⟩)
  rw [ht,mul_left_comm] at hc
  exact bad ⟨t,mul_left_cancel₀ (pow_ne_zero m prime.ne_zero) hc⟩

end Saturation

theorem upper (x : Y.G.X) : Order.coheight x ≤ 2 := by
  have eq := Y.C.dim
  rw [Origin62.dimStalk] at eq
  exact WithBot.coe_le_coe.mp ((ringKrullDim_stalk_eq_coheight x).symm.le.trans
    ((le_iSup (fun z : Y.G.X => ringKrullDim (O z)) x).trans eq.le))

theorem two (x : Y.G.X) (bad : ¬PrincipalPair p B x) : ringKrullDim (O x) = 2 := by
  have step : 2 ≤ Order.coheight x := by
    by_contra! lower
    have up : Order.coheight x ≤ 1 := Order.le_of_lt_add_one lower
    by_cases z : Order.coheight x = 0
    · have e : x = genericPoint Y.G.X :=
        ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp z)
          (Scheme.le_iff_specializes.mpr (genericPoint_specializes x)))).antisymm
            (genericPoint_specializes _)).eq
      subst x
      exact bad (Or.inl (isUnit_iff_ne_zero.mpr (nowhereZeroGerm p B p.u p.un _)).dvd)
    have := Extension.regularSurface Y x
    have dim : ringKrullDim (O x) = 1 := (ringKrullDim_stalk_eq_coheight x).trans
      (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
        (up.antisymm (Order.one_le_iff_ne_zero.mpr z)))
    have D := dvr dim
    have : ValuationRing (O x) :=
      ((IsDiscreteValuationRing.TFAE _ (IsDiscreteValuationRing.not_isField _)).out 1 2).mp D
    obtain ⟨c,h|h⟩ := ValuationRing.cond (localRead p B p.u x) (localRead p B p.v x)
    · exact bad (Or.inl ⟨c,h.symm⟩)
    exact bad (Or.inr ⟨c,h.symm⟩)
  exact (ringKrullDim_stalk_eq_coheight x).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) ((upper (Y := Y) x).antisymm step))

theorem parameters (x : Y.G.X) (dim : ringKrullDim (O x) = 2) :
    ∃ u v : O x, maximalIdeal (O x) = Ideal.span {u,v} := by
  have cr : ∃ (ι : Type) (_ : Finite ι) (z : ι → O x),
      Function.Injective z ∧ maximalIdeal (O x) = Ideal.span (Set.range z) ∧
      ringKrullDim (O x) = (Nat.card ι : WithBot ℕ∞) := by
    obtain ⟨ι,fi,z,inj,hz,hc,_⟩ := Y.C.crossing x
    exact ⟨ι,fi,z,inj,hz,hc⟩
  obtain ⟨ι,fi,z,_,hz,hc⟩ := cr
  have h2 : Nat.card ι = 2 := by exact_mod_cast hc.symm.trans dim
  let e := (Finite.equivFin ι).trans (finCongr h2)
  refine ⟨z (e.symm 0),z (e.symm 1),?_⟩
  rw [hz]
  congr 1
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨k,rfl⟩ := e.symm.surjective i
    fin_cases k <;> simp
  rintro (rfl|h)
  · exact ⟨_,rfl⟩
  exact ⟨_,(Set.mem_singleton_iff.mp h).symm⟩

section Transport
variable {X : Scheme.{0}} (x : X) (z : PrimeSpectrum (O x))

def atPrime : O (X.fromSpecStalk x z) →+* Localization.AtPrime z.asIdeal :=
  (Spec.stalkIso (.of (O x)) z).hom.hom.comp ((X.fromSpecStalk x).stalkMap z).hom

set_option maxHeartbeats 500000 in
theorem germAt {U : X.Opens} (hx : x ∈ U) (hy : X.fromSpecStalk x z ∈ U) (t : Γ(X,U)) :
    atPrime x z ((X.presheaf.germ U _ hy).hom t) =
      algebraMap (O x) (Localization.AtPrime z.asIdeal) ((X.presheaf.germ U x hx).hom t) := by
  let j := X.fromSpecStalk x
  have g : X.presheaf.germ U (j z) hy ≫ j.stalkMap z =
      X.presheaf.germ U x hx ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv ≫
      (Spec (X.presheaf.stalk x)).presheaf.germ ⊤ z trivial := by
    unfold j
    erw [Scheme.Hom.germ_stalkMap,Scheme.fromSpecStalk_app hx,Category.assoc,Category.assoc]
    erw [TopCat.Presheaf.germ_res]
  have e : X.presheaf.germ U (j z) hy ≫ j.stalkMap z ≫ (Spec.stalkIso (X.presheaf.stalk x) z).hom =
      X.presheaf.germ U x hx ≫ CommRingCat.ofHom (algebraMap (O x) (Localization.AtPrime z.asIdeal)) := by
    rw [← Category.assoc,g,← Spec.algebraMap_stalkIso_inv,Category.assoc,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) t

theorem strictAbove (n : ¬z.asIdeal.IsMaximal) : x < X.fromSpecStalk x z := by
  let j := X.fromSpecStalk x
  have sp : j z ⤳ x := by
    change j z ∈ {y | y ⤳ x}
    rw [← show Set.range j = {y | y ⤳ x} from Scheme.range_fromSpecStalk]
    exact ⟨z,rfl⟩
  refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) fun h => n ?_
  have e := (sp.antisymm (Scheme.le_iff_specializes.mp h)).eq
  have hz := j.isEmbedding.injective (e.trans Scheme.fromSpecStalk_closedPoint.symm)
  rw [hz]
  exact maximalIdeal.isMaximal _
end Transport

theorem associatedAt (x : Y.G.X) (z : PrimeSpectrum (O x)) :
    Associated (atPrime x z (localRead p B u (Y.G.X.fromSpecStalk x z)))
      (algebraMap (O x) (Localization.AtPrime z.asIdeal) (localRead p B u x)) := by
  obtain ⟨U,hx,t,h⟩ := coordinates p B u x
  have sp : Y.G.X.fromSpecStalk x z ⤳ x := by
    change Y.G.X.fromSpecStalk x z ∈ {y | y ⤳ x}
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨z,rfl⟩
  have hy := sp.mem_open U.isOpen hx
  obtain ⟨c,hc,ec⟩ := h x hx
  obtain ⟨d,hd,ed⟩ := h _ hy
  rw [ec,ed,map_mul,map_mul,germAt x z hx hy]
  exact (associated_mul_unit_right _ _ (hd.map _)).symm.trans (associated_mul_unit_right _ _ (hc.map _))

theorem obstruction (v : Sec Y p.m) (x : Y.G.X) (hu : read Y p.m u ≠ 0)
    (dim : ringKrullDim (O x) = 2) (nd : ¬ localRead p B u x ∣ localRead p B v x)
    {a b : Effective Y} (ha : OrdersAt p B u a) (hb : OrdersAt p B v b) :
    ∃ C : R27Transverse67.Curve Y, x < C.val ∧ b C < a C := by
  obtain ⟨r,s,gen⟩ := parameters (Y := Y) x dim
  have := Extension.regularSurface Y x
  obtain ⟨P,hP,nP,le⟩ := punctured dim gen (nowhereZeroGerm p B u hu x) nd
  let z : PrimeSpectrum (O x) := ⟨P,hP⟩
  let y := Y.G.X.fromSpecStalk x z
  let i := algebraMap (O x) (Localization.AtPrime P)
  have lt : x < y := strictAbove x z nP
  have ny : ¬localRead p B u y ∣ localRead p B v y := by
    intro dv
    have d := map_dvd (atPrime x z) dv
    have dd : i (localRead p B u x) ∣ i (localRead p B v x) :=
      (associatedAt p B v x z).dvd_iff_dvd_right.mp
        ((associatedAt p B u x z).dvd_iff_dvd_left.mp d)
    obtain ⟨c,eq⟩ := dd
    obtain ⟨⟨w,t⟩,hw⟩ := IsLocalization.surj P.primeCompl c
    change c * i t.val = i w at hw
    apply t.property
    apply le
    refine ⟨w, IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors ?_⟩
    change i (t.val * localRead p B v x) = i (localRead p B u x * w)
    rw [map_mul,map_mul,eq,← hw]
    ring
  have up : Order.coheight y ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans (upper (Y := Y) x))
  have lo : Order.coheight y ≠ 0 := by
    intro zero
    have e : y = genericPoint Y.G.X :=
      ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp zero)
        (Scheme.le_iff_specializes.mpr (genericPoint_specializes y)))).antisymm
          (genericPoint_specializes _)).eq
    rw [e] at ny
    exact ny (isUnit_iff_ne_zero.mpr (nowhereZeroGerm p B u hu _)).dvd
  let C : R27Transverse67.Curve Y := ⟨y,(ringKrullDim_stalk_eq_coheight y).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (up.antisymm (Order.one_le_iff_ne_zero.mpr lo)))⟩
  refine ⟨C,lt,lt_of_not_ge fun h => ny ?_⟩
  apply Ideal.span_singleton_le_span_singleton.mp
  change Ideal.span {localRead p B v C.val} ≤ Ideal.span {localRead p B u C.val}
  rw [hb C,ha C]
  exact Ideal.pow_le_pow_right h

/-! Distinct irreducible curves. At x use the prime of the local ring
whose image in X is the given generic point. The multiplicity uses the
length of the quotient by the sum, weighted by the actual residue degree. -/
abbrev Divisor (Y : Seat59.Fixed f) := R27Transverse67.Curve Y

theorem height (C : Divisor Y) : Order.coheight C.val = 1 :=
  WithBot.coe_eq_coe.mp ((ringKrullDim_stalk_eq_coheight C.val).symm.trans C.property)

variable (C D : Divisor Y)

theorem sameCurve (h : C.val ≤ D.val) : C = D := by
  by_cases k : D.val ≤ C.val
  · exact Subtype.ext ((Scheme.le_iff_specializes.mp k).antisymm (Scheme.le_iff_specializes.mp h)).eq
  have e := Order.coheight_add_one_le (lt_of_le_not_ge h k)
  rw [height,height] at e
  norm_num at e

theorem special (ne : C ≠ D) {x : Y.G.X} (hc : x ≤ C.val) (hd : x ≤ D.val) :
    IsClosed ({x} : Set Y.G.X) := by
  have lt : x < C.val := lt_of_le_not_ge hc (fun k => ne (sameCurve _ _ (k.trans hd)))
  have h := Order.coheight_add_one_le lt
  rw [height] at h
  apply isClosed_of_closure_subset
  intro y hy
  have sp := specializes_iff_mem_closure.mpr hy
  have le := Scheme.le_iff_specializes.mpr sp
  by_cases k : x ≤ y
  · exact (sp.antisymm (Scheme.le_iff_specializes.mp k)).eq.symm
  have l := (Order.coheight_add_one_le (lt_of_le_not_ge le k)).trans (upper (Y := Y) y)
  have : (1:ℕ∞)+1+1 ≤ 2 := (add_le_add_left h 1).trans l
  norm_num at this

open TopologicalSpace in
theorem meetingsFinite (ne : C ≠ D) : {x : Y.G.X | x ≤ C.val ∧ x ≤ D.val}.Finite := by
  let S : Set Y.G.X := {x | x ≤ C.val ∧ x ≤ D.val}
  have cl : IsClosed S := by
    have e : S = closure {C.val} ∩ closure {D.val} := by
      ext x
      simp only [S,Set.mem_ofPred_eq,Set.mem_inter_iff,Scheme.le_iff_specializes,
        specializes_iff_mem_closure]
    rw [e]
    exact isClosed_closure.inter isClosed_closure
  have := QuasiCompact.compactSpace_of_compactSpace Y.G.π
  have := (isNoetherian_iff Y.G.X).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian Y.G.π,inferInstance⟩
  have : NoetherianSpace Y.G.X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  have : NoetherianSpace ↥S := Topology.IsInducing.subtypeVal.noetherianSpace
  let I := ↥(irreducibleComponents ↥S)
  have : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let Z (i : I) : Set Y.G.X := Subtype.val '' i.val
  have ir (i : I) : IsIrreducible (Z i) := i.property.1.image Subtype.val continuous_subtype_val.continuousOn
  have closed (i : I) : IsClosed (Z i) :=
    cl.isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents _ i.property)
  let g (i : I) := (ir i).genericPoint
  have gg (i : I) : IsGenericPoint (g i) (Z i) := (ir i).isGenericPoint_genericPoint (closed i)
  apply (Set.finite_range g).subset
  intro x hx
  let z : ↥S := ⟨x,hx⟩
  let i : I := ⟨_,irreducibleComponent_mem_irreducibleComponents z⟩
  have hg : g i ∈ S := by
    obtain ⟨w,_,e⟩ := (gg i).mem
    exact e ▸ w.property
  have sp := (gg i).specializes (show x ∈ Z i from ⟨z,mem_irreducibleComponent,rfl⟩)
  exact ⟨i,(Set.mem_singleton_iff.mp
    (sp.mem_closed (special C D ne hg.1 hg.2) (Set.mem_singleton _))).symm⟩

def residueDegree (Y : Seat59.Fixed f) (x : Y.G.X) : ℕ :=
  letI := (Spec.preimage (Y.G.X.fromSpecResidueField x ≫ Y.G.π)).hom.toAlgebra
  Module.finrank ℚ (Y.G.X.residueField x)

theorem degreePos (x : Y.G.X) (cl : IsClosed ({x} : Set Y.G.X)) : 0 < residueDegree Y x := by
  have := LocallyOfFiniteType.jacobsonSpace Y.G.π
  have := isClosed_singleton_iff_locallyOfFiniteType.mp cl
  have e : IsFinite (Y.G.X.fromSpecResidueField x ≫ Y.G.π) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let φ := Spec.preimage (Y.G.X.fromSpecResidueField x ≫ Y.G.π)
  let := φ.hom.toAlgebra
  have ff : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp (by unfold φ; rwa [Spec.map_preimage])
  have : Module.Finite ℚ (Y.G.X.residueField x) := ff
  exact Module.finrank_pos

variable (x : Y.G.X)
theorem lifts (h : x ≤ C.val) :
    ∃ z : PrimeSpectrum (O x), Y.G.X.fromSpecStalk x z = C.val := by
  change C.val ∈ Set.range (Y.G.X.fromSpecStalk x)
  rw [Scheme.range_fromSpecStalk]
  exact Scheme.le_iff_specializes.mp h

def branch (C : Divisor Y) (x : Y.G.X) : Ideal (O x) :=
  if h : x ≤ C.val then (lifts C x h).choose.asIdeal else ⊤

theorem branchData (h : x ≤ C.val) :
    (branch C x).IsPrime ∧ ∀ P : Ideal (O x), ∀ hp : P.IsPrime,
      branch C x ≤ P → Y.G.X.fromSpecStalk x (⟨P,hp⟩ : PrimeSpectrum (O x)) ≤ C.val := by
  let z := (lifts C x h).choose
  rw [branch,dite_eq_left h]
  refine ⟨z.isPrime,fun P hp le => ?_⟩
  have sp := (PrimeSpectrum.le_iff_specializes z (⟨P,hp⟩ : PrimeSpectrum (O x))).mp le
  have e : Y.G.X.fromSpecStalk x z = C.val := (lifts C x h).choose_spec
  exact Scheme.le_iff_specializes.mpr (e ▸ sp.map (Y.G.X.fromSpecStalk x).continuous)

theorem properLocal (ne : C ≠ D) (hc : x ≤ C.val) (hd : x ≤ D.val) :
    let J := branch C x ⊔ branch D x
    0 < Module.length (O x) (O x ⧸ J) ∧ Module.length (O x) (O x ⧸ J) < ⊤ := by
  obtain ⟨pc,ac⟩ := branchData C x hc
  obtain ⟨pd,ad⟩ := branchData D x hd
  have := Extension.regularSurface Y x
  apply colength
  · exact (lt_of_le_of_lt (sup_le (le_maximalIdeal pc.ne_top) (le_maximalIdeal pd.ne_top))
      (maximalIdeal.isMaximal _).lt_top).ne
  intro P hp le
  obtain ⟨u,v⟩ := sup_le_iff.mp le
  let z : PrimeSpectrum (O x) := ⟨P,hp⟩
  have cl := special C D ne (ac P hp u) (ad P hp v)
  have sp : Y.G.X.fromSpecStalk x z ⤳ x := by
    change Y.G.X.fromSpecStalk x z ∈ {y | y ⤳ x}
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨z,rfl⟩
  have e : x = Y.G.X.fromSpecStalk x z :=
    Set.mem_singleton_iff.mp (sp.mem_closed cl (Set.mem_singleton _))
  by_contra n
  exact (strictAbove x z n).ne e

def contribution (C D : Divisor Y) (x : Y.G.X) : ℕ :=
  if x ≤ C.val ∧ x ≤ D.val then
    (Module.length (O x) (O x ⧸ (branch C x ⊔ branch D x))).toNat * residueDegree Y x
  else 0

def meet (C D : Divisor Y) : ℕ := ∑ᶠ x, contribution C D x

theorem meetSymm : meet C D = meet D C := by
  unfold meet
  congr 1
  funext y
  unfold contribution
  rw [sup_comm (branch C y) (branch D y)]
  simp only [and_comm]

theorem meetPos (ne : C ≠ D) (hc : x ≤ C.val) (hd : x ≤ D.val) : 0 < meet C D := by
  apply finsum_pos (fun i => Nat.zero_le _)
  · refine ⟨x,?_⟩
    rw [contribution,ite_eq_left ⟨hc,hd⟩]
    obtain ⟨pos,fin⟩ := properLocal C D x ne hc hd
    exact Nat.mul_pos (ENat.toNat_pos pos.ne' fin.ne) (degreePos x (special C D ne hc hd))
  apply (meetingsFinite C D ne).subset
  intro y hy
  change y ≤ C.val ∧ y ≤ D.val
  exact of_not_not (fun h => hy (by rw [contribution,ite_eq_right h]))

/- The diagonal is separated from the computed off-diagonal. -/
variable (d : Divisor Y → ℤ)
def entry (d : Divisor Y → ℤ) (C D : Divisor Y) : ℤ :=
  if C = D then d C else (meet C D : ℤ)

theorem entrySymm : entry d C D = entry d D C := by
  by_cases h : C = D
  · rw [h]
  simp only [entry,ite_eq_right h,ite_eq_right (Ne.symm h),meetSymm C D]

def dot (d : Divisor Y → ℤ) : Effective Y →+ Effective Y →+ ℤ where
  toFun A := {
    toFun := fun E => A.sum fun c m => E.sum fun e n => (m : ℤ)*n*entry d c e
    map_zero' := by simp
    map_add' := by
      intro E F
      rw [← Finsupp.sum_add]
      apply Finsupp.sum_congr
      intro i _
      apply Finsupp.sum_add_index'
      · simp
      intro e a b
      push_cast
      ring }
  map_zero' := by ext; simp
  map_add' := by
    intro A E
    apply AddMonoidHom.ext
    intro F
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.add_apply]
    apply Finsupp.sum_add_index'
    · simp
    intro c a b
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intros
    push_cast
    ring

theorem symm (A E : Effective Y) : dot d A E = dot d E A := by
  unfold dot
  simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [Finsupp.sum_comm]
  apply Finsupp.sum_congr
  intro e _
  apply Finsupp.sum_congr
  intro c _
  rw [mul_comm (E e : ℤ),entrySymm c e]

theorem different {A E : Effective Y} (sep : Apart A E)
    {c e : Divisor Y} (hc : c ∈ A.support) (he : e ∈ E.support) : c ≠ e := by
  rintro rfl
  exact (sep c).elim (Finsupp.mem_support_iff.mp hc) (Finsupp.mem_support_iff.mp he)

theorem proper (A E : Effective Y) (sep : Apart A E) : 0 ≤ dot d A E := by
  simp only [dot,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  apply Finsupp.sum_nonneg
  intro c hc
  apply Finsupp.sum_nonneg
  intro e he
  rw [entry,ite_eq_right (different sep hc he)]
  positivity

theorem atMeeting (A E : Effective Y) (sep : Apart A E)
    (hc : 0 < A C) (hd : 0 < E D) (xc : x ≤ C.val) (xd : x ≤ D.val) : 0 < dot d A E := by
  have c := Finsupp.mem_support_iff.mpr hc.ne'
  have e := Finsupp.mem_support_iff.mpr hd.ne'
  simp only [dot,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  apply Finsupp.sum_pos'
  · intro i hi
    apply Finsupp.sum_nonneg
    intro j hj
    rw [entry,ite_eq_right (different sep hi hj)]
    positivity
  refine ⟨C,c,Finsupp.sum_pos' (fun j hj => ?_) ⟨D,e,?_⟩⟩
  · rw [entry,ite_eq_right (different sep c hj)]
    positivity
  rw [entry,ite_eq_right (different sep c e)]
  have := meetPos C D x (different sep c e) xc xd
  positivity

theorem length {a b : Effective Y} (ha : OrdersAt p B p.u a) (hb : OrdersAt p B p.v b)
    (Z M N : Effective Y) (ea : a = M + Z) (eb : b = N + Z) (sep : Apart M N)
    (y : Y.G.X) (bad : ¬ PrincipalPair p B y) : 0 < dot d M N := by
  have dim := two p B y bad
  obtain ⟨c,hc,lc⟩ := obstruction p B p.u p.v y p.un dim (fun h => bad (.inl h)) ha hb
  obtain ⟨e,he,le⟩ := obstruction p B p.v p.u y p.vn dim (fun h => bad (.inr h)) hb ha
  rw [ea,eb,Finsupp.add_apply,Finsupp.add_apply] at lc le
  exact atMeeting c e y d M N sep (by omega) (by omega) hc.le he.le

/-- All off-diagonal terms are effective intersection numbers. -/
def away (A : Effective Y) (C : Divisor Y) : ℤ :=
  A.sum (fun i n => if i = C then 0 else (n : ℤ) * meet i C)

theorem column (A : Effective Y) :
    dot d A (Finsupp.single C 1) = away A C + (A C : ℤ)*d C := by
  have e : (A.sum fun i n => if i = C then (n : ℤ)*d C else 0) = (A C : ℤ)*d C := by
    rw [Finsupp.sum_ite_eq' A C (fun _ n => (n : ℤ)*d C)]
    by_cases h : A C = 0 <;> simp [Finsupp.mem_support_iff,h]
  rw [← e,away,← Finsupp.sum_add]
  simp only [dot,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  apply Finsupp.sum_congr
  intro c _
  rw [Finsupp.sum_single_index (by simp)]
  by_cases h : c = C <;> simp [entry,h]

def diff (a b : Effective Y) (C : Divisor Y) : ℤ := (a C : ℤ) - (b C : ℤ)
def gap (a b : Effective Y) (C : Divisor Y) : ℤ := away b C - away a C

/-- The zero coefficient case asks for equality, including on every
untouched curve. All nonzero coefficients require integral divisibility. -/
def Reciprocity (a b : Effective Y) : Prop := ∀ C, diff a b C ∣ gap a b C

def diagonal (a b : Effective Y) (d : Divisor Y → ℤ) (C : Divisor Y) : ℤ :=
  if diff a b C = 0 then d C else gap a b C / diff a b C

theorem linear {a b : Effective Y} (h : Reciprocity a b) (A : Effective Y) :
    dot (diagonal a b d) a A = dot (diagonal a b d) b A := by
  have e (i : Divisor Y) : diff a b i * diagonal a b d i = gap a b i := by
    unfold diagonal
    split
    next hz => simpa [hz] using (zero_dvd_iff.mp (hz ▸ h i : (0:ℤ) ∣ gap a b i)).symm
    next => exact Int.mul_ediv_cancel' (h i)
  have one (i : Divisor Y) :
      dot (diagonal a b d) a (Finsupp.single i 1) =
      dot (diagonal a b d) b (Finsupp.single i 1) := by
    rw [column,column]
    have u := e i
    unfold gap diff at u
    linear_combination u
  induction A using Finsupp.induction with
  | zero => rw [map_zero,map_zero]
  | single_add i n D _ _ ih =>
    have eq : Finsupp.single i n = n • (Finsupp.single i 1 : Effective Y) := by
      change (Finsupp.singleAddHom i : ℕ →+ Effective Y) n =
        n • (Finsupp.singleAddHom i : ℕ →+ Effective Y) 1
      rw [← map_nsmul,nsmul_eq_mul,mul_one,Nat.cast_id]
    rw [map_add,map_add,ih,eq,map_nsmul,map_nsmul,one]

theorem necessary {a b : Effective Y} (h : ∀ A, dot d a A = dot d b A) : Reciprocity a b := by
  intro i
  have e := h (Finsupp.single i 1)
  rw [column,column] at e
  refine ⟨d i,?_⟩
  unfold gap diff
  linear_combination -e

/-! Rational functions with prescribed poles, on this same X. -/
section Poles
open scoped nonZeroDivisors

abbrev FF (Y : Seat59.Fixed f) := ↥Y.G.X.functionField
abbrev atG (x : Y.G.X) := algebraMap (O x) Y.G.X.functionField

theorem atGinj (x : Y.G.X) : Function.Injective (atG (Y := Y) x) :=
  IsFractionRing.injective _ _

theorem atGerm {U : Y.G.X.Opens} (hx : x ∈ U) (t : Γ(Y.G.X,U)) :
    atG (Y := Y) x ((Y.G.X.presheaf.germ U x hx).hom t) =
      (Y.G.X.presheaf.germ U _ ((genericPoint_specializes x).mem_open U.isOpen hx)).hom t :=
  Y.G.X.presheaf.germ_stalkSpecializes_apply hx (genericPoint_specializes x) t

theorem fieldSpec {y : Y.G.X} (sp : y ⤳ x) (r : O x) :
    atG (Y := Y) y ((Y.G.X.presheaf.stalkSpecializes sp).hom r) = atG (Y := Y) x r := by
  obtain ⟨U,h,t,rfl⟩ := Y.G.X.presheaf.exists_germ_eq (x := x) r
  have e := Y.G.X.presheaf.germ_stalkSpecializes_apply h sp t
  exact (congrArg (atG (Y := Y) y) e).trans
    ((atGerm y (sp.mem_open U.isOpen h) t).trans (atGerm x h t).symm)

theorem primeSpec (z : PrimeSpectrum (O x)) (sp : Y.G.X.fromSpecStalk x z ⤳ x) (r : O x) :
    atPrime x z ((Y.G.X.presheaf.stalkSpecializes sp).hom r) =
      algebraMap (O x) (Localization.AtPrime z.asIdeal) r := by
  obtain ⟨U,h,t,rfl⟩ := Y.G.X.presheaf.exists_germ_eq (x := x) r
  exact (congrArg (atPrime x z) (Y.G.X.presheaf.germ_stalkSpecializes_apply h sp t)).trans
    (germAt x z h (sp.mem_open U.isOpen h) t)

def regularAt (x : Y.G.X) (q : FF Y) : Prop := ∃ t : O x, atG (Y := Y) x t = q

theorem atSmall (q : FF Y) (one : Order.coheight x ≤ 1)
    (h : ∀ C : Divisor Y, x ≤ C.val → regularAt C.val q) : regularAt x q := by
  by_cases z : Order.coheight x = 0
  · have e : x = genericPoint Y.G.X :=
      ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp z)
        (Scheme.le_iff_specializes.mpr (genericPoint_specializes x)))).antisymm
          (genericPoint_specializes _)).eq
    subst x
    refine ⟨q,?_⟩
    exact congrArg (fun l => (CommRingCat.Hom.hom l) q)
      (Y.G.X.presheaf.stalkSpecializes_refl (genericPoint Y.G.X))
  have dim : ringKrullDim (O x) = 1 := (ringKrullDim_stalk_eq_coheight x).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (one.antisymm (Order.one_le_iff_ne_zero.mpr z)))
  exact h ⟨x,dim⟩ le_rfl

/-- On this regular surface, height-one tests above a point suffice. -/
theorem extendAt (q : FF Y)
    (h : ∀ C : Divisor Y, x ≤ C.val → regularAt C.val q) : regularAt x q := by
  by_cases small : Order.coheight x ≤ 1
  · exact atSmall x q small h
  have dim : ringKrullDim (O x) = 2 :=
    (ringKrullDim_stalk_eq_coheight x).trans
      (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
        ((upper (Y := Y) x).antisymm (le_of_not_gt (fun l => small (Order.le_of_lt_add_one l)))))
  have := Extension.regularSurface Y x
  obtain ⟨b,a,ha,eq⟩ := IsFractionRing.div_surjective (O x) q
  have n := mem_nonZeroDivisors_iff_ne_zero.mp ha
  have e : atG (Y := Y) x b = q * atG (Y := Y) x a :=
    (div_eq_iff ((map_ne_zero_iff _ (atGinj x)).mpr n)).mp eq
  suffices da : a ∣ b by
    obtain ⟨r,rfl⟩ := da
    rw [map_mul,mul_comm] at e
    exact ⟨r,mul_right_cancel₀ ((map_ne_zero_iff _ (atGinj x)).mpr n) e⟩
  by_contra bad
  obtain ⟨r,s,gen⟩ := parameters (Y := Y) x dim
  obtain ⟨P,hP,nP,le⟩ := punctured dim gen n bad
  let z : PrimeSpectrum (O x) := ⟨P,hP⟩
  let y := Y.G.X.fromSpecStalk x z
  let i := algebraMap (O x) (Localization.AtPrime P)
  have lt : x < y := strictAbove x z nP
  have sp : y ⤳ x := Scheme.le_iff_specializes.mp lt.le
  have up : Order.coheight y ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans (upper (Y := Y) x))
  obtain ⟨t,ht⟩ := atSmall y q up (fun C hc => h C (lt.le.trans hc))
  let j := (Y.G.X.presheaf.stalkSpecializes sp).hom
  have same : j b = t * j a := by
    apply atGinj (Y := Y) y
    rw [map_mul,ht]
    exact (fieldSpec x sp b).trans (e.trans (congrArg (q * ·) (fieldSpec x sp a).symm))
  have ae : i b = atPrime x z t * i a :=
    (primeSpec x z sp b).symm.trans ((congrArg (atPrime x z) same).trans
      ((map_mul _ _ _).trans (congrArg (atPrime x z t * ·) (primeSpec x z sp a))))
  obtain ⟨⟨w,k⟩,hw⟩ := IsLocalization.surj P.primeCompl (atPrime x z t)
  change atPrime x z t * i k.val = i w at hw
  apply k.property
  apply le
  refine ⟨w, IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors ?_⟩
  change i (k.val * b) = i (a * w)
  rw [map_mul,map_mul,ae,← hw]
  ring

def poleBound (A : Effective Y) (n : ℕ) (q : FF Y) : Prop :=
  ∀ C : Divisor Y, ∀ t ∈ maximalIdeal (O C.val) ^ (n * A C), regularAt C.val (q * atG (Y := Y) C.val t)

theorem testPower {k n : ℕ} {a A : Effective Y} (ha : OrdersAt p B p.u a)
    (le : A ≤ k • a) {q : FF Y} (hq : poleBound A n q) {y : Y.G.X} {U : Y.G.X.Opens}
    (hy : y ∈ U) (t : Γ(Y.G.X,U))
    (assoc : ∀ z (hz : z ∈ U), Associated ((Y.G.X.presheaf.germ U z hz).hom t)
      (localRead p B p.u z)) :
    regularAt y (q * (atG (Y := Y) y ((Y.G.X.presheaf.germ U y hy).hom t))^(k*n)) := by
  apply extendAt
  intro c hc
  have h := (Scheme.le_iff_specializes.mp hc).mem_open U.isOpen hy
  let z := (Y.G.X.presheaf.germ U c.val h).hom t
  have mem : z ∈ maximalIdeal (O c.val) ^ a c := by
    rw [← ha c]
    exact Ideal.mem_span_singleton.mpr (assoc c.val h).symm.dvd
  have small : n * A c ≤ a c * (k*n) := by
    have l := le c
    rw [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] at l
    exact (Nat.mul_le_mul_left n l).trans_eq (by ring)
  have pw : z^(k*n) ∈ maximalIdeal (O c.val) ^ (n*A c) := by
    apply Ideal.pow_le_pow_right small
    rw [pow_mul]
    exact Ideal.pow_mem_pow mem _
  have e := hq c _ pw
  unfold z at e
  rw [map_pow,atGerm] at e
  rw [atGerm]
  exact e

abbrev basisAt (Y : Seat59.Fixed f) (j : ℕ) := Seat58.PowerBasis Y.C.frames.basis j

def coord {j : ℕ} (T : basisAt Y j) {U : Y.G.X.Opens}
    (v : Γ(tensorPow Y.bundle j,U)) (y : Y.G.X) (hy : y ∈ U) : FF Y :=
  atG (Y := Y) y (T.β y (germ _ v y hy))

theorem realize {j : ℕ} (T : basisAt Y j) (z : Y.G.X → FF Y)
    (h : ∀ y : Y.G.X, ∃ V : Y.G.X.Opens, y ∈ V ∧ ∃ s : Γ(tensorPow Y.bundle j,V),
      ∀ w (hw : w ∈ V), coord T s w hw = z w) :
    ∃ v : Sec Y j, ∀ y, coord T v y trivial = z y := by
  choose V hv s hs using h
  let M := tensorPow Y.bundle j
  let t (y : ↥(⊤ : Y.G.X.Opens)) := germ M (s y.val) y.val (hv y.val)
  have loc (y : ↥(⊤ : Y.G.X.Opens)) :
      ∃ W : Y.G.X.Opens, ∃ k : W ≤ ⊤, y.val ∈ W ∧
        ∃ a : Γ(M,W), ∀ w (hw : w ∈ W), germ M a w hw = t ⟨w,k hw⟩ := by
    refine ⟨V y.val,le_top,hv _,s y.val,fun w hw => ?_⟩
    exact (T.β w).injective (atGinj w ((hs y.val w hw).trans (hs w w (hv w)).symm))
  obtain ⟨v,hv'⟩ := EndCharts64.realizeByGerms M t loc
  refine ⟨v,fun y => ?_⟩
  exact (congrArg (fun r => atG (Y := Y) y (T.β y r)) (hv' y trivial)).trans (hs y y (hv y))

theorem multiplySection {k n : ℕ} {a A : Effective Y} (ha : OrdersAt p B p.u a)
    (le : A ≤ k • a) {q : FF Y} (hq : poleBound A n q) (T : basisAt Y (p.m*k*n)) :
    ∃ v : Sec Y (p.m*k*n), ∀ y, coord T v y trivial =
       q * (atG (Y := Y) y (localRead p B p.u y))^(k*n) := by
  apply realize
  intro y
  let F := Y.C.frames
  obtain ⟨U,i,hy,t,et⟩ := display p B p.u y
  have asc (w : Y.G.X) (hw : w ∈ U) :
      Associated ((Y.G.X.presheaf.germ U w hw).hom t) (localRead p B p.u w) := by
    rw [et w hw]
    exact associated_mul_unit_right _ _ ((ofGenerator F.basis (F.t y) w (i hw) (F.gen y w _)).pow _)
  obtain ⟨b,hb⟩ := testPower p B ha le hq hy t asc
  obtain ⟨V,hv,r,rfl⟩ := Y.G.X.presheaf.exists_germ_eq (x := y) b
  let W := V ⊓ U
  let l : W ≤ V := inf_le_left
  let m : W ≤ F.U y := inf_le_right.trans i
  let j := p.m*k*n
  let M := tensorPow Y.bundle j
  let c := (Y.G.X.presheaf.map (homOfLE l).op).hom r
  let w := Seat58.powerSec Y.bundle (F.t y) j
  let s := M.presheaf.map (homOfLE m).op w
  refine ⟨W,⟨hv,hy⟩,c • s,fun z hz => ?_⟩
  have hc : atG (Y := Y) z ((Y.G.X.presheaf.germ W z hz).hom c) =
      q * (atG (Y := Y) z ((Y.G.X.presheaf.germ U z hz.2).hom t))^(k*n) := by
    have er : (Y.G.X.presheaf.germ W z hz).hom c = (Y.G.X.presheaf.germ V z hz.1).hom r :=
      Y.G.X.presheaf.germ_res_apply (homOfLE l) z hz r
    rw [er,atGerm,atGerm]
    exact (atGerm y hv r).symm.trans (hb.trans (by rw [atGerm]))
  have hs : T.β z (germ M s z hz) = (F.basis z (germ Y.bundle (F.t y) z (m hz))) ^ j :=
    (congrArg (T.β z) (M.presheaf.germ_res_apply (homOfLE m) z hz w)).trans (T.pure _ _ _ _)
  change atG (Y := Y) z (T.β z (germ M (c • s) z hz)) = _
  have mul : germ M (c • s) z hz = (Y.G.X.presheaf.germ W z hz).hom c • germ M s z hz :=
    M.val.germ_smul (R := Y.G.X.presheaf) z W hz _ _
  rw [mul,map_smul,smul_eq_mul,hs,map_mul,hc,et z hz.2,map_mul,mul_pow]
  simp only [map_pow,← pow_mul,j,mul_assoc]
  rfl

/-- Rational structure from the given structure morphism. -/
def ratAt (Y : Seat59.Fixed f) (x : Y.G.X) : ℚ →+* O x :=
  (Y.G.X.presheaf.germ ⊤ x trivial).hom.comp
    (Y.G.π.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom)

abbrev rat (Y : Seat59.Fixed f) : Algebra ℚ (FF Y) :=
  (ratAt Y (genericPoint Y.G.X)).toAlgebra

attribute [local instance] rat

def poles (A : Effective Y) (n : ℕ) : Submodule ℚ (FF Y) where
  carrier := {q | poleBound A n q}
  zero_mem' := by
    intro i t _
    exact ⟨0,by simp⟩
  add_mem' := by
    intro q r hq hr i t ht
    obtain ⟨v,hv⟩ := hq i t ht
    obtain ⟨w,hw⟩ := hr i t ht
    exact ⟨v+w,by rw [map_add,hv,hw,add_mul]⟩
  smul_mem' := by
    intro c q hq i t ht
    obtain ⟨v,hv⟩ := hq i t ht
    have e : atG (Y := Y) i.val (ratAt Y i.val c) = algebraMap ℚ (FF Y) c :=
      atGerm i.val (U := ⊤) trivial
        ((Y.G.π.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom) c)
    exact ⟨ratAt Y i.val c * v,by rw [map_mul,e,hv,Algebra.smul_def,mul_assoc]⟩

theorem coordExt {j : ℕ} (T : basisAt Y j) {v w : Sec Y j}
    (h : ∀ y, coord T v y trivial = coord T w y trivial) : v = w :=
  EndCharts64.germ_ext _ (fun y _ => (T.β y).injective (atGinj y (h y)))

theorem sectionInjection {k : ℕ} {a A : Effective Y} (ha : OrdersAt p B p.u a)
    (le : A ≤ k • a) (n : ℕ) (T : basisAt Y (p.m*k*n)) :
    letI := globals Y.G.π (tensorPow Y.bundle (p.m*k*n))
    ∃ L : ↥(poles A n) →ₗ[ℚ] Sec Y (p.m*k*n),
      Function.Injective L ∧ ∀ q y, coord T (L q) y trivial =
        q.val * (atG (Y := Y) y (localRead p B p.u y))^(k*n) := by
  let _ := globals Y.G.π (tensorPow Y.bundle (p.m*k*n))
  choose v hv using fun q : ↥(poles A n) => multiplySection p B ha le
    (show poleBound A n q.val from q.property) T
  let L : ↥(poles A n) →+ Sec Y (p.m*k*n) := {
    toFun := v
    map_zero' := by
      apply coordExt T
      intro y
      rw [hv]
      simp [coord,germ]
    map_add' := by
      intro q r
      apply coordExt T
      intro y
      have e : coord T (v q + v r) y trivial = coord T (v q) y trivial + coord T (v r) y trivial := by
        simp only [coord,germ,map_add]
      rw [e,hv,hv,hv,Submodule.coe_add,add_mul] }
  refine ⟨L.toRatLinearMap,?_,hv⟩
  intro q r e
  change v q = v r at e
  let y := genericPoint Y.G.X
  have eq := congrArg (fun w : Sec Y (p.m*k*n) => coord T w y trivial) e
  change coord T (v q) y trivial = coord T (v r) y trivial at eq
  rw [hv,hv] at eq
  exact Subtype.ext (mul_right_cancel₀ (pow_ne_zero _ ((map_ne_zero_iff _ (atGinj y)).mpr
    (nowhereZeroGerm p B p.u p.un y))) eq)

theorem rankBound {k : ℕ} {a A : Effective Y} (ha : OrdersAt p B p.u a)
    (le : A ≤ k • a) (n : ℕ) :
    Module.finrank ℚ (poles A n) ≤ dimensionOfSections Y.G.π (tensorPow Y.bundle (p.m*k*n)) := by
  let _ := globals Y.G.π (tensorPow Y.bundle (p.m*k*n))
  have : Module.Finite ℚ (Sec Y (p.m*k*n)) := R27Real66.fixedFinite Y _
  obtain ⟨T⟩ := Y.C.equations.tensor.powers Y.C.frames.basis (p.m*k*n)
  obtain ⟨L,inj,_⟩ := sectionInjection p B ha le n T
  exact LinearMap.finrank_le_finrank_of_injective inj

/-- An eventual surface Hilbert lower bound with at most a linear loss.
Only classes below multiples of the actual divisor are used. -/
def Estimate (a : Effective Y) (d : Divisor Y → ℤ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ A, A ≤ k • a → 0 < dot d A A →
    ∃ e N : ℕ, ∀ n : ℕ, N ≤ n →
      (dot d A A).toNat * n^2 ≤ 2 * Module.finrank ℚ (poles A n) + e*(n+1)

theorem rr {a : Effective Y} (ha : OrdersAt p B p.u a) (bound : Estimate a d)
    (k : ℕ) (hk : 0 < k) (A : Effective Y) (le : A ≤ k • a) (sq : 0 < dot d A A) :
    ∃ C n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      n^2 ≤ C * dimensionOfSections Y.G.π (tensorPow Y.bundle (p.m*k*n)) := by
  obtain ⟨e,N,h⟩ := bound k hk A le sq
  refine ⟨4,N + 4*e + 1,fun n hn => ?_⟩
  have main : n^2 ≤ 2 * Module.finrank ℚ (poles A n) + e*(n+1) :=
    (Nat.le_mul_of_pos_left _ (show 0 < (dot d A A).toNat by omega)).trans (h n (by omega))
  have loss : 2 * (e*(n+1)) ≤ n^2 := by
    have one := Nat.mul_le_mul_left e (show n+1 ≤ 2*n by omega)
    have two' := Nat.mul_le_mul_right n (show 4*e ≤ n by omega)
    nlinarith only [one,two']
  have := rankBound p B ha le n
  omega

/-- An equivalent, single-power test under the signed rank cap. -/
def Peak (p : R27Transverse67.Pair Y) (a : Effective Y) (d : Divisor Y → ℤ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ A, A ≤ k • a → 0 < dot d A A →
    ∃ n : ℕ, 0 < n ∧ Y.adj.D*(p.m*k*n) + 1 < Module.finrank ℚ (poles A n)

theorem peakIff (low : Small Y) {a : Effective Y} (ha : OrdersAt p B p.u a) :
    Peak p a d ↔ Estimate a d := by
  have impossible (k : ℕ) (hk : 0 < k) (A : Effective Y) (le : A ≤ k • a)
      (n : ℕ) (hn : 0 < n) : Module.finrank ℚ (poles A n) ≤ Y.adj.D*(p.m*k*n)+1 := by
    have h := rankBound p B ha le n
    rw [Y.adj.rank] at h
    exact h.trans (low _ (Nat.mul_pos (Nat.mul_pos p.pos hk) hn))
  constructor
  · intro test k hk A le sq
    obtain ⟨n,hn,e⟩ := test k hk A le sq
    exact ((impossible k hk A le n hn).not_gt e).elim
  intro est k hk A le sq
  obtain ⟨e,N,h⟩ := est k hk A le sq
  let n := N + 2*(Y.adj.D*(p.m*k)+1) + 2*e + 1
  have hn : 0 < n := by unfold n; omega
  refine ⟨n,hn,?_⟩
  have main : n^2 ≤ 2 * Module.finrank ℚ (poles A n) + e*(n+1) :=
    (Nat.le_mul_of_pos_left _ (show 0 < (dot d A A).toNat by omega)).trans (h n (by unfold n; omega))
  have lt := Nat.mul_lt_mul_of_pos_right
    (show 2*(Y.adj.D*(p.m*k)+1) + 2*e < n by unfold n; omega) hn
  have gap' := Nat.mul_le_mul_left e hn
  nlinarith only [lt,main,gap',hn]

end Poles

def equip {a b : Effective Y} (ha : OrdersAt p B p.u a) (hb : OrdersAt p B p.v b)
    (balance : Reciprocity a b) (bound : Estimate a (diagonal a b d)) :
    R27Transverse67.Intersection p where
  frame := B
  a := a
  b := b
  first := ha
  second := hb
  dot := dot (diagonal a b d)
  symm := symm _
  linear := linear d balance
  proper := proper _
  length := length p B _ ha hb
  rr := rr p B _ ha bound

structure Members (p : R27Transverse67.Pair Y) where
  basis : R27Transverse67.Frame p
  first : Effective Y
  second : Effective Y
  ordU : OrdersAt p basis p.u first
  ordV : OrdersAt p basis p.v second

def members : Members p := Classical.choice (show Nonempty (Members p) from
  (simultaneous p).elim fun F hs => hs.elim fun a ht => ht.elim fun b h => ⟨F,a,b,h.1,h.2⟩)

def Numerical (p : R27Transverse67.Pair Y) : Prop :=
  let m := members p
  Reciprocity m.first m.second ∧
    ∃ e : Divisor Y → ℤ, Estimate m.first (diagonal m.first m.second e)

def realized (h : Numerical p) : R27Transverse67.Intersection p :=
  equip p (members p).basis h.2.choose (members p).ordU (members p).ordV h.1 h.2.choose_spec

def NumericalWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ p : R27Transverse67.Pair Y, Numerical p

theorem moving (tails : Tails) (w : NumericalWork tails) :
    Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ p : R27Transverse67.Pair Y, Nonempty (R27Transverse67.Intersection p) := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb q
  exact ⟨realized q (w s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb q)⟩

/-! The raw ratio morphism. The atlas argument adapts the gluing method
of R27Smooth62, now cancelling nonzero germs instead of assuming that
one original section generates. This permits a genuine fixed part. -/
namespace Ratio
open Polynomial CategoryTheory.Limits
abbrev Lm (p : R27Transverse67.Pair Y) := tensorPow Y.bundle p.m
def side (i : Bool) : Sec Y p.m := if i then p.v else p.u
abbrev val (x : Y.G.X) (i : Bool) := germ (Lm p) (side p i) x trivial
def Rel (x : Y.G.X) (i : Bool) (r : O x) : Prop := val p x i = r • val p x (!i)

theorem first (h : PrincipalPair p B x) : ∃ i t, Rel p x i t := by
  rcases h with ⟨r,hr⟩|⟨r,hr⟩
  · refine ⟨true,r,(B.β x).injective ?_⟩
    rw [map_smul,smul_eq_mul,mul_comm]
    exact hr
  refine ⟨false,r,(B.β x).injective ?_⟩
  rw [map_smul,smul_eq_mul,mul_comm]
  exact hr

structure OpenRatio where
  U : Y.G.X.Opens
  i : Bool
  r : Γ(Y.G.X,U)
  eqn : ∀ y (h : y ∈ U), Rel p y i ((Y.G.X.presheaf.germ U y h).hom r)

theorem spread (i : Bool) (c : O x) (h : Rel p x i c) :
    ∃ a : OpenRatio p, x ∈ a.U := by
  obtain ⟨U,hU,r,rfl⟩ := Y.G.X.presheaf.exists_germ_eq c
  let j : U ⟶ ⊤ := homOfLE le_top
  let b := (Lm p).presheaf.map j.op (side p (!i))
  have sm (z : Y.G.X) (hz : z ∈ U) :
      germ (Lm p) (r • b) z hz =
      (Y.G.X.presheaf.germ U z hz).hom r • val p z (!i) := by
    refine (PresheafOfModules.germ_smul (presheaf (Lm p)) z U hz r b).trans ?_
    exact congrArg ((Y.G.X.presheaf.germ U z hz).hom r • ·)
      ((Lm p).presheaf.germ_res_apply j z hz _)
  obtain ⟨W,hW,l,m,e⟩ := (Lm p).presheaf.germ_eq x (U := ⊤) trivial hU
    (side p i) (r • b) (Eq.trans h (sm x hU).symm)
  refine ⟨⟨W,i,(Y.G.X.presheaf.map m.op).hom r,?_⟩,hW⟩
  intro z hz
  have he : val p z i = germ (Lm p) (r • b) z (leOfHom m hz) :=
    (Lm p).presheaf.germ_ext W hz l m e
  refine he.trans ((sm z _).trans ?_)
  exact congrArg (· • val p z (!i)) (Y.G.X.presheaf.germ_res_apply m z hz r).symm

theorem cover (h : ∀ z, PrincipalPair p B z) :
    TopologicalSpace.IsOpenCover (fun a : OpenRatio p => a.U) := by
  apply TopologicalSpace.IsOpenCover.mk
  apply top_unique
  intro y _
  obtain ⟨i,c,e⟩ := first p B y (h y)
  obtain ⟨a,ha⟩ := spread p y i c e
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a,ha⟩

variable (D : R27Smooth62.Line)
attribute [local instance] R27Smooth62.Line.sep

theorem compat {i j : Bool} (a b : ℚ[X] →+* O x)
    (ha : Rel p x i (a X)) (hb : Rel p x j (b X)) :
    spMap a ≫ D.chart i = spMap b ≫ D.chart j := by
  let E := (members p).basis
  have nz (k : Bool) : E.β x (val p x k) ≠ 0 := by
    cases k
    · exact nowhereZeroGerm p E p.u p.un x
    exact nowhereZeroGerm p E p.v p.vn x
  have same (k : Bool) (ha' : Rel p x k (a X)) (hb' : Rel p x k (b X)) : a = b := by
    apply R27Smooth62.polyEq
    apply mul_right_cancel₀ (nz (!k))
    simpa only [map_smul,smul_eq_mul] using congrArg (E.β x) (Eq.trans (Eq.symm ha') hb')
  have inv (k : Bool) (ha' : Rel p x k (a X)) (hb' : Rel p x (!k) (b X)) : a X * b X = 1 := by
    unfold Rel at ha' hb'
    rw [Bool.not_not] at hb'
    rw [hb',smul_smul] at ha'
    apply mul_right_cancel₀ (nz k)
    simpa only [map_smul,smul_eq_mul,one_mul] using congrArg (E.β x) ha'.symm
  cases i <;> cases j
  · rw [same false ha hb]
  · exact D.overlap _ a b (inv false ha hb)
  · exact (D.overlap _ b a ((mul_comm _ _).trans (inv true ha hb))).symm
  · rw [same true ha hb]

def poly (a : OpenRatio p) : ℚ[X] →+* Γ(Y.G.X,a.U) :=
  eval₂RingHom ((Y.G.X.presheaf.map (homOfLE (show a.U ≤ ⊤ from le_top)).op).hom.comp
    (Y.G.π.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom)) a.r

def pointPoly (a : OpenRatio p) (y : Y.G.X) (hy : y ∈ a.U) : ℚ[X] →+* O y :=
  (Y.G.X.presheaf.germ a.U y hy).hom.comp (poly p a)

theorem readX (a : OpenRatio p) (y : Y.G.X) (hy : y ∈ a.U) :
    Rel p y a.i (pointPoly p a y hy X) := by
  simpa only [pointPoly,poly,RingHom.comp_apply,coe_eval₂RingHom,eval₂_X] using a.eqn y hy

def localMap (a : OpenRatio p) : (a.U : Scheme) ⟶ D.T :=
  a.U.toSpecΓ ≫ spMap (poly p a) ≫ D.chart a.i

theorem localEq (a : OpenRatio p) (y : Y.G.X) (hy : y ∈ a.U) :
    a.U.fromSpecStalkOfMem y hy ≫ localMap p D a =
      spMap (pointPoly p a y hy) ≫ D.chart a.i := by
  rw [localMap,← Category.assoc,Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,
    pointPoly,spMap,spMap,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  rfl

def Reads {Z : Scheme.{0}} (j : Z ⟶ Y.G.X) (g : Z ⟶ D.T) : Prop :=
  ∀ y : Z, ∃ (i : Bool) (a : ℚ[X] →+* O (j y)), Rel p (j y) i (a X) ∧
    Z.fromSpecStalk y ≫ g = Spec.map (j.stalkMap y) ≫ spMap a ≫ D.chart i

theorem restrictReads {Z W : Scheme.{0}} (j : Z ⟶ Y.G.X) (g : Z ⟶ D.T)
    (h : Reads p D j g) (v : W ⟶ Z) : Reads p D (v ≫ j) (v ≫ g) := by
  intro y
  obtain ⟨i,a,r,e⟩ := h (v y)
  refine ⟨i,a,r,?_⟩
  let m := spMap a ≫ D.chart i
  have c : Spec.map ((v ≫ j).stalkMap y) =
      Spec.map (v.stalkMap y) ≫ Spec.map (j.stalkMap (v y)) :=
    (congrArg Spec.map (Scheme.Hom.stalkMap_comp v j y)).trans (Spec.map_comp _ _)
  rw [← Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc,e]
  exact (Category.assoc _ _ m).symm.trans (congrArg (· ≫ m) c.symm)

theorem unique {Z : Scheme.{0}} [AlgebraicGeometry.IsReduced Z]
    {j : Z ⟶ Y.G.X} {g k : Z ⟶ D.T} (hg : Reads p D j g) (hk : Reads p D j k) :
    g = k := by
  apply ext_of_fromSpecResidueField_eq g k D.π Set.univ dense_univ _ (R27Smooth62.ratUnique _ _)
  intro y _
  obtain ⟨i,a,ha,e⟩ := hg y
  obtain ⟨l,b,hb,t⟩ := hk y
  have r : Z.fromSpecStalk y ≫ g = Z.fromSpecStalk y ≫ k :=
    e.trans ((congrArg (Spec.map (j.stalkMap y) ≫ ·)
      (compat p (j y) D a b ha hb)).trans t.symm)
  exact (Category.assoc _ _ _).trans
    ((congrArg (Spec.map (Z.residue y) ≫ ·) r).trans (Category.assoc _ _ _).symm)

theorem patchReads (a : OpenRatio p) : Reads p D a.U.ι (localMap p D a) := by
  intro y
  refine ⟨a.i,pointPoly p a y.val y.property,readX p a _ _,?_⟩
  have e : (a.U : Scheme).fromSpecStalk y =
      Spec.map (a.U.ι.stalkMap y) ≫ a.U.fromSpecStalkOfMem y.val y.property := by
    apply (cancel_mono a.U.ι).mp
    exact (Scheme.SpecMap_stalkMap_fromSpecStalk a.U.ι).symm.trans
      ((congrArg (Spec.map (a.U.ι.stalkMap y) ≫ ·)
        (a.U.fromSpecStalkOfMem_ι y.val y.property).symm).trans (Category.assoc _ _ _).symm)
  exact (congrArg (· ≫ localMap p D a) e).trans ((Category.assoc _ _ _).trans
    (congrArg (Spec.map (a.U.ι.stalkMap y) ≫ ·) (localEq p D a y.val y.property)))

theorem glue (free : ∀ y, PrincipalPair p B y) :
    ∃ g : Y.G.X ⟶ D.T, ∀ a : OpenRatio p, a.U.ι ≫ g = localMap p D a := by
  let c := Y.G.X.openCoverOfIsOpenCover _ (cover p B free)
  let l : ∀ a : c.I₀, c.X a ⟶ D.T := localMap p D
  have ok : ∀ a b : c.I₀, pullback.fst (c.f a) (c.f b) ≫ l a =
      pullback.snd (c.f a) (c.f b) ≫ l b := by
    intro a b
    have := isReduced_of_isOpenImmersion (c.f a)
    have := isReduced_of_isOpenImmersion (pullback.fst (c.f a) (c.f b))
    have left := restrictReads p D (c.f a) (l a) (patchReads p D a) (pullback.fst (c.f a) (c.f b))
    rw [pullback.condition] at left
    exact unique p D left
      (restrictReads p D (c.f b) (l b) (patchReads p D b) (pullback.snd (c.f a) (c.f b)))
  exact ⟨c.glueMorphisms l ok,c.ι_glueMorphisms l ok⟩

open EndCharts64

/-- Trivialize over the whole base-change patch, then identify the
coefficient by evaluation at every rational pair. -/
abbrev region (Y : Seat59.Fixed f) := Y.model.j ⁻¹ᵁ Y.C.whole.V
abbrev genSection (Y : Seat59.Fixed f) := restrictSection Y.model Y.C.whole.t
abbrev W (p : R27Transverse67.Pair Y) := Seat58.powerSec Y.bundle (genSection Y) p.m

theorem inside (Y : Seat59.Fixed f) (y : sp R) : Y.G.base.ι y ∈ region Y := by
  apply Y.model.j.mem_preimage.mpr
  change (Y.G.base.ι ≫ Y.model.j) y ∈ Y.C.whole.V
  rw [← show spMap Seat57.toQ ≫ Y.C.whole.u = Y.G.base.ι ≫ Y.model.j from Y.C.whole.sq]
  exact Y.C.whole.inV _

theorem trivializes (y : Y.G.X) (hy : y ∈ region Y) :
    IsUnit (B.β y (germ (Lm p) (W p) y hy)) :=
  (B.pure _ _ _ _).symm ▸ (ofGenerator Y.C.frames.basis (genSection Y) y hy
    (Y.C.whole.baseChange y hy)).pow p.m

theorem coefficient (u : Sec Y p.m) :
    ∃ t : Γ(Y.G.X,region Y), (∀ y (hy : y ∈ region Y),
      localRead p B u y = atO _ y hy t * B.β y (germ (Lm p) (W p) y hy)) ∧
      evalRing Y.G.base.ι (inside Y) t = read Y p.m u := by
  have factor (y : Y.G.X) (hy : y ∈ region Y) :
      ∃ r : O y, localRead p B u y = r * B.β y (germ (Lm p) (W p) y hy) := by
    obtain ⟨r,hr⟩ := (show B.β y (germ (Lm p) (W p) y hy) ∣ localRead p B u y
      from (trivializes p B y hy).dvd)
    exact ⟨r,hr.trans (mul_comm _ _)⟩
  choose r hr using factor
  let a (y : ↥(region Y)) := r y.val y.property
  have loc (y : ↥(region Y)) :
      ∃ V : Y.G.X.Opens, ∃ i : V ≤ region Y, y.val ∈ V ∧ ∃ t : Γ(Y.G.X,V),
        ∀ w (hw : w ∈ V), atO V w hw t = a ⟨w,i hw⟩ := by
    have gen : OAI.NumberTheory.Vojta.Generates (Lm p) (W p) y.val y.property := by
      apply top_unique
      intro z _
      obtain ⟨k,hk⟩ := (show B.β y.val (germ (Lm p) (W p) y.val y.property) ∣ B.β y.val z
        from (trivializes p B y.val y.property).dvd)
      apply Submodule.mem_span_singleton.mpr
      refine ⟨k,(B.β y.val).injective ?_⟩
      rw [map_smul,smul_eq_mul,mul_comm,← hk]
    obtain ⟨V,i,l,hv,t,eq⟩ := spreadScalar (Lm p) (W p) u y.val y.property trivial gen
    refine ⟨V,i,hv,t,fun w hw => ?_⟩
    have h := congrArg (fun m : Γ(Lm p,V) => germ (Lm p) m w hw) eq
    change germ (Lm p) _ w hw = germ (Lm p) _ w hw at h
    unfold germ at h
    erw [(Lm p).presheaf.germ_res_apply (homOfLE l) w hw u,
      (Lm p).val.germ_smul (R := Y.G.X.presheaf) w V hw _ _,
      (Lm p).presheaf.germ_res_apply (homOfLE i) w hw (W p)] at h
    apply mul_right_cancel₀ (trivializes p B w (i hw)).ne_zero
    exact ((congrArg (B.β w) h).trans (map_smul (B.β w) _ _)).symm.trans (hr w (i hw))
  obtain ⟨t,ht⟩ := realizeFunctions a loc
  have eq (y : Y.G.X) (hy : y ∈ region Y) :
      localRead p B u y = atO _ y hy t * B.β y (germ (Lm p) (W p) y hy) := by
    rw [ht]
    exact hr y hy
  refine ⟨t,eq,?_⟩
  apply MvPolynomial.funext
  intro z
  let q := (algebraMap ℚ Seat56.ground).comp (MvPolynomial.eval z)
  let y : Pt Y.G.π Seat56.ground :=
    ⟨spMap q ≫ Y.G.base.ι,R27Smooth62.ratUnique _ _⟩
  obtain ⟨c,hc,ev⟩ := Y.C.equations.affine p.m u y q rfl
  have hy := Y.C.whole.inside y q rfl
  have et : atO _ _ hy t = c := by
    apply mul_right_cancel₀ (trivializes p B _ hy).ne_zero
    exact (eq _ hy).symm.trans ((congrArg (B.β _) hc).trans (map_smul (B.β _) _ _))
  apply (algebraMap ℚ Seat56.ground).injective
  exact (evalComp Y.G.base.ι (inside Y) q y.val rfl hy t).symm.trans
    ((congrArg (Scheme.stalkClosedPointTo y.val).hom et).trans ev)

theorem evaluate {F : Type} [Field F] (w : R →+* F) :
    let y : sp F ⟶ Y.G.X := spMap w ≫ Y.G.base.ι
    ∃ c : F, c ≠ 0 ∧ ∀ u : Sec Y p.m,
      (Scheme.stalkClosedPointTo y).hom (localRead p B u (supp y)) = w (read Y p.m u) * c := by
  let y : sp F ⟶ Y.G.X := spMap w ≫ Y.G.base.ι
  have hy : supp y ∈ region Y := inside Y _
  let k : O (supp y) →+* F := (Scheme.stalkClosedPointTo y).hom
  refine ⟨_,((trivializes p B _ hy).map k).ne_zero,fun u => ?_⟩
  obtain ⟨t,eq,ht⟩ := coefficient p B u
  change k (localRead p B u (supp y)) = w _ * k _
  erw [eq _ hy,map_mul,← ht]
  exact congrArg (· * _) (evalComp Y.G.base.ι (inside Y) w y rfl hy t)

def Presents (P : Extension Y) (g : Y.G.X ⟶ P.T) : Prop :=
  g ≫ P.π = Y.G.π ∧ ∀ (F : Type) [Field F] (w : R →+* F), w (read Y p.m p.v) ≠ 0 →
    spMap w ≫ Y.G.base.ι ≫ g =
      spMap (eval₂RingHom (w.comp MvPolynomial.C) (w (read Y p.m p.u) / w (read Y p.m p.v))) ≫ P.chart

theorem onPlane (free : ∀ z, PrincipalPair p B z)
    {g : Y.G.X ⟶ D.T} (gl : ∀ a : OpenRatio p, a.U.ι ≫ g = localMap p D a)
    {F : Type} [Field F] (w : R →+* F) (nw : w (read Y p.m p.v) ≠ 0) :
    spMap w ≫ Y.G.base.ι ≫ g =
      spMap (eval₂RingHom (w.comp MvPolynomial.C) (w (read Y p.m p.u) / w (read Y p.m p.v))) ≫ D.chart false := by
  let y : sp F ⟶ Y.G.X := spMap w ≫ Y.G.base.ι
  let z := supp y
  let k : O (supp y) →+* F := (Scheme.stalkClosedPointTo y).hom
  obtain ⟨c,nc,hc⟩ := evaluate p B w
  obtain ⟨a,ha⟩ := (cover p B free).exists_mem z
  let r := pointPoly p a z ha
  let b := k.comp r
  let t := eval₂RingHom (w.comp MvPolynomial.C) (w (read Y p.m p.u) / w (read Y p.m p.v))
  have et : t X = w (read Y p.m p.u) / w (read Y p.m p.v) := by
    simp only [t,coe_eval₂RingHom,eval₂_X]
  have loc : Y.G.X.fromSpecStalk z ≫ g = spMap r ≫ D.chart a.i :=
    (congrArg (· ≫ g) (a.U.fromSpecStalkOfMem_ι z ha)).symm.trans
      (by rw [Category.assoc,gl a,localEq])
  have q : y ≫ g = spMap b ≫ D.chart a.i := by
    have l := congrArg (Spec.map (Scheme.stalkClosedPointTo y) ≫ ·) loc
    erw [← Category.assoc,Scheme.Spec_stalkClosedPointTo_fromSpecStalk] at l
    exact l.trans (by rw [show b = k.comp r from rfl,spMap,spMap,CommRingCat.ofHom_comp,
      Spec.map_comp,Category.assoc]; rfl)
  erw [← Category.assoc,q]
  have h := readX p a z ha
  have e : w (read Y p.m (side p a.i)) = b X * w (read Y p.m (side p (!a.i))) := by
    apply mul_right_cancel₀ nc
    rw [mul_assoc,← hc,← hc]
    have dh := congrArg (B.β z) h
    rw [map_smul,smul_eq_mul] at dh
    exact (congrArg k dh).trans (map_mul k _ _)
  cases ei : a.i
  · rw [ei] at e
    have eq : t = b := R27Smooth62.polyEq (et.trans ((div_eq_iff nw).mpr e))
    rw [← eq]
  rw [ei] at e
  apply (D.overlap _ t b _).symm
  rw [et,div_mul_eq_mul_div,div_eq_iff nw,one_mul,mul_comm]
  exact e.symm

end Ratio

/-! The generic square of the finite map is sufficient to carry every
closed point, without selecting a rational point or a preferred embedding. -/
namespace Comparison
open Polynomial CategoryTheory.Limits

abbrev U := read Y p.m p.u
def invV : p.patch := ↑(IsLocalization.map_units p.patch (⟨p.V,p.denominator⟩ : p.denom)).unit⁻¹

theorem inverse : p.restrict p.V * invV p = 1 := by
  let h := IsLocalization.map_units p.patch (⟨p.V,p.denominator⟩ : p.denom)
  exact (congrArg (· * invV p) h.unit_spec).symm.trans h.unit.mul_inv

def poly : ℚ[X] →+* p.patch :=
  eval₂RingHom (p.restrict.comp MvPolynomial.C) (p.restrict (U p) * invV p)

theorem clears {d : R} (k : ℕ) (H : ℚ[X])
    (eq : inc d = inc p.V ^ k * aeval p.q H) :
    p.restrict d = p.restrict p.V ^ k * poly p H := by
  have nz (y : p.denom) : IsUnit (inc y.val) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ inc_injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp
      (p.denomRegular y.property)))
  let j : p.patch →+* R27Pencil59.K := IsLocalization.lift nz
  have res (w : R) : j (p.restrict w) = inc w := IsLocalization.lift_eq nz _
  have inj : Function.Injective j := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := p.denom) _ j
    intro x hx
    change j (p.restrict x) = 0 at hx
    rw [res] at hx
    rw [inc_injective (hx.trans (map_zero inc).symm),map_zero]
  have ev : j.comp (poly p) = (aeval (R := ℚ) p.q).toRingHom := by
    apply R27Smooth62.polyEq
    change j (poly p X) = aeval p.q X
    rw [aeval_X]
    simp only [poly,coe_eval₂RingHom,eval₂_X,map_mul,res]
    apply (eq_div_iff p.denomNe).mpr
    have v := congrArg j (inverse p)
    rw [map_mul,res,map_one] at v
    rw [mul_assoc,mul_comm (j _),v,mul_one]
  apply inj
  rw [res,map_mul,map_pow,res,eq]
  exact congrArg (inc p.V ^ k * ·) (DFunLike.congr_fun ev H).symm

theorem regular (H : ℚ[X]) (nz : H ≠ 0) : IsUnit (poly p H) := by
  obtain ⟨k,d,h,e⟩ := p.basePolynomials H nz
  have unit : IsUnit (p.restrict d) := IsLocalization.map_units p.patch (⟨d,h⟩ : p.denom)
  rw [clears p k H e] at unit
  exact isUnit_of_mul_isUnit_right unit

variable {F : Type} [Field F] (l : p.patch →+* F)
abbrev point := l.comp p.restrict

theorem vn : point p l p.V ≠ 0 :=
  ((IsLocalization.map_units p.patch (⟨p.V,p.denominator⟩ : p.denom)).map l).ne_zero

theorem polyInj : Function.Injective (l.comp (poly p)) :=
  (injective_iff_map_eq_zero _).mpr fun H z => by
    by_contra h
    exact ((regular p H h).map l).ne_zero z

def raw : T →+* F := IsFractionRing.lift (polyInj p l)

theorem rawPoly : (raw p l).comp rationalInc = l.comp (poly p) :=
  RingHom.ext fun H => IsFractionRing.lift_algebraMap (polyInj p l) H

theorem formula : (raw p l).comp rationalInc =
    eval₂RingHom ((point p l).comp MvPolynomial.C) (point p l (U p) / point p l p.V) := by
  apply R27Smooth62.polyEq
  rw [rawPoly]
  simp only [RingHom.comp_apply,poly,coe_eval₂RingHom,eval₂_X,map_mul]
  apply (eq_div_iff (vn p l)).mpr
  have eq := congrArg l (inverse p)
  rw [map_mul,map_one] at eq
  change _ * _ * l (p.restrict p.V) = l _
  rw [mul_assoc,mul_comm (l (invV p)),eq,mul_one]

/-- The residue field is generated as an algebra by two coordinates and
the inverse of V. All other denominator inverses come from the base. -/
theorem finiteResidue (sur : Function.Surjective l) (e : T →+* F)
    (contained : ∀ t, ∃ s, e s = raw p l t) :
    letI := e.toAlgebra
    Module.Finite T F := by
  let _ := e.toAlgebra
  let w := point p l
  let gens : Finset F := {w (MvPolynomial.X 0), w (MvPolynomial.X 1), l (invV p)}
  let D := Algebra.adjoin T (gens : Set F)
  have gen (a : F) (h : a ∈ gens) : a ∈ D := Algebra.subset_adjoin h
  have plane (a : R) : w a ∈ D := by
    induction a using MvPolynomial.induction_on with
    | C c =>
      have base : w.comp MvPolynomial.C = e.comp RatFunc.C := RingHom.ext_rat _ _
      exact (show e (RatFunc.C c) = w (MvPolynomial.C c) from
        (DFunLike.congr_fun base c).symm) ▸ D.algebraMap_mem (RatFunc.C c)
    | add a b ha hb => rw [map_add]; exact D.add_mem ha hb
    | mul_X a i h =>
      rw [map_mul]
      exact D.mul_mem h (gen _ (by fin_cases i <;> simp [gens]))
  have all (x : F) : x ∈ D := by
    obtain ⟨z,rfl⟩ := sur x
    obtain ⟨⟨a,d⟩,hd⟩ := IsLocalization.surj p.denom z
    change z * p.restrict d.val = p.restrict a at hd
    obtain ⟨k,H,nz,eq⟩ := d.property
    obtain ⟨s,hs⟩ := contained (rationalInc H)
    have vs : w p.V * l (invV p) = 1 := (map_mul l _ _).symm.trans
      ((congrArg l (inverse p)).trans (map_one l))
    have ev : e s = l (poly p H) := hs.trans (DFunLike.congr_fun (rawPoly p l) H)
    have ns : s ≠ 0 := by
      intro h
      exact ((regular p H nz).map l).ne_zero (ev.symm.trans (by rw [h,map_zero]))
    have he : l z * (w p.V ^ k * e s) = w a := by
      rw [ev]
      exact (congrArg (l z * ·) (show w p.V ^ k * l (poly p H) = l (p.restrict d.val) by
        rw [clears p k H eq,map_mul,map_pow]; rfl)).trans
          ((map_mul l _ _).symm.trans (congrArg l hd))
    have recover : w a * (l (invV p)^k * e (s⁻¹)) = l z := by
      rw [← he,mul_assoc,mul_mul_mul_comm,← mul_pow,vs,one_pow,← map_mul,mul_inv_cancel₀ ns,
        map_one,one_mul,mul_one]
    exact recover ▸ D.mul_mem (plane a) (D.mul_mem (D.pow_mem (gen _ (by simp [gens])) _)
      (D.algebraMap_mem s⁻¹))
  have : Algebra.FiniteType T F := ⟨gens,top_unique (fun x _ => all x)⟩
  exact finite_of_finite_type_of_isJacobsonRing T F

variable {P : Extension Y} {I : R27Transverse67.Intersection p}
variable (S : Stein P I) (g : Y.G.X ⟶ P.T)

/-- Only the square above the actual generic point is needed from the
factorization. The two function fields have distinct structure maps. -/
def GenericSquare : Prop :=
  ∃ (B : P.T ⟶ P.T) (σ : T →+* T), S.map ≫ B = g ∧
    IsPullback (eta P) (spMap σ) B (eta P)

theorem overRaw (h : Ratio.Presents p P g) :
    (spMap (point p l) ≫ Y.G.base.ι) ≫ g = spMap (raw p l) ≫ eta P := by
  erw [Category.assoc,h.2 F (point p l) (vn p l),← formula p l]
  rw [spMap,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]

theorem overStein (h : Ratio.Presents p P g) (sq : GenericSquare p S g) :
    ∃ e : T →+* F, (spMap (point p l) ≫ Y.G.base.ι) ≫ S.map = spMap e ≫ eta P ∧
      ∀ t, ∃ s, e s = raw p l t := by
  obtain ⟨B,σ,factor,cart⟩ := sq
  let z := (spMap (point p l) ≫ Y.G.base.ι) ≫ S.map
  have hz : z ≫ B = spMap (raw p l) ≫ eta P := by
    unfold z
    erw [Category.assoc,factor]
    exact overRaw p l g h
  let t := cart.lift z (spMap (raw p l)) hz
  let e := (Spec.preimage t).hom
  have et : spMap e = t := Spec.map_preimage t
  refine ⟨e,by rw [et]; exact (cart.lift_fst _ _ _).symm,fun c => ⟨σ c,?_⟩⟩
  have ex : spMap (e.comp σ) = spMap (raw p l) := by
    rw [spMap,CommRingCat.ofHom_comp,Spec.map_comp]
    change spMap e ≫ spMap σ = _
    rw [et]
    exact cart.lift_snd _ _ _
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ex)) c

theorem geometric (sur : Function.Surjective l) (h : Ratio.Presents p P g)
    (sq : GenericSquare p S g) :
    ∃ (x : LeafPoint P S.map) (w : R →+* AlgebraicClosure T),
      x.val ≫ pullback.fst S.map (eta P) = spMap w ≫ Y.G.base.ι ∧
      ∀ a : R, point p l a = 0 ↔ w a = 0 := by
  obtain ⟨e,triangle,contained⟩ := overStein p l S g h sq
  let _ := e.toAlgebra
  have : Module.Finite T F := finiteResidue p l sur e contained
  have : Algebra.IsAlgebraic T F := Algebra.IsAlgebraic.of_finite _ _
  let j : F →ₐ[T] AlgebraicClosure T := IsAlgClosed.lift
  let w := j.toRingHom.comp (point p l)
  let c := spMap (algebraMap T (AlgebraicClosure T))
  let a := spMap w ≫ Y.G.base.ι
  have eq : a ≫ S.map = c ≫ eta P := by
    have ew : a = spMap j.toRingHom ≫ spMap (point p l) ≫ Y.G.base.ι := by
      unfold a w
      rw [spMap,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
    have base : spMap j.toRingHom ≫ spMap e = c := by
      have hb : j.toRingHom.comp e = algebraMap T (AlgebraicClosure T) := j.comp_algebraMap
      unfold c
      rw [← hb,spMap,spMap,spMap,CommRingCat.ofHom_comp,Spec.map_comp]
    erw [ew,Category.assoc,triangle,← Category.assoc,base]
  refine ⟨⟨pullback.lift a c eq,pullback.lift_snd _ _ _⟩,w,pullback.lift_fst _ _ _,fun b => ?_⟩
  exact ((map_eq_zero_iff j.toRingHom j.injective).symm)

theorem compares (fin : Finite {x // LevelPoint P S.map x}) (h : Ratio.Presents p P g)
    (sq : GenericSquare p S g) : S.ComparesPoints := by
  refine ⟨fin,fun J hj => ?_⟩
  let _ := Ideal.Quotient.field J
  obtain ⟨x,w,hw,k⟩ := geometric p (Ideal.Quotient.mk J) S g Ideal.Quotient.mk_surjective h sq
  exact ⟨x,w,hw,fun a => Ideal.Quotient.eq_zero_iff_mem.symm.trans (k a)⟩

end Comparison

namespace Marks
open CategoryTheory.Limits Polynomial
attribute [local instance] Extension.op Extension.sep
open scoped nonZeroDivisors
variable {P : Extension Y} {p : R27Transverse67.Pair Y} {I : R27Transverse67.Intersection p}
variable (S : Stein P I)
abbrev fst := pullback.fst S.map (eta P)
abbrev snd := pullback.snd S.map (eta P)
abbrev leaf := genericLeaf P S.map

theorem properMap : IsProper S.map := by
  have : IsProper (S.map ≫ P.π) := S.triangle.symm ▸ Y.G.proper
  exact IsProper.of_comp S.map P.π

theorem proper : IsProper (snd S) := by
  let _ := properMap S
  exact inferInstanceAs (IsProper (pullback.snd S.map (eta P)))

theorem embedding : IsPreimmersion (fst S) := by
  have : IsPreimmersion (spMap rationalInc) := IsPreimmersion.of_isLocalization ℚ[X]⁰
  have : IsPreimmersion (eta P) := IsPreimmersion.comp _ _
  exact inferInstanceAs (IsPreimmersion (pullback.fst S.map (eta P)))

theorem genericImage (x : leaf S) :
    S.map (fst S x) = P.chart (⊥ : PrimeSpectrum ℚ[X]) := by
  have bot (w : PrimeSpectrum T) : PrimeSpectrum.comap rationalInc w = ⊥ := by
    rw [show w = ⊥ from Subsingleton.elim _ _]
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.asIdeal_bot]
    exact Ideal.comap_bot_of_injective _ (RatFunc.algebraMap_injective ℚ)
  have eq : fst S ≫ S.map = snd S ≫ eta P := pullback.condition
  rw [← Scheme.Hom.comp_apply,eq]
  exact congrArg P.chart (bot (snd S x))

/-- The projection of this second leaf never lands at a closed surface point.
The argument uses the target chart and properness, as in the first pencil. -/
theorem notClosed (x : leaf S) : ¬IsClosed ({fst S x} : Set Y.G.X) := by
  intro h
  have := properMap S
  have c := S.map.isClosedMap _ h
  rw [Set.image_singleton,genericImage S] at c
  have e := c.preimage P.chart.continuous
  have pre : P.chart ⁻¹' {P.chart (⊥ : PrimeSpectrum ℚ[X])} = {(⊥ : PrimeSpectrum ℚ[X])} := by
    ext y
    exact P.chart.isOpenEmbedding.injective.eq_iff
  rw [pre] at e
  change IsClosed ({⊥} : Set (PrimeSpectrum ℚ[X])) at e
  have all := e.closure_eq
  rw [PrimeSpectrum.closure_singleton,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.zeroLocus_bot] at all
  obtain ⟨J,n,m⟩ := Ring.not_isField_iff_exists_prime.mp (Polynomial.not_isField ℚ)
  have eq : (⟨J,m⟩ : PrimeSpectrum ℚ[X]) ∈ ({⊥} : Set (PrimeSpectrum ℚ[X])) :=
    by rw [← all]; trivial
  exact n (congrArg PrimeSpectrum.asIdeal (Set.mem_singleton_iff.mp eq))

theorem avoidsGeneric (Y : Seat59.Fixed f) : genericPoint Y.G.X ∉ (delta Y).support := by
  intro h
  have e := (genericPoint_specializes (show Y.G.X from Y.G.base.ι (⊥ : PrimeSpectrum R))).mem_closed
    (delta Y).support.isClosed h
  exact Y.genuine ((Seat59.traceIff _ _ _ _).mp e)

abbrev cut := (fst S) ⁻¹' ((delta Y).support : Set Y.G.X)

def curve (x : ↥(cut S)) : Divisor Y := by
  let y := fst S x.val
  have ne : ¬closure ({y} : Set Y.G.X) ⊆ {y} := fun le =>
    notClosed S x.val ((le.antisymm subset_closure) ▸ isClosed_closure)
  refine ⟨y,?_⟩
  obtain ⟨z,hz,nz⟩ := Set.not_subset.mp ne
  have sp := specializes_iff_mem_closure.mpr hz
  have lt : z < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) fun le =>
    nz ((Scheme.le_iff_specializes.mp le).antisymm sp).eq
  have up : Order.coheight y ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans (upper (Y := Y) z))
  have lo : Order.coheight y ≠ 0 := by
    intro zero
    have e : y = genericPoint Y.G.X :=
      ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp zero)
        (Scheme.le_iff_specializes.mpr (genericPoint_specializes y)))).antisymm
          (genericPoint_specializes _)).eq
    exact avoidsGeneric Y (e ▸ (show y ∈ (delta Y).support from x.property))
  exact (ringKrullDim_stalk_eq_coheight y).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (up.antisymm (Order.one_le_iff_ne_zero.mpr lo)))

theorem curveInj : Function.Injective (curve S) := by
  have := embedding S
  exact fun _ _ e => Subtype.ext ((fst S).isEmbedding.injective (congrArg Subtype.val e))

theorem finiteCut : Finite ↥(cut S) := by
  let D := {x : Divisor Y | x.val ∈ (delta Y).support}
  have : Finite ↥D := Set.finite_coe_iff.mpr
    (finiteCurves _ (delta Y).support.isClosed (avoidsGeneric Y))
  exact Finite.of_injective (fun x : ↥(cut S) => (⟨curve S x,x.property⟩ : ↥D))
    (fun _ _ e => curveInj S (congrArg Subtype.val e))

theorem closed (x : ↥(cut S)) : IsClosed ({x.val} : Set (leaf S)) := by
  apply isClosed_of_closure_subset
  intro z hz
  have mem : z ∈ cut S := closure_minimal (Set.singleton_subset_iff.mpr x.property)
    ((delta Y).support.isClosed.preimage (fst S).continuous) hz
  let w : ↥(cut S) := ⟨z,mem⟩
  have eq : w = x := curveInj S (sameCurve _ _
    (Scheme.le_iff_specializes.mpr ((specializes_iff_mem_closure.mpr hz).map (fst S).continuous)))
  exact congrArg Subtype.val eq

abbrev residue (x : ↥(cut S)) : T →+* (leaf S).residueField x.val :=
  (Spec.preimage ((leaf S).fromSpecResidueField x.val ≫ snd S)).hom

theorem finiteField (x : ↥(cut S)) : (residue S x).Finite := by
  have := proper S
  have := LocallyOfFiniteType.jacobsonSpace (snd S)
  have := isClosed_singleton_iff_locallyOfFiniteType.mp (closed S x)
  have e : IsFinite ((leaf S).fromSpecResidueField x.val ≫ snd S) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  apply (IsFinite.SpecMap_iff (Spec.preimage ((leaf S).fromSpecResidueField x.val ≫ snd S))).mp
  rwa [Spec.map_preimage]

abbrev fieldEmb (x : ↥(cut S)) :=
  letI := (residue S x).toAlgebra
  ((leaf S).residueField x.val : Type) →ₐ[T] AlgebraicClosure T

theorem finiteEmb (x : ↥(cut S)) : Finite (fieldEmb S x) := by
  let _ := (residue S x).toAlgebra
  have : Module.Finite T ((leaf S).residueField x.val) := finiteField S x
  exact inferInstanceAs (Finite (((leaf S).residueField x.val : Type) →ₐ[T] AlgebraicClosure T))

def point (z : Σ x, fieldEmb S x) : sp (AlgebraicClosure T) ⟶ leaf S :=
  letI := (residue S z.1).toAlgebra
  spMap z.2.toRingHom ≫ (leaf S).fromSpecResidueField z.1.val

theorem exhaust (x : LeafPoint P S.map) (h : LevelPoint P S.map x) :
    x.val ∈ Set.range (point S) := by
  obtain ⟨q,hq,zq⟩ := h
  obtain ⟨⟨z,s⟩,e⟩ :=
    (Scheme.SpecToEquivOfField (AlgebraicClosure T) (leaf S)).symm.surjective x.val
  rw [Scheme.SpecToEquivOfField_symm_apply] at e
  change Spec.map s ≫ (leaf S).fromSpecResidueField z = x.val at e
  let w : sp (AlgebraicClosure T) := (⊥ : PrimeSpectrum (AlgebraicClosure T))
  have hz : x.val w = z := (congrArg (fun k : sp (AlgebraicClosure T) ⟶ leaf S => k w)
    e.symm).trans (Scheme.fromSpecResidueField_apply z (Spec.map s w))
  have mem : z ∈ cut S := by
    change fst S z ∈ (delta Y).support
    rw [← hz,← Scheme.Hom.comp_apply]
    have eq : x.val ≫ fst S = spMap q ≫ Y.G.base.ι := hq
    erw [eq]
    apply (Seat59.traceIff _ _ _ (PrimeSpectrum.comap q ⊥)).mpr
    exact zq
  let y : ↥(cut S) := ⟨z,mem⟩
  let _ := (residue S y).toAlgebra
  have base : Spec.preimage ((leaf S).fromSpecResidueField z ≫ snd S) ≫ s =
      CommRingCat.ofHom (algebraMap T (AlgebraicClosure T)) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,← Category.assoc,e]
    exact x.property
  have act : s.hom.comp (residue S y) = algebraMap T (AlgebraicClosure T) :=
    congrArg CommRingCat.Hom.hom base
  let b : fieldEmb S y := { s.hom with commutes' := fun c => DFunLike.congr_fun act c }
  exact ⟨⟨y,b⟩,e⟩

theorem finiteLevel : Finite {x // LevelPoint P S.map x} := by
  have := finiteCut S
  have : ∀ x, Finite (fieldEmb S x) := finiteEmb S
  have : Finite ↥(Set.range (point S)) := Set.finite_coe_iff.mpr (Set.finite_range _)
  exact Finite.of_injective (fun x : {x // LevelPoint P S.map x} =>
    (⟨x.val.val,exhaust S _ x.property⟩ : ↥(Set.range (point S))))
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun u : ↥(Set.range (point S)) => u.val) e)))

theorem comparison (g : Y.G.X ⟶ P.T) (h : Ratio.Presents p P g)
    (sq : Comparison.GenericSquare p S g) : S.ComparesPoints :=
  Comparison.compares p S g (finiteLevel S) h sq

end Marks

namespace Chart
open Polynomial CategoryTheory.Limits
open scoped nonZeroDivisors
attribute [local instance] Extension.sep
variable {P : Extension Y} {p : R27Transverse67.Pair Y} {I : R27Transverse67.Intersection p}
variable (S : Stein P I) {v : R}
local notation "K0" => R27Pencil59.K

theorem changeBase (eq : IntermediateField.adjoin ℚ {inc v} =
    IntermediateField.adjoin ℚ {S.parameter}) :
    ∃ b : T ≃+* R27Fibre60.E v, ∀ H : ℚ[X],
      ((b (rationalInc H) : R27Fibre60.E v) : K0) = aeval S.parameter H := by
  let z : R27Fibre60.E v := ⟨S.parameter,eq.symm ▸ IntermediateField.mem_adjoin_simple_self _ _⟩
  let φ := (aeval (R := ℚ) z).toRingHom
  have im (H : ℚ[X]) : (φ H : K0) = aeval S.parameter H := by
    exact (aeval_algHom_apply (IntermediateField.val (IntermediateField.adjoin ℚ {inc v})) z H).symm
  have inj : Function.Injective φ := fun a b e => transcendental_iff_injective.mp S.transcendental
    ((im a).symm.trans ((congrArg Subtype.val e).trans (im b)))
  let j : T →+* R27Fibre60.E v := IsFractionRing.lift inj
  have hj (H : ℚ[X]) : (j (rationalInc H) : K0) = aeval S.parameter H :=
    (congrArg Subtype.val (IsFractionRing.lift_algebraMap (K := T) inj H)).trans (im H)
  have sur : Function.Surjective j := by
    intro y
    have hy : y.val ∈ IntermediateField.adjoin ℚ {S.parameter} := eq.le y.property
    obtain ⟨a,b,frac⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp hy
    refine ⟨rationalInc a / rationalInc b,Subtype.ext ?_⟩
    rw [map_div₀]
    change (j (rationalInc a) : K0) / (j (rationalInc b) : K0) = _
    rw [hj,hj]
    exact frac.symm
  exact ⟨RingEquiv.ofBijective j ⟨j.injective,sur⟩,hj⟩

theorem dominant {B : Type} [CommRing B] [IsDomain B] (i : B →+* K0)
    (inj : Function.Injective i) : IsDominant (spMap i) := by
  have b : PrimeSpectrum.comap i ⊥ = ⊥ := by
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.asIdeal_bot]
    exact Ideal.comap_bot_of_injective _ inj
  constructor
  intro x
  apply closure_mono (Set.singleton_subset_iff.mpr
    (show (⊥ : PrimeSpectrum B) ∈ Set.range (spMap i) from ⟨(⊥ : PrimeSpectrum K0),b⟩))
  change x ∈ closure ({⊥} : Set (PrimeSpectrum B))
  rw [PrimeSpectrum.closure_singleton,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.zeroLocus_bot]
  trivial

theorem specComp {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (i : B →+* D) (k : A →+* B) :
    spMap i ≫ spMap k = spMap (i.comp k) := by
  rw [spMap,spMap,spMap,CommRingCat.ofHom_comp,Spec.map_comp]

theorem agreement (b : T ≃+* R27Fibre60.E v)
    (hb : ∀ H : ℚ[X], ((b (rationalInc H) : R27Fibre60.E v) : K0) = aeval S.parameter H) :
    spMap (j v) ≫ Y.G.base.ι ≫ S.map = spMap ((scalar v).comp b.toRingHom) ≫ eta P := by
  have : IsDomain (FibreRing v) := Function.Injective.isDomain (toField v) (toField_injective v)
  let i := (toField v).toRingHom
  have := dominant i (toField_injective v)
  apply ext_of_isDominant_of_isSeparated P.π (R27Smooth62.ratUnique _ _) (spMap i)
  have left : i.comp (j v) = inc := RingHom.ext (toField_j v)
  have right : (i.comp ((scalar v).comp b.toRingHom)).comp rationalInc =
      (aeval (R := ℚ) S.parameter).toRingHom := by
    apply RingHom.ext
    intro H
    exact ((toField v).commutes _).trans (hb H)
  erw [← Category.assoc,specComp,left,S.generic,← Category.assoc,specComp,
    R27Transverse67.eta,← Category.assoc,specComp,right]

variable (H : FibreRing v ≃ₐ[R27Fibre60.E v] Polynomial (R27Fibre60.E v))

theorem prime (reg : R27Classification58.Regular f) (pr : Prime (f - (Y.r : R)))
    (eq : IntermediateField.adjoin ℚ {inc v} = IntermediateField.adjoin ℚ {S.parameter}) :
    Prime (H (j v (f - (Y.r : R)))) := by
  let a := f - (Y.r : R)
  have tr := S.transverseLevel reg
  rw [← eq] at tr
  have nonunit : ¬IsUnit (j v a) := by
    intro unit
    obtain ⟨r,_,hr⟩ := Polynomial.isUnit_iff.mp (unit.map H)
    have c : scalar v r = j v a := H.injective ((H.commutes r).trans hr)
    have e : inc a = algebraMap (R27Fibre60.E v) K0 r :=
      (toField_j v a).symm.trans ((congrArg (toField v) c.symm).trans ((toField v).commutes r))
    exact tr (e.symm ▸ isAlgebraic_algebraMap r)
  have dis : Disjoint (R27Fibre60.S v : Set R) (Ideal.span {a} : Ideal R) := by
    apply Set.disjoint_left.mpr
    intro d hd h
    exact nonunit (isUnit_of_dvd_unit (map_dvd (j v) (Ideal.mem_span_singleton.mp h))
      (IsLocalization.map_units (FibreRing v) (⟨d,hd⟩ : R27Fibre60.S v)))
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (R27Fibre60.S v) (FibreRing v)
    (Ideal.span {a}) ((Ideal.span_singleton_prime pr.ne_zero).mpr pr) dis
  rw [Ideal.map_span,Set.image_singleton] at hp
  exact (MulEquiv.prime_iff H).mpr ((Ideal.span_singleton_prime
    ((map_ne_zero_iff _ (j_injective v)).mpr pr.ne_zero)).mp hp)

local notation "Ω" => AlgebraicClosure T

theorem oneRoot (one : S.hits = 1) (b : T ≃+* R27Fibre60.E v)
    (hb : ∀ D : ℚ[X], ((b (rationalInc D) : R27Fibre60.E v) : K0) = aeval S.parameter D)
    (c d : Ω)
    (hc : ((H (j v (f - (Y.r : R)))).map ((algebraMap T Ω).comp b.symm.toRingHom)).IsRoot c)
    (hd : ((H (j v (f - (Y.r : R)))).map ((algebraMap T Ω).comp b.symm.toRingHom)).IsRoot d) :
    c = d := by
  let e := (algebraMap T Ω).comp b.symm.toRingHom
  let t (x : Ω) := (eval₂RingHom e x).comp H.toRingEquiv.toRingHom
  let w (x : Ω) := (t x).comp (j v)
  have win (x : Ω) (hx : ((H (j v (f - (Y.r : R)))).map e).IsRoot x) :
      ∃ y : {y // LevelPoint P S.map y}, y.val.val ≫ pullback.fst S.map (eta P) =
        spMap (w x) ≫ Y.G.base.ι := by
    let a := spMap (w x) ≫ Y.G.base.ι
    let k := spMap (algebraMap T Ω)
    have base : (t x).comp ((scalar v).comp b.toRingHom) = algebraMap T Ω := by
      apply RingHom.ext
      intro z
      change eval₂ e x (H (algebraMap _ _ (b z))) = _
      rw [H.commutes]
      change eval₂ e x (C (b z)) = _
      rw [eval₂_C]
      exact congrArg (algebraMap T Ω) (b.symm_apply_apply _)
    have eq : a ≫ S.map = k ≫ eta P := by
      unfold a w k
      erw [← specComp,Category.assoc,Category.assoc,agreement S b hb,← Category.assoc,
        specComp,base]
    have zero : w x (f - (Y.r : R)) = 0 := by
      exact (eval_map e x).symm.trans hx
    exact ⟨⟨⟨pullback.lift a k eq,pullback.lift_snd _ _ _⟩,w x,pullback.lift_fst _ _ _,zero⟩,
      pullback.lift_fst _ _ _⟩
  obtain ⟨s,hs⟩ := win c hc
  obtain ⟨r,hr⟩ := win d hd
  have sub := (Nat.card_eq_one_iff_unique.mp (S.countLevel.symm.trans one)).1
  have := Y.G.base.openPlane
  have ew : spMap (w c) = spMap (w d) := by
    apply (cancel_mono Y.G.base.ι).mp
    rw [← hs,← hr,sub.elim s r]
  have tt : t c = t d := IsLocalization.ringHom_ext (R27Fibre60.S v)
    (congrArg CommRingCat.Hom.hom (Spec.map_injective ew))
  have z := DFunLike.congr_fun tt (H.symm X)
  change eval₂ e c (H (H.symm X)) = eval₂ e d (H (H.symm X)) at z
  rwa [H.apply_symm_apply,eval₂_X,eval₂_X] at z

theorem degree (reg : R27Classification58.Regular f) (pr : Prime (f - (Y.r : R)))
    (eq : IntermediateField.adjoin ℚ {inc v} = IntermediateField.adjoin ℚ {S.parameter})
    (one : S.hits = 1) : (H (j v f)).natDegree = 1 := by
  obtain ⟨b,hb⟩ := changeBase S eq
  let Q := H (j v (f - (Y.r : R)))
  let e := (algebraMap T Ω).comp b.symm.toRingHom
  have ir : Irreducible Q := (prime S H reg pr eq).irreducible
  have sep : (Q.map e).Separable := ir.separable.map
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (Q.map e) (by
    rw [degree_map]; exact (degree_pos_of_irreducible ir).ne')
  have roots : (Q.map e).roots = {x} := by
    apply ((nodup_roots sep).ext (Multiset.nodup_singleton _)).mpr
    intro y
    rw [mem_roots sep.ne_zero,Multiset.mem_singleton]
    exact ⟨fun hy => oneRoot S H one b hb y x hy hx,fun h => h.symm ▸ hx⟩
  have d := (IsAlgClosed.splits (Q.map e)).natDegree_eq_card_roots
  rw [roots,Multiset.card_singleton,natDegree_map] at d
  unfold Q at d
  rw [map_sub,map_sub,map_natCast,map_natCast,← map_natCast (C : R27Fibre60.E v →+* Polynomial (R27Fibre60.E v)),natDegree_sub_C] at d
  exact d

/-- Normalize the rational variable before extending scalars, as in
AffineChart.replace. -/
theorem rational (tr : Transcendental ℚ v) (deg : (H (j v f)).natDegree = 1) :
    Coordinate v f := by
  have := parameterFraction tr
  let ρ := IsLocalization.algEquiv ℚ[X]⁰ (R27Fibre60.E v) T
  let σ := Polynomial.mapEquiv ρ.toRingEquiv
  let φ := σ.toRingHom.comp (H.toRingEquiv.toRingHom.comp (j v))
  have base (a : ℚ[X]) : φ (atBase v a) = C (rationalInc a) := by
    change σ (H (j v (atBase v a))) = _
    rw [← commute]
    change σ (H (algebraMap (R27Fibre60.E v) (FibreRing v) (param v a))) = _
    rw [H.commutes]
    change Polynomial.map ρ.toRingEquiv.toRingHom (C (param v a)) = _
    rw [map_C]
    exact congrArg C (ρ.commutes a)
  let Q := φ f
  have d : Q.natDegree = 1 := (natDegree_map (p := H (j v f)) ρ.toRingEquiv.toRingHom).trans deg
  have dn : Q ≠ 0 := fun e => by simp [e] at d
  have lin := eq_X_add_C_of_degree_eq_one
    (show Q.degree = 1 by rw [degree_eq_natDegree dn,d]; rfl)
  let W := C Q.leadingCoeff⁻¹ * (X - C (Q.coeff 0))
  have a : Q.comp W = X := by
    conv => lhs; arg 1; rw [lin]
    rw [add_comp,mul_comp,C_comp,X_comp,C_comp]
    unfold W
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr dn),map_one,one_mul,
      sub_add_cancel]
  have b : W.comp Q = X := by
    unfold W
    rw [mul_comp,C_comp,sub_comp,X_comp,C_comp]
    conv => lhs; arg 2; lhs; rw [lin]
    rw [add_sub_cancel_right,← mul_assoc,← map_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr dn),
      map_one,one_mul]
  have inj : Function.Injective (compRingHom W) := by
    intro u w h
    have g := congrArg (fun r : T[X] => r.comp Q) (show u.comp W = w.comp W from h)
    rwa [comp_assoc,comp_assoc,b,comp_X,comp_X] at g
  exact ⟨(compRingHom W).comp φ,inj.comp (σ.injective.comp (H.injective.comp (j_injective v))),
    fun p => by change (φ (atBase v p)).comp W = _; rw [base,C_comp],a⟩

/-- Retain the image of the coordinate in the base-change construction
of R27Pencil59.baseChange. The inverse is checked on the extended plane. -/
theorem overConstants {v u : R} (coord : Coordinate v u) :
    ∃ H : AffineChart v, H.φ (extend L u) = X := by
  obtain ⟨nc,d,hd,gen⟩ := generate coord
  obtain ⟨φ,_,hv,hu⟩ := coord
  let F := R27Sector65.L
  let i := R27Transverse67.extQ
  let j := algebraMap F[X] (RatFunc F)
  let r := j.comp (mapRingHom i)
  have ri : Function.Injective r := (RatFunc.algebraMap_injective F).comp
    (Polynomial.map_injective i i.injective)
  let l : T →+* RatFunc F := IsFractionRing.lift ri
  have lq (p : ℚ[X]) : l (rationalInc p) = j (p.map i) :=
    IsFractionRing.lift_algebraMap ri p
  let m : R →+* PlaneL F := MvPolynomial.map i
  let e := mapRingHom l
  let a : F →+* Polynomial (RatFunc F) := C.comp (j.comp C)
  let ψ := MvPolynomial.eval₂Hom a (fun n : Fin 2 => e (φ (MvPolynomial.X n)))
  have ψc (x : F) : ψ (MvPolynomial.C x) = C (j (C x)) := MvPolynomial.eval₂Hom_C _ _ _
  have comm : ψ.comp m = e.comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change ψ (MvPolynomial.map i (MvPolynomial.C x)) = (φ (MvPolynomial.C x)).map l
      rw [MvPolynomial.map_C,ψc,← baseC v,hv,map_C,lq,map_C]
    intro n
    change ψ (MvPolynomial.map i (MvPolynomial.X n)) = _
    rw [MvPolynomial.map_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have ψv : ψ (m v) = C (j X) := by
    change (ψ.comp m) v = _
    rw [comm]
    change (φ v).map l = _
    rw [← baseX v,hv,map_C,lq,map_X]
  have ψu : ψ (m u) = X := by
    change (ψ.comp m) u = _
    rw [comm]
    change (φ u).map l = _
    rw [hu,map_X]
  let b : F[X] →+* PlaneL F := eval₂RingHom MvPolynomial.C (m v)
  have ψb : ψ.comp b = C.comp j := by
    apply Polynomial.ringHom_ext
    · intro x
      change ψ (eval₂ MvPolynomial.C (m v) (C x)) = C (j (C x))
      rw [eval₂_C,ψc]
    change ψ (eval₂ MvPolynomial.C (m v) X) = C (j X)
    rw [eval₂_X,ψv]
  refine ⟨⟨ψ,?_,fun p => DFunLike.congr_fun ψb p⟩,ψu⟩
  let J := FractionRing (PlaneL F)
  let ι := algebraMap (PlaneL F) J
  have ii : Function.Injective ι := IsFractionRing.injective _ _
  have bi : Function.Injective b := by
    have hi : Function.Injective (ψ.comp b) := by
      rw [ψb]
      exact C_injective.comp (RatFunc.algebraMap_injective F)
    exact fun _ _ h => hi (congrArg ψ h)
  let γ : RatFunc F →+* J := IsFractionRing.lift (g := ι.comp b) (ii.comp bi)
  let θ : Polynomial (RatFunc F) →+* J := eval₂RingHom γ (ι (m u))
  have θc (p : F[X]) : θ (C (j p)) = ι (b p) := by
    change eval₂ γ (ι (m u)) (C (j p)) = _
    rw [eval₂_C]
    exact IsFractionRing.lift_algebraMap (g := ι.comp b) (ii.comp bi) p
  have fix (x : F) : θ (ψ (MvPolynomial.C x)) = ι (MvPolynomial.C x) := by
    rw [ψc,θc]
    exact congrArg ι (eval₂_C _ _)
  have eq : (θ.comp ψ).comp m = ι.comp m := by
    apply rigid gen
    · intro x
      simp only [m,RingHom.comp_apply,MvPolynomial.map_C,fix]
    · simp only [RingHom.comp_apply,ψv,θc]
      exact congrArg ι (eval₂_X _ _)
    · simp only [RingHom.comp_apply,ψu]
      exact eval₂_X _ _
    have ai : Function.Injective (atBase v) := transcendental_iff_injective.mp (nonconstant nc)
    intro h
    apply hd
    apply ii.comp ((MvPolynomial.map_injective (σ := Fin 2) i i.injective).comp ai)
    simpa only [Function.comp_apply,map_zero,RingHom.comp_apply,m] using h
  have back : θ.comp ψ = ι := by
    apply MvPolynomial.ringHom_ext fix
    intro n
    have h := DFunLike.congr_fun eq (MvPolynomial.X n)
    simp only [RingHom.comp_apply,m,MvPolynomial.map_X] at h
    exact h
  have hi : Function.Injective (θ.comp ψ) := back.symm ▸ ii
  exact fun _ _ h => hi (congrArg θ h)


def AffineLeaf : Prop :=
  S.self = 0 → S.logDegree = 0 → S.genus = 0 → S.hits = 1 → S.infinity = 1 →
  ∃ v : R, IntermediateField.adjoin ℚ {inc v} = IntermediateField.adjoin ℚ {S.parameter} ∧
    Nonempty (FibreRing v ≃ₐ[R27Fibre60.E v] Polynomial (R27Fibre60.E v))

theorem lineChart (reg : R27Classification58.Regular f) (pr : Prime (f - (Y.r : R)))
    (aff : AffineLeaf S) : S.LineChart := by
  intro a b c one d
  obtain ⟨v,eq,⟨H⟩⟩ := aff a b c one d
  have tr : Transcendental ℚ v := by
    apply R27Pencil59.nonconstant
    intro x h
    have m : S.parameter ∈ IntermediateField.adjoin ℚ {inc v} :=
      eq.ge (IntermediateField.mem_adjoin_simple_self _ _)
    obtain ⟨l,r,e⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp m
    have ex : inc v = algebraMap ℚ K0 x := by
      rw [h,IsScalarTower.algebraMap_apply ℚ R K0]
      rfl
    rw [ex,aeval_algebraMap_apply,aeval_algebraMap_apply,← map_div₀] at e
    exact S.transcendental (e.symm ▸ isAlgebraic_algebraMap _)
  have coord := rational H tr (degree S H reg pr eq one)
  obtain ⟨D,im⟩ := overConstants coord
  refine ⟨v,D,eq,X,1,by simp,?_⟩
  simp [im]

end Chart

/-! Assembly at the selected witness. No identification of the raw
morphism with a connected pencil is made. -/
theorem ratioWork (tails : Tails) (w : NumericalWork tails) :
    Work tails fun _ _ _ Y P => ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ p : R27Transverse67.Pair Y, ∃ h : Numerical p,
        (∀ x, PrincipalPair p (realized p h).frame x) ∧
        ∃ g : Y.G.X ⟶ P.T, Ratio.Presents p P g := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb q
  have h := w s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb q
  let I := realized q h
  have free := I.free low
  obtain ⟨g,gl⟩ := Ratio.glue q I.frame R27Terminal63.target free
  exact ⟨h,free,g,R27Smooth62.ratUnique _ _,
    fun _ _ a nz => Ratio.onPlane q I.frame R27Terminal63.target free gl a nz⟩

def ConnectedWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y P => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ (p : R27Transverse67.Pair Y) (h : Numerical p),
      (∀ x, PrincipalPair p (realized p h).frame x) →
      ∀ g : Y.G.X ⟶ P.T, Ratio.Presents p P g →
        ∃ S : Stein P (realized p h), Comparison.GenericSquare p S g ∧ Chart.AffineLeaf S

theorem incidenceWork (tails : Tails) (w : NumericalWork tails) (post : ConnectedWork tails) :
    R27Transverse67.IncidenceWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb q
  obtain ⟨h,_,g,agrees⟩ := ratioWork tails w s t f hs hd hi hu ns arc cl ge cmp sm miss low res
    obs neg nc rigid nb q
  refine ⟨realized q h,fun free => ?_⟩
  obtain ⟨S,sq,aff⟩ := post s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg
    nc rigid nb q h free g agrees
  have prime : Prime (f - (z.fixed.r : R)) := by simpa using primeLevel hs arc z.fixed.r
  exact ⟨S,Marks.comparison S g agrees sq,Chart.lineChart S (domainRegular f _ ns) prime aff⟩

theorem bridge (tails : Tails) (w : R27Transverse67.IncidenceWork tails) :
    R27Composed67.TransverseInput tails :=
  R27Transverse67.incidence tails w

theorem consumer (tails : Tails) (w : R27Transverse67.IncidenceWork tails)
    (payment : R27Composed67.GeometricInput tails) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual tails) : PolynomialValues.Statement :=
  R27Composed67.applyAt tv tails (bridge tails w) payment planes

theorem selected (w : R27Transverse67.IncidenceWork R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  R27Composed67.finalApplication tv (bridge R27Transverse67.tails67 w) payment planes

theorem strongest (tails : Tails) (w : NumericalWork tails) (post : ConnectedWork tails)
    (payment : R27Composed67.GeometricInput tails) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual tails) : PolynomialValues.Statement :=
  consumer tails (incidenceWork tails w post) payment tv planes

theorem strongestSelected (w : NumericalWork R27Transverse67.tails67)
    (post : ConnectedWork R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  selected (incidenceWork R27Transverse67.tails67 w post) payment tv planes

end R27Intersection68
end
