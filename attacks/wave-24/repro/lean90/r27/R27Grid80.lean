import Pencil

namespace R27Grid80
open CategoryTheory AlgebraicGeometry NumberField
open OAI.NumberTheory.Vojta
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
set_option maxHeartbeats 1800000
noncomputable section

variable {K : Type} [Field K] {X Y : Scheme.{0}}

/-- Discreteness of the fibres follows on affine charts. -/
theorem etaleDiscrete (p : Y ⟶ X) [Etale p] : LocallyQuasiFinite p := by
  constructor
  intro U hu V hv e
  let f := (p.appLE U V e).hom
  let := f.toAlgebra
  have : Algebra.FiniteType Γ(X, U) Γ(Y, V) := p.finiteType_appLE hu hv e
  have : Algebra.FormallyUnramified Γ(X, U) Γ(Y, V) :=
    RingHom.Etale.formallyUnramified f (Etale.etale_appLE (f := p) hu hv e)
  exact inferInstanceAs (Algebra.QuasiFinite Γ(X, U) Γ(Y, V))

theorem stalkProper (D : X.IdealSheafData) (x : X) (hx : x ∈ D.support) :
    idealAt D x ≠ ⊤ := by
  have h : idealAt D x ≤ IsLocalRing.maximalIdeal (O x) := by
    refine iSup_le fun U => iSup_le fun hu => Ideal.map_le_iff_le_comap.mpr ?_
    intro a ha
    apply Ideal.mem_comap.mpr
    apply (IsLocalRing.mem_maximalIdeal _).mpr
    have hv := Scheme.IdealSheafData.mem_support_iff.mp hx U
    change x ∈ ⋂ b ∈ D.ideal U, (X.basicOpen b : Set X)ᶜ at hv
    exact fun u => Set.mem_iInter₂.mp hv a ha ((X.mem_basicOpen a x hu).mpr u)
  exact fun ht => (IsLocalRing.maximalIdeal.isMaximal (O x)).ne_top
    (top_unique (ht ▸ h))

/-- Over the generic point the étale lift has no strict generalization.
The crossing therefore has an empty list of parameters. -/
theorem supportProper [IsIntegral X] (D : X.IdealSheafData) (hd : HasNormalCrossings D) :
    (D.support : Set X) ≠ Set.univ := by
  obtain ⟨Y,p,hp,y,hy,cy⟩ := hd (genericPoint X)
  have := etaleDiscrete p
  have hm : IsMax y := by
    intro z hz
    have s := Scheme.le_iff_specializes.mp hz
    have eq : p z = genericPoint X := by
      have hs := s.map p.continuous
      rw [hy] at hs
      exact (hs.antisymm (genericPoint_specializes _)).eq
    exact ((p.isDiscrete_preimage_singleton (genericPoint X)).eq_of_specializes s eq hy).le
  obtain ⟨ι,fi,z,_,_,dim,n,i,_,h⟩ := cy
  have hz : Nat.card ι = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hm] at dim
    simpa using dim.symm
  have := Finite.card_eq_zero_iff.mp hz
  have : IsEmpty (Fin n) := ⟨fun j => isEmptyElim (i j)⟩
  have ht : idealAt (D.comap p) y = ⊤ := by rw [h]; simp
  intro hall
  apply stalkProper (D.comap p) y _ ht
  rw [Scheme.IdealSheafData.support_comap]
  exact (show p y ∈ (D.support : Set X) by rw [hall]; trivial)

theorem affineCountable [NumberField K] (π : X ⟶ sp K) [LocallyOfFiniteType π]
    (U : X.Opens) (hu : IsAffineOpen U) : Countable Γ(X, U) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have : Countable Γ(sp K, ⊤) :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).surjective.countable
  have hf := π.finiteType_appLE (isAffineOpen_top (sp K)) hu (by simp)
  let := (π.appLE ⊤ U (by simp)).hom.toAlgebra
  unfold RingHom.FiniteType at hf
  obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp hf
  exact hf.countable

def Allowed (D : X.IdealSheafData) (T : Set X) : Prop :=
  IsClosed T ∧ T ≠ Set.univ ∧ (D.support : Set X) ⊆ T

def Exhausts (D : X.IdealSheafData) (Z : ℕ → Set X) : Prop :=
  Monotone Z ∧ (∀ n, Allowed D (Z n)) ∧
    ∀ T : Set X, IsClosed T → T ≠ Set.univ → ∃ n, T ⊆ Z n

theorem genericAvoids [IsIntegral X] {T : Set X} (c : IsClosed T) (p : T ≠ Set.univ) :
    genericPoint X ∉ T :=
  fun h => p (Set.eq_univ_of_univ_subset (((genericPoint_spec X).mem_closed_set_iff c).mp h))

/-- One affine, one enumeration and all finite prefixes. -/
theorem exhaustion [NumberField K] (π : X ⟶ sp K) [LocallyOfFiniteType π] [IsIntegral X]
    (D : X.IdealSheafData) (hd : (D.support : Set X) ≠ Set.univ) :
    ∃ Z, Exhausts D Z := by
  obtain ⟨U,hu,hη,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have := affineCountable π U hu
  have : Nonempty {a : Γ(X, U) // a ≠ 0} := by
    refine ⟨1, fun h => ?_⟩
    have ha : genericPoint X ∈ X.basicOpen (1 : Γ(X, U)) := by rw [X.basicOpen_one]; exact hη
    rw [h, X.basicOpen_zero] at ha
    exact ha
  obtain ⟨f,hf⟩ := exists_surjective_nat {a : Γ(X, U) // a ≠ 0}
  let T := fun n => (X.basicOpen (f n).val : Set X)ᶜ
  have hn (n : ℕ) : genericPoint X ∉ T n := by
    intro h
    apply (f n).property
    apply eq_zero_of_basicOpen_eq_bot
    apply le_bot_iff.mp
    intro x hx
    exact (h (((genericPoint_spec X).mem_open_set_iff (X.basicOpen (f n).val).isOpen).mpr
      ⟨x, trivial, hx⟩)).elim
  let Z := fun n : ℕ => (D.support : Set X) ∪ ⋃ i ∈ Finset.range (n+1), T i
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro n m h x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp hx
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.range_mono (Nat.succ_le_succ h) hi, hit⟩)
  · intro n
    refine ⟨D.support.isClosed.union (isClosed_biUnion_finset fun i _ =>
      (X.basicOpen (f i).val).isOpen.isClosed_compl), ?_, Set.subset_union_left⟩
    intro e
    have hm : genericPoint X ∈ Z n := by rw [e]; trivial
    rcases hm with h | h
    · exact genericAvoids D.support.isClosed hd h
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp h
    exact hn i hi
  · intro S c p
    let V : X.Opens := ⟨Sᶜ,c.isOpen_compl⟩
    obtain ⟨a,ha,hg⟩ := hu.exists_basicOpen_le
      (show V from ⟨genericPoint X,genericAvoids c p⟩) hη
    have a0 : a ≠ 0 := by intro e; rw [e,X.basicOpen_zero] at hg; exact hg
    obtain ⟨n,he⟩ := hf ⟨a,a0⟩
    refine ⟨n, fun x hx => Or.inr (Set.mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩)⟩
    change x ∉ X.basicOpen (f n).val
    rw [he]
    exact fun h => ha h hx

variable [NumberField K] {π : X ⟶ sp K} (D : X.IdealSheafData) (A : X.Modules) (M : CountingModel π) (ε : ℝ)

def Estimate : Prop :=
  ∃ Z, Allowed D Z ∧ ∀ h B : AlgPt π → ℝ,
    Weil (logCanonicalBundle π D) h → Weil A B → ∃ C : ℝ,
      ∀ (x : AlgPt π) (P : FieldOfDefinition x), supp x.val ∉ Z → Module.finrank K P.F ≤ 1 →
        h x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * B x + C

def ExcessAt (h B : AlgPt π → ℝ) (x : AlgPt π) (P : FieldOfDefinition x) : ℝ :=
  h x - normalizedLogDiscriminant P.F - count M D.support P.desc - ε * B x

def Bad (Z : Set X) (h B : AlgPt π → ℝ) (k : ℕ) : Prop :=
  ∃ (x : AlgPt π) (P : FieldOfDefinition x), supp x.val ∉ Z ∧ Module.finrank K P.F ≤ 1 ∧
    (k : ℝ) < ExcessAt D M ε h B x P

def Rows (Z : ℕ → Set X) : Prop :=
  ∀ n, ∃ h B : AlgPt π → ℝ, Weil (logCanonicalBundle π D) h ∧ Weil A B ∧
    ∀ k : ℕ, 0 < k → Bad D M ε (Z n) h B k

theorem bound_iff (h B : AlgPt π → ℝ) (x : AlgPt π) (P : FieldOfDefinition x) (C : ℝ) :
    h x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * B x + C ↔
      ExcessAt D M ε h B x P ≤ C := by
  unfold ExcessAt
  constructor <;> intro u <;> linarith only [u]

theorem largeIndex (C : ℝ) : ∃ k : ℕ, 0 < k ∧ C < k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max C 0)
  exact ⟨k, by exact_mod_cast (lt_of_le_of_lt (le_max_right C 0) hk),
    lt_of_le_of_lt (le_max_left C 0) hk⟩

/-- Failure gives a whole row even for a prescribed admissible set. -/
theorem failureRow (fail : ¬ Estimate D A M ε) (T : Set X) (ht : Allowed D T) :
    ∃ h B : AlgPt π → ℝ, Weil (logCanonicalBundle π D) h ∧ Weil A B ∧
      ∀ k : ℕ, 0 < k → Bad D M ε T h B k := by
  by_contra hr
  apply fail
  refine ⟨T,ht,?_⟩
  intro h B hh hb
  by_contra hC
  apply hr
  refine ⟨h,B,hh,hb,fun k _ => ?_⟩
  by_contra bad
  apply hC
  refine ⟨k,fun x P hx hp => (bound_iff D M ε h B x P k).mpr ?_⟩
  exact le_of_not_gt fun gt => bad ⟨x,P,hx,hp,gt⟩

theorem rows_iff {Z : ℕ → Set X} (hz : Exhausts D Z) :
    Rows D A M ε Z ↔ ¬ Estimate D A M ε := by
  constructor
  · rintro rows ⟨T,ht,est⟩
    obtain ⟨i,hi⟩ := hz.2.2 T ht.1 ht.2.1
    obtain ⟨h,B,hh,hb,bad⟩ := rows i
    obtain ⟨C,hC⟩ := est h B hh hb
    obtain ⟨k,hk,hck⟩ := largeIndex C
    obtain ⟨x,P,hx,hp,gt⟩ := bad k hk
    exact (hck.trans gt).not_ge ((bound_iff D M ε h B x P C).mp
      (hC x P (fun h => hx (hi h)) hp))
  · exact fun fail n => failureRow D A M ε fail _ (hz.2.1 n)

theorem failure_iff [IsIntegral X] [LocallyOfFiniteType π]
    (hd : HasNormalCrossings D) :
    ¬ Estimate D A M ε ↔ ∃ Z, Exhausts D Z ∧ Rows D A M ε Z := by
  constructor
  · intro fail
    obtain ⟨Z,hz⟩ := exhaustion π D (supportProper D hd)
    exact ⟨Z,hz,(rows_iff D A M ε hz).mpr fail⟩
  · rintro ⟨Z,hz,hr⟩
    exact (rows_iff D A M ε hz).mp hr

theorem emptyPairs [IsIntegral X] (hd : HasNormalCrossings D)
    (empty : ¬ ∃ h B : AlgPt π → ℝ, Weil (logCanonicalBundle π D) h ∧ Weil A B) :
    Estimate D A M ε :=
  ⟨D.support,⟨D.support.isClosed,supportProper D hd,Set.Subset.rfl⟩,
    fun h B hh hb => (empty ⟨h,B,hh,hb⟩).elim⟩

def BoundedChange (π : X ⟶ sp K) (L : X.Modules) : Prop :=
  ∀ f g : AlgPt π → ℝ, Weil L f → Weil L g → ∃ C : ℝ, ∀ x, |f x - g x| ≤ C

/-- Enough for the grid even when existence of presentations is unavailable. -/
def PresentedChange (π : X ⟶ sp K) (L : X.Modules) : Prop :=
  ∀ f g : AlgPt π → ℝ, Weil L f → Weil L g → ∃ C : ℝ,
    ∀ x, ∀ _ : FieldOfDefinition x, |f x - g x| ≤ C

omit [NumberField K] in
theorem presented {L : X.Modules} (h : BoundedChange π L) : PresentedChange π L := by
  intro f g hf hg
  obtain ⟨a,ha⟩ := h f g hf hg
  exact ⟨a,fun x _ => ha x⟩

def Escapes (Z : ℕ → Set X) : Prop :=
  ∃ (h B : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h ∧ Weil A B ∧
    ∃ (x : ℕ → AlgPt π) (P : ∀ n, FieldOfDefinition (x n)), ∀ n,
      supp (x n).val ∉ Z n ∧ Module.finrank K (P n).F ≤ 1 ∧
        (n : ℝ) < ExcessAt D M ε h B (x n) (P n)

/-- The threshold is chosen only after paying both comparison constants for row n. -/
theorem escapeOfPresented (he : 0 < ε) (ch : PresentedChange π (logCanonicalBundle π D))
    (cb : PresentedChange π A) {Z : ℕ → Set X} (rows : Rows D A M ε Z) :
    Escapes D A M ε Z := by
  obtain ⟨g,E,hg,hE,_⟩ := rows 0
  have step (n : ℕ) : Bad D M ε (Z n) g E n := by
    obtain ⟨h,B,hh,hB,hrow⟩ := rows n
    obtain ⟨a,ha⟩ := ch h g hh hg
    obtain ⟨b,hb⟩ := cb E B hE hB
    obtain ⟨k,hk,t⟩ := largeIndex (n + (a + ε * b))
    obtain ⟨x,P,hx,hp,gt⟩ := hrow k hk
    refine ⟨x,P,hx,hp,?_⟩
    unfold ExcessAt at *
    linarith only [t,gt,(abs_le.mp (ha x P)).2,mul_le_mul_of_nonneg_left (abs_le.mp (hb x P)).2 he.le]
  unfold Bad at step
  choose x P h using step
  exact ⟨g,E,hg,hE,x,P,h⟩

theorem escapeOfChange (he : 0 < ε) (ch : BoundedChange π (logCanonicalBundle π D))
    (cb : BoundedChange π A) {Z : ℕ → Set X} (rows : Rows D A M ε Z) :
    Escapes D A M ε Z :=
  escapeOfPresented D A M ε he (presented ch) (presented cb) rows

theorem rowsOfEscape {Z : ℕ → Set X} (hz : Monotone Z) (esc : Escapes D A M ε Z) :
    Rows D A M ε Z := by
  obtain ⟨g,E,hg,hE,x,P,h⟩ := esc
  intro n
  refine ⟨g,E,hg,hE,fun k _ => ?_⟩
  obtain ⟨hx,hp,ht⟩ := h (max n k)
  refine ⟨_,_,fun hz' => hx (hz (le_max_left n k) hz'),hp,?_⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right n k)) ht

omit [NumberField K] in
theorem rankOne {x : AlgPt π} (P : FieldOfDefinition x) :
    Module.finrank K P.F ≤ 1 ↔ P.F = ⊥ := by
  have := P.finite
  rw [← IntermediateField.finrank_eq_one_iff]
  exact ⟨fun le => le_antisymm le (Module.finrank_pos (R := K) (M := P.F)),fun e => e.le⟩

section Rational

omit [NumberField K]

theorem bottomIso (E : IntermediateField K (AlgebraicClosure K)) (he : E = ⊥) :
    IsIso (spMap (algebraMap K E)) := by
  subst E
  let e := (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.toRingEquiv.toCommRingCatIso
  exact inferInstanceAs (IsIso (Spec.map e.hom))

theorem pointKernel {F : Type} [Field F] (x : sp F ⟶ X) :
    x.ker.radical = x.ker := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.radical_ideal,Scheme.Hom.ker_apply]
  apply Ideal.IsRadical.radical
  intro a h
  obtain ⟨n,hn⟩ := h
  rw [RingHom.mem_ker,map_pow] at hn
  exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨n,hn⟩)

/-- A degree-one presentation gives a section up to the literal bottom isomorphism.
Every geometric lift of its support factors through its closed image. -/
theorem uniqueLift [IsSeparated π] {x y : AlgPt π} (P : FieldOfDefinition x)
    (hp : Module.finrank K P.F ≤ 1) (hs : supp x.val = supp y.val) : x = y := by
  have hπ : IsIso (P.desc.val ≫ π) := by
    rw [P.desc.property]
    exact bottomIso P.F ((rankOne P).mp hp)
  have := IsClosedImmersion.of_comp P.desc.val π
  have hr : Set.range y.val ⊆ Set.range P.desc.val := by
    rintro _ ⟨z,rfl⟩
    have hy : y.val z = supp x.val := by rw [hs]; exact congrArg y.val (Subsingleton.elim _ _)
    rw [hy]
    unfold supp
    rw [← P.extends_eq]
    exact ⟨spMap P.F.val.toRingHom (IsLocalRing.closedPoint (AlgebraicClosure K)),rfl⟩
  have hk : P.desc.val.ker ≤ y.val.ker := by
    have hsub : y.val.ker.support ≤ P.desc.val.ker.support := by
      change (y.val.ker.support : Set X) ⊆ _
      rw [Scheme.Hom.support_ker]
      exact closure_minimal (hr.trans P.desc.val.range_subset_ker_support) P.desc.val.ker.support.isClosed
    have h := Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp hsub
    rwa [Scheme.IdealSheafData.vanishingIdeal_support,pointKernel] at h
  let l := IsClosedImmersion.lift P.desc.val y.val hk
  have hl : l ≫ P.desc.val = y.val := IsClosedImmersion.lift_fac _ _ _
  have he : spMap P.F.val.toRingHom = l := by
    apply (cancel_mono (P.desc.val ≫ π)).mp
    rw [← Category.assoc,← Category.assoc,P.extends_eq,hl,x.property,y.property]
  exact Subtype.ext (P.extends_eq.symm.trans (by rw [he,hl]))

def RationalOff (π : X ⟶ sp K) (T : Set X) : Set (AlgPt π) :=
  {x | supp x.val ∉ T ∧ ∃ P : FieldOfDefinition x, Module.finrank K P.F ≤ 1}

theorem finiteLifts [IsSeparated π] {T : Set X}
    (h : ((fun x : AlgPt π => supp x.val) '' RationalOff π T).Finite) :
    (RationalOff π T).Finite := by
  apply h.of_finite_image
  rintro x ⟨_,P,hp⟩ y _ he
  exact uniqueLift P hp he

end Rational

theorem lowerTerms (x : AlgPt π) (P : FieldOfDefinition x) :
    0 ≤ normalizedLogDiscriminant P.F ∧ 0 ≤ count M D.support P.desc := by
  constructor
  · apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero P.F)
  · apply div_nonneg _ (Nat.cast_nonneg _)
    refine finsum_nonneg fun w => ?_
    split
    · exact Real.log_natCast_nonneg w.asIdeal.absNorm
    · exact le_rfl

/-- Finite degree-one support outside a prescribed proper closed locus.
The constant works simultaneously for every presentation on the same open. -/
theorem finiteSupports [IsIntegral X] [IsSeparated π] (hd : HasNormalCrossings D)
    (T : Set X) (c : IsClosed T) (p : T ≠ Set.univ)
    (ht : ((fun x : AlgPt π => supp x.val) '' RationalOff π T).Finite) :
    Estimate D A M ε := by
  let Z := (D.support : Set X) ∪ T
  have proper : Z ≠ Set.univ := by
    intro e
    have h : genericPoint X ∈ Z := by rw [e]; trivial
    exact h.elim (genericAvoids D.support.isClosed (supportProper D hd)) (genericAvoids c p)
  refine ⟨Z,⟨D.support.isClosed.union c,proper,Set.subset_union_left⟩,?_⟩
  intro h B _ _
  obtain ⟨C,hC⟩ := ((finiteLifts ht).image (fun x => h x - ε * B x)).bddAbove
  refine ⟨C,fun x P hx hp => ?_⟩
  have hx' : x ∈ RationalOff π T := ⟨fun hh => hx (Or.inr hh),P,hp⟩
  have b : h x - ε * B x ≤ C := hC ⟨x,hx',rfl⟩
  obtain ⟨u,v⟩ := lowerTerms D M x P
  linarith only [u,v,b]

section Metrics

variable {L : X.Modules} {b : StalkCoordinates L}

omit [NumberField K] in
theorem frameValue {U : X.Opens} (s : Γ(L, U)) (fr : ∀ z hz, Generates L s z hz)
    (b : StalkCoordinates L) (x : sp ℂ ⟶ X) (hx : supp x ∈ U) :
    value b s x hx ≠ 0 := by
  let e := b (supp x)
  have h : e.symm 1 ∈ Submodule.span (O (supp x)) {germ L s (supp x) hx} := by
    rw [show Submodule.span (O (supp x)) {germ L s (supp x) hx} = ⊤ from fr _ hx]
    exact Submodule.mem_top
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
  have h1 : r * e (germ L s (supp x) hx) = 1 := by
    simpa only [map_smul,smul_eq_mul,LinearEquiv.apply_symm_apply] using congrArg e hr
  have h2 := congrArg (Scheme.stalkClosedPointTo x).hom h1
  rw [map_mul,map_one] at h2
  exact right_ne_zero_of_mul_eq_one h2

/-- A compact patch in one complex fibre with a generating section. -/
def Patch (π : X ⟶ sp K) (L : X.Modules) (W : Set (sp ℂ ⟶ X)) : Prop :=
  ∃ (U : X.Opens) (s : Γ(L, U)), (∀ z hz, Generates L s z hz) ∧
    ∃ (R : Type) (_ : CommRing R) (i : sp R ⟶ X) (_ : IsOpenImmersion i),
      (∀ y, i y ∈ U) ∧ ∃ (σ : sp ℂ ⟶ sp K) (T : Set (R →+* ℂ)),
        (letI : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance
         IsCompact T) ∧ (∀ p ∈ T, (spMap p ≫ i) ≫ π = σ) ∧
        W ⊆ (fun p => spMap p ≫ i) '' T

def CompactFrames (π : X ⟶ sp K) (L : X.Modules) : Prop :=
  ∃ (n : ℕ) (W : Fin n → Set (sp ℂ ⟶ X)), (∀ j, Patch π L (W j)) ∧
    ∀ x, ∃ j, x ∈ W j

omit [NumberField K] in
theorem patchBound (H J : Hermitian π b) {W : Set (sp ℂ ⟶ X)} (hw : Patch π L W) :
    ∃ C : ℝ, ∀ x ∈ W, |Real.log (H.scale x) - Real.log (J.scale x)| ≤ C := by
  obtain ⟨U,s,fr,R,cr,i,oi,hi,σ,T,ht,hσ,hw⟩ := hw
  let : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance
  let x := fun p : R →+* ℂ => spMap p ≫ i
  let u := fun p => ‖value b s (x p) (hi _)‖
  have hu (p) : u p ≠ 0 := norm_ne_zero_iff.mpr (frameValue s fr b (x p) (hi _))
  have cont (G : Hermitian π b) :
      ContinuousOn (fun p => Real.log (G.scale (x p) * u p)) T := by
    apply ContinuousOn.log
    · exact (G.continuous U s fr R i hi σ).mono (fun p hp => hσ p hp)
    · exact fun p _ => mul_ne_zero (G.pos _).ne' (hu p)
  obtain ⟨C,hC⟩ := ht.bddAbove_image ((cont H).sub (cont J)).abs
  refine ⟨C,?_⟩
  rintro _ hz
  obtain ⟨p,hp,rfl⟩ := hw hz
  have g := hC (Set.mem_image_of_mem _ hp)
  change |Real.log (H.scale (x p) * u p) - Real.log (J.scale (x p) * u p)| ≤ C at g
  rwa [Real.log_mul (H.pos _).ne' (hu p), Real.log_mul (J.pos _).ne' (hu p),
    add_sub_add_right_eq_sub] at g

omit [NumberField K] in
theorem scaleBound (H J : Hermitian π b) (cover : CompactFrames π L) :
    ∃ C : ℝ, ∀ x, |Real.log (H.scale x) - Real.log (J.scale x)| ≤ C := by
  obtain ⟨n,W,hw,hx⟩ := cover
  choose C hC using fun j => patchBound H J (hw j)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨B,fun x => ?_⟩
  obtain ⟨j,hj⟩ := hx x
  exact (hC j x hj).trans (hB (Set.mem_range_self j))

omit [NumberField K] in
/-- The finite-place terms literally coincide. The sum of multiplicities
cancels the absolute degree for every presentation, with no base change. -/
theorem formulaBound (m : Model π L) (H J : Hermitian π b) {C : ℝ}
    (hc : ∀ x, |Real.log (H.scale x) - Real.log (J.scale x)| ≤ C)
    {F : Type} [Field F] [NumberField F] [Algebra K F] (x : Pt π F) :
    |formula m b H x 1 - formula m b J x 1| ≤ C := by
  let y := fun w : InfinitePlace F => spMap w.embedding ≫ x.val
  have pos : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have tot : (∑ w : InfinitePlace F, (w.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := F)
  unfold formula
  simp only [map_one,norm_one,mul_one]
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos pos,div_le_iff₀ pos,
    mul_comm C,← tot,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro w _
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (hc (y w)) (Nat.cast_nonneg _)

omit [NumberField K] in
theorem sameModelBound (m : Model π L) (H J : Hermitian π b) (cover : CompactFrames π L)
    (h g : AlgPt π → ℝ) (a d : ℝ)
    (hh : ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, |h x - formula m b H P.desc 1| ≤ a)
    (hg : ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, |g x - formula m b J P.desc 1| ≤ d) :
    ∃ C : ℝ, ∀ x : AlgPt π, ∀ _ : FieldOfDefinition x, |h x - g x| ≤ C := by
  obtain ⟨c,hc⟩ := scaleBound H J cover
  refine ⟨a + c + d,fun x P => ?_⟩
  have hm := abs_le.mp (formulaBound m H J hc P.desc)
  have u := abs_le.mp (hh x P)
  have v := abs_le.mp (hg x P)
  apply abs_le.mpr
  constructor <;> linarith only [hm.1,hm.2,u.1,u.2,v.1,v.2]

/-- A sufficient model-level condition. There is no height bound in this premise. -/
def SharedModel (π : X ⟶ sp K) (L : X.Modules) : Prop :=
  ∃ (m : Model π L) (b : StalkCoordinates L), ∀ h : AlgPt π → ℝ, Weil L h →
    ∃ (H : Hermitian π b) (a : ℝ), ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
      |h x - formula m b H P.desc 1| ≤ a

omit [NumberField K] in
theorem comparisonOfSharedModel (cover : CompactFrames π L) (shared : SharedModel π L) :
    PresentedChange π L := by
  obtain ⟨m,b,hb⟩ := shared
  intro h g hh hg
  obtain ⟨H,a,ha⟩ := hb h hh
  obtain ⟨J,d,hd⟩ := hb g hg
  exact sameModelBound m H J cover h g a d ha hd

end Metrics

theorem escapeOfSharedModels (he : 0 < ε)
    (h₁ : CompactFrames π (logCanonicalBundle π D)) (h₂ : CompactFrames π A)
    (s₁ : SharedModel π (logCanonicalBundle π D)) (s₂ : SharedModel π A)
    {Z : ℕ → Set X} (r : Rows D A M ε Z) : Escapes D A M ε Z :=
  escapeOfPresented D A M ε he (comparisonOfSharedModel h₁ s₁)
    (comparisonOfSharedModel h₂ s₂) r


end
end R27Grid80
