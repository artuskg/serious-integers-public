import R27Locus81Freeze

/-! The least closed exception and the curve upgrade. All bounds are rowwise. -/
noncomputable section
namespace R27Locus81
open Set TopologicalSpace R27Locus81Freeze
open scoped Classical
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 9500

section Loci
variable {X P T : Type*} [TopologicalSpace X]
  {S : Set X} {s : P → X} {e : P → ℝ} {E : T → P → ℝ}

theorem above (b : ℝ) : ∃ k : Cut, b < (k.val : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact ⟨⟨n+1, Nat.succ_pos _⟩, hn.trans (Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩

omit [TopologicalSpace X] in
theorem highAnti (S : Set X) (s : P → X) (e : P → ℝ) : Antitone (high S s e) := by
  rintro i j hij x ⟨y, rfl, hy, hj⟩
  exact ⟨y, rfl, hy, lt_of_le_of_lt (Nat.cast_le.mpr hij) hj⟩

theorem levelAnti (S : Set X) (s : P → X) (e : P → ℝ) : Antitone (level S s e) :=
  fun _ _ hij => closure_mono (highAnti S s e hij)

theorem closedRow (S : Set X) (s : P → X) (e : P → ℝ) : IsClosed (row S s e) :=
  isClosed_iInter fun _ => isClosed_closure

theorem rowInside {Z : Set X} (hz : IsClosed Z) (b : BoundedOff s e (S ∪ Z)) :
    row S s e ⊆ Z := by
  obtain ⟨c,hc⟩ := b
  obtain ⟨k,hk⟩ := above c
  refine (iInter_subset (level S s e) k).trans (closure_minimal ?_ hz)
  rintro _ ⟨y,rfl,hy,h⟩
  by_contra hn
  exact (not_lt_of_ge (hc y (fun H => H.elim hy hn))) (hk.trans h)

theorem rowFull (S : Set X) (s : P → X) (e : P → ℝ) :
    row S s e = univ ↔ ∀ k, level S s e k = univ := by
  constructor
  · intro h k
    exact eq_univ_of_univ_subset (h ▸ iInter_subset (level S s e) k : univ ⊆ level S s e k)
  · intro h
    exact eq_univ_of_univ_subset (subset_iInter fun k => (h k).ge)

omit [TopologicalSpace X] in
theorem finiteBound (hs : Function.Injective s) {U : Set X} (hu : U.Finite) (e : P → ℝ) :
    ∃ c : ℝ, ∀ y, s y ∈ U → e y ≤ c := by
  obtain ⟨c,hc⟩ := ((hu.preimage hs.injOn).image e).bddAbove
  exact ⟨c, fun y hy => hc (mem_image_of_mem e hy)⟩

omit [TopologicalSpace X] in
theorem fillFinite (hs : Function.Injective s) {Z : Set X} (hz : Z.Finite)
    (b : BoundedOff s e (S ∪ Z)) : BoundedOff s e S := by
  obtain ⟨a,ha⟩ := b
  obtain ⟨c,hc⟩ := finiteBound hs hz e
  refine ⟨max a c, fun y hy => ?_⟩
  by_cases h : s y ∈ Z
  · exact (hc y h).trans (le_max_right _ _)
  · exact (ha y (fun H => H.elim hy h)).trans (le_max_left _ _)

theorem minimalSingleton [T0Space X] (U : IrreducibleCloseds X) (h : IsMin U) :
    (U : Set X).Subsingleton := by
  have cl : ∀ x ∈ U, closure ({x} : Set X) = U := by
    intro x hx
    let V : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have le : V ≤ U := closure_minimal (singleton_subset_iff.mpr hx) U.isClosed
    exact congrArg (fun W : IrreducibleCloseds X => (W : Set X)) (le.antisymm (h le))
  intro x hx y hy
  exact (inseparable_iff_closure_eq.mpr ((cl x hx).trans (cl y hy).symm)).eq

theorem positive [T0Space X] {U : Set X} (hi : IsIrreducible U) (hu : U.Infinite) :
    0 < topologicalKrullDim U := by
  by_contra! h
  let : IrreducibleSpace U := Subtype.irreducibleSpace hi
  let V : IrreducibleCloseds U :=
    ⟨univ, IrreducibleSpace.isIrreducible_univ U, isClosed_univ⟩
  have ss : (univ : Set U).Subsingleton :=
    minimalSingleton V (Order.krullDim_nonpos_iff_forall_isMin.mp h V)
  apply hu
  have hf := ss.finite.image (Subtype.val : U → X)
  rwa [image_univ, Subtype.range_coe] at hf

theorem pieceData {L U : Set X} (hl : IsClosed L) (h : U ∈ pieces L) :
    U ⊆ L ∧ IsClosed U ∧ IsIrreducible U := by
  obtain ⟨C,hc,rfl⟩ := h
  exact ⟨image_subset_iff.mpr (fun x _ => x.property),
    hl.isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents C hc),
    hc.1.image Subtype.val continuous_subtype_val.continuousOn⟩

theorem pieceMax {L U V : Set X} (hu : U ∈ pieces L) (hv : V ∈ pieces L)
    (h : U ⊆ V) : V = U := by
  obtain ⟨C,hc,rfl⟩ := hu
  obtain ⟨D,hd,rfl⟩ := hv
  have le : C ⊆ D := (image_subset_image_iff Subtype.val_injective).mp h
  rw [le.antisymm (hc.2 hd.1 le)]

theorem coverPieces (L : Set X) : L ⊆ ⋃₀ pieces L := by
  intro x hx
  let z : L := ⟨x,hx⟩
  exact mem_sUnion.mpr ⟨_, ⟨irreducibleComponent z,
    irreducibleComponent_mem_irreducibleComponents z,rfl⟩,
    z,mem_irreducibleComponent,rfl⟩

theorem finiteMember {U : Set X} (hi : IsIrreducible U)
    {V : Set (Set X)} (hf : V.Finite) (hc : ∀ Z ∈ V, IsClosed Z) (h : U ⊆ ⋃₀ V) :
    ∃ Z ∈ V, U ⊆ Z := by
  obtain ⟨Z,hz,le⟩ := isIrreducible_iff_sUnion_isClosed.mp hi hf.toFinset
    (fun Z hZ => hc Z (hf.mem_toFinset.mp hZ)) (by rwa [hf.coe_toFinset])
  exact ⟨Z, hf.mem_toFinset.mp hz, le⟩

theorem unionProper [IrreducibleSpace X] {V : Set (Set X)} (hf : V.Finite)
    (hc : ∀ Z ∈ V, IsClosed Z) (hp : ∀ Z ∈ V, Z ≠ univ) : ⋃₀ V ≠ univ := by
  intro h
  obtain ⟨Z,hZ,le⟩ := finiteMember (IrreducibleSpace.isIrreducible_univ X) hf hc h.ge
  exact hp Z hZ (eq_univ_of_univ_subset le)

variable [NoetherianSpace X]

theorem stabilize (S : Set X) (s : P → X) (e : P → ℝ) :
    ∃ k : Cut, (∀ j ≥ k, level S s e j = row S s e) ∧
      ∀ y, s y ∉ S ∪ row S s e → e y ≤ (k.val : ℝ) := by
  let F : Cut → Closeds X := fun j => ⟨level S s e j, isClosed_closure⟩
  have ha : Antitone F := fun _ _ h => levelAnti S s e h
  obtain ⟨W,⟨k,rfl⟩,hm⟩ := WellFoundedLT.exists_minimal
    (inferInstance : WellFoundedLT (Closeds X)) (range F) ⟨_,⟨⟨1,by decide⟩,rfl⟩⟩
  have least (i : Cut) : F k ≤ F i :=
    (hm (mem_range_self (max i k)) (ha (le_max_right i k))).trans (ha (le_max_left i k))
  have stable (j : Cut) (hj : k ≤ j) : level S s e j = row S s e :=
    Subset.antisymm (subset_iInter fun i => (show F j ≤ F i from (ha hj).trans (least i)))
      (iInter_subset (level S s e) j)
  refine ⟨k, stable, fun y hy => le_of_not_gt fun h => hy (Or.inr ?_)⟩
  rw [← stable k le_rfl]
  exact subset_closure ⟨y,rfl,fun hs => hy (Or.inl hs),h⟩

theorem offRow (S : Set X) (s : P → X) (e : P → ℝ) :
    BoundedOff s e (S ∪ row S s e) := by
  obtain ⟨k,_,hk⟩ := stabilize S s e
  exact ⟨k.val,hk⟩

theorem leastIff (s : P → X) (E : T → P → ℝ)
    {Z : Set X} (hz : IsClosed Z) (inc : S ⊆ Z) :
    (∀ t, BoundedOff s (E t) Z) ↔ locus S s E ⊆ Z := by
  constructor
  · intro b
    apply closure_minimal _ hz
    refine union_subset inc (iUnion_subset fun t => rowInside hz ?_)
    rw [union_eq_self_of_subset_left inc]
    exact b t
  · intro h t
    obtain ⟨c,hc⟩ := offRow S s (E t)
    refine ⟨c, fun y hy => hc y fun hm => hy (h (subset_closure ?_))⟩
    exact hm.imp_right (fun hr => mem_iUnion.mpr ⟨t,hr⟩)

theorem piecesFinite (L : Set X) : (pieces L).Finite :=
  NoetherianSpace.finite_irreducibleComponents.image _

theorem denseHigh {U : Set X} (hu : U ∈ pieces (row S s e)) (k : Cut) :
    closure (high S s e k ∩ cleanPart (row S s e) U) = U := by
  let L := row S s e
  let rest := pieces L \ {U}
  let A := high S s e k ∩ cleanPart L U
  have cl : IsClosed L := closedRow S s e
  obtain ⟨sub,cu,iu⟩ := pieceData cl hu
  have fin : rest.Finite := (piecesFinite L).sdiff
  have cr : ∀ V ∈ rest, IsClosed V := fun _ hv => (pieceData cl hv.1).2.1
  have no : ¬ U ⊆ ⋃₀ rest := by
    intro h
    obtain ⟨V,hv,hUV⟩ := finiteMember iu fin cr h
    exact hv.2 (pieceMax hu hv.1 hUV)
  refine Subset.antisymm (closure_minimal (fun _ hx => hx.2.1) cu) ?_
  obtain ⟨i,hi,_⟩ := stabilize S s e
  let j := max k i
  have hj : closure (high S s e j) = L := hi j (le_max_right _ _)
  have cover : L ⊆ closure A ∪ ⋃₀ rest := by
    rw [← hj]
    apply closure_minimal _ (isClosed_closure.union (fin.isClosed_sUnion cr))
    intro x hx
    by_cases hr : x ∈ ⋃₀ rest
    · exact Or.inr hr
    have hl : x ∈ L := hj ▸ (subset_closure hx : x ∈ closure (high S s e j))
    obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp (coverPieces L hl)
    have eq : V = U := by
      by_contra hn
      exact hr (mem_sUnion.mpr ⟨V,⟨hV,hn⟩,hxV⟩)
    exact Or.inl (subset_closure ⟨highAnti S s e (le_max_left _ _) hx,eq ▸ hxV,hr⟩)
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp iu.2 _ _
    isClosed_closure (fin.isClosed_sUnion cr) (sub.trans cover)).resolve_right no

theorem infinitePiece (hs : Function.Injective s) {U : Set X}
    (hu : U ∈ pieces (row S s e)) : U.Infinite := by
  intro hf
  obtain ⟨c,hc⟩ := finiteBound hs hf e
  obtain ⟨k,hk⟩ := above c
  have empty : high S s e k ∩ cleanPart (row S s e) U = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨y,rfl,_,hy⟩,hU,_⟩
    exact (not_lt_of_ge (hc y hU)) (hk.trans hy)
  have h := denseHigh hu k
  rw [empty,closure_empty] at h
  exact (pieceData (closedRow S s e) hu).2.2.nonempty.ne_empty h.symm

variable [T0Space X] [IrreducibleSpace X]

theorem properFinite (d : topologicalKrullDim X ≤ 1)
    (Z : Set X) (hz : IsClosed Z) (hp : Z ≠ univ) : Z.Finite := by
  refine ((piecesFinite Z).sUnion ?_).subset (coverPieces Z)
  intro U hU
  obtain ⟨sub,cl,ir⟩ := pieceData hz hU
  let V : IrreducibleCloseds X := ⟨U,ir,cl⟩
  let W : IrreducibleCloseds X := ⟨univ,IrreducibleSpace.isIrreducible_univ X,isClosed_univ⟩
  rcases Order.krullDim_le_one_iff.mp d V with h | h
  · exact (minimalSingleton V h).finite
  · have le : W ≤ V := h (show V ≤ W from subset_univ _)
    exact (hp (eq_univ_of_univ_subset (Subset.trans (show univ ⊆ U from le) sub))).elim

theorem curveRows (hs : Function.Injective s) (d : topologicalKrullDim X ≤ 1)
    (a : Separate S s E) : ∀ t, BoundedOff s (E t) S := by
  intro t
  obtain ⟨Z,hz,hp,hb⟩ := a t
  exact fillFinite hs (properFinite d Z hz hp) hb

theorem badCurve (S : Set X) (hs : Function.Injective s) (e : P → ℝ)
    (d : topologicalKrullDim X ≤ 1) : ¬ BoundedOff s e S ↔ row S s e = univ := by
  constructor
  · intro h
    by_contra hn
    exact h (fillFinite hs (properFinite d _ (closedRow S s e) hn) (offRow S s e))
  · intro h hb
    have he : row S s e ⊆ ∅ :=
      rowInside isClosed_empty (by rw [union_empty]; exact hb)
    rw [h] at he
    exact univ_nonempty.ne_empty (eq_empty_of_subset_empty he)

theorem rowResults (S : Set X) (hs : Function.Injective s) (e : P → ℝ) :
    RowResults S s e := by
  refine ⟨levelAnti S s e, fun _ => isClosed_closure, stabilize S s e, ?_,
    rowFull S s e, badCurve S hs e⟩
  intro U hu
  exact ⟨positive (pieceData (closedRow S s e) hu).2.2 (infinitePiece hs hu), denseHigh hu⟩

theorem obstruction (hS : IsClosed S) (hs : Function.Injective s) (hp : S ≠ univ)
    (h : locus S s E = univ) :
    (∃ t, row S s (E t) = univ) ∨ Accumulation S s E := by
  by_cases bad : ∃ t, row S s (E t) = univ
  · exact Or.inl bad
  right
  let W := allPieces S s E
  have data : ∀ U ∈ W, IsClosed U ∧ IsIrreducible U ∧ U ≠ univ ∧
      0 < topologicalKrullDim U := by
    intro U hu
    obtain ⟨t,ht⟩ := mem_iUnion.mp hu
    obtain ⟨le,cl,ir⟩ := pieceData (closedRow S s (E t)) ht
    refine ⟨cl,ir,fun eq => bad ⟨t,eq_univ_of_univ_subset (eq ▸ le)⟩,
      positive ir (infinitePiece hs ht)⟩
  refine ⟨data,?_,?_⟩
  · have cover : univ ⊆ S ∪ closure (⋃₀ W) := by
      refine h.ge.trans (closure_minimal (union_subset (subset_union_left) ?_)
        (hS.union isClosed_closure))
      apply iUnion_subset
      intro t x hx
      obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp (coverPieces _ hx)
      exact Or.inr (subset_closure (mem_sUnion.mpr ⟨U,mem_iUnion.mpr ⟨t,hU⟩,hxU⟩))
    have alt := isPreirreducible_iff_isClosed_union_isClosed.mp
      (IrreducibleSpace.isIrreducible_univ X).2 _ _ hS isClosed_closure cover
    exact eq_univ_of_univ_subset (alt.resolve_left fun le => hp (eq_univ_of_univ_subset le))
  · intro V sub fin
    have cl : ∀ U ∈ V, IsClosed U := fun U hu => (data U (sub hu)).1
    rw [(fin.isClosed_sUnion cl).closure_eq]
    exact unionProper fin cl (fun U hu => (data U (sub hu)).2.2.1)

omit [T0Space X] in
theorem comparison (hS : IsClosed S) (hp : S ≠ univ) (comp : Compared s E)
    (pr : ∀ t, row S s (E t) ≠ univ) : locus S s E ≠ univ := by
  obtain ⟨B,hb,hbp,R,fin,dom⟩ := comp
  let F := fun t => row S s (E t)
  let W := insert S (insert B (F '' R))
  have hf : W.Finite := ((fin.image F).insert B).insert S
  have data : ∀ U ∈ W, IsClosed U ∧ U ≠ univ := by
    rintro U (rfl | rfl | ⟨t,_,rfl⟩)
    · exact ⟨hS,hp⟩
    · exact ⟨hb,hbp⟩
    · exact ⟨closedRow S s (E t),pr t⟩
  have cl : ∀ U ∈ W, IsClosed U := fun U hu => (data U hu).1
  have sub : S ⊆ ⋃₀ W := subset_sUnion_of_mem (mem_insert _ _)
  have incl : locus S s E ⊆ ⋃₀ W := by
    apply (leastIff s E (hf.isClosed_sUnion cl) sub).mp
    intro t
    obtain ⟨r,hr,c,hc⟩ := dom t
    obtain ⟨b,hh⟩ := offRow S s (E r)
    refine ⟨b+c, fun y hy => (hc y ?_).trans (add_le_add_left (hh y ?_) _)⟩
    · exact fun h => hy (mem_sUnion.mpr ⟨B, Or.inr (Or.inl rfl), h⟩)
    · rintro (h | h)
      · exact hy (sub h)
      · exact hy (mem_sUnion.mpr ⟨F r,Or.inr (Or.inr (mem_image_of_mem F hr)),h⟩)
  intro eq
  exact unionProper hf cl (fun U hu => (data U hu).2) (eq_univ_of_univ_subset (eq ▸ incl))

theorem geometry (hS : IsClosed S) (hs : Function.Injective s) (E : T → P → ℝ) :
    Geometry S s E :=
  ⟨inferInstance,hs,fun t => rowResults S hs (E t),properFinite,
    fun d a => curveRows hs d a,obstruction hS hs,comparison hS⟩

theorem splitIff (hS : IsClosed S) (hs : Function.Injective s) (E : T → P → ℝ) :
    locus S s E ≠ univ ↔
      (topologicalKrullDim X ≤ 1 → S ≠ univ ∧ Separate S s E) ∧
      (¬ topologicalKrullDim X ≤ 1 → locus S s E ≠ univ) := by
  have sub : S ⊆ locus S s E := subset_union_left.trans subset_closure
  constructor
  · intro hp
    refine ⟨fun _ => ⟨fun eq => hp (eq_univ_of_univ_subset (eq ▸ sub)),?_⟩,fun _ => hp⟩
    intro t
    refine ⟨locus S s E,isClosed_closure,hp,?_⟩
    rw [union_eq_self_of_subset_left sub]
    exact (leastIff s E isClosed_closure sub).mpr Subset.rfl t
  · rintro ⟨hc,hh⟩
    by_cases d : topologicalKrullDim X ≤ 1
    · obtain ⟨hp,a⟩ := hc d
      have le := (leastIff s E hS (Subset.rfl : S ⊆ S)).mp (curveRows hs d a)
      exact fun eq => hp (eq_univ_of_univ_subset (eq ▸ le))
    · exact hh d
end Loci

section Arithmetic
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] R27Height77Freeze.baseNumber
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial

variable {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ sp K)

theorem noetherian [IsProper π] : NoetherianSpace X := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := (AlgebraicGeometry.isNoetherian_iff X).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian π,inferInstance⟩
  exact AlgebraicGeometry.IsNoetherian.noetherianSpace

/-- Two residue embeddings over the bottom field agree. The image of K already
exhausts the codomain, so injectivity of the first embedding forces the residue
field to be exhausted by K as well. -/
theorem sameSupport : Function.Injective (point π) := by
  intro y z h
  obtain ⟨⟨x,f⟩,hf⟩ := (Scheme.SpecToEquivOfField (R27Height77Freeze.baseField K) X).symm.surjective y.val
  obtain ⟨⟨w,g⟩,hg⟩ := (Scheme.SpecToEquivOfField (R27Height77Freeze.baseField K) X).symm.surjective z.val
  change Spec.map f ≫ X.fromSpecResidueField x = y.val at hf
  change Spec.map g ≫ X.fromSpecResidueField w = z.val at hg
  change supp y.val = supp z.val at h
  rw [← hf,← hg] at h
  change (X.fromSpecResidueField x) (Spec.map f (IsLocalRing.closedPoint
    (R27Height77Freeze.baseField K))) = (X.fromSpecResidueField w) (Spec.map g
      (IsLocalRing.closedPoint (R27Height77Freeze.baseField K))) at h
  rw [Scheme.fromSpecResidueField_apply,Scheme.fromSpecResidueField_apply] at h
  subst w
  let r := Spec.preimage (X.fromSpecResidueField x ≫ π)
  have fac (u : X.residueField x ⟶ CommRingCat.of (R27Height77Freeze.baseField K))
      (v : Pt π (R27Height77Freeze.baseField K))
      (hv : Spec.map u ≫ X.fromSpecResidueField x = v.val) :
      u.hom.comp r.hom = algebraMap K (R27Height77Freeze.baseField K) := by
    have eq : r ≫ u = CommRingCat.ofHom (algebraMap K (R27Height77Freeze.baseField K)) := by
      apply Spec.map_injective
      dsimp only [r]
      rw [Spec.map_comp,Spec.map_preimage,← Category.assoc,hv]
      exact v.property
    exact congrArg CommRingCat.Hom.hom eq
  have a := fac f y hf
  have b := fac g z hg
  have eq : f = g := by
    ext t
    obtain ⟨c,hc⟩ := (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.surjective (f.hom t)
    rw [IntermediateField.botEquiv_symm] at hc
    have et : r.hom c = t := f.hom.injective ((DFunLike.congr_fun a c).trans hc)
    rw [← et]
    exact congrArg Subtype.val ((DFunLike.congr_fun a c).trans (DFunLike.congr_fun b c).symm)
  apply Subtype.ext
  rw [← hf,← hg,eq]

variable [NumberField K] (D : X.IdealSheafData) (A : X.Modules) (M : CountingModel π)

theorem formulaIff [IsProper π] (ε : ℝ) :
    R27Height77Freeze.FormulaTest π D A M ε ↔ Z₀ π D A M ε ≠ univ := by
  let : NoetherianSpace X := noetherian π
  let E := excess π D A M ε
  have sub : (D.support : Set X) ⊆ Z₀ π D A M ε := subset_union_left.trans subset_closure
  constructor
  · rintro ⟨Z,hz,hp,inc,h⟩
    have bound : ∀ t, BoundedOff (point π) (E t) Z := by
      rintro ⟨m,b,H,n,c,J⟩
      obtain ⟨C,hC⟩ := h m b H n c J
      refine ⟨C, fun y hy => ?_⟩
      have v := hC y hy
      dsimp only [E,excess]
      linarith only [v]
    have le := (leastIff (point π) E hz inc).mp bound
    exact fun eq => hp (eq_univ_of_univ_subset (eq ▸ le))
  · intro hp
    refine ⟨Z₀ π D A M ε,isClosed_closure,hp,sub,?_⟩
    intro m b H n c J
    obtain ⟨C,hC⟩ := (leastIff (point π) E isClosed_closure sub).mpr Subset.rfl
      ⟨m,b,H,n,c,J⟩
    refine ⟨C,fun y hy => ?_⟩
    have v := hC y hy
    dsimp only [E,excess] at v
    linarith only [v]

theorem result [IsProper π] [IsIntegral X] (ε : ℝ) : Result π D A M ε := by
  let : NoetherianSpace X := noetherian π
  have eq := formulaIff π D A M ε
  exact ⟨geometry D.support.isClosed (sameSupport π) _, isClosed_closure,
    subset_union_left.trans subset_closure,fun _ hz inc => leastIff (point π) _ hz inc,
    eq,eq.trans (splitIff D.support.isClosed (sameSupport π) _)⟩

theorem frozen : Target := by
  intro k fk nk Y p sm pr intY d hd L hl hb N ε
  exact result p d L N ε
end Arithmetic
end R27Locus81
end
