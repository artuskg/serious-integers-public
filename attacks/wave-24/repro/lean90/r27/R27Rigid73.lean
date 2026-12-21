import R27Rigid73Freeze

/-! The plane meeting retains the original reached state, and changes
only the data indexed by its level. The local chart and division arguments
below specialize the pinned Connected71 constructions along that index. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 Polynomial IntermediateField
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] Extension.op Extension.sep Seat58.Base.openPlane
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500
namespace R27Rigid73
open R27Connected71
open R27Smooth62 (Reached pencil)
open R27Terminal63 (target Trace)
open R27Refine69.Paths (Chain origin see)
open R27Real66 (Meeting)
open R27Growth68 (onMeeting)
open EndCharts64 (atField atField_inj)
local notation "F" => R27Pencil59.K
variable {f : R} {U : Blowup60.Tower f} (z : Reached U) (τ : Trace z.y) (m : Meeting z τ)

theorem ray (past : Chain origin (see (Meeting.A z τ m).G)) : R27Reached71.Ray (Meeting.A z τ m) := by
  obtain ⟨e,bal,_,_,_,_,env⟩ :=
    R27Projection71.surface (Meeting.A z τ m) past
  obtain ⟨b,fam,_⟩ := R27Trace70.surfaceOfEnvelope bal env
  refine ⟨e,bal,fun p => ?_⟩
  have est := R27Balance69.estimate fam (members p).first
  rw [R27Trace70.selfIndex] at est
  exact est

section Actual
variable (p : R27Transverse67.Pair (Meeting.A z τ m))
/-- Extract the two possible stalk readings from the glued raw map. -/
theorem readPair (b : R27Transverse67.Frame p) (free : ∀ x, PrincipalPair p b x)
    (x : z.y.G.X) : EitherChart (atField z.y x) p.q := by
  obtain ⟨g,hg⟩ := Ratio.glue p b target free
  have val := Ratio.onPlane p b target free hg inc p.denomNe
  obtain ⟨a,ha⟩ := (Ratio.cover p b free).exists_mem x
  let i : O x →+* F := atField z.y x
  let j := Ratio.pointPoly p a x ha
  let k := eval₂RingHom (inc.comp MvPolynomial.C) p.q
  have loc : z.y.G.X.fromSpecStalk x ≫ g = spMap j ≫ target.chart a.i :=
    (congrArg (· ≫ g) (a.U.fromSpecStalkOfMem_ι x ha)).symm.trans
      (by erw [Category.assoc,hg,Ratio.localEq])
  have eq : spMap (i.comp j) ≫ target.chart a.i = spMap k ≫ target.chart false := by
    unfold i
    erw [← Chart.specComp,Category.assoc,← loc,← Category.assoc,R27Marks69.genericMap,
      Category.assoc]
    exact val
  have mono (d : Bool) : IsOpenImmersion (target.chart d) := target.op d
  have nq : p.q ≠ 0 := fun h => p.trans (h.symm ▸ isAlgebraic_zero)
  cases e : a.i
  · rw [e] at eq
    have same : i.comp j = k := congrArg CommRingCat.Hom.hom
      (Spec.map_injective ((cancel_mono (target.chart false)).mp eq))
    exact .inl ⟨j X,(DFunLike.congr_fun same X).trans (eval₂_X _ _)⟩
  rw [e] at eq
  let inv := (aeval (R := ℚ) p.q⁻¹).toRingHom
  have both : k X * inv X = 1 := by
    rw [show k X = p.q from eval₂_X _ _,show inv X = p.q⁻¹ from aeval_X _,mul_inv_cancel₀ nq]
  have same : i.comp j = inv := congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((cancel_mono (target.chart true)).mp (eq.trans (target.overlap _ _ _ both))))
  exact .inr ⟨j X,(DFunLike.congr_fun same X).trans (aeval_X _)⟩

theorem projectPair (b : R27Transverse67.Frame p) (free : ∀ x, PrincipalPair p b x)
    (t : F) (tr : Transcendental ℚ t) (mq : p.q ∈ ℚ⟮t⟯) :
    ∃ u : (Meeting.A z τ m).G.X ⟶ (onMeeting z τ m (pencil target z)).T,
      spMap inc ≫ (Meeting.A z τ m).G.base.ι ≫ u =
        spMap (aeval (R := ℚ) t).toRingHom ≫ (onMeeting z τ m (pencil target z)).chart := by
  let j : sp R ⟶ z.y.G.X := z.y.G.base.ι
  have op : IsOpenImmersion j := z.y.G.base.openPlane
  have dom : IsDominant j :=
    ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := Chart.dominant inc inc_injective
  have nt : t ≠ 0 := fun e => tr (e.symm ▸ isAlgebraic_zero)
  have loc (x : z.y.G.X) : ∃ i : O x →+* F,
      spMap i ≫ z.y.G.X.fromSpecStalk x = spMap inc ≫ z.y.G.base.ι ∧ EitherChart i t := by
    let i : O x →+* F := atField z.y x
    let c := R27Terminal63.Components.constantAt z.y x
    refine ⟨i,R27Marks69.genericMap z.y x,?_⟩
    rcases readPair z τ m p b free x with ⟨a,h⟩|⟨a,h⟩
    · exact overValue i (atField_inj _ _) (normalAt z x) c nt p.trans mq a h
    exact overValue i (atField_inj _ _) (normalAt z x) c nt (show Transcendental ℚ p.q⁻¹ from fun h => p.trans (by simpa using h.inv))
      (inv_mem mq) a h
  obtain ⟨u,e⟩ := extendCharts target (spMap inc ≫ j) t z.y.G.π nt loc
  exact ⟨u,(Category.assoc _ _ _).symm.trans e⟩
/-- All Data fields constructed simultaneously, independently of the rank and mark problems. -/
theorem connect (a : R27Transverse67.Pair (Meeting.A z τ m))
    (b : R27Transverse67.Frame a) (free : ∀ x, PrincipalPair a b x) :
    ∃ d : Connected.Data a (onMeeting z τ m (pencil target z)),
      (∀ x : F, IsAlgebraic ℚ⟮a.q⟯ x ↔ x ∈ ℚ⟮d.t⟯) ∧
      (Connected.embed d.t d.tr).comp d.σ = Connected.embed a.q a.trans ∧
      R27Maps70.Matches a (onMeeting z τ m (pencil target z)) (d.map ≫ d.B) := by
  obtain ⟨t,tr,σ,fin,val,eq,comp⟩ := fieldComparison a
  have mq : a.q ∈ ℚ⟮t⟯ := (rangeEmbed t tr _).mpr ⟨_,val⟩
  obtain ⟨u,gen⟩ := projectPair z τ m a b free t tr mq
  obtain ⟨B,comm⟩ := baseMap σ
  let Q := (onMeeting z τ m (pencil target z))
  let d : Connected.Data a Q :=
    ⟨u,R27Smooth62.ratUnique _ _,t,tr,gen,smoothAt Q u tr gen,
      geometricAt Q u tr gen (fieldClosed a t tr eq),B,σ,fin,comm,val⟩
  exact ⟨d,eq,comp,compositeMatches d⟩
end Actual

section Horizontal
attribute [local instance] R27Smooth62.Line.op R27Smooth62.Line.sep
variable (p : R27Transverse67.Pair (Meeting.A z τ m))
  (h : Numerical p) (d : Connected.Data p (onMeeting z τ m (pencil target z)))
local notation "P" => (onMeeting z τ m (pencil target z))
local notation "I" => realized p h
local notation "l" => pullback.fst d.map (eta (P))
local notation "L" => genericLeaf (P) d.map

/-- A horizontal prime meets each of the two stripped members. -/
theorem meets (free : ∀ x, PrincipalPair p (I).frame x)
    (C : Divisor (Meeting.A z τ m)) (x : L) (eq : l x = C.val) (k : Bool) :
    ∃ a : (Meeting.A z τ m).G.X, a < C.val ∧ ringKrullDim (O a) = 2 ∧
      ¬localRead p (I).frame (Ratio.side p (!k)) a ∣ localRead p (I).frame (Ratio.side p k) a := by
  let E := (I).frame
  obtain ⟨g,gl⟩ := Ratio.glue p E target free
  have hg : Ratio.Presents p (P) g := ⟨R27Smooth62.ratUnique _ _,
    fun _ _ b nz => Ratio.onPlane p E target free gl b nz⟩
  have irr : IrreducibleSpace (P).T := Base.irreducible
  have gen : g C.val = eta (P) (⊥ : PrimeSpectrum T) := by
    have e : l ≫ g = pullback.snd d.map (eta (P)) ≫ spMap d.σ ≫ eta (P) := by
      erw [← Connected.every d g hg,← Category.assoc,pullback.condition,Category.assoc,d.comm]
      rfl
    rw [← eq]
    exact (congrArg (fun v : L ⟶ (P).T => v x) e).trans (congrArg (eta (P)) (Subsingleton.elim _ _))
  have dense : IsGenericPoint (g C.val) Set.univ := by
    rw [gen]
    apply isGenericPoint_def.mpr
    apply Set.eq_univ_of_forall
    intro y
    refine closure_mono ?_ ((Base.etaDominant (P)).denseRange y)
    rintro _ ⟨a,rfl⟩
    rw [Subsingleton.elim a (⊥ : PrimeSpectrum T)]
    exact Set.mem_singleton _
  obtain ⟨y,miss⟩ := misses k
  have gc : UniversallyClosed g := (R27Connected71.proper (P) g).toUniversallyClosed
  obtain ⟨a,ha,he⟩ := (dense.specializes (Set.mem_univ y)).mem_closed
    (g.isClosedMap _ (isClosed_closure (s := {C.val}))) ⟨C.val,subset_closure (Set.mem_singleton _),rfl⟩
  have lt : a < C.val := by
    have sp := specializes_iff_mem_closure.mpr ha
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) fun rev => miss ?_
    have same := (sp.antisymm (Scheme.le_iff_specializes.mp rev)).eq
    rw [← he,← same]
    exact (dense.specializes (Set.mem_univ (target.chart k (⊥ : PrimeSpectrum ℚ[X])))).mem_open
      (target.chart k).isOpenEmbedding.isOpen_range ⟨_,rfl⟩
  have two := Order.coheight_add_one_le lt
  rw [R27Intersection68.height] at two
  refine ⟨a,lt,(ringKrullDim_stalk_eq_coheight a).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) ((upper (Y := (Meeting.A z τ m)) a).antisymm two)),?_⟩
  rintro ⟨c,hc⟩
  let j := eval₂RingHom (ratAt (Meeting.A z τ m) a) c
  have rel : Ratio.Rel p a k (j X) := by
    rw [show j X = c from eval₂_X _ _]
    apply (E.β a).injective
    rw [map_smul,smul_eq_mul,mul_comm]
    exact hc
  obtain ⟨b,hb⟩ := (Ratio.cover p E free).exists_mem a
  have fact : (Meeting.A z τ m).G.X.fromSpecStalk a ≫ g = spMap j ≫ target.chart k :=
    (congrArg (· ≫ g) (b.U.fromSpecStalkOfMem_ι a hb)).symm.trans (by
      erw [Category.assoc,gl,Ratio.localEq]
      exact Ratio.compat p a target _ j (Ratio.readX p b a hb) rel)
  apply miss
  refine ⟨spMap j (IsLocalRing.closedPoint (O a)),?_⟩
  exact (congrArg (fun m : sp (O a) ⟶ target.T => m (IsLocalRing.closedPoint (O a))) fact.symm).trans
    ((congrArg g Scheme.fromSpecStalk_closedPoint).trans he)

/-- The moving row detects all horizontal zeros, even of the common
part. Check both members to avoid a diagonal contribution. -/
theorem noHorizontal (free : ∀ x, PrincipalPair p (I).frame x) (low : Small (Meeting.A z τ m)) :
    UnitsOnLeaf p h d := by
  intro C x eq
  have pos : 0 < (I).dot (I).M (unitCurve C) := by
    have apart (A : Effective (Meeting.A z τ m)) (zero : A C = 0) : Apart A (unitCurve C) := by
      intro D
      by_cases ne : C = D
      · exact .inl (ne ▸ zero)
      exact .inr (by simp [unitCurve,ne])
    let e := diagonal (I).a (I).b h.2.choose
    rcases (I).strip.2.2 C with a|b
    · obtain ⟨y,lt,dim,nd⟩ := meets z τ m p h d free C x eq true
      obtain ⟨D,ld,le⟩ := obstruction p (I).frame p.u p.v y p.un dim nd (I).first (I).second
      rw [(I).strip.1,(I).strip.2.1,Finsupp.add_apply,Finsupp.add_apply] at le
      exact atMeeting D C y e (I).M (unitCurve C) (apart _ a) (by omega)
        (by simp [unitCurve]) ld.le lt.le
    rw [(I).sameClass]
    obtain ⟨y,lt,dim,nd⟩ := meets z τ m p h d free C x eq false
    obtain ⟨D,ld,le⟩ := obstruction p (I).frame p.v p.u y p.vn dim nd (I).second (I).first
    rw [(I).strip.1,(I).strip.2.1,Finsupp.add_apply,Finsupp.add_apply] at le
    exact atMeeting D C y e (I).N (unitCurve C) (apart _ b) (by omega)
      (by simp [unitCurve]) ld.le lt.le
  have van (A : Effective (Meeting.A z τ m)) (zero : (I).dot (I).M A = 0) : A C = 0 := by
    by_contra nz
    have le : unitCurve C ≤ A := by
      intro D
      by_cases ne : C = D
      · subst D
        simpa [unitCurve] using Nat.one_le_iff_ne_zero.mpr nz
      simp [unitCurve,ne]
    have v := (I).nef (A - unitCurve C)
    have t := congrArg ((I).dot (I).M) (tsub_add_cancel_of_le le)
    rw [map_add,zero] at t
    omega
  obtain ⟨mm,mz⟩ := (I).isotropic low
  have ma : (I).dot (I).M (I).a = 0 := by rw [(I).strip.1,map_add,mm,mz,zero_add]
  have mb : (I).dot (I).M (I).b = 0 := by rw [(I).symm,← (I).linear,(I).symm,ma]
  exact ⟨Ideal.span_singleton_eq_top.mp (by rw [(I).first C,van _ ma,pow_zero,Ideal.one_eq_top]),
    Ideal.span_singleton_eq_top.mp (by rw [(I).second C,van _ mb,pow_zero,Ideal.one_eq_top])⟩
end Horizontal

section OnLeaf
open R27Connected71.Division
local notation "Z" => (rationalInc X)
open EndCharts64 (atField planeU atRead planeRead alignment)
open R27Terminal63 (Trace infinitySet branchCover branchGeneric)
attribute [local instance high] ValuationRing.isLocalRing
variable {p : R27Transverse67.Pair (Meeting.A z τ m)}
    (d : Connected.Data p (onMeeting z τ m (pencil target z)))
local notation "P" => (onMeeting z τ m (pencil target z))
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "r" => pullback.snd d.map (eta (P))
local notation "i₀" => Connected.embed d.t d.tr

theorem centred (V : ValuationSubring F) (base : ∀ c, i₀ c ∈ V) :
    ∃ x : L, ∀ a : O (l x), atField z.y (l x) a ∈ V := by
  obtain ⟨w,left,right,_⟩ := atGeneric (P) d.map d.tr d.generic
  let u := (i₀).codRestrict V.toSubring base
  have eq : w ≫ r = spMap V.subtype ≫ spMap u := by rw [right,Chart.specComp]; rfl
  let sq : ValuativeCommSq r := ⟨V,F,w,spMap u,⟨eq⟩⟩
  have := R27Connected71.proper (P) d.map
  have hc := (show IsProper r from inferInstance).toUniversallyClosed
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let _ := hc.1 sq
  let y : sp V ⟶ L := sq.commSq.lift
  let h := y ≫ l
  have he : spMap V.subtype ≫ h = spMap inc ≫ z.y.G.base.ι := by
    rw [← Category.assoc,show spMap V.subtype ≫ y = w from sq.commSq.fac_left,left]
  let x := y (IsLocalRing.closedPoint V)
  let a := (Scheme.stalkClosedPointTo h).hom
  have comp : spMap (V.subtype.comp a) = spMap (atField z.y (l x)) := by
    apply (cancel_mono ((Meeting.A z τ m).G.X.fromSpecStalk (l x))).mp
    erw [R27Marks69.genericMap,← Chart.specComp,Category.assoc]
    exact (congrArg (spMap V.subtype ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk h)).trans he
  have e : V.subtype.comp a = atField z.y (l x) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective comp)
  exact ⟨x,fun b => e ▸ (a b).property⟩

/-- Every affine function without a pole at the one boundary point is
constant over the base. The only order used is the actual boundary order. -/
theorem uniquePole
    (full : ∀ w : F, IsAlgebraic ℚ⟮p.q⟯ w ↔ w ∈ ℚ⟮d.t⟯)
    (sole : ∃! x, x ∈ boundary d) :
    ∃ v : Seat59.Place, ∀ w ∈ plane (i₀), w ∈ v.R → ∃ c, i₀ c = w := by
  obtain ⟨x,hx,un⟩ := sole
  obtain ⟨j,hj⟩ := (branchCover z.y _).mp (show l x ∈ infinitySet z.y from hx.2)
  have g : IsGenericPoint (l x) (R27Terminal63.locus z.y j) :=
    branchGeneric z.y j _ hj (aboveGeneric (P) d.map x)
  have eq := g.eq (R27Terminal63.Components.generic z.y j)
  let v := (R27Terminal63.Components.boundary z.y τ).v j
  have ve : v.R = (atField z.y (l x)).range := by
    rw [eq]
    exact (alignment z.y τ j).1
  refine ⟨v,fun w hw reg => ?_⟩
  let _ := (i₀).toAlgebra
  apply fieldClosed p d.t d.tr full w
  apply _root_.IsIntegral.isAlgebraic
  apply (R27Trace70.valuativeIntegral w).mpr
  intro V b
  obtain ⟨y,hy⟩ := centred z τ m d V b
  by_cases out : outside d y
  · obtain rfl := un y ⟨outsideCut d out,out⟩
    rw [ve] at reg
    obtain ⟨a,rfl⟩ := reg
    exact hy a
  have inside : l y ∈ planeU z.y := by
    obtain ⟨q,hq⟩ := not_not.mp out
    exact ⟨q,trivial,hq⟩
  have all : plane (i₀) ≤ V.toSubring := by
    apply Subring.closure_le.mpr
    rintro _ (⟨u,rfl⟩|⟨c,rfl⟩)
    · erw [← planeRead z.y,← atRead z.y (l y) _ inside]
      exact hy _
    exact b c
  exact all hw

/-- The sole rational hit produces a principal ideal from the original
plane. Its generator is a polynomial coordinate on the generic affine part. -/
theorem fromPoints
    (full : ∀ w : F, IsAlgebraic ℚ⟮p.q⟯ w ↔ w ∈ ℚ⟮d.t⟯)
    (hit : ∃ x ∈ level d, closedDegree d x = 1)
    (sole : ∃! x, x ∈ boundary d) : Parametrized d := by
  obtain ⟨x,hx,one⟩ := hit
  obtain ⟨e,gen,pt⟩ := sectionPoint d x hx one
  obtain ⟨h,nh,zero,dv⟩ := principal d x hx e pt
  let a := numerator d.t
  let b := denominator d.t
  have den : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den R d.t).property
  have eq : inc a = d.t * inc b :=
    (div_eq_iff (Seat59.inc_ne den)).mp (IsFractionRing.mk'_num_den' R d.t)
  let u := (Meeting.A z τ m).G.base.ι ≫ d.map
  have co := bezout d.t d.tr u d.generic a b (IsFractionRing.num_den_reduced R d.t) eq
  have sp := evalAt u e gen d.t d.generic a b eq
  have read : i₀ Z = d.t := (Connected.embedEq d.t d.tr X).trans (aeval_X _)
  let s : SectionAt (i₀) := ⟨e,a,b,co,by rw [read,eq],sp,h,nh,zero,dv⟩
  obtain ⟨v,cv⟩ := uniquePole z τ m d full sole
  exact param s v cv (fieldClosed p d.t d.tr full)
end OnLeaf

section Raw
local instance : Algebra ℚ T := RatFunc.instAlgebraOfPolynomial ℚ ℚ
variable {Y : Seat59.Fixed f} {p : R27Transverse67.Pair Y} {P : Extension Y}
    (d : Connected.Data p P)

theorem independentBase (reg : R27Classification58.Regular f) :
    Transcendental ℚ⟮d.t⟯ (inc f) := by
  have out : d.t ∉ ℚ⟮inc f⟯ :=
    fun h => p.outside (adjoin_simple_le_iff.mpr h (Connected.factor d))
  have hi := R27Pencil59.transverse reg out
  have ht := hi.transcendental_adjoin (i := 0) (s := {(1 : Fin 2)}) (by decide)
  rw [Set.image_singleton] at ht
  exact fun e => ht (IntermediateField.isAlgebraic_adjoin_iff.mp e)

/-- Transfer coefficients through the actual embedding. Constancy of both
coordinates would put f in the base field of this same leaf. -/
theorem rawOfCover (reg : R27Classification58.Regular f) (c : Cover d) :
    R27Reached71.Raw d.t := by
  let k := ℚ⟮d.t⟯
  let i := Connected.embed d.t d.tr
  obtain ⟨e,he⟩ := through k.val.toRingHom k.val.injective i (fun y =>
    ⟨⟨i y,(rangeEmbed d.t d.tr _).mpr ⟨y,rfl⟩⟩,rfl⟩)
  have ev : e (rationalInc X) = R27Reached71.chosen d.t := by
    apply k.val.injective
    exact (DFunLike.congr_fun he _).trans ((Connected.embedEq d.t d.tr X).trans (aeval_X _))
  let g := (mapRingHom e).comp c.φ
  let x := g ∘ MvPolynomial.X
  have same : MvPolynomial.aeval (R := ℚ) x = g.toRatAlgHom := by
    ext j
    rw [MvPolynomial.aeval_X]
    rfl
  refine ⟨c.a,c.b,c.ratio,x,?_⟩
  rw [same]
  change g c.b ≠ 0 ∧ g c.a = _ * g c.b ∧ _
  refine ⟨(map_ne_zero_iff g ((Polynomial.map_injective e e.injective).comp c.inj)).mpr c.den,?_,?_⟩
  · change (c.φ c.a).map e = _ * (c.φ c.b).map e
    rw [c.coord,Polynomial.map_mul,map_C,ev]
  by_contra! h
  have small (i : Fin 2) : (c.φ (MvPolynomial.X i)).natDegree = 0 := by
    have q : ((c.φ (MvPolynomial.X i)).map e).natDegree ≤ 0 := h i
    rw [natDegree_map] at q
    exact Nat.eq_zero_of_le_zero q
  have all (a : R) : ∃ b, c.φ a = C b := by
    induction a using MvPolynomial.induction_on with
    | C r => exact ⟨algebraMap ℚ T r,DFunLike.congr_fun (RingHom.ext_rat
        (c.φ.comp MvPolynomial.C) (C.comp (algebraMap ℚ T))) r⟩
    | add a b ha hb =>
      obtain ⟨v,hv⟩ := ha
      obtain ⟨w,hw⟩ := hb
      exact ⟨v+w,by rw [map_add,hv,hw,map_add]⟩
    | mul_X a j ha =>
      obtain ⟨v,hv⟩ := ha
      exact ⟨v * (c.φ (MvPolynomial.X j)).coeff 0,by rw [map_mul,hv,eq_C_of_natDegree_eq_zero (small j),← map_mul,coeff_C_zero]⟩
  obtain ⟨b,hb⟩ := all f
  exact independentBase d reg (isAlgebraic_algebraMap (R := k) (A := F)
    (⟨_,asScalar d c hb⟩ : k))

end Raw

section Constants
open R27Step66 (Symbol Lattice tangent)
variable (J : Symbol F)

/-- Vanishing on an algebraically independent pair forces a zero
derivation. Compare its infinitesimal graph with the zero section. -/
theorem jointZero {a b : F} (ind : AlgebraicIndependent ℚ ![a,b])
    (y : F) (ha : J.j a y = 0) (hb : J.j b y = 0) (w : F) : J.j w y = 0 := by
  let x := ![a,b]
  let k := IntermediateField.adjoin ℚ (Set.range x)
  have basis := ind.isTranscendenceBasis_of_trdeg_le_of_finite
    (by simpa using Origin62.Integral.trdeg)
  have : Algebra.IsAlgebraic k F := basis.isAlgebraic_field
  let s := tangent (RingHom.id F) (fun v => J.j v y) (fun u v => J.add u v y)
    (fun u v => J.mul u v y)
  let j := TrivSqZeroExt.inlHom F F
  let _ := (j.comp (algebraMap ℚ F)).toAlgebra
  have eq : s.toRatAlgHom.comp k.val = j.toRatAlgHom.comp k.val := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro _ ⟨i,rfl⟩
    refine TrivSqZeroExt.ext rfl ?_
    change J.j (x i) y = 0
    fin_cases i
    · exact ha
    exact hb
  let _ := (j.comp (algebraMap k F)).toAlgebra
  let g : F →ₐ[k] DualNumber F := { s with commutes' := fun c => DFunLike.congr_fun eq c }
  let l : F →ₐ[k] DualNumber F := { j with commutes' := fun _ => rfl }
  let π := (TrivSqZeroExt.fstHom F F F).toRingHom
  have nil : IsNilpotent (RingHom.ker π) := ⟨2,TrivSqZeroExt.kerIdeal_sq F F⟩
  have := Algebra.FormallyEtale.of_isSeparable k F
  have same : g = l := by
    apply Algebra.FormallyUnramified.ext _ nil
    intro c
    apply Ideal.Quotient.eq.mpr
    change π (g c - l c) = 0
    rw [map_sub,sub_eq_zero]
    rfl
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (congrArg AlgHom.toRingHom same) w)

theorem determinant {a b : F} (ind : AlgebraicIndependent ℚ ![a,b])
    (nz : ∃ u v, J.j u v ≠ 0) : J.j a b ≠ 0 := by
  intro bad
  obtain ⟨u,v,ne⟩ := nz
  have atA := jointZero J ind a (J.alt _) (by rw [J.skew,bad,neg_zero]) v
  have atB := jointZero J ind b bad (J.alt _) v
  exact ne (jointZero J ind v (by rw [J.skew,atA,neg_zero]) (by rw [J.skew,atB,neg_zero]) u)

end Constants

section Ready
variable (p : R27Transverse67.Pair (Meeting.A z τ m))
    (d : Connected.Data p (onMeeting z τ m (pencil target z)))

theorem coverAt (pm : Parametrized d) : Nonempty (Cover d) := by
  obtain ⟨φ,inj,e⟩ := pm
  have den : denominator d.t ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den R d.t).property
  have eq : inc (numerator d.t) = d.t * inc (denominator d.t) :=
    (div_eq_iff (Seat59.inc_ne den)).mp (IsFractionRing.mk'_num_den' R d.t)
  have co := bezout d.t d.tr (z.y.G.base.ι ≫ d.map) d.generic _ _
    (IsFractionRing.num_den_reduced R d.t) eq
  exact ⟨_,_,co,den,eq,φ,inj,e⟩

theorem oneHitRaw (reg : R27Classification58.Regular f)
    (full : ∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮d.t⟯)
    (one : Connected.hits d = 1) (last : Connected.infinity d = 1) :
    R27Reached71.Raw d.t := by
  have a := rationalMark d (level d) (fun _ h => h.1) _ (levelIff d) one
  have b := rationalMark d (boundary d) (fun _ h => h.1) _ (boundaryIff d) last
  obtain ⟨x,hx,_⟩ := a.1
  have pm := fromPoints z τ m d full ⟨x,hx,a.2 x hx⟩ b.1
  exact rawOfCover d reg (Classical.choice (coverAt z τ m p d pm))

/-- Both the coefficient change and the inverse on a one-hit leaf are
uniform on this single connected witness. -/
theorem ready (h : Numerical p) (free : ∀ x, PrincipalPair p (members p).basis x)
    (hd : 0 < f.totalDegree) (reg : R27Classification58.Regular f)
    (low : Small (Meeting.A z τ m)) (rigid : RigidPole (Meeting.A z τ m)) :
    ∃ d : Connected.Data p (onMeeting z τ m (pencil target z)),
      (∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮d.t⟯) ∧
      (Connected.embed d.t d.tr).comp d.σ = Connected.embed p.q p.trans ∧
      R27Maps70.Matches p (onMeeting z τ m (pencil target z)) (d.map ≫ d.B) ∧
      (R27Maps70.Matches p (onMeeting z τ m (pencil target z)) d.map ↔ d.t = p.q) ∧
      UnitsOnLeaf p h d ∧ 0 < Connected.hits d ∧ 0 < Connected.infinity d ∧
      (Connected.hits d = 1 → Connected.infinity d = 1 → R27Reached71.Raw d.t) := by
  let P := onMeeting z τ m (pencil target z)
  obtain ⟨D,full,eq,gen⟩ := connect z τ m p (members p).basis free
  obtain ⟨g,gl⟩ := Ratio.glue p (members p).basis target free
  have hg : Ratio.Presents p P g := ⟨R27Smooth62.ratUnique _ _,
    fun _ _ b nz => Ratio.onPlane p (members p).basis target free gl b nz⟩
  have : IrreducibleSpace P.T := Base.irreducible
  exact ⟨D,full,eq,gen,matchIff D,noHorizontal z τ m p h D free low,
    hit D hd rigid g hg,puncture D reg,oneHitRaw z τ m p D reg full⟩
end Ready

/-- An upper bound alone is enough on the same witness. -/
theorem marksOfBound {Y : Seat59.Fixed f} {p : R27Transverse67.Pair Y} {P : Extension Y}
    (d : Connected.Data p P) (a : 0 < Connected.hits d) (b : 0 < Connected.infinity d)
    (h : Connected.hits d + Connected.infinity d ≤ 2) : Nonempty (Connected.MarksData d) :=
  ⟨⟨0,b,by omega⟩⟩

section Stalk
variable {p : R27Transverse67.Pair (Meeting.A z τ m)}
    (d : Connected.Data p (onMeeting z τ m (pencil target z)))
local notation "P" => onMeeting z τ m (pencil target z)
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "r" => pullback.snd d.map (eta (P))
local notation "i₀" => Connected.embed d.t d.tr

theorem scalarAt (x : L) (c : T) : i₀ c ∈ (atField z.y (l x)).range := by
  obtain ⟨emb,flat⟩ := projected (P) d.map
  let h := ((l).stalkMap x).hom
  let _ := h.toAlgebra
  have : Module.Flat (O (l x)) (O x) := Flat.stalkMap l x
  have : IsLocalHom (algebraMap (O (l x)) (O x)) :=
    inferInstanceAs (IsLocalHom ((l).stalkMap x).hom)
  have : Module.FaithfullyFlat (O (l x)) (O x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let e : O (l x) ≃+* O x := RingEquiv.ofBijective h
    ⟨RingHom.FaithfullyFlat.injective (f := h) this,SurjectiveOnStalks.stalkMap_surjective l x⟩
  let b := ((R27Smooth62.baseIso T (r x)).hom ≫ (r).stalkMap x).hom
  let u := (atField z.y (l x)).comp e.symm.toRingHom
  have ev : u.comp h = atField z.y (l x) :=
    RingHom.ext fun a => congrArg (atField z.y _) (e.symm_apply_apply a)
  have eq : spMap u ≫ (L).fromSpecStalk x ≫ l = spMap inc ≫ z.y.G.base.ι := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc]
    erw [Chart.specComp u h,ev,R27Marks69.genericMap]
  have act : spMap b = (L).fromSpecStalk x ≫ r := by
    unfold b
    change Spec.map (_ ≫ _) = _
    rw [Spec.map_comp,R27Smooth62.baseSpec,Scheme.SpecMap_stalkMap_fromSpecStalk]
  have same : spMap ((u.comp b).comp rationalInc) ≫ (P).chart =
      spMap (aeval (R := ℚ) d.t).toRingHom ≫ (P).chart := by
    rw [← Chart.specComp,← Chart.specComp,act,Category.assoc,Category.assoc,Category.assoc]
    change spMap u ≫ (L).fromSpecStalk x ≫ r ≫ eta (P) = _
    erw [← pullback.condition,← Category.assoc ((L).fromSpecStalk x),← Category.assoc,
      eq,Category.assoc,d.generic]
  have te : u.comp b = i₀ := by
    apply IsLocalization.ringHom_ext ℚ[X]⁰
    have j := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (P).chart).mp same))
    exact j.trans (RingHom.ext (Connected.embedEq d.t d.tr)).symm
  exact ⟨e.symm (b c),DFunLike.congr_fun te c⟩

theorem regularConstant (full : ∀ w : F, IsAlgebraic ℚ⟮p.q⟯ w ↔ w ∈ ℚ⟮d.t⟯)
    {w : F} (reg : ∀ x : L, w ∈ (atField z.y (l x)).range) : w ∈ ℚ⟮d.t⟯ := by
  let _ := (i₀).toAlgebra
  apply (rangeEmbed d.t d.tr _).mpr
  apply fieldClosed p d.t d.tr full w
  apply _root_.IsIntegral.isAlgebraic
  apply (R27Trace70.valuativeIntegral w).mpr
  intro V b
  obtain ⟨x,hx⟩ := centred z τ m d V b
  obtain ⟨v,rfl⟩ := reg x
  exact hx v

theorem baseRegular (x : L) {w : F} (hw : w ∈ ℚ⟮d.t⟯) :
    w ∈ (atField z.y (l x)).range := by
  obtain ⟨c,rfl⟩ := (rangeEmbed d.t d.tr w).mp hw
  exact scalarAt z τ m d x c

end Stalk

section Volume
open R27Refine69 R27Germs70.Normalize
open R27Refine69.Differential (before)
attribute [local instance] Differential.Site.integral Differential.Site.op
variable {Y : Seat59.Fixed f} (p : R27Transverse67.Pair Y)
local notation "Z" => initial Y
local notation "S" => before Z

/-- Read an actual plurisection once at the generic point. The factor
changing the two stalk frames occurs to precisely the tensor exponent. -/
theorem massOfSection (B : R27Transverse67.Frame p)
    (A : Differential.Data S (Closed.levelD Z)) :
    ∃ U : F, ∀ x : Y.G.X, IsUnit (localRead p B p.u x) →
      ∃ a : O x, IsUnit a ∧ U = Differential.atField S x a *
        (Differential.vol S A.c x * Differential.vol S A.d x)^p.m := by
  obtain ⟨e⟩ := Differential.chosen S (Closed.levelD Z) Y.C.crossing
  let ξ := Differential.ξ S
  let b := Y.C.frames.basis ξ
  obtain ⟨t,ht⟩ := R27Line65.liftMap e.hom ξ
  let k := A.total ξ (t (b.symm 1))
  let r := Differential.rho S
  have scale (v : stalk Y.bundle ξ) : A.total ξ (t v) = b v * k := by
    have h : b v • b.symm 1 = v := by
      apply b.injective
      rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
    exact (congrArg (fun u => A.total ξ (t u)) h.symm).trans
      (by rw [map_smul,map_smul,smul_eq_mul])
  refine ⟨r (localRead p B p.u ξ) * (r k)^p.m,?_⟩
  intro x unit
  obtain ⟨V,i,hx,a,disp⟩ := display p B p.u x
  let y := Differential.inside S (show Nonempty V from ⟨⟨x,hx⟩⟩)
  let s := Y.C.frames.t x
  obtain ⟨u,hu,eq⟩ := localMass Z A e s x (i hx) (Y.C.frames.gen x x _)
  let g := (Y.G.X.presheaf.germ V x hx).hom a
  have ug : IsUnit g := isUnit_of_mul_isUnit_left ((disp x hx) ▸ unit)
  have ev : Differential.atField S x g = r ((Y.G.X.presheaf.germ V ξ y).hom a) :=
    Differential.atRead S x V hx a
  have val : r (b (germ Y.bundle s ξ (i y))) * r k =
      Differential.atField S x u * (Differential.vol S A.c x * Differential.vol S A.d x) := by
    rw [← map_mul,← scale]
    erw [ht]
    exact eq
  refine ⟨g*u^p.m,ug.mul (hu.pow _),?_⟩
  rw [disp ξ y,map_mul,map_pow,mul_assoc,← mul_pow]
  erw [val,map_mul,map_pow,ev,mul_pow,mul_assoc]
end Volume

theorem unitAt {Y : Seat59.Fixed f} {p : R27Transverse67.Pair Y} {P : Extension Y}
    (h : Numerical p) (d : Connected.Data p P) (units : UnitsOnLeaf p h d)
    (x : genericLeaf P d.map) :
    IsUnit (localRead p (realized p h).frame p.u (pullback.fst d.map (eta P) x)) := by
  let y := pullback.fst d.map (eta P) x
  by_cases eq : y = genericPoint Y.G.X
  · change IsUnit (localRead p _ _ y)
    rw [eq]
    exact isUnit_iff_ne_zero.mpr (nowhereZeroGerm p _ _ p.un _)
  have ne : ¬closure ({y} : Set Y.G.X) ⊆ {y} := fun le =>
    aboveGeneric P d.map x ((le.antisymm subset_closure) ▸ isClosed_closure)
  obtain ⟨a,ha,na⟩ := Set.not_subset.mp ne
  have sp := specializes_iff_mem_closure.mpr ha
  have lt : a < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) fun le =>
    na ((Scheme.le_iff_specializes.mp le).antisymm sp).eq
  have up : Order.coheight y ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans (upper (Y := Y) a))
  have lo : Order.coheight y ≠ 0 := by
    intro zero
    exact eq ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp zero)
      (Scheme.le_iff_specializes.mpr (genericPoint_specializes y)))).antisymm
        (genericPoint_specializes _)).eq
  have dim : ringKrullDim (O y) = 1 := (ringKrullDim_stalk_eq_coheight _).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (up.antisymm (Order.one_le_iff_ne_zero.mpr lo)))
  exact (units ⟨y,dim⟩ x rfl).1

section DVR
open R27Step66 (Symbol Lattice)
open IsLocalRing
variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

theorem logDivides (S : Symbol A) (a b c : A)
    (ha : a ≠ 0) (hc : c ∈ maximalIdeal A) : a ∣ c * S.j a b := by
  have gen : (maximalIdeal A).IsPrincipal :=
    ((IsDiscreteValuationRing.TFAE _ (IsDiscreteValuationRing.not_isField _)).out 1 5).mp
      (inferInstance : IsDiscreteValuationRing A)
  obtain ⟨u,hu⟩ := (Submodule.isPrincipal_iff _).mp gen
  obtain ⟨n,v,hv,rfl⟩ := Successor63.pure hu ha
  rw [hu,Ideal.mem_span_singleton] at hc
  obtain ⟨r,rfl⟩ := hc
  have pw (k : ℕ) : u^k ∣ u * S.j (u^k) b := by
    induction k with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨S.j u b + z,?_⟩
      rw [pow_succ,S.mul]
      linear_combination u * hz
  obtain ⟨z,hz⟩ := pw n
  obtain ⟨q,hq⟩ := hv.exists_right_inv
  refine ⟨r * (u * S.j v b * q + z),?_⟩
  rw [S.mul]
  linear_combination r*v*hz - u^n*r*u*S.j v b*hq

theorem clearPole (i : A →+* F) (frac : ∀ x : F, ∃ u v : A, v ≠ 0 ∧ x * i v = i u)
    (a : A) (ha : ¬IsUnit a) (x : F) :
    ∃ n : ℕ, ∀ k ≥ n, (i a)^k * x ∈ i.range := by
  obtain ⟨u,v,nv,h⟩ := frac x
  have all : ∀ I : Ideal A, I ≠ ⊥ → ∃ n : ℕ, I = maximalIdeal A ^ n :=
    ((IsDiscreteValuationRing.TFAE A (IsDiscreteValuationRing.not_isField _)).out 1 7).mp
      (inferInstance : IsDiscreteValuationRing A)
  obtain ⟨n,e⟩ := all (Ideal.span {v}) (mt Ideal.span_singleton_eq_bot.mp nv)
  refine ⟨n,fun k hk => ?_⟩
  have mem : a^k ∈ Ideal.span {v} := by
    rw [e]
    exact Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow (show a ∈ maximalIdeal A from ha) _)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp mem
  exact ⟨u*b,by rw [map_mul,← h,← map_pow,hb,map_mul]; ring⟩
end DVR

open R27Step66 (Symbol Lattice)
def deriv (J : Symbol F) (w t g : F) : F := J.j g t / J.j w t

section Local
variable {A : Type} [CommRing A] [IsDomain A] {i : A →+* F}
    {J : Symbol F} {v w t : F} (B : Lattice i J v)
include B

omit [IsDomain A] in
theorem affineChart (b c u : A) (hu : IsUnit u) (eq : w = i (c*u)) (ht : i b = t)
    (nw : w ≠ 0) (nj : J.j w t ≠ 0) :
    ∃ a : A, J.j w t * i c = w * i a * v ∧
      (IsUnit a → ∀ g ∈ i.range, deriv J w t g ∈ i.range) := by
  obtain ⟨l,hl⟩ := hu.exists_right_inv
  let a := B.symb.j (c*u) b * l
  have rel : J.j w t * i c = w * i a * v := by
    rw [eq,← ht,B.eq]
    unfold a
    rw [map_mul,map_mul]
    have h := congrArg i hl
    rw [map_mul,map_one] at h
    linear_combination - i c * i (B.symb.j (c*u) b) * v * h
  refine ⟨a,rel,?_⟩
  rintro ha _ ⟨g,rfl⟩
  obtain ⟨q,hq⟩ := (hu.mul ha).exists_right_inv
  refine ⟨B.symb.j g b * q,(eq_div_iff nj).mpr ?_⟩
  have h := congrArg i hq
  rw [map_mul,map_mul,map_one] at h
  have nc : i c ≠ 0 := left_ne_zero_of_mul (by rw [← map_mul,← eq]; exact nw : i c * i u ≠ 0)
  apply mul_right_cancel₀ nc
  rw [mul_assoc,rel,eq,map_mul,map_mul,← ht,B.eq]
  linear_combination i c * i (B.symb.j g b) * v * h

theorem poleChart [IsDiscreteValuationRing A] (b c u : A)
    (hc : c ∈ IsLocalRing.maximalIdeal A) (eq : i u = w⁻¹) (ht : i b = t)
    (nw : w ≠ 0) (nj : J.j w t ≠ 0) :
    ∃ a : A, J.j w t * i c = w * i a * v ∧
      (IsUnit a → ¬IsUnit u ∧ ∀ g ∈ i.range, w * deriv J w t g ∈ i.range) := by
  have inv : w * i u = 1 := by rw [eq,mul_inv_cancel₀ nw]
  have nu : u ≠ 0 := fun h => by rw [h,map_zero,mul_zero] at inv; exact zero_ne_one inv
  obtain ⟨q,hq⟩ := logDivides B.symb u b c nu hc
  have j1 : J.j 1 t = 0 := by
    have e := J.mul 1 1 t
    rw [one_mul,one_mul] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  have k := J.mul w (i u) t
  rw [inv,j1,← ht,B.eq,ht] at k
  have e := congrArg i hq
  rw [map_mul,map_mul] at e
  have rel : J.j w t * i c = w * i (-q) * v := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul (inv.symm ▸ one_ne_zero : w * i u ≠ 0))
    rw [map_neg]
    linear_combination -i c * k - w*v*e
  refine ⟨-q,rel,fun ha => ⟨?_,?_⟩⟩
  · intro hu
    have mem : u*q ∈ IsLocalRing.maximalIdeal A := hq ▸ Ideal.mul_mem_right _ _ hc
    exact mem (hu.mul (by simpa using ha.neg))
  rintro _ ⟨g,rfl⟩
  obtain ⟨l,hl⟩ := ha.exists_right_inv
  have r := congrArg i hl
  rw [map_mul,map_one] at r
  refine ⟨c * B.symb.j g b * l,?_⟩
  unfold deriv
  rw [← mul_div_assoc]
  apply (eq_div_iff nj).mpr
  rw [map_mul,map_mul,← ht,B.eq,ht]
  linear_combination i (B.symb.j g b)*i l*rel + w*v*i (B.symb.j g b)*r
end Local

/-- Express the global comparison without extracting a root. Only the
inverse of its scalar value is needed to recover the local unit. -/
theorem comparePower {A : Type} [CommRing A] (i : A →+* F) (inj : Function.Injective i)
    (a c u : A) (hu : IsUnit u) (j w v r b H : F) (m : ℕ) (hm : 0 < m)
    (nw : w ≠ 0) (nh : H ≠ 0) (vol : i c * r = b)
    (read : H = i u * (v*r)^m) (rel : j * i c = w * i a * v) :
    let g := (j*b)^m / (w^m * H)
    g ∈ i.range ∧ (g⁻¹ ∈ i.range → g ≠ 0 → IsUnit a) := by
  intro g
  obtain ⟨l,hl⟩ := hu.exists_right_inv
  have val : i (a^m*l) = g := by
    have e := congrArg i hl
    rw [map_mul,map_one] at e
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero m nw) nh)).mpr
    rw [← vol,← mul_assoc j,rel,read,map_mul,map_pow,mul_pow,mul_pow,mul_pow,mul_pow]
    linear_combination (w^m*i a^m*v^m*r^m)*e
  refine ⟨⟨_,val⟩,?_⟩
  rintro ⟨q,hq⟩ ne
  have unit : IsUnit (a^m*l) := isUnit_iff_exists_inv.mpr ⟨q,inj (by
    rw [map_mul,val,hq,mul_inv_cancel₀ ne,map_one])⟩
  exact isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self a hm.ne') _) unit

/-- The two different actions on stalks. The last clause allows arbitrary
pole orders and asserts eventual clearing, uniformly in larger powers. -/
def LocalLaw (B : Subring F) (out : Prop) (w : F) (D : F → F) : Prop :=
  (¬out → ∀ g ∈ B, D g ∈ B) ∧ (out →
    (∀ g ∈ B, w * D g ∈ B) ∧ (∀ g : F, ∃ n : ℕ, ∀ k ≥ n, (w⁻¹)^k * g ∈ B))

section LocalAction
open R27Refine69 R27Germs70.Normalize
open R27Refine69.Differential (before)
attribute [local instance] Differential.Site.integral Differential.Site.op
variable {p : R27Transverse67.Pair (Meeting.A z τ m)}
    (d : Connected.Data p (onMeeting z τ m (pencil target z)))
local notation "Y" => Meeting.A z τ m
local notation "P" => onMeeting z τ m (pencil target z)
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "Z" => initial (Y)
local notation "S" => before Z
local notation "w" => inc (f - (m.r : R))

theorem stalkFraction (y : z.y.G.X) (g : F) :
    ∃ u v : O y, v ≠ 0 ∧ g * atField z.y y v = atField z.y y u := by
  obtain ⟨u,v,nv,e⟩ := IsFractionRing.div_surjective (O y)
    (show ↥z.y.G.X.functionField from (EndCharts64.rho z.y).symm g)
  have eq := congrArg (EndCharts64.rho z.y) e
  erw [map_div₀,RingEquiv.apply_symm_apply] at eq
  have nv := nonZeroDivisors.ne_zero nv
  exact ⟨u,v,nv,(eq_div_iff ((map_ne_zero_iff _ (atField_inj z.y y)).mpr nv)).mp eq.symm⟩

theorem atInfinity (x : L) (out : outside d x) :
    (w)⁻¹ ∈ (atField z.y (l x)).range := by
  obtain ⟨j,hj⟩ := (R27Terminal63.branchCover z.y _).mp
    (show l x ∈ R27Terminal63.infinitySet z.y from out)
  have g : IsGenericPoint (l x) (R27Terminal63.locus z.y j) := R27Terminal63.branchGeneric z.y j _ hj (aboveGeneric (P) d.map x)
  have eq := g.eq (R27Terminal63.Components.generic z.y j)
  rw [eq,← (EndCharts64.alignment z.y τ j).1]
  exact ((R27Terminal63.Critical.family z.y z.free τ).2 m.r m.regular).2.1 j

theorem cutNonunit (A : Differential.Data S (Closed.levelD Z)) (x : L)
    (out : outside d x) : A.cut (l x) ∈ IsLocalRing.maximalIdeal (O (l x)) := by
  let I := Closed.levelD Z
  have supp : l x ∈ I.support := outsideCut d out
  have le : idealAt I (l x) ≤ IsLocalRing.maximalIdeal (O (l x)) := by
    refine iSup_le fun V => iSup_le fun hV => Ideal.map_le_iff_le_comap.mpr ?_
    intro r hr
    have q := (Scheme.IdealSheafData.mem_support_iff.mp supp) V
    have u := (z.y.G.X.mem_zeroLocus_iff _ _).mp q r hr
    exact fun hu => u ((z.y.G.X.mem_basicOpen r _ hV).mpr hu)
  rw [(A.spec (l x)).1] at le
  exact le (Ideal.subset_span rfl)

theorem chartLaw (A : Differential.Data S (Closed.levelD Z))
    (nj : (Differential.bracket S A.c).j w d.t ≠ 0) (x : L) :
    let J := Differential.bracket S A.c
    let i := atField z.y (l x)
    ∃ a : O (l x), J.j w d.t * i (A.cut (l x)) = w * i a * Differential.vol S A.c (l x) ∧
      (IsUnit a → LocalLaw i.range (outside d x) w (deriv J w d.t)) := by
  intro J i
  let y := l x
  have nw : w ≠ 0 := Seat59.inc_ne m.h
  obtain ⟨B⟩ := Differential.lattice S A.c y
  obtain ⟨b,hb⟩ := baseRegular z τ m d x (mem_adjoin_simple_self ℚ d.t)
  by_cases out : outside d x
  · have := Extension.regularSurface (Y) y
    have := dvr (cutCurve d x (outsideCut d out))
    obtain ⟨u,hu⟩ := atInfinity z τ m d x out
    obtain ⟨a,rel,law⟩ := poleChart B b (A.cut y) u (cutNonunit z τ m d A x out) hu hb nw nj
    refine ⟨a,rel,fun ua => ⟨fun no => (no out).elim,fun _ => ⟨(law ua).2,?_⟩⟩⟩
    intro g
    rw [← hu]
    exact clearPole i (stalkFraction z y) u (law ua).1 g
  have on : y ∈ Differential.planeU S := by
    obtain ⟨q,hq⟩ := not_not.mp out
    exact ⟨q,trivial,hq⟩
  obtain ⟨u,hu,eu⟩ := Origin62.Division.generators (A.spec y).2
    ((A.spec y).1.symm.trans (cutOnPlane Z m.reduced y on))
  have eq : w = Differential.atField S y (A.cut y * u) := by
    erw [← eu,Differential.atRead S,Differential.planeRead S]
  obtain ⟨a,rel,law⟩ := affineChart B b (A.cut y) u hu eq hb nw nj
  exact ⟨a,rel,fun ua => ⟨fun _ => law ua,fun yes => (out yes).elim⟩⟩

theorem globalLaw (h : Numerical p) (units : UnitsOnLeaf p h d)
    (full : ∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮d.t⟯)
    (A : Differential.Data S (Closed.levelD Z))
    (nj : (Differential.bracket S A.c).j w d.t ≠ 0) (x : L) :
    LocalLaw (atField z.y (l x)).range (outside d x) w
      (deriv (Differential.bracket S A.c) w d.t) := by
  let J := Differential.bracket S A.c
  obtain ⟨H,hH⟩ := massOfSection p (realized p h).frame A
  have nh : H ≠ 0 := by
    obtain ⟨u,hu,e⟩ := hH (l x) (unitAt h d units x)
    rw [e]
    obtain ⟨B⟩ := Differential.lattice S A.c (l x)
    exact mul_ne_zero (hu.map _).ne_zero (pow_ne_zero _ (mul_ne_zero B.nz
      (right_ne_zero_of_mul (by rw [A.sectionAt]; exact A.base_ne :
        Differential.atField S (l x) (A.cut (l x)) * Differential.vol S A.d (l x) ≠ 0))))
  have nw := Seat59.inc_ne m.h
  let q := (J.j w d.t * A.base)^p.m / ((w)^p.m * H)
  have nq : q ≠ 0 := div_ne_zero (pow_ne_zero _ (mul_ne_zero nj A.base_ne))
    (mul_ne_zero (pow_ne_zero _ nw) nh)
  have loc (y : L) :
      q ∈ (atField z.y (l y)).range ∧
      (q⁻¹ ∈ (atField z.y (l y)).range →
        LocalLaw (atField z.y (l y)).range (outside d y) w (deriv J w d.t)) := by
    obtain ⟨u,hu,e⟩ := hH (l y) (unitAt h d units y)
    obtain ⟨a,r,go⟩ := chartLaw z τ m d A nj y
    have c := comparePower (atField z.y (l y)) (atField_inj _ _) a (A.cut (l y)) u hu
      (J.j w d.t) w (Differential.vol S A.c (l y)) (Differential.vol S A.d (l y))
      A.base H p.m p.pos nw nh (A.sectionAt (l y)) e r
    exact ⟨c.1,fun inv => go (c.2 inv nq)⟩
  have scalar := regularConstant z τ m d full (fun y => (loc y).1)
  exact (loc x).2 (baseRegular z τ m d x (inv_mem scalar))
end LocalAction

/-- Coordinates f and f-r have the same derivative. Coefficients range
over the full connected base and the kernel is exactly that base. -/
structure Flow (E : IntermediateField ℚ F) (a w : F) (D : F → F) : Prop where
  add : ∀ x y, D (x+y) = D x + D y
  mul : ∀ x y, D (x*y) = x * D y + y * D x
  axis : D a = 1
  shifted : D w = 1
  fixed : ∀ c : E, D c.val = 0
  kernel : ∀ g, D g = 0 → g ∈ E

section Flow
variable {E : IntermediateField ℚ F} {a w : F} {D : F → F} (H : Flow E a w D)
include H

theorem diffPower (b : F) (hb : D b = 1) (n : ℕ) :
    D (b^(n+1)) = (n+1:F) * b^n := by
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    rw [pow_succ,H.mul,hb,ih,Nat.cast_succ,pow_succ]
    ring

theorem primitive (p : Polynomial E) :
    ∃ q : Polynomial E, D (aeval a q) = aeval a p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,by rw [map_add,H.add,hu,hv,map_add]⟩
  | monomial n c =>
    let b : E := c / (n+1:E)
    refine ⟨C b * X^(n+1),?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,H.mul,
      diffPower H a H.axis n,map_mul,aeval_C,map_pow,aeval_X]
    change b.val * _ + _ * D b.val = c.val * _
    rw [H.fixed,mul_zero,add_zero,← mul_assoc]
    have e : b.val * (n+1:F) = c.val := by
      have q : b * (n+1:E) = c := div_mul_cancel₀ c (by exact_mod_cast Nat.succ_ne_zero n)
      simpa using congrArg E.val q
    rw [e]

theorem integrate {g : F} (p : Polynomial E) (hp : aeval a p = D g) :
    ∃ q : Polynomial E, aeval a q = g := by
  obtain ⟨q,hq⟩ := primitive H p
  have zero : D (g - aeval a q) = 0 := by
    apply add_right_cancel (b := D (aeval a q))
    rw [← H.add,sub_add_cancel,zero_add,hq,hp]
  let c : E := ⟨_,H.kernel _ zero⟩
  refine ⟨C c + q,?_⟩
  rw [map_add,aeval_C]
  exact sub_add_cancel _ _

theorem stepBound {B : Subring F} (nw : w ≠ 0)
    (law : ∀ g ∈ B, w * D g ∈ B)
    (n : ℕ) (g : F) (reg : (w⁻¹)^(n+1) * g ∈ B) :
    (w⁻¹)^n * D g ∈ B := by
  let b := (w⁻¹)^(n+1) * g
  have identity : w^(n+1) * b = g := by
    unfold b
    rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ nw,one_pow,one_mul]
  have calcD : (w⁻¹)^n * D g = w * D b + (n+1:F) * b := by
    conv => lhs; rw [← identity,H.mul,diffPower H w H.shifted,pow_succ]
    have cancel : (w⁻¹)^n * w^n = 1 := by rw [← mul_pow,inv_mul_cancel₀ nw,one_pow]
    linear_combination (w * D b + (n+1:F) * b)*cancel
  rw [calcD]
  exact B.add_mem (law b reg) (by
    have h := B.nsmul_mem reg (n+1)
    rw [nsmul_eq_mul,Nat.cast_succ] at h
    exact h)
end Flow

section Differential
open R27Refine69
open R27Refine69.Differential (before)
variable {p : R27Transverse67.Pair (Meeting.A z τ m)}
    (d : Connected.Data p (onMeeting z τ m (pencil target z)))
local notation "P" => onMeeting z τ m (pencil target z)
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "Z" => initial (Meeting.A z τ m)
local notation "S" => before Z
local notation "w" => inc (f - (m.r : R))

theorem normalDerivative (reg : R27Classification58.Regular f)
    (h : Numerical p) (units : UnitsOnLeaf p h d)
    (full : ∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮d.t⟯) :
    ∃ D : F → F, Flow ℚ⟮d.t⟯ (inc f) w D ∧
      ∀ x : L, LocalLaw (atField z.y (l x)).range (outside d x) w D := by
  obtain ⟨A⟩ := Differential.data S (Closed.levelD Z) m.C.crossing
  let J := Differential.bracket S A.c
  obtain ⟨B⟩ := Differential.lattice S A.c (Differential.ξ S)
  have nz : ∃ u v, J.j u v ≠ 0 := ⟨_,_,R27Step66.normal_ne B⟩
  have nf := determinant J (R27Trace70.independentPair d.tr (independentBase d reg)) nz
  have one : J.j 1 d.t = 0 := by
    have e := J.mul 1 1 d.t
    rw [one_mul,one_mul] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  have nat (n : ℕ) : J.j (n:F) d.t = 0 := by
    induction n with
    | zero =>
      have e := J.add 0 0 d.t
      rw [zero_add] at e
      rw [Nat.cast_zero]
      exact (add_left_cancel ((add_zero _).trans e)).symm
    | succ n ih => rw [Nat.cast_succ,J.add,ih,one,zero_add]
  have shift : J.j w d.t = J.j (inc f) d.t := by
    have q : w + (m.r:F) = inc f := by rw [map_sub,map_natCast,sub_add_cancel]
    exact (show J.j w d.t = J.j (w + (m.r:F)) d.t by rw [J.add,nat,add_zero]).trans
      (congrArg (J.j · d.t) q)
  have nj : J.j w d.t ≠ 0 := by rw [shift,J.skew]; exact neg_ne_zero.mpr nf
  let D := deriv J w d.t
  have ad (x y : F) : D (x+y) = D x + D y := by unfold D deriv; rw [J.add,add_div]
  have mu (x y : F) : D (x*y) = x * D y + y * D x := by
    unfold D deriv
    rw [J.mul,add_div,mul_div_assoc,mul_div_assoc]
  refine ⟨D,⟨ad,mu,?_,div_self nj,?_,?_⟩,globalLaw z τ m d h units full A nj⟩
  · unfold D deriv
    rw [← shift,div_self nj]
  · let s := R27Step66.tangent (RingHom.id F) D ad mu
    let j := TrivSqZeroExt.inlHom F F
    let _ := (j.comp (algebraMap ℚ F)).toAlgebra
    let k := ℚ⟮d.t⟯
    have e : s.toRatAlgHom.comp k.val = j.toRatAlgHom.comp k.val := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      rintro _ rfl
      refine TrivSqZeroExt.ext rfl ?_
      change J.j d.t d.t / _ = 0
      rw [J.alt,zero_div]
    exact fun c => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e c)
  intro g dg
  by_contra bad
  have tr : Transcendental ℚ⟮d.t⟯ g := by
    intro alg
    let _ := (Connected.embed d.t d.tr).toAlgebra
    apply bad
    apply (rangeEmbed d.t d.tr g).mpr
    apply fieldClosed p d.t d.tr full g
    apply _root_.IsIntegral.isAlgebraic
    apply (R27Trace70.valuativeIntegral g).mpr
    intro V b
    apply (R27Trace70.valuativeIntegral g).mp alg.isIntegral V
    intro c
    obtain ⟨v,hv⟩ := (rangeEmbed d.t d.tr c.val).mp c.property
    change c.val ∈ V
    exact hv ▸ b v
  have ne := determinant J (R27Trace70.independentPair d.tr tr) nz
  exact (div_ne_zero (show J.j g d.t ≠ 0 by rw [J.skew]; exact neg_ne_zero.mpr ne) nj) dg

end Differential

section Filtration
variable {p : R27Transverse67.Pair (Meeting.A z τ m)}
    (d : Connected.Data p (onMeeting z τ m (pencil target z)))
local notation "P" => onMeeting z τ m (pencil target z)
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "w" => inc (f - (m.r : R))

/-- Properness deals with order zero. On each successive step,
differentiation decreases the entire pole bound by one copy of f-r. -/
theorem polynomiality (reg : R27Classification58.Regular f)
    (h : Numerical p) (units : UnitsOnLeaf p h d)
    (full : ∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮d.t⟯)
    (a : R) : ∃ q : Polynomial ℚ⟮d.t⟯, aeval (inc f) q = inc a := by
  obtain ⟨D,H,law⟩ := normalDerivative z τ m d reg h units full
  let B := fun x : L => (atField z.y (l x)).range
  let Good := fun n : ℕ => fun g : F =>
    (∀ x : L, ¬outside d x → g ∈ B x) ∧
    (∀ x : L, outside d x → (w)⁻¹^n * g ∈ B x)
  have step (n : ℕ) (g : F) (ok : Good n g) :
      ∃ q : Polynomial ℚ⟮d.t⟯, aeval (inc f) q = g := by
    induction n generalizing g with
    | zero =>
      have mem : g ∈ ℚ⟮d.t⟯ := by
        apply regularConstant z τ m d full
        intro x
        by_cases o : outside d x
        · have t := ok.2 x o
          rw [pow_zero,one_mul] at t
          exact t
        exact ok.1 x o
      exact ⟨C (⟨g,mem⟩ : ℚ⟮d.t⟯),aeval_C _ _⟩
    | succ n ih =>
      have dg : Good n (D g) :=
        ⟨fun x o => (law x).1 o g (ok.1 x o),
          fun x o => stepBound H (Seat59.inc_ne m.h) ((law x).2 o).1 n g (ok.2 x o)⟩
      obtain ⟨q,hq⟩ := ih (D g) dg
      exact integrate H q hq
  have finite : Finite ↥(boundary d) := by
    have := cutFinite d
    exact Finite.of_injective (fun x : ↥(boundary d) =>
      (⟨x.val,x.property.1⟩ : ↥(cut d))) (fun _ _ e => Subtype.ext (congrArg (fun a : ↥(cut d) => a.val) e))
  choose b hb using fun x : ↥(boundary d) => ((law x.val).2 x.property.2).2 (inc a)
  obtain ⟨n,hn⟩ := (Set.finite_range b).bddAbove
  apply step n
  refine ⟨?_,fun x o => ?_⟩
  · intro x o
    have on : l x ∈ EndCharts64.planeU z.y := by
      obtain ⟨q,hq⟩ := not_not.mp o
      exact ⟨q,trivial,hq⟩
    erw [← EndCharts64.planeRead z.y,← EndCharts64.atRead z.y (l x) _ on]
    exact ⟨_,rfl⟩
  let y : ↥(boundary d) := ⟨x,outsideCut d o,o⟩
  exact hb y n (hn (Set.mem_range_self y))
end Filtration

theorem coverByEval (E : IntermediateField ℚ F) (tr : Transcendental E (inc f))
    (poly : ∀ a : R, ∃ q : Polynomial E, aeval (inc f) q = inc a) :
    R27Reached71.Cover E := by
  let ev := (aeval (R := E) (inc f)).toRingHom
  have inj : Function.Injective ev := transcendental_iff_injective.mp tr
  obtain ⟨φ,hφ⟩ := through ev inj inc poly
  have val (a : R) : ev (φ a) = inc a := DFunLike.congr_fun hφ a
  refine ⟨φ.toRatAlgHom,fun a b c => ?_⟩
  change φ a = C c * φ b ↔ _
  rw [← inj.eq_iff,val,map_mul,val,show ev (C c) = c.val from aeval_C _ _]

theorem changeCoefficients {v : R} (tr : Transcendental ℚ v)
    (ind : Transcendental (E v) (inc f))
    (poly : ∀ a : R, ∃ q : Polynomial (E v), aeval (inc f) q = inc a) :
    Coordinate v f := by
  let H := (aeval (R := E v) (inc f)).toRingHom
  have inj : Function.Injective H := transcendental_iff_injective.mp ind
  obtain ⟨φ,hφ⟩ := through H inj inc poly
  have ev (a : R) : H (φ a) = inc a := DFunLike.congr_fun hφ a
  have hi : Function.Injective φ := fun a b e => inc_injective ((ev a).symm.trans ((congrArg H e).trans (ev b)))
  have := parameterFraction tr
  let ρ := IsLocalization.algEquiv ℚ[X]⁰ (E v) T
  let σ := Polynomial.mapEquiv ρ.toRingEquiv
  refine ⟨σ.toRingHom.comp φ,σ.injective.comp hi,?_,?_⟩
  · intro q
    have e : φ (atBase v q) = C (param v q) := inj ((ev _).trans (aeval_C (R := E v) (inc f) (param v q)).symm)
    change (φ (atBase v q)).map ρ.toRingEquiv.toRingHom = _
    rw [e,map_C]
    exact congrArg C (ρ.commutes q)
  have e : φ f = X := inj ((ev f).trans (aeval_X _).symm)
  change (φ f).map ρ.toRingEquiv.toRingHom = _
  rw [e,map_X]

/-- The second coordinate is f itself. The base generator is recovered
from the primitive ratio, before any specialization to rational points. -/
theorem coordinate {p : R27Transverse67.Pair (Meeting.A z τ m)}
    (d : Connected.Data p (onMeeting z τ m (pencil target z)))
    (reg : R27Classification58.Regular f)
    (h : Numerical p) (free : ∀ x, PrincipalPair p (members p).basis x)
    (units : UnitsOnLeaf p h d)
    (full : ∀ x : F, IsAlgebraic ℚ⟮p.q⟯ x ↔ x ∈ ℚ⟮d.t⟯) :
    ∃ v : R, ℚ⟮inc v⟯ = ℚ⟮d.t⟯ ∧ R27Maps70.LineSolve v ∧ Coordinate v f := by
  have poly := polynomiality z τ m d reg h units full
  have ind := independentBase d reg
  have cov := coverByEval ℚ⟮d.t⟯ ind poly
  obtain ⟨a,b,cop,nb,eq⟩ := R27Reached71.reducePair p (members p).basis free
  obtain ⟨v,ev,sol⟩ := R27Reached71.recoverGenerator cov (Connected.factor d) p.trans cop nb eq
  have tr : Transcendental ℚ v := by
    apply nonconstant
    intro c e
    have mem : ℚ⟮inc v⟯ ≤ ℚ⟮inc f⟯ := by
      apply adjoin_simple_le_iff.mpr
      rw [e]
      exact memField (v := f) ((Algebra.adjoin ℚ {f}).algebraMap_mem c)
    rw [ev] at mem
    exact p.outside (mem (Connected.factor d))
  refine ⟨v,ev,sol,changeCoefficients tr ?_ ?_⟩
  · unfold R27Fibre60.E
    rw [ev]
    exact ind
  unfold R27Fibre60.E
  rw [ev]
  exact poly


section Rational
/-- Having no affine denominators in the f-coordinate implies that either
of f-r and its reciprocal generates the entire field over the same base. -/
theorem rationality (E : IntermediateField ℚ F)
    (poly : ∀ a : R, ∃ q : Polynomial E, aeval (inc f) q = inc a)
    (s : F) (hs : inc f ∈ IntermediateField.adjoin E {s}) (g : F) :
    g ∈ IntermediateField.adjoin E {s} := by
  let H := IntermediateField.adjoin E {s}
  have mem (a : R) : inc a ∈ H := by
    obtain ⟨q,hq⟩ := poly a
    rw [← hq]
    clear hq
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
      exact mul_mem (H.algebraMap_mem c) (pow_mem hs n)
  obtain ⟨a,b,_,eq⟩ := IsFractionRing.div_surjective R g
  exact eq ▸ div_mem (mem a) (mem b)

theorem reduced (E : IntermediateField ℚ F) (s g : F)
    (mem : g ∈ IntermediateField.adjoin E {s}) :
    ∃ p q : Polynomial E, IsCoprime p q ∧ aeval s p = g * aeval s q := by
  by_cases h : g = 0
  · exact ⟨0,1,isCoprime_zero_left.mpr isUnit_one,by rw [map_zero,h,zero_mul]⟩
  obtain ⟨a,b,r⟩ := (mem_adjoin_simple_iff E _).mp mem
  have na : a ≠ 0 := fun z => h (by rw [r,z,map_zero,zero_div])
  have nb : aeval s b ≠ 0 := fun z => h (by rw [r,z,div_zero])
  obtain ⟨p,q,k,c,hp,hq⟩ := UniqueFactorizationMonoid.exists_reduced_factors a na b
  rw [← hp,← hq,map_mul,map_mul] at r
  rw [← hq,map_mul] at nb
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul nb)] at r
  exact ⟨p,q,IsRelPrime.isCoprime c,(div_eq_iff (right_ne_zero_of_mul nb)).mp r.symm⟩
end Rational

/-- A common coordinate with the same residue determines every value.
Clear a coprime denominator first, so it remains a unit in both stalks. -/
theorem commonLift {A B k : Type} [CommRing A] [CommRing B] [Field k]
    (i : A →+* F) (j : B →+* F) (ii : Function.Injective i) (ij : Function.Injective j)
    (a : A →+* k) (b : B →+* k) [IsLocalHom b]
    (E : IntermediateField ℚ F) (s : F)
    (rat : ∀ g : F, g ∈ IntermediateField.adjoin E {s})
    (u : E →+* A) (v : E →+* B) (eu : i.comp u = algebraMap E F) (ev : j.comp v = algebraMap E F)
    (eq : a.comp u = b.comp v) (x : A) (y : B) (hx : i x = s) (hy : j y = s) (e : a x = b y) :
    ∃ t : A →+* B, j.comp t = i ∧ b.comp t = a := by
  let U := eval₂RingHom u x
  let V := eval₂RingHom v y
  have uni : i.comp U = (aeval (R := E) s).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change i (eval₂ u x (C c)) = aeval s (C c)
      rw [eval₂_C,aeval_C]
      exact DFunLike.congr_fun eu c
    exact (congrArg i (eval₂_X _ _)).trans (hx.trans (aeval_X _).symm)
  have unj : j.comp V = (aeval (R := E) s).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change j (eval₂ v y (C c)) = aeval s (C c)
      rw [eval₂_C,aeval_C]
      exact DFunLike.congr_fun ev c
    exact (congrArg j (eval₂_X _ _)).trans (hy.trans (aeval_X _).symm)
  have read (p : Polynomial E) : a (U p) = b (V p) := by
    have same : a.comp U = b.comp V := by
      apply Polynomial.ringHom_ext
      · intro c
        change a (eval₂ u x (C c)) = b (eval₂ v y (C c))
        rw [eval₂_C,eval₂_C]
        exact DFunLike.congr_fun eq c
      exact (congrArg a (eval₂_X _ _)).trans (e.trans (congrArg b (eval₂_X _ _)).symm)
    exact DFunLike.congr_fun same p
  have go (r : A) : ∃ z, j z = i r ∧ b z = a r := by
    obtain ⟨p,q,cp,ratio⟩ := reduced E s (i r) (rat _)
    have rel : U p = r * U q := by
      apply ii
      rw [map_mul,show i (U p) = _ from DFunLike.congr_fun uni p,
        show i (U q) = _ from DFunLike.congr_fun uni q]
      exact ratio
    have uq : IsUnit (U q) := (cp.symm.map U).isUnit_of_dvd ⟨r,rel.trans (mul_comm _ _)⟩
    have vq : IsUnit (V q) := (isUnit_map_iff b _).mp ((read q) ▸ uq.map a)
    obtain ⟨l,hl⟩ := vq.exists_right_inv
    have hj : j (V p) = i r * j (V q) := by
      rw [show j (V p) = _ from DFunLike.congr_fun unj p,
        show j (V q) = _ from DFunLike.congr_fun unj q]
      exact ratio
    refine ⟨V p * l,?_,?_⟩
    · rw [map_mul,hj,mul_assoc,← map_mul,hl,map_one,mul_one]
    rw [map_mul,← read,rel,map_mul,read q,mul_assoc,← map_mul,hl,map_one,mul_one]
  obtain ⟨t,ht⟩ := through j ij i (fun r => (go r).imp fun _ h => h.1)
  refine ⟨t,ht,RingHom.ext fun r => ?_⟩
  obtain ⟨l,hl,he⟩ := go r
  exact (congrArg b (ij ((DFunLike.congr_fun ht r).trans hl.symm))).trans he

section Points
variable {p : R27Transverse67.Pair (Meeting.A z τ m)}
    (d : Connected.Data p (onMeeting z τ m (pencil target z)))
local notation "P" => onMeeting z τ m (pencil target z)
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "r" => pullback.snd d.map (eta (P))
local notation "W" => inc (f - (m.r : R))
local notation "J" => LeafPoint (P) d.map
local notation "Ω₀" => AlgebraicClosure T
local notation "i₀" => Connected.embed d.t d.tr

abbrev point (v : J) := v.val ≫ l
abbrev center (v : J) := point z τ m d v (IsLocalRing.closedPoint Ω₀)
abbrev valueAt (v : J) := (Scheme.stalkClosedPointTo (point z τ m d v)).hom
abbrev fieldAt (v : J) := atField z.y (center z τ m d v)

theorem scalarValue (v : J) (c : T) (a : O (center z τ m d v))
    (ha : fieldAt z τ m d v a = i₀ c) :
    valueAt z τ m d v a = algebraMap T Ω₀ c := by
  let y := center z τ m d v
  let i := fieldAt z τ m d v
  let e := valueAt z τ m d v
  obtain ⟨b,hb⟩ := through i (atField_inj z.y y) (i₀)
    (scalarAt z τ m d (v.val (IsLocalRing.closedPoint Ω₀)))
  have dom := Chart.dominant i (atField_inj z.y y)
  have eq : z.y.G.X.fromSpecStalk y ≫ d.map = spMap b ≫ eta (P) := by
    apply ext_of_isDominant_of_isSeparated (P).π (R27Smooth62.ratUnique _ _) (spMap i)
    erw [← Category.assoc,R27Marks69.genericMap,Category.assoc,d.generic,
      ← Category.assoc (spMap i),Chart.specComp,hb,R27Transverse67.eta,
      ← Category.assoc (spMap (i₀)),Chart.specComp (i₀) rationalInc]
    rw [show (i₀).comp rationalInc = (aeval (R := ℚ) d.t).toRingHom from
      RingHom.ext (Connected.embedEq d.t d.tr)]
  have comm : spMap (e.comp b) ≫ eta (P) = spMap (algebraMap T Ω₀) ≫ eta (P) := by
    rw [← Chart.specComp,Category.assoc,← eq,← Category.assoc]
    have h : spMap e ≫ z.y.G.X.fromSpecStalk y = point z τ m d v :=
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
    rw [h]
    unfold point
    rw [Category.assoc,pullback.condition,← Category.assoc,v.property]
  have agree : e.comp b = algebraMap T Ω₀ := by
    apply IsLocalization.ringHom_ext ℚ[X]⁰
    unfold R27Transverse67.eta at comm
    rw [← Category.assoc,← Category.assoc (spMap (algebraMap T Ω₀)),Chart.specComp,
      Chart.specComp] at comm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (P).chart).mp comm))
  have ab : a = b c := atField_inj z.y y (ha.trans (DFunLike.congr_fun hb c).symm)
  rw [ab]
  exact DFunLike.congr_fun agree c

theorem equalPoint (v u : J) (s : F) (rat : ∀ g : F, g ∈ IntermediateField.adjoin ℚ⟮d.t⟯ {s})
    (hv : ∃ a, fieldAt z τ m d v a = s ∧ valueAt z τ m d v a = 0)
    (hu : ∃ a, fieldAt z τ m d u a = s ∧ valueAt z τ m d u a = 0) : v = u := by
  let x := center z τ m d v
  let y := center z τ m d u
  let i := fieldAt z τ m d v
  let j := fieldAt z τ m d u
  let a := valueAt z τ m d v
  let b := valueAt z τ m d u
  let k := ℚ⟮d.t⟯
  obtain ⟨g,hg⟩ := through i (atField_inj z.y x) (algebraMap k F)
    (fun c => baseRegular z τ m d (v.val (IsLocalRing.closedPoint Ω₀)) c.property)
  obtain ⟨h,hh⟩ := through j (atField_inj z.y y) (algebraMap k F)
    (fun c => baseRegular z τ m d (u.val (IsLocalRing.closedPoint Ω₀)) c.property)
  have same : a.comp g = b.comp h := by
    apply RingHom.ext
    intro c
    obtain ⟨t,et⟩ := (rangeEmbed d.t d.tr c.val).mp c.property
    exact (scalarValue z τ m d v t (g c) ((DFunLike.congr_fun hg c).trans et.symm)).trans
      (scalarValue z τ m d u t (h c) ((DFunLike.congr_fun hh c).trans et.symm)).symm
  obtain ⟨X,hX,eX⟩ := hv
  obtain ⟨Y,hY,eY⟩ := hu
  obtain ⟨t,ht,comp⟩ := commonLift i j (atField_inj z.y x) (atField_inj z.y y) a b k s rat
    g h hg hh same X Y hX hY (eX.trans eY.symm)
  have dom := Chart.dominant j (atField_inj z.y y)
  have eq : z.y.G.X.fromSpecStalk y = spMap t ≫ z.y.G.X.fromSpecStalk x := by
    apply ext_of_isDominant_of_isSeparated z.y.G.π (R27Smooth62.ratUnique _ _) (spMap j)
    erw [← Category.assoc (spMap j) (spMap t),Chart.specComp,ht,
      R27Marks69.genericMap,R27Marks69.genericMap]
  have ev : point z τ m d v = point z τ m d u := by
    have lft : spMap a ≫ z.y.G.X.fromSpecStalk x = point z τ m d v :=
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
    have rgt : spMap b ≫ z.y.G.X.fromSpecStalk y = point z τ m d u :=
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
    rw [← lft,← rgt,eq,← Category.assoc,Chart.specComp,comp]
  exact Subtype.ext (pullback.hom_ext ev (v.property.trans u.property.symm))

theorem levelValue (v : J) (hv : LevelPoint (P) d.map v) :
    ∃ a, fieldAt z τ m d v a = W ∧ valueAt z τ m d v a = 0 := by
  obtain ⟨q,hq,zero⟩ := hv
  let y := center z τ m d v
  let i := fieldAt z τ m d v
  let e := valueAt z τ m d v
  have on : y ∈ EndCharts64.planeU z.y := by
    refine ⟨spMap q (IsLocalRing.closedPoint Ω₀),trivial,?_⟩
    exact congrArg (fun g : sp Ω₀ ⟶ z.y.G.X => g (IsLocalRing.closedPoint Ω₀)) hq.symm
  have mem (a : R) : inc a ∈ i.range := by
    erw [← EndCharts64.planeRead z.y,← EndCharts64.atRead z.y y _ on]
    exact ⟨_,rfl⟩
  obtain ⟨k,hk⟩ := through i (atField_inj z.y y) inc mem
  have dom := Chart.dominant i (atField_inj z.y y)
  have eq : z.y.G.X.fromSpecStalk y = spMap k ≫ z.y.G.base.ι := by
    apply ext_of_isDominant_of_isSeparated z.y.G.π (R27Smooth62.ratUnique _ _) (spMap i)
    erw [R27Marks69.genericMap,← Category.assoc,Chart.specComp,hk]
    rfl
  have comp : spMap (e.comp k) ≫ z.y.G.base.ι = spMap q ≫ z.y.G.base.ι := by
    rw [← Chart.specComp,Category.assoc,← eq]
    exact (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (point z τ m d v)).trans hq
  have same : e.comp k = q := congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((cancel_mono z.y.G.base.ι).mp comp))
  exact ⟨k (f - (m.r:R)),DFunLike.congr_fun hk _,(DFunLike.congr_fun same _).trans zero⟩

theorem boundaryValue (poly : ∀ a : R, ∃ q : Polynomial ℚ⟮d.t⟯, aeval (inc f) q = inc a)
    (v : J) (hv : BoundaryPoint (P) d.map v) :
    ∃ a, fieldAt z τ m d v a = (W)⁻¹ ∧ valueAt z τ m d v a = 0 := by
  let y := center z τ m d v
  let i := fieldAt z τ m d v
  let x := v.val (IsLocalRing.closedPoint Ω₀)
  have out : outside d x := by
    unfold x
    rw [Subsingleton.elim (IsLocalRing.closedPoint Ω₀) (⊥ : PrimeSpectrum Ω₀)]
    exact ((boundaryIff d v).mp hv).2
  obtain ⟨a,ha⟩ := atInfinity z τ m d x out
  refine ⟨a,ha,?_⟩
  by_contra ne
  let val := (Scheme.stalkClosedPointTo (point z τ m d v)).hom
  have : IsLocalHom val := Scheme.isLocalHom_stalkClosedPointTo (point z τ m d v)
  obtain ⟨b,hb⟩ := ((@isUnit_map_iff _ _ _ _ _ _ _ val this a).mp (isUnit_iff_ne_zero.mpr ne)).exists_right_inv
  have inv : i b = W := by
    have e := congrArg i hb
    erw [map_mul i,map_one i,show i a = (W)⁻¹ from ha] at e
    exact (eq_inv_of_mul_eq_one_right e).trans (inv_inv _)
  have mf : inc f ∈ i.range := by
    refine ⟨b + m.r,?_⟩
    rw [map_add,inv,map_sub,map_natCast,map_natCast,sub_add_cancel]
  obtain ⟨j,hj⟩ := R27Marks69.outside z.y y out
  obtain ⟨q,hq⟩ := poly (MvPolynomial.X j)
  apply hj
  rw [← hq]
  clear hq
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
    exact mul_mem (baseRegular z τ m d x c.property) (pow_mem mf n)

theorem countMarks (poly : ∀ a : R, ∃ q : Polynomial ℚ⟮d.t⟯, aeval (inc f) q = inc a) :
    Connected.hits d + Connected.infinity d ≤ 2 := by
  let k := ℚ⟮d.t⟯
  have fmem (s : F) (mem : W ∈ IntermediateField.adjoin k {s}) :
      inc f ∈ IntermediateField.adjoin k {s} := by
    have e : inc f = W + (m.r : F) := by rw [map_sub,map_natCast,sub_add_cancel]
    rw [e]
    exact add_mem mem (IntermediateField.natCast_mem _ _)
  have hl : Subsingleton {v : J // LevelPoint (P) d.map v} := by
    refine ⟨fun a b => Subtype.ext (equalPoint z τ m d a.val b.val W
      (rationality k poly _ (fmem _ (mem_adjoin_simple_self _ _))) ?_ ?_)⟩
    · exact levelValue z τ m d _ a.property
    exact levelValue z τ m d _ b.property
  have hb : Subsingleton {v : J // BoundaryPoint (P) d.map v} := by
    have mem : W ∈ IntermediateField.adjoin k {(W)⁻¹} := by
      simpa using inv_mem (mem_adjoin_simple_self k ((W)⁻¹))
    exact ⟨fun a b => Subtype.ext (equalPoint z τ m d a.val b.val ((W)⁻¹)
      (rationality k poly _ (fmem _ mem))
      (boundaryValue z τ m d poly _ a.property) (boundaryValue z τ m d poly _ b.property))⟩
  have small (A : Type) [Subsingleton A] : Nat.card A ≤ 1 := by
    have inj : Function.Injective (fun _ : A => ()) := fun _ _ _ => Subsingleton.elim _ _
    simpa using Nat.card_le_card_of_injective _ inj
  exact Nat.add_le_add (small _) (small _)

end Points
section Final
open R27Plane65 (ceiling)
open R27Reached71 (Ray Leaf RigidOnly rigidFactor numerical)
open R27Maps70 (Factor)
open Seat54

/-- The obstruction is arithmetic only in this last step. A generic
coordinate equal to f would specialize to an affine section through
a good grid point, which cannot have nonnegative values on the grid. -/
theorem excludes (hd : 0 < f.totalDegree) (reg : R27Classification58.Regular f)
    (hf : ∀ a, 0 ≤ integerEvaluation f a)
    (order : ∃ i, FixedOrder (Meeting.A z τ m) i) (gp : GenericPair (Meeting.A z τ m))
    (rigid : RigidPole (Meeting.A z τ m)) (bound : Ray (Meeting.A z τ m)) : False := by
  let A := Meeting.A z τ m
  have neg := (fixedIffSmall A hd).mp order
  have low : Small A := fun j _ => ceiling A neg j
  have nc : ¬ Composed A := fun h => rankOneOfComposed A h gp
  have res := residualCase A hd (.inl rigid)
  obtain ⟨_,⟨p⟩⟩ := R27Transverse67.extractPair A hd reg res nc
  let h := numerical bound p
  have free := (realized p h).free low
  obtain ⟨d,full,_,_,_,units,_,_,_⟩ := ready z τ m p h free hd reg low rigid
  obtain ⟨v,_,_,co⟩ := coordinate z τ m d reg h free units full
  exact R27Tails67.noSection hf (R27Growth68.anchor (R27Adjoint69.leaves v f co))


/-- The mark count and the Raw equation refer to this same d. The
argument works independently of the arithmetic nonnegativity guard. -/
theorem leaf (hd : 0 < f.totalDegree) (reg : R27Classification58.Regular f)
    (order : ∃ i, FixedOrder (Meeting.A z τ m) i)
    (rigid : RigidPole (Meeting.A z τ m)) (bound : Ray (Meeting.A z τ m)) :
    Leaf (onMeeting z τ m (pencil target z)) := by
  let A := Meeting.A z τ m
  have low : Small A := fun j _ => ceiling A ((fixedIffSmall A hd).mp order) j
  intro p free
  let h := numerical bound p
  obtain ⟨d,full,_,_,_,units,hit,puncture,raw⟩ := ready z τ m p h free hd reg low rigid
  have poly := polynomiality z τ m d reg h units full
  exact ⟨d,marksOfBound d hit puncture (countMarks z τ m d poly),raw⟩

theorem factorAt (hd : 0 < f.totalDegree) (reg : R27Classification58.Regular f)
    (past : Chain origin (see (Meeting.A z τ m).G))
    (order : ∃ i, FixedOrder (Meeting.A z τ m) i)
    (rigid : RigidPole (Meeting.A z τ m)) :
    Factor (onMeeting z τ m (pencil target z)) := by
  have bound := ray z τ m past
  exact rigidFactor z τ m hd reg order rigid bound (leaf z τ m hd reg order rigid bound)

/-- The GenericPair guard supplies an actual pair for this universal
factorization, including when the cap and cost tests are retained. -/
theorem witnessed (hd : 0 < f.totalDegree) (reg : R27Classification58.Regular f)
    (past : Chain origin (see (Meeting.A z τ m).G))
    (order : ∃ i, FixedOrder (Meeting.A z τ m) i)
    (gp : GenericPair (Meeting.A z τ m)) (rigid : RigidPole (Meeting.A z τ m)) :
    Nonempty (R27Transverse67.Pair (Meeting.A z τ m)) ∧
    Factor (onMeeting z τ m (pencil target z)) := by
  let A := Meeting.A z τ m
  have nc : ¬Composed A := fun h => rankOneOfComposed A h gp
  have res := residualCase A hd (.inl rigid)
  exact ⟨(R27Transverse67.extractPair A hd reg res nc).2,factorAt z τ m hd reg past order rigid⟩

theorem rigid : RigidOnly := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  let M := R27Real66.meet z t hd
  refine ⟨M,fun order _ _ gp rp => ?_⟩
  exact (witnessed z t M hd (domainRegular f _ ns)
    (R27Refine69.Paths.oldTrace z.valid) order gp rp).2
end Final

end R27Rigid73
end
