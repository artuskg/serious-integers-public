import R27Height77Freeze

/-! Degree one and arithmetic covers on the selected signed sector.
The plane and sector guards are disjoint. Only geometry on a common
kind of resolved surface is reused between them. -/
noncomputable section
namespace R27Height77
open Row27 Filter R27Height77Freeze
open PolynomialValues.Arithmetic.Deduction.BinaryValues
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 9000

section Arithmetic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num R27Height77Freeze.baseNumber
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial

/-- Select the closed set first. At one common real threshold, each bad
presentation of any point would itself put that point in the family. -/
theorem oneOfCapture (cap : Capture) : TVOne := by
  intro K _ _ X π _ _ _ D nc A line big M ε pos
  obtain ⟨Z,cl,pr,sub,hZ⟩ := cap (K := K) X π D nc A line big M ε pos
  refine ⟨Z,cl,pr,sub,?_⟩
  intro h B wh wb
  let u (N : ℝ) (x : AlgPt π) := ∃ P : FieldOfDefinition x, Module.finrank K P.F ≤ 1 ∧
    Real.log N ≤ h x - (normalizedLogDiscriminant P.F + count M D.support P.desc + ε * B x)
  have tail : ∀ᶠ N : ℝ in atTop, ∀ x, u N x → supp x.val ∈ Z := by
    apply hZ h B wh wb u 1 0 one_pos
    exact Eventually.of_forall fun N x hx => by simpa only [one_mul,sub_zero] using hx
  obtain ⟨N,hN,gt⟩ := (tail.and (eventually_gt_atTop 1)).exists
  have strict (x : AlgPt π) (P : FieldOfDefinition x) (off : supp x.val ∉ Z)
      (rk : Module.finrank K P.F ≤ 1) :
      h x - (normalizedLogDiscriminant P.F + count M D.support P.desc + ε * B x) <
        Real.log N := lt_of_not_ge fun bad => off (hN x ⟨P,rk,bad⟩)
  refine ⟨Real.log N,?_⟩
  intro x P off rk
  exact (sub_lt_iff_lt_add'.mp (strict x P off rk)).le

theorem captureIff : Capture ↔ TVOne := ⟨oneOfCapture,capture_of_tv⟩

theorem specialize : TVSpec → TVOne := Row27.fixedTV

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ sp K} {D : X.IdealSheafData} {A : X.Modules} {M : CountingModel π}

/-- The correction retains its sign even when the height is negative. -/
theorem adjust {a b l x u v C : ℝ} (ab : a ≤ b) (lx : l ≤ x)
    (h : u ≤ v + a*x + C) : u ≤ v + b*x + (C - (b-a)*l) := by
  linarith only [h, mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr lx)]

theorem cofinal : Cofinal := by
  intro k _ _ Y p d L N δ _ small lower h ε pos
  obtain ⟨i,le⟩ := small ε pos
  obtain ⟨Z,cl,pr,sub,e⟩ := h i
  refine ⟨Z,cl,pr,sub,?_⟩
  intro H B wh wb
  obtain ⟨l,hl⟩ := lower B wb
  obtain ⟨C,hC⟩ := e H B wh wb
  exact ⟨C - (ε - δ i)*l,fun x P off rk => adjust le (hl x) (hC x P off rk)⟩

/-- Unlike the one-sided result, bracketing needs no lower bound. -/
theorem bracket [IsIntegral X] {a ε b : ℝ} (lo : a ≤ ε) (hi : ε ≤ b)
    (ha : Estimate π D A M a) (hb : Estimate π D A M b) : Estimate π D A M ε := by
  obtain ⟨U,cu,pu,su,hu⟩ := ha
  obtain ⟨V,cv,pv,_,hv⟩ := hb
  have proper : U ∪ V ≠ Set.univ := by
    intro eq
    have mem : genericPoint X ∈ U ∪ V := eq.symm ▸ Set.mem_univ _
    rcases mem with h|h
    · exact pu (Set.eq_univ_of_forall fun x => (genericPoint_specializes x).mem_closed cu h)
    exact pv (Set.eq_univ_of_forall fun x => (genericPoint_specializes x).mem_closed cv h)
  refine ⟨U ∪ V,cu.union cv,proper,fun _ hx => Or.inl (su hx),?_⟩
  intro h B wh wb
  obtain ⟨c,hc⟩ := hu h B wh wb
  obtain ⟨d,hd⟩ := hv h B wh wb
  refine ⟨max c d,?_⟩
  intro x P off rk
  rcases le_total 0 (B x) with sign|sign
  · exact (hc x P (fun h => off (.inl h)) rk).trans
      (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right lo sign) _) (le_max_left _ _))
  exact (hd x P (fun h => off (.inr h)) rk).trans
    (add_le_add (add_le_add_right (mul_le_mul_of_nonpos_right hi sign) _) (le_max_right _ _))

omit [NumberField K] in
/-- Minimality and cancellation on spectra force uniqueness over any base.
No existence or Setup premise is needed. -/
theorem unique (x : AlgPt π) (P Q : FieldOfDefinition x) : P = Q := by
  have he : P.F = Q.F := le_antisymm (P.minimal _ _ Q.extends_eq) (Q.minimal _ _ P.extends_eq)
  obtain ⟨E,_,_,g,hg,_⟩ := P
  obtain ⟨F,_,_,k,hk,_⟩ := Q
  change E = F at he
  subst F
  have h : g = k := Subtype.ext (Seat57.pointCancel E.val.toRingHom _ _ (hg.trans hk.symm))
  subst k
  rfl

def metric (m : Model π A) (c : StalkCoordinates A) (H : Hermitian π c)
    (x : AlgPt π) : ℝ :=
  if w : Nonempty (FieldOfDefinition x) then formula m c H (Classical.choice w).desc 1 else 0

omit [NumberField K] in
theorem metricEq (m : Model π A) (c : StalkCoordinates A) (H : Hermitian π c)
    (x : AlgPt π) (P : FieldOfDefinition x) :
    metric m c H x = formula m c H P.desc 1 := by
  have w : Nonempty (FieldOfDefinition x) := ⟨P⟩
  rw [metric,dite_eq_left w]
  exact congrArg (fun Q : FieldOfDefinition x => formula m c H Q.desc 1)
    (unique x (Classical.choice w) P)

omit [NumberField K] in
theorem metricWeil (m : Model π A) (c : StalkCoordinates A) (H : Hermitian π c) :
    Weil A (metric m c H) := by
  refine ⟨m,c,H,0,fun x P => ?_⟩
  rw [metricEq m c H x P,sub_self,abs_zero]

def up (y : Pt π (baseField K)) : AlgPt π :=
  ⟨spMap (baseField K).val.toRingHom ≫ y.val, by
    rw [Category.assoc,y.property]
    unfold spMap
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    rfl⟩

def presentation (y : Pt π (baseField K)) : FieldOfDefinition (up y) where
  F := baseField K
  num := baseNumber K
  finite := inferInstance
  desc := y
  extends_eq := rfl
  minimal := fun _ _ _ => bot_le

omit [NumberField K] in
theorem support (x : AlgPt π) (P : FieldOfDefinition x) : supp x.val = supp P.desc.val := by
  rw [← P.extends_eq]
  exact congrArg P.desc.val.base (Subsingleton.elim _ _)

omit [NumberField K] in
theorem rankOne (x : AlgPt π) (P : FieldOfDefinition x) :
    Module.finrank K P.F ≤ 1 ↔ P.F = baseField K := by
  let _ := P.finite
  exact ⟨fun le => IntermediateField.finrank_eq_one_iff.mp
    (Nat.le_antisymm le Module.finrank_pos),fun e => (IntermediateField.finrank_eq_one_iff.mpr e).le⟩

theorem disc (k : Type) [Field k] [NumberField k] :
    normalizedLogDiscriminant (baseField k) = normalizedLogDiscriminant k := by
  let e : baseField k ≃ₐ[ℚ] k := (IntermediateField.botEquiv k (AlgebraicClosure k)).toRingEquiv.toRatAlgEquiv
  unfold normalizedLogDiscriminant
  rw [discr_eq_discr_of_algEquiv _ e,e.toLinearEquiv.finrank_eq]

theorem testOfEstimate {ε : ℝ} (a : Estimate π D A M ε) : FormulaTest π D A M ε := by
  obtain ⟨Z,cl,pr,sub,h⟩ := a
  refine ⟨Z,cl,pr,sub,?_⟩
  intro m b H n c J
  obtain ⟨C,hC⟩ := h _ _ (metricWeil m b H) (metricWeil n c J)
  refine ⟨C,?_⟩
  intro y off
  let P := presentation y
  have q := hC (up y) P (by rw [support _ P]; exact off) ((rankOne _ P).mpr rfl)
  rw [metricEq m b H _ P,metricEq n c J _ P] at q
  rw [← disc K]
  exact q

theorem absorbErrors {h H B J v ε C a b : ℝ} (pos : 0 < ε)
    (lh : |h-H| ≤ a) (lb : |B-J| ≤ b) (eq : H ≤ v + ε * J + C) :
    h ≤ v + ε * B + (C + a + ε * b) := by
  linarith only [(abs_le.mp lh).2,mul_le_mul_of_nonneg_left (abs_le.mp lb).1 pos.le,eq]

theorem estimateOfTest {ε : ℝ} (pos : 0 < ε) (a : FormulaTest π D A M ε) :
    Estimate π D A M ε := by
  obtain ⟨Z,cl,pr,sub,t⟩ := a
  refine ⟨Z,cl,pr,sub,?_⟩
  rintro h B ⟨m,b,H,a,ha⟩ ⟨n,c,J,d,hd⟩
  obtain ⟨C,hC⟩ := t m b H n c J
  refine ⟨C+a+ε*d,?_⟩
  intro x P off rk
  apply absorbErrors pos (ha x P) (hd x P)
  rw [support x P] at off
  have e := (rankOne x P).mp rk
  obtain ⟨F,hn,hf,y,hy,minimal⟩ := P
  change F = baseField K at e
  subst F
  have q := hC y off
  rw [← disc K] at q
  exact q

theorem gridIff : Grid ↔ TVOne := by
  constructor
  · intro kgrid k _ _ Y p _ _ _ d nc L line big N ε pos
    obtain ⟨j,hj⟩ := exists_nat_gt (max ε (1 / ε))
    have hi := lt_of_le_of_lt (le_max_left _ _) hj
    have pj := pos.trans hi
    have lo : 1 / (j:ℝ) ≤ ε := by
      rw [div_le_iff₀ pj,mul_comm]
      exact ((div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) hj)).le
    obtain ⟨a,b⟩ := kgrid (k := k) Y p d nc L line big N j (by exact_mod_cast pj)
    exact bracket lo hi.le (estimateOfTest (by positivity) a) (estimateOfTest pj b)
  intro tv k _ _ Y p _ _ _ d nc L line big N j pj
  exact ⟨testOfEstimate (tv (K := k) Y p d nc L line big N (1 / (j : ℝ)) (by positivity)),
    testOfEstimate (tv (K := k) Y p d nc L line big N j (by positivity))⟩
end Arithmetic

section Geometry
open R27Terminal63 R27Canonical64 R27Smooth62 R27Real66
open R27Pencil59 R27Sector65 R27Sector66 R27Plane65 R27Adjoint69
open scoped Classical

theorem planes : R27Real66.Residual R27Tails67.tails67 := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd τ
  exact ⟨R27Reached71Freeze.lists cap f hf ns ng np nb nm cl gi cmp sm,
    R27Rigid73Apply.escape cap f hf ns ng np nb nm cl gi cmp sm⟩

theorem counts : Seat54.RemainingCounts :=
  Faces59.counts (R27Smooth62.planeAdapter R27Terminal63.target
    (planeT further (endGoal R27Tails67.tails67)) (finalPlanes _ planes))
    Germs60.doubleCusp Germs60.quadraticChange

theorem pencils : PencilArithmetic := Seat54.countArrow counts

/-- A small meeting cannot afford even one adjoint section. -/
theorem noAdjoint {f : BinaryPolynomial} (hd : 0 < f.totalDegree)
    (z : Reached (assemble further (endGoal R27Tails67.tails67) f hd))
    (τ : Trace z.y) (m : Meeting z τ) (small : ¬ (Meeting.A z τ m).big) :
    ¬ R27Growth68.AdjSection z.y := by
  intro sec
  let A := Meeting.A z τ m
  obtain ⟨c,_,box⟩ := R27Growth68.sectionBound z τ hd z.valid m sec
  let n := 2*A.adj.D*c+1
  have bound := (box n).2.2.trans (ceiling A small (c*(2*n)))
  have lt : 2*A.adj.D*c < n := Nat.lt_succ_self _
  have pos : 0 < n := Nat.succ_pos _
  nlinarith [Nat.mul_lt_mul_of_pos_right lt pos]

/-- The composed meeting pays both costs on the same trace. -/
theorem composedMeeting {f : BinaryPolynomial} (hd : 0 < f.totalDegree)
    (z : Reached (assemble further (endGoal R27Tails67.tails67) f hd))
    (τ : Trace z.y) (m : Meeting z τ) (reg : R27Classification58.Regular f)
    (small : ¬ (Meeting.A z τ m).big) (comp : Composed (Meeting.A z τ m)) :
    Ruled f ∨ Multiplicative f := by
  have ord (j l : ℕ) (p : CostPath hd z.y j l) : ordSize f.totalDegree ≤ j :=
    le_of_not_gt fun cheap => noAdjoint hd z τ m small (adjoint hd z.y j l p cheap)
  have log (j l : ℕ) (p : CostPath hd z.y j l) : logSize f.totalDegree ≤ l + 2 :=
    le_of_not_gt fun cheap =>
      rankOneOfComposed _ comp (pairTest z τ hd m j l p cheap)
  have sol := R27Reached71.composedSolve hd z τ reg ord log
  rcases (R27Maps70.criterion reg).mp sol with line|torus
  · exact .inl (.inl (R27Growth68.oneMark f reg (R27Adjoint69Marks.oneParam line)))
  exact .inr (R27Composed67.splitLaurent (R27Adjoint69Marks.twoParam torus))

/-- The transverse meeting uses the actual chain of modifications.
The output here is a coordinate, before any arithmetic exclusion. -/
theorem transverseMeeting {f : BinaryPolynomial} (hd : 0 < f.totalDegree)
    (z : Reached (assemble further (endGoal R27Tails67.tails67) f hd))
    (τ : Trace z.y) (m : Meeting z τ) (reg : R27Classification58.Regular f)
    (small : ¬ (Meeting.A z τ m).big) (nc : ¬ Composed (Meeting.A z τ m)) :
    ∃ v, Coordinate v f := by
  let A := Meeting.A z τ m
  have low : Small A := fun j _ => ceiling A small j
  have rigid := ((lowTest A reg hd).mp ((lowIff A).mpr small)).resolve_right nc
  have res := residualCase A hd (.inl rigid)
  obtain ⟨_,⟨p⟩⟩ := R27Transverse67.extractPair A hd reg res nc
  have bound := R27Rigid73.ray z τ m (R27Refine69.Paths.oldTrace z.valid)
  let h := R27Reached71.numerical bound p
  have free := (R27Intersection68.realized p h).free low
  obtain ⟨d,full,_,_,_,units,_,_,_⟩ := R27Rigid73.ready z τ m p h free hd reg low rigid
  obtain ⟨v,_,_,co⟩ := R27Rigid73.coordinate z τ m d reg h free units full
  exact ⟨v,co⟩

theorem dichotomy : Dichotomy := by
  intro f hd z τ m reg small
  by_cases c : Composed (Meeting.A z τ m)
  · exact composedMeeting hd z τ m reg small c
  exact .inl (.inr (transverseMeeting hd z τ m reg small c))

/-- No replacement of the distinguished level is asserted. Every admissible
later level is big for the same reached sector surface. -/
theorem sectorBig : SectorBig := by
  intro s t f hs hd hi hu ns arc z τ m
  have pos : 0 < f.totalDegree := lt_trans (by decide) hd
  by_contra small
  rcases dichotomy f pos z τ m (domainRegular f _ ns) small with ruled|mult
  · exact (R27Composed67.noCoordinate hs hd arc).2 ruled
  exact noVertical hs ns arc (multiplicativeSector hs arc mult).1

theorem construction : Seat58.Construction := by
  intro s t f hs hd hi hu ns arc
  let z := select (sectorT further (endGoal R27Tails67.tails67) s t f hs hd hi hu ns arc)
  have pos : 0 < f.totalDegree := lt_trans (by decide) hd
  let τ := Classical.choice (Trace.history pos z.valid)
  let m := meet z τ pos
  have big := sectorBig s t f hs hd hi hu ns arc τ m
  exact ⟨z.y.G.base,m.r,⟨(Meeting.A z τ m).fibre big⟩⟩

theorem covers : CoverArithmetic := Seat58.covers construction

/-- Uses descent directly. No appeal to either conjunct of the archive. -/
theorem impossible (c : CoverArithmetic) (tv : TVOne) : NoArc := by
  intro s t f hs hd hi hu ns arc
  exact no_section hs arc (sections_of_covers c tv s t f hs hd hi hu ns arc)

theorem frontier (c : CoverArithmetic) (tv : TVOne) (tails : Tails) : Frontier tails := by
  intro s t f hs hd hi hu ns arc
  exact (impossible c tv s t f hs hd hi hu ns arc).elim

theorem geometricInput (c : CoverArithmetic) (tv : TVOne) (tails : Tails) :
    R27Composed67.GeometricInput tails := by
  intro s t f hs hd hi hu ns arc
  exact (impossible c tv s t f hs hd hi hu ns arc).elim

theorem exceptional (c : CoverArithmetic) (tv : TVOne) :
    R27Exclude73Freeze.Exceptional := by
  intro s t f hs hd hi hu ns arc
  exact (impossible c tv s t f hs hd hi hu ns arc).elim

theorem sectors (c : CoverArithmetic) (tv : TVOne) : SectorResults :=
  ⟨impossible c tv,frontier c tv,geometricInput c tv,exceptional c tv⟩
end Geometry

theorem frozen : R27Height77Freeze.Target :=
  ⟨captureIff,specialize,pencils,sectors,construction,gridIff,cofinal,dichotomy,sectorBig⟩

end R27Height77
end
