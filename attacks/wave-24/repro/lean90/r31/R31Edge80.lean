import R31Edge80Freeze

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Edge80
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 hiding axis
open R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Faces66 (Bad)
open R31Repair67 (Sq)
open R31Centres67 (Split)
open R31Image68 R31Histories70 R31Children72 MvPolynomial
open R31Resolve71 (Matches Elsewhere)
open R31Newton67 (Lat axis mono down)
open R31Roots72 (View Transverse monZ form)
open R31Roots72.Apply (Expansion Failure)
open R31Installed76 (Call Derivative Restriction Remains Outstanding Visible Blocked
  Simultaneous Separates)
open scoped Classical

variable {K k : Type} [Field K] [Field k] {r d n : ℕ} {p : Fin d}
  {G : Fin r → Lat d} {B : Fin n → Lat d} {w : Fin n} {a : Fin r → K} {b : K}
  {c : Fin r → ℤ} {δ : ℕ} {S : Finset (Fin r)}

/-- Projected moments with zero extension outside the chosen columns. -/
def NullOn (p : Fin d) (G : Fin r → Lat d) (S : Finset (Fin r)) (z : Fin r → k) : Prop :=
  (∀ i, i ∉ S → z i = 0) ∧ ∀ l : Row p, ∑ i, (proj p G l i : k) * z i = 0

theorem relMoment (h : Rel p G c δ) (l : Fin d) :
    ∑ i, G i l * c i = (δ:ℤ) * axis p l := by
  have e := congrFun h.2 l
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
  simpa only [mul_comm (c _) _] using e

theorem relKernel (h : Rel p G c δ) (l : Row p) :
    ∑ i, (proj p G l i : k) * (c i : k) = 0 := by
  have e : ∑ i, proj p G l i * c i = 0 := by
    rcases l with _|⟨l,hl⟩
    · simpa [proj] using h.1
    change ∑ i, G i l * c i = 0
    rw [relMoment h,axis,Pi.single_eq_of_ne hl,mul_zero]
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero] using congrArg (Int.cast (R := k)) e

theorem onColumns {z : Fin r → k} (hz : ∀ i, i ∉ S → z i = 0) (x : Fin r → k) :
    ∑ i : ↥S, x i * z i = ∑ i, x i * z i := by
  rw [Finset.univ_eq_attach,Finset.sum_attach S (fun i => x i * z i)]
  exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hz i hi,mul_zero]

theorem minorSurvives [CharZero k] (τ : ↥S → Row p)
    (h : (block p G S τ).det ≠ 0) :
    IsUnit ((Int.castRingHom k).mapMatrix (block p G S τ)) := by
  rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.mpr h

theorem independentRows [CharZero k] (minor : Pivoted p G S)
    {z : Fin r → k} (hz : NullOn p G S z) : ∀ i, z i = 0 := by
  obtain ⟨τ,det⟩ := minor
  let A := (Int.castRingHom k).mapMatrix (block p G S τ)
  have e : A.mulVec (fun i : ↥S => z i) = 0 := by
    funext j
    change ∑ i : ↥S, (proj p G (τ j) i : k) * z i = 0
    rw [onColumns hz.1 (fun i => (proj p G (τ j) i : k))]
    exact hz.2 _
  have eq : (fun i : ↥S => z i) = 0 :=
    Matrix.mulVec_injective_of_isUnit (minorSurvives τ det) (e.trans A.mulVec_zero.symm)
  intro i
  by_cases hi : i ∈ S
  · exact congrFun eq ⟨i,hi⟩
  exact hz.1 i hi

/-- Conversely, extract an actual square minor over the integers from
rational independence by choosing a basis among the rows. -/
theorem pivotOfTrivial
    (triv : ∀ z : Fin r → ℚ, NullOn p G S z → ∀ i, z i = 0) : Pivoted p G S := by
  let A : Matrix (Row p) (↥S) ℚ := Matrix.of fun l i => (proj p G l i : ℚ)
  have cols : LinearIndependent ℚ A.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    let z : Fin r → ℚ := fun j => if h : j ∈ S then x ⟨j,h⟩ else 0
    have off : ∀ j, j ∉ S → z j = 0 := by intro j hj; simp [z,hj]
    have eq (j : ↥S) : z j = x j := by simp [z,j.property]
    have ker : NullOn p G S z := by
      refine ⟨off,fun l => ?_⟩
      rw [← onColumns off (fun j => (proj p G l j : ℚ))]
      simp only [eq]
      have e := congrFun hx l
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.col_apply] at e
      simpa only [A,Matrix.of_apply,mul_comm (x _) _] using e
    exact (eq i).symm.trans (triv z ker i)
  obtain ⟨U,sub,sp,li⟩ := exists_linearIndependent ℚ (Set.range A.row)
  let : Fintype U := ((Set.finite_range A.row).subset sub).fintype
  have rg : Set.range (Subtype.val : U → (↥S → ℚ)) = U := by
    ext u
    exact ⟨fun ⟨v,h⟩ => h ▸ v.property,fun h => ⟨⟨u,h⟩,rfl⟩⟩
  have card : Fintype.card (↥S) = Fintype.card U := by
    rw [← finrank_span_eq_card cols,← A.rank_eq_finrank_span_cols,
      A.rank_eq_finrank_span_row,← sp,← finrank_span_eq_card li,rg]
  let e := Fintype.equivOfCardEq card
  choose τ hτ using fun i : ↥S => sub (e i).property
  have eq : ((Int.castRingHom ℚ).mapMatrix (block p G S τ)).row =
      (Subtype.val : U → (↥S → ℚ)) ∘ e := by
    funext i
    exact hτ i
  have good : IsUnit ((Int.castRingHom ℚ).mapMatrix (block p G S τ)) := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit,eq]
    exact li.comp e e.injective
  rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero] at good
  exact ⟨τ,fun h => good (by rw [h,map_zero])⟩

/-- Nullity one with a supplied oriented integral generator. Primitivity
is unnecessary. The minor is constructed, not a second rational premise. -/
theorem ofRationalLine (rel : Rel p G c δ) (off : ∀ i, i ∉ S → c i = 0)
    (nz : ∃ i, c i ≠ 0)
    (gen : ∀ z : Fin r → ℚ, NullOn p G S z → ∃ u : ℚ, ∀ i, z i = u * c i) :
    Line p G S c δ := by
  obtain ⟨j,hj⟩ := nz
  refine ⟨rel,off,j,Classical.byContradiction fun h => hj (off j h),hj,pivotOfTrivial ?_⟩
  intro z hz i
  obtain ⟨u,hu⟩ := gen z ⟨fun t ht => hz.1 _ (fun h => ht (Finset.mem_erase.mp h).2),hz.2⟩
  have zero : u = 0 := (mul_eq_zero.mp ((hu j).symm.trans
    (hz.1 j (Finset.notMem_erase _ _)))).resolve_right (Int.cast_ne_zero.mpr hj)
  rw [hu,zero,zero_mul]

theorem proportional [CharZero k] (line : Line p G S c δ) {z : Fin r → k}
    (hz : NullOn p G S z) (nz : ∃ i, z i ≠ 0) :
    ∃ u : k, u ≠ 0 ∧ ∀ i, z i = u * (c i : k) := by
  obtain ⟨rel,off,j,_,hj,piv⟩ := line
  let u := z j / (c j : k)
  let v := fun i => z i - u * (c i : k)
  have hv : NullOn p G (S.erase j) v := by
    constructor
    · intro i hi
      by_cases h : i = j
      · subst i
        exact sub_eq_zero.mpr (div_mul_cancel₀ (z j) (Int.cast_ne_zero.mpr hj)).symm
      have e : i ∉ S := fun he => hi (Finset.mem_erase.mpr ⟨h,he⟩)
      simp [v,hz.1 i e,off i e]
    intro l
    simp only [v,mul_sub,Finset.sum_sub_distrib,mul_left_comm _ u,
      ← Finset.mul_sum,hz.2 l,relKernel (k := k) rel l,mul_zero,sub_zero]
  have e (i) : z i = u * (c i : k) := sub_eq_zero.mp (independentRows piv hv i)
  obtain ⟨i,hi⟩ := nz
  exact ⟨u,fun h => hi (by rw [e,h,zero_mul]),e⟩

theorem charOfMap [CharZero K] (φ : K →+* k) : CharZero k := by
  constructor
  intro i j h
  apply (Nat.cast_injective (R := K))
  apply φ.injective
  simpa only [map_natCast] using h

theorem kernelAt (V : View p G B w) {ρ : Small K d →+* k}
    (bad : FailsAt V a b ρ) (inc : liveSet (V.terms a ρ) ⊆ S) :
    NullOn p G S (V.terms a ρ) := by
  constructor
  · intro i hi
    by_contra hn
    exact hi (inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  rintro (_|⟨l,hl⟩)
  · simpa [proj] using bad.2.1
  exact bad.2.2 l (fun h => (hl h).elim)

/-- The zero locus of a monomial is read from its nonnegative exponent.
This is a statement in the actual residue field, including zero coordinates. -/
theorem monomialNZ (ρ : Small K d →+* k) {E : Lat d} (pos : 0 ≤ E) :
    ρ (monZ K E) ≠ 0 ↔ ∀ l : Fin d, ρ (X l) = 0 → E l = 0 := by
  rw [monZ,mono,map_prod,Finset.prod_ne_zero_iff]
  constructor
  · intro h l hl
    have t := h l (Finset.mem_univ _)
    rw [map_pow,hl] at t
    have nn : 0 ≤ E l := pos l
    by_contra ne
    exact t (zero_pow (show R31Newton67.down E l ≠ 0 by unfold R31Newton67.down; omega))
  intro h l _
  rw [map_pow]
  by_cases hl : ρ (X l) = 0
  · simp [R31Newton67.down,h l hl]
  exact pow_ne_zero _ hl

theorem exactSupport (V : View p G B w) (ha : ∀ i, a i ≠ 0)
    (ρ : Small K d →+* k) :
    liveSet (V.terms a ρ) = faceSet V (Finset.univ.filter fun l => ρ (X l) = 0) := by
  ext i
  have nz : ρ (C (a i)) ≠ 0 := (map_ne_zero (ρ.comp C)).mpr (ha i)
  simp only [liveSet,faceSet,Finset.mem_filter,Finset.mem_univ,true_and,View.terms,
    map_mul,mul_ne_zero_iff,monomialNZ ρ (V.face i)]
  exact and_iff_right nz

theorem shiftMoment (V : View p G B w) (rel : Rel p G c δ)
    {ρ : Small K d →+* k} {u : k} (eq : ∀ i, V.terms a ρ i = u * (c i : k)) :
    ∑ i, (G i p : k) * V.terms a ρ i = u * (δ:k) := by
  have e := relMoment rel p
  rw [axis,Pi.single_eq_same,mul_one] at e
  have h : (∑ i, (G i p : k) * (c i : k)) = (δ:k) := by
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast] using congrArg (Int.cast (R := k)) e
  simp only [eq,mul_left_comm _ u,← Finset.mul_sum,h]

theorem binForced [CharZero k] (V : View p G B w) (rel : Rel p G c δ)
    {ρ : Small K d →+* k} (bad : FailsAt V a b ρ) {u : k} (hu : u ≠ 0)
    (eq : ∀ i, V.terms a ρ i = u * (c i : k)) (hd : δ ≠ 0) :
    ρ (V.bin b) = 0 := by
  by_contra miss
  have h := bad.2.2 p (fun _ => miss)
  rw [shiftMoment V rel eq] at h
  exact mul_ne_zero hu (Nat.cast_ne_zero.mpr hd) h

def total (V : View p G B w) (c : Fin r → ℤ) : Lat d :=
  ∑ i, ((c i).toNat : ℤ) • V.N (G i - G V.lead)

theorem totalNN (V : View p G B w) (c : Fin r → ℤ) : 0 ≤ total V c :=
  Finset.sum_nonneg fun i _ => smul_nonneg (Int.natCast_nonneg _) (V.face i)

theorem difference (V : View p G B w) (rel : Rel p G c δ) :
    total V c = total V (-c) + (δ:ℤ) • V.N (axis p) := by
  have signedSum : ∑ i, c i • (G i - G V.lead) = (δ:ℤ) • axis p := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,rel.1,zero_smul,sub_zero,rel.2]
  rw [add_comm,← sub_eq_iff_eq_add]
  rw [total,total,← Finset.sum_sub_distrib]
  simp only [← sub_smul,Pi.neg_apply,Int.toNat_sub_toNat_neg]
  rw [← map_smul,← signedSum,map_sum]
  simp only [map_smul]

theorem sumMon (E : Fin r → Lat d) (nn : ∀ i, 0 ≤ E i) (T : Finset (Fin r)) :
    monZ K (∑ i ∈ T, E i) = ∏ i ∈ T, monZ K (E i) := by
  induction T using Finset.induction_on with
  | empty => simp [monZ,R31Newton67.mono_zero]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,
      R31Roots72.monPlusZ (nn i) (Finset.sum_nonneg fun j _ => nn j),ih]

def factors (V : View p G B w) (ρ : Small K d →+* k) (i : Fin r) :=
  ρ (monZ K (V.N (G i - G V.lead)))

theorem totalEval (V : View p G B w) (c : Fin r → ℤ) (ρ : Small K d →+* k) :
    weight c (factors V ρ) = ρ (monZ K (total V c)) := by
  unfold total
  rw [sumMon _ (fun i => smul_nonneg (Int.natCast_nonneg _) (V.face i)),map_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [R31Roots72.monZScale (V.face i),map_pow]; rfl

/-- Clear both sides in the nonnegative cone. In the second orientation
the binomial supplies a product equal to one. No inverse is evaluated. -/
theorem binProduct (V : View p G B w) (rel : Rel p G c δ)
    (ρ : Small K d →+* k) (edge : δ ≠ 0 → ρ (V.bin b) = 0) :
    weight c (factors V ρ) = weight (-c) (factors V ρ) * (-ρ (C b))^δ := by
  rw [totalEval,totalEval]
  have e := difference V rel
  by_cases zero : δ = 0
  · rw [zero,Int.natCast_zero,zero_smul,add_zero] at e
    rw [e,zero,pow_zero,mul_one]
  have hb := edge zero
  by_cases h : 0 ≤ V.N (axis p)
  · rw [View.bin,ite_eq_left h,map_add] at hb
    rw [e,R31Roots72.monPlusZ (totalNN V (-c)) (smul_nonneg (Int.natCast_nonneg δ) h),
      R31Roots72.monZScale h,map_mul,map_pow,eq_neg_of_add_eq_zero_left hb]
  have hn := V.sign.resolve_left h
  rw [View.bin,ite_eq_right h,map_add,map_one,map_mul] at hb
  have unit : ρ (monZ K (V.N (-axis p))) * -ρ (C b) = 1 := by
    rw [mul_neg,mul_comm,← eq_neg_of_add_eq_zero_left hb]
  have rev : total V (-c) = total V c + (δ:ℤ) • V.N (-axis p) := by
    rw [e,map_neg,smul_neg]; abel
  rw [rev,R31Roots72.monPlusZ (totalNN V c) (smul_nonneg (Int.natCast_nonneg δ) hn),
    R31Roots72.monZScale hn,map_mul,map_pow,mul_assoc,← mul_pow,unit,one_pow,mul_one]

theorem bySign (c : Fin r → ℤ) (x : Fin r → K) :
    weight c x = ∏ i ∈ Finset.univ.filter (fun i => 0 < c i), x i ^ (c i).toNat := by
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro i hi hn
  have le : c i ≤ 0 := le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
  rw [Int.toNat_of_nonpos le,pow_zero]

theorem literalBalance (a : Fin r → K) (b : K) (c : Fin r → ℤ) (δ : ℕ) :
    Balance a b c δ ↔
    (∏ i ∈ Finset.univ.filter (fun i => 0 < c i), (c i : K) ^ (c i).toNat) *
      (∏ i ∈ Finset.univ.filter (fun i => c i < 0), a i ^ (-c i).toNat) =
    (-b)^δ * (∏ i ∈ Finset.univ.filter (fun i => c i < 0), (c i : K) ^ (-c i).toNat) *
      (∏ i ∈ Finset.univ.filter (fun i => 0 < c i), a i ^ (c i).toNat) := by
  simp only [Balance,bySign,Pi.neg_apply,neg_pos]

theorem equalMass (h : ∑ i, c i = 0) :
    (∑ i, (c i).toNat) = ∑ i, ((-c) i).toNat := by
  apply Int.ofNat_inj.mp
  apply sub_eq_zero.mp
  simp only [Nat.cast_sum,← Finset.sum_sub_distrib,Pi.neg_apply,Int.toNat_sub_toNat_neg,h]

theorem mapWeight (φ : K →+* k) (c : Fin r → ℤ) (x : Fin r → K) :
    φ (weight c x) = weight c (fun i => φ (x i)) := by
  simp only [weight,map_prod,map_pow]

theorem mulWeight (c : Fin r → ℤ) (x y : Fin r → k) :
    weight c (fun i => x i * y i) = weight c x * weight c y := by
  simp only [weight,mul_pow,Finset.prod_mul_distrib]

theorem evalWeight (V : View p G B w) (a : Fin r → K) (ρ : Small K d →+* k)
    (c : Fin r → ℤ) :
    weight c (V.terms a ρ) = (ρ.comp C) (weight c a) * weight c (factors V ρ) := by
  rw [mapWeight,← mulWeight]
  exact congrArg (weight c) (funext fun _ => map_mul ρ _ _)

/-- Valid even in a kernel of dimension greater than one. Keep the
evaluated vector itself in the products until proportionality is proved. -/
theorem evaluated (V : View p G B w) (a : Fin r → K) (b : K)
    (ρ : Small K d →+* k) (rel : Rel p G c δ) (edge : δ ≠ 0 → ρ (V.bin b) = 0) :
    weight c (V.terms a ρ) * (ρ.comp C) (weight (-c) a) =
      (-(ρ.comp C) b)^δ * weight (-c) (V.terms a ρ) * (ρ.comp C) (weight c a) := by
  rw [evalWeight,evalWeight,binProduct V rel ρ edge,RingHom.comp_apply]
  simp only [RingHom.comp_apply]
  ac_rfl

theorem scaling (u : k) (x : Fin r → k) (c : Fin r → ℤ) :
    weight c (fun i => u * x i) = u ^ (∑ i, (c i).toNat) * weight c x := by
  rw [mulWeight c (fun _ => u) x]
  exact congrArg (· * weight c x) (Finset.prod_pow_eq_pow_sum _ _ _)

/-- A represented relation, even without a nullity bound. -/
theorem represented [CharZero K] (V : View p G B w) (rel : Rel p G c δ)
    {ρ : Small K d →+* k} (bad : FailsAt V a b ρ) {u : k} (hu : u ≠ 0)
    (eq : ∀ i, V.terms a ρ i = u * (c i : k)) : Balance a b c δ := by
  let φ : K →+* k := ρ.comp C
  let : CharZero k := charOfMap φ
  have e := evaluated V a b ρ rel (binForced V rel bad hu eq)
  rw [funext eq,scaling,scaling,equalMass rel.1] at e
  unfold Balance
  apply φ.injective
  rw [map_mul,map_mul,map_mul,map_pow,map_neg,mapWeight φ c (fun i => (c i : K)),
    mapWeight φ (-c) (fun i => (c i : K))]
  simp only [map_intCast]
  apply mul_left_cancel₀ (pow_ne_zero (∑ i, ((-c) i).toNat) hu)
  rw [← mul_assoc]
  refine e.trans ?_
  change (-φ b)^δ * (_ * _) * φ (weight c a) = _
  ac_rfl

theorem lineAt [CharZero K] (V : View p G B w) {ρ : Small K d →+* k}
    (bad : FailsAt V a b ρ) (inc : liveSet (V.terms a ρ) ⊆ S) (line : Line p G S c δ) :
    (∃ u : k, u ≠ 0 ∧ ∀ i, V.terms a ρ i = u * (c i : k)) ∧ Balance a b c δ := by
  let : CharZero k := charOfMap (ρ.comp C)
  obtain ⟨u,hu,eq⟩ := proportional line (kernelAt V bad inc) ⟨V.lead,bad.1⟩
  exact ⟨⟨u,hu,eq⟩,represented V line.1 bad hu eq⟩

theorem relation : Freeze.RelationClaim := by
  intro K k fld ch fld' r d n p G B w V a b ρ c δ _ _ bad line
  exact lineAt V bad (Finset.Subset.refl _) line

theorem unsafeAt [CharZero K] (V : View p G B w) {ρ : Small K d →+* k}
    (bad : FailsAt V a b ρ) (inc : liveSet (V.terms a ρ) ⊆ S) : ¬ Safe p G a b S := by
  let : CharZero k := charOfMap (ρ.comp C)
  rintro (piv|⟨c,δ,line,ne⟩)
  · exact bad.1 (independentRows piv (kernelAt V bad inc) V.lead)
  exact ne (lineAt V bad inc line).2

theorem screened [CharZero K] (ha : ∀ i, a i ≠ 0) (h : Screen p G a b) :
    Transverse p G a b := by
  rcases h with sep|h
  · exact R31Installed76.transverse sep a ha b
  intro n B w V
  by_contra miss
  obtain ⟨k,fld,ρ,bad⟩ := (R31Roots72.Apply.failure_iff V a ha b).mpr miss
  rcases h with all|localSafe
  · exact unsafeAt V bad (Finset.subset_univ _) all
  apply unsafeAt V bad (Finset.Subset.refl _)
  rw [exactSupport V ha]
  exact localSafe V _

theorem comparison : Freeze.Comparison := by
  intro K fld ch d r p G a b _ ha
  exact ⟨Or.inl,screened ha⟩

theorem strictGain :
    Transverse 0 Freeze.pairG Freeze.plusA 1 ∧ ¬ Separates 0 Freeze.pairG :=
  ⟨screened (by intro i; fin_cases i <;> norm_num [Freeze.plusA]) Freeze.legal.2.1,
    Freeze.legal.2.2⟩

/-- Every integer common divisor of the coordinates is a unit up to sign. -/
def Primitive (c : Fin r → ℤ) : Prop :=
  ∀ m : ℕ, 0 < m → (∀ i, (m:ℤ) ∣ c i) → m = 1

def rational (c : Fin r → ℤ) : Fin r → ℚ := fun i => c i

theorem clearDenominators {z : Fin r → ℚ} (hz : NullOn p G S z)
    {j : Fin r} (hj : z j ≠ 0) : ∃ c : Fin r → ℤ, NullOn p G S (rational c) ∧ c j ≠ 0 := by
  let D := ∏ i, (z i).den
  have hD : (D:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ => (z i).den_ne_zero)
  have dv (i) : (z i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun i => (z i).den) (Finset.mem_univ i)
  choose t ht using dv
  let c := fun i => (z i).num * (t i : ℤ)
  have eq (i) : rational c i = (D:ℚ) * z i := by
    rw [ht i,Nat.cast_mul,rational]
    simp only [c,Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num]
    ring
  refine ⟨c,⟨fun i hi => by rw [eq,hz.1 i hi,mul_zero],?_⟩,?_⟩
  · intro l
    simp only [eq,mul_left_comm _ (D:ℚ),← Finset.mul_sum,hz.2 l,mul_zero]
  intro h
  apply mul_ne_zero hD hj
  rw [← eq,rational,h,Int.cast_zero]

theorem primitiveVector {c : Fin r → ℤ} (hc : NullOn p G S (rational c))
    {j : Fin r} (hj : c j ≠ 0) :
    ∃ v : Fin r → ℤ, NullOn p G S (rational v) ∧ v j ≠ 0 ∧ Primitive v := by
  let P := fun n : ℕ => ∃ u : Fin r → ℤ, NullOn p G S (rational u) ∧
    u j ≠ 0 ∧ (u j).natAbs = n
  have ex : ∃ n, P n := ⟨_,c,hc,hj,rfl⟩
  obtain ⟨v,hv,nz,least⟩ := Nat.find_spec ex
  refine ⟨v,hv,nz,?_⟩
  intro m hm dv
  choose t ht using dv
  have mn : (m:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have eq (i) : rational v i = (m:ℚ) * rational t i := by
    simp only [rational,ht,Int.cast_mul,Int.cast_natCast]
  have ker : NullOn p G S (rational t) := by
    constructor
    · intro i hi
      exact (mul_eq_zero.mp ((eq i).symm.trans (hv.1 i hi))).resolve_left mn
    intro l
    have e := hv.2 l
    simp only [eq,mul_left_comm _ (m:ℚ),← Finset.mul_sum] at e
    exact (mul_eq_zero.mp e).resolve_left mn
  have hj' : t j ≠ 0 := fun h => nz (by rw [ht,h,mul_zero])
  have le := Nat.find_min' ex (m := (t j).natAbs) ⟨t,ker,hj',rfl⟩
  rw [← least,ht,Int.natAbs_mul,Int.natAbs_natCast] at le
  have l : m ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul]; exact le)
    (Int.natAbs_pos.mpr hj')
  omega

theorem oriented {c : Fin r → ℤ} (ker : NullOn p G S (rational c))
    {j : Fin r} (nz : c j ≠ 0) (prim : Primitive c) :
    ∃ u δ, Rel p G u δ ∧ (∀ i, i ∉ S → u i = 0) ∧ u j ≠ 0 ∧ Primitive u := by
  have off (i) (hi : i ∉ S) : c i = 0 := Int.cast_eq_zero.mp (ker.1 i hi)
  have row (l : Row p) : ∑ i, proj p G l i * c i = 0 := by
    apply (Int.cast_eq_zero (α := ℚ)).mp
    simp only [Int.cast_sum,Int.cast_mul]
    exact ker.2 l
  have mass : ∑ i, c i = 0 := by simpa [proj] using row none
  let u := ∑ i, c i • G i
  have eq : u = u p • axis p := by
    funext l
    by_cases h : l = p
    · simp [h,axis]
    rw [Pi.smul_apply,axis,Pi.single_eq_of_ne h,smul_zero]
    change (∑ i, c i • G i) l = 0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm (c _) _]
    exact row (some ⟨l,h⟩)
  by_cases pos : 0 ≤ u p
  · exact ⟨c,(u p).toNat,⟨mass,by rw [Int.toNat_of_nonneg pos]; exact eq⟩,off,nz,prim⟩
  refine ⟨-c,(-u p).toNat,⟨by simp [mass],?_⟩,fun i hi => by simp [off i hi],
    neg_ne_zero.mpr nz,fun m hm h => prim m hm (fun i => Int.dvd_neg.mp (h i))⟩
  simp only [Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,
    Int.toNat_of_nonneg (show 0 ≤ -u p by omega)]
  exact congrArg Neg.neg eq

theorem primitiveRelation (sing : ¬ Pivoted p G S) :
    ∃ c δ, Rel p G c δ ∧ (∀ i, i ∉ S → c i = 0) ∧
      (∃ i, c i ≠ 0) ∧ Primitive c := by
  have ex : ¬ ∀ z : Fin r → ℚ, NullOn p G S z → ∀ i, z i = 0 :=
    fun h => sing (pivotOfTrivial h)
  push Not at ex
  obtain ⟨z,ker,i,hi⟩ := ex
  obtain ⟨c,hc,nz⟩ := clearDenominators ker hi
  obtain ⟨u,hu,ne,prim⟩ := primitiveVector hc nz
  obtain ⟨v,t,hv,off,hn,hp⟩ := oriented hu ne prim
  exact ⟨v,t,hv,off,⟨i,hn⟩,hp⟩

def Circuit (p : Fin d) (G : Fin r → Lat d) (T : Finset (Fin r)) : Prop :=
  ¬ Pivoted p G T ∧ ∀ j ∈ T, Pivoted p G (T.erase j)

def Higher (p : Fin d) (G : Fin r → Lat d) (S : Finset (Fin r)) : Prop :=
  ∃ v w : Fin r → ℚ, NullOn p G S v ∧ NullOn p G S w ∧ LinearIndependent ℚ ![v,w]

/-- Two independent directions can never have circuit support as their
joint ambient set. Killing one coordinate leaves a nonzero relation. -/
theorem higherNoCircuit (h : Higher p G S) : ¬ Circuit p G S := by
  obtain ⟨v,w,hv,hw,ind⟩ := h
  obtain ⟨ne,apart⟩ := linearIndependent_fin2.mp ind
  change w ≠ 0 at ne
  change ∀ u : ℚ, u • w ≠ v at apart
  obtain ⟨j,hj⟩ : ∃ i, w i ≠ 0 := by
    by_contra! fail
    exact ne (funext fail)
  intro cir
  let u := v j / w j
  let t := fun i => v i - u * w i
  have ker : NullOn p G (S.erase j) t := by
    constructor
    · intro i hi
      by_cases e : i = j
      · subst i
        exact sub_eq_zero.mpr (div_mul_cancel₀ (v j) hj).symm
      have ho : i ∉ S := fun he => hi (Finset.mem_erase.mpr ⟨e,he⟩)
      simp [t,hv.1 i ho,hw.1 i ho]
    intro l
    simp only [t,mul_sub,Finset.sum_sub_distrib,mul_left_comm _ u,
      ← Finset.mul_sum,hv.2 l,hw.2 l,mul_zero,sub_zero]
  have piv := cir.2 j (Classical.byContradiction fun e => hj (hw.1 j e))
  exact apart u (funext fun i => (sub_eq_zero.mp (independentRows piv ker i)).symm)

theorem higherNoRepresentation [CharZero k] {z : Fin r → k} (h : Higher p G (liveSet z))
    (cir : Circuit p G (liveSet (rational c))) {u : k} (hu : u ≠ 0) :
    ¬ ∀ i, z i = u * (c i : k) := by
  intro eq
  have same : liveSet z = liveSet (rational c) := by
    ext i
    simp [liveSet,rational,eq,hu]
  rw [same] at h
  exact higherNoCircuit h cir

theorem lineOrHigher (rel : Rel p G c δ) (off : ∀ i, i ∉ S → c i = 0)
    (nz : ∃ i, c i ≠ 0) : Line p G S c δ ∨ Higher p G S := by
  by_cases gen : ∀ z : Fin r → ℚ, NullOn p G S z → ∃ u : ℚ, ∀ i, z i = u * c i
  · exact .inl (ofRationalLine rel off nz gen)
  push Not at gen
  obtain ⟨v,hv,h⟩ := gen
  obtain ⟨i,hi⟩ := nz
  refine .inr ⟨v,rational c,hv,⟨fun j hj => by simp [rational,off j hj],relKernel rel⟩,
    linearIndependent_fin2.mpr ⟨?_,?_⟩⟩
  · intro e
    exact (Int.cast_ne_zero (α := ℚ)).mpr hi (congrFun e i)
  intro u e
  obtain ⟨l,hl⟩ := h u
  exact hl (congrFun e.symm l)

theorem lineCircuit [CharZero k] {z : Fin r → k} (nz : ∃ i, z i ≠ 0)
    (ker : NullOn p G (liveSet z) z) (line : Line p G (liveSet z) c δ) :
    Circuit p G (liveSet z) := by
  obtain ⟨u,_,eq⟩ := proportional line ker nz
  constructor
  · obtain ⟨i,hi⟩ := nz
    exact fun h => hi (independentRows h ker i)
  intro j hj
  have ne : c j ≠ 0 := by
    intro zero
    exact (Finset.mem_filter.mp hj).2 (by rw [eq,zero,Int.cast_zero,mul_zero])
  apply pivotOfTrivial
  intro v hv i
  by_cases h : ∃ i, v i ≠ 0
  · have full : NullOn p G (liveSet z) v :=
      ⟨fun l hl => hv.1 l fun t => hl (Finset.mem_erase.mp t).2,hv.2⟩
    obtain ⟨t,ht,e⟩ := proportional line full h
    exact (mul_ne_zero ht (Int.cast_ne_zero.mpr ne)
      ((e j).symm.trans (hv.1 j (Finset.notMem_erase _ _)))).elim
  exact Classical.byContradiction fun hi => h ⟨i,hi⟩

/-- The exact alternatives use the actual surviving set. In the second
case even a genuine circuit of the full configuration cannot be substituted
for the residue vector. -/
def Alternative (p : Fin d) (G : Fin r → Lat d) (a : Fin r → K) (b : K)
    (z : Fin r → k) : Prop :=
  let S := liveSet z
  (Circuit p G S ∧ ∃ c δ, Primitive c ∧ Line p G S c δ ∧
    (∃ u : k, u ≠ 0 ∧ ∀ i, z i = u * (c i : k)) ∧ Balance a b c δ) ∨
  (Higher p G S ∧ ¬ Circuit p G S ∧
    ∀ c : Fin r → ℤ, Circuit p G (liveSet (rational c)) →
      ∀ u : k, u ≠ 0 → ¬ ∀ i, z i = u * (c i : k))

theorem dichotomy [CharZero K] (V : View p G B w) {ρ : Small K d →+* k}
    (bad : FailsAt V a b ρ) : Alternative p G a b (V.terms a ρ) := by
  let : CharZero k := charOfMap (ρ.comp C)
  have ker := kernelAt V bad (Finset.Subset.refl _)
  obtain ⟨c,δ,rel,off,nz,prim⟩ := primitiveRelation (p := p) (G := G)
    (S := liveSet (V.terms a ρ)) (fun piv => bad.1 (independentRows piv ker V.lead))
  rcases lineOrHigher rel off nz with line|high
  · exact .inl ⟨lineCircuit ⟨_,bad.1⟩ ker line,c,δ,prim,line,
      lineAt V bad (Finset.Subset.refl _) line⟩
  exact .inr ⟨high,higherNoCircuit high,fun _ cir _ hu => higherNoRepresentation high cir hu⟩

end R31Edge80
end
