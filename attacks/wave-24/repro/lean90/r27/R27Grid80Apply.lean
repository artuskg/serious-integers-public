import R27Grid80
import R27Grid80Freeze

namespace R27Grid80.Apply
open CategoryTheory AlgebraicGeometry NumberField
open OAI.NumberTheory.Vojta
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
set_option maxHeartbeats 1800000
noncomputable section

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
variable (D : X.IdealSheafData) (A : X.Modules) (M : CountingModel π) (ε : ℝ)

/-- Failure is exactly a grid, with no support or comparison input added. -/
theorem exactCriterion : Row27.TVOne ↔ Freeze.NoFailure := by
  constructor
  · intro v K _ _ X π _ _ _ D hd A ha hb M ε he
    refine ⟨supportProper D hd,?_⟩
    rintro ⟨Z,mono,legal,cofinal,rows⟩
    obtain ⟨T,c,p,s,est⟩ := v X π D hd A ha hb M ε he
    exact (rows_iff D A M ε (Z := Z) ⟨mono,legal,cofinal⟩).mp rows ⟨T,⟨c,p,s⟩,est⟩
  · intro h K _ _ X π _ _ _ D hd A ha hb M ε he
    have ok : Estimate D A M ε := by
      by_contra fail
      obtain ⟨Z,⟨mono,legal,cofinal⟩,rows⟩ := (failure_iff D A M ε hd).mp fail
      exact (h X π D hd A ha hb M ε he).2 ⟨Z,mono,legal,cofinal,rows⟩
    obtain ⟨T,⟨c,p,s⟩,est⟩ := ok
    exact ⟨T,c,p,s,est⟩

theorem conditionalSequence [IsIntegral X] [IsProper π] (hd : HasNormalCrossings D)
    (he : 0 < ε) (ch : Freeze.Change π (logCanonicalBundle π D)) (cb : Freeze.Change π A) :
    ¬ Estimate D A M ε ↔ ∃ Z, Exhausts D Z ∧ Escapes D A M ε Z := by
  rw [failure_iff D A M ε hd]
  constructor
  · rintro ⟨Z,hz,hr⟩
    exact ⟨Z,hz,escapeOfChange D A M ε he ch cb hr⟩
  · rintro ⟨Z,hz,hs⟩
    exact ⟨Z,hz,rowsOfEscape D A M ε hz.1 hs⟩

/-- The metric-first quantifiers suffice under exactly the two indicated comparisons. -/
theorem upgradeRival
    (change : ∀ {K : Type} [Field K] [NumberField K]
      (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
      (D : X.IdealSheafData), HasNormalCrossings D →
      ∀ A : X.Modules, IsLine A → Big π A →
      Freeze.Change π (logCanonicalBundle π D) ∧ Freeze.Change π A) :
    Row27.TVOne ↔ Freeze.Rival := by
  refine ⟨fun v => (Freeze.consumer v).2,?_⟩
  intro r K _ _ X π _ _ _ D hd A ha hb M ε he
  obtain ⟨ch,cb⟩ := change X π D hd A ha hb
  by_cases pairs : ∃ g E : AlgPt π → ℝ, Weil (logCanonicalBundle π D) g ∧ Weil A E
  · obtain ⟨g,E,hg,hE⟩ := pairs
    obtain ⟨T,c,p,s,C,hC⟩ := r X π D hd A ha hb M ε he g E hg hE
    refine ⟨T,c,p,s,?_⟩
    intro h B hh hB
    obtain ⟨b,hb'⟩ := Freeze.compareConsumer D A ε he ch cb h g B E hh hg hB hE
    refine ⟨C + b,fun x P hx hp => ?_⟩
    linarith only [hb' x,hC x P hx hp]
  · obtain ⟨T,⟨c,p,s⟩,est⟩ := emptyPairs D A M ε hd pairs
    exact ⟨T,c,p,s,est⟩

/-- The literal field at rank one, with both normalized terms kept on the
same descent. No invariance of counts under a field equivalence is needed. -/
theorem bottomTerms (x : AlgPt π) (P : FieldOfDefinition x) (hp : Module.finrank K P.F ≤ 1) :
    let F := (⊥ : IntermediateField K (AlgebraicClosure K))
    ∃ (_ : NumberField F) (d : Pt π F),
      spMap F.val.toRingHom ≫ d.val = x.val ∧
      normalizedLogDiscriminant P.F = normalizedLogDiscriminant F ∧
      count M D.support P.desc = count M D.support d := by
  have h := (rankOne P).mp hp
  cases P with
  | mk E num fin desc he hmin =>
    change E = ⊥ at h
    subst E
    exact ⟨num,desc,he,rfl,rfl⟩

/-- Failure forces infinitely many different supports on every dense open. -/
theorem infiniteOff [IsIntegral X] [IsSeparated π] (hd : HasNormalCrossings D)
    (fail : ¬ Estimate D A M ε) (T : Set X) (c : IsClosed T) (p : T ≠ Set.univ) :
    ((fun x : AlgPt π => supp x.val) '' RationalOff π T).Infinite :=
  fun hf => fail (finiteSupports D A M ε hd T c p hf)

theorem interpolate [IsIntegral X] {a b : ℝ} (lo : a ≤ ε) (hi : ε ≤ b)
    (left : Estimate D A M a) (right : Estimate D A M b) : Estimate D A M ε := by
  obtain ⟨U,⟨cu,pu,su⟩,hu⟩ := left
  obtain ⟨V,⟨cv,pv,_⟩,hv⟩ := right
  have proper : U ∪ V ≠ Set.univ := by
    intro e
    have h : genericPoint X ∈ U ∪ V := by rw [e]; trivial
    exact h.elim (genericAvoids cu pu) (genericAvoids cv pv)
  refine ⟨U ∪ V,⟨cu.union cv,proper,su.trans Set.subset_union_left⟩,?_⟩
  intro h B hh hB
  obtain ⟨C,hC⟩ := hu h B hh hB
  obtain ⟨E,hE⟩ := hv h B hh hB
  refine ⟨max C E,fun x P hx hp => ?_⟩
  rcases le_total 0 (B x) with pos | neg
  · exact (hC x P (fun z => hx (Or.inl z)) hp).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right lo pos)) (le_max_left _ _))
  · exact (hE x P (fun z => hx (Or.inr z)) hp).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonpos_right hi neg)) (le_max_right _ _))

/-- The remaining implication can be restricted to two countable families
of slopes and the case of infinitely many supports off every proper closed set. -/
def DenseTests : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π),
    (∀ T : Set X, IsClosed T → T ≠ Set.univ →
      ((fun x : AlgPt π => supp x.val) '' RationalOff π T).Infinite) →
    ∀ j : ℕ, 1 ≤ j → ∀ Z, Exhausts D Z →
      ¬ Rows D A M (1 / (j : ℝ)) Z ∧ ¬ Rows D A M j Z

theorem endpoint : Row27.TVOne ↔ DenseTests := by
  constructor
  · intro v K _ _ X π _ _ _ D hd A ha hb M _ j hj Z hz
    have ok (t : ℝ) (ht : 0 < t) : ¬ Rows D A M t Z := by
      obtain ⟨T,c,p,s,b⟩ := v X π D hd A ha hb M t ht
      exact fun r => (rows_iff D A M t hz).mp r ⟨T,⟨c,p,s⟩,b⟩
    have pos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from hj)
    exact ⟨ok _ (one_div_pos.mpr pos),ok _ pos⟩
  · intro tests K _ _ X π _ _ _ D hd A ha hb M ε he
    have est : Estimate D A M ε := by
      by_contra fail
      have dense := infiniteOff D A M ε hd fail
      obtain ⟨j,hj,b⟩ := largeIndex (max ε (1 / ε))
      have jpos : 0 < (j : ℝ) := by exact_mod_cast hj
      have lo : 1 / (j : ℝ) ≤ ε := by
        rw [div_le_iff₀ jpos,mul_comm]
        exact (div_le_iff₀ he).mp ((le_max_right _ _).trans b.le)
      have hi : ε ≤ j := (le_max_left _ _).trans b.le
      obtain ⟨Z,hz⟩ := exhaustion π D (supportProper D hd)
      obtain ⟨l,r⟩ := tests X π D hd A ha hb M dense j hj Z hz
      exact fail (interpolate D A M ε lo hi
        (Classical.byContradiction fun hn => l ((rows_iff D A M _ hz).mpr hn))
        (Classical.byContradiction fun hn => r ((rows_iff D A M _ hz).mpr hn)))
    obtain ⟨T,⟨c,p,s⟩,u⟩ := est
    exact ⟨T,c,p,s,u⟩

end
end R27Grid80.Apply

#check R27Grid80.Apply.exactCriterion
#print R27Grid80.Apply.exactCriterion
#print axioms R27Grid80.Apply.exactCriterion
#check R27Grid80.Apply.conditionalSequence
#print R27Grid80.Apply.conditionalSequence
#print axioms R27Grid80.Apply.conditionalSequence
#check R27Grid80.Apply.upgradeRival
#print R27Grid80.Apply.upgradeRival
#print axioms R27Grid80.Apply.upgradeRival
#check R27Grid80.Apply.bottomTerms
#print R27Grid80.Apply.bottomTerms
#print axioms R27Grid80.Apply.bottomTerms
#check R27Grid80.Apply.infiniteOff
#print R27Grid80.Apply.infiniteOff
#print axioms R27Grid80.Apply.infiniteOff
#check R27Grid80.Apply.interpolate
#print R27Grid80.Apply.interpolate
#print axioms R27Grid80.Apply.interpolate
#check R27Grid80.Apply.DenseTests
#print R27Grid80.Apply.DenseTests
#print axioms R27Grid80.Apply.DenseTests
#check R27Grid80.Apply.endpoint
#print R27Grid80.Apply.endpoint
#print axioms R27Grid80.Apply.endpoint
