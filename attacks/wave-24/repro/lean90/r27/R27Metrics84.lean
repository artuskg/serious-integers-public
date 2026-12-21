import R27Metrics84Freeze

/-! Local cancellation and transfer, with no geometric or arithmetic
claim about the existence of the input data. -/
noncomputable section
namespace R27Metrics84
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta R27Metrics84Freeze
open R27Height77Freeze (baseField FormulaTest)
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] R27Height77Freeze.baseNumber
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000

/-- The multiplicative valuation exponent has the opposite sign
to the additive order used with logAbsoluteNorm. -/
theorem normalized : Normalization := by
  intro E fe ne a ha
  refine ⟨?_, fun v => congrArg Real.log (InfinitePlace.norm_embedding_eq v a),
    principal a ha⟩
  intro w
  rw [cf, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((w.valuation E).ne_zero_iff.mpr ha)]
  unfold orderAt logAbsoluteNorm
  push_cast
  rw [Real.log_zpow]
  ring

theorem unitShifts (E : Type) [Field E] [NumberField E] :
    cf (1 : E) = 0 ∧ ci (1 : E) = 0 := by
  constructor <;> funext w
  · simp [cf]
  · simp [ci]

theorem panelBound (P : Panel) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |Real.log (P.first x / P.second x)| ≤ C := by
  let f (x : P.space) := |Real.log (P.first x / P.second x)|
  have cont : Continuous f :=
    ((P.c₁.div P.c₂ (fun x => (P.p₂ x).ne')).log
      (fun x => (div_pos (P.p₁ x) (P.p₂ x)).ne')).abs
  by_cases h : (Set.univ : Set P.space).Nonempty
  · obtain ⟨x,_,hx⟩ := P.compact.exists_isMaxOn h cont.continuousOn
    exact ⟨f x, abs_nonneg _, fun y => hx (Set.mem_univ y)⟩
  exact ⟨0,le_rfl,fun y => (h ⟨y,Set.mem_univ y⟩).elim⟩

section Bundles
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
  {D : X.IdealSheafData} {L : X.Modules}

omit [NumberField K] in
theorem compactScales {b : StalkCoordinates L} (H J : Hermitian π b)
    (h : Covered D H J) : ∃ B, ScaleBound D H J B := by
  have atPlace (v : InfinitePlace (baseField K)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Point π, supportPoint π y ∉ D.support →
        |Real.log (H.scale (atInf π y v) / J.scale (atInf π y v))| ≤ C := by
    obtain ⟨n,P,covers⟩ := h v
    choose c hc hb using fun i : Fin n => panelBound (P i)
    refine ⟨∑ i, c i, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
    intro y off
    obtain ⟨i,x,hx⟩ := covers y off
    rw [hx]
    exact (hb i x).trans (Finset.single_le_sum (f := c) (fun j _ => hc j) (Finset.mem_univ i))
  choose B hp hb using atPlace
  exact ⟨B,hp,fun y off v => hb v y off⟩

theorem formulaParts (T : Triple π L) (y : Point π) :
    height T y = total (u T y) (ell T y) := rfl

/-- Since the two finite expressions are literally the same, there is no
distribution of a finsum across subtraction and no support hypothesis. -/
theorem sameFrame (m : Model π L) (b : StalkCoordinates L) (H J : Hermitian π b)
    (B : InfinitePlace (baseField K) → ℝ) (h : ScaleBound D H J B) :
    Close D (⟨m,b,H⟩ : Triple π L) ⟨m,b,J⟩ (cost 0 B) := by
  intro y off
  let T : Triple π L := ⟨m,b,H⟩
  let R : Triple π L := ⟨m,b,J⟩
  have loc (v : InfinitePlace (baseField K)) :
      |ell T y v - ell R y v - ci (1 : baseField K) v| ≤ B v := by
    have bound := h.2 y off v
    rw [Real.log_div (H.pos _).ne' (J.pos _).ne'] at bound
    simpa only [ell, T, R, (unitShifts (baseField K)).2, Pi.zero_apply,
      sub_zero, map_one, norm_one, mul_one] using bound
  have weight := weighted _ _ _ _ loc
  rw [(unitShifts (baseField K)).2, show arch (0 : InfinitePlace (baseField K) → ℝ) = 0
    by simp [arch], sub_zero] at weight
  let z := ∑ᶠ w, u T y w
  let r : ℝ := Module.finrank ℚ (baseField K)
  change |(z - arch (ell T y)) / r - (z - arch (ell R y)) / r| ≤ cost 0 B
  have hr : 0 ≤ r := Nat.cast_nonneg _
  rw [← sub_div, abs_div, abs_of_nonneg hr,
    show z - arch (ell T y) - (z - arch (ell R y)) = -(arch (ell T y) - arch (ell R y)) by ring,
    abs_neg]
  simpa [cost, r] using div_le_div_of_nonneg_right weight hr

theorem compareLocal (T R : Triple π L) (C : ℝ) (h : Local D T R C) : Close D T R C := by
  cases h with
  | places T R a b env pointwise =>
    intro y off
    rw [formulaParts, formulaParts]
    exact scalarConsumer _ _ _ _ a b env (pointwise y off)
  | same m b H J B scales => exact sameFrame m b H J B scales

theorem fromCover (m : Model π L) (b : StalkCoordinates L) (H J : Hermitian π b)
    (h : Covered D H J) :
    ∃ C, Local D (⟨m,b,H⟩ : Triple π L) ⟨m,b,J⟩ C ∧
      Close D (⟨m,b,H⟩ : Triple π L) ⟨m,b,J⟩ C := by
  obtain ⟨B,hB⟩ := compactScales _ _ h
  exact ⟨cost 0 B, Local.same m b H J B hB, sameFrame m b H J B hB⟩
end Bundles

section Estimates
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ sp K} {D : X.IdealSheafData} {A : X.Modules} (M : CountingModel π) (ε : ℝ)

theorem signedExcess (T R : Pair π D A) (c d : ℝ)
    (hc : Local D T.1 R.1 c) (hd : Local D T.2 R.2 d)
    (y : Point π) (off : supportPoint π y ∉ D.support) :
    |excess π D A M ε T y - excess π D A M ε R y| ≤ c + |ε| * d := by
  have eq : excess π D A M ε T y - excess π D A M ε R y =
      (height T.1 y - height R.1 y) - ε * (height T.2 y - height R.2 y) := by
    unfold excess
    ring
  rw [eq]
  refine (abs_sub _ _).trans (add_le_add (compareLocal _ _ _ hc y off) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (compareLocal _ _ _ hd y off) (abs_nonneg _)

theorem onSameSet (T R : Pair π D A) (c d : ℝ)
    (hc : Local D T.1 R.1 c) (hd : Local D T.2 R.2 d)
    (Z : Set X) (sub : (D.support : Set X) ⊆ Z) (C : ℝ) (h : BoundAt π D A M ε Z R C) :
    BoundAt π D A M ε Z T (C + c + |ε| * d) := by
  intro y off
  have step := (abs_le.mp (signedExcess M ε T R c d hc hd y (fun hy => off (sub hy)))).2
  unfold excess at step
  linarith only [step,h y off]

/-- Strict real inequality is preserved by a sufficiently large positive natural cut. -/
theorem shift (T R : Pair π D A) (C : ℝ)
    (h : ∀ y : Point π, supportPoint π y ∉ D.support →
      excess π D A M ε T y - excess π D A M ε R y ≤ C) (k : Cut) :
    ∃ j : Cut, high π D A M ε T j ⊆ high π D A M ε R k := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((k.val : ℝ) + C)
  refine ⟨⟨n+1,Nat.succ_pos _⟩, ?_⟩
  rintro x ⟨y,hy,off,large⟩
  refine ⟨y,hy,off,?_⟩
  change ((n+1 : ℕ) : ℝ) < excess π D A M ε T y at large
  rw [Nat.cast_add,Nat.cast_one] at large
  linarith only [large,hn,h y off]

theorem rowLe (T R : Pair π D A) (C : ℝ)
    (h : ∀ y : Point π, supportPoint π y ∉ D.support →
      excess π D A M ε T y - excess π D A M ε R y ≤ C) :
    row π D A M ε T ⊆ row π D A M ε R := by
  refine Set.subset_iInter fun k => ?_
  obtain ⟨j,sub⟩ := shift M ε T R C h k
  exact (Set.iInter_subset (fun i => closure (high π D A M ε T i)) j).trans (closure_mono sub)

theorem rowOfLocal (T R : Pair π D A) (c d : ℝ)
    (hc : Local D T.1 R.1 c) (hd : Local D T.2 R.2 d) :
    row π D A M ε T = row π D A M ε R := by
  have step := signedExcess M ε T R c d hc hd
  apply Set.Subset.antisymm
  · exact rowLe M ε T R (c + |ε| * d) fun y off => (abs_le.mp (step y off)).2
  refine rowLe M ε R T (c + |ε| * d) fun y off => ?_
  have a := step y off
  rw [abs_sub_comm] at a
  exact (abs_le.mp a).2

theorem rows (R : Pair π D A) (fam : Family π D A R) (T U : Pair π D A) :
    row π D A M ε T = row π D A M ε U := by
  have eq (V : Pair π D A) : row π D A M ε V = row π D A M ε R := by
    obtain ⟨c,hc⟩ := fam.1 V.1
    obtain ⟨d,hd⟩ := fam.2 V.2
    exact rowOfLocal M ε V R c d hc hd
  exact (eq T).trans (eq U).symm

theorem fixedSet (R : Pair π D A) (fam : Family π D A R) (Z : Set X)
    (sub : (D.support : Set X) ⊆ Z) :
    AllAt π D A M ε Z ↔ ∃ C, BoundAt π D A M ε Z R C := by
  constructor
  · intro all
    exact all R.1.m R.1.b R.1.H R.2.m R.2.b R.2.H
  rintro ⟨C,h⟩ m b H n a J
  let T : Pair π D A := (⟨m,b,H⟩, ⟨n,a,J⟩)
  obtain ⟨c,hc⟩ := fam.1 T.1
  obtain ⟨d,hd⟩ := fam.2 T.2
  exact ⟨C + c + |ε| * d, onSameSet M ε T R c d hc hd Z sub C h⟩

theorem equivalence (R : Pair π D A) (fam : Family π D A R) :
    FormulaTest π D A M ε ↔ OneTest π D A M ε R := by
  constructor
  · rintro ⟨Z,cl,pr,sub,h⟩
    exact ⟨Z,⟨cl,pr,sub⟩,(fixedSet M ε R fam Z sub).mp h⟩
  rintro ⟨Z,⟨cl,pr,sub⟩,h⟩
  exact ⟨Z,cl,pr,sub,(fixedSet M ε R fam Z sub).mpr h⟩

theorem emptyCase (h : ¬ Nonempty (Pair π D A)) :
    FormulaTest π D A M ε ↔ ∃ Z : Set X, GoodSet D Z := by
  constructor
  · rintro ⟨Z,cl,pr,sub,_⟩
    exact ⟨Z,cl,pr,sub⟩
  rintro ⟨Z,cl,pr,sub⟩
  refine ⟨Z,cl,pr,sub,?_⟩
  intro m b H n a J
  exact (h ⟨(⟨m,b,H⟩,⟨n,a,J⟩)⟩).elim

theorem comparison : Result π D A M ε where
  compact := compactScales
  compare := compareLocal
  signed := signedExcess M ε
  transfer := onSameSet M ε
  sameRow := rows M ε
  closedRow := fun _ => isClosed_iInter (fun _ => isClosed_closure)
  fixed := fixedSet M ε
  exactTest := equivalence M ε
  empty := emptyCase M ε
end Estimates

theorem frozen : Target := by
  refine ⟨normalized,scalarConsumer,?_⟩
  intro k fk nk Y p sm pr iy d hd L hl hb N ε
  exact comparison N ε

end R27Metrics84
end
