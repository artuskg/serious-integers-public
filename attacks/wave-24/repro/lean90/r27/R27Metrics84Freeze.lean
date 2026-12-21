import R27Height77Apply

/-! Placewise comparison for the degree-one test. All witness proofs and the
consumer live here. The comparison across arbitrary models remains an input. -/
noncomputable section
namespace R27Metrics84Freeze
open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta R27Height77Freeze
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] R27Height77Freeze.baseNumber
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000

section Scalars
variable {F : Type} [Field F] [NumberField F]

def cf (a : F) (w : Primes F) : ℝ :=
  -Real.log (FinitePlace.equivHeightOneSpectrum.symm w a)

def ci (a : F) (v : InfinitePlace F) : ℝ := Real.log ‖v.embedding a‖

def arch (l : InfinitePlace F → ℝ) : ℝ := ∑ v, (v.mult : ℝ) * l v

def total (u : Primes F → ℝ) (l : InfinitePlace F → ℝ) : ℝ :=
  ((∑ᶠ w, u w) - arch l) / (Module.finrank ℚ F : ℝ)

def cost (A : Primes F → ℝ) (B : InfinitePlace F → ℝ) : ℝ :=
  ((∑ᶠ w, A w) + arch B) / (Module.finrank ℚ F : ℝ)

def Envelope (A : Primes F → ℝ) (B : InfinitePlace F → ℝ) : Prop :=
  Function.HasFiniteSupport A ∧ (∀ w, 0 ≤ A w) ∧ ∀ v, 0 ≤ B v

def MatchAt (u u' : Primes F → ℝ) (l l' : InfinitePlace F → ℝ)
    (A : Primes F → ℝ) (B : InfinitePlace F → ℝ) : Prop :=
  Function.HasFiniteSupport u ∧ Function.HasFiniteSupport u' ∧
    ∃ a : F, a ≠ 0 ∧ (∀ w, |u w - u' w - cf a w| ≤ A w) ∧
      ∀ v, |l v - l' v - ci a v| ≤ B v

def Scalar : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] (u u' : Primes E → ℝ)
    (l l' : InfinitePlace E → ℝ) (A : Primes E → ℝ) (B : InfinitePlace E → ℝ),
    Envelope A B → MatchAt u u' l l' A B → |total u l - total u' l'| ≤ cost A B

/-- Additive order in the convention v(uniformizer) = exp(-1). -/
def orderAt (a : F) (ha : a ≠ 0) (w : Primes F) : ℤ :=
  -(WithZero.unzero ((w.valuation F).ne_zero_iff.mpr ha)).toAdd

def Normalization : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] (a : E) (ha : a ≠ 0),
    (∀ w : Primes E, cf a w = logAbsoluteNorm w * (orderAt a ha w : ℝ)) ∧
    (∀ v : InfinitePlace E, ci a v = Real.log (v a)) ∧
    Function.HasFiniteSupport (cf a) ∧ (∑ᶠ w, cf a w) = arch (ci a)

/-- Proved here so the rational control exercises the actual field identity. -/
theorem principal (a : F) (ha : a ≠ 0) :
    Function.HasFiniteSupport (cf a) ∧ (∑ᶠ w, cf a w) = arch (ci a) := by
  have hfin := (FinitePlace.hasFiniteMulSupport ha).fun_comp_of_injective
    (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective
  constructor
  · apply Set.Finite.subset hfin
    intro w hw he
    change FinitePlace.equivHeightOneSpectrum.symm w a = 1 at he
    exact hw (by simp [cf, he])
  have pos (w : FinitePlace F) : 0 < w a := w.val.pos_iff.mpr ha
  have nz (v : InfinitePlace F) : v a ≠ 0 := (v.val.pos_iff.mpr ha).ne'
  have hn : (∏ v : InfinitePlace F, v a ^ v.mult) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (nz v)
  have hp : (∏ᶠ w : FinitePlace F, w a) ≠ 0 := by
    intro h
    have := NumberField.prod_abs_eq_one ha
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have h := congrArg Real.log (NumberField.prod_abs_eq_one ha)
  rw [Real.log_mul hn hp, Real.log_prod (f := fun v : InfinitePlace F => v a ^ v.mult)
      (fun v _ => pow_ne_zero _ (nz v)),
      Real.log_finprod pos, Real.log_one] at h
  simp only [Real.log_pow] at h
  unfold cf arch ci
  rw [finsum_neg_distrib, finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w : FinitePlace F => Real.log (w a))]
  simp only [InfinitePlace.norm_embedding_eq]
  exact (eq_neg_of_add_eq_zero_left h).symm

theorem weighted (l l' d B : InfinitePlace F → ℝ)
    (h : ∀ v, |l v - l' v - d v| ≤ B v) :
    |arch l - arch l' - arch d| ≤ arch B := by
  unfold arch
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h v) (Nat.cast_nonneg _)

/-- No cancellation hypothesis is supplied by the caller. -/
theorem scalarConsumer : Scalar := by
  intro E fe ne u u' l l' A B env mat
  obtain ⟨hu, hu', a, ha, h, k⟩ := mat
  obtain ⟨hc, eq⟩ := principal a ha
  have hf : Function.HasFiniteSupport (fun w => u w - u' w - cf a w) :=
    (hu.fun_sub hu').fun_sub hc
  have h₁ : |(∑ᶠ w, u w) - (∑ᶠ w, u' w) - ∑ᶠ w, cf a w| ≤ ∑ᶠ w, A w := by
    rw [← finsum_sub_distrib hu hu', ← finsum_sub_distrib (hu.fun_sub hu') hc]
    refine abs_le.mpr ⟨?_, finsum_le_finsum hf env.1 (fun w => (abs_le.mp (h w)).2)⟩
    rw [← finsum_neg_distrib]
    exact finsum_le_finsum env.1.fun_neg hf (fun w => (abs_le.mp (h w)).1)
  rw [eq] at h₁
  have h₂ := weighted l l' (ci a) B k
  unfold total cost
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (Module.finrank ℚ E) : (0:ℝ) ≤ _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [show (∑ᶠ w, u w) - arch l - ((∑ᶠ w, u' w) - arch l') =
    ((∑ᶠ w, u w) - (∑ᶠ w, u' w) - arch (ci a)) - (arch l - arch l' - arch (ci a)) by ring]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

theorem constantArch (F : Type) [Field F] [NumberField F] (t : ℝ) :
    arch (fun _ : InfinitePlace F => t) = (Module.finrank ℚ F : ℝ) * t := by
  unfold arch
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem zeroError (u u' : Primes F → ℝ) (l l' : InfinitePlace F → ℝ)
    (h : MatchAt u u' l l' 0 0) : total u l = total u' l' := by
  have h0 : Envelope (0 : Primes F → ℝ) 0 :=
    ⟨Function.hasFiniteSupport_fun_zero, fun _ => le_rfl, fun _ => le_rfl⟩
  have e := scalarConsumer u u' l l' 0 0 h0 h
  simpa [cost, arch, sub_eq_zero] using e
end Scalars

/-- The local parameters carry their own topologies. Each space may be empty. -/
structure Panel where
  space : TopCat.{0}
  compact : IsCompact (Set.univ : Set space)
  first : space → ℝ
  second : space → ℝ
  c₁ : Continuous first
  c₂ : Continuous second
  p₁ : ∀ x, 0 < first x
  p₂ : ∀ x, 0 < second x

abbrev Cut := {k : ℕ // 0 < k}

section Literal
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  (π : X ⟶ sp K) (D : X.IdealSheafData) (A : X.Modules) (M : CountingModel π)

structure Triple (L : X.Modules) where
  m : Model π L
  b : StalkCoordinates L
  H : Hermitian π b

abbrev Pair := Triple π (logCanonicalBundle π D) × Triple π A
abbrev Point := Pt π (baseField K)
abbrev supportPoint (y : Point π) : X := supp y.val
abbrev atInf (y : Point π) (v : InfinitePlace (baseField K)) : sp ℂ ⟶ X :=
  spMap v.embedding ≫ y.val

section Bundles
variable {π} {L : X.Modules}

def u (T : Triple π L) (y : Point π) (w : Primes (baseField K)) : ℝ :=
  logAbsoluteNorm w * (ord T.m T.b y w 1 : ℝ)

def ell (T : Triple π L) (y : Point π) (v : InfinitePlace (baseField K)) : ℝ :=
  Real.log (T.H.scale (atInf π y v) * ‖v.embedding 1‖)

def height (T : Triple π L) (y : Point π) : ℝ := formula T.m T.b T.H y 1

def ScaleBound {b : StalkCoordinates L} (H J : Hermitian π b)
    (B : InfinitePlace (baseField K) → ℝ) : Prop :=
  (∀ v, 0 ≤ B v) ∧ ∀ y : Point π, supportPoint π y ∉ D.support →
    ∀ v, |Real.log (H.scale (atInf π y v) / J.scale (atInf π y v))| ≤ B v

def Covered {b : StalkCoordinates L} (H J : Hermitian π b) : Prop :=
  ∀ v : InfinitePlace (baseField K), ∃ n : ℕ, ∃ P : Fin n → Panel,
    ∀ y : Point π, supportPoint π y ∉ D.support → ∃ i, ∃ x : (P i).space,
      H.scale (atInf π y v) / J.scale (atInf π y v) = (P i).first x / (P i).second x

/-- Common envelopes precede y. MatchAt chooses a single scalar inside y.
The same-frame constructor cancels the identical finite term as written. -/
inductive Local : Triple π L → Triple π L → ℝ → Prop where
  | places (T R : Triple π L) (a : Primes (baseField K) → ℝ)
      (b : InfinitePlace (baseField K) → ℝ) (env : Envelope a b)
      (pointwise : ∀ y : Point π, supportPoint π y ∉ D.support →
        MatchAt (u T y) (u R y) (ell T y) (ell R y) a b) :
      Local T R (cost a b)
  | same (m : Model π L) (b : StalkCoordinates L) (H J : Hermitian π b)
      (B : InfinitePlace (baseField K) → ℝ) (scales : ScaleBound D H J B) :
      Local ⟨m,b,H⟩ ⟨m,b,J⟩ (cost 0 B)

def Close (T R : Triple π L) (C : ℝ) : Prop :=
  ∀ y : Point π, supportPoint π y ∉ D.support → |height T y - height R y| ≤ C
end Bundles

def Family (R : Pair π D A) : Prop :=
  (∀ T, ∃ C, Local D T R.1 C) ∧ (∀ U, ∃ C, Local D U R.2 C)

def excess (ε : ℝ) (T : Pair π D A) (y : Point π) : ℝ :=
  height T.1 y - normalizedLogDiscriminant K - count M D.support y - ε * height T.2 y

def high (ε : ℝ) (T : Pair π D A) (k : Cut) : Set X :=
  {x | ∃ y : Point π, supportPoint π y = x ∧ supportPoint π y ∉ D.support ∧
    (k.val : ℝ) < excess π D A M ε T y}

def row (ε : ℝ) (T : Pair π D A) : Set X :=
  ⋂ k : Cut, closure (high π D A M ε T k)

def GoodSet (Z : Set X) : Prop :=
  IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z

def BoundAt (ε : ℝ) (Z : Set X) (T : Pair π D A) (C : ℝ) : Prop :=
  ∀ y : Point π, supportPoint π y ∉ Z →
    height T.1 y ≤ normalizedLogDiscriminant K + count M D.support y + ε * height T.2 y + C

def OneTest (ε : ℝ) (R : Pair π D A) : Prop :=
  ∃ Z : Set X, GoodSet D Z ∧ ∃ C, BoundAt π D A M ε Z R C

/-- The pointwise-in-Z rival keeps all six original binders and allows
the constant to depend on all six. -/
def AllAt (ε : ℝ) (Z : Set X) : Prop :=
  ∀ (m : Model π (logCanonicalBundle π D)) (b : StalkCoordinates (logCanonicalBundle π D))
    (H : Hermitian π b) (n : Model π A) (c : StalkCoordinates A) (J : Hermitian π c),
    ∃ C, BoundAt π D A M ε Z (⟨m,b,H⟩,⟨n,c,J⟩) C

structure Result (ε : ℝ) : Prop where
  compact : ∀ {L : X.Modules} {b : StalkCoordinates L} (H J : Hermitian π b),
    Covered D H J → ∃ B, ScaleBound D H J B
  compare : ∀ {L : X.Modules} (T R : Triple π L) (C : ℝ),
    Local D T R C → Close D T R C
  signed : ∀ (T R : Pair π D A) (c d : ℝ), Local D T.1 R.1 c → Local D T.2 R.2 d →
    ∀ y : Point π, supportPoint π y ∉ D.support →
      |excess π D A M ε T y - excess π D A M ε R y| ≤ c + |ε| * d
  transfer : ∀ (T R : Pair π D A) (c d : ℝ), Local D T.1 R.1 c → Local D T.2 R.2 d →
    ∀ (Z : Set X), (D.support : Set X) ⊆ Z → ∀ C, BoundAt π D A M ε Z R C →
      BoundAt π D A M ε Z T (C + c + |ε| * d)
  sameRow : ∀ (R : Pair π D A), Family π D A R →
    ∀ T U : Pair π D A, row π D A M ε T = row π D A M ε U
  closedRow : ∀ T : Pair π D A, IsClosed (row π D A M ε T)
  fixed : ∀ (R : Pair π D A), Family π D A R → ∀ Z : Set X, (D.support : Set X) ⊆ Z →
    (AllAt π D A M ε Z ↔ ∃ C, BoundAt π D A M ε Z R C)
  exactTest : ∀ (R : Pair π D A), Family π D A R →
    (FormulaTest π D A M ε ↔ OneTest π D A M ε R)
  empty : ¬ Nonempty (Pair π D A) → (FormulaTest π D A M ε ↔ ∃ Z : Set X, GoodSet D Z)

def ReferenceBounds (R : Pair π D A) : Prop :=
  ∀ j : ℕ, 0 < j → OneTest π D A M (1 / (j : ℝ)) R ∧ OneTest π D A M j R

def ReducedAt : Prop :=
  (¬ Nonempty (Pair π D A) ∧ ∃ Z : Set X, GoodSet D Z) ∨
  ∃ R : Pair π D A, Family π D A R ∧ ReferenceBounds π D A M R

end Literal

def Target : Prop :=
  Normalization ∧ Scalar ∧
  ∀ {k : Type} [Field k] [NumberField k]
    (Y : Scheme.{0}) (p : Y ⟶ sp k) [Smooth p] [IsProper p] [IsIntegral Y]
    (d : Y.IdealSheafData) (_ : HasNormalCrossings d)
    (L : Y.Modules) (_ : IsLine L) (_ : Big p L)
    (N : CountingModel p) (ε : ℝ), Result p d L N ε

def Reduced : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    (Y : Scheme.{0}) (p : Y ⟶ sp k) [Smooth p] [IsProper p] [IsIntegral Y]
    (d : Y.IdealSheafData) (_ : HasNormalCrossings d)
    (L : Y.Modules) (_ : IsLine L) (_ : Big p L)
    (N : CountingModel p), ReducedAt p d L N

def Geometry : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    (Y : Scheme.{0}) (p : Y ⟶ sp k) [Smooth p] [IsProper p] [IsIntegral Y]
    (d : Y.IdealSheafData) (_ : HasNormalCrossings d)
    (L : Y.Modules) (_ : IsLine L) (_ : Big p L)
    (_ : CountingModel p), Nonempty (Pair p d L) → ∃ R, Family p d L R

theorem toGrid (w : Target) (g : Reduced) : Grid := by
  intro k fk nk Y p sm pr iy d hd L hl hb N j hj
  have low := w.2.2 Y p d hd L hl hb N (1 / (j : ℝ))
  have large := w.2.2 Y p d hd L hl hb N j
  rcases g Y p d hd L hl hb N with ⟨hn,z⟩ | ⟨R,loc,tests⟩
  · exact ⟨(low.empty hn).mpr z, (large.empty hn).mpr z⟩
  exact ((low.exactTest R loc).and (large.exactTest R loc)).mpr (tests j hj)

/-- Exact cost of this route versus the original two FormulaTests. -/
theorem rival (w : Target) : Reduced ↔ Geometry ∧ Grid := by
  constructor
  · intro g
    refine ⟨?_, toGrid w g⟩
    intro k fk nk Y p sm pr iy d hd L hl hb N h
    rcases g Y p d hd L hl hb N with ⟨hn,_⟩ | ⟨R,loc,_⟩
    · exact (hn h).elim
    exact ⟨R,loc⟩
  rintro ⟨geo,g⟩ k fk nk Y p sm pr iy d hd L hl hb N
  have res := w.2.2 Y p d hd L hl hb N
  by_cases h : Nonempty (Pair p d L)
  · obtain ⟨R,loc⟩ := geo Y p d hd L hl hb N h
    refine Or.inr ⟨R,loc,?_⟩
    intro j hj
    exact (((res _).exactTest R loc).and ((res _).exactTest R loc)).mp (g Y p d hd L hl hb N j hj)
  exact Or.inl ⟨h, ((res ((1 : ℕ) : ℝ)).empty h).mp (g Y p d hd L hl hb N 1 one_pos).2⟩

theorem toTV (w : Target) (g : Reduced) : Row27.TVOne :=
  R27Height77.gridIff.mp (toGrid w g)

theorem consumer (w : Target) (g : Reduced) : PolynomialValues.Statement :=
  R27Height77Apply.direct (toTV w g)

namespace Controls

theorem two :
    (∑ᶠ w, cf (2 : ℚ) w) = Real.log 2 ∧ arch (ci (2 : ℚ)) = Real.log 2 ∧
    0 < Real.log 2 ∧ (∑ᶠ w, cf (2 : ℚ) w) + arch (ci (2 : ℚ)) ≠ 0 ∧
    MatchAt (cf (2 : ℚ)) 0 (ci (2 : ℚ)) 0 0 0 ∧
    total (cf (2 : ℚ)) (ci (2 : ℚ)) = total (0 : Primes ℚ → ℝ) 0 := by
  obtain ⟨hf,h⟩ := principal (2 : ℚ) (by norm_num)
  have hh : ci (2 : ℚ) = fun _ => Real.log 2 := by
    funext v
    simp [ci]
  have a : arch (ci (2 : ℚ)) = Real.log 2 := by
    rw [hh, constantArch, Module.finrank_self]
    simp
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have m : MatchAt (cf (2 : ℚ)) 0 (ci (2 : ℚ)) 0 0 0 :=
    ⟨hf, Function.hasFiniteSupport_fun_zero, 2, by norm_num, by simp, by simp⟩
  exact ⟨h.trans a, a, pos, by rw [h,a]; linarith, m, zeroError _ _ _ _ m⟩

theorem splitShifts :
    (∀ v, ci (1 : ℚ) v = 0) ∧
    total (cf (2 : ℚ)) (ci (1 : ℚ)) = Real.log 2 ∧
    ¬ |total (cf (2 : ℚ)) (ci (1 : ℚ)) - total (0 : Primes ℚ → ℝ) 0| ≤ cost 0
      (0 : InfinitePlace ℚ → ℝ) := by
  have h : ci (1 : ℚ) = 0 := by ext v; simp [ci]
  have e : total (cf (2 : ℚ)) (ci (1 : ℚ)) = Real.log 2 := by
    simp [total, two.1, h, arch]
  refine ⟨by simp [h], e, ?_⟩
  rw [e]
  simpa [total, arch, cost, abs_of_pos two.2.2.1] using two.2.2.1

/-- A scalar place table, with one complex column and a nonzero finite term. -/
def table (r m : ℝ) : ℝ := (8 - m * 3) / r

theorem complexColumn :
    table 2 2 = 1 ∧ table 2 1 = 5/2 ∧ table 1 2 = 2 ∧
    table 2 2 ≠ table 2 1 ∧ table 2 2 ≠ table 1 2 := by
  norm_num [table]

def spike (n : ℕ) (_ : Unit) : ℝ := n

theorem movingEnvelope :
    (∀ n : ℕ, Function.HasFiniteSupport (spike n) ∧
      (∀ w, 0 ≤ spike n w ∧ |spike n w| ≤ spike n w) ∧ (∑ᶠ w, spike n w) = n) ∧
    ¬ (∃ A : Unit → ℝ, ∀ n w, |spike n w| ≤ A w) ∧
    ¬ (∃ C : ℝ, ∀ n, |∑ᶠ w, spike n w| ≤ C) := by
  have e (n : ℕ) : (∑ᶠ w, spike n w) = n := by simp [spike, finsum_eq_sum_of_fintype]
  refine ⟨fun n => ⟨Set.toFinite _, by simp [spike], e n⟩,?_,?_⟩
  · rintro ⟨A,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (A ())
    exact hn.not_ge (by simpa [spike] using h n ())
  rintro ⟨C,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact hn.not_ge (by simpa [e n] using h n)

theorem negativeSlope :
    let ε : ℝ := -2
    |(1 : ℝ) - 0| ≤ 1 ∧ |(3 : ℝ) - 0| ≤ 3 ∧
    (1 - ε * 3) - (0 - ε * 0) = 1 + |ε| * 3 ∧
    ¬ (1 - ε * 3) - (0 - ε * 0) ≤ 1 + ε * 3 := by
  norm_num

theorem twoEnds :
    (∀ j : ℕ, 0 < j → ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → -x ≤ (1 / (j : ℝ)) * (-x) + C) ∧
    (∀ b : ℝ, ∃ x : ℝ, 0 ≤ x ∧ -x < b) ∧
    ¬ (∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → -x ≤ 2 * (-x) + C) := by
  refine ⟨?_, ?_, R27Height77Freeze.negativeHeight.2.2.2.2⟩
  · intro j hj
    refine ⟨0, fun x hx => ?_⟩
    rw [add_zero]
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from hj)
    exact R27Height77Freeze.negativeHeight.2.2.2.1 _ (by positivity)
      (one_div_le_one_div_of_le zero_lt_one hj' |>.trans_eq (by norm_num)) x hx
  intro b
  obtain ⟨x,h⟩ := exists_gt (max 0 (-b))
  exact ⟨x, (le_max_left _ _).trans h.le, by linarith [le_max_right (0:ℝ) (-b)]⟩

/-- Closed exceptions per metric do not give a proper common exception,
even with a nonempty support that every exception must contain. -/
def spikeOff (t : Fin 3) (Z : Set (Fin 3)) : Prop :=
  ∃ C : ℝ, ∀ x : Fin 3, x ∉ Z → ∀ n : ℕ, (if x = t then (n : ℝ) else 0) ≤ C

def proper (Z : Set (Fin 3)) : Prop := IsClosed Z ∧ Z ≠ Set.univ ∧ 0 ∈ Z

theorem quantifiers :
    (∀ t, ∃ Z, proper Z ∧ spikeOff t Z) ∧ ¬ ∃ Z, proper Z ∧ ∀ t, spikeOff t Z := by
  constructor
  · intro t
    refine ⟨{0,t}, ⟨(Set.toFinite _).isClosed, ?_, by simp⟩, 0, ?_⟩
    · intro e
      have a : (1 : Fin 3) ∈ ({0,t} : Set (Fin 3)) := e.symm ▸ Set.mem_univ _
      have b : (2 : Fin 3) ∈ ({0,t} : Set (Fin 3)) := e.symm ▸ Set.mem_univ _
      have a' : (1 : Fin 3) = t := (Set.mem_insert_iff.mp a).resolve_left (by decide)
      have b' : (2 : Fin 3) = t := (Set.mem_insert_iff.mp b).resolve_left (by decide)
      exact (by decide : (1 : Fin 3) ≠ 2) (a'.trans b'.symm)
    intro x hx n
    have ne : x ≠ t := fun h => hx (by simp [h])
    simp [ne]
  rintro ⟨Z,⟨_,pr,_⟩,h⟩
  apply pr
  refine Set.eq_univ_of_forall fun t => ?_
  by_contra ht
  obtain ⟨C,hC⟩ := h t
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact hn.not_ge (by simpa using hC t ht n)

theorem emptyIndex :
    (¬ Nonempty Empty) ∧ ¬ (∃ Z : Set (Fin 3), Z ≠ Set.univ ∧
      Set.univ ⊆ Z ∧ ∀ _ : Empty, True) ∧
    (∃ Z : Set (Fin 3), proper Z ∧ ∀ _ : Empty, True) := by
  refine ⟨by simp, ?_, {0}, ⟨isClosed_singleton, ?_, rfl⟩, fun _ => trivial⟩
  · rintro ⟨Z,h,s,_⟩
    exact h (Set.eq_univ_of_univ_subset s)
  intro e
  have h : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := e.symm ▸ Set.mem_univ _
  simp at h

section GenuineScale
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ sp K} {L : X.Modules} {b : StalkCoordinates L}

def twice (H : Hermitian π b) : Hermitian π b where
  scale x := 2 * H.scale x
  pos x := mul_pos (by norm_num) (H.pos x)
  conj x := by rw [H.conj]
  continuous := by
    intro U s frame R cr i oi hi σ
    let _ : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance
    simpa only [Pi.mul_def, mul_assoc] using (continuousOn_const (c := (2 : ℝ))).mul
      (H.continuous U s frame R i hi σ)

def twoPanel : Panel where
  space := TopCat.of Unit
  compact := isCompact_univ
  first := fun _ => 2
  second := fun _ => 1
  c₁ := continuous_const
  c₂ := continuous_const
  p₁ := fun _ => by norm_num
  p₂ := fun _ => one_pos

theorem commonScale (D : X.IdealSheafData) (m : Model π L) (H : Hermitian π b) :
    Covered D (twice H) H ∧ ScaleBound D (twice H) H (fun _ => Real.log 2) ∧
    Local D (⟨m,b,twice H⟩ : Triple π L) ⟨m,b,H⟩ (cost 0 (fun _ : InfinitePlace (baseField K) => Real.log 2)) ∧
    ∀ y : Point π, formula m b (twice H) y 1 = formula m b H y 1 - Real.log 2 ∧
      formula m b (twice H) y 1 ≠ formula m b H y 1 := by
  have ratio (x : sp ℂ ⟶ X) : (twice H).scale x / H.scale x = 2 :=
    mul_div_cancel_right₀ _ (H.pos x).ne'
  have scales : ScaleBound D (twice H) H (fun _ => Real.log 2) := by
    refine ⟨fun _ => two.2.2.1.le, ?_⟩
    intro y _ v
    rw [ratio, abs_of_pos two.2.2.1]
  refine ⟨?_, scales, Local.same m b _ _ _ scales, ?_⟩
  · intro v
    refine ⟨1, fun _ => twoPanel, fun y _ => ⟨0, (), ?_⟩⟩
    change _ = (2 : ℝ) / 1
    rw [ratio, div_one]
  intro y
  let l := ell (⟨m,b,H⟩ : Triple π L) y
  let l' := ell (⟨m,b,twice H⟩ : Triple π L) y
  have add (v : InfinitePlace (baseField K)) : l' v = Real.log 2 + l v := by
    simp only [l',l,ell,twice,map_one,norm_one,mul_one]
    exact Real.log_mul (by norm_num) (H.pos _).ne'
  have e : arch l' = (Module.finrank ℚ (baseField K) : ℝ) * Real.log 2 + arch l := by
    rw [← constantArch]
    simp only [arch, add, mul_add, Finset.sum_add_distrib]
  have r : 0 < (Module.finrank ℚ (baseField K) : ℝ) :=
    by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ (baseField K))
  have eq : formula m b (twice H) y 1 = formula m b H y 1 - Real.log 2 := by
    let z := ∑ᶠ w, u (⟨m,b,H⟩ : Triple π L) y w
    change (z - arch l') / (Module.finrank ℚ (baseField K) : ℝ) =
      (z - arch l) / (Module.finrank ℚ (baseField K) : ℝ) - Real.log 2
    rw [e]
    field_simp
    ring
  exact ⟨eq, by rw [eq]; linarith [two.2.2.1]⟩
end GenuineScale
end Controls
end R27Metrics84Freeze
end
