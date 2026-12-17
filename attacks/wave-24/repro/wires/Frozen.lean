import Mathlib

namespace Frozen

noncomputable section

abbrev Word (n : ℕ) := Fin n → Fin 2
abbrev Input (n : ℕ) := Word n × Word n
abbrev Output (A B : ℕ) := Fin A × Fin B
abbrev Leg (K : Type*) [Field K] (n A : ℕ) := Fin A → Word n → LaurentPolynomial K

variable {K : Type*} [Field K] {n m A B D E : ℕ}

-- The natural exponent counts common ones. Its parity is the binary dot product.
def phase (K : Type*) [Field K] (z : Input n) : LaurentPolynomial K :=
  (-1) ^ (∑ t, (z.1 t).val * (z.2 t).val)

def term (a : Leg K n A) (b : Leg K n B) (c : Leg K n A) (d : Leg K n B)
    (u v : Output A B) (z : Input n) : LaurentPolynomial K :=
  (phase K z * a u.1 z.1 * b u.2 z.2) * (c v.1 z.1 * d v.2 z.2)

def entry (a : Leg K n A) (b : Leg K n B) (c : Leg K n A) (d : Leg K n B)
    (u v : Output A B) : LaurentPolynomial K :=
  ∑ z, term a b c d u v z

def Leading (p : LaurentPolynomial K) (r : K) : Prop :=
  (∀ e : ℤ, e < 0 → p.coeff e = 0) ∧ p.coeff 0 = r

def Block (a : Leg K n A) (b : Leg K n B) (c : Leg K n A) (d : Leg K n B) : Prop :=
  ∀ u v, Leading (entry a b c d u v) (if u = v then 1 else 0)

def Realizes (K : Type*) [Field K] (n A B : ℕ) : Prop :=
  0 < n ∧ 0 < A ∧ 0 < B ∧
  ∃ (a : Leg K n A) (b : Leg K n B) (c : Leg K n A) (d : Leg K n B), Block a b c d

theorem noZero (K : Type*) [Field K] (A B : ℕ) : ¬ Realizes K 0 A B :=
  fun h => (lt_irrefl 0) h.1

-- A polynomial lift is equivalent to the two coefficient tests on the sum.
theorem leading_iff (p : LaurentPolynomial K) (r : K) :
    Leading p r ↔ ∃ q : Polynomial K, Polynomial.toLaurent q = p ∧
      Polynomial.constantCoeff q = r := by
  constructor
  · rintro ⟨hn, hc⟩
    refine ⟨LaurentPolynomial.trunc p, ?_, ?_⟩
    · apply AddMonoidAlgebra.ext
      rw [LaurentPolynomial.coeff_toLaurent]
      have hs : (↑p.coeff.support : Set ℤ) ⊆ Set.range (Nat.castEmbedding : ℕ ↪ ℤ) := by
        intro e he
        have he' : p.coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
        have h : 0 ≤ e := le_of_not_gt fun lt => he' (hn e lt)
        exact ⟨e.toNat, Int.toNat_of_nonneg h⟩
      exact Finsupp.mapDomain_comapDomain _ Nat.castEmbedding.injective _ hs
    · exact hc
  · rintro ⟨q, rfl, rfl⟩
    constructor
    · intro e he
      rw [LaurentPolynomial.coeff_toLaurent]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i, rfl⟩
      exact (not_lt_of_ge (Int.natCast_nonneg i)) he
    · rw [LaurentPolynomial.coeff_toLaurent]
      exact Finsupp.mapDomain_apply_of_injective
        (Nat.castEmbedding : ℕ ↪ ℤ).injective q.toFinsupp.coeff 0

theorem leading_mul {p q : LaurentPolynomial K} {r s : K}
    (hp : Leading p r) (hq : Leading q s) : Leading (p * q) (r * s) := by
  obtain ⟨f, rfl, rfl⟩ := (leading_iff p r).mp hp
  obtain ⟨g, rfl, rfl⟩ := (leading_iff q s).mp hq
  exact (leading_iff _ _).mpr ⟨f * g, map_mul _ _ _, map_mul _ _ _⟩

-- Flatten ab against cd. The polynomial matrix reduces to the identity,
-- so its Laurent determinant survives, while the factorization costs 2^(2n).
theorem productBound (h : Realizes K n A B) : A * B ≤ 2 ^ (2 * n) := by
  obtain ⟨_, _, _, a, b, c, d, hb⟩ := h
  let L : Matrix (Output A B) (Input n) (LaurentPolynomial K) :=
    Matrix.of fun u z => phase K z * a u.1 z.1 * b u.2 z.2
  let M : Matrix (Input n) (Output A B) (LaurentPolynomial K) :=
    Matrix.of fun z v => c v.1 z.1 * d v.2 z.2
  choose f hf hf0 using fun u v => (leading_iff _ _).mp (hb u v)
  let P : Matrix (Output A B) (Output A B) (Polynomial K) := Matrix.of f
  have hp : Polynomial.toLaurent.mapMatrix P = L * M := by
    ext u v : 1
    exact hf u v
  have h0 : Polynomial.constantCoeff.mapMatrix P = 1 := by
    ext u v : 1
    rw [Matrix.one_apply]
    exact hf0 u v
  have hd : P.det ≠ 0 := by
    intro hz
    have he := Polynomial.constantCoeff.map_det P
    rw [hz, map_zero, h0, Matrix.det_one] at he
    exact zero_ne_one he
  have hdet : (L * M).det ≠ 0 := by
    rw [← hp, ← RingHom.map_det, Polynomial.toLaurent_ne_zero]
    exact hd
  have hcard : Fintype.card (Output A B) ≤ Fintype.card (Input n) := by
    rw [← Matrix.rank_of_det_ne_zero hdet]
    exact (Matrix.rank_mul_le L M).trans
      ((min_le_left _ _).trans (Matrix.rank_le_card_width L))
  simpa only [Output, Input, Word, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, two_mul, pow_add] using hcard

-- Keep all x and only y = 0. The scalar on b permits a wrong-constant test.
def keep (K : Type*) [Field K] : Leg K 1 2 :=
  fun i x => if (Equiv.funUnique (Fin 1) (Fin 2)).symm i = x then 1 else 0

def select (r : K) : Leg K 1 1 :=
  fun _ y => if (0 : Word 1) = y then LaurentPolynomial.C r else 0

theorem selectEntry (r : K) (u v : Output 2 1) :
    entry (keep K) (select r) (keep K) (select (1 : K)) u v =
      LaurentPolynomial.C (if u.1 = v.1 then r else 0) := by
  unfold entry
  rw [Fintype.sum_prod_type]
  have hs (x : Word 1) : phase K (x, (0 : Word 1)) = 1 := by
    simp [phase]
  simp only [term, select, keep, mul_ite, ite_mul, mul_zero, zero_mul,
    mul_one, map_one]
  simp [hs, apply_ite, eq_comm, -Equiv.funUnique_symm_apply]
  split <;> tauto

theorem small (K : Type*) [Field K] : Realizes K 1 2 1 := by
  refine ⟨by decide, by decide, by decide, keep K, select 1, keep K, select 1, ?_⟩
  intro u v
  rw [selectEntry]
  have huv : u.1 = v.1 ↔ u = v :=
    ⟨fun h => Prod.ext h (Subsingleton.elim _ _), fun h => congrArg Prod.fst h⟩
  simp only [huv]
  exact (leading_iff _ _).mpr ⟨Polynomial.C _, Polynomial.toLaurent_C _, by simp⟩

theorem rationalBlock : Realizes ℚ 1 2 1 := small ℚ

theorem wrongCoefficient :
    ¬ Block (keep ℚ) (select 2) (keep ℚ) (select 1) := by
  intro h
  have hc := (h (0, 0) (0, 0)).2
  rw [selectEntry] at hc
  norm_num [LaurentPolynomial.C_apply] at hc

-- The scalar witness above sees only y = 0. Check the remaining sign,
-- convolution across zero, a free positive tail and a forbidden pole.
theorem negativeSign : phase ℚ ((1 : Word 1), (1 : Word 1)) = -1 := by
  simp [phase]

theorem convolution : Leading (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) (1 : ℚ) := by
  rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  exact (leading_iff _ _).mpr ⟨1, map_one _, map_one _⟩

theorem freeTail : Leading (LaurentPolynomial.T 0 + LaurentPolynomial.T 1) (1 : ℚ) := by
  constructor
  · intro e he
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply]
    simp [show (0 : ℤ) ≠ e by omega, show (1 : ℤ) ≠ e by omega]
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply]
    norm_num

theorem forbiddenPole :
    ¬ Leading (LaurentPolynomial.T 0 + LaurentPolynomial.T (-1)) (1 : ℚ) := by
  intro h
  have hneg := h.1 (-1) (by decide)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply,
    LaurentPolynomial.T_apply] at hneg
  norm_num at hneg

-- Concatenate the bits of both input words and pair the two output alphabets.
def splitIn (n m : ℕ) : Input (n + m) ≃ Input n × Input m :=
  ((Fin.appendEquiv n m).symm.prodCongr (Fin.appendEquiv n m).symm).trans
    (Equiv.prodProdProdComm _ _ _ _)

def splitOut (A B D E : ℕ) : Output (A * D) (B * E) ≃ Output A B × Output D E :=
  (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
    (Equiv.prodProdProdComm _ _ _ _)

def tensorLeg (a : Leg K n A) (f : Leg K m D) : Leg K (n + m) (A * D) :=
  fun i x =>
    let y := (Fin.appendEquiv n m).symm x
    let j : Fin A × Fin D := finProdFinEquiv.symm i
    a j.1 y.1 * f j.2 y.2

theorem phaseSplit (K : Type*) [Field K] (z : Input (n + m)) :
    phase K z = phase K (splitIn n m z).1 * phase K (splitIn n m z).2 := by
  unfold phase
  rw [Fin.sum_univ_add, pow_add]
  rfl

theorem tensorEntry
    (a : Leg K n A) (b : Leg K n B) (c : Leg K n A) (d : Leg K n B)
    (f : Leg K m D) (g : Leg K m E) (h : Leg K m D) (p : Leg K m E)
    (u v : Output (A * D) (B * E)) :
    entry (tensorLeg a f) (tensorLeg b g) (tensorLeg c h) (tensorLeg d p) u v =
      entry a b c d (splitOut A B D E u).1 (splitOut A B D E v).1 *
      entry f g h p (splitOut A B D E u).2 (splitOut A B D E v).2 := by
  let U := splitOut A B D E u
  let V := splitOut A B D E v
  unfold entry
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type
    (fun z : Input n × Input m => term a b c d U.1 V.1 z.1 * term f g h p U.2 V.2 z.2)]
  apply Fintype.sum_equiv (splitIn n m)
  intro z
  unfold term
  rw [phaseSplit K z]
  simp only [U, V, tensorLeg, splitOut, splitIn, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_fst, Prod.map_snd, Equiv.prodProdProdComm_apply]
  ac_rfl

theorem tensorRealizes (h₁ : Realizes K n A B) (h₂ : Realizes K m D E) :
    Realizes K (n + m) (A * D) (B * E) := by
  obtain ⟨hn, ha, hb, a, b, c, d, h₁⟩ := h₁
  obtain ⟨hm, hd, he, f, g, h, p, h₂⟩ := h₂
  refine ⟨by omega, Nat.mul_pos ha hd, Nat.mul_pos hb he, tensorLeg a f, tensorLeg b g,
    tensorLeg c h, tensorLeg d p, ?_⟩
  intro u v
  rw [tensorEntry]
  let e := splitOut A B D E
  have ht := leading_mul (h₁ (e u).1 (e v).1) (h₂ (e u).2 (e v).2)
  have heq : (if (e u).1 = (e v).1 then (1 : K) else 0) *
      (if (e u).2 = (e v).2 then 1 else 0) = if u = v then 1 else 0 := by
    by_cases h : u = v
    · simp [h]
    · have hne : ¬ ((e u).1 = (e v).1 ∧ (e u).2 = (e v).2) := fun he' =>
        h (e.injective (Prod.ext he'.1 he'.2))
      rcases not_and_or.mp hne with h₁ | h₂
      · simp [h, h₁]
      · simp [h, h₂]
  rw [heq] at ht
  exact ht

theorem powerRealizes (h : Realizes K n A B) (k : ℕ) (hk : 1 ≤ k) :
    Realizes K (n * k) (A ^ k) (B ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ j _ ih =>
    rw [Nat.mul_succ, pow_succ, pow_succ]
    exact tensorRealizes ih h

def Family (K : Type*) [Field K] : Prop :=
  ∀ k : ℕ, 1 ≤ k → Realizes K (4 * k + 4) (10 ^ k) (7 ^ k)

-- L is intended to be K(i). No descent is asserted for an arbitrary extension.
def PaidDescent (K L : Type*) [Field K] [Field L] : Prop :=
  ∀ n A B : ℕ, Realizes L n A B → Realizes K (n + 4) A B

theorem supplyFromSeed {L : Type*} [Field L]
    (seed : Realizes L 4 10 7) (paid : PaidDescent K L) : Family K :=
  fun k hk => paid _ _ _ (powerRealizes seed k hk)

-- A field already supporting the seed can pay the same price by scalar padding.
def scalarLeg (K : Type*) [Field K] (n : ℕ) : Leg K n 1 :=
  fun _ x => if (0 : Word n) = x then 1 else 0

theorem scalarBlock (K : Type*) [Field K] (hn : 0 < n) : Realizes K n 1 1 := by
  refine ⟨hn, by decide, by decide, scalarLeg K n, scalarLeg K n,
    scalarLeg K n, scalarLeg K n, ?_⟩
  intro u v
  have hs : phase K ((0 : Word n), (0 : Word n)) = 1 := by simp [phase]
  have hi : entry (scalarLeg K n) (scalarLeg K n) (scalarLeg K n) (scalarLeg K n) u v = 1 := by
    unfold entry
    rw [Fintype.sum_prod_type]
    simp [term, scalarLeg, mul_ite, hs]
  rw [hi, ite_eq_left (Subsingleton.elim u v)]
  exact (leading_iff _ _).mpr ⟨1, map_one _, map_one _⟩

theorem padFour (K : Type*) [Field K] : PaidDescent K K := by
  intro n A B h
  simpa using tensorRealizes h (scalarBlock K (show 0 < 4 by decide))

theorem familyInSeedField (seed : Realizes K 4 10 7) : Family K :=
  supplyFromSeed seed (padFour K)

def logTwo (x : ℝ) : ℝ := Real.log x / Real.log 2

def score (n A B : ℕ) : ℝ :=
  logTwo ((A : ℝ) * (B : ℝ)) / (2 * (n : ℝ))

def Scores (K : Type*) [Field K] : Set ℝ :=
  {s | ∃ n A B : ℕ, Realizes K n A B ∧ s = score n A B}

def rate (K : Type*) [Field K] : ℝ := sSup (Scores K)

theorem unitBySize (hn : 0 < n) (ha : 0 < A) (hb : 0 < B)
    (h : A * B ≤ 2 ^ (2 * n)) : score n A B ≤ 1 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' : (A : ℝ) * B ≤ 2 ^ (2 * n) := by exact_mod_cast h
  have ht := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at ht
  unfold score logTwo
  rw [div_le_iff₀ (by positivity), one_mul, div_le_iff₀ hp]
  push_cast at ht
  exact ht

theorem scoresNonempty (K : Type*) [Field K] : (Scores K).Nonempty :=
  ⟨_, 1, 2, 1, small K, rfl⟩

theorem unitUpper (K : Type*) [Field K] : 1 ∈ upperBounds (Scores K) := by
  rintro _ ⟨n, A, B, h, rfl⟩
  exact unitBySize h.1 h.2.1 h.2.2.1 (productBound h)

theorem scoresBounded (K : Type*) [Field K] : BddAbove (Scores K) :=
  ⟨1, unitUpper K⟩

theorem rateIsLUB (K : Type*) [Field K] : IsLUB (Scores K) (rate K) :=
  isLUB_csSup (scoresNonempty K) (scoresBounded K)

theorem ratePositive (K : Type*) [Field K] : 0 < rate K := by
  apply lt_of_lt_of_le _ ((rateIsLUB K).1 (show score 1 2 1 ∈ Scores K from
    ⟨1, 2, 1, small K, rfl⟩))
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [score, logTwo, div_self hp.ne']

def paidScore (k : ℕ) : ℝ := score (4 * k + 4) (10 ^ k) (7 ^ k)

def Hyp (r : ℝ) : Prop := ∀ k : ℕ, 1 ≤ k → paidScore k ≤ r

def NontrivialCase (r : ℝ) : Prop := 0 < paidScore 1 ∧ paidScore 1 < r ∧ r ≤ 1

def good : ℝ := 1
def bad : ℝ := 3 / 4

theorem powerLog (k : ℕ) :
    logTwo (((10 ^ k : ℕ) : ℝ) * ((7 ^ k : ℕ) : ℝ)) = k * logTwo 70 := by
  unfold logTwo
  push_cast
  rw [← mul_pow, Real.log_pow]
  norm_num
  ring

theorem scorePower (k n : ℕ) :
    score n (10 ^ k) (7 ^ k) = (k : ℝ) * logTwo 70 / (2 * (n : ℝ)) := by
  rw [score, powerLog]

theorem logLower {k m : ℕ} (h : 2 ^ m < 70 ^ k) :
    (m : ℝ) < (k : ℝ) * logTwo 70 := by
  have h' : (2 : ℝ) ^ m < 70 ^ k := by exact_mod_cast h
  have ha := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow, Real.log_pow] at ha
  unfold logTwo
  rw [← mul_div_assoc, lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  exact ha

theorem logUpper {k m : ℕ} (h : 70 ^ k < 2 ^ m) :
    (k : ℝ) * logTwo 70 < (m : ℝ) := by
  have h' : (70 : ℝ) ^ k < 2 ^ m := by exact_mod_cast h
  have ha := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow, Real.log_pow] at ha
  unfold logTwo
  rw [← mul_div_assoc, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  exact ha

theorem calibrated :
    7661 / 10000 < logTwo 70 / 8 ∧ (3 : ℝ) / 4 < 7661 / 10000 := by
  have ha := logLower (k := 1250) (m := 7661) (by decide +kernel)
  norm_num at ha
  constructor
  · linarith
  · norm_num

theorem boundary : 0 < paidScore 1 ∧ paidScore 1 < bad ∧
    paidScore 46 < bad ∧ bad < paidScore 47 := by
  have lo := logLower (k := 47) (m := 288) (by decide +kernel)
  have hi := logUpper (k := 46) (m := 282) (by decide +kernel)
  unfold paidScore bad
  simp only [scorePower]
  norm_num at lo hi ⊢
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem satisfier : NontrivialCase good ∧ Hyp good := by
  refine ⟨⟨boundary.1, boundary.2.1.trans (by norm_num [bad, good]), le_rfl⟩, ?_⟩
  intro k _
  apply unitBySize (by omega) (by positivity) (by positivity)
  rw [← mul_pow]
  calc
    (10 * 7) ^ k ≤ (2 ^ 8) ^ k := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ 2 ^ (2 * (4 * k + 4)) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem excluded : ¬ Hyp bad :=
  fun h => (not_le_of_gt boundary.2.2.2) (h 47 (by decide))

theorem repeatedLoss (k : ℕ) (hk : 1 ≤ k) : score (8 * k) (10 ^ k) (7 ^ k) < bad := by
  have hu := logUpper (k := 1) (m := 8) (by norm_num)
  norm_num at hu
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [scorePower, div_lt_iff₀ (by positivity)]
  unfold bad
  push_cast
  nlinarith

example : NontrivialCase good ∧ Hyp good := satisfier

example : ¬ Hyp bad := excluded

example : 0 < paidScore 1 ∧ paidScore 1 < bad ∧ paidScore 46 < bad ∧ bad < paidScore 47 :=
  boundary

-- Fixed additive slack at the old slope, directly from the paid family.
theorem outrunsSlack (supply : Family K) (b : ℝ) (start : ℕ) :
    ∃ k : ℕ, start < k ∧ 1 ≤ k ∧ Realizes K (4 * k + 4) (10 ^ k) (7 ^ k) ∧
      (3 / 2 : ℝ) * (↑(4 * k + 4) : ℝ) + b <
        logTwo (((10 ^ k : ℕ) : ℝ) * ((7 ^ k : ℕ) : ℝ)) := by
  have hpos : 0 < logTwo 70 - 6 := by linarith [calibrated.1]
  obtain ⟨k, hk⟩ := exists_nat_gt (max (start : ℝ) ((6 + b) / (logTwo 70 - 6)))
  obtain ⟨hstart, hslack⟩ := max_lt_iff.mp hk
  have hnat : start < k := by exact_mod_cast hstart
  have hpaid : 1 ≤ k := by omega
  refine ⟨k, hnat, hpaid, supply k hpaid, ?_⟩
  have hc := (div_lt_iff₀ hpos).mp hslack
  rw [powerLog]
  push_cast
  linarith

-- Only the real upper-bound implication is reserved for the locked proof.
def Statement : Prop := ∀ r : ℝ, Hyp r → logTwo 70 / 8 ≤ r

def Consumer : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Family K →
    IsLUB (Scores K) (rate K) ∧ 0 < rate K ∧ rate K ≤ 1 ∧
    logTwo 70 / 8 ≤ rate K ∧ 7661 / 10000 < logTwo 70 / 8 ∧ (3 : ℝ) / 4 < 7661 / 10000

theorem supplierBound (supply : Family K) : Hyp (rate K) := by
  intro k hk
  exact (rateIsLUB K).1 ⟨4 * k + 4, 10 ^ k, 7 ^ k, supply k hk, rfl⟩

theorem adapter : Statement → Consumer := by
  intro step K _ _ supply
  exact ⟨rateIsLUB K, ratePositive K, (rateIsLUB K).2 (unitUpper K),
    step (rate K) (supplierBound supply), calibrated⟩

end
end Frozen
