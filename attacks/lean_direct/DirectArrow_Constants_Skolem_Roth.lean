import SkolemPositivity
import SkolemProblem
import EffectiveSubspace
import AbcInequalityRationals
import SzpiroConjecture
import EffectiveRoth
import EffectiveRidout

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open scoped BigOperators

/-!  Direct archive arrows and constant comparisons.  All comparisons of the
large constants are performed at the level of symbolic exponents. -/

theorem skolemPositivity_implies_positivityDecision :
   SkolemPositivity.Statement →
   SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, _, hsimple, _⟩
  exact hsimple

private def skolemF (p : ℕ × ℕ) : ℕ := p.1.factorial

private def skolemP (p : ℕ × ℕ) : ℕ :=
  ((2 * skolemF p) ^ (skolemF p + 1)).factorial

private def skolemR (p : ℕ × ℕ) : ℕ :=
  p.1 ^ 2 * (p.2 + 1) ^ skolemP p * (2 * skolemP p) ^ p.1 *
    (skolemF p * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1)

private def skolemSeed (p : ℕ × ℕ) : ℕ :=
  p.1 + p.1 + skolemF p + 440

private def skolemT (p : ℕ × ℕ) : ℕ :=
  (p.1 + 1) *
      ((skolemF p + 1) *
        2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (skolemSeed p)) *
      (1 + skolemP p * (p.2 + 1) + p.1 * skolemR p +
        (p.1 + 1) * ((skolemF p + 1) * (2 * skolemF p ^ 3)) * (p.2 + 2)) +
    skolemR p + 1

private def skolemUncurried (p : ℕ × ℕ) : ℕ :=
  (p.1 + 1) * (skolemP p * (skolemT p + 1)) + p.1 + skolemP p

private theorem skolemUncurried_eq (p : ℕ × ℕ) :
    skolemUncurried p =
      Function.uncurry SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit p := by
  rcases p with ⟨N, M⟩
  rfl

private theorem primrec_natFactorial : Primrec Nat.factorial := by
  have hstep : Primrec (fun q : ℕ × ℕ => (q.1 + 1, (q.1 + 1) * q.2)) :=
    Primrec.pair
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) Primrec.snd)
  have hiter : Primrec (fun n : ℕ => (fun q : ℕ × ℕ => (q.1 + 1, (q.1 + 1) * q.2))^[n] (0, 1)) :=
    Primrec.id.nat_iterate (Primrec.const (0, 1)) (hstep.comp₂ Primrec₂.right)
  have heq : ∀ n : ℕ, ((fun q : ℕ × ℕ => (q.1 + 1, (q.1 + 1) * q.2))^[n] (0, 1)) = (n, n.factorial) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Nat.factorial_succ]
  exact (Primrec.snd.comp hiter).of_eq (fun n => by simp [heq])

private theorem primrec_natPow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (acc : ℕ) => p.1 * acc) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hiter : Primrec (fun p : ℕ × ℕ => (fun acc : ℕ => p.1 * acc)^[p.2] 1) :=
    Primrec.snd.nat_iterate (Primrec.const 1) hstep
  have heq : ∀ p : ℕ × ℕ, (fun acc : ℕ => p.1 * acc)^[p.2] 1 = p.1 ^ p.2 := by
    rintro ⟨a, b⟩
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      exact Nat.mul_comm _ _
  exact hiter.of_eq heq

private theorem primrec_skolemF : Primrec skolemF :=
  (primrec_natFactorial.comp (Primrec.fst : Primrec (fun p : ℕ × ℕ => p.1))).of_eq fun _ => rfl

private theorem primrec_skolemP : Primrec skolemP := by
  have htwoF : Primrec (fun p : ℕ × ℕ => 2 * skolemF p) :=
    Primrec.nat_mul.comp (Primrec.const 2) primrec_skolemF
  have hF1 : Primrec (fun p : ℕ × ℕ => skolemF p + 1) :=
    Primrec.nat_add.comp primrec_skolemF (Primrec.const 1)
  have hpow : Primrec (fun p : ℕ × ℕ => (2 * skolemF p) ^ (skolemF p + 1)) :=
    primrec_natPow.comp htwoF hF1
  exact (primrec_natFactorial.comp hpow).of_eq fun _ => rfl

private theorem primrec_skolemR : Primrec skolemR := by
  have hN : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hM : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hN2 : Primrec (fun p : ℕ × ℕ => p.1 ^ 2) :=
    primrec_natPow.comp hN (Primrec.const 2)
  have hM1 : Primrec (fun p : ℕ × ℕ => p.2 + 1) :=
    Primrec.nat_add.comp hM (Primrec.const 1)
  have hM1P : Primrec (fun p : ℕ × ℕ => (p.2 + 1) ^ skolemP p) :=
    primrec_natPow.comp hM1 primrec_skolemP
  have h2P : Primrec (fun p : ℕ × ℕ => 2 * skolemP p) :=
    Primrec.nat_mul.comp (Primrec.const 2) primrec_skolemP
  have h2PN : Primrec (fun p : ℕ × ℕ => (2 * skolemP p) ^ p.1) :=
    primrec_natPow.comp h2P hN
  have hNN : Primrec (fun p : ℕ × ℕ => p.1 ^ p.1) :=
    primrec_natPow.comp hN hN
  have hM1N : Primrec (fun p : ℕ × ℕ => (p.2 + 1) ^ p.1) :=
    primrec_natPow.comp hM1 hN
  have hinner : Primrec (fun p : ℕ × ℕ => p.1 ^ p.1 * (p.2 + 1) ^ p.1) :=
    Primrec.nat_mul.comp hNN hM1N
  have hinnerN : Primrec (fun p : ℕ × ℕ =>
      (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1) :=
    primrec_natPow.comp hinner hN
  have hlast : Primrec (fun p : ℕ × ℕ =>
      skolemF p * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1) :=
    Primrec.nat_mul.comp primrec_skolemF hinnerN
  have h01 : Primrec (fun p : ℕ × ℕ => p.1 ^ 2 * (p.2 + 1) ^ skolemP p) :=
    Primrec.nat_mul.comp hN2 hM1P
  have h012 : Primrec (fun p : ℕ × ℕ =>
      p.1 ^ 2 * (p.2 + 1) ^ skolemP p * (2 * skolemP p) ^ p.1) :=
    Primrec.nat_mul.comp h01 h2PN
  have hfinal : Primrec (fun p : ℕ × ℕ =>
      p.1 ^ 2 * (p.2 + 1) ^ skolemP p * (2 * skolemP p) ^ p.1 *
        (skolemF p * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1)) :=
    Primrec.nat_mul.comp h012 hlast
  exact hfinal.of_eq fun _ => rfl

private theorem primrec_skolemSeed : Primrec skolemSeed := by
  have hN : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hNN : Primrec (fun p : ℕ × ℕ => p.1 + p.1) :=
    Primrec.nat_add.comp hN hN
  have hNNF : Primrec (fun p : ℕ × ℕ => p.1 + p.1 + skolemF p) :=
    Primrec.nat_add.comp hNN primrec_skolemF
  have hfinal : Primrec (fun p : ℕ × ℕ => p.1 + p.1 + skolemF p + 440) :=
    Primrec.nat_add.comp hNNF (Primrec.const 440)
  exact hfinal.of_eq fun _ => rfl

private theorem primrec_skolemTower4 :
    Primrec (fun p : ℕ × ℕ =>
      SkolemProblem.AbcStatement.tower 4 (skolemSeed p)) := by
  have h1 : Primrec (fun p : ℕ × ℕ => 2 ^ skolemSeed p) :=
    primrec_natPow.comp (Primrec.const 2) primrec_skolemSeed
  have h2 : Primrec (fun p : ℕ × ℕ => 2 ^ (2 ^ skolemSeed p)) :=
    primrec_natPow.comp (Primrec.const 2) h1
  have h3 : Primrec (fun p : ℕ × ℕ => 2 ^ (2 ^ (2 ^ skolemSeed p))) :=
    primrec_natPow.comp (Primrec.const 2) h2
  have h4 : Primrec (fun p : ℕ × ℕ => 2 ^ (2 ^ (2 ^ (2 ^ skolemSeed p)))) :=
    primrec_natPow.comp (Primrec.const 2) h3
  exact h4.of_eq fun _ => rfl

private theorem primrec_skolemT : Primrec skolemT := by
  have hN : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hM : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hN1 : Primrec (fun p : ℕ × ℕ => p.1 + 1) :=
    Primrec.nat_add.comp hN (Primrec.const 1)
  have hM1 : Primrec (fun p : ℕ × ℕ => p.2 + 1) :=
    Primrec.nat_add.comp hM (Primrec.const 1)
  have hM2 : Primrec (fun p : ℕ × ℕ => p.2 + 2) :=
    Primrec.nat_add.comp hM (Primrec.const 2)
  have hF1 : Primrec (fun p : ℕ × ℕ => skolemF p + 1) :=
    Primrec.nat_add.comp primrec_skolemF (Primrec.const 1)
  have hpow5 : Primrec (fun p : ℕ × ℕ =>
      2 ^ SkolemProblem.AbcStatement.tower 4 (skolemSeed p)) :=
    primrec_natPow.comp (Primrec.const 2) primrec_skolemTower4
  have hpow6 : Primrec (fun p : ℕ × ℕ =>
      2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (skolemSeed p)) :=
    primrec_natPow.comp (Primrec.const 2) hpow5
  have hmiddle : Primrec (fun p : ℕ × ℕ =>
      (skolemF p + 1) *
        2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (skolemSeed p)) :=
    Primrec.nat_mul.comp hF1 hpow6
  have hPM1 : Primrec (fun p : ℕ × ℕ => skolemP p * (p.2 + 1)) :=
    Primrec.nat_mul.comp primrec_skolemP hM1
  have hNR : Primrec (fun p : ℕ × ℕ => p.1 * skolemR p) :=
    Primrec.nat_mul.comp hN primrec_skolemR
  have hF3 : Primrec (fun p : ℕ × ℕ => skolemF p ^ 3) :=
    primrec_natPow.comp primrec_skolemF (Primrec.const 3)
  have h2F3 : Primrec (fun p : ℕ × ℕ => 2 * skolemF p ^ 3) :=
    Primrec.nat_mul.comp (Primrec.const 2) hF3
  have hFterm : Primrec (fun p : ℕ × ℕ =>
      (skolemF p + 1) * (2 * skolemF p ^ 3)) :=
    Primrec.nat_mul.comp hF1 h2F3
  have hNterm : Primrec (fun p : ℕ × ℕ =>
      (p.1 + 1) * ((skolemF p + 1) * (2 * skolemF p ^ 3))) :=
    Primrec.nat_mul.comp hN1 hFterm
  have hlastTerm : Primrec (fun p : ℕ × ℕ =>
      (p.1 + 1) * ((skolemF p + 1) * (2 * skolemF p ^ 3)) * (p.2 + 2)) :=
    Primrec.nat_mul.comp hNterm hM2
  have hsum1 : Primrec (fun p : ℕ × ℕ => 1 + skolemP p * (p.2 + 1)) :=
    Primrec.nat_add.comp (Primrec.const 1) hPM1
  have hsum2 : Primrec (fun p : ℕ × ℕ =>
      1 + skolemP p * (p.2 + 1) + p.1 * skolemR p) :=
    Primrec.nat_add.comp hsum1 hNR
  have hsum3 : Primrec (fun p : ℕ × ℕ =>
      1 + skolemP p * (p.2 + 1) + p.1 * skolemR p +
        (p.1 + 1) * ((skolemF p + 1) * (2 * skolemF p ^ 3)) * (p.2 + 2)) :=
    Primrec.nat_add.comp hsum2 hlastTerm
  have hleft1 : Primrec (fun p : ℕ × ℕ => (p.1 + 1) *
      ((skolemF p + 1) *
        2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (skolemSeed p))) :=
    Primrec.nat_mul.comp hN1 hmiddle
  have hleft2 : Primrec (fun p : ℕ × ℕ =>
      (p.1 + 1) *
          ((skolemF p + 1) *
            2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (skolemSeed p)) *
        (1 + skolemP p * (p.2 + 1) + p.1 * skolemR p +
          (p.1 + 1) * ((skolemF p + 1) * (2 * skolemF p ^ 3)) * (p.2 + 2))) :=
    Primrec.nat_mul.comp hleft1 hsum3
  have hplusR : Primrec (fun p : ℕ × ℕ =>
      (p.1 + 1) *
          ((skolemF p + 1) *
            2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (skolemSeed p)) *
        (1 + skolemP p * (p.2 + 1) + p.1 * skolemR p +
          (p.1 + 1) * ((skolemF p + 1) * (2 * skolemF p ^ 3)) * (p.2 + 2)) +
        skolemR p) :=
    Primrec.nat_add.comp hleft2 primrec_skolemR
  have hfinal : Primrec (fun p : ℕ × ℕ =>
      (p.1 + 1) *
          ((skolemF p + 1) *
            2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (skolemSeed p)) *
        (1 + skolemP p * (p.2 + 1) + p.1 * skolemR p +
          (p.1 + 1) * ((skolemF p + 1) * (2 * skolemF p ^ 3)) * (p.2 + 2)) +
        skolemR p + 1) :=
    Primrec.nat_add.comp hplusR (Primrec.const 1)
  exact hfinal.of_eq fun _ => rfl

private theorem primrec_skolemUncurried : Primrec skolemUncurried := by
  have hN : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hN1 : Primrec (fun p : ℕ × ℕ => p.1 + 1) :=
    Primrec.nat_add.comp hN (Primrec.const 1)
  have hT1 : Primrec (fun p : ℕ × ℕ => skolemT p + 1) :=
    Primrec.nat_add.comp primrec_skolemT (Primrec.const 1)
  have hPT1 : Primrec (fun p : ℕ × ℕ => skolemP p * (skolemT p + 1)) :=
    Primrec.nat_mul.comp primrec_skolemP hT1
  have hmain : Primrec (fun p : ℕ × ℕ =>
      (p.1 + 1) * (skolemP p * (skolemT p + 1))) :=
    Primrec.nat_mul.comp hN1 hPT1
  have hplusN : Primrec (fun p : ℕ × ℕ =>
      (p.1 + 1) * (skolemP p * (skolemT p + 1)) + p.1) :=
    Primrec.nat_add.comp hmain hN
  have hfinal : Primrec (fun p : ℕ × ℕ =>
      (p.1 + 1) * (skolemP p * (skolemT p + 1)) + p.1 + skolemP p) :=
    Primrec.nat_add.comp hplusN primrec_skolemP
  exact hfinal.of_eq fun _ => rfl

theorem skolemProblem_computable_skolemExplicit :
   SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit
  change Computable
    (Function.uncurry SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit)
  exact (primrec_skolemUncurried.of_eq skolemUncurried_eq).to_comp

private theorem singleBound_eq_of (n R d t B E K : ℕ)
    (hB : 16 * (n + R + 1) = B)
    (hE : 3 * n + 70 = E)
    (hK : (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7 = K) :
    EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound n R d t = 2 ^ (B ^ E * K) := by
  unfold EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound
  rw [hB, hE, hK]

theorem effectiveSubspace_singleBound_eq_S0 :
   EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound 2 3 1 0 = 2 ^ (96 ^ 76 * 2 ^ 14) := by
  refine singleBound_eq_of 2 3 1 0 96 76 (2 ^ 14) (by decide) (by decide) ?_
  have hlog : Nat.log 2 ((1 + 1) * (0 + 1)) = 1 := by decide
  rw [hlog]
  decide

private theorem abc_szpiro_tower_eq (h x : ℕ) :
    AbcInequalityRationals.AbcStatement.tower h x =
      SzpiroConjecture.AbcStatement.tower h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
      simp only [AbcInequalityRationals.AbcStatement.tower,
        SzpiroConjecture.AbcStatement.tower, ih]

private theorem abc_tower_strictMono (h : ℕ) :
    StrictMono (AbcInequalityRationals.AbcStatement.tower h) := by
  induction h with
  | zero =>
      intro a b hab
      simpa only [AbcInequalityRationals.AbcStatement.tower] using hab
  | succ h ih =>
      intro a b hab
      simp only [AbcInequalityRationals.AbcStatement.tower]
      exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (ih hab)

theorem szpiro_overRationals_tower_gt_abcRationals (n : ℕ) :
   AbcInequalityRationals.AbcStatement.tower 3 (12 * n + 90) <
     SzpiroConjecture.AbcStatement.tower 3 (12 * ((6 * n + 5) + 5) + 90) := by
  rw [← abc_szpiro_tower_eq]
  exact abc_tower_strictMono 3 (by omega)

private theorem mordellSharp_gt_gen (e₁ e₂ K : ℕ) (h12 : e₁ < e₂) (hK : 1 + 3 * e₂ < K) :
    75 ^ e₁ + 75 ^ e₂ < 5 ^ K := by
  have hpowers : 75 ^ e₁ < 75 ^ e₂ := Nat.pow_lt_pow_right (by decide : 1 < 75) h12
  have hbasepow : 75 ^ e₂ ≤ (5 ^ 3) ^ e₂ := Nat.pow_le_pow_left (by decide : 75 ≤ 5 ^ 3) e₂
  have hpos : 0 < 75 ^ e₂ := Nat.pow_pos (by decide : 0 < 75)
  calc
    75 ^ e₁ + 75 ^ e₂ < 75 ^ e₂ + 75 ^ e₂ := Nat.add_lt_add_right hpowers _
    _ = 2 * 75 ^ e₂ := by ring
    _ < 5 * (5 ^ 3) ^ e₂ :=
      (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 5) hpos).trans_le (Nat.mul_le_mul_left 5 hbasepow)
    _ = 5 ^ 1 * (5 ^ 3) ^ e₂ := by rw [pow_one]
    _ = 5 ^ 1 * 5 ^ (3 * e₂) := by rw [← pow_mul]
    _ = 5 ^ (1 + 3 * e₂) := by rw [← pow_add]
    _ < 5 ^ K := Nat.pow_lt_pow_right (by decide : 1 < 5) hK

theorem mordellSharp_gt_mordell_at_1_5 :
   (15 * 5 * 1 : ℕ) ^ (2 * 10 ^ 9 * 1) + (15 * 5 * 1 : ℕ) ^ (4 * 10 ^ 16 * 1) <
     5 ^ (2 ^ 420) := by
  have hbase : (15 * 5 * 1 : ℕ) = 75 := by decide
  rw [hbase]
  simp only [mul_one]
  have hexp : 2 * 10 ^ 9 < 4 * 10 ^ 16 := by norm_num
  have hsmallExp : 1 + 3 * (4 * 10 ^ 16) < (2 : ℕ) ^ 60 := by norm_num
  have h60 : (2 : ℕ) ^ 60 < 2 ^ 420 :=
    Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by decide)
  exact mordellSharp_gt_gen (2 * 10 ^ 9) (4 * 10 ^ 16) (2 ^ 420) hexp (hsmallExp.trans h60)

private theorem rothExplicitThreshold_le_ridoutExplicit
    (d t : ℕ) (hd : 2 ≤ d) :
    EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold d t ≤
      EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t := by
  let s : ℕ := d + t + 2
  let E : ℕ := (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)
  have hs4 : 4 ≤ s := by
    dsimp [s]
    omega
  have hspos : 0 < s := by omega
  have ht1 : t + 1 ≤ s := by
    dsimp [s]
    omega
  have hprod : d * (t + 1) + 2 ≤ s ^ 2 := by
    dsimp [s]
    nlinarith
  have hlogself : Nat.log 2 (d * (t + 1)) ≤ d * (t + 1) :=
    Nat.log_le_self _ _
  have hlogbase : Nat.log 2 (d * (t + 1)) + 2 ≤ s ^ 2 := by
    omega
  have htwo64 : (2 : ℕ) ^ 64 ≤ s ^ 32 := by
    calc
      (2 : ℕ) ^ 64 = 4 ^ 32 := by
        rw [show 64 = 2 * 32 by norm_num, pow_mul]
        norm_num
      _ ≤ s ^ 32 := Nat.pow_le_pow_left hs4 32
  have ht6 : (t + 1) ^ 6 ≤ s ^ 6 :=
    Nat.pow_le_pow_left ht1 6
  have hlog5 : (Nat.log 2 (d * (t + 1)) + 2) ^ 5 ≤ s ^ 10 := by
    calc
      (Nat.log 2 (d * (t + 1)) + 2) ^ 5 ≤ (s ^ 2) ^ 5 :=
        Nat.pow_le_pow_left hlogbase 5
      _ = s ^ 10 := by
        rw [← pow_mul]
  have hrothExp :
      (2 : ℕ) ^ 64 * (t + 1) ^ 6 *
          (Nat.log 2 (d * (t + 1)) + 2) ^ 5 ≤
        s ^ 48 := by
    calc
      (2 : ℕ) ^ 64 * (t + 1) ^ 6 *
          (Nat.log 2 (d * (t + 1)) + 2) ^ 5 ≤
        s ^ 32 * s ^ 6 * s ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul htwo64 ht6) hlog5
      _ = s ^ 48 := by
        rw [← pow_add, ← pow_add]
  have hEpos : 0 < E := by
    dsimp [E]
    positivity
  have hsE : s ≤ s ^ E := by
    have h := Nat.pow_le_pow_right hspos (show 1 ≤ E by omega)
    simpa using h
  have hbaseR : s ≤ s ^ E + 2 := by omega
  have h48 : s ^ 48 ≤ s ^ 16000 :=
    Nat.pow_le_pow_right hspos (by norm_num)
  have hRhsExp : s ^ 48 ≤ (s ^ E + 2) ^ 16000 :=
    h48.trans (Nat.pow_le_pow_left hbaseR 16000)
  unfold EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold
    EffectiveRidout.Arithmetic.Roth.ridoutExplicit
  apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
  simpa only [s, E] using hrothExp.trans hRhsExp

private theorem coefficientNorm_one_le
    (f : Polynomial ℤ) (hf : f ≠ 0) :
    (1 : ℝ) ≤ EffectiveRidout.Arithmetic.Roth.coefficientNorm f := by
  classical
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hcoeff : f.coeff f.natDegree ≠ 0 := by
    change f.coeff f.natDegree ≠ 0 at hlead
    exact hlead
  have hmem : f.natDegree ∈ f.support :=
    Polynomial.mem_support_iff.mpr hcoeff
  have hterm : (1 : ℝ) ≤ |(f.coeff f.natDegree : ℝ)| := by
    have hzpos : (0 : ℤ) < |f.coeff f.natDegree| := abs_pos.mpr hcoeff
    have hz : (1 : ℤ) ≤ |f.coeff f.natDegree| := by omega
    exact_mod_cast hz
  have hsum : |(f.coeff f.natDegree : ℝ)| ≤
      ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
    exact Finset.single_le_sum (fun i _ => abs_nonneg (f.coeff i : ℝ)) hmem
  unfold EffectiveRidout.Arithmetic.Roth.coefficientNorm
  exact hterm.trans hsum

theorem effectiveRoth_implies_emptyS_ridout :
   EffectiveRoth.Statement →
   ∀ d t : ℕ, 2 ≤ d →
   ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
   ∀ α : ℝ, Polynomial.aeval α f = 0 →
   ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y →
   (EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t : ℝ) *
     (1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f) +
       EffectiveRidout.Arithmetic.Roth.logSum ∅) ≤ Real.log y →
   (y : ℝ) ^ (-2 - 1 / ((t : ℝ) + 1)) <
     |α - x / y| * ∏ l ∈ (∅ : Finset ℕ), ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) := by
  intro hR d t hd f hfd hirr α hα x y _hx hy _hcop hlarge
  unfold EffectiveRoth.Statement at hR
  unfold EffectiveRoth.ExplicitBounds.RothTheorem.rpow_lt_abs_sub_of_rothExplicitThreshold at hR
  have hfne : f ≠ 0 := by
    intro hfzero
    have hd0 : (0 : ℕ) = d := by simpa [hfzero] using hfd
    omega
  have hnorm : (1 : ℝ) ≤ EffectiveRidout.Arithmetic.Roth.coefficientNorm f :=
    coefficientNorm_one_le f hfne
  have hweight : 0 ≤
      1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f) := by
    have := Real.log_nonneg hnorm
    linarith
  have hthresholdNat := rothExplicitThreshold_le_ridoutExplicit d t hd
  have hthresholdReal :
      (EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold d t : ℝ) ≤
        (EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t : ℝ) := by
    exact_mod_cast hthresholdNat
  have hlarge' :
      (EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t : ℝ) *
          (1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f)) ≤
        Real.log y := by
    simpa only [EffectiveRidout.Arithmetic.Roth.logSum, Finset.sum_empty, add_zero] using hlarge
  have hsmall :
      (EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold d t : ℝ) *
          (1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f)) ≤
        Real.log y :=
    (mul_le_mul_of_nonneg_right hthresholdReal hweight).trans hlarge'
  have hfdeg : 2 ≤ f.natDegree := by simpa only [hfd] using hd
  have happrox := hR t f hfdeg hirr α hα x y hy (by
    simpa only [EffectiveRidout.Arithmetic.Roth.coefficientNorm, hfd] using hsmall)
  simpa only [Finset.prod_empty, mul_one] using happrox

#print axioms skolemPositivity_implies_positivityDecision
#print axioms skolemProblem_computable_skolemExplicit
#print axioms effectiveSubspace_singleBound_eq_S0
#print axioms szpiro_overRationals_tower_gt_abcRationals
#print axioms mordellSharp_gt_mordell_at_1_5
#print axioms effectiveRoth_implies_emptyS_ridout
