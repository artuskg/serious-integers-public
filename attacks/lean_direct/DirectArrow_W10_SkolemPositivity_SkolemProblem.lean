import Mathlib
import SkolemPositivity
import SkolemProblem

set_option autoImplicit false
set_option maxHeartbeats 1600000

-- Recurrence and threshold infrastructure.


namespace W10Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

theorem skolemPeriod_pos (N : ℕ) : 0 < skolemPeriod N := Nat.factorial_pos _

theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem primrec_factorial : Primrec Nat.factorial := by
  have h : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun k r => (k + 1) * r) n) :=
    Primrec.nat_rec₁ 1
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ, ih]

theorem skolemPeriod_primrec : Primrec skolemPeriod := by
  unfold skolemPeriod torsionBound
  repeat' first
    | exact Primrec.id
    | exact Primrec.const _
    | apply Primrec.nat_add.comp
    | apply Primrec.nat_mul.comp
    | apply primrec_nat_pow.comp
    | apply primrec_factorial.comp

theorem skolemPeriod_computable :
    Computable SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod :=
  skolemPeriod_primrec.to_comp

theorem recStep_iterate_apply (N : ℕ) (hN : 0 < N) (c u0 : Fin N → ℤ) :
    ∀ (j : ℕ) (hj : j < N) (k : ℕ),
      (recStep N c)^[k] u0 ⟨j, hj⟩ = recSeq N c u0 (k + j) := by
  intro j
  induction j with
  | zero =>
      intro hj k
      simp only [recSeq, hN, dite_true, Nat.add_zero]
  | succ j ih =>
      intro hj k
      have h1 : (recStep N c)^[k + 1] u0 ⟨j, by omega⟩ = (recStep N c)^[k] u0 ⟨j + 1, hj⟩ := by
        rw [Function.iterate_succ_apply']
        unfold recStep
        exact dite_eq_left hj
      rw [← h1, ih (by omega) (k + 1)]
      congr 1
      omega

theorem recSeq_initial (N : ℕ) (hN : 0 < N) (c u0 : Fin N → ℤ) (j : ℕ) (hj : j < N) :
    recSeq N c u0 j = u0 ⟨j, hj⟩ := by
  have h := recStep_iterate_apply N hN c u0 j hj 0
  simp only [Function.iterate_zero, id_eq, Nat.zero_add] at h
  exact h.symm

theorem recSeq_isLinear (N : ℕ) (hN : 0 < N) (c u0 : Fin N → ℤ) :
    IsLinearRecurrence (fun i : Fin N => c (Fin.rev i)) (recSeq N c u0) := by
  intro m
  have hlast : N - 1 < N := by omega
  have h1 : recSeq N c u0 (m + N) = (recStep N c)^[m + 1] u0 ⟨N - 1, hlast⟩ := by
    rw [recStep_iterate_apply N hN c u0 (N - 1) hlast (m + 1)]
    congr 1
    omega
  have h2 : recStep N c ((recStep N c)^[m] u0) ⟨N - 1, hlast⟩ =
      ∑ i : Fin N, c i * (recStep N c)^[m] u0 (Fin.rev i) := by
    unfold recStep
    exact dite_eq_right (by simp only [not_lt]; omega)
  rw [h1, Function.iterate_succ_apply', h2,
    ← Equiv.sum_comp Fin.revPerm (fun i => c i * (recStep N c)^[m] u0 (Fin.rev i))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  exact congrArg (fun t => c (Fin.rev i) * t) (recStep_iterate_apply N hN c u0 i.val i.isLt m)

theorem charPoly_coeff_zero_zero (a : Fin 0 → ℤ) :
    (SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly a).coeff 0 = 1 := by
  unfold SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly
  simp

theorem charPoly_coeff_zero_succ {k : ℕ} (a : Fin (k + 1) → ℤ) :
    (SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly a).coeff 0 = -(a 0 : ℚ) := by
  unfold SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Fin.sum_univ_succ]
  simp

theorem torsionBound_mono {d d' : ℕ} (h : d ≤ d') (hd' : 0 < d') :
    torsionBound d ≤ torsionBound d' := by
  unfold torsionBound
  calc (2 * d) ^ (d + 1) ≤ (2 * d') ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2 * d') ^ (d' + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem skolemPeriod_dvd_succ (k : ℕ) : skolemPeriod k ∣ skolemPeriod (k + 1) := by
  unfold skolemPeriod
  apply Nat.factorial_dvd_factorial
  exact torsionBound_mono (Nat.factorial_le (Nat.le_succ k)) (Nat.factorial_pos _)

/-- Threshold obtained from a sign threshold `Nf` by summing over all orders `≤ k`. -/
noncomputable def thr (Nf : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ)
    (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod 0 * (Nf 0 H + 1))
    (fun y ih => SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod (y + 1) *
      (Nf (y + 1) H + 1) + ih + 1) k

theorem thr_zero (Nf : ℕ → ℕ → ℕ) (H : ℕ) :
    thr Nf 0 H = SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod 0 * (Nf 0 H + 1) := rfl

theorem thr_succ (Nf : ℕ → ℕ → ℕ) (k H : ℕ) :
    thr Nf (k + 1) H = SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod (k + 1) *
      (Nf (k + 1) H + 1) + thr Nf k H + 1 := rfl

theorem thr_computable {Nf : ℕ → ℕ → ℕ}
    (hper : Computable SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod)
    (hN : Computable₂ Nf) : Computable₂ (thr Nf) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hadd : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hsucc : Computable Nat.succ := Primrec.succ.to_comp
  have hg : Computable (fun p : ℕ × ℕ =>
      SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod 0 * (Nf 0 p.2 + 1)) :=
    hmul.comp (Computable.const _) (hsucc.comp (hN.comp (Computable.const 0) Computable.snd))
  have hh : Computable₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) =>
      SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod (q.1 + 1) *
        (Nf (q.1 + 1) p.2 + 1) + q.2 + 1) := by
    have hy : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) => r.2.1 + 1) :=
      hsucc.comp (Computable.fst.comp Computable.snd)
    have hH : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) => r.1.2) :=
      Computable.snd.comp Computable.fst
    have ht : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) =>
        SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod (r.2.1 + 1) *
          (Nf (r.2.1 + 1) r.1.2 + 1)) := by
      exact hmul.comp (hper.comp hy) (hsucc.comp (hN.comp hy hH))
    exact hsucc.comp (hadd.comp ht (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec Computable.fst hg hh).of_eq (fun p => rfl)

theorem zerosPeriodic_nondeg {Nf : ℕ → ℕ → ℕ}
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf)
    (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hrec : SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence k H a u)
    (B : ℕ)
    (hB : SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k * (Nf k H + 1) ≤ B) :
    ZerosPeriodicFrom u (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k) B := by
  intro n n' hn hn' hmod
  have hLpos : 0 < SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k :=
    skolemPeriod_pos k
  generalize hLdef : SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k = L at *
  have hr : n % L < L := Nat.mod_lt _ hLpos
  have hq : Nf k H ≤ n / L := by
    have hmul : (Nf k H + 1) * L ≤ n := by
      rw [Nat.mul_comm]; exact le_of_lt (lt_of_le_of_lt hB hn)
    exact Nat.le_of_succ_le ((Nat.le_div_iff_mul_le hLpos).mpr hmul)
  have hq' : Nf k H ≤ n' / L := by
    have hmul : (Nf k H + 1) * L ≤ n' := by
      rw [Nat.mul_comm]; exact le_of_lt (lt_of_le_of_lt hB hn')
    exact Nat.le_of_succ_le ((Nat.le_div_iff_mul_le hLpos).mpr hmul)
  have e1 : u n = u (L * (n / L) + n % L) := by rw [Nat.div_add_mod]
  have e2 : u n' = u (L * (n' / L) + n % L) := by rw [hmod, Nat.div_add_mod]
  have hrL : n % L < SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k := by
    rw [hLdef]; exact hr
  obtain ⟨s, β, Q, hform⟩ := hE k H a u hrec (n % L) hrL
  rw [hLdef] at hform
  rw [e1, e2]
  by_cases hs : s = 0
  · subst hs
    have hz : ∀ m, u (L * m + n % L) = 0 := by
      intro m
      have h := hform.2.2.2 m
      simp only [SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum, Finset.univ_eq_empty,
        Finset.sum_empty] at h
      exact_mod_cast h
    exact ⟨fun _ => hz _, fun _ => hz _⟩
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    have hne : ∀ m, Nf k H ≤ m → u (L * m + n % L) ≠ 0 := by
      intro m hm h0
      have hsign := hS k H a u hrec (n % L) hrL s β Q (by rw [hLdef]; exact hform) hspos m hm
      rw [hLdef, h0] at hsign
      simp at hsign
    exact ⟨fun h => absurd h (hne _ hq), fun h => absurd h (hne _ hq')⟩

theorem zerosPeriodic_mono {f : ℕ → ℤ} {L B B' : ℕ} (h : ZerosPeriodicFrom f L B) (hB : B ≤ B') :
    ZerosPeriodicFrom f L B' :=
  fun n n' hn hn' hmod => h n n' (lt_of_le_of_lt hB hn) (lt_of_le_of_lt hB hn') hmod

theorem zerosPeriodic_exists_index {Nf : ℕ → ℕ → ℕ}
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf) :
    ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ),
      IsLinearRecurrence a u → (∀ i, |a i| ≤ (H : ℤ)) → (∀ i < k, |u i| ≤ (H : ℤ)) →
      ∃ j, j ≤ k ∧ ZerosPeriodicFrom u (skolemPeriod k)
        (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j)) := by
  intro k
  induction k with
  | zero =>
      intro H a u hlin ha hu
      exact ⟨0, le_refl 0, zerosPeriodic_nondeg hE hS 0 H a u
        ⟨hlin, by rw [charPoly_coeff_zero_zero]; exact one_ne_zero, ha, hu⟩ _
        (Nat.le_add_right _ _)⟩
  | succ k ih =>
      intro H a u hlin ha hu
      by_cases h0 : a 0 = 0
      · have hlin' : IsLinearRecurrence (fun i : Fin k => a i.succ) (fun m => u (m + 1)) := by
          intro m
          have h := hlin m
          rw [Fin.sum_univ_succ, h0, zero_mul, zero_add] at h
          show u (m + k + 1) = ∑ i : Fin k, a i.succ * u (m + (i : ℕ) + 1)
          have e : m + k + 1 = m + (k + 1) := by omega
          rw [e, h]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Fin.val_succ]
          rfl
        obtain ⟨j, hj, hper⟩ := ih H (fun i : Fin k => a i.succ) (fun m => u (m + 1)) hlin'
          (fun i => ha i.succ) (fun i hi => hu (i + 1) (by omega))
        refine ⟨j, Nat.le_succ_of_le hj, ?_⟩
        intro n n' hn hn' hmod
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub] at hn hn'
        have hn1 : 1 ≤ n := by omega
        have hn1' : 1 ≤ n' := by omega
        have hmod' : (n - 1) % skolemPeriod k = (n' - 1) % skolemPeriod k := by
          have h1 : n ≡ n' [MOD skolemPeriod (k + 1)] := hmod
          have h2 : n ≡ n' [MOD skolemPeriod k] := h1.of_dvd (skolemPeriod_dvd_succ k)
          have h3 : (n - 1) + 1 ≡ (n' - 1) + 1 [MOD skolemPeriod k] := by
            rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hn1']; exact h2
          exact Nat.ModEq.add_right_cancel' 1 h3
        have hfin := hper (n - 1) (n' - 1) (by omega) (by omega) hmod'
        simpa only [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hn1'] using hfin
      · exact ⟨k + 1, le_refl _, zerosPeriodic_nondeg hE hS (k + 1) H a u
          ⟨hlin, by rw [charPoly_coeff_zero_succ]; exact neg_ne_zero.mpr (by exact_mod_cast h0),
            ha, hu⟩ _ (Nat.le_add_right _ _)⟩

theorem index_bound_le_thr (Nf : ℕ → ℕ → ℕ) (H : ℕ) :
    ∀ k j : ℕ, j ≤ k →
      SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j) ≤ thr Nf k H := by
  intro k
  induction k with
  | zero =>
      intro j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact le_of_eq rfl
  | succ k ih =>
      intro j hj
      rw [thr_succ]
      by_cases hjk : j = k + 1
      · subst hjk
        omega
      · have h := ih j (by omega)
        omega

theorem zerosPeriodicFrom_finite_test
    {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hperiodic : ZerosPeriodicFrom f L B) :
    (∃ k, f k = 0) ↔ ∃ k ≤ B + L, f k = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hsmall : k ≤ B
    · exact ⟨k, by omega, hk⟩
    · let j := B + 1 + (k - (B + 1)) % L
      have hrem : (k - (B + 1)) % L < L := Nat.mod_lt _ hL
      have hjB : B < j := by dsimp [j]; omega
      have hjbound : j ≤ B + L := by dsimp [j]; omega
      have hdecomp : B + 1 + (k - (B + 1)) = k := by omega
      have hmod : j % L = k % L := by
        calc
          j % L = (B + 1 + (k - (B + 1))) % L := by
            simp only [j, Nat.add_mod, Nat.mod_mod]
          _ = k % L := congrArg (fun x : ℕ => x % L) hdecomp
      exact ⟨j, hjbound, (hperiodic k j (by omega) hjB hmod.symm).mp hk⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

theorem recurrenceStep_length (a w : List ℤ) (hw : 0 < w.length) :
    (recurrenceStep a w).length = w.length := by
  simp only [recurrenceStep, List.length_append, List.length_tail, List.length_singleton]
  omega

theorem recurrenceStep_iterate_length (a w : List ℤ)
    (hw : 0 < w.length) (m : ℕ) :
    ((recurrenceStep a)^[m] w).length = w.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', recurrenceStep_length _ _ (by omega), ih]

theorem listRecurrence_initial (a w : List ℤ) (i : ℕ) (hi : i < w.length) :
    listRecurrence a w i = w.getD i 0 := by
  induction i generalizing w with
  | zero => exact List.headD_eq_getD
  | succ i ih =>
      have hw : 0 < w.length := by omega
      have hlen := recurrenceStep_length a w hw
      have hitail : i < w.tail.length := by simp only [List.length_tail]; omega
      change ((recurrenceStep a)^[i + 1] w).headD 0 = _
      rw [Function.iterate_succ_apply]
      change listRecurrence a (recurrenceStep a w) i = _
      rw [ih _ (by omega)]
      rw [recurrenceStep, List.getD_append _ _ _ _ hitail]
      cases w with
      | nil => simp at hi
      | cons z zs => rfl

theorem listRecurrence_at_length (a w : List ℤ) (hw : 0 < w.length) :
    listRecurrence a w w.length = (List.zipWith (· * ·) a w).sum := by
  have hlen := recurrenceStep_length a w hw
  have he : w.length = (w.length - 1) + 1 := by omega
  change ((recurrenceStep a)^[w.length] w).headD 0 = _
  rw [he, Function.iterate_succ_apply]
  change listRecurrence a (recurrenceStep a w) (w.length - 1) = _
  rw [listRecurrence_initial _ _ _ (by omega)]
  rw [recurrenceStep, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_tail, Nat.sub_self, List.getD_cons_zero]

theorem listRecurrence_nil (m : ℕ) : listRecurrence [] [] m = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
      have hfixed : recurrenceStep [] [0] = [0] := rfl
      change ((recurrenceStep [])^[m + 1] []).headD 0 = 0
      rw [Function.iterate_succ_apply]
      change ((recurrenceStep [])^[m] [0]).headD 0 = 0
      rw [Function.iterate_fixed hfixed]
      rfl

theorem dot_as_fin_sum (a w : List ℤ) (hw : w.length = a.length) :
    (List.zipWith (· * ·) a w).sum =
      ∑ i : Fin a.length, a.get i * w.getD i 0 := by
  have he : List.zipWith (· * ·) a w =
      List.ofFn (fun i : Fin a.length => a.get i * w.getD i 0) := by
    apply List.ext_getElem
    · simp [hw]
    · intro i hi hj
      have hia : i < a.length := by simpa only [List.length_ofFn] using hj
      have hiw : i < w.length := by omega
      simp only [List.getElem_zipWith, List.getElem_ofFn, List.get_eq_getElem,
        List.getD_eq_getElem w 0 hiw]
  rw [he, List.sum_ofFn]

theorem listRecurrence_isLinear (a init : List ℤ) (hlen : init.length = a.length) :
    IsLinearRecurrence (fun i : Fin a.length => a.get i) (listRecurrence a init) := by
  intro m
  by_cases hk : a.length = 0
  · have ha : a = [] := List.length_eq_zero_iff.mp hk
    have hi : init = [] := List.length_eq_zero_iff.mp (hlen.trans hk)
    subst a
    subst init
    simp only [List.length_nil, Nat.add_zero, listRecurrence_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
  · have hp : 0 < init.length := by omega
    let w := (recurrenceStep a)^[m] init
    have hw : w.length = a.length := (recurrenceStep_iterate_length a init hp m).trans hlen
    have hh : listRecurrence a init (m + a.length) = listRecurrence a w a.length := by
      simp only [listRecurrence, w, Nat.add_comm m a.length, Function.iterate_add_apply]
    have hdot : listRecurrence a w a.length = (List.zipWith (· * ·) a w).sum := by
      simpa only [hw] using listRecurrence_at_length a w (by omega)
    rw [hh, hdot, dot_as_fin_sum a w hw]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have hii : (i : ℕ) < w.length := by simpa only [hw] using i.isLt
    rw [← listRecurrence_initial a w i hii]
    simp only [listRecurrence, w, Nat.add_comm m (i : ℕ), Function.iterate_add_apply]

end W10Skolem


-- Simple recurrences and positivity thresholds.


namespace W10Skolem
open SkolemProblem.Arithmetic.Roth.Subspace

theorem linear_unique {k : ℕ} (a : Fin k → ℤ) (u v : ℕ → ℤ)
    (hu : IsLinearRecurrence a u) (hv : IsLinearRecurrence a v)
    (h0 : ∀ i < k, u i = v i) : ∀ m, u m = v m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hm : m < k
      · exact h0 m hm
      · have hk : k ≤ m := Nat.le_of_not_gt hm
        have he : m = (m - k) + k := (Nat.sub_add_cancel hk).symm
        rw [he, hu, hv]
        apply Finset.sum_congr rfl
        intro i _
        rw [ih (m - k + i) (by omega)]

theorem linear_reindex {k l : ℕ} (h : l = k) (a : Fin l → ℤ) (b : Fin k → ℤ)
    (hab : ∀ i, a i = b (Fin.cast h i)) (u : ℕ → ℤ)
    (ha : IsLinearRecurrence a u) : IsLinearRecurrence b u := by
  subst k
  have he : a = b := funext hab
  simpa only [he] using ha

theorem charPoly_reindex {k l : ℕ} (h : l = k) (a : Fin l → ℤ) (b : Fin k → ℤ)
    (hab : ∀ i, a i = b (Fin.cast h i)) : recurrenceCharPoly a = recurrenceCharPoly b := by
  subst k
  have he : a = b := funext hab
  rw [he]

theorem charPoly_ofFn {k : ℕ} (a : Fin k → ℤ) :
    recurrenceCharPoly (fun i : Fin (List.ofFn a).length => (List.ofFn a).get i) =
      recurrenceCharPoly a := by
  apply charPoly_reindex (List.length_ofFn (f := a))
  intro i
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  rfl

theorem listRecurrence_ofFn {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hu : IsLinearRecurrence a u) :
    listRecurrence (List.ofFn a) (List.ofFn fun i : Fin k => u i) = u := by
  have hlin0 := listRecurrence_isLinear (List.ofFn a) (List.ofFn fun i : Fin k => u i)
    (by simp only [List.length_ofFn])
  have hlin : IsLinearRecurrence a
      (listRecurrence (List.ofFn a) (List.ofFn fun i : Fin k => u i)) := by
    apply linear_reindex (List.length_ofFn (f := a)) _ a _ _ hlin0
    intro i
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rfl
  funext m
  apply linear_unique a _ u hlin hu _ m
  intro i hi
  rw [listRecurrence_initial _ _ i (by simpa only [List.length_ofFn] using hi)]
  rw [List.getD_eq_getElem (List.ofFn fun j : Fin k => u j) 0
    (by simpa only [List.length_ofFn] using hi)]
  simp only [List.getElem_ofFn]

open SkolemPositivity.Arithmetic.Roth.Positivity

theorem stable_or_osc_of_dominantDegree_zero {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ)
    (hd : dominantDegree β Q = 0) : IsStableClass β Q ∨ IsOscillatingClass β Q := by
  classical
  have he : ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m = dominantLead β Q m := by
    intro x m
    unfold dominantPart dominantLead
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hn : (Q i).natDegree = 0 := by
      have hh : (Q i).natDegree ≤ dominantDegree β Q := by
        unfold dominantDegree
        exact Finset.le_sup (f := fun j : Fin s => (Q j).natDegree) hi
      omega
    rw [hd]
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hn
    rw [hc, Polynomial.eval_C, Polynomial.coeff_C_zero]
  by_cases hn : ∃ m, dominantLead β Q m < 0
  · exact Or.inr hn
  · left
    refine ⟨0, ?_⟩
    intro x _ m
    rw [he]
    exact le_of_not_gt (fun hm => hn ⟨m, hm⟩)


theorem simple_class_dichotomy (hE : ClassFormExists) {N0 N1 : ℕ → ℕ → ℕ}
    (hdich : ClassDichotomyWith (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) N0 N1)
    (hdom : simpleListDominant)
    (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsSimpleRecurrence k H a u) :
    ∀ r < SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k,
      (∀ m, N0 k H ≤ m →
        0 ≤ u (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k * m + r)) ∨
      ((∃ m, N0 k H ≤ m ∧ m ≤ N1 k H ∧
          u (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k * m + r) < 0) ∧
        ∀ M, ∃ m, M ≤ m ∧
          u (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k * m + r) < 0) := by
  intro r hr
  have hrec : IsRecurrence k H a u := ⟨hu.1, hu.2.2.1, hu.2.2.2⟩
  obtain ⟨s, β, Q, hf⟩ := hE k H a u hrec r hr
  by_cases hs : s = 0
  · subst s
    left
    intro m _
    have hh := hf.2.2.2 m
    simp only [SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum,
      Finset.univ_eq_empty, Finset.sum_empty] at hh
    have hz : u (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k * m + r) = 0 := by
      exact_mod_cast hh
    omega
  · have hlist : IsSimpleList (List.ofFn a) (List.ofFn fun i : Fin k => u i) := by
      refine ⟨by simp only [List.length_ofFn], ?_, ?_⟩
      · rw [charPoly_ofFn]
        exact hu.2.1
      · rw [charPoly_ofFn]
        exact hu.2.2.1
    have hd : ClassesSatisfy (fun _ β Q => dominantDegree β Q = 0) (List.ofFn a).length
        (listRecurrence (List.ofFn a) (List.ofFn fun i : Fin k => u i)) :=
      (hdom _ _ hlist).2
    rw [List.length_ofFn, listRecurrence_ofFn a u hu.1] at hd
    have hp : 0 < s := Nat.pos_of_ne_zero hs
    exact hdich k H a u hrec r hr s β Q hf hp
      (stable_or_osc_of_dominantDegree_zero β Q (hd r hr s β Q hf hp))

theorem positivity_core (hE : ClassFormExists) {N0 N1 : ℕ → ℕ → ℕ}
    (hdich : ClassDichotomyWith (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) N0 N1)
    (hdom : simpleListDominant) :
    PositivityThresholdWith (fun k H =>
        SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1)) ∧
      PositivityFiniteWith (fun k H =>
        SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1)) := by
  constructor
  · intro k H a u hu he m hm0
    have hm : SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k *
        (N0 k H + N1 k H + 1) ≤ m := hm0
    have hc := simple_class_dichotomy hE hdich hdom k H a u hu
    have hLp : 0 < SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k := skolemPeriod_pos k
    generalize hL : SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k = L at *
    have hr : m % L < L := Nat.mod_lt _ hLp
    have hq : N0 k H ≤ m / L := by
      have hq0 : N0 k H + N1 k H + 1 ≤ m / L :=
        (Nat.le_div_iff_mul_le hLp).mpr (by simpa only [Nat.mul_comm] using hm)
      omega
    rcases hc (m % L) hr with hgood | hbad
    · have hh := hgood (m / L) hq
      simpa only [Nat.div_add_mod] using hh
    · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp he
      obtain ⟨j, hj, hneg⟩ := hbad.2 M
      have hMj : M ≤ L * j + m % L := by
        have hjL : j ≤ L * j := by nlinarith
        omega
      exact False.elim (not_lt_of_ge (hM _ hMj) hneg)
  · intro k H a u hu hfinite m
    have hc := simple_class_dichotomy hE hdich hdom k H a u hu
    have hLp : 0 < SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k := skolemPeriod_pos k
    have hfinite' : ∀ n ≤ SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k *
        (N0 k H + N1 k H + 1), 0 ≤ u n := hfinite
    generalize hL : SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k = L at *
    by_cases hm : m ≤ L * (N0 k H + N1 k H + 1)
    · exact hfinite' m hm
    · have hr : m % L < L := Nat.mod_lt _ hLp
      have hq : N0 k H ≤ m / L := by
        have hq0 : N0 k H + N1 k H + 1 ≤ m / L :=
          (Nat.le_div_iff_mul_le hLp).mpr (by rw [Nat.mul_comm]; omega)
        omega
      rcases hc (m % L) hr with hgood | hbad
      · have hh := hgood (m / L) hq
        simpa only [Nat.div_add_mod] using hh
      · obtain ⟨j, _, hj, hneg⟩ := hbad.1
        have hbound : L * j + m % L ≤ L * (N0 k H + N1 k H + 1) := by
          have hj' : j < N0 k H + N1 k H + 1 := by omega
          have hmul : L * (j + 1) ≤ L * (N0 k H + N1 k H + 1) :=
            Nat.mul_le_mul_left L hj'
          nlinarith
        exact False.elim (not_lt_of_ge (hfinite' _ hbound) hneg)

end W10Skolem

-- Computable zero thresholds and explicit domination.


namespace W10Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

theorem zerosPeriodic_general {Nf : ℕ → ℕ → ℕ}
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf) :
    ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ),
      IsLinearRecurrence a u → (∀ i, |a i| ≤ (H : ℤ)) → (∀ i < k, |u i| ≤ (H : ℤ)) →
      ZerosPeriodicFrom u (skolemPeriod k) (thr Nf k H) := by
  intro k H a u hlin ha hu
  obtain ⟨j, hj, hper⟩ := zerosPeriodic_exists_index hE hS k H a u hlin ha hu
  exact zerosPeriodic_mono hper (index_bound_le_thr Nf H k j hj)

theorem skolemZerosPeriodic_of_threshold {Nf : ℕ → ℕ → ℕ}
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf) :
    SkolemZerosPeriodic skolemPeriod (thr Nf) := by
  intro N M c u0 hc hu
  refine ⟨skolemPeriod_pos N, ?_⟩
  by_cases hN : 0 < N
  · exact zerosPeriodic_general hE hS N M (fun i => c (Fin.rev i)) (recSeq N c u0)
      (recSeq_isLinear N hN c u0) (fun i => hc (Fin.rev i))
      (fun i hi => by rw [recSeq_initial N hN c u0 i hi]; exact hu ⟨i, hi⟩)
  · intro n n' _ _ _
    simp only [recSeq, hN, dite_false]

theorem skolemBound_of_periodic {B : ℕ → ℕ → ℕ}
    (hB : SkolemZerosPeriodic skolemPeriod B) :
    SkolemBound (fun N M => B N M + skolemPeriod N) := by
  intro N M c u0 hc hu hz
  obtain ⟨hL, hper⟩ := hB N M c u0 hc hu
  exact (zerosPeriodicFrom_finite_test hL hper).mp hz

theorem computable_bounds_and_periodicity {Nf : ℕ → ℕ → ℕ}
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    (hN : Computable₂ Nf)
    (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf) :
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemBound B) ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemZerosPeriodic skolemPeriod B) := by
  have ht := thr_computable skolemPeriod_computable hN
  have hp := skolemZerosPeriodic_of_threshold hE hS
  refine ⟨⟨fun N M => thr Nf N M + skolemPeriod N, ?_, skolemBound_of_periodic hp⟩,
    ⟨thr Nf, ht, hp⟩⟩
  exact Primrec.nat_add.to_comp.comp ht (skolemPeriod_primrec.to_comp.comp Computable.fst)

theorem explicit_zeros_of_domination
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    {Nf : ℕ → ℕ → ℕ} (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf)
    (h1 : ∀ k H j : ℕ, j ≤ k →
      skolemPeriod j * (Nf j H + 1) + (k - j) + skolemPeriod k ≤ skolemExplicit k H) :
    skolemBound_explicit ∧ skolemZerosPeriodic_explicit := by
  have hper : ∀ (N M : ℕ) (c u0 : Fin N → ℤ),
      (∀ i, |c i| ≤ (M : ℤ)) → (∀ i, |u0 i| ≤ (M : ℤ)) →
      ∃ b, b + skolemPeriod N ≤ skolemExplicit N M ∧
        ZerosPeriodicFrom (recSeq N c u0) (skolemPeriod N) b := by
    intro N M c u0 hc hu
    by_cases hN : 0 < N
    · obtain ⟨j, hj, hp⟩ := zerosPeriodic_exists_index hE hS N M
        (fun i => c (Fin.rev i)) (recSeq N c u0) (recSeq_isLinear N hN c u0)
        (fun i => hc (Fin.rev i))
        (fun i hi => by rw [recSeq_initial N hN c u0 i hi]; exact hu ⟨i, hi⟩)
      exact ⟨skolemPeriod j * (Nf j M + 1) + (N - j), h1 N M j hj, hp⟩
    · refine ⟨skolemPeriod N * (Nf N M + 1) + (N - N), h1 N M N (le_refl N), ?_⟩
      intro n n' _ _ _
      simp only [recSeq, hN, dite_false]
  constructor
  · intro N M c u0 hc hu hz
    obtain ⟨b, hb, hp⟩ := hper N M c u0 hc hu
    obtain ⟨n, hn, hz⟩ := (zerosPeriodicFrom_finite_test (skolemPeriod_pos N) hp).mp hz
    exact ⟨n, hn.trans hb, hz⟩
  · intro N M c u0 hc hu
    obtain ⟨b, hb, hp⟩ := hper N M c u0 hc hu
    exact ⟨skolemPeriod_pos N, zerosPeriodic_mono hp ((Nat.le_add_right _ _).trans hb)⟩

theorem positivity_mono {N N' : ℕ → ℕ → ℕ}
    (h : PositivityThresholdWith N ∧ PositivityFiniteWith N)
    (hle : ∀ k H, N k H ≤ N' k H) :
    PositivityThresholdWith N' ∧ PositivityFiniteWith N' := by
  constructor
  · intro k H a u hu he m hm
    exact h.1 k H a u hu he m ((hle k H).trans hm)
  · intro k H a u hu hn
    exact h.2 k H a u hu (fun m hm => hn m (hm.trans (hle k H)))

end W10Skolem


-- Primitive-recursive encodings and zero-set descriptors.


namespace W10Skolem
open SkolemProblem.Arithmetic.Roth.Subspace

private theorem encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := rfl
private theorem encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl

theorem primrec_int_cases {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → ℤ} {g h : α → ℕ → β} (hf : Primrec f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec (fun a => Int.casesOn (motive := fun _ => β) (f a) (g a) (h a)) := by
  let e := Primrec.encode.comp hf
  have q : Primrec (fun a => Encodable.encode (f a) / 2) :=
    Primrec.nat_div.comp e (Primrec.const 2)
  have r : PrimrecPred (fun a => Encodable.encode (f a) % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp e (Primrec.const 2)) (Primrec.const 0)
  apply (Primrec.ite r (hg.comp Primrec.id q) (hh.comp Primrec.id q)).of_eq
  intro a
  cases he : f a with
  | ofNat n =>
      change (if (2 * n) % 2 = 0 then g a ((2 * n) / 2) else h a ((2 * n) / 2)) = g a n
      simp
  | negSucc n =>
      change (if (2 * n + 1) % 2 = 0 then g a ((2 * n + 1) / 2)
        else h a ((2 * n + 1) / 2)) = h a n
      have hq : (2 * n + 1) / 2 = n := by omega
      simp [hq]

theorem primrec_int_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq
    (fun n => (encode_int_ofNat n).symm))

theorem primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.mp ((Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).of_eq
    (fun n => (encode_int_negSucc n).symm))

theorem primrec_int_natAbs : Primrec Int.natAbs := by
  apply (primrec_int_cases Primrec.id Primrec.snd.to₂ (Primrec.succ.comp Primrec.snd).to₂).of_eq
  intro z
  cases z <;> rfl

private def intDiff (n m : ℕ) : ℤ :=
  if m ≤ n then Int.ofNat (n - m) else Int.negSucc (m - n - 1)

private theorem intDiff_eq (n m : ℕ) : intDiff n m = (n : ℤ) - m := by
  unfold intDiff
  split_ifs with h
  · change ((n - m : ℕ) : ℤ) = (n : ℤ) - m
    omega
  · rw [Int.negSucc_eq]
    omega

private theorem intDiff_primrec : Primrec₂ intDiff :=
  Primrec.ite Primrec.nat_le.swap
    (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (primrec_int_negSucc.comp
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))

theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have pp : Primrec₂ (fun n m : ℕ => Int.ofNat (n + m)) :=
    primrec_int_ofNat.comp Primrec.nat_add
  have pn : Primrec₂ (fun n m : ℕ => intDiff n (m + 1)) :=
    intDiff_primrec.comp Primrec.fst (Primrec.succ.comp Primrec.snd)
  have np : Primrec₂ (fun n m : ℕ => intDiff m (n + 1)) :=
    intDiff_primrec.comp Primrec.snd (Primrec.succ.comp Primrec.fst)
  have nn : Primrec₂ (fun n m : ℕ => Int.negSucc (n + m + 1)) :=
    primrec_int_negSucc.comp (Primrec.succ.comp Primrec.nat_add)
  have hp : Primrec₂ (fun z : ℤ => fun n : ℕ =>
      Int.casesOn (motive := fun _ => ℤ) z (fun m => Int.ofNat (n + m)) (fun m => intDiff n (m + 1))) :=
    primrec_int_cases Primrec.fst
      (pp.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
      (pn.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hn : Primrec₂ (fun z : ℤ => fun n : ℕ =>
      Int.casesOn (motive := fun _ => ℤ) z (fun m => intDiff m (n + 1)) (fun m => Int.negSucc (n + m + 1))) :=
    primrec_int_cases Primrec.fst
      (np.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
      (nn.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  apply (primrec_int_cases Primrec.fst
    (hp.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
    (hn.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂.of_eq
  intro z w
  cases z <;> cases w <;> simp [intDiff_eq] <;> omega

theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have pp : Primrec₂ (fun n m : ℕ => Int.ofNat (n * m)) :=
    primrec_int_ofNat.comp Primrec.nat_mul
  have pn : Primrec₂ (fun n m : ℕ => intDiff 0 (n * (m + 1))) :=
    intDiff_primrec.comp (Primrec.const 0)
      (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
  have np : Primrec₂ (fun n m : ℕ => intDiff 0 ((n + 1) * m)) :=
    intDiff_primrec.comp (Primrec.const 0)
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  have nn : Primrec₂ (fun n m : ℕ => Int.ofNat ((n + 1) * (m + 1))) :=
    primrec_int_ofNat.comp
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
  have hp : Primrec₂ (fun z : ℤ => fun n : ℕ =>
      Int.casesOn (motive := fun _ => ℤ) z (fun m => Int.ofNat (n * m)) (fun m => intDiff 0 (n * (m + 1)))) :=
    primrec_int_cases Primrec.fst
      (pp.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
      (pn.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hn : Primrec₂ (fun z : ℤ => fun n : ℕ =>
      Int.casesOn (motive := fun _ => ℤ) z (fun m => intDiff 0 ((n + 1) * m))
        (fun m => Int.ofNat ((n + 1) * (m + 1)))) :=
    primrec_int_cases Primrec.fst
      (np.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
      (nn.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  apply (primrec_int_cases Primrec.fst
    (hp.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
    (hn.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂.of_eq
  intro z w
  cases z <;> cases w <;> simp [intDiff_eq, Int.negSucc_eq] <;> ring

theorem intListSum_primrec : Primrec (List.sum : List ℤ → ℤ) := by
  apply (Primrec.list_foldr Primrec.id (Primrec.const (0 : ℤ))
    (primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simpa only [id_eq, List.foldr_cons, List.sum_cons] using congrArg (a + ·) ih

theorem natListSum_primrec : Primrec (List.sum : List ℕ → ℕ) := by
  apply (Primrec.list_foldr Primrec.id (Primrec.const (0 : ℕ))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simpa only [id_eq, List.foldr_cons, List.sum_cons] using congrArg (a + ·) ih

def inputHeight (p : List ℤ × List ℤ) : ℕ := ((p.1 ++ p.2).map Int.natAbs).sum

theorem inputHeight_primrec : Primrec inputHeight :=
  natListSum_primrec.comp (Primrec.list_map Primrec.list_append
    (primrec_int_natAbs.comp Primrec.snd).to₂)

theorem abs_le_sum_natAbs {l : List ℤ} {z : ℤ} (hz : z ∈ l) :
    |z| ≤ ((l.map Int.natAbs).sum : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map.mpr ⟨z, hz, rfl⟩)

theorem inputHeight_get_left (p : List ℤ × List ℤ) (i : Fin p.1.length) :
    |p.1.get i| ≤ (inputHeight p : ℤ) :=
  abs_le_sum_natAbs (List.mem_append_left _ (List.get_mem _ _))

theorem inputHeight_getD_right (p : List ℤ × List ℤ) (i : ℕ) :
    |p.2.getD i 0| ≤ (inputHeight p : ℤ) := by
  by_cases hi : i < p.2.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact abs_le_sum_natAbs (List.mem_append_right _ (List.getElem_mem hi))
  · simp only [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), abs_zero]
    exact Int.natCast_nonneg _

private theorem zipMul_eq_map (a w : List ℤ) :
    List.zipWith (· * ·) a w =
      (List.range (min a.length w.length)).map (fun i => a.getD i 0 * w.getD i 0) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < min a.length w.length := by simpa only [List.length_zipWith] using hi
    have hia : i < a.length := lt_of_lt_of_le hi' (Nat.min_le_left _ _)
    have hiw : i < w.length := lt_of_lt_of_le hi' (Nat.min_le_right _ _)
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ hia, List.getD_eq_getElem _ _ hiw]

theorem recurrenceStep_primrec : Primrec₂ recurrenceStep := by
  have hm : Primrec₂ (fun p : List ℤ × List ℤ => fun i : ℕ =>
      p.1.getD i 0 * p.2.getD i 0) :=
    primrec_int_mul.comp
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hz : Primrec₂ (fun a w : List ℤ => List.zipWith (· * ·) a w) := by
    apply (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_min.comp
        (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))) hm).to₂.of_eq
    intro a w
    exact (zipMul_eq_map a w).symm
  exact Primrec.list_append.comp (Primrec.list_tail.comp Primrec.snd)
    (Primrec.list_cons.comp (intListSum_primrec.comp hz) (Primrec.const []))

theorem listRecurrence_primrec : Primrec₂ (fun p : List ℤ × List ℤ => listRecurrence p.1 p.2) := by
  have hs : Primrec₂ (fun p : List ℤ × List ℤ => fun m : ℕ => (recurrenceStep p.1)^[m] p.2) :=
    Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
      (recurrenceStep_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
  apply ((Primrec.list_getD (0 : ℤ)).comp hs (Primrec.const 0)).to₂.of_eq
  intro p m
  exact List.headD_eq_getD.symm

private theorem ofFn_get_rev (a : List ℤ) :
    (List.ofFn fun i : Fin a.length => a.get (Fin.rev i)) = a.reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, List.get_eq_getElem, List.getElem_reverse, Fin.val_rev]
    congr 1
    omega

private theorem recSeqList_as_listRecurrence (a init : List ℤ) :
    recSeqList a init = listRecurrence a.reverse
      ((List.range a.length).map (fun i => init.getD i 0)) := by
  by_cases hk : 0 < a.length
  · have he := listRecurrence_ofFn (fun i : Fin a.length => a.get (Fin.rev i))
      (recSeqList a init) (recSeq_isLinear a.length hk _ _)
    rw [ofFn_get_rev] at he
    have hi : (List.ofFn fun i : Fin a.length => recSeqList a init i) =
        (List.range a.length).map (fun i => init.getD i 0) := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact recSeq_initial a.length hk _ _ i (by simpa only [List.length_ofFn] using hi)
    rw [hi] at he
    exact he.symm
  · have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst a
    funext m
    simp only [recSeqList, List.length_nil, recSeq, Nat.lt_irrefl, dite_false,
      List.reverse_nil, List.range_zero, List.map_nil, listRecurrence_nil]

theorem recSeqList_primrec : Primrec₂ (fun p : List ℤ × List ℤ => recSeqList p.1 p.2) := by
  have hp : Primrec (fun p : List ℤ × List ℤ =>
      (p.1.reverse, (List.range p.1.length).map (fun i => p.2.getD i 0))) :=
    Primrec.pair (Primrec.list_reverse.comp Primrec.fst)
      (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
  apply (listRecurrence_primrec.comp (hp.comp Primrec.fst) Primrec.snd).to₂.of_eq
  intro p m
  exact congrFun (recSeqList_as_listRecurrence p.1 p.2).symm m

theorem tower_primrec (d : ℕ) : Primrec (SkolemProblem.AbcStatement.tower d) := by
  induction d with
  | zero => exact Primrec.id
  | succ d ih => exact primrec_nat_pow.comp (Primrec.const 2) ih

set_option maxRecDepth 4096 in
theorem skolemExplicit_primrec : Primrec₂ skolemExplicit := by
  let F : ℕ × ℕ → ℕ := fun p => p.1.factorial
  let P : ℕ × ℕ → ℕ := fun p => ((2 * F p) ^ (F p + 1)).factorial
  let R : ℕ × ℕ → ℕ := fun p =>
    p.1 ^ 2 * (p.2 + 1) ^ (P p) * (2 * P p) ^ p.1 *
      (F p * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1)
  let U : ℕ × ℕ → ℕ := fun p =>
    (F p + 1) * 2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (p.1 + p.1 + F p + 440)
  let T : ℕ × ℕ → ℕ := fun p =>
    (p.1 + 1) * U p *
      (1 + P p * (p.2 + 1) + p.1 * R p +
        (p.1 + 1) * ((F p + 1) * (2 * F p ^ 3)) * (p.2 + 2)) + R p + 1
  have hN : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hM : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hF : Primrec F := primrec_factorial.comp hN
  have hP : Primrec P := primrec_factorial.comp
    (primrec_nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) hF) (Primrec.succ.comp hF))
  have hR : Primrec R := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (primrec_nat_pow.comp hN (Primrec.const 2))
        (primrec_nat_pow.comp (Primrec.succ.comp hM) hP))
      (primrec_nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) hP) hN))
    (Primrec.nat_mul.comp hF (primrec_nat_pow.comp
      (Primrec.nat_mul.comp (primrec_nat_pow.comp hN hN)
        (primrec_nat_pow.comp (Primrec.succ.comp hM) hN)) hN))
  have hU : Primrec U := Primrec.nat_mul.comp (Primrec.succ.comp hF)
    (primrec_nat_pow.comp (Primrec.const 2) (primrec_nat_pow.comp (Primrec.const 2)
      ((tower_primrec 4).comp (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_add.comp hN hN) hF) (Primrec.const 440)))))
  have hC : Primrec (fun p : ℕ × ℕ =>
      1 + P p * (p.2 + 1) + p.1 * R p +
        (p.1 + 1) * ((F p + 1) * (2 * F p ^ 3)) * (p.2 + 2)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hP (Primrec.succ.comp hM)))
        (Primrec.nat_mul.comp hN hR))
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp hN)
          (Primrec.nat_mul.comp (Primrec.succ.comp hF)
            (Primrec.nat_mul.comp (Primrec.const 2) (primrec_nat_pow.comp hF (Primrec.const 3)))))
        (Primrec.nat_add.comp hM (Primrec.const 2)))
  have hT : Primrec T := Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.succ.comp hN) hU) hC) hR)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.succ.comp hN)
        (Primrec.nat_mul.comp hP (Primrec.succ.comp hT))) hN) hP

noncomputable def zeroDescriptor (p : List ℤ × List ℤ) (B : ℕ) : List ℕ × List (ℕ × ℕ) :=
  ((List.range (B + 1)).filter (fun j => decide (recSeqList p.1 p.2 j = 0)),
    ((List.range (B + skolemPeriod p.1.length + 1)).filter
      (fun j => decide (B < j ∧ recSeqList p.1 p.2 j = 0))).map
        (fun j => (j, skolemPeriod p.1.length)))

theorem zeroDescriptor_primrec : Primrec₂ zeroDescriptor := by
  have hr : PrimrecRel (fun j : ℕ => fun q : (List ℤ × List ℤ) × ℕ =>
      recSeqList q.1.1 q.1.2 j = 0) :=
    Primrec.eq.comp (recSeqList_primrec.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.const (0 : ℤ))
  have hrl : PrimrecRel (fun j : ℕ => fun q : (List ℤ × List ℤ) × ℕ =>
      q.2 < j ∧ recSeqList q.1.1 q.1.2 j = 0) :=
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).and hr
  have hL : Primrec (fun q : (List ℤ × List ℤ) × ℕ => skolemPeriod q.1.1.length) :=
    skolemPeriod_primrec.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
  have hsmall : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (List.range (q.2 + 1)).filter (fun j => decide (recSeqList q.1.1 q.1.2 j = 0))) :=
    hr.listFilter.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.id
  have hlarge : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (List.range (q.2 + skolemPeriod q.1.1.length + 1)).filter
        (fun j => decide (q.2 < j ∧ recSeqList q.1.1 q.1.2 j = 0))) :=
    hrl.listFilter.comp
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_add.comp Primrec.snd hL))) Primrec.id
  exact Primrec.pair hsmall (Primrec.list_map hlarge
    (Primrec.pair Primrec.snd (hL.comp Primrec.fst)).to₂)

theorem zeroDescriptor_correct (p : List ℤ × List ℤ) (B : ℕ)
    (hper : ZerosPeriodicFrom (recSeqList p.1 p.2) (skolemPeriod p.1.length) B) (k : ℕ) :
    recSeqList p.1 p.2 k = 0 ↔ k ∈ (zeroDescriptor p B).1 ∨
      ∃ progression ∈ (zeroDescriptor p B).2,
        progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2 := by
  let L := skolemPeriod p.1.length
  have hL : 0 < L := skolemPeriod_pos _
  constructor
  · intro hk
    by_cases hsmall : k ≤ B
    · left
      simp only [zeroDescriptor, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hk⟩
    · let j := B + 1 + (k - (B + 1)) % L
      have hr := Nat.mod_lt (k - (B + 1)) hL
      have hrle := Nat.mod_le (k - (B + 1)) L
      have hjB : B < j := by dsimp [j]; omega
      have hjL : j ≤ B + L := by dsimp [j]; omega
      have hjk : j ≤ k := by dsimp [j]; omega
      have hmod : j % L = k % L := by
        calc j % L = (B + 1 + (k - (B + 1))) % L := by
               simp only [j, Nat.add_mod, Nat.mod_mod]
             _ = k % L := by congr 1; omega
      have hjzero : recSeqList p.1 p.2 j = 0 :=
        (hper k j (by omega) hjB hmod.symm).mp hk
      right
      refine ⟨(j, L), ?_, hjk, hmod.symm⟩
      apply List.mem_map.mpr
      refine ⟨j, ?_, rfl⟩
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by dsimp [L] at hjL; omega, hjB, hjzero⟩
  · rintro (hk | ⟨progression, hp, hpk, hmod⟩)
    · have hh := List.mem_filter.mp hk
      exact of_decide_eq_true hh.2
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
      exact (hper j k hj.2.1 (lt_of_lt_of_le hj.2.1 hpk) hmod.symm).mp hj.2.2

theorem skolemZeroSet_of_computable_periodic {B : ℕ → ℕ → ℕ}
    (hB : Computable₂ B) (hper : SkolemZerosPeriodic skolemPeriod B) : SkolemZeroSet := by
  refine ⟨fun p => zeroDescriptor p (B p.1.length (inputHeight p)), ?_, ?_⟩
  · exact zeroDescriptor_primrec.to_comp.comp Computable.id
      (hB.comp (Primrec.list_length.to_comp.comp Computable.fst) inputHeight_primrec.to_comp)
  · intro p k
    apply zeroDescriptor_correct
    exact (hper p.1.length (inputHeight p) (fun i => p.1.get i) (fun i => p.2.getD i 0)
      (inputHeight_get_left p) (fun i => inputHeight_getD_right p i)).2

theorem skolemDecidable_of_zeroSet (hZ : SkolemZeroSet) : SkolemDecidable := by
  obtain ⟨Z, hZ, hspec⟩ := hZ
  have hp : PrimrecPred (fun q : List ℕ × List (ℕ × ℕ) => q.1 ≠ [] ∨ q.2 ≠ []) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const [])).not.or
      (Primrec.eq.comp Primrec.snd (Primrec.const [])).not
  have hc : ComputablePred (fun p : List ℤ × List ℤ => (Z p).1 ≠ [] ∨ (Z p).2 ≠ []) := by
    exact (hp.decide.to_comp.comp hZ).computablePred
  apply hc.of_eq
  intro p
  constructor
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨k, (hspec p k).mpr (Or.inl hk)⟩
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨q.1, (hspec p q.1).mpr (Or.inr ⟨q, hq, le_refl _, rfl⟩)⟩
  · rintro ⟨k, hk⟩
    rcases (hspec p k).mp hk with h | ⟨q, hq, _, _⟩
    · exact Or.inl (List.ne_nil_of_mem h)
    · exact Or.inr (List.ne_nil_of_mem hq)

end W10Skolem

-- Finite tests for positivity and ultimate positivity.


namespace W10Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

theorem signsExplicit_primrec : Primrec₂ signsExplicit := by
  unfold signsExplicit
  apply Primrec.nat_iterate (Primrec.const 7)
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (primrec_factorial.comp Primrec.fst) Primrec.snd)
      (Primrec.const 490))
  exact (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd).to₂

theorem int_nonneg_primrec : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  have h : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)
  apply h.of_eq
  intro z
  cases z with
  | ofNat n =>
      change (2 * n) % 2 = 0 ↔ (0 : ℤ) ≤ (n : ℤ)
      simp
  | negSucc n =>
      change (2 * n + 1) % 2 = 0 ↔ (0 : ℤ) ≤ Int.negSucc n
      simp

theorem simpleList_isSimpleRecurrence (a init : List ℤ) (h : IsSimpleList a init) :
    IsSimpleRecurrence a.length (inputHeight (a, init))
      (fun i : Fin a.length => a.get i) (listRecurrence a init) := by
  refine ⟨listRecurrence_isLinear a init h.1, h.2.1, h.2.2,
    inputHeight_get_left (a, init), ?_⟩
  intro i hi
  rw [listRecurrence_initial a init i (by simpa only [h.1] using hi)]
  exact inputHeight_getD_right (a, init) i

theorem window_nonneg_primrec :
    PrimrecPred (fun q : ((List ℤ × List ℤ) × ℕ) × ℕ =>
      ∀ m ≤ q.2, 0 ≤ listRecurrence q.1.1.1 q.1.1.2 (q.1.2 + m)) := by
  have hv : Primrec (fun q : ((List ℤ × List ℤ) × ℕ) × ℕ =>
      (List.range (q.2 + 1)).map
        (fun m => listRecurrence q.1.1.1 q.1.1.2 (q.1.2 + m))) := by
    apply Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    exact (listRecurrence_primrec.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂
  apply (int_nonneg_primrec.forall_mem_list.comp hv).of_eq
  intro q
  simp only [List.forall_mem_map, List.mem_range]
  constructor
  · intro h m hm
    exact h m (by omega)
  · intro h m hm
    exact h m (by omega)

theorem positivityDecision_of_finite (h : PositivityFiniteWith signsExplicit) :
    positivityDecision := by
  let B : List ℤ × List ℤ → ℕ := fun p => signsExplicit p.1.length (inputHeight p)
  have hB : Primrec B :=
    signsExplicit_primrec.comp (Primrec.list_length.comp Primrec.fst) inputHeight_primrec
  let f : List ℤ × List ℤ → Bool := fun p =>
    decide (∀ m ≤ B p, 0 ≤ listRecurrence p.1 p.2 (0 + m))
  refine ⟨f, ?_, ?_⟩
  · exact (window_nonneg_primrec.comp ((Primrec.id.pair (Primrec.const 0)).pair hB)).decide.to_comp
  · intro a init hs
    change (decide (∀ m ≤ B (a, init), 0 ≤ listRecurrence a init (0 + m)) = true ↔ _)
    rw [decide_eq_true_eq]
    simp only [Nat.zero_add]
    exact ⟨h _ _ _ _ (simpleList_isSimpleRecurrence a init hs), fun hh m _ => hh m⟩

noncomputable def shiftHeight (p : List ℤ × List ℤ) (S : ℕ) : ℕ :=
  inputHeight p + ((List.range p.1.length).map
    (fun i => (listRecurrence p.1 p.2 (S + i)).natAbs)).sum

theorem shiftHeight_primrec : Primrec₂ shiftHeight := by
  have hm : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (List.range q.1.1.length).map
        (fun i => (listRecurrence q.1.1 q.1.2 (q.2 + i)).natAbs)) := by
    apply Primrec.list_map
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
    exact (primrec_int_natAbs.comp (listRecurrence_primrec.comp
      (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  exact Primrec.nat_add.comp (inputHeight_primrec.comp Primrec.fst)
    (natListSum_primrec.comp hm)

theorem simpleList_shift_isSimpleRecurrence (a init : List ℤ) (h : IsSimpleList a init)
    (S : ℕ) :
    IsSimpleRecurrence a.length (shiftHeight (a, init) S)
      (fun i : Fin a.length => a.get i) (fun m => listRecurrence a init (S + m)) := by
  have hr := simpleList_isSimpleRecurrence a init h
  refine ⟨?_, h.2.1, h.2.2, ?_, ?_⟩
  · intro m
    simpa only [Nat.add_assoc] using hr.1 (S + m)
  · intro i
    exact (inputHeight_get_left (a, init) i).trans (by
      unfold shiftHeight
      exact_mod_cast Nat.le_add_right (inputHeight (a, init))
        (((List.range a.length).map (fun j => (listRecurrence a init (S + j)).natAbs)).sum))
  · intro i hi
    have hm : (listRecurrence a init (S + i)).natAbs ∈
        (List.range a.length).map (fun j => (listRecurrence a init (S + j)).natAbs) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hb := List.le_sum_of_mem hm
    have hh : (listRecurrence a init (S + i)).natAbs ≤ shiftHeight (a, init) S :=
      hb.trans (Nat.le_add_left _ _)
    simpa only [Int.abs_eq_natAbs] using (Int.ofNat_le.mpr hh)

theorem ultimatePositivitySimple_of_explicit (h : positivity_explicit) :
    SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple := by
  let S : List ℤ × List ℤ → ℕ := fun p => signsExplicit p.1.length (inputHeight p)
  have hS : Primrec S :=
    signsExplicit_primrec.comp (Primrec.list_length.comp Primrec.fst) inputHeight_primrec
  let B : List ℤ × List ℤ → ℕ := fun p => signsExplicit p.1.length (shiftHeight p (S p))
  have hB : Primrec B := signsExplicit_primrec.comp
    (Primrec.list_length.comp Primrec.fst) (shiftHeight_primrec.comp Primrec.id hS)
  let g : List ℤ × List ℤ → Bool := fun p =>
    decide (∀ m ≤ B p, 0 ≤ listRecurrence p.1 p.2 (S p + m))
  refine ⟨g, ?_, ?_⟩
  · exact (window_nonneg_primrec.comp ((Primrec.id.pair hS).pair hB)).decide.to_comp
  · intro a init hs
    change decide (∀ m ≤ B (a, init), 0 ≤ listRecurrence a init (S (a, init) + m)) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · intro hw
      have hall : ∀ m, 0 ≤ listRecurrence a init (S (a, init) + m) :=
        h.2 _ _ _ _ (simpleList_shift_isSimpleRecurrence a init hs (S (a, init))) hw
      apply Filter.eventually_atTop.mpr
      refine ⟨S (a, init), ?_⟩
      intro n hn
      change 0 ≤ listRecurrence a init n
      simpa only [Nat.add_sub_of_le hn] using hall (n - S (a, init))
    · intro he m _
      exact h.1 _ _ _ _ (simpleList_isSimpleRecurrence a init hs) he
        (S (a, init) + m) (Nat.le_add_right _ _)

end W10Skolem

theorem skolemProblem_implies_positivitySimple_and_ultimate (h : SkolemProblem.Statement) :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple ∧
    SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple := by
  exact ⟨h.2.2.2.2.1, W10Skolem.ultimatePositivitySimple_of_explicit h.2.2.2.2.2.2⟩


-- Priority A endpoints.


open W10Skolem

theorem skolemPositivity_implies_computable_thresholds (h : SkolemPositivity.Statement) :
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound B) ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧
      SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod B) ∧
    (∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith N) := by
  obtain ⟨Nf, hNf, hS⟩ := h.2.2.1
  obtain ⟨hb, hp⟩ := computable_bounds_and_periodicity h.1 hNf hS
  obtain ⟨N0, N1, hN0, hN1, hD⟩ := h.2.2.2.1.1
  have hpos := positivity_core h.1 hD h.2.2.2.2.2.2.2.1
  refine ⟨hb, h.2.2.2.2.2.2.2.2.1, hp,
    ⟨fun k H => SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod k *
      (N0 k H + N1 k H + 1), ?_, hpos⟩⟩
  exact Primrec.nat_mul.to_comp.comp (skolemPeriod_computable.comp Computable.fst)
    (Primrec.succ.to_comp.comp (Primrec.nat_add.to_comp.comp hN0 hN1))

theorem skolemPositivity_explicit_of_dominations
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    {Nf : ℕ → ℕ → ℕ} (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf)
    {N0 N1 : ℕ → ℕ → ℕ}
    (hD : SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith
      (fun _ β Q => SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass β Q ∨
        SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass β Q) N0 N1)
    (hdom : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant)
    (h1 : ∀ k H j : ℕ, j ≤ k →
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j) +
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k ≤
          SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit k H)
    (h2 : ∀ k H : ℕ,
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1) ≤
        SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit k H) :
    SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit := by
  obtain ⟨hb, hp⟩ := explicit_zeros_of_domination hE hS h1
  exact ⟨hb, hp, positivity_mono (positivity_core hE hD hdom) h2⟩


-- Priority B packaging.


open W10Skolem

theorem skolemPositivity_implies_skolemProblem_computable (h : SkolemPositivity.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable ∧
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound B) ∧
    SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision ∧
    (∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧
      SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod B) ∧
    (∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith N ∧
      SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith N) := by
  have hA := skolemPositivity_implies_computable_thresholds h
  obtain ⟨B, hB, hp⟩ := hA.2.2.1
  have hZ := skolemZeroSet_of_computable_periodic hB hp
  exact ⟨skolemDecidable_of_zeroSet hZ, hZ, hA.1, skolemExplicit_primrec.to_comp,
    hA.2.1, hA.2.2.1, hA.2.2.2⟩

namespace W10Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

theorem skolemProblem_statement_iff_three :
    SkolemProblem.Statement ↔
      skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit := by
  constructor
  · intro h
    exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · rintro ⟨hb, hp, hpos⟩
    have hZ := skolemZeroSet_of_computable_periodic skolemExplicit_primrec.to_comp hp
    exact ⟨skolemDecidable_of_zeroSet hZ, hZ, hb, skolemExplicit_primrec.to_comp,
      positivityDecision_of_finite hpos.2, hp, hpos⟩

end W10Skolem

theorem skolemPositivity_implies_skolemProblem_of_dominations
    (hE : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists)
    {Nf : ℕ → ℕ → ℕ} (hS : SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith Nf)
    {N0 N1 : ℕ → ℕ → ℕ}
    (hD : SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith
      (fun _ β Q => SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass β Q ∨
        SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass β Q) N0 N1)
    (hdom : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant)
    (h1 : ∀ k H j : ℕ, j ≤ k →
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod j * (Nf j H + 1) + (k - j) +
        SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k ≤
          SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit k H)
    (h2 : ∀ k H : ℕ,
      SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod k * (N0 k H + N1 k H + 1) ≤
        SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit k H) :
    SkolemProblem.Statement := by
  exact skolemProblem_statement_iff_three.mpr
    (skolemPositivity_explicit_of_dominations hE hS hD hdom h1 h2)


#print axioms skolemPositivity_implies_computable_thresholds
#print axioms skolemPositivity_explicit_of_dominations
#print axioms skolemPositivity_implies_skolemProblem_computable
#print axioms skolemPositivity_implies_skolemProblem_of_dominations
#print axioms skolemProblem_implies_positivitySimple_and_ultimate
