import Mathlib
import OAI.NumberTheory.EffectiveVojta.SolverTheorems
import SkolemPositivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Row31
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity

abbrev LIn := List ℤ × List ℤ
abbrev Cutoff := ℕ → ℕ → ℕ
abbrev ClassPred := (s : ℕ) → (Fin s → ℂ) → (Fin s → Polynomial ℂ) → Prop
def SO : ClassPred := fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q
def Tame : ClassPred := fun _ β Q => IsTameClass β Q
def Simple : ClassPred := fun _ β Q => dominantDegree β Q = 0

-- Forms is proved below. The other two statements record the required bounds.
-- Forms includes uniqueness among arbitrary complex presentations, even when s = 0.
def Forms : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u →
  ∀ r < skolemPeriod k, ∃ (t : ℕ) (γ : Fin t → ℂ) (R : Fin t → Polynomial ℂ),
    IsClassForm u (skolemPeriod k) r γ R ∧
    (∑ i, ((R i).natDegree + 1)) ≤ k ∧
    ((recurrenceCharPoly a).Separable → ∀ i, (R i).natDegree = 0) ∧
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ),
      IsClassForm u (skolemPeriod k) r β Q →
        ∃ e : Fin s ≃ Fin t, ∀ i, β i = γ (e i) ∧ Q i = R (e i)

def RelativeTail : Prop :=
  ∃ F : Cutoff, Computable₂ F ∧
    ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u →
    ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ),
    IsClassForm u (skolemPeriod k) r β Q → 0 < s → ∀ m, F k H ≤ m →
      |(u (skolemPeriod k * m + r) : ℝ) - dominantPart β Q m m| < |dominantPart β Q m m|

def Phases : Prop :=
  ∀ F : Cutoff, Computable₂ F → ∃ L U : Cutoff, Computable₂ L ∧ Computable₂ U ∧
    (∀ k H, F k H ≤ L k H) ∧
    ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u →
    ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ),
    IsClassForm u (skolemPeriod k) r β Q → 0 < s → IsTameClass β Q →
      (∀ m : ℕ, L k H ≤ m → 0 ≤ dominantPart β Q m m) ∨
      ((∃ m : ℕ, L k H ≤ m ∧ m ≤ U k H ∧ dominantPart β Q m m < 0) ∧
       ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ dominantPart β Q m m < 0)

-- Elementary list interface, with a separate W10 instantiation. No EV dependence.
def ListFacts : Prop :=
  ∃ h : LIn → ℕ, Computable h ∧ Computable skolemPeriod ∧
    (∀ a init : List ℤ, IsRecList a init →
      IsRecurrence a.length (h (a, init)) (fun i => a.get i) (listRecurrence a init)) ∧
    ∀ S B : LIn → ℕ, Computable S → Computable B →
      ∃ f : LIn → Bool, Computable f ∧ ∀ p : LIn,
        (f p = true ↔ ∀ m ≤ B p, 0 ≤ listRecurrence p.1 p.2 (S p + m))

theorem clause01 (A : Forms) : ClassFormExists := by
  intro k H a u hu r hr
  obtain ⟨t, γ, R, h, _⟩ := A k H a u hu r hr
  exact ⟨t, γ, R, h⟩

theorem clause02 (A : Forms) : ClassFormCount := by
  intro k H a u hu r hr s β Q hQ
  obtain ⟨t, γ, R, _, hR, _, h⟩ := A k H a u hu r hr
  obtain ⟨e, he⟩ := h s β Q hQ
  calc
    (∑ i, ((Q i).natDegree + 1)) = ∑ i, ((R i).natDegree + 1) := by
      apply Fintype.sum_equiv e _ _
      intro i
      rw [(he i).2]
    _ ≤ k := hR

theorem clause03 (T : RelativeTail) : SignThresholdEffective := by
  obtain ⟨F, hF, h⟩ := T
  refine ⟨F, hF, ?_⟩
  intro k H a u hu r hr s β Q hQ hs m hm
  have e := abs_lt.mp (h k H a u hu r hr s β Q hQ hs m hm)
  rcases le_or_gt 0 (dominantPart β Q m m) with hd | hd
  · rw [abs_of_nonneg hd] at e
    exact mul_pos (by linarith [e.1]) (by linarith [e.1, e.2])
  · rw [abs_of_neg hd] at e
    exact mul_pos_of_neg_of_neg (by linarith [e.2]) hd

theorem clause08 (A : Forms) (W : ListFacts) : simpleListDominant := by
  obtain ⟨h, _, _, hrec, _⟩ := W
  intro a init ha
  have hi : IsRecList a init := ⟨ha.1, ha.2.2⟩
  refine ⟨hi, ?_⟩
  intro r hr s β Q hQ _
  obtain ⟨t, γ, R, _, _, hsep, hperm⟩ := A _ _ _ _ (hrec a init hi) r hr
  obtain ⟨e, he⟩ := hperm s β Q hQ
  apply Nat.eq_zero_of_le_zero
  unfold dominantDegree
  apply Finset.sup_le
  intro i _
  rw [(he i).2]
  exact le_of_eq (hsep ha.2.1 (e i))

theorem tameBounds (sg : SignThresholdEffective) (ph : Phases) :
    ClassDichotomyEffective Tame := by
  obtain ⟨F, hF, hs⟩ := sg
  obtain ⟨L, U, hL, hU, hFL, h⟩ := ph F hF
  refine ⟨L, U, hL, hU, ?_⟩
  intro k H a u hu r hr s β Q hQ ht hp
  have agree (m : ℕ) (hm : L k H ≤ m) :=
    hs k H a u hu r hr s β Q hQ ht m ((hFL k H).trans hm)
  have neg (m : ℕ) (hm : L k H ≤ m) (hd : dominantPart β Q m m < 0) :
      u (skolemPeriod k * m + r) < 0 := by
    by_contra! hnonneg
    exact (not_le_of_gt (agree m hm))
      (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hnonneg) hd.le)
  rcases h k H a u hu r hr s β Q hQ ht hp with good | ⟨⟨j, hj, ju, nj⟩, bad⟩
  · left
    intro m hm
    by_contra! hneg
    exact (not_le_of_gt (agree m hm))
      (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg.le) (good m hm))
  · right
    refine ⟨⟨j, hj, ju, neg j hj nj⟩, ?_⟩
    intro M
    obtain ⟨m, hm, hneg⟩ := bad (max M (L k H))
    exact ⟨m, (le_max_left _ _).trans hm, neg m ((le_max_right _ _).trans hm) hneg⟩

-- From the class bounds obtain a finite test even if U < L.
-- Good classes give the tail from P * L. A bad class hits [P * L, P * (U + 1)).
def Alternative (u : ℕ → ℤ) (S E : ℕ) : Prop :=
  (∀ n, S ≤ n → 0 ≤ u n) ∨
  ((∃ n, S ≤ n ∧ n < E ∧ u n < 0) ∧ ∀ b, ∃ n, b ≤ n ∧ u n < 0)

theorem toWindow {P : ClassPred} {L U : Cutoff}
    (A : ClassFormExists) (D : ClassDichotomyWith P L U)
    {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (hu : IsRecurrence k H a u)
    (hp : ClassesSatisfy P k u) :
    Alternative u (skolemPeriod k * L k H) (skolemPeriod k * (U k H + 1)) := by
  have hpos : 0 < skolemPeriod k := Nat.factorial_pos _
  by_cases hall : ∀ n, skolemPeriod k * L k H ≤ n → 0 ≤ u n
  · exact Or.inl hall
  push Not at hall
  obtain ⟨n, hn, hneg⟩ := hall
  have hr := Nat.mod_lt n hpos
  have hq : L k H ≤ n / skolemPeriod k :=
    (Nat.le_div_iff_mul_le hpos).mpr (by simpa only [Nat.mul_comm] using hn)
  obtain ⟨s, β, Q, hf⟩ := A k H a u hu (n % skolemPeriod k) hr
  by_cases hs : s = 0
  · subst s
    have hz := hf.2.2.2 (n / skolemPeriod k)
    simp only [expPolySum, Finset.univ_eq_empty, Finset.sum_empty, Nat.div_add_mod] at hz
    have hn0 : u n = 0 := by exact_mod_cast hz
    exact (ne_of_lt hneg hn0).elim
  have ht : 0 < s := Nat.pos_of_ne_zero hs
  rcases D k H a u hu _ hr s β Q hf ht (hp _ hr s β Q hf ht) with good | ⟨⟨j, hj, ju, nj⟩, bad⟩
  · have hg := good _ hq
    rw [Nat.div_add_mod] at hg
    exact (not_lt_of_ge hg hneg).elim
  · right
    refine ⟨⟨_, (Nat.mul_le_mul_left _ hj).trans (Nat.le_add_right _ _), ?_, nj⟩, ?_⟩
    · have hmul := Nat.mul_le_mul_left (skolemPeriod k) ju
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · intro b
      obtain ⟨m, hm, hbad⟩ := bad b
      have hm' : m ≤ skolemPeriod k * m := by nlinarith
      exact ⟨_, (hm.trans hm').trans (Nat.le_add_right _ _), hbad⟩

theorem windowTests {u : ℕ → ℤ} {S E : ℕ} (h : Alternative u S E) :
    ((∀ m ≤ S + E, 0 ≤ u (0 + m)) ↔ ∀ m, 0 ≤ u m) ∧
    ((∀ m ≤ E, 0 ≤ u (S + m)) ↔ ∀ᶠ m in Filter.atTop, 0 ≤ u m) := by
  rcases h with good | ⟨⟨n, hn, he, hneg⟩, bad⟩
  · constructor
    · refine ⟨?_, fun h m _ => h (0 + m)⟩
      intro hw m
      by_cases hsm : S ≤ m
      · exact good m hsm
      · simpa only [Nat.zero_add] using hw m (by omega)
    · exact ⟨fun _ => Filter.eventually_atTop.mpr ⟨S, good⟩,
        fun _ m _ => good _ (Nat.le_add_right _ _)⟩
  · constructor
    · refine ⟨?_, fun h m _ => h (0 + m)⟩
      intro hw
      have h0 := hw n (by omega)
      rw [Nat.zero_add] at h0
      exact (not_lt_of_ge h0 hneg).elim
    · constructor
      · intro hw
        have h0 := hw (n - S) (by omega)
        rw [Nat.add_sub_of_le hn] at h0
        exact (not_lt_of_ge h0 hneg).elim
      · intro hev
        obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp hev
        obtain ⟨m, hm, hneg'⟩ := bad b
        exact (not_lt_of_ge (hb m hm) hneg').elim

theorem decisions {P : ClassPred} (W : ListFacts) (A : ClassFormExists)
    (D : ClassDichotomyEffective P) :
    PositivityDecisionOn P ∧ UltimatePositivityDecisionOn P := by
  obtain ⟨h, hh, hper, hrec, test⟩ := W
  obtain ⟨L, U, hL, hU, hd⟩ := D
  let S : LIn → ℕ := fun p => skolemPeriod p.1.length * L p.1.length (h p)
  let E : LIn → ℕ := fun p => skolemPeriod p.1.length * (U p.1.length (h p) + 1)
  have hlen : Computable (fun p : LIn => p.1.length) :=
    Primrec.list_length.to_comp.comp Computable.fst
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hadd : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hS : Computable S := hmul.comp (hper.comp hlen) (hL.comp hlen hh)
  have hE : Computable E := hmul.comp (hper.comp hlen)
    (Primrec.succ.to_comp.comp (hU.comp hlen hh))
  obtain ⟨f, hf, hf'⟩ := test (fun _ => 0) (fun p => S p + E p)
    (Computable.const 0) (hadd.comp hS hE)
  obtain ⟨g, hg, hg'⟩ := test S E hS hE
  constructor
  · refine ⟨f, hf, ?_⟩
    intro a init hi hp
    exact (hf' (a, init)).trans (windowTests (toWindow A hd (hrec a init hi) hp)).1
  · refine ⟨g, hg, ?_⟩
    intro a init hi hp
    exact (hg' (a, init)).trans (windowTests (toWindow A hd (hrec a init hi) hp)).2

theorem restrictBounds {P R : ClassPred} (sub : ∀ s β Q, P s β Q → R s β Q)
    (D : ClassDichotomyEffective R) : ClassDichotomyEffective P := by
  obtain ⟨L, U, hL, hU, h⟩ := D
  exact ⟨L, U, hL, hU, fun k H a u hu r hr s β Q hQ hs hp =>
    h k H a u hu r hr s β Q hQ hs (sub s β Q hp)⟩

theorem clause04 (W : ListFacts) (A : ClassFormExists) (D : ClassDichotomyEffective Tame) :
    PositivityStableOrOscillating := by
  have h : ClassDichotomyEffective SO :=
    restrictBounds (fun _ _ _ p => Or.elim p Or.inl (fun q => Or.inr (Or.inl q))) D
  exact ⟨h, decisions W A h⟩

theorem clause05 (W : ListFacts) (A : ClassFormExists) (D : ClassDichotomyEffective Tame) :
    PositivityTame :=
  ⟨D, decisions W A D⟩

-- The degree-zero argument follows W10Skolem.stable_or_osc_of_dominantDegree_zero.
theorem simpleSO (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ)
    (hd : Simple s β Q) : SO s β Q := by
  classical
  change dominantDegree β Q = 0 at hd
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
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval_C, Polynomial.coeff_C_zero]
  by_cases h : ∃ m, dominantLead β Q m < 0
  · exact Or.inr h
  · refine Or.inl ⟨0, ?_⟩
    intro x _ m
    rw [he]
    exact le_of_not_gt (fun hm => h ⟨m, hm⟩)

theorem clause06 (W : ListFacts) (A : ClassFormExists) (h : PositivityStableOrOscillating) :
    PositivitySimpleDominant :=
  decisions W A (restrictBounds simpleSO h.1)

theorem clause07 (W : ListFacts) (C : ClassFormCount) (D : PositivityTame) :
    PositivityOrderFive := by
  obtain ⟨h, _, _, hrec, _⟩ := W
  obtain ⟨f, hf, hpos⟩ := D.2.1
  obtain ⟨g, hg, hult⟩ := D.2.2
  refine ⟨f, g, hf, hg, ?_⟩
  intro a init hi ha
  have hp : ClassesSatisfy Tame a.length (listRecurrence a init) := by
    intro r hr s β Q hQ _
    have hc := C _ _ _ _ (hrec a init hi) r hr s β Q hQ
    refine Or.inr (Or.inr (Or.inl ?_))
    unfold dominantCount
    refine le_trans ?_ (hc.trans ha)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro i _ _
      exact Nat.zero_le _)
  exact ⟨hpos a init hi hp, hult a init hi hp⟩

theorem clause09 (d : PositivitySimpleDominant) (h : simpleListDominant) :
    positivitySimple := by
  obtain ⟨f, hf, spec⟩ := d.1
  exact ⟨f, hf, fun a init ha => spec a init (h a init ha).1 (h a init ha).2⟩

theorem clause10 (d : PositivitySimpleDominant) (h : simpleListDominant) :
    ultimatePositivitySimple := by
  obtain ⟨g, hg, spec⟩ := d.2
  exact ⟨g, hg, fun a init ha => spec a init (h a init ha).1 (h a init ha).2⟩

theorem assemble31 (a : ClassFormExists) (b : ClassFormCount)
    (c : SignThresholdEffective) (d : PositivityStableOrOscillating)
    (e : PositivityTame) (f : PositivitySimpleDominant) (g : PositivityOrderFive)
    (h : simpleListDominant) (i : positivitySimple) (j : ultimatePositivitySimple) :
    SkolemPositivity.Statement :=
  ⟨a, b, c, d, e, f, g, h, i, j⟩

theorem reduce31 (W : ListFacts) (A : Forms) (T : RelativeTail) (P : Phases) :
    SkolemPositivity.Statement := by
  have a := clause01 A
  have b := clause02 A
  have c := clause03 T
  have D := tameBounds c P
  have d := clause04 W a D
  have e := clause05 W a D
  have f := clause06 W a d
  have g := clause07 W b e
  have h := clause08 A W
  exact assemble31 a b c d e f g h (clause09 f h) (clause10 f h)

end Row31

-- Adapted from the W10 Skolem module, lines 17-42, 283-372, 655-834, 1043-1054, 1065-1082.
namespace Row31List
open SkolemPositivity.Arithmetic.Roth.Subspace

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

end Row31List

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Row31
open Row31List
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity

-- Direct list instantiation in the target namespace.
theorem listFactsW10 : ListFacts := by
  refine ⟨inputHeight, inputHeight_primrec.to_comp, skolemPeriod_computable, ?_, ?_⟩
  · intro a init h
    refine ⟨listRecurrence_isLinear a init h.1, h.2, inputHeight_get_left (a, init), ?_⟩
    intro i hi
    rw [listRecurrence_initial a init i (by simpa only [h.1] using hi)]
    exact inputHeight_getD_right (a, init) i
  · intro S B hS hB
    let f : LIn → Bool := fun p =>
      decide (∀ m ≤ B p, 0 ≤ listRecurrence
        p.1 p.2 (S p + m))
    refine ⟨f, window_nonneg_primrec.decide.to_comp.comp ((Computable.id.pair hS).pair hB), ?_⟩
    intro p
    change (decide (∀ m ≤ B p, 0 ≤ listRecurrence
      p.1 p.2 (S p + m)) = true ↔ _)
    rw [decide_eq_true_eq]

theorem reduce31W10 (A : Forms) (T : RelativeTail) (P : Phases) :
    SkolemPositivity.Statement :=
  reduce31 listFactsW10 A T P

end Row31

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Row31
open Polynomial Module Module.End
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity

abbrev SeqC := ℕ → ℂ

def shift : End ℂ SeqC where
  toFun v n := v (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def term (b : ℂ) (q : ℂ[X]) : SeqC := fun n => q.eval (n : ℂ) * b ^ n

lemma term_pow (b : ℂ) (q : ℂ[X]) (d n : ℕ) :
    ((shift - b • 1) ^ d) (term b q) n =
      ((fwdDiff (1 : ℂ))^[d] q.eval) (n : ℂ) * b ^ (n + d) := by
  induction d generalizing n with
  | zero => simp [term]
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((shift - b • 1) ^ d) (term b q) (n + 1) -
      b * ((shift - b • 1) ^ d) (term b q) n = _
    rw [ih, ih, Function.iterate_succ_apply', fwdDiff, Nat.cast_add, Nat.cast_one,
      show n + 1 + d = n + d + 1 by omega, Nat.add_succ, pow_succ]
    ring

lemma term_mem (b : ℂ) (q : ℂ[X]) : term b q ∈ shift.maxGenEigenspace b := by
  refine (mem_maxGenEigenspace ..).mpr ⟨q.natDegree + 1, ?_⟩
  funext n
  rw [term_pow, q.fwdDiff_iter_degree_add_one_eq_zero]
  simp

lemma term_degree {b : ℂ} {q : ℂ[X]} {d : ℕ} (hb : b ≠ 0) (hq : q ≠ 0)
    (h : ((shift - b • 1) ^ d) (term b q) = 0) : q.natDegree < d := by
  by_contra! le
  have hh : ((shift - b • 1) ^ q.natDegree) (term b q) = 0 := by
    rw [← Nat.sub_add_cancel le, pow_add, Module.End.mul_apply, h, map_zero]
  have hx := congrFun hh 0
  rw [term_pow, q.fwdDiff_iter_degree_eq_factorial] at hx
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add] at hx
  exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hq)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (pow_ne_zero _ hb) hx

lemma term_ne {b : ℂ} {q : ℂ[X]} (hb : b ≠ 0) (hq : q ≠ 0) : term b q ≠ 0 := by
  intro he
  exact Nat.not_lt_zero _ (term_degree (d := 0) hb hq (by simpa using he))

lemma term_inj {b : ℂ} (hb : b ≠ 0) : Function.Injective (term b) := by
  intro p q he
  by_contra hn
  apply term_ne hb (sub_ne_zero.mpr hn)
  funext n
  have h := congrFun he n
  simpa [term, sub_mul, sub_eq_zero] using sub_eq_zero.mpr h

lemma unscale (b : ℂ) (v : SeqC) (d n : ℕ) (hb : b ≠ 0) :
    ((fwdDiff (1 : ℕ))^[d] (fun m : ℕ => v m / b ^ m)) n =
    ((shift - b • 1) ^ d) v n / b ^ (n + d) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, pow_succ', Module.End.mul_apply]
    change _ = (((shift - b • 1) ^ d) v (n + 1) -
      b * ((shift - b • 1) ^ d) v n) / _
    rw [show n + 1 + d = n + d + 1 by omega, Nat.add_succ, pow_succ]
    field_simp
    ring

lemma term_exists {b : ℂ} (hb : b ≠ 0) {v : SeqC} (hv : v ∈ shift.maxGenEigenspace b) :
    ∃ q : ℂ[X], term b q = v := by
  obtain ⟨d, hd⟩ := (mem_maxGenEigenspace ..).mp hv
  let w : SeqC := fun n => v n / b ^ n
  let c := fun i : ℕ => (fwdDiff (1 : ℕ))^[i] w 0
  have hc (i : ℕ) (hi : d ≤ i) : c i = 0 := by
    have hh : ((shift - b • 1) ^ i) v = 0 := by
      rw [← Nat.sub_add_cancel hi, pow_add, Module.End.mul_apply, hd, map_zero]
    unfold c w
    rw [unscale b v i 0 hb, hh]
    simp
  refine ⟨∑ i ∈ Finset.range d, C (c i / (i.factorial : ℂ)) * descPochhammer ℂ i, ?_⟩
  funext n
  have hnew : w n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * c i := by
    simpa [c, nsmul_eq_mul] using shift_eq_sum_fwdDiff_iter 1 w n 0
  have htr : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * c i) =
      ∑ i ∈ Finset.range d, (n.choose i : ℂ) * c i := by
    apply Finset.sum_congr_of_eq_on_inter
    · intro i _ hi
      simp [hc i (by simpa using hi)]
    · intro i _ hi
      simp [Nat.choose_eq_zero_of_lt (by simpa using hi : n < i)]
    · intros; rfl
  unfold term
  rw [← eq_div_iff (pow_ne_zero _ hb)]
  change _ = w n
  rw [hnew, htr, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div ℂ]
  ring

end Row31
end

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Row31
open Polynomial Module Module.End
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity

section Linear
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (T : End ℂ V) (L : V →ₗ[ℂ] SeqC) (hL : ∀ x, L (T x) = shift (L x))
include hL

lemma trans_pow (b : ℂ) (x : V) (k : ℕ) :
    L (((T - b • 1) ^ k) x) = ((shift - b • 1) ^ k) (L x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul, hL, ih]

lemma trans_mem (b : ℂ) (x : V) (hx : x ∈ T.maxGenEigenspace b) :
    L x ∈ shift.maxGenEigenspace b := by
  obtain ⟨n, hn⟩ := (mem_maxGenEigenspace ..).mp hx
  exact (mem_maxGenEigenspace ..).mpr ⟨n, by rw [← trans_pow T L hL, hn, map_zero]⟩

variable [FiniteDimensional ℂ V]

lemma decomp (hinj : Function.Injective T) (v : V) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
      L v = ∑ i, term (β i) (Q i) ∧
      ∀ i, ∃ x ∈ T.maxGenEigenspace (β i), L x = term (β i) (Q i) := by
  classical
  have hv : v ∈ ⨆ b : ℂ, T.maxGenEigenspace b := by
    rw [iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top
  obtain ⟨S, hS⟩ := Submodule.exists_finset_of_mem_iSup _ hv
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hS
  let D := S.filter fun b => L (y b) ≠ 0
  have hn (b : D) : L (y b) ≠ 0 := (Finset.mem_filter.mp b.2).2
  have hb (b : D) : (b : ℂ) ≠ 0 := by
    intro he
    obtain ⟨k, hk⟩ := (mem_maxGenEigenspace ..).mp (y b).property
    have hx : (T ^ k) (y b) = 0 := by simpa only [he, zero_smul, sub_zero] using hk
    have hi : Function.Injective (⇑(T ^ k)) := by
      rw [Module.End.coe_pow]; exact hinj.iterate k
    exact hn b (by rw [hi (hx.trans (map_zero _).symm), map_zero])
  have hq (b : D) : ∃ q, term b q = L (y b) :=
    term_exists (hb b) (trans_mem T L hL _ _ (y b).property)
  choose Q hQ using hq
  let e := (Fintype.equivFin D).symm
  refine ⟨_, fun i => (e i : ℂ), fun i => Q (e i),
    fun _ _ h => e.injective (Subtype.ext h), fun i => hb (e i), ?_, ?_, ?_⟩
  · intro i h
    change Q (e i) = 0 at h
    apply hn (e i)
    rw [← hQ, h]
    funext n
    simp [term]
  · have hsum : ∑ b ∈ D, L (y b) = L v := by
      rw [← hy, map_sum]
      exact Finset.sum_subset (Finset.filter_subset _ _) (by
        intro b h he; by_contra h'; exact he (Finset.mem_filter.mpr ⟨h, h'⟩))
    symm
    calc
      _ = ∑ b : D, L (y b) := Fintype.sum_equiv e _ _ (fun i => hQ (e i))
      _ = ∑ b ∈ D, L (y b) := Finset.sum_attach D (fun b => L (y b))
      _ = _ := hsum
  · exact fun i => ⟨_, (y (e i)).property, (hQ (e i)).symm⟩

lemma component_bound {b : ℂ} {q : ℂ[X]} (hb : b ≠ 0) (hq : q ≠ 0)
    (x : V) (hx : x ∈ T.maxGenEigenspace b) (he : L x = term b q) :
    q.natDegree + 1 ≤ finrank ℂ (T.maxGenEigenspace b) ∧
    (T.IsSemisimple → q.natDegree = 0) := by
  let D : End ℂ V := T - b • 1
  let U := T.maxGenEigenspace b
  have hi : ∀ x ∈ U, D x ∈ U := by
    intro y hy
    exact U.sub_mem (mapsTo_maxGenEigenspace_of_comm (Commute.refl T) b hy) (U.smul_mem _ hy)
  have lift (n : ℕ) : (D.restrict hi ^ n) ⟨x, hx⟩ = 0 ↔ (D ^ n) x = 0 := by
    rw [Module.End.pow_restrict n hi, ← Subtype.val_inj]
    rfl
  constructor
  · obtain ⟨k, hk⟩ := (mem_maxGenEigenspace ..).mp hx
    have h := ker_pow_le_ker_pow_finrank (D.restrict hi) k
      (LinearMap.mem_ker.mpr ((lift k).mpr hk))
    have h' := (lift _).mp (LinearMap.mem_ker.mp h)
    apply term_degree hb hq
    rw [← he, ← trans_pow T L hL, h', map_zero]
  · intro hs
    rw [hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hx
    have hn : q.natDegree < 1 := by
      apply term_degree hb hq
      rw [← he, ← trans_pow T L hL, pow_one, LinearMap.sub_apply,
        mem_eigenspace_iff.mp hx, LinearMap.smul_apply, Module.End.one_apply, sub_self, map_zero]
    omega

omit hL in
lemma sum_dim {s : ℕ} {β : Fin s → ℂ} (hβ : Function.Injective β) :
    ∑ i, finrank ℂ (T.maxGenEigenspace (β i)) ≤ finrank ℂ V := by
  let U := fun i => T.maxGenEigenspace (β i)
  let A : (∀ i, U i) →ₗ[ℂ] V :=
    { toFun := fun v => ∑ i, (v i : V)
      map_add' := by intro v w; simp [Finset.sum_add_distrib]
      map_smul' := by intro c v; simp [Finset.smul_sum] }
  have hi : Function.Injective A := by
    intro v w h
    have hind : iSupIndep U := T.independent_maxGenEigenspace.comp hβ
    have he := (iSupIndep_iff_finsetSum_eq_imp_eq U).mp hind Finset.univ
      (fun i => (v i : V)) (fun i => (w i : V))
      (fun i _ => ⟨(v i).property, (w i).property⟩) h
    funext i
    exact Subtype.ext (he i (Finset.mem_univ _))
  simpa [Module.finrank_pi_fintype, U] using LinearMap.finrank_le_finrank_of_injective hi

end Linear
end Row31
end

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Row31
open Polynomial Module Module.End
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity

def others (b : ℂ) : Submodule ℂ SeqC := ⨆ c : ℂ, ⨆ _ : c ≠ b, shift.maxGenEigenspace c

lemma separate {b : ℂ} {v w : SeqC} (hv : v ∈ shift.maxGenEigenspace b)
    (hw : w ∈ shift.maxGenEigenspace b) (hd : v - w ∈ others b) : v = w :=
  sub_eq_zero.mp (Submodule.disjoint_def.mp (shift.independent_maxGenEigenspace b) _
    ((shift.maxGenEigenspace b).sub_mem hv hw) hd)

lemma rest {s : ℕ} {β : Fin s → ℂ} (hβ : Function.Injective β) (Q : Fin s → ℂ[X]) (i : Fin s) :
    (∑ j, term (β j) (Q j)) - term (β i) (Q i) ∈ others (β i) := by
  classical
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  apply Submodule.sum_mem
  intro j hj
  have h : β j ≠ β i := hβ.ne (Finset.mem_erase.mp hj).1
  exact (le_iSup₂_of_le (β j) h le_rfl : shift.maxGenEigenspace (β j) ≤ others (β i))
    (term_mem _ _)

lemma match_term {s t : ℕ} {β : Fin s → ℂ} {γ : Fin t → ℂ}
    {Q : Fin s → ℂ[X]} {R : Fin t → ℂ[X]}
    (hβ : Function.Injective β) (hγ : Function.Injective γ)
    (hs : ∑ i, term (β i) (Q i) = ∑ j, term (γ j) (R j))
    (i : Fin s) (hb : β i ≠ 0) (hq : Q i ≠ 0) :
    ∃ j, β i = γ j ∧ Q i = R j := by
  have h1 := rest hβ Q i
  rw [hs] at h1
  have hex : ∃ j, γ j = β i := by
    by_contra! hn
    have h2 : ∑ j, term (γ j) (R j) ∈ others (β i) := by
      apply Submodule.sum_mem
      intro j _
      exact (le_iSup₂_of_le (γ j) (hn j) le_rfl : shift.maxGenEigenspace (γ j) ≤ others (β i))
        (term_mem _ _)
    apply term_ne hb hq
    apply separate (term_mem _ _) (Submodule.zero_mem _)
    simpa using (others (β i)).sub_mem h2 h1
  obtain ⟨j, hj⟩ := hex
  have h2 := rest hγ R j
  rw [hj] at h2
  refine ⟨j, hj.symm, term_inj hb ?_⟩
  apply separate (term_mem _ _) (term_mem _ _)
  simpa using (others (β i)).sub_mem h2 h1

lemma unique_form {s t : ℕ} {u : ℕ → ℤ} {l r : ℕ}
    {β : Fin s → ℂ} {γ : Fin t → ℂ} {Q : Fin s → ℂ[X]} {R : Fin t → ℂ[X]}
    (h : IsClassForm u l r β Q) (g : IsClassForm u l r γ R) :
    ∃ e : Fin s ≃ Fin t, ∀ i, β i = γ (e i) ∧ Q i = R (e i) := by
  have hs : ∑ i, term (β i) (Q i) = ∑ j, term (γ j) (R j) := by
    funext n
    simp only [Finset.sum_apply]
    exact (h.2.2.2 n).symm.trans (g.2.2.2 n)
  choose e he using fun i => match_term h.1 g.1 hs i (h.2.1 i) (h.2.2.1 i)
  have hi : Function.Injective e := by
    intro i j hij
    exact h.1 ((he i).1.trans ((congrArg γ hij).trans (he j).1.symm))
  have hu : Function.Surjective e := by
    intro j
    obtain ⟨i, hi, _⟩ := match_term g.1 h.1 hs.symm j (g.2.1 j) (g.2.2.1 j)
    exact ⟨i, g.1 ((he i).1.symm.trans hi.symm)⟩
  exact ⟨Equiv.ofBijective e ⟨hi, hu⟩, he⟩

def recC {k : ℕ} (a : Fin k → ℤ) : LinearRecurrence ℂ := ⟨k, fun i => a i⟩

def step (E : LinearRecurrence ℂ) : End ℂ E.solSpace where
  toFun v := ⟨fun n => v.val (n+1), by
    intro n
    simpa only [Nat.add_right_comm n _ 1] using
      (show E.IsSolution v.val from v.property) (n+1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma step_pow (E : LinearRecurrence ℂ) (v : E.solSpace) (k n : ℕ) :
    ((step E ^ k) v).val n = v.val (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((step E ^ k) v).val (n + 1) = _
    rw [ih, Nat.add_right_comm n 1 k, Nat.add_assoc]

lemma annihilator {k : ℕ} (a : Fin k → ℤ) :
    aeval (step (recC a)) ((recurrenceCharPoly a).map (algebraMap ℚ ℂ)) = 0 := by
  ext v n
  simp only [recurrenceCharPoly, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, map_sub, map_pow, aeval_X,
    map_sum, map_mul, aeval_C, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.sum_apply, Module.algebraMap_end_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    Submodule.coe_sum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    step_pow, smul_eq_mul, LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply, sub_eq_zero]
  change v.val (n + k) = ∑ i : Fin k, algebraMap ℚ ℂ (a i : ℚ) * v.val (n + (i : ℕ))
  simp only [map_intCast]
  exact (show (recC a).IsSolution v.val from v.property) n

lemma step_inj {k : ℕ} (a : Fin k → ℤ) (ha : (recurrenceCharPoly a).coeff 0 ≠ 0) :
    Function.Injective (step (recC a)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  have he : step (recC a) v = (0 : ℂ) • v := by rw [h, zero_smul]
  have hv := aeval_apply_of_mem_apply_eq_smul (p := (recurrenceCharPoly a).map
    (algebraMap ℚ ℂ)) he
  rw [annihilator, LinearMap.zero_apply, ← coeff_zero_eq_eval_zero, coeff_map] at hv
  exact (smul_eq_zero.mp hv.symm).resolve_left ((map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr ha)

def readout (E : LinearRecurrence ℂ) (l r : ℕ) : E.solSpace →ₗ[ℂ] SeqC where
  toFun v m := v.val (l * m + r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forms_proved : Forms := by
  intro k H a u hu r _
  let E := recC a
  let _ : FiniteDimensional ℂ E.solSpace := Module.Finite.of_basis E.basis
  have dim : finrank ℂ E.solSpace = k := by
    rw [E.toInit.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    rfl
  have sol : E.IsSolution (fun n => (u n : ℂ)) := by
    intro n
    change (u (n+k) : ℂ) = ∑ i : Fin k, (a i : ℂ) * (u (n+i) : ℂ)
    rw [hu.1 n, Int.cast_sum]
    simp
  let v : E.solSpace := ⟨fun n => (u n : ℂ), sol⟩
  let l := skolemPeriod k
  let T := step E ^ l
  let L := readout E l r
  have hL : ∀ x, L (T x) = shift (L x) := by
    intro x
    funext n
    change ((step E ^ l) x).val (l * n + r) = x.val (l * (n+1) + r)
    rw [step_pow, Nat.mul_add, Nat.mul_one, Nat.add_right_comm]
  have hinj : Function.Injective T := by
    unfold T
    rw [Module.End.coe_pow]
    exact (step_inj a hu.2.1).iterate _
  obtain ⟨s, β, Q, hi, hb, hq, he, hx⟩ := decomp T L hL hinj v
  have hform : IsClassForm u l r β Q := by
    refine ⟨hi, hb, hq, ?_⟩
    intro n
    have h := congrFun he n
    rw [Finset.sum_apply] at h
    exact h
  have bd (i : Fin s) := component_bound T L hL (hb i) (hq i)
    (hx i).choose (hx i).choose_spec.1 (hx i).choose_spec.2
  refine ⟨s, β, Q, hform, ?_, ?_, fun _ _ _ h => unique_form h hform⟩
  · exact (Finset.sum_le_sum fun i _ => (bd i).1).trans ((sum_dim T hi).trans_eq dim)
  · intro hs i
    apply (bd i).2
    exact (isSemisimple_of_squarefree_aeval_eq_zero hs.map.squarefree (annihilator a)).pow l

end Row31
end

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 1000

namespace Row31
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

-- [trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct]
def EVSpec : Prop :=
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Solvers.Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C

def UniformOnCodes (f : Input →. Cut × ℤ) : Prop :=
  ∀ u (P : Solvers.Problem) (α : P.K), P.Encoded α u →
    ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C

-- Turn the single program into the relative-error cutoff by constructing
-- the encodings, proving termination and removing lower-dimensional cuts.
def EVTailPort : Prop :=
  ∀ f : Input →. Cut × ℤ, Partrec f → UniformOnCodes f → RelativeTail

theorem fromEV31 (W : ListFacts) (A : Forms) (P : Phases) (tail : EVTailPort) :
    EVSpec → SkolemPositivity.Statement := by
  rintro ⟨f, hf, h⟩
  exact reduce31 W A (tail f hf h) P

end Row31

namespace Row31
open SkolemPositivity.Arithmetic.Roth.Positivity

theorem classFormExists : ClassFormExists := clause01 forms_proved
theorem classFormCount : ClassFormCount := clause02 forms_proved
theorem simpleList : simpleListDominant := clause08 forms_proved listFactsW10

end Row31

noncomputable section
namespace Row31
open Polynomial Filter
open scoped Topology
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity

/-- A simultaneous, unbounded sequence of returns, without an independence hypothesis. -/
lemma power_returns {ι : Type} [Fintype ι] (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (j : ℕ) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ i, Tendsto (fun n => u i ^ m n) atTop (𝓝 (u i ^ j)) := by
  let x : ℕ → ι → ℂ := fun n i => u i ^ n
  have hmem (n : ℕ) : x n ∈ Set.univ.pi (fun _ => Metric.sphere (0 : ℂ) 1) := by
    intro i _
    simp [x, norm_pow, hu]
  obtain ⟨a,ha,p,hp,h⟩ := (isCompact_univ_pi fun _ => isCompact_sphere _ _).tendsto_subseq hmem
  let m := fun n => (p (n+n) - p n) + j
  refine ⟨m, tendsto_atTop_mono (f := id) (fun n => ?_) tendsto_id, ?_⟩
  · have := hp.add_le_nat n n
    unfold m id
    omega
  intro i
  have hn : a i ≠ 0 := Metric.ne_of_mem_sphere (ha i (Set.mem_univ i)) one_ne_zero
  have hi : Tendsto (fun n => u i ^ p n) atTop (𝓝 (a i)) := tendsto_pi_nhds.mp h i
  have h₂ := hi.comp (tendsto_atTop_mono (f := id) (g := fun n : ℕ => n+n)
    (fun n => Nat.le_add_right n n) tendsto_id)
  have hh := (h₂.div hi hn).mul_const (u i ^ j)
  rw [div_self hn, one_mul] at hh
  apply hh.congr'
  filter_upwards with n
  have hn' : u i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  simp only [m, Pi.mul_apply, Pi.inv_apply, Function.comp_apply, pow_add _ (_ - _), pow_sub₀ _ hn'
    (hp.monotone (Nat.le_add_right n n)), div_eq_mul_inv]

lemma polynomial_limit (q : ℂ[X]) (d : ℕ) (hd : q.natDegree ≤ d) :
    Tendsto (fun m : ℕ => q.eval (m : ℂ) / (m : ℂ)^d) atTop (𝓝 (q.coeff d)) := by
  let c := fun i n : ℕ => q.coeff i * ((n : ℂ)⁻¹)^(d-i)
  have hl (i : ℕ) (hi : i ∈ Finset.range d) : Tendsto (c i) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow (d-i)
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne'] at h
    simpa [c] using h.const_mul (q.coeff i)
  have ht := (tendsto_finsetSum (Finset.range d) hl).add_const (q.coeff d)
  simp only [Finset.sum_const_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [q.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range_succ,
    add_div, Finset.sum_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hn0)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold c
  rw [inv_pow_sub₀ hn0 (Finset.mem_range.mp hi).le, div_eq_mul_inv]
  ring

lemma rho_pos {s : ℕ} {β : Fin s → ℂ} (hs : 0 < s) (hb : ∀ i, β i ≠ 0) :
    0 < dominantModulus β := by
  let i : Fin s := ⟨0, hs⟩
  have h : ‖β i‖ ≤ dominantModulus β :=
    Finset.le_sup (f := fun j => ‖β j‖₊) (Finset.mem_univ i)
  exact (norm_pos_iff.mpr (hb i)).trans_le h

lemma decay (q : ℂ[X]) (b : ℂ) (hb : ‖b‖ < 1) (d : ℕ) :
    Tendsto (fun n : ℕ => q.eval (n : ℂ) / (n : ℂ)^d * b^n) atTop (𝓝 0) := by
  have h (k : ℕ) (_ : k ∈ Finset.range (q.natDegree + 1)) :
      Tendsto (fun n : ℕ => q.coeff k * (n : ℂ)^k * b^n) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (n : ℂ)^k * b^n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_mul, norm_pow, Complex.norm_natCast] using
        tendsto_pow_const_mul_const_pow_of_lt_one k (norm_nonneg _) hb
    simpa only [mul_zero, mul_assoc] using hp.const_mul (q.coeff k)
  have hl := (tendsto_finsetSum _ h).mul ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow d)
  simp only [Finset.sum_const_zero, zero_mul] at hl
  apply hl.congr'
  filter_upwards with n
  rw [q.eval_eq_sum_range, ← Finset.sum_mul, inv_pow]
  ring

/-- Arbitrarily late negative values persist if one adds any subdominant terms. -/
lemma negative_on {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hs : 0 < s) (hb : ∀ i, β i ≠ 0) (ho : IsOscillatingClass β Q)
    (J : Finset (Fin s)) (hJ : dominantIndices β ⊆ J) :
    ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      (∑ i ∈ J, (Q i).eval ((m : ℝ) : ℂ) * β i ^ m).re < 0 := by
  classical
  obtain ⟨j, hj⟩ := ho
  let R := dominantModulus β
  let d := dominantDegree β Q
  have hr : 0 < R := rho_pos hs hb
  have hr' : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let S := dominantIndices β
  let u := fun i : S => β i / (R : ℂ)
  have hu (i : S) : ‖u i‖ = 1 := by
    have h : ‖β i‖ = R := (Finset.mem_filter.mp i.property).2
    simp [u, h, abs_of_pos hr, hr.ne']
  obtain ⟨m,hm,hlim⟩ := power_returns u hu j
  let g := fun (i : Fin s) (n : ℕ) =>
    ((Q i).eval (m n : ℂ) / (m n : ℂ)^d) * ((β i / (R : ℂ))^(m n) * (R : ℂ)^j)
  have hg (i : Fin s) (hi : i ∈ S) :
      Tendsto (g i) atTop (𝓝 ((Q i).coeff d * β i ^ j)) := by
    have hd : (Q i).natDegree ≤ d := Finset.le_sup (f := fun k => (Q k).natDegree) hi
    have h := ((polynomial_limit (Q i) d hd).comp hm).mul ((hlim ⟨i,hi⟩).mul_const ((R : ℂ)^j))
    simpa only [g, u, Function.comp_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr')] using h
  have hsub (i : Fin s) (hi : i ∈ J \ S) : Tendsto (g i) atTop (𝓝 0) := by
    have hle : ‖β i‖ ≤ R := Finset.le_sup (f := fun j => ‖β j‖₊) (Finset.mem_univ i)
    have hlt : ‖β i‖ < R := lt_of_le_of_ne hle (fun he =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i,he⟩))
    have hdiv : ‖β i / (R : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
      exact hlt
    simpa only [g, Function.comp_def, mul_assoc, zero_mul] using
      ((decay (Q i) _ hdiv d).comp hm).mul_const ((R : ℂ)^j)
  have ht := (tendsto_finsetSum S hg).add (tendsto_finsetSum (J \ S) hsub)
  simp only [Finset.sum_const_zero, add_zero] at ht
  have hl := (Complex.continuous_re.tendsto _).comp ht
  intro M
  obtain ⟨n, hn, hn', hn''⟩ := ((hl.eventually (gt_mem_nhds hj)).and
    ((hm.eventually (eventually_ge_atTop M)).and (hm.eventually (eventually_gt_atTop 0)))).exists
  refine ⟨m n, hn', ?_⟩
  change ((∑ i ∈ S, g i n) + ∑ i ∈ J \ S, g i n).re < 0 at hn
  rw [add_comm, Finset.sum_sdiff (show S ⊆ J from hJ)] at hn
  let K := R^j / ((m n : ℝ)^d * R^(m n))
  have hK : 0 < K := by unfold K; positivity
  have he : ∑ i ∈ J, g i n =
      (∑ i ∈ J, (Q i).eval ((m n : ℝ) : ℂ) * β i ^ (m n)) * (K : ℂ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold g K
    push_cast
    rw [div_pow]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hn
  exact neg_of_mul_neg_left hn hK.le

theorem negative_returns {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hs : 0 < s) (hb : ∀ i, β i ≠ 0) (ho : IsOscillatingClass β Q) :
    ∀ M : ℕ, ∃ m, M ≤ m ∧ dominantPart β Q m m < 0 :=
  negative_on hs hb ho _ (Finset.Subset.refl _)

/-- A negative leading phase forces arbitrarily late negative integer values. -/
theorem oscillating_negative {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    {u₀ : ℕ → ℤ} {L r : ℕ} (cf : IsClassForm u₀ L r β Q)
    (hs : 0 < s) (ho : IsOscillatingClass β Q) :
    ∀ M : ℕ, ∃ m, M ≤ m ∧ u₀ (L * m + r) < 0 := by
  intro M
  obtain ⟨m,hm,hn⟩ := negative_on hs cf.2.1 ho _ (Finset.subset_univ _) M
  refine ⟨m,hm,?_⟩
  have heval : (∑ i, (Q i).eval ((m : ℝ) : ℂ) * β i ^ (m)) =
      (u₀ (L * m + r) : ℂ) := by
    rw [cf.2.2.2]
    simp only [expPolySum, Complex.ofReal_natCast]
  rw [heval, Complex.intCast_re] at hn
  exact_mod_cast hn

open scoped ComplexConjugate

/-- Uniqueness forces the dominant sum to be real for every real argument. -/
theorem dominant_real {s : ℕ} {u : ℕ → ℤ} {l r : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (h : IsClassForm u l r β Q) (x : ℝ) (m : ℕ) :
    (dominantPart β Q x m : ℂ) =
      ∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m := by
  let σ : ℂ →+* ℂ := starRingEnd ℂ
  have hs : Function.Injective σ := σ.injective
  have hd (z : ℂ) (hz : σ z = z) (p : ℂ[X]) :
      (p.map σ).eval z = σ (p.eval z) := by
    simpa only [hz] using p.eval_map_apply σ z
  have hc : IsClassForm u l r (fun i => σ (β i)) (fun i => (Q i).map σ) := by
    refine ⟨hs.comp h.1, fun i => (map_ne_zero_iff σ hs).mpr (h.2.1 i), ?_, ?_⟩
    · exact fun i => (Polynomial.map_ne_zero_iff hs).mpr (h.2.2.1 i)
    intro n
    have hh := congrArg σ (h.2.2.2 n)
    simp only [expPolySum, map_intCast, map_sum, map_mul, map_pow] at hh
    simpa only [expPolySum, hd (n : ℂ) (map_natCast σ n)] using hh
  obtain ⟨e,he⟩ := unique_form hc h
  unfold dominantPart
  apply Complex.conj_eq_iff_re.mp
  change σ _ = _
  rw [map_sum]
  apply Finset.sum_equiv e
  · intro i
    have hn : ‖β (e i)‖ = ‖β i‖ := by
      rw [← (he i).1]
      exact Complex.norm_conj _
    simp [dominantIndices, hn]
  intro i _
  have hx : σ (x : ℂ) = x := Complex.conj_ofReal x
  rw [map_mul, map_pow, ← hd _ hx, (he i).1, (he i).2]

/-- The oscillating case now needs just one bounded witness. -/
def BoundedPhases : Prop :=
  ∀ F : Cutoff, Computable₂ F → ∃ L U : Cutoff, Computable₂ L ∧ Computable₂ U ∧
    (∀ k H, F k H ≤ L k H) ∧
    ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u →
    ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ),
    IsClassForm u (skolemPeriod k) r β Q → 0 < s → IsTameClass β Q →
      (∀ m : ℕ, L k H ≤ m → 0 ≤ dominantPart β Q m m) ∨
      ((∃ m : ℕ, L k H ≤ m ∧ m ≤ U k H ∧ dominantPart β Q m m < 0) ∧
       (¬ IsOscillatingClass β Q → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ dominantPart β Q m m < 0))

theorem phases_of_bounded (bp : BoundedPhases) : Phases := by
  intro F hF
  obtain ⟨L,U,hL,hU,hFL,h⟩ := bp F hF
  refine ⟨L,U,hL,hU,hFL,?_⟩
  intro k H a u hu r hr s β Q hQ hs ht
  rcases h k H a u hu r hr s β Q hQ hs ht with good | ⟨w,hbad⟩
  · exact Or.inl good
  refine Or.inr ⟨w,?_⟩
  by_cases ho : IsOscillatingClass β Q
  · exact negative_returns hs hQ.2.1 ho
  exact hbad ho

theorem fromTrusted (tail : EVTailPort) (ph : BoundedPhases) : SkolemPositivity.Statement :=
  fromEV31 listFactsW10 forms_proved (phases_of_bounded ph) tail
    (OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct : EVSpec)

end Row31
end

#print axioms Row31.forms_proved
#print axioms Row31.classFormExists
#print axioms Row31.classFormCount
#print axioms Row31.simpleList
#print axioms Row31.fromTrusted
#print axioms OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct
#print axioms Row31.dominant_real
#print axioms Row31.negative_returns
#print axioms Row31.oscillating_negative
