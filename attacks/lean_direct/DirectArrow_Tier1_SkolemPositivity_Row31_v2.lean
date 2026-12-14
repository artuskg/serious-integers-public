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

end Row31
set_option maxHeartbeats 2400000

/- Wave 21. Finite data, uniform bounds and two effective reductions. -/
namespace Row31
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Row31List Encodable Polynomial

abbrev Datum := LIn × ℕ

def dataOf {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) (r : ℕ) : Datum :=
  ((List.ofFn a, List.ofFn fun i : Fin k => u i), r)

def value (d : Datum) (m : ℕ) : ℤ :=
  listRecurrence d.1.1 d.1.2 (skolemPeriod d.1.1.length * m + d.2)

theorem value_comp : Computable₂ value :=
  listRecurrence_primrec.to_comp.comp (Computable.fst.comp Computable.fst)
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp
        (skolemPeriod_computable.comp (Computable.list_length.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst)))) Computable.snd)
      (Computable.snd.comp Computable.fst))

lemma ofFn_aux {k : ℕ} (b w : List ℤ) (hb : b.length = k) (hw : w.length = k) :
    IsLinearRecurrence (fun i : Fin k => b.get (i.cast hb.symm)) (listRecurrence b w) := by
  subst k
  exact listRecurrence_isLinear b w hw

theorem value_dataOf {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsLinearRecurrence a u) (r m : ℕ) :
    value (dataOf a u r) m = u (skolemPeriod k * m + r) := by
  let b := List.ofFn a
  let w := List.ofFn fun i : Fin k => u i
  have hb : b.length = k := List.length_ofFn
  have hw : w.length = k := List.length_ofFn
  have hv : IsLinearRecurrence a (listRecurrence b w) := by
    have h := ofFn_aux b w hb hw
    simpa [b, List.get_eq_getElem] using h
  have eq (n : ℕ) : listRecurrence b w n = u n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < k
      · rw [listRecurrence_initial _ _ _ (hn.trans_eq hw.symm)]
        simp [w, hn]
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
      rw [hv, hu]
      exact Finset.sum_congr rfl fun i _ => by rw [ih _ (Nat.add_lt_add_left i.isLt _)]
  change listRecurrence b w (skolemPeriod b.length * m + r) = _
  rw [hb, eq]

/-- A deliberately loose, primitive recursive bound on the *codes*, not just
the number of strings. Scanning these codes may include invalid data. -/
def listCap (H k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ n => Nat.succ (Nat.pair (2*H+1) n)) k

def boxCap (k H : ℕ) : ℕ :=
  Nat.pair (Nat.pair (listCap H k) (listCap H k)) (skolemPeriod k)

lemma pair_mono {a b c d : ℕ} (h : a ≤ c) (j : b ≤ d) : Nat.pair a b ≤ Nat.pair c d :=
  (show StrictMono (fun n => Nat.pair n b) from fun _ _ => Nat.pair_lt_pair_left b).monotone h
    |>.trans ((show StrictMono (Nat.pair c) from fun _ _ => Nat.pair_lt_pair_right c).monotone j)

lemma encode_bounded (H : ℕ) (l : List ℤ) (h : ∀ z ∈ l, |z| ≤ (H : ℤ)) :
    encode l ≤ listCap H l.length := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih =>
    refine Nat.succ_le_succ (pair_mono ?_ (ih fun w hw => h w (List.mem_cons_of_mem z hw)))
    have hz := h z List.mem_cons_self
    have hn : z.natAbs ≤ H := by
      exact_mod_cast (show (z.natAbs : ℤ) ≤ H by simpa using hz)
    cases z with
    | ofNat n => change n ≤ H at hn; change 2*n ≤ 2*H+1; omega
    | negSucc n => change 2*n+1 ≤ 2*H+1; omega

theorem boxCap_comp : Computable₂ boxCap := by
  have h : Primrec₂ listCap :=
    Primrec.nat_rec (Primrec.const 0)
      (Primrec.succ.comp (Primrec₂.natPair.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
          (Primrec.const 1)) (Primrec.snd.comp Primrec.snd))).to₂
  have b := h.comp (Primrec.snd (α := ℕ) (β := ℕ)) Primrec.fst
  exact (Primrec₂.natPair.comp (Primrec₂.natPair.comp b b)
    (skolemPeriod_primrec.comp Primrec.fst)).to_comp

theorem data_le {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (hu : IsRecurrence k H a u)
    {r : ℕ} (hr : r < skolemPeriod k) : encode (dataOf a u r) ≤ boxCap k H := by
  refine pair_mono (pair_mono ?_ ?_) hr.le
  · have h := encode_bounded H (List.ofFn a) (by
      intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact hu.2.2.1 i)
    rwa [List.length_ofFn] at h
  · have h := encode_bounded H (List.ofFn fun i : Fin k => u i) (by
      intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact hu.2.2.2 i i.isLt)
    rwa [List.length_ofFn] at h

def readData (i : ℕ) : Datum := (decode (α := Datum) i).getD default

def sweep (g : ℕ → Datum → ℕ) (x n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) x (fun i acc => max acc (g x (readData i))) n

lemma sweep_comp {g : ℕ → Datum → ℕ} (hg : Computable₂ g) : Computable₂ (sweep g) := by
  have hd : Computable readData := Computable.option_getD Computable.decode (Computable.const _)
  exact Computable.nat_rec Computable.snd Computable.fst
    (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.fst)
        (hd.comp (Computable.fst.comp Computable.snd)))).to₂

lemma sweep_spec (g : ℕ → Datum → ℕ) (x n : ℕ) :
    x ≤ sweep g x n ∧ ∀ i < n, g x (readData i) ≤ sweep g x n := by
  induction n with
  | zero => exact ⟨le_rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    change x ≤ max (sweep g x n) (g x (readData n)) ∧
      ∀ i < n+1, g x (readData i) ≤ max (sweep g x n) (g x (readData n))
    refine ⟨ih.1.trans (le_max_left _ _), fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h
    · exact le_max_right _ _
    · exact (ih.2 i h).trans (le_max_left _ _)

def aggregate (g : ℕ → Datum → ℕ) (F : Cutoff) : Cutoff :=
  fun k H => sweep g (F k H) (boxCap k H + 1)

lemma aggregate_comp {g : ℕ → Datum → ℕ} (hg : Computable₂ g)
    {F : Cutoff} (hF : Computable₂ F) : Computable₂ (aggregate g F) :=
  (sweep_comp hg).comp hF (Computable.succ.comp boxCap_comp)

lemma aggregate_ge (g : ℕ → Datum → ℕ) (F : Cutoff) (k H : ℕ) :
    F k H ≤ aggregate g F k H := (sweep_spec g _ _).1

theorem aggregate_spec (g : ℕ → Datum → ℕ) (F : Cutoff)
    {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (hu : IsRecurrence k H a u)
    {r : ℕ} (hr : r < skolemPeriod k) :
    g (F k H) (dataOf a u r) ≤ aggregate g F k H := by
  have h := (sweep_spec g (F k H) (boxCap k H + 1)).2 _ (Nat.lt_succ_of_le (data_le hu hr))
  simpa only [aggregate, readData, Encodable.encodek, Option.getD_some] using h

/-- Valid, nonempty presentations. This is a specification, never a runtime test. -/
def Presented (d : Datum) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) (r : ℕ),
    IsRecurrence k H a u ∧ r < skolemPeriod k ∧ d = dataOf a u r ∧
    IsClassForm u (skolemPeriod k) r β Q ∧ 0 < s

theorem presented_pos {d : Datum} {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hd : Presented d β Q) : 0 < d.1.1.length := by
  obtain ⟨k,H,a,u,r,hu,hr,rfl,hq,hs⟩ := hd
  have hi : 0 < ∑ i, ((Q i).natDegree + 1) :=
    Finset.sum_pos (fun i _ => Nat.succ_pos _) ⟨⟨0,hs⟩,Finset.mem_univ _⟩
  simpa only [dataOf, List.length_ofFn] using hi.trans_le (classFormCount k H a u hu r hr s β Q hq)

open Real

/-- Good reduced approximants with arbitrarily large denominator. -/
lemma large_approximant {ξ : ℝ} (hi : Irrational ξ) (N : ℕ) :
    ∃ q : ℚ, N < q.den ∧ |ξ - q| < 1 / (q.den : ℝ)^2 := by
  let G := {q : ℚ | |ξ - q| < 1 / (q.den : ℝ)^2}
  let f : ℚ → ℤ × ℕ := fun q => (q.num,q.den)
  have hf : Function.Injective f := by
    intro p q h
    simp only [f, Prod.mk.injEq] at h
    rw [← Rat.num_div_den p, ← Rat.num_div_den q, h.1, h.2]
  by_contra! hb
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hi
  have sub : f '' G ⊆ ⋃ y ∈ Set.Ioc 0 N,
      Set.Icc (⌈ξ * y⌉ - 1) (⌊ξ * y⌋ + 1) ×ˢ {y} := by
    rintro _ ⟨q,hq,rfl⟩
    change |ξ - q| < 1 / (q.den : ℝ)^2 at hq
    have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast (q.pos : 1 ≤ q.den)
    have hd' : (0 : ℝ) < q.den := by linarith
    have hq' : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    have he : |ξ * q.den - q.num| < 1 := by
      rw [← hq', ← sub_mul, abs_mul, abs_of_pos hd']
      apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hq hd')
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < q.den^2)]
      nlinarith
    simp only [Set.mem_iUnion]
    refine ⟨q.den, ⟨q.pos, le_of_not_gt fun h => (hb q h).not_gt hq⟩, ⟨⟨?_,?_⟩,rfl⟩⟩
    · rw [sub_le_iff_le_add, Int.ceil_le]
      push_cast
      linarith [(abs_lt.mp he).2]
    · rw [← sub_le_iff_le_add, Int.le_floor]
      push_cast
      linarith [(abs_lt.mp he).1]
  exact (Set.Finite.subset (Set.Finite.biUnion (Set.finite_Ioc _ _)
    fun _ _ => (Set.finite_Icc _ _).prod (Set.finite_singleton _)) sub).of_finite_image hf.injOn

/-- Bézout realizes every point of the rational grid before the denominator. -/
lemma grid_point (q : ℚ) (j : ℤ) :
    ∃ m : ℕ, m < q.den ∧ ∃ z : ℤ, (m : ℝ) * q * q.den = j + (q.den : ℝ) * z := by
  obtain ⟨a,b,hab⟩ := Int.isCoprime_iff_nat_coprime.mpr
    (show Nat.Coprime q.num.natAbs (q.den : ℤ).natAbs from q.reduced)
  let x := j * a
  have hd : 0 < (q.den : ℤ) := by exact_mod_cast q.pos
  have hx := Int.emod_nonneg x hd.ne'
  have hx' := Int.emod_lt_of_pos x hd
  refine ⟨(x % (q.den : ℤ)).toNat, by omega, -(j*b + (x / (q.den : ℤ))*q.num), ?_⟩
  have he : (((x % (q.den : ℤ)).toNat : ℕ) : ℤ) * q.num =
      j + (q.den : ℤ) * -(j*b + (x / (q.den : ℤ))*q.num) := by
    rw [Int.toNat_of_nonneg hx, Int.emod_def]
    unfold x
    linear_combination j * hab
  have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  rw [mul_assoc, hq]
  exact_mod_cast he

/-- Pick the *strict* right neighbour, including when the target is on the grid.
The side of the approximation chooses between the next two rational points. -/
lemma grid_return {ξ : ℝ} (q : ℚ) (hq : |ξ - q| < 1 / (q.den : ℝ)^2) (τ : ℝ) :
    ∃ (m : ℕ) (z : ℤ), m < q.den ∧ 0 < (m : ℝ)*ξ - τ - z ∧
      ((m : ℝ)*ξ - τ - z) * q.den ≤ 2 := by
  let j := ⌊τ * q.den⌋ + if (q : ℝ) ≤ ξ then 1 else 2
  obtain ⟨m,hm,z,hz⟩ := grid_point q j
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hm' : (m : ℝ) < q.den := by exact_mod_cast hm
  let e := (m : ℝ)*(ξ - q)*q.den
  have he : |e| < 1 := by
    simp only [e, abs_mul, abs_of_pos hd, Nat.abs_cast]
    have h := mul_le_mul_of_nonneg_right hm'.le (abs_nonneg (ξ - q))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h hd.le)
    have h' := (lt_div_iff₀ (by positivity : (0 : ℝ) < q.den^2)).mp hq
    nlinarith
  have hx : ((m : ℝ)*ξ - τ - z) * q.den = (j : ℝ) - τ * q.den + e := by
    unfold e
    linarith
  refine ⟨m,z,hm,?_⟩
  rw [← mul_pos_iff_of_pos_right hd, hx]
  have hl := Int.floor_le (τ * q.den)
  have hu := Int.lt_floor_add_one (τ * q.den)
  obtain ⟨he₁,he₂⟩ := abs_lt.mp he
  by_cases h : (q : ℝ) ≤ ξ
  · have he₀ : 0 ≤ e := mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) hd.le
    simp only [j, ite_eq_left h, Int.cast_add, Int.cast_one]
    constructor <;> linarith
  · have he₀ : e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_ge h))) hd.le
    simp only [j, ite_eq_right h, Int.cast_add, Int.cast_ofNat]
    constructor <;> linarith

/-- Shifting the target by M turns a single finite-grid estimate into cofinal
one-sided returns. The slack 13 - 4π pays for this shift. -/
theorem one_sided_returns {ξ : ℝ} (hi : Irrational ξ) (τ : ℝ)
    {δ : ℝ} (hd : 0 < δ) (M : ℕ) :
    ∃ (m : ℕ) (t : ℝ) (z : ℤ), M ≤ m ∧ 0 < t ∧ t < δ ∧ (m : ℝ)*t ≤ 13 ∧
      2 * π * ((m : ℝ)*ξ - τ) = t + z * (2 * π) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (13/δ) (52 * M : ℝ))
  obtain ⟨q,hq,ha⟩ := large_approximant hi N
  obtain ⟨n,z,hn,hx,hb⟩ := grid_return q ha (τ - M*ξ)
  let t := 2 * π * ((n : ℝ)*ξ - (τ - M*ξ) - z)
  have ht : 0 < t := mul_pos (mul_pos (by norm_num) Real.pi_pos) hx
  have hp : t*q.den < 51/4 := by
    unfold t
    rw [mul_assoc]
    have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * π)
    linarith [Real.pi_lt_d2]
  have hq' : (N : ℝ) < q.den := by exact_mod_cast hq
  have hδ := (div_lt_iff₀ hd).mp (((le_max_left _ _).trans_lt hN).trans hq')
  have hM := mul_lt_mul_of_pos_left (((le_max_right _ _).trans_lt hN).trans hq') ht
  have hn' : (n : ℝ) < q.den := by exact_mod_cast hn
  refine ⟨M+n, t, z, Nat.le_add_right _ _, ht, ?_, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℝ) ≤ q.den)
    linarith
  · push_cast
    linarith [mul_lt_mul_of_pos_left hn' ht]
  · unfold t
    push_cast
    ring

/-- The circle is oriented so the sine term has coefficient -B, B ≥ 0. -/
def CircleFormula {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X])
    (A B C E ξ τ : ℝ) : Prop :=
  ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m = dominantModulus β ^ m *
    ((A*x+C) * (1 - Real.cos (2*π*(m*ξ-τ))) - B * Real.sin (2*π*(m*ξ-τ)) + E)

lemma circle_upper {A B C t : ℝ} {m : ℕ} (ha : 0 < A) (hb : 0 ≤ B) (ht : 0 < t)
    (hs : t < 1/4) (hc : |C| *t ≤ A/2) (hm : (m : ℝ)*t ≤ 13) :
    (A*m+C)*(1-Real.cos t) - B*Real.sin t ≤ (27/4*A - 49/50*B)*t := by
  have hsin : 49/50*t ≤ Real.sin t := by
    have h := Real.abs_sub_sin_le t
    rw [abs_of_pos ht] at h
    have h' : t^3 ≤ t/16 := by
      have ht' : t^2 ≤ 1/16 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right ht' ht.le]
    linarith [(le_abs_self (t - Real.sin t)).trans h]
  have hy : (A*m+|C|)*t ≤ 27/2*A := by
    linarith [mul_le_mul_of_nonneg_left hm ha.le]
  have hx : (A*m+C)*(1-Real.cos t) ≤ (A*m+|C|)*(t^2/2) :=
    mul_le_mul (by linarith [le_abs_self C])
      (by linarith [Real.one_sub_sq_div_two_le_cos (x := t)])
      (sub_nonneg.mpr (Real.cos_le_one t)) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hy ht.le, mul_le_mul_of_nonneg_left hsin hb]

/-- In particular the endpoint B = 7 A is included. No rate of equidistribution
is assumed, and no finite search is used to infer recurrence. -/
theorem circle_negative {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    {A B C E ξ τ : ℝ} (cf : CircleFormula β Q A B C E ξ τ)
    (hr : 0 < dominantModulus β) (ha : 0 < A) (hb : 0 ≤ B)
    (hi : Irrational ξ) (hneg : E < 0 ∨ E = 0 ∧ 7*A ≤ B) :
    ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ dominantPart β Q m m < 0 := by
  intro M
  let d := if E < 0 then -E / (7*A) else 1
  have hd : 0 < d := by
    unfold d
    split
    · exact div_pos (neg_pos.mpr (by assumption)) (by positivity)
    · norm_num
  obtain ⟨m,t,z,hm,ht,hs,htm,hz⟩ := one_sided_returns hi τ
    (show 0 < min (1/4) (min (A/2/(|C|+1)) d) by positivity) M
  obtain ⟨ht₁,hrest⟩ := lt_min_iff.mp hs
  obtain ⟨ht₂,ht₃⟩ := lt_min_iff.mp hrest
  have hc : |C| *t ≤ A/2 := by linarith [(lt_div_iff₀ (by positivity : 0 < |C|+1)).mp ht₂]
  have hu := circle_upper ha hb ht ht₁ hc htm
  refine ⟨m,hm,?_⟩
  rw [cf, hz, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  apply mul_neg_of_pos_of_neg (pow_pos hr _)
  rcases hneg with he | ⟨he,hb'⟩
  · simp only [d, ite_eq_left he] at ht₃
    linarith [(lt_div_iff₀ (by positivity : 0 < 7*A)).mp ht₃, mul_pos ha ht, mul_nonneg hb ht.le]
  · linarith [mul_le_mul_of_nonneg_right hb' ht.le, mul_pos ha ht]

/-- Stable side of the same circle test. The inequalities are finite tests on
coefficients and a proposed integer cutoff. -/
theorem circle_stable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    {A B C E ξ τ : ℝ} (cf : CircleFormula β Q A B C E ξ τ)
    {N : ℕ} (ha : 0 < A) (he : 0 ≤ E) (hN : 0 ≤ A*N+C)
    (hB : B^2 ≤ 2*E*(A*N+C)) : ∀ m : ℕ, N ≤ m → 0 ≤ dominantPart β Q m m := by
  intro m hm
  rw [cf]
  apply mul_nonneg (pow_nonneg (NNReal.coe_nonneg _) _)
  let x := A*m+C
  let t := 2*π*((m : ℝ)*ξ-τ)
  have hx : A*N+C ≤ x := add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) ha.le) _
  have h0 : 0 ≤ x := hN.trans hx
  have hb : B^2 ≤ 2*E*x := hB.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have ht := Real.sin_sq_add_cos_sq t
  have h1 := mul_nonneg h0 (sub_nonneg.mpr (Real.cos_le_one t))
  have h2 := mul_nonneg he (sub_nonneg.mpr (Real.cos_le_one t))
  have hs : (B*Real.sin t)^2 ≤ (x*(1-Real.cos t)+E)^2 := by
    apply le_trans (b := 2*E*x * (Real.sin t)^2)
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    have hh : (Real.sin t)^2 ≤ 2*(1-Real.cos t) := by nlinarith [sq_nonneg (1-Real.cos t)]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*E*x by positivity),
      sq_nonneg (x*(1-Real.cos t)-E)]
  change 0 ≤ x*(1-Real.cos t) - B*Real.sin t + E
  nlinarith [sq_le_sq₀ (abs_nonneg (B*Real.sin t)) (add_nonneg h1 he), sq_abs (B*Real.sin t),
    le_abs_self (B*Real.sin t)]

open Real Filter
open scoped Topology

/-- Nonnegativity for sufficiently large x, separately for each fixed
phase m, implies nonnegative leading part. Uniformity in m is unnecessary. -/
lemma no_negative_lead {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (h : ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, 0 ≤ dominantPart β Q n m) :
    ¬ IsOscillatingClass β Q := by
  rintro ⟨m,hm⟩
  let d := dominantDegree β Q
  let f := fun (i : Fin s) (n : ℕ) => (Q i).eval (n : ℂ) / (n : ℂ)^d * β i^m
  have hi (i : Fin s) (he : i ∈ dominantIndices β) :
      Tendsto (f i) atTop (𝓝 ((Q i).coeff d * β i ^ m)) :=
    (polynomial_limit (Q i) d (Finset.le_sup (f := fun j => (Q j).natDegree) he)).mul_const _
  have hl := (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum _ hi)
  apply hm.not_ge
  apply ge_of_tendsto hl
  filter_upwards [h m] with n hn
  have he : ∑ i ∈ dominantIndices β, f i n =
      (∑ i ∈ dominantIndices β, (Q i).eval ((n : ℝ) : ℂ) * β i ^ m) *
        (((n : ℝ)^d)⁻¹ : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    push_cast
    ring
  simp only [Function.comp_apply, he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_nonneg hn (by positivity)

/-- The small nonzero sine coefficient really produces a critical, non-tame
class at count six. The formula here is for ALL x, not just x=m. -/
theorem critical_not_tame {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    {A B C ξ τ : ℝ} (cf : CircleFormula β Q A B C 0 ξ τ) (hr : 0 < dominantModulus β)
    (ha : 0 < A) (hb : 0 < B) (hb' : B < 7*A) (hi : Irrational ξ)
    (hc : dominantCount β Q = 6) : ¬ IsTameClass β Q := by
  have crit : IsCriticalClass 7 β Q := by
    let unit := fun v : ℝ => Complex.exp ((2*π*v : ℝ) * Complex.I)
    refine ⟨unit ξ,unit τ,A,-B,C,Complex.norm_exp_ofReal_mul_I _,Complex.norm_exp_ofReal_mul_I _,
      ha, by simpa [abs_of_pos hb] using hb, by simpa [abs_of_pos hb] using hb',?_⟩
    intro x m
    have hu : unit ξ ^ m / unit τ =
        Complex.exp ((2*π*(m*ξ-τ) : ℝ) * Complex.I) := by
      unfold unit
      rw [← Complex.exp_nat_mul, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [cf,hu,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    ring
  have nos : ¬IsStableClass β Q := by
    rintro ⟨X,hX⟩
    let a := B/7
    have ha' : 0 < a := by unfold a; positivity
    let D := A*X+C
    obtain ⟨m,t,z,_,ht,ht',hm,hz⟩ := one_sided_returns hi τ
      (show 0 < min (1/4) (a/2/(|D|+1)) by positivity) 0
    obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht'
    have hd : |D| * t ≤ a/2 := by linarith [(lt_div_iff₀ (by positivity : 0 < |D|+1)).mp ht₂]
    have hu := circle_upper ha' hb.le ht ht₁ hd hm
    have hs := hX X le_rfl m
    rw [cf,hz,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi] at hs
    have hx := nonneg_of_mul_nonneg_right hs (pow_pos hr m)
    change 0 ≤ D*(1-Real.cos t) - B * Real.sin t + 0 at hx
    have hpos := mul_nonneg (mul_nonneg ha'.le (Nat.cast_nonneg (α := ℝ) m))
      (sub_nonneg.mpr (Real.cos_le_one t))
    unfold a at hu hpos
    linarith [mul_pos hb ht]
  have noo : ¬IsOscillatingClass β Q := by
    apply no_negative_lead
    intro m
    let t := 2*π*((m : ℝ)*ξ-τ)
    rcases (Real.cos_le_one t).eq_or_lt with he | he
    · have hh := Real.sin_sq_add_cos_sq t
      have hz : Real.sin t = 0 := by nlinarith
      filter_upwards with n
      rw [cf]
      change 0 ≤ dominantModulus β ^ m * ((A*n+C)*(1-Real.cos t) - B*Real.sin t + 0)
      rw [he,hz]
      simp
    have hh : 0 < 1-Real.cos t := sub_pos.mpr he
    have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((B*Real.sin t/(1-Real.cos t)-C)/A))
    filter_upwards [hu] with n hn
    rw [cf]
    apply mul_nonneg (pow_pos hr _).le
    have hx : B*Real.sin t/(1-Real.cos t) ≤ (n : ℝ)*A+C := by
      linarith [(div_le_iff₀ ha).mp hn]
    change 0 ≤ (A*n+C)*(1-Real.cos t) - B*Real.sin t + 0
    linarith [(div_le_iff₀ hh).mp hx]
  simp [IsTameClass,hc,nos,noo,crit]


open scoped ComplexConjugate
theorem lead_real {s : ℕ} {u : ℕ → ℤ} {l r : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (h : IsClassForm u l r β Q) (m : ℕ) :
    (dominantLead β Q m : ℂ) =
      ∑ i ∈ dominantIndices β, (Q i).coeff (dominantDegree β Q) * β i ^ m := by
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
  unfold dominantLead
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
  rw [map_mul, map_pow, ← Polynomial.coeff_map, (he i).1, (he i).2]

/-- A nonnegative real trigonometric sum with nonpositive constant
contribution vanishes. Bounded geometric sums replace Haar integration. -/
lemma vanishing_mean {ι : Type} [Fintype ι] (c v : ι → ℂ) (hv : ∀ i, ‖v i‖ = 1)
    (hc : ∀ i, v i = 1 → (c i).re ≤ 0)
    (hn : ∀ n : ℕ, 0 ≤ (∑ i, c i * v i ^ n).re) :
    ∀ j : ℕ, (∑ i, c i * v i ^ j).re = 0 := by
  let f := fun n : ℕ => (∑ i, c i * v i ^ n).re
  have hsum : Summable f := by
    apply summable_of_sum_range_le (c := ∑ i, ‖c i‖*(2/‖v i - 1‖)) hn
    intro n
    rw [← Complex.re_sum, Finset.sum_comm, Complex.re_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    by_cases hi : v i = 1
    · simp only [hi,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      rw [Complex.mul_re,Complex.natCast_im,Complex.natCast_re,mul_zero,sub_zero]
      exact (mul_nonpos_of_nonpos_of_nonneg (hc i hi) (by positivity)).trans (by positivity)
    refine (Complex.re_le_norm _).trans ?_
    rw [geom_sum_eq hi,norm_mul,norm_div]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [norm_pow,hv,one_pow,norm_one]; norm_num)
  intro j
  obtain ⟨m,hm,ht⟩ := power_returns v hv j
  have hl := (Complex.continuous_re.tendsto _).comp
    (tendsto_finsetSum Finset.univ (fun i _ => (ht i).const_mul (c i)))
  exact tendsto_nhds_unique hl (hsum.tendsto_atTop_zero.comp hm)

/-- A nonempty class with nonnegative lead has a positive real base of
maximal degree at the dominant modulus, with positive leading real part. -/
def FixedTop {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ i ∈ dominantIndices β, β i = (dominantModulus β : ℂ) ∧
    0 < ((Q i).coeff (dominantDegree β Q)).re

theorem fixed_of_no_osc {s : ℕ} {u : ℕ → ℤ} {l r : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (h : IsClassForm u l r β Q)
    (hs : 0 < s) (hno : ¬ IsOscillatingClass β Q) : FixedTop β Q := by
  classical
  let S := dominantIndices β
  let R := dominantModulus β
  let D := dominantDegree β Q
  let c := fun i : Fin s => (Q i).coeff D
  let v := fun i : Fin s => β i / (R : ℂ)
  have hr : 0 < R := rho_pos hs h.2.1
  have hr' : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hu (i : S) : ‖v i‖ = 1 := by
    have hi : ‖β i‖ = R := (Finset.mem_filter.mp i.property).2
    simp [v, hi, abs_of_pos hr, hr.ne']
  have he (j : ℕ) : (∑ i : S, c i * v i ^ j) =
      ((dominantLead β Q j / R^j : ℝ) : ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_pow,lead_real h,Finset.sum_div]
    simp only [v,div_pow,← mul_div_assoc]
    exact Finset.sum_attach S (fun i => c i * β i ^ j / (R : ℂ)^j)
  by_contra neg
  have hz := vanishing_mean (fun i : S => c i) (fun i : S => v i) hu
    (fun i hi => le_of_not_gt fun hp => neg ⟨i,i.property,(div_eq_one_iff_eq hr').mp hi,hp⟩)
    (fun n => by
      rw [he,Complex.ofReal_re]
      exact div_nonneg (le_of_not_gt fun hn => hno ⟨n,hn⟩) (by positivity))
  let a := fun i => if i ∈ S then c i else 0
  have hz' : a = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero h.1
    intro i
    have hi := hz i
    rw [he,Complex.ofReal_re] at hi
    have hi' := (div_eq_zero_iff.mp hi).resolve_right (pow_ne_zero _ hr.ne')
    have hlead := lead_real h i
    rw [hi',Complex.ofReal_zero] at hlead
    simp only [a,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact hlead.symm
  have hS : S.Nonempty := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr
      (show Nonempty (Fin s) from ⟨⟨0,hs⟩⟩)) (fun j => ‖β j‖₊)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg (fun z : NNReal => (z : ℝ)) hi.symm⟩⟩
  obtain ⟨i,hi,hD⟩ := Finset.exists_mem_eq_sup S hS (fun i => (Q i).natDegree)
  have hh := congrFun hz' i
  change (if i ∈ S then (Q i).coeff (S.sup fun j => (Q j).natDegree) else 0) = 0 at hh
  rw [ite_eq_left hi,hD,Polynomial.coeff_natDegree] at hh
  exact (Polynomial.leadingCoeff_ne_zero.mpr (h.2.2.1 i)) hh

lemma polynomial_real_limit (q : ℂ[X]) (d : ℕ) (hd : q.natDegree ≤ d) :
    Tendsto (fun m : ℝ => q.eval (m : ℂ) / (m : ℂ)^d) atTop (𝓝 (q.coeff d)) := by
  let c := fun (i : ℕ) (n : ℝ) => q.coeff i * ((n : ℂ)⁻¹)^(d-i)
  have hl (i : ℕ) (hi : i ∈ Finset.range d) : Tendsto (c i) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_inv,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have h := ht.pow (d-i)
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne'] at h
    simpa [c] using h.const_mul (q.coeff i)
  have ht := (tendsto_finsetSum (Finset.range d) hl).add_const (q.coeff d)
  simp only [Finset.sum_const_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [q.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range_succ,
    add_div, Finset.sum_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hn0)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold c
  rw [inv_pow_sub₀ hn0 (Finset.mem_range.mp hi).le, div_eq_mul_inv]
  ring

lemma unique_top_stable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    {i : Fin s} (hi : i ∈ dominantIndices β) (hb : β i = (dominantModulus β : ℂ))
    (ha : 0 < ((Q i).coeff (dominantDegree β Q)).re)
    (ht : ∀ j ∈ dominantIndices β, j ≠ i → (Q j).natDegree < dominantDegree β Q) :
    IsStableClass β Q := by
  let S := dominantIndices β
  let R := dominantModulus β
  let D := dominantDegree β Q
  let g := fun (j : Fin s) (x : ℝ) => (Q j).eval (x : ℂ) / (x : ℂ)^D
  have hr : 0 ≤ R := NNReal.coe_nonneg _
  have hl (j : Fin s) (hj : j ∈ S) : Tendsto (g j) atTop (𝓝 ((Q j).coeff D)) :=
    polynomial_real_limit _ _ (Finset.le_sup (f := fun k => (Q k).natDegree) hj)
  have hz (j : Fin s) (hj : j ∈ S.erase i) :
      Tendsto (fun x => ‖g j x‖) atTop (𝓝 0) := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
    have he := (hl j hm).norm
    rwa [coeff_eq_zero_of_natDegree_lt (ht j hm hne),norm_zero] at he
  have hsum := tendsto_finsetSum _ hz
  simp only [Finset.sum_const_zero] at hsum
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
    (hsum.eventually_lt ((Complex.continuous_re.tendsto _).comp (hl i hi)) ha))
  refine ⟨X,?_⟩
  intro x hx m
  obtain ⟨hx',hx''⟩ := hX x hx
  have pos : 0 ≤ (∑ j ∈ S, g j x * β j^m).re := by
    let z := ∑ j ∈ S.erase i, g j x * β j^m
    have hnorm : ‖z‖ ≤ (∑ j ∈ S.erase i, ‖g j x‖) * R^m := by
      rw [Finset.sum_mul]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      have he : ‖β j‖ = R := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      rw [norm_mul,norm_pow,he]
    have hle : -z.re ≤ (g i x).re * R^m := (neg_le_abs _).trans
      ((Complex.abs_re_le_norm z).trans (hnorm.trans (mul_le_mul_of_nonneg_right hx''.le (pow_nonneg hr _))))
    rw [← Finset.add_sum_erase _ _ hi,Complex.add_re,hb,← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    change 0 ≤ (g i x).re * R^m + z.re
    linarith
  have he : (∑ j ∈ S, g j x * β j^m) =
      (∑ j ∈ S, (Q j).eval (x : ℂ) * β j^m) * (((x^D)⁻¹ : ℝ) : ℂ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    push_cast
    ring
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at pos
  exact nonneg_of_mul_nonneg_left pos (by positivity)

def OnlyPositive {s : ℕ} (β : Fin s → ℂ) : Prop :=
  ∀ i ∈ dominantIndices β, conj (β i) = β i → β i = (dominantModulus β : ℂ)

/-- With the real sign fixed on the dominant circle, both unsuccessful
phase tests force the exact multiplicity-six configuration up to seven. -/
theorem small_residual {s : ℕ} {u : ℕ → ℤ} {l r : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (h : IsClassForm u l r β Q)
    (hs : 0 < s) (hp : OnlyPositive β) (hno : ¬ IsOscillatingClass β Q)
    (hns : ¬ IsStableClass β Q) (hseven : dominantCount β Q ≤ 7) :
    dominantDegree β Q = 1 ∧ dominantCount β Q = 6 := by
  classical
  let S := dominantIndices β
  let D := dominantDegree β Q
  have hd : 0 < D := Nat.pos_of_ne_zero fun he =>
    (simpleSO s β Q he).elim hns hno
  obtain ⟨i,hi,hb,ha⟩ := fixed_of_no_osc h hs hno
  have hdi : (Q i).natDegree = D := by
    refine le_antisymm (Finset.le_sup (f := fun k => (Q k).natDegree) hi) (le_of_not_gt ?_)
    intro he
    rw [coeff_eq_zero_of_natDegree_lt he,Complex.zero_re] at ha
    exact (lt_irrefl _) ha
  have hex : ∃ j ∈ S, j ≠ i ∧ (Q j).natDegree = D := by
    by_contra! hneg
    exact hns (unique_top_stable hi hb ha fun j hj he =>
      lt_of_le_of_ne (Finset.le_sup (f := fun k => (Q k).natDegree) hj) (hneg j hj he))
  obtain ⟨j,hj,hji,hdj⟩ := hex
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
  have mem (a : Fin s) (hmem : a ∈ S) : e a ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [← (he a).1,show ‖σ (β a)‖ = ‖β a‖ from Complex.norm_conj _]
    exact (Finset.mem_filter.mp hmem).2
  have inv (a : Fin s) : e (e a) = a := by
    apply h.1
    rw [← (he _).1,← (he _).1]
    exact star_star _
  have ei : e i = i := by
    apply h.1
    rw [← (he _).1,hb]
    exact Complex.conj_ofReal _
  have ne (a : Fin s) (hm : a ∈ S) (hn : a ≠ i) : e a ≠ a := by
    intro hh
    exact hn (h.1 ((hp a hm ((he a).1.trans (congrArg β hh))).trans hb.symm))
  have eji := e.injective.ne hji
  rw [ei] at eji
  have ejj := ne j hj hji
  have hde : (Q (e j)).natDegree = D := by
    rw [← (he j).2,natDegree_map_eq_of_injective hs,hdj]
  let U : Finset (Fin s) := {i,j,e j}
  have hU : U ⊆ S := by
    intro a ha'
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at ha'
    rcases ha' with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact mem _ hj
  let w := fun a => (Q a).natDegree + 1
  have hu : ∑ a ∈ U, w a = 3*(D+1) := by
    simp [U,w,hji.symm,eji.symm,ejj.symm,hdi,hdj,hde]
    omega
  have hc' : (∑ a ∈ S \ U, w a) + 3*(D+1) ≤ 7 := by
    rw [← hu, Finset.sum_sdiff hU]
    exact hseven
  have heq : S = U := by
    apply Finset.Subset.antisymm _ hU
    intro a ha'
    by_contra hu'
    have hni : a ≠ i := fun h => hu' (by simp [U,h])
    have hna : e a ≠ a := ne _ ha' hni
    have hem : e a ∉ U := by
      intro hmem
      apply hu'
      simp only [U,Finset.mem_insert,Finset.mem_singleton] at hmem ⊢
      rcases hmem with h1 | h1 | h1
      · exact Or.inl (e.injective (h1.trans ei.symm))
      · exact Or.inr (Or.inr ((inv a).symm.trans (congrArg e h1)))
      · exact Or.inr (Or.inl (e.injective h1))
    have ht : ({e a,a} : Finset _) ⊆ S \ U := by
      intro b hmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨mem _ ha',hem⟩
      · exact Finset.mem_sdiff.mpr ⟨ha',hu'⟩
    have hm := Finset.sum_le_sum_of_subset_of_nonneg ht (f := w) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using hna : e a ∉ ({a} : Finset _)),Finset.sum_singleton] at hm
    have h1 : 1 ≤ w a := Nat.succ_pos _
    have h2 : 1 ≤ w (e a) := Nat.succ_pos _
    omega
  have hd' : D = 1 := by omega
  refine ⟨hd',?_⟩
  change ∑ a ∈ S, w a = 6
  rw [heq,hu,hd']


open Module Module.End IntermediateField

/-- Compare each prime power in twice the order with the factorial
argument. The two roots need only generate a field of degree at most k². -/
lemma twice_order {j k : ℕ} (hj : 0 < j) (hd : j.totient ≤ k*k) :
    2*j ∣ skolemPeriod k := by
  have h2 : (2*j).totient ≤ 2*(k*k) := by
    by_cases h : 2 ∣ j
    · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h]
      omega
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]
    omega
  have hb : 4*(k*k) ≤ torsionBound k.factorial := by
    calc
      _ = (2*k)^2 := by ring
      _ ≤ (2*k.factorial)^2 := by gcongr; exact Nat.self_le_factorial _
      _ ≤ _ := pow_le_pow_right₀ (by have := Nat.factorial_pos k; omega)
        (by have := Nat.factorial_pos k; omega : 2 ≤ k.factorial+1)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp h
  have ht := Nat.le_of_dvd (Nat.totient_pos.mpr (show 0 < 2*j by omega)) (Nat.totient_dvd_of_dvd h)
  apply Nat.dvd_factorial (pow_pos hp.pos _)
  apply le_trans _ hb
  cases a with
  | zero => simp only [pow_zero, Nat.totient_one] at ht ⊢; omega
  | succ a =>
    rw [Nat.totient_prime_pow_succ hp] at ht
    rw [pow_succ]
    have hle := Nat.mul_le_mul_left (p^a) (show p ≤ 2*(p-1) by have := hp.two_le; omega)
    rw [← mul_assoc,mul_comm (p^a) 2,mul_assoc] at hle
    omega

lemma ratio_period {k : ℕ} {p : ℚ[X]} {z w : ℂ} (h : p ≠ 0) (hdeg : p.natDegree ≤ k)
    (hz : aeval z p = 0) (hw : aeval w p = 0) (hr : IsOfFinOrder (z/w)) :
    2 * orderOf (z/w) ∣ skolemPeriod k := by
  have hz' : IsAlgebraic ℚ z := ⟨p,h,hz⟩
  have hw' : IsAlgebraic ℚ w := ⟨p,h,hw⟩
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional hz'.isIntegral
  let _ : FiniteDimensional ℚ ℚ⟮w⟯ := adjoin.finiteDimensional hw'.isIntegral
  let K := ℚ⟮z⟯ ⊔ ℚ⟮w⟯
  let _ : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup _ _
  have hl : ℚ⟮z/w⟯ ≤ K := adjoin_simple_le_iff.mpr (K.div_mem
    ((show ℚ⟮z⟯ ≤ K from le_sup_left) (mem_adjoin_simple_self ℚ z))
    ((show ℚ⟮w⟯ ≤ K from le_sup_right) (mem_adjoin_simple_self ℚ w)))
  let g := IntermediateField.inclusion hl
  have hi : finrank ℚ ℚ⟮z/w⟯ ≤ finrank ℚ K :=
    LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) g.injective
  let _ : NeZero (orderOf (z/w)) := ⟨hr.orderOf_pos.ne'⟩
  have hc := (IsPrimitiveRoot.orderOf (z/w)).minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic.irreducible_rat hr.orderOf_pos)
  have hr' : IsIntegral ℚ (z/w) :=
    ⟨cyclotomic (orderOf (z/w)) ℚ,cyclotomic.monic _ _,by rw [hc]; exact minpoly.aeval ℚ (z/w)⟩
  rw [adjoin.finrank hr',← hc,natDegree_cyclotomic] at hi
  apply twice_order hr.orderOf_pos
  apply hi.trans
  apply (IntermediateField.finrank_sup_le _ _).trans
  rw [adjoin.finrank hz'.isIntegral,adjoin.finrank hw'.isIntegral]
  exact Nat.mul_le_mul ((natDegree_le_of_dvd (minpoly.dvd ℚ z hz) h).trans hdeg)
    ((natDegree_le_of_dvd (minpoly.dvd ℚ w hw) h).trans hdeg)

lemma recurrence_degree {k : ℕ} (a : Fin k → ℤ) : (recurrenceCharPoly a).natDegree ≤ k := by
  unfold recurrenceCharPoly
  apply (natDegree_sub_le _ _).trans
  refine max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
  exact (natDegree_C_mul_le _ _).trans (by simp)

lemma lift_base {k H s r : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    {b : Fin s → ℂ} {q : Fin s → ℂ[X]} (hu : IsRecurrence k H a u)
    (hf : IsClassForm u (skolemPeriod k) r b q) (i : Fin s) :
    ∃ z : ℂ, aeval z (recurrenceCharPoly a) = 0 ∧ z^skolemPeriod k = b i := by
  let E := recC a
  let _ : FiniteDimensional ℂ E.solSpace := Module.Finite.of_basis E.basis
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
  obtain ⟨e,he⟩ := unique_form hf hform
  obtain ⟨x,hx,hy⟩ := hx (e i)
  have hn : x ≠ 0 := fun h => term_ne (hb _) (hq _) (hy.symm.trans (by rw [h,map_zero]))
  obtain ⟨n,hn'⟩ := (mem_maxGenEigenspace ..).mp hx
  have hg : T.HasGenEigenvalue (β (e i)) n := by
    intro hh
    have hx' : x ∈ (T.genEigenspace (β (e i))) n :=
      mem_genEigenspace.mpr ⟨n,le_rfl,hn'⟩
    rw [hh] at hx'
    exact hn hx'
  have hmem : β (e i) ∈ spectrum ℂ (step E ^ skolemPeriod k) :=
    (hasEigenvalue_of_hasGenEigenvalue hg).mem_spectrum
  rw [spectrum.map_pow_of_pos _ (show 0 < skolemPeriod k from Nat.factorial_pos _)] at hmem
  obtain ⟨z,hz,hpow⟩ := hmem
  refine ⟨z,?_,hpow.trans (he i).1.symm⟩
  obtain ⟨y,hy⟩ := (HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
  have hv := aeval_apply_of_mem_apply_eq_smul (p := (recurrenceCharPoly a).map
    (algebraMap ℚ ℂ)) hy.apply_eq_smul
  rw [annihilator, LinearMap.zero_apply, Polynomial.eval_map_algebraMap] at hv
  exact (smul_eq_zero.mp hv.symm).resolve_right hy.2

theorem base_positive {k H s r : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (hu : IsRecurrence k H a u)
    (hf : IsClassForm u (skolemPeriod k) r β Q) : OnlyPositive β := by
  intro i hi hreal
  obtain ⟨z,hz,hpow⟩ := lift_base hu hf i
  have hz' : z ≠ 0 := by
    intro h
    apply hf.2.1 i
    rw [← hpow,h,zero_pow (show 0 < skolemPeriod k from Nat.factorial_pos _).ne']
  have hw : aeval (conj z) (recurrenceCharPoly a) = 0 := by
    have he := congrArg (starRingEnd ℂ) hz
    simpa [recurrenceCharPoly,map_sum] using he
  have hr : IsOfFinOrder (z/conj z) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨skolemPeriod k,Nat.factorial_pos _,?_⟩
    rw [div_pow,← map_pow,hpow,hreal,div_self (hf.2.1 i)]
  have hne : recurrenceCharPoly a ≠ 0 := fun h => hu.2.1 (by rw [h,coeff_zero])
  obtain ⟨l,hl⟩ := ratio_period hne (recurrence_degree a) hz hw hr
  let m := orderOf (z/conj z) * l
  have he : skolemPeriod k = m+m := by rw [hl,mul_assoc,two_mul]
  have he' : z^m = (conj z)^m := by
    have e := (orderOf_dvd_iff_pow_eq_one (x := z/conj z) (n := m)).mp (dvd_mul_right _ _)
    rw [div_pow] at e
    exact (div_eq_one_iff_eq (pow_ne_zero _ ((_root_.map_ne_zero (starRingEnd ℂ)).mpr hz'))).mp e
  have hv : β i = (↑(‖z^m‖^2 : ℝ) : ℂ) := by
    rw [← hpow,he,pow_add,Complex.sq_norm,← Complex.mul_conj,map_pow,← he']
  have hnorm : ‖β i‖ = dominantModulus β := (Finset.mem_filter.mp hi).2
  rw [← hnorm,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

/-- The archive period already kills every torsion ratio of characteristic
roots. Consequently distinct bases stay distinct on all further powers. -/
theorem power_injective {k H s r : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (hu : IsRecurrence k H a u)
    (hf : IsClassForm u (skolemPeriod k) r β Q) {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun i => β i ^ n) := by
  intro i j he
  obtain ⟨z,hz,hzi⟩ := lift_base hu hf i
  obtain ⟨w,hw,hwj⟩ := lift_base hu hf j
  have ho : IsOfFinOrder (z/w) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨skolemPeriod k*n,Nat.mul_pos (Nat.factorial_pos _) hn,?_⟩
    rw [pow_mul,div_pow,hzi,hwj,div_pow,show β i ^ n = β j ^ n from he,
      div_self (pow_ne_zero n (hf.2.1 j))]
  have hne : recurrenceCharPoly a ≠ 0 := fun h => hu.2.1 (by rw [h,coeff_zero])
  have hd := dvd_trans (dvd_mul_left _ 2) (ratio_period hne (recurrence_degree a) hz hw ho)
  have hit := orderOf_dvd_iff_pow_eq_one.mp hd
  rw [div_pow,hzi,hwj] at hit
  exact hf.1 ((div_eq_one_iff_eq (hf.2.1 j)).mp hit)

/-- No sign, independence, or reality assumption on the bases is needed. -/
theorem residual_six {k H s r : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (hu : IsRecurrence k H a u)
    (hf : IsClassForm u (skolemPeriod k) r β Q) (hs : 0 < s)
    (hno : ¬IsOscillatingClass β Q) (hns : ¬IsStableClass β Q) (hc : dominantCount β Q ≤ 7) :
    dominantDegree β Q = 1 ∧ dominantCount β Q = 6 :=
  small_residual hf hs (base_positive hu hf) hno hns hc

/-- The unproved algebraic task. The only program output is a branch bit and
a natural number. No absolute search bounds for the negative branch, no
dominant sign oracle, and no uniformity over a box are assumed. An invalid
or empty datum can always receive (false,0). -/
def PhaseTests : Prop :=
  ∃ b : Datum → Bool × ℕ, Computable b ∧
    (∀ d, (b d).1 = true → ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      Presented d β Q ∧ (¬ FixedTop β Q ∨ IsOscillatingClass β Q ∨
        ∃ A B C E ξ τ, CircleFormula β Q A B C E ξ τ ∧ 0 < A ∧ 0 ≤ B ∧
          Irrational ξ ∧ (E < 0 ∨ E = 0 ∧ 7*A ≤ B))) ∧
    (∀ d, (b d).1 = false → ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      Presented d β Q →
      (¬ (dominantDegree β Q = 1 ∧ dominantCount β Q = 6) ∧
        ¬IsStableClass β Q ∧ ¬IsOscillatingClass β Q) ∨
      (∀ x : ℝ, (b d).2 ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m) ∨
      ∃ A B C E ξ τ, CircleFormula β Q A B C E ξ τ ∧ 0 < A ∧ 0 ≤ E ∧
        ((0 ≤ A*(b d).2+C ∧ B^2 ≤ 2*E*(A*(b d).2+C)) ∨
         (E = 0 ∧ 0 < B ∧ B < 7*A ∧ Irrational ξ ∧ dominantCount β Q = 6)))

theorem signed_at {x : ℤ} {y : ℝ} (hs : 0 < (x : ℝ)*y) : x < 0 ↔ y < 0 := by
  constructor
  · intro hx
    by_contra! hy
    exact hs.not_ge (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hx.le) hy)
  · intro hy
    by_contra! hx
    exact hs.not_ge (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hx) hy.le)

/-- All calls terminate, including on extraneous codes in the prefix. -/
theorem find_negative (b : Datum → Bool × ℕ) (hb : Computable b)
    (h : ∀ d, (b d).1 = true → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ value d m < 0) :
    ∃ g : ℕ → Datum → ℕ, Computable₂ g ∧
      ∀ (L : ℕ) d, (b d).1 = true → L ≤ g L d ∧ value d (g L d) < 0 := by
  let p := fun (x : ℕ × Datum) (n : ℕ) =>
    cond (b x.2).1 (!(decide (0 ≤ value x.2 (x.1 + n)))) true
  have hp : Computable₂ p :=
    Computable.cond (Computable.fst.comp (hb.comp (Computable.snd.comp Computable.fst)))
      (Primrec.not.to_comp.comp (int_nonneg_primrec.decide.to_comp.comp
        (value_comp.comp (Computable.snd.comp Computable.fst)
          (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd))))
      (Computable.const true)
  have ex (x : ℕ × Datum) : ∃ n, n ∈ Nat.rfind (p x) := by
    suffices ∃ m, p x m = true by
      obtain ⟨m,hm⟩ := this
      obtain ⟨n,hn,_⟩ := Nat.rfind_min' hm
      exact ⟨n,hn⟩
    cases e : (b x.2).1 with
    | false => exact ⟨0, by simp [p,e]⟩
    | true =>
      obtain ⟨m,hm,hn⟩ := h x.2 e x.1
      exact ⟨m-x.1, by simp [p,e,Nat.add_sub_of_le hm,hn]⟩
  choose n hn using ex
  have hnc : Computable n := (Partrec.rfind hp.partrec₂).of_eq_tot hn
  refine ⟨fun L d => L + n (L,d), (Primrec.nat_add.to_comp.comp Computable.fst hnc).to₂, ?_⟩
  intro L d hd
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hc : p (L,d) (n (L,d)) = true := (Nat.rfind_spec (hn (L,d))).2
  simpa [p,hd] using hc

/-- Assembly above an arbitrary starting cutoff. For a negative label one
presentation suffices: on the tail the integer sign transfers to *every*
other presentation of the same data. -/
theorem bounded_of_tests (sg : SignThresholdEffective) (tests : PhaseTests) : BoundedPhases := by
  obtain ⟨S,hS,hs⟩ := sg
  obtain ⟨b,hb,bad,good⟩ := tests
  have returns (d : Datum) (hd : (b d).1 = true) (M : ℕ) :
      ∃ m : ℕ, M ≤ m ∧ value d m < 0 := by
    obtain ⟨s,β,Q,⟨k,H,a,u,r,hu,hr,rfl,hQ,hn⟩,h⟩ := bad d hd
    have hh : ∀ T : ℕ, ∃ m : ℕ, T ≤ m ∧ dominantPart β Q m m < 0 := by
      rcases h with hfix | ho | ⟨A,B,C,E,ξ,τ,cf,ha,hb',hi,he⟩
      · apply negative_returns hn hQ.2.1
        exact Classical.byContradiction fun hno => hfix (fixed_of_no_osc hQ hn hno)
      · exact negative_returns hn hQ.2.1 ho
      · exact circle_negative cf (rho_pos hn hQ.2.1) ha hb' hi he
    obtain ⟨m,hm,hneg⟩ := hh (max M (S k H))
    rw [max_le_iff] at hm
    refine ⟨m,hm.1,?_⟩
    rw [value_dataOf hu.1]
    exact (signed_at (hs k H a u hu r hr s β Q hQ hn m hm.2)).mpr hneg
  obtain ⟨g,hg,hg'⟩ := find_negative b hb returns
  intro F hF
  let T : Cutoff := fun k H => max (F k H) (S k H)
  let l := fun (_ : ℕ) (d : Datum) => (b d).2
  let L := aggregate l T
  have hL : Computable₂ L := aggregate_comp (g := l) (F := T)
    (Computable.snd.comp (hb.comp Computable.snd)) (Primrec.nat_max.to_comp.comp hF hS)
  refine ⟨L,aggregate g L,hL,aggregate_comp hg hL,
    fun k H => (le_max_left _ _).trans (aggregate_ge l T k H),?_⟩
  intro k H a u hu r hr s β Q hQ hn ht
  let d := dataOf a u r
  have hL' : S k H ≤ L k H := (le_max_right _ _).trans (aggregate_ge l T k H)
  have agree (m : ℕ) (hm : L k H ≤ m) : value d m < 0 ↔ dominantPart β Q m m < 0 := by
    rw [show d = dataOf a u r from rfl, value_dataOf hu.1]
    exact signed_at (hs k H a u hu r hr s β Q hQ hn m (hL'.trans hm))
  cases e : (b d).1 with
  | false =>
    left
    have hp : Presented d β Q := ⟨k,H,a,u,r,hu,hr,rfl,hQ,hn⟩
    have hl : (b d).2 ≤ L k H := aggregate_spec l T hu hr
    intro m hm
    rcases good d e s β Q hp with ⟨hc,ns,no⟩ | h | ⟨A,B,C,E,ξ,τ,cf,ha,he,hcase⟩
    · have high : 8 ≤ dominantCount β Q := by
        by_contra! hlow
        exact hc (residual_six hu hQ hn no ns (by omega))
      rcases ht with h | h | h | h | ⟨h,_⟩
      · exact (ns h).elim
      · exact (no h).elim
      all_goals omega
    · exact h m (by exact_mod_cast hl.trans hm) m
    · rcases hcase with ⟨hx,hb'⟩ | ⟨rfl,hb₀,hb₁,hi,hc⟩
      · exact circle_stable cf ha he hx hb' m (hl.trans hm)
      · exact (critical_not_tame cf (rho_pos hn hQ.2.1) ha hb₀ hb₁ hi hc ht).elim
  | true =>
    right
    obtain ⟨hm,hneg⟩ := hg' (L k H) d e
    refine ⟨⟨g (L k H) d,hm,aggregate_spec g L hu hr,(agree _ hm).mp hneg⟩,?_⟩
    intro _ M
    obtain ⟨m,h₁,h₂⟩ := returns d e (max M (L k H))
    exact ⟨m,(le_max_left _ _).trans h₁,(agree _ ((le_max_right _ _).trans h₁)).mp h₂⟩

/-- An effective depth-first traversal. Each node can emit a local cutoff and
an arbitrary finite list of children. No bound on their number is needed. -/
abbrev Work := ℕ × List ℕ

def pushWork (w t : Work) : Work := (max w.1 t.1, t.2 ++ w.2.tail)

def walkStep (expand : ℕ →. Work) (w : Work) : Part (ℕ ⊕ Work) :=
  Option.casesOn (w.2[0]?) (Part.some (Sum.inl w.1))
    (fun n => (expand n).map fun t => Sum.inr (pushWork w t))

theorem walk_partrec {expand : ℕ →. Work} (h : Partrec expand) :
    Partrec (PFun.fix (walkStep expand)) := by
  have hc : Computable₂ pushWork :=
    (Primrec.nat_max.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd)).pair
    (Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (Primrec.list_tail.to_comp.comp (Computable.snd.comp Computable.fst)))
  apply Partrec.fix
  unfold walkStep
  refine Partrec.optionCasesOn_right
    (Computable.list_getElem?.comp Computable.snd (Computable.const 0))
    (Computable.sumInl.comp Computable.fst) ?_
  exact ((h.comp (Computable.snd (α := Work))).map
    (Computable.sumInr.comp (hc.comp (Computable.fst.comp Computable.fst) Computable.snd)).to₂).to₂

def Clears (expand : ℕ →. Work) (hit : ℕ → ℕ → Prop) (l : List ℕ) : Prop :=
  ∀ a : ℕ, ∃ b : ℕ, b ∈ PFun.fix (walkStep expand) (a,l) ∧ a ≤ b ∧
    ∀ n ∈ l, ∀ m : ℕ, b ≤ m → ¬hit n m

lemma clears_many {expand : ℕ →. Work} {hit : ℕ → ℕ → Prop}
    {l r : List ℕ} (hr : Clears expand hit r)
    (hl : ∀ n ∈ l, ∀ s, Clears expand hit s → Clears expand hit (n :: s)) :
    Clears expand hit (l ++ r) := by
  induction l with
  | nil => exact hr
  | cons n l ih =>
    exact hl n List.mem_cons_self _ (ih fun i hi => hl i (List.mem_cons_of_mem n hi))

/-- The rank is proof data only. It need not be computable. The traversal
does not try to decide membership in the exceptional sets. -/
theorem walk_total {expand : ℕ →. Work} {hit : ℕ → ℕ → Prop}
    (valid : ℕ → Prop) (rank : ℕ → ℕ)
    (localStep : ∀ n, valid n → ∃ t ∈ expand n,
      (∀ j ∈ t.2, valid j ∧ rank j < rank n) ∧
      ∀ m, t.1 ≤ m → hit n m → ∃ j ∈ t.2, hit j m)
    (l : List ℕ) (hl : ∀ n ∈ l, valid n) : Clears expand hit l := by
  have one (n : ℕ) (hn : valid n) : ∀ r, Clears expand hit r → Clears expand hit (n :: r) := by
    induction n using (measure rank).wf.induction with
    | h n ih =>
      intro r hr a
      obtain ⟨t,ht,hnext,hcover⟩ := localStep n hn
      have recs : Clears expand hit (t.2 ++ r) :=
        clears_many hr (fun j hj => ih j (hnext j hj).2 (hnext j hj).1)
      obtain ⟨b,hb,hab,hfree⟩ := recs (max a t.1)
      refine ⟨b,PFun.mem_fix_iff.mpr (.inr ⟨(max a t.1,t.2 ++ r),?_,hb⟩),
        (le_max_left _ _).trans hab,?_⟩
      · exact Part.mem_map (fun t => Sum.inr (pushWork (a,n :: r) t)) ht
      intro i hi m hm hh
      rcases List.mem_cons.mp hi with rfl | h
      · obtain ⟨j,hj,hj'⟩ := hcover m ((le_max_right _ _).trans (hab.trans hm)) hh
        exact hfree j (List.mem_append_left _ hj) m hm hj'
      · exact hfree i (List.mem_append_right _ h) m hm hh
  have empty : Clears expand hit [] := by
    intro a
    exact ⟨a,PFun.mem_fix_iff.mpr (.inl (Part.mem_some _)),le_rfl,by simp⟩
  simpa only [List.append_nil] using clears_many (l := l) empty (fun i hi => one i (hl i hi))

/-- Given a separation factor 1 + 1/(T+1) and coefficient mass C,
the following threshold suffices for the entire subdominant sum. -/
def tailPrice (k : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1 * ((k+1)*(p.2+1))^(k+1) + 1

lemma price_comp : Computable₂ tailPrice :=
  (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
    (primrec_nat_pow.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))) (Primrec.succ.comp Primrec.fst)))).to_comp

def sep (T : ℕ) : ℝ := 1 + 1/((T : ℝ)+1)

lemma price_lt {k m : ℕ} {p : ℕ × ℕ} (hm : tailPrice k p ≤ m) :
    (p.1 : ℝ) * (m : ℝ)^k < (sep p.2)^m := by
  let n := m / (k+1)
  let v := ((k : ℝ)+1)*((p.2 : ℝ)+1)
  have hv : 0 < v := by unfold v; positivity
  have ht : (p.1 : ℝ) * v^(k+1) < m := by
    unfold v
    exact_mod_cast (show p.1 * ((k+1)*(p.2+1))^(k+1) < m from hm)
  have hp : (0 : ℝ) < m := (show 0 ≤ (p.1 : ℝ)*v^(k+1) by positivity).trans_lt ht
  have hn : m < (n+1)*(k+1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mp (Nat.lt_succ_self n)
  have hn' : (m : ℝ) < ((n : ℝ)+1)*((k : ℝ)+1) := by exact_mod_cast hn
  have hb := one_add_mul_le_pow (by
    have h : (0 : ℝ) < 1 / ((p.2 : ℝ)+1) := by positivity
    linarith : (-2 : ℝ) ≤ 1 / ((p.2 : ℝ)+1)) n
  have h1 : (m : ℝ) ≤ v * (sep p.2)^n := by
    refine hn'.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hb hv.le))
    unfold v
    field_simp
    nlinarith
  have h2 : (m : ℝ)^(k+1) ≤ v^(k+1) * (sep p.2)^m := by
    have hs : 1 ≤ sep p.2 := le_add_of_nonneg_right (by positivity)
    have h := pow_le_pow_left₀ hp.le h1 (k+1)
    rw [mul_pow, ← pow_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (Nat.div_mul_le_self m (k+1))) (by positivity))
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hv.le (k+1))
  calc
    _ = (p.1 : ℝ)*v^(k+1) * (m : ℝ)^k := by ring
    _ < (m : ℝ)^(k+1) := by rw [pow_succ' (m : ℝ)]; exact mul_lt_mul_of_pos_right ht (by positivity)
    _ ≤ (sep p.2)^m * v^(k+1) := by rw [mul_comm]; exact h2

def coeffMass (q : ℂ[X]) : ℝ := ∑ j ∈ Finset.range (q.natDegree+1), ‖q.coeff j‖

lemma eval_le_mass {k m : ℕ} (hm : 1 ≤ m) {q : ℂ[X]} (hq : q.natDegree ≤ k) :
    ‖q.eval (m : ℂ)‖ ≤ coeffMass q * (m : ℝ)^k := by
  rw [q.eval_eq_sum_range, coeffMass, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hm) ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hq))
    (norm_nonneg _)

def subIndices {s : ℕ} (β : Fin s → ℂ) := Finset.univ \ dominantIndices β

def Gap {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (p : ℕ × ℕ) (w : ℝ) : Prop :=
  0 < w ∧ w < dominantModulus β ∧
  (∑ i ∈ subIndices β, coeffMass (Q i)) ≤ (p.1 : ℝ) ∧
  ∀ i ∈ subIndices β, ‖β i‖ * sep p.2 ≤ w

theorem subdominant_bound {k H s r : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {w : ℝ} {p : ℕ × ℕ} {m : ℕ}
    (hu : IsRecurrence k H a u) (hr : r < skolemPeriod k)
    (hf : IsClassForm u (skolemPeriod k) r β Q) (hg : Gap β Q p w)
    (hm : tailPrice k p ≤ m) :
    |(u (skolemPeriod k*m+r) : ℝ) - dominantPart β Q m m| < w^m := by
  have hw := hg.1
  have hsep : 0 < sep p.2 := by unfold sep; positivity
  have hcount := classFormCount _ _ _ _ hu r hr s β Q hf
  have hdeg (i : Fin s) : (Q i).natDegree ≤ k := by
    have h : (Q i).natDegree+1 ≤ k :=
      (Finset.single_le_sum (f := fun j => (Q j).natDegree+1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hcount
    omega
  have hm' : 1 ≤ m := by unfold tailPrice at hm; omega
  let f := fun i => (Q i).eval (m : ℂ) * β i ^ m
  have he : ((u (skolemPeriod k*m+r) : ℝ) - dominantPart β Q m m : ℂ) =
      ∑ i ∈ subIndices β, f i := by
    rw [Complex.ofReal_intCast, hf.2.2.2, dominant_real hf, Complex.ofReal_natCast]
    exact (Finset.sum_sdiff_eq_sub (Finset.subset_univ _) (f := f)).symm
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, he]
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hsep.le m)
  calc
    _ ≤ (∑ i ∈ subIndices β, ‖f i‖) * sep p.2^m :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hsep.le _)
    _ ≤ (∑ i ∈ subIndices β, coeffMass (Q i)) * (m : ℝ)^k * w^m := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      dsimp [f]
      rw [norm_mul, norm_pow, mul_assoc, ← mul_pow]
      exact mul_le_mul (eval_le_mass hm' (hdeg i))
        (pow_le_pow_left₀ (by positivity) (hg.2.2.2 i hi) _)
        (by positivity) (by unfold coeffMass; positivity)
    _ ≤ (p.1 : ℝ) * (m : ℝ)^k * w^m := by gcongr; exact hg.2.2.1
    _ < w^m * sep p.2^m := by
      rw [mul_comm (w^m)]
      exact mul_lt_mul_of_pos_right (price_lt hm) (by positivity)

abbrev Seed := (ℕ × ℕ) × List ℕ

/-- Algebraic preprocessing, local to one datum. It suffices to cover visits
below one fixed intermediate exponential scale. The code does not contain
a bound on the last visit. -/
def SeedSpec (seed : Datum → Seed) (valid : ℕ → Prop) (hit : ℕ → ℕ → Prop) : Prop :=
  (∀ d, ∀ n ∈ (seed d).2, valid n) ∧
  ∀ d, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q →
    ∃ w : ℝ, Gap β Q (seed d).1 w ∧
      ∀ m : ℕ, (seed d).1.1 < m → |dominantPart β Q m m| ≤ w^m →
        ∃ n ∈ (seed d).2, hit n m

def initialWork (d : Datum) (seed : Datum → Seed) : Work :=
  (tailPrice d.1.1.length (seed d).1,(seed d).2)

/-- The last-exception bound is a total computable function, although the
transition may diverge on states that cannot occur. -/
theorem tail_of_descent {seed : Datum → Seed} (hseed : Computable seed)
    {valid : ℕ → Prop} {hit : ℕ → ℕ → Prop} (rank : ℕ → ℕ) (hs : SeedSpec seed valid hit)
    {expand : ℕ →. Work} (hex : Partrec expand)
    (localStep : ∀ n, valid n → ∃ t ∈ expand n,
      (∀ j ∈ t.2, valid j ∧ rank j < rank n) ∧
      ∀ m, t.1 ≤ m → hit n m → ∃ j ∈ t.2, hit j m) : RelativeTail := by
  have hi : Computable (fun d => initialWork d seed) :=
    (price_comp.comp (Computable.list_length.comp (Computable.fst.comp Computable.fst))
      (Computable.fst.comp hseed)).pair (Computable.snd.comp hseed)
  have term (d : Datum) := walk_total valid rank localStep (seed d).2 (hs.1 d)
    (tailPrice d.1.1.length (seed d).1)
  choose b hb hb' hmiss using term
  have hc : Computable b := ((walk_partrec hex).comp hi).of_eq_tot hb
  let g := fun (_ : ℕ) (d : Datum) => b d
  let zero : Cutoff := fun _ _ => 0
  refine ⟨aggregate g zero,aggregate_comp (g := g) (F := zero)
    (hc.comp Computable.snd) (Computable.const 0),?_⟩
  intro k H a u hu r hr s β Q hQ hn m hm
  let d := dataOf a u r
  have hd : Presented d β Q := ⟨k,H,a,u,r,hu,hr,rfl,hQ,hn⟩
  obtain ⟨w,hw,hcover⟩ := hs.2 d s β Q hd
  have hl : b d ≤ m := (aggregate_spec g zero hu hr).trans hm
  have hp : tailPrice k (seed d).1 ≤ m := by
    simpa only [d,dataOf,List.length_ofFn] using (hb' d).trans hl
  have hm' : (seed d).1.1 < m := by
    have hx : 1 ≤ ((k+1)*((seed d).1.2+1))^(k+1) := Nat.one_le_pow _ _ (by positivity)
    have hy := Nat.mul_le_mul_left (seed d).1.1 hx
    unfold tailPrice at hp
    omega
  apply (subdominant_bound hu hr hQ hw hp).trans_le
  by_contra! h
  obtain ⟨n,hn',hh⟩ := hcover m hm' h.le
  exact hmiss d n hn' m hl hh

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num

/-- The degree-one, single-chart specialization. No uniform access to the
existential theorem 'coverage' is assumed. -/
abbrev Request := Coeff × (EqPatch × Packet) × RatCode

def requestCode (q : Request) : Input := ((q.1,[q.2.1]),(1,q.2.2))

lemma request_comp : Computable requestCode :=
  (Computable.fst.pair (Computable.list_cons.comp
    (Computable.fst.comp Computable.snd) (Computable.const []))).pair
    ((Computable.const 1).pair (Computable.snd.comp Computable.snd))

def Realization (q : Request) (P : Solvers.Problem) (α : P.K) (p : Patch P.π) : Prop :=
  P.patches = [p] ∧ P.b = 1 ∧ q.1.Represents α ∧ q.2.2.val = P.ε ∧
  q.2.1.1.Encodes α p ∧ P.hKD.Realizes P.f p α q.2.1.2.1 ∧
  P.hA.Realizes P.f p α q.2.1.2.2.1 ∧ P.contact.Presented α p q.2.1.2.2.2

theorem encoded_iff (q : Request) (P : Solvers.Problem) (α : P.K) (p : Patch P.π)
    (hp : P.patches = [p]) : P.Encoded α (requestCode q) ↔ Realization q P α p := by
  simp only [Solvers.Problem.Encoded, requestCode, Realization, hp,
    List.forall₂_cons, List.forall₂_nil_left_iff, and_true, true_and, eq_comm (a := (1 : ℕ))]
  tauto

/-- Use the actual output polynomial and selected chart, without replacing
the exceptional locus by just an affine hypersurface. -/
theorem cut_singleton {P : Solvers.Problem} {α : P.K} {p : Patch P.π}
    {e : Cut} {C : ℤ} (hp : P.patches = [p]) (hs : P.Solved α e C) :
    e.1 = 0 ∧ IsClosed (P.exception α p e.2) ∧
      P.exception α p e.2 ≠ Set.univ ∧ P.Correct (P.exception α p e.2) C := by
  obtain ⟨p',hi,h⟩ := hs
  rw [hp] at hi
  cases hidx : e.1 with
  | zero =>
    rw [hidx] at hi
    have he : p = p' := Option.some.inj hi
    subst p'
    exact ⟨rfl,h⟩
  | succ n => simp [hidx] at hi

def Excess (P : Solvers.Problem) (Z : Set P.X) (C : ℤ) : Prop :=
  ∃ x : AlgPt P.π, supp x.val ∉ Z ∧ supp x.val ∉ P.D.support ∧
    ∃ F : FieldOfDefinition x, Module.finrank P.K F.F ≤ 1 ∧
      ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x.val →
        P.contact.count ⟨F.desc.val⟩ + normalizedLogDiscriminant F.F +
          (P.ε : ℝ) * P.hA.height y + C < P.hKD.height y

theorem no_excess {P : Solvers.Problem} {Z : Set P.X} {C : ℤ}
    (hc : P.Correct Z C) : ¬ Excess P Z C := by
  rintro ⟨x,hx,hd,F,hf,h⟩
  obtain ⟨⟨y,hy,_⟩,hb⟩ := hc x hx hd F (hf.trans P.degree_pos)
  exact (h y hy).not_ge (hb y hy)

abbrev Response := ℕ → Poly × ℤ →. Work

def expandEV (f : Input →. Cut × ℤ) (ask : ℕ →. Request) (respond : Response)
    (n : ℕ) : Part Work :=
  (ask n).bind fun q => (f (requestCode q)).bind fun a => respond n (a.1.2,a.2)

theorem expand_partrec {f : Input →. Cut × ℤ} {ask : ℕ →. Request} {respond : Response}
    (hf : Partrec f) (ha : Partrec ask) (hr : Partrec₂ respond) :
    Partrec (expandEV f ask respond) := by
  unfold expandEV
  apply ha.bind
  exact ((hf.comp (request_comp.comp Computable.snd)).bind
    (hr.comp (Computable.fst.comp Computable.fst)
      ((Computable.snd.comp (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd))).to₂).to₂

/-- The missing local arithmetic geometry. The response program only sees
the node, the output polynomial and the integer constant. Its children
must drop in rank for every proper closed cut. Correctness may be carried
as an invariant to a subsequent query (e.g. the second height estimate). -/
def Charts (valid : ℕ → Prop) (rank : ℕ → ℕ) (hit : ℕ → ℕ → Prop)
    (ask : ℕ →. Request) (respond : Response) : Prop :=
  ∀ n, valid n → ∃ q ∈ ask n, ∃ (P : Solvers.Problem) (α : P.K) (p : Patch P.π),
    Realization q P α p ∧
    ∀ (h : Poly) (C : ℤ), 0 < C →
      let Z := P.exception α p h
      IsClosed Z → Z ≠ Set.univ → ∃ t ∈ respond n (h,C),
        (∀ j ∈ t.2, rank j < rank n) ∧
        (P.Correct Z C → ∀ j ∈ t.2, valid j) ∧
        (∀ m, t.1 ≤ m → hit n m → (∃ j ∈ t.2, hit j m) ∨ Excess P Z C)

/-- A local certificate independent of the solver. It contains neither
a solver, nor a total last-exception bound, nor a uniform box maximum. -/
def ArithmeticCharts : Prop :=
  ∃ (seed : Datum → Seed) (valid : ℕ → Prop) (rank : ℕ → ℕ) (hit : ℕ → ℕ → Prop)
    (ask : ℕ →. Request) (respond : Response),
    Computable seed ∧ Partrec ask ∧ Partrec₂ respond ∧
    SeedSpec seed valid hit ∧ Charts valid rank hit ask respond

theorem ev_of_charts (h : ArithmeticCharts) : EVTailPort := by
  obtain ⟨seed,valid,rank,hit,ask,respond,hseed,ha,hr,hs,hchart⟩ := h
  intro f hf hu
  apply tail_of_descent hseed rank hs (expand_partrec hf ha hr)
  intro n hn
  obtain ⟨q,hq,P,α,p,hh,handle⟩ := hchart n hn
  obtain ⟨e,C,he,hC,hs'⟩ :=
    hu _ P α ((encoded_iff q P α p hh.1).mpr hh)
  obtain ⟨_,hcl,hproper,hcorrect⟩ := cut_singleton hh.1 hs'
  obtain ⟨t,ht,drop,preserve,cover⟩ := handle e.2 C hC hcl hproper
  refine ⟨t, Part.mem_bind hq (Part.mem_bind he ht), fun i hi =>
    ⟨preserve hcorrect i hi,drop i hi⟩, ?_⟩
  exact fun m hm hhit => (cover m hm hhit).resolve_right (no_excess hcorrect)

theorem fromTrusted (charts : ArithmeticCharts) (tests : PhaseTests) :
    SkolemPositivity.Statement := by
  obtain ⟨f,hf,h⟩ := (Solvers.solve_correct : EVSpec)
  have tail := ev_of_charts charts f hf h
  exact reduce31 listFactsW10 forms_proved tail
    (phases_of_bounded (bounded_of_tests (clause03 tail) tests))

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
#print axioms Row31.value_dataOf
#print axioms Row31.aggregate_spec
#print axioms Row31.presented_pos
#print axioms Row31.one_sided_returns
#print axioms Row31.circle_negative
#print axioms Row31.circle_stable
#print axioms Row31.no_negative_lead
#print axioms Row31.critical_not_tame
#print axioms Row31.find_negative
#print axioms Row31.bounded_of_tests
#print axioms Row31.walk_partrec
#print axioms Row31.walk_total
#print axioms Row31.price_lt
#print axioms Row31.subdominant_bound
#print axioms Row31.tail_of_descent
#print axioms Row31.encoded_iff
#print axioms Row31.cut_singleton
#print axioms Row31.no_excess
#print axioms Row31.expand_partrec
#print axioms Row31.ev_of_charts
#print axioms Row31.lead_real
#print axioms Row31.vanishing_mean
#print axioms Row31.fixed_of_no_osc
#print axioms Row31.unique_top_stable
#print axioms Row31.small_residual
#print axioms Row31.twice_order
#print axioms Row31.ratio_period
#print axioms Row31.lift_base
#print axioms Row31.base_positive
#print axioms Row31.power_injective
#print axioms Row31.residual_six
