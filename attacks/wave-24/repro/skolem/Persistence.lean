import Mathlib
import SkolemPositivity

-- SOURCE DirectArrow_Tier1_SkolemPositivity_Row31_v2
section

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


end Row31
end
end

-- SOURCE row31_phasetests.Guard
section


set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace CheckP5
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Module Row31 Row31List

def guard (d : Datum) : Prop :=
  0 < d.1.1.length ∧ d.1.2.length = d.1.1.length ∧ d.1.1.headD 0 ≠ 0 ∧
  d.2 < skolemPeriod d.1.1.length ∧ ∃ j < d.1.1.length, value d j ≠ 0

theorem guard_prim : PrimrecPred guard := by
  have hk : Primrec (fun d : Datum => d.1.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have hv : Primrec (fun p : ℕ × Datum => value p.2 p.1) :=
    listRecurrence_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp
        (skolemPeriod_primrec.comp (hk.comp Primrec.snd)) Primrec.fst)
        (Primrec.snd.comp Primrec.snd))
  have hn : PrimrecRel (fun j d => value d j ≠ 0) :=
    PrimrecPred.not (Primrec.eq.comp hv (Primrec.const 0))
  have hh : Primrec (fun d : Datum => d.1.1.headD 0) :=
    ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.const 0)).of_eq fun _ => List.headD_eq_getD.symm
  exact (Primrec.nat_lt.comp (Primrec.const 0) hk).and
    ((Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) hk).and
    ((PrimrecPred.not (Primrec.eq.comp hh (Primrec.const 0))).and
    ((Primrec.nat_lt.comp Primrec.snd (skolemPeriod_primrec.comp hk)).and
    (hn.exists_mem_list.comp (Primrec.list_range.comp hk) Primrec.id |>.of_eq
      fun _ => by simp only [List.mem_range, id_eq]))))

lemma head_iff {k : ℕ} (a : Fin k → ℤ) (hk : 0 < k) :
    (recurrenceCharPoly a).coeff 0 ≠ 0 ↔ (List.ofFn a).headD 0 ≠ 0 := by
  cases k with
  | zero => omega
  | succ k =>
    simp [recurrenceCharPoly, coeff_zero_eq_eval_zero, eval_finsetSum,
      Fin.sum_univ_succ, List.ofFn_succ]

lemma zeros {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsLinearRecurrence a u) (hk : 0 < k) (P r : ℕ)
    (hz : ∀ i < k, u (P*i+r) = 0) (m : ℕ) : u (P*m+r) = 0 := by
  let E := recC a
  let _ : FiniteDimensional ℂ E.solSpace := Module.Finite.of_basis E.basis
  let T := step E ^ P
  have hd : T.charpoly.natDegree = k := by
    rw [LinearMap.charpoly_natDegree, E.toInit.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    rfl
  have hn : T.charpoly ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hd
    omega
  have sol : E.IsSolution (fun n => (u n : ℂ)) := by
    intro n
    change (u (n+k) : ℂ) = ∑ i : Fin k, (a i : ℂ) * (u (n+i) : ℂ)
    rw [hu n, Int.cast_sum]
    simp
  let v : E.solSpace := ⟨fun n => (u n : ℂ), sol⟩
  have he (i : ℕ) : ((T ^ i) v).val r = (u (P*i+r) : ℂ) := by
    unfold T
    rw [← pow_mul, step_pow, Nat.add_comm]
  have hq := (natDegree_modByMonic_lt (X ^ m) T.charpoly_monic hn).trans_eq hd
  suffices h : (u (P*m+r) : ℂ) = 0 by exact_mod_cast h
  rw [← he, T.pow_eq_aeval_mod_charpoly, aeval_eq_sum_range' hq]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [he, hz i (Finset.mem_range.mp hi), Int.cast_zero, smul_zero]

theorem guard_iff (d : Datum) :
    guard d ↔ ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q := by
  constructor
  · rcases d with ⟨⟨a,w⟩,r⟩
    rintro ⟨hk,hw,ha,hr,j,hj,hj'⟩
    change w.length = a.length at hw
    have hrL : IsRecList a w :=
      ⟨hw, (head_iff a.get hk).mpr (by rw [List.ofFn_get]; exact ha)⟩
    obtain ⟨hgt,_,_,hrec,_⟩ := listFactsW10
    have hu := hrec a w hrL
    have hd : ((a,w),r) = dataOf a.get (listRecurrence a w) r := by
      unfold dataOf
      rw [List.ofFn_get]
      congr 2
      apply List.ext_getElem
      · simp [hw]
      · intro i h hi
        rw [List.getElem_ofFn, listRecurrence_initial _ _ i h, List.getD_eq_getElem _ _ h]
    obtain ⟨s,β,Q,hf⟩ := classFormExists _ _ _ _ hu r hr
    refine ⟨s,β,Q,_,_,_,_,_,hu,hr,hd,hf,?_⟩
    by_contra! hs
    have e := hf.2.2.2 j
    have hs0 := Nat.eq_zero_of_le_zero hs
    subst s
    simp [expPolySum] at e
    exact hj' e
  · rintro ⟨s,β,Q,h⟩
    have hk := presented_pos h
    obtain ⟨k,H,a,u,r,hu,hr,rfl,hf,hs⟩ := h
    simp only [guard, dataOf, List.length_ofFn] at hk ⊢
    refine ⟨hk,True.intro,(head_iff a hk).mp hu.2.1,hr,?_⟩
    by_contra! h0
    have hz (j : ℕ) (hj : j < k) : u (skolemPeriod k * j + r) = 0 := by
      rw [← value_dataOf hu.1]
      exact h0 j hj
    have hem : IsClassForm u (skolemPeriod k) r (Fin.elim0 : Fin 0 → ℂ)
        (Fin.elim0 : Fin 0 → ℂ[X]) := by
      refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
      intro m
      simp [expPolySum, zeros hu.1 hk _ _ hz m]
    obtain ⟨e,_⟩ := unique_form hf hem
    exact Fin.elim0 (e ⟨0,hs⟩)

theorem presented_computable :
    ComputablePred (fun d => ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q) :=
  guard_prim.computablePred.of_eq guard_iff
end CheckP5
end
end

-- SOURCE row31_phasetests.Presentation
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

/-! Finite presentation tests. Use the actual class form (available after the
nonempty guard) as the other summand, so the same annihilator proof works twice. -/
noncomputable section
namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Module

variable {s t : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
  {γ : Fin t → ℂ} {R : Fin t → ℂ[X]} {d : Datum}

def kill (b : Fin s → ℂ) (q : Fin s → ℂ[X]) : ℂ[X] :=
  ∏ i, (X - C (b i))^((q i).natDegree + 1)

lemma kill_monic (b : Fin s → ℂ) (q : Fin s → ℂ[X]) : (kill b q).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

lemma kill_degree (b : Fin s → ℂ) (q : Fin s → ℂ[X]) :
    (kill b q).natDegree = ∑ i, ((q i).natDegree + 1) := by
  unfold kill
  rw [natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]

lemma annihilate (b : Fin s → ℂ) (q : Fin s → ℂ[X]) :
    aeval shift (kill b q) (expPolySum b q) = 0 := by
  have hs : expPolySum b q = ∑ i, term (b i) (q i) := by
    funext n
    simp [expPolySum,term]
  rw [hs, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hd : (X - C (b i))^((q i).natDegree+1) ∣ kill b q :=
    Finset.dvd_prod_of_mem (fun j => (X - C (b j))^((q j).natDegree+1)) hi
  obtain ⟨f,hf⟩ := hd
  have hh : ((shift - b i • 1)^((q i).natDegree+1)) (term (b i) (q i)) = 0 := by
    funext n
    rw [term_pow, (q i).fwdDiff_iter_degree_add_one_eq_zero]
    simp
  rw [hf, mul_comm, map_mul, Module.End.mul_apply, map_pow, map_sub, aeval_X, aeval_C,
    Module.algebraMap_end_eq_smul_id]
  exact (congrArg (aeval shift f) hh).trans (map_zero _)

lemma shift_read (n : ℕ) (v : SeqC) : (shift^n) v 0 = v n := by
  suffices ∀ j, (shift^n) v j = v (j+n) by simpa using this 0
  induction n with
  | zero => simp
  | succ n ih =>
    intro j
    rw [pow_succ',Module.End.mul_apply]
    change (shift^n) v (j+1) = _
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

lemma initial_zero {f : SeqC} {p : ℂ[X]} (hp : p.Monic)
    (hk : aeval shift p f = 0) (hz : ∀ i < p.natDegree, f i = 0) : f = 0 := by
  by_cases h : p = 1
  · simpa [h] using hk
  funext n
  have hq := natDegree_modByMonic_lt (X^n) hp h
  have he : aeval shift (X^n %ₘ p) f = (shift^n) f := by
    have hu := congrArg (fun q => aeval shift q f) (modByMonic_add_div (X^n) p)
    simp only [mul_comm p, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hk,
      map_zero, add_zero, aeval_X_pow] at hu
    exact hu
  change f n = 0
  rw [← shift_read n f, ← he, aeval_eq_sum_range' hq]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [shift_read, hz i (Finset.mem_range.mp hi), smul_zero]

theorem agree {k : ℕ} (hb : ∑ i, ((Q i).natDegree+1) ≤ k)
    (hg : ∑ i, ((R i).natDegree+1) ≤ k)
    (h : ∀ j < 2*k, expPolySum β Q j = expPolySum γ R j) :
    expPolySum β Q = expPolySum γ R := by
  apply sub_eq_zero.mp
  apply initial_zero ((kill_monic β Q).mul (kill_monic γ R))
  · rw [map_sub]
    have hl : aeval shift (kill β Q * kill γ R) (expPolySum β Q) = 0 := by
      rw [mul_comm,map_mul,Module.End.mul_apply,annihilate,map_zero]
    rw [hl,map_mul,Module.End.mul_apply,annihilate,map_zero,sub_zero]
  · rw [(kill_monic β Q).natDegree_mul (kill_monic γ R),kill_degree,kill_degree]
    exact fun i hi => sub_eq_zero.mpr (h i (by omega))

def Sample (d : Datum) (b : Fin s → ℂ) (q : Fin s → ℂ[X]) : Prop :=
  0 < s ∧ Function.Injective b ∧ (∀ i, b i ≠ 0) ∧ (∀ i, q i ≠ 0) ∧
  (∑ i, ((q i).natDegree+1)) ≤ d.1.1.length ∧
  ∀ j < 2*d.1.1.length, (value d j : ℂ) = expPolySum b q j

lemma sampled (h : Presented d β Q) : Sample d β Q := by
  obtain ⟨k,H,a,u,r,hu,hr,rfl,hf,hs⟩ := h
  refine ⟨hs,hf.1,hf.2.1,hf.2.2.1,?_,fun j _ => ?_⟩
  · simpa only [dataOf,List.length_ofFn] using classFormCount k H a u hu r hr s β Q hf
  · rw [value_dataOf hu.1,hf.2.2.2]

theorem presented_iff : Presented d β Q ↔ CheckP5.guard d ∧ Sample d β Q := by
  refine ⟨fun h => ⟨(CheckP5.guard_iff d).mpr ⟨_,_,_,h⟩,sampled h⟩, ?_⟩
  rintro ⟨hg,hs,h₁,h₂,h₃,h₄,h₅⟩
  obtain ⟨t,b,q,hb⟩ := (CheckP5.guard_iff d).mp hg
  obtain ⟨_,_,_,_,hq,hv⟩ := sampled hb
  have he := agree (β := β) (γ := b) h₄ hq (fun i hi => (h₅ i hi).symm.trans (hv i hi))
  obtain ⟨k,H,a,u,r,hu,hr,hd,hf,_⟩ := hb
  exact ⟨k,H,a,u,r,hu,hr,hd,⟨h₁,h₂,h₃,fun j => (hf.2.2.2 j).trans (congrFun he.symm j)⟩,hs⟩

theorem same_form (h : Presented d β Q) (g : Presented d γ R) :
    ∃ e : Fin s ≃ Fin t, ∀ i, β i = γ (e i) ∧ Q i = R (e i) := by
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := sampled h
  obtain ⟨_,g₁,g₂,g₃,g₄,g₅⟩ := sampled g
  have he := agree (β := β) (γ := γ) h₄ g₄ (fun i hi => (h₅ i hi).symm.trans (g₅ i hi))
  obtain ⟨k,H,a,u,r,hu,hr,_,hf,_⟩ := h
  exact unique_form hf (show IsClassForm u (skolemPeriod k) r γ R from
    ⟨g₁,g₂,g₃,fun j => (hf.2.2.2 j).trans (congrFun he j)⟩)

end Row31.Phase
end
end

-- SOURCE row31_phasetests.BoundedWalk
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

/-! The exact relation box, including torsion. The induction does not divide a relation
by a common factor. Its conclusion works for every additive predicate on exponents. -/
namespace Row31.Walk
open Polynomial Module

def bound (s d D : ℕ) : ℕ := d^2 * (1 + 2^(d+1) * D^(2*s*d))^d

variable {K : Type*} [Field K] {s d D : ℕ}

def mono (z : Fin s → K) (e : Fin s → ℤ) : K := ∏ i, z i ^ e i

def box (e : Fin s → ℤ) (m : ℕ) : Prop := ∀ i, |e i| ≤ (m : ℤ)

def walk (e : Fin s → ℤ) (m j : ℕ) : Fin s → ℤ := fun i => j * e i / (m : ℤ)

lemma div_bounds (x : ℤ) {m : ℕ} (hm : 0 < m) :
    0 ≤ x - x / (m : ℤ) * m ∧ x - x / (m : ℤ) * m < m := by
  have h : (0 : ℤ) < m := by exact_mod_cast hm
  have h₁ := Int.ediv_mul_le x h.ne'
  have h₂ := (Int.ediv_le_iff_le_mul h).mp (le_refl (x / (m : ℤ)))
  omega

/-- The floor increments, and the complementary increments around the period,
are bounded by the lengths of the two arcs. This also handles negative coordinates. -/
lemma arcs (e : Fin s → ℤ) {m i j : ℕ} (he : box e m) (hi : i < j) (hj : j ≤ m) :
    box (walk e m j - walk e m i) (j-i) ∧
    box (e - (walk e m j - walk e m i)) (m-(j-i)) := by
  have hm : 0 < m := by omega
  have h : (0 : ℤ) < m := by exact_mod_cast hm
  have aux (x y a : ℤ) (ha : 0 ≤ a) (hxy : -(m : ℤ) < y - x*m)
      (hyx : y - x*m < (m : ℤ)) (hy : |y| ≤ a*m) : |x| ≤ a := by
    rw [abs_le] at hy ⊢
    constructor
    · by_contra! hn
      have ht := mul_le_mul_of_nonneg_right (show x ≤ -a-1 by omega) h.le
      nlinarith
    · by_contra! hn
      have ht := mul_le_mul_of_nonneg_right (show a+1 ≤ x by omega) h.le
      nlinarith
  have step (k : Fin s) (a : ℤ) (ha : 0 ≤ a) : |a * e k| ≤ a*m := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (he k) ha
  constructor <;> intro k <;> simp only [Pi.sub_apply, walk, Nat.cast_sub hi.le,
    Nat.cast_sub (show j-i ≤ m by omega)] <;>
    obtain ⟨u,v⟩ := div_bounds ((i : ℤ) * e k) hm <;>
    obtain ⟨w,t⟩ := div_bounds ((j : ℤ) * e k) hm
  · exact aux _ _ _ (by omega) (by nlinarith) (by nlinarith) (step k _ (by omega))
  · exact aux _ _ _ (by omega) (by nlinarith) (by nlinarith) (step k _ (by omega))

lemma mono_sub {z : Fin s → K} (hz : ∀ i, z i ≠ 0) (e f : Fin s → ℤ) :
    mono z (e - f) = mono z e / mono z f := by
  unfold mono
  simp only [Pi.sub_apply, fun i => zpow_sub₀ (hz i), Finset.prod_div_distrib]

lemma mono_ne {z : Fin s → K} (hz : ∀ i, z i ≠ 0) (e : Fin s → ℤ) :
    mono z e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i)

section Counting
variable [NumberField K]

lemma coeff_bound {x : K} (hx : IsIntegral ℤ x) (hD : 0 < D)
    (hd : finrank ℚ K ≤ d) (h : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ (D : ℝ)^(2*s)) (i : ℕ) :
    |(minpoly ℤ x).coeff i| ≤ ((2^d * D^(2*s*d) : ℕ) : ℤ) := by
  have one : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h₁ := NumberField.Embeddings.coeff_bdd_of_norm_le h i
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, coeff_map, eq_intCast,
    Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (one_le_pow₀ one)] at h₁
  rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, mul_comm, pow_mul]
  apply h₁.trans
  apply mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ one) hd) _ (by positivity) (by positivity)
  exact_mod_cast (Nat.choose_le_two_pow (finrank ℚ K) _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hd)

/-- At most d choices of degree, d bounded integer coefficients and d roots.
The coefficient of degree d, if present, is forced by monicity. -/
theorem count (S : Finset K) (hD : 0 < D) (hd : finrank ℚ K ≤ d)
    (hint : ∀ x ∈ S, IsIntegral ℤ x)
    (hb : ∀ x ∈ S, ∀ φ : K →+* ℂ, ‖φ x‖ ≤ (D : ℝ)^(2*s)) :
    S.card ≤ bound s d D := by
  classical
  let C := 2^d * D^(2*s*d)
  let T := S.image (minpoly ℤ)
  let I := Finset.Icc (-(C : ℤ)) (C : ℤ)
  let V : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => I)
  let code (p : ℤ[X]) := (p.natDegree, fun i : Fin d => p.coeff (i : ℕ))
  have spec (p : ℤ[X]) (hp : p ∈ T) : p.Monic ∧ 0 < p.natDegree ∧ p.natDegree ≤ d ∧
      ∀ i, |p.coeff i| ≤ (C : ℤ) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have hi := hint x hx
    refine ⟨minpoly.monic hi, minpoly.natDegree_pos hi, ?_, coeff_bound hi hD hd (hb x hx)⟩
    rw [← (minpoly.monic hi).natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi]
    exact (minpoly.natDegree_le x).trans hd
  have nT : T.card ≤ ((Finset.Icc 1 d) ×ˢ V).card := by
    apply Finset.card_le_card_of_injOn code
    · intro p hp
      obtain ⟨_,h₁,h₂,h₃⟩ := spec p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,h₂⟩, Fintype.mem_piFinset.mpr
        fun i => Finset.mem_Icc.mpr (abs_le.mp (h₃ i))⟩
    · intro p hp q hq he
      obtain ⟨h₁,_,h₂,_⟩ := spec p hp
      obtain ⟨h₃,_,_,_⟩ := spec q hq
      obtain ⟨hdeg,hc⟩ := Prod.mk.inj he
      ext i
      by_cases hi : i < d
      · exact congrFun hc ⟨i,hi⟩
      rcases (h₂.trans (le_of_not_gt hi)).eq_or_lt with h|h
      · rw [← h, coeff_natDegree, h₁.leadingCoeff, hdeg, coeff_natDegree, h₃.leadingCoeff]
      · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (hdeg ▸ h : q.natDegree < i)]
  have nI : I.card = 1 + 2^(d+1) * D^(2*s*d) := by
    rw [show 1 + 2^(d+1) * D^(2*s*d) = 1 + 2*C by unfold C; ring]
    unfold I
    rw [Int.card_Icc]
    omega
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, V, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nI] at nT
  let rootsK (p : ℤ[X]) := (p.aroots K).toFinset
  have hr (p : ℤ[X]) (hp : p ∈ T) : (rootsK p).card ≤ d := by
    apply (Multiset.toFinset_card_le _).trans
    exact (card_roots' _).trans (natDegree_map_le.trans (spec p hp).2.2.1)
  have sub : S ⊆ T.biUnion rootsK := by
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨minpoly ℤ x, Finset.mem_image_of_mem _ hx, ?_⟩
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨minpoly.ne_zero (hint x hx), minpoly.aeval ℤ x⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul T rootsK d hr).trans
    ((Nat.mul_le_mul_right d nT).trans ?_))
  unfold bound
  exact le_of_eq (by ring)

end Counting

/-- Integer remainders even when the original exponents are negative. -/
def remExp (e : Fin s → ℤ) (m j : ℕ) (i : Fin s) : ℕ :=
  ((j : ℤ) * e i - walk e m j i * m).toNat

lemma rem_lt (e : Fin s → ℤ) {m : ℕ} (hm : 0 < m) (j : ℕ) (i : Fin s) :
    remExp e m j i < m := by
  have h := div_bounds ((j : ℤ) * e i) hm
  unfold remExp walk
  omega

lemma walk_power {z : Fin s → K} (hz : ∀ i, z i ≠ 0) {e : Fin s → ℤ}
    (he : mono z e = 1) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ((D : K)^s * mono z (walk e m j))^m =
      (D : K)^(s*m) * ∏ i, (z i)⁻¹ ^ remExp e m j i := by
  rw [mul_pow, ← pow_mul]
  congr 1
  calc
    _ = (mono z (walk e m j))^m / (mono z e)^j := by rw [he, one_pow, div_one]
    _ = _ := by
      unfold mono
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hh : (remExp e m j i : ℤ) = (j : ℤ) * e i - walk e m j i * m :=
        Int.toNat_of_nonneg (div_bounds _ hm).1
      rw [← zpow_natCast, ← zpow_natCast (z i ^ e i), ← zpow_mul, ← zpow_mul,
        ← zpow_sub₀ (hz i), inv_pow, ← zpow_natCast, ← zpow_neg, hh]
      congr 1
      ring

lemma walk_integral {z : Fin s → K} (hz : ∀ i, z i ≠ 0)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹)) {e : Fin s → ℤ}
    (he : mono z e = 1) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    IsIntegral ℤ ((D : K)^s * mono z (walk e m j)) := by
  apply IsIntegral.of_pow hm
  rw [walk_power hz he hm, Nat.mul_comm s m, pow_mul,
    show ((D : K)^m)^s = ∏ _i : Fin s, (D : K)^m by simp, ← Finset.prod_mul_distrib]
  refine IsIntegral.prod _ fun i _ => ?_
  have hr := rem_lt e hm j i
  have hx := ((isIntegral_natCast (R := ℤ) (B := K) D).pow (m - remExp e m j i)).mul
    ((hi i).pow (remExp e m j i))
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr.le] at hx
  exact hx

lemma walk_norm {z : Fin s → K} (hz : ∀ i, z i ≠ 0) (hD : 0 < D)
    (φ : K →+* ℂ) (hb : ∀ i, ‖φ (z i)⁻¹‖ ≤ D) {e : Fin s → ℤ}
    (he : mono z e = 1) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ‖φ ((D : K)^s * mono z (walk e m j))‖ ≤ (D : ℝ)^(2*s) := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hm.ne').mp
  rw [← norm_pow, ← map_pow, walk_power hz he hm, map_mul, map_pow, map_natCast,
    map_prod, norm_mul, norm_pow, Complex.norm_natCast, norm_prod]
  calc
    _ ≤ (D : ℝ)^(s*m) * ∏ _i : Fin s, (D : ℝ)^m := by
      gcongr with i
      rw [map_pow, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hb i) _).trans
        (pow_le_pow_right₀ (by exact_mod_cast hD : (1 : ℝ) ≤ D) (rem_lt e hm j i).le)
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
      congr 1
      ring

section Generation
variable [NumberField K] {z : Fin s → K}

lemma collision (hz : ∀ i, z i ≠ 0) (hD : 0 < D) (hd : finrank ℚ K ≤ d)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹))
    (hb : ∀ φ : K →+* ℂ, ∀ i, ‖φ (z i)⁻¹‖ ≤ D)
    {e : Fin s → ℤ} (he : mono z e = 1) {m : ℕ} (hm : 0 < m) :
    ∃ i j : ℕ, i < j ∧ j ≤ bound s d D ∧ mono z (walk e m j - walk e m i) = 1 := by
  classical
  let y (j : ℕ) := (D : K)^s * mono z (walk e m j)
  let R := Finset.range (bound s d D + 1)
  have h : (R.image y).card ≤ bound s d D := by
    apply count _ hD hd
    · intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact walk_integral hz hi he hm j
    · intro x hx φ
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact walk_norm hz hD φ (hb φ) he hm j
  have hlt : (R.image y).card < R.card := by
    rw [show R.card = bound s d D + 1 from Finset.card_range _]
    exact Nat.lt_succ_of_le h
  obtain ⟨i,hi',j,hj',hne,heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun k hk => Finset.mem_image_of_mem y hk)
  have mk (a b : ℕ) (ha : a < b) (hb' : b ∈ R) (heq' : y a = y b) :
      ∃ i j : ℕ, i < j ∧ j ≤ bound s d D ∧ mono z (walk e m j - walk e m i) = 1 := by
    refine ⟨a,b,ha,Nat.le_of_lt_succ (Finset.mem_range.mp hb'),?_⟩
    rw [mono_sub hz, div_eq_one_iff_eq (mono_ne hz _)]
    exact mul_left_cancel₀ (pow_ne_zero s (Nat.cast_ne_zero.mpr hD.ne' : (D : K) ≠ 0)) heq'.symm
  exact hne.lt_or_gt.elim (fun h' => mk i j h' hj' heq) (fun h' => mk j i h' hi' heq.symm)

/-- Each exact relation is a sum of box relations. In particular no saturation step
is needed, even for a tuple consisting entirely of roots of unity. -/
theorem generate (hz : ∀ i, z i ≠ 0) (hD : 0 < D) (hd : finrank ℚ K ≤ d)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹))
    (hb : ∀ φ : K →+* ℂ, ∀ i, ‖φ (z i)⁻¹‖ ≤ D)
    (P : (Fin s → ℤ) → Prop) (add : ∀ a b, P a → P b → P (a+b))
    (small : ∀ e, box e (bound s d D) → mono z e = 1 → P e)
    (e : Fin s → ℤ) (he : mono z e = 1) : P e := by
  suffices ∀ m : ℕ, ∀ f : Fin s → ℤ, box f m → mono z f = 1 → P f by
    refine this (Finset.univ.sup fun i => (e i).natAbs) e (fun i => ?_) he
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun i => (e i).natAbs) (Finset.mem_univ i))
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro f hf hrel
    by_cases h : m ≤ bound s d D
    · exact small f (fun i => (hf i).trans (by exact_mod_cast h)) hrel
    obtain ⟨i,j,hij,hj,hq⟩ := collision hz hD hd hi hb hrel (show 0 < m by omega)
    let q := walk f m j - walk f m i
    obtain ⟨hq₁,hq₂⟩ := arcs f hf hij (hj.trans (le_of_not_ge h))
    have hs := small q (fun a => (hq₁ a).trans (by omega)) hq
    have hr : mono z (f-q) = 1 := by rw [mono_sub hz, hrel, show mono z q = 1 from hq, div_one]
    have hp := ih (m-(j-i)) (by omega) (f-q) hq₂ hr
    simpa only [sub_add_cancel] using add (f-q) q hp hs

theorem in_span (hz : ∀ i, z i ≠ 0) (hD : 0 < D) (hd : finrank ℚ K ≤ d)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹))
    (hb : ∀ φ : K →+* ℂ, ∀ i, ‖φ (z i)⁻¹‖ ≤ D)
    (e : Fin s → ℤ) (he : mono z e = 1) :
    e ∈ Submodule.span ℤ {f | box f (bound s d D) ∧ mono z f = 1} :=
  generate hz hD hd hi hb (fun f => f ∈ Submodule.span ℤ
    {g | box g (bound s d D) ∧ mono z g = 1}) (fun _ _ => Submodule.add_mem _)
    (fun _ hf hr => Submodule.subset_span ⟨hf,hr⟩) e he

theorem test_box {L : Type*} [Field L] (w : Fin s → L) (hw : ∀ i, w i ≠ 0)
    (hz : ∀ i, z i ≠ 0) (hD : 0 < D) (hd : finrank ℚ K ≤ d)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹))
    (hb : ∀ φ : K →+* ℂ, ∀ i, ‖φ (z i)⁻¹‖ ≤ D) :
    (∀ e, box e (bound s d D) → mono z e = 1 → mono w e = 1) ↔
    ∀ e, mono z e = 1 → mono w e = 1 := by
  refine ⟨fun h => generate hz hD hd hi hb (fun f => mono w f = 1) ?_ h, fun h e _ => h e⟩
  intro a b ha hb'
  unfold mono at *
  simp only [Pi.add_apply, fun i => zpow_add₀ (hw i), Finset.prod_mul_distrib, ha, hb', one_mul]

end Generation
end Row31.Walk
end

-- SOURCE row31_phasetests.Orbit
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

/-! Orbit closure by the Cesàro binomial kernel. We clear the common positive
denominator and sum the geometric error before dividing by the sample length. -/
noncomputable section
namespace Row31.Walk
open Filter Topology
open scoped ComplexConjugate

private lemma geom_lower (c v : ℂ) (hv : ‖v‖ = 1) (hv' : v ≠ 1) (n : ℕ) :
    -(‖c‖ * (2 / ‖v-1‖)) ≤ ∑ j ∈ Finset.range n, (c*v^j).re := by
  rw [← Complex.re_sum, ← Finset.mul_sum, geom_sum_eq hv']
  apply le_trans _ (neg_le.mpr (show -(c * ((v^n - 1)/(v-1))).re ≤
    ‖c * ((v^n - 1)/(v-1))‖ from (neg_le_abs _).trans (Complex.abs_re_le_norm _)))
  apply neg_le_neg
  rw [norm_mul,norm_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [norm_pow,hv,one_pow,norm_one]; norm_num)

private lemma cesaro {ι : Type} [Fintype ι] (c v : ι → ℂ) (hv : ∀ i, ‖v i‖ = 1)
    (hc : ∀ i j, v i = v j → 0 ≤ (c i * conj (c j)).re)
    (M : ℝ) (h : ∀ m : ℕ, ‖∑ i, c i * v i ^ m‖^2 ≤ M) :
    ∑ i, ‖c i‖^2 ≤ M := by
  classical
  let a := fun i j => c i * conj (c j)
  let r := fun i j => v i * conj (v j)
  let E := fun i j => ‖a i j‖ * (2 / ‖r i j - 1‖)
  have step (n : ℕ) (i j : ι) :
      (n : ℝ) * (if i = j then ‖c i‖^2 else 0) - E i j ≤
        ∑ m ∈ Finset.range n, (a i j * r i j ^ m).re := by
    have hp : 0 ≤ E i j := by unfold E; positivity
    by_cases he : v i = v j
    · have hr : r i j = 1 := by simp [r,he,Complex.mul_conj',hv]
      simp only [hr,one_pow,mul_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      apply (sub_le_self _ hp).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      split_ifs with hij
      · subst j
        simp [a,Complex.mul_conj', ← Complex.ofReal_pow]
      exact hc i j he
    have hne : r i j ≠ 1 := by
      rw [show r i j = v i / v j by rw [div_eq_mul_inv, Complex.inv_eq_conj (hv j)]]
      exact fun heq => he ((div_eq_one_iff_eq (norm_ne_zero_iff.mp (by rw [hv]; norm_num))).mp heq)
    have hij : i ≠ j := fun h₀ => he (congrArg v h₀)
    simp only [hij, ↓reduceIte, mul_zero, zero_sub]
    exact geom_lower _ _ (by simp [r,hv]) hne n
  have decomp (m : ℕ) : (∑ i, ∑ j, (a i j * r i j ^ m).re) = ‖∑ i, c i * v i ^ m‖^2 := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      map_sum, Finset.sum_mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_pow]
    unfold a r
    rw [mul_pow]
    congr 1
    ring
  have allN (n : ℕ) :
      (n : ℝ) * (∑ i, ‖c i‖^2) - (∑ i, ∑ j, E i j) ≤ (n : ℝ) * M := by
    calc
      _ = ∑ i, ∑ j, ((n : ℝ) * (if i = j then ‖c i‖^2 else 0) - E i j) := by
        simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, ∑ m ∈ Finset.range n, (a i j * r i j ^ m).re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => step n i j
      _ = ∑ m ∈ Finset.range n, ∑ i, ∑ j, (a i j * r i j ^ m).re := by
        conv_lhs => enter [2,i]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      _ ≤ ∑ _m ∈ Finset.range n, M := Finset.sum_le_sum fun m _ => (decomp m).trans_le (h m)
      _ = _ := by simp
  by_contra! hl
  obtain ⟨n,hn⟩ := exists_nat_gt ((∑ i, ∑ j, E i j) / ((∑ i, ‖c i‖^2) - M))
  linarith [(div_lt_iff₀ (sub_pos.mpr hl)).mp hn, allN n]

variable {s : ℕ}

private abbrev Multi (s l : ℕ) := Fin s → Fin (l+1)
private def mode {l : ℕ} (z : Fin s → ℂ) (a : Multi s l) := ∏ i, z i ^ (a i).val
private def weight {l : ℕ} (a : Multi s l) : ℝ := ∏ i, (l.choose (a i).val : ℝ)

private lemma mode_norm {l : ℕ} {z : Fin s → ℂ} (hz : ∀ i, ‖z i‖ = 1) (a : Multi s l) :
    ‖mode z a‖ = 1 := by simp [mode,norm_prod,hz]

private lemma diagonal (s l : ℕ) :
    (∑ a : Multi s l, weight a ^ 2) = (l.centralBinom : ℝ)^s := by
  have h : (∑ j : Fin (l+1), (l.choose j.val : ℝ)^2) = (l.centralBinom : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (l.choose k : ℝ)^2)]
    exact_mod_cast Nat.sum_range_choose_sq l
  simp only [weight, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin s) (j : Fin (l+1)) => (l.choose j.val : ℝ)^2)]
  simp [h]

private lemma expansion (z w : Fin s → ℂ) (m l : ℕ) :
    (∑ a : Multi s l, ((weight a : ℂ) * conj (mode w a)) * mode z a ^ m) =
      ∏ i, (z i ^ m * conj (w i) + 1)^l := by
  have hs (i : Fin s) : (z i ^ m * conj (w i) + 1)^l =
      ∑ k : Fin (l+1), (z i ^ m * conj (w i))^k.val * (l.choose k.val : ℂ) := by
    rw [add_pow, Fin.sum_univ_eq_sum_range (fun k => (z i ^ m * conj (w i))^k * (l.choose k : ℂ))]
    simp
  simp_rw [hs]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [weight, mode, Complex.ofReal_prod, Complex.ofReal_natCast, map_prod, map_pow,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m]
  ring

/-- The squared product before division by the positive central-binomial factor. -/
def kernel (z w : Fin s → ℂ) (m l : ℕ) : ℝ :=
  ‖∏ i, (z i ^ m * conj (w i) + 1)^l‖^2

private lemma mode_eq {l : ℕ} {z w : Fin s → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hw : ∀ i, ‖w i‖ = 1) (h : ∀ e, mono z e = 1 → mono w e = 1)
    {a b : Multi s l} (he : mode z a = mode z b) : mode w a = mode w b := by
  let ex (c : Multi s l) : Fin s → ℤ := fun i => (c i).val
  have aux (u : Fin s → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
      mono u (ex a - ex b) = 1 ↔ mode u a = mode u b := by
    have hn : ∀ i, u i ≠ 0 := fun i => norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    rw [mono_sub hn, div_eq_one_iff_eq (mono_ne hn _)]
    simp only [mono, ex, zpow_natCast, mode]
  exact (aux w hw).mp (h _ ((aux z hz).mpr he))

theorem central_le {z w : Fin s → ℂ} (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (h : ∀ e, mono z e = 1 → mono w e = 1) (l : ℕ) (M : ℝ)
    (hM : ∀ m, kernel z w m l ≤ M) : (l.centralBinom : ℝ)^s ≤ M := by
  let c (a : Multi s l) := (weight a : ℂ) * conj (mode w a)
  have hp (a : Multi s l) : 0 ≤ weight a := by unfold weight; positivity
  have hc (a b : Multi s l) (he : mode z a = mode z b) : 0 ≤ (c a * conj (c b)).re := by
    have hw' := mode_eq hz hw h he
    have eq : c a * conj (c b) = ((weight a * weight b : ℝ) : ℂ) := by
      simp only [c, hw', map_mul, Complex.conj_ofReal, starRingEnd_self_apply, Complex.ofReal_mul]
      rw [mul_mul_mul_comm, Complex.conj_mul', mode_norm hw]
      simp
    rw [eq,Complex.ofReal_re]
    exact mul_nonneg (hp a) (hp b)
  have hg := cesaro c (fun a => mode z a) (mode_norm hz) hc M
    (fun m => by unfold c; rw [expansion]; exact hM m)
  simpa only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _),
    Complex.norm_conj, mode_norm hw, mul_one, diagonal] using hg

private lemma coordinate {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x * conj y + 1‖^2 + ‖x-y‖^2 = 4 := by
  have h : ‖x * conj y + 1‖ = ‖x + y‖ := by
    have hn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; norm_num)
    have he : x * conj y + 1 = (x+y)/y := by rw [add_div,div_self hn,div_eq_mul_inv,Complex.inv_eq_conj hy]
    rw [he,norm_div,hy,div_one]
  rw [h,parallelogram_law_with_norm ℝ,hx,hy]
  norm_num

private lemma kernel_upper {z w : Fin s → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hw : ∀ i, ‖w i‖ = 1) (m l : ℕ) {δ : ℝ} (hd : 0 < δ)
    (miss : ∃ i, δ ≤ ‖z i ^ m - w i‖) :
    kernel z w m l ≤ (4^l : ℝ)^s * (1 - δ^2 / 4)^l := by
  classical
  let t (i : Fin s) := ‖z i ^ m * conj (w i) + 1‖^2
  have eq (i : Fin s) : t i + ‖z i ^ m - w i‖^2 = 4 :=
    coordinate (by rw [norm_pow,hz,one_pow]) (hw i)
  obtain ⟨i,hi⟩ := miss
  have ht (j : Fin s) : 0 ≤ t j := sq_nonneg _
  have ha : (∏ j, t j) ≤ (4 : ℝ)^s * (1 - δ^2 / 4) := by
    have h₁ : t i ≤ 4 * (1 - δ^2 / 4) := by nlinarith [eq i]
    have h₂ : (∏ j ∈ Finset.univ.erase i, t j) ≤ ∏ _j ∈ Finset.univ.erase i, (4 : ℝ) :=
      Finset.prod_le_prod₀ (fun j _ => ht j) (fun j _ => by nlinarith [eq j, sq_nonneg ‖z j ^ m - w j‖])
    rw [← Finset.prod_erase_mul _ t (Finset.mem_univ i)]
    refine (mul_le_mul h₂ h₁ (ht i) (by positivity)).trans_eq ?_
    rw [← mul_assoc, Finset.prod_erase_mul _ (fun _ : Fin s => (4 : ℝ)) (Finset.mem_univ i)]
    simp
  have h₃ := pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => ht j) ha l
  unfold kernel
  simp only [norm_prod, norm_pow, Finset.prod_pow]
  unfold t at h₃
  rw [Finset.prod_pow, mul_pow] at h₃
  simpa only [← pow_mul, Nat.mul_comm 2 l, Nat.mul_comm s l] using h₃

/-- Necessity and sufficiency for the forward orbit, with no independence premise. -/
theorem closure_iff (z w : Fin s → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    w ∈ closure (Set.range fun m : ℕ => fun i => z i ^ m) ↔
    (∀ i, ‖w i‖ = 1) ∧ ∀ e, mono z e = 1 → mono w e = 1 := by
  constructor
  · intro h
    have hw (i : Fin s) : ‖w i‖ = 1 := by
      apply closure_minimal (s := Set.range fun m : ℕ => fun j => z j ^ m)
        (t := {v : Fin s → ℂ | ‖v i‖ = 1}) _ (isClosed_eq (continuous_apply i).norm continuous_const) h
      rintro _ ⟨m,rfl⟩
      simp [norm_pow,hz]
    refine ⟨hw, fun e he => ?_⟩
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp h
    have hc (i : Fin s) : Tendsto (fun n => u n i ^ e i) atTop (𝓝 (w i ^ e i)) :=
      ((continuousAt_apply i w).zpow₀ (e i)
        (.inl (norm_ne_zero_iff.mp (by rw [hw]; norm_num)))).tendsto.comp ht
    apply tendsto_nhds_unique (tendsto_finsetProd Finset.univ (fun i _ => hc i))
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    obtain ⟨m,hm⟩ := hu n
    simp only [← hm]
    calc
      (1 : ℂ) = (mono z e)^m := by rw [he,one_pow]
      _ = _ := by
        unfold mono
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        change (z i ^ e i)^m = (z i ^ m) ^ e i
        rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (z i), ← zpow_mul, mul_comm]
  · rintro ⟨hw,h⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ := min ε 1
    have hd : 0 < δ := lt_min hε one_pos
    have hd' : δ ≤ 1 := min_le_right _ _
    let r := 1 - δ^2 / 4
    have hr : 0 ≤ r := by unfold r; nlinarith
    have hr' : r < 1 := by unfold r; nlinarith
    have ht := tendsto_pow_const_mul_const_pow_of_lt_one s hr hr'
    obtain ⟨l,hl,hl'⟩ := ((eventually_ge_atTop 4).and (ht.eventually (gt_mem_nhds one_pos))).exists
    by_contra! hnone
    have miss (m : ℕ) : ∃ i, δ ≤ ‖z i ^ m - w i‖ := by
      by_contra! hclose
      apply (hnone _ ⟨m,rfl⟩).not_gt
      rw [dist_comm,dist_eq_norm,pi_norm_lt_iff hε]
      exact fun i => (hclose i).trans_le (min_le_left _ _)
    have hc : (0 : ℝ) < l.centralBinom := by exact_mod_cast Nat.centralBinom_pos l
    have hlower := central_le hz hw h l _ (fun m => kernel_upper hz hw m l hd (miss m))
    have h₄ : (4 : ℝ)^l ≤ (l : ℝ) * l.centralBinom :=
      by exact_mod_cast (Nat.four_pow_lt_mul_centralBinom l hl).le
    apply (not_lt_of_ge hlower)
    calc
      _ ≤ ((l : ℝ) * (l.centralBinom : ℝ))^s * r^l :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₄ s) (pow_nonneg hr _)
      _ = ((l : ℝ)^s * r^l) * (l.centralBinom : ℝ)^s := by ring
      _ < _ := mul_lt_of_lt_one_left (by positivity) hl'

/-- A finite list of exact monomial implications describes the forward closure
after embedding a cleared tuple into the complex numbers. -/
theorem closure_box {K : Type*} [Field K] [NumberField K] {d D : ℕ}
    (σ : K →+* ℂ) (z : Fin s → K) (hz : ∀ i, ‖σ (z i)‖ = 1)
    (hD : 0 < D) (hd : Module.finrank ℚ K ≤ d)
    (hi : ∀ i, IsIntegral ℤ ((D : K) * (z i)⁻¹))
    (hb : ∀ φ : K →+* ℂ, ∀ i, ‖φ (z i)⁻¹‖ ≤ D) (w : Fin s → ℂ) :
    w ∈ closure (Set.range fun m : ℕ => fun i => σ (z i) ^ m) ↔
    (∀ i, ‖w i‖ = 1) ∧ ∀ e, box e (bound s d D) →
        mono (σ ∘ z) e = 1 → mono w e = 1 := by
  have hn (i : Fin s) : z i ≠ 0 := by
    intro h
    simpa [h] using hz i
  have map_iff (e : Fin s → ℤ) : mono (σ ∘ z) e = 1 ↔ mono z e = 1 := by
    have h : mono (σ ∘ z) e = σ (mono z e) := by simp [mono,map_prod,map_zpow₀]
    rw [h, map_eq_one_iff σ σ.injective]
  refine (closure_iff (σ ∘ z) w hz).trans ?_
  apply and_congr_right
  intro hw
  simp_rw [map_iff]
  exact (test_box w (fun i => norm_ne_zero_iff.mp (by rw [hw]; norm_num)) hn hD hd hi hb).symm

end Row31.Walk
end
end

-- SOURCE row31_phasetests.Height
section



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1000

namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Module Row31List

def clearing (d : Datum) : ℕ :=
  let P := skolemPeriod d.1.1.length
  (d.1.1.headD 0).natAbs^P * (1 + inputHeight d.1)^(2*P)

def radius (d : Datum) (s : ℕ) := Walk.bound s d.1.1.length.factorial (clearing d)

theorem clearing_prim : Primrec clearing := by
  have h₀ : Primrec (fun d : Datum => d.1.1.headD 0) :=
    ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.const 0)).of_eq fun _ => List.headD_eq_getD.symm
  have hP := skolemPeriod_primrec.comp (Primrec.list_length.comp
    (Primrec.fst.comp (Primrec.fst (α := LIn) (β := ℕ))))
  exact Primrec.nat_mul.comp (primrec_nat_pow.comp (primrec_int_natAbs.comp h₀) hP)
    (primrec_nat_pow.comp (Primrec.nat_add.comp (Primrec.const 1)
      (inputHeight_primrec.comp Primrec.fst)) (Primrec.nat_mul.comp (Primrec.const 2) hP))

theorem radius_prim : Primrec₂ radius := by
  have hd : Primrec (fun p : Datum × ℕ => p.1.1.1.length.factorial) :=
    primrec_factorial.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  exact (Primrec.nat_mul.comp (primrec_nat_pow.comp hd (Primrec.const 2))
    (primrec_nat_pow.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp
        (primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_add.comp hd (Primrec.const 1)))
        (primrec_nat_pow.comp (clearing_prim.comp Primrec.fst)
          (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) hd)))) hd)).to₂

noncomputable section

lemma splitting_degree (p : ℚ[X]) : finrank ℚ p.SplittingField ≤ p.natDegree.factorial := by
  let _ : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let _ : IsGalois ℚ p.SplittingField := { }
  have h := Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p ℂ)
  rw [Nat.card_perm] at h
  rw [← IsGalois.card_aut_eq_finrank]
  exact h.trans (Nat.factorial_le (by simpa only [← Nat.card_coe_set_eq] using p.ncard_rootSet_le ℂ))

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

lemma equation {a : Fin (n+1) → ℤ} {z : K} (h : aeval z (recurrenceCharPoly a) = 0) :
    z^(n+1) = ∑ i, (a i : K)*z^(i : ℕ) := by
  simpa only [recurrenceCharPoly,map_sub,aeval_X_pow,map_sum,map_mul,aeval_C,map_intCast,
    sub_eq_zero] using h

lemma inverse_equation {a : Fin (n+1) → ℤ} {z : K} (h : aeval z (recurrenceCharPoly a) = 0)
    (hz : z ≠ 0) : (a 0 : K)*z⁻¹ = z^n - ∑ i : Fin n, (a i.succ : K)*z^(i : ℕ) := by
  have he := equation h
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, pow_succ] at he
  simp only [Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul] at he
  rw [← div_eq_mul_inv, div_eq_iff hz,sub_mul]
  exact eq_sub_of_add_eq he.symm

lemma integral_root {a : Fin (n+1) → ℤ} {z : K} (h : aeval z (recurrenceCharPoly a) = 0) :
    IsIntegral ℤ z := by
  let p : ℤ[X] := ∑ i, C (a i) * X^(i : ℕ)
  have hd : p.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).trans_le (Nat.le_of_lt_succ i.isLt))
  have hp : p.degree < ↑(n+1) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
  refine ⟨X^(n+1) - p,monic_X_pow_sub hp,?_⟩
  change aeval z (X^(n+1) - p) = 0
  simp only [p,map_sub,aeval_X_pow,map_sum,map_mul,map_intCast,eq_intCast,sub_eq_zero]
  exact equation h

lemma integral_inverse {a : Fin (n+1) → ℤ} {z : K} (h : aeval z (recurrenceCharPoly a) = 0)
    (hz : z ≠ 0) : IsIntegral ℤ (((a 0).natAbs : K)*z⁻¹) := by
  have hz' := integral_root h
  have hi : IsIntegral ℤ ((a 0 : K)*z⁻¹) := by
    rw [inverse_equation h hz]
    exact (hz'.pow _).sub (IsIntegral.sum _ fun _ _ => (isIntegral_intCast _).mul (hz'.pow _))
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 (a 0) with h₀|h₀
  · rwa [abs_of_nonneg h₀]
  · rw [abs_of_nonpos h₀,Int.cast_neg,neg_mul]
    exact hi.neg

lemma height_roots {a : Fin (n+1) → ℤ} {z : ℂ} (h : aeval z (recurrenceCharPoly a) = 0)
    (hz : z ≠ 0) (ha : a 0 ≠ 0) {H : ℕ} (hb : ∑ i, (a i).natAbs ≤ H) :
    ‖z‖ ≤ 1+(H : ℝ) ∧ ‖z⁻¹‖ ≤ 1+(H : ℝ) := by
  have hnorm (x : ℤ) : ‖(x : ℂ)‖ = (x.natAbs : ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Complex.norm_intCast]
  have hb' : (∑ i, ‖(a i : ℂ)‖) ≤ (H : ℝ) := by
    simp_rw [hnorm]
    exact_mod_cast hb
  rcases le_total 1 ‖z‖ with h₁ | h₁
  · refine ⟨?_, by rw [norm_inv]; exact (inv_le_one_of_one_le₀ h₁).trans (by simp)⟩
    have ht : ‖z‖^(n+1) ≤ (H : ℝ) * ‖z‖^n := by
      rw [← norm_pow, equation h]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right hb' (by positivity))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (Nat.le_of_lt_succ i.isLt)) (norm_nonneg _)
    rw [pow_succ'] at ht
    exact (le_of_mul_le_mul_right ht (pow_pos (norm_pos_iff.mpr hz) _)).trans (by linarith)
  · refine ⟨h₁.trans (by simp),?_⟩
    have ha' : 1 ≤ ‖(a 0 : ℂ)‖ := by
      rw [hnorm]
      exact_mod_cast Int.natAbs_pos.mpr ha
    have hsum : (∑ i : Fin n, ‖(a i.succ : ℂ)‖) ≤ (H : ℝ) := by
      rw [Fin.sum_univ_succ] at hb'
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans hb'
    calc
      _ ≤ ‖(a 0 : ℂ) * z⁻¹‖ := by
        rw [norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) ha'
      _ ≤ _ := by
        rw [inverse_equation h hz]
        apply (norm_sub_le _ _).trans
        apply add_le_add
        · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h₁
        · apply (norm_sum_le _ _).trans
          refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
          rw [norm_mul,norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h₁)

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}

/-- All coordinates are indexed by the original pattern. Off the dominant
circle use 1, so no reindexing is needed, even for repeated moduli. -/
def phases (β : Fin s → ℂ) (b : Fin s) (i : Fin s) : ℂ :=
  β (if i ∈ dominantIndices β then i else b) / β b

def Admissible (z : Fin s → ℂ) (B : ℕ) (w : Fin s → ℂ) : Prop :=
  (∀ i, ‖w i‖ = 1) ∧ ∀ e, Walk.box e B → Walk.mono z e = 1 → Walk.mono w e = 1

lemma phase_unit (h : Presented d β Q) (b : Fin s) (hb : b ∈ dominantIndices β) (i : Fin s) :
    ‖phases β b i‖ = 1 := by
  have hβ := (sampled h).2.2.1
  have hr := rho_pos (sampled h).1 hβ
  have hm : (if i ∈ dominantIndices β then i else b) ∈ dominantIndices β := by
    split <;> assumption
  rw [phases,norm_div,(Finset.mem_filter.mp hm).2,(Finset.mem_filter.mp hb).2,div_self hr.ne']

lemma supplied_box {a : Fin (n+1) → ℤ} {H P : ℕ}
    (ha : a 0 ≠ 0) (hH : ∑ i, (a i).natAbs ≤ H)
    (x : Fin s → K) (hx : ∀ i, aeval (x i) (recurrenceCharPoly a) = 0)
    (hn : ∀ i, x i ≠ 0) (b i : Fin s) :
    let D := (a 0).natAbs^P * (1+H)^(2*P)
    IsIntegral ℤ ((D : K) * ((x i/x b)^P)⁻¹) ∧
      ∀ φ : K →+* ℂ, ‖φ (((x i/x b)^P)⁻¹)‖ ≤ D := by
  dsimp only
  constructor
  · have ht := ((integral_inverse (hx i) (hn i)).mul (integral_root (hx b))).pow P
    have ht' := ht.mul ((isIntegral_natCast (R := ℤ) (B := K) (1+H)).pow (2*P))
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← inv_pow,inv_div,div_eq_mul_inv]
    convert ht' using 1
    ring
  · intro φ
    have bounds (j : Fin s) : ‖φ (x j)‖ ≤ 1 + (H : ℝ) ∧ ‖(φ (x j))⁻¹‖ ≤ 1 + (H : ℝ) := by
      apply height_roots _ ((map_ne_zero_iff φ φ.injective).mpr (hn j)) ha hH
      rw [← RingHom.toRatAlgHom_apply, aeval_algHom_apply,hx,map_zero]
    rw [← inv_pow,inv_div,map_pow,map_div₀,div_eq_mul_inv,norm_pow,norm_mul,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_mul,sq]
    have h1 : (1 : ℝ) ≤ (a 0).natAbs := by exact_mod_cast Int.natAbs_pos.mpr ha
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1))
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (bounds b).1 (bounds i).2 (norm_nonneg _) (by positivity)) _

/-- Finite algebraic description of the orbit for the *given datum*, with no
supplied field, root list or denominator as an extra assumption. -/
theorem phase_closure (h : Presented d β Q) (b : Fin s) (hb : b ∈ dominantIndices β)
    (w : Fin s → ℂ) :
    w ∈ closure (Set.range fun m : ℕ => fun i => phases β b i ^ m) ↔
      Admissible (phases β b) (radius d s) w := by
  have hz := phase_unit h b hb
  have hk := presented_pos h
  obtain ⟨k,H,a,u,r,hu,_,rfl,hf,_⟩ := h
  simp only [dataOf,List.length_ofFn] at hk
  cases k with
  | zero => omega
  | succ n =>
    let p := recurrenceCharPoly a
    let F := IntermediateField.adjoin ℚ (p.rootSet ℂ)
    let _ : p.IsSplittingField ℚ F :=
      IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    let _ : FiniteDimensional ℚ F := Polynomial.IsSplittingField.finiteDimensional F p
    let _ : NumberField F := NumberField.mk
    have hd : finrank ℚ F ≤ (n+1).factorial := by
      rw [(Polynomial.IsSplittingField.algEquiv F p).toLinearEquiv.finrank_eq]
      exact (splitting_degree p).trans (Nat.factorial_le (recurrence_degree a))
    have hp : p ≠ 0 := fun he => hu.2.1 (by change p.coeff 0 = 0; rw [he,coeff_zero])
    have ha : a 0 ≠ 0 := by
      simpa only [List.ofFn_succ,List.headD_cons] using
        (CheckP5.head_iff a (Nat.succ_pos n)).mp hu.2.1
    let P := skolemPeriod (n+1)
    let J := inputHeight (dataOf a u r).1
    let D := (a 0).natAbs^P * (1+J)^(2*P)
    have hD : 0 < D := Nat.mul_pos (pow_pos (Int.natAbs_pos.mpr ha) _) (by positivity)
    have hJ : ∑ i, (a i).natAbs ≤ J := by
      simp only [J,inputHeight,dataOf,List.map_append,List.sum_append,List.map_ofFn,
        List.sum_ofFn,Function.comp_apply]
      exact Nat.le_add_right _ _
    have hclr : radius (dataOf a u r) s = Walk.bound s (n+1).factorial D := by
      simp only [radius,clearing,dataOf,List.length_ofFn,List.length_cons,List.ofFn_succ,List.headD_cons,
        D,P,J]
    choose z hz₀ hz₁ using lift_base hu hf
    let x (i : Fin s) : F := ⟨z i,IntermediateField.mem_adjoin_of_mem ℚ
      ((mem_rootSet_of_ne hp).mpr (hz₀ i))⟩
    have hx (i : Fin s) : aeval (x i) p = 0 := by
      apply F.val.injective
      change F.val (aeval (x i) p) = F.val 0
      rw [← aeval_algHom_apply F.val,map_zero]
      exact hz₀ i
    have hn (i : Fin s) : x i ≠ 0 := by
      intro he
      apply hf.2.1 i
      rw [← hz₁]
      change (F.val (x i))^P = 0
      rw [he,map_zero,zero_pow (show P ≠ 0 from (Nat.factorial_pos _).ne')]
    let pick (i : Fin s) := if i ∈ dominantIndices β then i else b
    let v (i : Fin s) := (x (pick i) / x b)^P
    let σ : F →+* ℂ := F.val.toRingHom
    have heq : σ ∘ v = phases β b := by
      funext i
      change σ ((x (pick i) / x b)^P) = _
      rw [map_pow,map_div₀,div_pow]
      exact congrArg₂ (· / ·) (hz₁ (pick i)) (hz₁ b)
    have hc (i : Fin s) := supplied_box (P := P) ha hJ x hx hn b (pick i)
    rw [hclr,← heq]
    rw [← heq] at hz
    exact Walk.closure_box σ v (fun i => hz i) hD hd (fun i => (hc i).1)
      (fun φ i => (hc i).2 φ) w

end
end Row31.Phase
end

-- SOURCE row31_phasetests.Angles
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-! Proof-only extraction of an irrational direction and the sharp boundary
for the leading coefficient. Angles are never required by the program. -/
noncomputable section
namespace Row31.Phase
open Real Filter Topology
open scoped ComplexConjugate

lemma circle_dense {z : ℂ} (hz : ‖z‖ = 1) (ht : ¬IsOfFinOrder z)
    {w : ℂ} (hw : ‖w‖ = 1) : w ∈ closure (Set.range fun m : ℕ => z^m) := by
  have h := (Walk.closure_iff (fun _ : Fin 1 => z) (fun _ => w) (fun _ => hz)).mpr
    ⟨fun _ => hw, fun e he => by
      simp only [Walk.mono,Fin.prod_univ_one] at he ⊢
      have h0 : e 0 = 0 := by
        by_contra hn
        exact ht (isOfFinOrder_iff_zpow_eq_one.mpr ⟨_,hn,he⟩)
      rw [h0,zpow_zero]⟩
  exact Set.MapsTo.closure (f := fun v : Fin 1 → ℂ => v 0)
    (t := Set.range fun m : ℕ => z^m) (by rintro _ ⟨m,rfl⟩; exact ⟨m,rfl⟩)
    (continuous_apply 0) h

lemma lead_bound {z u : ℂ} {A : ℝ} (hz : ‖z‖ = 1) (ht : ¬IsOfFinOrder z) (hu : u ≠ 0)
    (h : ∀ m : ℕ, 0 ≤ A + 2*(u*z^m).re) : 2*‖u‖ ≤ A := by
  let w := -conj u / (‖u‖ : ℂ)
  have hne := (norm_pos_iff.mpr hu).ne'
  have hw : ‖w‖ = 1 := by
    simp [w,Complex.norm_real,hne]
  have hc : IsClosed {v : ℂ | 0 ≤ A + 2*(u*v).re} := isClosed_le continuous_const (by fun_prop)
  have hv : 0 ≤ A + 2*(u*w).re := closure_minimal (t := {v : ℂ | 0 ≤ A + 2*(u*v).re}) (s := Set.range fun m : ℕ => z^m) (Set.range_subset_iff.mpr h)
    hc (circle_dense hz ht hw)
  have eq : u * w = -(‖u‖ : ℂ) := by
    unfold w
    rw [← mul_div_assoc,mul_neg,Complex.mul_conj',neg_div,sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hne)]
  rw [eq,Complex.neg_re,Complex.ofReal_re] at hv
  linarith

def turn (x : ℝ) := Complex.exp ((2*π*x : ℝ) * Complex.I)

lemma direction {z : ℂ} (hz : ‖z‖ = 1) : ∃ x, turn x = z := by
  refine ⟨z.arg/(2*π), ?_⟩
  have h₀ : 2*π ≠ 0 := by positivity
  unfold turn
  rw [mul_div_cancel₀ _ h₀]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

lemma irrational_direction {x : ℝ} (ht : ¬IsOfFinOrder (turn x)) : Irrational x := by
  apply (irrational_iff_ne_rational x).mpr
  rintro a b hb rfl
  apply ht
  refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨b,hb,?_⟩
  unfold turn
  rw [← Complex.exp_int_mul]
  convert Complex.exp_int_mul_two_pi_mul_I a using 1
  push_cast
  have hn : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  field_simp

lemma angles {z v : ℂ} (hz : ‖z‖ = 1) (ht : ¬IsOfFinOrder z) (hv : ‖v‖ = 1) :
    ∃ ξ τ : ℝ, Irrational ξ ∧ ∀ m : ℕ,
      (v*z^m).re = Real.cos (2*π*(m*ξ-τ)) ∧ (v*z^m).im = Real.sin (2*π*(m*ξ-τ)) := by
  obtain ⟨ξ,hξ⟩ := direction hz
  obtain ⟨θ,hθ⟩ := direction hv
  refine ⟨ξ,-θ,irrational_direction (hξ.symm ▸ ht),fun m => ?_⟩
  have he : v*z^m = turn (m*ξ - -θ) := by
    rw [← hξ,← hθ]
    unfold turn
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  exact ⟨Complex.exp_ofReal_mul_I_re _,Complex.exp_ofReal_mul_I_im _⟩

/-- Exact expansion with the sign of the sine coefficient left free. -/
lemma expand_circle {A C₀ : ℝ} {u v ν : ℂ} (hn : ‖ν‖ = 1) (hs : 2*u = -(A : ℂ)*ν)
    (x : ℝ) (w : ℂ) :
    A*x+C₀ + 2*((u*x+v)*w).re =
    (A*x - (2*v*conj ν).re)*(1-(ν*w).re) -
      (2*v*conj ν).im*(ν*w).im + (C₀+(2*v*conj ν).re) := by
  have h : 2*((u*x+v)*w) = ((-(A : ℂ)*x) + 2*v*conj ν)*(ν*w) := by
    have ht : conj ν * ν = 1 := by rw [Complex.conj_mul',hn]; norm_num
    calc
      _ = ((2*u)*x + 2*v*(conj ν * ν))*w := by rw [ht]; ring
      _ = _ := by rw [hs]; ring
  have he := congrArg Complex.re h
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,show (2 : ℂ).re = 2 from rfl,
    show (2 : ℂ).im = 0 from rfl] at he ⊢
  linarith

end Row31.Phase
end
end

-- SOURCE row31_phasetests.Critical
section



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Real
open scoped ComplexConjugate

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {i j k : Fin s} {d : Datum}

/-- All tests here are finite tests on the presentation coefficients. -/
structure Trio (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (i j k : Fin s) : Prop where
  distinct : j ≠ i ∧ k ≠ i ∧ k ≠ j
  members : dominantIndices β = {i,j,k}
  degree : dominantDegree β Q = 1
  realBase : β i = (dominantModulus β : ℂ)
  pairBase : β k = conj (β j)
  pairPoly : Q k = (Q j).map (starRingEnd ℂ)
  positive : 0 < ((Q i).coeff 1).re
  linear : (Q j).natDegree = 1

/-- Recover the actual three indices. The counting and conjugation argument
specializes the v2 small_residual proof to the given degree and count. -/
lemma trio_of_residual (hp₀ : Presented d β Q)
    (hno : ¬IsOscillatingClass β Q) (hns : ¬IsStableClass β Q)
    (hd₀ : dominantDegree β Q = 1) (hcount : dominantCount β Q = 6) :
    ∃ i j k, Trio β Q i j k := by
  obtain ⟨n,H,a,u,r,hu,_,_,h,hs⟩ := hp₀
  have hp := base_positive hu h
  let l := skolemPeriod n
  classical
  let S := dominantIndices β
  let D := dominantDegree β Q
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

  have hD : D = 1 := hd₀
  have heq : S = U := by
    apply Finset.Subset.antisymm _ hU
    intro a ha'
    by_contra hn
    have h₀ := Finset.sum_sdiff hU (f := w)
    have hlt : 0 < ∑ b ∈ S \ U, w b := Finset.sum_pos
      (fun _ _ => Nat.succ_pos _) ⟨a,Finset.mem_sdiff.mpr ⟨ha',hn⟩⟩
    change ∑ a ∈ S, w a = 6 at hcount
    omega
  exact ⟨i,j,e j,⟨⟨hji,eji,ejj⟩,heq,hd₀,hb,(he j).1.symm,(he j).2.symm,
    hD ▸ ha,hdj.trans hD⟩⟩

def ratio (β : Fin s → ℂ) (j : Fin s) : ℂ := β j / (dominantModulus β : ℂ)

lemma Trio.unit (t : Trio β Q i j k) (hr : 0 < dominantModulus β) :
    ‖ratio β j‖ = 1 := by
  have hj : j ∈ dominantIndices β := by simp [t.members]
  rw [ratio,norm_div,(Finset.mem_filter.mp hj).2,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,div_self hr.ne']

lemma Trio.infinite (t : Trio β Q i j k) (h : Presented d β Q) :
    ¬IsOfFinOrder (ratio β j) := by
  obtain ⟨n,H,a,u,r,hu,_,_,hf,_⟩ := h
  intro ho
  obtain ⟨m,hm,he⟩ := ho.exists_pow_eq_one
  rw [ratio,← t.realBase,div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hf.2.1 i))] at he
  exact t.distinct.1 (power_injective hu hf hm he)

lemma Trio.sum (t : Trio β Q i j k) (hr : 0 < dominantModulus β)
    (c : Fin s → ℂ) (hc : c k = conj (c j)) (m : ℕ) :
    (∑ a ∈ dominantIndices β, c a * β a ^ m).re =
      dominantModulus β ^ m * ((c i).re + 2 * (c j * ratio β j ^ m).re) := by
  obtain ⟨hji,hki,hkj⟩ := t.distinct
  have hβ : β j ^ m = (ratio β j)^m * (dominantModulus β : ℂ)^m := by
    rw [← mul_pow,ratio,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  rw [t.members,Finset.sum_insert (by simp [hji.symm,hki.symm]),
    Finset.sum_insert (by simp [hkj.symm]),Finset.sum_singleton,t.realBase,t.pairBase,hc,
    ← map_pow, ← map_mul, Complex.add_re, Complex.add_re, Complex.conj_re, hβ,
    ← mul_assoc, ← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma Trio.lead (t : Trio β Q i j k) (hr : 0 < dominantModulus β) (m : ℕ) :
    dominantLead β Q m = dominantModulus β ^ m *
      (((Q i).coeff 1).re + 2 * ((Q j).coeff 1 * ratio β j ^ m).re) := by
  rw [dominantLead,t.degree]
  exact t.sum hr (fun a => (Q a).coeff 1) (by rw [t.pairPoly,coeff_map]) m

lemma Trio.part (t : Trio β Q i j k) (hr : 0 < dominantModulus β) (x : ℝ) (m : ℕ) :
    dominantPart β Q x m = dominantModulus β ^ m *
      (((Q i).coeff 1).re*x + ((Q i).coeff 0).re +
        2 * (((Q j).coeff 1 * x + (Q j).coeff 0) * ratio β j ^ m).re) := by
  have hx : (Q k).eval (x : ℂ) = conj ((Q j).eval (x : ℂ)) := by
    rw [t.pairPoly]
    simpa only [Complex.conj_ofReal] using (Q j).eval_map_apply (starRingEnd ℂ) (x : ℂ)
  have lin (a : Fin s) (ha : a ∈ dominantIndices β) :
      (Q a).eval (x : ℂ) = (Q a).coeff 1 * x + (Q a).coeff 0 := by
    have hd : (Q a).natDegree ≤ 1 := (Finset.le_sup (f := fun b => (Q b).natDegree) ha).trans_eq t.degree
    rw [eval_eq_sum_range' (show (Q a).natDegree < 2 by omega)]
    simp [Finset.sum_range_succ,add_comm]
  rw [dominantPart,t.sum hr (fun a => (Q a).eval (x : ℂ)) hx,
    lin i (by simp [t.members]),lin j (by simp [t.members])]
  simp [Complex.mul_re]

lemma Trio.balance (t : Trio β Q i j k) (h : Presented d β Q)
    (hno : ¬IsOscillatingClass β Q) (hns : ¬IsStableClass β Q) :
    ((Q i).coeff 1).re = 2 * ‖(Q j).coeff 1‖ := by
  have hr : 0 < dominantModulus β := by
    obtain ⟨_,_,_,_,_,_,_,_,hf,hs⟩ := h
    exact rho_pos hs hf.2.1
  have hu : (Q j).coeff 1 ≠ 0 := by
    rw [← t.linear,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ((sampled h).2.2.2.1 j)
  have hl := lead_bound (t.unit hr) (t.infinite h) hu (A := ((Q i).coeff 1).re) (by
    intro m
    apply nonneg_of_mul_nonneg_right _ (pow_pos hr m)
    rw [← t.lead hr]
    exact le_of_not_gt fun hn => hno ⟨m,hn⟩)
  apply le_antisymm _ hl
  by_contra! hs
  let A := ((Q i).coeff 1).re
  let C₀ := ((Q i).coeff 0).re
  let u := (Q j).coeff 1
  let v := (Q j).coeff 0
  have hpos : 0 < A-2*‖u‖ := sub_pos.mpr hs
  apply hns
  refine ⟨max 0 ((2*‖v‖-C₀)/(A-2*‖u‖)),fun x hx m => ?_⟩
  obtain ⟨hx₀,hx₁⟩ := max_le_iff.mp hx
  rw [t.part hr]
  apply mul_nonneg (pow_nonneg hr.le _)
  have hn : -((u*x+v)*ratio β j^m).re ≤ ‖u‖*x + ‖v‖ := by
    apply (neg_le_abs _).trans
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_pow, t.unit hr, one_pow, mul_one]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx₀])
  change 0 ≤ A*x+C₀+2*((u*x+v)*ratio β j^m).re
  linarith [(div_le_iff₀ hpos).mp hx₁]

/-- No angular variable, algebraic-number code or factorization occurs in this
predicate. The sign test on B uses the absolute value so the two conjugate
orientations give identical answers. -/
def Balanced (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (A B C E : ℝ) : Prop :=
  ∃ (i j k : Fin s) (ν : ℂ), Trio β Q i j k ∧ A = ((Q i).coeff 1).re ∧
    ‖ν‖ = 1 ∧ 2 * (Q j).coeff 1 = -(A : ℂ)*ν ∧
    B = |(2 * (Q j).coeff 0 * conj ν).im| ∧
    C = -(2 * (Q j).coeff 0 * conj ν).re ∧ E = ((Q i).coeff 0).re - C

theorem balanced_exists (h : Presented d β Q)
    (ho : ¬IsOscillatingClass β Q) (hs : ¬IsStableClass β Q)
    (hd : dominantDegree β Q = 1) (hc : dominantCount β Q = 6) :
    ∃ A B C E, Balanced β Q A B C E := by
  obtain ⟨i,j,k,t⟩ := trio_of_residual h ho hs hd hc
  let u := (Q j).coeff 1
  let A := ((Q i).coeff 1).re
  let ν : ℂ := -(2*u) / A
  have ha : 0 < A := t.positive
  have hb : A = 2 * ‖u‖ := t.balance h ho hs
  have hn : ‖ν‖ = 1 := by
    rw [show ν = -(2*u)/(A : ℂ) from rfl, norm_div,norm_neg,norm_mul,
      Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,← hb,div_self ha.ne']
  have he : 2*u = -(A : ℂ)*ν := by
    unfold ν
    have hn' := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp
  exact ⟨A,_,_,_,i,j,k,ν,t,rfl,hn,he,rfl,rfl,rfl⟩

theorem balanced_circle {A B C E : ℝ} (h : Presented d β Q) (hb : Balanced β Q A B C E) :
    0 < A ∧ 0 ≤ B ∧ ∃ ξ τ, Irrational ξ ∧ CircleFormula β Q A B C E ξ τ := by
  obtain ⟨i,j,k,ν,t,rfl,hν,he,rfl,rfl,rfl⟩ := hb
  have hr : 0 < dominantModulus β := by
    obtain ⟨_,_,_,_,_,_,_,_,hf,hs⟩ := h
    exact rho_pos hs hf.2.1
  obtain ⟨ξ,τ,hξ,ha⟩ := angles (t.unit hr) (t.infinite h) hν
  refine ⟨t.positive,abs_nonneg _,?_⟩
  by_cases hsign : 0 ≤ (2 * (Q j).coeff 0 * conj ν).im
  · refine ⟨ξ,τ,hξ,fun x m => ?_⟩
    rw [t.part hr,expand_circle hν he, (ha m).1,(ha m).2,abs_of_nonneg hsign]
    ring
  · refine ⟨-ξ,-τ,hξ.neg,fun x m => ?_⟩
    rw [t.part hr,expand_circle hν he, (ha m).1,(ha m).2,abs_of_neg (lt_of_not_ge hsign),
      show 2*π*(m*(-ξ)- -τ) = -(2*π*(m*ξ-τ)) by ring,Real.cos_neg,Real.sin_neg]
    ring

/-- The two excluded critical cases are uniformly stable at fixed real x,
which is stronger than nonnegativity on the diagonal x=m. -/
theorem circle_uniform {A B C E ξ τ : ℝ} (cf : CircleFormula β Q A B C E ξ τ)
    (ha : 0 < A) (he : 0 ≤ E) (caseE : 0 < E ∨ B = 0) : IsStableClass β Q := by
  let L := if E = 0 then 0 else B^2/(2*E)
  have hL : 0 ≤ L := by unfold L; split <;> positivity
  have hB : B^2 ≤ 2*E*L := by
    unfold L
    split_ifs with h
    · have h₀ := caseE.resolve_left (not_lt.mpr h.le)
      simp [h₀]
    · rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h)]
  refine ⟨(L-C)/A,fun x hx m => ?_⟩
  rw [cf]
  apply mul_nonneg (pow_nonneg (NNReal.coe_nonneg _) _)
  let y := A*x+C
  let t := 2*π*((m : ℝ)*ξ-τ)
  have hy : L ≤ y := by unfold y; linarith [(div_le_iff₀ ha).mp hx]
  have h0 := hL.trans hy
  have hb : B^2 ≤ 2*E*y := hB.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have ht := Real.sin_sq_add_cos_sq t
  have h1 := mul_nonneg h0 (sub_nonneg.mpr (Real.cos_le_one t))
  have hs : (B*Real.sin t)^2 ≤ (y*(1-Real.cos t)+E)^2 := by
    apply le_trans (b := 2*E*y * (Real.sin t)^2)
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    have hh : (Real.sin t)^2 ≤ 2*(1-Real.cos t) := by nlinarith [sq_nonneg (1-Real.cos t)]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*E*y by positivity),
      sq_nonneg (y*(1-Real.cos t)-E)]
  change 0 ≤ y*(1-Real.cos t) - B*Real.sin t + E
  nlinarith [sq_le_sq₀ (abs_nonneg (B*Real.sin t)) (add_nonneg h1 he), sq_abs (B*Real.sin t),
    le_abs_self (B*Real.sin t)]

end Row31.Phase
end
end

-- SOURCE row31_phasetests.Queries
section



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000

/-! Semantic specifications for five closed queries. The guard is executed
separately. Each query binds the finite presentation afresh, including the
choice of reference. There is no algebraic parameter shared between queries. -/
noncomputable section
namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial

variable {s t : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    {γ : Fin t → ℂ} {R : Fin t → ℂ[X]} {d : Datum}

lemma part_eq (h : Presented d β Q) (g : Presented d γ R) :
    dominantPart β Q = dominantPart γ R := by
  obtain ⟨e,he⟩ := same_form h g
  have hr : dominantModulus β = dominantModulus γ := by
    unfold dominantModulus
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      rw [(he i).1]
      exact Finset.le_sup (f := fun j => ‖γ j‖₊) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro j _
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [← (he i).1]
      exact Finset.le_sup (f := fun a => ‖β a‖₊) (Finset.mem_univ _)
  funext x m
  unfold dominantPart
  congr 1
  apply Finset.sum_equiv e
  · intro i
    simp only [dominantIndices,Finset.mem_filter,Finset.mem_univ,true_and,(he i).1,hr]
  · intro i _
    rw [(he i).1,(he i).2]

def Ref (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) : Prop :=
  b ∈ dominantIndices β ∧ β b = (dominantModulus β : ℂ) ∧
    0 < ((Q b).coeff (dominantDegree β Q)).re

def linearTest (β : Fin s → ℂ) (c w : Fin s → ℂ) : ℝ :=
  (∑ i ∈ dominantIndices β, c i * w i).re

lemma linear_iff (h : Presented d β Q) {b : Fin s} (hb : Ref β Q b)
    (c : Fin s → ℂ) :
    (∀ w, Admissible (phases β b) (radius d s) w → 0 ≤ linearTest β c w) ↔
    ∀ m : ℕ, 0 ≤ (∑ i ∈ dominantIndices β, c i * β i ^ m).re := by
  have hr := rho_pos (sampled h).1 (sampled h).2.2.1
  let V := fun (m : ℕ) i => phases β b i ^ m
  have heq (m : ℕ) : (∑ i ∈ dominantIndices β, c i * β i ^ m).re =
      linearTest β c (V m) * dominantModulus β ^ m := by
    have he : (∑ i ∈ dominantIndices β, c i * β i ^ m) =
        (∑ i ∈ dominantIndices β, c i * V m i) * (dominantModulus β : ℂ)^m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hu : phases β b i * (dominantModulus β : ℂ) = β i := by
        simp only [phases,hi,↓reduceIte,← hb.2.1]
        exact div_mul_cancel₀ _ ((sampled h).2.2.1 b)
      rw [mul_assoc, show V m i = phases β b i ^ m from rfl,← mul_pow,hu]
    rw [he,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    rfl
  simp_rw [heq, mul_nonneg_iff_of_pos_right (pow_pos hr _)]
  constructor
  · exact fun g m => g (V m) ((phase_closure h b hb.1 _).mp (subset_closure ⟨m,rfl⟩))
  · intro g w hw
    have hc : IsClosed {y | 0 ≤ linearTest β c y} :=
      isClosed_le continuous_const (by unfold linearTest; fun_prop)
    exact closure_minimal (t := {y | 0 ≤ linearTest β c y}) (s := Set.range V)
      (Set.range_subset_iff.mpr g) hc ((phase_closure h b hb.1 w).mpr hw)

def NegativeLead (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) : Prop :=
  ∃ w, Admissible (phases β b) (radius d s) w ∧
    linearTest β (fun i => (Q i).coeff (dominantDegree β Q)) w < 0

def Lower (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) (y : ℝ) : Prop :=
  ∀ x : ℝ, y ≤ x → ∀ w, Admissible (phases β b) (radius d s) w →
    0 ≤ linearTest β (fun i => (Q i).eval (x : ℂ)) w

lemma lead_iff (h : Presented d β Q) {b : Fin s} (hb : Ref β Q b) :
    NegativeLead d β Q b ↔ IsOscillatingClass β Q := by
  apply not_iff_not.mp
  unfold NegativeLead IsOscillatingClass dominantLead
  push Not
  exact linear_iff h hb _

lemma lower_iff (h : Presented d β Q) {b : Fin s} (hb : Ref β Q b) (y : ℝ) :
    Lower d β Q b y ↔ ∀ x : ℝ, y ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m := by
  exact forall_congr' fun _ => forall_congr' fun _ => linear_iff h hb _

/-- Every finite sample is re-bound at the point of use, **including** threshold trials.
The length and each polynomial degree are bounded by the count inequality in Sample. -/
def bindSample (d : Datum) (test : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ s β Q, Sample d β Q ∧ test s β Q

def danger (A B E : ℝ) : Prop := E < 0 ∨ E = 0 ∧ 7*A ≤ B

def query (d : Datum) : ℕ → Prop
  | 0 => bindSample d (fun _ β Q => ¬FixedTop β Q)
  | 1 => bindSample d (fun _ β Q => ∃ b, Ref β Q b ∧ NegativeLead d β Q b)
  | 2 => bindSample d (fun _ β Q => ∃ b, Ref β Q b ∧ ∃ y, Lower d β Q b y)
  | 3 => bindSample d (fun _ β Q => dominantCount β Q = 6 ∧
      ∃ A B C E, Balanced β Q A B C E ∧ danger A B E)
  | n+4 => bindSample d (fun _ β Q => ∃ b, Ref β Q b ∧ Lower d β Q b n)

/-- Search succeeds for every affirmative stability query on guarded data. -/
theorem eventually_cut (hg : CheckP5.guard d) (hq : query d 2) : ∃ n : ℕ, query d (n+4) := by
  obtain ⟨s,β,Q,hs,b,hb,y,hy⟩ := hq
  have hp := presented_iff.mpr ⟨hg,hs⟩
  obtain ⟨n,hn⟩ := exists_nat_gt y
  exact ⟨n,s,β,Q,hs,b,hb,(lower_iff hp hb n).mpr
    (fun x hx => (lower_iff hp hb y).mp hy x (hn.le.trans hx))⟩

theorem cut_correct (hp : Presented d β Q) {n : ℕ} (hc : query d (n+4)) :
    ∀ x : ℝ, (n : ℝ) ≤ x → ∀ m, 0 ≤ dominantPart β Q x m := by
  obtain ⟨t,γ,R,hs,b,hb,hl⟩ := hc
  have hp' := presented_iff.mpr ⟨(presented_iff.mp hp).1,hs⟩
  rw [part_eq hp hp']
  exact (lower_iff hp' hb _).mp hl

theorem true_correct (hg : CheckP5.guard d) (h : query d 0 ∨ query d 1 ∨ query d 3) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q ∧
      (¬FixedTop β Q ∨ IsOscillatingClass β Q ∨
        ∃ A B C E ξ τ, CircleFormula β Q A B C E ξ τ ∧ 0 < A ∧ 0 ≤ B ∧
          Irrational ξ ∧ (E < 0 ∨ E = 0 ∧ 7*A ≤ B)) := by
  rcases h with h|h|h
  · obtain ⟨s,β,Q,hs,hf⟩ := h
    exact ⟨s,β,Q,presented_iff.mpr ⟨hg,hs⟩,.inl hf⟩
  · obtain ⟨s,β,Q,hs,b,hb,ho⟩ := h
    have hp := presented_iff.mpr ⟨hg,hs⟩
    exact ⟨s,β,Q,hp,.inr (.inl ((lead_iff hp hb).mp ho))⟩
  · obtain ⟨s,β,Q,hs,_,A,B,C,E,hb,he⟩ := h
    have hp := presented_iff.mpr ⟨hg,hs⟩
    obtain ⟨ha,hB,ξ,τ,hi,hc⟩ := balanced_circle hp hb
    exact ⟨s,β,Q,hp,.inr (.inr ⟨A,B,C,E,ξ,τ,hc,ha,hB,hi,he⟩)⟩

theorem residual_correct (hp : Presented d β Q)
    (h₀ : ¬query d 0) (h₁ : ¬query d 1) (h₂ : ¬query d 2) (h₃ : ¬query d 3) :
    (¬ (dominantDegree β Q = 1 ∧ dominantCount β Q = 6) ∧
        ¬IsStableClass β Q ∧ ¬IsOscillatingClass β Q) ∨
    ∃ A B C ξ τ, CircleFormula β Q A B C 0 ξ τ ∧ 0 < A ∧ 0 < B ∧ B < 7*A ∧
      Irrational ξ ∧ dominantCount β Q = 6 := by
  have hs := sampled hp
  have hf : FixedTop β Q := Classical.byContradiction fun hn => h₀ ⟨s,β,Q,hs,hn⟩
  obtain ⟨b,hb⟩ := (show ∃ b, Ref β Q b from hf)
  have hno : ¬IsOscillatingClass β Q :=
    fun h => h₁ ⟨s,β,Q,hs,b,hb,(lead_iff hp hb).mpr h⟩
  have hns : ¬IsStableClass β Q := by
    rintro ⟨y,hy⟩
    exact h₂ ⟨s,β,Q,hs,b,hb,y,(lower_iff hp hb _).mpr hy⟩
  by_cases hc : dominantDegree β Q = 1 ∧ dominantCount β Q = 6
  · obtain ⟨A,B,C,E,ht⟩ := balanced_exists hp hno hns hc.1 hc.2
    obtain ⟨ha,hB,ξ,τ,hi,cf⟩ := balanced_circle hp ht
    have hn : ¬danger A B E := fun h => h₃ ⟨s,β,Q,hs,hc.2,A,B,C,E,ht,h⟩
    have he : 0 ≤ E := le_of_not_gt fun h => hn (.inl h)
    have heq : E = 0 := le_antisymm
      (le_of_not_gt fun h => hns (circle_uniform cf ha he (.inl h))) he
    have hb' : 0 < B := lt_of_le_of_ne hB fun h => hns (circle_uniform cf ha he (.inr h.symm))
    have hlt : B < 7*A := lt_of_not_ge fun h => hn (.inr ⟨heq,h⟩)
    exact .inr ⟨A,B,C,ξ,τ,heq ▸ cf,ha,hb',hlt,hi,hc.2⟩
  · exact .inl ⟨hc,hns,hno⟩

end Row31.Phase
end
end

-- SOURCE row31_phasetests.Program
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Row31List Polynomial

/-- An executable counterpart of the exact nonempty guard. -/
def valid (d : Datum) : Bool :=
  let n := d.1.1.length
  decide (0 < n) && decide (d.1.2.length = n) && decide (d.1.1.headD 0 ≠ 0) &&
    decide (d.2 < skolemPeriod n) && (List.range n).any (fun i => decide (value d i ≠ 0))

theorem valid_iff (d : Datum) : valid d = true ↔ CheckP5.guard d := by
  simp [valid,CheckP5.guard,List.any_eq_true,and_assoc]

theorem valid_comp : Computable valid := by
  have hp := CheckP5.presented_computable.of_eq (fun d => (CheckP5.guard_iff d).symm)
  obtain ⟨dec,h⟩ := hp
  apply h.of_eq
  intro d
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff,valid_iff])

/-- A single family of closed Boolean decisions. Outside the guard the
decision is unrestricted and the search bypasses it. -/
def Correct (test : Datum → ℕ → Bool) : Prop :=
  ∀ d, CheckP5.guard d → ∀ n, test d n = true ↔ query d n

def Decisions : Prop := ∃ test, Computable₂ test ∧ Correct test

variable {test : Datum → ℕ → Bool}

def trial (test : Datum → ℕ → Bool) (d : Datum) (n : ℕ) : Bool :=
  bif valid d then (bif test d 2 then test d (n+4) else true) else true

theorem trial_total (ht : Correct test) (d : Datum) : ∃ n, trial test d n = true := by
  by_cases hv : valid d = true
  · have hg := (valid_iff d).mp hv
    by_cases hs : test d 2 = true
    · obtain ⟨n,hn⟩ := eventually_cut hg ((ht _ hg 2).mp hs)
      exact ⟨n,by simp only [trial,hv,Bool.cond_true,hs]; exact (ht _ hg _).mpr hn⟩
    · exact ⟨0,by simp [trial,hv,Bool.eq_false_iff.mpr hs]⟩
  · exact ⟨0,by simp [trial,Bool.eq_false_iff.mpr hv]⟩

def firstCut (test : Datum → ℕ → Bool) (ht : Correct test) (d : Datum) : ℕ :=
  Nat.find (trial_total ht d)

theorem firstCut_comp (hc : Computable₂ test) (ht : Correct test) :
    Computable (firstCut test ht) := by
  have h : Computable₂ (trial test) :=
    (Computable.cond (valid_comp.comp Computable.fst)
      (Computable.cond (hc.comp Computable.fst (Computable.const 2))
        (hc.comp Computable.fst (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 4)))
        (Computable.const true)) (Computable.const true)).to₂
  apply (Partrec.rfind h.partrec₂).of_eq_tot
  intro d
  refine Nat.mem_rfind.mpr ⟨?_,?_⟩
  · exact Part.mem_some_iff.mpr (Nat.find_spec (trial_total ht d)).symm
  · intro m hm
    exact Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (trial_total ht d) hm)).symm

theorem firstCut_spec (ht : Correct test) {d : Datum} (hv : valid d = true)
    (hs : test d 2 = true) : query d (firstCut test ht d + 4) := by
  apply (ht _ ((valid_iff d).mp hv) _).mp
  have h : trial test d (firstCut test ht d) = true := Nat.find_spec (trial_total ht d)
  simpa only [trial,hv,hs,Bool.cond_true] using h

/-- The only search is over natural thresholds, from zero upwards. -/
def route (test : Datum → ℕ → Bool) (cut : Datum → ℕ) (d : Datum) : Bool × ℕ :=
  bif valid d then
    bif test d 0 then (true,0) else
    bif test d 1 then (true,0) else
    bif test d 2 then (false,cut d) else (test d 3,0)
  else (false,0)

def b (test : Datum → ℕ → Bool) (ht : Correct test) : Datum → Bool × ℕ :=
  route test (firstCut test ht)

theorem b_comp (hc : Computable₂ test) (ht : Correct test) : Computable (b test ht) :=
  Computable.cond valid_comp
    (Computable.cond (hc.comp Computable.id (Computable.const 0)) (Computable.const (true,0))
    (Computable.cond (hc.comp Computable.id (Computable.const 1)) (Computable.const (true,0))
    (Computable.cond (hc.comp Computable.id (Computable.const 2))
      ((Computable.const false).pair (firstCut_comp hc ht))
      ((hc.comp Computable.id (Computable.const 3)).pair (Computable.const 0)))))
    (Computable.const (false,0))

def BranchSpec (b : Datum → Bool × ℕ) : Prop :=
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

theorem b_spec (ht : Correct test) : BranchSpec (b test ht) := by
  constructor
  · intro d h
    cases hv : valid d with
    | false => simp [b,route,hv] at h
    | true =>
      have hg := (valid_iff d).mp hv
      apply true_correct hg
      cases h₀ : test d 0 with
      | true => exact .inl ((ht d hg 0).mp h₀)
      | false =>
        cases h₁ : test d 1 with
        | true => exact .inr (.inl ((ht d hg 1).mp h₁))
        | false =>
          cases h₂ : test d 2 with
          | true => simp [b,route,hv,h₀,h₁,h₂] at h
          | false =>
            exact .inr (.inr ((ht d hg 3).mp (by simpa [b,route,hv,h₀,h₁,h₂] using h)))
  · intro d h s β Q hp
    have hg := (presented_iff.mp hp).1
    have hv := (valid_iff d).mpr hg
    have hn (n : ℕ) (he : test d n = false) : ¬query d n :=
      fun hq => Bool.false_ne_true (he.symm.trans ((ht d hg n).mpr hq))
    cases h₀ : test d 0 with
    | true => simp [b,route,hv,h₀] at h
    | false =>
      cases h₁ : test d 1 with
      | true => simp [b,route,hv,h₀,h₁] at h
      | false =>
        cases h₂ : test d 2 with
        | true =>
          apply Or.inr
          apply Or.inl
          simpa only [b,route,hv,h₀,h₁,h₂,Bool.cond_true,Bool.cond_false] using
            cut_correct hp (firstCut_spec ht hv h₂)
        | false =>
          have h₃ : test d 3 = false := by simpa [b,route,hv,h₀,h₁,h₂] using h
          rcases residual_correct hp (hn 0 h₀) (hn 1 h₁) (hn 2 h₂) (hn 3 h₃) with hres|hres
          · exact .inl hres
          obtain ⟨A,B,C,ξ,τ,cf,ha,hB,hlt,hi,hcount⟩ := hres
          exact .inr (.inr ⟨A,B,C,0,ξ,τ,cf,ha,le_rfl,.inr ⟨rfl,hB,hlt,hi,hcount⟩⟩)

theorem tests_of_decisions (dec : Decisions) : PhaseTests := by
  obtain ⟨test,hc,ht⟩ := dec
  exact ⟨b test ht,b_comp hc ht,b_spec ht⟩

end Row31.Phase
end

-- SOURCE row31_phasetests.Small
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

namespace Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial

/-- On guarded order-one data the progression has a single positive base
and a constant polynomial. Its first sample determines the answer. -/
def simpleAnswer (d : Datum) : Bool × ℕ := (decide (value d 0 < 0),0)

theorem simpleAnswer_comp : Computable simpleAnswer := by
  have h := Row31List.int_nonneg_primrec.decide.to_comp.comp
    (value_comp.comp Computable.id (Computable.const 0))
  exact ((Primrec.not.to_comp.comp h).pair (Computable.const 0)).of_eq fun d => by
    by_cases hx : 0 ≤ value d 0
    · simp [simpleAnswer,hx,not_lt.mpr hx]
    · simp [simpleAnswer,hx,lt_of_not_ge hx]

theorem order_one {d : Datum} (hlen : d.1.1.length = 1) {s : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (h : Presented d β Q) :
    (value d 0 < 0 → ¬FixedTop β Q) ∧
    (0 ≤ value d 0 → ∀ x : ℝ, ∀ m, 0 ≤ dominantPart β Q x m) := by
  have hsamp := sampled h
  obtain ⟨k,H,a,u,r,hu,_,hd,hf,hs⟩ := h
  have hk : k = 1 := by simpa only [hd,dataOf,List.length_ofFn] using hlen
  subst k
  have hcount := hsamp.2.2.2.2.1.trans_eq hlen
  have hs₁ : s = 1 := by
    have he : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree+1) :=
      Finset.sum_le_sum fun i _ => Nat.succ_pos _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
    omega
  subst s
  have hu₁ : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  simp only [hu₁, Finset.sum_singleton] at hcount
  have hq : (Q 0).natDegree = 0 := by omega
  obtain ⟨z,hz,hp⟩ := lift_base hu hf 0
  have hz' : z = (a 0 : ℂ) := by
    simpa [recurrenceCharPoly,hu₁,sub_eq_zero] using hz
  have hc : (starRingEnd ℂ) (β 0) = β 0 := by rw [← hp,hz',map_pow,map_intCast]
  have hdom : dominantIndices β = {0} := by
    simp [dominantIndices,dominantModulus]
  have hbase := base_positive hu hf 0 (by rw [hdom]; simp) hc
  have hv := hsamp.2.2.2.2.2 0 (by rw [hlen]; decide)
  have hv' : (value d 0 : ℂ) = (Q 0).coeff 0 := by simpa [expPolySum,hu₁,coeff_zero_eq_eval_zero] using hv
  constructor
  · intro hneg
    rintro ⟨i,_,_,hpos⟩
    have hi : i = 0 := Subsingleton.elim _ _
    simp only [hi,dominantDegree,hdom,Finset.sup_singleton,hq,← hv',Complex.intCast_re] at hpos
    exact hneg.not_ge (by exact_mod_cast hpos.le)
  · intro hnn x m
    rw [dominantPart,hdom,Finset.sum_singleton,eq_C_of_natDegree_eq_zero hq,eval_C,← hv',
      hbase,← Complex.ofReal_pow,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
      Complex.ofReal_re,zero_mul,sub_zero]
    exact mul_nonneg (by exact_mod_cast hnn) (pow_nonneg (NNReal.coe_nonneg _) _)

/-- The first two branches of the actual classifier. `none` means continue
with the general closed queries. -/
def early (d : Datum) : Option (Bool × ℕ) :=
  if valid d then
    if d.1.1.length = 1 then some (simpleAnswer d) else none
  else some (false,0)

theorem early_spec {d : Datum} {a : Bool × ℕ} (he : early d = some a) :
    (a.1 = true → ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      Presented d β Q ∧ ¬FixedTop β Q) ∧
    (a.1 = false → ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q →
      ∀ x : ℝ, ∀ m, 0 ≤ dominantPart β Q x m) := by
  unfold early at he
  split at he
  next hv =>
    split at he
    next hn =>
      obtain rfl := Option.some.inj he
      constructor
      · intro ht
        obtain ⟨s,β,Q,hp⟩ := (CheckP5.guard_iff d).mp ((valid_iff d).mp hv)
        exact ⟨s,β,Q,hp,(order_one hn hp).1 (of_decide_eq_true ht)⟩
      · intro hf _ _ _ hp
        exact (order_one hn hp).2 (by simpa [simpleAnswer] using hf)
    next => contradiction
  next hv =>
    obtain rfl := Option.some.inj he
    refine ⟨by simp,fun _ s β Q hp => ?_⟩
    exact (hv ((valid_iff d).mpr ((CheckP5.guard_iff d).mpr ⟨s,β,Q,hp⟩))).elim

end Row31.Phase
end

-- SOURCE row31_phasetests.HermiteQE
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

namespace Row31.Hermite

/-- Bound variables use de Bruijn indices. Integer literals suffice after clearing
positive denominators. Complex quantities require two real coordinates. -/
inductive Term where
  | var (i : ℕ)
  | lit (n : ℤ)
  | add (a b : Term)
  | mul (a b : Term)
  | neg (a : Term)
  deriving Repr, DecidableEq

inductive Formula where
  | zero (t : Term)
  | pos (t : Term)
  | neg (p : Formula)
  | conj (p q : Formula)
  | ex (p : Formula)
  deriving Repr, DecidableEq

def Term.val {K : Type} [CommRing K] (v : ℕ → K) : Term → K
  | .var i => v i
  | .lit n => n
  | .add a b => a.val v + b.val v
  | .mul a b => a.val v * b.val v
  | .neg a => -a.val v

def evalFormula (v : ℕ → ℝ) : Formula → Prop
  | .zero t => t.val v = 0
  | .pos t => 0 < t.val v
  | .neg p => ¬ evalFormula v p
  | .conj p q => evalFormula v p ∧ evalFormula v q
  | .ex p => ∃ x : ℝ, evalFormula (fun i => Nat.casesOn i x v) p

def truth (p : Formula) : Prop := evalFormula (fun _ => 0) p

/-- The sign alphabet in the order minus, zero, plus. Exponents use the same
three indices, but represent 0, 1, 2 respectively. -/
def node (s : Fin 3) : ℤ := (s.val : ℤ) - 1

/-- Twice the inverse Vandermonde, so every calculation of a count is integral. -/
def inv2 (s j : Fin 3) : ℤ :=
  (![![0,-1,1], ![2,0,-2], ![0,1,1]] : Fin 3 → Fin 3 → ℤ) s j

theorem single (s t : Fin 3) :
    ∑ j : Fin 3, inv2 s j * node t ^ j.val = if s = t then 2 else 0 := by
  fin_cases s <;> fin_cases t <;> decide

abbrev Vec (q : ℕ) := Fin q → Fin 3

variable {q : ℕ}

def entry (a t : Vec q) : ℤ := ∏ i, node (t i) ^ (a i).val
def inverse (s a : Vec q) : ℤ := ∏ i, inv2 (s i) (a i)

/-- Includes the empty tuple, repeated signs and zero nodes with exponent zero. -/
theorem tensor (s t : Vec q) :
    ∑ a : Vec q, inverse s a * entry a t = if s = t then (2 : ℤ)^q else 0 := by
  simp only [inverse,entry,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (j : Fin 3) => inv2 (s i) j * node (t i) ^ j.val)]
  simp_rw [single]
  by_cases h : s = t
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def recover (m : Vec q → ℤ) (s : Vec q) : ℤ := ∑ a, inverse s a * m a

/-- The input may be any finite set of real roots. It is unnecessary to sort
the roots or compute representatives, provided their signed moments are known. -/
theorem count_identity {α : Type*} (roots : Finset α) (signs : α → Vec q)
    (moments : Vec q → ℤ) (hm : ∀ a, moments a = ∑ x ∈ roots, entry a (signs x)) (s : Vec q) :
    recover moments s = (2 : ℤ)^q * (roots.filter fun x => s = signs x).card := by
  unfold recover
  simp_rw [hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [tensor]
  rw [← Finset.sum_filter]
  simp [mul_comm]

theorem realizes_iff {α : Type*} (roots : Finset α) (signs : α → Vec q)
    (moments : Vec q → ℤ) (hm : ∀ a, moments a = ∑ x ∈ roots, entry a (signs x)) (s : Vec q) :
    0 < recover moments s ↔ ∃ x ∈ roots, s = signs x := by
  rw [count_identity roots signs moments hm, mul_pos_iff_of_pos_left (by positivity),
    Int.natCast_pos, Finset.card_pos]
  simp [Finset.Nonempty]

section Trace
open Polynomial

/-- Mathematical trace form on the quotient. The matrix implementation below
uses the power basis and computes its entries by remainder arithmetic. -/
noncomputable def tracePair (T g : ℝ[X]) (u v : AdjoinRoot T) : ℝ :=
  Algebra.trace ℝ (AdjoinRoot T) (AdjoinRoot.mk T g * u * v)

theorem trace_symmetric (T g : ℝ[X]) (u v : AdjoinRoot T) :
    tracePair T g u v = tracePair T g v u := by unfold tracePair; rw [mul_right_comm]

theorem complex_block (a b x y : ℝ) :
    2 * (((⟨a,b⟩ : ℂ) * (⟨x,y⟩ : ℂ)^2).re) = 2*a*x^2 - 4*b*x*y - 2*a*y^2 := by
  simp only [sq,Complex.mul_re,Complex.mul_im]
  ring

/-- A nonzero complex summand has opposite signs, including the pure imaginary case. -/
theorem complex_det {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    2*a*(-2*a) - (-2*b)^2 < 0 := by
  rcases h with h|h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg a, sq_nonneg b]

end Trace

section Pivot
variable {K : Type} [Field K]

/-- The off-diagonal pivot is the form on the sum of the two basis vectors. -/
lemma off_diagonal [CharZero K] {b : K} (hb : b ≠ 0) : 0 + b + b + 0 ≠ 0 := by
  simpa [two_mul] using mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) hb

/-- Schur complement by symmetric congruence, with its division guard. -/
lemma pivot_identity {a : K} (ha : a ≠ 0) (x y b c t : K) :
    a*x*y + b*y + c*x + t =
      a * (x+b/a) * (y+c/a) + (t-b*c/a) := by
  field_simp
  ring

lemma clear_guard {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (n : L) {d : L} (hd : d ≠ 0) : 0 < n/d ↔ 0 < n*d := by
  rw [← mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hd)]
  field_simp

end Pivot

/-! Executable rational univariate backend. Coefficients are stored in ascending
order. All degree drops are respected before a leading coefficient is used. -/
namespace RatBackend

abbrev Poly := List ℚ
abbrev Mat := List (List ℚ)

def trim (p : Poly) : Poly := (p.reverse.dropWhile (· == 0)).reverse
def coeff (p : Poly) (i : ℕ) : ℚ := p[i]?.getD 0
def scale (x : ℚ) (p : Poly) : Poly := p.map (x * ·)
def add (p q : Poly) : Poly :=
  trim ((List.range (max p.length q.length)).map fun i => coeff p i + coeff q i)
def mul (p q : Poly) : Poly :=
  p.foldr (fun a r => add (scale a q) (0 :: r)) []
def derivative (p : Poly) : Poly :=
  trim ((List.range (p.length-1)).map fun i => (i+1 : ℕ) * coeff p (i+1))

def normalize (p : Poly) : Poly :=
  let t := trim p
  let a := t.getLast?.getD 0
  if a = 0 then [] else scale a⁻¹ t

def divideAux (q : Poly) (a : ℚ) : ℕ → Poly → Poly × Poly
  | 0, p => ([],p)
  | n+1, p =>
    if a = 0 ∨ q.length > p.length then ([],p) else
    let b := (p.getLast?.getD 0) / a
    let e := p.length - q.length
    let h := List.replicate e 0 ++ [b]
    let t := divideAux q a n (add p (scale (-b) (List.replicate e 0 ++ q)))
    (add h t.1,t.2)

def divide (p q : Poly) : Poly × Poly :=
  let t := trim q
  divideAux t (t.getLast?.getD 0) p.length (trim p)

def euclid : ℕ → Poly → Poly → Poly
  | 0, p, _ => normalize p
  | n+1, p, q =>
    if trim q = [] then normalize p else euclid n q (divide p q).2

def squarefree (p : Poly) : Poly :=
  let t := trim p
  if t = [] then [] else
  normalize (divide t (euclid (t.length+1) t (derivative t))).1

def shiftBy (g : Poly) (k : ℕ) : Poly := List.replicate k 0 ++ g

/-- Sum the diagonal entries of multiplication by g in the power basis. -/
def trace (t g : Poly) : ℚ :=
  ((List.range (t.length-1)).map fun k => coeff (divide (shiftBy g k) t).2 k).sum

def matrix (t g : Poly) : Mat :=
  let r := List.range (t.length-1)
  r.map fun i => r.map fun j => trace t (shiftBy g (i+j))

def atIJ (A : Mat) (i j : ℕ) : ℚ := coeff (A[i]?.getD []) j

def pivot (A : Mat) : Option (ℕ × ℕ) :=
  let r := List.range A.length
  match r.find? (fun i => atIJ A i i != 0) with
  | some i => some (i,i)
  | none => (r.flatMap fun i => r.map (i,·)).find? fun p => atIJ A p.1 p.2 != 0

/-- When the diagonal vanishes, use e_i + e_j in place of e_i, retain e_j,
then eliminate the chosen coordinate by the Schur complement. -/
def schur (A : Mat) (i j : ℕ) : ℚ × Mat :=
  let r := (List.range A.length).filter (· != i)
  let col := fun k => atIJ A k i + if i = j then 0 else atIJ A k j
  let a := col i + if i = j then 0 else col j
  if a = 0 then (0,[]) else
  (a,r.map fun k => r.map fun m => atIJ A k m - col k * col m / a)

def sign (x : ℚ) : ℤ := if x < 0 then -1 else if x = 0 then 0 else 1

def inertia : ℕ → Mat → ℤ
  | 0, _ => 0
  | n+1, A =>
    match pivot A with
    | none => 0
    | some (i,j) =>
      let next := schur A i j
      sign next.1 + inertia n next.2

def signature (t g : Poly) : ℤ :=
  let A := matrix t g
  inertia A.length A

/-- Given a desired sign at each input polynomial, combine the three possible
exponents recursively. This is the doubled inverse matrix from `tensor`. -/
def query (t : Poly) : List (Poly × Fin 3) → Poly → ℤ
  | [], g => signature t g
  | (p,s)::ps, g =>
    inv2 s 0 * query t ps g + inv2 s 1 * query t ps (mul g p) +
    inv2 s 2 * query t ps (mul (mul g p) p)

def tailSign (minus : Bool) (p : Poly) : ℤ :=
  let t := trim p
  let a := sign (t.getLast?.getD 0)
  if minus && (t.length-1) % 2 == 1 then -a else a

/-- Existence of a prescribed conjunction of signs in one real variable.
Constant and zero polynomials are retained in every sign test. -/
def realizes (ps : List (Poly × Fin 3)) : Bool :=
  let tail := fun b => ps.all fun p => tailSign b p.1 == node p.2
  if tail true || tail false then true else
  let h := ps.foldl (fun g p => if (trim p.1).length ≤ 1 then g else mul g p.1) [1]
  if h.length ≤ 1 then false else
  let t := squarefree (mul h (derivative h))
  decide (0 < query t ps [1])

end RatBackend
end Row31.Hermite
end

-- SOURCE row31_phasetests.Symbolic
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2200000

/-! Symbolic elimination over integer terms. A computation takes a continuation
returning a quantifier-free formula. Tests whose values depend on the remaining
variables construct both guarded continuations. Constants are evaluated eagerly. -/
namespace Row31.Hermite

def plus : Term → Term → Term
  | .lit a, .lit b => .lit (a+b)
  | .lit 0, b => b
  | a, .lit 0 => a
  | a, b => .add a b

def times : Term → Term → Term
  | .lit a, .lit b => .lit (a*b)
  | .lit 0, _ | _, .lit 0 => .lit 0
  | .lit 1, b => b
  | a, .lit 1 => a
  | a, b => .mul a b

def minus : Term → Term
  | .lit a => .lit (-a)
  | a => .neg a

theorem val_plus {K : Type} [CommRing K] (v : ℕ → K) (a b : Term) :
    (plus a b).val v = a.val v + b.val v := by
  unfold plus
  split <;> simp [Term.val]

theorem val_times {K : Type} [CommRing K] (v : ℕ → K) (a b : Term) :
    (times a b).val v = a.val v * b.val v := by
  unfold times
  split <;> simp [Term.val]

theorem val_minus {K : Type} [CommRing K] (v : ℕ → K) (a : Term) :
    (minus a).val v = -a.val v := by
  cases a <;> simp [minus,Term.val]

inductive QF where
  | flag (b : Bool)
  | atom (p : Term) (s : Fin 3)
  | both (p q : QF)
  | either (p q : QF)
  | flip (p : QF)
  deriving Repr

def signOf {K : Type} [Zero K] [LinearOrder K] (x : K) : Fin 3 :=
  if x < 0 then 0 else if x = 0 then 1 else 2

def QF.eval {K : Type} [CommRing K] [LinearOrder K] (v : ℕ → K) : QF → Bool
  | .flag b => b
  | .atom p s => signOf (p.val v) == s
  | .both p q => p.eval v && q.eval v
  | .either p q => p.eval v || q.eval v
  | .flip p => !(p.eval v)

def QF.meet : QF → QF → QF
  | .flag true, x | x, .flag true => x
  | .flag false, _ | _, .flag false => .flag false
  | x,y => .both x y

def QF.join : QF → QF → QF
  | .flag false, x | x, .flag false => x
  | .flag true, _ | _, .flag true => .flag true
  | x,y => .either x y

theorem QF.eval_meet (v : ℕ → ℝ) (a b : QF) :
    (a.meet b).eval v = (a.eval v && b.eval v) := by
  unfold meet
  split <;> simp [eval]

theorem QF.eval_join (v : ℕ → ℝ) (a b : QF) :
    (a.join b).eval v = (a.eval v || b.eval v) := by
  unfold join
  split <;> simp [eval]

namespace Sym

def Branch (α : Type) := (α → QF) → QF

instance : Monad Branch where
  pure a := fun k => k a
  bind m f := fun k => m (fun x => f x k)

def branch (t : Term) (s : Fin 3) : Branch Bool := fun k =>
  match t with
  | .lit a => k (signOf a == s)
  | _ => QF.join (QF.meet (.atom t s) (k true)) (QF.meet (.flip (.atom t s)) (k false))

lemma sign_int (a : ℤ) : signOf (a : ℝ) = signOf a := by
  simp only [signOf,Int.cast_lt_zero,Int.cast_eq_zero]

theorem branch_eval (v : ℕ → ℝ) (t : Term) (s : Fin 3) (k : Bool → QF) :
    (branch t s k).eval v = (k (signOf (t.val v) == s)).eval v := by
  have aux (b : Bool) : ((b && (k true).eval v) || (!b && (k false).eval v)) = (k b).eval v := by cases b <;> simp
  cases t with
  | lit a => simp [branch,Term.val,sign_int]
  | _ =>
    simp only [branch,QF.eval_join,QF.eval_meet,QF.eval]
    exact aux _

/-- Denominators are kept symbolically. Only a nonzero pivot or nonzero
leading coefficient reaches inv. Sign tests clear the denominator by its square. -/
structure Frac where
  num : Term
  den : Term := .lit 1
  deriving Repr

def scalar (n : ℤ) : Frac := { num := .lit n }
def fadd (a b : Frac) : Frac :=
  ⟨plus (times a.num b.den) (times b.num a.den),times a.den b.den⟩
def fneg (a : Frac) : Frac := ⟨minus a.num,a.den⟩
def fmul (a b : Frac) : Frac := ⟨times a.num b.num,times a.den b.den⟩
def finv (a : Frac) : Frac := ⟨a.den,a.num⟩
def zero (a : Frac) := branch a.num 1
def positive (a : Frac) := branch (times a.num a.den) 2
def fsign (a : Frac) : Branch ℤ := fun k =>
  zero a (fun b => if b then k 0 else positive a (fun c => if c then k 1 else k (-1)))

noncomputable def Frac.val (v : ℕ → ℝ) (x : Frac) := x.num.val v / x.den.val v

theorem fsign_eval (v : ℕ → ℝ) (a : Frac) (ha : a.den.val v ≠ 0) (k : ℤ → QF) :
    (fsign a k).eval v = (k (node (signOf (a.val v)))).eval v := by
  change (branch a.num 1 (fun b => if b then k 0 else
    branch (times a.num a.den) 2 (fun c => if c then k 1 else k (-1)))).eval v = _
  rw [branch_eval]
  by_cases h : a.num.val v = 0
  · simp [h,signOf,Frac.val,node]
  have hz : a.val v ≠ 0 := div_ne_zero h ha
  have hn : signOf (a.num.val v) ≠ 1 := by
    unfold signOf
    split_ifs <;> decide
  simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte]
  rw [branch_eval,val_times]
  have hp : 0 < a.val v ↔ 0 < a.num.val v * a.den.val v := clear_guard _ ha
  rcases lt_or_gt_of_ne hz with hx|hx
  · have h' : a.num.val v * a.den.val v < 0 := lt_of_le_of_ne
      (le_of_not_gt (mt hp.mpr hx.not_gt)) (mul_ne_zero h ha)
    simp [signOf,hx,h',node]
  · have h' := hp.mp hx
    simp [signOf,hx.not_gt,hx.ne',h'.not_gt,h'.ne',node]

abbrev Poly := List Frac

def coeff (p : Poly) (i : ℕ) := p[i]?.getD (scalar 0)
def add (p q : Poly) := (List.range (max p.length q.length)).map fun i => fadd (coeff p i) (coeff q i)
def scale (a : Frac) (p : Poly) := p.map (fmul a)
def mul (p q : Poly) : Poly := p.foldr (fun a t => add (scale a q) (scalar 0 :: t)) []
def deriv (p : Poly) := (List.range (p.length-1)).map fun (i : ℕ) => fmul (scalar (Int.ofNat i + 1)) (coeff p (i+1))
def shift (p : Poly) (n : ℕ) : Poly := List.replicate n (scalar 0) ++ p

def expand : Term → Poly
  | .lit n => [scalar n]
  | .var 0 => [scalar 0,scalar 1]
  | .var (i+1) => [{num := .var i}]
  | .neg t => (expand t).map fneg
  | .add a b => add (expand a) (expand b)
  | .mul a b => mul (expand a) (expand b)

def trimRev : Poly → Branch Poly
  | [] => pure []
  | a::p => do
    if ← zero a then trimRev p else return (a::p).reverse

def trim (p : Poly) := trimRev p.reverse

def monic (p : Poly) : Branch Poly := do
  let t ← trim p
  match t.getLast? with
  | none => return []
  | some a => return scale (finv a) t

/-- q is monic and nonempty. Remove exactly one leading slot per step,
including a zero slot. No extra sign branch is needed in monic division. -/
def divAux (q : Poly) : ℕ → Poly → Poly × Poly
  | 0, p => ([],p)
  | n+1, p =>
    if q.length > p.length ∨ q.length = 0 then ([],p) else
    let a := coeff p (p.length-1)
    let e := p.length - q.length
    let r := (add p (scale (fneg a) (shift q e))).take (p.length-1)
    let v := divAux q n r
    (add (shift [a] e) v.1,v.2)

def divide (p q : Poly) := divAux q p.length p

def gcd : ℕ → Poly → Poly → Branch Poly
  | 0, p, _ => monic p
  | n+1, p, q => do
    let t ← monic q
    if t.isEmpty then monic p else gcd n t (divide p t).2

def squarefree (p : Poly) : Branch Poly := do
  let t ← trim p
  let g ← gcd (t.length+1) t (deriv t)
  monic (divide t g).1

def trace (t g : Poly) : Frac :=
  (List.range (t.length-1)).foldl (fun a k => fadd a (coeff (divide (shift g k) t).2 k)) (scalar 0)

abbrev Mat := List (List Frac)
def atIJ (A : Mat) (i j : ℕ) := coeff (A[i]?.getD []) j

def pick (A : Mat) : List (ℕ × ℕ) → Branch (Option (ℕ × ℕ))
  | [] => pure none
  | (i,j)::xs => do
    if ← zero (atIJ A i j) then pick A xs else return some (i,j)

def inertia : ℕ → Mat → Branch ℤ
  | 0, _ => pure 0
  | n+1, A => do
    let r := List.range A.length
    let some (i,j) ← pick A ((r.map fun i => (i,i)) ++
      r.flatMap fun i => r.map (i,·)) | return 0
    let col := fun k => if i = j then atIJ A k i else fadd (atIJ A k i) (atIJ A k j)
    let a := if i = j then col i else fadd (col i) (col j)
    let s ← fsign a
    if s = 0 then return 0
    let left := r.filter (· != i)
    let D := left.map fun k => left.map fun m =>
      fadd (atIJ A k m) (fneg (fmul (fmul (col k) (col m)) (finv a)))
    return s + (← inertia n D)

def signature (t g : Poly) : Branch ℤ :=
  let r := List.range (t.length-1)
  inertia r.length (r.map fun i => r.map fun j => trace t (shift g (i+j)))

def moments (t : Poly) : List (Poly × Fin 3) → Poly → Branch ℤ
  | [], g => signature t g
  | (p,s)::ps,g => do
    let a ← if inv2 s 0 = 0 then pure 0 else moments t ps g
    let b ← if inv2 s 1 = 0 then pure 0 else moments t ps (mul g p)
    let c ← moments t ps (mul (mul g p) p)
    return inv2 s 0 * a + inv2 s 1 * b + inv2 s 2 * c

abbrev Clause := List (Term × Fin 3)
abbrev DNF := List Clause

def tensorClauses (a b : DNF) : DNF := a.flatMap fun p => b.map (p ++ ·)

def clauses : QF → Bool → DNF
  | .flag t,b => if t = b then [[]] else []
  | .atom p s,true => [[(p,s)]]
  | .atom p s,false => (([0,1,2] : List (Fin 3)).filter (· != s)).map fun t => [(p,t)]
  | .both p q,true => tensorClauses (clauses p true) (clauses q true)
  | .both p q,false => clauses p false ++ clauses q false
  | .either p q,true => clauses p true ++ clauses q true
  | .either p q,false => tensorClauses (clauses p false) (clauses q false)
  | .flip p,b => clauses p (!b)

def matchesAt (v : ℕ → ℝ) (c : Clause) : Prop :=
  ∀ a ∈ c, signOf (a.1.val v) = a.2

def holdsAt (v : ℕ → ℝ) (cs : DNF) : Prop := ∃ c ∈ cs, matchesAt v c

lemma holds_append (v : ℕ → ℝ) (a b : DNF) :
    holdsAt v (a ++ b) ↔ holdsAt v a ∨ holdsAt v b := by
  simp only [holdsAt,List.mem_append]
  grind

lemma holds_tensor (v : ℕ → ℝ) (a b : DNF) :
    holdsAt v (tensorClauses a b) ↔ holdsAt v a ∧ holdsAt v b := by
  simp only [holdsAt,tensorClauses,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨p,hp,q,hq,rfl⟩,h⟩
    exact ⟨⟨p,hp,fun t ht => h t (List.mem_append_left _ ht)⟩,
      ⟨q,hq,fun t ht => h t (List.mem_append_right _ ht)⟩⟩
  · rintro ⟨⟨p,hp,h⟩,⟨q,hq,g⟩⟩
    exact ⟨_,⟨p,hp,q,hq,rfl⟩,fun t ht => (List.mem_append.mp ht).elim (h t) (g t)⟩

theorem clauses_spec (v : ℕ → ℝ) (p : QF) (b : Bool) :
    holdsAt v (clauses p b) ↔ p.eval v = b := by
  induction p generalizing b with
  | flag t => cases t <;> cases b <;> simp [clauses,holdsAt,matchesAt,QF.eval]
  | atom p s =>
    cases b
    · generalize he : signOf (p.val v) = j
      fin_cases j <;> fin_cases s <;> simp [clauses,holdsAt,matchesAt,QF.eval,he]
    · simp [clauses,holdsAt,matchesAt,QF.eval]
  | both p q hp hq =>
    cases b <;> simp [clauses,holds_tensor,holds_append,hp,hq,QF.eval]
    grind
  | either p q hp hq =>
    cases b <;> simp [clauses,holds_tensor,holds_append,hp,hq,QF.eval,Bool.or_eq_false_iff]
  | flip p hp => cases b <;> simp [clauses,hp,QF.eval]

def process : List (Poly × Fin 3) → Branch (List (Poly × Fin 3))
  | [] => pure []
  | (p,s)::ps => do return ((← trim p),s) :: (← process ps)

def tail (minusEnd : Bool) : List (Poly × Fin 3) → Branch Bool
  | [] => pure true
  | (p,s)::ps => do
    let a ← fsign (p.getLast?.getD (scalar 0))
    let b := if minusEnd && (p.length-1) % 2 == 1 then -a else a
    if b = node s then tail minusEnd ps else return false

def realize (c : Clause) : Branch Bool := do
  let ps ← process (c.map fun a => (expand a.1,a.2))
  if ← tail false ps then return true
  if ← tail true ps then return true
  let h := ps.foldl (fun g p => if p.1.length ≤ 1 then g else mul g p.1) [scalar 1]
  if h.length ≤ 1 then return false
  -- A single genuinely linear polynomial is surjective after the degree branch.
  if ps.length = 1 ∧ h.length = 2 then return true
  let t ← squarefree (mul h (deriv h))
  return decide (0 < (← moments t ps [scalar 1]))

def cell (c : Clause) : QF := realize c QF.flag

def anyCell : DNF → QF
  | [] => .flag false
  | a::as => QF.join (cell a) (anyCell as)

/-- The only univariate semantic premise in the recursion. -/
def CellSpec : Prop :=
  ∀ (c : Clause) (v : ℕ → ℝ), (cell c).eval v = true ↔
    ∃ x : ℝ, matchesAt (fun i => Nat.casesOn i x v) c

theorem any_spec (h : CellSpec) (v : ℕ → ℝ) (cs : DNF) :
    (anyCell cs).eval v = true ↔ ∃ x : ℝ, holdsAt (fun i => Nat.casesOn i x v) cs := by
  induction cs with
  | nil => simp [anyCell,QF.eval,holdsAt]
  | cons c cs ih =>
    rw [anyCell,QF.eval_join,Bool.or_eq_true,h,ih]
    simp only [holdsAt,List.mem_cons]
    grind

def eliminate : Formula → QF
  | .zero t => .atom t 1
  | .pos t => .atom t 2
  | .neg p => .flip (eliminate p)
  | .conj p q => .both (eliminate p) (eliminate q)
  | .ex p => anyCell (clauses (eliminate p) true)

theorem eliminate_spec (h : CellSpec) (p : Formula) (v : ℕ → ℝ) :
    (eliminate p).eval v = true ↔ evalFormula v p := by
  induction p generalizing v with
  | zero t =>
    simp only [eliminate,QF.eval,evalFormula,beq_iff_eq,signOf]
    split_ifs <;> norm_num <;> grind
  | pos t =>
    simp only [eliminate,QF.eval,evalFormula,beq_iff_eq,signOf]
    split_ifs <;> norm_num <;> grind
  | neg p ih => simp [eliminate,QF.eval,evalFormula,← ih]
  | conj p q ih jh => simp [eliminate,QF.eval,evalFormula,ih,jh]
  | ex p ih => simp only [eliminate,any_spec h,clauses_spec,ih,evalFormula]

lemma ground_term (a : Term) : a.val (fun _ => (0 : ℝ)) = ((a.val (fun _ => (0 : ℤ)) : ℤ) : ℝ) := by
  induction a <;> simp [Term.val, *]

lemma ground (p : QF) : p.eval (fun _ => (0 : ℤ)) = p.eval (fun _ => (0 : ℝ)) := by
  induction p with
  | atom t s => rw [QF.eval,QF.eval,ground_term,sign_int]
  | _ => simp [QF.eval, *]

end Sym

def evalBool (p : Formula) := (Sym.eliminate p).eval (fun _ => (0 : ℤ))

theorem evalBool_spec (h : Sym.CellSpec) (p : Formula) : truth p ↔ evalBool p = true := by
  rw [evalBool,Sym.ground,Sym.eliminate_spec h]
  rfl

end Row31.Hermite
end

-- SOURCE row31_phasetests.Compile
section



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

/-! Construction of the five sentences, using real pairs. All data arithmetic
is over integers. Indices below a presentation block belong to its inner tests.
Every complex inverse on the unit circle is represented by conjugation. -/
namespace Row31.Phase.Encode
open Row31.Hermite

def ok : Formula := .zero (.lit 0)
def fail : Formula := .pos (.lit 0)
def both (p q : Formula) : Formula := .conj p q
def either (p q : Formula) : Formula := .neg (.conj (.neg p) (.neg q))
def implies (p q : Formula) : Formula := .neg (.conj p (.neg q))
def allOf {α : Type} (l : List α) (p : α → Formula) := l.foldr (fun i r => both (p i) r) ok
def someOf {α : Type} (l : List α) (p : α → Formula) := l.foldr (fun i r => either (p i) r) fail
def bind (n : ℕ) (p : Formula) : Formula := Nat.repeat Formula.ex n p
def universal (n : ℕ) (p : Formula) := Formula.neg (bind n (.neg p))
def sub (a b : Term) := plus a (minus b)
def eq (a b : Term) := Formula.zero (sub a b)
def le (a b : Term) := Formula.neg (.pos (sub a b))
def lt (a b : Term) := Formula.pos (sub b a)
def number (n : ℕ) := Term.lit n
def total (xs : List Term) := xs.foldr plus (.lit 0)

abbrev Z := Term × Term

def real (x : Term) : Z := (x,.lit 0)
def one : Z := real (.lit 1)
def pair (n : ℕ) : Z := (.var n,.var (n+1))
def bar (a : Z) : Z := (a.1,minus a.2)
def add (a b : Z) : Z := (plus a.1 b.1,plus a.2 b.2)
def mul (a b : Z) : Z :=
  (sub (times a.1 b.1) (times a.2 b.2),plus (times a.1 b.2) (times a.2 b.1))
def power (a : Z) (n : ℕ) : Z := Nat.repeat (mul a) n one
def zpower (a : Z) (e : ℤ) : Z := power (if e < 0 then bar a else a) e.natAbs
def equal (a b : Z) := both (eq a.1 b.1) (eq a.2 b.2)
def norm2 (a : Z) := plus (times a.1 a.1) (times a.2 a.2)
def nz (a : Z) := Formula.pos (norm2 a)
def sum (xs : List Z) := xs.foldr add (real (.lit 0))
def product (xs : List Z) := xs.foldr mul one

/-- (degree, dominant) at each index. A degree j consumes j+1 slots.
The fuel bound also accounts for polynomials of degree zero. -/
abbrev Pattern := List (ℕ × Bool)

def shapes : ℕ → ℕ → List Pattern
  | 0, _ => [[]]
  | n+1, left => [] :: (List.range left).flatMap fun j =>
      [true,false].flatMap fun b => (shapes n (left-(j+1))).map ((j,b) :: ·)

def idx (p : Pattern) := List.range p.length
def deg (p : Pattern) (i : ℕ) := (p[i]?.getD (0,false)).1
def dom (p : Pattern) := (idx p).filter fun i => (p[i]?.getD (0,false)).2
def top (p : Pattern) := (dom p).foldl (fun a i => max a (deg p i)) 0

/-- Slot 0 is rho, 1 its reciprocal, 2 and 3 the optional unit multiplier.
Each term uses two slots per base and two per complex coefficient. -/
def width (k : ℕ) (p : Pattern) := 4 + 2*(k+1)*p.length
def base (k off i : ℕ) := pair (off+4+2*(k+1)*i)
def coeff (k off : ℕ) (p : Pattern) (i j : ℕ) : Z :=
  if j ≤ deg p i then pair (off+4+2*(k+1)*i+2*(j+1)) else real (.lit 0)
def poly (k off : ℕ) (p : Pattern) (i : ℕ) (x : Term) : Z :=
  (List.range (deg p i + 1)).foldr
    (fun j z => add (coeff k off p i j) (mul (real x) z)) (real (.lit 0))

def presentation (d : Datum) (p : Pattern) : Formula :=
  let k := d.1.1.length
  let ρ := Term.var 0
  let r2 := times ρ ρ
  both (.pos ρ) (both (eq (times ρ (.var 1)) (.lit 1)) (both
    (allOf (idx p) fun i =>
      let b := base k 0 i
      both (nz b) (both (nz (coeff k 0 p i (deg p i))) (both
        (if i ∈ dom p then eq (norm2 b) r2 else lt (norm2 b) r2)
        (allOf (List.range i) fun j => .neg (equal b (base k 0 j))))))
    (allOf (List.range (2*k)) fun m =>
      equal (sum ((idx p).map fun i => mul (poly k 0 p i (number m)) (power (base k 0 i) m)))
        (real (.lit (value d m))))))

def fixed (k : ℕ) (p : Pattern) (b : ℕ) : Formula :=
  both (equal (base k 0 b) (real (.var 0))) (.pos (coeff k 0 p b (top p)).1)

def vectors (B : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n+1 =>
    let rest := vectors B n
    (List.range (2*B+1)).flatMap fun j => rest.map ((Int.ofNat j - Int.ofNat B) :: ·)

def mono (p : Pattern) (z : ℕ → Z) (e : List ℤ) :=
  product ((idx p).map fun i => zpower (z i) (e[i]?.getD 0))

def w (i : ℕ) := pair (2*i)

def torus (d : Datum) (p : Pattern) (off : ℕ) : Formula :=
  let z := fun i => if i ∈ dom p then
    mul (base d.1.1.length off i) (real (.var (off+1))) else one
  both (allOf (idx p) fun i => eq (norm2 (w i)) (.lit 1))
    (allOf (vectors (radius d p.length) p.length) fun e =>
      implies (equal (mono p z e) one) (equal (mono p w e) one))

def linear (p : Pattern) (c : ℕ → Z) :=
  total ((dom p).map fun i => (mul (c i) (w i)).1)

def lead (d : Datum) (p : Pattern) : Formula :=
  let off := 2*p.length
  bind off (both (torus d p off)
    (lt (linear p (fun i => coeff d.1.1.length off p i (top p))) (.lit 0)))

def stable (d : Datum) (p : Pattern) (cut : Option ℕ) : Formula :=
  let n := 2*p.length
  let x := Term.var n
  let y := (cut.map number).getD (.var (n+1))
  let off := n+1+(if cut.isSome then 0 else 1)
  let φ := universal (n+1) (implies (both (le y x) (torus d p off))
    (le (.lit 0) (linear p (fun i => poly d.1.1.length off p i x))))
  if cut.isSome then φ else .ex φ

def critical (k : ℕ) (p : Pattern) : Formula :=
  if (dom p).length != 3 || (dom p).any (fun j => deg p j != 1) then fail else
  someOf (dom p) fun i => someOf (dom p) fun j => someOf (dom p) fun h =>
    if i = j ∨ i = h ∨ j = h then fail else
    let A := (coeff k 0 p i 1).1
    let ν := pair 2
    let twice := mul (real (.lit 2))
    let t := mul (twice (coeff k 0 p j 0)) (bar ν)
    let E := plus (coeff k 0 p i 0).1 t.1
    let price := times (.lit 7) A
    let test := either (lt E (.lit 0))
      (both (.zero E) (either (le price t.2) (le price (minus t.2))))
    allOf [fixed k p i, equal (base k 0 h) (bar (base k 0 j)),
      equal (coeff k 0 p h 0) (bar (coeff k 0 p j 0)),
      equal (coeff k 0 p h 1) (bar (coeff k 0 p j 1)),eq (norm2 ν) (.lit 1),
      equal (twice (coeff k 0 p j 1)) (mul (real (minus A)) ν),test] id

def question (d : Datum) (p : Pattern) : ℕ → Formula
  | 0 => .neg (someOf (dom p) (fixed d.1.1.length p))
  | 1 => both (someOf (dom p) (fixed d.1.1.length p)) (lead d p)
  | 2 => both (someOf (dom p) (fixed d.1.1.length p)) (stable d p none)
  | 3 => critical d.1.1.length p
  | n+4 => both (someOf (dom p) (fixed d.1.1.length p)) (stable d p (some n))

def sentence (d : Datum) (q : ℕ) : Formula :=
  let k := d.1.1.length
  someOf (shapes k k) fun p =>
    if (dom p).isEmpty then fail else
    bind (width k p) (both (presentation d p) (question d p q))

def run (d : Datum) (q : ℕ) : Bool := evalBool (sentence d q)

/-- Precise remaining interface from finite polynomial constraints to syntax. -/
def Reflection : Prop :=
  ∀ d, CheckP5.guard d → ∀ n, truth (sentence d n) ↔ query d n

theorem run_correct (cells : Sym.CellSpec) (h : Reflection) : Correct run :=
  fun d hg n => (evalBool_spec cells (sentence d n)).symm.trans (h d hg n)

end Row31.Phase.Encode
end

-- SOURCE row31_phasetests.Dispatch
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1000

namespace Row31.Phase

def dispatch (next : Datum → Bool × ℕ) (d : Datum) : Bool × ℕ :=
  (early d).getD (next d)

theorem dispatch_comp {f : Datum → Bool × ℕ} (hf : Computable f) : Computable (dispatch f) := by
  have hk : Primrec (fun d : Datum => d.1.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have hn : PrimrecPred (fun d : Datum => d.1.1.length = 1) :=
    Primrec.eq.comp hk (Primrec.const 1)
  apply (Computable.cond valid_comp
    (Computable.cond hn.decide.to_comp simpleAnswer_comp hf) (Computable.const (false,0))).of_eq
  intro d
  cases h : valid d <;> by_cases h₁ : d.1.1.length = 1 <;> simp [dispatch,early,h,h₁]

theorem dispatch_spec {f : Datum → Bool × ℕ} (hf : BranchSpec f) : BranchSpec (dispatch f) := by
  constructor
  · intro d
    cases h : early d with
    | none => simpa only [dispatch,h,Option.getD_none] using hf.1 d
    | some a =>
      simp only [dispatch,h,Option.getD_some]
      intro ht
      obtain ⟨s,β,Q,hp,hn⟩ := (early_spec h).1 ht
      exact ⟨s,β,Q,hp,.inl hn⟩
  · intro d
    cases h : early d with
    | none => simpa only [dispatch,h,Option.getD_none] using hf.2 d
    | some a =>
      simp only [dispatch,h,Option.getD_some]
      intro ht s β Q hp
      exact .inr (.inl (fun x _ => (early_spec h).2 ht s β Q hp x))

/-- The proof parameter only guarantees termination when the general route
is taken. Closed inputs with a fast answer can be executed unconditionally. -/
def Ready (test : Datum → ℕ → Bool) (d : Datum) : Prop :=
  early d = none → ∃ n, trial test d n = true

def runAt (test : Datum → ℕ → Bool) (d : Datum) (h : Ready test d) : Bool × ℕ :=
  match he : early d with
  | some a => a
  | none => route test (fun _ => Nat.find (h he)) d

variable {test : Datum → ℕ → Bool}

def program (ht : Correct test) (d : Datum) : Bool × ℕ :=
  runAt test d (fun _ => trial_total ht d)

theorem program_eq (ht : Correct test) :
    program ht = dispatch (b test ht) := by
  funext d
  unfold program runAt dispatch
  split
  next he => simp [he]
  next he => simp only [he,Option.getD_none]; rfl

theorem program_comp (hc : Computable₂ test) (ht : Correct test) :
    Computable (program ht) := by
  rw [program_eq]
  exact dispatch_comp (b_comp hc ht)

theorem program_spec (ht : Correct test) : BranchSpec (program ht) := by
  rw [program_eq]
  exact dispatch_spec (b_spec ht)

end Row31.Phase
end

-- SOURCE row31_phasetests.Sampling
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Row31.Hermite
open Polynomial Filter

/-- In the monic quotient the trace is obtained by taking one coefficient
from each reduced shifted column, as used by the executable matrix code. -/
theorem trace_columns {T : ℝ[X]} (ht : T.Monic) (g : ℝ[X]) :
    Algebra.trace ℝ (AdjoinRoot T) (AdjoinRoot.mk T g) =
      ∑ j : Fin T.natDegree, ((g * X^(j : ℕ)) %ₘ T).coeff (j : ℕ) := by
  rw [Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasisAux' ht),
    Algebra.leftMulMatrix_apply, Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  have h : AdjoinRoot.powerBasisAux' ht j = AdjoinRoot.root T ^ (j : ℕ) :=
    (AdjoinRoot.powerBasis' ht).basis_eq_pow j
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Algebra.coe_lmul_eq_mul,LinearMap.mul_apply',h,
    ← AdjoinRoot.mk_X,← map_pow,← map_mul,AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk]

theorem hermite_matrix {T : ℝ[X]} (ht : T.Monic) (g : ℝ[X]) (i j : ℕ) :
    tracePair T g (AdjoinRoot.root T ^ i) (AdjoinRoot.root T ^ j) =
      ∑ k : Fin T.natDegree, ((g * X^(i+j) * X^(k : ℕ)) %ₘ T).coeff k := by
  rw [tracePair,mul_assoc,← pow_add,← AdjoinRoot.mk_X,← map_pow,← map_mul,trace_columns ht]

variable {q : ℕ}

def pattern (p : Fin q → ℝ[X]) (x : ℝ) : Vec q := fun i => signOf ((p i).eval x)
def rightSigns (p : Fin q → ℝ[X]) : Vec q := fun i => signOf (p i).leadingCoeff
def leftSigns (p : Fin q → ℝ[X]) : Vec q := fun i =>
  signOf ((p i).leadingCoeff * (-1 : ℝ)^(p i).natDegree)

lemma right_sign {p : ℝ[X]} {x : ℝ} (h : p = 0 ∨ ∀ y, p.IsRoot y → y < x) :
    signOf (p.eval x) = signOf p.leadingCoeff := by
  rcases h with rfl|hr
  · simp
  rcases le_total 0 p.leadingCoeff with hp|hp
  · have hx := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hr hp
    have hn : p.leadingCoeff ≠ 0 := fun hz => by
      rw [leadingCoeff_eq_zero.mp hz,eval_zero] at hx
      exact lt_irrefl _ hx
    simp [signOf,hx.not_gt,hx.ne',hp.not_gt,hn]
  · have hx := Polynomial.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hr hp
    have hn : p.leadingCoeff ≠ 0 := fun hz => by
      rw [leadingCoeff_eq_zero.mp hz,eval_zero] at hx
      exact lt_irrefl _ hx
    simp [signOf,hx,lt_of_le_of_ne hp hn]

lemma left_sign {p : ℝ[X]} {x : ℝ} (h : p = 0 ∨ ∀ y, p.IsRoot y → x < y) :
    signOf (p.eval x) = signOf (p.leadingCoeff * (-1 : ℝ)^p.natDegree) := by
  have h' : p.comp (-X) = 0 ∨ ∀ y, (p.comp (-X)).IsRoot y → y < -x := by
    rcases h with rfl|hr
    · simp
    right
    intro y hy
    have ht := hr (-y) (by simpa [IsRoot,eval_comp] using hy)
    linarith
  simpa [eval_comp,leadingCoeff_comp (show (-X : ℝ[X]).natDegree ≠ 0 by simp)] using right_sign h'

private lemma same_sign {a b x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (p : ℝ[X]) (h : ∀ z ∈ Set.Ioo a b, ¬p.IsRoot z) :
    signOf (p.eval x) = signOf (p.eval y) := by
  have nx : p.eval x ≠ 0 := h x hx
  have ny : p.eval y ≠ 0 := h y hy
  have aux {u v : ℝ} (hu : u ∈ Set.Ioo a b) (hv : v ∈ Set.Ioo a b)
      (hu' : p.eval u < 0) (hv' : 0 < p.eval v) : False := by
    obtain ⟨z,hz,he⟩ := isPreconnected_Ioo.intermediate_value hu hv p.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (p.eval u) (p.eval v) from ⟨hu'.le,hv'.le⟩)
    exact h z hz he
  rcases lt_or_gt_of_ne nx with h₁|h₁ <;> rcases lt_or_gt_of_ne ny with h₂|h₂
  · simp [signOf,h₁,h₂]
  · exact (aux hx hy h₁ h₂).elim
  · exact (aux hy hx h₂ h₁).elim
  · simp [signOf,h₁.not_gt,h₂.not_gt,nx,ny]

/-- Rolle sampling between adjacent roots. The hypothesis on H allows
identically zero inputs and nonzero constants without adding spurious roots. -/
theorem sample_signs {H : ℝ[X]} (hH : H ≠ 0) (p : Fin q → ℝ[X])
    (hp : ∀ i, p i = 0 ∨ p i ∣ H) (x : ℝ) :
    pattern p x = leftSigns p ∨ pattern p x = rightSigns p ∨
      ∃ y, (H * derivative H).IsRoot y ∧ pattern p x = pattern p y := by
  classical
  by_cases hx : H.IsRoot x
  · exact .inr (.inr ⟨x,by simp [IsRoot,eval_mul,show H.eval x = 0 from hx],rfl⟩)
  let S := H.roots.toFinset
  have mem (z : ℝ) : z ∈ S ↔ H.IsRoot z := by simp [S,mem_roots hH]
  let L := S.filter (· < x)
  let R := S.filter (x < ·)
  by_cases hl : L.Nonempty
  · right
    by_cases hr : R.Nonempty
    · right
      let a := L.max' hl
      let b := R.min' hr
      obtain ⟨ha,hax⟩ := Finset.mem_filter.mp (L.max'_mem hl)
      obtain ⟨hb,hxb⟩ := Finset.mem_filter.mp (R.min'_mem hr)
      have hax' : a < x := hax
      have hxb' : x < b := hxb
      have hfree (z : ℝ) (hz : z ∈ Set.Ioo a b) : ¬H.IsRoot z := by
        intro he
        rcases lt_trichotomy z x with h|h|h
        · exact hz.1.not_ge (L.le_max' _ (Finset.mem_filter.mpr ⟨(mem z).mpr he,h⟩))
        · exact hx (h ▸ he)
        · exact hz.2.not_ge (R.min'_le _ (Finset.mem_filter.mpr ⟨(mem z).mpr he,h⟩))
      have e : H.eval a = H.eval b := ((mem _).mp ha).trans ((mem _).mp hb).symm
      obtain ⟨y,hy,he⟩ := exists_deriv_eq_zero (hax'.trans hxb') H.continuousOn e
      rw [H.deriv] at he
      refine ⟨y,by simp [IsRoot,eval_mul,he],?_⟩
      funext i
      rcases hp i with hi|hi
      · simp [pattern,hi]
      exact same_sign ⟨hax',hxb'⟩ hy (p i) fun z hz h => hfree z hz (IsRoot.dvd h hi)
    · left
      funext i
      apply right_sign
      exact (hp i).imp_right fun hi y hy => lt_of_not_ge fun hle => hr
        ⟨y,Finset.mem_filter.mpr ⟨(mem y).mpr (IsRoot.dvd hy hi),lt_of_le_of_ne hle
          (fun e => hx (e.symm ▸ IsRoot.dvd hy hi))⟩⟩
  · left
    funext i
    apply left_sign
    exact (hp i).imp_right fun hi y hy => lt_of_not_ge fun hle => hl
      ⟨y,Finset.mem_filter.mpr ⟨(mem y).mpr (IsRoot.dvd hy hi),lt_of_le_of_ne hle
        (fun e => hx (e ▸ IsRoot.dvd hy hi))⟩⟩

/-- Sound and complete test once the moments at the distinct real roots of
H H' have been obtained. No squarefree or simple-root assumption on H. -/
theorem sign_decision {H : ℝ[X]} (hH : H ≠ 0) (hd : derivative H ≠ 0)
    (p : Fin q → ℝ[X]) (hp : ∀ i, p i = 0 ∨ p i ∣ H) (s : Vec q) (m : Vec q → ℤ)
    (hm : ∀ a, m a = ∑ x ∈ (H * derivative H).roots.toFinset, entry a (pattern p x)) :
    (∃ x, s = pattern p x) ↔ s = leftSigns p ∨ s = rightSigns p ∨ 0 < recover m s := by
  rw [realizes_iff _ _ _ hm]
  constructor
  · rintro ⟨x,rfl⟩
    exact (sample_signs hH p hp x).imp_right (Or.imp_right (fun ⟨y,hy,he⟩ =>
      ⟨y,Multiset.mem_toFinset.mpr ((mem_roots (mul_ne_zero hH hd)).mpr hy),he⟩))
  · intro hs
    have ht := H.roots.toFinset.finite_toSet
    obtain ⟨a,ha⟩ := ht.bddBelow
    obtain ⟨b,hb⟩ := ht.bddAbove
    rcases hs with h|h|⟨x,_,h⟩
    · refine ⟨a-1,h.trans (funext fun i => (left_sign ((hp i).imp_right fun hi y hy => ?_)).symm)⟩
      exact (sub_one_lt a).trans_le (ha (Multiset.mem_toFinset.mpr ((mem_roots hH).mpr (IsRoot.dvd hy hi))))
    · refine ⟨b+1,h.trans (funext fun i => (right_sign ((hp i).imp_right fun hi y hy => ?_)).symm)⟩
      exact (hb (Multiset.mem_toFinset.mpr ((mem_roots hH).mpr (IsRoot.dvd hy hi)))).trans_lt (lt_add_one b)
    · exact ⟨x,h⟩

end Row31.Hermite
end
end

-- SOURCE row31_phasetests.TraceRoots
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

noncomputable section
namespace Row31.Hermite
open Polynomial Matrix

/-- Multiplication on the power basis after extension of scalars to ℂ. -/
def action (T g : ℝ[X]) : Matrix (Fin T.natDegree) (Fin T.natDegree) ℂ :=
  Matrix.of fun i j => (((g * X^(j : ℕ)) %ₘ T).coeff i : ℂ)

lemma evaluation_matrix {T : ℝ[X]} (ht : T.Monic) (g : ℝ[X])
    (z : Fin T.natDegree → ℂ) (hz : ∀ i, aeval (z i) T = 0) :
    vandermonde z * action T g = diagonal (fun i => aeval (z i) g) * vandermonde z := by
  ext i j
  have h₁ : T ≠ 1 := by intro h; simpa [h] using hz i
  have h := congrArg (aeval (z i)) (modByMonic_add_div (g * X^(j : ℕ)) T)
  simp only [map_add,map_mul,map_pow,aeval_X,hz,zero_mul,add_zero] at h
  rw [diagonal_mul,vandermonde_apply,← h,
    aeval_eq_sum_range' (natDegree_modByMonic_lt _ ht h₁),← Fin.sum_univ_eq_sum_range]
  simp only [Matrix.mul_apply,vandermonde_apply,action,Matrix.of_apply,Algebra.smul_def]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Trace at every element of a monic separable quotient, even if the
quotient is not a field. Evaluation on the complex roots diagonalizes the
whole multiplication representation, without choosing real factors. -/
theorem trace_roots {T : ℝ[X]} (ht : T.Monic) (hs : T.Separable) (g : ℝ[X]) :
    (Algebra.trace ℝ (AdjoinRoot T) (AdjoinRoot.mk T g) : ℂ) =
      ∑ x : T.rootSet ℂ, aeval (x : ℂ) g := by
  classical
  let e := (Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hs
    (IsAlgClosed.splits (T.map (algebraMap ℝ ℂ))))).symm
  let z := fun i => (e i : ℂ)
  have hz (i) : aeval (z i) T = 0 := (mem_rootSet_of_ne ht.ne_zero).mp (e i).property
  have hi : IsUnit (vandermonde z).det :=
    isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr
      (Subtype.val_injective.comp e.injective))
  have he : (Algebra.trace ℝ (AdjoinRoot T) (AdjoinRoot.mk T g) : ℂ) = (action T g).trace := by
    simp [trace_columns ht,Matrix.trace,action]
  rw [he,← e.sum_comp (fun x => aeval (x : ℂ) g)]
  change _ = ∑ i, aeval (z i) g
  rw [← Matrix.trace_diagonal,← Matrix.one_mul (action T g),
    ← Matrix.nonsing_inv_mul _ hi,Matrix.mul_assoc,evaluation_matrix ht g z hz,
    ← Matrix.mul_assoc,Matrix.trace_mul_cycle,Matrix.mul_nonsing_inv _ hi,Matrix.one_mul]

theorem trace_quadratic {T : ℝ[X]} (ht : T.Monic) (hs : T.Separable) (g u : ℝ[X]) :
    (tracePair T g (AdjoinRoot.mk T u) (AdjoinRoot.mk T u) : ℂ) =
      ∑ x : T.rootSet ℂ, aeval (x : ℂ) g * (aeval (x : ℂ) u)^2 := by
  rw [tracePair,← map_mul,← map_mul,trace_roots ht hs]
  simp only [map_mul,sq,mul_assoc]

end Row31.Hermite
end
end

-- SOURCE row31_phasetests.Signature
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Row31.Hermite
open Polynomial Module
open scoped ComplexConjugate

/- A pair of nonreal roots carries one real and one imaginary coordinate.
At a nonzero value of g we change coordinates by a complex square root.
The change is used solely to prove inertia, never in the decision procedure. -/
namespace Split

def twist (a : ℂ) : ℂ :=
  if a = 0 then 1 else Classical.choose (IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide))

lemma twist_sq {a : ℂ} (ha : a ≠ 0) : twist a ^ 2 = a := by
  simp only [twist,ha,↓reduceIte]
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide))

lemma twist_ne (a : ℂ) : twist a ≠ 0 := by
  by_cases h : a = 0
  · simp [twist,h]
  intro hz
  apply h
  rw [← twist_sq h,hz]
  norm_num

def coord (y : ℝ) (a u : ℂ) : ℝ :=
  if 0 < y then (twist a * u).re
  else if y < 0 then (twist (conj a) * conj u).im else u.re

def weight (y : ℝ) (a : ℂ) : ℝ :=
  if 0 < y then (if a = 0 then 0 else 2)
  else if y < 0 then (if a = 0 then 0 else -2) else a.re

lemma coord_zero_pos {y : ℝ} {a u : ℂ} (hy : 0 < y)
    (h : coord y a u = 0) (h' : coord (-y) (conj a) (conj u) = 0) : u = 0 := by
  apply (mul_eq_zero.mp (show twist a * u = 0 from ?_)).resolve_left (twist_ne _)
  apply Complex.ext
  · simpa [coord,hy] using h
  · simpa [coord,hy,hy.not_gt] using h'

lemma coord_zero {y : ℝ} {a u : ℂ} (hu : y = 0 → conj u = u)
    (h : coord y a u = 0) (h' : coord (-y) (conj a) (conj u) = 0) : u = 0 := by
  rcases lt_trichotomy 0 y with hy|hy|hy
  · exact coord_zero_pos hy h h'
  · have he := congrArg Complex.im (hu hy.symm)
    simp only [Complex.conj_im] at he
    apply Complex.ext
    · simpa [coord,← hy] using h
    · simp only [Complex.zero_im]; linarith
  · have hx := coord_zero_pos (neg_pos.mpr hy) h' (by simpa using h)
    simpa using congrArg (starRingEnd ℂ) hx

def contribution (y : ℝ) (a u : ℂ) := weight y a * (coord y a u)^2

lemma pair_pos {y : ℝ} (hy : 0 < y) (a u : ℂ) :
    contribution y a u + contribution (-y) (conj a) (conj u) = 2 * (a * u^2).re := by
  by_cases ha : a = 0
  · simp [contribution,weight,hy,hy.not_gt,ha]
  have he : a * u^2 = (twist a * u)^2 := by rw [mul_pow,twist_sq ha]
  rw [he]
  simp [contribution,weight,coord,hy,hy.not_gt,ha,sq,Complex.mul_re]
  ring

lemma pair_sum (y : ℝ) (a u : ℂ) (hu : y = 0 → conj u = u) :
    contribution y a u + contribution (-y) (conj a) (conj u) = 2 * (a * u^2).re := by
  rcases lt_trichotomy 0 y with hy|hy|hy
  · exact pair_pos hy a u
  · have he := congrArg Complex.im (hu hy.symm)
    simp only [Complex.conj_im] at he
    have him : u.im = 0 := by linarith
    simp [contribution,weight,coord,← hy,him,sq,Complex.mul_re,Complex.mul_im]
    ring
  · simpa [add_comm,← map_pow,← map_mul] using pair_pos (neg_pos.mpr hy) (conj a) (conj u)

variable {T : ℝ[X]}

def bar (ht : T.Monic) (z : T.rootSet ℂ) : T.rootSet ℂ :=
  ⟨conj (z : ℂ), (mem_rootSet_of_ne ht.ne_zero).mpr (by
    rw [aeval_conj,(mem_rootSet_of_ne ht.ne_zero).mp z.property,map_zero])⟩

def invol (ht : T.Monic) : T.rootSet ℂ ≃ T.rootSet ℂ :=
  Function.Involutive.toPerm (bar ht) (fun _ => Subtype.ext (starRingEnd_self_apply _))

lemma real_at {x : ℂ} (p : ℝ[X]) (h : x.im = 0) : conj (aeval x p) = aeval x p := by
  rw [← aeval_conj, show conj x = x by apply Complex.ext <;> simp [h]]

def coords (ht : T.Monic) (g : ℝ[X]) : AdjoinRoot T →ₗ[ℝ] (T.rootSet ℂ → ℝ) where
  toFun u z := coord z.val.im (aeval z.val g) (aeval z.val (AdjoinRoot.modByMonicHom ht u))
  map_add' := by
    intro u v
    funext z
    simp only [map_add,Pi.add_apply,coord,mul_add,Complex.add_re,Complex.add_im]
    split_ifs <;> rfl
  map_smul' := by
    intro c u
    funext z
    simp only [map_smul,Pi.smul_apply, RingHom.id_apply,coord]
    split_ifs <;> simp [Complex.real_smul,mul_left_comm]

lemma separates (ht : T.Monic) (hs : T.Separable) {u : AdjoinRoot T}
    (h : ∀ z : T.rootSet ℂ, aeval z.val (AdjoinRoot.modByMonicHom ht u) = 0) : u = 0 := by
  let p := AdjoinRoot.modByMonicHom ht u
  have hp : p = 0 := by
    by_contra hn
    have he : T.rootSet ℂ ⊆ p.rootSet ℂ :=
      fun z hz => (mem_rootSet_of_ne hn).mpr (h ⟨z,hz⟩)
    have hle := (Set.ncard_le_ncard he).trans (ncard_rootSet_le p ℂ)
    rw [← Set.fintypeCard_eq_ncard,card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)] at hle
    have hdeg : p.degree < T.degree := by
      unfold p
      obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective u
      rw [AdjoinRoot.modByMonicHom_mk]
      exact degree_modByMonic_lt _ ht
    rw [degree_eq_natDegree hn,degree_eq_natDegree ht.ne_zero] at hdeg
    exact hdeg.not_ge (by exact_mod_cast hle)
  calc
    u = AdjoinRoot.mk T p := (AdjoinRoot.mk_leftInverse ht u).symm
    _ = 0 := by rw [hp,map_zero]

theorem coordinates_injective (ht : T.Monic) (hs : T.Separable) (g : ℝ[X]) :
    Function.Injective (coords ht g) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro u hu
  apply separates ht hs
  intro z
  apply coord_zero (a := aeval z.val g) (real_at _)
  · exact congrFun hu z
  · have he := congrFun hu (bar ht z)
    simpa only [coords,LinearMap.coe_mk,AddHom.coe_mk,bar,aeval_conj,Complex.conj_im,
      Pi.zero_apply] using he

def weights (T g : ℝ[X]) (z : T.rootSet ℂ) : ℝ := weight z.val.im (aeval z.val g)

def quadratic (T g : ℝ[X]) : QuadraticForm ℝ (AdjoinRoot T) :=
  LinearMap.BilinMap.toQuadraticMap ((Algebra.traceForm ℝ (AdjoinRoot T)).comp
    (LinearMap.mulLeft ℝ (AdjoinRoot.mk T g)) LinearMap.id)

lemma quadratic_apply (g : ℝ[X]) (u : AdjoinRoot T) :
    quadratic T g u = tracePair T g u u := rfl

lemma paired_trace (ht : T.Monic) (hs : T.Separable) (g p : ℝ[X]) :
    (∑ z : T.rootSet ℂ, contribution z.val.im (aeval z.val g) (aeval z.val p)) =
      tracePair T g (AdjoinRoot.mk T p) (AdjoinRoot.mk T p) := by
  let f := fun z : T.rootSet ℂ => contribution z.val.im (aeval z.val g) (aeval z.val p)
  have ht' := congrArg Complex.re (trace_quadratic ht hs g p)
  rw [Complex.ofReal_re,Complex.re_sum] at ht'
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [ht',two_mul,Finset.mul_sum]
  change (∑ z, f z) + (∑ z, f z) = _
  conv_lhs => rhs; rw [← (invol ht).sum_comp f]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  change f z + f (bar ht z) = _
  simp only [f,bar,aeval_conj,Complex.conj_im]
  exact pair_sum _ _ _ (real_at p)

theorem diagonalize (ht : T.Monic) (hs : T.Separable) (g : ℝ[X]) :
    QuadraticMap.Equivalent (quadratic T g)
      (QuadraticMap.weightedSumSquares ℝ (weights T g)) := by
  have he : finrank ℝ (AdjoinRoot T) = finrank ℝ (T.rootSet ℂ → ℝ) := by
    rw [finrank_eq_card_basis (AdjoinRoot.powerBasisAux' ht), Fintype.card_fin,finrank_pi,
      card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)]
  refine ⟨⟨LinearEquiv.ofInjectiveOfFinrankEq _ (coordinates_injective ht hs g) he, ?_⟩⟩
  intro u
  change QuadraticMap.weightedSumSquares ℝ (weights T g) (coords ht g u) = _
  rw [QuadraticMap.weightedSumSquares_apply,quadratic_apply]
  simp only [smul_eq_mul,← sq]
  have h := paired_trace ht hs g (AdjoinRoot.modByMonicHom ht u)
  rw [AdjoinRoot.mk_leftInverse ht u] at h
  exact h

lemma weight_signs {ι : Type} [Fintype ι] (w : ι → ℝ) :
    ({i | 0 < w i}.ncard : ℤ) - ({i | w i < 0}.ncard : ℤ) = ∑ i, node (signOf (w i)) := by
  classical
  have card (p : ι → Prop) [DecidablePred p] :
      ({i | p i}.ncard : ℤ) = ∑ i, if p i then (1 : ℤ) else 0 := by
    rw [Set.ncard_eq_toFinset_card, show {i | p i}.toFinite.toFinset =
      Finset.univ.filter p by ext i; simp,Finset.card_filter]
    simp
  rw [card,card,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (w i) 0 with h|h|h
  · simp [node,signOf,h,h.not_gt]
  · simp [node,signOf,h]
  · simp [node,signOf,h,h.not_gt,h.ne']

lemma sign_conj (y : ℝ) (a : ℂ) :
    node (signOf (weight y a)) + node (signOf (weight (-y) (conj a))) =
    2 * (if y = 0 then node (signOf a.re) else 0) := by
  rcases lt_trichotomy y 0 with h|h|h
  · by_cases ha : a = 0 <;> norm_num [weight,h,h.ne,h.not_gt,ha,node,signOf]
  · simp [weight,h,two_mul]
  · by_cases ha : a = 0 <;> norm_num [weight,h,h.ne',h.not_gt,ha,node,signOf]

lemma eval_real (p : ℝ[X]) (x : ℝ) : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) :=
  aeval_ofReal (K := ℂ) p x

lemma cancel_pairs (ht : T.Monic) (g : ℝ[X]) :
    (∑ z : T.rootSet ℂ, node (signOf (weights T g z))) =
      ∑ x ∈ T.roots.toFinset, node (signOf (g.eval x)) := by
  classical
  let f := fun z : T.rootSet ℂ => node (signOf (weights T g z))
  suffices (∑ z, f z) = ∑ z : T.rootSet ℂ, if z.val.im = 0 then
      node (signOf (aeval z.val g).re) else 0 by
    rw [show (∑ z, node (signOf (weights T g z))) = ∑ z, f z from rfl,this,← Finset.sum_filter]
    have re (z : T.rootSet ℂ) (h : z.val.im = 0) : (z.val.re : ℂ) = z.val := by
      apply Complex.ext <;> simp [h]
    refine Finset.sum_bij (fun z _ => z.val.re) ?_ ?_ ?_ ?_
    · intro z hz
      have he := (mem_rootSet_of_ne ht.ne_zero).mp z.property
      have h := re z (Finset.mem_filter.mp hz).2
      rw [← h,eval_real] at he
      simpa [mem_roots ht.ne_zero,IsRoot] using he
    · intro z hz y hy he
      exact Subtype.ext ((re z (Finset.mem_filter.mp hz).2).symm.trans
        ((congrArg Complex.ofReal he).trans (re y (Finset.mem_filter.mp hy).2)))
    · intro x hx
      have h : T.eval x = 0 := (mem_roots ht.ne_zero).mp (Multiset.mem_toFinset.mp hx)
      have h' : (x : ℂ) ∈ T.rootSet ℂ := (mem_rootSet_of_ne ht.ne_zero).mpr
        (by rw [eval_real,h]; simp)
      exact ⟨⟨_,h'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Complex.ofReal_im _⟩,rfl⟩
    · intro z hz
      have he := congrArg (fun t : ℂ => aeval t g) (re z (Finset.mem_filter.mp hz).2)
      simp only [eval_real] at he
      rw [← he,Complex.ofReal_re]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
  rw [two_mul,Finset.mul_sum]
  conv_lhs => rhs; rw [← (invol ht).sum_comp f]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  change f z + f (bar ht z) = _
  simp only [f,weights,bar,aeval_conj,Complex.conj_im,sign_conj]

end Split

open Split

/-- Hermite–Sylvester for the full monic squarefree quotient, including
zero weights. Both null directions at a zero complex weight are retained. -/
theorem trace_signature {T : ℝ[X]} (ht : T.Monic) (hs : T.Separable) (g : ℝ[X]) :
    (sigPos (quadratic T g) : ℤ) - (sigNeg (quadratic T g) : ℤ) =
      ∑ x ∈ T.roots.toFinset, node (signOf (g.eval x)) := by
  have e := diagonalize ht hs g
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares e,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares e,weight_signs,cancel_pairs ht]

end Row31.Hermite
end
end

-- SOURCE row31_phasetests.Moments
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
namespace Row31.Hermite
open Polynomial

/-- A checkable specification for monic squarefree reduction. Scaling the
gcd and both cofactors by reciprocal units does not change this condition. -/
def Reduced (f T : ℝ[X]) : Prop :=
  T.Monic ∧ ∃ a q, f = a*T ∧ derivative f = a*q ∧ IsCoprime T q

lemma reduced_exists {f : ℝ[X]} (hf : f ≠ 0) : ∃ T, Reduced f T := by
  classical
  let a := EuclideanDomain.gcd f (derivative f)
  obtain ⟨p,hp⟩ : a ∣ f := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨q,hq⟩ : a ∣ derivative f := EuclideanDomain.gcd_dvd_right _ _
  have haz : a ≠ 0 := left_ne_zero_of_mul (hp ▸ hf : a * p ≠ 0)
  have hpz : p ≠ 0 := right_ne_zero_of_mul (hp ▸ hf : a * p ≠ 0)
  have hu := leadingCoeff_ne_zero.mpr hpz
  have h : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA f (derivative f),EuclideanDomain.gcdB f (derivative f),?_⟩
    apply mul_left_cancel₀ haz
    have he : a = f * EuclideanDomain.gcdA f (derivative f) +
        derivative f * EuclideanDomain.gcdB f (derivative f) :=
      EuclideanDomain.gcd_eq_gcd_ab _ _
    calc
      _ = (a*p) * EuclideanDomain.gcdA f (derivative f) +
            (a*q) * EuclideanDomain.gcdB f (derivative f) := by ring
      _ = _ := by rw [← hp,← hq,← he,mul_one]
  let c := C p.leadingCoeff
  let v := C p.leadingCoeff⁻¹
  have hv : c*v = 1 := by rw [show c*v = C p.leadingCoeff * C p.leadingCoeff⁻¹ from rfl,
    ← map_mul,mul_inv_cancel₀ hu,map_one]
  refine ⟨p*v,monic_mul_leadingCoeff_inv hpz,a*c,q*v,?_,?_,?_⟩
  · calc
      f = a*p*(c*v) := by rw [hv,mul_one,← hp]
      _ = _ := by ring
  · calc
      derivative f = a*q*(c*v) := by rw [hv,mul_one,← hq]
      _ = _ := by ring
  · obtain ⟨x,y,hxy⟩ := h
    refine ⟨x*c,y*c,?_⟩
    calc
      _ = (x*p+y*q)*(c*v) := by ring
      _ = _ := by rw [hxy,hv,one_mul]

lemma Reduced.roots {f T : ℝ[X]} (h : Reduced f T) (hf : f ≠ 0) :
    T.roots.toFinset = f.roots.toFinset := by
  obtain ⟨ht,a,q,hp,hq,_⟩ := h
  ext x
  simp only [Multiset.mem_toFinset,mem_roots ht.ne_zero,mem_roots hf]
  refine ⟨fun hx => IsRoot.dvd hx (hp.symm ▸ dvd_mul_left _ _ : T ∣ f),
    isRoot_of_isRoot_of_dvd_derivative_mul hf ?_⟩
  exact ⟨q,by rw [hq,hp]; ring⟩

lemma Reduced.separable {f T : ℝ[X]} (h : Reduced f T) (hf : f ≠ 0) : T.Separable := by
  classical
  obtain ⟨ht,a,q,hp,hq,hc⟩ := h
  let ι := algebraMap ℝ ℂ
  have e : f.map ι = a.map ι * T.map ι := by rw [hp,Polynomial.map_mul]
  have e' : derivative (f.map ι) = a.map ι * q.map ι := by rw [derivative_map,hq,Polynomial.map_mul]
  have ne : f.map ι ≠ 0 := Polynomial.map_ne_zero hf
  have ne' : a.map ι * T.map ι ≠ 0 := e ▸ ne
  rw [← separable_map ι,← nodup_roots_iff_of_splits (Polynomial.map_ne_zero ht.ne_zero)
    (IsAlgClosed.splits _),Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_cases hx : (T.map ι).IsRoot x
  · have hn : ¬(q.map ι).IsRoot x := by
      have hc' : IsCoprime ((T.map ι).eval x) ((q.map ι).eval x) :=
        (hc.map (mapRingHom ι)).map (evalRingHom x)
      intro hz
      obtain ⟨u,v,huv⟩ := hc'
      rw [show (T.map ι).eval x = 0 from hx,show (q.map ι).eval x = 0 from hz] at huv
      simp at huv
    have hg : a.map ι * q.map ι ≠ 0 := mul_ne_zero (left_ne_zero_of_mul ne')
      (by intro he; apply hn; rw [he,IsRoot,eval_zero])
    have hr : (f.map ι).IsRoot x := IsRoot.dvd hx (by rw [e]; exact dvd_mul_left _ _)
    have hmul := derivative_rootMultiplicity_of_root hr
    have hpos := (rootMultiplicity_pos (Polynomial.map_ne_zero ht.ne_zero)).mpr hx
    rw [e',rootMultiplicity_mul hg,rootMultiplicity_eq_zero hn,e,rootMultiplicity_mul ne'] at hmul
    omega
  · rw [rootMultiplicity_eq_zero hx]; decide

lemma node_mul (a b : ℝ) : node (signOf (a*b)) = node (signOf a) * node (signOf b) := by
  rcases lt_trichotomy a 0 with ha|ha|ha <;> rcases lt_trichotomy b 0 with hb|hb|hb
  · have h := mul_pos_of_neg_of_neg ha hb
    simp [node,signOf,ha,hb,h.not_gt,h.ne']
  · simp [node,signOf,hb]
  · simp [node,signOf,ha,hb.not_gt,hb.ne',mul_neg_of_neg_of_pos ha hb]
  · simp [node,signOf,ha]
  · simp [node,signOf,ha]
  · simp [node,signOf,ha]
  · simp [node,signOf,hb,ha.not_gt,ha.ne',mul_neg_of_pos_of_neg ha hb]
  · simp [node,signOf,hb]
  · have h := mul_pos ha hb
    simp [node,signOf,ha.not_gt,ha.ne',hb.not_gt,hb.ne',h.not_gt,h.ne']

lemma node_pow (a : ℝ) (n : ℕ) : node (signOf (a^n)) = node (signOf a)^n := by
  induction n with
  | zero => norm_num [node,signOf]
  | succ n ih => rw [pow_succ,node_mul,ih,pow_succ]

variable {q : ℕ}
def moment (T : ℝ[X]) (p : Fin q → ℝ[X]) (a : Vec q) : ℤ :=
  let Q := Split.quadratic T (∏ i, p i ^ (a i).val)
  (sigPos Q : ℤ) - (sigNeg Q : ℤ)

theorem moment_eq {T f : ℝ[X]} (hf : f ≠ 0) (h : Reduced f T)
    (p : Fin q → ℝ[X]) (a : Vec q) :
    moment T p a = ∑ x ∈ f.roots.toFinset, entry a (pattern p x) := by
  simp only [moment,trace_signature h.1 (h.separable hf),h.roots hf]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_prod]
  simp only [entry,pattern,eval_pow]
  generalize (Finset.univ : Finset (Fin q)) = s
  induction s using Finset.induction_on with
  | empty => norm_num [node,signOf]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,node_mul,node_pow,ih]

/-- Complete mathematical univariate decision with no root enumeration in
the test. The two tails and signature queries suffice for every conjunction. -/
theorem hermite_decision {H T : ℝ[X]} (hH : H ≠ 0) (hd : derivative H ≠ 0)
    (ht : Reduced (H * derivative H) T)
    (p : Fin q → ℝ[X]) (hp : ∀ i, p i = 0 ∨ p i ∣ H) (s : Vec q) :
    (∃ x, s = pattern p x) ↔
      s = leftSigns p ∨ s = rightSigns p ∨ 0 < recover (moment T p) s :=
  sign_decision hH hd p hp s _ (moment_eq (mul_ne_zero hH hd) ht p)

end Row31.Hermite
end
end

-- SOURCE row31_phasetests.Polys
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable (v : ℕ → ℝ)

/-- Up to the squarefree step, all coefficients have unit denominator. -/
def Plain (p : Poly) : Prop := ∀ x ∈ p, x.den.val v = 1
def read : Poly → ℝ[X]
  | [] => 0
  | a::p => C (a.num.val v) + X * read p

@[simp] lemma scalar_num (n : ℤ) : (scalar n).num.val v = (n : ℝ) := rfl
@[simp] lemma scalar_den (n : ℤ) : (scalar n).den.val v = 1 := by simp [scalar,Term.val]

lemma read_coeff (p : Poly) (i : ℕ) : (read v p).coeff i = (coeff p i).num.val v := by
  induction p generalizing i with
  | nil => simp [read,coeff]
  | cons a p ih =>
    cases i with
    | zero => simp [read,coeff]
    | succ i => simp [read,coeff_X_mul,ih,coeff]

lemma coeff_den {p : Poly} (hp : Plain v p) (i : ℕ) : (coeff p i).den.val v = 1 := by
  unfold coeff
  by_cases hi : i < p.length
  · simp only [List.getElem?_eq_getElem hi,Option.getD_some]
    exact hp _ (List.getElem_mem hi)
  · simp [List.getElem?_eq_none (not_lt.mp hi)]

lemma add_coeff (p q : Poly) (i : ℕ) (hi : i < max p.length q.length) :
    coeff (add p q) i = fadd (coeff p i) (coeff q i) := by
  unfold add
  simp [coeff,hi]

lemma plain_add {p q : Poly} (hp : Plain v p) (hq : Plain v q) : Plain v (add p q) := by
  intro a h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  simp [fadd,val_times,coeff_den v hp,coeff_den v hq]

lemma read_add {p q : Poly} (hp : Plain v p) (hq : Plain v q) :
    read v (add p q) = read v p + read v q := by
  ext i
  rw [Polynomial.coeff_add, read_coeff, read_coeff, read_coeff]
  by_cases hi : i < max p.length q.length
  · rw [add_coeff _ _ _ hi]
    simp [fadd,val_times,val_plus,coeff_den v hp,coeff_den v hq]
  · obtain ⟨hp',hq'⟩ := max_le_iff.mp (not_lt.mp hi)
    have ha : (add p q).length ≤ i := by simpa [add] using not_lt.mp hi
    simp [coeff,List.getElem?_eq_none hp',List.getElem?_eq_none hq',List.getElem?_eq_none ha]

lemma plain_scale {p : Poly} {a : Frac} (hp : Plain v p) (ha : a.den.val v = 1) :
    Plain v (scale a p) := by
  intro b h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  simp [fmul,val_times,ha,hp j hj]

lemma read_scale (a : Frac) (p : Poly) : read v (scale a p) = C (a.num.val v) * read v p := by
  induction p with
  | nil => simp [scale,read]
  | cons b p ih =>
    rw [show scale a (b::p) = fmul a b :: scale a p from rfl,read,read,ih]
    simp only [fmul,val_times,map_mul]
    ring

lemma plain_mul {p q : Poly} (hp : Plain v p) (hq : Plain v q) : Plain v (mul p q) := by
  induction p with
  | nil => simp [Plain,mul]
  | cons a p ih =>
    simp only [Plain,List.forall_mem_cons] at hp
    apply plain_add v (plain_scale v hq hp.1)
    simp only [Plain,List.forall_mem_cons]
    exact ⟨scalar_den _ _,ih hp.2⟩

lemma read_mul {p q : Poly} (hp : Plain v p) (hq : Plain v q) :
    read v (mul p q) = read v p * read v q := by
  induction p with
  | nil => simp [read,mul]
  | cons a p ih =>
    simp only [Plain,List.forall_mem_cons] at hp
    change read v (add (scale a q) (scalar 0 :: mul p q)) = _
    rw [read_add v (plain_scale v hq hp.1) (by
      simp only [Plain,List.forall_mem_cons]; exact ⟨scalar_den _ _,plain_mul v hp.2 hq⟩),
      read_scale,read,read,ih hp.2]
    simp only [scalar_num,Int.cast_zero,map_zero]
    ring

lemma plain_expand (t : Term) : Plain v (expand t) := by
  induction t with
  | lit n => simp [Plain,expand]
  | var i => cases i <;> simp [Plain,expand,Term.val]
  | neg a ha =>
    intro b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    exact ha j hj
  | add _ _ ha hb => exact plain_add v ha hb
  | mul _ _ ha hb => exact plain_mul v ha hb

lemma read_neg (p : Poly) : read v (p.map fneg) = -read v p := by
  induction p with
  | nil => simp [read]
  | cons a p ih => simp [read,fneg,val_minus,ih,add_comm]

theorem read_expand (t : Term) (x : ℝ) : (read v (expand t)).eval x =
    t.val (fun i => Nat.casesOn i x v) := by
  induction t with
  | lit n => simp [expand,read,Term.val]
  | var i => cases i <;> simp [expand,read,Term.val]
  | neg a ih => rw [expand,read_neg,eval_neg,ih,Term.val]
  | add a b ha hb => rw [expand,read_add v (plain_expand v a) (plain_expand v b),eval_add,ha,hb,Term.val]
  | mul a b ha hb => rw [expand,read_mul v (plain_expand v a) (plain_expand v b),eval_mul,ha,hb,Term.val]

lemma plain_deriv {p : Poly} (hp : Plain v p) : Plain v (deriv p) := by
  intro a h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simp [fmul,val_times,coeff_den v hp]

lemma read_deriv (p : Poly) : read v (deriv p) = derivative (read v p) := by
  ext i
  rw [coeff_derivative,read_coeff,read_coeff]
  by_cases hi : i < p.length-1
  · unfold deriv
    simp [coeff, hi, fmul, val_times, mul_comm]
  · have ha : (deriv p).length ≤ i := by simpa [deriv] using not_lt.mp hi
    have hb : p.length ≤ i+1 := by omega
    simp [coeff,List.getElem?_eq_none ha,List.getElem?_eq_none hb]

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Normalize
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial
abbrev Family := List (Poly × Fin 3)
variable (v : ℕ → ℝ)
def last (p : Poly) := p.getLast?.getD (scalar 0)

def Trimmed (p : Poly) : Prop :=
  Plain v p ∧ (p ≠ [] → (last p).num.val v ≠ 0)

def Good (ps : Family) : Prop := ∀ a ∈ ps, Trimmed v a.1

lemma last_coeff (p : Poly) :
    (read v p).coeff (p.length-1) = (last p).num.val v := by
  rw [read_coeff,last,List.getLast?_eq_getElem?]
  rfl

lemma degree {p : Poly} (h : Trimmed v p) : (read v p).natDegree = p.length-1 := by
  by_cases hp : p = []
  · simp [hp,read]
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_)
    ((last_coeff v p).symm ▸ h.2 hp)
  intro i hi
  have hl : p.length ≤ i := by omega
  rw [read_coeff]
  simp [coeff,List.getElem?_eq_none hl]

lemma not_zero {p : Poly} (h : Trimmed v p) (hp : p ≠ []) : read v p ≠ 0 := by
  intro he
  apply h.2 hp
  rw [← last_coeff,he,coeff_zero]

lemma read_snoc (p : Poly) (a : Frac) (ha : a.num.val v = 0) :
    read v (p ++ [a]) = read v p := by
  induction p <;> simp [read, *]

lemma trim_rev (p : Poly) (hp : Plain v p) (k : Poly → QF) :
    ∃ t, Trimmed v t ∧ read v t = read v p.reverse ∧
      (trimRev p k).eval v = (k t).eval v := by
  induction p with
  | nil => exact ⟨[],by simp [Trimmed,Plain],rfl,rfl⟩
  | cons a p ih =>
    have eq : trimRev (a::p) k =
        branch a.num 1 (fun b => if b then trimRev p k else k (a::p).reverse) := by
      rw [trimRev]
      unfold zero
      apply congrArg (branch a.num 1)
      funext b
      cases b <;> rfl
    rw [eq,branch_eval]
    by_cases ha : a.num.val v = 0
    · obtain ⟨t,ht,hr,he⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      exact ⟨t,ht,by rw [List.reverse_cons,read_snoc v _ _ ha,hr],by simpa [ha,signOf] using he⟩
    · have hs : signOf (a.num.val v) ≠ 1 := by unfold signOf; split_ifs <;> decide
      refine ⟨(a::p).reverse,⟨fun x hx => hp x (List.mem_reverse.mp hx),?_⟩,rfl,?_⟩
      · simp [last,ha]
      · simp [hs]

lemma trim_spec (p : Poly) (hp : Plain v p) (k : Poly → QF) :
    ∃ t, Trimmed v t ∧ read v t = read v p ∧ (trim p k).eval v = (k t).eval v := by
  simpa only [List.reverse_reverse,trim] using trim_rev v p.reverse
    (fun x hx => hp x (List.mem_reverse.mp hx)) k

def accepts (ps : Family) (x : ℝ) : Prop :=
  ∀ a ∈ ps, signOf ((read v a.1).eval x) = a.2

def ready (c : Clause) := process (c.map fun a => (expand a.1,a.2))

theorem process_spec (c : Clause) (k : Family → QF) :
    ∃ ps, Good v ps ∧ (∀ x : ℝ, accepts v ps x ↔ matchesAt (fun i => Nat.casesOn i x v) c) ∧
      (ready c k).eval v = (k ps).eval v := by
  induction c generalizing k with
  | nil => exact ⟨[],by simp [Good],by simp [accepts,matchesAt],rfl⟩
  | cons a c ih =>
    let f := fun t => ready c (fun ps => k ((t,a.2)::ps))
    obtain ⟨t,ht,hr,he⟩ := trim_spec v (expand a.1) (plain_expand v a.1) f
    obtain ⟨ps,hps,hx,hk⟩ := ih (fun ps => k ((t,a.2)::ps))
    refine ⟨(t,a.2)::ps,?_,?_,he.trans hk⟩
    · simp only [Good,List.forall_mem_cons]; exact ⟨ht,hps⟩
    · intro x
      have h := hx x
      simp only [accepts,matchesAt,List.forall_mem_cons,hr,read_expand] at h ⊢
      rw [h]

def endSign (neg : Bool) (p : ℝ[X]) : Fin 3 :=
  signOf (if neg then p.leadingCoeff * (-1 : ℝ)^p.natDegree else p.leadingCoeff)

def endMatch (neg : Bool) (ps : Family) : Prop :=
  ∀ a ∈ ps, endSign neg (read v a.1) = a.2

lemma node_inj {s t : Fin 3} : node s = node t ↔ s = t := by
  simp [node,Fin.ext_iff]

lemma flip_node (x : ℝ) : node (signOf (-x)) = -node (signOf x) := by
  rcases lt_trichotomy x 0 with h|h|h
  · norm_num [signOf,node,h,h.ne,h.not_gt]
  · simp [signOf,node,h]
  · norm_num [signOf,node,h,h.ne',h.not_gt]

lemma last_sign {p : Poly} (ht : Trimmed v p) (neg : Bool) :
    (if neg && (p.length-1) % 2 == 1 then -node (signOf ((last p).val v))
     else node (signOf ((last p).val v))) = node (endSign neg (read v p)) := by
  have he : (last p).val v = (read v p).leadingCoeff := by
    rw [leadingCoeff,degree v ht,last_coeff,Frac.val]
    have hd : (last p).den.val v = 1 := by
      rw [last,List.getLast?_eq_getElem?]; exact coeff_den v ht.1 _
    rw [hd,div_one]
  rw [he,endSign,degree v ht]
  cases neg
  · simp
  · rcases Nat.even_or_odd (p.length-1) with h|h
    · simp [h.neg_one_pow,Nat.even_iff.mp h]
    · simp [h.neg_one_pow,Nat.odd_iff.mp h,flip_node]

lemma tail_spec (neg : Bool) (ps : Family) (hps : Good v ps) (k : Bool → QF) :
    ∃ b, (b = true ↔ endMatch v neg ps) ∧ (tail neg ps k).eval v = (k b).eval v := by
  induction ps with
  | nil => exact ⟨true,by simp [endMatch],rfl⟩
  | cons a ps ih =>
    obtain ⟨p,s⟩ := a
    simp only [Good,List.forall_mem_cons] at hps
    have hd : (last p).den.val v ≠ 0 := by
      rw [last,List.getLast?_eq_getElem?]
      exact (coeff_den v hps.1.1 _).trans_ne one_ne_zero
    let f := fun a : ℤ => if (if neg && (p.length-1) % 2 == 1 then -a else a) = node s
      then tail neg ps k else k false
    have he : tail neg ((p,s)::ps) k = fsign (last p) f := by
      rw [tail]
      apply congrArg (fsign (last p))
      funext b
      dsimp only [f]
      split_ifs <;> rfl
    rw [he,fsign_eval v _ hd]
    unfold f
    simp only [last_sign v hps.1,node_inj]
    by_cases h : endSign neg (read v p) = s
    · obtain ⟨b,hb,hk⟩ := ih hps.2
      exact ⟨b,by simpa [endMatch,h] using hb,by simpa [h] using hk⟩
    · exact ⟨false,by simp [endMatch,h],by simp [h]⟩

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Recover
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial
open scoped Classical

/-- Equality of the two remaining list kernels to their mathematical
specifications. The input and the multipliers have unit denominator.
The intermediate monic polynomial t may have nontrivial denominators. -/
def KernelSpec : Prop :=
  ∀ (v : ℕ → ℝ) (p : Poly), Plain v p → read v p ≠ 0 → ∀ (k : Poly → QF),
    ∃ (t : Poly) (T : ℝ[X]), Reduced (read v p) T ∧
      (squarefree p k).eval v = (k t).eval v ∧
      ∀ (g : Poly), Plain v g → ∀ (l : ℤ → QF),
        (signature t g l).eval v =
          (l ((sigPos (Split.quadratic T (read v g)) : ℤ) -
            (sigNeg (Split.quadratic T (read v g)) : ℤ))).eval v

variable (v : ℕ → ℝ)

def hits (S : Finset ℝ) (ps : Family) (g : Poly) : ℤ :=
  ∑ x ∈ S, if accepts v ps x then 2^ps.length * node (signOf ((read v g).eval x)) else 0

lemma inv_step (s t : Fin 3) (b : ℤ) :
    inv2 s 0 * b + inv2 s 1 * (b * node t) + inv2 s 2 * (b * node t * node t) =
      if t = s then 2*b else 0 := by
  fin_cases s <;> fin_cases t <;> norm_num [node,inv2] <;> ring

lemma hits_cons (S : Finset ℝ) (ps : Family) (s : Fin 3) {g p : Poly}
    (hg : Plain v g) (hp : Plain v p) :
    inv2 s 0 * hits v S ps g + inv2 s 1 * hits v S ps (mul g p) +
      inv2 s 2 * hits v S ps (mul (mul g p) p) = hits v S ((p,s)::ps) g := by
  simp only [hits,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : accepts v ((p,s)::ps) x ↔
      signOf ((read v p).eval x) = s ∧ accepts v ps x := by simp [accepts]
  by_cases h : accepts v ps x
  · simp only [h,he,and_true,↓reduceIte,List.length_cons,read_mul v (plain_mul v hg hp) hp,
      read_mul v hg hp,eval_mul,node_mul,← mul_assoc]
    have hv := inv_step s (signOf ((read v p).eval x)) (2^ps.length * node (signOf ((read v g).eval x)))
    simp only [← mul_assoc] at hv
    rw [hv,pow_succ]
    split <;> ring
  · simp [h,he]

lemma continue_moments (t : Poly) (S : Finset ℝ) (ps : Family) (g : Poly)
    (h : ∀ k, (moments t ps g k).eval v = (k (hits v S ps g)).eval v)
    (a : ℤ) (k : ℤ → QF) :
    ((if a = 0 then (pure 0 : Branch ℤ) else moments t ps g) k).eval v =
      (k (if a = 0 then 0 else hits v S ps g)).eval v := by
  by_cases ha : a = 0
  · simp only [ha,↓reduceIte]; rfl
  · simp [ha,h]

lemma recover_spec (t : Poly) (S : Finset ℝ)
    (hs : ∀ g, Plain v g → ∀ l, (signature t g l).eval v =
      (l (∑ x ∈ S, node (signOf ((read v g).eval x)))).eval v)
    (ps : Family) (hp : Good v ps) (g : Poly) (hg : Plain v g) (k : ℤ → QF) :
    (moments t ps g k).eval v = (k (hits v S ps g)).eval v := by
  induction ps generalizing g k with
  | nil =>
    rw [moments,hs g hg]
    simp [hits,accepts]
  | cons a ps ih =>
    obtain ⟨p,s⟩ := a
    simp only [Good,List.forall_mem_cons] at hp
    have h₁ := plain_mul v hg hp.1.1
    have h₂ := plain_mul v h₁ hp.1.1
    have hstep : moments t ((p,s)::ps) g k = (if inv2 s 0 = 0 then (pure 0 : Branch ℤ) else moments t ps g) (fun a =>
      (if inv2 s 1 = 0 then (pure 0 : Branch ℤ) else moments t ps (mul g p)) (fun b =>
      moments t ps (mul (mul g p) p) (fun c => k (inv2 s 0 * a + inv2 s 1 * b + inv2 s 2 * c)))) := by
      rw [moments]
      by_cases ha : inv2 s 0 = 0 <;> by_cases hb : inv2 s 1 = 0 <;>
        simp only [ha,hb,↓reduceIte] <;> rfl
    rw [hstep]
    rw [continue_moments v t S ps g (ih hp.2 g hg),continue_moments v t S ps _ (ih hp.2 _ h₁),
      ih hp.2 _ h₂,← hits_cons v S ps s hg hp.1.1]
    split_ifs <;> simp_all only [zero_mul]

lemma count_test (S : Finset ℝ) (ps : Family) :
    0 < hits v S ps [scalar 1] ↔ ∃ x ∈ S, accepts v ps x := by
  have he : hits v S ps [scalar 1] = (2:ℤ)^ps.length * (S.filter (accepts v ps)).card := by
    unfold hits
    simp only [read,scalar_num,Int.cast_one,map_one,mul_zero,add_zero,eval_one]
    rw [← Finset.sum_filter]
    norm_num [signOf,node,mul_comm]
  rw [he,mul_pos_iff_of_pos_left (by positivity),Int.natCast_pos,Finset.card_pos]
  simp [Finset.Nonempty]

def rootTest (p : Poly) (ps : Family) : QF :=
  squarefree p (fun t => moments t ps [scalar 1] fun m => .flag (decide (0 < m)))

theorem root_spec (h : KernelSpec) (p : Poly) (hp : Plain v p) (hn : read v p ≠ 0)
    (ps : Family) (hps : Good v ps) :
    (rootTest p ps).eval v = true ↔ ∃ x ∈ (read v p).roots.toFinset, accepts v ps x := by
  obtain ⟨t,T,ht,he,hs⟩ := h v p hp hn
    (fun t => moments t ps [scalar 1] fun m => .flag (decide (0 < m)))
  simp only [trace_signature ht.1 (ht.separable hn),ht.roots hn] at hs
  rw [rootTest,he,recover_spec v t _ hs ps hps _ (by simp [Plain]),QF.eval,
    decide_eq_true_iff,count_test]

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Cells
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial
variable (v : ℕ → ℝ)

def joint (ps : Family) (a : Poly) :=
  ps.foldl (fun g p => if p.1.length ≤ 1 then g else mul g p.1) a

lemma mul_length {a b : Poly} (ha : a ≠ []) (hb : b ≠ []) :
    (mul a b).length = a.length + b.length - 1 := by
  have h : 0 < b.length := List.length_pos_iff.mpr hb
  induction a with
  | nil => contradiction
  | cons x a ih =>
    have he : (mul (x::a) b).length = max b.length ((mul a b).length+1) := by
      change (add (scale x b) (scalar 0 :: mul a b)).length = _
      simp [add,scale]
    rw [he,List.length_cons]
    by_cases hz : a = []
    · simp only [hz,mul,List.foldr_nil,List.length_nil]; omega
    · rw [ih hz]; omega

def Full (a : Poly) : Prop :=
  Plain v a ∧ read v a ≠ 0 ∧ (read v a).natDegree + 1 = a.length

lemma joint_spec (ps : Family) (hps : Good v ps) (a : Poly) (ha : Full v a) :
    Full v (joint ps a) ∧ read v a ∣ read v (joint ps a) ∧
    ∀ b ∈ ps, read v b.1 = 0 ∨ read v b.1 ∣ read v (joint ps a) := by
  induction ps generalizing a with
  | nil => exact ⟨ha,dvd_refl _,by simp⟩
  | cons b ps ih =>
    obtain ⟨p,s⟩ := b
    simp only [Good,List.forall_mem_cons] at hps
    simp only [joint,List.foldl_cons,List.forall_mem_cons]
    by_cases h : p.length ≤ 1
    · simp only [h,↓reduceIte]
      obtain ⟨ht,hd,hr⟩ := ih hps.2 a ha
      refine ⟨ht,hd,?_,hr⟩
      by_cases hn : read v p = 0
      · exact Or.inl hn
      apply Or.inr
      apply IsUnit.dvd
      rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree hn,degree v hps.1,Nat.sub_eq_zero_of_le h]
      rfl
    · simp only [h,↓reduceIte]
      have hn : p ≠ [] := by intro he; simp [he] at h
      have haz : a ≠ [] := by intro he; exact ha.2.1 (by simp [he,read])
      have hp := not_zero v hps.1 hn
      have he := read_mul v ha.1 hps.1.1
      have hf : Full v (mul a p) := by
        refine ⟨plain_mul v ha.1 hps.1.1,he.trans_ne (mul_ne_zero ha.2.1 hp),?_⟩
        rw [he,natDegree_mul ha.2.1 hp,degree v hps.1,mul_length haz hn,← ha.2.2]
        omega
      obtain ⟨ht,hd,hr⟩ := ih hps.2 _ hf
      rw [he] at hd
      exact ⟨ht,dvd_trans (dvd_mul_right _ _) hd,.inr (dvd_trans (dvd_mul_left _ _) hd),hr⟩

def P (ps : Family) (i : Fin ps.length) := read v (ps.get i).1
def target (ps : Family) (i : Fin ps.length) := (ps.get i).2
def jointOf (ps : Family) := joint ps [scalar 1]

theorem joint_full (ps : Family) (hps : Good v ps) :
    Full v (jointOf ps) ∧ ∀ i, P v ps i = 0 ∨ P v ps i ∣ read v (jointOf ps) := by
  have h : Full v [scalar 1] := by simp [Full,Plain,read]
  obtain ⟨h₁,_,h₃⟩ := joint_spec v ps hps _ h
  exact ⟨h₁,List.forall_mem_iff_get.mp h₃⟩

lemma accept_iff (ps : Family) (x : ℝ) :
    accepts v ps x ↔ target ps = pattern (P v ps) x := by
  rw [accepts,List.forall_mem_iff_get,funext_iff]
  exact forall_congr' fun _ => eq_comm

lemma end_iff (ps : Family) (neg : Bool) :
    endMatch v neg ps ↔ target ps = (if neg then leftSigns (P v ps) else rightSigns (P v ps)) := by
  rw [endMatch,List.forall_mem_iff_get,funext_iff]
  cases neg <;> exact forall_congr' fun _ => eq_comm

lemma affine_hit (p : ℝ[X]) (hd : p.natDegree = 1) (s : Fin 3) :
    ∃ x, signOf (p.eval x) = s := by
  have hn : p.coeff 1 ≠ 0 := by
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd)
  refine ⟨((node s : ℝ) - p.coeff 0) / p.coeff 1,?_⟩
  have he : p.eval (((node s : ℝ) - p.coeff 0) / p.coeff 1) = (node s : ℝ) := by
    conv_lhs => arg 2; rw [eq_X_add_C_of_natDegree_le_one hd.le]
    rw [eval_add,eval_mul,eval_C,eval_C,eval_X,mul_div_cancel₀ _ hn,sub_add_cancel]
  rw [he]
  fin_cases s <;> norm_num [node,signOf]

lemma shortcut (ps : Family) (hps : Good v ps) (hlen : ps.length = 1)
    (hh : (jointOf ps).length = 2) : ∃ x, accepts v ps x := by
  obtain ⟨⟨p,s⟩,rfl⟩ := List.length_eq_one_iff.mp hlen
  simp only [jointOf,joint,List.foldl_cons,List.foldl_nil] at hh
  have h : 1 < p.length := by
    by_contra! he
    simp [he] at hh
  simp only [h.not_ge,↓reduceIte] at hh
  rw [mul_length (by simp) (by intro he; simp [he] at h),List.length_cons,List.length_nil] at hh
  have hd := degree v (p := p) (hps (p,s) (by simp))
  obtain ⟨x,hx⟩ := affine_hit (read v p) (by omega) s
  exact ⟨x,by simp [accepts,hx]⟩

def afterTails (ps : Family) : QF :=
  let h := jointOf ps
  if h.length ≤ 1 then .flag false
  else if ps.length = 1 ∧ h.length = 2 then .flag true
  else rootTest (mul h (deriv h)) ps

lemma decision (kernels : KernelSpec) (ps : Family) (hps : Good v ps) :
    (∃ x, accepts v ps x) ↔ endMatch v false ps ∨ endMatch v true ps ∨
      (afterTails ps).eval v = true := by
  let h := jointOf ps
  let H := read v h
  obtain ⟨⟨hp,hn,hdeg⟩,hd⟩ := joint_full v ps hps
  change H.natDegree + 1 = h.length at hdeg
  simp only [end_iff, Bool.false_eq_true, ↓reduceIte]
  unfold afterTails
  by_cases hc : h.length ≤ 1
  · have hH : H.natDegree = 0 := by omega
    have he (x : ℝ) : pattern (P v ps) x = rightSigns (P v ps) ∧
        pattern (P v ps) x = leftSigns (P v ps) := by
      have ht (i : Fin ps.length) : (P v ps i).natDegree = 0 := by
        rcases hd i with hi|hi
        · simp [hi]
        exact Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd hi hn).trans hH.le)
      constructor <;> funext i <;> simp only [pattern,rightSigns,leftSigns,leadingCoeff,ht,
        pow_zero,mul_one] <;> rw [show (P v ps i).eval x = (P v ps i).coeff 0 by
          conv_lhs => arg 2; rw [eq_C_of_natDegree_eq_zero (ht i)]
          exact eval_C]
    simp only [show (jointOf ps).length ≤ 1 from hc,↓reduceIte,QF.eval,Bool.false_eq_true,
      or_false,accept_iff,← (he 0).2,← (he 0).1]
    exact ⟨fun ⟨x,hx⟩ => .inl (hx.trans ((he x).1.trans (he 0).1.symm)),
      fun heq => ⟨0,heq.elim id id⟩⟩
  · simp only [show ¬(jointOf ps).length ≤ 1 from hc,↓reduceIte]
    by_cases ha : ps.length = 1 ∧ (jointOf ps).length = 2
    · exact ⟨fun _ => .inr (.inr (by simp [ha,QF.eval])),fun _ => shortcut v ps hps ha.1 ha.2⟩
    have hder : derivative H ≠ 0 := by
      intro hz
      have hn' : H.natDegree = 0 := by
        conv_lhs => rw [eq_C_of_derivative_eq_zero hz]
        simp
      omega
    have hmul : read v (mul h (deriv h)) = H * derivative H := by
      rw [read_mul v hp (plain_deriv v hp),read_deriv]
    have ht := root_spec v kernels (mul h (deriv h)) (plain_mul v hp (plain_deriv v hp))
      (hmul.trans_ne (mul_ne_zero hn hder)) ps hps
    rw [hmul] at ht
    change ¬(ps.length = 1 ∧ h.length = 2) at ha
    simp only [ha,↓reduceIte,show jointOf ps = h from rfl,ht,accept_iff]
    rw [or_left_comm]
    obtain ⟨T,hT⟩ := reduced_exists (mul_ne_zero hn hder)
    have he := hermite_decision hn hder hT (P v ps) hd (target ps)
    rw [realizes_iff _ _ _ (moment_eq (mul_ne_zero hn hder) hT (P v ps))] at he
    exact he

def testFamily (ps : Family) : QF :=
  tail false ps (fun b => if b then .flag true else
    tail true ps (fun a => if a then .flag true else afterTails ps))

lemma cell_eq (c : Clause) : cell c = ready c testFamily := by
  unfold cell realize
  apply congrArg (ready c)
  funext ps
  unfold testFamily
  apply congrArg (tail false ps)
  funext b
  cases b
  · dsimp only [Bool.false_eq_true,↓reduceIte]
    apply congrArg (tail true ps)
    funext a
    cases a
    · dsimp only [Bool.false_eq_true,↓reduceIte]
      unfold afterTails jointOf joint
      dsimp only
      split_ifs <;> rfl
    · rfl
  · rfl

theorem cells_of_kernels (h : KernelSpec) : CellSpec := by
  intro c v
  obtain ⟨ps,hps,he,hk⟩ := process_spec v c testFamily
  rw [cell_eq,hk,← show (∃ x, accepts v ps x) ↔ _ from exists_congr he,decision v h ps hps]
  unfold testFamily
  obtain ⟨b,hb,eb⟩ := tail_spec v false ps hps (fun b => if b then .flag true else
    tail true ps (fun a => if a then .flag true else afterTails ps))
  obtain ⟨a,ha,ea⟩ := tail_spec v true ps hps (fun a => if a then .flag true else afterTails ps)
  rw [eb,← hb,← ha]
  cases b <;> cases a <;> simp [ea,QF.eval]

end Row31.Hermite.Sym

namespace Row31.Hermite

theorem decide_formula (h : Sym.KernelSpec) (p : Formula) : truth p ↔ evalBool p = true :=
  evalBool_spec (Sym.cells_of_kernels h) p

end Row31.Hermite
end
end

-- SOURCE row31_phasetests.Fractions
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable (v : ℕ → ℝ)

def Valid (x : Frac) : Prop := x.den.val v ≠ 0
def Regular (p : Poly) : Prop := ∀ x ∈ p, Valid v x

/-- Horner interpretation after a nontrivial normalization. -/
def interp : Poly → ℝ[X]
  | [] => 0
  | a :: p => C (a.val v) + X * interp p

@[simp] lemma valid_scalar (z : ℤ) : Valid v (scalar z) := by simp [Valid]
@[simp] lemma val_scalar (z : ℤ) : (scalar z).val v = z := by simp [Frac.val]

variable {v} {a b : Frac} {p q : Poly}

lemma Valid.add (ha : Valid v a) (hb : Valid v b) : Valid v (fadd a b) := by
  simp only [Valid,fadd,val_times]
  exact mul_ne_zero ha hb

lemma Valid.mul (ha : Valid v a) (hb : Valid v b) : Valid v (fmul a b) := by
  simp only [Valid,fmul,val_times]
  exact mul_ne_zero ha hb

lemma Valid.neg (ha : Valid v a) : Valid v (fneg a) := ha

lemma valid_inv (ha : a.val v ≠ 0) : Valid v (finv a) :=
  fun h => ha (by simp [Frac.val,show a.num.val v = 0 from h])

lemma val_add (ha : Valid v a) (hb : Valid v b) :
    (fadd a b).val v = a.val v + b.val v := by
  simp only [Frac.val,fadd,val_times,val_plus]
  rw [div_add_div _ _ ha hb]
  ring

@[simp] lemma val_neg (v : ℕ → ℝ) (a : Frac) : (fneg a).val v = -a.val v := by
  simp [Frac.val,fneg,val_minus,neg_div]
@[simp] lemma val_mul (v : ℕ → ℝ) (a b : Frac) :
    (fmul a b).val v = a.val v * b.val v := by
  simp [Frac.val,fmul,val_times,div_mul_div_comm]
@[simp] lemma val_inv (v : ℕ → ℝ) (a : Frac) : (finv a).val v = (a.val v)⁻¹ := by
  simp [Frac.val,finv]

lemma Plain.regular (hp : Plain v p) : Regular v p :=
  fun x hx => (hp x hx).trans_ne one_ne_zero

lemma Regular.coeff (hp : Regular v p) (i : ℕ) : Valid v (coeff p i) := by
  unfold Sym.coeff
  by_cases hi : i < p.length
  · rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact hp _ (List.getElem_mem hi)
  · simp [List.getElem?_eq_none (not_lt.mp hi)]

lemma Regular.add (hp : Regular v p) (hq : Regular v q) : Regular v (add p q) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact (hp.coeff i).add (hq.coeff i)

lemma Regular.scale (hp : Regular v p) (ha : Valid v a) : Regular v (scale a p) := by
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  exact ha.mul (hp b hb)

lemma Regular.shift (hp : Regular v p) (n : ℕ) : Regular v (shift p n) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact (List.mem_replicate.mp h).2.symm ▸ valid_scalar v 0
  · exact hp x h

lemma interp_coeff (v : ℕ → ℝ) (p : Poly) (i : ℕ) :
    (interp v p).coeff i = (coeff p i).val v := by
  induction p generalizing i with
  | nil => simp [interp,coeff]
  | cons a p ih =>
    cases i with
    | zero => simp [interp,coeff]
    | succ i => simp [interp,coeff_X_mul,ih,coeff]

lemma Plain.interp_eq (hp : Plain v p) : interp v p = read v p := by
  ext i
  rw [interp_coeff,read_coeff,Frac.val,coeff_den v hp,div_one]

lemma interp_add (hp : Regular v p) (hq : Regular v q) :
    interp v (add p q) = interp v p + interp v q := by
  ext i
  rw [Polynomial.coeff_add,interp_coeff,interp_coeff,interp_coeff]
  by_cases h : i < max p.length q.length
  · rw [add_coeff _ _ _ h,val_add (hp.coeff i) (hq.coeff i)]
  · obtain ⟨h₁,h₂⟩ := max_le_iff.mp (not_lt.mp h)
    have h₃ : (add p q).length ≤ i := by simpa [add] using not_lt.mp h
    simp [coeff,List.getElem?_eq_none h₁,List.getElem?_eq_none h₂,List.getElem?_eq_none h₃]

lemma interp_scale (v : ℕ → ℝ) (a : Frac) (p : Poly) :
    interp v (scale a p) = C (a.val v) * interp v p := by
  induction p with
  | nil => simp [scale,interp]
  | cons b p ih =>
    rw [show scale a (b::p) = fmul a b :: scale a p from rfl,interp,interp,ih,val_mul,map_mul]
    ring

lemma interp_shift (v : ℕ → ℝ) (p : Poly) (n : ℕ) :
    interp v (shift p n) = interp v p * X^n := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    rw [show shift p (n+1) = scalar 0 :: shift p n by simp [shift,List.replicate_succ],
      interp,ih,val_scalar,Int.cast_zero,map_zero,pow_succ]
    ring

lemma interp_high (v : ℕ → ℝ) (p : Poly) {i : ℕ} (hi : p.length ≤ i) :
    (interp v p).coeff i = 0 := by
  simp [interp_coeff,coeff,List.getElem?_eq_none hi]

lemma interp_take {n : ℕ} (h : ∀ i, n ≤ i → (interp v p).coeff i = 0) :
    interp v (p.take n) = interp v p := by
  ext i
  by_cases hi : i < n
  · simp only [interp_coeff,coeff,List.getElem?_take_of_lt hi]
  · rw [h i (not_lt.mp hi)]
    apply interp_high
    simp only [List.length_take]; omega

/-- The highest stored coefficient is one, so the divisor has no padding. -/
structure UnitLead (v : ℕ → ℝ) (q : Poly) : Prop where
  reg : Regular v q
  pos : 0 < q.length
  head : (interp v q).coeff (q.length-1) = 1

lemma UnitLead.natDegree (h : UnitLead v q) :
    (interp v q).natDegree = q.length - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (h.head.trans_ne one_ne_zero)
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => interp_high v q (by omega)

lemma UnitLead.monic (h : UnitLead v q) : (interp v q).Monic := by
  rw [Monic,leadingCoeff,h.natDegree,h.head]

lemma UnitLead.degree (h : UnitLead v q) :
    (interp v q).degree = ↑(q.length - 1) := by
  rw [degree_eq_natDegree h.monic.ne_zero,h.natDegree]

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Division
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {v : ℕ → ℝ} {p q : Poly}

/-- The last slot cancels even when the dividend is padded with zeros. -/
lemma cancel_slot (hp : Regular v p) (hq : UnitLead v q) (hle : q.length ≤ p.length) :
    let a := coeff p (p.length - 1)
    let e := p.length - q.length
    let r := (add p (scale (fneg a) (shift q e))).take (p.length-1)
    Regular v r ∧ r.length ≤ p.length-1 ∧
      interp v r = interp v p - interp v q * (C (a.val v) * X^e) := by
  intro a e r
  let u := add p (scale (fneg a) (shift q e))
  have hq₀ := hq.pos
  have ha : Valid v a := hp.coeff _
  have hb := (hq.reg.shift e).scale ha.neg
  have hu : Regular v u := hp.add hb
  have len : u.length = p.length := by simp only [u,add,List.length_map,List.length_range,
    scale,shift,List.length_append,List.length_replicate,e]; omega
  have hu' : interp v u = interp v p + C (-(a.val v)) * (interp v q * X^e) := by
    unfold u
    rw [interp_add hp hb,interp_scale,val_neg,interp_shift]
  have he : interp v r = interp v u := by
    apply interp_take (p := u)
    intro i hi
    by_cases h : p.length ≤ i
    · exact interp_high v u (len.trans_le h)
    have h₁ : i = p.length - 1 := by omega
    have h₂ : e ≤ i := by unfold e; omega
    have h₃ : i - e = q.length - 1 := by unfold e; omega
    rw [hu',Polynomial.coeff_add,coeff_C_mul,coeff_mul_X_pow']
    simp only [h₂,↓reduceIte,h₃,hq.head,mul_one]
    rw [h₁,interp_coeff,add_neg_cancel]
  refine ⟨fun x hx => hu x (List.mem_of_mem_take hx),List.length_take_le _ _,?_⟩
  rw [he,hu',map_neg]
  ring

structure Division (v : ℕ → ℝ) (p q : Poly) (out : Poly × Poly) : Prop where
  quot : Regular v out.1
  rem : Regular v out.2
  shorter : out.2.length < q.length
  identity : interp v out.2 + interp v q * interp v out.1 = interp v p

lemma short_division (hp : Regular v p) (h : p.length < q.length) :
    Division v p q ([],p) := by
  exact ⟨by simp [Regular],hp,h,by simp [interp]⟩

theorem divAux_spec (hq : UnitLead v q) (n : ℕ) (hp : Regular v p) (hn : p.length ≤ n) :
    Division v p q (divAux q n p) := by
  have hq₀ := hq.pos
  induction n generalizing p with
  | zero =>
    rw [divAux]
    exact short_division hp (by omega)
  | succ n ih =>
    rw [divAux]
    split
    · exact short_division hp (by omega)
    next h =>
      let a := coeff p (p.length-1)
      let e := p.length - q.length
      let r := (add p (scale (fneg a) (shift q e))).take (p.length-1)
      obtain ⟨hr,hl,he⟩ := cancel_slot hp hq (by omega)
      have hh := ih (p := r) hr (hl.trans (by omega))
      have ha : Regular v [a] := by
        intro x hx
        rw [List.mem_singleton.mp hx]
        exact hp.coeff _
      refine ⟨(ha.shift e).add hh.quot,hh.rem,hh.shorter,?_⟩
      change interp v (divAux q n r).2 +
        interp v q * interp v (add (shift [a] e) (divAux q n r).1) = _
      rw [interp_add (ha.shift e) hh.quot,interp_shift,
        show interp v [a] = C (a.val v) by simp [interp]]
      have ht : interp v r = interp v p - interp v q * (C (a.val v) * X^e) := he
      linear_combination hh.identity + ht

theorem divide_spec (hp : Regular v p) (hq : UnitLead v q) : Division v p q (divide p q) :=
  divAux_spec hq _ hp le_rfl

lemma Division.strict {out : Poly × Poly} (h : Division v p q out) (hq : UnitLead v q) :
    (interp v out.2).degree < (interp v q).degree := by
  rw [hq.degree,degree_lt_iff_coeff_zero]
  have hl := h.shorter
  exact fun i hi => interp_high v _ (by omega)

theorem divide_eq (hp : Regular v p) (hq : UnitLead v q) :
    interp v p /ₘ interp v q = interp v (divide p q).1 ∧
    interp v p %ₘ interp v q = interp v (divide p q).2 := by
  have h := divide_spec hp hq
  exact div_modByMonic_unique _ _ hq.monic ⟨h.identity,h.strict hq⟩

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Euclid
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {v : ℕ → ℝ} {p q : Poly} {a : Frac}

lemma zero_eval (ha : Valid v a) (k : Bool → QF) :
    (zero a k).eval v = (k (decide (a.val v = 0))).eval v := by
  rw [zero,branch_eval]
  by_cases hz : a.num.val v = 0
  · simp [Frac.val,hz,signOf]
  · have hn : a.val v ≠ 0 := div_ne_zero hz ha
    have he : signOf (a.num.val v) ≠ 1 := by unfold signOf; split_ifs <;> decide
    simp [hn,beq_eq_false_iff_ne.mpr he]

lemma interp_snoc (p : Poly) (ha : a.val v = 0) :
    interp v (p ++ [a]) = interp v p := by
  induction p <;> simp [interp, *]

lemma trim_rev_valid (hp : Regular v p) (k : Poly → QF) :
    ∃ t, Regular v t ∧ t.length ≤ p.length ∧ interp v t = interp v p.reverse ∧
      (∀ x, t.getLast? = some x → x.val v ≠ 0) ∧ (trimRev p k).eval v = (k t).eval v := by
  induction p with
  | nil => exact ⟨[],hp,le_rfl,rfl,by simp,rfl⟩
  | cons a p ih =>
    have ha := hp a List.mem_cons_self
    have ee : trimRev (a::p) k =
        zero a (fun b => if b then trimRev p k else k (a::p).reverse) := by
      rw [trimRev]
      apply congrArg (zero a)
      funext b
      cases b <;> rfl
    rw [ee,zero_eval ha]
    by_cases hz : a.val v = 0
    · obtain ⟨t,ht,hl,he,hn,hk⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      exact ⟨t,ht,le_trans hl (by simp),by rw [List.reverse_cons,interp_snoc _ hz,he],hn,
        by simpa [hz] using hk⟩
    · exact ⟨(a::p).reverse,fun x hx => hp x (List.mem_reverse.mp hx),by simp,rfl,
        by simp [hz],by simp [hz]⟩

structure Normal (v : ℕ → ℝ) (p t : Poly) : Prop where
  len : t.length ≤ p.length
  lead : t ≠ [] → UnitLead v t
  units : ∃ c d : ℝ[X], c*d = 1 ∧ interp v t = c * interp v p

lemma Normal.reverse {t : Poly} (h : Normal v p t) : ∃ d, interp v p = d * interp v t := by
  obtain ⟨c,d,he,ht⟩ := h.units
  exact ⟨d,by rw [ht,← mul_assoc,mul_comm d,he,one_mul]⟩

lemma Normal.of_ne {t : Poly} (h : Normal v p t) (hn : interp v p ≠ 0) :
    UnitLead v t := by
  apply h.lead
  obtain ⟨d,hd⟩ := h.reverse
  intro he
  exact hn (by simpa [he,interp] using hd)

lemma monic_spec (hp : Regular v p) (k : Poly → QF) :
    ∃ t, Normal v p t ∧ (monic p k).eval v = (k t).eval v := by
  let f := fun t : Poly => match t.getLast? with
    | none => k []
    | some x => k (scale (finv x) t)
  obtain ⟨t,ht,hl,he,hn,hk⟩ := trim_rev_valid
    (p := p.reverse) (v := v) (fun x hx => hp _ (List.mem_reverse.mp hx)) f
  rw [List.length_reverse] at hl
  rw [List.reverse_reverse] at he
  have eq : monic p k = trimRev p.reverse f := by
    unfold monic trim
    apply congrArg (trimRev p.reverse)
    funext x
    dsimp only [f]
    cases x.getLast? <;> rfl
  rw [eq,hk]
  cases hx : t.getLast? with
  | none =>
    have h := List.getLast?_eq_none_iff.mp hx
    refine ⟨[],⟨by simp,by simp,1,1,by simp,by rw [← he,h,one_mul]⟩,by simp [f,hx]⟩
  | some a =>
    have ha := hn a hx
    have hd := valid_inv ha
    have hu : C ((a.val v)⁻¹) * C (a.val v) = (1 : ℝ[X]) := by
      rw [← map_mul,inv_mul_cancel₀ ha,map_one]
    refine ⟨scale (finv a) t,⟨by simpa [scale] using hl,?_,C ((a.val v)⁻¹),C (a.val v),
      hu,by rw [interp_scale,val_inv,he]⟩,by simp [f,hx]⟩
    intro h
    refine ⟨ht.scale hd,List.length_pos_iff.mpr h,?_⟩
    have hlc : coeff t (t.length-1) = a := by
      rw [coeff,← List.getLast?_eq_getElem?,hx]; rfl
    rw [interp_scale,val_inv,coeff_C_mul,
      show (scale (finv a) t).length = t.length from List.length_map _,interp_coeff,hlc,
      inv_mul_cancel₀ ha]

structure Bezout (P Q G : ℝ[X]) : Prop where
  left : G ∣ P
  right : G ∣ Q
  cert : ∃ a b, G = a * P + b * Q

lemma Bezout.step {P Q T R L G : ℝ[X]} (h : Bezout T R G)
    (hc : ∃ c, T = c * Q) (hd : ∃ d, Q = d * T) (hr : R + T * L = P) : Bezout P Q G := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  refine ⟨hr ▸ dvd_add h.right (dvd_mul_of_dvd_left h.left L),
    hd ▸ dvd_mul_of_dvd_right h.left d,?_⟩
  obtain ⟨x,y,hxy⟩ := h.cert
  refine ⟨y,(x-y*L)*c,?_⟩
  rw [hxy,← hr,hc]
  ring

lemma finish_gcd (hp : Regular v p) (hn : interp v p ≠ 0) (hz : interp v q = 0)
    (k : Poly → QF) : ∃ g, UnitLead v g ∧ Bezout (interp v p) (interp v q) (interp v g) ∧
      (monic p k).eval v = (k g).eval v := by
  obtain ⟨g,hg,hk⟩ := monic_spec hp k
  obtain ⟨c,_,_,hc⟩ := hg.units
  obtain ⟨d,hd⟩ := hg.reverse
  exact ⟨g,hg.of_ne hn,⟨⟨d,hd.trans (mul_comm _ _)⟩,by rw [hz]; exact dvd_zero _,
    c,0,by rw [zero_mul,add_zero,hc]⟩,hk⟩

theorem gcd_spec (n : ℕ) (hp : Regular v p) (hn : interp v p ≠ 0) (hq : Regular v q)
    (hl : q.length ≤ n) (k : Poly → QF) :
    ∃ g, UnitLead v g ∧ Bezout (interp v p) (interp v q) (interp v g) ∧
      (gcd n p q k).eval v = (k g).eval v := by
  induction n generalizing p q with
  | zero =>
    have he : q = [] := List.length_eq_zero_iff.mp (by omega)
    rw [gcd]
    exact finish_gcd hp hn (by rw [he,interp]) k
  | succ n ih =>
    let f := fun t : Poly => if t.isEmpty then monic p k else gcd n t (divide p t).2 k
    have eq : gcd (n+1) p q k = monic q f := by
      rw [gcd]
      apply congrArg (monic q)
      funext t
      dsimp only [f]
      split <;> rfl
    obtain ⟨t,ht,hk⟩ := monic_spec hq f
    rw [eq,hk]
    by_cases he : t = []
    · obtain ⟨d,hd⟩ := ht.reverse
      have hz : interp v q = 0 := by simpa [he,interp] using hd
      simpa only [f,he,List.isEmpty_nil,↓reduceIte] using finish_gcd hp hn hz k
    · have hm := ht.lead he
      have hdiv := divide_spec hp hm
      have hlen := ht.len
      have hs := hdiv.shorter
      obtain ⟨g,hg,hb,hkg⟩ := ih hm.reg hm.monic.ne_zero hdiv.rem (by omega)
      obtain ⟨c,_,_,hc⟩ := ht.units
      exact ⟨g,hg,hb.step ⟨c,hc⟩ ht.reverse hdiv.identity,
        by simpa only [f,List.isEmpty_eq_false_iff.mpr he,Bool.false_eq_true,↓reduceIte] using hkg⟩

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Squarefree
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {v : ℕ → ℝ} {p q t : Poly}

lemma Bezout.reduce {P G U T : ℝ[X]} (h : Bezout P (derivative P) G)
    (hn : P ≠ 0) (he : P = G * U) (ht : T.Monic)
    (hu : ∃ c d, c * d = (1 : ℝ[X]) ∧ T = c * U) : Reduced P T := by
  obtain ⟨c,d,hcd,rfl⟩ := hu
  obtain ⟨q,hq⟩ := h.right
  have hg : G ≠ 0 := left_ne_zero_of_mul (he ▸ hn : G * U ≠ 0)
  obtain ⟨a,b,hab⟩ := h.cert
  have hh : a * U + b * q = 1 := by
    apply mul_left_cancel₀ hg
    calc
      _ = a * (G * U) + b * (G * q) := by ring
      _ = _ := by rw [← he,← hq,← hab,mul_one]
  refine ⟨ht,G*d,c*q,?_,?_,a*d,b*d,?_⟩
  · calc
      _ = G * U * (c*d) := by rw [hcd,mul_one,he]
      _ = _ := by ring
  · calc
      _ = G * q * (c*d) := by rw [hcd,mul_one,hq]
      _ = _ := by ring
  · calc
      _ = (a * U + b * q) * (c*d) := by ring
      _ = 1 := by rw [hh,hcd,one_mul]

theorem squarefree_spec (hp : Plain v p) (hn : read v p ≠ 0) (k : Poly → QF) :
    ∃ t, UnitLead v t ∧ Reduced (read v p) (interp v t) ∧
      (squarefree p k).eval v = (k t).eval v := by
  let f := fun u : Poly => gcd (u.length+1) u (deriv u) (fun g => monic (divide u g).1 k)
  obtain ⟨u,ht,he,heval⟩ := trim_spec v p hp f
  have hu := ht.1.regular
  have hdu := (plain_deriv v ht.1).regular
  have hu' := ht.1.interp_eq.trans he
  have hn' : interp v u ≠ 0 := hu'.trans_ne hn
  obtain ⟨g,hg,hb,heg⟩ := gcd_spec (u.length+1) hu hn' hdu
    (by simp [deriv]; omega) (fun g => monic (divide u g).1 k)
  rw [(plain_deriv v ht.1).interp_eq,read_deriv,he,hu'] at hb
  have hdiv := divide_spec hu hg
  have hr : interp v (divide u g).2 = 0 := by
    rw [← (divide_eq hu hg).2,hu']
    exact (modByMonic_eq_zero_iff_dvd hg.monic).mpr hb.left
  have hprod := hdiv.identity
  rw [hr,zero_add,hu'] at hprod
  have hne := right_ne_zero_of_mul (hprod.trans_ne hn)
  obtain ⟨t,ht',het⟩ := monic_spec hdiv.quot k
  have hl := ht'.of_ne hne
  exact ⟨t,hl,hb.reduce hn hprod.symm hl.monic ht'.units,heval.trans (heg.trans het)⟩

lemma fold_sum (xs : List ℕ) (f : ℕ → Frac) (h : ∀ i, Valid v (f i))
    (a : Frac) (ha : Valid v a) :
    Valid v (xs.foldl (fun b i => fadd b (f i)) a) ∧
    (xs.foldl (fun b i => fadd b (f i)) a).val v = a.val v + (xs.map (fun i => (f i).val v)).sum := by
  induction xs generalizing a with
  | nil => simp [ha]
  | cons i xs ih =>
    obtain ⟨hb,he⟩ := ih _ (ha.add (h i))
    exact ⟨hb,by rw [List.foldl_cons,he,val_add ha (h i),add_assoc,List.map_cons,List.sum_cons]⟩

theorem trace_spec (ht : UnitLead v t) (hp : Regular v p) :
    Valid v (trace t p) ∧ (trace t p).val v =
      Algebra.trace ℝ (AdjoinRoot (interp v t)) (AdjoinRoot.mk (interp v t) (interp v p)) := by
  let f := fun k => coeff (divide (shift p k) t).2 k
  have hv (i : ℕ) : Valid v (f i) := (divide_spec (hp.shift i) ht).rem.coeff _
  obtain ⟨hr,he⟩ := fold_sum (List.range (t.length-1)) f hv _ (valid_scalar v 0)
  refine ⟨hr,?_⟩
  unfold trace
  dsimp only [f] at he
  rw [he,val_scalar,Int.cast_zero,zero_add,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,trace_columns ht.monic,← Finset.sum_range (fun k =>
      (interp v p * X^k %ₘ interp v t).coeff k),ht.natDegree]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← interp_shift,(divide_eq (hp.shift i) ht).2,interp_coeff]

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Pivot
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {v : ℕ → ℝ} {A : Mat} {n i j : ℕ}

def diagFirst (n : ℕ) := (List.range n).map (fun i => (i,i))
def allPairs (n : ℕ) := (List.range n).flatMap fun i => (List.range n).map (i,·)
def rest (n i : ℕ) := (List.range n).filter (· != i)
def tableOf (l : List ℕ) (f : ℕ → ℕ → Frac) := l.map fun k => l.map (f k)
def column (A : Mat) (i j k : ℕ) :=
  if i = j then atIJ A k i else fadd (atIJ A k i) (atIJ A k j)
def pivot (A : Mat) (i j : ℕ) :=
  if i = j then column A i j i else fadd (column A i j i) (column A i j j)
def schur (A : Mat) (i j k m : ℕ) :=
  fadd (atIJ A k m) (fneg (fmul (fmul (column A i j k) (column A i j m)) (finv (pivot A i j))))

lemma mem_rest (k : ℕ) : k ∈ rest n i ↔ k < n ∧ k ≠ i := by simp [rest]
lemma len_rest (hi : i < n) : (rest n i).length = n-1 := by
  have he : (rest n i).toFinset = (Finset.range n).erase i := by
    ext k
    simp [mem_rest,and_comm]
  have hd : (rest n i).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hd,he,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hi),Finset.card_range]

def index (l : List ℕ) (k : ℕ) := l[k]?.getD 0
lemma index_mem {l : List ℕ} (h : i < l.length) : index l i ∈ l := by
  simp only [index,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h
lemma index_onto {l : List ℕ} (h : i ∈ l) : ∃ k < l.length, index l k = i := by
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp h
  exact ⟨k,hk,by simp [index,hk,he]⟩

lemma at_table {l : List ℕ} (f : ℕ → ℕ → Frac) (hi : i < l.length) (hj : j < l.length) :
    atIJ (tableOf l f) i j = f (index l i) (index l j) := by
  simp [atIJ,tableOf,coeff,index,hi,hj]

lemma scan (xs ys : List (ℕ × ℕ)) (k : Option (ℕ × ℕ) → QF)
    (hv : ∀ t ∈ xs, Valid v (atIJ A t.1 t.2)) :
    ((∀ t ∈ xs, (atIJ A t.1 t.2).val v = 0) ∧
       (pick A (xs ++ ys) k).eval v = (pick A ys k).eval v) ∨
    ∃ t ∈ xs, (atIJ A t.1 t.2).val v ≠ 0 ∧
       (pick A (xs ++ ys) k).eval v = (k (some t)).eval v := by
  induction xs with
  | nil => exact .inl ⟨by simp,rfl⟩
  | cons t xs ih =>
    obtain ⟨i,j⟩ := t
    rw [List.forall_mem_cons] at hv
    have he : pick A (((i,j)::xs) ++ ys) k =
        zero (atIJ A i j) (fun b => if b then pick A (xs ++ ys) k else k (some (i,j))) := by
      rw [List.cons_append,pick]
      apply congrArg (zero _)
      funext b
      cases b <;> rfl
    rw [he,zero_eval hv.1]
    by_cases h : (atIJ A i j).val v = 0
    · simp only [h,decide_true,↓reduceIte]
      rcases ih hv.2 with ⟨hz,hk⟩|⟨t,ht,hn,hk⟩
      · exact .inl ⟨List.forall_mem_cons.mpr ⟨h,hz⟩,hk⟩
      · exact .inr ⟨t,List.mem_cons_of_mem _ ht,hn,hk⟩
    · exact .inr ⟨(i,j),List.mem_cons_self,h,by simp [h]⟩

def Hit (v : ℕ → ℝ) (A : Mat) (n i j : ℕ) : Prop :=
  i < n ∧ j < n ∧ (atIJ A i j).val v ≠ 0 ∧
    (i ≠ j → ∀ k < n, (atIJ A k k).val v = 0)

theorem pick_spec (k : Option (ℕ × ℕ) → QF) (hv : ∀ i < n, ∀ j < n, Valid v (atIJ A i j)) :
    let e := (pick A (diagFirst n ++ allPairs n) k).eval v
    ((∀ i < n, ∀ j < n, (atIJ A i j).val v = 0) ∧ e = (k none).eval v) ∨
      ∃ i j, Hit v A n i j ∧ e = (k (some (i,j))).eval v := by
  have dm (t : ℕ × ℕ) : t ∈ diagFirst n ↔ t.1 < n ∧ t.1 = t.2 := by
    rcases t with ⟨i,j⟩; simp [diagFirst]; grind
  have am (t : ℕ × ℕ) : t ∈ allPairs n ↔ t.1 < n ∧ t.2 < n := by
    rcases t with ⟨i,j⟩; simp [allPairs]
  rcases scan (diagFirst n) (allPairs n) k
    (fun t ht => hv _ ((dm t).mp ht).1 _ (((dm t).mp ht).2 ▸ ((dm t).mp ht).1)) with
      ⟨hd,he⟩|⟨⟨i,j⟩,ht,hz,he⟩
  · rcases scan (allPairs n) [] k
      (fun t ht => hv _ ((am t).mp ht).1 _ ((am t).mp ht).2) with ⟨ha,hk⟩|⟨⟨i,j⟩,ht,hn,hk⟩
    · rw [List.append_nil] at hk
      exact .inl ⟨fun i hi j hj => ha (i,j) ((am _).mpr ⟨hi,hj⟩),he.trans hk⟩
    · rw [List.append_nil] at hk
      obtain ⟨hi,hj⟩ := (am _).mp ht
      exact .inr ⟨i,j,⟨hi,hj,hn,fun _ l hl => hd (l,l) ((dm _).mpr ⟨hl,rfl⟩)⟩,he.trans hk⟩
  · obtain ⟨hi,hij⟩ := (dm _).mp ht
    change i = j at hij
    subst j
    exact .inr ⟨i,i,⟨hi,hi,hz,fun h => (h rfl).elim⟩,he⟩

def nextPivot (A : Mat) (n : ℕ) (k : ℤ → QF) : Option (ℕ × ℕ) → QF
  | none => k 0
  | some (i,j) => fsign (pivot A i j) fun s =>
    if s = 0 then k 0 else inertia n (tableOf (rest A.length i) (schur A i j)) (fun r => k (s+r))

lemma inertia_step (A : Mat) (n : ℕ) (k : ℤ → QF) :
    inertia (n+1) A k =
    pick A (diagFirst A.length ++ allPairs A.length) (nextPivot A n k) := by
  rw [inertia]
  apply congrArg (pick A (diagFirst A.length ++ allPairs A.length))
  funext t
  rcases t with _|⟨i,j⟩
  · rfl
  · rw [nextPivot]
    change fsign (pivot A i j) (fun s => ((if s = 0 then (pure 0 : Branch ℤ) else
      (do return s + (← inertia n (tableOf (rest A.length i) (schur A i j))))) k)) = _
    apply congrArg (fsign (pivot A i j))
    funext s
    by_cases hs : s = 0 <;> simp only [hs,↓reduceIte] <;> rfl

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Schur
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {M : Type} [AddCommGroup M] [Module ℝ M]
variable {v : ℕ → ℝ} {A : Mat} {n i j : ℕ} {x : ℕ → M} {B : LinearMap.BilinForm ℝ M}

/-- A family in a fixed ambient space. Independence is needed only at the end. -/
structure Gram (v : ℕ → ℝ) (A : Mat) (B : LinearMap.BilinForm ℝ M)
    (x : ℕ → M) (n : ℕ) : Prop where
  len : A.length = n
  valid : ∀ i < n, ∀ j < n, Valid v (atIJ A i j)
  entry : ∀ i < n, ∀ j < n, (atIJ A i j).val v = B (x i) (x j)

def axis (x : ℕ → M) (i j : ℕ) := if i = j then x i else x i + x j
def removeAlong (B : LinearMap.BilinForm ℝ M) (w z : M) := z - (B z w / B w w) • w

lemma col_spec (h : Gram v A B x n) (hi : i < n) (hj : j < n) {k : ℕ} (hk : k < n) :
    Valid v (column A i j k) ∧ (column A i j k).val v = B (x k) (axis x i j) := by
  unfold column axis
  split
  · exact ⟨h.valid _ hk _ hi,h.entry _ hk _ hi⟩
  · exact ⟨(h.valid _ hk _ hi).add (h.valid _ hk _ hj),by
      rw [val_add (h.valid _ hk _ hi) (h.valid _ hk _ hj),h.entry _ hk _ hi,
        h.entry _ hk _ hj,map_add]⟩

lemma pivot_spec (hs : ∀ a b, B a b = B b a) (h : Gram v A B x n) (hit : Hit v A n i j) :
    Valid v (pivot A i j) ∧ (pivot A i j).val v = B (axis x i j) (axis x i j) ∧
      B (axis x i j) (axis x i j) ≠ 0 := by
  obtain ⟨hi,hj,hn,hd⟩ := hit
  rw [h.entry _ hi _ hj] at hn
  obtain ⟨vi,ei⟩ := col_spec h hi hj hi
  obtain ⟨vj,ej⟩ := col_spec h hi hj hj
  by_cases he : i = j
  · subst j
    simpa [pivot,axis,column] using And.intro (h.valid _ hi _ hi)
      (And.intro (h.entry _ hi _ hi) hn)
  · have h₁ := hd he i hi
    have h₂ := hd he j hj
    rw [h.entry _ hi _ hi] at h₁
    rw [h.entry _ hj _ hj] at h₂
    simp only [pivot,he,↓reduceIte]
    refine ⟨vi.add vj,?_,?_⟩
    · rw [val_add vi vj,ei,ej]
      simp [axis,he,map_add]
      ring
    · simp only [axis,he,↓reduceIte,map_add,LinearMap.add_apply,h₁,h₂,hs (x j) (x i)]
      simpa [add_assoc] using off_diagonal hn

variable {w : M}

lemma remove_ortho (hs : ∀ a b, B a b = B b a) (hw : B w w ≠ 0) (z : M) :
    B w (removeAlong B w z) = 0 := by
  rw [removeAlong,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hw,hs,sub_self]

lemma remove_pair (hs : ∀ a b, B a b = B b a) (hw : B w w ≠ 0) (z t : M) :
    B (removeAlong B w z) (removeAlong B w t) = B z t - B z w * B t w / B w w := by
  conv_lhs => arg 1; unfold removeAlong
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,remove_ortho hs hw,smul_zero,
    sub_zero,removeAlong,map_sub,map_smul,smul_eq_mul]
  ring

lemma schur_spec (hs : ∀ a b, B a b = B b a) (h : Gram v A B x n) (hit : Hit v A n i j)
    {k m : ℕ} (hk : k < n) (hm : m < n) :
    let w := axis x i j
    Valid v (schur A i j k m) ∧ (schur A i j k m).val v =
      B (removeAlong B w (x k)) (removeAlong B w (x m)) := by
  obtain ⟨_,he,hn⟩ := pivot_spec hs h hit
  obtain ⟨vk,ek⟩ := col_spec h hit.1 hit.2.1 hk
  obtain ⟨vm,em⟩ := col_spec h hit.1 hit.2.1 hm
  have vr := ((vk.mul vm).mul (valid_inv (he.trans_ne hn))).neg
  have va := h.valid _ hk _ hm
  refine ⟨va.add vr,?_⟩
  rw [schur,val_add va vr,h.entry _ hk _ hm,val_neg,val_mul,val_mul,val_inv,ek,em,he,
    remove_pair hs hn,div_eq_mul_inv,sub_eq_add_neg]

def nextFamily (B : LinearMap.BilinForm ℝ M) (x : ℕ → M) (n i j k : ℕ) :=
  removeAlong B (axis x i j) (x (index (rest n i) k))

lemma gram_step (hs : ∀ a b, B a b = B b a) (h : Gram v A B x (n+1))
    (hit : Hit v A (n+1) i j) :
    Gram v (tableOf (rest (n+1) i) (schur A i j)) B (nextFamily B x (n+1) i j) n := by
  have hl : (rest (n+1) i).length = n := len_rest hit.1
  have aux {k m : ℕ} (hk : k < n) (hm : m < n) := schur_spec hs h hit
    ((mem_rest _).mp (index_mem (l := rest (n+1) i) (hl.symm ▸ hk))).1
    ((mem_rest _).mp (index_mem (l := rest (n+1) i) (hl.symm ▸ hm))).1
  refine ⟨by simp [tableOf,hl],?_,?_⟩
  · intro k hk m hm
    rw [at_table _ (hl.symm ▸ hk) (hl.symm ▸ hm)]
    exact (aux hk hm).1
  · intro k hk m hm
    rw [at_table _ (hl.symm ▸ hk) (hl.symm ▸ hm)]
    exact (aux hk hm).2

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Inertia
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial

variable {M : Type} [AddCommGroup M] [Module ℝ M]
variable {v : ℕ → ℝ} {A : Mat} {n i j : ℕ} {x : ℕ → M} {B : LinearMap.BilinForm ℝ M}

/-- Testing membership in arbitrary submodules simultaneously preserves span
and lets the induction stay in the orthogonal complement of each old pivot. -/
def SameSpan (x : ℕ → M) (y : Fin n → M) : Prop :=
  ∀ S : Submodule ℝ M, (∀ k < n, x k ∈ S) ↔ ∀ k, y k ∈ S

def prepend (w : M) (y : Fin n → M) : Fin (n+1) → M := Fin.cases w y

lemma prepend_span {y : Fin n → M} (hi : i < n+1) (hj : j < n+1)
    (hy : SameSpan (nextFamily B x (n+1) i j) y) :
    SameSpan x (prepend (axis x i j) y) := by
  intro S
  have hl : (rest (n+1) i).length = n := len_rest hi
  constructor
  · intro h
    have hw : axis x i j ∈ S := by
      unfold axis
      split
      · exact h _ hi
      · exact S.add_mem (h _ hi) (h _ hj)
    intro k
    cases k using Fin.cases with
    | zero => exact hw
    | succ k =>
      apply (hy S).mp _ k
      intro l hln
      have hm := index_mem (l := rest (n+1) i) (i := l) (by omega)
      exact S.sub_mem (h _ ((mem_rest _).mp hm).1) (S.smul_mem _ hw)
  · intro h
    have hw : axis x i j ∈ S := h 0
    have hn := (hy S).mpr fun k => h k.succ
    have back (l : ℕ) (hl' : l < n+1) (hne : l ≠ i) : x l ∈ S := by
      obtain ⟨k,hk,he⟩ := index_onto ((mem_rest (n := n+1) (i := i) l).mpr ⟨hl',hne⟩)
      have hm := hn k (by omega)
      rw [nextFamily,he,removeAlong] at hm
      exact (S.sub_mem_iff_left (S.smul_mem _ hw)).mp hm
    intro k hk
    by_cases he : k = i
    · subst k
      unfold axis at hw
      split at hw
      · exact hw
      next hne => exact (S.add_mem_iff_left (back j hj (Ne.symm hne))).mp hw
    · exact back k hk he

def Orthogonal (B : LinearMap.BilinForm ℝ M) (y : Fin n → M) : Prop :=
  ∀ a b, a ≠ b → B (y a) (y b) = 0

lemma prepend_ortho {y : Fin n → M} (hs : ∀ a b, B a b = B b a)
    (hw : B (axis x i j) (axis x i j) ≠ 0) (hy : SameSpan (nextFamily B x (n+1) i j) y)
    (ho : Orthogonal B y) : Orthogonal B (prepend (axis x i j) y) := by
  have hperp : ∀ a, B (axis x i j) (y a) = 0 :=
    (hy (LinearMap.ker (B (axis x i j)))).mp fun _ _ => remove_ortho hs hw _
  intro a b hab
  cases a using Fin.cases <;> cases b using Fin.cases
  · exact (hab rfl).elim
  · exact hperp _
  · rw [hs]; exact hperp _
  · exact ho _ _ fun he => hab (congrArg Fin.succ he)

def signs (B : LinearMap.BilinForm ℝ M) (y : Fin n → M) : ℤ :=
  ∑ i, node (signOf (B (y i) (y i)))

lemma signs_cons (B : LinearMap.BilinForm ℝ M) (w : M) (y : Fin n → M) :
    signs B (prepend w y) = node (signOf (B w w)) + signs B y := by
  rw [signs,Fin.sum_univ_succ]
  rfl

lemma zero_case (hz : ∀ i < n, ∀ j < n, B (x i) (x j) = 0) :
    ∃ y : Fin n → M, SameSpan x y ∧ Orthogonal B y ∧ signs B y = 0 := by
  refine ⟨fun i => x i,fun _ => ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩,
    fun i j _ => hz _ i.isLt _ j.isLt,Finset.sum_eq_zero fun i _ => ?_⟩
  rw [hz _ i.isLt _ i.isLt]
  norm_num [node,signOf]

theorem inertia_spec (hs : ∀ a b, B a b = B b a) (h : Gram v A B x n) (k : ℤ → QF) :
    ∃ y : Fin n → M, SameSpan x y ∧ Orthogonal B y ∧
      (inertia n A k).eval v = (k (signs B y)).eval v := by
  induction n generalizing A x k with
  | zero =>
    obtain ⟨y,hy,ho,he⟩ := zero_case (B := B) (x := x) (n := 0) (by simp)
    exact ⟨y,hy,ho,by rw [he]; rfl⟩
  | succ n ih =>
    rw [inertia_step,h.len]
    rcases pick_spec (nextPivot A n k) h.valid with ⟨ha,he⟩|⟨i,j,hit,he⟩
    · have hz (a : ℕ) (ha' : a < n+1) (b : ℕ) (hb : b < n+1) : B (x a) (x b) = 0 :=
        (h.entry a ha' b hb).symm.trans (ha _ ha' _ hb)
      obtain ⟨y,hy,ho,hyz⟩ := zero_case hz
      exact ⟨y,hy,ho,by rw [hyz]; exact he⟩
    · obtain ⟨hv,ha,hn⟩ := pivot_spec hs h hit
      let s := node (signOf (B (axis x i j) (axis x i j)))
      have sn : s ≠ 0 := by
        rcases lt_or_gt_of_ne hn with ht|ht
        · norm_num [s,node,signOf,ht]
        · norm_num [s,node,signOf,ht.not_gt,ht.ne']
      obtain ⟨y,hy,ho,hk⟩ := ih (gram_step hs h hit) (fun r => k (s+r))
      refine ⟨prepend (axis x i j) y,prepend_span hit.1 hit.2.1 hy,prepend_ortho hs hn hy ho,?_⟩
      rw [he,nextPivot,fsign_eval v _ hv,ha,signs_cons]
      simp only [show node (signOf (B (axis x i j) (axis x i j))) = s from rfl,
        sn,↓reduceIte,h.len]
      exact hk

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Kernel
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial
open Module

variable {M : Type} [AddCommGroup M] [Module ℝ M] {n : ℕ}

theorem signs_eq (Q : QuadraticForm ℝ M) (x : ℕ → M) (b : Basis (Fin n) ℝ M)
    (hb : ∀ i, b i = x i) (y : Fin n → M) (hy : SameSpan x y)
    (ho : Orthogonal (QuadraticMap.associated Q) y) :
    signs (QuadraticMap.associated Q) y = (sigPos Q : ℤ) - (sigNeg Q : ℤ) := by
  have span : ⊤ ≤ Submodule.span ℝ (Set.range y) := by
    rw [← b.span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [hb]
    exact (hy _).mpr (fun j => Submodule.subset_span (Set.mem_range_self j)) _ i.isLt
  let c := basisOfTopLeSpanOfCardEqFinrank y span (finrank_eq_card_basis b).symm
  have hc : ⇑c = y := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  have hc' : (QuadraticMap.associated Q).IsOrthoᵢ c := by
    rw [hc]
    exact fun i j hij => ho i j hij
  have e : QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ (fun i => Q (c i))) := by
    rw [← QuadraticMap.basisRepr_eq_of_iIsOrtho Q c hc']
    exact ⟨Q.isometryEquivBasisRepr c⟩
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares e,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares e,Split.weight_signs,hc]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show QuadraticMap.associated Q (y i) (y i) = Q (y i) from
      QuadraticMap.associated_eq_self_apply ℝ Q (y i)]

lemma associated_trace (T g : ℝ[X]) (u w : AdjoinRoot T) :
    QuadraticMap.associated (Split.quadratic T g) u w = tracePair T g u w := by
  let B := (Algebra.traceForm ℝ (AdjoinRoot T)).comp
    (LinearMap.mulLeft ℝ (AdjoinRoot.mk T g)) LinearMap.id
  exact (QuadraticMap.associated_toQuadraticMap ℝ B u w).trans (by
    change (⅟ (2 : ℝ)) • (tracePair T g u w + tracePair T g w u) = _
    rw [trace_symmetric _ _ w u,← two_smul ℝ,invOf_smul_smul])

variable {v : ℕ → ℝ} {g t : Poly}

lemma trace_entry (ht : UnitLead v t) (hg : Regular v g) (i j : ℕ) :
    (trace t (shift g (i+j))).val v = QuadraticMap.associated
      (Split.quadratic (interp v t) (interp v g))
      (AdjoinRoot.root (interp v t) ^ i) (AdjoinRoot.root (interp v t) ^ j) := by
  rw [(trace_spec ht (hg.shift _)).2,interp_shift,associated_trace,tracePair,
    map_mul,map_pow,AdjoinRoot.mk_X,pow_add,mul_assoc]

def traceMatrix (t g : Poly) (n : ℕ) :=
  tableOf (List.range n) fun i j => trace t (shift g (i+j))

lemma trace_gram (ht : UnitLead v t) (hg : Regular v g) (n : ℕ) :
    Gram v (traceMatrix t g n) (QuadraticMap.associated (Split.quadratic (interp v t) (interp v g)))
      (fun i => AdjoinRoot.root (interp v t) ^ i) n := by
  have entry {i j : ℕ} (hi : i < n) (hj : j < n) :
      atIJ (traceMatrix t g n) i j = trace t (shift g (i+j)) := by
    unfold traceMatrix
    rw [at_table _ (by simpa) (by simpa)]
    simp [index,hi,hj]
  refine ⟨by simp [traceMatrix,tableOf],?_,?_⟩
  · intro i hi j hj
    rw [entry hi hj]
    exact (trace_spec ht (hg.shift _)).1
  · intro i hi j hj
    rw [entry hi hj,trace_entry ht hg]

theorem signature_spec (ht : UnitLead v t) (hg : Regular v g) (k : ℤ → QF) :
    (signature t g k).eval v =
      (k ((sigPos (Split.quadratic (interp v t) (interp v g)) : ℤ) -
        (sigNeg (Split.quadratic (interp v t) (interp v g)) : ℤ))).eval v := by
  let T := interp v t
  let Q := Split.quadratic T (interp v g)
  have hm : T.Monic := ht.monic
  have hs (u w : AdjoinRoot T) : QuadraticMap.associated Q u w = QuadraticMap.associated Q w u := by
    rw [show Q = Split.quadratic T (interp v g) from rfl,associated_trace,associated_trace,trace_symmetric]
  obtain ⟨y,hy,ho,hk⟩ := inertia_spec hs (trace_gram ht hg T.natDegree) k
  have he := signs_eq Q _ (AdjoinRoot.powerBasisAux' hm)
    (fun i => (AdjoinRoot.powerBasis' hm).basis_eq_pow i) y hy ho
  rw [he] at hk
  change (inertia (List.range (t.length-1)).length (traceMatrix t g (t.length-1)) k).eval v = _
  rw [List.length_range,← ht.natDegree]
  exact hk

theorem kernels_proved : KernelSpec := by
  intro v p hp hn k
  obtain ⟨t,ht,hr,he⟩ := squarefree_spec hp hn k
  refine ⟨t,interp v t,hr,he,fun g hg l => ?_⟩
  rw [signature_spec ht hg.regular,hg.interp_eq]

end Row31.Hermite.Sym
end
end

-- SOURCE row31_phasetests.Torus
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

noncomputable section
namespace Row31.Phase.Encode
open Row31.Hermite
open scoped ComplexConjugate

variable (v : ℕ → ℝ)

def decode (a : Z) : ℂ := ⟨a.1.val v,a.2.val v⟩

lemma real_val (x : Term) : decode v (real x) = ((x.val v : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [decode,real,Term.val]
lemma one_val : decode v one = 1 := by simp [one,real_val,Term.val]
lemma bar_val (a : Z) : decode v (bar a) = conj (decode v a) := by
  apply Complex.ext <;> simp [decode,bar,val_minus]
lemma add_val (a b : Z) : decode v (add a b) = decode v a + decode v b := by
  apply Complex.ext <;> simp [decode,add,val_plus]
lemma mul_val (a b : Z) : decode v (mul a b) = decode v a * decode v b := by
  apply Complex.ext <;> simp [decode,mul,sub,val_plus,val_times,val_minus,sub_eq_add_neg]
lemma power_val (a : Z) (n : ℕ) : decode v (power a n) = decode v a ^ n := by
  induction n with
  | zero => exact (one_val v).trans (pow_zero _).symm
  | succ n ih =>
    change decode v (mul a (power a n)) = _
    rw [mul_val,ih,pow_succ']
lemma zpower_val (a : Z) (ha : ‖decode v a‖ = 1) (e : ℤ) :
    decode v (zpower a e) = decode v a ^ e := by
  rw [zpower,power_val]
  cases e with
  | ofNat n => simp [not_lt.mpr (Int.natCast_nonneg n)]
  | negSucc n => simp [bar_val,← Complex.inv_eq_conj ha,zpow_negSucc]

lemma product_val (xs : List Z) :
    decode v (product xs) = (xs.map (decode v)).prod := by
  induction xs with
  | nil => simpa [product] using one_val v
  | cons a xs ih => rw [show product (a::xs) = mul a (product xs) from rfl,mul_val,ih]; rfl

lemma eq_spec (a b : Term) : evalFormula v (eq a b) ↔ a.val v = b.val v := by
  simp [eq,evalFormula,sub,val_plus,val_minus,← sub_eq_add_neg,sub_eq_zero]
lemma equal_spec (a b : Z) : evalFormula v (equal a b) ↔ decode v a = decode v b := by
  rw [equal,both,evalFormula,eq_spec,eq_spec]
  exact ⟨fun h => Complex.ext h.1 h.2,fun h => ⟨congrArg Complex.re h,congrArg Complex.im h⟩⟩
lemma norm_val (a : Z) : (norm2 a).val v = ‖decode v a‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [norm2,val_plus,val_times,decode]
lemma unit_spec (a : Z) : evalFormula v (eq (norm2 a) (.lit 1)) ↔ ‖decode v a‖ = 1 := by
  rw [eq_spec,norm_val,Term.val,Int.cast_one]
  constructor
  · intro h; nlinarith [norm_nonneg (decode v a)]
  · intro h; rw [h,one_pow]
lemma implies_spec (p q : Formula) : evalFormula v (implies p q) ↔
    (evalFormula v p → evalFormula v q) := by simp [implies,evalFormula]
lemma all_spec {α : Type} (l : List α) (f : α → Formula) :
    evalFormula v (allOf l f) ↔ ∀ i ∈ l, evalFormula v (f i) := by
  induction l with
  | nil => simp [allOf,ok,evalFormula,Term.val]
  | cons a l ih =>
    change evalFormula v (.conj (f a) (allOf l f)) ↔ _
    rw [evalFormula,ih,List.forall_mem_cons]
lemma some_spec {α : Type} (l : List α) (f : α → Formula) :
    evalFormula v (someOf l f) ↔ ∃ i ∈ l, evalFormula v (f i) := by
  induction l with
  | nil => simp [someOf,fail,evalFormula,Term.val]
  | cons a l ih =>
    change evalFormula v (either (f a) (someOf l f)) ↔ _
    simp only [either,evalFormula,ih,List.mem_cons]
    grind

theorem vectors_spec (B n : ℕ) (xs : List ℤ) :
    xs ∈ vectors B n ↔ xs.length = n ∧ ∀ x ∈ xs, |x| ≤ (B : ℤ) := by
  induction n generalizing xs with
  | zero => simp [vectors]; grind
  | succ n ih =>
    cases xs with
    | nil => simp [vectors]
    | cons x xs =>
      simp only [vectors,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.forall_mem_cons,abs_le,Int.ofNat_eq_natCast]
      constructor
      · rintro ⟨j,hj,_,he,hx,rfl⟩
        obtain ⟨hl,hb⟩ := (ih _).mp he
        exact ⟨hl,by omega,fun a ha => abs_le.mp (hb a ha)⟩
      · rintro ⟨hl,hx,hb⟩
        exact ⟨(x+B).toNat,by omega,xs,(ih _).mpr ⟨hl,fun a ha => abs_le.mpr (hb a ha)⟩,
          by omega,rfl⟩

lemma box_vectors (B n : ℕ) (xs : List ℤ) :
    xs ∈ vectors B n ↔ ∃ e : Fin n → ℤ, Walk.box e B ∧ xs = List.ofFn e := by
  rw [vectors_spec]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨xs.get,fun i => h _ (List.get_mem xs i),(List.ofFn_get _).symm⟩
  · rintro ⟨e,he,rfl⟩
    refine ⟨List.length_ofFn,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact he i

lemma mono_val (p : Pattern) (z : ℕ → Z)
    (hz : ∀ i : Fin p.length, ‖decode v (z i)‖ = 1) (e : Fin p.length → ℤ) :
    decode v (mono p z (List.ofFn e)) = Walk.mono (fun i => decode v (z i)) e := by
  rw [mono,product_val,List.map_map,idx,← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range,Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply,zpower_val v _ (hz i),List.getElem?_ofFn,i.isLt,↓reduceDIte,
    Option.getD_some]

/-- The finite list of exponent implications in the actual compiler reflects
the entire unsaturated relation condition, including negative exponents. -/
theorem torus_spec (d : Datum) (p : Pattern) (off : ℕ)
    (z : Fin p.length → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (he : ∀ i : Fin p.length, decode v (if (i : ℕ) ∈ dom p then
      mul (base d.1.1.length off i) (real (.var (off+1))) else one) = z i) :
    evalFormula v (torus d p off) ↔ Admissible z (radius d p.length) (fun i => decode v (w i)) := by
  let a (i : ℕ) := if i ∈ dom p then
    mul (base d.1.1.length off i) (real (.var (off+1))) else one
  have hu (i : Fin p.length) : ‖decode v (a i)‖ = 1 := (congrArg norm (he i)).trans (hz i)
  have hu' : (fun i : Fin p.length => decode v (a i)) = z := funext he
  have hu₀ : evalFormula v (allOf (idx p) fun i => eq (norm2 (w i)) (.lit 1)) ↔
      ∀ i : Fin p.length, ‖decode v (w i)‖ = 1 := by
    simp only [idx,all_spec,List.mem_range,unit_spec]
    exact ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  unfold torus
  rw [both,evalFormula,hu₀,all_spec,Admissible]
  refine and_congr_right fun hw => ?_
  constructor
  · intro h e hb
    have h' := h (List.ofFn e) ((box_vectors _ _ _).mpr ⟨e,hb,rfl⟩)
    rw [implies_spec,equal_spec,equal_spec,one_val,mono_val v p a hu,hu',mono_val v p w hw] at h'
    exact h'
  · intro h xs hxs
    obtain ⟨e,hb,rfl⟩ := (box_vectors _ _ _).mp hxs
    rw [implies_spec,equal_spec,equal_spec,one_val,mono_val v p a hu,hu',mono_val v p w hw]
    exact h e hb

end Row31.Phase.Encode
end
end

-- SOURCE row31_phasetests.Scope
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1400000

noncomputable section
namespace Row31.Phase.Encode
open Row31.Hermite
open Polynomial
open SkolemPositivity.Arithmetic.Roth.Positivity

def slots (p : Pattern) : ℕ := (p.map (fun a => a.1 + 1)).sum

lemma slots_ge (p : Pattern) : p.length ≤ slots p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.length_cons,slots,List.map_cons,List.sum_cons] at *
    omega

theorem shapes_spec (n k : ℕ) (p : Pattern) :
    p ∈ shapes n k ↔ p.length ≤ n ∧ slots p ≤ k := by
  induction n generalizing p k with
  | zero =>
    cases p <;> simp [shapes,slots]
  | succ n ih =>
    cases p with
    | nil => simp [shapes,slots]
    | cons a p =>
      obtain ⟨j,b⟩ := a
      have hb : b = true ∨ b = false ∨ b ∈ ([] : List Bool) := by cases b <;> simp
      simp only [shapes,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,
        List.mem_range,List.mem_map,List.cons.injEq,Prod.mk.injEq,List.length_cons,
        Nat.succ_le_succ_iff]
      have he : slots ((j,b)::p) = (j+1)+slots p := by simp [slots]
      rw [he]
      constructor
      · rintro ⟨i,hi,c,_,t,ht,⟨rfl,rfl⟩,rfl⟩
        obtain ⟨hn,hk⟩ := (ih _ _).mp ht
        exact ⟨hn,by omega⟩
      · rintro ⟨hn,hk⟩
        exact ⟨j,by omega,b,hb,p,(ih _ _).mpr ⟨hn,by omega⟩,⟨rfl,rfl⟩,rfl⟩

/-- An n-fold existential binder frees exactly its n leading real slots.
All remaining slots keep the enclosing environment, with the indicated shift. -/
theorem bind_spec (n : ℕ) (v : ℕ → ℝ) (p : Formula) :
    evalFormula v (bind n p) ↔ ∃ u : ℕ → ℝ, (∀ i, u (n+i) = v i) ∧ evalFormula u p := by
  induction n generalizing v with
  | zero =>
    constructor
    · intro h; exact ⟨v,by simp,h⟩
    · rintro ⟨u,hu,h⟩
      have : u = v := funext fun i => by simpa using hu i
      exact this ▸ h
  | succ n ih =>
    change evalFormula v (.ex (bind n p)) ↔ _
    rw [evalFormula]
    simp only [ih]
    constructor
    · rintro ⟨x,u,hu,h⟩
      refine ⟨u,fun i => ?_,h⟩
      rw [show n.succ+i = n+(i+1) by omega,hu]
    · rintro ⟨u,hu,h⟩
      refine ⟨u n,u,?_,h⟩
      intro i
      cases i with
      | zero => rfl
      | succ i => exact (show u (n+i.succ) = u (n.succ+i) by congr 1; omega).trans (hu i)

theorem universal_spec (n : ℕ) (v : ℕ → ℝ) (p : Formula) :
    evalFormula v (universal n p) ↔ ∀ u : ℕ → ℝ, (∀ i, u (n+i) = v i) → evalFormula u p := by
  simp [universal,evalFormula,bind_spec]

def Shape (k : ℕ) (p : Pattern) := slots p ≤ k ∧ dom p ≠ []

def Holds (d : Datum) (n : ℕ) (p : Pattern) : Prop :=
  ∃ u : ℕ → ℝ, (∀ i, u (width d.1.1.length p+i) = 0) ∧
    evalFormula u (presentation d p) ∧ evalFormula u (question d p n)

theorem sentence_iff (d : Datum) (n : ℕ) :
    truth (sentence d n) ↔ ∃ p, Shape d.1.1.length p ∧ Holds d n p := by
  rw [truth,sentence,some_spec]
  refine exists_congr fun p => ?_
  rw [shapes_spec]
  by_cases hd : dom p = []
  · simp [hd,Shape,fail,evalFormula,Term.val]
  · simp only [show (dom p).isEmpty = false from
        List.isEmpty_eq_false_iff.mpr hd,Bool.false_eq_true,↓reduceIte,
        bind_spec,both,evalFormula,Shape,Holds]
    have hm := slots_ge p
    exact ⟨fun h => ⟨⟨h.1.2,hd⟩,h.2⟩,fun h => ⟨⟨hm.trans h.1.1,h.1.1⟩,h.2⟩⟩

variable {s : ℕ}

def profile (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Pattern :=
  List.ofFn (fun i => ((Q i).natDegree,decide (i ∈ dominantIndices β)))

lemma profile_dom (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (i : Fin s) :
    (i : ℕ) ∈ dom (profile β Q) ↔ i ∈ dominantIndices β := by
  simp [dom,idx,profile,List.getElem?_ofFn,i.isLt]

lemma sample_shape {d : Datum} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (h : Sample d β Q) :
    Shape d.1.1.length (profile β Q) := by
  constructor
  · simpa [slots,profile,List.map_ofFn,List.sum_ofFn,Function.comp_def] using h.2.2.2.2.1
  · have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp h.1
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => ‖β i‖₊)
    have hz : i ∈ dominantIndices β := Finset.mem_filter.mpr ⟨hi,congrArg (fun x : NNReal => (x : ℝ)) he.symm⟩
    exact List.ne_nil_of_mem ((profile_dom β Q i).mpr hz)

/-- A per-pattern correctness goal. This eliminates variable-width de Bruijn
blocks and the enumeration proof from the remaining representation problem. -/
def condition (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ → Prop
  | 0 => ¬ FixedTop β Q
  | 1 => ∃ b, Ref β Q b ∧ NegativeLead d β Q b
  | 2 => ∃ b, Ref β Q b ∧ ∃ y, Lower d β Q b y
  | 3 => dominantCount β Q = 6 ∧ ∃ A B C E, Balanced β Q A B C E ∧ danger A B E
  | n+4 => ∃ b, Ref β Q b ∧ Lower d β Q b n

def PatternSpec : Prop :=
  ∀ d, CheckP5.guard d → ∀ n p, Shape d.1.1.length p →
    (Holds d n p ↔ ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      Sample d β Q ∧ p = profile β Q ∧ condition d β Q n)

theorem reflection_of_patterns (h : PatternSpec) : Reflection := by
  intro d hg n
  rw [sentence_iff]
  have he : query d n ↔ bindSample d (fun _ β Q => condition d β Q n) := by
    match n with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  rw [he]
  constructor
  · rintro ⟨p,hp,hq⟩
    obtain ⟨t,β,Q,hs,_,hc⟩ := (h d hg n p hp).mp hq
    exact ⟨t,β,Q,hs,hc⟩
  · rintro ⟨t,β,Q,hs,hc⟩
    exact ⟨_,sample_shape hs,(h d hg n _ (sample_shape hs)).mpr ⟨t,β,Q,hs,rfl,hc⟩⟩

end Row31.Phase.Encode
end
end

-- SOURCE row31_phasetests.Slots
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Phase.Encode
open Polynomial
open Row31.Hermite
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped ComplexConjugate

variable {s k off : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v u : ℕ → ℝ} {p : Pattern}

lemma both_spec (v : ℕ → ℝ) (a b : Formula) :
    evalFormula v (both a b) ↔ evalFormula v a ∧ evalFormula v b := Iff.rfl
lemma either_spec (v : ℕ → ℝ) (a b : Formula) :
    evalFormula v (either a b) ↔ evalFormula v a ∨ evalFormula v b := by
  simp [either,evalFormula]; tauto
lemma lt_spec (v : ℕ → ℝ) (a b : Term) :
    evalFormula v (lt a b) ↔ a.val v < b.val v := by
  simp [lt,evalFormula,sub,val_plus,val_minus,← sub_eq_add_neg]
lemma le_spec (v : ℕ → ℝ) (a b : Term) :
    evalFormula v (le a b) ↔ a.val v ≤ b.val v := by
  simp [le,evalFormula,sub,val_plus,val_minus,← sub_eq_add_neg]
lemma nz_spec (v : ℕ → ℝ) (a : Z) : evalFormula v (nz a) ↔ decode v a ≠ 0 := by
  rw [nz,evalFormula,norm_val,sq_pos_iff,norm_ne_zero_iff]
lemma sum_val (v : ℕ → ℝ) (l : List Z) :
    decode v (sum l) = (l.map (decode v)).sum := by
  induction l with
  | nil => simp [sum,real_val,Term.val]
  | cons a l ih => rw [show sum (a::l) = add a (sum l) from rfl,add_val,ih]; rfl

lemma total_val (v : ℕ → ℝ) (l : List Term) :
    (total l).val v = (l.map (Term.val v)).sum := by
  induction l with
  | nil => simp [total,Term.val]
  | cons a l ih => rw [show total (a::l) = plus a (total l) from rfl,val_plus,ih]; rfl

lemma shift_pair (h : ∀ i, u (off+i) = v i) (n : ℕ) :
    decode u (pair (off+n)) = decode v (pair n) := by
  simp [pair,decode,Term.val,Nat.add_assoc,h]
lemma shift_base (h : ∀ i, u (off+i) = v i) (k i : ℕ) :
    decode u (base k off i) = decode v (base k 0 i) := by
  simp only [base,Nat.zero_add,Nat.add_assoc,shift_pair h]
lemma shift_coeff (h : ∀ i, u (off+i) = v i) (k : ℕ) (p : Pattern) (i j : ℕ) :
    decode u (coeff k off p i j) = decode v (coeff k 0 p i j) := by
  unfold coeff
  split
  · simp only [Nat.zero_add,Nat.add_assoc,shift_pair h]
  · simp [real_val,Term.val]

def build : ℕ → (ℕ → ℂ) → ℂ[X]
  | 0, _ => 0
  | n+1, c => C (c 0) + X * build n (fun i => c (i+1))

lemma build_coeff (n : ℕ) (c : ℕ → ℂ) (i : ℕ) :
    (build n c).coeff i = if i < n then c i else 0 := by
  induction n generalizing i c with
  | zero => simp [build]
  | succ n ih =>
    cases i <;> simp [build,coeff_X_mul,ih]

lemma horner (u : ℕ → ℝ) (x : Term) (n : ℕ) (c : ℕ → Z) :
    decode u ((List.range n).foldr (fun j z => add (c j) (mul (real x) z)) (real (.lit 0))) =
    (build n (fun i => decode u (c i))).eval ((x.val u : ℝ) : ℂ) := by
  induction n generalizing c with
  | zero => simp [build,real_val,Term.val]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.foldr_cons,List.foldr_map,add_val,mul_val,real_val,
      ih (fun i => c (i+1)),build,eval_add,eval_C,eval_mul,eval_X]

/-- All coefficients are read, including the implicit zero extension. -/
structure ArraySpec (v : ℕ → ℝ) (k : ℕ) (p : Pattern)
    (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop where
  len : p.length = s
  bases : ∀ i : Fin s, decode v (base k 0 i) = β i
  coeffs : ∀ (i : Fin s) (j : ℕ), decode v (coeff k 0 p i j) = (Q i).coeff j

def unpack (v : ℕ → ℝ) (k : ℕ) (p : Pattern) (i : Fin p.length) :=
  build (deg p i+1) (fun j => decode v (coeff k 0 p i j))

lemma unpack_spec (v : ℕ → ℝ) (k : ℕ) (p : Pattern) :
    ArraySpec v k p (fun i : Fin p.length => decode v (base k 0 i)) (unpack v k p) := by
  refine ⟨rfl,fun _ => rfl,fun i j => ?_⟩
  rw [unpack,build_coeff]
  by_cases hj : j ≤ deg p i
  · simp [hj]
  · simp [hj,coeff,real_val,Term.val]

lemma ArraySpec.bound (a : ArraySpec v k p β Q) (i : Fin s) :
    (Q i).natDegree ≤ deg p i := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [← a.coeffs]
  simp [coeff,hj.not_ge,real_val,Term.val]

lemma ArraySpec.eval (a : ArraySpec v k p β Q) (h : ∀ i, u (off+i) = v i)
    (i : Fin s) (x : Term) : decode u (poly k off p i x) = (Q i).eval ((x.val u : ℝ) : ℂ) := by
  rw [poly,horner]
  congr 1
  ext j
  rw [build_coeff,shift_coeff h,a.coeffs]
  split
  · rfl
  next hj => exact (coeff_eq_zero_of_natDegree_lt ((a.bound i).trans_lt (by omega))).symm

lemma ArraySpec.samples (a : ArraySpec v k p β Q) (m : ℕ) :
    decode v (sum ((idx p).map fun i => mul (poly k 0 p i (number m)) (power (base k 0 i) m))) =
      expPolySum β Q m := by
  rw [sum_val,List.map_map,idx,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,a.len,Finset.sum_range,expPolySum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_val,power_val,a.bases,a.eval (off := 0) (u := v)
    (fun i => by simp),number,Term.val]

lemma dom_bound {i : ℕ} (hi : i ∈ dom p) : i < p.length :=
  List.mem_range.mp (List.mem_filter.mp hi).1

lemma profile_deg (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (i : Fin s) :
    deg (profile β Q) i = (Q i).natDegree := by
  simp [deg,profile,i.isLt]

lemma dom_nodup (p : Pattern) : (dom p).Nodup := List.nodup_range.filter _

lemma fold_bound (p : Pattern) (l : List ℕ) (m r : ℕ) :
    l.foldl (fun b i => max b (deg p i)) m ≤ r ↔ m ≤ r ∧ ∀ i ∈ l, deg p i ≤ r := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih => simp [ih,and_assoc]

lemma profile_top (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) :
    top (profile β Q) = dominantDegree β Q := by
  apply le_antisymm
  · rw [top,fold_bound]
    refine ⟨Nat.zero_le _,fun i hi => ?_⟩
    let j : Fin s := ⟨i,by simpa [profile] using dom_bound hi⟩
    exact (profile_deg β Q j).trans_le (Finset.le_sup (f := fun a => (Q a).natDegree)
      ((profile_dom β Q j).mp hi))
  · rw [dominantDegree,Finset.sup_le_iff]
    intro i hi
    rw [← profile_deg β Q i]
    exact ((fold_bound _ _ _ _).mp (show top (profile β Q) ≤ top (profile β Q) from le_rfl)).2
      i ((profile_dom β Q i).mpr hi)

end Row31.Phase.Encode
end
end

-- SOURCE row31_phasetests.Frame
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Phase.Encode
open Polynomial
open Row31.Hermite
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped ComplexConjugate

variable {s k off : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v u : ℕ → ℝ} {p : Pattern}

def RowOK (v : ℕ → ℝ) (p : Pattern) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (i : Fin s) : Prop :=
  β i ≠ 0 ∧ (Q i).coeff (deg p i) ≠ 0 ∧
    (if (i : ℕ) ∈ dom p then ‖β i‖ = v 0 else ‖β i‖ < v 0) ∧
    ∀ j : Fin s, j.val < i.val → β i ≠ β j

def Checks (v : ℕ → ℝ) (d : Datum) (p : Pattern) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  0 < v 0 ∧ v 0 * v 1 = 1 ∧ (∀ i, RowOK v p β Q i) ∧
    ∀ m < 2*d.1.1.length, (value d m : ℂ) = expPolySum β Q m

lemma idx_all (a : p.length = s) (f : ℕ → Formula) :
    evalFormula v (allOf (idx p) f) ↔ ∀ i : Fin s, evalFormula v (f i) := by
  simp only [all_spec,idx,List.mem_range,a]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩

lemma row_distinct (a : ArraySpec v k p β Q) (i : Fin s) :
    evalFormula v (allOf (List.range i) fun j => .neg (equal (base k 0 i) (base k 0 j))) ↔
      ∀ j : Fin s, j.val < i.val → β i ≠ β j := by
  simp only [all_spec,List.mem_range,evalFormula,equal_spec,a.bases]
  constructor
  · intro h j hj
    simpa only [a.bases] using h j hj
  · intro h j hj
    rw [a.bases ⟨j,hj.trans i.isLt⟩]
    exact h _ hj

theorem checks_iff (a : ArraySpec v d.1.1.length p β Q) :
    evalFormula v (presentation d p) ↔ Checks v d p β Q := by
  unfold presentation Checks
  simp only [both_spec,evalFormula,Term.val,eq_spec,val_times,Int.cast_one]
  refine and_congr_right fun hpos => and_congr_right fun _ => and_congr ?_ ?_
  · rw [idx_all a.len]
    refine forall_congr' fun i => ?_
    rw [RowOK,both_spec,nz_spec,a.bases,both_spec,nz_spec,a.coeffs,both_spec,row_distinct a i]
    split
    · rw [eq_spec,norm_val,a.bases,val_times,Term.val,← sq,sq_eq_sq₀ (norm_nonneg _) hpos.le]
    · rw [lt_spec,norm_val,a.bases,val_times,Term.val,← sq,sq_lt_sq₀ (norm_nonneg _) hpos.le]
  · simp only [all_spec,List.mem_range,equal_spec,a.samples,real_val,Term.val,Complex.ofReal_intCast]
    exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

structure Frame (v : ℕ → ℝ) (d : Datum) (p : Pattern) (β : Fin s → ℂ) (Q : Fin s → ℂ[X])
    : Prop extends ArraySpec v d.1.1.length p β Q where
  sample : Sample d β Q
  shape : p = profile β Q
  rho : v 0 = dominantModulus β
  inv : v 1 = (dominantModulus β)⁻¹

lemma mask_spec (h : Checks v d p β Q) (hl : p.length = s) (hd : dom p ≠ []) :
    0 < s ∧ v 0 = dominantModulus β ∧
      ∀ i : Fin s, (i : ℕ) ∈ dom p ↔ i ∈ dominantIndices β := by
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ hd
  let b : Fin s := ⟨m,hl ▸ dom_bound hm⟩
  have hb : ‖β b‖ = v 0 := by
    have hh : (b : ℕ) ∈ dom p := hm
    simpa only [hh,↓reduceIte] using (h.2.2.1 b).2.2.1
  have hs : 0 < s := Nat.zero_lt_of_lt b.isLt
  have hr : v 0 = dominantModulus β := by
    have : Nonempty (Fin s) := ⟨b⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => ‖β j‖₊)
    apply le_antisymm
    · rw [← hb]
      exact Finset.le_sup (f := fun j => ‖β j‖₊) (Finset.mem_univ b)
    · rw [dominantModulus,hi]
      have he := (h.2.2.1 i).2.2.1
      split at he
      · exact he.le
      · exact he.le
  refine ⟨hs,hr,fun i => ?_⟩
  simp only [dominantIndices,Finset.mem_filter,Finset.mem_univ,true_and,← hr]
  have he := (h.2.2.1 i).2.2.1
  split at he
  · exact iff_of_true (by assumption) he
  · exact iff_of_false (by assumption) he.ne

lemma make_frame (a : ArraySpec v d.1.1.length p β Q) (hp : Shape d.1.1.length p)
    (h : Checks v d p β Q) : Frame v d p β Q := by
  obtain ⟨hs,hr,hm⟩ := mask_spec h a.len hp.2
  have hi : Function.Injective β := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact ((h.2.2.1 j).2.2.2 i hl he.symm).elim
    · exact Fin.ext hl
    · exact ((h.2.2.1 i).2.2.2 j hl he).elim
  have hd (i : Fin s) : (Q i).natDegree = deg p i :=
    natDegree_eq_of_le_of_coeff_ne_zero (a.bound i) (h.2.2.1 i).2.1
  have he : p = profile β Q := by
    apply List.ext_getElem (by simp [profile,a.len])
    intro j hj h'
    let i : Fin s := ⟨j,a.len ▸ hj⟩
    have hd' : (Q i).natDegree = p[j].1 := by simpa [deg,i,hj] using hd i
    have hm' : p[j].2 = true ↔ i ∈ dominantIndices β := by simpa [dom,idx,i,hj] using hm i
    simp only [profile,List.getElem_ofFn]
    exact Prod.ext hd'.symm (Bool.eq_iff_iff.mpr (hm'.trans decide_eq_true_iff.symm))
  have hc := hp.1
  rw [he] at hc
  have hρ : v 1 = (dominantModulus β)⁻¹ := by
    rw [← hr]
    exact mul_left_cancel₀ h.1.ne' (h.2.1.trans (mul_inv_cancel₀ h.1.ne').symm)
  refine ⟨a,⟨hs,hi,fun i => (h.2.2.1 i).1,?_,?_,h.2.2.2⟩,he,hr,hρ⟩
  · exact fun i hq => (h.2.2.1 i).2.1 (by rw [hq,coeff_zero])
  · simpa [slots,profile,List.map_ofFn,List.sum_ofFn,Function.comp_def] using hc

theorem Frame.presentation (f : Frame v d p β Q) : evalFormula v (Encode.presentation d p) := by
  apply (checks_iff f.toArraySpec).mpr
  have hr := rho_pos f.sample.1 f.sample.2.2.1
  refine ⟨f.rho.symm ▸ hr,by rw [f.rho,f.inv,mul_inv_cancel₀ hr.ne'],?_,f.sample.2.2.2.2.2⟩
  intro i
  rw [RowOK,f.shape,profile_deg,coeff_natDegree,f.rho]
  refine ⟨f.sample.2.2.1 i,leadingCoeff_ne_zero.mpr (f.sample.2.2.2.1 i),?_,
    fun j hj e => hj.ne (congrArg Fin.val (f.sample.2.1 e.symm))⟩
  split
  next h => exact (Finset.mem_filter.mp ((profile_dom β Q i).mp h)).2
  next h =>
    have he : ‖β i‖ ≤ dominantModulus β := Finset.le_sup (f := fun j => ‖β j‖₊) (Finset.mem_univ i)
    exact he.lt_of_ne fun hz => h ((profile_dom β Q i).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))

end Row31.Phase.Encode
end
end

-- SOURCE row31_phasetests.Pack
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Phase.Encode
open Polynomial
open Row31.Hermite
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped ComplexConjugate

variable {s k off : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v u : ℕ → ℝ} {p : Pattern}

/-- Fill pairs below a binder, shifting the outer valuation intact. -/
def pairs (n : ℕ) (z : ℕ → ℂ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < 2*n then if i % 2 = 0 then (z (i/2)).re else (z (i/2)).im else v (i-2*n)

lemma pairs_tail (n : ℕ) (z : ℕ → ℂ) (v : ℕ → ℝ) (i : ℕ) :
    pairs n z v (2*n+i) = v i := by
  simp [pairs]

lemma pairs_pair (z : ℕ → ℂ) (v : ℕ → ℝ) {i n : ℕ} (hi : i < n) :
    decode (pairs n z v) (pair (2*i)) = z i := by
  apply Complex.ext <;> simp [decode,pair,Term.val,pairs,show 2*i < 2*n by omega,
    show 2*i+1 < 2*n by omega,show (2*i+1)/2 = i by omega]

lemma fill_w (w' : Fin s → ℂ) (v : ℕ → ℝ) :
    ∃ u : ℕ → ℝ, (∀ i, u (2*s+i) = v i) ∧ ∀ i : Fin s, decode u (w i) = w' i := by
  let z (i : ℕ) := if h : i < s then w' ⟨i,h⟩ else 0
  exact ⟨pairs s z v,pairs_tail s z v,fun i => (pairs_pair z v i.isLt).trans (by simp [z,i.isLt])⟩

def dataPairs (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (k : ℕ) (l : ℕ) : ℂ :=
  if h : l / (k+1) < s then
    let i := (⟨l / (k+1),h⟩ : Fin s)
    let m := l % (k+1)
    if m = 0 then β i else (Q i).coeff (m-1)
  else 0

lemma dataPairs_get (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (k : ℕ) (i : Fin s) (m : ℕ)
    (hm : m < k+1) :
    decode (pairs ((k+1)*s) (dataPairs β Q k) (fun _ => 0)) (pair (2*(k+1)*i+2*m)) =
      if m = 0 then β i else (Q i).coeff (m-1) := by
  have hl : (k+1)*i + m < (k+1)*s := calc
    _ < (k+1)*i + (k+1) := Nat.add_lt_add_left hm _
    _ = (k+1)*(i.val+1) := (Nat.mul_succ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ i.isLt
  rw [mul_assoc,← mul_add,pairs_pair _ _ hl]
  simp [dataPairs,Nat.mul_add_div (Nat.succ_pos k),Nat.div_eq_of_lt hm,
    Nat.mod_eq_of_lt hm,i.isLt]

def putData (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (k : ℕ) (ν : ℂ) :=
  let z := fun i : ℕ => if i = 0 then (⟨dominantModulus β,(dominantModulus β)⁻¹⟩ : ℂ) else ν
  pairs 2 z (pairs ((k+1)*s) (dataPairs β Q k) (fun _ => 0))

lemma putData_tail (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (k : ℕ) (ν : ℂ) (l : ℕ) :
    putData β Q k ν (4+l) = pairs ((k+1)*s) (dataPairs β Q k) (fun _ => 0) l :=
  by unfold putData; rw [show (4 : ℕ) = 2*2 from rfl,pairs_tail]

theorem pack (hs : Sample d β Q) (ν : ℂ) :
    ∃ v : ℕ → ℝ, (∀ i, v (width d.1.1.length (profile β Q) + i) = 0) ∧
      Frame v d (profile β Q) β Q ∧ decode v (pair 2) = ν := by
  let k := d.1.1.length
  refine ⟨putData β Q k ν,?_,⟨⟨List.length_ofFn,?_,?_⟩,hs,rfl,?_,?_⟩,?_⟩
  · intro i
    rw [width,show (profile β Q).length = s from List.length_ofFn,Nat.add_assoc,
      putData_tail,Nat.mul_assoc,pairs_tail]
  · intro i
    rw [base,Nat.zero_add,shift_pair (putData_tail β Q k ν)]
    simpa using dataPairs_get β Q k i 0 (Nat.succ_pos k)
  · intro i j
    rw [coeff,profile_deg]
    split
    next hj =>
      have hle : (Q i).natDegree + 1 ≤ k :=
        (Finset.single_le_sum (f := fun a => (Q a).natDegree+1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans hs.2.2.2.2.1
      rw [Nat.zero_add,Nat.add_assoc,shift_pair (putData_tail β Q k ν)]
      simpa using dataPairs_get β Q k i (j+1) (by omega)
    next hj => simp [real_val,Term.val,coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)]
  · rfl
  · rfl
  · rfl

end Row31.Phase.Encode
end
end

-- SOURCE row31_phasetests.Bindings
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Phase.Encode
open Polynomial
open Row31.Hermite
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped ComplexConjugate

variable {s k off : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v u : ℕ → ℝ} {p : Pattern}

variable {b : Fin s}

lemma Frame.dom (f : Frame v d p β Q) (i : Fin s) :
    (i : ℕ) ∈ Encode.dom p ↔ i ∈ dominantIndices β := by
  rw [f.shape,profile_dom]

lemma Frame.exists_dom (f : Frame v d p β Q) (P : ℕ → Prop) :
    (∃ i ∈ Encode.dom p, P i) ↔ ∃ i ∈ dominantIndices β, P (i : ℕ) := by
  constructor
  · rintro ⟨j,hj,h⟩
    let i : Fin s := ⟨j,f.len ▸ dom_bound hj⟩
    exact ⟨i,(f.dom i).mp hj,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,(f.dom i).mpr hi,h⟩

lemma Frame.top (f : Frame v d p β Q) : Encode.top p = dominantDegree β Q := by
  rw [f.shape,profile_top]

lemma Frame.deg (f : Frame v d p β Q) (i : Fin s) : Encode.deg p i = (Q i).natDegree := by
  rw [f.shape,profile_deg]

lemma Frame.fixed (f : Frame v d p β Q) (i : Fin s) :
    evalFormula v (Encode.fixed d.1.1.length p i) ↔
      β i = (dominantModulus β : ℂ) ∧ 0 < ((Q i).coeff (dominantDegree β Q)).re := by
  rw [Encode.fixed,both_spec,equal_spec,real_val,f.bases,Term.val,f.rho,evalFormula,f.top]
  exact and_congr_right fun _ => by rw [← f.coeffs]; rfl

lemma Frame.reference (f : Frame v d p β Q) :
    evalFormula v (someOf (Encode.dom p) (Encode.fixed d.1.1.length p)) ↔ ∃ b, Ref β Q b := by
  rw [some_spec,f.exists_dom]
  exact exists_congr fun i => and_congr_right fun _ => f.fixed i

def readW (u : ℕ → ℝ) (s : ℕ) : Fin s → ℂ := fun i => decode u (w i)

lemma torus_iff (f : Frame v d p β Q) (hg : CheckP5.guard d) (hb : Ref β Q b)
    (h : ∀ i, u (off+i) = v i) :
    evalFormula u (torus d p off) ↔ Admissible (phases β b) (radius d s) (readW u s) := by
  have hl := f.len
  subst s
  apply torus_spec u d p off (phases β b) (phase_unit (presented_iff.mpr ⟨hg,f.sample⟩) b hb.1)
  intro i
  by_cases hi : i ∈ dominantIndices β
  · simp only [(f.dom i).mpr hi,↓reduceIte,mul_val,real_val,shift_base h,f.bases,Term.val,
      h 1,f.inv,Complex.ofReal_inv,phases,hi,hb.2.1,div_eq_mul_inv]
  · simp only [mt (f.dom i).mp hi,↓reduceIte,one_val,phases,hi,div_self (f.sample.2.2.1 b)]

lemma linear_val (f : Frame v d p β Q) (u : ℕ → ℝ) (c : ℕ → Z) (z : Fin s → ℂ)
    (hc : ∀ i : Fin s, decode u (c i) = z i) :
    (linear p c).val u = linearTest β z (readW u s) := by
  rw [linear,total_val,List.map_map,← List.sum_toFinset _ (dom_nodup p),linearTest,Complex.re_sum]
  symm
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun i hi => List.mem_toFinset.mpr ((f.dom i).mpr hi)
  · exact fun _ _ _ _ he => Fin.ext he
  · intro l hl
    have hm := List.mem_toFinset.mp hl
    let i : Fin s := ⟨l,f.len ▸ dom_bound hm⟩
    exact ⟨i,(f.dom i).mp hm,rfl⟩
  · intro i _
    rw [← hc i,readW,← mul_val]
    rfl

lemma lead_spec (f : Frame v d p β Q) (hg : CheckP5.guard d) (hb : Ref β Q b) :
    evalFormula v (lead d p) ↔ NegativeLead d β Q b := by
  rw [lead,bind_spec]
  have aux (u : ℕ → ℝ) (hu : ∀ i, u (2*p.length+i) = v i) :
      evalFormula u (both (torus d p (2*p.length))
        (lt (linear p (fun i => coeff d.1.1.length (2*p.length) p i (top p))) (.lit 0))) ↔
      Admissible (phases β b) (radius d s) (readW u s) ∧
        linearTest β (fun i => (Q i).coeff (dominantDegree β Q)) (readW u s) < 0 := by
    rw [both_spec,torus_iff f hg hb hu,lt_spec,Term.val,Int.cast_zero,
      linear_val f u _ (fun i => (Q i).coeff (dominantDegree β Q))
        (fun i => by rw [shift_coeff hu,f.coeffs,f.top])]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨_,(aux u hu).mp h⟩
  · rintro ⟨z,hz⟩
    obtain ⟨u,hu,he⟩ := fill_w z v
    rw [← f.len] at hu
    exact ⟨u,hu,(aux u hu).mpr (by rw [show readW u s = z from funext he]; exact hz)⟩

def push (x : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ := Nat.casesOn i x v

lemma lower_spec (f : Frame v d p β Q) (hg : CheckP5.guard d) (hb : Ref β Q b)
    (t : ℕ → ℝ) (y : Term) (r : ℝ)
    (ho : ∀ u : ℕ → ℝ, (∀ i, u (2*p.length+1+i) = t i) → ∀ i, u (off+i) = v i)
    (hy : ∀ u : ℕ → ℝ, (∀ i, u (2*p.length+1+i) = t i) → y.val u = r) :
    let x := Term.var (2*p.length)
    evalFormula t (universal (2*p.length+1) (implies (both (le y x) (torus d p off))
      (le (.lit 0) (linear p (fun i => poly d.1.1.length off p i x))))) ↔ Lower d β Q b r := by
  intro x
  rw [universal_spec]
  have aux (u : ℕ → ℝ) (hu : ∀ i, u (2*p.length+1+i) = t i) :
      evalFormula u (implies (both (le y x) (torus d p off))
        (le (.lit 0) (linear p (fun i => poly d.1.1.length off p i x)))) ↔
        (r ≤ u (2*p.length) → Admissible (phases β b) (radius d s) (readW u s) →
          0 ≤ linearTest β (fun i => (Q i).eval (u (2*p.length) : ℂ)) (readW u s)) := by
    rw [implies_spec,both_spec,le_spec,hy u hu,torus_iff f hg hb (ho u hu),
      le_spec,Term.val,Term.val,Int.cast_zero,
      linear_val f u _ _ (fun i => f.toArraySpec.eval (ho u hu) i x),and_imp]
    rfl
  constructor
  · intro h a ha z hz
    obtain ⟨u,hu,he⟩ := fill_w z (push a t)
    have ht (i : ℕ) : u (2*p.length+1+i) = t i := by
      rw [f.len,show 2*s+1+i = 2*s+(i+1) by omega,hu]; rfl
    have h' := (aux u ht).mp (h u ht)
    rw [show readW u s = z from funext he,show u (2*p.length) = a by
      rw [f.len]; exact hu 0] at h'
    exact h' ha hz
  · intro h u hu
    exact (aux u hu).mpr fun ha hz => h _ ha _ hz

theorem stable_spec (f : Frame v d p β Q) (hg : CheckP5.guard d) (hb : Ref β Q b)
    (cut : Option ℕ) : evalFormula v (stable d p cut) ↔
      match cut with
      | none => ∃ y, Lower d β Q b y
      | some n => Lower d β Q b n := by
  cases cut with
  | none =>
    change (∃ y : ℝ, evalFormula (push y v) _) ↔ ∃ y, Lower d β Q b y
    refine exists_congr fun y => lower_spec (off := 2*p.length+1+1) f hg hb
      (push y v) (.var (2*p.length+1)) y ?_ ?_
    · intro u hu i
      rw [Nat.add_assoc,add_comm 1 i,hu]; rfl
    · exact fun _ hu => hu 0
  | some n =>
    exact lower_spec (off := 2*p.length+1) f hg hb v (number n) n
      (fun _ hu => hu) (by simp [number,Term.val])

end Row31.Phase.Encode
end
end

-- SOURCE row31_phasetests.BalancedSlots
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Phase.Encode
open Polynomial
open Row31.Hermite
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped ComplexConjugate

variable {s k off : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v u : ℕ → ℝ} {p : Pattern}

def three (p : Pattern) : Bool :=
  (dom p).length != 3 || (dom p).any (fun j => deg p j != 1)

lemma card_dom (f : Frame v d p β Q) : (dom p).length = (dominantIndices β).card := by
  rw [← List.toFinset_card_of_nodup (dom_nodup p)]
  have he : (dominantIndices β).image Fin.val = (dom p).toFinset := by
    ext i
    rw [Finset.mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (f.dom j).mpr hj
    · intro hi
      let j : Fin s := ⟨i,f.len ▸ dom_bound hi⟩
      exact ⟨j,(f.dom j).mp hi,rfl⟩
  rw [← he,Finset.card_image_of_injective _ Fin.val_injective]

def ThreeLinear (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  (dominantIndices β).card = 3 ∧ ∀ i ∈ dominantIndices β, (Q i).natDegree = 1

lemma three_spec (f : Frame v d p β Q) : three p = false ↔ ThreeLinear β Q := by
  simp only [three,Bool.or_eq_false_iff,bne_eq_false_iff_eq,List.any_eq_false,card_dom f,
    ThreeLinear]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h i hi
    rw [← f.deg i]
    simpa using h i ((f.dom i).mpr hi)
  · intro h i hi
    let j : Fin s := ⟨i,f.len ▸ dom_bound hi⟩
    simpa using (show deg p i = 1 from (f.deg j).trans (h j ((f.dom j).mp hi)))

lemma count_three (h : ThreeLinear β Q) : dominantCount β Q = 6 := by
  rw [dominantCount,Finset.sum_congr rfl (g := fun _ => (1:ℕ)+1) (fun i hi => by rw [h.2 i hi])]
  simp [h.1]

variable {i j l : Fin s}

lemma trio_three (t : Trio β Q i j l) : ThreeLinear β Q := by
  obtain ⟨h₁,h₂,h₃⟩ := t.distinct
  have hi : (Q i).natDegree = 1 := by
    refine le_antisymm (le_trans (Finset.le_sup (s := dominantIndices β)
      (f := fun a => (Q a).natDegree) (by simp [t.members])) t.degree.le) ?_
    exact le_of_not_gt fun h => t.positive.ne' (by rw [coeff_eq_zero_of_natDegree_lt h,Complex.zero_re])
  have hl : (Q l).natDegree = 1 := by
    rw [t.pairPoly,natDegree_map_eq_of_injective (starRingEnd ℂ).injective,t.linear]
  rw [ThreeLinear,t.members]
  exact ⟨by simp [h₁.symm,h₂.symm,h₃.symm],by simp [hi,t.linear,hl]⟩

def slotDanger (a c : Term) (z : Z) :=
  let E := plus c z.1
  let price := times (.lit 7) a
  either (lt E (.lit 0)) (both (.zero E) (either (le price z.2) (le price (minus z.2))))

lemma slotDanger_spec (v : ℕ → ℝ) (a c : Term) (z : Z) :
    evalFormula v (slotDanger a c z) ↔
      danger (a.val v) |(decode v z).im| (c.val v + (decode v z).re) := by
  simp only [slotDanger,either_spec,both_spec,le_spec,lt_spec,evalFormula,val_times,val_plus,
    val_minus,Term.val,Int.cast_zero,Int.cast_ofNat,danger,abs_eq_max_neg,le_max_iff,decode]

def slotCase (k : ℕ) (p : Pattern) (i j l : ℕ) : Formula :=
  if i = j ∨ i = l ∨ j = l then fail else
  let a := (coeff k 0 p i 1).1
  let ν := pair 2
  let twice := mul (real (.lit 2))
  allOf [fixed k p i,equal (base k 0 l) (bar (base k 0 j)),
    equal (coeff k 0 p l 0) (bar (coeff k 0 p j 0)),
    equal (coeff k 0 p l 1) (bar (coeff k 0 p j 1)),eq (norm2 ν) (.lit 1),
    equal (twice (coeff k 0 p j 1)) (mul (real (minus a)) ν),
    slotDanger a (coeff k 0 p i 0).1 (mul (twice (coeff k 0 p j 0)) (bar ν))] id

def Witness (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (i j l : Fin s) (ν : ℂ) :=
  let A := ((Q i).coeff 1).re
  let t := 2 * (Q j).coeff 0 * conj ν
  Trio β Q i j l ∧ ‖ν‖ = 1 ∧ 2 * (Q j).coeff 1 = -(A : ℂ)*ν ∧
    danger A |t.im| (((Q i).coeff 0).re + t.re)

lemma same_poly (hj : (Q j).natDegree = 1) (hl : (Q l).natDegree = 1) :
    ((Q l).coeff 0 = conj ((Q j).coeff 0) ∧ (Q l).coeff 1 = conj ((Q j).coeff 1)) ↔
      Q l = (Q j).map (starRingEnd ℂ) := by
  constructor
  · intro h
    ext n
    rw [coeff_map]
    match n with
    | 0 => exact h.1
    | 1 => exact h.2
    | n+2 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (Q l).natDegree < n+2),
        coeff_eq_zero_of_natDegree_lt (by omega : (Q j).natDegree < n+2),map_zero]
  · intro h
    rw [h,coeff_map,coeff_map]
    exact ⟨rfl,rfl⟩

lemma to_trio (ht : ThreeLinear β Q) (hi : i ∈ dominantIndices β)
    (hj : j ∈ dominantIndices β) (hl : l ∈ dominantIndices β)
    (hne : ¬(i.val = j.val ∨ i.val = l.val ∨ j.val = l.val))
    (hr : β i = (dominantModulus β : ℂ)) (ha : 0 < ((Q i).coeff 1).re)
    (hb : β l = conj (β j)) (hc : (Q l).coeff 0 = conj ((Q j).coeff 0))
    (hd : (Q l).coeff 1 = conj ((Q j).coeff 1)) : Trio β Q i j l := by
  have h₁ : i ≠ j := fun he => hne (.inl (congrArg Fin.val he))
  have h₂ : i ≠ l := fun he => hne (.inr (.inl (congrArg Fin.val he)))
  have h₃ : j ≠ l := fun he => hne (.inr (.inr (congrArg Fin.val he)))
  have hm : dominantIndices β = {i,j,l} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    · simp [ht.1,h₁,h₂,h₃]
  have hh : dominantDegree β Q = 1 := by
    unfold dominantDegree
    rw [hm,Finset.sup_insert,Finset.sup_insert,Finset.sup_singleton,ht.2 _ hi,ht.2 _ hj,ht.2 _ hl]
    rfl
  exact ⟨⟨h₁.symm,h₂.symm,h₃.symm⟩,hm,hh,hr,hb,
    (same_poly (ht.2 _ hj) (ht.2 _ hl)).mp ⟨hc,hd⟩,ha,ht.2 _ hj⟩

end Row31.Phase.Encode
end
end

-- SOURCE row31_phasetests.Danger
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Phase.Encode
open Polynomial
open Row31.Hermite
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped ComplexConjugate

variable {s k off : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v u : ℕ → ℝ} {p : Pattern}

lemma degree_three (ht : ThreeLinear β Q) {i : Fin s} (hi : i ∈ dominantIndices β) :
    dominantDegree β Q = 1 := by
  apply le_antisymm
  · exact Finset.sup_le (fun j hj => (ht.2 j hj).le)
  · exact (ht.2 i hi).symm.trans_le (Finset.le_sup (f := fun j => (Q j).natDegree) hi)

lemma Frame.re_coeff (f : Frame v d p β Q) (i : Fin s) (j : ℕ) :
    (coeff d.1.1.length 0 p i j).1.val v = ((Q i).coeff j).re :=
  congrArg Complex.re (f.coeffs i j)

lemma slotCase_spec (f : Frame v d p β Q) (ht : ThreeLinear β Q) (i j l : Fin s)
    (hi : i ∈ dominantIndices β) (hj : j ∈ dominantIndices β) (hl : l ∈ dominantIndices β) :
    evalFormula v (slotCase d.1.1.length p i j l) ↔ Witness β Q i j l (decode v (pair 2)) := by
  unfold slotCase
  split
  next h =>
    refine iff_of_false (by simp [fail,evalFormula,Term.val]) ?_
    intro hw
    obtain ⟨h₁,h₂,h₃⟩ := hw.1.distinct
    rcases h with h|h|h
    · exact h₁ (Fin.ext h.symm)
    · exact h₂ (Fin.ext h.symm)
    · exact h₃ (Fin.ext h.symm)
  next h =>
    simp only [all_spec,List.forall_mem_cons,id_eq,f.fixed,degree_three ht hi,
      equal_spec,bar_val,f.bases,f.coeffs,unit_spec,mul_val,real_val,Term.val,
      val_minus,f.re_coeff,slotDanger_spec,Int.cast_ofNat,Complex.ofReal_ofNat,Complex.ofReal_neg]
    constructor
    · rintro ⟨⟨hr,ha⟩,hb,hc,hd,hu,he,hz,_⟩
      exact ⟨to_trio ht hi hj hl h hr ha hb hc hd,hu,he,hz⟩
    · rintro ⟨t,hu,he,hz⟩
      have hc := (same_poly (ht.2 j hj) (ht.2 l hl)).mpr t.pairPoly
      exact ⟨⟨t.realBase,t.positive⟩,t.pairBase,hc.1,hc.2,hu,he,hz,by simp⟩

lemma Frame.some_dom (f : Frame v d p β Q) (g : ℕ → Formula) :
    evalFormula v (someOf (Encode.dom p) g) ↔ ∃ i ∈ dominantIndices β, evalFormula v (g i) := by
  rw [some_spec,f.exists_dom]

def Risk (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (ν : ℂ) :=
  ∃ i j l, Witness β Q i j l ν

theorem critical_spec (f : Frame v d p β Q) :
    evalFormula v (critical d.1.1.length p) ↔ Risk β Q (decode v (pair 2)) := by
  change evalFormula v (if three p then fail else someOf (dom p) fun i =>
    someOf (dom p) fun j => someOf (dom p) fun l => slotCase d.1.1.length p i j l) ↔ _
  cases h : three p with
  | true =>
    refine iff_of_false (by simp [fail,evalFormula,Term.val]) ?_
    rintro ⟨i,j,l,hw⟩
    have he := (three_spec f).mpr (trio_three hw.1)
    simp [h] at he
  | false =>
    have ht := (three_spec f).mp h
    simp only [Bool.false_eq_true,↓reduceIte,f.some_dom]
    constructor
    · rintro ⟨i,hi,j,hj,l,hl,he⟩
      exact ⟨i,j,l,(slotCase_spec f ht i j l hi hj hl).mp he⟩
    · rintro ⟨i,j,l,hw⟩
      have hi : i ∈ dominantIndices β := by simp [hw.1.members]
      have hj : j ∈ dominantIndices β := by simp [hw.1.members]
      have hl : l ∈ dominantIndices β := by simp [hw.1.members]
      exact ⟨i,hi,j,hj,l,hl,(slotCase_spec f ht i j l hi hj hl).mpr hw⟩

lemma risk_iff (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) :
    (∃ ν, Risk β Q ν) ↔
      dominantCount β Q = 6 ∧ ∃ A B C E, Balanced β Q A B C E ∧ danger A B E := by
  constructor
  · rintro ⟨ν,i,j,l,t,hu,he,hz⟩
    let z := 2 * (Q j).coeff 0 * conj ν
    exact ⟨count_three (trio_three t),_,|z.im|,-z.re,((Q i).coeff 0).re + z.re,
      ⟨i,j,l,ν,t,rfl,hu,he,rfl,rfl,by rw [sub_neg_eq_add]⟩,hz⟩
  · rintro ⟨_,A,B,C,E,⟨i,j,l,ν,t,rfl,hu,he,rfl,rfl,rfl⟩,hz⟩
    rw [sub_neg_eq_add] at hz
    exact ⟨ν,i,j,l,t,hu,he,hz⟩

end Row31.Phase.Encode
end
end

-- SOURCE row31_phasetests.Reflection
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Phase.Encode
open Polynomial
open Row31.Hermite
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped ComplexConjugate

variable {s k off : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v u : ℕ → ℝ} {p : Pattern}

def withUnit (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (ν : ℂ) : ℕ → Prop
  | 3 => Risk β Q ν
  | n => condition d β Q n

lemma some_unit (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (n : ℕ) :
    (∃ ν, withUnit d β Q ν n) ↔ condition d β Q n := by
  match n with
  | 3 => exact risk_iff β Q
  | 0 | 1 | 2 | _+4 => exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩

lemma with_ref (f : Frame v d p β Q) {a : Formula} {P : Fin s → Prop}
    (h : ∀ i, Ref β Q i → (evalFormula v a ↔ P i)) :
    evalFormula v (both (someOf (dom p) (fixed d.1.1.length p)) a) ↔ ∃ i, Ref β Q i ∧ P i := by
  rw [both_spec,f.reference]
  exact ⟨fun ⟨⟨i,hi⟩,ha⟩ => ⟨i,hi,(h i hi).mp ha⟩,
    fun ⟨i,hi,ha⟩ => ⟨⟨i,hi⟩,(h i hi).mpr ha⟩⟩

theorem question_spec (f : Frame v d p β Q) (hg : CheckP5.guard d) (n : ℕ) :
    evalFormula v (question d p n) ↔ withUnit d β Q (decode v (pair 2)) n := by
  match n with
  | 0 =>
    rw [question,evalFormula,f.reference]
    rfl
  | 1 => exact with_ref f (P := NegativeLead d β Q) (fun _ hb => lead_spec f hg hb)
  | 2 => exact with_ref f (P := fun i => ∃ y, Lower d β Q i y) (fun _ hb => stable_spec f hg hb none)
  | 3 => exact critical_spec f
  | n+4 => exact with_ref f (P := fun i => Lower d β Q i n) (fun _ hb => stable_spec f hg hb (some n))

theorem patterns_proved : PatternSpec := by
  intro d hg n p hp
  constructor
  · rintro ⟨v,_,ha,hq⟩
    have a := unpack_spec v d.1.1.length p
    have f := make_frame a hp ((checks_iff a).mp ha)
    exact ⟨_,_,_,f.sample,f.shape,(some_unit _ _ _ n).mp ⟨_,(question_spec f hg n).mp hq⟩⟩
  · rintro ⟨s,β,Q,hs,rfl,hc⟩
    obtain ⟨ν,hν⟩ := (some_unit _ _ _ n).mpr hc
    obtain ⟨v,hv,f,he⟩ := pack hs ν
    exact ⟨v,hv,f.presentation,(question_spec f hg n).mpr (he.symm ▸ hν)⟩

theorem reflection_proved : Reflection := reflection_of_patterns patterns_proved

end Row31.Phase.Encode
end
end

-- SOURCE row31_phasetests.Enumerate
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

namespace Row31.Phase.Encode
open Row31List

theorem int_diff_prim : Primrec₂ (fun x y : ℕ => Int.ofNat x - Int.ofNat y) := by
  apply (primrec_int_add.comp (primrec_int_ofNat.comp Primrec.fst)
    (primrec_int_mul.comp (Primrec.const (-1)) (primrec_int_ofNat.comp Primrec.snd))).to₂.of_eq
  intro x y
  simp [sub_eq_add_neg]

def moreVectors (B : ℕ) (ps : ℕ × List (List ℤ)) :=
  (List.range (2*B+1)).flatMap fun j => ps.2.map ((Int.ofNat j - Int.ofNat B) :: ·)

theorem vectors_prim : Primrec₂ vectors := by
  have h : Primrec₂ moreVectors := by
    unfold moreVectors
    simp only [Primrec₂]
    apply Primrec.list_flatMap
    · exact Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
    simp only [Primrec₂]
    apply Primrec.list_map
    · exact Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    exact (Primrec.list_cons.comp (int_diff_prim.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd).to₂
  apply (Primrec.nat_rec (Primrec.const [[]]) h).of_eq
  intro B n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => moreVectors B (n,t)) ih

/-- A finite dynamic program for patterns. At level n every residual
capacity up to K is available by an ordinary list lookup. -/
abbrev Table := List (List Pattern)
def extend (t : Table) (k : ℕ) : List Pattern :=
  [] :: (List.range k).flatMap fun j => [true,false].flatMap fun b =>
    (t.getD (k-(j+1)) []).map ((j,b) :: ·)

def layer (K : ℕ) (t : ℕ × Table) := (List.range (K+1)).map (extend t.2)
def initial (K : ℕ) : Table := (List.range (K+1)).map (fun _ => [[]])
def table (K n : ℕ) : Table := Nat.rec (initial K) (fun i t => layer K (i,t)) n

theorem lookup_table (K n k : ℕ) (hk : k ≤ K) : (table K n).getD k [] = shapes n k := by
  induction n generalizing k with
  | zero =>
    change (initial K).getD k [] = _
    simp [initial,List.getD,show k < K+1 by omega,shapes]
  | succ n ih =>
    change (layer K (n,table K n)).getD k [] = _
    simp only [layer,List.getD,List.getElem?_map,List.getElem?_range,
      show k < K+1 by omega,Option.map_some,Option.getD_some]
    rw [extend,shapes]
    have hh (j : ℕ) : (table K n).getD (k-(j+1)) [] = shapes n (k-(j+1)) := ih _ (by omega)
    simp_rw [hh]

theorem extend_prim : Primrec₂ extend := by
  unfold extend
  simp only [Primrec₂]
  apply Primrec.list_cons.comp (Primrec.const [])
  apply Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd)
  simp only [Primrec₂]
  apply Primrec.list_flatMap (Primrec.const [true,false])
  simp only [Primrec₂]
  apply Primrec.list_map
  · exact (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
  · exact (Primrec.list_cons.comp
      ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst))
      Primrec.snd).to₂

theorem shapes_prim : Primrec₂ shapes := by
  have h₀ : Primrec initial :=
    Primrec.list_map (Primrec.list_range.comp Primrec.succ) (Primrec.const [[]]).to₂
  have h₁ : Primrec₂ layer :=
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
      (extend_prim.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂).to₂
  have h : Primrec₂ table := Primrec.nat_rec h₀ h₁
  exact ((Primrec.list_getD []).comp (h.comp Primrec.snd Primrec.fst) Primrec.snd).to₂.of_eq
    (fun n k => lookup_table k n k le_rfl)

theorem box_list_prim :
    Primrec₂ (fun (d : Datum) (s : ℕ) => vectors (radius d s) s) :=
  (vectors_prim.comp radius_prim Primrec.snd).to₂

end Row31.Phase.Encode
end

-- SOURCE row31_phasetests.Machines
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable Nat.Partrec

/-! A logical relation for ordinary partial-recursive codes. A function code
need only terminate on codes realizing arguments. No encoding or equality
test for the set of all functions is used. -/

class Data (α : Type) where
  num : α → ℕ
export Data (num)

class Model (α : Type) where
  Re : α → ℕ → Prop
export Model (Re)

instance (priority := low) dataModel {α : Type} [Data α] : Model α :=
  ⟨fun x e => e = num x⟩

def call (e n : ℕ) := (Denumerable.ofNat Code e).eval n

theorem call_part : Partrec₂ call :=
  (Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd).to₂

lemma call_code (c : Code) (x : ℕ) : call (encode c) x = c.eval x := by
  rw [call,Denumerable.ofNat_encode]

instance fnModel {α β : Type} [Model α] [Model β] : Model (α → β) :=
  ⟨fun f e => ∀ x n, Re x n → ∃ m ∈ call e n, Re (f x) m⟩

class Prog {α : Type} [Model α] (x : α) : Prop where
  witness : ∃ e, Re x e

instance dataProg {α : Type} [Data α] (x : α) : Prog x := ⟨num x,rfl⟩

structure Ctx (α β : Type) where
  left : α
  right : β

instance ctxModel {α β : Type} [Model α] [Model β] : Model (Ctx α β) :=
  ⟨fun p n => Re p.left n.unpair.1 ∧ Re p.right n.unpair.2⟩

def specialize (c : Code) (x : ℕ) := encode (c.curry x)

lemma specialize_comp (c : Code) : Computable (specialize c) :=
  Computable.encode.comp (Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)

lemma call_specialize (c : Code) (x y : ℕ) :
    call (specialize c x) y = c.eval (Nat.pair x y) := by
  rw [specialize,call_code,Code.eval_curry]

variable {α β γ δ : Type} [Model α] [Model β] [Model γ] [Model δ]

lemma re_fn {f : α → β} {e : ℕ} :
    Re f e ↔ ∀ x n, Re x n → ∃ m ∈ call e n, Re (f x) m := Iff.rfl

theorem track {f : α → β} {p : ℕ →. ℕ} (h : Partrec p)
    (spec : ∀ x a, Re x a → ∃ b ∈ p a, Re (f x) b) : Prog f := by
  obtain ⟨c,he⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨encode c,re_fn.mpr fun x a ha => ?_⟩
  rw [call_code,he]
  exact spec x a ha

theorem direct {f : α → β} {p : ℕ → ℕ} (h : Computable p)
    (spec : ∀ x a, Re x a → Re (f x) (p a)) : Prog f :=
  track h.partrec fun x a ha => ⟨p a,Part.mem_some _,spec x a ha⟩

theorem curry (f : α → β → γ) (h : Prog (fun p : Ctx α β => f p.left p.right)) :
    Prog f := by
  obtain ⟨e,he⟩ := h.witness
  let c := Denumerable.ofNat Code e
  refine direct (specialize_comp c) fun x a ha => re_fn.mpr fun y b hb => ?_
  rw [call_specialize]
  exact re_fn.mp he ⟨x,y⟩ (Nat.pair a b) (by
    change Re x (Nat.pair a b).unpair.1 ∧ Re y (Nat.pair a b).unpair.2
    rw [Nat.unpair_pair]
    exact ⟨ha,hb⟩)

theorem app {f : α → β → γ} {g : α → β} (hf : Prog f) (hg : Prog g) :
    Prog (fun a => f a (g a)) := by
  obtain ⟨e,he⟩ := hf.witness
  obtain ⟨d,hd⟩ := hg.witness
  have h₁ : Partrec (call e) := call_part.comp (Computable.const _) Computable.id
  have h₂ : Partrec₂ (fun n i => (call d n).bind (call i)) :=
    ((call_part.comp (Computable.const d) Computable.fst).bind
      (call_part.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂
  apply track (h₁.bind h₂)
  intro x n hx
  obtain ⟨i,hi,hi'⟩ := re_fn.mp he x n hx
  obtain ⟨j,hj,hj'⟩ := re_fn.mp hd x n hx
  obtain ⟨k,hk,hk'⟩ := re_fn.mp hi' _ _ hj'
  exact ⟨k,Part.mem_bind hi (Part.mem_bind hj hk),hk'⟩

theorem constant (α : Type) [Model α] {b : β} (h : Prog b) : Prog (fun _ : α => b) := by
  obtain ⟨n,hn⟩ := h.witness
  exact direct (Computable.const n) fun _ _ _ => hn

instance progId : Prog (fun x : α => x) := direct Computable.id fun _ _ hx => hx
instance progLeft : Prog (@Ctx.left α β) :=
  direct (Computable.fst.comp Computable.unpair) fun _ _ h =>
    (show _ ∧ _ from h).1
instance progRight : Prog (@Ctx.right α β) :=
  direct (Computable.snd.comp Computable.unpair) fun _ _ h =>
    (show _ ∧ _ from h).2

theorem track₂ {f : α → β → γ} {p : ℕ → ℕ →. ℕ} (h : Partrec₂ p)
    (spec : ∀ x y a b, Re x a → Re y b → ∃ c ∈ p a b, Re (f x y) c) : Prog f := by
  apply curry
  apply track (h.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair))
  intro x n hx
  exact spec x.left x.right _ _ (And.left hx) (And.right hx)

theorem track₃ {f : α → β → γ → δ} {p : (ℕ × ℕ) × ℕ →. ℕ} (h : Partrec p)
    (spec : ∀ x y z a b c, Re x a → Re y b → Re z c →
      ∃ d ∈ p ((a,b),c), Re (f x y z) d) : Prog f := by
  apply curry
  apply track₂ (h.comp ((Computable.unpair.comp Computable.fst).pair Computable.snd)).to₂
  intro t z n c ht hc
  exact spec t.left t.right z _ _ _ (And.left ht) (And.right ht) hc

theorem direct₂ {f : α → β → γ} {p : ℕ → ℕ → ℕ} (h : Computable₂ p)
    (spec : ∀ x y a b, Re x a → Re y b → Re (f x y) (p a b)) : Prog f :=
  track₂ h.partrec₂ fun x y a b ha hb => ⟨_,Part.mem_some _,spec x y a b ha hb⟩

theorem Prog.change {x y : α} (h : Prog x) (e : x = y) : Prog y := e ▸ h

end Row31.Machine
end

-- SOURCE row31_phasetests.ProgramTactic
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

theorem apply_prog {α β : Type} [Model α] [Model β] {f : α → β} {x : α}
    (hf : Prog f) (hx : Prog x) : Prog (f x) := by
  obtain ⟨i,hi⟩ := hf.witness
  obtain ⟨j,hj⟩ := hx.witness
  obtain ⟨r,_,hr⟩ := re_fn.mp hi x j hj
  exact ⟨r,hr⟩

/- The tactic only assembles proofs out of the lemmas in Machines. Its
implementation and the instance search are outside the theorem graph. -/
open Lean Meta Elab Tactic

private def proofOf (e : Expr) : MetaM (Option Expr) := do
  let some ty ← observing? (mkAppM ``Prog #[e]) | return none
  synthInstance? ty

private def deriveProg : ℕ → Option Expr → Expr → MetaM Expr
  | 0, _, _ => throwError "program derivation too deep"
  | fuel+1, ctx, body => do
    let e := body.consumeMData.headBeta
    match ctx with
    | none =>
      if let some p ← proofOf e then return p
      if let .lam n ty b _ := e then
        return ← withLocalDeclD n ty fun x => deriveProg fuel (some x) (b.instantiate1 x)
      if let .app f a := e then
        let hf ← deriveProg fuel none f
        let ha ← deriveProg fuel none a
        return ← mkAppM ``apply_prog #[hf,ha]
      throwError "no closed program lemma for {e} of type {← inferType e}"
    | some x =>
      let X ← inferType x
      if e == x then return ← synthInstance (← mkAppM ``Prog #[← mkLambdaFVars #[x] x])
      if !e.containsFVar x.fvarId! then
        return ← mkAppM ``Row31.Machine.constant #[X,← deriveProg fuel none e]
      if let .lam n ty b _ := e then
        let ctxTy ← mkAppM ``Ctx #[X,ty]
        let p ← withLocalDeclD n ctxTy fun y => do
          let l ← mkAppM ``Ctx.left #[y]
          let r ← mkAppM ``Ctx.right #[y]
          deriveProg fuel (some y) ((b.instantiate1 r).replaceFVar x l)
        return ← mkAppM ``Row31.Machine.curry #[← mkLambdaFVars #[x] e,p]
      if let .app f a := e then
        let hf ← deriveProg fuel ctx f
        let ha ← deriveProg fuel ctx a
        return ← mkAppM ``Row31.Machine.app #[hf,ha]
      throwError "unhandled open program expression {e}"

elab "code_proof" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOf ``Prog do throwError "expected a Prog target"
  let e ← zetaReduce t.appArg!
  let p ← deriveProg 500 none e
  closeMainGoal `code_proof p

end Row31.Machine
end

-- SOURCE row31_phasetests.Codes
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

instance : Data ℕ := ⟨id⟩
instance : Data ℤ := ⟨encode⟩
instance : Data Bool := ⟨encode⟩
instance {n : ℕ} : Data (Fin n) := ⟨encode⟩

instance {α β : Type} [Data α] [Data β] : Data (α × β) :=
  ⟨fun p => Nat.pair (num p.1) (num p.2)⟩
instance {α : Type} [Data α] : Data (Option α) :=
  ⟨fun p => match p with | none => 0 | some a => num a + 1⟩
instance {α : Type} [Data α] : Data (List α) :=
  ⟨fun xs => encode (xs.map num)⟩
instance {α β : Type} [Data α] [Data β] : Data (α ⊕ β) :=
  ⟨fun p => match p with
    | .inl a => Nat.pair 0 (num a) + 1
    | .inr b => Nat.pair 1 (num b) + 1⟩

class Standard (α : Type) [Data α] [Primcodable α] : Prop where
  eq : ∀ x : α, num x = encode x

instance : Standard ℕ := ⟨fun _ => rfl⟩
instance : Standard ℤ := ⟨fun _ => rfl⟩
instance : Standard Bool := ⟨fun _ => rfl⟩
instance {n : ℕ} : Standard (Fin n) := ⟨fun _ => rfl⟩

variable {α β γ : Type} [Data α] [Data β] [Data γ]

lemma num_pair (a : α) (b : β) : num (a,b) = Nat.pair (num a) (num b) := rfl
lemma num_cons (a : α) (l : List α) :
    num (a::l) = Nat.pair (num a) (num l) + 1 := rfl

instance [Primcodable α] [Primcodable β] [Standard α] [Standard β] : Standard (α × β) where
  eq := by rintro ⟨a,b⟩; rw [num_pair,Standard.eq a,Standard.eq b,encode_prod_val]
instance [Primcodable α] [Standard α] : Standard (List α) where
  eq := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [num_cons,Standard.eq a,ih,encode_list_cons]

theorem coded {f : α → β} {p : ℕ → ℕ} (h : Computable p) (he : ∀ a, p (num a) = num (f a)) :
    Prog f := by
  apply direct h
  intro x n hn
  exact (congrArg p (show n = num x from hn)).trans (he x)

theorem coded₂ {f : α → β → γ} {p : ℕ → ℕ → ℕ} (h : Computable₂ p)
    (he : ∀ a b, p (num a) (num b) = num (f a b)) : Prog f := by
  apply direct₂ h
  intro x y a b ha hb
  change a = num x at ha
  change b = num y at hb
  subst a b
  exact he _ _

theorem transport {f : α → β} {g : α → γ} (h : Prog f) (e : ∀ a, num (f a) = num (g a)) :
    Prog g := by
  obtain ⟨c,hc⟩ := h.witness
  refine ⟨c,re_fn.mpr fun x n hx => ?_⟩
  obtain ⟨m,hm,he⟩ := re_fn.mp hc x n hx
  exact ⟨m,hm,(show m = num (f x) from he).trans (e x)⟩

theorem fromComp [Primcodable α] [Primcodable β] [Standard α] [Standard β]
    {f : α → β} (h : Computable f) : Prog f := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h
  refine ⟨encode c,re_fn.mpr fun x n hx => ?_⟩
  change n = num x at hx
  rw [call_code,hc,hx,Standard.eq]
  simp only [encodek]
  exact ⟨encode (f x),Part.mem_bind (Part.mem_some x) (Part.mem_map encode (Part.mem_some _)),
    (Standard.eq _).symm⟩

theorem toComp [Primcodable α] [Primcodable β] [Standard α] [Standard β] [Inhabited β]
    {f : α → β} (h : Prog f) : Computable f := by
  obtain ⟨c,hc⟩ := h.witness
  have h' := call_part.comp (Computable.const c) (Computable.encode (α := α))
  apply (h'.map (Computable.option_getD (Computable.decode.comp Computable.snd)
    (Computable.const (default : β))).to₂).of_eq_tot
  intro x
  obtain ⟨m,hm,he⟩ := re_fn.mp hc x (encode x) (Standard.eq x).symm
  have he' := (show m = num (f x) from he).trans (Standard.eq _)
  rw [he'] at hm
  simpa using Part.mem_map (fun n => (decode (α := β) n).getD default) hm

instance prod_mk : Prog (@Prod.mk α β) := coded₂ Primrec₂.natPair.to_comp fun _ _ => rfl
instance prod_fst : Prog (@Prod.fst α β) :=
  coded (Computable.fst.comp Computable.unpair) (by rintro ⟨x,y⟩; simp [num_pair])
instance prod_snd : Prog (@Prod.snd α β) :=
  coded (Computable.snd.comp Computable.unpair) (by rintro ⟨x,y⟩; simp [num_pair])
instance prog_some : Prog (@Option.some α) := coded Primrec.succ.to_comp fun _ => rfl
instance prog_cons : Prog (@List.cons α) :=
  coded₂ (Primrec.succ.comp Primrec₂.natPair).to_comp.to₂ fun _ _ => rfl
instance prog_inl : Prog (@Sum.inl α β) :=
  coded (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)).to_comp fun _ => rfl
instance prog_inr : Prog (@Sum.inr α β) :=
  coded (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.id)).to_comp fun _ => rfl

theorem fromComp₂ [Primcodable α] [Primcodable β] [Primcodable γ] [Standard α] [Standard β]
    [Standard γ] {f : α → β → γ} (h : Computable₂ f) : Prog f := by
  have : Prog (Function.uncurry f) := fromComp h
  change Prog (fun x y => Function.uncurry f (x,y))
  code_proof

theorem toComp₂ [Primcodable α] [Primcodable β] [Primcodable γ] [Standard α] [Standard β]
    [Standard γ] [Inhabited γ] {f : α → β → γ} (h : Prog f) : Computable₂ f := by
  have hp : Prog (fun x : α × β => f x.1 x.2) := by code_proof
  exact (toComp hp).to₂

instance nat_add : Prog ((· + ·) : ℕ → ℕ → ℕ) := fromComp₂ Primrec.nat_add.to_comp
instance nat_mul : Prog ((· * ·) : ℕ → ℕ → ℕ) := fromComp₂ Primrec.nat_mul.to_comp
instance nat_sub : Prog ((· - ·) : ℕ → ℕ → ℕ) := fromComp₂ Primrec.nat_sub.to_comp
instance nat_mod : Prog ((· % ·) : ℕ → ℕ → ℕ) := fromComp₂ Primrec.nat_mod.to_comp
instance nat_max : Prog (max : ℕ → ℕ → ℕ) := fromComp₂ Primrec.nat_max.to_comp
instance nat_succ : Prog Nat.succ := fromComp Primrec.succ.to_comp

example : Prog (fun (a : ℕ) (b : ℕ) (c : ℕ) => (a + b, [a*b,c])) := by code_proof

end Row31.Machine
end

-- SOURCE row31_phasetests.Loops
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Row31List

instance prog_num {α : Type} [Data α] : Prog (@num α _) :=
  coded Computable.id fun _ => rfl

instance conditional {α : Type} [Model α] : Prog (@cond α) := by
  let choose := fun p : (ℕ × ℕ) × ℕ =>
    bif decide (p.1.1 = encode true) then p.1.2 else p.2
  have hc : Computable choose :=
    (Primrec.cond (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.const (encode true))).decide (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
  apply track₃ hc.partrec
  intro b x y n i j hn hi hj
  change n = encode b at hn
  subst n
  cases b
  · exact ⟨j,Part.mem_some _,hj⟩
  · exact ⟨i,Part.mem_some _,hi⟩

instance elim {α β γ : Type} [Data α] [Data β] [Model γ] :
    Prog (@Sum.elim α β γ) := by
  let pc (p : (ℕ × ℕ) × ℕ) :=
    call (bif decide (p.2.pred.unpair.1 = 0) then p.1.1 else p.1.2) p.2.pred.unpair.2
  have hd : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2.pred.unpair) :=
    Primrec.unpair.comp (Primrec.pred.comp Primrec.snd)
  have h : Partrec pc := call_part.comp
    (Primrec.cond (Primrec.eq.comp (Primrec.fst.comp hd) (Primrec.const 0)).decide
      (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)).to_comp
    (Primrec.snd.comp hd).to_comp
  apply track₃ h
  intro f g s a b n hf hg hs
  change n = num s at hs
  subst n
  cases s with
  | inl x =>
    change ∃ d ∈ pc ((a,b),Nat.pair 0 (num x)+1), Re (f x) d
    simpa [pc] using re_fn.mp hf x (num x) rfl
  | inr x =>
    change ∃ d ∈ pc ((a,b),Nat.pair 1 (num x)+1), Re (g x) d
    simpa [pc] using re_fn.mp hg x (num x) rfl

def loop {α : Type} (base : α) (step : ℕ → α → α) (n : ℕ) : α :=
  Nat.rec base step n

/-- Higher-order primitive recursion via partial recursion on the integer
codes. A step can itself return a continuation, realized by a new code. -/
instance prog_loop {α : Type} [Model α] : Prog (@loop α) := by
  let step := fun (p : (ℕ × ℕ) × ℕ) (s : ℕ × ℕ) => (call p.1.2 s.1).bind fun e => call e s.2
  have hs : Partrec₂ step :=
    ((call_part.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
      (Computable.fst.comp Computable.snd)).bind
      (call_part.comp Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂).to₂
  apply track₃ (Partrec.nat_rec Computable.snd (Computable.fst.comp Computable.fst).partrec hs)
  intro base f n a b c ha hb hc
  change c = n at hc
  subst c
  let run : ℕ → Part ℕ := Nat.rec (Part.some a)
    (fun i t => t.bind fun j => (call b i).bind fun e => call e j)
  change ∃ d ∈ run n, Re (loop base f n) d
  induction n with
  | zero => exact ⟨a,Part.mem_some _,ha⟩
  | succ n ih =>
    obtain ⟨j,hj,hj'⟩ := ih
    obtain ⟨e,he,he'⟩ := re_fn.mp hb n n rfl
    obtain ⟨r,hr,hr'⟩ := re_fn.mp he' _ _ hj'
    exact ⟨r,Part.mem_bind hj (Part.mem_bind he hr),hr'⟩

instance repeat_prog {α : Type} [Model α] : Prog (@Nat.repeat α) := by
  have h : Prog (fun (f : α → α) (n : ℕ) (x : α) => loop x (fun _ => f) n) := by code_proof
  apply h.change
  funext f n x
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

def optView {α : Type} : Option α → Bool ⊕ α
  | none => .inl false
  | some x => .inr x

instance prog_view {α : Type} [Data α] : Prog (@optView α) := by
  let p (n : ℕ) := bif decide (n = 0) then Nat.pair 0 (num false) + 1
    else Nat.pair 1 n.pred + 1
  have h : Computable p :=
    (Primrec.cond (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide (Primrec.const _)
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.pred))).to_comp
  apply coded h
  intro x
  cases x <;> rfl

def opt {α β : Type} (x : Option α) (z : β) (f : α → β) :=
  Sum.elim (fun _ => z) f (optView x)
@[simp] lemma opt_none {α β : Type} (z : β) (f : α → β) : opt none z f = z := rfl
@[simp] lemma opt_some {α β : Type} (x : α) (z : β) (f : α → β) : opt (some x) z f = f x := rfl
instance prog_opt {α β : Type} [Data α] [Model β] : Prog (@opt α β) := by
  unfold opt
  code_proof
instance prog_getD {α : Type} [Data α] : Prog (@Option.getD α) := by
  have h : Prog (fun (x : Option α) (b : α) => opt x b (fun a => a)) := by code_proof
  exact h.change (by funext x b; cases x <;> rfl)
instance prog_isSome {α : Type} [Data α] : Prog (@Option.isSome α) := by
  have h : Prog (fun x : Option α => opt x false (fun _ => true)) := by code_proof
  exact h.change (by funext x; cases x <;> rfl)
instance prog_optionMap {α β : Type} [Data α] [Data β] : Prog (@Option.map α β) := by
  have h : Prog (fun (f : α → β) (x : Option α) => opt x none (fun a => some (f a))) := by code_proof
  exact h.change (by funext f x; cases x <;> rfl)

end Row31.Machine
end

-- SOURCE row31_phasetests.ListCodes
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

variable {α β : Type} [Data α]

instance prog_length : Prog (@List.length α) := by
  apply coded (Primrec.list_length.to_comp.comp (Computable.ofNat (List ℕ)))
  intro l
  change (Denumerable.ofNat (List ℕ) (encode (l.map num))).length = l.length
  rw [Denumerable.ofNat_encode,List.length_map]

instance prog_get : Prog (fun (l : List α) (i : ℕ) => l[i]?) := by
  apply coded₂ (Primrec.encode.comp (Primrec.list_getElem?.comp
    ((Primrec.ofNat (List ℕ)).comp Primrec.fst) Primrec.snd)).to_comp.to₂
  intro l i
  change encode ((Denumerable.ofNat (List ℕ) (encode (l.map num)))[i]?) = num (l[i]?)
  rw [Denumerable.ofNat_encode,List.getElem?_map]
  cases l[i]? <;> rfl

instance prog_take : Prog (@List.take α) := by
  apply coded₂ (Primrec.encode.comp (Primrec.list_take.comp Primrec.fst
    ((Primrec.ofNat (List ℕ)).comp Primrec.snd))).to_comp.to₂
  intro i l
  change encode ((Denumerable.ofNat (List ℕ) (encode (l.map num))).take i) =
    encode ((l.take i).map num)
  rw [Denumerable.ofNat_encode,List.map_take]

instance prog_append : Prog ((· ++ ·) : List α → List α → List α) := by
  apply coded₂ (Primrec.encode.comp (Primrec.list_append.comp
    ((Primrec.ofNat (List ℕ)).comp Primrec.fst)
    ((Primrec.ofNat (List ℕ)).comp Primrec.snd))).to_comp.to₂
  intro l r
  change encode (Denumerable.ofNat (List ℕ) (encode (l.map num)) ++
    Denumerable.ofNat (List ℕ) (encode (r.map num))) = encode ((l++r).map num)
  rw [Denumerable.ofNat_encode,Denumerable.ofNat_encode,List.map_append]

instance prog_reverse : Prog (@List.reverse α) := by
  apply coded (Primrec.encode.comp (Primrec.list_reverse.comp (Primrec.ofNat (List ℕ)))).to_comp
  intro l
  change encode (Denumerable.ofNat (List ℕ) (encode (l.map num))).reverse =
    encode (l.reverse.map num)
  rw [Denumerable.ofNat_encode,List.map_reverse]

instance prog_getLast : Prog (@List.getLast? α) := by
  have h : Prog (fun l : List α => l[l.length - 1]?) := by code_proof
  exact h.change (by funext l; rw [List.getLast?_eq_getElem?])
instance prog_range : Prog List.range := fromComp Primrec.list_range.to_comp
instance prog_replicate : Prog (@List.replicate α) := by
  have h : Prog (fun (n : ℕ) (x : α) => Nat.repeat (List.cons x) n []) := by code_proof
  apply h.change
  funext n x
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,← ih]; rfl

def uncons : List α → Option (α × List α)
  | [] => none
  | a::l => some (a,l)
instance prog_uncons : Prog (@uncons α) := coded Computable.id (by intro x; cases x <;> rfl)

instance prog_empty : Prog (@List.isEmpty α) := by
  have h : Prog (fun l : List α => opt (uncons l) true (fun _ => false)) := by code_proof
  exact h.change (by funext x; cases x <;> rfl)

def recList (z : β) (s : α → List α → β → β) : List α → β
  | [] => z
  | a::l => s a l (recList z s l)

instance prog_recList [Model β] : Prog (@recList α β) := by
  let run (z : β) (s : α → List α → β → β) (n : ℕ) :=
    Nat.repeat (fun (f : List α → β) l => opt (uncons l) z (fun t => s t.1 t.2 (f t.2))) n (fun _ => z)
  have h' : Prog (fun (z : β) (s : α → List α → β → β) (l : List α) => run z s l.length l) := by
    unfold run
    code_proof
  apply h'.change
  funext z s l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (s a l) ih

instance prog_foldr [Model β] : Prog (@List.foldr α β) := by
  have h : Prog (fun (f : α → β → β) (z : β) => recList z (fun a _ r => f a r)) := by code_proof
  apply h.change
  funext f z l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a) ih

instance prog_foldl [Model β] : Prog (@List.foldl β α) := by
  have h : Prog (fun (f : β → α → β) (z : β) (l : List α) =>
    l.reverse.foldr (fun x y => f y x) z) := by code_proof
  exact h.change (by funext f z l; rw [List.foldr_reverse])

instance prog_map [Data β] : Prog (@List.map α β) := by
  have h : Prog (fun (f : α → β) (l : List α) => l.foldr (fun x xs => f x :: xs) []) := by code_proof
  apply h.change
  funext f l
  induction l <;> simp [*]

instance prog_flatMap [Data β] : Prog (@List.flatMap α β) := by
  have h : Prog (fun (f : α → List β) (l : List α) => l.foldr (fun x xs => f x ++ xs) []) := by
    code_proof
  apply h.change
  funext f l
  induction l <;> simp [*]

instance prog_filter : Prog (@List.filter α) := by
  have h : Prog (fun (f : α → Bool) (l : List α) =>
    l.foldr (fun x xs => bif f x then x :: xs else xs) []) := by code_proof
  apply h.change
  funext f l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih,List.filter_cons]; cases f a <;> rfl

instance prog_or : Prog Bool.or := fromComp₂ Primrec.or.to_comp
instance prog_and : Prog Bool.and := fromComp₂ Primrec.and.to_comp
instance prog_not : Prog Bool.not := fromComp Primrec.not.to_comp
instance prog_any : Prog (@List.any α) := by
  have h : Prog (fun (l : List α) (f : α → Bool) => l.foldr (fun x b => f x || b) false) := by
    code_proof
  apply h.change
  funext l f
  induction l <;> simp [*]

end Row31.Machine
end

-- SOURCE row31_phasetests.TestsCode
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Row31List Hermite

def same {α : Type} [DecidableEq α] (a b : α) := decide (a = b)
def below (a b : ℕ) := decide (a < b)
def atMost (a b : ℕ) := decide (a ≤ b)
def negative (a : ℤ) := decide (a < 0)
def member (a : ℕ) (l : List ℕ) := l.any (fun b => same a b)
def posInt (a : ℤ) := decide (0 < a)

variable {α : Type} [Data α] [Primcodable α] [Standard α] [DecidableEq α]

instance same_prog : Prog (@same α _) := fromComp₂ Primrec.eq.decide.to_comp
instance below_prog : Prog below := fromComp₂ Primrec.nat_lt.decide.to_comp
instance atMost_prog : Prog atMost := fromComp₂ Primrec.nat_le.decide.to_comp
instance negative_prog : Prog negative :=
  fromComp (int_nonneg_primrec.not.decide.to_comp.of_eq (by intro a; simp [negative]))
instance member_prog : Prog member := by unfold member; code_proof
instance posInt_prog : Prog posInt := by
  have h : Prog (fun a : ℤ => !negative a && !same a 0) := by code_proof
  apply h.change
  funext a
  apply Bool.eq_iff_iff.mpr
  simp [negative,same,posInt]
  omega

instance beq_prog [BEq α] [LawfulBEq α] : Prog ((· == ·) : α → α → Bool) := by
  apply (same_prog (α := α)).change
  funext a b
  exact Bool.eq_iff_iff.mpr (by simp [same])

instance bne_prog [BEq α] [LawfulBEq α] : Prog ((· != ·) : α → α → Bool) := by
  have h : Prog (fun a b : α => !(a == b)) := by code_proof
  exact h.change (by funext a b; rfl)

instance natCast_prog : Prog ((↑) : ℕ → ℤ) := fromComp primrec_int_ofNat.to_comp
instance ofNat_prog : Prog Int.ofNat := fromComp primrec_int_ofNat.to_comp
instance int_add : Prog ((· + ·) : ℤ → ℤ → ℤ) := fromComp₂ primrec_int_add.to_comp
instance int_mul : Prog ((· * ·) : ℤ → ℤ → ℤ) := fromComp₂ primrec_int_mul.to_comp
instance int_neg : Prog ((-·) : ℤ → ℤ) := by
  have h : Prog (fun a : ℤ => (-1)*a) := by code_proof
  exact h.change (by funext a; simp)
instance int_sub : Prog ((· - ·) : ℤ → ℤ → ℤ) := by
  have h : Prog (fun a b : ℤ => a + -b) := by code_proof
  exact h.change (by funext a b; rw [sub_eq_add_neg])
instance natAbs_prog : Prog Int.natAbs := fromComp primrec_int_natAbs.to_comp
instance fin_val {n : ℕ} : Prog (@Fin.val n) := fromComp Primrec.fin_val.to_comp

lemma d_eq {α : Type} [DecidableEq α] (a b : α) : decide (a = b) = same a b := rfl
lemma d_lt (a b : ℕ) : decide (a < b) = below a b := rfl
lemma d_le (a b : ℕ) : decide (a ≤ b) = atMost a b := rfl
lemma d_neg (a : ℤ) : decide (a < 0) = negative a := rfl
lemma d_pos (a : ℤ) : decide (0 < a) = posInt a := rfl
lemma d_mem (a : ℕ) (l : List ℕ) : decide (a ∈ l) = member a l := by
  exact Bool.eq_iff_iff.mpr (by simp [member,same])
lemma d_or (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∨ q) = (decide p || decide q) := by simp
lemma d_and (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∧ q) = (decide p && decide q) := by simp

instance node_prog : Prog node := by unfold node; code_proof
instance sign_prog : Prog (signOf (K := ℤ)) := by
  unfold signOf
  simp only [← Bool.cond_decide,d_eq,d_neg]
  code_proof

instance inv_prog : Prog inv2 := by
  have h : Prog (fun a b : Fin 3 =>
    bif same a 1 then bif same b 0 then (2:ℤ) else bif same b 1 then 0 else -2
    else bif same b 0 then 0 else bif same b 1 then node a else 1) := by code_proof
  apply h.change
  funext a b
  fin_cases a <;> fin_cases b <;> decide

instance radius_prog : Prog Phase.radius := fromComp₂ Phase.radius_prim.to_comp
instance value_prog : Prog value := fromComp₂ value_comp
instance shapes_prog : Prog Phase.Encode.shapes := fromComp₂ Phase.Encode.shapes_prim.to_comp
instance vectors_prog : Prog Phase.Encode.vectors := fromComp₂ Phase.Encode.vectors_prim.to_comp

end Row31.Machine
end

-- SOURCE row31_phasetests.TermCode
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable
open Hermite

def tag (i x : ℕ) := Nat.pair i x + 1
lemma tag_comp (i : ℕ) : Computable (tag i) :=
  (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const i) Primrec.id)).to_comp
lemma peel {x n i : ℕ} (h : tag i x ≤ n) : x < n :=
  lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.right_le_pair i x)) h

def sizeTerm : Term → ℕ
  | .var a => tag 0 (num a)
  | .lit a => tag 1 (tag 0 (num a))
  | .add a b => tag 1 (tag 1 (tag 0 (Nat.pair (sizeTerm a) (sizeTerm b))))
  | .mul a b => tag 1 (tag 1 (tag 1 (tag 0 (Nat.pair (sizeTerm a) (sizeTerm b)))))
  | .neg a => tag 1 (tag 1 (tag 1 (tag 1 (sizeTerm a))))

instance dataTerm : Data Term := ⟨sizeTerm⟩

def viewTerm : Term → (ℕ) ⊕ (ℤ) ⊕ (Term × Term) ⊕ (Term × Term) ⊕ (Term)
  | .var a => .inl (a)
  | .lit a => .inr (.inl (a))
  | .add a b => .inr (.inr (.inl ((a,b))))
  | .mul a b => .inr (.inr (.inr (.inl ((a,b)))))
  | .neg a => .inr (.inr (.inr (.inr (a))))

instance viewTerm_prog : Prog viewTerm := coded Computable.id (by intro x; cases x <;> rfl)
instance term_var : Prog Term.var :=
  coded ((tag_comp 0).comp (Computable.id)) fun _ => rfl
instance term_lit : Prog Term.lit :=
  coded ((tag_comp 1).comp ((tag_comp 0).comp (Computable.id))) fun _ => rfl
instance term_add : Prog Term.add :=
  coded₂ ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp)))).to₂ fun _ _ => rfl
instance term_mul : Prog Term.mul :=
  coded₂ ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp))))).to₂ fun _ _ => rfl
instance term_neg : Prog Term.neg :=
  coded ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp (Computable.id))))) fun _ => rfl

variable {α : Type}

def casesTerm (k0 : (ℕ) → α) (k1 : (ℤ) → α) (k2 : (Term) → (Term) → α) (k3 : (Term) → (Term) → α) (k4 : (Term) → α) (x : Term) :=
  (Sum.elim k0 (Sum.elim k1 (Sum.elim (fun t => k2 t.1 t.2) (Sum.elim (fun t => k3 t.1 t.2) k4)))) (viewTerm x)

instance prog_casesTerm [Model α] : Prog (@casesTerm α) := by
  unfold casesTerm
  code_proof

def foldTerm (k0 : (ℕ) → α) (k1 : (ℤ) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) : Term → α
  | .var a => k0 a
  | .lit a => k1 a
  | .add a b => k2 (foldTerm k0 k1 k2 k3 k4 a) (foldTerm k0 k1 k2 k3 k4 b)
  | .mul a b => k3 (foldTerm k0 k1 k2 k3 k4 a) (foldTerm k0 k1 k2 k3 k4 b)
  | .neg a => k4 (foldTerm k0 k1 k2 k3 k4 a)

def stepTerm (k0 : (ℕ) → α) (k1 : (ℤ) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (f : Term → α) :=
  casesTerm k0 k1 (fun a b => k2 (f a) (f b)) (fun a b => k3 (f a) (f b)) (fun a => k4 (f a))

instance prog_stepTerm [Model α] : Prog (@stepTerm α) := by
  unfold stepTerm
  code_proof

/-- Bounded traversal. The tag adds a successor above every child code. -/
theorem limitTerm (k0 : (ℕ) → α) (k1 : (ℤ) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (x : Term) (n : ℕ) (hx : num x < n) :
    Nat.repeat (stepTerm k0 k1 k2 k3 k4) n (fun _ => k0 0) x =
    foldTerm k0 k1 k2 k3 k4 x := by
  induction x generalizing n with
  | var a =>
    obtain _|n := n
    · omega
    rfl
  | lit a =>
    obtain _|n := n
    · omega
    rfl
  | add a b iha ihb =>
    obtain _|n := n
    · omega
    have h : Nat.pair (num a) (num b) < n := (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))
    exact congrArg₂ k2 (iha n ((Nat.left_le_pair _ _).trans_lt h)) (ihb n ((Nat.right_le_pair _ _).trans_lt h))
  | mul a b iha ihb =>
    obtain _|n := n
    · omega
    have h : Nat.pair (num a) (num b) < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg₂ k3 (iha n ((Nat.left_le_pair _ _).trans_lt h)) (ihb n ((Nat.right_le_pair _ _).trans_lt h))
  | neg a iha =>
    obtain _|n := n
    · omega
    have h : num a < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg k4 (iha n h)

instance prog_foldTerm [Model α] : Prog (@foldTerm α) := by
  have h : Prog (fun (k0 : (ℕ) → α) (k1 : (ℤ) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (x : Term) =>
    Nat.repeat (stepTerm k0 k1 k2 k3 k4) (num x + 1) (fun _ => k0 0) x) := by code_proof
  apply h.change
  funext k0 k1 k2 k3 k4 x
  exact limitTerm k0 k1 k2 k3 k4 x _ (Nat.lt_succ_self _)

end Row31.Machine
end

-- SOURCE row31_phasetests.QFCode
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable
open Hermite

def sizeQF : QF → ℕ
  | .flag a => tag 0 (num a)
  | .atom a b => tag 1 (tag 0 (Nat.pair (num a) (num b)))
  | .both a b => tag 1 (tag 1 (tag 0 (Nat.pair (sizeQF a) (sizeQF b))))
  | .either a b => tag 1 (tag 1 (tag 1 (tag 0 (Nat.pair (sizeQF a) (sizeQF b)))))
  | .flip a => tag 1 (tag 1 (tag 1 (tag 1 (sizeQF a))))

instance dataQF : Data QF := ⟨sizeQF⟩

def viewQF : QF → (Bool) ⊕ (Term × Fin 3) ⊕ (QF × QF) ⊕ (QF × QF) ⊕ (QF)
  | .flag a => .inl (a)
  | .atom a b => .inr (.inl ((a,b)))
  | .both a b => .inr (.inr (.inl ((a,b))))
  | .either a b => .inr (.inr (.inr (.inl ((a,b)))))
  | .flip a => .inr (.inr (.inr (.inr (a))))

instance viewQF_prog : Prog viewQF := coded Computable.id (by intro x; cases x <;> rfl)
instance qf_flag : Prog QF.flag :=
  coded ((tag_comp 0).comp (Computable.id)) fun _ => rfl
instance qf_atom : Prog QF.atom :=
  coded₂ ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp))).to₂ fun _ _ => rfl
instance qf_both : Prog QF.both :=
  coded₂ ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp)))).to₂ fun _ _ => rfl
instance qf_either : Prog QF.either :=
  coded₂ ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp))))).to₂ fun _ _ => rfl
instance qf_flip : Prog QF.flip :=
  coded ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp (Computable.id))))) fun _ => rfl

variable {α : Type}

def casesQF (k0 : (Bool) → α) (k1 : (Term) → (Fin 3) → α) (k2 : (QF) → (QF) → α) (k3 : (QF) → (QF) → α) (k4 : (QF) → α) (x : QF) :=
  (Sum.elim k0 (Sum.elim (fun t => k1 t.1 t.2) (Sum.elim (fun t => k2 t.1 t.2) (Sum.elim (fun t => k3 t.1 t.2) k4)))) (viewQF x)

instance prog_casesQF [Model α] : Prog (@casesQF α) := by
  unfold casesQF
  code_proof

def foldQF (k0 : (Bool) → α) (k1 : (Term) → (Fin 3) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) : QF → α
  | .flag a => k0 a
  | .atom a b => k1 a b
  | .both a b => k2 (foldQF k0 k1 k2 k3 k4 a) (foldQF k0 k1 k2 k3 k4 b)
  | .either a b => k3 (foldQF k0 k1 k2 k3 k4 a) (foldQF k0 k1 k2 k3 k4 b)
  | .flip a => k4 (foldQF k0 k1 k2 k3 k4 a)

def stepQF (k0 : (Bool) → α) (k1 : (Term) → (Fin 3) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (f : QF → α) :=
  casesQF k0 k1 (fun a b => k2 (f a) (f b)) (fun a b => k3 (f a) (f b)) (fun a => k4 (f a))

instance prog_stepQF [Model α] : Prog (@stepQF α) := by
  unfold stepQF
  code_proof

/-- Bounded traversal. The tag adds a successor above every child code. -/
theorem limitQF (k0 : (Bool) → α) (k1 : (Term) → (Fin 3) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (x : QF) (n : ℕ) (hx : num x < n) :
    Nat.repeat (stepQF k0 k1 k2 k3 k4) n (fun _ => k0 false) x =
    foldQF k0 k1 k2 k3 k4 x := by
  induction x generalizing n with
  | flag a =>
    obtain _|n := n
    · omega
    rfl
  | atom a b =>
    obtain _|n := n
    · omega
    rfl
  | both a b iha ihb =>
    obtain _|n := n
    · omega
    have h : Nat.pair (num a) (num b) < n := (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))
    exact congrArg₂ k2 (iha n ((Nat.left_le_pair _ _).trans_lt h)) (ihb n ((Nat.right_le_pair _ _).trans_lt h))
  | either a b iha ihb =>
    obtain _|n := n
    · omega
    have h : Nat.pair (num a) (num b) < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg₂ k3 (iha n ((Nat.left_le_pair _ _).trans_lt h)) (ihb n ((Nat.right_le_pair _ _).trans_lt h))
  | flip a iha =>
    obtain _|n := n
    · omega
    have h : num a < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg k4 (iha n h)

instance prog_foldQF [Model α] : Prog (@foldQF α) := by
  have h : Prog (fun (k0 : (Bool) → α) (k1 : (Term) → (Fin 3) → α) (k2 : α → α → α) (k3 : α → α → α) (k4 : α → α) (x : QF) =>
    Nat.repeat (stepQF k0 k1 k2 k3 k4) (num x + 1) (fun _ => k0 false) x) := by code_proof
  apply h.change
  funext k0 k1 k2 k3 k4 x
  exact limitQF k0 k1 k2 k3 k4 x _ (Nat.lt_succ_self _)

end Row31.Machine
end

-- SOURCE row31_phasetests.TermOps
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite

def literal : Term → Option ℤ
  | .lit n => some n
  | _ => none

instance lit_prog : Prog literal := by
  have h : Prog (casesTerm (fun _ => none) (fun n => some n) (fun _ _ => none)
      (fun _ _ => none) (fun _ => none)) := by code_proof
  exact h.change (by funext a; cases a <;> rfl)

instance minus_prog : Prog minus := by
  have h : Prog (fun a => opt (literal a) (.neg a) (fun n => Term.lit (-n))) := by code_proof
  exact h.change (by funext a; cases a <;> rfl)

instance plus_prog : Prog plus := by
  have h : Prog (fun a b =>
    opt (literal a)
      (opt (literal b) (Term.add a b) (fun j => if j = 0 then a else .add a b))
      (fun i => opt (literal b) (if i = 0 then b else .add a b) (fun j => .lit (i+j)))) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext a b
  cases a <;> cases b <;> first | rfl | (simp only [literal,opt_none,opt_some,plus]; split <;> simp_all)

instance times_prog : Prog times := by
  have h : Prog (fun a b =>
    opt (literal a)
      (opt (literal b) (Term.mul a b) (fun j =>
        if j = 0 then .lit 0 else if j = 1 then a else .mul a b))
      (fun i => opt (literal b) (if i = 0 then .lit 0 else if i = 1 then b else .mul a b)
        (fun j => .lit (i*j)))) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext a b
  cases a <;> cases b <;> first | rfl | (simp only [literal,opt_none,opt_some,times]; split_ifs <;> simp_all)

instance val_prog : Prog (Term.val (fun _ => (0 : ℤ))) := by
  have h : Prog (foldTerm (fun _ => (0:ℤ)) (fun n => n) (· + ·) (· * ·) (-·)) := by code_proof
  apply h.change
  funext x
  induction x <;> simp [foldTerm,Term.val, *]

end Row31.Machine
end

-- SOURCE row31_phasetests.BranchCode
section



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite Hermite.Sym

def flagVal : QF → Option Bool
  | .flag b => some b
  | _ => none

instance flag_prog : Prog flagVal := by
  have h : Prog (casesQF (fun b => some b) (fun _ _ => none)
      (fun _ _ => none) (fun _ _ => none) (fun _ => none)) := by code_proof
  exact h.change (by funext x; cases x <;> rfl)

instance meet_prog : Prog QF.meet := by
  have h : Prog (fun a b => opt (flagVal a)
    (opt (flagVal b) (QF.both a b) (fun y => bif y then a else .flag false))
    (fun x => bif x then b else .flag false)) := by code_proof
  apply h.change
  funext a b
  cases a <;> cases b <;> first | rfl | (casesm* Bool <;> rfl)

instance join_prog : Prog QF.join := by
  have h : Prog (fun a b => opt (flagVal a)
    (opt (flagVal b) (QF.either a b) (fun y => bif y then .flag true else a))
    (fun x => bif x then .flag true else b)) := by code_proof
  apply h.change
  funext a b
  cases a <;> cases b <;> first | rfl | (casesm* Bool <;> rfl)

instance fracData : Data Frac := ⟨fun a => num (a.num,a.den)⟩
instance mk_prog : Prog Frac.mk := coded₂ Primrec₂.natPair.to_comp fun _ _ => rfl
instance num_prog : Prog Frac.num := by
  apply coded (Computable.fst.comp Computable.unpair)
  intro a
  change (Nat.pair (num a.num) (num a.den)).unpair.1 = _
  rw [Nat.unpair_pair]
instance den_prog : Prog Frac.den := by
  apply coded (Computable.snd.comp Computable.unpair)
  intro a
  change (Nat.pair (num a.num) (num a.den)).unpair.2 = _
  rw [Nat.unpair_pair]

instance branch_model {α : Type} [Model α] : Model (Branch α) :=
  fnModel (α := α → QF) (β := QF)

def give {α : Type} (x : α) : Branch α := fun k => k x
def chain {α β : Type} (x : Branch α) (f : α → Branch β) : Branch β :=
  fun k => x (fun a => f a k)

instance give_prog {α : Type} [Model α] : Prog (@give α) := by
  change Prog (fun (x : α) (k : α → QF) => k x)
  code_proof

instance chain_prog {α β : Type} [Model α] [Model β] : Prog (@chain α β) := by
  change Prog (fun (x : (α → QF) → QF) (f : α → (β → QF) → QF) (k : β → QF) =>
    x (fun a => f a k))
  code_proof

instance branch_prog : Prog branch := by
  have h : Prog (fun (t : Term) (s : Fin 3) (k : Bool → QF) =>
    opt (literal t)
      (QF.join (QF.meet (.atom t s) (k true)) (QF.meet (.flip (.atom t s)) (k false)))
      (fun n => k (signOf n == s))) := by code_proof
  apply h.change
  funext t s k
  cases t <;> rfl

instance sym_scalar : Prog scalar := by
  unfold scalar
  code_proof

instance sym_fadd : Prog fadd := by
  unfold fadd
  code_proof

instance sym_fneg : Prog fneg := by
  unfold fneg
  code_proof

instance sym_fmul : Prog fmul := by
  unfold fmul
  code_proof

instance sym_finv : Prog finv := by
  unfold finv
  code_proof

instance sym_zero : Prog zero := by
  unfold zero
  code_proof

instance sym_positive : Prog positive := by
  unfold positive
  code_proof

instance sym_fsign : Prog fsign := by
  unfold fsign
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance sym_coeff : Prog coeff := by
  unfold coeff
  code_proof

instance sym_add : Prog add := by
  unfold add
  code_proof

instance sym_scale : Prog scale := by
  unfold scale
  code_proof

instance sym_mul : Prog mul := by
  unfold mul
  code_proof

instance sym_deriv : Prog Sym.deriv := by
  unfold Sym.deriv
  code_proof

instance sym_shift : Prog Sym.shift := by
  unfold Sym.shift
  code_proof

instance expansion_prog : Prog expand := by
  have h : Prog (foldTerm (fun i => if i = 0 then [scalar 0,scalar 1] else
      [Frac.mk (.var (i-1)) (.lit 1)])
    (fun n => [scalar n]) add mul (List.map fneg)) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext t
  induction t with
  | var i => cases i <;> rfl
  | _ => simp only [foldTerm,expand, *]

end Row31.Machine
end

-- SOURCE row31_phasetests.EuclidCode
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite Hermite.Sym

instance trimRev_prog : Prog trimRev := by
  have h : Prog (recList (give ([] : Poly)) (fun a t r =>
      chain (zero a) (fun b => if b then r else give (a::t).reverse))) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext p
  induction p with
  | nil => rfl
  | cons a p ih => rw [recList,ih,trimRev]; rfl

instance trim_prog : Prog trim := by unfold trim; code_proof

instance monic_prog : Prog monic := by
  have h : Prog (fun p => chain (trim p) (fun t =>
      opt t.getLast? (give []) (fun a => give (scale (finv a) t)))) := by code_proof
  apply h.change
  funext p k
  change trim p (fun t => opt t.getLast? (give []) (fun a => give (scale (finv a) t)) k) = _
  unfold monic
  apply congrArg (trim p)
  funext t
  dsimp only
  cases t.getLast? <;> rfl

def divStep (q : Poly) (f : Poly → Poly × Poly) (p : Poly) : Poly × Poly :=
  if q.length > p.length ∨ q.length = 0 then ([],p) else
    let a := coeff p (p.length-1)
    let e := p.length - q.length
    let r := (add p (scale (fneg a) (Sym.shift q e))).take (p.length-1)
    let z := f r
    (add (Sym.shift [a] e) z.1,z.2)

instance divStep_prog : Prog divStep := by
  unfold divStep
  simp only [← Bool.cond_decide,d_or,gt_iff_lt,d_eq,d_lt]
  code_proof

instance divAux_prog : Prog divAux := by
  have h : Prog (fun q n => Nat.repeat (divStep q) n (fun p => ([],p))) := by code_proof
  apply h.change
  funext q n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat,ih]
    funext p
    rw [divAux]
    rfl

instance divide_prog : Prog divide := by unfold divide; code_proof

def gcdStep (f : Poly → Poly → Branch Poly) (p q : Poly) :=
  chain (monic q) (fun t => if t.isEmpty then monic p else f t (divide p t).2)

instance gcdStep_prog : Prog gcdStep := by
  unfold gcdStep
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance gcd_prog : Prog Sym.gcd := by
  have h : Prog (fun n => Nat.repeat gcdStep n (fun p _ => monic p)) := by code_proof
  apply h.change
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat,ih]
    funext p q
    rw [Sym.gcd]
    rfl

instance squarefree_prog : Prog Sym.squarefree := by
  change Prog (fun p => chain (trim p) (fun t => chain (Sym.gcd (t.length+1) t (Sym.deriv t))
    (fun g => monic (divide t g).1)))
  code_proof

instance trace_prog : Prog Sym.trace := by unfold Sym.trace; code_proof
instance atIJ_prog : Prog atIJ := by unfold atIJ; code_proof

instance pick_prog : Prog pick := by
  have h : Prog (fun A => recList (give (none : Option (ℕ × ℕ))) (fun t _ r =>
      chain (zero (atIJ A t.1 t.2)) (fun b => if b then r else give (some t)))) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext A xs
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨i,j⟩ := t
    rw [recList,ih,pick]
    rfl

end Row31.Machine
end

-- SOURCE row31_phasetests.InertiaCode
section



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite Hermite.Sym

instance alg_diagFirst : Prog diagFirst := by
  unfold diagFirst
  code_proof

instance alg_allPairs : Prog allPairs := by
  unfold allPairs
  code_proof

instance alg_rest : Prog Sym.rest := by
  unfold Sym.rest
  code_proof

instance alg_tableOf : Prog tableOf := by
  unfold tableOf
  code_proof

instance alg_column : Prog column := by
  unfold column
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance alg_pivot : Prog pivot := by
  unfold pivot
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance alg_schur : Prog schur := by
  unfold schur
  code_proof

def pivotStep (f : Mat → Branch ℤ) (A : Mat) : Branch ℤ :=
  chain (pick A (diagFirst A.length ++ allPairs A.length)) fun m =>
    opt m (give 0) fun t =>
      chain (fsign (pivot A t.1 t.2)) fun s =>
        if s = 0 then give 0 else
          chain (f (tableOf (Sym.rest A.length t.1) (schur A t.1 t.2))) (fun r => give (s+r))

instance pivotStep_prog : Prog pivotStep := by
  unfold pivotStep
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance inertia_prog : Prog inertia := by
  have h : Prog (fun n => Nat.repeat pivotStep n (fun _ => give 0)) := by code_proof
  apply h.change
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat,ih]
    funext A k
    rw [inertia_step,pivotStep,chain]
    apply congrArg (pick A (diagFirst A.length ++ allPairs A.length))
    funext m
    rcases m with _|⟨i,j⟩
    · rfl
    · dsimp only [opt_some,nextPivot,chain]
      apply congrArg (fsign (pivot A i j))
      funext s
      split <;> rfl

instance signature_prog : Prog signature := by unfold signature; code_proof

def momentStep (a : Poly × Fin 3) (_ps : List (Poly × Fin 3))
    (f : Poly → Branch ℤ) (g : Poly) : Branch ℤ :=
  let s := a.2
  let p := a.1
  chain (if inv2 s 0 = 0 then give 0 else f g) fun x =>
    chain (if inv2 s 1 = 0 then give 0 else f (mul g p)) fun y =>
      chain (f (mul (mul g p) p)) fun z =>
        give (inv2 s 0 * x + inv2 s 1 * y + inv2 s 2 * z)

instance momentStep_prog : Prog momentStep := by
  unfold momentStep
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance moments_prog : Prog moments := by
  have h : Prog (fun t => recList (signature t) momentStep) := by code_proof
  apply h.change
  funext t ps
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨p,s⟩ := a
    rw [recList,ih]
    funext g
    rw [moments,momentStep]
    by_cases ha : inv2 s 0 = 0 <;> by_cases hb : inv2 s 1 = 0 <;>
      simp only [ha,hb,↓reduceIte] <;> rfl

instance process_prog : Prog process := by
  have h : Prog (recList (give ([] : List (Poly × Fin 3))) (fun (a : Poly × Fin 3) _ r =>
      chain (trim a.1) fun p => chain r fun ps => give ((p,a.2)::ps))) := by code_proof
  apply h.change
  funext ps
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨p,s⟩ := a
    rw [recList,ih,process]
    rfl

instance tail_prog : Prog tail := by
  have h : Prog (fun m : Bool => recList (give true) (fun (t : Poly × Fin 3) _ r =>
      chain (fsign (t.1.getLast?.getD (scalar 0))) fun a =>
        let b := if m && (t.1.length-1) % 2 == 1 then -a else a
        if b = node t.2 then r else give false)) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext m ps
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨p,s⟩ := a
    rw [recList,ih,tail]
    rfl

end Row31.Machine
end

-- SOURCE row31_phasetests.FormulaCode
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable
open Hermite

def sizeFormula : Formula → ℕ
  | .zero a => tag 0 (num a)
  | .pos a => tag 1 (tag 0 (num a))
  | .neg a => tag 1 (tag 1 (tag 0 (sizeFormula a)))
  | .conj a b => tag 1 (tag 1 (tag 1 (tag 0 (Nat.pair (sizeFormula a) (sizeFormula b)))))
  | .ex a => tag 1 (tag 1 (tag 1 (tag 1 (sizeFormula a))))

instance dataFormula : Data Formula := ⟨sizeFormula⟩

def viewFormula : Formula → (Term) ⊕ (Term) ⊕ (Formula) ⊕ (Formula × Formula) ⊕ (Formula)
  | .zero a => .inl (a)
  | .pos a => .inr (.inl (a))
  | .neg a => .inr (.inr (.inl (a)))
  | .conj a b => .inr (.inr (.inr (.inl ((a,b)))))
  | .ex a => .inr (.inr (.inr (.inr (a))))

instance viewFormula_prog : Prog viewFormula := coded Computable.id (by intro x; cases x <;> rfl)
instance formula_zero : Prog Formula.zero :=
  coded ((tag_comp 0).comp (Computable.id)) fun _ => rfl
instance formula_pos : Prog Formula.pos :=
  coded ((tag_comp 1).comp ((tag_comp 0).comp (Computable.id))) fun _ => rfl
instance formula_neg : Prog Formula.neg :=
  coded ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Computable.id)))) fun _ => rfl
instance formula_conj : Prog Formula.conj :=
  coded₂ ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 0).comp (Primrec₂.natPair.to_comp))))).to₂ fun _ _ => rfl
instance formula_ex : Prog Formula.ex :=
  coded ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp ((tag_comp 1).comp (Computable.id))))) fun _ => rfl

variable {α : Type}

def casesFormula (k0 : (Term) → α) (k1 : (Term) → α) (k2 : (Formula) → α) (k3 : (Formula) → (Formula) → α) (k4 : (Formula) → α) (x : Formula) :=
  (Sum.elim k0 (Sum.elim k1 (Sum.elim k2 (Sum.elim (fun t => k3 t.1 t.2) k4)))) (viewFormula x)

instance prog_casesFormula [Model α] : Prog (@casesFormula α) := by
  unfold casesFormula
  code_proof

def foldFormula (k0 : (Term) → α) (k1 : (Term) → α) (k2 : α → α) (k3 : α → α → α) (k4 : α → α) : Formula → α
  | .zero a => k0 a
  | .pos a => k1 a
  | .neg a => k2 (foldFormula k0 k1 k2 k3 k4 a)
  | .conj a b => k3 (foldFormula k0 k1 k2 k3 k4 a) (foldFormula k0 k1 k2 k3 k4 b)
  | .ex a => k4 (foldFormula k0 k1 k2 k3 k4 a)

def stepFormula (k0 : (Term) → α) (k1 : (Term) → α) (k2 : α → α) (k3 : α → α → α) (k4 : α → α) (f : Formula → α) :=
  casesFormula k0 k1 (fun a => k2 (f a)) (fun a b => k3 (f a) (f b)) (fun a => k4 (f a))

instance prog_stepFormula [Model α] : Prog (@stepFormula α) := by
  unfold stepFormula
  code_proof

/-- Bounded traversal. The tag adds a successor above every child code. -/
theorem limitFormula (k0 : (Term) → α) (k1 : (Term) → α) (k2 : α → α) (k3 : α → α → α) (k4 : α → α) (x : Formula) (n : ℕ) (hx : num x < n) :
    Nat.repeat (stepFormula k0 k1 k2 k3 k4) n (fun _ => k0 (.lit 0)) x =
    foldFormula k0 k1 k2 k3 k4 x := by
  induction x generalizing n with
  | zero a =>
    obtain _|n := n
    · omega
    rfl
  | pos a =>
    obtain _|n := n
    · omega
    rfl
  | neg a iha =>
    obtain _|n := n
    · omega
    have h : num a < n := (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))
    exact congrArg k2 (iha n h)
  | conj a b iha ihb =>
    obtain _|n := n
    · omega
    have h : Nat.pair (num a) (num b) < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg₂ k3 (iha n ((Nat.left_le_pair _ _).trans_lt h)) (ihb n ((Nat.right_le_pair _ _).trans_lt h))
  | ex a iha =>
    obtain _|n := n
    · omega
    have h : num a < n := (peel (le_of_lt (peel (le_of_lt (peel (le_of_lt (peel (Nat.le_of_lt_succ hx))))))))
    exact congrArg k4 (iha n h)

instance prog_foldFormula [Model α] : Prog (@foldFormula α) := by
  have h : Prog (fun (k0 : (Term) → α) (k1 : (Term) → α) (k2 : α → α) (k3 : α → α → α) (k4 : α → α) (x : Formula) =>
    Nat.repeat (stepFormula k0 k1 k2 k3 k4) (num x + 1) (fun _ => k0 (.lit 0)) x) := by code_proof
  apply h.change
  funext k0 k1 k2 k3 k4 x
  exact limitFormula k0 k1 k2 k3 k4 x _ (Nat.lt_succ_self _)

end Row31.Machine
end

-- SOURCE row31_phasetests.SentenceCode
section



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite Phase.Encode

instance any_formula {α : Type} [Data α] : Prog (@someOf α) := by unfold someOf either; code_proof
instance all_formula {α : Type} [Data α] : Prog (@allOf α) := by unfold allOf both; code_proof

instance enc_both : Prog both := by
  unfold both
  code_proof

instance enc_either : Prog either := by
  unfold either
  code_proof

instance enc_implies : Prog implies := by
  unfold implies
  code_proof

instance enc_Phase_Encode_bind : Prog Phase.Encode.bind := by
  unfold Phase.Encode.bind
  code_proof

instance enc_universal : Prog universal := by
  unfold universal
  code_proof

instance enc_sub : Prog sub := by
  unfold sub
  code_proof

instance enc_Phase_Encode_eq : Prog Phase.Encode.eq := by
  unfold Phase.Encode.eq
  code_proof

instance enc_Phase_Encode_le : Prog Phase.Encode.le := by
  unfold Phase.Encode.le
  code_proof

instance enc_Phase_Encode_lt : Prog Phase.Encode.lt := by
  unfold Phase.Encode.lt
  code_proof

instance enc_number : Prog number := by
  unfold number
  code_proof

instance enc_total : Prog total := by
  unfold total
  code_proof

instance enc_real : Prog real := by
  unfold real
  code_proof

instance enc_pair : Prog pair := by
  unfold pair
  code_proof

instance enc_bar : Prog bar := by
  unfold bar
  code_proof

instance enc_add : Prog add := by
  unfold add
  code_proof

instance enc_mul : Prog mul := by
  unfold mul
  code_proof

instance enc_power : Prog power := by
  unfold power
  code_proof

instance enc_zpower : Prog zpower := by
  unfold zpower
  simp only [← Bool.cond_decide,d_neg]
  code_proof

instance enc_equal : Prog equal := by
  unfold equal
  code_proof

instance enc_norm2 : Prog norm2 := by
  unfold norm2
  code_proof

instance enc_nz : Prog nz := by
  unfold nz
  code_proof

instance enc_sum : Prog sum := by
  unfold sum
  code_proof

instance enc_product : Prog product := by
  unfold product
  code_proof

instance enc_idx : Prog idx := by
  unfold idx
  code_proof

instance enc_deg : Prog deg := by
  unfold deg
  code_proof

instance enc_dom : Prog dom := by
  unfold dom
  code_proof

instance enc_top : Prog top := by
  unfold top
  code_proof

instance enc_width : Prog width := by
  unfold width
  code_proof

instance enc_base : Prog base := by
  unfold base
  code_proof

instance enc_coeff : Prog coeff := by
  unfold coeff
  simp only [← Bool.cond_decide,d_le]
  code_proof

instance enc_poly : Prog poly := by
  unfold poly
  code_proof

instance enc_presentation : Prog presentation := by
  unfold presentation
  simp only [← Bool.cond_decide,d_mem]
  code_proof

instance enc_fixed : Prog fixed := by
  unfold fixed
  code_proof

instance enc_mono : Prog mono := by
  unfold mono
  code_proof

instance enc_w : Prog w := by
  unfold w
  code_proof

instance enc_torus : Prog torus := by
  unfold torus
  simp only [← Bool.cond_decide,d_mem]
  code_proof

instance enc_linear : Prog linear := by
  unfold linear
  code_proof

instance enc_lead : Prog lead := by
  unfold lead
  code_proof

instance enc_stable : Prog stable := by
  unfold stable
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance machine_id {α : Type} [Model α] : Prog (@id α) := progId

instance enc_critical : Prog critical := by
  unfold critical
  simp only [← Bool.cond_decide,d_or,d_eq]
  code_proof

def byIndex {α : Type} (a b c d : α) (f : ℕ → α) (n : ℕ) :=
  if n = 0 then a else if n = 1 then b else if n = 2 then c else if n = 3 then d else f (n-4)

instance prog_byIndex {α : Type} [Model α] : Prog (@byIndex α) := by
  unfold byIndex
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance enc_question : Prog question := by
  have h : Prog (fun (d : Datum) (p : Pattern) =>
      let r := someOf (dom p) (fixed d.1.1.length p)
      byIndex (.neg r) (both r (lead d p)) (both r (stable d p none))
        (critical d.1.1.length p) (fun n => both r (stable d p (some n)))) := by code_proof
  apply h.change
  funext d p n
  match n with
  | 0 | 1 | 2 | 3 | _+4 => rfl

theorem sentence_prog : Prog sentence := by
  unfold sentence
  simp only [← Bool.cond_decide,d_eq]
  code_proof

end Row31.Machine
end

-- SOURCE row31_phasetests.DecisionCode
section




set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite Hermite.Sym

instance alg_tensorClauses : Prog tensorClauses := by
  unfold tensorClauses
  code_proof

instance alg_joint : Prog joint := by
  unfold joint
  simp only [← Bool.cond_decide,d_le]
  code_proof

instance alg_jointOf : Prog jointOf := by
  unfold jointOf
  code_proof

instance alg_rootTest : Prog rootTest := by
  unfold rootTest
  simp only [d_pos]
  code_proof

instance alg_afterTails : Prog afterTails := by
  unfold afterTails
  simp only [← Bool.cond_decide,d_eq,d_and,d_le]
  code_proof

instance alg_testFamily : Prog testFamily := by
  unfold testFamily
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance alg_ready : Prog ready := by
  unfold ready
  code_proof

instance prog_cell : Prog cell := by
  have h : Prog (fun c => ready c testFamily) := by code_proof
  exact h.change (funext fun c => (cell_eq c).symm)

instance prog_anyCell : Prog anyCell := by
  have h : Prog (List.foldr (fun c r => QF.join (cell c) r) (.flag false)) := by code_proof
  apply h.change
  funext cs
  induction cs with
  | nil => rfl
  | cons a cs ih => exact congrArg (QF.join (cell a)) ih

instance prog_clauses : Prog clauses := by
  have h : Prog (foldQF (α := Bool → DNF)
      (fun t b => if t = b then [[]] else [])
      (fun t s b => bif b then [[(t,s)]] else
        (([0,1,2] : List (Fin 3)).filter (· != s)).map fun r => [(t,r)])
      (fun p q b => bif b then tensorClauses (p true) (q true) else p false ++ q false)
      (fun p q b => bif b then p true ++ q true else tensorClauses (p false) (q false))
      (fun p b => p (!b))) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext x
  induction x <;> funext b <;> cases b <;> simp only [foldQF,clauses, *] <;> rfl

instance prog_eliminate : Prog eliminate := by
  have h : Prog (foldFormula (fun t => QF.atom t 1) (fun t => QF.atom t 2)
      QF.flip QF.both (fun p => anyCell (clauses p true))) := by code_proof
  apply h.change
  funext x
  induction x <;> simp only [foldFormula,eliminate, *]

instance prog_eval : Prog (QF.eval (fun _ => (0:ℤ))) := by
  have h : Prog (foldQF (fun b => b)
      (fun t s => signOf (t.val (fun _ => (0:ℤ))) == s)
      Bool.and Bool.or Bool.not) := by code_proof
  apply h.change
  funext x
  induction x <;> simp only [foldQF,QF.eval, *]

instance prog_evalBool : Prog evalBool := by unfold evalBool; code_proof

attribute [local instance] sentence_prog

theorem computed : Prog Phase.Encode.run := by
  change Prog (fun d n => evalBool (Phase.Encode.sentence d n))
  code_proof

end Row31.Machine

/-- Totality on the canonical datum codes, including extraneous input data. -/
theorem Row31.Phase.Encode.run_computable : Computable₂ Row31.Phase.Encode.run :=
  Row31.Machine.toComp₂ Row31.Machine.computed
end

-- SOURCE DirectArrow_Tier1_SkolemPositivity_Row31_PhaseTests
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1000

/-! Closed phase tests for the original evaluator. The earlier conditional
reductions remain available. The chart construction is a separate premise. -/
namespace Row31

open Phase

theorem phaseTests_of_QE (kernels : Hermite.Sym.KernelSpec)
    (reflection : Encode.Reflection) (computes : Computable₂ Encode.run) : PhaseTests := by
  have ht := Encode.run_correct (Hermite.Sym.cells_of_kernels kernels) reflection
  exact ⟨program ht,program_comp computes ht,program_spec ht⟩

theorem run_correct : Correct Encode.run :=
  Encode.run_correct (Hermite.Sym.cells_of_kernels Hermite.Sym.kernels_proved) Encode.reflection_proved

theorem phaseTests_proved : PhaseTests :=
  phaseTests_of_QE Hermite.Sym.kernels_proved Encode.reflection_proved Encode.run_computable

end Row31
end

-- SOURCE row31_charts.Search
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine

/-- Check a condition on every frame, including every permutation. -/
def checkAll (r : Datum → ℕ → Pattern → Formula) (d : Datum) (n : ℕ) : Bool :=
  let k := d.1.1.length
  !(evalBool (someOf (shapes k k) fun p =>
    if (dom p).isEmpty then fail else
      Encode.bind (width k p) (both (presentation d p) (.neg (r d n p)))))

theorem checkAll_comp {r : Datum → ℕ → Pattern → Formula} (hr : Prog r) :
    Computable₂ (checkAll r) := by
  apply toComp₂
  unfold checkAll
  simp only [← Bool.cond_decide,d_eq]
  code_proof

theorem checkAll_iff (r : Datum → ℕ → Pattern → Formula) (d : Datum) (n : ℕ) :
    checkAll r d n = true ↔
    ∀ (p : Pattern), Shape d.1.1.length p →
      ∀ v : ℕ → ℝ, (∀ i, v (width d.1.1.length p + i) = 0) →
        evalFormula v (presentation d p) → evalFormula v (r d n p) := by
  simp only [checkAll,Bool.not_eq_true',← Bool.not_eq_true,
    ← decide_formula Sym.kernels_proved,truth,some_spec,not_exists]
  refine forall_congr' fun p => ?_
  rw [shapes_spec]
  by_cases hd : dom p = []
  · simp [hd,Shape,fail,evalFormula,Term.val]
  · simp only [List.isEmpty_eq_false_iff.mpr hd,Bool.false_eq_true,↓reduceIte,bind_spec,
      both_spec,evalFormula,Shape]
    have h := slots_ge p
    constructor
    · intro hn hp v hv ha
      by_contra he
      exact hn ⟨⟨h.trans hp.1,hp.1⟩,v,hv,ha,he⟩
    · rintro h' ⟨hp,v,hv,ha,he⟩
      exact he (h' ⟨hp.2,hd⟩ v hv ha)

/-- Total minimization on canonical data. -/
theorem least_comp {f : Datum → ℕ → Bool} (hc : Computable₂ f)
    (h : ∀ d, ∃ n, f d n = true) : Computable (fun d => Nat.find (h d)) := by
  apply (Partrec.rfind hc.partrec₂).of_eq_tot
  intro d
  exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec (h d)).symm,
    fun hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (h d) hm)).symm⟩

end Row31.Ladder
end

-- SOURCE row31_charts.Separation
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology

open Hermite.Sym

/-- Polynomial-sized nonzero values on a sequence of environments.
There is no assumed effective code for the real parameters. -/
def Moderate (v : ℕ → ℕ → ℝ) (b : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 2 ≤ b n) ∧
  ∀ t : Term, ∃ k : ℕ, ∀ᶠ n in atTop,
    |t.val (v n)| ≤ b n ^ k ∧ (t.val (v n) ≠ 0 → (b n ^ k)⁻¹ ≤ |t.val (v n)|)

lemma pow_sum {a b x : ℝ} {i j : ℕ} (hx : 2 ≤ x) (ha : |a| ≤ x^i) (hb : |b| ≤ x^j) :
    |a+b| ≤ x^(i+j+1) := by
  apply (abs_add_le _ _).trans
  have ho : 1 ≤ x := by linarith
  have h₁ := ha.trans (pow_le_pow_right₀ ho (Nat.le_add_right i j))
  have h₂ := hb.trans (pow_le_pow_right₀ ho (Nat.le_add_left j i))
  rw [pow_succ]
  nlinarith [one_le_pow₀ ho (n := i+j)]

lemma term_bound (v : ℕ → ℝ) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) (t : Term) :
    ∃ k : ℕ, ∀ᶠ n in atTop, |t.val (push (b n) v)| ≤ b n ^ k := by
  induction t with
  | lit z =>
    exact ⟨1,by simpa only [Term.val,pow_one] using hb.eventually (eventually_ge_atTop |(z : ℝ)|)⟩
  | var i =>
    refine ⟨1,?_⟩
    cases i with
    | zero =>
      filter_upwards [hb.eventually (eventually_ge_atTop 0)] with n hn
      exact (abs_of_nonneg hn).le.trans (pow_one _).symm.le
    | succ i =>
      filter_upwards [hb.eventually (eventually_ge_atTop |v i|)] with n hn
      exact hn.trans (pow_one _).symm.le
  | neg a h =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,by simpa only [Term.val,abs_neg] using hi⟩
  | add a c ha hc =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hc
    refine ⟨i+j+1,?_⟩
    filter_upwards [hb.eventually (eventually_ge_atTop 2),hi,hj] with n hn h₁ h₂
    exact pow_sum hn h₁ h₂
  | mul a c ha hc =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hc
    refine ⟨i+j,?_⟩
    filter_upwards [hi,hj] with n h₁ h₂
    rw [Term.val,abs_mul,pow_add]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

theorem moderate_large (v : ℕ → ℝ) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Moderate (fun n => push (b n) v) b := by
  refine ⟨hb.eventually (eventually_ge_atTop 2),fun t => ?_⟩
  obtain ⟨i,hi⟩ := term_bound v hb t
  let p := Sym.read v (Sym.expand t)
  have he (x : ℝ) : t.val (push x v) = p.eval x := (read_expand v t x).symm
  have hl : ∀ᶠ n in atTop, p.eval (b n) ≠ 0 → (b n)⁻¹ ≤ |p.eval (b n)| := by
    by_cases hd : 0 < p.degree
    · have ht' : Tendsto (fun n => ‖b n‖) atTop atTop :=
        tendsto_atTop_mono (fun n => (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm) hb
      have h := p.tendsto_norm_atTop hd (z := b) ht'
      filter_upwards [hb.eventually (eventually_ge_atTop 1),
        h.eventually (eventually_ge_atTop 1)] with n hn hy
      rw [Real.norm_eq_abs] at hy
      exact fun _ => (inv_le_one_of_one_le₀ hn).trans hy
    · have h0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos fun h =>
        hd (natDegree_pos_iff_degree_pos.mp h)
      have hc (x : ℝ) : p.eval x = p.coeff 0 := by
        conv_lhs => rw [eq_C_of_natDegree_eq_zero h0,eval_C]
      filter_upwards [hb.eventually (eventually_gt_atTop 0),
        hb.eventually (eventually_ge_atTop |p.coeff 0|⁻¹)] with n hn hy
      rw [hc]
      exact fun h => inv_le_of_inv_le₀ (abs_pos.mpr h) hy
  refine ⟨i+1,?_⟩
  filter_upwards [hi,hl,hb.eventually (eventually_ge_atTop 1)] with n hu hd hn
  refine ⟨hu.trans (pow_le_pow_right₀ hn (by omega)),?_⟩
  rw [he]
  exact fun h => (inv_anti₀ (zero_lt_one.trans_le hn)
    (le_self_pow₀ hn (Nat.succ_ne_zero i))).trans (hd h)

lemma sign_mul {a : ℝ} (ha : 0 < a) (x : ℝ) : signOf (a*x) = signOf x := by
  have hx : a*x < 0 ↔ x < 0 := by
    simpa using (show a*x < a*0 ↔ x < 0 from mul_lt_mul_iff_right₀ ha)
  simp [signOf,hx,ha.ne']

lemma perturb {c t y : ℝ} (hy : 0 < y) (hc : 2*y ≤ |c|) (ht : |t| ≤ y) :
    signOf (c+t) = signOf c ∧ y ≤ |c+t| := by
  rcases abs_cases c with ⟨h,h'⟩|⟨h,h'⟩
  · have hc' : 0 < c := by linarith
    have hct : y ≤ c+t := by linarith [(abs_le.mp ht).1]
    have hct' := hy.trans_le hct
    exact ⟨by simp [signOf,hc'.ne',hc'.not_gt,hct'.ne',hct'.not_gt],hct.trans (le_abs_self _)⟩
  · have hc' : c < 0 := by linarith
    have hct : c+t ≤ -y := by linarith [(abs_le.mp ht).2]
    have hct' : c+t < 0 := by linarith
    exact ⟨by simp [signOf,hc',hct'],by rw [abs_of_neg hct']; linarith⟩

/-- At scale a ≪ b^(-k), even a varying lower-order coefficient of size
b^(-k) dominates the whole tail on (0,a]. -/
lemma tiny_mul {b a t : ℝ} {i j n : ℕ} (hb : 2 ≤ b) (ha : 0 < a)
    (hs : a*b^n ≤ 1) (hn : i+j+1 ≤ n) (ht : |t| ≤ b^j) :
    |a*t| ≤ (b^i)⁻¹/2 ∧ a ≤ (b^i)⁻¹/2 := by
  have ho : 1 ≤ b := by linarith
  have hp := zero_lt_one.trans_le ho
  have h : a*b^j ≤ (b^i)⁻¹/2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2),← one_div,le_div_iff₀ (by positivity)]
    calc
      _ = a*(b^(i+j)*2) := by rw [pow_add]; ring
      _ ≤ a*b^(i+j+1) := by rw [pow_succ]; gcongr
      _ ≤ a*b^n := by gcongr
      _ ≤ 1 := hs
  rw [abs_mul,abs_of_pos ha]
  exact ⟨(mul_le_mul_of_nonneg_left ht ha.le).trans h,(le_mul_of_one_le_right ha.le
    (one_le_pow₀ ho)).trans h⟩

end Row31.Ladder
end
end

-- SOURCE row31_charts.Modulus
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology

open Hermite.Sym

variable {v : ℕ → ℕ → ℝ} {b a : ℕ → ℝ}

lemma poly_control (h : Moderate v b) (p : Sym.Poly) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → x * b n ^ n ≤ 1 →
      let f := fun u => (Sym.read (v n) p).eval u
      |f x| ≤ b n ^ k ∧ (f x ≠ 0 → x^p.length ≤ |f x|) ∧
        ∀ y : ℝ, 0 < y → y * b n ^ n ≤ 1 → signOf (f x) = signOf (f y) := by
  induction p with
  | nil => exact ⟨0,by simp [Sym.read]⟩
  | cons c p ih =>
    obtain ⟨i,hi⟩ := h.2 c.num
    obtain ⟨j,hj⟩ := ih
    refine ⟨i+j+1,?_⟩
    filter_upwards [h.1,hi,hj,eventually_ge_atTop (i+j+1)] with n hb hc ht hn
    have ho : 1 ≤ b n := by linarith
    let f := fun x => (Sym.read (v n) p).eval x
    intro x hx hxs
    have hxl : x ≤ 1 := (le_mul_of_one_le_right hx.le (one_le_pow₀ ho)).trans hxs
    have hx' := ht x hx hxs
    simp only [Sym.read,eval_add,eval_C,eval_mul,eval_X,List.length_cons]
    have hb' : |x*f x| ≤ b n ^ j := by
      rw [abs_mul,abs_of_pos hx]
      exact (mul_le_of_le_one_left (abs_nonneg _) hxl).trans hx'.1
    refine ⟨pow_sum hb hc.1 hb',?_⟩
    by_cases hz : c.num.val (v n) = 0
    · rw [hz,zero_add]
      constructor
      · intro hg
        rw [pow_succ',abs_mul,abs_of_pos hx]
        exact mul_le_mul_of_nonneg_left (hx'.2.1 (right_ne_zero_of_mul hg)) hx.le
      · intro y hy hys
        rw [zero_add,sign_mul hx,sign_mul hy]
        exact hx'.2.2 y hy hys
    · have aux (u : ℝ) (hu : 0 < u) (hus : u*b n^n ≤ 1) :
          signOf (c.num.val (v n) + u*f u) = signOf (c.num.val (v n)) ∧
          u ≤ |c.num.val (v n) + u*f u| := by
        obtain ⟨h₁,h₂⟩ := tiny_mul hb hu hus hn (i := i) (j := j) (ht u hu hus).1
        have h₃ := perturb (c := c.num.val (v n)) (hu.trans_le h₂)
          (by linarith [hc.2 hz]) h₁
        exact ⟨h₃.1,h₂.trans h₃.2⟩
      have h₁ := aux x hx hxs
      exact ⟨fun _ => (pow_le_of_le_one hx.le hxl (Nat.succ_ne_zero _)).trans h₁.2,
        fun y hy hys => h₁.1.trans (aux y hy hys).1.symm⟩

lemma moderate_small (h : Moderate v b) (ha : ∀ n, 0 < a n)
    (hs : ∀ n, a n * b n ^ n ≤ 1) :
    Moderate (fun n => push (a n) (v n)) (fun n => (a n)⁻¹) := by
  have aux (n : ℕ) (_hb : 2 ≤ b n) : b n^n ≤ (a n)⁻¹ := by
    rw [← one_div,le_div_iff₀ (ha n),mul_comm]
    exact hs n
  constructor
  · filter_upwards [h.1,eventually_ge_atTop 1] with n hb hn
    exact hb.trans ((le_self_pow₀ (by linarith : 1 ≤ b n) (by omega : n ≠ 0)).trans (aux n hb))
  · intro t
    let p := Sym.expand t
    obtain ⟨j,hj⟩ := poly_control h p
    refine ⟨p.length+1,?_⟩
    filter_upwards [h.1,hj,eventually_ge_atTop j] with n hb hh hn
    have h₁ : 1 ≤ b n := by linarith
    have hu : 1 ≤ (a n)⁻¹ := (one_le_pow₀ h₁).trans (aux n hb)
    have hl : a n ≤ 1 := (one_le_inv₀ (ha n)).mp hu
    rw [show t.val (push (a n) (v n)) = (Sym.read (v n) p).eval (a n)
      from (read_expand _ t _).symm]
    obtain ⟨h₂,h₃,_⟩ := hh (a n) (ha n) (hs n)
    refine ⟨h₂.trans ((pow_le_pow_right₀ h₁ hn).trans ((aux n hb).trans
      (le_self_pow₀ hu (Nat.succ_ne_zero _)))),fun hnz => ?_⟩
    rw [inv_pow,inv_inv]
    exact (pow_le_pow_of_le_one (ha n).le hl (by omega)).trans (h₃ hnz)

lemma qf_stable (h : Moderate v b) (p : QF) :
    ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → x*b n^n ≤ 1 →
      ∀ y : ℝ, 0 < y → y*b n^n ≤ 1 →
        p.eval (push x (v n)) = p.eval (push y (v n)) := by
  induction p with
  | flag a => exact Eventually.of_forall fun _ _ _ _ _ _ _ => rfl
  | atom t s =>
    obtain ⟨_,hp⟩ := poly_control h (Sym.expand t)
    filter_upwards [hp] with n hn
    intro x hx hs y hy ht
    have he := (hn x hx hs).2.2 y hy ht
    simp only [read_expand] at he
    exact congrArg (fun z => z == s) he
  | flip p ih =>
    filter_upwards [ih] with n hn
    intro x hx hs y hy ht
    rw [QF.eval,QF.eval,hn x hx hs y hy ht]
  | both p q ih jh | either p q ih jh =>
    filter_upwards [ih,jh] with n hn hm
    intro x hx hs y hy ht
    rw [QF.eval,QF.eval,hn x hx hs y hy ht,hm x hx hs y hy ht]

/-- Uniform three-variable separation for an arbitrary real formula with
fixed real parameters. Only its reflection, not the parameters, will be
needed by the terminating integer search. -/
theorem modulus (v : ℕ → ℝ) (p : Formula)
    (h : ∀ x δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, 0 < y → y ≤ r →
      ¬ evalFormula (push y (push δ (push x v))) p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x δ : ℝ, (n : ℝ) ≤ x → 0 < δ → δ*x^n ≤ 1 →
      ¬ evalFormula (push (δ^n) (push δ (push x v))) p := by
  by_contra! hn
  choose k hk x δ hx hδ hs he using hn
  have hx' : Tendsto x atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.cast_le.mpr (hk n)).trans (hx n)) tendsto_natCast_atTop_atTop
  have hsmall (n : ℕ) : δ n * (x n)^n ≤ 1 := by
    by_cases hz : n = 0
    · subst n
      by_cases h₀ : k 0 = 0
      · simpa [h₀] using hs 0
      have h₁ : 1 ≤ x 0 := (show (1 : ℝ) ≤ k 0 by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀).trans (hx _)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (hk _)) (hδ _).le).trans (hs _)
    have h₁ : 1 ≤ x n := (show (1 : ℝ) ≤ k n by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz).trans (hk n)).trans (hx _)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (hk _)) (hδ _).le).trans (hs _)
  have hm := moderate_small (moderate_large v hx') hδ hsmall
  obtain ⟨n,hq,hb⟩ := ((qf_stable hm (Sym.eliminate p)).and hm.1).exists
  have ha := hδ n
  have hl : δ n ≤ 1 := (one_le_inv₀ ha).mp (by dsimp at hb; linarith)
  obtain ⟨r,hr,hr'⟩ := h (x n) (δ n) ha
  let u := min r (δ n ^ k n)
  have hp : 0 < u := lt_min hr (pow_pos ha _)
  have htest : δ n ^ k n * (δ n)⁻¹ ^ n ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_one (pow_pos ha _)]
    exact pow_le_pow_of_le_one ha.le hl (hk n)
  have hu := hq (δ n ^ k n) (pow_pos ha _) htest u hp
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_pos (inv_pos.mpr ha) n).le).trans htest)
  have hqe := Sym.eliminate_spec (Sym.cells_of_kernels Sym.kernels_proved) p
  apply hr' u hp (min_le_left _ _)
  rw [← hqe,← hu,hqe]
  exact he n

end Row31.Ladder
end
end

-- SOURCE row31_charts.Gap
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}

/-- A bound per slot and a *double* separation. One factor pays for the
subdominant tail, the other for the subsequent small-value test. -/
def Bounds (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (n : ℕ) : Prop :=
  ∀ i, (∀ j < (Q i).natDegree+1, ‖(Q i).coeff j‖ ≤ (n : ℝ)) ∧
    (i ∉ dominantIndices β → ‖β i‖ * sep n ^ 2 ≤ dominantModulus β)

lemma sep_gt (n : ℕ) : 1 < sep n := by unfold sep; exact lt_add_of_pos_right _ (by positivity)

lemma sep_pos (n : ℕ) : 0 < sep n := lt_trans zero_lt_one (sep_gt n)

lemma bounds_eventually (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) :
    ∀ᶠ n in atTop, Bounds β Q n := by
  have ht : Tendsto sep atTop (𝓝 1) := by
    unfold sep
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  unfold Bounds
  rw [eventually_all]
  intro i
  have hc := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (coeffMass (Q i)))
  have hb : ∀ᶠ n in atTop, i ∉ dominantIndices β → ‖β i‖ * sep n ^ 2 ≤ dominantModulus β := by
    by_cases hi : i ∈ dominantIndices β
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    have hle : ‖β i‖ ≤ dominantModulus β :=
      Finset.le_sup (f := fun j => ‖β j‖₊) (Finset.mem_univ i)
    have hlt := hle.lt_of_ne fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    have hlim := (ht.pow 2).const_mul ‖β i‖
    rw [one_pow,mul_one] at hlim
    exact (hlim.eventually (gt_mem_nhds hlt)).mono fun _ h _ => le_of_lt h
  filter_upwards [hc,hb] with n hn hh
  exact ⟨fun j hj => (Finset.single_le_sum (f := fun j => ‖(Q i).coeff j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hj)).trans hn,hh⟩

lemma bounds_transfer {t n : ℕ} {γ : Fin t → ℂ} {R : Fin t → ℂ[X]}
    (h : Presented d β Q) (g : Presented d γ R) (hb : Bounds β Q n) : Bounds γ R n := by
  obtain ⟨e,he⟩ := same_form h g
  have hr : dominantModulus β = dominantModulus γ := by
    unfold dominantModulus
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      rw [(he i).1]
      exact Finset.le_sup (f := fun j => ‖γ j‖₊) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro j _
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [← (he i).1]
      exact Finset.le_sup (f := fun a => ‖β a‖₊) (Finset.mem_univ _)
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  simpa only [dominantIndices,Finset.mem_filter,Finset.mem_univ,true_and,
    (he i).1,(he i).2,hr] using hb i

def square (a : Term) := times a a

def testBounds (d : Datum) (n : ℕ) (p : Pattern) : Formula :=
  let k := d.1.1.length
  allOf (idx p) fun i =>
    both (allOf (List.range (deg p i + 1)) fun j =>
      Encode.le (norm2 (Encode.coeff k 0 p i j)) (square (number n)))
      (if i ∈ dom p then ok else
        Encode.le (times (norm2 (base k 0 i)) (square (square (number (n+2)))))
          (square (times (.var 0) (square (number (n+1))))))

lemma sep_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a^2 * (((n : ℝ)+2)^2)^2 ≤ (b*((n : ℝ)+1)^2)^2 ↔ a * sep n ^ 2 ≤ b := by
  rw [← mul_pow, sq_le_sq₀ (by positivity) (by positivity)]
  have he : sep n = ((n : ℝ)+2)/((n : ℝ)+1) := by unfold sep; field_simp; ring
  rw [he,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]

lemma testBounds_iff {p : Pattern} {v : ℕ → ℝ} (f : Frame v d p β Q) (n : ℕ) :
    evalFormula v (testBounds d n p) ↔ Bounds β Q n := by
  rw [testBounds,idx_all f.len,Bounds]
  refine forall_congr' fun i => ?_
  have he (a : Term) : (square a).val v = (a.val v)^2 := by rw [square,val_times,sq]
  have hn (m : ℕ) : (number m).val v = (m : ℝ) := by simp [number,Term.val]
  rw [both_spec, f.deg]
  refine and_congr ?_ ?_
  · simp only [all_spec,List.mem_range,le_spec,norm_val,f.coeffs,he,hn]
    exact forall_congr' fun _ => forall_congr' fun _ =>
      sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)
  · by_cases hi : i ∈ dominantIndices β
    · simp [(f.dom i).mpr hi,ok,evalFormula,Term.val,hi]
    · simp only [mt (f.dom i).mp hi,↓reduceIte,hi,not_false_eq_true,true_implies,
        le_spec,val_times,norm_val,f.bases,he,hn,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
        Term.val,f.rho]
      exact sep_sq _ _ (norm_nonneg _) (NNReal.coe_nonneg _) _

lemma bounds_comp : Computable₂ (checkAll testBounds) := by
  apply checkAll_comp
  unfold testBounds square ok
  simp only [← Bool.cond_decide,d_mem]
  code_proof

def trialBounds (d : Datum) (n : ℕ) := bif Phase.valid d then checkAll testBounds d n else true

theorem trialBounds_total (d : Datum) : ∃ n, trialBounds d n = true := by
  cases hv : Phase.valid d with
  | false => exact ⟨0,by simp [trialBounds,hv]⟩
  | true =>
    have hg := (valid_iff d).mp hv
    obtain ⟨s,β,Q,h⟩ := (CheckP5.guard_iff d).mp hg
    obtain ⟨n,hn⟩ := (bounds_eventually β Q).exists
    refine ⟨n,?_⟩
    rw [trialBounds,hv,Bool.cond_true,checkAll_iff]
    intro p hp v _ ha
    have a := unpack_spec v d.1.1.length p
    have f := make_frame a hp ((checks_iff a).mp ha)
    exact (testBounds_iff f n).mpr (bounds_transfer h (presented_iff.mpr ⟨hg,f.sample⟩) hn)

def scale (d : Datum) := Nat.find (trialBounds_total d)

theorem scale_comp : Computable scale :=
  least_comp (Computable.cond (valid_comp.comp Computable.fst)
    bounds_comp (Computable.const true)).to₂ trialBounds_total

theorem scale_spec (h : Presented d β Q) : Bounds β Q (scale d) := by
  have hv := (valid_iff d).mpr (presented_iff.mp h).1
  have ht : trialBounds d (scale d) = true := Nat.find_spec (trialBounds_total d)
  rw [trialBounds,hv,Bool.cond_true,checkAll_iff] at ht
  obtain ⟨v,hv',f,_⟩ := pack (sampled h) 0
  exact (testBounds_iff f _).mp (ht _ (sample_shape f.sample) v hv' f.presentation)

theorem gap_spec (h : Presented d β Q) {c : ℕ} (hc : d.1.1.length * scale d ≤ c) :
    Gap β Q (c,scale d) (dominantModulus β / sep (scale d)) := by
  have hr := rho_pos (sampled h).1 (sampled h).2.2.1
  have hp := sep_pos (scale d)
  have hb := scale_spec h
  refine ⟨div_pos hr hp,div_lt_self hr (sep_gt _),?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ subIndices β, (((Q i).natDegree+1 : ℕ) : ℝ) * (scale d : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [coeffMass,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
          Finset.sum_le_sum (s := Finset.range ((Q i).natDegree+1))
            (f := fun j => ‖(Q i).coeff j‖) (g := fun _ => (scale d : ℝ))
            (fun j hj => (hb i).1 j (Finset.mem_range.mp hj))
      _ ≤ (c : ℝ) := by
        rw [← Finset.sum_mul]
        have hle := (Finset.sum_le_sum_of_subset (f := fun i => (Q i).natDegree+1)
          (Finset.subset_univ (subIndices β))).trans (sampled h).2.2.2.2.1
        exact_mod_cast (Nat.mul_le_mul_right (scale d) hle).trans hc
  · intro i hi
    rw [le_div_iff₀ hp,mul_assoc,← sq]
    exact (hb i).2 (Finset.mem_sdiff.mp hi).2

end Row31.Ladder
end
end

-- SOURCE row31_charts.Fibre
section



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum} {b : Fin s}

def orbit (d : Datum) (β : Fin s → ℂ) (b : Fin s) : Set (Fin s → ℂ) :=
  {w | Admissible (phases β b) (radius d s) w}

def form (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (z : Fin s → ℂ) :=
  ∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * z i

def fibre (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) (x : ℝ) :=
  {z ∈ orbit d β b | form β Q x z = 0}

def Far (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) (x δ y : ℝ) : Prop :=
  ∃ w ∈ orbit d β b, ‖form β Q x w‖ ≤ y ∧
    ∀ z ∈ fibre d β Q b x, δ ≤ ‖z - w‖

lemma orbit_compact (h : Presented d β Q) (hb : b ∈ dominantIndices β) :
    IsCompact (orbit d β b) := by
  have he : orbit d β b = closure (Set.range fun m : ℕ => fun i => phases β b i ^ m) :=
    Set.ext fun z => (phase_closure h b hb z).symm
  refine (isCompact_closedBall (0 : Fin s → ℂ) 1).of_isClosed_subset
    (by rw [he]; exact isClosed_closure) ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => (hz.1 i).le

theorem far_limit (h : Presented d β Q) (hb : b ∈ dominantIndices β)
    (x δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, 0 < y → y ≤ r → ¬ Far d β Q b x δ y := by
  let S := ⋂ z : ↥(fibre d β Q b x), {w : Fin s → ℂ | δ ≤ ‖z.val - w‖}
  have hc : IsClosed S := isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  have hs (w : Fin s → ℂ) : w ∈ S ↔ ∀ z ∈ fibre d β Q b x, δ ≤ ‖z - w‖ := by
    simp only [S,Set.mem_iInter,Set.mem_ofPred_eq,Subtype.forall]
  by_cases ht : (orbit d β b ∩ S).Nonempty
  · obtain ⟨u,hu,he⟩ := ((orbit_compact h hb).inter_right hc).exists_isMinOn ht
      (f := fun z => ‖form β Q x z‖) (by unfold form; fun_prop)
    have hp : 0 < ‖form β Q x u‖ := norm_pos_iff.mpr fun hz =>
      hδ.not_ge (by simpa using (hs u).mp hu.2 u ⟨hu.1,hz⟩)
    refine ⟨‖form β Q x u‖/2,by positivity,?_⟩
    rintro y _ hy ⟨w,hw,hw',hw''⟩
    exact (half_lt_self hp).not_ge ((he (a := w) ⟨hw,(hs w).mpr hw''⟩).trans (hw'.trans hy))
  · exact ⟨1,zero_lt_one,fun _ _ _ ⟨w,hw,_,hw'⟩ => ht ⟨w,hw,(hs w).mpr hw'⟩⟩

def powers (β : Fin s → ℂ) (b : Fin s) (m : ℕ) (i : Fin s) := phases β b i ^ m

theorem norm_identity (h : Presented d β Q) (hb : b ∈ dominantIndices β)
    (x : ℝ) (m : ℕ) :
    |dominantPart β Q x m| = ‖form β Q x (powers β b m)‖ * dominantModulus β ^ m := by
  have hn := (sampled h).2.2.1 b
  obtain ⟨_,_,_,_,_,_,_,_,hf,_⟩ := h
  have he : (dominantPart β Q x m : ℂ) = form β Q x (powers β b m) * β b ^ m := by
    rw [dominant_real hf,form,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [powers,phases,ite_eq_left hi,mul_assoc,← mul_pow,div_mul_cancel₀ _ hn]
  rw [← Real.norm_eq_abs,← Complex.norm_real,he,norm_mul,norm_pow,(Finset.mem_filter.mp hb).2]

/-- Every late sample at the seed scale, even an exact zero, has an
exponentially close witness on the moving zero fibre. -/
def Visit (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) (n m : ℕ) : Prop :=
  ∃ z ∈ fibre d β Q b m, ‖z - powers β b m‖ ^ n < (sep (scale d) ^ m)⁻¹

def Control (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) (n : ℕ) : Prop :=
  ∀ x δ : ℝ, (n : ℝ) ≤ x → 0 < δ → δ * x ^ n ≤ 1 → ¬ Far d β Q b x δ (δ^n)

def cut (d : Datum) (n : ℕ) := d.1.1.length * scale d + n + tailPrice (n*n) (1,scale d)

lemma cut_comp : Computable₂ cut := by
  have hi := scale_comp.comp (Computable.fst (β := ℕ))
  have hm : Computable (fun p : Datum × ℕ => p.1.1.1.length) :=
    Computable.list_length.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  exact (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hm hi) Computable.snd)
    (price_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      ((Computable.const 1).pair hi))).to₂

lemma late_visit (h : Presented d β Q) (hb : b ∈ dominantIndices β) {n m : ℕ}
    (hn : 0 < n) (hc : Control d β Q b n) (hm : cut d n < m)
    (hv : |dominantPart β Q m m| ≤ (dominantModulus β / sep (scale d))^m) :
    Visit d β Q b n m := by
  have hr := pow_pos (rho_pos (sampled h).1 (sampled h).2.2.1) m
  have hp := pow_pos (sep_pos (scale d)) m
  rw [norm_identity h hb,div_pow,div_eq_mul_inv,mul_comm (‖_‖),mul_le_mul_iff_right₀ hr] at hv
  let δ := ((sep (scale d) ^ m)⁻¹ : ℝ) ^ (1/(n : ℝ))
  have hd : 0 < δ := Real.rpow_pos_of_pos (inv_pos.mpr hp) _
  have he : δ ^ n = (sep (scale d) ^ m)⁻¹ := by
    unfold δ
    rw [← Real.rpow_mul_natCast (inv_pos.mpr hp).le,one_div,
      inv_mul_cancel₀ (by positivity),Real.rpow_one]
  unfold cut at hm
  have ht : (m : ℝ)^(n*n) < sep (scale d)^m := by
    simpa using price_lt (k := n*n) (p := (1,scale d)) (m := m) (by omega)
  have hδ : δ * (m : ℝ)^n ≤ 1 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) zero_le_one hn.ne',one_pow,mul_pow,he,
      ← pow_mul,inv_mul_le_iff₀ hp,mul_one]
    exact ht.le
  by_contra hv'
  apply hc m δ (by exact_mod_cast (show n ≤ m by omega)) hd hδ
  refine ⟨powers β b m,(phase_closure h b hb _).mp (subset_closure ⟨m,rfl⟩),by rwa [he],?_⟩
  intro z hz
  exact le_of_not_gt fun hl => hv' ⟨z,hz,he ▸ pow_lt_pow_left₀ hl (norm_nonneg _) hn.ne'⟩

end Row31.Ladder
end
end

-- SOURCE row31_charts.Coordinates
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum} {b : Fin s}
    {v u : ℕ → ℝ} {p : Pattern} {off : ℕ}

/-- Slots 2 and 3 store the inverse of an arbitrary dominant base.
In particular no sign or fixed-top hypothesis is needed. -/
structure Anchor (v : ℕ → ℝ) (d : Datum) (p : Pattern) (β : Fin s → ℂ)
    (Q : Fin s → ℂ[X]) (b : Fin s) : Prop extends Frame v d p β Q where
  presented : Presented d β Q
  dom : b ∈ dominantIndices β
  inverse : decode v (pair 2) = (β b)⁻¹

def reference (d : Datum) (p : Pattern) : Formula :=
  someOf (dom p) fun i => equal (mul (base d.1.1.length 0 i) (pair 2)) one

lemma reference_spec (f : Frame v d p β Q) (h : Presented d β Q) :
    evalFormula v (reference d p) ↔ ∃ b, Anchor v d p β Q b := by
  rw [reference,some_spec,f.exists_dom]
  refine exists_congr fun i => ?_
  rw [equal_spec,mul_val,f.bases,one_val]
  constructor
  · rintro ⟨hi,he⟩
    exact ⟨f,h,hi,by
      apply mul_left_cancel₀ (f.sample.2.2.1 i)
      exact he.trans (mul_inv_cancel₀ (f.sample.2.2.1 i)).symm⟩
  · exact fun a => ⟨a.dom,by rw [a.inverse,mul_inv_cancel₀ (f.sample.2.2.1 i)]⟩

def ratio (d : Datum) (p : Pattern) (off i : ℕ) :=
  if i ∈ dom p then mul (base d.1.1.length off i) (pair (off+2)) else one

def onOrbit (d : Datum) (p : Pattern) (off : ℕ) :=
  both (allOf (idx p) fun i => eq (norm2 (w i)) (.lit 1))
    (allOf (vectors (radius d p.length) p.length) fun e =>
      implies (equal (mono p (ratio d p off) e) one) (equal (mono p w e) one))

lemma ratio_spec (f : Anchor v d p β Q b) (h : ∀ i, u (off+i) = v i) (i : Fin s) :
    decode u (ratio d p off i) = phases β b i := by
  by_cases hi : i ∈ dominantIndices β
  · simp only [ratio,(f.toFrame.dom i).mpr hi,↓reduceIte,mul_val,shift_base h,f.bases,
      shift_pair h,f.inverse,phases,hi,div_eq_mul_inv]
  · simp only [ratio,mt (f.toFrame.dom i).mp hi,↓reduceIte,one_val,phases,hi,
      div_self (f.sample.2.2.1 b)]

lemma onOrbit_spec (f : Anchor v d p β Q b) (h : ∀ i, u (off+i) = v i) :
    evalFormula u (onOrbit d p off) ↔ readW u s ∈ orbit d β b := by
  have hl := f.len
  subst s
  have he := ratio_spec f h
  have hu : ∀ i : Fin p.length, ‖decode u (ratio d p off i)‖ = 1 :=
    fun i => (congrArg norm (he i)).trans (phase_unit f.presented b f.dom i)
  have hz : (fun i : Fin p.length => decode u (ratio d p off i)) = phases β b := funext he
  rw [onOrbit,both_spec,idx_all rfl,all_spec]
  change _ ↔ Admissible _ _ _
  simp only [unit_spec,Admissible,readW]
  refine and_congr_right fun hw => ?_
  constructor
  · intro ht e hb
    have he' := ht (List.ofFn e) ((box_vectors _ _ _).mpr ⟨e,hb,rfl⟩)
    rw [implies_spec,equal_spec,equal_spec,one_val,mono_val u p _ hu,hz,mono_val u p w hw] at he'
    exact he'
  · intro ht xs hxs
    obtain ⟨e,hb,rfl⟩ := (box_vectors _ _ _).mp hxs
    rw [implies_spec,equal_spec,equal_spec,one_val,mono_val u p _ hu,hz,mono_val u p w hw]
    exact ht e hb

def formTerm (d : Datum) (p : Pattern) (off j : ℕ) :=
  Encode.sum ((dom p).map fun i => mul (poly d.1.1.length off p i (.var j)) (w i))

lemma formTerm_spec (f : Anchor v d p β Q b) (h : ∀ i, u (off+i) = v i) (j : ℕ) :
    decode u (formTerm d p off j) = form β Q (u j) (readW u s) := by
  rw [formTerm,sum_val,List.map_map,← List.sum_toFinset _ (dom_nodup p),form]
  symm
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun i hi => List.mem_toFinset.mpr ((f.toFrame.dom i).mpr hi)
  · exact fun _ _ _ _ he => Fin.ext he
  · intro l hl
    have hm := List.mem_toFinset.mp hl
    let i : Fin s := ⟨l,f.len ▸ dom_bound hm⟩
    exact ⟨i,(f.toFrame.dom i).mp hm,rfl⟩
  · intro i _
    rw [Function.comp_apply,mul_val,f.toArraySpec.eval h]
    rfl

def atZero (d : Datum) (p : Pattern) (off j : ℕ) :=
  both (onOrbit d p off) (equal (formTerm d p off j) (real (.lit 0)))

lemma zero_spec (f : Anchor v d p β Q b) (h : ∀ i, u (off+i) = v i) (j : ℕ) :
    evalFormula u (atZero d p off j) ↔ readW u s ∈ fibre d β Q b (u j) := by
  rw [atZero,both_spec,onOrbit_spec f h,equal_spec,formTerm_spec f h,
    real_val,Term.val,Int.cast_zero,Complex.ofReal_zero]
  rfl

def nearTest (p : Pattern) (j : ℕ) := allOf (idx p) fun i =>
  let a := w i
  let c := pair (2*p.length + 2*i)
  Encode.lt (norm2 (sub a.1 c.1, sub a.2 c.2)) (square (.var j))

lemma near_spec (f : Anchor v d p β Q b) {t : ℕ → ℝ} (h : ∀ i, u (2*p.length+i) = t i)
    (j : ℕ) (hj : 0 < u j) :
    evalFormula u (nearTest p j) ↔ ‖readW u s - readW t s‖ < u j := by
  rw [nearTest,idx_all f.len,pi_norm_lt_iff hj]
  refine forall_congr' fun i => ?_
  let a := w i
  let c := pair (2*p.length + 2*i)
  have e : decode u (sub a.1 c.1,sub a.2 c.2) = (readW u s - readW t s) i := by
    rw [Pi.sub_apply,readW,readW,w,← shift_pair h]
    apply Complex.ext <;> simp [a,c,w,decode,sub,val_plus,val_minus,sub_eq_add_neg]
  rw [lt_spec,norm_val,e,square,val_times,Term.val,← sq,sq_lt_sq₀ (norm_nonneg _) hj.le]

end Row31.Ladder
end
end

-- SOURCE row31_charts.Reflection
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum} {b : Fin s}
    {v u : ℕ → ℝ} {p : Pattern} {off : ℕ}

lemma block {s : ℕ} {p : Pattern} (hl : p.length = s) (t : ℕ → ℝ) (a : Formula)
    (P : (Fin s → ℂ) → Prop)
    (h : ∀ u, (∀ i, u (2*p.length+i) = t i) → (evalFormula u a ↔ P (readW u s))) :
    evalFormula t (Encode.bind (2*p.length) a) ↔ ∃ z, P z := by
  rw [bind_spec]
  constructor
  · rintro ⟨u,hu,ha⟩
    exact ⟨_,(h u hu).mp ha⟩
  · rintro ⟨z,hz⟩
    obtain ⟨u,hu,he⟩ := fill_w z t
    rw [← hl] at hu
    exact ⟨u,hu,(h u hu).mpr (by rw [show readW u s = z from funext he]; exact hz)⟩

def zerosAt (d : Datum) (p : Pattern) :=
  let l := 2*p.length
  Encode.bind l (atZero d p (l+1) l)

theorem zerosAt_spec (f : Anchor v d p β Q b) (x : ℝ) :
    evalFormula (push x v) (zerosAt d p) ↔ (fibre d β Q b x).Nonempty := by
  apply block f.len (push x v) _ (fun z => z ∈ fibre d β Q b x)
  intro u hu
  have ht (i : ℕ) : u (2*p.length+1+i) = v i := by
    rw [Nat.add_assoc,add_comm 1 i,hu]; rfl
  rw [zero_spec f ht,show u (2*p.length) = x from hu 0]

def closeZero (d : Datum) (p : Pattern) :=
  let l := 2*p.length
  Encode.bind l (both (atZero d p (l+(l+3)) (l+(l+2))) (nearTest p (l+(l+1))))

def farTest (d : Datum) (p : Pattern) :=
  let l := 2*p.length
  Encode.bind l (both (onOrbit d p (l+3))
    (both (Encode.le (norm2 (formTerm d p (l+3) (l+2))) (square (.var l)))
      (.neg (closeZero d p))))

lemma offset {l : ℕ} {x δ y : ℝ} (h : ∀ i, u (l+i) = push y (push δ (push x v)) i) :
    (∀ i, u (l+3+i) = v i) ∧ u (l+2) = x ∧ u (l+1) = δ ∧ u l = y := by
  refine ⟨fun i => ?_,h 2,h 1,h 0⟩
  rw [Nat.add_assoc,add_comm 3 i,h]; rfl

lemma closeZero_spec (f : Anchor v d p β Q b) {x δ y : ℝ} (hδ : 0 < δ)
    (h : ∀ i, u (2*p.length+i) = push y (push δ (push x v)) i) :
    evalFormula u (closeZero d p) ↔ ∃ z ∈ fibre d β Q b x, ‖z - readW u s‖ < δ := by
  obtain ⟨ht,hx,hd,_⟩ := offset h
  apply block f.len u _ (fun z => z ∈ fibre d β Q b x ∧ ‖z - readW u s‖ < δ)
  intro r hr
  have h' (i : ℕ) : r (2*p.length+(2*p.length+3)+i) = v i := by
    rw [Nat.add_assoc,hr,ht]
  have he : 0 < r (2*p.length+(2*p.length+1)) := by rwa [hr,hd]
  rw [both_spec,zero_spec f h',near_spec f hr _ he,hr,hr,hx,hd]

theorem farTest_spec (f : Anchor v d p β Q b) (x : ℝ) {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    evalFormula (push y (push δ (push x v))) (farTest d p) ↔ Far d β Q b x δ y := by
  apply block f.len _ _ (fun w => w ∈ orbit d β b ∧ ‖form β Q x w‖ ≤ y ∧
    ∀ z ∈ fibre d β Q b x, δ ≤ ‖z - w‖)
  intro u h
  obtain ⟨ht,hx,_,he⟩ := offset h
  rw [both_spec,onOrbit_spec f ht,both_spec,le_spec,norm_val,formTerm_spec f ht,
    hx,square,val_times,Term.val,he,← sq,sq_le_sq₀ (norm_nonneg _) hy.le,
    evalFormula,closeZero_spec f hδ h]
  simp only [not_exists,not_and,not_lt]

def powTerm (a : Term) (n : ℕ) := Nat.repeat (times a) n (.lit 1)

lemma powTerm_val (a : Term) (n : ℕ) (v : ℕ → ℝ) : (powTerm a n).val v = a.val v ^ n := by
  induction n with
  | zero => change ((1 : ℤ) : ℝ) = _; rw [Int.cast_one,pow_zero]
  | succ n ih =>
    change (times a (powTerm a n)).val v = _
    rw [val_times,ih,pow_succ']

/-- The inner formula has free slots y, δ, x in that order. -/
def good (d : Datum) (p : Pattern) (n : ℕ) : Formula :=
  .neg (.ex (.ex (.ex (both (Encode.le (number n) (.var 2)) (both (.pos (.var 1))
    (both (Encode.le (times (.var 1) (powTerm (.var 2) n)) (.lit 1))
      (both (Encode.eq (.var 0) (powTerm (.var 1) n)) (farTest d p))))))))

theorem good_spec (f : Anchor v d p β Q b) (n : ℕ) :
    evalFormula v (good d p n) ↔ Control d β Q b n := by
  unfold good
  simp only [evalFormula,both_spec,le_spec,eq_spec,powTerm_val,val_times,number,Term.val,
    Int.cast_one,Int.cast_natCast]
  constructor
  · intro h x δ hx hd hs hf
    exact h ⟨x,δ,δ^n,hx,hd,hs,rfl,(farTest_spec f x hd (pow_pos hd n)).mpr hf⟩
  · rintro hc ⟨x,δ,y,hx,hd,hs,hy,hf⟩
    change y = δ^n at hy
    subst y
    exact hc x δ hx hd hs ((farTest_spec f x hd (pow_pos hd n)).mp hf)

theorem good_eventually (f : Anchor v d p β Q b) :
    ∀ᶠ n in atTop, evalFormula v (good d p n) := by
  have h (x δ : ℝ) (hd : 0 < δ) := far_limit f.presented f.dom x δ hd
  obtain ⟨N,hN⟩ := modulus v (farTest d p) (fun x δ hd => by
    obtain ⟨r,hr,h'⟩ := h x δ hd
    exact ⟨r,hr,fun y hy hl hv => h' y hy hl ((farTest_spec f x hd hy).mp hv)⟩)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (good_spec f n).mpr
  intro x δ hx hd hs hf
  exact hN n hn x δ hx hd hs ((farTest_spec f x hd (pow_pos hd n)).mpr hf)

end Row31.Ladder
end
end

-- SOURCE row31_charts.Decision
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum} {b : Fin s}
    {v u : ℕ → ℝ} {p : Pattern} {off : ℕ}

/-- A real one-variable query stabilizes. The cutoff will be found by
testing the two alternatives, without computing any roots in ℝ. -/
lemma stable_qf (p : QF) (v : ℕ → ℝ) :
    ∃ b : Bool, ∀ᶠ x : ℝ in atTop, p.eval (push x v) = b := by
  induction p with
  | flag b => exact ⟨b,Eventually.of_forall fun _ => rfl⟩
  | atom t s =>
    let q := Sym.read v (Sym.expand t)
    obtain ⟨a,ha⟩ := q.roots.toFinset.finite_toSet.bddAbove
    refine ⟨signOf q.leadingCoeff == s,?_⟩
    filter_upwards [eventually_gt_atTop a] with x hx
    rw [QF.eval,show t.val (push x v) = q.eval x from (Sym.read_expand _ _ _).symm]
    apply congrArg (fun z => z == s)
    apply right_sign
    by_cases hq : q = 0
    · exact .inl hq
    · exact .inr fun y hy => lt_of_le_of_lt
        (ha (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hy))) hx
  | flip a h =>
    obtain ⟨b,hb⟩ := h
    exact ⟨!b,hb.mono fun _ he => by rw [QF.eval,he]⟩
  | both a c ha hc =>
    obtain ⟨b,hb⟩ := ha
    obtain ⟨e,he⟩ := hc
    exact ⟨b && e,(hb.and he).mono fun _ h => by rw [QF.eval,h.1,h.2]⟩
  | either a c ha hc =>
    obtain ⟨b,hb⟩ := ha
    obtain ⟨e,he⟩ := hc
    exact ⟨b || e,(hb.and he).mono fun _ h => by rw [QF.eval,h.1,h.2]⟩

def tailTest (d : Datum) (p : Pattern) (n : ℕ) (live : Bool) : Formula :=
  universal 1 (implies (Encode.le (number n) (.var 0))
    (bif live then zerosAt d p else .neg (zerosAt d p)))

def Tail (d : Datum) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s) (n : ℕ) (live : Bool) :=
  ∀ x : ℝ, (n : ℝ) ≤ x → ((fibre d β Q b x).Nonempty ↔ live = true)

lemma tailTest_spec (f : Anchor v d p β Q b) (n : ℕ) (l : Bool) :
    evalFormula v (tailTest d p n l) ↔ Tail d β Q b n l := by
  have aux (x : ℝ) :
      evalFormula (push x v) (implies (Encode.le (number n) (.var 0))
        (bif l then zerosAt d p else .neg (zerosAt d p))) ↔
        ((n : ℝ) ≤ x → ((fibre d β Q b x).Nonempty ↔ l = true)) := by
    rw [implies_spec,le_spec,number,Term.val,Term.val,Int.cast_natCast]
    change ((n : ℝ) ≤ x → _) ↔ _
    cases l <;> simp only [Bool.cond_false,Bool.cond_true,evalFormula,zerosAt_spec f,
      Bool.false_eq_true,iff_false,iff_true]
  rw [tailTest,universal_spec]
  constructor
  · exact fun h x => (aux x).mp (h (push x v) fun i => by rw [add_comm]; rfl)
  · intro h u hu
    have he : u = push (u 0) v := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (congrArg u (Nat.add_comm i 1)).trans (hu i)
    rw [he]
    exact (aux _).mpr (h _)

def branch (d : Datum) (l : Bool) (n : ℕ) :=
  !(checkAll (fun d n p =>
    .neg (both (reference d p) (both (good d p n) (tailTest d p n l)))) d n)

def Witness (d : Datum) (l : Bool) (n : ℕ) :=
  ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s), Presented d β Q ∧
    b ∈ dominantIndices β ∧ Control d β Q b n ∧ Tail d β Q b n l

theorem branch_iff (hg : CheckP5.guard d) (l : Bool) (n : ℕ) :
    branch d l n = true ↔ Witness d l n := by
  rw [branch,Bool.not_eq_true',← Bool.not_eq_true,checkAll_iff]
  constructor
  · intro ht
    push Not at ht
    obtain ⟨p,hp,v,_,ha,ht⟩ := ht
    have a := unpack_spec v d.1.1.length p
    have f := make_frame a hp ((checks_iff a).mp ha)
    have h := presented_iff.mpr ⟨hg,f.sample⟩
    rw [evalFormula,not_not,both_spec,reference_spec f h,both_spec] at ht
    obtain ⟨⟨b,hb⟩,hc,he⟩ := ht
    exact ⟨_,_,_,b,h,hb.dom,(good_spec hb n).mp hc,(tailTest_spec hb _ _).mp he⟩
  · rintro ⟨s,β,Q,b,h,hb,hc,he⟩ hn
    obtain ⟨v,hv,f,hi⟩ := pack (sampled h) (β b)⁻¹
    have a : Anchor v d (profile β Q) β Q b := ⟨f,h,hb,hi⟩
    exact hn _ (sample_shape f.sample) v hv f.presentation
      ⟨(reference_spec f h).mpr ⟨b,a⟩,(good_spec a _).mpr hc,(tailTest_spec a _ _).mpr he⟩

theorem witness_exists (hg : CheckP5.guard d) : ∃ n : ℕ, ∃ l, Witness d l (n+1) := by
  obtain ⟨s,β,Q,h⟩ := (CheckP5.guard_iff d).mp hg
  have hne : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp (sampled h).1
  obtain ⟨b,hb,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => ‖β i‖₊)
  have hi : b ∈ dominantIndices β :=
    Finset.mem_filter.mpr ⟨hb,congrArg (fun x : NNReal => (x : ℝ)) he.symm⟩
  obtain ⟨v,_,f,hv⟩ := pack (sampled h) (β b)⁻¹
  have a : Anchor v d (profile β Q) β Q b := ⟨f,h,hi,hv⟩
  obtain ⟨l,hl⟩ := stable_qf (Sym.eliminate (zerosAt d (profile β Q))) v
  obtain ⟨x,hx⟩ := eventually_atTop.1 hl
  obtain ⟨m,hm⟩ := exists_nat_gt x
  obtain ⟨n,hn,hg'⟩ := ((eventually_gt_atTop m).and (good_eventually a)).exists
  have hp : 0 < n := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨k,l,s,β,Q,b,h,hi,(good_spec a _).mp hg',fun y hy => ?_⟩
  have hh := hm.le.trans ((Nat.cast_le.mpr hn.le).trans hy)
  rw [← zerosAt_spec a,← Sym.eliminate_spec (Sym.cells_of_kernels Sym.kernels_proved),hx y hh]

end Row31.Ladder
end
end

-- SOURCE row31_charts.SearchCode
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


instance prog_reference : Prog reference := by unfold reference; code_proof
instance prog_ratio : Prog ratio := by
  unfold ratio
  simp only [← Bool.cond_decide,d_mem]
  code_proof
instance prog_onOrbit : Prog onOrbit := by unfold onOrbit; code_proof
instance prog_formTerm : Prog formTerm := by unfold formTerm; code_proof
instance prog_atZero : Prog atZero := by unfold atZero; code_proof
instance prog_square : Prog square := by unfold square; code_proof
instance prog_nearTest : Prog nearTest := by unfold nearTest; code_proof
instance prog_zerosAt : Prog zerosAt := by unfold zerosAt; code_proof
instance prog_closeZero : Prog closeZero := by unfold closeZero; code_proof
instance prog_farTest : Prog farTest := by unfold farTest; code_proof
instance prog_powTerm : Prog powTerm := by unfold powTerm; code_proof
instance prog_good : Prog good := by unfold good; code_proof
instance prog_tailTest : Prog tailTest := by unfold tailTest; code_proof
instance prog_all : Prog checkAll := by
  unfold checkAll
  simp only [← Bool.cond_decide,d_eq]
  code_proof
instance prog_branch : Prog branch := by unfold branch; code_proof
instance prog_valid : Prog Phase.valid := fromComp valid_comp

def trial (d : Datum) (n : ℕ) : Bool :=
  bif Phase.valid d then branch d false (n+1) || branch d true (n+1) else true

theorem trial_comp : Computable₂ trial := by
  apply toComp₂
  unfold trial
  code_proof

theorem trial_total (d : Datum) : ∃ n, trial d n = true := by
  cases hv : Phase.valid d with
  | false => exact ⟨0,by simp [trial,hv]⟩
  | true =>
    have hg := (valid_iff d).mp hv
    obtain ⟨n,l,h⟩ := witness_exists hg
    refine ⟨n,?_⟩
    rw [trial,hv,Bool.cond_true,Bool.or_eq_true]
    cases l
    · exact .inl ((branch_iff hg _ _).mpr h)
    · exact .inr ((branch_iff hg _ _).mpr h)

def exponent (d : Datum) : ℕ := Nat.find (trial_total d) + 1

theorem exponent_comp : Computable exponent :=
  Primrec.succ.to_comp.comp (least_comp trial_comp trial_total)

def live (d : Datum) : Bool := Phase.valid d && !(branch d false (exponent d))

theorem live_comp : Computable live := by
  have : Prog exponent := fromComp exponent_comp
  apply toComp
  unfold live
  code_proof

theorem exponent_spec {d : Datum} (hg : CheckP5.guard d) :
    Witness d (live d) (exponent d) := by
  have hv := (valid_iff d).mpr hg
  have h := Nat.find_spec (trial_total d)
  rw [trial,hv,Bool.cond_true,Bool.or_eq_true] at h
  by_cases hb : branch d false (exponent d) = true
  · simpa only [live,hv,hb,Bool.not_true,Bool.true_and] using (branch_iff hg false _).mp hb
  · have hl : live d = true := by simp [live,hv,Bool.eq_false_iff.mpr hb]
    rw [hl]
    exact (branch_iff hg true _).mp (h.resolve_left hb)

lemma live_spec {d : Datum} (hl : live d = true) : Witness d true (exponent d) := by
  have hv := (Bool.and_eq_true _ _).mp hl
  rw [← hl]
  exact exponent_spec ((valid_iff d).mp hv.1)

end Row31.Ladder
end
end

-- SOURCE row31_charts.Seed
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}

def price (d : Datum) : ℕ := cut d (exponent d)

theorem price_computable : Computable price := cut_comp.comp Computable.id exponent_comp

lemma price_ge (d : Datum) : exponent d ≤ price d := by unfold price cut; omega
lemma price_pos (d : Datum) : 0 < price d := (Nat.succ_pos _).trans_le (price_ge d)

def Small (d : Datum) (m : ℕ) : Prop :=
  price d < m ∧ ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    Presented d β Q ∧ |dominantPart β Q m m| ≤ (dominantModulus β / sep (scale d))^m

lemma same_radius {t : ℕ} {γ : Fin t → ℂ} {R : Fin t → ℂ[X]}
    (h : Presented d β Q) (g : Presented d γ R) : dominantModulus β = dominantModulus γ := by
  obtain ⟨e,he⟩ := same_form h g
  unfold dominantModulus
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rw [(he i).1]
    exact Finset.le_sup (f := fun j => ‖γ j‖₊) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro j _
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← (he i).1]
    exact Finset.le_sup (f := fun a => ‖β a‖₊) (Finset.mem_univ _)

lemma Small.visit {m : ℕ} (hm : Small d m) (h : Presented d β Q)
    {b : Fin s} (hb : b ∈ dominantIndices β) (hc : Control d β Q b (exponent d)) :
    Visit d β Q b (exponent d) m := by
  obtain ⟨hl,_,_,_,g,hg⟩ := hm
  apply late_visit h hb (Nat.succ_pos _) hc hl
  rwa [part_eq h g,same_radius h g]

theorem Small.live {m : ℕ} (hm : Small d m) : live d = true := by
  obtain ⟨_,_,_,hp,_⟩ := hm.2
  obtain ⟨_,_,_,b,h,hb,hc,ht⟩ := exponent_spec (presented_iff.mp hp).1
  obtain ⟨z,hz,_⟩ := hm.visit h hb hc
  exact (ht m (Nat.cast_le.mpr ((price_ge d).trans hm.1.le))).mp ⟨z,hz⟩

/-- The same presentation and reference work for every late visit.
The displayed strict bound has nth power sep(T)^(-m), n > 0. -/
theorem persistent (hl : live d = true) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : Fin s), Presented d β Q ∧
      b ∈ dominantIndices β ∧
      (∀ x : ℝ, (exponent d : ℝ) ≤ x → (fibre d β Q b x).Nonempty) ∧
      ∀ m, Small d m → Visit d β Q b (exponent d) m := by
  obtain ⟨s,β,Q,b,h,hb,hc,ht⟩ := live_spec hl
  exact ⟨s,β,Q,b,h,hb,fun x hx => (ht x hx).mpr rfl,fun _ hm => hm.visit h hb hc⟩

def seedWith (roots : Datum → List ℕ) (d : Datum) : Seed :=
  ((price d,scale d),bif live d then roots d else [])

theorem seedWith_comp {roots : Datum → List ℕ} (hr : Computable roots) :
    Computable (seedWith roots) :=
  (price_computable.pair scale_comp).pair (Computable.cond live_comp hr (Computable.const []))

theorem seedWith_spec {roots : Datum → List ℕ} {valid : ℕ → Prop} {hit : ℕ → ℕ → Prop}
    (hr : ∀ d, live d = true → ∀ j ∈ roots d, valid j)
    (hc : ∀ d m, Small d m → ∃ j ∈ roots d, hit j m) :
    SeedSpec (seedWith roots) valid hit := by
  constructor
  · intro d j hj
    cases hl : live d with
    | false => simp [seedWith,hl] at hj
    | true => exact hr d hl j (by simpa [seedWith,hl] using hj)
  · intro d s β Q h
    have hp : d.1.1.length * scale d ≤ price d := by unfold price cut; omega
    refine ⟨_,gap_spec h hp,?_⟩
    intro m hm he
    have hs : Small d m := ⟨hm,s,β,Q,h,he⟩
    simpa only [seedWith,hs.live,Bool.cond_true] using hc d m hs

def seed := seedWith (fun d => [Encodable.encode d])

theorem seed_comp : Computable seed :=
  seedWith_comp (Computable.list_cons.comp Computable.encode (Computable.const []))

lemma data_roundtrip (d : Datum) : readData (Encodable.encode d) = d := by
  unfold readData
  rw [Encodable.encodek]; rfl

theorem seed_spec : SeedSpec seed (fun j => live (readData j) = true)
    (fun j => Small (readData j)) := by
  apply seedWith_spec
  · intro d hl j hj
    rw [List.mem_singleton.mp hj,data_roundtrip]; exact hl
  · intro d m hm
    exact ⟨_,List.mem_singleton_self _,by rw [data_roundtrip]; exact hm⟩

theorem zero_covered (h : Presented d β Q) {m : ℕ} (hm : price d < m)
    (hz : dominantPart β Q m m = 0) :
    Encodable.encode d ∈ (seed d).2 ∧ Small d m := by
  have hr := rho_pos (sampled h).1 (sampled h).2.2.1
  have hw := div_pos hr (sep_pos (scale d))
  have hs : Small d m := ⟨hm,s,β,Q,h,by rw [hz,abs_zero]; exact (pow_pos hw _).le⟩
  exact ⟨by simp [seed,seedWith,hs.live],hs⟩

end Row31.Ladder
end
end

-- SOURCE row31_charts.Integral
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology

open SkolemPositivity.Arithmetic.Roth.Subspace

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum} {b : Fin s}
    {v u : ℕ → ℝ} {p : Pattern} {off : ℕ}

/-- In the absence of lower-modulus rows it suffices to cover exact
integer zeros. This is stronger than testing for smallness alone. -/
def Restricted (d : Datum) (m : ℕ) : Prop :=
  Small d m ∧ ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    Presented d β Q → subIndices β = ∅ → value d m = 0

theorem exact_value (h : Presented d β Q) (he : subIndices β = ∅) (m : ℕ) :
    dominantPart β Q m m = (value d m : ℝ) := by
  have hd : dominantIndices β = Finset.univ :=
    Finset.eq_univ_of_forall fun i => by
      by_contra hn
      have : i ∈ subIndices β := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
      rw [he] at this
      exact Finset.notMem_empty _ this
  obtain ⟨k,H,a,u,r,hu,_,rfl,hf,_⟩ := h
  rw [dominantPart,hd,value_dataOf hu.1,← Complex.intCast_re,hf.2.2.2]
  simp only [expPolySum,Complex.ofReal_natCast]

theorem restrict_gap (h : Presented d β Q) :
    ∃ w : ℝ, Gap β Q (price d,scale d) w ∧
      ∀ m : ℕ, price d < m → |dominantPart β Q m m| ≤ w^m → Restricted d m := by
  let r := dominantModulus β / sep (scale d)
  have hg : Gap β Q (price d,scale d) r :=
    gap_spec h (by unfold price cut; omega)
  by_cases he : ∃ (t : ℕ) (γ : Fin t → ℂ) (R : Fin t → ℂ[X]), Presented d γ R ∧ subIndices γ = ∅
  · obtain ⟨t,γ,R,hg',he⟩ := he
    have hs : subIndices β = ∅ := by
      obtain ⟨e,he'⟩ := same_form h hg'
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hm : e i ∈ subIndices γ := by
        simpa only [subIndices,dominantIndices,Finset.mem_sdiff,Finset.mem_filter,
          Finset.mem_univ,(he' i).1,same_radius h hg'] using hi
      rw [he] at hm
      exact Finset.notMem_empty _ hm
    let w := min r (1/2)
    have hw : 0 < w := lt_min hg.1 (by norm_num)
    refine ⟨w,⟨hw,lt_of_le_of_lt (min_le_left _ _) hg.2.1,hg.2.2.1,?_⟩,?_⟩
    · simp [hs]
    intro m hm hl
    refine ⟨⟨hm,s,β,Q,h,hl.trans (pow_le_pow_left₀ hw.le (min_le_left _ _) _)⟩,
      fun _ _ _ _ _ => ?_⟩
    rw [exact_value h hs] at hl
    have hv : w < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hz := hl.trans_lt (pow_lt_one₀ hw.le hv ((price_pos d).trans hm).ne')
    by_contra hn
    have ha := abs_pos.mpr hn
    have hb : (1 : ℤ) ≤ |value d m| := by omega
    exact hz.not_ge (by exact_mod_cast hb)
  · exact ⟨r,hg,fun m hm hv => ⟨⟨hm,s,β,Q,h,hv⟩,fun t γ R hγ hR =>
      (he ⟨t,γ,R,hγ,hR⟩).elim⟩⟩

/-- A single dominant base never goes to geometry, even with arbitrarily
many lower-modulus rows. The polynomial may have earlier real zeros. -/
theorem singleton_clear (h : Presented d β Q) (hs : dominantIndices β = {b}) :
    live d = false := by
  apply Bool.eq_false_iff.mpr
  intro hl
  obtain ⟨_,γ,R,c,g,_,ht,_⟩ := persistent hl
  obtain ⟨e,he⟩ := same_form h g
  have hd : dominantIndices γ = {e b} := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Finset.mem_singleton,e.injective.eq_iff,← Finset.mem_singleton,← hs]
    simp only [dominantIndices,Finset.mem_filter,Finset.mem_univ,(he j).1,same_radius h g]
  have hr : R (e b) ≠ 0 := (sampled g).2.2.2.1 _
  obtain ⟨M,hM⟩ := ((R (e b)).roots.toFinset.finite_toSet.image Complex.re).bddAbove
  let x : ℝ := max (exponent d : ℝ) (M+1)
  obtain ⟨z,hz,hf⟩ := ht x (le_max_left _ _)
  have hn : z (e b) ≠ 0 := norm_ne_zero_iff.mp ((hz.1 _).trans_ne one_ne_zero)
  rw [form,hd,Finset.sum_singleton] at hf
  have hx : (x : ℂ) ∈ (R (e b)).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hr).mpr ((mul_eq_zero.mp hf).resolve_right hn))
  have : x ≤ M := hM ⟨_,hx,Complex.ofReal_re _⟩
  exact (lt_add_one M).not_ge ((le_max_right _ _).trans this)

theorem excluded {d : Datum} (h : ¬ CheckP5.guard d) : (seed d).2 = [] := by
  have hv := Bool.eq_false_iff.mpr (mt (valid_iff d).mp h)
  simp [seed,seedWith,live,hv]

end Row31.Ladder
end
end

-- SOURCE row31_charts.Narrow
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum} {k l m : ℕ}

/-- A late visit at a scale forced by a lower row, or an exact zero.
No real-valued tolerance has to be guessed in this predicate. -/
def Narrow (d : Datum) (k m : ℕ) : Prop :=
  Restricted d m ∧ ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    Presented d β Q ∧ (dominantPart β Q m m = 0 ∨
      ∃ i ∈ subIndices β, |dominantPart β Q m m| ≤ (‖β i‖ * sep k)^m)

lemma sep_anti (h : k ≤ l) : sep l ≤ sep k :=
  add_le_add_right (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)) _

lemma Narrow.anti (h : k ≤ l) (hn : Narrow d l m) : Narrow d k m := by
  obtain ⟨hr,s,β,Q,hp,he⟩ := hn
  refine ⟨hr,s,β,Q,hp,he.imp_right ?_⟩
  rintro ⟨i,hi,hi'⟩
  exact ⟨i,hi,hi'.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sep_pos _).le)
    (mul_le_mul_of_nonneg_left (sep_anti h) (norm_nonneg _)) m)⟩

theorem narrow_gap (h : Presented d β Q) (hk : scale d ≤ k) :
    ∃ w : ℝ, Gap β Q (price d,k) w ∧
      ∀ m : ℕ, price d < m → |dominantPart β Q m m| ≤ w^m → Narrow d k m := by
  obtain ⟨w,hw,hc⟩ := restrict_gap h
  have ha (i) (hi : i ∈ subIndices β) : ‖β i‖ * sep k ≤ w :=
    (mul_le_mul_of_nonneg_left (sep_anti hk) (norm_nonneg _)).trans (hw.2.2.2 _ hi)
  by_cases he : (subIndices β).Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (subIndices β) (fun j => ‖β j‖) he
    have hp := mul_pos (norm_pos_iff.mpr ((sampled h).2.2.1 i)) (sep_pos k)
    have hu := ha i hi
    refine ⟨_,⟨hp,hu.trans_lt hw.2.1,hw.2.2.1,fun j hj =>
      mul_le_mul_of_nonneg_right (hm j hj) (sep_pos _).le⟩,fun m hl hs => ?_⟩
    exact ⟨hc m hl (hs.trans (pow_le_pow_left₀ hp.le hu m)),s,β,Q,h,.inr ⟨i,hi,hs⟩⟩
  · have hz := Finset.not_nonempty_iff_eq_empty.mp he
    refine ⟨w,⟨hw.1,hw.2.1,hw.2.2.1,ha⟩,fun m hl hs => ?_⟩
    have hr := hc m hl hs
    exact ⟨hr,s,β,Q,h,.inl (by rw [exact_value h hz,hr.2 _ _ _ h hz,Int.cast_zero])⟩

/-- The same integer controls the cutoff and the relative gap. The
only quantified output of the algorithm is one natural per datum. -/
def Separation : Prop :=
  ∃ B : Datum → ℕ, Computable B ∧ ∀ d m, B d < m → ¬ Narrow d (B d) m

end Row31.Ladder
end
end

-- SOURCE row31_charts.Test
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v : ℕ → ℝ} {p : Pattern}

/-- Only finite, algebraic operations occur in the remaining test. -/
def Threat (d : Datum) (k m : ℕ) : Prop :=
  ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Presented d β Q ∧
    (dominantPart β Q m m = 0 ∨
      ∃ i ∈ subIndices β, |dominantPart β Q m m| ≤ (‖β i‖ * sep k)^m)

def topTerm (d : Datum) (m : ℕ) (p : Pattern) : Term :=
  (Encode.sum ((dom p).map fun i => mul (poly d.1.1.length 0 p i (number m))
    (power (base d.1.1.length 0 i) m))).1

theorem top_val (f : Frame v d p β Q) (m : ℕ) :
    (topTerm d m p).val v = dominantPart β Q m m := by
  unfold topTerm dominantPart
  change (decode v _).re = _
  congr 1
  rw [sum_val,List.map_map,← List.sum_toFinset _ (dom_nodup p)]
  symm
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun i hi => List.mem_toFinset.mpr ((f.dom i).mpr hi)
  · exact fun _ _ _ _ he => Fin.ext he
  · intro l hl
    let i : Fin s := ⟨l,f.len ▸ dom_bound (List.mem_toFinset.mp hl)⟩
    exact ⟨i,(f.dom i).mp (List.mem_toFinset.mp hl),rfl⟩
  · intro i _
    simp [mul_val,power_val,f.bases,f.toArraySpec.eval (off := 0) (u := v)
      (fun j => by simp),number,Term.val]

def compareTerm (d : Datum) (k m : ℕ) (p : Pattern) (i : ℕ) :=
  Encode.le (times (square (topTerm d m p)) (powTerm (square (number (k+1))) m))
    (powTerm (times (norm2 (base d.1.1.length 0 i)) (square (number (k+2)))) m)

lemma test_le (a b : ℝ) (hb : 0 ≤ b) (k m : ℕ) :
    a^2 * (((k : ℝ)+1)^2)^m ≤ (b^2*((k : ℝ)+2)^2)^m ↔ |a| ≤ (b * sep k)^m := by
  have he : sep k = ((k : ℝ)+2)/((k : ℝ)+1) := by unfold sep; field_simp; ring
  rw [he,← mul_div_assoc,div_pow,le_div_iff₀ (by positivity),
    ← mul_pow,pow_right_comm ((k : ℝ)+1) 2 m,pow_right_comm (b*((k : ℝ)+2)) 2 m,
    ← sq_abs a,← mul_pow,sq_le_sq₀ (by positivity) (by positivity)]

lemma compare_spec (f : Frame v d p β Q) (k m : ℕ) (i : Fin s) :
    evalFormula v (compareTerm d k m p i) ↔
      |dominantPart β Q m m| ≤ (‖β i‖ * sep k)^m := by
  have he (a : Term) : (square a).val v = (a.val v)^2 := by rw [square,val_times,sq]
  have hnum (j : ℕ) : (number j).val v = (j : ℝ) := by simp [number,Term.val]
  simp only [compareTerm,le_spec,val_times,powTerm_val,he,top_val f,norm_val,f.bases,
    hnum,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact test_le _ _ (norm_nonneg (β i)) k m

def clearTerm (k : ℕ) (d : Datum) (m : ℕ) (p : Pattern) :=
  both (.neg (.zero (topTerm d m p))) (allOf (idx p) fun i =>
    if i ∈ dom p then ok else .neg (compareTerm d k m p i))

theorem clear_spec (f : Frame v d p β Q) (k m : ℕ) :
    evalFormula v (clearTerm k d m p) ↔
      ¬(dominantPart β Q m m = 0 ∨
        ∃ i ∈ subIndices β, |dominantPart β Q m m| ≤ (‖β i‖ * sep k)^m) := by
  rw [clearTerm,both_spec,evalFormula,evalFormula,top_val f,idx_all f.len,
    not_or,not_exists]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases hi : i ∈ dominantIndices β
  · simp [(f.dom i).mpr hi,ok,evalFormula,Term.val,subIndices,hi]
  · simp only [mt (f.dom i).mp hi,↓reduceIte,evalFormula,compare_spec f,subIndices,
      Finset.mem_sdiff,Finset.mem_univ,hi,not_false_eq_true,true_and]

def test (d : Datum) (z : ℕ × ℕ) := Phase.valid d && !(checkAll (clearTerm z.1) d z.2)

theorem test_comp : Computable₂ test := by
  have : Prog topTerm := by unfold topTerm; code_proof
  have : Prog compareTerm := by unfold compareTerm; code_proof
  have : Prog clearTerm := by
    unfold clearTerm ok
    simp only [← Bool.cond_decide,d_mem]
    code_proof
  apply toComp₂
  unfold test
  code_proof

theorem test_iff (d : Datum) (k m : ℕ) : test d (k,m) = true ↔ Threat d k m := by
  rw [test,Bool.and_eq_true,valid_iff,Bool.not_eq_true',← Bool.not_eq_true,checkAll_iff]
  constructor
  · rintro ⟨hg,hn⟩
    push Not at hn
    obtain ⟨p,hp,v,_,ha,ht⟩ := hn
    have a := unpack_spec v d.1.1.length p
    have f := make_frame a hp ((checks_iff a).mp ha)
    exact ⟨_,_,_,presented_iff.mpr ⟨hg,f.sample⟩,not_not.mp (mt (clear_spec f k m).mpr ht)⟩
  · rintro ⟨s,β,Q,h,hv⟩
    obtain ⟨v,hv',f,_⟩ := pack (sampled h) 0
    exact ⟨(presented_iff.mp h).1,fun hh =>
      (clear_spec f k m).mp (hh _ (sample_shape f.sample) v hv' f.presentation) hv⟩

end Row31.Ladder
end
end

-- SOURCE row31_charts.Bound
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


variable {d : Datum} {k m : ℕ}

theorem Threat.narrow (h : Threat d k m) (hk : scale d ≤ k) (hm : price d < m) :
    Narrow d k m := by
  obtain ⟨s,β,Q,g,hv⟩ := h
  obtain ⟨w,hw,hc⟩ := narrow_gap g hk
  apply hc m hm
  rcases hv with hz | ⟨i,hi,he⟩
  · rw [hz,abs_zero]; exact (pow_pos hw.1 _).le
  · exact he.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sep_pos _).le)
      (hw.2.2.2 i hi) m)

theorem test_mono {l : ℕ} (h : k ≤ l) (ht : test d (l,m) = true) :
    test d (k,m) = true := by
  obtain ⟨s,β,Q,g,hv⟩ := (test_iff d l m).mp ht
  apply (test_iff d k m).mpr
  refine ⟨s,β,Q,g,hv.imp_right ?_⟩
  rintro ⟨i,hi,hi'⟩
  exact ⟨i,hi,hi'.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sep_pos _).le)
    (mul_le_mul_of_nonneg_left (sep_anti h) (norm_nonneg _)) m)⟩

/-- One open uniform bound. The matrix has a certified decision procedure,
and contains no number field, geometric object, or externally supplied code. -/
def Last : Prop :=
  ∃ B : Datum → ℕ, Computable B ∧ ∀ d m, B d < m → test d (B d,m) = false

theorem separation_iff : Separation ↔ Last := by
  constructor
  · rintro ⟨B,hb,hh⟩
    let G := fun d => max (B d) (max (scale d) (price d))
    refine ⟨G,Primrec.nat_max.to_comp.comp hb
      (Primrec.nat_max.to_comp.comp scale_comp price_computable),?_⟩
    intro d m hm
    apply Bool.eq_false_iff.mpr
    intro ht
    have hk : scale d ≤ G d := (le_max_left _ _).trans (le_max_right _ _)
    have hp : price d ≤ G d := (le_max_right _ _).trans (le_max_right _ _)
    have hu : B d ≤ G d := le_max_left _ _
    exact hh d m (hu.trans_lt hm) (((test_iff _ _ _).mp ht).narrow hk (hp.trans_lt hm) |>.anti hu)
  · rintro ⟨B,hb,hh⟩
    exact ⟨B,hb,fun d m hm hn => Bool.false_ne_true ((hh d m hm).symm.trans
      ((test_iff _ _ _).mpr hn.2))⟩

theorem excluded_test (h : ¬CheckP5.guard d) (z : ℕ × ℕ) : test d z = false := by
  simp [test,Bool.eq_false_iff.mpr (mt (valid_iff d).mp h)]

theorem no_tail_test {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (h : Presented d β Q) (he : subIndices β = ∅) :
    test d (k,m) = true ↔ value d m = 0 := by
  rw [test_iff]
  constructor
  · rintro ⟨_,γ,R,g,hv⟩
    have hz : dominantPart β Q m m = 0 := by
      rw [part_eq h g]
      rcases hv with hz | ⟨j,hj,_⟩
      · exact hz
      obtain ⟨e,he'⟩ := same_form h g
      obtain ⟨i,rfl⟩ := e.surjective j
      have hu : i ∈ subIndices β := by
        simpa only [subIndices,dominantIndices,Finset.mem_sdiff,Finset.mem_filter,
          Finset.mem_univ,(he' i).1,same_radius h g] using hj
      rw [he] at hu
      exact (Finset.notMem_empty _ hu).elim
    rw [exact_value h he] at hz
    exact_mod_cast hz
  · intro hz
    exact ⟨s,β,Q,h,.inl (by rw [exact_value h he,hz,Int.cast_zero])⟩

end Row31.Ladder
end
end

-- SOURCE row31_charts.Pair
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


open SkolemPositivity.Arithmetic.Roth.Subspace
variable {d : Datum} {β : Fin 2 → ℂ} {Q : Fin 2 → ℂ[X]}

theorem ratio_free (h : Presented d β Q) {i j : Fin 2} (hne : i ≠ j) {n : ℤ}
    (he : (β i / β j) ^ n = 1) : n = 0 := by
  by_contra hn
  have hf := isOfFinOrder_iff_zpow_eq_one.mpr ⟨n,hn,he⟩
  obtain ⟨l,hl,he'⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  obtain ⟨_,_,_,_,_,hu,_,_,hq,_⟩ := h
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hq.2.1 j))] at he'
  exact hne (power_injective hu hq hl he')

/-- For equal polynomials the moving fibre contains the opposite
configuration for *either* choice of reference and for every real x. -/
theorem pair_fibre (h : Presented d β Q) (hd : dominantIndices β = Finset.univ)
    (hq : Q 0 = Q 1) (b : Fin 2) (x : ℝ) : (fibre d β Q b x).Nonempty := by
  let z : Fin 2 → ℂ := fun i => if i = b then 1 else -1
  refine ⟨z,⟨fun i => by unfold z; split <;> simp,?_⟩,?_⟩
  · intro e _ he
    have hn := (sampled h).2.2.1
    fin_cases b
    · simp [Walk.mono,Fin.prod_univ_two,phases,hd,div_self (hn 0)] at he
      have hz := ratio_free h (i := 1) (j := 0) (by decide) he
      simp [Walk.mono,Fin.prod_univ_two,z,hz]
    · simp [Walk.mono,Fin.prod_univ_two,phases,hd,div_self (hn 1)] at he
      have hz := ratio_free h (i := 0) (j := 1) (by decide) he
      simp [Walk.mono,Fin.prod_univ_two,z,hz]
  · fin_cases b <;> simp [form,hd,Fin.sum_univ_two,z,hq]

theorem pair_live (h : Presented d β Q) (hd : dominantIndices β = Finset.univ)
    (hq : Q 0 = Q 1) : live d = true := by
  obtain ⟨t,γ,R,b,g,_,_,ht⟩ := exponent_spec (presented_iff.mp h).1
  obtain ⟨e,he⟩ := same_form h g
  have hc : 2 = t := by simpa using Fintype.card_congr e
  subst t
  have hg : dominantIndices γ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    have hh : j ∈ dominantIndices β := by rw [hd]; simp
    simpa only [dominantIndices,Finset.mem_filter,Finset.mem_univ,
      (he j).1,same_radius h g] using hh
  have heq (i : Fin 2) : R i = Q 0 := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [← (he j).2]
    fin_cases j
    · rfl
    · exact hq.symm
  exact (ht _ le_rfl).mp (pair_fibre g hg ((heq 0).trans (heq 1).symm) b _)

theorem pair_test (h : Presented d β Q) (hd : dominantIndices β = Finset.univ)
    (hq : Q 0 = Q 1) (k m : ℕ) :
    test d (k,m) = true ↔ (Q 0).eval (m : ℂ) = 0 := by
  rw [no_tail_test h (by simp [subIndices,hd])]
  have hn : β 0 ^ m + β 1 ^ m ≠ 0 := by
    by_cases hz : m = 0
    · simp [hz]
    intro he
    obtain ⟨_,_,_,_,_,hu,_,_,hf,_⟩ := h
    have hp : β 0 ^ (m*2) = β 1 ^ (m*2) := by
      rw [pow_mul,pow_mul,eq_neg_of_add_eq_zero_left he,neg_sq]
    exact (by decide : (0 : Fin 2) ≠ 1) (power_injective hu hf (n := m*2) (by omega) hp)
  obtain ⟨_,_,_,_,_,hu,_,rfl,hf,_⟩ := h
  rw [value_dataOf hu.1,← Int.cast_eq_zero (α := ℂ),hf.2.2.2,expPolySum,
    Fin.sum_univ_two,← hq,← mul_add,mul_eq_zero,or_iff_left hn]

end Row31.Ladder
end
end

-- SOURCE row31_charts.Coefficients
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v : ℕ → ℝ} {p : Pattern}

def regular (d : Datum) (n : ℕ) (p : Pattern) : Formula :=
  universal 1 (implies (Encode.le (number n) (.var 0)) (allOf (idx p) fun i =>
    nz (poly d.1.1.length 1 p i (.var 0))))

lemma regular_spec (f : Frame v d p β Q) (n : ℕ) :
    evalFormula v (regular d n p) ↔
      ∀ x : ℝ, (n : ℝ) ≤ x → ∀ i, (Q i).eval (x : ℂ) ≠ 0 := by
  rw [regular,universal_spec]
  have aux (u : ℕ → ℝ) (h : ∀ i, u (1+i) = v i) :
      evalFormula u (implies (Encode.le (number n) (.var 0)) (allOf (idx p) fun i =>
        nz (poly d.1.1.length 1 p i (.var 0)))) ↔
      ((n : ℝ) ≤ u 0 → ∀ i, (Q i).eval (u 0 : ℂ) ≠ 0) := by
    rw [implies_spec,le_spec,idx_all f.len]
    simp only [number,Term.val,Int.cast_natCast,nz_spec,f.toArraySpec.eval h]
  constructor
  · exact fun ht x => (aux (push x v) (fun i => by rw [add_comm]; rfl)).mp
      (ht _ (fun i => by rw [add_comm]; rfl))
  · exact fun ht u h => (aux u h).mpr (ht (u 0))

def regularTrial (d : Datum) (n : ℕ) :=
  bif Phase.valid d then checkAll regular d n else true

theorem regular_comp : Computable₂ regularTrial := by
  have : Prog regular := by unfold regular; code_proof
  apply toComp₂
  unfold regularTrial
  code_proof

lemma regular_total (d : Datum) : ∃ n, regularTrial d n = true := by
  cases hv : Phase.valid d with
  | false => exact ⟨0,by simp [regularTrial,hv]⟩
  | true =>
    have hg := (valid_iff d).mp hv
    obtain ⟨s,β,Q,h⟩ := (CheckP5.guard_iff d).mp hg
    have hev : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ x : ℝ, (n : ℝ) ≤ x → (Q i).eval (x : ℂ) ≠ 0 := by
      rw [eventually_all]
      intro i
      obtain ⟨M,hM⟩ := ((Q i).roots.toFinset.finite_toSet.image Complex.re).bddAbove
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop M)]
        with n hn x hx hx'
      have ht : (x : ℂ) ∈ (Q i).roots.toFinset := Multiset.mem_toFinset.mpr
        ((mem_roots ((sampled h).2.2.2.1 i)).mpr hx')
      exact (hn.trans_le hx).not_ge (hM ⟨_,ht,Complex.ofReal_re _⟩)
    obtain ⟨n,hn⟩ := hev.exists
    refine ⟨n,?_⟩
    rw [regularTrial,hv,Bool.cond_true,checkAll_iff]
    intro p hp v _ ha
    have a := unpack_spec v d.1.1.length p
    have f := make_frame a hp ((checks_iff a).mp ha)
    obtain ⟨e,he⟩ := same_form h (presented_iff.mpr ⟨hg,f.sample⟩)
    apply (regular_spec f n).mpr
    intro x hx i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [← (he j).2]
    exact hn j x hx

def regularCut (d : Datum) := Nat.find (regular_total d)

theorem regularCut_comp : Computable regularCut := least_comp regular_comp regular_total

theorem after_regular (g : Presented d β Q) {x : ℝ} (hx : (regularCut d : ℝ) ≤ x)
    (i : Fin s) : (Q i).eval (x : ℂ) ≠ 0 := by
  have hv := (valid_iff d).mpr (presented_iff.mp g).1
  have ht : regularTrial d (regularCut d) = true := Nat.find_spec (regular_total d)
  rw [regularTrial,hv,Bool.cond_true,checkAll_iff] at ht
  obtain ⟨v,hv',f,_⟩ := pack (sampled g) 0
  exact (regular_spec f _).mp (ht _ (sample_shape f.sample) v hv' f.presentation) x hx i

/-- Closed bound on a persistent family, with no EV comparison. -/
theorem pair_clear {γ : Fin 2 → ℂ} {R : Fin 2 → ℂ[X]} (h : Presented d γ R)
    (hd : dominantIndices γ = Finset.univ) (hq : R 0 = R 1)
    (k m : ℕ) (hm : regularCut d ≤ m) : test d (k,m) = false := by
  apply Bool.eq_false_iff.mpr
  exact mt (pair_test h hd hq k m).mp
    (by simpa only [Complex.ofReal_natCast] using after_regular h (Nat.cast_le.mpr hm) 0)

end Row31.Ladder
end
end

-- SOURCE row31_charts.Live
section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


open SkolemPositivity.Arithmetic.Roth.Subspace
open scoped ComplexConjugate

namespace Example

def coeffs : Fin 2 → ℤ := ![-2,1]

def state : ℕ → ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) (2,1) (fun _ t => (t.2,t.2 - 2*t.1))

def seq (n : ℕ) : ℤ := (state n).1

lemma step (n : ℕ) : seq (n+2) = seq (n+1) - 2*seq n := rfl

theorem recurrence : IsRecurrence 2 2 coeffs seq := by
  refine ⟨fun n => ?_,?_,fun i => ?_,fun i hi => ?_⟩
  · rw [step,Fin.sum_univ_two]
    norm_num [coeffs]
    ring
  · norm_num [recurrenceCharPoly,Fin.sum_univ_two,coeffs,coeff_zero_eq_eval_zero]
  · fin_cases i <;> norm_num [coeffs]
  · interval_cases i <;> norm_num [seq,state]

lemma odd_tail (n : ℕ) : seq (n+1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ + 1 = n+2 from rfl,step]
    omega

def z : ℂ := (1 + Real.sqrt 7 * Complex.I) / 2

lemma quadratic : z ^ 2 = z - 2 := by
  have hi : ((Real.sqrt 7 : ℂ) * Complex.I)^2 = -7 := by
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  unfold z
  linear_combination hi / 4

lemma roots : z + conj z = 1 ∧ conj z ^ 2 = conj z - 2 := by
  constructor
  · simp [z,map_ofNat]
    ring
  · simpa [map_ofNat] using congrArg (starRingEnd ℂ) quadratic

lemma root_ne : z ≠ 0 := by
  intro h
  have := quadratic
  norm_num [h] at this

theorem trace (n : ℕ) : (seq n : ℂ) = z^n + conj z^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [seq,state]
  | one => simpa [seq,state] using roots.1.symm
  | more n h₀ h₁ =>
    rw [step,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,h₁,h₀,pow_add z n 2,pow_add (conj z) n 2,quadratic,roots.2,
      pow_succ,pow_succ]
    ring

lemma distinct {n : ℕ} (hn : 0 < n) : z^n ≠ conj z^n := by
  intro he
  have hc : (seq n : ℂ)^2 = 2 * (seq (2*n) : ℂ) := by
    rw [trace,trace,mul_comm 2 n,pow_mul,pow_mul,he]
    ring
  have hz : seq n ^ 2 = 2 * seq (2*n) := by exact_mod_cast hc
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hu := odd_tail j
  have hx := congrArg (fun x : ℤ => x % 2) hz
  change seq (j+1)^2 % 2 = 2 * seq (2*(j+1)) % 2 at hx
  rw [sq,Int.mul_emod,hu] at hx
  omega

def datum := dataOf coeffs seq 0
def bases (n : ℕ) : Fin 2 → ℂ := ![z^n,conj z^n]

lemma shape (n : ℕ) : dominantIndices (bases n) = Finset.univ := by
  have hc : ∀ i, ‖bases n i‖₊ = ‖z^n‖₊ := by
    intro i
    fin_cases i <;> simp [bases,← map_pow]
  have hr : dominantModulus (bases n) = ‖z^n‖ := by
    unfold dominantModulus
    simp only [hc,Finset.sup_const Finset.univ_nonempty]
    rfl
  exact Finset.eq_univ_of_forall fun i => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hr.symm ▸ congrArg (fun r : NNReal => (r : ℝ)) (hc i)⟩

lemma presentation : Presented datum (bases (skolemPeriod 2)) (fun _ => 1) := by
  have hp : 0 < skolemPeriod 2 := Nat.factorial_pos _
  refine ⟨2,2,coeffs,seq,0,recurrence,hp,rfl,⟨?_,?_,by simp,?_⟩,by decide⟩
  · intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (distinct hp he).elim
    · exact (distinct hp he.symm).elim
    · rfl
  · intro i
    fin_cases i
    · exact pow_ne_zero _ root_ne
    · exact pow_ne_zero _ ((_root_.map_ne_zero (starRingEnd ℂ)).mpr root_ne)
  · intro m
    rw [Nat.add_zero,trace,expPolySum,Fin.sum_univ_two,pow_mul,pow_mul]
    simp [bases]

/-- An actual persistent fibre, on a nonzero guarded sequence, without
a single sampled zero. This includes indices zero and one. -/
theorem nonempty : CheckP5.guard datum ∧ live datum = true ∧
    (seed datum).2 = [Encodable.encode datum] ∧ ∀ k m, test datum (k,m) = false := by
  have hl := pair_live presentation (shape _) rfl
  refine ⟨(presented_iff.mp presentation).1,hl,by simp [seed,seedWith,hl],fun k m => ?_⟩
  exact Bool.eq_false_iff.mpr fun h => one_ne_zero
    (by simpa using (pair_test presentation (shape _) rfl k m).mp h : (1 : ℂ) = 0)

end Example

end Row31.Ladder
end
end

-- SOURCE row31_charts.Moving
section



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open Row31.Hermite Phase Phase.Encode Machine
open SkolemPositivity.Arithmetic.Roth.Positivity
open Polynomial Filter
open scoped Topology


open SkolemPositivity.Arithmetic.Roth.Subspace
open scoped ComplexConjugate
namespace Moving

def P := skolemPeriod 4
lemma pos : 0 < P := Nat.factorial_pos _
def coeffs : Fin 4 → ℤ := ![-4,4,-5,2]
def seq (L M n : ℕ) := ((n : ℤ) - ((L*M : ℕ) : ℤ)) * Example.seq n

lemma step (L M : ℕ) : IsLinearRecurrence coeffs (seq L M) := by
  intro n
  rw [Fin.sum_univ_four]
  simp only [coeffs,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.val_zero,Fin.val_one,seq,Nat.add_zero]
  rw [show ((2 : Fin 4) : ℕ) = 2 from rfl,show ((3 : Fin 4) : ℕ) = 3 from rfl]
  change ((_ : ℤ) - _) * Example.seq (n+4) =
    -4 * ((_ - _) * Example.seq n) + 4 * ((_ - _) * Example.seq (n+1)) +
    -5 * ((_ - _) * Example.seq (n+2)) + 2 * ((_ - _) * Example.seq (n+3))
  rw [Example.step (n+2),Example.step (n+1),Example.step n]
  push_cast
  ring

lemma recurrent (L M : ℕ) : ∃ H, IsRecurrence 4 H coeffs (seq L M) := by
  let H := (Finset.univ.sup fun i => (coeffs i).natAbs) +
    ((Finset.range 4).sup fun n => (seq L M n).natAbs)
  refine ⟨H,step L M,?_,fun i => ?_,fun n hn => ?_⟩
  · norm_num [recurrenceCharPoly,Fin.sum_univ_four,coeffs,coeff_zero_eq_eval_zero]
  · have h : (coeffs i).natAbs ≤ H :=
      (Finset.le_sup (f := fun j => (coeffs j).natAbs) (Finset.mem_univ i)).trans
        (Nat.le_add_right _ _)
    exact (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr h)
  · have h : (seq L M n).natAbs ≤ H :=
      (Finset.le_sup (f := fun j => (seq L M j).natAbs) (Finset.mem_range.mpr hn)).trans
        (Nat.le_add_left _ _)
    exact (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr h)

def datum (M : ℕ) := dataOf coeffs (seq P M) 0
def polys (L M : ℕ) : Fin 2 → ℂ[X] := fun _ => C (L : ℂ) * X - C ((L*M : ℕ) : ℂ)

lemma form (L M : ℕ) (hl : 0 < L) :
    IsClassForm (seq L M) L 0 (Example.bases L) (polys L M) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (Example.distinct hl he).elim
    · exact (Example.distinct hl he.symm).elim
    · rfl
  · intro i
    fin_cases i
    · exact pow_ne_zero _ Example.root_ne
    · exact pow_ne_zero _ ((_root_.map_ne_zero (starRingEnd ℂ)).mpr Example.root_ne)
  · intro i he
    have ht := congrArg (fun q : ℂ[X] => q.coeff 1) he
    have h₀ : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
    simp [polys,h₀] at ht
  · intro m
    rw [Nat.add_zero,seq,Int.cast_mul,Example.trace,expPolySum,Fin.sum_univ_two,pow_mul,pow_mul]
    simp [polys,Example.bases,mul_add]

theorem presentation (M : ℕ) : Presented (datum M) (Example.bases P) (polys P M) := by
  obtain ⟨H,h⟩ := recurrent P M
  exact ⟨4,H,coeffs,seq P M,0,h,Nat.factorial_pos _,rfl,form P M pos,by decide⟩

lemma root (L M m : ℕ) (hl : 0 < L) : (polys L M 0).eval (m : ℂ) = 0 ↔ m = M := by
  have hn : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  simp [polys,sub_eq_zero,mul_right_inj' hn]

/-- Even after the singleton and empty-fibre filters, the zero index
can be prescribed arbitrarily. The coefficient cutoff handles the family. -/
theorem witness (M : ℕ) :
    live (datum M) = true ∧
    (∀ k m, test (datum M) (k,m) = true ↔ m = M) ∧ M < regularCut (datum M) := by
  have g := presentation M
  have hs := Example.shape P
  have he (k m : ℕ) : test (datum M) (k,m) = true ↔ m = M := by
    rw [pair_test g hs rfl]
    exact root P M m pos
  refine ⟨pair_live g hs rfl,he,lt_of_not_ge fun hh => ?_⟩
  exact Bool.false_ne_true ((pair_clear g hs rfl 0 M hh).symm.trans ((he 0 M).mpr rfl))

theorem no_uniform :
    ¬∃ k : ℕ, ∀ d, live d = true → ∀ m, k < m → test d (k,m) = false := by
  rintro ⟨k,h⟩
  obtain ⟨hl,he,_⟩ := witness (k+1)
  exact Bool.false_ne_true ((h _ hl _ (Nat.lt_succ_self k)).symm.trans ((he k _).mpr rfl))

end Moving

end Row31.Ladder
end
end

-- SOURCE DirectArrow_Tier1_SkolemPositivity_Row31_Charts
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

/-! Exact residual for the unmodified Row 31 chart interface.
The point construction proves the reverse reduction given a bound.
No bound for all persistent inputs is asserted here. -/

namespace Row31

open Ladder

/-- Only the persistent branch of the computable test needs a new bound. -/
def PersistentLast : Prop :=
  ∃ B : Datum → ℕ, Computable B ∧
    ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false

/-- One may work only beyond the computable cutoff for all real
coefficient-polynomial zeros. Increasing the bound shrinks the test. -/
theorem persistentLast_of_regular (B : Datum → ℕ) (hb : Computable B)
    (h : ∀ d, live d = true → ∀ m, B d < m → regularCut d ≤ m → test d (B d,m) = false) :
    PersistentLast := by
  refine ⟨fun d => max (B d) (regularCut d),Primrec.nat_max.to_comp.comp hb regularCut_comp,?_⟩
  intro d hl m hm
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  exact Bool.eq_false_iff.mpr fun ht => Bool.false_ne_true
    ((h d hl m h₁ h₂.le).symm.trans (test_mono (le_max_left _ _) ht))

end Row31
end
