import row31_charts.Reflection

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
