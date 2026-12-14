import row31_phasetests.Torus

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
