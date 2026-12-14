import DirectArrow_Tier1_SkolemPositivity_Row31_v2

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
#print axioms CheckP5.presented_computable
