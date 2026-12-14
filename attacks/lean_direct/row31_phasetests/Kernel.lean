import row31_phasetests.Inertia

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
