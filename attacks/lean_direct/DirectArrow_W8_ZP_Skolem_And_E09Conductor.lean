import Mathlib
import ZilberPinkHeights
import ZilberPinkConjecture
import SkolemProblem
import SzpiroConjectureSharp
import AbcInequalityRationals

/-!
# Wave 8: direct archive reductions and conductor bridges

Lean 4.34.1; Mathlib commit d13f23b723b8a846827a245b89c10fc7d3f11612.
The imported archive source files are unmodified.

The pure three-clause reduction and Skolem three-clause equivalence are proved.
The mixed theorem retains the subgroup-containment and integer-cutout hypotheses.
The all-symbol conductor upper bound is proved for nonzero discriminant (and
therefore for elliptic curves). The exact residual feasibility condition for the
unrestricted raw WeierstrassCurve formulation is also proved.
-/


set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace DirectArrowW8ZP

open Matrix ZilberPinkConjecture.PureShimura

/-- A translation between the two literal archive structures, not a replacement structure. -/
def toHeights {n : ℕ} (L : LieLattice n) : ZilberPinkHeights.PureShimura.LieLattice n :=
  ⟨L.c, L.alt, L.jac⟩


private theorem form_iff {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ)
    (f : FrameMatrix L J → ℂ) :
    ZilberPinkHeights.PureShimura.IsForm (toHeights L) J Γ k f ↔ IsForm L J Γ k f :=
  ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩,
   fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩


private theorem closed_iff {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.Closed (toHeights L) J Γ V ↔ Closed L J Γ V := by
  constructor
  · rintro ⟨T, hT, hV⟩
    refine ⟨T, ?_, hV⟩
    intro f hf
    obtain ⟨k, hk⟩ := hT f hf
    exact ⟨k, (form_iff L J Γ k f).mp hk⟩
  · rintro ⟨T, hT, hV⟩
    refine ⟨T, ?_, hV⟩
    intro f hf
    obtain ⟨k, hk⟩ := hT f hf
    exact ⟨k, (form_iff L J Γ k f).mpr hk⟩


private theorem subvariety_iff {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.Subvariety (toHeights L) J Γ V ↔ Subvariety L J Γ V := by
  simp only [ZilberPinkHeights.PureShimura.Subvariety, Subvariety, closed_iff]

private theorem chains_eq {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.chains (toHeights L) J Γ V = chains L J Γ V := by
  ext m
  simp only [ZilberPinkHeights.PureShimura.chains, chains, Set.mem_ofPred_eq, subvariety_iff]

private theorem dimension_eq {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.krullDimension (toHeights L) J Γ V = krullDimension L J Γ V := by
  unfold ZilberPinkHeights.PureShimura.krullDimension krullDimension
  rw [chains_eq]

private theorem special_iff {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.Special (toHeights L) J Γ V ↔ Special L J Γ V := Iff.rfl

private theorem defect_eq {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.defect (toHeights L) J Γ V = defect L J Γ V := by
  simp only [ZilberPinkHeights.PureShimura.defect, defect, special_iff, dimension_eq]

private theorem optimal_iff {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V W : Set (Fin n → ℝ)) :
    ZilberPinkHeights.PureShimura.Optimal (toHeights L) J Γ V W ↔ Optimal L J Γ V W := by
  simp only [ZilberPinkHeights.PureShimura.Optimal, Optimal, subvariety_iff, defect_eq]

private theorem enough_size {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hΓ : Arithmetic L J Γ) :
    ∃ s, ZilberPinkHeights.PureShimuraBounds.Small (toHeights L) s ∧ 3 ≤ s ∧ ZilberPinkHeights.PureShimuraBounds.Index (toHeights L) J Γ s := by
  classical
  rcases hΓ.2 with ⟨T, hT, hcover⟩
  obtain ⟨b, hb⟩ := (Set.finite_range
    (fun t : Fin n × Fin n × Fin n => (L.c t.1 t.2.1 t.2.2).natAbs)).bddAbove
  let s := n + 3 + hT.toFinset.card + b
  refine ⟨s, ⟨by dsimp [s]; omega, ?_⟩, by dsimp [s]; omega, ?_⟩
  · intro i j k
    have hcoeff : (L.c i j k).natAbs ≤ b := hb (Set.mem_range_self (i, j, k))
    have hle : (L.c i j k).natAbs ≤ s := by dsimp [s]; omega
    have hcast : ((L.c i j k).natAbs : ℤ) ≤ (s : ℤ) := by exact_mod_cast hle
    simpa only [toHeights, Int.natCast_natAbs] using hcast
  · refine ⟨hΓ.1, hT.toFinset, by dsimp [s]; omega, ?_⟩
    intro γ hγ
    rcases hcover γ hγ with ⟨t, ht, htγ⟩
    exact ⟨t, hT.mem_toFinset.mpr ht, htγ⟩

/-- The model bound already contains both optimal finiteness and least hulls.
No use of `AnyModelBounds` is needed. -/
theorem pure_modelHeights_optimal_and_hulls
    (hm : ZilberPinkHeights.PureShimuraBounds.ModelHeights) {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ : J ∈ periodPoints L) (hΓ : Arithmetic L J Γ) :
    ∀ V, Closed L J Γ V →
      {W | Optimal L J Γ V W}.Finite ∧
      ∀ W, Optimal L J Γ V W →
        ∃ S, IsLeast {S | Special L J Γ S ∧ W ⊆ S} S := by
  classical
  obtain ⟨s, hsmall, h3, hindex⟩ := enough_size L J Γ hΓ
  obtain ⟨r, θ, ζ, _, hbound, _⟩ :=
    hm n (toHeights L) J 3 s hJ hsmall (by norm_num) (dvd_refl 3) h3 Γ hindex
  intro V hV
  have hVH := (closed_iff L J Γ V).mpr hV
  obtain ⟨δ, D, K, hK, hζ, hcut⟩ := (hbound V hVH).1
  have hfew := (hbound V hVH).2 δ D 1 K (by norm_num) hK hζ hcut
  refine ⟨?_, ?_⟩
  · simpa only [optimal_iff] using hfew.1
  · intro W hW
    obtain ⟨S, hS, _⟩ := (hfew.2.2 W ((optimal_iff L J Γ V W).mpr hW)).2
    exact ⟨S, hS⟩

/-- A subvariety is optimal in itself, so the fourth `WellDefined` clause
follows from `ModelHeights` alone. -/
theorem pure_modelHeights_least_special_hull
    (hm : ZilberPinkHeights.PureShimuraBounds.ModelHeights) {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ : J ∈ periodPoints L) (hΓ : Arithmetic L J Γ) :
    ∀ W, Subvariety L J Γ W →
      ∃ S, IsLeast {S | Special L J Γ S ∧ W ⊆ S} S := by
  intro W hW
  apply (pure_modelHeights_optimal_and_hulls hm L J Γ hJ hΓ W hW.1).2 W
  refine ⟨hW, Set.Subset.rfl, ?_⟩
  intro W' _ hlt hsub
  exact False.elim (hlt.not_ge hsub)

section Dimension

variable {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
  (Γ : Subgroup (GL (Fin n) ℤ))

private theorem subvariety_subset_domain {V : Set (Fin n → ℝ)}
    (hV : Subvariety L J Γ V) : V ⊆ hermitianDomain L J := by
  obtain ⟨T, _, hT⟩ := hV.1
  rw [hT]
  exact fun _ h => h.1

private theorem chains_mono {V W : Set (Fin n → ℝ)} (h : V ⊆ W) :
    chains L J Γ V ⊆ chains L J Γ W := by
  rintro m ⟨c, hc, hv⟩
  exact ⟨c, hc, fun i => ⟨(hv i).1, (hv i).2.trans h⟩⟩

variable {N : ℕ}
  (hN : IsGreatest (chains L J Γ (hermitianDomain L J)) N)

include hN

private theorem chains_bounded {V : Set (Fin n → ℝ)}
    (hV : V ⊆ hermitianDomain L J) :
    ∀ m ∈ chains L J Γ V, m ≤ N :=
  fun _ hm => hN.2 (chains_mono L J Γ hV hm)

private theorem dimension_le {V : Set (Fin n → ℝ)}
    (hV : V ⊆ hermitianDomain L J) : krullDimension L J Γ V ≤ N :=
  csSup_le' (chains_bounded L J Γ hN hV)

private theorem dimension_mono {V W : Set (Fin n → ℝ)}
    (hW : W ⊆ hermitianDomain L J) (h : V ⊆ W) :
    krullDimension L J Γ V ≤ krullDimension L J Γ W :=
  csSup_le_csSup' ⟨N, chains_bounded L J Γ hN hW⟩ (chains_mono L J Γ h)

private theorem dimension_strict {V W : Set (Fin n → ℝ)}
    (hV : Subvariety L J Γ V) (hW : Subvariety L J Γ W) (hlt : V ⊂ W) :
    krullDimension L J Γ V < krullDimension L J Γ W := by
  classical
  have hne : (chains L J Γ V).Nonempty := by
    refine ⟨0, (fun _ => V), ?_, fun _ => ⟨hV, Set.Subset.rfl⟩⟩
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val < j.val := hij
    omega
  have hfin : (chains L J Γ V).Finite :=
    (Set.finite_Iic N).subset
      (chains_bounded L J Γ hN (subvariety_subset_domain L J Γ hV))
  obtain ⟨c, hc, hcv⟩ := hne.csSup_mem hfin
  let m := krullDimension L J Γ V
  let d : Fin (m + 2) → Set (Fin n → ℝ) :=
    fun i => if hi : i.val < m + 1 then c ⟨i.val, hi⟩ else W
  have hd : StrictMono d := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hi' := i.isLt
    have hj' := j.isLt
    dsimp [d]
    split_ifs with hi hj
    · exact hc hij
    · exact lt_of_le_of_lt (hcv ⟨i.val, hi⟩).2 hlt
    · omega
    · omega
  have hmem : m + 1 ∈ chains L J Γ W := by
    refine ⟨d, hd, ?_⟩
    intro i
    dsimp [d]
    split_ifs with hi
    · exact ⟨(hcv ⟨i.val, hi⟩).1, (hcv ⟨i.val, hi⟩).2.trans hlt.le⟩
    · exact ⟨hW, Set.Subset.rfl⟩
  have := le_csSup
    (show BddAbove (chains L J Γ W) from
      ⟨N, chains_bounded L J Γ hN (subvariety_subset_domain L J Γ hW)⟩) hmem
  exact Nat.lt_of_succ_le this

variable (hSpecial : ∀ S, Special L J Γ S → Subvariety L J Γ S)

omit hN in
private theorem defect_le_of_special {V S : Set (Fin n → ℝ)}
    (hS : Special L J Γ S) (hVS : V ⊆ S) :
    defect L J Γ V ≤
      (krullDimension L J Γ S : ℤ) - (krullDimension L J Γ V : ℤ) := by
  have h := csInf_le'
    (show krullDimension L J Γ S ∈
      {m | ∃ T, Special L J Γ T ∧ V ⊆ T ∧ krullDimension L J Γ T = m} from
      ⟨S, hS, hVS, rfl⟩)
  unfold defect
  exact sub_le_sub_right (by exact_mod_cast h) _

include hSpecial

private theorem defect_eq_of_least {V S : Set (Fin n → ℝ)}
    (hS : IsLeast {S | Special L J Γ S ∧ V ⊆ S} S) :
    defect L J Γ V =
      (krullDimension L J Γ S : ℤ) - (krullDimension L J Γ V : ℤ) := by
  have hmem : krullDimension L J Γ S ∈
      {m | ∃ T, Special L J Γ T ∧ V ⊆ T ∧ krullDimension L J Γ T = m} :=
    ⟨S, hS.1.1, hS.1.2, rfl⟩
  have heq : sInf
      {m | ∃ T, Special L J Γ T ∧ V ⊆ T ∧ krullDimension L J Γ T = m} =
      krullDimension L J Γ S := by
    apply le_antisymm (csInf_le' hmem)
    apply le_csInf ⟨_, hmem⟩
    rintro m ⟨T, hT, hVT, rfl⟩
    exact dimension_mono L J Γ hN
      (subvariety_subset_domain L J Γ (hSpecial T hT)) (hS.2 ⟨hT, hVT⟩)
  simp only [defect, heq]

variable (hHull : ∀ W, Subvariety L J Γ W →
  ∃ S, IsLeast {S | Special L J Γ S ∧ W ⊆ S} S)

include hHull

private theorem defect_bounded {V : Set (Fin n → ℝ)}
    (hV : Subvariety L J Γ V) :
    -(N : ℤ) ≤ defect L J Γ V ∧ defect L J Γ V ≤ (N : ℤ) := by
  obtain ⟨S, hS⟩ := hHull V hV
  rw [defect_eq_of_least L J Γ hN hSpecial hS]
  have hv := dimension_le L J Γ hN (subvariety_subset_domain L J Γ hV)
  have hs := dimension_le L J Γ hN
    (subvariety_subset_domain L J Γ (hSpecial S hS.1.1))
  constructor <;> omega

private theorem optimal_extension {V W : Set (Fin n → ℝ)}
    (hW : Subvariety L J Γ W) (hWV : W ⊆ V) :
    ∃ Q, Optimal L J Γ V Q ∧ W ⊆ Q ∧ defect L J Γ Q ≤ defect L J Γ W := by
  classical
  let D : Set ℤ := {d | ∃ Q, Subvariety L J Γ Q ∧ W ⊆ Q ∧ Q ⊆ V ∧
    defect L J Γ Q = d}
  have hDne : D.Nonempty := ⟨_, W, hW, Set.Subset.rfl, hWV, rfl⟩
  have hDfin : D.Finite := (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset (by
    rintro d ⟨Q, hQ, _, _, rfl⟩
    exact defect_bounded L J Γ hN hSpecial hHull hQ)
  obtain ⟨Q₀, hQ₀, hWQ₀, hQ₀V, hd₀⟩ := hDne.csInf_mem hDfin
  let M : Set ℕ := {m | ∃ Q, Subvariety L J Γ Q ∧ W ⊆ Q ∧ Q ⊆ V ∧
    defect L J Γ Q = sInf D ∧ krullDimension L J Γ Q = m}
  have hMne : M.Nonempty := ⟨_, Q₀, hQ₀, hWQ₀, hQ₀V, hd₀, rfl⟩
  have hMfin : M.Finite := (Set.finite_Iic N).subset (by
    rintro m ⟨Q, hQ, _, _, _, rfl⟩
    exact dimension_le L J Γ hN (subvariety_subset_domain L J Γ hQ))
  obtain ⟨Q, hQ, hWQ, hQV, hd, hdim⟩ := hMne.csSup_mem hMfin
  refine ⟨Q, ⟨hQ, hQV, ?_⟩, hWQ, ?_⟩
  · intro Q' hQ' hlt hQ'V
    have hmin : defect L J Γ Q ≤ defect L J Γ Q' := by
      rw [hd]
      exact csInf_le hDfin.bddBelow ⟨Q', hQ', hWQ.trans hlt.le, hQ'V, rfl⟩
    apply lt_of_le_of_ne hmin
    intro heq
    have hmem : krullDimension L J Γ Q' ∈ M :=
      ⟨Q', hQ', hWQ.trans hlt.le, hQ'V, heq.symm.trans hd, rfl⟩
    have hmax := le_csSup hMfin.bddAbove hmem
    have hinc := dimension_strict L J Γ hN hQ hQ' hlt
    omega
  · rw [hd]
    exact csInf_le hDfin.bddBelow ⟨W, hW, Set.Subset.rfl, hWV, rfl⟩

private theorem atypical_optimal_extension {S V W : Set (Fin n → ℝ)}
    (hS : Special L J Γ S) (hVS : V ⊆ S)
    (hW : Atypical L J Γ S V W) :
    ∃ Q, Optimal L J Γ V Q ∧ Atypical L J Γ S V Q ∧ W ⊆ Q := by
  obtain ⟨T, hT, _, hcomp, hatyp⟩ := hW
  obtain ⟨Q, hQ, hWQ, hdef⟩ := optimal_extension L J Γ hN hSpecial hHull
    hcomp.1.1 (fun _ h => (hcomp.1.2 h).1)
  obtain ⟨U, hU⟩ := hHull Q hQ.1
  have hUS : U ⊆ S := hU.2 ⟨hS, hQ.2.1.trans hVS⟩
  have hEq := defect_eq_of_least L J Γ hN hSpecial hU
  have hWdef := defect_le_of_special L J Γ hT (fun _ h => (hcomp.1.2 h).2)
  have hcompQ : Maximal (fun Y => Subvariety L J Γ Y ∧ Y ⊆ V ∩ U) Q := by
    refine ⟨⟨hQ.1, fun _ h => ⟨hQ.2.1 h, hU.1.2 h⟩⟩, ?_⟩
    intro Y hY hQY
    by_contra hnot
    have hlt : Q ⊂ Y := lt_of_le_not_ge hQY hnot
    have hdlt := hQ.2.2 Y hY.1 hlt (fun _ h => (hY.2 h).1)
    have hdY := defect_le_of_special L J Γ hU.1.1 (fun _ h => (hY.2 h).2)
    have hdim := dimension_strict L J Γ hN hQ.1 hY.1 hlt
    omega
  refine ⟨Q, hQ, ⟨U, hU.1.1, hUS, hcompQ, ?_⟩, hWQ⟩
  omega

private theorem atyp_finite_of_opt_finite
    (hfinite : ∀ V, Subvariety L J Γ V → {W | Optimal L J Γ V W}.Finite) :
    AtypFinite L J Γ := by
  intro S V hS hV hVS
  refine ⟨{Q | Optimal L J Γ V Q ∧ Atypical L J Γ S V Q},
    (hfinite V hV).subset (fun _ h => h.1), fun _ h => h.2, ?_⟩
  intro W hW
  obtain ⟨Q, hQ, hQA, hWQ⟩ := atypical_optimal_extension L J Γ hN hSpecial hHull hS hVS hW
  exact ⟨Q, ⟨hQ, hQA⟩, hWQ⟩

end Dimension

/-- The three unrecovered clauses are stated literally using archive predicates. -/
theorem pure_zilberPink_of_three_clauses
    (hh : ZilberPinkHeights.Statement)
    (hpoints : ∀ (n : ℕ) (L : LieLattice n) (J : Fin n → ℝ)
      (Γ : Subgroup (GL (Fin n) ℤ)), J ∈ periodPoints L → Arithmetic L J Γ →
      ∀ x ∈ hermitianDomain L J,
        Subvariety L J Γ {y | ∃ γ ∈ Γ, y = arithmeticAction γ x})
    (hspecial : ∀ (n : ℕ) (L : LieLattice n) (J : Fin n → ℝ)
      (Γ : Subgroup (GL (Fin n) ℤ)), J ∈ periodPoints L → Arithmetic L J Γ →
      ∀ S, Special L J Γ S → Subvariety L J Γ S)
    (hdimension : ∀ (n : ℕ) (L : LieLattice n) (J : Fin n → ℝ)
      (Γ : Subgroup (GL (Fin n) ℤ)), J ∈ periodPoints L → Arithmetic L J Γ →
      IsGreatest (chains L J Γ (hermitianDomain L J)) (complexDimension L J)) :
    ZilberPink := by
  intro n L J Γ hJ hΓ
  have hHull := pure_modelHeights_least_special_hull hh.1 L J Γ hJ hΓ
  have hFinite : ∀ V, Subvariety L J Γ V → {W | Optimal L J Γ V W}.Finite :=
    fun V hV => (pure_modelHeights_optimal_and_hulls hh.1 L J Γ hJ hΓ V hV.1).1
  exact ⟨⟨hpoints n L J Γ hJ hΓ, hspecial n L J Γ hJ hΓ,
      hdimension n L J Γ hJ hΓ, hHull⟩, hFinite,
    atyp_finite_of_opt_finite L J Γ (hdimension n L J Γ hJ hΓ)
      (hspecial n L J Γ hJ hΓ) hHull hFinite⟩

/-- Translate the existing mixed datum by retaining all its fields. -/
def mixedToHeights {n : ℕ} (D : ZilberPinkConjecture.MixedShimura.Datum n) :
    ZilberPinkHeights.MixedShimura.Datum n :=
  ⟨toHeights D.L, D.w, D.u, D.deg, D.cen, D.low⟩

private theorem mixed_form_iff {n : ℕ}
    (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ) (χ : Fin n → ℚ)
    (f : ZilberPinkConjecture.MixedShimura.FrameMatrix D μ → ℂ) :
    ZilberPinkHeights.MixedShimura.IsForm (mixedToHeights D) μ Γ k χ f ↔
      ZilberPinkConjecture.MixedShimura.IsForm D μ Γ k χ f :=
  ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩,
   fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

private theorem mixed_forms_eq {n : ℕ}
    (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) :
    ZilberPinkHeights.MixedShimura.forms (mixedToHeights D) μ Γ =
      ZilberPinkConjecture.MixedShimura.forms D μ Γ := by
  ext F
  constructor
  · rintro ⟨k, s, f, hf, hF⟩
    refine ⟨k, s, f, ?_, hF⟩
    intro χ hχ
    exact ⟨(mixed_form_iff D μ Γ k χ (f χ)).mp (hf χ hχ).1, (hf χ hχ).2⟩
  · rintro ⟨k, s, f, hf, hF⟩
    refine ⟨k, s, f, ?_, hF⟩
    intro χ hχ
    exact ⟨(mixed_form_iff D μ Γ k χ (f χ)).mpr (hf χ hχ).1, (hf χ hχ).2⟩

private theorem mixed_closed_iff {n : ℕ}
    (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V : Set (Fin n → ℂ)) :
    ZilberPinkHeights.OptimalSubvarieties.Closed
      (ZilberPinkHeights.MixedShimura.hermitianDomain (mixedToHeights D) μ)
      (ZilberPinkHeights.MixedShimura.forms (mixedToHeights D) μ Γ) V ↔
    ZilberPinkConjecture.OptimalSubvarieties.Closed
      (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ)
      (ZilberPinkConjecture.MixedShimura.forms D μ Γ) V := by
  simp only [ZilberPinkHeights.OptimalSubvarieties.Closed,
    ZilberPinkConjecture.OptimalSubvarieties.Closed, mixed_forms_eq]; rfl

private theorem mixed_subvariety_iff {n : ℕ}
    (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V : Set (Fin n → ℂ)) :
    ZilberPinkHeights.OptimalSubvarieties.Subvariety
      (ZilberPinkHeights.MixedShimura.hermitianDomain (mixedToHeights D) μ)
      (ZilberPinkHeights.MixedShimura.forms (mixedToHeights D) μ Γ) V ↔
    ZilberPinkConjecture.OptimalSubvarieties.Subvariety
      (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ)
      (ZilberPinkConjecture.MixedShimura.forms D μ Γ) V := by
  simp only [ZilberPinkHeights.OptimalSubvarieties.Subvariety,
    ZilberPinkConjecture.OptimalSubvarieties.Subvariety, mixed_closed_iff]

private theorem mixed_dimension_eq {n : ℕ}
    (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V : Set (Fin n → ℂ)) :
    ZilberPinkHeights.OptimalSubvarieties.krullDimension
      (ZilberPinkHeights.MixedShimura.hermitianDomain (mixedToHeights D) μ)
      (ZilberPinkHeights.MixedShimura.forms (mixedToHeights D) μ Γ) V =
    ZilberPinkConjecture.OptimalSubvarieties.krullDimension
      (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ)
      (ZilberPinkConjecture.MixedShimura.forms D μ Γ) V := by
  simp only [ZilberPinkHeights.OptimalSubvarieties.krullDimension,
    ZilberPinkConjecture.OptimalSubvarieties.krullDimension,
    ZilberPinkHeights.OptimalSubvarieties.chains,
    ZilberPinkConjecture.OptimalSubvarieties.chains, mixed_subvariety_iff]

private theorem mixed_special_iff {n : ℕ}
    (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (S : Set (Fin n → ℂ)) :
    ZilberPinkHeights.MixedShimura.Special (mixedToHeights D) μ Γ S ↔
      ZilberPinkConjecture.MixedShimura.Special D μ Γ S := Iff.rfl

private theorem mixed_optimal_iff {n : ℕ}
    (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V W : Set (Fin n → ℂ)) :
    ZilberPinkHeights.MixedShimuraBounds.OptimalWithin (mixedToHeights D) μ Γ V W ↔
      ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin D μ Γ V W := by
  simp only [ZilberPinkHeights.MixedShimuraBounds.OptimalWithin,
    ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin,
    ZilberPinkHeights.OptimalSubvarieties.Optimal,
    ZilberPinkConjecture.OptimalSubvarieties.Optimal,
    ZilberPinkHeights.OptimalSubvarieties.defect,
    ZilberPinkConjecture.OptimalSubvarieties.defect,
    mixed_subvariety_iff, mixed_special_iff, mixed_dimension_eq]

/-- Exact mixed implication: the subgroup containment and the integer cutout
certificate remain hypotheses. Neither is provided for an arbitrary arithmetic
subgroup and an arbitrary complex subvariety by the archive's `Heights`. -/
theorem mixed_heights_certified_optimal_finiteness
    (hh : ZilberPinkHeights.MixedShimuraBounds.Models.Heights)
    (n : ℕ) (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ : Fin n → ℂ)
    (N s : ℕ) (hμ : μ ∈ ZilberPinkConjecture.MixedShimura.periodPoints D)
    (hsmall : ZilberPinkConjecture.MixedShimuraBounds.Small D s)
    (hN : 0 < N) (hNs : N ≤ s) :
    ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ)
      (θ : (Fin n → ℂ) → κ → ℂ),
      ZilberPinkConjecture.MixedShimuraBounds.Index D μ Λ
        (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧
      (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      ∀ Γ, Λ ≤ Γ → ZilberPinkConjecture.MixedShimura.Arithmetic D μ Γ →
        ∀ V b,
          ZilberPinkConjecture.OptimalSubvarieties.Closed
            (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ)
            (ZilberPinkConjecture.MixedShimura.forms D μ Γ) V →
          ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers
            (mixedToHeights D) μ θ b V →
          {W | ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin D μ Γ V W}.Finite ∧
          {W | ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin D μ Γ V W}.ncard ≤
            ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (b + s) := by
  obtain ⟨Λ, κ, instκ, θ, hindex, hcong, _, _, hheight⟩ :=
    hh n (mixedToHeights D) μ N s hμ hsmall hN hNs
  let _ := instκ
  refine ⟨Λ, κ, instκ, θ, hindex, hcong, ?_⟩
  intro Γ hΛ hΓ V b hV hcut
  have h := hheight Γ hΛ hΓ V b ((mixed_closed_iff D μ Γ V).mpr hV) hcut
  simpa only [mixed_optimal_iff] using And.intro h.1 h.2.1


end DirectArrowW8ZP


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
noncomputable section



namespace DirectArrowW8Skolem

private theorem encode_int_ofNat (n : ℕ) :
    Encodable.encode (Int.ofNat n) = 2 * n := rfl

private theorem encode_int_negSucc (n : ℕ) :
    Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl

private theorem primrec_int_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq
    fun n => (encode_int_ofNat n).symm)

private theorem primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.mp
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1)).of_eq fun n => (encode_int_negSucc n).symm)

private theorem primrec_int_cases {α β : Type*} [Primcodable α] [Primcodable β]
    {z : α → ℤ} {f g : α → ℕ → β}
    (hz : Primrec z) (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec (fun a => (Int.casesOn (z a) (f a) (g a) : β)) := by
  have he : Primrec (fun a => Encodable.encode (z a)) := Primrec.encode.comp hz
  have hq : Primrec (fun a => Encodable.encode (z a) / 2) :=
    Primrec.nat_div.comp he (Primrec.const 2)
  have hp : PrimrecPred (fun a => Encodable.encode (z a) % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp he (Primrec.const 2)) (Primrec.const 0)
  apply (Primrec.ite hp (hf.comp Primrec.id hq) (hg.comp Primrec.id hq)).of_eq
  intro a
  cases hza : z a with
  | ofNat n =>
      have hm : (2 * n) % 2 = 0 := by omega
      have hd : (2 * n) / 2 = n := by omega
      simp only [encode_int_ofNat, hm, hd, ite_true, id_eq]
  | negSucc n =>
      have hm : (2 * n + 1) % 2 ≠ 0 := by omega
      have hd : (2 * n + 1) / 2 = n := by omega
      simp only [encode_int_negSucc, hm, hd, ite_false, id_eq]

private theorem primrec_int_subNatNat : Primrec₂ Int.subNatNat := by
  have h : Primrec (fun p : ℕ × ℕ => (Nat.casesOn (p.2 - p.1)
      (Int.ofNat (p.1 - p.2)) (fun n => Int.negSucc n) : ℤ)) :=
    Primrec.nat_casesOn
      (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
      (primrec_int_ofNat.comp Primrec.nat_sub)
      (primrec_int_negSucc.comp Primrec.snd).to₂
  exact h.of_eq (fun p => by unfold Int.subNatNat; cases p.2 - p.1 <;> rfl)

private theorem primrec_int_negOfNat : Primrec Int.negOfNat := by
  have h : Primrec (fun n : ℕ => (Nat.casesOn n (0 : ℤ) Int.negSucc : ℤ)) :=
    Primrec.nat_casesOn Primrec.id (Primrec.const 0)
      (primrec_int_negSucc.comp Primrec.snd).to₂
  exact h.of_eq (fun n => by cases n <;> rfl)

theorem int_add_primrec : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec (fun p : ℤ × ℤ => (Int.casesOn p.1
      (fun m => Int.casesOn p.2 (fun n => Int.ofNat (m + n))
        (fun n => Int.subNatNat m (n + 1)))
      (fun m => Int.casesOn p.2 (fun n => Int.subNatNat n (m + 1))
        (fun n => Int.negSucc (m + n + 1))) : ℤ)) := by
    apply primrec_int_cases Primrec.fst
    · apply primrec_int_cases (Primrec.snd.comp Primrec.fst)
      · exact (primrec_int_ofNat.comp
          (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
      · exact (primrec_int_subNatNat.comp
          (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)).to₂
    · apply primrec_int_cases (Primrec.snd.comp Primrec.fst)
      · exact (primrec_int_subNatNat.comp Primrec.snd
          (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).to₂
      · exact (primrec_int_negSucc.comp
          (Primrec.succ.comp
            (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  exact h.of_eq (fun ⟨a,b⟩ => by cases a <;> cases b <;> rfl)

theorem int_mul_primrec : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec (fun p : ℤ × ℤ => (Int.casesOn p.1
      (fun m => Int.casesOn p.2 (fun n => Int.ofNat (m * n))
        (fun n => Int.negOfNat (m * (n + 1))))
      (fun m => Int.casesOn p.2 (fun n => Int.negOfNat ((m + 1) * n))
        (fun n => Int.ofNat ((m + 1) * (n + 1)))) : ℤ)) := by
    apply primrec_int_cases Primrec.fst
    · apply primrec_int_cases (Primrec.snd.comp Primrec.fst)
      · exact (primrec_int_ofNat.comp
          (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
      · exact (primrec_int_negOfNat.comp
          (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.succ.comp Primrec.snd))).to₂
    · apply primrec_int_cases (Primrec.snd.comp Primrec.fst)
      · exact (primrec_int_negOfNat.comp
          (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂
      · exact (primrec_int_ofNat.comp
          (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.succ.comp Primrec.snd))).to₂
  exact h.of_eq (fun ⟨a,b⟩ => by cases a <;> cases b <;> rfl)

theorem int_natAbs_primrec : Primrec Int.natAbs := by
  have h : Primrec (fun z : ℤ => (Int.casesOn z (fun n => n) (fun n => n + 1) : ℕ)) :=
    primrec_int_cases Primrec.id Primrec.snd.to₂ (Primrec.succ.comp Primrec.snd).to₂
  exact h.of_eq (fun z => by cases z <;> rfl)

theorem int_nonneg_primrec : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  apply (Primrec.eq.comp
    (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)).of_eq
  intro z
  cases z with
  | ofNat n =>
      rw [encode_int_ofNat]
      simp only [Int.ofNat_eq_natCast]
      omega
  | negSucc n =>
      rw [encode_int_negSucc]
      simp only [Int.negSucc_eq]
      omega

private theorem primrec_list_zipWith {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    (da : α) (db : β) {f : α → β → γ} (hf : Primrec₂ f) :
    Primrec₂ (List.zipWith f) := by
  have hh : Primrec (fun p : List α × List β =>
      (List.range (min p.1.length p.2.length)).map
        (fun i => f (p.1.getD i da) (p.2.getD i db))) :=
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst)
          (Primrec.list_length.comp Primrec.snd)))
      (hf.comp
        ((Primrec.list_getD da).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD db).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  apply hh.of_eq
  rintro ⟨a, b⟩
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hab : i < a.length ∧ i < b.length := by
      simpa only [List.length_map, List.length_range, lt_min_iff] using hi
    have ha : i < a.length := hab.1
    have hb : i < b.length := hab.2
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith,
      List.getD_eq_getElem a da ha, List.getD_eq_getElem b db hb]

private theorem primrec_int_list_sum : Primrec (List.sum : List ℤ → ℤ) := by
  apply (Primrec.list_foldr Primrec.id (Primrec.const (0 : ℤ))
    (int_add_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons z zs ih =>
      simpa only [id_eq, List.foldr_cons, List.sum_cons] using congrArg (fun v : ℤ => z + v) ih

theorem recurrenceStep_primrec :
    Primrec₂ SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep :=
  Primrec.list_append.comp (Primrec.list_tail.comp Primrec.snd)
    (Primrec.list_cons.comp
      (primrec_int_list_sum.comp (primrec_list_zipWith 0 0 int_mul_primrec))
      (Primrec.const []))

theorem listRecurrence_primrec : Primrec₂
    (fun p : List ℤ × List ℤ =>
      SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence p.1 p.2) := by
  have hs : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep q.1.1)^[q.2] q.1.2) :=
    Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
      (recurrenceStep_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd)
  have hh : Primrec (fun l : List ℤ => l.headD 0) :=
    ((Primrec.list_getD (0 : ℤ)).comp Primrec.id (Primrec.const 0)).of_eq
      (fun l => by cases l <;> rfl)
  exact hh.comp hs

open SkolemProblem.Arithmetic.Roth.Subspace

private def skolemStateStep (c w : List ℤ) : List ℤ :=
  w.tail ++ [(List.zipWith (· * ·) c w.reverse).sum]

private theorem primrec_skolemStateStep : Primrec₂ skolemStateStep :=
  Primrec.list_append.comp (Primrec.list_tail.comp Primrec.snd)
    (Primrec.list_cons.comp
      (primrec_int_list_sum.comp
        ((primrec_list_zipWith 0 0 int_mul_primrec).comp Primrec.fst
          (Primrec.list_reverse.comp Primrec.snd))) (Primrec.const []))

private theorem dot_ofFn_rev {N : ℕ} (c s : Fin N → ℤ) :
    (List.zipWith (· * ·) (List.ofFn c) (List.ofFn s).reverse).sum =
      ∑ i, c i * s (Fin.rev i) := by
  have he : List.zipWith (· * ·) (List.ofFn c) (List.ofFn s).reverse =
      List.ofFn (fun i => c i * s (Fin.rev i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [Fin.rev, Nat.sub_sub, Nat.add_comm]
  rw [he, List.sum_ofFn]

private theorem ofFn_recStep {N : ℕ} (hN : 0 < N) (c s : Fin N → ℤ) :
    List.ofFn (recStep N c s) = skolemStateStep (List.ofFn c) (List.ofFn s) := by
  cases N with
  | zero => omega
  | succ n =>
      simp only [skolemStateStep, dot_ofFn_rev]
      rw [List.ofFn_succ_last, List.ofFn_succ (f := s)]
      simp only [List.tail_cons]
      congr 1
      · apply List.ofFn_inj.mpr
        funext i
        have hi : i.val + 1 < n + 1 := by omega
        simp only [recStep, Fin.val_castSucc, hi, dite_true]
        rfl
      · simp [recStep]

private theorem ofFn_recStep_iterate {N : ℕ} (hN : 0 < N)
    (c s : Fin N → ℤ) (k : ℕ) :
    List.ofFn ((recStep N c)^[k] s) =
      (skolemStateStep (List.ofFn c))^[k] (List.ofFn s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [Function.iterate_succ', Function.comp_apply]
      rw [ofFn_recStep hN, ih]

private def paddedInitial (p : List ℤ × List ℤ) : List ℤ :=
  (List.range p.1.length).map (fun i => p.2.getD i 0)

private theorem paddedInitial_eq (p : List ℤ × List ℤ) :
    paddedInitial p = List.ofFn (fun i : Fin p.1.length => p.2.getD i 0) := by
  apply List.ext_getElem <;> simp [paddedInitial]

private theorem primrec_paddedInitial : Primrec paddedInitial :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private def skolemListEval (p : List ℤ × List ℤ) (k : ℕ) : ℤ :=
  if p.1.length = 0 then 0 else
    ((skolemStateStep p.1)^[k] (paddedInitial p)).headD 0

private theorem primrec_skolemListEval : Primrec₂ skolemListEval := by
  have hs : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (skolemStateStep q.1.1)^[q.2] (paddedInitial q.1)) :=
    Primrec.nat_iterate Primrec.snd (primrec_paddedInitial.comp Primrec.fst)
      (primrec_skolemStateStep.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  have hh : Primrec (fun l : List ℤ => l.headD 0) :=
    ((Primrec.list_getD (0 : ℤ)).comp Primrec.id (Primrec.const 0)).of_eq
      (fun l => by cases l <;> rfl)
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.const 0)) (Primrec.const 0) (hh.comp hs)

private theorem skolemListEval_eq (p : List ℤ × List ℤ) (k : ℕ) :
    skolemListEval p k = recSeqList p.1 p.2 k := by
  by_cases hN : p.1.length = 0
  · simp [skolemListEval, recSeqList, recSeq, hN]
  · have hpos : 0 < p.1.length := Nat.pos_of_ne_zero hN
    rw [skolemListEval, ite_eq_right hN, paddedInitial_eq]
    have hs := ofFn_recStep_iterate hpos (fun i => p.1.get i)
      (fun i => p.2.getD i 0) k
    rw [List.ofFn_get] at hs
    rw [← hs]
    unfold recSeqList recSeq
    rw [dite_eq_left hpos, List.headD_eq_getD,
      List.getD_eq_getElem _ _ (by simpa using hpos)]
    simp only [List.getElem_ofFn]

/-- A uniform primitive-recursive evaluator for the literal archive recurrence. -/
theorem recSeqList_primrec :
    Primrec₂ (fun p : List ℤ × List ℤ => recSeqList p.1 p.2) :=
  primrec_skolemListEval.of_eq skolemListEval_eq

end DirectArrowW8Skolem




namespace DirectArrowW8Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

private theorem recurrenceStep_length (a w : List ℤ) (hw : 0 < w.length) :
    (recurrenceStep a w).length = w.length := by
  simp only [recurrenceStep, List.length_append, List.length_tail, List.length_singleton]
  omega

private theorem recurrenceStep_iterate_length (a w : List ℤ)
    (hw : 0 < w.length) (m : ℕ) :
    ((recurrenceStep a)^[m] w).length = w.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', recurrenceStep_length _ _ (by omega), ih]

private theorem listRecurrence_initial (a w : List ℤ) (i : ℕ) (hi : i < w.length) :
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

private theorem listRecurrence_at_length (a w : List ℤ) (hw : 0 < w.length) :
    listRecurrence a w w.length = (List.zipWith (· * ·) a w).sum := by
  have hlen := recurrenceStep_length a w hw
  have he : w.length = (w.length - 1) + 1 := by omega
  change ((recurrenceStep a)^[w.length] w).headD 0 = _
  rw [he, Function.iterate_succ_apply]
  change listRecurrence a (recurrenceStep a w) (w.length - 1) = _
  rw [listRecurrence_initial _ _ _ (by omega)]
  rw [recurrenceStep, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_tail, Nat.sub_self, List.getD_cons_zero]

private theorem listRecurrence_nil (m : ℕ) : listRecurrence [] [] m = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
      have hfixed : recurrenceStep [] [0] = [0] := rfl
      change ((recurrenceStep [])^[m + 1] []).headD 0 = 0
      rw [Function.iterate_succ_apply]
      change ((recurrenceStep [])^[m] [0]).headD 0 = 0
      rw [Function.iterate_fixed hfixed]
      rfl

private theorem dot_as_fin_sum (a w : List ℤ) (hw : w.length = a.length) :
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

def inputHeight (p : List ℤ × List ℤ) : ℕ :=
  ((p.1 ++ p.2).map Int.natAbs).sum

private theorem natAbs_le_height {z : ℤ} {l : List ℤ} (hz : z ∈ l) :
    z.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with
  | nil => simp at hz
  | cons x xs ih =>
      rcases List.mem_cons.mp hz with rfl | hz
      · simp only [List.map_cons, List.sum_cons]
        omega
      · have h := ih hz
        simp only [List.map_cons, List.sum_cons]
        omega

private theorem abs_le_height {z : ℤ} {p : List ℤ × List ℤ}
    (hz : z ∈ p.1 ++ p.2) : |z| ≤ (inputHeight p : ℤ) := by
  have h := natAbs_le_height hz
  have hc : (z.natAbs : ℤ) ≤ (((p.1 ++ p.2).map Int.natAbs).sum : ℕ) := by
    exact_mod_cast h
  simpa only [Int.natCast_natAbs, inputHeight] using hc

theorem inputHeight_coeff (p : List ℤ × List ℤ) (i : Fin p.1.length) :
    |p.1.get i| ≤ (inputHeight p : ℤ) :=
  abs_le_height (List.mem_append_left _ (List.get_mem _ _))

theorem inputHeight_init (p : List ℤ × List ℤ) (i : ℕ) :
    |p.2.getD i 0| ≤ (inputHeight p : ℤ) := by
  by_cases hi : i < p.2.length
  · rw [List.getD_eq_getElem _ _ hi]
    apply abs_le_height
    exact List.mem_append_right _ (List.get_mem p.2 ⟨i, hi⟩)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

theorem isSimpleRecurrence_of_isSimpleList (a init : List ℤ)
    (hs : IsSimpleList a init) :
    IsSimpleRecurrence a.length (inputHeight (a, init))
      (fun i => a.get i) (listRecurrence a init) := by
  refine ⟨listRecurrence_isLinear a init hs.1, hs.2.1, hs.2.2,
    inputHeight_coeff (a, init), ?_⟩
  intro i hi
  rw [listRecurrence_initial a init i (by simpa only [hs.1] using hi)]
  exact inputHeight_init (a, init) i

end DirectArrowW8Skolem




namespace DirectArrowW8Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem primrec_factorial : Primrec Nat.factorial := by
  have h : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun k r => (k + 1) * r) n) :=
    Primrec.nat_rec₁ 1
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ, ih]

private theorem primrec_tower_fixed (h : ℕ) :
    Primrec (SkolemProblem.AbcStatement.tower h) := by
  induction h with
  | zero => exact Primrec.id
  | succ h ih => exact primrec_nat_pow.comp (Primrec.const 2) ih

/-- The very large explicit bound is primitive recursive unconditionally. -/
theorem skolem_primrec_unconditional : Primrec₂ skolemExplicit := by
  let F : ℕ × ℕ → ℕ := fun p => p.1.factorial
  have hF : Primrec F := primrec_factorial.comp Primrec.fst
  let P : ℕ × ℕ → ℕ := fun p => ((2 * F p) ^ (F p + 1)).factorial
  have hP : Primrec P := primrec_factorial.comp
    (primrec_nat_pow.comp
      (Primrec.nat_mul.comp (Primrec.const 2) hF)
      (Primrec.nat_add.comp hF (Primrec.const 1)))
  have hN : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hN1 : Primrec (fun p : ℕ × ℕ => p.1 + 1) :=
    Primrec.nat_add.comp hN (Primrec.const 1)
  have hM1 : Primrec (fun p : ℕ × ℕ => p.2 + 1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hM2 : Primrec (fun p : ℕ × ℕ => p.2 + 2) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 2)
  have hF1 : Primrec (fun p : ℕ × ℕ => F p + 1) :=
    Primrec.nat_add.comp hF (Primrec.const 1)
  let R : ℕ × ℕ → ℕ := fun p =>
    p.1 ^ 2 * (p.2 + 1) ^ P p * (2 * P p) ^ p.1 *
      (F p * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1)
  have hR : Primrec R :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (primrec_nat_pow.comp hN (Primrec.const 2))
          (primrec_nat_pow.comp hM1 hP))
        (primrec_nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) hP) hN))
      (Primrec.nat_mul.comp hF
        (primrec_nat_pow.comp
          (Primrec.nat_mul.comp (primrec_nat_pow.comp hN hN)
            (primrec_nat_pow.comp hM1 hN)) hN))
  let B : ℕ × ℕ → ℕ := fun p =>
    SkolemProblem.AbcStatement.tower 4 (p.1 + p.1 + F p + 440)
  have hB : Primrec B := (primrec_tower_fixed 4).comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp hN hN) hF) (Primrec.const 440))
  have hExp : Primrec (fun p : ℕ × ℕ => 2 ^ 2 ^ B p) :=
    primrec_nat_pow.comp (Primrec.const 2)
      (primrec_nat_pow.comp (Primrec.const 2) hB)
  let H : ℕ × ℕ → ℕ := fun p =>
    1 + P p * (p.2 + 1) + p.1 * R p +
      (p.1 + 1) * ((F p + 1) * (2 * F p ^ 3)) * (p.2 + 2)
  have hH : Primrec H :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hP hM1))
        (Primrec.nat_mul.comp hN hR))
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp hN1
          (Primrec.nat_mul.comp hF1
            (Primrec.nat_mul.comp (Primrec.const 2)
              (primrec_nat_pow.comp hF (Primrec.const 3))))) hM2)
  let T : ℕ × ℕ → ℕ := fun p =>
    (p.1 + 1) * ((F p + 1) * 2 ^ 2 ^ B p) * H p + R p + 1
  have hT : Primrec T :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp hN1 (Primrec.nat_mul.comp hF1 hExp)) hH) hR)
      (Primrec.const 1)
  have hFinal : Primrec (fun p : ℕ × ℕ =>
      (p.1 + 1) * (P p * (T p + 1)) + p.1 + P p) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp hN1
          (Primrec.nat_mul.comp hP (Primrec.nat_add.comp hT (Primrec.const 1)))) hN) hP
  change Primrec (fun p : ℕ × ℕ => skolemExplicit p.1 p.2)
  simpa only [skolemExplicit, F, P, R, B, H, T] using hFinal


theorem skolem_computable_unconditional : computable_skolemExplicit :=
  skolem_primrec_unconditional.to_comp

theorem skolemPeriod_primrec : Primrec skolemPeriod := by
  unfold skolemPeriod torsionBound
  repeat' first
    | exact Primrec.id
    | exact Primrec.const _
    | apply Primrec.nat_add.comp
    | apply Primrec.nat_mul.comp
    | apply primrec_nat_pow.comp
    | apply primrec_factorial.comp

theorem signsExplicit_primrec : Primrec₂ signsExplicit := by
  change Primrec (fun p : ℕ × ℕ =>
    (fun x : ℕ => 2 ^ x)^[7] (p.1.factorial + p.2 + 490))
  apply Primrec.nat_iterate (Primrec.const 7)
  · exact Primrec.nat_add.comp
      (Primrec.nat_add.comp (primrec_factorial.comp Primrec.fst) Primrec.snd)
      (Primrec.const 490)
  · exact primrec_nat_pow.comp (Primrec.const 2) Primrec.snd

theorem skolemPeriod_pos (N : ℕ) : 0 < skolemPeriod N :=
  Nat.factorial_pos _

private theorem zero_exists_iff_descriptor_nonempty
    (Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ))
    (hZ : ∀ (p : List ℤ × List ℤ) (k : ℕ),
      recSeqList p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨
        ∃ progression ∈ (Z p).2,
          progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2)
    (p : List ℤ × List ℤ) :
    (∃ k, recSeqList p.1 p.2 k = 0) ↔ (Z p).1 ≠ [] ∨ (Z p).2 ≠ [] := by
  constructor
  · rintro ⟨k, hk⟩
    rcases (hZ p k).mp hk with hfinite | ⟨progression, hmem, _, _⟩
    · left
      intro hempty
      simp only [hempty, List.not_mem_nil] at hfinite
    · right
      intro hempty
      simp only [hempty, List.not_mem_nil] at hmem
  · rintro (hfinite | hprogressions)
    · cases heq : (Z p).1 with
      | nil => exact False.elim (hfinite heq)
      | cons j js =>
          exact ⟨j, (hZ p j).mpr (Or.inl (by simp only [heq, List.mem_cons_self]))⟩
    · cases heq : (Z p).2 with
      | nil => exact False.elim (hprogressions heq)
      | cons progression progressions =>
          refine ⟨progression.1, (hZ p progression.1).mpr (Or.inr ?_)⟩
          exact ⟨progression, by simp only [heq, List.mem_cons_self], le_rfl, rfl⟩

/-- Even a descriptor with a zero period suffices to decide existence:
every listed progression contains its starting point. -/
theorem skolemDecidable_of_zeroSet (h : SkolemZeroSet) : SkolemDecidable := by
  classical
  rcases h with ⟨Z, hcomputable, hZ⟩
  have htest : PrimrecPred (fun q : List ℕ × List (ℕ × ℕ) =>
      q.1 ≠ [] ∨ q.2 ≠ []) :=
    ((Primrec.eq.comp Primrec.fst (Primrec.const [])).not).or
      ((Primrec.eq.comp Primrec.snd (Primrec.const [])).not)
  have hc : ComputablePred (fun p : List ℤ × List ℤ =>
      (Z p).1 ≠ [] ∨ (Z p).2 ≠ []) :=
    (htest.decide.to_comp.comp hcomputable).computablePred
  exact hc.of_eq (fun p => (zero_exists_iff_descriptor_nonempty Z hZ p).symm)

/-- Removing the unconditional computability conjunct and the decision
conjunct already implied by the zero-set descriptor gives this exact reduction. -/
theorem skolemProblem_iff_five : SkolemProblem.Statement ↔
    SkolemZeroSet ∧ skolemBound_explicit ∧ positivityDecision ∧
      skolemZerosPeriodic_explicit ∧ positivity_explicit := by
  constructor
  · rintro ⟨_, hz, hb, _, hp, ht, hs⟩
    exact ⟨hz, hb, hp, ht, hs⟩
  · rintro ⟨hz, hb, hp, ht, hs⟩
    exact ⟨skolemDecidable_of_zeroSet hz, hz, hb,
      skolem_computable_unconditional, hp, ht, hs⟩

theorem skolemProblem_implies_three_explicit (h : SkolemProblem.Statement) :
    skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit := by
  rcases h with ⟨_, _, hb, _, _, ht, hs⟩
  exact ⟨hb, ht, hs⟩

theorem positivity_explicit_finite_test (h : positivity_explicit)
    (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ)
    (hu : IsSimpleRecurrence k H a u) :
    (∀ m, 0 ≤ u m) ↔ ∀ m ≤ signsExplicit k H, 0 ≤ u m := by
  exact ⟨fun hall m _ => hall m, h.2 k H a u hu⟩

end DirectArrowW8Skolem




namespace DirectArrowW8Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

/-- Eventual periodicity gives a finite zero test through `B + L`.
The archive uses a strict threshold `B < k`. -/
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

/-- A direct consequence with an enlarged bound; this does not assert
that `skolemExplicit` itself is a zero bound. -/
theorem skolemBound_add_period_of_periodic_explicit
    (h : skolemZerosPeriodic_explicit) :
    SkolemBound (fun N M => skolemExplicit N M + skolemPeriod N) := by
  intro N M c u0 hc hu hz
  rcases h N M c u0 hc hu with ⟨hL, hp⟩
  exact (zerosPeriodicFrom_finite_test hL hp).mp hz

/-- Finite exceptional zeros through the strict periodicity threshold. -/
def earlyZeros (f : ℕ → ℤ) (B : ℕ) : List ℕ :=
  (List.range (B + 1)).filter (fun j => decide (f j = 0))

/-- Progressions are recorded in precisely the `(start, period)` format
used by the archive's `SkolemZeroSet`. -/
def zeroProgressions (f : ℕ → ℤ) (L B : ℕ) : List (ℕ × ℕ) :=
  ((List.range (B + L + 1)).filter
    (fun j => decide (B < j ∧ f j = 0))).map (fun j => (j, L))

/-- Correctness of the finite exceptional set and progression descriptor.
Computability of its archive instantiation is proved below. -/
theorem zerosPeriodicFrom_zeroSet_description
    {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hperiodic : ZerosPeriodicFrom f L B) (k : ℕ) :
    f k = 0 ↔ k ∈ earlyZeros f B ∨
      ∃ progression ∈ zeroProgressions f L B,
        progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2 := by
  constructor
  · intro hk
    by_cases hsmall : k ≤ B
    · left
      simp only [earlyZeros, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hk⟩
    · let j := B + 1 + (k - (B + 1)) % L
      have hrem : (k - (B + 1)) % L < L := Nat.mod_lt _ hL
      have hremle : (k - (B + 1)) % L ≤ k - (B + 1) := Nat.mod_le _ _
      have hjB : B < j := by dsimp [j]; omega
      have hjbound : j < B + L + 1 := by dsimp [j]; omega
      have hjk : j ≤ k := by dsimp [j]; omega
      have hdecomp : B + 1 + (k - (B + 1)) = k := by omega
      have hmod : j % L = k % L := by
        calc
          j % L = (B + 1 + (k - (B + 1))) % L := by
            simp only [j, Nat.add_mod, Nat.mod_mod]
          _ = k % L := congrArg (fun x : ℕ => x % L) hdecomp
      have hjzero : f j = 0 :=
        (hperiodic k j (by omega) hjB hmod.symm).mp hk
      right
      refine ⟨(j, L), ?_, hjk, hmod.symm⟩
      apply List.mem_map.mpr
      refine ⟨j, ?_, rfl⟩
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hjbound, hjB, hjzero⟩
  · rintro (hfinite | ⟨progression, hprogression, hstart, hmod⟩)
    · have h : k < B + 1 ∧ f k = 0 := by
        simpa only [earlyZeros, List.mem_filter, List.mem_range, decide_eq_true_eq]
          using hfinite
      exact h.2
    · rcases List.mem_map.mp hprogression with ⟨j, hj, rfl⟩
      have h : j < B + L + 1 ∧ B < j ∧ f j = 0 := by
        simpa only [List.mem_filter, List.mem_range, decide_eq_true_eq] using hj
      exact (hperiodic j k h.2.1 (lt_of_lt_of_le h.2.1 hstart) hmod.symm).mp h.2.2


end DirectArrowW8Skolem



namespace DirectArrowW8Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

private theorem primrec_nat_list_sum : Primrec (List.sum : List ℕ → ℕ) := by
  apply (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons z zs ih =>
      simpa only [id_eq, List.foldr_cons, List.sum_cons] using congrArg (fun v : ℕ => z + v) ih

theorem inputHeight_primrec : Primrec inputHeight :=
  primrec_nat_list_sum.comp
    (Primrec.list_map Primrec.list_append (int_natAbs_primrec.comp Primrec.snd))

private def inputBound (p : List ℤ × List ℤ) : ℕ :=
  skolemExplicit p.1.length (inputHeight p)

private def inputPeriod (p : List ℤ × List ℤ) : ℕ :=
  skolemPeriod p.1.length

private theorem primrec_inputBound : Primrec inputBound :=
  skolem_primrec_unconditional.comp (Primrec.list_length.comp Primrec.fst) inputHeight_primrec

private theorem primrec_inputPeriod : Primrec inputPeriod :=
  skolemPeriod_primrec.comp (Primrec.list_length.comp Primrec.fst)

private def zeroDescriptor (p : List ℤ × List ℤ) : List ℕ × List (ℕ × ℕ) :=
  (earlyZeros (recSeqList p.1 p.2) (inputBound p),
    zeroProgressions (recSeqList p.1 p.2) (inputPeriod p) (inputBound p))

private theorem primrec_zeroDescriptor : Primrec zeroDescriptor := by
  have hz : PrimrecRel (fun j (p : List ℤ × List ℤ) => recSeqList p.1 p.2 j = 0) :=
    Primrec.eq.comp (recSeqList_primrec.comp Primrec.snd Primrec.fst) (Primrec.const 0)
  have hbz : PrimrecRel (fun j (p : List ℤ × List ℤ) =>
      inputBound p < j ∧ recSeqList p.1 p.2 j = 0) :=
    (Primrec.nat_lt.comp (primrec_inputBound.comp Primrec.snd) Primrec.fst).and hz
  have he : Primrec (fun p : List ℤ × List ℤ =>
      earlyZeros (recSeqList p.1 p.2) (inputBound p)) :=
    hz.listFilter.comp (Primrec.list_range.comp (Primrec.succ.comp primrec_inputBound)) Primrec.id
  have ht : Primrec (fun p : List ℤ × List ℤ =>
      zeroProgressions (recSeqList p.1 p.2) (inputPeriod p) (inputBound p)) :=
    Primrec.list_map
      (hbz.listFilter.comp
        (Primrec.list_range.comp
          (Primrec.succ.comp (Primrec.nat_add.comp primrec_inputBound primrec_inputPeriod)))
        Primrec.id)
      (Primrec.snd.pair (primrec_inputPeriod.comp Primrec.fst))
  exact he.pair ht

/-- The periodicity clause alone yields the archive's computable zero-set descriptor. -/
theorem skolemZeroSet_of_periodic_explicit
    (h : skolemZerosPeriodic_explicit) : SkolemZeroSet := by
  refine ⟨zeroDescriptor, primrec_zeroDescriptor.to_comp, ?_⟩
  intro p k
  rcases h p.1.length (inputHeight p) (fun i => p.1.get i)
    (fun i => p.2.getD i 0) (inputHeight_coeff p)
    (fun i => inputHeight_init p i) with ⟨hL, hp⟩
  exact zerosPeriodicFrom_zeroSet_description hL hp k

theorem skolemDecidable_of_periodic_explicit
    (h : skolemZerosPeriodic_explicit) : SkolemDecidable :=
  skolemDecidable_of_zeroSet (skolemZeroSet_of_periodic_explicit h)

private theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have hh : Primrec (fun a => (f a).foldr (fun b acc => p a b && acc) true) :=
    Primrec.list_foldr hf (Primrec.const true)
      (Primrec.and.comp
        (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  apply hh.of_eq
  intro a
  generalize f a = l
  induction l with
  | nil => rfl
  | cons b bs ih => simpa only [List.foldr_cons, List.all_cons] using congrArg (fun t => p a b && t) ih

private def positivityTest (p : List ℤ × List ℤ) : Bool :=
  (List.range (signsExplicit p.1.length (inputHeight p) + 1)).all
    (fun m => decide (0 ≤ listRecurrence p.1 p.2 m))

private theorem primrec_positivityTest : Primrec positivityTest := by
  apply primrec_list_all
  · exact Primrec.list_range.comp
      (Primrec.succ.comp
        (signsExplicit_primrec.comp (Primrec.list_length.comp Primrec.fst) inputHeight_primrec))
  · exact int_nonneg_primrec.decide.comp₂ listRecurrence_primrec

/-- Bounded sign testing supplies precisely the Boolean algorithm required by
  the archive, with no simplicity test needed on the input. -/
theorem positivityDecision_of_explicit (h : positivity_explicit) : positivityDecision := by
  refine ⟨positivityTest, primrec_positivityTest.to_comp, ?_⟩
  intro a init hs
  have hsimple := isSimpleRecurrence_of_isSimpleList a init hs
  have hc := positivity_explicit_finite_test h _ _ _ _ hsimple
  change (List.range (signsExplicit a.length (inputHeight (a, init)) + 1)).all
    (fun m => decide (0 ≤ listRecurrence a init m)) = true ↔ _
  constructor
  · intro ht
    apply hc.mpr
    intro m hm
    exact of_decide_eq_true ((List.all_eq_true.mp ht) m (List.mem_range.mpr (by omega)))
  · intro ht
    apply List.all_eq_true.mpr
    intro m hm
    exact decide_eq_true (ht m)

theorem skolemProblem_iff_three_explicit :
    SkolemProblem.Statement ↔
      skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit := by
  constructor
  · exact skolemProblem_implies_three_explicit
  · rintro ⟨hb, ht, hp⟩
    have hz := skolemZeroSet_of_periodic_explicit ht
    exact ⟨skolemDecidable_of_zeroSet hz, hz, hb, skolem_computable_unconditional,
      positivityDecision_of_explicit hp, ht, hp⟩

end DirectArrowW8Skolem


set_option maxHeartbeats 1600000

namespace DirectArrowW8Tate

open SzpiroConjectureSharp.Corollaries
open SzpiroConjectureSharp.Corollaries.ConductorCount
open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

/-- Exact-order bridge, with the nonzero condition obtained from the negative divisibility. -/
theorem valuation_eq_of_pow_dvd_not_dvd
    {x : ℤ_[p]} {n : ℕ}
    (hlo : (p : ℤ_[p]) ^ n ∣ x)
    (hhi : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by
    intro h
    apply hhi
    rw [h]
    exact dvd_zero _
  have hle : n ≤ x.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation x hx n).mp
      (Ideal.mem_span_singleton.mpr hlo)
  have hnle : ¬ n + 1 ≤ x.valuation := by
    intro h
    exact hhi (Ideal.mem_span_singleton.mp
      ((PadicInt.mem_span_pow_iff_le_valuation x hx (n + 1)).mpr h))
  omega

/-- The identity change of variables gives an integral model. -/
theorem isModelOf_baseChange (W : WeierstrassCurve ℤ_[p]) :
    IsModelOf W (W.baseChange ℚ_[p]) := by
  exact ⟨1, by simp⟩

/-- The exact natural-number feasibility condition needed to insert an Ogg witness. -/
theorem conductorExponent_add_component_le_of_feasible
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    {κ : KodairaSymbol}
    (hmodel : IsModelOf W E) (htate : IsTateForm W κ)
    (hfeasible : κ.componentCount ≤ W.Δ.valuation + 1) :
    conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1 := by
  have hw : W.Δ.valuation + 1 - κ.componentCount ∈ oggValues E := by
    exact ⟨W, κ, hmodel, htate, Nat.sub_add_cancel hfeasible⟩
  have hbound : conductorExponent E ≤ W.Δ.valuation + 1 - κ.componentCount :=
    Nat.sInf_le hw
  omega

private theorem pow_dvd_mul_orders {R : Type*} [CommRing R] {q x y : R}
    {a b : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y) :
    q ^ (a + b) ∣ x * y := by
  simpa only [pow_add] using mul_dvd_mul hx hy

private theorem pow_dvd_pow_orders {R : Type*} [CommRing R] {q x : R}
    {a : ℕ} (hx : q ^ a ∣ x) (b : ℕ) : q ^ (a * b) ∣ x ^ b := by
  rcases hx with ⟨c, rfl⟩
  refine ⟨c ^ b, ?_⟩
  rw [mul_pow, pow_mul]

private theorem lower_order {R : Type*} [CommRing R] {q x : R}
    {a b : ℕ} (h : a ≤ b) (hx : q ^ b ∣ x) : q ^ a ∣ x :=
  dvd_trans (pow_dvd_pow q h) hx

private theorem b_orders_of_coefficient_orders
    {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ j₂ j₄ j₆ j₈ : ℕ}
    (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆)
    (h₂₁ : j₂ ≤ i₁ * 2) (h₂₂ : j₂ ≤ i₂)
    (h₄₁ : j₄ ≤ i₄) (h₄₂ : j₄ ≤ i₁ + i₃)
    (h₆₁ : j₆ ≤ i₃ * 2) (h₆₂ : j₆ ≤ i₆)
    (h₈₁ : j₈ ≤ i₁ * 2 + i₆) (h₈₂ : j₈ ≤ i₂ + i₆)
    (h₈₃ : j₈ ≤ i₁ + i₃ + i₄) (h₈₄ : j₈ ≤ i₂ + i₃ * 2)
    (h₈₅ : j₈ ≤ i₄ * 2) :
    (p : ℤ_[p]) ^ j₂ ∣ W.b₂ ∧ (p : ℤ_[p]) ^ j₄ ∣ W.b₄ ∧
      (p : ℤ_[p]) ^ j₆ ∣ W.b₆ ∧ (p : ℤ_[p]) ^ j₈ ∣ W.b₈ := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₆⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_add (lower_order h₂₁ (pow_dvd_pow_orders h₁ 2))
      (dvd_mul_of_dvd_right (lower_order h₂₂ h₂) 4)
  · exact dvd_add (dvd_mul_of_dvd_right (lower_order h₄₁ h₄) 2)
      (lower_order h₄₂ (pow_dvd_mul_orders h₁ h₃))
  · exact dvd_add (lower_order h₆₁ (pow_dvd_pow_orders h₃ 2))
      (dvd_mul_of_dvd_right (lower_order h₆₂ h₆) 4)
  · change (p : ℤ_[p]) ^ j₈ ∣
      W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ +
        W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2
    apply dvd_sub
    · apply dvd_add
      · apply dvd_sub
        · apply dvd_add
          · exact lower_order h₈₁ (pow_dvd_mul_orders (pow_dvd_pow_orders h₁ 2) h₆)
          · have hh := dvd_mul_of_dvd_right
              (lower_order h₈₂ (pow_dvd_mul_orders h₂ h₆)) 4
            simpa only [mul_assoc] using hh
        · exact lower_order h₈₃ (pow_dvd_mul_orders (pow_dvd_mul_orders h₁ h₃) h₄)
      · exact lower_order h₈₄ (pow_dvd_mul_orders h₂ (pow_dvd_pow_orders h₃ 2))
    · exact lower_order h₈₅ (pow_dvd_pow_orders h₄ 2)

private theorem disc_order_of_b_orders
    {W : WeierstrassCurve ℤ_[p]} {j₂ j₄ j₆ j₈ k : ℕ}
    (h : (p : ℤ_[p]) ^ j₂ ∣ W.b₂ ∧ (p : ℤ_[p]) ^ j₄ ∣ W.b₄ ∧
      (p : ℤ_[p]) ^ j₆ ∣ W.b₆ ∧ (p : ℤ_[p]) ^ j₈ ∣ W.b₈)
    (hk₁ : k ≤ j₂ * 2 + j₈) (hk₂ : k ≤ j₄ * 3)
    (hk₃ : k ≤ j₆ * 2) (hk₄ : k ≤ j₂ + j₄ + j₆) :
    (p : ℤ_[p]) ^ k ∣ W.Δ := by
  rcases h with ⟨h₂, h₄, h₆, h₈⟩
  change (p : ℤ_[p]) ^ k ∣
    -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 +
      9 * W.b₂ * W.b₄ * W.b₆
  apply dvd_add
  · apply dvd_sub
    · apply dvd_sub
      · have hh := dvd_neg.mpr
          (lower_order hk₁ (pow_dvd_mul_orders (pow_dvd_pow_orders h₂ 2) h₈))
        simpa only [neg_mul] using hh
      · exact dvd_mul_of_dvd_right (lower_order hk₂ (pow_dvd_pow_orders h₄ 3)) 8
    · exact dvd_mul_of_dvd_right (lower_order hk₃ (pow_dvd_pow_orders h₆ 2)) 27
  · have hh := dvd_mul_of_dvd_right
      (lower_order hk₄ (pow_dvd_mul_orders (pow_dvd_mul_orders h₂ h₄) h₆)) 9
    simpa only [mul_assoc] using hh

private theorem cusp_disc_order
    {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin W) :
    (p : ℤ_[p]) ^ 2 ∣ W.Δ := by
  rcases h with ⟨h₃, h₄, h₆, h₂⟩
  have hb₄ : (p : ℤ_[p]) ∣ W.b₄ :=
    dvd_add (dvd_mul_of_dvd_right h₄ 2) (dvd_mul_of_dvd_right h₃ W.a₁)
  have hb₆ : (p : ℤ_[p]) ∣ W.b₆ := by
    change (p : ℤ_[p]) ∣ W.a₃ ^ 2 + 4 * W.a₆
    apply dvd_add
    · rw [pow_two]
      exact dvd_mul_of_dvd_left h₃ W.a₃
    · exact dvd_mul_of_dvd_right h₆ 4
  apply disc_order_of_b_orders (j₂ := 1) (j₄ := 1) (j₆ := 1) (j₈ := 0)
  · exact ⟨by simpa using h₂, by simpa using hb₄, by simpa using hb₆, by simp⟩
  all_goals omega

private theorem typeIV_disc_order
    {W : WeierstrassCurve ℤ_[p]} (h : IsTateForm W .typeIV) :
    (p : ℤ_[p]) ^ 3 ∣ W.Δ := by
  have hb₄ : (p : ℤ_[p]) ∣ W.b₄ :=
    dvd_add (dvd_mul_of_dvd_right h.1.2.1 2) (dvd_mul_of_dvd_right h.1.1 W.a₁)
  have hb₆ : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := by
    change (p : ℤ_[p]) ^ 2 ∣ W.a₃ ^ 2 + 4 * W.a₆
    apply dvd_add
    · simpa only [pow_one, Nat.cast_ofNat] using pow_dvd_pow_orders
        (by simpa only [pow_one, Nat.cast_ofNat] using h.1.1 : (p : ℤ_[p]) ^ 1 ∣ W.a₃) 2
    · exact dvd_mul_of_dvd_right h.2.1 4
  apply disc_order_of_b_orders (j₂ := 1) (j₄ := 1) (j₆ := 2) (j₈ := 3)
  · exact ⟨by simpa only [pow_one, Nat.cast_ofNat] using h.1.2.2.2,
      by simpa only [pow_one, Nat.cast_ofNat] using hb₄, hb₆, h.2.2.1⟩
  all_goals omega

/-- An additive Tate symbol has discriminant order at least its component count. -/
theorem additive_disc_divisibility
    {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol}
    (h : IsTateForm W κ) (hadd : ∀ n, κ ≠ .typeI n) :
    (p : ℤ_[p]) ^ κ.componentCount ∣ W.Δ := by
  cases κ with
  | typeI n => exact (hadd n rfl).elim
  | typeII =>
      exact lower_order (by norm_num [KodairaSymbol.componentCount]) (cusp_disc_order h.1)
  | typeIII => simpa only [KodairaSymbol.componentCount] using cusp_disc_order h.1
  | typeIV => simpa only [KodairaSymbol.componentCount] using typeIV_disc_order h
  | typeIStar n =>
      cases n with
      | zero =>
          have hb := b_orders_of_coefficient_orders (j₂ := 1) (j₄ := 2) (j₆ := 3)
            (j₈ := 4) h.1 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          apply disc_order_of_b_orders hb <;> norm_num [KodairaSymbol.componentCount]
      | succ n =>
          have hb := b_orders_of_coefficient_orders (j₂ := 1) (j₄ := (n + 6) / 2)
            (j₆ := n + 4) (j₈ := n + 5) h.1.1 (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          apply disc_order_of_b_orders hb <;> simp only [KodairaSymbol.componentCount] <;> omega
  | typeIVStar =>
      have hb := b_orders_of_coefficient_orders (j₂ := 2) (j₄ := 3) (j₆ := 4)
        (j₈ := 6) h.1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      apply disc_order_of_b_orders hb <;> norm_num [KodairaSymbol.componentCount]
  | typeIIIStar =>
      have hb := b_orders_of_coefficient_orders (j₂ := 2) (j₄ := 3) (j₆ := 5)
        (j₈ := 6) h.1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      apply disc_order_of_b_orders hb <;> norm_num [KodairaSymbol.componentCount]
  | typeIIStar =>
      have hb := b_orders_of_coefficient_orders (j₂ := 2) (j₄ := 4) (j₆ := 5)
        (j₈ := 7) h.1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      apply disc_order_of_b_orders hb <;> norm_num [KodairaSymbol.componentCount]

/-- All nine pattern branches give the required discriminant divisibility. -/
theorem isTateForm_disc_divisibility
    {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol} (h : IsTateForm W κ) :
    (p : ℤ_[p]) ^ (κ.componentCount - 1) ∣ W.Δ := by
  classical
  by_cases hi : ∃ n, κ = .typeI n
  · rcases hi with ⟨n, rfl⟩
    apply lower_order (b := n) _ h.1
    simp only [KodairaSymbol.componentCount]
    omega
  · exact lower_order (Nat.sub_le _ _)
      (additive_disc_divisibility h (by simpa only [not_exists] using hi))

/-- Once all integral models are nonsingular and bad, no zero Ogg witness exists. -/
theorem zero_not_mem_oggValues_of_all_models_bad
    {E : WeierstrassCurve ℚ_[p]}
    (hnonzero : ∀ W : WeierstrassCurve ℤ_[p], IsModelOf W E → W.Δ ≠ 0)
    (hbad : ∀ W : WeierstrassCurve ℤ_[p], IsModelOf W E → (p : ℤ_[p]) ∣ W.Δ) :
    0 ∉ oggValues E := by
  classical
  rintro ⟨W, κ, hm, ht, heq⟩
  by_cases hi : ∃ n, κ = .typeI n
  · rcases hi with ⟨n, rfl⟩
    have hv := valuation_eq_of_pow_dvd_not_dvd ht.1 ht.2.1
    have hn : n = 0 := by
      simp only [KodairaSymbol.componentCount, hv, zero_add] at heq
      omega
    rw [hn] at ht
    exact ht.2.1 (by simpa only [zero_add, pow_one] using hbad W hm)
  · have hadd : ∀ n, κ ≠ .typeI n := by simpa only [not_exists] using hi
    have hv : κ.componentCount ≤ W.Δ.valuation :=
      (PadicInt.mem_span_pow_iff_le_valuation W.Δ (hnonzero W hm) κ.componentCount).mp
        (Ideal.mem_span_singleton.mpr (additive_disc_divisibility ht hadd))
    omega

private theorem models_variableChange
    {E : WeierstrassCurve ℚ_[p]} {W W' : WeierstrassCurve ℤ_[p]}
    (hm : IsModelOf W E) (hm' : IsModelOf W' E) :
    ∃ C : VariableChange ℚ_[p], C • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p] := by
  rcases hm with ⟨C, hC⟩
  rcases hm' with ⟨C', hC'⟩
  refine ⟨C' * C⁻¹, ?_⟩
  rw [← hC, mul_smul, inv_smul_smul, hC']

theorem model_discriminant_ne_zero
    {E : WeierstrassCurve ℚ_[p]} {W W' : WeierstrassCurve ℤ_[p]}
    (hm : IsModelOf W E) (hm' : IsModelOf W' E) (hΔ : W.Δ ≠ 0) : W'.Δ ≠ 0 := by
  rcases models_variableChange hm hm' with ⟨C, hC⟩
  have hd : (W'.Δ : ℚ_[p]) = (C.u⁻¹ : ℚ_[p]) ^ 12 * (W.Δ : ℚ_[p]) := by
    have hh := congrArg WeierstrassCurve.Δ hC
    rw [WeierstrassCurve.variableChange_Δ] at hh
    simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, PadicInt.algebraMap_apply,
      Units.val_inv_eq_inv_val] using hh.symm
  have hco : (W'.Δ : ℚ_[p]) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Units.ne_zero C.u))) (PadicInt.coe_ne_zero.mpr hΔ)
  exact PadicInt.coe_ne_zero.mp hco

/-- A unit c₄ and positive discriminant order rule out every good integral model. -/
theorem all_models_bad_of_multiplicative
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]} {n : ℕ}
    (hm : IsModelOf W E) (hn : 1 ≤ n)
    (hlo : (p : ℤ_[p]) ^ n ∣ W.Δ)
    (hhi : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ)
    (hc : ¬ (p : ℤ_[p]) ∣ W.c₄) :
    ∀ W' : WeierstrassCurve ℤ_[p], IsModelOf W' E → (p : ℤ_[p]) ∣ W'.Δ := by
  intro W' hm'
  by_contra hgood
  have hΔ : W.Δ ≠ 0 := by
    intro h
    exact hhi (by rw [h]; exact dvd_zero _)
  have hc₄ : W.c₄ ≠ 0 := by
    intro h
    exact hc (by rw [h]; exact dvd_zero _)
  have hvΔ : W.Δ.valuation = n := valuation_eq_of_pow_dvd_not_dvd hlo hhi
  have hv₄ : W.c₄.valuation = 0 :=
    valuation_eq_of_pow_dvd_not_dvd (by simp) (by simpa only [zero_add, pow_one] using hc)
  have hvΔ' : W'.Δ.valuation = 0 :=
    valuation_eq_of_pow_dvd_not_dvd (by simp) (by simpa only [zero_add, pow_one] using hgood)
  rcases models_variableChange hm hm' with ⟨C, hC⟩
  have hd : (W'.Δ : ℚ_[p]) = (C.u⁻¹ : ℚ_[p]) ^ 12 * (W.Δ : ℚ_[p]) := by
    have hh := congrArg WeierstrassCurve.Δ hC
    rw [WeierstrassCurve.variableChange_Δ] at hh
    simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, PadicInt.algebraMap_apply,
      Units.val_inv_eq_inv_val] using hh.symm
  have hc' : (W'.c₄ : ℚ_[p]) = (C.u⁻¹ : ℚ_[p]) ^ 4 * (W.c₄ : ℚ_[p]) := by
    have hh := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄] at hh
    simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, PadicInt.algebraMap_apply,
      Units.val_inv_eq_inv_val] using hh.symm
  have hvalΔ := congrArg Padic.valuation hd
  rw [Padic.valuation_mul (pow_ne_zero _ (inv_ne_zero (Units.ne_zero C.u)))
    (PadicInt.coe_ne_zero.mpr hΔ), Padic.valuation_pow,
    PadicInt.valuation_coe, PadicInt.valuation_coe, hvΔ, hvΔ'] at hvalΔ
  have hval₄ := congrArg Padic.valuation hc'
  rw [Padic.valuation_mul (pow_ne_zero _ (inv_ne_zero (Units.ne_zero C.u)))
    (PadicInt.coe_ne_zero.mpr hc₄), Padic.valuation_pow,
    PadicInt.valuation_coe, PadicInt.valuation_coe, hv₄] at hval₄
  have hnonneg : (0 : ℤ) ≤ (W'.c₄.valuation : ℤ) := Int.natCast_nonneg _
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  norm_num only [Nat.cast_zero, Nat.cast_ofNat, add_zero] at hvalΔ hval₄
  omega

/-- For a nonsingular integral equation the Ogg upper bound follows for every symbol. -/
theorem conductorExponent_add_component_le_of_nonsingular
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    {κ : KodairaSymbol} (hmodel : IsModelOf W E) (htate : IsTateForm W κ)
    (hΔ : W.Δ ≠ 0) :
    conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1 := by
  have hv : κ.componentCount - 1 ≤ W.Δ.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation W.Δ hΔ (κ.componentCount - 1)).mp
      (Ideal.mem_span_singleton.mpr (isTateForm_disc_divisibility htate))
  have hc : 1 ≤ κ.componentCount := by
    cases κ <;> simp only [KodairaSymbol.componentCount] <;> omega
  apply conductorExponent_add_component_le_of_feasible hmodel htate
  omega

/-- The all-symbol bound in the usual elliptic-curve setting. -/
theorem conductorExponent_add_component_le_of_isElliptic
    {E : WeierstrassCurve ℚ_[p]} [E.IsElliptic]
    {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol}
    (hm : IsModelOf W E) (ht : IsTateForm W κ) :
    conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1 := by
  apply conductorExponent_add_component_le_of_nonsingular hm ht
  rcases hm with ⟨C, hC⟩
  apply PadicInt.coe_ne_zero.mp
  have hd : (W.Δ : ℚ_[p]) = (C.u⁻¹ : ℚ_[p]) ^ 12 * E.Δ := by
    have hh := congrArg WeierstrassCurve.Δ hC
    rw [WeierstrassCurve.variableChange_Δ] at hh
    simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, PadicInt.algebraMap_apply,
      Units.val_inv_eq_inv_val] using hh.symm
  rw [hd]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Units.ne_zero C.u))) E.isUnit_Δ.ne_zero

/-- No feasibility is hidden by truncating natural subtraction in `oggValues`. -/
theorem conductorExponent_add_component_le_iff
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    {κ : KodairaSymbol}
    (hmodel : IsModelOf W E) (htate : IsTateForm W κ) :
    conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1 ↔
      κ.componentCount ≤ W.Δ.valuation + 1 := by
  constructor
  · omega
  · exact conductorExponent_add_component_le_of_feasible hmodel htate

theorem isTateForm_typeI_zero
    {W : WeierstrassCurve ℤ_[p]} (hgood : ¬ (p : ℤ_[p]) ∣ W.Δ) :
    IsTateForm W (.typeI 0) := by
  change (p : ℤ_[p]) ^ 0 ∣ W.Δ ∧
    ¬ (p : ℤ_[p]) ^ (0 + 1) ∣ W.Δ ∧ (0 = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  exact ⟨by simp, by simpa using hgood, Or.inl rfl⟩

theorem isTateForm_typeI_of_orders
    {W : WeierstrassCurve ℤ_[p]} {n : ℕ}
    (hlo : (p : ℤ_[p]) ^ n ∣ W.Δ)
    (hhi : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ)
    (hc : ¬ (p : ℤ_[p]) ∣ W.c₄) :
    IsTateForm W (.typeI n) := by
  exact ⟨hlo, hhi, Or.inr hc⟩

theorem conductorExponent_eq_zero_of_good
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    (hmodel : IsModelOf W E) (hgood : ¬ (p : ℤ_[p]) ∣ W.Δ) :
    conductorExponent E = 0 := by
  have ht := isTateForm_typeI_zero hgood
  have hv : W.Δ.valuation = 0 :=
    valuation_eq_of_pow_dvd_not_dvd (by simp) (by simpa using hgood)
  have hw : 0 ∈ oggValues E := by
    refine ⟨W, .typeI 0, hmodel, ht, ?_⟩
    simp [KodairaSymbol.componentCount, hv]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hw)

/-- A multiplicative Tate form supplies the actual Ogg witness `1`. -/
theorem one_mem_oggValues_of_multiplicative
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    {n : ℕ} (hmodel : IsModelOf W E) (hn : 1 ≤ n)
    (hlo : (p : ℤ_[p]) ^ n ∣ W.Δ)
    (hhi : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ)
    (hc : ¬ (p : ℤ_[p]) ∣ W.c₄) : 1 ∈ oggValues E := by
  refine ⟨W, .typeI n, hmodel, isTateForm_typeI_of_orders hlo hhi hc, ?_⟩
  have hv := valuation_eq_of_pow_dvd_not_dvd hlo hhi
  simp only [KodairaSymbol.componentCount, max_eq_left hn, hv]
  omega

theorem conductorExponent_le_one_of_multiplicative
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    {n : ℕ} (hmodel : IsModelOf W E) (hn : 1 ≤ n)
    (hlo : (p : ℤ_[p]) ^ n ∣ W.Δ)
    (hhi : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ)
    (hc : ¬ (p : ℤ_[p]) ∣ W.c₄) : conductorExponent E ≤ 1 := by
  exact Nat.sInf_le (one_mem_oggValues_of_multiplicative hmodel hn hlo hhi hc)

theorem conductorExponent_pos_of_nonempty_of_zero_not_mem
    {E : WeierstrassCurve ℚ_[p]} (hne : (oggValues E).Nonempty)
    (hzero : 0 ∉ oggValues E) : 0 < conductorExponent E := by
  have hm : conductorExponent E ∈ oggValues E := Nat.sInf_mem hne
  have hne0 : conductorExponent E ≠ 0 := by
    intro h
    exact hzero (h ▸ hm)
  omega

theorem conductorExponent_eq_one_of_multiplicative_of_zero_not_mem
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    {n : ℕ} (hmodel : IsModelOf W E) (hn : 1 ≤ n)
    (hlo : (p : ℤ_[p]) ^ n ∣ W.Δ)
    (hhi : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ)
    (hc : ¬ (p : ℤ_[p]) ∣ W.c₄) (hzero : 0 ∉ oggValues E) :
    conductorExponent E = 1 := by
  have hw := one_mem_oggValues_of_multiplicative hmodel hn hlo hhi hc
  have hupper : conductorExponent E ≤ 1 := Nat.sInf_le hw
  have hlower := conductorExponent_pos_of_nonempty_of_zero_not_mem ⟨1, hw⟩ hzero
  omega

/-- The complete multiplicative conductor equality, without a zero-exclusion hypothesis. -/
theorem conductorExponent_eq_one_of_multiplicative
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    {n : ℕ} (hmodel : IsModelOf W E) (hn : 1 ≤ n)
    (hlo : (p : ℤ_[p]) ^ n ∣ W.Δ)
    (hhi : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ)
    (hc : ¬ (p : ℤ_[p]) ∣ W.c₄) : conductorExponent E = 1 := by
  have hΔ : W.Δ ≠ 0 := by
    intro h
    exact hhi (by rw [h]; exact dvd_zero _)
  apply conductorExponent_eq_one_of_multiplicative_of_zero_not_mem hmodel hn hlo hhi hc
  exact zero_not_mem_oggValues_of_all_models_bad
    (fun W' hm' => model_discriminant_ne_zero hmodel hm' hΔ)
    (all_models_bad_of_multiplicative hmodel hn hlo hhi hc)

section NumberField

open IsDedekindDomain NumberField

variable {F : Type} [Field F] [NumberField F]

/-- The parallel `sInf` bridge for the archive's number-field minimal discriminant. -/
theorem minDiscOrd_le_of_model
    {v : HeightOneSpectrum (𝓞 F)} {W W' : WeierstrassCurve F} {n : ℕ}
    (hmodel : IsModelAt v W W') (hord : ¬ DivAt v W'.Δ (n + 1)) :
    minDiscOrd v W ≤ n := by
  exact Nat.sInf_le ⟨W', hmodel, hord⟩

theorem minDiscOrd_eq_zero_of_good
    {v : HeightOneSpectrum (𝓞 F)} {W W' : WeierstrassCurve F}
    (hmodel : IsModelAt v W W') (hgood : ¬ DivAt v W'.Δ 1) :
    minDiscOrd v W = 0 := by
  exact Nat.eq_zero_of_le_zero (minDiscOrd_le_of_model hmodel hgood)

theorem condExp_eq_zero_of_good
    {v : HeightOneSpectrum (𝓞 F)} {W W' : WeierstrassCurve F}
    (hmodel : IsModelAt v W W') (hgood : ¬ DivAt v W'.Δ 1) :
    condExp v W = 0 := by
  simp [condExp, minDiscOrd_eq_zero_of_good hmodel hgood]

theorem condExp_le_two (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp v W ≤ 2 := by
  classical
  unfold condExp
  split_ifs <;> omega

theorem condExp_eq_one_of_minimal_multiplicative
    {v : HeightOneSpectrum (𝓞 F)} {W W' : WeierstrassCurve F}
    (hpositive : minDiscOrd v W ≠ 0)
    (hmodel : IsModelAt v W W')
    (hminimal : ¬ DivAt v W'.Δ (minDiscOrd v W + 1))
    (hc : ¬ DivAt v W'.c₄ 1) : condExp v W = 1 := by
  classical
  simp only [condExp, ite_eq_right hpositive]
  exact ite_eq_left ⟨W', hmodel, hminimal, hc⟩

end NumberField

/-- The integral equation labelled 11a1: y² + y = x³ - x² - 10x - 20. -/
def elevenA1 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

theorem elevenA1_discriminant : elevenA1.Δ = -(11 ^ 5 : ℤ) := by
  norm_num [elevenA1, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem elevenA1_c4 : elevenA1.c₄ = 496 := by
  norm_num [elevenA1, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]

theorem elevenA1_isModelOf :
    IsModelOf (elevenA1.baseChange ℤ_[p])
      ((elevenA1.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  change elevenA1.map ((algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ)) =
    elevenA1.map ((algebraMap ℤ_[p] ℚ_[p]).comp (algebraMap ℤ ℤ_[p]))
  exact congrArg (fun f : ℤ →+* ℚ_[p] => elevenA1.map f) (Subsingleton.elim _ _)

private theorem elevenA1_delta_local :
    (elevenA1.baseChange ℤ_[p]).Δ = ((-(11 ^ 5) : ℤ) : ℤ_[p]) := by
  simp [WeierstrassCurve.baseChange, elevenA1_discriminant]

private theorem elevenA1_c4_local :
    (elevenA1.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
  simp [WeierstrassCurve.baseChange, elevenA1_c4]

/-- Positive controls: all four displayed primes have conductor exponent zero. -/
theorem elevenA1_good_primes (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    conductorExponent ((elevenA1.baseChange ℚ).baseChange ℚ_[p]) = 0 := by
  apply conductorExponent_eq_zero_of_good elevenA1_isModelOf
  rw [elevenA1_delta_local]
  have h : ¬ (p : ℤ) ^ 1 ∣ -(11 ^ 5 : ℤ) := by
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  simpa only [pow_one, Nat.cast_ofNat] using
    (mt (PadicInt.pow_p_dvd_int_iff (p := p) 1 (-(11 ^ 5 : ℤ))).mp h)

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Negative control at the bad prime: the equation has type I₅, not type I₀. -/
theorem elevenA1_typeI_five :
    IsTateForm (elevenA1.baseChange ℤ_[11]) (.typeI 5) := by
  apply isTateForm_typeI_of_orders
  · rw [elevenA1_delta_local]
    exact (PadicInt.pow_p_dvd_int_iff (p := 11) 5 (-(11 ^ 5 : ℤ))).mpr (by norm_num)
  · rw [elevenA1_delta_local]
    exact mt (PadicInt.pow_p_dvd_int_iff (p := 11) 6 (-(11 ^ 5 : ℤ))).mp (by norm_num)
  · rw [elevenA1_c4_local]
    simpa only [pow_one, Nat.cast_ofNat] using
      (mt (PadicInt.pow_p_dvd_int_iff (p := 11) 1 (496 : ℤ)).mp (by norm_num))

theorem elevenA1_not_typeI_zero :
    ¬ IsTateForm (elevenA1.baseChange ℤ_[11]) (.typeI 0) := by
  intro h
  have hd : (11 : ℤ_[11]) ∣ (elevenA1.baseChange ℤ_[11]).Δ := by
    rw [elevenA1_delta_local]
    simpa only [pow_one, Nat.cast_ofNat] using
      ((PadicInt.pow_p_dvd_int_iff (p := 11) 1 (-(11 ^ 5 : ℤ))).mpr (by norm_num))
  exact h.2.1 (by simpa only [zero_add, pow_one, Nat.cast_ofNat] using hd)

theorem elevenA1_conductorExponent_le_one :
    conductorExponent ((elevenA1.baseChange ℚ).baseChange ℚ_[11]) ≤ 1 := by
  exact conductorExponent_le_one_of_multiplicative elevenA1_isModelOf
    (by norm_num : 1 ≤ 5) elevenA1_typeI_five.1 elevenA1_typeI_five.2.1
    (elevenA1_typeI_five.2.2.resolve_left (by norm_num))

theorem elevenA1_conductorExponent_eq_one :
    conductorExponent ((elevenA1.baseChange ℚ).baseChange ℚ_[11]) = 1 := by
  exact conductorExponent_eq_one_of_multiplicative elevenA1_isModelOf
    (by norm_num : 1 ≤ 5) elevenA1_typeI_five.1 elevenA1_typeI_five.2.1
    (elevenA1_typeI_five.2.2.resolve_left (by norm_num))


end DirectArrowW8Tate


namespace DirectArrowW8Tate

open SzpiroConjectureSharp.Corollaries.ConductorCount

/-- Exactly isolates the remaining raw Tate-form nonsingularity obligation. -/
theorem conductorExponent_add_component_le_iff_nonsingular_or_one_component
    {p : ℕ} [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} {W : WeierstrassCurve ℤ_[p]}
    {κ : KodairaSymbol} (hm : IsModelOf W E) (ht : IsTateForm W κ) :
    conductorExponent E + κ.componentCount ≤ W.Δ.valuation + 1 ↔
      W.Δ ≠ 0 ∨ κ.componentCount = 1 := by
  constructor
  · intro h
    by_cases hΔ : W.Δ = 0
    · right
      have hc : 1 ≤ κ.componentCount := by
        cases κ <;> simp only [KodairaSymbol.componentCount] <;> omega
      rw [hΔ, PadicInt.valuation_zero] at h
      omega
    · exact Or.inl hΔ
  · rintro (hΔ | hc)
    · exact conductorExponent_add_component_le_of_nonsingular hm ht hΔ
    · apply conductorExponent_add_component_le_of_feasible hm ht
      rw [hc]
      omega


end DirectArrowW8Tate


set_option maxHeartbeats 1600000

namespace DirectArrowW8Conductor

open SzpiroConjectureSharp.Corollaries.ConductorCount
open DirectArrowW8Tate
open scoped BigOperators

noncomputable def localExponent (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℕ :=
  letI : Fact (p : ℕ).Prime := ⟨p.2⟩
  conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p])

noncomputable def localFactor (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℕ :=
  (p : ℕ) ^ localExponent W p

private theorem finite_primeFactors_subtype (m : ℕ) :
    {p : Nat.Primes | (p : ℕ) ∈ m.primeFactors}.Finite := by
  exact m.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn

noncomputable def discriminantPrimes (W : WeierstrassCurve ℤ) : Finset Nat.Primes :=
  (finite_primeFactors_subtype W.Δ.natAbs).toFinset

private theorem mem_discriminantPrimes (W : WeierstrassCurve ℤ) (p : Nat.Primes) :
    p ∈ discriminantPrimes W ↔ (p : ℕ) ∈ W.Δ.natAbs.primeFactors := by
  simp [discriminantPrimes]

theorem integer_local_model {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ) :
    IsModelOf (W.baseChange ℤ_[p]) ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem integer_local_exponent_zero {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hgood : ¬ p ∣ W.Δ.natAbs) :
    conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) = 0 := by
  apply conductorExponent_eq_zero_of_good (integer_local_model W)
  intro hd
  have hd' : (p : ℤ_[p]) ^ 1 ∣ (W.Δ : ℤ_[p]) := by
    simpa [WeierstrassCurve.baseChange] using hd
  exact hgood (Int.natCast_dvd.mp (by
    simpa only [pow_one] using ((PadicInt.pow_p_dvd_int_iff 1 W.Δ).mp hd')))

theorem localExponent_support_subset (W : WeierstrassCurve ℤ) :
    {p : Nat.Primes | localExponent W p ≠ 0} ⊆
      {p : Nat.Primes | (p : ℕ) ∣ W.Δ.natAbs} := by
  intro p hp
  by_contra hn
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  exact hp (integer_local_exponent_zero W hn)

theorem localExponent_support_finite (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    {p : Nat.Primes | localExponent W p ≠ 0}.Finite := by
  apply (finite_primeFactors_subtype W.Δ.natAbs).subset
  intro p hp
  exact Nat.mem_primeFactors.mpr
    ⟨p.2, localExponent_support_subset W hp, by simpa using hΔ⟩

theorem conductor_eq_finite_product (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    conductor (W.baseChange ℚ) = ∏ p ∈ discriminantPrimes W, localFactor W p := by
  change (∏ᶠ p : Nat.Primes, localFactor W p) = _
  apply finprod_eq_prod_of_mulSupport_subset
  intro p hp
  have he : localExponent W p ≠ 0 := by
    intro hz
    exact hp (by simp [localFactor, hz])
  exact (mem_discriminantPrimes W p).mpr (Nat.mem_primeFactors.mpr
    ⟨p.2, localExponent_support_subset W he, by simpa using hΔ⟩)

/-- Positivity actually holds for every rational equation under the archive definition. -/
theorem conductor_pos (E : WeierstrassCurve ℚ) : 0 < conductor E := by
  apply Nat.pos_of_ne_zero
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor
  apply finprod_ne_zero
  intro p
  exact pow_ne_zero _ p.2.ne_zero

theorem conductor_dvd_finite_product (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    conductor (W.baseChange ℚ) ∣ ∏ p ∈ discriminantPrimes W, localFactor W p := by
  rw [conductor_eq_finite_product W hΔ]

theorem prime_dvd_conductor_iff (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (p : Nat.Primes) :
    (p : ℕ) ∣ conductor (W.baseChange ℚ) ↔ localExponent W p ≠ 0 := by
  rw [conductor_eq_finite_product W hΔ, p.2.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hd⟩
    have hpq : (p : ℕ) = q :=
      (Nat.prime_dvd_prime_iff_eq p.2 q.2).mp (p.2.dvd_of_dvd_pow hd)
    have heq : p = q := Subtype.ext hpq
    subst q
    intro hz
    exact p.2.not_dvd_one (by simpa [localFactor, hz] using hd)
  · intro he
    refine ⟨p, ?_, ?_⟩
    · exact (mem_discriminantPrimes W p).mpr (Nat.mem_primeFactors.mpr
        ⟨p.2, localExponent_support_subset W he, by simpa using hΔ⟩)
    · exact dvd_pow_self _ he

theorem good_prime_not_dvd_conductor (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (p : Nat.Primes) (hgood : ¬ (p : ℕ) ∣ W.Δ.natAbs) :
    ¬ (p : ℕ) ∣ conductor (W.baseChange ℚ) := by
  intro hd
  exact hgood (localExponent_support_subset W ((prime_dvd_conductor_iff W hΔ p).mp hd))

theorem integer_local_exponent_one {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hbad : p ∣ W.Δ.natAbs) (hc : ¬ p ∣ W.c₄.natAbs) :
    conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) = 1 := by
  let V := W.baseChange ℤ_[p]
  have hv : V.Δ ≠ 0 := by
    simpa [V, WeierstrassCurve.baseChange] using hΔ
  have hbad' : (p : ℤ_[p]) ^ 1 ∣ V.Δ := by
    have h := (PadicInt.pow_p_dvd_int_iff (p := p) 1 W.Δ).mpr
      (by simpa using (Int.natCast_dvd.mpr hbad))
    simpa [V, WeierstrassCurve.baseChange] using h
  have hn : 1 ≤ V.Δ.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation V.Δ hv 1).mp
      (Ideal.mem_span_singleton.mpr hbad')
  apply conductorExponent_eq_one_of_multiplicative (integer_local_model W) hn
  · exact Ideal.mem_span_singleton.mp
      ((PadicInt.mem_span_pow_iff_le_valuation V.Δ hv V.Δ.valuation).mpr le_rfl)
  · intro hd
    have hl := (PadicInt.mem_span_pow_iff_le_valuation V.Δ hv
      (V.Δ.valuation + 1)).mp (Ideal.mem_span_singleton.mpr hd)
    omega
  · intro hd
    have hd' : (p : ℤ_[p]) ^ 1 ∣ (W.c₄ : ℤ_[p]) := by
      simpa [V, WeierstrassCurve.baseChange] using hd
    exact hc (Int.natCast_dvd.mp (by
      simpa only [pow_one] using ((PadicInt.pow_p_dvd_int_iff 1 W.c₄).mp hd')))

theorem multiplicative_prime_dvd_conductor (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (p : Nat.Primes) (hbad : (p : ℕ) ∣ W.Δ.natAbs)
    (hc : ¬ (p : ℕ) ∣ W.c₄.natAbs) :
    localExponent W p = 1 ∧ (p : ℕ) ∣ conductor (W.baseChange ℚ) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have he : localExponent W p = 1 := integer_local_exponent_one W hΔ hbad hc
  exact ⟨he, (prime_dvd_conductor_iff W hΔ p).mpr (by omega)⟩

theorem multiplicative_part_conductor_eq_radical_part
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    ((discriminantPrimes W).filter
      (fun (p : Nat.Primes) => ¬ (p : ℕ) ∣ W.c₄.natAbs)).prod (localFactor W) =
    ((discriminantPrimes W).filter
      (fun (p : Nat.Primes) => ¬ (p : ℕ) ∣ W.c₄.natAbs)).prod
        (fun (p : Nat.Primes) => (p : ℕ)) := by
  apply Finset.prod_congr rfl
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hmem, hc⟩
  have hd := (Nat.mem_primeFactors.mp ((mem_discriminantPrimes W p).mp hmem)).2.1
  have he := (multiplicative_prime_dvd_conductor W hΔ p hd hc).1
  simp [localFactor, he]

theorem radical_conductor_dvd_radical_discriminant
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    AbcInequalityRationals.AbcStatement.naturalRadical (conductor (W.baseChange ℚ)) ∣
      AbcInequalityRationals.AbcStatement.naturalRadical W.Δ.natAbs := by
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hpd, _⟩
  have he := (prime_dvd_conductor_iff W hΔ ⟨p, hpp⟩).mp hpd
  exact Nat.mem_primeFactors.mpr
    ⟨hpp, localExponent_support_subset W he, by simpa using hΔ⟩

theorem conductor_eq_radical_of_semistable_exponents
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hlocal : ∀ p : Nat.Primes, (p : ℕ) ∣ W.Δ.natAbs → localExponent W p = 1) :
    conductor (W.baseChange ℚ) =
      AbcInequalityRationals.AbcStatement.naturalRadical W.Δ.natAbs := by
  rw [conductor_eq_finite_product W hΔ]
  unfold AbcInequalityRationals.AbcStatement.naturalRadical
  apply Finset.prod_bij (fun (p : Nat.Primes) _ => (p : ℕ))
  · intro p hp
    exact (mem_discriminantPrimes W p).mp hp
  · intro p hp q hq hpq
    exact Subtype.ext hpq
  · intro p hp
    let q : Nat.Primes := ⟨p, (Nat.mem_primeFactors.mp hp).1⟩
    exact ⟨q, (mem_discriminantPrimes W q).mpr hp, rfl⟩
  · intro p hp
    have hd := (Nat.mem_primeFactors.mp ((mem_discriminantPrimes W p).mp hp)).2.1
    simp [localFactor, hlocal p hd]

theorem conductor_eq_radical_of_multiplicative_bad_primes
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hc : ∀ p : Nat.Primes, (p : ℕ) ∣ W.Δ.natAbs → ¬ (p : ℕ) ∣ W.c₄.natAbs) :
    conductor (W.baseChange ℚ) =
      AbcInequalityRationals.AbcStatement.naturalRadical W.Δ.natAbs := by
  apply conductor_eq_radical_of_semistable_exponents W hΔ
  intro p hp
  exact (multiplicative_prime_dvd_conductor W hΔ p hp (hc p hp)).1

theorem elevenA1_conductor : conductor (elevenA1.baseChange ℚ) = 11 := by
  have hΔ : elevenA1.Δ ≠ 0 := by rw [elevenA1_discriminant]; norm_num
  have hc : ∀ p : Nat.Primes, (p : ℕ) ∣ elevenA1.Δ.natAbs →
      ¬ (p : ℕ) ∣ elevenA1.c₄.natAbs := by
    intro p hp
    have hd : (p : ℕ) ∣ 11 ^ 5 := by simpa [elevenA1_discriminant] using hp
    have he : (p : ℕ) = 11 :=
      (Nat.prime_dvd_prime_iff_eq p.2 (by norm_num)).mp (p.2.dvd_of_dvd_pow hd)
    simp [elevenA1_c4, he]
  rw [conductor_eq_radical_of_multiplicative_bad_primes elevenA1 hΔ hc]
  simp only [AbcInequalityRationals.AbcStatement.naturalRadical,
    elevenA1_discriminant, Int.natAbs_neg, Int.natAbs_pow]
  change (∏ q ∈ (11 ^ 5 : ℕ).primeFactors, q) = 11
  rw [Nat.primeFactors_prime_pow (by decide : (5 : ℕ) ≠ 0) (by norm_num : Nat.Prime 11)]
  simp

end DirectArrowW8Conductor


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DirectArrowW8Minimality

open SzpiroConjectureSharp.Corollaries WeierstrassCurve

theorem globallyMinimal_of_twelfth_power_free
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hfree : ∀ p : ℕ, p.Prime → ¬ p ^ 12 ∣ W.Δ.natAbs) :
    IsGloballyMinimal W := by
  intro C W' hmodel
  let q : ℚ := ↑(C.u⁻¹)
  have hq : q ≠ 0 := Units.ne_zero _
  have hΔQ : (W.Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ
  have heq : (W'.Δ : ℚ) = q ^ 12 * (W.Δ : ℚ) := by
    have h := congrArg WeierstrassCurve.Δ hmodel
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_Δ, q] using h
  have hratio : q ^ 12 = (W'.Δ : ℚ) / (W.Δ : ℚ) :=
    (eq_div_iff hΔQ).mpr heq.symm
  have hden : q.den ^ 12 ∣ W.Δ.natAbs := by
    have h := Rat.den_dvd W'.Δ W.Δ
    rw [Rat.divInt_eq_div, ← hratio, Rat.den_pow] at h
    exact Int.natCast_dvd.mp h
  have hden1 : q.den = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hpd
    exact hfree p hp ((pow_dvd_pow_of_dvd hpd 12).trans hden)
  have hint : (q.num : ℚ) = q := Rat.coe_int_num_of_den_eq_one hden1
  have hΔ' : W'.Δ ≠ 0 := by
    intro hz
    have hn := mul_ne_zero (pow_ne_zero 12 hq) hΔQ
    apply hn
    rw [← heq, hz, Int.cast_zero]
  have heqZ : W'.Δ = q.num ^ 12 * W.Δ := by
    rw [← hint] at heq
    exact_mod_cast heq
  have hdiv : W.Δ ∣ W'.Δ := ⟨q.num ^ 12, by rw [heqZ, mul_comm]⟩
  have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hΔ'
  have hleZ : (W.Δ.natAbs : ℤ) ≤ (W'.Δ.natAbs : ℤ) := by exact_mod_cast hle
  simpa only [Int.natCast_natAbs] using hleZ

theorem elevenA1_isGloballyMinimal : IsGloballyMinimal DirectArrowW8Tate.elevenA1 := by
  apply globallyMinimal_of_twelfth_power_free
  · rw [DirectArrowW8Tate.elevenA1_discriminant]
    norm_num
  · intro p hp hdiv
    have hd : p ^ 12 ∣ 11 ^ 5 := by
      simpa [DirectArrowW8Tate.elevenA1_discriminant] using hdiv
    have hp11 : p = 11 := Nat.prime_eq_prime_of_dvd_pow hp (by norm_num)
      ((dvd_pow_self p (by norm_num : 12 ≠ 0)).trans hd)
    subst p
    norm_num at hd


end DirectArrowW8Minimality


/-! Axiom audit for every public theorem. -/
#print axioms DirectArrowW8ZP.pure_modelHeights_optimal_and_hulls
#print axioms DirectArrowW8ZP.pure_modelHeights_least_special_hull
#print axioms DirectArrowW8ZP.pure_zilberPink_of_three_clauses
#print axioms DirectArrowW8ZP.mixed_heights_certified_optimal_finiteness
#print axioms DirectArrowW8Skolem.int_add_primrec
#print axioms DirectArrowW8Skolem.int_mul_primrec
#print axioms DirectArrowW8Skolem.int_natAbs_primrec
#print axioms DirectArrowW8Skolem.int_nonneg_primrec
#print axioms DirectArrowW8Skolem.recurrenceStep_primrec
#print axioms DirectArrowW8Skolem.listRecurrence_primrec
#print axioms DirectArrowW8Skolem.recSeqList_primrec
#print axioms DirectArrowW8Skolem.listRecurrence_isLinear
#print axioms DirectArrowW8Skolem.inputHeight_coeff
#print axioms DirectArrowW8Skolem.inputHeight_init
#print axioms DirectArrowW8Skolem.isSimpleRecurrence_of_isSimpleList
#print axioms DirectArrowW8Skolem.skolem_primrec_unconditional
#print axioms DirectArrowW8Skolem.skolem_computable_unconditional
#print axioms DirectArrowW8Skolem.skolemPeriod_primrec
#print axioms DirectArrowW8Skolem.signsExplicit_primrec
#print axioms DirectArrowW8Skolem.skolemPeriod_pos
#print axioms DirectArrowW8Skolem.skolemDecidable_of_zeroSet
#print axioms DirectArrowW8Skolem.skolemProblem_iff_five
#print axioms DirectArrowW8Skolem.skolemProblem_implies_three_explicit
#print axioms DirectArrowW8Skolem.positivity_explicit_finite_test
#print axioms DirectArrowW8Skolem.zerosPeriodicFrom_finite_test
#print axioms DirectArrowW8Skolem.skolemBound_add_period_of_periodic_explicit
#print axioms DirectArrowW8Skolem.zerosPeriodicFrom_zeroSet_description
#print axioms DirectArrowW8Skolem.inputHeight_primrec
#print axioms DirectArrowW8Skolem.skolemZeroSet_of_periodic_explicit
#print axioms DirectArrowW8Skolem.skolemDecidable_of_periodic_explicit
#print axioms DirectArrowW8Skolem.positivityDecision_of_explicit
#print axioms DirectArrowW8Skolem.skolemProblem_iff_three_explicit
#print axioms DirectArrowW8Tate.valuation_eq_of_pow_dvd_not_dvd
#print axioms DirectArrowW8Tate.isModelOf_baseChange
#print axioms DirectArrowW8Tate.conductorExponent_add_component_le_of_feasible
#print axioms DirectArrowW8Tate.additive_disc_divisibility
#print axioms DirectArrowW8Tate.zero_not_mem_oggValues_of_all_models_bad
#print axioms DirectArrowW8Tate.model_discriminant_ne_zero
#print axioms DirectArrowW8Tate.all_models_bad_of_multiplicative
#print axioms DirectArrowW8Tate.conductorExponent_eq_one_of_multiplicative
#print axioms DirectArrowW8Tate.isTateForm_disc_divisibility
#print axioms DirectArrowW8Tate.conductorExponent_add_component_le_of_nonsingular
#print axioms DirectArrowW8Tate.conductorExponent_add_component_le_of_isElliptic
#print axioms DirectArrowW8Tate.conductorExponent_add_component_le_iff
#print axioms DirectArrowW8Tate.isTateForm_typeI_zero
#print axioms DirectArrowW8Tate.isTateForm_typeI_of_orders
#print axioms DirectArrowW8Tate.conductorExponent_eq_zero_of_good
#print axioms DirectArrowW8Tate.one_mem_oggValues_of_multiplicative
#print axioms DirectArrowW8Tate.conductorExponent_le_one_of_multiplicative
#print axioms DirectArrowW8Tate.conductorExponent_pos_of_nonempty_of_zero_not_mem
#print axioms DirectArrowW8Tate.conductorExponent_eq_one_of_multiplicative_of_zero_not_mem
#print axioms DirectArrowW8Tate.minDiscOrd_le_of_model
#print axioms DirectArrowW8Tate.minDiscOrd_eq_zero_of_good
#print axioms DirectArrowW8Tate.condExp_eq_zero_of_good
#print axioms DirectArrowW8Tate.condExp_le_two
#print axioms DirectArrowW8Tate.condExp_eq_one_of_minimal_multiplicative
#print axioms DirectArrowW8Tate.elevenA1_discriminant
#print axioms DirectArrowW8Tate.elevenA1_c4
#print axioms DirectArrowW8Tate.elevenA1_isModelOf
#print axioms DirectArrowW8Tate.elevenA1_good_primes
#print axioms DirectArrowW8Tate.elevenA1_typeI_five
#print axioms DirectArrowW8Tate.elevenA1_not_typeI_zero
#print axioms DirectArrowW8Tate.elevenA1_conductorExponent_le_one
#print axioms DirectArrowW8Tate.elevenA1_conductorExponent_eq_one
#print axioms DirectArrowW8Tate.conductorExponent_add_component_le_iff_nonsingular_or_one_component
#print axioms DirectArrowW8Conductor.integer_local_model
#print axioms DirectArrowW8Conductor.integer_local_exponent_zero
#print axioms DirectArrowW8Conductor.localExponent_support_subset
#print axioms DirectArrowW8Conductor.localExponent_support_finite
#print axioms DirectArrowW8Conductor.conductor_eq_finite_product
#print axioms DirectArrowW8Conductor.conductor_pos
#print axioms DirectArrowW8Conductor.conductor_dvd_finite_product
#print axioms DirectArrowW8Conductor.prime_dvd_conductor_iff
#print axioms DirectArrowW8Conductor.good_prime_not_dvd_conductor
#print axioms DirectArrowW8Conductor.integer_local_exponent_one
#print axioms DirectArrowW8Conductor.multiplicative_prime_dvd_conductor
#print axioms DirectArrowW8Conductor.multiplicative_part_conductor_eq_radical_part
#print axioms DirectArrowW8Conductor.radical_conductor_dvd_radical_discriminant
#print axioms DirectArrowW8Conductor.conductor_eq_radical_of_semistable_exponents
#print axioms DirectArrowW8Conductor.conductor_eq_radical_of_multiplicative_bad_primes
#print axioms DirectArrowW8Conductor.elevenA1_conductor
#print axioms DirectArrowW8Minimality.globallyMinimal_of_twelfth_power_free
#print axioms DirectArrowW8Minimality.elevenA1_isGloballyMinimal
