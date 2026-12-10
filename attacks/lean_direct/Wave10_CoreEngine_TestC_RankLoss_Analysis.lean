import Mathlib
import EffectiveSubspace

/-! Determinant accounting on the actual span of an integral image. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Wave10RankLoss

open Module Submodule MeasureTheory

noncomputable section

section Images

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The surviving real space, including the zero space when the map is zero. -/
abbrev imageSpace (I : Submodule ℤ E) := span ℝ (I : Set E)

/-- Restrict an integral lattice to the real span of the image. -/
abbrev inImageSpace (I M : Submodule ℤ E) : Submodule ℤ (imageSpace I) :=
  ZLattice.comap ℝ M (imageSpace I).subtype

/-- Index in the primitive lattice on the support. The ambient lattice can have larger rank. -/
def imageIndex (I Λ : Submodule ℤ E) : ℕ :=
  (inImageSpace I I).toAddSubgroup.relIndex (inImageSpace I Λ).toAddSubgroup

private theorem support_discrete (I M : Submodule ℤ E) [DiscreteTopology M] :
    DiscreteTopology (inImageSpace I M) :=
  ZLattice.comap_discreteTopology ℝ M (by fun_prop) Subtype.val_injective

omit [FiniteDimensional ℝ E] in
private theorem full_on_support {I M : Submodule ℤ E} (h : I ≤ M)
    [DiscreteTopology (inImageSpace I M)] : IsZLattice ℝ (inImageSpace I M) :=
  ⟨eq_top_iff.mpr <| Submodule.span_span_coe_preimage.symm.le.trans
    (Submodule.span_mono (Set.preimage_mono h))⟩

/-- Rank loss of the original map equals the integral kernel rank. -/
theorem kernel_rank {N : ℕ} (f : (Fin N → ℤ) →ₗ[ℤ] E) (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] (h : LinearMap.range f ≤ Λ) :
    finrank ℝ (imageSpace (LinearMap.range f)) + finrank ℤ (LinearMap.ker f) = N := by
  let I := LinearMap.range f
  let : DiscreteTopology I := DiscreteTopology.of_subset (s := (Λ : Set E)) inferInstance h
  let : DiscreteTopology (inImageSpace I I) := support_discrete I I
  let : IsZLattice ℝ (inImageSpace I I) := full_on_support le_rfl
  let e : inImageSpace I I ≃ₗ[ℤ] I :=
    Submodule.comapSubtypeEquivOfLe (q := (imageSpace I).restrictScalars ℤ) Submodule.subset_span
  have hi := (ZLattice.rank ℝ (inImageSpace I I)).symm.trans e.finrank_eq
  rw [hi, ← f.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank]
  simp

/-- The finite quotient on the support has one cyclic Smith coordinate per surviving dimension. -/
theorem support_smith (I Λ : Submodule ℤ E) [DiscreteTopology Λ] (h : I ≤ Λ) :
    ∃ s : Fin (finrank ℝ (imageSpace I)) → ℕ, (∀ i, 0 < s i) ∧
      Nonempty (((inImageSpace I Λ) ⧸ (inImageSpace I I).comap (inImageSpace I Λ).subtype)
        ≃+ ((i : Fin (finrank ℝ (imageSpace I))) → ZMod (s i))) ∧
      imageIndex I Λ = ∏ i, s i := by
  let J := inImageSpace I I
  let P := inImageSpace I Λ
  let T := J.comap P.subtype
  have hjp : J ≤ P := fun _ hx => h hx
  let : DiscreteTopology I := DiscreteTopology.of_subset (s := (Λ : Set E)) inferInstance h
  let : DiscreteTopology J := support_discrete I I
  let : DiscreteTopology P := support_discrete I Λ
  let : IsZLattice ℝ J := full_on_support le_rfl
  let : IsZLattice ℝ P := full_on_support h
  have hr : finrank ℤ T = finrank ℤ P :=
    (Submodule.comapSubtypeEquivOfLe hjp).finrank_eq.trans
      ((ZLattice.rank ℝ J).trans (ZLattice.rank ℝ P).symm)
  let b := Module.finBasisOfFinrankEq ℤ P (ZLattice.rank ℝ P)
  let s := fun i => (Submodule.smithNormalFormCoeffs b hr i).natAbs
  let e := T.quotientEquivPiZMod b hr
  refine ⟨s, fun i => Int.natAbs_pos.mpr (Submodule.smithNormalFormCoeffs_ne_zero b hr i),
    ⟨e⟩, ?_⟩
  change Nat.card (P ⧸ T) = ∏ i, s i
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod, s]

variable [MeasurableSpace E] [BorelSpace E]

/-- The two covolumes use the same induced metric and Haar volume on the real image. -/
theorem support_covolumes (I Λ : Submodule ℤ E) [DiscreteTopology Λ] (h : I ≤ Λ) :
    0 < ZLattice.covolume (inImageSpace I I) ∧ 0 < ZLattice.covolume (inImageSpace I Λ) ∧
    ZLattice.covolume (inImageSpace I I) / ZLattice.covolume (inImageSpace I Λ) =
      (imageIndex I Λ : ℝ) := by
  let : DiscreteTopology I := DiscreteTopology.of_subset (s := (Λ : Set E)) inferInstance h
  let : DiscreteTopology (inImageSpace I I) := support_discrete I I
  let : DiscreteTopology (inImageSpace I Λ) := support_discrete I Λ
  let : IsZLattice ℝ (inImageSpace I I) := full_on_support le_rfl
  let : IsZLattice ℝ (inImageSpace I Λ) := full_on_support h
  exact ⟨ZLattice.covolume_pos _ _, ZLattice.covolume_pos _ _,
    ZLattice.covolume_div_covolume_eq_relIndex' _ _ (fun _ hx => h hx)⟩

/-- Exact slack for a determinant-line clearing factor M and an independently forced divisor D. -/
theorem margin_identity (I Λ : Submodule ℤ E) [DiscreteTopology Λ] (h : I ≤ Λ)
    (D : ℕ) (hD : 0 < D) (M H C : ℝ) (hM : 0 < M) :
    Real.log D + Real.log (ZLattice.covolume (inImageSpace I Λ)) - (H + C) =
      -(Real.log ((imageIndex I Λ : ℝ) / D) +
        (H - Real.log (ZLattice.covolume (inImageSpace I I) / M)) + (C - Real.log M)) := by
  obtain ⟨hi, hp, he⟩ := support_covolumes I Λ h
  have hid : (0 : ℝ) < D := by exact_mod_cast hD
  rw [← he, Real.log_div (div_pos hi hp).ne' hid.ne', Real.log_div hi.ne' hp.ne',
    Real.log_div hi.ne' hM.ne']
  ring

/-- Test C on the surviving determinant, for every source rank and every integral evaluation map. -/
theorem image_margin_ceiling {N : ℕ} (f : (Fin N → ℤ) →ₗ[ℤ] E)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (h : LinearMap.range f ≤ Λ)
    (D : ℕ) (hD : 0 < D) (hd : D ∣ imageIndex (LinearMap.range f) Λ)
    (M H C : ℝ) (hM : 0 < M)
    (hH : Real.log (ZLattice.covolume (inImageSpace (LinearMap.range f) (LinearMap.range f)) / M) ≤ H)
    (hC : Real.log M ≤ C) :
    Real.log D + Real.log (ZLattice.covolume (inImageSpace (LinearMap.range f) Λ)) ≤ H + C := by
  let I := LinearMap.range f
  obtain ⟨hi, hp, he⟩ := support_covolumes I Λ h
  have hpos : 0 < (imageIndex I Λ : ℝ) := he ▸ div_pos hi hp
  have hle : D ≤ imageIndex I Λ := Nat.le_of_dvd (by exact_mod_cast hpos) hd
  have hlog := Real.log_nonneg ((one_le_div (by exact_mod_cast hD : (0 : ℝ) < D)).mpr
    (by exact_mod_cast hle : (D : ℝ) ≤ imageIndex I Λ))
  have hm := margin_identity I Λ h D hD M H C hM
  change Real.log D + Real.log (ZLattice.covolume (inImageSpace I Λ)) ≤ H + C
  linarith

/-- Counting precisely the supported index and using the measured volume attains the ceiling. -/
theorem sharp_at_every_image (I Λ : Submodule ℤ E) [DiscreteTopology Λ] (h : I ≤ Λ) :
    Real.log (imageIndex I Λ) + Real.log (ZLattice.covolume (inImageSpace I Λ)) =
      Real.log (ZLattice.covolume (inImageSpace I I)) := by
  obtain ⟨hi, hp, he⟩ := support_covolumes I Λ h
  rw [← he, Real.log_div hi.ne' hp.ne']
  ring

end Images

/-- The source carrying index is the product of its invisible kernel part and its image part. -/
theorem carrier_index {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (L : AddSubgroup A) :
    (L ⊓ f.ker).relIndex f.ker * (L.map f).relIndex f.range = L.index := by
  rw [AddSubgroup.inf_relIndex_right, ← AddSubgroup.index_comap, AddSubgroup.comap_map_eq]
  calc
    _ = L.relIndex (L ⊔ f.ker) * (L ⊔ f.ker).index := by rw [AddSubgroup.relIndex_sup_left]
    _ = _ := AddSubgroup.relIndex_mul_index le_sup_left

/-- Take B to be the primitive integral lattice in the surviving space. The image index of
the carried map times the invisible kernel index equals the two source-side charges. -/
theorem carried_product {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (L : AddSubgroup A) :
    (L ⊓ f.ker).relIndex f.ker * (L.map f).index = L.index * f.range.index := by
  rw [← AddSubgroup.relIndex_mul_index ((L.map_le_range f) : L.map f ≤ f.range),
    ← mul_assoc, carrier_index]

/-- With the entire source carrier charged, its kernel part is an exact, unavoidable deficit. -/
theorem source_charged_ratio {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (L : AddSubgroup A) (ha : 0 < L.index) (hi : 0 < f.range.index) (D : ℕ) :
    0 < (L ⊓ f.ker).relIndex f.ker ∧ 0 < (L.map f).index ∧
    (D : ℝ) / ((L.index : ℝ) * f.range.index) =
      ((D : ℝ) / (L.map f).index) / ((L ⊓ f.ker).relIndex f.ker) := by
  have h := carried_product f L
  have hp : 0 < L.index * f.range.index := Nat.mul_pos ha hi
  rw [← h] at hp
  refine ⟨Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hp),
    Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hp), ?_⟩
  have he : (((L ⊓ f.ker).relIndex f.ker : ℕ) : ℝ) * (L.map f).index =
      (L.index : ℝ) * f.range.index := by exact_mod_cast h
  rw [← he, div_div, mul_comm]

/-- Nonzero elementary factors alone contribute to the prime-by-prime sum. -/
theorem prime_sum (I : ℕ) :
    Real.log I = I.factorization.sum (fun p e => (e : ℝ) * Real.log p) :=
  Real.log_nat_eq_sum_factorization I

/-- Use the denominator of the reduced rational determinant coefficient itself. -/
theorem reduced_line_ceiling (z : ℚ) (hz : 0 < z) (D : ℕ) (hD : 0 < D)
    (hd : D ∣ z.num.natAbs) (V : ℝ) (hV : 0 < V) :
    Real.log D + Real.log V ≤ Real.log ((z : ℝ)*V) + Real.log z.den := by
  have hn : 0 < z.num := Rat.num_pos.mpr hz
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn.ne') hd
  have hn' : ((z.num.natAbs : ℕ) : ℝ) = (z.num : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)]
  have hlog := Real.log_le_log (by exact_mod_cast hD : 0 < (D : ℝ))
    (by exact_mod_cast hle : (D : ℝ) ≤ z.num.natAbs)
  rw [hn'] at hlog
  rw [Real.log_mul (by exact_mod_cast hz.ne' : (z : ℝ) ≠ 0) hV.ne', Rat.cast_def,
    Real.log_div (by exact_mod_cast hn.ne') (by exact_mod_cast z.den_nz)]
  linarith

/-- Every minor above the actual rank vanishes, including the old top determinant. -/
theorem higher_minor_zero {n t k : ℕ} (A : Matrix (Fin t) (Fin n) ℤ)
    (hk : A.rank < k) (rows : Fin k → Fin t) (cols : Fin k → Fin n) :
    (A.submatrix rows cols).det = 0 := by
  by_contra hn
  have hr := Matrix.rank_of_det_ne_zero hn
  have hle := A.rank_submatrix_le rows cols
  rw [hr, Fintype.card_fin] at hle
  omega

/-- A strict independent size bound on a proposed square minor produces an integral relation. -/
theorem strict_minor_relation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (D : ℕ)
    (hd : (D : ℤ) ∣ A.det) (hs : A.det.natAbs < D) :
    ∃ z ≠ 0, A.mulVec z = 0 := by
  apply A.exists_mulVec_eq_zero_iff.mpr
  by_contra hn
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (by
    simpa using Int.natAbs_dvd_natAbs.mpr hd : D ∣ A.det.natAbs)
  omega

private theorem select_rows {t n k : ℕ} (A : Matrix (Fin t) (Fin n) ℚ) (hk : k ≤ A.rank) :
    ∃ e : Fin k ↪ Fin t, LinearIndependent ℚ (fun i => A (e i)) := by
  obtain ⟨ι, f, hf, hs, hi⟩ := exists_linearIndependent' ℚ A.row
  let : Finite ι := Finite.of_injective f hf
  let := Fintype.ofFinite ι
  have he : Fintype.card ι = A.rank := by
    rw [A.rank_eq_finrank_span_row, ← hs]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  let j := (Fin.castLEEmb (hk.trans_eq he.symm)).trans (Fintype.equivFin ι).symm.toEmbedding
  exact ⟨j.trans ⟨f, hf⟩, hi.comp j j.injective⟩

/-- The proposed exterior degree survives exactly when some minor in it survives. -/
theorem nonzero_minor_of_le_rank {t n k : ℕ} (A : Matrix (Fin t) (Fin n) ℚ) (hk : k ≤ A.rank) :
    ∃ (rows : Fin k ↪ Fin t) (cols : Fin k ↪ Fin n), (A.submatrix rows cols).det ≠ 0 := by
  obtain ⟨rows, hr⟩ := select_rows A hk
  let M := A.submatrix rows id
  have hM : LinearIndependent ℚ M.row := hr
  have ht : k ≤ M.transpose.rank := by
    rw [Matrix.rank_transpose, hM.rank_matrix, Fintype.card_fin]
  obtain ⟨cols, hc⟩ := select_rows M.transpose ht
  let B := A.submatrix rows cols
  have hind : LinearIndependent ℚ B.col := hc
  exact ⟨rows, cols, ((Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hind)).ne_zero⟩

/-- Independent divisibility and size bounds on *all* k-minors force rational rank below k. -/
theorem strict_minors_rank {t n k : ℕ} (A : Matrix (Fin t) (Fin n) ℤ) (D : ℕ)
    (hd : ∀ (a : Fin k ↪ Fin t) (b : Fin k ↪ Fin n), D ∣ (A.submatrix a b).det.natAbs)
    (hs : ∀ (a : Fin k ↪ Fin t) (b : Fin k ↪ Fin n), (A.submatrix a b).det.natAbs < D) :
    (A.map (Int.castRingHom ℚ)).rank < k := by
  by_contra! hk
  obtain ⟨a, b, hn⟩ := nonzero_minor_of_le_rank _ hk
  have hdet : (A.submatrix a b).det ≠ 0 := by
    intro hz
    apply hn
    change ((Int.castRingHom ℚ).mapMatrix (A.submatrix a b)).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hdet) (hd a b))) (hs a b)

/-- An archimedean frame selected in the archive's actual predicate has a nonzero determinant. -/
theorem archive_frame_minor {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) (T : Finset (NumberField.FinitePlace K))
    (fI : NumberField.InfinitePlace K → Fin n → Fin R)
    (fF : NumberField.FinitePlace K → Fin n → Fin R)
    (hf : EffectiveSubspace.Arithmetic.Roth.Subspace.Frames L T fI fF)
    (w : NumberField.InfinitePlace K) :
    (Matrix.of (fun i => L (fI w i))).det ≠ 0 := by
  let A := Matrix.of (fun i => L (fI w i))
  have hi : LinearIndependent K A.row := hf.1 w
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hi)).ne_zero

/-- Three CM evaluations with the first two columns fixed and the last column still unknown. -/
def cmTest (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, a; 1, 4, b; 16, 81, c]

theorem cmTest_det (a b c : ℤ) : (cmTest a b c).det = 17*a - 65*b + 3*c := by
  simp [cmTest, Matrix.det_fin_three]
  ring

/-- Only local residues and archimedean envelopes enter. Every admissible lift is singular. -/
theorem cm_three_prime_forcing (a b c : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 2) (hc : |c| ≤ 49)
    (loc : ∀ p : ℕ, p ∈ ({5, 13, 17} : Finset ℕ) →
      (p : ℤ) ∣ a+1 ∧ (p : ℤ) ∣ b-2 ∧ (p : ℤ) ∣ c-49) :
    1105 ∣ (cmTest a b c).det.natAbs ∧ (cmTest a b c).det.natAbs ≤ 294 ∧
      ∃ z ≠ 0, (cmTest a b c).mulVec z = 0 := by
  have divp (p : ℕ) (hp : p ∈ ({5, 13, 17} : Finset ℕ)) : p ∣ (cmTest a b c).det.natAbs := by
    obtain ⟨h₁, h₂, h₃⟩ := loc p hp
    have he : (p : ℤ) ∣ (cmTest a b c).det := by
      rw [cmTest_det, show 17*a - 65*b + 3*c = 17*(a+1) - 65*(b-2) + 3*(c-49) by ring]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
        (dvd_mul_of_dvd_right h₃ _)
    simpa using Int.natAbs_dvd_natAbs.mpr he
  have h65 : 65 ∣ (cmTest a b c).det.natAbs :=
    (show Nat.Coprime 5 13 by decide).mul_dvd_of_dvd_of_dvd (divp 5 (by decide)) (divp 13 (by decide))
  have hd : 1105 ∣ (cmTest a b c).det.natAbs :=
    (show Nat.Coprime 65 17 by decide).mul_dvd_of_dvd_of_dvd h65 (divp 17 (by decide))
  have hs : (cmTest a b c).det.natAbs ≤ 294 := by
    rw [cmTest_det, ← Int.ofNat_le, Int.natCast_natAbs]
    rw [abs_le] at *
    omega
  refine ⟨hd, hs, strict_minor_relation _ 1105 ?_ (by omega)⟩
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hd)

/-- The order's trace matrix is diag(2,14). Its restriction to a primitive line
has this first determinantal divisor, with |a|, |b| as coordinates. -/
theorem trace_line_gcd (a b : ℕ) (hab : a.Coprime b) :
    (2*a).gcd (14*b) = 2*(a.gcd 7) := by
  rw [show 14*b = 2*(7*b) by ring, Nat.gcd_mul_left]
  congr 1
  apply Nat.dvd_antisymm
  · have cop := hab.coprime_dvd_left (Nat.gcd_dvd_left a (7*b))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (cop.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)

/-- Polynomial certificates for the characteristic-seven correspondence.
They clear the denominators in the curve equation and in both coordinates of its square. -/
theorem cm_seven_polynomials {F : Type*} [CommRing F] [CharP F 7] (x : F) :
    let u := x - 3
    let n := 3 * (x*u + 4)
    let v := n - 3*u
    let h := x^3 - 2*x
    let e := (x^2 + 2)^2;
    -(h * (u^2-4)^2) = (n^3 - 2*n*u^2)*u ∧
    3*(n*v + 4*u^2)*(4*h) = e*u*v ∧
    -(8*h^2*(u^2-4)*(v^2-4*u^2)) = (8*h^2-(3*x^2-2)*(4*h*x-e))*(u*v)^2 := by
  dsimp only
  have hc : (7 : F) = 0 := by exact CharP.cast_eq_zero F 7
  constructor
  · grind only
  constructor <;> grind only

/-- Exact balance of the normalized two-term lift budget at x = s². -/
theorem lift_balance (m s : ℝ) (hm : 0 < m) (hs : 0 < s) :
    1 / m + m / s ^ 2 - 2 / s = (m - s) ^ 2 / (m * s ^ 2) := by
  field_simp
  ring

end
end Wave10RankLoss

#print axioms Wave10RankLoss.kernel_rank
#print axioms Wave10RankLoss.support_smith
#print axioms Wave10RankLoss.support_covolumes
#print axioms Wave10RankLoss.margin_identity
#print axioms Wave10RankLoss.image_margin_ceiling
#print axioms Wave10RankLoss.sharp_at_every_image
#print axioms Wave10RankLoss.carrier_index
#print axioms Wave10RankLoss.carried_product
#print axioms Wave10RankLoss.source_charged_ratio
#print axioms Wave10RankLoss.prime_sum
#print axioms Wave10RankLoss.reduced_line_ceiling
#print axioms Wave10RankLoss.higher_minor_zero
#print axioms Wave10RankLoss.strict_minor_relation
#print axioms Wave10RankLoss.nonzero_minor_of_le_rank
#print axioms Wave10RankLoss.strict_minors_rank
#print axioms Wave10RankLoss.archive_frame_minor
#print axioms Wave10RankLoss.cmTest_det
#print axioms Wave10RankLoss.cm_three_prime_forcing
#print axioms Wave10RankLoss.trace_line_gcd
#print axioms Wave10RankLoss.cm_seven_polynomials
#print axioms Wave10RankLoss.lift_balance
