import Mathlib

set_option autoImplicit false

/-!
# Wave 4L-e1: Frey Companions, Signed Separators & Ribet Oldform Arithmetic (`B73–B75`)

Formalizes Front 2 Brief #1 verified building blocks in Lean 4.34.1:
- **Part A (`B73`):** Standard `2 × 2` symplectic matrix `J₂`, five-level pairings
  `(4, 128, 1536, 8192, 368640)` with exact 2-adic/odd splits, `368640 = 45 * 8192` matrix
  factorization, Smith invariant identities `160 * 640 * 576 * 2304 = 368640 ^ 2`, mod-5
  rank-zero kernel forcing (`5 ^ 2 ∣ det (Q|_K)` and `¬ (5 ∣ det F)`), and Eisenstein trace
  ideal `8ℤ` congruence arithmetic.
- **Part B (`B74`):** `32766j1` companion modular degree `37440 = 2^6 * 3^2 * 5 * 13`,
  conductor `32766 = 2 * 3 * 43 * 127`, level-`16383 = 3 * 43 * 127 = 2^14 - 1` sublevel,
  signed separator chain `3 ∣ 96 ∣ 288` (`368640 = 288 * 1280`), and the general lattice
  signed-separator divisibility and quotient-index theorem `[K₂ : K₁]` divisible by `d₁ / d₂`.
- **Part C (`B75`):** Golden ring `ℤ[φ]` (`φ^2 = φ + 1`), norm multiplicativity, `x * conj(x)`,
  and the exact ramified-`5` (`√5 = 2φ - 1 = (-1, 2)`) vs `(5)` valuation dichotomy.
-/

namespace Wave4Frey

open Matrix

/-! ## Part A: Five-Level Symplectic Duality, Saturation & Smith Splits (`B73`) -/

/-- Standard `2 × 2` symplectic matrix `J₂ = [[0, 1], [-1, 0]]` over `ℤ`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

theorem J2_mul_self : J2 * J2 = -(1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem J2_sq : J2 ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [sq, J2_mul_self]

theorem J2_transpose : J2.transpose = -J2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem J2_det : J2.det = 1 := by
  decide

/-- Symplectic pairing compatibility: `Aᵀ J₂ A = (det A) • J₂` for every `A ∈ M₂(ℤ)`. -/
theorem transpose_mul_J2_mul_self (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A.transpose * J2 * A = A.det • J2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- Structured `2 × 2` symplectic old/new pairing data with Smith invariants `(d₁, d₂)` and `(e₁, e₂)`. -/
structure SymplecticPairingData where
  m : ℕ
  d₁ : ℕ
  d₂ : ℕ
  e₁ : ℕ
  e₂ : ℕ
  U : Matrix (Fin 2) (Fin 2) ℤ
  V : Matrix (Fin 2) (Fin 2) ℤ
  hm_pos : 0 < m
  hd_pos : 0 < d₁
  he_pos : 0 < e₁
  hd_dvd : d₁ ∣ d₂
  he_dvd : e₁ ∣ e₂
  h_mul : U * V = (m : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)
  h_detU : U.det = (d₁ * d₂ : ℤ)
  h_detV : V.det = (e₁ * e₂ : ℤ)
  h_cross1 : d₁ * e₂ = m
  h_cross2 : d₂ * e₁ = m

/-- In any `SymplecticPairingData`, the product of all four Smith invariants equals `m ^ 2`,
matching `det(U) * det(V) = det(m I₂) = m ^ 2`. -/
theorem SymplecticPairingData.smith_product_eq_sq (P : SymplecticPairingData) :
    (P.d₁ * P.d₂) * (P.e₁ * P.e₂) = P.m ^ 2 ∧ P.U.det * P.V.det = (P.m : ℤ) ^ 2 := by
  have h1 : (P.d₁ * P.d₂) * (P.e₁ * P.e₂) = (P.d₁ * P.e₂) * (P.d₂ * P.e₁) := by ring
  rw [P.h_cross1, P.h_cross2] at h1
  refine ⟨by linarith [sq P.m], ?_⟩
  have hdet := congrArg Matrix.det P.h_mul
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  exact hdet

/-- Exact five-level pairings `(4, 128, 1536, 8192, 368640)` with 2-adic/odd factorizations
and the `k = 9` odd factor `1239 = 21 * 59 = 3 * 7 * 59`. -/
theorem b73_five_level_pairings_and_odd_splits :
    4 = 2 ^ 2 * 1 ∧
    128 = 2 ^ 7 * 1 ∧
    1536 = 2 ^ 9 * 3 ∧
    8192 = 2 ^ 13 * 1 ∧
    368640 = 2 ^ 13 * 45 ∧
    45 = 9 * 5 ∧
    1239 = 21 * 59 ∧
    1239 = 3 * 7 * 59 ∧
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 59 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Exact matrix factorization theorem (`B73`): factoring out the odd multipliers `5` from `U`
and `9` from `V` reduces the level-`368640` pairing `U V = 368640 I₂` to the pure dyadic
pairing `U₂ V₂ = 8192 I₂`. -/
theorem b73_matrix_odd_factorization
    (U V U₂ V₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (hU : U = (5 : ℤ) • U₂)
    (hV : V = (9 : ℤ) • V₂)
    (hUV : U * V = (368640 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) :
    U₂ * V₂ = (8192 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hcomb : ((45 : ℤ) • (U₂ * V₂)) = (368640 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    calc
      (45 : ℤ) • (U₂ * V₂) = ((5 : ℤ) • U₂) * ((9 : ℤ) • V₂) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        norm_num
      _ = U * V := by rw [← hU, ← hV]
      _ = (368640 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := hUV
  ext i j
  have hij := congrFun (congrFun hcomb i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
  omega

/-- Exact Smith invariant product and divisibility identities at level `368640`. -/
theorem b73_smith_invariant_identities :
    160 * 640 = 2 ^ 10 * 100 ∧
    2 ^ 10 * 100 = 102400 ∧
    576 * 2304 = 1327104 ∧
    160 * 640 * 576 * 2304 = 368640 ^ 2 ∧
    160 ∣ 640 ∧
    576 ∣ 2304 ∧
    640 * 576 = 368640 ∧
    160 * 2304 = 368640 := by
  decide

/-- Mod-5 rank-zero kernel forcing on any rank-2 sublattice `K = B(ℤ²) ⊆ ℤ²`:
if `5` divides every coordinate of `Q v` for all `v ∈ K` (`v = B u`), then `5^2 ∣ det(Q * B)`. -/
theorem b73_mod5_sublattice_det_div25
    (Q B : Matrix (Fin 2) (Fin 2) ℤ)
    (hdiv : ∀ u : Fin 2 → ℤ, ∀ i : Fin 2, (5 : ℤ) ∣ (Q.mulVec (B.mulVec u)) i) :
    (5 : ℤ) ^ 2 ∣ (Q * B).det := by
  let M := Q * B
  have hM0 : ∀ i : Fin 2, (5 : ℤ) ∣ M i 0 := by
    intro i
    have h := hdiv ![1, 0] i
    rw [Matrix.mulVec_mulVec] at h
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hM1 : ∀ i : Fin 2, (5 : ℤ) ∣ M i 1 := by
    intro i
    have h := hdiv ![0, 1] i
    rw [Matrix.mulVec_mulVec] at h
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  obtain ⟨a00, ha00⟩ := hM0 0
  obtain ⟨a10, ha10⟩ := hM0 1
  obtain ⟨a01, ha01⟩ := hM1 0
  obtain ⟨a11, ha11⟩ := hM1 1
  change (5 : ℤ) ^ 2 ∣ M.det
  rw [Matrix.det_fin_two, ha00, ha10, ha01, ha11]
  refine ⟨a00 * a11 - a01 * a10, ?_⟩
  ring

/-- Full mod-5 rank-zero kernel forcing for `Q F = 368640 I₂`: if `Q` vanishes mod `5` on `ℤ²`
(`5 ∣ Q v` for all `v ∈ ℤ²`), then `5^2 ∣ det Q` AND `¬ (5 ∣ det F)` (both factors of `5` in
`368640^2 = (2^13 * 9 * 5)^2` are absorbed by `Q`). -/
theorem b73_mod5_rank_zero_forces_both_old_fives
    (Q F : Matrix (Fin 2) (Fin 2) ℤ)
    (hQF : Q * F = (368640 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))
    (hdiv : ∀ v : Fin 2 → ℤ, ∀ i : Fin 2, (5 : ℤ) ∣ (Q.mulVec v) i) :
    (5 : ℤ) ^ 2 ∣ Q.det ∧ ¬ ((5 : ℤ) ∣ F.det) := by
  have hQ25 : (5 : ℤ) ^ 2 ∣ Q.det := by
    have h1 := b73_mod5_sublattice_det_div25 Q 1 (by simpa [Matrix.one_mulVec] using hdiv)
    simpa only [Matrix.mul_one] using h1
  refine ⟨hQ25, ?_⟩
  intro hF5
  obtain ⟨q, hq⟩ := hQ25
  obtain ⟨f, hf⟩ := hF5
  have hdet := congrArg Matrix.det hQF
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hq, hf] at hdet
  have h125 : (125 : ℤ) ∣ (368640 : ℤ) ^ 2 := ⟨q * f, by linarith⟩
  norm_num at h125

/-- Exact Eisenstein trace ideal `8ℤ` congruence theorem: for any integer `a_p` and odd prime `p`,
the Frey–Eisenstein congruence `a_p ≡ p + 1 (mod 8)` is equivalent to `8 ∣ (p + 1 - a_p)`,
forces `a_p` even, and satisfies `((p : ZMod 8) + 1) * (a_p : ZMod 8) = 2 * ((p : ZMod 8) + 1)`. -/
theorem b73_eisenstein_trace_ideal_mod8
    (p : ℕ) (a_p : ℤ) (hp_odd : Odd p) :
    (((p : ℤ) + 1 - a_p) % 8 = 0 ↔ (8 : ℤ) ∣ ((p : ℤ) + 1 - a_p)) ∧
    (((a_p : ZMod 8) = ((p : ℤ) + 1 : ZMod 8)) ↔ (8 : ℤ) ∣ ((p : ℤ) + 1 - a_p)) ∧
    ((8 : ℤ) ∣ ((p : ℤ) + 1 - a_p) →
      (2 : ℤ) ∣ a_p ∧ ((p : ZMod 8) + 1) * (a_p : ZMod 8) = 2 * ((p : ZMod 8) + 1)) := by
  refine ⟨Int.dvd_iff_emod_eq_zero.symm, ?_, ?_⟩
  · constructor
    · intro hmod
      have hsub : (((p : ℤ) + 1 - a_p : ℤ) : ZMod 8) = 0 := by
        push_cast at hmod ⊢
        rw [hmod, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) + 1 - a_p) 8).mp hsub
    · intro hdvd
      have hzero : (((p : ℤ) + 1 - a_p : ℤ) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) + 1 - a_p) 8).mpr hdvd
      push_cast at hzero ⊢
      exact (sub_eq_zero.mp hzero).symm
  · intro hdvd
    obtain ⟨k, hk⟩ := hp_odd
    obtain ⟨m, hm⟩ := hdvd
    have heven : (2 : ℤ) ∣ a_p := by
      refine ⟨(k : ℤ) + 1 - 4 * m, ?_⟩
      omega
    refine ⟨heven, ?_⟩
    have hap : (a_p : ZMod 8) = (p : ZMod 8) + 1 := by
      have hzero : (((p : ℤ) + 1 - a_p : ℤ) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) + 1 - a_p) 8).mpr ⟨m, hm⟩
      push_cast at hzero
      exact (sub_eq_zero.mp hzero).symm
    rw [hap, hk]
    push_cast
    generalize (k : ZMod 8) = x
    have hx : (2 * x + 1 + 1) * (2 * x + 1 + 1) = 2 * (2 * x + 1 + 1) := by
      fin_cases x <;> decide
    exact hx

/-- Layer-2 non-vacuity witness for `B73`: explicit non-diagonal `2 × 2` integer matrices `U, V`
realizing `SymplecticPairingData` at level `368640` with Smith invariants `(160, 640)` and
`(576, 2304)`, `5 ∣ U`, and `9 ∣ V`. -/
theorem b73_exists_nontrivial_satisfier :
    ∃ (P : SymplecticPairingData) (U₂ V₂ : Matrix (Fin 2) (Fin 2) ℤ),
      P.m = 368640 ∧ P.d₁ = 160 ∧ P.d₂ = 640 ∧ P.e₁ = 576 ∧ P.e₂ = 2304 ∧
      P.U 0 1 ≠ 0 ∧
      P.U = (5 : ℤ) • U₂ ∧ P.V = (9 : ℤ) • V₂ ∧
      U₂ * V₂ = (8192 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  let U₂ : Matrix (Fin 2) (Fin 2) ℤ := !![32, 32; 0, 128]
  let V₂ : Matrix (Fin 2) (Fin 2) ℤ := !![256, -64; 0, 64]
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![160, 160; 0, 640]
  let V : Matrix (Fin 2) (Fin 2) ℤ := !![2304, -576; 0, 576]
  have hUV : U * V = (368640 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hU : U = (5 : ℤ) • U₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, U₂]
  have hV : V = (9 : ℤ) • V₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, V₂]
  have hne : U 0 1 ≠ 0 := by simp [U]
  let P : SymplecticPairingData :=
    { m := 368640
      d₁ := 160
      d₂ := 640
      e₁ := 576
      e₂ := 2304
      U := U
      V := V
      hm_pos := by decide
      hd_pos := by decide
      he_pos := by decide
      hd_dvd := by decide
      he_dvd := by decide
      h_mul := hUV
      h_detU := by simp [U, Matrix.det_fin_two]
      h_detV := by simp [V, Matrix.det_fin_two]
      h_cross1 := by decide
      h_cross2 := by decide }
  exact ⟨P, U₂, V₂, rfl, rfl, rfl, rfl, rfl, hne, hU, hV,
    b73_matrix_odd_factorization P.U P.V U₂ V₂ hU hV P.h_mul⟩

/-- Layer-2 falsifiability witness for `B73`: without full mod-5 entry divisibility `5 ∣ Q`,
`Q F = 368640 I₂` and `5 ∣ det Q` do NOT force `5^2 ∣ det Q` (one factor of `5` leaks into `F`). -/
theorem b73_exists_counterexample_without_divisibility :
    ∃ Q F : Matrix (Fin 2) (Fin 2) ℤ,
      Q * F = (368640 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      (5 : ℤ) ∣ Q.det ∧
      ¬ (∀ v : Fin 2 → ℤ, ∀ i : Fin 2, (5 : ℤ) ∣ (Q.mulVec v) i) ∧
      ¬ ((5 : ℤ) ^ 2 ∣ Q.det) ∧
      (5 : ℤ) ∣ F.det := by
  let Q : Matrix (Fin 2) (Fin 2) ℤ := !![5, 0; 0, 1]
  let F : Matrix (Fin 2) (Fin 2) ℤ := !![73728, 0; 0, 368640]
  refine ⟨Q, F, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · decide
  · intro h
    have h1 := h ![0, 1] 1
    simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  · decide
  · decide


/-! ## Part B: `32766j1` Companion Curve Invariants & Signed Separators `3, 96, 288` (`B74`) -/

/-- Exact factorizations of the `32766j1` modular degree `37440`, conductor `32766`,
and level-`16383 = 2^14 - 1` Ribet sublevel, with primality of all prime factors. -/
theorem b74_companion_32766j1_factorizations :
    37440 = 2 ^ 6 * 3 ^ 2 * 5 * 13 ∧
    37440 = 64 * 9 * 5 * 13 ∧
    32766 = 2 * 3 * 43 * 127 ∧
    16383 = 3 * 43 * 127 ∧
    16383 = 2 ^ 14 - 1 ∧
    32766 = 2 * 16383 ∧
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 13 ∧
    Nat.Prime 43 ∧ Nat.Prime 127 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Exact signed separator divisibility and index identities (`3`, `96 = 2^5 * 3`, `288 = 2^5 * 3^2`)
at level `32766`. -/
theorem b74_signed_separator_identities :
    96 = 2 ^ 5 * 3 ∧
    288 = 2 ^ 5 * 3 ^ 2 ∧
    3 ∣ 96 ∧
    96 ∣ 288 ∧
    288 = 3 * 96 ∧
    368640 / 288 = 1280 ∧
    1280 = 2 ^ 8 * 5 ∧
    368640 = 288 * 1280 := by
  decide

/-- General signed separator divisibility & quotient-index theorem (`B74`):
Given an additive homomorphism `φ : M →+ ℤ` and nested sublattices `K₁ ≤ K₂ ≤ M` whose
`φ`-images are `d₁ ℤ` and `d₂ ℤ` (`d₁, d₂ > 0`), we have `d₂ ∣ d₁`, there is a surjective
homomorphism `(K₂ ⧸ K₁.comap K₂.subtype) →+ ZMod (d₁ / d₂)`, and `(d₁ / d₂)` divides the
subgroup index `[K₂ : K₁] = (K₁.comap K₂.subtype).index`. -/
theorem b74_general_signed_separator_index_dvd
    {M : Type*} [AddCommGroup M]
    (φ : M →+ ℤ) (K₁ K₂ : AddSubgroup M) (hK : K₁ ≤ K₂)
    (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hφ₁ : K₁.map φ = AddSubgroup.zmultiples (d₁ : ℤ))
    (hφ₂ : K₂.map φ = AddSubgroup.zmultiples (d₂ : ℤ)) :
    d₂ ∣ d₁ ∧
    (∃ ψ : (K₂ ⧸ K₁.comap K₂.subtype) →+ ZMod (d₁ / d₂), Function.Surjective ψ) ∧
    (d₁ / d₂) ∣ (K₁.comap K₂.subtype).index := by
  have hd₁_mem₁ : (d₁ : ℤ) ∈ K₁.map φ := by
    rw [hφ₁]
    exact AddSubgroup.mem_zmultiples (d₁ : ℤ)
  obtain ⟨x₁, hx₁K₁, hφx₁⟩ := AddSubgroup.mem_map.mp hd₁_mem₁
  have hd₁_mem₂ : (d₁ : ℤ) ∈ AddSubgroup.zmultiples (d₂ : ℤ) := by
    rw [← hφ₂]
    exact AddSubgroup.mem_map.mpr ⟨x₁, hK hx₁K₁, hφx₁⟩
  have hdvdZ : (d₂ : ℤ) ∣ (d₁ : ℤ) := Int.mem_zmultiples_iff.mp hd₁_mem₂
  have hdvd : d₂ ∣ d₁ := Int.ofNat_dvd.mp hdvdZ
  let k : ℕ := d₁ / d₂
  have hk_mul : d₂ * k = d₁ := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k :=
    Nat.pos_of_ne_zero (fun hk0 => by rw [hk0, mul_zero] at hk_mul; omega)
  have : NeZero k := ⟨Nat.ne_of_gt hk_pos⟩
  have hmem₂_dvd : ∀ y : K₂, (d₂ : ℤ) ∣ φ y.1 := by
    intro y
    have hm : φ y.1 ∈ AddSubgroup.zmultiples (d₂ : ℤ) := by
      rw [← hφ₂]
      exact AddSubgroup.mem_map.mpr ⟨y.1, y.2, rfl⟩
    exact Int.mem_zmultiples_iff.mp hm
  have hd₂Z_ne : (d₂ : ℤ) ≠ 0 := by positivity
  let rawHom : K₂ →+ ZMod k :=
    { toFun := fun y => ((φ y.1 / (d₂ : ℤ) : ℤ) : ZMod k)
      map_zero' := by simp
      map_add' := fun x y => by
        obtain ⟨qx, hqx⟩ := hmem₂_dvd x
        obtain ⟨qy, hqy⟩ := hmem₂_dvd y
        have hsum : φ (x + y).1 = (d₂ : ℤ) * (qx + qy) := by
          change φ (x.1 + y.1) = _
          rw [map_add, hqx, hqy]
          ring
        rw [hsum, hqx, hqy,
          Int.mul_ediv_cancel_left _ hd₂Z_ne,
          Int.mul_ediv_cancel_left _ hd₂Z_ne,
          Int.mul_ediv_cancel_left _ hd₂Z_ne]
        push_cast
        ring }
  have hker : K₁.comap K₂.subtype ≤ rawHom.ker := by
    intro y hy
    rw [AddMonoidHom.mem_ker]
    have hm₁ : φ y.1 ∈ AddSubgroup.zmultiples (d₁ : ℤ) := by
      rw [← hφ₁]
      exact AddSubgroup.mem_map.mpr ⟨y.1, hy, rfl⟩
    obtain ⟨m, hm⟩ := Int.mem_zmultiples_iff.mp hm₁
    have hm' : φ y.1 = (d₂ : ℤ) * ((k : ℤ) * m) := by
      have hkZ : (d₁ : ℤ) = (d₂ : ℤ) * (k : ℤ) := by exact_mod_cast hk_mul.symm
      rw [hm, hkZ]
      ring
    change ((φ y.1 / (d₂ : ℤ) : ℤ) : ZMod k) = 0
    rw [hm', Int.mul_ediv_cancel_left _ hd₂Z_ne]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℤ) * m) k).mpr ⟨m, rfl⟩
  let ψ : (K₂ ⧸ K₁.comap K₂.subtype) →+ ZMod k :=
    QuotientAddGroup.lift (K₁.comap K₂.subtype) rawHom hker
  have hψ_surj : Function.Surjective ψ := by
    intro z
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    have hn_mem : (d₂ : ℤ) * n ∈ K₂.map φ := by
      rw [hφ₂, Int.mem_zmultiples_iff]
      exact ⟨n, rfl⟩
    obtain ⟨x, hxK₂, hφx⟩ := AddSubgroup.mem_map.mp hn_mem
    refine ⟨QuotientAddGroup.mk ⟨x, hxK₂⟩, ?_⟩
    change ((φ x / (d₂ : ℤ) : ℤ) : ZMod k) = (n : ZMod k)
    rw [hφx, Int.mul_ediv_cancel_left _ hd₂Z_ne]
  have e := QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj
  have hcard_quot : ψ.ker.index = k := by
    unfold AddSubgroup.index
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hlagrange : Nat.card ψ.ker * ψ.ker.index = (K₁.comap K₂.subtype).index :=
    AddSubgroup.card_mul_index ψ.ker
  rw [hcard_quot] at hlagrange
  refine ⟨hdvd, ⟨ψ, hψ_surj⟩, ⟨Nat.card ψ.ker, ?_⟩⟩
  calc
    (K₁.comap K₂.subtype).index = Nat.card ψ.ker * k := hlagrange.symm
    _ = (d₁ / d₂) * Nat.card ψ.ker := Nat.mul_comm _ _

/-- Non-trivial finite-index specialization of `B74`: when `K₂ ⧸ K₁` is finite,
the index `[K₂ : K₁]` is strictly positive and divisible by `d₁ / d₂`. -/
theorem b74_finite_signed_separator_pos_index
    {M : Type*} [AddCommGroup M]
    (φ : M →+ ℤ) (K₁ K₂ : AddSubgroup M) (hK : K₁ ≤ K₂)
    [Finite (K₂ ⧸ K₁.comap K₂.subtype)]
    (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hφ₁ : K₁.map φ = AddSubgroup.zmultiples (d₁ : ℤ))
    (hφ₂ : K₂.map φ = AddSubgroup.zmultiples (d₂ : ℤ)) :
    0 < (K₁.comap K₂.subtype).index ∧ (d₁ / d₂) ∣ (K₁.comap K₂.subtype).index :=
  ⟨Nat.card_pos, (b74_general_signed_separator_index_dvd φ K₁ K₂ hK d₁ d₂ hd₁ hd₂ hφ₁ hφ₂).2.2⟩

/-- Layer-2 non-vacuity witness for `B74`: concrete sublattices `K₁ ≤ K₂ ≤ ℤ` with
`φ(x) = 3 * x`, `φ(K₁) = 288 ℤ`, `φ(K₂) = 96 ℤ`, positive finite index `[K₂ : K₁] = 3`,
and `(288 / 96) = 3 ∣ [K₂ : K₁]`. -/
theorem b74_exists_nontrivial_satisfier :
    ∃ (φ : ℤ →+ ℤ) (K₁ K₂ : AddSubgroup ℤ),
      K₁ ≤ K₂ ∧
      K₁.map φ = AddSubgroup.zmultiples (288 : ℤ) ∧
      K₂.map φ = AddSubgroup.zmultiples (96 : ℤ) ∧
      96 ∣ 288 ∧
      0 < (K₁.comap K₂.subtype).index ∧
      (288 / 96) ∣ (K₁.comap K₂.subtype).index := by
  let φ : ℤ →+ ℤ :=
    { toFun := fun x => 3 * x
      map_zero' := by simp
      map_add' := fun x y => by ring }
  let K₁ : AddSubgroup ℤ := AddSubgroup.zmultiples (96 : ℤ)
  let K₂ : AddSubgroup ℤ := AddSubgroup.zmultiples (32 : ℤ)
  have hK : K₁ ≤ K₂ := by
    intro x hx
    obtain ⟨m, rfl⟩ := Int.mem_zmultiples_iff.mp hx
    exact Int.mem_zmultiples_iff.mpr ⟨3 * m, by ring⟩
  have hφ₁ : K₁.map φ = AddSubgroup.zmultiples (288 : ℤ) := by
    ext z
    simp only [AddSubgroup.mem_map, Int.mem_zmultiples_iff, φ, K₁, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    constructor
    · rintro ⟨x, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, by ring⟩
    · rintro ⟨m, rfl⟩
      exact ⟨96 * m, ⟨m, by ring⟩, by ring⟩
  have hφ₂ : K₂.map φ = AddSubgroup.zmultiples (96 : ℤ) := by
    ext z
    simp only [AddSubgroup.mem_map, Int.mem_zmultiples_iff, φ, K₂, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    constructor
    · rintro ⟨x, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, by ring⟩
    · rintro ⟨m, rfl⟩
      exact ⟨32 * m, ⟨m, by ring⟩, by ring⟩
  have hgen := b74_general_signed_separator_index_dvd φ K₁ K₂ hK 288 96 (by decide) (by decide) hφ₁ hφ₂
  have hfin : Finite (K₂ ⧸ K₁.comap K₂.subtype) := by
    let f : Fin 3 → (K₂ ⧸ K₁.comap K₂.subtype) := fun c =>
      QuotientAddGroup.mk ⟨(32 : ℤ) * (c.1 : ℤ), Int.mem_zmultiples_iff.mpr ⟨c.1, rfl⟩⟩
    have hf_surj : Function.Surjective f := by
      intro q
      refine QuotientAddGroup.induction_on q ?_
      rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := Int.mem_zmultiples_iff.mp hx
      have hr0 : 0 ≤ m % 3 := Int.emod_nonneg m (by norm_num)
      have hr3 : m % 3 < 3 := Int.emod_lt_of_pos m (by norm_num)
      let r : ℕ := (m % 3).toNat
      have hr_lt : r < 3 := by
        have : (r : ℤ) = m % 3 := Int.toNat_of_nonneg hr0
        omega
      have hr_eq : (r : ℤ) = m % 3 := Int.toNat_of_nonneg hr0
      have hdiv_eq : 3 * (m / 3) + m % 3 = m := by omega
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      dsimp [f]
      rw [QuotientAddGroup.eq]
      change -(32 * (r : ℤ)) + 32 * m ∈ K₁
      rw [Int.mem_zmultiples_iff]
      refine ⟨m / 3, ?_⟩
      linarith
    exact Finite.of_surjective f hf_surj
  have hpos : 0 < (K₁.comap K₂.subtype).index := by
    have : Finite (K₂ ⧸ K₁.comap K₂.subtype) := hfin
    exact Nat.card_pos
  exact ⟨φ, K₁, K₂, hK, hφ₁, hφ₂, hgen.1, hpos, hgen.2.2⟩

/-- Layer-2 falsifiability witness for `B74`: without the containment hypothesis `K₁ ≤ K₂`,
`φ(K₁) = d₁ ℤ` and `φ(K₂) = d₂ ℤ` do NOT imply `d₂ ∣ d₁`. -/
theorem b74_exists_counterexample_without_containment :
    ∃ (φ : ℤ →+ ℤ) (K₁ K₂ : AddSubgroup ℤ) (d₁ d₂ : ℕ),
      0 < d₁ ∧ 0 < d₂ ∧
      ¬ (K₁ ≤ K₂) ∧
      K₁.map φ = AddSubgroup.zmultiples (d₁ : ℤ) ∧
      K₂.map φ = AddSubgroup.zmultiples (d₂ : ℤ) ∧
      ¬ (d₂ ∣ d₁) := by
  let φ : ℤ →+ ℤ := AddMonoidHom.id ℤ
  let K₁ : AddSubgroup ℤ := AddSubgroup.zmultiples (96 : ℤ)
  let K₂ : AddSubgroup ℤ := AddSubgroup.zmultiples (288 : ℤ)
  refine ⟨φ, K₁, K₂, 96, 288, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · intro h
    have hmem : (96 : ℤ) ∈ K₂ := h (AddSubgroup.mem_zmultiples (96 : ℤ))
    have hdvd : (288 : ℤ) ∣ (96 : ℤ) := Int.mem_zmultiples_iff.mp hmem
    norm_num at hdvd
  · exact AddSubgroup.map_id K₁
  · exact AddSubgroup.map_id K₂


/-! ## Part C: Level-`16383` Ribet Oldform `ℤ[φ]` Congruence Arithmetic (`B75`) -/

/-- Elements `(a, b)` of the golden ring `ℤ[φ]` representing `a + b φ` with `φ^2 = φ + 1`. -/
abbrev ZPhi : Type := ℤ × ℤ

/-- Multiplication in `ℤ[φ]`: `(a + b φ)(c + d φ) = (ac + bd) + (ad + bc + bd) φ`. -/
def zphiMul (x y : ZPhi) : ZPhi :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

/-- Galois conjugation in `ℤ[φ]`: `φ ↦ 1 - φ`, sending `a + b φ ↦ (a + b) - b φ`. -/
def zphiConj (x : ZPhi) : ZPhi :=
  (x.1 + x.2, -x.2)

/-- Trace `Tr_{ℚ(√5)/ℚ}(a + b φ) = 2a + b`. -/
def zphiTrace (x : ZPhi) : ℤ :=
  2 * x.1 + x.2

/-- Norm `N_{ℚ(√5)/ℚ}(a + b φ) = a^2 + a b - b^2`. -/
def zphiNorm (x : ZPhi) : ℤ :=
  x.1 ^ 2 + x.1 * x.2 - x.2 ^ 2

/-- The ramified prime generator `√5 = 2φ - 1 = (-1, 2) ∈ ℤ[φ]`. -/
def zphiSqrt5 : ZPhi := (-1, 2)

/-- Multiplicativity of the `ℤ[φ]` norm. -/
theorem zphiNorm_mul (x y : ZPhi) :
    zphiNorm (zphiMul x y) = zphiNorm x * zphiNorm y := by
  simp only [zphiNorm, zphiMul]
  ring

/-- `x * conj(x) = (N(x), 0)` in `ℤ[φ]`. -/
theorem zphi_mul_conj (x : ZPhi) :
    zphiMul x (zphiConj x) = (zphiNorm x, 0) := by
  ext <;> simp [zphiMul, zphiConj, zphiNorm] <;> ring

/-- Properties of `√5 = (-1, 2) ∈ ℤ[φ]`: `(√5)^2 = 5`, `N(√5) = -5`, `conj(√5) = -√5`. -/
theorem zphiSqrt5_properties :
    zphiMul (-1, 2) (-1, 2) = (5, 0) ∧
    zphiNorm (-1, 2) = -5 ∧
    zphiConj (-1, 2) = (1, -2) := by
  decide

private theorem int_five_dvd_of_dvd_sq {z : ℤ} (h : (5 : ℤ) ∣ z ^ 2) : (5 : ℤ) ∣ z := by
  have hp : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
  rw [sq] at h
  rcases hp.dvd_or_dvd h with h1 | h2 <;> exact ‹_›

/-- Exact characterization of the ramified prime ideal `(√5)` in `ℤ[φ]`:
`5 ∣ N(x) ↔ 5 ∣ (2 x.1 + x.2) ↔ x ∈ (√5) ↔ conj(x) ∈ (√5)`. -/
theorem b75_ramified5_ideal_iff (x : ZPhi) :
    ((5 : ℤ) ∣ zphiNorm x ↔ (5 : ℤ) ∣ (2 * x.1 + x.2)) ∧
    ((∃ y : ZPhi, x = zphiMul (-1, 2) y) ↔ (5 : ℤ) ∣ (2 * x.1 + x.2)) ∧
    ((∃ y : ZPhi, zphiConj x = zphiMul (-1, 2) y) ↔ (5 : ℤ) ∣ (2 * x.1 + x.2)) := by
  have hnorm_id : zphiNorm x = 5 * (x.1 ^ 2 + x.1 * x.2) - (2 * x.1 + x.2) ^ 2 := by
    simp only [zphiNorm]
    ring
  have h1 : (5 : ℤ) ∣ zphiNorm x ↔ (5 : ℤ) ∣ (2 * x.1 + x.2) := by
    constructor
    · intro hN
      have hsq : (5 : ℤ) ∣ (2 * x.1 + x.2) ^ 2 := by
        obtain ⟨k, hk⟩ := hN
        refine ⟨x.1 ^ 2 + x.1 * x.2 - k, ?_⟩
        linarith
      exact int_five_dvd_of_dvd_sq hsq
    · rintro ⟨k, hk⟩
      rw [hnorm_id, hk]
      refine ⟨x.1 ^ 2 + x.1 * x.2 - 5 * k ^ 2, ?_⟩
      ring
  have h2 : ∀ u : ZPhi, (∃ y : ZPhi, u = zphiMul (-1, 2) y) ↔ (5 : ℤ) ∣ (2 * u.1 + u.2) := by
    intro u
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.2, ?_⟩
      simp only [zphiMul]
      ring
    · rintro ⟨d, hd⟩
      refine ⟨(2 * d - u.1, d), ?_⟩
      ext
      · simp only [zphiMul]; ring
      · simp only [zphiMul]; linarith
  have htrace_conj : 2 * (zphiConj x).1 + (zphiConj x).2 = 2 * x.1 + x.2 := by
    simp only [zphiConj]
    ring
  refine ⟨h1, h2 x, ?_⟩
  rw [h2 (zphiConj x), htrace_conj]

/-- Exact `√5` vs `5` valuation dichotomy for Ribet congruences over `ℤ[φ]` (`B75`):
1. Whenever `x ∈ (√5)` (and automatically `conj(x) ∈ (√5)` for the same ramified prime above `5`),
   `5 ∣ zphiNorm x` ALWAYS holds.
2. However, `5^2 ∣ zphiNorm x ↔ (5 ∣ x.1 ∧ 5 ∣ x.2)` (rational ideal `(5) = (√5)^2` divisibility). -/
theorem b75_ramified5_vs_rational5_dichotomy (x : ZPhi) :
    ((∃ y : ZPhi, x = zphiMul (-1, 2) y) →
      (∃ z : ZPhi, zphiConj x = zphiMul (-1, 2) z) ∧ (5 : ℤ) ∣ zphiNorm x) ∧
    ((5 : ℤ) ^ 2 ∣ zphiNorm x ↔ ((5 : ℤ) ∣ x.1 ∧ (5 : ℤ) ∣ x.2)) := by
  have hiff := b75_ramified5_ideal_iff x
  refine ⟨?_, ?_⟩
  · intro hx
    have htr : (5 : ℤ) ∣ (2 * x.1 + x.2) := hiff.2.1.mp hx
    exact ⟨hiff.2.2.mpr htr, hiff.1.mpr htr⟩
  · constructor
    · intro h25
      have h5 : (5 : ℤ) ∣ zphiNorm x := dvd_trans ⟨5, by norm_num⟩ h25
      obtain ⟨k, hk⟩ := hiff.1.mp h5
      have hb : x.2 = 5 * k - 2 * x.1 := by linarith
      have hsub : zphiNorm x = 25 * (x.1 * k - k ^ 2) - 5 * x.1 ^ 2 := by
        simp only [zphiNorm]
        rw [hb]
        ring
      obtain ⟨m, hm⟩ := h25
      norm_num at hm
      have h5sq : (5 : ℤ) ∣ x.1 ^ 2 := by
        refine ⟨x.1 * k - k ^ 2 - m, ?_⟩
        linarith
      have hx1 : (5 : ℤ) ∣ x.1 := int_five_dvd_of_dvd_sq h5sq
      obtain ⟨u, hu⟩ := hx1
      have hx2 : (5 : ℤ) ∣ x.2 := ⟨k - 2 * u, by linarith⟩
      exact ⟨⟨u, hu⟩, hx2⟩
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      simp only [zphiNorm]
      rw [hu, hv]
      refine ⟨u ^ 2 + u * v - v ^ 2, ?_⟩
      ring

/-- Layer-2 non-vacuity witness for `B75`: `x = (-1, 2) = √5` lies in `(√5)` (along with its
conjugate) and satisfies `5 ∣ N(x)` yet `¬ (5^2 ∣ N(x))`, whereas `x' = (5, 0)` satisfies `5^2 ∣ N(x')`. -/
theorem b75_exists_nontrivial_satisfier :
    ∃ x x' : ZPhi,
      x = (-1, 2) ∧ x' = (5, 0) ∧
      (∃ y : ZPhi, x = zphiMul (-1, 2) y) ∧
      (∃ z : ZPhi, zphiConj x = zphiMul (-1, 2) z) ∧
      (5 : ℤ) ∣ zphiNorm x ∧
      ¬ ((5 : ℤ) ^ 2 ∣ zphiNorm x) ∧
      (5 : ℤ) ^ 2 ∣ zphiNorm x' ∧
      (5 : ℤ) ∣ x'.1 ∧ (5 : ℤ) ∣ x'.2 := by
  refine ⟨(-1, 2), (5, 0), rfl, rfl, ⟨(1, 0), by decide⟩, ⟨(-1, 0), by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Layer-2 falsifiability witness for `B75`: `x = (1, 0)` has `zphiNorm x = 1`, failing `5 ∣ N(x)`
and failing membership in `(√5)`. -/
theorem b75_exists_counterexample_without_norm_div5 :
    ∃ x : ZPhi,
      x = (1, 0) ∧
      zphiNorm x = 1 ∧
      ¬ ((5 : ℤ) ∣ zphiNorm x) ∧
      ¬ (∃ y : ZPhi, x = zphiMul (-1, 2) y) := by
  refine ⟨(1, 0), rfl, by decide, by decide, ?_⟩
  intro h
  have h5 : (5 : ℤ) ∣ zphiNorm (1, 0) :=
    ((b75_ramified5_vs_rational5_dichotomy (1, 0)).1 h).2
  norm_num [zphiNorm] at h5

end Wave4Frey

#print axioms Wave4Frey.J2_mul_self
#print axioms Wave4Frey.J2_sq
#print axioms Wave4Frey.J2_transpose
#print axioms Wave4Frey.J2_det
#print axioms Wave4Frey.transpose_mul_J2_mul_self
#print axioms Wave4Frey.SymplecticPairingData.smith_product_eq_sq
#print axioms Wave4Frey.b73_five_level_pairings_and_odd_splits
#print axioms Wave4Frey.b73_matrix_odd_factorization
#print axioms Wave4Frey.b73_smith_invariant_identities
#print axioms Wave4Frey.b73_mod5_sublattice_det_div25
#print axioms Wave4Frey.b73_mod5_rank_zero_forces_both_old_fives
#print axioms Wave4Frey.b73_eisenstein_trace_ideal_mod8
#print axioms Wave4Frey.b73_exists_nontrivial_satisfier
#print axioms Wave4Frey.b73_exists_counterexample_without_divisibility
#print axioms Wave4Frey.b74_companion_32766j1_factorizations
#print axioms Wave4Frey.b74_signed_separator_identities
#print axioms Wave4Frey.b74_general_signed_separator_index_dvd
#print axioms Wave4Frey.b74_finite_signed_separator_pos_index
#print axioms Wave4Frey.b74_exists_nontrivial_satisfier
#print axioms Wave4Frey.b74_exists_counterexample_without_containment
#print axioms Wave4Frey.zphiNorm_mul
#print axioms Wave4Frey.zphi_mul_conj
#print axioms Wave4Frey.zphiSqrt5_properties
#print axioms Wave4Frey.b75_ramified5_ideal_iff
#print axioms Wave4Frey.b75_ramified5_vs_rational5_dichotomy
#print axioms Wave4Frey.b75_exists_nontrivial_satisfier
#print axioms Wave4Frey.b75_exists_counterexample_without_norm_div5
