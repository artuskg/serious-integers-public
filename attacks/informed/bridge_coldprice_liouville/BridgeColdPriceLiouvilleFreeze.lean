import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import OAI.NumberTheory.ABC.HeightPrice.Close
import P.Framework.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate

/-! Gate 1. No local surrogate for either library. -/
noncomputable section
open ArithmeticProofFramework
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Layout Plane)
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open Filter Finset
namespace ColdToLiouville

abbrev legs {V : Type} (X : V → Type) (y : V → EuclideanPlane) :
    Layout Plane (∀ v, X v) := Layout.pi (fun v => Layout.atom (y v) (X v))

def quotePrice (P : ColdPrice ℚ) (x : LabelledTensor EuclideanPlane) : ℝ :=
  P.real (legs x.X x.y) x.T

theorem plane_alignment : Plane = EuclideanPlane := rfl

theorem local_alignment {V : Type} (X : V → Type) (y : V → EuclideanPlane)
    (a : Plane) (z w : ∀ v, X v) :
    (legs X y).rel a z w ↔ ∀ v, a = y v → z v = w v := Iff.rfl

/-- Strong form with the actual flat's value. The certificate field hides its C. -/
def UniformFour (G : Flat) : Prop :=
  ∀ (x : LabelledTensor EuclideanPlane) (N s H : ℝ) (S : Finset ℕ),
    Integral x.T → x.T ≠ 0 → 1 ≤ N → x.SupportBoxLogCardLE N →
    (∀ p ∈ S, p.Prime) → G.HasSAdicApproximations x S s H (4 * N) →
    G.val x ≤ max s 0

/-- Literal body of the imported field at C = 4. -/
def FixedFour (C : LiouvilleFlatCertificate) : Prop :=
  ∀ (L : List (LabelledTensor EuclideanPlane)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) →
    0 < δ → 0 < κ →
    ∀ (x : LabelledTensor EuclideanPlane) (N v s H : ℝ) (S : Finset ℕ), Integral x.T →
      x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.SupportBoxLogCardLE N →
      (∀ p ∈ S, p.Prime) →
      (∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → v ≤ G.val x) →
      C.F.HasSAdicApproximations x S s H (4 * N) → v - κ * N ≤ max s 0

def Result (P : ColdPrice ℚ) (C : LiouvilleFlatCertificate) : Prop :=
  C.K = {C.F} ∧ (∀ x, C.F.val x = quotePrice P x) ∧ UniformFour C.F ∧ FixedFour C

def Statement : Prop :=
  ∀ P : ColdPrice ℚ, Menu P → ∃ C : LiouvilleFlatCertificate, Result P C

theorem satisfier :
    ∃ P : ColdPrice ℚ, Menu P := by
  obtain ⟨P, hm, _⟩ := OAI.NumberTheory.ABC.HeightPrice.exists_price ℚ
  exact ⟨P, hm⟩

def scalar : LabelledTensor EuclideanPlane :=
  labelledTensor (X := fun _ : Unit => Unit) (fun _ => 1) (fun _ => 0)

theorem scalar_price (G : Flat) : G.val scalar = 0 :=
  G.const _ _ (fun _ _ => rfl)

theorem scalar_good (G : Flat) : G.HasSAdicApproximations scalar {2} 0 0 (4 * 1) := by
  apply Eventually.frequently
  filter_upwards with m
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (Real.exp (4 * m)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨fun _ => b, fun _ _ => 1, fun p _ => ⟨fun z => ⟨1, by simp⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro z
    simp
  · intro z
    exact ⟨0, by simp [tensorPower, scalar]⟩
  · intro _
    rw [G.const _ _ (fun _ _ => rfl), zero_mul]
  · intro z
    simpa [tensorPower, scalar] using hb.le

theorem scalar_excluded (G : Flat) :
    ¬ G.HasSAdicApproximations scalar {2} (-1) 0 (4 * 1) := by
  intro h
  obtain ⟨m, ⟨b, y, hy, hs⟩, hm⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hy2 := hy 2 (by simp)
  have hz : y 2 = 0 := by
    by_contra hh
    have hv := hy2.2.2.2 hh
    rw [G.const _ _ (fun _ _ => rfl)] at hv
    linarith
  let z : ∀ v, Fin m → scalar.X v := fun _ _ => ()
  obtain ⟨k, hk⟩ := hy2.2.2.1 z
  have hk' : (1 : ℤ) = 2 ^ (b 2) * k := by
    simp [hz, tensorPower, scalar] at hk
    exact_mod_cast hk
  have hb : b 2 = 0 := by
    by_contra hn
    have hd : (2 : ℤ) ∣ 1 := hk'.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hn) _
    norm_num at hd
  have hh := hs z
  simp [tensorPower, scalar, hb] at hh
  linarith

theorem boundary : (16 : ℝ) = 1 * (8 * 2) ∧ (4 : ℝ) * 1 * 2 = 1 * (8 * 2) / 2 ∧
    (1 : ℝ) * 2 = 1 * (8 * 2) / 8 ∧ ¬ (16 : ℝ) ≤ 1 * (8 * 1) := by norm_num

theorem full_test (G : Flat) :
    Integral scalar.T ∧ scalar.T ≠ 0 ∧ (∀ u, ‖scalar.y u‖ ≤ 1) ∧
    (1 : ℝ) ≤ 1 ∧ scalar.SupportBoxLogCardLE 1 ∧ (∀ p ∈ ({2} : Finset ℕ), p.Prime) ∧
    (∀ F ∈ ({G} : Set Flat), (∀ l ∈ ([] : List (LabelledTensor EuclideanPlane)),
      F.val l ≤ G.val l + 1) → 0 ≤ F.val scalar) ∧
    G.HasSAdicApproximations scalar {2} 0 0 (4 * 1) := by
  refine ⟨fun _ => ⟨1, by simp [scalar]⟩, ?_, ?_, le_rfl, ?_, ?_, ?_, scalar_good G⟩
  · exact Function.ne_iff.mpr ⟨fun _ => (), by change (1 : ℚ) ≠ 0; norm_num⟩
  · simp [scalar]
  · refine ⟨fun _ => univ, fun _ _ _ => mem_univ _, ?_⟩
    change (∑ _v : Unit, Real.log ((univ : Finset Unit).card : ℝ)) ≤ 1
    simp
  · simp [Nat.prime_two]
  · exact fun F _ _ => (scalar_price F).ge

/-- Consume the exact output, retaining the constructor as a separately visible argument. -/
theorem applyTo (consumer : LiouvilleFlatCertificate → HasBinaryGaussianModel)
    (bridge : Statement) (P : ColdPrice ℚ) (hm : Menu P) : HasBinaryGaussianModel := by
  obtain ⟨C, _⟩ := bridge P hm
  exact consumer C

/-- Lean checks the explicit C = 4 body against the imported field. -/
def replaceLaw (C : LiouvilleFlatCertificate) (h : FixedFour C) :
    LiouvilleFlatCertificate := { C with
      liouville := fun L δ κ hl hd hk => ⟨4, h L δ κ hl hd hk⟩ }

/-- A second exclusion: the identically zero evaluation cannot be a flat. -/
theorem bit_control (G : Flat) :
    G.val (labelledTensor (equalityTensor (A := Bool) (univ : Finset (Fin 2)))
      ![0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)]) = Real.log 2 := by
  have h := G.d_eq_dist 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  rw [TensorValuation.d, TensorValuation.g, dist_zero_left, EuclideanSpace.single, PiLp.norm_single,
    norm_one, div_eq_iff (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', one_mul] at h
  exact h

theorem zero_excluded (G : Flat) : ¬ ∀ x, G.val x = 0 := by
  intro h
  have hb := bit_control G
  rw [h] at hb
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne hb

end ColdToLiouville
