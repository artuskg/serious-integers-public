import row31_phasetests.Orbit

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
