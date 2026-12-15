import row31_charts.Modulus
import row31_charts.Gap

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
