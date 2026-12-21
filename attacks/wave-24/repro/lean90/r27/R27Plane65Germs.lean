import R27Germs60

/-! A two-variable germ produces a patch of uniform positive size.
The two limits here use the product filter, including the centre itself. -/
noncomputable section
namespace R27Plane65
open Area58 Filter Row27 Set
open scoped Topology Classical
set_option maxHeartbeats 1800000
abbrev Der := XY →L[ℝ] XY
abbrev Tests := Fin 3 → XY → ℝ
def scaleOf (x : ℝ) := max 1 |x|

def deviation (p : Plane → XY) (g : Plane → XY → XY) (F : XY → ℝ)
    (q : Plane × XY) := (F (g q.1 q.2) - F (p q.1)) / scaleOf (F (p q.1))

def Local (p : Plane → XY) (W : Plane → ℝ) (T : Tests) : Prop :=
  ∀ U : Ultrafilter Plane,
    let L := (U : Filter Plane) ×ˢ 𝓝 (0 : XY)
    ∃ (g b : Plane → XY → XY) (d : Plane → XY → Der) (a : ℝ),
      (∀ᶠ q in L, b q.1 (g q.1 q.2) = q.2 ∧ HasFDerivAt (g q.1) (d q.1 q.2) q.2 ∧
        (d q.1 q.2).det ≠ 0) ∧
      Tendsto (fun q => W q.1 / |(d q.1 q.2).det|) L (𝓝 a) ∧
      ∀ i, Tendsto (deviation p g (T i)) L (𝓝 0)

def tube (p : XY) (T : Tests) (ε : ℝ) : Set XY :=
  {x | ∀ i, |T i x - T i p| ≤ ε * scaleOf (T i p)}

theorem patchOfDet {W c : ℝ} {S : Set XY} (hc : c ≤ 1)
    (g : XY → XY) (d : XY → Der)
    (df : ∀ x ∈ square, HasFDerivWithinAt g (d x) square x)
    (inj : InjOn g square) (into : MapsTo g square S)
    (bound : ∀ x ∈ square, c*W ≤ |(d x).det|) :
    Nonempty (Patch W c S) :=
  ⟨⟨g,d,df,inj,into,false,false,id,1,1,fun x => |(d x).det|,
    fun _ _ => by simpa [axis] using hc,fun _ _ => by simpa [axis] using hc,
    bound,fun _ _ => by simp [axis]⟩⟩

theorem rescale {W M ρ : ℝ} {S : Set XY} (g b : XY → XY) (d : XY → Der)
    (hm : 0 < M) (hr : 0 < ρ)
    (data : ∀ u : XY, ‖u‖ ≤ ρ → b (g u) = u ∧ HasFDerivAt g (d u) u ∧
      W ≤ M * |(d u).det| ∧ g u ∈ S)
    {c : ℝ} (hc : c ≤ min 1 (ρ^2/M)) (hw : 0 ≤ W) :
    Nonempty (Patch W c S) := by
  let s : Der := ρ • ContinuousLinearMap.id ℝ XY
  have ok (x : XY) (h : x ∈ square) : ‖s x‖ ≤ ρ := by
    have hn : ‖x‖ ≤ 1 := by
      rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg h.1.1,abs_of_nonneg h.2.1]
      exact ⟨h.1.2,h.2.2⟩
    change ‖ρ • x‖ ≤ ρ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hn
  have det (x : XY) : ((d (s x)).comp s).det = ρ^2 * (d (s x)).det := by
    have eq : (d (s x)).comp s = ρ • d (s x) := by ext <;> simp [s]
    rw [eq]
    change LinearMap.det (ρ • (d (s x)).toLinearMap) = _
    rw [LinearMap.det_smul,Module.finrank_prod,Module.finrank_self]
  apply patchOfDet (le_min_iff.mp hc).1 (g ∘ s) (fun x => (d (s x)).comp s)
  · exact fun x hx => ((data _ (ok x hx)).2.1.comp x s.hasFDerivAt).hasFDerivWithinAt
  · intro x hx y hy eq
    have e : s x = s y := (data _ (ok x hx)).1.symm.trans
      ((congrArg b eq).trans (data _ (ok y hy)).1)
    exact smul_right_injective XY hr.ne' e
  · exact fun x hx => (data _ (ok x hx)).2.2.2
  intro x hx
  rw [det,abs_mul,abs_of_pos (sq_pos_of_pos hr)]
  apply (mul_le_mul_of_nonneg_right (le_min_iff.mp hc).2 hw).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hm,mul_assoc,mul_comm |(d (s x)).det| M]
  exact mul_le_mul_of_nonneg_left (data _ (ok x hx)).2.2.1 (sq_nonneg _)

theorem uniform {p : Plane → XY} {W : Plane → ℝ} {T : Tests}
    (germ : Local p W T) (hw : ∀ z, 0 ≤ W z) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, Nonempty (Patch (W z) c (tube (p z) T ε)) := by
  by_contra! fail
  choose! z hz using fail
  let V := Ultrafilter.of (𝓝[>] (0 : ℝ))
  let U := Ultrafilter.map z V
  let L := (U : Filter Plane) ×ˢ 𝓝 (0 : XY)
  obtain ⟨g,b,d,a,reg,jac,h⟩ := germ U
  let M := |a| + 1
  have hm : 0 < M := by unfold M; positivity
  have j : ∀ᶠ q in L, W q.1 / |(d q.1 q.2).det| < M :=
    jac.eventually (gt_mem_nhds (show a < M from lt_add_of_le_of_pos (le_abs_self _) one_pos))
  have e : ∀ᶠ q in L, ∀ i, |deviation p g (T i) q| < ε := by
    rw [Filter.eventually_all]
    intro i
    exact (h i).abs.eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨P,hP,Q,hQ,good⟩ := eventually_prod_iff.mp (reg.and (j.and e))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (show {x | Q x} ∈ 𝓝 (0 : XY) from hQ)
  let ρ := r/2
  have hr' : 0 < ρ := by unfold ρ; positivity
  have tail : ∀ᶠ c in (V : Filter ℝ), 0 < c ∧ c ≤ min 1 (ρ^2/M) :=
    by
      apply Eventually.filter_mono (Ultrafilter.of_le (𝓝[>] (0 : ℝ)))
      exact eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        (ge_mem_nhds (by positivity : (0:ℝ) < min 1 (ρ^2/M))))
  have pick : ∀ᶠ c in (V : Filter ℝ), P (z c) := by
    simpa only [U,Ultrafilter.coe_map,eventually_map] using hP
  obtain ⟨c,⟨pos,small⟩,hc⟩ := (tail.and pick).exists
  apply (not_nonempty_iff.mpr (hz c pos))
  refine rescale (g (z c)) (b (z c)) (d (z c)) hm hr' ?_ small (hw _)
  intro u hu
  have hu' : Q u := sub (by rw [Metric.mem_ball,dist_zero_right]; unfold ρ at hu; linarith)
  obtain ⟨⟨i,diff,nz⟩,w,close⟩ := good hc hu'
  refine ⟨i,diff,((div_lt_iff₀ (abs_pos.mpr nz)).mp w).le,fun k => ?_⟩
  have v := close k
  rw [deviation,abs_div,abs_of_pos (show 0 < scaleOf _ from zero_lt_one.trans_le
    (le_max_left _ _))] at v
  exact ((div_lt_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp v).le

end R27Plane65
