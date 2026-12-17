import OrbitDiscriminant
import EmbeddedHermite

noncomputable section
namespace CubicFields
open Module NumberField ClassGroupsAndFields.CountingFields

private theorem resolvent_id {K : Type} [Field K] [CharZero K]
    (u v w b c m : K) (hw : w = -u-v) (hq : m = u^2 + u*v + v^2) (hn : m ≠ 0)
    (hl : u^2 - v^2 = (b-3*c)*u + b*v)
    (hr : v^2 - w^2 = (b-3*c)*v + b*w) :
    4*m = (2*b-3*c)^2 + 27*c^2 ∧ u*v*w = -c*m ∧
      (u-v)*(v-w)*(w-u) = -(2*b-3*c)*m := by
  have h : m ^ 2 = ((b-3*c)^2 - (b-3*c)*b + b^2)*m := by
    calc
      m ^ 2 = (u^2-v^2)^2 + (u^2-v^2)*(v^2-w^2) + (v^2-w^2)^2 := by
        rw [hw, hq]
        ring
      _ = _ := by rw [hl, hr, hq, hw]; ring
  constructor
  · apply mul_right_cancel₀ hn
    linear_combination 4*h
  constructor
  · apply mul_left_cancel₀ (show (3 : K) ≠ 0 by norm_num)
    calc
      3*(u*v*w) = u*(u^2-v^2) - w*(v^2-w^2) := by rw [hw]; ring
      _ = _ := by rw [hl, hr, hw, hq]; ring
  · calc
      (u-v)*(v-w)*(w-u) = -((v-w)*(u^2-v^2) + (v-u)*(v^2-w^2)) := by ring
      _ = _ := by rw [hl, hr, hw, hq]; ring

variable {K : Type} [Field K] [NumberField K]

/-- Obtain a split cubic resolvent, including the wild case, directly from
the full ring of integers. The signs of c and k remain free. -/
theorem Rotation.resolvent (r : Rotation K) (hd : finrank ℚ K = 3) :
    ∃ (m c k : ℤ) (u : K), discr K = m^2 ∧ 4*m = k^2 + 27*c^2 ∧ c ≠ 0 ∧ k ≠ 0 ∧
      r.s u ≠ u ∧ r.s (r.s u) = -u-r.s u ∧ (m : K) = u^2 + u*r.s u + r.s u^2 ∧
      u*r.s u*r.s (r.s u) = -(c : K)*m := by
  obtain ⟨x, m, hi, hm, hn, gen⟩ := r.integral_orbit
  have hD := r.area_discr hd hi hm gen
  obtain ⟨a,b,c,hx⟩ := gen (x^2) (hi.pow 2)
  have hy := congrArg r.s hx
  have hz := congrArg r.s hy
  simp only [map_pow, map_add, map_mul, map_intCast, r.cube] at hy hz
  obtain ⟨t, ht⟩ := r.int_fixed ((hi.add (hi.map r.s)).add ((hi.map r.s).map r.s))
    (by rw [map_add, map_add, r.cube]; ring)
  let d := 3*b-2*t
  let k := 2*d-3*c
  let u := r.diff x
  let v := r.s u
  let w := r.s v
  have hw : w = -u-v := r.rotate x
  have hq : (m : K) = u^2 + u*v + v^2 := hm
  have h0 : (m : K) ≠ 0 := hm.symm ▸ hn
  have hl : u^2 - v^2 = ((d : K)-3*c)*u + d*v := by
    simp only [v, u, Rotation.diff, map_sub, d, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, ht]
    linear_combination 3*hx - 3*hz
  have hr := congrArg r.s hl
  simp only [map_sub, map_pow, map_add, map_mul, map_intCast, map_ofNat] at hr
  obtain ⟨h1,h2,h3⟩ := resolvent_id u v w d c m hw hq h0 hl hr
  have hu : u ≠ 0 := by
    intro he
    have hv : v = 0 := by rw [show v = r.s u from rfl, he, map_zero]
    exact h0 (by rw [hq, he, hv]; ring)
  have hv : v ≠ 0 := (map_ne_zero r.s).mpr hu
  have hw' : w ≠ 0 := (map_ne_zero r.s).mpr hv
  have huv : u ≠ v := by
    intro he
    have hvw : v = w := congrArg r.s he
    apply hu
    apply mul_left_cancel₀ (show (3 : K) ≠ 0 by norm_num)
    linear_combination 2*he + hvw + hw
  have hvw : v ≠ w := fun e => huv (r.s.injective e)
  have hwu : w ≠ u := by
    intro h
    exact huv ((r.cube u).symm.trans (congrArg r.s h))
  refine ⟨m, c, k, u, hD, ?_, ?_, ?_, Ne.symm huv, hw, hq, h2⟩
  · unfold k
    exact_mod_cast h1
  · intro he
    apply mul_ne_zero (mul_ne_zero hu hv) hw'
    rw [h2, he]
    simp
  · intro he
    have hcast : (2 : K)*d-3*c = 0 := by unfold k at he; exact_mod_cast he
    apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr huv) (sub_ne_zero.mpr hvw))
      (sub_ne_zero.mpr hwu)
    rw [h3, hcast]
    simp

abbrev Closure := AlgebraicClosure ℚ

/-- a and b are positive absolute values. Both signs of the root are
allowed. No choice of an embedding outside the original closure. -/
def Encodes (F : Subfields) (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ ∃ (m : ℤ) (x y z : Closure), discr F.1 = m^2 ∧
    4*m = (b : ℤ)^2 + 27*(a : ℤ)^2 ∧
    x ∈ F.1 ∧ y ∈ F.1 ∧ z ∈ F.1 ∧ x ∉ (⊥ : IntermediateField ℚ Closure) ∧
    ∀ t : Closure, t^3 - (m : Closure)*t + (a : Closure)*m = (t-x)*(t-y)*(t-z)

theorem code_exists (F : Subfields) (hd : finrank ℚ F.1 = 3)
    [IsGalois ℚ F.1] [IsCyclic (F.1 ≃ₐ[ℚ] F.1)] : ∃ a b : ℕ, Encodes F a b := by
  obtain ⟨r⟩ := rotation_exists hd
  obtain ⟨m,c,k,u,hD,hk,hc,hn,hu,hw,hq,hp⟩ := r.resolvent hd
  let j := F.1.val
  have hbot : j u ∉ (⊥ : IntermediateField ℚ Closure) := by
    intro h
    obtain ⟨q, hq'⟩ := IntermediateField.mem_bot.mp h
    have he : algebraMap ℚ F.1 q = u := j.injective ((j.commutes q).trans hq')
    exact hu (by rw [← he, r.s.commutes])
  have split (t : Closure) : t^3 - (m : Closure)*t + (c : Closure)*m =
      (t-j u)*(t-j (r.s u))*(t-j (r.s (r.s u))) := by
    have hq' := congrArg j hq
    have hp' := congrArg j hp
    simp only [map_intCast, map_add, map_mul, map_pow, map_neg] at hq' hp'
    rw [hw, map_sub, map_neg] at hp' ⊢
    linear_combination -t*hq' + hp'
  have hab : 4*m = (k.natAbs : ℤ)^2 + 27*(c.natAbs : ℤ)^2 := by
    simpa only [Int.natCast_natAbs, sq_abs] using hk
  refine ⟨c.natAbs, k.natAbs, Int.natAbs_pos.mpr hc, Int.natAbs_pos.mpr hn, m, ?_⟩
  rcases le_total 0 c with h|h
  · refine ⟨j u, j (r.s u), j (r.s (r.s u)), hD, hab, u.property, (r.s u).property,
      (r.s (r.s u)).property, hbot, fun t => ?_⟩
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h, split]
  · refine ⟨-j u, -j (r.s u), -j (r.s (r.s u)), hD, hab, F.1.neg_mem u.property,
      F.1.neg_mem (r.s u).property, F.1.neg_mem (r.s (r.s u)).property, ?_, fun t => ?_⟩
    · exact fun hneg => hbot (by simpa using (⊥ : IntermediateField ℚ Closure).neg_mem hneg)
    · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h, Int.cast_neg]
      linear_combination -split (-t)

theorem code_unique {F G : Subfields} (hf : finrank ℚ F.1 = 3) (hg : finrank ℚ G.1 = 3)
    {a b : ℕ} (hF : Encodes F a b) (hG : Encodes G a b) : F = G := by
  obtain ⟨_, _, m, x, y, z, _, hm, hx, _, _, hbot, hs⟩ := hF
  obtain ⟨_, _, n, p, q, r, _, hn, hp, hq, hr, _, ht⟩ := hG
  have hmn : m = n := by omega
  subst n
  have hxG : x ∈ G.1 := by
    have he := (ht x).symm.trans (hs x)
    simp only [sub_self, zero_mul, mul_eq_zero, sub_eq_zero] at he
    rcases he with (e|e)|e
    · exact e.symm ▸ hp
    · exact e.symm ▸ hq
    · exact e.symm ▸ hr
  let L := F.1 ⊓ G.1
  have hf' : L ≤ F.1 := inf_le_left
  have hg' : L ≤ G.1 := inf_le_right
  have hd := IntermediateField.finrank_dvd_of_le_right hf'
  rw [hf] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
  · have he : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp h
    exact (hbot (he ▸ (show x ∈ L from ⟨hx, hxG⟩))).elim
  · apply Subtype.ext
    exact (IntermediateField.eq_of_le_of_finrank_le hf' (hf.trans h.symm).le).symm.trans
      (IntermediateField.eq_of_le_of_finrank_le hg' (hg.trans h.symm).le)

end CubicFields
