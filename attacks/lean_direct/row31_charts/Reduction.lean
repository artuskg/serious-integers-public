import row31_charts.Point

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

open HomogContact
variable {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
variable {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}
variable {t : Solvers.Homogeneous π D} {x : X.pt F} {w : FinPlace F}

omit [NumberField K] in
/-- A normalized hit forces divisibility for *any* integral coordinates
and integral multiples of the coefficients, even if imprimitive. -/
theorem integral_hit (hw : t.hit x w)
    {u : Fin t.embedding.n → F} (hu : t.embedding.HasCoordinates x u)
    (hi : ∀ i, w.valuation F (u i) ≤ 1)
    {p : MvPolynomial (Fin t.embedding.n) K} (hp : p ∈ t.equations) (hn : p ≠ 0)
    {a : F} (ha : ∀ i, w.valuation F (a * (π.pt x).toRingHom (p.coeff i)) ≤ 1) :
    w.valuation F (a * p.eval₂ (π.pt x).toRingHom u) < 1 := by
  obtain ⟨_,z,hz,hz',ht⟩ := hw
  obtain ⟨b,hb,hlt⟩ := ht p hp hn
  obtain ⟨d,hd⟩ := t.cuts.1 p hp
  obtain ⟨c,rfl⟩ := (coordinates_to_rep _ _ _ hz).exists_unit_smul (coordinates_to_rep _ _ _ hu)
  let v := w.valuation F
  let r := (π.pt x).toRingHom
  have hc : v (c : F) ≤ 1 := by
    obtain ⟨j,hj⟩ := hz'.2
    have h : v ((c : F) * z j) ≤ 1 := hi j
    rwa [map_mul,show v (z j) = 1 from hj,mul_one] at h
  have hab : v a ≤ v b := by
    obtain ⟨i,he : v (b * r (p.coeff i)) = 1⟩ := hb.2
    calc
      v a = v a * v (b * r (p.coeff i)) := by rw [he,mul_one]
      _ = v b * v (a * r (p.coeff i)) := by rw [map_mul,map_mul,mul_left_comm]
      _ ≤ v b := mul_le_of_le_one_right zero_le (ha i)
  have hs : p.eval₂ r (c • z) = (c : F)^d * p.eval₂ r z :=
    PSpace.hom_eval_scale hd (MvPolynomial.eval₂Hom _ _) (MvPolynomial.eval₂Hom _ _) _
      (by simp) (by simp [Units.smul_def])
  apply lt_of_le_of_lt _ hlt
  change v (a * p.eval₂ r (c • z)) ≤ v (b * p.eval₂ r z)
  rw [hs,map_mul,map_mul,map_pow,map_mul]
  exact mul_le_mul' hab (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hc))

omit [NumberField K] in
/-- A single nonvanishing equation suffices. Different equations may be
chosen for different points. No information is required at excluded places. -/
theorem support_value
    {u : Fin t.embedding.n → F} (hu : t.embedding.HasCoordinates x u)
    {p : MvPolynomial (Fin t.embedding.n) K} (hp : p ∈ t.equations)
    {a : F} {E : 𝓞 F} (hne : E ≠ 0)
    (he : (E : F) = a * p.eval₂ (π.pt x).toRingHom u)
    (hi : ∀ v : FinPlace F, v.comap (π.pt x).toRingHom ∉ t.S →
      (∀ i, v.valuation F (u i) ≤ 1) ∧
      ∀ i, v.valuation F (a * (π.pt x).toRingHom (p.coeff i)) ≤ 1)
    (hv : t.hit x w) : E ∈ w.asIdeal := by
  have hp' : p ≠ 0 := by
    rintro rfl
    apply hne
    simpa using he
  obtain ⟨h₁,h₂⟩ := hi w hv.1
  apply (w.valuation_lt_one_iff_mem (K := F) E).mp
  change w.valuation F (E : F) < 1
  rw [he]
  exact integral_hit hv hu h₁ hp hp' h₂

theorem point_no_contact (x : (sp ℚ).pt F) (v : FinPlace F) :
    ¬ pointContact.hit x v := by
  rintro ⟨_,u,_,_,hp⟩
  obtain ⟨a,ha,hs⟩ := hp 1 (List.mem_singleton_self _) one_ne_zero
  obtain ⟨i,hi⟩ := ha.2
  simp only [MvPolynomial.eval₂_one,mul_one] at hs
  simp only [MvPolynomial.coeff_one] at hi
  split at hi <;> simp_all

theorem point_count (x : (sp ℚ).pt F) : pointProblem.contact.count x = 0 :=
  count_one _ _ (fun v hv => (point_no_contact x v hv).elim)

end Row31.Ladder
end
