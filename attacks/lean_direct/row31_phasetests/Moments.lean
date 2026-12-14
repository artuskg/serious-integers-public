import row31_phasetests.Signature

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
namespace Row31.Hermite
open Polynomial

/-- A checkable specification for monic squarefree reduction. Scaling the
gcd and both cofactors by reciprocal units does not change this condition. -/
def Reduced (f T : ℝ[X]) : Prop :=
  T.Monic ∧ ∃ a q, f = a*T ∧ derivative f = a*q ∧ IsCoprime T q

lemma reduced_exists {f : ℝ[X]} (hf : f ≠ 0) : ∃ T, Reduced f T := by
  classical
  let a := EuclideanDomain.gcd f (derivative f)
  obtain ⟨p,hp⟩ : a ∣ f := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨q,hq⟩ : a ∣ derivative f := EuclideanDomain.gcd_dvd_right _ _
  have haz : a ≠ 0 := left_ne_zero_of_mul (hp ▸ hf : a * p ≠ 0)
  have hpz : p ≠ 0 := right_ne_zero_of_mul (hp ▸ hf : a * p ≠ 0)
  have hu := leadingCoeff_ne_zero.mpr hpz
  have h : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA f (derivative f),EuclideanDomain.gcdB f (derivative f),?_⟩
    apply mul_left_cancel₀ haz
    have he : a = f * EuclideanDomain.gcdA f (derivative f) +
        derivative f * EuclideanDomain.gcdB f (derivative f) :=
      EuclideanDomain.gcd_eq_gcd_ab _ _
    calc
      _ = (a*p) * EuclideanDomain.gcdA f (derivative f) +
            (a*q) * EuclideanDomain.gcdB f (derivative f) := by ring
      _ = _ := by rw [← hp,← hq,← he,mul_one]
  let c := C p.leadingCoeff
  let v := C p.leadingCoeff⁻¹
  have hv : c*v = 1 := by rw [show c*v = C p.leadingCoeff * C p.leadingCoeff⁻¹ from rfl,
    ← map_mul,mul_inv_cancel₀ hu,map_one]
  refine ⟨p*v,monic_mul_leadingCoeff_inv hpz,a*c,q*v,?_,?_,?_⟩
  · calc
      f = a*p*(c*v) := by rw [hv,mul_one,← hp]
      _ = _ := by ring
  · calc
      derivative f = a*q*(c*v) := by rw [hv,mul_one,← hq]
      _ = _ := by ring
  · obtain ⟨x,y,hxy⟩ := h
    refine ⟨x*c,y*c,?_⟩
    calc
      _ = (x*p+y*q)*(c*v) := by ring
      _ = _ := by rw [hxy,hv,one_mul]

lemma Reduced.roots {f T : ℝ[X]} (h : Reduced f T) (hf : f ≠ 0) :
    T.roots.toFinset = f.roots.toFinset := by
  obtain ⟨ht,a,q,hp,hq,_⟩ := h
  ext x
  simp only [Multiset.mem_toFinset,mem_roots ht.ne_zero,mem_roots hf]
  refine ⟨fun hx => IsRoot.dvd hx (hp.symm ▸ dvd_mul_left _ _ : T ∣ f),
    isRoot_of_isRoot_of_dvd_derivative_mul hf ?_⟩
  exact ⟨q,by rw [hq,hp]; ring⟩

lemma Reduced.separable {f T : ℝ[X]} (h : Reduced f T) (hf : f ≠ 0) : T.Separable := by
  classical
  obtain ⟨ht,a,q,hp,hq,hc⟩ := h
  let ι := algebraMap ℝ ℂ
  have e : f.map ι = a.map ι * T.map ι := by rw [hp,Polynomial.map_mul]
  have e' : derivative (f.map ι) = a.map ι * q.map ι := by rw [derivative_map,hq,Polynomial.map_mul]
  have ne : f.map ι ≠ 0 := Polynomial.map_ne_zero hf
  have ne' : a.map ι * T.map ι ≠ 0 := e ▸ ne
  rw [← separable_map ι,← nodup_roots_iff_of_splits (Polynomial.map_ne_zero ht.ne_zero)
    (IsAlgClosed.splits _),Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_cases hx : (T.map ι).IsRoot x
  · have hn : ¬(q.map ι).IsRoot x := by
      have hc' : IsCoprime ((T.map ι).eval x) ((q.map ι).eval x) :=
        (hc.map (mapRingHom ι)).map (evalRingHom x)
      intro hz
      obtain ⟨u,v,huv⟩ := hc'
      rw [show (T.map ι).eval x = 0 from hx,show (q.map ι).eval x = 0 from hz] at huv
      simp at huv
    have hg : a.map ι * q.map ι ≠ 0 := mul_ne_zero (left_ne_zero_of_mul ne')
      (by intro he; apply hn; rw [he,IsRoot,eval_zero])
    have hr : (f.map ι).IsRoot x := IsRoot.dvd hx (by rw [e]; exact dvd_mul_left _ _)
    have hmul := derivative_rootMultiplicity_of_root hr
    have hpos := (rootMultiplicity_pos (Polynomial.map_ne_zero ht.ne_zero)).mpr hx
    rw [e',rootMultiplicity_mul hg,rootMultiplicity_eq_zero hn,e,rootMultiplicity_mul ne'] at hmul
    omega
  · rw [rootMultiplicity_eq_zero hx]; decide

lemma node_mul (a b : ℝ) : node (signOf (a*b)) = node (signOf a) * node (signOf b) := by
  rcases lt_trichotomy a 0 with ha|ha|ha <;> rcases lt_trichotomy b 0 with hb|hb|hb
  · have h := mul_pos_of_neg_of_neg ha hb
    simp [node,signOf,ha,hb,h.not_gt,h.ne']
  · simp [node,signOf,hb]
  · simp [node,signOf,ha,hb.not_gt,hb.ne',mul_neg_of_neg_of_pos ha hb]
  · simp [node,signOf,ha]
  · simp [node,signOf,ha]
  · simp [node,signOf,ha]
  · simp [node,signOf,hb,ha.not_gt,ha.ne',mul_neg_of_pos_of_neg ha hb]
  · simp [node,signOf,hb]
  · have h := mul_pos ha hb
    simp [node,signOf,ha.not_gt,ha.ne',hb.not_gt,hb.ne',h.not_gt,h.ne']

lemma node_pow (a : ℝ) (n : ℕ) : node (signOf (a^n)) = node (signOf a)^n := by
  induction n with
  | zero => norm_num [node,signOf]
  | succ n ih => rw [pow_succ,node_mul,ih,pow_succ]

variable {q : ℕ}
def moment (T : ℝ[X]) (p : Fin q → ℝ[X]) (a : Vec q) : ℤ :=
  let Q := Split.quadratic T (∏ i, p i ^ (a i).val)
  (sigPos Q : ℤ) - (sigNeg Q : ℤ)

theorem moment_eq {T f : ℝ[X]} (hf : f ≠ 0) (h : Reduced f T)
    (p : Fin q → ℝ[X]) (a : Vec q) :
    moment T p a = ∑ x ∈ f.roots.toFinset, entry a (pattern p x) := by
  simp only [moment,trace_signature h.1 (h.separable hf),h.roots hf]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_prod]
  simp only [entry,pattern,eval_pow]
  generalize (Finset.univ : Finset (Fin q)) = s
  induction s using Finset.induction_on with
  | empty => norm_num [node,signOf]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,node_mul,node_pow,ih]

/-- Complete mathematical univariate decision with no root enumeration in
the test. The two tails and signature queries suffice for every conjunction. -/
theorem hermite_decision {H T : ℝ[X]} (hH : H ≠ 0) (hd : derivative H ≠ 0)
    (ht : Reduced (H * derivative H) T)
    (p : Fin q → ℝ[X]) (hp : ∀ i, p i = 0 ∨ p i ∣ H) (s : Vec q) :
    (∃ x, s = pattern p x) ↔
      s = leftSigns p ∨ s = rightSigns p ∨ 0 < recover (moment T p) s :=
  sign_decision hH hd p hp s _ (moment_eq (mul_ne_zero hH hd) ht p)

end Row31.Hermite
end
