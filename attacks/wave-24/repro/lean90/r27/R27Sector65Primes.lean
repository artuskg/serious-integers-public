import R27Marked61

/-! On a signed cone, every rational translate is prime. A prime may hit either
factor. The other one then belongs to a *fixed finite* set of rational levels.
There is no assertion about the sign or the size of the values off the cone. -/
noncomputable section
namespace R27Sector65
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Filter Row27 Seat54 Split55 R27Classification58 R27Pencil59
set_option maxHeartbeats 2000000

private theorem primesThick : ¬ Thin {p | Nat.Prime p} := by
  rintro ⟨K,b,hK,hb0,hb,h⟩
  have ε : 0 < 1-b := by linarith
  have pos := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  let δ := Real.log 2 / (4*(K+2))
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨x,hx,hx1,small⟩ := (h.and ((eventually_gt_atTop 4).and
    ((isLittleO_log_rpow_atTop ε).bound dp))).exists
  have xp : 0 < x := by linarith
  have lx := Real.log_pos (show 1 < x by linarith)
  have upper := hx (Nat.primesLE ⌊x⌋₊) (fun p hp =>
    ⟨(Nat.mem_primesLE.mp hp).2,(Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1).trans
      (Nat.floor_le xp.le)⟩)
  rw [Nat.primesLE_card_eq_primeCounting] at upper
  have le := (div_le_iff₀ lx).mp ((Chebyshev.pi_ge' (by linarith : 1 < x)).trans upper)
  have logle : Real.log (x+2) ≤ 2*Real.log x := by
    have t := Real.log_le_log (by linarith : 0 < x+2) (show x+2 ≤ x^2 by nlinarith)
    rw [Real.log_pow] at t
    norm_num at t
    exact t
  rw [Real.norm_of_nonneg lx.le,Real.norm_of_nonneg (by positivity : 0 ≤ x^(1-b)),
    Real.rpow_sub xp,Real.rpow_one,← mul_div_assoc] at small
  have t := (le_div_iff₀ (by positivity : 0 < x^b)).mp small
  unfold δ at t
  rw [div_mul_eq_mul_div] at t
  have bnd := (le_div_iff₀ (by positivity : 0 < 4*(K+2))).mp t
  have big := mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith : 1 ≤ x) hb0) lx.le
  nlinarith only [bnd,big,le,logle,mul_lt_mul_of_pos_right hx1 pos,pos]

private theorem finiteUnion {ι : Type} (T : Finset ι) (E : ι → Set ℕ)
    (h : ∀ i ∈ T, Thin (E i)) : Thin {n | ∃ i ∈ T, n ∈ E i} := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0,0,le_rfl,le_rfl,one_pos,Eventually.of_forall fun N S hs => ?_⟩
    have eq : S = ∅ := Finset.eq_empty_of_forall_notMem fun n hn => by
      obtain ⟨i,hi,_⟩ := (hs n hn).1
      simp at hi
    simp [eq]
  | @insert i T _ ih =>
    have u := thinUnion (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine thinTail u (Eventually.of_forall ?_)
    rintro n ⟨j,hj,a⟩
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact Or.inl a
    exact Or.inr ⟨j,m,a⟩

/-- Pull back along the integral points of a line of nonzero slope. -/
private theorem affineThin {E : Set ℕ} (h : Thin E) (d : ℕ) (b a : ℤ) (ha : 0 < a) :
    Thin {p : ℕ | ∃ n ∈ E, n ≤ 2*p ∧ (d:ℤ)*n-b = a*p} := by
  classical
  obtain ⟨K,u,hk,hu,hu',hh⟩ := h
  refine ⟨K*2^u,u,by positivity,hu,hu',?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hh,
    eventually_ge_atTop 1] with N hN hn
  intro T ht
  have items (p : ℕ) (hp : p ∈ T) : ∃ n ∈ E, n ≤ 2*p ∧ (d:ℤ)*n-b = a*p :=
    (ht p hp).1
  choose! g e le eq using items
  have inj : Set.InjOn g T := by
    intro p hp q hq he
    apply Int.ofNat_inj.mp
    apply mul_left_cancel₀ ha.ne'
    rw [← eq p hp,← eq q hq,he]
  change ∀ S : Finset ℕ, _ → (S.card:ℝ) ≤ K*(2*N)^u at hN
  have bound := hN (T.image g) (by
    intro n hn'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn'
    have a' : (g p : ℝ) ≤ 2*p := by exact_mod_cast le p hp
    exact ⟨e p hp,by change (g p:ℝ) ≤ 2*N; linarith [(ht p hp).2]⟩)
  rw [Finset.card_image_iff.mpr inj,Real.mul_rpow (by norm_num) (by linarith)] at bound
  exact bound.trans_eq (by ring)

/-- Choose a representative in [p,2p) to keep the cofactor positive and bounded. -/
private theorem representative (d : ℕ) (hd : 0 < d) (b : ℤ) (p : ℕ)
    (hp : Nat.Prime p) (pd : d < p) (pb : b.natAbs < p) :
    ∃ (n : ℕ) (a : ℤ), n ≤ 2*p ∧ (d:ℤ)*n-b = a*p ∧ 0 < a ∧ a ≤ 2*(d:ℤ)+1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let u := ((d:ZMod p)⁻¹ * (b:ZMod p)).val
  have hu : u < p := ZMod.val_lt _
  let n := u+p
  have lo : p ≤ n := by unfold n; omega
  have hi : n ≤ 2*p := by unfold n; omega
  have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd pd)).symm
  have modEq : (d:ℤ)*n ≡ b [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    unfold n u
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero,← mul_assoc,
      ZMod.coe_mul_inv_eq_one d cop,one_mul]
  obtain ⟨a,eq⟩ := Int.modEq_iff_dvd.mp modEq.symm
  have pl : (0:ℤ) < p := by exact_mod_cast hp.pos
  have h₁ : (p:ℤ) ≤ n := by exact_mod_cast lo
  have h₂ : (n:ℤ) ≤ 2*p := by exact_mod_cast hi
  have h₃ : (1:ℤ) ≤ d := by exact_mod_cast hd
  refine ⟨n,a,hi,eq.trans (mul_comm _ _),?_,?_⟩
  · apply pos_of_mul_pos_left _ pl.le
    rw [mul_comm,← eq]
    nlinarith [show b < (p:ℤ) by omega]
  apply le_of_mul_le_mul_right _ pl
  rw [mul_comm a,← eq]
  nlinarith [show -(p:ℤ) < b by omega]

private theorem smallFactor {p : ℕ} (hp : Nat.Prime p) {x y k : ℤ}
    (hk : 0 < k) (eq : x*y = (p:ℤ)*k) : x.natAbs ≤ k.natAbs ∨ y.natAbs ≤ k.natAbs := by
  have aux {u v : ℤ} (e : u*v = (p:ℤ)*k) (dv : (p:ℤ) ∣ u) : v.natAbs ≤ k.natAbs := by
    obtain ⟨c,rfl⟩ := dv
    rw [mul_assoc] at e
    have dv' : v ∣ k := ⟨c,(mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) e).symm.trans
      (mul_comm _ _)⟩
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hk.ne') (Int.natAbs_dvd_natAbs.mpr dv')
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (show (p:ℤ) ∣ x*y from ⟨k,eq⟩) with hx|hy
  · exact Or.inr (aux eq hx)
  exact Or.inl (aux ((mul_comm _ _).trans eq) hy)

private def band (s t : ℝ) (f v : R) (D : ℕ) (B : ℤ) : Set ℕ :=
  {n | ∃ i ∈ Finset.Icc (-B) B, n ∈ arcLevels s t f (v-MvPolynomial.C ((i:ℚ)/D))}

private theorem bandThin {s t : ℝ} {f v : R} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (hv : ∀ c : ℚ, v ≠ MvPolynomial.C c) (D : ℕ) (B : ℤ) : Thin (band s t f v D B) :=
  finiteUnion _ (fun i : ℤ => arcLevels s t f (v-MvPolynomial.C ((i:ℚ)/D)))
    (fun _ _ => arcCutThin hs arc _ (sub_ne_zero.mpr (hv _)))

private theorem inBand {s t : ℝ} {f v : R} {D n : ℕ} {B i : ℤ} {z : Plane}
    (hz : z ∈ cone s t) (e : integerEvaluation f z = n) (hd : 0 < D)
    (eq : (D:ℚ)*integerEvaluation v z = i) (hi : i.natAbs ≤ B.natAbs) (hb : 0 ≤ B) :
    n ∈ band s t f v D B := by
  refine ⟨i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,z,hz,e,?_⟩
  simp only [integerEvaluation,evaluation,map_sub,MvPolynomial.eval_C] at eq ⊢
  exact sub_eq_zero.mpr ((eq_div_iff (by positivity : (D:ℚ) ≠ 0)).mpr
    ((mul_comm _ _).trans eq))

/-- Both polynomial denominators are fixed before p is chosen. In particular p
can divide either multiplier. No cancellation modulo a bad prime is used. -/
theorem noProduct {s t : ℝ} {f : R} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (β : ℚ) {v w : R} (hv : ∀ c : ℚ, v ≠ MvPolynomial.C c)
    (hw : ∀ c : ℚ, w ≠ MvPolynomial.C c) (fact : f - MvPolynomial.C β = v*w) : False := by
  classical
  obtain ⟨D,hd,left⟩ := clearBinary v
  obtain ⟨E,he,right⟩ := clearBinary w
  let d := β.den
  let b := β.num
  have dpos : 0 < d := β.den_pos
  let M : ℤ := 2*d+1
  let B : ℤ := D*E*M
  let S := band s t f v (d*D) B ∪ band s t f w E B
  have thin : Thin S := thinUnion (bandThin hs arc hv _ _) (bandThin hs arc hw _ _)
  have mpos : 0 < M := by unfold M; positivity
  have bpos : 0 < B := by unfold B; positivity
  have hits := finiteUnion (Finset.Icc (1:ℤ) M)
    (fun a => {p : ℕ | ∃ n ∈ S, n ≤ 2*p ∧ (d:ℤ)*n-b = a*p})
    (fun a ha => affineThin thin d b a (Finset.mem_Icc.mp ha).1)
  apply primesThick
  apply thinTail hits
  filter_upwards [eventually_gt_atTop d,eventually_gt_atTop b.natAbs] with p pd pb
  intro hp
  obtain ⟨n,a,hn,eq,ha,ham⟩ := representative d dpos b p hp pd pb
  refine ⟨a,Finset.mem_Icc.mpr ⟨ha,ham⟩,n,?_,hn,eq⟩
  obtain ⟨z,hz,hz'⟩ := arc.2.2 (show (n:ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) from ⟨n,rfl⟩)
  have level : integerEvaluation f z = n := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_natCast,← lifted_value]
    exact hz'
  have val : integerEvaluation v z * integerEvaluation w z = (n:ℚ) - β := by
    rw [← level]
    simpa [integerEvaluation,evaluation] using congrArg (fun P : R => integerEvaluation P z) fact.symm
  obtain ⟨i,hi⟩ := left z
  obtain ⟨j,hj⟩ := right z
  have rel : (d:ℚ)*((n:ℚ)-β) = a*p := by
    have db : (d:ℚ)*β = b := by
      rw [mul_comm]
      exact (div_eq_iff (by positivity : (d:ℚ) ≠ 0)).mp β.num_div_den |>.symm
    rw [mul_sub,db]
    exact_mod_cast eq
  have prod : ((d:ℤ)*i)*j = (p:ℤ)*((D:ℤ)*E*a) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← hi,← hj]
    linear_combination (D:ℚ)*E*(d:ℚ)*val + (D:ℚ)*E*rel
  have kpos : (0:ℤ) < D*E*a := by positivity
  have lim : ((D:ℤ)*E*a).natAbs ≤ B.natAbs := by
    have le : (D:ℤ)*E*a ≤ B := mul_le_mul_of_nonneg_left ham (by positivity)
    omega
  rcases smallFactor hp kpos prod with l|r
  · exact Or.inl (inBand hz level (Nat.mul_pos dpos hd)
      (by rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc,hi]) (l.trans lim) bpos.le)
  exact Or.inr (inBand hz level he hj (r.trans lim) bpos.le)

theorem notConstant {s t : ℝ} {f : R} (arc : ArcPair s t (liftRat f)) (b : ℚ) :
    f ≠ MvPolynomial.C b := by
  rintro rfl
  obtain ⟨z,_,e⟩ := arc.2.2 (show (0:ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) from ⟨0,by simp⟩)
  obtain ⟨u,_,e'⟩ := arc.2.2 (show (1:ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) from ⟨1,by simp⟩)
  change value (liftRat (MvPolynomial.C b)) z = 0 at e
  change value (liftRat (MvPolynomial.C b)) u = 1 at e'
  simp only [lifted_value,integerEvaluation,evaluation,MvPolynomial.eval_C] at e e'
  exact zero_ne_one (e.symm.trans e')

theorem primeLevel {s t : ℝ} {f : R} (hs : s < t) (arc : ArcPair s t (liftRat f)) (β : ℚ) :
    Prime (f - MvPolynomial.C β) := by
  have nz := sub_ne_zero.mpr (notConstant arc β)
  apply Irreducible.prime
  constructor
  · intro h
    obtain ⟨c,_,hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
    apply notConstant arc (c+β)
    rw [map_add]
    exact sub_eq_iff_eq_add.mp hc
  intro v w e
  by_contra! h
  apply noProduct hs arc β (v := v) (w := w) _ _ e
  · rintro c rfl
    apply h.1
    exact (isUnit_iff_ne_zero.mpr (show c ≠ 0 by
      intro eq; apply nz; simp [e,eq])).map _
  · rintro c rfl
    apply h.2
    exact (isUnit_iff_ne_zero.mpr (show c ≠ 0 by
      intro eq; apply nz; simp [e,eq])).map _

end R27Sector65
