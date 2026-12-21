import R09Projective76Freeze

noncomputable section
namespace R09

universe u v w

variable {E : Type u} {K : Type v} {C : Type w}
  [Field E] [CharZero E] [Field K] [CharZero K]
  {m : Mark E K} {P Q : Base m}

/- Rational pivot factorization. No choice of chart is privileged. -/
theorem factor (X : M) (hn : X ≠ 0) (hd : X.det = 0) : RankOne X := by
  obtain ⟨i,j,h⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! hz
    exact hn (Matrix.ext fun i j => hz i j)
  refine ⟨fun a => X a j, fun b => X i b / X i j, fun he => h (congrFun he i), ?_, ?_⟩
  · intro he
    exact div_ne_zero h h (congrFun he j)
  · ext a b
    change X a b = X a j * (X i b / X i j)
    rw [← mul_div_assoc, eq_div_iff h]
    rw [Matrix.det_fin_two] at hd
    have cases₂ : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases cases₂ i with rfl|rfl <;> rcases cases₂ j with rfl|rfl <;>
      rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;>
      first | ring1 | linear_combination hd | linear_combination -hd

theorem detZero (T : Tensor P) (x : K)
    (ht : Algebra.trace ℚ K (m.B P.c * x^2) = 0) : (T.L.symm x).det = 0 := by
  have h := T.law (T.L.symm x)
  rw [T.L.apply_symm_apply, ht] at h
  exact (mul_eq_zero.mp h.symm).resolve_left T.kn

theorem cube (m : Mark E K) (b : ℚ) : Algebra.norm ℚ (b : E) = b^3 := by
  have h := Algebra.norm_algebraMap (S := E) b
  rw [m.degree] at h
  simpa using h

theorem markScale (m : Mark E K) (b : ℚ) (y : E) :
    m.B ((b : E) * y) = (b : K) * m.B y := by
  simpa only [Rat.smul_def] using m.B.map_smul b y

theorem normNonzero (m : Mark E K) {y : E} (hy : y ≠ 0) :
    Algebra.norm ℚ y ≠ 0 := by
  have : Module.Finite ℚ E := Module.finite_of_finrank_pos (by rw [m.degree]; decide)
  exact mt (Algebra.norm_eq_zero_iff.mp) hy

theorem orient (P : Base m) (y : E) (hy : y ≠ 0) :
    let ε : ℚ := if 0 < Algebra.norm ℚ y then 1 else -1
    ∃ d : E, 0 < Algebra.norm ℚ d ∧ (P.c*y)^2 = d^2 ∧
      P.c*y = (ε : E)*d ∧ m.B (P.c*y) = (ε : K)*m.B d := by
  dsimp only
  split
  · next h =>
      exact ⟨P.c*y, by rw [map_mul]; exact mul_pos P.positive h, rfl, by simp, by simp⟩
  · next h =>
      have neg := lt_of_le_of_ne (le_of_not_gt h) (normNonzero m hy)
      have hn : Algebra.norm ℚ (-1 : E) = -1 := by simpa using (show Algebra.norm ℚ ((-1 : ℚ) : E) = -1 from (cube m (-1)).trans (by norm_num))
      refine ⟨(-1)*(P.c*y), ?_, by ring, by push_cast; ring, ?_⟩
      · rw [map_mul, hn, map_mul, neg_one_mul]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg P.positive neg)
      · simp

theorem converse : Converse.{u,v} := by
  intro E K _ _ _ _ m P T x hx ht
  have hn : T.L.symm x ≠ 0 := by
    intro h
    apply hx
    rw [← T.L.apply_symm_apply x, h, map_zero]
  obtain ⟨s,t,hs,ht',hX⟩ := factor _ hn (detZero T x ht)
  have hy := T.l.free s hs
  have hz := T.r.free t ht'
  have he : T.L (outer s t) = x := by rw [← hX, T.L.apply_symm_apply]
  obtain ⟨d,hd,h2,hsign,hB⟩ := orient P _ (mul_ne_zero hy hz)
  refine ⟨s,t,hs,ht',hX,he,hy,hz,mul_ne_zero P.pn (pow_ne_zero 2 hy),
    mul_ne_zero P.qn (pow_ne_zero 2 hz), T.l.null s, T.r.null t,
    by rw [T.poly, he], d,hd,?_,hsign,hB⟩
  calc
    _ = (P.p*P.q)*(T.l.Y s*T.r.Y t)^2 := by ring
    _ = d^2 * m.a := by rw [P.product, ← h2]; ring

/- Recovery on the trace plane. Factors of the binary quadratic are minors.
There are no slope denominators, even when one of the coordinates vanishes. -/
theorem polynomial (a b c d x y : ℂ) :
    binary (a*c) (b*d) ((-a-b)*(-c-d)) x y = -(a*y-b*x)*(c*y-d*x) := by
  unfold binary
  ring

theorem plane (m : Mark E K) (z : E) (hz : Algebra.trace ℚ E z = 0) :
    m.ι 2 z = -m.ι 0 z - m.ι 1 z := by
  have h := m.sum z
  rw [hz, Rat.cast_zero] at h
  linear_combination h

theorem evaluate (m : Mark E K) (p q : E)
    (hp : Algebra.trace ℚ E p = 0) (hq : Algebra.trace ℚ E q = 0) (x y : ℂ) :
    binary (m.ι 0 (p*q)) (m.ι 1 (p*q)) (m.ι 2 (p*q)) x y =
      -(m.ι 0 p*y-m.ι 1 p*x)*(m.ι 0 q*y-m.ι 1 q*x) := by
  simp only [map_mul, plane m p hp, plane m q hq]
  exact polynomial _ _ _ _ _ _

theorem descend (m : Mark E K) {p r : E} (pn : p ≠ 0) (rn : r ≠ 0)
    (hp : Algebra.trace ℚ E p = 0) (hr : Algebra.trace ℚ E r = 0)
    (h : m.ι 0 p * m.ι 1 r - m.ι 1 p * m.ι 0 r = 0) :
    ∃ t : ℚ, t ≠ 0 ∧ r = (t : E)*p := by
  have hn (i : Fin 3) : m.ι i p ≠ 0 := (map_ne_zero_iff (m.ι i) (m.ι i).injective).mpr pn
  have h₁ : m.ι 1 (r/p) = m.ι 0 (r/p) := by
    rw [map_div₀, map_div₀, div_eq_div_iff (hn 1) (hn 0)]
    linear_combination h
  have h₂ : m.ι 2 (r/p) = m.ι 0 (r/p) := by
    rw [map_div₀, map_div₀, div_eq_div_iff (hn 2) (hn 0), plane m r hr, plane m p hp]
    linear_combination -h
  let t := Algebra.trace ℚ E (r/p) / 3
  have ht : r/p = (t : E) := by
    apply (m.ι 0).injective
    rw [map_ratCast]
    unfold t
    push_cast
    rw [← m.sum, h₁, h₂]
    ring
  have he := (div_eq_iff pn).mp ht
  exact ⟨t, fun h0 => rn (by simpa [h0] using he), he⟩

theorem complement {p q r s : E} {b t : ℚ}
    (pn : p ≠ 0) (bn : b ≠ 0) (tn : t ≠ 0) (hr : r = (t : E)*p)
    (h : r*s = (b : E)^2*(p*q)) :
    ∃ w : ℚ, w ≠ 0 ∧ s = (w : E)*q := by
  have te : (t : E) ≠ 0 := by exact_mod_cast tn
  refine ⟨b^2/t, div_ne_zero (pow_ne_zero 2 bn) tn, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero te pn)
  rw [← hr, h, hr]
  push_cast
  field_simp

theorem recover (m : Mark E K) {p q r s : E} {b : ℚ}
    (pn : p ≠ 0) (qn : q ≠ 0) (rn : r ≠ 0) (bn : b ≠ 0)
    (hp : Algebra.trace ℚ E p = 0) (hq : Algebra.trace ℚ E q = 0)
    (hr : Algebra.trace ℚ E r = 0) (hs : Algebra.trace ℚ E s = 0)
    (h : r*s = (b : E)^2*(p*q)) :
    ∃ t w : ℚ, t ≠ 0 ∧ w ≠ 0 ∧
      ((r = (t : E)*p ∧ s = (w : E)*q) ∨ (r = (t : E)*q ∧ s = (w : E)*p)) := by
  have hzero : binary (m.ι 0 (r*s)) (m.ι 1 (r*s)) (m.ι 2 (r*s)) (m.ι 0 r) (m.ι 1 r) = 0 := by
    rw [evaluate m r s hr hs]
    ring
  rw [h] at hzero
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast bn
  have hroot : binary (m.ι 0 (p*q)) (m.ι 1 (p*q)) (m.ι 2 (p*q)) (m.ι 0 r) (m.ι 1 r) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    simp only [binary, map_mul, map_pow, map_ratCast] at hzero ⊢
    linear_combination hzero
  rw [evaluate m p q hp hq, mul_eq_zero, neg_eq_zero] at hroot
  rcases hroot with h₁|h₂
  · obtain ⟨t,ht,et⟩ := descend m pn rn hp hr h₁
    obtain ⟨w,hw,ew⟩ := complement pn bn ht et h
    exact ⟨t,w,ht,hw,Or.inl ⟨et,ew⟩⟩
  · obtain ⟨t,ht,et⟩ := descend m qn rn hq hr h₂
    rw [mul_comm p q] at h
    obtain ⟨w,hw,ew⟩ := complement qn bn ht et h
    exact ⟨t,w,ht,hw,Or.inr ⟨et,ew⟩⟩


/- The arithmetic argument is on fractional ideals. The denominator is kept
throughout. No good-prime exception occurs. -/
theorem oddIndex {n : ℕ} (e f : Fin n → ℕ) (h : ∑ i, e i * f i = 3) :
    ∃ i, Odd (e i) := by
  by_contra! hn
  have even : Even (∑ i, e i * f i) := Finset.even_sum _ fun i _ =>
    (not_not.mp (mt Nat.not_even_iff_odd.mp (hn i))).mul_right (f i)
  rw [h] at even
  exact (by decide : ¬Even (3 : ℕ)) even

theorem rationalSquare (t : ℚ) (hp : 0 < t)
    (h : ∀ ℓ : ℕ, ℓ.Prime → Even (padicValRat ℓ t)) :
    ∃ a : ℚ, a ≠ 0 ∧ t = a^2 := by
  have num := Rat.num_pos.mpr hp
  have hn : t.num.natAbs ≠ 0 := by omega
  have hd := t.den_ne_zero
  have square : IsSquare (t.num.natAbs*t.den) := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro ℓ hℓ
    rw [Nat.factorization_mul hn hd, Finsupp.add_apply,
      Nat.factorization_def _ hℓ, Nat.factorization_def _ hℓ, Nat.even_iff]
    have he := h ℓ hℓ
    rw [Int.even_iff, padicValRat, padicValInt] at he
    omega
  obtain ⟨n,he⟩ := square
  have hdq : (t.den : ℚ) ≠ 0 := by exact_mod_cast hd
  have hnq : (t.num.natAbs : ℚ) * (t.den : ℚ) = (n : ℚ) * (n : ℚ) := by exact_mod_cast he
  have hnum : (t.num.natAbs : ℚ) = (t.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos num]
  have hfinal : t = ((n : ℚ)/t.den)^2 := by
    calc
      t = (t.num : ℚ) / t.den := (Rat.num_div_den t).symm
      _ = _ := by rw [← hnum]; field_simp; rw [hnq, sq]
  exact ⟨_, fun h0 => (ne_of_gt hp) (by simpa [h0] using hfinal), hfinal⟩

variable {A : Ordinary E C} {i j : C} {p r : E}

theorem liftPoint (hp : Point A p i) (pn : p ≠ 0) {y : E} (hy : y ≠ 0) :
    Point A (p*y^2) i := by
  obtain ⟨⟨a,ha,eq⟩,hv⟩ := hp
  refine ⟨⟨a*y,mul_ne_zero ha hy,by rw [eq]; ring⟩, ?_⟩
  intro ℓ h k
  rw [(A.primes ℓ h).mul k p _ pn (pow_ne_zero 2 hy), sq, (A.primes ℓ h).mul k y y hy hy]
  rw [Int.even_iff]
  have even := Int.even_iff.mp (hv ℓ h k)
  omega

theorem localEven (hp : Point A p i) (hr : Point A r j) (pn : p ≠ 0)
    {t : ℚ} (tn : t ≠ 0) (eq : r = (t : E)*p) (ℓ : ℕ) (h : ℓ.Prime)
    (k : Fin (A.primes ℓ h).n) :
    Even (((A.primes ℓ h).e k : ℤ) * padicValRat ℓ t) := by
  have hp' := hp.2 ℓ h k
  have hr' := hr.2 ℓ h k
  have te : (t : E) ≠ 0 := by exact_mod_cast tn
  rw [eq, (A.primes ℓ h).mul k _ _ te pn, (A.primes ℓ h).scalar k t tn] at hr'
  rw [Int.even_iff] at hp' hr' ⊢
  omega

theorem allEven (hp : Point A p i) (hr : Point A r j) (pn : p ≠ 0)
    {t : ℚ} (tn : t ≠ 0) (eq : r = (t : E)*p) (ℓ : ℕ) (h : ℓ.Prime) :
    Even (padicValRat ℓ t) := by
  obtain ⟨k,hk⟩ := oddIndex _ _ (A.primes ℓ h).degree
  have he := Int.even_mul.mp (localEven hp hr pn tn eq ℓ h k)
  exact he.resolve_left fun hh => Nat.not_even_iff_odd.mpr hk ((Int.even_coe_nat _).mp hh)

theorem cancelTwist (hp : Point A p i) (hr : Point A r j)
    {t : ℚ} (eq : r = (t : E)*p) :
    ∃ z : E, z ≠ 0 ∧ A.rep j = (t : E) * A.rep i * z^2 := by
  obtain ⟨a,ha,h₁⟩ := hp.1
  obtain ⟨b,hb,h₂⟩ := hr.1
  rw [h₂,h₁] at eq
  refine ⟨a/b, div_ne_zero ha hb, ?_⟩
  apply mul_left_cancel₀ A.dn
  apply mul_right_cancel₀ (pow_ne_zero 2 hb)
  rw [eq]
  field_simp

theorem line (hp : Point A p i) (hr : Point A r j) (pn : p ≠ 0)
    {t : ℚ} (tn : t ≠ 0) (eq : r = (t : E)*p) :
    i = j ∧ ∃ a : ℚ, a ≠ 0 ∧ r = (a : E)^2 * p := by
  obtain ⟨z,hz,h⟩ := cancelTwist hp hr eq
  have pos : 0 < t := by
    have vz : A.real z ≠ 0 := (map_ne_zero_iff A.real A.real.injective).mpr hz
    have hj := A.pos j
    rw [h, map_mul, map_mul, map_pow, map_ratCast, mul_assoc] at hj
    have ht := pos_of_mul_pos_left hj (mul_pos (A.pos i) (sq_pos_of_ne_zero vz)).le
    exact_mod_cast ht
  obtain ⟨a,ha,ht⟩ := rationalSquare t pos (allEven hp hr pn tn eq)
  have ae : (a : E) ≠ 0 := by exact_mod_cast ha
  rw [ht, Rat.cast_pow] at eq h
  refine ⟨(A.faithful j i ((a : E)*z) (mul_ne_zero ae hz) ?_).symm, a,ha,eq⟩
  rw [h]
  ring


/- Assemble both matches with one pair of parameters. -/
theorem compareLines (m : Mark E K) {p q r s : E} {b : ℚ} {i j : C × C}
    (pn : p ≠ 0) (qn : q ≠ 0) (rn : r ≠ 0) (bn : b ≠ 0)
    (hp : Algebra.trace ℚ E p = 0) (hq : Algebra.trace ℚ E q = 0)
    (hr : Algebra.trace ℚ E r = 0) (hs : Algebra.trace ℚ E s = 0)
    (pi' : Point A p i.1) (qi : Point A q i.2) (rj : Point A r j.1) (sj : Point A s j.2)
    (h : r*s = (b : E)^2*(p*q)) : Same i j ∧ SquareLines p q r s := by
  obtain ⟨t,w,ht,hw,hpair⟩ := recover m pn qn rn bn hp hq hr hs h
  rcases hpair with ⟨er,es⟩|⟨er,es⟩
  · obtain ⟨a,u',hu,h₁⟩ := line pi' rj pn ht er
    obtain ⟨c,v',hv,h₂⟩ := line qi sj qn hw es
    exact ⟨Or.inl ⟨a,c⟩, u',v',hu,hv,Or.inl ⟨h₁,h₂⟩⟩
  · obtain ⟨a,u',hu,h₁⟩ := line qi rj qn ht er
    obtain ⟨c,v',hv,h₂⟩ := line pi' sj pn hw es
    exact ⟨Or.inr ⟨c,a⟩, u',v',hu,hv,Or.inr ⟨h₁,h₂⟩⟩

theorem signLaw (P Q : Base m) (b : ℚ) (y : E) (h : Q.c = (b : E)*(P.c*y)) :
    0 < b ↔ 0 < Algebra.norm ℚ y := by
  have pos := Q.positive
  rw [h, map_mul, cube m, map_mul, ← mul_assoc] at pos
  constructor
  · intro hb
    exact pos_of_mul_pos_right pos (mul_pos (pow_pos hb 3) P.positive).le
  · intro hy
    have hc := pos_of_mul_pos_left (pos_of_mul_pos_left pos hy.le) P.positive.le
    by_contra! hn
    exact hc.not_ge (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn)

theorem divideTrace (Q : Base m) (z : K) (b : ℚ) (bn : b ≠ 0)
    (eq : m.B Q.c = (b : K)*z) : Algebra.trace ℚ K z = 0 := by
  have h := Q.zeroTrace
  rw [eq, ← Rat.smul_def, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left bn

theorem separation : Separation.{u,v,w} := by
  intro E K C _ _ _ _ m P Q T A i j hi hj b x bn xn eq
  obtain ⟨s,t,realized⟩ := converse T x xn (divideTrace Q _ b bn eq)
  have data := realized
  obtain ⟨_,_,_,_,hy,hz,hp,hq,tp,tq,poly,_⟩ := data
  have hc : Q.c = (b : E) * (P.c * (T.l.Y s * T.r.Y t)) := by
    apply m.fixed
    rw [markScale, poly, eq]
  have prod : Q.p*Q.q = (b : E)^2 * ((P.p*T.l.Y s^2)*(P.q*T.r.Y t^2)) := by
    calc
      Q.p*Q.q = (b : E)^2 * ((P.c^2*m.a) * (T.l.Y s*T.r.Y t)^2) := by
        rw [Q.product, hc]
        ring
      _ = _ := by rw [← P.product]; ring
  obtain ⟨pair,lines⟩ := compareLines (i := i) (j := j) m hp hq Q.pn bn
    tp tq Q.tp Q.tq (liftPoint hi.1 P.pn hy) (liftPoint hi.2 P.qn hz) hj.1 hj.2 prod
  exact ⟨pair,s,t,realized,hc,signLaw P Q b _ hc,lines⟩

theorem ordinary (T : Tensor P) (A : Ordinary E C) (i j : C × C)
    (hi : Labels A P i) (hj : Labels A Q j) (x : K) (hx : x ≠ 0)
    (h : m.B Q.c = m.B P.c * x^2) : Same i j :=
  (separation T A i j hi hj 1 x one_ne_zero hx (by simpa using h)).1

theorem projective : Target.{u,v,w} := ⟨converse, separation⟩

end R09
