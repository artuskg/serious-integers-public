import R09Chord74Freeze

namespace R09Chord74

/-- Explicit Bézout certificate for the three coefficients of a product of
two primitive linear forms. No separation of the roots is needed. -/
theorem primitiveProduct (n d m e : ℤ) (hn : IsCoprime n d) (hm : IsCoprime m e) :
    ∃ a b c : ℤ, a*(d*e) + b*(n*e+m*d) + c*(n*m) = 1 := by
  obtain ⟨u,v,hu⟩ := hn
  obtain ⟨w,z,hw⟩ := hm
  refine ⟨2*u*v*z*n - v^2*w*n + v^2*z*d, u^2*z*n + v^2*w*d,
    u^2*w*n - u^2*z*d + 2*u*v*w*d, ?_⟩
  calc
    _ = (u*n+v*d)^2 * (w*m+z*e) := by ring
    _ = 1 := by rw [hu, hw]; norm_num

theorem reducedPair (r : ℚ) : IsCoprime r.num (Z r) := by
  rw [Int.isCoprime_iff_nat_coprime]
  simpa [Z] using r.reduced

theorem vietaBound : Vieta := by
  intro W S T r s _ hs ht
  have hS : W*(r.num*Z s+s.num*Z r) = S*(Z r*Z s) := by
    apply Int.cast_injective (α := ℚ)
    unfold Z
    push_cast
    rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num, ← hs]
    ring
  have hT : W*(r.num*s.num) = T*(Z r*Z s) := by
    apply Int.cast_injective (α := ℚ)
    unfold Z
    push_cast
    rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num, ← ht]
    ring
  obtain ⟨a,b,c,h⟩ := primitiveProduct _ _ _ _ (reducedPair r) (reducedPair s)
  refine ⟨a*W + b*S + c*T, ?_⟩
  linear_combination b*hS + c*hT - W*h

/-- Removing a common coefficient divisor is legitimate even when it
shares primes with both input denominators. -/
theorem removeContent (C W S T : ℤ) (r s : ℚ) (hc : C ≠ 0) (hw : W ≠ 0)
    (hs : ((C*W:ℤ):ℚ)*(r+s) = ((C*S:ℤ):ℚ))
    (ht : ((C*W:ℤ):ℚ)*(r*s) = ((C*T:ℤ):ℚ)) : Z r * Z s ∣ W := by
  have h : (C:ℚ) ≠ 0 := by exact_mod_cast hc
  simp only [Int.cast_mul, mul_assoc] at hs ht
  exact vietaBound W S T r s hw (mul_left_cancel₀ h hs) (mul_left_cancel₀ h ht)

/-- The two affine identities, before clearing the integral input coordinates. -/
theorem affine (A B : ℤ) (x u y v : ℚ) (hx : On A B x u) (hy : On A B y v)
    (h : x ≠ y) :
    (x-y)^2 * (chord x u y v + chord x u y (-v)) =
      2*(x+y)*(x*y+A) + 4*B ∧
    (x-y)^2 * (chord x u y v * chord x u y (-v)) =
      (x*y-A)^2 - 4*B*(x+y) := by
  unfold On at hx hy
  have hd := sub_ne_zero.mpr h
  constructor
  · calc
      _ = 2*(u^2+v^2) - 2*(x+y)*(x-y)^2 := by unfold chord; field_simp; ring
      _ = _ := by rw [hx, hy]; ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    calc
      _ = (u^2+v^2-(x+y)*(x-y)^2)^2 - 4*u^2*v^2 := by
        unfold chord
        field_simp
        ring
      _ = _ := by rw [hx, hy]; ring

theorem cross (x y : ℚ) (X D Y E : ℤ) (d : D ≠ 0) (e : E ≠ 0)
    (hx : x = (X:ℚ)/D) (hy : y = (Y:ℚ)/E) :
    (det X D Y E : ℚ) = (x-y)*(D:ℚ)*E := by
  rw [hx,hy]
  unfold det
  push_cast
  field_simp

theorem chordBound : Chords := by
  intro A B x u y v X D Y E _ hx hy h d e hX hY r s W
  have hD : (D:ℚ) ≠ 0 := by exact_mod_cast d
  have hE : (E:ℚ) ≠ 0 := by exact_mod_cast e
  have hw : (W:ℚ) = (x-y)^2 * ((D:ℚ)^2*E^2) := by
    unfold W
    rw [Int.cast_pow, cross x y X D Y E d e hX hY]
    ring
  have nw : W ≠ 0 := by
    have hh : (W:ℚ) ≠ 0 := hw.symm ▸ mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h))
      (mul_ne_zero (pow_ne_zero 2 hD) (pow_ne_zero 2 hE))
    exact_mod_cast hh
  obtain ⟨hs,ht⟩ := affine A B x u y v hx hy h
  have S : (W:ℚ)*(r+s) = sumCoeff A B X D Y E := by
    unfold r s
    rw [hw, mul_right_comm, hs, hX, hY]
    unfold sumCoeff
    push_cast
    field_simp
  have T : (W:ℚ)*(r*s) = prodCoeff A B X D Y E := by
    unfold r s
    rw [hw, mul_right_comm, ht, hX, hY]
    unfold prodCoeff
    push_cast
    field_simp
  refine ⟨nw, S, T, ?_, ?_, vietaBound W _ _ r s nw S T⟩
  · unfold Z; exact_mod_cast r.den_pos
  · unfold Z; exact_mod_cast s.den_pos

/-- Squarefree cancellation is over ℤ. This includes the primes 2 and 3
and does not use coprimality with the index or with the other level. -/
theorem extract (A B k ε σ h l : ℤ) (x u : ℚ) (hk : k ≠ 0) (sf : Squarefree k)
    (he : Sign ε) (hx : Lift A B k ε σ h l x u) :
    ∃ m : ℤ, 0 < m ∧ l = -ε*σ*k*m^2 ∧ x = ((-ε*σ*h:ℤ):ℚ)/(m:ℚ)^2 := by
  obtain ⟨hs, ⟨w,hw,eq⟩, abscissa, _⟩ := hx
  have ha : (-ε*σ)^2 = 1 := by rw [mul_pow, neg_sq, show ε^2 = 1 from he, show σ^2 = 1 from hs, one_mul]
  have div : k ∣ w := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ⟨-ε*σ*l, by rw [← eq]; ring⟩
  obtain ⟨t, rfl⟩ := div
  have ht : t ≠ 0 := right_ne_zero_of_mul hw
  have nl : l ≠ 0 := by
    intro hl
    rw [hl, mul_zero] at eq
    exact pow_ne_zero 2 hw eq.symm
  have level : l = -ε*σ*k*|t|^2 := by
    apply mul_left_cancel₀ hk
    calc
      k*l = (-ε*σ)^2*(k*l) := by rw [ha,one_mul]
      _ = (-ε*σ)*(-ε*σ*k*l) := by ring
      _ = k*(-ε*σ*k*|t|^2) := by rw [eq,sq_abs]; ring
  refine ⟨|t|, abs_pos.mpr ht, level, ?_⟩
  rw [abscissa]
  apply (div_eq_div_iff (by exact_mod_cast nl) (by positivity)).mpr
  have e : k*h*|t|^2 = -ε*σ*h*l := by
    rw [level]
    calc
      _ = (-ε*σ)^2*(k*h*|t|^2) := by rw [ha,one_mul]
      _ = _ := by ring
  exact_mod_cast e

theorem signedBound : Reduction := by
  intro A B k ε σ ρ i Δ h l g n x u y v data
  obtain ⟨sm, hk, sf, he, hi, hΔ, orient, hx, hy⟩ := data
  obtain ⟨m, hm, hl, hX⟩ := extract _ _ _ _ _ _ _ _ _ hk sf he hx
  obtain ⟨t, ht, hn, hY⟩ := extract _ _ _ _ _ _ _ _ _ hk sf he hy
  let C := det (-ε*σ*h) (m^2) (-ε*ρ*g) (t^2)
  have rel : k*C = σ*ρ*det h l g n := by
    unfold C det
    rw [hl, hn]
    have ss : σ^2 = 1 := hx.1
    have rs : ρ^2 = 1 := hy.1
    linear_combination ε*σ*h*k*t^2*rs - ε*ρ*g*k*m^2*ss
  have sq : k^2*C^2 = (i*Δ)^2 := by
    rw [← mul_pow, rel, mul_pow, mul_pow, show σ^2=1 from hx.1, show ρ^2=1 from hy.1,
        one_mul, one_mul]
    rcases orient with o | o
    · rw [o]
    · rw [o,neg_sq]
  have kd : k ∣ i*Δ := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ⟨k*C^2, by rw [← sq]; ring⟩
  have neC : C ≠ 0 := by
    intro h0
    apply pow_ne_zero 2 (mul_ne_zero hi.ne' hΔ)
    rw [← sq, h0]; ring
  have quot : C^2 = (i*Δ/k)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk)
    rw [sq, ← mul_pow, mul_comm k, Int.ediv_mul_cancel kd]
  have dx : m^2 ≠ 0 := pow_ne_zero 2 hm.ne'
  have dy : t^2 ≠ 0 := pow_ne_zero 2 ht.ne'
  have ex : x = ((-ε*σ*h:ℤ):ℚ)/((m^2:ℤ):ℚ) := by rw [Int.cast_pow,hX]
  have ey : y = ((-ε*ρ*g:ℤ):ℚ)/((t^2:ℤ):ℚ) := by rw [Int.cast_pow,hY]
  have sep : x ≠ y := by
    intro hxy
    have hh : (C:ℚ) ≠ 0 := by exact_mod_cast neC
    apply hh
    unfold C
    rw [cross x y _ _ _ _ dx dy ex ey, hxy, sub_self, zero_mul, zero_mul]
  refine ⟨⟨m, t, hm, ht, hl, hn, hX, hY, rel⟩, sep, kd, ?_⟩
  rw [← quot]
  exact (chordBound A B x u y v _ _ _ _ sm hx.2.2.2 hy.2.2.2 sep dx dy ex ey).2.2.2.2.2

theorem quotientBound : Primitive := by
  rintro k l n Δ ⟨L, hL⟩ ⟨N, hN⟩ ⟨a,b,p,q,r,s,⟨u,v,h⟩,hl,hn,rfl⟩
  refine ⟨u*(L*s-N*q) + v*(N*p-L*r), ?_⟩
  unfold det
  linear_combination (u*s-v*r)*(hL-hl) + (v*p-u*q)*(hN-hn) - (p*s-r*q)*h

theorem denScale (c : ℤ) (r : ℚ) :
    ((c:ℚ)^2*r).den * Nat.gcd r.den (c^2).natAbs = r.den := by
  rw [← Int.cast_pow, Rat.den_mul, Rat.den_intCast, Rat.num_intCast, one_mul,
    Int.natAbs_mul, r.reduced.gcd_mul_right_cancel, Nat.gcd_comm (c^2).natAbs]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem scaleChord (x u y v c : ℚ) (hc : c ≠ 0) (h : x ≠ y) :
    chord (c^2*x) (c^3*u) (c^2*y) (c^3*v) = c^2*chord x u y v := by
  unfold chord
  rw [← mul_sub, ← mul_sub]
  have hd := sub_ne_zero.mpr h
  field_simp

theorem scalePoint (A B c : ℤ) (x u : ℚ) (h : On A B x u) :
    On (c^4*A) (c^6*B) ((c:ℚ)^2*x) ((c:ℚ)^3*u) := by
  unfold On at *
  push_cast
  rw [mul_pow, h]
  ring

theorem scaleBound : Scaling := by
  intro A B x u y v sm hx hy sep c hc
  have nc : (c:ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have plus := scaleChord x u y v c nc sep
  have minus := scaleChord x u y (-v) c nc sep
  rw [mul_neg] at minus
  have denDiv (r : ℚ) : Z ((c:ℚ)^2*r) ∣ Z r := by
    refine ⟨(Nat.gcd r.den (c^2).natAbs : ℤ), ?_⟩
    unfold Z
    exact_mod_cast (denScale c r).symm
  refine ⟨?_, scalePoint A B c x u hx, scalePoint A B c y v hy, ?_, plus, minus,
    ?_, ?_, ?_⟩
  · unfold Smooth at *
    rw [show 4*(c^4*A)^3 + 27*(c^6*B)^2 = c^12*(4*A^3+27*B^2) by ring]
    exact mul_ne_zero (pow_ne_zero 12 hc.ne') sm
  · exact fun h => sep (mul_left_cancel₀ (pow_ne_zero 2 nc) h)
  · rw [plus]; exact denScale _ _
  · rw [minus]; exact denScale _ _
  · unfold joint
    rw [plus, minus]
    exact mul_dvd_mul (denDiv _) (denDiv _)

theorem proposition23 : Target :=
  ⟨vietaBound, chordBound, signedBound, quotientBound, scaleBound⟩

end R09Chord74
