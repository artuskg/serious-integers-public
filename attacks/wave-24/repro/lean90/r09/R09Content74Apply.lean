import R09Content74

namespace R09Content74

theorem same_sum (d : Model) (p q : Slot) (u m : ℤ)
    (h : Legal d p q) (hg : d.g ∣ 3) (hm : m^2 ∣ scaledZ u (plus d p q)) :
    Saving d p q u m :=
  consumer content d p q u m h hg hm

theorem primitive_trace {d : Model} (hd : Basis d) (hc : d.b.gcd d.g = 1) : d.g ∣ 3 := by
  apply (Int.isCoprime_iff_gcd_eq_one.mpr hc).symm.dvd_of_dvd_mul_right
  rw [hd.2.2.2.2.2.2.2.1,neg_mul]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem orient {d : Model} {p : Slot} (hd : Basis d) (hp : Lift d p)
    (w : ℚ) (hw : w^2 = x d p^3 + d.A*x d p + d.B) :
    ∃ z : Slot, z.L = p.L ∧ z.v = p.v ∧ z.σ = p.σ ∧ z.n = p.n ∧
      Lift d z ∧ x d z = x d p ∧ y d z = w := by
  have hsq : y d p ^ 2 = w^2 := by
    rw [on_curve hd hp,hw]
    unfold a₂ a₄ a₆
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · exact ⟨p,rfl,rfl,rfl,rfl,hp,rfl,h⟩
  · refine ⟨{p with r := -p.r},rfl,rfl,rfl,rfl,?_,rfl,?_⟩
    · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1.trans (neg_sq _).symm,hp.2.2.2.2⟩
    · change (scale d : ℚ) * d.j * p.n * ((-p.r : ℤ) : ℚ) / (p.L : ℚ)^2 = w
      unfold y at h
      push_cast
      rw [mul_neg,neg_div,h,neg_neg]

/-- A single orientation realizes the supplied ordinates and both chords.
    All later scale and saving parameters use this same pair. -/
theorem indexed (d : Model) (p q : Slot)
    (hk : Squarefree d.k) (hs : Squarefree d.s) (hg : 0 < d.g)
    (hc : 0 < d.c) (hj : 0 < d.j) (he : d.ε^2 = 1)
    (hmul : d.k*d.g = d.s*d.c^2) (ht : 3*d.b = -d.g*d.T)
    (hi : TraceIdentities d) (hp : Lift d p) (hq : Lift d q) (hn : Δ p q ≠ 0)
    (w z : ℚ) (hw : w^2 = x d p^3 + d.A*x d p + d.B)
    (hz : z^2 = x d q^3 + d.A*x d q + d.B) :
    ∃ P Q : Slot,
      P.L = p.L ∧ P.v = p.v ∧ P.σ = p.σ ∧ P.n = p.n ∧
      Q.L = q.L ∧ Q.v = q.v ∧ Q.σ = q.σ ∧ Q.n = q.n ∧
      Δ P Q = Δ p q ∧ Legal d P Q ∧ cross d P Q ≠ 0 ∧
      x d P = x d p ∧ x d Q = x d q ∧ y d P = w ∧ y d Q = z ∧
      plus d P Q = ((w-z)/(x d p-x d q))^2-x d p-x d q ∧
      minus d P Q = ((w+z)/(x d p-x d q))^2-x d p-x d q ∧
      Bounds d P Q ∧
      ∀ u m : ℤ, (d.g ∣ 3 ∨ d.b.gcd d.g = 1) →
        m^2 ∣ scaledZ u (plus d P Q) → Saving d P Q u m := by
  have hd : Basis d := ⟨hk,hs,hg,hc,hj,he,hmul,ht,coefficients hi⟩
  obtain ⟨P,l,v,t,n,hP,xP,yP⟩ := orient hd hp w hw
  obtain ⟨Q,L,V,T,N,hQ,xQ,yQ⟩ := orient hd hq z hz
  have e : Δ P Q = Δ p q := by unfold Δ; rw [l,v,L,V]
  have h : Legal d P Q := ⟨hd,hP,hQ,by rwa [e]⟩
  refine ⟨P,Q,l,v,t,n,L,V,T,N,e,h,(determinant h).2.2,xP,xQ,yP,yQ,?_,?_,
    content d P Q h,?_⟩
  · unfold plus
    rw [xP,xQ,yP,yQ]
  · unfold minus
    rw [xP,xQ,yP,yQ]
  · intro u m prim
    exact same_sum d P Q u m h (prim.elim id (primitive_trace hd))

end R09Content74
