import R09Span84Freeze

noncomputable section
namespace R09Span84
open R09 Finset
open scoped Classical

/- The sign is fixed by putting the two cross factors in rows zero and one. -/
theorem detCast (t : I → Z) :
    Δ (fun i => liftZ (t i)) = (dot (cross (t 0) (t 1)) (t 2) : ℝ) := by
  simp [Δ,Matrix.det_fin_three,liftZ,dot,Fin.sum_univ_three,cross]
  ring

theorem detZero (t : I → Z) :
    Δ (fun i => liftZ (t i)) = 0 ↔ dot (cross (t 0) (t 1)) (t 2) = 0 := by
  rw [detCast,Int.cast_eq_zero]

theorem tripleZero {S : Finset Z} (h : ¬ Full S)
    {p q r : Z} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) : dot (cross p q) r = 0 := by
  apply (detZero ![p,q,r]).mp
  by_contra e
  exact h ⟨![p,q,r],by intro i; fin_cases i; exact hp; exact hq; exact hr,e⟩

/- Integral cofactor expansion. This direction also works for nonprimitive normals. -/
theorem expand (p q r a : Z) (i : I) :
    dot (cross p q) r * a i =
      dot a p * cross q r i + dot a q * cross r p i + dot a r * cross p q i := by
  fin_cases i <;> simp [dot,Fin.sum_univ_three,cross] <;> ring

theorem deficient {S : Finset Z} {a : Z} (ha : a ≠ 0)
    (h : ∀ z ∈ S, dot a z = 0) : ¬ Full S := by
  rintro ⟨t,ht,hd⟩
  have nz : dot (cross (t 0) (t 1)) (t 2) ≠ 0 := fun e => hd ((detZero t).mpr e)
  apply ha
  funext i
  apply (mul_eq_zero.mp _).resolve_left nz
  rw [expand,h _ (ht 0),h _ (ht 1),h _ (ht 2)]
  ring

theorem crossSwap (p q r : Z) : dot (cross p q) r = -dot (cross p r) q := by
  simp [dot,Fin.sum_univ_three,cross]
  ring

theorem axis (p : Z) (h : p ≠ 0) : ∃ j, cross p (u j) ≠ 0 := by
  by_contra! e
  have h0 := congrFun (e 1) 2
  have h1 := congrFun (e 2) 0
  have h2 := congrFun (e 0) 1
  norm_num [cross,u,Pi.single_apply] at h0 h1 h2
  apply h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem crossShort {p q : Z} {H : ℕ} (hp : ∀ i, |p i| ≤ (H : ℤ))
    (hq : ∀ i, |q i| ≤ (H : ℤ)) : Short H (cross p q) := by
  have minor (i j : I) : |p i * q j - p j * q i| ≤ ((max 1 (2 * H^2) : ℕ) : ℤ) := by
    refine le_trans ?_ (Int.ofNat_le.mpr (le_max_right 1 (2 * H^2)))
    push_cast
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul,abs_mul]
    have mul (k l : I) := mul_le_mul (hp k) (hq l) (abs_nonneg _) (Int.natCast_nonneg H)
    nlinarith only [mul i j,mul j i]
  intro i
  fin_cases i
  · exact minor 1 2
  · exact minor 2 0
  · exact minor 0 1

theorem raw (S : Finset Z) (H : ℕ) (hb : InBox S H) (h : ¬ Full S) :
    ∃ n, n ≠ 0 ∧ (∀ z ∈ S, dot n z = 0) ∧ Short H n := by
  by_cases pair : ∃ p ∈ S, ∃ q ∈ S, cross p q ≠ 0
  · obtain ⟨p,hp,q,hq,e⟩ := pair
    exact ⟨_,e,fun _ hz => tripleZero h hp hq hz,crossShort (hb p hp) (hb q hq)⟩
  push Not at pair
  by_cases pt : ∃ p ∈ S, p ≠ 0
  · obtain ⟨p,hp,ne⟩ := pt
    obtain ⟨j,hj⟩ := axis p ne
    have one : (1:ℤ) ≤ H := by
      by_contra lt
      apply ne
      funext i
      have b := hb p hp i
      exact abs_nonpos_iff.mp (by omega : |p i| ≤ 0)
    have unit : ∀ i, |u j i| ≤ (H:ℤ) := by
      intro i
      simp only [u,Pi.single_apply]
      split <;> norm_num
      omega
    refine ⟨_,hj,?_,crossShort (hb p hp) unit⟩
    intro z hz
    rw [crossSwap,pair p hp z hz]
    simp [dot]
  push Not at pt
  refine ⟨w,pw.1,?_,?_⟩
  · intro z hz
    simp [pt z hz,dot]
  · intro i
    exact (smallW i).trans (Int.ofNat_le.mpr (by simp))

theorem contentIff (n : Z) (d : ℤ) :
    d ∣ (content n : ℤ) ↔ ∀ i, d ∣ n i := by
  rw [content,Int.dvd_coe_gcd_iff,Int.dvd_coe_gcd_iff]
  constructor
  · rintro ⟨a,b,c⟩ i
    fin_cases i
    · exact a
    · exact b
    · exact c
  · exact fun h => ⟨h 0,h 1,h 2⟩

/- The displayed factorization by the positive content characterizes the
   quotient even at zero coordinates. No division or rounding in the reals. -/
theorem reduce (n : Z) (hn : n ≠ 0) :
    0 < content n ∧ ∃ a : Z, (∀ i, n i = (content n : ℤ) * a i) ∧ primitive a ∧
      (∀ z, dot n z = 0 ↔ dot a z = 0) ∧ (∀ i, |a i| ≤ |n i|) := by
  let g := (content n : ℤ)
  have dvd : ∀ i, g ∣ n i := (contentIff n g).mp dvd_rfl
  have pos : 0 < g := by
    have ng : g ≠ 0 := by
      intro e
      apply hn
      funext i
      exact zero_dvd_iff.mp (e ▸ dvd i : (0:ℤ) ∣ n i)
    have : 0 ≤ g := Int.natCast_nonneg _
    omega
  choose a ha using dvd
  refine ⟨by unfold g at pos; exact_mod_cast pos,a,ha,⟨?_,?_⟩,?_,?_⟩
  · intro e
    apply hn
    funext i
    simp [ha i,e]
  · intro d hd
    have common : g * d ∣ g :=
      (contentIff n _).mpr fun i => by rw [ha i]; exact mul_dvd_mul_left g (hd i)
    obtain ⟨k,hk⟩ := common
    apply isUnit_of_dvd_one
    exact ⟨k,mul_left_cancel₀ pos.ne' (by rw [mul_one,← mul_assoc]; exact hk)⟩
  · intro z
    have eq : dot n z = g * dot a z := by
      simp only [dot,ha,Finset.mul_sum,mul_assoc]
    rw [eq,mul_eq_zero,or_iff_right pos.ne']
  · intro i
    rw [ha i,abs_mul,abs_of_pos pos]
    exact le_mul_of_one_le_left (abs_nonneg _) (by omega : 1 ≤ g)

theorem bounded (S : Finset Z) (H : ℕ) (hb : InBox S H) :
    ¬ Full S ↔ ∃ a, Normal S a ∧ Short H a := by
  constructor
  · intro h
    obtain ⟨n,hn,hz,hb'⟩ := raw S H hb h
    obtain ⟨_,a,_,pa,eq,sz⟩ := reduce n hn
    exact ⟨a,⟨pa,fun z hmem => (eq z).mp (hz z hmem)⟩,fun i => (sz i).trans (hb' i)⟩
  · rintro ⟨_,h,_⟩
    exact deficient h.1.1 h.2

theorem characterization (S : Finset Z) : ¬ Full S ↔ ∃ a, Normal S a := by
  constructor
  · intro h
    let H := S.sup fun z => univ.sup fun i => (z i).natAbs
    have hb : InBox S H := by
      intro z hz i
      have hi : (z i).natAbs ≤ H :=
        (le_sup (f := fun j => (z j).natAbs) (mem_univ i)).trans
          (le_sup (f := fun p : Z => univ.sup fun j => (p j).natAbs) hz)
      simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hi)
    obtain ⟨a,ha,_⟩ := (bounded S H hb).mp h
    exact ⟨a,ha⟩
  · rintro ⟨_,ha⟩
    exact deficient ha.1.1 ha.2

theorem laws (L : Chart) (S : Finset Z) (b : Frame) (N : Finset Z)
    (h : ∀ a ∈ N, primitive a)
    (cov : ∀ z ∈ S, ∃ P ∈ planes L b N, L (liftZ z) ∈ P) : Laws L S b N := by
  refine ⟨fun a ha => ⟨h a ha,planeLaw L S b a⟩,cov,?_⟩
  intro P hP
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hP
  refine ⟨(planeLaw L S b a).2.2.2 (h a ha).1,?_⟩
  intro q _ he
  rw [he]
  exact (planeLaw L S b q).2.1

theorem onePlane {S : Finset Z} {a : Z} (h : Normal S a) (L : Chart) : Single L S a := by
  have law := planeLaw L S stdB a
  have cov (z : Z) (hz : z ∈ S) : L (liftZ z) ∈ plane L stdB a :=
    (law.2.1 z).mpr (h.2 z hz)
  refine ⟨h,laws L S stdB {a} ?_ ?_,by simp [planes],law.2.2.2 h.1.1,?_⟩
  · simpa using h.1
  · intro z hz
    exact ⟨_,mem_image_of_mem _ (mem_singleton_self a),cov z hz⟩
  · unfold realCount
    rw [filter_true_of_mem cov]

theorem deficientPlane (L : Chart) (S : Finset Z) (h : ¬ Full S) : ∃ a, Single L S a := by
  obtain ⟨a,ha⟩ := (characterization S).mp h
  exact ⟨a,onePlane ha L⟩

theorem uniformPlane (S : Finset Z) (H : ℕ) (hb : InBox S H) (h : ¬ Full S) :
    ∃ a, Short H a ∧ ∀ L, Single L S a := by
  obtain ⟨a,ha,hs⟩ := (bounded S H hb).mp h
  exact ⟨a,hs,onePlane ha⟩

end R09Span84
