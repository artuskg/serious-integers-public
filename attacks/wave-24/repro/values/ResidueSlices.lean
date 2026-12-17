import DiscriminantsAndLevelCounts
import PolynomialValues

/- Integer polynomials in x over ℤ[y]. Each slice index denotes (y, centre in x). -/
noncomputable section
namespace GoodResidue
open Polynomial Filter LevelCount PolynomialValues.Arithmetic.Deduction.BinaryValues

abbrev Form := Polynomial (Polynomial ℤ)

def atXY (G : Form) (x y : ℤ) : ℤ := (G.map (evalRingHom y)).eval x

def spec (p : ℕ) (y : ZMod p) : ℤ[X] →+* ZMod p :=
  (evalRingHom y).comp (mapRingHom (Int.castRingHom (ZMod p)))

def cut (G : Form) (p : ℕ) (y c : ZMod p) : Polynomial (ZMod p) :=
  G.map (spec p y) - C c

def deleted (G : Form) (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (G.leadingCoeff.map (Int.castRingHom (ZMod p))).roots.toFinset.image
    (fun y => (spec p y (G.coeff 0)).val)

theorem survives {G : Form} (hd : 0 < G.natDegree) {p : ℕ} [Fact p.Prime]
    (hp : G.leadingCoeff.leadingCoeff.natAbs < p) :
    G.leadingCoeff.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  have hne : G.leadingCoeff.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd))
  have hm : G.leadingCoeff.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro e
    have he := congrArg (fun q : Polynomial (ZMod p) => q.coeff G.leadingCoeff.natDegree) e
    simp only [coeff_map, coeff_natDegree, Int.coe_castRingHom, coeff_zero] at he
    have h := Int.natAbs_le_of_dvd_ne_zero
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he) hne
    rw [Int.natAbs_natCast] at h
    exact hp.not_ge h
  exact hm

theorem deleted_card {G : Form} {p : ℕ} [Fact p.Prime] :
    (deleted G p).card ≤ G.leadingCoeff.natDegree := by
  unfold deleted
  exact Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))

theorem cut_ne {G : Form} (hd : 0 < G.natDegree) {p : ℕ} [Fact p.Prime]
    (hp : G.leadingCoeff.leadingCoeff.natAbs < p)
    (y : ZMod p) {c : ZMod p} (hc : c.val ∉ deleted G p) : cut G p y c ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have top := congrArg (fun q : Polynomial (ZMod p) => q.coeff G.natDegree) he
  have bot := congrArg (fun q : Polynomial (ZMod p) => q.coeff 0) he
  simp only [coeff_map, coeff_natDegree, coeff_C_of_ne_zero hd.ne'] at top
  simp only [coeff_map, coeff_C_zero] at bot
  have hm := survives hd hp
  exact hc (Finset.mem_image.mpr ⟨y, Multiset.mem_toFinset.mpr
    ((mem_roots hm).mpr top), congrArg ZMod.val bot⟩)

theorem cut_roots {G : Form} (hd : 0 < G.natDegree) {p : ℕ} [Fact p.Prime]
    (hp : G.leadingCoeff.leadingCoeff.natAbs < p)
    (y : ZMod p) {c : ZMod p} (hc : c.val ∉ deleted G p) :
    (cut G p y c).roots.toFinset.card ≤ G.natDegree ∧
      ∀ x : ZMod p, (G.map (spec p y)).eval x = c →
        x ∈ (cut G p y c).roots.toFinset := by
  refine ⟨?_, fun x hx => Multiset.mem_toFinset.mpr ((mem_roots (cut_ne hd hp y hc)).mpr ?_)⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le natDegree_map_le (by simp))))
  · simp [IsRoot, cut, hx]

theorem spec_eval (p : ℕ) (x y : ℤ) (G : Form) :
    (G.map (spec p y)).eval (x : ZMod p) = (atXY G x y : ZMod p) := by
  have he : spec p (y : ZMod p) = (Int.castRingHom (ZMod p)).comp (evalRingHom y) := by
    apply RingHom.ext
    intro q
    exact eval_map_apply (p := q) (Int.castRingHom (ZMod p)) y
  rw [he, ← Polynomial.map_map]
  exact eval_map_apply (Int.castRingHom (ZMod p)) x

theorem residue_val (D p : ℕ) [Fact p.Prime] (r : ℚ) :
    residue D p r = (scaled D r : ZMod p).val := by
  unfold residue
  rw [← ZMod.val_intCast, Int.toNat_natCast]

theorem signed_scale {D : ℕ} {r : ℚ} {a : ℤ} (h : (D:ℚ) * r = a) : scaled D r = a :=
  Int.cast_injective (α := ℚ) ((clearDen ⟨a,h⟩).trans h)

/-- Any finite collection of intervals. The same y can occur many times.
    A representation is needed only for the particular levels being counted. -/
theorem slice_bound {G : Form} (hd : 0 < G.natDegree) {D p H : ℕ} [Fact p.Prime]
    (hD : 0 < D) (hp : G.leadingCoeff.leadingCoeff.natAbs < p)
    (S : Finset (ℤ × ℤ)) (T : Finset ℚ) {c : ZMod p} (hc : c.val ∉ deleted G p)
    (ht : ∀ r ∈ T, residue D p r = c.val ∧ ∃ s ∈ S, ∃ x : ℤ,
      |x - s.2| ≤ (H:ℤ) ∧ (D:ℚ) * r = atXY G x s.1) :
    T.card ≤ G.natDegree * (2*H/p + 1) * S.card := by
  classical
  have ex (r : ℚ) : ∃ s : ℤ × ℤ, ∃ x : ℤ, r ∈ T →
      s ∈ S ∧ |x - s.2| ≤ (H:ℤ) ∧ (D:ℚ) * r = atXY G x s.1 := by
    by_cases h : r ∈ T
    · obtain ⟨s,hs,x,hx⟩ := (ht r h).2
      exact ⟨s,x,fun _ => ⟨hs,hx⟩⟩
    exact ⟨0,0,fun hr => (h hr).elim⟩
  choose s x hs using ex
  refine Finset.card_le_mul_card_image_of_maps_to (f := s)
    (fun r hr => (hs r hr).1) _ ?_
  intro u _
  let F := T.filter fun r => s r = u
  let shift (r : ℚ) : ℚ := ((x r - u.2 : ℤ) : ℚ)
  have dataF (r : ℚ) (hr : r ∈ F) :
      |x r - u.2| ≤ (H:ℤ) ∧ (D:ℚ) * r = atXY G (x r) u.1 := by
    obtain ⟨hr',he⟩ := Finset.mem_filter.mp hr
    rw [← he]
    exact (hs r hr').2
  have hi : (F.image shift).card = F.card := by
    apply Finset.card_image_of_injOn
    intro r hr t hτ e
    have hx : x r = x t := sub_left_inj.mp (Int.cast_injective (α := ℚ) e)
    apply mul_left_cancel₀ (show (D:ℚ) ≠ 0 by positivity)
    rw [(dataF r hr).2, (dataF t hτ).2, hx]
  let W := (cut G p (u.1:ZMod p) c).roots.toFinset
  let B := W.image fun a => (a - (u.2:ZMod p)).val
  obtain ⟨hw,hmem⟩ := cut_roots hd hp (u.1:ZMod p) hc
  have hb : B.card ≤ G.natDegree := Finset.card_image_le.trans hw
  change F.card ≤ _
  rw [← hi]
  refine (badCard (D := 1) (H := H) (by decide) (Fact.out (p := p.Prime)).pos
    B (F.image shift) ?_).trans (Nat.mul_le_mul_right _ hb)
  intro a ha
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
  have h1 : (↑(1:ℕ) : ℚ) * shift r = (↑(x r - u.2) : ℚ) := by simp [shift]
  refine ⟨⟨_,h1⟩, by rw [signed_scale h1]; exact (dataF r hr).1, ?_⟩
  rw [residue_val, signed_scale h1, Int.cast_sub]
  refine Finset.mem_image.mpr ⟨(x r:ZMod p),hmem _ ?_,rfl⟩
  rw [spec_eval]
  have hc' := (ht r (Finset.mem_filter.mp hr).1).1
  rw [residue_val, signed_scale (dataF r hr).2] at hc'
  exact ZMod.val_injective _ hc'

end GoodResidue
