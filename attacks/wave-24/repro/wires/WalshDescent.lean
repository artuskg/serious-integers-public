import LaurentCoordinates

namespace CWDescent
noncomputable section
open Frozen LaurentPolynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {n A B : ℕ}

abbrev Quad := Bit × Bit × Bit × Bit

def bits : Word 4 ≃ Quad :=
  Equiv.ofBijective (fun x => (x 0, x 1, x 2, x 3))
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      constructor
      · intro x y h
        simp only [Prod.mk.injEq] at h
        funext i
        fin_cases i
        · exact h.1
        · exact h.2.1
        · exact h.2.2.1
        · exact h.2.2.2
      · simp [Word, Quad, Bit]))

def chi (K : Type*) [Field K] (u y : Bit) : LaurentPolynomial K :=
  (-1) ^ (u.val * y.val)

def sign4 (K : Type*) [Field K] (x t : Quad) : LaurentPolynomial K :=
  chi K x.1 t.1 * chi K x.2.1 t.2.1 * chi K x.2.2.1 t.2.2.1 * chi K x.2.2.2 t.2.2.2

theorem phase4 (K : Type*) [Field K] (z : Input 4) :
    phase K z = sign4 K (bits z.1) (bits z.2) := by
  unfold phase
  rw [Fin.sum_univ_four, pow_add, pow_add, pow_add]
  rfl

variable (b : Module.Basis Bit K L)

def walsh (p : LaurentPolynomial L) (y : Bit) :=
  part b 0 p + chi K 1 y * part b 1 p

theorem recover (p : LaurentPolynomial L) (u : Bit) :
    ∑ y, chi K u y * walsh b p y = C (2 : K) * part b u p := by
  rw [show (2:K) = 1 + 1 by norm_num, map_add, map_one]
  fin_cases u <;> norm_num [Fin.sum_univ_two, chi, walsh] <;> ring

def second (p : LaurentPolynomial L) (t : Quad) :=
  if t.1 = 0 then walsh b p t.2.2.1 else 0

def fourth (p : LaurentPolynomial L) (t : Quad) :=
  if t.2.1 = 0 then walsh b p t.2.2.2 else 0

theorem recover_pair (p q : LaurentPolynomial L) (x : Quad) :
    ∑ t, sign4 K x t * second b p t * fourth b q t =
      C (4 : K) * (part b x.2.2.1 p * part b x.2.2.2 q) := by
  calc
    _ = (∑ y, chi K x.2.2.1 y * walsh b p y) *
        (∑ z, chi K x.2.2.2 z * walsh b q z) := by
      rw [Fintype.sum_mul_sum]
      simp only [Quad, Fintype.sum_prod_type, second, fourth, mul_ite, ite_mul,
        zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
      simp [sign4, chi]
      ring
    _ = _ := by
      rw [recover, recover]
      rw [show (4:K) = 2 * 2 by norm_num, map_mul]
      ac_rfl

def first (p : LaurentPolynomial L) (x : Quad) :=
  C (weight b x.1 x.2.1 x.2.2.1 x.2.2.2 / 4) * part b x.1 p

def third (p : LaurentPolynomial L) (x : Quad) := part b x.2.1 p

def cell (s : LaurentPolynomial K) (P Q R S : LaurentPolynomial L) (x t : Quad) :=
  (s * sign4 K x t * first b P x * second b Q t) * (third b R x * fourth b S t)

variable [NeZero (4 : K)]

theorem row (s : LaurentPolynomial K) (P Q R S : LaurentPolynomial L) (x : Quad) :
    ∑ t, cell b s P Q R S x t =
      C (weight b x.1 x.2.1 x.2.2.1 x.2.2.2) *
        (s * part b x.1 P * part b x.2.2.1 Q * (part b x.2.1 R * part b x.2.2.2 S)) := by
  calc
    _ = (s * first b P x * third b R x) *
        ∑ t, sign4 K x t * second b Q t * fourth b S t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      unfold cell
      ac_rfl
    _ = _ := by
      rw [recover_pair]
      have cancel (w : K) : C (w / 4) * C 4 = C w := by
        rw [← map_mul, div_mul_cancel₀ _ (NeZero.ne _)]
      unfold first third
      calc
        _ = C (weight b x.1 x.2.1 x.2.2.1 x.2.2.2 / 4) * C 4 *
            (s * part b x.1 P * part b x.2.2.1 Q * (part b x.2.1 R * part b x.2.2.2 S)) := by
          ac_rfl
        _ = _ := by rw [cancel]

theorem contract (s : LaurentPolynomial K) (P Q R S : LaurentPolynomial L) :
    ∑ w : Input 4, cell b s P Q R S (bits w.1) (bits w.2) =
    project (b.coord 0) (extend K L s * P * Q * (R * S)) := by
  calc
    _ = ∑ z : Quad × Quad, cell b s P Q R S z.1 z.2 :=
      Fintype.sum_equiv (bits.prodCongr bits) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, project_four]
      simp only [row]
      simp only [Quad, Fintype.sum_prod_type]

def down (f : LaurentPolynomial L → Quad → LaurentPolynomial K) (a : Leg L n A) :
    Leg K (n + 4) A :=
  fun i x =>
    let pair := (Fin.appendEquiv n 4).symm x
    f (a i pair.1) (bits pair.2)

omit [NeZero (4 : K)] in
theorem phase_extend (z : Input n) : extend K L (phase K z) = phase L z := by
  simp only [phase, map_pow, map_neg, map_one]

theorem entry_down (a : Leg L n A) (q : Leg L n B) (c : Leg L n A) (d : Leg L n B)
    (i j : Output A B) :
    entry (down (first b) a) (down (second b) q) (down (third b) c) (down (fourth b) d) i j =
      project (b.coord 0) (entry a q c d i j) := by
  let F := fun (z : Input n) (w : Input 4) =>
    cell b (phase K z) (a i.1 z.1) (q i.2 z.2) (c j.1 z.1) (d j.2 z.2) (bits w.1) (bits w.2)
  unfold entry
  calc
    _ = ∑ p : Input n × Input 4, F p.1 p.2 := by
      apply Fintype.sum_equiv (splitIn n 4)
      intro z
      unfold term
      rw [phaseSplit K z, phase4]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, project_sum]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [F, term]
      rw [contract, phase_extend]

theorem block_down (hb : b 0 = 1)
    {a : Leg L n A} {q : Leg L n B} {c : Leg L n A} {d : Leg L n B}
    (h : Block a q c d) :
    Block (down (first b) a) (down (second b) q) (down (third b) c) (down (fourth b) d) := by
  intro i j
  rw [entry_down]
  apply project_leading b hb
  simpa only [apply_ite (algebraMap K L), map_one, map_zero] using h i j

theorem paid (hb : b 0 = 1) : PaidDescent K L := by
  rintro n A B ⟨_, hA, hB, a, q, c, d, h⟩
  exact ⟨by omega, hA, hB, _, _, _, _, block_down b hb h⟩

end
end CWDescent
