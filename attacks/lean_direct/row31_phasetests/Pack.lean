import row31_phasetests.Frame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

noncomputable section
namespace Row31.Phase.Encode
open Polynomial
open Row31.Hermite
open SkolemPositivity.Arithmetic.Roth.Subspace
open SkolemPositivity.Arithmetic.Roth.Positivity
open scoped ComplexConjugate

variable {s k off : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}
    {v u : ℕ → ℝ} {p : Pattern}

/-- Fill pairs below a binder, shifting the outer valuation intact. -/
def pairs (n : ℕ) (z : ℕ → ℂ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < 2*n then if i % 2 = 0 then (z (i/2)).re else (z (i/2)).im else v (i-2*n)

lemma pairs_tail (n : ℕ) (z : ℕ → ℂ) (v : ℕ → ℝ) (i : ℕ) :
    pairs n z v (2*n+i) = v i := by
  simp [pairs]

lemma pairs_pair (z : ℕ → ℂ) (v : ℕ → ℝ) {i n : ℕ} (hi : i < n) :
    decode (pairs n z v) (pair (2*i)) = z i := by
  apply Complex.ext <;> simp [decode,pair,Term.val,pairs,show 2*i < 2*n by omega,
    show 2*i+1 < 2*n by omega,show (2*i+1)/2 = i by omega]

lemma fill_w (w' : Fin s → ℂ) (v : ℕ → ℝ) :
    ∃ u : ℕ → ℝ, (∀ i, u (2*s+i) = v i) ∧ ∀ i : Fin s, decode u (w i) = w' i := by
  let z (i : ℕ) := if h : i < s then w' ⟨i,h⟩ else 0
  exact ⟨pairs s z v,pairs_tail s z v,fun i => (pairs_pair z v i.isLt).trans (by simp [z,i.isLt])⟩

def dataPairs (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (k : ℕ) (l : ℕ) : ℂ :=
  if h : l / (k+1) < s then
    let i := (⟨l / (k+1),h⟩ : Fin s)
    let m := l % (k+1)
    if m = 0 then β i else (Q i).coeff (m-1)
  else 0

lemma dataPairs_get (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (k : ℕ) (i : Fin s) (m : ℕ)
    (hm : m < k+1) :
    decode (pairs ((k+1)*s) (dataPairs β Q k) (fun _ => 0)) (pair (2*(k+1)*i+2*m)) =
      if m = 0 then β i else (Q i).coeff (m-1) := by
  have hl : (k+1)*i + m < (k+1)*s := calc
    _ < (k+1)*i + (k+1) := Nat.add_lt_add_left hm _
    _ = (k+1)*(i.val+1) := (Nat.mul_succ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ i.isLt
  rw [mul_assoc,← mul_add,pairs_pair _ _ hl]
  simp [dataPairs,Nat.mul_add_div (Nat.succ_pos k),Nat.div_eq_of_lt hm,
    Nat.mod_eq_of_lt hm,i.isLt]

def putData (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (k : ℕ) (ν : ℂ) :=
  let z := fun i : ℕ => if i = 0 then (⟨dominantModulus β,(dominantModulus β)⁻¹⟩ : ℂ) else ν
  pairs 2 z (pairs ((k+1)*s) (dataPairs β Q k) (fun _ => 0))

lemma putData_tail (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (k : ℕ) (ν : ℂ) (l : ℕ) :
    putData β Q k ν (4+l) = pairs ((k+1)*s) (dataPairs β Q k) (fun _ => 0) l :=
  by unfold putData; rw [show (4 : ℕ) = 2*2 from rfl,pairs_tail]

theorem pack (hs : Sample d β Q) (ν : ℂ) :
    ∃ v : ℕ → ℝ, (∀ i, v (width d.1.1.length (profile β Q) + i) = 0) ∧
      Frame v d (profile β Q) β Q ∧ decode v (pair 2) = ν := by
  let k := d.1.1.length
  refine ⟨putData β Q k ν,?_,⟨⟨List.length_ofFn,?_,?_⟩,hs,rfl,?_,?_⟩,?_⟩
  · intro i
    rw [width,show (profile β Q).length = s from List.length_ofFn,Nat.add_assoc,
      putData_tail,Nat.mul_assoc,pairs_tail]
  · intro i
    rw [base,Nat.zero_add,shift_pair (putData_tail β Q k ν)]
    simpa using dataPairs_get β Q k i 0 (Nat.succ_pos k)
  · intro i j
    rw [coeff,profile_deg]
    split
    next hj =>
      have hle : (Q i).natDegree + 1 ≤ k :=
        (Finset.single_le_sum (f := fun a => (Q a).natDegree+1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans hs.2.2.2.2.1
      rw [Nat.zero_add,Nat.add_assoc,shift_pair (putData_tail β Q k ν)]
      simpa using dataPairs_get β Q k i (j+1) (by omega)
    next hj => simp [real_val,Term.val,coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)]
  · rfl
  · rfl
  · rfl

end Row31.Phase.Encode
end
