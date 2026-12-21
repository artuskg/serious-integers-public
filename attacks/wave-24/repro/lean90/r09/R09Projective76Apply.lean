import R09Projective76

noncomputable section
namespace R09
universe u v w z

theorem applied : Application.{u,v,w,z} := consumer projective

variable {E : Type u} {K : Type v} {C : Type w} {I : Type z}
  [Field E] [CharZero E] [Field K] [CharZero K] {m : Mark E K}

def orbit (θ : K) : Set K :=
  { y | ∃ (b : ℚ) (x : K), b ≠ 0 ∧ x ≠ 0 ∧ y = (b : K)*(θ*x^2) }

theorem disjointOrbits (A : Ordinary E C) (F : I → Base m) (pairs : I → C × C)
    (T : ∀ i, Tensor (F i)) (pts : ∀ i, Labels A (F i) (pairs i))
    (uniq : ∀ i j, Same (pairs i) (pairs j) → i = j) :
    Pairwise (fun i j => Disjoint (orbit (m.B (F i).c)) (orbit (m.B (F j).c))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro y ⟨r,x,hr,hx,hi⟩ ⟨s,z,hs,hz,hj⟩
  apply hij
  apply uniq i j
  apply (applied A F pairs T pts uniq i j r s 1 (x/z) hr hs (Or.inl rfl)
    (div_ne_zero hx hz) _).1
  simp only [Rat.smul_def, Rat.cast_one, one_mul]
  apply mul_right_cancel₀ (pow_ne_zero 2 hz)
  calc
    _ = y := by rw [hj]; ring
    _ = _ := by rw [hi]; field_simp

theorem injectiveOrbits (A : Ordinary E C) (F : I → Base m) (pairs : I → C × C)
    (T : ∀ i, Tensor (F i)) (pts : ∀ i, Labels A (F i) (pairs i))
    (uniq : ∀ i j, Same (pairs i) (pairs j) → i = j) :
    Function.Injective (fun i => orbit (m.B (F i).c)) := by
  intro i j eq
  change orbit (m.B (F i).c) = orbit (m.B (F j).c) at eq
  by_contra ne
  have mem : m.B (F i).c ∈ orbit (m.B (F i).c) :=
    ⟨1,1,one_ne_zero,one_ne_zero,by simp⟩
  exact Set.disjoint_left.mp (disjointOrbits A F pairs T pts uniq ne) mem (eq ▸ mem)

theorem assembled : Target.{u,v,w} ∧ Application.{u,v,w,z} := ⟨projective, applied⟩

end R09
