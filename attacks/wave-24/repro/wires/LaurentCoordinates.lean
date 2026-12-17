import Frozen

/- Coefficientwise linear projection on the actual Laurent algebra. -/
namespace CWDescent
noncomputable section
open LaurentPolynomial
abbrev Bit := Fin 2
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def project (f : L →ₗ[K] K) : LaurentPolynomial L →ₗ[K] LaurentPolynomial K where
  toFun p := AddMonoidAlgebra.ofCoeff (p.coeff.mapRange f (map_zero f))
  map_add' p q := by
    apply AddMonoidAlgebra.ext
    ext e
    simp
  map_smul' r p := by
    apply AddMonoidAlgebra.ext
    ext e
    simp

theorem coeff_project (f : L →ₗ[K] K) (p : LaurentPolynomial L) (e : ℤ) :
    (project f p).coeff e = f (p.coeff e) := by
  exact Finsupp.mapRange_apply (hf := map_zero f)

theorem project_smul (f : L →ₗ[K] K) (r : K) (p : LaurentPolynomial L) :
    project f (r • p) = r • project f p :=
  map_smul _ _ _

theorem project_sum {ι : Type*} (s : Finset ι) (f : L →ₗ[K] K)
    (p : ι → LaurentPolynomial L) :
    project f (∑ i ∈ s, p i) = ∑ i ∈ s, project f (p i) :=
  map_sum _ _ _

def extend (K L : Type*) [Field K] [Field L] [Algebra K L] :
    LaurentPolynomial K →+* LaurentPolynomial L :=
  AddMonoidAlgebra.mapRingHom ℤ (algebraMap K L)

theorem coeff_extend (p : LaurentPolynomial K) (e : ℤ) :
    (extend K L p).coeff e = algebraMap K L (p.coeff e) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

theorem coeff_const_mul (x : L) (p : LaurentPolynomial L) (e : ℤ) :
    (C x * p).coeff e = x * p.coeff e :=
  AddMonoidAlgebra.coeff_single_zero_mul p x e

theorem project_scalar (f : L →ₗ[K] K) (x : L) (p : LaurentPolynomial K) :
    project f (C x * extend K L p) = C (f x) * p := by
  apply AddMonoidAlgebra.ext
  ext e
  rw [coeff_project, coeff_const_mul, coeff_extend, coeff_const_mul,
    mul_comm x, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

variable (b : Module.Basis Bit K L)

def part (a : Bit) := project (b.coord a)

theorem expand (p : LaurentPolynomial L) :
    p = ∑ a, C (b a) * extend K L (part b a p) := by
  apply AddMonoidAlgebra.ext
  ext e
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_const_mul, coeff_extend, part, coeff_project, Module.Basis.coord_apply]
  simpa only [Algebra.smul_def, mul_comm] using (b.sum_repr (p.coeff e)).symm

def weight (a c u v : Bit) := b.coord 0 (b a * b c * b u * b v)

set_option maxHeartbeats 1000000 in
theorem project_four (s : LaurentPolynomial K) (A B D E : LaurentPolynomial L) :
    project (b.coord 0) (extend K L s * A * B * (D * E)) =
      ∑ a, ∑ c, ∑ u, ∑ v, C (weight b a c u v) *
        (s * part b a A * part b u B * (part b c D * part b v E)) := by
  calc
    _ = project (b.coord 0) (extend K L s * E * B * D * A) := by
      congr 1
      ac_rfl
    _ = _ := by
      conv_lhs =>
        rw [expand b A, expand b D, expand b B, expand b E]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      unfold weight
      rw [← project_scalar]
      simp only [map_mul]
      congr 1
      ac_rfl

theorem project_leading (hb : b 0 = 1) {p : LaurentPolynomial L} {r : K}
    (hp : Frozen.Leading p (algebraMap K L r)) :
    Frozen.Leading (project (b.coord 0) p) r := by
  constructor
  · intro e he
    rw [coeff_project, hp.1 e he, map_zero]
  · have h : b.coord 0 (1 : L) = 1 := by
      rw [← hb, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same]
    rw [coeff_project, hp.2, ← mul_one (algebraMap K L r), ← Algebra.smul_def,
      map_smul, h, smul_eq_mul, mul_one]

end
end CWDescent
