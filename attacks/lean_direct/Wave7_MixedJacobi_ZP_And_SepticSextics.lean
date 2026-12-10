import ZilberPinkConjecture
import ZilberPinkHeights
import FourTermEquation

/-
Wave 7 algebraic audit source. This file has not been compiled: no local
Lean or Mathlib installation was available. The finite Lie-algebra identities
were independently checked by exact symbolic arithmetic.

Scope: direct archive lattices and data; elementary character restrictions;
local polynomial controls; numerical consequences of explicitly assumed
Wronskian identities; conditional use of the archive height predicates.
The global theta classification and geometric curve exclusions are not
formalized here. No conjectural theorem from the archive is invoked.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

noncomputable section
namespace Wave7

open Matrix
open ZilberPinkConjecture.PureShimura
open ZilberPinkConjecture.MixedShimura

/-- Basis order H,Z; the columns of c i are [e_i,e_j]. -/
def hzLattice : LieLattice 2 where
  c := ![!![0, 0; 0, 2], !![0, 0; -2, 0]]
  alt := by decide
  jac := by decide

/-- Basis order X,Y,Z with [X,Y]=Z. -/
def heisenbergLattice : LieLattice 3 where
  c := ![!![0, 0, 0; 0, 0, 0; 0, 1, 0],
         !![0, 0, 0; 0, 0, 0; -1, 0, 0],
         !![0, 0, 0; 0, 0, 0; 0, 0, 0]]
  alt := by decide
  jac := by decide

theorem hz_killing : killingMatrix hzLattice ℚ = !![4, 0; 0, 0] := by
  decide

theorem heisenberg_killing : killingMatrix heisenbergLattice ℚ = 0 := by
  decide

theorem hz_adjoint (R : Type) [CommRing R] (x : Fin 2 → R) :
    adjointMatrix hzLattice R x = !![0, 0; -2 * x 1, 2 * x 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjointMatrix, hzLattice, Fin.sum_univ_succ] <;> ring

theorem heisenberg_adjoint (R : Type) [CommRing R] (x : Fin 3 → R) :
    adjointMatrix heisenbergLattice R x =
      !![0, 0, 0; 0, 0, 0; -x 1, x 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjointMatrix, heisenbergLattice, Fin.sum_univ_succ]

theorem heisenberg_adjoint_center (R : Type) [CommRing R] (x : Fin 3 → R) :
    adjointMatrix heisenbergLattice R x *ᵥ ![0, 0, 1] = 0 := by
  rw [heisenberg_adjoint]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The required weight-two center cannot be obtained by an inner grading
    element in the three-dimensional Heisenberg algebra. -/
theorem heisenberg_no_inner_weight_two (w : Fin 3 → ℚ) :
    (![0, 0, 1] : Fin 3 → ℚ) ∉ gradedPart heisenbergLattice w ℚ 2 := by
  intro h
  change adjointMatrix heisenbergLattice ℚ (cast ℚ w) *ᵥ ![0, 0, 1] =
    (2 : ℚ) • (![0, 0, 1] : Fin 3 → ℚ) at h
  rw [heisenberg_adjoint_center] at h
  have hc := congrFun h 2
  norm_num at hc

def hzW : Fin 2 → ℚ := ![1, 0]
def hzZ : Fin 2 → ℚ := ![0, 1]

private lemma diagonal_grading_poly {n : ℕ} (d : Fin n → ℚ)
    (hd : ∀ i, d i * (d i - 1) * (d i - 2) = 0) :
    Matrix.diagonal d * (Matrix.diagonal d - 1) * (Matrix.diagonal d - 2) = 0 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℚ) = Matrix.diagonal (fun _ => (1 : ℚ)) :=
    Matrix.diagonal_one.symm
  have h2 : (2 : Matrix (Fin n) (Fin n) ℚ) = Matrix.diagonal (fun _ => (2 : ℚ)) := by
    rw [← one_add_one_eq_two, h1]
    ext i j
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  have hs1 : Matrix.diagonal d - Matrix.diagonal (fun _ => (1 : ℚ)) =
      Matrix.diagonal (fun i => d i - 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hs2 : Matrix.diagonal d - Matrix.diagonal (fun _ => (2 : ℚ)) =
      Matrix.diagonal (fun i => d i - 2) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h1, h2, hs1, hs2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [hij]

theorem hz_degrees :
    adjointMatrix hzLattice ℚ hzW * (adjointMatrix hzLattice ℚ hzW - 1) *
      (adjointMatrix hzLattice ℚ hzW - 2) = 0 := by
  have hdiag : adjointMatrix hzLattice ℚ hzW = Matrix.diagonal ![0, 2] := by
    rw [hz_adjoint]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hzW]
  rw [hdiag]
  apply diagonal_grading_poly
  intro i; fin_cases i <;> norm_num

theorem hz_cen :
    ∀ x ∈ gradedPart hzLattice hzW ℚ 0,
      x ⬝ᵥ killingMatrix hzLattice ℚ *ᵥ hzW = 0 →
      ∀ s ∈ gradedPart hzLattice hzW ℚ 2,
        adjointMatrix hzLattice ℚ x *ᵥ s = 0 := by
  intro x hx horth s _hs
  have hx0 : x 0 = 0 := by
    rw [hz_killing] at horth
    have hh : x 0 * 4 = 0 := by
      simpa [hzW, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using horth
    linarith
  have hx1 : x 1 = 0 := by
    change adjointMatrix hzLattice ℚ (cast ℚ hzW) *ᵥ x = (0 : ℚ) • x at hx
    have hh := congrFun hx 1
    have hh' : (2 : ℚ) * x 1 = 0 := by
      simpa [hz_adjoint, ZilberPinkConjecture.MixedShimura.cast, hzW, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hh
    linarith
  have hxzero : x = 0 := by
    ext i
    fin_cases i <;> simp [hx0, hx1]
  subst x
  simp [adjointMatrix]

def hzDatumZero : Datum 2 where
  L := hzLattice
  w := hzW
  u := ⊥
  deg := hz_degrees
  cen := hz_cen
  low := by
    intro x hx
    have hxzero : x = 0 := by simpa using hx
    subst x
    simp [gradedPart]

def hzDatumCenter : Datum 2 where
  L := hzLattice
  w := hzW
  u := Submodule.span ℚ {hzZ}
  deg := hz_degrees
  cen := hz_cen
  low := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change adjointMatrix hzLattice ℚ (cast ℚ hzW) *ᵥ (a • hzZ) =
      (2 : ℚ) • (a • hzZ)
    rw [hz_adjoint]
    ext i
    fin_cases i <;>
      simp [ZilberPinkConjecture.MixedShimura.cast, hzW, hzZ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

#print axioms hz_killing
#print axioms heisenberg_killing
#print axioms hz_adjoint
#print axioms heisenberg_adjoint
#print axioms heisenberg_adjoint_center
#print axioms heisenberg_no_inner_weight_two
#print axioms hz_degrees
#print axioms hz_cen
#print axioms hzDatumZero
#print axioms hzDatumCenter

open Matrix
open ZilberPinkConjecture.PureShimura
open ZilberPinkConjecture.MixedShimura

/-- Basis order W,T,X,Y,Z. -/
def oscillatorLattice : LieLattice 5 where
  c := ![!![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 2],
         !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, -1, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 0],
         !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; -1, 0, 0, 0, 0; 0, -1, 0, 0, 0; 0, 0, 0, 1, 0],
         !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 1, 0, 0, 0; -1, 0, 0, 0, 0; 0, 0, -1, 0, 0],
         !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; -2, 0, 0, 0, 0]]
  alt := by decide
  jac := by decide

def oscillatorW : Fin 5 → ℚ := ![1, 0, 0, 0, 0]
def oscillatorZ : Fin 5 → ℚ := ![0, 0, 0, 0, 1]
def oscillatorJ : Fin 5 → ℚ := ![0, 1/2, 0, 0, 0]

theorem oscillator_killing :
    killingMatrix oscillatorLattice ℚ = !![6, 0, 0, 0, 0; 0, -2, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0] := by
  decide

theorem oscillator_adjoint (x : Fin 5 → ℚ) :
    adjointMatrix oscillatorLattice ℚ x = !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; -x 2, x 3, x 0, -x 1, 0; -x 3, -x 2, x 1, x 0, 0; -2 * x 4, 0, -x 3, x 2, 2 * x 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjointMatrix, oscillatorLattice, Fin.sum_univ_succ] <;> ring

theorem oscillator_grading :
    adjointMatrix oscillatorLattice ℚ (ZilberPinkConjecture.MixedShimura.cast ℚ oscillatorW) = !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 2] := by
  rw [oscillator_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ZilberPinkConjecture.MixedShimura.cast, oscillatorW]

theorem oscillator_grading_polynomial :
    adjointMatrix oscillatorLattice ℚ oscillatorW *
      (adjointMatrix oscillatorLattice ℚ oscillatorW - 1) *
      (adjointMatrix oscillatorLattice ℚ oscillatorW - 2) = 0 := by
  have hdiag : adjointMatrix oscillatorLattice ℚ oscillatorW = Matrix.diagonal ![0, 0, 1, 1, 2] := by
    rw [oscillator_adjoint]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [oscillatorW]
  rw [hdiag]
  apply diagonal_grading_poly
  intro i; fin_cases i <;> norm_num

theorem oscillator_cartan_metric :
    killingMatrix oscillatorLattice ℚ *
      (1 + (2 : ℚ) • adjointMatrix oscillatorLattice ℚ oscillatorJ ^ 2) =
      !![6, 0, 0, 0, 0; 0, -2, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0] := by
  rw [oscillator_killing, oscillator_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oscillatorJ, pow_two, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_five]

theorem oscillator_J_center :
    adjointMatrix oscillatorLattice ℚ oscillatorJ *ᵥ oscillatorZ = 0 := by
  rw [oscillator_adjoint]
  ext i
  fin_cases i <;>
    norm_num [oscillatorJ, oscillatorZ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

theorem oscillator_J_weight_one :
    ((4 : ℚ) • adjointMatrix oscillatorLattice ℚ oscillatorJ ^ 2) *ᵥ ![0, 0, 1, 0, 0] =
      -(![0, 0, 1, 0, 0] : Fin 5 → ℚ) ∧
    ((4 : ℚ) • adjointMatrix oscillatorLattice ℚ oscillatorJ ^ 2) *ᵥ ![0, 0, 0, 1, 0] =
      -(![0, 0, 0, 1, 0] : Fin 5 → ℚ) := by
  rw [oscillator_adjoint]
  constructor <;> (ext i; fin_cases i <;> norm_num [oscillatorJ, pow_two, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_five])

theorem oscillator_cen :
    ∀ x ∈ gradedPart oscillatorLattice oscillatorW ℚ 0,
      x ⬝ᵥ killingMatrix oscillatorLattice ℚ *ᵥ oscillatorW = 0 →
      ∀ v ∈ gradedPart oscillatorLattice oscillatorW ℚ 2,
        adjointMatrix oscillatorLattice ℚ x *ᵥ v = 0 := by
  intro x _hx horth v hv
  have hx0 : x 0 = 0 := by
    rw [oscillator_killing] at horth
    have hh : x 0 * 6 = 0 := by
      simpa [oscillatorW, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using horth
    linarith
  change adjointMatrix oscillatorLattice ℚ (cast ℚ oscillatorW) *ᵥ v = (2 : ℚ) • v at hv
  have hv0 : v 0 = 0 := by
    have hh := congrFun hv 0
    norm_num [oscillator_grading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    linarith
  have hv1 : v 1 = 0 := by
    have hh := congrFun hv 1
    norm_num [oscillator_grading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    linarith
  have hv2 : v 2 = 0 := by
    have hh := congrFun hv 2
    norm_num [oscillator_grading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    linarith
  have hv3 : v 3 = 0 := by
    have hh := congrFun hv 3
    norm_num [oscillator_grading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    linarith
  rw [oscillator_adjoint]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hx0, hv0, hv1, hv2, hv3]

def oscillatorDatumZero : Datum 5 where
  L := oscillatorLattice
  w := oscillatorW
  u := ⊥
  deg := oscillator_grading_polynomial
  cen := oscillator_cen
  low := by
    intro x hx
    have hxzero : x = 0 := by simpa using hx
    subst x
    simp [gradedPart]

def oscillatorDatumCenter : Datum 5 where
  L := oscillatorLattice
  w := oscillatorW
  u := Submodule.span ℚ {oscillatorZ}
  deg := oscillator_grading_polynomial
  cen := oscillator_cen
  low := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change adjointMatrix oscillatorLattice ℚ (cast ℚ oscillatorW) *ᵥ (a • oscillatorZ) =
      (2 : ℚ) • (a • oscillatorZ)
    rw [oscillator_grading]
    ext i
    fin_cases i <;>
      simp [oscillatorZ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

#print axioms oscillator_killing
#print axioms oscillator_grading
#print axioms oscillator_grading_polynomial
#print axioms oscillator_cartan_metric
#print axioms oscillator_J_center
#print axioms oscillator_J_weight_one
#print axioms oscillator_adjoint
#print axioms oscillator_cen
#print axioms oscillatorDatumZero
#print axioms oscillatorDatumCenter

/-- Basis order W,H,E,F,X,Y,Z. -/
def jacobiLattice : LieLattice 7 where
  c := ![!![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 2],
         !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0, 0; 0, 0, 0, -2, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0],
         !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, -2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
         !![0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0],
         !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; -1, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0],
         !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0],
         !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; -2, 0, 0, 0, 0, 0, 0]]
  alt := by decide
  jac := by decide

def jacobiW : Fin 7 → ℚ := ![1, 0, 0, 0, 0, 0, 0]
def jacobiZ : Fin 7 → ℚ := ![0, 0, 0, 0, 0, 0, 1]
def jacobiJ : Fin 7 → ℚ := ![0, 0, -1/2, 1/2, 0, 0, 0]

theorem jacobi_killing :
    killingMatrix jacobiLattice ℚ = !![6, 0, 0, 0, 0, 0, 0; 0, 10, 0, 0, 0, 0, 0; 0, 0, 0, 5, 0, 0, 0; 0, 0, 5, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0] := by
  decide

theorem jacobi_adjoint (x : Fin 7 → ℚ) :
    adjointMatrix jacobiLattice ℚ x = !![0, 0, 0, 0, 0, 0, 0; 0, 0, -x 3, x 2, 0, 0, 0; 0, -2 * x 2, 2 * x 1, 0, 0, 0, 0; 0, 2 * x 3, 0, -2 * x 1, 0, 0, 0; -x 4, -x 4, -x 5, 0, x 0 + x 1, x 2, 0; -x 5, x 5, 0, -x 4, x 3, x 0 - x 1, 0; -2 * x 6, 0, 0, 0, -x 5, x 4, 2 * x 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjointMatrix, jacobiLattice, Fin.sum_univ_succ] <;> ring

theorem jacobi_grading :
    adjointMatrix jacobiLattice ℚ (ZilberPinkConjecture.MixedShimura.cast ℚ jacobiW) = !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 2] := by
  rw [jacobi_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ZilberPinkConjecture.MixedShimura.cast, jacobiW]

theorem jacobi_grading_polynomial :
    adjointMatrix jacobiLattice ℚ jacobiW *
      (adjointMatrix jacobiLattice ℚ jacobiW - 1) *
      (adjointMatrix jacobiLattice ℚ jacobiW - 2) = 0 := by
  have hdiag : adjointMatrix jacobiLattice ℚ jacobiW = Matrix.diagonal ![0, 0, 0, 0, 1, 1, 2] := by
    rw [jacobi_adjoint]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [jacobiW]
  rw [hdiag]
  apply diagonal_grading_poly
  intro i; fin_cases i <;> norm_num

theorem jacobi_cartan_metric :
    killingMatrix jacobiLattice ℚ *
      (1 + (2 : ℚ) • adjointMatrix jacobiLattice ℚ jacobiJ ^ 2) =
      !![6, 0, 0, 0, 0, 0, 0; 0, -10, 0, 0, 0, 0, 0; 0, 0, -5, 0, 0, 0, 0; 0, 0, 0, -5, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0] := by
  rw [jacobi_killing, jacobi_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jacobiJ, pow_two, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_seven]

theorem jacobi_J_center :
    adjointMatrix jacobiLattice ℚ jacobiJ *ᵥ jacobiZ = 0 := by
  rw [jacobi_adjoint]
  ext i
  fin_cases i <;>
    norm_num [jacobiJ, jacobiZ, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]

theorem jacobi_J_weight_one :
    ((4 : ℚ) • adjointMatrix jacobiLattice ℚ jacobiJ ^ 2) *ᵥ ![0, 0, 0, 0, 1, 0, 0] =
      -(![0, 0, 0, 0, 1, 0, 0] : Fin 7 → ℚ) ∧
    ((4 : ℚ) • adjointMatrix jacobiLattice ℚ jacobiJ ^ 2) *ᵥ ![0, 0, 0, 0, 0, 1, 0] =
      -(![0, 0, 0, 0, 0, 1, 0] : Fin 7 → ℚ) := by
  rw [jacobi_adjoint]
  constructor <;> (ext i; fin_cases i <;> norm_num [jacobiJ, pow_two, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_seven])

theorem jacobi_cen :
    ∀ x ∈ gradedPart jacobiLattice jacobiW ℚ 0,
      x ⬝ᵥ killingMatrix jacobiLattice ℚ *ᵥ jacobiW = 0 →
      ∀ v ∈ gradedPart jacobiLattice jacobiW ℚ 2,
        adjointMatrix jacobiLattice ℚ x *ᵥ v = 0 := by
  intro x _hx horth v hv
  have hx0 : x 0 = 0 := by
    rw [jacobi_killing] at horth
    have hh : x 0 * 6 = 0 := by
      simpa [jacobiW, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using horth
    linarith
  change adjointMatrix jacobiLattice ℚ (cast ℚ jacobiW) *ᵥ v = (2 : ℚ) • v at hv
  have hv0 : v 0 = 0 := by
    have hh := congrFun hv 0
    norm_num [jacobi_grading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    linarith
  have hv1 : v 1 = 0 := by
    have hh := congrFun hv 1
    norm_num [jacobi_grading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    linarith
  have hv2 : v 2 = 0 := by
    have hh := congrFun hv 2
    norm_num [jacobi_grading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    linarith
  have hv3 : v 3 = 0 := by
    have hh := congrFun hv 3
    norm_num [jacobi_grading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    linarith
  have hv4 : v 4 = 0 := by
    have hh := congrFun hv 4
    norm_num [jacobi_grading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    linarith
  have hv5 : v 5 = 0 := by
    have hh := congrFun hv 5
    norm_num [jacobi_grading, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    linarith
  rw [jacobi_adjoint]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hx0, hv0, hv1, hv2, hv3, hv4, hv5]

def jacobiDatumZero : Datum 7 where
  L := jacobiLattice
  w := jacobiW
  u := ⊥
  deg := jacobi_grading_polynomial
  cen := jacobi_cen
  low := by
    intro x hx
    have hxzero : x = 0 := by simpa using hx
    subst x
    simp [gradedPart]

def jacobiDatumCenter : Datum 7 where
  L := jacobiLattice
  w := jacobiW
  u := Submodule.span ℚ {jacobiZ}
  deg := jacobi_grading_polynomial
  cen := jacobi_cen
  low := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change adjointMatrix jacobiLattice ℚ (cast ℚ jacobiW) *ᵥ (a • jacobiZ) =
      (2 : ℚ) • (a • jacobiZ)
    rw [jacobi_grading]
    ext i
    fin_cases i <;>
      simp [jacobiZ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

#print axioms jacobi_killing
#print axioms jacobi_grading
#print axioms jacobi_grading_polynomial
#print axioms jacobi_cartan_metric
#print axioms jacobi_J_center
#print axioms jacobi_J_weight_one
#print axioms jacobi_adjoint
#print axioms jacobi_cen
#print axioms jacobiDatumZero
#print axioms jacobiDatumCenter

open Matrix
open ZilberPinkConjecture.PureShimura
open ZilberPinkConjecture.MixedShimura
open ZilberPinkConjecture.MixedShimuraBounds

private theorem dot_smul_right {n : ℕ} (a : ℚ) (x z : Fin n → ℚ) :
    x ⬝ᵥ (a • z) = a * (x ⬝ᵥ z) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

theorem character_agreement_bot {n : ℕ} (χ ψ : Fin n → ℚ) :
    ∀ x ∈ (⊥ : Submodule ℚ (Fin n → ℚ)), χ ⬝ᵥ x = ψ ⬝ᵥ x := by
  intro x hx
  have hxzero : x = 0 := by simpa using hx
  subst x
  simp [dotProduct]

theorem character_agreement_span_singleton_iff {n : ℕ}
    (χ ψ z : Fin n → ℚ) :
    (∀ x ∈ Submodule.span ℚ {z}, χ ⬝ᵥ x = ψ ⬝ᵥ x) ↔
      χ ⬝ᵥ z = ψ ⬝ᵥ z := by
  constructor
  · intro h
    exact h z (Submodule.subset_span (by simp))
  · intro h x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [dot_smul_right, dot_smul_right, h]

/-- This controls a given support. It does not claim that a function has no
    alternative `formsLe` representation with a different support. -/
theorem unequal_indices_forbid_common_support {n : ℕ}
    (D : Datum n) (s : Finset (Fin n → ℚ)) (χ ψ z : Fin n → ℚ)
    (hχ : χ ∈ s) (hψ : ψ ∈ s) (hz : z ∈ D.u)
    (hne : χ ⬝ᵥ z ≠ ψ ⬝ᵥ z) :
    ¬ (∀ α ∈ s, ∀ β ∈ s, ∀ x ∈ D.u, α ⬝ᵥ x = β ⬝ᵥ x) := by
  intro h
  exact hne (h χ hχ ψ hψ z hz)

/-- The actual archive `formsLe` witness has equal indices on every chosen
    generator belonging to `D.u`. -/
theorem formsLe_indices_at_generator {n : ℕ}
    (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (δ : ℕ) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℚ)
    (hz : z ∈ D.u) (hF : F ∈ formsLe D μ₀ Γ δ) :
    ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ))
      (f : (Fin n → ℚ) → ZilberPinkConjecture.MixedShimura.FrameMatrix D μ₀ → ℂ),
      (∀ χ ∈ s, HeightAtMost δ χ ∧ ZilberPinkConjecture.MixedShimura.IsForm D μ₀ Γ k χ (f χ) ∧
        ∀ ψ ∈ s, χ ⬝ᵥ z = ψ ⬝ᵥ z) ∧
      ∀ μ B, ZilberPinkConjecture.MixedShimura.IsFrame D μ₀ μ B →
        (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0) := by
  rcases hF with ⟨k, hk, s, f, hw, hzero⟩
  refine ⟨k, hk, s, f, ?_, hzero⟩
  intro χ hχ
  rcases hw χ hχ with ⟨hheight, hform, hagree⟩
  exact ⟨hheight, hform, fun ψ hψ => hagree ψ hψ z hz⟩

theorem hz_character_agreement_iff (χ ψ : Fin 2 → ℚ) :
    (∀ x ∈ hzDatumCenter.u, χ ⬝ᵥ x = ψ ⬝ᵥ x) ↔ χ 1 = ψ 1 := by
  change (∀ x ∈ Submodule.span ℚ {hzZ}, χ ⬝ᵥ x = ψ ⬝ᵥ x) ↔ _
  rw [character_agreement_span_singleton_iff]
  simp [hzZ, dotProduct, Fin.sum_univ_succ]

theorem hz_character_positive_control :
    ∀ x ∈ hzDatumZero.u,
      (0 : Fin 2 → ℚ) ⬝ᵥ x = hzZ ⬝ᵥ x := by
  exact character_agreement_bot 0 hzZ

theorem hz_character_negative_control :
    ¬ (∀ x ∈ hzDatumCenter.u,
      (0 : Fin 2 → ℚ) ⬝ᵥ x = hzZ ⬝ᵥ x) := by
  rw [hz_character_agreement_iff]
  norm_num [hzZ]

theorem hz_killing_over (R : Type) [CommRing R] :
    killingMatrix hzLattice R = !![(4 : R), 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [killingMatrix, hzLattice, Matrix.mul_apply, Matrix.trace,
      Fin.sum_univ_succ]

theorem hzDatumZero_pure_zero : Pure hzDatumZero (0 : Fin 2 → ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [gradedPart]
  · intro x hx
    refine ⟨?_, ?_⟩
    · simp [adjointMatrix]
    · intro hxne horth
      have hx0 : x 0 = 0 := by
        change x ⬝ᵥ killingMatrix hzLattice ℝ *ᵥ cast ℝ hzW = 0 at horth
        rw [hz_killing_over] at horth
        have hh : x 0 * 4 = 0 := by
          simpa [ZilberPinkConjecture.MixedShimura.cast, hzW, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
            using horth
        linarith
      have hx1 : x 1 = 0 := by
        simp only [gradedPart, hzDatumZero, Set.mem_ofPred_eq, Nat.cast_zero, zero_smul] at hx
        have hh := congrFun hx 1
        norm_num [hz_adjoint, ZilberPinkConjecture.MixedShimura.cast, hzW, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ] at hh
        linarith
      have hxzero : x = 0 := by
        ext i
        fin_cases i <;> simp [hx0, hx1]
      exact False.elim (hxne hxzero)
  · refine ⟨0, ?_⟩
    intro v hv
    simp only [gradedPart, hzDatumZero, Set.mem_ofPred_eq, Nat.cast_one, one_smul] at hv
    have hv0 : v 0 = 0 := by
      have hh := congrFun hv 0
      norm_num [hz_adjoint, ZilberPinkConjecture.MixedShimura.cast, hzW, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ] at hh
      linarith
    have hv1 : v 1 = 0 := by
      have hh := congrFun hv 1
      norm_num [hz_adjoint, ZilberPinkConjecture.MixedShimura.cast, hzW, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ] at hh
      linarith
    have hvzero : v = 0 := by
      ext i
      fin_cases i <;> simp [hv0, hv1]
    subst v
    simp [adjointMatrix]
  · intro s _hs
    simp [adjointMatrix]

/-- `Pure` depends only on `L,w`, so changing these two choices of `u`
    does not change this proof. -/
theorem hzDatumCenter_pure_zero : Pure hzDatumCenter (0 : Fin 2 → ℝ) := by
  exact hzDatumZero_pure_zero

/-- A direct specialization of the archive predicate, conditional on that
    predicate. No archive conjecture theorem is used. -/
theorem offLines_septic_specialization
    (h : FourTermEquation.Arithmetic.PlaneOctic.OffLines)
    (F : Type) [Field F] [NumberField F] (x : Fin 4 → F)
    (heq : x 0 ^ 7 + x 1 ^ 7 + x 2 ^ 7 + x 3 ^ 7 = 0)
    (hpair : ∀ i j, i ≠ j → x i ^ 7 + x j ^ 7 ≠ 0) :
    FourTermEquation.Arithmetic.PlaneOctic.HeightLe 29 7 (fun _ => 1) x := by
  have hsum : ∑ i : Fin 4, x i ^ 7 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using heq
  apply h F 7 (by norm_num) (by norm_num) (fun _ => 1) x
  · intro _i
    exact one_ne_zero
  · simpa only [one_mul] using hsum
  · simpa only [one_mul] using hpair

/-- Arithmetic only: all residual terms must be nonnegative. -/
theorem sextic_zero_budget (e s₂ R : ℕ) (h : 2 * e + s₂ + R = 0) :
    e = 0 ∧ s₂ = 0 ∧ R = 0 := by
  omega

theorem septic_rational_sextic_budget (e s₂ R : ℕ)
    (h : (7 - 8 : ℤ) * 6 = 6 * (0 : ℤ) - 6 -
      2 * (e : ℤ) - (s₂ : ℤ) - (R : ℤ)) :
    e = 0 ∧ s₂ = 0 ∧ R = 0 := by
  omega

theorem septic_elliptic_quintic_budget (e s₂ R : ℕ)
    (h : (7 - 8 : ℤ) * 5 = 6 * (1 : ℤ) - 6 -
      2 * (e : ℤ) - (s₂ : ℤ) - (R : ℤ)) :
    (e = 0 ∧ s₂ + R = 5) ∨ (e = 1 ∧ s₂ + R = 3) ∨
      (e = 2 ∧ s₂ + R = 1) := by
  omega

theorem sextic_raw_residual (e R : ℕ)
    (h : (R : ℤ) = 6 * (0 : ℤ) - 6 + (8 - 7 : ℤ) * 6 - 2 * (e : ℤ)) :
    e = 0 ∧ R = 0 := by
  omega

theorem elliptic_quintic_raw_residual (e R : ℕ)
    (h : (R : ℤ) = 6 * (1 : ℤ) - 6 + (8 - 7 : ℤ) * 5 - 2 * (e : ℤ)) :
    2 * e + R = 5 ∧ e ≤ 2 := by
  omega

/-- Positive control: the quintic numerical budget alone is consistent. -/
theorem quintic_budget_positive_controls :
    (2 * (0 : ℕ) + 0 + 5 = 5) ∧
    (2 * (1 : ℕ) + 0 + 3 = 5) ∧
    (2 * (2 : ℕ) + 0 + 1 = 5) := by
  decide

#print axioms character_agreement_bot
#print axioms character_agreement_span_singleton_iff
#print axioms unequal_indices_forbid_common_support
#print axioms formsLe_indices_at_generator
#print axioms hz_character_agreement_iff
#print axioms hz_character_positive_control
#print axioms hz_character_negative_control
#print axioms hz_killing_over
#print axioms hzDatumZero_pure_zero
#print axioms hzDatumCenter_pure_zero
#print axioms offLines_septic_specialization
#print axioms sextic_zero_budget
#print axioms septic_rational_sextic_budget
#print axioms septic_elliptic_quintic_budget
#print axioms sextic_raw_residual
#print axioms elliptic_quintic_raw_residual
#print axioms quintic_budget_positive_controls

open Matrix

theorem three_pair_sums_force_zero
    (K : Type) [Field K] [CharZero K] (a b c d : K)
    (hsum : a + b + c + d = 0)
    (hab : a + b = 0) (hac : a + c = 0) (had : a + d = 0) :
    a = 0 := by
  have htwo : (2 : K) * a = 0 := by
    linear_combination hab + hac + had - hsum
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

theorem septic_no_three_pair_partitions
    (K : Type) [Field K] [CharZero K] (x : Fin 4 → K)
    (hsum : x 0 ^ 7 + x 1 ^ 7 + x 2 ^ 7 + x 3 ^ 7 = 0)
    (h0 : x 0 ≠ 0) :
    ¬ (x 0 ^ 7 + x 1 ^ 7 = 0 ∧
       x 0 ^ 7 + x 2 ^ 7 = 0 ∧
       x 0 ^ 7 + x 3 ^ 7 = 0) := by
  rintro ⟨h01, h02, h03⟩
  have hz := three_pair_sums_force_zero K
    (x 0 ^ 7) (x 1 ^ 7) (x 2 ^ 7) (x 3 ^ 7) hsum h01 h02 h03
  exact (pow_ne_zero 7 h0) hz

/-- These are the seventh-power coordinates of the local negative control.
    The extraction of analytic seventh roots is not asserted in this file. -/
def localPowers : Fin 4 → Polynomial ℚ :=
  ![1, -1 + Polynomial.X,
    -1 + Polynomial.X + Polynomial.X ^ 2,
    1 - 2 * Polynomial.X - Polynomial.X ^ 2]

def localWronskian : Matrix (Fin 3) (Fin 3) (Polynomial ℚ) :=
  !![localPowers 0, localPowers 1, localPowers 2;
     (localPowers 0).derivative,
       (localPowers 1).derivative,
       (localPowers 2).derivative;
     (localPowers 0).derivative.derivative,
       (localPowers 1).derivative.derivative,
       (localPowers 2).derivative.derivative]

theorem local_power_sum :
    localPowers 0 + localPowers 1 + localPowers 2 + localPowers 3 = 0 := by
  simp [localPowers]; ring

theorem local_pair_sum_formulas :
    localPowers 0 + localPowers 1 = Polynomial.X ∧
    localPowers 0 + localPowers 2 = Polynomial.X + Polynomial.X ^ 2 := by
  constructor
  · simp [localPowers]
  · simp [localPowers]; ring

theorem local_coordinates_at_zero :
    ∀ i : Fin 4, (localPowers i).eval 0 ≠ 0 := by
  intro i
  fin_cases i <;> norm_num [localPowers]

theorem local_pair_coincidence :
    (localPowers 0 + localPowers 1).eval 0 = 0 ∧
    (localPowers 0 + localPowers 2).eval 0 = 0 := by
  norm_num [localPowers]

theorem local_wronskian_exact :
    localWronskian.det = (2 : Polynomial ℚ) := by
  rw [Matrix.det_fin_three]
  simp [localWronskian, localPowers]
  ring

theorem local_wronskian_nonzero : localWronskian.det ≠ 0 := by
  rw [local_wronskian_exact]
  norm_num

/-- This uses the actual heights predicate and displays its input hypothesis.
    It makes no assertion that arbitrary complex cutouts have that input. -/
theorem heights_conclusion_from_integer_input
    {n : ℕ} (D : ZilberPinkHeights.MixedShimura.Datum n)
    (μ₀ : Fin n → ℂ) (Λ Γ : Subgroup (GL (Fin n) ℤ))
    {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)
    (c : ℕ → ℕ)
    (hh : ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Λ θ c)
    (hΛ : Λ ≤ Γ) (hΓ : ZilberPinkHeights.MixedShimura.Arithmetic D μ₀ Γ)
    (V : Set (Fin n → ℂ)) (b : ℕ)
    (hclosed : ZilberPinkHeights.OptimalSubvarieties.Closed
      (ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀)
      (ZilberPinkHeights.MixedShimura.forms D μ₀ Γ) V)
    (hcut : ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers
      D μ₀ θ b V) :
    ∀ W, ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ Γ V W →
      ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers
        D μ₀ θ (c b) W := by
  exact (hh Γ hΛ hΓ V b hclosed hcut).2.2

#print axioms three_pair_sums_force_zero
#print axioms septic_no_three_pair_partitions
#print axioms local_power_sum
#print axioms local_pair_sum_formulas
#print axioms local_coordinates_at_zero
#print axioms local_pair_coincidence
#print axioms local_wronskian_exact
#print axioms local_wronskian_nonzero
#print axioms heights_conclusion_from_integer_input

/-- Transport into the other archive's literal, separately declared type. -/
def toHeightLattice {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n) :
    ZilberPinkHeights.PureShimura.LieLattice n where
  c := L.c
  alt := L.alt
  jac := L.jac

def toHeightDatum {n : ℕ} (D : ZilberPinkConjecture.MixedShimura.Datum n) :
    ZilberPinkHeights.MixedShimura.Datum n where
  L := toHeightLattice D.L
  w := D.w
  u := D.u
  deg := D.deg
  cen := D.cen
  low := D.low

theorem height_transport_pure {n : ℕ}
    (D : ZilberPinkConjecture.MixedShimura.Datum n) (J : Fin n → ℝ) :
    ZilberPinkHeights.MixedShimura.Pure (toHeightDatum D) J ↔
      ZilberPinkConjecture.MixedShimura.Pure D J := by
  rfl

#print axioms hzLattice
#print axioms heisenbergLattice
#print axioms oscillatorLattice
#print axioms jacobiLattice
#print axioms toHeightDatum
#print axioms height_transport_pure

end Wave7
