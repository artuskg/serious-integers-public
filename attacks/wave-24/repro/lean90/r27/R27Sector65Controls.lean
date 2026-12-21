import R27Sector65Targets
import R27Sector65Support

noncomputable section
namespace R27Sector65.Controls
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65.Frozen
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem twice (n : ℕ) : 2*tri n = n*(n+1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih => rw [tri,mul_add,ih]; ring

theorem cover (n : ℕ) : ∃ i j : ℕ, j ≤ i ∧ tri i + j = n := by
  have gt : ∃ i : ℕ, n < tri (i+1) := ⟨n,by rw [tri]; omega⟩
  let i := Nat.find gt
  have hi : n < tri (i+1) := Nat.find_spec gt
  have low : tri i ≤ n := by
    cases eq : i with
    | zero => simp [tri]
    | succ j =>
      exact le_of_not_gt (Nat.find_min gt (show j < i by omega))
  rw [tri] at hi
  exact ⟨i,n-tri i,by omega,by omega⟩

theorem inj {i j k l : ℕ} (h : j ≤ i) (g : l ≤ k) (e : tri i+j = tri k+l) :
    i = k ∧ j = l := by
  have mono : StrictMono tri := strictMono_nat_of_lt_succ fun n => by rw [tri]; omega
  rcases lt_trichotomy i k with lt|eq|lt
  · have t := mono.monotone (show i+1 ≤ k from lt)
    rw [tri] at t
    omega
  · subst k; omega
  have t := mono.monotone (show k+1 ≤ i from lt)
  rw [tri] at t
  omega

theorem evalTri (i j : ℕ) :
    value (liftRat Frozen.triangle) ((i:ℤ),(j:ℤ)) = ((tri i+j : ℕ) : ℝ) := by
  rw [lifted_value]
  simp [Frozen.triangle,x,y,integerEvaluation,evaluation]
  have eq : (2:ℝ)*tri i = i*((i:ℝ)+1) := by exact_mod_cast twice i
  nlinarith

theorem region (z : Plane) : z ∈ cone 0 (Real.arctan 1) ↔
    0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1 := by
  change ((z.1:ℝ),(z.2:ℝ)) ∈ PolynomialValues.Arithmetic.Deduction.AnySector.sector _ _ ↔ _
  rw [slopeArc 1 _ _ one_pos,one_mul]
  norm_cast

theorem asNat (z : Plane) (h : z ∈ cone 0 (Real.arctan 1)) :
    ∃ i j : ℕ, j ≤ i ∧ z = ((i:ℤ),(j:ℤ)) := by
  obtain ⟨p,q,r⟩ := (region z).mp h
  exact ⟨z.1.toNat,z.2.toNat,by omega,Prod.ext (by simp [p]) (by simp [q])⟩

theorem bijection : ArcPair 0 (Real.arctan 1) (liftRat Frozen.triangle) := by
  change Set.BijOn (value (liftRat Frozen.triangle)) (cone 0 (Real.arctan 1)) _
  constructor
  · intro z hz
    obtain ⟨i,j,_,rfl⟩ := asNat z hz
    exact ⟨_,(evalTri i j).symm⟩
  constructor
  · intro z hz w hw e
    obtain ⟨i,j,h,rfl⟩ := asNat z hz
    obtain ⟨k,l,g,rfl⟩ := asNat w hw
    rw [evalTri,evalTri] at e
    obtain ⟨rfl,rfl⟩ := inj h g (Nat.cast_injective (R := ℝ) e)
    rfl
  rintro _ ⟨n,rfl⟩
  obtain ⟨i,j,h,rfl⟩ := cover n
  exact ⟨_,(region _).mpr ⟨Int.natCast_nonneg i,Int.natCast_nonneg j,by change (j:ℤ) ≤ (i:ℤ); exact_mod_cast h⟩,evalTri i j⟩

theorem degree : Frozen.triangle.totalDegree = 2 := by
  have X : x.totalDegree = 1 := MvPolynomial.totalDegree_X _
  have Y : y.totalDegree = 1 := MvPolynomial.totalDegree_X _
  have add : (x+1).totalDegree = 1 :=
    (MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by simp [X])).trans X
  have nz : x+1 ≠ 0 := fun e => by simp [e] at add
  have ne : MvPolynomial.C (1/2:ℚ) * x ≠ 0 :=
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr (by norm_num)) (MvPolynomial.X_ne_zero _)
  let P : R := MvPolynomial.C (1/2) * x * (x+1)
  have d : P.totalDegree = 2 := by
    unfold P
    rw [MvPolynomial.totalDegree_mul_of_isDomain ne nz,
      MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr (by norm_num))
        (MvPolynomial.X_ne_zero _),MvPolynomial.totalDegree_C,X,add]
  change (P+y).totalDegree = 2
  exact (MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by omega)).trans d

theorem legal : Legal :=
  ⟨Real.arctan_pos.mpr one_pos,(region _).mpr (by norm_num),bijection,degree,
    primeLevel (Real.arctan_pos.mpr one_pos) bijection⟩

theorem split : doubleSupport (x*y) (0:L) 1 1 := by
  let A : PlaneL L := MvPolynomial.X 0
  let B : PlaneL L := MvPolynomial.X 1
  refine ⟨A,B,MvPolynomial.X_prime,MvPolynomial.X_prime,?_,?_⟩
  · intro h
    obtain ⟨u,e⟩ := h
    have eq := congrArg (MvPolynomial.eval ![(0:L),1]) e
    simp [A,B] at eq
  apply Associated.of_eq
  simp [x,y,A,B,extend]

theorem exchange : Exchange (x^2+y^2) 1 := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-(1:L)) (by decide : 0 < (2:ℕ))
  have not_rat : ∀ a : ℚ, algebraMap ℚ L a ≠ i := by
    intro a e
    have sq : a^2 = -1 := (algebraMap ℚ L).injective (by rw [map_pow,map_neg,map_one,e,hi])
    nlinarith [sq_nonneg a]
  have move : ∃ σ : L ≃ₐ[ℚ] L, σ i ≠ i := by
    by_contra! fixed
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr fixed)
    exact not_rat a ha
  let X : PlaneL L := MvPolynomial.X 0
  let Y : PlaneL L := MvPolynomial.X 1
  let A := X + MvPolynomial.C i * Y
  let B := X - MvPolynomial.C i * Y
  have conjugate (σ : L ≃ₐ[ℚ] L) : σ i = i ∨ σ i = -i := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hi,map_neg,map_one]
  have swap (σ : L ≃ₐ[ℚ] L) (e : σ i = -i) : act σ A = B ∧ act σ B = A := by
    simp [A,B,act,X,Y,e,sub_eq_add_neg]
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,0,1,A,B,one_ne_zero,
    ?_,?_,?_,?_⟩
  · have cc : (MvPolynomial.C i : PlaneL L)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
    have e : A*B = X^2+Y^2 := by
      unfold A B
      rw [← sq_sub_sq,mul_pow,cc]; ring
    simp [x,y,extend,X,Y,e]
  · intro h
    have eq := congrArg (MvPolynomial.eval ![(0:L),1]) h
    simp [A,B,X,Y] at eq
    have z : i = 0 := by linear_combination (norm := ring) eq / 2
    exact not_rat 0 (by rw [z,map_zero])
  · intro σ
    rcases conjugate σ with a|b
    · left; simp [act,A,B,X,Y,a]
    exact Or.inr (swap σ b)
  obtain ⟨σ,neq⟩ := move
  exact ⟨σ,(swap σ ((conjugate σ).resolve_left neq)).1⟩

theorem near : Near := by
  refine ⟨split,?_,exchange,fun _ _ h => sectorExchange h exchange⟩
  intro s t hs arc
  apply nonSplit hs arc
  refine ⟨x,y,0,1,one_ne_zero,by simp [product],?_⟩
  simp only [x,y,extend,MvPolynomial.map_X]
  refine ⟨MvPolynomial.X_prime,MvPolynomial.X_prime,?_⟩
  rintro ⟨u,e⟩
  have eq := congrArg (MvPolynomial.eval ![(0:L),1]) e
  simp at eq

end R27Sector65.Controls
