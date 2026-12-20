import R09Pairing83Freeze

open scoped BigOperators NumberField
open NumberField R09Trace80

namespace R09Pairing83
namespace Coordinates

variable {A ι : Type} [CommRing A] [Fintype ι]

/-- A vector in bit coordinates is lifted by adding selected basis vectors.
This makes sense even when the ring itself has characteristic zero. -/
def lift (e : ι → A) (v : ι → Bit) : A := ∑ i, (v i).val • e i

theorem evalLift (e : ι → A) (v : ι → Bit) (g : A →+ Bit) :
    g (lift e v) = ∑ i, v i * g (e i) := by
  rw [lift,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

def test (T : A →+ Bit) (a : A) : A →+ Bit := T.comp (AddMonoidHom.mulLeft a)

@[simp] theorem test_apply (T : A →+ Bit) (a x : A) : test T a x = T (a*x) := rfl

/-- Squaring followed by any additive test is additive, including before reduction. -/
def squares (g : A →+ Bit) : A →+ Bit where
  toFun x := g (x^2)
  map_zero' := by simp
  map_add' x y := by
    rw [add_sq,two_mul,add_mul,map_add,map_add,map_add,bit_double,add_zero]

omit [Fintype ι] in
theorem diagonal (s : Finset ι) (q : ι → ι → Bit) (hs : ∀ i j, q i j = q j i) :
    ∑ i ∈ s, ∑ j ∈ s, q i j = ∑ i ∈ s, q i i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, ih]
    have eq : (∑ i ∈ s, q i a) = ∑ i ∈ s, q a i := Finset.sum_congr rfl (fun i _ => hs i a)
    rw [eq,← add_assoc,add_assoc (q a a),bit_double,add_zero]

/-- Both the ordinary basis and an integral basis read mod two satisfy this
coordinate formula. Perfection is separation on these very coordinates. -/
structure Data (A ι : Type) [CommRing A] [Fintype ι] where
  e : ι → A
  r : A → ι → Bit
  T : A →+ Bit
  onto : Function.Surjective r
  expand : ∀ (g : A →+ Bit) (x : A), g x = ∑ i, r x i * g (e i)
  sep : ∀ x y : A, (∀ z, T (x*z) = T (y*z)) → r x = r y

namespace Data

variable (D : Data A ι)

/-- Evaluation on the eᵢ identifies the finite bit coordinate space with its dual. -/
theorem dual : ∃ f : ι → A, ∀ x i, D.T (x*f i) = D.r x i := by
  classical
  choose l hl using D.onto
  let B := fun v i => D.T (l v * D.e i)
  have inj : Function.Injective B := by
    intro v u h
    have a := D.sep (l v) (l u) (by
      intro z
      change test D.T (l v) z = test D.T (l u) z
      rw [D.expand _ z,D.expand (test D.T (l u)) z]
      exact Finset.sum_congr rfl (fun i _ => congrArg (D.r z i * ·) (congrFun h i)))
    rwa [hl,hl] at a
  have surj := Finite.surjective_of_injective inj
  choose v hv using fun i : ι => surj (Pi.single i 1)
  refine ⟨fun i => l (v i),?_⟩
  intro x i
  rw [mul_comm]
  change test D.T (l (v i)) x = _
  rw [D.expand]
  change ∑ j, D.r x j * B (v i) j = D.r x i
  rw [hv,Fintype.sum_eq_single i,Pi.single_eq_same,mul_one]
  intro j hj
  rw [Pi.single_eq_of_ne hj,mul_zero]

variable (f : ι → A) (hf : ∀ x i, D.T (x*f i) = D.r x i)
include hf

theorem represent (g : A →+ Bit) (x : A) :
    D.T (x * lift f (fun i => g (D.e i))) = g x := by
  change test D.T x (lift f _) = _
  rw [evalLift,D.expand g x]
  exact Finset.sum_congr rfl (fun i _ => by rw [test_apply,hf,mul_comm])

theorem expandDual (g : A →+ Bit) (x : A) :
    g x = ∑ i, D.T (x * D.e i) * g (f i) := by
  let y := lift f (fun i => g (D.e i))
  have hy (a : A) : D.T (a*y) = g a := D.represent f hf g a
  have c (i) : D.r y i = g (f i) := by rw [← hf,mul_comm,hy]
  rw [← hy x]
  change test D.T x y = _
  rw [D.expand]
  exact Finset.sum_congr rfl (fun i _ => by rw [c,test_apply,mul_comm])

/-- Compute the Casimir element under *every* additive test. Applying the
dual expansion to the first factor leaves a symmetric double sum. -/
theorem casimir (g : A →+ Bit) :
    g (∑ i, D.e i*f i) = g ((lift f (fun i => D.T (D.e i ^ 2))) ^ 2) := by
  let q := fun i j => D.T (D.e i * D.e j) * g (f i * f j)
  have hq (i j) : q i j = q j i := by
    unfold q
    rw [mul_comm (D.e i),mul_comm (f i)]
  have row (i) : g (D.e i*f i) = ∑ j, q i j := by
    rw [mul_comm]
    exact D.expandDual f hf (test g (f i)) (D.e i)
  rw [map_sum]
  simp only [row]
  rw [diagonal _ q hq]
  change _ = squares g (lift f _)
  rw [evalLift]
  simp only [q,squares,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sq]

theorem lawWithDual :
    ∃ w : A, (∀ x, D.T (x^2) = D.T (x*w)) ∧
      (∀ g : A →+ Bit, g (∑ i, D.e i * f i) = g (w^2)) ∧
      ∀ k, D.T (k*w^2) = ∑ i, D.r (k*D.e i) i := by
  let w := lift f (fun i => D.T (D.e i^2))
  refine ⟨w,fun x => (D.represent f hf (squares D.T) x).symm,D.casimir f hf,?_⟩
  intro k
  change test D.T k (w^2) = _
  rw [← D.casimir f hf (test D.T k),map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [test_apply,← mul_assoc,hf])

omit hf in
theorem law :
    ∃ w : A, (∀ x, D.T (x^2) = D.T (x*w)) ∧
      ∀ k, D.T (k*w^2) = ∑ i, D.r (k*D.e i) i := by
  obtain ⟨v,hv⟩ := D.dual
  obtain ⟨w,hc,_,ht⟩ := D.lawWithDual v hv
  exact ⟨w,hc,ht⟩

end Data

omit [Fintype ι] in
/-- Additive tests on Bit vector spaces automatically respect their scalars. -/
theorem scalar [Algebra Bit A] (g : A →+ Bit) (c : Bit) (x : A) :
    g (c • x) = c * g x := by
  rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) c with h | h <;> simp [h]

section OverBit
variable [Algebra Bit A] (b : Module.Basis ι Bit A) (T : A →+ Bit)
  (hp : ∀ x, (∀ y, T (x*y) = 0) → x = 0)

noncomputable def bitData : Data A ι where
  e := b
  r := b.equivFun
  T := T
  onto := b.equivFun.surjective
  expand g x := by
    conv_lhs => rw [← b.sum_repr x,map_sum]
    exact Finset.sum_congr rfl (fun i _ => scalar g _ _)
  sep x y h := by
    have z := hp (x-y) (fun w => by rw [sub_mul,map_sub,h,sub_self])
    rw [sub_eq_zero.mp z]

include hp in
theorem bitBasis :
    ∃ (f : ι → A) (w : A),
      (∀ x i, T (x*f i) = b.repr x i) ∧
      (∀ x : A, x = ∑ i, T (x*b i) • f i) ∧
      w = ∑ i, T (b i ^ 2) • f i ∧
      (∀ x, T (x^2) = T (x*w)) ∧
      (∑ i, b i*f i) = w^2 ∧
      ∀ k, T (k*w^2) = Algebra.trace Bit A k := by
  classical
  let D := bitData b T hp
  obtain ⟨f,hf⟩ := D.dual
  let w := lift f (fun i => T (b i ^ 2))
  have extT (x y : A) (h : ∀ z, T (z*x) = T (z*y)) : x = y := by
    apply sub_eq_zero.mp
    apply hp
    intro z
    rw [mul_comm (x-y) z, mul_sub,map_sub,h,sub_self]
  have hc (g : A →+ Bit) : g (∑ i, b i*f i) = g (w^2) := D.casimir f hf g
  refine ⟨f,w,hf,?_,?_,fun x => (D.represent f hf (squares T) x).symm,?_,?_⟩
  · intro x
    apply extT
    intro z
    change test T z x = test T z _
    rw [D.expandDual f hf (test T z) x,map_sum]
    exact Finset.sum_congr rfl (fun i _ => (scalar (test T z) _ _).symm)
  · apply extT
    intro z
    change test T z (lift f _) = test T z _
    rw [evalLift,map_sum]
    exact Finset.sum_congr rfl (fun i _ => (scalar (test T z) _ _).symm)
  · exact extT _ _ (fun z => hc (test T z))
  · intro k
    change test T k (w^2) = _
    rw [← hc,map_sum,Algebra.trace_eq_matrix_trace b,Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [test_apply,← mul_assoc,Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul]
    exact hf _ _

include hp in
theorem finiteLaw [FiniteDimensional Bit A] :
    ∃ w : A, (∀ x, T (x^2) = T (x*w)) ∧ ∀ k, T (k*w^2) = Algebra.trace Bit A k := by
  obtain ⟨_,w,_,_,_,h,_,ht⟩ := bitBasis (Module.finBasis Bit A) T hp
  exact ⟨w,h,ht⟩

end OverBit

section Integral
variable (b : Module.Basis ι ℤ A)

noncomputable def red (x : A) (i : ι) : Bit := (b.equivFun x i : ℤ)

theorem redOnto : Function.Surjective (red b) := by
  intro v
  refine ⟨b.equivFun.symm (fun i => ((v i).val : ℤ)),?_⟩
  funext i
  rw [red,LinearEquiv.apply_symm_apply]
  simp

theorem redKer (x : A) : red b x = 0 ↔ (2 : A) ∣ x := by
  constructor
  · intro h
    have hd (i) : (2 : ℤ) ∣ b.equivFun x i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun h i)
    choose v hv using hd
    refine ⟨b.equivFun.symm v,b.equivFun.injective ?_⟩
    rw [two_mul,map_add,LinearEquiv.apply_symm_apply]
    funext i
    rw [Pi.add_apply,hv,two_mul]
  · rintro ⟨z,rfl⟩
    funext i
    rw [red,two_mul,map_add,Pi.add_apply,Int.cast_add,bit_double,Pi.zero_apply]

theorem redExpand (g : A →+ Bit) (x : A) :
    g x = ∑ i, red b x i * g (b i) := by
  conv_lhs => rw [← b.sum_repr x,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,zsmul_eq_mul]
  rfl

theorem descent (g : A →+ Bit) {x y : A} (h : red b x = red b y) : g x = g y := by
  rw [redExpand b g x,redExpand b g y,h]

theorem redSep (T : A →+ Bit) (hp : ∀ x, (∀ z, T (x*z) = 0) → (2 : A) ∣ x)
    (x y : A) (h : ∀ z, T (x*z) = T (y*z)) : red b x = red b y := by
  have a := hp (x-y) (fun z => by rw [sub_mul,map_sub,h,sub_self])
  have e := (redKer b (x-y)).mpr a
  funext i
  have c := congrFun e i
  rw [red,map_sub,Pi.sub_apply,Int.cast_sub,Pi.zero_apply] at c
  exact sub_eq_zero.mp c

/-- Every column of multiplication commutes with reduction in this basis. -/
theorem mulEntry [DecidableEq ι] (k : A) (i j : ι) :
    ((Algebra.leftMulMatrix b k i j : ℤ) : Bit) = red b (k*b j) i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

/-- Thus the integer matrix reduced entry by entry acts on all bit
coordinates as multiplication, and every bit vector occurs by redOnto. -/
theorem mulCoordinates [DecidableEq ι] (k x : A) (i : ι) :
    red b (k*x) i = ∑ j, ((Algebra.leftMulMatrix b k i j : ℤ) : Bit) * red b x j := by
  let g := (Int.castRingHom Bit).toAddMonoidHom.comp (b.coord i).toAddMonoidHom
  change test g k x = _
  rw [redExpand b (test g k) x]
  exact Finset.sum_congr rfl (fun j _ => by rw [mulEntry,mul_comm]; rfl)

theorem traceReduction (k : A) :
    ((Algebra.trace ℤ A k : ℤ) : Bit) = ∑ i, red b (k*b i) i := by
  classical
  rw [Algebra.trace_eq_matrix_trace b,Matrix.trace,Int.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => mulEntry b k i i)

include b in
theorem integralLaw (T : A →+ Bit)
    (hp : ∀ x, (∀ z, T (x*z) = 0) → (2 : A) ∣ x) :
    ∃ w : A, (∀ x, T (x^2) = T (x*w)) ∧
      ∀ k, T (k*w^2) = ((Algebra.trace ℤ A k : ℤ) : Bit) := by
  let D : Data A ι := ⟨b,red b,T,redOnto b,redExpand b,redSep b T hp⟩
  obtain ⟨w,hw,hk⟩ := D.law
  exact ⟨w,hw,fun k => (hk k).trans (traceReduction b k).symm⟩

end Integral
end Coordinates

theorem pairingTrace : PairingTrace := by
  intro F _ _ t hp
  exact Coordinates.integralLaw (Module.finBasis ℤ (𝓞 F)) (Decomposition.traceBit t) hp

end R09Pairing83
#check R09Pairing83.Coordinates.evalLift
#print R09Pairing83.Coordinates.evalLift
#print axioms R09Pairing83.Coordinates.evalLift
#check R09Pairing83.Coordinates.squares
#print R09Pairing83.Coordinates.squares
#print axioms R09Pairing83.Coordinates.squares
#check R09Pairing83.Coordinates.diagonal
#print R09Pairing83.Coordinates.diagonal
#print axioms R09Pairing83.Coordinates.diagonal
#check R09Pairing83.Coordinates.Data.dual
#print R09Pairing83.Coordinates.Data.dual
#print axioms R09Pairing83.Coordinates.Data.dual
#check R09Pairing83.Coordinates.Data.represent
#print R09Pairing83.Coordinates.Data.represent
#print axioms R09Pairing83.Coordinates.Data.represent
#check R09Pairing83.Coordinates.Data.expandDual
#print R09Pairing83.Coordinates.Data.expandDual
#print axioms R09Pairing83.Coordinates.Data.expandDual
#check R09Pairing83.Coordinates.Data.casimir
#print R09Pairing83.Coordinates.Data.casimir
#print axioms R09Pairing83.Coordinates.Data.casimir
#check R09Pairing83.Coordinates.Data.lawWithDual
#print R09Pairing83.Coordinates.Data.lawWithDual
#print axioms R09Pairing83.Coordinates.Data.lawWithDual
#check R09Pairing83.Coordinates.Data.law
#print R09Pairing83.Coordinates.Data.law
#print axioms R09Pairing83.Coordinates.Data.law
#check R09Pairing83.Coordinates.scalar
#print R09Pairing83.Coordinates.scalar
#print axioms R09Pairing83.Coordinates.scalar
#check R09Pairing83.Coordinates.bitData
#print R09Pairing83.Coordinates.bitData
#print axioms R09Pairing83.Coordinates.bitData
#check R09Pairing83.Coordinates.bitBasis
#print R09Pairing83.Coordinates.bitBasis
#print axioms R09Pairing83.Coordinates.bitBasis
#check R09Pairing83.Coordinates.finiteLaw
#print R09Pairing83.Coordinates.finiteLaw
#print axioms R09Pairing83.Coordinates.finiteLaw
#check R09Pairing83.Coordinates.redOnto
#print R09Pairing83.Coordinates.redOnto
#print axioms R09Pairing83.Coordinates.redOnto
#check R09Pairing83.Coordinates.redKer
#print R09Pairing83.Coordinates.redKer
#print axioms R09Pairing83.Coordinates.redKer
#check R09Pairing83.Coordinates.redExpand
#print R09Pairing83.Coordinates.redExpand
#print axioms R09Pairing83.Coordinates.redExpand
#check R09Pairing83.Coordinates.descent
#print R09Pairing83.Coordinates.descent
#print axioms R09Pairing83.Coordinates.descent
#check R09Pairing83.Coordinates.redSep
#print R09Pairing83.Coordinates.redSep
#print axioms R09Pairing83.Coordinates.redSep
#check R09Pairing83.Coordinates.mulEntry
#print R09Pairing83.Coordinates.mulEntry
#print axioms R09Pairing83.Coordinates.mulEntry
#check R09Pairing83.Coordinates.mulCoordinates
#print R09Pairing83.Coordinates.mulCoordinates
#print axioms R09Pairing83.Coordinates.mulCoordinates
#check R09Pairing83.Coordinates.traceReduction
#print R09Pairing83.Coordinates.traceReduction
#print axioms R09Pairing83.Coordinates.traceReduction
#check R09Pairing83.Coordinates.integralLaw
#print R09Pairing83.Coordinates.integralLaw
#print axioms R09Pairing83.Coordinates.integralLaw
#check R09Pairing83.pairingTrace
#print R09Pairing83.pairingTrace
#print axioms R09Pairing83.pairingTrace
