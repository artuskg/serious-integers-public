import R27Sector65Primes

/-! The component input is a factorization for each fibre and *orders*.
No chosen bad level or ordering, uniqueness, multiplicity-one assumption,
rational form of the factors or exclusion of a Galois action is in the input. -/
noncomputable section
namespace R27Sector65
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open PolynomialValues.Arithmetic.Deduction.BinaryValues
set_option maxHeartbeats 1800000
abbrev L := AlgebraicClosure ℚ

theorem excludeSplit {s t : ℝ} {f : R} (hs : s < t) (arc : ArcPair s t (liftRat f))
    {v w : R} {β c : ℚ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (e : f = product β c v w m n) (hv : Prime (extend L v)) (hw : Prime (extend L w)) :
    False := by
  have p := (primeLevel hs arc β).irreducible
  have fact : f - MvPolynomial.C β = MvPolynomial.C c * v^m * w^n := by
    rw [e,product,add_sub_cancel_left]
  have base {a : R} (ha : Prime (extend L a)) {i : ℕ} (pos : 0 < i) :
      ¬ IsUnit (a^i) := fun h => ha.not_isUnit ((isUnit_pow_iff pos.ne').mp h |>.map _)
  rcases p.isUnit_or_isUnit fact with h|h
  · exact base hv hm (isUnit_of_dvd_unit (dvd_mul_left _ _) h)
  exact base hw hn h

theorem nonSplit {s t : ℝ} {f : R} (hs : s < t) (arc : ArcPair s t (liftRat f)) :
    ¬ ∃ (v w : R) (β c : ℚ), c ≠ 0 ∧ f = product β c v w 1 1 ∧
      Prime (extend L v) ∧ Prime (extend L w) ∧ ¬Associated (extend L v) (extend L w) := by
  rintro ⟨v,w,β,c,_,e,p,q,_⟩
  exact excludeSplit hs arc one_pos one_pos e p q

structure ComponentsOver (f : R) {I : Type} (D : Orders I L) where
  factor : I → PlaneL L
  prime : ∀ i, Prime (factor i)
  distinct : ∀ i j, j ≠ i → ¬Associated (factor i) (factor j)
  support : L → Finset I
  member : ∀ a i, i ∈ support a ↔ D.base i = a
  productAt : ∀ a, Associated (∏ i ∈ support a, (factor i)^(D.mult i))
    (extend L f - MvPolynomial.C a)

variable {I : Type} {f : R} {D : Orders I L}

theorem uniqueSupport (C : ComponentsOver f D) :
    ∃ (b : L) (m n : ℕ), 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ doubleSupport f b m n ∧
      (∀ a : L, a ≠ b → Prime (extend L f - MvPolynomial.C a)) := by
  classical
  obtain ⟨i,j,ne,hj,cop,two,other⟩ := vertical D
  have atPair : C.support (D.base i) = {i,j} := by
    ext k
    rw [C.member,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨two k,fun e => e.elim (fun eq => congrArg D.base eq)
      (fun eq => (congrArg D.base eq).trans hj)⟩
  have pair := C.productAt (D.base i)
  rw [atPair,Finset.prod_pair ne.symm] at pair
  refine ⟨D.base i,D.mult i,D.mult j,D.pos i,D.pos j,cop,
    ⟨_,_,C.prime i,C.prime j,C.distinct i j ne,pair⟩,?_⟩
  intro a ha
  have p := C.productAt a
  by_cases h : (C.support a).Nonempty
  · obtain ⟨k,hk⟩ := h
    have ke := (C.member _ _).mp hk
    obtain ⟨one,uniq⟩ := other k (ke.trans_ne ha)
    have only : C.support a = {k} := by
      ext l
      rw [C.member,Finset.mem_singleton]
      exact ⟨fun e => uniq l (e.trans ke.symm),fun e => e ▸ ke⟩
    rw [only,Finset.prod_singleton,one,pow_one] at p
    exact p.prime (C.prime k)
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.prod_empty] at p
  obtain ⟨c,_,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp
    (p.isUnit_iff.mp isUnit_one)
  have eq : extend L f = MvPolynomial.C (c+a) := by
    rw [map_add]; exact sub_eq_iff_eq_add.mp e
  have u : IsUnit (extend L f - MvPolynomial.C (D.base i)) := by
    rw [eq,← map_sub]
    have nz : c+a-D.base i ≠ 0 := fun z => pair.ne_zero_iff.mp
      (mul_ne_zero (pow_ne_zero _ (C.prime i).ne_zero) (pow_ne_zero _ (C.prime j).ne_zero))
      (by rw [eq,← map_sub,z,map_zero])
    exact (isUnit_iff_ne_zero.mpr nz).map _
  have unit := isUnit_of_dvd_unit (dvd_mul_right _ _) (pair.isUnit_iff.mpr u)
  exact ((C.prime i).not_isUnit ((isUnit_pow_iff (D.pos i).ne').mp unit)).elim

theorem uniqueValue {a b : L} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (away : ∀ x : L, x ≠ b → Prime (extend L f - MvPolynomial.C x))
    (h : doubleSupport f a m n) : a = b := by
  by_contra ne
  obtain ⟨A,B,p,q,_,assoc⟩ := h
  have pr := assoc.symm.prime (away a ne)
  rcases pr.irreducible.isUnit_or_isUnit rfl with u|u
  · exact p.not_isUnit ((isUnit_pow_iff hm.ne').mp u)
  exact q.not_isUnit ((isUnit_pow_iff hn.ne').mp u)

/-- Prove uniqueness and multiplicity one before using the marked consumer. -/
theorem twoOfOrders {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (C : ComponentsOver f D) : Two f := by
  obtain ⟨b,m,n,hm,hn,cop,pair,away⟩ := uniqueSupport C
  have u : ∀ a : L, doubleSupport f a m n → a = b :=
    fun _ => uniqueValue hm hn away
  have eq : m = n := by
    rcases supportDescent (notConstant arc) hm hn pair u with ⟨v,w,β,c,_,e,p,q,_⟩|swap
    · exact (excludeSplit hs arc hm hn e p q).elim
    exact swap.1
  subst n
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] at cop
  subst m
  exact ⟨⟨b,pair,u⟩,nonSplit hs arc⟩

def Vertical (f : R) : Prop :=
  ∃ (I B : Type) (_ : AddCommGroup B) (D : Readings I L B), Nonempty (ComponentsOver f (orders D))

theorem twoOfVertical {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (h : Vertical f) : Two f := by
  obtain ⟨_,_,_,_,⟨C⟩⟩ := h
  exact twoOfOrders hs arc C

theorem noVertical {s t : ℝ} (hs : s < t) (ns : ¬SingleParameter (cone s t) (value (liftRat f)))
    (arc : ArcPair s t (liftRat f)) : ¬ Vertical f :=
  fun h => sectorExchange arc (exchanged (domainRegular f _ ns) (twoOfVertical hs arc h))

end R27Sector65
