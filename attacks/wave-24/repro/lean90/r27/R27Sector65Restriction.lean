import R27Sector65Primes
import R27Terminal63

/-! Specialization inside the actual adjoint spaces. Reduction uses the smallest
degree present, not arbitrary extensions of a generic section to the surface. -/
noncomputable section
namespace R27Sector65
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {f : R} (Y : Seat59.Fixed f)

abbrev Sec (m : ℕ) := Γ(tensorPow Y.bundle m,⊤)
abbrev read (m : ℕ) (u : Sec Y m) : R := Y.C.E.read m u
abbrev levelIdeal := Ideal.span ({f - (Y.r : R)} : Set R)
abbrev closedMap := Ideal.Quotient.mk (levelIdeal Y)
abbrev genericRead (m : ℕ) (u : Sec Y m) := j f (read Y m u)
abbrev closedRead (m : ℕ) (u : Sec Y m) := closedMap Y (read Y m u)

theorem faithfulGeneric (m : ℕ) : Function.Injective (genericRead Y m) :=
  (j_injective f).comp (Y.C.E.inject m)

theorem closedKernel (m : ℕ) (u : Sec Y m) :
    closedRead Y m u = 0 ↔ f - (Y.r:R) ∣ read Y m u :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def GenericPair : Prop :=
  ∃ (m : ℕ) (u v : Sec Y m), read Y m v ≠ 0 ∧
    ∀ c : E f, genericRead Y m u ≠ scalar f c * genericRead Y m v

def Kernel : Prop :=
  ∃ (a : ℕ) (H : R), 0 < a ∧ H ≠ 0 ∧ (f - (Y.r:R))*H ∈ Y.adj.W a

def Simultaneous : Prop :=
  ∃ (m : ℕ) (k u v : Sec Y m), 0 < m ∧
    genericRead Y m k ≠ 0 ∧ closedRead Y m k = 0 ∧ closedRead Y m v ≠ 0 ∧
    (∀ c : ℚ, closedRead Y m u ≠ closedMap Y (MvPolynomial.C c) * closedRead Y m v) ∧
    ∀ c : E f, genericRead Y m u ≠ scalar f c * genericRead Y m v

theorem divide {m : ℕ} {P : R} (h : (f - (Y.r:R)) * P ∈ Y.adj.W m) :
    P ∈ Y.adj.W m := by
  apply (Y.adj.regular _ _).mpr
  intro i
  have v := (Y.adj.regular _ _).mp h i
  rw [map_mul,mul_assoc] at v
  have e := (Y.adj.R i).mul_mem (Y.adj.inverse i) v
  rwa [inv_mul_cancel_left₀ (Seat59.inc_ne Y.genuine)] at e

theorem degreeDrop (hd : 0 < f.totalDegree) {P : R} (p : P ≠ 0) :
    P.totalDegree < ((f - (Y.r:R))*P).totalDegree := by
  rw [MvPolynomial.totalDegree_mul_of_isDomain Y.genuine p,R27Terminal63.degreeShift]
  omega

private theorem minimal (T : R → Prop) (h : ∃ P, T P) :
    ∃ Q, T Q ∧ ∀ P, T P → Q.totalDegree ≤ P.totalDegree := by
  classical
  have ex : ∃ d : ℕ, ∃ P, T P ∧ P.totalDegree = d := by
    obtain ⟨P,p⟩ := h
    exact ⟨_,P,p,rfl⟩
  obtain ⟨Q,q,e⟩ := Nat.find_spec ex
  exact ⟨Q,q,fun P p => e.le.trans (Nat.find_min' ex ⟨P,p,rfl⟩)⟩

theorem primitiveKernel (hd : 0 < f.totalDegree) (h : Kernel Y) :
    ∃ (a : ℕ) (H : R), 0 < a ∧ H ∈ Y.adj.W a ∧ (f - (Y.r:R))*H ∈ Y.adj.W a ∧
      ¬ f - (Y.r:R) ∣ H := by
  obtain ⟨a,U,ha,hu,w⟩ := h
  obtain ⟨H,⟨n,k⟩,le⟩ := minimal (fun H => H ≠ 0 ∧ (f - (Y.r:R))*H ∈ Y.adj.W a) ⟨U,hu,w⟩
  refine ⟨a,H,ha,divide Y k,k,?_⟩
  rintro ⟨V,eq⟩
  have nz : V ≠ 0 := fun e => n (by rw [eq,e,mul_zero])
  have lt := degreeDrop Y hd nz
  rw [← eq] at lt
  exact lt.not_ge (le V ⟨nz,eq ▸ divide Y k⟩)

private def outside {f : R} (Q P : R) : Prop := ∀ c : E f, j f P ≠ scalar f c * j f Q

theorem specialize (hd : 0 < f.totalDegree) (h : GenericPair Y) :
    ∃ (m : ℕ) (P Q : R), P ∈ Y.adj.W m ∧ Q ∈ Y.adj.W m ∧ ¬ f - (Y.r:R) ∣ Q ∧
      ∀ c : ℚ, ¬ f - (Y.r:R) ∣ P - MvPolynomial.C c * Q := by
  classical
  obtain ⟨m,u,v,vn,trans⟩ := h
  have readMem (w : Sec Y m) : read Y m w ∈ Y.adj.W m := ⟨w,rfl⟩
  obtain ⟨Q,⟨q,nq⟩,least⟩ := minimal (fun Q => Q ∈ Y.adj.W m ∧ Q ≠ 0)
    ⟨_,readMem v,vn⟩
  have survives : ¬ f - (Y.r:R) ∣ Q := by
    rintro ⟨U,eq⟩
    have nz : U ≠ 0 := fun e => nq (by rw [eq,e,mul_zero])
    have lt := degreeDrop Y hd nz
    rw [← eq] at lt
    exact lt.not_ge (least U ⟨divide Y (eq ▸ q),nz⟩)
  have ex : ∃ P, P ∈ Y.adj.W m ∧ outside (f := f) Q P := by
    by_contra! fail
    have repr (w : Sec Y m) : ∃ c : E f, genericRead Y m w = scalar f c * j f Q := by
      by_contra! bad
      exact fail _ (readMem w) bad
    obtain ⟨a,ea⟩ := repr u
    obtain ⟨b,eb⟩ := repr v
    have bn : b ≠ 0 := fun e => vn (j_injective f (by
      change genericRead Y m v = j f 0
      rw [eb,e,map_zero,zero_mul,map_zero]))
    apply trans (a / b)
    rw [ea,eb,← mul_assoc,← map_mul,div_mul_cancel₀ _ bn]
  obtain ⟨P,⟨p,np⟩,small⟩ := minimal _ ex
  refine ⟨m,P,Q,p,q,survives,fun c dv => ?_⟩
  obtain ⟨H,eq⟩ := dv
  have diff : outside (f := f) Q H := by
    intro a ea
    let t := param f (Polynomial.X - Polynomial.C (Y.r:ℚ))
    have ht : scalar f t = j f (f-(Y.r:R)) := by simp [t,commute]
    apply np (t*a + param f (Polynomial.C c))
    rw [sub_eq_iff_eq_add.mp eq,map_add,map_mul,map_mul,ea,map_add,map_mul,ht,commute,baseC]
    ring
  have hn : H ≠ 0 := fun e => diff 0 (by rw [e,map_zero,map_zero,zero_mul])
  have hm : H ∈ Y.adj.W m := by
    apply divide
    rw [← eq,← MvPolynomial.smul_eq_C_mul]
    exact (Y.adj.W m).sub_mem p ((Y.adj.W m).smul_mem c q)
  have pn : P ≠ 0 := fun e => np 0 (by rw [e,map_zero,map_zero,zero_mul])
  have deg := least P ⟨p,pn⟩
  have bound : (P-MvPolynomial.C c*Q).totalDegree ≤ P.totalDegree := by
    rw [sub_eq_add_neg,← neg_mul,← map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le le_rfl
      ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using deg)))
  rw [eq] at bound
  exact (degreeDrop Y hd hn).not_ge (bound.trans (small H ⟨hm,diff⟩))


/-- Either no section occurs in a power, or all its sections come from
polynomial multiples of one primitive section in the parameter alone. -/
def Composed : Prop :=
  ∀ m : ℕ, (∀ P ∈ Y.adj.W m, P = 0) ∨
    ∃ Q ∈ Y.adj.W m, ¬ f - (Y.r:R) ∣ Q ∧
      ∀ P ∈ Y.adj.W m, ∃ p : Polynomial ℚ, P = atBase f p * Q

theorem genericConstant {P Q : R} (q : Q ≠ 0)
    (h : ∃ a : E f, j f P = scalar f a * j f Q) :
    inc P / inc Q ∈ IntermediateField.adjoin ℚ {inc f} := by
  obtain ⟨a,e⟩ := h
  have he := congrArg (toField f) e
  rw [toField_j,map_mul,toField_j] at he
  have ec : toField f (scalar f a) = a.val := (toField f).commutes a
  rw [ec] at he
  rw [(div_eq_iff ((map_ne_zero_iff _ inc_injective).mpr q)).mpr he]
  exact a.property

theorem composedOfRankOne (hd : 0 < f.totalDegree) (h : ¬ GenericPair Y) : Composed Y := by
  classical
  intro m
  by_cases z : ∀ P ∈ Y.adj.W m, P = 0
  · exact Or.inl z
  right
  push Not at z
  obtain ⟨Q,⟨q,nq⟩,least⟩ := minimal (fun Q => Q ∈ Y.adj.W m ∧ Q ≠ 0) z
  have survives : ¬ f - (Y.r:R) ∣ Q := by
    rintro ⟨U,eq⟩
    have nz : U ≠ 0 := fun e => nq (by rw [eq,e,mul_zero])
    have lt := degreeDrop Y hd nz
    rw [← eq] at lt
    exact lt.not_ge (least U ⟨divide Y (eq ▸ q),nz⟩)
  refine ⟨Q,q,survives,?_⟩
  have nc (c : ℚ) : f ≠ MvPolynomial.C c := fun e => by simp [e] at hd
  by_contra! fail
  obtain ⟨P,⟨p,np⟩,small⟩ := minimal (fun P => P ∈ Y.adj.W m ∧
    ∀ a : Polynomial ℚ, P ≠ atBase f a * Q) fail
  have r : ∃ a : E f, j f P = scalar f a * j f Q := by
    by_contra! bad
    obtain ⟨u,rfl⟩ := p
    obtain ⟨v,rfl⟩ := q
    exact h ⟨m,u,v,nq,bad⟩
  obtain ⟨c,dv⟩ := constantRestriction (nonconstant nc) nq (genericConstant nq r) Y.r
    (by simpa using survives)
  rw [map_natCast] at dv
  obtain ⟨H,eq⟩ := dv
  have failH (a : Polynomial ℚ) : H ≠ atBase f a * Q := by
    intro he
    apply np ((Polynomial.X - Polynomial.C (Y.r:ℚ))*a + Polynomial.C c)
    rw [sub_eq_iff_eq_add.mp eq,he,map_add,map_mul,map_sub,baseC,baseC,baseX,
      map_natCast,add_mul,mul_assoc]
  have hm : H ∈ Y.adj.W m := by
    apply divide
    rw [← eq,← MvPolynomial.smul_eq_C_mul]
    exact (Y.adj.W m).sub_mem p ((Y.adj.W m).smul_mem c q)
  have hn : H ≠ 0 := fun e => failH 0 (by rw [e,map_zero,zero_mul])
  have pn : P ≠ 0 := fun e => np 0 (by rw [e,map_zero,zero_mul])
  have deg := least P ⟨p,pn⟩
  have bound : (P-MvPolynomial.C c*Q).totalDegree ≤ P.totalDegree := by
    rw [sub_eq_add_neg,← neg_mul,← map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le le_rfl
      ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using deg)))
  rw [eq] at bound
  exact (degreeDrop Y hd hn).not_ge (bound.trans (small H ⟨hm,failH⟩))

theorem rankOneOfComposed (h : Composed Y) : ¬ GenericPair Y := by
  rintro ⟨m,u,v,nv,ind⟩
  have u' : read Y m u ∈ Y.adj.W m := ⟨u,rfl⟩
  have v' : read Y m v ∈ Y.adj.W m := ⟨v,rfl⟩
  obtain ⟨Q,_,_,all⟩ := (h m).resolve_left fun z => nv (z _ v')
  obtain ⟨a,ha⟩ := all _ u'
  obtain ⟨b,hb⟩ := all _ v'
  have nb : param f b ≠ 0 := by
    intro e
    apply nv
    apply j_injective f
    rw [hb,map_mul,← commute,e,map_zero,zero_mul,map_zero]
  apply ind (param f a / param f b)
  unfold genericRead
  rw [ha,hb,map_mul,map_mul,← commute,← commute,← mul_assoc,← map_mul,div_mul_cancel₀ _ nb]

theorem synchronize {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f))
    (hd : 0 < f.totalDegree) (ker : Kernel Y) (pair : GenericPair Y) :
    RestrictionData Y.adj ∧ Simultaneous Y := by
  obtain ⟨a,H,ha,h,k,nh⟩ := primitiveKernel Y hd ker
  obtain ⟨b,P,Q,p,q,nq,d⟩ := specialize Y hd pair
  have prime : Prime (f - (Y.r:R)) := by simpa using primeLevel hs arc Y.r
  have v : ¬ f - (Y.r:R) ∣ H*Q := fun dv => (prime.dvd_or_dvd dv).elim nh nq
  have u (c : ℚ) : ¬ f - (Y.r:R) ∣ H*P - MvPolynomial.C c*(H*Q) := by
    rw [show H*P - MvPolynomial.C c*(H*Q) = H*(P-MvPolynomial.C c*Q) by ring]
    exact fun dv => (prime.dvd_or_dvd dv).elim nh (d c)
  have loss : (f-(Y.r:R))*(H*Q) ∈ Y.adj.W (a+b) := by
    rw [← mul_assoc]; exact Y.adj.multiply k q
  have l := Y.adj.multiply h p
  have r := Y.adj.multiply h q
  have nv : H*Q ≠ 0 := fun e => v (by rw [e]; exact dvd_zero _)
  have nm : 0 < a+b := by omega
  refine ⟨⟨a+b,a+b,H*Q,H*P,H*Q,nm,nv,loss,l,r,v,u⟩,?_⟩
  obtain ⟨k',ek⟩ := loss
  obtain ⟨u',eu⟩ := l
  obtain ⟨v',ev⟩ := r
  change read Y _ k' = _ at ek
  change read Y _ u' = _ at eu
  change read Y _ v' = _ at ev
  refine ⟨a+b,k',u',v',nm,?_,(closedKernel Y _ _).mpr (ek.symm ▸ dvd_mul_right _ _),
    fun e => v (ev ▸ (closedKernel Y _ _).mp e),?_,?_⟩
  · unfold genericRead
    rw [ek]
    exact (map_ne_zero_iff _ (j_injective f)).mpr (mul_ne_zero Y.genuine nv)
  · intro c e
    apply u c
    rw [← eu,← ev]
    refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    rw [map_sub,map_mul,sub_eq_zero]
    exact e
  intro c eq
  have tr := nonconstant (notConstant arc)
  unfold genericRead at eq
  rw [eu,ev] at eq
  have base := genericConstant (f := f) nv ⟨c,eq⟩
  obtain ⟨c',hc⟩ := constantRestriction tr nv base Y.r (by simpa using v)
  exact u c' (by simpa using hc)

end R27Sector65
