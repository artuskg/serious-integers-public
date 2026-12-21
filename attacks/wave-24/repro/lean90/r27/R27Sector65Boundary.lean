import R27Sector65Restriction

/-! A condition on the fixed components of the series along pole divisors.
Each pole can use its own section and power. No positivity at other components
is needed beyond membership in the series. -/
noncomputable section
namespace R27Sector65
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
set_option maxHeartbeats 2000000
variable {f : R} (Y : Seat59.Fixed f)

def PoleSupply : Prop :=
  ∀ i, (Y.D.v i).v (inc (f-(Y.r:R))) < 0 →
    ∃ (m : ℕ) (Q : R), 0 < m ∧ Q ≠ 0 ∧ Q ∈ Y.adj.W m ∧
      (inc Q * Y.C.a i^m = 0 ∨ 0 < (Y.D.v i).v (inc Q * Y.C.a i^m))

private def Clears (m : ℕ) (H : R) (i : Y.D.I) : Prop :=
  inc (f-(Y.r:R)) * (inc H * Y.C.a i^m) ∈ (Y.D.v i).R

private theorem localPower (supply : PoleSupply Y) (i : Y.D.I)
    (neg : (Y.D.v i).v (inc (f-(Y.r:R))) < 0) :
    ∃ (m : ℕ) (H : R), 0 < m ∧ H ≠ 0 ∧ H ∈ Y.adj.W m ∧ Clears Y m H i := by
  obtain ⟨m,H,hm,nh,h,p⟩ := supply i neg
  let d := Y.D.v i
  let g := inc (f-(Y.r:R))
  let z := inc H * Y.C.a i ^ m
  let n := (-d.v g).toNat + 1
  have pos : 0 < n := Nat.succ_pos _
  refine ⟨m*n,H^n,Nat.mul_pos hm pos,pow_ne_zero _ nh,Y.adj.raise h _,?_⟩
  unfold Clears
  rw [map_pow,pow_mul,← mul_pow]
  change g * z^n ∈ d.R
  by_cases nz : z = 0
  · rw [nz,zero_pow pos.ne',mul_zero]; exact d.R.zero_mem
  apply (d.regular _).mpr
  right
  rw [d.product (Seat59.inc_ne Y.genuine) (pow_ne_zero _ nz),d.power nz]
  change 0 ≤ d.v g + (n:ℤ)*d.v z
  have le : (1:ℤ) ≤ d.v z := p.resolve_left nz
  have hmul := mul_le_mul_of_nonneg_left le (Int.natCast_nonneg n)
  have low : -(d.v g) < (n:ℤ) := by unfold n; omega
  omega

private theorem joint (supply : PoleSupply Y) (hd : 0 < f.totalDegree) (T : Finset Y.D.I) :
    ∃ (m : ℕ) (H : R), 0 < m ∧ H ≠ 0 ∧ H ∈ Y.adj.W m ∧ ∀ i ∈ T, Clears Y m H i := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have neg : (Y.D.v Y.D.old).v (inc (f-(Y.r:R))) < 0 := by
      rw [Y.D.degree _ Y.genuine,R27Terminal63.degreeShift]
      omega
    obtain ⟨m,H,hm,n,h,_⟩ := localPower Y supply _ neg
    exact ⟨m,H,hm,n,h,fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i T _ ih =>
    obtain ⟨m,H,hm,n,h,all⟩ := ih
    by_cases neg : (Y.D.v i).v (inc (f-(Y.r:R))) < 0
    · obtain ⟨a,B,_,nb,b,p⟩ := localPower Y supply _ neg
      refine ⟨m+a,H*B,by omega,mul_ne_zero n nb,Y.adj.multiply h b,?_⟩
      intro k hk
      unfold Clears
      rw [map_mul,pow_add,mul_mul_mul_comm (inc H)]
      rcases Finset.mem_insert.mp hk with rfl|mem
      · rw [mul_left_comm]
        exact mul_mem ((Y.adj.regular _ _).mp h _) p
      rw [← mul_assoc]
      exact mul_mem (all k mem) ((Y.adj.regular _ _).mp b _)
    refine ⟨m,H,hm,n,h,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl|mem
    · exact mul_mem (((Y.D.v k).regular _).mpr (Or.inr (le_of_not_gt neg)))
        ((Y.adj.regular _ _).mp h k)
    exact all k mem

theorem poleCriterion (hd : 0 < f.totalDegree) : Kernel Y ↔ PoleSupply Y := by
  classical
  constructor
  · rintro ⟨m,H,hm,hn,h⟩ i neg
    refine ⟨m,H,hm,hn,divide Y h,?_⟩
    have val := (Y.C.E.image _ _).mp h i
    rw [map_mul,mul_assoc] at val
    by_cases nz : inc H * Y.C.a i ^ m = 0
    · exact Or.inl nz
    have ng := Seat59.inc_ne Y.genuine
    have bound := ((Y.D.v i).regular _).mp val |>.resolve_left (mul_ne_zero ng nz)
    rw [(Y.D.v i).product ng nz] at bound
    change (Y.D.v i).v (inc (f-(Y.r:R))) + (Y.D.v i).v (inc H * Y.C.a i ^ m) ≥ 0 at bound
    exact Or.inr (by omega)
  intro supply
  have := Y.D.fin
  let _ := Fintype.ofFinite Y.D.I
  obtain ⟨m,H,hm,n,_,all⟩ := joint Y supply hd Finset.univ
  refine ⟨m,H,hm,n,(Y.C.E.image _ _).mpr fun i => ?_⟩
  rw [map_mul,mul_assoc]
  exact all i (Finset.mem_univ _)

/-- A numerical branch. Allow vanishing boundary order when the pencil
and one fixed transverse coordinate both have no pole there. -/
def Margins : Prop :=
  ∃ x : Fin 2, ∀ i, Y.C.a i = 0 ∨
    0 < (Y.D.v i).v (Y.C.a i) ∨
    ((Y.D.v i).v (Y.C.a i) = 0 ∧ 0 ≤ (Y.D.v i).v (inc (f-(Y.r:R))) ∧
      0 ≤ (Y.D.v i).v (inc (MvPolynomial.X x)))

private theorem coordinateNotConstant (hd : 2 < f.totalDegree) (x : Fin 2) (c : ℚ) :
    ¬ f - (Y.r:R) ∣ MvPolynomial.X x - MvPolynomial.C c * (1:R) := by
  rw [mul_one]
  rintro ⟨A,e⟩
  have nz : A ≠ 0 := by
    intro h
    rw [h,mul_zero,sub_eq_zero] at e
    have := congrArg MvPolynomial.totalDegree e
    simp at this
  have le : (MvPolynomial.X x - MvPolynomial.C c : R).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg,← map_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  rw [e,MvPolynomial.totalDegree_mul_of_isDomain Y.genuine nz,R27Terminal63.degreeShift] at le
  omega

theorem numerical (hd : 2 < f.totalDegree) (h : Margins Y) :
    PoleSupply Y ∧ GenericPair Y := by
  classical
  obtain ⟨x,hx⟩ := h
  have fin := Y.D.fin
  let cost (i : Y.D.I) := (-(Y.D.v i).v (inc (MvPolynomial.X x))).toNat
  obtain ⟨n,le⟩ := (Set.finite_range cost).bddAbove
  let m := n+1
  have one : (1:R) ∈ Y.adj.W m := by
    refine (Y.C.E.image _ _).mpr fun i => ?_
    rw [map_one,one_mul]
    apply Subring.pow_mem
    apply ((Y.D.v i).regular _).mpr
    exact (hx i).imp_right fun k => k.elim LT.lt.le fun e => e.1.ge
  refine ⟨fun i neg => ⟨m,1,Nat.succ_pos _,one_ne_zero,one,?_⟩,?_⟩
  · rw [map_one,one_mul]
    by_cases nz : Y.C.a i = 0
    · exact Or.inl (by rw [nz,zero_pow (Nat.succ_ne_zero n)])
    have pos := ((hx i).resolve_left nz).resolve_right (fun e => neg.not_ge e.2.1)
    exact Or.inr (by rw [(Y.D.v i).power nz]; exact mul_pos (by unfold m; positivity) pos)
  have X : (MvPolynomial.X x : R) ∈ Y.adj.W m := by
    refine (Y.C.E.image _ _).mpr fun i => ?_
    by_cases nz : Y.C.a i = 0
    · rw [nz,zero_pow (Nat.succ_ne_zero n),mul_zero]; exact Subring.zero_mem _
    apply ((Y.D.v i).regular _).mpr
    right
    rw [(Y.D.v i).product (Seat59.inc_ne (MvPolynomial.X_ne_zero _)) (pow_ne_zero _ nz),
      (Y.D.v i).power nz]
    change 0 ≤ (Y.D.v i).v (inc (MvPolynomial.X x)) + (m:ℤ)*(Y.D.v i).v (Y.C.a i)
    rcases (hx i).resolve_left nz with pos|⟨z,_,ok⟩
    · have l : (-(Y.D.v i).v (inc (MvPolynomial.X x))).toNat ≤ n := le (Set.mem_range_self i)
      have e := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ (Y.D.v i).v (Y.C.a i) from pos)
        (Int.natCast_nonneg m)
      unfold m at *
      omega
    rw [z,mul_zero,add_zero]
    exact ok
  obtain ⟨u,hu⟩ := X
  obtain ⟨v,hv⟩ := one
  change read Y m u = _ at hu
  change read Y m v = _ at hv
  refine ⟨m,u,v,by rw [hv]; exact one_ne_zero,?_⟩
  intro a ea
  unfold genericRead at ea
  rw [hu,hv,map_one,mul_one] at ea
  have r : inc (MvPolynomial.X x) / inc 1 ∈ IntermediateField.adjoin ℚ {inc f} := by
    have ec : toField f (scalar f a) = a.val := (toField f).commutes a
    rw [map_one,div_one,← toField_j f (MvPolynomial.X x),ea,ec]
    exact a.property
  have nc (b : ℚ) : f ≠ MvPolynomial.C b := fun e => by simp [e] at hd
  have survive : ¬ f - MvPolynomial.C (Y.r:ℚ) ∣ (1:R) := by
    intro dv
    have t := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp (isUnit_of_dvd_one dv)).2
    rw [map_natCast,R27Terminal63.degreeShift] at t
    omega
  obtain ⟨c,eq⟩ := constantRestriction (nonconstant nc) one_ne_zero r Y.r survive
  exact coordinateNotConstant Y hd x c (by simpa using eq)


/-- A single pole at which *every* nonzero section in *every* positive
power has order exactly zero. The order is never evaluated at zero alone. -/
def RigidPole : Prop :=
  ∃ i, (Y.D.v i).v (inc (f-(Y.r:R))) < 0 ∧
    ∀ m : ℕ, 0 < m → ∀ Q ∈ Y.adj.W m, Q ≠ 0 →
      inc Q * Y.C.a i ^ m ≠ 0 ∧ (Y.D.v i).v (inc Q * Y.C.a i ^ m) = 0

theorem rigidIff : RigidPole Y ↔ ¬ PoleSupply Y := by
  constructor
  · rintro ⟨i,n,all⟩ h
    obtain ⟨m,Q,hm,nq,q,p⟩ := h i n
    obtain ⟨nz,e⟩ := all m hm Q q nq
    exact e.not_gt (p.resolve_left nz)
  intro h
  unfold PoleSupply at h
  push Not at h
  obtain ⟨i,neg,bad⟩ := h
  refine ⟨i,neg,fun m hm Q q nq => ?_⟩
  obtain ⟨ne,le⟩ := bad m Q hm nq q
  exact ⟨ne,le.antisymm ((((Y.D.v i).regular _).mp ((Y.C.E.image m _).mp q i)).resolve_left ne)⟩

end R27Sector65
