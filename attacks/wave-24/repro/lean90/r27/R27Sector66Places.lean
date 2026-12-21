import R27Sector66

/-! Individual valuation rings that constrain every positive power.
The simultaneous multiplier criterion uses no identification of the indexed
places with a model divisor and allows zero local frame coefficients. -/
noncomputable section
namespace R27Sector66
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65
open Polynomial
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
variable {f : R} (Y : Seat59.Fixed f)

def FixedOrder (i : Y.D.I) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ Q ∈ Y.adj.W m, Q ≠ 0 →
    inc Q * Y.C.a i ^ m ≠ 0 ∧ (Y.D.v i).v (inc Q * Y.C.a i ^ m) = 0

def Multiplier (P : R) : Prop :=
  ∃ (m : ℕ) (H : R), 0 < m ∧ H ≠ 0 ∧ H ∈ Y.adj.W m ∧ P * H ∈ Y.adj.W m

def Admitted (P : R) : Prop :=
  ∀ i, FixedOrder Y i → inc P ∈ (Y.D.v i).R

theorem fixedValue {P : R} (mov : Multiplier Y P) (nz : P ≠ 0)
    (i : Y.D.I) (rigid : FixedOrder Y i) : (Y.D.v i).v (inc P) = 0 := by
  obtain ⟨m,H,hm,nh,h,k⟩ := mov
  obtain ⟨n,z⟩ := rigid m hm H h nh
  have eq := (rigid m hm _ k (mul_ne_zero nz nh)).2
  rwa [map_mul,mul_assoc,(Y.D.v i).product (Seat59.inc_ne nz) n,z,add_zero] at eq

theorem slack (i : Y.D.I) (miss : ¬FixedOrder Y i) (P : R) :
    ∃ (m : ℕ) (H : R), 0 < m ∧ H ≠ 0 ∧ H ∈ Y.adj.W m ∧
      inc P * (inc H * Y.C.a i ^ m) ∈ (Y.D.v i).R := by
  unfold FixedOrder at miss
  push Not at miss
  obtain ⟨m,hm,H,h,nh,fail⟩ := miss
  let v := Y.D.v i
  let z := inc H * Y.C.a i ^ m
  let n := (-v.v (inc P)).toNat + 1
  have pos : 0 < n := Nat.succ_pos _
  refine ⟨m*n,H^n,Nat.mul_pos hm pos,pow_ne_zero _ nh,Y.adj.raise h _,?_⟩
  rw [map_pow,pow_mul,← mul_pow]
  change inc P * z^n ∈ v.R
  by_cases np : P = 0
  · simp [np]
  by_cases nz : z = 0
  · simp [nz,zero_pow pos.ne']
  have good : z ∈ v.R := (Y.adj.regular _ _).mp h i
  have lo := ((v.regular _).mp good).resolve_left nz
  have e : v.v z ≠ 0 := fail nz
  have le := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ v.v z by omega) (Int.natCast_nonneg n)
  refine (v.regular _).mpr (.inr ?_)
  rw [v.product (Seat59.inc_ne np) (pow_ne_zero _ nz),v.power nz]
  change 0 ≤ v.v (inc P) + (n:ℤ) * v.v z
  have bound : -(v.v (inc P)) < (n:ℤ) := by unfold n; omega
  omega

/-- The predicate tests a single polynomial. All required local slack can
be multiplied together with one initial nonzero positive-power section. -/
theorem multiplierIff (seed : ∃ m, 0 < m ∧ ∃ H ∈ Y.adj.W m, H ≠ 0) (P : R) :
    Multiplier Y P ↔ Admitted Y P := by
  classical
  constructor
  · intro mov i rigid
    by_cases z : P = 0
    · simp [z]
    exact ((Y.D.v i).regular _).mpr (.inr (fixedValue Y mov z i rigid).ge)
  intro adm
  have aux (T : Finset Y.D.I) :
      ∃ (m : ℕ) (H : R), 0 < m ∧ H ≠ 0 ∧ H ∈ Y.adj.W m ∧
        ∀ i ∈ T, inc P * (inc H * Y.C.a i ^ m) ∈ (Y.D.v i).R := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨m,hm,H,h,nh⟩ := seed
      exact ⟨m,H,hm,nh,h,fun i hi => (Finset.notMem_empty _ hi).elim⟩
    | @insert i T _ ih =>
      obtain ⟨m,H,hm,nh,h,ok⟩ := ih
      by_cases fix : FixedOrder Y i
      · refine ⟨m,H,hm,nh,h,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|mem
        · exact mul_mem (adm _ fix) ((Y.adj.regular _ _).mp h _)
        exact ok _ mem
      obtain ⟨a,B,_,nb,b,p⟩ := slack Y _ fix P
      refine ⟨m+a,H*B,by omega,mul_ne_zero nh nb,Y.adj.multiply h b,fun j hj => ?_⟩
      rw [map_mul,pow_add,mul_mul_mul_comm (inc H)]
      rcases Finset.mem_insert.mp hj with rfl|mem
      · rw [mul_left_comm]
        exact mul_mem ((Y.adj.regular _ _).mp h _) p
      rw [← mul_assoc]
      exact mul_mem (ok _ mem) ((Y.adj.regular _ _).mp b _)
  have := Y.D.fin
  let _ := Fintype.ofFinite Y.D.I
  obtain ⟨m,H,hm,nh,h,ok⟩ := aux Finset.univ
  refine ⟨m,H,hm,nh,h,(Y.adj.regular _ _).mpr fun i => ?_⟩
  rw [map_mul,mul_assoc]
  exact ok i (Finset.mem_univ _)

theorem commonMultiplier (seed : ∃ m, 0 < m ∧ ∃ H ∈ Y.adj.W m, H ≠ 0)
    (T : Finset R) (ok : ∀ P ∈ T, Admitted Y P) :
    ∃ (m : ℕ) (H : R), 0 < m ∧ H ≠ 0 ∧ H ∈ Y.adj.W m ∧ ∀ P ∈ T, P * H ∈ Y.adj.W m := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨m,hm,H,h,nh⟩ := seed
    exact ⟨m,H,hm,nh,h,fun P hp => (Finset.notMem_empty _ hp).elim⟩
  | @insert P T _ ih =>
    obtain ⟨m,H,hm,nh,h,all⟩ := ih fun Q q => ok Q (Finset.mem_insert_of_mem q)
    obtain ⟨a,B,_,nb,b,p⟩ := (multiplierIff Y seed P).mpr (ok P (Finset.mem_insert_self _ _))
    refine ⟨m+a,H*B,by omega,mul_ne_zero nh nb,Y.adj.multiply h b,fun Q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl|mem
    · rw [mul_left_comm]; exact Y.adj.multiply h p
    rw [← mul_assoc]; exact Y.adj.multiply (all _ mem) b

theorem active (hd : 0 < f.totalDegree) (move : ¬RigidPole Y) :
    Multiplier Y (g0 Y) ∧ (∃ m, 0 < m ∧ ∃ H ∈ Y.adj.W m, H ≠ 0) := by
  have sup : PoleSupply Y := by
    by_contra fail
    exact move ((rigidIff Y).mpr fail)
  obtain ⟨m,H,hm,nh,p⟩ := (poleCriterion Y hd).mpr sup
  exact ⟨⟨m,H,hm,nh,divide Y p,p⟩,m,hm,H,divide Y p,nh⟩

theorem baseAdmitted (hd : 0 < f.totalDegree) (move : ¬RigidPole Y)
    {P : R} (h : P ∈ Algebra.adjoin ℚ {f}) : Admitted Y P := by
  intro i rigid
  have hf : inc f ∈ (Y.D.v i).R := by
    have g : inc (g0 Y) ∈ (Y.D.v i).R :=
      ((Y.D.v i).regular _).mpr (.inr (fixedValue Y (active Y hd move).1 Y.genuine i rigid).ge)
    have e : inc f = inc (g0 Y) + Y.r := by simp [g0]
    rw [e]
    exact add_mem g (natCast_mem _ _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,rfl⟩ := h
  change inc (atBase f p) ∈ (Y.D.v i).R
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add,map_add]; exact add_mem a b
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,baseC,baseX,map_mul,map_pow]
    refine mul_mem ?_ (pow_mem hf _)
    by_cases z : a = 0
    · simp [z]
    exact ((Y.D.v i).regular _).mpr (.inr ((Y.D.v i).constant a z).ge)

def Horizontal (i : Y.D.I) : Prop :=
  ∀ P ∈ Algebra.adjoin ℚ {f}, P ≠ 0 → (Y.D.v i).v (inc P) = 0

theorem horizontal (hd : 0 < f.totalDegree) (move : ¬RigidPole Y)
    (i : Y.D.I) (fix : FixedOrder Y i) : Horizontal Y i :=
  fun _ mem nz => fixedValue Y ((multiplierIff Y (active Y hd move).2 _).mpr
    (baseAdmitted Y hd move mem)) nz i fix

theorem baseOnly (hd : 0 < f.totalDegree) (comp : Composed Y)
    {P : R} (u : Multiplier Y P) : P ∈ Algebra.adjoin ℚ {f} := by
  obtain ⟨m,H,_,nh,h,p⟩ := u
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := p
  change read Y m v = _ at hv
  change read Y m w = _ at hw
  have ex : ∃ a : E f, j f (P * H) = scalar f a * j f H := by
    by_contra! bad
    exact rankOneOfComposed Y comp ⟨m,w,v,by rwa [hv],fun a => by
      unfold genericRead; rw [hw,hv]; exact bad a⟩
  have s := genericConstant nh ex
  have cancel : inc (P * H) / inc H = inc P :=
    (div_eq_iff ((map_ne_zero_iff inc inc_injective).mpr nh)).mpr (map_mul inc P H)
  rw [cancel] at s
  have tr := nonconstant (v := f) fun a e => by simp [e] at hd
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact R27Pencil59.intersection tr s

/-- Under composition and the absence of a rigid pole the intersection
of the fixed valuation rings inside the plane is exactly the base. -/
theorem intersectionBase (hd : 0 < f.totalDegree) (move : ¬RigidPole Y)
    (comp : Composed Y) (P : R) : Admitted Y P ↔ P ∈ Algebra.adjoin ℚ {f} :=
  ⟨fun h => baseOnly Y hd comp ((multiplierIff Y (active Y hd move).2 P).mpr h),
    baseAdmitted Y hd move⟩

theorem detects (hd : 0 < f.totalDegree) (move : ¬RigidPole Y)
    (comp : Composed Y) (P : R) (outside : P ∉ Algebra.adjoin ℚ {f}) :
    ∃ i, FixedOrder Y i ∧ Horizontal Y i ∧ (Y.D.v i).v (inc P) < 0 := by
  have miss := mt (intersectionBase Y hd move comp P).mp outside
  unfold Admitted at miss
  push Not at miss
  obtain ⟨i,fix,fail⟩ := miss
  exact ⟨i,fix,horizontal Y hd move i fix,lt_of_not_ge fun l =>
    fail (((Y.D.v i).regular _).mpr (.inr l))⟩

/-- Every actual place has a local element of order one. Thus a fixed
place cannot be trivial on all plane polynomials in the moving case. -/
theorem fixedIffSmall (hd : 0 < f.totalDegree) :
    (∃ i, FixedOrder Y i) ↔ ¬Y.big := by
  constructor
  · rintro ⟨i,hi⟩ big
    obtain ⟨m,hm,H,nh,h,x⟩ := Y.growth.mp big
    have eq := multiplierIff Y ⟨m,hm,H,h,nh⟩
    have adm (P : R) : Admitted Y P := by
      intro k hk
      induction P using MvPolynomial.induction_on with
      | C c =>
        by_cases z : c = 0
        · simp [z]
        exact ((Y.D.v k).regular _).mpr (.inr ((Y.D.v k).constant c z).ge)
      | add p q a b => rw [map_add]; exact add_mem a b
      | mul_X p j a =>
        rw [map_mul]
        exact mul_mem a ((eq _).mp ⟨m,H,hm,nh,h,by rw [mul_comm]; exact x j⟩ k hk)
    have z (P : R) (p : P ≠ 0) : (Y.D.v i).v (inc P) = 0 :=
      fixedValue Y ((eq P).mpr (adm P)) p i hi
    obtain ⟨c,hc⟩ := Y.C.E.all i
    let test := Y.C.E.T c
    have order : (Y.D.v i).v test.h = 1 := test.order i hc
    obtain ⟨P,Q,np,nq,e⟩ := Seat59.Old.repr test.h test.ne
    have u := (Y.D.v i).product test.ne (Seat59.inc_ne nq)
    rw [← (div_eq_iff (Seat59.inc_ne nq)).mp e,order,z _ np,z _ nq] at u
    omega
  intro small
  by_contra! no
  have move : ¬RigidPole Y := fun ⟨i,_,h⟩ => no i h
  obtain ⟨m,H,hm,nh,h,all⟩ := commonMultiplier Y (active Y hd move).2
    (Finset.univ.image (MvPolynomial.X : Fin 2 → R)) fun _ _ i hi => (no i hi).elim
  exact small (Y.growth.mpr ⟨m,hm,H,nh,h,fun i => by
    rw [mul_comm]; exact all _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩)

theorem fixedIffObstruction {s t : ℝ} (hs : s < t) (hd : 2 < f.totalDegree)
    (ns : ¬ SingleParameter (cone s t) (Row27.value (liftRat f))) (arc : ArcPair s t (liftRat f)) :
    (∃ i, FixedOrder Y i) ↔ RigidPole Y ∨ Composed Y := by
  have pos : 0 < f.totalDegree := by omega
  rw [fixedIffSmall Y pos]
  constructor
  · intro small
    by_contra! both
    have pair : GenericPair Y := by
      by_contra miss
      exact both.2 (composedOfRankOne Y pos miss)
    obtain ⟨m,H,hm,nh,_,w⟩ := (active Y pos both.1).1
    have sec := (synchronize Y hs arc pos ⟨m,H,hm,nh,w⟩ pair).1
    have reg := domainRegular f _ ns
    exact small (fromSections Y.adj reg (Or.inl (restrictCross Y.adj reg sec)))
  intro bad big
  obtain ⟨m,hm,j⟩ := (jumpIff Y pos hs ns arc).mpr big
  exact noObstruction Y hs hd ns arc (.inl (.inl (onePower Y hs arc pos hm j).1)) bad

def HorizontalCase : Prop :=
  ¬RigidPole Y ∧ (∃ i, FixedOrder Y i) ∧
    (∀ i, FixedOrder Y i → Horizontal Y i) ∧
    ∀ P, Admitted Y P ↔ P ∈ Algebra.adjoin ℚ {f}

theorem splitObstruction {s t : ℝ} (hs : s < t) (hd : 2 < f.totalDegree)
    (ns : ¬ SingleParameter (cone s t) (Row27.value (liftRat f))) (arc : ArcPair s t (liftRat f)) :
    (RigidPole Y ∨ Composed Y) ↔ RigidPole Y ∨ HorizontalCase Y := by
  have pos : 0 < f.totalDegree := by omega
  have eq := fixedIffObstruction Y hs hd ns arc
  refine ⟨fun h => ?_,fun h => h.elim Or.inl (fun k => eq.mp k.2.1)⟩
  by_cases r : RigidPole Y
  · exact Or.inl r
  exact Or.inr ⟨r,eq.mpr h,horizontal Y pos r,intersectionBase Y pos r (h.resolve_left r)⟩

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Smooth62 R27Terminal63 R27Canonical64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

def Frontier (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      Ruled f ∧ (PlaneCoordinate f → LastStep s t f)

theorem frontierIff (tails : Tails) : Frontier tails ↔ R27Sector65.Remaining tails := by
  rw [← exactGeometry tails]
  constructor
  · intro h s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res neg
    exact h s t f hs hd hi hu ns arc cl ge cmp sm miss low res
      ((splitObstruction z.fixed hs hd ns arc).mp (res.imp And.left And.left)) neg
  intro h s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res _ neg
  exact h s t f hs hd hi hu ns arc cl ge cmp sm miss low res neg

theorem sectorFromFrontier (tails : Tails) (h : Frontier tails) :
    R27Smooth62.SectorWork target (sectorT further (endGoal tails)) :=
  R27Sector65.sector tails ((frontierIff tails).mp h)

theorem applyFrontier (tv : Row27.TVSpec) (tails : Tails) (h : Frontier tails)
    (planes : R27Smooth62.PlaneWork target (planeT further (endGoal tails))) :
    PolynomialValues.Statement :=
  R27Canonical64.application tv tails (sectorFromFrontier tails h) planes

end R27Sector66
