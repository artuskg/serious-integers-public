import R27Trace70

/-! A local restriction bound and transfer from one polarization. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 IsLocalRing
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] R27Intersection68.rat
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 240000
open R27Trace70
namespace R27Rank70
variable {f : R} {Y : Seat59.Fixed f}

/-- Shift by a nonzero rational section, with the specified rational
    function, including all orders where the section vanishes. -/
theorem zeros (A : Effective Y) (r : FF Y) (h : r ∈ sections A) (nr : r ≠ 0) :
    ∃ B : Effective Y, ScalarShift B A r := by
  let η := genericPoint Y.G.X
  obtain ⟨U,hU,w,hw⟩ := Y.G.X.presheaf.exists_germ_eq (x := η) r
  have openη : η ∈ Y.G.X.basicOpen w :=
    (Y.G.X.mem_basicOpen w _ hU).mpr (isUnit_iff_ne_zero.mpr (hw ▸ nr))
  let Z : Set Y.G.X := (Y.G.X.basicOpen w : Set Y.G.X)ᶜ
  have fin := (finiteCurves (Y := Y) Z (Y.G.X.basicOpen w).isOpen.isClosed_compl
    (not_not.mpr openη)).union A.support.finite_toSet
  have ind (D : Divisor Y) : ∃ m : ℕ, (D.val ∉ Z → A D = 0 → m = 0) ∧
      ∃ a b : O D.val, Ideal.span {a} = maximalIdeal (O D.val) ^ m ∧
        Ideal.span {b} = maximalIdeal (O D.val) ^ A D ∧
        atG (Y := Y) D.val a = r * atG (Y := Y) D.val b := by
    by_cases out : D.val ∉ Z ∧ A D = 0
    · have u : D.val ∈ Y.G.X.basicOpen w := not_not.mp out.1
      have v := Y.G.X.basicOpen_le w u
      refine ⟨0,fun _ _ => rfl,_,1,(Ideal.span_singleton_eq_top.mpr
        ((Y.G.X.mem_basicOpen w D.val v).mp u)).trans (by simp),by simp [out.2],?_⟩
      rw [map_one,mul_one]
      exact (atGerm D.val v w).trans hw
    obtain ⟨b,nb,g⟩ := lineGenerator A D.val
    obtain ⟨a,e⟩ := h D.val b (g.symm ▸ Ideal.subset_span (Set.mem_singleton b))
    have na : a ≠ 0 := fun az => (mul_ne_zero nr ((map_ne_zero_iff _ (atGinj D.val)).mpr nb))
      (e.symm.trans (by rw [az,map_zero]))
    obtain ⟨m,hm⟩ := orderExists D a na
    exact ⟨m,fun hz hd => (out ⟨hz,hd⟩).elim,a,b,hm,g.symm.trans (lineAt A D),e⟩
  choose m hz hm using ind
  have sf : (Function.support m).Finite := by
    apply fin.subset
    intro D hD
    by_cases d : D.val ∈ Z
    · exact Or.inl d
    exact Or.inr (Finsupp.mem_support_iff.mpr fun z => hD (hz D d z))
  exact ⟨Finsupp.ofSupportFinite m sf,nr,hm⟩

theorem dropFixed (D : Effective Y) (C : Divisor Y) {B : Effective Y} {r : FF Y}
    (s : ScalarShift B (D + unitCurve C) r) (m : B C ≠ 0) : r ∈ sections D := by
  have u : poles D 1 = sections D := by rw [poles_eq,one_smul]
  rw [← u]
  change poleBound D 1 r
  intro E t ht
  rw [one_mul] at ht
  obtain ⟨a,b,ha,hb,eq⟩ := s.2 E
  by_cases e : E = C
  · subst E
    rw [Finsupp.add_apply,unitCurve,Finsupp.single_eq_same,pow_succ] at hb
    obtain ⟨w,nw,k⟩ := lineGenerator (unitCurve C) C.val
    rw [lineSingle,atCurve] at k
    have mem : a ∈ maximalIdeal (O C.val) :=
      (Ideal.pow_le_self (show B C ≠ 0 from m)) (ha ▸ Ideal.subset_span (Set.mem_singleton a))
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (k ▸ mem)
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (hb.symm ▸
      (Ideal.mul_mem_mul ht (k.symm ▸ Ideal.subset_span (Set.mem_singleton w))) :
      t*w ∈ Ideal.span {b})
    refine ⟨y*z,?_⟩
    apply mul_right_cancel₀ ((map_ne_zero_iff _ (atGinj C.val)).mpr nw)
    rw [← map_mul,show y*z*w = w*y*z by ring,← hy,map_mul,eq,mul_assoc r,
      ← map_mul,← hz,map_mul,mul_assoc]
  simp only [Finsupp.add_apply,unitCurve,Finsupp.single_eq_of_ne e,add_zero] at hb
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (hb.symm ▸ ht : t ∈ Ideal.span {b})
  exact ⟨a*z,by rw [hz,map_mul,map_mul,eq,mul_assoc]⟩

theorem sectionIdeal {B A : Effective Y} {r : FF Y} (s : ScalarShift B A r)
    (x : Y.G.X) {a b : O x} (eb : lineIdeal A x = Ideal.span {b})
    (eq : atG (Y := Y) x a = r * atG (Y := Y) x b) : lineIdeal B x = Ideal.span {a} := by
  obtain ⟨u,v,hu,hv,e⟩ := localEquations s x
  have d (i j p q : O x) (hp : atG (Y := Y) x i = r * atG (Y := Y) x p)
      (hq : atG (Y := Y) x j = r * atG (Y := Y) x q)
      (le : Ideal.span {p} ≤ Ideal.span {q}) : Ideal.span {i} ≤ Ideal.span {j} := by
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (le (Ideal.subset_span (Set.mem_singleton p)))
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    refine Ideal.mem_span_singleton.mpr ⟨z,atGinj (Y := Y) x ?_⟩
    rw [hp,hz,map_mul,map_mul,hq,mul_assoc]
  rw [hu]
  exact le_antisymm (d _ _ _ _ e eq (hv.symm.trans eb).le) (d _ _ _ _ eq e (eb.symm.trans hv).le)

def rank (D : Effective Y) := (Module.finrank ℚ (sections D) : ℤ)

theorem pointCost (C : Divisor Y) (x : Y.G.X) (A : Effective Y) (ha : A C = 0) :
    (weight C A x : ℤ) ≤ away A C := by
  obtain ⟨_,sup,eq⟩ := weightedData C A ha
  rw [eq,finsum_eq_sum_of_support_subset _ (s := insert x sup.toFinset)
    (fun _ h => Finset.mem_insert_of_mem (sup.mem_toFinset.mpr h))]
  exact_mod_cast Finset.single_le_sum (f := weight C A) (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self x _)

theorem testKernel {e : Divisor Y → ℤ} (he : Balanced e)
    (D : Effective Y) (C : Divisor Y) (x : Y.G.X) (hx : x ≤ C.val)
    {b t : O x} (eb : lineIdeal (D+unitCurve C) x = Ideal.span {b})
    (nt : genericRead C x hx t ≠ 0) (n : ℕ)
    (big : dot e (D+unitCurve C) (unitCurve C) < ((n * ord C x t * residueDegree Y x : ℕ) : ℤ))
    (r : ↥(sections (D+unitCurve C))) {a : O x}
    (eq : atG (Y := Y) x a = r.val * atG (Y := Y) x b)
    (m : a ∈ branch C x ⊔ Ideal.span {t^n}) : r.val ∈ sections D := by
  by_cases nr : r.val = 0
  · rw [nr]; exact Submodule.zero_mem _
  obtain ⟨B,s⟩ := zeros _ r.val r.property nr
  by_cases z : B C = 0
  · have ea := sectionIdeal s x eb eq
    obtain ⟨p,hp,w,hw,rfl⟩ := Submodule.mem_sup.mp m
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hw
    have a := readNonzero C B z x hx ea
    have t' : genericRead C x hx (t^n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ nt
    have rel : genericRead C x hx (p+t^n*v) = genericRead C x hx (t^n*v) := by
      rw [map_add,(readZero C x hx p).mpr hp,zero_add]
    have nv : genericRead C x hx v ≠ 0 := fun bad => a (by rw [rel,map_mul,bad,mul_zero])
    have low := pointCost C x B z
    rw [weightEq C B x ea,orderEq C x hx rel,orderMul C x hx t' nv,orderPow C x hx nt] at low
    have col := he B (D+unitCurve C) ⟨r,s⟩ C
    rw [diff,gap,z] at col
    rw [unitCurve,R27Intersection68.column] at big
    rw [Nat.add_mul] at low
    push_cast at col low big
    simp only [unitCurve] at col
    exfalso
    have p := Int.natCast_nonneg (ord C x v * residueDegree Y x)
    push_cast at p
    linarith
  exact dropFixed D C s z

/-- A single point on the curve with a finite, positive test colength. -/
def Test (C : Divisor Y) (k : ℕ) : Prop :=
  ∃ (x : Y.G.X) (hx : x ≤ C.val) (t : O x),
    IsClosed ({x} : Set Y.G.X) ∧ genericRead C x hx t ≠ 0 ∧
    0 < k ∧ k = ord C x t * residueDegree Y x

theorem jetMap {e : Divisor Y → ℤ} (he : Balanced e)
    (D : Effective Y) (C : Divisor Y) {k : ℕ} (probe : Test C k) (n : ℕ)
    (big : dot e (D+unitCurve C) (unitCurve C) < (n : ℤ) * k) :
    ∃ J : ↥(sections (D+unitCurve C)) →ₗ[ℚ] (Fin (n*k) → ℚ),
      ∀ r ∈ J.ker, r.val ∈ sections D := by
  obtain ⟨x,hx,t,cl,nt,_,rfl⟩ := probe
  let S := O x
  let _ : Algebra ℚ S := (ratAt Y x).toAlgebra
  have deg : Module.finrank ℚ (ResidueField S) = residueDegree Y x := by
    unfold residueDegree
    congr 1
    exact Subsingleton.elim _ _
  have fd : Module.Finite ℚ (ResidueField S) := by
    apply Module.finite_of_finrank_pos
    rw [deg]
    exact degreePos x cl
  let I := branch C x ⊔ Ideal.span {t^n}
  have tn : genericRead C x hx (t^n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ nt
  obtain ⟨fm,eq⟩ := lengthRank (S := S) (M := S ⧸ I)
    (Module.length_ne_top_iff.mp (finiteOrder C x hx (mt (readZero C x hx (t^n)).mpr tn))) fd
  have size : Module.finrank ℚ (S ⧸ I) =
      Module.finrank ℚ (Fin (n * (ord C x t * residueDegree Y x)) → ℚ) := by
    rw [eq,deg,Module.finrank_pi,Fintype.card_fin,← mul_assoc,← orderPow C x hx nt]
    rfl
  let w := LinearEquiv.ofFinrankEq _ _ size
  let A := D+unitCurve C
  obtain ⟨b,_,eb⟩ := lineGenerator A x
  choose a ha using fun r : ↥(sections A) =>
    r.property x b (eb.symm ▸ Ideal.subset_span (Set.mem_singleton b))
  let l : ↥(sections A) →+ S := {
    toFun := a
    map_zero' := atGinj (Y := Y) x (by rw [ha,map_zero,Submodule.coe_zero,zero_mul])
    map_add' := fun r s => atGinj (Y := Y) x (by
      rw [ha,map_add,ha,ha,Submodule.coe_add,add_mul]) }
  let j := (I.mkQ.restrictScalars ℚ).comp l.toRatLinearMap
  refine ⟨w.toLinearMap.comp j,fun r h => ?_⟩
  have z : w (j r) = 0 := LinearMap.mem_ker.mp h
  have mem : I.mkQ (a r) = 0 := (map_eq_zero_iff _ w.injective).mp z
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at mem
  exact testKernel he D C x hx eb nt n (by push_cast; rwa [mul_assoc]) r (ha r) mem

theorem nonnegative {e : Divisor Y → ℤ} (C : Divisor Y) (pos : 0 ≤ e C)
    (A : Effective Y) : 0 ≤ dot e A (unitCurve C) := by
  induction A using byCurve with
  | zero => simp
  | step A B ih =>
    rw [map_add,AddMonoidHom.add_apply]
    apply add_nonneg ih
    by_cases eq : B = C
    · subst B
      simpa [unitCurve,dot,entry] using pos
    simp [unitCurve,dot,entry,eq]

theorem dropRank {e : Divisor Y → ℤ} (he : Balanced e)
    (D : Effective Y) (C : Divisor Y) (pos : 0 ≤ e C) {k : ℕ} (probe : Test C k) :
    rank (D+unitCurve C) ≤ rank D + dot e (D+unitCurve C) (unitCurve C) + k := by
  let A := D+unitCurve C
  let d := dot e A (unitCurve C)
  have nn : 0 ≤ d := nonnegative C pos A
  have kp : 0 < k := by obtain ⟨_,_,_,_,_,p,_⟩ := probe; exact p
  let n := d.toNat / k + 1
  have lo : d < (n : ℤ)*k := by
    have h : d.toNat < n*k := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
    zify at h
    rwa [Int.toNat_of_nonneg nn] at h
  have hi : ((n*k : ℕ) : ℤ) ≤ d + k := by
    have h : n*k ≤ d.toNat+k := by
      unfold n
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    zify at h
    rwa [Int.toNat_of_nonneg nn] at h
  obtain ⟨J,ker⟩ := jetMap he D C probe n lo
  change (Module.finrank ℚ (sections A) : ℤ) ≤ (Module.finrank ℚ (sections D) : ℤ) + d + k
  by_cases z : Module.finrank ℚ (sections A) = 0
  · omega
  have fd : Module.Finite ℚ (sections A) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero z)
  have sub : sections D ≤ sections A := by
    intro r hr x t ht
    rw [show A = D + unitCurve C from rfl,lineAdd] at ht
    exact hr x t (Ideal.mul_le_left ht)
  have : Module.Finite ℚ (sections D) := Module.Finite.of_injective
    (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
  let i : J.ker →ₗ[ℚ] ↥(sections D) :=
    ((sections A).subtype.comp J.ker.subtype).codRestrict (sections D) (fun r => ker r r.property)
  have inj : Function.Injective i := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : ↥(sections D) => t.val) h))
  have u := LinearMap.finrank_le_finrank_of_injective inj
  have b := Submodule.finrank_le J.range
  rw [Module.finrank_pi,Fintype.card_fin] at b
  have h : Module.finrank ℚ J.range + Module.finrank ℚ J.ker = Module.finrank ℚ (sections A) :=
    J.finrank_range_add_finrank_ker
  omega

theorem shiftRank {A B : Effective Y} (s : Shift A B) : rank A = rank B := by
  obtain ⟨r,nr,hr⟩ := scaleSections s
  let m : ↥(sections A) →ₗ[ℚ] ↥(sections B) :=
    ((LinearMap.mulRight ℚ r).comp (sections A).subtype).codRestrict (sections B)
      (fun z => (hr _).mp z.property)
  have i : Function.Injective m := fun _ _ h => Subtype.ext
    (mul_right_cancel₀ nr (congrArg Subtype.val h))
  have u : Function.Surjective m := by
    intro y
    have v : y.val / r * r = y.val := div_mul_cancel₀ _ nr
    refine ⟨⟨y.val / r,(hr _).mpr (v.symm ▸ y.property)⟩,Subtype.ext v⟩
  exact congrArg Nat.cast (LinearEquiv.ofBijective m ⟨i,u⟩).finrank_eq

theorem shiftSquare {e : Divisor Y → ℤ} (he : Balanced e)
    {A B : Effective Y} (s : Shift A B) : dot e A A = dot e B B := by
  have test (D : Effective Y) : dot e A D = dot e B D := by
    induction D using byCurve with
    | zero => simp
    | step D C ih =>
      rw [map_add,map_add,ih]
      exact congrArg (_ + ·) ((index (fun _ => 0) e he).invariant C A B s |>
        (fun h => by simpa only [index,zero_add] using h))
  rw [test A,R27Intersection68.symm e B A,test B]

def slack (e : Divisor Y → ℤ) (A : Effective Y) := 2 * rank A - dot e A A

theorem slackStep {e : Divisor Y → ℤ} (he : Balanced e)
    (D : Effective Y) (C : Divisor Y) (pos : 0 ≤ e C) {k : ℕ} (probe : Test C k) :
    slack e (D+unitCurve C) ≤ slack e D + (e C + 2*k) := by
  have h := dropRank he D C pos probe
  have sq : dot e (unitCurve C) (unitCurve C) = e C := by simp [unitCurve,dot,entry]
  unfold slack
  simp only [map_add,AddMonoidHom.add_apply,R27Intersection68.symm e (unitCurve C) D,sq] at h ⊢
  linarith

/-- Data from a single linear system. A complement can vary with the
    prime, but the system, its degree and its error are fixed first. -/
def Polarization (e : Divisor Y → ℤ) : Prop :=
  ∃ (H : Effective Y) (u : ℕ),
    (∀ n : ℕ, dot e (n • H) (n • H) ≤ 2 * rank (n • H) + (u : ℤ)*(n+1)) ∧
    ∀ C : Divisor Y, ∃ (E : Divisor Y) (m k : ℕ), 0 ≤ e E ∧ Test E k ∧
      Shift (unitCurve C + unitCurve E) (m • H)

theorem transfer {e : Divisor Y → ℤ} (he : Balanced e) (pol : Polarization e) :
    Envelope e := by
  obtain ⟨H,u,low,h⟩ := pol
  choose E m k pos probe sh using h
  let price (C : Divisor Y) := e (E C) + 2*k C
  let l (C : Divisor Y) := -(price C + (u : ℤ)*m C)
  have multi (D : Effective Y) : ∃ (S : Effective Y) (n : ℕ),
      Shift (D+S) (n • H) ∧
      ∀ A : Effective Y, slack e (A+D+S) + linearTerm l D + (u : ℤ)*n ≤ slack e (A+D) := by
    induction D using byCurve with
    | zero =>
      refine ⟨0,0,?_,fun A => by simp [linearTerm]⟩
      rw [zero_smul,zero_add]
      refine ⟨1,one_ne_zero,fun C => ?_⟩
      exact ⟨1,1,by simp,by simp,by simp⟩
    | step D C ih =>
      obtain ⟨S,n,s,a⟩ := ih
      refine ⟨S+unitCurve (E C),n+m C,?_,fun A => ?_⟩
      · rw [add_smul,add_add_add_comm D (unitCurve C) S (unitCurve (E C))]
        exact shiftSum s (sh C)
      have cmp := a (A+unitCurve C+unitCurve (E C))
      have step := slackStep he (A+(D+unitCurve C)) (E C) (pos C) (probe C)
      rw [show A+unitCurve C+unitCurve (E C)+D+S =
            A+(D+unitCurve C)+(S+unitCurve (E C)) by ac_rfl,
          show A+unitCurve C+unitCurve (E C)+D = A+(D+unitCurve C)+unitCurve (E C) by ac_rfl] at cmp
      rw [linearStep,Nat.cast_add,mul_add]
      change _ + (linearTerm l D + -(e (E C) + 2*(k C : ℤ) + (u : ℤ)*m C)) + _ ≤ _
      linarith
  refine ⟨l,u,fun D => ?_⟩
  obtain ⟨S,n,s,a⟩ := multi D
  have eq := a 0
  rw [zero_add] at eq
  unfold slack at eq
  rw [shiftRank s,shiftSquare he s] at eq
  change _ ≤ 2 * rank D + 2*u
  linarith [low n,Int.natCast_nonneg u]

def PolarWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ e : Divisor Y → ℤ, Balanced e → Polarization e

theorem fromPolar (t : Tails) (h : PolarWork t) : RankWork t := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb e he
  exact transfer he (h s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb e he)

theorem positiveTest {e : Divisor Y → ℤ} (he : Balanced e) (C : Divisor Y)
    (pos : 0 < e C) : ∃ k, Test C k := by
  obtain ⟨M,N,hm,hn,s⟩ := move C
  have col := he _ _ s C
  rw [diff,gap,Finsupp.add_apply,unitCurve,Finsupp.single_eq_same,hm,hn] at col
  have nn (A : Effective Y) : 0 ≤ away A C := by
    unfold away Finsupp.sum
    apply Finset.sum_nonneg
    intro i _
    dsimp only
    split <;> positivity
  have p : 0 < away N C := by push_cast at col; linarith [nn (Finsupp.single C 1 + M)]
  have found : ∃ D : Divisor Y, D ≠ C ∧ meet D C ≠ 0 := by
    by_contra! h
    apply p.ne'
    unfold away Finsupp.sum
    apply Finset.sum_eq_zero
    intro D _
    dsimp only
    split
    · rfl
    next ne => rw [h D ne,Nat.cast_zero,mul_zero]
  obtain ⟨D,ne,m⟩ := found
  have exists_x : ∃ x : Y.G.X, x ≤ C.val ∧ x ≤ D.val := by
    by_contra h
    apply m
    have eq : contribution D C = 0 := by
      funext x
      exact ite_eq_right (fun a => h ⟨x,a.2,a.1⟩)
    rw [meet,eq]; simp
  obtain ⟨x,hx,hD⟩ := exists_x
  obtain ⟨t,_,ht⟩ := lineGenerator (unitCurve D) x
  have nz := readNonzero C (unitCurve D) (by simp [unitCurve,ne]) x hx ht
  refine ⟨_,x,hx,t,special C D ne.symm hx hD,nz,?_,rfl⟩
  rw [← weightEq C (unitCurve D) x ht]
  unfold weight mass cut
  rw [lineSingle]
  obtain ⟨a,b⟩ := properLocal C D x ne.symm hx hD
  exact Nat.mul_pos (ENat.toNat_pos a.ne' b.ne) (degreePos x (special C D ne.symm hx hD))

open R27Intersection68.Chart (specComp)
attribute [local instance high] ValuationRing.isLocalRing

theorem constants (r : FF Y) (h : r ∈ sections (0 : Effective Y)) : IsIntegral ℚ r := by
  apply (valuativeIntegral r).mpr
  intro V base
  let F := FF Y
  let b := (algebraMap ℚ F).codRestrict V.toSubring base
  let g : sp F ⟶ Y.G.X := Y.G.X.fromSpecStalk (genericPoint Y.G.X)
  let sq : ValuativeCommSq Y.G.π := ⟨V,F,g,spMap b,⟨R27Smooth62.ratUnique _ _⟩⟩
  have hc := (inferInstance : IsProper Y.G.π).toUniversallyClosed
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let _ := hc.1 sq
  let y : sp V ⟶ Y.G.X := sq.commSq.lift
  have he : spMap V.subtype ≫ y = g := sq.commSq.fac_left
  let x := y (IsLocalRing.closedPoint V)
  let l := (Scheme.stalkClosedPointTo y).hom
  have comp : spMap (V.subtype.comp l) ≫ Y.G.X.fromSpecStalk x = g := by
    erw [← specComp,Category.assoc]
    exact (congrArg (spMap V.subtype ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk y)).trans he
  have right : spMap (atG (Y := Y) x) ≫ Y.G.X.fromSpecStalk x = g :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)
  have eq : V.subtype.comp l = atG (Y := Y) x := by
    have a := (cancel_mono (Y.G.X.fromSpecStalk x)).mp (comp.trans right.symm)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective a)
  obtain ⟨v,hv⟩ := h x 1 (by simp [lineIdeal])
  rw [map_one,mul_one,← eq] at hv
  exact hv ▸ (l v).property

theorem finiteZero (x : Y.G.X) (cl : IsClosed ({x} : Set Y.G.X)) :
    Module.Finite ℚ (sections (0 : Effective Y)) := by
  let S := O x
  let _ : Algebra ℚ S := (ratAt Y x).toAlgebra
  have deg : Module.finrank ℚ (ResidueField S) = residueDegree Y x := by
    unfold residueDegree
    congr 1
    exact Subsingleton.elim _ _
  have fd : Module.Finite ℚ (ResidueField S) := by
    apply Module.finite_of_finrank_pos
    rw [deg]
    exact degreePos x cl
  have lift (r : FF Y) (h : IsIntegral ℚ r) : ∃ v : S, algebraMap S (FF Y) v = r := by
    apply extendAt x r
    intro C _
    have := Extension.regularSurface Y C.val
    have := dvr C.property
    let _ : Algebra ℚ (O C.val) := (ratAt Y C.val).toAlgebra
    have : IsScalarTower ℚ (O C.val) (FF Y) := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    have ic : IsIntegrallyClosedIn (O C.val) (FF Y) := inferInstance
    exact ic.isIntegral_iff.mp (h.tower_top (A := O C.val))
  let A := sections (0 : Effective Y)
  choose v hv using fun r : ↥A => lift r.val (constants r.val r.property)
  let l : ↥A →+ S := {
    toFun := v
    map_zero' := atGinj (Y := Y) x (by change algebraMap S (FF Y) _ = _; rw [hv,map_zero]; rfl)
    map_add' := fun r t => atGinj (Y := Y) x (by
      change algebraMap S (FF Y) _ = algebraMap S (FF Y) _
      rw [hv,map_add,hv,hv]; rfl) }
  let g := ((IsLocalRing.residue S).toAddMonoidHom.comp l).toRatLinearMap
  apply Module.Finite.of_injective g
  apply (injective_iff_map_eq_zero g).mpr
  intro r hr
  change IsLocalRing.residue S (v r) = 0 at hr
  by_contra ne
  have nz : r.val ≠ 0 := fun e => ne (Subtype.ext e)
  obtain ⟨a,ha⟩ := lift r.val⁻¹ (constants r.val r.property).isAlgebraic.inv.isIntegral
  apply (IsLocalRing.residue_eq_zero_iff _).mp hr
  refine isUnit_iff_exists_inv.mpr ⟨a,atGinj (Y := Y) x ?_⟩
  change algebraMap S (FF Y) _ = algebraMap S (FF Y) _
  rw [map_mul,map_one,hv,ha,mul_inv_cancel₀ nz]

theorem finiteRay {e : Divisor Y → ℤ} (he : Balanced e) (C : Divisor Y)
    (pos : 0 < e C) (n : ℕ) : Module.Finite ℚ (sections (n • unitCurve C)) := by
  obtain ⟨k,probe⟩ := positiveTest he C pos
  induction n with
  | zero =>
    rw [zero_smul]
    obtain ⟨x,_,_,cl,_⟩ := probe
    exact finiteZero x cl
  | succ n ih =>
    rw [succ_nsmul]
    let D := n • unitCurve C
    let d := dot e (D+unitCurve C) (unitCurve C)
    have kp : 0 < k := by obtain ⟨_,_,_,_,_,p,_⟩ := probe; exact p
    have big : d < ((d.toNat+1 : ℕ) : ℤ)*k := by
      push_cast
      exact lt_of_lt_of_le (by omega : d < (d.toNat : ℤ)+1)
        (le_mul_of_one_le_right (by positivity) (by omega))
    obtain ⟨J,ker⟩ := jetMap he D C probe _ big
    let i : J.ker →ₗ[ℚ] ↥(sections D) :=
      ((sections (D+unitCurve C)).subtype.comp J.ker.subtype).codRestrict
        (sections D) (fun r => ker r r.property)
    have inj : Function.Injective i := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : ↥(sections D) => t.val) h))
    have : Module.Finite ℚ J.ker := Module.Finite.of_injective i inj
    have : Module.Finite ℚ (↥(sections (D+unitCurve C)) ⧸ J.ker) :=
      Module.Finite.of_injective J.quotKerEquivRange.toLinearMap J.quotKerEquivRange.injective
    exact Module.Finite.of_submodule_quotient J.ker

/-- The directions in the field need only have the prescribed pole bound. -/
theorem product {A B : Effective Y} {a b : FF Y} (u : a ∈ sections A) (v : b ∈ sections B) :
    a*b ∈ sections (A+B) := by
  intro x t ht
  obtain ⟨p,_,hp⟩ := lineGenerator A x
  obtain ⟨q,_,hq⟩ := lineGenerator B x
  rw [lineAdd,hp,hq,Ideal.span_singleton_mul_span_singleton] at ht
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp ht
  obtain ⟨i,hi⟩ := u x p (hp.symm ▸ Ideal.subset_span (Set.mem_singleton p))
  obtain ⟨j,hj⟩ := v x q (hq.symm ▸ Ideal.subset_span (Set.mem_singleton q))
  refine ⟨i*j*z,?_⟩
  rw [map_mul,map_mul,hi,hj,map_mul,map_mul]
  ring

theorem power {H : Effective Y} {a : FF Y} (u : a ∈ sections H) (n : ℕ) :
    a^n ∈ sections (n • H) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    exact fun x t _ => ⟨t,by rw [one_mul]⟩
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    exact product ih u

theorem coordinates {H : Effective Y} (a : Fin 2 → FF Y)
    (u : ∀ i, a i ∈ sections H) (n : ℕ) (p : R27Composed67.window ℚ n) :
    MvPolynomial.aeval a p.val ∈ sections (n • H) := by
  rw [p.val.as_sum,map_sum]
  apply Submodule.sum_mem
  intro d hd
  have le : d 0 + d 1 ≤ n := (Origin62.bound p.val hd).trans
    ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.property)
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,
    map_mul,MvPolynomial.aeval_C,map_mul,map_pow,map_pow,MvPolynomial.aeval_X,
    MvPolynomial.aeval_X,← Algebra.smul_def]
  apply Submodule.smul_mem
  have t := product (power (u 0) (d 0)) (power (u 1) (d 1))
  rw [← add_smul] at t
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  rw [hm,add_smul]
  intro x z hz
  rw [lineAdd] at hz
  exact t x z (Ideal.mul_le_left hz)

/-- Finitely many independent generators over a polynomial subring
    and an effective pole bound for the two coordinates and the generators. -/
def Frame (H : Effective Y) (d c : ℕ) : Prop :=
  ∃ (a : Fin 2 → FF Y) (b : Fin d → FF Y),
    (∀ i, a i ∈ sections H) ∧ (∀ i, b i ∈ sections (c • H)) ∧
    ∀ p : Fin d → R, (∑ i, b i * MvPolynomial.aeval a (p i)) = 0 → ∀ i, p i = 0

theorem windowInjection {H : Effective Y} {d c : ℕ} (frame : Frame H d c) (n : ℕ) :
    ∃ g : (Fin d → R27Composed67.window ℚ n) →ₗ[ℚ] ↥(sections ((n+c) • H)), Function.Injective g := by
  obtain ⟨a,b,ha,hb,ind⟩ := frame
  let W := R27Composed67.window ℚ n
  let L : (Fin d → ↥W) →ₗ[ℚ] FF Y :=
    ∑ i, (LinearMap.mulLeft ℚ (b i)).comp
      ((MvPolynomial.aeval a).toLinearMap.comp (W.subtype.comp (LinearMap.proj i)))
  have action (p : Fin d → ↥W) : L p = ∑ i, b i * MvPolynomial.aeval a (p i).val := by
    unfold L
    rw [LinearMap.sum_apply]
    rfl
  have mem (p : Fin d → ↥W) : L p ∈ sections ((n+c) • H) := by
    rw [action,add_comm n c,add_smul]
    exact Submodule.sum_mem _ fun i _ => product (hb i) (coordinates a ha n (p i))
  refine ⟨L.codRestrict _ mem,(injective_iff_map_eq_zero _).mpr fun p h => ?_⟩
  have z : L p = 0 := congrArg Subtype.val h
  rw [action] at z
  exact funext fun i => Subtype.ext (ind (fun j => (p j).val) z i)

theorem rayBound {e : Divisor Y → ℤ} (he : Balanced e) (T : Divisor Y) (p : 0 < e T)
    {d c : ℕ} (hd : e T = d) (frame : Frame (unitCurve T) d c) (n : ℕ) :
    dot e (n • unitCurve T) (n • unitCurve T) ≤
      2 * rank (n • unitCurve T) + ((2*d*c : ℕ) : ℤ)*(n+1) := by
  have win (m : ℕ) : m^2 ≤ 2 * Module.finrank ℚ (R27Composed67.window ℚ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have step := R27Composed67.windowStep ℚ m
      nlinarith
  have bd : d * (n-c)^2 ≤ 2 * Module.finrank ℚ (sections (n • unitCurve T)) := by
    by_cases le : c ≤ n
    · obtain ⟨g,inj⟩ := windowInjection frame (n-c)
      have fd := finiteRay he T p (n-c+c)
      have low := LinearMap.finrank_le_finrank_of_injective inj
      rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,Nat.sub_add_cancel le] at low
      nlinarith [Nat.mul_le_mul_left d (win (n-c))]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge le)]
    simp
  have num : n^2 ≤ (n-c)^2 + 2*c*(n+1) := by
    by_cases lo : c ≤ n
    · have eq := Nat.sub_add_cancel lo
      nlinarith [congrArg (fun x : ℕ => x^2) eq]
    nlinarith [Nat.mul_le_mul_right n (le_of_not_ge lo)]
  have ub : n*(n*d) ≤ 2 * Module.finrank ℚ (sections (n • unitCurve T)) + 2*d*c*(n+1) := by
    nlinarith [Nat.mul_le_mul_left d num]
  have sq : dot e (unitCurve T) (unitCurve T) = e T := by simp [unitCurve,dot,entry]
  rw [map_nsmul,nsmul_eq_mul,map_nsmul,AddMonoidHom.smul_apply,nsmul_eq_mul,sq,hd]
  unfold rank
  exact_mod_cast ub

/-- Only field coordinates, their poles, an intersection number, and
    a prime representative of mH-C remain. There is no rank premise. -/
def Projection (e : Divisor Y → ℤ) : Prop :=
  ∃ (T : Divisor Y) (d c : ℕ), 0 < e T ∧ e T = d ∧ Frame (unitCurve T) d c ∧
    ∀ C : Divisor Y, ∃ (E : Divisor Y) (m : ℕ), 0 < e E ∧
      Shift (unitCurve C + unitCurve E) (m • unitCurve T)

theorem projected {e : Divisor Y → ℤ} (he : Balanced e) (h : Projection e) : Envelope e := by
  obtain ⟨T,d,c,p,hd,fr,m⟩ := h
  apply transfer he
  refine ⟨unitCurve T,2*d*c,rayBound he T p hd fr,fun C => ?_⟩
  obtain ⟨E,n,pos,s⟩ := m C
  obtain ⟨k,probe⟩ := positiveTest he E pos
  exact ⟨E,n,k,pos.le,probe,s⟩

def ProjectionWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ e : Divisor Y → ℤ, Balanced e → Projection e

theorem fromProjection (t : Tails) (h : ProjectionWork t) : RankWork t := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb e he
  exact projected he (h s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb e he)

end R27Rank70
end
