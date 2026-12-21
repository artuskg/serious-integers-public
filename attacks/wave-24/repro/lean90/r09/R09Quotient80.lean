import R09Quotient80Freeze

/-! The edge construction. No counting is used to obtain the inverse. -/
noncomputable section
open Function
namespace R09Quotient80

/-- A two-point kernel is the line of the indicated element. -/
theorem lineKernel {G H : Type} [CommGroup G] [CommGroup H] (g : G →* H)
    (w : G) (hw : w ≠ 1) (k : ∀ x, g x = 1 ↔ x = 1 ∨ x = w) :
    g.ker = Subgroup.zpowers w ∧ Nat.card g.ker = 2 := by
  constructor
  · refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ((k w).mpr (Or.inr rfl)))
    intro x hx
    rcases (k x).mp hx with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  · apply (Nat.card_eq_two_iff' (1 : g.ker)).mpr
    refine ⟨⟨w,(k w).mpr (Or.inr rfl)⟩,fun e => hw (congrArg Subtype.val e),?_⟩
    intro y hy
    exact Subtype.ext (((k y.val).mp y.property).resolve_left (fun e => hy (Subtype.ext e)))

namespace Data
variable {E : Cubic} {w : E.Marks} (D : Data E w)

theorem normalized (a b : D.Pair) (h : D.H a b) :
    D.incl (D.normalize a b h) = D.scalar (D.corrector a b h).val * D.ratio a b ∧
    ∀ c : SF, (∃ v, D.incl v = D.scalar c.val * D.ratio a b) → c = D.corrector a b h :=
  ⟨(D.correction h).exists.choose_spec.choose_spec,
    fun _ hc => (D.correction h).unique hc (D.correction h).exists.choose_spec⟩

/-- Two unramified outputs differing by a rational factor agree. -/
theorem cancelScalar {v u : D.K.V} {p q : ℚˣ} {t : D.U}
    (hv : D.incl v = D.scalar p * t) (hu : D.incl u = D.scalar q * t) : v = u := by
  apply div_eq_one.mp
  apply D.rationalUnramified _ (p / q)
  rw [map_div,hv,hu,map_div,mul_div_mul_right_eq_div]

theorem formula (x : E.A) : ∃ q, D.incl (D.f x) =
    D.scalar q * (D.theta (D.pick x) / D.theta (D.pick 1)) :=
  ⟨_, (D.normalized _ _ (D.sameDelta (D.picked x) (D.picked 1))).1⟩

/-- Invariance is established before injectivity of the edge. -/
theorem comparePair {x y : E.A} {a : D.Pair} (ha : D.rep D.delta x a)
    (he : x = y ∨ x = y * omegaChar w) {v : D.K.V} {p : ℚˣ}
    (hv : D.incl v = D.scalar p * (D.theta a / D.theta (D.pick 1))) : v = D.f y := by
  obtain ⟨q,hq⟩ := D.pairChange ha (D.picked y) he
  obtain ⟨r,hr⟩ := D.formula y
  apply D.cancelScalar (p := p*q) _ hr
  rw [hv,hq,map_mul,mul_div_assoc,mul_assoc]

theorem representative (x : E.A) (a : D.Pair) (ha : D.rep D.delta x a) :
    D.normalize a (D.pick 1) (D.sameDelta ha (D.picked 1)) = D.f x :=
  D.comparePair ha (Or.inl rfl) (D.normalized _ _ (D.sameDelta ha (D.picked 1))).1

theorem orbit (x : E.A) : D.f (x * omegaChar w) = D.f x := by
  obtain ⟨_,hv⟩ := D.formula (x * omegaChar w)
  exact D.comparePair (D.picked _) (Or.inr rfl) hv

theorem fibre (x y : E.A) (h : D.r x = D.r y) : D.f x = D.f y := by
  have he : D.r (x / y) = 1 := by rw [map_div]; exact div_eq_one.mpr h
  rcases (D.restriction _).mp he with e | e
  · rw [div_eq_one.mp e]
  · rw [div_eq_iff_eq_mul.mp e,mul_comm,D.orbit]

theorem through (x : E.A) : D.P (D.f x) = D.r x := by
  obtain ⟨q,hq⟩ := D.formula x
  change D.edge (D.incl (D.f x)) = _
  rw [hq,map_mul,D.rationalEdge,one_mul,D.edgeRatio (D.picked x) (D.picked 1)]

/-- The two lines live on the same projective line. The rescaling is
by a single norm before the universal finite-prime test. -/
theorem liftIndefinite (v : D.K.V) (hv : D.indefinite (D.pick 1) v) :
    ∃ x, D.f x = v := by
  obtain ⟨z,hz,i,j,hij,hi,hj⟩ := D.twoLines hv
  obtain ⟨a,ha⟩ := D.recover hz hij hi hj
  let ν := D.normRatio a (D.pick 1)
  have hall : ∀ p, D.localSquare a (D.pick 1) ν p := D.divideIdentity hz ha
  obtain ⟨x,hx⟩ := D.classify (D.picked 1) hall
  obtain ⟨t,ht⟩ := D.pairRatio hz ha ν
  exact ⟨x,(D.comparePair hx (Or.inl rfl) ht).symm⟩

theorem onto : Surjective D.f :=
  fun v => D.liftIndefinite v (D.inertia D.roster.choose_spec.1 (D.picked 1) v)

theorem edgeInjective : Injective D.P := by
  intro v u h
  obtain ⟨x,rfl⟩ := D.onto v
  obtain ⟨y,rfl⟩ := D.onto u
  rw [D.through,D.through] at h
  exact D.fibre x y h

theorem image : D.P.range = D.r.range := by
  ext l
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := D.onto v
    exact ⟨x,(D.through x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,D.through x⟩

def F : E.A →* D.K.V where
  toFun := D.f
  map_one' := D.edgeInjective (by rw [D.through,map_one,map_one])
  map_mul' x y := D.edgeInjective (by rw [D.through,map_mul,map_mul,D.through,D.through])

theorem trivialIff (x : E.A) : D.F x = 1 ↔ D.r x = 1 := by
  change D.f x = 1 ↔ _
  rw [← D.edgeInjective.eq_iff,D.through,map_one]

theorem kernel : D.F.ker = D.r.ker := by
  ext x
  exact D.trivialIff x

theorem line : D.r.ker = Subgroup.zpowers (omegaChar w) ∧ Nat.card D.r.ker = 2 :=
  lineKernel D.r _ (fun h => w.property (Subtype.ext h)) D.restriction

def onOrd := D.F.comp E.X.subtype

theorem ordLine : D.onOrd.ker = Subgroup.zpowers w.val ∧ Nat.card D.onOrd.ker = 2 := by
  apply lineKernel D.onOrd w.val w.property
  intro x
  change D.F x.val = 1 ↔ _
  rw [D.trivialIff,D.restriction]
  exact or_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem ordinaryIff (x : E.A) : D.f x ∈ D.K.psi ↔ x ∈ E.X := by
  constructor
  · intro hx
    change E.ev x = 1
    funext i
    obtain ⟨j,hj⟩ := D.extendsReal i
    rw [← hj, ← D.through]
    exact D.positiveEdge _ hx j
  · intro hx
    obtain ⟨q,hq⟩ := D.formula x
    exact D.signRatio (D.picked x) (D.picked 1) hx _ q hq

theorem ordinary : D.onOrd.range = D.K.psi := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact (D.ordinaryIff x.val).mpr x.property
  · intro hv
    obtain ⟨x,rfl⟩ := D.onto v
    exact ⟨⟨x,(D.ordinaryIff x).mp hv⟩,rfl⟩

/-- The forward hom and its inverse are actual maps on the marked quotient. -/
def iso : (E.A ⧸ Subgroup.zpowers (omegaChar w)) ≃* D.K.V :=
  (QuotientGroup.quotientMulEquivOfEq (D.kernel.trans D.line.1).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective D.F D.onto)

theorem forward (x : E.A) : D.iso (QuotientGroup.mk x) = D.f x := rfl

theorem backward (x : E.A) : D.iso.symm (D.f x) = QuotientGroup.mk x :=
  D.iso.symm_apply_apply (QuotientGroup.mk x)

theorem inverseEdge (v : D.K.V) (x : E.A)
    (h : D.iso.symm v = QuotientGroup.mk x) : D.r x = D.P v := by
  have he : v = D.f x := (D.iso.symm_apply_eq.mp h).trans (D.forward x)
  rw [he,D.through]

theorem maps : D.Maps :=
  ⟨D.normalized,D.representative,D.orbit,D.fibre,D.through,D.onto,D.edgeInjective,
    D.image,D.line.1,D.F,fun _ => rfl,D.kernel,D.ordLine.1,D.ordinary,
    D.iso,D.forward,D.backward,D.inverseEdge⟩
end Data

/-! The numerical step. -/
theorem countHom {G H : Type} [CommGroup G] [CommGroup H] (g : G →* H) :
    Nat.card G = Nat.card g.range * Nat.card g.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv]

/-- Identify the pullback kernel with the ordinary dual, including its group law. -/
def ordinaryDual {n : ℕ} (C : Classes n) : (C.ordinary →* S) ≃* C.ev.ker :=
  MulEquiv.ofBijective
    ((MonoidHom.compHom' (P := S) C.forget).codRestrict C.ev.ker
      (fun x => by rw [C.dictionary]; exact ⟨x,rfl⟩)) (by
    constructor
    · intro x y h
      ext a
      obtain ⟨b,rfl⟩ := C.onto a
      exact congrArg (fun z : C.ev.ker => z.val b) h
    · rintro ⟨v,hv⟩
      rw [C.dictionary] at hv
      obtain ⟨x,hx⟩ := hv
      exact ⟨x,Subtype.ext hx⟩)

namespace Quartic
variable {s : Sig} (K : Quartic s)
theorem positiveIff (v : K.psi) : v ∈ K.common.ker ↔ v.val ∈ K.Y := by
  change K.ev v.val ⟨0,Nat.zero_lt_succ _⟩ = 1 ↔ K.ev v.val = 1
  constructor
  · intro h
    funext i
    exact (v.property i _).trans h
  · intro h
    rw [h]
    rfl

def kernelEquiv : K.common.ker ≃ K.Y where
  toFun v := ⟨v.val.val,(K.positiveIff v.val).mp v.property⟩
  invFun y :=
    let v : K.psi := ⟨y.val,by
      intro i j
      rw [show K.ev y.val = 1 from y.property]
      rfl⟩
    ⟨v,(K.positiveIff v).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rangeTwo (h : K.negative) : Nat.card K.common.range = 2 := by
  obtain ⟨v,hv⟩ := h
  have onto : Surjective K.common := by
    intro t
    rcases binary t with rfl | rfl
    · exact ⟨1,map_one _⟩
    · exact ⟨⟨v,fun i j => (hv i).trans (hv j).symm⟩,hv _⟩
  exact (Nat.card_congr (Equiv.ofBijective (fun u : K.common.range => u.val)
    ⟨Subtype.val_injective,fun t => ⟨⟨t,onto t⟩,rfl⟩⟩)).trans signSize

theorem rangeOne (h : ¬ K.negative) : Nat.card K.common.range = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨1,?_⟩
  rintro ⟨_,v,rfl⟩
  apply Subtype.ext
  change K.common v = 1
  rcases binary (K.common v) with he | he
  · exact he
  · exact (h ⟨v.val,fun i => (v.property i ⟨0,Nat.zero_lt_succ _⟩).trans he⟩).elim

theorem psiCount : Nat.card K.psi = Nat.card K.common.range * K.h := by
  rw [countHom K.common,Nat.card_congr K.kernelEquiv]
  rfl
end Quartic

namespace Data
variable {E : Cubic} {w : E.Marks} (D : Data E w)
theorem narrow : 2 * D.K.hp = E.hp := by
  have h : Nat.card D.F.range = D.K.hp :=
    Nat.card_congr (Equiv.ofBijective (fun v : D.F.range => v.val)
      ⟨Subtype.val_injective,fun v => ⟨⟨v,D.onto v⟩,rfl⟩⟩)
  unfold Cubic.hp
  rw [countHom D.F,h,D.kernel,D.line.2,mul_comm]

theorem ordinaryCount : E.h = 2 * Nat.card D.K.psi := by
  unfold Cubic.h
  rw [countHom D.onOrd,D.ordinary,D.ordLine.2,mul_comm]

theorem counts : D.Counts := by
  have ctl := D.ordinaryCount
  rw [D.K.psiCount, ← mul_assoc] at ctl
  have pos : 0 < D.K.h := Nat.card_pos
  have dich : (E.h = 4 * D.K.h ↔ D.K.negative) ∧
      (E.h = 2 * D.K.h ∨ E.h = 4 * D.K.h) := by
    by_cases n : D.K.negative
    · rw [D.K.rangeTwo n] at ctl
      exact ⟨iff_of_true ctl n,Or.inr ctl⟩
    · rw [D.K.rangeOne n,mul_one] at ctl
      exact ⟨iff_of_false (by omega) n,Or.inl ctl⟩
  refine ⟨D.narrow,D.ordinaryCount,Nat.card_congr D.K.kernelEquiv,ctl,
    dich.1,dich.2,le_min ?_ ?_⟩
  · rcases dich.2 with h | h <;> omega
  · rw [D.narrow]
    exact Nat.card_le_card_of_injective (fun x : E.X => x.val) Subtype.val_injective

/-- Ordinary inverse on the exact image, with no cardinality argument. -/
def ordIso : (E.X ⧸ Subgroup.zpowers w.val) ≃* D.K.psi :=
  ((QuotientGroup.quotientMulEquivOfEq D.ordLine.1.symm).trans
    (QuotientGroup.quotientKerEquivRange D.onOrd)).trans (MulEquiv.subgroupCongr D.ordinary)

end Data

/-! Uniform transfer to all nonidentity ordinary characters. -/
theorem markNumber (E : Cubic) [Fintype E.Marks] : Fintype.card E.Marks = E.h - 1 := by
  classical
  let := Fintype.ofFinite E.X
  unfold Cubic.h
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_subtype_compl (fun x : E.X => x = 1)
  rw [Fintype.card_subtype_eq] at h
  exact h

theorem effective (h B : ℕ) (ineq : h * (h - 1) ≤ 4 * B) : Transfer h B := by
  unfold Transfer
  cases h with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one] at ineq
    have t : 2*n+1 ≤ Nat.sqrt (1+16*B) := Nat.le_sqrt.mpr (by nlinarith)
    omega

theorem marked (E : Cubic) [Fintype E.Marks] (D : Family E) :
    E.h * (E.h - 1) ≤ 4 * mass D := by
  calc
    E.h * (E.h - 1) = ∑ _w : E.Marks, E.h := by simp [markNumber,mul_comm]
    _ ≤ ∑ w, 4 * (D w).K.h :=
      Finset.sum_le_sum fun w _ => le_trans (D w).counts.2.2.2.2.2.2 (min_le_left _ _)
    _ = 4 * mass D := (Finset.mul_sum _ _ _).symm

theorem fallback (E : Cubic) (D : Family E) (B : ℕ)
    (h : 1 < E.h → ∃ w, (D w).K.h ≤ B) : E.h ≤ max 1 (4*B) := by
  by_cases p : 1 < E.h
  · obtain ⟨w,hw⟩ := h p
    exact le_trans ((D w).counts.2.2.2.2.2.2.trans (min_le_left _ _))
      ((Nat.mul_le_mul_left 4 hw).trans (le_max_right _ _))
  · exact le_trans (le_of_not_gt p) (le_max_left _ _)

theorem bridge (E : Cubic) [Fintype E.Marks] (D : Family E) : Bridge E D := by
  have hb := marked E D
  refine ⟨markNumber E,?_,hb,fun B h => effective _ _ (hb.trans (Nat.mul_le_mul_left 4 h)),
    fallback E D,?_⟩
  · intro h
    have z : Fintype.card E.Marks = 0 := by rw [markNumber,h]
    let := Fintype.card_eq_zero_iff.mp z
    simp [mass]
  · intro I inst u e h
    have t : mass D = 3 * ∑ i, u i := by
      calc
        _ = ∑ x : I × Fin 3, u x.1 := Fintype.sum_equiv e _ _ h
        _ = _ := by simp [Fintype.sum_prod_type,Finset.mul_sum]
    rw [t,← mul_assoc] at hb
    refine ⟨t,hb,?_⟩
    intro B hB
    apply effective
    rw [← mul_assoc]
    exact hb.trans (Nat.mul_le_mul_left _ hB)

theorem construction : Target :=
  ⟨fun _ _ D => ⟨D.maps,D.counts⟩,bridge⟩
end R09Quotient80
