import R09Sign76Freeze

namespace Sign76
noncomputable section
variable {X E K P D C L : Type} [CommGroup X] [CommGroup E] [CommGroup K]
  [CommGroup D] [CommGroup C] [CommGroup L] {S : Finset P} {r₁ r₂ : ℕ}

/-! Both uses of the factor two are actual quotients. -/
def pairGroup (w : X) (sq : w ^ 2 = 1) : Subgroup X where
  carrier := {x | x = 1 ∨ x = w}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [← pow_two, sq]
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl (inv_one)
    · exact Or.inr (inv_eq_of_mul_eq_one_right (by rw [← pow_two, sq]))

theorem pairCard (w : X) (ne : w ≠ 1) (sq : w ^ 2 = 1) :
    Nat.card X = Nat.card (X ⧸ pairGroup w sq) * 2 := by
  let f : Bool → pairGroup w sq := fun b =>
    if b then ⟨w, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      have h := congrArg Subtype.val e
      cases a <;> cases b
      · rfl
      · exact False.elim (ne h.symm)
      · exact False.elim (ne h)
      · rfl
    · rintro ⟨x, hx⟩
      rcases hx with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (pairGroup w sq),
    ← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool]

theorem pairQuot (w : X) (sq : w ^ 2 = 1) (i j : X) :
    QuotientGroup.mk' (pairGroup w sq) i = QuotientGroup.mk' (pairGroup w sq) j ↔
    SamePair w i j := by
  rw [← div_eq_one, ← map_div, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  change (i / j = 1 ∨ i / j = w) ↔ _
  rw [div_eq_one, div_eq_iff_eq_mul, mul_comm w j, SamePair]

def rep (w : X) (sq : w ^ 2 = 1) :=
  Function.surjInv (QuotientGroup.mk'_surjective (pairGroup w sq))

theorem takeReps (w : X) (sq : w ^ 2 = 1) {Y : Type} (f : X → Y)
    (sep : ∀ i j, f i = f j → SamePair w i j) :
    Function.Injective (f ∘ rep w sq) := by
  intro i j e
  have h := (pairQuot w sq _ _).mpr (sep (rep w sq i) (rep w sq j) e)
  simpa only [rep, Function.surjInv_eq] using h

theorem pairBound [Finite X] (w : X) (ne : w ≠ 1) (sq : w ^ 2 = 1)
    {Y : Type} [Finite Y] (f : X → Y) (sep : ∀ i j, f i = f j → SamePair w i j) :
    Nat.card X ≤ Nat.card Y * 2 := by
  rw [pairCard w ne sq]
  exact Nat.mul_le_mul_right 2 (Nat.card_le_card_of_injective _ (takeReps w sq f sep))

/-! The class comparison uses the cokernel of squaring. Surjectivity on
two-torsion itself is neither required nor inferred from localization. -/
theorem twoCard (G : Type) [CommGroup G] [Finite G] :
    Nat.card (Two G) = Nat.card (G ⧸ (square G).range) := by
  have a := Subgroup.card_eq_card_quotient_mul_card_subgroup (square G).ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (square G)).toEquiv,
    Nat.mul_comm] at a
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos
    (a.symm.trans (Subgroup.card_eq_card_quotient_mul_card_subgroup (square G).range))

def modSquares (f : C →* L) : C ⧸ (square C).range →* L ⧸ (square L).range :=
  QuotientGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x 2).symm⟩)

theorem localBound [Finite C] [Finite L] (f : C →* L) (surj : Function.Surjective f) :
    Nat.card (Two L) ≤ Nat.card (Two C) := by
  rw [twoCard L, twoCard C]
  apply Nat.card_le_card_of_surjective (modSquares f)
  intro y
  obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective (square L).range y
  obtain ⟨c, rfl⟩ := surj l
  exact ⟨QuotientGroup.mk' _ c, rfl⟩

namespace Arithmetic
variable (A : Arithmetic K P D C L S r₁ r₂)

/-- The preimage of doubled divisors inside the multiplicative group. -/
def evenGroup : Subgroup K := (square D).range.comap A.div

def squares : K →* A.evenGroup :=
  (square K).codRestrict A.evenGroup (fun x => ⟨A.div x, (map_pow A.div x 2).symm⟩)

abbrev V := A.evenGroup ⧸ A.squares.range

def project : A.evenGroup →* A.V := QuotientGroup.mk' _

theorem project_one (x : A.evenGroup) :
    A.project x = 1 ↔ ∃ y : K, (x : K) = y ^ 2 := by
  rw [project, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨y, e⟩
    exact ⟨y, congrArg Subtype.val e.symm⟩
  · rintro ⟨y, e⟩
    exact ⟨y, Subtype.ext e.symm⟩

theorem hasHalf (x : A.evenGroup) : ∃ j : D, j ^ 2 = A.div x :=
  MonoidHom.mem_range.mp (Subgroup.mem_comap.mp x.property)

def half (x : A.evenGroup) := (A.hasHalf x).choose

theorem half_sq (x : A.evenGroup) : A.half x ^ 2 = A.div x := (A.hasHalf x).choose_spec

theorem principal_one (x : K) : A.cl (A.div x) = 1 :=
  (A.principal _).mpr ⟨x, rfl⟩

def halfClass : A.evenGroup →* Two L where
  toFun x := ⟨A.cl (A.half x), by
    change A.cl (A.half x) ^ 2 = 1
    rw [← map_pow, A.half_sq, A.principal_one]⟩
  map_one' := by
    have h : A.half 1 = 1 := A.unique _ _ (by rw [A.half_sq, one_pow]; exact map_one _)
    exact Subtype.ext (show A.cl (A.half 1) = 1 by rw [h, map_one])
  map_mul' x y := by
    have h : A.half (x * y) = A.half x * A.half y := by
      apply A.unique
      rw [A.half_sq, mul_pow, A.half_sq, A.half_sq]
      exact map_mul _ _ _
    apply Subtype.ext
    change A.cl (A.half (x * y)) = A.cl (A.half x) * A.cl (A.half y)
    rw [h, map_mul]

def toClass : A.V →* Two L :=
  QuotientGroup.lift A.squares.range A.halfClass (by
    rintro _ ⟨x, rfl⟩
    have h : A.half (A.squares x) = A.div x := by
      apply A.unique
      rw [A.half_sq]
      exact map_pow A.div x 2
    apply Subtype.ext
    change A.cl (A.half (A.squares x)) = 1
    rw [h, A.principal_one])

theorem toClass_apply (x : A.evenGroup) :
    (A.toClass (A.project x) : L) = A.cl (A.half x) := rfl

theorem toClass_surjective : Function.Surjective A.toClass := by
  rintro ⟨l, h⟩
  obtain ⟨d, rfl⟩ := A.onto l
  change A.cl d ^ 2 = 1 at h
  obtain ⟨x, hx⟩ := (A.principal (d ^ 2)).mp (by rw [map_pow, h])
  let e : A.evenGroup := ⟨x, ⟨d, hx.symm⟩⟩
  refine ⟨A.project e, Subtype.ext ?_⟩
  rw [A.toClass_apply, A.unique (A.half e) d ((A.half_sq e).trans hx)]

def unitLift : A.div.ker →* A.evenGroup :=
  A.div.ker.subtype.codRestrict A.evenGroup (fun u => ⟨1,
    (one_pow 2).trans (MonoidHom.mem_ker.mp u.property).symm⟩)

def fromUnit : A.div.ker →* A.V := A.project.comp A.unitLift

theorem unit_kernel : A.fromUnit.ker = (square A.div.ker).range := by
  ext u
  change A.project (A.unitLift u) = 1 ↔ _
  rw [A.project_one]
  constructor
  · rintro ⟨x, hx⟩
    change (u : K) = x ^ 2 at hx
    have e : A.div x = 1 := by
      apply A.unique
      rw [← map_pow, ← hx, one_pow]
      exact u.property
    exact ⟨⟨x, e⟩, Subtype.ext hx.symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩

theorem bit_kernel : A.bits.ker = (square A.div.ker).range := by
  ext u
  rw [MonoidHom.mem_ker, A.units_kernel]
  exact ⟨fun ⟨v,h⟩ => ⟨v, h.symm⟩, fun ⟨v,h⟩ => ⟨v, h.symm⟩⟩

/-- Exactness at V, including division by the square of a principal generator. -/
theorem middle : A.fromUnit.range = A.toClass.ker := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    have h : A.half (A.unitLift u) = 1 :=
      A.unique _ _ ((A.half_sq _).trans ((MonoidHom.mem_ker.mp u.property).trans
        (one_pow 2).symm))
    apply Subtype.ext
    change A.cl (A.half (A.unitLift u)) = 1
    rw [h, map_one]
  · intro hz
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A.squares.range z
    have e : A.cl (A.half x) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hz)
    obtain ⟨y, hy⟩ := (A.principal _).mp e
    have hu : A.div ((x : K) / y ^ 2) = 1 := by
      rw [map_div, map_pow, hy, A.half_sq, div_eq_one]
    let u : A.div.ker := ⟨(x : K) / y ^ 2, hu⟩
    refine ⟨u, ?_⟩
    have lift : A.unitLift u = x / A.squares y := Subtype.ext rfl
    change A.project (A.unitLift u) = A.project x
    rw [lift, map_div, (A.project_one (A.squares y)).mpr ⟨y, rfl⟩, div_one]

/-- The left arrow is induced by unit inclusion. The two displayed equivalences
identify its source with the bit coordinates and its image with the kernel. -/
abbrev Ubar := A.div.ker ⧸ (square A.div.ker).range

def unitCoordinates : A.Ubar ≃* UnitBits A.rank := by
  unfold Ubar
  rw [← A.bit_kernel]
  exact QuotientGroup.quotientKerEquivOfSurjective _ A.units_onto

def kernelEquiv : A.Ubar ≃* A.toClass.ker := by
  unfold Ubar
  rw [← A.unit_kernel, ← A.middle]
  exact QuotientGroup.quotientKerEquivRange A.fromUnit

def left : A.Ubar →* A.V :=
  QuotientGroup.lift _ A.fromUnit (le_of_eq A.unit_kernel.symm)

theorem left_inj : Function.Injective A.left := by
  intro a b e
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ b
  change A.fromUnit x = A.fromUnit y at e
  rw [← div_eq_one, ← map_div, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    ← A.unit_kernel, MonoidHom.mem_ker, map_div, e, div_eq_one]

theorem exactSequence :
    Function.Injective A.left ∧ A.left.range = A.toClass.ker ∧
    Function.Surjective A.toClass := by
  refine ⟨A.left_inj, ?_, A.toClass_surjective⟩
  rw [← A.middle]
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ u
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨QuotientGroup.mk' _ x, rfl⟩

theorem size :
    Nat.card A.V = 2 ^ (r₁ + r₂ + S.card) * Nat.card (Two L) := by
  have bit : Nat.card Bit = 2 := Nat.card_zmod 2
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup A.toClass.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ A.toClass_surjective).toEquiv,
    ← Nat.card_congr A.kernelEquiv.toEquiv, Nat.card_congr A.unitCoordinates.toEquiv,
    UnitBits, Nat.card_prod, Nat.card_fun, bit, Nat.card_fin, ← A.rank_eq, pow_succ,
    Nat.mul_comm]

theorem finiteV [Finite L] : Finite A.V := by
  apply Nat.finite_of_card_ne_zero
  rw [A.size]
  exact (Nat.mul_pos (by positivity) Nat.card_pos).ne'

theorem upper [Finite C] [Finite L] :
    Nat.card A.V ≤ 2 ^ (r₁ + r₂ + S.card) * Nat.card (Two C) := by
  rw [A.size]
  exact Nat.mul_le_mul_left _ (localBound A.loc A.localizes)

/-- One base for the entire family. This cancels the common offset also at
primes where it has odd or negative valuation. -/
def ratio {z : X → K} {d : D} (h : Corrected A z d) (i : X) : A.evenGroup := by
  refine ⟨z i / z 1, ?_⟩
  obtain ⟨a, ha⟩ := (A.halves _).mp (h i)
  obtain ⟨b, hb⟩ := (A.halves _).mp (h 1)
  refine ⟨a / b, ?_⟩
  change (a / b) ^ 2 = A.div (z i / z 1)
  rw [div_pow, ← ha, ← hb, mul_div_mul_right_eq_div, map_div]

def imageOf {z : X → K} {d : D} (h : Corrected A z d) (i : X) : A.V :=
  A.project (A.ratio h i)

theorem collision {z : X → K} {d : D} (h : Corrected A z d)
    (i j : X) (t : A.evenGroup) (e : A.imageOf h i = A.project t * A.imageOf h j) :
    ∃ x : K, z i = (t : K) * z j * x ^ 2 := by
  unfold imageOf at e
  rw [← map_mul, ← div_eq_one, ← map_div, A.project_one] at e
  obtain ⟨x, hx⟩ := e
  change z i / z 1 / ((t : K) * (z j / z 1)) = x ^ 2 at hx
  rw [← mul_div_assoc, div_div_div_cancel_right, div_eq_iff_eq_mul] at hx
  exact ⟨x, hx.trans (mul_comm _ _)⟩

def minus (q : ℚˣ →* K) : A.evenGroup := by
  refine ⟨q (-1), 1, ?_⟩
  change (1 : D) ^ 2 = A.div (q (-1))
  rw [one_pow]
  apply A.unique
  rw [← map_pow, ← map_pow, neg_one_sq, map_one, map_one, one_pow]

def signClass (q : ℚˣ →* K) : A.V := A.project (A.minus q)

theorem sign_sq (q : ℚˣ →* K) : A.signClass q ^ 2 = 1 := by
  have h : A.minus q ^ 2 = 1 := by
    apply Subtype.ext
    change q (-1) ^ 2 = 1
    rw [← map_pow, neg_one_sq, map_one]
  rw [signClass, ← map_pow, h, map_one]

theorem sign_ne (q : ℚˣ →* K) (ρ : K →* ℝˣ) (neg : ρ (q (-1)) = -1) :
    A.signClass q ≠ 1 := by
  intro e
  obtain ⟨y, hy⟩ := (A.project_one _).mp e
  change q (-1) = y ^ 2 at hy
  rw [hy, map_pow] at neg
  have impossible := congrArg (fun u : ℝˣ => (u : ℝ)) neg
  change (↑(ρ y ^ 2) : ℝ) = -1 at impossible
  rw [Units.val_pow_eq_pow_val] at impossible
  linarith [sq_nonneg (ρ y : ℝ)]

theorem sign_free (q : ℚˣ →* K) (ρ : K →* ℝˣ) (neg : ρ (q (-1)) = -1)
    (v : A.V) : v * A.signClass q ≠ v := by
  intro e
  exact A.sign_ne q ρ neg (mul_left_cancel (e.trans (mul_one _).symm))

abbrev Signed (q : ℚˣ →* K) := A.V ⧸ pairGroup (A.signClass q) (A.sign_sq q)

def signedImage {z : X → K} {d : D} (h : Corrected A z d) (q : ℚˣ →* K) (i : X) :
    A.Signed q :=
  QuotientGroup.mk' _ (A.imageOf h i)

/-- In the signed quotient the only two possible factors are +1 and -1. -/
theorem signedCollision {z : X → K} {d : D} (h : Corrected A z d) (q : ℚˣ →* K)
    (i j : X) (e : A.signedImage h q i = A.signedImage h q j) :
    ∃ a : ℚˣ, (a = 1 ∨ a = -1) ∧ ∃ x : K, z i = q a * z j * x ^ 2 := by
  rcases (pairQuot _ (A.sign_sq q) _ _).mp e with eq | eq
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [map_one]
    exact A.collision h i j 1 (by rw [map_one, one_mul]; exact eq)
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [mul_comm] at eq
    exact A.collision h i j (A.minus q) eq

end Arithmetic

/-- Clear both multipliers in the multiplicative group before applying separation. -/
theorem rescale {w : X} (R : Roster X E K w) (q : ℚˣ →* K)
    (m : X → ℚˣ) (i j : X) (a : ℚˣ) (x : K)
    (h : Adjusted R q m i = q a * Adjusted R q m j * x ^ 2) :
    R.θ i = q (a * m j / m i) * R.θ j * x ^ 2 := by
  apply mul_left_cancel (a := q (m i))
  change Adjusted R q m i = _
  rw [h, Adjusted, map_div, map_mul, ← mul_assoc (q (m i)), ← mul_assoc (q (m i)),
    mul_comm (q (m i)) (_ / _), div_mul_cancel, mul_assoc (q a) (q (m j))]

theorem signedInjective {w : X} (sq : w ^ 2 = 1) (R : Roster X E K w)
    (q : ℚˣ →* K) (sep : Projective R q) (A : Arithmetic K P D C L S r₁ r₂)
    (d : D) (m : X → ℚˣ) (h : Corrected A (Adjusted R q m) d) :
    Function.Injective (A.signedImage h q ∘ rep w sq) := by
  apply takeReps
  intro i j e
  obtain ⟨a, _, x, hx⟩ := A.signedCollision h q i j e
  exact sep i j (a * m j / m i) x (rescale R q m i j a x hx)

theorem ordinaryProof : OrdinaryTarget := by
  intro X E K P D C L _ _ _ _ _ _ _ _ _ r₁ r₂ S w ne sq R sep A d h
  let _ := A.finiteV
  have bound := pairBound w ne sq (A.imageOf h) (by
    intro i j e
    obtain ⟨x, hx⟩ := A.collision h i j 1 (by rw [map_one, one_mul]; exact e)
    exact sep i j x (by simpa using hx))
  refine bound.trans ((Nat.mul_le_mul_right 2 A.upper).trans_eq ?_)
  rw [show 1 + r₁ + r₂ + S.card = (r₁ + r₂ + S.card) + 1 by omega, pow_succ]
  ac_rfl

/-- Positive corrections suffice. In fact, group cancellation works for
arbitrary nonzero rational corrections, including negative ones. -/
theorem signedGeneral [Finite X] [Finite C] [Finite L]
    (w : X) (ne : w ≠ 1) (sq : w ^ 2 = 1)
    (R : Roster X E K w) (q : ℚˣ →* K) (ρ : K →* ℝˣ)
    (neg : ρ (q (-1)) = -1) (sep : Projective R q)
    (A : Arithmetic K P D C L S r₁ r₂) (d : D)
    (m : X → ℚˣ) (ok : Corrected A (Adjusted R q m) d) :
    Nat.card X ≤ 2 ^ (r₁ + r₂ + S.card) * Nat.card (Two C) := by
  let _ := A.finiteV
  have inj := signedInjective sq R q sep A d m ok
  have le := Nat.card_le_card_of_injective _ inj
  refine le_trans ?_ A.upper
  rw [pairCard w ne sq, pairCard (A.signClass q) (A.sign_ne q ρ neg) (A.sign_sq q)]
  exact Nat.mul_le_mul_right 2 le

theorem signedProof : SignedTarget := by
  intro X E K P D C L _ _ _ _ _ _ _ _ _ r₁ r₂ w ne sq R q ρ neg sep A d m _ ok
  simpa only [Finset.card_empty, Nat.add_zero] using signedGeneral w ne sq R q ρ neg sep A d m ok

theorem comparison : Target := ⟨signedProof, ordinaryProof⟩
end
end Sign76
