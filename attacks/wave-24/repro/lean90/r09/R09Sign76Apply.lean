import R09Sign76

namespace Sign76
noncomputable section

/-! A realization of the arithmetic interface by finitely supported integer
valuations and an explicit unit decomposition for fields with a real place. -/
variable {P : Type}
abbrev Outside (S : Finset P) := {p : P // p ∉ S}
abbrev Divisors (S : Finset P) := Multiplicative (Outside S →₀ ℤ)

def valuation (S : Finset P) (p : P) (d : Divisors S) : ℤ := by
  classical
  exact if h : p ∉ S then d.toAdd ⟨p, h⟩ else 0

theorem valuation_apply (S : Finset P) (p : Outside S) (d : Divisors S) :
    valuation S p d = d.toAdd p := by
  classical
  simp [valuation, p.property]

theorem valuationHalves {S : Finset P} (d : Divisors S) :
    (∀ p, p ∉ S → Even (valuation S p d)) ↔ ∃ j : Divisors S, d = j ^ 2 := by
  constructor
  · intro h
    let half := d.toAdd.mapRange (fun n : ℤ => n / 2) (by decide)
    refine ⟨Multiplicative.ofAdd half, ?_⟩
    apply Multiplicative.toAdd.injective
    ext p
    have hp := h p p.property
    rw [valuation_apply] at hp
    obtain ⟨k, hk⟩ := hp
    rw [pow_two]
    change d.toAdd p = d.toAdd p / 2 + d.toAdd p / 2
    omega
  · rintro ⟨j, rfl⟩ p hp
    rw [valuation_apply S (⟨p, hp⟩ : Outside S), pow_two]
    exact ⟨j.toAdd ⟨p, hp⟩, rfl⟩

theorem valuationUnique {S : Finset P} (a b : Divisors S) (h : a ^ 2 = b ^ 2) : a = b := by
  apply Multiplicative.toAdd.injective
  ext p
  have e := congrArg (fun d : Divisors S => d.toAdd p) h
  rw [pow_two, pow_two] at e
  change a.toAdd p + a.toAdd p = b.toAdd p + b.toAdd p at e
  omega

abbrev UnitsModel (n : ℕ) := (Fin n → Multiplicative ℤ) × ℤˣ

def parity : Multiplicative ℤ →* Bit where
  toFun x := Multiplicative.ofAdd (x.toAdd : ZMod 2)
  map_one' := by simp
  map_mul' a b := by simp

def torsionBit : ℤˣ →* Bit where
  toFun x := Multiplicative.ofAdd (if x = 1 then 0 else 1)
  map_one' := by simp
  map_mul' x y := by
    rcases Int.units_eq_one_or x with rfl | rfl <;>
      rcases Int.units_eq_one_or y with rfl | rfl <;> decide

def reduceUnits (n : ℕ) : UnitsModel n →* UnitBits n where
  toFun u := (fun i => parity (u.1 i), torsionBit u.2)
  map_one' := by simp [funext_iff]
  map_mul' u v := by simp [funext_iff]

theorem bitCases (b : Bit) : b = 1 ∨ b = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h b.toAdd with e | e
  · exact Or.inl (Multiplicative.toAdd.injective e)
  · exact Or.inr (Multiplicative.toAdd.injective e)

theorem reduceOnto (n : ℕ) : Function.Surjective (reduceUnits n) := by
  rintro ⟨f, s⟩
  have free (i : Fin n) : ∃ a, parity a = f i := by
    rcases bitCases (f i) with e | e
    · exact ⟨1, (map_one parity).trans e.symm⟩
    · exact ⟨Multiplicative.ofAdd 1, by rw [e]; decide⟩
  choose a ha using free
  have tor : ∃ b, torsionBit b = s := by
    rcases bitCases s with rfl | rfl
    · exact ⟨1, map_one torsionBit⟩
    · exact ⟨-1, by decide⟩
  obtain ⟨b, hb⟩ := tor
  exact ⟨(a, b), Prod.ext (funext ha) hb⟩

theorem parityRoot (a : Multiplicative ℤ) (h : parity a = 1) :
    ∃ b : Multiplicative ℤ, a = b ^ 2 := by
  have e : (a.toAdd : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a.toAdd 2).mp e
  refine ⟨Multiplicative.ofAdd k, Multiplicative.toAdd.injective ?_⟩
  rw [pow_two]
  change a.toAdd = k + k
  omega

theorem reduceKernel {n : ℕ} (u : UnitsModel n) :
    reduceUnits n u = 1 ↔ ∃ v : UnitsModel n, u = v ^ 2 := by
  constructor
  · intro e
    have root (i : Fin n) := parityRoot (u.1 i) (congrArg (fun p => p.1 i) e)
    choose a ha using root
    have ht : torsionBit u.2 = 1 := congrArg Prod.snd e
    have eu : u.2 = 1 := by
      rcases Int.units_eq_one_or u.2 with h | h
      · exact h
      · rw [h] at ht
        exact False.elim ((by decide : torsionBit (-1) ≠ 1) ht)
    exact ⟨(a, 1), Prod.ext (funext ha) (by simp [eu])⟩
  · rintro ⟨v, rfl⟩
    have sq (b : Bit) : b ^ 2 = 1 := by rcases bitCases b with rfl | rfl <;> decide
    rw [map_pow]
    exact Prod.ext (funext fun _ => sq _) (sq _)

/-- Remaining arithmetic data. The class maps and unit decomposition are inputs,
while neither a square-class group nor a cardinal estimate is supplied. -/
structure Presentation (K P C L : Type) [CommGroup K] [CommGroup C] [CommGroup L]
    (S : Finset P) (r₁ r₂ : ℕ) where
  div : K →* Divisors S
  cl : Divisors S →* L
  onto : Function.Surjective cl
  principal : ∀ d, cl d = 1 ↔ ∃ x, div x = d
  loc : C →* L
  localizes : Function.Surjective loc
  rank : ℕ
  rank_eq : rank + 1 = r₁ + r₂ + S.card
  units : div.ker ≃* UnitsModel rank

variable {K C L : Type} [CommGroup K] [CommGroup C] [CommGroup L]
  {S : Finset P} {r₁ r₂ : ℕ}

def Presentation.arithmetic (T : Presentation K P C L S r₁ r₂) :
    Arithmetic K P (Divisors S) C L S r₁ r₂ where
  div := T.div
  ord := valuation S
  halves := valuationHalves
  unique := valuationUnique
  cl := T.cl
  onto := T.onto
  principal := T.principal
  loc := T.loc
  localizes := T.localizes
  rank := T.rank
  rank_eq := T.rank_eq
  bits := (reduceUnits T.rank).comp T.units.toMonoidHom
  units_onto := (reduceOnto T.rank).comp T.units.surjective
  units_kernel u := by
    change reduceUnits _ (T.units u) = 1 ↔ _
    rw [reduceKernel]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨T.units.symm v, T.units.injective ?_⟩
      rw [map_pow, MulEquiv.apply_symm_apply, hv]
    · rintro ⟨v, rfl⟩
      exact ⟨T.units v, map_pow _ _ _⟩

theorem halfRoster (w : K) (ne : w ≠ 1) (sq : w ^ 2 = 1) :
    Nat.card (K ⧸ pairGroup w sq) = Nat.card K / 2 := by
  rw [pairCard w ne sq, Nat.mul_div_cancel _ (by decide : 0 < 2)]

section Fields

abbrev Chars (G : Type) [CommGroup G] := G →* ℤˣ

variable {G E F : Type} [CommGroup G] [Finite G] [Field E] [Field F] [CharZero F]

omit [Finite G] in
theorem char_sq (w : Chars G) : w ^ 2 = 1 := by
  apply MonoidHom.ext
  intro i
  rw [pow_two, MonoidHom.mul_apply, ← pow_two]
  exact Int.units_sq _

/-- Characters descend through the square quotient. This is a comparison of
cardinalities, with no restriction isomorphism on the two-torsion subgroup. -/
theorem charCard (G : Type) [CommGroup G] [Finite G] :
    Nat.card (Chars G) = Nat.card (Two G) := by
  let Q := G ⧸ (square G).range
  let π : G →* Q := QuotientGroup.mk' _
  have onto : Function.Surjective π := QuotientGroup.mk'_surjective _
  have exp : Monoid.exponent Q ∣ 2 := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro z
    obtain ⟨x, rfl⟩ := onto z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
  let _ : HasEnoughRootsOfUnity ℤ 2 :=
    ⟨⟨-1, IsPrimitiveRoot.neg_one 0 (by decide)⟩, inferInstance⟩
  let _ : HasEnoughRootsOfUnity ℤ (Monoid.exponent Q) := HasEnoughRootsOfUnity.of_dvd ℤ exp
  let pull : Chars Q → Chars G := fun χ => χ.comp π
  have bij : Function.Bijective pull := by
    refine ⟨fun _ _ h => (MonoidHom.cancel_right onto).mp h, ?_⟩
    intro χ
    have ker : (square G).range ≤ χ.ker := by
      rintro _ ⟨x, rfl⟩
      change χ (x ^ 2) = 1
      rw [map_pow, Int.units_sq]
    exact ⟨QuotientGroup.lift _ χ ker, MonoidHom.ext fun _ => rfl⟩
  rw [twoCard G, ← Nat.card_congr (Equiv.ofBijective pull bij)]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℤ

def rational (F : Type) [Field F] [CharZero F] : ℚˣ →* Fˣ :=
  Units.map (Rat.castHom F).toMonoidHom

def realMap (ρ : F →+* ℝ) : Fˣ →* ℝˣ := Units.map ρ.toMonoidHom

theorem real_neg (ρ : F →+* ℝ) : realMap ρ (rational F (-1)) = -1 := by
  apply Units.ext
  change ρ ((Rat.castHom F) (-1)) = -1
  rw [map_neg, map_one, map_neg, map_one]

theorem fieldApplication [Finite C] (w : Chars G) (ne : w ≠ 1)
    (R : Roster (Chars G) Eˣ Fˣ w) (ρ : F →+* ℝ)
    (sep : Projective R (rational F))
    (T : Presentation Fˣ P C C ∅ r₁ r₂) (different : Divisors (∅ : Finset P))
    (m : Chars G → ℚˣ) (pos : ∀ i, 0 < (m i : ℚ))
    (ok : Corrected T.arithmetic (Adjusted R (rational F) m) different) :
    Nat.card (Two G) ≤ 2 ^ (r₁ + r₂) * Nat.card (Two C) ∧
    (r₁ + r₂ = 4 → Nat.card (Two G) ≤ 16 * Nat.card (Two C)) ∧
    (r₁ + r₂ = 3 → Nat.card (Two G) ≤ 8 * Nat.card (Two C)) := by
  simpa only [charCard G] using consume comparison w ne (char_sq w) R (rational F) (realMap ρ) (real_neg ρ) sep
    T.arithmetic different m pos ok

omit [CharZero F] in
theorem ordinaryApplication [Finite C] [Finite L] (w : Chars G) (ne : w ≠ 1)
    (R : Roster (Chars G) Eˣ Fˣ w) (sep : Ordinary R)
    (T : Presentation Fˣ P C L S r₁ r₂) (offset : Divisors S)
    (ok : Corrected T.arithmetic R.θ offset) (sig : r₁ + r₂ ≤ 4) :
    Nat.card (Two G) ≤ 2 ^ (1 + r₁ + r₂ + S.card) * Nat.card (Two C) ∧
    Nat.card (Two G) ≤ 2 ^ (5 + S.card) * Nat.card (Two C) ∧
    (S.card ≤ 8 → Nat.card (Two G) ≤ 2 ^ 13 * Nat.card (Two C)) ∧
    (S.card ≤ 4 → Nat.card (Two G) ≤ 2 ^ 9 * Nat.card (Two C)) ∧
    (∀ ν : ℕ, S.card ≤ 4 * (1 + ν) →
      Nat.card (Two G) ≤ 2 ^ (9 + 4 * ν) * Nat.card (Two C)) := by
  simpa only [charCard G] using consumeOrdinary comparison w ne (char_sq w) R sep T.arithmetic offset ok sig

/-- Even the types of the field and class group can depend on the chosen twist.
This demand is empty in the singleton case. -/
def Supply (w : Chars G) (c : ℕ) (B : ℝ) : Prop :=
  ∃ (E F P C : Type) (_ : Field E) (_ : Field F) (_ : CharZero F)
    (_ : CommGroup C) (_ : Finite C) (r₁ r₂ : ℕ)
    (R : Roster (Chars G) Eˣ Fˣ w) (_ : F →+* ℝ)
    (T : Presentation Fˣ P C C ∅ r₁ r₂) (d : Divisors (∅ : Finset P))
    (m : Chars G → ℚˣ),
    Projective R (rational F) ∧ (∀ i, 0 < (m i : ℚ)) ∧
    Corrected T.arithmetic (Adjusted R (rational F) m) d ∧
    2 ^ (r₁ + r₂) ≤ c ∧ (Nat.card (Two C) : ℝ) ≤ B

theorem noTwist (one : Nat.card (Two G) = 1) (w : Chars G) : w = 1 := by
  rw [← charCard G] at one
  have sub := Nat.card_eq_one_iff_unique.mp one
  exact sub.1.elim w 1

theorem existsTwist (h : Nat.card (Two G) ≠ 1) : ∃ w : Chars G, w ≠ 1 := by
  by_contra! e
  have : Subsingleton (Chars G) := ⟨fun x y => (e x).trans (e y).symm⟩
  exact h ((charCard G).symm.trans Nat.card_unique)

theorem fieldMajorant (G : Type) [CommGroup G] [Finite G] (c : ℕ) (B : ℝ)
    (supply : ∀ w : Chars G, w ≠ 1 → Supply w c B) :
    (Nat.card (Two G) : ℝ) ≤ max 1 (c * B) := by
  apply majorant
  intro h
  obtain ⟨w, ne⟩ := existsTwist h
  obtain ⟨E, F, P, C, _, _, _, _, _, r₁, r₂, R, ρ, T, d, m, sep, pos, ok, exp, b⟩ :=
    supply w ne
  have le := (fieldApplication w ne R ρ sep T d m pos ok).1.trans
    (Nat.mul_le_mul_right _ exp)
  exact le_trans (by exact_mod_cast le : (Nat.card (Two G) : ℝ) ≤ c * (Nat.card (Two C) : ℝ))
    (mul_le_mul_of_nonneg_left b (by positivity))

/-- The exceptional-set consumer uses ordinary separation only. Taking cap
eight or four gives the two coefficients, including when there is no twist. -/
def OrdinarySupply (w : Chars G) (cap : ℕ) (B : ℝ) : Prop :=
  ∃ (E F P C L : Type) (_ : Field E) (_ : Field F)
    (_ : CommGroup C) (_ : Finite C) (_ : CommGroup L) (_ : Finite L)
    (r₁ r₂ : ℕ) (S : Finset P) (R : Roster (Chars G) Eˣ Fˣ w)
    (T : Presentation Fˣ P C L S r₁ r₂) (d : Divisors S),
    Ordinary R ∧ Corrected T.arithmetic R.θ d ∧ r₁ + r₂ ≤ 4 ∧ S.card ≤ cap ∧
    (Nat.card (Two C) : ℝ) ≤ B

theorem ordinaryMajorant (G : Type) [CommGroup G] [Finite G] (cap : ℕ) (B : ℝ)
    (supply : ∀ w : Chars G, w ≠ 1 → OrdinarySupply w cap B) :
    (Nat.card (Two G) : ℝ) ≤ max 1 (((2 ^ (5 + cap) : ℕ) : ℝ) * B) := by
  apply majorant
  intro h
  obtain ⟨w, ne⟩ := existsTwist h
  obtain ⟨E, F, P, C, L, _, _, _, _, _, _, r₁, r₂, S, R, T, d, sep, ok, sig, hc, b⟩ :=
    supply w ne
  have le := (ordinaryApplication w ne R sep T d ok sig).2.1.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left hc 5)))
  exact le_trans (by exact_mod_cast le :
    (Nat.card (Two G) : ℝ) ≤ ((2 ^ (5 + cap) : ℕ) : ℝ) * (Nat.card (Two C) : ℝ))
    (mul_le_mul_of_nonneg_left b (by positivity))

end Fields
end
end Sign76
