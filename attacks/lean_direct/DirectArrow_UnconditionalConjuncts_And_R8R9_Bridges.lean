import EffectiveFaltingsCosets
import SzpiroConjecture
import MordellPlaneCurves
import EffectiveMordell
import UniformBombieriLang
import UniformMordellCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

open scoped BigOperators

/-!
# Unconditional Archive Conjuncts & `R8`/`R9` Exact-Bridge `[lean-direct]` Bundle

Proves directly against unmodified `statements_only` modules in Lean `4.34.1` + Mathlib `v4.34.1`:
1. `effectiveFaltingsCosets_jump_computable`: unconditional computability conjunct of
   `EffectiveFaltingsCosets.ExplicitWith vojtaConst`.
2. `szpiroConjecture_constantComputable`: unconditional `SzpiroConjecture.ConstantComputable`
   conjunct of `SzpiroConjecture.Statement`.
3. `effectiveFaltingsCosets_cutOutInWeight_implies_offCosets`: internal collapse from
   `EffectiveFaltingsCosets.CutOutInWeight` to the `OffCosetsWith` conjunct of `AckermannBounds`.
4. `mordellPlaneCurves_iff_effectiveMordell_plane` and
   `effectiveMordell_iff_mordellPlaneCurves_and_planeGenus`: exact bidirectional `R8` equivalence
   between `MordellPlaneCurves.Statement` and `EffectiveMordell.Arithmetic.CurveHeights.Plane`.
5. `uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound` and
   `uniformBombieriLang_count_le_uniformMordellCount_degreeBound`: exact `R9` Ackermann domination
   from `UniformBombieriLang` (`ack 23 (σ + 1)`) to `UniformMordellCount`'s `degreeBound`.
-/

/-! ## Section 1: Primitive-Recursive Combinators -/

private theorem primrec_natPow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (acc : ℕ) => p.1 * acc) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hiter : Primrec (fun p : ℕ × ℕ => (fun acc : ℕ => p.1 * acc)^[p.2] 1) :=
    Primrec.snd.nat_iterate (Primrec.const 1) hstep
  have heq : ∀ p : ℕ × ℕ, (fun acc : ℕ => p.1 * acc)^[p.2] 1 = p.1 ^ p.2 := by
    rintro ⟨a, b⟩
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      exact Nat.mul_comm _ _
  exact hiter.of_eq heq

private theorem primrec_add {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private theorem primrec_mul {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg

private theorem primrec_pow {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x ^ g x) :=
  primrec_natPow.comp hf hg

private theorem primrec_sum_range {f : ℕ → ℕ} (hf : Primrec f) :
    Primrec (fun n : ℕ => ∑ j ∈ Finset.range n, f j) := by
  have hstep : Primrec₂ (fun j acc : ℕ => acc + f j) :=
    primrec_add Primrec.snd (hf.comp Primrec.fst)
  have hrec : Primrec (Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + f j)) :=
    Primrec.nat_rec₁ 0 hstep
  refine hrec.of_eq ?_
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    change Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + f j) n + f n =
      ∑ j ∈ Finset.range (n + 1), f j
    rw [ih, Finset.sum_range_succ]

/-! ## Section 2: Unconditional Conjunct #1 (`EffectiveFaltingsCosets` Computability) -/

private theorem primrec_efcJump {G : ℕ → ℕ} (hG : Primrec G) :
    Primrec (EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump G) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (x : ℕ) => G x) := hG.comp Primrec.snd
  have h99 : Primrec (fun b : ℕ => G^[99] b) :=
    (Primrec.const 99).nat_iterate Primrec.id hstep
  have hjump : Primrec (fun b : ℕ => G^[G^[99] b] b) :=
    h99.nat_iterate Primrec.id hstep
  exact hjump.of_eq (fun _ => rfl)

private theorem primrec_efcJump_iterate {G : ℕ → ℕ} (hG : Primrec G) :
    ∀ j : ℕ, Primrec
      (EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[j] G)
  | 0 => hG
  | j + 1 => by
      rw [Function.iterate_succ_apply']
      exact primrec_efcJump (primrec_efcJump_iterate hG j)

private theorem primrec_constantSizeC :
    Primrec EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC := by
  have hk4 : Primrec (fun k : ℕ => k + 4) := primrec_add Primrec.id (Primrec.const 4)
  have h1 : Primrec (fun k : ℕ => 2 ^ (k + 4)) := primrec_pow (Primrec.const 2) hk4
  have h2 : Primrec (fun k : ℕ => 2 ^ 2 ^ (k + 4)) := primrec_pow (Primrec.const 2) h1
  have h3 : Primrec (fun k : ℕ => 2 ^ 2 ^ 2 ^ (k + 4)) := primrec_pow (Primrec.const 2) h2
  exact h3.of_eq (fun _ => rfl)

private def efcDiagB (k : ℕ) : ℕ := k ^ 2

private def efcDiagE (k : ℕ) : ℕ :=
  100 * (efcDiagB k + 1) * k *
    (10 ^ 4 * (efcDiagB k) ^ 2 * (2 * efcDiagB k) ^ efcDiagB k * k + 1)

private def efcDiagAb (k : ℕ) : ℕ :=
  4 * k * (5 + (efcDiagB k + 2) * efcDiagE k + 2 * efcDiagB k)

private def efcDiagH (k : ℕ) : ℕ :=
  (3 ^ (25 + efcDiagB k) * (efcDiagE k) ^ (efcDiagB k + 2)) ^ (8 * k ^ 2)

private def efcDiagY (k : ℕ) : ℕ :=
  7 * k * efcDiagH k * efcDiagB k * (efcDiagE k) ^ 3 * (efcDiagAb k) ^ 2

private def efcDiagOut (k : ℕ) : ℕ :=
  100 * efcDiagB k * k * (efcDiagE k) ^ 3 * efcDiagAb k * (efcDiagY k) ^ (2 * efcDiagB k) + 100

private theorem primrec_efcDiagB : Primrec efcDiagB :=
  (primrec_pow Primrec.id (Primrec.const 2)).of_eq (fun _ => rfl)

private theorem primrec_efcDiagE : Primrec efcDiagE := by
  have hb1 : Primrec (fun k : ℕ => efcDiagB k + 1) :=
    primrec_add primrec_efcDiagB (Primrec.const 1)
  have hleft : Primrec (fun k : ℕ => 100 * (efcDiagB k + 1) * k) :=
    primrec_mul (primrec_mul (Primrec.const 100) hb1) Primrec.id
  have hbsq : Primrec (fun k : ℕ => (efcDiagB k) ^ 2) :=
    primrec_pow primrec_efcDiagB (Primrec.const 2)
  have h2b : Primrec (fun k : ℕ => 2 * efcDiagB k) :=
    primrec_mul (Primrec.const 2) primrec_efcDiagB
  have h2bpow : Primrec (fun k : ℕ => (2 * efcDiagB k) ^ efcDiagB k) :=
    primrec_pow h2b primrec_efcDiagB
  have hinner0 : Primrec (fun k : ℕ => 10 ^ 4 * (efcDiagB k) ^ 2) :=
    primrec_mul (Primrec.const (10 ^ 4)) hbsq
  have hinner1 : Primrec (fun k : ℕ =>
      10 ^ 4 * (efcDiagB k) ^ 2 * (2 * efcDiagB k) ^ efcDiagB k * k) :=
    primrec_mul (primrec_mul hinner0 h2bpow) Primrec.id
  have hright : Primrec (fun k : ℕ =>
      10 ^ 4 * (efcDiagB k) ^ 2 * (2 * efcDiagB k) ^ efcDiagB k * k + 1) :=
    primrec_add hinner1 (Primrec.const 1)
  exact (primrec_mul hleft hright).of_eq (fun _ => rfl)

private theorem primrec_efcDiagAb : Primrec efcDiagAb := by
  have h4k : Primrec (fun k : ℕ => 4 * k) := primrec_mul (Primrec.const 4) Primrec.id
  have hb2E : Primrec (fun k : ℕ => (efcDiagB k + 2) * efcDiagE k) :=
    primrec_mul (primrec_add primrec_efcDiagB (Primrec.const 2)) primrec_efcDiagE
  have h2b : Primrec (fun k : ℕ => 2 * efcDiagB k) :=
    primrec_mul (Primrec.const 2) primrec_efcDiagB
  have hsum : Primrec (fun k : ℕ => 5 + (efcDiagB k + 2) * efcDiagE k + 2 * efcDiagB k) :=
    primrec_add (primrec_add (Primrec.const 5) hb2E) h2b
  exact (primrec_mul h4k hsum).of_eq (fun _ => rfl)

private theorem primrec_efcDiagH : Primrec efcDiagH := by
  have h3pow : Primrec (fun k : ℕ => 3 ^ (25 + efcDiagB k)) :=
    primrec_pow (Primrec.const 3) (primrec_add (Primrec.const 25) primrec_efcDiagB)
  have hEpow : Primrec (fun k : ℕ => (efcDiagE k) ^ (efcDiagB k + 2)) :=
    primrec_pow primrec_efcDiagE (primrec_add primrec_efcDiagB (Primrec.const 2))
  have hexp : Primrec (fun k : ℕ => 8 * k ^ 2) :=
    primrec_mul (Primrec.const 8) (primrec_pow Primrec.id (Primrec.const 2))
  exact (primrec_pow (primrec_mul h3pow hEpow) hexp).of_eq (fun _ => rfl)

private theorem primrec_efcDiagY : Primrec efcDiagY := by
  have h1 : Primrec (fun k : ℕ => 7 * k * efcDiagH k * efcDiagB k) :=
    primrec_mul (primrec_mul (primrec_mul (Primrec.const 7) Primrec.id) primrec_efcDiagH)
      primrec_efcDiagB
  have hE3 : Primrec (fun k : ℕ => (efcDiagE k) ^ 3) :=
    primrec_pow primrec_efcDiagE (Primrec.const 3)
  have hAb2 : Primrec (fun k : ℕ => (efcDiagAb k) ^ 2) :=
    primrec_pow primrec_efcDiagAb (Primrec.const 2)
  exact (primrec_mul (primrec_mul h1 hE3) hAb2).of_eq (fun _ => rfl)

private theorem primrec_comparisonConstantDiagonal :
    Primrec
      EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal := by
  have h1 : Primrec (fun k : ℕ => 100 * efcDiagB k * k) :=
    primrec_mul (primrec_mul (Primrec.const 100) primrec_efcDiagB) Primrec.id
  have hE3 : Primrec (fun k : ℕ => (efcDiagE k) ^ 3) :=
    primrec_pow primrec_efcDiagE (Primrec.const 3)
  have hYpow : Primrec (fun k : ℕ => (efcDiagY k) ^ (2 * efcDiagB k)) :=
    primrec_pow primrec_efcDiagY (primrec_mul (Primrec.const 2) primrec_efcDiagB)
  have hprod : Primrec (fun k : ℕ =>
      100 * efcDiagB k * k * (efcDiagE k) ^ 3 * efcDiagAb k *
        (efcDiagY k) ^ (2 * efcDiagB k) + 100) :=
    primrec_add (primrec_mul (primrec_mul (primrec_mul h1 hE3) primrec_efcDiagAb) hYpow)
      (Primrec.const 100)
  exact hprod.of_eq (fun _ => rfl)

private theorem primrec_auxiliaryConstant :
    Primrec EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant := by
  have hlin : Primrec (fun m : ℕ => 100000 * m + 100000) :=
    primrec_add (primrec_mul (Primrec.const 100000) Primrec.id) (Primrec.const 100000)
  have h1 : Primrec (fun m : ℕ => 2 ^ (100000 * m + 100000)) :=
    primrec_pow (Primrec.const 2) hlin
  have h2 : Primrec (fun m : ℕ => 2 ^ 2 ^ (100000 * m + 100000)) :=
    primrec_pow (Primrec.const 2) h1
  exact h2.of_eq (fun _ => rfl)

private theorem primrec_constantM {D P : ℕ → ℕ} (hD : Primrec D) (hP : Primrec P) :
    Primrec (EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantM D P) := by
  have hargD : Primrec (fun k : ℕ => 20 * k ^ 4) :=
    primrec_mul (Primrec.const 20) (primrec_pow Primrec.id (Primrec.const 4))
  have hargP : Primrec (fun k : ℕ => 2 * k * D (20 * k ^ 4)) :=
    primrec_mul (primrec_mul (Primrec.const 2) Primrec.id) (hD.comp hargD)
  exact (hP.comp hargP).of_eq (fun _ => rfl)

private theorem primrec_constantC {F : ℕ → ℕ} (hF : Primrec F) :
    Primrec (EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC F) := by
  have hF1 : Primrec (fun k : ℕ =>
      F (EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC k) + 1) :=
    primrec_add (hF.comp primrec_constantSizeC) (Primrec.const 1)
  exact (primrec_mul hF1 primrec_constantSizeC).of_eq (fun _ => rfl)

private theorem primrec_constantH {F : ℕ → ℕ} (hF : Primrec F) :
    Primrec (EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH F) := by
  have hk8 : Primrec (fun k : ℕ => k ^ 8) := primrec_pow Primrec.id (Primrec.const 8)
  have hFarg : Primrec (fun k : ℕ => 1000 * k ^ 8) := primrec_mul (Primrec.const 1000) hk8
  have hF1 : Primrec (fun k : ℕ => F (1000 * k ^ 8) + 1) :=
    primrec_add (hF.comp hFarg) (Primrec.const 1)
  have hbase : Primrec (fun k : ℕ => 10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) :=
    primrec_mul (primrec_mul (Primrec.const (10 ^ 4)) hk8) hF1
  exact (primrec_pow hbase (Primrec.const 2)).of_eq (fun _ => rfl)

private theorem primrec_constantZero :
    Primrec EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero :=
  primrec_constantH
    (primrec_constantC
      (primrec_constantM primrec_comparisonConstantDiagonal primrec_auxiliaryConstant))

private theorem primrec_blockSize :
    Primrec EffectiveFaltingsCosets.Arithmetic.blockSize := by
  have hk1 : Primrec (fun k : ℕ => k + 1) := primrec_add Primrec.id (Primrec.const 1)
  have hk2 : Primrec (fun k : ℕ => k + 2) := primrec_add Primrec.id (Primrec.const 2)
  have hprim : Primrec EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant :=
    (primrec_mul (Primrec.const 16) (primrec_pow hk1 (Primrec.const 3))).of_eq (fun _ => rfl)
  have hnorm : Primrec EffectiveFaltingsCosets.Arithmetic.normFormConstant :=
    (primrec_mul (Primrec.const 16) (primrec_pow hk2 (Primrec.const 5))).of_eq (fun _ => rfl)
  have hcRelDiag : Primrec (fun k : ℕ => EffectiveFaltingsCosets.Arithmetic.cRel k k) :=
    (primrec_mul
      (primrec_mul (Primrec.const 128) (primrec_pow hk2 (Primrec.const 2)))
      (primrec_pow hk2 (Primrec.const 5))).of_eq (fun _ => rfl)
  have hfront : Primrec (fun k : ℕ => 32 * (k + 1) ^ 2) :=
    primrec_mul (Primrec.const 32) (primrec_pow hk1 (Primrec.const 2))
  have hsum : Primrec (fun k : ℕ =>
      EffectiveFaltingsCosets.Arithmetic.cRel k k +
        EffectiveFaltingsCosets.Arithmetic.normFormConstant k +
        EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant k) :=
    primrec_add (primrec_add hcRelDiag hnorm) hprim
  exact (primrec_mul hfront hsum).of_eq (fun _ => rfl)

private theorem primrec_vojtaBaseBound :
    Primrec
      (EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound
        EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
        EffectiveFaltingsCosets.Arithmetic.blockSize) := by
  have hk2 : Primrec (fun k : ℕ => k + 2) := primrec_add Primrec.id (Primrec.const 2)
  have hlead : Primrec (fun k : ℕ => (k + 2) ^ (k + 2)) := primrec_pow hk2 hk2
  have hterm : Primrec (fun j : ℕ =>
      (EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
          (EffectiveFaltingsCosets.Arithmetic.blockSize j) + 1) *
        (EffectiveFaltingsCosets.Arithmetic.blockSize j + 1)) :=
    primrec_mul
      (primrec_add (primrec_constantZero.comp primrec_blockSize) (Primrec.const 1))
      (primrec_add primrec_blockSize (Primrec.const 1))
  have hsum : Primrec (fun k : ℕ =>
      ∑ j ∈ Finset.range (k + 1),
        (EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero
            (EffectiveFaltingsCosets.Arithmetic.blockSize j) + 1) *
          (EffectiveFaltingsCosets.Arithmetic.blockSize j + 1)) :=
    (primrec_sum_range hterm).comp Primrec.succ
  exact (primrec_add hlead hsum).of_eq (fun _ => rfl)

private theorem primrec_vojtaConst :
    Primrec EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst :=
  primrec_efcJump_iterate primrec_vojtaBaseBound 7

theorem effectiveFaltingsCosets_jump_computable :
    ∀ j : ℕ, Computable
      (EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[j]
        EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst) :=
  fun j => (primrec_efcJump_iterate primrec_vojtaConst j).to_comp

/-! ## Section 3: Unconditional Conjunct #2 (`SzpiroConjecture.ConstantComputable`) -/

private theorem primrec₂_szpiroTower : Primrec₂ SzpiroConjecture.AbcStatement.tower := by
  have hstep : Primrec₂ (fun (_ : ℕ × ℕ) (y : ℕ) => 2 ^ y) :=
    primrec_pow (Primrec.const 2) Primrec.snd
  have hiter : Primrec (fun p : ℕ × ℕ => (fun y : ℕ => 2 ^ y)^[p.1] p.2) :=
    Primrec.fst.nat_iterate Primrec.snd hstep
  refine hiter.of_eq ?_
  rintro ⟨h, x⟩
  induction h with
  | zero => rfl
  | succ h ih =>
    change (fun y : ℕ => 2 ^ y)^[h + 1] x = 2 ^ SzpiroConjecture.AbcStatement.tower h x
    rw [Function.iterate_succ_apply', ih]

private theorem primrec₂_szpiroSharpConstant :
    Primrec₂ SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant := by
  have h1 : Primrec (fun p : ℕ × ℕ => 100 * (p.1 + 1)) :=
    primrec_mul (Primrec.const 100) (primrec_add Primrec.fst (Primrec.const 1))
  have h2 : Primrec (fun p : ℕ × ℕ => p.1 + p.2) :=
    primrec_add Primrec.fst Primrec.snd
  exact (primrec₂_szpiroTower.comp h1 h2).of_eq (fun ⟨_, _⟩ => rfl)

private theorem primrec₂_szpiroFieldSharpConst :
    Primrec₂
      (SzpiroConjecture.Corollaries.szpiroFieldSharpConst
        SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant) := by
  have hidx : Primrec (fun p : ℕ × ℕ => SzpiroConjecture.Corollaries.szpiroIndex p.2) :=
    (primrec_add (primrec_mul (Primrec.const 36) Primrec.snd) (Primrec.const 40)).of_eq
      (fun _ => rfl)
  have hsharp : Primrec (fun p : ℕ × ℕ =>
      SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant p.1
        (SzpiroConjecture.Corollaries.szpiroIndex p.2)) :=
    primrec₂_szpiroSharpConstant.comp Primrec.fst hidx
  have hout : Primrec (fun p : ℕ × ℕ =>
      7 * SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant p.1
        (SzpiroConjecture.Corollaries.szpiroIndex p.2) + 72) :=
    primrec_add (primrec_mul (Primrec.const 7) hsharp) (Primrec.const 72)
  exact hout.of_eq (fun ⟨_, _⟩ => rfl)

theorem szpiroConjecture_constantComputable :
    SzpiroConjecture.ConstantComputable :=
  Primrec₂.to_comp primrec₂_szpiroFieldSharpConst

/-! ## Section 4: Internal Collapse (`EffectiveFaltingsCosets`) -/

theorem effectiveFaltingsCosets_cutOutInWeight_implies_offCosets :
    EffectiveFaltingsCosets.CutOutInWeight →
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith
      (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5)) := by
  intro hCut g F _ A r c X m n σ law hHom hIFF hLaw hmnr hdegσ hdegLaw P z hCoord hRange
  rcases hCut g F A r c X m n σ law hHom hIFF hLaw hmnr hdegσ hdegLaw P z hCoord hRange with
    ⟨H, hInf, _, _, hSub⟩ | hHeight
  · exact Or.inl ⟨H, hInf, hSub⟩
  · exact Or.inr hHeight

/-! ## Section 5: Exact Bidirectional `R8` Equivalence (`MordellPlaneCurves` ↔ `EffectiveMordell`) -/

private theorem fin2_vec_eta {α : Type} (P : Fin 2 → α) : ![P 0, P 1] = P := by
  funext j
  fin_cases j <;> rfl

theorem mordellPlaneCurves_iff_effectiveMordell_plane :
    MordellPlaneCurves.Statement ↔ EffectiveMordell.Arithmetic.CurveHeights.Plane := by
  constructor
  · intro hM d δ K _ _ i G H hd hδ hG hH P hP j
    subst hd
    have hP' : MvPolynomial.eval ![P 0, P 1] G = 0 := by
      simpa only [fin2_vec_eta P] using hP
    have hmax := hM δ K i G H hδ hG hH (P 0) (P 1) hP'
    fin_cases j
    · exact (max_le_iff.mp hmax).1
    · exact (max_le_iff.mp hmax).2
  · intro hPlane δ K _ _ i G η hδ hG hη x y hxy
    have hpt := hPlane (Module.finrank ℚ K) δ K i G η rfl hδ hG hη ![x, y] hxy
    exact max_le (hpt 0) (hpt 1)

theorem effectiveMordell_iff_mordellPlaneCurves_and_planeGenus :
    EffectiveMordell.Statement ↔
    (MordellPlaneCurves.Statement ∧ EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus) :=
  and_congr_left' mordellPlaneCurves_iff_effectiveMordell_plane.symm

/-! ## Section 6: Exact `R9` Ackermann Domination (`UniformBombieriLang` → `UniformMordellCount`) -/

def umcGood (G : ℕ → ℕ) : Prop :=
  Monotone G ∧ ∀ x : ℕ, x + 2 ≤ G x

private theorem umc_self_le_iterate {G : ℕ → ℕ} (hle : ∀ x : ℕ, x ≤ G x) :
    ∀ (k x : ℕ), x ≤ G^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
      rw [Function.iterate_succ_apply']
      exact (umc_self_le_iterate hle k x).trans (hle _)

private theorem umc_iterate_mono_steps {G : ℕ → ℕ} (hle : ∀ x : ℕ, x ≤ G x)
    {m n : ℕ} (hmn : m ≤ n) (x : ℕ) :
    G^[m] x ≤ G^[n] x := by
  have hsplit : n = (n - m) + m := (Nat.sub_add_cancel hmn).symm
  rw [hsplit, Function.iterate_add_apply]
  exact umc_self_le_iterate hle (n - m) (G^[m] x)

private theorem umc_two_le_iter99 {G : ℕ → ℕ} (hG : umcGood G) (x : ℕ) :
    2 ≤ G^[99] x := by
  have hle : ∀ z : ℕ, z ≤ G z := fun z => by
    have hz := hG.2 z
    omega
  have h1 : 2 ≤ G^[1] x := by
    change 2 ≤ G x
    have hx := hG.2 x
    omega
  exact h1.trans (umc_iterate_mono_steps hle (by decide : 1 ≤ 99) x)

private theorem umc_comp_self_le_jump {G : ℕ → ℕ} (hG : umcGood G) (x : ℕ) :
    G (G x) ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump G x := by
  have hle : ∀ z : ℕ, z ≤ G z := fun z => by
    have hz := hG.2 z
    omega
  change G^[2] x ≤ G^[G^[99] x] x
  exact umc_iterate_mono_steps hle (umc_two_le_iter99 hG x) x

private theorem umc_le_jump {G : ℕ → ℕ} (hG : umcGood G) (x : ℕ) :
    G x ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump G x := by
  have hGx : G x ≤ G (G x) := by
    have h := hG.2 (G x)
    omega
  exact hGx.trans (umc_comp_self_le_jump hG x)

private theorem umcGood_jump {G : ℕ → ℕ} (hG : umcGood G) :
    umcGood (UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump G) := by
  have hle : ∀ z : ℕ, z ≤ G z := fun z => by
    have hz := hG.2 z
    omega
  refine ⟨?_, ?_⟩
  · intro a b hab
    have h99 : G^[99] a ≤ G^[99] b := (hG.1.iterate 99) hab
    have hstep1 : G^[G^[99] a] a ≤ G^[G^[99] a] b := (hG.1.iterate (G^[99] a)) hab
    have hstep2 : G^[G^[99] a] b ≤ G^[G^[99] b] b := umc_iterate_mono_steps hle h99 b
    exact hstep1.trans hstep2
  · intro x
    exact (hG.2 x).trans (umc_le_jump hG x)

private theorem umc_le_jump_iterate :
    ∀ (r : ℕ) {G : ℕ → ℕ}, umcGood G → ∀ x : ℕ,
      G x ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[r] G x
  | 0, _, _, _ => le_rfl
  | r + 1, G, hG, x => by
      rw [Function.iterate_succ_apply]
      exact (umc_le_jump hG x).trans (umc_le_jump_iterate r (umcGood_jump hG) x)

private def umcBase (b : ℕ) : ℕ := ack (4 * b + 21) (b + 5)

private theorem umcGood_base : umcGood umcBase := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact ack_le_ack (by omega) (by omega)
  · intro x
    have hlt : x + 5 < ack (4 * x + 21) (x + 5) := lt_ack_right (4 * x + 21) (x + 5)
    dsimp [umcBase]
    omega

/-- Negative witnesses for `umcGood`: dropping either growth or monotonicity falsifies it. -/
private theorem umcGood_not_without_growth :
    ∃ G : ℕ → ℕ, Monotone G ∧ ¬ umcGood G := by
  refine ⟨fun x => x + 1, fun _ _ h => Nat.add_le_add_right h 1, ?_⟩
  intro h
  have h0 : 0 + 2 ≤ 0 + 1 := h.2 0
  omega

private theorem umcGood_not_without_monotone :
    ∃ G : ℕ → ℕ, (∀ x : ℕ, x + 2 ≤ G x) ∧ ¬ umcGood G := by
  refine ⟨fun x => if x = 0 then 4 else x + 2, ?_, ?_⟩
  · intro x
    dsimp only
    split_ifs <;> omega
  · intro h
    have h01 := h.1 (by decide : 0 ≤ 1)
    norm_num at h01

/-- Public Layer-2 non-vacuity witness confirming both `umcGood` clauses are essential. -/
theorem umcGood_witness_and_counterexamples :
    (∃ G : ℕ → ℕ, umcGood G) ∧
    (∃ G : ℕ → ℕ, Monotone G ∧ ¬ umcGood G) ∧
    (∃ G : ℕ → ℕ, (∀ x : ℕ, x + 2 ≤ G x) ∧ ¬ umcGood G) :=
  ⟨⟨umcBase, umcGood_base⟩, umcGood_not_without_growth, umcGood_not_without_monotone⟩

theorem uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound :
    ∀ b σ : ℕ, σ ≤ ack 20 (b + 5) →
      ack 23 (σ + 1) ≤ UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
  intro b σ hσ
  have h20_lt_21 : ack 20 (b + 5) < ack 21 (b + 5) :=
    ack_strictMono_left (b + 5) (by decide : 20 < 21)
  have h21_le_base : ack 21 (b + 5) ≤ umcBase b :=
    ack_mono_left (b + 5) (by omega : 21 ≤ 4 * b + 21)
  have hσ1_le_y : σ + 1 ≤ umcBase b := by omega
  have hy_pos : 1 ≤ umcBase b := by omega
  have h_ack_le_sq : ack 23 (σ + 1) ≤ umcBase (umcBase b) :=
    ack_le_ack (by omega : 23 ≤ 4 * umcBase b + 21) (by omega : σ + 1 ≤ umcBase b + 5)
  have h_sq_le_jump1 :
      umcBase (umcBase b) ≤
        UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump umcBase b :=
    umc_comp_self_le_jump umcGood_base b
  have h_jump1_le_16 :
      UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump umcBase b ≤
        UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
    change UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump umcBase b ≤
      UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[15 + 1] umcBase b
    rw [Function.iterate_succ_apply]
    exact umc_le_jump_iterate 15 (umcGood_jump umcGood_base) b
  exact h_ack_le_sq.trans (h_sq_le_jump1.trans h_jump1_le_16)

theorem uniformBombieriLang_count_le_uniformMordellCount_degreeBound :
    UniformBombieriLang.Statement →
    ∀ (b : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ),
      N ≤ σ → σ ≤ ack 20 (b + 5) →
      ∀ t : Set k, AlgebraicIndepOn ℚ id t →
      ∀ K : IntermediateField (IntermediateField.adjoin ℚ t) k,
        Module.rank (IntermediateField.adjoin ℚ t) K ≤ σ →
      ∀ X : Set (Fin N → k),
        UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight σ X →
        (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
          (∀ P, (∀ x ∈ X, MvPolynomial.eval x P = 0) → MvPolynomial.aeval ξ P = 0) →
          UniformBombieriLang.BirationalTypes.GeneralType k
            (IntermediateField.adjoin k (Set.range ξ))) →
        (UniformBombieriLang.UniformBounds.GeneralPosition.points (K : Set k) X).encard ≤
          UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
  intro hUBL b k _ _ _ σ N hNσ hσ t ht K hrank X hCut hGen
  have hCount : (UniformBombieriLang.UniformBounds.GeneralPosition.points (K : Set k) X).encard ≤
      (ack 23 (σ + 1) : ENat) :=
    hUBL.2.2 k σ N hNσ t ht K hrank X hCut hGen
  have hDom : (ack 23 (σ + 1) : ENat) ≤
      (UniformMordellCount.Arithmetic.CurveBounds.degreeBound b : ENat) :=
    Nat.cast_le.mpr (uniformBombieriLang_ack23_le_uniformMordellCount_degreeBound b σ hσ)
  exact hCount.trans hDom
