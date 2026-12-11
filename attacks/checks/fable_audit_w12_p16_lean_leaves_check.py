#!/usr/bin/env python3
"""Supplementary verifier for the W12-P04/P16 audit: four clause reductions compiled in Lean 4.34.1.

Companion to attacks/wave-12/fable_audit_w12_p04_p16_lean_addendum.md. It supplements the committed
verifier attacks/checks/fable_audit_w12_p04_p16_check.py and does not replace it.

    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_audit_w12_p16_lean_leaves_check.py           (fast stages, under a second)
    ... --stage lean --checkpoint CKPT.json --resume    (the four Lean stages, two to five minutes)
    ... --stage all                                      (fast stages, then the Lean stages)
    ... --emit DIR                                       (write the three Lean sources to DIR)
    ... --selftest   (checkpoint/resume round trip in a TemporaryDirectory, then mutation controls)

Fast stages (standard library only)
  custody     the audited W12-P16 response (size, SHA-256, literal anchors), the eight archive files
              quoted here, and the lines of earlier reports and modules the addendum builds on
  archive     the archive lines that the four reductions unfold to, with line numbers
  leaves      the archive lines behind the addendum's reading of the twelve geometric leaves, the
              two field quantifiers that keep `DegreeIsStable` from applying directly, and the proper
              base that every family in the list of `Complete` must have
  sources     the three embedded Lean sources: SHA-256, imports, theorem heads, headline statements,
              the restricted Serre clause against the archive text, no placeholder tokens
  arith       the integer facts behind the two threshold comparisons, the near miss at degree two and
              the Ackermann rows
  acceptance  the rule that reads a toolkit record: one clean record passes, seven defective ones fail

Lean stages (opt-in; they need the pinned toolchain behind tools/lean_4341_toolkit.py)
  lean_cosets_abc, lean_serre, lean_torsion
              each source goes unchanged into a TemporaryDirectory and through the toolkit, whose record
              must show a clean compile, a clean kernel replay, standard axioms only, no dependency on an
              archive placeholder, and a detected positive control per imported archive file
  lean_controls
              two negative controls: the Serre comparison stated from degree two must fail in `omega`,
              and a proof replaced by `sorry` must be reported as depending on `sorryAx`

Each fast stage and each mutation control runs under signal.alarm(15). A Lean stage makes one or two
toolkit calls and gets the limit 2 * --lean-timeout + 60 seconds. With --checkpoint every finished stage
is saved at once, so an interrupted Lean run resumes at the first unfinished stage.
Every assertion goes through require(); nothing depends on `assert`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import resource
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SCRIPT_NAME = "fable_audit_w12_p16_lean_leaves_check.py"
ROOT = Path(__file__).resolve().parents[2]
STMT = ROOT / "statements_only" / "statements_only"
TOOLKIT = ROOT / "tools" / "lean_4341_toolkit.py"
MUT = {}  # mutation switches; empty in a normal run, set one at a time by --selftest
LEAN_TIMEOUT = [600]  # seconds allowed for one toolkit call; set from --lean-timeout
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def sha256_text(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lines_of(path):
    return path.read_text(encoding="utf-8").split("\n")


# --------------------------------------------------------------------------
# the three Lean sources, verbatim
# --------------------------------------------------------------------------

LEAN_COSETS_ABC = r"""import AbcInequalityFields
import EffectiveFaltingsCosets

/-! Scratch compile check for the W12-P04/P16 audit (not a repository module). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open NumberField Module

namespace ScratchW12P16

/-! ## Target 1: `AbcInequalityFields` loses its first conjunct -/

theorem abc_const_le (d n : ℕ) (hd : 1 ≤ d) :
    2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) ≤
      2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  refine le_trans ?_ (Nat.lt_two_pow_self).le
  have hexp_fac : 160 ≤ 80 * (d + 1) := by omega
  have hexp_n : 2 ≤ d + 1 := by omega
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (Nat.factorial_pos (d + 3)) hexp_fac)
    (Nat.pow_le_pow_right (by omega : 0 < n + 2) hexp_n)

theorem abcFields_fixedDegree_implies_allDegrees :
    AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree →
      AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees := by
  intro hFixed d n F _ _ hfin x hx0 hx1
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hd : 1 ≤ d := by omega
  have h1 := hFixed d n F hfin x hx0 hx1
  have hconst :
      ((2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) ≤
        ((2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (abc_const_le d n hd)
  linarith

theorem abcFields_statement_iff :
    AbcInequalityFields.Statement ↔
      AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
      AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree :=
  ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨abcFields_fixedDegree_implies_allDegrees h.1, h.1, h.2⟩⟩

/-! ## Target 2: `EffectiveFaltingsCosets` loses `AckermannBounds` -/

open EffectiveFaltingsCosets EffectiveFaltingsCosets.Corollaries.LogCotangent in
theorem cosetListWith_mono {A A' : ℕ → ℕ} {B B' : ℕ → ℕ → ℕ}
    (hA : ∀ g, A g ≤ A' g) (hB : ∀ g d, B g d ≤ B' g d) :
    CosetListWith A B → CosetListWith A' B' := by
  intro h g k _ _ θ r ι ι' _ ρ hρ ω G hSpan hClosed hData hLaws K _ _ o ζ hgen σ hσ hSized
    F E _ _ _ _ _ _ _ _ z P hP hOn
  obtain ⟨H, Q, F', hNF, y, hSz, hQ, hPQ, hOnH, hfin, hht⟩ :=
    h g k θ r ι ι' ρ hρ ω G hSpan hClosed hData hLaws K o ζ hgen σ hσ hSized F E z P hP hOn
  refine ⟨H, Q, F', hNF, y, ?_, hQ, hPQ, hOnH, hfin.trans (hA g), ?_⟩
  · obtain ⟨L, i1, i2, i3, i4, δ, o', b, T, hδ, hb, hind, halg, hspec⟩ := hSz
    refine ⟨L, i1, i2, i3, i4, δ, o', b, T, hδ, hb, hind, fun l => ?_, hspec⟩
    obtain ⟨Hp, hne, ⟨hdeg, hsum⟩, hev⟩ := halg l
    exact ⟨Hp, hne, ⟨hdeg.trans (hA g), hsum.trans (Nat.pow_le_pow_right (by decide) (hA g))⟩, hev⟩
  · have hbc : 0 ≤ ω.boundaryCount z := by
      unfold LogForms.boundaryCount
      exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
    have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        have hne : discr F ≠ 0 := NumberField.discr_ne_zero F
        exact_mod_cast Int.one_le_abs hne
      have := Real.log_nonneg h1
      linarith
    have hA' : (A g : ℝ) ≤ (A' g : ℝ) := Nat.cast_le.mpr (hA g)
    have hB' : (B g (finrank ℚ F) : ℝ) ≤ (B' g (finrank ℚ F) : ℝ) := Nat.cast_le.mpr (hB g _)
    calc Height.logHeight y
        ≤ A g * ω.boundaryCount z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := hht
      _ ≤ A' g * ω.boundaryCount z + B' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
          add_le_add (mul_le_mul_of_nonneg_right hA' hbc) (mul_le_mul_of_nonneg_right hB' hdisc)

theorem explicitWith_implies_ackermann_cosetList {V : ℕ → ℕ} :
    EffectiveFaltingsCosets.ExplicitWith V →
      EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith
        (fun g => ack 18 (g + 5)) (fun g d => ack 18 (g + d + 5)) := by
  rintro ⟨_, hAck, _, _, _, hList⟩
  exact cosetListWith_mono (fun g => hAck 6 g) (fun g d => hAck 6 (g + d)) hList

theorem cutOutInWeight_implies_offCosets :
    EffectiveFaltingsCosets.CutOutInWeight →
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith
      (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5)) := by
  intro hCut g F _ A r c X m n σ law hHom hIFF hLaw hmnr hdegσ hdegLaw P z hCoord hRange
  rcases hCut g F A r c X m n σ law hHom hIFF hLaw hmnr hdegσ hdegLaw P z hCoord hRange with
    ⟨H, hInf, _, _, hSub⟩ | hHeight
  · exact Or.inl ⟨H, hInf, hSub⟩
  · exact Or.inr hHeight

theorem effectiveFaltingsCosets_statement_iff :
    EffectiveFaltingsCosets.Statement ↔
      EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ∧
      EffectiveFaltingsCosets.CutOutInWeight :=
  ⟨fun h => ⟨h.1, h.2.2⟩,
   fun h => ⟨h.1, ⟨cutOutInWeight_implies_offCosets h.2, explicitWith_implies_ackermann_cosetList h.1⟩, h.2⟩⟩

end ScratchW12P16
"""

LEAN_SERRE = r"""import SerreUniformityQuestion

/-! Scratch compile check for the W12-P04/P16 audit (not a repository module). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace ScratchW12P16Serre

theorem add_le_mul_two_pow (a b : ℕ) (ha : 1 ≤ a) : a + b ≤ a * 2 ^ b := by
  have hb : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  calc a + b ≤ a + a * b := Nat.add_le_add_left (Nat.le_mul_of_pos_left b ha) a
    _ = a * (b + 1) := by ring
    _ ≤ a * 2 ^ b := Nat.mul_le_mul_left _ hb

/-- For degree at least three the `LargeImageAbove` threshold lies below the `SerreUniformity` threshold. -/
theorem serre_threshold_of_three_le (d t : ℕ) (hd : 3 ≤ d) :
    2 ^ 2 ^ 2 ^ 20 * d ^ 4 ≤ 2 ^ 2 ^ (252500 * 2 ^ d + 8) * (2 + t) ^ 120 := by
  have h1 : 1 ≤ (2 + t) ^ 120 := Nat.one_le_pow _ _ (by omega)
  have hd2 : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have h8 : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hd
  have hd4 : d ^ 4 ≤ 2 ^ (4 * d) := by
    calc d ^ 4 ≤ (2 ^ d) ^ 4 := Nat.pow_le_pow_left hd2 4
      _ = 2 ^ (4 * d) := by rw [← pow_mul, mul_comm]
  have hexp : 2 ^ 20 + 4 * d ≤ 252500 * 2 ^ d + 8 := by
    generalize 2 ^ d = x at hd2 h8 ⊢
    omega
  have hsum : 2 ^ 2 ^ 20 + 4 * d ≤ 2 ^ (2 ^ 20 + 4 * d) :=
    (add_le_mul_two_pow _ _ Nat.one_le_two_pow).trans (pow_add 2 _ _).symm.le
  calc 2 ^ 2 ^ 2 ^ 20 * d ^ 4 ≤ 2 ^ 2 ^ 2 ^ 20 * 2 ^ (4 * d) := Nat.mul_le_mul_left _ hd4
    _ = 2 ^ (2 ^ 2 ^ 20 + 4 * d) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ 2 ^ (2 ^ 20 + 4 * d) := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hsum
    _ ≤ 2 ^ 2 ^ (252500 * 2 ^ d + 8) :=
        Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hexp)
    _ = 2 ^ 2 ^ (252500 * 2 ^ d + 8) * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ 2 ^ (252500 * 2 ^ d + 8) * (2 + t) ^ 120 := Nat.mul_le_mul_left _ h1

/-- A comparison of towers with room to spare, stated with variables so that the kernel never
evaluates a closed tower. -/
theorem two_pow_tower_lt (N M L : ℕ) (hN : 8 ≤ N) (hNM : N + 1 ≤ M) (hL : L = 2) :
    2 ^ 2 ^ N * (2 + L) ^ 120 < 2 ^ 2 ^ M * 2 ^ 4 := by
  subst hL
  have h4 : (2 + 2 : ℕ) ^ 120 = 2 ^ 240 := by norm_num
  have h240 : 240 ≤ 2 ^ N :=
    le_trans (by norm_num : 240 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hN)
  have hstep : 2 ^ N + 2 ^ N = 2 ^ (N + 1) := by rw [pow_succ, mul_two]
  have hle : 2 ^ (N + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hNM
  have hlt : 2 ^ N + 240 < 2 ^ M + 4 := by
    generalize 2 ^ N = x at h240 hstep ⊢
    generalize 2 ^ (N + 1) = y at hstep hle
    generalize 2 ^ M = z at hle ⊢
    omega
  calc 2 ^ 2 ^ N * (2 + 2) ^ 120 = 2 ^ 2 ^ N * 2 ^ 240 := by rw [h4]
    _ = 2 ^ (2 ^ N + 240) := (pow_add 2 _ _).symm
    _ < 2 ^ (2 ^ M + 4) := Nat.pow_lt_pow_right (by decide) hlt
    _ = 2 ^ 2 ^ M * 2 ^ 4 := pow_add 2 _ _

/-- At degree two the comparison fails. For a quadratic field of discriminant `5` (`Nat.log 2 5 = 2`)
the `SerreUniformity` threshold lies strictly below the `LargeImageAbove` threshold. -/
theorem serre_threshold_near_miss :
    2 ^ 2 ^ (252500 * 2 ^ 2 + 8) * (2 + Nat.log 2 5) ^ 120 < 2 ^ 2 ^ 2 ^ 20 * 2 ^ 4 :=
  two_pow_tower_lt (252500 * 2 ^ 2 + 8) (2 ^ 20) (Nat.log 2 5) (by norm_num) (by norm_num)
    (Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num))

section

open NumberField Module WeierstrassCurve

open scoped Classical

/-- The archive's `SerreUniformity`, restricted to number fields whose degree satisfies `P`. -/
def SerreUniformityOn (P : ℕ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), P (finrank ℚ F) → W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p →
    ¬ (p : ℤ) ∣ discr F →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

/-- The restriction is faithful: the archive clause is the conjunction of its two degree ranges. -/
theorem serreUniformity_iff_split :
    SerreUniformityQuestion.SerreUniformity ↔
      SerreUniformityOn (fun d => d ≤ 2) ∧ SerreUniformityOn (fun d => 3 ≤ d) := by
  constructor
  · intro h
    exact ⟨fun F _ _ W p _ => h F W p, fun F _ _ W p _ => h F W p⟩
  · rintro ⟨hlow, hhigh⟩ F _ _ W p
    rcases Nat.lt_or_ge (finrank ℚ F) 3 with hd | hd
    · exact hlow F W p (by omega)
    · exact hhigh F W p hd

/-- `LargeImageAbove` settles `SerreUniformity` in every degree at least three. -/
theorem largeImageAbove_implies_serreUniformityOn_three_le :
    SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → SerreUniformityOn (fun d => 3 ≤ d) := by
  intro hLarge F _ _ W p hd hΔ hCM hp hp_gt hnd
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have hp_bound : 2 ^ 2 ^ 2 ^ 20 * finrank ℚ F ^ 4 < p :=
    lt_of_le_of_lt (serre_threshold_of_three_le (finrank ℚ F) _ hd) hp_gt
  obtain ⟨_, hFullImp⟩ := hLarge F W hCM p hp hp_bound
  obtain ⟨e, he_inj, he_surj, he_act⟩ := hFullImp hnd
  exact ⟨e, ⟨he_inj, he_surj⟩, he_act⟩

/-- Under `LargeImageAbove`, only number fields of degree at most two remain in `SerreUniformity`. -/
theorem serreUniformity_iff_low_degree (hLarge : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20)) :
    SerreUniformityQuestion.SerreUniformity ↔ SerreUniformityOn (fun d => d ≤ 2) :=
  ⟨fun h => (serreUniformity_iff_split.mp h).1,
   fun h => serreUniformity_iff_split.mpr ⟨h, largeImageAbove_implies_serreUniformityOn_three_le hLarge⟩⟩

end

end ScratchW12P16Serre
"""

LEAN_TORSION = r"""import TorsionConjecture

/-! Scratch compile check for the W12-P04/P16 audit (not a repository module). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

noncomputable section

namespace ScratchW12P16Torsion

open TorsionConjecture TorsionConjecture.AbelianSetting TorsionConjecture.TorsionPoints
open CategoryTheory AlgebraicGeometry MonObj NumberField Module

variable {K : Ground}

/-- `Spec` of the algebraic closure over `Spec K` is an epimorphism of schemes: a field extension is
faithfully flat. -/
theorem epi_specMap_algebraMap : Epi (specMap (algebraMap K Algebraic)) := by
  have hff : (CommRingCat.ofHom (algebraMap K Algebraic)).hom.FaithfullyFlat := by
    rw [CommRingCat.hom_ofHom, RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  obtain ⟨hflat, hsurj⟩ := (flat_and_surjective_SpecMap_iff _).mpr hff
  exact Flat.epi_of_flat_of_surjective _

/-- Base change of points from `K` to the algebraic closure, as a morphism over `Spec K`. -/
def baseChange : Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (RingHom.id K)) :=
  Over.homMk (specMap (algebraMap K Algebraic)) (by simp [specMap])

theorem baseChange_comp_injective (A : AbelianVariety K) :
    Function.Injective fun P : A.Point (RingHom.id K) => (baseChange ≫ P : GeometricPoint A) := by
  intro P Q h
  have hSpec := epi_specMap_algebraMap (K := K)
  have hOver : Epi (baseChange (K := K)) := by
    unfold baseChange
    infer_instance
  exact (cancel_epi (baseChange (K := K))).mp h

theorem baseChange_isOfFinOrder (A : AbelianVariety K) (P : A.Point (RingHom.id K))
    (hP : IsOfFinOrder P) : IsOfFinOrder (baseChange ≫ P : GeometricPoint A) := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hP
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← MonObj.comp_pow, hpow, MonObj.comp_one]

theorem arithmeticAction_baseChange (A : AbelianVariety K) (s : Algebraic ≃ₐ[K] Algebraic)
    (P : A.Point (RingHom.id K)) :
    arithmeticAction s (baseChange ≫ P : GeometricPoint A) = baseChange ≫ P := by
  unfold arithmeticAction
  rw [← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.homMk_left, baseChange, specMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

/-- The rational torsion points inject into the geometric torsion points fixed by the Galois group. -/
theorem rational_le_geometric (A : AbelianVariety K) :
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤
      {P : GeometricPoint A | IsOfFinOrder P ∧
        ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := fun P => (baseChange ≫ P : GeometricPoint A)) ?_ ?_
  · intro P hP
    exact ⟨baseChange_isOfFinOrder A P hP, fun s _ => arithmeticAction_baseChange A s P⟩
  · exact (baseChange_comp_injective A).injOn

/-- The second clause of the archive's `TorsionCM` follows from the first. -/
theorem torsionCM_iff (X : ℕ) (A : AbelianVariety K) :
    TorsionCM X A ↔
      {P : GeometricPoint A | IsOfFinOrder P ∧
        ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X :=
  ⟨fun h => h.1, fun h => ⟨h, (rational_le_geometric A).trans h⟩⟩

/-- The second conjunct of `TorsionConjecture.Statement`. The proof is the one of the repository theorem
`torsion_cmFieldProperties`, repeated so that this file imports the archive only. -/
theorem cmFieldProperties : CMFieldProperties := by
  refine ⟨?_, ?_⟩
  · intro ζ hζ
    obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_iff_pow_eq_one).mp hζ
    refine ⟨ζ⁻¹, fun e => ?_⟩
    have h1 : (e ζ) ^ n = 1 := by rw [← map_pow, hpow, map_one]
    have h2 : ‖e ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hn.ne'
    rw [map_inv₀, Complex.inv_eq_conj h2]
  · intro F _ hF x hx
    rcases hF with hreal | hcm
    · refine ⟨x, fun e => ?_⟩
      have h := IsTotallyReal.complexEmbedding_isReal (K := F) (e.comp (algebraMap F Algebraic))
      have h' := ComplexEmbedding.conjugate_coe_eq (e.comp (algebraMap F Algebraic)) ⟨x, hx⟩
      rw [ComplexEmbedding.isReal_iff.mp h] at h'
      exact h'
    · have := hcm
      refine ⟨((IsCMField.complexConj F ⟨x, hx⟩ : F) : Algebraic), fun e => ?_⟩
      exact IsCMField.complexEmbedding_complexConj F (e.comp (algebraMap F Algebraic)) ⟨x, hx⟩

/-- `TorsionConjecture.Statement` is equivalent to its single geometric clause. -/
theorem torsion_statement_iff_geometric :
    TorsionConjecture.Statement ↔
      ∀ (g d : ℕ) (K : Ground) [NumberField K] (A : AbelianVariety K),
        finrank ℚ K ≤ d → A.dimension ≤ g →
          {P : GeometricPoint A | IsOfFinOrder P ∧
            ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ bound g d := by
  constructor
  · intro h g d K _ A hd hg
    exact (torsionCM_iff _ A).mp (h.1 g d K A hd hg)
  · intro h
    exact ⟨fun g d K _ A hd hg => (torsionCM_iff _ A).mpr (h g d K A hd hg), cmFieldProperties⟩

end ScratchW12P16Torsion
"""

# Two proofs repeat repository theorems so that every source imports the archive only:
# `cutOutInWeight_implies_offCosets` is `effectiveFaltingsCosets_cutOutInWeight_implies_offCosets`
# (attacks/lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean) and `cmFieldProperties`
# is `torsion_cmFieldProperties` (attacks/lean_direct/DirectArrow_Fable_RemainingArchive.lean).
SOURCES = {
    "cosets_abc": {
        "stem": "ScratchW12P16Targets",
        "text": LEAN_COSETS_ABC,
        "sha256": "2220d1ccecf92b0e33a69feb570df909436b62834d457279bbc3fa5e263794d2",
        "namespace": "ScratchW12P16",
        "imports": ["AbcInequalityFields", "EffectiveFaltingsCosets"],
        "theorems": [
            "abc_const_le", "abcFields_fixedDegree_implies_allDegrees", "abcFields_statement_iff",
            "cosetListWith_mono", "explicitWith_implies_ackermann_cosetList",
            "cutOutInWeight_implies_offCosets", "effectiveFaltingsCosets_statement_iff",
        ],
    },
    "serre": {
        "stem": "ScratchW12P16Serre",
        "text": LEAN_SERRE,
        "sha256": "1e57b2ca96cbc5da1462b380968aef508b55dcd0c270866598f77d107b4a0c98",
        "namespace": "ScratchW12P16Serre",
        "imports": ["SerreUniformityQuestion"],
        "theorems": [
            "add_le_mul_two_pow", "serre_threshold_of_three_le", "two_pow_tower_lt",
            "serre_threshold_near_miss", "serreUniformity_iff_split",
            "largeImageAbove_implies_serreUniformityOn_three_le", "serreUniformity_iff_low_degree",
        ],
    },
    "torsion": {
        "stem": "ScratchW12P16Torsion",
        "text": LEAN_TORSION,
        "sha256": "99735a2ede3188edde56c195c7dbe45dff961a6227067927c19d58e920b1ce25",
        "namespace": "ScratchW12P16Torsion",
        "imports": ["TorsionConjecture"],
        "theorems": [
            "epi_specMap_algebraMap", "baseChange_comp_injective", "baseChange_isOfFinOrder",
            "arithmeticAction_baseChange", "rational_le_geometric", "torsionCM_iff", "cmFieldProperties",
            "torsion_statement_iff_geometric",
        ],
    },
}

# The statements the addendum reports, as they stand in the sources.
HEADLINES = [
    ("cosets_abc",
     "theorem effectiveFaltingsCosets_statement_iff :\n"
     "    EffectiveFaltingsCosets.Statement ↔\n"
     "      EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ∧\n"
     "      EffectiveFaltingsCosets.CutOutInWeight :=\n"),
    ("cosets_abc",
     "theorem abcFields_statement_iff :\n"
     "    AbcInequalityFields.Statement ↔\n"
     "      AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧\n"
     "      AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree :=\n"),
    ("serre",
     "theorem largeImageAbove_implies_serreUniformityOn_three_le :\n"
     "    SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → SerreUniformityOn (fun d => 3 ≤ d) := by\n"),
    ("serre",
     "theorem serreUniformity_iff_split :\n"
     "    SerreUniformityQuestion.SerreUniformity ↔\n"
     "      SerreUniformityOn (fun d => d ≤ 2) ∧ SerreUniformityOn (fun d => 3 ≤ d) := by\n"),
    ("serre",
     "theorem serreUniformity_iff_low_degree (hLarge : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20)) :\n"
     "    SerreUniformityQuestion.SerreUniformity ↔ SerreUniformityOn (fun d => d ≤ 2) :=\n"),
    ("serre",
     "theorem serre_threshold_near_miss :\n"
     "    2 ^ 2 ^ (252500 * 2 ^ 2 + 8) * (2 + Nat.log 2 5) ^ 120 < 2 ^ 2 ^ 2 ^ 20 * 2 ^ 4 :=\n"),
    ("torsion",
     "theorem torsionCM_iff (X : ℕ) (A : AbelianVariety K) :\n"
     "    TorsionCM X A ↔\n"
     "      {P : GeometricPoint A | IsOfFinOrder P ∧\n"
     "        ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X :=\n"),
    ("torsion",
     "theorem torsion_statement_iff_geometric :\n"
     "    TorsionConjecture.Statement ↔\n"
     "      ∀ (g d : ℕ) (K : Ground) [NumberField K] (A : AbelianVariety K),\n"
     "        finrank ℚ K ≤ d → A.dimension ≤ g →\n"
     "          {P : GeometricPoint A | IsOfFinOrder P ∧\n"
     "            ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ bound g d := by\n"),
]

PLACEHOLDER_TOKENS = re.compile(
    r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|opaque|extern|ofReduceBool|stop)\b|#eval|#exit")


# --------------------------------------------------------------------------
# custody
# --------------------------------------------------------------------------

P16 = ROOT / "attacks" / "wave-12" / "web_ui_outputs" / "prompt_w12_p16_response.md"
P16_BYTES, P16_LINES = 45863, 1361
P16_SHA = "ec65b1e1ea84baa0c111843a8e03a56d9b17c29226abe5eaa766fb42db8cdaa2"
P16_ANCHORS = {
    30: "I did not run Lean 4.34.1 in this audit.",
    104: "**PROVED — identified target.**",
    148: "both printed Ackermann clauses follow internally",
    166: "geometric CM-fixed bound implies rational torsion bound",
    982: "**REFUTED as a threshold-comparison route.**",
    989: r"2^{1\,010\,008}+240,",
    995: r"2^{1\,048\,576}+4.",
    1070: "The entire file is equivalent to the first, geometric CM-fixed torsion",
    1221: "`EffectiveFaltingsCosets`: both printed Ackermann predicates.",
    1230: "`TorsionConjecture`: geometric fixed torsion ⇒ rational torsion.",
    # the passages on the geometric leaves that the addendum comments on
    146: "`Logarithmic.General → Special`",
    308: "`AbelianSetting.AdditionLawsExist` is unconditional.",
    438: "orbit, they differ by a uniformly bounded amount; one may take the bound",
    458: r"stable genus-\(g\) curves with one distinguished point and an unordered",
    557: "quantifiers in the first five clauses. Those clauses are proved separately.",
    824: "1. Néron–Ogg–Shafarevich gives good reduction outside finitely many places.",
    860: "- For a Néron model, apply `DegreeIsStable` directly.",
    862: "law and is an abelian scheme; it is itself a permitted semiabelian model.",
    464: "4. A fixed positive tensor power has finitely many relative generators and",
    467: "5. A finite affine cover of the level moduli scheme supplies the finite",
    842: "After finite semistable extension, the multiplier fractional ideal of a",
    1218: "`BombieriLangHeights`: logarithmic General ⇒ Special;",
}
ARCHIVE_SHA = {
    "AbcInequalityFields": (89, "6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9"),
    "EffectiveFaltingsCosets": (433, "51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb"),
    "SerreUniformityQuestion": (113, "3b3654d52d7d8096451c355c56aec2aa982cf050ce5f8dd8384aad0d6473f8cc"),
    "TorsionConjecture": (90, "0fe297372b47e1874fa39ea69fc89ba00b86e05dd263e9aecac934272276f353"),
    "HeightConjecture": (312, "0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1"),
    "SharpMordellConjecture": (787, "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283"),
    "BogomolovMiyaokaYau": (331, "260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70"),
    "BombieriLangHeights": (428, "4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d"),
}
# Earlier reports and modules: what was on record before these sources (path, line, literal).
BASELINE = [
    ("attacks/wave-05/fable_remaining_archive_deep_audit.md", 160,
     "Not formalized; it needs the scheme-theoretic injectivity."),
    ("attacks/wave-05/fable_remaining_archive_deep_audit.md", 438, "or the second clause of `TorsionCM`."),
    ("attacks/wave-06/gateb_lean_audit_w6_11files_astra.md", 129,
     "does not produce the remaining `CMFieldProperties` or the rational-to-geometric `TorsionCM` reduction"),
    ("attacks/lean_direct/DirectArrow_Fable_RemainingArchive.lean", 682,
     "theorem torsion_statement_iff : TorsionConjecture.Statement ↔ TorsionConjecture.Torsion :="),
    ("attacks/lean_direct/DirectArrow_SmoothPlane_AbcQ_Fueter9Tower.lean", 893,
     "theorem abcFields_fixedDegree_implies_allDegrees_at_d"),
    ("attacks/wave-04L/gateb_lean_audit_w4Le_astra.md", 120,
     "Scratch also derived the full conditional `SharpInequalityFixedDegree → SharpInequalityAllDegrees`"),
    ("attacks/lean_direct/DirectArrow_AbcFullChain_ClassGroups_Serre_PolyValues.lean", 1160,
     "theorem serre_largeImageAbove_implies_strongUniformity :"),
    ("attacks/lean_direct/DirectArrow_UnconditionalConjuncts_And_R8R9_Bridges.lean", 330,
     "theorem effectiveFaltingsCosets_cutOutInWeight_implies_offCosets :"),
    ("attacks/lean_direct/DirectArrow_ConstantSpine_Vojta.lean", 1384,
     "theorem effectiveFaltingsCosets_ackermann_conjunct :"),
    ("attacks/wave-05/gateb_lean_audit_uncond_r8r9_astra.md", 47, "CosetListWith"),
]
# The committed report and verifier that this file supplements. A later in-place correction of either
# changes the flag below and does not fail the stage.
SUPPLEMENTED = {
    "attacks/wave-12/fable_audit_w12_p04_p16_swarm.md":
        "90f6308a0dda0c346e61a5a8150893cd20408fab1223e7a84683d1aa862deb8c",
    "attacks/checks/fable_audit_w12_p04_p16_check.py":
        "8be661fa2a158ac322a5fe644dcf95b64ba2fe51b061911975df5c85ffd0833f",
}


def stage_custody():
    data = P16.read_bytes()
    require(len(data) == P16_BYTES, f"W12-P16 response has {len(data)} bytes")
    require(hashlib.sha256(data).hexdigest() == P16_SHA, "W12-P16 response digest")
    text = data.decode("utf-8").splitlines()
    require(len(text) == P16_LINES, f"W12-P16 response has {len(text)} lines")
    for line_no, needle in P16_ANCHORS.items():
        require(needle in text[line_no - 1], f"W12-P16 line {line_no} lacks {needle!r}")
    for stem, (count, digest) in ARCHIVE_SHA.items():
        path = STMT / f"{stem}.lean"
        require(sha256_file(path) == digest, f"archive file {stem}.lean changed")
        require(len(path.read_text(encoding='utf-8').splitlines()) == count, f"line count of {stem}.lean")
    for rel, line_no, needle in BASELINE:
        got = lines_of(ROOT / rel)
        require(line_no <= len(got) and needle in got[line_no - 1], f"{rel}:{line_no} lacks {needle!r}")
    supplemented = {rel: sha256_file(ROOT / rel) == digest for rel, digest in SUPPLEMENTED.items()}
    return {"p16": {"bytes": P16_BYTES, "lines": P16_LINES, "sha256": P16_SHA, "anchors": len(P16_ANCHORS)},
            "archive_files": {stem: digest for stem, (_, digest) in ARCHIVE_SHA.items()},
            "baseline_anchors": len(BASELINE), "supplemented_unchanged": supplemented}


# --------------------------------------------------------------------------
# archive lines behind the four reductions
# --------------------------------------------------------------------------

ARCHIVE_LINES = [
    # abc over number fields: the degree is a hypothesis, the two constants, the three conjuncts
    ("AbcInequalityFields", 46, "∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →"),
    ("AbcInequalityFields", 58, "(2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)"),
    ("AbcInequalityFields", 68, "(2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)"),
    ("AbcInequalityFields", 82, "def Statement : Prop :="),
    ("AbcInequalityFields", 83, "AbcStatement.SharpInequalityAllDegrees ∧"),
    ("AbcInequalityFields", 84, "Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧"),
    ("AbcInequalityFields", 85, "Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree"),
    # Faltings cosets: the domination clause, the jump-6 list, both Ackermann clauses, the statement
    ("EffectiveFaltingsCosets", 248, "def CosetListWith (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :="),
    ("EffectiveFaltingsCosets", 258, "G.SizedSubgroup (A g) H ∧"),
    ("EffectiveFaltingsCosets", 259, "finrank F F' ≤ A g ∧"),
    ("EffectiveFaltingsCosets", 260,
     "logHeight y ≤ A g * ω.boundaryCount z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)"),
    ("EffectiveFaltingsCosets", 412, "def ExplicitWith (V : ℕ → ℕ) : Prop :="),
    ("EffectiveFaltingsCosets", 414, "jump^[j] V b ≤ ack (12 + j) (b + 5)) ∧"),
    ("EffectiveFaltingsCosets", 418,
     "Corollaries.LogCotangent.CosetListWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V) "
     "fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V (g + d)"),
    ("EffectiveFaltingsCosets", 420, "def AckermannBounds : Prop :="),
    ("EffectiveFaltingsCosets", 421,
     "(AbelianSetting.OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5)) ∧"),
    ("EffectiveFaltingsCosets", 422,
     "Corollaries.LogCotangent.CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5)"),
    ("EffectiveFaltingsCosets", 424, "def CutOutInWeight : Prop :="),
    ("EffectiveFaltingsCosets", 425,
     "AbelianSetting.OffCutCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))"),
    ("EffectiveFaltingsCosets", 429,
     "ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧ AckermannBounds ∧ CutOutInWeight"),
    # Serre uniformity: both thresholds, the unramified hypothesis, the four conjuncts
    ("SerreUniformityQuestion", 67, "def SerreUniformity : Prop :="),
    ("SerreUniformityQuestion", 71,
     "p.Prime → 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p →"),
    ("SerreUniformityQuestion", 72, "¬ (p : ℤ) ∣ discr F →"),
    ("SerreUniformityQuestion", 101, "def LargeImageAbove (c : ℕ) : Prop :="),
    ("SerreUniformityQuestion", 103,
     "c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)"),
    ("SerreUniformityQuestion", 106, "LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧"),
    ("SerreUniformityQuestion", 107, "StrongUniformity ∧"),
    ("SerreUniformityQuestion", 108, "SerreUniformity ∧"),
    ("SerreUniformityQuestion", 109, "SerreUniformityRatAbove (2 ^ 2 ^ 161)"),
    # torsion: the two clauses of TorsionCM, the statement
    ("TorsionConjecture", 70, "def TorsionCM : Prop :="),
    ("TorsionConjecture", 71,
     "{P : GeometricPoint A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X ∧"),
    ("TorsionConjecture", 72, "{P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X"),
    ("TorsionConjecture", 82, "def Torsion : Prop := ∀ g d (K : Ground) [NumberField K] (A : AbelianVariety K), "
                              "finrank ℚ K ≤ d → A.dimension ≤ g →"),
    ("TorsionConjecture", 83, "TorsionPoints.TorsionCM (TorsionPoints.bound g d) A"),
    ("TorsionConjecture", 85, "def Statement : Prop :="),
    ("TorsionConjecture", 86, "Torsion ∧ TorsionPoints.CMFieldProperties"),
]


def stage_archive():
    files = {stem: lines_of(STMT / f"{stem}.lean") for stem in ARCHIVE_SHA}
    shift = 1 if MUT.get("archive_line") else 0
    for stem, line_no, needle in ARCHIVE_LINES:
        got = files[stem][line_no - 1 + shift]
        require(needle in got, f"{stem}.lean:{line_no} lacks {needle!r}")
    # the row of the domination clause that each Ackermann clause needs
    row = {"OffCosetsWith": 12 + 5, "CosetListWith": 12 + (5 if MUT.get("ackermann_row") else 6)}
    require(f"ack {row['OffCosetsWith']} (g + 5)" in files["EffectiveFaltingsCosets"][420], "row of OffCosetsWith")
    require(f"ack {row['CosetListWith']} (g + 5)" in files["EffectiveFaltingsCosets"][421], "row of CosetListWith")
    per_file = {}
    for stem, _, _ in ARCHIVE_LINES:
        per_file[stem] = per_file.get(stem, 0) + 1
    return {"lines": per_file, "ackermann_rows": row}


# --------------------------------------------------------------------------
# archive lines behind the reading of the geometric leaves
# --------------------------------------------------------------------------

LEAF_LINES = [
    # heights: the abelian variety has no dimension condition; good reduction is unramified torsion;
    # the stable height runs over all smooth places; the regular forms are a line
    ("HeightConjecture", 59, "structure AbelianVariety (F : Type) [Field F] where"),
    ("HeightConjecture", 63, "integral : GeometricallyIntegral toOver.hom"),
    ("HeightConjecture", 124, "(n : 𝓞 K) ∉ w.asIdeal → n • P = 0 → A.galoisAct γ hγ P = P"),
    ("HeightConjecture", 161, "{c | ∀ O, IsSmoothPlace L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →"),
    ("HeightConjecture", 229, "∀ 𝒩 : SmoothModel A' (𝓞 L'), 𝒩.IsNeron ∨ IsProper 𝒩.hom →"),
    ("HeightConjecture", 236,
     "m'.Regular ↔ ∃ a : K, m'.formIn K A.functionField = algebraMap K A.functionField a • m.formIn K A.functionField"),
    ("HeightConjecture", 287,
     "IsCompositum b (algebraMap K _) (algebraMap L _) (algebraMap A.functionField A'.functionField) →"),
    ("HeightConjecture", 288, "∀ 𝒢 𝒩 : SmoothModel A' (𝓞 L), HasSemiabelianReduction 𝒢 → 𝒩.IsNeron ∨ 𝒩 = 𝒢 →"),
    ("HeightConjecture", 289, "∀ H, DegreeBelow m (𝒩.multipliers (m.formIn L A'.functionField)) H ↔ stableHeight m ≤ H"),
    # Sharp Mordell: curves are proper and geometrically integral; points are sections
    ("SharpMordellConjecture", 255, "[proper : IsProper hom]"),
    ("SharpMordellConjecture", 256, "[integral : GeometricallyIntegral hom]"),
    ("SharpMordellConjecture", 272, "def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}"),
    ("SharpMordellConjecture", 329, "i ⁻¹' Set.range z = T"),
    ("SharpMordellConjecture", 342, "def degree : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y"),
    ("SharpMordellConjecture", 487, "(k : ℕ) : Prop := ∀ y, ∃ u, IsFrame y s u ∧ IsFrame y r (u * c y ^ k)"),
    ("SharpMordellConjecture", 507, "[integral : IsIntegral X]"),
    ("SharpMordellConjecture", 509, "[properBase : IsProper b]"),
    ("SharpMordellConjecture", 550, "divisor : p ⁻¹' P.Δ = Set.range fun j => (y j).centre"),
    ("SharpMordellConjecture", 563,
     "def FiniteModuli (n : ℕ) : Prop := ∀ (K : Type) [Field K] (C : SmoothCurve K) (x : C.Point) (y : Fin n → C.Point),"),
    ("SharpMordellConjecture", 579, "(∀ n, P.Split E n → n = P.degree) ∧ ∃ (E' : Type) (_ : Field E') (_ : NumberField E')"),
    ("SharpMordellConjecture", 614, "P.C.genus = γ → P.degree = n - 1 → ∃ w, Φ.HasHeight s r k (n - 1) P w ∧ |h F P - w| ≤ c"),
    ("SharpMordellConjecture", 622, "def FiniteBad : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.bad.Finite"),
    ("SharpMordellConjecture", 628, "def PsiFibre : Prop := ∃ h, IsPsiHeight 0 4 h"),
    ("SharpMordellConjecture", 692, "ample : IsAmple π toPointedFamily.log"),
    ("SharpMordellConjecture", 696,
     "def Complete : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → WeilFamily), ∀ (F : Type) [Field F]"),
    ("SharpMordellConjecture", 697,
     "P.C.genus = g → P.degree = m → ∃ i w, (Φ i).HasHeight (Φ i).s (Φ i).r (Φ i).k m P w"),
    # Bogomolov-Miyaoka-Yau: frames of any rank, a Dedekind base that may be a field
    ("BogomolovMiyaokaYau", 152, "nodes : ∀ y, ∃ U δ, y ∈ U ∧ IsChart f U δ"),
    ("BogomolovMiyaokaYau", 175, "rank : finrank (𝓞 E) (GlobalSections C f i m) = n"),
    ("BogomolovMiyaokaYau", 199, "Submodule.span E (GlobalSections C f i m : Set _) = C.pluriforms ∅ m"),
    ("BogomolovMiyaokaYau", 207,
     "(∀ σ (c : Fin n → E), integral C a σ m s t (fun j => σ (c j)) = a * C.mass σ m (∑ j, c j • s j) t) ∧"),
    ("BogomolovMiyaokaYau", 209, "detDegree C 1 ξ' s' t' = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)"),
    ("BogomolovMiyaokaYau", 229, "[CommRing A] [IsDedekindDomain A] [Algebra A E]"),
    ("BogomolovMiyaokaYau", 231, "(∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, IsThick f (f y).asIdeal y m) ∧"),
    ("BogomolovMiyaokaYau", 234, "Finite (Σ P : PrimeSpectrum A, Node f P.asIdeal)"),
    ("BogomolovMiyaokaYau", 272, "∀ m ≥ 2, finrank (𝓞 E) (GlobalSections C' f i m) = (2 * m - 1) * (C.genus - 1)"),
    ("BogomolovMiyaokaYau", 274, "[CommRing A] [IsDedekindDomain A] [Algebra A E]"),
    # Faltings cosets: charts are a projective embedding; a law must be right wherever it does not vanish
    ("EffectiveFaltingsCosets", 48, "generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,"),
    ("EffectiveFaltingsCosets", 56, "∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)"),
    ("EffectiveFaltingsCosets", 297,
     "∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.Coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)"),
    ("EffectiveFaltingsCosets", 313, "IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)"),
    # Bombieri-Lang heights: the logarithmic special clause asks for a site; it is no instance of the general one
    ("BombieriLangHeights", 345, "namespace Arithmetic.LogarithmicHeights"),
    ("BombieriLangHeights", 359,
     "def SpecialWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), Data g B (fun _ => e) ![] →"),
    ("BombieriLangHeights", 362, "∃ X : Site M, 0 < X.n ∧ X.Size (G g) ∧ Specialises X.x y ∧"),
]


def stage_leaves():
    files = {stem: lines_of(STMT / f"{stem}.lean") for stem in ARCHIVE_SHA}
    per_file = {}
    for stem, line_no, needle in LEAF_LINES:
        require(needle in files[stem][line_no - 1], f"{stem}.lean:{line_no} lacks {needle!r}")
        per_file[stem] = per_file.get(stem, 0) + 1
    # The clause to be derived quantifies over an abstract number field L'. The clause it is derived
    # from speaks of two subfields of one fixed algebraic closure. The second does not apply to the
    # first without a transport of the variety, the model and the form along an embedding of L'.
    target = files["HeightConjecture"][225]
    tool = files["HeightConjecture"][283]
    require(target.strip().startswith("∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁),")
            and target.rstrip().endswith("∀ (L' : Type) [Field L'] [NumberField L']"),
            "StableNeronHeightWith no longer quantifies over an abstract field L'")
    fields = "(K L : Type)" if MUT.get("abstract_fields") else "(K L : IntermediateField ℚ (AlgebraicClosure ℚ))"
    require(tool == f"def DegreeIsStable : Prop := ∀ {fields} [NumberField K] [NumberField L]",
            "DegreeIsStable is not stated for " + fields)
    # Every family in the list of `Complete` is a `WeilFamily`, which extends `PointedFamily` and through
    # it `NodalFamily`. The base of a `NodalFamily` is proper over the rationals and its total space is
    # integral. So the pieces of an affine cover of a moduli scheme are not members of the list.
    sm = files["SharpMordellConjecture"]
    require(sm[501] == "structure NodalFamily : Type 1 where"
            and sm[532] == "structure PointedFamily : Type 1 extends NodalFamily where"
            and sm[685] == "structure WeilFamily : Type 1 extends PointedFamily where", "the chain of family structures")
    require(all(sm[n].startswith("  ") for n in range(502, 514)) and sm[514] == "", "extent of NodalFamily")
    fields_of_family = [sm[n].strip() for n in range(502, 514)]
    base = "[affineBase : IsAffine T]" if MUT.get("affine_base") else "[properBase : IsProper b]"
    require("b : T ⟶ Spec (.of ℚ)" in fields_of_family and base in fields_of_family,
            "a family of `Complete` has no field " + base)
    return {"lines": per_file,
            "fields": {"StableNeronHeightWith": "an abstract number field L' with a map from L₁",
                       "DegreeIsStable": "two intermediate fields of AlgebraicClosure ℚ"},
            "family_of_complete": {"base": "proper over ℚ", "total_space": "integral",
                                   "second_tuple_of_a_presentation": "a frame, not a set of relations"}}


# --------------------------------------------------------------------------
# the embedded sources
# --------------------------------------------------------------------------

def squeeze(text):
    return " ".join(text.split())


def stage_sources():
    archive_stems = {p.stem for p in STMT.glob("*.lean")}
    require(len(archive_stems) == 41, "the archive has 41 files")
    out = {}
    for key, spec in SOURCES.items():
        text = spec["text"]
        if MUT.get("source_byte") and key == "serre":
            text = text.replace("3 ≤ d", "2 ≤ d", 1)
        require(sha256_text(text) == spec["sha256"], f"digest of the embedded source {spec['stem']}")
        scanned = text
        if MUT.get("placeholder_token") and key == "torsion":
            scanned = scanned.replace("  exact (cancel_epi", "  sorry\n  exact (cancel_epi", 1)
        if MUT.get("foreign_import") and key == "cosets_abc":
            scanned = scanned.replace("import AbcInequalityFields", "import Mathlib.Tactic", 1)
        hit = PLACEHOLDER_TOKENS.search(scanned)
        require(hit is None, f"{spec['stem']} contains the token {hit.group(0) if hit else ''!r}")
        imports = re.findall(r"^import (\S+)$", scanned, re.M)
        require(imports == spec["imports"] and set(imports) <= archive_stems,
                f"{spec['stem']} imports {imports}")
        require(scanned.count(f"namespace {spec['namespace']}\n") == 1
                and scanned.rstrip("\n").endswith(f"end {spec['namespace']}"), f"namespace of {spec['stem']}")
        heads = re.findall(r"^(?:theorem|lemma) (\S+)", scanned, re.M)
        require(heads == spec["theorems"], f"theorem heads of {spec['stem']}: {heads}")
        out[key] = {"stem": spec["stem"], "bytes": len(text.encode("utf-8")), "lines": len(text.splitlines()),
                    "sha256": spec["sha256"], "imports": imports, "theorems": len(heads)}
    for key, literal in HEADLINES:
        require(SOURCES[key]["text"].count(literal) == 1, f"headline statement not found in {key}: {literal[:60]!r}")
    # The restricted clause of the Serre source is the archive clause with one inserted hypothesis.
    serre = LEAN_SERRE
    i = serre.index("def SerreUniformityOn (P : ℕ → Prop) : Prop :=\n") + len("def SerreUniformityOn (P : ℕ → Prop) : Prop :=\n")
    j = serre.index("\n\n", i)
    restricted = squeeze(serre[i:j])
    archive = squeeze("\n".join(lines_of(STMT / "SerreUniformityQuestion.lean")[67:77]))
    inserted = "P (finrank ℚ F) → "
    require(restricted.count(inserted) == 1 and restricted.replace(inserted, "") == archive,
            "SerreUniformityOn is not the archive clause with one inserted hypothesis")
    out["headlines"] = len(HEADLINES)
    out["restricted_clause_matches_archive"] = True
    return out


# --------------------------------------------------------------------------
# arithmetic behind the comparisons
# --------------------------------------------------------------------------

def stage_arith():
    # abc over number fields: B = (d+3)!^160 (n+2)^2 against A = (d+3)!^(80(d+1)) (n+2)^(d+1)
    def exponents(d, n):
        f = math.factorial(d + 3)
        return f ** (80 * (d + 1)) * (n + 2) ** (d + 1), f ** 160 * (n + 2) ** 2
    lowest = 0 if MUT.get("abc_degree_zero") else 1
    for d in range(lowest, 7):
        for n in range(0, 7):
            a, b = exponents(d, n)
            require(b <= a, f"abc: B <= A fails at d = {d}, n = {n}")
            require((a == b) == (d == 1), f"abc: A = B exactly at d = 1 (d = {d}, n = {n})")
    for n in range(0, 7):
        a, b = exponents(0, n)
        # At d = 0 the monotone comparison fails (B = A^2) and B <= 2^A still holds: the row of the
        # response is right, and in Lean the case is empty because a number field has positive degree.
        require(b == a * a and b > a and b.bit_length() < a, f"abc at d = 0, n = {n}")
    # Serre: 2^(2^(2^20)) d^4 <= 2^(2^(2^20) + 4d) <= 2^(2^(2^20 + 4d)) <= 2^(2^(252500 2^d + 8))
    constant = 262144 if MUT.get("serre_constant") else 252500

    def exponent_ok(d):
        return 2 ** 20 + 4 * d <= constant * 2 ** d + 8
    first = 2 if MUT.get("serre_degree_two") else 3
    for d in range(first, 200):
        require(exponent_ok(d), f"Serre: 2^20 + 4d <= {constant} 2^d + 8 fails at d = {d}")
        require(d <= 2 ** d, "d <= 2^d")
    require(all(constant * 2 ** (d + 1) - constant * 2 ** d >= 4 for d in range(3, 200)), "induction step")
    fails = [d for d in range(0, 3) if not exponent_ok(d)]
    require(fails == [0, 1, 2], f"Serre: the comparison should fail exactly below degree three, got {fails}")
    for a in range(1, 40):
        for b in range(0, 40):
            require(a + b <= a * 2 ** b, "a + b <= a 2^b")
    # the near miss at degree two and discriminant 5: exponents of the two thresholds in base two
    log5 = 5 .bit_length() - 1
    require(2 ** log5 <= 5 < 2 ** (log5 + 1) and log5 == 2, "Nat.log 2 5 = 2")
    require((2 + log5) ** 120 == 2 ** 240, "(2 + 2)^120 = 2^240")
    serre_exp = 2 ** (constant * 2 ** 2 + 8) + 240
    large_exp = 2 ** (2 ** 20) + 4
    require(constant * 2 ** 2 + 8 == 1010008 and 2 ** 20 == 1048576, "the printed exponents")
    require(serre_exp < large_exp, "near miss: the Serre threshold is the smaller one")
    require(8 <= constant * 2 ** 2 + 8 and constant * 2 ** 2 + 8 + 1 <= 2 ** 20, "hypotheses of two_pow_tower_lt")
    return {"abc": {"B_le_A_from_degree": 1, "degree_zero": "B = A^2 > A, B <= 2^A; empty in Lean"},
            "serre": {"comparison_holds_from_degree": 3, "comparison_fails_at": fails,
                      "near_miss_exponents": ["2^1010008 + 240", "2^1048576 + 4"]}}


# --------------------------------------------------------------------------
# reading a toolkit record
# --------------------------------------------------------------------------

RECORD_KEYS = ("exit_code", "errors", "warnings", "replay_ok", "axioms_ok", "theorems_audited",
               "stored_decls_audited", "positive_controls_checked", "formal_tag")


def accept_record(record, sha, imports):
    require(record.get("sha256") == sha, "the toolkit compiled a different text")
    require(sorted(record.get("statements_only_imports") or []) == sorted(imports), "archive imports of the record")
    require(record.get("exit_code") == 0 and record.get("errors") == 0, "the source does not compile")
    require(record.get("warnings") == 0, "the compile has warnings")
    require(record.get("replay_exit_code") == 0 and record.get("replay_ok") is True, "kernel replay failed")
    require(record.get("axiom_exit_code") == 0 and record.get("axioms_ok") is True, "axiom audit failed")
    require(record.get("nonstandard_axioms") == [] and record.get("nonstandard_decls") == [], "non-standard axioms")
    require(record.get("placeholder_deps") == [], "a declaration depends on an archive placeholder")
    require(record.get("type_checks_ok") is True, "stored declaration types")
    require(record.get("positive_controls_ok") is True and record.get("failed_controls") == []
            and record.get("positive_controls_checked") == len(imports), "positive controls")
    require(record.get("formal_tag") == "[lean-direct]", "formal tag")


def clean_record(sha, imports):
    return {"sha256": sha, "statements_only_imports": list(imports), "exit_code": 0, "errors": 0, "warnings": 0,
            "replay_exit_code": 0, "replay_ok": True, "axiom_exit_code": 0, "axioms_ok": True,
            "nonstandard_axioms": [], "nonstandard_decls": [], "placeholder_deps": [], "type_checks_ok": True,
            "positive_controls_ok": True, "positive_controls_checked": len(imports), "failed_controls": [],
            "formal_tag": "[lean-direct]", "theorems_audited": 1, "stored_decls_audited": 1}


DEFECTS = {
    "compile error": {"exit_code": 1, "errors": 1},
    "warning": {"warnings": 1},
    "failed replay": {"replay_ok": False},
    "sorryAx": {"axioms_ok": False, "nonstandard_axioms": [{"bad_axioms": ["sorryAx"], "decl": "X.y"}],
                "nonstandard_decls": ["X.y"], "formal_tag": "[lean-helper]"},
    "placeholder dependency": {"placeholder_deps": ["TorsionConjecture.statement"]},
    "undetected positive control": {"positive_controls_ok": False, "failed_controls": ["TorsionConjecture.statement"]},
    "another text": {"sha256": "0" * 64},
}


def stage_acceptance():
    sha, imports = SOURCES["torsion"]["sha256"], SOURCES["torsion"]["imports"]
    good = clean_record(sha, imports)
    if MUT.get("toolkit_record"):
        good.update(DEFECTS["sorryAx"])
    accept_record(good, sha, imports)
    rejected = []
    for name, change in DEFECTS.items():
        bad = clean_record(sha, imports)
        bad.update(change)
        try:
            accept_record(bad, sha, imports)
        except CheckFailure:
            rejected.append(name)
    require(rejected == list(DEFECTS), f"defective records accepted: {sorted(set(DEFECTS) - set(rejected))}")
    return {"clean_record_accepted": True, "defective_records_rejected": rejected}


def parse_axiom_log(text):
    table = {}
    for name, body in re.findall(r"^'([^']+)' depends on axioms: \[(.*)\]$", text, re.M):
        table[name] = {a.strip() for a in body.split(",") if a.strip()}
    for name in re.findall(r"^'([^']+)' does not depend on any axioms$", text, re.M):
        table[name] = set()
    return table


# --------------------------------------------------------------------------
# Lean stages
# --------------------------------------------------------------------------

def run_toolkit(stem, text):
    require(TOOLKIT.is_file(), "tools/lean_4341_toolkit.py is missing")
    limit = LEAN_TIMEOUT[0]
    with tempfile.TemporaryDirectory() as tmp:
        src_dir, out_dir = Path(tmp) / "src", Path(tmp) / "out"
        src_dir.mkdir()
        src = src_dir / f"{stem}.lean"
        src.write_text(text, encoding="utf-8")

        def scrub(said):  # the toolkit prints resolved paths; none of them leaves this function
            return said.replace(str(Path(tmp).resolve()), "<tmp>").replace(tmp, "<tmp>").replace(str(ROOT), "<repo>")

        proc = subprocess.run(
            [sys.executable, "-B", str(TOOLKIT), "compile", str(src), "--out-dir", str(out_dir), "--timeout", str(limit)],
            cwd=str(ROOT), capture_output=True, text=True)
        said = " ".join(scrub(proc.stdout + proc.stderr).split())[-300:]
        require((out_dir / "result.json").is_file(), f"the toolkit wrote no record for {stem}: {said}")
        record = json.loads((out_dir / "result.json").read_text(encoding="utf-8"))
        logs = {}
        for name in ("compile.log", "axioms.log"):
            path = out_dir / name
            logs[name] = scrub(path.read_text(encoding="utf-8", errors="replace")) if path.is_file() else ""
    return record, logs


def lean_stage(key):
    def stage():
        spec = SOURCES[key]
        record, logs = run_toolkit(spec["stem"], spec["text"])
        accept_record(record, spec["sha256"], spec["imports"])
        table = parse_axiom_log(logs["axioms.log"])
        theorems = {}
        for name in spec["theorems"]:
            full = f"{spec['namespace']}.{name}"
            require(full in table, f"{full} is missing from the axiom audit")
            require(table[full] <= STANDARD_AXIOMS, f"{full} uses {sorted(table[full] - STANDARD_AXIOMS)}")
            theorems[name] = sorted(table[full])
        controls = re.findall(r"^positive control '([^']+)': #\[(.*)\]$", logs["axioms.log"], re.M)
        require(len(controls) == len(spec["imports"]) and all("sorryAx" in body for _, body in controls),
                f"positive controls of {spec['stem']}: {controls}")
        return {"theorems": theorems, "record": {k: record.get(k) for k in RECORD_KEYS},
                "positive_controls": sorted(name for name, _ in controls)}
    return stage


def degree_two_variant():
    head = "theorem serre_threshold_of_three_le (d t : ℕ) (hd : 3 ≤ d) :"
    step = "  have h8 : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hd"
    require(LEAN_SERRE.count(head) == 1 and LEAN_SERRE.count(step) == 1, "anchors of the degree-two variant")
    return LEAN_SERRE.replace(head, head.replace("3 ≤ d", "2 ≤ d")).replace(step, step.replace("2 ^ 3", "2 ^ 2"))


def sorry_variant():
    i = LEAN_TORSION.index("theorem rational_le_geometric")
    j = LEAN_TORSION.index(":= by\n", i) + len(":= by\n")
    k = LEAN_TORSION.index("\n\n", j)
    return LEAN_TORSION[:j] + "  sorry" + LEAN_TORSION[k:]


def stage_lean_controls():
    # 1. From degree two the exponent comparison is false, and `omega` refuses it.
    text = degree_two_variant()
    record, logs = run_toolkit("ScratchW12P16Serre", text)
    require(record.get("exit_code") != 0 and (record.get("errors") or 0) >= 1, "the degree-two variant compiled")
    lines = text.split("\n")
    start = next(i for i, l in enumerate(lines, 1) if l.startswith("theorem serre_threshold_of_three_le"))
    end = next(i for i, l in enumerate(lines, 1) if i > start and l.startswith("/--"))
    errors = re.findall(r"^\S*ScratchW12P16Serre\.lean:(\d+):\d+: error: (.*)$", logs["compile.log"], re.M)
    require(errors and start < int(errors[0][0]) < end and errors[0][1].startswith("omega could not prove the goal"),
            f"first error of the degree-two variant: {errors[:1]}")
    try:
        accept_record(record, sha256_text(text), ["SerreUniformityQuestion"])
        accepted = True
    except CheckFailure:
        accepted = False
    require(not accepted, "the degree-two variant was accepted")
    # 2. A proof replaced by `sorry` compiles and is caught by the axiom audit.
    text2 = sorry_variant()
    record2, logs2 = run_toolkit("ScratchW12P16Torsion", text2)
    require(record2.get("exit_code") == 0 and record2.get("axioms_ok") is False, "the sorry variant was not flagged")
    flagged = sorted(d.rsplit(".", 1)[1] for d in record2.get("nonstandard_decls") or [])
    require(flagged == ["rational_le_geometric", "torsionCM_iff", "torsion_statement_iff_geometric"],
            f"declarations flagged for sorryAx: {flagged}")
    table = parse_axiom_log(logs2["axioms.log"])
    require("sorryAx" in table.get("ScratchW12P16Torsion.torsion_statement_iff_geometric", set())
            and "sorryAx" not in table.get("ScratchW12P16Torsion.cmFieldProperties", {"sorryAx"}), "axiom table of the sorry variant")
    try:
        accept_record(record2, sha256_text(text2), ["TorsionConjecture"])
        accepted = True
    except CheckFailure:
        accepted = False
    require(not accepted, "the sorry variant was accepted")
    return {"degree_two": {"compiles": False, "first_error_line": int(errors[0][0]), "first_error": "omega could not prove the goal",
                           "lemma_lines": [start, end - 1]},
            "sorry": {"compiles": True, "axioms_ok": False, "flagged": flagged}}


# --------------------------------------------------------------------------
# harness
# --------------------------------------------------------------------------

FAST = [("custody", stage_custody), ("archive", stage_archive), ("leaves", stage_leaves),
        ("sources", stage_sources), ("arith", stage_arith), ("acceptance", stage_acceptance)]
LEAN = [("lean_cosets_abc", lean_stage("cosets_abc")), ("lean_serre", lean_stage("serre")),
        ("lean_torsion", lean_stage("torsion")), ("lean_controls", stage_lean_controls)]
STAGES = FAST + LEAN
LEAN_NAMES = {name for name, _ in LEAN}
MUTATIONS = [
    ("source_byte", stage_sources, "one changed hypothesis in an embedded source changes its digest"),
    ("placeholder_token", stage_sources, "an inserted `sorry` is found by the token scan"),
    ("foreign_import", stage_sources, "an import outside the archive is refused"),
    ("archive_line", stage_archive, "archive anchors shifted by one line no longer match"),
    ("ackermann_row", stage_archive, "row 17 in place of row 18 does not match the coset-list clause"),
    ("abstract_fields", stage_leaves, "DegreeIsStable is not stated for abstract fields"),
    ("affine_base", stage_leaves, "a family over an affine base is not what `Complete` asks for"),
    ("abc_degree_zero", stage_arith, "at degree zero B = A^2 exceeds A"),
    ("serre_degree_two", stage_arith, "from degree two the exponent comparison fails"),
    ("serre_constant", stage_arith, "with 262144 in place of 252500 the degree-two near miss disappears"),
    ("toolkit_record", stage_acceptance, "a record with sorryAx is not accepted"),
]


def max_rss_mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / (1024 * 1024) if sys.platform == "darwin" else rss / 1024


def atomic_write_json(path, payload):
    path = Path(path)
    with tempfile.NamedTemporaryFile("w", dir=str(path.parent), prefix=".ckpt_", suffix=".json", delete=False) as fh:
        json.dump(payload, fh, indent=1, sort_keys=True)
        tmp = fh.name
    os.replace(tmp, path)


def _alarm(_signum, _frame):
    raise TimeoutError("stage exceeded its time limit")


def emit_sources(directory, quiet=False):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    for spec in SOURCES.values():
        path = directory / f"{spec['stem']}.lean"
        path.write_text(spec["text"], encoding="utf-8")
        require(sha256_file(path) == spec["sha256"], f"written file {path.name} differs from the embedded source")
        if not quiet:
            print(f"{spec['sha256']}  {path.name}")
    return 0, {}


def run(argv=None, emit=True):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--stage", default="fast", choices=["fast", "lean", "all"] + [name for name, _ in STAGES])
    parser.add_argument("--checkpoint", type=Path, default=None)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--stage-timeout", type=int, default=15, help="seconds per fast stage")
    parser.add_argument("--lean-timeout", type=int, default=600, help="seconds per toolkit call")
    parser.add_argument("--emit", type=Path, default=None, help="write the three Lean sources to this directory")
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()
    if args.emit:
        return emit_sources(args.emit)

    t_start = time.perf_counter()
    LEAN_TIMEOUT[0] = args.lean_timeout
    sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    saved = {}
    if args.resume and args.checkpoint and args.checkpoint.exists():
        data = json.loads(args.checkpoint.read_text())
        if data.get("sha256_prefix") == sha[:16]:
            saved = data.get("stages", {})
    groups = {"fast": FAST, "lean": LEAN, "all": STAGES}
    selected = groups.get(args.stage) or [s for s in STAGES if s[0] == args.stage]
    done, resumed = dict(saved), []
    signal.signal(signal.SIGALRM, _alarm)
    for name, fn in selected:
        if name in saved:
            resumed.append(name)
            if emit:
                print(f"[STAGE {name}] RESUMED | saved_time={saved[name]['time']:.3f}s", file=sys.stderr)
            continue
        t0 = time.perf_counter()
        # A Lean stage makes one or two toolkit calls; each may first build an archive object.
        signal.alarm(2 * args.lean_timeout + 60 if name in LEAN_NAMES else args.stage_timeout)
        try:
            result = fn()
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        done[name] = {"result": json.loads(json.dumps(result)), "time": dt}
        if emit:
            print(f"[STAGE {name}] OK | time={dt:.3f}s | maxRSS={max_rss_mb():.2f} MB", file=sys.stderr)
        if args.checkpoint:
            atomic_write_json(args.checkpoint, {"script": SCRIPT_NAME, "sha256_prefix": sha[:16], "stages": done})
    runtime = time.perf_counter() - t_start
    results = {name: done[name]["result"] for name, _ in selected}
    digest = hashlib.sha256(json.dumps(results, sort_keys=True).encode()).hexdigest()
    summary = {"script": SCRIPT_NAME, "stage": args.stage, "sha256": sha, "resumed": resumed,
               "results": results, "results_sha256": digest}
    if emit:
        print(json.dumps(summary, indent=1, sort_keys=True, ensure_ascii=False))
        print(f"PASS: {SCRIPT_NAME} | stage={args.stage} | sha256={sha[:16]} | results={digest[:16]} | "
              f"runtime={runtime:.2f}s | maxRSS={max_rss_mb():.1f}MB")
    return 0, summary


def selftest():
    names = [name for name, _ in FAST]
    with tempfile.TemporaryDirectory() as tmp:
        ckpt = str(Path(tmp) / "ckpt.json")
        _, s1 = run(["--stage", "arith", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "fast", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["arith"], "second run must reuse exactly the saved stage")
        _, s3 = run(["--stage", "fast", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s3["resumed"] == names, "third run must reuse every fast stage")
        require(s2["results"] == s3["results"] and s2["results_sha256"] == s3["results_sha256"],
                "resumed results differ from computed results")
        # A checkpoint written by a different script version must be ignored.
        data = json.loads(Path(ckpt).read_text())
        data["sha256_prefix"] = "0" * 16
        Path(ckpt).write_text(json.dumps(data))
        _, s4 = run(["--stage", "arith", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s4["resumed"] == [], "a foreign checkpoint must not be reused")
        # The emitted sources are the embedded ones, and the two control variants differ from them.
        emit_sources(Path(tmp) / "lean", quiet=True)
        require(sha256_text(degree_two_variant()) != SOURCES["serre"]["sha256"]
                and sha256_text(sorry_variant()) != SOURCES["torsion"]["sha256"]
                and PLACEHOLDER_TOKENS.search(sorry_variant()) is not None, "control variants")
    print("CHECKPOINT_RESUME_ROUNDTRIP_OK")
    signal.signal(signal.SIGALRM, _alarm)
    for flag, fn, why in MUTATIONS:
        MUT.clear()
        MUT[flag] = True
        signal.alarm(15)
        try:
            fn()
            caught = None
        except CheckFailure as exc:
            caught = str(exc)
        finally:
            signal.alarm(0)
            MUT.clear()
        require(caught is not None, f"mutation {flag} was not detected ({why})")
        print(f"MUTATION_DETECTED {flag}: {why} | {caught[:110]}")
    print(f"MUTATION_CONTROLS_OK {len(MUTATIONS)}/{len(MUTATIONS)}")
    return 0, {}


if __name__ == "__main__":
    try:
        code, _ = run()
    except CheckFailure as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    except TimeoutError as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    sys.exit(code)
