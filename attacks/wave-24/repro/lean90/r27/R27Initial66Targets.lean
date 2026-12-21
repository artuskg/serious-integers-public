import R27Line65
import R27Tail65
import R27Sector65
import R27Plane65

noncomputable section
namespace R27Initial66.Freeze
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64 R27Line65
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.op IntegralPlane.proper
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5000

open R27Canonical64.Forms
attribute [local instance] MvPolynomial.gradedAlgebra

def I {f : BinaryPolynomial} (y : State f) (D : Net y.G.Y) : Prop :=
  LocalTest y (fixed y) (D.back y.G.j)

def Initial : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree),
    I (projective61 f hn).1 (IntegerPlane.twist f.totalDegree)

def Step : Prop :=
  ∀ {f : BinaryPolynomial} {hn : 0 < f.totalDegree} {x y : State f} {a : Centre x}
    (m : Modification a y) (_pres : Nonempty (Presentation a m))
    {D : Net x.G.Y} {E : Net y.G.Y} {b : ℕ} (_prior : Built hn x D)
    (_hb : Incident a b) (_he : Represents m E) (_plane : y.G.u.opensRange ≤ E.U E.o),
    I x D → I y (advance m D E b)

def Induct : Prop :=
  Step → ∀ {f : BinaryPolynomial} {hn : 0 < f.totalDegree} {y : State f} {D : Net y.G.Y},
    Built hn y D → I y D

def Overlap : Prop :=
  ∀ (N : ℕ) (i j : IntegerPlane.seed.val.I) (x : IntegerPlane.S)
    (h : x ∈ IntegerPlane.seed.val.U i ⊓ IntegerPlane.seed.val.U j),
    let T := IntegerPlane.twist N
    let H : x ∈ T.U (i,i) ⊓ T.U (j,j) := ⟨⟨h.1,h.1⟩,h.2,h.2⟩
    let a := atO _ x h (IntegerPlane.seed.val.tr i j)
    atO _ x H (T.tr (i,i) (j,j)) * a^2 = a^N

abbrev patchOf (i : Fin 3) := (patch (std (R := ℚ) i).embed).val
abbrev varOf (i : Fin 3) (j : Fin 2) := onPatch (std (R := ℚ) i).embed (MvPolynomial.X j)
abbrev den (i : Fin 3) := onPatch (std (R := ℚ) i).embed ((std i).d (MvPolynomial.X 2))
abbrev vol (i : Fin 3) : Γ(det (Ω model.π),patchOf i) :=
  (elementary (Ω model.π)).app (patchOf i) (fun j =>
    embed (P model.π) (patchOf i) ((dP model.π).d (X := Opposite.op (patchOf i)) (varOf i j)))
abbrev V := patchOf 2
abbrev volume := vol 2

def Infinity : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree),
    let y := (projective61 f hn).1
    let z : model.X := ξ y
    let C := (IntegerPlane.twist f.totalDegree).back model.j
    ∃ e : Fin 3 ≃ IntegerPlane.seed.val.I, IntegerPlane.seed.val.o = e 2 ∧
      ∃ h : ∀ i, z ∈ patchOf i,
        (∀ i, patchOf i ≤ C.U (e i,e i)) ∧
        (∀ i, ∀ x (k : x ∈ patchOf i), Generates (det (Ω model.π)) (vol i) x k) ∧
        (∀ i, let u := atO _ z (h i) (den i)
              IsUnit u ∧ C.f C.o z * u^2 = C.f (e i,e i) z * u^f.totalDegree) ∧
        (atO _ z (h 0) (den 0))^3 • germ (det (Ω model.π)) volume z (h 2) =
          germ (det (Ω model.π)) (vol 0) z (h 0) ∧
        (atO _ z (h 1) (den 1))^3 • germ (det (Ω model.π)) volume z (h 2) =
          -germ (det (Ω model.π)) (vol 1) z (h 1)

def Normalized : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree),
    let y := (projective61 f hn).1
    let C := (IntegerPlane.twist f.totalDegree).back y.G.j
    let M := fixed y
    ∃ w : Γ(wallLine y,⊤),
      (∀ x, ∃ e : stalk (wallLine y) x ≃ₗ[O x] O x,
        let r := e (germ _ w x trivial)
        idealAt (vanishing (infinitySet y)) x = Ideal.span {r} ∧ r ∈ (O x)⁰) ∧
      ∃ h : ξ y ∈ V, ∃ a : stalk M (ξ y),
        IsUnit (C.f C.o (ξ y)) ∧
        C.f C.o (ξ y) • a = germ M (pairSec _ _ volume
          (cutM _ (show V ≤ ⊤ from le_top) (pairSec _ _ w (y.s 1)))) (ξ y) h ∧
        ∀ x : y.G.X, ∃ i : C.I, x ∈ C.U i ∧ ∃ W : y.G.X.Opens, ∃ k : x ∈ W,
          ∃ s : Γ(M,W), Generates M s x k ∧ ∀ p : ξ y ∈ W, germ M s (ξ y) p = C.f i (ξ y) • a

def Legal : Prop :=
  let f : BinaryPolynomial := MvPolynomial.X 0
  let x := (projective61 f Origin62.legal).1
  let D := IntegerPlane.twist f.totalDegree
  f.totalDegree = 1 ∧ ¬ free x ∧ Built Origin62.legal x D ∧ I x D ∧
    ∃ (a : Centre x) (y : State f) (m : Modification a y), Nonempty (Presentation a m) ∧
      free y ∧ ∃ (E : Net y.G.Y) (b : ℕ), Incident a b ∧ Represents m E ∧
        y.G.u.opensRange ≤ E.U E.o ∧ Built Origin62.legal y (advance m D E b)

def Miss : Prop :=
  (∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree), ¬ free (projective61 f hn).1) ∧
    ∃ a c : ℚ, IsUnit a ∧ c * a^2 = a^1 ∧ a^((1:ℕ)-2) * a^2 ≠ a^1

def Projection : Prop :=
  ∀ (d : Descent) (_tv : Row27.TVSpec),
    R27Sector65.Remaining (R27Tail65.tails (exactReduction.mpr d)) →
    R27Plane65.Remaining (R27Tail65.tails (exactReduction.mpr d)) →
    PolynomialValues.Statement

def Endpoint (descend : Step → Descent) : Prop :=
  ∀ (s : Step) (_tv : Row27.TVSpec),
    R27Sector65.Remaining (R27Tail65.tails (exactReduction.mpr (descend s))) →
    R27Plane65.Remaining (R27Tail65.tails (exactReduction.mpr (descend s))) →
    PolynomialValues.Statement

def Target : Prop :=
  Normalized ∧ Initial ∧ Overlap ∧ Infinity ∧ Induct ∧ Projection ∧ ∃ d : Step → Descent, Endpoint d

def Consumer : Prop :=
  ∀ (_goal : Target) (_s : Step) (_tv : Row27.TVSpec)
    (_sector : R27Sector65.Remaining
      (R27Tail65.tails (exactReduction.mpr (_goal.2.2.2.2.2.2.choose _s))))
    (_plane : R27Plane65.Remaining
      (R27Tail65.tails (exactReduction.mpr (_goal.2.2.2.2.2.2.choose _s)))),
    PolynomialValues.Statement

end R27Initial66.Freeze
end
