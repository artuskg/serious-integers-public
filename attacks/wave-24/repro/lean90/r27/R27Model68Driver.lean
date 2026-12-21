import R27Model68Freeze
import R27Model68
noncomputable section
namespace R27Model68
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Canonical64 R27Terminal63 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Seat54 R27Lists67
open scoped Topology Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 5500
local instance : NumberField ground := ⟨⟩

namespace Driver
theorem level : Interface.AtLevel := by
  intro f Y w h G hg A B k hk el same
  exact w h G hg A B k hk el same

theorem legal : Interface.Legal := by
  obtain ⟨J,w⟩ := Chart.C.wordOfRoute Chart.route
  exact ⟨Chart.C,Chart.route,Chart.axesFor _ Chart.third,
    fun D ht _ _ _ => Chart.shiftedFor _ Chart.third D ht,⟨J,w,sound w⟩,Chart.signed⟩

theorem near : Interface.Near := @collision

theorem first : Interface.First := by
  intro f Y _ _ total ρ plane A B I
  obtain ⟨M⟩ := simultaneous Y.G total ρ plane A B f
  exact ⟨M.S,M.T,M.a,M.p,M.j,M.w,M.v,M.proper,M.project,M.generic,M.integral,
    M.square,M.rational,M.whole,M.openQ,M.openZ,M.domain,M.total,M.dim,M.plane,M.compare,
    principal M⟩

theorem target (work : ∀ tails : R27Canonical64.Tails, OnChoice tails (@Each)) :
    Interface.Goal := fun tails => (selectedIff tails).mpr (work tails)

theorem consumer : Interface.Consumer := Scalar.applyAt

theorem actual (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67)
    (work : OnChoice R27Lists67.tails67 (@Each)) : PolynomialValues.Statement :=
  R27Model68.strongest tv front low work

theorem graph (tails : R27Canonical64.Tails) : OnChoice tails (@SimultaneousAt) :=
  selectedGraph tails

theorem viaGraph (tails : R27Canonical64.Tails)
    (finish : OnChoice tails (fun Y => SimultaneousAt Y → Each Y)) : Scalar.Selected tails := by
  apply (selectedIff tails).mpr
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  exact finish cap f hf ns ng np nb nm cl gi cmp sm sf
    (graph tails cap f hf ns ng np nb nm cl gi cmp sm sf)

theorem composed (tv : TVSpec) (front : R27Sector66.Frontier R27Lists67.tails67)
    (low : R27Lists67.Escape R27Lists67.tails67)
    (finish : OnChoice R27Lists67.tails67 (fun Y => SimultaneousAt Y → Each Y)) :
    PolynomialValues.Statement :=
  consumer tv R27Lists67.tails67 front low (viaGraph R27Lists67.tails67 finish)
end Driver
end R27Model68
end
