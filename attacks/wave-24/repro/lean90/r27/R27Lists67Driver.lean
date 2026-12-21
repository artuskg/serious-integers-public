import R27Lists67Freeze
import R27Lists67
import R27Lists67ScalarFreeze
import R27Lists67BaseChange
noncomputable section
namespace R27Lists67.Driver
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Canonical64 R27Terminal63 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Seat54
open R27Lists67.Frozen
open scoped Topology Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 320000
open MvPolynomial

def corner : Parameters crossing 0 where
  R := MvPolynomial (Fin 2) ℝ
  x := X 0
  y := X 1
  px := .inr X_prime
  py := .inr X_prime
  val p t := eval ![t.1,t.2] p
  cont p := by
    have c : Continuous (fun t : XY => ![t.1,t.2]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      exact continuous_snd
    exact ((MvPolynomial.continuous_eval p).comp c).continuousAt
  one := Eventually.of_forall fun _ => map_one _
  mul a b := Eventually.of_forall fun _ => map_mul _ _ _
  left := Eventually.of_forall fun _ => by simp [crossing,Axes.a,ax]
  right := Eventually.of_forall fun _ => by simp [crossing,Axes.a,ax]

theorem xVal (t : XY) : corner.val corner.x t = t.1 := by simp [corner]
theorem yVal (t : XY) : corner.val corner.y t = t.2 := by simp [corner]
theorem oneVal (t : XY) : corner.val 1 t = 1 := map_one (eval ![t.1,t.2])
theorem mulVal (a b : corner.R) (t : XY) :
    corner.val (a*b) t = corner.val a t * corner.val b t := by
  exact map_mul (eval ![t.1,t.2]) _ _
theorem oneSupported : corner.Supported 1 := ⟨0,0,one_dvd _⟩
theorem xySupported : corner.Supported (corner.x*corner.y) := ⟨1,1,by simp⟩

theorem route : corner.Route planeMap := by
  have x : corner.Vertical (fun t : XY => (id t).1) := by
    refine ⟨corner.x,1,⟨1,0,by simp⟩,oneSupported,Eventually.of_forall fun t _ => ?_⟩
    rw [oneVal,xVal,mul_one]
    rfl
  let g := Prod.swap ∘ (blow ∘ id)
  have y : corner.Vertical (fun t => (g t).1) := by
    refine ⟨corner.x*corner.y,1,xySupported,oneSupported,Eventually.of_forall fun t _ => ?_⟩
    rw [oneVal,mulVal,xVal,yVal,mul_one]
    rfl
  have z : corner.Vertical (fun t => ((turn ∘ g) t).1) := by
    refine ⟨1,corner.x*corner.y,oneSupported,xySupported,Eventually.of_forall fun t ht => ?_⟩
    rw [oneVal,mulVal,xVal,yVal]
    exact inv_mul_cancel₀ (mul_ne_zero (show t.1 ≠ 0 from ht.1) (show t.2 ≠ 0 from ht.2))
  exact .exceptional (.reciprocal (.swap (.exceptional .origin x)) y) z

theorem clearedCorner (t : XY) (ok : crossing.ok t) :
    (planeMap t).1 * (planeMap t).2 * t.1 * t.2^2 = 1 := by
  have s : t.1 ≠ 0 := ok.1
  have r : t.2 ≠ 0 := ok.2
  simp only [planeMap,Function.comp_apply,id_eq,blow,turn,Prod.fst_swap,Prod.snd_swap]
  field_simp

theorem pole : corner.Pencil (fun t => (planeMap t).1 * (planeMap t).2) := by
  refine ⟨1,corner.x*corner.y^2,.inl isUnit_one,⟨1,2,by simp⟩,Eventually.of_forall fun t ht => ?_⟩
  rw [oneVal,mulVal,xVal,pow_two,mulVal,yVal,← pow_two,← mul_assoc]
  exact clearedCorner t ht

theorem unitAtCorner : AxisUnit crossing 0 (fun t => (1+t.1)*t.1*t.2) := by
  refine ⟨fun t => 1+t.1,1,1,by fun_prop,by simp,Eventually.of_forall fun t _ => ?_⟩
  simp [crossing,Axes.a,ax]

theorem legal : Frozen.Legal := by
  obtain ⟨J,h⟩ := corner.wordOfRoute route
  exact ⟨⟨corner,route,pole⟩,⟨J,h,sound h⟩,corner.clearPencil pole,unitAtCorner,clearedCorner⟩

theorem near : Frozen.Near := by
  constructor
  · intro f Y s sf ne above
    exact ne (above.1 sf)
  intro f U z t m h sf above
  exact (Nat.ne_of_gt m.later) (above.1 sf)

theorem typedChart : Frozen.ChartTarget := @chartWord
theorem typedLocal : Frozen.LocalTarget := @needs
theorem typedUniversal : R27Lists67.Geometry → Frozen.Goal :=
  fun work _ Y sf => universal work Y sf

theorem onPlane (tails : Tails) (work : Guarded tails) : Frozen.OnPlane tails := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t
  exact atOne z t (meet z t hd) (work cap f hf ns ng np nb nm cl gi cmp sm)

theorem both (tails : Tails) (goal : Frozen.Goal) : Frozen.OnPlane tails := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t
  unfold AtOne
  split
  · rename_i direct
    exact goal z.fixed direct.1
  exact goal (Meeting.A z t (meet z t hd)) (meet z t hd).reduced

theorem consumer : Frozen.Consumer := by
  intro tv tails sectors low goal
  apply R27Lists67.assemble tv tails sectors
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t
  exact ⟨both tails goal cap f hf ns ng np nb nm cl gi cmp sm,
    low cap f hf ns ng np nb nm cl gi cmp sm⟩

theorem conditional : Frozen.Conditional := R27Lists67.application
theorem typedSplit : Frozen.Split := joinSector
theorem typedAssembly : Frozen.Assemble := fun tails sector plane tv =>
  R27Lists67.assemble tv tails sector plane

theorem actual (tv : TVSpec) (sector : R27Sector66.Frontier tails67)
    (plane : Residual tails67) : PolynomialValues.Statement :=
  typedAssembly tails67 sector plane tv

theorem final (tv : TVSpec) (sectors : R27Sector66.Frontier tails67)
    (low : Escape tails67) (geometry : Guarded tails67) : PolynomialValues.Statement :=
  conditional tv tails67 sectors low geometry

theorem splitFinal (tv : TVSpec) (a : SectorPart tails67 true) (b : SectorPart tails67 false)
    (low : Escape tails67) (geometry : Guarded tails67) : PolynomialValues.Statement :=
  final tv (typedSplit tails67 a b) low geometry

theorem scalarLegal : ScalarFrozen.Legal := @Scalar.readOne
theorem scalarNear : ScalarFrozen.Near := near
theorem scalarChart : ScalarFrozen.Chart := @Scalar.patchWord
theorem scalarLocal : ScalarFrozen.LocalGoal := @Scalar.need
theorem scalarPlane : ScalarFrozen.Pointwise := by
  intro tails work cap f hf ns ng np nb nm z P cl gi cmp sm hd t
  exact Scalar.selectOne z t (meet z t hd) (work cap f hf ns ng np nb nm cl gi cmp sm)

theorem scalarConsumer : ScalarFrozen.Consumer := Scalar.applyAt

theorem strongest (tv : TVSpec) (sector : R27Sector66.Frontier tails67)
    (low : Escape tails67) (geometry : Scalar.Selected tails67) : PolynomialValues.Statement :=
  scalarConsumer tv tails67 sector low geometry

theorem strongestSplit (tv : TVSpec) (a : SectorPart tails67 true) (b : SectorPart tails67 false)
    (low : Escape tails67) (geometry : Scalar.Selected tails67) : PolynomialValues.Statement :=
  strongest tv (typedSplit tails67 a b) low geometry

end R27Lists67.Driver
end
