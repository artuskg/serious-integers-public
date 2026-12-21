import R27Transverse67

/-! Rigidity in all powers forces the marked affine curve to dominate
the ratio pencil. This removes the vertical case from the selected route.
The independent column and affine-line arguments remain available. -/
noncomputable section
namespace R27Transverse67
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open R27Sector65 R27Sector66 Polynomial
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000

variable {f : R} {Y : Seat59.Fixed f}
namespace Pair
variable (p : Pair Y)

abbrev q := ratio Y p.m p.u p.v
abbrev V := read Y p.m p.v

theorem denomNe : inc p.V ≠ 0 := (map_ne_zero_iff _ inc_injective).mpr p.vn

theorem trans : Transcendental ℚ p.q :=
  p.independent.transcendental (1 : Fin 2)

/-- Homogenize at a common positive power. The power can vary with the
polynomial, since the same rigid pole works for every positive power. -/
theorem clearRatio (H : ℚ[X]) :
    ∃ n : ℕ, 0 < n ∧ ∃ a ∈ Y.adj.W (p.m*n), inc a = inc p.V ^ n * aeval p.q H := by
  have pv : p.V ∈ Y.adj.W p.m := ⟨p.v,rfl⟩
  have pu : read Y p.m p.u ∈ Y.adj.W p.m := ⟨p.u,rfl⟩
  induction H using Polynomial.induction_on' with
  | add H J ih ij =>
    obtain ⟨n,hn,a,ha,ea⟩ := ih
    obtain ⟨k,_,b,hb,eb⟩ := ij
    refine ⟨n+k,by omega,a*p.V^k + p.V^n*b,?_,?_⟩
    · rw [Nat.mul_add]
      exact (Y.adj.W _).add_mem (Y.adj.multiply ha (Y.adj.raise pv k))
        (Y.adj.multiply (Y.adj.raise pv n) hb)
    rw [map_add,map_mul,map_mul,map_pow,map_pow,ea,eb,map_add,pow_add]
    ring
  | monomial n c =>
    refine ⟨n+1,by omega,c • ((read Y p.m p.u)^n*p.V),?_,?_⟩
    · rw [Nat.mul_add,Nat.mul_one]
      exact (Y.adj.W _).smul_mem c (Y.adj.multiply (Y.adj.raise pu n) pv)
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,
      Algebra.smul_def,map_mul,map_mul,map_pow,← IsScalarTower.algebraMap_apply ℚ R K]
    have e : p.q * inc p.V = inc (read Y p.m p.u) := div_mul_cancel₀ _ p.denomNe
    rw [← e,mul_pow,pow_succ]
    ring

/-- Denominators of the affine chart of the ratio pencil after extension
to its true generic point. This contains V and every cleared nonzero H(q). -/
def denom : Submonoid R where
  carrier := {d | ∃ (k : ℕ) (H : ℚ[X]), H ≠ 0 ∧ inc d = inc p.V ^ k * aeval p.q H}
  one_mem' := ⟨0,1,one_ne_zero,by simp⟩
  mul_mem' := by
    rintro a b ⟨k,H,h,ea⟩ ⟨n,J,j,eb⟩
    exact ⟨k+n,H*J,mul_ne_zero h j,by rw [map_mul,ea,eb,pow_add,map_mul,mul_mul_mul_comm]⟩

theorem denomRegular : p.denom ≤ R⁰ := by
  rintro d ⟨k,H,h,eq⟩
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro e
  have nz := (map_ne_zero_iff _ (transcendental_iff_injective.mp p.trans)).mpr h
  exact mul_ne_zero (pow_ne_zero _ p.denomNe) nz (eq.symm.trans (by rw [e,map_zero]))

theorem denominator : p.V ∈ p.denom := ⟨1,1,one_ne_zero,by simp⟩

theorem basePolynomials (H : ℚ[X]) (h : H ≠ 0) :
    ∃ n : ℕ, ∃ a ∈ p.denom, inc a = inc p.V ^ n * aeval p.q H := by
  obtain ⟨n,_,a,_,eq⟩ := p.clearRatio H
  exact ⟨n,a,⟨n,H,h,eq⟩,eq⟩

theorem avoids (hd : 0 < f.totalDegree) (rigid : RigidPole Y) {d : R} (hdn : d ∈ p.denom) :
    ¬ f - (Y.r:R) ∣ d := by
  have nd := mem_nonZeroDivisors_iff_ne_zero.mp (p.denomRegular hdn)
  obtain ⟨k,H,_,eq⟩ := hdn
  obtain ⟨n,hn,a,ha,ea⟩ := p.clearRatio H
  have same : d * p.V^n = p.V^k * a := by
    apply inc_injective
    rw [map_mul,map_mul,map_pow,map_pow,eq,ea]
    ring
  have vn : p.V ∈ Y.adj.W p.m := ⟨p.v,rfl⟩
  have mem := Y.adj.multiply (Y.adj.raise vn k) ha
  rw [← same] at mem
  intro dv
  obtain ⟨B,e⟩ := dvd_mul_of_dvd_left dv (p.V^n)
  have nz := mul_ne_zero nd (pow_ne_zero n p.vn)
  have nb : B ≠ 0 := fun z => nz (by rw [e,z,mul_zero])
  exact (rigidIff Y).mp rigid ((poleCriterion Y hd).mp
    ⟨_,B,Nat.add_pos_right _ (Nat.mul_pos p.pos hn),nb,e ▸ mem⟩)

abbrev patch := Localization p.denom
abbrev restrict := algebraMap R p.patch

theorem nonunit (hd : 0 < f.totalDegree) (rigid : RigidPole Y) :
    ¬ IsUnit (p.restrict (f - (Y.r:R))) := by
  rintro ⟨u,e⟩
  obtain ⟨⟨a,s⟩,eq⟩ := IsLocalization.surj p.denom (↑u⁻¹ : p.patch)
  change (↑u⁻¹ : p.patch) * p.restrict s.val = p.restrict a at eq
  apply p.avoids hd rigid s.property
  refine ⟨a,IsLocalization.injective p.patch p.denomRegular ?_⟩
  change p.restrict s.val = p.restrict (_ * a)
  rw [map_mul,← e,← eq,← mul_assoc,Units.mul_inv,one_mul]

theorem closedPoint (hd : 0 < f.totalDegree) (rigid : RigidPole Y) :
    ∃ J : Ideal p.patch, J.IsMaximal ∧ p.restrict (f - (Y.r:R)) ∈ J := by
  obtain ⟨J,hJ,le⟩ := Ideal.exists_le_maximal (Ideal.span {p.restrict (f - (Y.r:R))})
    (mt Ideal.span_singleton_eq_top.mp (p.nonunit hd rigid))
  exact ⟨J,hJ,le (Ideal.subset_span (Set.mem_singleton _))⟩
end Pair

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Smooth62 R27Terminal63 R27Canonical64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Stein
variable {P : Extension Y} {p : Pair Y} {I : Intersection p} (S : Stein P I)

/-- Comparison over the finite part of Stein factorization. Match every
closed point on the ratio chart to a geometric point of the Stein leaf,
with its full plane kernel. No marked point or nonempty intersection is given. -/
def ComparesPoints : Prop :=
  Finite {x // LevelPoint P S.map x} ∧
  ∀ J : Ideal p.patch, J.IsMaximal →
    ∃ (x : LeafPoint P S.map) (w : R →+* AlgebraicClosure T),
      x.val ≫ pullback.fst S.map (eta P) = spMap w ≫ Y.G.base.ι ∧
      ∀ a : R, p.restrict a ∈ J ↔ w a = 0

theorem hit (hd : 0 < f.totalDegree) (rigid : RigidPole Y) (cmp : S.ComparesPoints) :
    0 < S.hits := by
  obtain ⟨fin,compare⟩ := cmp
  obtain ⟨J,maximal,mem⟩ := p.closedPoint hd rigid
  obtain ⟨x,w,atX,kernel⟩ := compare J maximal
  let _ : Finite {x // LevelPoint P S.map x} := fin
  have ne : Nonempty {x // LevelPoint P S.map x} :=
    ⟨x,w,atX,(kernel _).mp mem⟩
  rw [S.countLevel]
  exact Nat.card_pos

def LineChart : Prop :=
  S.self = 0 → S.logDegree = 0 → S.genus = 0 → S.hits = 1 → S.infinity = 1 →
    ∃ (v : R) (H : AffineChart v),
      IntermediateField.adjoin ℚ {inc v} = IntermediateField.adjoin ℚ {S.parameter} ∧
      Recovers (H.φ (extend L f))

theorem fromHit (hd : 0 < f.totalDegree) (reg : Regular f) (low : Small Y)
    (rigid : RigidPole Y) (cmp : S.ComparesPoints) (chart : S.LineChart) :
    ∃ v : R, Coordinate v f ∧ ∃ d : ℚ[X], d ≠ 0 ∧ Generates v f d := by
  obtain ⟨sq,log,g,alt⟩ := S.numbers reg low
  obtain ⟨a,b⟩ := alt.resolve_right fun no => (S.hit hd rigid cmp).ne' no.1
  obtain ⟨v,H,_,recov⟩ := chart sq log g a b
  exact ⟨v,H.companion recov⟩
end Stein

def IncidenceWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y P => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ p : Pair Y, ∃ I : Intersection p, (∀ x, PrincipalPair p I.frame x) →
      ∃ S : Stein P I, S.ComparesPoints ∧ S.LineChart

theorem incidence (tails : Tails) (w : IncidenceWork tails) : Transverse tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc
  have pos : 0 < f.totalDegree := by omega
  have reg := domainRegular f _ ns
  obtain ⟨rigid,⟨p⟩⟩ := extractPair z.fixed pos reg res nc
  obtain ⟨I,free⟩ := w s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc
    rigid (noGrowth z.fixed hs pos ns arc low) p
  obtain ⟨S,comparison,chart⟩ := free (I.free low)
  obtain ⟨v,coord,_⟩ := S.fromHit pos reg low rigid comparison chart
  exact Or.inr ⟨v,coord⟩

theorem incidenceApplication (tails : Tails) (w : IncidenceWork tails)
    (other : ComposedWork tails) (last : LastShear tails)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual tails) : PolynomialValues.Statement :=
  R27Real66.finalApplication tv tails
    (sectorFromFrontier tails (assemble tails (incidence tails w) other last)) planes

theorem hitApplication (w : IncidenceWork tails67)
    (other : ComposedWork tails67) (last : LastShear tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual tails67) : PolynomialValues.Statement :=
  incidenceApplication tails67 w other last tv planes

end R27Transverse67
end
