import row31_charts.Contact
import row31_charts.Requests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num


/-- The price and reserve depend on the input and the current cut.
The reserve is included before comparing with the solver's integer. -/
def limit (k b : ℕ) (C : ℤ) : ℕ := (k+1)*(b+C.natAbs)+1

theorem limit_strict {k b m : ℕ} {C : ℤ} (h : limit k b C ≤ m) :
    (b : ℝ) + C < (m : ℝ) / ((k : ℝ)+1) := by
  rw [lt_div_iff₀ (by positivity),mul_comm]
  have hh : (k+1)*(b+C.natAbs) < m := h
  have he : (C : ℝ) ≤ (C.natAbs : ℝ) := by
    rw [← Int.cast_natCast]
    exact Int.cast_le.mpr Int.le_natAbs
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right he (b : ℝ))
    (by positivity)) (by exact_mod_cast hh)

variable {P : Solvers.Problem} {p : Patch P.π} {α : P.K} {q : Request}

/-- One eligible lift and field, in the solver's own notation. -/
structure Lift (P : Solvers.Problem) where
  x : AlgPt P.π
  off : supp x.val ∉ P.D.support
  field : FieldOfDefinition x
  degree : Module.finrank P.K field.F ≤ 1
  y : P.Y.pt (AlgebraicClosure P.K)
  maps : y.hom ≫ P.f = x.val

def revenue (u : Lift P) :=
  P.hKD.height u.y - (P.ε : ℝ) * P.hA.height u.y - normalizedLogDiscriminant u.field.F

def expense (u : Lift P) := P.contact.count ⟨u.field.desc.val⟩

theorem excess_iff (hq : Realization q P α p) (h : Poly) (C : ℤ) :
    Excess P (P.exception α p h) C ↔
    ∃ u : Lift P, supp u.x.val ∉ P.exception α p h ∧ expense u + C < revenue u := by
  constructor
  · rintro ⟨x,hx,hd,F,hf,hh⟩
    obtain ⟨y,hy,_⟩ := unique_lift hq.1 x hx
    refine ⟨⟨x,hd,F,hf,y,hy⟩,hx,?_⟩
    dsimp only [expense,revenue]
    linarith only [hh y hy]
  · rintro ⟨u,hx,hh⟩
    refine ⟨u.x,hx,u.off,u.field,u.degree,fun z hz => ?_⟩
    rw [(unique_lift hq.1 u.x hx).unique hz u.maps]
    unfold expense revenue at hh
    linarith only [hh]

/-- This local comparison is only needed on visits not passed to a
descendant. The supporting integer may be exponentially large. -/
def Paid (P : Solvers.Problem) (Z : Set P.X) (k b m : ℕ) : Prop :=
  ∃ u : Lift P, supp u.x.val ∉ Z ∧ ∃ N : ℕ, 0 < N ∧
    Supported P.contact ⟨u.field.desc.val⟩ N ∧
    Real.log (radical N) + (m : ℝ) / ((k : ℝ)+1) ≤ revenue u + b

theorem paid_excess (hq : Realization q P α p) (h : Poly) {C : ℤ} {k b m : ℕ}
    (hm : limit k b C ≤ m) (hh : Paid P (P.exception α p h) k b m) :
    Excess P (P.exception α p h) C := by
  obtain ⟨u,hu,N,hn,hs,hv⟩ := hh
  apply (excess_iff hq h C).mpr
  have hle : expense u ≤ Real.log (radical N) := count_radical _ _ hn hs
  exact ⟨u,hu,by linarith only [limit_strict hm,hle,hv]⟩

/-- An independent support estimate that works with an arbitrary
integer carrier and any number of real places. -/
theorem pay_of_height {Z : Set P.X} {k b m N : ℕ} (u : Lift P)
    (hu : supp u.x.val ∉ Z) (hn : 0 < N) (hs : Supported P.contact ⟨u.field.desc.val⟩ N)
    {H L R : ℝ}
    (hd : normalizedLogDiscriminant u.field.F ≤ L)
    (ha : P.hA.height u.y ≤ H)
    (hr : Real.log N ≤ R)
    (hc : R + L + (P.ε : ℝ)*H + (m : ℝ)/((k : ℝ)+1) ≤ P.hKD.height u.y + b) :
    Paid P Z k b m := by
  refine ⟨u,hu,N,hn,hs,?_⟩
  have hp : 0 < (P.ε : ℝ) := by exact_mod_cast P.eps_pos
  have hr' : 0 < radical N := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd N) hn
  have hlog : Real.log (radical N) ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd N))
  unfold revenue
  linarith only [hlog,hr,hc,hd,mul_le_mul_of_nonneg_left ha hp.le]

/-- Carry a first correct inequality into a second comparison, with a
nonnegative multiplicity. Neither error-height term may be dropped. -/
theorem pay_after {P₀ : Solvers.Problem} {Z₀ : Set P₀.X} {Z : Set P.X}
    {C₀ : ℤ} (hc : P₀.Correct Z₀ C₀) (a : Lift P₀) (ha : supp a.x.val ∉ Z₀)
    {r : ℝ} (hr : 0 ≤ r) {k b m N : ℕ} (u : Lift P)
    (hu : supp u.x.val ∉ Z) (hn : 0 < N) (hs : Supported P.contact ⟨u.field.desc.val⟩ N)
    (h : r * (expense a + C₀) + Real.log (radical N) + (m : ℝ)/((k : ℝ)+1) ≤
      r * revenue a + revenue u + b) : Paid P Z k b m := by
  have h₀ := (hc a.x ha a.off a.field (a.degree.trans P₀.degree_pos)).2 a.y a.maps
  have hv : revenue a ≤ expense a + C₀ := by unfold revenue expense; linarith only [h₀]
  exact ⟨u,hu,N,hn,hs,by linarith only [h,mul_le_mul_of_nonneg_left hv hr]⟩

end Row31.Ladder
end
