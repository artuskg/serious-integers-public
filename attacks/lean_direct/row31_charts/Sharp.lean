import row31_charts.Tree
import row31_charts.Point
import row31_charts.Necessity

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

def pointPage : Page := ⟨pointProblem,pointPrimitive,pointPatch,pointRequest,point_spec⟩

theorem point_program :
    ∃ e, ∀ t : Ticket, Encodable.encode pointPage.q ∈ Machine.call e (Encodable.encode t) :=
  code_of_comp (Computable.const pointPage.q)

def boundedBudget (B : Datum → ℕ) (h : Computable B) : Budget where
  depth := B
  depth_comp := h
  quoteAt t _ := (0,B t.2.1,0)
  quote_comp := ((Computable.const 0).pair
    ((h.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair
      (Computable.const 0))).to₂

def boundedAtlas (B : Datum → ℕ) (h : Computable B) : Atlas :=
  ⟨boundedBudget B h,point_program.choose,fun _ => pointPage⟩

theorem bounded_effective (B : Datum → ℕ) (h : Computable B) :
    (boundedAtlas B h).Effective := fun t _ => point_program.choose_spec t

theorem bounded_charts (B : Datum → ℕ) (h : Computable B) :
    let A := boundedAtlas B h
    Charts A.valid rank A.hit (ask A.program) (respond A.budget) :=
  (boundedAtlas B h).charts (bounded_effective B h)

lemma bounded_covers {B : Datum → ℕ} {h : Computable B} {d : Datum} {m : ℕ} (hm : m ≤ B d)
    (n : ℕ) : (boundedAtlas B h).Covers n (d,[]) m := by
  have hn (r : Reply) : ¬limit 0 (B d) r.2 ≤ m := by simp [limit]; omega
  cases n <;> rw [Atlas.Covers] <;> exact fun r _ hr => (hn r hr).elim

/-- This is the reverse reduction only. Correctness of the supplied
numerical bound is precisely what allows the point page to pay no visits. -/
theorem bounded_cover (hs : Separation) : PersistentCover := by
  obtain ⟨B,h,hb⟩ := hs
  let A := boundedAtlas B h
  refine ⟨A,bounded_effective B h,?_⟩
  intro d _ _ _ _ _ _ _ _ m hn _
  have hk : B d ≤ A.tolerance d := le_max_right _ _
  have hm : m ≤ B d := le_of_not_gt fun ht => hb d m ht (hn.anti hk)
  exact bounded_covers hm _

theorem sharp : ArithmeticCharts ↔ Separation := ⟨necessary,of_cover ∘ bounded_cover⟩

theorem cover_iff : ArithmeticCharts ↔ PersistentCover :=
  ⟨bounded_cover ∘ necessary,of_cover⟩

end Row31.Ladder
end
