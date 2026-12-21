import R09Field85Apply

open scoped NumberField Matrix BigOperators
open NumberField R09Trace80
namespace R09CubicSig88

/- Closed controls on signs only. Bit true denotes a minus sign or a flip.
   Coordinate order starts at 0. No realization as a field is asserted. -/
def b3 : Fin 3 → Bool := ![false,true,false]
def m110 : Fin 3 → Bool := ![true,true,false]
def m011 : Fin 3 → Bool := ![false,true,true]
def empty3 : Fin 3 → Bool := fun _ => false

theorem firstFalsifier :
    negativeSum b3 m110 = 0 ∧ negativeSum b3 m011 = 0 ∧
    negativeSum (twisted b3 m011) m110 = 2 ∧
    ¬ 4 ∣ negativeSum (twisted b3 m011) m110 ∧
    m110 ≠ empty3 ∧ m011 ≠ empty3 ∧ m110 ≠ m011 := by
  refine ⟨?_,?_,?_,?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · norm_num [negativeSum,b3,m110,line,Fin.sum_univ_succ]
  · norm_num [negativeSum,b3,m011,line,Fin.sum_univ_succ]
  · norm_num [negativeSum,twisted,b3,m011,m110,line,Fin.sum_univ_succ]
  · norm_num [negativeSum,twisted,b3,m011,m110,line,Fin.sum_univ_succ]
  · exact Bool.noConfusion (congrFun h 0)
  · exact Bool.noConfusion (congrFun h 1)
  · exact Bool.noConfusion (congrFun h 0)

theorem oneBaseFails :
    ¬ ∀ s t : Fin 3 → Bool, 4 ∣ negativeSum b3 s → 4 ∣ negativeSum b3 t →
      s ≠ empty3 → t ≠ empty3 → s = t := by
  obtain ⟨h,k,_,_,hs,ht,hn⟩ := firstFalsifier
  exact fun bad => hn (bad m110 m011 (h.symm ▸ dvd_zero _) (k.symm ▸ dvd_zero _) hs ht)

theorem positiveFamily :
    (∀ z : Fin 3 → Bool, z 0 = z 1 →
      (twisted b3 z 0 ≠ twisted b3 z 1 ∧
       ∀ s : Fin 3 → Bool, s = empty3 ∨ s = m110 →
          negativeSum (twisted b3 z) s = 0)) ∧
    m110 ≠ empty3 ∧ m110 0 = m110 1 ∧
    negativeSum (twisted b3 m110) m110 = 0 := by
  refine ⟨?_,firstFalsifier.2.2.2.2.1,rfl,?_⟩
  · intro z hz
    constructor
    · cases h : z 1 <;> simp [twisted,b3,hz,h]
    · intro s hs
      rcases hs with rfl | rfl
      · simp [negativeSum,empty3]
      · cases h : z 1 <;> norm_num [negativeSum,twisted,b3,m110,line,Fin.sum_univ_succ,hz,h]
  · norm_num [negativeSum,twisted,b3,m110,line,Fin.sum_univ_succ]
    decide

theorem singletonExcluded :
    negativeSum b3 ![true,false,false] = 1 ∧
    ¬ 4 ∣ negativeSum b3 ![true,false,false] := by
  norm_num [negativeSum,b3,line,Fin.sum_univ_succ]

theorem noMixedIdentity :
    (∀ z s : Fin 3 → Bool, z = empty3 → s = empty3 →
      4 ∣ negativeSum (twisted empty3 z) s) ∧
    ¬ ∃ z : Fin 3 → Bool, z = empty3 ∧
      ∃ i j, twisted empty3 z i ≠ twisted empty3 z j := by
  constructor
  · rintro _ _ rfl rfl
    simp [negativeSum,empty3]
  · rintro ⟨_,rfl,i,j,h⟩
    exact h rfl

def b4 : Fin 4 → Bool := ![false,true,false,true]
def m4 (i j : Bool) : Fin 4 → Bool := ![i,i,j,j]

theorem fourTests :
    (∀ i j k l, 4 ∣ negativeSum (twisted b4 (m4 i j)) (m4 k l)) ∧
    m4 true false ≠ m4 false false ∧ m4 false true ≠ m4 false false ∧
    m4 true false ≠ m4 false true ∧
    ¬ (∀ i j k l, m4 i j ≠ m4 false false → m4 k l ≠ m4 false false →
      m4 i j = m4 k l) := by
  have hl : m4 true false ≠ m4 false false := fun h => Bool.noConfusion (congrFun h 0)
  have hr : m4 false true ≠ m4 false false := fun h => Bool.noConfusion (congrFun h 2)
  have hn : m4 true false ≠ m4 false true := fun h => Bool.noConfusion (congrFun h 0)
  refine ⟨?_,hl,hr,hn,fun h => hn (h true false false true hl hr)⟩
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [negativeSum,twisted,b4,m4,line,Fin.sum_univ_succ]

open scoped Classical
noncomputable section
abbrev RealPlace (F : Type) [Field F] [NumberField F] := F →ₐ[ℚ] ℝ
variable {F : Type} [Field F] [NumberField F]

def S (a : F) : Finset (RealPlace F) :=
  Finset.univ.filter fun x => negatives a x = true

def Opp (a : F) (x y : RealPlace F) : Prop :=
  (x a < 0 ∧ 0 < y a) ∨ (0 < x a ∧ y a < 0)

def Mixed (a : F) : Prop := ∃ x y : RealPlace F, x ≠ y ∧ Opp a x y

def Shape (δ σ : F) : Prop :=
  S σ = ∅ ∨ ∃ x y : RealPlace F, x ≠ y ∧ S σ = {x,y} ∧ Opp δ x y

def EmptyFamily (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ τ : F, FiniteUnramified τ → S τ = ∅

def Live (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ σ : F, FiniteUnramified σ ∧ S σ ≠ ∅

def Stable (δ : F) (x y : RealPlace F) : Prop :=
  Opp δ x y ∧
  (∀ (z : F) (B : FI F), z ≠ 0 → principal z = B ^ 2 →
    Opp (δ*z) x y ∧ negatives z x = negatives z y ∧ Mixed (δ*z)) ∧
  ∀ τ : F, FiniteUnramified τ →
    (∃ B : FI F, principal τ = B ^ 2) ∧
    Opp (δ*τ) x y ∧ negatives τ x = negatives τ y ∧ Mixed (δ*τ)

def Fixed (δ : F) : Prop :=
  ∃ x y : RealPlace F, x ≠ y ∧
    (∃ σ : F, FiniteUnramified σ ∧ S σ = {x,y}) ∧
    (∀ T : Finset (RealPlace F), (∃ τ : F, FiniteUnramified τ ∧ S τ = T) ↔
       T = ∅ ∨ T = {x,y}) ∧ Stable δ x y

def Transport (δ : F) (I : FI F) : Prop :=
  ∀ (z : F) (B : FI F), z ≠ 0 → principal z = B ^ 2 →
    δ*z ≠ 0 ∧ principal (δ*z) * delta F = (I*B)^2 ∧
    ∀ σ : F, FiniteUnramified σ → Shape (δ*z) σ ∧
      ∀ x y : RealPlace F, x ≠ y → S σ = {x,y} →
        Opp δ x y ∧ Opp (δ*z) x y ∧ negatives z x = negatives z y

def PairwiseUnique (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ σ τ : F, FiniteUnramified σ → FiniteUnramified τ →
    S σ ≠ ∅ → S τ ≠ ∅ → S σ = S τ

def Supply (δ : F) : Prop :=
  ∃ (z : F) (B : FI F), z ≠ 0 ∧ principal z = B^2 ∧ Mixed (δ*z)

def Patterns (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ b : RealPlace F → Bool, ∃ (z : F) (B : FI F),
     z ≠ 0 ∧ principal z = B^2 ∧ negatives z = b

def Works (a : F) (J : FI F) : Prop :=
  a ≠ 0 ∧ principal a * delta F = J^2 ∧ Mixed a ∧
  ∀ τ : F, FiniteUnramified τ → Mixed (a*τ)

def Adjusted (δ : F) (I : FI F) : Prop :=
  ∃ (z : F) (B : FI F), z ≠ 0 ∧ principal z = B^2 ∧
    ∃ (δ' : F) (J : FI F), δ' = δ*z ∧ J = I*B ∧ Works δ' J

def Branches (δ : F) (I : FI F) : Prop :=
  (Live F → Fixed δ ∧ Works δ I ∧ Adjusted δ I) ∧
  (EmptyFamily F → ∀ (z : F) (B : FI F), z ≠ 0 → principal z = B^2 →
    Mixed (δ*z) → Works (δ*z) (I*B)) ∧
  (EmptyFamily F → Fintype.card (RealPlace F) = 3 → Patterns F →
    Supply δ ∧ Adjusted δ I) ∧
  ((EmptyFamily F → Supply δ) → Adjusted δ I) ∧
  ((EmptyFamily F → Fintype.card (RealPlace F) = 3 ∧ Patterns F) → Adjusted δ I)

def Conclusion (δ : F) (I : FI F) : Prop :=
  (∀ σ : F, FiniteUnramified σ → Shape δ σ) ∧
  Transport δ I ∧ PairwiseUnique F ∧
  (FiniteUnramified (1 : F) ∧ S (1 : F) = ∅) ∧
  (EmptyFamily F ∨ Fixed δ) ∧ Branches δ I

def Target : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3 →
    ∀ (δ : F) (I : FI F), δ ≠ 0 → principal δ * delta F = I^2 → Conclusion δ I

def DegreeTarget : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ 3 →
    ∀ (δ : F) (I : FI F), δ ≠ 0 → principal δ * delta F = I^2 → Conclusion δ I

theorem consumeBranches (h : Target) (F : Type) [Field F] [NumberField F]
    (hc : Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3) (δ : F) (I : FI F)
    (hd : δ ≠ 0) (hi : principal δ * delta F = I^2) :
    (Live F → Fixed δ ∧ Works δ I ∧ Adjusted δ I) ∧
    (EmptyFamily F → ∀ (z : F) (B : FI F), z ≠ 0 → principal z = B^2 →
      Mixed (δ*z) → Works (δ*z) (I*B)) ∧
    (EmptyFamily F → Fintype.card (RealPlace F) = 3 → Patterns F →
      Supply δ ∧ Adjusted δ I) ∧
    ((EmptyFamily F → Supply δ) → Adjusted δ I) ∧
    ((EmptyFamily F → Fintype.card (RealPlace F) = 3 ∧ Patterns F) → Adjusted δ I) :=
  (h F hc δ I hd hi).2.2.2.2.2

theorem consumeOne (h : Target) (F : Type) [Field F] [NumberField F]
    (hc : Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3) (δ : F) (I : FI F)
    (hd : δ ≠ 0) (hi : principal δ * delta F = I^2)
    (he : EmptyFamily F → Supply δ) :
    ∃ (z : F) (B : FI F), z ≠ 0 ∧ principal z = B^2 ∧
      ∃ (δ' : F) (J : FI F), δ' = δ*z ∧ J = I*B ∧ δ' ≠ 0 ∧
        principal δ' * delta F = J^2 ∧ Mixed δ' ∧
        ∀ τ : F, FiniteUnramified τ → Mixed (δ'*τ) :=
  (consumeBranches h F hc δ I hd hi).2.2.2.1 he

theorem ratControl :
    Fintype.card (ℚ →ₐ[ℚ] ℝ) ≤ 3 ∧ Module.finrank ℚ ℚ ≤ 3 ∧
    FiniteUnramified (1 : ℚ) ∧ S (1 : ℚ) = ∅ ∧ (1 : ℚ) ≠ 0 ∧
    (1 : FI ℚ) ≠ 0 ∧ principal (1 : ℚ) * delta ℚ = (1 : FI ℚ)^2 :=
  ⟨(R09Field85.realCount ℚ).trans (by simp), by simp, R09Field85.splitOne.1,
    by simp [S,negatives], R09Field85.unitInput⟩

theorem zeroExcluded (F : Type) [Field F] [NumberField F] :
    ¬ FiniteUnramified (0 : F) ∧ ¬ ∃ B : FI F, (0 : F) ≠ 0 ∧ principal (0 : F) = B^2 :=
  ⟨fun h => h.1 rfl, fun ⟨_,h,_⟩ => h rfl⟩

theorem ratConsumer (h : Target) : Conclusion (1 : ℚ) 1 :=
  h ℚ ratControl.1 1 1 R09Field85.unitInput.1 R09Field85.unitInput.2.2

end
end R09CubicSig88

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 4000000
#check @R09CubicSig88.b3
#print R09CubicSig88.b3
#print axioms R09CubicSig88.b3
#check @R09CubicSig88.m110
#print R09CubicSig88.m110
#print axioms R09CubicSig88.m110
#check @R09CubicSig88.m011
#print R09CubicSig88.m011
#print axioms R09CubicSig88.m011
#check @R09CubicSig88.empty3
#print R09CubicSig88.empty3
#print axioms R09CubicSig88.empty3
#check @R09CubicSig88.firstFalsifier
#print R09CubicSig88.firstFalsifier
#print axioms R09CubicSig88.firstFalsifier
#check @R09CubicSig88.oneBaseFails
#print R09CubicSig88.oneBaseFails
#print axioms R09CubicSig88.oneBaseFails
#check @R09CubicSig88.positiveFamily
#print R09CubicSig88.positiveFamily
#print axioms R09CubicSig88.positiveFamily
#check @R09CubicSig88.singletonExcluded
#print R09CubicSig88.singletonExcluded
#print axioms R09CubicSig88.singletonExcluded
#check @R09CubicSig88.noMixedIdentity
#print R09CubicSig88.noMixedIdentity
#print axioms R09CubicSig88.noMixedIdentity
#check @R09CubicSig88.b4
#print R09CubicSig88.b4
#print axioms R09CubicSig88.b4
#check @R09CubicSig88.m4
#print R09CubicSig88.m4
#print axioms R09CubicSig88.m4
#check @R09CubicSig88.fourTests
#print R09CubicSig88.fourTests
#print axioms R09CubicSig88.fourTests
#check @R09CubicSig88.RealPlace
#print R09CubicSig88.RealPlace
#print axioms R09CubicSig88.RealPlace
#check @R09CubicSig88.S
#print R09CubicSig88.S
#print axioms R09CubicSig88.S
#check @R09CubicSig88.Opp
#print R09CubicSig88.Opp
#print axioms R09CubicSig88.Opp
#check @R09CubicSig88.Mixed
#print R09CubicSig88.Mixed
#print axioms R09CubicSig88.Mixed
#check @R09CubicSig88.Shape
#print R09CubicSig88.Shape
#print axioms R09CubicSig88.Shape
#check @R09CubicSig88.EmptyFamily
#print R09CubicSig88.EmptyFamily
#print axioms R09CubicSig88.EmptyFamily
#check @R09CubicSig88.Live
#print R09CubicSig88.Live
#print axioms R09CubicSig88.Live
#check @R09CubicSig88.Stable
#print R09CubicSig88.Stable
#print axioms R09CubicSig88.Stable
#check @R09CubicSig88.Fixed
#print R09CubicSig88.Fixed
#print axioms R09CubicSig88.Fixed
#check @R09CubicSig88.Transport
#print R09CubicSig88.Transport
#print axioms R09CubicSig88.Transport
#check @R09CubicSig88.PairwiseUnique
#print R09CubicSig88.PairwiseUnique
#print axioms R09CubicSig88.PairwiseUnique
#check @R09CubicSig88.Supply
#print R09CubicSig88.Supply
#print axioms R09CubicSig88.Supply
#check @R09CubicSig88.Patterns
#print R09CubicSig88.Patterns
#print axioms R09CubicSig88.Patterns
#check @R09CubicSig88.Works
#print R09CubicSig88.Works
#print axioms R09CubicSig88.Works
#check @R09CubicSig88.Adjusted
#print R09CubicSig88.Adjusted
#print axioms R09CubicSig88.Adjusted
#check @R09CubicSig88.Branches
#print R09CubicSig88.Branches
#print axioms R09CubicSig88.Branches
#check @R09CubicSig88.Conclusion
#print R09CubicSig88.Conclusion
#print axioms R09CubicSig88.Conclusion
#check @R09CubicSig88.Target
#print R09CubicSig88.Target
#print axioms R09CubicSig88.Target
#check @R09CubicSig88.DegreeTarget
#print R09CubicSig88.DegreeTarget
#print axioms R09CubicSig88.DegreeTarget
#check @R09CubicSig88.consumeBranches
#print R09CubicSig88.consumeBranches
#print axioms R09CubicSig88.consumeBranches
#check @R09CubicSig88.consumeOne
#print R09CubicSig88.consumeOne
#print axioms R09CubicSig88.consumeOne
#check @R09CubicSig88.ratControl
#print R09CubicSig88.ratControl
#print axioms R09CubicSig88.ratControl
#check @R09CubicSig88.zeroExcluded
#print R09CubicSig88.zeroExcluded
#print axioms R09CubicSig88.zeroExcluded
#check @R09CubicSig88.ratConsumer
#print R09CubicSig88.ratConsumer
#print axioms R09CubicSig88.ratConsumer
