import R09Primitive76Freeze
import R09Primitive76
import R09Primitive76Apply

open Primitive76

set_option pp.universes true
set_option pp.proofs true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.maxSteps 10000000
set_option pp.deepTerms true
set_option pp.funBinderTypes true
set_option pp.piBinderNames true
set_option maxHeartbeats 4000000
#check Primitive76.Row
#print Primitive76.Row
#print axioms Primitive76.Row
#check Primitive76.V
#print Primitive76.V
#print axioms Primitive76.V
#check Primitive76.gram
#print Primitive76.gram
#print axioms Primitive76.gram
#check Primitive76.Guard
#print Primitive76.Guard
#print axioms Primitive76.Guard
#check Primitive76.Primitive
#print Primitive76.Primitive
#print axioms Primitive76.Primitive
#check Primitive76.Cyclic
#print Primitive76.Cyclic
#print axioms Primitive76.Cyclic
#check Primitive76.Reduction
#print Primitive76.Reduction
#print axioms Primitive76.Reduction
#check Primitive76.SquareAt
#print Primitive76.SquareAt
#print axioms Primitive76.SquareAt
#check Primitive76.OrderFn
#print Primitive76.OrderFn
#print axioms Primitive76.OrderFn
#check Primitive76.UnitAt
#print Primitive76.UnitAt
#print axioms Primitive76.UnitAt
#check Primitive76.Table
#print Primitive76.Table
#print axioms Primitive76.Table
#check Primitive76.LawA
#print Primitive76.LawA
#print axioms Primitive76.LawA
#check Primitive76.Integral
#print Primitive76.Integral
#print axioms Primitive76.Integral
#check Primitive76.SplitPoint
#print Primitive76.SplitPoint
#print axioms Primitive76.SplitPoint
#check Primitive76.Good
#print Primitive76.Good
#print axioms Primitive76.Good
#check Primitive76.Total
#print Primitive76.Total
#print axioms Primitive76.Total
#check Primitive76.Mixed
#print Primitive76.Mixed
#print axioms Primitive76.Mixed
#check Primitive76.CasesAt
#print Primitive76.CasesAt
#print axioms Primitive76.CasesAt
#check Primitive76.Target
#print Primitive76.Target
#print axioms Primitive76.Target
#check Primitive76.Family
#print Primitive76.Family
#print axioms Primitive76.Family
#check Primitive76.Output
#print Primitive76.Output
#print axioms Primitive76.Output
#check Primitive76.legalRow
#print Primitive76.legalRow
#print axioms Primitive76.legalRow
#check Primitive76.badRow
#print Primitive76.badRow
#print axioms Primitive76.badRow
#check Primitive76.modThree
#print Primitive76.modThree
#print axioms Primitive76.modThree
#check Primitive76.ratOrder
#print Primitive76.ratOrder
#print axioms Primitive76.ratOrder
#check Primitive76.sampleTable
#print Primitive76.sampleTable
#print axioms Primitive76.sampleTable
#check Primitive76.sampleBit
#print Primitive76.sampleBit
#print axioms Primitive76.sampleBit
#check Primitive76.otherRow
#print Primitive76.otherRow
#print axioms Primitive76.otherRow
#check Primitive76.shifted
#print Primitive76.shifted
#print axioms Primitive76.shifted
#check Primitive76.scaledRow
#print Primitive76.scaledRow
#print axioms Primitive76.scaledRow
#check Primitive76.CoeffTest
#print Primitive76.CoeffTest
#print axioms Primitive76.CoeffTest
#check Primitive76.Dual3
#print Primitive76.Dual3
#print axioms Primitive76.Dual3
#check Primitive76.projection3
#print Primitive76.projection3
#print axioms Primitive76.projection3
#check Primitive76.Corrected
#print Primitive76.Corrected
#print axioms Primitive76.Corrected
#check (@Primitive76.consumer : ∀ (_vanish : Target) (g h : Row) (K : ℕ → Table) (b : ℕ → ℤ)
    (_H : Family g h K b), Output b)
#print Primitive76.consumer
#print axioms Primitive76.consumer
#check (@Primitive76.legalRowProof : Primitive legalRow ∧ ¬ IsUnit legalRow.a ∧ ¬ IsUnit legalRow.b)
#print Primitive76.legalRowProof
#print axioms Primitive76.legalRowProof
#check (@Primitive76.excludedRow : badRow.a ≠ legalRow.a ∧ ¬ Guard badRow 3 ∧ ¬ Primitive badRow ∧
    (∀ v, modThree (gram badRow v) = (0, (v.2.1 : ZMod 3), 0)) ∧
    modThree (gram badRow (0,1,0)) ≠ 0 ∧ modThree (gram legalRow (0,1,0)) ≠ 0 ∧
    (modThree (gram legalRow (0,1,0))).1 ≠ 0)
#print Primitive76.excludedRow
#print axioms Primitive76.excludedRow
#check (@Primitive76.otherPrimitive : Primitive otherRow)
#print Primitive76.otherPrimitive
#print axioms Primitive76.otherPrimitive
#check (@Primitive76.sampleGood : ∀ (l : ℕ) (_hl : l.Prime) (_hn : l ≠ 2), Good legalRow otherRow l (sampleTable l))
#print Primitive76.sampleGood
#print axioms Primitive76.sampleGood
#check (@Primitive76.legal : Family legalRow otherRow sampleTable sampleBit)
#print Primitive76.legal
#print axioms Primitive76.legal
#check (@Primitive76.dyadic : LawA (sampleTable 2) 1 ∧ ¬ LawA (sampleTable 2) 0 ∧
    (∀ l, l ∈ ({2} : Finset ℕ) ↔ l.Prime ∧ sampleBit l = 1) ∧
    (∏ l ∈ ({2} : Finset ℕ), l) = 2)
#print Primitive76.dyadic
#print axioms Primitive76.dyadic
#check (@Primitive76.scaleBit : ∀ (K : Table) (b : ℤ) (_H : LawA K b), LawA (shifted K) (1-b))
#print Primitive76.scaleBit
#print axioms Primitive76.scaleBit
#check (@Primitive76.near : (∀ x, gram scaledRow x = (9 : ℤ) • gram legalRow x) ∧
    ¬ Guard scaledRow 3 ∧ Guard otherRow 3 ∧
    Good scaledRow otherRow 3 (shifted (sampleTable 3)) ∧
    Integral (shifted (sampleTable 3)) ∧ LawA (shifted (sampleTable 3)) 1 ∧
    ¬ LawA (shifted (sampleTable 3)) 0)
#print Primitive76.near
#print axioms Primitive76.near
#check (@Primitive76.equalBoundary : CoeffTest (12/5) 1 1 1 7 31 1 (-19/2) 0 0 2 0 ∧
    (1 + 2*(-19/2) : ℚ) = -18 ∧ (1 - 2*(-19/2) : ℚ) = 20 ∧ (2 : ℤ) ≠ 0)
#print Primitive76.equalBoundary
#print axioms Primitive76.equalBoundary
#check (@Primitive76.lessBoundary : CoeffTest 12 1 9 3 1 1 5 (-1/2) 0 1 0 0 ∧ (0 : ℤ) < 1)
#print Primitive76.lessBoundary
#print axioms Primitive76.lessBoundary
#check (@Primitive76.greaterBoundary : CoeffTest 12 9 1 3 1 1 5 (-1/2) 1 0 0 0 ∧ (1 : ℤ) > 0)
#print Primitive76.greaterBoundary
#print axioms Primitive76.greaterBoundary
#check (@Primitive76.totalBoundary : padicValRat 3 (1/27) = -3 ∧ padicValRat 3 (2*(1/27)-1) = -3 ∧
    LawA (fun e d v => e = 3 ∧ d = 3 ∧ v = -3) 0 ∧
    ¬ LawA (fun e d v => e = 3 ∧ d = 3 ∧ v = -3) 1 ∧
    LawA (fun e d v => e = 2 ∧ d = 3 ∧ v = -3) 1)
#print Primitive76.totalBoundary
#print axioms Primitive76.totalBoundary
#check (@Primitive76.boundary : sampleBit 2 = 1 ∧ sampleBit 3 = 0 ∧
    ¬ (∀ (g h : Row) (l : ℕ), l.Prime → l ≠ 2 → Guard h l →
      ∀ (K : Table) (b : ℤ), CasesAt g h l K → Integral K → LawA K b → b = 0))
#print Primitive76.boundary
#print axioms Primitive76.boundary
#check (@Primitive76.charDual : CharP Dual3 3)
#print Primitive76.charDual
#print axioms Primitive76.charDual
#check (@Primitive76.reductionControl : ∀ (g : Row) (n : ℕ) (_h : n = 0 ∨ g = badRow), Reduction g 3 n)
#print Primitive76.reductionControl
#print axioms Primitive76.reductionControl
#check (@Primitive76.excludedSquare : SquareAt badRow 3 2)
#print Primitive76.excludedSquare
#print axioms Primitive76.excludedSquare
#check (@Primitive76.unitSquare : ∀ (g : Row), SquareAt g 3 0)
#print Primitive76.unitSquare
#print axioms Primitive76.unitSquare
#check (@Primitive76.totalModel : Total legalRow otherRow 3
    (fun e d v => (e = 1 ∧ d = 0 ∧ v = 0) ∨ (e = 3 ∧ d = 3 ∧ v = -3)))
#print Primitive76.totalModel
#print axioms Primitive76.totalModel
#check (@Primitive76.mixedModel : Mixed legalRow otherRow 3 (sampleTable 3))
#print Primitive76.mixedModel
#print axioms Primitive76.mixedModel
#check (@Primitive76.rowCoprime : ∀ (g : Row) (_hp : Primitive g), IsCoprime g.a g.b)
#print Primitive76.rowCoprime
#print axioms Primitive76.rowCoprime
#check (@Primitive76.principalMinors : ∀ (g : Row) (_hp : Primitive g), 0*g.x - g.a*g.a = -(g.a^2) ∧ 0*g.z - g.b*g.b = -(g.b^2) ∧
      IsCoprime (-(g.a^2)) (-(g.b^2)))
#print Primitive76.principalMinors
#print axioms Primitive76.principalMinors
#check (@Primitive76.spanIdentity : ∀ (g : Row) (r s : ℤ) (v : V), ∃ k : ℤ, ∃ u : V, (r*g.a+s*g.b)^2 • v = k • ((0,-s,r) : V) + gram g u)
#print Primitive76.spanIdentity
#print axioms Primitive76.spanIdentity
#check (@Primitive76.minorsForceCyclic : ∀ (g : Row) (_h : IsCoprime (-(g.a^2)) (-(g.b^2))), Cyclic g)
#print Primitive76.minorsForceCyclic
#print axioms Primitive76.minorsForceCyclic
#check (@Primitive76.cyclicCokernel : ∀ (g : Row) (_hp : Primitive g), Cyclic g)
#print Primitive76.cyclicCokernel
#print axioms Primitive76.cyclicCokernel
#check (@Primitive76.residuePivot : ∀ (g : Row) (l : ℕ) (_hl : l.Prime) (_hp : Guard g l), ∃ r s t : ℤ, r*g.a+s*g.b = 1+t*l)
#print Primitive76.residuePivot
#print axioms Primitive76.residuePivot
#check (@Primitive76.localCyclic : ∀ (g : Row) (l : ℕ) (_hl : l.Prime) (_hp : Guard g l)
    (R : Type) [CommRing R] [CharP R l] (ρ : V →ₗ[ℤ] R) (_onto : Function.Surjective ρ)
    (_kill : ∀ v, ρ (gram g v) = 0), ∃ y : R, ∀ x : R, ∃ k : ℤ, x = (k : R) * y)
#print Primitive76.localCyclic
#print axioms Primitive76.localCyclic
#check (@Primitive76.twoResidues : ∀ (l : ℕ) (_hl : l.Prime) (R : Type) [CommRing R] [CharP R l]
    (π : R) (_hne : π ≠ 0) (_hsq : π^2 = 0) (a b : ℤ) (_e : (a : R) = (b : R)*π), (l : ℤ) ∣ a ∧ (l : ℤ) ∣ b)
#print Primitive76.twoResidues
#print axioms Primitive76.twoResidues
#check (@Primitive76.exponentBelowTwo : ∀ (g : Row) (l n : ℕ) (_hl : l.Prime) (_hp : Guard g l)
    (_red : Reduction g l n), n < 2)
#print Primitive76.exponentBelowTwo
#print axioms Primitive76.exponentBelowTwo
#check (@Primitive76.ramifiedZero : ∀ (g : Row) (l : ℕ) (_hl : l.Prime) (_hp : Guard g l)
    (n : ℤ) (_sq : SquareAt g l n), n = 0)
#print Primitive76.ramifiedZero
#print axioms Primitive76.ramifiedZero
#check (@Primitive76.orderSquare : ∀ (F : Type) [Field F] (o : OrderFn F) (x : F) (_hx : x ≠ 0), o.v (x^2) = 2 * o.v x)
#print Primitive76.orderSquare
#print axioms Primitive76.orderSquare
#check (@Primitive76.rootOrder : ∀ (F : Type) [Field F] (o : OrderFn F) (x y c : F)
    (_hx : x ≠ 0) (_hy : y ≠ 0) (_hc : c^2 = x*y), c ≠ 0 ∧ 2*o.v c = o.v x + o.v y)
#print Primitive76.rootOrder
#print axioms Primitive76.rootOrder
#check (@Primitive76.unequalSum : ∀ (F : Type) [Field F] (o : OrderFn F) (x y : F)
    (_hx : x ≠ 0) (_hy : y ≠ 0) (_h : o.v x ≠ o.v y), x+y ≠ 0 ∧ o.v (x+y) = min (o.v x) (o.v y))
#print Primitive76.unequalSum
#print axioms Primitive76.unequalSum
#check (@Primitive76.normUnit : ∀ (F : Type) [Field F] (o : OrderFn F) (D x y : F)
    (_hD : D ≠ 0) (_hd : o.v D = 1) (_hu : UnitAt o (x^2-D*y^2)), UnitAt o x)
#print Primitive76.normUnit
#print axioms Primitive76.normUnit
#check (@Primitive76.cancelTwo : ∀ (F : Type) [Field F] (o : OrderFn F) (x : F)
    (_ht : UnitAt o 2) (_hx : UnitAt o (2*x)), UnitAt o x)
#print Primitive76.cancelTwo
#print axioms Primitive76.cancelTwo
#check (@Primitive76.twoUnits : ∀ (F : Type) [Field F] (o : OrderFn F) (g : Row) (l : ℕ)
    (p : Fin 3 → F) (_hp : Guard g l) (_sp : SplitPoint o g l p), (o.v (p 0) = 0 ∧ o.v (p 1) = 0) ∨ (o.v (p 0) = 0 ∧ o.v (p 2) = 0) ∨
    (o.v (p 1) = 0 ∧ o.v (p 2) = 0))
#print Primitive76.twoUnits
#print axioms Primitive76.twoUnits
#check (@Primitive76.detect : ∀ (K : Table) (bit e d v : ℤ) (_law : LawA K bit) (_place : K e d v)
    (_odd : e = 1 ∨ e = 3) (_even : (v+d)%2 = 0), bit = 0)
#print Primitive76.detect
#print axioms Primitive76.detect
#check (@Primitive76.goodPrime : ∀ (g h : Row) (l : ℕ) (K : Table) (bit : ℤ)
    (_pg : Guard g l) (_ph : Guard h l) (_good : Good g h l K)
    (_intg : Integral K) (_law : LawA K bit), bit = 0)
#print Primitive76.goodPrime
#print axioms Primitive76.goodPrime
#check (@Primitive76.totalOrder : ∀ (F : Type) [Field F] (o : OrderFn F) (p q A T : F) (d t : ℤ)
    (_ht : UnitAt o 2) (_hd : 0 < d) (_pn : p ≠ 0) (_qn : q ≠ 0)
    (_vp : o.v p+d = 0) (_vq : o.v q+d = 0) (_root : A^2 = p*q)
    (_tn : T ≠ 0) (_tv : o.v T = 3*t) (_ti : 0 ≤ t) (_un : 2*A-T ≠ 0), o.v A = -d ∧ o.v (2*A-T) = -d)
#print Primitive76.totalOrder
#print axioms Primitive76.totalOrder
#check (@Primitive76.totalPrime : ∀ (g h : Row) (l : ℕ) (K : Table) (bit : ℤ)
    (_hl : l.Prime) (_pg : Guard g l) (_ph : Guard h l) (_total : Total g h l K)
    (_intg : Integral K) (_law : LawA K bit), bit = 0)
#print Primitive76.totalPrime
#print axioms Primitive76.totalPrime
#check (@Primitive76.coefficientOrder : ∀ (F : Type) [Field F] (o : OrderFn F) (a b u v w z : F)
    (_ht : UnitAt o 2) (_hw : UnitAt o w) (_eq : 4*w*z = -(u*b+v*a))
    (_hr : 2*z ≠ 0), u*b+v*a ≠ 0 ∧ o.v (2*z) = o.v (u*b+v*a))
#print Primitive76.coefficientOrder
#print axioms Primitive76.coefficientOrder
#check (@Primitive76.equalSums : ∀ (F : Type) [Field F] (o : OrderFn F) (c r : F) (k : ℤ)
    (_ht : UnitAt o 2) (_cn : c ≠ 0) (_cv : o.v c = k)
    (_rv : r = 0 ∨ k ≤ o.v r) (_plus : c+r ≠ 0) (_minus : c-r ≠ 0), k ≤ o.v (c+r) ∧ k ≤ o.v (c-r) ∧ (o.v (c+r) = k ∨ o.v (c-r) = k))
#print Primitive76.equalSums
#print axioms Primitive76.equalSums
#check (@Primitive76.unequalSums : ∀ (F : Type) [Field F] (o : OrderFn F) (c r : F)
    (_cn : c ≠ 0) (_rn : r ≠ 0) (_lt : o.v r < o.v c), o.v (c+r) = o.v r ∧ o.v (c-r) = o.v r)
#print Primitive76.unequalSums
#print axioms Primitive76.unequalSums
#check (@Primitive76.mixedOrders : ∀ (F : Type) [Field F] (o : OrderFn F) (a b c u v w z : F) (s t : ℤ)
    (_ht : UnitAt o 2) (_an : a ≠ 0) (_bn : b ≠ 0)
    (_av : o.v a = 2*s) (_bv : o.v b = 2*t) (_hu : UnitAt o u) (_hv : UnitAt o v)
    (_hw : UnitAt o w) (_root : c^2 = a*b) (_eq : 4*w*z = -(u*b+v*a))
    (_plus : c+2*z ≠ 0) (_minus : c-2*z ≠ 0), o.v c = s+t ∧
    (s ≠ t → o.v (c+2*z) = 2*min s t ∧ o.v (c-2*z) = 2*min s t) ∧
    (s = t → 2*s ≤ o.v (c+2*z) ∧ 2*s ≤ o.v (c-2*z) ∧
      (o.v (c+2*z) = 2*s ∨ o.v (c-2*z) = 2*s)))
#print Primitive76.mixedOrders
#print axioms Primitive76.mixedOrders
#check (@Primitive76.mixedPrime : ∀ (g h : Row) (l : ℕ) (K : Table) (bit : ℤ)
    (_hl : l.Prime) (_pg : Guard g l) (_ph : Guard h l) (_mixed : Mixed g h l K)
    (_law : LawA K bit), bit = 0)
#print Primitive76.mixedPrime
#print axioms Primitive76.mixedPrime
#check (@Primitive76.vanish : Target)
#print Primitive76.vanish
#print axioms Primitive76.vanish
#check (@Primitive76.application : ∀ (g h : Row) (K : ℕ → Table) (b : ℕ → ℤ) (_H : Family g h K b), Output b)
#print Primitive76.application
#print axioms Primitive76.application
#check (@Primitive76.strongest : ∀ (g h : Row) (K : ℕ → Table) (b : ℕ → ℤ) (_H : Family g h K b), Output b ∧ Corrected K b)
#print Primitive76.strongest
#print axioms Primitive76.strongest
#check (@Primitive76.sampleApplication : Output sampleBit ∧ Corrected sampleTable sampleBit)
#print Primitive76.sampleApplication
#print axioms Primitive76.sampleApplication
set_option pp.universes false
set_option pp.explicit false
set_option pp.fullNames false
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let required : List Name := [`R09Primitive76Freeze, `R09Primitive76, `R09Primitive76Apply]
  let expected : List Name := [`R09Primitive76Freeze, `R09Primitive76, `R09Primitive76Apply]
  let headlines : List (Name × Name) := [(`R09Primitive76Freeze, `Primitive76.consumer),
    (`R09Primitive76Freeze, `Primitive76.legalRowProof),
    (`R09Primitive76Freeze, `Primitive76.excludedRow),
    (`R09Primitive76Freeze, `Primitive76.otherPrimitive),
    (`R09Primitive76Freeze, `Primitive76.sampleGood),
    (`R09Primitive76Freeze, `Primitive76.legal),
    (`R09Primitive76Freeze, `Primitive76.dyadic),
    (`R09Primitive76Freeze, `Primitive76.scaleBit),
    (`R09Primitive76Freeze, `Primitive76.near),
    (`R09Primitive76Freeze, `Primitive76.equalBoundary),
    (`R09Primitive76Freeze, `Primitive76.lessBoundary),
    (`R09Primitive76Freeze, `Primitive76.greaterBoundary),
    (`R09Primitive76Freeze, `Primitive76.totalBoundary),
    (`R09Primitive76Freeze, `Primitive76.boundary),
    (`R09Primitive76Freeze, `Primitive76.charDual),
    (`R09Primitive76Freeze, `Primitive76.reductionControl),
    (`R09Primitive76Freeze, `Primitive76.excludedSquare),
    (`R09Primitive76Freeze, `Primitive76.unitSquare),
    (`R09Primitive76Freeze, `Primitive76.totalModel),
    (`R09Primitive76Freeze, `Primitive76.mixedModel),
    (`R09Primitive76, `Primitive76.rowCoprime),
    (`R09Primitive76, `Primitive76.principalMinors),
    (`R09Primitive76, `Primitive76.spanIdentity),
    (`R09Primitive76, `Primitive76.minorsForceCyclic),
    (`R09Primitive76, `Primitive76.cyclicCokernel),
    (`R09Primitive76, `Primitive76.residuePivot),
    (`R09Primitive76, `Primitive76.localCyclic),
    (`R09Primitive76, `Primitive76.twoResidues),
    (`R09Primitive76, `Primitive76.exponentBelowTwo),
    (`R09Primitive76, `Primitive76.ramifiedZero),
    (`R09Primitive76, `Primitive76.orderSquare),
    (`R09Primitive76, `Primitive76.rootOrder),
    (`R09Primitive76, `Primitive76.unequalSum),
    (`R09Primitive76, `Primitive76.normUnit),
    (`R09Primitive76, `Primitive76.cancelTwo),
    (`R09Primitive76, `Primitive76.twoUnits),
    (`R09Primitive76, `Primitive76.detect),
    (`R09Primitive76, `Primitive76.goodPrime),
    (`R09Primitive76, `Primitive76.totalOrder),
    (`R09Primitive76, `Primitive76.totalPrime),
    (`R09Primitive76, `Primitive76.coefficientOrder),
    (`R09Primitive76, `Primitive76.equalSums),
    (`R09Primitive76, `Primitive76.unequalSums),
    (`R09Primitive76, `Primitive76.mixedOrders),
    (`R09Primitive76, `Primitive76.mixedPrime),
    (`R09Primitive76, `Primitive76.vanish),
    (`R09Primitive76Apply, `Primitive76.application),
    (`R09Primitive76Apply, `Primitive76.strongest),
    (`R09Primitive76Apply, `Primitive76.sampleApplication)]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  IO.println s!"ALLOWED_AXIOMS={allowed}"
  if expected.eraseDups.length != expected.length then throwError "DUPLICATE_MODULE"
  if required != expected then throwError "EXPECTED_MODULE_MISMATCH"
  if (headlines.map Prod.snd).eraseDups.length != headlines.length then
    throwError "DUPLICATE_HEADLINE"
  let some mathlibIdx := env.getModuleIdx? `Mathlib | throwError "MISSING_MATHLIB"
  IO.println s!"MATHLIB index={mathlibIdx.toNat}"
  let mut total : Nat := 0
  let mut seeds : Array Name := #[]
  let mut actual : Std.HashSet Name := {}
  let mut bad : Array Name := #[]
  for m in expected do
    let some idx := env.getModuleIdx? m | throwError s!"MISSING_MODULE {m}"
    let some md := env.header.moduleData[idx.toNat]? | throwError s!"UNRESOLVED_INDEX {m}"
    let owns := headlines.filter (fun p => p.1 == m)
    if owns.isEmpty || md.constants.isEmpty then throwError s!"EMPTY_OWNERSHIP {m}"
    for (_, n) in owns do
      let some info := env.find? n | throwError s!"MISSING_HEADLINE {n}"
      if env.getModuleIdxFor? n != some idx then throwError s!"WRONG_OWNER {n}"
      if !info.isTheorem then throwError s!"WRONG_KIND {n}"
      IO.println s!"HEADLINE {m} {n} AXIOMS={← collectAxioms n}"
    let mut modAx : Std.HashSet Name := {}
    for ci in md.constants do
      let n := ci.name
      let some own := env.getModuleIdxFor? n | throwError s!"UNRESOLVED_DECL_INDEX {n}"
      if own != idx then throwError s!"DECL_INDEX_MISMATCH {n}"
      let axs ← collectAxioms n
      IO.println s!"BASE {m} {n} AXIOMS={axs}"
      for ax in axs do
        modAx := modAx.insert ax
        if !allowed.contains ax then bad := bad.push ax
      seeds := seeds.push n
      total := total + 1
    IO.println s!"MODULE {m} index={idx.toNat} DECLS={md.constants.size} HEADLINES={owns.length} AXIOMS={modAx.toList}"
  for (m, n) in headlines do
    unless expected.contains m do throwError s!"UNEXPECTED_HEADLINE {n}"
  -- Walk types and bodies independently of the exported axiom cache.
  let mut seen : Std.HashSet Name := {}
  let mut stack := seeds
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError s!"UNRESOLVED_DEP {n}"
    let some owner := env.getModuleIdxFor? n | throwError s!"UNRESOLVED_DEP_INDEX {n}"
    if owner.toNat >= env.header.moduleData.size then throwError s!"BAD_INDEX {n}"
    if n == `PolynomialValues.statement || n == `sorryAx || n == `Lean.ofReduceBool ||
        n == `Lean.ofReduceNat then throwError s!"BANNED_DEP {n}"
    stack := stack ++ ci.type.getUsedConstants
    if let some body := ci.value? true then stack := stack ++ body.getUsedConstants
    match ci with
    | .inductInfo i => stack := stack ++ i.ctors.toArray
    | .axiomInfo _ =>
      actual := actual.insert n
      if !allowed.contains n then bad := bad.push n
    | _ => pure ()
  IO.println s!"RESOLVED_CORE=0/0 RESOLVED_NEW={expected.length}/{required.length} BASES={total} HEADLINES={headlines.length} CLOSURE={seen.size} ACTUAL_AXIOMS={actual.toList} BAD_AXIOMS={bad}"
  unless bad.isEmpty do throwError s!"UNEXPECTED_AXIOMS {bad}"


namespace Primitive76
theorem checkedApplication (g h : Row) (K : ℕ → Table) (b : ℕ → ℤ) (H : Family g h K b) :
    Output b ∧ Corrected K b :=
  strongest g h K b H
end Primitive76
