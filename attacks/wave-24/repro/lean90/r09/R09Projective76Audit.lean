import R09Projective76Freeze
import R09Projective76
import R09Projective76Apply

namespace R09
universe u v w z
theorem checked : Target.{u,v,w} ∧ Application.{u,v,w,z} := assembled
end R09

namespace R09
universe u v w z
variable {E : Type u} {K : Type v} {C : Type w} {I : Type z}
  [Field E] [CharZero E] [Field K] [CharZero K]
variable {m : Mark E K} {P : Base m}
example (proof : Target.{u,v,w}) : Application.{u,v,w,z} := R09.consumer proof
example : col ≠ 0 ∧ (∀ i, col i 0 = 0) ∧ col.det = 0 ∧ RankOne col := R09.legal
example (X : M) : Form X = 2 * X.det := R09.formLaw X
example : cross.det = -1 ∧ Form cross = -2 ∧ ¬RankOne cross ∧
    (0 : ℚ) * cross.det = 0 := R09.near
example : (0 : M).det = 0 ∧ Form 0 = 0 ∧ ¬RankOne 0 := R09.boundary
example : binary 0 0 1 1 0 = 0 ∧ binary 0 0 1 0 1 = 0 ∧
    binary 0 0 1 1 1 ≠ 0 := R09.axes
example : Same ((0,1) : ℕ × ℕ) (1,0) ∧ ¬Same ((0,1) : ℕ × ℕ) (0,2) := R09.transpose
example : (∀ p : ℕ, Even (padicValRat p (-1))) ∧
    ¬∃ x : ℚ, (-1 : ℚ) = x^2 := R09.minusOne
example :
    (∑ i : Fin 2, (![2,1] i : ℕ) * (![1,1] i : ℕ)) = 3 ∧
    Even ((![2,1] 0 : ℕ) * 1) ∧ Odd ((![2,1] 1 : ℕ) * 1) := R09.split21
example :
    (∑ i : Fin 2, (![2,2] i : ℕ) * (![1,1] i : ℕ)) = 4 ∧
    (∀ i : Fin 2, Even ((![2,2] i : ℕ) * 1)) ∧ ¬Even (1 : ℕ) := R09.evenDegree
example : FinalSpec demoPair demoValue := R09.finiteModel
example :
    (3 : ℚ) • demoValue true = ((-1 : ℚ) • ((-12 : ℚ) • demoValue true)) *
      ((1/2,1/2) : ℚ × ℚ)^2 ∧
    ¬ Same (demoPair false) (demoPair true) ∧
    (1 : ℚ) * (demoValue false).1 = (1 : ℚ) * (demoValue true).1 * 1^2 := R09.finiteTests
end R09

namespace R09
universe u v w z
variable {E : Type u} {K : Type v} {C : Type w}
  [Field E] [CharZero E] [Field K] [CharZero K]
  {m : Mark E K} {P Q : Base m}
example (X : M) (hn : X ≠ 0) (hd : X.det = 0) : RankOne X := R09.factor X hn hd
example (T : Tensor P) (x : K)
    (ht : Algebra.trace ℚ K (m.B P.c * x^2) = 0) : (T.L.symm x).det = 0 := R09.detZero T x ht
example (m : Mark E K) (b : ℚ) : Algebra.norm ℚ (b : E) = b^3 := R09.cube m b
example (m : Mark E K) (b : ℚ) (y : E) :
    m.B ((b : E) * y) = (b : K) * m.B y := R09.markScale m b y
example (m : Mark E K) {y : E} (hy : y ≠ 0) :
    Algebra.norm ℚ y ≠ 0 := R09.normNonzero m hy
example (P : Base m) (y : E) (hy : y ≠ 0) :
    let ε : ℚ := if 0 < Algebra.norm ℚ y then 1 else -1
    ∃ d : E, 0 < Algebra.norm ℚ d ∧ (P.c*y)^2 = d^2 ∧
      P.c*y = (ε : E)*d ∧ m.B (P.c*y) = (ε : K)*m.B d := R09.orient P y hy
example : Converse.{u,v} := R09.converse
example (a b c d x y : ℂ) :
    binary (a*c) (b*d) ((-a-b)*(-c-d)) x y = -(a*y-b*x)*(c*y-d*x) := R09.polynomial a b c d x y
example (m : Mark E K) (z : E) (hz : Algebra.trace ℚ E z = 0) :
    m.ι 2 z = -m.ι 0 z - m.ι 1 z := R09.plane m z hz
example (m : Mark E K) (p q : E)
    (hp : Algebra.trace ℚ E p = 0) (hq : Algebra.trace ℚ E q = 0) (x y : ℂ) :
    binary (m.ι 0 (p*q)) (m.ι 1 (p*q)) (m.ι 2 (p*q)) x y =
      -(m.ι 0 p*y-m.ι 1 p*x)*(m.ι 0 q*y-m.ι 1 q*x) := R09.evaluate m p q hp hq x y
example (m : Mark E K) {p r : E} (pn : p ≠ 0) (rn : r ≠ 0)
    (hp : Algebra.trace ℚ E p = 0) (hr : Algebra.trace ℚ E r = 0)
    (h : m.ι 0 p * m.ι 1 r - m.ι 1 p * m.ι 0 r = 0) :
    ∃ t : ℚ, t ≠ 0 ∧ r = (t : E)*p := R09.descend m pn rn hp hr h
example {p q r s : E} {b t : ℚ}
    (pn : p ≠ 0) (bn : b ≠ 0) (tn : t ≠ 0) (hr : r = (t : E)*p)
    (h : r*s = (b : E)^2*(p*q)) :
    ∃ w : ℚ, w ≠ 0 ∧ s = (w : E)*q := R09.complement pn bn tn hr h
example (m : Mark E K) {p q r s : E} {b : ℚ}
    (pn : p ≠ 0) (qn : q ≠ 0) (rn : r ≠ 0) (bn : b ≠ 0)
    (hp : Algebra.trace ℚ E p = 0) (hq : Algebra.trace ℚ E q = 0)
    (hr : Algebra.trace ℚ E r = 0) (hs : Algebra.trace ℚ E s = 0)
    (h : r*s = (b : E)^2*(p*q)) :
    ∃ t w : ℚ, t ≠ 0 ∧ w ≠ 0 ∧
      ((r = (t : E)*p ∧ s = (w : E)*q) ∨ (r = (t : E)*q ∧ s = (w : E)*p)) := R09.recover m pn qn rn bn hp hq hr hs h
example {n : ℕ} (e f : Fin n → ℕ) (h : ∑ i, e i * f i = 3) :
    ∃ i, Odd (e i) := R09.oddIndex e f h
example (t : ℚ) (hp : 0 < t)
    (h : ∀ ℓ : ℕ, ℓ.Prime → Even (padicValRat ℓ t)) :
    ∃ a : ℚ, a ≠ 0 ∧ t = a^2 := R09.rationalSquare t hp h
variable {A : Ordinary E C} {i j : C} {p r : E}
example (hp : Point A p i) (pn : p ≠ 0) {y : E} (hy : y ≠ 0) :
    Point A (p*y^2) i := R09.liftPoint hp pn hy
example (hp : Point A p i) (hr : Point A r j) (pn : p ≠ 0)
    {t : ℚ} (tn : t ≠ 0) (eq : r = (t : E)*p) (ℓ : ℕ) (h : ℓ.Prime)
    (k : Fin (A.primes ℓ h).n) :
    Even (((A.primes ℓ h).e k : ℤ) * padicValRat ℓ t) := R09.localEven hp hr pn tn eq ℓ h k
example (hp : Point A p i) (hr : Point A r j) (pn : p ≠ 0)
    {t : ℚ} (tn : t ≠ 0) (eq : r = (t : E)*p) (ℓ : ℕ) (h : ℓ.Prime) :
    Even (padicValRat ℓ t) := R09.allEven hp hr pn tn eq ℓ h
example (hp : Point A p i) (hr : Point A r j)
    {t : ℚ} (eq : r = (t : E)*p) :
    ∃ z : E, z ≠ 0 ∧ A.rep j = (t : E) * A.rep i * z^2 := R09.cancelTwist hp hr eq
example (hp : Point A p i) (hr : Point A r j) (pn : p ≠ 0)
    {t : ℚ} (tn : t ≠ 0) (eq : r = (t : E)*p) :
    i = j ∧ ∃ a : ℚ, a ≠ 0 ∧ r = (a : E)^2 * p := R09.line hp hr pn tn eq
example (m : Mark E K) {p q r s : E} {b : ℚ} {i j : C × C}
    (pn : p ≠ 0) (qn : q ≠ 0) (rn : r ≠ 0) (bn : b ≠ 0)
    (hp : Algebra.trace ℚ E p = 0) (hq : Algebra.trace ℚ E q = 0)
    (hr : Algebra.trace ℚ E r = 0) (hs : Algebra.trace ℚ E s = 0)
    (pi' : Point A p i.1) (qi : Point A q i.2) (rj : Point A r j.1) (sj : Point A s j.2)
    (h : r*s = (b : E)^2*(p*q)) : Same i j ∧ SquareLines p q r s := R09.compareLines (i := i) (j := j) m pn qn rn bn hp hq hr hs pi' qi rj sj h
example (P Q : Base m) (b : ℚ) (y : E) (h : Q.c = (b : E)*(P.c*y)) :
    0 < b ↔ 0 < Algebra.norm ℚ y := R09.signLaw P Q b y h
example (Q : Base m) (z : K) (b : ℚ) (bn : b ≠ 0)
    (eq : m.B Q.c = (b : K)*z) : Algebra.trace ℚ K z = 0 := R09.divideTrace Q z b bn eq
example : Separation.{u,v,w} := R09.separation
example (T : Tensor P) (A : Ordinary E C) (i j : C × C)
    (hi : Labels A P i) (hj : Labels A Q j) (x : K) (hx : x ≠ 0)
    (h : m.B Q.c = m.B P.c * x^2) : Same i j := R09.ordinary T A i j hi hj x hx h
example : Target.{u,v,w} := R09.projective
end R09

namespace R09
universe u v w z
example : Application.{u,v,w,z} := R09.applied
variable {E : Type u} {K : Type v} {C : Type w} {I : Type z}
  [Field E] [CharZero E] [Field K] [CharZero K] {m : Mark E K}
example (A : Ordinary E C) (F : I → Base m) (pairs : I → C × C)
    (T : ∀ i, Tensor (F i)) (pts : ∀ i, Labels A (F i) (pairs i))
    (uniq : ∀ i j, Same (pairs i) (pairs j) → i = j) :
    Pairwise (fun i j => Disjoint (orbit (m.B (F i).c)) (orbit (m.B (F j).c))) := R09.disjointOrbits A F pairs T pts uniq
example (A : Ordinary E C) (F : I → Base m) (pairs : I → C × C)
    (T : ∀ i, Tensor (F i)) (pts : ∀ i, Labels A (F i) (pairs i))
    (uniq : ∀ i j, Same (pairs i) (pairs j) → i = j) :
    Function.Injective (fun i => orbit (m.B (F i).c)) := R09.injectiveOrbits A F pairs T pts uniq
example : Target.{u,v,w} ∧ Application.{u,v,w,z} := R09.assembled
end R09

namespace R09
universe u v w z
example : Target.{u,v,w} ∧ Application.{u,v,w,z} := R09.checked
end R09

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let coreMods : List Name := []
  let newMods : List Name := [`R09Projective76Freeze, `R09Projective76, `R09Projective76Apply, `R09Projective76Audit]
  let expected := coreMods ++ newMods
  let required : List Name := [`R09Projective76Freeze, `R09Projective76, `R09Projective76Apply, `R09Projective76Audit]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let owners : List (Name × List Name) := [
    (`R09Projective76Freeze, [`R09.V, `R09.M, `R09.outer, `R09.RankOne, `R09.Form, `R09.Same, `R09.binary, `R09.Mark, `R09.Base, `R09.Param, `R09.Tensor, `R09.Realizes, `R09.Fibre, `R09.Ordinary, `R09.Point, `R09.Labels, `R09.SquareLines, `R09.Converse, `R09.Separation, `R09.Target, `R09.FinalSpec, `R09.Application, `R09.consumer, `R09.col, `R09.cross, `R09.legal, `R09.formLaw, `R09.near, `R09.boundary, `R09.axes, `R09.transpose, `R09.minusOne, `R09.split21, `R09.evenDegree, `R09.demoPair, `R09.demoValue, `R09.finiteModel, `R09.finiteTests]),
    (`R09Projective76, [`R09.factor, `R09.detZero, `R09.cube, `R09.markScale, `R09.normNonzero, `R09.orient, `R09.converse, `R09.polynomial, `R09.plane, `R09.evaluate, `R09.descend, `R09.complement, `R09.recover, `R09.oddIndex, `R09.rationalSquare, `R09.liftPoint, `R09.localEven, `R09.allEven, `R09.cancelTwist, `R09.line, `R09.compareLines, `R09.signLaw, `R09.divideTrace, `R09.separation, `R09.ordinary, `R09.projective]),
    (`R09Projective76Apply, [`R09.applied, `R09.orbit, `R09.disjointOrbits, `R09.injectiveOrbits, `R09.assembled]),
    (`R09Projective76Audit, [`R09.checked])]
  let requiredHeads : List Name := [`R09.V, `R09.M, `R09.outer, `R09.RankOne, `R09.Form, `R09.Same, `R09.binary, `R09.Mark, `R09.Base, `R09.Param, `R09.Tensor, `R09.Realizes, `R09.Fibre, `R09.Ordinary, `R09.Point, `R09.Labels, `R09.SquareLines, `R09.Converse, `R09.Separation, `R09.Target, `R09.FinalSpec, `R09.Application, `R09.consumer, `R09.col, `R09.cross, `R09.legal, `R09.formLaw, `R09.near, `R09.boundary, `R09.axes, `R09.transpose, `R09.minusOne, `R09.split21, `R09.evenDegree, `R09.demoPair, `R09.demoValue, `R09.finiteModel, `R09.finiteTests, `R09.factor, `R09.detZero, `R09.cube, `R09.markScale, `R09.normNonzero, `R09.orient, `R09.converse, `R09.polynomial, `R09.plane, `R09.evaluate, `R09.descend, `R09.complement, `R09.recover, `R09.oddIndex, `R09.rationalSquare, `R09.liftPoint, `R09.localEven, `R09.allEven, `R09.cancelTwist, `R09.line, `R09.compareLines, `R09.signLaw, `R09.divideTrace, `R09.separation, `R09.ordinary, `R09.projective, `R09.applied, `R09.orbit, `R09.disjointOrbits, `R09.injectiveOrbits, `R09.assembled, `R09.checked]
  let names := owners.flatMap Prod.snd
  unless expected.eraseDups == expected && expected == required && (owners.map Prod.fst) == required do
    throwError "MISSING_OR_DUPLICATE_MODULE"
  unless names.eraseDups == names && names == requiredHeads do
    throwError "MISSING_OR_DUPLICATE_HEADLINE"
  let mut seen : Std.HashSet Name := {}
  let mut count := 0
  let mut total := 0
  let mut newResolved := 0
  let mut coreResolved := 0
  let mut all : List Name := []
  let mut stack : List Name := []
  let mut localNames : Std.HashSet Name := {}
  for (mod, heads) in owners do
    let current := env.mainModule == mod
    let mut decls : Array Name := #[]
    if current then
      if mod != `R09Projective76Audit then throwError "UNEXPECTED_CURRENT"
      for (n,_) in env.constants.map₂.toList do
        decls := decls.push n
        localNames := localNames.insert n
      IO.println s!"CURRENT {mod}"
    else
      let some idx := env.getModuleIdx? mod | throwError s!"UNRESOLVED_MODULE {mod}"
      unless env.header.moduleNames[idx]? == some mod do throwError s!"BAD_MODULE_INDEX {mod}"
      let some data := env.header.moduleData[idx]? | throwError s!"NO_MODULE_DATA {mod}"
      decls := data.constNames
      for n in decls do
        unless env.getModuleIdxFor? n == some idx do throwError s!"WRONG_OWNER {n} {mod}"
      IO.println s!"RESOLVED {mod} index={idx}"
    if heads.isEmpty || decls.isEmpty then throwError s!"EMPTY_OWNERSHIP {mod}"
    for h in heads do
      unless decls.contains h do throwError s!"MISSING_HEADLINE {h} in {mod}"
      count := count + 1
    let mut actual : List Name := []
    for n in decls do
      let some ci := env.find? n | throwError s!"UNKNOWN_DECL {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || ci.type.hasSorry ||
          ci.type.hasMVar || ((ci.value? true).any fun v => v.hasSorry || v.hasMVar) then
        throwError s!"UNTRUSTED_DECL {n}"
      let axs ← Lean.collectAxioms n
      for a in axs do
        if !allowed.contains a then throwError s!"BAD_AXIOM {n} -> {a}"
        if !actual.contains a then actual := a :: actual
        if !all.contains a then all := a :: all
      IO.println s!"DECL {mod} {n} HEAD={heads.contains n} AXIOMS={axs}"
      total := total + 1
      stack := n :: stack
    if newMods.contains mod then newResolved := newResolved + 1
    if coreMods.contains mod then coreResolved := coreResolved + 1
    IO.println s!"MODULE {mod} DECLS={decls.size} HEADS={heads.length} ACTUAL={actual} BAD_AXIOMS=[]"
  unless count == requiredHeads.length && newResolved == newMods.length && coreResolved == coreMods.length do
    throwError "INCOMPLETE_COVERAGE"
  let mut bases : List Name := []
  let mut modules : Std.HashSet Name := {}
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError s!"UNRESOLVED_DEPENDENCY {n}"
    let mut origin := env.mainModule
    if !localNames.contains n then
      let some idx := env.getModuleIdxFor? n | throwError s!"NO_MODULE_INDEX {n}"
      let some m := env.header.moduleNames[idx]? | throwError s!"BAD_MODULE_INDEX {n}"
      origin := m
    modules := modules.insert origin
    if ci.isAxiom then
      if !allowed.contains n then throwError s!"BAD_AXIOM in closure {n}"
      bases := n :: bases
    if ci.isUnsafe || ci.isPartial || ci.type.hasSorry ||
        ((ci.value? true).any fun v => v.hasSorry) then throwError s!"UNTRUSTED_CLOSURE {n}"
    IO.println s!"DEPENDENCY {origin} {n}"
    for k in ci.getUsedConstantsAsSet do
      if !seen.contains k then stack := k :: stack
  for a in all do unless bases.contains a do throwError s!"BASE_MISSING {a}"
  for a in bases do unless all.contains a do throwError s!"BASE_UNEXPECTED {a}"
  IO.println s!"RESOLVED_CORE={coreResolved}/{coreMods.length} RESOLVED_NEW={newResolved}/{newMods.length} HEADS={count}/{requiredHeads.length} DECLS={total} TRANSITIVE={seen.size} MODULES_IN_CLOSURE={modules.size} ALLOWED_AXIOMS={allowed} BASES={bases} ACTUAL={all} BAD_AXIOMS=[]"

set_option pp.universes true
set_option pp.explicit true
set_option pp.proofs true
set_option pp.maxSteps 10000000
set_option pp.deepTerms true
#check R09.V
#print R09.V
#print axioms R09.V
#check R09.M
#print R09.M
#print axioms R09.M
#check R09.outer
#print R09.outer
#print axioms R09.outer
#check R09.RankOne
#print R09.RankOne
#print axioms R09.RankOne
#check R09.Form
#print R09.Form
#print axioms R09.Form
#check R09.Same
#print R09.Same
#print axioms R09.Same
#check R09.binary
#print R09.binary
#print axioms R09.binary
#check R09.Mark
#print R09.Mark
#print axioms R09.Mark
#check R09.Base
#print R09.Base
#print axioms R09.Base
#check R09.Param
#print R09.Param
#print axioms R09.Param
#check R09.Tensor
#print R09.Tensor
#print axioms R09.Tensor
#check R09.Realizes
#print R09.Realizes
#print axioms R09.Realizes
#check R09.Fibre
#print R09.Fibre
#print axioms R09.Fibre
#check R09.Ordinary
#print R09.Ordinary
#print axioms R09.Ordinary
#check R09.Point
#print R09.Point
#print axioms R09.Point
#check R09.Labels
#print R09.Labels
#print axioms R09.Labels
#check R09.SquareLines
#print R09.SquareLines
#print axioms R09.SquareLines
#check R09.Converse
#print R09.Converse
#print axioms R09.Converse
#check R09.Separation
#print R09.Separation
#print axioms R09.Separation
#check R09.Target
#print R09.Target
#print axioms R09.Target
#check R09.FinalSpec
#print R09.FinalSpec
#print axioms R09.FinalSpec
#check R09.Application
#print R09.Application
#print axioms R09.Application
#check R09.consumer
#print R09.consumer
#print axioms R09.consumer
#check R09.col
#print R09.col
#print axioms R09.col
#check R09.cross
#print R09.cross
#print axioms R09.cross
#check R09.legal
#print R09.legal
#print axioms R09.legal
#check R09.formLaw
#print R09.formLaw
#print axioms R09.formLaw
#check R09.near
#print R09.near
#print axioms R09.near
#check R09.boundary
#print R09.boundary
#print axioms R09.boundary
#check R09.axes
#print R09.axes
#print axioms R09.axes
#check R09.transpose
#print R09.transpose
#print axioms R09.transpose
#check R09.minusOne
#print R09.minusOne
#print axioms R09.minusOne
#check R09.split21
#print R09.split21
#print axioms R09.split21
#check R09.evenDegree
#print R09.evenDegree
#print axioms R09.evenDegree
#check R09.demoPair
#print R09.demoPair
#print axioms R09.demoPair
#check R09.demoValue
#print R09.demoValue
#print axioms R09.demoValue
#check R09.finiteModel
#print R09.finiteModel
#print axioms R09.finiteModel
#check R09.finiteTests
#print R09.finiteTests
#print axioms R09.finiteTests
#check R09.factor
#print R09.factor
#print axioms R09.factor
#check R09.detZero
#print R09.detZero
#print axioms R09.detZero
#check R09.cube
#print R09.cube
#print axioms R09.cube
#check R09.markScale
#print R09.markScale
#print axioms R09.markScale
#check R09.normNonzero
#print R09.normNonzero
#print axioms R09.normNonzero
#check R09.orient
#print R09.orient
#print axioms R09.orient
#check R09.converse
#print R09.converse
#print axioms R09.converse
#check R09.polynomial
#print R09.polynomial
#print axioms R09.polynomial
#check R09.plane
#print R09.plane
#print axioms R09.plane
#check R09.evaluate
#print R09.evaluate
#print axioms R09.evaluate
#check R09.descend
#print R09.descend
#print axioms R09.descend
#check R09.complement
#print R09.complement
#print axioms R09.complement
#check R09.recover
#print R09.recover
#print axioms R09.recover
#check R09.oddIndex
#print R09.oddIndex
#print axioms R09.oddIndex
#check R09.rationalSquare
#print R09.rationalSquare
#print axioms R09.rationalSquare
#check R09.liftPoint
#print R09.liftPoint
#print axioms R09.liftPoint
#check R09.localEven
#print R09.localEven
#print axioms R09.localEven
#check R09.allEven
#print R09.allEven
#print axioms R09.allEven
#check R09.cancelTwist
#print R09.cancelTwist
#print axioms R09.cancelTwist
#check R09.line
#print R09.line
#print axioms R09.line
#check R09.compareLines
#print R09.compareLines
#print axioms R09.compareLines
#check R09.signLaw
#print R09.signLaw
#print axioms R09.signLaw
#check R09.divideTrace
#print R09.divideTrace
#print axioms R09.divideTrace
#check R09.separation
#print R09.separation
#print axioms R09.separation
#check R09.ordinary
#print R09.ordinary
#print axioms R09.ordinary
#check R09.projective
#print R09.projective
#print axioms R09.projective
#check R09.applied
#print R09.applied
#print axioms R09.applied
#check R09.orbit
#print R09.orbit
#print axioms R09.orbit
#check R09.disjointOrbits
#print R09.disjointOrbits
#print axioms R09.disjointOrbits
#check R09.injectiveOrbits
#print R09.injectiveOrbits
#print axioms R09.injectiveOrbits
#check R09.assembled
#print R09.assembled
#print axioms R09.assembled
#check R09.checked
#print R09.checked
#print axioms R09.checked
