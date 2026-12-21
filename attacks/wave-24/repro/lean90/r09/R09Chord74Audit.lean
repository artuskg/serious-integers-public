import R09Chord74Freeze
import R09Chord74
import R09Chord74Apply

namespace R09Chord74
section
set_option pp.universes true
set_option pp.proofs true
set_option pp.explicit true
set_option pp.piBinderTypes true
set_option pp.funBinderTypes true
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

#check (R09Chord74.Smooth : ∀ (_A _B : ℤ), Prop)
#print R09Chord74.Smooth
#print axioms R09Chord74.Smooth

#check (R09Chord74.On : ∀ (_A _B : ℤ) (_x _u : ℚ), Prop)
#print R09Chord74.On
#print axioms R09Chord74.On

#check (R09Chord74.chord : ∀ (_x _u _y _v : ℚ), ℚ)
#print R09Chord74.chord
#print axioms R09Chord74.chord

#check (R09Chord74.Z : ∀ (_r : ℚ), ℤ)
#print R09Chord74.Z
#print axioms R09Chord74.Z

#check (R09Chord74.joint : ∀ (_x _u _y _v : ℚ), ℤ)
#print R09Chord74.joint
#print axioms R09Chord74.joint

#check (R09Chord74.det : ∀ (_a _b _c _d : ℤ), ℤ)
#print R09Chord74.det
#print axioms R09Chord74.det

#check (R09Chord74.sumCoeff : ∀ (_A _B _X _D _Y _E : ℤ), ℤ)
#print R09Chord74.sumCoeff
#print axioms R09Chord74.sumCoeff

#check (R09Chord74.prodCoeff : ∀ (_A _B _X _D _Y _E : ℤ), ℤ)
#print R09Chord74.prodCoeff
#print axioms R09Chord74.prodCoeff

#check (R09Chord74.Vieta : Prop)
#print R09Chord74.Vieta
#print axioms R09Chord74.Vieta

#check (R09Chord74.Chords : Prop)
#print R09Chord74.Chords
#print axioms R09Chord74.Chords

#check (R09Chord74.Sign : ∀ (_e : ℤ), Prop)
#print R09Chord74.Sign
#print axioms R09Chord74.Sign

#check (R09Chord74.Lift : ∀ (_A _B _k _ε _σ _h _l : ℤ) (_x _u : ℚ), Prop)
#print R09Chord74.Lift
#print axioms R09Chord74.Lift

#check (R09Chord74.Inputs : ∀ (_A _B _k _ε _σ _ρ _i _Δ _h _l _g _n : ℤ) (_x _u _y _v : ℚ), Prop)
#print R09Chord74.Inputs
#print axioms R09Chord74.Inputs

#check (R09Chord74.Extracted : ∀ (_k _ε _σ _ρ _h _l _g _n : ℤ) (_x _y : ℚ), Prop)
#print R09Chord74.Extracted
#print axioms R09Chord74.Extracted

#check (R09Chord74.Reduction : Prop)
#print R09Chord74.Reduction
#print axioms R09Chord74.Reduction

#check (R09Chord74.Quotient : ∀ (_l _n _Δ : ℤ), Prop)
#print R09Chord74.Quotient
#print axioms R09Chord74.Quotient

#check (R09Chord74.Primitive : Prop)
#print R09Chord74.Primitive
#print axioms R09Chord74.Primitive

#check (R09Chord74.Rescaled : ∀ (_A _B _c : ℤ) (_x _u _y _v : ℚ), Prop)
#print R09Chord74.Rescaled
#print axioms R09Chord74.Rescaled

#check (R09Chord74.Scaling : Prop)
#print R09Chord74.Scaling
#print axioms R09Chord74.Scaling

#check (R09Chord74.Target : Prop)
#print R09Chord74.Target
#print axioms R09Chord74.Target

#check (R09Chord74.Application : Prop)
#print R09Chord74.Application
#print axioms R09Chord74.Application

#check (R09Chord74.consume : Target → Application)
#print R09Chord74.consume
#print axioms R09Chord74.consume

#check (R09Chord74.legal : Smooth (-16) 1 ∧ On (-16) 1 11 34 ∧ On (-16) 1 15 56 ∧ (11:ℚ) ≠ 15 ∧
    chord 11 34 15 56 = 17/4 ∧ chord 11 34 15 (-56) = 1921/4 ∧
    Z (chord 11 34 15 56) = 4 ∧ Z (chord 11 34 15 (-56)) = 4 ∧
    joint 11 34 15 56 = 16 ∧ joint 11 34 15 56 = det 11 1 15 1 ^ 2)
#print R09Chord74.legal
#print axioms R09Chord74.legal

#check (R09Chord74.near : Z (chord 11 34 15 56) ∣ det 11 1 15 1 ∧
    Z (chord 11 34 15 (-56)) ∣ det 11 1 15 1 ∧
    ¬ joint 11 34 15 56 ∣ det 11 1 15 1)
#print R09Chord74.near
#print axioms R09Chord74.near

#check (R09Chord74.equalExcluded : On (-16) 1 11 34 ∧ On (-16) 1 11 (-34) ∧
    (11:ℚ) = (22:ℚ)/2 ∧ det 11 1 22 2 = 0 ∧
    ¬ ((11:ℚ) ≠ (22:ℚ)/2) ∧
    (0:ℚ) * (chord 11 34 11 (-34) + chord 11 34 11 34) ≠ sumCoeff (-16) 1 11 1 11 1)
#print R09Chord74.equalExcluded
#print axioms R09Chord74.equalExcluded

#check (R09Chord74.unreduced : (11:ℚ) = (22:ℚ)/2 ∧ (15:ℚ) = (-45:ℚ)/(-3) ∧
    (2:ℤ) ≠ 0 ∧ (-3:ℤ) ≠ 0 ∧ (2:ℤ) ∣ 22 ∧ (3:ℤ) ∣ (-45) ∧
    det 22 2 (-45) (-3) = 24 ∧ joint 11 34 15 56 ∣ det 22 2 (-45) (-3) ^ 2 ∧
    ¬ joint 11 34 15 56 ∣ det 22 2 (-45) (-3))
#print R09Chord74.unreduced
#print axioms R09Chord74.unreduced

#check (R09Chord74.repeated : Smooth (-15) 0 ∧ On (-15) 0 0 0 ∧ On (-15) 0 4 2 ∧ (0:ℚ) ≠ 4 ∧
    chord 0 0 4 2 = -15/4 ∧ chord 0 0 4 (-2) = -15/4 ∧
    joint 0 0 4 2 = 16 ∧ joint 0 0 4 2 = det 0 1 4 1 ^ 2)
#print R09Chord74.repeated
#print axioms R09Chord74.repeated

#check (R09Chord74.doubleRoot : (4:ℚ)*(1/2 + 1/2) = 4 ∧ (4:ℚ)*(1/2 * (1/2)) = 1 ∧
    Z (1/2)*Z (1/2) = 4 ∧ ¬ Z (1/2)*Z (1/2) ∣ 2)
#print R09Chord74.doubleRoot
#print axioms R09Chord74.doubleRoot

#check (R09Chord74.negativeTwist : Inputs (-16) 1 (-2) 1 1 1 8 1 (-11) 2 (-15) 2 11 34 15 56 ∧
    Extracted (-2) 1 1 1 (-11) 2 (-15) 2 11 15 ∧
    (-2:ℤ) ∣ 8*1 ∧ ¬ (-2:ℤ) ∣ 1 ∧
    joint 11 34 15 56 = ((8:ℤ)*1/(-2))^2 ∧
    Rescaled (-16) 1 2 11 34 15 56 ∧ joint 44 272 60 448 = 1 ∧ On (2^4*(-16)) (2^6*1) 44 272 ∧
    On (2^4*(-16)) (2^6*1) 60 448)
#print R09Chord74.negativeTwist
#print axioms R09Chord74.negativeTwist

#check (R09Chord74.primitiveControl : Quotient 2 8 32 ∧ Inputs (-16) 1 (-2) 1 1 1 1 32 (-11) 2 (-60) 8 11 34 15 56 ∧
    (-2:ℤ) ∣ 32 ∧ joint 11 34 15 56 ∣ ((1:ℤ)*32/(-2))^2)
#print R09Chord74.primitiveControl
#print axioms R09Chord74.primitiveControl

#check (R09Chord74.reverseOrientation : Inputs (-16) 1 (-2) (-1) (-1) (-1) 8 (-1) (-11) 2 (-15) 2 11 34 15 (-56) ∧
    joint 11 34 15 (-56) = ((8:ℤ)*(-1)/(-2))^2)
#print R09Chord74.reverseOrientation
#print axioms R09Chord74.reverseOrientation

#check (R09Chord74.squarefreeGuard : (-1:ℤ)*1*4*(-1) = 2^2 ∧ ¬ (4:ℤ) ∣ 2 ∧ ¬ (4:ℤ) ∣ (-1))
#print R09Chord74.squarefreeGuard
#print axioms R09Chord74.squarefreeGuard

#check (R09Chord74.primitiveProduct : ∀ (n d m e : ℤ) (_hn : IsCoprime n d) (_hm : IsCoprime m e), ∃ a b c : ℤ, a*(d*e) + b*(n*e+m*d) + c*(n*m) = 1)
#print R09Chord74.primitiveProduct
#print axioms R09Chord74.primitiveProduct

#check (R09Chord74.reducedPair : ∀ (r : ℚ), IsCoprime r.num (Z r))
#print R09Chord74.reducedPair
#print axioms R09Chord74.reducedPair

#check (R09Chord74.vietaBound : Vieta)
#print R09Chord74.vietaBound
#print axioms R09Chord74.vietaBound

#check (R09Chord74.removeContent : ∀ (C W S T : ℤ) (r s : ℚ) (_hc : C ≠ 0) (_hw : W ≠ 0)
    (_hs : ((C*W:ℤ):ℚ)*(r+s) = ((C*S:ℤ):ℚ))
    (_ht : ((C*W:ℤ):ℚ)*(r*s) = ((C*T:ℤ):ℚ)), Z r * Z s ∣ W)
#print R09Chord74.removeContent
#print axioms R09Chord74.removeContent

#check (R09Chord74.affine : ∀ (A B : ℤ) (x u y v : ℚ) (_hx : On A B x u) (_hy : On A B y v)
    (_h : x ≠ y), (x-y)^2 * (chord x u y v + chord x u y (-v)) =
      2*(x+y)*(x*y+A) + 4*B ∧
    (x-y)^2 * (chord x u y v * chord x u y (-v)) =
      (x*y-A)^2 - 4*B*(x+y))
#print R09Chord74.affine
#print axioms R09Chord74.affine

#check (R09Chord74.cross : ∀ (x y : ℚ) (X D Y E : ℤ) (_d : D ≠ 0) (_e : E ≠ 0)
    (_hx : x = (X:ℚ)/D) (_hy : y = (Y:ℚ)/E), (det X D Y E : ℚ) = (x-y)*(D:ℚ)*E)
#print R09Chord74.cross
#print axioms R09Chord74.cross

#check (R09Chord74.chordBound : Chords)
#print R09Chord74.chordBound
#print axioms R09Chord74.chordBound

#check (R09Chord74.extract : ∀ (A B k ε σ h l : ℤ) (x u : ℚ) (_hk : k ≠ 0) (_sf : Squarefree k)
    (_he : Sign ε) (_hx : Lift A B k ε σ h l x u), ∃ m : ℤ, 0 < m ∧ l = -ε*σ*k*m^2 ∧ x = ((-ε*σ*h:ℤ):ℚ)/(m:ℚ)^2)
#print R09Chord74.extract
#print axioms R09Chord74.extract

#check (R09Chord74.signedBound : Reduction)
#print R09Chord74.signedBound
#print axioms R09Chord74.signedBound

#check (R09Chord74.quotientBound : Primitive)
#print R09Chord74.quotientBound
#print axioms R09Chord74.quotientBound

#check (R09Chord74.denScale : ∀ (c : ℤ) (r : ℚ), ((c:ℚ)^2*r).den * Nat.gcd r.den (c^2).natAbs = r.den)
#print R09Chord74.denScale
#print axioms R09Chord74.denScale

#check (R09Chord74.scaleChord : ∀ (x u y v c : ℚ) (_hc : c ≠ 0) (_h : x ≠ y), chord (c^2*x) (c^3*u) (c^2*y) (c^3*v) = c^2*chord x u y v)
#print R09Chord74.scaleChord
#print axioms R09Chord74.scaleChord

#check (R09Chord74.scalePoint : ∀ (A B c : ℤ) (x u : ℚ) (_h : On A B x u), On (c^4*A) (c^6*B) ((c:ℚ)^2*x) ((c:ℚ)^3*u))
#print R09Chord74.scalePoint
#print axioms R09Chord74.scalePoint

#check (R09Chord74.scaleBound : Scaling)
#print R09Chord74.scaleBound
#print axioms R09Chord74.scaleBound

#check (R09Chord74.proposition23 : Target)
#print R09Chord74.proposition23
#print axioms R09Chord74.proposition23

#check (R09Chord74.applyProposition23 : Application)
#print R09Chord74.applyProposition23
#print axioms R09Chord74.applyProposition23

#check (consume proposition23 : Application)
#check (applyProposition23 : ∀ (A B k ε σ ρ i Δ h l g n : ℤ) (x u y v : ℚ),
  Inputs A B k ε σ ρ i Δ h l g n x u y v →
  Extracted k ε σ ρ h l g n x y ∧ x ≠ y ∧ k ∣ i*Δ ∧
  (Quotient l n Δ → k ∣ Δ) ∧ joint x u y v ∣ (i*Δ/k)^2 ∧
  ∀ c : ℤ, 0 < c → Rescaled A B c x u y v ∧
    joint ((c:ℚ)^2*x) ((c:ℚ)^3*u) ((c:ℚ)^2*y) ((c:ℚ)^3*v) ∣ (i*Δ/k)^2)
end
end R09Chord74

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let inherited : List Name := []
  let required : List Name := [`R09Chord74Freeze, `R09Chord74, `R09Chord74Apply]
  let expected : List Name := [`R09Chord74Freeze, `R09Chord74, `R09Chord74Apply]
  let claims : List (Name × Name) := [
    (`R09Chord74Freeze, `R09Chord74.Smooth),
    (`R09Chord74Freeze, `R09Chord74.On),
    (`R09Chord74Freeze, `R09Chord74.chord),
    (`R09Chord74Freeze, `R09Chord74.Z),
    (`R09Chord74Freeze, `R09Chord74.joint),
    (`R09Chord74Freeze, `R09Chord74.det),
    (`R09Chord74Freeze, `R09Chord74.sumCoeff),
    (`R09Chord74Freeze, `R09Chord74.prodCoeff),
    (`R09Chord74Freeze, `R09Chord74.Vieta),
    (`R09Chord74Freeze, `R09Chord74.Chords),
    (`R09Chord74Freeze, `R09Chord74.Sign),
    (`R09Chord74Freeze, `R09Chord74.Lift),
    (`R09Chord74Freeze, `R09Chord74.Inputs),
    (`R09Chord74Freeze, `R09Chord74.Extracted),
    (`R09Chord74Freeze, `R09Chord74.Reduction),
    (`R09Chord74Freeze, `R09Chord74.Quotient),
    (`R09Chord74Freeze, `R09Chord74.Primitive),
    (`R09Chord74Freeze, `R09Chord74.Rescaled),
    (`R09Chord74Freeze, `R09Chord74.Scaling),
    (`R09Chord74Freeze, `R09Chord74.Target),
    (`R09Chord74Freeze, `R09Chord74.Application),
    (`R09Chord74Freeze, `R09Chord74.consume),
    (`R09Chord74Freeze, `R09Chord74.legal),
    (`R09Chord74Freeze, `R09Chord74.near),
    (`R09Chord74Freeze, `R09Chord74.equalExcluded),
    (`R09Chord74Freeze, `R09Chord74.unreduced),
    (`R09Chord74Freeze, `R09Chord74.repeated),
    (`R09Chord74Freeze, `R09Chord74.doubleRoot),
    (`R09Chord74Freeze, `R09Chord74.negativeTwist),
    (`R09Chord74Freeze, `R09Chord74.primitiveControl),
    (`R09Chord74Freeze, `R09Chord74.reverseOrientation),
    (`R09Chord74Freeze, `R09Chord74.squarefreeGuard),
    (`R09Chord74, `R09Chord74.primitiveProduct),
    (`R09Chord74, `R09Chord74.reducedPair),
    (`R09Chord74, `R09Chord74.vietaBound),
    (`R09Chord74, `R09Chord74.removeContent),
    (`R09Chord74, `R09Chord74.affine),
    (`R09Chord74, `R09Chord74.cross),
    (`R09Chord74, `R09Chord74.chordBound),
    (`R09Chord74, `R09Chord74.extract),
    (`R09Chord74, `R09Chord74.signedBound),
    (`R09Chord74, `R09Chord74.quotientBound),
    (`R09Chord74, `R09Chord74.denScale),
    (`R09Chord74, `R09Chord74.scaleChord),
    (`R09Chord74, `R09Chord74.scalePoint),
    (`R09Chord74, `R09Chord74.scaleBound),
    (`R09Chord74, `R09Chord74.proposition23),
    (`R09Chord74Apply, `R09Chord74.applyProposition23)]
  let names := claims.map Prod.snd
  let owners := inherited ++ expected
  if owners.eraseDups.length != owners.length then throwError "DUPLICATE_MODULE"
  unless owners == required do throwError "OMITTED_OR_WRONG_MODULE"
  if names.eraseDups.length != names.length then throwError "DUPLICATE_HEADLINE"
  unless names.length == 48 do throwError "OMITTED_HEADLINE"
  unless (env.getModuleIdx? `Mathlib).isSome do throwError "MISSING_MATHLIB"
  IO.println s!"ALLOWED_AXIOMS={allowed} BASE=Mathlib"
  let mut indices : List ModuleIdx := []
  let mut allNames : Std.HashSet Name := {}
  let mut bad : List (Name × Name) := []
  let mut observed : List Name := []
  for m in owners do
    unless env.header.imports.any (fun i => i.module == m) do throwError s!"MISSING_DIRECT_IMPORT {m}"
    let some idx := env.getModuleIdx? m | throwError s!"UNRESOLVED_MODULE {m}"
    if indices.contains idx then throwError s!"DUPLICATE_INDEX {m}"
    indices := idx :: indices
    unless env.header.moduleNames[idx]? == some m do throwError s!"UNRESOLVED_INDEX {m}"
    let some md := env.header.moduleData[idx]? | throwError s!"MISSING_DATA {m}"
    let roots := (claims.filter (fun p => p.1 == m)).map Prod.snd
    if roots.isEmpty || md.constNames.isEmpty then throwError s!"EMPTY_OWNERSHIP {m}"
    for root in roots do
      unless md.constNames.contains root && env.getModuleIdxFor? root == some idx do
        throwError s!"MISSING_OR_WRONG_OWNER {m} {root}"
    for n in md.constNames do
      if allNames.contains n then throwError s!"DUPLICATE_DECL {n}"
      allNames := allNames.insert n
      unless env.getModuleIdxFor? n == some idx do throwError s!"BAD_OWNER {n}"
      let some ci := env.find? n | throwError s!"MISSING_DECL {n}"
      if ci.isUnsafe || ci.isPartial then throwError s!"NONKERNEL_DECL {n}"
      if ci matches .axiomInfo _ then throwError s!"NEW_AXIOM {n}"
      let axs ← Lean.collectAxioms n
      IO.println s!"DECL {m} {n} AXIOMS {axs}"
      for a in axs do
        if !observed.contains a then observed := a :: observed
        if !allowed.contains a then bad := (n,a) :: bad
    IO.println s!"MODULE {m} INDEX {idx} DECLS {md.constNames.size} HEADLINES {roots.length}"
  for (m,n) in claims do
    unless owners.contains m && allNames.contains n do throwError s!"UNCOVERED {m} {n}"
  for (n,_) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if indices.contains idx && !allNames.contains n then throwError s!"MISSED_DECL {n}"
    else if Name.isPrefixOf `R09Chord74 n then
      throwError s!"UNRESOLVED_OWNED_NAME {n}"
  if !bad.isEmpty then throwError s!"BAD_AXIOMS {bad}"
  -- Walk the kernel types and bodies independently of the cached dependency extension.
  let mut todo := allNames.toList
  let mut seen : Std.HashSet Name := {}
  let mut bases : Std.HashSet Name := {}
  let mut leaves : List Name := []
  let mut edges := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError s!"MISSING_DEP {n}"
    let some idx := env.getModuleIdxFor? n | throwError s!"UNRESOLVED_DEP {n}"
    let some owner := env.header.moduleNames[idx]? | throwError s!"UNRESOLVED_BASE {n}"
    unless env.getModuleIdx? owner == some idx do throwError s!"BAD_DEP_INDEX {n}"
    if !indices.contains idx then bases := bases.insert owner
    if ci.isUnsafe || ci.isPartial then throwError s!"NONKERNEL_DEP {n}"
    if ci matches .axiomInfo _ then
      unless allowed.contains n do throwError s!"BAD_AXIOM_LEAF {n}"
      leaves := n :: leaves
    let deps := ci.getUsedConstantsAsSet.toList
    IO.println s!"NODE {owner} {n} DEPS {deps}"
    edges := edges + deps.length
    todo := deps ++ todo
  for n in observed do
    unless leaves.contains n do throwError s!"CLOSURE_MISSING_AXIOM {n}"
  for n in leaves do
    unless observed.contains n do throwError s!"UNREPORTED_AXIOM {n}"
  for b in bases.toList do IO.println s!"BASE {b}"
  IO.println s!"CLOSURE NODES={seen.size} EDGES={edges} BASE_MODULES={bases.size} AXIOM_LEAVES={leaves}"
  IO.println s!"RESOLVED_CORE={inherited.length}/{inherited.length} RESOLVED_NEW={indices.length}/{expected.length} HEADLINES={names.length} DECLS={allNames.size} ACTUAL_AXIOMS={observed} BAD_AXIOMS=0"
