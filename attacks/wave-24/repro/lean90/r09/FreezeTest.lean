import R09Cap74Freeze
set_option pp.universes true
set_option pp.proofs true
#check R09.mu
#print R09.mu
#print axioms R09.mu
#check R09.rate
#print R09.rate
#print axioms R09.rate
#check R09.win
#print R09.win
#print axioms R09.win
#check R09.v
#print R09.v
#print axioms R09.v
#check R09.beta
#print R09.beta
#print axioms R09.beta
#check R09.entropy
#print R09.entropy
#print axioms R09.entropy
#check R09.K
#print R09.K
#print axioms R09.K
#check R09.K0
#print R09.K0
#print axioms R09.K0
#check R09.S
#print R09.S
#print axioms R09.S
#check R09.save
#print R09.save
#print axioms R09.save
#check R09.base
#print R09.base
#print axioms R09.base
#check R09.box
#print R09.box
#print axioms R09.box
#check R09.legal
#print R09.legal
#print axioms R09.legal
#check R09.count
#print R09.count
#print axioms R09.count
#check R09.cost
#print R09.cost
#print axioms R09.cost
#check R09.full
#print R09.full
#print axioms R09.full
#check R09.budget
#print R09.budget
#print axioms R09.budget
#check R09.X
#print R09.X
#print axioms R09.X
#check R09.peak
#print R09.peak
#print axioms R09.peak
#check R09.planar
#print R09.planar
#print axioms R09.planar
#check R09.fits
#print R09.fits
#print axioms R09.fits
#check R09.Target
#print R09.Target
#print axioms R09.Target
#check R09.Result
#print R09.Result
#print axioms R09.Result
#check R09.crossing
#print R09.crossing
#print axioms R09.crossing
#check R09.Obstruction
#print R09.Obstruction
#print axioms R09.Obstruction
#check R09.zero_entropy
#print R09.zero_entropy
#print axioms R09.zero_entropy
#check R09.coarseK
#print R09.coarseK
#print axioms R09.coarseK
#check R09.simultaneous
#print R09.simultaneous
#print axioms R09.simultaneous
#check R09.legal_saturated
#print R09.legal_saturated
#print axioms R09.legal_saturated
#check R09.excluded
#print R09.excluded
#print axioms R09.excluded
#check R09.seam
#print R09.seam
#print axioms R09.seam
#check R09.terminal
#print R09.terminal
#print axioms R09.terminal
#check R09.twist
#print R09.twist
#print axioms R09.twist
#check R09.full_eq
#print R09.full_eq
#print axioms R09.full_eq
#check R09.slopes
#print R09.slopes
#print axioms R09.slopes
#check R09.consumer
#print R09.consumer
#print axioms R09.consumer
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `R09Cap74Freeze | throwError "missing freeze"
  let expected := [`R09.zero_entropy, `R09.coarseK, `R09.simultaneous, `R09.legal_saturated, `R09.excluded, `R09.seam, `R09.terminal, `R09.twist, `R09.full_eq, `R09.slopes, `R09.consumer]
  for n in expected do
    unless env.getModuleIdxFor? n == some idx do throwError "wrong owner {n}"
    let some (.thmInfo _) := env.find? n | throwError "not proved {n}"
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "bad {n}: {ax}"
    IO.println s!"PROVED {n} {axs}"
  IO.println "FREEZE CHECK OK"
