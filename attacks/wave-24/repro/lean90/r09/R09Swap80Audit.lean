import R09Swap80Apply

/-! Private audit. Print all named interface definitions and proof terms. Generated
declarations, constructors and projections also enter the separate module-wide audit. -/
namespace R09Swap80
theorem audited : Target := construction
theorem checkedConsumer : Consumer := applied

theorem modelApplication :
    PairResult Controls.inhabited Controls.A Controls.B ∧ Result (Controls.model 0) := by
  obtain ⟨pairs,conclusion⟩ := checkedConsumer W F Controls.C (Controls.model 0)
    Controls.idP Controls.inhabited
  obtain ⟨_,ha,hb,hab,_⟩ := Controls.legalFamily
  exact ⟨pairs _ _ ha hb hab,conclusion⟩
end R09Swap80

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check (R09Swap80.adapter R09Swap80.construction : R09Swap80.Consumer)
#check R09Swap80.F
#print R09Swap80.F
#print axioms R09Swap80.F
#check R09Swap80.W
#print R09Swap80.W
#print axioms R09Swap80.W
#check R09Swap80.P
#print R09Swap80.P
#print axioms R09Swap80.P
#check R09Swap80.Co
#print R09Swap80.Co
#print axioms R09Swap80.Co
#check R09Swap80.coord
#print R09Swap80.coord
#print axioms R09Swap80.coord
#check R09Swap80.edge
#print R09Swap80.edge
#print axioms R09Swap80.edge
#check R09Swap80.dot
#print R09Swap80.dot
#print axioms R09Swap80.dot
#check R09Swap80.act
#print R09Swap80.act
#print axioms R09Swap80.act
#check R09Swap80.lin
#print R09Swap80.lin
#print axioms R09Swap80.lin
#check R09Swap80.ind
#print R09Swap80.ind
#print axioms R09Swap80.ind
#check R09Swap80.plane
#print R09Swap80.plane
#print axioms R09Swap80.plane
#check R09Swap80.affine
#print R09Swap80.affine
#print axioms R09Swap80.affine
#check R09Swap80.swapBit
#print R09Swap80.swapBit
#print axioms R09Swap80.swapBit
#check R09Swap80.form
#print R09Swap80.form
#print axioms R09Swap80.form
#check R09Swap80.Edges
#print R09Swap80.Edges
#print axioms R09Swap80.Edges
#check R09Swap80.One
#print R09Swap80.One
#print axioms R09Swap80.One
#check R09Swap80.move
#print R09Swap80.move
#print axioms R09Swap80.move
#check R09Swap80.back
#print R09Swap80.back
#print axioms R09Swap80.back
#check R09Swap80.Coc
#print R09Swap80.Coc
#print axioms R09Swap80.Coc
#check R09Swap80.delta
#print R09Swap80.delta
#print axioms R09Swap80.delta
#check R09Swap80.On
#print R09Swap80.On
#print axioms R09Swap80.On
#check R09Swap80.Fixed
#print R09Swap80.Fixed
#print axioms R09Swap80.Fixed
#check R09Swap80.ModEdge
#print R09Swap80.ModEdge
#print axioms R09Swap80.ModEdge
#check R09Swap80.Aligned
#print R09Swap80.Aligned
#print axioms R09Swap80.Aligned
#check R09Swap80.ActionLaw
#print R09Swap80.ActionLaw
#print axioms R09Swap80.ActionLaw
#check R09Swap80.ChangeLaw
#print R09Swap80.ChangeLaw
#print axioms R09Swap80.ChangeLaw
#check R09Swap80.RawLaw
#print R09Swap80.RawLaw
#print axioms R09Swap80.RawLaw
#check R09Swap80.BitLaw
#print R09Swap80.BitLaw
#print axioms R09Swap80.BitLaw
#check R09Swap80.LocalLaw
#print R09Swap80.LocalLaw
#print axioms R09Swap80.LocalLaw
#check R09Swap80.SwapLaw
#print R09Swap80.SwapLaw
#print axioms R09Swap80.SwapLaw
#check R09Swap80.Geometry
#print R09Swap80.Geometry
#print axioms R09Swap80.Geometry
#check R09Swap80.Calculus
#print R09Swap80.Calculus
#print axioms R09Swap80.Calculus
#check R09Swap80.Marks
#print R09Swap80.Marks
#print axioms R09Swap80.Marks
#check R09Swap80.sign
#print R09Swap80.sign
#print axioms R09Swap80.sign
#check R09Swap80.Bridge
#print R09Swap80.Bridge
#print axioms R09Swap80.Bridge
#check R09Swap80.PairResult
#print R09Swap80.PairResult
#print axioms R09Swap80.PairResult
#check R09Swap80.Result
#print R09Swap80.Result
#print axioms R09Swap80.Result
#check R09Swap80.Consumer
#print R09Swap80.Consumer
#print axioms R09Swap80.Consumer
#check R09Swap80.Target
#print R09Swap80.Target
#print axioms R09Swap80.Target
#check R09Swap80.adapter
#print R09Swap80.adapter
#print axioms R09Swap80.adapter
#check R09Swap80.Controls.A
#print R09Swap80.Controls.A
#print axioms R09Swap80.Controls.A
#check R09Swap80.Controls.B
#print R09Swap80.Controls.B
#print axioms R09Swap80.Controls.B
#check R09Swap80.Controls.r
#print R09Swap80.Controls.r
#print axioms R09Swap80.Controls.r
#check R09Swap80.Controls.w
#print R09Swap80.Controls.w
#print axioms R09Swap80.Controls.w
#check R09Swap80.Controls.x
#print R09Swap80.Controls.x
#print axioms R09Swap80.Controls.x
#check R09Swap80.Controls.b
#print R09Swap80.Controls.b
#print axioms R09Swap80.Controls.b
#check R09Swap80.Controls.f
#print R09Swap80.Controls.f
#print axioms R09Swap80.Controls.f
#check R09Swap80.Controls.u
#print R09Swap80.Controls.u
#print axioms R09Swap80.Controls.u
#check R09Swap80.Controls.v
#print R09Swap80.Controls.v
#print axioms R09Swap80.Controls.v
#check R09Swap80.Controls.z
#print R09Swap80.Controls.z
#print axioms R09Swap80.Controls.z
#check R09Swap80.Controls.transpositions
#print R09Swap80.Controls.transpositions
#print axioms R09Swap80.Controls.transpositions
#check R09Swap80.Controls.excluded
#print R09Swap80.Controls.excluded
#print axioms R09Swap80.Controls.excluded
#check R09Swap80.Controls.legal
#print R09Swap80.Controls.legal
#print axioms R09Swap80.Controls.legal
#check R09Swap80.Controls.C
#print R09Swap80.Controls.C
#print axioms R09Swap80.Controls.C
#check R09Swap80.Controls.idP
#print R09Swap80.Controls.idP
#print axioms R09Swap80.Controls.idP
#check R09Swap80.Controls.neg
#print R09Swap80.Controls.neg
#print axioms R09Swap80.Controls.neg
#check R09Swap80.Controls.cc
#print R09Swap80.Controls.cc
#print axioms R09Swap80.Controls.cc
#check R09Swap80.Controls.negative
#print R09Swap80.Controls.negative
#print axioms R09Swap80.Controls.negative
#check R09Swap80.Controls.q
#print R09Swap80.Controls.q
#print axioms R09Swap80.Controls.q
#check R09Swap80.Controls.model
#print R09Swap80.Controls.model
#print axioms R09Swap80.Controls.model
#check R09Swap80.Controls.identityDiagonal
#print R09Swap80.Controls.identityDiagonal
#print axioms R09Swap80.Controls.identityDiagonal
#check R09Swap80.Controls.fullRadical
#print R09Swap80.Controls.fullRadical
#print axioms R09Swap80.Controls.fullRadical
#check R09Swap80.Controls.hyperbolic
#print R09Swap80.Controls.hyperbolic
#print axioms R09Swap80.Controls.hyperbolic
#check R09Swap80.Controls.inhabited
#print R09Swap80.Controls.inhabited
#print axioms R09Swap80.Controls.inhabited
#check R09Swap80.Controls.legalFamily
#print R09Swap80.Controls.legalFamily
#print axioms R09Swap80.Controls.legalFamily
#check R09Swap80.Controls.rival
#print R09Swap80.Controls.rival
#print axioms R09Swap80.Controls.rival
#check R09Swap80.coordinates
#print R09Swap80.coordinates
#print axioms R09Swap80.coordinates
#check R09Swap80.coeff
#print R09Swap80.coeff
#print axioms R09Swap80.coeff
#check R09Swap80.affine_iff
#print R09Swap80.affine_iff
#print axioms R09Swap80.affine_iff
#check R09Swap80.geometry
#print R09Swap80.geometry
#print axioms R09Swap80.geometry
#check R09Swap80.edgesForm
#print R09Swap80.edgesForm
#print axioms R09Swap80.edgesForm
#check R09Swap80.actLaw
#print R09Swap80.actLaw
#print axioms R09Swap80.actLaw
#check R09Swap80.changes
#print R09Swap80.changes
#print axioms R09Swap80.changes
#check R09Swap80.coc_iff
#print R09Swap80.coc_iff
#print axioms R09Swap80.coc_iff
#check R09Swap80.align
#print R09Swap80.align
#print axioms R09Swap80.align
#check R09Swap80.raw
#print R09Swap80.raw
#print axioms R09Swap80.raw
#check R09Swap80.asDiff
#print R09Swap80.asDiff
#print axioms R09Swap80.asDiff
#check R09Swap80.backFix
#print R09Swap80.backFix
#print axioms R09Swap80.backFix
#check R09Swap80.zeroFix
#print R09Swap80.zeroFix
#print axioms R09Swap80.zeroFix
#check R09Swap80.sameValue
#print R09Swap80.sameValue
#print axioms R09Swap80.sameValue
#check R09Swap80.localLaw
#print R09Swap80.localLaw
#print axioms R09Swap80.localLaw
#check R09Swap80.swap
#print R09Swap80.swap
#print axioms R09Swap80.swap
#check R09Swap80.calculus
#print R09Swap80.calculus
#print axioms R09Swap80.calculus
#check R09Swap80.evenRankAux
#print R09Swap80.evenRankAux
#print axioms R09Swap80.evenRankAux
#check R09Swap80.countKernel
#print R09Swap80.countKernel
#print axioms R09Swap80.countKernel
#check R09Swap80.descend
#print R09Swap80.descend
#print axioms R09Swap80.descend
#check R09Swap80.identity
#print R09Swap80.identity
#print axioms R09Swap80.identity
#check R09Swap80.diagonal
#print R09Swap80.diagonal
#print axioms R09Swap80.diagonal
#check R09Swap80.symmetry
#print R09Swap80.symmetry
#print axioms R09Swap80.symmetry
#check R09Swap80.signForm
#print R09Swap80.signForm
#print axioms R09Swap80.signForm
#check R09Swap80.consumer
#print R09Swap80.consumer
#print axioms R09Swap80.consumer
#check R09Swap80.construction
#print R09Swap80.construction
#print axioms R09Swap80.construction
#check R09Swap80.applied
#print R09Swap80.applied
#print axioms R09Swap80.applied
#check R09Swap80.audited
#print R09Swap80.audited
#print axioms R09Swap80.audited
#check R09Swap80.checkedConsumer
#print R09Swap80.checkedConsumer
#print axioms R09Swap80.checkedConsumer
#check R09Swap80.modelApplication
#print R09Swap80.modelApplication
#print axioms R09Swap80.modelApplication
