import R09Trace80Apply

open scoped NumberField
namespace R09Trace80.Audit

theorem localComponent : LocalLaw := localLaw
theorem normComponent : NormLaw := normLaw
theorem traceLattices : LatticeLaw := latticeLaw
theorem transportComponent : TransportLaw := transportLaw
theorem signatureComponent : SignatureLaw := signatureLaw
theorem joint : Target := target
theorem applied : Quartic ∧ (Bridges → FieldGoal) := exactApplication

theorem normField : ∀ (F : Type) [Field F] [NumberField F] (σ : F),
    FiniteUnramified σ → IsSquare (Algebra.norm ℚ σ) := by
  intro F _ _ σ hs
  exact normSquare σ hs

theorem idealField : ∀ (F : Type) [Field F] [NumberField F] (σ : F),
    FiniteUnramified σ → ∃ B : FI F, principal σ = B ^ 2 := by
  intro F _ _ σ hs
  exact idealSquare σ hs

theorem assembly : ArithmeticFactors → VanDerBlij → FieldGoal := arithmeticAssembly

theorem consumeField : ArithmeticFactors → VanDerBlij →
    ∀ (F : Type) [Field F] [NumberField F] (σ β : F) (I : FI F),
    FiniteUnramified σ → β ≠ 0 → principal β * delta F = I ^ 2 →
    sig (negatives β) = 0 → |sig (negatives (β*σ))| ≤ 4 → sig (negatives (β*σ)) = 0 := by
  intro factors law F _ _ σ β I
  exact fieldQuartic factors law σ β I

end R09Trace80.Audit

#check R09Trace80.Bit
#print axioms R09Trace80.Bit
#check R09Trace80.Oct
#print axioms R09Trace80.Oct
#check R09Trace80.parity
#print axioms R09Trace80.parity
#check R09Trace80.signOf
#print axioms R09Trace80.signOf
#check R09Trace80.Place
#print axioms R09Trace80.Place
#check R09Trace80.characteristic
#print axioms R09Trace80.characteristic
#check R09Trace80.correction
#print axioms R09Trace80.correction
#check R09Trace80.residueTrace
#print axioms R09Trace80.residueTrace
#check R09Trace80.LocalLaw
#print axioms R09Trace80.LocalLaw
#check R09Trace80.NormInput
#print axioms R09Trace80.NormInput
#check R09Trace80.NormLaw
#print axioms R09Trace80.NormLaw
#check R09Trace80.Packet
#print axioms R09Trace80.Packet
#check R09Trace80.Packet.base
#print axioms R09Trace80.Packet.base
#check R09Trace80.Packet.twist
#print axioms R09Trace80.Packet.twist
#check R09Trace80.Packet.bit
#print axioms R09Trace80.Packet.bit
#check R09Trace80.TransportLaw
#print axioms R09Trace80.TransportLaw
#check R09Trace80.line
#print axioms R09Trace80.line
#check R09Trace80.sig
#print axioms R09Trace80.sig
#check R09Trace80.twisted
#print axioms R09Trace80.twisted
#check R09Trace80.negativeSum
#print axioms R09Trace80.negativeSum
#check R09Trace80.Wu
#print axioms R09Trace80.Wu
#check R09Trace80.SignatureLaw
#print axioms R09Trace80.SignatureLaw
#check R09Trace80.Component
#print axioms R09Trace80.Component
#check R09Trace80.Quartic
#print axioms R09Trace80.Quartic
#check R09Trace80.consume
#print axioms R09Trace80.consume
#check R09Trace80.FI
#print axioms R09Trace80.FI
#check R09Trace80.principal
#print axioms R09Trace80.principal
#check R09Trace80.delta
#print axioms R09Trace80.delta
#check R09Trace80.FiniteUnramified
#print axioms R09Trace80.FiniteUnramified
#check R09Trace80.negatives
#print axioms R09Trace80.negatives
#check R09Trace80.SelfDual
#print axioms R09Trace80.SelfDual
#check R09Trace80.LatticeLaw
#print axioms R09Trace80.LatticeLaw
#check R09Trace80.FieldGoal
#print axioms R09Trace80.FieldGoal
#check R09Trace80.Bridges
#print axioms R09Trace80.Bridges
#check R09Trace80.Target
#print axioms R09Trace80.Target
#check R09Trace80.consumer
#print axioms R09Trace80.consumer
#check R09Trace80.Controls.oddChar
#print axioms R09Trace80.Controls.oddChar
#check R09Trace80.Controls.oddLine
#print axioms R09Trace80.Controls.oddLine
#check R09Trace80.Controls.wrongLine
#print axioms R09Trace80.Controls.wrongLine
#check R09Trace80.Controls.hyper
#print axioms R09Trace80.Controls.hyper
#check R09Trace80.Controls.hyperbolic
#print axioms R09Trace80.Controls.hyperbolic
#check R09Trace80.Controls.top2
#print axioms R09Trace80.Controls.top2
#check R09Trace80.Controls.top3
#print axioms R09Trace80.Controls.top3
#check R09Trace80.Controls.jet3
#print axioms R09Trace80.Controls.jet3
#check R09Trace80.Controls.e1
#print axioms R09Trace80.Controls.e1
#check R09Trace80.Controls.e2
#print axioms R09Trace80.Controls.e2
#check R09Trace80.Controls.e3
#print axioms R09Trace80.Controls.e3
#check R09Trace80.Controls.wrongJet
#print axioms R09Trace80.Controls.wrongJet
#check R09Trace80.Controls.deletion
#print axioms R09Trace80.Controls.deletion
#check R09Trace80.Controls.boundary
#print axioms R09Trace80.Controls.boundary
#check R09Trace80.Controls.simple
#print axioms R09Trace80.Controls.simple
#check R09Trace80.Controls.localWitness
#print axioms R09Trace80.Controls.localWitness
#check R09Trace80.Controls.twoTrace
#print axioms R09Trace80.Controls.twoTrace
#check R09Trace80.Controls.reduceTwo
#print axioms R09Trace80.Controls.reduceTwo
#check R09Trace80.Controls.examplePacket
#print axioms R09Trace80.Controls.examplePacket
#check R09Trace80.Controls.b4
#print axioms R09Trace80.Controls.b4
#check R09Trace80.Controls.s4
#print axioms R09Trace80.Controls.s4
#check R09Trace80.Controls.simultaneous
#print axioms R09Trace80.Controls.simultaneous
#check R09Trace80.Controls.normWitness
#print axioms R09Trace80.Controls.normWitness
#check R09Trace80.Controls.sharpBoundary
#print axioms R09Trace80.Controls.sharpBoundary
#check R09Trace80.Controls.rival
#print axioms R09Trace80.Controls.rival
#check R09Trace80.bit_ext
#print axioms R09Trace80.bit_ext
#check R09Trace80.bit_double
#print axioms R09Trace80.bit_double
#check R09Trace80.Place.high
#print axioms R09Trace80.Place.high
#check R09Trace80.Place.top_kernel
#print axioms R09Trace80.Place.top_kernel
#check R09Trace80.Place.annihilate
#print axioms R09Trace80.Place.annihilate
#check R09Trace80.Place.orthogonal
#print axioms R09Trace80.Place.orthogonal
#check R09Trace80.Place.lower
#print axioms R09Trace80.Place.lower
#check R09Trace80.Place.sharp
#print axioms R09Trace80.Place.sharp
#check R09Trace80.Place.odd_nonzero
#print axioms R09Trace80.Place.odd_nonzero
#check R09Trace80.Place.kill_AS
#print axioms R09Trace80.Place.kill_AS
#check R09Trace80.Place.trace_AS
#print axioms R09Trace80.Place.trace_AS
#check R09Trace80.Place.trace_kernel
#print axioms R09Trace80.Place.trace_kernel
#check R09Trace80.Place.AS_add
#print axioms R09Trace80.Place.AS_add
#check R09Trace80.Place.nil_AS
#print axioms R09Trace80.Place.nil_AS
#check R09Trace80.Place.trace_kernel_lift
#print axioms R09Trace80.Place.trace_kernel_lift
#check R09Trace80.Place.identify
#print axioms R09Trace80.Place.identify
#check R09Trace80.localLaw
#print axioms R09Trace80.localLaw
#check R09Trace80.modFour
#print axioms R09Trace80.modFour
#check R09Trace80.det_one
#print axioms R09Trace80.det_one
#check R09Trace80.negative_impossible
#print axioms R09Trace80.negative_impossible
#check R09Trace80.normLaw
#print axioms R09Trace80.normLaw
#check R09Trace80.norm_sign
#print axioms R09Trace80.norm_sign
#check R09Trace80.dual_scaled
#print axioms R09Trace80.dual_scaled
#check R09Trace80.latticeLaw
#print axioms R09Trace80.latticeLaw
#check R09Trace80.mask4
#print axioms R09Trace80.mask4
#check R09Trace80.parity4
#print axioms R09Trace80.parity4
#check R09Trace80.Packet.times4
#print axioms R09Trace80.Packet.times4
#check R09Trace80.Packet.change_form
#print axioms R09Trace80.Packet.change_form
#check R09Trace80.Packet.char_v
#print axioms R09Trace80.Packet.char_v
#check R09Trace80.Packet.factor_char
#print axioms R09Trace80.Packet.factor_char
#check R09Trace80.Packet.same_class
#print axioms R09Trace80.Packet.same_class
#check R09Trace80.Packet.lift_norm
#print axioms R09Trace80.Packet.lift_norm
#check R09Trace80.Packet.transport
#print axioms R09Trace80.Packet.transport
#check R09Trace80.Packet.local_bit
#print axioms R09Trace80.Packet.local_bit
#check R09Trace80.Packet.parity_sum
#print axioms R09Trace80.Packet.parity_sum
#check R09Trace80.Packet.cancellation
#print axioms R09Trace80.Packet.cancellation
#check R09Trace80.signHom
#print axioms R09Trace80.signHom
#check R09Trace80.sign_pow
#print axioms R09Trace80.sign_pow
#check R09Trace80.sign_product
#print axioms R09Trace80.sign_product
#check R09Trace80.transportLaw
#print axioms R09Trace80.transportLaw
#check R09Trace80.signatureDifference
#print axioms R09Trace80.signatureDifference
#check R09Trace80.signEquivalence
#print axioms R09Trace80.signEquivalence
#check R09Trace80.signatureLaw
#print axioms R09Trace80.signatureLaw
#check R09Trace80.component
#print axioms R09Trace80.component
#check R09Trace80.signs_mul
#print axioms R09Trace80.signs_mul
#check R09Trace80.fieldFromBridges
#print axioms R09Trace80.fieldFromBridges
#check R09Trace80.target
#print axioms R09Trace80.target
#check R09Trace80.unramified_multiplicity
#print axioms R09Trace80.unramified_multiplicity
#check R09Trace80.descend_square_ideal
#print axioms R09Trace80.descend_square_ideal
#check R09Trace80.square_of_integral
#print axioms R09Trace80.square_of_integral
#check R09Trace80.idealSquare
#print axioms R09Trace80.idealSquare
#check R09Trace80.relativeIntegral
#print axioms R09Trace80.relativeIntegral
#check R09Trace80.relativeTraceOne
#print axioms R09Trace80.relativeTraceOne
#check R09Trace80.root_basis
#print axioms R09Trace80.root_basis
#check R09Trace80.integralModel
#print axioms R09Trace80.integralModel
#check R09Trace80.multMatrix
#print axioms R09Trace80.multMatrix
#check R09Trace80.integralDet
#print axioms R09Trace80.integralDet
#check R09Trace80.normInput
#print axioms R09Trace80.normInput
#check R09Trace80.normSquare
#print axioms R09Trace80.normSquare
#check R09Trace80.exactApplication
#print axioms R09Trace80.exactApplication
#check R09Trace80.quartic_from_signs
#print axioms R09Trace80.quartic_from_signs
#check R09Trace80.signAdd
#print axioms R09Trace80.signAdd
#check R09Trace80.orthogonality
#print axioms R09Trace80.orthogonality
#check R09Trace80.characteristicExists
#print axioms R09Trace80.characteristicExists
#check R09Trace80.VanDerBlij
#print axioms R09Trace80.VanDerBlij
#check R09Trace80.Factor
#print axioms R09Trace80.Factor
#check R09Trace80.Decomposition
#print axioms R09Trace80.Decomposition
#check R09Trace80.ArithmeticFactors
#print axioms R09Trace80.ArithmeticFactors
#check R09Trace80.Chart
#print axioms R09Trace80.Chart
#check R09Trace80.IntegralTrace
#print axioms R09Trace80.IntegralTrace
#check R09Trace80.scale_mem
#print axioms R09Trace80.scale_mem
#check R09Trace80.orderTrace
#print axioms R09Trace80.orderTrace
#check R09Trace80.trace_two
#print axioms R09Trace80.trace_two
#check R09Trace80.traceCoordinates
#print axioms R09Trace80.traceCoordinates
#check R09Trace80.parallelTrace
#print axioms R09Trace80.parallelTrace
#check R09Trace80.evenTrace
#print axioms R09Trace80.evenTrace
#check R09Trace80.fromChart
#print axioms R09Trace80.fromChart
#check R09Trace80.perfectOrder
#print axioms R09Trace80.perfectOrder
#check R09Trace80.twistMultiplier
#print axioms R09Trace80.twistMultiplier
#check R09Trace80.chartOfPair
#print axioms R09Trace80.chartOfPair
#check R09Trace80.twistChart
#print axioms R09Trace80.twistChart
#check R09Trace80.Decomposition.prime_pair
#print axioms R09Trace80.Decomposition.prime_pair
#check R09Trace80.Decomposition.residue_inverse
#print axioms R09Trace80.Decomposition.residue_inverse
#check R09Trace80.Decomposition.simultaneousPair
#print axioms R09Trace80.Decomposition.simultaneousPair
#check R09Trace80.Decomposition.traceBit
#print axioms R09Trace80.Decomposition.traceBit
#check R09Trace80.Decomposition.throughQuotient
#print axioms R09Trace80.Decomposition.throughQuotient
#check R09Trace80.Decomposition.reducedTrace
#print axioms R09Trace80.Decomposition.reducedTrace
#check R09Trace80.Decomposition.reduce_spec
#print axioms R09Trace80.Decomposition.reduce_spec
#check R09Trace80.Decomposition.factorTrace
#print axioms R09Trace80.Decomposition.factorTrace
#check R09Trace80.Decomposition.sum_trace
#print axioms R09Trace80.Decomposition.sum_trace
#check R09Trace80.Decomposition.Perfect
#print axioms R09Trace80.Decomposition.Perfect
#check R09Trace80.Decomposition.factor_perfect
#print axioms R09Trace80.Decomposition.factor_perfect
#check R09Trace80.Decomposition.place
#print axioms R09Trace80.Decomposition.place
#check R09Trace80.Decomposition.chooseCharacteristic
#print axioms R09Trace80.Decomposition.chooseCharacteristic
#check R09Trace80.Decomposition.product_two
#print axioms R09Trace80.Decomposition.product_two
#check R09Trace80.Decomposition.octTrace
#print axioms R09Trace80.Decomposition.octTrace
#check R09Trace80.Decomposition.twistedParity
#print axioms R09Trace80.Decomposition.twistedParity
#check R09Trace80.Decomposition.packet
#print axioms R09Trace80.Decomposition.packet
#check R09Trace80.packetOfField
#print axioms R09Trace80.packetOfField
#check R09Trace80.squareSignature
#print axioms R09Trace80.squareSignature
#check R09Trace80.arithmeticAssembly
#print axioms R09Trace80.arithmeticAssembly
#check R09Trace80.fieldQuartic
#print axioms R09Trace80.fieldQuartic
#check R09Trace80.Audit.localComponent
#print axioms R09Trace80.Audit.localComponent
#check R09Trace80.Audit.normComponent
#print axioms R09Trace80.Audit.normComponent
#check R09Trace80.Audit.traceLattices
#print axioms R09Trace80.Audit.traceLattices
#check R09Trace80.Audit.transportComponent
#print axioms R09Trace80.Audit.transportComponent
#check R09Trace80.Audit.signatureComponent
#print axioms R09Trace80.Audit.signatureComponent
#check R09Trace80.Audit.joint
#print axioms R09Trace80.Audit.joint
#check R09Trace80.Audit.applied
#print axioms R09Trace80.Audit.applied
#check R09Trace80.Audit.normField
#print axioms R09Trace80.Audit.normField
#check R09Trace80.Audit.idealField
#print axioms R09Trace80.Audit.idealField
#check R09Trace80.Audit.assembly
#print axioms R09Trace80.Audit.assembly
#check R09Trace80.Audit.consumeField
#print axioms R09Trace80.Audit.consumeField
#print R09Trace80.LocalLaw
#print R09Trace80.NormLaw
#print R09Trace80.TransportLaw
#print R09Trace80.SignatureLaw
#print R09Trace80.FieldGoal
#print R09Trace80.LatticeLaw
#print R09Trace80.Target
#print R09Trace80.consumer
#print R09Trace80.exactApplication
#print R09Trace80.VanDerBlij
#print R09Trace80.ArithmeticFactors
#print R09Trace80.normSquare
#print R09Trace80.arithmeticAssembly
#print R09Trace80.fieldQuartic
#print R09Trace80.Audit.localComponent
#print R09Trace80.Audit.normComponent
#print R09Trace80.Audit.traceLattices
#print R09Trace80.Audit.transportComponent
#print R09Trace80.Audit.signatureComponent
#print R09Trace80.Audit.joint
#print R09Trace80.Audit.applied
#print R09Trace80.Audit.normField
#print R09Trace80.Audit.idealField
#print R09Trace80.Audit.assembly
#print R09Trace80.Audit.consumeField
