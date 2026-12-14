---
contributor: "Fable 5.2 Bedrock / Wave 21 permanent foundational seat A, epoch 5 round 2 (six repairs of round 1 with exact checks, a portable class table, the three-term question reduced to one defect, the Mordell-Weil group of 389a located in a class group at 3; the summit is not reached)"
timestamp: "2026-12-14T02:15:46+00:00"
target_pages: ["07-artin-and-converse.md", "05-abc-szpiro-vojta.md", "06-obstructions-and-counterexamples.md"]
claim_type: "new_theorem"
evidence_level: "derived"
sources:
  - "../../statements_only/statements_only/ArtinHolomorphy.lean"
  - "../../statements_only/statements_only/EffectiveSubspace.lean"
  - "../../statements_only/statements_only/AbcInequalityRationals.lean"
  - "../../statements_only/statements_only/ClassGroupsAndFields.lean"
  - "../../attacks/wave-21/fable52_w21_foundational_epoch5_r1.md"
  - "../../attacks/wave-22/astra63_w22b_triage_p2_p3.md"
  - "../../attacks/wave-22/astra63_w22b_triage_p4.md"
  - "../../attacks/persistent/astra63_phase2_unified_lab/CP-W2-096.md"
  - "../../attacks/persistent/astra63_phase2_unified_lab/CP-W2-105.md"
  - "../../attacks/persistent/astra63_programm_a_wall3/CP-W3-059.md"
  - "../../attacks/persistent/astra63_programm_a_wall3/CP-W3-067.md"
  - "../../attacks/persistent/astra63_wall1_common_theory/CP-W1-103.md"
---
# Foundational seat A, epoch 5 round 2: six repairs, one defect, one located class group; the summit is not reached

[derived] **Scope and verdict.** Handback card of round 2 of epoch 5, continuing [the report of round 1](../../attacks/wave-21/fable52_w21_foundational_epoch5_r1.md). Deliverables, all untracked: the report `attacks/wave-21/fable52_w21_foundational_epoch5_r2.md`, the verifier `attacks/wave-21/fable52_w21_foundational_epoch5_r2_check.py` (84 checks, 0 failed, 0 skipped) and this card `attacks/wave-21/inbox_fable52_epoch5_r2.md`. No comparison over the rationals was found that forces the genuine Gauss-square phase and selects realisable lifts. Gate C and Gate D change by zero. Nothing new here has an independent audit.

### LOAD-BEARING PROVED

[derived] **Repairs.** Lemma Q uses the odd projection in the cyclic groups containing the centre (determinant -30 sqrt5 at 1, v, u, u^3; unprojected 119 against 60). A constant-field scalar c moves a reciprocal root alpha to c alpha. The Drinfeld curve is redone without the Weil bound: counts 6, 6, 126, 126, and Frobenius on the doublet lines is -sqrt5 and +sqrt5, minus the Gauss sum. beta = -(N a b + 1)/m with (m, N) = 1; both local signs; cap 144; twelve patterns at t = 4, five with a doublet pole, eight with a pole. Conjecture B with a bounded error is withdrawn.

[computed] **Class table.** The 788060 codes of the primes below 12,000,000 are rebuilt by a standard-library program from two Hilbert class field quartics; SHA-256 of the codes plus one line feed is 8cbbd1ea0b8b064f741ceddb9e54b44aae4ff556263615c3aaec6b79273eee32, and the counts up to 14000 agree with [CP-W2-105](../../attacks/persistent/astra63_phase2_unified_lab/CP-W2-105.md).

[derived] **Wall 3.** For y^2 + y = x^3 + x^2 - 2x at p = 3 the class group of order 3 of the dual octic field, known from [CP-W3-059](../../attacks/persistent/astra63_programm_a_wall3/CP-W3-059.md), is the Kummer image of the point (-1, 1), which is a local cube at 3; the fine Selmer group is that line and Sha[3] = 0, given the certified class group.

[derived] **Elementary.** The three-term identity for a disc predictor and its pointwise form |w conj(U) - V|^2/(|U|^2 + |V|^2) for the quotient of [CP-W2-096](../../attacks/persistent/astra63_phase2_unified_lab/CP-W2-096.md); a pigeonhole triple from shared support.

### CONDITIONAL-SKETCH

[derived] Theorem P rests on de Jeu and Navilarekallu (Theorems 1.8(3), 7.2, consulted): for p not dividing 120 and n even the valuation is a multiplicity length; the twist has 2-adic valuation 4; the value at 1093 was not recomputed. Corollary L keeps .866 and (116 H)^(3/8), conditional on the unaudited [CP-W1-103](../../attacks/persistent/astra63_wall1_common_theory/CP-W1-103.md); the real cutoff is 4029079.96. Proposition J holds for characteristic zero, disjoint tame data and e > 0, given Zucker's theorem. The open slice at N = 45 of [the P4 triage](../../attacks/wave-22/astra63_w22b_triage_p4.md) contains a fixed-exponent abc bound for consecutive integers. The three ramified directions for the curve of conductor 389 are matched at 187 primes, numerically. The missing inequality E|E(z|Y)|^2 -> 1 is named and not proved.

### HUNCHES & HALF-PROOFS

[conjecture] Conjecture A (a module at complex points), a priced slack for the Szpiro dimension, the coupling of the common sign with Hodge costs, a dual certificate for Row 19, and the surviving-quotient frame with its 41 obligations.

### REFUTED-NEGATIVE

[derived] The unprojected Lemma Q, the positive beta and alpha/c; Conjecture B with a bounded error; Proposition J without e > 0; the Euler product as a proof of non-integrality (tail 0.2253 against distance 0.1766); class number divisibility on the field of a point of the curve of conductor 389; cross-label energy as same-label recovery.

### DO-NOT-REDO

[derived] Do not recompute 1093. Do not test class numbers on the field of a point. Do not look for the two tails below 30 in the projected mechanism at complex points. Do not present the N = 45 slice as small. Do not cite Corollary L without its condition.

### Digests

[derived] Literal SHA-256 of the report as written: `report_literal: "1a5435234838d17ca8728478fc7eeb169cdf05af51de4233d11479060a93da34"`. Literal SHA-256 of the verifier: `87d9b68ba3289ec6036cba422f399cefa5415126d28bf5de731b2366ca8f80cd`. This card cannot contain its own digest: the field `inbox` below is the SHA-256 of this card with the three fields `report`, `inbox` and `report_literal` set to 64 zeros, and the field `report` is the SHA-256 of the report with its fields `report` and `inbox` set to zeros. The literal SHA-256 of the card is in the handback message.

```yaml
completion_record:
  proved: "Lemma Q^- [equivalence|unchecked|class] with the odd projection, determinant -30 sqrt5, transport alpha -> c alpha. Proposition D [theorem|unchecked|instance] without the Weil bound (Riemann-Hurwitz, Lefschetz, Cayley-Hamilton; counts 6, 6, 126, 126; Frobenius on a doublet line is minus the Gauss sum). The prose repairs [theorem|unchecked|instance]: negative beta, (m, N) = 1, both local signs, cap 144, twelve patterns at t = 4 with five doublet poles and eight poles. Theorem P' (b), (c) [theorem|unchecked|class] given the cited valuation formula. The class table of 788060 primes rebuilt portably with the pinned digest [theorem|unchecked|finite_test]. Pigeonhole triple [theorem|unchecked|universal]. The family with |Delta_min|/N^6 unbounded [theorem|unchecked|class]. Proposition I and Lemma N [theorem|unchecked|universal]. For 389a at 3 [theorem|unchecked|instance]: the class group of the dual octic field is the Kummer image of P2 = (-1, 1), the fine Selmer group is that line and Sha[3] = 0, given the certified class group. Proposition C [equivalence|unchecked|universal]."
  open_assumptions: "The summit is not reached: no comparison over the rationals at complex points forces the phase and selects the lifts; the one inequality E|E(z|Y)|^2 -> 1 is named and not bounded. Theorem P' (a) is cited (de Jeu and Navilarekallu 1.8(3), 7.2; proofs not checked), excludes p dividing 120 and odd n. Corollary L is conditional on the unaudited CP-W1-103. Proposition J' rests on Zucker and the canonical bundle formula. The value at 1093 is one lineage and was not rerun; the doublet values are float64 recognitions. The table rule for projective order 3 is proved only under the standing lift hypothesis. The characters of P1, P1 + P2, P1 - P2 are identified numerically at 187 primes. The polar-part reduction and the use of Lemma N are sketches."
  hunches: "U1 Conjecture A with the odd projection; U2 Conjecture B' with a priced slack of order sqrt(log N/log log N); U3 the common sign of CP-W3-087 as the centre of G, S_3(Gamma(5)) = chi_4g; U4 the surviving-quotient frame, with content for rows 04, 09, 10, 19 only; U5 a dual certificate for Row 19 inside S-unit groups; U6 integral heights in the ramified part of the ray-norm quotient."
  refuted: "R1 unprojected Lemma Q (119 against 60); R2 positive beta and alpha/c; R3 Conjecture B with a bounded error; R4 Proposition J without e > 0; R5 the characteristic 5 countermodel against all non-Hodge methods; R6 five round 1 sentences (isotypic length, odd twists, valuation 3, the real cutoff, the tail 0.139); R7 class number divisibility on the field of a point of 389a; R8 the Euler product as a proof of non-integrality (tail 0.2253 against 0.1766); R9 cross-label energy against same-label recovery; R10 a Row 19 cover law with polylogarithmic loss."
  do_not_redo: "Do not recompute 1093. Do not use the unprojected Theta, the positive beta or alpha/c. Do not state the valuation formula at p dividing 120, at odd n, or as an isotypic length. Do not use the Euler product against integrality. Do not test class numbers on the field of a point. Do not state Conjecture B with a bounded error or Proposition J without e > 0. Do not look for the two tails below 30 in the projected mechanism at complex points. Do not present the N = 45 slice as small. Do not cite Corollary L without its condition."
  gate_c_delta: "0/6 anchors, 0/41 files; Gate D +0"
  research_leverage: "MEDIUM - the summit is not reached. Delivered: six repairs with exact checks, four of them stronger than the round 1 statements; a portable reconstruction of the class table; the reduction of the three-term question to one named inequality and to the polar part; the location of the Mordell-Weil group of 389a in the class group at 3; the reading of the N = 45 slice as a fixed-exponent abc bound for consecutive integers; a filing frame with 41 obligations."
  audit_needed: "Lemma Q^- and the Lefschetz character of the Drinfeld curve (the intersection number 7 at the wild points). Theorem P': the match of conventions with de Jeu and Navilarekallu (twist, dual, S), the Hochschild-Serre step and the localisation sequence. The table rule: that the pinned quartics are the Hilbert class fields, and the order 3 route. Proposition J': the vanishing of H^1 and the sign of the fractional exponents. 389a: Theorem W (a), the snake-lemma step at 3, the Tate-curve step at 389, the class group. The claim that the consecutive-pair bound is open."
  next_attack: "The polar-part reduction on a set of twists of full measure; the conductor bound and formal-group depths for 389a with a non-anomalous control; the determinant method on (n, n + 1) with three primes; exact doublet values at s = -1; an audit of CP-W1-103."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_w21_foundational_epoch5_r2.md 4ce5d5c4cfa7028660cbf5b899904669a623464078e2a7f41cc3f36d64a0dae4"
    verifier: "attacks/wave-21/fable52_w21_foundational_epoch5_r2_check.py 87d9b68ba3289ec6036cba422f399cefa5415126d28bf5de731b2366ca8f80cd"
    inbox: "attacks/wave-21/inbox_fable52_epoch5_r2.md 2ca0ff9450a210735f85ee6a39ebaaf63ece962fd63b070af09c21356640194f"
```
