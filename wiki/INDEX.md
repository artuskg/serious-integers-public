# Stage-B building and proving workbench

**Wiki v5 · Curated 2026-12-09T20:29:50+07:00 (Bangkok).** This pass integrates eight Wave 3 contributions covering W3-01–08, Fable’s cross-front relay, Astra’s audit of Fable and three formal audits. B46–B72 continue the numbered register. The 41 released propositions remain the specification for each proposed deduction. [Investigation status](../STATUS.md) · [Building blocks](pages/10-verified-building-blocks.md) · *Merge log* *(private archive)*

## Start here

1. [Executive synthesis](pages/00-executive-synthesis.md) explains the multi-scale height, slope-one and reciprocity mechanisms and the evidence linking them.
2. [Verified building blocks](pages/10-verified-building-blocks.md) gives B01–B72 with proof scope and sources. [B46–B51 · heights](pages/10-verified-building-blocks.md#b46-polynomial-abc-from-moving-finite-places) · [B52–B59 · integral gluing](pages/10-verified-building-blocks.md#b52-good-and-bad-hecke-operators-at-level-42) · [B60–B62 · Artin](pages/10-verified-building-blocks.md#b60-two-obstructions-to-target-3d) · [B63–B72 · geometry, expansion, torsion and the DAG](pages/10-verified-building-blocks.md#b63-total-contact-at-level-seven)
3. [Lean inventory](pages/08-lean-inventory.md) distinguishes the seven single-source arrows, the full-file two-source hyperedge, and the restricted Subspace and ERH consequences. The [declaration catalog](pages/01-lean-forensics-catalog.md) covers all 41 files.
4. [Ten specification tests and eight Stage-B attacks](pages/11-spec-tests-and-proof-attacks.md) retain the original fixtures and the newer adversarial controls. The [Stage-B plan review](pages/12-stage-b-plan-review.md) gives the Wave 3 outcomes and the eight Wave 4 briefs.

## What Wave 3 settled

| Front | Result | Remaining question |
|---|---|---|
| Multi-scale height | [derived] Effective Subspace gives polynomial abc, and gives all-cubics Roth at a larger $E_1$ cutoff. The characteristic-zero cubic Halley multiplier is at most $3/4$, while Mahler’s Frobenius has multiplier 1. | Can asymmetric surviving monomials and an available denominator scale produce the strict printed height bound? [Subspace and cubic edges](pages/10-verified-building-blocks.md#b47-cubic-roth-from-fixed-subspace-frames) · [Halley and Mahler](pages/10-verified-building-blocks.md#b50-cubic-halley-maps-and-the-mahler-control) · [Taylor and syzygy corrections](pages/10-verified-building-blocks.md#b51-taylor-support-and-the-cubic-syzygy) |
| Slope one | [derived] [computed] The level-42 operator and multiplier-ring separations, the two large Frey splits and the 15 prime-level and 20 composite-place checks identify which integral data enter $m=c_pu/g^2$. Smooth genus-two Jacobians realize the $T_{7^k}$ obstruction. | Bound the ratio on an infinite family, or find a globally controlled marked determinant outside the linear dyadic obstruction. [Frey splits](pages/10-verified-building-blocks.md#b53-the-two-large-frey-congruence-splits) · [Jacobians](pages/10-verified-building-blocks.md#b56-gluing-orders-on-genus-two-jacobians) · [Toric carrier](pages/10-verified-building-blocks.md#b57-the-modular-degree-as-a-toric-spread-ratio) · [Marked determinant](pages/10-verified-building-blocks.md#b58-the-marked-determinant-and-its-dyadic-charge) |
| Reciprocity | [derived] Fable’s $\Theta$ and $\Xi$ twins have local continuation through the critical line with a simple pole in $J^\flat/R^\flat$. Astra preserves all fixed nontrivial Dirichlet twist divisors in one assignment per pattern. | Find an arithmetic or conductor-uniform input that detects the reassigned primes and controls the genuine untwisted sum. [Gram bounds](pages/10-verified-building-blocks.md#b60-two-obstructions-to-target-3d) · [B44 residue](pages/10-verified-building-blocks.md#b61-the-residue-and-nodes-of-the-b44-control) · [Twins](pages/10-verified-building-blocks.md#b62-twin-systems-at-the-critical-line) |

[derived] [computed] The $d=1$ total-contact classification over $\mathbb C$ is complete for $N\ge6$. At $d=2$ the primitive reconstruction problem has 34,087 candidates. Untrimmed HMD fails over $\mathbb Q$. The tower-nine constant sandwich and the ERH-to-CM-surface bound have different premises. Smooth rational anticanonical pairs and smooth affine log-Kodaira-zero surfaces are covered pointwise. The two Bombieri–Lang premises together supply the full hypersurface conclusion. [Contact](pages/10-verified-building-blocks.md#b63-total-contact-at-level-seven) · [Expansion](pages/10-verified-building-blocks.md#b65-untrimmed-moments-and-degree-sensitive-expansion) · [Tower constant](pages/10-verified-building-blocks.md#b66-the-nine-tower-fueterpólya-constant) · [Torsion](pages/10-verified-building-blocks.md#b69-cm-surface-torsion-and-relative-class-numbers) · [Surfaces](pages/10-verified-building-blocks.md#b70-entire-curves-on-log-surfaces-of-dimension-two) · [Hyperedge](pages/10-verified-building-blocks.md#b72-the-two-source-bombierilang-hyperedge)

## Topic pages

| Page | Scope at v5 |
|---|---|
| [01 · Lean forensics catalog](pages/01-lean-forensics-catalog.md) | Released declarations, their parameters and the numerical spine. |
| [02 · Hard filters and refutations](pages/02-hard-filters-refuted.md) | Counterexamples, obstructed hypotheses and surviving routes. |
| [03 · Diophantine engine](pages/03-diophantine-engine.md) | Single-point height bounds, relative discriminants, Frey degrees and contact. |
| [04 · Cyclotomic jets](pages/04-q-habiro-jets.md) | Pooled selectors, two-dimensional ghost repair and its degree cost. |
| [04 · Candidate root theorems](pages/04-root-theorem-candidates.md) | Shared second moments and tests distinguishing the three mechanisms. |
| [05 · Bounded relations and logarithmic determinants](pages/05-bounded-relations-log.md) | Original marked endpoints, detector rank and the linear dyadic charge. |
| [06 · Hyperbolicity and H″](pages/06-hyperbolicity-and-H2.md) | Pointwise coverage, marked density and the remaining geometric witnesses. |
| [06 · Obstructions and counterexamples](pages/06-obstructions-and-counterexamples.md) | What the cubic, gluing, twist and breadth counterexamples exclude. |
| [07 · Artin and converse theorems](pages/07-artin-and-converse.md) | The zero-weight catch, two Gram obstructions and the twist-preserving twins. |
| [07 · Open problems and chasms](pages/07-open-problems-and-chasms.md) | The outstanding mathematical decision for each numbered attack. |
| [08 · Lean inventory](pages/08-lean-inventory.md) | Seven unary arrows, E08-Joint, restricted consequences and formal coverage. |
| [08 · JoseBrox source audit](pages/08-josebrox-repo-audit.md) | November’s proof contracts and their attempted transfers of rank and volume. |
| [09 · Open problems queue](pages/09-open-problems-queue.md) | Eight Wave 4 briefs, remaining questions and the historical forensic queue. |

## Wave 4 and custody

[read] The Pro pairs W4-01/02 and W4-03/04 test toric spread and the Artin sign from constructive and obstructive directions. Pro W4-05/06/07 address asymmetric cubic estimates, a Subspace-to-slope-one cover and K3–ADE/algebraic CY3s. Sol Extra High W4-08 tests the full-file graph and pruned pair energies. [Eight linked briefs and exact targets](pages/12-stage-b-plan-review.md#wave-4-proof-obligations)

[read] [computed] Carbon audited all eight Web-UI returns, Fable supplied the joint relay, and Astra audited the relay and the three Lean 4.34.1 blueprints. Their 22, 23 and 26 checked declarations use standard axioms only. W3-03 emitted one style warning. Evidence tags distinguish a source reading, finite computation, deduction, inference and conjecture. Only a mathematical contradiction, counterexample or proved obstruction rules out a candidate architecture. [Audit record](pages/10-verified-building-blocks.md#evidence-for-b46-to-b72) · [Protocol](PROTOCOL.md) · [Submission guide](inbox/README.md) · [Inbox helper](tools/submit_inbox.py) · [Validator](tools/validate_wiki.py) · *Archived contributions* *(private archive)* · *Receipts* *(private archive)*
