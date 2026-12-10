# Stage-B building and proving workbench

[read] **Wiki v8 · Curated 2026-12-10T11:28:41+07:00 (Bangkok) at `497c5f1`.** Four contributions add B117–B128. The Wave 4 Pro reviews are complete, Gate B #10 passed Fable’s 54 exports, and the CP-070 Frobenius digit remains open. Twelve 6 Pro briefs are active in Wave 6. [Four curation receipts](pages/09-changelog.md) · [Module census](pages/08-lean-inventory.md#verified-proof-modules-at-pass-v8) · [Wave 6 batches](pages/12-stage-b-plan-review.md#wave-6-batches)

## Start here

1. [read] The [executive synthesis](pages/00-executive-synthesis.md) explains the height, slope-one and reciprocity questions. The [building-block register](pages/10-verified-building-blocks.md) gives the hypotheses and sources for B01–B128.
2. [read] The [Lean inventory](pages/08-lean-inventory.md) gives the exact archive implications. Its [31-module census](pages/08-lean-inventory.md#verified-proof-modules-at-pass-v8) records source lines and stored declarations for each proof file. The [declaration catalog](pages/01-lean-forensics-catalog.md) describes the 41 released inputs.
3. [read] The [specification tests](pages/11-spec-tests-and-proof-attacks.md) preserve the original fixtures. The [model strategy](pages/11-model-strategy.md) explains how a proposed proof, counterexample or formal witness is evaluated. The [Stage-B plan review](pages/12-stage-b-plan-review.md) tracks the corresponding proof obligations.

## What Pass v8 settled

| Topic | Result and next question |
|---|---|
| Dyadic Frey degrees | [derived] Carbon cut the upper coefficient from 32 to 8 with an exact Vélu tree. The open Wall 2 test combines fixed small-prime operators with a polynomial numerical Sturm cutoff. [B117–B119](pages/03-diophantine-engine.md#wall-2-after-the-w4-01-and-w4-02-audit) |
| Upstream arithmetic | [derived] The original three marked rows on the weight-four fibre $E_{96/215}$ have rank at most two. CP-070 leaves one Frobenius digit at 3. CP-064 gives $A_5$ minimum virtual degree 3, or 4 with $n_{\mathbf1}=0$. [CP-048 to CP-070](pages/08-josebrox-repo-audit.md#cp-048-to-cp-070) |
| Archive deductions | [lean-direct] Both atypical covers and eight internal archive reductions passed Gate B #10. [derived] [computed] The geometric septic census leaves nonplanar cases. Field abc yields the classical elliptic-height slope with a tame local upper bound. [Exact archive types](pages/01-lean-forensics-catalog.md#gate-b-10-consequences-for-the-released-statements) · [Septic](pages/03-diophantine-engine.md#fourtermequation-at-exponent-seven) · [Height](pages/03-diophantine-engine.md#field-abc-and-the-dimension-one-height) |
| Formal coverage | [computed] All 31 tracked modules have clean replay and axiom-audit receipts, covering 23,769 physical source lines and 3,059 stored declarations. Fable’s module adds 147 declarations with ten archive imports. [Per-module ledger](pages/08-lean-inventory.md#verified-proof-modules-at-pass-v8) |

## What Pass v7 settled

| Area | Result and boundary |
|---|---|
| Archive implications | [lean-direct] R6 includes unrestricted compositum, R7 includes every finite prime set, and E08-Joint consumes both Bombieri–Lang premises. R1 preserves all three field abc clauses. R8 reduces to `PlaneGenus`, and R9 still needs an encoding for every eligible curve. [R1](pages/10-verified-building-blocks.md#b108-the-three-abc-clauses-and-the-eight-archive-bundle) · [R6, R7 and E08](pages/08-lean-inventory.md) · [R8/R9](pages/10-verified-building-blocks.md#b113-what-remains-in-r8-and-r9) |
| Heights and constants | [lean-direct] W5-02 gives the exact fixed-slope consequence of sharp Mordell. The iterated Vojta constant has a row-$(12+j)$ Ackermann bound. [computed] The all-denominator Padé measure for $\sqrt[3]{2}$ has exponent $59/20$ and constant $10^{-7}$. Its Lean module contains two direct projections and 53 helpers. [Jump](pages/10-verified-building-blocks.md#b106-the-unconditional-ackermann-jump-bound) · [Fixed slope](pages/10-verified-building-blocks.md#b107-fixed-slope-abc-over-every-number-field) · [Padé](pages/10-verified-building-blocks.md#b114-a-padé-measure-for-the-cube-root-of-two) |
| Artin and geometry | [computed] The two proposed quintics give $S_5$ and $D_5$. The replacement $T^5+20T+16$ gives $A_5$ and conductor 40,000. [derived] All 65,535 product-Kummer deletions have zero pseudodistance. Exactly 5,000 bad deletions have nontrivial global orbifold group. Arbitrary K3/ADE metric vanishing is open. [Quintics and reciprocity](pages/10-verified-building-blocks.md#b115-a-genuine-icosahedral-quintic-and-three-reciprocity-certificates) · [K3 and Kummer](pages/10-verified-building-blocks.md#b116-k3-complements-kummer-groups-and-the-brody-cone) |
| Formal coverage | [computed] All 30 tracked Lean 4.34.1 modules (22,181 lines) have build and kernel replay evidence. Gate B #9 classified 125 public theorems, 19 direct and 106 helpers, across 426 stored declarations. The full v2 bundles remain unsigned. Gate B #8 lacks a same-file negative witness for its private R9 predicate. [30-file register](pages/10-verified-building-blocks.md#lean-module-register-at-pass-v7) · [Gate decisions](pages/12-stage-b-plan-review.md#gate-b-and-remaining-obligations) |

## What Pass v6 settled

| Blocks | Result | Boundary |
|---|---|---|
| [B73–B75 · Frey companions](pages/10-verified-building-blocks.md#b73-five-frey-levels-and-the-integral-old-and-new-lattices) | [computed] At level 32766 the rational companion is `32766j1` with degree 37440. The separate and joint signed denominators are 3, 96 and 288. The $W_2=-1$ stabilization of `16383.2.a.g` supplies the old factor 5. | The five optimal fixtures determine their individual lattices. An infinite-family modular-degree bound remains open. |
| [B76–B81 · full graph and pruning](pages/10-verified-building-blocks.md#b76-the-reverse-mordell-arrow) | [derived] R2 and R8 give the single two-file SCC. R9 enters uniform Mordell count. E08-Joint leaves 33 generating sources among 40 components. The constant atlas includes $J^{24}$. | The Fueter–Pólya reverse transfer is constants-blocked. For PMCD, $(4,1)$ and $(3,2)$ both attain the worst minimum 5 at retained mass 3. [Counterexample](pages/10-verified-building-blocks.md#b80-pruned-fiber-energy-and-the-nonunique-worst-capacities) |
| [B82–B84 · reciprocity](pages/10-verified-building-blocks.md#b82-the-restricted-gl₃-converse-threshold) | [derived] The restricted $\mathrm{GL}_3$ converse separates B62’s relative twist condition from absolute holomorphy with compatible functional equations. Three principal ideals in $F_{12}$ distinguish the historical flips without GRH. | Absolute holomorphy for the genuine shifted twists remains the missing analytic input. |
| [B85–B89 · heights](pages/10-verified-building-blocks.md#b85-halley-contact-and-the-cost-of-a-rational-orbit) | [derived] [computed] The Halley carriers have contact 13 and degrees 51 and 63. At bidegree $(15,12)$ the maximum index is $13/15$. Tame conservation tracks the radical and different exactly. The degree-three Siegel transfer gives fixed-slope abc over every number field with zero cover. | The zero-cover proof uses the archived Siegel premise. A family of slopes approaching one remains open. [Exact constants](pages/10-verified-building-blocks.md#b89-fixed-slope-abc-over-every-number-field-with-zero-cover) |
| [B90–B92 · projective geometry](pages/10-verified-building-blocks.md#b90-compact-projective-site-closure-and-the-quintic-fibers) | [derived] Compact non-general-type projective `Site` witnesses have $W_{\rm reg}\subseteq\mathcal Z(W)$ modulo Qin–Tian. Every smooth quintic and every finite Dwork fiber has pointwise zero-distance partners. Zhang gives a second smooth Calabi–Yau route. | The compact quotient counterexample rules out disc surgery. All 65,535 Kummer deletions are covered. General non-affine K3/Enriques ADE complements remain open. |
| [B93–B98 · formal scope](pages/10-verified-building-blocks.md#b93-what-the-six-wave-4-blueprints-establish) | [computed] Six Wave 4 blueprints have individual axiom audits. At `8717a89` four [lean-direct] modules prove eleven exact targets and one [lean-helper] module proves 22 arithmetic statements. | The full reverse Mordell genus step, the two-sided nine-tower Fueter estimate, global conservation and geometric applications retain their separate mathematical proofs. [Gate-B witnesses and targets](pages/12-stage-b-plan-review.md#gate-b-decision-at-8717a89) |

## What Wave 3 settled

| Front | Result | Remaining question |
|---|---|---|
| Multi-scale height | [derived] Effective Subspace gives polynomial abc, and gives all-cubics Roth at a larger $E_1$ cutoff. The characteristic-zero cubic Halley multiplier is at most $3/4$, while Mahler’s Frobenius has multiplier 1. | Can asymmetric surviving monomials and an available denominator scale produce the strict printed height bound? [Subspace and cubic edges](pages/10-verified-building-blocks.md#b47-cubic-roth-from-fixed-subspace-frames) · [Halley and Mahler](pages/10-verified-building-blocks.md#b50-cubic-halley-maps-and-the-mahler-control) · [Taylor and syzygy corrections](pages/10-verified-building-blocks.md#b51-taylor-support-and-the-cubic-syzygy) |
| Slope one | [derived] [computed] The level-42 operator and multiplier-ring separations, the two large Frey splits and the 15 prime-level and 20 composite-place checks identify which integral data enter $m=c_pu/g^2$. Smooth genus-two Jacobians realize the $T_{7^k}$ obstruction. | Bound the ratio on an infinite family, or find a globally controlled marked determinant outside the linear dyadic obstruction. [Frey splits](pages/10-verified-building-blocks.md#b53-the-two-large-frey-congruence-splits) · [Jacobians](pages/10-verified-building-blocks.md#b56-gluing-orders-on-genus-two-jacobians) · [Toric carrier](pages/10-verified-building-blocks.md#b57-the-modular-degree-as-a-toric-spread-ratio) · [Marked determinant](pages/10-verified-building-blocks.md#b58-the-marked-determinant-and-its-dyadic-charge) |
| Reciprocity | [derived] Fable’s $\Theta$ and $\Xi$ twins have local continuation through the critical line with a simple pole in $J^\flat/R^\flat$. Astra preserves all fixed nontrivial Dirichlet twist divisors in one assignment per pattern. | Find an arithmetic or conductor-uniform input that detects the reassigned primes and controls the genuine untwisted sum. [Gram bounds](pages/10-verified-building-blocks.md#b60-two-obstructions-to-target-3d) · [B44 residue](pages/10-verified-building-blocks.md#b61-the-residue-and-nodes-of-the-b44-control) · [Twins](pages/10-verified-building-blocks.md#b62-twin-systems-at-the-critical-line) |

[derived] [computed] The $d=1$ total-contact classification over $\mathbb C$ is complete for $N\ge6$. At $d=2$ the primitive reconstruction problem has 34,087 candidates. Untrimmed HMD fails over $\mathbb Q$. The tower-nine constant sandwich and the ERH-to-CM-surface bound have different premises. Smooth rational anticanonical pairs and smooth affine log-Kodaira-zero surfaces are covered pointwise. The two Bombieri–Lang premises together supply the full hypersurface conclusion. [Contact](pages/10-verified-building-blocks.md#b63-total-contact-at-level-seven) · [Expansion](pages/10-verified-building-blocks.md#b65-untrimmed-moments-and-degree-sensitive-expansion) · [Tower constant](pages/10-verified-building-blocks.md#b66-the-nine-tower-fueterpólya-constant) · [Torsion](pages/10-verified-building-blocks.md#b69-cm-surface-torsion-and-relative-class-numbers) · [Surfaces](pages/10-verified-building-blocks.md#b70-entire-curves-on-log-surfaces-of-dimension-two) · [Hyperedge](pages/10-verified-building-blocks.md#b72-the-two-source-bombierilang-hyperedge)

## Topic pages

| Page | Scope |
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
| [08 · Lean inventory](pages/08-lean-inventory.md) | Nine unary arrows, E08-Joint, the 33 generating components and the current Lean scope. |
| [08 · JoseBrox source audit](pages/08-josebrox-repo-audit.md) | November’s proof contracts, the CP-070 rank and digit tests, and the companion proofs. |
| [09 · Open problems queue](pages/09-open-problems-queue.md) | Active Wave 6 targets, completed reviews and earlier research questions. |
| [09 · Changelog](pages/09-changelog.md) | Four v8 contributions in ledger order, with full SHA-256 values and block IDs. |
| [10 · Verified building blocks](pages/10-verified-building-blocks.md) | B01–B128 with mathematical hypotheses, proof scope and sources. |
| [11 · Specification tests and proof attacks](pages/11-spec-tests-and-proof-attacks.md) | Reproducible adversarial controls and historical proof briefs. |
| [11 · Model strategy](pages/11-model-strategy.md) | Cross-family proof review, the four specification layers and evidence tags. |
| [12 · Stage-B plan review](pages/12-stage-b-plan-review.md) | Gate A and Gate B decisions, closed v8 reviews and all twelve Wave 6 briefs. |

## Curation and custody

[computed] Pass v8 ends at ledger row 65. The first 61 rows match the original 38,362 bytes at `497c5f1`. Rows 62–65 correspond to the Front 2 audit, CP-070 review, fifteen-file audit and Gate B #10. [Pass v8 changelog](pages/09-changelog.md#pass-v8--10-december-2026) · *Ledger rows* *(private archive)*

[read] The protocol defines the evidence tags, atomic curator lock and append-only receipt rules. [Protocol](PROTOCOL.md) · [Validator](tools/validate_wiki.py)
