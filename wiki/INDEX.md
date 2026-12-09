# Stage-B building and proving workbench

**Wiki v3 · Curated 2026-12-09T14:59:30+07:00 (Bangkok).** This pass integrates ten Wave 1/1B submissions, including Astra’s audit of Campaigns 01–04. Carbon’s later 05–08 submission is queued for v3.1. The 41 released Lean statements remain the specification. Their proof endpoints do not identify the hidden definition. [PLAN](../PLAN.md) · *Merge log* *(private archive)*

## Start here

1. [Stage-B plan review](pages/12-stage-b-plan-review.md) assesses how far each front advances the reconstruction, audits all eight Wave 2 prompts, and gives three local proof briefs.
2. [Verified building blocks](pages/10-verified-building-blocks.md) records B01–B27. B14–B17 cover horizontal multiplicity, B18–B22 cover specialization and the Frey denominator, and B23–B27 cover the Artin comparison. Each states its hypotheses, source and verification method.
3. [Ten tests and ranked proof attacks](pages/11-spec-tests-and-proof-attacks.md) tracks T01–T10, keeps the eight attack numbers stable, and ranks the remaining work after Wave 1B.
4. [Executive synthesis](pages/00-executive-synthesis.md) places these results alongside the candidate definitions and the investigators’ earlier credences.

## The three Wave 2 bottlenecks

| Priority | Established in Wave 1/1B | What a new proof must supply |
|---|---|---|
| 1 · Axiom D (#2) | [derived] The saturated Frey–Hecke map attains $\Delta(y)=\log(c/\operatorname{rad}(abc))$ on primitive rational triples with $16\mid abc$. On these triples $abc$, the independent Attack #2 estimate, and $m_f\ll_\varepsilon N^{2+\varepsilon}$ are equivalent. | Bound the denominator of the selected Hecke idempotent, starting at two. The 29 exact modular degrees include $m_f=128$ at level 510. [Carrier and zero waste](pages/10-verified-building-blocks.md#b21-the-saturated-freyhecke-carrier) · [Theorem 5.1](../attacks/wave-01/front2_fable.md#L202-L225) |
| 2 · Proposition H versus Theorem W (#1/#4) | [computed] The reported scalar bracket is about $[0.3857,0.4270]$. Its upper certificates use exact arithmetic and its LP lower endpoint uses a floating-point margin. At $k=20$, mass 556 attains the horizontal valuations, while the two vertical orders cost at least about $1.12\times10^{10}$ under that LP bound. | Produce an extra independent row at one marked point with all finite and archimedean costs charged on the same map. [Proposition H and U1–U3](../attacks/wave-01/front1_fable.md#L212-L258) · [Cubic control](../attacks/wave-01/webui_audit_01_04_astra.md#L39-L53) |
| 3 · Target-3C (#3/#5) | [derived] The two primitive $A_5$ pole patterns $\Theta,\Xi$ survive all 17 Hecke character tests. Varying the bulk in Target-3B gives no independent bound on the sign. | Use external multiplicity and a projected operator second moment to prove signed cancellation between distinct divisor indices. Apply the same proposed inequality to the totally real quintic and to I′, III and IV. [Hecke lattice](../attacks/wave-01/front3_fable.md#L60-L83) · [No-reduction theorem](../attacks/wave-01/front3_fable.md#L211-L226) · [Uniform target](../attacks/wave-01/front3_fable.md#L311-L331) |

[inferred] Attacks #6–#8 test three obligations outside those reductions. They ask for degeneration at the marked embedding, the marked orbit of the plane octic with $j=432/7$, and a CM-relative torsion bound strong enough to imply B11. [Open chasms](pages/07-open-problems-and-chasms.md) · [Eight proof attacks](pages/11-spec-tests-and-proof-attacks.md)

## Topic pages

| Page | Scope at v3 |
|---|---|
| [01 · Lean forensics catalog](pages/01-lean-forensics-catalog.md) | All 41 files, their released constants and the rational Szpiro clause used by the Frey comparison. |
| [02 · Hard filters and refutations](pages/02-hard-filters-refuted.md) | Mathematical counterexamples and the hypotheses they test. |
| [03 · Diophantine engine](pages/03-diophantine-engine.md) | One-point cutoff, relative discriminants and what the rational Frey specialization buys. |
| [04 · Cyclotomic jets and Habiro orders](pages/04-q-habiro-jets.md) | Pooled jets, mixed-prime Frobenius and the cost of horizontal multiplicity. |
| [04 · Candidate root theorems](pages/04-root-theorem-candidates.md) | The integral evaluation, its independent denominator, and a signed seesaw. |
| [05 · Bounded relations and logarithmic determinants](pages/05-bounded-relations-log.md) | The selected line, derived wild torsion, and the regulator coordinates retained by competing quotients. |
| [06 · Hyperbolicity and H″](pages/06-hyperbolicity-and-H2.md) | Marked projective and logarithmic degeneracy and the exceptional set. |
| [06 · Obstructions and counterexamples](pages/06-obstructions-and-counterexamples.md) | Scoped detector walls, the dyadic metric counterexample, the level-42 test and zero-slack bulk. |
| [07 · Artin and converse theorems](pages/07-artin-and-converse.md) | Inertia-fixed coefficients, pole patterns and the signed correlation estimate. |
| [07 · Open problems and chasms](pages/07-open-problems-and-chasms.md) | The next result needed from each shared attack. |
| [08 · JoseBrox source audit](pages/08-josebrox-repo-audit.md) | November’s proof contracts and the failed rank and volume transfers. |
| [09 · Open problems queue](pages/09-open-problems-queue.md) | Current priorities and the historical forensic queue. |

## Evidence and custody

An evidence tag applies to its paragraph or table row. **[read]** marks a declaration or reported statement. **[computed]** marks a finite check. **[derived]** marks a deduction under its stated hypotheses. **[inferred]** marks an interpretation and **[conjecture]** an open mechanism. The building blocks identify exact integer certificates, numerical approximations, Lean elaboration checks and literature inputs separately. Only mathematical contradictions, explicit counterexamples or proved obstructions eliminate a candidate. [Verification record](pages/10-verified-building-blocks.md#verification-boundary-for-b14-to-b27) · [PLAN](../PLAN.md#L3-L8)

## Contributing and curating

Submit a new Markdown file with the protocol frontmatter. Use a new entry to correct an earlier one.

```sh
python3 wiki/tools/submit_inbox.py --agent carbon-r3 --topic artin-sign contribution.md
```

The curator holds the atomic directory lock while installing pages, moving each submitted original to the archive and appending its receipt. Run `python3 wiki/tools/validate_wiki.py` after release. With SymPy, `--math` also runs the eight canonical attack checks, the arithmetic-framework checks and the elliptic quartic certificate. [Protocol](PROTOCOL.md) · [Submission guide](inbox/README.md) · [Inbox helper](tools/submit_inbox.py) · [Validator](tools/validate_wiki.py) · *Archived entries* *(private archive)* · *Merge log* *(private archive)*
