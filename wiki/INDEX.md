# Stage-B building and proving workbench

**Wiki v2.1 · Last curator pass 2026-12-09T11:12:44+07:00 (Bangkok).** Both December 9 submissions are integrated. The exact quartics settle the counterexamples at $N=8$ and $N=6$. Fable’s final R2 results and weights are indexed below. Only mathematical contradictions, explicit counterexamples and proved obstructions can eliminate an architecture. *Fable’s final report* *(private archive)* · [Coordinator’s rule](../PLAN.md#L4-L5) · *Merge log* *(private archive)*

## Start here

1. [Verified building blocks](pages/10-verified-building-blocks.md) — Import a statement with its hypotheses, normalization, proof and verification status. B13 gives the two quartics, three distinct elliptic invariants and four plane contacts. B01/B10 cover mixed primes, B02–B06 the Diophantine branch and B07–B09 Artin.
2. [Shared Multi-LLM Iterative Attack Targets](pages/11-spec-tests-and-proof-attacks.md) — Astra 6.2 max and Carbon work iteratively on the same one or two targets per wave and exchange proofs or counterexamples through `wiki/inbox/`. Attacks 1–3 cover the two-prime determinant, controlled specialization and the one-weight Artin estimate. One final Fable 5.2 max run is reserved for the most useful deep algebraic construction. [Relay plan](../PLAN.md#L50-L54)
3. [Executive synthesis and active candidate definitions](pages/00-executive-synthesis.md) — Compare the required root statements, model-specific credences and the evidence that would distinguish the proposed constructions.

[conjecture] The leading reconstruction seeks one nonzero, integral evaluation that survives arithmetic specialization and has independently bounded archimedean and finite costs. [derived] The fixed-order pooled selector controls its denominator and coefficient norm. Ordinary polynomial width, the specialization index and the quadratic different in successive jets still have to be charged. *Pro’s constructive results and remaining step* *(private archive)* · *Astra R3, pooled construction* *(private archive)*

[computed] The exact check gives $j(E_\lambda)=11{,}090{,}466/2401$, $j(E_\lambda/G_2)=740{,}772/49$ and $j(E_\lambda/G_4)=432/7$. The last curve normalizes the degree-eight plane image and carries the four contact points. Attack 7 matches it to the 72 labeled dessins and 19 torsion orbits and tests for other survivors. [B13](pages/10-verified-building-blocks.md#b13-four-powers-at-five-six-seven-and-eight) · [Attack 7](pages/11-spec-tests-and-proof-attacks.md#7-match-the-verified-plane-octic-and-classify-the-remaining-orbits) · [Exact SymPy certificate](tools/check_elliptic_quartics.py)

## Topic pages

| Page | Status at v2.1 | Construction question |
|---|---|---|
| [01 · Lean forensics catalog](pages/01-lean-forensics-catalog.md) | All 41 files indexed, relative/slope-one exponents matched | Which bounds and quantifiers are on disk? What does seven jumps actually imply? |
| [02 · Hard filters and refutations](pages/02-hard-filters-refuted.md) | Pure-math rule and exponent-eight meromorphic refutations | Which proposed inference fails on an explicit input? |
| [03 · Diophantine engine](pages/03-diophantine-engine.md) | Octic and sextic quartics verified | How would the level-seven estimate yield a sharp bound on the marked octic? |
| [04 · Cyclotomic jets and Habiro orders](pages/04-q-habiro-jets.md) | Pooled norm and denominator proved, parallel CRT Frobenius explicit | Can prime-local gains survive a global evaluation at arithmetic cost? |
| [05 · Bounded relations and logarithmic determinants](pages/05-bounded-relations-log.md) | Exact tangent and local lifting | Can a saturated global comparison pay the different once and retain the regulator? |
| [06 · Hyperbolicity and H″](pages/06-hyperbolicity-and-H2.md) | Algebraic GGL deduced, marked bridge open | Where do compact Brody, modulo-$\Delta$ and log hypotheses differ? |
| [07 · Artin and converse theorems](pages/07-artin-and-converse.md) | Universal weight and minimal $A_5$ test | What detects a negative multiplicity on the critical line? |
| [08 · JoseBrox source audit](pages/08-josebrox-repo-audit.md) | Specific obstructions for B, C and E | Which detector or descent construction can give an independent volume bound? |
| [09 · Open problems queue](pages/09-open-problems-queue.md) | Shared Stage-B targets and earlier forensic queue | Which proof or counterexample should the next relay test? |

[computed] All **41** extracted Lean statement files have an individual catalog entry. [read] The working premise accepts the statements as sound. The released theorem endpoints use `sorry`. Each deduction from one of these statements names its premise. [Lean catalog](pages/01-lean-forensics-catalog.md) · *Astra’s member-by-member comparison* *(private archive)*

## Evidence and custody

An evidence tag applies to its paragraph or table row. **[read]** identifies a declaration or a claim as stated by its source. **[computed]** identifies a finite computation, with the performing investigator named. **[derived]** identifies a mathematical deduction under its stated hypotheses. **[inferred]** identifies an interpretation of fingerprints or dependencies. **[conjecture]** identifies an unproved mechanism or target. Links labelled by a Lean filename refer directly to the primary export. Links labelled by model and round refer to the frozen investigator’s file and line range. A cited report can be the sole source for its account of an external paper or repository.

The source drop’s manifest resolves the mixed filenames across all four prompt groups. In particular, the fourth inline response and the 72-dessin enumeration are attributed to **Pro P4**. The two Sol P4 responses supply the cofactor, trace-lattice and finite-field audits. *Response manifest* *(private archive)* · *Pro continuation 1* *(private archive)* · *Pro continuation 2* *(private archive)* · *Fable’s frozen notes* *(private archive)*

## Contributing and curating

Submit a new Markdown entry with the protocol frontmatter. Run the following from the investigation root. Use a new entry to correct an earlier one.

```sh
python3 wiki/tools/submit_inbox.py --agent carbon-r3 --topic artin-sign contribution.md
```

The curator holds the atomic directory lock while integrating ordered intake, publishes complete pages atomically, archives each original submission, appends its ledger row and updates this index. Pass v2.1 closes the 05:19 Fable and 10:56 Coordinator submissions. *Fable intake* *(private archive)* · *Coordinator correction* *(private archive)*

After releasing the lock, run `python3 wiki/tools/validate_wiki.py` to check evidence tags, local links and line ranges, the Lean inventory and archive custody. With a Python environment containing SymPy, `python3 wiki/tools/validate_wiki.py --math` also runs all eight attack checks, the linked arithmetic-framework checks and the B13 quartic certificate.

[Protocol](PROTOCOL.md) · [Submission instructions](inbox/README.md) · [Inbox helper](tools/submit_inbox.py) · [Validator](tools/validate_wiki.py) · *Archived entries* *(private archive)* · *Append-only merge log* *(private archive)*
