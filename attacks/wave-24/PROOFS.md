# Proofs and exact checks

The files here reproduce mathematical sections of existing arguments. The review scopes below apply to paper proofs. As in the status table, the family counts refer to independent AI model families. [Research status](../../STATUS.md) records Lean verification separately.

## 1. LOAD-BEARING PROVED

### Crossed wires

[Independent audit, exact checks and qualifications](crossed_wires/audit.md) · [Rate and hypotheses](../wave-20/FIVE_BIN_FRONTIER.md?plain=1#L1123-L1137)

Run the six standard-library checks from `attacks/wave-24/crossed_wires/`. Start with the symbolic identities, the two exact members and descent.

```sh
python3 -B -O symbolic.py
python3 -B -O jets.py
python3 -B -O descent.py
python3 -B -O boundary.py
python3 -B -O earlier.py
python3 -B -O ordered.py
```

### Affine cubes and cubic characters

Each entry below has status `verified_2fam` `[theorem | independent_audit | class]`. The five text files preserve the reviewed proof spans byte for byte. The line numbers refer to those files. The stated scopes exclude the full sum-product and discrepancy problems.

| Proof | Reviewed scope | Record |
| --- | --- | --- |
| [Rare valuation tails](affine_cube_tails.txt) | (24), lines 1–104. The tower endpoint example remains unexecuted. | [CLM-W24-T37U24-001](../wave-20/FIVE_BIN_FRONTIER.md?plain=1#L981) |
| [Conditional row entropy](affine_cube_entropy.txt) | (J), lines 1–179. Last supports of size at most six, fixed coordinate assignments. The separate (H) is unused for (J). | [CLM-W24-T39UJ-001](../wave-20/FIVE_BIN_FRONTIER.md?plain=1#L997) |
| [Projected rational twists](cubic_projected_twists.txt) | (5), lines 1–83. The bias assumption remains a hypothesis. | [CLM-W24-T40V5-001](../wave-20/FIVE_BIN_FRONTIER.md?plain=1#L803) |
| [Sixth moment on lattice rows](cubic_sixth_moment.txt) | (M6) as stated on lines 68–72, with the proof on line 73. Fixed parameters and the stated loss. | [CLM-W24-T41VM6-001](../wave-20/FIVE_BIN_FRONTIER.md?plain=1#L819) |
| [Mixed Gram estimate](cubic_mixed_gram.txt) | (G) and the squared singular-value count, lines 54–75. Keep the order of the two lengths, polynomial scales, V₁ ≫ 1 and Q^Θ ≥ V₁ Q^δ for fixed δ > 0. | [CLM-W24-T42VG-001](../wave-20/FIVE_BIN_FRONTIER.md?plain=1#L835) |

[Shifted reciprocal counterexample to Row19.Supply](row19_supply.md) · [Conditional trimmed decoder](../lean_direct/Row19_GM_CellDecoder.lean#L188-L195). Supplying the trimmed data in general remains open.

### Embedded fields

[Embedded radical fields and class-group torsion](embedded_fields.txt) · [Audit of (2)–(30)](../wave-20/ACTIVE_ERRATA.md?plain=1#L627-L630)

The original `[unchecked]` labels are preserved. The subsequent paper review covers the fixed-base and conjugate-base counts through (30). The exact counts use ordinary ideal classes. The upper bounds using (1) remain conditional on the field-counting hypothesis, with ramification restricted at finite primes.

### Quadratic prime sums

[Effective construction of a common index](quadratic_prime_sums.txt) · [Paper review and qualifications](../wave-20/ACTIVE_ERRATA.md?plain=1#L665-L670)

## 2. CONDITIONAL / PARTIAL / NUMERIC

The field-counting input (1) remains open. The common-index algorithm is finite in principle. No execution of its full certificate is claimed.

T denotes the proof. Line numbers in the review notes refer to the linked text file.

### Qualifications from the paper review

- **`L556`** — "Mellin transform in (31)" should cite (4)/(33); (31) is only the kernel. Identity (40) itself is correct.
- **`L631`** — the lemma says "every c<C", but (10)–(11) at lines 154–176 were proved for 0<c<C. For c≤0 it follows from G_c ≥ G_c′ with any 0<c′<C. The theorem only uses (2).
- **`L1066`** — the heading says "conductor-only", but the bound depends on d, M and B through c and m₀, as line 1092 itself says.
- **`L869, 890, 959, 1014, 1092`** — "choose", "sufficiently large", "any integer" and "for example" must be read as least admissible values, and c, m₀ need a fixed selection rule, before N is a function of (d, M, B). This is a specification gap, not a mathematical one.
- **`L360–364`** — (26) is stated for all σ>1, while "the same argument" covers 1<σ≤3/2. For σ>3/2 the bound is trivial from ζ(3/2), and only 1<σ≤3/2 is used.
- **`L749–762, 1137`** — "finite, independently verifiable" holds only in principle. The table has N−m₀+1 rows with N≥2^n and n≥C_*/r₀; by hand (not executed), d=3 gives j₀=75 and C_* beyond 10^400. T disclaims practicality at line 45.
- **Exec status** — T contains no executed-computation claims; every computational statement is an existence-of-procedure claim, and none is presented as a run result.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

The [reciprocal example](row19_supply.md) concerns `Row19.Supply`. The [crossed-wire audit](crossed_wires/audit.md) gives the counterexamples to the proposed rate and the unrestricted exclusions.

## 5. DO-NOT-REDO & KILL CRITERIA

Keep the support bound in (J) and the bias hypothesis in (5). Recheck the estimates if either hypothesis changes.

The report digest uses 64 zeros in its own field. The record describes this republication.

```yaml
completion_record:
  proved: "Index of the audited paper proofs and finite checks listed in section 1. Each review applies only to the stated scope."
  open_assumptions: "The bounds using (1) require the field-counting hypothesis. The common-index certificate has no practical size guarantee."
  hunches: "none"
  refuted: "No new refutations"
  do_not_redo: "Do not extend (J) beyond six coordinates per last support or (5) beyond its bias hypotheses without another argument."
  gate_c_delta: "0/6 anchors, 0/41 files"
  research_leverage: "LOW — Publication of existing results with unchanged review scope."
  audit_needed: "Recheck the relevant proof if the hypotheses change."
  next_attack: "Separate exact fixed-copy rational realizability from the established asymptotic descent."
  deliverables_sha256:
    report: "attacks/wave-24/PROOFS.md 5dba843701b40f884ccbd038e824e9a843d92615a07841bf370f6b8ce4b8fef2"
    affine_cube_entropy: "attacks/wave-24/affine_cube_entropy.txt 348de8b2fa50d5aa953e4f028bc02b8880a6972b568927ccb3d7bf8424f1c5ea"
    affine_cube_tails: "attacks/wave-24/affine_cube_tails.txt 1962d6d207a35a65145190c33e57e9f847cfc2107154c3405049de8c24910aa5"
    audit: "attacks/wave-24/crossed_wires/audit.md 07200afd9e105d6ca7bcda83447e517f46dd0f2493670cc6ea021be5ef8154b9"
    cubic_mixed_gram: "attacks/wave-24/cubic_mixed_gram.txt ce24ccde0a7249647e0534b5e6e47ce537d6ed22ae14f629ffa355d4ae14c153"
    cubic_projected_twists: "attacks/wave-24/cubic_projected_twists.txt bcaea21a3483bc751fc054dea547989673934b4b95c66ffbaddbf03976dc012c"
    cubic_sixth_moment: "attacks/wave-24/cubic_sixth_moment.txt 61f14a5fd51d9226df0866aa437b6940b51ec256e939975081151bfda0693954"
    embedded_fields: "attacks/wave-24/embedded_fields.txt 48146a5a002e44d3647873bcb6970a1f906cc0b3854d122c5082a07b8e509b6f"
    quadratic_prime_sums: "attacks/wave-24/quadratic_prime_sums.txt 4c1d72a8e227c7bd828e3576a69254024e2874bcbe4bc8aaa833b9d3d33d5554"
    row19_supply: "attacks/wave-24/row19_supply.md fbf35cfecce87a9200eaae0a746fb49feac67bce3d78e324637adc8711660d78"
```
