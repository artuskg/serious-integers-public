# What was verified for cubic 2-torsion

[Theorem 1](manuscript.md?plain=1#L1-L7) bounds the number of ordinary ideal classes killed by 2, including the identity, in the maximal order of **every cubic number field**. With $D$ the absolute field discriminant, the bound is

$$
|\mathrm{Cl}(\mathcal O_F)[2]|\le 2^{2^{700000}}D^{137/500},\qquad 137/500=0.274.
$$

**Three-family paper review.** The count includes the originating family and two independent readings. Both readers examined the same text before comparing findings. Neither found a failing step in the theorem. The proof has no Lean formalization and has not undergone human peer review. Specialist review remains welcome. We make no claim of priority.

| Manuscript lines | Scope of the finding |
| --- | --- |
| [1–277](manuscript.md?plain=1#L1-L277) | The pointwise theorem passed the two independent paper checks. The argument uses ordinary classes, prime ideals in the maximal order, local field theory, the elliptic curve group law and Mordell–Weil over the rationals. |
| [279–298](manuscript.md?plain=1#L279-L298) | **Qualified comparison.** The algebra and the numerical checks agree on the cited formula. The independent readings did not verify the external source, and one reproduced only eight significant digits. The theorem does not depend on this comparison. |
| [300](manuscript.md?plain=1#L300) | Both readings support this sketch about the limiting exponent of this argument when the extra dyadic precision is removed. It supplies neither a lower bound nor an optimality claim. |

The audited excerpt spans lines 1–307, with SHA-256 `7cf117dac15f1a231d36e082cd360dc8080d57f4b5ceaf15487f12e65872c2b9` including the final LF. The [line-by-line notes](review.md), later scope record and programs are supplementary material.

## Where the exponent comes from

The crucial saving occurs in [Lemmas 5–7](manuscript.md?plain=1#L92-L134). Once the local root label is fixed, the first $m_2$ bits of the abscissa are already determined. The partition pays for $t+2$ additional bits and the odd part of the ordinate modulo four. Two points in the same part then force a pole of order at least $2(t+1)$ in the abscissa of their difference. This extra separation reduces the number of points the spherical bound permits.

The reviews followed the same witness through the partition and the height argument. The rank estimate needs only an injection. The difference point may be rational, so the finite-place calculation must retain its poles. All points in one part use common labels and one embedding. The uniform height estimate and dimension bound carry through the thresholds, including equality.

For $U=\log_2 D\ge 2^{650000}$, the [last count](manuscript.md?plain=1#L243-L277) gives

$$
\frac{\log_2 h_2}{U}\le \frac{3670619/18874368}{3549/5000}
= \frac{2294136875}{8373141504}<\frac{137}{500}.
$$

Below that threshold the elementary [packing estimate](manuscript.md?plain=1#L28-L34) $h_2\le729D$ suffices. The explicit constant is astronomically large. Comparing exponents gives **no effective crossover** with the earlier bound.

## Sources and reproduction

A separate bibliographic check located Theorems 1.1 and 5.1 and §5.1, equation (4), in [Bhargava et al., arXiv:1701.02458v1](https://arxiv.org/abs/1701.02458v1), pp. 1 and 7–8. The rank factor uses natural logarithms. Conversion to base two gives the cubic exponent approximately $0.278433742656+\varepsilon$ for fixed $\varepsilon>0$. The check covered the formulas, without re-proving the cited results. The [journal PDF](https://doi.org/10.1090/jams/945) returned HTTP 403 and the typeset formulas remain unchecked. [Bonolis, Theorem 1.1](https://arxiv.org/abs/2511.21899v3) assumes degree at least five.

Follow the [offline instructions](environment.txt). Compare [arithmetic output](expected.txt) and [boundary examples](edges.expected.txt) including the exit codes. The two deliberate changes to the budget must each exit 1 with `nonpositive exponent margin`. The scripts check exact identities, finite examples and numerical margins. The universal steps require the paper argument.

<details>
<summary>Scope and verification record</summary>

### LOAD-BEARING conclusions

Theorem 1 passed paper review in the stated field and class group.

### UNRESOLVED questions

Human review, formal verification and the journal formula comparison remain open.

### HUNCHES

None.

### NEGATIVE REGISTER

Charging twice for the dyadic digits or reducing the target to 0.27398759 exhausts this budget.

### DO-NOT-REDO

Do not transfer the exponent to narrow classes or the diagnostic to an optimality claim.

```yaml
completion_record:
  schema: v2
  exec: false
  proved: "Three-family paper review supports Theorem 1 through line 277."
  open_assumptions: "The numerical literature comparison remains qualified. Independent human review is pending."
  hunches: []
  refuted: "The doubled and reduced-target budgets both fail."
  do_not_redo: "Keep the narrow class group outside this statement."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Dyadic separation for ordinary classes in all cubic fields"
  audit_needed: "Specialist review of the local partitions and finite-dimensional packing estimate."
  next_attack: "Check the journal version of the benchmark formula."
  deliverables_sha256:
    manuscript: "manuscript.md 0cb56e68b24c97be998941cf9d8d3efe6bfe51de30278df725802ef695040128"
```

</details>
