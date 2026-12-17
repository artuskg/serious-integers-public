# Rate one and finite non-attainment

Consider four fixed sites over a characteristic-zero field. In $n$ copies, $N=2^n$, the coefficients at $x,y,x,y$ of the source are $(-1)^{x\cdot y}$ for binary words of length $n$. Apply four independent Laurent-polynomial maps to the sites, with output dimensions $A,B,A,B$. After summation every negative coefficient must vanish and the constant term at $i,j,h,l$ must equal $\delta_{ih}\delta_{jl}$. This is one unassisted block. The [definitions](Frozen.lean) require $n,A,B>0$ and take the supremum of $\log_2(AB)/(2n)$.

## Supremum

The [finite-jet proof](RateJets.lean) constructs $A=B=2^m$ at $n=m+k>0$ whenever $m<2^k$. For $k\ge5$ take $m=k^2$. The scores $k/(k+1)$ tend to one. Flattening on the first two sites against the last two gives $AB\le N^2$ because specialization cannot create a nonzero minor larger than the source rank. The corresponding theorems are `Jets.blocks`, `rate_one_charZero`, `rate_one` and `rate_rat`. In Lean the first general field parameter is in `Type`.

For orientation, the construction works with truncated polynomial identities. It builds square roots with constant term one, triangularizes the jets indexed by subsets, and reduces each triple of basis products to one character times a polynomial of degree at most $m$. Interpolation at $2^k$ distinct natural casts requires the strict inequality above. Walsh inversion separates the character labels. The opposite shifts on the two legs of a wire remove the terms above the desired leading coefficient. The source proves the coefficient tests on the entire output, allowing cancellation among summands.

## Every finite score is strictly smaller

**Paper corollary.** Over the Laurent-series field the same four maps satisfy the hypothesis of [Theorem 1.16 and Corollary 1.17(i)](../../fable52_w24_track2_dreaming_e5r7.md?plain=1#L199-L228). Indeed the Walsh matrix has $HH^{\mathsf T}=NI$, hence is invertible. The leading-coefficient test says the output is identity plus a multiple of the parameter with integral series coefficients. Thus $A+B\le N+1$. Integrality and the parity of $N$ give

$$
 AB\le\left\lfloor (N+1)^2/4\right\rfloor=N(N+2)/4<N^2
 \qquad(n\ge1).
$$

Consequently every finite score is strictly below one. The supremum is unattained. The general optimum for a specified copy count remains open. For example the ceiling is 2, 6 and 20 in the first three cases, and 72 in the fourth. The upper bound itself approaches score one. This argument is a corollary of the earlier [independent paper check](../../crossed_wires/audit.md). The included Lean theorem gives the supremum. It does not certify the stronger finite inequality.

The statement concerns neither direct sums nor catalytic assistance. A price functional needs its own hypotheses. Even product additivity, degeneration monotonicity and the value $5\ln(AB)$ on a block give only a lower bound $10\ln 2$ on the source. The weighted sum of logarithmic flattening ranks with weights 2, 1 and 3 on cuts $ab,ac,ad$ obeys those conditions and gives $11\ln2$ on the source, whose ranks are 4, 2 and 4. No price equality follows from this rate calculation.

<details>
<summary>Scope and verification record</summary>

### LOAD-BEARING conclusions

The characteristic-zero single-block supremum is one. The earlier sum bound on the two dimensions gives strict non-attainment on paper.

### UNRESOLVED questions

The optimal product for a general positive copy count remains unknown. The formal theorem proves the supremum.

### HUNCHES

None.

### NEGATIVE REGISTER

The stronger finite ceiling still permits scores approaching one. It cannot give a uniform constant gap.

### DO-NOT-REDO

Retain all four sites and require the leading coefficient identity after summation. A sum of blocks changes the problem.

```yaml
completion_record:
  proved: "The characteristic-zero single-block supremum is one. The earlier sum bound on the two dimensions gives strict non-attainment on paper."
  open_assumptions: "The optimal product for a general positive copy count remains unknown. The formal theorem proves the supremum."
  hunches: "none"
  refuted: "No new refutations"
  do_not_redo: "Retain all four sites and require the leading coefficient identity after summation. A sum of blocks changes the problem."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Source verification for wires/rate.md"
  audit_needed: "The optimal product for a general positive copy count remains unknown. The formal theorem proves the supremum."
  next_attack: "For any claimed optimum at a fixed copy count compare an explicit construction with the integer ceiling."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/wires/RateJets.lean 6b92429a77bc7c4924ddd4c0e42df43e4b1f47ff495360f3fec60a122a070ccd"
```

</details>
