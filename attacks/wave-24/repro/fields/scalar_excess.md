# Scalar excess, minors and a prime-label family

T₀(u)=u and Tᵢ₊₁(u)=2^Tᵢ(u). For a reduced fraction z=A/H in (0,1) put B=H−A. On a triple of indexed slots, W consists of (AᵢHₖ−AₖHᵢ) times either Aₗ or Hₗ for each pair and remaining slot. P adjoins the six AᵢBₖHₗ for permutations of the slots. For a nonzero integer list let h be log(max absolute entry / positive gcd). Write gain = h(P)−h(W).

Use the same W and P and natural logs. Fix R(q)=T₃(12q+64), C(q)=(log R(q))/2, M=2^R(360). For m≥15 distinct reduced points zᵢ=Aᵢ/Hᵢ let Bᵢ=Hᵢ−Aᵢ, Lᵢ=log Hᵢ, ℒ the mean Lᵢ, σ_q the mean of s_q=log rad(ABH)−(1−1/q)log H, and G the mean gain over ordered distinct triples. On a uniformly random ordered sample of 15 distinct labels, let J be the expected log radical of the union of the 15 products ABH and O=15 mean(log rad(ABH))−J. For an individual sample use its own union radical, mean log height and mean gain of the five successive triples. Let W1 be the hypothesis s_q≥−C(q) at each rational for all integral q≥2. The population inequality to compare at m=M is

    O−15σ₃₆₀+5G ≤ C(360), or equivalently J ≥ (359/24)ℒ+5G−C(360).

A. For q′>360 write e=s_q′+C(q′). The comparison is equivalent to
    O+5G ≤ 15 mean(e)+(1/24−15/q′)ℒ+C(360)−15C(q′).
Under W1 at size M we have
    C(360)+15σ₃₆₀ ≥ (1/24−2^(−3995))ℒ > 0.
Indeed fewer than T²/2 points have H≤T for T≥1. Thus ℒ>(log M)/4>T₃(4384)/8. Take q′=2^4000, for which C(q′)<T₃(4004). Substitute e≥0 in the identity.

B. For zᵢ>zⱼ put Δ=AᵢHⱼ−AⱼHᵢ and g=gcd(AᵢHⱼ,AⱼHᵢ). Applying W1 at q′ to the reduced ratio (AⱼHᵢ/g)/(AᵢHⱼ/g) gives
    log rad(Δ/g) ≥ (1−1/q′)log(AᵢHⱼ/g)−log rad(AᵢAⱼHᵢHⱼ)−C(q′).
Writing sf(n)=log(n/rad n) yields
    sf(Δ/g) ≤ log rad(AᵢAⱼHᵢHⱼ)+(Lᵢ+Lⱼ)/q′+C(q′).
The same holds for the other two choices of coordinate pair with the corresponding gcd, reordering if necessary, by the minor identities. In a triple let d° be the gcd of the three absolute minors stripped of primes dividing any ABH of that triple. It divides each corresponding reduced minor. By divisibility monotonicity sf(d°) is bounded by the minimum of the nine right sides.

C. Assume only W1 at q′=5. Choose m distinct primes r>m, an integer K exceeding all of them, labels i=K+r, X=(∏r)^N with integral N≥7, and
    Aᵢ=iX+1, B=KX+1, Hᵢ=(i+K)X+2, ρ=Σ log r.
If 521 log(4K)≤C(360)/2+2.8ρ, then every ordered sample of 15 distinct labels has individual score (359/24)ℒ+5G−J at most C(360).

Indeed each triple of coordinates is primitive as any common divisor divides rX and is prime to X. W1 on 1/Aᵢ, 1/B and 2/Hᵢ in lowest terms shows that each of the 31 numbers c encountered has log rad(c)≥(4/5)log X−ρ−C(5)−log(3K)−1. Pairwise gcds divide nonzero coefficient determinants of magnitude ≤3K, since the r are distinct odd primes. The union log radical is at least the sum less all pairwise log gcds. Hence
    J ≥ 24.8 log X −31ρ−31C(5)−31−496 log(3K).
Also ℒ≤log X+log(4K). Each triple's W gcd is the gcd of its minors by primitivity of the remaining slot. All minors are (i−j)XB. The P gcd is divisible by B since every entry has this factor. Thus the finite contribution to gain is at most log(XK). At infinity the normalized W maximum is at least 1/(10K) by |zᵢ−zⱼ|=|i−j|XB/(HᵢHⱼ), and the normalized P maximum is at most one. This gives G≤log X+2 log(4K). Therefore
    score ≤ −(4.84N−31)ρ+31C(5)+31+521 log(4K),
which suffices since 31C(5)+31<C(360)/2.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING conclusions

The excess identity, determinant estimate and restricted prime-label inequality hold with the displayed hypotheses.

### CONDITIONAL inputs

The lower estimates use the specified scalar inequalities. The prime-label argument needs the size constraint and N ≥ 7.

### UNEXPLORED BRIDGE

Control the remaining squarefree overlap uniformly for arbitrary labels.

### NEGATIVE REGISTER

A restricted family cannot certify the entire population inequality.

### DO-NOT-REDO

Retain the same fifteen draws across all five gains.

```yaml
completion_record:
  version: 2
  proved: "The excess identity, determinant estimate and restricted prime-label inequality hold with the displayed hypotheses."
  open_assumptions: "The lower estimates use the specified scalar inequalities. The prime-label argument needs the size constraint and N ≥ 7."
  hunches: "Control the remaining squarefree overlap uniformly for arbitrary labels."
  refuted: "A restricted family cannot certify the entire population inequality."
  do_not_redo: "Retain the same fifteen draws across all five gains."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Control the remaining squarefree overlap uniformly for arbitrary labels."
  audit_needed: "Review any stronger conclusions separately."
  next_attack: "Control the remaining squarefree overlap uniformly for arbitrary labels."
  deliverables_sha256: {}
```

</details>
