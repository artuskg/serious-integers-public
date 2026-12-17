# Averaged projective gains and a one-bit test

T₀(x)=x,Tᵢ₊₁(x)=2^Tᵢ(x), R=T₃(4384), m=2^R, C=½ log R. Use any m distinct reduced z_i=A_i/H_i in (0,1), B_i=H_i−A_i. Draw one uniform ordered injection of 15 labels in five triples. Write L_i=log H_i, ℒ its population mean, ρ=mean log rad(A_iB_iH_i), J=expected log radical on the product across the 15 draws, O=15ρ−J. Radical counts each prime once. For a triple use the six entries W given by each signed minor of X_i=(A_i,H_i) times either remaining coordinate. P augments W with the six A_i B_j H_k in all orders. Put h=log(max absolute entry / positive gcd), g=h(P)−h(W), G the mean g on distinct triples. Let S=(359/360)Σ L_i+Σ g−log radical of the union. Then
 F=E S=(359/24)ℒ+5G−J.
The original target is F≤C. We give two estimates and disprove a clipped version.

## Five forms

 Set Δ=2ℒ−G. Write D_ij for absolute minors, d for their gcd on a triple, b_I the product over columns A,B,H of their gcds on I. For sorted values x<y<z let w_ij=−log|z_i−z_j|, w₀ their minimum. Normalizing by the product of heights gives maxima z−x and z(1−x). Primitivity gives gcd W=d. At primes of d all points have the same projective reduction. Only at 0,1,∞ can a prime divide P, with minimum valuation exactly that in the vanishing column, by permuting A_iB_jH_k. Thus gcd P=b_123 and
 g=w₀+log(z(1−x))+log(d/b_123),
 δ_ij=L_i+L_j−g=log(D_ij/d)+w_ij−w₀−log(z(1−x))+log b_123≥0.
For an ordered triple a,b,i we have Eδ_ab=Δ, E|L_a−L_b|≤2Δ by differencing. Also
 E[w_ab−w₀−log(z(1−x))+log b_ab]≤Δ.
Indeed at each prime and depth partition by equality on the projective line mod p^k, equivalent to divisibility of the minor. A class of n points contributes pair and triple probabilities a₂=(n)₂/(m)₂, a₃=(n)₃/(m)₃ by falling factorials. At 0,1,∞ the local part of δ pays a₂ log p and elsewhere (a₂−a₃)log p. Boundary status is tested at each depth.
For Q in A,B,H take g_Q=gcd(Q_a,Q_b), (u_Q,v_Q)=(Q_a,Q_b)/g_Q, h_Q=log max(u_Q,v_Q). Then EΣ h_Q≥3ℒ−2Δ−log 2. Indeed before gcd removal H gives max(L_a,L_b), A and B each at least min(L_a,L_b) plus log max(z_a,z_b) and log(1−min(z_a,z_b)) respectively. The product inside the two latter logs is at least z(1−x)exp(−(w_ab−w₀))/2. Only one endpoint can be missing. Use z/max(z_a,z_b)≤1+(z−x)/|z_a−z_b| or reflect. Subtract log b_ab and use both expectations.
Use the first two slots for a,b. For each i in slots 3 to 7 take
 (s_i,t_i,c_i)=sign([a,b])([i,b],[a,i],[a,b])/gcd(D_ib,D_ai,D_ab)
with brackets signed minors. Thus c_i X_i=s_i X_a+t_i X_b, E log c_i≤Δ. The five forms l_i=s_i U+t_i V are pairwise nonproportional. Since g_Q l_i(u_Q,v_Q)=c_i Q_i, a prime of this value absent from Q_i divides c_i. Define
 Z=E Σ_Q [(7/12)h_Q−(1/5)Σ_{i=3}^7 log rad |l_i(u_Q,v_Q)|]
using the same slots in all columns. Coprimality gives
 ρ≥(7/4)ℒ−(25/6)Δ−(7/12)log 2−Z.
At a prime let n_Q count hits in column Q, n=Σ n_Q. Then n(n−1)≤3Σ n_Q(n_Q−1)+2n. Loss on k positive hits is k−1≤binom(k,2), so all 105 pairs cost O≤315Δ+210ρ/(m−1). Thus F≤(599/24)ℒ+310Δ−(15−210/(m−1))ρ. Substitution at m≥8821 gives the bound
 F≤−5ℒ/4+(745/2)Δ+7+15 max(0,Z).

## Conditioning on one bit

Let K count even denominators in the 15 draws. The bound E[(E[S|K])₊]≤C fails even if K is replaced by the bit {K=15}. We obtain an unbounded positive clipped mean even as F tends to minus infinity.
Take h=27 or 28. Use the even labels j=0,2,…,2(h−1) and the m−h labels j=11+8l, 0≤l<m−h. Put
 A*=(5T+1)², X=T²+4T+1, L(j)=A*+(j−4)X=(j+21)T²+(4j−6)T+j−3.
Take large T divisible by 8 and all primes ≤m, with 5T+1 divisible by every prime m<p≤8m. Use (A_j,B_j,H_j)=(L(j),L(j+4),2L(j+2))/g_j with g_j=1 for even j, 4 otherwise. At 2 the raw valuations are 0,0,1 for even, at least 3, exactly 2, exactly 2 for odd. At odd primes a common factor divides X and A* but 25X≡6 mod (5T+1) and 3 does not divide X. Every prime ≤8m avoids X. Absolute minors are 4|j−k|X²/(g_jg_k), and every prime of X misses every coordinate. Every prime of a label difference is ≤m or hits L(4). Thus the part of every minor outside the full population support and primes ≤m equals X². Limiting ratios (j+21)/(2(j+23)) are distinct and interior. Each height is Y+O_m(1), each gain 2Y+O_m(1), Y=2 log T.
Distinct forms have no common root. Discriminant 12(j−4)(j−6) vanishes only at 4,6. Use 5T+1 and 3T+1 instead for these two since L(6)=3(3T+1)². For b polynomials freeze all prime valuations at progression primes, contents, Bezout constants, leading coefficients, discriminants and primes through P>4b by refining through a legal T₀ avoiding zeros. On T=T₀+Qt for t=1,…,Z' the values have size ≤c Z'². Elsewhere at most two roots per polynomial mod p² occur, so lost fraction ≤2bΣ_{n>P}n^(−2)+2b π(√c Z')/Z' with π counting primes. Infinitely many choices remain. Off the fixed primes supports are disjoint and squarefree. Distinct used forms thus cost Y each except 4,6 at Y/2, up to O_m(1). Every singleton has log radical ≥2Y−O_m(1).
For p_r(n,k)=1−binom(n−r,k)/binom(n,k) with impossible numerator zero, set W(n,k)=2p₁+2p₂+(n−3)p₃. In the even block two forms occur once, two twice and h−2 three times with two discounts among the latter. Odd triples share no forms. Thus
 E[S|K=k]/Y=599/24−W(h,k)−3(15−k)+O_m(1/Y).
The coefficient increases weakly in k by adding one letter. It is −12353/5400 at (27,14), 133/4680 at (27,15) and −29/56 at (28,15). Unconditionally the union coefficient is at least 45(m−h)/m. For h=27 the clipped mean with either conditioning is therefore binom(27,15)/binom(m,15) times (133/4680)Y plus O_m(1). The population size is fixed throughout.

## A moving configuration

In this section R denotes a matrix and h its second row. For any nonsingular integer matrix R with gcd of all entries one, choose primitive integral directions v_i with Rv_i=k_i X_i (column notation), k_i>0. Denote its rows by a,h, and b=h−a. For Q=a,b,h let Q' be its primitive part. Put
 α=Σ_Q log ||Q'||∞, t=mean log(2||v_i||∞), κ=mean log k_i,
 B=mean over distinct pairs of log |det(v_i,v_j)|,
 Z_R=α−mean_i Σ_Q log rad |Q'v_i|, λ=15−210/(m−1).
We have ℒ+G≤α+3t and J≥λ(α−Z_R−3κ)−945B.
Indeed column scaling preserves the two list heights. The three pairwise coprime row contents have product dividing det R, hence every raw minor, and divide the added products jointly. The maximum in P is an added product. Thus h(P)≤α+Σ_triple log(2||v_i||∞). W contains a nonzero multiple of each primitive pair, so h(W)≥max_triple L_i. For J mark only primes of Q'v_i missing from k_i. They hit the true coordinate so marks at one label are disjoint. Mean marked cost ρ'≥α−Z_R−3κ. Two marks in the same row at one prime force p|det(v_i,v_j) since the primitive row has a kernel line. The hit inequality of (a) bounds the loss by 105·3·3 B+210ρ'/(m−1) over all pairs. The union contains every marked prime.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING conclusions

The five-form and moving configuration bounds retain simultaneous labels. The one-bit family has unbounded positive clipping at the fixed population size.

### CONDITIONAL inputs

The signed comparison for unrestricted populations remains open.

### UNEXPLORED BRIDGE

Charge common outside divisors at the actual union radical.

### NEGATIVE REGISTER

Clipping can grow even when the signed mean tends to minus infinity.

### DO-NOT-REDO

Do not replace the signed expectation by conditional positive parts.

```yaml
completion_record:
  version: 2
  proved: "The five-form and moving configuration bounds retain simultaneous labels. The one-bit family has unbounded positive clipping at the fixed population size."
  open_assumptions: "The signed comparison for unrestricted populations remains open."
  hunches: "Charge common outside divisors at the actual union radical."
  refuted: "Clipping can grow even when the signed mean tends to minus infinity."
  do_not_redo: "Do not replace the signed expectation by conditional positive parts."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Charge common outside divisors at the actual union radical."
  audit_needed: "Independent review for any extension of this scope."
  next_attack: "Charge common outside divisors at the actual union radical."
  deliverables_sha256: {}
```

</details>
