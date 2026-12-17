# Lower bounds for two cubic grid sizes

For a finite set in $(0,1)\cap\mathbf Q$, take 15 slots in five ordered triples. Within each triple require only that its three entries are not all equal. Repetition between blocks is free. Write $z=A/H$ reduced and $B=H-A$. For a triple let $W$ list each pair minor $A_iH_j-A_jH_i$ multiplied by either remaining coordinate $A_k,H_k$. Let $P$ augment $W$ by all six $A_i B_j H_k$ for distinct indices. For a nonzero integer list define $h$ to be the natural log of its maximum absolute entry divided by its positive gcd, with the division inside the log. Define $b_4$ as the supremum of set sizes on which every admissible tuple satisfies
$$
(359/360)\sum\log H+\sum_{\rm triples}(h(P)-h(W))-\log\operatorname{rad}\Big(\prod ABH\Big)>-320.
$$

**Abstract sets.** Partition the first 51 primes through 233 into groups of 25 and 26. Form one integer from each group with all exponents positive and log at most 2496. Use the smaller as $A$ and the larger as $H$. Unique factorization and unequal group sizes recover the data. The log of the product of the primes is below 216 and $\log233<6$. Beyond these primes pay at most the product of the $B$ entries, each smaller than $H$. Since $h(P)\ge h(W)$ the score exceeds $-216-15\cdot2496/360=-320$. A simplex $\sum u_p\log p\le2340$, $u_p\ge0$ maps by flooring then adding one to valid exponents. Each preimage has volume at most one. Multiplying both volumes and applying arithmetic-geometric mean to the prime logarithms gives
$$
 b_4\ge {51\choose25}(2340\cdot51/216)^{51}/(25!\,26!)>28\cdot10^{101}.
$$

**Actual sets.** For squarefree support $s$, put $K=\lfloor s^{1/4}\rfloor$. Take every nonzero integral trace-zero generator in every cubic field with absolute discriminant $D$ supported on $s$ and generator length at most $3D^{1/4}$, counting both complex embeddings. For polynomial $x^3-ax-b$ with $a\ne0$, project $v=27b^2/(4a^3)$ to $z=v,1/v,v/(v-1)$ according as $0<v<1$, $v>1$, $v<0$. Let $e_4$ be the supremum of distinct projected counts in a single bin $[i/K,(i+1)/K)$ on a single support. No minimal generator choice is imposed.

Set $M=2\prod_{p\le43}p$, $X=1+Mk$ and $l_i=X+iM$ for $0\le i\le30$. They are pairwise coprime and prime to 6. Choose them all squarefree arbitrarily far out. Indeed for integers $Y\ge\max(31,3\cdot124^2 M)$ and $Y\le k<2Y$ a prime $p>43$ excludes at most $Y/p^2+1$ choices per factor and $l_i\le3MY$. The excluded proportion is at most $31/43+31\sqrt{3M/Y}<1$.

Use nonzero signed words $\sigma_i\in\{-1,0,1\}$ annihilating powers $i^h$ for $0\le h\le3$, with constant power 1. Identify opposite words. Take products $u,w$ over positive and negative slots respectively, $T=uw$ and $s=3\prod l_i$. With real roots $\alpha^3=u^2w$, $\gamma^3=uw^2$, $\alpha\gamma=T$, the integral generator $\alpha+\gamma$ has
$$
a=3T,\quad b=T(u+w),\quad 4a^3-27b^2=-27T^2(u-w)^2,\qquad z=4T/(u+w)^2 .
$$
Each prime of $T$ gives total tame ramification by one of the two Eisenstein cubics. No other prime outside 3 ramifies by the defining polynomial. The sum has trace zero and is positive, so generates the same cubic field. We have $T^2\mid D$ and the squared length is $3T((u/w)^{1/3}+(w/u)^{1/3})\le9T$ once $1/2\le u/w\le2$.

For $X\ge(2^{14}(30M)^8)^4$, Taylor expansion with the integral remainder gives $|\log(u/w)|\le(31/4)(30M/X)^4<1/2$. Thus $1-z=\tanh^2(\log(u/w)/2)\le16(30M)^8/X^8$. Since $K<2^9 X^{31/4}$ we have $K(1-z)\le1/2$. All values lie in the last bin and different sign classes give different ratios up to inversion by coprimality. Values approach 1 strictly from below, so arbitrarily many such sets can be made pairwise disjoint.

Run `python3 -IBS check_grids.py` in this directory. The count is half the nonzero contribution to the constant coefficient, i.e. $(\operatorname{CT}\prod_i(1+Z^{v_i}+Z^{-v_i})-1)/2$, where $v_i=(1,i,i^2,i^3)$. The program centers the indices and joins the two parities. On the opposite parity $p$, the polynomial $\prod_{\ell<h}(x-p-2\ell)$ is divisible by $2^h h!$ at every index. Hence cancellation forces the congruences used to skip impossible matches. Each moment total is smaller in absolute value than the packing radix, so successive reduction detects exactly zero. Counts up to sign for $8r-1$ indices and $r=1,2,3,4$ moments are $196,24817,347667,788290$. This yields $e_4\ge788290$.

**One polynomial on several grids.** If a polynomial vanishes on all admissible tuples of a $k$-set, multiply by the product over triples of the first coordinate minus the second. The resulting polynomial vanishes on the full grid at a cost of at most one individual degree per variable. Interpolation rules out a nonzero original polynomial of individual degrees below $k-1$. A product of three Lagrange indicators for one fixed point on the first triple attains $k-1$. Now start with all polynomials of individual degrees at most 788288. While the current kernel is nonzero choose a member and a fresh disjoint 788290-set. A distinguishing tuple exists by interpolation. Enlarge its entries to 15 distinct elements of that set and impose all admissible evaluations there. Dimension drops at least once each time. After at most $788289^{15}$ steps the common kernel vanishes. These are disjoint subsets of actual bins. The full bins need not have size 15.

### Scope of the independent paper review

The review confirms the strict abstract lower bound, the construction with $e_4\ge C_4$, the exact parity algorithm, and the joint degree obstruction $C_4-1$. Here $C_4$ counts the nonzero 31-position words annihilating the first four moments, modulo simultaneous sign. The review established $C_4\ge16$ by hand. A finite family of **chosen** disjoint 15-point subsets suffices, since each new subset removes at least one dimension of the current kernel. Arbitrary disjoint subsets need not do so.

The numerical substitution $C_4=788290$ in the proof above comes from the [separate finite calculation](check_grids.py). Two implementations returned 196, 24817, 347667 and 788290 for orders 1–4. The paper review did not execute them. Repetition between triples is allowed. Within a triple, two equal entries and a third different entry still leave a nonzero minor. Three equal entries are excluded.

### LOAD-BEARING conclusions

Independent paper review covers the abstract bound and symbolic implications. The finite count is separate.

### UNRESOLVED questions

The uniform upper estimate remains open. The numerical substitution has separate computational evidence.

### HUNCHES

None.

### NEGATIVE REGISTER

For seven terms starting at 100001 with step 210 only 16 of 196 balanced sign classes hit the last bin.

### DO-NOT-REDO

Keep the asymptotic scale guard. Never sum different supports to form a single bin.

```yaml
completion_record:
  proved: "Independent paper review covers the abstract bound and symbolic implications. The finite count is separate."
  open_assumptions: "The uniform upper estimate remains open. The numerical substitution has separate computational evidence."
  hunches: "none"
  refuted: "For seven terms starting at 100001 with step 210 only 16 of 196 balanced sign classes hit the last bin."
  do_not_redo: "Keep the asymptotic scale guard. Never sum different supports to form a single bin."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Intrinsic lower bounds for cubic support grids"
  audit_needed: "The uniform upper estimate remains open. The numerical substitution has separate computational evidence."
  next_attack: "Bound the distinct directions in each bin uniformly for large support."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/fields/check_grids.py 51209d94b53e1384e35085974eccbcdacd8c5d6d6d650359f2956afaaf85286a"
```
