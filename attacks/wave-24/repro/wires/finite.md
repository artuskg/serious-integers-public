# Two finite interpolation certificates

These checks concern asymmetric blocks and use a different construction from the rate theorem. [The verifier](check_minors.py) regenerates both integer systems, reduces modulo the checked prime 1,000,003 and duplicates a row in each system as a negative control. [Expected residues](check_minors.expected.txt) certify invertibility in characteristic zero. They do not constitute arrays of four rational maps or a formal proof of their existence.

Use $w_i^2=t+i^2$, $1\le i\le m$, with base point $O$ at $t=0,w_i=i$. Put $b=2^m$, $N=2^n$, $r=N/b=8$, $e=mb/2$, $g=1+(m-3)b/4$, $k=2r-m$, $q=N-e+g-1$ and $L=\operatorname{lcm}(1^2,\ldots,m^2)$. The sign cover has degree $b$, simple inertia of order two at the $m$ branch points and at infinity, giving this genus by Riemann–Hurwitz. Its $b/2$ points over infinity give a reduced divisor, whose multiple by $m$ is $E$ of degree $e$.

Use rows $(S,j)$ in binary-mask order then increasing positive $j$ satisfying $2j<k+|S|$. Columns are $\mu=1,\ldots,q$. The entry is the coefficient of $Z^{\mu-j}$ in $\prod_{i\in S}(1+4LZ/i^2)^{-1/2}$ and is zero when $\mu<j$. The degree-$a$ coefficient of one factor is $\binom{2a}a(-L/i^2)^a$. For the gap determinant take $k=0$ and $g$ columns. These rescalings of $1/\prod_{i\in S}w_i$ multiply rows and columns by nonzero factors.

| Copies | m | e | g | k | q | Main | Gap | Size |
|---|---|---|---|---|---|---|---|---|
| 8 | 5 | 80 | 17 | 11 | 192 | 404902 | 281911 | 159 × 32 |
| 9 | 6 | 192 | 49 | 10 | 368 | 856042 | 91046 | 271 × 64 |

## Paper bridge

Over $\mathbb Q((s))$ take the eight fibers $t=\gamma s$ for $1\le\gamma\le8$. Each splits into all sign choices because the square roots have constant terms $\pm i$. If a function in $L(E+qO)$ vanishes on all $N$ nodes, division by $\prod_\gamma(t-\gamma s)$ gives a function regular away from $O$ and vanishing to order at least $k$ at infinity. Project to a sign character $S$ and divide by $h_S=\prod_{i\in S}w_i$. The result is rational in $t$, regular also at the branch points by parity, with poles possible only at zero. Its terms in $t^{-j}$ for $2j<k+|S|$ must vanish. Its principal part at zero is the principal part at $O$ divided by $b h_S$, since the other sheets are regular. These are exactly the main matrix equations. The determinant kills that principal part and regularity forces the function to vanish. The same reasoning with $k=0$ excludes sole poles of orders 1 through $g$ at $O$. The gap theorem gives all larger orders.

It follows that node evaluations span the dual of $L(E+qO)$. In particular they extract the coefficient of $t^{-q}$ at $O$. Take the increasing list $\mu_i$ from 0 through $q$ excluding 1 through $g$ and their reflections $q-1$ through $q-g$. It has $N-e-g$ terms. Choose functions $F_u$ with sole pole of order $u$ at $O$ and leading coefficient one, using $F_0=1$. For $i\le h$, apply extraction to $h_S F_{\mu_i} F_{q-\mu_h}$. The result is zero if $i<h$ and $h_S(O)$ on the diagonal.

At the nodes, the Walsh transforms of the different $h_S$ have disjoint sign-coordinate support. On each such support put a single output label $S$ on the second leg and its normalized inverse Walsh coefficient divided by $h_S(O)$ on the fourth. This implements the diagonal label test. On the first and third legs use the displayed function values and put the extraction weights on one leg. Multiply the first leg for row $i$ by $s^{H\mu_i}$ and the third for column $h$ by $s^{-H\mu_h}$. All entries with $i>h$ acquire strictly positive valuation for sufficiently large integer $H$, since there are only finitely many. If the resulting maps have orders at least $-D$, truncation through $3D$ preserves every nonpositive output coefficient. Each omitted factor has order at least $3D+1$ and the other three lose at most $3D$. This gives rational Laurent polynomials. The finite tests check only the linear systems and dimensions underlying this argument.

<details>
<summary>Scope and verification record</summary>

### LOAD-BEARING conclusions

The two main determinants and two gap determinants are nonzero modulo 1000003, certifying invertibility over the rationals.

### UNRESOLVED questions

The passage to the two rational blocks uses the paper argument on the sign cover and series truncation.

### HUNCHES

None.

### NEGATIVE REGISTER

Duplicating a row kills each determinant. The dimension count alone cannot certify invertibility.

### DO-NOT-REDO

Check the gap matrix separately. Do not use an entrywise bound before summing the four-leg contributions.

```yaml
completion_record:
  proved: "The two main determinants and two gap determinants are nonzero modulo 1000003, certifying invertibility over the rationals."
  open_assumptions: "The passage to the two rational blocks uses the paper argument on the sign cover and series truncation."
  hunches: "none"
  refuted: "No new refutations"
  do_not_redo: "Check the gap matrix separately. Do not use an entrywise bound before summing the four-leg contributions."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Source verification for wires/finite.md"
  audit_needed: "The passage to the two rational blocks uses the paper argument on the sign cover and series truncation."
  next_attack: "Verify pole orders and coefficient extraction independently when changing the nodes."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/wires/check_minors.py 2795e9a84c4cddae5411d4ddb6fbf79bf90b0464330508947e9b792adf0d6378"
```

</details>
