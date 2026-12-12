# Wave 20 · Astra 6.3 · What would actually descend?

**Frozen basis:** `cc78e1d699971d27f7dd31539462ffdea87bb200` · 12 December 2026 · Lane 2.
**Decision:** 45% short integral Hecke relations, 35% arithmetic zero separation,
10% one cross-cluster transfer, 10% verification. **Flagship: short Hecke frames.**
I would fund a test of *which directions* survive an integral size cutoff, not another asymptotic power.
The first calculation below guarantees many cheap directions but deliberately does not claim the last one.
**Universal score: 0/6.** H4 is specified, not run. Nothing here identifies an unpublished proof.

Evidence boundary: the four named state pages and lines 1–45 of the seven named W19 reports at the pin.
Archive descriptions and matching of the 41 files are inherited, not a fresh TAR audit.
No other council answer, sealed output or proof-assistant build entered this assessment.
References below use `S` = `STATUS.md`, `L` = `STRENGTH_LEDGER.md`,
`E` and `O` = wiki pages `00-executive-synthesis` and `07-open-problems-and-chasms`.
Report names abbreviate `attacks/wave-19/astra_w19_*.md`; line numbers refer to the frozen tree.

## 1 · Stop list, with reopening conditions

1. **First global power of the ternary Jacobian, [4,16].** Sixteen already supplies simultaneous
   gluing. Replacing it by four would not compare *different* fibres against truncated bad support.
   Reopen for a moving-family intersection formula, not another chart on one Jacobian.
2. **Diagonal K3 floor [1/4,3/8].** The open-chart endpoint and a positive lower floor already
   separate this case from abelian stabilization. The upper endpoint is inherited from the brief,
   not an independent global proof. Reopen if a boundary calculation transfers to a global GEOM predicate.
3. **Largest abelian-surface onset [6,229].** Eventual vanishing and the principally polarized
   denominator 720 already separate onset from integrality. Neither number bounds canonical heights
   of generators, counts points, or gives a mixed period-domain estimate. Keep the examples as controls.
4. **One more free leaf, 21 to 20.** The wiki snapshot says 22/28; Frontier 14 and the blind twin
   say 21/28 after free `EffectiveFaltingsCosets`. Neither is a count of independent axioms.
   Reopen for a new cross-cluster estimate or a printed-budget transfer, not the score alone.
5. **More formal Artin compensation vectors.** The quantifiers already include every positive
   base multiplicity and pole depth in the tested perfect groups. A new cone table observes no
   arithmetic coincidence. Reopen only for constraints proved on the actual Euler products.

Basis: `higher_dim_aDg_ek_independence_and_k3_floor:5–12,22–26`,
`cluster7_erdos_szemeredi_and_d2_k3_closures:7–17`, `frontier14_cluster1_satellites_and_uf:3–14`,
`blind_twin_w19_6p3_benchmark:5–8,31–44`, S:7–10. These are funding decisions, not impossibility claims.

## 2 · Two attacks with different failure modes

### A · Flagship: short Hecke frames on the whole level, before projecting to signs

**Object independent of a target curve.** At squarefree level $N$ take $S_2(\Gamma_0(N))$ with trivial
character, dimension $D>0$. Put $I=N\prod_{p\mid N}(1+1/p)$, $B=\lfloor I/6\rfloor$,
$M=\max(2B,4D)$ and $K=\lceil\sqrt M/2\rceil$. Use *all* indices $1\le n\le M$, including bad ones.
For $W$ take any sum of complete Galois orbits of newforms at levels dividing $N$, including
all their degeneracy copies at $N$. Let $C$ have rows $(a_n(g(tz)))_{n\le M}$ for these copies.
Use each normalized conjugate as a separate row. Set $d=\dim W$, $V=\operatorname{row}_{\mathbb R} C$,
$\Lambda_W=\ker C\cap\mathbb Z^M$. The row space is rational; Sturm gives rank $d$.
Classical inputs here are the new/old decomposition, Sturm injectivity, integral eigenvalues
and the weight-two Ramanujan bound $|a_n|\le\tau(n)\sqrt n$ in every embedding.

**Open short-frame law SF.** The vectors in $\Lambda_W$ of sup norm at most $K$ span dimension $M-d$.
This asks for rank over the rationals, **not** generation over the integers. H4 tests this exact cap.
For the asymptotic implication alone, $M^{1/2+o(1)}$ in place of $K$ would suffice.

**Conditional deduction.** Delete just the rational elliptic newform $f$ of exact conductor $N$.
One short relation $u$ on the complement must have $q=\sum u_n a_n(f)\ne0$ by Sturm.
For $T=\sum u_n T_n$, $a_1(Tg)=0$ on that complement. It is Hecke-stable, so
$a_j(Tg)=a_1(TT_jg)=0$ for every $j$, including bad indices. Thus $T=q e_f$ on the full space.
The full Fourier denominator divides $q$; the squarefree modular-degree identity gives
$$m_f\mid q,\qquad 0<|q|\le K\sum_{n\le M}\tau(n)\sqrt n\ll K M^{3/2}\log(2M)=N^{2+o(1)}.$$
Here $M=N^{1+o(1)}$. No multiplication of individually bounded local lengths is involved.
This would pay the full semistable degree target, hence its Frey and $A=2^k$ restrictions.
The distinction matters: at 53,130 two new denominators are 40,320 and 416; at 2,534 the
reported 1,125 is entirely odd. A bound on sign gluing or on binary depth alone misses the target.
The recorded qualitative abc transfer does not give the printed rational tower intercept.
See L:16–17,31 and `z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer:3–7,13,43`.

**Why not just ask for a small denominator?** SF is a simultaneous statement about every direction
for every packet, even when no rational line was removed. Low index need not buy a cheap lift.
Take $d$ integer rows imposing $u_1-u_2=0$ and $u_1+2u_i-u_{i+1}=0$ for $2\le i\le d$;
append zero columns to length $M=4d$. Against the extra row $e_1$, the image of the kernel is
all of $\mathbb Z$, but $u_{d+1}=(2^d-1)u_1$. All short vectors miss that row for large $d$.
This kills a proof from bounded entries and index alone, **not** the modular claim or a logical converse on curves.

**New unconditional bulk lemma.** Short vectors already span at least $M-3d-o(d)$ directions
as $M$ grows, uniformly for $1\le d\le D$ (the zero packet is immediate). Here is a proof.

* Choose $X$ uniformly in $\{0,\ldots,K\}^M$. By independence,
  $\mathbb E\|C(X-\mathbb EX)\|_2^2\ll K^2 d\sum_{n\le M} n\tau(n)^2\le d M^{3+o(1)}$.
  Half the box maps inside a ball of radius $\sqrt d\,M^{3/2+o(1)}$ about its mean, absorbing constants.
* Distinct images have sup distance at least one. A nonzero coordinate difference is an algebraic
  integer and every conjugate occurs in the same block. Its nonzero integer norm proves the claim.
  The rows are real here. Pack disjoint unit cubes; the unit $d$-ball has volume at most
  $(C_0/\sqrt d)^d$. There are at most $M^{(3/2+o(1))d}$ such images.
* Some fibre has at least $(K+1)^M/(2M^{(3/2+o(1))d})$ points. An affine $r$-plane meets the box
  in at most $(K+1)^r$ points by an injective coordinate projection. Differences give the asserted rank.

The deficit can still be $2d+o(d)$ and can include exactly the wanted rational direction.
For **fixed** $d\le3$ there is also an unconditional $N^{2+o(1)}$ isolator against that packet alone:
choose $d+1$ independent columns after adjoining $f$ and use the signed $d$-minors of $C$.
They are a common scalar times a primitive integer vector by rationality. The scalar is an algebraic
integer by Bézout and changes at most by sign under conjugation, hence has modulus at least one.
The primitive entries cost at most $M^{d/2+o(1)}$, so the response costs $M^{(d+1)/2+o(1)}$.
This is neither SF at its fixed cap nor a way to multiply small-packet bounds across a large level.

**Specific attack on the missing directions.** Put $H=V/(V\cap\mathbb Z^M)$ in the coordinate torus and
$$F(x)=\prod_{n\le M}\left|\sum_{j=0}^K e^{2\pi i j x_n}\right|^2,\qquad G=-\nabla^2 F|_{V^\perp}.$$
The restriction is of the quadratic form. Haar integration gives, for a unit normal $v$,
$$\int_H G[v,v]=4\pi^2\sum_{u\in\Lambda_W,\ \|u\|_\infty\le K}(u\cdot v)^2\prod_n(K+1-|u_n|).$$
The identity alone is a rewrite. Attack a **stronger signed inequality**: for the central cell
$U=\{x\in H:\max_n\|x_n\|_{\mathbb R/\mathbb Z}\le1/(8KM)\}$ prove
$\int_{H\setminus U}G\succeq-\tfrac12\int_U G$. The latter central integral is positive definite:
every Fourier cosine there is at least $1/\sqrt2$, and the frequencies include each coordinate vector.
Use the first two primes $p\nmid N$ to partition the noncentral region by the joint residues of
$x_n,x_{pn}$ for $pn\le M$, $p\nmid n$. On a form lifting $x$ these are coefficients of the form
and its $T_p$ translate. Keep the joint Haar image, including zero eigenvalues, not independent random phases.
First compute short rank and any missing normal; then test signed cell bounds on low-dimensional packets.
A concrete way to integrate a residue cell is to approximate its interval indicators from above and
below by trigonometric polynomials, bounding the error with $\sup\|G\|$. Each resulting harmonic
integrates to one or zero by the exact test $Cu=0$. Treat coordinates identically zero on $H$
separately. Work first with one complete quadratic orbit and report the smallest certified eigenvalue
of $\int_H G-\tfrac12\int_U G$; failure here would discard this sufficient estimate, not SF itself.
**No such uniform negative-part bound is proved.** Dimension counting alone cannot supply it.

### B · Independent rival: separate actual Hecke values and first derivatives

For a genuine $A_5$ extension write $a,b,c,t$ for the orders at one interior point of the two triplets,
the four and the five; $m$ for the base zeta order. These may be signed except $m,t$.
Use the following functions; the right column gives **orders**, not a proposed positive cone.

| Function | Induction | Order |
|---|---|---|
| $P$ | sign of $D_5$ (order 10) | $a+b$ |
| $J$ | sign of $S_3$ | $a+b+c$ |
| $T$ | nontrivial linear character of $A_4$ | $t$ |
| $H_a,H_b$ | the two inverse pairs of nontrivial $C_5$ characters | $a+c+t, b+c+t$ |
| $Z_5$ | trivial character of $A_4$, quintic zeta | $m+c$ |

All five nontrivial inductions are entire Hecke functions. Use the raw quintic zeta, not its quotient.
For reproduction: in class order $1,2,3,5A,5B$ pair the character rows against
$(1,-5,0,2,2)/10$, $(1,-3,2,0,0)/6$, $(1,3,-4,0,0)/12$,
$(1,0,0,-\phi',-\phi)/5$ and its swap, $(1,3,8,0,0)/12$, with $\phi,\phi'=(1\pm\sqrt5)/2$.
I checked these six columns and table orthogonality exactly over $\mathbb Q(\sqrt5)$.

**New sufficient certificate, no self-square assumption.** On a compact window in the open strip require
$$|H_i|+|H_i'|>0\quad(i=a,b),\qquad |Z|+|P|+|T P'|>0,$$
where $Z$ is the pole-cleared base zeta. Completed normalizations are interchangeable here at zeros.

* If $a=-k<0$, then $b\ge k$ and $c+t\ge k$, so $H_b$ has a zero of order at least $2k$.
  Exchange the triplets for the other case. This works even at $m=0$.
* If $c=-k<0$, then $m\ge k$ and $a+b\ge k$ from $Z_5,J$. If $t=0$, then both $a,b\ge k$
  from $H_a,H_b$, forcing $P'=0$. Otherwise $T=0$. This proves the second exclusion for every $m$.

Thus the tests imply no irreducible pole there, including for the quintic quotient. They are stronger
than needed: an innocent double Hecke zero can fail them. They do **not** locate all zeros on a line.

**First test:** the actual 41959 packet on $1/4\le\Re s\le3/4$, $|\Im s|\le1$, starting at the centre.
Use actual ramified factors, gamma factors and root numbers. For each entire completion $A$ with
$A(s)=\epsilon A^\vee(1-s)$, integrate
$$[A(s+u)+\epsilon A^\vee(1-s+u)]e^{u^2}\,du/(2\pi i u)\quad (\Re u=2).$$
Shifting the first integral to $-2$ gives $A(s)$; differentiate under the integral for jets.
Use the pole-cleared completion for $Z$. Bound omitted Dirichlet terms by the degree-$r$ divisor
majorant $\sum_{n>X} d_r(n)(1+\log n)n^{-2}$ times explicit completion factors on the box;
bound vertical tails by the Gaussian with the actual gamma/polynomial factors. Subdivide and certify
strict interval lower bounds. Unresolved boxes are not poles. Global success needs estimates uniform
across increasing windows, not a plot, assumed simplicity, or an extrapolation from the centre.

### What the two attacks do and do not evade

* **L:45–48.** A uses an intrinsic full integral operator algebra with many relations, not a freely
  chosen line or a rational/algebraic Wronskian in two inputs. Its archimedean cost comes from the
  coefficient box and Ramanujan; existence is the risk. B uses arithmetic Hecke completions.
  Neither invokes conductor blindness (the cubic mass already recovers $|abc|$), Buium's unpaid norm,
  the failed Breuil–Kisin residues, a liquid convex shadow, or unenriched Connes–Consani/IUT.
* **L:49–50,53–54.** Neither predicts one-copy excess from quaternion inertia, a single type,
  filtered inertia or an isogeny; neither adds product log cones. A distinguishes full eigensystems,
  not numerical local slopes, even at fixed $N$. B distinguishes actual oriented Dirichlet coefficients.
* **L:51–52,64.** No ring-defined derivative, $p$-basis or trace-different surrogate for H2.
  No deduction of cancellation from zero-freeness or finite order; B only uses completed-function
  estimates on specified contours. The one-moment H3 floor $>10.70>2/\sqrt5$ is not improved.
* **Geometry.** Measuring $12h_F(E)$ exactly is not bounding $h_F(E)/\log N_E$. A varies level and
  integral packet instead of recycling that identity; B uses no height premise. Neither solves a
  family Arakelov inequality. Products/covers retaining cusp loss, the two-cusp BMY ceiling, marked
  collisions and missing global diagonal receiver still stand (L:29–30,68–70; O:18,24).
* **Z5.** At fixed $\omega(N)$ the stated abc failure forces
  $2^{v_2(r_{\rm new})}\prod_{\ell\ {\rm odd}} S_\ell(F)\ge N^{2+\delta-o(1)}$ on the original family.
  At reducible 3 the comparison is one-sided; the equivalence uses the specified irreducible subfamily.
  Sign gluing pays at most $\omega(N)$ bits, and $\log m_f\ll N^{1/3}\log^3(3N)$ is not polynomial control.
  ERH for the symmetric-square value does not price $e^{H_{12}/6}$. A attacks the *full* index,
  old and new, odd and dyadic together. It does not infer an equality for every Selmer factor. B bypasses Z5.
* **Artin.** Monomial Weil tests, Landau, subgroup towers, symmetric and stabilized tensor powers
  do not exclude critical-line compensation. Even adding reducible self-squares leaves witnesses at
  every $m\ge1$. Under that extra test $a=-k$ requires $t\ge\lceil k^2/m\rceil+k-m$, at least one
  when $m=1$; it is not an unconditional order theorem. B tests *actual* multiple or joint zeros
  without this premise; A uses no Artin positivity. Neither upgrades a projected trivial induction
  to an entire Hecke column. See `universal_analytic_tensor_stabilization:3–10,18–26`,
  `global_e6_faltings_and_nonlinear_artin:3–5,24–35` and blind twin:35–44.
* **Sum–product.** For $h\ge3$ fixing all but three entries leaves the plane cubic
  $xy(S-x-y)=P$ after adjusting the sum and nonzero product. Genus at most one defeats direct
  Uniform Bombieri–Lang excision. A counts bounded integer coefficient fibres of a linear map;
  B uses no point count. Neither pretends to recover unrestricted many-fold growth.

## 3 · Portfolio and architecture of the integers

**Endorse 80/10/10.** A gets 45 because it can fail cheaply and addresses both degree and height;
B gets 35 because the arithmetic jet test shares neither A's integral interpolation hypothesis nor
stabilization. Spend 10 only on the transfer below, 10 on checking exact witnesses, proof hypotheses
and high-value formal consolidation. No credit for adding another power table to either 80% lane.

**Verdict: one interface, provisionally five pillars.** The repeated operations are marked evaluation,
local-to-global normalization, height/degree and exceptional-set budgets, induction and finite counting.
They recur with fundamentally different outputs: truncated support against thickness (Arakelov/Vojta),
signed Frobenius and analytic orders (automorphic/spectral), selected embeddings and special loci
(Shimura/definability), field multiplicity at fixed ramification ($U_F$), and reciprocal representation
counts (incidence). A trace cubic can encode a field without proving its sharp density bound.
A common product formula does not turn an exceptional locus into spectral positivity.
This reading uses E:3,19–21,55–61,206–212, O:7–14 and Frontier 14:7–14. It is not independence.

**One transfer diagnostic: withhold the analytic metric.** Freeze a single proposed integral comparison
and its norm rule on A, then require the same inequality to pay a positive jet margin on B's first box,
strictly exceeding certified truncation error. Permit functorial coefficient and completion maps,
not a second positivity input, a target-tagged disjunction or a lookup of computed zero orders.
Require it to explain the following negative control before counting a success.

**Narrow separation proved here.** For any fixed number of bounded-degree finite-image Dirichlet
coefficient rows closed under Galois action, entries through $M$ are bounded by $d_r(n)\le M^{o(1)}$.
Pivot minors give a full short frame, one relation per nonpivot column, with entries $M^{o(1)}$.
Indeed even for dependent rows, choose independent rows; the row space is rational, so each minor
vector is a scalar times a primitive integer vector. Some conjugate of that nonzero integral scalar
has modulus at least one, and every conjugate minor obeys the same bound. Thus unweighted SF is
automatic on this side for large $M$. Moreover copy any genuine
unit-root Euler factors through a fixed prime cutoff $Y$, then use $(1-p^{-2s})^{-1}$ above $Y$.
This matches all coefficients through $Y$ and still has the short frames, yet has a pole at $1/2$:
it is $\zeta(2s)$ times finitely many factors regular and nonzero there. It need not have the right
functional equation or come from one representation. Those are precisely data a proposed transfer
must use. Passing both tasks via the same priced map would favor a common engine; invariance under
this replacement kills that candidate only. It cannot decide the existence of every conceivable foundation.

## 4 · H4 pre-registration: matched-conductor short frames

H1 remains 2/2 with the frozen-solver prior-sight qualification (S:6); H2 stays frozen (L:62–63).
**One prospective gate, no scores yet.** Fix the exact $M,K$ above. No tuning after the draw.

1. Form $X=\{i^j\le10^6:1\le i\le24,1\le j\le17\}$. For coprime $x<y$ in $X$ take
   $(x,y,x+y)$ and $(x,y-x,y)$, sort the two summands, deduplicate, retain $c\le10^6$, $32\mid abc$.
   Use $120\le N=\operatorname{rad}(abc)\le800$. Pair $c\ge2N$ with $c'\le N$ at the **same** $N$.
   Require different vectors of absolute good-prime traces for odd primes $p\le31$, $p\nmid N$;
   compute by absolute Legendre sums of $x(x-a)(x+b)$, invariant under quadratic twisting.
   **Eligibility only, computed:** 116 inputs, 2,907 distinct triples before the level cut,
   six eligible levels, 29 eligible ordered pairs. No coefficient-kernel results inspected.
   The withheld outcomes are the short-frame certificates, not novelty of the levels or triples.
2. Custodian commits a salted canonical manifest and independent solver/tool hashes before a fresh
   256-bit seed (XOR of two independent committed-then-revealed shares). Encode integers in unsigned
   decimal, tuples comma-joined, no whitespace. Sort eligible levels by SHA-256 of seed and tagged level, take four;
   likewise take the first pair per level. Hash the raw seed followed by ASCII `L:N` or
   `P:N:a,b,c,a2,b2,c2` with numbers substituted; bytewise ascending, ASCII tie break.
   No redraw. Use the signed semistable Frey normalization (Z5:13) and verify the two orbits independently.
3. Per level issue three real matrices: full space, delete the high member, delete the control.
   Add one chain decoy as in A with $d=D$, $2^d-1>K$. Present only rational row bases, after hidden
   invertible rational row changes and signed column permutations. These preserve the box and rank.
   Blind order; no supplied level, triple, modular degree, congruence labels, network, case table or feedback.
   Structural inference from dimensions remains possible; exact witnesses, not guessed labels, score.
   Freeze the generator, masking and verifier before selection; disclose hashes, seed and masks after scoring.
4. **Pass = 12/12 real frames and 4/4 decoy rejections, one submission.** For each real row space
   require $M-d$ independent integral columns $U$ with $CU=0$, $\max|U_{ij}|\le K$. Check by exact
   arithmetic and a nonzero maximal minor. For a rejection require a proved obstruction, e.g. integer
   $z\notin V$ and $w\in V$ with $K\|z-w\|_1<1$: then $z$ annihilates every short vector.
   In the chain take $z=e_1$, $w=e_1-e_{d+1}/(2^d-1)$ before masking. Check every case after unmasking.
5. **Kill rule.** One certified real counterexample retires exact-cap SF and its uniform signed-cell
   sufficient inequality immediately. Any missed certificate or accepted decoy fails operational H4:
   stop that solver deployment; a timeout is not a mathematical refutation. Contamination voids blind
   credit. No failure refutes the asymptotic relaxation or abc. No finite pass earns a uniform exponent.

## 5 · Stabilization is not itself irreversible

**Geometry.** A marked Cartesian power retains $A$ by a coordinate idempotent. What gets discarded
by the *stable cost* is which one-factor logarithmic tuples worked, the exceptional congruences,
rounding and the expense of forbidding mixed witnesses. The product cost can drop from $7/4$ to
$5/4$ (L:54). Whole-wedge descent pays interpolation once while many factors supply savings
(`higher_dim_aDg_ek_independence_and_k3_floor:34–40`). A single factor cannot spend those savings.
Keep the marked projections, the graded integral coefficient ideals of differential minors at each
valuation and the model's singularity ideal. For a node $xy=\pi^n$ the Jacobian ideal $(x,y)$
has quotient of length $n$, whereas reduced support charges once. That distinction survives neither
replacement by the stable relative cost alone nor a conductor-only summary. It is not a global inequality.

**Analysis.** A single tensor power forgets twists by characters of order dividing the exponent.
Off the scalar subgroup $|\chi(g)|/\dim\rho<1$; normalized powers suppress those Fourier modes,
leaving the scalar slice and eventual Hecke-cone positivity. The sign of an individual order is not
recoverable from these inequalities. But two consecutive exact characters recover $\chi$ by division
where nonzero, with zeros recognized separately. Even exact high-power **orders** suffice for the
first order: restore the known invariant zeta contribution, let $\ell$ be the order functional, and write
$\ell(\chi^d)=\sum_{z\ne0} b_z z^d$ over distinct nonzero character values, grouping conjugacy classes.
As many consecutive exact orders as there are values give an invertible shifted Vandermonde system.
The inverse is signed. The loss is positivity under inversion, not lack of algebraic identifiability.

**Common structure worth retaining:** marked integral modules with rational projectors and their
carrying ideals $\{r:r e\text{ preserves the lattice}\}$, together with valuations or completed analytic
maps *before* aggregation. On a modular packet this is an actual denominator; on the Artin side keep
inertia-fixed Euler factors, isotypic labels and analytic germs. A group-ring idempotent alone gives no
positive spectral multiplicity. These markings explain what descent costs, not why it must be cheap.

## Gate C check · strength and leverage

| Claim | Arrow and boundary | Foundational leverage |
|---|---|---|
| Bulk lemma, bounded packet, chain | Unconditional subtheorems; no ABC or AXD bound in general | Integral Fourier collisions record both rank and the cost of selecting a direction. |
| SF | Open SF implies semistable AXD, hence qualitative Frey ABC by the recorded transfer; not printed ABC | One operator pays every congruence prime and the oldspace together. |
| Jets | Unconditional sufficient implication on a window for A5 ARTIN and DED quotient; no ERH, universal ARTIN or full DED | Actual Hecke germs turn compensation into a multiple-zero or common-zero test. |
| Transfer and recovery | Narrow counterexample and exact linear inversion; no global GEOM arrow | Keeping the marked lattice or signed functional distinguishes observation from descent. |
| H4 | Decidable finite falsifier only | Separates cheap rank from small index on matched levels. |

### List A · strategic uncertainties

* Does the integral modular packet prevent chain-like last directions? Is the signed-cell bound too strong?
* Do innocent repeated Hecke zeros obstruct the proposed sufficient test? What pays increasing conductor and height?
* Can one priced comparison survive the Euler-tail replacement test without smuggling in a second estimate?

### List B · load-bearing recommendations

* Freeze H4 before implementing optimizations; preserve exact negative separators and the first failed direction.
* In parallel certify actual A5 jets, beginning at the centre; archive the unresolved boxes, not a claim of simplicity.
* Keep 80/10/10. Reopen frozen endpoints only on a transfer theorem. Judge progress by the six arrows, not file count.
