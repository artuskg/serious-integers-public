# Wave 20 · Seat 2 third-family hostile audit of Lane 4 R9 (`c920367`): Adelic A.1(1–3), narrowed H-Mod2, AbcInequalityRationals tower-3 obstruction

**Verdict:** I applied the operator policy pivot: theorems from the pinned upstream commit `0a7d702b` are trusted imports. That covers upstream Adelic A.1(1–3), the internal T (925–5532) and H (326–1906) lines, the A/V TeX rows, the N copying inequality and the upstream Lean theorems. They are recorded as `trusted_external_import` and are **out of audit scope** (17 register items, §2.0). **In scope: 59 SI-side items, 46 VERIFIED / 13 QUALIFIED / 0 REFUTED.** **Gate C 0/6.** No mathematical error was found in the lane's own proofs or barriers (§1.2, §§1.3–1.4, §1.7, §1.8, §1.9, §1.10). Trusting upstream theorems does not validate this lane's *transcription* of upstream parameters, so the Lean-field readings behind §1.9 stay QUALIFIED. The 13 qualifications are: an unstated CAT(0) hypothesis and a probe-chain proof gap (§1.3); a tie-break needed for coincident sites (§1.7); the §1.8 Laurent bookkeeping; two §1.9 transcription gates; the §1.10 'forced values' reading; the OA-09 control; mutation-suite strength; custody pins; tag and bucket schema use; and one custody erratum.

## 0. Custody and replay

* Staged bundle SHA-256 `5285f1433449fff5f302e277668593c428d7b9bdca615a783c2ee725ba42da84`, matching the expected value. It was unpacked into a fresh directory. Nothing was deleted.
* Bundle member digests (literal SHA-256):

|Member|SHA-256|
|---|---|
|`attacks/wave-20/astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md`|`c8b24337b2cd1d5560562067512690c54f7d06473f720e4e8df6cd66d0f9f701`|
|same, dual-slot zero-sealed|`33c3733c7e6f323633a2a63eb3102c4469e616b3e8b01a0d68441c7d34d960e4` (equals its own YAML `report` slot)|
|`attacks/checks/astra63_w20_lane4_r9_adelic_a1_and_abc_tower3_check.py`|`dfe81da009194f9775505d1ef44613351cc90ac0654813bdff34b547e185d102` (equals its YAML `verifier` slot)|
|`attacks/wave-20/carbon_w20_ultrab_seat2_symq_duality_and_oai_backcatalog.md`|`1d11a3e96b20a5a28420a90af824ef01cbbc3e7dbc4bf17335a19f5026888081`|
|`attacks/wave-20/ACTIVE_ERRATA.md`|`43f3ae94efbf539d0a92e6b5f9cb6c965cbf663eaab6ca6e2d977c47eb40a94e`|
|`tools/LANE_COMPLETION_SCHEMA.md`|`9d26a1d5a2db9a20c5ce9ccebe6d2b9e3917c5b60cdcbaceafc430958adeac13`|

* The audited report has 0 CR bytes and 0 trailing-whitespace lines. Commit `c920367` itself was not checkable because the bundle has no git metadata.
* [Checker](../checks/astra63_w20_lane4_r9_adelic_a1_and_abc_tower3_check.py) replayed with `--selftest` only (no checkout roots, so `pins {}`). Result: 8 suites, **398,616 checks, 71 named mutations rejected, 0 survived**, exit 0, stable digest `87215497859780b986baeab31330a7b3ad5dec7ea8b03fb70c8326d13cad9bd2`, under 1 s wall. Per-suite counts match the report table exactly (28,832 / 114 / 280,452 / 10,059 / 690 / 39,568 / 22,229 / 16,672). The checker uses no floating-point evidence: a grep finds no `float`, `math.log`, `math.sqrt` or decimal literals, and every ratio is a `Fraction`.
* Seat-local spot script (stdlib, exact arithmetic where possible, not shipped): **58,717 assertions, all pass, under 1 s**. It covers an exhaustive rank-one search for $E=1$, $B\le5$; the $\mathbb Q(\sqrt{13})$ identity for $J_*$; a $10^5$-point grid minimisation and a $2\times10^5$-angle planar sweep; 20,000 random $\mathbb R^3$ stress cases for the $t=2/5$ masses; the §1.8 constant sweep over $\ell\le10^6$, $u\le10^9$; §1.9 arithmetic for $n\le3000$ and $n=10^6,10^{12}$; two-bin micro-models; 3,000 random rank-two $2\times n$ integer matrices against the §1.10 inequalities at every place; and OA-05, ORDER, CW-crossover and T4988 side-condition probes.
* **Scope policy.** The operator directive marks upstream theorems as trusted external imports, to save capacity. The schema's `verification_status` axis has no import value, so trusted rows keep the vocabulary `[implication | unchecked | class]` with the annotation `trusted_external_import`. No upstream row is reported as VERIFIED.

## 1. LOAD-BEARING PROVED (seat-verified)

Each entry below was re-derived independently. These entries may be promoted from `unchecked` to `independent_audit` at the stated scope.

### 1.1 Terminal estimate and H-Mod1 (§1.2)

[theorem | independent_audit | class] **Rank floor.** Let $E\ge1$, $r=2^E$, $q\ge4E$, $B\ge0$ and $I_r=Z+G+L$, with $2^BZ$ integral, $G\in2^q\mathbb Z^{r\times r}$ and $|L_{ij}|\le2^{-q}$. Then $\operatorname{rank}Z\ge\lceil qr/(q+B)\rceil$. Re-derivation: $\|L\|_{\rm op}\le\|L\|_F\le r2^{-q}\le2^{-3E}<1$. Hence $\det(I-L)\neq0$ and $|\det(I-L)|\le(1+r2^{-q})^r\le e^{r^22^{-q}}\le e^{1/4}<2$. In the row-multilinear expansion of $\det(Z+G)$, a term using a row set $S$ from $Z$ vanishes when $|S|>R$. Otherwise it lies in $2^{q(r-|S|)-B|S|}\mathbb Z\subseteq2^{q(r-R)-BR}\mathbb Z$, because the exponent decreases in $|S|$. An exponent $\ge1$ would make $\det$ a nonzero even integer of absolute value below $2$. **Equality** holds for $d\mid r$ and $B=(d-1)q$: the block entries $2^{q(j-i)}$ form a rank-one block (row factor $2^{-qi}$, column factor $2^{qj}$), the upper part lies in $2^q\mathbb Z$, the lower part is bounded by $2^{-q}$, and the rank is $r/d=qr/(q+B)$. The $E=1$, $q=B=4$ witness `(1,16),(1/16,1)` holds, and an exhaustive search confirms rank 2 is forced for $B\le3$. **Two-point loss.** $2\log_2r-2\log_2\operatorname{rank}Z\le2\log_2(1+B/q)$, which is $O(\log h)$ for $q=4E$, $B\le Eh^{O(1)}$.

[implication | independent_audit | class] **H-Mod1 quantifier order.** Fix the outer accuracy, rate, maps and block bound first, and choose the inner accuracy last. Otherwise an inner error $2^{-cn}$ composed with outer height $2^{cn}$ yields an $O(1)$ error, and the high term is lost. The ORDER witness checks exactly: $G=2^{80}$, $L=2^{-25}$, $Z=1-G-L$ gives $|LZ^3|>2^{100}$ while $|L(Z+G)^3|\le L$.

### 1.2 Geometric reductions (§§1.3–1.4)

[implication | independent_audit | class] **Port gap with loss factor 4.** For a median $o$ whose branches each hold at most half the indices, the orthogonal-ray map is nonexpansive. Within a branch $|r_i-r_j|\le d$; across branches $\sqrt{r_i^2+r_j^2}\le r_i+r_j$. Cauchy–Schwarz gives $\|\mu\|^2\le\frac12\operatorname{avg}r_i^2$, so the image mean square pair distance is at least $\operatorname{avg}r_i^2$. The original is at most $4\operatorname{avg}r_i^2$ because $(r_i+r_j)^2\le2(r_i^2+r_j^2)$.

[theorem | independent_audit | class] **Random 32-permutation expander.** Union bound: $\binom ms\le(em/s)^s$; exceptional-arc choices $\le2^{32s\,h_2(1/16)}\le2^{16s}$ with $h_2(1/16)\approx0.337$; and $(s/m)^{30s}$ by sampling without replacement. The bracket is $e\,2^{16}(s/m)^{29}\le e\,2^{-13}<1/2$ for $s/m\le1/2$, so the geometric sum is below 1. The bipartite double of $(I+P)/2$ has spectrum $\pm\operatorname{spec}((I+P)/2)\subset[-1,1]$, and its positive gap is $(1-\lambda_2(P))/2$.

[theorem | independent_audit | class] **$M=1$ probe lemma (centre-on-segment part).** In a real tree, take length-2 segments with matched ends at distance at most 1. If $c_1\notin[a_2,b_2]$, then $[a_2,b_2]$ lies in one component of $T\setminus\{c_1\}$, while $a_1,b_1$ lie in different components. One end then has partner distance $1+d(c_1,\cdot)>1$, a contradiction. With $c_2$ at distance $\delta\le1$ along the segment, the readings are $\delta$ and $(1-\delta-1)_+=0$.

[theorem | independent_audit | class] **Sharp six-site CAT(0) constant $J_*=(4+\sqrt{13})/4\approx1.901388$.** *Upper bound.* CAT(0) convexity gives $(1-t)AC^2+tAM^2\ge AU^2+t(1-t)CM^2$, so $z=1-ht(1-t)\ge0$ absorbs the $CM^2$ term ($h\le1$ for $t<1$). The quadrilateral inequality gives $CM^2+MD^2+DN^2+NC^2\ge CD^2+MN^2$. Comparison gives $UV\le t\,MN$, and the weighted Cauchy–Schwarz inequality $(AU+BV+tMN)^2\le(hAU^2+hBV^2+MN^2)(2/h+t^2)$, with $2/h+t^2=3$, pays $AB^2/3+CD^2$. The group sum is $S=2+h(1-t+t^2)$, and $\frac{d}{dt}$ has numerator $-3+8t-t^2$, so $t=4-\sqrt{13}$. Exact arithmetic in $\mathbb Q(\sqrt{13})$: $1-t+t^2=7t-2$ and $3-t^2=6-8t$ give $f=(\sqrt{13}-2)/6$, $S=(4+\sqrt{13})/3$ and $J=3S/4$. *Lower bound.* In the stated planar configuration all eight supply edges have length 1, so the supply equals $8/3$ for **every** admissible mass vector. The demand is the quadratic form $\begin{pmatrix}1/3&1/\sqrt3\\1/\sqrt3&5\end{pmatrix}$ with characteristic polynomial $3\lambda^2-16\lambda+4$, whose top eigenvalue is $(8+2\sqrt{13})/3$ with a positive eigenvector. Hence $J\ge(8+2\sqrt{13})/8=J_*$. The $t=2/5$ instance gives masses $(30,20,59,71)/71$, $J=135/71$, and $135/142<31/32$. The old $(t,h)=(1/3,3/4)$ gives exactly $31/16$.

### 1.3 SI-side arithmetic on upstream parameters (§1.2 interface, §1.9 support)

[implication | independent_audit | class] These are the lane's own calculations on parameters taken from the trusted imports.

* **Terminal interface (T5516–5532 parameters).** Parameters are compatible with §1.1 of this audit: $q=4E$, high exponent $20E\ge q$, precision $18E\ge q$, denominator exponent at most $Eh^{O(1)}$, so the loss is $O(\log h)$ against the linear saving.
* **V7942–7976.** Loss $=(v\bmod j)+j-1$: zero at $j=1$, otherwise below $2j\le2v/E$. Exhausted for $E\in\{2,3,7,1000\}$.
* **V7888–7941.** $B^6<T_3(10^{15}N)$ and $X^3<T_4(10^{15}N)$ reduce to $s^4=2^{4\cdot10^{10}N}\ll2^{10^{15}N}$.
* **V8180–8227 floor.** $e^{901X}\le\exp(e^{-399X}H_{\rm obs})$ gives $H\ge901X\,e^{399X}/(C+1)$.

### 1.4 Upstream H-register links

Moved to §2.0 as `trusted_external_import` (operator policy). The seat's spot checks of H326–364, H1342–1375, H1402–1428, H1429–1446 and H1465–1485 passed and are recorded there as non-binding notes.

### 1.5 Direct shared-label proof (§1.7)

[implication | independent_audit | class] Assume the ordinary spectral laws, homogeneous convex placement dependence and the common-label copying inequality. Then $H(\mathcal C)\ge MW(S)\ln2$.

* Summing segments over the nonzero differences of $S$, plus two spanning vectors, gives a full-dimensional symmetric zonotope whose normal fan refines the hyperplane arrangement $\{\langle g,s-s'\rangle=0\}$, and hence the maximiser fan. This covers collinear $S$, singletons and $d=0$.
* Sublinearity gives value at most $H(\mathcal C)+tW(Z)d\ln2$, using $W(x_j+tV)=tW(Z)$ by translation invariance.
* The increment over $\sqrt{2\pi}$ equals $\mathbb E(\langle g,v-x_j\rangle-t(h_Z(g)-\langle g,v\rangle))_+$. It tends to $h_Z-\langle g,x_j\rangle$ on the cone of $v$ and to 0 elsewhere, is dominated by $C\|g\|$, and decreases in the base set, so earlier copies are harmless.
* Cancelling $dW(Z)$ leaves $\sqrt{2\pi}\ln2\,\mathbb E\sum_{\rm in}\langle g,x_j\rangle$. Pairing $g$ with $-g$ gives $\tfrac12M\,\mathbb E(\max-\min)=M\,\mathbb E\max$, which is exactly the identity `weight(plus)-weight(minus)=len(box)*(max(u)-min(u))` verified in the parity suite.

### 1.6 Narrowed selected-place H-Mod2 (§1.8)

[implication | independent_audit | class] This holds conditional on T's many-site two-error bound.

* **Tail at $\iota$.** Discarded terms have more than $at$ error factors, so the tail is at most $2^{t+t(H_0+1)-4tH_0}$.
* **Size.** $\|\sigma(U)\|_F\le2^{2tH}$ at every embedding, using $H\ge P$ superpolynomial.
* **Expensive factors and term count.** At most $2k$ factors are expensive, so the cost is at most $t(w-g)+2at(u+g)\le t(w-g/2)$, since $u+g\le u+\ell$. The log term count is at most $2at(1+\log_2(e/a))$ with $1+\log_2(e/a)=1+\log_2e+12+\log_2D+\ell\le15+\ell+\log_2D$. Then $2(15+\ell+\log_2D)\le40.96D$ for all $D=u+\ell\ge3$.
* **Lattice step.** The weighted radius sum is at least $\rho atQ/3-4tH-q-tH\ge-q+3tH$ when $\rho Q\ge24H/a$. The trace-form dual is $\overline{\mathfrak a^{-1}\mathfrak D^{-1}}$. With $(\sqrt2\operatorname{Re},\sqrt2\operatorname{Im})$ coordinates the Euclidean norm squared is $\sum_{\text{all }r\text{ embeddings}}|\sigma|^2$. AM–GM then gives $\lambda_1^*\ge\sqrt r\,2^{\sum d_vr_v}/(N\mathfrak a\,|\mathrm{disc}K|)^{1/r}$, and Banaszczyk transference gives $\mu\le r/(2\lambda_1^*)$. The sign of $|\mathrm{disc}|^{+1/r}$ is correct. Ramification enters only through $N\mathfrak D=|\mathrm{disc}K|$. The printed requirement $\ge\log_2(r|\mathrm{disc}|^{1/r})$ is stronger than the necessary $\log_2(\sqrt r|\mathrm{disc}|^{1/r}/2)$, which is harmless slack.
* **Error budget.** Selected embeddings contribute $2^{atQ/3}\cdot2^{3tH-atQ}\le2^{-13tH}$, since $aQ\ge24H$ when $\rho\le1$. Suppressed embeddings contribute $2^{-4tH}\cdot2^{2tH}$, which uses size only.
* **Rate.** For $u=1$, $24/a=O(\log(1/g)/g)$.

**KC-OAI-1 scope (L4-R9-CERT).** The selected-only argument never uses a value certificate at a suppressed conjugate, but it does use the all-place size. It therefore narrows, and does not contradict, Carbon's literal reading of the all-conjugate hypothesis of T16.4.

### 1.7 Rational abc constant (§1.9)

[implication | independent_audit | class]

* **Goal algebra.** $H-\frac N{N-1}R=\frac{N\beta-1}{N-1}H$ and $\frac N{N-1}=1+\frac1{n+1}$.
* **Two-bin envelope.** Bins $j\le m-2$ give at most $F(m-2)$, since the coefficient is at most 1 for $\beta\le1$. The bin $m-1$ coefficient is at least $1/((N-1)E_*\ln E_*)$ by $\ln(E_*/(m-2))\ge-\ln(1-1/E_*)\ge1/E_*$. Then $\ln(F(m-1)/F(m-2))\ge1000(2^{10000}-1)k(m-2)^{10000}>1000(m-1)$, which beats $\ln((N-1)E_*\ln E_*)$. Keeping both last bins is necessary, because the bin-$m$ coefficient depends on the unknown $\{e^{4000N}\}$.
* **Upper bound $T_4(1800009N)$.** $e^{4000N}<2^{6000N}-1$ and $\log_2k(m)\le2m^{300}$ give $\log_2(1000k^{10000})<10+20000\cdot2^{1800000N}<2^{1800009N}-1$ for $N\ge2$. Two natural exponentials cost at most $\log_2e$ factors and $+0.53$, which fit.
* **Scalar obstruction.** $\beta=3/(2N)\le3/4$ gives $R\ge H/4$ and excess exactly $\frac32\ln K_{\rm SI}$. Also $\ln H<2^{x+1}$ because $\ln\ln K_{\rm SI}=2^x\ln2+\ln\ln2$. Then $\ln s\ge8000N/3$ and $\ln H\ge20000k^6s^{200}$ force $\ln H\ge200\cdot8000N/3>(x+1)$, a contradiction for every $n\ge0$ (exact for $n\le3000$ and linear in $n$).
* **Lean normalisation.** $\eta=1/(n+3)$.

### 1.8 All-rank arbitrary-field formula (§1.10)

[theorem | independent_audit | class] Assume the per-place values $P_v(A)=d'_v\ln\sum_is_{vi}^{\lambda/d'_v}$ and $H=d\ln r$ (see Bucket 2 for "forced by the rules").

* **Lower bound.** At finite $v$, AM–GM gives $P_v-H\ge\frac\lambda r\ln\prod_is_{vi}=\frac\lambda r\ln F_v(\wedge^rA)$, because the product of the nonzero local Smith factors equals the maximum of the $r\times r$ minors over the DVR. At infinite $v$ the same bound holds plus $(d'_v-d)\ln r=\frac\lambda2\ln r$, using $\prod\sigma_i=\|\wedge^rA\|_2$ (Cauchy–Binet). Summing with $\sum_{v\mid\infty}n_v=1$ gives the strengthened lower bound.
* **Upper bound.** $\max$ at finite places, and the power mean with $p=2\lambda/(2d+\lambda)<2$ for $d>0$, give $P_v-H\le\lambda\ln F_v(A)$, hence the stated gap bound.
* **Nonprincipal ideals.** $h_F(\wedge^rA)\ge0$ follows from one nonzero minor and the product formula. The local maxima need no principal generator, so nonprincipal determinantal ideals are covered.
* **Scaling.** Under $A\mapsto cA$, $P_v$ and the norm term both shift by $\lambda\ln|c|_v$, and both heights are invariant.
* **Rank-two case.** $\lambda=2$, $d=1$ reproduces $f+2|\det|$, with 3,000 random rank-two matrices checked at every place.
* **CW threshold.** $d^3>27(d-1)^2\iff d\ge25$, using monotonicity for $d>3$. The $\tfrac32$ is the Gaussian width of the unit triangle, half its perimeter.

### 1.9 Errata rows and checker (§4, §1.10 table)

[counterexample | independent_audit | instance] The following §4 rows are confirmed exactly:

* **L4-R9-RANK** and **L4-R9-ORDER** (§1.1 above).
* **L4-R9-TRACE:** $\operatorname{Tr}(2^h(1+\sqrt5)/2)=2^h$, and $(1+\sqrt2)(2+\sqrt2)=4+3\sqrt2$ against $1\cdot2$.
* **L4-R9-INDEX:** $(1,10)\to(32,10240)$, and the D1 Gram matrix is $(m+1)I_d$ for $d\le8$.
* **L4-R9-TOWER** (§1.7 above).
* **OA-05:** $463297$ is prime, $v_{463297}(67121^{16}+16)=2$, and $463297^{128}>(67121^{16}+16)^9$.

[theorem | independent_audit | finite_test] The checker replay reproduces all counts and the result digest. The report's zero-sealed digest is self-consistent.

## 2. CONDITIONAL / PARTIAL / NUMERIC (QUALIFIED items with promotion gates)

### 2.0 Trusted external imports (operator policy; out of audit scope)

[implication | unchecked | class] `trusted_external_import`: upstream Adelic A.1(1–3) and its `SURVIVES_DEEP_AUDIT` reading; all T rows, including T2684–2691, T4988–5031 and T5480–5515; all H rows, including H1486–1501 and H1763–1779; the N `ew` 47–112 copying inequality used by §1.7; the A and V TeX rows; and the upstream Lean theorems under `lean/OAI/NumberTheory/ABC/`. 17 register items are covered (Appendix A, verdict `TI`). Assumed, not audited.

Non-binding notes from spot checks made before the pivot. All passed and none is load-bearing:

* T2765–2819 tail cost $2^{-z-2U}\le2^{-z-1}$.
* T2820–2865 exponents ($2z+1\le(2b+1)U$; $2bU-z\ge z$).
* T3167–3226 ($\rho(s-\rho)/s\le s/4$).
* T3587–3642 telescoping principle.
* H326–364 width normalisation.
* H1342–1375 unbiased lifts and parameter order.
* H1402–1428 RMS orthogonality with union bound.
* H1429–1446 trace without division (the TRACE witness $\mathbb Q(\sqrt5)$ is inert, not ramified, at 2).
* H1465–1485 CRT with auxiliary denominator primes.
* Editorial: the R9 paraphrase of T4988–5031 needs $cU_i\ge4096E+(C_1+2)\mathcal W_i$, which "$c>C_1+5000$" gives only if $U_i$ dominates $E$ and $\mathcal W_i$. A probe with $C_1=7$, $U=\mathcal W=1$, $E=10$ fails. This concerns the paraphrase of a trusted row, not an SI proof.

### 2.1 In-scope qualifications

* **Q-TRANSCRIPTION (§1.9; 2 items).** Even with the upstream Lean theorems trusted, the lane's *reading* of their scalar fields is unverified here, because the files were not staged. Two readings are affected. (i) The parameter-floor equivalence $H\ge F(s_\beta)$ is verified only in its algebraic converse ($H^3\le q\le H^4$ from $H\ge2s^3$, integer $T$). Its forward direction depends on the field list of `Effective/Rational/Case.lean` 21–31 and `Effective/Params.lean` 14–35. (ii) The budget test $X^5\ge1+64s\lceil e^{100k^6s^{200}}\rceil$ read from `Effective/Price/Budget.lean` 20–26, `Scale.lean` 42–51 and `Params.lean` 61–65, 92–95. *Gate:* quote those Lean lines verbatim, a transcription check rather than a theorem audit. All downstream arithmetic of the tower-3 obstruction is VERIFIED.
* **Q-TREE (§1.3 tree reduction).** The argument is correct for CAT(0) spaces that are closed under blow-ups and pointed limits. It uses convexity of distance to a point, unique geodesics, the first variation formula, the joint limit defining the Alexandrov angle, and flat-triangle rigidity. The paragraph says only "complete geodesic", and in a general geodesic space the convexity step is false. *Gate:* state the CAT(0) hypothesis inside the paragraph.
* **Q-PROBE-CHAIN.** The no-backtracking and sum identity along a positive chain, and the compactness transfer, are tested only on a 31-vertex discrete binary tree. *Gate:* a written real-tree proof for non-integral displacements.
* **Q-TIES (§1.7).** If two sites of $S$ coincide, or the projection used for the sweep identifies locations, then "strictly lower port" and "maximising kind" need a fixed tie-break, such as a lexicographic perturbation. The bound survives under one, since $W$ depends only on the location set and increments are monotone, but the text omits it.
* **Q-LAURENT (§1.8).** $2ds+1$ nonzero nodes suffice for Laurent degrees in $[-ds,ds]$. Uniformity in $B$ follows when $C$ exceeds the exponent in $(1+t)^{c}2^{\mathrm{poly}(J)}$. The printed upper bound $tw-47tg/100$ is not derivable here: $t(w-g/2)+tg/100=tw-49tg/100$, and the further $2tg/100$ "width at most three" charge is unexplained. This is slack-only and not load-bearing, since any $tw-\Omega(tg)$ suffices.
* **Q-FORCED (§1.10).** That the displayed $P_v$ are "the unique values forced by the rules" depends on reading H's direct-sum rule as additivity of $\exp(P_v/d'_v)$ with $d'_v=d+\mathbf 1_{v\mid\infty}\lambda/2$. H is trusted, but this transcription is unverified here; it is consistent with the quoted H365–419 data. The inequalities themselves are VERIFIED for these $P_v$.
* **Q-OA09.** The cotangent-dimension-two claim is plausible (a two-generator maximal ideal is not principal), but its checker control `OA09-one-generator` is the tautology `rank(eye(2)) <= r`.
* **Q-MUT (checker strength).** At least 17 of the 71 mutations are self-referential constant predicates that do not compute the mathematical object: `cut-mean-is-additive`, `normalized-trace`, `divide-dyadic-CRT`, `one-vs-two-complex-lifts`, `arch-norm-vs-square`, `missing-singleton`, `padding-integral`, `lose-support`, `oblique-is-contractive`, `p-adic-oblique`, `OA09-one-generator`, `one-minor-as-volume`, `forget-exterior-degree`, `height-separation-exponent`, `selector-closing`, `allow-two-large-lifts`, `local-normalization`. `one-vs-two-complex-lifts` and `arch-norm-vs-square` use the **identical** predicate `2*c == 1` on identical inputs $(1/2,1)$, so there are at most 70 distinct predicate/data pairs. The comment at `normalized-trace` cites a non-integral ramified element $(1+i)/2$ that is irrelevant to the integral TRACE claim. The structural suites (`terminals` rail, `energy`, `paths`, `parity` sweeps, `local` Smith, `exterior` compounds) are genuine. *Gate:* replace the constant predicates with computed ones.
* **Q-CUSTODY-PINS.** The TeX, N, Lean and archive byte pins were not exercised in this seat, which ran `--selftest` only. This affects only the custody of the SI archive member and the quoted Lean lines.
* **Q-SCHEMA-TAGS.** Items tagged `unchecked` (§§1.2, 1.3, 1.4, 1.7, 1.8 second part, 1.9 floor and envelope, 1.10 all-rank) sit in Bucket 1, and the report YAML `proved` field cites them. `[counterexample | refuted | class]` on the §1.9 countermodel and §4 misuses the status axis: the countermodel is verified and the *inference* is refuted. Items verified in §1 of this audit may now carry `independent_audit`; the rest stay in Bucket 2.
* **Q-ERRATA-ROW.** The bundled ACTIVE_ERRATA `L4-R9` row announces "7 listed inferences" but enumerates six, omitting `L4-R9-FINITE` from the body. The report's §4 sentence "The tracked register is unchanged" is stale relative to the bundled ledger, which already carries the row.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**Mathematical refutations: none.** No claim, constant or inequality of the audited report failed exact re-derivation, the 58,717-assertion spot script, or the checker replay.

Non-material custody and editorial errata. These are proposed one-row amendments to the existing `L4-R9` row of [ACTIVE_ERRATA](ACTIVE_ERRATA.md); no new mathematical key is needed.

|Proposed key|Issue|Required fix|
|---|---|---|
|L4-R9-AUD2-ROW|The `L4-R9` ledger row says 7 inferences but enumerates 6|Add `(7) FINITE: OA-05 isolated valuation and OA-09 non-invertible center`|
|L4-R9-AUD2-MUT|Duplicate predicate (`one-vs-two-complex-lifts` = `arch-norm-vs-square`) and 17 constant-predicate mutations|Report "71 named / at most 70 distinct", or replace them with computed predicates|

## 5. DO-NOT-REDO & KILL CRITERIA

* Do not re-derive §1.2, §1.4, §1.7 (modulo ties), the §1.8 constants, the §1.9 envelope and obstruction, or the §1.10 inequalities. All are re-verified here exactly.
* Do not re-audit trusted upstream T/H/A/V/N lines or Lean theorems (operator policy). IF one is cited as audited THEN relabel it `trusted_external_import`.
* IF a proposed six-site substitute constant beats $(4+\sqrt{13})/4$ on the full CAT(0) class THEN reject it, by the planar unit-edge configuration.
* IF a terminal estimate claims more than $\lceil qr/(q+B)\rceil$ THEN reject it, by the divisible-block family.
* IF a trace step divides by $[L:K]$ or drops the size bound at any suppressed embedding THEN reject it. IF it drops only the certificate there THEN apply the §1.8 budget $\rho Q\ge24H/a$.
* IF an SI schedule keeps the cheap and target heights $TX^{995}$, $TH$ with mask budget $s^{200}$ at $\ln s\ge8000N/3$ THEN retire it, because $200\cdot8000N/3>x+1$.
* IF a mutation is a constant equality on its own input THEN do not count it toward adversarial strength.

---

**Seal convention.** For the `report` and `inbox` digests, replace the 64 hex characters on both the `report:` and `inbox:` lines with 64 zeros, then hash the complete UTF-8 LF file bytes. The `verifier` digest is literal. That verifier is the audited, unchanged R9 checker; this audit ships no new verifier.

```yaml
completion_record:
  proved: "[theorem | independent_audit | class] For r=2^E, q>=4E, I_r=Z+G+L with 2^B Z integral, G in 2^q Z, |L|_inf<=2^-q: rank Z>=ceil(qr/(q+B)), sharp at d|r, B=(d-1)q. [theorem | independent_audit | class] Six-site CAT(0) comparison constant J*=(4+sqrt13)/4 (upper bound at t=4-sqrt13, planar unit-edge lower bound via top eigenvalue (8+2sqrt13)/3). [implication | independent_audit | class] Section 1.7 zonotope lower bound M W(S) ln2 from the trusted spectral laws; Section 1.8 selected-place transfer constants (tail, 2k expensive factors, term count tg/100, covering radius r/(2 lambda1*), rho Q>=24H/a); Section 1.9 two-bin envelope, T_4(1800009N) bound and tower-3 scalar obstruction arithmetic; Section 1.10 all-rank P_v-H inequalities incl. nonprincipal determinantal ideals. Checker replay 398,616 checks / 71 named mutations / digest 8721...9bd2 reproduced. In scope: 46 VERIFIED / 13 QUALIFIED / 0 REFUTED; 17 upstream items trusted_external_import."
  open_assumptions: "Trusted external imports (operator policy, not audited): upstream Adelic A.1(1-3), all T/H/A/V rows, the N copying inequality and the upstream Lean theorems. In-scope gates: transcription of the Lean scalar fields behind the Section 1.9 floor and budget test; explicit CAT(0) in the Section 1.3 tree reduction; real-tree proof of the probe-chain identity; tie-break for coincident sites in Section 1.7; the Section 1.8 -47tg/100 bookkeeping (slack only); transcription of the H direct-sum rule for Section 1.10 forced values."
  hunches: "none"
  refuted: "none (mathematical). Custody/editorial only: the ACTIVE_ERRATA L4-R9 row enumerates 6 of 7 keys; the checker has one duplicate predicate pair and 17 constant-predicate mutations."
  do_not_redo: "Do not re-derive the rank floor, J*, the Section 1.7 core, the Section 1.8 constants, the Section 1.9 envelope/obstruction or the Section 1.10 inequalities. Do not re-audit trusted upstream T/H/A/V/N lines or Lean theorems. IF a constant-equality mutation is counted as adversarial THEN discount it."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — third-family audit of every SI-side proof and barrier in Lane 4 R9, confirming all of them exactly and isolating the transcription, hypothesis and mutation-strength qualifications."
  audit_needed: "Verbatim quotation of the Lean scalar-field and budget lines behind Section 1.9; written real-tree proof of the Section 1.3 probe-chain identity; derivation of the Section 1.8 -47tg/100 charge."
  next_attack: "Quote Effective/Rational/Case.lean 21-31, Effective/Params.lean 14-35, 61-65, 92-95 and Effective/Price/Budget.lean 20-26 verbatim to close the two Section 1.9 transcription gates, then attack ln(1+64 s m*) <= (ln H)/200 at the scalar witness."
  deliverables_sha256:
    report: "attacks/wave-20/opus55_s2_w20_audit_l4r9_adelic_a1_abc_tower3.md 4b1b1df5a252a5ccda1e9384df7be005807e3ffc9683a2e1ef14fff4cd94a129"
    verifier: "attacks/checks/astra63_w20_lane4_r9_adelic_a1_and_abc_tower3_check.py dfe81da009194f9775505d1ef44613351cc90ac0654813bdff34b547e185d102"
    inbox: "wiki/inbox/20261213-043000_opus55-s2-w20_audit-l4r9-adelic-a1_02a9.md 692de90555f6d98741db7352e6e0c4d129b899baa252b5e6045380c6d2cd8fe2"
```

## Appendix A. Itemized verdict register

V = VERIFIED, Q = QUALIFIED, R = REFUTED, TI = `trusted_external_import` (operator policy, out of audit scope). In-scope totals: 46 V / 13 Q / 0 R; 17 TI.

|#|Target|Verdict|Basis|
|---:|---|:-:|---|
|1|§1.2 rank floor|V|Determinant expansion re-derived; exhaustive $E=1$|
|2|§1.2 equality family, $q=B=4$ witness|V|Rank $r/d$, rank-one blocks|
|3|§1.2 two-point loss $2\log_2(1+B/q)$|V|Direct|
|4|H-Mod1 quantifier order|V|$2^{-cn}2^{cn}$; ORDER witness|
|5|Three-scale reading T2684–2691|TI|Trusted import; not audited|
|6|§1.3 tree reduction|Q|Needs explicit CAT(0)|
|7|§1.3 median/orthogonal-ray factor 4|V|Cauchy–Schwarz|
|8|§1.3 32-permutation expander|V|Union bound $<1$|
|9|§1.3 lazy bipartite double half-gap|V|Spectrum $\pm$|
|10|§1.3 $M=1$ centre-on-segment, one-sided reading|V|Component argument|
|11|§1.3 chain no-backtracking, compactness|Q|Discrete test only|
|12|§1.4 $J_*$ upper bound|V|$\mathbb Q(\sqrt{13})$ exact|
|13|§1.4 planar lower bound, eigenvalue|V|Unit edges; $3\lambda^2-16\lambda+4$|
|14|§1.4 $t=2/5$, $135/71$, $31/16$|V|Exact|
|15|T2765–2819 tail|TI|Trusted import; not audited|
|16|T2820–2865 exponents|TI|Trusted import; not audited|
|17|T3167–3226 field split|TI|Trusted import; not audited|
|18|T3587–3642 telescoping|TI|Trusted import; not audited|
|19|T4988–5031 path-count cutoffs|TI|Trusted import; not audited|
|20|T5480–5515 self-feed $Z(u)=I+F(u)$|TI|Trusted import; not audited|
|21|T5516–5532 terminal parameters|V|Compatible with §1.2|
|22|Remaining 42 T rows|TI|Trusted import; not audited|
|23|H326–364 width normalisation|TI|Trusted import; not audited|
|24|H1342–1375 unbiased lifts, order|TI|Trusted import; not audited|
|25|H1402–1428 RMS, union bound|TI|Trusted import; not audited|
|26|H1429–1446 trace without division|TI|Trusted import; not audited|
|27|H1465–1485 CRT, auxiliary primes|TI|Trusted import; not audited|
|28|H1486–1501 archimedean rounding|TI|Trusted import; not audited|
|29|Remaining 43 H rows|TI|Trusted import; not audited|
|30|§1.7 zonotope, degeneracies|V|Fan refinement; spanning vectors|
|31|§1.7 sublinear placement bound|V|Translation invariance|
|32|§1.7 increments, dominated convergence|V|Monotone, $C\|g\|$|
|33|§1.7 final $MW(S)\ln2$|V|$\pm g$ pairing = checker identity|
|34|§1.7 coincident sites|Q|Tie-break omitted|
|35|§1.7 copying inequality|TI|Trusted import; not audited|
|36|H1763–1779 second moment|TI|Trusted import; not audited|
|37|§1.8 tail at $\iota$|V|$2^{t+t(H_0+1)-4tH_0}$|
|38|§1.8 $2k$ expensive, $t(w-g/2)$|V|$u+g\le u+\ell$|
|39|§1.8 term count $\le tg/100$|V|$2(15+\ell+\log_2D)\le40.96D$|
|40|§1.8 covering radius, codifferent, $\sqrt2$, disc sign|V|Banaszczyk, AM–GM|
|41|§1.8 weighted budget $-q+3tH$|V|$\rho Q\ge24H/a$|
|42|§1.8 trace error budget|V|$2^{-13tH}$, $2^{-2tH}$|
|43|§1.8 Laurent, uniform in $B$, $-47/100$|Q|Bookkeeping not derivable (slack)|
|44|§1.8 rate $O(H\log(1/g)/g)$|V|$24/a$|
|45|KC-OAI-1 narrowing (CERT)|V|Size kept; certificate dropped only|
|46|§1.9 goal algebra, $\beta$|V|Exact|
|47|§1.9 parameter-floor equivalence|Q|Transcription of Lean fields; converse V|
|48|§1.9 two-bin dominance|V|$\ln(E_*/(m-2))\ge1/E_*$|
|49|§1.9 $T_4(1800009N)$|V|Exponent chain|
|50|§1.9 scalar obstruction|V|$533333N>12n+91$|
|51|§1.9 Budget/Scale/Params reading|Q|Transcription gate; arithmetic V|
|52|V8180 helper floor|V|Integer count|
|53|V7942 grouped loss|V|Exhausted|
|54|Lean $\eta=1/(n+3)$, four exponentials|V|Exact|
|55|§1.9 tag axis `refuted`|Q|Schema misuse|
|56|§1.10 rank-two bad primes|V|$f+2|\det|$; random test|
|57|§1.10 strengthened lower bound|V|AM–GM, Cauchy–Binet|
|58|§1.10 gap upper bound|V|Power mean $p<2$|
|59|§1.10 nonprincipal, $h_F(\wedge^r)\ge0$|V|Local maxima; product formula|
|60|§1.10 scaling invariance|V|Direct|
|61|§1.10 "forced by the rules"|Q|Transcription of the H rule|
|62|§1.10 CW $d\ge25$, GM non-additivity|V|Monotone $d^3/(d-1)^2$|
|63|L4-R9-RANK|V|Exact|
|64|L4-R9-ORDER|V|Exact|
|65|L4-R9-TRACE|V|Exact (inert, not ramified, at 2)|
|66|L4-R9-INDEX|V|Exact; Gram $(m+1)I$|
|67|L4-R9-FINITE|Q|OA-05 V; OA-09 control tautological|
|68|L4-R9-TOWER|V|§1.9|
|69|Checker replay counts and digests|V|Reproduced|
|70|Report zero-sealed digest|V|`33c3…60e4`|
|71|No floating-point evidence|V|Grep; `Fraction`|
|72|Mutation strength|Q|17 constant predicates, one duplicate|
|73|Custody pins|Q|Not exercised (`--selftest`)|
|74|Gate C 0/6|V|No anchor movement|
|75|Bucket-1 holds `unchecked` items|Q|Schema|
|76|ACTIVE_ERRATA row 6 of 7, stale sentence|Q|Custody erratum|
