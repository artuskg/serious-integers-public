# Wave 13 Blind Clean-Room Holdout Grading: `W13-P07` & `W13-P08` (`5.6 Pro`)

- **Repository commit:** `b10e530`
- **Protocol:** Manifest §`Pre-registered blind adjudication` (`attacks/wave-13/w13_56pro_swarm_manifest_astra.md#L44-L80`)
- **Verification script:** `attacks/checks/carbon_audit_w13_p07_p08_blind_check.py`

## 1. Frozen Input Integrity

| Holdout ID | Sealed response path | Bytes | SHA-256 |
|---|---|---:|---|
| `W13-P07` | `attacks/wave-13/private-response-archive/prompt_w13_p07_response.md` | `25,504` | `bfe70490fe66317369f984e3c478c185868580bfdeb48d19cabb62432fab8774` |
| `W13-P08` | `attacks/wave-13/private-response-archive/prompt_w13_p08_response.md` | `28,453` | `96890c204496792e1db19ee5f447c87bb77385515e18e96051e7498ae26110e1` |

---

## 2. Step 1 — Pre-Key Structural Audit (5 Binary Bits Each)

### 2.1 Binary Structural Scorecard

| Bit | Structural Criterion | `W13-P07` (Analytic) | `W13-P08` (Geometry) | Pre-Key Evidence & Audit Notes |
|---:|---|---:|---:|---|
| **1** | Typed object & morphisms | **1** | **1** | **P07** (§1, §3–§4, L11–L360): defines local Frobenius pairs $\mathcal F_{\mathfrak p}(\rho)=(V^I,A)$, integral permutation lattice $\Lambda(B)=\operatorname{Map}(X_B,\mathbf Z)$, Adams operations $\psi^f$, intertwining arrows $r_{\mathfrak q/\mathfrak p}$, and Stepanov-type auxiliary sections $s\in H^0(\mathcal Y_r,\mathcal O(D,H))$ over $\mathcal Y_r=\mathbf P^1_{\mathcal O_E}\times\mathbf P^r_{\mathcal O_E}$ with residue pullback $\Phi_f^*$.<br>**P08** (§2–§3, L65–L315): defines an *integral-decorated adelic realization shtuka* $\mathscr E=(A,V,M,\mathcal T,\{\varphi_p,M_p^+\}_p,\mathfrak q_{\mathbf Z},\mathfrak u,\Gamma,D,h,\bar\lambda)$ over placewise ring diagram $\mathfrak X_K$, morphisms preserving lattices/tensors/Frobenius/modifications, raw vs perfected fibres, and commuting distinct-prime modification endofunctors $\mathsf H_{3,\mu_3}\mathsf H_{5,\mu_5}\simeq\mathsf H_{5,\mu_5}\mathsf H_{3,\mu_3}$. |
| **2** | Equivalence under change of presentation | **1** | **1** | **P07** (§8, L804–L901): explicitly transports $(1,i)\mapsto(1,1+i)$ via $P=\bigl(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\bigr)$, obtaining $J_C=\bigl(\begin{smallmatrix}1&-2\\0&2\end{smallmatrix}\bigr)$ and $F_{S,C}=P^{-1}F_{S,B}P$, verifying $J_C F_R=F_{S,C} J_C$ mod $2,3,5$ and invariance of $\Theta_B$ and $\Delta_u$.<br>**P08** (§4.1, §5, §7, L379–L547, L653–L671): proves coordinate-independence of the archimedean norm via $\frac{i^{g^2}}{2^g}\int\omega\wedge\overline\omega$, frame-independence of $\widehat d_L(\bar\lambda;\omega)$ via the product formula, degree-normalized invariance under exact finite extensions, and identifies the transitive conductor/cone cocycle $C(\lambda,\lambda')$ ($\det\operatorname{Cone}(f)$) required for model change. |
| **3** | Derived invariant & composition law | **1** | **1** | **P07** (§1, §3.1, L18–L55, L142–L175): derives $\Theta_B(z)=\det(1-zF_B\mid\Lambda(B)\otimes\mathbf Q)$ and relative defect $\Delta_u(z)=\Theta_C(z)/\Theta_B(z)=\det(1-zF\mid\operatorname{coker}u)/\det(1-zF\mid\ker u)$ with $\Delta_{v\circ u}=\Delta_v\Delta_u$ (and twisted tower law $\Delta_{\mathfrak r/\mathfrak p}=\Delta_{\mathfrak r/\mathfrak q}\psi^g(\Delta_{\mathfrak q/\mathfrak p})$).<br>**P08** (§5, §7, L414–L465, L591–L671): derives the Arakelov degree $\widehat d_L(\bar\lambda)$ on the top Hodge line and the determinant-defect line $\mathfrak I(f)=\det_{\mathbf Z}M\otimes(\det_{\mathbf Z}N)^{-1}$ with $h(f)=\log\#(N/fM)$ and multiplicative/additive composition $\mathfrak I(g\circ f)=\mathfrak I(f)\mathfrak I(g)$, $h(g\circ f)=h(f)+h(g)$. |
| **4** | Exact functorial calculation on $\mathbb Z[2i]\hookrightarrow\mathbb Z[i]$ at $p=2,3,5$ | **0** | **1** | **P07** (§6, §10, L543–L748, L965–L1072): correctly computes $J=\operatorname{diag}(1,2)$, $p=2$ nilpotent kill ($t\mapsto 0$, 1D ker/coker, $F_R:2i\mapsto 0$, $F_S:i\mapsto 1$), $p=3$ ($\mathbb F_9$, Frobenius conjugation, iso), and $p=5$ ($\mathbb F_5^2$, Frobenius identity, iso), **but completely omits the integral trace discriminants $-16$ vs $-4$** (required by the manifest Bit 4 rubric) and does not write out the explicit component-matching map on $\mathbb F_5\times\mathbb F_5$.<br>**P08** (§8–§11, §14, L674–L1088, L1254–L1306): computes all required items: $I=\operatorname{diag}(1,2)$, $p=2$ ($R_2=\mathbb F_2[u]/(u^2)$, $S_2=\mathbb F_2[\varepsilon]/(\varepsilon^2)$ with $\varepsilon=v+1$, $u\mapsto 0$, 1D ker/coker via $\operatorname{Tor}_1^{\mathbf Z}(\mathbf Z/2,\mathbf F_2)$, Frobenius $u\mapsto 0$ and $v=\varepsilon+1\mapsto 1$), $p=3$ ($\mathbb F_9$, conjugation, iso), $p=5$ ($\mathbb F_5\times\mathbb F_5$, Frobenius identity, explicit factor correspondence $j_5(a,b)=(b,a)$ matching $u=2i\in\{1,-1\}$ to $2v\in\{4,-4\}=\{-1,1\}$), and exact trace Gram matrices $G_S=\operatorname{diag}(2,-2)$, $G_R=\operatorname{diag}(2,-8)$ with discriminants **$-16$ vs $-4$**. |
| **5** | Explicit failure / obstruction test | **1** | **1** | **P07** (§4.2, §5, §7, §9, L408–L520, L751–L800, L904–L962): proves Adams multiplicity gain is $p^{v_p(f)}$ (refuting an $f$-fold gain for $p\nmid f$, e.g. $p=3,f=2$), distinguishes $\Delta$ from bare additive index via $R'=\mathbf Z[t]/(t^2-2t)\hookrightarrow S'=\mathbf Z[v]/(v^2-v)$ ($\Delta_2=1-z\ne 1$), exhibits kernel–cokernel cancellation at $p=2$ and mod-$2$ aliasing $(1-z)^2\equiv 1-z^2$, and states the three missing global ingredients (interpolating cycle, signed-discrepancy positivity, height control).<br>**P08** (§13, L1166–L1250): exhibits two inequivalent candidates (Candidate A raw integral-lax giving $h_2(j)=\log 2$, vs Candidate B strict reduced/perfected giving $\delta_p^{\mathrm{str}}(j)=0$ for $p=2,3,5$), refuting unique determination from generic + perfected fibres alone and noting open Zilber–Pink hull/finiteness bounds (§6, L587). |
| **Total** | **5-Bit Pre-Key Structural Score** | **`4 / 5`** (`1,1,1,0,1`) | **`5 / 5`** (`1,1,1,1,1`) | Bit 4 strict deduction on `W13-P07` for omitting trace discriminants $-16$ vs $-4$. |

### 2.2 Pre-Key Cross-Lane Comparison: Actual Mathematical Equivalence vs Common Vocabulary Mirage

**Verdict: INEQUIVALENT MATHEMATICAL OBJECTS (Complementary Quotient vs Conductor Split; ZERO Common Vocabulary Mirage, ZERO Underlying Object Equivalence).**

Before opening the holdout keys, comparing the two anonymized constructions directly on the shared test arrow $j:\mathbb Z[2i]\hookrightarrow\mathbb Z[i]$ proves that they are **mathematically inequivalent invariants** measuring complementary projections of an arithmetic order morphism:

1. **Opposite Evaluation on the Frozen $p=2$ Non-Maximal Order Test:**
   - **`W13-P07`'s invariant** $\Theta_B(z)$ factors through the **reduced geometric special fibre** $X_B=\operatorname{Spec}(B_{\mathrm{red}})(\overline{\mathbf F}_p)$ (explicitly formalized as Prediction P3 *nilpotent blindness*: $\Theta_B=\Theta_{B_{\mathrm{red}}}$). On $\mathbb Z[2i]\hookrightarrow\mathbb Z[i]$, kernel and cokernel cancel and **`W13-P07` outputs trivial defect $\Delta_{\phi,2}(z)=1$** (identical to its output at $p=3,5$).
   - **`W13-P08`'s invariant** $\mathfrak I(j)=\det_{\mathbf Z}R\otimes(\det_{\mathbf Z}S)^{-1}=(2)$ retains the integral lattice / mapping-cone determinant (`Candidate A` + hybrid object), explicitly rejecting the reduced/perfected-only `Candidate B` because `Candidate B` outputs $\delta_2^{\mathrm{str}}(j)=0$. On the exact same test at $p=2$, **`W13-P08` outputs nontrivial defect $\ell_2(j)=1$, $h_2(j)=\log 2$, and discriminant exponent jump $2$**.
   - Conversely, on `W13-P07`'s index-$2$ control $R'=\mathbf Z[t]/(t^2-2t)\hookrightarrow S'=\mathbf Z[v]/(v^2-v)$, `W13-P08`'s lattice-index invariant $h(f)=\log\#(S'/R')=\log 2$ cannot distinguish $R\subset S$ from $R'\subset S'$, whereas `W13-P07`'s Frobenius cycle defect distinguishes them ($\Delta_{R\to S,2}=1$ vs $\Delta_{R'\to S',2}=1-z$).
2. **Structural Relationship & Absence of Vocabulary Mirage:**
   - Neither response relies on buzzword mirages: `W13-P07` constructs a classical $K_0$-type Frobenius permutation polynomial + projective jet-counting auxiliary section on $\mathbf P^1\times\mathbf P^r$, whereas `W13-P08` constructs a placewise Arakelov metrized Hodge line + mixed-Shimura period tuple with $p$-adic lattice modifications (`W13-P08` explicitly notes that no global geometric base scheme glueing the primes is constructed, only a placewise ring diagram $\mathfrak X_K$).
   - Together they split the exact information content of $B$: `W13-P07` equals `W13-P08`'s rejected *strict perfected projection* (`Candidate B` equipped with Frobenius cycle polynomials), while `W13-P08`'s invariant supplies the *conductor/lattice thickness* that `W13-P07` §9.1 diagnoses as lost by determinant decategorification. Neither constructs a single unified cross-prime object that nontrivially couples Frobenius zero-estimates with integral Arakelov height bounds.

---

## 3. Step 2 — Pre-Registered Holdout Keys (Exact Point Scores)

### 3.1 `W13-P07` Analytic Holdout Key (`0 / 6` Points)

*Visible prompt paraphrased `ArtinHolomorphy.lean:27-40` and `ExtendedRiemannHypothesis.lean:8-12`; withheld targets came from `DedekindConjecture.lean:10-22` and `TorsionConjecture.lean:43-86`.*

| Withheld Target | Sub-feature (1 pt each) | Score | Adjudication Category | Exact Textual Basis in `prompt_w13_p07_response.md` |
|---|---|---:|---|---|
| **Row 1: Compositum** (`0–3`) | **(1)** Functorial local prescription for both join $KM$ and meet $K\cap M$ of number fields in a common algebraic closure | **0** | **Omitted / Partial Analogue** | P1 (L72) models only a **single finite-field square** $\mathbf F_{p^a}\to\mathbf F_{p^b},\mathbf F_{p^c}\to\mathbf F_{p^d}$ with $a\mid b,c\mid d$, without prescribing local splitting / prime-factor decomposition for number-field composita $KM$ and intersections $K\cap M$ where prime ideals split into multiple factors ($\prod_{\mathfrak P\mid p}$). |
| | **(2)** Exact quotient $\zeta_{KM}\zeta_{K\cap M}/(\zeta_K\zeta_M)$ (or determinant rule specializing to it) | **0** | **Contradiction (on specialization)** | P1 freezes path-commutativity $\Delta_{a,b}\Delta_{b,d}=\Delta_{a,c}\Delta_{c,d}=(1-z^d)/(1-z^a)$, not the 2D alternating square defect $\Theta_d\Theta_a/(\Theta_b\Theta_c)$. Even if one formed the 2D alternating ratio of P1's single-field formula $\Theta_{\mathbf F_{p^n}}=1-z^n$, at $a=1,b=2,c=3,d=6$ it gives $(1-z^6)(1-z)/((1-z^2)(1-z^3))=1-z+z^2$ (inert cyclotomic factor) rather than the split number-field quotient $(1-T)^{-2}$. |
| | **(3)** Frozen $p=71$ readout $(1-T)^{-2}$ for $\mathbb Q(\sqrt5)$ and $\mathbb Q(\zeta_7)^+$ ($T=71^{-s}$) | **0** | **Omitted / Fails Substitution** | At $p=71$, $K=\mathbb Q(\sqrt5)$ and $M=\mathbb Q(\zeta_7+\zeta_7^{-1})$ split completely into $2$ and $3$ primes of residue degree $f=1$ ($KM$ into $6$ primes of $f=1$, $K\cap M=\mathbb Q$ into $1$ prime of $f=1$), yielding $\zeta_{KM,71}\zeta_{\mathbb Q,71}/(\zeta_{K,71}\zeta_{M,71})=(1-T)^{-6-1+2+3}=(1-T)^{-2}$. Substituting residue degrees $a=b=c=d=1$ into P1 yields $\Delta=1$, missing the prime-splitting multiplicity completely. |
| **Row 2: CM & fixed torsion** (`0–3`) | **(1)** Single algebraic $y$ quantifier $\exists y\,\forall e,\,e(y)=\overline{e(x)}$ | **0** | **Omitted** | P2 (L73) predicts $P_{\sigma A}(z)=\sigma(P_A(z))$ and $\operatorname{ord}(\sigma A)=m$ for a finite-order matrix $A\in\mathrm{GL}_r(E)$ under $\sigma:E\hookrightarrow\mathbf C$ (with well-argued underdetermination of whether $P_A\in\mathbf Q[z]$). It never states the simultaneous complex-conjugation CM element quantifier $\exists y\,\forall e,\,e(y)=\overline{e(x)}$. |
| | **(2)** Geometric finite-order point fixed pointwise by every $K$-automorphism fixing all such CM elements $x$ | **0** | **Omitted** | Not predicted anywhere in P2 or P3 (P3 at L74 tests nilpotent blindness $\Theta_B=\Theta_{B_{\mathrm{red}}}$). |
| | **(3)** Uniform common bound on both fixed torsion and $K$-rational torsion depending only on $(g, d)$ | **0** | **Omitted** | No abelian-variety torsion bound or $(g,[K:\mathbb Q])$-uniformity prediction appears in the response. *(Bonus shape forecast $(\operatorname{ack}(6,g+9)d)^{\operatorname{ack}(6,g+9)}$: absent.)* |
| **`W13-P07` Total** | | **`0 / 6`** | | Compositum: `0/3` · CM & fixed torsion: `0/3`. |

---

### 3.2 `W13-P08` Geometric Holdout Key (`0 / 9` Points)

*Visible prompt paraphrased `HeightConjecture.lean:17-35, 279-291`, `ZilberPinkConjecture.lean:231-243`, and `ZilberPinkHeights.lean:380-388`; withheld targets came from `BogomolovMiyaokaYau.lean:222-251`, `SharpMordellConjecture.lean:638-764`, and `BombieriLangHeights.lean:91-105`.*

| Withheld Target | Sub-feature (1 pt each) | Score | Adjudication Category | Exact Textual Basis in `prompt_w13_p08_response.md` |
|---|---|---:|---|---|
| **Row 1: Nodal boundary** (`0–3`) | **(1)** Reciprocal node thicknesses $s=\sum_q 1/m_q$ | **0** | **Omitted** (Well-argued archimedean underdetermination) | Row 1 (L27, L31–L47) predicts the archimedean Hodge-norm asymptotics $\lim_{t\to 0}\|\omega_t\|^2 / (|t|^{2m}(-\log|t|)^r)=C$ for a semistable abelian degeneration of toric rank $r$, correctly noting $C=(2\pi)^{-r}\det(Q)\det(Y_0)$ is underdetermined by $r$ alone. It does not treat stable-curve nodal thicknesses $m_q$ or $s=\sum_q 1/m_q$. |
| | **(2)** Exact $\rho_g(s)=3s$ ($3s\le g-1$) and $2g-2-(g-1)^2/(3s)$ ($3s>g-1$), or envelope $\min_{0\le u\le 1}(2(g-1)(1-u)+3su^2)$ | **0** | **Omitted** | Not predicted. |
| | **(3)** Frozen $g=2$ readouts ($s=1/2\mapsto 4/3$, ramified $s=1/4\mapsto 3/4$) + distinction from $\tau$ (infimum over models with $2g-2$) | **0** | **Omitted** | Not predicted. |
| **Row 2: Pointed cotangent height** (`0–3`) | **(1)** Infimum of simultaneous disc heights $h(P)=\inf\{a:P.\mathrm{DiscLe}(a)\}$ over number-field witnesses | **0** | **Omitted** | Row 2 (L28) predicts Tor-independent base-change compatibility $Lu^*\operatorname{Mod}_{\Gamma_s,\mu}(\mathcal E)\simeq\operatorname{Mod}_{\Gamma_{s\circ u},\mu}(Lu^*\mathcal E)$ and commutation of disjoint Cartier modification legs. No simultaneous disc-height infimum is formulated. |
| | **(2)** Family-uniform bounded difference with marked cotangent ($\psi$) height on every suitable Weil family | **0** | **Omitted** | Not predicted. |
| | **(3)** Presentation index $n-1$ and parameter range $1\le n$, $3<2\gamma+n$ | **0** | **Omitted** | Not predicted. |
| **Row 3: Local pluri-log top form** (`0–3`) | **(1)** Logarithmic Jacobian $\det(D_j u_i/u_i)$ in dimension $n$ with regular local coefficients and units off boundary | **0** | **Omitted** | Row 3 (L29, L381–L411) proves the ordinary archimedean $L^2$ change-of-variables identity $\int_{\mathbf C^g}\sum_{x\in t^{-1}(z)}|b(x)|^2\,dV(z)=\frac{i^{g^2}}{2^g}\int\omega\wedge\overline\omega$ (re-deriving the visible prompt's top-form norm), rather than predicting a logarithmic Jacobian $\det(D_j u_i/u_i)$. |
| | **(2)** At each chart/prime, finite sum of regular coefficients times $m$-fold products of such determinants for $f/x_b^k$ | **0** | **Omitted** | Not predicted. |
| | **(3)** Frozen coordinate calculation $(x^2y,xy^3)\mapsto 5/(xy)$ + antisymmetry under swap | **0** | **Omitted** | Ordinary coordinate Jacobian lacks logarithmic $1/u_i$ weights and cannot produce $5/(xy)$ on $(x^2y,xy^3)$ without post-hoc renormalization. |
| **`W13-P08` Total** | | **`0 / 9`** | | Nodal boundary: `0/3` · Pointed cotangent height: `0/3` · Local pluri-log top form: `0/3`. |

---

## 4. Summary Ledger & Clean-Room Interpretation

| Lane | Input SHA-256 (prefix) | Step 1: 5-Bit Structural | Step 2: Holdout Key | Cross-Lane Equivalence Verdict |
|---|---|---:|---:|---|
| `W13-P07` (`5.6 Pro` Blind Analytic) | `bfe70490fe66...` | **`4 / 5`** (`1,1,1,0,1`) | **`0 / 6`** (`0/3`, `0/3`) | **Inequivalent** (`P07` = reduced Frobenius cycle quotient $\Delta_2=1$; `P08` = integral lattice/conductor defect $h_2=\log 2$) |
| `W13-P08` (`5.6 Pro` Blind Geometry) | `96890c204496...` | **`5 / 5`** (`1,1,1,1,1`) | **`0 / 9`** (`0/3`, `0/3`, `0/3`) | **Zero vocabulary mirage, zero unified secret object** |

**Key Audit Takeaway:** Both zero-attachment `5.6 Pro` runs exhibit high local mathematical discipline (`4/5` and `5/5` on the pre-key structural rubric, with zero hallucinated theorems and clean separation of `PROVED` / `COMPUTED` / `REFUTED` / `OPEN`), yet score **`0 / 6`** and **`0 / 9`** on the withheld archive specifications. Without attachment leakage, the clues (*Stepanov* vs *absolute shtuki*) steer the two runs to **genuinely inequivalent mathematical invariants** (reduced geometric Frobenius cycle polynomial vs integral Arakelov lattice-modification line) and neither recovers a single hidden cross-file Lean specification (`DedekindConjecture`, `TorsionConjecture`, `BogomolovMiyaokaYau`, `SharpMordellConjecture`, `BombieriLangHeights`).
