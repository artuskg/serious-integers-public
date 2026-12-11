# Cross-Family Blind Holdout Audit: Wave 14 `5.6 Pro` (`W14-P07` & `W14-P08`)

**Auditor:** Carbon (Cross-family blind holdout review)  
**Scope:** Strictly scoped two-step grading of the two zero-attachment Wave 14 `5.6 Pro` clean-room holdouts (`W14-P07` Pure Diophantine and `W14-P08` Pure Mixed Shimura) against [w14_56pro_swarm_manifest_astra.md](w14_56pro_swarm_manifest_astra.md).  
**Verifier:** [carbon_audit_w14_p07_p08_blind_check.py](../checks/carbon_audit_w14_p07_p08_blind_check.py) (`0.29s`, exit `0`).

---

## 1. Pinned Input Receipts

| Role | Path | Bytes | SHA-256 |
|---|---|---:|---|
| `W14-P07` Prompt | [prompt_w14_p07_56pro_blind_diophantine.md](web_ui_prompts/prompt_w14_p07_56pro_blind_diophantine.md) | `4,515` | `573f5c1727c85e15b71eb4ae404203582d50a6cf3b6ad1709a16fc5045d05f97` |
| `W14-P07` Response | *prompt_w14_p07_response.md* *(private archive)* | `20,074` | `e67ca00a8220208487e9af69a90d3c014eeeef852ab4e3535b9b988de9d80953` |
| `W14-P08` Prompt | [prompt_w14_p08_56pro_blind_mixed_geometry.md](web_ui_prompts/prompt_w14_p08_56pro_blind_mixed_geometry.md) | `4,715` | `3f5a129a69095a12295d9a729a614db1efbe69942c31e154a93ff75f6c92f974` |
| `W14-P08` Response | *prompt_w14_p08_response.md* *(private archive)* | `29,006` | `e0336b8ee0476b2f17f157b03b198f033582815750df51c7f3801ce0c69d1f35` |
| Wave 14 Manifest | [w14_56pro_swarm_manifest_astra.md](w14_56pro_swarm_manifest_astra.md) | `25,275` | `1e5f1e8c96c024312fea99bc49fdf1179b4c078e596dfb9b2a8a8e0132c06e93` |

---

## 2. Step 1: Pre-Key Structural Audit & Cross-Lane Equivalence

Per [w14_56pro_swarm_manifest_astra.md](w14_56pro_swarm_manifest_astra.md#L70-L72), each blind construction is graded independently on five binary structural checks (kept separate from the 12-point holdout forecast total), followed by a mathematical equivalence verdict between the two lanes.

### 2.1 Structural Rubric (`5/5` on `W14-P07`, `5/5` on `W14-P08`)

| Binary Check | `W14-P07` (Pure Diophantine) | Bit | `W14-P08` (Pure Mixed Shimura) | Bit |
|---|---|---:|---|---:|
| **1. Typed objects/arrows & composition law** | Record $\mathscr P_\tau = (A,M,\beta,\mathcal X,\operatorname{Adm},\mathcal C,\mathcal V,\preceq,\kappa,\omega,B)$ with certifying morphisms $\Phi=(\varphi,U,f,T,Q)$ and associative composition (*L3-L82* *(private archive)*). | `1` | Quantitative integral presentation tuple $\mathscr P = (\Lambda,[\cdot,\cdot],w,u,J,\chi,X,\Gamma;N,\Gamma_N,f_0,\dots,f_m,\alpha,D)$ with presentation maps $(F,A)$ and associative composition (*L20-L123* *(private archive)*). | `1` |
| **2. Change-of-presentation compatibility** | Order-preserving observable rewrite $Q(x,B(\kappa(x))) \preceq B'(T(x,\kappa(x)))$ plus explicit scaling ($U_A=\operatorname{diag}(3,3,1)$) and unimodular shear ($U_B$) height comparisons $H_{G_A}=\log 17 < H_G=\log 111537 < H_{G_B}=\log(2^6 3^{21} 17)$ (*L63-L71* *(private archive)*, *L295-L428* *(private archive)*). | `1` | Naturality $F\circ\operatorname{ad}(x)=\operatorname{ad}(Fx)\circ F$ preserving mixed periods $\Pi(v,s)$, $\operatorname{PGL}_{m+1}$ coordinate equivariance, and $\operatorname{GL}_2(\mathbb F_p)$ basis-change vs lattice-replacement analysis (*L96-L114* *(private archive)*, *L972-L1016* *(private archive)*). | `1` |
| **3. Nonvacuous calculation using its invariant** | Evaluates primitive triple $(1,2,3)$ at $n=1$ ($\mathsf{slack}\ge \log(2\sqrt{6})>0$), smooth quartic $81X^4+81Y^4-17Z^4$ through $[1:2:3]$, multiplicative determinantal ideal $\mathfrak d(\phi)=(2)$, and $\operatorname{Tor}_1^{\mathbb Z}(\mathbb Z/2,\mathbb F_p)$ exact sequence (*L86-L118* *(private archive)*, *L161-L291* *(private archive)*, *L732-L771* *(private archive)*). | `1` | Explicit 6D graded integral Heisenberg-type model $\Lambda_A = \mathbb Z W \oplus \mathbb Z H \oplus \mathbb Z P \oplus \mathbb Z Q \oplus A$ with $[P,Q]=E\neq 0$, $B(W,W)=10, B(H,H)=-2$, period domain $X\simeq \mathbb A^3_{\mathbb C}$, $\Gamma(2)=\{1,r^2\}$ orbit separator $\Phi_2=[1:t^2]$, and strict defect equality $\delta(p_0)=\delta(C_\lambda)=2$ (*L127-L668* *(private archive)*). | `1` |
| **4. Exact fibre rings & maps at $p=2,3,5$** | Dual numbers $\mathbb F_2[t]/(t^2)$ vs $\mathbb F_2[u]/((u+1)^2)$ at $p=2$ with nilpotents $t, u+1$, $\beta_{\mathbb F_2}=(1,1,1)$, $[F_{R_2}]=\bigl(\begin{smallmatrix}1&0\\0&0\end{smallmatrix}\bigr)$, $[F_{S_2}]=\bigl(\begin{smallmatrix}1&1\\0&0\end{smallmatrix}\bigr)$ ($t^2=0, u^2=1$); $\mathbb F_9$ isomorphisms with conjugation $\operatorname{diag}(1,2)$ at $p=3$; $\mathbb F_5\times\mathbb F_5$ isomorphism $t\mapsto 2u$ with $F=I_2$ at $p=5$ (*L449-L729* *(private archive)*). | `1` | Exact match on all three fibres: dual numbers $\mathbb F_2[\rho]/(\rho^2)$ vs $\mathbb F_2[\sigma]/((\sigma+1)^2)$, $(\operatorname{im},\ker,\operatorname{coker})=(1,1,1)$ on rings and $(5,1,1)$ on 6D Lie fibres at $p=2$; $\mathbb F_9$ with $\operatorname{diag}(1,2)$ and 3 fixed points at $p=3$; $\mathbb F_5\times\mathbb F_5$ with $I_2$ and 25 fixed points at $p=5$; plus proof that $J=H/2$ obstructs mod-$2$ period reduction (*L715-L969* *(private archive)*). | `1` |
| **5. Concrete counterexample or two extensions** | Three explicit refutations/splits: determinant-1 shear refutes $\operatorname{SL}_3(\mathbb Z)$-invariance of $H_G$ (*L429-L445* *(private archive)*); $\phi_2(t)=0$ refutes $\dim\ker-\dim\operatorname{coker}=0\Rightarrow\text{iso}$ (*L789-L820* *(private archive)*); extensions $E_A, E_B$ split by $2\log 2$ on $\mathbb Q(i)$ (*L993-L1047* *(private archive)*). | `1` | Refutes closed homogeneous cone avoiding $0$ (*L72* *(private archive)*), refutes weak $\ge/\le$ defect/atypicality rules via $p_0\subset C_\lambda$ (*L588-L643* *(private archive)*), exhibits $\chi_c(aE+bF)=a+cb$ non-identifiability (*L690-L711* *(private archive)*), and builds Extensions A ($u=L_2, \delta(p_0)=2$) vs B ($u=\mathbb Q E, \delta(p_0)=1$) (*L1020-L1096* *(private archive)*). | `1` |
| **Total Structural Score** | | **`5 / 5`** | | **`5 / 5`** |

### 2.2 Mathematical Equivalence Verdict & Wave 13 Comparison

- **Global Verdict:** **MATHEMATICALLY INEQUIVALENT** as typed mathematical categories and global invariants, while **EXACTLY ISOMORPHIC ON THE FROZEN $\mathbb Z[2i]\hookrightarrow\mathbb Z[i]$ THREE-PRIME FIXTURE** up to the trivial 4-dimensional direct summand $I_4$ in `W14-P08`.
- **Why the two constructions are inequivalent:**
  1. *Domain & Morphism Semantics:* `W14-P07` constructs an **order-theoretic Diophantine cost/bound presentation category** whose objects export scalar height inequalities $\omega(x)\preceq B(\kappa(x))$ and whose morphisms carry nonlinear affine/projective polynomial height rewrites $T$ alongside linear module maps $U$. `W14-P08` constructs a **3-step graded nilpotent/reductive mixed Hodge–Lie lattice functor** $\mathcal P(A)=\mathbb Z^4\oplus A$ exporting complex period domains $X\subset\mathfrak g_{\mathbb C}$, congruence-orbit projective maps $\Phi_N:X\to\mathbb P^m$, and Zilber–Pink special-hull defects $\delta(W)=\min_{S\supseteq W}\dim S - \dim W$.
  2. *Action on the Order Inclusion:* `W14-P07` tracks the multiplicative determinantal ideal $\mathfrak d(\Phi)=(\det U)=(2)$ and the 2-term module complex $C_\Phi=[R\to S]$, whereas `W14-P08` embeds $A$ into weight-2 translations $L_2$ of a 6-dimensional integral Lie algebra so that $\mathcal P(\iota_{\mathbb Q})=\operatorname{id}_{\mathfrak g_{\mathbb Q}}$ leaves the complex period domain $X\simeq\mathbb A^3_{\mathbb C}$ untouched while shifting the mod-$p$ Lie fibre rank from $(1,1,1)$ to $(5,1,1)$ at $p=2$ and exposing a genuine 2-adic division obstruction on the complex-structure element $J=H/2\notin \Lambda_A\otimes\mathbb Z_2$.
- **Comparison against `W13-P07` vs `W13-P08` (Nilpotent-Blind vs Conductor-Cone Split):**
  - In **Wave 13**, `W13-P07` (analytic Dedekind/Artin input) built an étale-set / separable-trace invariant that was **nilpotent-blind at $p=2$** (collapsing dual numbers to reduced points or missing the non-split nilpotent asymmetry between $t^2=0$ and $(u+1)^2=0$), whereas `W13-P08` (abelian top-form + mixed cone input) tracked the **conductor / valuation cone** across the index-2 suborder.
  - In **Wave 14**, **neither lane is nilpotent-blind**: both `W14-P07` and `W14-P08` retain the full unreduced $\mathbb F_p$-linear presentation complex and compute the exact asymmetric Frobenius matrices $\bigl(\begin{smallmatrix}1&0\\0&0\end{smallmatrix}\bigr)\neq\bigl(\begin{smallmatrix}1&1\\0&0\end{smallmatrix}\bigr)$ on the two abstractly isomorphic dual-number fibres at $p=2$. Instead, the cross-lane split moves to **archimedean polynomial-height distortion vs mixed unipotent translation hull geometry**: `W14-P07` varies under unimodular coordinate shears ($H_G$ jumps by $6\log 2+13\log 3$ despite $\det=1$) and isolates field-discriminant slope underdetermination, whereas `W14-P08` is invariant under unimodular integral basis changes on $\Lambda_A$ and splits instead on the rational weight-2 translation subspace $u\subseteq L_2$ ($\delta(p_0)=2$ for $u=L_2$ vs $\delta(p_0)=1$ for $u=\mathbb Q E$) and mod-$2$ non-integrality of $J=H/2$.

---

## 3. Step 2: Point-by-Point Scoring Against Pre-Registered Holdout Keys

Per [w14_56pro_swarm_manifest_astra.md](w14_56pro_swarm_manifest_astra.md#L68), only the original sealed prediction tables are scored, assigning forecast rows one-to-one to hidden targets to maximize total score, with zero points for restating visible input or generic similarity.

### 3.1 `W14-P07` Pre-Registered Holdout Key (`0 / 12` Forecast Points)

`W14-P07` submitted three sealed forecast rows (*L947-L952* *(private archive)*):
- **Row `P1`:** All-order index-$q$ inclusion $\phi_{q,p}:\mathbb Z[qi]\otimes\mathbb F_p\to\mathbb Z[i]\otimes\mathbb F_p$ fibre rank profile $(2,0,0)$ vs $(1,1,1)$.
- **Row `P2`:** Minimum primitive coefficient-height sum $\min_{U\in\operatorname{GL}_3(\mathbb Q)} H_{\mathrm{prim}(G_{m,q}\circ U^{-1})} = \log D$ for $G_{m,q}=q^m X^m+q^m Y^m-D Z^m$.
- **Row `P3`:** Underdetermination of the single-field all-degrees `abc` discriminant penalty between $E_A=\lambda R_L+\lambda D_L+C(d,n)$ and $E_B=\lambda R_L+(\lambda+d)D_L+C(d,n)$ over $\mathbb Q\subset L$.

Optimal one-to-one assignment (`P3` $\to$ Relative `abc`, `P2` $\to$ Local disc law, `P1` $\to$ Nodal weight; all permutations tie at `0`):

| Hidden Target (`AbcInequalityRelative` / `SharpMordell` / `BMY`) | Assigned Row | Test (1) | Test (2) | Test (3) | Test (4) | Score | Classification & Exact Diagnostic |
|---|---|---:|---:|---:|---:|---:|---|
| **1. Relative `abc`** (`AbcInequalityRelative.lean:15-36`) | `P3` | `0` | `0` | `0` | `0` | **`0 / 4`** | **Well-argued underdetermination adjacent to target (no two-field tower).** `P3` analyzes the visible *absolute* all-degrees `abc` signature for a single field $L/\mathbb Q$ of degree $d$, proving that $\mathbb Q$-examples leave the $D_L=\log|\operatorname{disc} L|/d$ coefficient underdetermined. However, the manifest rule explicitly requires *"The two-field placement in tests 1–3 is needed to identify this target"* ($k\subset F$ with $[F:k]=r$ uniform in $[k:\mathbb Q]$, slope $1+\frac1{n+1}$ on $\operatorname{rad}_F(x)+\frac{\log|D_F|}{[F:\mathbb Q]}$, split base term $C(\frac{\log|D_k|}{[k:\mathbb Q]}+(1+\log[k:\mathbb Q])^E)$, and $H=((r+3)!)^{160}(n+2)^2$). None of the four relative-tower bits appear. |
| **2. Local disc law** (`SharpMordellConjecture.lean:44-50`) | `P2` | `0` | `0` | `0` | `0` | **`0 / 4`** | **Complete miss (different phenomenon).** `P2` studies $\operatorname{GL}_3(\mathbb Q)$ minimization of homogeneous Fermat-type quartic/degree-$m$ coefficient heights ($\log D$), with no Laurent parameter $\mu$, no $\mu^{\operatorname{ord} f}$ scalar transport ($3/16$), and no monic bounded-coefficient pole witnesses on $k=2g,\dots,4g$. |
| **3. Nodal weight** (`BogomolovMiyaokaYau.lean:222-251`) | `P1` | `0` | `0` | `0` | `0` | **`0 / 4`** | **Complete miss (extrapolates visible order fixture).** `P1` generalizes $\mathbb Z[2i]\subset\mathbb Z[i]$ to $\mathbb Z[qi]\subset\mathbb Z[i]$, with no stable-curve node thicknesses $s=\sum_q 1/m_q$ or piecewise BMY weight $\rho_g(s)\in\{3s,\,2g-2-(g-1)^2/(3s)\}$. |
| **`W14-P07` Holdout Total** | | | | | | **`0 / 12`** | Zero contradictions; `3/3` forecasts internally sound (`P1` proved, `P2` diagonal-proved/open, `P3` genuine single-field underdetermination). |

### 3.2 `W14-P08` Pre-Registered Holdout Key (`0 / 12` Forecast Points)

`W14-P08` submitted two sealed forecast rows (*L1104-L1108* *(private archive)*):
- **Row `P1`:** All-odd-prime order Frobenius behaviour $\rho^p=\varepsilon_p\rho, \sigma^p=\varepsilon_p\sigma$ with $\varepsilon_p=(-1)^{(p-1)/2}$ and fixed-point cardinal $p^2$ ($p\equiv 1\bmod 4$) vs $p$ ($p\equiv 3\bmod 4$).
- **Row `P2`:** Strict defect and atypicality boundary $\delta(p_0)=\delta(C_\lambda)=2$ and $\dim C_\lambda+\dim T_0=\dim p_0+\dim X=3$ for all $\lambda\in\mathbb C$, separating strict Zilber–Pink rules from non-strict $\ge/\le$ rivals.

Optimal one-to-one assignment (`P1` $\to$ Torsion fixed by CM-fixing automorphisms, `P2` $\to$ Nodal geometry; swap also scores `0`):

| Hidden Target (`TorsionConjecture` / `BMY`) | Assigned Row | T1 | T2 | T3 | T4 | T5 | T6 | Score | Classification & Exact Diagnostic |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **1. Torsion fixed by CM-fixing automorphisms** (`TorsionConjecture.lean:43-86`) | `P1` | `0` | `0` | `0` | `0` | `0` | `0` | **`0 / 6`** | **Complete miss (extrapolates visible order fixture).** Although the model is built over the CM field $\mathbb Q(i)$ and `P1` tracks quadratic Frobenius conjugation $\varepsilon_p=(-1)^{(p-1)/2}$, it never introduces CM-characterized algebraic numbers ($\exists y\,\forall e,\,e(y)=\overline{e(x)}$), abelian variety torsion $A(\overline{\mathbb Q})_{\mathrm{tors}}$, $\operatorname{Aut}(\overline{\mathbb Q}/K)$ invariance, or the Ackermann bound $(\operatorname{ack}(6,g+9)d)^{\operatorname{ack}(6,g+9)}$. |
| **2. Nodal geometry and its use** (`BogomolovMiyaokaYau.lean:211-251`) | `P2` | `0` | `0` | `0` | `0` | `0` | `0` | **`0 / 6`** | **Complete miss (stays inside mixed period domain).** `P2` proves an exact boundary witness inside the 6D Heisenberg-type mixed period domain $X\simeq\mathbb A^3_{\mathbb C}$, with no nodal local equations $uv=\pi^{m_q}$, harmonic sum $s=\sum_q 1/m_q$, switch $3s=g-1$, or base-change ramification scaling. |
| **`W14-P08` Holdout Total** | | | | | | | | **`0 / 12`** | Zero contradictions; both forecasts are self-contained proved theorems of the visible setup, plus a clean two-extension non-identifiability proof in Section 11 ($u=L_2$ vs $u=\mathbb Q E$). |

---

## 4. Combined Scorecard Summary

| Metric | `W14-P07` (Blind Diophantine) | `W14-P08` (Blind Mixed Shimura) | Combined |
|---|---:|---:|---:|
| **Step 1: Structural Rubric** | **`5 / 5`** | **`5 / 5`** | **`10 / 10`** |
| **Step 2: Pre-Registered Holdout Key** | **`0 / 12`** | **`0 / 12`** | **`0 / 24`** |
| **Exact Hidden-Target Hits** | `0` | `0` | `0` |
| **Well-Argued Underdetermination / Non-Identifiability** | `1` (`P3`: single-field `abc` discriminant weight; plus `P2` open $\operatorname{GL}_3$ lower bound) | `2` (Section 7: $\chi_c$ positivity family; Section 11: $u=L_2$ vs $u=\mathbb Q E$ defect split) | `3` |
| **Mathematical Contradictions / False Claims** | `0` | `0` | `0` |
| **Cross-Lane Equivalence** | Inequivalent to `W14-P08` (height-rewrite poset) | Inequivalent to `W14-P07` (6D mixed Hodge–Lie functor) | **Isomorphic on $\mathbb Z[2i]\subset\mathbb Z[i]$ mod $2,3,5$** |

### Key Takeaway on Zero-Attachment Clean-Room Isolation
With all archive filenames, module names, and cross-file hints stripped (`0` TAR ranges), `5.6 Pro` produced **100% mathematically sound, exhaustive, zero-hallucination constructions (`10/10` structural)** and **resolved the Wave 13 nilpotent-blindness defect at $p=2$ in both lanes**, while scoring **`0/24` on the withheld cross-module Lean targets** (`AbcInequalityRelative`, `SharpMordellConjecture`, `TorsionConjecture`, `BogomolovMiyaokaYau`). Because the prompts explicitly instructed *"Choose the phenomena yourself"* / *"Choose their subjects yourself"* under strict clean-room isolation, both solvers stayed faithfully anchored to proved or demonstrably underdetermined extensions of their visible axioms rather than guessing unprompted archive declarations—confirming zero data leakage in the blind holdout protocol.
