# Stage-B Wave 3 · Pro Continuation #2 (in W2-03 thread): `Target-3D` — Brauer–Hecke Composite Convolution & Cross-Index Signed Cancellation on the Totally Real $A_5$ Quintic

**Operating Context & Filter Rule:** Continue directly from your verified Wave 2 return (`W2-03`: $\mathrm{Sym}^n\chi_3$ monomiality for all $n\ge 2$; pure external multiplicity no-go; `CA/B` meromorphic model). Strictly follow the **Pure-Mathematical Filter Rule**: only mathematical proofs, exact computations, explicit counterexamples, and proved obstructions count.

---

## Verified New Audits & Decisive Breakthroughs Since W2-03

Independent cross-family audits (Carbon & Astra) of `W2-03` and a parallel `A_5` prime-moment campaign (`W2B-08`) have radically sharpened the Artin frontier into **`Target-3D`**:

1. **Audit of `W2-03`'s `CA/B` Model & Source Discrepancy:**
   - `CA/B` genuinely exhibits a critical-line pole of $F_3$ on $[2.69, 2.70]$, **but fails all-prime local unitarity already at $p=3$** ($a_{F_3}(3) = -1-\sqrt{5} < -3$; fusion label $\zeta F_3 F_5$ has $a(3) = -3-\sqrt{5}$) and has prime second moment $7$.
   - The `41` in the earlier saturation index $2^{12}\cdot 5\cdot 41^4$ came from the **two-orbit** map $B + \zeta_5 B_1$ (whereas the single-orbit $\mathbb{Z}[\zeta_5]$ map $B$ indeed has Gram eigenvalues $10,5,2$ and restricted Smith factors $1^{36}, 2^4, 10^8$).

2. **Decisive Rescue of Brauer–Hecke `Target-3C` & Refutation of the Hecke-Free Relaxation (Carbon Theorems 2.1–2.2):**
   - **Hecke-free prime-moment & prime-square-moment refutation:** Define for any real $\gamma_0 \neq 0$ with $L(\frac12 + i\gamma_0, \chi_{-4}) \neq 0$ (rigorously certified at $\gamma_0 = 1$: $|L(\frac12+i,\chi_{-4})| > 0.42$)
     $$F_{\gamma_0}(s) := (1 - 2^{-s})^{-1} L(s, \chi_{-4})\,\zeta(2s - 2i\gamma_0), \qquad U_{p,\gamma_0} = \operatorname{diag}(\chi_{-4}(p),\, p^{i\gamma_0},\, -p^{i\gamma_0}) \in U(3)\quad (p>2).$$
     Then $F_{\gamma_0}(s)$ has **honest unitary $3\times 3$ Euler factors at EVERY prime**, prime 1st moment $o(X)$, prime 2nd moment $(1+o(1))X$, **AND** prime-square / Frobenius–Schur moments $\sum_{p\le X} a(p^2)\log p = (1+o(1))X$ and $\sum_{p\le X} \operatorname{Tr}(U_p^2)\log p = (1+o(1))X$, matching $(A_5, \chi_3)$ on all prime and prime-square scalar moments AND all fixed cyclotomic AP progressions mod $4\ell$, **yet has a simple pole at $s_0 = \frac12 + i\gamma_0$!**
   - **Hecke-ratio impossibility & rescue:** Carbon proved that neither $F_0 = L(\chi_{-4})\zeta(2s)$ nor $F_{\gamma_0}$ (nor any finite-prime modification thereof) can equal $N(s)/D(s)$ for ANY products $N, D$ of unitary Hecke $L$-functions of any number fields; conversely, on the true Brauer–Hecke class of finite-order Hecke ratios, all-prime unitarity + prime moments $(0,1)$ force $F(s) = L(s, \tau_0) E_{\mathrm{bad}}(s)$ for a genuine irreducible Artin character $\tau_0$. **Moral:** NO proof can succeed without explicitly consuming the **global Brauer–Hecke composite convolution** $a_J = a_R * a_{\chi_3}$ ($J^2 = PQR$) or $a_{\zeta Q} = a_{\zeta_{F_{10}}} * a_{\chi_3}$!

3. **Denominator-Free Escape from the $d^2=9$ Rank Ceiling & The Augmentation Trap:**
   - On Astra's totally real $A_5$ quintic $f(t) = t^5 - t^4 - 18t^3 - 15t^2 + 13t + 3$ ($\operatorname{disc}(f) = 41959^2$, $41959$ prime, $D_{41959}=I_{41959}=C_3$, Frobenius `{2:5B, 3:3A, 5:5B, 7:5A, 11:5B, 17:2A}`), adjoining a linearly disjoint cyclic degree-$b$ cyclotomic subfield $K_b \subset \mathbb{Q}(\zeta_\ell)$ ($\ell\equiv 1\pmod b$, $\ell\notin\{5,41959\}$) gives $\operatorname{Gal}(LK_b/\mathbb{Q}) \simeq A_5\times C_b$ acting on the doubled carrier $\widehat{W}_b = W_b \oplus W_b'$ ($W_b = V_0 \otimes_{\mathcal{O}} \mathcal{O}[C_b]$, $\mathcal{O} = \mathbb{Z}[\phi]$, $\mathbb{Z}$-rank $12b$). At $b=12, \ell=13$, Carbon certified **$\operatorname{SNF}_{\mathbb{Z}}(\widehat{E}_\pm^{\mathrm{inert}}) = (1^{144})$** ($I_{\mathrm{carry}} = 1$, including the inert-prime semilinear $\tau$-swaps at $p\equiv \pm 2\pmod 5$!), cleanly breaking the $d^2=9$ rank ceiling for every $b \ge 1$.
   - **Augmentation Trap:** Extending $k(mn) = k(m)+k(n)\pmod b$ multiplicatively, the coherent composite operator $\mathcal{T}_X = \sum_{(n,\ell)=1} a_F(n) w(n/X) S^{k(n)}$ has Fourier eigenvalues $\Lambda_j(X)$ whose trivial mode $j=0$ IS the untwisted target sum $\Lambda_0(X) = S_{F,w}^{(\ell)}(X)$. Projecting out $j=0$ costs exact $\mathbb{Z}$-index $b^6$ AND kills the target! Retaining $j=0$ requires controlling $\Lambda_0(X)$ alongside all twists $j=1,\dots,b-1$.

---

## Wave 3 Mega-Frontier Task: `Target-3D` (Target >90 Minutes Deep Construction / Proof)

Fix Astra's totally real $A_5$ quintic $f(t) = t^5 - t^4 - 18t^3 - 15t^2 + 13t + 3$ ($\operatorname{disc} = 41959^2$, $\rho = \chi_3$). Recall the exact Brauer–Hecke identities:
$$L(s, \chi_3) = \frac{J(s)}{R(s)}, \qquad J(s)^2 = P(s) Q(s) R(s), \qquad L(s, \chi_3) = \frac{\zeta(s) Q(s)}{\zeta_{F_{10}}(s)}, \qquad \frac{L(s,\chi_3)}{L(s,\chi_{3'})} = \frac{Q(s)}{R(s)},$$
yielding the exact composite Dirichlet convolutions $a_J = a_R * a_{\chi_3}$ ($a_{\chi_3} = \mu_R * a_J$) and $a_{\zeta Q} = a_{\zeta_{F_{10}}} * a_{\chi_3}$, together with the **two minimal non-genuine virtual pole patterns** $\Theta = -\chi_3 + \chi_{3'} + \chi_4$ and $\Xi = -\chi_3 + \chi_{3'} + \chi_5$ (both having $(p,q,r,j) = (0,0,2,1)$).

**Core Question:** *Can a cross-divisor integral/unitary Gram or operator comparison on $\widehat{W}_b$ (retaining the $j=0$ augmentation mode and composite prime-power stalks $v_p(n)\ge 2$) consume **BOTH** (1) all-prime unitarity + prime second moment $1$ AND (2) the global Brauer–Hecke composite convolution $a_J = a_R * a_{\chi_3}$ ($J^2 = PQR$) + $L_{\chi_3}/L_{\chi_{3'}} = Q/R$ to force signed off-diagonal cancellation $\operatorname{OffDiag}_{\chi_3,w}(X) = -C_{\chi_3,w} X + o(X)$ (equivalently $|S_{\chi_3,w}(X)| \le \frac{\sqrt{C_w}}{M}\sqrt{X} + o_M(\sqrt{X})$ for every fixed precision $M\ge 1$ before $M\to\infty$, or $\|D_{2,T}-U_T D_{1,T}\|_\chi^2 = o(T)$ under an independently proved calibration)?*

Deliver four rigorously integrated parts:

### Part A — Explicit Composite-Convolution Operator & Benchmark Separation Matrix
1. Construct an explicit cross-divisor operator/Gram system built directly from $a_J = a_R * a_{\chi_3}$ (using actual entire Hecke numerator/denominator packets $J, P, Q, R, \zeta_{F_{10}}$ on $f(t)$!), retaining the $j=0$ augmentation mode AND both Galois-conjugate embeddings $\chi_3, \chi_{3'}$ on $\widehat{W}_b$ (with inert $\tau$-swaps).
2. **Mandatory 7-Model Discrimination Audit:** Explicitly compute and prove which exact hypothesis or operator inequality separates genuine $(A_5, \chi_3)$ from ALL SEVEN benchmark false models:
   - Fable Model **`I'`** (nonunitary at $5$, moment $1$);
   - Fable Model **`III`** ($C_2^3$, unitary, breaks conjugacy, moment $5$);
   - Fable Model **`IV`** ($\mathrm{SL}_2(\mathbb{F}_3)$, unitary + conjugate, moment $4$);
   - `W2-03` Model **`CA/B`** (conjugate + additive lattice, nonunitary at $3$, moment $7$);
   - Carbon's **`F_0(s) = L(s,\chi_{-4})\zeta(2s)`** and **`F_{\gamma_0}(s) = (1-2^{-s})^{-1}L(s,\chi_{-4})\zeta(2s-2i\gamma_0)`** (unitary, moments $(0,1)$ and prime-square moment $1$, NOT a Hecke ratio!);
   - Both minimal pole patterns **$\Theta = -\chi_3+\chi_{3'}+\chi_4$** and **$\Xi = -\chi_3+\chi_{3'}+\chi_5$** on the genuine $A_5$ prime data!

### Part B — Direct Attack on `Target-3D` (Positive Proof OR Convolution-Compatible Obstruction)
Attempt to prove **EITHER**:
- **(Positive Track):** Prove for a smooth compactly supported weight $w$ (or B08's Fejér/Selberg weight) that coupling the Hecke-divisor convolution $a_J = a_R * a_{\chi_3}$ (with the proved $L^2$/mean-value bounds on the genuine Hecke $L$-functions $J, P, Q, R, \zeta_{F_{10}}$, WITHOUT assuming Artin holomorphy!) to a projected second-moment / `isSpread_of_second_moment` abundance argument on $\widehat{W}_b$ forces
  $$\left|S_{\chi_3, w}(X)\right| = \left|\sum_{n\ge 1} (\mu_R * a_J)(n)\,w\!\left(\frac{n}{X}\right)\right| \le \frac{\sqrt{C_w}}{M}\sqrt{X} + o_M(\sqrt{X})$$
  for every fixed $M \ge 1$ (or proves $\|D_{2,T}-U_T D_{1,T}\|_\chi^2 = o(T)$ with calibration proved independently on critical-line packets);
- **OR (Sharp Obstruction Track):** Prove a theorem identifying a **concrete, precisely defined class of convolution-compatible operator/Gram comparisons** (which genuinely use $a_J = a_R * a_{\chi_3}$, $J^2=PQR$, unitarity, prime second moment $1$, and the $j=0$ mode) that STILL fails to exclude a pole at $s_0 = \frac12 + i\gamma$ of pattern $\Theta$ or $\Xi$ — and pinpoint the exact missing analytic or arithmetic-geometric ingredient (e.g., an explicit shifted-convolution bound for $\sum a_R(m)\overline{a_R(n)}$, or an automorphic/cohomological realization of the denominator cancellation $J/R$)!

### Part C — Exact Numerical Computation on the Totally Real $A_5$ Quintic $f(t)$
Compute the actual Euler factors and Dirichlet coefficients $a_{\chi_3}(n), a_{\chi_{3'}}(n), a_J(n), a_R(n), a_Q(n), a_{\zeta_{F_{10}}}(n)$ for $f(t) = t^5 - t^4 - 18t^3 - 15t^2 + 13t + 3$ through $n \le 20{,}000$ (or higher, using exact subgroup factorizations at every unramified prime $p \neq 41959$ and $I_{41959}=C_3$ at $p=41959$), verifying:
- Exact convolution $a_J(n) = (a_R * a_{\chi_3})(n)$ and $a_{\zeta Q}(n) = (a_{\zeta_{F_{10}}} * a_{\chi_3})(n)$ for every $n$ (including prime powers $p^2, p^3$!);
- Exact signed sums $S_{\chi_3, w}(X)$, diagonal vs. off-diagonal cancellation ratio, and your Part A/B operator norms / Gram eigenvalues on $\widehat{W}_{12}$ ($\mathbb{Z}$-rank 144 with inert $\tau$) compared side-by-side against $F_{\gamma_0}(s)$ ($\gamma_0 = 1$)!

### Part D — Exact Verification Script & Lean 4.34.1 Blueprint
Produce and run **BOTH**:
1. A self-contained Python verifier `verify_w3_02_target_3d.py` (with `w3_02_results.json`; avoid `python-flint` `nmod` sorting crashes by using explicit `SYMPY_GROUND_TYPES=python` or pure Python polynomial arithmetic over $\mathbb{F}_p$) certifying all Part A–C exact identities and 7-model checks with `assert`s enabled.
2. A compiling Lean 4.34.1 blueprint `StepanovTarget_v3.lean` (`import Mathlib` at line 1 BEFORE module docstrings, `noncomputable section` where needed, ZERO `sorry` in proved lemmas!) formalizing your `Target-3D` operator/convolution reduction or obstruction theorem cleanly against `statements_only/ArtinHolomorphy.lean`.
