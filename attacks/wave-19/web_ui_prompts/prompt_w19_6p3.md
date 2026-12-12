# Wave 19 Flagship Frontier Problem Set #3 (W19-6P3): Reducible Self-Square Artin Positivity, Z5 Adjoint-Selmer 2-vs-Odd Wall, Finite-vs-Asymptotic Stabilization & 7-Cluster Foundational Synthesis

You are provided with the unmodified 41-file Lean 4 archive `statements_only.tar` (`346,624` bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`). Work purely from first mathematical principles and exact literal inspection of the Lean statements inside `statements_only.tar`.

Every proof, construction, counterexample, or obstruction must be **100% rigorous, self-contained, and verified with exact symbolic/rational arithmetic where applicable**. Explicitly separate **(List B) Proved Load-Bearing Claims** from **(List A) Open Technical Gaps / Unresolved Steps**, and emit a concise **Gate C Strength Ledger** mapping every proved arrow against the 6 canonical anchors (`ABC`, `Axiom D`, `ERH`, `Artin`, `Dedekind`, `GEOM`) with zero inflation of local/benchmark results into universal claims and zero gap-reduction credit for renamings.

---

## Certified Starting Baseline (Do Not Re-Prove)

1. **Symmetric Universal Stabilization Duality (Cross-Family Certified):**
   - **Geometric/Local & Global:** For every $g$-dimensional abelian variety $A/K$ over any finite $K/\mathbb Q_p$, the fixed-field logarithmic threshold satisfies $\alpha_K(A^d) = d \cdot s(A)$ for all $d \ge d_0(A)$, where **$d_0(A) \le C(g)$ depends ONLY on dimension $g$** (independent of $K, p, e_K$! Specifically $d_0(E) \le 6$ sharply with $d_0(E)=6 \iff Q_8$ over $\mathbb Q_2$, and **$d_0(A) \le 428$ for every abelian surface**, while every computed surface so far has $d_0 \le 4$, including exact $\operatorname{Jac}(C_{\mathrm{Bolza}})$ sequence `29/16, 51/16, 73/16, 6`, $d_0 = 4$). Globally, the symplectic Minkowski divisor $B_g$ eliminates the entire `⨅ (L'/L)` base-change quantifier from literal degree-1 `LangSilvermanConjecture.relFaltingsHeight`: $h_L^{\mathrm{fixed}}(A^{B_g}) = B_g \cdot \operatorname{relFaltingsHeight}(A)$ (`D(1) = 12` sharp, principally polarized surface `D(2) = M(2) = 720` sharp). Meanwhile, smooth abelian torsors satisfy $c_\infty(T) = \alpha_L(T) - s(A)$ (e.g. `5/36` on $x^3+3y^3+9z^3=0$ over $\mathbb Q_3$), and the diagonal Fermat K3 $X_4: x^4+y^4+z^4+1=0$ over $\mathbb Q_2$ has $s = 11/8, \alpha_1 = 7/4, c_\infty \in [1/4, 3/8]$ (whereas $\operatorname{Km}(E_1 \times E_1)$ has $d_0 = 1$).
   - **Analytic/Global:** For every finite Galois extension $E/K$ and every finite-dimensional representation $\rho$, $L(s, \rho^{\otimes d}) / \zeta_K(s)^{a_{\rho,d}}$ is unconditionally entire for all $d \ge d_0(G, \rho)$ via nontrivial cyclic/abelian Hecke induction ($A_5$: `4,4,2,1`; $\mathrm{SL}_2(5)$ spin doublets: `12`). Pure powers NEVER close a proper cone; noncyclic abelian subgroups are strictly necessary (e.g. $\varepsilon \otimes V_3$ on $C_2 \times A_5$). Full monomial Weil positivity kills off-line irreducible orders, yet on $\operatorname{Re} s = 1/2$ a simple pole survives all monomial Weil + Landau + subgroup-tower + symmetric-power ($k \ge 2$) + stabilized tensor constraints (`6` irredundant $A_5$ facets, minimum `2` compensating zeros on `3a`; `11` $\mathrm{SL}_2(5)$ facets, minimum `1` zero on `2a`). **HOWEVER, spectral positivity for every *reducible* self-square $L(s, V \otimes \bar V)$ rules out any pole whenever $\zeta_K(s_0) \ne 0$.**

2. **`Z5` High-Quality `ABC` Congruence Localization & Adjoint-Selmer Equivalence:**
   - On semistable Frey curves ($32 \mid abc$, squarefree $N = \operatorname{rad}(abc)$), both the component factor and the collective old/new gluing index satisfy `comp = c^{o(1)}` and `u_old = c^{o(1)}` (`u_old <<_\varepsilon N^{8/3+\varepsilon}`).
   - Consequently, at fixed $\omega(N)$, ANY hypothetical `ABC` failure $c \ge N^{1+\delta}$ forces:
     $$2^{v_2(r_{\mathrm{new}})} \prod_{\ell\text{ odd}} S_\ell(F) \ge N^{2 + \delta - o(1)}$$
     directly on the original Frey curves (including reducible `3`), where $S_\ell(F)$ is the strict torsion adjoint Selmer order; a genus-4 pullback gives a two-way equivalence between qualitative rational `abc` and the $N^{2+\varepsilon}$ bound on the irreducible-3 family.
   - Empirically across 468 triples (up to record $q = 1.62599$ at $121 + 48{,}234{,}375 = 48{,}234{,}496$, $N = 53{,}130$, $r_{\mathrm{new}} = 2^7 \cdot 315$), the input power of 2 does NOT determine whether $2^{v_2(r_{\mathrm{new}})}$ or $r_{\mathrm{new}}^{\mathrm{odd}}$ absorbs the growth (e.g. $7 + 181^2 = 2^{15}$ at $N = 2{,}534$ has wholly odd $r_{\mathrm{new}} = 3^2 \cdot 5^3 = 1125$, $v_2(r_{\mathrm{new}}) = 0$).
   - Exact `E^{12}` bridge: $m_f = \frac{c_f^2 N L(1,\mathrm{Sym}^2 f)}{2\pi \prod_{p^2\mid N} L_p(1,\mathrm{Sym}^2 f)} e^{H_{12}/6} \gcd(|\Delta_O|,|c_4(O)|^3)^{1/6}$.

3. **Certified 41-File Generator Register & Anti-Forgetting Obstructions:**
   - Certified minimal generating sets in the documented proof register: **`K_qual = 22`** (computable free constants) and **`K_exact = 28`** (literal archive statements), organized into **7 clusters**: (1) Geometric Heights, (2) Approximation & Polynomial Values, (3) Analytic $L$-Functions, (4) Class Fields (`U_F`), (5) Shimura Incidence (`ZilberPink*`), (6) Galois Images & Torsion (`SerreUniformity`, `TorsionCM`), (7) Additive Expansion (`ErdosSzemeredi`, recently bridged at `12/11` from uniform genus-3 point counts).
   - Closed routes that must NOT be revived without explicitly escaping their proved hypotheses: arbitrary rank-1 `Z5` carrier (`phi_P = 1/rad(abc)`), rational/algebraic Wronskian (Lemma R), 5 unenriched foundational geometries (Buium / Breuil–Kisin / Liquid / Connes–Consani / IUT), finite-order vertical growth (`T-4^{++}`), fixed-lattice `E^{12}` height-to-conductor bounds, and single-moment `H3` (`> 10.70 > 2/\sqrt 5`).

---

## Four Precision Frontier Targets

### PART I — Reducible Self-Square Artin Positivity: Anti-Circularity, $\zeta_K(s_0) = 0$, & Quadratic/SDP Cone Obstruction
Inspect `ArtinHolomorphy.lean`, `DedekindConjecture.lean`, and `ExtendedRiemannHypothesis.lean` inside `statements_only.tar`.
1. **What Happens When $\zeta_K(s_0) = 0$?**
   - We know spectral positivity for every reducible self-square $L(s, V \otimes \bar V)$ rules out any pole of $L(s, \rho)$ at $s_0$ whenever $\operatorname{ord}_{s_0} \zeta_K = 0$.
   - Decide sharply: **if $\operatorname{ord}_{s_0} \zeta_K = m \ge 1$ (a pole of $L(s, \rho)$ sitting right on top of a zero of $\zeta_K$!)**, does positivity of $\operatorname{ord}_{s_0} L(s, V \otimes \bar V) \ge 0$ for ALL reducible $V$ STILL rule out a pole of $L(s, \rho)$ (e.g., by choosing $V = \rho \oplus \tau$ with $\operatorname{ord}_{s_0} L(s, \tau \otimes \bar\tau)$ minimal, or twisting by a 1-dimensional Hecke character $\psi$ with $L(s_0, \psi) \ne 0$!), **OR** can a pole of $L(s, \rho)$ survive at a zero of $\zeta_K(s)$? Compute the exact feasible integer order vectors for $G = A_5$ and $G = \mathrm{SL}_2(5)$ when $n_1 \ge 1$!
2. **The Exact Quadratic/SDP Cone & Anti-Circularity Theorem:**
   - For a reducible representation $V = \sum_{\chi} c_\chi \chi$ ($c_\chi \in \mathbb Z_{\ge 0}$), the self-square order is the quadratic form $Q_n(c) = \sum_{\chi, \psi} c_\chi c_\psi \, n(\chi \otimes \bar\psi) = \sum_{\pi} \langle V \otimes \bar V, \pi \rangle n_\pi$.
   - **CRUCIAL QUESTION:** Which pairs $V \otimes \bar V$ actually lie inside the **unconditionally entire** cone $B_{\mathrm{full}}$ (or $U_{\mathrm{full}}$ of Hecke $L$-functions + stabilized tensor powers $F_d$)?
   - On $G = A_5$, $S_5$, and $\mathrm{SL}_2(5)$, explicitly compute:
     (a) The **EXACT set of unconditionally entire reducible self-squares** $V \otimes \bar V$ (i.e. $P(V \otimes \bar V) \in B_{\mathrm{full}}$ or $M_{\mathrm{full}}$!),
     (b) Whether requiring $Q_n(c) \ge 0$ ONLY on unconditionally entire self-squares (plus ALL monomial Hecke $L$-functions and ALL $F_d$, $d \ge d_0$) kills ANY of the critical-line pole witnesses on $A_5$ or $\mathrm{SL}_2(5)$, **OR** prove cleanly that EVERY pole-killing reducible self-square $V \otimes \bar V$ (such as $(\mathbf 1 \oplus \rho) \otimes (\mathbf 1 \oplus \bar\rho)$!) MUST contain an unproved cross-term outside $B_{\mathrm{full}}$ — pinning down the exact minimal missing analytic input (the quadratic cross-term `L(s, \rho \otimes \bar\tau)`!)!

### PART II — The `Z5` `2`-Primary vs Odd Adjoint-Selmer Wall & Sharpest Unconditional Bound on $m_f(N)$
Inspect `AbcInequalityRationals.lean`, `SzpiroConjecture.lean`, and `HeightConjecture.lean` inside `statements_only.tar`.
1. **Can an `ABC` Violation ($c \ge N^{1+\delta}$) Hide Entirely Inside `2^{v_2(r_new)}` (`r_new^{odd} = N^{o(1)}`)?**
   - Recall at fixed $\omega(N)$: if $r_{\mathrm{new}}^{\mathrm{odd}}$ is subpolynomial, then $D_2 = 2^{v_2(r_{\mathrm{new}})} \ge N^{2+\delta-o(1)}$ and the other same-sign mod-2 congruent newform orbits must have total degree $\ge 5$.
   - Analyze from first principles (using **Sturm's bound, 2-adic Hecke algebras $\mathbb T_{\mathfrak m}$, Merel / Calegari–Emerton / Ribet mod-2 multiplicity, Brandt/Petersson norms, and 2-Selmer ranks of $E_{a,b,c}$**):
     - What is the **SHARPEST PROVED UNCONDITIONAL UPPER BOUND** on $v_2(r_{\mathrm{new}})$ (or $v_2(m_f)$) for a semistable Frey curve of squarefree conductor $N$ (in terms of $N$, $\dim S_2^{\mathrm{new}}(\Gamma_0(N))$, and $\omega(N)$)?
     - Can you prove $2^{v_2(r_{\mathrm{new}})} \le N^{O(1)}$ — or better, **$2^{v_2(r_{\mathrm{new}})} \ll_\varepsilon N^{2+\varepsilon}$** — thereby proving that ANY fixed-power `ABC` failure MUST force polynomial **ODD** adjoint-Selmer growth $\prod_{\ell\text{ odd}} S_\ell(F) \ge N^{\eta}$?! **OR** exhibit the exact 2-adic Hecke-algebra / Brandt-lattice mechanism that prevents an unconditional polynomial bound on $2^{v_2(r_{\mathrm{new}})}$?!
2. **Sharpest Unconditional Upper Bound on $m_f(N)$ & Exact Gap to $N^{2+\varepsilon}$:**
   - Using ONLY unconditional theorems (Stewart–Yu `2001` / Baker–Wüstholz / Pastén `2024` sub-exponential `abc` & $S$-unit bounds + Hoffstein–Lockhart / Iwaniec–Li `L(1, Sym^2 f) \ll_\varepsilon N^\varepsilon$ + exact `E^{12}` bridge identity), compute the **EXACT sharpest unconditional upper bound** on $\log m_f(E)$ as a function of $N$ for semistable Frey curves $E_{a,b,c}$ (explicit exponent of $N$ in $\log m_f \ll N^{\theta}$!), AND compare it quantitatively against the target $\log m_f \le (2 + \varepsilon)\log N + O_\varepsilon(1)$!

### PART III — Sharp Abelian Surface `d_0(A_2)` (`4..428`!) & The Finite-vs-Asymptotic Stabilization Dichotomy
Inspect `LangSilvermanConjecture.lean` and `HeightConjecture.lean` inside `statements_only.tar`.
1. **Slashing `428` & Hunting Higher-$d_0$ Abelian Surfaces ($g = 2$):**
   - For $g = 1$, sharp $\max d_0(E) = 6$ (`Q_8` over $\mathbb Q_2$). For $g = 2$, we currently have $4 \le \max d_0(A_2) \le 428$ (with `Jac(C_Bolza)` at exact `4`!).
   - **Attack BOTH ends:**
     - **(Lower bound):** Construct explicit wildly-ramified abelian surfaces over $\mathbb Q_2$ or $\mathbb Q_3$ (products like $E_1 \times E_0$, wild twists, OR simple genus-2 Jacobians with larger wild inertia groups inside $\mathrm{Sp}_4(\mathbb Z)$ such as order `16, 24, 32, 48, 64`!) and compute their exact stabilization dimension $d_0(A_2)$! Can ANY abelian surface exceed $d_0 = 6$ (recall $E_1 \times E_1$ had $d_0 = 3 < 6$, whereas $E_1$ had $d_0 = 6$ — wait: what is exact $d_0(E_1 \times E_{\mathrm{good}})$?! On $E_1 \times E_{\mathrm{good}}$, $E_{\mathrm{good}}$ contributes zero saving/cost, so **DOES $E_1 \times E_{\mathrm{good}}$ ALREADY HAVE EXACT $d_0 = 6$?!** Check that immediately AND test whether a genuinely wild simple surface can beat $6$!!)!
     - **(Upper bound):** Improve the universal $e_K$-independent bound $d_0(A_2) \le 428$ (using sharper relative-Frobenius / cyclic-quotient wedge descent or exact $\mathrm{Sp}_4(\mathbb Z)$ inertia classification!) as far down toward $6$ as possible!
2. **The Finite-vs-Asymptotic Stabilization Dichotomy (`c_\infty = 0 \stackrel{?}{\implies} d_0 < \infty`):**
   - For EVERY smooth projective variety $(X, \omega)$ over a finite extension $K/\mathbb Q_p$ with residual defect sequence $\delta_d = \alpha_K(X^d, \omega^{\otimes d}) - d \cdot s(X, \omega)$ and $c_\infty = \lim_{d\to\infty} \delta_d$:
   - **PROVE OR REFUTE:** Is $\delta_d$ ALWAYS eventually constant (so in particular $c_\infty(X, \omega) = 0 \implies \exists d_0 < \infty$ with $\delta_d = 0$ for all $d \ge d_0$, and for general $c_\infty \ge 0$, $\delta_d = c_\infty$ for all $d \gg 1$)?
   - Specifically test whether **rationality / discreteness of the value group** + pooled descent ($\delta_{d+1} \le \delta_d$ for $d \ge q - 1$) forces finite stabilization for EVERY variety whose single-copy and product thresholds lie in a bounded denominator lattice $\frac{1}{M}\mathbb Z$, **OR** construct an explicit variety (curve or surface!) whose exact $\delta_d$ has unbounded denominators (e.g., $\delta_d \sim c / d$ decaying strictly to $0$ without ever reaching $0$ in finite dimension!!)!

### PART IV — Rigorous Non-Circular 7-Cluster Foundational Architecture of the 41-File Archive
Inspect the recurring core definitions across `statements_only.tar` (`LangSilvermanConjecture.lean`, `HeightConjecture.lean`, `BogomolovMiyaokaYau.lean`, `VojtaConjecture.lean`, `ZilberPinkConjecture.lean`, `ZilberPinkHeights.lean`, `ClassGroupsAndFields.lean`, `ArtinHolomorphy.lean`, `ExtendedRiemannHypothesis.lean`, `ErdosSzemeredi.lean`).
1. **Exact Primitive-Sharing Audit:** Map EVERY shared mathematical primitive actually instantiated inside the 41 Lean files (e.g., `InLogLattice` / `TopFormModel` / `archSqNorm`, `IsDualising` / `nodeSum`, `StableHeightWith`, `OptimalHeights`, `UnramifiedOutsideWith`, `L`-functions / Euler products, `UniformBombieriLang` / `SmallModel`, `SumProductWith`).
2. **The Core Unification Question (Honest Mathematical Architecture, Zero Renamings!):**
   - After accounting for EVERY proved obstruction in our Anti-Forgetting Register, determine the **EXACT minimum number of mathematically independent foundational principles** required to generate all 7 clusters of the 41-file archive:
     - Can **Cluster 1 (Geometric Heights)** + **Cluster 2 (Approximation/Polynomial Values)** + **Cluster 6 (Galois/Torsion)** + **Cluster 7 (Sum–Product)** reduce to ONE geometric height/positivity principle (and what exact new axiom — beyond our existing `VojtaConjecture.lean` + `UniformBombieriLang.lean` — would unify them)?
     - Can **Cluster 3 (ERH + Artin)** + **Cluster 4 (Class Fields `U_F`)** + **Cluster 5 (Shimura `ZilberPink*`)** be connected to the geometric core via a single non-circular mechanism (e.g., an Arakelov-automorphic / period-height / motivic $L$-function framework), OR prove precisely which inter-cluster bridges remain genuinely open conjectures in modern number theory (with concrete, falsifiable test benchmarks for Wave 20!)?

---

## Required Output Format
1. **Executive Verdict Table** (one line per Part I, II, III, IV with crisp status: PROVED / REFUTED / SHARP OBSTRUCTION / OPEN).
2. **Complete Rigorous Proofs & Exact Computations** for Parts I–IV (with exact file & line citations into `statements_only.tar`).
3. **Universal Dual-List:**
   - **List A (Technical Uncertainties & Open Gaps)**
   - **List B (High-Impact Load-Bearing Proved Claims — numbered & self-contained for independent cross-family verification)**
4. **Gate C Strength Ledger** (`ABC`, `Axiom D`, `ERH`, `Artin`, `Dedekind`, `GEOM`) + 1-sentence **Foundational Leverage** statement.
