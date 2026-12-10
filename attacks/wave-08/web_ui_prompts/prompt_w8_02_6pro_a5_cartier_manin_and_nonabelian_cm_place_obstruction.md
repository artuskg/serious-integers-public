# Wave 8 (`W8-02`) — Wall 3: Separating `W7-05`'s Integrality-Preserving Genus-29 $A_5$ Counterfeit via Cartier–Manin / Hasse–Witt & Testing Non-Abelian CM Place-Weight Encoding of $\mathbf{1}_{5A} - \mathbf{1}_{5B}$

You have the attached December 8, 2026 Lean archive (`statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).

## Background and Exact Wave 7 Results Established to Date

Wave 7 (`W7-05` + deep anatomy of November `grh-lean` at `72fead10`) sharpened Wall 3 ($A_5$ Artin holomorphy in `ArtinHolomorphy.lean`) to a razor edge:

1. **Explicit Genus-29 $A_5$-Cover over $\mathbb{F}_{11}$ (`W7-05`):**
   Over $\mathbb{F}_{11}$, with
   $$F(x) = x^{11} - x,\qquad H(x) = x^{20} + 3x^{15} + 10x^{10} + 8x^5 + 1,\qquad J(x) = x^{30} + 5x^{25} + 5x^{20} + 5x^{10} + 6x^5 + 1$$
   satisfying $J^2 = H^3 + F^5$, the smooth projective curve $Y$ of genus $g(Y) = 29$ given by
   $$y^2 = H(x)^3 + 2F(x)^5,\qquad v = y / J(x)$$
   is a Galois $A_5$-cover of $\mathbb{P}^1_v$ with branch signature $(3, 3, 5, 5)$ (generators $r = \bigl(\begin{smallmatrix}5&0\\0&9\end{smallmatrix}\bigr)$, $s = \bigl(\begin{smallmatrix}1&2\\10&10\end{smallmatrix}\bigr)$ acting projectively via $(x,y) \mapsto (\frac{ax+b}{cx+d}, \frac{y}{(cx+d)^{30}})$). Its exact Artin $L$-polynomials for the conjugate 3-dimensional $A_5$-characters $\chi_3, \chi_3'$ ($\phi = \frac{1+\sqrt{5}}{2}$, $\phi' = 1 - \phi$) are
   $$L_3(T) = 1 + \sqrt{5}\,T + 11T^2,\qquad L_{3'}(T) = 1 - \sqrt{5}\,T + 11T^2,$$
   and $L_4(T) = 1 + 3T + 2T^2 + 33T^3 + 121T^4$.
2. **`W7-05`'s Integrality-Preserving Counterfeit:**
   Setting $P(T) = 1 - \phi T + 11T^2$ and $P'(T) = 1 - \phi' T + 11T^2$, the altered pair
   $$\widetilde{L}_3(T) = L_3(T)\,\frac{P(T)}{P'(T)},\qquad \widetilde{L}_{3'}(T) = L_{3'}(T)\,\frac{P'(T)}{P(T)}$$
   preserves: (a) ALL subfield zeta functions ($L_3 L_{3'} = \widetilde{L}_3 \widetilde{L}_{3'}$), (b) ALL functional equations and Weil reciprocal-root modulus $\sqrt{11}$, and (c) **nonnegative integral closed-place Frobenius counts $N_d(C)$ in EVERY degree $d \ge 1$**! Yet $\widetilde{L}_3$ has a **pole** (multiplicity $-1$) at the roots of $P'$ (separated only by a $\chi_3$-isotypic spectral Gram of value $-605(3+\sqrt{5}) < 0$).
3. **Why November's analytic engine does not directly apply to $A_5$, and the non-abelian CM place-weight question:**
   In November `grh-lean`, $\sqrt{5}\,D(s) = -L'/L(s,\chi_3) + L'/L(s,\chi_3')$ has the same quotient shape as November's prime-remainder series, EXCEPT (i) November's `IsPolar.landau` requires $\beta < \rho.\mathrm{re}$ and is silent on the critical line $\Re s = 1/2$, (ii) $D(s)$ has no twist family $d$ to kill denominator poles, and (iii) in November's `primeSum`, a prime $\nu$ acts on the infinite places via `placeOfInt (-ν) * σ` in the **abelian** Galois group $(\mathbb{Z}/q_1)^\times$. Fable's `72fead10` anatomy left as an explicit open `[conjecture]` (§7.5) whether Frobenius classes on a non-abelian CM field $E = L(\sqrt{-d})$ (where $L/\mathbb{Q}$ is the totally real conductor-$41959^2$ $A_5$ Galois closure of $f(x) = x^5 - x^4 - 18x^3 - 15x^2 + 13x + 3$) could encode $\mathbf{1}_{5A} - \mathbf{1}_{5B}$ via place-dependent weights!

---

## Pure-Mathematical & Computational Targets

### Target 1 — Exact $29 \times 29$ Cartier–Manin (Hasse–Witt) Matrix mod 11 on $Y/\mathbb{F}_{11}$ & Killing Counterfeits
Compute **exactly in $\mathbb{F}_{11}$** on the hyperelliptic genus-29 curve $Y: y^2 = G(x) := H(x)^3 + 2F(x)^5$ over $\mathbb{F}_{11}$:
1. **Explicit $29 \times 29$ Cartier–Manin matrix $M_{11}$:** Using the classical formula for hyperelliptic curves $y^2 = G(x)$ of genus $g = 29$ over $\mathbb{F}_{11}$, compute the exact matrix entry $(M_{11})_{i,j} = \mathrm{coeff}_{11 i - j}\bigl(G(x)^5\bigr) \in \mathbb{F}_{11}$ for $1 \le i, j \le 29$ (representing the $p$-linear Cartier operator $\mathcal{C}$ on $H^0(Y, \Omega^1_Y) = \operatorname{span}\{x^{j-1} dx/y : 1 \le j \le 29\}$). Compute its exact characteristic polynomial $\det(I - T M_{11}) \in \mathbb{F}_{11}[T]$ and verify that it matches the numerator of $Z(Y/\mathbb{F}_{11}, T) \bmod 11$ (specifically $L_3 L_{3'} L_4^4 L_5^5 \bmod 11$, accounting for degrees and multiplicities — verify the exact isotypic multiplicities of $\chi_3, \chi_3', \chi_4, \chi_5$ in $H^0(Y, \Omega^1_Y)$ vs $H^1_{\mathrm{dR}}(Y)$!).
2. **Explicit $A_5$-isotypic decomposition of $H^0(Y, \Omega^1_Y)$ over $\mathbb{F}_{11}$:**
   Note that $\gcd(11, 60) = 1$, so $\mathbb{F}_{11}[A_5]$ is **semisimple** AND $5 = 4^2$ is a square in $\mathbb{F}_{11}$ (so $\sqrt{5} \equiv \pm 4 \pmod{11}$ splits $\chi_3, \chi_3'$ over $\mathbb{F}_{11}$ itself!!)!
   - Compute the exact matrices of the $A_5$ generators $r, s$ acting on the 29-dimensional basis $\{x^{j-1} dx/y : 1 \le j \le 29\}$ over $\mathbb{F}_{11}$.
   - Verify the exact multiplicity of each irrep $\chi_1, \chi_3, \chi_3', \chi_4, \chi_5$ in $H^0(Y, \Omega^1_Y)$ (Check whether $H^0(Y, \Omega^1_Y) \cong \chi_3 \oplus \chi_3' \oplus 2\chi_4 \oplus 3\chi_5$, dimension $3 + 3 + 8 + 15 = 29$!).
   - Because $\chi_3$ and $\chi_3'$ each occur with **multiplicity 1** (or whatever exact multiplicity you compute!) in $H^0(Y, \Omega^1_Y)$ and $\mathcal{C}$ commutes with $A_5$, compute the **exact scalar eigenvalue** of $\mathcal{C}$ on $H^0(Y, \Omega^1_Y)[\chi_3]$ and $H^0(Y, \Omega^1_Y)[\chi_3']$ in $\mathbb{F}_{11}$, and verify whether they equal $-\sqrt{5} \bmod 11$ and $+\sqrt{5} \bmod 11$ (matching $L_3 \equiv 1 + \sqrt{5}T \pmod{11}$ and $L_{3'} \equiv 1 - \sqrt{5}T \pmod{11}$!).
   - **Check `W7-05`'s counterfeit $\widetilde{L}_3$:** Compute $\widetilde{L}_3(T) \bmod 11$ explicitly: since $\phi - \phi' = \sqrt{5}$,
     $$\widetilde{L}_3(T) = (1 + \sqrt{5}T + 11T^2)\frac{1 - \phi T + 11T^2}{1 - \phi' T + 11T^2} \equiv (1 + \sqrt{5}T)\frac{1 - \phi T}{1 - \phi' T} \pmod{11},$$
     whose linear coefficient mod 11 is $\sqrt{5} - (\phi - \phi') = 0 \not\equiv \pm 4 \pmod{11}$! Thus **Cartier–Manin mod 11 immediately refutes `W7-05`'s specific counterfeit $\widetilde{L}_3$** WITHOUT needing $\ell$-adic spectral positivity!
3. **Push to the exact boundary — mod-11-invisible counterfeits:**
   Can we modify $P, P'$ (e.g. choosing $t \in \mathbb{Z}[\phi]$ with $t - t' \equiv 0 \pmod{11}$, i.e., $11 \mid k$ in $t = a + k\phi$, OR using higher-degree polynomials) to construct a **Cartier–Manin-invisible counterfeit** $\widetilde{L}_3^{(2)}$ that matches:
   - ALL subfield zetas, ALL functional equations, Weil circle $|\alpha| = \sqrt{11}$,
   - nonnegative integer closed-place Frobenius counts in ALL degrees $d \ge 1$, **AND**
   - the **exact** $A_5$-equivariant Cartier–Manin eigenvalue on $H^0(Y, \Omega^1_Y)[\chi_3] \bmod 11$ (or even full $Z \bmod 11$)?
   Construct such a stronger counterfeit explicitly (or prove none exists with degree $\le 4$ on the Weil circle!), and identify the **exact minimal crystalline / Monsky–Washnitzer / $p$-adic Hodge invariant** (e.g. Frobenius trace on $H^1_{\mathrm{MW}}(Y)[\chi_3]$ modulo $11^k$ or exact polynomiality of $\det(1 - T \cdot \mathrm{Frob} \mid H^1_{\mathrm{cris}}(Y)[\chi_3])$) that kills **every** rational-function counterfeit with negative spectral multiplicities!

### Target 2 — Rigorous Test of Fable's §7.5 Non-Abelian CM Place-Weight Encoding on Conductor $41959^2$
Work on the totally real $A_5$ field $L/\mathbb{Q}$ (Galois closure of $f(x) = x^5 - x^4 - 18x^3 - 15x^2 + 13x + 3$, $\operatorname{disc}(f) = 41959^2$, $\operatorname{Gal}(L/\mathbb{Q}) \cong A_5$) and its CM quadratic extensions $E = L(\sqrt{-d})$.
1. **Exact Abelian-Action Obstruction:** Prove that for EVERY integer $N \ge 1$, every group homomorphism $(\mathbb{Z}/N\mathbb{Z})^\times \to A_5$ is trivial (since $A_5$ is perfect, $[A_5, A_5] = A_5$), and therefore **no** November-style residue-class action `placeOfInt (-ν)` (which relies on $\nu \mapsto \mathrm{Frob}_\nu \in \operatorname{Gal}(\mathbb{Q}(\zeta_{q_1})/\mathbb{Q}) \cong (\mathbb{Z}/q_1)^\times$) can ever separate $5A$ from $5B$ or realize $\mathbf{1}_{5A} - \mathbf{1}_{5B}$!
2. **Non-Abelian Place-Weight Analysis:** Suppose instead one abandons residue classes and assigns weights $w(\sigma)$ to the 60 embeddings $\sigma \in \operatorname{Hom}(L, \mathbb{R}) \cong A_5$ (a regular $A_5$-torsor) and tries to couple a prime $p$ via its Frobenius element $\mathrm{Frob}_{\mathfrak{P}} \in A_5$ at a prime $\mathfrak{P} \mid p$ of $\mathcal{O}_L$:
   - Show explicitly that $\mathrm{Frob}_{\mathfrak{P}}$ is well-defined up to conjugation in $A_5$, so any $A_5$-invariant sum over $\mathfrak{P} \mid p$ depends only on the conjugacy class $[\mathrm{Frob}_p]$, and compute explicitly the exact Fourier expansion of $\sum_{\sigma \in A_5} w(\sigma) w(g\sigma)$ in the irreducible characters of $A_5$: prove that for **any** real function $w : A_5 \to \mathbb{R}$, the autocorrelation $C_w(g) = \sum_{\sigma \in A_5} w(\sigma) w(g\sigma)$ has **nonnegative** coefficients on every real irrep $\chi_3, \chi_3'$ ($\widehat{C}_w(\chi) = \frac{1}{\dim\chi}\|\widehat{w}(\chi)\|_{\mathrm{HS}}^2 \ge 0$), AND check whether an **asymmetric cross-correlation** $C_{w_1, w_2}(g) = \sum_{\sigma} w_1(\sigma) w_2(g\sigma)$ can isolate $\chi_3 - \chi_3' = \sqrt{5}(\mathbf{1}_{5A} - \mathbf{1}_{5B})$!
   - Identify the **exact arithmetic gap** between formal cross-correlation on $A_5$ and an actual November-style CM theta-kernel divisibility (`θ(π_p z)`): in November, multiplication by $\pi_p$ on a CM abelian variety over $E = K(\zeta)$ commutes with the abelian CM field $K(\zeta)$ (`End` is commutative!), whereas for $E = L(\sqrt{-d})$ with $\operatorname{Gal}(L/\mathbb{Q}) = A_5$, the CM reflex field / Shimura–Taniyama reciprocity map ONLY lands in the **abelianization** of $\operatorname{Gal}(E/\mathbb{Q})$, which kills $[A_5, A_5] = A_5$! Prove this **CM Reciprocity Abelianization Obstruction** rigorously!

---

## Mandatory Lean `4.34.1` Formalization Requirements (Gate-A v3)

Deliver **one complete, self-contained Lean `4.34.1` (`Mathlib v4.34.1`, commit `d13f23b7`) module** named `Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean` in a **single closed** ```` ```lean ```` code block inside your Markdown reply.

**Strict Gate-A v3 Compliance Rules:**
- **Imports:** `import Mathlib` and `import ArtinHolomorphy` (the unmodified archive file from the attached TAR).
- **Zero cheats:** NO `sorry`, NO `admit`, NO custom `axiom`, NO `unsafe`, NO `set_option maxHeartbeats 0` (use at most `set_option maxHeartbeats 1600000`), NO proxy replacements for `ArtinHolomorphy`.
- **Mandatory concrete theorems to formalize and prove in Lean:**
  1. **Exact Cartier–Manin / mod-11 separation of `W7-05`'s counterfeit:** Prove in `ZMod 11` (and in $\mathbb{Z}[\phi]$) that the mod-11 linear coefficient of $L_3 = 1 + \sqrt{5}T + 11T^2$ is nonzero ($\pm 4 \neq 0 \in \mathbb{Z}/11\mathbb{Z}$) whereas the mod-11 linear coefficient of $\widetilde{L}_3 = L_3 P / P'$ is $0 \in \mathbb{Z}/11\mathbb{Z}$, AND formalize the exact $29 \times 29$ or $\chi_3$-projected Cartier–Manin witness (and if a mod-11-invisible counterfeit $\widetilde{L}_3^{(2)}$ exists on the Weil circle, formalize its exact rational-function witness + positive/negative controls!).
  2. **Exact Perfectness & Abelianization Obstruction for $A_5$:** Prove directly using Mathlib's `alternatingGroup (Fin 5)`:
     - Every group homomorphism `φ : G →* alternatingGroup (Fin 5)` from any commutative group `G` (`[CommGroup G]`) is trivial (`∀ g, φ g = 1`) — and instantiate it directly to `(ZMod N)ˣ →* alternatingGroup (Fin 5)` for every `N : ℕ`!
     - Prove explicitly that `alternatingGroup (Fin 5)` has two distinct conjugacy classes of 5-cycles (`5A` and `5B`, e.g., `c[(0:Fin 5), 1, 2, 3, 4]` and its square `c[(0:Fin 5), 2, 4, 1, 3]` are NOT conjugate in `alternatingGroup (Fin 5)`!), AND prove the autocorrelation positivity vs cross-correlation sign identity on $A_5$!
  3. **Exact `ArtinHolomorphy` compatibility witness & positive/negative controls** linking the finite-group character identities to unmodified `ArtinHolomorphy` (with explicit non-vacuity and failure-mode controls).
  4. End with `#print axioms` on every public theorem.

## Output Discipline
- Tag claims explicitly (`[proved]`, `[computed]`, `[obstruction]`, `[open]`).
- State honestly if no Lean compiler is present in your sandbox; verify every finite-field matrix, $A_5$-representation decomposition, and polynomial identity with exact Python arithmetic before writing the complete inline ```` ```lean ```` module.
- Do NOT create `.zip`/`.tar` archives, do NOT run `elan`/`lake`/`curl`, and include ALL tables, proofs, and the **complete** Lean module inline in your final response.
