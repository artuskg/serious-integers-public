# Fresh-Context Scientific Coach Review #1 (`Carbon` Rotation · 2026-12-12)

- **Role & Governance:** Independent, non-blocking Scientific Coach (`Gemini 4 Carbon` rotation) under `tools/RESEARCH_GOVERNANCE.md` and `tools/LANE_COMPLETION_SCHEMA.md`.
- **Starting Dossier:** `attacks/coach_reviews/brief_01_carbon_20261212.md`, `STRENGTH_LEDGER.md`, `STATUS.md`, `attacks/wave-20/astra63_w20_fixed_curve_e1_f4_d8_crucible.md` (`365199d`), `attacks/wave-20/astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md` (`ef917bc`), `attacks/wave-20/astra63_w20_audit_w20_big2_turn1_and_theorems.md` (`f96b93e`), and `history/attack-plan-20261212/{STRATEGY,TECHNICAL_NOTES}.md` (`f65fdaf`).
- **Gate C Status:** **`0/6` universal anchors closed** (`ABC`, `AXD`, `ERH`, `ARTIN`, `DED`, `GEOM` all OPEN).

---

## 1. New Mathematical Theorems, Counterexamples & Exact Bridges on the Wave 20 Frontiers

### 1.1 Frontier 1 (Fixed Curve $C_* \to E_1 / F_4$): Resolution of the Depth-2 Ideal-Class Paradox

In `history/attack-plan-20261212/TECHNICAL_NOTES.md` §2.4 (`f65fdaf`), on the depth-2 quadratic–quartic tower $L = F(v, t)$ over $F = \mathbb Q(\sqrt{-ac})$ for a positive primitive triple $a + b = c$ ($b$ odd, $z = -a/b$, $u = \frac{b + 2\sqrt{-ac}}{a+c}$, $y = 1 - u^4 = \frac{(1-v)^2}{2(1+v^2)}$, $t^4 = 1 - v^4$), restricting $I_8 = (\mathfrak b(v)\mathfrak D_L^{-1})^8$ to the 1-dimensional $F$-line $\Theta F$ ($\Theta = (t/v)^8(1-2y)^8 u^{-16}$) incurred the ideal-class surplus
$$E_8^{\mathrm{line}} = \frac{1}{2}\log \mu([\mathfrak A]^{-1}) + O(1), \qquad \mathfrak A = \prod_{p^k \parallel a+c} \mathfrak p_+^{8\lfloor k/2\rfloor},$$
growing as $4\log q + O(1)$ on $(1, q^2 r - 2, q^2 r - 1)$. `STRATEGY.md` (`next_attack`, L63–64, L136) left open whether moving to a **second independent direction in $I_8$** (or higher tensor power $I_m$) beats $\mu([\mathfrak A]^{-1})$ on unrestricted triples, or whether $\mu([\mathfrak A]^{-1})$ is absorbed on $abc$-relevant triples. We settle **both** questions unconditionally:

#### Theorem 1.1 (Unconditional Depth-2 Tensor-Stabilization No-Go & Global Optimality of $\Theta F$ in $I_8$)
*Unlike Depth 0 ($E_2 = O(1)$ uniformly) and Depth 1 ($E_4 = O(1)$ uniformly), at Depth 2 **no fixed tensor power $m \ge 1$ and no choice of direction in the full 16-dimensional lattice $I_m = (\mathfrak b(v)\mathfrak D_L^{-1})^m \subset L$ achieves bounded surplus $E_m := \log \lambda_m - m(h(v) - D_L) = O_m(1)$ on all primitive triples $a+b=c$**:*
1. *For every integer $s \ge 1$ and every large odd prime $q$, among $r \in [q^{16s}, 2q^{16s}]$ with $r \equiv 3 \pmod 4$, a positive proportion $> 1 - 3\sum_{p \ge 3} p^{-2} - q^{-1} > 0.39$ (for $q \ge 100$) makes $r$, $b = q^2 r - 2 \equiv 1 \pmod 4$, and $c = q^2 r - 1 \equiv 2 \pmod 4$ **simultaneously squarefree**. On $(a,b,c) = (1, q^2 r - 2, q^2 r - 1)$, the **unrestricted** 16-dimensional minimum of $I_{8s}$ satisfies*
   $$E_{8s} = 4s\log q + O_s(1),$$
   *and at $s = 1$ ($m = 8$), $\Theta F$ is already the **unique asymptotic minimizer** of $I_8$: every transverse component in $L$ pays $\ge \frac{27}{4}\log q - O(1) > 4\log q$.*
2. *Since $x \in I_m \implies x^8 \in I_{8m}$ with $\|x^8\|_{8m} = \|x\|_m^8$, $E_{8m} \le 8 E_m$; hence for **every** fixed $m \ge 1$, unrestricted $E_m \ge \frac{m}{2}\log q - O_m(1) \to +\infty$ as $q \to \infty$.*

**Proof.** Using $u\bar u = 1$ and $u \pm u^{-1} = \frac{2b}{a+c},\ \frac{4\sqrt{-ac}}{a+c}$, we obtain the exact tower identities
$$y = 1 - u^4 = -\frac{8 b \sqrt{-ac}}{(a+c)^2}\, u^2, \qquad w_1^2 := 1 - u^4 = \left(\frac{2u}{a+c}\right)^2 (-2b\sqrt{-ac}), \qquad (2u^4 - 1)^2(1 - v^4) = -8 u^2 w_1 v^2,$$
with $v = \frac{1 + 2u^2 w_1}{2u^4 - 1}$, Galois involution $\tau(w_1) = -w_1 \implies \tau(v) = v^{-1}$ of $F(v)/F$, and $\left(\frac{u^2 t}{1+v}\right)^4 = -\frac{1}{2} u^2 w_1$.

Let $x \in I_{8s} \setminus \{0\}$. Because $\max(1, |\sigma v|)^{8s}$ depends only on $v \in F(v)$, averaging over $t \mapsto i^\nu t$ in $L(i)$ projects $x = \sum_{j=0}^3 x_j$ ($x_j \in t^j F(v)$) with $\|x_j\|_{8s} \le \|x\|_{8s}$ and $x_j \in I_{8s}$ at all odd places and up to $2^{-C_1(s)}$ above $2$. Set $r_{\mathbb Q} := \left(\frac{2(a+c)}{bc}\right)^8 = \frac{q^{16} r^8}{b^8(c/2)^8} \in \mathbb Q^\times$. Because $r, b, c$ are simultaneously squarefree:
- At odd $p \mid c$ ($e(L/\mathbb Q) = 16$, $v_{\mathfrak P}(t) = 1$, $v_{\mathfrak P}(I_8) = -120$) and odd $p \mid b$ ($e(L/F) = 8$, $v_{\mathfrak P}(t) = 1$, $v_{\mathfrak P}(I_8) = -56$), $v_w(r_{\mathbb Q}\Theta) = v_w(I_8)$ with zero surplus.
- At $p \mid r$ ($k = 1$), $v_w(r_{\mathbb Q}\Theta) = v_w(I_8)$ above both $\mathfrak p_+$ ($e_+ = 2$) and $\mathfrak p_-$ ($e_- = 1$).
- At $\mathfrak p \mid (2u^4 - 1)$ ($\ell = v_{\mathfrak p}(2u^4 - 1) > 0$), $\mathfrak p$ splits in $F(v)$ into $\mathfrak q_0$ ($v(v) = +\ell$) and $\mathfrak q_\infty$ ($v(v) = -\ell$); $v_{\mathfrak q_0}(r_{\mathbb Q}\Theta) = 0 = v_{\mathfrak q_0}(I_8)$ and $v_{\mathfrak q_\infty}(r_{\mathbb Q}\Theta) = 8\ell = v_{\mathfrak q_\infty}(I_8)$.
- At $p = q$ ($k = 2$, $e_+ = e_- = 1$), $v_w(r_{\mathbb Q}\Theta) = v_w(I_8) - 8$ above $\mathfrak q_+$ and $v_w(I_8)$ above $\mathfrak q_-$.

Write each nonzero $x_j$ as $x_j = (r_{\mathbb Q}\Theta)^s \left(\frac{u^2 t}{1+v}\right)^j u^{-\lfloor j/2\rfloor} \hat{\xi}_j$ with $\hat{\xi}_j \in F(v)^\times$. Since $\frac{u^2 t}{1+v}$ has valuation $0$ at both $\mathfrak q_0, \mathfrak q_\infty \mid (2u^4 - 1)$, $+1/4$ (in $F(v)$-units) at $\mathfrak q \mid bc$ (where $\lfloor j/4 \rfloor = 0$ for $0 \le j \le 3$), $+k/2$ above $\mathfrak p_+ \mid (a+c)$, $-k$ above $\mathfrak p_- \mid (a+c)$, and $(1+v)^2 = \frac{4u^4 v}{2u^4-1}$ has $2$-adic valuation $2 = O(1)$, membership in $2^{-C_1(s)} I_{8s}$ holds **if and only if** $\hat{\xi}_j \in 2^{-C(s)} \mathcal O_{F(v)}$ and $\hat{\xi}_j$ is divisible off $2$ by
$$\mathfrak J_{s,j} := \mathfrak q_+^{8s - j + 2\lfloor j/2\rfloor}\, \mathfrak q_-^{2\lceil j/2\rceil} \prod_{p \mid r} \mathfrak p_-^{\lceil j/2\rceil}.$$
At infinity, as $c \to \infty$ with $a = 1$, $u = 1 + \frac{2i}{\sqrt{c}} + O(c^{-1})$, so both roots $v$ and $v^{-1}$ satisfy $v = 1 + O(c^{-1/4})$, $|1+v| = 2 + O(c^{-1/4})$, $|t| \asymp c^{-1/16} \asymp q^{-(8s+1)/8}$, and **all 16 complex embeddings of $L$ assign the same weighted modulus to the prefactor** within $O_s(1)$: $\log \|x_j\|_{8s} - 8s(h(v) - D_L) = -4s\log q - \frac{j}{16}\log c + \log \max_{\sigma: F(v)\hookrightarrow \mathbb C}|\sigma \hat{\xi}_j| + O_s(1)$.
- **Case A ($\hat{\xi}_j \in F(v) \setminus F$):** Write $\hat{\xi}_j = \eta_0 + \eta_1 \tilde{w}$ ($\eta_0, \eta_1 \in F$, $\eta_1 \ne 0$, $\tilde{w}^2 = -2b\sqrt{-c}$). Then $(\hat{\xi}_j - \tau(\hat{\xi}_j))^2 = -8b\sqrt{-c}\,\eta_1^2 \in 2^{-2C(s)}\mathcal O_F$. Since $b$ and $c/2$ are odd, coprime, and squarefree, $v_{\mathfrak p}(-8b\sqrt{-c}) = 1$ at every odd prime of $F$ dividing $bc$, forcing $v_{\mathfrak p}(\eta_1) \ge 0$ at every odd prime of $F$, hence $2^{2C(s)+3}\eta_1 \in \mathcal O_F \setminus \{0\}$ and $|\eta_1| \ge 2^{-2C(s)-3}$. Because $\max_{\sigma}|\sigma\hat{\xi}_j| \ge \frac{1}{2}|\sigma_1(\hat{\xi}_j - \tau(\hat{\xi}_j))| = |\eta_1||\tilde{w}| \gg c^{3/4} \asymp q^{12s + 3/2}$, the surplus is $\ge (5s + \frac{9}{8})\log q - O_s(1)$ ($\ge \frac{49}{8}\log q$ at $s=1$).
- **Case B ($\hat{\xi}_j \in F$ and $j \in \{1, 2, 3\}$):** Then $|\hat{\xi}_j|^2 = N_{F/\mathbb Q}(\hat{\xi}_j) \ge 2^{-2C(s)} N_{F/\mathbb Q}(\mathfrak J_{s,j})$. At $s = 1$, $N(\mathfrak J_{1,j})$ is $q^9 r \ge q^{25}$ ($j=1$), $q^{10} r \ge q^{26}$ ($j=2$), and $q^{11} r^2 \ge q^{43}$ ($j=3$), yielding surpluses $\ge \frac{59}{8}\log q$, $\frac{27}{4}\log q$, and $\frac{113}{8}\log q$ respectively (and $\ge (5s + \frac{1}{8})\log q - O_s(1)$ for all $s \ge 1$).
- **Case C ($\hat{\xi}_0 \in F$, i.e. $x_0 \in \Theta F$):** $\hat{\xi}_0 \in 2^{-C(s)} \mathfrak q_+^{8s} \subset 2^{-C(s)} \mathbb Z[\sqrt{-c}]$ with $c \ge q^{16s+2}$, so non-rational elements have modulus $\ge 2^{-C(s)}\sqrt{c} \ge 2^{-C(s)} q^{8s+1}$ while rational elements lie in $2^{-C(s)} q^{8s}\mathbb Z$, giving $|\hat{\xi}_0| \ge 2^{-C(s)} q^{8s}$ and $E_{8s} = 4s\log q + O_s(1)$. $\square$

---

#### Theorem 1.2 (Gauss–Minkowski Absorption of $\mu([\mathfrak A]^{-1})$ on $\Theta F$ & the Global $\mathbb Z$-Coupling Requirement)
*Although $E_8^{\mathrm{line}} \to \infty$ on unrestricted triples, **no second direction is needed to escape $\mu([\mathfrak A]^{-1})$ in the absolute norm inequality**: for **every** positive primitive triple $a + b = c$ ($b$ odd), write $ac = D_0 f^2$ with $D_0 = \operatorname{sf}(ac)$ squarefree and $R = \operatorname{rad}(abc)$. Then on the single line $\Theta F \subset I_8$:*
$$0 \le \frac{E_8}{8} \le \frac{E_8^{\mathrm{line}}}{8} \le \frac{1}{32}\log D_0 + O(1) \le \min\left(\frac{1}{32}\log R,\ \frac{1}{30} D_L\right) + O(1),$$
*and consequently the minimal weighted norm $\lambda_8^{\mathrm{line}} = \min_{0 \ne x \in \Theta F \cap I_8} \|x\|_8$ satisfies the unconditional sandwich*
$$h(v) - D_L \le \frac{1}{8}\log \lambda_8^{\mathrm{line}} \le h(v) - \frac{29}{30} D_L + O(1).$$

**Proof.** In $F = \mathbb Q(\sqrt{-ac}) = \mathbb Q(\sqrt{-D_0})$, $|\Delta_F| \le 4 D_0 \le 4\operatorname{rad}(ac) \le 4R$, so Gauss reduction of binary quadratic forms gives $\mu([\mathfrak A]^{-1}) \le \sqrt{|\Delta_F|/3} \le \frac{2}{\sqrt{3}}\sqrt{D_0}$, proving $\frac{1}{8}E_8^{\mathrm{line}} = \frac{1}{16}\log \mu([\mathfrak A]^{-1}) + O(1) \le \frac{1}{32}\log D_0 + O(1)$ (sharpening `TECHNICAL_NOTES.md` (2), whose upper bound $4\log\prod_{p^k \parallel a+c} p^{\lfloor k/2\rfloor}$ can be $\approx 2\log c$ even when $R \ll c^\epsilon$ and $a+c = q^{2k}$!). Furthermore, for every odd prime $p \mid D_0$, $v_p(ac) = 2s + 1$ is odd and $\gcd(p, b(a+c)) = 1$; thus $p \mathcal O_F = \mathfrak p^2$ with $m_{\mathfrak p} = v_{\mathfrak p}(y) = v_{\mathfrak p}(\sqrt{-ac}) = 2s + 1$ **odd**, so $\mathfrak p$ totally ramifies of index $8$ in $L/F$ and $p$ totally ramifies of index $16$ in $L/\mathbb Q$, contributing $\frac{15}{16}\log p$ to $D_L$. Summing over odd $p \mid D_0$ yields $D_L \ge \frac{15}{16}\log D_0 - O(1)$, so $\frac{1}{32}\log D_0 \le \frac{1}{30} D_L + O(1)$. $\square$

**Consequence (What property of $\mathbb Z$ must enter):**
1. Theorem 1.2 proves that `STRATEGY.md` §1's "First theorem to try" holds **on $\Theta F$ itself**: $\mu([\mathfrak A]^{-1})$ never blocks $\frac{1}{8}\log \lambda_8^{\mathrm{line}} \le \epsilon h(v) + O_\epsilon(1)$ (on Theorem 1.1's counterfamily, $h(v) = \log(a+c) + O(1) = 2\log q + \log r + O(1)$ while $D_L = \frac{29}{8}\log q + \frac{33}{16}\log r + O(1)$, so $\frac{1}{8}\log \lambda_8^{\mathrm{line}} = -\frac{9}{8}\log q - \frac{17}{16}\log r + O(1) \to -\infty$!).
2. Combining Theorem 1.2 with `S1b`'s same-field pair $P_1, P_2 \in E_1(K)$ ($K = \mathbb Q(\zeta_8, \sqrt[4]{n^4-1})$, $n = p^r$, where $x(P_1) = 2b^2/n^4$ concentrates all height at unramified $p$ and $x(P_2) = -2i n^2 b^2$ concentrates all height at $\infty$) isolates the exact required property of $\mathbb Z$: in **every** case, the short witness $x \in I_m$ has its denominator supported on the **ramified primes of $\Delta_L$** ($n^4 - 1$ in `S1b`; $\operatorname{sf}(ac)$ and $b$ at depth 2), which are disjoint from the height-carrying locus ($p$, $\infty$, or $a+c$) and coupled to it **only** by the global additive equation $b^4 - n^4 = -1$ or $a + b = c$ in $\mathbb Z$. Étale/cusp-unramified modular pullbacks $X(8) \to F_4$ and $X(12) \to D_8$ (`365199d` `B3`) preserve residual moving degree per sheet and cannot supply this cross-place transfer without an explicit global arithmetic pairing (Arakelov/Faltings or divided-difference evaluation across `S1b`-conjugate branches).

---

### 1.2 Frontier 2 (`SF` Real Exponent `2` $\to$ Integral Selector): `T1`-Exact Grassmannian-Tilt Obstruction & Petersson Repulsion Equivalence

`ef917bc` proved adaptive sparse real separation $D_f(S) \ge N^{2-o(1)}$ on $|S| = \lceil N^{5/4}\rceil \subset [1, \lceil N^{3/2}\rceil]$ (`S \supset [1, B]`), `f96b93e` §5.3 refuted modular realizability of BIG2's $2^{20}$ formal-Euler chain via Twin B's `T1` nongap semigroup ($4 + 9 = 13$), and `5c23abe` refuted one-cusp `R-1.1` in favor of all-cusps `T9`. We prove that **`T1` + `T9` + bounded full-kernel covering radius $\mu(L) = O(1)$ + sharp real separation $D_f(S) \asymp N^2$ still cannot produce an integral row selector**, and identify the exact missing modular axiom:

#### Theorem 2.1 (`T1`-Exact Grassmannian-Tilt Counterexample)
*Let $N$ be any squarefree level of genus $g \ge 2$, $S \supset [1, B]$ any coordinate or all-cusps window (including $N = 37, M = 12$ and `ef917bc`'s adaptive sparse window $|S| = \lceil N^{5/4}\rceil \subset [1, \lceil N^{3/2}\rceil]$), and $\gamma_1, \dots, \gamma_g$ a $\mathbb Z$-basis of the **exact genuine modular expansion lattice** $\Lambda_{\mathrm{mod}} = S_2(\Gamma_0(N); \mathbb Z)$ with $\gamma_1 = f$ a primitive rational newform. For any integer $H \ge 1$, keep the target row $a := \mathrm{ev}_S(\gamma_1)$ unchanged and define the tilted complement*
$$\tilde{\Lambda}_-(H) := \mathbb Z(\gamma_1 - H\gamma_2) \oplus \bigoplus_{i=3}^g \mathbb Z\gamma_i \subset \Lambda_{\mathrm{mod}}.$$
*Then:*
1. **Exact `T1`–`T9` & Full-Kernel Invariance:** *Because $\mathbb Q\gamma_1 + (\tilde{\Lambda}_-(H) \otimes \mathbb Q) = S_2(\Gamma_0(N); \mathbb Q)$, the full relation lattice $L_S = \mathrm{ev}_S(\Lambda_{\mathrm{mod}})^\perp \cap \mathbb Z^S$ is **100% identical to the genuine modular polar lattice of $X_0(N)$**: it satisfies all of Twin B's `T1`–`T9` (including every Weierstrass nongap such as $4+9=13$), Sturm saturation, and at $N = 37, M = 12$ admits an exact ternary basis ($\lambda_1(L^*) = 1$, covering gauge $\mu(L) \le 1$, `f96b93e` §5.1).*
2. **Saturation & Sharp Real Separation ($D_{\mathrm{tilt}}(S) \asymp N^2$):** *Since $\gcd(1, -H) = 1$, $\mathrm{ev}_S(\tilde{\Lambda}_-(H))$ is saturated in $\mathbb Z^S$. As $H \to \infty$, $\tilde{\Lambda}_-(H) \otimes \mathbb R \to \bigoplus_{i=2}^g \mathbb R\gamma_i$ in the real Grassmannian, so $D_{\mathrm{tilt}}(S; H) \to \operatorname{dist}_{\ell_1}(\mathrm{ev}_S(\gamma_1), \bigoplus_{i=2}^g \mathbb R\mathrm{ev}_S(\gamma_i)) \asymp N^2$. At $N = 37, M = 12$ ($\gamma_1 = b$, $\gamma_2 = \frac{a-b}{2}$),*
   $$D_{\mathrm{tilt}}(H) = \frac{21 H}{2H + 1} \xrightarrow{H \to \infty} \frac{21}{2}.$$
3. **Unbounded Integral Selector Height:** *Every $u \in \ker \mathrm{ev}_S(\tilde{\Lambda}_-(H)) \cap \mathbb Z^S$ satisfies $a \cdot u = H(\mathrm{ev}_S(\gamma_2) \cdot u) \in H\mathbb Z$ with $r_M = H$ attained, forcing **every** nonzero integral separator (even non-primitive!) to have height*
   $$t_f(S; H) \ge \left\lceil \frac{H}{D_{\mathrm{tilt}}(S; H)} \right\rceil \xrightarrow{H \to \infty} +\infty.$$
   *At $N = 37, M = 12, H = 2^{20}$, the exact minimum separator height is $t_f = \kappa_1 = \left\lceil \frac{2H+1}{21} \right\rceil = 99{,}865$, attained explicitly at $u = (99859, -99865, 99865, -99865, -99865, 99865, -99865, 0, -24966, 99865, 99865, -99865)$.*

**Proof.** Saturation follows from unimodularity of $(\gamma_1, \gamma_1 - H\gamma_2) \mapsto (\gamma_1, \gamma_2)$ after dividing determinant $-H$ on the index $[\Lambda_{\mathrm{mod}} : \mathbb Z\gamma_1 \oplus \tilde{\Lambda}_-(H)] = H$, while $\gcd(1, -H) = 1$ makes $\gamma_1 - H\gamma_2$ primitive in $\Lambda_{\mathrm{mod}}$. Substitution $\beta = \alpha H$ gives $\min_\alpha \|\gamma_1 - \alpha(\gamma_1 - H\gamma_2) - w_0\|_1 = \min_\beta \|(1 - \beta/H)\gamma_1 + \beta\gamma_2 - w_0\|_1$, proving Grassmannian convergence and the exact breakpoint $\alpha^* = \frac{1}{2H+1}$ at $N = 37, M = 12$. Finally, $H \le |a \cdot u| \le \|u\|_\infty D_{\mathrm{tilt}}(S; H)$ yields the lower bound on $t_f$. $\square$

---

#### Theorem 2.2 (Exact Non-Circular Petersson Repulsion Bridge)
*On the genuine Hecke/Petersson decomposition $S_2(\Gamma_0(N); \mathbb R) = \mathbb R f \oplus W_-$ ($W_- = f^\perp$, $\Lambda_- = W_- \cap \Lambda_{\mathrm{mod}}$), the first-coefficient congruence index $r_M = [\Lambda_{\mathrm{mod}} : \mathbb Z f \oplus \Lambda_-]$ satisfies the exact identity*
$$\frac{1}{r_M} = \min_{\gamma \in S_2(\Gamma_0(N); \mathbb Z) \setminus \Lambda_-} \frac{|\langle \gamma, f \rangle_{\mathrm{Pet}}|}{\|f\|_{\mathrm{Pet}}^2}.$$
*Consequently, on `ef917bc`'s adaptive sparse support $S$ ($|S| = \lceil N^{5/4}\rceil \subset [1, \lceil N^{3/2}\rceil]$, $D_f(S) = N^{2+o(1)}$, $\|f\|_{\mathrm{Pet}}^2 = N^{1+o(1)}$), assuming any subpower full-kernel covering-radius bound $\mu(L_S) \le N^{o(1)}$, the existence of a subpower-height integral row selector $t_f(S) \le N^{o(1)}$ is **logically equivalent (`<=>`)** to the Petersson inner-product repulsion bound*
$$\min_{\gamma \in S_2(\Gamma_0(N); \mathbb Z) \setminus f^\perp} |\langle \gamma, f \rangle_{\mathrm{Pet}}| \ge N^{-1 - o(1)}.$$

**Proof.** Because $\Lambda_{\mathrm{mod}} / \Lambda_- \cong \mathbb Z$ is torsion-free of rank $1$ and $[\Lambda_{\mathrm{mod}} : \mathbb Z f \oplus \Lambda_-] = r_M$, its generator lifts to $\gamma_0 = \frac{f - h_0}{r_M} \in \Lambda_{\mathrm{mod}}$ with $h_0 \in \Lambda_- \subset f^\perp$. Every $\gamma \in \Lambda_{\mathrm{mod}}$ has the unique form $\gamma = k\gamma_0 + w$ ($k \in \mathbb Z,\ w \in \Lambda_-$), so $\langle \gamma, f \rangle_{\mathrm{Pet}} = k \langle \gamma_0, f \rangle_{\mathrm{Pet}} = k \frac{\|f\|_{\mathrm{Pet}}^2}{r_M}$ since $h_0, w \perp_{\mathrm{Pet}} f$. Taking $\min_{k \ne 0}$ gives the exact identity; combining with $\frac{r_M}{D_f(S)} \le t_f(S) \le \frac{r_M}{D_f(S)} + \mu(L_S)$ (`ef917bc` eq. (2)) completes the equivalence. $\square$

**Strategic Payoff:** Theorem 2.1 + 2.2 isolates the **exact** axiom missing from all pure LP-rounding + `T1`/`T9` polar-lattice strategies: **Petersson orthogonality / Hecke self-adjointness of $W_- = f^\perp$** (broken by Theorem 2.1's tilt). Any non-circular `SF` bridge to `ANCHOR-AXD` must pair $f$ against integral forms $\gamma \in S_2(\Gamma_0(N); \mathbb Z)$ via Petersson / Rankin–Selberg / trace-formula inner products rather than working solely inside $L_S = \Lambda_{\mathrm{mod}}^\perp$.

---

### 1.3 Frontier 3 (Even `41959` Artin + Coherence + Laguerre): Rademacher Twist Obstruction & Unitary Cusp-Laguerre Plancherel Bridge

#### Theorem 3.1 (Exact Diagonal–Off-Diagonal Cancellation Law & Rademacher Twist Obstruction for `R_trace`)
*For the genuine $P = 41959$ binary icosahedral doublet $a = 2_a$ ($\Delta(2_a) = 0$, $\langle 2_a, 2_a \rangle = 1$) and vertical cusp trace $T_1(0, y) = 4 y^{3/2} \sum_{n=1}^\infty n a_n K_0(2\pi n y)$, decompose $|T_1(0, y)|^2 = \mathcal D_{2_a}(y) + \mathcal O_{2_a}(y)$ into diagonal ($m = n$) and off-diagonal ($m \ne n$) terms. Then:*
1. **Exact `-100%` Off-Diagonal Cancellation Requirement:** *Using $\int_0^\infty u^2 K_0(u)^2 du = \frac{\pi^2}{32}$ and $\sum_{n \le Y} |a_n|^2 \sim C_{2_a} Y$ ($C_{2_a} > 0$), $\lim_{x \to +\infty} \mathcal D_{2_a}(e^{-x}) = \frac{C_{2_a}}{16\pi} > 0$ (twice the cosine-averaged horizontal norm). Thus `R_trace` ($A(X) = \int_0^X |T_1(0, e^{-x})|^2 dx = o(X)$; note entirety actually gives $A(\infty) = \frac{1}{2\pi}\int_{-\infty}^\infty |\Gamma_{\mathbb R}(\frac{3}{2}+it)^2 L(\frac{1}{2}+it, 2_a)|^2 dt < \infty$, i.e. $A(X) = O(1)$) holds **if and only if** the additive shifted-convolution sum satisfies*
   $$\int_0^X \mathcal O_{2_a}(e^{-x})\, dx = -\frac{C_{2_a}}{16\pi} X + o(X).$$
2. **Obstruction to Multiplicative-Coherence-Only Proofs:** *For independent Rademacher signs $\varepsilon_p \in \{\pm 1\}$ on primes, define $a_n^{(\varepsilon)} := \varepsilon(n) a_n$ ($\varepsilon(\prod p_i^{k_i}) = \prod \varepsilon_{p_i}^{k_i}$). Every realization $\varepsilon$ satisfies the **exact** local $\mathrm{SL}_2(\mathbb C)$ recurrence $a_{p^{k+1}}^{(\varepsilon)} = a_p^{(\varepsilon)} a_{p^k}^{(\varepsilon)} - a_{p^{k-1}}^{(\varepsilon)}$, Deligne bound $|a_p^{(\varepsilon)}| = |a_p| \le 2$, and identical diagonal $\mathcal D^{(\varepsilon)}(y) \equiv \mathcal D_{2_a}(y)$, yet*
   $$\mathbb E_\varepsilon\bigl[|T_1^{(\varepsilon)}(0, e^{-x})|^2\bigr] = 16 e^{-3x} \sum_{d \ge 1\text{ sqf}} d^2 \left(\sum_{u=1}^\infty u^2 a_{d u^2} K_0(2\pi d u^2 e^{-x})\right)^2 \ge c_0 > 0 \quad (x \to +\infty),$$
   *forcing $\mathbb E_\varepsilon[A^{(\varepsilon)}(X)] \ge c_0 X \ne o(X)$.*

**Proof.** Part 1 follows by Abelian integration of $\sum_{n \le Y} |a_n|^2 \sim C_{2_a} Y$ against $u^2 K_0(u)^2$ and Mellin–Plancherel on $\Re s = \frac{1}{2}$ (convergent under entirety by $|\Gamma_{\mathbb R}(\frac{3}{2}+it)^2|^2 \asymp (1+|t|)^2 e^{-\pi|t|}$). For Part 2, induction gives $a_{p^k}^{(\varepsilon)} = \varepsilon_p^k a_{p^k}$, so $\mathbb E_\varepsilon[a_m^{(\varepsilon)} a_n^{(\varepsilon)}] = a_m a_n \mathbf 1_{mn = \square}$, factoring into a sum of squares over squarefree $d$; on the dyadic shell $2\pi d e^{-x} \in [10, 20]$ with Chebotarev-positive density of primes $d$ having $|a_d| \ge \frac{\sqrt{5}-1}{2}$, the $u = 1$ term strictly dominates the $u \ge 2$ exponential Bessel tail $\sum_{u \ge 2} u^3 K_0(20 u^2)$, yielding $c_0 > 0$. $\square$

---

#### Theorem 3.2 (Unitary Cusp-Laguerre Plancherel Identity Unifying `f96b93e` and `f65fdaf`)
*Split the completed Mellin transform at $\pi y = 1$:*
$$\Gamma\left(\frac{s+1}{2}\right)^2 L(s, a) = \mathcal L_{\mathrm{cusp}}(s) + \mathcal L_{\mathrm{bulk}}(s), \qquad \mathcal L_{\mathrm{cusp}}(s) := \pi^{3/2} \int_0^{\pi^{-1}} T_1(0, y)\, (\pi y)^{s - 1/2} \frac{dy}{y}.$$
*Then $\mathcal L_{\mathrm{bulk}}(s)$ is entire on $\mathbb C$, so at every $s$ with $\Re s > 0$, $\mathcal L_{\mathrm{cusp}}(s)$ has pole order equal to Phone-Astra's **unmatched excess** $p_a(s) = (\operatorname{ord}_s G - \operatorname{ord}_s U_a)_+$ (`f65fdaf` §1) while eliminating Stirling's essential singularity as $\Re s \to +\infty$. Moreover:*
1. *For $K_k(x) = L_k^{(-1)}(-x)$ ($k \ge 1$), $K_k(-u) = -\frac{u}{k} L_{k-1}^{(1)}(u)$, so $\phi_k(u) := \sqrt{k}\frac{e^{-u/2}}{\sqrt{u}} K_k(-u)$ ($k \ge 1$) is a **complete orthonormal basis of $L^2((0, \infty), du)$**:*
   $$\int_0^\infty K_k(-u) K_m(-u)\, \frac{e^{-u}}{u}\, du = \frac{\delta_{km}}{k} \qquad (\forall k, m \ge 1).$$
2. *Under $s(z) = 2 + \frac{\kappa z}{1-z}$ ($\kappa = 4 - 2\sigma_0$), expanding $\mathcal L_{\mathrm{cusp}}(s(z)) = \sum_{k=0}^\infty \widetilde{S}_k^{(\sigma_0),\,\mathrm{cusp}} z^k$ gives at the critical-line boundary $\sigma_0 = \frac{1}{2}$ ($\kappa = 3$) the **exact Parseval identity***
   $$\sum_{k=1}^\infty k\,\bigl|\widetilde{S}_k^{(1/2),\,\mathrm{cusp}}\bigr|^2 = \pi^3 \int_0^\infty x\,\bigl|T_1(0, \pi^{-1} e^{-x})\bigr|^2 dx,$$
   *while pushing across $\Re s = \frac{1}{2}$ to Booker's full-strip boundary $\sigma_0 = 0$ ($\kappa = 4$) yields*
   $$\widetilde{S}_k^{(0),\,\mathrm{cusp}} = \frac{\pi^{3/2}}{4\sqrt{k}} \int_0^\infty \Bigl(\sqrt{u}\, e^{+\frac{1}{8}u}\, T_1(0, \pi^{-1} e^{-u/4})\Bigr)\, \phi_k(u)\, du,$$
   *exhibiting the exact cusp-growth weight $e^{+u/8} = (\pi y)^{-1/2}$ separating half-plane `R_trace` ($\Re s \ge \frac{1}{2}$) from full-strip Booker projection ($\Re s > 0$, up to $r$ poles via `f65fdaf` §3.1).*

---

## 2. Single Smallest Remaining Proof Obligation to Move Gate C (`0/6 -> 1/6`)

### Why All Current Wave 20 Routes Remain `0/6` on Gate C
1. **`ANCHOR-ABC` & `ANCHOR-GEOM`:** All fixed-curve reductions (`A1a–e`, $C_* \to E_1$, $D_8$, $F_4$, `S1a`, BMY determinant transfer) are `<=>` equivalences or conditional `<=` arrows from unproved varying-field height / BMY / Vojta premises (scoring `0` under Gate C Rule 1). `365199d` `B1`'s $O_\epsilon(X^{2/3+\epsilon})$ count bounds an exceptional subset, not worst-case survivors or `tower 3 (12n+90)`.
2. **`ANCHOR-AXD`:** `ef917bc` proves **real** separation $D_f(S) \ge N^{2-o(1)}$ and `H4` (`24/24`) certifies 16 finite windows; by **Theorem 2.1 & 2.2**, full-kernel `T1`/`T9` covering-radius bounds leave $r_M / D_f(S)$ open without Petersson inner-product repulsion.
3. **`ANCHOR-ARTIN`, `ANCHOR-DED`, `ANCHOR-ERH`:** `f96b93e`'s $|\Im\rho| < 3001$ pole is on the **virtual** character $\theta = 6_s - 4_s$ ($\Delta(\theta) = 5$), outside `ArtinHolomorphy.lean`'s genuine representation binder. For genuine doublets, `R_trace` and Laguerre singular-value bounds are unproved sufficient criteria; moreover, closing $P = 41959$ closes the concrete benchmarks `ARTIN-A5-PAIR` and `DED-A5-RHO4`, not the universal all-field `ANCHOR-ARTIN` / `ANCHOR-DED` files.

### Single Smallest Proof Obligation Separating Our Best Universal Route from `0/6 -> 1/6`
- **For an Actual Universal Gate-C Anchor Move (`0/6 -> 1/6` on `ANCHOR-ABC` / `ANCHOR-AXD`):**
  By `365199d` `B3` eq. (1) + **Theorem 1.2** (which eliminates the depth-2 ideal-class obstacle $\mu([\mathfrak A]^{-1})$ on $\Theta F$!), our strongest universal route is the **Fixed-Curve Canonical Trace-Dual Route ($C_* \to E_1 / F_4$)**, paired with its modular dual (**Petersson Repulsion on `ANCHOR-AXD`**). The single smallest remaining proof obligation is:
  > **`OBL-THETA-ABS` (Universal `ANCHOR-ABC`, or its modular dual `OBL-PET-REP` for `ANCHOR-AXD`):**
  > *For each fixed quadratic–quartic tower depth $n \ge 2$ (degree cap $4 \cdot 2^n$, $m_n = 2^{n+1}$) and $\delta > 0$, exhibit a nonzero element $0 \ne x \in I_{m_n}(v) = (\mathfrak b(v)\mathfrak D_L^{-1})^{m_n}$ on the depth-$n$ lift $L/\mathbb Q$ of $z = -a/b$ (at $n = 2$, directly inside the single line $\Theta F \cap I_8$) satisfying the **point-height-independent absolute norm bound***
  > $$\frac{1}{m_n}\log \|x\|_{m_n} \le \delta\, h(v) + C(n, \delta)$$
  > *(with $C(n, \delta)$ bounded by `tower 3 (12k+90)` at $\eta = 1/(k+2)$, $n = \lceil \log_2(4/\eta)\rceil$ to close `AbcInequalityRationals.lean` outright; qualitative $C(n,\delta) < \infty$ already closes `ABC-QUAL-FREY` and all-$\epsilon$ rational `abc`), **OR** on `ANCHOR-AXD` prove $\min_{\gamma \in S_2(\Gamma_0(N);\mathbb Z) \setminus f^\perp} |\langle \gamma, f \rangle_{\mathrm{Pet}}| \ge C_\epsilon^{-1} N^{-1-\epsilon}$ together with $\mu(L_S) \le N^\epsilon$ on `ef917bc`'s sparse support $S$.*
- **Closest Concrete Benchmark Closure (`ARTIN-A5-PAIR` + `DED-A5-RHO4` at $41959$):**
  Because Booker (2003) + Kim–Shahidi + Ramakrishnan (`f65fdaf` §1) upgrade **finitely many poles ($r < \infty$)** to **full entirety and cuspidal automorphy** of $2_a, 2_b, \mathrm{Sym}^2, 2_a \otimes 2_b$, the smallest benchmark obligation is **`OBL-BOOKER-LAGUERRE`**: prove $\liminf_{k\to\infty} \tau_{n_k, r}^{1/n_k} \le 1$ for *some* fixed $r \ge 0$ and unbounded subsequence $n_k$ on the stacked cusp-Laguerre matrix of $(L(2_a), L(2_b))$ at $\kappa = 4$.

---

## 3. Freeze / Kill vs. Amplify Table (Grounded in `Research Leverage`)

| Action | Lane / Sub-Route | Research Leverage | Exact Mathematical Justification |
|---|---|---|---|
| **KILL** | Analytic R4 raw common-zero finiteness $\{G = U_b H = 0\}$ | `LOW` | Refuted (`f65fdaf` §1): finiteness implies automorphy (Booker + Kim–Shahidi $\mathrm{Sym}^3$), forcing infinitely many shared zeros from $H = L(\mathrm{Sym}^5 a)$. Track only unmatched excesses $p_a, p_b$. |
| **KILL** | Second-direction / higher-$I_m$ search on depth-2 $F_4$ merely to beat $\mu([\mathfrak A]^{-1})$ | `LOW` | Refuted & superseded by **Theorem 1.1 & 1.2**: unrestricted $E_m \to \infty$ for all $m \ge 1$, $\Theta F$ is already globally optimal in $I_8$, and $\frac{1}{8}E_8^{\mathrm{line}} \le \frac{1}{30}D_L + O(1)$ absorbs $\mu([\mathfrak A]^{-1})$ on $\Theta F$ without changing direction. |
| **KILL** | One-cusp weight-0 eta spanning (`R-1.1`) & additive-only `R-9.1` | `LOW` | Refuted unconditionally (`5c23abe` Walsh–Hadamard rank $O_k(1)$ vs. $M-g \to \infty$; `ef917bc` §4.1 rank/index failures at 6/8 oldform levels). |
| **KILL** | Pure LP-rounding + full-kernel `T1`/`T9` $\mu(L_S)$ attacks decoupled from $W_- = f^\perp$ | `LOW` | Obstructed by **Theorem 2.1**: `T1`-exact genuine modular kernels admit Grassmannian-tilted complements with $D_a(S) \asymp N^2$, $\mu(L) \le 1$, and $t_f \ge \lceil H/D_a(S)\rceil \to \infty$. |
| **KILL** | Further positive real-tilt optimizations of absolute-divisor majorants at `41959` | `LOW` | Exhausted at `53.6B` / `82.1B` / `98.0B` cutoffs (`astra63_w20_spar4_41959`); positive majorants cannot cross `1` feasibly without signed cancellation. |
| **FREEZE** | Rotating among new fixed receiver curves beyond $\{F_4, D_8, C_*, E_1\}$ & generic Prym/Fu covers | `LOW` | Split Prym (`c6f0ed7`) and Fu Heisenberg (`B481`) are obstructed; $\{F_4, D_8, C_*, E_1\}$ already realize minimal genus ($2$), group law, and contact parity. |
| **FREEZE** | Pure character-table / multiplicative coherence inequalities targeting `R_trace` $A(X)=o(X)$ | `LOW` | Obstructed by **Theorem 3.1**: Rademacher prime twists preserve all local $\mathrm{SL}_2$ Euler recurrences and diagonal $L^2$ bounds while forcing $\mathbb E[A^{(\varepsilon)}(X)] \gg X$. |
| **AMPLIFY** | **Global cross-place absolute norm bounds on $\Theta F \cap I_8$ (and depth-$n$ $I_{2^{n+1}}$) tested against `S1b`** | `HIGH` $\to$ `VERY_HIGH` | With $\mu([\mathfrak A]^{-1})$ absorbed by **Theorem 1.2**, focus directly on Arakelov/theta or two-point divided-difference sources moving cost between ramified $\Delta_L$ primes and unramified/$\infty$ poles (`OBL-THETA-ABS`). |
| **AMPLIFY** | **Petersson repulsion $\min_{\gamma \in \Lambda_{\mathrm{mod}} \setminus f^\perp} |\langle \gamma, f \rangle_{\mathrm{Pet}}|$ + sparse/all-cusps frames** | `HIGH` $\to$ `VERY_HIGH` | **Theorem 2.2** proves this is the exact non-circular bridge escaping **Theorem 2.1**; combine `T9` all-cusps integrality with Petersson trace / Rankin–Selberg pairing against $f$. |
| **AMPLIFY** | **Signed off-diagonal shifted-convolution & Cusp-Laguerre $\tau_{n,r}$ ($\kappa=4$, fixed $r$) on $(2_a, 2_b)$** | `HIGH` | **Theorem 3.1 & 3.2** unify `R_trace` and `f65fdaf`'s Laguerre probe; exploit Booker's finite-$r$ allowance and Fricke/Voronoï additive coupling across $m - n = h \ne 0$, benchmarking every inequality against Rademacher and virtual $\theta$ controls. |
| **AMPLIFY** | **Adversarial cross-family audit of `c6f0ed7` all-rank `Vojta => EffectiveSubspace` & `365199d` `B5` BMY stack/collar comparison** | `HIGH` | Direct archive-graph leverage (`K_qual / K_exact`) if `c6f0ed7` §B4's higher-rank normal descent and `365199d` §B5's denominator-clearing comparison survive line-by-line verification. |

---

## 4. Dual-List Summary & Standard Lane Completion Record

### List B — Proved Unconditionally in This Review (`ZFC =>`)
1. **Theorem 1.1 (`[derived]`):** Unconditional depth-2 tensor-stabilization no-go ($E_m \ge \frac{m}{2}\log q - O_m(1) \to \infty$ for every fixed $m \ge 1$ on triple-squarefree $(1, q^2 r - 2, q^2 r - 1)$) and global optimality of $\Theta F$ inside the 16-dimensional lattice $I_8$ ($4\log q + O(1)$ vs. $\ge \frac{27}{4}\log q - O(1)$ transverse).
2. **Theorem 1.2 (`[derived]`):** Unconditional Gauss–Minkowski + degree-16 ramification absorption on $\Theta F$: $\frac{1}{8}E_8^{\mathrm{line}} \le \frac{1}{32}\log\operatorname{sf}(ac) + O(1) \le \min(\frac{1}{32}\log R, \frac{1}{30}D_L) + O(1)$ and $h(v) - D_L \le \frac{1}{8}\log\lambda_8^{\mathrm{line}} \le h(v) - \frac{29}{30}D_L + O(1)$ for all positive primitive triples $a+b=c$ ($b$ odd).
3. **Theorem 2.1 & 2.2 (`[derived]` `[computed]`):** `T1`-exact Grassmannian-tilt counterexample on genuine modular lattices (at $N = 37, M = 12, H = 2^{20}$: $\lambda_1(L^*) = 1$, $\mu(L) \le 1$, $D_{\mathrm{tilt}} = \frac{7340032}{699051}$, exact attained $t_f = \kappa_1 = 99{,}865$) and exact equivalence of subpower integral selection (given $\mu(L_S) \le N^{o(1)}$) with Petersson inner-product repulsion $\min_{\gamma \in \Lambda_{\mathrm{mod}}\setminus f^\perp}|\langle \gamma, f \rangle_{\mathrm{Pet}}| \ge N^{-1-o(1)}$.
4. **Theorem 3.1 & 3.2 (`[derived]` `[computed]`):** Exact $-\frac{C_{2_a}}{16\pi} X$ off-diagonal shifted-convolution cancellation law and Rademacher local-$\mathrm{SL}_2$ twist obstruction ($\mathbb E_\varepsilon[A^{(\varepsilon)}(X)] \ge c_0 X$) for `R_trace`, plus exact orthonormal cusp-Laguerre Plancherel identity $\int_0^\infty K_k(-u)K_m(-u)\frac{e^{-u}}{u}du = \frac{\delta_{km}}{k}$ unifying `f96b93e`'s `R_trace` and `f65fdaf`'s Laguerre probe.

### List A — Open Gaps & Prohibited Promotions
1. All six universal Gate C anchors remain **OPEN (`0/6`)**.
2. Theorem 1.2 absorbs the representative surplus $E_8^{\mathrm{line}}$ into $\frac{1}{30}D_L$, **not** the absolute norm $\log \lambda_8^{\mathrm{line}}$; `OBL-THETA-ABS` remains open.
3. Theorem 2.2 identifies Petersson repulsion as the exact non-circular modular bridge, **not** an unconditional proof of that repulsion bound.
4. Theorem 3.2 unifies `R_trace` and the Laguerre singular-value criterion analytically, **not** establishing off-diagonal cancellation for $(2_a, 2_b)$ at $P = 41959$.

```yaml
completion_record:
  proved: "Unconditional (ZFC =>): (1) Theorem 1.1 & 1.2: at depth 2 on F_4/C_*, unrestricted 16-dim surplus E_m -> infinity for every fixed m >= 1 and Theta*F is globally optimal in I_8, yet Gauss reduction + degree-16 ramification of sf(ac) prove E_8^{line}/8 <= (1/32) log sf(ac) + O(1) <= (1/30) D_L + O(1) for every primitive triple a+b=c (b odd); (2) Theorem 2.1 & 2.2: T1-exact Grassmannian-tilt counterexample inside genuine S_2(Gamma_0(N);Z) (exact t_f = kappa_1 = 99865 at N=37, M=12, H=2^20 despite lambda_1(L*)=1, mu(L)<=1, D_tilt=21H/(2H+1)) and exact Petersson-repulsion iff-bridge 1/r_M = min_{gamma notin Lambda_-} |<gamma,f>_Pet|/||f||_Pet^2; (3) Theorem 3.1 & 3.2: exact -(C_{2_a}/(16 pi))X off-diagonal cancellation law + Rademacher SL_2-twist obstruction for R_trace, and unitary cusp-Laguerre Plancherel identity unifying R_trace with f65fdaf's Laguerre matrix."
  open_assumptions: "Point-height-independent absolute norm bound log ||x||_{2^{n+1}} <= 2^{n+1} delta h(v) + C on Theta*F / depth-n towers (OBL-THETA-ABS), Petersson inner-product repulsion min |<gamma,f>_Pet| >= N^{-1-o(1)} (OBL-PET-REP), and signed off-diagonal / cusp-Laguerre singular-value decay for genuine 41959 doublets (OBL-BOOKER-LAGUERRE) remain open."
  refuted: "Uniform boundedness of unrestricted depth-2 canonical trace-dual surplus E_m = O_m(1) for any fixed m >= 1 or any second direction in I_8 (Theorem 1.1); sufficiency of T1 + T9 + mu(L_S) <= O(1) + sharp real separation D_f(S) >= N^{2-o(1)} for subpower integral selection without Petersson orthogonality (Theorem 2.1); sufficiency of local SL_2 Euler coherence + horizontal L^2 bounds for vertical R_trace A(X)=o(X) without additive shifted-convolution input (Theorem 3.1)."
  gate_c_delta: "0/6"
  research_leverage: "HIGH — resolves the depth-2 ideal-class obstruction on Theta*F without extra directions, proves a T1-exact counterexample isolating Petersson repulsion as the exact non-circular SF bridge, and unifies R_trace with the signed Laguerre probe."
  audit_needed: "Independent cross-family check of Theorem 1.1 & 1.2 dyadic/odd valuation ledger on I_{8s}, Theorem 2.1 & 2.2 Petersson-orthogonality quotient identity at composite oldform levels (`op` vs `ac`), and Theorem 3.1 & 3.2 cusp-split Laguerre Parseval constants."
  next_attack: "Directly attack OBL-THETA-ABS on Theta*F cap I_8 (testing against S1b's same-field two-point shift) in parallel with Petersson trace-formula repulsion |<gamma,f>_Pet| on all-cusps integral forms gamma in Lambda_{ac}(Z) and signed shifted-convolution / kappa=4 cusp-Laguerre SVD bounds on (2_a, 2_b) at 41959."
  deliverables_sha256:
    report: "attacks/coach_reviews/review_01_carbon_20261212.md (self; exact file SHA-256 reported in coach handback)"
    verifier: null
    inbox: null
```
