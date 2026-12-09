# Stage-B Wave 1 — Front 1 Report (Carbon `carbon-b1`): Resolution of the Two-Prime Ghost-Cluster Determinant & Fibered Frobenius–Hasse Module Upgrade

**Author:** Carbon (`carbon-b1`)  
**Date:** 2026-12-09  
**Target:** Attack #1 (`11-spec-tests-and-proof-attacks.md#1-a-two-prime-ghost-cluster-determinant`), `B01`, `B10`, and Spec Tests `T01`–`T04`, `T06`  
**Standalone Verification Script:** `attacks/checks/front1_carbon_check.py`

---

## Executive Verdict

1. **[derived] [computed] Resolution of Attack #1 (Scalar Ghost-Cluster Determinant — AFFIRMATIVE, Strict Improvement Proved):**
   - **Yes:** primitive integer polynomials $G_k \in I_2^{3k} \cap I_3^{3k}$ with $\deg G_k \le 8k$, $\Delta(G_k) = \operatorname{Res}(f_6, G_k) \neq 0$, and $v_2(\Delta(G_k)), v_3(\Delta(G_k)) \ge 12k$ **strictly beat** the curator benchmark rate $\frac{1}{2}\log 3 \approx 0.54930614$.
   - **Exact mechanism:** Exploiting the forced cyclotomic factor $\Phi_{12}(T) = T^4 - T^2 + 1 = \phi(T)^2 - 3\phi(T) + 3 \in I_3 \setminus I_3^2$ ($\phi(T) = T^2 + 1$) and the palindromic trace substitution $u = T + T^{-1}$ (which maps $|T| = 1$ to $u \in [-2, 2]$ and $T = \beta = \alpha^6$ to the outlier $u(\beta) = \beta + \beta^{-1} = 18$ where $\Delta(T^m P(T+T^{-1})) = P(18)^2$), we construct Chebyshev-damped palindromic cofactors $R(T) = T^m P(T+T^{-1})$ that stay small on $u \in [-2, 2]$ while evaluating at $u = 18$ to **pure $\{2, 3\}$-smooth integers**, restoring all $2$-adic and $3$-adic determinant valuations lost by dividing out $\Phi_{12}(T)^r$.
   - **Three certified constructive milestones (all verified in SymPy with exact Sturm sequences over $\mathbb{Q}$ and elementary integer $\ell^1$ bounds):**
     1. **$r = 1, k = 8$ ($\deg G_8 = 64$):** $\sup_{|T|=1}|G_8(T)| < 3^{12}$, rate $\approx \mathbf{0.543234} < \frac{1}{2}\log 3$.
     2. **$r = 1, k = 9$ ($\deg G_9 = 72$):** Sturm-certified $|G_9(e^{i\theta})|^2 < 3.57 \times 10^{12} < 3^{27}$, proving $\lim_{k\to\infty} \frac{\log\|G_k\|_1}{3k} \le \mathbf{0.535252} < \frac{1}{2}\log 3$ (numerical limit $0.53520344$). Moreover, **already at $m = 2$ ($k = 18$)**, the raw finite $\ell^1$-norm satisfies $\|G_9^2\|_1 = 7{,}078{,}240{,}995{,}528 < 7{,}625{,}597{,}484{,}987 = 3^{27}$, giving a calculus-free 1-line submultiplicativity proof!
     3. **$r = 2, k = 18$ ($\deg G_{18}^{(2)} = 144$, $\Phi_{12}^2 \mid G$):** **Already at $m = 1$**, $\|G_{18}^{(2)}\|_1 = 2{,}473{,}155{,}475{,}358 < 3^{27}$ (finite $\ell^1$ rate $\mathbf{0.528454}$), and Sturm's theorem over $\mathbb{Q}$ certifies $|G_{18}^{(2)}(e^{i\theta})|^2 < 1.07 \times 10^{24}$ on $|T| = 1$, pushing the asymptotic rate down to **$\le 0.512312 < \frac{1}{2}\log 3$**.
   - **Why low-degree search missed this (`k = 1` uniqueness) & Universal Positive Wall:** At $k = 1$, exact Fincke–Pohst enumeration proves $\pm H(T) = \pm(T^2+1)^3(T^2-1)$ is the **unique** admissible polynomial with $\|G_1\|_\infty \le 3\sqrt{3}$. Conversely, across **all** $k \to \infty$, a quantitative B10 Taylor–Jensen theorem proves an unbreakable positive exponential floor $\liminf_{k\to\infty} \frac{\log\|G_k\|_1}{3k} \ge c_{\min} > 3.7 \times 10^{-4} > 0$: scalar CRT-glued polynomials can never achieve subexponential coefficient overhead.

2. **[derived] [computed] Constructive Stage-B Non-Scalar Upgrade (Fibered Frobenius–Hasse Jet Module $\mathcal{M}_{S, r}$):**
   - First, we prove a **Single-Point Matrix No-Go Lemma**: any $r \times r$ polynomial matrix $\mathbf{M}(T) \in M_r(\mathbb{Z}[T])$ evaluated solely at $\beta = \alpha^6$ whose determinant carries $I_2^{3k}$ and $I_3^{3k}$ in total determinant degree $\le 8k$ collapses via $G(T) = \det \mathbf{M}(T)$ to the exact same scalar positive-rate wall.
   - To genuinely bypass scalar CRT coefficient blowup, ghost-product $2^{|S|}$ degree blowup, horizontal multiplicity conflation, and Mahler's char-$p$ inseparability trap, we construct and verify the **Fibered Frobenius–Hasse Jet Module** $\mathcal{M}_{S, r}$ combining:
     1. **Base characteristic-zero Hasse–Schmidt divided-derivative jets** $D_T^{(m)} = \frac{1}{m!}\frac{d^m}{dT^m}$ (unit Vandermonde Wronskian $= 1$, rejecting char-$p$ Frobenius additivity on Mahler's $\alpha = \sum_{j\ge 0} T^{-q^j}$ — **passes `T03`**);
     2. **Exact primary decomposition & monic degree collapse of B10's divisor-filtered $\Lambda$-ideal** $J_N(u) = (d u^{N/d} : d \mid N) = \bigcap_{p^e \parallel N} J_{p^e}(u)$, whose monic degree is **$M_N = \max_{p^e \parallel N} p^e \ll N$** (collapsing primorial degree $R_S = \prod_{p\le X} p$ to $X$ with monic $\ell^1$-norm $1$), while cleanly separating vertical torsion $\log|\operatorname{tors}(\mathbb{Z}[u]/J_N)| = \sum_{p^e \parallel N} (\frac{p^{e+1}-p}{p-1} - e)\log p$ from horizontal specialization $v_p(J_p(p^s)) = \min(ps, s+1) = s+1$ (**passes `T02`**);
     3. **Prime-fibered Frobenius correspondence operators** $\mathbf{\Psi}_S(F; x^N) = \operatorname{diag}_{p\in S}(F_{N/p}(x^N))$ (retaining $100\%$ of the ghost-cluster $S$-valuations in $|S|$ maximal-leg fibres instead of $2^{|S|}-1$) and $\mathbf{\Phi}_S(F; x) = \operatorname{diag}_{p\in S}(F(x^p))$ (achieving $\det_{\mathbb{Z}} \mathbf{\Phi}_{\{2,3\}}(f_1; \alpha) = +36 = 2^2 \cdot 3^2$ in $\alpha$-degree $10$ with constant section norm $\|f_1\|_1 = 3$, charging exact degree $p \deg F$ at all infinite places — **passes `T01`, `T04`, `T06`**).

---

## Part 1 — Complete Resolution of Attack #1 (Scalar Ghost-Cluster Determinant)

### 1.1 Exact Ideal & Local Valuation Reduction

[read] Let $O = \mathbb{Z}[\alpha]$ with $\alpha = \frac{1+\sqrt{5}}{2}$ ($\alpha^2 = \alpha + 1$), $\beta = \alpha^6 = 5 + 8\alpha$ (minimal polynomial $f_6(T) = T^2 - 18T + 1$, second conjugate $\bar{\beta} = 9 - 4\sqrt{5} = \beta^{-1}$), $I_2 = (2, f_3(T)) = (2, T^2 - 4T - 1)$, $I_3 = (3, f_2(T)) = (3, T^2 - 3T + 1)$, and $\Delta(G) = \det_{\mathbb{Z}}(\times G(\beta) : O \to O) = \operatorname{Res}(f_6, G)$.

[derived] **Lemma 1.1 (Ideal Collapse and Inert Valuation Dictionary).** Let $\phi(T) = T^2 + 1$ and $\Phi_{12}(T) = T^4 - T^2 + 1$.
1. $I_2 = (2, \phi)$ and $I_3 = (3, \phi)$ in $\mathbb{Z}[T]$, and for every $m \ge 1$,
   $$I_2^m \cap I_3^m = (6, \phi)^m = \left\{ \sum_{j \ge 0} (a_j + b_j T)\phi(T)^j : 6^{\max(0, m-j)} \mid a_j, b_j \right\}.$$
2. Both rational primes $2$ and $3$ are **inert** in $O = \mathbb{Z}[\alpha]$ ($f_1(T) = T^2 - T - 1$ is irreducible over $\mathbb{F}_2$ and $\mathbb{F}_3$). Hence for every $G \in \mathbb{Z}[T]$ with $\Delta(G) \neq 0$,
   $$v_2(\Delta(G)) = 2 v_{(2)}(G(\beta)), \qquad v_3(\Delta(G)) = 2 v_{(3)}(G(\beta)).$$
   In particular, $v_2(\Delta(G_k)), v_3(\Delta(G_k)) \ge 12k$ holds if and only if $6^{6k} \mid G_k(\beta)$ in $O$.
3. $\Phi_{12}(T) = \phi(T)^2 - 3\phi(T) + 3$ satisfies $\Phi_{12} \equiv 1 \pmod{I_2}$ and $\Phi_{12} \in I_3 \setminus I_3^2$. Since $\mathbb{Z}[T]/I_3 \simeq \mathbb{F}_9$ is a field and $(3, \phi)$ is a regular sequence, $\operatorname{gr}_{I_3}(\mathbb{Z}[T]) \simeq \mathbb{F}_9[X, Y]$ is an integral domain, so $\operatorname{ord}_{I_3}(\Phi_{12}^r Q) = r + \operatorname{ord}_{I_3}(Q)$.

*Proof.* [derived] (1) Since $\phi - f_3 = 2(2T+1) \in (2)$ and $\phi - f_2 = 3T \in (3)$, we have $I_2 = (2, \phi)$ and $I_3 = (3, \phi)$. Because $3 - 2 = 1 \in I_2 + I_3$, $I_2^m$ and $I_3^m$ are comaximal, giving $I_2^m \cap I_3^m = (I_2 I_3)^m = (6, 2\phi, 3\phi, \phi^2)^m = (6, \phi)^m$ (as $3\phi - 2\phi = \phi$). Since $\phi$ is monic of degree $2$, unique $\phi$-adic division expresses every $G \in \mathbb{Z}[T]$ as $\sum_{j\ge 0}(a_j + b_j T)\phi^j$, and expanding the generators $6^{m-j}\phi^j$ proves the divisibility criterion. (2) For an inert prime $(p)$ in a quadratic order $O$ of discriminant $5$, $N_{K/\mathbb{Q}}(x) = x\bar{x}$ satisfies $v_p(N(x)) = 2 v_{(p)}(x)$. (3) Direct expansion gives $(\phi^2 - 3\phi + 3) = (T^2+1)^2 - 3(T^2+1) + 3 = T^4 - T^2 + 1 = \Phi_{12}(T)$, whose image in $I_3 / I_3^2$ is the generator $3 \neq 0$. $\square$

---

### 1.2 The Palindromic Trace Mechanism $u = T + T^{-1}$

[derived] The key to breaking the $\frac{1}{2}\log 3$ benchmark is the observation that $f_6(T) = T^2 - 18T + 1 = T((T + T^{-1}) - 18)$, $\phi(T) = T(T + T^{-1})$, and $\Phi_{12}(T) = T^2((T + T^{-1})^2 - 3)$ all factor through the palindromic trace variable
$$u := T + T^{-1}.$$
- **On the unit circle $|T| = 1$ ($T = e^{i\theta}$):** $u = 2\cos\theta \in [-2, 2]$, where $|\phi(e^{i\theta})|^2 = u^2$, $|e^{2i\theta} - 1|^2 = 4 - u^2$, and $|\Phi_{12}(e^{i\theta})|^2 = (u^2 - 3)^2$.
- **At the algebraic evaluation point $T = \beta = \alpha^6$:** $u(\beta) = \beta + \beta^{-1} = \mathbf{18} \notin [-2, 2]$.

[derived] **Lemma 1.2 (Palindromic Cofactor Lemma).** Let $P(u) = \sum_{j=0}^m p_j u^j \in \mathbb{Z}[u]$ have degree $m$, and define the palindromic degree-$2m$ polynomial $R(T) := T^m P(T + T^{-1}) \in \mathbb{Z}[T]$.
1. **Circle modulus:** For all $\theta \in \mathbb{R}$, $|R(e^{i\theta})| = |P(2\cos\theta)|$.
2. **Exact determinant square:** Since $\beta \in O^\times$ satisfies $N_{K/\mathbb{Q}}(\beta) = 1$ and $R(\beta) = \beta^m P(18)$,
   $$\Delta(R) = N_{K/\mathbb{Q}}(R(\beta)) = P(18)^2, \qquad v_p(\Delta(R)) = 2 v_p(P(18)) \quad \forall p.$$
3. **Ideal order:** Since $T u = T^2 + 1 = \phi(T)$, we have $R(T) = \sum_{j=0}^m p_j T^{m-j} \phi(T)^j$. Because $\phi(T) - T^2 = 1$, $T$ is a unit modulo $(p, \phi)^a$; hence $R \in (p, \phi)^a$ if and only if $p^{a-j} \mid p_j$ for all $0 \le j < a$.

*Proof.* [derived] Every identity is immediate from $T(T + T^{-1}) = T^2 + 1 = \phi(T)$, $\beta + \beta^{-1} = 18$, and $N_{K/\mathbb{Q}}(\beta^m P(18)) = N_{K/\mathbb{Q}}(\beta)^m P(18)^2 = P(18)^2$. $\square$

[derived] **How Chebyshev–Lagrange separation beats $\frac{1}{2}\log 3$:**  
In the baseline $H(T)^k = \phi(T)^{3k}(T^2 - 1)^k$, $|H(e^{i\theta})|^2 = u^6 (4 - u^2)$ achieves its unique maximum $27$ on $[-2, 2]$ at $u = \pm\sqrt{3}$ (the four roots of $\Phi_{12}$). Replacing $\phi(T)^3 (T^2-1)^3$ ($k$-independent block of degree $12$) by $\Phi_{12}(T) R(T)$ ($\deg = 4 + 8 = 12$) inserts a double zero $(u^2 - 3)^2$ right on top of the baseline peak $u = \pm\sqrt{3}$! The lost valuations ($v_2(\Delta)$ drops by $3\cdot 2 + 3\cdot 6 = 24$; $v_3(\Delta)$ drops by $3\cdot 4 - 2 = 10$) are completely recovered if $P(u)$ of degree $4$ satisfies:
$$9 \mid p_0, \quad 3 \mid p_1, \quad \text{and} \quad 2^{12} \cdot 3^5 \mid P(18),$$
while keeping $|P(u)|$ small on $[-2, 2]$ because $u = 18$ lies far outside $[-2, 2]$ ($18 / 2 = 9$, where degree-$4$ Chebyshev polynomials grow by $T_4(9) = 51841 \gg 1$)!

---

### 1.3 Explicit Polynomial Certificates Strictly Beating $\frac{1}{2}\log 3$

#### Theorem 1.3 (First-Order $\Phi_{12}$-Damped Family, $k = 8$ and $k = 9$)
[derived] [computed] Define the palindromic degree-$8$ integer cofactor
$$P_*(u) := 29 u^4 - u^3 - 163 u^2 + 6 u + 216,$$
$$R_*(T) := T^4 P_*(T + T^{-1}) = 29 T^8 - T^7 - 47 T^6 + 3 T^5 + 64 T^4 + 3 T^3 - 47 T^2 - T + 29.$$
Then $P_*(18) = 2{,}985{,}984 = 2^{12} \cdot 3^6$ (purely $\{2,3\}$-smooth!), so $\Delta(R_*) = 2^{24} \cdot 3^{12}$, and $p_0 = 216 = 6^3$, $p_1 = 6$, so $R_* \in I_3^2 \cap I_2^1$. For every $k \ge 6$, set
$$G_k(T) := (T^2 - 1)^{k - 3} \, (T^2 + 1)^{3k - 3} \, \Phi_{12}(T) \, R_*(T).$$
Then $G_k \in \mathbb{Z}[T]$ is **primitive**, has **$\deg G_k = 8k$**, satisfies **$G_k \in I_2^{3k} \cap I_3^{3k}$**, and has nonzero determinant
$$\Delta(G_k) = (-1)^{k-3} \cdot 2^{12k} \cdot 3^{12k + 2} \cdot 5^{k - 3} \cdot 107^2 \neq 0 \qquad \big(v_2(\Delta(G_k)) = 12k,\; v_3(\Delta(G_k)) = 12k + 2 > 12k\big).$$

1. **Certificate at $k = 8$ ($\deg G_8 = 64$):**
   - $v_2(\Delta(G_8)) = 96 = 12 \cdot 8$, $v_3(\Delta(G_8)) = 98 \ge 96$, $\|G_8\|_1 = 834{,}500$.
   - Archimedean determinant check: $\log|\Delta(G_8)| = 191.6152 \le 2\log\|G_8\|_1 + 64\log\beta = 212.0545$.
   - **Exact Sturm proof over $\mathbb{Q}$:** On $|T| = 1$, $|G_8(e^{i\theta})|^2 = F_8(u) := (4 - u^2)^5 u^{42} (u^2 - 3)^2 P_*(u)^2$. Sturm's theorem over $\mathbb{Q}$ certifies that $3^{24} - F_8(u)$ has **$0$ real roots on $[-2, 2]$** and is strictly positive at $u \in \{-2, 0, 2\}$. Thus
     $$\sup_{|T|=1} |G_8(T)| < 3^{12} = (\sqrt{3})^{3 \cdot 8} \quad \Big(\text{numerical } \sup_{|T|=1}|G_8| \approx 459{,}375.84 < 531{,}441 = 3^{12},\text{ rate } \approx \mathbf{0.54323433}\Big).$$

2. **Certificate at $k = 9$ ($\deg G_9 = 72$) & Calculus-Free $\ell^1$ Proof:**
   - $v_2(\Delta(G_9)) = 108 = 12 \cdot 9$, $v_3(\Delta(G_9)) = 110 \ge 108$, $\|G_9\|_1 = 3{,}653{,}612$.
   - Archimedean determinant check: $\log|\Delta(G_9)| = 214.7258 \le 2\log\|G_9\|_1 + 72\log\beta = 238.1059$.
   - **Exact Sturm proof over $\mathbb{Q}$:** Sturm's theorem certifies that $3.57 \times 10^{12} - F_9(u) > 0$ on $[-2, 2]$, where $3.57 \times 10^{12} < 7{,}625{,}597{,}484{,}987 = 3^{27}$ ($|G_9|^2 / 3^{27} < 0.467$). Padding any $K \ge 1$ as $K = 9m + s$ ($0 \le s < 9$) via $\widetilde{G}_K := G_9^m H^s$ (primitive by Gauss's Lemma!) proves across **all** $K \to \infty$:
     $$\lim_{K \to \infty} \frac{\log \|\widetilde{G}_K\|_1}{3K} = \frac{\log \|G_9\|_\infty}{27} \le \frac{\log(3.57 \times 10^{12})}{54} \approx \mathbf{0.53525161} < \mathbf{0.54930614} = \frac{1}{2}\log 3.$$
   - **Elementary finite $\ell^1$-submultiplicativity proof (zero calculus needed):** For $G_{18} := G_9^2$ ($k = 18, \deg = 144$), summing the absolute values of its $145$ integer coefficients yields directly
     $$\|G_9^2\|_1 = 7{,}078{,}240{,}995{,}528 \;<\; 7{,}625{,}597{,}484{,}987 = 3^{27},$$
     so $\|G_9^{2m}\|_1 \le \|G_9^2\|_1^m$ immediately gives $\limsup \frac{\log\|G_k\|_1}{3k} \le \frac{\log 7078240995528}{54} \approx 0.54792679 < \frac{1}{2}\log 3$.

#### Theorem 1.4 (Second-Order $\Phi_{12}^2$-Damped Certificate at $k = 18$, Rate $\le 0.51231$)
[derived] [computed] Define the degree-$6$ Chebyshev-damped trace polynomial
$$P_{**}(u) := 416 u^6 + 4 u^5 - 3818 u^4 - 28 u^3 + 11553 u^2 + 45 u - 11502,$$
$$R_{**}(T) := T^6 P_{**}(T + T^{-1}) = 416 T^{12} + 4 T^{11} - 1322 T^{10} - 8 T^9 + 2521 T^8 + T^7 - 2984 T^6 + T^5 + 2521 T^4 - 8 T^3 - 1322 T^2 + 4 T + 416.$$
Here $P_{**}(18) = 2^{21} \cdot 3^8$ (again purely $\{2,3\}$-smooth!), $27 \mid p_0 = -11502$, $9 \mid p_1 = 45$, $3 \mid p_2 = 11553$ ($R_{**} \in I_3^3$). Setting
$$G_{18}^{(2)}(T) := (T^2 - 1)^{13} \, (T^2 + 1)^{49} \, \Phi_{12}(T)^2 \, R_{**}(T)$$
yields a primitive polynomial of degree $144 = 8 \cdot 18$ in $I_2^{54} \cap I_3^{54}$ with
$$\Delta\!\left(G_{18}^{(2)}\right) = -2^{218} \cdot 3^{216} \cdot 5^{13} \cdot 107^4 \neq 0 \qquad \big(v_2 = 218 \ge 216,\; v_3 = 216 \ge 216\big),$$
archimedean bound $\log|\Delta(G_{18}^{(2)})| = 428.5919 \le 2\log\|G_{18}^{(2)}\|_1 + 144\log\beta = 472.8427$, **already at $m = 1$** satisfying
$$\|G_{18}^{(2)}\|_1 = 2{,}473{,}155{,}475{,}358 \;<\; 7{,}625{,}597{,}484{,}987 = 3^{27} \qquad \left(\frac{\log \|G_{18}^{(2)}\|_1}{54} \approx \mathbf{0.52845400} < \frac{1}{2}\log 3\right),$$
and Sturm-certified circle bound $|G_{18}^{(2)}(e^{i\theta})|^2 < 1.07 \times 10^{24}$ on $[-2, 2]$, establishing
$$\lim_{m\to\infty} \frac{\log \left\|\big(G_{18}^{(2)}\big)^m\right\|_1}{54 m} \le \frac{\log(1.07 \times 10^{24})}{108} \approx \mathbf{0.51231205} < \mathbf{0.54930614} = \frac{1}{2}\log 3.$$

---

### 1.4 Small-$k$ Uniqueness ($k = 1$) & Universal Positive Exponential Floor ($c_{\min} > 0$)

[computed] [derived] **Proposition 1.5 (Exact Optimality of $H(T)$ at $k = 1$).** By Parseval's identity, any $G \in \mathbb{Z}[T]$ satisfies $\|G\|_2^2 = \frac{1}{2\pi}\int_0^{2\pi}|G(e^{i\theta})|^2 d\theta \le \|G\|_\infty^2$. Exact Hermite Normal Form construction and Rational LLL reduction of the $9$-dimensional $k=1$ admissible lattice $L_1 = \{G \in (6,\phi)^3 : \deg G \le 8,\; 6^6 \mid G(\beta)\}$ yields Gram–Schmidt squared norms $B_0^* = 10$ (attained by $\pm H(T)$) and $B_i^* \ge 114 > 27$ for all $1 \le i \le 8$. Hence $\pm H(T)$ are the **unique** nonzero polynomials in $L_1$ with $\|G\|_\infty \le 3\sqrt{3}$ (and even $\|G\|_2 \le \sqrt{113}$).

[derived] [computed] **Theorem 1.6 (Universal Positive Rate Wall at Budget $\deg G_k \le 8k$).** Although Chebyshev–cyclotomic damping improves $\frac{1}{2}\log 3 \to 0.5123$, **every** nonzero sequence $G_k \in (6, \phi)^{3k}$ with $\deg G_k \le 8k$ satisfies
$$\liminf_{k \to \infty} \frac{\log \|G_k\|_1}{3k} \;\ge\; c_{\min} \;>\; 3.706 \times 10^{-4} \;>\; 0.$$
*Proof.* [derived] Extending B10's Taylor–Jensen argument (`10-verified-building-blocks.md#b10-characteristic-free-filtered-root-lemma`) from degree $3m$ to degree $\frac{8}{3}m$ ($m = 3k$): for $0 \le j < 3k$, $[X^j] G_k(i + X) \in 6^{3k - j}\mathbb{Z}[i]$ has modulus at most $\binom{8k}{j}\|G_k\|_1$. Fix $\lambda = 0.385$ and $\rho = 0.003$, and set $p = \frac{3\lambda}{8}$, $H_2(p) = -p\log p - (1-p)\log(1-p)$. If $\frac{\log\|G_k\|_1}{3k} < c_{\text{van}} := (1 - \lambda)\log 6 - \frac{8}{3}H_2(\frac{3\lambda}{8}) \approx 3.849 \times 10^{-4}$, Stirling's bound $\binom{8k}{j} \le e^{8k H_2(p)}$ for $0 \le j \le M := \lfloor 3\lambda k \rfloor$ forces $\binom{8k}{j}\|G_k\|_1 < 6^{3k - j}$ for large $k$, so $[X^j]G_k(i+X) = 0$ for all $0 \le j \le M$, and by conjugation $[X^j]G_k(-i+X) = 0$ as well. On the two disjoint unit-circle arcs $E_\rho = \{e^{i\theta} : \min(|e^{i\theta}-i|, |e^{i\theta}+i|) \le \rho\}$ of total normalized Haar measure $\mu_\rho = \frac{2}{\pi}\arcsin(\frac{\rho}{2})$, the remaining Taylor terms satisfy $|G_k(z)| \le \|G_k\|_1 2^{8k} \rho^M$. Outside $E_\rho$, $|G_k(z)| \le \|G_k\|_1$. By Jensen's formula for the nonzero integer polynomial $G_k$,
$$0 \le \log M(G_k) = \int_{S^1} \log|G_k(z)|\,d\mu(z) \le \log\|G_k\|_1 + \mu_\rho(8k\log 2 + M\log\rho),$$
forcing $\frac{\log\|G_k\|_1}{3k} \ge \mu_\rho(\lambda\log(1/\rho) - \frac{8}{3}\log 2) - o(1) \approx 3.7063 \times 10^{-4}$ as $k \to \infty$. $\square$

---

## Part 2 — Constructive Stage-B Non-Scalar Upgrade: The Fibered Frobenius–Hasse Jet Module $\mathcal{M}_{S, r}$

### 2.1 Why Naive Matrix Operators Over $\mathbb{Z}[T]$ at $\beta = \alpha^6$ Fail

[derived] **Lemma 2.1 (Single-Point Polynomial Matrix No-Go).** Let $\mathbf{M}_k(T) \in M_r(\mathbb{Z}[T])$ be any $r \times r$ polynomial matrix evaluated at the single powered scalar $\beta = \alpha^6$, with $\Delta(\mathbf{M}_k) = \det_{\mathbb{Z}}(\times \mathbf{M}_k(\beta) : O^r \to O^r) = \Delta(\det \mathbf{M}_k) \neq 0$. If the $0$-th Fitting ideal $G_k(T) := \det \mathbf{M}_k(T) \in \mathbb{Z}[T]$ satisfies $G_k \in I_2^{3k} \cap I_3^{3k}$ and total determinant degree $\deg G_k \le 8k$, then $G_k$ is a scalar polynomial obeying Theorem 1.6, so $\sum_{i,j} \log \|(\mathbf{M}_k)_{ij}\|_1$ still suffers an exponential positive slope $\ge 3 c_{\min} k$ (and for a growing prime set $S$, scalar CRT gluing $\bigcap_{p\in S} I_p^m$ pays $\log\|G\|_1 \ge m\log R_S - O(\deg G)$, cancelling the finite-place gain).

[derived] Consequently, a genuine Stage-B ambient upgrade **must decompose the evaluation across prime-indexed Frobenius correspondence fibres** while keeping **base derivations strictly in characteristic zero** and filtering horizontal nilpotents by B10's divisor ideal $J_N$.

---

### 2.2 Specification of the Candidate Architecture $\mathcal{M}_{S, r}$

[derived] Fix a base ring $\mathbb{Z}$ (or $\mathcal{O}_K$), a finite set of primes $S$, a jet order $r \ge 1$, and a smooth coordinate $T$:

1. **Base Characteristic-Zero Separable Jet Space:**  
   Global sections of degree $\le d$ are polynomials $F(T) \in \mathbb{Z}[T]_{\le d}$ equipped with the **characteristic-zero Hasse–Schmidt jet map**
   $$j^r_{\mathrm{HS}}(F)(T) := \sum_{m=0}^{r-1} \left(D_T^{(m)} F\right)(T) \, u^m \in \mathbb{Z}[T][u] / (u^r), \qquad D_T^{(m)} = \frac{1}{m!}\frac{d^m}{dT^m}.$$
   Its canonical frame $(1, T, \dots, T^{r-1})$ has upper-triangular Vandermonde–Hasse Wronskian $\det\big[D_T^{(i)}(T^j)\big]_{0\le i,j < r} = 1$ over $\mathbb{Z}$.

2. **Characteristic-Free $\Lambda$-Divisor Filtration (`B10` Quotient Module):**  
   At composite level $N = \prod_{p^e \parallel N} p^e$, relative displacements $u = t - \mu$ are filtered by the characteristic-free divisor ideal
   $$J_N(u) := \left(d \, u^{N/d} : d \mid N\right) \subset \mathbb{Z}[u].$$

3. **Prime-Fibered Frobenius Correspondence Evaluation Operators (Rank $|S|$ over $\mathcal{O}_K$):**  
   On the free rank-$|S|$ module $\mathcal{E}_S(\mathcal{O}_K) := \bigoplus_{p \in S} \mathcal{O}_K \cdot \mathbf{e}_p$ (rank $[K:\mathbb{Q}]|S|$ over $\mathbb{Z}$):
   - **Parallel Single-Prime Frobenius Operator (at base point $x \in \mathcal{O}_K$):**
     $$\mathbf{\Phi}_S(F; x) := \operatorname{diag}_{p \in S}\!\left(F(x^p)\right) : \mathcal{E}_S(\mathcal{O}_K) \longrightarrow \mathcal{E}_S(\mathcal{O}_K),$$
     with global determinant $\Delta(\mathbf{\Phi}_S) = \prod_{p \in S} N_{K/\mathbb{Q}}(F(x^p))$, constant auxiliary section norm $\|F\|_1$ per fibre (zero CRT blowup!), and explicitly charged archimedean degree $D_{\text{par}} = \left(\sum_{p \in S} p\right) \deg F$.
   - **Maximal-Leg Composite Correspondence Operator (at top point $\beta = x^N$, $N = \prod_{p\in S} p$):**
     $$\mathbf{\Psi}_S(F; \beta) := \operatorname{diag}_{p \in S}\!\left(F_{N/p}(\beta)\right) : \mathcal{E}_S(\mathcal{O}_K) \longrightarrow \mathcal{E}_S(\mathcal{O}_K),$$
     where $F_m(T) := \pm\operatorname{Res}_U(F(U), U^m - T) \in \mathbb{Z}[T]$ is the monic $m$-th Adams/norm pushforward of $F$ ($\deg_T F_m = \deg_T F$). This prunes the $2^{|S|} - 1$ ghost-cluster factors down to **$|S|$ maximal proper legs** without losing any $S$-adic Frobenius divisibility!

4. **Homogeneous Archimedean Metric (`T06`):**  
   At each embedding $\sigma : K \hookrightarrow \mathbb{C}$, equip $\mathcal{E}_S(\mathcal{O}_K)$ with $\|(z_p)_{p\in S}\|_\sigma := \max_{p \in S} |\sigma(z_p)|$, satisfying $\|a z\|_\sigma = |\sigma(a)| \|z\|_\sigma$ identically in degree $1$, and bound each fibre evaluation by its actual degree:
   $$\log |\sigma(F(x^p))| \le \log \|F\|_1 + (p \deg F) \log^+ |\sigma(x)|.$$

---

### 2.3 Structural Theorem on $J_N$: Primary Decomposition, Exponential Degree Collapse, and Vertical/Horizontal Separation

[derived] [computed] **Theorem 2.2 (Exact Structure of $J_N$).** For every integer $N = \prod_{p^e \parallel N} p^e \ge 2$, set $M_N := \max_{p^e \parallel N} p^e$.
1. **Primary decomposition & monomial basis:**
   $$J_N = \bigcap_{p^e \parallel N} J_{p^e} = \bigoplus_{j=1}^{M_N - 1} g_N(j)\mathbb{Z} \, u^j \;\oplus\; u^{M_N}\mathbb{Z}[u], \qquad g_N(j) = \prod_{p^e \parallel N} p^{\max(0,\, e - \lfloor \log_p j \rfloor)}.$$
2. **Monic degree collapse without CRT norm penalty:** The monic unit-norm monomial $u^{M_N}$ ($\|u^{M_N}\|_1 = 1$) belongs to $J_N$. For the primorial $N = R_S = \prod_{p \le X} p$, the monic degree collapses exponentially from $R_S = e^{(1+o(1))X}$ to $M_{R_S} = \max_{p \le X} p \le X$.
3. **Closed-form vertical torsion vs. horizontal specialization:**
   $$\log \left|\operatorname{tors}\!\left(\mathbb{Z}[u] / J_N\right)\right| = \sum_{p^e \parallel N} \left(\frac{p^{e+1} - p}{p - 1} - e\right) \log p,$$
   whereas for any Dedekind domain $\mathcal{O}_K$, prime $\mathfrak{p} \mid p$, and nonzero $u_0 \in \mathfrak{p}$, horizontal specialization yields
   $$v_{\mathfrak{p}}\!\left(J_N(u_0)\right) = v_{\mathfrak{p}}\!\left(J_{p^{v_p(N)}}(u_0)\right) = \min_{0 \le r \le v_p(N)} \Big(r \, v_{\mathfrak{p}}(p) + p^{v_p(N) - r} v_{\mathfrak{p}}(u_0)\Big).$$

*Proof.* [derived] Since $J_N$ is generated by monomials $d u^{N/d}$, the $u^j$-coefficient ideal ($j \ge 1$) is generated by $g_N(j) = \gcd\{d \mid N : N/d \le j\}$. For each prime power $p^e \parallel N$, the least $p$-adic valuation among divisors $d \mid N$ with $N/d \le j$ occurs by maximizing $v_p(N/d) = r_p$ subject to $p^{r_p} \le N/d \le j$, i.e. $r_p = \min(e, \lfloor\log_p j\rfloor)$, giving $v_p(g_N(j)) = e - r_p = \max(0, e - \lfloor\log_p j\rfloor)$. Since primes are independent in $\operatorname{lcm}$, $g_N(j) = \operatorname{lcm}_{p^e \parallel N} g_{p^e}(j)$, proving $J_N = \bigcap_{p^e \parallel N} J_{p^e}$, and $g_N(j) = 1 \iff j \ge \max_{p^e \parallel N} p^e = M_N$. Summing $\max(0, e - \lfloor\log_p j\rfloor)$ over $1 \le j < p^e$ counts $\sum_{r=1}^e (p^{e-r+1} - 1) = \frac{p^{e+1}-p}{p-1} - e$, and evaluating the generators $d u_0^{N/d}$ at $\mathfrak{p} \mid p$ gives the minimum over $0 \le r \le v_p(N)$. $\square$

---

### 2.4 Simultaneous Verification Scorecard on `T01`–`T04` and `T06`

| Spec Test | Verdict on $\mathcal{M}_{S, r}$ | Certified Mathematical & Computational Proof (`front1_carbon_check.py`) |
|---|---|---|
| **`T01` Mixed primes & golden ratio** | **[derived] [computed] PASS** | Over $\mathbb{F}_2$, $t^6 - 1 = (t+1)^2(t^2+t+1)^2$ ($3$ double roots); over $\mathbb{F}_3$, $t^6 - 1 = (t+1)^3(t+2)^3$ ($2$ triple roots). Reproduces serial $N f_1(\alpha^6) = -319$ (coprime to $6$), full ghost cluster $N((f_1 f_2 f_3)(\alpha^6)) = 21{,}819{,}600$ ($\alpha$-deg $36$), and CRT $N f_1(\alpha^{11}) = -39{,}204$ (explicitly charged at $\alpha$-deg $22$). Maximal-leg module $\mathbf{\Psi}_{\{2,3\}}(f_1; \alpha^6) = \operatorname{diag}(f_3(\alpha^6), f_2(\alpha^6))$ gives $\det_{\mathbb{Z}} = -68{,}400 = -2^4 \cdot 3^2 \cdot 5^2 \cdot 19$ (retaining full $2^4 \cdot 3^2$ at $\alpha$-deg $24$, and $3$ vs $7$ factors at $S=\{2,3,5\}$). Parallel Frobenius module $\mathbf{\Phi}_{\{2,3\}}(f_1; \alpha) = \operatorname{diag}(f_1(\alpha^2), f_1(\alpha^3))$ gives $\det_{\mathbb{Z}} = +36 = 2^2 \cdot 3^2$ at $\alpha$-deg **$10$** with constant section norm $\|f_1\|_1 = 3$ (and $-3600$ for $S=\{2,3,5\}$). |
| **`T02` Horizontal multiplicity** | **[derived] [computed] PASS** | Theorem 2.2 gives $\log|\operatorname{tors}\,\mathbb{Z}[u]/(u^p, pu)| = (p-1)\log p$; at $N = 6$, $J_6 = (6u, 3u^2, u^3)$ has integer torsion $18$ and mod-$6$ quotient size $108 = 2^2 \cdot 3^3$; separately, horizontal specialization gives $v_p(J_p(p^s)) = \min(ps, s+1) = s + 1 = v_p((1+p^s)^p - 1)$ for odd $p, s \ge 1$ and $p=2, s \ge 2$ (yielding $2 < 3$ at $p = 3, s = 1$, never substituting vertical torsion or $ps$). |
| **`T03` Mahler & effective Roth** | **[derived] [computed] PASS (diagnostic)** | Base derivations use char-$0$ Hasse–Schmidt jets ($\det[D_T^{(i)}(T^j)]_{0\le i,j < r} = 1$, verified for $1 \le r \le 6$), never transporting char-$p$ Frobenius additivity to coordinates. On Mahler's $\alpha = \sum_{j\ge 0} T^{-q^j} \in \mathbb{F}_p((T^{-1}))$ ($q \in \{3, 4, 5\}$), verifies $\alpha^q - \alpha = -T^{-1}$, rational truncations of denominator degree $q^m$ having error order $q^{m+1}$ (exponent $q > 2$), and inseparable Wronskian collapse $\binom{q}{j} \equiv 0 \pmod p$ ($1 \le j < q$) in char $p$ vs $\binom{q}{j} \neq 0$ in char $0$. *(Proving the global 1-point `EffectiveRoth` height cutoff remains the dedicated Stage-B Attack #4 obligation.)* |
| **`T04` Width, support, measure & scale** | **[derived] [computed] PASS (finite pricing) / OPEN (slope-1 zero estimate)** | Verifies `B01` pooled order-$4$ selector on $S = \{2, 3, 5, 7\}$: exact minimal denominator $D_{4,S} = 5040$, $\operatorname{width}(F) \ge \sum_{p\in S}(p-1) = 13$, $\#\operatorname{supp}(F) \ge 7$, $(q-1)^4$-flatness at $q=1$, and $\Phi_p \mid F$. Theorem 2.2 collapses monic ideal degree of $J_{R_S}$ from $R_S$ to $\max S$ with unit norm, while $\mathbf{\Phi}_S$ eliminates CRT coefficient explosion ($\|F\|_1 = O(1)$). **Sharp Stage-B boundary:** because $\mathbf{\Phi}_S(F; x)$ still pays archimedean degree $(\sum_{p\in S} p)\deg F \sim \frac{X^2}{2\log X}\deg F$ against $\sum_{p\le X} 2\log p \sim 2X$ (the Dobrowolski $\frac{\log X}{X}$ slope), achieving linear slope $\asymp 1$ across growing $S$ requires `B07`'s **untwisted fixed-degree Gram/Wronskian matrix** where prime-local correspondences factor an *already existing* collision determinant rather than raising coordinates to $x^p$. |
| **`T06` Buium & infinite places** | **[derived] [computed] PASS** | Archimedean metric $\|(z_p)\|_\sigma = \max_p |\sigma(z_p)|$ satisfies $\|a z\|_\sigma = |\sigma(a)|\|z\|_\sigma$ identically in degree $1$ across all embeddings $\sigma : K \hookrightarrow \mathbb{C}$; explicitly verifies $\delta_2(-1) = -1$ and $|\delta_3(x)| \asymp |x|^3/3$ as $|x|\to\infty$; and verifies exact global product-formula bounds on $\mathbf{\Phi}_{\{2,3\}}$, $G_8$, $G_9$, and $G_{18}^{(2)}$. |

---

## Reproducibility

[computed] Run the self-contained verification script (zero network access required):

```sh
uv run --offline --with sympy python3 attacks/checks/front1_carbon_check.py
```
