# Wave 20 Reference Packet: R-J (`β_n` / `T_n`), `A_5` Quintic Fields (`136`, `536`, `5567`, `41959`), Certified `41959` Value/Error Ledger, and `T1`/`T9` Frame

Self-contained reference extract from committed and cross-family-audited Wave 20 reports (`main`):
- `attacks/wave-20/astra63_w20_artin_joint_zeros_zeta_vs_l5.md` (`030196b`)
- `attacks/wave-20/astra63_w20_spar2_voronoi_rj_bezout_and_41959_frontier.md` (`6665894`)
- `attacks/wave-20/astra63_w20_spar3_tilted_41959_weil_converse_and_rj_crossing.md` (`62723c5`)
- `attacks/persistent/twin_b_fable52_frontier/FINAL_REPORT.md` (`b1f980e`)
- `attacks/wave-20/astra63_w20_spar4_post_h4_projection_covrad_and_53130_w1.md` (`3a111eb`)
- Cross-family audited (`0` refutations across `154` claims): `attacks/wave-20/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee.md` and `attacks/wave-20/opus55_audit_w20_twina_rw_deg4_rj_voronoi_and_sol.md`.

---

## 1. Definitions of `β_n` and `T_n` (R-J Arithmetic Bézout Jets & Meromorphic Dichotomy)

Translate by $s = 2 + z$. Let $R_n = \lceil \sqrt{n} \rceil$. For a holomorphic germ $v$ at $z = 0$, define $T_n(v)$ to be the $n \times n$ lower-triangular Toeplitz coefficient-convolution matrix of $v(R_n z) \bmod z^n$ (first column $[v_0, v_1 R_n, \dots, v_{n-1} R_n^{n-1}]^T$, where $v(z) = \sum_{k \ge 0} v_k z^k$).

For order-$\le 1$ entire functions $f, g, h$ with $f(0) \ne 0$, set
$$
M = \bigl[T_n(f(R_n z)),\; T_n(g(R_n z))\bigr] \in \mathbb{C}^{n \times 2n}, \qquad b = T_n(h(R_n z))\, e_0 \in \mathbb{C}^n.
$$
Define $\beta_n(f, g; h)$ as the minimum Euclidean norm $\min\{\|x\|_2 : M x = b\}$ of the concatenated coefficient vector $x = (a, b_{\mathrm{coef}}) \in \mathbb{C}^{2n}$ solving $f(R_n z) a(z) + g(R_n z) b_{\mathrm{coef}}(z) \equiv h(R_n z) \pmod{z^n}$. Because $T_n(f)$ is invertible,
$$
\beta_n(f, g; h)^2 = b^*(M M^*)^{-1} b = \frac{\det(M M^* + b b^*)}{\det(M M^*)} - 1.
$$
(For $h = 1$, $\beta_n$ is the reciprocal row distance; earlier Twin A code `energy` returned $\beta_n^2$.)

### Exact Radius Law & Separation Characterization
Let $\rho$ be the distance from $z = 0$ (i.e. $s = 2$) to the nearest defect $w$ with $\operatorname{ord}_w h < \min(\operatorname{ord}_w f, \operatorname{ord}_w g)$ ($\rho = \infty$ if none exists). Then
$$
\lim_{n \to \infty} \frac{\beta_n(f, g; h)^{1/n}}{R_n} = \frac{1}{\rho}.
$$
In particular, finite $\rho$ gives $\log \beta_n = \frac{1}{2} n \log n - n \log \rho + o(n)$; a fixed linear saving $-Cn$ only proves $\rho \ge e^C$. The exact infinite-radius condition is $\liminf (\log \beta_n / n - \log R_n) = -\infty$. The stronger power-saving condition **(R-J)** — $\log \beta_n(f, g; 1) \le (\frac{1}{2} - \epsilon) n \log n$ infinitely often for some $\epsilon > 0$ — holds **if and only if** there exists $p > 0$ and arbitrarily large $r$ such that every $f$-zero and every $g$-zero in $|z| \le r$ are separated across the two sets by at least $e^{-r^p}$.

### Unrenormalized Arithmetic Completions & Meromorphic Dichotomy
Write $\Gamma_{\mathbb{R}}(s) = \pi^{-s/2} \Gamma(s/2)$, $Z = \zeta_{\mathbb{Q}}$, $B = \zeta_F$ (quintic), $U = B/Z = L_4$, $T = L_5$, $P = L_{3_a} L_{3_b} = \operatorname{Ind}_{D_5}^{A_5} \mathrm{sgn}$ (completed sign $+1$, entire Hecke). Set:
$$
f(s) = s(s-1)\Gamma_{\mathbb{R}}(s)\zeta(s) \quad \bigl(f(2) = \pi/3\bigr),
\qquad
H_B(s) = s(s-1)\Lambda_B(s),
\qquad
g(s) = \Lambda_U(s) = \frac{H_B(s)}{f(s)},
$$
$$
g_P(s) = q^s \Gamma_{\mathbb{R}}(s)^{6-o} \Gamma_{\mathbb{R}}(s+1)^o P(s), \qquad q = \sqrt{\mathfrak{f}(P)}
$$
(preserving the literal factor $\pi^{-o/2}$ in $\Gamma_{\mathbb{R}}(s+1)^o$). For meromorphic $g = H_B / f$, left-multiplying by invertible $T_n(f)$ gives exact finite-$n$ identities and distinct asymptotic limits:
$$
\beta_n(f, g; 1) = \beta_n(f^2, H_B; f) \implies \lim \frac{\beta_n(f, g; 1)^{1/n}}{R_n} = \frac{1}{\rho_+}, \qquad \rho_+ = \inf_{\operatorname{ord} H_B > \operatorname{ord} f > 0} |w|,
$$
$$
\beta_n(f, 0; H_B) = \|T_n(g) e_0\|_2 \implies \lim \frac{\|T_n(g) e_0\|_2^{1/n}}{R_n} = \frac{1}{\rho_-}, \qquad \rho_- = \inf_{\operatorname{ord} H_B < \operatorname{ord} f} |w|.
$$
Thus the **two-column** quotient jet detects **excess zeros** (not poles), whereas the **one-column** norm $\|T_n(g) e_0\|_2$ detects **poles** (and for order-$\le 1$ entire $A, H$, holomorphy of $H/A \iff \log \|T_n(H/A) e_0\|_2 = o(n) \iff$ a fixed saving below $\frac{1}{2} n \log n$ infinitely often).

### Certified Log-Norms Across the First Riemann Zero Crossing (`136` and `536`)
Each entry $v$ denotes the certified natural-log interval $[v, v + 10^{-7}]$ (first zero distance $|\rho_1 - 2| = \sqrt{9/4 + \gamma_1^2} \in (14, 15)$, crossing between $n = 196$ and $n = 197$):

| $n$ | $R_n$ | $\log\|T_n(f)^{-1}e_0\|_2$ | $P$, 136 | $U$, 136 | $P$, 536 | $U$, 536 |
|---:|---:|---:|---:|---:|---:|---:|
| 196 | 14 | 5.1780909 | 5.1538319 | 5.1729020 | 5.1403543 | 5.1671744 |
| 197 | 15 | 15.2553047 | 10.4098961 | 12.6879005 | 9.7700701 | 11.5189115 |
| 225 | 15 | 16.7553613 | 11.5289917 | 14.1809959 | 10.6340703 | 12.9378179 |
| 226 | 16 | 31.0324682 | 19.1252106 | 24.6844449 | 17.2014143 | 22.0859608 |
| 256 | 16 | 34.5807724 | 21.8421432 | 28.2100616 | 19.3965552 | 25.4582514 |

Independent point certificates at $\rho_1$ (multiplied by $10^{35}$):
- `136`: $10^{35}|H_B'(\rho_1)| \in [733451057633615, 733451057633616]$, $10^{35}|g_P(\rho_1)| \in [1632583014, 1632583015]$.
- `536`: $10^{35}|H_B'(\rho_1)| \in [3193373013208896, 3193373013208897]$, $10^{35}|g_P(\rho_1)| \in [7188963355, 7188963356]$.
Hence all three defect radii ($\rho_+(P)$, $\rho_+(U)$, $\rho_-(U)$) are $\ge |\rho_2 - 2| > 21$ on `136` and `536`.

Small-$n$ ($n = 2, 4, \dots, 24$) certified $\log \beta_n(f, g_P; 1)$ intervals for all four fields (negative control: $\log\|T_{24}(f(2+5z))^{-1}e_0\|_2 \in [0.13836571, 0.13836572]$):

| $n$ | 136 | 536 | 5567 | 41959 |
|---:|---|---|---|---|
| 2 | $[-7.76183064, -7.76183063]$ | $[-12.81004689, -12.81004688]$ | $[-24.93283266, -24.93283265]$ | $[-32.61142844, -32.61142840]$ |
| 8 | $[-0.71502534, -0.71502533]$ | $[-2.41640984, -2.41640983]$ | $[-12.33865206, -12.33865200]$ | $[-17.87357749, -17.87357527]$ |
| 16 | $[0.03997616, 0.03997617]$ | $[0.01710246, 0.01710247]$ | $[-0.95518383, -0.95516434]$ | $[-4.56101515, -4.55723813]$ |
| 24 | $[0.13822635, 0.13822636]$ | $[0.13758563, 0.13758564]$ | $[0.13313281, 0.13316121]$ | $[0.00428555, 0.13836572]$ |

---

## 2. The Four `A_5` Quintic Fields (`5567`, `536`, `136`, `41959`) & Local Euler Ledgers

Labels are **$\sqrt{|D_F|}$**, the square roots of the quintic field discriminants (not the Artin conductor of $P$ or $T$).

| Label | Key | Defining Polynomial $f(t)$ | $(r_1, r_2)$ | $\operatorname{disc}(f)$ | Index | $q_B = \sqrt{|D_F|}$ | $q_T = \sqrt{\mathfrak{f}(T)}$ | $q_P = \sqrt{\mathfrak{f}(P)}$ | $o_P$ | Pos. zeros of $B$ ($\le 35$) |
|---:|---|---|---:|---|---:|---:|---:|---:|---:|---:|
| **5567** | F | $t^5 - t^4 - 15t^3 + 36t^2 - 21t + 1$ | $(5,0)$ | $5567^2$ | 1 | $5567$ | $5567$ | $5567^2$ | 0 | 117 |
| **536** | W | $t^5 + 2t^3 - 4t^2 + 6t - 4$ | $(1,2)$ | $1072^2$ | 2 | $536$ | $536$ | $536^2$ | 4 | 91 |
| **136** | O | $t^5 - t^4 + 2t^2 - 2t + 2$ | $(1,2)$ | $136^2$ | 1 | $136$ | $2312$ | $136^2$ | 4 | 76 |
| **41959** | R | $t^5 - t^4 - 18t^3 - 15t^2 + 13t + 3$ | $(5,0)$ | $41959^2$ | 1 | $41959$ | $41959^2$ | $41959^2$ | 0 | 138 |

### Ramification, Splitting-Field Discriminants, and Bad Euler Denominators
Write $[d_1, \dots, d_k] = \prod_i (1 - X^{d_i})$ with $X = p^{-s}$.
- **Good-prime denominators** (class order $1, 2A, 3A, 5A/5B$):
  - $B$: $[1,1,1,1,1]$, $[1,2,2]$, $[1,1,3]$, $[5]$.
  - $T = L_5$: $[1,1,1,1,1]$, $[1,2,2]$, $(1-X^3)^2/(1-X)$, $[5]$.
  - $P = L_{3_a} L_{3_b}$: $[1,1,1,1,1,1]$, $(1-X^2)^2(1+X)^2$, $[3,3]$, $[1,5]$.
- **Bad-prime signatures `(residue deg, mult)` and denominators $(B;\; T;\; P)$:**
  - `5567`: $19$: $(1,1),(2,2)$ ($[1,2]$; $[1,2]$; $(1+X)^2$); $293$: $(1,1),(1,2),(1,2)$ ($[1,1,1]$; $[1,1,1]$; $(1-X)^2$). $|D_E| = 5567^{30}$.
  - `536`: $2$: $I_0 = I_1 = V_4$, $D = A_4$ ($[1,1]$; $1+X+X^2$; $1$); $67$: $(1,1),(2,2)$ ($[1,2]$; $[1,2]$; $(1+X)^2$). $|D_E| = 2^{90} 67^{30}$.
  - `136`: $2$: $I_0 = I_1 = V_4$, $D = A_4$ ($[1,1]$; $1+X+X^2$; $1$); $17$: $(1,3),(2,1)$ ($[1,2]$; $[1]$; $(1+X)^2$). $|D_E| = 2^{90} 17^{40}$.
  - `41959`: $p = 41959$: $(1,1),(1,1),(1,3)$, $D = I = C_3$ tame ($[1,1,1]$; $[1]$; $(1-X)^2$). $|D_E| = 41959^{40}$.

### Exact Artin Conductors at $p = 41959$
- $3_a, 3_b$ (deg 3): $p^2 = 1{,}760{,}557{,}681$.
- $4$ (deg 4) and $B$ (deg 5): $p^2 = 1{,}760{,}557{,}681$.
- $5 = T$ (deg 5) and $P = 3_a \oplus 3_b$ (deg 6): **$p^4 = 3{,}099{,}563{,}348{,}128{,}097{,}761$** (root conductor $q = p^2$).
- $J = P \oplus L_4$ (deg 10): $p^6 = 5{,}456{,}960{,}060{,}292{,}999{,}485{,}047{,}452{,}241$.
- $H_a, H_b$ (deg 12): $p^8 = 9{,}607{,}292{,}949{,}059{,}063{,}353{,}929{,}336{,}692{,}373{,}213{,}121$.

---

## 3. Certified `41959` Value & Error Ledger (Through $t \le 35$)

### Five Isolated Riemann Zeros ($\rho_j = 1/2 + i\gamma_j$, brackets $\pm 10^{-83}$)
$\gamma_1 \approx 14.134725141734$, $\gamma_2 \approx 21.022039638771$, $\gamma_3 \approx 25.010857580145$, $\gamma_4 \approx 30.424876125859$, $\gamma_5 \approx 32.935061587739$.

### Certified Complex Centers (Euclidean Error $< 10^{-12}$, independently PARI-checked to $< 4.63 \times 10^{-13}$)

| $j$ | $T_{5567}(\rho_j)$ | $T_{536}(\rho_j)$ | $T_{136}(\rho_j)$ | $B'_{41959}(\rho_j)$ |
|---:|---|---|---|---|
| 1 | $(0.152082864832, -0.025453259674)$ | $(4.607682603547, -0.325590278930)$ | $(0.412512927717, 1.281596146872)$ | $(1.841759420417, 3.898682849168)$ |
| 2 | $(0.155905641246, 0.779398900767)$ | $(-1.230207361716, 3.847145163993)$ | $(3.710073882898, -2.399061756882)$ | $(0.089180703980, 0.353664118312)$ |
| 3 | $(1.631367415789, 3.760952998564)$ | $(0.045986726688, -5.339189623348)$ | $(2.205163863879, -0.990840029313)$ | $(1.296035606061, -1.009258872932)$ |
| 4 | $(2.289882820854, 0.900739713174)$ | $(3.617540452330, 4.536895375844)$ | $(1.701661041265, 0.733303886925)$ | $(1.866825211891, 0.344612195754)$ |
| 5 | $(1.704180633416, -0.015799994554)$ | $(13.583097572415, 1.438043259272)$ | $(4.217727225605, -5.458538800367)$ | $(5.338034331711, 8.528132421649)$ |

- **Exhaustive `41959` quintic-zeta certificate ($N = 16{,}600{,}000$):** Exactly `138` positive-ordinate zeros in $0 < \Re s < 1$, $|\Im s| \le 35$, all simple on the critical line, no real zeros; first bracket $(0.58, 0.59)$, last $(34.86, 34.87)$; five brackets containing $\rho_1 \dots \rho_5$ at left endpoints `1413, 2102, 2501, 3042, 3293` (in hundredths). At all 20 base points across all 4 fields: $|B| < 10^{-15}$, $|B'| > 0.3$. For `5567`, `536`, `136`, all 15 $|T(\rho_j)| > 0.154$, unconditionally excluding both triplet poles via Sol's test ($T \ne 0$ and $B' \ne 0$ at a base zero).
- **Unconditional edge strips (all 4 fields including `41959`, $|\Im s| \le 35$):** $\delta(s) = \min(\Re s, 1 - \Re s) \le 3/1000 \implies T(s) \ne 0$ and $X, Y$ regular; $\delta(s) \le 1/1000 \implies$ all four nontrivial irreps regular and nonzero.
- **`41959` $P$-coefficient mass ledger ($N = 90{,}000{,}000$, SHA-256 `4ae88cb22d8559be13b3f10c7c621dd0351807e1c320167ce09c088b733fae9e`):**
  $$
  B_N = 98{,}650{,}854 \quad \text{meaning} \quad \sum_{m > N} \frac{|a_m(P)|}{m^2} \le \frac{98{,}650{,}854}{N^2} \quad (N = 9 \times 10^7).
  $$
  (Error bounds in $g_P$ Taylor mesh at $n \le 24$: tail $< 10^8$, alias $< 10^4$, mesh $< 10^{-63}$.)
- **`41959` direct critical-line $\rho_1$ absolute-divisor tail cutoffs (`62723c5` continuous optimum with asymmetric real split $a$, optimal tilt $b = (d/2)\arctan(t/r)$, and positive mixtures):**

| Function | Budget $10^{-j}$ | Untilted $X$ (`6665894`) | Tilted Optimum $X$ (`62723c5`) | With $90\text{M}$ $P$-Mass Ledger ($\sigma = 2$) |
|---|---:|---:|---:|---:|
| $T$ ($d=5$) | $1$ ($j=0$) | `107,994,968,282` | **`82,066,022,260`** | — |
| $T$ ($d=5$) | $10^{-2}$ ($j=2$) | `123,990,847,396` | **`97,447,537,812`** | — |
| $T$ ($d=5$) | $10^{-12}$ ($j=12$) | `224,672,700,626` | **`195,150,501,947`** | — |
| $P$ ($d=6$) | $1$ ($j=0$) | `223,310,766,905` | **`156,387,932,106`** | **`108,417,958,794`** |
| $P$ ($d=6$) | $10^{-2}$ ($j=2$) | `257,658,199,112` | **`187,626,542,019`** | **`135,144,160,291`** |
| $P$ ($d=6$) | $10^{-12}$ ($j=12$) | `483,104,532,661` | **`397,006,377,959`** | **`319,830,596,819`** |

- **Pre-moment positive-envelope wall (`62723c5` §B2):** Using $|a_m| \le d_d(m)$ without any Rankin/moment relaxation, the positive rotated theta envelope exceeds $1$ for every cutoff through **`25,000,000,000`** ($T$) and **`40,000,000,000`** ($P$). Neither $T(\rho_1)$ nor $P(\rho_1)$ is yet certified nonzero at `41959`.

### Virtual Doublet Counterfamilies & `Sym^4` Endpoint Theorem (`6665894`, `62723c5`)
- $V_D = \chi_D(\chi_{-3} + \chi_{13} + \chi_{-39} - 1)$ for $D \in \{1, 8\}$ has conductor $N = (39D)^2$, cyclic-genuine local degree-2 Euler factors $(1 - \sigma_p X)^2$, $|a_m| \le d_2(m)$, all primitive twisted meromorphic FEs, simple pole at $s_0 = \rho_1$ ($D=1$) or $1/2 + it_8$ ($t_8 \approx 4.899973997007$, $D=8$), and all three primitive mod-5 twists regular and nonzero.
- Nonzero polar residues under coprime averages: $R_q = \kappa_q R_1$ with $\kappa_q = (2q \sigma_q - q^{s_0} - q^{1-s_0})/(q-1)$ ($|\kappa_q| \ge 2\sqrt{q}/(\sqrt{q}+1) > 1$ on $\Re s = 1/2$); invariance under a single lower-unipotent period $\bigl(\begin{smallmatrix} 1 & 0 \\ -N & 1 \end{smallmatrix}\bigr)$ already contradicts $R_1 \ne 0$.
- **Endpoint separation theorem:** For any cyclically genuine degree-2 virtual character $V$ with $\delta = \det V$, $\langle \operatorname{Sym}^4 V \otimes \delta^{-2}, 1 \rangle \ge 0$, with equality **iff** $V$ is a genuine irreducible doublet with irreducible symmetric square. (For $V_D$, $\operatorname{Sym}^4 V_D = 5 \cdot 1$, giving an order-5 pole at $s = 1$.)

---

## 4. The `T1` / `T9` Cusp Polar-Part & All-Cusps Tiling Frame (`b1f980e`, `3a111eb`)

For squarefree $N$, let $g = D = \dim S_2(\Gamma_0(N))$, $\psi(N) = N \prod_{p \mid N} (1 + 1/p)$, $B = \lfloor \psi(N)/6 \rfloor$, $M = \max(2B, 4D)$, $\mathbb{T}$ the Hecke order, $\Lambda_{\mathrm{full}}(M)$ the lattice of integer relations among $a_1, \dots, a_M$ on $S_2(\Gamma_0(N))$, $m_f$ the modular degree, $D_f(M)$ the $\ell^1$ distance from $(a_n(f))_{n \le M}$ to the real span of the complementary space, and $\|h\|^2 = \int_{X_0(N)} |h(z)|^2 dx\,dy$.

- **`T1` (Cusp Polar Dictionary):** $\sum_{n \le M} u_n a_n(h) = 0$ for all $h \in S_2(\Gamma_0(N))$ **iff** there is a meromorphic function in $L(M \cdot \infty) = H^0(X_0(N), \mathcal{O}(M \cdot \infty))$ with polar part $\sum_{n \le M} u_n q^{-n}$ at $\infty$. Consequences: pivot columns = Weierstrass gaps at $\infty$; non-pivots form a numerical semigroup with least element $\ge \operatorname{gon}(X_0(N))$; $\mathbb{Z}^M / \Lambda_{\mathrm{full}}(M) \cong \mathbb{T}$ for $M \ge B$, identifying $T_n$ with $[q^{-n}] \in H^1(X_0(N), \mathcal{O})$.
- **`T2` / `T3` / `T4` / `T7`:** Hecke/level dilations preserve $\Lambda_{\mathrm{full}}$ (`T2`); polar parts of $\infty$-only eta quotients lie in $\Lambda_{\mathrm{full}}$ (`T3`); $\det \Lambda_{\mathrm{full}}(M)^2 = \det(C C^t)$ with covolume $v^2 = |\operatorname{disc} \mathbb{T}|$ at prime level and corank-one identity $\det \Lambda_{\mathrm{full}} = \det \Lambda_C \cdot d_2 / r_f$ (`T4`); covolume controlled by $h_{\mathrm{Pet}}(N) = -\frac{1}{2} \log \det(4\pi^2 G_{\mathrm{Pet}}(S_2(\mathbb{Z})))$ (`T7`).
- **`T6` / `T8` (Prime-Level Literal-Window Frame):** For $N$ prime and $M = \max(2B, 4D)$,
  $$
  c_0 \|h\|^2 \le \sum_{n \le M} \frac{|a_n(h)|^2}{4\pi n} e^{-2\sqrt{3}\pi n / N} \le 3 \|h\|^2,
  \qquad c_0 = 1 - e^{-4\pi(\sqrt{3}/2 - 1/N)} - 3 e^{-2\pi(\sqrt{3}-1) M / N} \ge 0.298,
  $$
  giving $D_f(M) \ge (4\pi/3)^{1/2} c_0 \|f\|$ at the literal window.
- **`Lemma D` / `T9` (All-Cusps Tiling Identity, Arbitrary Squarefree $N$):** For every squarefree $N$, any $h \in S_2(\Gamma_0(N))$, and $\theta > 0$,
  $$
  \sum_{Q \mid N} \sum_{n \ge 1} \frac{|a_n(h \mid W_Q)|^2}{4\pi n} e^{-4\pi n \theta / Q} = \int_{X_0(N)} m_\theta(z) |h(z)|^2 dx\,dy
  $$
  ($m_\theta$ = level-1 tiling multiplicity). Taking $\theta = \sqrt{3}/2$ and truncating at $n \le \kappa Q$ at each cusp of width $Q$ (polar divisor $\lfloor \kappa \cdot j^*\infty \rfloor$, $\approx \kappa \psi(N)$ functionals, matching length $2B$ at $\kappa = 1/3$) gives an **$N$-uniform frame**:
  $$
  c(\kappa) \|h\|^2 \le \sum_{Q \mid N} \sum_{n \le \kappa Q} \frac{|a_n(h \mid W_Q)|^2}{4\pi n} e^{-2\sqrt{3}\pi n / Q} \le 3 \|h\|^2,
  \qquad c(\kappa) = 1 - 3 e^{-2\pi(\sqrt{3}-1)\kappa}
  $$
  ($c(1/3) \approx 0.352$, collective sine $\ge (c(1/3)/3)^{1/2} \approx 0.343$, free of $\tau(N)$).
- **`D-6` (Composite One-Cusp $L^2$ Degeneration):** For composite squarefree $N$, prime $p \mid N$, and $h = P_1 \mid W_p$ ($P_1$ the first Poincaré series), the one-cusp lower frame constant is $O(p/N)$:
  $$
  \sum_{n \ge 1} \frac{|a_n(h)|^2}{4\pi n} e^{-2\sqrt{3}\pi n / N} \le 3 \bigl(1 - a_1(P_1) e^{-8\pi p / (\sqrt{3} N)}\bigr) \|h\|^2
  $$
  ($\le 0.00586$ at $N = 53{,}130$; $\le 0.0843$ at $N = 2534$).
- **Subsequent `3a111eb` Quantitative Refinement:**
  - At $N = 53{,}130$ ($m_f = 1{,}579{,}253{,}760$), the fixed $\kappa = 1/3$ all-cusps window has `55,280` labels (`39,743` distinct indices) and $\ell^1$ mass `1,064,133`, forcing integral endomorphism isolator height $\ge 1{,}485 > 118$ (vs. one-cusp $M = 55{,}296$: mass `2,991,530`, height $\ge 528$).
  - General squarefree full-prefix theorem (including oldspace): $D_f(M) \gg_\varepsilon N^{-\varepsilon} M^{3/2} \min(1, \sqrt{M}/N^{3/4})$ (sharp threshold $\beta = 1/2$; Window-1 $M_1 = \lceil N^{4/3} \rceil$ exponent $23/12$; at $N = 53{,}130$, $M_1 = 1{,}997{,}346$, $S_f = 622{,}718{,}744$, $16 S_f = 9{,}963{,}499{,}904 \gg m_f$).
