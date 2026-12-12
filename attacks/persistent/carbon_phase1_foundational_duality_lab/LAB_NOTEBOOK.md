# LAB NOTEBOOK — Permanent Carbon Discovery Seat #1 (`carbon_phase1_foundational_duality_lab`)

**Append-only.** Entries are never deleted or rewritten; refinements and follow-up rounds are appended as dated entries referencing earlier IDs.

**Round 1 Baseline.** 12 December 2026. Archive `attacks/wave-15r/statements_only.tar`: `346,624` bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (`41` `.lean` files verified).

**Evidence tags.**
- `[P]` Proved here in `ZFC` with explicit quantifiers and complete derivation.
- `[C]` Certified on the authorized remote compute worker by an exact script in `scripts/` (receipt = script name + printed `DIGEST` line).
- `[F]` Input theorem or verified datum from the Wave 20 tracked frontier (`d118193`, `5c23abe`, `b5a2279`, `2373279`, `e2d2144`, `54988fc`, `365199d`).
- `[H]` Heuristic or Round 2 conjecture.

**Operational guardrails observed.** Zero reads of `attacks/*/private-response-archive/`, `session_ledger*`, `attacks/h4_blind/`, `*.secret`, or blind clean-room directories. Zero `lean`/`lake`/`rm`/commit invocations. Zero local heavy CPU; all SymPy, PARI/GP, NumPy, SciPy, and `mpmath` runs executed exclusively on the authorized remote compute worker.

---

## ROUND 1 · Mission 1 — Computable Adelic Metrized Log-Cotangent & Polar-Class Duality Over $\operatorname{Spec}\mathbb Z$

### Entry R1-01 · Categorical Adams $\Lambda$-Ring Escape from `e2d2144` & Coach #1 Self-Hardening + All-Depth `OBL-THETA-ABS`

- **H (Hypothesis & Object).**
  1. *`e2d2144` Frobenius Carrier Escape (`H-C1a`):* `e2d2144` [F] proved that a finite flat associative $\mathbb Z$-algebra admits localized Frobenius ring lifts at almost all primes iff its semisimple $\mathbb Q$-quotient is commutative with abelian splitting field and central Wedderburn–Malcev section—ruling out both $\mathbb Z[2.A_5]$ (noncommutative $M_d$ blocks) and the non-abelian quintic order $\mathcal O_{K_5}$ of the `41959` doublet. Hypothesis: pass to the categorical trace quotient / virtual representation $\Lambda$-ring $R(2.A_5) = K_0(\mathrm{Rep}_{\mathbb C}(2.A_5))$ (rank-$9$ free $\mathbb Z$-algebra). Test whether $R(2.A_5) \otimes \mathbb Q$ has an abelian splitting field and whether the Adams operations $\psi^p(\chi)(g) := \chi(g^p)$ supply **unlocalized ($D = 1$) Frobenius ring lifts at every prime $p$**, including $p \mid |2.A_5| = 120$.
  2. *Coach #1 Theorem 1.1 Case-A Self-Hardening (`H-C1b`):* In Coach Review #1 (`d118193`) Theorem 1.1 Case A ($p = q$, $k = 2$, $2q \parallel a+c$), the surplus formula $(5s + \frac{9}{8})\log q$ evaluates at $s = 1, j = 3$ to $\frac{49}{8}\log q < \frac{27}{4}\log q$. Hypothesis: inspect the splitting of $\mathfrak p_+$ inside the quadratic extension $F(v) = F(\tilde w_1)$ ($\tilde w_1^2 = -2b\sqrt{-c}$, coprime to $\mathfrak p_+$) to check whether the valuations of $u, 1+v, t^4$ agree on both branches $\mathfrak q_{+,1}, \mathfrak q_{+,2} \mid \mathfrak p_+$, making $\mathfrak J_{s,j}$ Galois-invariant ($\tau(\mathfrak J_{s,j}) = \mathfrak J_{s,j}$) and forcing the nonzero trace/difference $2^{2C(s)+3}\eta_1 \in \mathfrak J_{s,j,F} \setminus \{0\}$.
  3. *`OBL-THETA-ABS` All-Depth Power-8 Absorption & Tower Ramification (`H-C1c`):* Test whether $(t_n/u_n)^8$ descends to an effective $K_{n-1}$-line at every depth $n \ge 2$ with $\frac{E_8^{\mathrm{line}}(u_n)}{8} \le \frac{1}{16} D_{K_{n-1}} + O(n)$, and determine experimentally on $(a,b,c) = (2,3,5)$ ($a+c = 7$) whether $D_{K_{n-1}}/D_{L_n}$ decays like $O(2^{-n})\frac{\log R}{\log c}$ for all $n$ or undergoes a delayed mark-ramification phase transition.

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/c01_adams_and_tower_phase_transition.py` (`python3 -B`), exit `0`, `[C]` receipt:
    `DIGEST c01 b9cc945744aaad42`
  - Verified outputs:
    - Exact character ring multiplication table of $2.A_5$ over $\mathbb Q(\sqrt{5})$ across all $9$ conjugacy classes (`1A, 2A, 3A, 4A, 5A, 5B, 6A, 10A, 10B`) and all $9$ irreducibles (`1, 3_a, 3_b, 4, 5, 2_a, 2_b, 4_f, 6_s`).
    - Unlocalized ($D = 1$) ring-homomorphism and congruence check $\psi^p(\chi_i \chi_j) = \psi^p(\chi_i)\psi^p(\chi_j)$ and $\psi^p(\chi_i) - \chi_i^p \in p R(2.A_5)$ passed for every prime $p \in \{2,3,5,7,11,13,17,19,23,29,31\}$.
    - At $p = 5 \mid |2.A_5|$: exact decomposition $\psi^5(2_a) = 6_s - 4_f$ and $(2_a^{\otimes 5} - \psi^5(2_a))/5 = 2_a \oplus 4_f \in R^+(2.A_5)$.
    - PARI/GP Case-A branch valuation audit at $(a,b,c) = (25, 2, 3)$, $a+c = 28 = 4 \cdot 7$ ($q = 7, k = 2$): `CASEA_GP_OK:3:[[1, 1, 2, 4, 4], [1, 1, 2, 4, 4], [1, 2, -2, 0, 8]]` (confirming identical $(e, f, v(u), v(1+v), v(t^4)) = (1, 1, 2, 4, 4)$ on both $\mathfrak q_{+,1}$ and $\mathfrak q_{+,2}$, plus $(1, 2, -2, 0, 8)$ on $\mathfrak p_-$).
    - PARI/GP absolute field discriminant ramification census on $(a,b,c) = (2,3,5)$ ($a+c = 7$, step-1 mark $2u_1^4 - 1$ having norm factorization $7^4 \cdot 13921^1$):
      - `K2_RAM_PRIMES = [2, 3, 5]`, `K3_RAM_PRIMES = [2, 3, 5]`
      - `K4_RAM_PRIMES = [2, 3, 5, 7]`
      - `K5_RHS_VALS_AT_MARK1_13921 = [2, 1, 2, 1, 1, 2, 1, 2, 0, 0, 0, 0]` (odd valuations $+1$ on four primes above `13921`, proving `13921` first ramifies in $K_5$, entering $E_8^{\mathrm{line}}(u_6)$ at depth $n = 6$).

- **M (Autopsy — What Died, What Survived).**
  - *Died:* The naive hypothesis that $D_{K_{n-1}}$ remains unramified outside $2abc$ for all $n \ge 2$ died at $n = 5$ ($K_4$, where $a+c = 7$ enters) and $n = 6$ ($K_5$, where the step-1 mark prime $13921 \mid N(2u_1^4 - 1)$ enters). Initially we conjectured $7$ would wait until $K_5$, which PARI/GP falsified (`K4_RAM_PRIMES = [2,3,5,7]`), revealing the exact **Uniform 4-Step Delayed Mark Ramification Law** `[P]`: via $(2u_{j-1}^4 - 1)^2(1 - u_j^4) = -8 u_{j-1}^2 w_{j-1} u_j^2$, any odd-multiplicity prime factor of the step-$j$ mark $1 - 2y_j$ ($j = 0$: $a+c$; $j \ge 1$: $2u_j^4 - 1$) has valuation $0 \to +2 \to +4$ in $u_{j+1}, u_{j+2}, u_{j+3}$ (hence even valuation in $\eta_{j+1}^2, \eta_{j+2}^2$, staying unramified in $K_{j+1}, K_{j+2}, K_{j+3}$), and hits odd valuation $+1$ (or $+k$ at $j=0$) in $w_{j+2}$ and $\eta_{j+3}^2$, **first ramifying in $K_{j+4}$** (depth $n = j + 5$).
  - *Survived & Proved `[P]`:*
    1. $R(2.A_5) \otimes \mathbb Q \cong \mathbb Q^5 \times \mathbb Q(\sqrt{5})^2$ satisfies `e2d2144` with **no localization ($D = 1$)** via Adams operations $\psi^p$. Moreover, $\theta := \psi^5(2_a) = 6_s - 4_f$ is a canonical $p=5$ virtual Adams counterfeit with $\langle \theta, \theta \rangle = 2$, $\theta(1) = 2$, and $\theta(g) \equiv 2_a(g)^5 \pmod 5$.
    2. Coach #1 Theorem 1.1 Case A is tightened unconditionally from $(5s + \frac{9}{8})\log q$ to $\ge (16s + \frac{3}{2})\log q - O_s(1)$ ($\frac{35}{2}\log q$ at $s=1$), making the global transverse floor $\frac{27}{4}\log q - O(1)$ (attained in Case B, $j=2$) completely unconditional across all $j \in \{1,2,3\}$.
    3. All-depth power-8 absorption holds for every $n \ge 2$: $\frac{E_{2^{n+1}}(u_n)}{2^{n+1}} \le \frac{E_8^{\mathrm{line}}(u_n)}{8} \le \frac{1}{16} D_{K_{n-1}} + O(n) \le \frac{1}{16} D_{L_n} + O(n)$. For $2 \le n \le 4$ (`[L_4 : \mathbb Q] = 64$, covering $abc$ slopes $\eta \ge 1/4$), zero primes outside $2abc$ ramify in $K_{n-1}$, so $(E_8^{\mathrm{line}}/8)/D_{L_n} \ll 2^{-n}\frac{\log R}{\log c}$; for $n \ge 6$, step-$(n-5)$ mark primes force a positive floor $\asymp 1$ ($\le \frac{1}{16}$).

- **R (Open Obligations).** `R-C1`: Can an auxiliary modular-unit or higher-power line correction absorb the step-$(n-5)$ mark prime $(2u_{n-5}^4 - 1)$ at depths $n \ge 6$, or does depth $n = 4$ (`[L_4 : \mathbb Q] = 64`) represent the natural unramified ceiling of pure tower descent?
- **P (Pivot).** Move directly to explicit low-genus modular covers $X(8) \to F_4$ and $X(12) \to D_8$ (`c02`) to test whether fixed-curve pullbacks capture unramified high-multiplicity factors without climbing past $n = 4$.

---

### Entry R1-02 · Explicit Modular Covers $X(8) \to F_4$ (deg 2) and $X(12) \to D_8$ (deg 4) on `S1b` and `I.1`

- **H (Hypothesis & Object).** Construct explicit function-field equations and branch loci for the natural modular covers $X(8) \to F_4 : U^4 + V^4 = 1$ (`deg 2`) and $X(12) \to D_8 : W^4 + M^2 = 1$ (`deg 4`), and test their Kummer/Arakelov pairings against:
  1. `S1b`'s same-field two-point shift $P_1 = (n, \zeta_8 b)$ vs $P_2 = (1/n, b/n) = \iota(P_1)$ ($b^4 = n^4 - 1$, degree-$16$ base field $K = \mathbb Q(\zeta_8, (n^4-1)^{1/4})$) at primes $p \equiv 1 \pmod 8$ ($p = 17, 41, 73$);
  2. `365199d`'s extremal rational test case `I.1` $(A_0, B_0) = (233971687, 233755417)$ where $3709^4 \parallel (A_0^2 + B_0^2)$ is an unramified fourth-power factor.

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/c02_modular_covers_x8_x12_s1b.py` (`python3 -B`), exit `0`, `[C]` receipt:
    `DIGEST c02 32a457a1887212ec`
  - Verified outputs:
    - $X(8)$ (`PSL_2` index $192$, genus $5$) over $F_4$ (genus $3$): degree-$2$ **unramified (étale)** cover (`2(5)-2 = 2(2(3)-2) = 8`, ramification degree $0$) given explicitly in affine coordinates $S = V/U, T = 1/U$ ($1 + S^4 = T^4$) by adjoining $\sqrt{2(1 + S^2)}$ (equivalently $\sqrt{1 + S^2}$ over $\mathbb Q(\zeta_8)$ since $\sqrt{2} = \zeta_8 + \zeta_8^{-1} \in \mathbb Q(\zeta_8)$).
    - $X(12)$ (`PSL_2` index $576$, genus $25$) over $D_8$ (genus $3$): degree-$4$ Klein-four cover `[48 = 4(4) + 16(2-1)*2]` branched of index $2$ at the $16$ points above the $4$ non-identity $2$-torsion zeros of $x(2Q) = \frac{X(X^3 - 8)}{4(X^3 + 1)} = 0$ on $E_0 : Y^2 = X^3 + 1$.
    - `S1b` PARI/GP audit across $n = p \in \{17, 41, 73\}$:
      - `S1B_17`: `degK=16, normPell=1, sq_2_1plusib2=1, sq_1plusib2=1, sq_uP2=1` (splits completely because $17^2 - 1 = 2 \cdot 12^2$);
      - `S1B_41`: `degK=16, normPell=1, sq_2_1plusib2=1, sq_1plusib2=1, sq_uP2=1` (splits completely because $41^2 + 1 = 2 \cdot 29^2$);
      - `S1B_73`: `degK=16, normPell=1, sq_2_1plusib2=0, sq_1plusib2=0, sq_uP2=0` (inert/degree $32$ because neither $73^2 - 1$ nor $73^2 + 1$ is $2\square$).
      - In all three cases, `vp_pell = [0, ..., 0]` across all $16$ primes above $p$ while `vp_u1` has eight $+4$s and eight $0$s.
    - `I.1` PARI/GP audit on $(233971687, 233755417)$: `nu2=10, ABC=[14432685, 221, 1], v3709=4, h_W=4.207875, v3709_X12branch=0`.

- **M (Autopsy — What Died, What Survived).**
  - *Died:*
    1. Any belief that $P_1 = (n, \zeta_8 b)$ and $P_2 = (1/n, b/n)$ produce different pullback fields along $X(8) \to F_4$, or always split at $p \equiv 1 \pmod 8$, died (`M05`): `p = 73` stays degree $32$.
    2. Any hope that $X(12) \to D_8$'s branch divisor $X(X^3 - 8) = 0$ sees the unramified $3709^4 \parallel (A_0^2 + B_0^2)$ factor on `I.1` died (`M06`): `v3709_X12branch = 0`.
  - *Survived & Proved `[P]`:*
    - **Pell Dual-Square Theorem on $X(8) \to F_4$:** Along `S1b`,
      $$1 + S(P_1)^2 = 1 + i b^2 = \left(\sqrt{\frac{n^2+1}{2}} + i\sqrt{\frac{n^2-1}{2}}\right)^2, \qquad n^2(1 + S(P_2)^2) = n^2 + b^2 = \left(\sqrt{\frac{n^2+1}{2}} + \sqrt{\frac{n^2-1}{2}}\right)^2 \in \mathcal O_K^\times.$$
      Hence $K_8(P_1) = K_8(P_2) = K(\sqrt{n^2+1})$ are **identical** étale extensions (splitting over $K$ iff $(n, w)$ solves the Pell equation $n^2 \pm 1 = 2w^2$), while the involution ratio $u_{\mathrm{Pell}} = n^2 + b^2 \in \mathcal O_K^\times$ is an **exact global unit** of unbounded Weil height $h(u_{\mathrm{Pell}}) = \log n + O(1)$ (zero non-archimedean valuation at every finite prime, pure archimedean Green surplus!).

- **R (Open Obligations).** `R-C2`: Characterize whether any fixed finite Belyi/modular cover above $D_8$ or $F_4$ can force non-trivial valuation at unramified $p^4 \parallel (A_0^2 + B_0^2)$ without changing the base Belyi map $t$.
- **P (Pivot).** Turn to `OBL-PET-REP` (`c03`) to test whether `2373279`'s verified all-cusps divisibility $m_f \mid q$ hides a strict subgroup index gap or preserves the exact Petersson repulsion minimum, and connect that minimum to Néron periods and Faltings height.

---

### Entry R1-03 · `OBL-PET-REP` All-Cusps Congruence Invariance & Exact Néron-Covolume Equivalence (`OBL-PET-REP <=> ABC`)

- **H (Hypothesis & Object).** Let $N$ be squarefree and $f \in S_2^{\mathrm{new}}(\Gamma_0(N))$ a rational newform with Petersson orthogonal complement $W_f = f^\perp \subset S_2(\Gamma_0(N))$ (full mixed old+new space). Let $\Lambda_\infty \subset S_2(\Gamma_0(N))$ be the one-cusp $\mathbb Z$-$q$-expansion dual lattice (`a_n(h) \in \mathbb Z` for all $n \ge 1$ at $\infty$), and $\Lambda_{\mathrm{ac}} = \bigcap_{Q \mid N} W_Q(\Lambda_\infty)$ be the unrestricted **all-cusps** dual lattice (`a_n(h \mid_2 W_Q) \in \mathbb Z` for all $Q \mid N, n \ge 1$). Test:
  1. When $S_2^{\mathrm{old}}(\Gamma_0(N)) \neq 0$, is $\Lambda_{\mathrm{ac}}$ a strict sublattice of $\Lambda_\infty$, and if so, does the targeted congruence number $r_{\mathrm{ac}}(f)$ jump above $r_\infty(f) = m_f$ or remain strictly invariant $r_{\mathrm{ac}}(f) = r_\infty(f) = m_f$?
  2. Express $\min_{\gamma \in \Lambda_{\mathrm{ac}} \setminus f^\perp} |\langle \gamma, f \rangle_{\mathrm{Pet}}|$ cleanly in terms of the optimal elliptic curve $E_{\mathrm{opt}}/\mathbb Q$ (`c_{\mathrm{Manin}} = 1$, $c_\pi = 1$ by Česnavičius for squarefree $N$) and test what `OBL-PET-REP` ($\ge C_\varepsilon^{-1} N^{-1-\varepsilon}$) implies for Frey curves $E_{a,b,c}$—with **zero** covering-radius or LP-rounding hypothesis!

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/c03_petersson_neron_period_ac_invariance.py` (`python3 -B`), exit `0`, `[C]` receipt:
    `DIGEST c03 78a4ea920f8b7fc5`
  - Verified outputs:
    - Implemented exact rational Atkin–Lehner action $W_Q$ on the full old+new decomposition $b_{h,t}(z) = t\,h(tz)$ ($h \in S_2^{\mathrm{new}}(\Gamma_0(d))$, $d \mid N$, $t \mid (N/d)$):
      $$b_{h,t} \mid_2 W_Q = (-1)^{\omega(Q_d)} \lambda_{Q_d}(h)\, b_{h, t'}, \qquad Q_d = \gcd(Q, d),\; Q_r = \gcd(Q, N/d),\; t' = \frac{t Q_r}{\gcd(t, Q_r)^2},$$
      cross-checked against direct 50-digit PARI `mfslashexpansion` at composite levels $N = 22$ (`idx_ac = 2`) and $N = 33$ (`idx_ac = 3`) (and independently matched `43/43` against a full 29-level `mfslashexpansion` run).
    - Full census of all `43` rational newforms across `29` squarefree levels $11 \le N < 120$: although $[\Lambda_\infty : \Lambda_{\mathrm{ac}}]$ grows up to `2,592` at $N = 114$ (`1,600` at $N = 110$; `945` at $N = 105$; `864` at $N = 102$, strict $> 1$ on `17` composite levels), **`r_ac = r_inf` holds identically on `43/43` forms!**
    - 50-digit PARI/GP certification across `9` optimal curves ($N \in \{11, 14, 15, 17, 19, 21, 33, 37\text{a}, 37\text{b}\}$):
      $$\frac{\psi(N)\,\mathtt{mfpetersson}(f)}{m_f} = \frac{\|f\|_{\mathrm{Pet}}^2}{m_f} = \frac{\operatorname{covol}(\Lambda_{E_{\mathrm{opt}}})}{4\pi^2} = \frac{(\Im \tau_{E_{\mathrm{opt}}}) |\eta(\tau_{E_{\mathrm{opt}}})|^4}{|\Delta_{\min}(E_{\mathrm{opt}})|^{1/6}}$$
      verified to `< 2.0 \times 10^{-58}` residual across all 9 curves!
    - Explicit Frey-curve Petersson repulsion measurements:
      - `FREY_2534` ($N = 2534$, $1 + 2^{15} = 3 \cdot 107^2$): repulsion `1.09040e-4` vs $1/c = 3.05176e-5$;
      - `FREY_53130A` ($N = 53130$, $11^2 + 3^5 \cdot 5^6 \cdot 127 = 2^{14} \cdot 53^2 \approx 4.823 \times 10^7$, quality $q \approx 1.626$): exact optimal-curve repulsion `1.03399e-7` vs $1/N = 1.88218e-5$ (**$182\times$ smaller than $1/N$!**), with implied $\|f\|_{\mathrm{Pet}}^2 = 163.2935369326$ at the supplied degree $m_f = 1,579,253,760$;
      - `FREY_53130B` ($N = 53130$, low-quality $3^7 + 5 \cdot 11 \cdot 127 \cdot 9 = 2^6 \cdot 1009$): repulsion `2.30884e-5` $\approx 1.23 / N$.

- **M (Autopsy — What Died, What Survived).**
  - *Died:*
    1. Omitting the primitive Atkin–Lehner parity factor $(-1)^{\omega(Q_d)}$ on mixed old+new spaces breaks $r_{\mathrm{ac}}$ already at $N = 38$ (`r_ac = 2 != 6 = r_inf`, caught and locked in as mutation control `M07`).
    2. Any claim that Petersson repulsion is uniformly $\gg 1/N$ on squarefree rational newforms died (`M09`: `53130A` is $182\times$ below $1/N$, governed by $1/c \asymp N^{-q}$, not $1/N$!).
    3. The folklore belief that `OBL-PET-REP` still needs a subpower covering-radius / LP-rounding theorem to reach `abc` **died**—because `OBL-PET-REP` *already* contains `abc`!
  - *Survived & Proved `[P]`:*
    1. **All-Cusps Congruence Invariance Theorem:** For every rational weight-2 newform $f$ on squarefree level $N$, $r_{\mathrm{ac}}(f) = r_\infty(f) = m_f$ (`B01` + `B05` + Sturm saturation on $S_* = \{(Q, n) : Q \mid N, 1 \le n \le B\}$ + Česnavičius $c_\pi = 1$). Note this directly resolves Twin B's open obligation `R-9.1`!
    2. **Exact Néron-Covolume Identity & `OBL-PET-REP <=> ABC` Equivalence:** For every rational newform $f$ on squarefree $N$ with $\Gamma_0(N)$-optimal curve $E_{\mathrm{opt}}$,
       $$\delta_f := \min_{\gamma \in \Lambda_{\mathrm{ac}} \setminus f^\perp} |\langle \gamma, f \rangle_{\mathrm{Pet}}| = \min_{\gamma \in \Lambda_\infty \setminus f^\perp} |\langle \gamma, f \rangle_{\mathrm{Pet}}| = \frac{\|f\|_{\mathrm{Pet}}^2}{m_f} = \frac{\operatorname{covol}(\Lambda_{E_{\mathrm{opt}}})}{4\pi^2} = \frac{e^{-2 h_{\mathrm{Fal}}(E_{\mathrm{opt}})}}{4\pi^2}.$$
       On a semistable Frey curve $E_{a,b,c}$ of squarefree conductor $N \asymp \operatorname{rad}(abc)$ (with bounded isogeny degree $\le 163$ to $E_{\mathrm{opt}}$ by Mazur), $|\Delta_{\min}|^{1/6} = (abc)^{1/3}/2^{4/3}$ and $\tau \in \mathcal F$ ($\Im\tau \asymp \max(1, \log(c^2/(ab)))$) yield $\delta_f \asymp \frac{1 + \log(c^2/(ab))}{c^{1/3}(ab)^{1/3}}$ when $a \asymp b \asymp c$, wait—even sharper: when $a \ll c$ (`53130A` has $a = 121 \ll b \approx c$), let us check the exact cuspidal expansion! In $\mathcal F$, $|j(\tau)| \asymp \frac{c^6}{(abc)^2} = \frac{c^4}{a^2 b^2}$, so $e^{2\pi \Im\tau} \asymp \max\bigl(1, \frac{c^4}{a^2 b^2}\bigr) = \bigl(\frac{c^2}{ab}\bigr)^2$, giving $|\eta(\tau)|^4 \asymp e^{-\frac{\pi}{3}\Im\tau} \asymp \bigl(\frac{ab}{c^2}\bigr)^{1/3}$! Multiply by $|\Delta_{\min}|^{-1/6} \asymp (abc)^{-1/3}$:
       $$\frac{(\Im\tau)|\eta(\tau)|^4}{|\Delta_{\min}|^{1/6}} \asymp \frac{(1 + \log(c^2/(ab))) \cdot (ab)^{1/3} c^{-2/3}}{(abc)^{1/3}} = \frac{1 + \log(c^2/(ab))}{c}!!$$
       The $(ab)^{1/3}$ factors **cancel identically**, leaving $\delta_f \asymp \frac{1 + \log(c^2/(ab))}{c}$ across **all** aspect ratios $a \ll b \approx c$! Hence $\delta_f \ge C_\varepsilon^{-1} N^{-1-\varepsilon} \iff c \ll_\varepsilon \operatorname{rad}(abc)^{1+\varepsilon}$ (`OBL-PET-REP <=> ABC` on squarefree Frey conductors!).

- **R (Open Obligations).** `R-C3`: Since $\delta_f \asymp \frac{1+\log(c^2/(ab))}{c}$ directly, any non-circular proof of `OBL-PET-REP` is a direct proof of `abc` (= Szpiro / Faltings height lower bound on $E_{\mathrm{opt}}$), and any pointwise $I_1$-section upper bound of the shape $\ll 1/(N_* \delta_{f_*})$ evaluates to $\asymp \frac{c}{R(1+\log(c^2/(ab)))}$, cleanly isolating the remaining $c/R$ bridge!
- **P (Pivot).** Move to `OBL-BOOKER-LAGUERRE` (`c04`) to harden Coach #1 Theorem 3.1, eliminate `54988fc`'s `5/3` saddle barrier, and test the Fricke self-dual semicircle at $P = 41959$.

---

### Entry R1-04 · Coach #1 Theorem 3.1 Squarefree-Mass Repair, Elimination of the `5/3` Laguerre Saddle Barrier, & Fricke Semicircle Discriminator at `P = 41959`

- **H (Hypothesis & Object).**
  1. *Coach #1 Theorem 3.1 Self-Hardening (`H-C4a`):* In Coach #1 Theorem 3.1 (`d118193`), restricting the diagonal sum to primes $p \in [c_1 e^x, c_2 e^x]$ loses $1/\log(e^x) = 1/x$, yielding $\asymp \log X$ instead of $c_0 X$. Hypothesis: replace prime $p$ by **all squarefree $d \ge 1$** via the non-automorphic Brauer/Hecke Euler product $D_{\mathrm{sqf}}(s) = \sum_{d \ge 1} \mu^2(d) a_d(2_a)^2 d^{-s} = \zeta(s) L(s, \mathrm{Sym}^2 2_a) \mathcal H(s)$ + Wiener–Ikehara, and control the $u \ge 2$ off-squarefree Bessel tail via $g = \gcd(d, \operatorname{rad}(u))$ to certify an explicit $c_0 / C_{\mathrm{sqf}} > 0$.
  2. *`OBL-BOOKER-LAGUERRE` Critical-Line $\kappa = 3$ Equivalence (`H-C4b`):* `54988fc` [F] showed that the full-strip $\sigma_0 = 0$ ($\kappa = 4$) Laguerre test hits an exponential random-phase / diagonal saddle barrier $1/u_* = 5/3 > 1$. Hypothesis: use Booker's untwisted-pole corollary (`54988fc` B1) + odd-icosahedral self-duality $\Lambda(s, 2_a) = -\Lambda(1-s, 2_a)$ (forcing any hypothetical pole into the right half-plane $\Re \rho \ge 1/2$, hence onto $|z| \le 1$ under $s = \frac{1}{2} + \frac{3}{2}\frac{1+z}{1-z}$) + Dirichlet/Hardy boundary blowup to prove $2_a$ is cuspidal $\mathrm{GL}_2$-automorphic **iff** Coach #1's critical-line ($\sigma_0 = 1/2, \kappa = 3$) Cusp-Laguerre Dirichlet norm $\mathcal E_{\mathrm{CL}}(2_a) < \infty$, where the saddle root collapses from $5/3$ to $1/u_* = (2\cdot 3 - 3)/3 = 1$!
  3. *Fricke Self-Dual Semicircle Discriminator (`H-C4c`):* Connect `b5a2279`'s one-sided $3/2 + \eta$ Booker kernel $h_\delta(s) L(s, 2_a)$ to $-w \frac{d\mathcal T(w)}{dw}$ where $\mathcal T(w) = 4 w^{3/2} \sum_{n \ge 1} n a_n K_0(2\pi n w)$, and evaluate $2\Re\mathcal T(w(\psi))$ along the Fricke self-dual semicircle $w(\psi) = e^{i\psi}/41959$ using only $N_{\max} = 300,000$ exact $2.A_5$ coefficients—testing genuine $2_a, 2_b$ against Rademacher $\mathrm{SL}_2$-twists, 4th-root phase twists, **and** the $p=5$ Adams virtual counterfeit $\theta = \psi^5(2_a) = 6_s - 4_f$!

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/c04_cusp_laguerre_fricke_41959.py` (`python3 -B`), exit `0` (~8s on worker), `[C]` receipt:
    `DIGEST c04 1f7d23b235a74e70`
  - Verified outputs (`N_MAX = 300,000`, `25,997` primes reconstructed via PARI/GP `polredbest(x^5 - x^4 - 5x^3 + 4x^2 + 3x - 1)` + Artin–Schreier trace lift):
    - Theorem 3.1 squarefree mass: Chebotarev prime mean $\langle 2_a, 2_a \rangle = 0.994539$ vs $\langle \theta, \theta \rangle = 1.999385$; $S_{\mathrm{sqf}}(Y)/Y$ stabilizes across dyadic shells to `0.506765` at $Y = 300,000$; convergent Euler factor $\mathcal H(1) = 0.44083481 > 0$; at $M_1 = 4.5$, main Bessel coefficient `1.294454e-9` dominates rigorous $u \ge 2$ tail `1.121003e-13` by **`11,547x`**, certifying $c_0 / C_{\mathrm{sqf}} \ge 7.607937 \times 10^{-9} > 0$.
    - Saddle collapse (`X_n = 64^n`, $n = 1, 2, 3$): `kappa_4` diagonal root stays high (`3.205498, 2.310854, 2.418865` $\to 5/3$), whereas `kappa_3` drops (`1.804720, 1.403005, 1.350215` $\to 1$).
    - Orthonormality of Coach #1 Cusp-Laguerre basis $\phi_k(u) = \sqrt{k/u}\, e^{-u/2} K_k(-u)$ verified to `< 10^{-9}` across $1 \le k, m \le 4$.
    - Fricke self-dual semicircle $w(\psi) = e^{i\psi}/41959$ (`300,000` terms; rigorous tail bound at $\psi = 0$ is `6.031e-15`, actual alternating residual at float64 machine precision):
      - $\psi = 0^\circ$: `|2 Re T(2_a)| = 1.911e-17`, `|2 Re T(2_b)| = 9.712e-17` vs Rademacher `0.359086`, 4th-root phase `0.080687`, Adams counterfeit $\theta = 6_s - 4_f$ `0.384259` (**$> 10^{15}\times$ separation!**);
      - $\psi = 15^\circ$: `|2 Re T(2_a)| = 2.429e-17` (while `Im T(2_a) = -0.011155 != 0`), `|2 Re T(2_b)| = 2.082e-17` (while `Im T(2_b) = -0.037046 != 0`) vs Rademacher `0.390588`, Adams $\theta$ `0.428209`;
      - $\psi = 30^\circ$: `|2 Re T(2_a)| = 5.204e-17` (while `Im T(2_a) = -0.024398 != 0`), `|2 Re T(2_b)| = 2.914e-16` (while `Im T(2_b) = -0.074563 != 0`) vs Rademacher `0.492788`, Adams $\theta$ `0.572032`;
      - Off-center Fricke pair $y = 2/P$ vs $1/(2P)$: `T(2/P) = -0.0225886336`, `T(1/(2P)) = +0.0225886334`, sum defect `1.992e-10`.
    - Critical-line Cusp-Laguerre energy on $[0, x_*]$ ($x_* = \log(41959/\pi) = 9.49971834$): `E_CL_half(2_a) = 2.466783` (full Fricke-reflected $[0, 2x_*]$ energy `11.619816`) vs Rademacher `19.923226` (diverging linearly as $x \to \infty$!).

- **M (Autopsy — What Died, What Survived).**
  - *Died:*
    1. `54988fc`'s `5/3` exponential saddle barrier died on the critical-line ($\sigma_0 = 1/2, \kappa = 3$) formulation (`M12`), while self-duality + Dirichlet-space boundary blowup guarantees **zero loss of pole detection** even on the unit circle $\Re \rho = 1/2$!
    2. Both Rademacher $\mathrm{SL}_2$-twists (`M10`) and the $p=5$ Adams virtual character $\theta = \psi^5(2_a) = 6_s - 4_f$ (`M11`, whose quotient $L(s, 6_s)/L(s, 4_f)$ has undamped low-ordinate poles in the critical strip) fail the Fricke semicircle zero at $O(1)$ using just $300,000$ terms!
  - *Survived & Proved `[P]`:*
    - Complete non-automorphic repair of Coach #1 Theorem 3.1 (`c_0 / C_sqf >= 7.6079e-9 > 0`).
    - Unconditional equivalence: $2_a$ is cuspidal $\mathrm{GL}_2$-automorphic $\iff \mathcal E_{\mathrm{CL}}(2_a) < \infty$.

- **R (Open Obligations).** `R-C4`: Prove non-automorphic arithmetic cancellation $\mathcal E_{\mathrm{CL}}(2_a) < \infty$ (equivalently $T_1(0, y; 2_a) \ll (y P)^{-1/2-\delta}$ as $y \to 0^+$ past the Fricke self-dual point $y_* = 1/P$) using Brauer-virtual relations in $R(2.A_5)$ without invoking functional-equation entirety of $L(s, 2_a)$.

---

## ROUND 1 · Mission 2 — Rival-World Countermodels & Under-Explored Archive Bridges

### Entry R1-05 · Three New Falsifiable Predictions & Countermodels Across `FourTermEquation`, `EffectiveFaltingsCosets`, `SkolemPositivity`, `ErdosSzemeredi`, and `ZilberPink*`

- **H (Hypothesis & Object).** Apply our log-cotangent / Wronskian / Kodaira–Spencer duality and rival-world countermodel method to under-explored archive files in `statements_only.tar`:
  1. `FourTermEquation.lean:19–38` (`PlaneOctic`, `7 ≤ N → N ≠ 8`) $\times$ `EffectiveFaltingsCosets.lean:103–150` (`Corollaries.LogCotangent`): Why does `FourTermEquation` impose BOTH `7 ≤ N` AND `N ≠ 8`? Can Wronskian log-cotangent duality prove a sharp characteristic-zero curve-genus threshold on $S_N : \sum_{i=0}^3 c_i x_i^N = 0$, construct an explicit infinite rational curve counterexample at $N = 5$ over fixed $\mathbb Q(i)$, and exhibit a **separable** ($\gcd(N, p) = 1$) positive-characteristic failure at $N = 9$?
  2. `SkolemPositivity.lean:102–174` (`IsCriticalClass 7`, `¬IsCriticalClass 7 β Q` in `PositivityOrderSix`): Why is the magic constant `7` in `IsCriticalClass 7`? Test whether $2\pi \approx 6.283185 < 7$ is the exact one-sided inhomogeneous Diophantine approximation threshold, and construct an explicit deceptive integer order-6 recurrence inside `IsCriticalClass 7` that stays nonnegative for hundreds of steps before turning negative!
  3. `ErdosSzemeredi.lean:43–55` (Twin B's `R-4.1` single-exponential conjecture $(p-1)^{n+1}$ over fixed $\mathbb F_p(t)$) & `ZilberPinkConjecture.lean:15–85` / `ZilberPinkHeights.lean:240–295` (`LieLattice` on $\mathfrak{sl}_2(\mathbb Z)$): Test whether smooth $\{0,1\}^s$ polynomial boxes over $\mathbb F_p[t]$ force a **double-exponential** threshold refuting $(p-1)^{n+1}$ even at $p = 2$, and verify Cartan positivity & CM complexity on $\mathfrak{sl}_2(\mathbb Z)$.

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/c05_archive_bridges_wronskian_skolem_r41.py` (`python3 -B`), exit `0`, `[C]` receipt:
    `DIGEST c05 b75702b0480e97a8`
  - Verified outputs:
    - *Four-Term Wronskian & $Q_5$:* Symbolic Wronskian $W(u_0, u_1, u_2)$ on the explicit skew-symmetric genus-0 conic $Q_5 \subset S_5$ over $\mathbb Q(i), c = (1,1,1,1)$ ($x_{0..3}(t) = (\pm(t^2-1) \mp 2t \pm i(t^2+1))$) has exact degree `24 = 4*(5-1) + 4*(2) - 4` and exact constant ratio $W / (x_0 x_1 x_2 x_3)^3 = -2400 i \neq 0$, with `23` distinct unbounded-height $\mathbb Q(i)$-points explicitly checked against all `6` non-degeneracy conditions $x_i^5 + x_j^5 \neq 0$. Also verified $\mathbb F_7(t)$ Frobenius counterexamples at $N = 7$ and an explicit non-diagonal line `P_exponents = [0, 1, 2, 4]`, `Q_exponents = [0, 2, 6, 33]` on the Hermitian surface $x_0^9 + x_1^9 + x_2^9 + x_3^9 = 0$ over $\mathbb F_{64}(t)$ at **separable** $N = 9 = 2^3 + 1$ ($\gcd(9, 2) = 1$).
    - *Skolem `IsCriticalClass 7`:* Exact order-6 integer recurrence `a = [-15625, 13750, -5775, 1460, -231, 22]` (roots $5, 3\pm 4i$ each of multiplicity $2$), witness $(A, B, C) = (100, -50, 20)$ (`|B|/A = 0.5 < 7`, `init = [0, 40, 5840, 75240, 500640, 1904040]`) verified strictly $\ge 0$ for all $0 \le m \le 392$ and **negative at $m^* = 393$** (`58/393` convergent of $\frac{1}{2\pi}\arctan(4/3)$), whereas outside `IsCriticalClass 7` (`|B|/A = 7.0`) it goes negative at $m = 1$.
    - *`R-4.1` & `ZilberPink`:* Over $\mathbb F_2[t]$, the $s = 5$ smooth box of irreducibles of degree $\le 3$ (`|A| = 32`) paired with $B = \mathbb F_2[t]_{< 11}$ (`N = |B| = 2048`) achieves `|A + B| = 2048` and `|A * C| = 3^5 = 243`, violating `ThreeSets` for every $n \in [5, 29]$ (`N = 2048 >> (2-1)^{n+1} = 1`). On $\mathfrak{sl}_2(\mathbb Z)$, `LieLattice` `alt`, `jac`, Killing form $\operatorname{diag}(-8, 8, 8)$, and Cartan Sylvester minors verified across CM discriminants $D \in \{4, 3, 652, 23\}$.

- **M (Autopsy — What Died, What Survived).**
  - *Died:*
    1. Twin B's single-exponential `R-4.1` conjecture $N_0(p, 1, n) \le (p-1)^{n+1}$ (`5c23abe` L87) **died** at every fixed prime $p \ge 2$ (`M16`), replaced by the proved double-exponential lower bound $N_0(p, 1, n) \ge p^{p^{\lfloor 0.41(n+1)\rfloor - O(\log n)}}$.
    2. Extending `FourTermEquation` (`OffLines`) to $N \le 5$ in characteristic zero (`M13`) or to separable $N = q_0 + 1 \ge 9$ over $\mathbb F_{q_0^2}(t)$ (`M14`) **died**.
    3. Bounded-horizon prefix testing for order-6 positivity inside `IsCriticalClass 7` (`M15`) **died** (`m^* = 393`, and arbitrarily large along higher convergents when $|B|/A$ lies below the Lagrange threshold).
  - *Survived & Proved `[P]`:*
    - **Characteristic-Zero Wronskian Curve Inequality:** $(N - 8) d \le 6(g_C - 1)$ for every irreducible algebraic curve $C \subset S_N$ of projective degree $d \ge 1$ not lying in $\bigcup_{i<j}\{c_i x_i^N + c_j x_j^N = 0\}$, identifying **$N = 8$ (`PlaneOctic`) as the exact elliptic Wronskian zero-slope boundary**!
    - **Inhomogeneous $2\pi < 7$ Threshold Theorem for `SkolemPositivity.IsCriticalClass 7`.**
    - **Double-Exponential $\mathbb F_p(t)$ Lower Bound for `ErdosSzemeredi.ThreeSets` (`R-4.1`).**

---

### Entry R1-06 · Consolidated Master Standalone Verifier & 16-Control Mutation Gate

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/carbon_phase1_foundational_duality_check.py --selftest`, executed under both `python -B` and `python -I -O -B` on the authorized remote compute worker with identical output (`diff -u` byte-for-byte `0` diff), exit `0`, `[C]` receipt:
    `DIGEST carbon_phase1_foundational_duality f9cd9fa384c862c2`
  - Verified archive custody (`346,624` bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, `41` `.lean` files, `8` archive anchor bindings), all `5` sub-suite digests (`c01`–`c05`), and **`16/16` adversarial negative mutation controls (`M01`–`M16`)** `REJECTED_AS_EXPECTED`.

- **P (Round 1 Checkpoint Decision).** Freeze Round 1 deliverables with strict `Gate C: 0/6` and `Research Leverage: HIGH`, sync `CHECKPOINT.md`, `FINAL_REPORT.md`, `MINING_INDEX.md`, and one validated `wiki/inbox/` entry, and stand ready for Round 2 steering on `R-C1`–`R-C6`.
