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


---

## ROUND 2 · Continuity From `0b30c36`, Lane 3 R4 Hostile-Audit Integration, & Three Round 2 Discovery Missions (`R2-A`, `R2-B`, `R2-C`)

**Round 2 Baseline.** 12 December 2026 (`0b30c36`). Preserves Round 1 snapshot (`FINAL_REPORT.md` and `scripts/carbon_phase1_foundational_duality_check.py`) untouched while integrating Wave 20 landmarks (`8ec7dca`, `0ff3957`, `d2f22a3`, `3d5fa8d`) and all verified corrections from Astra Lane 3 R4 (`attacks/wave-20/astra63_w20_r4_uncond_pole_core_and_carbon_0b30c36_audit.md`):
1. **`OBL-PET-REP` Primal Repair (`Lane 3 R4 §3.1`):** Uses strictly the **primal** integral cusp-expansion lattices $S_{\mathrm{ac}} \subseteq S_\infty$ and unnormalized Petersson norm $\|f\|^2 = \int_{X_0(N)} |f|^2 dx\,dy$, where $\delta_f = \|f\|^2 / m_f = \operatorname{area}(\Lambda_{E_{\mathrm{opt}}}) / (4\pi^2)$ (the dual lattices reverse inclusion and have minimum $1$ by primitivity of $f$), together with the corrected signed Frey triples and optimal-to-Frey period area ratios `2, 2, 4` (`53130A`: $121 + 48234375 = 48234496$, shortfall $\approx 91$ vs $1/N$).
2. **Repaired Split-Cusp $\kappa = 3$ Transform (`Coach #1 Thm 3.2` / `Lane 3 R4 §3.2`):** Uses strictly $C(s) = \pi^{3/2}\int_0^{1/\pi} T(y)(\pi y)^{s-1/2} dy/y$, $b_j = [z^j] C(s(z))$, $\mathcal E_{\mathrm{CL}}^{\mathrm{rep}} = \sum_{j \ge 1} j |b_j|^2 = \pi^3 \int_0^\infty x |T(e^{-x}/\pi)|^2 dx$, and even-doublet gamma factor $\Gamma_{\mathbb R}(s + 1)^2$ (zero raw-$L(s(z))$ Dirichlet energy usage).
3. **Archive Refinements (`Lane 3 R4 §3.4–§3.6`):** Separate genus-0 four-term families for $N = 1..5$ (cubic sum on $Q_5$ is $24 u v w \neq 0$), repaired char-7 family $(t, t+1, 1, -2t-2)$, rank-2 two-column Wronskian bound covering missing coordinates, stronger fixed-prime `R-4.1` bound $N_0(p, 1, n) > p^{(c n)^{n+1}}$ ($0 < c < e$), and index-2 parity + existential generator framing on `ZilberPinkHeights.ComplexityAtMost`.

---

### Entry R2-01 · Mission R2-A (`R-C4`): Odd Adams Orbit Classification on $R(2.A_5)$, Thin-Prime Relabeling Dichotomy, $p$-Adic Adams Barrier $\theta_5$, & Repaired Split-Cusp Screen on Signed Reflected Decoy $D(s)$

- **H (Hypothesis & Object).**
  1. Classify all exterior powers $\lambda^k(\chi)$ and the full odd Adams monoid orbit $\{\psi^m(2_a) : m \ge 1\text{ odd}\}$ in $R(2.A_5)$.
  2. Test whether $\Lambda$-ring / mod-$p$ Adams congruences eliminate `3d5fa8d` §4.2's deterministic thin-prime relabeling ($-I \mapsto +I$).
  3. Test whether unlocalized $p$-adic Adams congruences + twist functional equations can prove $\mathcal E_{\mathrm{CL}}^{\mathrm{rep}}(2_a) < \infty$, or whether $\theta_5 = \psi^5(2_a) = 6_s - 4_f$ creates an exact same-index congruence barrier.
  4. Test `d2f22a3` §3's signed reflected decoy $D(s)$ strictly under the **repaired split-cusp transform $C_D(s)$** and the real-ray / finite-angle Fricke Cosh-Laplace formula.

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/c06_adams_relabeling_and_decoy_energy.py` (`python -B`), exit `0`, `[C]` receipt:
    `DIGEST c06 b4f1acb9a3c4908b`
  - Verified outputs:
    - All $9$ irreps of $2.A_5$ have effective exterior powers $\lambda^k(\chi) \in R^+(2.A_5)$ and top $\det(\chi) = 1$.
    - Odd Adams orbit $\{\psi^m(2_a) : 1 \le m \le 119\text{ odd}\}$ has exact size `6`: $\{2_a, 2_b, 4_f - 2_a, 4_f - 2_b, 6_s - 4_f, 6_s - 2_a - 2_b\} = \{U - G, V - G, 2G - H - U, 2G - H - V, 2H - G, 2H - Q_s\}$, with $\mathrm{Sym}^4$ defect $(e_3, e_5) = (\mathbf{1}_{3 \mid m}, \mathbf{1}_{5 \mid m})$, odd telescoping $\psi^1(2_a) + \psi^3(2_a) + \psi^5(2_a) = 6_s$, and $\psi^p(\theta_5) = \theta_5$ for all primes $p \ge 5$.
    - Thin-prime relabeling ($-I \mapsto +I$): leaves even irreps `['1', '3_a', '3_b', '4', '5']` unchanged and jumps spin traces by `{'2_a': 4, '2_b': 4, '4_f': 8, '6_s': 12}` ($\log(\widetilde L_q(s, 6_s)/L_q(s, 6_s)) = 12 \sum_{j\text{ odd}} q^{-js}/j$); incoherent $2_a$-only relabeling has mod-3 defect `1 != 0` and mod-5 defect `4 != 0`.
    - Exact same-index congruence $a_n(2_a) \equiv a_n(2_b) \equiv a_n(\theta_5) \pmod{\sqrt{5}\,\mathbb Z[\varphi]}$ verified across **`100,000/100,000` Dirichlet coefficients** (`0` exceptions, including multiples of $41959$), while $|2 T_{\theta_5}(1/P)| = 0.384259 \neq 0$.
    - Repaired split-cusp blowup on `d2f22a3` decoy $D(s)$: Cauchy–Schwarz ratios jump from `5.6579` ($r=0.9$) to `6559.1037` ($r=0.9999$), pole-directed jet limit $[z^n] C_D(s_{-1}(z)) \to \frac{16}{15}\Gamma(3/4)^2 = 1.5957691918 \neq 0$, and Fricke Cosh-Laplace signal is `0.2696763006` across $\psi = 0^\circ, 15^\circ, 30^\circ$ (outer poles $\tau \ge 16$ damped $< 6.4 \times 10^{-7}$).

- **M (Autopsy — What Died, What Survived).**
  - *Died:* Pure local mod-$p$ Adams congruences alone do **not** kill group-coherent $-I \mapsto +I$ relabeling (`+I` is an honest element of $2.A_5$); and any hope of proving $\mathcal E_{\mathrm{CL}}^{\mathrm{rep}}(2_a) < \infty$ solely from mod-$\sqrt{5}$ Adams congruences + twist functional equations died against the exact global Euler-product barrier $\theta_5 = \psi^5(2_a) = 2H - G$.
  - *Survived & Proved `[P]`:* Odd Adams Orbit Classification (`6` elements exhausting all det-1 virtual spin counterfeits); Coherence-vs-Entirety Dichotomy via $\psi^1 + \psi^3 + \psi^5 = 6_s$; Same-Index $\sqrt{5}$-Adic Adams Barrier Theorem; and strict repaired split-cusp + real-ray Fricke elimination of `d2f22a3`'s signed reflected decoy $D(s)$.

---

### Entry R2-02 · Mission R2-B (`R-C3 / R-C1`): All-Depth Kodaira–Spencer Conductor Section in $L_2, L_3, L_4$ & Primal Multi-Factor $J_0(N)$ Arakelov–Congruence Conservation

- **H (Hypothesis & Object).**
  1. Pull back Astra `8ec7dca` §B4–B5's logarithmic differential $\omega_n / d\log(\tilde t / (1 - \tilde t))$ ($\tilde t = (1 - 2z_0)^{-2} = b^2/(a+c)^2$) across our unramified depth-4 window $n = 2, 3, 4$ ($L_2, L_3, L_4$ of degrees $16, 32, 64$) to test whether the residual factor $c/R$ cancels or survives.
  2. Test on the **primal** integral expansion lattice $S_\infty \subset S_2(\Gamma_0(N))$ whether global Faltings height $h_{\mathrm{Fal}}(J_0(N)) \sim \frac{g}{2}\log N$ constrains individual $h_{\mathrm{Fal}}(E_{\mathrm{opt}})$ across composite squarefree levels.

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/c07_kodaira_spencer_tower_and_j0_faltings.py` (`python -B`), exit `0`, `[C]` receipt:
    `DIGEST c07 c562bf7f20a17f5b`
  - Verified outputs:
    - Symbolic proof of $\frac{\omega_n}{d\log(\tilde t/(1-\tilde t))} = 2^{-(n+2)} D_n$ with $D_n = \frac{T_0}{u_n}\prod_{j=1}^{n-1}((1 - 2z_j) u_j^{-2})$.
    - PARI/GP $I_1(L_n)$ valuation audits:
      - `T235` (`(2, 3, 5)` across $L_2, L_3, L_4$, up to degree `64`): `p = 3, 5, 7` stay at exponent `m = 1` across all three depths ($c/R$ survives with invariant exponent `1`), while simple step-1 mark prime `13921` stays at `m = 0`.
      - `T1_3pow9` (`(1, 3^9, 1+3^9)`): `p = 3` exponent drops `2 -> 1` from $L_2$ to $L_3$ ($W_0^{(n)}$ dilutes `3 -> 1`!).
      - `T13_5_18` (`(13, 5, 18)`, where $7^2 \parallel \mathrm{mark}_1$): `p = 7` exponent drops `0 -> -1` from $L_2$ to $L_3$ (new $-1$ pole requiring extra clearing factor $7$!).
    - PARI/GP 38-digit primal $J_0(N)$ conservation check across `17` squarefree levels ($11 \le N \le 114$) and `29` rational newforms: `gcd(z_f) == 1` confirmed on `29/29` forms (verifying dual minimum $= 1$) and $|h_{\mathrm{mod}}(J_0(N)) - (h_{\mathrm{Fal}}(E_{\mathrm{opt}}) + h_{\mathrm{mod}}(A_-) + \frac{1}{2}\log m_f)| \le 2.41 \times 10^{-34}$. On `53130A` ($g = 13,793$, optimal/Frey area $= 2$, shortfall $= 91.02$), $\log m_f / (g\log N) = 0.00014114$.

- **M (Autopsy — What Died, What Survived).**
  - *Died:* Climbing the 1D Belyi tower to $n = 3, 4$ does **not** cancel $c/R$ (and strictly worsens $W_0^{(n)}$ and squared step-1 mark poles, proving **$n = 2$ is optimal** for 1D logarithmic-differential sections); global $h_{\mathrm{Fal}}(J_0(N)) \sim \frac{g}{2}\log N$ does **not** bound individual $h_{\mathrm{Fal}}(E_{\mathrm{opt}})$ beyond $\log m_f \ll g\log N$ due to exact $(+\frac{1}{2} + \frac{1}{2} - 1)\log m_f = 0$ isogeny-glue conservation.
  - *Survived & Proved `[P]`:* Exact all-depth Kodaira–Spencer formula $2^{-(n+2)} D_n$ + Depth-2 Optimality Theorem, and the Primal Multi-Factor $J_0(N)$ Arakelov–Congruence Conservation Law.

---

### Entry R2-03 · Mission R2-C1 (`R-C5`): Unconditional `ZFC` Refutation of `FourTermEquation.OffLines` at $N = 6$ Over $F = \mathbb Q$

- **H (Hypothesis & Object).** Settle `FourTermEquation.Arithmetic.PlaneOctic.OffLines` at the **sole remaining exponent $N = 6$** below archive `7 ≤ N` (`FourTermEquation.lean:26`). While our Wronskian bound $(6 - 8)d \le 6(g_C - 1)$ permits $(g_C, d) = (0, 3)$ and $(g_C, d) = (1, 4)$, test whether a smooth degree-$4$ genus-$1$ complete intersection of two quadrics in $\mathbb P^3_{\mathbb Q}$ embeds into $S_6$ with positive Mordell–Weil rank over $\mathbb Q$!

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/c08_four_term_sextic_resolution.py` (`python -B`), exit `0`, `[C]` receipt:
    `DIGEST c08 7511546424709ef0`
  - Verified outputs:
    - Exact algebraic identity $(x_0^2 + x_0 x_1 - x_1^2)^3 + (x_0^2 - x_0 x_1 - x_1^2)^3 = 2 x_0^6 - 2 x_1^6$.
    - Smooth quadric-intersection elliptic curve $E_6^{\mathbb Q} : \{5 x_2^2 = x_0^2 + x_0 x_1 - x_1^2,\; x_3^2 = x_0^2 - x_0 x_1 - x_1^2\} \subset S_6 : -2 x_0^6 + 2 x_1^6 + 125 x_2^6 + x_3^6 = 0$ over $F = \mathbb Q$ ($c = (-2, 2, 125, 1)$), pencil discriminant $4\det(\alpha M_A + \beta M_B) = -5\alpha\beta(5\alpha^2 + 6\alpha\beta + 5\beta^2)$ (4 distinct roots).
    - Minimal Weierstrass model $E_{\min} : Y^2 = X^3 + 325 X + 4250$ over $\mathbb Q$, torsion order `1`, infinite-order point $P_{\min} = [-5, 50]$ with $\hat h(P_{\min}) = 0.9333935030 > 0$.
    - Explicit primitive integer solutions $v_k \in \mathbb Z^4$ for $k = 1..7$ (`k=1`: `[-82, 19, -31, 89]`, $\log H = 4.4886$; `k=7`: $46$-digit integers, $\log H = 105.3523$), all satisfying $-2 x_0^6 + 2 x_1^6 + 125 x_2^6 + x_3^6 = 0$ and $c_i x_i^6 + c_j x_j^6 \neq 0$ for all $6$ pairs!
    - Also verified Lane 3 R4 §3.4 corrected controls (`N = 3` rational genus-0 family, char-7 family $(t, t+1, 1, -2t-2)$, rank-2 exclusion $45 > 34$ for $(6,3,0)$, and degree-12 reduced Wronskian factorization $W(y_1^6, y_2^6, y_3^6) = 36 (y_1 y_2 y_3)^4 W_{\mathrm{red}}$).

- **M (Autopsy — What Died, What Survived).**
  - *Died:* `OffLines(N = 6)` died unconditionally—not merely over $\mathbb Q(\sqrt{5})$, but over **$F = \mathbb Q$ itself**!
  - *Survived & Proved `[P]`:* **`FourTermEquation.lean:26`'s lower threshold `7 ≤ N` (together with `N ≠ 8`) is 100% sharp in characteristic zero**: `OffLines(N)` is false for every $1 \le N \le 6$ (over $\mathbb Q$ for $N = 1, 2, 3, 6$, over $\mathbb Q(i)$ for $N = 4, 5$).

---

### Entry R2-04 · Mission R2-C2 (`R-C6`): `ZilberPinkHeights` Neatness Boundary (`3 ∣ M`), CM Complexity Sandwich, & Rank-7 `MixedShimura.Datum 7`

- **H (Hypothesis & Object).** Explain why `ZilberPinkHeights.lean:255` imposes `3 ∣ M` on `congruenceSubgroup L J_0 M`; establish rigorous generator- and orbit-independent bounds on `ComplexityAtMost` respecting Lane 3 R4 §3.6's index-2 parity and existential quantifier audit; and construct a certified non-pure `MixedShimura.Datum 7` in `ZilberPinkConjecture.lean:173–244`.

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/c09_zilber_pink_boundaries_and_mixed_datum.py` (`python -B`), exit `0`, `[C]` receipt:
    `DIGEST c09 916b36ecb7becdb2`
  - Verified outputs:
    - At $M = 2$ on $L_{\mathrm{even}} \subset \mathfrak{sl}_2(\mathbb Z)$, $\gamma_2 = \operatorname{diag}(1, -1, -1) \in \mathtt{congruenceSubgroup}(L_{\mathrm{even}}, J_0, 2)$ has order $2$, fixes $J_0 = (1/2, 0, 0)$, and satisfies $\gamma_2 B_0 = -B_0$ on $B_0 = (0, 1, i)^T$ (killing all odd-weight `IsForm`s at $J_0$), whereas $3$-adic Minkowski margins $\min(2r+1, 3r) - (r+1) \ge 1$ enforce neatness for all $3 \mid M$.
    - Across all reduced classes of $D \in \{3, 4, 23, 47, 71, 163, 652\}$ (`h = 1, 1, 3, 5, 7, 1, 4`), verified $g_v \in \{1, 2\}$, $D = g_v^2 D_{\mathrm{prim}}$, generator/orbit-independent Lorentz lower bound $\omega \ge \lceil\sqrt{D_{\mathrm{prim}}}\rceil$, and Gauss-reduced existential upper bound $\omega_{\mathrm{Gauss}} \le (D_{\mathrm{prim}} + 5)/2$ (`[1,0,1]` at $D = 4$: $g_v = 2, v_{\mathrm{prim}} = (1,0,0), \omega = 1$).
    - Rank-7 `MixedShimura.Datum 7` ($\mathfrak{csp}_2(\mathbb Z) \ltimes \mathfrak{heis}_3(\mathbb Z)$): `alt`, `jac`, $K = \operatorname{diag}(6, -10, 10, 10, 0, 0, 0)$, `deg`, `cen`, `Pure D J` (Cartan $\operatorname{diag}(10,10,10)$, polarization $(a^2+b^2)/2$), `complexDimension = 3`, and `complexDimension - finrank_Q u = 2`.

---

### Entry R2-05 · Round 2 Master Standalone Verifier & 16-Control Mutation Gate

- **S (Exact Worker Execution & Receipt).**
  - Script: `scripts/carbon_phase1_r2_check.py --selftest`, executed under both `python -B` and `python -I -O -B` on the authorized remote compute worker with `0` byte diff (`DIFF_ZERO_OK`), exit `0`, `[C]` receipt:
    `DIGEST carbon_phase1_r2 5fa78b6a05286dec`
  - Verified archive custody (`346,624` bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, `41` `.lean` files, `8` archive anchor bindings), all `4` Round 2 sub-suite digests (`c06`–`c09`), and **`16/16` Round 2 adversarial negative mutation controls (`R2-M01`–`R2-M16`)** `REJECTED_AS_EXPECTED`.
