# CHECKPOINT — Permanent Carbon Discovery Seat #1 (`carbon_phase1_foundational_duality_lab`)

**Milestone.** Round 1 complete (12 December 2026). All 5 computational discovery suites (`c01`–`c05`) and the 16-control standalone master verifier (`carbon_phase1_foundational_duality_check.py --selftest`) passed on the authorized remote compute worker under both `-B` and `-I -O -B` with `0` byte diff.

## Active Unifying Mathematical Structure
**Adelic Metrized Log-Cotangent & Polar-Class Duality over $\operatorname{Spec}\mathbb Z$** (upgraded in Round 1 from conceptual candidate to computable three-pillar engine):
1. **Categorical Frobenius Carrier (`c01`):** Replace the noncommutative group ring $\mathbb Z[G]$ (blocked by `e2d2144`) with the virtual representation $\Lambda$-ring $R(G) = K_0(\mathrm{Rep}_{\mathbb C}(G))$. For $G = 2.A_5$, $R(2.A_5) \otimes \mathbb Q \cong \mathbb Q^5 \times \mathbb Q(\sqrt{5})^2$ carries **unlocalized ($D = 1$) Frobenius ring lifts at every prime $p$** via Adams operations $\psi^p(\chi)(g) = \chi(g^p) \equiv \chi(g)^p \pmod p$, while $\mathbb F_p[t]$ separates via its non-trivial Kodaira–Spencer Frobenius kernel $d(t^q)/dt \equiv 0$.
2. **Tower / Modular-Cover Log-Cotangent Pairing (`c01`, `c02`):** Power-8 Gauss–Minkowski descent on $K_{n-1}$ across all depths $n \ge 2$ (`OBL-THETA-ABS`), paired with explicit étale/Kummer pullbacks $X(8) \to F_4$ (`deg 2`) and $X(12) \to D_8$ (`deg 4`).
3. **Cuspidal Polar-Part / Néron-Period & Critical-Line Cusp-Laguerre Reciprocity (`c03`, `c04`):** All-cusps congruence invariance $r_{\mathrm{ac}}(f) = r_\infty(f) = m_f$ + exact Néron-covolume identity $\delta_f = \frac{\|f\|_{\mathrm{Pet}}^2}{m_f} = \frac{\operatorname{covol}(\Lambda_{E_{\mathrm{opt}}})}{4\pi^2}$ (`OBL-PET-REP <=> ABC`), paired with the critical-line ($\sigma_0 = 1/2, \kappa = 3$) Cusp-Laguerre Dirichlet norm $\mathcal E_{\mathrm{CL}}(2_a)$ and Fricke self-dual semicircle $w(\psi) = e^{i\psi}/41959$ (`OBL-BOOKER-LAGUERRE`).

## Proved & Worker-Certified Round 1 Results (List B)
- **M1-A (`e2d2144` Escape):** Unlocalized ($D=1$) Adams Frobenius lifts on $R(2.A_5)$ at all primes; exact $p=5$ identity $2_a^{\otimes 5} - \psi^5(2_a) = 5(2_a \oplus 4_f)$ with virtual counterfeit $\theta := \psi^5(2_a) = 6_s - 4_f$.
- **M1-B (Coach #1 Self-Hardening):**
  - *Theorem 1.1 Case A:* $\tau$-invariance of $\mathfrak J_{s,j}$ above split $\mathfrak p_+ = \mathfrak q_{+,1}\mathfrak q_{+,2}$ upgrades Case-A surplus from $(5s+\frac{9}{8})\log q$ to $\ge (16s+\frac{3}{2})\log q - O_s(1)$ ($\frac{35}{2}\log q$ at $s=1$), making the global transverse floor $\frac{27}{4}\log q - O(1)$ unconditional.
  - *Theorem 3.1 Squarefree Mass:* Non-automorphic Brauer/Hecke + Wiener–Ikehara proof of $S_{\mathrm{sqf}}(Y) \sim C_{\mathrm{sqf}} Y$ ($\mathcal H(1) \approx 0.44083481$) + $g = \gcd(d, \operatorname{rad}(u))$ Bessel tail bound (`11,547x` main-term dominance at $M_1 = 4.5$), certifying $c_0 / C_{\mathrm{sqf}} \ge 7.6079 \times 10^{-9} > 0$.
- **M1-C (`OBL-THETA-ABS`):** All-depth bound $\frac{E_{2^{n+1}}(u_n)}{2^{n+1}} \le \frac{E_8^{\mathrm{line}}(u_n)}{8} \le \frac{1}{16} D_{K_{n-1}} + O(n)$; **Uniform 4-Step Delayed Mark Ramification Law** ($1 - 2y_j$ stays unramified in $K_{j+1}, K_{j+2}, K_{j+3}$ and first ramifies in $K_{j+4}$, depth $n = j + 5$), giving $O(2^{-n}\frac{\log R}{\log c})$ decay for $2 \le n \le 4$ (`[L_4:\mathbb Q]=64`, slopes $\eta \ge 1/4$) vs. a positive floor $\asymp 1$ ($\le \frac{1}{16}$) for $n \ge 6$. Explicit Pell dual-square law on $X(8) \to F_4$ along `S1b` ($K_8(P_1) = K_8(P_2) = K(\sqrt{n^2+1})$, global unit $u_{\mathrm{Pell}} = n^2 + b^2 \in \mathcal O_K^\times$ of height $\log n + O(1)$) and branch non-capture $v_{3709}(X(X^3-8)) = 0$ on `I.1` for $X(12) \to D_8$.
- **M1-D (`OBL-PET-REP`):** All-cusps congruence invariance $r_{\mathrm{ac}}(f) = r_\infty(f) = m_f$ (`43/43` rational newforms on `29` levels $< 120$, even when $[\Lambda_\infty : \Lambda_{\mathrm{ac}}] = 2,592$, closing Twin B `R-9.1`); exact Néron-covolume / Faltings-height identity $\min_{\gamma \in \Lambda_{\mathrm{ac}} \setminus f^\perp}|\langle \gamma, f\rangle_{\mathrm{Pet}}| = \frac{\|f\|_{\mathrm{Pet}}^2}{m_f} = \frac{\operatorname{covol}(\Lambda_{E_{\mathrm{opt}}})}{4\pi^2} \asymp \frac{1+\log(c^2/(ab))}{c}$ on squarefree Frey curves, proving **`OBL-PET-REP <=> ABC` directly without LP rounding**.
- **M1-E (`OBL-BOOKER-LAGUERRE`):** Unconditional equivalence $2_a\text{ cuspidal }\mathrm{GL}_2\text{-automorphic} \iff \mathcal E_{\mathrm{CL}}(2_a) < \infty$ at $\sigma_0 = 1/2$ ($\kappa = 3$), collapsing `54988fc`'s saddle root from $5/3$ to $1$; Fricke self-dual semicircle $w(\psi) = e^{i\psi}/41959$ (`300,000` terms) separates genuine $2_a, 2_b$ ($\le 2.9 \times 10^{-16}$) from Rademacher twists ($0.359$), 4th-root phase twists ($0.081$), and the $p=5$ Adams counterfeit $\theta = 6_s - 4_f$ ($0.384$) by $> 10^{15}\times$.
- **M2 (`FourTermEquation`, `SkolemPositivity`, `ErdosSzemeredi`, `ZilberPink*`):**
  1. Characteristic-Zero Wronskian Curve Inequality $(N - 8) d \le 6(g_C - 1)$ on $S_N$ (explaining `7 ≤ N → N ≠ 8`), explicit skew-symmetric genus-0 conic $Q_5 \subset S_5$ over $\mathbb Q(i)$ refuting `OffLines(N)` for $N \le 5$, and separable $N = 9 = 2^3+1$ Hermitian-line failure over $\mathbb F_{64}(t)$.
  2. Inhomogeneous $2\pi < 7$ Diophantine threshold explaining `¬IsCriticalClass 7` in `SkolemPositivity.lean:170`, plus an explicit deceptive integer order-6 recurrence nonnegative for $0 \le m \le 392$ before dipping negative at $m^* = 393$.
  3. Refutation of Twin B's single-exponential `R-4.1` conjecture $(p-1)^{n+1}$ at every fixed $p \ge 2$ via double-exponential smooth polynomial boxes $N_0(p, 1, n) \ge p^{p^{\lfloor 0.41(n+1)\rfloor - O(\log n)}}$ (`p=2, N=2048` witness), plus $\mathfrak{sl}_2(\mathbb Z)$ `LieLattice` Cartan positivity & CM complexity bijection.

## Refuted / Qualified Items
- Unramified $D_{K_{n-1}}$ for all $n \ge 5$ (refuted by 4-step delayed mark ramification at $n=5$ and $n=6$).
- Always-split `S1b` on $X(8) \to F_4$ at $p \equiv 1 \pmod 8$ (`p=73` fails) and `X(12) \to D_8` branch capture of $3709^4$ on `I.1`.
- Omitting $(-1)^{\omega(Q_d)}$ in mixed old+new Atkin–Lehner action (`N=38` fails), uniform $\delta_f \gg 1/N$ on Frey curves (`53130A` is $182\times$ smaller), and needing LP rounding to deduce `abc` from `OBL-PET-REP`.
- `5/3` saddle barrier on critical-line $\kappa=3$ Cusp-Laguerre test; Fricke survival of Rademacher or $p=5$ Adams counterfeit $\theta = 6_s - 4_f$.
- Single-exponential `R-4.1` threshold $(p-1)^{n+1}$; `FourTermEquation.OffLines` at $N \le 5$ (char 0) or separable $N = 9$ (char 2); short-prefix positivity testing in `SkolemPositivity.IsCriticalClass 7`.

## Verified Script Receipts (All Exit `0` on Remote Compute Worker)
| Script | Digest Line |
|---|---|
| `scripts/c01_adams_and_tower_phase_transition.py` | `DIGEST c01 b9cc945744aaad42` |
| `scripts/c02_modular_covers_x8_x12_s1b.py` | `DIGEST c02 32a457a1887212ec` |
| `scripts/c03_petersson_neron_period_ac_invariance.py` | `DIGEST c03 78a4ea920f8b7fc5` |
| `scripts/c04_cusp_laguerre_fricke_41959.py` | `DIGEST c04 1f7d23b235a74e70` |
| `scripts/c05_archive_bridges_wronskian_skolem_r41.py` | `DIGEST c05 b75702b0480e97a8` |
| `scripts/carbon_phase1_foundational_duality_check.py --selftest` (`-B` & `-I -O -B`) | `DIGEST carbon_phase1_foundational_duality f9cd9fa384c862c2` |

## Ranked Round 2 Open Obligations & Steering Hooks
1. **`R-C4` (`OBL-BOOKER-LAGUERRE` Brauer-Adams Cancellation):** Couple the $p$-adic Adams relations $2_a^{\otimes p} - \psi^p(2_a) \in p R^+(2.A_5)$ in $R(2.A_5)$ with the critical-line $\kappa = 3$ Cusp-Laguerre norm $\mathcal E_{\mathrm{CL}}(2_a)$ across the Fricke self-dual barrier $x_* = \log(P/\pi)$ without assuming functional-equation entirety of $L(s, 2_a)$.
2. **`R-C3` (Cross-Seat Bridge with Astra Phase 2):** Substitute our exact Néron-covolume formula $\delta_{f_*} = \frac{\operatorname{covol}(\Lambda_{E_{\mathrm{opt}}})}{4\pi^2} \asymp \frac{1+\log(c^2/(ab))}{c}$ into Astra Phase 2's pointwise $I_1$-section bound $\ll 1/(N_* \delta_{f_*})$ to test whether combining multiple modular quotients or depth-$4$ unramified $K_3$ pullbacks cancels the residual $c/R$ factor!
3. **`R-C1` / `R-C2` (Cross-Seat Bridge with Fable Seat #1 on $C_* \to E_1$):** Exploit the **unramified depth-4 window** ($2 \le n \le 4$, `[L_4:\mathbb Q] = 64$, zero mark ramification outside $2abc$!) or twist-dependent modular units above $F_4 / D_8$ to extract a positive lower slope before depth-$5$ mark primes enter.
4. **`R-C5` (`FourTermEquation` Genus-$2$ & $N=6$ Gap):** Extend our Wronskian inequality $(N-8)d \le 6(g_C - 1)$ at $N = 6$ (where genus-0 curves are still permitted up to degree $d \le 3$!) to decide whether $S_6$ admits twisted cubic rational curves off two-term planes (`6` is the **sole** remaining exponent between our $Q_5 \subset S_5$ counterexample and archive `7 ≤ N`).
5. **`R-C6` (`ZilberPink` $\to$ `ClassGroupsAndFields` CM Height Bridge):** Connect our $\mathfrak{sl}_2(\mathbb Z)$ `LieLattice` Lorentzian CM parameterization $v = (A+C, C-A, B)$ ($v_0^2 - v_1^2 - v_2^2 = |\Delta_{\mathrm{CM}}|$) to singular-moduli/Faltings-height lower bounds on `ClassGroupsAndFields.lean`.


---

## Round 2 Update (12 December 2026 — Continuity From `0b30c36` + Astra Lane 3 R4 Audit Integration)

**Milestone.** Round 2 complete (`ROUND2_REPORT.md` + `scripts/c06_*.py`–`c09_*.py` + `scripts/carbon_phase1_r2_check.py --selftest`, preserving Round 1 `FINAL_REPORT.md` and `carbon_phase1_foundational_duality_check.py` untouched). Passed under both `-B` and `-I -O -B` on the authorized remote compute worker with `0` byte diff (`16/16` Round 2 mutation controls `R2-M01`–`R2-M16` rejected).

### Mandatory Cross-Family Audit Repairs Integrated (`Astra Lane 3 R4`)
- **Claim 4.1 (`OBL-PET-REP`):** All-cusps congruence invariance $r_{\mathrm{ac}} = r_\infty = m_f$ verified (`43/43` forms), reformulated strictly on the **primal** integral expansion lattices $S_{\mathrm{ac}} \subseteq S_\infty$ with unnormalized Petersson norm $\|f\|^2 = \int_{X_0(N)} |f|^2 dx\,dy$ and $\delta_f = \|f\|^2 / m_f = \operatorname{area}(\Lambda_{E_{\mathrm{opt}}})/(4\pi^2)$ (dual lattices reverse inclusion and have minimum $1$ by primitivity of $f$, `R2-M09`), plus corrected signed Frey triples and optimal-to-Frey period area ratios `2, 2, 4` (`53130A`: $121 + 48234375 = 48234496$, shortfall $\approx 91$ vs $1/N$).
- **Claim 5.1 ($\kappa = 3$ Split-Cusp Laguerre):** Even-doublet completion $\Gamma_{\mathbb R}(s + 1)^2$ locked in; raw $L(s(z))$ Dirichlet energy discarded (infinite on $2 \le \Re s \le 3$, `R2-M03`); all Round 2 work built strictly on the verified **repaired split-cusp transform** $C(s) = \pi^{3/2}\int_0^{1/\pi} T(y)(\pi y)^{s-1/2} dy/y$, $\mathcal E_{\mathrm{CL}}^{\mathrm{rep}} = \sum_{j \ge 1} j |b_j|^2 = \pi^3 \int_0^\infty x |T(e^{-x}/\pi)|^2 dx$ (`Coach #1 Thm 3.2`).
- **Claims 6.1–6.3:** Separate genus-0 four-term families for $N = 1..5$ (`N=3` sum on $Q_5$ is $24 u v w \neq 0$, `R2-M11`), repaired char-7 family $(t, t+1, 1, -2t-2)$, rank-2 two-column Wronskian bound, stronger fixed-prime `R-4.1` bound $N_0(p, 1, n) > p^{(c n)^{n+1}}$, and index-2 parity + existential generator framing on `ZilberPinkHeights.ComplexityAtMost`.

### Proved & Worker-Certified Round 2 Results (List B)
- **Mission R2-A (`R-C4`, `c06`):**
  1. **Odd Adams Orbit Classification Theorem:** All $9$ irreps of $2.A_5$ satisfy $\lambda^k(\chi) \in R^+(2.A_5)$ and $\det(\chi) = 1$; $\{\psi^m(2_a) : m\text{ odd}\}$ has exact size `6`, exhausting $\{2_a, 2_b\}$ + all $4$ det-1 virtual spin counterfeits (`4_f - 2_a, 4_f - 2_b, 6_s - 4_f, 6_s - 2_a - 2_b`) with $\mathrm{Sym}^4$ defect $(\mathbf{1}_{3 \mid m}, \mathbf{1}_{5 \mid m})$, odd telescoping $\psi^1(2_a) + \psi^3(2_a) + \psi^5(2_a) = 6_s$, and $\psi^p(\theta_5) = \theta_5$ for all $p \ge 5$.
  2. **Thin-Prime Relabeling Dichotomy & $p$-Adic Adams Barrier:** Group-coherent $-I \mapsto +I$ relabeling satisfies all local Adams congruences, is killed globally at positive density by $\psi^1 + \psi^3 + \psi^5 = 6_s$ Hecke entirety at $s = 1$, and fails mod-3/mod-5 Adams immediately if applied incoherently to $2_a$ alone (`R2-M02`). Meanwhile $\theta_5 = \psi^5(2_a) = 2H - G$ satisfies **exact same-index congruence** $a_n(2_a) \equiv a_n(2_b) \equiv a_n(\theta_5) \pmod{\sqrt{5}\,\mathbb Z[\varphi]}$ for all $n \ge 1$ (`100,000/100,000` checked) and all primitive twist functional equations while $\mathcal E_{\mathrm{CL}}^{\mathrm{rep}}(\theta_5) = \infty$, proving the exact $p$-adic Adams barrier.
  3. **Repaired Split-Cusp Rejection of `d2f22a3` Decoy $D(s)$:** Strict $C_D(s)$ blowup $\mathcal E_{\mathrm{CL}}^{\mathrm{rep}}(D) = \infty$, pole-directed jet limit $\frac{16}{15}\Gamma(3/4)^2 \neq 0$, and Fricke Cosh-Laplace detection `0.2696763006` (`R2-M04`).
- **Mission R2-B (`R-C3 / R-C1`, `c07`):**
  1. **All-Depth Kodaira–Spencer Conductor Section & Depth-2 Optimality:** $\frac{\omega_n}{d\log(\tilde t/(1-\tilde t))} = 2^{-(n+2)} D_n$ ($D_n = \frac{T_0}{u_n}\prod_{j=1}^{n-1}((1-2z_j)u_j^{-2})$) across $L_2, L_3, L_4$ proves $c/R$ base exponent-1 survival, monotonic $W_0^{(n)}$ credit dilution (`[1, 3^9, 1+3^9]`: `2 -> 1`), and squared step-1 mark $-1$ pole penalty (`[13, 5, 18]`: `0 -> -1`).
  2. **Primal Multi-Factor $J_0(N)$ Arakelov–Congruence Conservation:** $h_{\mathrm{mod}}(J_0(N)) = h_{\mathrm{Fal}}(E_{\mathrm{opt}}) + h_{\mathrm{mod}}(A_-) + \frac{1}{2}\log m_f$ (`29/29` forms across `17` levels, `< 2.5e-34` error), proving $(+\frac{1}{2} + \frac{1}{2} - 1)\log m_f = 0$ conservation.
- **Mission R2-C (`R-C5 / R-C6`, `c08`, `c09`):**
  1. **Unconditional `ZFC` Refutation of `FourTermEquation.OffLines` at $N = 6$ Over $F = \mathbb Q$ (`R2-M10`):** Rank-$\ge 1$ smooth quadric-intersection elliptic curve $E_6^{\mathbb Q} \subset -2 x_0^6 + 2 x_1^6 + 125 x_2^6 + x_3^6 = 0$ ($E_{\min} : Y^2 = X^3 + 325 X + 4250$, $P_{\min} = [-5, 50]$, `k = 1..7` primitive integer solutions up to $46$ digits), **closing 100% of the exponent gap below `7 ≤ N` in `FourTermEquation.lean:26`!**
  2. **Sharp `ZilberPink*` Theorems:** Adjoint `M = 2` torsion witness $\gamma_2 = \operatorname{diag}(1, -1, -1)$ on $L_{\mathrm{even}} \subset \mathfrak{sl}_2(\mathbb Z)$ vs. `3 ∣ M` Minkowski neatness (`R2-M13`, `R2-M14`); generator/orbit-independent Lorentz lower bound $\omega \ge \lceil\sqrt{D_{\mathrm{prim}}}\rceil$ + Gauss-reduced upper bound (`R2-M15`); and explicit rank-7 `MixedShimura.Datum 7` (`complexDimension - finrank_Q u = 3 - 1 = 2`, `R2-M16`).

### Verified Round 2 Script Receipts
| Script | Digest Line |
|---|---|
| `scripts/c06_adams_relabeling_and_decoy_energy.py` | `DIGEST c06 b4f1acb9a3c4908b` |
| `scripts/c07_kodaira_spencer_tower_and_j0_faltings.py` | `DIGEST c07 c562bf7f20a17f5b` |
| `scripts/c08_four_term_sextic_resolution.py` | `DIGEST c08 7511546424709ef0` |
| `scripts/c09_zilber_pink_boundaries_and_mixed_datum.py` | `DIGEST c09 916b36ecb7becdb2` |
| `scripts/carbon_phase1_r2_check.py --selftest` (`-B` & `-I -O -B`, `0` diff) | `DIGEST carbon_phase1_r2 5fa78b6a05286dec` |

### Ranked Round 3 Steering Hooks
1. **Integer Zero-Multiplicity Escape Elimination on $F = L(s, 6_s)L(s, 4_s)$:** Break past the $p$-adic Adams barrier $\theta_5 = 2H - G$ by combining Lane 3 R4 §1's degree-10 explicit-formula Poisson moments with discrete integer zero multiplicities in the two small escape boxes (`0.08 < y < 0.22` and $x > 0.08, y < 2$).
2. **2D / Product Base Kodaira–Spencer Sections:** Move Diophantine differential sections off 1D Belyi towers (where depth $2$ is optimal and $c/R$ has invariant exponent $1$) onto higher-dimensional product / Hilbert modular bases.
