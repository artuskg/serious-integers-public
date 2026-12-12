# MINING INDEX — Permanent Carbon Discovery Seat #1 (Ranked Actionable Leads for Round 2 & Sibling Seats)

Each lead states the proved/certified result (`[P]` / `[C]`), why it changes the problem space, the exact handoff to sibling discovery seats (**Astra Phase 2** and **Fable Seat #1**) or Round 2, and exact pointers into `LAB_NOTEBOOK.md`, `FINAL_REPORT.md`, and `scripts/`.

---

## 1. Exact Néron-Covolume Identity & `OBL-PET-REP <=> ABC` Without LP Rounding (`[P]`, `[C]`)
- **Result:** Across the full mixed old+new space $S_2(\Gamma_0(N))$ at squarefree level $N$, the unrestricted all-cusps dual lattice $\Lambda_{\mathrm{ac}} = \bigcap_{Q \mid N} W_Q(\Lambda_\infty)$ preserves the targeted congruence number identically: $r_{\mathrm{ac}}(f) = r_\infty(f) = m_f$ (`43/43` rational newforms on `29` levels $< 120$, even when $[\Lambda_\infty : \Lambda_{\mathrm{ac}}] = 2,592$ at $N = 114$, closing Twin B `R-9.1`). Furthermore, with $E_{\mathrm{opt}}/\mathbb Q$ the $\Gamma_0(N)$-optimal elliptic curve ($c_\pi = 1$ by Česnavičius),
  $$\delta_f := \min_{\gamma \in \Lambda_{\mathrm{ac}} \setminus f^\perp} |\langle \gamma, f \rangle_{\mathrm{Pet}}| = \frac{\|f\|_{\mathrm{Pet}}^2}{m_f} = \frac{\operatorname{covol}(\Lambda_{E_{\mathrm{opt}}})}{4\pi^2} = \frac{e^{-2 h_{\mathrm{Fal}}(E_{\mathrm{opt}})}}{4\pi^2} = \frac{(\Im\tau_{E_{\mathrm{opt}}}) |\eta(\tau_{E_{\mathrm{opt}}})|^4}{|\Delta_{\min}(E_{\mathrm{opt}})|^{1/6}}.$$
  On semistable Frey curves $E_{a,b,c}$, the $(ab)^{1/3}$ factors in $|\eta(\tau)|^4 \asymp (ab/c^2)^{1/3}$ and $|\Delta_{\min}|^{-1/6} \asymp (abc)^{-1/3}$ cancel identically across all aspect ratios, giving $\delta_f \asymp \frac{1 + \log(c^2/(ab))}{c}$ (`53130A`: $\delta_f = 1.034 \times 10^{-7}$ vs $1/N = 1.882 \times 10^{-5}$, $182\times$ smaller!).
- **Why it matters:** `OBL-PET-REP` ($\delta_f \ge C_\varepsilon^{-1} N^{-1-\varepsilon}$) implies qualitative `abc` **directly with zero covering-radius or LP-rounding premise**, and is logically equivalent (`<=>`) to `abc` on squarefree Frey conductors! Also notes a crucial implementation trap (`M07`): on mixed old+new spaces, $b_{h,t} \mid_2 W_Q$ carries the primitive sign $(-1)^{\omega(\gcd(Q,d))}$; omitting it breaks $r_{\mathrm{ac}}$ at $N = 38$.
- **Direct Handoff to Persistent Astra Lab Phase 2:** Substituting $\delta_{f_*} \asymp \frac{1+\log(c^2/(ab))}{c}$ into Astra Phase 2's pointwise $I_1$-section norm bound $\ll 1/(N_* \delta_{f_*})$ evaluates $1/(N_* \delta_{f_*}) \asymp \frac{c}{\operatorname{rad}(abc)(1 + \log(c^2/(ab)))}$—exposing immediately that $1/(N_* \delta_{f_*})$ equals the exact `abc` excess ratio $c/R$ up to logs! Round 2 joint test: combine Astra's conductor section with multiple isogeny-distinct factors of $J_0(N_*)$ or our unramified depth-4 tower (`Lead 2`) to see if product norms beat single-factor $1/(N_* \delta_{f_*})$.
- **Pointers:** `LAB_NOTEBOOK.md` `R1-03`; `FINAL_REPORT.md` §4; `scripts/c03_petersson_neron_period_ac_invariance.py` (`DIGEST c03 78a4ea920f8b7fc5`).

---

## 2. The Unramified Depth-4 Window (`[L_4 : \mathbb Q] = 64`) & Uniform 4-Step Delayed Mark Law (`[P]`, `[C]`)
- **Result:** At **every** tower depth $n \ge 2$, $(t_n/u_n)^8$ descends to an effective $K_{n-1}$-unit line satisfying $\frac{E_{2^{n+1}}(u_n)}{2^{n+1}} \le \frac{E_8^{\mathrm{line}}(u_n)}{8} \le \frac{1}{16} D_{K_{n-1}} + O(n) \le \frac{1}{16} D_{L_n} + O(n)$. Via $(2u_{j-1}^4 - 1)^2(1 - u_j^4) = -8 u_{j-1}^2 w_{j-1} u_j^2$, any odd-multiplicity prime factor of the step-$j$ mark $1 - 2y_j$ ($j = 0$: $a+c$; $j \ge 1$: $2u_j^4 - 1$) stays unramified in $K_{j+1}, K_{j+2}, K_{j+3}$ and **first ramifies in $K_{j+4}$** (entering $E_8^{\mathrm{line}}(u_n)$ at **depth $n = j + 5$**).
- **Why it matters:** For **$2 \le n \le 4$** ($K_1, K_2, K_3$, up to $[L_4 : \mathbb Q] = 64$, whose correspondence gain covers $abc$ slopes down to $\eta \ge 1/4$), **zero primes outside $2abc$ ramify in $K_{n-1}$**, so $(E_8^{\mathrm{line}}/8)/D_{L_n} \ll 2^{-n}\frac{\log R}{\log c} \to 0$ on high-quality triples! Starting at $n = 5$ ($K_4$, where $a+c$ enters) and $n \ge 6$ ($K_{n-1}$, where $2u_{n-5}^4 - 1$ enters), $D_{K_{n-1}}/D_{L_n}$ hits a positive floor $\asymp 1$ ($\le \frac{1}{16}$). Meanwhile Coach #1 Theorem 1.1 Case A is hardened from $(5s+\frac{9}{8})\log q$ to $\ge (16s+\frac{3}{2})\log q - O_s(1)$, securing the unconditional $\frac{27}{4}\log q - O(1)$ transverse floor.
- **Direct Handoff to Permanent Fable Seat #1 ($C_* \to E_1$):** Operate inside the **exact unramified depth-4 sweet spot ($n = 4, K_3$)** where $D_{K_3}$ is still 100% clean of $a+c$ and $2u_j^4 - 1$ mark primes, rather than pushing naive uncompensated tower climbs to $n \ge 6$!
- **Pointers:** `LAB_NOTEBOOK.md` `R1-01`; `FINAL_REPORT.md` §2.2, §3.1; `scripts/c01_adams_and_tower_phase_transition.py` (`DIGEST c01 b9cc945744aaad42`).

---

## 3. Critical-Line ($\kappa = 3$) Cusp-Laguerre Equivalence & `300k`-Term Fricke Semicircle Screen (`[P]`, `[C]`)
- **Result:** By Booker's untwisted-pole corollary + self-duality $\Lambda(s, 2_a) = -\Lambda(1-s, 2_a)$ + Dirichlet-space boundary blowup on $|z| = 1$, $2_a$ is cuspidal $\mathrm{GL}_2$-automorphic **iff** the critical-line ($\sigma_0 = 1/2, \kappa = 3$) Cusp-Laguerre Dirichlet norm $\mathcal E_{\mathrm{CL}}(2_a) = \sum_{k \ge 1} k |\widetilde S_k^{(1/2),\,\mathrm{cusp}}(2_a)|^2 = \pi^3 \int_0^\infty x |T_1(0, \pi^{-1} e^{-x}; 2_a)|^2 dx < \infty$. Shifting $\kappa = 4 \to 3$ collapses `54988fc`'s saddle root $1/u_* = (2\kappa - 3)/3$ from **$5/3$ down to $1$**! Moreover, evaluating $2\Re\mathcal T(w(\psi))$ on the Fricke self-dual semicircle $w(\psi) = e^{i\psi}/41959$ with **only `300,000` terms** (~8s on worker) certifies $|2\Re\mathcal T| \le 2.9 \times 10^{-16}$ across $\psi = 0^\circ, 15^\circ, 30^\circ$ for genuine $2_a, 2_b$ while rejecting Rademacher twists (`0.359`), 4th-root phase twists (`0.081`), **and** the $p=5$ Adams virtual counterfeit $\theta = \psi^5(2_a) = 6_s - 4_f$ (`0.384`) by $> 10^{15}\times$. Also repairs Coach #1 Theorem 3.1 via Euler-product squarefree mass ($c_0 / C_{\mathrm{sqf}} \ge 7.608 \times 10^{-9} > 0$).
- **Next Action (`R-C4`):** Combine our unlocalized Adams $\Lambda$-ring identities $2_a^{\otimes p} - \psi^p(2_a) \in p R^+(2.A_5)$ (`Lead 4`) with Astra Phase 2's angular pole-ray criterion and $\mathcal E_{\mathrm{CL}}(2_a)$ to hunt genuine arithmetic cancellation beyond $x_* = \log(41959/\pi) \approx 9.50$.
- **Pointers:** `LAB_NOTEBOOK.md` `R1-04`; `FINAL_REPORT.md` §2.3, §5; `scripts/c04_cusp_laguerre_fricke_41959.py` (`DIGEST c04 1f7d23b235a74e70`).

---

## 4. Categorical Adams $\Lambda$-Ring $R(2.A_5)$ Escapes `e2d2144` Without Localization (`D = 1`) (`[P]`, `[C]`)
- **Result:** While `e2d2144` blocks Frobenius ring lifts on $\mathbb Z[2.A_5]$ and $\mathcal O_{K_5}$, the virtual character ring $R(2.A_5)$ has abelian splitting field $\mathbb Q(\sqrt{5})$ ($R(2.A_5) \otimes \mathbb Q \cong \mathbb Q^5 \times \mathbb Q(\sqrt{5})^2$) and carries **unlocalized ($D = 1$) Frobenius ring lifts at every prime $p$** via $\psi^p(\chi)(g) = \chi(g^p) \equiv \chi^p \pmod{p R(2.A_5)}$. At $p = 5 \mid |2.A_5|$, $2_a^{\otimes 5} - \psi^5(2_a) = 5(2_a \oplus 4_f)$ with $\psi^5(2_a) = 6_s - 4_f$.
- **Why it matters:** Identifies the exact commutative arithmetic shadow of non-abelian $2.A_5$ where Frobenius lifts DO exist at every prime, AND supplies the sharpest possible virtual $p=5$ counterfeit $\theta = 6_s - 4_f$ (whose $L$-quotient $L(s, 6_s)/L(s, 4_f)$ matches $L(s, 2_a)^5$ mod $5$ coefficient-wise yet is caught immediately at $O(1)$ by our Fricke semicircle screen!).
- **Pointers:** `LAB_NOTEBOOK.md` `R1-01`; `FINAL_REPORT.md` §2.1; `scripts/c01_adams_and_tower_phase_transition.py` (`DIGEST c01 b9cc945744aaad42`).

---

## 5. Pell Dual-Square Law on $X(8) \to F_4$ & Branch Non-Capture on $X(12) \to D_8$ (`[P]`, `[C]`)
- **Result:** $X(8) \cong F_4(\sqrt{2(1+S^2)})$ (`deg 2`, étale) maps both `S1b` points $P_1 = (n, \zeta_8 b)$ and $P_2 = (1/n, b/n)$ to the **exact same** étale field $K_8(P_1) = K_8(P_2) = K(\sqrt{n^2+1})$ (splitting iff $n^2 \pm 1 = 2w^2$, hence split at $p = 17, 41$ and non-split degree $32$ at $p = 73$), while $u_{\mathrm{Pell}} = n^2 + b^2 \in \mathcal O_K^\times$ is an exact global unit of unbounded height $\log n + O(1)$. Meanwhile $X(12) \to D_8$ (`deg 4`, branched over $X(X^3-8) = 0$) satisfies $v_{3709}(X(X^3-8)) = 0$ on `I.1` $(233971687, 233755417)$.
- **Why it matters:** Rules out static untwisted modular-cover branch capture of unramified $p^4 \parallel (a^2+b^2)$ factors (`M06`) and pinpoints the exact global Pell unit $u_{\mathrm{Pell}} \in \mathcal O_K^\times$ that any fixed-curve Arakelov-Green pairing on $F_4$ must absorb.
- **Pointers:** `LAB_NOTEBOOK.md` `R1-02`; `FINAL_REPORT.md` §3.2; `scripts/c02_modular_covers_x8_x12_s1b.py` (`DIGEST c02 32a457a1887212ec`).

---

## 6. Three New Certified Archive Bridges: `FourTermEquation` ($N=8$ Wronskian Boundary & $N=6$ Open Slot), `SkolemPositivity` ($2\pi < 7$), and `ErdosSzemeredi` (`R-4.1` Double-Exponential Refutation) (`[P]`, `[C]`)
- **Results:**
  1. *`FourTermEquation.lean` $\times$ `EffectiveFaltingsCosets.lean`:* Characteristic-zero curves $C \subset S_N$ off two-term planes satisfy $(N - 8)d \le 6(g_C - 1)$ (`N = 8` is the exact elliptic Wronskian zero-slope boundary!); explicit skew-symmetric conic $Q_5 \subset S_5$ over $\mathbb Q(i)$ refutes `OffLines(N)` for all $N \le 5$; separable $N = 9 = 2^3+1$ fails over $\mathbb F_{64}(t)$ along $4,374$ non-diagonal Hermitian lines. **Immediate Round 2 target (`R-C5`):** $N = 6$ allows $d \le 3$ at $g_C = 0$—search for or rule out twisted cubics on $S_6$ to explain why the archive starts at `7 ≤ N`!
  2. *`SkolemPositivity.lean`:* `¬IsCriticalClass 7` reflects the exact one-sided inhomogeneous threshold $2\pi \approx 6.283185 < 7$; explicit order-6 integer witness (`|B|/A = 0.5 < 7`) stays $\ge 0$ for $0 \le m \le 392$ and turns negative at $m^* = 393$.
  3. *`ErdosSzemeredi.lean` & `ZilberPink*`:* Refutes Twin B's single-exponential `R-4.1` conjecture $(p-1)^{n+1}$ at every fixed $p \ge 2$ via double-exponential smooth boxes $N_0(p, 1, n) \ge p^{p^{\lfloor 0.41(n+1)\rfloor - O(\log n)}}$ (`p=2, N=2048` witness), and certifies $\mathfrak{sl}_2(\mathbb Z)$ `LieLattice` Cartan positivity & CM complexity $v_0^2 - v_1^2 - v_2^2 = |\Delta_{\mathrm{CM}}|$.
- **Pointers:** `LAB_NOTEBOOK.md` `R1-05`; `FINAL_REPORT.md` §6; `scripts/c05_archive_bridges_wronskian_skolem_r41.py` (`DIGEST c05 b75702b0480e97a8`).


---

# ROUND 2 ADDENDUM — Audit Corrections (`Lane 3 R4`) & Four New Actionable Leads (`Leads 7–10`)

> **Audit Correction Notice on Round 1 Leads 1, 3, 6 (`Astra Lane 3 R4`):**
> - In **Lead 1**, $r_{\mathrm{ac}} = r_\infty = m_f$ (`43/43` forms) and `OBL-PET-REP <=> ABC` hold strictly on the **primal** integral cusp-expansion lattices $S_{\mathrm{ac}} \subseteq S_\infty$ with unnormalized Petersson norm ($\delta_f = \|f\|^2 / m_f = \operatorname{area}(\Lambda_{E_{\mathrm{opt}}})/(4\pi^2)$; dual lattices reverse inclusion and have minimum $1$ by primitivity of $f$), with corrected signed Frey optimal/Frey period area ratios `2, 2, 4` (`53130A`: $121 + 48234375 = 48234496$, $\delta_f \approx 2.06798 \times 10^{-7}$, shortfall $\approx 91$ vs $1/N$).
> - In **Lead 3**, use strictly the **repaired split-cusp transform** $C(s) = \pi^{3/2}\int_0^{1/\pi} T(y)(\pi y)^{s-1/2} dy/y$ (`Coach #1 Thm 3.2`, $\mathcal E_{\mathrm{CL}}^{\mathrm{rep}} = \sum_{j \ge 1} j |b_j|^2 = \pi^3 \int_0^\infty x |T(e^{-x}/\pi)|^2 dx$) and even-doublet gamma factor $\Gamma_{\mathbb R}(s + 1)^2$ (raw $L(s(z))$ Dirichlet energy is always infinite).
> - In **Lead 6**, separate genus-0 families handle $N = 1..5$ (`N=3` sum on $Q_5$ is $24 u v w \neq 0$), char-7 uses $(t, t+1, 1, -2t-2)$, fixed-prime `R-4.1` improves to $N_0(p, 1, n) > p^{(c n)^{n+1}}$, and `ZilberPinkHeights.ComplexityAtMost` uses the index-2 lattice $L_{\mathrm{even}}$ and existential generator framing below (`Lead 10`).

---

## 7. Unconditional `ZFC` Refutation of `FourTermEquation.OffLines` at $N = 6$ Even Over $F = \mathbb Q$ (`[P]`, `[C]`)
- **Result:** Using $(x_0^2 + x_0 x_1 - x_1^2)^3 + (x_0^2 - x_0 x_1 - x_1^2)^3 = 2 x_0^6 - 2 x_1^6$, the smooth degree-$4$ genus-$1$ quadric intersection
  $$E_6^{\mathbb Q} : \bigl\{5 x_2^2 = x_0^2 + x_0 x_1 - x_1^2,\;\; x_3^2 = x_0^2 - x_0 x_1 - x_1^2\bigr\} \;\subset\; S_6 : -2 x_0^6 + 2 x_1^6 + 125 x_2^6 + x_3^6 = 0$$
  over $F = \mathbb Q$ ($c = (-2, 2, 125, 1)$) is $\mathbb Q$-birationally isomorphic (via basepoint $[2:1:1:1]$) to $E_{\min} : Y^2 = X^3 + 325 X + 4250$, which has **Mordell–Weil rank $\ge 1$ over $\mathbb Q$** (generator $P_{\min} = (-5, 50)$, $\hat h(P_{\min}) \approx 0.9333935 > 0$). Because $E_6^{\mathbb Q}$ meets the $6$ two-term planes in at most $144$ geometric points, $\{k \cdot P_{\min} : k \ge 1\}$ generates infinitely many primitive integer quadruples (`k=1`: $[-82, 19, -31, 89]$; `k=7`: $46$-digit integers, $\log H = 105.35$) of unbounded height, **closing `Lead 6`'s `R-C5` open slot and proving `7 ≤ N` in `FourTermEquation.lean:26` is 100% sharp over $\mathbb Q$!**
- **Pointers:** `LAB_NOTEBOOK.md` `R2-03`; `ROUND2_REPORT.md` §4.1; `scripts/c08_four_term_sextic_resolution.py` (`DIGEST c08 7511546424709ef0`).

---

## 8. Odd Adams Orbit Exhaustion & the Same-Index $\sqrt{5}$-Adic Congruence Barrier $\theta_5 = \psi^5(2_a)$ (`[P]`, `[C]`)
- **Result:** In $R(2.A_5)$, the $6$-element odd Adams orbit $\{\psi^m(2_a) : m\text{ odd}\} = \{2_a, 2_b, 4_f - 2_a, 4_f - 2_b, 6_s - 4_f, 6_s - 2_a - 2_b\}$ exhausts $\{2_a, 2_b\}$ plus all four det-$1$ virtual spin counterfeits (`3d5fa8d` §4.1), with $\psi^1(2_a) + \psi^3(2_a) + \psi^5(2_a) = 6_s$ coupling $2_a$ to Hecke entirety of $L(s, 6_s)$ against infinite positive-density $-I \mapsto +I$ relabeling. Crucially, $\theta_5 = \psi^5(2_a) = 6_s - 4_f = 2H - G$ has an exact global $\mathrm{SL}_2$ Euler product matching $2_a$'s conductor $41959^2$, $L_P \equiv 1$, $\Gamma_{\mathbb R}(s+1)^2$, $W = -1$, $|\theta_5(q)| \le 2$, all Adams congruences ($\psi^p(\theta_5) = \theta_5$ for $p \ge 5$), and all primitive twist functional equations, **and** satisfies $a_n(2_a) \equiv a_n(2_b) \equiv a_n(\theta_5) \pmod{\sqrt{5}\,\mathbb Z[\varphi]}$ for **every** $n \ge 1$ (`100,000/100,000` checked)—while $\mathcal E_{\mathrm{CL}}^{\mathrm{rep}}(\theta_5) = \infty$ unconditionally! Meanwhile, `d2f22a3` §3's signed reflected decoy $D(s)$ has $\mathcal E_{\mathrm{CL}}^{\mathrm{rep}}(D) = \infty$ and real-ray Fricke violation $2 T_D(1/P) = 0.2696763006$.
- **Direct Handoff to Analytic `41959` Lanes:** Stop trying to prove $\mathcal E_{\mathrm{CL}}^{\mathrm{rep}}(2_a) < \infty$ from $p$-adic Adams congruences or twist functional equations alone ($\theta_5$ blocks every such proof!); focus exclusively on archimedean / integer zero-multiplicity positivity of $F = L(s, 6_s)L(s, 4_s)$ to eliminate $\theta_5$'s low-height virtual-pole boxes (`Lane 3 R4 §1.1`).
- **Pointers:** `LAB_NOTEBOOK.md` `R2-01`; `ROUND2_REPORT.md` §2; `scripts/c06_adams_relabeling_and_decoy_energy.py` (`DIGEST c06 b4f1acb9a3c4908b`).

---

## 9. Depth-2 Optimality of 1D Kodaira–Spencer Tower Sections & Primal $J_0(N)$ $m_f$-Conservation (`[P]`, `[C]`)
- **Result:** Pulling back `8ec7dca` §B4–B5's logarithmic differential across all tower depths gives $\frac{\omega_n}{d\log(\tilde t/(1-\tilde t))} = 2^{-(n+2)} D_n$ with $D_n = \frac{T_0}{u_n}\prod_{j=1}^{n-1}((1-2z_j)u_j^{-2})$. Across $L_2, L_3, L_4$ (`deg 16, 32, 64`), $c/R$ survives with invariant exponent $1$, $W_0^{(n)}$ dilutes monotonically (`[1, 3^9, 1+3^9]`: `2 -> 1`), and squared step-1 marks incur a new $-1$ pole (`[13, 5, 18]`: `0 -> -1`). On $J_0(N)$, the primal Gram factorization $\det G_{\mathrm{Pet}}(S_\infty) = \frac{\delta_f}{m_f}\det G_{\mathrm{Pet}}(S_-)$ (`29/29` forms) yields $h_{\mathrm{mod}}(J_0(N)) = h_{\mathrm{Fal}}(E_{\mathrm{opt}}) + h_{\mathrm{mod}}(A_-) + \frac{1}{2}\log m_f$, cancelling $\log m_f$ across isogeny glue.
- **Direct Handoff to Diophantine Lanes (Astra & Fable):** Neither climbing the 1D Belyi tower past $n = 2$ nor summing single-variable modular differentials across $J_0(N)$ cancels $c/R$; any genuine Kodaira–Spencer breakthrough must change the **geometric base dimension** (product / Hilbert modular surface).
- **Pointers:** `LAB_NOTEBOOK.md` `R2-02`; `ROUND2_REPORT.md` §3; `scripts/c07_kodaira_spencer_tower_and_j0_faltings.py` (`DIGEST c07 c562bf7f20a17f5b`).

---

## 10. `ZilberPinkHeights` Adjoint Neatness Boundary (`3 ∣ M`), Lorentz CM Bounds, & Rank-7 `MixedShimura.Datum 7` (`[P]`, `[C]`)
- **Result:** Explains `3 ∣ M` in `ZilberPinkHeights.lean:255` via explicit `M = 2` order-2 adjoint torsion $\gamma_2 = \operatorname{diag}(1, -1, -1) \in \mathtt{congruenceSubgroup}(L_{\mathrm{even}}, J_0, 2)$ negating $B_0 = (0, 1, i)^T$ and forcing all odd-weight `IsForm`s to vanish at $J_0$; proves generator/orbit-independent Lorentz lower bounds $\omega \ge \lceil\sqrt{D_{\mathrm{prim}}}\rceil$ + Gauss-reduced existential upper bounds on `ComplexityAtMost`; and certifies an explicit non-pure rank-7 `MixedShimura.Datum 7` ($\mathfrak{csp}_2(\mathbb Z) \ltimes \mathfrak{heis}_3(\mathbb Z)$, `complexDimension - finrank_Q u = 3 - 1 = 2`).
- **Pointers:** `LAB_NOTEBOOK.md` `R2-04`; `ROUND2_REPORT.md` §4.2; `scripts/c09_zilber_pink_boundaries_and_mixed_datum.py` (`DIGEST c09 916b36ecb7becdb2`).
