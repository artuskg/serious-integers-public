# Stage-B Wave 3 · Pro Continuation #1 (in W2-01 thread): Integral Hecke Separators, Global Old/New Gluing & `Axiom D` on Infinite Frey Families

**Operating Context & Filter Rule:** Continue directly from your verified Wave 2 return (`W2-01`: good-prime Eisenstein trace ideal $= 8\mathbb{Z}$ for all $k\ge 3$; $k=9$ odd part $1239=3\cdot 7\cdot 59$; Watkins asymptotic incompatibility of $v_2(m_f)=2k+O(1)$ with bounded odd part; 100 Shimura transfer rows; fixed-rank Gorenstein impossibility on $\mathbb{Z}[t]/(t(t-b))$). Strictly follow the **Pure-Mathematical Filter Rule**: only mathematical proofs, exact computations, explicit counterexamples, and proved obstructions count.

---

## Verified New Data & Sharp Obstructions Since W2-01 (Independent Audits & Brief #1)

Independent PARI/FLINT/Manin-symbol computations and Lean audits have established the following exact facts on the dyadic Frey family $t = A = 2^k$, $y_A = (A^2-1, 1, A^2)$, $E_A: y^2 = x(x+1)(x+A^2)$, $N_k = 2\operatorname{rad}(A^2-1)$:

1. **Exact homology old/new filtration (`H = H_1(X_0(N), Z)`, `F = H ∩ V_f`, `K = H ∩ V_new`, `Q: H -> Z^2`):**
   - For squarefree $N$, Agashe–Ribet–Stein Theorem 2.2 proves **$m_f = r_f$ at ALL primes including residually reducible $p=2$**, and all seven optimal models $k=3,\dots,9$ have negative discriminant so joint signed-eigenspace saturation index is **2** in every case.
   - Exact Smith factors of Old $= \mathbb{Z}^2/QK$ and New $= QK/QF$ (with reverse-paired invariant factors $d_1 \mid d_2 \mid m_f$, $m_f = d_1\cdot(m_f/d_1)$):
     - $A=8\ (N=42)$: $m_f = 4 = 2^2$, Old $(4,4)$, New $(1,1)$; Fourier $r_n=1, r_w=1, h_n=1$.
     - $A=16\ (N=510)$: $m_f = 128 = 2^7$, Old $(32,64)$, New $(2,4)$; Fourier $r_n=4, r_w=1, h_n=4$.
     - $A=32\ (N=2046)$: $m_f = 1536 = 2^9\cdot 3$, Old $(96,384)$, New $(4,16)$; Fourier $r_n=16, r_w=2, h_n=16$ (odd factor $3$ is purely Old).
     - $A=64\ (N=2730)$: $m_f = 8192 = 2^{13}$, Old $(512,2048)$, New $(4,16)$; Fourier $r_n=32, r_w=8, h_n=16$ (**1-bit discrepancy $r_n/h_n = 2$** between integral new homology and integral Fourier-new Hecke order!).
     - $A=128\ (N=32766)$: $m_f = 368640 = 2^{13}\cdot 45$ ($45=3^2\cdot 5$); **2-primary reversal**: Old $(32,128)_2$ vs. New $(64,256)_2$ ($5+8=13$; odd part $45$ allocation still open; $r_n$ still unmeasured!).
     - $A=256\ (N=131070)$: $m_f = 6291456 = 2^{21}\cdot 3$.
     - $A=512\ (N=58254)$: $m_f = 10149888 = 2^{13}\cdot 1239$ ($1239 = 3\cdot 7\cdot 59$).
   - **Proved sub-bounds:** (a) On the newspace, $r_w \mid r_n \mid 2^{\omega(N)} r_w \implies v_2(r_n/r_w)\log 2 \le \omega(N)\log 2 \le \log N$ (controlling all Atkin–Lehner sign changes unconditionally); (b) For every admissible Shimura $D$, $|v_2(m_f) - v_2(\delta_D)|\log 2 \le 8\log N_k$; (c) The sign-preserving Atkin–Lehner translation kernel forces $2^{\max(0,\omega(N_k)-3)} \mid m_f$, so $v_2(m_f)$ is unbounded along subsequences with growing $\omega(N_k)$ even while trace depth stays $3$.

2. **THREE Sharp Negative Obstructions You MUST Confront Simultaneously:**
   - **Obstruction A (Level-42 Structural Separation — identical curve & odd-prime lattices, $4$ vs. $1$):** On $J_0(42)$, $H' = \frac{1}{2}F \oplus (L + 2L^\#)$ ($L = F^\perp \cap H$) is a principally polarized integral Hecke lattice realized over $\mathbb{Q}$ as $E \times C'$ with the **same level-42 newform, same optimal elliptic curve `42a1`, same Frey model `42a2`, and identical integral Hecke lattices at every odd prime**, yet projector denominator **$1$ instead of $4$**! Similarly, on $E^4$, $q_0(x)=x_1$ vs. $q_1(x)=x_1+x_2+x_3+x_4$ have isomorphic component-group maps at every prime yet polarization integers $1$ vs. $4$.
   - **Obstruction B (`W2-04` Integral Frobenius-Lift Counterfamily):** For $m = 7^k$, $T_m = \mathbb{Z}[t]/(t(t-m))$ has bad-prime support $\{7\}$, commuting Frobenius lifts $\varphi_\ell$ ($\varphi_\ell = \mathrm{id}$ for $\ell\neq 7$, $\varphi_7(t)=0$), and Euclidean norm-1 orthogonal idempotent $e = t/m$, yet denominator $m = 7^k$!
   - **Obstruction C (Classical Frey Local-Invariant Ambiguity at $N = 171798$):** The triples $(1507, 32, 1539)$ (`171798o1`, $m_f = 2^{13}\cdot 41$) and $(11, 2592, 2603)$ (`171798r1`, $m_f = 2^{14}\cdot 35$) share the **exact same conductor $N = 171798$, minimal discriminant, geometric component orders $(2,8,2,2,2)$, and Atkin–Lehner signs $(-,+,-,+,+)$**, yet differ in both $v_2(m_f)$ and odd part!

---

## Wave 3 Mega-Frontier Task (Target >90 Minutes Deep Construction / Proof)

**Core Question:** *Can one explicitly construct integral Hecke separators $s_i \in \operatorname{Ann}_{\mathbb{T}}(\ker\lambda_f)$ — or a genuinely geometric/arithmetic integral gluing operator on $X_0(N)$ — that bounds $m_f$ (or $v_2(m_f)$ and the odd part separately) independently of `abc` on an infinite subfamily of $t=2^k$, OR prove a sharp impossibility theorem explaining why bounded-complexity Hecke separators necessarily suffer excessive common valuation?*

Deliver four rigorously integrated parts:

### Part A — Explicit Integral Hecke Separators $s_i \in \operatorname{Ann}_{\mathbb{T}}(\ker\lambda_f)$ on $t = 2^k$
1. Since $m_f = r_f$, any $s \in \mathbb{T}(N)$ satisfying $s(\ker\lambda_f) = 0$ on $S_2(\Gamma_0(N))$ satisfies $m_f \mid \lambda_f(s)$. Construct explicit families of integral separators $s_i \in \mathbb{T}$ combining:
   - Degeneracy / trace / Atkin–Lehner / old-annihilating operators separating $S_{\mathrm{new}}$ from $S_{\mathrm{old}}$;
   - Same-sign newform annihilators (explicitly controlling the $r_w$ factor and testing the exact $A=32, 64, 128, 512$ signed newforms!);
   - Explicit Sturm-bounded Hecke polynomials $P(T_{\ell_1},\dots,T_{\ell_r})$ in small good primes $\ell \nmid N_k$.
2. Compute exact $g = \gcd_i |\lambda_f(s_i)|$ and compare directly against $m_f$ across **$N = 42, 510, 2046, 2730, 32766$** (and test against $N = 58254$ where odd part $= 1239 = 3\cdot 7\cdot 59$, and against the pair `171798o1` vs. `171798r1`!).
3. **Price the $A=128$ ($N=32766$) odd part `45` and the 1-bit Fourier/homology discrepancy $r_n/h_n$:** Explain structurally why $v_2(\text{New})$ jumped from $4$ (at $A=64$) to $8$ (at $A=128$) while $v_2(\text{Old})$ dropped from $9$ to $5$, and determine whether $45 = 3^2\cdot 5$ (and $1239 = 3\cdot 7\cdot 59$ at $k=9$) comes from oldform congruences (level-raising primes $\ell \mid a_p^2 - (p+1)^2$) or newform congruences!

### Part B — Infinite-Subfamily Upper Bound OR Sharp Separator Obstruction Theorem
Attempt to prove **EITHER**:
- **(Positive Track):** On an explicitly defined infinite subfamily of $k \ge 3$ (e.g., $k=q$ prime, or $2^k\pm 1$ with controlled $\omega(N_k)$, or general $k$), prove an unconditional (independent of `abc` and $m_f$) upper bound
  $$v_2(d_1) + v_2(m_f/d_1) \le C \log_2 N_k + C_0$$
  AND derive a theorem isolating the exact remaining odd-part contribution (separating old-level-raising Ribet congruences from same-level newform congruences);
- **OR (Sharp Impossibility Track):** Prove a theorem showing that for any explicitly defined class of integral Hecke separators of bounded Sturm/degree complexity (or any purely local/Gorenstein/Frobenius-lift invariant surviving Obstructions A, B, C), the common valuation $v_p(\gcd_i \lambda_f(s_i))$ is forced to exceed $N_k^{2+\varepsilon}$ (or cannot separate $H$ from $H'$ and `171798o1` from `171798r1`), isolating the **exact missing global arithmetic invariant** of $X_0(N)$ (e.g., Arakelov intersection / Petersson norm / Faltings height / modular-symbol period lattice) that distinguishes $H$ from $H'$!

### Part C — Beyond Rational $J_0(N)$: Relative `AbcInequalityRelative.lean` & Generalized Gluing Ideal
In `statements_only/AbcInequalityRelative.lean`, $abc$ holds over arbitrary number fields $K$ with explicit relative discriminant dependence. If the hidden proof does **not** use classical rational modular parametrizations $X_0(N) \to E$, formulate the exact **algebraic/integral gluing axiom** (replacing `m_f` by a canonical splitting ideal $\mathcal{I}_{\mathrm{glue}}$ on a general integral realization over $\mathcal{O}_K$) that:
- Strictly rules out Obstruction A ($H$ vs. $H'$ at level 42), Obstruction B ($T_{7^k}$ with Frobenius lifts), and Obstruction C (`171798o1` vs. `171798r1`),
- Recovers `Axiom D` ($m_f \le C_\varepsilon N^{2+\varepsilon}$) on the rational Frey branch, AND
- Predicts the exact relative discriminant term in `AbcInequalityRelative.lean`!

### Part D — Exact Verification Script & Lean 4.34.1 Blueprint
Produce and run **BOTH**:
1. A self-contained, zero-hardcoding Python verifier `verify_w3_01_hecke_separators.py` (with `w3_01_exact_results.json`) reproducing all separator constructions, level-raising Ribet congruence factorizations for $45$ ($N=32766$) and $1239$ ($N=58254$), `171798o1` vs. `171798r1` checks, and Obstruction A/B/C tests with `assert`s enabled.
2. A compiling Lean 4.34.1 blueprint `HeckeSeparators_v3.lean` (remembering `import Mathlib` at line 1 BEFORE module docstrings, explicit binder types, and `noncomputable section` where needed!) formalizing the main structural theorem (filtration / separator divisibility / gluing separation / obstruction theorem) with ZERO `sorry` in any proved lemma.
