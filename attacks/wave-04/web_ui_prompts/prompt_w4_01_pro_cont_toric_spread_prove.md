# Stage-B Wave 4 · Pro Continuation (`W4-01`, Turn 3 in `W3-01` thread — PROVE TRACK): Bounding the Toric Spread Ratio $m = c_p u(\nu,\nu)/g^2$ via Supersingular Graph Geometry & Relative Number-Field Lifting

**Operating Context & Filter Rule:** Continue directly from your verified Wave 3 return (`W3-01`, `141m 24s` — independently audited and certified by Carbon in `11.6s`!): optimal separator GCD theorem via Nakayama; exact splits $r_w(32766)=288, r_n(32766)=2304=h_n, 45=5_{\mathrm{Old}}\cdot 9_{\mathrm{New}}$ and $r_w(58254)=472, 1239=21_{\mathrm{Old}}\cdot 59_{\mathrm{New}}$; level-42 good-prime obstruction (`den = 8` vs. `4`, where Carbon pinpointed **$U_3$ alone cuts $8\to 4$** via $3T_1-T_3-T_9-T_{27}=4e_f$ and $\mathbb{Z}[U_2,U_3]=\mathbb{T}(42)$ with index 1!); and your Chebyshev–Lucas single-orbit no-go $\operatorname{den}(e_f)=\exp(\Theta(B/\log B))$. Strictly follow the **Pure-Mathematical Filter Rule**: only mathematical proofs, exact computations, explicit counterexamples, and proved obstructions count.

---

## Major Cross-Family Breakthroughs Since `W3-01` (Fable + Astra + Carbon Verified!)

Three independent cross-family results have completely reframed Front 2 (`Axiom D` $\iff m_f \le C_\varepsilon N^{2+\varepsilon}$):

1. **Both Abstract Hecke-Order Bundles Are Now DEAD:**
   - Fable's `Theorem 2.3` (star orders: $\exp((2+o(1))\sqrt{B})$) AND your even stronger `W3-01` Chebyshev–Lucas order ($\exp(\Theta(B/\log B))$) prove that **Weil purity + Sturm generation + multiplicativity + Gorenstein duality** STILL allow super-polynomial projector denominators!
   - Meanwhile, on level 42, Fable + Astra proved that **the multiplier ring $\mathcal{O}(M) = T_{\mathbb{Q}} \cap \operatorname{End}_{\mathbb{Z}}(M)$** separates $H = H_1(X_0(42),\mathbb{Z})$ (index `1`, $\operatorname{den}=4$) from Brief #1's $H' = \frac12 F \oplus (L+2L^\#)$ (index `8`, $\operatorname{den}=1$).
   - And `W3-04` + Carbon proved that $T_{7^k} = \mathbb{Z}[t]/(t(t-7^k))$ occurs literally as $\operatorname{End}_{\overline{\mathbb{Q}}}(\operatorname{Jac}(C_{7^k}))$ for a smooth projective genus-2 curve $C_{7^k}$, **whose minimal unmarked field of definition $F_0$ MUST satisfy $2\cdot 7^k \mid [F_0:\mathbb{Q}]$!**

2. **THE NEW ARBITRARY-NUMBER-FIELD CARRIER (`Fable Theorem 2.4` + Astra All-20 Composite Table):**
   At any multiplicative bad prime $p \mid N$ of an optimal elliptic quotient $q: J_0(N) \to E_{\mathrm{opt}}$ (with toric character lattice $\mathsf{X}_J$, monodromy pairing $u_J$, component order $c_p = |\Phi_p(E_{\mathrm{opt}})|$, primitive pullback $i(y) = k_p \nu \in \mathsf{X}_J$, and integral gcd $g_p = g(\nu) = \gcd_{z\in \mathsf{X}_J} u_J(\nu, z)$), Raynaud uniformization gives $\kappa_p = 1$, $k_p = c_p / g_p$, and the **EXACT toric spread-ratio identity**:
   $$m_f = k_p \mu_p = \frac{c_p\, u(\nu, \nu)}{g_p^2}, \qquad \mu_p := \frac{u(\nu, \nu)}{g_p}.$$
   Astra independently verified this on all 15 prime-level curves AND computed **ALL 20 bad places of our 5 composite Frey levels** ($N = 42, 510, 2046, 2730, 32766$):
   - $N=42$: $p=2\ (V=4, c_2=8, u=8, g=4, k=2, \mu=2, m=4)$; $p=3\ (V=4, c_3=2, u=2, g=1, k=2, \mu=2, m=4)$; $p=7\ (c_7=1, k=1, \mu=4)$.
   - $N=510$: $p=2\ (V=36, c_2=16, u=8, g=1, k=16, \mu=8, m=128)$; $p=3\ (V=56, c_3=1, u=128, g=1, k=1, \mu=128, m=128)$; $p=5,17\ (k=1,\mu=128)$.
   - $N=2046$: $p=2\ (V=128, c_2=24, u=256, g=2, k=12, \mu=128, m=1536)$; $p=3\ (V=192, c_3=1, u=1536, g=1, k=1, \mu=1536, m=1536)$.
   - $N=2730$: $p=2\ (V=224, c_2=32, u=256, g=1, k=32, \mu=256, m=8192)$; $p=3\ (V=336, c_3=2, u=4096, g=1, k=2, \mu=4096, m=8192)$.
   - **$N=32766$: $p=2\ (V=1880, c_2=40, u=36864, g=2, k=20, \mu=18432, m=368640)$; $p=3\ (V=2816, c_3=1, u=368640, g=1, k=1, \mu=368640, m=368640)$!!**
   *(LOOK AT THAT: at $p=2$ on $N=510, 2046, 2730, 32766$, the primitive spread $u(\nu,\nu)$ is TINY compared to $m_f$ — at $N=510$ it is only $8$ vs $128$, at $N=2730$ only $256$ vs $8192$, at $N=32766$ only $36864$ vs $368640$ — because $k_2 = c_2/g_2$ absorbs a factor of $16, 12, 32, 20$!!)*

---

## Wave 4 Mega-Frontier Task — PROVE TRACK (Target >90 Minutes Deep Construction / Proof)

**Core Question:** *Working directly on the **actual geometric supersingular / Brandt / monodromy graphs** of $X_0(N)$ and Shimura curves $X_0^D(N/D)$ — where abstract Chebyshev–Lucas and star orders do NOT live! — can we prove a genuine geometric upper bound on the toric spread ratio $m_f = c_p u(\nu,\nu)/g_p^2$ (or separate $k_p = c_p/g_p$ from $u(\nu,\nu)/g_p$) on an infinite Frey subfamily, AND connect it to the bad-prime $U_p$-cut mechanism (`U_3` at level 42) and relative number fields (`AbcInequalityRelative.lean`)?*

Deliver four rigorously integrated parts:

### Part A — Anatomy of $u(\nu,\nu)$, $g_p$, and $k_p = c_p/g_p$ on Actual Supersingular Graphs
1. Explain **structurally** why at $p=2$ in Astra's table above, $u_2(\nu,\nu)$ drops from $m_f$ by factors of $2, 16, 6, 32, 10$ ($8, 8, 256, 256, 36864$ for $N=42, 510, 2046, 2730, 32766$), while at $p=3$ we get $u_3(\nu,\nu) = m_f$ whenever $c_3 = 1$:
   - Compute the **exact supersingular vector $\nu$** (its $\ell_\infty$ norm, $\ell_2$ norm, support size, vertex-weight distribution, and gcd $g_p$!) at $p = 2, 3$ for $N = 42, 510, 2046, 2730, 32766$, AND extend the exact computation to **$N = 58254$ ($k = 9$, odd part $1239 = 21_{\mathrm{Old}}\cdot 59_{\mathrm{New}}$)** and **$N = 171798$ (`171798o1` vs `171798r1`)**!
   - Also compute the **exact Shimura-curve supersingular / dual-graph spread ratio** $\delta_D = c_p u_D(\nu_D, \nu_D)/g_{D,p}^2$ for $D = 6, 10, 14, \dots$ on $N = 42, 510, 2046, 2730$: does stripping bad primes to a Shimura curve $X_0^D(N/D)$ make $u_D(\nu_D,\nu_D)$ **drastically smaller** (e.g., $O(V_D^{1+\varepsilon})$)?!
2. Connect the **level-42 bad-prime $U_3$-cut** (`3T_1 - T_3 - T_9 - T_{27} = 4e_f`, $\mathbb{Z}[U_2,U_3] = \mathbb{T}(42)$) directly to the supersingular graph at $p = 3$ (and $p = 2$): WHY does $U_3$ (the Atkin–Lehner / Frobenius involution on the supersingular graph at $3$!) cut the good-prime denominator $8 \to 4$? Does an explicit polynomial in $\{U_p : p \mid N\}$ + small $T_\ell$ bound $g_p$ or $u(\nu,\nu)$ at higher levels?

### Part B — Positive Bound Attack on $u(\nu,\nu)/g_p^2$ (Independent of `abc`!)
Notice the critical target: since $V_p = \text{mass} \asymp N^{1+o(1)}$, proving `Axiom D` ($m_f \le C_\varepsilon N^{2+\varepsilon}$) is **EXACTLY EQUIVALENT** (Fable Prop 2.5!) to proving
$$u_p(\nu, \nu) \le C_\varepsilon \, \frac{g_p^2}{c_p} \, N^{2+\varepsilon} \qquad \left(\text{RMS entry size } \sqrt{\frac{u_p(\nu,\nu)}{V_p}} \le C_\varepsilon \frac{g_p}{\sqrt{c_p}} N^{1/2 + \varepsilon}\right)!$$
Attempt to prove **as strong an unconditional upper bound as possible** (independent of `abc`!) on $u_p(\nu,\nu)$ or $c_p u_p(\nu,\nu)/g_p^2$ on an infinite subfamily of $t = 2^k$ (or on a Shimura curve $X_0^D(N/D)$!) by combining:
- Exact Eichler–Brandt geometry / Ramanujan spectral gap of $T_\ell$ on the supersingular graph $\mathcal{G}_p(N/p)$;
- Hadamard / Siegel / Minkowski / second-moment (`isSpread_of_second_moment`) bounds on the **primitive** integer eigenvector $\nu$ (remember: a random or generic unit vector has $\ell_2^2 \asymp V_p \asymp N$, which would give $m_f \asymp N$! What forces a *primitive integer* eigenvector $\nu$ of an integer Brandt matrix $B_\ell$ to have small norm $u(\nu,\nu) \le N^{2+\varepsilon}$ rather than exponential $e^{c\sqrt{N}}$?!);
- Or, if you prove an **exact geometric relation** equating $u_p(\nu,\nu)/g_p^2$ to an analytic / Arakelov / Petersson quantity (e.g., $L(1, \mathrm{Sym}^2 f)$, Faltings height, or Gross–Zagier / Jacquet–Langlands height of a Heegner/Gross point!), derive the exact constant and compare against `AbcInequalityRationals.lean`!

### Part C — Relative Number Fields (`AbcInequalityRelative.lean`) & Field-of-Definition Coupling
Given `W3-04` + Carbon's proof that the genus-2 $T_{7^k}$ Jacobian requires minimal unmarked field of definition $2\cdot 7^k \mid [F_0:\mathbb{Q}]$, test whether coupling `Theorem 2.4`'s toric spread ratio $\mu_v = u_v(\nu,\nu)/g_v$ at a bad place $v$ of an elliptic curve $E/K$ (over an arbitrary number field $K$, e.g., via a totally definite quaternion algebra / Shimura curve over $K$ or via the field-of-definition degree bound!) yields a candidate carrier predicting the exact relative discriminant term in `statements_only/AbcInequalityRelative.lean`!

### Part D — Standalone Verification Script & Lean 4.34.1 Blueprint
**IMPORTANT PACKAGING NOTE:** Do **NOT** wrap your deliverables in a `.zip` file (enterprise Chrome blocks `.zip` downloads!). Deliver clean individual downloadable files (AND include key code/tables clearly in your Markdown report):
1. `verify_w4_01_toric_spread.py` (with `w4_01_exact_results.json`): zero-hardcoding exact computation of $u_p(\nu,\nu), g_p, k_p, \mu_p$, entry statistics ($\|\nu\|_\infty, \text{RMS}$), $N=58254$ & $N=171798$ supersingular vectors, Shimura-curve spread ratios, and level-42 $U_3$ graph action with `assert`s enabled.
2. `ToricSpreadBound.lean`: compiling Lean 4.34.1 blueprint (`import Mathlib` at line 1 BEFORE module docstrings, `noncomputable section`, ZERO `sorry` in proved lemmas!) formalizing your toric spread-ratio / graph-eigenvector / gluing theorems.
