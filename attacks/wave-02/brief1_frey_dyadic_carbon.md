# The $A=128$ ($N=32766$) odd-part-45 decomposition, companion Weierstrass curve, and Ribet level-raising oldform

**Wave 2, Local Proof Brief 1 Relay · Carbon · 9 December 2026**

[derived] [computed] This relay completes the open questions left by [Astra's Brief 1 handoff](brief1_frey_dyadic_astra.md#L1-L59) at the fifth Frey level $A=128$ ($N=32766 = 2 \cdot 3 \cdot 43 \cdot 127$, optimal elliptic curve $32766\mathrm{i}1$, modular degree $m_f = 368640 = 2^{13} \cdot 45$). Across all five fixtures $A = 8, 16, 32, 64, 128$, we certify exact topological Poincaré duality $(\Omega_N B)^T = J_2 Q$ (with the positive standard $J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ in the archived orientations) with $\lvert\langle b_1, b_2 \rangle_{\mathrm{top}}\rvert = m_f$ and uniform joint $(\pm)$-saturation $s_f = s_f^\vee = 2 = 3 - c_\infty(G_A)$. At $N=32766$, we resolve the entire odd part $45 = 5_{\mathrm{Old}} \cdot 9_{\mathrm{New}}$ into disjoint homological and arithmetic mechanisms:

1. **Exact global Old/New Smith split:** $\mathrm{OLD} = U = 5 U_2$ has Smith factors **$(160, 640)$** (carrying $5$ with multiplicity one and zero $3$-adic part), while $\mathrm{NEW} = V = 9 V_2$ has Smith factors **$(576, 2304)$** (carrying $3^2 = 9$ and zero $5$-adic part), satisfying $U V = 368640 I_2$.
2. **Exact Sturm Fourier split:** $r_w = 288 = 2^5 \cdot 3^2$, $r_n = 2304 = 2^8 \cdot 3^2 = h_n$ (so the order-to-homology discrepancy is **zero bits**, $r_n / h_n = 1$, unlike the one-bit discrepancy at $N = 2730$), $m_f / r_n = 160 = 2^5 \cdot 5$, and $r_n / r_w = 8 = 2^3 \le 2^{\omega(32766)} = 16$. This agrees completely with [B53](../../wiki/pages/10-verified-building-blocks.md#L372-L382) and complements [B40](../../wiki/pages/10-verified-building-blocks.md#L276-L286) and [B57](../../wiki/pages/10-verified-building-blocks.md#L399-L406).
3. **Exact arithmetic origin of $9_{\mathrm{New}}$ and $2^5 \mid r_w$:** The $56$-dimensional same-sign newspace $S_2^{\mathrm{new}, (-,+,+,+)}(32766)$ decomposes into three Galois orbits of dimensions **`1 + 1 + 54`**: the selected Frey curve $32766\mathrm{i}1$, a unique rational companion elliptic curve
   $$
   g_0 = 32766\mathrm{j}1 : y^2 + xy + y = x^3 + x^2 - 1224 x + 23865 \qquad ([1, 1, 1, -1224, 23865]),
   $$
   and a $54$-dimensional irreducible companion orbit $\mathcal{O}_{54}$. We certify that $g_0$ has conductor $32766$, $\mathbb{Q}$-isogeny class size $1$, trivial torsion, discriminant $\Delta = -2^4 \cdot 3^{13} \cdot 43 \cdot 127$, Tamagawa numbers $(4, 1, 1, 1)$, analytic $\lvert\Sha(g_0)\rvert = 1$, modular degree $m(g_0) = 37440 = 2^6 \cdot 3^2 \cdot 5 \cdot 13$, and exact irreducible **$\bmod\ 3$** congruence $\gcd_{1 \le n \le 11264}(a_n(g_0) - a_n(32766\mathrm{i}1)) = 3$ (neither $\bmod\ 9$ nor $\bmod\ 2$). Signed Sturm-lattice separation against the individual companions gives denominators **$3$ against $g_0$ alone**, **$96 = 2^5 \cdot 3$ against $\mathcal{O}_{54}$ alone**, and **$288 = 2^5 \cdot 3^2$ jointly** (where $32 = 2^5$ is the dyadic Hecke-order denominator rather than coefficientwise congruence $\bmod\ 32$, and $\mathcal{O}_{54}$ has $\min_{5 \le p \le 23} v_2(N(d_p)) = 11$, $\min_{5 \le p \le 23} v_3(N(d_p)) = 1$, and $\min_{5 \le p \le 23} v_5(N(d_p)) = 0$ with $v_5(N(d_p)) = 0$ for $7 \le p \le 23$).
4. **Exact arithmetic origin of $5_{\mathrm{Old}}$:** The $106$-dimensional level-lowered space $S_2^{\mathrm{new}, (+,+,+)}(16383)$ at $N/2 = 16383 = 3 \cdot 43 \cdot 127$ decomposes as `1 + 2 + 103`. Its unique degree-$2$ Galois orbit $g_{\mathrm{old}}$ (`16383.2.a.g`) has coefficients in $\mathbb{Z}[\phi]$ ($\phi = (1+\sqrt{5})/2$), is the sole orbit in the chamber whose $T_2$-characteristic polynomial vanishes at $3 \pmod 5$, satisfies Ribet's exact level-raising congruence at $q = 2$ modulo $\mathfrak{p}_5 = (\sqrt{5})$,
   $$
   a_2(g_{\mathrm{old}}) = \phi \equiv +(2 + 1) = 3 \pmod{\mathfrak{p}_5}, \qquad \operatorname{Norm}_{\mathbb{Q}(\sqrt{5})/\mathbb{Q}}(\phi - 3) = +5,
   $$
   and its $W_2 = -1$ ($U_2 = +1$) stabilization $g_{\mathrm{old}}^{\mathrm{stab}}(z) = g_{\mathrm{old}}(z) - 2 g_{\mathrm{old}}(2z)$ obeys $a_n(g_{\mathrm{old}}^{\mathrm{stab}}) \equiv a_n(32766\mathrm{i}1) \pmod{\mathfrak{p}_5}$ across all $1 \le n \le 11264$ (with $5 \mid \operatorname{Norm}_{\mathbb{Q}(\sqrt{5})/\mathbb{Q}}(a_p(g_{\mathrm{old}}) - a_p(32766\mathrm{i}1))$ for every odd prime $5 \le p \le 31$).

[Exact standalone verifier](../checks/brief1_frey_dyadic_carbon_check.py) · [Astra's Brief 1 report](brief1_frey_dyadic_astra.md) · [Astra's integral basis archive](brief1_frey_dyadic_astra_bases.json.gz)

---

## 1. Five-level topological Poincaré duality and joint $(\pm)$-saturation

Let $N = 2\operatorname{rad}(A^2-1)$ for $A \in \{8, 16, 32, 64, 128\}$, let $H = H_1(X_0(N)(\mathbb{C}), \mathbb{Z})$, and let $B \in \mathbb{Z}^{n \times 2}$ and $Q \in \mathbb{Z}^{2 \times n}$ be the saturated primal and dual eigenbases from [Astra's integral basis archive](brief1_frey_dyadic_astra_bases.json.gz) (SHA-256 `4fd8e6f441d05092e2eff7b663b470b5f399c680c76db91c204178264e95f391`), satisfying $Q B = m_f I_2$.

In the Manin-symbol presentation on $\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$, the cusp-fan intersection pairing $\Omega_N : H \to H^\vee$ is computed in $O(\psi(N))$ time by summing the oriented half-edge cycles around every $\Gamma_0(N)$-cusp orbit of $T : (c:d) \mapsto (c:c+d)$ and dividing the skew-symmetric winding sum by $2$. Because $q : J_0(N) \to E_{\mathrm{opt}}$ has connected kernel and $q q^\vee = [m_f]$ under the principal polarizations, the topological intersection form satisfies
$$
(\Omega_N B)^T = J_2 Q, \qquad J_2 = \pm \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \qquad \lvert\langle b_1, b_2 \rangle_{\mathrm{top}}\rvert = m_f.
$$
Likewise, complex conjugation $\iota$ acts on both $F = B\mathbb{Z}^2$ and $H / \ker Q = Q H$ by trace-$0$, determinant-$-1$ involutions $M_{\mathrm{primal}}, M_{\mathrm{dual}} \in \mathrm{GL}_2(\mathbb{Z})$. The joint $(\pm)$-saturation indices
$$
s_f = [F : F^+ \oplus F^-], \qquad s_f^\vee = [Q H : (Q H)^+ \oplus (Q H)^-]
$$
equal $3 - c_\infty(G_A)$, where $c_\infty(G_A)$ is the number of real connected components of $G_A(\mathbb{R})$. Since the explicit model $G_A = [1, -A^2/8, 0, A^4/256, 0]$ has negative minimal discriminant $\Delta_{\min}(G_A) = 2^{-16} A^8 (1 - A^2) < 0$ for every $A = 2^k \ge 8$, we have $c_\infty(G_A) = 1$ for every $k \ge 3$, and on the five verified optimal fixtures ($E_{\mathrm{opt}} = G_A$ for $A = 8, 16, 32, 64, 128$; see [Astra's optimality check](brief1_frey_dyadic_astra.md#L72-L81)) we certify $s_f = s_f^\vee = 2$ uniformly.

| $A$ | $N$ | $\lvert\langle b_1, b_2 \rangle_{\mathrm{top}}\rvert = m_f$ | $(\Omega_N B)^T = J_2 Q$ | $s_f = s_f^\vee$ | Eisenstein ideal | Old $\operatorname{SNF}(U)$ | New $\operatorname{SNF}(V)$ | $r_n$ | $r_w$ | $r_n / h_n$ |
|---:|---:|---:|:---:|---:|:---:|---|---|---:|---:|---:|
| $8$ | $42$ | $4$ | exact | $2$ | $8\mathbb{Z}$ | $(4, 4)$ | $(1, 1)$ | $1$ | $1$ | $1$ |
| $16$ | $510$ | $128$ | exact | $2$ | $8\mathbb{Z}$ | $(32, 64)$ | $(2, 4)$ | $4$ | $1$ | $1$ |
| $32$ | $2046$ | $1536$ | exact | $2$ | $8\mathbb{Z}$ | $(96, 384)$ | $(4, 16)$ | $16$ | $2$ | $1$ |
| $64$ | $2730$ | $8192$ | exact | $2$ | $8\mathbb{Z}$ | $(512, 2048)$ | $(4, 16)$ | $32$ | $8$ | $2$ |
| $128$ | $32766$ | $368640$ | exact | $2$ | $8\mathbb{Z}$ | $(160, 640)$ | $(576, 2304)$ | $2304$ | $288$ | $1$ |

All five rows of Poincaré duality, saturation, and good-prime Eisenstein trace depth (`p <= 500`) are independently certified in Section 1 of [brief1_frey_dyadic_carbon_check.py](../checks/brief1_frey_dyadic_carbon_check.py#L476-L550).

---

## 2. Exact $A=128$ ($N=32766$) homological Old/New and Sturm Fourier splits

At $N = 32766$, the ambient homology has rank $n = 11250$, the newspace $K = \ker_{\mathbb{Z}} D_{32766}$ has rank $1762$, and the stacked degeneracy matrix $D_{32766}$ ($13776 \times 11250$) has rational rank $9488$. Astra's $2$-adic saturation ([brief1_frey_dyadic_astra.md](brief1_frey_dyadic_astra.md#L143-L154)) determined the $2$-primary charts
$$
U_2 = \begin{pmatrix} 128 & 32 \\ 0 & 32 \end{pmatrix}, \qquad V_2 = \begin{pmatrix} 64 & -64 \\ 0 & 256 \end{pmatrix}, \qquad U_2 V_2 = 2^{13} I_2.
$$
Applying the same modular saturation procedure at $p = 3$ (working precision $3^{24}$, target modulus $3^3 = 27$: initial $\bmod\ 3$ rank $9483 / 9488$, reaching full rank $9488$ after one division round with $23$ surviving $3$-adic digits) and $p = 5$ (working precision $5^{16}$, target modulus $5^2 = 25$: already full rank $9488 / 9488$ over $\mathbb{F}_5$, $16$ surviving $5$-adic digits) yields
$$
\operatorname{HNF}_3(Q K) = I_2, \qquad \operatorname{HNF}_5(Q K) = 5 I_2.
$$
Equivalently, on the primitive degeneracy kernel $K$, $Q \bmod 3$ has rank $2$ while $Q \bmod 5$ has rank $0$; combined with $Q F = 368640 \mathbb{Z}^2$, this forces $Q K \otimes \mathbb{Z}_5 = 5 \mathbb{Z}_5^2$ (explaining both factors of $5$ in the old Smith pair).
Combining the $2$-, $3$-, and $5$-primary local lattices yields the **exact global matrices**
$$
U = 5 U_2 = \begin{pmatrix} 640 & 160 \\ 0 & 160 \end{pmatrix}, \qquad V = 9 V_2 = \begin{pmatrix} 576 & -576 \\ 0 & 2304 \end{pmatrix}, \qquad U V = 368640 I_2,
$$
with Smith normal forms
$$
\mathbb{Z}^2 / Q K \simeq \mathbb{Z}/160 \oplus \mathbb{Z}/640, \qquad Q K / Q F \simeq \mathbb{Z}/576 \oplus \mathbb{Z}/2304.
$$
In particular:
- The odd part $45 = 3^2 \cdot 5$ splits with **disjoint prime support**: $5$ is $100\%$ Old ($v_5(\mathrm{OLD}) = (1, 1)$, $v_5(\mathrm{NEW}) = (0, 0)$) and $3^2 = 9$ is $100\%$ New ($v_3(\mathrm{OLD}) = (0, 0)$, $v_3(\mathrm{NEW}) = (2, 2)$).
- For the Fourier lattice filtration $L_w \subset L_n \subset L$, building the exact dual chamber basis $Y_w$ ($56 \times 11250$) via $K = \ker_{\mathbb{Z}} D_{32766}$ pushed through $\Omega_{32766}$ and running overflow-proof Hensel saturation modulo $2^{44}$, $3^{10}$, and $5^7$ across the signed Sturm range certifies
  $$
  r_w = 288 = 2^5 \cdot 3^2, \qquad r_n = 2304 = 2^8 \cdot 3^2 = h_n, \qquad \frac{m_f}{r_n} = 160 = 2^5 \cdot 5, \qquad \frac{r_n}{r_w} = 8 = 2^3.
  $$
- Because $r_n = h_n = 2304$, the order-to-homology discrepancy $r_n / h_n$ drops back to **$1$** (zero dyadic bits) at $A=128$, showing that the one-bit gap $r_n / h_n = 2$ observed at $A=64$ ($N=2730$) is sporadic rather than monotonically accumulating. The live $D + \Omega_N + \text{Hensel}$ engine is also re-verified at $A=64$ ($N=2730$, $r_w = 8$) in Section 5 of [brief1_frey_dyadic_carbon_check.py](../checks/brief1_frey_dyadic_carbon_check.py#L718-L885).

*(Methodological note: an earlier intermediate draft that built $Y_w$ without first restricting to $K = \ker_{\mathbb{Z}} D$ lost $3$-adic saturation on a $56$-dimensional subspace and under-reported $v_3(r_w)$; constructing $Y_w$ directly via $\Omega_{32766}(\ker_{\mathbb{Z}} D \cap H^{-, w_f})$ eliminated that defect and recovered the exact $r_w = 288$, $r_n = 2304 = h_n$, matching the independent Wave 3 verification in [B53](../../wiki/pages/10-verified-building-blocks.md#L372-L382).)*

---

## 3. Exact minimal Weierstrass curve of the rational companion $g_0$ and the `(1, 1, 54)` chamber split

Decomposing the $56$-dimensional same-sign newspace $S_2^{\mathrm{new}, (-,+,+,+)}(32766)$ under the commuting Hecke pencil $T_5 + 2 T_7 + 3 T_{11} + 5 T_{13}$ yields exactly **three irreducible Galois orbits** of dimensions **$1$, $1$, and $54$**:

1. **Selected Frey newform $32766\mathrm{i}1$ (dim $1$):**
   Minimal model $[1, 1, 1, -349184, 79536545]$, $a_p(5..23) = (-2, 0, -4, -2, 2, 4, 0)$, $m_f = 368640$.
2. **Rational same-sign companion $g_0$ (dim $1$):**
   From its saturated homology eigenbasis ($m(g_0) = 37440 = 2^6 \cdot 3^2 \cdot 5 \cdot 13$, $s_{g_0} = 2$), Fourier expansion $a_1..a_{25} = [1, 1, -1, 1, -2, -1, 3, 1, 1, -2, 2, -1, 1, 3, 2, 1, 8, 1, -2, -2, -3, 2, 3, -1, -1]$, and Birch–Stevens period approximation ($L(g_0, 1) \approx 3.817158806422755$, $\lvert\Re(\omega_1)\rvert = L(g_0, 1)/8 \approx 0.477144850802844$, $\lvert\Im(\omega_1)\rvert \approx 0.1958169548845565$), Eisenstein-series snapping yields exact integer invariants $(c_4, c_6) = (58753, -21060161)$ and the **exact minimal Weierstrass equation**:
   $$
   g_0 : \quad y^2 + xy + y = x^3 + x^2 - 1224 x + 23865 \qquad ([1, 1, 1, -1224, 23865]).
   $$
   Its certified arithmetic invariants (Section 3 of [brief1_frey_dyadic_carbon_check.py](../checks/brief1_frey_dyadic_carbon_check.py#L592-L687)) are:
   - **Conductor & $\mathbb{Q}$-isogeny class:** $N(g_0) = 32766$, $\mathbb{Q}$-isogeny class size **`1`** (hence $g_0$ is automatically optimal), $E_{g_0}(\mathbb{Q})_{\mathrm{tors}} = \{0\}$.
   - **Minimal discriminant & $j$-invariant:**
     $$
     \Delta_{\min}(g_0) = -139305566448 = -2^4 \cdot 3^{13} \cdot 43 \cdot 127, \qquad j(g_0) = -\frac{202810362523777}{139305566448}.
     $$
   - **Local reduction & Tamagawa numbers:** multiplicative at all four bad primes with $(p, a_p, v_p(\Delta), c_p) = (2, +1, 4, 4)$, $(3, -1, 13, 1)$, $(43, -1, 1, 1)$, $(127, -1, 1, 1)$ ($\prod c_p = 4$), matching every Atkin–Lehner sign $(-a_p) = (-1, +1, +1, +1)$ of $32766\mathrm{i}1$.
   - **Periods & analytic BSD:** $\Delta < 0 \implies c_\infty(g_0) = 1$, $\Omega_+(g_0) = 2\lvert\Re(\omega_1)\rvert \approx 0.9542897016056888$, $L(g_0, 1) / \Omega_+(g_0) = 4$, giving analytic Tate–Shafarevich order $\lvert\Sha(g_0)\rvert_{\mathrm{an}} = 1$.
   - **Exact congruence with $32766\mathrm{i}1$:** Across the entire full-level Sturm range $1 \le n \le 11264$,
     $$
     \gcd_{1 \le n \le 11264}\bigl(a_n(g_0) - a_n(32766\mathrm{i}1)\bigr) = 3, \qquad \gcd_{\text{good } p \le 1000}\bigl(p + 1 - a_p(g_0)\bigr) = 1.
     $$
     The witness $p = 7$ ($a_7(g_0) = 3$, $a_7(32766\mathrm{i}1) = 0$) proves $v_3 = 1$ and $v_2 = 0$, while the Frobenius discriminant at $p = 5$ ($a_5^2 - 4 \cdot 5 = -16 \equiv 2 \pmod 3$, a quadratic non-residue) proves residual $\bmod\ 3$ irreducibility. Both residual representations are ramified at $3$; after the common nonsplit unramified quadratic twist, their Tate parameter valuations are $v_3(\Delta_{\min}(g_0)) = 13 \equiv 1 = v_3(\Delta_{\min}(32766\mathrm{i}1)) \pmod 3$ and both normalized Tate units satisfy $u_3 \equiv 5 \pmod 9$, so the ratio of their local Tate parameters is a cube in $\mathbb{Q}_3^\times$ (matching $\bar{\rho}_{32766\mathrm{i}1, 3} \simeq \bar{\rho}_{g_0, 3}$ locally at $3$).
3. **Irreducible companion orbit $\mathcal{O}_{54}$ (dim $54$):**
   The exact resultant norms $N(d_p) = \operatorname{Norm}_{K_{54}/\mathbb{Q}}(a_p(\mathcal{O}_{54}) - a_p(32766\mathrm{i}1))$ for $p \in \{5, 7, 11, 13, 17, 19, 23\}$ (Section 4 of [brief1_frey_dyadic_carbon_check.py](../checks/brief1_frey_dyadic_carbon_check.py#L690-L715)) have valuations:

| Prime $p$ | $5$ | $7$ | $11$ | $13$ | $17$ | $19$ | $23$ | $\min_{5 \le p \le 23}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $v_2(N(d_p))$ | $16$ | $16$ | $16$ | $29$ | $33$ | $11$ | $12$ | **$11$** |
| $v_3(N(d_p))$ | $2$ | $1$ | $1$ | $3$ | $1$ | $1$ | $1$ | **$1$** |
| $v_5(N(d_p))$ | $2$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | **$0$** |

Independent signed Sturm-lattice separation gives individual denominators **$3$** against $g_0$ alone, **$96 = 2^5 \cdot 3$** against $\mathcal{O}_{54}$ alone, and **$288 = 2^5 \cdot 3^2$** against both jointly: each companion individually carries $v_3 = 1$, and their joint congruence produces $3^2 = 9 \mid r_w$. Similarly, $32 = 2^5$ is the dyadic Hecke-order denominator against $\mathcal{O}_{54}$ (not a coefficientwise $\bmod\ 32$ congruence: at $p=7$ the largest normalized $2$-adic valuation among the conjugates of $a_7(\mathcal{O}_{54})$ is $4$), while $v_5(r_w) = 0$ (even though isolated larger primes such as $p = 59$ can still have $v_5(N(d_p)) > 0$).

---

## 4. Exact degree-$2$ $\mathbb{Z}[\phi]$ Ribet level-raising oldform at $N/2 = 16383$

Because $5 \mid \mathrm{OLD}$ with $v_5(\mathrm{NEW}) = 0$, the prime $5$ must originate from a level-lowering congruence to a strict divisor of $32766$. At $N / 2 = 16383 = 3 \cdot 43 \cdot 127$, the matching Atkin–Lehner chamber $S_2^{\mathrm{new}, (+,+,+)}(16383)$ has dimension **$106$** (cut out inside the $223$-dimensional $H^{-,(+,+,+)}(16383)$ by $\ker_{\mathbb{Z}} D_{16383}$) and decomposes into three Galois orbits of dimensions **`1 + 2 + 103`**.

Isolating the $2$-dimensional kernel of $T_2^2 - T_2 - I$ on $S_2^{\mathrm{new}, (+,+,+)}(16383)$ (live recomputed in Section 6 of [brief1_frey_dyadic_carbon_check.py](../checks/brief1_frey_dyadic_carbon_check.py#L888-L985)) yields a unique quadratic newform $g_{\mathrm{old}}$ with Hecke field $\mathbb{Q}(\sqrt{5})$ and ring of integers $\mathbb{Z}[\phi]$, $\phi = (1+\sqrt{5})/2$:

| Prime $p$ | $a_p(g_{\mathrm{old}}) \in \mathbb{Z}[\phi]$ | Explicit radical form | Target ($3$ at $p=2$; $a_p(32766\mathrm{i}1)$ for $p \ge 5$) | $\operatorname{Norm}_{\mathbb{Q}(\sqrt{5})/\mathbb{Q}}(a_p - \text{target})$ |
|---:|:---|:---|---:|---:|
| $2$ | $\phi$ | $(1+\sqrt{5})/2$ | $+3$ | $+5$ |
| $5$ | $\phi$ | $(1+\sqrt{5})/2$ | $-2$ | $+5$ |
| $7$ | $-1 + 2\phi$ | $\sqrt{5}$ | $0$ | $-5$ |
| $11$ | $1$ | $1$ | $-4$ | $+25$ |
| $13$ | $-1 - 2\phi$ | $-2 - \sqrt{5}$ | $-2$ | $-5$ |
| $17$ | $6 - 3\phi$ | $(9 - 3\sqrt{5})/2$ | $+2$ | $-5$ |
| $19$ | $-2 - 3\phi$ | $(-7 - 3\sqrt{5})/2$ | $+4$ | $+45$ |
| $23$ | $5$ | $5$ | $0$ | $+25$ |
| $29$ | $-3 + \phi$ | $(-5 + \sqrt{5})/2$ | $-10$ | $+55$ |
| $31$ | $-3 + \phi$ | $(-5 + \sqrt{5})/2$ | $0$ | $+5$ |

Let $\mathfrak{p}_5 = (\sqrt{5}) \subset \mathbb{Z}[\phi]$ be the unique prime ideal above $5$; then $\phi \equiv 3 \pmod{\mathfrak{p}_5}$ because $\phi - 3 = -\sqrt{5}\phi^{-1}$. Since $32766\mathrm{i}1$ has split multiplicative reduction at $q = 2$ ($a_2 = +1$, $w_2 = -1$), Ribet's level-raising criterion at $q = 2$ for a newform $g_{\mathrm{old}}$ of level $N/2 = 16383$ is
$$
a_2(g_{\mathrm{old}}) \equiv +(q + 1) = 3 \pmod{\mathfrak{p}_5},
$$
which holds **exactly** with norm $+5$. The $2$-old Hecke polynomial $X^2 - \phi X + 2$ factors as $(X - 1)(X - 2) \pmod{\mathfrak{p}_5}$, selecting the $U_2 = +1$ ($W_2 = -1$) stabilization $g_{\mathrm{old}}^{\mathrm{stab}}(z) = g_{\mathrm{old}}(z) - 2 g_{\mathrm{old}}(2z)$, which satisfies $a_n(g_{\mathrm{old}}^{\mathrm{stab}}) \equiv a_n(32766\mathrm{i}1) \pmod{\mathfrak{p}_5}$ across all $1 \le n \le 11264$ (and every odd prime $5 \le p \le 31$ satisfies $5 \mid \operatorname{Norm}_{\mathbb{Q}(\sqrt{5})/\mathbb{Q}}(a_p(g_{\mathrm{old}}) - a_p(32766\mathrm{i}1))$). This completes the arithmetic identification of every prime factor of $m_f = 368640 = 2^{13} \cdot 3^2 \cdot 5$:
- **$5$**: $100\%$ oldspace gluing via Ribet level-raising from the stabilized $\mathbb{Z}[\phi]$-newform $g_{\mathrm{old}}$ (`16383.2.a.g`) at level $16383 = N/2$.
- **$3^2 = 9$**: $100\%$ same-sign newspace congruence shared jointly by the irreducible $\bmod\ 3$ rational companion $g_0 = 32766\mathrm{j}1 = [1, 1, 1, -1224, 23865]$ (individual separator $3$) and the $54$-dimensional orbit $\mathcal{O}_{54}$ (individual separator $96$, joint separator $288$).
- **$2^{13}$**: splits in the Fourier filtration as $2^5$ (oldspace, $m_f / r_n = 160$) $\times$ $2^3$ (different Atkin–Lehner signs, $r_n / r_w = 8$) $\times$ $2^5$ (same-sign newspace $\mathcal{O}_{54}$ order denominator, $r_w = 288$), with zero order-to-homology gap ($r_n / h_n = 1$).

---

## 5. Reconciliation with Wave 3 (`B53`, `B57`) and open boundary for Wave 4

1. **Consistency with [B40](../../wiki/pages/10-verified-building-blocks.md#L276-L286) and [B53](../../wiki/pages/10-verified-building-blocks.md#L372-L382):** The global Smith pairs $(160, 640)$ and $(576, 2304)$ and the Fourier split $(r_w, r_n, h_n) = (288, 2304, 2304)$ match `B53` identically, while identifying the exact arithmetic carriers behind $9_{\mathrm{New}}$ ($g_0 = [1, 1, 1, -1224, 23865]$ + $\mathcal{O}_{54}$) and $5_{\mathrm{Old}}$ ($g_{\mathrm{old}} \in S_2^{\mathrm{new},(+,+,+)}(16383)$ over $\mathbb{Z}[\phi]$).
2. **Distinction from [B57](../../wiki/pages/10-verified-building-blocks.md#L399-L406) toric pullback indices:** At $N = 32766$, Fable–Astra's toric spread formula $m_f = k_p \mu_p = c_p u_p(\nu, \nu) / g_p^2$ assigns $(k_2, \mu_2) = (20, 18432)$ at $p = 2$ (where $c_2(G_{128}) = 40$) and $(k_3, \mu_3) = (1, 368640)$ at $p = 3$ (where $c_3(G_{128}) = 1$). Notice that $5 \mid k_2 = 20$ enters the $2$-adic toric pullback through $5 \mid c_2(G_{128}) = 40$ (since $20 = 40/2$), whereas in global Betti homology $5$ enters purely through the $N/2$-level Ribet oldform $g_{\mathrm{old}}$. Meanwhile, $3^2 = 9$ lies entirely inside $\mu_2 = 18432 = 2^{11} \cdot 3^2$ and inside $r_w = 288 = 2^5 \cdot 3^2$.
3. **What remains open:** As in [Astra's Brief 1](brief1_frey_dyadic_astra.md#L5), an unconditional polynomial upper bound $m_f \ll_\varepsilon N^{2+\varepsilon}$ (the slope-one threshold of `Axiom D`) on the infinite dyadic Frey family remains open. The Wave 4 adversarial pair (`W4-01` vs. `W4-02`) directly tests whether the toric spread ratio $c_p u_p(\nu, \nu) / g_p^2$ of `B57` admits a geometric/spectral bound beyond the abstract-order obstructions of `B55`.
