# Opus W16-6P4 (Strand B / Axiom Z3): `(IsLogarithmic, HasUnitMass)` against `[2g, 4g]` `DiscLe`, coordinate-free `g = 2` discs, and the missing global axiom over $\mathbb Z$

**Custody.** Prompt `attacks/wave-16/web_ui_prompts/prompt_w16_6p4_6pro_hasunitmass_polarforms_disc_duality.md` (introduced at `f7a8d9c`; 15,964 bytes, SHA-256 `88d1a79ef5041441b531288fc09e04297a21cd0e036136ee8510ebe5d9167aef`, unchanged at the freeze HEAD `4f3dced`). Statements TAR `attacks/wave-15r/statements_only.tar`: 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`; all 41 members are byte-identical to `statements_only/statements_only/`. The verifier also pins `calibration/ATLAS.md` (`03b68562…`), `tools/check_calibration_atlas.py` (`069afefe…`) and `attacks/wave-15r/private-response-archive/prompt_w15r_6p3_turn2_followup.md` (`20a0041c…`). Every archive reference is to `SharpMordellConjecture.lean`, cited by line number. No Lean was compiled. The only tools were local SymPy and mpmath, run with `uv run --offline --with sympy python3 -B`.

**Verifier.** `attacks/checks/opus_w16_hasunitmass_polarforms_disc_duality_check.py` has 11 stages, each under a 15 s alarm, plus a checkpoint/resume option and 20 `--selftest` mutation controls. Timings and digests are in §5.

Labels: **PROVED** means a complete proof is given here (List A marks any step that leans on a standard external fact), **COMPUTED** means exact or numerical output of the verifier, **REFUTED** means a counterexample is exhibited, and **OPEN** means not settled.

---

## 0. Executive verdict

1. **Genus 0 has an exact duality formula, and the whole defect comes from the archimedean place (PROVED).** Take a pair $(\mathbb P^1,\infty;\Delta)$ with $\Delta=\{z_1,\dots,z_n\}\subset\mathbb Q$ and $n\ge3$. For every $m$ with $V_m^{\rm klt}\neq0$:
$$\inf\{h:\texttt{CanonicalLe}(\infty,\Delta,m,h)\}= m\cdot\texttt{diffHeight}(\Delta)-\tfrac m2\log J_m(\widehat\Delta).$$
   - At each finite place the local supremum is exactly $m\log\operatorname{diam}_p(\Delta)$. Clusters at $p$ therefore cost nothing on either side.
   - $J_m$ is an $L^{2/m}$ extremal integral of the archimedean configuration rescaled to diameter 1.
   - Over $\mathbb F_q(t)$, where every place is non-archimedean, the same computation gives an exact equality with no defect.
2. **The converse `CanonicalLe`$_\infty\Rightarrow$`DiscLe` is REFUTED up to $O(1)$, and the size of the gap is now known exactly.**
   - **$g=0$, `SI-10`.** $h_{\rm Can,\infty}(\infty;0,a,c)=\log H-\tfrac12\log\bigl(1+\log(H/\delta)\bigr)+\theta$ with $\theta\in[-6.82,\,1.52]$, where $H=\max(|a|,|b|,|c|)$ and $\delta=\min(|a|,|b|,|c|)$ (PROVED). This supplies the matching lower bound to atlas `SI-10(a)`.
   - **$g=1$, $y^2=x^3-2x$.** $h_{\rm Can,\infty}(P_q)=w_q-\tfrac12\log\bigl(1+\lambda_\infty(q)\bigr)+O(1)$ uniformly in $q$ (PROVED; the constant is bracketed). Odd primes contribute exactly $m\lambda_p(q)$. The gap is unbounded along multiples of $(-1,1)$.
   - Both gaps are $o(h)$, so every $(1+\varepsilon)$-type statement is unaffected.
3. **On `SI-10`, `DivisorFormsAt 0 3` is equivalent to abc, in both directions up to $\varepsilon$ (PROVED).** All the arithmetic content therefore sits in one global inequality that the local predicates do not supply.
4. **Disc side, $g=2$ and the `[4, 8]` window (PROVED; one non-archimedean step uses a standard Berkovich fact, List A).** Every `IsDisc g v ι μ` witness, in any genus $g\ge1$ and for every reparametrisation $\iota$, obeys a Schwarz-type bound:
   - $|\mu|_v\le R_v(x)$, the radius of the maximal open disc around $x$ outside the minimal skeleton;
   - $\log|\mu|_\infty\le c_x$, the hyperbolic cusp constant of $C\smallsetminus\{x\}$.
   - On $y^2=x^5-x$ this gives $|\mu|_p\le1$ for all odd $p$, and $(I_2,I_4,I_6,I_{10})(F_\mu)=(-40\,r^{8},\,-80\,r^{16},\,320\,r^{24},\,-256\,r^{40})$ with $r=\mu$ (COMPUTED).
   - A single elimination identity is *not* coordinate-free: the general remainder $\rho$ has 24 monomials (COMPUTED).
   - **Why `[2g, 4g]`.** The minimal uniform window is $[2g,4g-1]$ (PROVED). The endpoint $4g$ is redundant at finite places but not at archimedean ones.
5. **The 5-point gate gives sharp separation (PROVED).**
   - The functional is additively separable over places (Gate 1 FAIL).
   - It is invariant under Galois action and complex conjugation (Gate 2 FAIL).
   - Gate 3 PASS: the concrete theorems in items 1–4.
   - Gate 4: Mason–Stothers transports to $\mathbb Z$ only through a global log-derivation on the base, which does not exist.
   - Gate 5: the minimal missing axiom is a global arithmetic Kodaira–Spencer axiom **Z5**. It is necessarily non-local, it is not valuation-linear, and on `SI-10` it is equivalent in strength to abc.

| # | Claim | Status |
|---|---|---|
| 1.1 | $\inf h=\sum_v M_v(m)$; independent of the parameter $t$; `PolarFormsLe` has the same local suprema | PROVED |
| 1.2 | $g=0$ finite places: $M_p(m)=m\log\operatorname{diam}_p$. On `SI-10` there is a unit witness at every $p$ but no single global witness | PROVED, COMPUTED |
| 1.3 | Exact formula $h_{\rm Can}=m\,\mathrm{diffHeight}-\frac m2\log J_m$; vacuous for $m\le2$ when $n=3$; uniform upper bound | PROVED |
| 1.4 | $J_m\asymp\Phi_m(\delta/H)$; ½-log-log law; consistent with atlas `SI-10(a)` | PROVED (constants COMPUTED) |
| 1.5 | $n\ge4$: blind to $p$-adic clusters; the archimedean singleton-split gap is ≥ ½ log log | PROVED; general cluster law OPEN |
| 1.6 | $g=1$: odd $p$ exact; $p=2$ bracket; archimedean ±½ log(1+λ); gap unbounded on $E(\mathbb Q)$ | PROVED (constants COMPUTED) |
| 1.7 | Normalised values are monotone under base change; wild defects $\lceil5m/4\rceil$ vs $3m/4$ and $\lceil7m/8\rceil$ vs $m/2$ for constant witnesses | PROVED (slopes from atlas `SI-01`) |
| 1.8 | Exact base-field $M_2$ on $y^2=x^3-2x$; $g=2$ `FormsLe` defect at 2 | OPEN |
| 2.1 | `IsDisc` normal form; $X^{-3}$ coefficient of $U_4$ is $-4b_1$ | PROVED, COMPUTED |
| 2.2 | $U_4U_6-U_5^2=-C_3U_6-C_2U_4-C_1x'-C_0$ and $U_5U_7-U_6^2=C_3U_8+C_2U_6+C_1U_4+C_0x'$; for smooth curves $c_1=0$ is not a degeneration | COMPUTED, PROVED |
| 2.3 | Schwarz disc bounds (archimedean cusp constant; non-archimedean maximal disc) | PROVED (List A) |
| 2.4 | $I_k(F_\mu)=\mu^{4k}I_k(f)$; values $(-40,-80,320,-256)$ for $x^5-x$ | COMPUTED |
| 2.5 | Minimal uniform window $[2g,4g-1]$; $4g$ redundant only at finite places | PROVED, COMPUTED |
| 3.1 | Dictionary against Arakelov metrics; why the exponent is $2/m$; archimedean envelope density $\asymp 1/(\lvert z\rvert^2\log(1/\lvert z\rvert))$ | PROVED |
| 3.2 | `DivisorFormsAt 0 3` on `SI-10` is equivalent to abc; conductor-blindness lemma; Axiom Z5 | PROVED |
| 4 | Gates 1, 2 FAIL; Gate 3 PASS; Gate 4 explained; Gate 5 separation | PROVED, COMPUTED |

---

## 1. Part 1: `CanonicalLe` / `PolarFormsLe` against `DiscLe`

### 1.1 Quantifier reduction

These are the literal definitions:
- `CanonicalLe` (L436–441) quantifies over **one** parameter `t` at $x$, over sections `s v` at each infinite place with `C.mass σ m (s v) t ≤ 1` (L438), and over sections `s' v` at each finite place with `IsLogarithmic` (L439).
- `IsSection` (L433–434) requires $s\cdot(dt)^{\otimes m}\in$ `C.pluriforms T m`, i.e. regular at every point outside $T$ (L423–424), and requires the value $a=s(x)\neq0$.
- `IsLogarithmic` (L413–414) reads $\forall W$, $\exists c\in W$, $\exists u$: $\omega=c\,(u^{-1}du)^{\otimes m}$. So **$u$ may depend on $W$.**
- The mass (L426–427) is $\int_{T\in\mathbb C}\sum_{t(q)=T}|s(q)|^{2/m}\,dA$. This equals $\int_{C(\mathbb C)}|\eta|^{2/m}$ for $\eta=s\,dt^m$, which is a coordinate-free density.

**Lemma 1.1 (PROVED).** Write $M_v(m)=\sup\log|a_v|_v$ over the admissible witnesses at $v$. Then $\inf\{h:\texttt{CanonicalLe}(x,T,m,h)\}=\sum_vM_v(m)$, with the convention $-\infty$ if some place admits no witness.

The proof has three steps.
- **Independence.** The witnesses are chosen independently per place, and the side condition $\{v: v(a'_v)\neq1\}$ finite is met by unit witnesses at almost every place.
- **Independence of $t$.** Replacing $t$ by $t'$ multiplies every $a_v$ by the same $(dt/dt')(x)^m\in F^\times$, and the product formula removes this factor.
- **`PolarFormsLe` (L222–228) has the same local suprema.** At finite places, every valuation ring $W$ of the function field extends to a valuation ring $O$ of $F(\!(X)\!)$ by Chevalley's theorem, and $O\cap F(C)=W$. So `IsIntegralForm` (L91–93) and `IsLogarithmic` impose the same condition. At infinite places, `HasUnitMass` (L95–97) is the same integral up to a null set.

### 1.2 Genus 0, finite places

**Theorem 1.2 (PROVED).** Take $(\mathbb P^1,\infty;\Delta)$ with $\Delta\subset F$ and a non-archimedean place $v$. Then
$$M_v(m)=m\log\operatorname{diam}_v(\Delta),\qquad\operatorname{diam}_v=\max_{i,j}|z_i-z_j|_v,$$
for every $m$ at which some $v$-witness exists.

*Lower bound.* Use $u=(z-z_i)/(z-z_j)$ with the constant $c=1\in W$ for every $W$. In $t=1/z$, $\mathrm{dlog}\,u$ has value $-(z_i-z_j)$ at $t=0$. In general, $u=\prod(z-z_k)^{n_k}$ with $\sum_k n_k=0$ gives the value $-\sum_k n_kz_k$ (COMPUTED symbolically). The form $(\mathrm{dlog}\,u)^m$ has poles only on $\Delta$, so it lies in `pluriforms`.

*Upper bound.* Use a single $W$, the Gauss valuation of $t$ after an affine normalisation that makes the $z_k$ integral with a unit difference.
- Write $s=c\,(u'/u)^m$. Gauss's lemma gives $|u'/u|_G\le1$, hence $|s|_G\le1$.
- The poles of $s$ are at $t=1/z_k$, so its denominator is $\prod(1-z_kt)^{e_k}$, which has constant term 1. Hence $|s(0)|\le|s|_G\le1$.
- Undoing the normalisation gives the factor $\operatorname{diam}_v^m$.

The verifier checks the Gauss lemma on 160 random $u$ and the inequality $|s(0)|_p\le|s|_G$ on 45 random forms.

**Answer to the starter question.** On `SI-10` $(\infty;0,a,c)$ with $\gcd(a,b,c)=1$, at most one of $a,b,c$ is divisible by a given $p$. So at **every** prime one of the three witnesses $(z-c)/z$, $(z-a)/z$, $(z-c)/(z-a)$ has value a $p$-unit. Hence $M_p(m)=0$ exactly, under the literal quantifiers of **both** `IsLogarithmic` and `IsIntegralForm`, for every valuation ring $W$ including those of rank 2. Two refinements:
- **No single global witness works.** $(z-c)/z$ fails at every $p\mid c$ (selftest control).
- **No $p$-adic subtlety can raise $M_p$ above 0.** The Gauss valuation alone already caps it.

### 1.3 Genus 0, the archimedean place: the exact formula

Let $\omega=P(z)\,dz^m/\prod(z-z_k)^{e_k}$. The `mass` must be finite, which by local integrability of $|z|^{-2e/m}$ forces klt pole orders $e_k\le m-1$. The value at $\infty$ is $(-1)^m$ times the top coefficient of $P$, where $\deg P=(n-2)m-n$. Rescale $\Delta$ to diameter 1, written $\widehat\Delta$, and set
$$J_m(\widehat\Delta)=\inf_{P\ \text{monic}}\int_{\mathbb C}|P(w)|^{2/m}\prod_k|w-\hat w_k|^{-2(m-1)/m}\,dA(w).$$

**Theorem 1.3 (PROVED).** The archimedean supremum is $M_\infty(m)=m\log\operatorname{diam}_\infty-\frac m2\log J_m(\widehat\Delta)$. Together with Theorem 1.2 and Lemma 1.1, for $\Delta\subset\mathbb Q$:
$$\boxed{\ \tfrac1m\inf\{h:\texttt{CanonicalLe}_m\}=\mathrm{diffHeight}(\Delta)-\tfrac12\log J_m(\widehat\Delta)\ }.$$
Here $\mathrm{diffHeight}=\sum_v\log\operatorname{diam}_v$ is the projective height of the differences (L27; Mathlib convention in List A). `Pair.DiscLe h` holds iff $\mathrm{diffHeight}\le h$ (L638–642), since every admissible $u$ is affine in $z$ and the projective height is unchanged by affine maps. Further consequences:
- For $n=3$, $V_m^{\rm klt}=0$ when $m\in\{1,2\}$, so `CanonicalLe` holds for **every** $h$ at those $m$. For $m\ge3$, $\dim V_m^{\rm klt}=m-2$ (COMPUTED).
- **Uniform upper bound.** Jensen on circles $|w|=R\ge2$ gives the exponent $2\deg P/m-2n(m-1)/m+1=-3$. Hence $J_m\ge\frac\pi4(4/9)^n$, and $\frac1m h_{\rm Can}(m)\le\mathrm{diffHeight}+\tfrac12\log\tfrac4\pi+n\log\tfrac32$. For $n=3$ the constant is $\tfrac12\log\tfrac{81}{4\pi}=0.932$.
- **Over $\mathbb F_q(t)$** every place is non-archimedean, so Theorem 1.2 applies at $\infty$ as well, and $h_{\rm Can}(m)=m\cdot\mathrm{diffHeight}$ **exactly**. This uses the lc bound $e\le m$ at $\infty$ in place of klt. It is an analogue: the archive requires `NumberField F`.

### 1.4 `SI-10`: two-sided ½-log-log law

Normalise $\{0,a,c\}$ to $\{0,\alpha,1\}$ with $\alpha=\delta/H\le\frac12$, and set $\Phi_m(\alpha)=1+\frac m2(\alpha^{-2/m}-1)$.

**Theorem 1.4 (PROVED).** For all $m\ge3$:

*Lower bound on $J$.* The annulus $2\alpha\le|w|\le\frac14$ satisfies $|w(w-\alpha)(w-1)|\le\frac{15}8|w|^2$. Jensen's formula with $k$ roots outside $|w|=\frac14$, together with $(4r)^{-2(k+1)/m}\ge1$, gives the exponent $-1-2(k+1)/m$ and
$$J_m(\alpha)\ \ge\ \max\Bigl\{\tfrac{4\pi}{81},\ \tfrac{128\pi}{225}\cdot\tfrac m2\bigl((8\alpha)^{-2/m}-1\bigr)\Bigr\}\ \ge\ \tfrac{128\pi}{225}\log\tfrac1{8\alpha}\quad(\alpha<\tfrac18).$$

*Upper bound on $J$.* Choose $Q=w^{k_0}(w-\alpha)^{k_\alpha}(w-1)^{k_1}$ and put $\kappa_i=(k_i+1)/m$, so that $\sum\kappa_i=1$. Splitting $\mathbb C$ into $|w|\le2\alpha$, the annulus, $|w-1|\le\frac12$ and the rest gives
$$J_m\le\alpha^{-2\kappa_1}\Bigl[\tfrac{16}9\bigl(\tfrac{4\pi}{\kappa_0}+\tfrac{4\pi}{\kappa_\alpha}+64\pi\bigr)+\tfrac{16\pi}{\kappa_1}\Bigr]+\tfrac{256\pi}{9\kappa_1}+\tfrac{4096\pi}9+\tfrac{256\pi}{225}.$$
- With $\kappa_1\approx1/(2\log\frac1\alpha)$, which needs $m\ge2\log\frac1\alpha$, this is $O(\log\frac1\alpha)$.
- With $\kappa_1=1/m$ it is $O(m\alpha^{-2/m})$.
- For $\alpha\ge\frac18$ and $\kappa_i=\frac13$: $J\le264448\pi+(8/3)^{4/3}\pi/4<8.31\cdot10^5$.

*Comparison with $\Phi_m$.* On a grid of 13 values of $\alpha<\frac18$ and 47 values of $m$, $J^-/\Phi_m\ge0.0366$ and $J^+/\Phi_m\le1219$ (COMPUTED).

**Corollary.**
- $\frac1m h_{\rm Can}(m)=\log H-\frac12\log\Phi_m(\delta/H)+O(1)$.
- At fixed $m$ this is $(1-\frac1m)\log H+\frac1m\log\delta-\frac12\log\frac m2+O(1)$, which refines the starter's "$(m-1)\log N+O_m(1)$".
- In the limit, $h_{\rm Can,\infty}=\log H-\frac12\log(1+\log\frac H\delta)+\theta$ with $\theta\in[-6.82,1.52]$.
- So $h_{\rm Disc}-h_{\rm Can,\infty}=\frac12\log\log N+O(1)\to\infty$ on $(1,N-1,N)$.
- This matches atlas `SI-10(a)`, whose upper bound is $\log(N-1)-\frac12\log\log\frac N4+\frac12\log\frac3{2\pi}$, and supplies the missing **lower** bound. The verifier checks that our lower band never exceeds the atlas upper bound for $N=10^{1},\dots,10^{32}$.

### 1.5 $n\ge4$ points

**Proposition 1.5 (PROVED).**
- **$p$-adic clusters are invisible on both sides.** $M_p=m\log\operatorname{diam}_p$, and $\mathrm{diffHeight}$ is likewise a sum of local diameters. A deep cluster at $p$ inside $\Delta$ changes neither side. Only the conductor $S$ sees it.
- **Archimedean singleton split.** Suppose $\Delta=S\sqcup\{z_*\}$ with $\operatorname{diam}S=\delta$ and $D=\operatorname{dist}(z_*,S)\ge8\delta$. The annulus argument gives exponent $-1-2(k+1)/m$ again, and
$$\tfrac1m h_{\rm Can}(m)\le\log H-\tfrac12\log\Bigl(\tfrac{32\pi}{25}(\tfrac49)^{n-1}\log\tfrac D{8\delta}\Bigr).$$
  So `CanonicalLe` under-reports `diffHeight` by at least ½ log log.
- The general cluster-tree law, conjecturally a defect of $\frac12\log(1+\log(H/\delta_{\rm top}))+O_n(1)$ that is critical only at a binary split at the root, is OPEN.

### 1.6 Genus 1: $E:y^2=x^3-2x$, $P_q=(E,q,\{O\})$

Normalise by $\omega_0=dx/2y$ (Lemma 1.1), so $M_v=\sup\log|f(q)|_v$ over $\eta=f\omega_0^m$ with $f\in L(mO)$. Finite places allow pole order $\le m$ (lc); the archimedean place requires $\le m-1$ (klt). Write $\lambda_v(q)=\frac12\log\max(1,|x(q)|_v)$, so that $\sum_v\lambda_v=\frac12h(x(q))$.

**Theorem 1.6 (PROVED; constants COMPUTED).** For all $q\in E(\mathbb Q)\smallsetminus\{O\}$:

1. **Odd $p$ (good reduction):** $M_p(m)=m\lambda_p(q)$ for $m\ge2$, and $M_p(1)=0$.
   - *Upper bound.* At the Gauss point $G$ of the smooth model, the derivation $d/\omega_0$ preserves $\mathcal O_G$, so $\sup_u|\mathrm{dlog}\,u/\omega_0|_G=1$ and $|f|_G\le1$. Then $f=\sum c_{ij}x^iy^j$ with $|c_{ij}|\le1$, because the reductions have distinct pole orders. This gives $|f(q)|\le\max(1,|x(q)|)^{m/2}$.
   - *Lower bound.* The witness is $x^{m/2}\omega_0^m$, or $x^{(m-3)/2}y\,\omega_0^m$ for odd $m$. At $W$ with $x\in W$, use the witness of $\omega_0^m$. At $W$ with $x\notin W$, use $u=t=-x/y$: then $x^j y^e\omega_0^m=\pm t^{-m}v^{-(j+e)}(1+\mathbb Z[\![t]\!])\,dt^m$ with $v\in1+2t^4\mathbb Z[\![t]\!]$, which is a unit multiple of $(dt/t)^m$ (COMPUTED for $m=2..12$).
2. **$p=2$ (additive, wild):** $m\lambda_2(q)-\lceil5m/4\rceil\log2\ \le\ M_2(m)\ \le\ m\lambda_2(q)$.
   - *Upper bound.* Use the generic point of the cuspidal fibre. With $T=y/x$: $x^2-T^2x-2=0$, the branch $\bar x=\bar T^2$ is simple, and $dT=\frac{x^2+2}{x}\,\omega_0$ with $|(x^2+2)/x|_G=1$ (COMPUTED). Hence $|f|_G\le1$ as before.
   - *Lower bound.* $2^{\lceil5m/4\rceil}\omega_0^m$ is logarithmic over $\mathbb Q$ (atlas `SI-01`, Lean #77). Multiply by $x^j$ off the formal-group disc and use $u=t$ on it.
3. **Archimedean place.**
   - *Cusp lemma.* Let $z$ be a coordinate on $|z|<r_0$ with the boundary point at $0$ and the base point at $|z_x|=\rho\le r_0/4$. Jensen on circles centred at $z_x$ gives mean $\log|f|\ge\log|f(z_x)|-k\log(r/\rho)$. Integrating and maximising $y/((r_0/\rho)^{2y}-4^{y})$, which is at most $1/(2\log(r_0/2\rho))$, gives
$$|f(z_x)|^{2/m}\le\bigl(2\pi\rho^2\log\tfrac{3r_0}{8\rho}\bigr)^{-1}$$
     uniformly in $m$ and in the pole order.
   - With $r_0=\omega_1/2=1.1025$ (square lattice, area $\Gamma(\tfrac14)^4/(8\sqrt2\pi)$) and $\wp=z^{-2}+\tfrac25z^2+\dots$: $\frac1mM_\infty\le\lambda_\infty-\frac12\log(2\pi(\lambda_\infty+\log\frac{3r_0}8))+o(1)$.
   - *Construction.* $f=x^j$ with $\kappa=2j/m$ and $I(\kappa)=\int_{E(\mathbb C)}|x|^\kappa|\omega_0|^2\le K_0+\frac{2\pi}{1-\kappa}$, where $K_0\le105.28$. For $m\ge2\log|x(q)|$ this gives $\frac1mM_\infty\ge\lambda_\infty-1-\frac12\log(106+4\pi\lambda_\infty)$.

**Corollary 1.6.**
- $h_{\rm Can,\infty}(P_q)=\tfrac12h(x(q))-\tfrac12\log(1+\lambda_\infty(q))+O(1)$, with the $O(1)$ including $[-\frac54\log2,0]$ from $p=2$.
- Equivalently $h_{\rm Can,\infty}(P_q)=w_q-\tfrac12\log(1+\tfrac12\log^+|x(q)|_\infty)+O(1)$, since $|w_q-\frac12h(x)|\le\frac14\log2$.
- Since `DiscLe` equals $w_q\pm O(1)$ (W15R turn 2, §§4–5, lines 435–755 of the follow-up), the placewise sum **does not recover $w_q$**. The gap is $\frac12\log(1+\lambda_\infty(q))+O(1)$, which is unbounded on $E(\mathbb Q)$: the elliptic logarithm of $2P$ is irrational relative to $\omega_1$, so multiples approach $O$ archimedeanly. The verifier finds $n=1966$ with $\|n\theta\|=4.0\cdot10^{-5}$, predicting $\lambda_\infty\approx9.34$.
- The gap is purely archimedean (klt) at all odd primes, plus a bounded wild term at 2.

### 1.7 Base change, wild reduction, genus 2

**Proposition 1.7 (PROVED).**
- **Monotonicity.** For every $E/F$, $h^{E}_{\rm Can}(m)\ge[E:F]\,h^{F}_{\rm Can}(m)$. Every $F$-witness is an $E$-witness: $W'\cap F(C)$ is a valuation ring with the same constant condition, the masses are equal, and $\sum_{w\mid v}\log w(a)=[E:F]\log v(a)$ in Lean's `FinitePlace` normalisation.
- So $\frac1{[E:F]}\sum_{w\mid v}M_w(m)$ is non-decreasing in $E$. It is constant at good places: on $y^2=x^3-2x$ both bounds of Theorem 1.6(1) are base-change compatible.
- **Wild places, constant witnesses $c\,\omega^m$** (atlas `SI-01`, `SI-04(b)`):

| Curve | Base-field rate | Stable rate | Defect per $m$ |
|---|---|---|---|
| $y^2=x^3-2x$ | $\lceil5m/4\rceil$ | $3m/4$ | $\ge m/2$ |
| $y^2=x^3-x$ and $y^2=x^3-x+256$ | $\lceil7m/8\rceil$ | $m/2$ | $\ge3m/8$ |

  The verifier checks these defects for $m=1..16$, and the "good field" identity $u=a^3$, $a^4=2$, $u^{12}=2^9$, $(u\omega)^4=8\omega^4$.
- The defect is **linear in $m$**, so it survives in $h_{\rm Can,\infty}$ as a constant shift.
- **Why Alpöge quantifies over all $E$.** The finrank factor in `HeightWith` (L306–311), `PoleHeightAt` (L385–389) and `CanonicalHeightWith` (L446–449) matches the normalisation above. The bound is charged on $S$ and $\mathrm{disc}\,F$ of the **base**. Quantifying over $E$ is therefore the base-change-stable version and forces the inequality at the stable (supremum) value.
- **OPEN:** whether nonconstant $f$ over $\mathbb Q$ beat $\lceil5m/4\rceil$ at 2. The bracket for $M_2$ is $[-\lceil5m/4\rceil,-\frac34m]\cdot\log2$ for $q$ that are 2-adically far from $O$.
- **Genus 2, $y^2=x^5-x$.** For a fixed curve, holomorphic `FormsLe` is $O(1)$ in $m$, so the question is about uniformity and about base change. By monotonicity, base-field `FormsLe` can only under-report the stable value, and only at wild places (here only $p=2$). Its size there is OPEN.

---

## 2. Part 2: coordinate-free `[4, 8]` discs on $g=2$

### 2.1 Normal form

Take a monic quintic $f$, the point $\infty$ and $X=x^{-1/2}$. An `IsDisc 2 v ι μ` witness (L47–50) is equivalent to the following data:
- a uniformiser $T=X(1+b_1X+\dots)\in E[\![X]\!]$, arbitrary and not necessarily integral;
- the $\mu$-scaled curve $y'^2=F_\mu(x')=x'^5+C_3x'^3+C_2x'^2+C_1x'+C_0$, where $C_j=\mu^{2(5-j)}c_j$, $x'=\mu^2\iota(x)=T^{-2}$ and $y'=\mu^5\iota(y)$;
- monic $U_k$ for $k=4..8$, with integral $X$-coefficients, in the $E$-span. The available orders are $\{0,2,4,5,6,\dots\}$.

**Lemma 2.1 (COMPUTED).** The $X^{-3}$ coefficient of every monic order-4 element is $-4b_1$. Hence $|4b_1|_v\le1$. No other coefficient of $T$ is forced by a single $U_k$.

### 2.2 Elimination

**Canonical witness ($T=X$, no lower terms)** (COMPUTED as exact identities modulo $y'^2=F_\mu$):
$$U_4U_6-U_5^2=-C_3U_6-C_2U_4-C_1x'-C_0,\qquad U_5U_7-U_6^2=C_3U_8+C_2U_6+C_1U_4+C_0x'.$$
- On $y^2=x^5-x$ the first identity gives $\rho=-C_1=r^8$, i.e. $r^{10}x$, and $(U_4U_6-U_5^2)^2=r^{16}U_4$, as the prompt states.
- **$c_1=0$ is not a degeneration.** When $c_1=0$ the order-2 element comes from the second identity with leading coefficient $C_0=r^{10}c_0$. Smoothness forces $(c_0,c_1)\neq(0,0)$, since $\mathrm{disc}(x^5+C_3x^3+C_2x^2)=0$.
- **General witness.** Reducing $U_4U_6-U_5^2$ in the basis $\{1,x',U_4,\dots,U_8,U_4U_5,U_5^2\}$ gives $\rho=-C_1+Q(a_1,b_1,b_2,c_5,d_1,d_2;C_2,C_3)$. This has 24 monomials and degree 6 (COMPUTED). **No single elimination identity is coordinate-free.** The invariant content comes from the disc geometry in §2.3.

### 2.3 The coordinate-free bound

**Theorem 2.3 (PROVED; one standard input in List A).** Take any genus $g\ge1$, any number field $E$, any $\iota$, and any witness of `IsDisc g v ι μ`.
- *Archimedean $v$.* Coefficients bounded by 1 converge on $|X|<1$. The $U_k$ give a holomorphic $\varphi:\mathbb D^*\to C(\mathbb C)\smallsetminus\{x\}$ with $\varphi(0)=x$, lifted through normalisation if needed. Schwarz–Pick for the hyperbolic metrics, with the cusp asymptotics $|dw|/(|w|(\log\frac1{|w|}+c_x+o(1)))$, gives $\log|\mu|_v\le c_x(X)$, where $c_x(X)=\log|dX/dq|$ in the standard cusp coordinate $q$.
- *Non-archimedean $v$.* $\varphi$ maps the open unit disc into $C^{\rm an}_{\mathbb C_v}$. The image of an open disc avoids the minimal skeleton, so it lies in the maximal open disc $B_x$. The $p$-adic Schwarz lemma (a bounded analytic map has coefficients $\le1$) gives $|\mu|_v\le R_v(x)=|dX/d\beta(x)|$, where $\beta$ is a coordinate on $B_x$.
- *Consequence.* `HeightLe g A h` implies $h\ge-\frac1{[E:\mathbb Q]}\sum_v\log R_v(x)-c_x$, which is uniform over all reparametrisations.
- *For $y^2=x^5-x$.* $\beta=x^2/y$ at every odd $p$, so $R_p=1$ and $|\mu|_p\le1$. The constants $R_2$ and $c_\infty$ are OPEN numerics.

**Igusa–Clebsch (COMPUTED).** Use the root normalisation with the root at $\infty$, $(i6)=1$. Then $I_k(F_\mu)=\mu^{4k}I_k(f)$ for $k=2,4,6,10$ (weights checked symbolically under $r_i\mapsto\lambda r_i+\tau$ with $\lambda=\mu^2$). For $x^5-x$:
$$(I_2,I_4,I_6,I_{10})(F_\mu)=(-40\,r^8,\ -80\,r^{16},\ 320\,r^{24},\ -256\,r^{40}),\qquad I_{10}=\mathrm{disc}=-256.$$
By Theorem 2.3, $|I_k(F_\mu)|_p\le1$ at every odd $p$. The window detects exactly the integral invariants. At $p=2$ this is OPEN: there is no $g=2$ analogue yet of the $g=1$ identity $b_2=-12\beta$, which controlled the translation in W15R.

### 2.4 Why `[2g, 4g]`

**Theorem 2.4 (PROVED; COMPUTED for $g\le10$).**
1. Every order $n\ge2g$ is a non-gap at every pointed curve of genus $g$, by Riemann–Roch.
2. Every contiguous window of length $\ge2$ inside $[1,2g-1]$ contains an odd number $<2g$, which is a gap at a hyperelliptic Weierstrass point $\langle2,2g+1\rangle$. For $g=1$, $[1,1]$ is a gap. So a uniform window must lie in $[2g,\infty)$.
3. The minimal generators of $\{0\}\cup[2g,\infty)$ are exactly $[2g,4g-1]$: no $n<4g$ is a sum of two elements $\ge2g$.
4. $4g=2g+2g$ is redundant at **finite** places, because $U_{2g}^2$ is monic and integral. It is **not** redundant at archimedean places: $(X^{-4}+X^{-3})^2$ has coefficient $2>1$.

For $g=2$: the orders $4,5,6,7$ are indecomposable and $8$ is redundant. By comparison, `(IsLogarithmic, HasUnitMass)` needs no window. It controls *values at $x$* of $m$-canonical forms, not pole-order generators, which is why it sees $\lambda_v$ directly (Theorem 1.6).

---

## 3. Part 3: the theory behind `(IsLogarithmic, HasUnitMass)`, and the missing global axiom

### 3.1 Dictionary (PROVED for the cases computed above)

| | Finite place | Archimedean place |
|---|---|---|
| `IsDisc` / `IsDivisorDisc` (Disc side) | Largest disc around $x$ outside the minimal skeleton (Thm 2.3). For marked pairs the disc must stop before $\Delta$, giving $\lambda_v$ (W15R §5) | Schwarz–Pick into $C\smallsetminus\{x\}$ (cusp constant). For marked pairs, the distance to $\Delta$ |
| `IsLogarithmic` / `HasUnitMass` (Forms side) | Log-canonical (pole $\le m$) skeleton norm. Equals $H^0(\mathcal C,\omega(\mathcal D)^{\otimes m})$ of the smooth/log-smooth model at good places ($g=0$ all $p$; $g=1$ odd $p$). At wild places the **base-field** lattice is strictly smaller than both the minimal one (rate 0) and the stable one ($\frac34$): rate $\frac54$, and non-tensorial ($I_1^{\otimes8}\subsetneq I_8$) | klt (pole $\le m-1$) $L^{2/m}$ envelope. Near a boundary point at distance $\rho$, $\sup\lvert\eta(x)\rvert^{2/m}\asymp1/(\rho^2\log\frac1\rho)$ (cusp lemma and construction) |
| Arakelov / Poincaré | Minimal or semistable model; agrees with the Forms side after base change to a stable field | Log-flat density $\lvert z\rvert^{-2}$ (Arakelov). Poincaré cusp density $(\lvert z\rvert\log\frac1{\lvert z\rvert})^{-2}$ |

The archimedean `HasUnitMass` envelope therefore sits **strictly between** the log-flat metric (power $0$ of the logarithm) and the Poincaré metric (power $-2$), at power $-1$. Its difference from the log-flat metric is exactly the ½-log-log duality defect.

**Why $2/m$ and not $2$.** For $\eta\in K_C^{\otimes m}$, $|\eta|^{2/m}$ is the unique power that transforms like $|dz|^2$, i.e. a density, with no metric chosen. Exponent 2 would need a hermitian metric on $K^{\otimes(m-1)}$, which is an Arakelov or Petersson choice. So `HasUnitMass` is the metric-free archimedean twin of the valuation-ring condition. Homogeneity of degree $2/m$ is also what makes $M_\infty$ linear in $m$, matching the `m * finrank F E * bound` normalisation (L449, L583).

### 3.2 Where the global inequality must come from

**Theorem 3.2 (PROVED).** Restrict to `SI-10` with $F=E=\mathbb Q$. Minimal $S=\{p\mid abc\}$ because `IsGoodAt` (L344) requires étale reduction of $\{\infty,0,a,c\}$. Then:
1. `DivisorFormsAt 0 3 d ε B` (L582–583) on `SI-10` implies abc with every exponent $1+\varepsilon'>1+\varepsilon$. Conversely, abc$(\varepsilon)$ implies it with a modified $B$. Proof: by Theorems 1.3–1.4, $\sup_m\frac1mh_{\rm Can}(m)=\log H-\frac12\log(1+\log\frac H\delta)+O(1)$ and $\frac1mh_{\rm Can}(m)\le\log H+0.932$, and $\frac12\log\log H\le\varepsilon''\log H+C$.
2. **Blindness lemma.** The local profile $(M_v(m))_v$ depends only on $(H,\delta/H)$: all $M_p=0$. Take $N=3^{2^k}$ and a prime $p\in(N,2N]$ (Bertrand). The profiles of $(1,N-1,N)$ and $(1,p-1,p)$ differ by at most $\log2$, while their log-conductors differ by at least $(k+1)\log2-\log3\to\infty$, since $2^{k+2}\parallel N-1$ (COMPUTED for $k\le6$).
3. Hence no functional of the `(IsLogarithmic, HasUnitMass)` local data can be squeezed against $\mathrm{primeSum}(S)$ within $O(1)$. The conductor must enter through a **separate global channel**.

**What that channel must be (Axiom Z5, characterised).** Over a function field $B$, the inequality is a theorem. A non-isotrivial (separable) $S$-integral point $P$ of $(C,\Delta)$ has a nonzero Kodaira–Spencer map $P^*\Omega_C(\log\Delta)\to\Omega_B(\log S)$. Then $\deg P^*\Omega_C(\log\Delta)\le2g_B-2+|S|$, which is Mason–Stothers or Szpiro. Note that the Forms side differentiates in the **fibre** direction ($\Omega_{K/F}$ at L413–414), while Mason–Stothers differentiates in the **base** direction.

The minimal axiom that a unified theory of $\mathbb Z$ must add to Z1 and Z3 is therefore:

> **Z5 (global arithmetic Kodaira–Spencer).** For every $S$-integral point $P$ of a hyperbolic pair over $F$, there is a section $\kappa_P$ of a metrised "arithmetic log-cotangent line" of $\operatorname{Spec}\mathcal O_F\cup\{\infty\}$. Its local norms dominate $\frac1mM_v(m)$, with the lc bound at finite places and the klt bound at archimedean ones. Its Arakelov degree is $\le(1+\varepsilon)(\mathrm{primeSum}(S)+\log|d_F|)+O(1)$.

Z5 must satisfy three constraints:
- **(a) It is not valuation-linear.** Product-formula carriers net to 0 (`SI-09`). The screen kills the placewise-coupling candidate with `CONSERVATION_COLLAPSE`.
- **(b) It must beat the `SI-06` jet colength $d\binom{m+1}2$.** A jet-coupled placewise gain linear in $m$ is killed with `CONSERVATION_COLLAPSE`.
- **(c) It must see the conductor**, which the local profile cannot (Theorem 3.2(2)).

On `SI-10`, Z5 is equivalent in strength to abc by Theorem 3.2(1). So it is the precise missing ingredient, not a reduction of it. The `SI-08` and `SI-09` additive-conservation barriers are avoided only because Z5 is nonlinear in the prime-additive data; its candidate spec survives the screen as `NOT_YET_REFUTED`, which is not validation.

---

## 4. Part 4: hardened 5-point gate

1. **Gate 1, non-factorisable $p\neq q$ coupling: FAIL, with a clean separation (PROVED).** By Lemma 1.1 the value is exactly $\sum_vM_v(m)$. There is no bilinear term of the form $B_X=\sum_{p\ne q}\log p\log q\,f(g_p)\overline{f(g_q)}$. The only global object, the parameter $t$, enters through the product formula and nets to zero. `HasUnitMass` integrates over one place.
2. **Gate 2, oriented data: FAIL (PROVED).** Each $M_v$ depends only on $|\cdot|_v$ and $|\eta|^{2/m}$. For any $\tau\in\operatorname{Aut}(F)$, $h_{\rm Can}(P^\tau)=h_{\rm Can}(P)$, and complex conjugation preserves the mass. So $5A$ and $5B$, which are swapped by $\sqrt5\mapsto-\sqrt5$, and $J_\pm$ are indistinguishable.
3. **Gate 3, non-tautological consequence: PASS.**
   - The two-sided ½-log-log law (Thm 1.4) and Thm 1.6 refute bounded-difference duality on $g=0,1$.
   - Thm 3.2 rules out the bridge class "strengthened local predicates with per-place witnesses implying abc".
   - Thm 2.3 gives coordinate-free disc bounds in every genus.
4. **Gate 4, $\mathbb F_q[t]$ against $\mathbb Z$ (PROVED, COMPUTED).**
   - Over $\mathbb F_q(t)$, $\infty$ is non-archimedean, so `HasUnitMass` is replaced by the lc sup-norm and $h_{\rm Can}(m)=m\cdot\mathrm{diffHeight}$ exactly (§1.3). The canonical inequality is then Mason–Stothers, $\max\deg\le\deg\mathrm{rad}(abc)-1$. The verifier checks it on 56 random separable coprime triples over $\mathbb F_{2,3,5,7}$, and it **fails** on $T^{q}+1=(T+1)^{q}$ ($\deg=q$, $\deg\mathrm{rad}=2$), the inseparable analogue of the wild defects.
   - Transport to $\mathbb Z$ breaks in three places:
     - **(i)** there is no global derivation of the base ($\Omega_{\mathbb Z}=0$), so the Wronskian $a'b-ab'=a'c-ac'$ (identity checked) has no analogue;
     - **(ii)** the archimedean place is klt, not lc, which is the source of the ½-log-log loss;
     - **(iii)** there is no Frobenius on $\mathbb Z$ (`SI-07(d)`), so there is no separability dichotomy.
5. **Gate 5, unification against sharp separation: SEPARATION.** No concrete operator links `(IsLogarithmic, HasUnitMass)` to cross-prime positivity: it is placewise separable, conductor-blind and orientation-blind. The precise obstruction theorem is Theorem 3.2, and the minimal missing axiom is Z5. Z5 is a global, nonlinear, base-direction differential axiom. It is equivalent to abc on `SI-10` and orthogonal to Z2-type cross-prime cancellation.

---

## 5. Verification record

The command is `uv run --offline --with sympy python3 -B attacks/checks/opus_w16_hasunitmass_polarforms_disc_duality_check.py`.

| Stage | Seconds | Checks |
|---|---:|---|
| custody | 0.01 | 4 pins and the TAR; 41/41 members identical |
| archive | 0.00 | 30 literal lines; per-place and `∃ u` structure; IsLogarithmic and HasUnitMass occur only in SharpMordellConjecture |
| g0finite | 0.83 | dlog values; unit witness at every prime for 13 triples; Gauss lemma ×160; $\lvert s(0)\rvert\le\lvert s\rvert_G$ ×45; $n$-point gcd |
| g0arch | 0.09 | vacuity; exponents −3, −2, $-1-2(k+1)/m$; Jensen ×120; band; $J/\Phi\in[0.0366,1219]$; atlas `SI-10(a)` consistency |
| g1 | 0.11 | multiples; formal group ($m=2..12$); $dT$ identity; periods; $\wp$ tail; $K_0\le105.28$; archimedean band; $n=1966$ |
| g2 | 0.28 | the two eliminations; 24-monomial $\rho$; $-4b_1$; Igusa–Clebsch $(-40,-80,320,-256)$; weights $\mu^{8,16,24,40}$ |
| window | 0.00 | $[2g,4g-1]$ for $g\le10$; hyperelliptic gaps; archimedean coefficient 2 |
| basechange | 0.00 | atlas `SI-01` literals; defects $m\le16$; $u^{12}=2^9$ |
| gates | 0.10 | Mason–Stothers ×56; 12 $p$-th power failures; Wronskian; blindness $k\le6$ |
| atlas | 0.32 | 7 screens: 3 KILLED (2× `CONSERVATION_COLLAPSE`, `WILD_SLOPE_MISMATCH`), 4 `NOT_YET_REFUTED` |
| privacy | 0.01 | 0 hits on the three deliverables |

Full run: **PASS, 11/11 stages, 1.74 s**, facts digest `5ffca6bacdbb17f4` (inputs SHA-256 prefix `6a740dc2be49a0bc`). `--selftest`: **20/20 controls, 0.65 s**. The controls cover:
- custody: a mutated prompt hash;
- archive: misquoted `IsLogarithmic` and `HasUnitMass`;
- Part 1 and Part 2 claims: a single global witness, Jensen exponent −2, annulus constant 1, an inflated band, a wrong $dT$, $M_p(1)=\lambda_p$, canonical $\rho=-C_0$, IC weight 18, window $[2g,4g]$, stable slope $5/4$, Mason–Stothers on $p$-th powers;
- tooling: a flipped atlas expectation, two privacy injections, checkpoint/resume, and a corrupt checkpoint.

The digest changes if any pinned input, the script, or a stage fact changes.

---

## 6. Dual list (required by lead)

### List A: technical uncertainties for surgical follow-up (Carbon / Fable 5.2)

1. **The `diffHeight` convention.** We assume Mathlib `logHeight` of a tuple is the unnormalised log projective height $\sum_v\log\max_i|x_i|_v$, which is what makes `DiscLe` equal `diffHeight`. If it is affine, $\max(1,\cdot)$, then Theorem 1.3 needs the gcd-normalised configuration and changes by bounded terms.
2. **Measure-theoretic reading of `mass` (L426–427) and `HasUnitMass` (L95–97).** The `∑'` runs over $\mathbb C$-points with `HasValue`. We assume poles and the zeros of $b$ (where Lean defines $x/0=0$) are null sets, and that `∫⁻` agrees with the classical area integral.
3. **Rank-2, type-3, type-4 and transcendental type-1 valuation rings.** These are used in the lower witnesses of Theorem 1.6 ($x^j\omega_0^m$ at odd $p$; $2^{\lceil5m/4\rceil}x^j\omega_0^m$ at 2) and in the existence of $u\in\mathbb Q(E)$ with prescribed reduction (lifting separable minimal polynomials). The rank-1 type-2 case is done. The rest is argued, not exhausted.
4. **Henselian simple-branch argument at 2.** The claim is that the generic point of the cuspidal fibre, $\bar x=\bar T^2$, has $\mathcal O_G^h\cong\mathbb Z_{(2)}[T]^h_{(2)}$, so $d/dT$ preserves $\mathcal O_G$.
5. **Genus-1 archimedean constants.** $r_0=\omega_1/2$, the injectivity radius of the disc, the $\wp$ tail and $K_0\le105.28$ come from mpmath and rational bounds, not interval arithmetic. The relation $\log(1/\rho)=\lambda_\infty+O(\rho^4)$ is used near $O$.
6. **Constants of Theorem 1.4.** $J^+$ is derived region by region. The comparison $J/\Phi\in[0.0366,1219]$ is a grid computation (COMPUTED); the analytic version is sketched. The separated-case constant $K^*<8.31\cdot10^5$ is crude, and so is $\theta\in[-6.82,1.52]$.
7. **Berkovich input for Theorem 2.3.** We use that the image of an open disc lies in a component of $C^{\rm an}\smallsetminus\Gamma_{\min}$, after Baker–Payne–Rabinoff. We also use the lifting of $\varphi$ through normalisation when $E[U_4,\dots,U_8]\neq A_E$.
8. **Cusp asymptotics** $\lambda_C=|dw|/(|w|(\log\frac1{|w|}+c_x+o(1)))$ and their use with Schwarz–Pick on $\mathbb D^*$. This is standard, but an independent statement of the constant $c_x$ for a genus-2 Weierstrass point is wanted.
9. **The exact base-field $M_2$ on $y^2=x^3-2x$.** Can nonconstant $f\in L(mO)$ beat $\lceil5m/4\rceil$? This is the strictness of base-change growth beyond constant witnesses.
10. **The general $n\ge4$ archimedean cluster-tree law** (only the singleton split is proved).
11. **$R_2(\infty)$ for $y^2=x^5-x$** and its stable reduction type at 2 (smooth or $E_1\cup E_2$). There is no $g=2$ analogue yet of $b_2=-12\beta$ to control the translation coefficients at 2.
12. **The $\mathbb F_q(t)$ statements are analogues.** The archive requires `NumberField F`.
13. **The `PolarFormsLe` ↔ `CanonicalLe` local equivalence.** It uses Chevalley extension from $F(C)$ to $F(\!(X)\!)$ and identifies `Subfield.closure A` with the function field. The parameter $X$ there is fixed rather than universally quantified, which Lemma 1.1 makes harmless.

### List B: high-impact load-bearing claims, each needing an independent second-family check

1. **The exact genus-0 duality formula (Thm 1.2 + 1.3).** $\frac1m\inf h_{\texttt{CanonicalLe}_m}=\mathrm{diffHeight}(\Delta)-\frac12\log J_m(\widehat\Delta)$. Every finite place contributes exactly $m\log\operatorname{diam}_p$, so the entire duality defect is archimedean klt. Over $\mathbb F_q(t)$ the duality is exact.
2. **The two-sided ½-log-log law on `SI-10` (Thm 1.4).** $h_{\rm Can,\infty}=\log H-\frac12\log(1+\log\frac H\delta)+O(1)$. With it, `DivisorFormsAt 0 3` on `SI-10` is equivalent to abc (Thm 3.2(1)).
3. **The genus-1 local terms (Thm 1.6).** $M_p=m\lambda_p$ at odd $p$; $m\lambda_2-\lceil\frac{5m}4\rceil\log2\le M_2\le m\lambda_2$; archimedean $\lambda_\infty-\frac12\log(1+\lambda_\infty)+O(1)$. Hence $h_{\rm Can,\infty}(P_q)=w_q-\frac12\log(1+\lambda_\infty(q))+O(1)$, and the converse fails by an unbounded amount on $E(\mathbb Q)$.
4. **Coordinate-free disc bounds (Thm 2.3).** $|\mu|_v\le R_v(x)$ and $\log|\mu|_\infty\le c_x$ for every `IsDisc` witness in every genus. This yields $|\mu|_p\le1$ and $|I_k(F_\mu)|_p\le1$ at odd $p$ on $y^2=x^5-x$.
5. **The minimal uniform window is $[2g,4g-1]$ (Thm 2.4).** $4g$ is redundant only at finite places.
6. **The separation verdict (Thm 3.2(2–3), Gates 1, 2, 5).** Placewise separability plus conductor blindness force any unifying axiom to be global and nonlinear. Axiom Z5, a base-direction Kodaira–Spencer, is characterised as the minimal missing input and is equivalent to abc on `SI-10`.
