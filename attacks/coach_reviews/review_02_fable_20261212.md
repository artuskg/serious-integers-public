# Coach Review #2 · Fable family · Serious Integers

**Pin:** `3d5fa8d` · **Date:** 2026-12-12 · **Trigger:** `p0_theorem` · **Role:** autonomous fresh-context scientific coach · **Gate C: 0/6** (ABC, AXD, ERH, ARTIN, DED, GEOM all OPEN; nothing below moves an anchor).

**Read.** The brief [`brief_02_fable_20261212.md`](brief_02_fable_20261212.md); `tools/RESEARCH_GOVERNANCE.md`, `tools/LANE_COMPLETION_SCHEMA.md`; reports `0ff3957`, `3d5fa8d`, `594a818`, `5c23abe` and Coach #1 `d118193` in full; the attack-plan technical notes in full; the two hindsight files and the fixed-curve crucible report in part; of the 41 archive files, the three analytic files in full, line ranges of seven others, and grep censuses over all 41. For novelty control only: excerpts of the [Carbon KS matrix](../wave-20/carbon_w20_ext_november_unused_ast_scholze_ks_and_ruachtov.md#L156-L166) and of [Fable arithmetic RH B5–B6](../wave-20/fable52_w20_discovery_cstar_e1_arithmetic_rh.md#L123-L156).

**Not read:** any the private response archive, `.secret` file, clean-room lane or session ledger. **Compute:** none, local or remote; every check below is carried out by hand in the text. **Writes:** this file only; no commit.

**Tags.** `[read]` quoted from a file at the cited lines · `[derived]` proved in this text · `[recalled]` standard theorem cited from memory and not re-read (each is listed under `audit_needed`) · `[inferred]` hypothesis, not a result.

## 0. Verdict

1. **`0ff3957` §5 (moving-angle $1+\nu$): no gap found.** I re-derived the conductor power, both boundary expansions with their phases, the residual polynomial $(s-1)^2$, the $P_H$ mean square, the variation bound, the dyadic exponents and the quantifier order. Three inputs were taken on citation and are named in §1.5.
2. **§5 can be strengthened (Theorem A, §1.6).** The proof closes under a weaker, reflection-symmetric mass hypothesis, with exponent $3/2+\epsilon$ in general and $1+\epsilon$ when the polar locations sit on the critical line or reach the edges of the strip. Under the report's own hypothesis the parameter condition $(1+r)\nu>2$ relaxes to $(1+r)\nu>2b_*\le1$.
3. **`3d5fa8d` §1.2: correct as a theorem about an axiomatic model, with no asymptotic modular content.** §1.3: the refutation of `T1-mult` in the two-chain decoy is correct given the report's computed facts.
4. **`T1-mult` has one clean home: the Krichever algebra** $W_N=H^0(X_0(N)\setminus\{\infty\},\mathcal O)\subset\mathbb C((q))$ (Proposition B1). Closure over $\mathbb C$ is **vacuous in genus one**; closure over $\mathbb Z$ is **equivalent to a Weierstrass model over $\mathbb Z$** there (Lemma B2). So the missing axiom is integrality of the multiplicative closure, not the closure itself.
5. **New handle on prefix conditioning (Lemma B3):** the pivot index $\Delta_G$ equals the leading coefficient of the integral cusp Wronskian divided by a Vandermonde, and $\Delta_G\sqrt{|\operatorname{disc}\mathbb T|}$ is an eigenform determinant.
6. **Archive binding (Lemma C):** the archive's `SharpMordell` at $(\gamma,n)=(1,2)$ on the constant curve $E_1$ implies the project's parity inequality, and is strictly sharper at odd contact orders $\ge3$.
7. **What unifies the three walls (§3):** each proved statement is the local or additive half of a duality, and each decoy carries Euler data without a global *integral* multiplicative structure. That pattern is a theorem at genus one and an observation elsewhere.
8. **A bridge to the covering radius that loses no dimension factor (Proposition D, §5):** a local limit theorem for signed sums of Hecke operators gives $\mu\le2$ under a phase condition that is a stability form of the $q$-expansion principle. The crude condition fails in short windows, and the failure is specific: 2-adic lacunary forms. The refined criterion is a weight enumerator of the mod-$k$ expansion code and is not proved.
9. **Nothing here bounds $r$, bounds a principal part from above, or reduces the scalar inequality of Pillar 1.** Gate C stays at 0/6.

## 1. Hostile audit of `0ff3957` §5

### 1.1 Step table

| Step | Lines | Verdict | Re-derived here |
|---|---|---|---|
| Brauer local count, Cauchy–Schwarz to $\sum J_\rho\ll R^{-\nu/2}\sqrt{\log R}$ | [L172](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L172) | VERIFIED | standard |
| Reflection $J_\rho\ll X^{1-2\beta}J_{\rho^*}$ in the $B$-weighted norm | [L174–L178](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L174-L178) | VERIFIED | $\sum_jB^{j-1}\sum_{l\ge0}(B/2)^l\lvert c^*_{-(j+l)}\rvert\le J_{\rho^*}\sum_l2^{-l}$; the inequality holds for every $\beta\in(0,1)$, not only $\beta\ge\tfrac12$ |
| Direct and reflected expansions, phases $\pm\psi_k$, argument $-1/q$, constant $W_L(-1)^a$ | [L190–L202](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L190-L202) | VERIFIED | §1.3 |
| $A-B_n$ entire for each fixed $n$ | [L204](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L204) | VERIFIED | §1.4 |
| $b_m$, $b_{m-1}/b_m=-(m-\tfrac12)^2/2$, residual $(s-1)^2$ | [L194–L196](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L194-L196), [L220](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L220) | VERIFIED | §1.3 |
| Conductor power $q^{2D}$, bound $n^{D+4}$ on $\Re s=-D$ | [L212](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L212) | VERIFIED, sharpened to $n^{D+3/2+\epsilon}$ | §1.2 |
| Error budget, $D>\tfrac12+5r$, $\lambda<1/(4+4r)$ | [L214–L227](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L214-L227) | VERIFIED | $x^{D-1/2}n^{D+4}=y^{D-1/2}n^{9/2}$; $x^{1/2-\lambda}n^{1/2+\lambda}\le y^{1/2-\lambda}(2H)^{2\lambda}$ |
| $\sum P_H(t)^2\ll(1+R/H)\log^4(2HR)$ at clustered ordinates | [L237–L239](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L237-L239) | VERIFIED | §1.4 |
| Variation of the smooth weight, averaged kernel | [L241–L245](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L241-L245) | VERIFIED | §1.4 |
| Dyadic sums, choice of $r$ then $m$ | [L247–L249](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L247-L249) | VERIFIED, improvable | §1.5, §1.6 |
| Admissible heights; uniform Stirling remainder $O((1+\lvert t\rvert)^{-5/4})$; negative-half closure $O_m(n^{5/4})$ | [L184](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L184), [L194](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L194) | NOT RE-DERIVED | cited inputs, exponents only checked |

### 1.2 The conductor power is $q^{2D}$, and the constant is better than claimed `[derived]`

Write $\ell=dj$, $d=\gcd(\ell,q)$, $h=q/d$, so the phase is $e(j/h)$ with $(j,h)=1$, and $e(j/h)=\varphi(h)^{-1}\sum_{\chi\bmod h}\tau(\bar\chi)\chi(j)$. A character of conductor $h_0$ has $\lvert\tau\rvert\le\sqrt{h_0}\le\varphi(h_0)\le\varphi(h)$ (the middle inequality fails only at $h_0=2,6$, where no primitive character exists), so there are at most $h$ characters with coefficients of modulus at most one, as stated. For each pair $(d,\chi)$ the inner series factors as follows.

* Primes $p\mid d$, $p\nmid h$: with $X=\chi(p)p^{-s}$ and local roots $\alpha,\beta$, $\sum_{k\ge0}a_{p^{v+k}}X^k=(a_{p^v}-\alpha\beta a_{p^{v-1}}X)/((1-\alpha X)(1-\beta X))$. The numerator costs at most $(2v+1)p^{D}$ on $\Re s=-D$, so these primes cost $\operatorname{rad}(d)^Dd^{\epsilon}$, which is at most the report's $d^{D+\epsilon}$.
* Primes $p\mid h$: the factor is the single coefficient $a_{p^{v}}$ times the inverse local factor of the primitive twist. For $p\mid h_0$, $p\nmid N$ that factor is one; for $p\mid\gcd(h_0,N)$ it costs $O_{N,D}(1)$; for $p\mid h$, $p\nmid h_0$ it costs $(1+p^D)^2$, and the product of such $p$ divides $h/h_0$. Total $4^{\omega(h)}(h/h_0)^{2D}$.
* The primitive twist $L(s,\rho\otimes\chi_0)$ has conductor $\ll_Nh_0^2$ and its functional equation is an identity of meromorphic functions, so on $\Re s=-D$ it is $\ll_D h_0^{1+2D}(1+\lvert t\rvert)^{C_D}$ whether or not it has poles in the strip; $1/\Gamma$ is entire, so both parities of $\chi_0$ are covered.
* The outer $d^{-s}$ costs $d^D$.

The $D$-dependent power is $h_0^{2D}(h/h_0)^{2D}d^{2D}=q^{2D}$. The rest is $h_0$ from the conductor, $h$ from the character count and $q^{\epsilon}$ from divisors and coefficients: $q^{2+\epsilon}$, not $q^4$. Hence $\lvert B_n\rvert\ll q^{-D-1/2}q^{2D+2+\epsilon}=q^{D+3/2+\epsilon}$ and the error in [L216](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L216) is $O_m(y^{D-1/2}H^{2+\epsilon})$; the condition $D>\tfrac12+5r$ can be read as $D>\tfrac12+(2+\epsilon)r$. A $q^{4D}$ would arise only by charging the twisted conductor twice; nothing in the argument does that. Phragmén–Lindelöf is used only qualitatively (to move the contour): the uniform bound on $\Re s=-D$ comes from the explicit accounting, so no uniformity in $n$ of the interior growth is needed.

### 1.3 Phases and the residual polynomial `[derived]`

*Direct side.* Put $w=ine^{-i\delta}=n(i+xe^{-i\delta/2})$. Since $\frac1{2\pi i}\int\Gamma(s+k-\tfrac12)u^{-s}ds=u^{k-1/2}e^{-u}$, the $k$-th term is $w^{1/2}\sum_\ell a_\ell(2\pi\ell w)^{k-1/2}e^{-2\pi\ell w}$. Integrality of $n$ gives $e^{-2\pi\ell w}=e^{-u'}$ with $u'=2\pi\ell nxe^{-i\delta/2}$ and $2\pi\ell w=u'\,ie^{-i\delta/2}/x$. Inverting the Mellin transform in $u'$ leaves $x^{-s-k+1/2}\,n^{1/2-s}L(s)$ times $(ie^{-i\delta})^{1/2}(ie^{-i\delta/2})^{k-1/2}e^{i\delta s/2}=i^ke^{i\delta(s-k-1/2)/2}=e^{i\psi_k}$.

*Reflected side.* From $\gamma(s)L(s)=W_LN^{1/2-s}\gamma(1-s)L^\vee(1-s)$ and $s\mapsto1-s$ the kernel reappears with $w'=1/(Nw)=q^{-1}(-i+xe^{i\delta/2})$ and the sign $(-1)^{m-a}=(-1)^a$ ($m$ even). The non-decaying factor is $e^{2\pi i\ell/q}$, the phase is the conjugate $e^{-i\psi_k}$ and the size is $q^{s-1/2}$. So the $k$-th term is $b_k(2\pi)^{-s}\Gamma(s+k-\tfrac12)x^{-s-k+1/2}(e^{i\psi_k}A-e^{-i\psi_k}B_n)$, exactly as displayed at [L200](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L200).

*Residual polynomial.* With $\log\Gamma(z+c)=(z+c-\tfrac12)\log z-z+\tfrac12\log2\pi+B_2(c)/(2z)+O(z^{-2})$, $B_2(c)=c^2-c+\tfrac16$, the $1/s$ coefficient of $\log\big[2^s\Gamma(\tfrac{s+a}2)^2(s-\tfrac12)^{m-a}/\Gamma(s+m-\tfrac12)\big]$ is $2B_2(\tfrac a2)-\tfrac{m-a}2-\tfrac12B_2(m-\tfrac12)=-\tfrac12(m-\tfrac12)^2$ for $a=0$ and for $a=1$. Writing $e^{i\psi}A-e^{-i\psi}B_n=2i\sin\psi\,A+e^{-i\psi}(A-B_n)$, with $\sin\psi_m=(-1)^{m/2}\sin(\delta(s-m-\tfrac12)/2)$ and $\sin\psi_{m-1}=-(-1)^{m/2}\cos(\delta(s-m+\tfrac12)/2)$, the two top terms give $i(-1)^{m/2}b_m(2\pi)^{-s}\Gamma(s+m-\tfrac32)\,x^{-s-m+3/2}A\,[(s+m-\tfrac32)(s-m-\tfrac12)+(m-\tfrac12)^2]$ and the bracket is $(s-1)^2$. After the normalisation $x^{m-1}$ and $x=y/n$ the scale is $x^{1/2-s}n^{1/2-s}=y^{1/2-s}$: no $n$ survives, which is the whole point of $x=y/n$. The shift of $e^{-i\psi}(A-B_n)$ to $\Re s=2-m$ crosses no gamma pole (the poles of $\Gamma(s+m-\tfrac12)$, $\Gamma(s+m-\tfrac32)$ have real part $\le\tfrac32-m$).

### 1.4 Entirety, mean square, variation `[derived]`

*Entirety.* After multiplying by $x^{m-1/2}$, every term with $k\le m-1$ is $O(x^{-\lambda})$ on $\Re s=1+\lambda$, and at $k=m$ the phase error is $O(\delta(1+\lvert s\rvert)e^{\delta\lvert t\rvert/2})$, also $O(x^{-\lambda})$. So $G_n(x)=\frac1{2\pi i}\int_{(1+\lambda)}(2\pi)^{-s}\Gamma(s+m-\tfrac12)(A-B_n)x^{-s}ds=O_{n,\lambda}(x^{-\lambda})+O(x^{m-1/2}\lvert S(n,\delta)\rvert)$, and the hypothesis makes the last term $O(x^{\nu/3})$. The Mellin transform is then holomorphic in $\Re s>0$. In $\Re s\le0$ each primitive twist is holomorphic by reflection ($\gamma(1-s)$ has no pole there, $1/\gamma(s)$ is entire, and a twist of an irreducible doublet is irreducible and non-trivial, hence regular on $\Re s\ge1$). So $A-B_n$ is entire. The step needs only $x^{m-1/2}S(n,\delta)=O(x^{-\lambda})$ for all $\lambda>0$.

*Mean square.* A prefix is a union of $O(\log H)$ aligned dyadic intervals; Cauchy–Schwarz and domination of the maximum by the sum over all intervals of a scale reduce to fixed intervals $I$ with $f_I(t)=\sum_{n\in I}(n/H)^{-it}$. On a unit interval $\sup\lvert f\rvert^2\ll\int(\lvert f\rvert^2+\lvert f'\rvert^2)$, the derivative only inserts $\log(n/H)\in[0,\log2]$, and $\int_{R-1}^{2R+1}\lvert f_I\rvert^2\ll(R+H\log 2H)\lvert I\rvert$ from $\lvert\log(j/k)\rvert\ge\lvert j-k\rvert/(2H)$. Summing intervals of a scale gives $(R+H\log2H)H$, then $\log H$ scales, the Cauchy–Schwarz factor $\log H$, the local count $\log R$ and the normalisation $H^{-2}$ give $(1+R/H)\log^4(2HR)$. Clustered ordinates are handled by the local count, not by a spacing assumption.

*Variation.* On $\xi=n/H\in[1,2]$ the weight is $\xi^{1/2-\sigma-(m-1)-iv}\exp(i\delta(\xi)(s-\tfrac12))$ with $\delta(\xi)=2\arcsin(y/(2H\xi))$ and $\lvert v\rvert\le1/B$; its modulus is $\ll_me^{-t/(2T)}$ and its $\xi$-derivative costs $O_m(1+R/T)$. Abel summation gives the factor $P_H(t)$ at the centre ordinate, and Cauchy on $\lvert s-\rho\rvert=1/B$ against the principal part gives exactly $J_\rho$; this is why $J_\rho$ carries the weights $B^{j-1}$. The slack $(X/H)^{\sigma-\beta}$ is at most $e$ for $R\ge H$ and at most $(H/R)^{1/4}$ for $R<H$.

### 1.5 Quantifiers, and where the exponent one is spent

Order: $\nu$ (hypothesis), then $r$, then $\lambda$ and $m$ with $D=m-2$ large in terms of $r$, then $y\to0$ with $H=\lfloor y^{-r}\rfloor$. Entirety is proved for each $n$ with any even $m\ge4$ and is a statement about $A-B_n$ alone, so choosing $m$ afterwards is not circular. All implied constants depend on $(\rho,\nu,r,m,\lambda)$ and never on $y$ or $n$. **Verdict: sound.**

The exponent one is spent twice and independently. (a) In §5.1 entirety needs $\sum_{\rm block}X^{\beta}J_\rho\ll R^{1/2+o(1)}$, obtained from Cauchy–Schwarz over $\asymp R\log R$ locations. (b) In §5.3 the block at $R\asymp T$ costs $H^{-1}T^{1-\nu/2}$. Lowering the threshold needs a new idea at both places; averaging over $n$ cannot help in (a), because entirety is needed for each $n$ separately and the kernel has no oscillation in $\delta$.

Residual exposure, stated exactly. None of these is a gap in the logic.

* The admissible-height construction ([L184](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L184)) is used through its citation; I did not re-read the cited lines.
* The uniformity in $n$ of the Stirling remainder on the reflected side ([L194](../wave-20/astra63_w20_r2_coach01_audit_and_booker_plancherel_41959.md#L194)) was checked only at the level of exponents: $q^{5/4}$ on $\Re s=\tfrac74$.
* The negative-half closure "$O_m(n^{5/4})$" was checked only as $n^{1/2-\sigma}$ on $-\tfrac34\le\sigma\le\tfrac74$ and its reflected analogue.
* "Choose $r$ integral" is unnecessary, and $(1+r)\nu/2>1$ is stronger than needed (§1.6).

### 1.6 Theorem A: a symmetric and a cheaper form `[derived; bookkeeping on top of §5; independent audit requested]`

Let $b_*=\inf\min(\beta,1-\beta)$ over polar locations of large height, so $0\le b_*\le\tfrac12$ and, by reflection, polar real parts approach $1-b_*$. Put $\tilde J_\rho=X^{\beta-1/2}J_\rho$.

**Theorem A.** Let $L$ be as in `0ff3957` §5, with a pole.

1. *(Symmetric mass.)* Suppose $\sum_{R\le t<2R}\tilde J_\rho^2\ll R^{-1-\nu}$ for some $\nu>0$. Then $A-B_n$ is entire for every $n$, and for every $r>0$ and $m\ge m_0(r)$, $F_m(y)\ll y^{\,rb_*-(1+r)(1-\nu)/2}\log^2(1/y)+y^{c}$. This is contradictory as soon as $\nu>\min(2b_*,1-2b_*)$. Consequently $\limsup_RR^{3/2+\epsilon}\sum_{R\le\pm t<2R}X^{2\beta-1}J_\rho^2=\infty$ for every $\epsilon>0$, and the exponent $1+\epsilon$ suffices when $b_*\in\{0,\tfrac12\}$.
2. *(The report's mass.)* Suppose $\sum_{R\le t<2R}J_\rho^2\ll R^{-1-\nu}$. Then $F_m(y)\ll y^{-1/2+(1+r)\nu/2}\log^2(1/y)+y^c$, and the argument closes as soon as $(1+r)\nu>2b_*$. In particular $(1+r)\nu>1$ always suffices (the report asks for $(1+r)\nu>2$), and a fixed angle ($r\downarrow0$) suffices when $\nu>2b_*$.

*Proof.* (1) The residue at fixed $n$ is $\ll X^{m-1+\beta}e^{-\delta X}J_\rho=X^{m-1/2}e^{-\delta X}\tilde J_\rho$, so the block sum is $\ll R^{m-1/2}e^{-\delta R}(R\log R)^{1/2}R^{-(1+\nu)/2}$ and §1.4 gives entirety; no reflection is used. §5.2 is unchanged. In §5.3 the averaged residue is $\ll H^{1/2}(R/T)^{m-1}e^{-c_2R/T}((H/R)^{1/4}+1)(X/H)^{\beta}P_H(t)J_\rho$ and $(X/H)^\beta J_\rho=X^{1/2}H^{-\beta}\tilde J_\rho\le X^{1/2}H^{-b_*}\tilde J_\rho$. With the mean square of $P_H$ a block $R\ge H$ costs $H^{-b_*}R^{(1-\nu)/2}(R/T)^{m-1}e^{-c_2R/T}\log^2(2HR)$; the sum is governed by $R\asymp T$, and $H=y^{-r}$, $T=y^{-1-r}$ give the bound on $F_m$. The Mellin transform of $F_m$ is then holomorphic in $\Re s>\tfrac12+(1+r)(1-\nu)/2-rb_*$, while poles approach $\Re s=1-b_*$ and are not cancelled by $\Gamma(s+m-\tfrac32)(s-1)^2$. A contradiction requires $\nu-2b_*+r(\nu-1+2b_*)>0$ for some $r>0$: let $r\to\infty$ if $\nu>1-2b_*$, and $r\downarrow0$ if $\nu>2b_*$. The maximum of $\min(2b,1-2b)$ is $\tfrac12$. (2) For $X\ge H$ a left pole costs $(X/H)^{\beta}\le(X/H)^{1/2}$ and a right pole, by reflection, $(X/H)^{\beta}X^{1-2\beta}J_{\rho^*}=(X/H)^{1-\beta}H^{1-2\beta}J_{\rho^*}\le(X/H)^{1/2}J_{\rho^*}$ at the same ordinate, hence with the same $P_H$. The block at $R\asymp T$ costs $H^{-1/2}T^{(1-\nu)/2}=y^{-1/2+(1+r)\nu/2}$, and a pole with real part above $1-(1+r)\nu/2$ exists iff $(1+r)\nu>2b_*$. ∎

*Thresholds.* Part 1 excludes $\sum\tilde J_\rho^2\ll R^{-1-\nu}$ for every $\nu>\nu_1$; part 2 closes the report's argument as soon as $(1+r)\nu>\nu_2$.

| $b_*$ | $0$ | $\tfrac18$ | $\tfrac14$ | $\tfrac38$ | $\tfrac12$ |
|---|---|---|---|---|---|
| $\nu_1=\min(2b_*,1-2b_*)$ | $0$ | $\tfrac14$ | $\tfrac12$ | $\tfrac14$ | $0$ |
| angle reaching $\nu_1$ | fixed, $r\downarrow0$ | fixed | any $r$ | moving, $r\to\infty$ | moving |
| $\nu_2=2b_*$ | $0$ | $\tfrac14$ | $\tfrac12$ | $\tfrac34$ | $1$ |

*Reading.* The report's hypothesis implies the symmetric one (left poles: $X^{2\beta-1}\le1$; right poles: reflection), so part 1 is a theorem under a weaker hypothesis with a larger exponent, and the two agree when all poles lie on $\Re s=\tfrac12$. Poles off the line are cheaper to exclude, and the interpolation parameter is exactly $r$: $r\downarrow0$ is the fixed-angle argument, $r\to\infty$ the moving-angle one. `[inferred, unverified]` Zero-density bounds for the Brauer denominators make off-line locations sparse ($\ll R^{Ab}$ in a block for $\min(\beta,1-\beta)\le b$), which should lower the weight on off-line locations further (Statement W in §6). Locations on the critical line keep exponent one in every version, so this does not shrink the core of `OBL-BOOKER-LAGUERRE`.

## 2. Hostile audit of `3d5fa8d` §1.2–1.3, and the home of `T1-mult`

### 2.1 §1.2 (literal split model): VERIFIED as a model theorem

Checked `[derived]`. *Gap ceiling:* $\lvert a_2\rvert\le2\sqrt2$ and $\lvert a_3\rvert\le2\sqrt3$ leave 5 and 7 rational integer traces; $a_{p^k}$ is monic of degree $k$ in $a_p$, so column $2^5$ lies in the span of columns $1,2,\dots,2^4$ and column $3^7$ in the span of $1,\dots,3^6$; $\langle32,2187\rangle$ has Frobenius number $32\cdot2187-32-2187=67765$ and $31\cdot2186/2=33883$ gaps. *Prime blocks:* for a pivot label $i\le b<q$ column $iq$ is $\operatorname{diag}(a_q)$ times column $i$, the adjugate of $P_0$ gives $\Delta a_q(f_j)e_j$, and $a_{q^2}=a_q^2-q$ forces $\max(\lvert a_q\rvert,\lvert a_{q^2}\rvert)\ge\sqrt q/2$; the indices $iq^2$ stay below $R$; the supply $\gg R^{3/4}/\log R$ per axis beats the overshoot $O(\sqrt R)$; the ratio 16 between scales keeps the prime ranges disjoint. *Rounding:* a vertex of the box intersected with the kernel has at most $g$ fractional coordinates, the image error is at most $gA$, and (2) of the report lifts it.

Hostile remarks.

1. **The asymptotic regime is empty for curves.** The hypotheses ($\mathbb Q$-split order, good recurrence at every prime) describe no infinite family of levels: the largest $\mathbb Q$-simple factor of $J_0(N)$ has dimension tending to infinity (Serre 1997, `[recalled]`), and by Lemma B2 below no rank-one system with the good recurrence at every prime is integrally closed. "Uniform asymptotic answer" is therefore an answer about the axioms. The report's own caveat ("Not a modular proof") is accurate; the section title is stronger than the theorem. The numbers 33,883 and 67,765 are properties of the axioms, not of any curve.
2. **Every constant is $\Delta=\lvert\det P_0\rvert$.** It is bounded only because the model is. Outside the model it is an unbounded arithmetic invariant, identified in Lemma B3.
3. **The mechanism does not degrade gracefully.** The axis blocks $\Delta a_q(f_j)e_j$ exist because the eigen-axes are rational. With irrational axes the adjugate is irrational and there is no integral axis block; the natural substitute, a positive Hecke element, is expensive: $T_q^2=T_{q^2}+qT_1$, so $T_{q^2}+2qT_1$ has spectrum in $[q,5q]$ but column height $2q$. `[derived]`

### 2.2 §1.3 (two-chain decoy): VERIFIED given the report's computed facts

Checked `[derived]`. With Boolean $a_2$: $a_4=a_2^2-2=a_2-2$, so $X_4=X_2-2X_1$, and $a_8=a_2a_4-2a_2=-3a_2$, so $X_8=-3X_2$. Then $(q^{-4}-q^{-2}+2q^{-1})^2=q^{-8}-2q^{-6}+4q^{-5}+O(q^{-4})$, regular terms entering only from $q^{-4}$. A completion would be a relation $X_8-2X_6+4X_5+\sum_{n\le4}c_nX_n=0$, hence a relation among $X_1,X_2,X_3,X_5,X_6$ with coefficient $-2$ on $X_6$; these are pivots ($4\nmid n\le1365$). Genus $(343-1)(4-1)-2=1024$ and gap count $1365-341=1024$ agree. Not re-verified: the computed parts (the full modular minor, the tag counts $22,36,46,87$, the inverse norms, the integers $\lambda$, $\lambda_-$) and the Bertini step.

The decoy fails at the first place a product can be tested (order $8=2\cdot4$, the square of the first non-gap). That is an argument for making the leading-term product test a standard regression for decoys. It is also the limit of the test: by Lemma B2 it is empty at rank one.

### 2.3 Proposition B1: the object `[derived]` + `[recalled]`

Let $V\subset q\,\mathbb C[[q]]$ have dimension $g$, and let $\operatorname{Rel}(V)=\{\sum_{n\ge1}c_nq^{-n}:\sum_nc_na_n(f)=0\ \forall f\in V\}$, the relations among the columns $X_n$. A **ring lift** of $V$ is a $\mathbb C$-subalgebra $W\subset\mathbb C((q))$ with $W\cap\mathbb C[[q]]=\mathbb C$ whose principal parts are exactly $\operatorname{Rel}(V)$.

1. $W_N=H^0(X_0(N)\setminus\{\infty\},\mathcal O)$ is a ring lift of $S_2(\Gamma_0(N))$. The differential $\phi f\,dq/q$ has its only pole at $\infty$, with residue $\sum_nc_na_n(f)$, and Riemann–Roch gives $\dim\{\phi:\operatorname{ord}_\infty\phi\ge-m\}/\mathbb C=m-\operatorname{rank}(X_1,\dots,X_m)$.
2. (Krichever correspondence; Mumford 1978, Segal–Wilson 1985, Mulase 1990, `[recalled]`.) Ring lifts of $V$ correspond to triples $(C,P,q)$: an integral projective curve of arithmetic genus $g$, a smooth point, a formal parameter at it, with $V\,dq/q$ the expansions of $H^0(C,\omega_C)$ and $W=H^0(C\setminus P,\mathcal O)$.
3. So there is a strict hierarchy of axioms: existence of a ring lift (the rows are the regular differentials of a pointed curve) ⟹ leading-term `T1-mult` (the coefficients of a product above the larger pole order are those of a relation) ⟹ additive `T1` (the pole orders form a semigroup). Neither arrow reverses. The §1.3 decoy passes `T1` and fails `T1-mult`. A generic $V$ of dimension two has gaps $\{1,2\}$, so both tests are vacuous for it, yet by item 2 it has no ring lift: with $\omega_1=du$ and $h=\omega_2/\omega_1$, a ring lift makes $h$ and $dh/du$ two functions on one curve, hence $F(h,dh/du)=0$ for some polynomial $F$, which a generic germ violates. This is weight two only, as Carbon's Lemma C.2 in `5c23abe` already records: the Serre-dual carrier is a ring in no other weight.
4. It is not the canonical ring. That ring multiplies the rows and raises the weight; `T1-mult` multiplies relations, in weight zero. The two meet in the residue pairing between $W_N$ and the $W_N$-module $H^0(X_0(N)\setminus\{\infty\},\Omega^1)$, which contains $S_2\,dq/q$: $\operatorname{Rel}$ is the set of principal parts orthogonal to $S_2\,dq/q$. The log differential algebra enters only through $\theta=q\,d/dq$, which maps $W_N$ into that module as the exact differentials (H-4).

### 2.4 Lemma B2: at rank one, closure over $\mathbb C$ is empty and closure over $\mathbb Z$ is geometric origin

Let $a=(a_n)_{n\ge1}$ be integers with $a_1=1$, $f=\sum a_nq^n$ and $\ell_a(q)=\sum a_nq^n/n$, so $d\ell_a=f\,dq/q$.

1. `[derived]` **Over $\mathbb C$ a ring lift always exists.** For every lattice $\Lambda$ take $W_\Lambda=\mathbb C[\wp_\Lambda(\ell_a(q)),\wp_\Lambda'(\ell_a(q))]$. Indeed $u=\ell_a(q)=q+\dots$ is a formal parameter, $\mathbb C[\wp,\wp']\cap\mathbb C[[u]]=\mathbb C$, an elliptic function has residue sum zero so its principal part annihilates $du$, and the pole orders are all integers except $1$, which is the codimension of $\operatorname{Rel}$. Integer rows with $\lvert a_p\rvert\le2\sqrt p$ and good recurrences are uncountable and geometric ones countable, so **complex ring closure cannot be the missing arithmetic axiom**.
2. `[derived]` **Integral closure is a Weierstrass model.** Call a ring lift *integral* if it is generated by $x=q^{-2}+\dots$ and $y=\pm q^{-3}+\dots$ in $\mathbb Z((q))$. One exists iff there is a Weierstrass cubic $\mathcal E/\mathbb Z$ whose formal group is strictly isomorphic over $\mathbb Z$ to the formal group with logarithm $\ell_a$. (⇒) Reduce $y^2-x^3$ by integer multiples of $xy,x^2,y,x$; leading coefficients are units, the remainder has pole order at most one, order one is a gap, and $W\cap\mathbb Z[[q]]=\mathbb Z$. So $(x,y)$ is a $\mathbb Z[[q]]$-point of a cubic over $\mathbb Z$, $z=\pm x/y=q+\dots$ (the sign of $y$) is an integral change of parameter, and the invariant differential annihilates the principal parts, hence equals $\pm f\,dq/q$. (⇐) Transport $x,y$ along the isomorphism.
3. `[recalled]` (Honda 1968–70, Hill 1971; Tate; Faltings; modularity.) If $a$ is multiplicative with Euler factors of degree at most two, item 2 holds iff the factor at each $p$ is the one read from $\mathcal E\otimes\mathbb F_p$: $1-a_pX+pX^2$ with $a_p=p+1-\#\mathcal E(\mathbb F_p)$ at a smooth fibre, $1\mp X$ at a node, $1$ at a cusp. Consequently:
   * an integrally closed row with at least one factor of degree two agrees at almost all primes with a rational weight-two newform;
   * **no row with the good recurrence at every prime is integrally closed** (no elliptic curve over $\mathbb Q$ has good reduction everywhere, and a singular generic fibre gives degree-one factors), so the literal model of §1.2 is disjoint from integral closure at rank one;
   * **replacing good factors by different good factors on any non-empty set of primes of density zero destroys integral closure**: two elliptic curves whose $a_p$ agree on a set of density one are isogenous, hence have the same good primes and the same $a_p$ at each of them. Such a relabeling changes no density, no additive test and no complex closure test.

*Check (degenerate case).* The constant row $a_n=1$ has $\ell_a=-\log(1-q)$, and $x=q^{-2}-q^{-1}$, $y=q^{-3}-2q^{-2}+q^{-1}$ satisfy $y^2+xy=x^3$, the nodal cubic with factor $1-X$ at every prime. Here $W=\{P(q^{-1}):P\in\mathbb C[s],\ P(0)=P(1)\}$, whose principal parts are exactly $\{\sum c_nq^{-n}:\sum c_n=0\}=\operatorname{Rel}$, and $z=x/y=q/(1-q)$. So integral closure does not force factors of degree two, which is why the first consequence needs one.

*Reading.* The integral ring lift is the object in which "an Euler factor at every prime" becomes one global geometric structure: the $\mathbb Z_p$-isomorphism class of the formal group is the factor at $p$, and the curve over $\mathbb Z$ ties them together. This is the weight-two, rank-one shadow of the thin-prime relabeling of `3d5fa8d` §4.2: there the relabeled data pass every coherence test and are not a Galois representation; here they pass every test over $\mathbb C$ and fail over $\mathbb Z$.

### 2.5 Lemma B3: the pivot index is the cusp Wronskian `[derived]`

Let $N$ be squarefree, $f_1,\dots,f_g$ a $\mathbb Z$-basis of $S_2(\Gamma_0(N),\mathbb Z)$, $X_n=(a_n(f_j))_j\in\mathbb Z^g$, $G=\{n_1<\dots<n_g\}$ the pivot (gap) set at $\infty$, and $\Delta_{\underline n}=\lvert\det(X_{n_1},\dots,X_{n_g})\rvert$ for a $g$-subset $\underline n$.

1. $\Delta_G=[\mathbb T:\bigoplus_{n\in G}\mathbb ZT_n]$, by the perfect pairing $\mathbb T\times S_2(\mathbb Z)\to\mathbb Z$, under which $X_n$ is $T_n$.
2. With $\theta=q\,d/dq$, Cauchy–Binet gives $\mathcal W:=\det(\theta^{i-1}f_j)=\sum_{\underline n}\pm\Delta_{\underline n}V(\underline n)\,q^{\lvert\underline n\rvert}$, $V$ the Vandermonde. The pivot set is the unique minimum-weight basis of the column matroid, so $\mathcal W=\pm\Delta_GV(G)\,q^{\lvert G\rvert}+\dots$, and $\mathcal W$ is a cusp form of weight $g(g+1)$ on $\Gamma_0(N)$.
3. If $h_1,\dots,h_g$ are the normalised eigenforms of the full Hecke algebra, then $\Delta_{\underline n}\sqrt{\lvert\operatorname{disc}\mathbb T\rvert}=\lvert\det(a_{n_i}(h_k))_{i,k}\rvert$. (For the basis $\tau_j$ of $\mathbb T$ dual to $f_j$, $h_k=\sum_j\chi_k(\tau_j)f_j$ and $\det(\chi_k(\tau_j))^2=\operatorname{disc}\mathbb T$.)
4. A prime $\ell$ divides $\Delta_G$ iff the gap sequence of $\infty$ on $S_2(\mathbb Z)\otimes\mathbb F_\ell$ differs from $G$.
5. For a rational newform $f$ with row $a$, and $C$ a $\mathbb Z$-basis of $S_2(\mathbb Z)\cap f^\perp$: $r\,\Delta_{\underline n}=\lvert\det(a;C)_{\underline n}\rvert$ for every $\underline n$, where $r$ is the congruence number.

*Check at level 37.* A $\mathbb Z$-basis is $h_b=q+q^3-2q^4+\dots$ and $(h_b-h_a)/2=q^2+2q^3-2q^4+\dots$; $G=\{1,2\}$, $\Delta_G=1$; $\det\begin{pmatrix}1&1\\-2&0\end{pmatrix}=2=\sqrt{\operatorname{disc}\mathbb T}$; and $\det(a;C)_{\{1,2\}}=\det\begin{pmatrix}1&-2\\1&0\end{pmatrix}=2=r$.

*Use.* (α) The constant of §1.2 is $\Delta_G\sqrt{\lvert\operatorname{disc}\mathbb T\rvert}$ for eigenrows. (β) Prefix supports reach only the sublattice of index $\Delta_G$ in $\mathbb T$; the "late changes of index" of §1.2 are the composition factors of that quotient. (γ) `[inferred]` The level-1218 contrast in [`3d5fa8d` §2](../wave-20/astra63_w20_r2_t1_semigroup_polar_and_coherence_lift.md#L56-L138), prefix height 66–159 against adaptive 1–2, is what item 1 predicts if $\Delta_G(1218)$ is large while some window minor $\Delta_{\underline n}$ is $1$ or $2$. Item 4 says which primes to expect. This is checkable (§6, ATT-1).

### 2.6 Can ring closure bound $\mu(L_0(S))$? Not by itself

1. Closure over $\mathbb C$ is invariant under $q\mapsto q+c_2q^2+\dots$ and holds for every pointed curve; $\mu$ and $\lambda$ depend on the $\mathbb Z$-structure of $q$. Nothing about $\mu$ follows from it.
2. Closure over $\mathbb Z$ produces integral relations multiplicatively, $\operatorname{pp}(W_N\cap\mathbb Z((q)))\subset L_0$, and the height of a product is governed by the regular tails of the factors. `[inferred]` Those tails are Kloosterman–Bessel sums: polynomially bounded while (pole order)·(index) $\ll N^2$, of size $\exp(4\pi\sqrt{mn}/N)$ beyond. Products stay cheap only inside the window $M\ll N^{1+o(1)}$.
3. A covering radius asks that *every* real relation be near an integral one. Transference, already in the corpus ([spar5](../wave-20/astra63_w20_spar5_polar_duality_allcusps_and_w1_gap.md#L39-L47)), turns that into the first dual minimum at a cost of the dimension, $\tfrac1{2\lambda}\le\mu\le C\lvert S\rvert\log\lvert S\rvert/\lambda$, and since $\lambda\le1$ it can never return the bounded $\mu$ of §1.2.

So the role of ring closure is to **certify the model** (it removes decoys, decisively so over $\mathbb Z$), and the bridge to $\mu$ is a different object: a local limit theorem for signed sums of Hecke operators, whose only obstructions are resonances at torsion phases (Proposition D in §5).

## 3. What unifies the three obligations

### 3.1 The pattern

| Obligation | Proved half | Decoy that satisfies the proved half | What the decoy lacks |
|---|---|---|---|
| `OBL-THETA-ABS` | product-formula floor $E_m\ge0$, Minkowski ceiling $E_m\le D_L/2+O(1)$; the local half of Riemann–Hurwitz ([Theorem S.1](../wave-20/fable52_w20_discovery_cstar_e1_arithmetic_rh.md#L145-L156)) | inseparable base change in characteristic $p$ (`5c23abe` Theorem B.1); `S1b` against primewise payment | a global total bounding all local depths (Theorem S.3: there is no invariant total) |
| `OBL-PET-REP` | $r/D\le t$; the semigroup; leading-term `T1-mult` | the two-chain decoy; every rank-one multiplicative row (B2.1) | an integral ring lift |
| `OBL-BOOKER-LAGUERRE` | the mass lower bound (`0ff3957` §5, Theorem A) | thin-prime relabeling (`3d5fa8d` §4.2); the nonreflecting prefix-patched Euler product (row 4 of the [Carbon matrix](../wave-20/carbon_w20_ext_november_unused_ast_scholze_ks_and_ruachtov.md#L156-L166)) | the functional equations of all additive twists, i.e. $A-B_n$ entire for every $n$ |

In each row the proved half is local or additive, and the decoy is a system of Euler data with no global *integral* multiplicative structure.

### 3.2 Counterexample to the coherence ansatz `[derived]` from Lemma B2

**Ansatz.** Local Euler data that pass every additive, density and complex-multiplicative coherence test have geometric origin.

**Refuted at rank one, weight two.** By B2.1 every integer row with $a_1=1$ passes `T1`, leading-term `T1-mult` and full ring closure over $\mathbb C$; rows with good recurrences and Hasse bounds are uncountable; by B2.3 exactly those with an integral lift are geometric, and replacing good factors of a geometric row by different good ones on a non-empty set of primes of density zero gives a row that passes all the listed tests and is not geometric.

**Axioms that survive.** Pillar 2: integrality of the multiplicative closure. Pillar 3: the whole family of additive-twist functional equations (one twist is not enough; §5.1 uses every integer $n$). Pillar 1: nothing local survives, and the corpus already has this: honest derivations see only the different, and one-prime Frobenius derivatives carry no archimedean size (Carbon matrix, row 1; Theorems E and S of the Fable report). I add only the binding of §3.3.

`[inferred]` The three surviving axioms are one statement in three languages: the factors at all primes are local shadows of a single object over $\mathbb Z$ (a curve, a Galois representation, a metrised line bundle on the arithmetic base), and what each wall lacks is the passage from "for every $p$" to "over $\mathbb Z$". The evidence is one theorem (B2), one theorem under the Galois hypothesis (the identities of §5), and one proved failure (Theorem S.3).

### 3.3 Lemma C: the archive's $(1,2)$ clause implies the parity form `[derived]`

`[read]` [`SharpMordellConjecture.lean` L611–L626](../../statements_only/statements_only/SharpMordellConjecture.lean#L611-L626): for all $\gamma,n,r$ with $1\le n$, $1\le r$, $3<2\gamma+n$, every $\epsilon>0$ and every $\psi$-height $h$ there is $C$ with `h F P ≤ (1 + ε) * P.conductor + C` for all $F$ with `finrank ℚ F ≤ r` and all pairs of genus $\gamma$ and degree $n-1$; `Pair.conductor` is $\big(\sum_{l\ \mathrm{bad}}\log Nl+\log\lvert\operatorname{disc}F\rvert\big)/[F:\mathbb Q]$; `IsPsiHeight` is the height of the marked point for the relatively ample `Φ.log` on a family with finite moduli.

**Lemma C.** Read the bad set of $(E_1;O,P)$, away from $2$, as the places where $P$ meets $O$ (this reading of `Pair.bad` is an assumption; see `audit_needed`). Write $m_v$ for the contact order, $N^{(1)}_O(P)=\sum_{m_v>0}\ell_v$ and $d_F=\log\lvert\operatorname{disc}F\rvert/[F:\mathbb Q]$. Then `SharpMordell` at $(\gamma,n)=(1,2)$ on the constant curve $E_1$ reads

$$\text{(a)}\quad \tfrac12h(x(P))\le(1+\epsilon)\big(N^{(1)}_O(P)+d_F\big)+C,$$

and (a) implies the project's parity form $\text{(b)}\ \tfrac14h(x(P))\le(1+\epsilon')\big(d_F+\tfrac12\sum_{m_v\ \mathrm{odd}}\ell_v\big)+C'$.

*Proof.* For integers $m\ge0$, $\min(m,1)\le\tfrac m2+\tfrac12[m\ \mathrm{odd}]$, and $\sum_vm_v\ell_v\le h_{(O)}(P)+O(1)=\tfrac12h(x(P))+O(1)$. Hence $N^{(1)}_O\le\tfrac14h(x(P))+\tfrac12\sum_{m_v\,\mathrm{odd}}\ell_v+O(1)$; insert this in (a) and absorb $\tfrac{1+\epsilon}4h(x(P))$ on the left. ∎

*Strictness.* If every contact has order three, (a) gives $h\le(3+o(1))d_F$ and (b) only $h\le(6+o(1))d_F$. Over function fields (a) is Riemann–Hurwitz itself, $e\le2g-2+\#P^{-1}(O)$, and (b) is Riemann–Hurwitz after the parity step, which is the route of the corpus proof of A1e. So (a) is the sharp fixed-curve statement and the parity form is its shadow. The converse is not direct: it goes through abc and Vojta for curves (van Frankenhuijsen, `[recalled]`).

`[inferred]` The other two bindings of the same clause: at $(0,4)$ it is abc with coefficient one on the root discriminant, uniformly in bounded degree (compare `AbcInequalityFields.SharpInequalityAt`, already bound by the corpus); at $(\gamma\ge2,1)$ it is Vojta's inequality on the universal curve.

## 4. The 41 archive files through the base-space lens

### 4.1 `[read]`

| Fact | Where |
|---|---|
| There is no `FreyCurves.lean` and no modular-degree statement among the 41 files. `Modular` occurs only inside `open scoped` at `SzpiroConjecture.lean:168` and `SzpiroConjectureSharp.lean:209`; `Frobenius` occurs only in `ArtinHolomorphy.lean` | grep over the 41 files |
| `ArtinConjecture`: irreducible non-trivial $\rho$, `Differentiable ℂ f`, `HasProd` for `1 < s.re`. The arithmetic datum is `IsFrobeniusAt`: `σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q` | [`ArtinHolomorphy.lean` L27–L51](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51) |
| `der : Basis (Fin n) K (Derivation ℚ K K)`; `logJacobian u = det (der j (u i) / u i)`; `Site.D` with its `dual` condition | [`BombieriLangHeights.lean` L78, L100, L176–L187](../../statements_only/statements_only/BombieriLangHeights.lean#L78-L187) |
| `wedge` on `KaehlerDifferential.D k V.K`; `IsCanonical`, `IsNormalCrossings`; `Inequality`; `logRoot F = log\|discr F\| / finrank ℚ F`; bounded-degree error `logRoot F + (B + weilTerm S ε N)`; all-degree error `2 ^ B * (B + weilTerm S ε N) * log (2 * finrank ℚ F) ^ B * (1 + logRoot F)` | [`VojtaConjecture.lean` L134–L164, L322–L345](../../statements_only/statements_only/VojtaConjecture.lean#L322-L345) |
| `IsLogarithmic`: `ω = c • power k m (u⁻¹ • D k K u)`; `NodalFamily` with `θ : Ω[X.functionField⁄Base π]`; `PointedFamily.log y = Φ.c y / Φ.f y`; `PsiFibre : ∃ h, IsPsiHeight 0 4 h` | [`SharpMordellConjecture.lean` L413–L414, L502–L514, L561, L628](../../statements_only/statements_only/SharpMordellConjecture.lean#L413-L628) |
| `InLogLattice`: top wedge of `(u)⁻¹ • D u` | [`LangSilvermanConjecture.lean` L53–L58](../../statements_only/statements_only/LangSilvermanConjecture.lean#L53-L58) |
| `Closed`: `D (ω.value a o x D') - D' (ω.value a o x D) = ω.value a o x ⁅D, D'⁆` | [`EffectiveFaltingsCosets.lean` L143–L146](../../statements_only/statements_only/EffectiveFaltingsCosets.lean#L143-L146) |
| `BoundsWith`: four inequalities in `κ`, `δ`, `Δ = log\|discr F\|`, `nu`, `tau` | [`BogomolovMiyaokaYau.lean` L280–L288](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L280-L288) |
| `Derivation` also in `ShafarevichVarieties.lean` (L74, L79, L187) and `UniformBombieriLang.lean` (L42, L47) | grep |
| Census: 15 of the 41 files use differential vocabulary (`Derivation`, `KaehlerDifferential`, `Ω[…]`, `formsOn`, `IsLogForm`, `InLogLattice`, `LogForms`): `BogomolovMiyaokaYau`, `BombieriLangConjecture`, `BombieriLangHeights`, `BombieriLangHypersurface`, `EffectiveFaltingsCosets`, `EffectiveMordell`, `EffectiveShafarevich`, `HeightConjecture`, `LangSilvermanConjecture`, `ShafarevichVarieties`, `SharpMordellConjecture`, `UniformBombieriLang`, `UniformMordellCount`, `UniformMordellCountSharp`, `VojtaConjecture`. The other 26 use none; among them are the three `AbcInequality*` files, both `Szpiro*` files and the three analytic files | grep |
| 23 files mention `discr`; 4 mention `conductor` (`EffectiveShafarevich`, `SharpMordellConjecture`, `SzpiroConjecture`, `SzpiroConjectureSharp`); 2 mention a period domain (`periodPoints`, `hermitianDomain`: `ZilberPinkConjecture`, `ZilberPinkHeights`) | grep |

### 4.2 `[derived]` dictionary entry

$\log\lvert\operatorname{disc}F\rvert=\log\#\Omega^1_{\mathcal O_F/\mathbb Z}$ (the Kähler different equals the different because completions are monogenic), and $\operatorname{Der}_{\mathbb Z}(\mathcal O_F,M)=0$ for torsion-free $M$. So the discriminant term printed in every archive inequality is the degree of the absolute cotangent sheaf of the arithmetic base, the analogue of $2g-2$. The corpus has already shown that this sheaf alone cannot carry a proof (it is supported on ramified primes and `S1b` puts the height elsewhere); the entry is recorded here only as the reading of the printed term.

### 4.3 `[inferred]`

* **H-1 (one log-canonical degree).** Every differential object in the archive is relative to the ground field (`Derivation ℚ K K`, `Ω[K⁄k]`, `Ω[X.functionField⁄Base π]`). The arithmetic direction enters through exactly two scalars, a truncated count and `log|discr F|`. In the base-space reading they are the boundary part and the interior part of one log-canonical degree: truncated contact with the boundary of $\overline{\mathcal M}_{\gamma,n}$, and $\deg\Omega^1$ of the arithmetic base. `SharpMordell` is then "$\psi$-height $\le(1+\epsilon)$ · log-canonical degree of the base", Riemann–Hurwitz for the classifying map.
* **H-2 (coefficient one is the whole demand).** In bounded degree the archive never asks for more than coefficient one on `logRoot F`; in unbounded degree it asks only for a `log(2·finrank)^B` multiple. `OBL-THETA-ABS` in the limit $m\to\infty$ is the bounded-degree Vojta clause for the curve $F_4$ with $D=0$: by Minkowski $E_m/m\to0$, so the lattice statement contains nothing beyond the scalar inequality.
* **H-3 (what the lens says about Frobenius).** The analytic files carry no differential structure; their one arithmetic datum is `IsFrobeniusAt`. Lemma B2 shows what the lens says about that datum in the one case with a curve: the Frobenius at $p$ is the $\mathbb Z_p$-class of a formal group, and the global object is a ring of functions over $\mathbb Z$ on the punctured curve. For even Artin representations no such curve is known, which is why Pillar 3 has only the analytic converse route.
* **H-4 (the honest derivation on the modular base).** $X_0(N)$ carries $\theta=q\,d/dq$ (the isomorphism $\omega^{\otimes2}\cong\Omega^1(\log\mathrm{cusps})$), and the cusp Wronskian of Lemma B3 is its $g$-jet determinant. What this derivation sees of `OBL-PET-REP` is $\Delta_G$ and its prime factorisation (B3.4). It sees $r$ only as an index: $\mathcal W(a;C)=\pm r\,\mathcal W(f_\bullet)$ and $\mathcal W(h_\bullet)=\pm\sqrt{\operatorname{disc}\mathbb T}\,\mathcal W(f_\bullet)$, so $r$ is a ratio of contents, not a jet invariant.
* **H-5 (no archive carrier for AXD).** The archive has no statement about modular degree or Frey curves, so `ANCHOR-AXD` cannot be bound to a file. The nearest printed objects are the conductor in `SzpiroConjecture*.lean` and `SharpMordell`.
* **H-6 (where the archive prints a base space).** The three `AbcInequality*` files and both `Szpiro*` files state radical and conductor inequalities with no differential vocabulary. The log-canonical form of abc is printed in two other places: `SharpMordell` at $(0,4)$ (`PsiFibre`), the family in which Lemma C sits, and the `AbcStatement` of `BombieriLangHeights.lean`, which is written with `Derivation ℚ K K` and `logJacobian`. The only base spaces printed as such are the period domains of the two Zilber–Pink files, and no anchor lives there. So within the archive the base-space reading of the Diophantine anchors is carried by the $\psi$-height inequality and the log-Jacobian statement, and the analytic anchors have no base-space reading at all.

## 5. Smallest remaining obligations

| Pillar | Obligation | What blocks it right now | Smallest next statement |
|---|---|---|---|
| 1 | `OBL-THETA-ABS` | no global object bounds the sum of local depths; every lattice form equals the scalar inequality | (a) of Lemma C on $E_1$ for $[F:\mathbb Q]\le r$ |
| 2 | `OBL-PET-REP` | no certified model axiom beyond leading-term tests; no dimension-free route from phases to $\mu$; no bound on $r$ at all | IKR$_2$ at level 37; resonance sum below one in a window with (S) |
| 3 | `OBL-BOOKER-LAGUERRE` | no upper bound on any principal part | one-sided $\sum X^{2\beta-1}J_\rho^2\ll R^{-3/2-\nu}$ or $\sum J_\rho^2\ll R^{-1-\nu}$ |

**O1 (Pillar 1).** The scalar inequality $h(u)\le D_L+\delta h(v)+C(n,\delta)$ along the tower, equivalently (a) of Lemma C on $E_1$ in the relevant bounded degree. By H-2 no lattice refinement is smaller. A proof must fail over $\mathbb F_p(t)$ and cannot be a sum of local payments (`5c23abe` Theorem B.1, `S1b`); by Theorem S.3–S.4 of the Fable report the one place where number fields differ from characteristic $p$ is the transformation law under $[k]$: ramification shifts by $\log\lvert k\rvert$ while the height is multiplied by $N(k)$. This review reduces O1 no further; it supplies only the sharper target (a).

**O2a (Pillar 2, certification).** Integral Krichever rigidity in rank $g\ge2$ (IKR$_g$): a saturated rank-$g$ lattice $V_{\mathbb Z}\subset q\,\mathbb Z[[q]]$ with an eigenbasis whose Euler factors have degree at most two admits a ring lift generated in $\mathbb Z((q))$ only if it is the lattice of regular differentials of a pointed curve over $\mathbb Z$ whose Jacobian has those factors. Proved for $g=1$ (B2). For $g\ge2$ closure over $\mathbb C$ is already restrictive (after normalising $\omega_1=du$, the germ $\omega_2/\omega_1$ must be a function on a curve of genus $g$), so the test has two stages.

**O2b (Pillar 2, the bound).** The resonance criterion of Proposition D.4.

**O3 (Pillar 3).** An upper bound on principal parts on one side: $\sum_{R\le t<2R}J_\rho^2\ll R^{-1-\nu}$, or by Theorem A.1 $\sum_{R\le t<2R}X^{2\beta-1}J_\rho^2\ll R^{-3/2-\nu}$. Nothing in the corpus bounds a principal part from above; the bound available from admissible heights is $\exp(O(\log^2X))$. In Brauer form $L=\mathcal N/\mathcal D$ the coefficient at a simple zero of $\mathcal D$ is $\mathcal N(\rho)/\mathcal D'(\rho)$, so O3 says that zeros of $\mathcal D$ are zeros of $\mathcal N$ to relative precision $X^{-1-\nu/2}$ in root mean square, and §5 says that such near-coincidence forces exact coincidence. The lower jaw is complete for this method. The upper jaw has no candidate mechanism, here or in the reports I read.

### Proposition D: a local-limit bridge to the covering radius

`[derived]` in the crude form (items 1–3); `[inferred]` for the resonant refinement (item 4). Independent audit requested.

Let $\Lambda\subset\mathbb R^g$ be a lattice generated by $v_1,\dots,v_Q$ and $X$ the matrix with these columns. Let $\epsilon_n$ be independent and uniform on $\{-1,0,1\}$, $S=\sum_n\epsilon_nv_n$, $\Sigma=\tfrac23\sum_nv_nv_n^{t}$, $\Phi(\xi)=\sum_n\lVert\langle\xi,v_n\rangle\rVert_{\mathbb R/\mathbb Z}^2$ and $\hat\mu(\xi)=\prod_n\tfrac13(1+2\cos2\pi\langle\xi,v_n\rangle)$. Then $\hat\mu$ is $\Lambda^\vee$-periodic, $\lvert\hat\mu\rvert\le e^{-c\Phi}$ with an absolute $c>0$, and

$$P(S=v)=\operatorname{covol}(\Lambda)\int_{\mathbb R^g/\Lambda^\vee}\hat\mu(\xi)\,e(-\langle\xi,v\rangle)\,d\xi\qquad(v\in\Lambda).$$

1. **Crude form.** Assume (S) $\max_nv_n^{t}\Sigma^{-1}v_n\le c_1(g\log Q)^{-2}$ and (PH) $\Phi(\xi)\ge C_0\,g\log Q$ whenever $\xi$ is at $\Sigma$-distance more than $\sqrt{C_0g\log Q}$ from $\Lambda^\vee$, where $\operatorname{covol}(\Lambda)\ge1$, $C_0$ is large in terms of $\log\max_n\lvert v_n\rvert/\log Q$, and $c_1$ is small in terms of $C_0$. Then every $v\in\Lambda$ with $v^{t}\Sigma^{-1}v\le g$ is $\sum_nc_nv_n$ with $c\in\{-1,0,1\}^Q$, and $\mu(\ker X\cap\mathbb Z^Q)\le2$.
   *Proof.* Tilt the signs so that the mean is $v$: give $\epsilon_n$ the probabilities $\tfrac13\pm\tfrac12m_n$ for $\pm1$, with $m_n=\tfrac23\langle\Sigma^{-1}v,v_n\rangle$. Then $\sum_nm_nv_n=v$, and $\lvert m_n\rvert\le\tfrac23\sqrt g\,(v_n^{t}\Sigma^{-1}v_n)^{1/2}$ is tiny by (S). The factor of the characteristic function becomes $\tfrac13(1+2\cos2\pi\theta)+im_n\sin2\pi\theta$, which still has modulus at most $e^{-c\lVert\theta\rVert^2}$. The tilt recentres the Gaussian at $v$, so no factor $e^{-v^{t}\Sigma^{-1}v/2}$ is lost against the error terms. Near $\Lambda^\vee$ the integrand is $\exp(-2\pi^2\xi^{t}\Sigma\xi)(1+O(C_0^2c_1))$: the quartic error is at most $\max_n\langle\xi,v_n\rangle^2\cdot\sum_n\langle\xi,v_n\rangle^2$, and the cubic one is smaller by the size of $m_n$. So the near zone contributes $\operatorname{covol}(\Lambda)(2\pi)^{-g/2}(\det\Sigma)^{-1/2}$ up to a factor close to one. The far zone contributes at most $\sup_{\rm far}\lvert\hat\mu\rvert\le e^{-cC_0g\log Q}$, since the torus has volume $\operatorname{covol}(\Lambda)^{-1}$. As $\tfrac12\log\det\Sigma\le g\log(Q\max_n\lvert v_n\rvert)$, the main term wins and $P(S=v)>0$. For the covering radius, round a real $x\in\ker X$ coordinatewise at random without bias: the image error $v=X(x'-x)$ lies in $\Lambda$ and has $\mathbb E\,v^{t}\Sigma^{-1}v\le\tfrac38g$, so some rounding has $v^{t}\Sigma^{-1}v\le g$; subtract a height-one lift of $v$. ∎
2. **Meaning for the Hecke lattice.** For $\Lambda=\mathbb T$, $v_n=T_n$: $\Lambda^\vee=S_2(\Gamma_0(N),\mathbb Z)$ and $\langle\xi,T_n\rangle=a_n(F_\xi)$ with $F_\xi=\sum_k\xi_kh_k$. So (PH) is a **stability form of the $q$-expansion principle**: a real cusp form whose first $Q$ coefficients have total squared distance less than $C_0g\log Q$ from $\mathbb Z$ is $\Sigma$-close to an integral cusp form. Unlike transference, the criterion loses no factor of the dimension.
3. **Crude (PH) fails in short windows.** If $f\in S_2(\mathbb Z)$ comes from an elliptic curve with a rational point of order two, then $a_p(f)$ is even at every good odd $p$ and $a_{p^k}\equiv a_{p^{k-2}}\pmod2$, so $a_n(f)$ is odd only for $n=m^2b$ with $b$ supported on $2$ and the bad primes. Hence $\Phi(f/2)=\tfrac14\#\{n\le Q:a_n(f)\ \mathrm{odd}\}\ll_f\sqrt Q$ (the sum of $b^{-1/2}$ over such $b$ converges), while under (S) the point $f/2$ lies in the far zone, so (PH) would need $\sqrt Q\gg g\log Q$. Level 14 has such a form, so the old part of level 1218 does too.
4. **Resonant refinement** `[inferred]`. A point such as $f/2$ is an isolated resonance: it has its own Gaussian neighbourhood and contributes the relative term $\hat\mu(\zeta)e(-\langle\zeta,v\rangle)$ to $P(S=v)$. In the toy case $\Lambda=\mathbb Z$ with one odd generator and the rest even, odd and even values have total probabilities $\tfrac23$ and $\tfrac13$, which is the factor $1-\tfrac13(-1)^v$ given by $\hat\mu(\tfrac12)=-\tfrac13$. So the expected criterion is that the **resonance sum** $\sum_{\zeta\ne0}\lvert\hat\mu(\zeta)\rvert$ over torsion phases stays below one. For 2-torsion it equals $\mathcal R_2(Q)=\sum_{0\ne f\in S_2(\mathbb F_2)}3^{-\mathrm{wt}_Q(f)}$, the weight enumerator at $\tfrac13$ of the mod-2 expansion code of the cusp. **The obstruction to bounded lifting height in the modular case is the supply of low-weight words in the mod-$k$ expansion codes, first of all 2-adic lacunary forms.**

What Proposition D does not give: a bound on $r$. With $\mu=O(1)$ the bridge reads $\kappa_1=r/D+O(1)$, which ties the integral height to $r$ and bounds neither.

## 6. Ranked pivots

### 6.1 Top three attacks

| Rank | Attack | Exact statement | Falsifier | Cost | Leverage |
|---|---|---|---|---|---|
| ATT-1 | Integral ring-closure discriminator and pivot ledger (Pillar 2) | (i) IKR$_2$ at level 37: replace $a_3(h_b)=1$ by another integer in $[-3,3]$, extend by the good recurrences, saturate; the new lattice has no ring lift generated in $\mathbb Z((q))$, and the least pole order at which closure fails over $\mathbb C$ and over $\mathbb Z$ is finite. (ii) At level 1218: $\Delta_G\sqrt{\lvert\operatorname{disc}\mathbb T\rvert}=\lvert\det(a_n(h_k))_{n\in G}\rvert$, prefix lift denominators divide $\Delta_G$, and the primes dividing $\Delta_G$ are those at which the gap sequence of $\infty$ changes modulo $\ell$ | (i) a perturbed lattice closing integrally through pole order 24; (ii) a prefix denominator prime outside B3.4 | light linear algebra over $\mathbb Q$ and $\mathbb F_\ell$ | HIGH: a decoy-proof axiom; does not bound $r$ |
| ATT-2 | Resonance test for bounded lifting (Pillar 2) | For $N\in\{37,1218\}$ and the windows already used, compute $\mathcal R_k(Q)=\sum_{0\ne f\in S_2(\mathbb Z/k)}\prod_{n\le Q}\lvert\tfrac13(1+2\cos(2\pi a_n(f)/k))\rvert$, $k=2,3,4$ (for $g=233$ through the lacunary subspace and a weight bound on its complement). Claim: if (S) holds and $\sum_k\mathcal R_k(Q)<\tfrac12$, every $v\in\mathbb T$ with $v^{t}\Sigma^{-1}v\le g$ has a height-one lift and $\mu\le2$ | a window meeting both conditions with an unliftable $v$ in the ellipsoid | light to moderate | HIGH if confirmed: settles the inhomogeneous half of the bridge and names the dyadic obstruction |
| ATT-3 | Weighted mass theorem (Pillar 3) | Audit Theorem A. Then Statement W: for a polar genuine even doublet, each sign and every $\nu>0$, $\limsup_RR^{\nu}\sum_{R\le\pm t<2R}R^{\,w(\min(\beta,1-\beta))}J_\rho^2=\infty$ with a weight below both known ones; the single-class count suggests $w(b)=\min(1,(4+A)b-1)$ when the locations with $\min(\beta,1-\beta)\le b$ number $\ll R^{Ab}$ in a block. Known weights: $w\equiv1$ (`0ff3957` §5) and $w(b)=2b+\tfrac12$ (Theorem A.1) | a reflection-symmetric model sequence, in the style of the report's $\beta=\tfrac12$, $t=j$ model, that meets the weighted bound and is compatible with the main-term sizes for every $r$; the known obstacle is that one $r$ must serve all $b$ | pen and paper | MEDIUM: sharpens the lower jaw only |

*Protocol for ATT-1(i).* At level 37 the gaps are $\{1,2\}$, so a ring lift is generated by $\phi_3,\phi_4,\phi_5$ with principal parts in $\operatorname{Rel}$ of pole orders $3,4,5$. The unknowns are their regular tails up to a truncation order. The equations say that each product $\phi_i\phi_j$ has its principal part in $\operatorname{Rel}$ and equals a polynomial in the generators, with complex or with integer coefficients, up to the truncation. This is a finite polynomial system at each order, and the first inconsistent order is the number to report. For the true rows the system is solved by the functions of $X_0(37)$, which is the control.

*Protocol for ATT-2.* Words of $S_2(\mathbb Z/2)$ whose weight in $[1,Q]$ is below $g$ are the only ones that matter for $\mathcal R_2$. Compute the subspace spanned by forms with every good $a_p$ even, enumerate it or bound its weight enumerator, and bound the rest by $2^g3^{-d}$ with $d$ the minimum weight outside that subspace. Compare the windows in which $\mathcal R_2(Q)$ crosses one with the lifting heights observed in the same windows.

None of the three touches O1 or the upper jaw of O3. I rank no attack on O1: every reformulation I examined is equivalent to the scalar inequality. The sharper form (a) of Lemma C is offered as a regression target: families with contact order three at many places are where (a) and the parity form differ by the factor two.

### 6.2 Top two freeze or retire candidates

| Rank | Candidate | Reason |
|---|---|---|
| FRZ-1 | Lattice and tower-depth reformulations of `OBL-THETA-ABS` (Minkowski absorption, refinements of $E_m$) | $E_m\in[0,D_L/2+O(1)]$ and $E_m/m\to0$, so at every depth the statement is the scalar inequality with coefficient one (H-2); the Carbon matrix already records that absorption alone cannot close it. Keep `S1b` as a regression |
| FRZ-2 | Asymptotics inside the literal $\mathbb Q$-split model, and additive-only (`T1` semigroup) decoy construction | The model has no asymptotic regime for curves (§2.1) and is disjoint from integral closure at rank one (B2.3); additive and complex-multiplicative tests are blind at rank one (B2.1). Replace both by ATT-1 and ATT-2 |

A third candidate, lower priority: further sharpening of the lower mass jaw beyond ATT-3, until an upper-jaw mechanism for O3 exists.

## 7. List B / List A

**List B (proved in this text, or verified by re-derivation).**

1. `0ff3957` §5: the steps marked VERIFIED in §1.1, including the conductor power $q^{2D}$ with the sharper total $q^{2D+2+\epsilon}$, both phases, $(s-1)^2$, the $P_H$ mean square, the variation bound and the quantifier order.
2. Theorem A, both parts (bookkeeping on the verified estimates; audit requested).
3. `3d5fa8d` §1.2 and §1.3: the derived parts listed in §2.1 and §2.2.
4. Proposition B1.1; Lemma B2.1 and B2.2; Lemma B3.1–B3.5 with the level-37 check.
5. Lemma C, under the stated reading of `Pair.bad`, and its strictness example.
6. Proposition D.1 (crude local-limit bridge, under (S) and (PH)) and D.3 (failure of crude (PH) in short windows).
7. The `[read]` table of §4.1, including the absence of `FreyCurves.lean`.

**List A (open, conditional or unverified).**

1. All six anchors. **Gate C: 0/6.**
2. O1; O2a for $g\ge2$; O2b (the resonant refinement D.4 is not proved); O3, for which no mechanism is known.
3. Inputs of `0ff3957` §5 not re-derived: admissible heights, uniformity of the Stirling remainder on the reflected side, the negative-half closure. Computed parts of `3d5fa8d` §1.3 and its Bertini step.
4. Theorems cited from memory: the Krichever correspondence; the Honda–Hill local classification and the form of B2.3; Serre 1997; van Frankenhuijsen. B1.2, B2.3 and remark 1 of §2.1 depend on them.
5. Statement W and the zero-density remark (not derived; one $r$ must serve all $b$).
6. Every item tagged `[inferred]`: H-1 to H-5, the Kloosterman–Bessel size of tails, use (γ) of Lemma B3, D.4.

## 8. Completion record

```yaml
completion_record:
  proved:
    - "Audit of 0ff3957 section 5: no gap found; conductor power q^(2D) confirmed and sharpened to q^(2D+2+eps); phases, (s-1)^2, P_H mean square, variation bound and quantifier order re-derived"
    - "Theorem A: moving-angle theorem under the symmetric mass X^(2 beta - 1) J^2 with exponent 3/2+eps (1+eps on the line or at the edges); under the original mass the condition (1+r) nu > 2 relaxes to (1+r) nu > 2 b_*"
    - "Audit of 3d5fa8d sections 1.2-1.3: derived parts verified; the split model has no asymptotic regime for curves"
    - "Proposition B1 and Lemma B2: T1-mult lives in the Krichever algebra; at rank one closure over C is vacuous and closure over Z is equivalent to a Weierstrass model over Z"
    - "Lemma B3: pivot index = leading coefficient of the integral cusp Wronskian / Vandermonde; Delta * sqrt(disc T) = eigenform determinant; r * Delta = stacked minor; checked at level 37"
    - "Lemma C: archive SharpMordell at (1,2) on E_1 implies the parity form and is sharper by a factor up to 2 at odd contact order >= 3"
    - "Proposition D.1 and D.3: crude local-limit bridge to mu <= 2 under (S) and (PH); crude (PH) fails in short windows through 2-adic lacunary forms"
  open_assumptions:
    - "Cited inputs of 0ff3957 section 5 not re-derived: admissible heights, reflected-side Stirling uniformity, negative-half closure"
    - "Theorems recalled from memory: Krichever correspondence, Honda-Hill classification, Serre 1997, van Frankenhuijsen"
    - "Reading of Pair.bad for the constant curve E_1 in Lemma C"
    - "Proposition D.4 (resonance criterion), IKR_g for g >= 2, Statement W: conjectural"
    - "O1 and O3 unchanged; no upper bound on principal parts is known"
  refuted:
    - "Coherence ansatz: additive, density and complex-multiplicative coherence tests do not force geometric origin (rank one, weight two)"
    - "Ring closure over C as the missing arithmetic axiom, and ring closure alone as a bound on mu"
    - "Crude phase condition (PH) in short windows"
  gate_c_delta: "0/6 -> 0/6"
  research_leverage: MEDIUM  # Lemma B2 and Proposition D are claimed HIGH, pending independent audit
  audit_needed:
    - "Theorem A exponent bookkeeping, both parts"
    - "Lemma B2.3 against Honda 1968-70 and Hill 1971; Proposition B1.2 against Mumford 1978 and Segal-Wilson 1985"
    - "Proposition D.1: near-zone Gaussian approximation under (S) and the constant C_0; D.4 needs a proof or a counterexample"
    - "Lemma B3 numerically at level 1218; Lemma C against the definition of Pair.bad"
    - "0ff3957 section 5: admissible-height lemma and reflected-side remainder"
  next_attack:
    - "ATT-1: integral ring-closure discriminator at level 37 and pivot-index ledger at level 1218"
    - "ATT-2: resonance sums R_k(Q) at levels 37 and 1218 against observed lifting heights"
    - "ATT-3: audit Theorem A, then Statement W"
  deliverables_sha256:
    report: "returned to the coordinator with this review; a file cannot contain its own digest"
    verifier: null
    inbox: null
```
