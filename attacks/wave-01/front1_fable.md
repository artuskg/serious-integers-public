# Front 1 — Two-prime ghost-cluster determinant: the benchmark rate ½·log 3 is not optimal

Agent: Fable 5.2 (`fable-b1`), Stage-B Wave 1, Attack #1. Evidence tags: `[read]` `[computed]` `[derived]` `[inferred]` `[conjecture]`.
Check script: [front1_fable_check.py](../checks/front1_fable_check.py) (Python 3 standard library only, about five seconds; `ALL CHECKS PASSED`).

## 0. Result

**Part 1: the benchmark is beaten, and the true rate is pinned to a narrow interval.**

1. [computed] **Yes.** The degree-48 polynomial
$$G^\star=(T^2+1)^{13}\,(T^2-1)^{3}\,(T^4-T^2+1)\,Q_{12}(T),$$
$$Q_{12}=39T^{12}-117T^{10}-3T^{9}+209T^{8}+9T^{7}-241T^{6}-9T^{5}+210T^{4}-3T^{3}-118T^{2}+18T+38,$$
is primitive, lies in $I_2^{18}\cap I_3^{18}$ ($k=6$, $\deg=8k$), has $\Delta(G^\star)=-2^{76}\,3^{72}\,5^{3}\,107^{2}\ne0$, and $12604<\max_{|T|=1}|G^\star|<12605<3^{9}$. Its powers give $\lim_k\log\|G_k\|_1/(3k)\le0.52455<0.54931=\tfrac12\log3$. The benchmark $H^k$ is the unique optimum for $k\le5$ (§2).
2. [computed] Fourteen exactly certified levels up to $k=24$ bring the rate down to $\le0.42698$ (§3).
3. [derived] [computed] **The rate cannot go below $0.3857$.** A closed-form potential-theoretic bound gives $\rho^\ast\ge0.2863$ (Theorem A), and a verified dual certificate gives $\rho^\ast\ge0.38566$ (Theorem B). So
$$0.3857\ \le\ \rho^\ast=\lim_k\min_{G_k}\frac{\log\|G_k\|_1}{3k}\ \le\ 0.4270\ <\ 0.5493=\tfrac12\log3 .$$
[conjecture] $\rho^\ast\approx0.387$, the value of the linear programme behind Theorem B; the certified rates fit $0.3866+0.92/k$ (§4.3).
4. [derived] For a degree budget $\deg G_k\le ck$ the optimal rate is positive for every $c$ and tends to $0$ like $1/c$ up to a factor $\log^2c$ (§4.4).

**Part 2: what the Λ-thickening framework needs.**

5. [derived] [computed] **Theorem W**: $v(t^n-\mu^n)=\min_{0\le i\le a}\big((a-i)v(p)+p^is^\ast\big)$ exactly, in every valued field of characteristic $0$. This is the valuation of the ideal $(t-\mu)^{\langle n\rangle}$ at the point. It contains T02 ($s+1$, exception $(2,1)$), the Mahler regime of T03 ($v(p)=\infty$), and the T01 fixtures. The gain of an $n$-th power never exceeds $v(n)$ (§5.1–5.2).
6. [derived] [computed] The cost measured by Attack #1 is entirely the cost of the *vertical* conditions $G\in I_p^{3k}$. The horizontal conditions alone ($v_p(\Delta)\ge12k$, $\deg\le8k$, $\Delta\ne0$, primitive) are met with $\|G\|_1=O(k)$; at $k=20$ explicitly with $\|G\|_1=556$, against $\ge1.1\cdot10^{10}$ with the ideal conditions (§5.3).
7. [derived] Required upgrades: multiplicity as the valuation of the restricted ideal (U1); legs imposed horizontally, not as powers of closed-point ideals (U2); primes used in parallel, with $v(p)$ carried (U3). Scorecard for T01–T04 and T06 in §5.4; the two remaining open statements in §5.5.

## 1. Exact reformulation

Notation: $\phi=T^2+1$, $f_6=T^2-18T+1$, $m=3k$, $\beta=\alpha^6=5+8\alpha$, $O=\mathbb Z[\alpha]$.

**1.1 The lattice.** [derived]
- $I_2=(2,\phi)$, $I_3=(3,\phi)$ are comaximal, so $I_2^m\cap I_3^m=(6,\phi)^m$; and $(6,\phi)=(6,f_6)$ because $f_6=\phi-18T$.
- Write $G=\sum_j r_j f_6^{\,j}$ with $\deg r_j\le1$ (division by the monic $f_6$). Then $G\in(6,f_6)^m$ iff $6^{m-j}\mid r_j$ for all $j<m$.
- $2$ and $3$ are inert in $O$, so $v_p(\Delta(G))\ge4m$ iff $G(\beta)\in p^{2m}O$. Since $G(\beta)=r_0(\beta)$ and $\beta=5+8\alpha$, this is $r_0\in\mathbb Z\,6^{2m}+\mathbb Z\,\tfrac{6^{2m}}{8}(T-5)$.

So for $m\ge3$ (so that $6^m$ divides $6^{2m}/8$) the admissible polynomials of degree $\le D$ form the lattice $M_m(D)$ with explicit basis
$6^{2m}$, $\tfrac{6^{2m}}8(T-5)$, $6^{m-j}T^{\epsilon}f_6^{\,j}$ ($1\le j<m$, $\epsilon\in\{0,1\}$), $T^if_6^{\,m}$ ($0\le i\le D-2m$), of covolume $6^{m^2+3m}/8$. The problem asks for the exponential rate of the shortest primitive vector with $G(\beta)\ne0$ in $M_{3k}(8k)$.

**1.2 The rate is a limit.** [derived] Let $\mu_k$ be the least value of $\max_{|T|=1}|G|$ over admissible $G$ at level $k$. Products of admissible polynomials are admissible at the sum of the levels (Gauss's lemma for primitivity), so $\mu_{k+l}\le\mu_k\mu_l$ and $\rho^\ast:=\lim_k\frac{\log\mu_k}{3k}=\inf_k\frac{\log\mu_k}{3k}$ exists. Because $\|G\|_\infty\le\|G\|_1\le\sqrt{8k+1}\,\|G\|_\infty$, the $\ell^1$ rate in the brief has the same limit. The question is whether $\rho^\ast<\tfrac12\log3$.

**1.3 Reciprocal form (an integer Chebyshev problem on $[-2,2]$).** [derived] With $G^{\rm rev}(T)=T^{\deg G}G(1/T)$, the product $GG^{\rm rev}$ is admissible at level $2k$, self-reciprocal, and $|GG^{\rm rev}|=|G|^2$ on the circle. A self-reciprocal $G=T^dg(T+T^{-1})$ is admissible at level $m$ iff $g=\sum c_jx^j\in\mathbb Z[x]$ is primitive with

$$\deg g\le\tfrac43m,\qquad 6^{m-j}\mid c_j\ (j<m),\qquad 6^{2m}\mid g(18)\ne0,$$

because $\phi=Tx$ and $\beta+\beta^{-1}=18$ give $G(\beta)=\beta^dg(18)$, $\Delta(G)=g(18)^2$. Hence

$$\rho^\ast=\inf_{m,g}\ \tfrac1m\log\max_{x\in[-2,2]}|g(x)| .$$

In this picture the benchmark is $g=x^{m}(x^2-4)^{m/6}$, the forced factors are $x$ ($\leftrightarrow\phi$), $x\mp2$ ($\leftrightarrow(T\mp1)^2$) and $x^2-3$ ($\leftrightarrow\Phi_{12}$), and the two finite conditions are the $p$-adic sup-norm bounds $\|g\|_{|x|_p\le1/p}\le p^{-m}$ and $|g(18)|_p\le p^{-2m}$ for $p=2,3$.

## 2. The explicit improvement at $k=6$

**2.1 Certificate.** [computed] All of the following are exact integer computations (script §C):

| quantity | value |
|---|---|
| $\deg G^\star$ | $48=8k$, $k=6$, content $1$ |
| membership | $G^\star\in(2,T^2-4T-1)^{18}\cap(3,T^2-3T+1)^{18}$ (wiki `in_leg` test, and the $f_6$-digit test of §1.1) |
| $\Delta(G^\star)=\operatorname{Res}(f_6,G^\star)$ | $-2^{76}\cdot3^{72}\cdot5^{3}\cdot107^{2}$ |
| factor determinants | $\Delta(\phi)=2^23^4$, $\Delta(T^2-1)=-2^6\cdot5$, $\Delta(\Phi_{12})=3^2\,107^2$, $\Delta(Q_{12})=2^{32}\,3^{18}$ |
| circle supremum | $12604<\max_{|T|=1}|G^\star|<12605$, by Sturm's theorem applied to $B^2-p(x)$ on $[-2,2]$, where $p(T+T^{-1})=T^{-48}G^\star(T)\,G^{\star\rm rev}(T)$ |
| benchmark at $k=6$ | $\max|H^6|=3^9=19683$ |
| rates | $\log(12605)/18=0.524547<0.549306=\tfrac12\log3$ |

**2.2 Why it is admissible.** [derived] The orders add up factor by factor: $\phi^{13}$ gives order $13$ at both legs; $(T^2-1)^3=(\phi-2)^3$ adds $3$ at the $2$-leg; $\Phi_{12}=\phi^2-3T^2$ adds $1$ at the $3$-leg; the non-monic cofactor $Q_{12}$ supplies the missing orders ($2$ at the $2$-leg, $4$ at the $3$-leg) and has a $6$-smooth determinant $2^{32}3^{18}$, which is what pays for the valuations that the monic cyclotomic factors cannot supply inside the degree budget.

**2.3 The family.** [derived] For $k=6j+r$, $0\le r<6$, put $G_k=(G^\star)^jH^r$. Then $G_k$ is primitive, $G_k\in I_2^{3k}\cap I_3^{3k}$, $\deg G_k=8k$, $v_2(\Delta)=76j+12r\ge12k$, $v_3(\Delta)=12k$, $\Delta\ne0$, and $\|G_k\|_1\le\sqrt{8k+1}\cdot12605^{\,j}\cdot27^{r/2}$. Therefore $\limsup_k\log\|G_k\|_1/(3k)\le\log(12605)/18<\tfrac12\log3$.

**2.4 Small levels.** [computed] Exhaustive enumeration of all lattice vectors with $\|G\|_2\le27^{k/2}$ (every $G$ with $\max|G|\le27^{k/2}$ is among them, by Parseval) gives $1,1,2,46,27836$ vectors up to sign for $k=1,\dots,5$; in each case $\pm H^k$ is the only primitive one with $\Delta\ne0$ and supremum $\le27^{k/2}$. So the benchmark is optimal for $k\le5$ and first beaten at $k=6$. At $k=6$ the ball $\|G\|_2\le12605$ contains $54{,}852$ lattice vectors up to sign, and $G^\star$ and its reversal are the only admissible ones with supremum below $12605$ (the next value is $13503.97$): $G^\star$ is the optimum at $k=6$. (Enumeration by fplll on a BKZ-reduced basis, in floating point, with exact re-verification of the reported vectors. It needs a lattice library and is not part of the check script.)

**2.5 Consistency with the forced-factor deduction.** [derived] $\Phi_{12}\mid G^\star$, as the wiki's $\zeta_{12}$ argument requires for any improvement. The monic family $\phi^a(T^2-1)^b\Phi_{12}^c$ cannot improve: the five linear constraints (two orders, two valuations, degree) force $c=0$. The improvement needs a non-monic factor.

## 3. Larger levels: the rate keeps falling

**3.1 Certified table.** [computed] Each row is a primitive $G_k=\phi^{a}(T-1)^{b_1}(T+1)^{b_2}\Phi_{12}^{\,c}\,Q$ of degree exactly $8k$ in $I_2^{3k}\cap I_3^{3k}$ with $\Delta\ne0$. Membership, $\Delta$, both valuations and the two-sided integer bracket for $\max_{|T|=1}|G_k|$ are proved in exact integer arithmetic (script §F; the bracket is a Sturm count for $B^2-|G_k|^2$ on $[-2,2]$). The cofactors $Q$ are listed in the script.

| $k$ | $\deg$ | $(a,b_1,b_2,c)$ | $\deg Q$ | $v_2(\Delta)$ | $v_3(\Delta)$ | $\lfloor\max\lvert G_k\rvert\rfloor$ | rate $\le$ | $\Delta/(2^{v_2}3^{v_3})$ |
|---|---|---|---|---|---|---|---|---|
| 6 | 48 | (13,3,3,1) | 12 | 76 | 72 | 12604 | 0.524547 | $5^3\,107^2$ |
| 7 | 56 | (16,4,4,1) | 12 | 88 | 84 | 49592 | 0.514838 | $5^4\,107^2$ |
| 8 | 64 | (18,4,3,1) | 17 | 96 | 96 | 161375 | 0.499646 | $5^3\,107^2\,601$ |
| 9 | 72 | (20,5,4,1) | 19 | 108 | 108 | 555207 | 0.489893 | $5^4\,107^2\,1951$ |
| 10 | 80 | (22,6,4,2) | 18 | 120 | 120 | 1417553 | 0.472148 | $5^4\,107^4$ |
| 11 | 88 | (25,5,5,2) | 20 | 132 | 132 | 4690112 | 0.465484 | $5^5\,107^4$ |
| 12 | 96 | (28,6,6,2) | 20 | 144 | 144 | 16499671 | 0.461635 | $5^6\,107^4$ |
| 13 | 104 | (28,6,6,2) | 28 | 156 | 156 | 54512389 | 0.456768 | $5^6\,19\cdot59\cdot107^4$ |
| 14 | 112 | (31,6,6,3) | 26 | 168 | 168 | 194836935 | 0.454468 | $5^6\,107^6$ |
| 15 | 120 | (33,7,7,3) | 28 | 180 | 180 | 601933750 | 0.449237 | $5^7\,107^6$ |
| 16 | 128 | (36,8,8,3) | 28 | 192 | 192 | 1923968662 | 0.445368 | $5^8\,107^6$ |
| 18 | 144 | (40,8,8,3) | 36 | 216 | 216 | 16817208284 | 0.436031 | $5^8\,11^2\,107^6$ |
| 20 | 160 | (44,8,8,4) | 40 | 240 | 240 | 180045722144 | 0.431941 | $5^8\,107^8$ |
| 24 | 192 | (52,11,11,4) | 50 | 290 | 288 | 22442414930851 | **0.426972** | $5^{13}\,107^8$ |

"rate" is $\log(\lfloor\max|G_k|\rfloor+1)/(3k)$; the benchmark is $0.549306$. By §1.2 every row bounds the limit: $\rho^\ast\le0.426972$.

**3.2 What the rows have in common.** [computed]
- For $8\le k\le20$ both valuations sit exactly at the budget $12k$ (at $k=24$: $290$ and $288$), and the degree is always exactly $8k$. All three budgets are tight.
- The cyclotomic factors contribute the primes $5$ and $107$: $N(\beta+1)=2^2\cdot5$ and $N(\Phi_{12}(\beta))=3^2\cdot107^2$, so $5^{b_2}\,107^{2c}$ divides $\Delta$. In nine of the fourteen rows that is all: the cofactor itself has a $6$-smooth determinant ($\Delta(Q)=2^{i}3^{j}$). The other five cofactors contribute $601$, $1951$, $19\cdot59$, $11^2$ and $5^2$.
- The exponents follow one pattern: $a\approx0.73\,m$, $b_1+b_2\approx0.27\,m$, $c\approx0.07\,m$, $\deg Q\approx0.67\,m$ ($m=3k$). §4.3 explains the pattern.

**3.3 How they were found.** [computed] For fixed $(a,b_1,b_2,c)$ the cofactors form a lattice (orders $m-a-\tfrac{b_1+b_2}2$ and $m-a-c$ at the two legs, and the residual valuations at $\beta$). Polynomials divisible by $f_6$ form a corank-two sublattice that contains the shortest vectors from $k\approx13$ on, so the search enumerates cosets of that sublattice and solves a closest-vector problem in each (fplll). The search is heuristic: every row is certified, and no row beyond $k=6$ is claimed optimal (§2.4).

**3.4 Relation to the parallel runs.** [read] Astra's report certifies degree-72 and degree-80 polynomials, the latter with $1{,}417{,}553<\max|G_{10}|<1{,}417{,}554$ ([front1_astra.md](front1_astra.md), l. 53). Carbon's report gives rates $0.5432$ ($k=8$), $0.5353$ ($k=9$), $0.5123$ ($k=18$) and a positive floor $3.7\times10^{-4}$ ([front1_carbon.md](front1_carbon.md), ll. 16–18, 115–119). [computed] My $k=10$ optimum, found by an independent search, is Astra's polynomial exactly; the script rebuilds it from the formula in Astra's report and compares. The rows for $k\ne10$ and the bounds of §4 are not in those reports.

## 4. Lower bounds: the rate cannot go below 0.3857

Notation: $x=T+T^{-1}$, $U^\mu(z)=\int\log|z-t|\,d\mu(t)$, and for $0<r<2$

$$E_r=[-2,-r]\cup[r,2],\qquad \kappa(r)=\log\frac{2}{\sqrt{4-r^2}},\quad \gamma(r)=\tfrac12\log\frac{2+r}{2-r},\quad \gamma_0(r)=\log\frac{4r}{\sqrt{4-r^2}} .$$

**4.1 Theorem A (closed-form floor).** [derived] Let $m\ge1$, $\delta>0$ and $0\ne g\in(6,x)^m\subset\mathbb Z[x]$ with $\deg g\le\delta m$. For every $r\in(0,2)$ and $y\in[0,1]$ with $(1-y)\gamma(r)+y\gamma_0(r)\ge y\log6$,

$$\max_{[-2,2]}|g|\ \ge\ \exp\big(m\,B_\delta(r,y)\big),\qquad B_\delta(r,y)=y\log6-\delta\big[(1-y)\kappa(r)+y\gamma(r)\big].$$

Hence every non-zero $G\in(6,\phi)^m\subset\mathbb Z[T]$ of degree $\le D$ has $\max_{|T|=1}|G|\ge\exp\big(m\,B_{D/2m}(r,y)\big)$. Only ideal membership, degree and integrality are used: no primitivity and no condition at $\beta$.

*Proof.* Put $\Omega=\widehat{\mathbb C}\setminus E_r$. Let $\omega$ be the equilibrium measure of $E_r$ and $\tau$ the harmonic measure of $\Omega$ at $0$. With the Green functions $g_\infty,g_0\ge0$ of $\Omega$,
$$U^\omega=-\kappa+g_\infty,\qquad U^\tau=\log|z|-\gamma+g_0 ,$$
where $-\kappa=\log\operatorname{cap}E_r$, $\gamma=g_\infty(0)=g_0(\infty)$ and $\gamma_0=\lim_{z\to0}(g_0(z)+\log|z|)$. Since $E_r$ is the preimage of $[r^2,4]$ under $z\mapsto z^2$, all three constants are elementary and equal the expressions above. Set $\sigma=(1-y)\omega+y\tau$, a probability measure on $E_r$. Then for all $z\in\mathbb C$
$$U^\sigma(z)\ \ge\ y\log|z|-\eta,\qquad \eta:=(1-y)\kappa+y\gamma\ \ge0. \tag{1}$$
Write $g=x^{e}h$, $h(0)\ne0$, $h=\ell\prod_{i\le n-e}(x-\rho_i)$, $n=\deg g$. The coefficient condition $6^{m-j}\mid c_j$ gives $|h(0)|\ge6^{\max(m-e,0)}$. Integrating $\log|g|$ against $\sigma$ and using (1) at the roots $\rho_i$:
$$\log\max_{E_r}|g|\ \ge\ e\,U^\sigma(0)+\log|\ell|+\sum_iU^\sigma(\rho_i)\ \ge\ e\,U^\sigma(0)+(1-y)\log|\ell|-(n-e)\eta+y\log|h(0)| .$$
Here $U^\sigma(0)=(1-y)(\gamma-\kappa)+y(\gamma_0-\gamma)$, so $U^\sigma(0)+\eta=(1-y)\gamma+y\gamma_0=:\lambda$ and the right side is at least $e\lambda-n\eta+y\log6\cdot\max(m-e,0)$. Under the hypothesis $\lambda\ge y\log6$ this is $\ge my\log6-n\eta$ for every $e\ge0$, and $n\le\delta m$. For $G\in(6,\phi)^m$ apply this to $g$ with $G_0G_0^{\rm rev}=T^{d}g(x)$, $G_0=G/T^{\operatorname{ord}_0G}$: then $g\in(6,x)^{2m}$, $\deg g\le D$ and $\max|G|^2=\max_{[-2,2]}|g|$ (§1.3). $\square$

[computed] Evaluation (script §G; the closed forms are also checked against numerical quadrature of both potentials):

| degree budget $\deg G\le ck$ | $c=6$ | $7$ | $8$ | $9$ | $10$ | $12$ | $16$ | $24$ |
|---|---|---|---|---|---|---|---|---|
| $\sup_{r,y}B_{c/6}$ | 0.5970 | 0.4038 | **0.2863** | 0.2173 | 0.1722 | 0.1176 | 0.0671 | 0.0323 |

At $c=8$: $r=1.26$, $y=0.5465$ gives slack $3.2\cdot10^{-4}\ge0$ and $B=0.28607$. So $\rho^\ast\ge0.286$ with a proof that fits on one page. The column $c=9$ is the budget of [B10](../../wiki/pages/10-verified-building-blocks.md#b10-characteristic-free-filtered-root-lemma) ($\deg\le3m$): its qualitative obstruction becomes $\|G\|_\infty\ge e^{0.2173\,m}$ for every non-zero $G\in(6,\phi)^m$ of degree $\le3m$.

**4.2 Theorem B (certified dual bound $\rho^\ast\ge0.38566$).** [derived] [computed] Theorem A is one feasible point of a linear programme. The general statement: let $g$ be as in §1.3 at level $m$ (so also $6^{2m}\mid g(18)\ne0$), $\deg g\le\delta m$, and factor
$$g=x^{E_1}(x-2)^{E_2}(x+2)^{E_3}(x^2-3)^{E_4}\,r,\qquad r\in\mathbb Z[x]\ \text{coprime to the four factors}.$$
The order function of $(p,x)$ is a valuation on $\mathbb Z[x]$, with value $1$ on $x$ at both primes, on $x\mp2$ at $p=2$, on $x^2-3$ at $p=3$, and $0$ otherwise. Evaluating the complementary factor at the roots gives integers with forced divisibility:

| label | inequality |
|---|---|
| (a) | $\log\lvert(g/x^{E_1})(0)\rvert\ \ge\ (m-E_1)^+\log6$ |
| (b), (c) | $\log\lvert r(\pm2)\rvert\ \ge\ (m-E_1-E_2-E_3)^+\log2$ |
| (d) | $\log\lvert N_{\mathbb Q(\sqrt3)/\mathbb Q}\,(g/(x^2-3)^{E_4})(\sqrt3)\rvert\ \ge\ (m-E_4)^+\log3$ |
| (e) | $\log\lvert r(18)\rvert\ \ge\ (2m-E_1-4E_2-2E_3)^+\log2+(2m-2E_1-E_4)^+\log3$ |

(the exponents in (e) are the valuations of $18,16,20,321$). Let $\sigma$ be a probability measure on $[-2,2]$ with continuous potential, $\eta\ge0$, and $y_a,\dots,y_e\ge0$ with $y_a+y_b+y_c+2y_d+y_e\le1$. Put $Q_a=x$, $Q_{b,c}=x\mp2$, $Q_d=x^2-3$, $Q_e=x-18$ and
$$\Psi(z)=U^\sigma(z)+\eta-\sum_cy_c\log|Q_c(z)| .$$
If (i) $\Psi\ge0$ on $[-2,2]$ and (ii) for each of the four factors $Q$ the coefficient of its exponent, $\int\log|Q|\,d\sigma+\eta\deg Q-\sum_cy_ca_{c,Q}$, is $\ge0$, where $a_{c,Q}$ is the total weight of $E_Q$ in inequality $c$ (resultant on the left plus coefficient on the right),

| $a_{c,Q}$ | $x$ | $x-2$ | $x+2$ | $x^2-3$ |
|---|---|---|---|---|
| (a) | $\log6$ | $\log2$ | $\log2$ | $\log3$ |
| (b), (c) | $\log2$ | $\log2$ | $\log2$ | $0$ |
| (d) | $\log3$ | $0$ | $0$ | $\log3$ |
| (e) | $\log18$ | $\log16$ | $\log4$ | $\log3$ |

then
$$\tfrac1m\log\max_{[-2,2]}|g|\ \ge\ (y_a+2y_e)\log6+(y_b+y_c)\log2+y_d\log3-\eta\,\delta .$$
*Proof.* $\Psi$ is superharmonic on $\mathbb C\setminus[-2,2]$, continuous up to the boundary, and bounded below at infinity because the total mass $1-\sum y_c\deg Q_c$ is $\ge0$; so (i) gives $\Psi\ge0$ on $\mathbb C$. Integrate $\log|g|$ against $\sigma$, bound $U^\sigma(\rho)$ at each root of $r$ by $\Psi\ge0$, insert (a)–(e), and use (ii) and $\deg r\le\delta m-\sum E_Q\deg Q$. The leading coefficient of $r$ enters with coefficient $1-\sum y_c\deg Q_c\ge0$. $\square$

[computed] The certificate in the script (§G2) is a density $\sigma$ constant on $320$ cells ($122$ non-zero), with
$$y_a=0.1651,\ y_b=0.0366,\ y_c=0.0891,\ y_d=0.2865,\ y_e=0.1361,\qquad \eta=0.5998 .$$
The verifier does not trust the LP solver. It evaluates $U^\sigma$ in closed form, checks (ii), and bounds $\Psi$ from below on the whole interval, not on a grid: on each sub-interval free of cell edges and roots, $\Psi$ is a sum of convex and concave elementary terms, and it uses chords for the concave part and midpoint tangents for the convex part. Whatever is missing is added to $\eta$ ($4.1\cdot10^{-4}$) before the bound is evaluated. Result at $\delta=\tfrac43$:
$$\rho^\ast\ \ge\ 0.38566,\qquad\text{i.e.}\quad \max_{|T|=1}|G|\ge e^{\,0.38566\cdot3k}\ \text{for every admissible }G\text{ at level }k .$$
Status: the argument is a proof; the numerical verification is double-precision floating point with a margin of $4\cdot10^{-4}$ in $\eta$, not interval arithmetic.

**4.3 How far apart are the bounds?** [computed] [conjecture]
$$0.38566\ \le\ \rho^\ast\ \le\ 0.42698 .$$
- The LP value is $0.3866$ on a finer grid ($400$ cells), and adding $15$ further candidate factors ($x^2-2$, $x\pm1$, $x^2\mp x-1$, $x^3-3x\pm1$, $x\pm3,\dots$) does not move it. Dropping (e) gives $0.3514$; keeping only (a) gives $0.2839$, close to Theorem A.
- The optimal dual prescribes the primal shape $a\approx0.717m$, $b_1+b_2\approx0.244m$, $c\approx0.072m$, $\deg Q\approx0.70m$, $\log|{\rm lc}\,Q|\approx0.17m$. The polynomials of §3 have $a\approx0.73m$, $b_1+b_2\approx0.27m$, $c\approx0.07m$, $\deg Q\approx0.67m$, $\log|{\rm lc}\,Q|\approx0.15m$.
- For the ten levels $k=10,11,12,13,14,15,16,18,20,24$ the excess $k\,(\text{rate}_k-0.3866)$ is $0.86,\ 0.87,\ 0.90,\ 0.91,\ 0.95,\ 0.94,\ 0.94,\ 0.89,\ 0.91,\ 0.97$: the certified rates fit $0.3866+0.92/k$ to within $0.06/k$.

[conjecture] $\rho^\ast$ equals the value of this linear programme ($\approx0.387$); the remaining gap is a finite-level effect of the upper bounds.

**4.4 The rate as a function of the degree budget.** [derived] [computed] Let $\rho^\ast(c)$ be the same limit with $\deg G_k\le ck$.

| $c$ | 6 | 7 | 8 | 9 | 10 | 12 |
|---|---|---|---|---|---|---|
| product formula $2\log6-\tfrac c6\log\beta$ | 0.6962 | 0.2150 | – | – | – | – |
| Theorem A | 0.5970 | 0.4038 | 0.2863 | 0.2173 | 0.1722 | 0.1176 |
| LP value (numerical, $200$ cells; certified only at $c=8$) | 0.803 | 0.511 | 0.384 | 0.304 | 0.247 | 0.192 |

- [derived] $\rho^\ast(c)>0$ for every $c$: Theorem A, with $\sup B_{c/6}=\Theta\big(1/(c\log^2c)\big)$ (take $r\approx12\log6/(c\log c)$, $y\approx r/(2\log(3/r))$).
- [derived] $\rho^\ast(c)\le12\log6/(c-12)$ for $c\ge24$, so $\rho^\ast(c)\to0$. Proof: Minkowski's theorem in the lattice $(6,\phi)^{2m}\cap\mathbb Z[T]_{\le D}$ of covolume $6^{2m(2m+1)}$ gives $G\ne0$ with $\|G\|_1\le(D+1)\,6^{2m(2m+1)/(D+1)}$. Then clean it: (1) replace each factor $f_6$ by $\phi$. The order at the $3$-leg is the valuation of the regular local ring at $(3,\phi)$, and $(2,\phi)^s=\{w\ge s\}$ for the monomial valuation $w(2)=1$, $w(T+1)=\tfrac12$; both give $f_6$ and $\phi$ the value $1$. Since $|f_6|\ge16$ and $|\phi|\le2$ on the circle, membership is kept and the norm drops; (2) divide by the content $2^{e_2}3^{e_3}d'$ and multiply by $\phi^{\max(e_2,e_3)}$ (at most $\phi^{2m}$); again the norm does not grow. The result is primitive, non-zero at $\beta$, of degree $\le D+4m$, and lies in $(6,\phi)^{2m}$, whose elements satisfy $G(\beta)\in6^{2m}O$.
- So the price of the two legs at ordinary degree is $\rho^\ast(c)\asymp1/c$ up to a factor $\log^2c$. The threshold $c^\ast=12\log6/\log\beta=7.447$ is where the product formula stops forcing anything.

## 5. Part 2: what this says about the Λ-thickening / dual-leg framework

The framework under test (H★, *Fable R2 §6.2* *(private archive)*): a leg is thickened to $I^{\langle n\rangle}=\sum_{d\mid n}d\,I^{n/d}$, its multiplicity is the length $\log\#$ of the torsion it adds, and a slope inequality $\sum_z\operatorname{length}(z)\le\deg E+\log\|s\|$ is expected. The test object separates three things that this sentence merges: the ideal, its colength, and its valuation along a point.

**5.1 Theorem W (the Λ-thickening is the exact horizontal envelope of the power map).** [derived] [computed] Let $v$ be a real-valued non-archimedean valuation on a field $K$ with residue characteristic $p$ and $e=v(p)\in(0,\infty]$. Let $t,\mu\in K$ with $v(\mu)=0$, $s=v(t-\mu)>0$, and $n=p^an'$, $p\nmid n'$. Put
$$\Lambda_a(s)=\min_{0\le i\le a}\big((a-i)e+p^is\big).$$
1. $\Lambda_a(s)=\min_{d\mid n}\big(v(d)+\tfrac nd s\big)$: it is the valuation at the point $(t,\mu)$ of the ideal $(t-\mu)^{\langle n\rangle}$.
2. In characteristic $0$, $v(t^n-\mu^n)=\Lambda_a(s^\ast)$ exactly, where $s^\ast=\max_{\zeta^{p^a}=1}v(t-\zeta\mu)$ measures how close $t$ is to the orbit $\mu_{p^a}\mu$. One has $s^\ast=s$ unless $s=e/\varphi(p^j)$ for some $1\le j\le a$. In characteristic $p$, $v(t^n-\mu^n)=p^as$.
3. Equivalently $\Lambda_a(s)=\sum_{\zeta^{p^a}=1}\min\big(s,v(\zeta-1)\big)$, with $v(\zeta-1)=e/\varphi(p^j)$ for $\zeta$ of order $p^j$.

*Proof.* (1) For $d=p^jd'$ the value $je+p^{a-j}(n'/d')s$ is least at $d'=n'$. (2), (3): over an extension containing $\mu_n$, $t^n-\mu^n=\prod_{\zeta^n=1}(t-\zeta\mu)$. If the order of $\zeta$ is not a power of $p$ then $1-\zeta$ is a unit and $v(t-\zeta\mu)=0$. Re-centre at the nearest orbit point $\mu'=\zeta_0\mu$, so $v(t-\mu')=s^\ast$. For $\zeta\ne1$ of order $p^j$, $v(t-\zeta\mu')\ge\min(s^\ast,v(1-\zeta))$, with equality when the two differ, and also when they agree because $s^\ast$ is the maximum. Summing gives $s^\ast+\sum_{j=1}^a\min(\varphi(p^j)s^\ast,e)$, which is $\Lambda_a(s^\ast)$ since $1+\sum_{j\le i}\varphi(p^j)=p^i$. In characteristic $p$, $t^n-\mu^n=(t^{n'}-\mu^{n'})^{p^a}$. $\square$

Consequences [derived]:
- **Ceiling.** $\Lambda_a(s)\le s+a\,e$. Over any valued field of characteristic $0$, ramified or not, the $n$-th power map gains at most $v(n)$ at a leg. Summed over the places of a number field this is $\log n$ per unit degree, against a height cost $n\,h(t)$. This is the different of $[n]$ on $\mathbb G_m$.
- **Additive regime** $s>e/(p-1)$: $v(t^n-\mu^n)=s+v(n)$. For a discrete valuation with value group $\mathbb Z$ and $e<p-1$, every point is in this regime. The classical exception $(p,s)=(2,1)$ is the tie $s=e/\varphi(2)$: the orbit point $-\mu$ is as close as $\mu$.
- **Multiplicative regime** $s<e/\varphi(p^a)$: $v(t^n-\mu^n)=p^as$. It needs ramification, it is confined to depth below $\tfrac{p}{p-1}v(p)$, and in it the gain is *smaller* than the ceiling. It is the statement that Frobenius is additive on $O_K/p$. In characteristic $p$ ($e=\infty$) it is the only regime.
- The big-Witt model and the orbit model of *Fable R2 §1.4* *(private archive)* assign the same number to a horizontal point: the valuation of the restricted ideal, not its colength.

[computed] Script §H2–H4 and §I1: 16,880 + 4,116 integer cases and 6,096 + 1,666 cases in $\mathbb Z[i]$ and $\mathbb Z[\omega]$ ($e=2$), ties included, all exact.

**5.2 The test object read through Theorem W.** [derived] [computed]
- The conjugation $\sigma$ of $O$ is a Frobenius lift at both primes: $\alpha^p-\sigma(\alpha)=p\,\alpha$ for $p=2,3$.
- $\alpha$ is at distance $s=1$ from a torsion point at each prime ($v_2(\alpha^3-1)=1$, $v_3(\alpha^8-1)=1$). So $\beta=\alpha^6$ is at distance $1+v_p(6)=2$: $v_2(\beta-1)=2$, $v_3(\beta^2+1)=2$, and $v_2(\beta+1)=1$, $v_3(\Phi_{12}(\beta))=1$. The exponent $6$ gives $+1$ to each leg through its own prime factor, and is charged once in $\deg G\cdot\log\beta=6\deg G\cdot\log\alpha$.
- Hence for $G=\phi^a(T-1)^{b_1}(T+1)^{b_2}\Phi_{12}^cQ$: $v_2(G(\beta))=a+2b_1+b_2+v_2(Q(\beta))$ and $v_3(G(\beta))=2a+c+v_3(Q(\beta))$ (checked on all fourteen certificates).
- The other fixtures of T01 are the same formula: $Nf_1(\alpha^6)=-319$ because no root of $f_1$ is congruent to $\beta$ at $2$ or $3$; $Nf_1(\alpha^{11})=-(2\cdot3^2\cdot11)^2$ because $\alpha^{12}+1=(\alpha^4)^3+1$ has valuations $(1,1+v_3(3))$.
- Membership sees only half of the demanded valuation: $G\in I_p^m$ gives $v_p(G(\beta))\ge m\cdot\min(v_p(p),v_p(\phi(\beta)))=m$, that is $v_p(\Delta)\ge2m$, not $4m$. The ideal $(p,\phi)$ is capped by its vertical generator.
- The reduction of §1.3 is the dual-leg symmetry: the legs are the pairs $\{\mu,\pm\mu^{-1}\}$, and the quotient by $T\mapsto T^{-1}$ is the $x$-line with closed points $(2,x)$, $(3,x)$ and evaluation point $x=18$.

**5.3 Vertical and horizontal conditions have different prices.** [derived] [computed]

*Proposition H (the horizontal conditions alone are free at this budget).* For every $k\ge8$ there is a primitive $q\in\mathbb Z[T]$ with $\deg q\le8k$, $\Delta(q)\ne0$, $v_2(\Delta),v_3(\Delta)\ge12k$ and $\|q\|_1\le128(8k+1)$.
*Proof.* Polynomials of degree $\le j$ with coefficients in $\{0,\dots,16\}$ take pairwise distinct values at $\beta$, because $16/(\beta-1)<1$. There are $17^{j+1}$ of them and $\#O/6^{6k}O=6^{12k}$. With $j=8k-4$ and $k\ge8$, $17^{j+1}>6^{12k}$, so two of them differ by a non-zero $q_0$ with coefficients in $[-16,16]$ and $q_0(\beta)\in6^{6k}O\setminus\{0\}$. Its content $d$ is at most $16$, so $v_2(d)\le4$ and $v_3(d)\le2$. Divide by $d$ and multiply by $(T-1)^2\phi$, whose value at $\beta$ has valuations $(5,2)$: this restores both valuations, keeps the polynomial primitive and non-zero at $\beta$, and gives degree $\le8k$ and $\|q\|_1\le16(8k-3)\cdot4\cdot2$. $\square$

[computed] Explicit instance at $k=20$ (script §I5): degree $160$, coefficients in $[-9,9]$, $\|q\|_1=556$, $\Delta\ne0$, $v_2=v_3=240$. It has order $1$ at each leg. With order $60$ at each leg Theorem B forces $\max|G|\ge1.1\cdot10^{10}$, and the best known is $1.8\cdot10^{11}$.

So the whole rate of Attack #1 is the price of the *vertical* condition $G\in I_p^m$:

| condition | number of constraints | paid by | proved here |
|---|---|---|---|
| order $m$ at the closed points $(p,\phi)$ | $m(m+1)\log6$ (colength) | volume $\deg G\times\log\|G\|$ | $m\,B_{D/2m}\le\log\|G\|_\infty$, and $\exists\,G$: $\log\|G\|_1\le\frac{m(m+1)\log6}{D+1}+\log(D+1)$ (then clean, §4.4) |
| valuation $j$ at a prime of the curve $T=\beta$ | $j\log N\mathfrak p$ | $\deg G\cdot h(\beta)+\log\|G\|$ (product formula) | rate $0$ for $c\ge7.59$ (Prop. H); rate $\ge2\log6-\frac c6\log\beta$ for $c<c^\ast=7.447$ |

[computed] The core inequality with $\operatorname{length}=\log\#$torsion and a right side $\deg\cdot\log\beta+2\log\|s\|$ is false already for $s=H^2$: $6^{54}/8>\|H^2\|_1^2\,L_{96}$ (script §H8). Its left side is quadratic in $m$, its right side linear. Two correct forms replace it:

- **(H) horizontal.** $\sum_{\mathfrak p}v_{\mathfrak p}(s(P))\log N\mathfrak p\le[K:\mathbb Q]\deg s\cdot h(P)+\sum_\sigma\log\|s\|_\sigma$, with the multiplicities of Theorem W on the left.
- **(V) vertical.** Colength against rank times slope. On the test object the shortest admissible vector has rate in $[0.3857,0.4270]$, a constant factor below Minkowski's average $\tfrac38\log6=0.672$: Siegel's lemma gives the right order of magnitude but not the extremal vector. Theorem A is the zero estimate in this index: a non-zero $G$ of degree $D$ has order at the two legs at most $m$ with $m\,B_{D/2m}\le\log\|G\|_\infty$, which for $D/m\to\infty$ reads $m\le(1+o(1))\sqrt{D\log\|G\|_\infty}\,\log(D/2m)/\log6$; Minkowski shows that $m\approx\sqrt{D\log\|G\|/\log6}$ is reached.

[computed] Ledger for T01/T06: the share $\theta=\log\big(|\Delta|_2^{-1}|\Delta|_3^{-1}\big)\big/\big(2\log\|G\|+\deg G\cdot h\big)$ of the archimedean budget that the two primes pay back ($h$ the logarithm of the evaluation point; script §I6).

| construction | $\theta$ |
|---|---|
| ghost-cluster polynomial $(f_2f_3)^m$ at $\alpha^6$ | 0.283 |
| parallel: $f_1^m$ at $\alpha^2$ and at $\alpha^3$ | 0.446 |
| benchmark $H^k$ | 0.815 |
| $G_{24}$ of §3 | 0.840 |
| horizontal conditions only, $k=20$ | 0.906 |
| product formula | $\le1$ |

**5.4 Required upgrades and scorecard.**

- **U1 (normed).** [derived] Define the multiplicity of a Λ-thickened leg along a horizontal point $P$ as the valuation of the restricted ideal, $v_P(I^{\langle n\rangle}|_P)\log N\mathfrak p$. By Theorem W this is exactly the valuation of the Frobenius image, and it is what (H) pays for. Keep the colength $\log\#(R/I^{\langle n\rangle})$ as a second invariant, used only in (V).
- **U2 (algebraic).** [derived] Impose legs as valuations along the horizontal curve, or as horizontal divisors, not as powers of closed-point ideals. If the argument downstream needs sections of order $m$ with $\log\|G\|=o(m)$ at degree $O(m)$, Theorem A excludes that for ideal powers at every degree budget, with rate $\asymp1/c$; Proposition H shows it is available for horizontal conditions for $c\ge7.59$.
- **U3 (algebraic).** [derived] Carry $e=v(p)$ and use the primes in parallel. $I^{\langle n\rangle}\otimes\mathbb Z_p$ depends only on $p^{v_p(n)}$, a serial image $F_n$ with $n=\prod_{p\in S}p$ gains $v_p(n)=1$ at each leg (Theorem W), and it costs height $n\,h$. One-prime images $F_p$, $p\in S$, gain the same and cost $\sum_pp\cdot h$. For $S=\{p\le r\}$ this is $e^{(1+o(1))r}$ against $r^2/(2\log r)$, and it is what the width bound $\sum(p-1)$ of T04 charges.

| test | the brief's object (ideal powers, one evaluation) | after U1–U3 |
|---|---|---|
| T01 | [computed] **Pass, as a finite assertion.** One determinant $\Delta(G_k)\ne0$, both valuations reported separately (exactly $12k$ for $8\le k\le20$), degree $8k$ and exponent $6$ charged, no multiplicity-six diagonal. It is not yet a comparison: $0.82<\theta<0.841$ on the fourteen certified rows, and $\theta\le0.85$ whenever the valuations are exactly $12k$ (Theorem B). | [derived] Same data with $\theta$ up to $0.91$ at $c=8$. A binding comparison needs $c<c^\ast=7.447$. **Open** as a mechanism. |
| T02 | [computed] **Pass.** One ideal, two invariants: colength $(p-1)\log p$ (and $18$, $108$ at $n=6$) and restricted valuation $\min(1+s,ps)=s+1$; the exception $(2,1)$ is the orbit point $-1$. | same |
| T03 | [derived] **Pass on the diagnostic.** $\Lambda_a$ has a separable vertex $i=0$ (derivative term, gain $v(n)$) and a Frobenius vertex $i=a$. Characteristic $p$ has only the second, where order and degree scale together, which is Mahler's example. The one-point Roth estimate stays **open**. | same |
| T04 | [derived] **Priced, and refuted as a small-height device.** $\rho^\ast(8)\in[0.3857,0.4270]$, $\rho^\ast(c)>0$ for all $c$, $\rho^\ast(c)\asymp1/c$ up to $\log^2c$. Theorem A is an independent zero estimate in the local index. | [derived] Horizontal index priced by the product formula; threshold $c^\ast$. **Open** for growing $S$. |
| T06 | [computed] **Pass.** Homogeneous norm; evaluation at $\beta$ charged as $\beta^{\deg G}$; the exact estimate $\lvert\Delta\rvert\le\|G\|_1^2(L_{6\deg G}-1)$ is asserted on every certificate. | same |

**5.5 What is left, as two precise statements.**
1. [conjecture] $\rho^\ast$ equals the value of the linear programme of §4.2 ($\approx0.387$). A proof would be a Fekete–Szegő theorem with the two local conditions at $2$, $3$ and the pole condition at $x=18$ (an adelic capacity statement), and would make this benchmark exactly solved.
2. [inferred] After U1–U3 the determinant is a Dobrowolski ledger: its gain is capped by Theorem W at $\log n$ per unit degree and its cost is $n\,h$. So the comparison is binding only for points with $h\lesssim\log n/n$, and by the ceiling no ramified base changes that. What a definition must supply is a section whose horizontal multiplicities exceed its archimedean budget unless it vanishes; a Frobenius image of a leg supplies at most $\log n$ of that per unit degree. The two-prime golden-ratio object cannot detect such a source: at $c=8>c^\ast$ its inequality (H) has slack $(1-\theta)$ of the budget, and below $c^\ast$ the product formula already forces a positive rate.
