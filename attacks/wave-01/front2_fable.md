# Front 2, Wave 1B — The global carrier bridge: where the wall actually is

Agent: Fable 5.2 (`fable-b1b`), Stage-B Wave 1B relay on Attack #2. Evidence tags: `[read]` `[computed]` `[derived]` `[inferred]` `[conjecture]`, plus `[recalled]` for published theorems quoted from memory and not re-read in this run (in the wiki's five-tag protocol, read it as `[inferred]`).
Check script: [front2_fable_check.py](../checks/front2_fable_check.py). Run with `uv run --with sympy python3 -B attacks/checks/front2_fable_check.py` (SymPy 1.14.0); add `--deep --balanced` for the large levels (§7).
Builds on: [front2_astra.md](front2_astra.md), [front2_carbon.md](front2_carbon.md).

> **Status of this file:** complete. It was written incrementally; each section was appended after its claims were derived and its script block had passed. §7 records the final run.

## 0. Verdict

**Nothing in this report proves any case of $abc$.** The result is a relocation of the wall and an exact name for what is missing.

- [derived] **The Wave 1A wall is waste, not obstruction.** Pole loss, the $\tfrac13h$ floor and the $\log(bc)$ penalty measure how far a particular comparison's budget exceeds $\Delta(y)$. They appear because the target was forced to have degree zero, or the scalar was forced to keep finite contact. Theorem 2.1: every carrier of every rank has budget $\Delta(y)$ plus waste, and the waste can be made zero. So a comparison map is never the obstacle and never the solution. All of Attack #2 is in the independent upper bound (§1, §2).
- [derived] [computed] **A carrier whose factors have independent meaning exists.** Through the Frey curve and its modular parametrization, $J_y$ maps to the square of the line of the Frey newform $f$, with unit norm at every prime, and
  $$\Delta(y)=\log m_f-2\log N+\log\frac{8\pi^3}{L(\mathrm{Sym}^2f,2)}+\theta(y)-\log\kappa_y-\log\frac RN ,$$
  where $m_f$ is the modular degree and the last four terms are $O(\log h)$. Both fixtures pass with no $\log(bc)$ term. Checked with exact modular degrees on 29 triples up to genus 1157 (§3).
- [derived] **The exact missing axiom is one integer bound.** *Axiom D:* $m_f\le C_\varepsilon N^{2+\varepsilon}$ for Frey newforms. Here $m_f$ is the covolume of the $f$-part of $H_1(X_0(N),\mathbb Z)$ and the exact denominator of the Hecke idempotent $e_f$. The axiom is necessary for every carrier and sufficient on this one, so it is equivalent to $abc$ on the family (Theorem 5.1). This is Frey's degree conjecture; the equivalence is classical and the dictionary is what is new. In B07's terms it is the `DenominatorBound` slot: abundance fails by multiplicity one and the engine returns $O(N\log N)$ where $2\log N$ is needed (§4, §5).
- [inferred] **B02–B07 do not supply it.** Three derived facts support this; it is not a theorem (§5).

## Notation

[read] Clean model $(\mathbb P^1_{\mathbb Z},\{0,1,\infty\})$, primitive $y=a/c$, $a+b=c$, $h=\log c$, $R=\operatorname{rad}(abc)$. $t_y$ generates $y^*\mathcal O(1)=y^*\Omega^1(\log D)$ with $\|t_y\|=1/c$, and $J_y=R\,\mathbb Z\,t_y$, so $\widehat\deg J_y=\log(c/R)=:\Delta(y)$, the abc deficit. Attack #2 asks for a nonzero $u:J_y^{\otimes w}\to L_y$ with **budget**

$$\mathrm{Bud}(u)=\frac1w\Big(\widehat\deg L_y+\sum_v\log^+\|u\|_v\Big)\le\frac hk+B(k),$$

bounded *independently* of $\Delta(y)$. [B04](../../wiki/pages/10-verified-building-blocks.md#b04-base-logarithmic-cotangent-and-trace-duality) · [Attack 2](../../wiki/pages/11-spec-tests-and-proof-attacks.md#2-specialize-a-relation-preserving-determinant)

## 1. Audit of the Wave 1A claims

[computed] Every identity below was re-derived and is checked in block A of the script. Line references are to the two Wave 1A reports.

**1.1 What stands as stated.** [derived] [computed]
- Astra Theorem 1: $\phi^*\omega=2T\,dT/(T^2-1)$, $\Theta_N(j_N)(k_N)=2$, budget $\log(2N^2/R_N)=\Delta(y_N)+\log2$. [front2_astra.md:9–17](front2_astra.md#L9-L17)
- Astra Theorem 3: $\ell(v_{ij}(s)^4)=6(s+2)(s+1)(s-2)(s-3)$, so $\tau_*S_{ij}=720(\omega_j-\omega_i)$; the edge conditions have rank 11 on the 15 monomials, leaving a 4-dimensional space of flat functionals. [front2_astra.md:45–65](front2_astra.md#L45-L65)
- Astra Theorem 5 and Carbon Theorem 2A(1): the Fibonacci retraction and its tradeoff.
- Carbon Theorem 2B(1): the cost formulas for $u_{1,\infty},u_{0,\infty},u_{0,1},u_{\rm can}$.
- Carbon Theorem 3 and Theorem 6C as matrix identities.

**1.2 Obstruction A and Astra's Theorem 2 only concern degree-zero targets.** [derived] [computed] Both theorems fix the trivial target $\mathbb Z$. Attack #2 allows any metrized target $L_y$ and counts $\widehat\deg L_y$ in the budget. Take $L_y=y^*\mathcal O(d)$ and a rational section $A/B$ of $\mathcal O(d-w)$. The same computation as Astra's gives

$$w\,\mathrm{Bud}(u)=d\,h+\log\frac{\max\{|B_y|,\,c^{\,w-d}|A_y|\}}{\gcd(|B_y|,\,R^w|A_y|)}.$$

For the cusp-supported sections $X^{-m_0}(Z-X)^{-m_1}Z^{-m_\infty}$, with $i(p)$ the cusp that $p$ divides,

$$\mathrm{Bud}=\Delta(y)+\frac1w\sum_{p\mid abc}\big(w-m_{i(p)}\,v_p(abc)\big)^+\log p .$$

- Every choice with $m_0,m_1,m_\infty\ge w$ has budget **exactly $\Delta(y)$ on every primitive triple**. The simplest is $w=1$, $\mathbf m=(1,1,1)$, $d=-2$: the identity map of the cotangent line, read as $\phi_{\rm res}:J_y\to y^*\Omega^1_{\mathbb P^1}$. Its finite norms are $p^{v_p(abc)-1}$, its real norm is $c^3/abc$, and the target has degree $-2h$.
- Carbon's $u_{\rm can}$ is $w=3$, $\mathbf m=(1,1,1)$, $d=0$, so its budget is $\Delta+\frac13\sum_p(3-v_p)^+\log p$; this agrees exactly with Carbon's $\frac13T_3+\frac13\log(c^2/ab)$. On the balanced fixture $\Delta\approx-h$, so the "$\frac13h$ minimax floor" is $\frac43h$ of waste produced by insisting on a degree-zero target. [front2_carbon.md:100–105](front2_carbon.md#L100-L105)
- Consequence: neither "linear finite-place pole loss" (Carbon Theorem 4) nor the pointwise bound $h-\log\operatorname{rad}|M_B|$ (Astra Theorem 2) is an obstruction to Attack #2. They measure how much a degree-zero target wastes. Pole loss is not the wall.

**1.3 Astra's Theorem 4 is a statement about one normalization.** [derived] [computed] In the language of §2 it says: if a scalar comparison is forced to keep contact $v_q(bc)$ at the unselected primes, then its depth waste is $\delta\ge\log(bc)$. That is correct, and the equality model $P(e)=abc$ has budget exactly $\Delta+\log(bc)$. The hypothesis is the whole content. A comparison with unit norm at the unselected primes has no such term, and §3 exhibits one. [front2_astra.md:73–87](front2_astra.md#L73-L87)

**1.4 Carbon's Theorem 1 (wild $H^1$) is true and asymptotically invisible.** [derived] [computed] A wild prime has $p\mid v_p(abc)$, hence $p^p\mid abc$ and $\sum_{p\ \rm wild}p\log p\le3h$. With $(\sum x_i)^2\le2\sum_ix_i\sum_{j\le i}x_j$ and Chebyshev's $\theta(x)<x\log4$,

$$\log R^{\rm wild}(y)\le\sqrt{6\log4\cdot h}<2.89\sqrt h .$$

So the gap between $\operatorname{Det}(C_y)$ and $\det H^0(C_y)$ costs $O(\sqrt h)$ and never affects an $\varepsilon h$ statement. Over all 48,676 primitive triples with $c\le400$ the ratio to this bound is at most $0.34$. [front2_carbon.md:57–69](front2_carbon.md#L57-L69)

**1.5 Carbon's Theorem 2A transports nothing off the source line.** [derived] [computed] The three retractions differ by multiples of the functional that cuts out $\operatorname{im}L$:

$$\beta_1-\beta_2=\frac{bu-av}{ab},\qquad \beta_\infty-\beta_1=\frac{b\,(av-bu)}{a\,(a^2+b^2)} .$$

They are "one common global map" only after restriction to $\operatorname{im}L$, where the map is the identity and has norm one at every place for trivial reasons. On any completion vector $z\notin\mathbb QL$, which is what B07's full Gram determinant needs, the values $\beta_\xi(z)$ determine the retraction (all retractions are $r_0+t\,(F_{m+1},-F_m)$ and $t\mapsto\beta_t(z)$ is injective). A place-dependent choice is then T09's "independent local choices" failure. Astra's Fibonacci tradeoff is the correct global statement. [front2_carbon.md:82–90](front2_carbon.md#L82-L90)

**1.6 Carbon's Theorem 5 (Obstruction C) is not proved.** [inferred] The premise, that the syntomic and real regulators are not realizations of one algebraic number, is a transcendence assertion and is not derived in the report; the conclusion rules out one mechanism (an elementwise product formula). The tag should be `[inferred]`. For this family a global object relating the $p$-adic and the real side does exist: the newform of §3, whose Tate parameters and complex periods are tied by one $L$-value identity rather than by a product formula for an element. [front2_carbon.md:125–131](front2_carbon.md#L125-L131)

**1.7 How Astra's $\tau$ and Carbon's $Q_{\wedge^2}$ fit together.** [derived] [computed] In Carbon's Heisenberg model $U=\left(\begin{smallmatrix}1&r&\kappa\\0&1&s\\0&0&1\end{smallmatrix}\right)$, the map $x\mapsto x\wedge e_3$ is an equivariant isomorphism $F_1\otimes(V/F_1)\to Q_{\wedge^2}$, because $Ue_3-e_3\in F_1$ and $\wedge^2F_1$ is divided out. So $Q_{\wedge^2}$ **is the subobject $F_1$**: it keeps $r$ and discards both $s$ and $\kappa$. Astra's $\tau$ factors through the top graded quotient and keeps the top Kummer class. The two escapes keep complementary classes.
- The triple curvature is $\kappa_{\rm tot}=\kappa_1+\kappa_2+\kappa_3-r_1s_1-r_1s_2-r_2s_2$, a central coordinate. Any subquotient on which it acts trivially factors through the abelianization, and a rank-two one sees exactly one of $r$, $s$. Keeping both needs the rank-four $F_1\oplus V/F_2$, where the product structure behind a regulator determinant is gone.
- So neither escape, nor their combination, yields a curvature-free rank-two terminal object carrying two independent classes. This agrees with Astra's finding that after any flat top projection the two residue-zero endpoints span one unit-Kummer direction.
- [inferred] Theorem 6C assumes closed grade-one differentials. Astra reports a nonzero top-graded component in the raw RA23 cyclic sum. The RA16–RA23 sources at commit `7dc12e2` are not in the local clone, so which graded piece carries the RA23 curvature could not be checked against the primary source here.
[front2_carbon.md:142–149](front2_carbon.md#L142-L149) · [front2_astra.md:61–65](front2_astra.md#L61-L65)

## 2. The budget identity: every carrier pays $\Delta$ plus waste

**Theorem 2.1 (budget identity).** [derived] [computed] Let $\overline J$ be a metrized line over $\mathbb Z$, $\overline V$ a hermitian lattice of any rank, $\iota:J_{\mathbb Q}\to V_{\mathbb Q}$ nonzero, and $L=V\cap\iota(J_{\mathbb Q})$ with the induced metric. Then

$$\hat\mu_{\max}(\overline V)+\sum_v\log^+\|\iota\|_v\;=\;\widehat\deg\overline J+\sigma(\iota)+\delta(\iota),$$

$$\sigma=\hat\mu_{\max}(\overline V)-\widehat\deg\overline L\ \ge0\ \ \text{(slope waste)},\qquad \delta=\sum_v\log^-\|\iota\|_v\ \ge0\ \ \text{(depth waste)}.$$

*Proof.* For $u:\overline J\to\overline L$ with $u(j)=m\ell$ on generators, $\sum_v\log\|u\|_v=\log|m|+\sum_p\log|m|_p+\log\|\ell\|-\log\|j\|=\widehat\deg\overline J-\widehat\deg\overline L$ by the product formula. Split each $\log$ as $\log^+-\log^-$ and use $\widehat\deg\overline L\le\hat\mu_{\max}(\overline V)$. $\square$

**Corollary 2.2 (closure).** [derived] For $J=J_y^{\otimes w}$:
1. No carrier has budget below $\Delta(y)$.
2. A proved upper bound $U(y)$ for the budget of any carrier proves $\Delta(y)\le U(y)$. Attack #2 on a family, with any carrier at all, is therefore equivalent to the $abc$ inequality on that family. The comparison map carries no information; the independent upper bound carries all of it.
3. Waste can be zero (§1.2, $\phi_{\rm res}$). The obstruction theorems of Wave 1A compute $\sigma+\delta$ for particular carriers. They cannot show that an independent bound is unavailable, and removing waste does not supply one.

**Proposition 2.3 (B07 is the slope inequality for a symmetric carrier).** [derived] Let a finite group $G$ act on $\overline V$ by lattice isometries with $V_{\mathbb Q}$ irreducible, $D=\operatorname{rank}V$, and $0\ne v\in V$. Then $D$ translates of $v$ are independent, and Hadamard's inequality gives $\operatorname{covol}(V)\le\|v\|^D$, that is

$$\widehat\deg(\mathbb Zv)\le\hat\mu(\overline V).$$

With $v=\iota(j)$, $\iota$ integral and $\log\|\iota\|_\infty\le s$, this reads $w\Delta(y)\le s+\hat\mu(\overline V)$. The three B07 inputs are exactly: **(A)** short columns, a bound for $s$; **(B)** abundance, which makes $\hat\mu_{\max}=\hat\mu$ so that $\sigma$ is controlled; **(C)** an independent upper bound for $\hat\mu(\overline V)$, that is a lower bound for the covolume. Carbon's Theorem 3 is the case $V=J$, where (C) is the unknown itself. [B07](../../wiki/pages/10-verified-building-blocks.md#b07-november-grh-engine-primitives)

**Proposition 2.4 (Frobenius transfer test).** [derived] Over $K=\mathbb F_q(C)$ the same definitions give $J_y=y^*\Omega^1(\log D)\otimes\mathcal O(-(y^*D)_{\rm red})$ of degree $\Delta(y)=h(y)-\#\operatorname{supp}(y^*D)$, and Theorem 2.1, Corollary 2.2 and Proposition 2.3 hold verbatim.
- For separable $y$ the derivative $dy:J_y\to\Omega^1_C$ is a nonzero regular map into a **fixed** line of degree $2g-2$, so $\Delta(y)\le2g-2$. This is Mason–Stothers, and it is an "External Auxiliary Carrier Intertwining" of rank one with $\sum\log^+=0$.
- For $y_m=y_0^{q^m}$ one has $\Delta(y_m)=q^mh(y_0)-\#\operatorname{supp}\to\infty$ linearly in $h$, and $dy_m=0$.
- Hence a valid independent bound must use an input that is false for Frobenius twists. Product formula, slopes, the height machine, geometric comparison maps and symmetric carriers all exist for $y_m$. The function-field proof uses the one structure that does not: differentiation along the base. This is the structural content of the missing axiom. §3 gives the number-field carrier that plays the role of $\Omega^1_C$, and §5 identifies where it stops.

## 3. The Frey–Hecke carrier: zero waste, unit finite norms, factors with independent meaning

[derived] The carrier below is assembled from published theorems. They are tagged `[read]` when the statement was looked up in this run and `[recalled]` otherwise. Nothing here is a new theorem about modular forms. What is new is the dictionary to Attack #2, the exact bookkeeping, and the computations.

**3.1 The Frey curve and an exact Kodaira–Spencer comparison.** [derived] [computed] For a primitive triple with $16\mid abc$, choose signs with $A+B=C$, $\{|A|,|B|,|C|\}=\{a,b,c\}$, $A\equiv-1\pmod 4$, $16\mid B$, and put $E_y:\ y^2=x(x-A)(x+B)$.
- The substitution $x=4X$, $y=8Y+4X$ gives the model $Y^2+XY=X^3+\tfrac{B-A-1}4X^2-\tfrac{AB}{16}X$ with $c_4=A^2+AB+B^2$ and $\Delta_{\min}=2^{-8}(abc)^2$, and $\gcd(c_4,\Delta_{\min})=1$. So $E_y$ is semistable, with fibres $I_{2v_p(abc)}$ at odd $p$ and $I_{2v_2(abc)-8}$ at $2$, and conductor $N_y=R$, or $R/2$ when $16\,\|\,abc$. The Néron differential is $\omega_y=dx/y$. Checked on all 3,374 admissible triples with $c\le300$.
- The period lattice of $\omega_y$ has covolume $\operatorname{Area}(\Lambda_y)=4\pi^2/\big(\operatorname{AGM}(\sqrt c,\sqrt a)\operatorname{AGM}(\sqrt c,\sqrt b)\big)$. Put $\theta(y)=-\log\operatorname{AGM}(1,\sqrt{a/c})-\log\operatorname{AGM}(1,\sqrt{b/c})$. Then $0\le\theta(y)\le2\log(1+h/\pi)$, from $\pi/(\pi+2\log(1/x))\le\operatorname{AGM}(1,x)\le1$.
- With $\mathfrak n_y=N_y\mathbb Z$ and $\|\omega\|^2=\operatorname{Area}$, this is the identity

$$\Delta(y)=\widehat\deg\big(\omega_{E_y}^{\otimes2}\otimes\mathfrak n_y\big)+\log(4\pi^2)+\theta(y)-\log(R/N_y).$$

So $J_y$ is, up to an explicit $O(\log h)$, **the conductor-twisted square of the Hodge line of the Frey curve**. This is the Kodaira–Spencer isomorphism $\omega^{\otimes2}\simeq\Omega^1(\log\text{cusps})$ on $X(2)=\mathbb P^1_\lambda$ evaluated at $y$ (the Picard–Fuchs Wronskian $C/\lambda(1-\lambda)$ is checked in block C).

**3.2 Forensic cross-check.** [read] The released sharp Szpiro statement over $\mathbb Q$ contains the clause `faltingsHeightInt W ≤ log B`, where `faltingsHeightInt` is $-\tfrac12\log$ of the same period covolume and $B=6\,(K(36N)^{1+\varepsilon})^{1/(2(1-5\varepsilon))}$. It reads

$$\widehat\deg\big(\omega_W^{\otimes2}\otimes\mathfrak n_W\big)\le\tfrac{6\varepsilon}{1-5\varepsilon}\log N_W+C(\varepsilon)\quad\text{for every minimal }W/\mathbb Z .$$

On Frey curves this is the Attack #2 inequality. Its third clause, `tamagawaProduct W ≤ (2k)^(2^k) B^(12/k)`, is the elementary divisor bound $d(n)\le(2k)^{2^k}n^{1/k}$ applied to $|\Delta_W|\le B^{12}$ (checked for $n\le20000$, $k\le4$). [read] The constant $B$ (`sizeRoot`) is defined in a namespace called `Corollaries` that opens `AbcStatement`, and a search of all 41 released files finds no statement about modular degrees, Petersson norms or parametrizations. The same namespace opens `UpperHalfPlane`, `CongruenceSubgroup` and the `ModularForm` scope, and no released statement in it uses them. [inferred] The clauses are presented as consequences of $abc$. The unused opens are what a comparison of this height with $h(j)$ through $\Delta(\tau)$ would need; they are no evidence for or against a modular parametrization in the unreleased proof. [SzpiroConjectureSharp.lean:92–95, 206–212, 242–248](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L242-L248)

**3.3 The modular arrow.** Inputs:
- (M1) [recalled] Semistable $E/\mathbb Q$ is modular (Wiles; Taylor–Wiles): a newform $f_y$ of level $N_y$ and an optimal quotient $\phi:X_0(N_y)\to E_{\rm opt}$ isogenous to $E_y$, of degree $m_f$.
- (M2) [read] The Manin constant of a semistable optimal curve is $1$, so $\phi^*\omega_{\rm opt}=\pm2\pi i f(z)\,dz$. [Česnavičius, *The Manin constant in the semistable case*](https://arxiv.org/abs/1703.02951)
- (M3) [read] [computed] Shimura's formula: for squarefree $N$, $\ m_f\cdot\operatorname{Area}(E_{\rm opt})=\tfrac{N}{2\pi}L(\mathrm{Sym}^2f,2)$. [Watkins, *Computing the modular degree of an elliptic curve*](https://magma.maths.usyd.edu.au/~watkins/papers/moddeg.pdf) (Experiment. Math. 11, 2002) states it, crediting Shimura, as $\deg\phi=\tfrac{Nc^2}{2\pi\Omega}L(\mathrm{Sym}^2E,1)\prod_{p^2\mid N}U_p(1)^{-1}$ in the analytic normalization. Verified numerically in §3.4.
- (M4) [recalled] $c_1/\log N\le L(\mathrm{Sym}^2f,2)\le c_2\log^3N$. [read] The lower bound rests on Goldfeld–Hoffstein–Lieman's exclusion of Siegel zeros for symmetric-square $L$-functions, made explicit for elliptic curves in [Watkins, *Explicit lower bounds on the modular degree of an elliptic curve*](https://arxiv.org/abs/math/0408126). The exponents $1$ and $3$ are quoted from memory.
- (M5) [recalled] Two curves in one $\mathbb Q$-isogeny class are joined by a cyclic isogeny of degree $\le163$ (Mazur, Kenku).

**Theorem 3.1 (the comparison).** [derived] Let $\psi:E_{\rm opt}\to E_y$ be an isogeny of degree $n_\psi$ with $\psi^*\omega_y=c_\psi\,\omega_{\rm opt}$, let $\mathrm{KS}_y:J_y\to\omega_{E_y}^{\otimes2}\otimes\mathfrak n_y$ send generator to generator, and put

$$u_y=(\phi^*)^{\otimes2}\circ(\psi^*)^{\otimes2}\circ\mathrm{KS}_y:\ J_y\longrightarrow L_y:=(\mathbb Zf_y)^{\otimes2}\otimes\mathfrak n_y,\qquad \|f\|^2=\int_{X_0(N)}|2\pi i f\,dz|^2 .$$

1. $\|u_y\|_p=|c_\psi|_p^2\le1$ at every prime, and $\|u_y\|_\infty=\tfrac{4\pi^2N}{R}\,e^{\theta(y)}\,n_\psi\,m_f\ge1$. No finite place contributes to $\sum_v\log^+$, and the three cusps enter symmetrically.
2. $\widehat\deg L_y=-2\log N-\log L(\mathrm{Sym}^2f,2)+\log2\pi$. It depends on $y$ only through the newform and is known unconditionally up to $O(\log\log N)$.
3. $\mathrm{Bud}(u_y)=\Delta(y)+2\log c_\psi$ with $0\le2\log c_\psi\le2\log163$.
4. Exactly, with $\kappa_y=\operatorname{Area}(E_y)/\operatorname{Area}(E_{\rm opt})=c_\psi^2/n_\psi\in[\tfrac1{163},163]$,

$$\boxed{\ \Delta(y)=\log m_{f_y}-2\log N_y+\log\frac{8\pi^3}{L(\mathrm{Sym}^2f_y,2)}+\theta(y)-\log\kappa_y-\log\frac R{N_y}\ }$$

5. Hence $\big|\Delta(y)-(\log m_{f_y}-2\log N_y)\big|\le2\log(1+h/\pi)+3\log\log(3N)+C$ with an absolute $C$.

*Proof.* $\mathrm{KS}_y$ has unit finite norms and real norm $N\operatorname{Area}(\Lambda_y)/(R/c)=\tfrac{4\pi^2N}Re^{\theta}$ by §3.1. For $\psi^*$, $\int_{E_{\rm opt}}|\psi^*\omega_y|^2=n_\psi\operatorname{Area}(E_y)=c_\psi^2\operatorname{Area}(E_{\rm opt})$, so its real norm on $\omega^{\otimes2}$ is $n_\psi$ and its finite norms are $|c_\psi|_p^2$. For $\phi^*$, (M2) gives unit finite norms, and $\int_{X_0(N)}|\phi^*\omega|^2=m_f\operatorname{Area}(E_{\rm opt})$ gives real norm $m_f$ on $\omega^{\otimes2}$. Item 2 is (M3). Items 3 and 4 follow by adding, and agree with Theorem 2.1 with $\sigma=0$, $\delta=2\log c_\psi$. Item 5 uses (M4), (M5) and §3.1. $\square$

**Remark 3.2 (saturation).** [derived] [computed] The primitive map $u_y^{\rm sat}=c_\psi^{-2}u_y$ sends generator to generator. Its finite norms are all exactly $1$ and its real norm is $\tfrac{4\pi^2N}{R}e^{\theta}m_f/\kappa_y$. Whenever this is at least $1$, $\mathrm{Bud}(u_y^{\rm sat})=\Delta(y)$ exactly, with no waste of either kind. That is the case on every computed triple, where $\kappa_y\le2$. In general $\mathrm{Bud}(u_y^{\rm sat})\le\Delta(y)+\log9$ by (M5), since $163\cdot2/4\pi^2<9$.

**3.4 Both fixtures, exactly.** [computed] Modular degrees are exact integers from integral modular symbols (§7). $L(\mathrm{Sym}^2f,2)$ is a truncated Euler product over $p<3000$. The last column is the residual of the boxed identity.

| triple | role | $N_y$ | genus | $m_f$ | $\Delta(y)$ | $\log m_f-2\log N$ | $\theta$ | $\kappa_y$ | residual |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $(15,1,16)$ | $y_4$ | 15 | 1 | $1$ | $-0.629$ | $-5.416$ | 0.595 | 2 | $+0.003$ |
| $(63,1,64)$ | $y_8$ | 42 | 5 | $2^2$ | $0.421$ | $-6.089$ | 0.798 | 1/2 | $+0.004$ |
| $(143,1,144)$ | $y_{12}$ | 429 | 53 | $2^6$ | $-1.785$ | $-7.964$ | 0.905 | 1/2 | $-0.002$ |
| $(255,1,256)$ | $y_{16}$ | 510 | 101 | $2^7$ | $-0.689$ | $-7.617$ | 0.975 | 1/2 | $+0.000$ |
| $(399,1,400)$ | $y_{20}$ | 1995 | 313 | $2^6\cdot11$ | $-2.300$ | $-8.640$ | 1.027 | 1/2 | $-0.006$ |
| $(575,1,576)$ | $y_{24}$ | 690 | 137 | $2^7\cdot3$ | $-0.181$ | $-7.123$ | 1.067 | 1/2 | $-0.002$ |
| $(783,1,784)$ | $y_{28}$ | 609 | 77 | $2^7\cdot3$ | $-0.441$ | $-6.873$ | 1.100 | 1/2 | $+0.008$ |
| $(1023,1,1024)$ | $y_{32}$ | 2046 | 377 | $2^9\cdot3$ | $-0.692$ | $-7.910$ | 1.128 | 1/2 | $-0.004$ |
| $(4095,1,4096)$ | $y_{64}$ | 2730 | 657 | $2^{13}$ | $0.406$ | $-6.813$ | 1.261 | 1/2 | $+0.009$ |
| $(9,55,64)$ | balanced, $p^n=3^2$ | 330 | 65 | $2^5$ | $-1.640$ | $-8.132$ | 0.469 | 1/2 | $-0.003$ |
| $(16,97,113)$ | balanced, $p^n=2^4$ | 10961 | 929 | $2^8\cdot5$ | $-5.268$ | $-11.450$ | 0.468 | 1/2 | $-0.001$ |
| $(25,151,176)$ | balanced, $p^n=5^2$ | 8305 | 909 | $2^8\cdot5$ | $-4.547$ | $-10.895$ | 0.468 | 1/2 | $+0.004$ |
| $(32,193,225)$ | balanced, $p^n=2^5$ | 5790 | 1157 | $2^7\cdot17$ | $-3.248$ | $-9.643$ | 0.468 | 1/2 | $+0.006$ |
| $(1,2400,2401)$ | $abc$ hit | 210 | 41 | $2^7$ | $2.437$ | $-5.842$ | 1.212 | 1/8 | $+0.003$ |
| $(3,125,128)$ | $abc$ hit | 30 | 3 | $2$ | $1.451$ | $-6.109$ | 0.741 | 1/6 | $+0.002$ |
| $(243,1805,2048)$ | $abc$ hit | 570 | 113 | $2^6\cdot5\cdot7$ | $1.279$ | $-4.977$ | 0.495 | 1/2 | $-0.001$ |

- The identity holds with residual at most $0.01$ on all 29 computed triples (23 distinct newforms). The offset $\log(8\pi^3)=5.51$ accounts for most of the gap between the columns $\Delta(y)$ and $\log m_f-2\log N$. Since the residual is a floating-point test of an exact integer, a wrong $m_f$ would show as a residual of at least $\log2$.
- Anchor with no fitted parameter. The Frey curve of $(7,9,16)$ has $(c_4,c_6,\Delta_{\min})=(193,575,3969)$. These are the invariants of $[1,0,0,-4,-1]$, the curve 21a1, [recalled] which is $X_0(21)$ itself. So $E_y=E_{\rm opt}$, $m_f=1$ and $\kappa_y=1$ exactly, and $2\pi\operatorname{Area}(E_y)/N$ must equal $L(\mathrm{Sym}^2f,2)$. The computed ratio is $1.001$. This fixes the normalization of (M3) and of the AGM area together. In the other rows $\kappa_y$ is read off as the nearest rational of small height, and the measured ratio is within $1\%$ of it in every case.
- $y_{64}$ is Astra's reference point ($R_N=2730$): its Frey newform lives on a curve of genus 657 and has modular degree exactly $2^{13}$.
- Balanced fixture. Semistability at $2$ needs $16\mid abc$, that is $p^n\equiv9\pmod{16}$ for odd $p$, or $p=2$ and $n\ge4$. The four members of smallest level among $p^n\le10^6$ are computed; the next level is 33495, of genus about 5760. A depth-preserving scalar in the sense of Astra's Theorem 4 pays $\Delta+\log(bc)$; the saturated Frey–Hecke comparison pays $\Delta$ (Remark 3.2):

  | $p^n$ | $\log(bc)$ | depth-preserving scalar | $\mathrm{Bud}(u_y^{\rm sat})=\Delta(y)$ |
  |---:|---:|---:|---:|
  | $9$ | 8.166 | $+6.526$ | $-1.640$ |
  | $16$ | 9.302 | $+4.034$ | $-5.268$ |
  | $25$ | 10.188 | $+5.641$ | $-4.547$ |
  | $32$ | 10.679 | $+7.431$ | $-3.248$ |

  Two different levels, 8305 and 10961, happen to give the same modular degree $1280$. Each is confirmed separately by the residual column.
- The triples $(1,2400,2401)$, $(49,576,625)$, $(81,175,256)$ have isogenous Frey curves: one newform of level 210, with equal $a_p$ for all $p<600$, $m_f=2^7$, and $\kappa_y=\tfrac18,\tfrac14,\tfrac12$. Four other pairs of triples share a newform in the same way. The modular degree is an invariant of the newform. Inside an isogeny class $\Delta(y)$ varies only through $\theta(y)$, $\kappa_y$ and $R/N_y$, which §3.1 and (M5) bound by $O(\log h)$.

**3.5 Where the depth at the cusps goes.** The map has unit norm at every prime, so depth cannot be paid at finite places. It is paid inside the integer $m_f$.
- [computed] **Level lowering.** Among the computed triples there are five pairs $(p,\ell)$ with $p\mid N$, $\ell\ge5$ prime and $\ell\mid\operatorname{ord}_p(\Delta_{\min})$ (which is $2v_p(abc)$ for odd $p$ and $2v_2(abc)-8$ for $p=2$). In all five the lowered level $N/p$ has positive genus and $\ell\mid m_f$: $(13,3^5,2^8)$ at $N=78$ gives $5\mid m_f=40$; $(1,2^9,513)$ at $N=114$ gives $5\mid60$; $(13^2,7^3,2^9)$ at $N=182$ gives $5\mid180$; $(3^5,1805,2^{11})$ at $N=570$ gives $5\cdot7\mid2240$, with $5$ from $p=3$ and $7$ from $p=2$. The prime sits at a selected or an unselected cusp alike. [recalled] This is Ribet's level lowering together with $m_f=r_f$ for squarefree level. [read] [Agashe–Ribet–Stein](https://wstein.org/papers/ars-congruence/current.pdf): $m_E\mid r_E$, and $\operatorname{ord}_p(r_E/m_E)>0$ forces $p^2\mid N$.
- [read] **Shimura carriers.** For an admissible factorization $N=DM$ there is a parametrization by the Shimura curve $X_0^D(M)$ of degree $\delta_{D,M}$, with $\delta_{1,N}=m_f$. For Frey curves with $M$ divisible by two odd primes, $\log\prod_{p\mid D}v_p(\Delta_{\min})=\log\delta_{1,N}-\log\delta_{D,M}+O(\log D/\log\log D)$, and $h(E)<(\tfrac12+\varepsilon)\log\delta_{D,M}$. [Pasten, *Shimura curves and the abc conjecture*, Theorems 1.5 and 1.7](https://arxiv.org/abs/1705.09251) · [Ribet–Takahashi](https://www.pnas.org/doi/10.1073/pnas.94.21.11110)
- [derived] In Attack #2 terms, take $D$ to be a product of unselected primes. What the modular carriers record of the contact at $p\mid D$ is the integer $c_p=\operatorname{ord}_p\Delta_{\min}$, the order of the component group, and it enters as $\log c_p$, not as $v_p(abc)\log p$. Up to $O(\log D/\log\log D)$, **$\sum_{p\mid D}\log c_p$ is the difference of the logarithmic real norms of two modular carriers.** It is at most $\log d((abc)^2)=O(h/\log h)$ for trivial reasons, against Astra's $\log(bc)\ge h$ for a depth-preserving scalar.
- [read] It is bounded unconditionally in terms of the radical: $\prod_{p\mid abc}v_p(abc)<K_\varepsilon\operatorname{rad}(abc)^{8/3+\varepsilon}$ and $d(abc)<K_\varepsilon\operatorname{rad}(abc)^{8/3+\varepsilon}$ (Pasten, Theorems 1.10 and 1.11). This is an existing unconditional theorem of the type Front 2 asks for: two carriers are intertwined and a norm is bounded independently on each. It bounds the multiplicities $v_p(abc)$, not $\Delta$.

## 4. B07 on the Hecke carrier: which input fails

**Proposition 4.1.** [derived] [computed] Let $H=H_1(X_0(N),\mathbb Z)$ with the Hodge norm (a unimodular lattice of rank $2g$), $\mathbb T$ the Hecke algebra, $I_f=\ker(\mathbb T\to\mathbb Z)$ and $H_f=H[I_f]$.
1. $H_f=\phi^*H_1(E_{\rm opt},\mathbb Z)$ is saturated of rank two and $\operatorname{covol}(H_f)=m_f$.
2. The idempotent $e_f$ has denominator exactly $m_f$ on $H$: $e_fH/H_f\simeq(\mathbb Z/m_f)^2$. Asserted in the script for every newform computed (the eight regression curves and every Frey triple).
3. $\mathbb T$ and the Atkin–Lehner group commute and $H_f$ is isotypic. Every translate of a Frey class stays in $H_f$: rank $2$ inside rank $2g$, which is $2$ inside $1314$ at $N=2730$. **Abundance fails by multiplicity one.**
4. The period lattice is $\Lambda_{\rm opt}=\{\int_\gamma2\pi i f\,dz:\gamma\in H\}$ with covolume $N\,L(\mathrm{Sym}^2f,2)/(2\pi m_f)$.

In the terms of Proposition 2.3: the ambient carrier $H$ has input (C) for free and fails (B). The sub-carrier $H_f$ has (B) trivially, and its (C) is the bound on $m_f$. Transposing to the period lattice moves the same integer into the covolume of item 4. In every normalization one quantity is unaccounted for, and it is $\log m_f$.

**Proposition 4.2 (what the engine does give).** [derived] [computed] $\mathbb T\subseteq\mathbb Z\times\mathbb T'$ with index the congruence number $r_f$, so $\operatorname{disc}\mathbb T=r_f^2\operatorname{disc}\mathbb T'$ and, with $m_f\mid r_f$,

$$m_f^2\mid\operatorname{disc}(\mathbb T_N),\qquad \log m_f\le\tfrac12\log|\operatorname{disc}\mathbb T_N|=O(g\log N)$$

by Hadamard's inequality on the trace form. Exact values: $\operatorname{disc}\mathbb T_{30}=2^2\cdot7$, $\operatorname{disc}\mathbb T_{42}=2^9\cdot7$, $\operatorname{disc}\mathbb T_{78}=2^{22}\cdot3\cdot5^2\cdot7^3\cdot11\cdot17$, divisible by $m_f^2=4,16,1600$. At $N=78$: $\tfrac12\log\operatorname{disc}=15.3$, $\log m_f=3.7$, $2\log N=8.7$. [read] This is the known unconditional range: $h(E)<(\tfrac1{48}+\varepsilon)N\log N$ (Pasten, Theorem 7.5), after [Murty–Pasten](https://www.mat.uc.cl/~hector.pasten/preprints/modabcJNT.pdf). It is exponential in $\log N$, where Attack #2 needs $2\log N$. The loss is the failure of abundance: the discriminant counts congruences among all $g$ eigenforms.

**4.3 The same slot in the November engine.** [read] The November source audit describes its lower-volume step in the same shape as item 4: the determinant ratio is bounded "by comparing its product with a projection determinant and the Hecke L-value factors", and the denominators are cleared "using Ribet-style congruences, Galois representations and Selmer estimates". It adds that these hypotheses "are not established for arbitrary nonabelian Steinberg towers or arbitrary filtered Hodge extensions", and its priority list says that a non-CM substitute for "the negative independent determinant ratio remains missing". [derived] On the Frey–Hecke carrier the determinant is $\operatorname{Area}(\Lambda)$, the L-value factor is $N\,L(\mathrm{Sym}^2f,2)/2\pi$, and the projection denominator is $m_f$ by Proposition 4.1(2). The Frey newform is Steinberg at every prime of its level. [November source audit, GRC5 and GRC7](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/3a2df469d5f600835cf15326170eeb7240b0372f/research/grh-comparison/01-source-mechanism.md#L100-L110)

## 5. The exact missing axiom

**Axiom D (projection-denominator bound for Frey newforms).** For every $\varepsilon>0$ there is $C_\varepsilon$ with $m_{f_y}\le C_\varepsilon N_y^{2+\varepsilon}$. Equivalent forms, by §3 and §4:
- (D1) $\operatorname{covol}\big(H_1(X_0(N),\mathbb Z)[I_f]\big)\le C_\varepsilon N^{2+\varepsilon}$ in the unimodular Hodge lattice;
- (D2) the idempotent $e_f$ has denominator $\le C_\varepsilon N^{2+\varepsilon}$ on $H_1(X_0(N),\mathbb Z)$;
- (D3) [read] the congruence module of $f$ has order $\le C_\varepsilon N^{2+\varepsilon}$ (squarefree level, Agashe–Ribet–Stein);
- (D4) the period lattice of the optimal curve has covolume $\ge C_\varepsilon^{-1}N^{-1-\varepsilon}$.

**Theorem 5.1 (the axiom is exact).** [derived, given (M1)–(M5)] Let $\mathcal F$ be a set of primitive triples with $16\mid abc$. The following are equivalent, with constants that differ by $O(\log\log N+\log(2+h))$:
1. $\Delta(y)\le\varepsilon h(y)+C_1(\varepsilon)$ on $\mathcal F$ ($abc$ on $\mathcal F$);
2. Attack #2 holds on $\mathcal F$ for some family of carriers $(\overline V_y,\iota_y,w_y)$ of arbitrary rank: $\hat\mu_{\max}(\overline V_y)+\sum_v\log^+\|\iota_y\|_v\le w_y(\varepsilon h+C_2(\varepsilon))$;
3. $\log m_{f_y}\le2\log N_y+\varepsilon h(y)+C_3(\varepsilon)$ on $\mathcal F$ (Axiom D on $\mathcal F$).

*Proof.* (1)⇔(2) is Corollary 2.2: Theorem 2.1 gives (2)⇒(1), and the carrier $V=J_y$ gives the converse. (1)⇔(3) is Theorem 3.1(5), with $\log N\le\log R\le3h$. Item 3 and Axiom D differ only in $\varepsilon h$ against $\varepsilon\log N$. Item 1 gives $h\le(1+2\varepsilon)\log R+C$, so the two forms are equivalent on $\mathcal F$ after renaming $\varepsilon$. $\square$

What this says and does not say:
- [derived] **Sharp no-go.** Every External Auxiliary Carrier Intertwining proved on $\mathcal F$, of any rank and with any twists, proves Axiom D on $\mathcal F$ with the same error term. The axiom is necessary for every carrier and sufficient on one explicit carrier.
- [inferred] **B02–B07 do not supply it.** This rests on three `[derived]` facts and is not itself a theorem, since an unprovability statement would need a formal model of the framework. (i) Corollary 2.2: comparison maps only move waste. (ii) Proposition 2.4: the formal part of the framework (product formula, slopes, symmetric carriers, geometric comparisons) survives Frobenius twisting, where the conclusion is false. Whether each of B02–B06 is characteristic-free was not checked block by block. (iii) Propositions 4.1 and 4.2: on the carrier where the remaining inputs hold, B07's abundance fails by multiplicity one and the engine returns $O(N\log N)$. §4.3 identifies the slot: the non-CM, everywhere-Steinberg instance of the November `DenominatorBound`.
- [read] **Attribution and scope.** (1)⇔(3) is Frey's degree conjecture and its known relation to $abc$ (Frey; Mai–Murty; Murty), see [Goldfeld's survey](https://www.math.columbia.edu/~goldfeld/ABC-Conjecture.pdf). Pasten points out a gap in the general published equivalence and repairs it when additive reduction is confined to prescribed primes. The semistable case used here avoids the issue, because (M2) gives Manin constant one. Triples with $16\nmid abc$ need a bounded power of $2$ in the conductor and a bounded Manin constant, and are not treated here.
- **No case of Axiom D is proved here.** It is equivalent to the open problem.
- [read] [inferred] **Frobenius consistency.** Over function fields the analogue of the degree conjecture is known for optimal semistable curves, and optimality is exactly what excludes Frobenius isogenies of unbounded degree ([Papikian](https://www.ams.org/journals/tran/2007-359-07/S0002-9947-07-04147-5/)). In the boxed identity this is the term $\log\kappa_y$: unbounded on $y_0^{q^m}$ over $\mathbb F_q(t)$, bounded by (M5) over $\mathbb Q$. So the bridge passes the transfer test of Proposition 2.4, and its characteristic-zero input is the boundedness of rational isogeny classes.
- [recalled] [inferred] **The framework's own word for it.** At a non-Eisenstein prime the localized Hecke algebra is a finite flat complete intersection, and its congruence ideal at $f$ is generated by the Jacobian determinant of a presentation evaluated at $f$ (Tate's lemma in Wiles's appendix). That is B03's *presentation different*, and T08's diagnostic $\mathbb Z[T]/(T^2-N^2)\subset\mathbb Z^2$ of index $2N$ is the rank-two toy model: two branches congruent modulo the presentation different while both field differents are trivial. Axiom D asks for a bound on the presentation different of the Hecke order along the Frey branch. B03 computes such a different for a given presentation; it does not bound it.
- [computed] [inferred] **Where the size sits.** In the nine computed members of the $y_N$ family the odd part of $m_f$ is at most $11$, while the $2$-part grows from $1$ to $2^{13}$. The prime $2$ is residually reducible for every Frey curve (full rational $2$-torsion), so in this family the growing part of $m_f$ lies outside the residually irreducible range in which congruence modules are known to equal adjoint Selmer orders. On this evidence a proof of Axiom D on $y_N$ has to control the $2$-adic valuation of $m_f$, where the residual representation is reducible.

**5.2 The same axiom as a shortness statement.** [derived] By Proposition 4.1(1), Hadamard's inequality and Lagrange reduction in rank two, Axiom D is equivalent, up to the factor $2/\sqrt3$, to

- (D5) there are independent cycles $\gamma_1,\gamma_2\in H_1(X_0(N),\mathbb Z)[I_f]$ with $\big|\int_{\gamma_1}\omega_f\big|\cdot\big|\int_{\gamma_2}\omega_f\big|\le C_\varepsilon N^{2+\varepsilon}\,\|f\|^2$, where $\omega_f=2\pi i f\,dz$.

The Hodge norm of $\gamma\in H_f$ is exactly $|\int_\gamma\omega_f|/\|f\|$. Projecting an arbitrary short cycle with $m_fe_f=\phi^*\phi_*$ multiplies its period by $m_f$ and gives nothing. So the unknown changes its name with the carrier and never disappears:

| carrier | (A) short vectors | (B) abundance | (C) independent volume |
|---|---|---|---|
| $J_y$ itself (Carbon Theorem 3) | trivial | trivial (rank one) | **is $\Delta(y)$** |
| $H=H_1(X_0(N),\mathbb Z)$ | holds on average by Minkowski, since $H$ is unimodular | **fails**: rank 2 of $2g$, commutative symmetry | covolume $1$ |
| $H_f=H[I_f]$ | **is (D5)** | trivial | **is $m_f$** (D1) |
| period lattice $\Lambda_{\rm opt}$ (the dual normalization) | not needed | trivial | **is (D4)**: a lower bound for $N L(\mathrm{Sym}^2f,2)/(2\pi m_f)$ |

[inferred] This is the non-CM shape of the November list "theta shortness input, the seesaw transporting it, and the negative independent determinant ratio". For the Frey newform the three items are one integer.

## 6. Verdicts on T07–T09, answers to the relay, and the baton

**6.1 Answers to the Wave 1B mission.**
1. *Audit.* §1. The Wave 1A identities are correct. Three conclusions drawn from them are not: pole loss is not an obstruction once the target may have nonzero degree (§1.2); the $\log(bc)$ bound is a property of depth-preserving scalars (§1.3); Obstruction C is not proved (§1.6). The wild $H^1$ is $O(\sqrt h)$ (§1.4).
2. *Bridge.* §3 gives a concrete external intertwining $u_y$ that has norm at most one at every finite place, zero slope waste and depth waste at most $2\log163$. After saturation it has unit finite norms and budget exactly $\Delta(y)$ on every computed triple, both fixtures included (Remark 3.2). It is a transcendental-to-algebraic period comparison: $\Delta(y)$ equals exact integer data ($m_f$, $N$), one $L$-value and two AGM periods. It does **not** by itself bound $\Delta(y)$. §5 proves that the independent bound it still needs is Axiom D, that every other carrier needs the same axiom, and locates the axiom in B07's `DenominatorBound` slot.
3. *Tests.* §3.4 and §7: exact modular degrees for 29 triples (23 newforms, levels up to 10961, genus up to 1157), among them nine $y_N$ points up to Astra's reference $N=64$ and four members of the balanced family.

**6.2 T07–T09 for the Frey–Hecke comparison.** [derived]
- **T07: unchanged.** The source is the same B02/B04 line $J_y$, selected before any slope is taken, and the comparison takes no slope optimization at all. Astra's pass on the specified family is inherited. The one-point cutoff for Roth and Subspace is not addressed.
- **T08: pass for what is used.** The Kodaira–Spencer arrow is the fibre at $y$ of an isomorphism of line bundles on the $\lambda$-line, so saturation commutes with specialization. The only correction is the explicit $2^{-8}$ of the minimal model at $2$ (block C). No higher jets are used. The split-order diagnostic of T08 reappears on the Hecke side with $2N$ replaced by $m_f$: the Hecke order and its normalization differ by index $r_f=m_f$ along the Frey branch, and the comparison charges exactly that index in its real norm (Proposition 4.1(2)).
- **T09: pass on integral coherence, open on size.** There is one global integral map. Its finite norms are $|c_\psi|_p^2\le1$, no local choice is made, and no Gram inverse is taken; the only inverse in sight is $e_f$, whose denominator is charged in full. The RA23 clause is vacuous here, because the source has rank one and the triple class lives in the rank $\ge2$ tower that the comparison does not use. The arithmetic determinant survives, since $u_y$ is injective on $J_y$. The remaining clause of the status table, "a small global norm", is the statement $\log\|u_y\|_\infty\le-\widehat\deg L_y+\varepsilon h+C_\varepsilon$, which is equivalent to Axiom D by Theorem 5.1.

**6.3 Answer to Astra's relay question.** [derived] Astra asked for a relative comparison that keeps the unselected bottom periods or gives a globally costed correction, and that identifies one real Deligne exterior with the common terminal observable.
- *Globally costed correction:* yes. The cost is $\log m_f$, one integer attached to the newform, with no term at any individual cusp.
- *Unselected bottom periods:* kept. At every $p\mid N$ the contact order $c_p=\operatorname{ord}_p\Delta_{\min}$ is an invariant of $f$ (§3.5), at selected and unselected cusps alike.
- *One real exterior:* yes. It is $\wedge^2$ of the period lattice of $f$ on $H$, equal to $N\,L(\mathrm{Sym}^2f,2)/(2\pi m_f)$. The terminal observable is the adjoint $L$-value, and $m_f$ is the rational factor between it and the period.

**6.4 Baton for Wave 2.**
1. [derived] Stop optimizing detectors, pole orders, pushouts and twists on $(\mathbb P^1,\{0,1,\infty\})$. By Theorem 2.1 they change waste only, and waste is already zero for $\phi_{\rm res}$ and for $u_y$.
2. [derived] Judge a proposal by one question: does it bound the denominator of $e_f$ on $H_1(X_0(N),\mathbb Z)$, in any of the forms D1–D5, by $N^{2+\varepsilon}$ along a fixture family? Exact targets:

   | fixture | $N$ | $m_f$ | $N^2$ |
   |---|---:|---:|---:|
   | $y_{64}$ | 2730 | 8192 | 7,452,900 |
   | $y_{32}$ | 2046 | 1536 | 4,186,116 |
   | $y_{20}$ | 1995 | 704 | 3,980,025 |
   | $y_{24}$ | 690 | 384 | 476,100 |
   | $y_{28}$ | 609 | 384 | 370,881 |
   | $y_{16}$ | 510 | 128 | 260,100 |
   | $y_{12}$ | 429 | 64 | 184,041 |
   | balanced $p^n=9$ | 330 | 32 | 108,900 |
   | balanced $p^n=32$ | 5790 | 2176 | 33,524,100 |
   | balanced $p^n=25$ | 8305 | 1280 | 68,973,025 |
   | balanced $p^n=16$ | 10961 | 1280 | 120,143,521 |

   [computed] In every case $m_f$ is far below $N^2$. This is what $\Delta(y)\le O(1)$ on these points looks like on the Hecke side, by the identity of Theorem 3.1. It is not evidence beyond the known truth of $abc$ on small triples.
3. [derived] Apply the transfer test of Proposition 2.4 to any proposed proof of Axiom D. The proof must use an input that fails for Frobenius twists. On this carrier the only such input so far is the boundedness of $\kappa_y$, that is of rational isogeny classes.
4. [inferred] Three places where the axiom is not yet known to be closed, none of them rejected on formalization grounds:
   - *Adjoint Selmer.* [recalled] At a prime $\ell$ where $\bar\rho_{f,\ell}$ is irreducible, the $\ell$-part of the congruence module is the order of an adjoint Selmer group (Wiles; Diamond–Flach–Guo). Axiom D is then a global bound on $\#H^1_f(\mathbb Q,\operatorname{ad}^0\rho_f\otimes\mathbb Q/\mathbb Z)$ of size $N^{2+\varepsilon}$, together with a bound at the reducible primes. Syntomic and prismatic comparison is already used once in this carrier, in (M2), to make every finite norm equal to one. It is a local integral statement and does not bound a global Selmer group.
   - *The Eisenstein prime $2$.* [computed] On $y_N$ the growth of $m_f$ is $2$-adic (§5). A $2$-adic study of the Frey family, where $E[2]$ is rational, is the cheapest next experiment.
   - *Shimura carriers.* [read] Pasten's theorems bound $\prod_pv_p(abc)$ by intertwining $X_0(N)$ with $X_0^D(M)$. A bound $\delta_{D,M}\le C_\varepsilon N^{2+\varepsilon}$ for one admissible $D$ per triple would give Theorem 5.1(3), because $\sum_{p\mid D}\log c_p=O(h/\log h)$.
5. [conjecture] Axiom D on the two fixture families. It is equivalent to $abc$ there, and no approach in this report proves it.

## 7. Reproducibility

[computed] Run from the repository root. SymPy is not in the system Python on this machine, hence `uv run --with sympy`.

| command | what it adds | Frey triples | time here |
|---|---|---:|---:|
| `uv run --with sympy python3 -B attacks/checks/front2_fable_check.py` | blocks A–E, levels up to 690 | 23 | 8 s (39 s under load) |
| `… --deep` | levels 1995, 2046, 2730 ($y_{20},y_{32},y_{64}$) | 26 | 45 s |
| `… --deep --balanced` | levels 8305, 5790, 10961 (balanced family) | 29 | about 8 min |
| `… --blocks AB` | any subset of blocks | | |

Final run of the script as delivered (SHA-256 `77ed8e0e…ddee`), `--deep --balanced`: `ALL CHECKS PASSED (blocks ABCDE, deep, balanced) in 505.7s`, exit status 0. The default run of the same file passed in 7.6 s. Counts:

| block | check | cases |
|---|---|---:|
| A | Astra Theorem 1 ($\Theta_N=2$) | 400 |
| A | Astra Theorem 3 polynomial; flat functionals have rank 11 of 15 | 2 |
| A | Theorem 4 equality model against the corrected scalar | 69 |
| A | Carbon 2A: retractions differ by the normal functional; rigidity off the line | 28 |
| A | wild bound $\log R^{\rm wild}\le\sqrt{6\log4\cdot h}$, all primitive triples with $c\le400$ (worst ratio 0.342) | 48,676 |
| A | $Q_{\wedge^2}=F_1$ and the curvature formula | 1 |
| B | budget identity on random metrized lines | 2,000 |
| B | general-degree budget formula on cusp monomials | 597,000 |
| B | $\phi_{\rm res}$ has budget exactly $\Delta$; $u_{\rm can}$ agrees with Carbon's formula | 1,194 each |
| B | Astra Theorem 2 cost at degree zero | 4,774 |
| C | Frey model, semistability, conductor and fibre types, all admissible triples with $c\le300$ | 3,374 |
| C | Picard–Fuchs and Wronskian; AGM bounds; $0\le\theta\le2\log(1+h/\pi)$ (worst ratio 0.592) | 5,530 |
| C | divisor bound $d(n)\le(2k)^{2^k}n^{1/k}$, $n\le20000$, $k\le4$ | 4 |
| D | regression: modular degree of 11a, 14a, 15a, 17a, 19a, 21a ($=1$) and 37a, 37b ($=2$) | 8 |
| D | Frey newform: eigenspace of rank exactly 2, exact modular degree | 29 |
| E | bridge identity, residual below 0.04 (observed at most 0.0099) | 29 |
| E | anchor: $(7,9,16)$ is 21a1, ratio $1.001$ with no fitted parameter | 1 |
| E | saturated comparison has real norm $\ge1$ | 29 |
| E | level-lowering prime divides $m_f$ | 5 |
| E | rank 2 of $2g$; $e_f$ has denominator exactly $m_f$ | 29 |
| E | $m_f^2\mid\operatorname{disc}\mathbb T_N$ at $N=30,42,78$ | 3 |
| E | triples sharing a newform share $m_f$ | 5 |

**How the modular degree is computed.** [derived] Pure Python integers, no external library beyond SymPy's factoring.
- Manin symbols on $\mathbb P^1(\mathbb Z/N)$ with the relations $x+xS=0$ and $x+xT+xT^2=0$, eliminated over $\mathbb Z$ with unit pivots, so the quotient is the integral lattice and not only its rational span.
- Cusp classes by Cremona's criterion and a spanning tree on the cusps give a $\mathbb Z$-basis of $H=H_1(X_0(N),\mathbb Z)$ of rank $2g$; the genus is checked against the classical formula.
- Hecke operators by coset representatives and continued fractions; Atkin–Lehner involutions; the projector $\prod_q(1+w_qW_q)$ cuts down to the sign pattern of the Frey curve, and $T_p-a_p$ for a few good primes cut down to the newform. The eigenspace is certified to have rank exactly 2 by a rank computation modulo $2^{127}-1$ together with exact null vectors.
- The same computation on the transposed operators gives a saturated basis $q_1,q_2$ of the $f$-eigenspace of $\operatorname{Hom}(H,\mathbb Z)$, that is the surjection $H\to e_fH\simeq\mathbb Z^2$. With $b_1,b_2$ a saturated basis of $H_f=H[I_f]$, the $2\times2$ integer matrix $(q_i(b_j))$ is the map $H_f\to e_fH$, which is $\phi_*\phi^*=m_f$. The script asserts that its determinant is a perfect square $m_f^2$ and that its content is $m_f$, so the cokernel is $(\mathbb Z/m_f)^2$. This is Proposition 4.1(2), and Proposition 4.1(1) follows because $e_f$ is the orthogonal projector of a unimodular lattice, so $e_fH$ is the dual lattice of $H_f$.
- The identification of this integer with the degree of the parametrization is the standard one for optimal quotients. It is tested independently three ways: the eight regression curves, the floating-point identity with Shimura's formula on all 29 triples, and invariance within the five shared newforms.

**What the script does not check.** The published inputs (M1)–(M5) and the theorems of Ribet, Ribet–Takahashi, Agashe–Ribet–Stein, Česnavičius, Pasten and Papikian are used as stated in the literature. $L(\mathrm{Sym}^2f,2)$ is a truncated Euler product over $p<3000$, so the bridge identity is confirmed to about $10^{-2}$, not exactly. $\kappa_y$ is identified as the nearest rational of small height to a floating-point ratio. Theorems 2.1 and 5.1 are proved in the text; the script tests instances.

**Sources read in this run.** [Pasten, *Shimura curves and the abc conjecture*](https://arxiv.org/abs/1705.09251) (introduction and theorem statements, through [ar5iv](https://ar5iv.arxiv.org/html/1705.09251)) · [Česnavičius, *The Manin constant in the semistable case*](https://arxiv.org/abs/1703.02951) (abstract) · [Agashe–Ribet–Stein, *The modular degree, congruence primes and multiplicity one*](https://wstein.org/papers/ars-congruence/current.pdf) · [Murty–Pasten, *Modular forms and effective Diophantine approximation*](https://www.mat.uc.cl/~hector.pasten/preprints/modabcJNT.pdf) · [Ribet–Takahashi](https://www.pnas.org/doi/10.1073/pnas.94.21.11110) · [Watkins, *Computing the modular degree of an elliptic curve*](https://magma.maths.usyd.edu.au/~watkins/papers/moddeg.pdf) · [Watkins, *Explicit lower bounds on the modular degree of an elliptic curve*](https://arxiv.org/abs/math/0408126) (abstract) · [Papikian, *Analogue of the degree conjecture over function fields*](https://www.ams.org/journals/tran/2007-359-07/S0002-9947-07-04147-5/) · [Goldfeld, survey on the abc conjecture](https://www.math.columbia.edu/~goldfeld/ABC-Conjecture.pdf). Several of these were consulted through search-result summaries only; the statements taken from them are the ones quoted in §3–§5.
