# Wave 21 — Common object, warm round 2: the Klein–Kummer index law as a theorem, the kill test P4 at $\ell=7$, and the three hunches

**Seat.** Fable 5.2 Bedrock, permanent conceptual seat, warm round 2 of 3. Continues [Phase A](fable52_w21_common_object_phaseA_candidates.md) (candidate C1 and the hunches HU-a to HU-d). Pure mathematics only; the obstruction matrix of the independent mathematician was not available to this seat and was not looked for.
**Pin.** Working-tree head when this report was frozen: `c6bd116` (nothing below depends on tracked content other than `statements_only/statements_only/`).
**Verifier.** [fable52_w21_common_object_warm_r2_check.py](../checks/fable52_w21_common_object_warm_r2_check.py), standard library only, exact arithmetic, `67/67` checks, `8/8` mutations detected, about 10 s.
**Status in one line.** P4 **passes**: C1 is not an icosahedral accident. The Klein–Kummer law is now a theorem for $\ell=5$ and $\ell=7$ in a stronger, exact form (an identity in $\mathbb Z/\ell$, not only of Legendre symbols), proved from standard results and unaudited. HU-a is equivalent to Artin holomorphy for $\chi_3$ and $\chi_{3'}$ and has a proved barrier; HU-b is true in one direction and refuted in the other; HU-d reduces to the elliptic case by Morita equivalence. No wall is closed.

## 0. Result table

| Objective | Outcome | Status |
|---|---|---|
| 1. General law on $X_1(5)$ | Theorem KK: $b_\zeta(t,\mathfrak P)=\operatorname{ind}_\zeta\kappa_\zeta(t)$ in $\mathbb Z/5$ with $\kappa_\zeta(t)=(t-c(\zeta))(t-c(\zeta^2))^{4}$, constant exactly $1$ | `PROVED` from standard results, unaudited; `0` mismatches on `2946` replication pairs and `5891` out-of-sample pairs (24 new $t$) |
| 2. P4, $\ell=7$ on $X_1(7)$ | **PASS.** Exactly one of the 196 registered hypotheses fits $d=2$ on 165 primes; it holds unchanged at $d=3$ on 164 primes; exact index law on `1975` pairs | registered criterion met; C1 is kept |
| New in this round | Depth class $\lambda$ on the cusps of width $\ell$ and the joint law $\ell^2\mid\#E(\mathbb F_p)\iff\operatorname{ind}\kappa=0$ or $\operatorname{ind}\lambda=0$ | `PROVED` to the same standard; `0` mismatches on `1779` pairs |
| 3. HU-a | Equivalent to $n(\chi_3)\ge0$ and $n(\chi_{3'})\ge0$; it is the trace positivity of two idempotents of the Hecke algebra of $(B,\mathrm{sgn})$, where $\tau^2=e/\ell^*$. $A$ violates it, $B$ meets it with equality | `PROVED` reformulation and barrier; no progress on Wall 2 itself |
| 4a. HU-b | Scale bounds the Kummer class (class = signed depth vector mod 5); the class does not bound Scale (fibres are infinite orbits of a rational torus) | forward direction `PROVED`, converse `REFUTED` |
| 4b. HU-d | Morita reduction: the orientation of a quaternionic surface is that of a two-dimensional module $V$; depths double; no local (inertial) orientation exists | reduction `PROVED` modulo one quoted fact; toy on $E\times E$ over $\mathbb F_{31}$ computed |

## 1. Theorem KK: the Klein–Kummer index law for $\ell=5$ and $\ell=7$

### 1.1 Setting and statement

Let $\ell\in\{5,7\}$, $K=\mathbb Q(\zeta_\ell)$, $R=\mathbb Z[\zeta_\ell,1/\ell]$. The universal curve with a point of order $\ell$ is the Tate normal form
$$E:\ y^2+(1-c)xy-by=x^3-bx^2,\qquad P=(0,0),$$
with $b=c=t$ for $\ell=5$ and $b=d^3-d^2$, $c=d^2-d$ for $\ell=7$ (the parameter is written $t$ in both cases below). Its discriminant is $t^5(t^2-11t-1)$, respectively $d^7(d-1)^7(d^3-8d^2+5d+1)$. For a primitive $\ell$-th root of unity $u$ put
$$c_5(u)=-\frac{u\,(1-u^3)^3(1-u)^5}{(1-u^2)^8},\qquad c_7(u)=\frac{(1-u)(1-u^3)^3}{(1-u^2)^3(1-u^4)}.$$
These are units of $R$, $c(u^{-1})=c(u)$, and they are the roots of $t^2-11t-1$, respectively of $d^3-8d^2+5d+1$; for $\ell=5$, $c_5(\zeta)=\tfrac{11-5g}{2}$ with $g=\zeta-\zeta^2-\zeta^3+\zeta^4$ the Gauss sum. Define
$$\kappa_\zeta(t)=\prod_{j=1}^{(\ell-1)/2}\bigl(t-c(\zeta^j)\bigr)^{e_j},\qquad e_j\equiv j^{-2}\pmod\ell ,$$
that is $(e_1,e_2)=(1,4)$ for $\ell=5$ and $(e_1,e_2,e_3)=(1,2,4)$ for $\ell=7$.

Let $t_0\in\mathbb Q$, $p\equiv1\pmod\ell$ a prime at which $t_0$ is integral and $\Delta(t_0)$ is a unit, and $z\in\mathbb F_p$ a primitive $\ell$-th root of unity (equivalently a prime $\mathfrak P$ of $K$ above $p$ with $\zeta\mapsto z$). Write $N=\#E_{t_0}(\mathbb F_p)$ and $\ell^v\,\Vert\,N$. The **Frobenius index** $b_z\in\mathbb Z/\ell$ is defined by $\pi(Q)=Q+b_zP$ for any $Q\in E[\ell]$ with $e_\ell(P,Q)=z$.

**Theorem KK.** (i) $b_z(t_0,p)=\operatorname{ind}_z\kappa_z(t_0)$, where $\operatorname{ind}_z(x)$ is the exponent $k$ with $x^{(p-1)/\ell}=z^k$. In particular $E_{t_0}[\ell]\subset E_{t_0}(\mathbb F_p)$ if and only if $\kappa_z(t_0)$ is an $\ell$-th power in $\mathbb F_p$.
(ii) $K(E_{t_0}[\ell])=K\bigl(\kappa_\zeta(t_0)^{1/\ell}\bigr)$ for every non-cuspidal $t_0\in K$.
(iii) If the $\ell$-part of $E_{t_0}(\mathbb F_p)$ is cyclic and $G$ is a point with $\ell^{v-1}G=P$, then $b_z=-(N/\ell^v)\cdot\bigl(\log_z\tau_\ell(P,G)\bigr)^{-1}$ with $\tau_\ell$ the reduced Tate pairing; otherwise $b_z=0$.

The normalisation of signs is that of the verifier (Weil pairing as in step 5, $\tau(S,T)=(f_S(T+X)/f_S(X))^{(p-1)/\ell}$); with the opposite convention for the Weil pairing $\kappa$ is replaced by $\kappa^{-1}$ throughout.

**Corollary (the Phase A law).** For $\ell=5$, $\kappa_\zeta(t)\equiv(t+\phi^{-5})/(t-\phi^{5})$ modulo fifth powers with $\sqrt5:=g(\zeta)$, the inverse of the Phase A $\kappa$. Since $(\tfrac{-1}{5})=1$, the orientation sign of Phase A is $(\tfrac{b}{5})=(\tfrac{\operatorname{ind}\kappa(t)}{5})$ at every good $p\equiv1\pmod5$ and every good $t\in\mathbb Q$. The sketch of Phase A section 6 item 1 is replaced by the proof below.

### 1.2 Proof

**Step 1 (the torsor).** Let $U=\operatorname{Spec}R[t,\Delta^{-1}]$. Over $U$ the curve $E$ is smooth and proper and $E[\ell]$ is finite étale. The Weil pairing with $P$ gives an exact sequence $0\to\mathbb Z/\ell\cdot P\to E[\ell]\to\mu_\ell\to0$, and $T_\zeta=\{Q\in E[\ell]: e_\ell(P,Q)=\zeta\}$ is a torsor under $\mathbb Z/\ell\cdot P$, hence under $\mu_\ell$ through $kP\mapsto\zeta^k$. The Kummer sequence on $U$ reads $0\to\mathcal O(U)^\times/\ell\to H^1(U,\mu_\ell)\to\operatorname{Pic}(U)[\ell]$, and $\operatorname{Pic}(U)=0$ because $R$ is a principal ideal domain (class number 1 for $\ell=5,7$) and $U$ is open in the affine line over $R$. So $T_\zeta$ is the torsor $y^\ell=\kappa_\zeta$ for a unique class $\kappa_\zeta\in\mathcal O(U)^\times/\ell$, and
$$\mathcal O(U)^\times=R^\times\times\langle t\rangle\times\prod_j\langle t-c(\zeta^j)\rangle\quad(\ell=5),\qquad R^\times\times\langle d\rangle\times\langle d-1\rangle\times\prod_j\langle d-c(\zeta^j)\rangle\quad(\ell=7).$$
On the fibre at an $\mathbb F_\mathfrak P$-point $t_0$, Frobenius sends $y$ to $\kappa_\zeta(t_0)^{(p-1)/\ell}y$ and $Q$ to $Q+bP$; this is (i) once $\kappa_\zeta$ is identified, and (ii) is the same statement on the generic fibre of a $K$-point.

**Step 2 (eigenspace).** $E$ and $P$ are defined over $\mathbb Q(t)$. If $e_\ell(P,Q)=\zeta$ then $e_\ell(P,aQ)=\zeta^a$ and $\sigma(aQ)-aQ=a\,b_\zeta(\sigma)P$, so $b_{\zeta^a}=a\,b_\zeta$, and the Kummer character $\sigma\mapsto(\zeta^a)^{b_{\zeta^a}(\sigma)}=\zeta^{a^2b_\zeta(\sigma)}$ shows $\kappa_{\zeta^a}=\kappa_\zeta^{a^2}$. On the other hand $\kappa_{\zeta^a}=g_a(\kappa_\zeta)$ for $g_a\in\operatorname{Gal}(K/\mathbb Q)$, $g_a\zeta=\zeta^a$, acting on coefficients. Hence
$$g_a(\kappa_\zeta)=\kappa_\zeta^{a^2}\quad\text{in }\mathcal O(U)^\times/\ell ,$$
the $\omega^2$-eigenspace. Since $g_a$ fixes $t$ (and $d-1$) and sends $t-c(\zeta^j)$ to $t-c(\zeta^{aj})$, the exponents satisfy $a^2e_{aj}=e_j$, so $e_j=e_1j^{-2}$; the exponents of $t$ and of $d-1$ are fixed by an element acting by $a^2\ne1$ and vanish modulo $\ell$ (take $a=2$). Therefore $\kappa_\zeta=c\cdot\prod_j(t-c(\zeta^j))^{e_1j^{-2}}$ with $c\in R^\times$.

**Step 3 (the cusps).** At each point of the $t$-line where $\Delta$ vanishes or at $t=\infty$ the invariant $j=c_4^3/\Delta$ has a pole (orders $5,5,1,1$ at $t=0,\infty,c(\zeta),c(\zeta^2)$ for $\ell=5$; $7,7,7,1,1,1$ at $d=0,1,\infty$ and the three $c(\zeta^j)$ for $\ell=7$; totals $12$ and $24$). Over the completed local field $K((s))$ at such a point $E$ is a Tate curve $\mathbb G_m/q^{\mathbb Z}$: a quadratic twist is excluded because $P$ is a rational point of odd order and $K((s))$ contains $\zeta$, so the action on $E[\ell]$ is unipotent. Either $P\in\mu_\ell$ (type b) or not (type a).
*Type b.* Then $(E,P)$ is the Tate curve over $K[[q]]$ with $P=\zeta^j$. On any Weierstrass model the quantities $x(2P)-x(P)$, $x(3P)-x(P)$ scale by $u^2$ and $y(-P)-y(P)$ by $u^3$, and on the Tate normal form they are $b$, $c$, $b$. So $t=(x(2P)-x(P))^3/(y(-P)-y(P))^2$ for $\ell=5$ and $d=(x(2P)-x(P))/(x(3P)-x(P))$ for $\ell=7$. Evaluating on the special fibre $y^2+xy=x^3$, parametrised by $u\mapsto(u/(1-u)^2,\,u^2/(1-u)^3)$ (a group homomorphism from $\mathbb G_m$), gives $t(q=0)=c(\zeta^j)$ with the closed forms of 1.1. So the cusps of type b are exactly the $c(\zeta^j)$, and $0,\infty$ (and $1$) are of type a.
*Type a.* Then $P=\zeta^iq^{k/\ell}$ with $k\not\equiv0$ is fixed by the Galois group of $K((s))$, which acts on $E[\ell]=\langle\zeta,q^{1/\ell}\rangle$ by $q^{1/\ell}\mapsto\zeta^{m(\sigma)}q^{1/\ell}$; hence $m=0$, $E[\ell]$ is rational over $K((s))$ and $\kappa_\zeta$ is an $\ell$-th power in $K((s))$.

**Step 4 (the constant is 1).** At $t=\infty$ (type a) write $\kappa_\zeta=c\,t^{\sum e_j}\prod(1-c(\zeta^j)/t)^{e_j}$ with the representatives $(1,4)$, $(1,2,4)$ scaled by $e_1$, so that $\sum e_j\equiv0\pmod\ell$ (the sum of $j^{-2}$ over a half system vanishes modulo $\ell$). The last product is an $\ell$-th power in $K[[1/t]]$. So $c\in K((1/t))^{\times\ell}\cap K=K^{\times\ell}$, and $c\in R^{\times\ell}$. Two exact consistency checks, not needed for the proof, hold: $\kappa_\zeta(0)$ must be an $\ell$-th power in $K$, and indeed $-c_5(\zeta)c_5(\zeta^2)^4=(\phi^3)^5$ and $c_7(\zeta)c_7(\zeta^2)^2c_7(\zeta^3)^4=-\bigl((1-\zeta^2)/(1-\zeta)\bigr)^7$ (also $1-c_7(u)=1/c_7(u^3)$, which gives the same at $d=1$); with the other ordering $c_7(\zeta)c_7(\zeta^2)^4c_7(\zeta^3)^2$ is not a 7th power (residue symbol at $p=29$).

**Step 5 (Frobenius and the Tate pairing).** Let $T=T_\ell E$ over $\mathbb F_p$, with $\pi$ of determinant $p\equiv1$. If the $\ell$-part of $E(\mathbb F_p)$ is cyclic of order $\ell^v$, choose a basis $e_1,e_2$ of $T$ with $G=e_1/\ell^v$, $P=e_1/\ell$, $Q=e_2/\ell$, $e_\ell(P,Q)=z$. Then $(\pi-1)e_1=\ell^v(h_1e_1+h_2e_2)$, $\pi e_2=\beta e_1+\delta e_2$ with $\delta\equiv1\pmod\ell$, so $b_z=\beta$ and $N=\det(\pi-1)\equiv-\ell^vh_2\beta\pmod{\ell^{v+1}}$. With $e_\ell(S,T')=g_S(X+T')/g_S(X)$, $g_S^\ell=f_S\circ[\ell]$, one has for $\ell R'=G$: $\tau(P,G)=f_P(G)^{(p-1)/\ell}=g_P(R')^{p-1}=g_P(\pi R')/g_P(R')=e_\ell(P,(\pi-1)R')=z^{h_2}$. Hence $b_z=-(N/\ell^v)/\log_z\tau(P,G)$, up to one universal sign $\varepsilon_T$ for the convention of the Weil pairing. If $E[\ell]$ is rational then $\pi\equiv1$ and $b_z=0$. This is (iii).

**Step 6 (the scalar $e_1$).** Steps 1 to 5 give $b_z^{\mathrm{computed}}=\varepsilon_Te_1\cdot\operatorname{ind}_z\prod_j(t_0-c(z^j))^{j^{-2}}$ with a constant $\varepsilon_Te_1\in(\mathbb Z/\ell)^\times$ that does not depend on $t_0$ or $p$. One exact instance with nonzero index fixes it: $\ell=5$, $t=1$, $p=31$, $z=2$: $N=25$, $b=3=\operatorname{ind}$; $\ell=7$, $d=2$, $p=29$, $z=16$: $N=28$, $b=1=\operatorname{ind}$. So $\varepsilon_Te_1=1$ in both cases. $\square$

### 1.3 What is used without proof

Standard results quoted by name: the Tate curve over $\mathbb Z[[q]]$ and its Weierstrass coordinates; that a curve over a complete discretely valued field with non-integral $j$ is a twist of a Tate curve by a character of order at most 2; the Kummer sequence on a regular affine scheme; the Frey–Rück description of the reduced Tate pairing. Class number 1 of $\mathbb Q(\zeta_5)$ and $\mathbb Q(\zeta_7)$ is used in step 1. Nothing here was formalised and nothing was audited.

### 1.4 Computed values

| Test | Scope | Result |
|---|---|---|
| Replication, $\ell=5$ | the 12 Phase A values of $t$, $p<8000$ | `2946` pairs, `2194` nonzero indices, `0` mismatches (exact in $\mathbb Z/5$) |
| Out of sample, $\ell=5$ | 24 further $t$: $5,6,8,9,10,12,13,-4,-6,-7,-11,\tfrac13,\tfrac23,\tfrac43,\tfrac52,\tfrac72,-\tfrac12,-\tfrac32,\tfrac14,\tfrac34,\tfrac54,-\tfrac75,\tfrac{13}7,-\tfrac94$ | `5891` pairs, `4748` nonzero, `1143` zero, `0` mismatches |
| Index values at $t=5$ | $p<8000$ | all five values occur: `52, 51, 59, 41, 42` |
| Exact identities | $\mathbb Z[\zeta_5]$, $\mathbb Z[\zeta_7]$, $\mathbb Q(t)$ | 13 checks: cusp values, roots of the cusp polynomials, pole orders, the two $\ell$-th power identities, the ordering certificate |
| Mutations | swapped exponents, inserted unit, unpinned generator, dropped cofactor, swapped cusps | all detected |

Without the normalisation $\ell^{v-1}G=P$ the index is defined only up to squares; that is the Legendre form of Phase A.

## 2. The kill test P4 at $\ell=7$

### 2.1 What was registered and what was run

Phase A registered: on $X_1(7)$ there are a constant $c$ among the units of $\mathbb Q(\zeta_7)^+$ modulo 7th powers, one of two orderings of the roots $\alpha_i$ of $d^3-8d^2+5d+1$ and a universal sign such that the $\ell=7$ analogue of the Tate-pairing sign equals $(\tfrac{\operatorname{ind}\,c\,(d-\alpha_1)(d-\alpha_2)^2(d-\alpha_3)^4}{7})$ at every good $p\equiv1\pmod7$ and every $d$; kill: no candidate among $2\cdot49\cdot2=196$ fits 100 primes at $d=2$ and then holds at $d=3$ unchanged.

Run exactly so. Units: $(z+z^{-1})^a(z^2+z^{-2})^b$, $0\le a,b\le6$. Sign: $L_p=(\tfrac{N/7^v}{7})(\tfrac{\log_z\tau(7^{v-1}G,G)}{7})$ with an unnormalised generator $G$, and $L_p=0$ if $E[7]$ is rational. Curve $d=2$: $\Delta=-2^7\cdot13$, conductor 26.

| | $d=2$ | $d=3$ |
|---|---|---|
| good primes $p\equiv1\pmod7$, $p<8000$ | 165 (143 nonzero signs) | 164 (140 nonzero signs) |
| hypotheses with 0 mismatches | exactly 1 of 196 | the same one, and it is again the only fit at $d=3$ alone |
| the survivor | $c=1$, exponents $(1,2,4)$ on $c_7(z),c_7(z^2),c_7(z^3)$, sign $-1=(\tfrac{-1}{7})$ | unchanged |
| best rejected hypothesis | 88 mismatches | — |

In the labelling by $\sigma_3:\zeta\mapsto\zeta^3$ the cusps are permuted $c_7(\zeta)\to c_7(\zeta^3)\to c_7(\zeta^2)$, so the survivor is $(d-\alpha_1)(d-\alpha_2)^4(d-\alpha_3)^2$ along the $\sigma_3$-orbit, the second of the two registered orderings, and it is the one in the $\omega^2$-eigenspace ($\sigma_3\kappa=\kappa^{2}$). With $\zeta=e^{2\pi i/7}$ the three cusps are $0.8629\ldots$, $-0.1588\ldots$, $7.2959\ldots$.

### 2.2 Verdict

**P4: PASS.** The registered kill criterion is not triggered; C1 is kept as an object. The survivor is the one Theorem KK predicts with no free parameter (constant $1$, exponents $j^{-2}$, sign $(\tfrac{-1}{7})$ from $b=-(N/7^v)/\log\tau$), and the exact law holds beyond the registered Legendre form: $b_z(d,p)=\operatorname{ind}_z\kappa_z(d)$ in $\mathbb Z/7$ on `1975` pairs ($d\in\{2,3,-1,\tfrac12,4,5,-2,-3,\tfrac32,\tfrac23,-\tfrac12,\tfrac53\}$, `1711` nonzero, `264` zero, `0` mismatches; all seven values occur at $d=2$: `22, 24, 22, 25, 36, 18, 18`). The scan was run after the theory had produced its prediction; the scan itself did not use it and tests all 196 candidates on equal terms.

One caveat on meaning: for $\ell\equiv3\pmod4$ the sign of the orientation symbol depends on the convention of the Weil pairing, because $(\tfrac{-1}{\ell})=-1$. The object $(F,\iota,V)$ is unaffected; the universal sign in P4 is this convention.

## 3. New in this round: the depth class and the joint law

The same curve carries a second Kummer class, supported on the *other* cusps.

**Definition.** Over $U_0=\operatorname{Spec}\mathbb Z[1/\ell][t,\Delta^{-1}]$ let $\lambda\in H^1(U_0,\mu_\ell)=\mathcal O(U_0)^\times/\ell$ be the image of $P$ under the Kummer map $E(U_0)/\ell\to H^1(U_0,E[\ell])$ followed by the Weil pairing $e_\ell(P,\cdot):E[\ell]\to\mu_\ell$.

**Theorem D (depth law).** $\lambda_5=t^{-1}$ and $\lambda_7=d^3(d-1)^6$ modulo $\ell$-th powers, and at every good $p\equiv1\pmod\ell$
$$\tau_\ell(P,P)=\lambda(t_0)^{(p-1)/\ell}.$$
If the $\ell$-part of $E_{t_0}(\mathbb F_p)$ is cyclic then $\ell^2\mid\#E_{t_0}(\mathbb F_p)$ if and only if $\lambda(t_0)$ is an $\ell$-th power modulo $p$.

**Corollary (joint law).** For good $p\equiv1\pmod\ell$: $\ \ell^2\mid\#E_{t_0}(\mathbb F_p)\iff\operatorname{ind}\kappa(t_0)=0$ or $\operatorname{ind}\lambda(t_0)=0$. Equivalently the marking depth is exactly $1$ if and only if neither class is an $\ell$-th power residue.

*Proof.* On a fibre, the cocycle of $P$ at Frobenius is $(\pi-1)P'$ with $\ell P'=P$, and $e_\ell(P,(\pi-1)P')=\tau(P,P)$ as in step 5 of 1.2. Everything is defined over $\mathbb Q(t)$, so $\lambda=\pm\ell^a t^{m}f^{n}$ ($\ell=5$, $f=t^2-11t-1$) or $\pm\ell^a d^{m_0}(d-1)^{m_1}f^{n}$ ($\ell=7$, $f$ the cubic). At a cusp of type b, $P=\zeta^j$ has its $\ell$-th roots in $\mu_{\ell^2}$, their Galois translates differ by elements of $\mu_\ell$, and $e_\ell(P,\mu_\ell)=1$; so $\lambda$ is an $\ell$-th power in $K((s))$ there: $n\equiv0$ and $\lambda(c(\zeta^j))\in K^{\times\ell}$. For $\ell=5$: $c_5(\zeta^j)=\mp\phi^{\mp5}$ is a fifth power, so $5^a\in K^{\times5}$; as $5$ is a unit times $(1-\zeta)^4$, $a\equiv0$. For $\ell=7$: the diamond $(E,P)\mapsto(E,3P)$ is $d\mapsto1/(1-d)$ (it sends $c_7(u)$ to $c_7(u^3)=1/(1-c_7(u))$ at three points) and multiplies the class by $9\equiv2$; comparing exponents gives $m_1=2m_0$. Then $\lambda(c_7(u))=\pm7^a\bigl(c_7(u)/c_7(u^3)^2\bigr)^{m_0}$ and $c_7(u)/c_7(u^3)^2=-\bigl((1-u)/(1-u^2)\bigr)^7$ exactly, so $7^a\in K^{\times7}$ and $a\equiv0$. The remaining scalar is fixed by one instance: $\ell=5$, $t=2$, $p=11$, $z=4$: $\log_z\tau(P,P)=4=\operatorname{ind}_z(1/t)$; $\ell=7$, $d=3$, $p=43$, $z=21$: $\log_z\tau(P,P)=3=\operatorname{ind}_z(d^3(d-1)^6)$. In the cyclic case $\tau(P,\cdot)$ is non-degenerate on $E(\mathbb F_p)/\ell$, so $\tau(P,P)=1$ if and only if $P\in\ell E(\mathbb F_p)$, that is $v\ge2$. $\square$

**Computed.** $\ell=5$: 8 values of $t$, `1069` pairs, `0` mismatches for the pairing identity and `0` for the joint law (`456` pairs with $25\mid N$). $\ell=7$: 8 values of $d$, `710` pairs, `0` and `0` (`150` pairs with $49\mid N$). Mutation (exponents $(3,5)$ at $\ell=7$): detected.

**The picture on one classical object.** The cusps of $X_1(\ell)$ split into two Galois orbits and each carries one Kummer class:

| | cusps of width $\ell$ ($P\notin\mu_\ell$; rational) | cusps of width 1 ($P\in\mu_\ell$; over $\mathbb Q(\zeta_\ell)^+$) |
|---|---|---|
| class | $\lambda$, in $\mathbb Q(t)^\times/\ell$ (eigenvalue $\omega^0$) | $\kappa_\zeta$, in the $\omega^2$-eigenspace of $K(t)^\times/\ell$ |
| exponents | $k^2$ where $P=q^{k/\ell}$: $(1,-1)$; $3\cdot(1,2,4)$ | $j^{-2}$ where $P=\zeta^j$: $(1,4)$; $(1,2,4)$ |
| what it computes | Tate self-pairing of $P$; marking depth $\ge2$ (Wall 3) | unipotent index of Frobenius; orientation (Wall 2) |
| Scale (Wall 1) | $\Delta=\prod(\text{width-}\ell\text{ cusps})^{\ell}\cdot\prod(\text{width-1 cusps})$ and the unit equation between the cusps (section 5) | |

The joint law is a cross-term between Walls 2 and 3 on the exact level: the depth exceeds 1 exactly on the union of the two index-zero loci.

## 4. HU-a: an exact reformulation, a separating inequality on honest modules, and a barrier

Notation as in Phase A: $G=\mathrm{PSL}_2(\mathbb F_5)=A_5$, $B=D_{10}$ the Borel subgroup, $N=C_5$, $T=B/N=C_2$ with character $\mathrm{sgn}$, $w$ the Weyl element; a packet is $\Theta=(n_1,x,y,z,w)$ in the basis $(1,\chi_3,\chi_{3'},\rho_4,\chi_5)$; $A=(3,-1,1,0,2)$, $B=(3,0,2,1,0)$.

**4.1 HU-a is Artin holomorphy for the pair.** $\Gamma_+-\Gamma_-$ pairs with $\Theta$ to $x-y$ and $\operatorname{Ind}_B\mathrm{sgn}=\chi_3+\chi_{3'}$ to $x+y$. So $\vert n(\Gamma_+)-n(\Gamma_-)\vert\le n(\operatorname{Ind}_B\mathrm{sgn})$ is $\vert x-y\vert\le x+y$, which holds if and only if $x\ge0$ and $y\ge0$. HU-a is therefore not weaker than the holomorphy of the two three-dimensional icosahedral $L$-functions at the point; it is that statement.

**4.2 Where the inequality comes from: the Gauss–Hecke algebra.** Let $e=\vert B\vert^{-1}\sum_{b\in B}\mathrm{sgn}(b)\,b$ and $\tau=e\,w\,e$. The Hecke algebra $e\,\mathbb C[G]\,e$ is spanned by $e$ and $\tau$, and
$$\tau^2=\frac{1}{\ell^*}\,e,\qquad \ell^*=\bigl(\tfrac{-1}{\ell}\bigr)\ell ,$$
verified by full convolution in $\mathrm{SL}_2(\mathbb F_\ell)$ for $\ell=5,7$ and on five group elements for $\ell=11,13$ (the proof is the count $\sum_{c\ne0}(\tfrac{c}{\ell})(\tfrac{-c}{\ell})$ over the big cell). So $\tau$ has the eigenvalues $\pm1/\sqrt{\ell^*}=\pm1/\iota$: the orientation $\iota$ of C1 is the choice of an eigenvalue of the Gauss–Hecke operator. For $\ell=5$: $e$ has rank 1 on $\chi_3$ and on $\chi_{3'}$ and rank 0 on $1,\rho_4,\chi_5$; $\tau$ acts by $+1/\sqrt5$ on the line of $\chi_3$ and by $-1/\sqrt5$ on that of $\chi_{3'}$ (convention $u_1\in5A$, $\chi_3(5A)=\phi$). The idempotents $Z_\pm=\tfrac12(e\pm\sqrt5\,\tau)$ are self-adjoint, and
$$\Theta(Z_+)=x,\qquad\Theta(Z_-)=y\qquad\text{for every virtual character }\Theta .$$
On an honest unitary $G$-module the trace of a self-adjoint idempotent is a dimension, so $\Theta(Z_\pm)\ge0$: this is HU-a, as a trace positivity (equivalently the Cauchy–Schwarz bound $\vert\Theta(\tau)\vert\le\Theta(e)/\sqrt5$, with the exact spectral radius of $\tau$).

**4.3 It separates $A$ from $B$.** $\Theta_A(Z_+)=-1$, $\Theta_A(Z_-)=1$: violated. $\Theta_B(Z_+)=0$, $\Theta_B(Z_-)=2$: satisfied with equality, $\vert\Theta_B(\tau)\vert=\Theta_B(e)/\sqrt5$; $B$ lies on the boundary. A weaker form needs only that $w$ acts as a contraction: $\vert\Theta(g\,e_\psi)\vert\le\Theta(e_\psi)$ for a subgroup $H$, $\psi\in\operatorname{Irr}(H)$, $g\in G$ (trace of a contraction compressed to a space of dimension $\Theta(e_\psi)$). For $(B,\mathrm{sgn},w)$ it reads $\vert x-y\vert\le\sqrt5\,(x+y)$ and still excludes $A$, because the $\mathrm{sgn}$-part of $A$ has dimension $0$ and trace $-2/\sqrt5$. $A$ also violates the compressed-trace inequality for $(S_3,\mathrm{sgn})$ and for $(D_{10},E_+)$.

**4.4 The barrier.** $A$ restricts to an honest character on every maximal subgroup: $(n_1,\,n_\omega=n_{\bar\omega},\,n_3)=(3,2,2)$ on $A_4$, $(5,0,4)$ on $S_3$, $(5,0,1,3)$ on $D_{10}$. Every proper subgroup of $A_5$ lies in one of these, and all of them are monomial. Consequence (`PROVED`, elementary): *no inequality that holds for all class functions whose restrictions to proper subgroups are honest characters can exclude $A$.* In particular no argument built only from two realisations attached to $N$ and $B$ (the fibres of $X_1(\ell)$ and $X_0(\ell)$), their abelian $L$-functions and the Gauss-sum Fourier transform on $N$ can: in Borel coordinates $n(E_+)-n(E_-)=x-y$ and $n(\mathrm{sgn}_B)=x+y$ are independent non-negative integers for honest $B$-modules ($A$ gives $(5,0,1,3)$, $B$ gives $(3,2,1,3)$, both honest). The two realisations are coupled only through $w$, which is not in $B$.
What extra global input would suffice is small in form: an action of the single operator $\tau$ on the $\mathrm{sgn}$-part of the zero space, bi-equivariant for $B$, with trace $\Theta(\tau)$. Multiplicativity is not needed for the weak form. In the function-field case this input exists (the zero space is an honest $G$-module, an eigenspace of Frobenius on $H^1$), and HU-a is a theorem there. In terms of $L$-functions, $L(s,\operatorname{Ind}_B\mathrm{sgn})$ is the abelian $L$-function of the quadratic character of the sextic field $K^{B}$, entire, and the question is whether its zero of order $x+y$ splits as two non-negative orders; a cancelling pole and zero ($A$: $x+y=0$) is invisible to it.

**4.5 Census.** In the box $[-2,3]^5$ there are `1180` packets that are honest on every proper subgroup and not on $A_5$ (smallest: $1+\chi_3+\chi_{3'}-\rho_4$ of degree 3). The 59 compressed-trace inequalities for the maximal subgroups remove all but `82` of them (smallest survivor $(0,-1,3,2,1)$, degree 19, which the exact-spectrum form $x\ge0$ does remove). So the compressed-trace cone lies strictly between the effective cone and the locally effective cone.

**4.6 $\ell\equiv3\pmod4$.** The torus of $\mathrm{PSL}_2(\mathbb F_\ell)$ has odd order and no quadratic character; $\mathrm{sgn}$ lives on $\mathrm{SL}_2$ with $\mathrm{sgn}(-1)=-1$ and $\tau^2=-e/\ell$. The pair of representations that differ on the unipotent classes is then the pair of half discrete series, whose Borel restrictions are $E_+$ and $E_-$ alone. HU-a in its Phase A form is specific to $\ell\equiv1\pmod4$.

## 5. HU-b: Scale bounds the Kummer class, the class does not bound Scale

For $t=m/n$ in lowest terms let $x=(t+\phi^{-5})/(5\sqrt5)$. Then $x+x'=1$, $\kappa=-x'/x$, $N(x)=-(t^2-11t-1)/125$, $N(\kappa)=1$ (exact, 36 values of $t$; $\kappa$ is the Phase A class).

**Forward (Scale to Marking, `PROVED`, elementary).** Put $F(m,n)=m^2-11mn-n^2=N(m-\phi^5n)$.
1. No prime $q\equiv\pm2\pmod5$ divides $F(m,n)$; each prime $q\equiv\pm1\pmod5$ dividing $F(m,n)$ divides exactly one of $m-\phi^5n$, $m+\phi^{-5}n$ (their difference is $5\sqrt5\,n$). So the class of $\kappa(t)$ is the vector of *signed* depths $\pm v_q(F(m,n))$ modulo 5 over the split primes, the sign recording the cusp, together with an exponent of $\phi$. This is the signed depth of HU-c, and by Lemma 1 of Phase A the local orientation at such a prime is $(\tfrac{v_q(F)}{5})$.
2. $0<\vert F(m,n)\vert\le13\max(\vert m\vert,\vert n\vert)^2$, so the total depth satisfies $\sum_qv_q(F)\log q\le2\log H(t)+\log13$.
3. If $x$ is an $S$-unit, $\kappa$ lies in the $\omega^2$-part of the $S$-units modulo fifth powers, a group of order at most $5^{1+s}$ with $s$ the number of rational primes $\equiv\pm1\pmod5$ under $S$; inert and ramified primes contribute nothing.
Grid check: 1959 coprime pairs with $\vert m\vert,n\le40$, 2628 split-prime incidences, no exception.

**Converse (`REFUTED`).** The Kummer class does not bound the height. For $y\in\mathbb Q(\sqrt5)$ of norm 1 the Möbius map $M_y:t\mapsto t'$ defined by $\kappa(t')=y^5\kappa(t)$, that is $t'=(\phi^5+y^5\kappa(t)\phi^{-5})/(1-y^5\kappa(t))$, is defined over $\mathbb Q$, fixes the two cusps of width 1 and preserves the class. These maps form an infinite group (the rational points of the norm-one torus of $\mathbb Q(\sqrt5)$, raised to the fifth power), so every non-empty fibre of $t\mapsto[\kappa(t)]$ is infinite and of unbounded height. Explicitly $M_{-1}(t)=(11t+2)/(2t-11)$, and for $y=(4+\sqrt5)/(4-\sqrt5)$ the orbit of $t=1$ is $1,\ -\tfrac{749}{8513},\ -\tfrac{7237603}{80269773},\dots$ By Theorem KK the curves along an orbit have the same Frobenius index at every common good prime: verified on 7 pairs of curves, `617` pairs of a curve pair and a prime, `0` exceptions. The trivial fibre is the orbit of the cusp $t=\infty$: $t=\tfrac{11}2,\ -\tfrac1{11},\ -\tfrac{93}{842},\ -\tfrac{661}{9448},\dots$ all have $E_t[5]$ rational over $\mathbb F_p$ for every good $p\equiv1\pmod5$ (`348` primes, with $t=11$ of Phase A in the same fibre).

**Reading.** The class is the depth vector modulo $\ell$ with signs; the height is the same vector with real weights $\log q$; the $S$-unit condition is its support. HU-b holds as a map from Scale to Marking modulo $\ell$ and fails as a bridge back. Two diamond relations were checked on the way: $\kappa(-1/t)=-\phi^{10}/\kappa(t)$, so $b(-1/t)=-b(t)$ on $X_1(5)$ (`444` pairs), and $b(1/(1-d))=4\,b(d)$ on $X_1(7)$ (`346` pairs).

## 6. HU-d: compact quaternionic surfaces

**Proposition M (Morita reduction).** Let $A$ be an abelian surface over a field $k$ of characteristic $\ne\ell$ with an order $\mathcal O$ of an indefinite quaternion algebra acting over $k$, $\mathcal O\otimes\mathbb Z_\ell\cong M_2(\mathbb Z_\ell)$. Then $T_\ell A\cong W\otimes_{\mathbb Z_\ell}\mathbb Z_\ell^2$ with $W=e\,T_\ell A$ of rank 2 for a rank-one idempotent $e$, the Galois group acts through $W$, and
1. $A(k)[\ell^\infty]\cong\bigl((W\otimes\mathbb Q_\ell/\mathbb Z_\ell)^{G_k}\bigr)^2$: the elementary divisors come in equal pairs, $(a_1,a_1,a_2,a_2)$;
2. the object $(k,\iota,V)$ of C1 with $V=W/\ell$ is defined, and for $k=\mathbb F_p$, $p\equiv1\pmod\ell$, its Frobenius index is nonzero exactly when the depths are $(v,v,0,0)$ with $v\ge1$; then step 5 of 1.2 applies to $W$ verbatim with $N_W=\det(1-\pi\vert W)$, $N_W^2=\#A(\mathbb F_p)$.
Item 1 is Morita equivalence for $M_2(\mathbb Z_\ell)$-modules and is proved. In item 2 the existence of the alternating pairing on $W$ with values in $\mathbb Z_\ell(1)$ (determinant of $W$ equal to the cyclotomic character) is the standard fact for a polarisation whose Rosati involution preserves $\mathcal O$; it is quoted, not reproved.

**No local orientation (`CONDITIONAL` on a quoted fact).** Quaternionic abelian surfaces have potentially good reduction everywhere, and for $\ell\ge5$ the inertia groups at places not above $\ell$ act on $V$ through finite groups of order prime to $\ell$. So no inertia element is a nontrivial unipotent: Lemma 1 of Phase A has no analogue, and the depth $v(j)$ is replaced by nothing. On a compact Shimura curve the orientation exists only in Frobenius form, as HU-d guessed.

**Toy (computed).** $\mathcal B=(-1,3)_{\mathbb Q}$ is the indefinite division algebra of discriminant 6 (Hilbert symbols $-1$ exactly at 2 and 3). For an ordinary $E/\mathbb F_p$ with Frobenius $\pi$ and $u,w\in\mathbb Z[\pi]$ with $u^2+w^2=3$, the matrices $I=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, $J=\begin{pmatrix}u&w\\w&-u\end{pmatrix}$ satisfy $I^2=-1$, $J^2=3$, $IJ=-JI$ and give an order $\mathcal O=\mathbb Z\langle I,J\rangle$ acting on $A=E\times E$, of reduced discriminant $12$, so $\mathcal O\otimes\mathbb Z_5\cong M_2(\mathbb Z_5)$.

| $E$ | $p$ | $\#E(\mathbb F_p)$ | $a_p$, $\operatorname{disc}\pi$ | $u,\ w$ | depths of $A(\mathbb F_p)[5^\infty]$ | index $b$, sign |
|---|---|---|---|---|---|---|
| $E_{t=1}$ (11a3) | 31 | 25 | $7$, $-75$ | $-8+\pi$, $-1-\pi$ | $(2,2,0,0)$ | $3$, $-1$ |
| $E_{t=3}$ | 31 | 35 | $-3$, $-115$ | $-7-\pi$, $-4+\pi$ | $(1,1,0,0)$ | $3$, $-1$ |

Checked: the ring identity in $\mathbb Z[\pi]$; the three relations on points of $E(\mathbb F_{31})^2$; $1,I,J,IJ$ span $M_2(\mathbb F_5)$; the rank-one idempotent lies in the span; $b=\operatorname{ind}\kappa$. Control: on $y^2=x^3-x$ (endomorphism ring $\mathbb Z[i]$, $5$ split) $E[5]$ is rational whenever $p\equiv1\pmod{20}$ and $5\mid N$ (22 primes below 6000), so the index is always $0$: a nonzero index needs $\mathbb Z_\ell[\pi]$ to be non-maximal or ramified at $\ell$, as in the two toys ($-75=-3\cdot5^2$, $-115=-5\cdot23$).

**Honest scope.** The toy is a product surface over a finite field carrying an action of a division order; it was not shown to be the reduction of a quaternionic surface in characteristic 0, and no genus-2 Jacobian was computed. The coupling to the depths is exactly Proposition M and nothing more.

## 7. LOAD-BEARING PROVED

All items are `EXACT-COMPUTED` or `PROVED` from standard results by this seat, and **unaudited**.

1. **Theorem KK** (section 1) for $\ell=5$ and $\ell=7$: the exact index law, with constant $1$ and exponents $j^{-2}$. Proof in six steps; quoted results listed in 1.3.
2. **Exact identities** behind it: closed forms of the cusps $c_5(u)$, $c_7(u)$; $c_5(\zeta)=\tfrac{11-5g}2$; $1-c_7(u)=1/c_7(u^3)$; $c_7(\zeta)c_7(\zeta^2)^2c_7(\zeta^3)^4=-((1-\zeta^2)/(1-\zeta))^7$; $c_7(u)/c_7(u^3)^2=-((1-u)/(1-u^2))^7$; pole orders of $j$.
3. **Lemma 3 in exact form** (step 5): $b_z=-(N/\ell^v)/\log_z\tau(P,G)$ for the generator normalised by $\ell^{v-1}G=P$.
4. **Theorem D and the joint law** (section 3).
5. **P4 executed**: unique fit among 196 at $d=2$, unchanged at $d=3$.
6. **HU-a reformulation** (4.1, 4.2): $\Theta(Z_+)=x$, $\Theta(Z_-)=y$; $\tau^2=e/\ell^*$ for $\ell=5,7,11,13$.
7. **Barrier** (4.4): $A$ is an honest character on $A_4$, $S_3$ and $D_{10}$.
8. **HU-b forward direction and the infinite fibres** (section 5), including $M_{-1}(t)=(11t+2)/(2t-11)$.
9. **Proposition M item 1** and the toy of section 6.

## 8. CONDITIONAL / PARTIAL / NUMERIC

1. **Theorem KK and Theorem D are unaudited** (`PROVED-UNAUDITED`). The points an auditor should attack: step 1 (the Kummer sequence over $R[t,\Delta^{-1}]$ and the vanishing of the Picard group), step 3 (exclusion of the twist; the identification of the type b cusps through the two invariants), step 5 (the sign convention linking the Miller-function pairing to the Weil pairing). Numerical support: `0` mismatches on `10812` pairs for $\kappa$ and `1779` for $\lambda$.
2. **Proposition M item 2** (`CONDITIONAL`): uses the quoted fact that $\det W$ is the cyclotomic character.
3. **No local orientation on compact curves** (`CONDITIONAL`): uses the quoted facts on potentially good reduction and on the order of inertia.
4. **Function-field truth of HU-a** (`CONDITIONAL`): quoted (the zero space is an honest module), not recomputed.
5. **Census of section 4.5** (`NUMERIC`): a box count; no structural claim about the cones beyond strict inclusions.
6. **Residue degree 2** (`CONDITIONAL`): Theorem KK as proved covers primes $\mathfrak P$ of any residue degree (for $p\equiv-1\pmod5$ over $\mathbb F_{p^2}$); only residue degree 1 was computed.

## 9. HUNCHES & UNEXPLORED BRIDGES

- **HU-e, general $\ell$.** For every prime $\ell\ge5$ the two classes exist in $H^1(Y_1(\ell),\mu_\ell)$ with divisors $\sum_jj^{-2}(c_j)$ on the cusps of width 1 and $\sum_kk^2(c'_k)$ on the cusps of width $\ell$, modulo $\ell$; for genus $>0$ they are Siegel-unit classes up to the $\ell$-torsion of the cuspidal class group. The exponent patterns $j^{-2}$ and $k^2$ should be the two eigen-directions $\omega^2$ and $\omega^0$ of one object, the Kummer class of the full level structure on $X(\ell)\to X_1(\ell)$.
- **HU-f, the joint law as a Wall 2 times Wall 3 cross-term.** The pair $(\operatorname{ind}\kappa,\operatorname{ind}\lambda)\in(\mathbb Z/\ell)^2$ is the complete mod-$\ell$ invariant of Frobenius on the marked curve; depths $v\ge3$ should be governed by the next layer ($\ell^2$-Kummer classes of the same two cusp divisors). Not tested.
- **HU-g, the missing global input in Hecke form.** Wall 2 for $\mathrm{PSL}_2(\mathbb F_\ell)$, $\ell\equiv1\pmod4$, asks for a module structure over the two-dimensional algebra $\mathbb C[\tau]/(\tau^2-1/\ell^*)$ on the zeros of one abelian $L$-function of the field $K^B$. A candidate source of $\tau$ is an Atkin–Lehner-type functional equation relating $L(s,\mathrm{sgn}_{K^N/K^B})$ to itself with a pseudo-eigenvalue $\pm1$; whether the sign of that pseudo-eigenvalue on individual zeros is defined is the open point.
- **HU-c** (signed depth) is now realised: it is the coordinate vector of the class of $\kappa$ (section 5, item 1).

## 10. FAILED / REFUTED / NEGATIVE REGISTER

1. **REFUTED: the converse half of HU-b** ("a bound on the Kummer class bounds the height"). Scope: every fibre of $t\mapsto[\kappa(t)]$ on $X_1(5)(\mathbb Q)$ is empty or an infinite orbit of unbounded height.
2. **REFUTED: "HU-a is a weaker, new inequality".** It is equivalent to $x\ge0$, $y\ge0$.
3. **REFUTED: "the two realisations on $X_1(\ell)$ and $X_0(\ell)$ with the Gauss-sum transform can separate $A$ from $B$".** Scope: every argument that only uses restrictions to proper subgroups; $A$ is honest on all of them.
4. **REFUTED: "the compressed-trace inequalities cut out the effective cone".** 82 of 1180 box packets survive.
5. **REFUTED: "the Phase A form of HU-a extends to $\ell\equiv3\pmod4$".** No quadratic character on the torus of $\mathrm{PSL}_2$.
6. **Corrections to Phase A, disclosed.** (a) The exact class $\kappa_\zeta$ is the inverse of the Phase A $\kappa$ (invisible to the Legendre symbol at $\ell=5$). (b) The constant is $1$ by the cusp at infinity, not by the three specialisations used in the Phase A sketch. (c) Of the two orderings registered for P4, the survivor is $(1,4,2)$ along the $\sigma_3$-orbit, not $(1,2,4)$.
7. **Process, disclosed.** The first exploration did not normalise the Sylow generator and found the ratio $b/\operatorname{ind}$ only in the squares; normalising $\ell^{v-1}G=P$ gave equality. One check of the toy had a wrong threshold ($25\mid\operatorname{disc}\pi$ instead of $5\mid\operatorname{disc}\pi$) and was corrected; no hypothesis was changed. The registered P4 scan was run after the theoretical prediction existed.

No row was added to `ACTIVE_ERRATA.md`: tracked edits are forbidden to this seat. Proposed rows for the curator: Phase A section 6 item 1 (sketch) is superseded by Theorem KK; Phase A section 6 item 6 (P4 not run) is superseded by section 2; HU-b of Phase A holds only in the forward direction.

## 11. DO-NOT-REDO & KILL CRITERIA

- Do not rerun the Legendre-symbol scans of Phase A or of P4; the exact index law contains them.
- Do not look for the separation of $A$ and $B$ in any datum attached to proper subgroups, to $N$, $B$, $X_1(\ell)$, $X_0(\ell)$ or abelian $L$-functions (4.4).
- Do not use the Kummer class to bound heights (section 5).
- Do not look for a local orientation on compact Shimura curves (section 6).
- IF one good pair $(t,p)$ with $p\equiv1\pmod\ell$ violates $b=\operatorname{ind}\kappa$ or $\log\tau(P,P)=\operatorname{ind}\lambda$ THEN the corresponding proof is wrong and items 1 and 4 of section 7 fall back to finite tests.
- IF the index law fails over $\mathbb F_{p^2}$ for some $p\equiv-1\pmod5$ (registered as **P6**, not run) THEN step 1 of the proof is wrong as stated.
- IF an honest construction yields an operator $\tau$ on the $\mathrm{sgn}$-part of the zeros with the right trace THEN Wall 2 for the pair $\chi_3,\chi_{3'}$ follows by 4.2, and HU-g is the place to work; IF it is shown that no such operator can be defined on individual zeros THEN HU-g is dead.

## 12. Validation and hygiene

| Run | Command | Result |
|---|---|---|
| 1 | `python3 -B attacks/checks/fable52_w21_common_object_warm_r2_check.py` | `67/67`, mutations `8/8`, 10 s |
| 2 | same with `--json` | `67/67`; the numbers of this report are read from it |

Stage counts: `cusp` 13, `law` 4, `p4` 9, `depth` 5, `hua` 14, `hub` 10, `qm` 4, `mut` 8.

**Scope.** Read in this round: nothing in the repository except this seat's own Phase A deliverables and the landing tool's interface. Not read: the Wave 20 common-theory report, any other report, the wiki pages, the ledger. The facts about $\mathrm{PSL}_2(\mathbb F_\ell)$, Tate curves and quaternionic surfaces are from the standard theory as recalled, and are marked where they are quoted and not recomputed.
**Hygiene.** No tracked file edited, no commit, no push, no file removal. Scratch is under the AgentScratch volume. The denylist guard counts zero on all three deliverables. The working tree shows modified tracked files that this seat did not touch.
**Gate C.** Unchanged: `1/6` kernel, `3/41` Tier-1 paper, Gate D `0/6`.

- **EE Feedback.** The store was not queried: this seat works without access to the other party's matrix, and the quickstart excludes such seats.
  Friction: a warm round that supersedes its own earlier report has no field for "supersedes"; the proposed errata rows above had to go into prose.

```yaml
completion_record:
  proved: "PROVED from standard results or EXACT-COMPUTED, all unaudited: (i) Theorem KK for l = 5 and 7: Frobenius index b = ind kappa(t) exactly in Z/l, kappa = prod (t - c(zeta^j))^(j^-2), constant 1, 0 mismatches on 10812 pairs incl. 24 new t; (ii) P4 PASS: unique fit among 196 registered hypotheses at d = 2 (165 primes), unchanged at d = 3 (164 primes); (iii) Theorem D: Tate self-pairing of the marked point = ind lambda, lambda_5 = 1/t, lambda_7 = d^3 (d-1)^6, and the joint law l^2 | #E(F_p) iff ind kappa = 0 or ind lambda = 0 (1779 pairs); (iv) HU-a is equivalent to n(chi3) >= 0 and n(chi3') >= 0, realised as trace positivity of two idempotents of the Hecke algebra of (B, sgn) with tau^2 = e/l*; A violates, B is extremal; (v) barrier: A is honest on every proper subgroup of A5; (vi) HU-b forward direction and infinite class-preserving orbits; (vii) Morita doubling of depths on quaternionic surfaces and a toy over F_31."
  open_assumptions: "Proofs of Theorem KK and Theorem D are unaudited (Kummer sequence over R[t, 1/Delta], exclusion of the twist, pairing sign); Proposition M item 2 and the absence of local orientation on compact curves rest on quoted standard facts; residue degree 2 not computed; census is a box count."
  hunches: "HU-e the two cusp classes with exponents j^-2 and k^2 for every prime l (Siegel units); HU-f the pair (ind kappa, ind lambda) as complete mod-l Frobenius invariant and deeper layers for depth >= 3; HU-g Wall 2 for the pair chi3, chi3' as a module structure over C[tau]/(tau^2 - 1/l*) on the zeros of one abelian L-function."
  refuted: "Converse of HU-b (class does not bound height; scope: all fibres on X_1(5)(Q)); HU-a is not weaker than Artin holomorphy for the pair; no separation of A and B from proper-subgroup data; compressed-trace inequalities do not cut out the effective cone (82 of 1180 box packets survive); Phase A form of HU-a does not extend to l = 3 mod 4; three corrections to Phase A wording."
  do_not_redo: "Do not rerun Legendre scans; do not seek the A/B separation in Borel, unipotent, proper-subgroup or abelian data; do not bound heights by Kummer classes; do not seek local orientation on compact Shimura curves. IF one good (t, p) violates either index law THEN the proof is wrong. IF P6 (index law over F_p^2) fails THEN step 1 is wrong."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM (provisional) - one classical object, X_1(l) for l = 5 and 7, now carries two exact proved-unaudited Kummer laws (orientation, depth) and a joint cross-term, and its registered kill test passed; Wall 2 itself is untouched: HU-a is the open statement in Hecke form with a proved barrier."
  audit_needed: "Theorem KK steps 1, 3, 5; Theorem D (type b triviality and the diamond argument); the Hecke relation tau^2 = e/l* for general l; Proposition M."
  next_attack: "Audit the two proofs; run P6 over F_p^2; test HU-e at l = 11 or 13 through Siegel units; look for an operator tau on the zeros of the quadratic twist L-function of the sextic field (HU-g)."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_w21_common_object_warm_r2_klein_kummer.md 93407642439783dea0f46b755b308f643ae372ca2eaba83a5e338e78d80add17"
    verifier: "attacks/checks/fable52_w21_common_object_warm_r2_check.py e62f03e5026e91df8e2ca8cf872d15297a3577f78feca38991d5fde4875ca266"
    inbox: "wiki/inbox/20261213-160000_fable52-w21_common-object-warm-r2_c0f2.md 5b6443b1edb1116f5f54ff3cad8fcda193d2ebce430e3d3bec2b5da0e5773cb4"
```

The `report` and `inbox` digests are zero-slot digests: SHA-256 of the file with those two fields set to 64 zeros.
