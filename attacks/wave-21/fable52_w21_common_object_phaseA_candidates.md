# Wave 21 — Common object, Phase A constructor: three candidate objects with computed values

**Seat.** Fable 5.2 Bedrock, permanent conceptual seat, Phase A constructor. The Phase A obstruction matrix of the independent mathematician was not available to this seat and was not looked for.
**Pin.** Brief pin `dd22706`; working-tree head when this report was frozen: `f02467f` (nothing below depends on tracked content other than `statements_only/statements_only/`).
**Verifier.** [fable52_w21_common_object_phaseA_check.py](../checks/fable52_w21_common_object_phaseA_check.py), standard library only, exact arithmetic, `67/67` checks, `5/5` mutations detected, about 5 s.
**Status in one line.** No wall is closed. One classical object (C1) carries all three walls with exact, executed cross-terms; its own self-kill test shows it does *not* separate the packets $A$ and $B$, and it says precisely which datum is missing.

## 0. Result table

| | C1 Klein–Kummer orientation class | C2 Adelic Heisenberg symbol | C3 Fermat-quotient jet |
|---|---|---|---|
| Object | mod-$\ell$ Galois module with pairing and a Gauss orientation; universal case the tower $X(5)\to X_1(5)\to X(1)$ | central extension of the ideles by roots of unity, commutator the norm-residue symbol | $p$-derivation $\delta_p$ on $\mathbb Z_{(p)}$, carry cocycle $C_p$ |
| Walls with computed values | 1, 2, 3 | 1, 2 (sign at $\infty$ only), 3 | 1, 3 |
| Cross-term | orientation $=$ Legendre symbol of a depth or of a Kummer index | symbol is purely off-diagonal in (depth, phase) | Leibniz defect $=$ finite logarithm |
| Headline number | $0$ mismatches on $1230$ (curve, prime) pairs, $926$ nonzero signs, no fitted parameter | $16/16$ generator pairs and $200/200$ unit pairs satisfy reciprocity | identity on $136/136$ (unit sum, prime) pairs |
| Packets $A$, $B$ | Whittaker charge $-2$ for both; torus charge $0$ against $2$ | silent away from $s=\tfrac12$ | silent |
| Verdict of own kill test | survives as a dictionary, killed as a wall-closer | killed as non-abelian object | killed beyond reduction mod $p^2$ |

The three objects are three coordinates of one local picture, $F_v^\times \cong \mathbb Z \times k_v^\times \times U^1_v$ (depth, tame phase, wild part): C2 pairs depth with phase, C3 is the first wild coordinate, and C1 is the first non-abelian layer, where the square class of a depth becomes a conjugacy class.

## 1. Candidate C1 — the Klein–Kummer orientation class

### 1.1 Independent definition

Fix an odd prime $\ell$ and put $\ell^* = (-1)^{(\ell-1)/2}\ell$.

- **Objects.** Triples $(F,\iota,V)$: a global field $F$ of characteristic $\ne \ell$; a *Gauss orientation* $\iota\in F$ with $\iota^2=\ell^*$; a two-dimensional $\mathbb F_\ell$-vector space $V$ with a continuous action of $G_F$ and a $G_F$-equivariant perfect alternating pairing $e\colon \wedge^2 V\to\mu_\ell$.
- **Orientation of $\mu_\ell$.** $\iota$ singles out the square class $\mu_\ell^+=\{\zeta : \sum_a (\tfrac a\ell)\zeta^a=\iota\}$ of primitive $\ell$-th roots of unity. A basis $(v_1,v_2)$ of $V$ is *oriented* when $e(v_1,v_2)\in\mu_\ell^+$.
- **Morphisms.** $G_F$-equivariant isomorphisms preserving $e$. **Base change** along $F\to F'$ restricts the action and transports $\iota$. The nontrivial automorphism of $F/F_0$ with $\iota\mapsto-\iota$ is an anti-morphism: it reverses the orientation.
- **Orientation symbol.** Because $\iota\in F$, the determinant of every $g\in\operatorname{im}(G_F)$ is a square, so oriented bases differ by matrices of square determinant. If $g$ is a scalar times a unipotent, write $g=\lambda\begin{pmatrix}1&b\\0&1\end{pmatrix}$ in an oriented basis and put $o(g)=(\tfrac b\ell)\in\{0,\pm1\}$; put $o(g)=0$ otherwise. This is a class function on the image.
- **Invariants.** At an unramified place, $o_v=o(\mathrm{Frob}_v)$. At a place $v\nmid\ell$ where inertia acts through $\pm$ a unipotent group, $o_v=o(\sigma_v)$ for an inertia element normalised by $\sigma_v(\pi^{1/\ell})/\pi^{1/\ell}\in\mu_\ell^+$, and $\sigma_v=\begin{pmatrix}1&m_v\\0&1\end{pmatrix}$ in an oriented basis adapted to the inertia-fixed line. From $V$ alone only the square class of $m_v$ is intrinsic, and it is $o_v$; the *depth* $m_v\in\mathbb Z/\ell$ itself is $-v(j)$ in realisation (a) and $v(\kappa)$ in realisation (b). The *scale* is the height of the moduli point when $V=E[\ell]$.
- **Realisations.** (a) $V=E[\ell]$ with the Weil pairing; (b) Kummer–Tate modules $0\to\mathbb Z/\ell\to V\to\mu_\ell\to0$ with class $\kappa$; (c) the universal case, the fibres of $X(\ell)\to X(1)$.

No inequality of the archive enters the definition.

### 1.2 Parameter count and non-factorisation

Locally at a Tate place $v\nmid\ell$ with $\mu_\ell\subset F_v$, $V$ is determined by an unramified quadratic twist and the Kummer class of the Tate parameter $q_v\in F_v^\times/\ell$: three discrete parameters (depth $m_v=v(q_v)\bmod\ell$, tame phase in $\mu_\ell$, twist sign). On the universal family over $X_1(5)$ there is one global parameter $t$.

**Non-factorisation.** If the three wall invariants came from a product $X_1\times X_2\times X_3$, each through its own factor, the set of realised invariant tuples would be a product set. For C1 at one Tate place the realised pairs (depth mod 5, orientation) are exactly
$$\{(0,0),\ (1,+),\ (4,+),\ (2,-),\ (3,-)\},$$
five of the fifteen pairs in $\{0,\dots,4\}\times\{0,\pm1\}$ (Lemma 1 below). This is not a product set. $\blacksquare$

### 1.3 The three exact statements

**Lemma 1 (depth gives orientation at Tate places).** Let $\ell\equiv1\pmod 4$, $v\nmid\ell$ a place of potentially multiplicative reduction of $E/F$, $m=-v(j_E)$. Then $o_v=(\tfrac{m}{\ell})$.
*Proof.* After a quadratic twist (which acts by $\pm1$ and does not change the projective class) $E\cong\mathbb G_m/q^{\mathbb Z}$ over $F_v$ with $v(q)=m$, and $E[\ell]=\langle\zeta_0,q^{1/\ell}\rangle$ with $\zeta_0\in\mu_\ell^+$. Units have $\ell$-th roots in unramified extensions, so $\sigma_v(q^{1/\ell})=\zeta_0^{m}q^{1/\ell}$. The Weil pairing of the Tate curve gives $e(\zeta_0,q^{1/\ell})=\zeta_0^{\pm1}$, and $(\tfrac{-1}{\ell})=1$, so the basis is oriented and $\sigma_v=\begin{pmatrix}1&m\\0&1\end{pmatrix}$. $\blacksquare$

**Lemma 2 (orientation is the Whittaker difference).** On $\mathrm{SL}_2(\mathbb F_5)=2.A_5$ let $\Gamma_\pm=\operatorname{Ind}_U^{G}\psi_\pm$ be the two Gelfand–Graev characters ($U$ the upper unipotent group, $\psi_+(u_b)=\zeta^b$ with $\zeta\in\mu_5^+$, $\psi_-=\psi_+^2$). Then, with the convention $\chi_2\otimes\chi_2\ni\chi_3$,
$$\Gamma_+=\chi_3+\rho_4+\chi_5+\chi_{2'}+\chi_{4'}+\chi_6,\qquad \Gamma_-=\chi_{3'}+\rho_4+\chi_5+\chi_{2}+\chi_{4'}+\chi_6,$$
$$\Gamma_+-\Gamma_-=(\chi_3-\chi_{3'})-(\chi_2-\chi_{2'}),\qquad (\chi_3-\chi_{3'})(g)=\sqrt5\,o(g)\ \text{ on } \mathrm{PSL}_2(\mathbb F_5)=A_5 .$$
*Proof.* Exhaustive computation over the 120 elements and the 9 classes (stage `w2`). $\blacksquare$

So the fact-sheet character $\theta=\chi_3-\chi_{3'}$ *is* $\sqrt5$ times the orientation symbol, the $A_5$ orientation and the $2.A_5$ doublet are the two halves of one Whittaker difference, and $P_*=\operatorname{Ind}_{D_{10}}^{A_5}\mathrm{sgn}$ is the principal series induced from the quadratic character of the torus of the Borel subgroup $B=D_{10}$.

**Lemma 3 (Frobenius orientation from individual points).** Let $p\equiv1\pmod5$ be a prime of good reduction with $5\mid N_p=\#E(\mathbb F_p)$, let $s$ be a square root of $5$ in $\mathbb F_p$ (a prime of $\mathbb Q(\sqrt5)$ above $p$) and $\zeta_s\in\mathbb F_p$ a fifth root of unity with Gauss sum $s$. If $E(\mathbb F_p)[5]$ is not cyclic then $o=0$. Otherwise let $5^v\,\Vert\, N_p$, let $G$ generate the $5$-Sylow subgroup, and let $\tau$ be the reduced Tate pairing. Then
$$o(\mathrm{Frob})=\Big(\frac{N_p/5^v}{5}\Big)\Big(\frac{\log_{\zeta_s}\tau(5^{v-1}G,\,G)}{5}\Big).$$
*Proof.* On $T_5E$ choose a basis with $e_1/5^v=G$ and write $\pi-1=\begin{pmatrix}\alpha-1&\beta\\\gamma&\delta-1\end{pmatrix}$. Then $5^v\mid\alpha-1,\gamma$, $5\mid\delta-1$ and $\beta\equiv b$. Hence $N_p=\det(\pi-1)\equiv-\beta\gamma\pmod{5^{v+1}}$, that is $N_p/5^v\equiv-b\,\gamma/5^v\pmod5$. With $R=e_1/5^{v+1}$ the Tate pairing is $\tau(5^{v-1}G,G)=e_5(e_1/5,(\pi-1)R)=\zeta^{\gamma/5^v}$, $\zeta=e_5(e_1/5,e_2/5)$. Replacing $G$ by $cG$ changes the exponent by $c^2$, and $(\tfrac{-1}{5})=1$ absorbs every sign convention. $\blacksquare$

Lemma 3 is the point where a Wall 3 datum (the divisibility pattern of one explicit point $G$) computes the Wall 2 observable $\theta(\mathrm{Frob})/\sqrt5$.

### 1.4 Computed values

**Wall 2 (stage `w2`).** For the formal order vectors $A=(3,-1,1,0,2)$ and $B=(3,0,2,1,0)$:

| | $n(\Gamma_+)=n_Q$ | $n(\Gamma_-)=n_R$ | Whittaker charge $n(\Gamma_+)-n(\Gamma_-)=x-y$ | torus charge $n(\operatorname{Ind}_B\mathrm{sgn})=x+y$ | restriction to $D_{10}$ $(1,\mathrm{sgn},E_1,E_2)$ |
|---|---|---|---|---|---|
| $A$ | 1 | 3 | $-2$ | 0 | $(5,0,1,3)$ |
| $B$ | 1 | 3 | $-2$ | 2 | $(3,2,1,3)$ |

$A-B$ restricted to $D_{10}$ is $2(\mathbf 1-\mathrm{sgn})$, supported on the reflections; on $C_5$ both are $(5,1,3,3,1)$. For the formal $2.A_5$ packet $(2,0,1,-1,1\mid1,-1,0,1)$ the brief does not fix the order of the doublet; the two orders give $(n(\Gamma_+),n(\Gamma_-))=(0,3)$ and $(2,1)$, both nonnegative.

**Wall 3 with Wall 2 (stages `k11`, `x15`, `klein`).** $E_t\colon y^2+(1-t)xy-ty=x^3-tx^2$ is the universal curve with a point of order 5, $\Delta=t^5(t^2-11t-1)$, and $t^2-11t-1=(t-\phi^5)(t+\phi^{-5})$ with $\phi=\tfrac{1+\sqrt5}2$, $\phi^5=\tfrac{11+5\sqrt5}{2}$. Put
$$\kappa(t)=\frac{t-\phi^5}{t+\phi^{-5}} .$$

| Test | Registered before the run | Outcome |
|---|---|---|
| P1a | at $t=1$ (11a3) exactly one $k$ makes $\phi^k\varpi/\varpi'$, $\varpi=\tfrac{7+\sqrt5}2$, a fifth power at the prime above 5 | $k=4$ |
| P1b | exactly one of the ten hypotheses $(k,\pm)$ fits the Tate-pairing sign of Lemma 3 at every $p\equiv1\ (5)$, $p<20000$, and it has the $k$ of P1a | $(4,+)$: $0$ mismatches on $562$ primes ($449$ nonzero signs, $113$ zeros); the other nine: $342$ to $449$ mismatches |
| P2 | the same at $t=2$ (conductor 38) with $\varpi_{19}=\tfrac{9+\sqrt5}{2}$ | local $k=2$, fit $(2,+)$, $0$ mismatches, $p<6000$ |
| P3 | $o(\mathrm{Frob})=\big(\tfrac{\operatorname{ind}\kappa(t)}{5}\big)$ with no fitted parameter for $t\in\{1,2,3,4,-1,-2,-3,7,11,\tfrac12,\tfrac32,-\tfrac53\}$, $p<3000$ | $0$ mismatches on $1230$ pairs, $926$ nonzero signs |
| depth 5 | 11a1 is $t=11$: $\Delta=-11^5$, $\kappa(11)=-\phi^{-10}$ is a fifth power | full 5-torsion and sign $0$ at all $562$ primes |

P3 was found after P1 and P2: $\kappa(1)\sim(\phi^4\varpi/\varpi')^{-1}$ and $\kappa(2)=-\phi^2\varpi_{19}/\varpi_{19}'$ reproduce both fitted $k$, so $t=1,2$ are in-sample for the constant and the other ten values are out of sample.

**Wall 1 (stage `frey`).** For the 17 primitive $\{2,3,5\}$-unit sums $a+b=c$ and the Frey curve $y^2=x(x-a)(x+b)$, $j=2^8(a^2+ab+b^2)^3/(abc)^2$, Lemma 1 gives $o_3=(\tfrac{2v_3(abc)}{5})$ and $o_2=(\tfrac{2v_2(abc)-8}{5})$ when $v_2(j)<0$:

| $a+b=c$ | $v_2(j)$ | $v_3(j)$ | $o_2$ | $o_3$ | $\log c/\log\operatorname{rad}$ |
|---|---|---|---|---|---|
| $1+8=9$ | 2 | $-4$ | 0 | $+$ | 1.2263 |
| $1+80=81$ | 0 | $-8$ | 0 | $-$ | 1.2920 |
| $5+27=32$ | $-2$ | $-6$ | $-$ | $+$ | 1.0190 |
| $3+125=128$ | $-6$ | $-2$ | $+$ | $-$ | 1.4266 |

Charge $o_2+o_3$ over the 17 sums: $-1$ eight times, $0$ four times, $+1$ five times. Over $\mathbb F_p(t)$ the point $(t^{p^k},1)$ gives the Legendre curve at $\lambda=t^{p^k}$ with $v_t(j)=-2p^k$, so $o_{t=0}=(\tfrac{2}{5})(\tfrac p5)^k$: for $p=3,7,13$ the sign alternates with $k$, for $p=11$ it is constant. Fact-sheet calibration: the four-term $\{2,3\}$ count is $34+28=62$ with largest height $729$ (below $10^6$).

**The unit equation inside the Kummer class.** $(t+\phi^{-5})-(t-\phi^5)=5\sqrt5$. So $x=(t+\phi^{-5})/(5\sqrt5)$ satisfies $x+\sigma(x)=1$ and $\kappa(t)=-\sigma(x)/x$: a rational point of $X_1(5)$ is a trace-one element of $\mathbb Q(\sqrt5)$, its Scale is $h(x)$, its Marking is the valuation vector of $x$, and its Orientation is the Legendre symbol of the quintic index of $-\sigma(x)/x$.

### 1.5 Pre-registered cross-term prediction

Executed: P1a, P1b, P2, P3 above (Wall 3 with Wall 2; not implied by either wall, since Lemma 3 uses only $E(\mathbb F_p)$ and the right side only $\mathbb Q(\sqrt5)$).

**P4, not executed, for Phase B (under 10 minutes by adapting stages `x15` and `klein`).** For $\ell=7$ and the universal curve over $X_1(7)$, $\Delta=d^7(d-1)^7(d^3-8d^2+5d+1)$, with $\alpha_1,\alpha_2,\alpha_3$ the roots of the cubic in $\mathbb Q(\zeta_7)^+$ ordered by the action of $\sigma_3$: there is a constant $c$ in the two-dimensional space of units mod seventh powers and a universal sign such that the $\ell=7$ analogue of Lemma 3 equals $\big(\tfrac{\operatorname{ind}_7\,c\,(d-\alpha_1)(d-\alpha_2)^2(d-\alpha_3)^4}{7}\big)$ at every good $p\equiv1\pmod7$ and every $d$. Kill: no $(c,\text{ordering},\text{sign})$ among the $2\cdot49\cdot2$ candidates fits $100$ primes at $d=2$ and then holds at $d=3$ unchanged.

### 1.6 Sixty-second self-kill test

*Does the orientation separate $A$ from $B$?* No. Both have Whittaker charge $-2$; every invariant that factors through the unipotent group $U=C_5$ agrees on them. The separating datum is the torus charge $n(\operatorname{Ind}_B\mathrm{sgn})$, $0$ against $2$, which lives on the reflections of $D_{10}$ where $\theta$ vanishes. C1 is therefore dead as a mechanism that closes Wall 2 and alive as an exact dictionary for two of the off-diagonal couplings.

*Turning the coupling off.* Without $\iota$ (over $\mathbb Q$, or in $\mathrm{PGL}_2$) the classes 5A and 5B fuse and only $x+y$ is visible: the stable class has charge $0$ at all $562$ primes because the two primes above $p$ cancel. With depth $\equiv0\pmod\ell$ the module is unramified and the symbol is $0$ (11a1). With $(\tfrac p\ell)=1$ the height $p^k$ is invisible ($\mathbb F_{11}(t)$). These are the three singular barriers of the fact sheet: cyclic data insensitive to the sign, reduction insensitive to $p^a$, the derivative insensitive to $p$-th powers.

## 2. Candidate C2 — the adelic Heisenberg symbol

### 2.1 Independent definition

- **Object.** For a global field $F$ with $\mu_n\subset F$: the bimultiplicative pairing $\langle a,b\rangle=\prod_v(a_v,b_v)_v$ on the ideles $\mathbb A_F^\times$ with values in $\mu_n$, equivalently the central extension $1\to\mu_n\to\widetilde{\mathbb A_F^\times}\to\mathbb A_F^\times\to1$ whose commutator is $\langle\ ,\ \rangle$, together with its canonical splitting over $F^\times$ (reciprocity).
- **Local coordinates.** $F_v^\times\cong\mathbb Z\times k_v^\times\times U_v^1$: depth, tame phase, wild part; at a real place, sign and size.
- **Morphisms and base change.** Field embeddings, with $(a,N_{w/v}b)_v=(a,b)_w$.
- **Wall invariants.** Scale and Marking are the valuation coordinates at $\infty$ and at $p$, tied by the product formula. Orientation is the tame phase, at $\infty$ the sign.

### 2.2 Parameter count and non-factorisation

Three coordinates per place. At $p=5$ on $\mathbb Q_5^\times$ modulo squares, with depth generator $5$ and phase generator $2$, the Gram matrix of the symbol is
$$\begin{pmatrix}(5,5)_5&(5,2)_5\\(2,5)_5&(2,2)_5\end{pmatrix}=\begin{pmatrix}+1&-1\\-1&+1\end{pmatrix}:$$
trivial on depth with depth and on phase with phase, nondegenerate on depth with phase. A pairing that is an orthogonal sum over the factors of a product has a block-diagonal Gram matrix; this one is purely off-diagonal. $\blacksquare$ (At $p=3$ the depth self-term $(3,3)_3=-1$ appears as well.)

### 2.3 Computed values (stage `hil`)

- Reciprocity $\prod_v(a,b)_v=1$ on all 16 pairs of generators $-1,2,3,5$ over the places $\infty,2,3,5$; for example $(2,5)$: $(+,-,+,-)$ and $(3,5)$: $(+,+,-,-)$ and $(-1,-1)$: $(-,-,+,+)$.
- An even number of sign-carrying places for $200/200$ pseudo-random $\{2,3,5\}$-unit pairs: the sign at $\infty$ (Wall 2) is the product of the depth-parity and phase symbols at $3,5$ (Wall 3) and the wild symbol at $2$.
- Steinberg relation $(a/c,b/c)_v=+1$ at every place for all 17 unit sums (Wall 1).
- Over $\mathbb F_5(t)$: Weil reciprocity for $(t^{5^k},(t-1)(t-2))$, $k=0,\dots,4$, and the tame symbol at $t=0$ equals $3$ for every $k$.

### 2.4 Cross-term prediction

Reciprocity is the cross-term and it is a theorem. The only statement about packets is a parity one: for an orthogonal character the global root number is $+1$, so the order at $s=\tfrac12$ is even. Read at $s_0=\tfrac12$, both $A$ and $B$ have odd entries; since $n_{\mathbf 1}=3$ is impossible there, this excludes nothing new, and at any other $s_0$ C2 says nothing.

### 2.5 Sixty-second self-kill test

Over $\mathbb Q$ the symbol has exponent 2 and is abelian: it cannot see 5A against 5B. Over $\mathbb Q(\zeta_5)$ the quintic symbol is exactly the Kummer side of C1 on Borel fibres, so C2 is the abelian envelope of C1, not a competitor for the non-abelian part. *Coupling off:* the tame symbol at $t=0$ is the same for every $k$, so the height $5^k$ of $(t^{5^k},1)$ is invisible, which is the Wall 1 barrier of the fact sheet.

## 3. Candidate C3 — the Fermat-quotient jet

### 3.1 Independent definition

- **Object.** For a prime $p$, the category of $p$-torsion-free rings with a lift $\varphi$ of Frobenius, and $\delta_p(x)=(\varphi(x)-x^p)/p$; on $\mathbb Z_{(p)}$, $\varphi=\mathrm{id}$. Morphisms commute with $\delta_p$; base change is $W_2$-functoriality.
- **Structure.** $\delta_p(xy)=x^p\delta_p y+y^p\delta_p x+p\,\delta_p x\,\delta_p y$ and $\delta_p(x+y)=\delta_px+\delta_py+C_p(x,y)$ with the carry $C_p(x,y)=(x^p+y^p-(x+y)^p)/p$.
- **Wall invariants.** Marking: $d_p(u)=v_p(u^{p-1}-1)$ and the Fermat quotient $q_p(u)=(u^{p-1}-1)/p \bmod p$. Scale: the exponent vector of a unit, through $q_p(\prod\ell^{a_\ell})=\sum a_\ell q_p(\ell)$.

### 3.2 Non-factorisation

The carry is the class of $0\to\mathbb F_p\to\mathbb Z/p^2\to\mathbb F_p\to0$, which is not split; a product of a level-one object and a depth object would have $C_p=0$. $\blacksquare$

### 3.3 Computed values (stage `fq`)

- **Wronskian identity.** For $u+v=1$ and $p\nmid uv$: $u\,q_p(u)+v\,q_p(v)\equiv-\sum_{i=1}^{p-1}u^i/i\pmod p$. (Proof: $u^p+v^p-1\equiv-p\sum u^i/i \pmod{p^2}$ from $\binom pi\equiv\tfrac pi(-1)^{i-1}$, and $u^p=u(1+p\,q_p(u))$.) Verified on $136/136$ pairs (unit sum, $p\in\{7,\dots,31\}$).
- $q_{11}(2)=5$, $q_{11}(3)=0$, $q_{11}(5)=7$; the 11-adic depth of $3^{11^a}$ is $2+a$ for $a=0,\dots,3$; the image of multiplication by $p^a$ modulo $p^k$ has size $p^{(k-a)_+}$ for $p\in\{3,5\}$, $a\le3$, $k\le5$.

### 3.4 Cross-term prediction (executed)

**P5.** Because $q_{11}(3)=0$, every $\{2,3\}$-unit sum $u+v=1$ satisfies $(e_2(u)\,u+e_2(v)\,v)\,q_{11}(2)\equiv-\sum_{i=1}^{10}u^i/i\pmod{11}$: the 2-adic exponents (Scale) are read off from the residue of $u$ at a prime where $3$ has depth 2 (Marking). Holds on $4/4$ sums.

### 3.5 Sixty-second self-kill test

The identity is the unit equation read modulo $p^2$; C3 contains no information beyond that congruence and nothing about Wall 2. *Coupling off:* modulo $p$ the carry disappears, $\delta_p$ becomes a derivation in characteristic $p$, and $(r+s^p)'=r'$ is the fact-sheet barrier.

## 4. Predicted off-diagonal cells of the $3\times3$ obstruction matrix

Cell $(i\to j)$: what blocks an invariant of Wall $i$ from giving a bound on Wall $j$, and whether a candidate supplies a nonzero cross-term.

| Cell | Predicted obstruction | Cross-term supplied here |
|---|---|---|
| $1\to2$ Scale to Orientation | orientation sees exponents only through a quadratic character modulo $\ell$, one bit per place | C1: $o_v=(\tfrac{-v(j)}{\ell})$; over $\mathbb F_p(t)$ the bit is $(\tfrac p\ell)^k$ |
| $2\to1$ Orientation to Scale | absolute bounds are invariant under $(c_j)\mapsto(-c_j)$; a sign can only give lower bounds or parities | none; C2 gives parity only |
| $1\to3$ Scale to Marking | none in this direction: total depth is bounded by height (product formula) | C2, C3: Liouville, $d_p(u)\log p\le(p-1)h(u)+\log 2$ |
| $3\to1$ Marking to Scale | depth truncated at one level does not see $p$-divisible directions; the defect is the carry | C3: the finite-logarithm term; C1: depth $\equiv0\ (\ell)$ is invisible |
| $2\to3$ Orientation to Marking | the sign determines a depth only up to squares modulo $\ell$ | C1: $o=0$ iff $\ell\mid m$ at Tate places |
| $3\to2$ Marking to Orientation | depths and individual points determine the unipotent (Whittaker) charge $x-y$ but not the torus charge $x+y$ | C1: Lemmas 1 and 3; the gap is $A-B=2(\mathbf 1-\mathrm{sgn})$ on $D_{10}$ |

Prediction in one sentence: the matrix is not symmetric; $3\to2$ and $1\to3$ are the strong cells, $2\to1$ is empty, and the residual obstruction of Wall 2 sits on the torus of the Borel subgroup, outside the support of every unipotent or cyclic datum.

## 5. LOAD-BEARING PROVED (EXACT-COMPUTED and short proofs)

Tags are `[logical_type | verification_status | validity_scope]`. Nothing here has had an independent audit.

1. **Lemma 2** and the packet table of 1.4: decomposition of both Gelfand–Graev characters of $\mathrm{SL}_2(\mathbb F_5)$, $\theta=\sqrt5\,o$, $n(\Gamma_\pm)$ and the $D_{10}$ restrictions of $A$ and $B$, $A-B=2(\mathbf 1-\mathrm{sgn})$ on $D_{10}$. Exhaustive exact computation, 24 checks of stage `w2`. `[theorem | unchecked | instance]`
2. **Equivalence on $A_5$.** For every formal order vector, $\min(x,y)\ge0$ if and only if $\vert n(\Gamma_+)-n(\Gamma_-)\vert\le n(\operatorname{Ind}_B\mathrm{sgn})$, because the two sides are $x-y$ and $x+y$. All three right-hand quantities are orders of abelian $L$-functions. This restates the fact-sheet criterion in Whittaker and torus terms. `[equivalence | unchecked | instance]`
3. **Lemma 1** (depth gives orientation at Tate places, $\ell\equiv1\pmod4$), proof in 1.3 from the Tate uniformisation. `[theorem | unchecked | class]`
4. **Lemma 3** (Frobenius orientation from the Tate pairing of a Sylow generator), proof in 1.3. `[theorem | unchecked | class]`
5. **Finite tests.** P1a ($k=4$), P1b ($562$ primes, unique fit $(4,+)$), P2 (conductor 38, $k=2$ predicted and fitted), P3 ($1230$ pairs, $0$ mismatches, no parameter), depth-5 neutrality of 11a1 ($562/562$), cancellation of the stable class ($562/562$), P5 ($4/4$). `[theorem | unchecked | finite_test]`
6. **Unit-equation identity.** $(t+\phi^{-5})-(t-\phi^5)=5\sqrt5$ and $(t-\phi^5)(t+\phi^{-5})=t^2-11t-1$. `[theorem | unchecked | universal]`
7. **Function-field bit.** Pulling back by the $k$-th Frobenius multiplies the depth by $p^k$, hence the orientation by $(\tfrac p\ell)^k$. `[theorem | unchecked | class]`
8. **C2 and C3 tables.** Hilbert symbols, Steinberg relation on the 17 sums, tame symbol over $\mathbb F_5(t)$, the Wronskian identity (proof in 3.3) on 136 pairs. Classical theorems; the tables are exact. `[theorem | unchecked | finite_test]`
9. **Calibration.** Below the stated bounds: 4 and 17 three-term sums for $\{2,3\}$ and $\{2,3,5\}$, and $34+28=62$ four-term $\{2,3\}$ sums with largest height 729. Completeness beyond the bounds is not claimed. `[theorem | unchecked | finite_test]`
10. **Mutations, 5 of 5 detected.** M1 wrong curve of the isogeny class (no hypothesis fits); M2 wrong Kummer generator (no hypothesis fits); M3 one flipped Hilbert symbol (reciprocity fails); M4 sign error in the Wronskian (identity fails); M5 the cofactor symbol $(\tfrac{N_p/5^v}{5})$ dropped from Lemma 3 (no hypothesis fits).

## 6. CONDITIONAL / PARTIAL / NUMERIC

1. **Klein–Kummer law for all $t$ and all $p$** (`SKETCH`). Claim: $\mathbb Q(E_t[5])=\mathbb Q(\zeta_5,\kappa(t)^{1/5})$ and $o(\mathrm{Frob})=(\tfrac{\operatorname{ind}\kappa(t)}{5})$ at every good $p\equiv1\pmod5$. Sketch: $X(5)\to X_1(5)$ is a $\mu_5$-cover over $\mathbb Q(\zeta_5)$ branched exactly over the two cusps of width 1, which are $t=\phi^5,-\phi^{-5}$, so it is $\kappa(t)^{1/5}$ up to a constant in the $\omega^2$-eigenspace; the constant is $1$ by the specialisations $t=1,2,11$. Missing: an independent check of the cusp widths, of the eigenspace bookkeeping and of the constant. Promotion gate: one audit of the sketch, or the law at 20 further $t$ with $p<10^5$.
2. **General $\ell\equiv1\pmod4$** (`CONDITIONAL`). $R_++R_-=\operatorname{Ind}_B\mathrm{sgn}$ and $R_+-R_-=\Gamma_+-\Gamma_-$ on $\mathrm{PSL}_2(\mathbb F_\ell)$ are standard; only $\ell=5$ was recomputed here.
3. **The $2.A_5$ packet** (`NUMERIC`). The values $(0,3)$ or $(2,1)$ depend on the order of the doublet, which the brief does not fix.
4. **Orientation charge of a non-stable class** (`NUMERIC`). For $\varpi=\tfrac{7+\sqrt5}2$ alone the sum of the two signs over the 562 rational primes is $+19$. No claim is attached.
5. **Root-number parity** (`CONDITIONAL`). Quoted from the classical theory of orthogonal characters; not recomputed.
6. **P4** ($\ell=7$) is registered and not run.

## 7. HUNCHES & UNEXPLORED BRIDGES

- **HU-a, the Gauss–Whittaker form of Wall 2.** On $\mathrm{PSL}_2(\mathbb F_\ell)$-extensions the open inequality is $\vert n(\Gamma_+)-n(\Gamma_-)\vert\le n(\operatorname{Ind}_B\mathrm{sgn})$: an additive (unipotent) charge bounded by a multiplicative (torus, quadratic) charge. The only classical bridge between an additive character and the quadratic character of the torus is the Gauss sum $\sqrt{\ell^*}=\sum(\tfrac a\ell)\zeta^a$, which is the orientation $\iota$ itself. In modular terms the two unipotent $L$-functions live on the fibre of $X_1(\ell)$ and the torus one on the fibre of $X_0(\ell)$.
- **HU-b, trace-one units.** Points of $X_1(5)$ with good reduction outside $S$ are $S$-units $x$ of $\mathbb Q(\sqrt5)$ with $x+\sigma(x)=1$, up to a bounded power of $\sqrt5$, and the Kummer class is $-\sigma(x)/x$. So a Wall 1 height bound for this unit equation is a bound on the Kummer classes that occur as mod-5 structures with given ramification. For $X_1(\ell)$ the same should hold with differences of cusps.
- **HU-c, signed depth.** At depth $a$ the natural signed refinement of $p^{(k-a)_+}$ is the quadratic character of the leading digit, $\mathbf 1_{v(x)=a}(\tfrac{x/\ell^a}{\ell})$; its Fourier transform is $\sqrt{\ell^*}(\tfrac c\ell)$ on characters of exact conductor $\ell^{a+1}$.
- **HU-d, compact QM.** With no multiplicative place Lemma 1 is empty, and only the Frobenius form (Lemma 3) could carry an orientation. Not tested.

## 8. FAILED / REFUTED / NEGATIVE REGISTER

1. **REFUTED: "the orientation of C1 separates $A$ from $B$".** Both have $n(\Gamma_+)=1$, $n(\Gamma_-)=3$. Scope: every invariant that factors through the restriction to $U=C_5$.
2. **REFUTED: "C2 over $\mathbb Q$ sees 5A against 5B".** Exponent 2 and abelian; its only packet statement is a parity at $s=\tfrac12$.
3. **REFUTED: "C3 carries more than the congruence modulo $p^2$".** The identity is that congruence.
4. **REFUTED: "the Frobenius orientation of a curve over $\mathbb Q$ gives a nonzero signed prime sum over $\mathbb Q(\sqrt5)$".** The two primes above $p$ carry opposite signs ($562/562$).
5. **Implementation failure, disclosed.** The first run used the exponents $(4,2,1)$ in the Miller function; the pairing self-test and P1b failed together. The correct exponents are $(2,1,1)$. The ten hypotheses were not changed.
6. **Reading error, disclosed.** The fact-sheet count 62 is the four-term count; the three-term count for $\{2,3\}$ is 4.

No row was added to `ACTIVE_ERRATA.md`: the brief forbids tracked edits, and items 1 to 4 kill this seat's own candidates rather than a recorded claim.

## 9. DO-NOT-REDO & KILL CRITERIA

- Do not look for the $A$ against $B$ separation in any datum supported on $C_5$, on unipotent classes or on Tate-place inertia: Lemma 2 shows they all compute $x-y$.
- Do not use C2 over $\mathbb Q$ or C3 for Wall 2.
- IF P4 fails at $\ell=7$ THEN C1 is an icosahedral accident and is retired as an object.
- IF Phase B exhibits an invariant of $(F,\iota,V)$ that is functorial for base change and takes different values on two modules with the same restriction to $B$ THEN HU-a is the wrong target and the torus charge is not the residual obstruction.
- IF the Klein–Kummer law fails at any further $(t,p)$ THEN item 1 of section 6 is false and items 5 of section 5 remain only as finite tests.

## 10. Validation and hygiene

| Run | Command | Result |
|---|---|---|
| 1 | `python3 -B attacks/checks/fable52_w21_common_object_phaseA_check.py` | `67/67`, mutations `5/5`, 4.9 s |
| 2 | same with `--bound 3000` | `67/67` |

**Scope.** Read: the listing of `statements_only/statements_only/` and the opening definitions of eight statement files (Artin, Dedekind, four-term, Skolem positivity, Serre uniformity, Lang–Silverman, Szpiro, torsion). Not read: the Wave 20 common-theory report, any other report, the wiki pages, the ledger. For format only: the landing tool and its schema file, the inbox README and validator, and the frontmatter of one pending inbox entry; while reading that format, about twenty lines of its source list and three lines of its body (an unrelated referee audit) were displayed and were not used. The session start displayed five commit subjects; they were not used.
**Hygiene.** No tracked file edited, no commit, no push, no file removal. Scratch is under the AgentScratch volume. The denylist guard counts zero on all three deliverables.
**Gate C.** Unchanged: `1/6` kernel, `3/41` Tier-1 paper, Gate D `0/6`.

- **EE Feedback.** The store was not queried: this is a Phase A seat without access to the other party's matrix, and the quickstart excludes such seats.
  Friction: the schema rule that every negative-register entry triggers an errata row conflicts with a brief that forbids tracked edits; a "proposed row" field would remove the ambiguity.

```yaml
completion_record:
  proved: "EXACT-COMPUTED, unaudited: (i) on SL2(F5) the Whittaker difference Gamma+ - Gamma- equals (chi3 - chi3') - (chi2 - chi2') and chi3 - chi3' = sqrt5 times the orientation symbol; (ii) Lemma 1: at Tate places the orientation is the Legendre symbol of the depth -v(j) mod l; (iii) Lemma 3: Frobenius orientation = ((N_p/5^v)/5) * ((log tau(5^(v-1)G, G))/5); (iv) finite tests P1a, P1b, P2, P3: 0 mismatches on 1230 (t, p) pairs for kappa(t) = (t - phi^5)/(t + phi^-5) with no fitted parameter; (v) packets A and B have Whittaker charge -2 and torus charge 0 and 2."
  open_assumptions: "Klein-Kummer law for all t and p is a sketch (cusp widths, eigenspace, constant) with 1230 confirming pairs; general l = 1 mod 4 not recomputed; P4 (l = 7) registered and not run; 2.A5 packet values depend on the doublet order."
  hunches: "HU-a Gauss-Whittaker form of Wall 2: unipotent charge bounded by torus quadratic charge; HU-b rational points of X_1(5) are trace-one units of Q(sqrt5) and the Kummer class is -sigma(x)/x; HU-c signed depth via the quadratic character of the leading digit; HU-d compact QM has only the Frobenius form."
  refuted: "C1 orientation does not separate A from B (scope: every invariant through the restriction to C5); C2 over Q cannot see 5A against 5B; C3 is the congruence mod p^2; Frobenius orientation of a curve over Q cancels over the two primes above p."
  do_not_redo: "Do not seek the A/B separation in C5, unipotent or Tate-inertia data. IF P4 fails THEN retire C1. IF a base-change functorial invariant separates two modules with equal Borel restriction THEN drop HU-a."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM (provisional) - one classical object with executed, parameter-free cross-terms between Walls 2 and 3 and an explicit Wall 1 unit equation inside it; no wall closed; LOW if the Klein-unit dictionary is already on record."
  audit_needed: "Lemma 3 (cofactor formula and pairing convention), the sketch of section 6 item 1, and Lemma 1 for potentially multiplicative places in residue characteristic 2."
  next_attack: "Run P4 at l = 7; then test whether any base-change functorial invariant of the oriented module sees the torus charge x + y."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_w21_common_object_phaseA_candidates.md 6c15131700a13636682e82bd8cf83d12491168cd2032018e12914905ab25f440"
    verifier: "attacks/checks/fable52_w21_common_object_phaseA_check.py 85c5fb62f0c44f943f3fea4737d0b871912b5136a185559279c8af0e2d6878ea"
    inbox: "wiki/inbox/20261213-151500_fable52-w21_common-object-phaseA_c0f1.md 92a0deb8e48cff8133c0674499cbf13957c7b514780830cc537fc4d2cbcb9052"
```

The `report` and `inbox` digests are zero-slot digests: SHA-256 of the file with those two fields set to 64 zeros.
