# Front 3 · Fable relay (Wave 1B, run 3/3): the full Brauer–Hecke lattice, an axiom ladder with exact countermodels, and what Targets 3A/3B actually require

Relay on top of [Astra](front3_astra.md) and [Carbon](front3_carbon.md). Nothing from Wave 1 is re-proved; each section attacks one of the chasms those reports isolated. Every `[computed]` line is asserted by [front3_fable_check.py](../checks/front3_fable_check.py) (exit 0; §4). Tags: `[read]` source statement, `[derived]` proved here, `[computed]` asserted by the checker, `[conjecture]` open.

Notation: $G=A_5$, classes $1A,2A,3A,5A,5B$, $x=\chi_3$ with $x(5A)=\phi$, $x'=\chi_{3'}$, $y=\chi_4$, $z=\chi_5$, $E=\mathbb Q(\sqrt5)$, $\sigma$ its nontrivial automorphism. A virtual character or an order vector is written $(e,a,b,c,d)$ = coefficients of $(1,x,x',y,z)$. Astra's Hecke functions are $P=(0,1,1,0,0)$, $Q=(0,1,0,1,1)$, $R=(0,0,1,1,1)$, $J=(0,1,1,1,1)$ with orders $(p,q,r,j)$ [Astra L15–L28](front3_astra.md#L15-L28). Two obstruction characters recur:

$$\Theta=-x+x'+y=(0,-1,1,1,0),\qquad \Xi=-x+x'+z=(0,-1,1,0,1),$$

with conjugates $\Theta'=\Theta^\sigma$, $\Xi'=\Xi^\sigma$. $\Theta$ is B09 [wiki 10 L55–L57](../../wiki/pages/10-verified-building-blocks.md#L55-L57); $\Xi$ is new (§1.2).

## 0. Verdict in six lines

1. `[derived]` `[computed]` The lattice of **all** monomial inductions has exactly 17 members and relation rank 12. The allowed order vectors at a point with $\zeta(s_0)\ne0$ form a monoid with Hilbert basis $\{x,x',y,z,\Theta,\Theta',\Xi,\Xi'\}$. There are two minimal pole types, $\Theta$ and $\Xi$, with the same $(p,q,r,j)=(0,0,2,1)$. No further identity constrains $(p,q,r,j)$. The minimal denominator over products is degree 10: $L(s,x)=\zeta(s)Q(s)/\zeta_{F_{10}}(s)$.
2. `[read]` `[derived]` $W(x)=+1$ in both signatures, so every central order is even and no ramified Euler factor or root-number case gives a simple central pole. The elementary Brauer–Hecke data alone leave exactly this one sign free. For A5 fields that are not totally real, $L(s,x)$ is already known to be entire; Astra's totally real quintic is an open instance, Carbon's $x^5+20x+16$ is not.
3. `[derived]` `[computed]` Formal test: four explicit countermodels climb an **axiom ladder**. Additive identities, entire Hecke members, functional equations, root numbers $+1$, ERH and exact unitary Euler factors of degree 3 at **every** prime still allow a pole of $\tilde L_x$ with order vector exactly $\Theta$ (Model III, abelian on $C_2^3$, pole at $\tfrac12+6.64845334\,i$). Adding Galois conjugacy removes every such model for $(A_5,\chi_3)$: **Theorem 1.5** proves this for all finite groups. It does not for rational characters: **Model IV** is a countermodel of the same strength for $(\mathrm{SL}_2(\mathbb F_3),\chi_2)$, where Artin's conjecture is a theorem. A prime second moment equal to 1 removes every Artin-type model for every $(G,\rho)$.
4. `[derived]` `[computed]` Target-3B has zero slack: for **every** bulk it implies $\mathcal W_x(f_T)\ge-o(T)$, and the tautological bulk makes it equivalent. The gap from $1/2$ to $1$ is closed exactly by transporting sections with the true Frobenius at all prime powers outside $w$-mass $o(T)$. The required $o(T)$ lies below the random-Frobenius noise floor $0.408\,T$.
5. `[derived]` Target (H) as a jet injection is equivalent to the existence of a Heilbronn module at $s_0$. Abelian carriers cannot supply it (cyclic-jet obstruction, local orientation obstruction). For dimension 3 the automorphy route is equivalent to holomorphy of all abelian twists (GL(3) converse theorem).
6. `[conjecture]` Wave 2 target (§5): derive the critical-line bound from the **second moment**, the one input that is available for every $(G,\rho)$ and violated by every Artin-type countermodel found. Three exact benchmarks are fixed.

## 1. Part 1 · Audit and sharpening of the Brauer–Hecke lattice

### 1.1 Cross-check of Wave 1, root numbers, gamma factors, central parity

`[computed]` **Wave 1 identities.** $J-R=x$ and $2J=P+Q+R$ hold as characters, so $L(s,x)=J/R$ and $J^2=PQR$ [Astra L24–L26](front3_astra.md#L24-L26). Independent recomputation of the Frobenius classes of Astra's quintic $t^5-t^4-18t^3-15t^2+13t+3$ (root counts of $\gcd(t^p-t,f)$, Vandermonde of the Frobenius orbit against $+41959$, Hensel lift modulo 4 at $p=2$) reproduces the labels $5B,3A,5B,5A,5B,2A$ at $2,3,5,7,11,17$ [Astra L207](front3_astra.md#L207). Class densities over the 17 983 primes below $2\cdot10^5$ are $0.0157,0.2580,0.3287,0.1992,0.1984$ against Haar $0.0167,0.25,0.3333,0.2,0.2$ (checker §H).

`[computed]` **Gamma factors.** With $n_\pm=(\chi(1)\pm\chi(c))/2$ and the factor $\Gamma_{\mathbb R}(s)^{n_+}\Gamma_{\mathbb R}(s+1)^{n_-}$: totally real fields give $\Gamma_{\mathbb R}(s)^{\chi(1)}$; complex fields ($c\in2A$) give $(n_+,n_-)=(1,2),(1,2),(2,2),(3,2)$ for $x,x',y,z$. Both tables reproduce the signature exponents $(r_1+r_2,\,r_2)$ of all 59 fixed fields (checker §C).

`[read]` **Root number.** All five irreducibles have Frobenius–Schur indicator $+1$ `[computed]`, so each is orthogonal, and $\det=1$ because $A_5$ is perfect. Fröhlich–Queyrut (Invent. Math. 20, 1973) and Deligne (Invent. Math. 35, 1976) give $W(\rho)=+1$ for every orthogonal Artin representation of a global field. Hence $W(x)=W(x')=W(y)=W(z)=+1$ for **every** $A_5$ extension of $\mathbb Q$, totally real or not, tame or wild. In the complex signature $W_\infty(x)=(-i)^{2}=-1$, so the finite local root numbers multiply to $-1$; the global sign is unaffected.

`[derived]` **Central parity theorem.** $\Lambda(s,x)=\Lambda(1-s,x)$ is meromorphic and even in $s-\tfrac12$, and $\Gamma_{\mathbb R}(\tfrac12),\Gamma_{\mathbb R}(\tfrac32)$ are finite and nonzero. Therefore $\operatorname{ord}_{1/2}L(s,\tau)\in2\mathbb Z$ for all four nontrivial $\tau$, in both signatures. Local factors $(1-\alpha p^{-s})^{-1}$ with $|\alpha|=1$ have no zeros and their poles lie on $\Re s=0$. **No ramified Euler factor and no root-number case produces a simple central pole.**

`[derived]` `[computed]` **What the elementary data do not see.** Fifteen of the 17 Hecke characters lie in the sublattice $a=b$; only $Q,R$ leave it. The assignment $(e,a,b,c,d)\mapsto\varepsilon^{a+b}$ is a homomorphism to $\{\pm1\}$ that equals $+1$ on those fifteen and $\varepsilon$ on $Q,R$. So Dedekind zetas and quadratic or cubic Hecke characters determine every root number except the single sign $\varepsilon=W(x)=W(x')=W(\lambda)=W(\lambda^2)$. With $\varepsilon=-1$ the simple central poles $\Theta+y=(0,-1,1,2,0)$ and $\Xi+z=(0,-1,1,0,2)$ pass all 17 entireness tests. Fröhlich–Queyrut is the only input that excludes them.

`[derived]` `[computed]` **First central obstruction.** With all four orders even, a central pole of $L_x$ needs $a\le-2$, $b\ge2$, $c+d\ge2$. The minimal configurations are exactly $2\Theta$ and $2\Xi$, both with $(p,q,r,j)=(0,0,4,2)$; every central pole has $r\ge4$. This confirms Astra's $(0,0,4,2)$ and adds the second realisation $2\Xi$.

`[derived]` `[computed]` **Reconciling the squarefree $+1$ shift.** Carbon's identity $\operatorname{ord}_{1/2}L^\flat(s,x)=\operatorname{ord}_{1/2}L(s,x)+1$ [Carbon L137–L143](front3_carbon.md#L137-L143) and Astra's correction [Astra L246](front3_astra.md#L246) are both right about their formulas. Combined with parity: the squarefree central order is **always odd**. The masked case (simple pole of $L$) cannot occur. The first allowed central pole, order $-2$, appears as a **simple pole** of $L^\flat$, so the squarefree test is faithful at the centre for every configuration Fröhlich–Queyrut allows. The inputs are $\operatorname{Sym}^2x=1+z$ and the fact that $|a|^2\in\{0,1,9,\phi^2,\phi^{-2}\}$ is never a prime, so no numerator $1+a\,p^{-s}$ vanishes on $\Re s=\tfrac12$.

`[read]` **Which signature is open.** If $L$ is not totally real, a lift $\rho_2$ of $A_5\subset\mathrm{PGL}_2(\mathbb C)$ has $\rho_2(c)\sim\pm\operatorname{diag}(1,-1)$, so it is odd and modular (Khare–Wintenberger, Kisin). Then $x=\operatorname{Ad}\rho_2$ is automorphic on $\mathrm{GL}_3$ (Gelbart–Jacquet) and $L(s,x)$ is entire; Kim and Ramakrishnan give $z$ and $y$ (see Calegari, arXiv:1112.1152). Carbon's $x^5+20x+16$ has $f'>0$, hence one real root: it is a **settled** case. Astra's quintic is totally real (even icosahedral) and is a genuinely open instance. Relay consequence: benchmarks meant to probe the open problem must use totally real fields.

`[read]` **Audit note on Carbon's Check 7.** The numerical bulk ratio $0.516$ takes $I_2=C_2$, $I_5=C_5$ as inputs and alternates $5A/5B$ by a toggle [front3_carbon_check.py L925–L950](../checks/front3_carbon_check.py#L925-L950). The Newton polygon of $x^5+20x+16$ at 2 has vertices $(0,4),(1,2),(5,0)$, which leaves $I_2\in\{C_2,V_4,A_4\}$ undetermined; I did not resolve it. Carbon's Theorem 3.1 and Proposition 3.2 do not depend on it. §2 recomputes the ratios on Astra's field from computed classes.

### 1.2 The full lattice of monomial inductions

`[computed]` **Seventeen Hecke characters.** Enumerating all 59 subgroups and all their linear characters gives exactly 17 distinct induced characters (checker §B):

| Vector | Source | Vector | Source |
|---|---|---|---|
| $(1,0,0,0,0)$ | $\zeta$ | $(0,0,0,0,1)$ | $Z=L(s,z)$: $A_4$, cubic $\omega$ |
| $(1,0,0,1,0)$ | $\zeta_{F_5}$: $A_4$ | $(0,1,1,0,0)$ | $P$: $D_{10}$, $\epsilon$ |
| $(1,0,0,0,1)$ | $\zeta_{F_6}$: $D_{10}$ | $(0,1,1,1,0)$ | $S$: $S_3$, sign |
| $(1,0,0,1,1)$ | $\zeta_{F_{10}}$: $S_3$ | $(0,1,1,1,1)$ | $J$: $V_4$, $\kappa$ |
| $(1,1,1,0,1)$ | $\zeta_{F_{12}}$: $C_5$ | $(0,1,0,1,1)$ | $Q$: $C_5$, $\lambda$ |
| $(1,0,0,1,2)$ | $\zeta_{F_{15}}$: $V_4$ | $(0,0,1,1,1)$ | $R$: $C_5$, $\lambda^2$ |
| $(1,1,1,2,1)$ | $\zeta_{F_{20}}$: $C_3$ | $(0,1,1,1,2)$ | $C_3$, $\omega$ $(=JZ)$ |
| $(1,1,1,2,3)$ | $\zeta_{F_{30}}$: $C_2$ | $(0,2,2,2,2)$ | $C_2$, sign $(=J^2)$ |
| $(1,3,3,4,5)$ | $\zeta_L$ | | |

`[computed]` **Relations.** The relation lattice has rank $17-5=12$. A saturated basis (Smith invariants all 1): $\zeta_{F_6}=\zeta Z$, $\zeta_{F_{10}}\zeta=\zeta_{F_5}\zeta_{F_6}$, $\zeta_{F_{12}}=\zeta_{F_6}P$, $\zeta_{F_{15}}=\zeta_{F_5}Z^2$, $\zeta_{F_{20}}=\zeta_{F_{10}}S$, $\zeta_{F_{30}}=\zeta_{F_{15}}J$, $\zeta_L=\zeta_{F_{30}}L(\mathrm{sgn}_{C_2})$, $L(\mathrm{sgn}_{C_2})=J^2$, $L(\omega_{C_3})=JZ$, $J=SZ$, $J\zeta=P\zeta_{F_{10}}$, $QR\zeta^2=P\zeta_{F_{10}}^2$. Astra's $J^2=PQR$ is the last two combined.

`[derived]` `[computed]` **Theorem 1.1 (allowed order vectors).** Entireness of the 17 Hecke functions at $s_0\notin\{0,1\}$ is equivalent to the seven inequalities

$$e\ge0,\quad d\ge0,\quad e+c\ge0,\quad a+b\ge0,\quad a+b+c\ge0,\quad a+c+d\ge0,\quad b+c+d\ge0 .$$

The cone has nine extreme rays: $1,\ x,\ x',\ \Theta,\ \Theta',\ \Xi,\ \Xi',\ (1,1,1,-1,0),\ (2,1,1,-2,1)$. On the slice $e=0$ (i.e. $\zeta(s_0)\ne0$) the lattice points form a monoid with Hilbert basis $\{x,x',y,z,\Theta,\Theta',\Xi,\Xi'\}$. *Proof of the last statement.* If $a=-k<0$ then $b\ge k$ and $c+d\ge k$; with $c_1=\min(c,k)$,
$(0,a,b,c,d)=c_1\Theta+(k-c_1)\Xi+(b-k)x'+(c-c_1)y+(d-k+c_1)z$, all coefficients $\ge0$. The case $b<0$ is conjugate, and $a,b\ge0$ is trivial. Irreducibility of the eight generators and the decomposition are asserted on 1055 lattice points. $\square$

`[derived]` **Consequences.**
- **A second minimal obstruction.** $\Xi=-x+x'+z$ has degree 5 and the same $(p,q,r,j)=(0,0,2,1)$ as $\Theta$. They differ only in $(\operatorname{ord}S,\operatorname{ord}Z)=(1,0)$ versus $(0,1)$. B09's minimality of $\Theta$ is by degree; as a generator of the obstruction monoid $\Xi$ is equally primitive. Every test designed against $\Theta$ should be run against $\Xi$ as well.
- **Anatomy of a pole.** A pole of order $k$ of $L_x$ at $s_0$ with $\zeta(s_0)\ne0$ forces $\operatorname{ord}L_{x'}\ge k$, $\operatorname{ord}(L_yL_z)\ge k$, hence $r\ge 2k$, and decomposes into $k$ copies of $\Theta$ or $\Xi$ plus an effective part.
- **Stark-type threshold.** The order vector at $s_0$ is the Heilbronn character, of degree $\operatorname{ord}_{s_0}\zeta_L$. On the slice $\zeta(s_0)\ne0$ every non-genuine element contains $\Theta,\Theta'$ (degree 4) or $\Xi,\Xi'$ (degree 5). So if $\zeta(s_0)\ne0$ and $\operatorname{ord}_{s_0}\zeta_L\le3$, every Artin $L$-function of $L/\mathbb Q$ is holomorphic at $s_0$. A central pole needs $\operatorname{ord}_{1/2}\zeta_L\ge8$ ($2\Theta$), unconditionally since $\zeta(\tfrac12)\ne0$. At zeros of $\zeta$ the ray $(1,1,1,-1,0)$ has degree 3 and needs the Dedekind quotient.
- **No further constraint on $(p,q,r,j)$.** The projection is $(p,q,r,j)=(a+b,\ a+c+d,\ b+c+d,\ a+b+c+d)$. Its image of the slice is exactly $\{p,q,r\ge0,\ p+q+r\in2\mathbb Z,\ q+r\ge p,\ j=\tfrac12(p+q+r)\}$. The only inequality beyond Astra's is $q+r\ge p$, which is automatic in the pole region $r>p+q$. The $L$-functions of $x',y,z$ and of all other inductions add nothing to Astra's criterion $|q-r|\le p$.
- **Zeta zeros.** The rays $(1,1,1,-1,0)$ and $(2,1,1,-2,1)$ are poles of $L_y$ at zeros of $\zeta$. They are not excluded by the 17 Hecke functions. They disappear once $y=\operatorname{Ind}_{A_4}1-1$ is admitted, i.e. under the sibling statement `DedekindConjecture.Quotient` [DedekindConjecture.lean L10–L13](../../statements_only/statements_only/DedekindConjecture.lean#L10-L13); the cone then has the seven rays $1,x,x',\Theta,\Theta',\Xi,\Xi'$ `[computed]`.
- **Rational blindness, sharpened.** For every rational genuine character $\mu=(e,a,a,c,d)$, $\langle\Theta,\mu\rangle=c$ and $\langle\Xi,\mu\rangle=d$. So ERH for all Dedekind zetas and both Dedekind statements leave $\Theta$ and $\Xi$ untouched. This extends Carbon's Obstruction 3A-3 [Carbon L145–L151](front3_carbon.md#L145-L151) to the second obstruction.

`[computed]` **Minimal denominator.** Among all presentations $L(s,x)=N/D$ with $N,D$ products of the 17 Hecke functions, the least $\deg D$ is **10**, attained only by

$$L(s,x)=\frac{\zeta(s)\,Q(s)}{\zeta_{F_{10}}(s)},\qquad F_{10}=L^{S_3}.$$

So (H) is equivalent to $\operatorname{ord}_{s_0}\zeta_{F_{10}}\le\operatorname{ord}_{s_0}\zeta+\operatorname{ord}_{s_0}L(s,\lambda)$: the Dedekind zeta of the decic field divides $\zeta\cdot L(s,\lambda)$. Astra's degree-12 minimality is scoped to a quotient of two individual Hecke functions [Astra L26](front3_astra.md#L26) and stands; with products allowed the denominator is a Dedekind zeta of degree 10.

`[derived]` `[computed]` **Proposition 1.2 (inflation blindness).** Let $\pi:\Gamma\to A_5$ be any surjection of finite groups, $S\le\Gamma$, $\psi$ a linear character of $S$. Then $\langle\Theta\circ\pi,\operatorname{Ind}_S^\Gamma\psi\rangle\ge0$, and likewise for $\Xi$. *Proof.* By Frobenius reciprocity the pairing is $\langle(\Theta\circ\pi)|_S,\psi\rangle$. It vanishes unless $\psi$ is trivial on $S\cap\ker\pi$; then $\psi$ descends to $\bar\psi$ on $\pi(S)$ and the pairing is $\langle\Theta,\operatorname{Ind}_{\pi(S)}^{A_5}\bar\psi\rangle\ge0$ by Theorem 1.1. $\square$ Hence no twist, base change or larger Galois extension (in particular the $\mathrm{SL}_2(\mathbb F_5)$ cover carrying $\rho_2$) adds a Brauer–Hecke constraint. Checked by brute force on all 343 monomial characters of $\mathrm{SL}_2(\mathbb F_5)$ and all 599 of $A_5\times C_2$.

`[derived]` **The asymmetric element.** $x-x'=\sqrt5(1_{5A}-1_{5B})=\operatorname{Ind}_{C_5}^{A_5}(\lambda-\lambda^2)$, so $L_x/L_{x'}=Q/R$, $L_xL_{x'}=P$, $2\operatorname{ord}L_x=p+(q-r)$. The class sum $C_{5A}-C_{5B}$ acts by $\pm4\sqrt5$ on $V_x,V_{x'}$ and by 0 elsewhere [Carbon L151](front3_carbon.md#L151). On order vectors it contributes no inequality. Its real force is on **models**: it is the content of the Galois-conjugacy axiom A2 below, which is exactly what the abelian countermodel violates.

### 1.3 Formal obstruction versus analytic proof: an axiom ladder

A *formal model* is a family $\{\tilde L_\tau\}_{\tau\in\{1,x,x',y,z\}}$ of Dirichlet series extended multiplicatively to the character lattice. The ladder:

- **A0.** Every one of the 17 Hecke members is entire (apart from the zeta pole), with the gamma factor and conductor shape of its degree, root number $+1$, and all zeros on $\Re s=\tfrac12$. All additive Brauer–Hecke identities hold by construction.
- **A1.** At every prime the factor of $\tilde L_x$ is $\det(1-p^{-s}A_p)^{-1}$ with $A_p$ unitary of size $\le3$ (size 3 at almost all $p$), and coefficients are bounded as for a 3-dimensional representation.
- **A2 (Galois conjugacy).** $\tilde L_{x'}=\tilde L_x^{\,\sigma}$ coefficientwise, and $\tilde L_y,\tilde L_z$ are rational.
- **A3 (second moments).** *A3-diag:* each $\tilde L_\tau$ has prime second moment 1, $\sum_{p\le X}|a_\tau(p)|^2\log p\sim X$; in an Artin universe this is $\|\Phi(\tau)\|^2=1$. *A3-tensor:* the system is multiplicative for tensor products.

`[derived]` `[computed]` **Model I (A0 holds; one prime violates A1).** Put $u=q^{1/2-s}$ and $E_{q,\theta}=1-2\cos\theta\,u+u^2=(1-e^{i\theta}u)(1-e^{-i\theta}u)$. Then $q^sE(s)=q^{1-s}E(1-s)$, all zeros lie on $\Re s=\tfrac12$ at ordinates $\pm(\theta+2\pi k)/\log q$, and $-\log E$ has coefficients $2\cos(k\theta)q^{k/2}/k$ at $q^k$: exactly the excluded boundary exponent $\tfrac12$. Set $\tilde L_\tau=L_\tau\cdot E^{\langle\Theta,\tau\rangle}$. Every Hecke member becomes $L_\mu E^{\langle\Theta,\mu\rangle}$ with exponent $\ge0$: entire, same gamma factor, same root number, conductor multiplied by $q^{2\langle\Theta,\mu\rangle}$, ERH preserved. $\tilde L_x=L_x/E$ has poles on an arithmetic progression (choose $\theta$ off the countable set of zeros of $L_x$). At $\theta=0$ the pole at the centre is double, $2\Theta$, i.e. $(0,0,4,2)$; the single factor $1-u$ has root number $-1$, matching §1.1. The Euler product still converges absolutely for $\Re s>1$. **Model I′** satisfies A2 as well: at $q=5$ take $E_1=1-u+u^2$ and $E_1^\sigma=1+u+u^2$ ($u=\sqrt5\cdot5^{-s}$), and $\tilde L_x=L_xE_1^\sigma/E_1$, $\tilde L_{x'}=L_{x'}E_1/E_1^\sigma$, $\tilde L_y=L_y(1+u^2+u^4)$, $\tilde L_z=L_z$. Its poles sit at ordinates $\pm(\pi/3+2\pi k)/\log5$ wherever $L_x\ne0$; the lowest is $0.6507$.

`[derived]` `[computed]` **Model III (A0 and A1 hold at every prime; A2 fails).** Let $K=\mathbb Q(\sqrt{13},\sqrt{17},\sqrt5)$, $\Gamma=C_2^3$, $\chi_d$ the even quadratic character of conductor $d$, and define an additive map $\Phi:R(A_5)\to R(\Gamma)$ by $\Phi(1)=1$ and

$$\Phi(x)=\chi_{13}+\chi_{65}+\chi_{85}+\chi_{1105}-\chi_5,\quad
\Phi(x')=\chi_{17}+\chi_{221}+\chi_5,\quad
\Phi(y)=\chi_{13}+\chi_{17}+\chi_{221}+\chi_5,\quad
\Phi(z)=\chi_{13}+\chi_{17}+\chi_{65}+\chi_{85}+\chi_{221}.$$

Put $\tilde L_\tau=L(s,\Phi(\tau))$. Then:
- degrees are $1,3,3,4,5$, no nontrivial image contains the trivial character, all characters are even, so gamma factors are $\Gamma_{\mathbb R}(s)^{\deg}$ (totally real signature) and root numbers are $+1$;
- the multiplicity of $\chi_5$ in $\Phi(\mu)$ is $\langle\Theta,\mu\rangle$, so **all 17 Hecke images are genuine characters**: products of Dirichlet $L$-functions, entire, with ERH under GRH for seven quadratic characters;
- at each of the 8 elements of $\Gamma$, $\chi_5(g)$ equals one of the four positive values, so the unramified factor of $\tilde L_x$ is an honest $\det(1-p^{-s}\operatorname{diag}(\pm1,\pm1,\pm1))^{-1}$; at the ramified primes $13,17,5$ the factors are $1$, $(1-17^{-s})^{-1}$, $(1+5^{-s})^{-1}$. The choice of roles needs $(13|17)=+1$; with roles $(5,13,17)$ the factor at 5 is not honest (negative control in the checker);
- $\tilde L_x=L(\chi_{13})L(\chi_{65})L(\chi_{85})L(\chi_{1105})/L(\chi_5)$ has conductor $13^3\,17^2\,5^2$ and integer coefficients;
- $L(s,\chi_5)$ has a simple zero at $s_0=\tfrac12+6.64845334472771\,i$ where the other six $L(s_0,\chi_d)$ have modulus $\ge0.377$ (mpmath, 25 digits). So $\tilde L_x$ has a **simple pole at $s_0$ with $|\mathrm{res}|=0.40640089$**, and the order vector of the model at $s_0$ is exactly $\Theta$: $(p,q,r,j)=(0,0,2,1)$ off the centre.

What Model III violates: $\|\Phi(x)\|^2=5$ and $\langle\Phi(x),\Phi(x')\rangle=-1$ instead of $1$ and $0$; $\Phi(x)^2\ne\Phi(1+x+z)$ at 5 of 8 elements; $\Phi(x')\ne\Phi(x)^\sigma$ (it is rational). The twist model $\tilde L_\tau=L_\tau\,L(s,\chi_D)^{\langle\Theta,\tau\rangle}$ is the same idea with wrong degrees $(2,4,5,5)$ and is superseded by Model III.

`[derived]` `[computed]` **Theorem 1.3 (orthonormal rigidity, A3).** Let $\Gamma$ be a finite group and $\Phi:R(A_5)\to R(\Gamma)$ a degree-preserving ring homomorphism with $\langle\Phi(\tau),1\rangle=\delta_{\tau,1}$. Then $\Phi$ is inflation along a surjection $\Gamma\to A_5$, up to the outer automorphism. *Proof.* A unital algebra map between class-function algebras is $\Phi(\tau)=\tau\circ\pi$ for a class map $\pi:\Gamma\to\mathrm{Cl}(A_5)$. The first moments say $\sum_C\nu(C)\tau(C)=\delta_{\tau,1}$ for the push-forward $\nu$ of the uniform measure; the character table is invertible, so $\nu$ is Haar. Then $\langle\tau\circ\pi,\tau'\circ\pi\rangle=\delta_{\tau\tau'}$, so each $\tau\circ\pi$ is $\pm$ irreducible; $|x\circ\pi|\le|x\circ\pi(1)|$ and the value 3 occurs, so $\pi(1)=1A$ and $x\circ\pi$ is a genuine irreducible character of degree 3. Its kernel is $\pi^{-1}(1A)$ of index 60. A group of order 60 with a faithful real irreducible character of degree 3 is $A_5$: otherwise the Sylow 5-subgroup is normal and acts by a non-real scalar (Clifford, orbit sizes divide 4). Since $x$ separates the five classes, $\pi$ is the class map of the quotient. $\square$ In $\mathrm{SL}_2(\mathbb F_5)$: of the 6 Haar-compatible class maps exactly 2 make $x\circ\pi$ a virtual character on every cyclic subgroup, the quotient map and its $5A\leftrightarrow5B$ twist. The analytic counterpart is M. R. Murty's theorem that Selberg's orthonormality conjecture implies Artin's conjecture (Bull. AMS 31, 1994) `[read, recalled]`.

`[derived]` `[computed]` **Theorem 1.4 (Galois-equivariant rigidity, abelian universes, A2).** Let $\Gamma$ be a finite **abelian** group and $\chi$ a real-valued virtual character of degree 3 such that (i) $\chi|_C$ is a genuine character for every cyclic $C\le\Gamma$; (ii) $\chi+\chi^{\tilde\sigma}$ is genuine for every $\tilde\sigma\in\operatorname{Gal}(\bar{\mathbb Q}/\mathbb Q)$ with $\tilde\sigma(\sqrt5)=-\sqrt5$. Then $\chi$ is genuine. Consequently **no abelian Artin universe carries a model satisfying A0, A1, A2 with a pole of $\tilde L_x$**: (i) is A1 at unramified primes and (ii) is A2 plus genuineness of $\Phi(P)$.

*Lemma A.* A virtual character $\theta$ of an abelian $p$-group $S$ that is genuine on every cyclic subgroup and has degree $M\le p-1$ is genuine. *Proof.* Twisting by a linear character, it suffices that $m(1)=|S|^{-1}\sum_s\theta(s)\ge0$. For a cyclic $C$ of order $p^k$, the sum of $\theta$ over the generators of $C$ is $p^kc_C-p^{k-1}c_{C^p}$ with $0\le c_C\le c_{C^p}\le M$ the trivial multiplicities, hence $\ge-p^{k-1}M$, i.e. at least $-M/(p-1)$ per generator. Summing, $m(1)\ge-\frac{M}{p-1}\cdot\frac{|S|-p}{|S|}>-1$. $\square$ The bound is sharp: on $C_p^2$ the character $\sum_{i=0}^{p}\eta_i-1$ (one $\eta_i$ on each line) has degree $p$, is genuine on cyclic subgroups, and is not genuine.

*Proof of Theorem 1.4.* Write $\Gamma=S\times E'$ with $S$ the Sylow 5-subgroup. *Step 1.* For cyclic $T\le S$ write $\chi|_{T\times E'}=\sum_{\beta\in\hat T}\beta\otimes\mu_\beta$. At $(t,e)$ with $t$ a generator, eigenvalues factor uniquely into a 5-power part and a prime-to-5 part, so (i) makes each $\mu_\beta$ genuine on cyclic subgroups of $E'$; in particular $\mu_\beta(1)\ge0$ and $\sum_\beta\mu_\beta(1)=3$. Realness gives $\mu_{\bar\beta}=\overline{\mu_\beta}$, and $\beta\ne\bar\beta$ for $\beta\ne1$, so $\mu_\beta(1)\le1$ there. A virtual character of degree 0 genuine on cyclic subgroups is 0; of degree 1 it has $|\mu(e)|=1$ everywhere, norm 1, and is a linear character. If instead $\mu_1(1)=3$, then $\chi|_{T\times E'}=1\otimes\mu_1$ has values in a cyclotomic field of conductor prime to 5, which is linearly disjoint from $E$; choosing $\tilde\sigma$ trivial on it, (ii) says $2\chi|_{T\times E'}$ is genuine. So $\chi|_{T\times E'}$ is genuine for every cyclic $T$. *Step 2.* Write $\chi=\sum_{\kappa\in\widehat{E'}}\theta_\kappa\otimes\kappa$. By Step 1 each $\theta_\kappa\in R(S)$ is genuine on cyclic subgroups, with degrees $M_\kappa\ge0$ summing to 3. Lemma A with $p=5$ and $M_\kappa\le3\le4$ makes every $\theta_\kappa$ genuine. $\square$

Checked exhaustively on $C_5\times C_2^2$ with coefficients in $[-2,3]$: 64 real degree-3 characters are genuine on all cyclic subgroups; 12 are not genuine, all rational; none of the 12 satisfies (ii). Lemma A is checked exhaustively for $p=3$ (54 954 candidates) and its sharpness for $p=2,3,5$.

`[derived]` `[computed]` **Theorem 1.5 (Galois-equivariant rigidity, all finite groups).** Let $\Gamma$ be **any** finite group and $\chi$ a virtual character of degree 3 with values in $E=\mathbb Q(\sqrt5)$ such that (i) $\chi|_C$ is genuine for every cyclic $C\le\Gamma$ and (ii) $\chi+\chi^\sigma$ is genuine. Then $\chi$ is genuine. Hence in every Artin universe a model satisfying A1 at unramified primes and A2 has $\tilde L_x=L(s,\rho)$ for an honest 3-dimensional representation $\rho$ of $\Gamma$. Such an $L$-function is known to be entire unless $\rho$ is icosahedral ($\rho(\Gamma)=A_5$ or $A_5\times\{\pm1\}$, or $\rho=\varepsilon\oplus\eta$ with $\eta(\Gamma)=\mathrm{SL}_2(\mathbb F_5)$). **Inside Artin universes A0–A2 have no countermodel for $(A_5,\chi_3)$ other than a true counterexample to Artin's conjecture.**

*Proof.* *Step 0.* Write $\chi=\sum n_\psi\psi$. Since $\chi$ is $E$-valued, $n$ is constant on $\operatorname{Gal}(\bar{\mathbb Q}/E)$-orbits, and (ii) says $n_\psi+n_{\tilde\sigma^{-1}\psi}\ge0$ for an extension $\tilde\sigma$ of $\sigma$. Put $\delta=\sum_{n_\psi<0}|n_\psi|\,\psi$ and let $\chi^+$ be the positive part. Then $\delta^\sigma\le\chi^+$ coefficientwise, so $\chi=\rho+\delta^\sigma-\delta$ with $\rho=\chi^+-\delta^\sigma$ genuine of degree 3, $E$-valued (hence real), and $\operatorname{supp}\delta$ disjoint from $\operatorname{supp}\rho\cup\operatorname{supp}\delta^\sigma$. Assume $\delta\ne0$ and put $D=\delta-\delta^\sigma$, so $D^\sigma=-D$ and $\chi=\rho-D$.

*Step 1 (local alternative).* Let $C=\langle g\rangle\cong C_{5^a}\times C_m$ with $5\nmid m$, and let $\tilde s$ square the $5$-power roots of unity and fix the $m$-th roots, so $\tilde s|_E=\sigma$ if $a\ge1$ (if $a=0$ then $D|_C=0$). Write $D|_C=\sum d_\mu\mu$ and $\rho|_C=\sum r_\mu\mu$. Then $d_{\beta^2\otimes\kappa}=-d_{\beta\otimes\kappa}$, and (i) gives $d_\mu\le r_\mu$ with $\sum r_\mu=3$. If $\beta$ has order $5^j$ and $d_{\beta\kappa}\ne0$, the signs alternate along an orbit of length $4\cdot5^{j-1}$, so $2\cdot5^{j-1}|d_{\beta\kappa}|\le3$: $j=1$, $|d|=1$, and there is one orbit. Hence either $D|_C=0$ or

$$D|_C=(\beta+\bar\beta-\beta^2-\bar\beta^2)\otimes\kappa,\qquad \rho|_C=(\beta+\bar\beta)\kappa+\mu_3,$$

with $\beta$ of order 5 and $\kappa^2=\mu_3^2=1$ because $\rho$ is real. So $D(g)\in\{0,\pm\sqrt5\}$; wherever $D(g)\ne0$ the matrix $\rho(g)$ has eigenvalues $\pm\zeta,\pm\bar\zeta,\pm1$ with $\zeta$ of order 5, and $D(g)=\rho(g)-\rho(g)^\sigma$. *At every Frobenius the model's local factor is that of $\rho$ or its $\zeta\leftrightarrow\zeta^2$ swap.*

*Step 2 (counting).* Let $\Omega=\{D\ne0\}$. Then $5|\Omega|/|\Gamma|=\langle D,D\rangle=2\langle\delta,\delta\rangle\ge2$, and $\Omega\subseteq\Omega_\rho:=\{g:\rho(g)\text{ has an eigenvalue of order 5 or 10}\}$.

*Step 3 (the three shapes of $\rho$).* (c) $\rho$ irreducible. It is real of odd degree, hence orthogonal, and $\rho(\Gamma)\subset O(3)$ is $A_4$, $S_4$ or $A_5$, possibly times $\pm1$; the density of $\Omega_\rho$ is $0$ or exactly $\tfrac25$. (b) $\rho=\varepsilon+\eta$ with $\eta$ irreducible of degree 2. Then $\eta(\Gamma)$ is dihedral, binary dihedral or binary polyhedral and the density of $\Omega_\rho$ is at most $\tfrac25$, with equality only for $D_5,D_{10},\mathrm{Dic}_5,\mathrm{SL}_2(\mathbb F_5)$. In both cases Step 2 forces $\Omega=\Omega_\rho$ and $\langle\delta,\delta\rangle=1$. Off $\Omega_\rho$ the values of $\rho$ are rational, so $D=\rho-\rho^\sigma$ identically and $\delta+\rho^\sigma=\delta^\sigma+\rho$. As $\delta\ne\delta^\sigma$, the irreducible $\delta$ is a constituent of $\rho$: contradiction. (a) $\rho$ is a sum of linear characters. Three real ones give $\Omega_\rho=\emptyset$. Otherwise $\rho=\varepsilon+\nu+\bar\nu$ with $\nu$ of order $N$; $E$-valuedness and $\Omega_\rho\ne\emptyset$ give $N\in\{5,10\}$, and $\Omega_\rho=\Gamma\setminus K$ has density $\tfrac45$, where $K=\ker\lambda$, $\lambda=\nu^6$ of order 5. So $\langle\delta,\delta\rangle\in\{1,2\}$. If it is 2, then $\Omega=\Omega_\rho$, $D=\nu+\bar\nu-\nu^\sigma-\bar\nu^\sigma$ and $\delta=\nu+\bar\nu$: contradiction. If it is 1, then $\delta|_K=\delta^\sigma|_K$. By Clifford theory $\delta|_K$ is irreducible (otherwise $\delta$ and $\delta^\sigma$ vanish off $K$ and $D=0$), so $\delta^\sigma=\delta\lambda^j$ with $j\not\equiv0$. Then $|\delta(g)|^2=5/|1-\lambda(g)^j|^2\in\{\tfrac{5+\sqrt5}2,\tfrac{5-\sqrt5}2\}$ on $\Omega$ and $\delta=0$ on $\Gamma\setminus(K\cup\Omega)$. With $n_1,n_2$ the numbers of elements of the two kinds, $\langle\delta,\delta\rangle=1$ and $n_1+n_2=\tfrac25|\Gamma|$ give $\tfrac{\sqrt5}2(n_1-n_2)=-\tfrac15|\Gamma|$, impossible for integers. $\square$

Checked (checker §R): the exact inputs of the proof (the densities, $|D|^2=5$, the norm equation), and a floating-point scan of **all** degree-3 integer combinations of irreducibles with coefficients in a box on 16 groups, among them $D_5$, $D_{10}$, $\mathrm{Dic}_5$, $D_5\times S_3$, $C_5\times S_3$, $A_5\times C_2$, $\mathrm{SL}_2(\mathbb F_5)$ and $A_6$. In total 686 non-genuine characters are genuine on every cyclic subgroup; none of them satisfies the hypotheses. Theorem 1.4 keeps a separate interest: it does not assume $E$-valuedness.

`[derived]` `[computed]` **Model IV (A0, A1 at every prime and A2 hold; the victim is rational).** Let $G=\mathrm{SL}_2(\mathbb F_3)$, $\chi_2$ its rational irreducible character of degree 2 and $w$ a cubic linear character. The character $\Theta_2=-\chi_2+\chi_2w+\chi_2\bar w$ has degree 2, takes the values $2,-2,0,2,-2$ on elements of order $1,2,4,3,6$, and pairs non-negatively with **all** monomial characters and all Dedekind quotients of $G$ (58 Hecke tests on 15 subgroups). An abelian model realises it on the field of Model III:

$$\tilde L_{\chi_2}=\frac{L(s,\chi_{65})\,L(s,\chi_{85})\,L(s,\chi_{1105})}{L(s,\chi_5)},\qquad \tilde L_{\chi_2w}=L(s,\chi_5)L(s,\nu),\qquad \tilde L_{\chi_2\bar w}=L(s,\chi_5)L(s,\bar\nu),$$

with $\nu$ an even cubic Dirichlet character and any genuine images of the right degrees for $w,\bar w$ and the 3-dimensional character. One of $\chi_{13}(p),\chi_{17}(p),\chi_{221}(p)$ is $+1$, so the factor of $\tilde L_{\chi_2}$ at every unramified prime is exactly $(1\mp p^{-s})^{-2}$; at $5,13,17$ it is $1$. The conductor is $1105^2$, the coefficients are integers, the gamma factor is $\Gamma_{\mathbb R}(s)^2$ and the root number is $+1$. The multiplicity of $\chi_5$ in the image of a monomial character $\mu$ is $\langle\Theta_2,\mu\rangle\ge0$, so every Hecke image is genuine. The model is Galois equivariant: $\chi_2$ and its image are rational, and the images of $\chi_2w,\chi_2\bar w$ are conjugate. $\tilde L_{\chi_2}$ has a simple pole at $\tfrac12+6.64845334\,i$ with $|\mathrm{res}|=0.26868185$. In reality $L(s,\chi_2)$ is entire by Langlands' tetrahedral theorem `[read, recalled]`. So that theorem is **not** a consequence of A0–A2. What the model violates is the second moment: $\|\Phi(\chi_2)\|^2=4$.

`[derived]` **Second-moment rigidity (uniform).** If an additive $\Phi:R(G)\to R(\Gamma)$ has $\|\Phi(\tau)\|^2=1$ and $\Phi(\tau)(1)>0$, then $\Phi(\tau)$ is an irreducible character, since a virtual character of norm 1 is $\pm$ an irreducible one. For coefficients the hypothesis reads $\sum_{p\le X}|a_\tau(p)|^2\log p\sim X$. Every true Artin system satisfies it unconditionally by Chebotarev; at the scale of divisor sums it is Astra's diagonal law $\sum_n|a(n)|^2w_n^2\sim CX$ [Astra L150–L156](front3_astra.md#L150-L156). Models III and IV have norms 5 and 4.

`[derived]` **Outcome of the formal test.**

| Axioms imposed | $(A_5,\chi_3)$ | general $(G,\rho)$ |
|---|---|---|
| A0 + A1 at every prime | countermodel: Model III | countermodels: Models III, IV |
| A0 + A2 + A1 at all primes but one | countermodel: Model I′ | countermodel of the same kind |
| A0 + A1 + A2 | none in any Artin universe (Theorem 1.5) | countermodel for rational $\rho$: Model IV |
| A1 + A3-diag | none | none (norm-one rigidity) |
| A3-tensor | none; $\Phi$ is inflation (Theorem 1.3) | none |

Models III and IV are of Artin type; Model I′ is not. No contradiction follows from the Brauer–Hecke identities, functional equations, root numbers, ERH and exact local factors. Galois conjugacy closes the gap for $\chi_3$ but not uniformly. The one input that every Artin-type countermodel violates and every $(G,\rho)$ has is the second moment; Model I′ shows that unitarity at every prime is needed beside it. Inside an Artin universe these are rigidity statements: they say that the model is a genuine Artin system, not that its $L$-function is entire.

`[read]` `[derived]` **Interaction with Booker's machinery.** Booker (Annals 158, 2003): a 2-dimensional $\rho$ over $\mathbb Q$ whose $L$-function has finitely many poles is automorphic [wiki 07 L45–L50](../../wiki/pages/07-artin-and-converse.md#L45-L50). With Gelbart–Jacquet: if $L(s,\rho_2)$ has finitely many poles then $L(s,x)$ is entire. Hochfilzer–Oliver (J. Number Theory 236, 2022, Thm 1.1) treat $\Lambda(s,\varphi)/\xi(s)$ for 3-dimensional $\varphi$, not the poles of $L(s,\varphi)$ itself; I found no "finitely many poles implies none" theorem for $L(s,x)$ directly. All three models are consistent with Booker's dichotomy: each has infinitely many zeros in its denominator, and every character twist of Model III again satisfies all twisted functional equations. So twisted functional equations for the Hecke members cannot detect the model; what Booker's argument uses beyond them is that the *two-dimensional* object has an Euler product of degree 2 at every prime, an A1-type input for $\rho_2$.

`[derived]` **Interaction with the Stepanov/Arakelov seesaw.** Astra's signed Gram pencil $Y_\xi=bI-\xi F_X$, its determinant ratio $G_X$ and the estimate $|S_{x,w}(X)-\tfrac{b}{4Q_X}G_X|=O(X^{1/3}\log^2X)$ use only finite order and unitarity of the stalk Frobenii [Astra L102–L126](front3_astra.md#L102-L126). They can be written verbatim for Model III, with stalks $\mathbb Z^{d_n}$ and diagonal sign matrices. There $S_{\tilde x,w}(X)$ contains the term $2\Re(\mathrm{res}\cdot W(s_0)X^{s_0})$ and is $\asymp\sqrt X$ on a sequence. **So any proof of Target-3A must use an input that fails for Model III.** By Theorems 1.3–1.5 the only candidates are Galois conjugacy (the $\sigma$-action that exchanges the $x$ and $x'$ stalk systems: Carbon's inert 2-cycle $V_x\to V_{x'}\to V_x$ and the $\sqrt5$-selector at split primes [Carbon L25](front3_carbon.md#L25)) or orthonormality (Astra's diagonal law, which is $\sim CX$ for $x$ and $\asymp X(\log X)^4$ for the model). Carbon's 2-cycle is therefore not only a technical necessity at inert primes: it is the one local structure that separates $A_5$ from the benchmark without invoking second moments. For a mechanism uniform in $(G,\rho)$ Model IV removes this candidate and leaves the second moment. `[read]` The November engine has a slot of that type: its abundance step is conditional on a Hilbert–Schmidt second moment, `isSpread_of_second_moment` [wiki 10 L43](../../wiki/pages/10-verified-building-blocks.md#L43).

## 2. Part 2 · Targets 3A and 3B: explicit two-leg maps, exact ratios, and what closes the gap

### 2.1 Fibre formula for every two-leg section map

`[read]` Carbon's objects: $\widetilde J_T=\bigoplus_{q=p^r\le e^T}L^2(\mathbb R)\otimes\mathbb C[A_5]e_{I_p}$, the two-leg operator $\mathcal D_T$, weights $w_q=\log p/p^{r/2}$, $B_\chi(T)=2\sum_qw_q\dim V_\chi^{I_p}$, and the identity $\mathcal W_\chi=\frac1{\chi(1)}\operatorname{Tr}(L(e_\chi)A^*A)+R_{\chi,T}$ [Carbon L183–L196](front3_carbon.md#L183-L196).

`[derived]` The normalised trace $\frac1{\chi(1)}\operatorname{Tr}(L(e_\chi)\,\cdot\,)$ is the trace over the multiplicity space $V=V_\chi$, so everything reduces to $d\times d$ matrices, $d=\chi(1)=3$. Write $e_q$ for the projector on $V^{I_p}$ and $F_q=\rho(\sigma_p^r)e_q$. All maps commute with translations, so they act fibrewise in the Fourier variable $\xi$:

$$D(\xi)=\iota-S(\xi),\qquad \iota a=(\sqrt{w_q}\,e_qa)_q,\qquad S(\xi)a=(\sqrt{w_q}\,q^{i\xi}F_qa)_q,$$
$$M:=\iota^*\iota=S^*S=\sum_qw_qe_q,\qquad \mathcal T(\xi):=\iota^*S=\sum_qw_qq^{i\xi}F_q,\qquad \|D(\xi)\|_{HS}^2=B_\chi(T)-2\Re\operatorname{Tr}\mathcal T(\xi).$$

A **transport** is a family $U=(U_q)$ of operators on $V^{I_p}$. It defines the explicit cross-prime two-leg section map
$$\mathrm{ev}^U_T:\ L^2(\mathbb R)\otimes\mathbb C[A_5]\to\widetilde J_T,\qquad (\mathrm{ev}^U_Ts)_q(u)=\sqrt{w_q}\,\bigl(s(u)-s(u+\log q)\,U_q\bigr)e_q ,$$
with fibre $E_U(\xi)=\iota-S_U(\xi)$. Carbon's single leg is $U=0$; the true operator is $U=F$.

**Theorem 2.1 (fibre formula).** For every packet $f$ and every transport $U$,
$$\frac1{\chi(1)}\operatorname{Tr}\bigl(L(e_\chi)\mathcal D_T(f)^*\Pi_{\rm bulk}\mathcal D_T(f)\bigr)=\frac1{2\pi}\int|\hat f(\xi)|^2\beta_U(\xi)\,d\xi,\qquad
\beta_U=\operatorname{Tr}\bigl[(E^*D)^*(E^*E)^{+}(E^*D)\bigr],$$
$$E^*E=M+M_U-\mathcal T_U-\mathcal T_U^*,\qquad E^*D=M+N-\mathcal T-\mathcal T_U^*,$$
with $M_U=\sum w_qU_q^*U_q$, $N=\sum w_qU_q^*F_q$, $\mathcal T_U=\sum w_qq^{i\xi}U_q$. *Proof.* The bulk is translation invariant with fibre $E_U(\xi)V$; orthogonal projection onto the range of $E$ is $E(E^*E)^+E^*$; the phases cancel in $S_U^*S$. $\square$ For $U=0$ this is Carbon's Proposition 3.2(3) [Carbon L218–L220](front3_carbon.md#L218-L220).

### 2.2 Exact bulk ratios

`[derived]` Let $m=\sum_qw_q\sim2e^{T/2}$. The Frobenius $\sigma_p$ is defined up to conjugacy; assume the chosen representatives are equidistributed in their classes. Then the matrix sums $\mathcal T,\mathcal T_U$ are $o(m)$ by Chebotarev unless the transport contains the trivial character, and $\beta_U/B_\chi(T)$ converges to the values below. For fixed representatives the matrices keep a non-scalar main term and the first five limits depend on the choice; the last row, Theorems 2.2 and 2.3 do not.

| Section map | Limit of the bulk ratio | Value |
|---|---|---|
| single leg, $U=0$ | $\tfrac12$ | $0.5$ |
| scalar coupling, $U=\theta F$ | $\dfrac{(1+\theta)^2}{2(1+\theta^2)}$, deficit $\dfrac{(1-\theta)^2}{2(1+\theta^2)}$ | $0.9$ at $\theta=\tfrac12$; $0$ at $\theta=-1$ |
| unitary transport, overlap $n=\lim N/m$ | $\dfrac1{4d}\operatorname{Tr}(1+n)^*(1+n)$ | |
| $5A\leftrightarrow5B$ exchanged ($U=\rho(\sigma^2)$ on 5-cycles) | $\ge\bigl(\tfrac{1+\nu}2\bigr)^2$ with $\nu=\tfrac23$ | $\tfrac{25}{36}=0.6944$ |
| Frobenius ignored ($U=1$) | $\tfrac14\,(1+O(1/|\xi|))$, and $0$ at $\xi=0$ | $0.25$ |
| exact two-leg, $U=F$ | $1-2\Re\operatorname{Tr}\mathcal T/B$ | $1$ |

For unitary transports $1-\text{ratio}=\frac1{4d}\bigl[\|1-n\|_{HS}^2+2(d-\operatorname{Tr}n^*n)\bigr]\ge0$, with equality iff $n=1$. Here $n$ is the average of $\rho(\sigma^{-1})$ over 5-cycles and of $1$ elsewhere, so $\nu=\tfrac13\operatorname{Tr}n=\frac{36}{60}+\frac{24}{60}\cdot\frac{\phi+\phi'}{2\cdot3}=\frac23$. Since $\operatorname{Tr}n=2$ whatever the representatives, Cauchy–Schwarz makes $25/36$ a lower bound, attained for scalar $n$. The $O(1/|\xi|)$ in the fifth row is the pole of $\zeta$ at $s=1$ seen by the trivial transport.

`[computed]` **On Astra's totally real quintic** (computed Frobenius classes; representatives spread over each class; plane-wave fibres; checker §H; rows up to $3\cdot10^4$ from the default run, $2\cdot10^5$ from `--deep`). At the ramified prime $f\equiv(t+12190)(t+16862)(t+4302)^3\bmod 41959$, so $I=D=C_3$ with Frobenius $+1$ on the axis, as in [Astra L203](front3_astra.md#L203).

| $e^T$ | $\xi$ | single | $\theta=\tfrac12$ | $\theta=-1$ | $5A\leftrightarrow5B$ | no Frobenius | exact | $B_{\chi_3}(T)$ | single-leg deficit | budget $T$ |
|---|---|---|---|---|---|---|---|---|---|---|
| $50$ | $0$ | 0.4252 | 0.7989 | 0.0240 | 0.5458 | 0 | 0.9031 | 69.9 | 33.4 | 3.91 |
| $3\cdot10^4$ | $0$ | 0.5077 | 0.8984 | 0.0192 | 0.6908 | 0 | 0.9966 | 2061.1 | 1007.7 | 10.31 |
| $3\cdot10^4$ | $5$ | 0.5042 | 0.9043 | 0.0003 | 0.6979 | 0.2348 | 1.0040 | 2061.1 | 1030.1 | 10.31 |
| $2\cdot10^5$ | $0$ | 0.5126 | 0.9029 | 0.0208 | 0.6975 | 0 | 1.0007 | 5350.6 | 2611.6 | 12.21 |
| $2\cdot10^5$ | $5$ | 0.5018 | 0.9017 | 0.0003 | 0.6995 | 0.2820 | 1.0016 | 5350.6 | 2674.4 | 12.21 |
| $2\cdot10^5$ | $14.134725$ | 0.5001 | 0.9000 | 0.0000 | 0.6981 | 0.2575 | 1.0000 | 5350.6 | 2675.0 | 12.21 |

The naive sections fall short by a fixed fraction of $B\sim12e^{T/2}$: at $e^T=2\cdot10^5$ the single-leg deficit is 2675 against a budget of order $T=12.2$. With one fixed representative per class the exchanged model gives $0.713$; the value is representative-dependent, as the formula predicts. Carbon's $0.516$ [Carbon L220](front3_carbon.md#L220) is the single-leg entry on a different field with a packet average.

### 2.3 What closes the gap from $\tfrac12$ to $1$

`[derived]` **Theorem 2.2 (transport rigidity).** Let $\delta_U(\xi)=\|D(\xi)\|^2-\beta_U(\xi)=\min_{C\in\operatorname{End}V}\|D(\xi)-E_U(\xi)C\|_{HS}^2$ be the reduced deficit.
1. If $U_q=F_q$ outside a set $\mathfrak B$ of prime powers and the $U_q$ are contractions, then $\delta_U(\xi)\le\sum_{q\in\mathfrak B}w_q\|F_q-U_q\|_{HS}^2\le4d\,w(\mathfrak B)$ for all $\xi$ (take $C=1$). So a bad set of $w$-mass $o(T)$ is free. In particular **all primes $p\le Y$ with $Y=o(T^2)$ are free**, since their mass is $(2+o(1))\sqrt Y$; at $e^T=2\cdot10^5$ the mass of $p\le T^2=149$ is $18.6$ against $2T=24.4$ `[computed]`.
2. Conversely, to first order in $w(\mathfrak B)/m$ and up to prime-sum cross terms, $\delta_U=\sum_{q\in\mathfrak B}w_q\|F_q-U_q\|_{HS}^2$. For transports valued in $\rho(A_5)$ each error is $\|\rho(\sigma)-\rho(\tau)\|_{HS}^2=2(3-x(\tau^{-1}\sigma))\ge6-2\phi=2.76$.

So the structure that closes the gap is exactly this: **the second leg must carry the true Frobenius element on $V^{I_p}$ at all prime powers outside $w$-mass $o(T)$**. Ramified primes, the primes $2,3,5$, and every prime up to $o((\log X)^2)$ can be ignored or handled crudely; nothing above that scale can. Coupling strength, class labels and the unit modulus of the transport each cost a fixed fraction of $e^{T/2}$ if wrong.

### 2.4 No-reduction theorem

`[derived]` **Theorem 2.3.** For every closed subspace $\mathcal B\subseteq\widetilde J_T$ (equivariant or not), $\|\Pi_{\mathcal B}\mathcal D_Tf\|^2\le\|\mathcal D_Tf\|^2=B_\chi(T)+\mathcal W_\chi(f)-A_\chi(f)$. Hence:
1. Target-3B for **any** bulk implies $\mathcal W_\chi(f_{T,\gamma_0})\ge A_\chi-o(T)\ge-o(T)$. (Carbon's one-sided ceiling $R_{\chi,T}\le\mathcal W_\chi$ [Carbon L214–L216](front3_carbon.md#L214-L216) is the same inequality.)
2. The tautological choice $S_T=L^2(\mathbb R)\otimes\mathbb C[A_5]$, $\mathrm{ev}_T=\mathcal D_T$ has reduced part $0$ and bulk ratio $1-2\Re\operatorname{Tr}\mathcal T/B$ (last column above). For it Target-3B reads $-2\Re\sum_qw_q\chi(F_q)k_f(\log q)\ge-o(T)$, which is $\mathcal W_\chi(f_T)\ge-o(T)$ itself.
3. Therefore Target-3B is solvable for some bulk iff it holds for the tautological bulk iff, under ERH, $\operatorname{ord}_{1/2+i\gamma_0}L(s,\chi)\ge0$.

So a 100% two-leg map exists and is explicit, and Target-3B [Carbon L263–L266](front3_carbon.md#L263-L266) is a **reformulation** of on-line positivity with zero slack, not a reduction. A smaller bulk only makes the inequality harder. A bulk becomes a reduction only if $\|\Pi_{\rm bulk}\mathcal D_Tf\|^2$ can be evaluated independently of the prime sum, as Riemann–Roch does for $H^0(\widetilde C,\mathcal O(D))$ in the function-field prototype [Carbon L174–L178](front3_carbon.md#L174-L178). No such index statement is available inside $\widetilde J_T$.

### 2.5 The noise floor

`[derived]` `[computed]` The Pythagorean decomposition of the prime side holds verbatim for an **arbitrary** assignment $p\mapsto\sigma_p\in A_5$: nothing in $\widetilde J_T$, $\mathcal D_T$ or $L(e_\chi)$ knows that $\sigma_p$ is a Frobenius. Take $\sigma_p$ independent and Haar distributed and $P_T=\sum_p\frac{\log p}{\sqrt p}\chi(\sigma_p)p^{-i\gamma_0}K(\log p/T)$. Then $\mathbb EP_T=0$ and, for $\gamma_0\ne0$,
$$\operatorname{Var}(2\Re P_T)=(2+o(1))\,T^2\int_0^1vK(v)^2\,dv\cdot\langle\chi,\chi\rangle .$$
For the triangle kernel the standard deviation is $T/\sqrt6=0.408\,T$, while one simple pole contributes exactly $c_\psi T=T$. **The $o(T)$ in Target-3B lies below the fluctuation of a random Frobenius sequence.** No statistical property of $(\sigma_p)$, Chebotarev equidistribution at any rate included, can prove it; the proof must use the reciprocity that ties different primes together. This complements Carbon's Proposition 3.2(2) [Carbon L217](front3_carbon.md#L217): there the bulk must couple distinct primes, here the Frobenius elements at distinct primes must be coupled by more than their distribution. For Target-3A I claim less: a random multiplicative model has $\mathbb E|S|^2\asymp X$, so no second-moment bound alone gives $o(\sqrt X)$, but typical values of such sums are known to fall slightly below $\sqrt X$ (Harper, for Steinhaus and Rademacher models; recalled), so randomness alone does not contradict the target there.

### 2.6 Target-3A: requirements on the external module

`[derived]` I did not construct $\mathcal A_N$. What is proved is the list of inputs any valid construction must consume:
1. **It must fail on Model III** (§1.3), whose stalks are $\mathbb Z^3$ with diagonal sign Frobenii and whose 17 Hecke images are entire. So it must use Galois conjugacy between the $x$ and $x'$ stalk systems or the second moment; for a mechanism uniform in $(G,\rho)$ Model IV leaves only the second moment. Local stalk structure, integrality over $\mathbb Z[\phi]$, finite-order elementary-divisor bounds and Hecke identities together are insufficient.
2. **It must fail on Models I and I′**, so it must use unitarity of the local factor at **every** prime, small ones included. A single non-unitary factor contributes weights $w_{q^k}|a(q^k)|=\log q$ at all $q^k\le e^T$, of total mass $T$. Once unitarity is granted, Theorem 2.2 says what may be discarded: the Frobenius class at primes of total $w$-mass $o(T)$.
3. **It must reject $\Xi$ as well as $\Theta$** (Theorem 1.1); the two differ in $\operatorname{ord}L(s,z)$.
4. **It must work in the totally real signature**; elsewhere the statement is a theorem (§1.1).
5. **Its error must be $o(\sqrt X)$ while $\mathbb E|S|^2\asymp X$ in a random model** (§2.5), which rules out every bound obtained by taking absolute values block by block, consistent with Astra's absolute-block obstruction [Astra L141–L148](front3_astra.md#L141-L148).

## 3. Part 3 · From the $15\times12$ inclusion to zero jets, and the automorphy connection

### 3.1 What a lift to jets is

`[derived]` Let $\operatorname{Jet}_{s_0}(F)=\mathcal O_{s_0}/(F)\cong\mathbb C[u]/u^{\operatorname{ord}F}$, $u=s-s_0$; multiplication by $u$ is the infinitesimal scaling flow. (H) at $s_0$ holds iff there is a $\mathbb C[u]$-linear injection $\operatorname{Jet}_{s_0}(R)\hookrightarrow\operatorname{Jet}_{s_0}(J)$.

**Proposition 3.1 (Heilbronn module).** For a Galois extension with group $G$ and a point $s_0\notin\{0,1\}$ the following are equivalent: (i) every Artin $L$-function of the extension is holomorphic at $s_0$; (ii) the Heilbronn character $\Theta_{s_0}=\sum_\tau\operatorname{ord}_{s_0}L(s,\tau)\,\tau$ is the character of a representation $\mathcal Z_{s_0}$; (iii) there is an additive functor from $\operatorname{Rep}(G)$ to finite-length $\mathbb C[u]$-modules whose length on every $\operatorname{Ind}_H^G\psi$ is $\operatorname{ord}_{s_0}L(s,\psi)$; (iv) $\operatorname{ord}_{s_0}L(M_1)\le\operatorname{ord}_{s_0}L(M_2)$ for every $G$-injection $M_1\hookrightarrow M_2$ of sums of monomial modules. *Proof.* Additive functors on a semisimple category are exact and determined by lengths $n_\tau\ge0$ on irreducibles; monomial characters span $R(G)\otimes\mathbb Q$, so $n_\tau=\operatorname{ord}L(s,\tau)$. For (iv)$\Rightarrow$(i) write $\tau=M_2-M_1$ by Brauer. $\square$ Astra's map $B:M_R\hookrightarrow M_J$ [Astra L34–L49](front3_astra.md#L34-L49) is one instance of (iv). So **the operator that lifts $V_R\hookrightarrow V_J$ to jets is the functor $\operatorname{Hom}_G(-,\mathcal Z_{s_0})$, and its existence is equivalent to Artin at $s_0$** for all finite $G$.

**Proposition 3.2 (cyclic-jet obstruction).** $\operatorname{End}_{\mathbb C[u]}(\mathbb C[u]/u^N)$ is commutative, so any group action on a cyclic jet module commuting with the flow factors through $G^{\rm ab}$; for $A_5$ it is trivial. A Heilbronn module needs at least $\sum_{\tau:\,n_\tau>0}\tau(1)$ Jordan blocks. The Tate/Connes–Meyer realization (recalled) of the zeros of $\zeta_L$ on $C_L^1$-invariant functions has one block per zero, and $\operatorname{Gal}(L/\mathbb Q)$ acts trivially on it because those functions depend only on the idelic norm. So the idele class group of $L$ sees $\operatorname{ord}\zeta_L=\sum\tau(1)n_\tau$ and nothing finer.

**Proposition 3.3 (local orientation obstruction).** For a Hecke character the $p$-local Tate zeta integrals span $L_p(s,\psi)\,\mathbb C[p^{s},p^{-s}]$. Since $R_p/J_p=\det(1-p^{-s}F\mid V_x^{I_p})$ is a polynomial, the local ideals satisfy $I_p(R)\subseteq I_p(J)$ at every prime, strictly whenever $V_x^{I_p}\ne0$. The global statement $R\mid J$ needs the opposite inclusion of global ideals. A factorizable transfer $\Psi=\otimes\Psi_p\mapsto\otimes T_p\Psi_p$ from $S(\mathbb A_{F_{15}})$ to $S(\mathbb A_{F_{12}})$ with $Z_J(\Psi,s)=Z_R(T\Psi,s)$ would need $I_p(J)\subseteq I_p(R)$ at every prime, in particular $J_p/R_p=L_p(s,x)\in\mathbb C[p^{\pm s}]$ at the unramified vector, which is false at every unramified prime. Hence **no factorizable transfer of Tate test functions proves (H)**; the transfer must be genuinely global. This is Carbon's Trap #3 (orientation) [Carbon L174](front3_carbon.md#L174) in exact form.

`[derived]` **The operator is the Mellin multiplier itself.** With $A_F=\sum_na_F(n)D_n$, $(D_ng)(X)=g(nX)$, one has $A_J=A_RA_x$ and $S_{x,w}(X)=(A_xw)(1/X)$. $L(s,x)$ is entire iff $A_x$ maps $C_c^\infty(\mathbb R_{>0})$ into Schwartz functions of the multiplicative group, iff the degree-12 Möbius sum $\sum_n\mu_R(n)\,G_J(n/X)$ is $O_A(X^{-A})$, where $\mu_R$ is the Dirichlet inverse of $R$ and $G_J=A_Jw$ has Mellin transform $W\cdot J$. Target-3A, the jet injection and (H) are one statement about one operator. In the last form: the Mertens-type sum for the quintic Hecke character $\lambda^2$ has no $X^{1/2}$ term when weighted by a function that vanishes on the zeros of $J$.

`[derived]` **Direct-sum warning for general $(G,\rho)$.** Brauer gives $L(s,\rho)=N/D$ with $N,D$ products. Jets of the product functions are cyclic and the order inequality suffices. If instead one uses the direct sum of the factors' jet modules, an injection needs the block-count condition for every size, which is stronger: $\mathbb C[u]/u^2$ does not embed in $\mathbb C[u]/u\oplus\mathbb C[u]/u$.

`[read, recalled]` **What supplies the operator.** If $x$ corresponds to a cuspidal $\pi$ on $\mathrm{GL}_3(\mathbb A_{\mathbb Q})$, Godement–Jacquet zeta integrals on $M_3(\mathbb A)$ against matrix coefficients of $\pi$ have greatest common divisor $L(s,\pi)$ and are entire. That is a matrix carrier with the right block count; Propositions 3.2 and 3.3 explain why two abelian carriers cannot be compared directly.

### 3.2 Which mechanism fits the unified framework

`[read]` The released statement quantifies over all number fields $K,L$ with $L/K$ Galois and all nontrivial irreducible $\rho$ [ArtinHolomorphy.lean L27–L51](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51). The tarball also contains ERH for every Dedekind zeta [ExtendedRiemannHypothesis.lean L8–L12](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) and Dedekind's conjecture [DedekindConjecture.lean L10–L21](../../statements_only/statements_only/DedekindConjecture.lean#L10-L21). A search of the tarball for `automorph`, `langlands`, `modular form` and `reciproc` returns nothing.

`[read, recalled]` `[derived]` **Dimension 3: automorphy is equivalent to holomorphy of twists.** By the $\mathrm{GL}_3$ converse theorem of Jacquet–Piatetski-Shapiro–Shalika (Annals 109, 1979), if $L(s,x\otimes\chi)$ is entire, bounded in vertical strips and satisfies its functional equation for all Dirichlet characters $\chi$, then $x$ is automorphic; the converse is Godement–Jacquet. Entire Artin $L$-functions are of finite order, so boundedness is automatic. Each twist is an Artin $L$-function for $A_5\times C_m$, and by Proposition 1.2 those groups add no Brauer–Hecke constraint. So any mechanism (a)–(c) that is uniform in $(K,\rho)$ proves automorphy in dimension $\le3$ as a corollary. In dimension $\ge4$ the known converse theorems need twists by non-Galois cusp forms, so holomorphy does not obviously give automorphy, and Brauer induction does not propagate automorphy outside solvable towers.

| Mechanism | Shape | ERH first? | Uniform in $(K,\rho)$? | Slack | Countermodels | Assessment |
|---|---|---|---|---|---|---|
| (a) Stepanov/Arakelov seesaw on $S_{\rho,w}(X)$ | integral Gram determinant, product formula, one constant | no | yes, verbatim (B08 is stated over number fields) | none: below the noise floor | must fail on I′, III, IV; stalks, Hecke identities, Galois conjugacy and the product formula do not suffice uniformly | same shape as `star_inequality`; its sign input must be the second moment |
| (b) two-leg Weil positivity | Hilbert-space Pythagoras | yes (sibling statement) | yes, on $\mathbb C[G]$ | none: Theorem 2.3 | the identity holds for every model and for random $\sigma_p$ | reformulation of on-line signs |
| (c) Hecke-jet injection | exact functor / divisibility | yes for packets | yes via Brauer and Proposition 3.1 | none | equivalent to the conclusion | needs a matrix carrier or an exact Deninger-type functor |
| (d) automorphy and converse theorems | $\mathrm{GL}_n$ zeta integrals | no | no: needs reciprocity for all $n$ | proves more | rejects all models | a theorem in the odd icosahedral case; open for even |

`[derived]` **Uniformity in $(G,\rho)$ decides the input.** A mechanism that proves the Lean statement for all $(G,\rho)$ must fail on Model IV, which satisfies A0–A2. So it cannot be driven by Hecke entireness, local stalks and Galois conjugacy alone. Carbon's 2-cycle and the $\sqrt5$ selector are formally sound for $(A_5,\chi_3)$ (Theorem 1.5) but they are not the uniform mechanism. The uniform candidates are the second moment, which every Artin system has unconditionally, and automorphy. `[read]` B07's abundance step is conditional on a Hilbert–Schmidt second moment [wiki 10 L43](../../wiki/pages/10-verified-building-blocks.md#L43), and the engine's inequality is one-sided and integral [wiki 10 L37–L47](../../wiki/pages/10-verified-building-blocks.md#L37-L47). `[inferred]` With no reciprocity statement in the tarball, the unified proof is most plausibly of type (a), with the second moment as its sign input and type (b) as its Hilbert-space shadow.

`[derived]` **Generalization to $(G,\rho)$.** Theorem 1.1 becomes a finite computation for each $G$: the monomial cone, its dual, and the Hilbert basis of obstruction characters. Proposition 1.2, Proposition 3.1, Theorems 2.1–2.3 and the noise floor hold verbatim for any $(G,\chi)$. Theorem 1.3 generalizes to: $\Phi$ sends $\operatorname{Irr}(G)$ bijectively to $\operatorname{Irr}(\Gamma/N)$ for a quotient with the same character table as $G$. Lemma A holds for every prime; Theorem 1.4 uses that $\mathbb Q(\rho)=\mathbb Q(\sqrt5)$ has conductor 5 and degree 3 is less than $5$. Theorem 1.5 uses that a primitive 5th root of unity has two conjugates over $E$ and that $3<4$; it has no analogue for rational $\rho$, as Model IV shows. Second-moment rigidity holds for every $(G,\rho)$. Artin over $\mathbb Q$ for all groups gives the statement over every $K$ by induction to the Galois closure over $\mathbb Q$.

## 4. Part 4 · Verification

`[computed]` [front3_fable_check.py](../checks/front3_fable_check.py), 1 499 lines. The exact sections use Python integers, fractions, exact $\mathbb Q(\sqrt5)$ arithmetic and SymPy. §G uses mpmath. Floating point occurs only in §H and in the scan of §R (numpy). The system `python3` on this host (3.15.2) has no SymPy; the script then exits 2 with a message. Verified environment: `python3` (Python 3.12.12, SymPy 1.14.0, mpmath 1.3.0, numpy 2.5.5).

```
PY=python3
$PY -B attacks/checks/front3_fable_check.py                 # exit 0, "ALL CHECKS PASSED in 15.1s"
$PY -B attacks/checks/front3_fable_check.py --skip-numeric  # exit 0, exact sections only, 1.1s
$PY -B attacks/checks/front3_fable_check.py --deep          # exit 0, primes to 2*10^5, 16 groups in the scan, 26.1s
```

| Section | Asserts |
|---|---|
| A [L283](../checks/front3_fable_check.py#L283) | $A_5$ from even permutations, 59 subgroups, orthonormal table, all Frobenius–Schur indicators $+1$, perfectness |
| B [L352](../checks/front3_fable_check.py#L352) | 17 monomial characters; 7 facets and 9 rays of the order cone; Hilbert basis on 1055 points; relation rank 12 with Smith invariants 1; minimal denominator degree 10, unique; the Dedekind generator leaves 7 rays; rational pairing $=c,d$ |
| C [L522](../checks/front3_fable_check.py#L522) | gamma exponents in both signatures against $(r_1+r_2,r_2)$ on all 59 fixed fields; the free sign $\varepsilon$; central configurations $\Theta+y$, $\Xi+z$, $2\Theta$, $2\Xi$; $\operatorname{Sym}^2x=1+z$ |
| D [L623](../checks/front3_fable_check.py#L623) | Model I identities; Model III: degrees, 17/17 genuine images, honest factors at 8 elements and 3 ramified primes, negative control, norms, tensor failure, order vector $\Theta$, conductor; inflation blindness on $\mathrm{SL}_2(\mathbb F_5)$ and $A_5\times C_2$; class-map count 6 to 2 |
| D′ [L803](../checks/front3_fable_check.py#L803) | Model I′; Lemma A sharpness ($p=2,3,5$) and exhaustive check ($p=3$); Theorem 1.4 on $C_5\times C_2^2$ (64 / 12 / 0) |
| E [L901](../checks/front3_fable_check.py#L901) | coupling curve, overlap identity, $\nu=\tfrac23\Rightarrow\tfrac{25}{36}$, $\nu=0\Rightarrow\tfrac14$, noise constant $\tfrac1{12}$ |
| Model IV [L1275](../checks/front3_fable_check.py#L1275) | $\mathrm{SL}_2(\mathbb F_3)$: 58 Hecke tests and all Dedekind quotients for $\Theta_2$; $\langle\Theta_2,\chi_2\rangle=-1$; honest factors of the abelian model at 8 patterns and at $5,13,17$; conductor $1105^2$; norm 4 |
| R exact [L1316](../checks/front3_fable_check.py#L1316) | densities of elements of order 5 or 10 ($\tfrac25$ in six groups, $\le\tfrac25$ in all dihedral and dicyclic groups up to index 60, cyclic groups); order 20 is not $E$-valued; $\lvert D\rvert^2=5$; the norm equation |
| G [L1034](../checks/front3_fable_check.py#L1034) | simple zero of $L(s,\chi_5)$ at $\tfrac12+6.64845334472771i$; other six factors $\ge0.377$; residues $0.40640089$ (Model III) and $0.26868185$ (Model IV) |
| H [L1117](../checks/front3_fable_check.py#L1117) | Frobenius classes of Astra's quintic (the six labels of Astra, densities, the factorisation at $41959$), rotation representation, fibre ratios against the limits of §2.2, Pythagoras, deficits against $40\,T$, $w$-mass of $p\le T^2$ |
| R scan [L1439](../checks/front3_fable_check.py#L1439) | numerical character tables from the class algebra (orthonormality to $10^{-7}$); Theorem 1.5 on 13 groups (16 with `--deep`): no counterexample; hypothesis (ii) is needed on $C_2^3$ |

Scan output, per group: degree-3 candidates / cyclic-genuine real non-genuine / all hypotheses / counterexamples. $C_2^3$: 133288/392/120/0. $D_5$: 92/4/8/0. $D_{10}$: 79596/60/36/0. $\mathrm{Dic}_5$: 79596/4/14/0. $F_{20}$: 324/0/6/0. $D_{15}$: 369702/14/10/0. $C_3\times D_5$: 684186/4/10/0. $D_5\times S_3$: 461152/84/40/0. $A_5$: 211/9/3/0. $S_5$: 5088/20/4/0. $A_5\times C_2$: 1009462/40/8/0. $\mathrm{SL}_2(\mathbb F_5)$: 173530/13/5/0. $\mathrm{SL}_2(\mathbb F_3)$: 12129/2/4/0. With `--deep`: $C_5\times S_3$: 1018350/0/10/0. $\mathrm{Dic}_5\times C_2$: 2791496/32/44/0. $A_6$: 2824/8/1/0. Coefficient boxes are $[-2,3]$ for at most 10 classes, $[-1,2]$ for 11 or 12, $[-1,1]$ beyond.

**Not done.** No numerical functional-equation test of $L(s,x)$ on Astra's field was run; $W=+1$, the conductor $41959^2$ and $\Gamma_{\mathbb R}(s)^3$ rest on Fröhlich–Queyrut and Astra's local computation. The inertia group of $x^5+20x+16$ at 2 is unresolved. Theorem 1.5 is proved by hand; the machine check is the scan above on small groups, in floating point, not a formal proof. Model IV's images of $w,\bar w$ and the 3-dimensional character were not instantiated, since any genuine choice works. Cited from memory and not re-fetched: the JPSS and Cogdell–Piatetski-Shapiro converse theorems, Godement–Jacquet, Langlands' tetrahedral theorem, Murty's theorem, Harper's theorem, and the Connes–Meyer realization. Booker and Hochfilzer–Oliver were checked against the sources. No Target-3A module $\mathcal A_N$ was constructed.

## 5. The exact Wave 2 relay target

`[derived]` **What Wave 1B settles.** The formal-model question is closed for A0–A2: for $(A_5,\chi_3)$ there is no Artin-type countermodel (Theorem 1.5), and for the uniform statement there is one (Model IV). Target-3B is a reformulation (Theorem 2.3), and (H) as a jet injection is equivalent to its conclusion (Proposition 3.1). What remains is one inequality with one admissible input.

`[conjecture]` **Target-3C (second-moment seesaw).** *Let $F(s)=\sum a(n)n^{-s}=N(s)/D(s)$ with $N,D$ products of Hecke $L$-functions. Assume $F$ has an Euler product of degree $d$ with unitary local factors at every prime, prime first moment $\sum_{p\le X}a(p)\log p=o(X)$ and prime second moment $\sum_{p\le X}|a(p)|^2\log p=(1+o(1))X$. Prove, for B08's weight $w$,*

$$S_{F,w}(X)=\sum_n a(n)\,w(n/X)=o(\sqrt X).$$

*First instance: $F=L(s,\chi_3)=J/R$ on Astra's totally real quintic field, with $d=3$ and conductor $41959^2$.*

Why this is the next step.
- It is Carbon's Target-3A [Carbon L259–L261](front3_carbon.md#L259-L261) with the admissible input named. All hypotheses hold unconditionally for every nontrivial irreducible Artin character (Brauer, the local factors, Chebotarev). The statement is therefore uniform in $(K,\rho)$, and by B08 it gives holomorphy on $\Re s\ge\tfrac12$, hence everywhere by the functional equation.
- Every hypothesis is necessary. Without unitarity at one prime: Model I′. Without the second moment: Models III and IV, with prime second moments 5 and 4.
- In any universe with unique factorisation and orthogonality the statement is the norm-one rigidity of §1.3: an Artin universe; the automorphic universe, by Rankin–Selberg theory; the Selberg class under Conjecture B, where it is Murty's theorem `[read, recalled]`. The content of Target-3C is to prove it for a ratio of Hecke $L$-functions of two different non-solvable fields, where no common universe is known. The engine has the matching slot, `isSpread_of_second_moment`.
- Constraints already proved here. Zero slack: a pole gives $\asymp\sqrt X$, and $\mathbb E|S|^2\asymp X$ in a random model. Primes up to $o((\log X)^2)$ may be treated crudely and no others (Theorem 2.2). No bound through absolute values of blocks [Astra L141–L148](front3_astra.md#L141-L148). At $s=\tfrac12$ prime squares must be kept (§1.1).

Benchmarks, to be run before any further work on a candidate inequality:

| Benchmark | Satisfies | Violates | Pole of the victim |
|---|---|---|---|
| Model I′ ($q=5$) | A0, A2, second moment | unitarity at 5 | ordinates $\pm(\pi/3+2\pi k)/\log5$, lowest $0.6507$ |
| Model III ($C_2^3$) | A0, A1 | A2, second moment (5) | $\tfrac12+6.64845334472771\,i$, $\lvert\mathrm{res}\rvert=0.40640089$, order vector $\Theta$ |
| Model IV ($\mathrm{SL}_2(\mathbb F_3)$ shape) | A0, A1, A2 | second moment (4) | the same point, $\lvert\mathrm{res}\rvert=0.26868185$ |

A candidate proof must fail on all three, must work on a totally real field, and must reject both $\Theta$ and $\Xi$. For Models III and IV the predicted violation is $|S_{F,w}(X)|\approx2\,|\mathrm{res}\cdot W(s_0)|\sqrt X$ along a sequence of $X$.
