# Front 3 · Degree-12 Hecke jets inside degree-15 Hecke jets

[derived] Fix an arbitrary Galois extension $L/\mathbb Q$ with group $G=A_5$, a labeling of the two order-five classes, and the corresponding rotation character $x=\chi_3$. The single comparison uses two ordinary, entire finite-order Hecke functions. Let $J$ come from a nontrivial quadratic character of a Klein four subgroup and $R$ from the quintic character $\lambda^2$ specified below. Artin formalism gives $L(s,x)=J(s)/R(s)$. At each relevant $s_0$ the question is

\[
                 \operatorname{ord}_{s_0}R\ \le\ \operatorname{ord}_{s_0}J
         \quad\Longleftrightarrow\quad
                 \operatorname{ord}_{s_0}R\ \le\ \operatorname{ord}_{s_0}P+\operatorname{ord}_{s_0}Q.                 \tag{H}
\]

[derived] The second form follows from the independent identity $J^2=PQR$. Every simple zero of $R$ is automatically covered. Under ERH localization only multiple critical-line zeros of this one degree-12 Hecke function can obstruct the estimate. Below, an actual reduced jet quotient measures the deficit exactly, and an integral Gram comparison acts directly on the divisor stalks. The remaining assertion is (H).

## 1. Four induced characters and a coefficient-level inclusion

[derived] Let $U=\langle a\rangle\simeq C_5$, $D=N_G(U)\simeq D_{10}$ of order ten, and $E=\mathbb Q(\sqrt5)$. Choose $\lambda(a)=e^{2\pi i/5}$ so $x|_U=1+\lambda+\bar\lambda$, and let $\epsilon$ be the quadratic character of $D/U$. Write $x'=\chi_{3'}$, $y=\chi_4$, $z=\chi_5$. Frobenius reciprocity gives

| Hecke function | Base field and character | Induced $A_5$ character |
|---|---|---|
| $P$ | $L^D$, $\epsilon$ | $x+x'$ |
| $Q$ | $L^U$, $\lambda$ | $x+y+z$ |
| $R$ | $L^U$, $\lambda^2$ | $x'+y+z$ |
| $J$ | $L^K$, any nontrivial $\kappa$ of $K\simeq V_4$ | $x+x'+y+z$ |

[derived] On $U$, $x'$ has weights $0,2,-2$, $y$ has the four nonzero weights and $z$ all five. On $D$ the axis in each three carries $\epsilon$, since a normalizer reflection reverses it. These two threes exhaust the induced degree six. Thus $2x=\operatorname{Ind}_D^G\epsilon+\operatorname{Ind}_U^G\lambda-\operatorname{Ind}_U^G\lambda^2$. Class field theory and Artin formalism make (H) equivalent to holomorphy at the point, since $2\operatorname{ord}L(s,x)=p+q-r$ with $p,q,r$ the orders of $P,Q,R$. Requiring holomorphy for both $x$ and its conjugate $x'$ gives the joint criterion $\lvert q-r\rvert\le p$. Parity $p+q-r\in2\mathbb Z$ follows from Brauer meromorphy of $L(s,x)$. The identities also hold for completed functions with compatible inductive normalization, up to nowhere-vanishing normalization factors. In particular, every simple zero of $R$ is automatically covered. A pole requires $r\ge2$, and a double zero can fail only when $p=q=0$.

[derived] At a nontrivial involution $b\in K$, $x(b),x'(b),y(b),z(b)=-1,-1,0,1$. The multiplicity of $\kappa$ in any restricted class character $\tau$ is $(\tau(1)-\tau(b))/4$. This proves the last row and $J/R=L(s,x)$, $J/Q=L(s,x')$, $J^2=PQR$. The extensions $L^{\ker\kappa}/L^K$ and $L/L^U$ have groups $C_2$ and $C_5$. The base fields have degrees $15$ and $12$. This is the smallest denominator degree for a quotient of **two individual Hecke functions induced from linear characters of subgroups of this $A_5$**. Its available subgroup indices are $1,5,6,10,12,15,20,30,60$, and $12,15$ is the first pair differing by three. This minimality has the stated single-factor scope.

[derived] At the synthetic order character $\Theta=-x+x'+y$ the effective Hecke orders are $(p,q,r,j)=(0,0,2,1)$. The deficit is one in $J/R$, two in its squared presentation. On the full group the $x$ convolution eigenvalue is $60(-1)/3=-20$, so its unnormalized quadratic form on the character vector is $-20\cdot60=-1200$. The maximal restrictions are $1+\tau_3$ on $A_4$, twice the $\lambda^2$ doublet on $D_{10}$, and $1+\mathrm{sgn}+\mathrm{std}$ on $S_3$. Thus each restriction is effective. This tests a proposed proof without presuming $\Theta$ occurs at an actual zero.

[read] Source contracts are [B07–B09](../../wiki/pages/10-verified-building-blocks.md#b07-november-grh-engine-primitives), [Attack 3](../../wiki/pages/11-spec-tests-and-proof-attacks.md#3-a-one-weight-stepanov-estimate-for-artin-coefficients), [Attack 5](../../wiki/pages/11-spec-tests-and-proof-attacks.md#5-a-reduced-equivariant-index-on-the-critical-line) and the [released Artin normalization](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51). The direct weight and the packet test below use separate scales $X$ and $T$.

### An integral \(15\times12\) map and two unavoidable saturation failures

[derived] Work over $\mathcal O'=\mathbb Z[\zeta_5]$ in the standard monomial coset lattices $M_R=\operatorname{Ind}_U^G\lambda^2$, $M_J=\operatorname{Ind}_K^G\kappa$. Label the five letters by $\mathbb Z/5$, let $a(i)=i+1$, choose $K$ the Klein four fixing $0$ and $c(i)=-i$. Choose $\ker\kappa=\{1,c\}$. In the orthonormal coset bases use the single orbit

\[
  B=\sum_{g\in G}(\pi_J(g)e_K)(\pi_R(g)e_U)^* .
\]

[derived] The stabilizer of the ordered pair of cosets is $K\cap U=1$, so $B$ has 60 nonzero root-of-unity entries, four in every row and five in every column. It is $G$-equivariant. In each common irreducible $\tau=x',y,z$ its Gram eigenvalue is

\[
 b_\tau=20\,\operatorname{Tr}(P_{K,\kappa}^\tau P_{U,\lambda^2}^\tau)
       =\sum_{h\in K,u\in U}\kappa(h)\overline{\lambda^2(u)}\,\tau(hu).
\]

[derived] Indeed Schur averaging the rank-one map multiplies the overlap of the normalized $K$- and $U$-eigenlines by $60/\sqrt{15\cdot12}$. The coset basis vector has squared projection $\dim(\tau)/[G:H]$ into each multiplicity-one summand by transitivity. Squaring the overlap gives the stated factor $20$.

[computed] The eigenvalues in that order are $10,5,2$. Thus $B$ has rank 12, singular values $\sqrt{10},\sqrt5,\sqrt2$ with multiplicities $3,4,5$, and $\det(B^*B)=2^8 5^7=20\,000\,000$. Restricting scalars on the **rectangular map** gives the integer Smith factors $1^{36},2^4,10^8$. Consequently the actual carrying index in its saturation is $2^{12}5^8$, with zero loss at $3$. This index and the Gram determinant measure different things. The saturated quotient $M_J/(\operatorname{im}B)^{\rm sat}$ is a rank-three integral coefficient lattice over $\mathcal O'$ with generic character $x$. The group action commutes with $B$, so over characteristic zero inertia invariants are exact, including at the ramified primes of the number field. This explicitly realizes the local Euler factor identity. A map on the corresponding Hecke **zero** jets still has to be proved.

[derived] There is **no saturated equivariant inclusion** between these two standard monomial lattices at either residual characteristic $5$ or $2$, even allowing a different intertwiner. At $5$, $\lambda^2$ reduces to $1$. The source permutation module has a nonzero $G$-fixed vector, but the target has none by Frobenius reciprocity since $\kappa$ stays nontrivial. Thus reduction cannot be injective.

[derived] At $2$ work over a splitting residue field $k$. The source is projective, being induced from the odd-order $U$. Finite group algebras are self-injective, so any injection of this projective module splits. On $K$, the source restricts to $k[K]^3$ (three free coset orbits) and the target to $k[K]^3\oplus k^3$. Indeed $\kappa$ reduces to $1$, $N_G(K)/K$ gives three fixed cosets, and distinct Klein fours have trivial intersection. Krull–Schmidt cancellation forces a three-dimensional complement to restrict trivially to $K$. Its kernel then contains the normal closure $G$ of $K$, so it is trivial as a $G$-action. But its trace at a three-cycle would be $3=1$ in $k$, whereas $\operatorname{Tr}\pi_J(g)-\operatorname{Tr}\pi_R(g)=x(g)=0$. This contradiction proves the obstruction. It applies to these specified source and target lattices. Saturating the image incurs the index recorded above. In particular neither the rational inclusion nor integral changes of coset bases supply (H).

[derived] [computed] The sharp residual ranks over arbitrary splitting residue fields are **9 at 2** and **11 at 5**. Indeed, each simultaneous orbit in $G/K\times G/U$ has trivial stabilizer, so equivariant matrices have one free parameter per orbit, in any characteristic. At $2$ right multiplication on the row cosets by $N(K)/K=C_3$ is defined because $\kappa$ reduces to $1$. It permutes the three orbits transitively because the three cosets of $K$ in $N(K)$ give distinct representatives modulo $U$, using $N(K)\cap U=1$. Thus every intertwiner is a linear combination of row translates of $B$, hence factors as $A B$. The integral Smith form gives rank $36/4=9$ for $B$ since $2$ is inert of degree four in $\mathbb Q(\zeta_5)$. At $5$ the fixed-vector obstruction gives the upper bound $11$ over every extension field. Of the 31 projective maps over $\mathbb F_5$, exactly 20 attain it.

[derived] [computed] Every full-rank integral map between these monomial lattices consequently has rational saturation index divisible by $2^{12}\cdot5$. Both local lower bounds can be attained **in one map**, with zero cost at $3$. Replace $B$ by $B+\zeta_5 B_1$, where $B_1$ uses the seed pair $(e_K,e_{\sigma U})$ for the permutation with images $(0,1,3,4,2)$. The row Hermite form gives the exact index $2^{12}\cdot5\cdot41^4$. The new cost at $41$ is real. The original single orbit has support of its index only at $2,5$. These computations establish simultaneous optimality at $2,3,5$ for the specified lattices, without a global-minimum claim at other primes.

## 2. An actual reduced section-to-jets quotient

[derived] Assume ERH localization for the packet argument. The completed $P,Q,R,J$ have finite-order entire continuations and locally finite effective zero divisors. At $s_\gamma=1/2+i\gamma$ put $n_\gamma=\operatorname{ord}_{s_\gamma}J$, $d_\gamma=\operatorname{ord}_{s_\gamma}R$. For a finite window $|\gamma|\le Y$ form monic polynomials

\[
 N_Y(t)=\prod_\gamma(t-\gamma)^{n_\gamma},\qquad
 D_Y(t)=\prod_\gamma(t-\gamma)^{d_\gamma},\qquad H_Y=\gcd(N_Y,D_Y).
\]

[derived] For a monic $A$ put $J_A=\mathbb C[t]/A$, with $J_1=0$. Sections of $\mathcal O(\deg H_Y-1)$ on $\mathbb P^1$, expressed in the finite affine coordinate, represent $J_{H_Y}$. Multiplication by $N_Y/H_Y$ followed by restriction to the jets $J_{N_Y}$ is injective. The same source maps injectively to $J_{D_Y}$ by multiplication by $D_Y/H_Y$. These are globally defined polynomial maps. For example the kernel of the first consists precisely of sections divisible by $H_Y$, hence is zero in the stated degree. Tensor both maps with the actual $V_x$ and use trivial $G$-action on the polynomial coordinate. Thus

\[
 C_Y=V_x\otimes J_{N_Y},\quad B_Y^{\rm bulk}=\operatorname{im}\!\left(
 V_x\otimes J_{H_Y}\xrightarrow{\,N_Y/H_Y\,} C_Y\right),\quad
 C_Y^{\rm red}=C_Y/B_Y^{\rm bulk}.
\]

[derived] Let $D_Y^{\rm red}$ denote the corresponding quotient on the denominator side (the space is distinct from the polynomial $D_Y$). At $\gamma$ the two reduced multiplicities are $(n_\gamma-d_\gamma)_+$ and $(d_\gamma-n_\gamma)_+$. This is optimal among common frequency-preserving jet submodules by the smaller local length bound. Their difference is exactly $\operatorname{ord}_{s_\gamma}L(s,x)$. The entire denominator jet module embeds in the numerator one, as a $\mathbb C[t]$-module, precisely when $D_Y\mid N_Y$. A bare vector-space embedding comparing only total dimensions could move a zero to a different ordinate. Galois-equivariance acts on the $V_x$ factor, and frequency preservation is an additional essential condition. This spectral interpolation model uses independently defined Hecke functions. The arithmetic inclusion from divisor data is open.

[derived] Give the distinct primary summands orthogonal metrics and average on $V_x$. For $f_{T,\gamma_0}(v)=T^{-1/2}\eta(v/T)e^{-i\gamma_0v}$, with real $\eta\in C_c^\infty$, $\|\eta\|_2=1$ and $c_\eta=|\int\eta|^2>0$, multiply each summand by $\widehat f(\gamma)$. This operator preserves the image of both inclusions and descends. With Fourier sign $+i\gamma v$, $|\widehat f(\gamma)|^2=T|\widehat\eta(T(\gamma-\gamma_0))|^2$. Write $Z_\pm(f)=\operatorname{Tr}(e_x A_\pm^*A_\pm)/3$ on the two actual reduced modules. Set $Y=T+|\gamma_0|+1$. The corrected Weil form satisfies

\[
 \mathcal W_x(f)=Z_+(f)-Z_-(f)+o(T),\qquad
 \lim_{T\to\infty}\frac{Z_-(f)}{T}
   =c_\eta\,(d_{\gamma_0}-n_{\gamma_0})_+ .
\]

[derived] The omitted tail is bounded by the sum of the nonnegative Hecke zero counts against a Schwartz function. The fixed-field $O(Y\log(2Y))$ count and local discreteness give both formulas by dominated convergence after division by $T$. For a fixed finite window the truncated trace identity has zero error. Consequently an $o(T)$ negative remainder on every fixed packet is **equivalent** to (H). At $\Theta$ take $N=t,D=t^2$. The common bulk has length one, the positive quotient length zero, and the negative quotient length one. At its isolated ordinate the negative copy of $x$ costs exactly $Tc_\eta$. This recovers the full-group failure even though each Hecke divisor is separately effective. The packet comparison here is for each fixed center and profile.

[derived] There is also a direct implication back to Attack 3. Brauer meromorphy and B08 give $S_{x,w}=o(\sqrt X)\Rightarrow$ no closed-right-half-plane poles from $1/2$ onward, including any order at its boundary. The functional equation for the self-dual three and the reciprocal gamma factors exclude the remaining poles. Conversely, an entire $L(s,x)$ has finite order by its Brauer presentation (quotient of finite-order functions with removable poles). Absolute convergence on the right, the functional equation and Stirling on the left, and Phragmén–Lindelöf in between give polynomial growth on every fixed vertical strip. Moving the inverse Mellin integral for the compact smooth $w$ to $\Re s=-A$ gives $S_{x,w}(X)=O_{L,w,A}(X^{-A})$ for each fixed $A>0$. Thus, with ERH localization, (H) and the one-weight estimate are equivalent in this benchmark. No simplicity assumption enters the equivalence.

[derived] The direct pole rejection also has a quantitative normalization. If a hypothetical simple pole at $s_0=1/2+i\gamma_0$ has residue $c\ne0$, then $\limsup_{X\to\infty}|S_{x,w}(X)|/\sqrt X\ge|cW(s_0)|>0$. In fact a finite limsup $M$ permits the absolutely convergent Mellin continuation for $\Re s>1/2$, and $\limsup_{\delta\downarrow0}\delta|W(s_0+\delta)L(s_0+\delta)|\le M$ by bounding the integral tail. A higher-order pole forces infinite limsup. At $\gamma_0=0$, Jensen gives $W(1/2)\ge e^{1/4}$ since the log-weight distribution has mean $1/2$. Therefore a hypothetical $\Theta$ order fails the direct test even at simple-pole strength, with the residue-dependent gap above.

## 3. Integral local systems and projector costs

[derived] Use the real rotation representation over $E=\mathbb Q(\sqrt5)$, for instance the action on the $E$-coordinates of an icosahedron with vertices $(0,\pm1,\pm\phi)$ and cyclic coordinate permutations, $\phi=(1+\sqrt5)/2$. The entries lie in $E$ since a rotation is determined by the images of three independent vertices. Take the sum of the translates of any full $\mathcal O_E$-lattice to obtain a stable lattice $\Lambda$. For each prime $v$ choose a prime of $L$ above it, with inertia $I_v$, and a Frobenius lift $F_v\in N_G(I_v)$. Use the saturated lattice $\Lambda^{I_v}=\bigcap_{h\in I_v}\ker(h-1)$ first, then its symmetric powers. For $n=\prod v^j$ take their tensor product $M_n$ over $\mathcal O_E$ and $F_n=\bigotimes\operatorname{Sym}^j(F_v|_{\Lambda^{I_v}})$. These prime-local actions on separate fibres require no globally commuting arithmetic Frobenius endomorphisms. Changing primes or lifts preserves the characteristic polynomials. The trace of $F_n$ is the coefficient of $L$ itself.

[derived] A nontrivial cyclic rotation subgroup fixes its one axis. If inertia is noncyclic it fixes zero, since a finite group fixing a vector in $\mathrm{SO}(3)$ is cyclic. Frobenius on a fixed axis is $\pm1$. Thus the ramified reciprocal factors are $(1\mp t)^{-1}$ or $1$, with the actual normalizer action deciding the sign. Equivalently $\operatorname{Tr}(F_v^k|V^{I_v})=|I_v|^{-1}\sum_{h\in I_v}x(F_v^kh)$. Unramified factors have denominator $1-x(F)t+x(F)t^2-t^3$. An involution gives $a(v^2)=2$, while $x(F^2)=3$. At inertia $C_2$, $\operatorname{Sym}^2(V^{I_v})$ has dimension one and $(\operatorname{Sym}^2 V)^{I_v}$ has dimension four. Reversing the two operations changes the Euler product.

[derived] In the regular lattice the central idempotent is $e_x=\frac1{20}\sum_g x(g^{-1})g$. Its exact coefficient denominator is $20$ over $\mathbb Z[\phi]$, since the coefficient of an involution is $-1/20$. Thus the rational denominator exponents at $2,3,5$ are $(2,0,1)$. At the unique primes over $2$ and $5$ the uniformizer valuations are $2$ and $2$, respectively, because $5$ ramifies in $E$. For any free local $G$-lattice $M$, $M_x=M\cap e_xM_E$ satisfies $20M_x\subseteq20e_xM\subseteq M_x\subseteq e_xM$. Either relevant one-sided index is bounded in length by $\operatorname{rk}M_x\,v_{\mathfrak l}(20)$ (including $e_xM/M_x$). The prime $3$ adds zero for this projector. On a block already realized as $V_x$ the central projector acts as the identity. A repeated index on many separate regular summands can grow linearly in their total rank. The constructions use saturated invariants and the rotation lattice directly, without charging $20$ on every divisor.

## 4. A direct signed Gram comparison on the divisor stalks

[derived] Let $w(u)=\psi(\log u)$ be B08's compactly supported nonnegative weight with zero-free Mellin transform for $\Re s>0$. For $X>1$ take $Q_X=\lceil X\rceil$, $m_n=\lfloor Q_X w(n/X)\rfloor$ and $b=30\lceil X^{1/3}/30\rceil$. Use the same global lattice and integral pencil for both signs,

\[
 M_X=\bigoplus_{X\le n\le eX} M_n^{\oplus m_n},\quad
 F_X=\bigoplus F_n^{\oplus m_n},\quad
 Y_\xi=bI-\xi F_X,\quad \Delta_\xi=\det Y_\xi,\quad
 Z(\xi)=\det(Y_\xi^t H Y_\xi).
\]

[derived] Here $H$ is a fixed integral positive Gram matrix. One can sum the translates of a positive standard Gram matrix by the 30 powers of $F_X$ to make it invariant at both real embeddings. Choose a basis (or use the determinant line). The two real embeddings admit invariant metrics, and every eigenvalue of $F_X$ is a root of unity of order dividing $30$. For $\xi=\pm1$ the two maps are injective and all ratios factor the **same nonzero** $Z(1)=(\det H)\Delta_1^2$. For example at each finite place one may pick either sign with the smaller valuation, with $Z(1)/Z(\xi_{\mathfrak l})=(\Delta_1/\Delta_{\xi_{\mathfrak l}})^2$ exactly. The product formula applies directly to this single $Z(1)$. Both embeddings of $E$ enter the product formula. The absolute norm identifies the two order-five classes, which have the same norm polynomial $(1-t)^2\Phi_5(t)$ and first traces differing by $\sqrt5$.

[derived] Write $d_n=\operatorname{rk} M_n$, $D_0=\sum_{X\le n\le eX}d_n$, $D=\sum_n m_n d_n$. The symmetric-power dimensions give $d_n\le d_3(n)$, whence $D_0\ll X(1+\log X)^2$ by summing triples. In an invariant archimedean norm the singular values of either pencil on each block lie in $[b-1,b+1]$ at both embeddings. All $D$ labelled columns survive and their carrying index **in the image** is one. In the ambient lattice the determinant ideal of this image is $(\Delta_\xi)$ and must be charged. All columns have length at most $(b+1)$ times the corresponding source norm. This is the baseline with the full source. If one tries to generate columns from a short seed in an isotype $V_x\otimes\mathbb C^m$, $s$ seed vectors generate at most $3\min(m,3s)$ dimensions under $G$. Each seed has at most three independent multiplicity coordinates, and $\mathbb C[G]$ acts only on the three-dimensional factor. Full abundance therefore requires $s\ge\lceil m/3\rceil$ there. The finite-group translate lemma on one irreducible does not create these multiplicity directions.

[derived] At a DVR of uniformizer $\pi$, for any $u\ge0$ and unit scalar $\xi$, take $h\mid30$ with $F_n^h=1$. Multiplying $bI-\xi F_n$ by $\sum_{i=0}^{h-1}b^{h-1-i}(\xi F_n)^i$ gives $(b^h-\xi^h)I$. Thus the truncated length on the actual stalk is at most $d_n\min(u,v_\pi(b^h-\xi^h))$. Away from residue characteristic dividing $h$, an unramified splitting extension diagonalizes $F_n$ integrally and the exact length is $\sum_\alpha\min(u,v_\pi(b-\xi\alpha))$ over its eigenvalues, with multiplicities. At $2,3,5$ our choice $30\mid b$ makes $Y_\xi$ invertible modulo each such prime for unit $\xi$. These elementary-divisor bounds follow directly from finite order. B07's sharper even-cycle bound would require its own edge data and intertwiner.

[derived] The common bulk $2D\log b+\log\det H$ cancels exactly. At the chosen real embedding put $G_X=\log(Z(-1)/Z(1))$. Expansion of the odd part of the logarithm gives

\[
 G_X=4\sum_n m_n\sum_{\substack{k\ge1\\k\ {\rm odd}}}
                  \frac{\operatorname{Tr}F_n^k}{k b^k},\qquad
 \left|S_{x,w}(X)-\frac{b}{4Q_X}G_X\right|
 \le \frac{D_0}{Q_X}+\frac{D}{3Q_X(b^2-1)} .
\]

[derived] The first term bounds rounding, the second uses unitarity and $k\ge3$ in the tail. It is $O_w(X^{1/3}(1+\log X)^2)=o(\sqrt X)$ in total. Thus $|G_X|=o(Q_X\sqrt X/b)$ is **exactly** the direct signed comparison still needed. An upper bound on both signs with $b|G_X|/(4Q_X)\le C\sqrt X/N+C_N X^{1/2-\epsilon_N}$ for each fixed $N$ suffices, taking $X\to\infty$ first. The determinant is an algebraic finite pencil, while spectral interpolation in §2 makes the same outstanding arithmetic sign equivalent to (H) under ERH. No independent lower volume for these divisor columns has been derived.

[derived] The surviving rank even has an explicit main term. If $r_v=\dim V^{I_v}$, its unweighted series is $\sum_n d_n n^{-s}=\zeta(s)^3\prod_{v\ {\rm ram}}(1-v^{-s})^{3-r_v}$. The summatory ternary-divisor asymptotic, a finite convolution, and partial summation give

\[
 D\sim \tfrac12 Q_X W(1)X(\log X)^2
           \prod_{v\ {\rm ram}}(1-1/v)^{3-r_v}.
\]

[derived] Rounding contributes only $O(D_0)$. This also states precisely which main-term rank a determinant estimate would need to cancel.

### Two quantitative obstructions to pricing the local losses separately

[derived] At each unramified involution prime the two determinants on $M_p$ are $(b-1)(b+1)^2$ and $(b+1)(b-1)^2$. Write $M_2=\sum_{p:\,F_p\in2A}m_p$. The two global determinants contain the common integral factor $(b^2-1)^{M_2}$. In particular choosing the cheaper of the two signs independently at every prime still leaves at least $M_2\log(b^2-1)$ in the logarithm of the common divisor, with normalized finite-place weights. All these rational primes are away from $2,3,5$ for $30\mid b$. Chebotarev and partial summation give $M_2\sim Q_X W(1)X/(4\log X)$, where $W(1)=\int_1^e w(u)\,du>0$. The loss is asymptotic to $Q_X W(1)X/6$. This disproves treating the independently minimized colength as a small uncompensated error. This exact common factor *can* be canceled.

[derived] Even **after** exact cancellation, take absolute values block by block. The contribution of the prime blocks alone to $\sum_n m_n|\log(Z_n(-1)/Z_n(1))|$, where $Z_n$ is the single-copy Gram determinant, is asymptotic to

\[
 \frac{4Q_X}{b}\frac{X}{\log X}W(1)
    \underbrace{\frac1{60}\sum_{g\in G}|x(g)|}_{(3+2\sqrt5)/10}.
\]

[derived] This follows from $4x(g)/b+O(b^{-3})$ uniformly on the five classes, and Chebotarev. Dividing by the required scale $Q_X\sqrt X/b$ gives a positive constant times $\sqrt X/\log X\to\infty$. Consequently every proof bounding this specific additive absolute block cost by the required error fails, even with perfect rank and exact cancellation of common integral factors. An estimate coupling signs of different divisors survives this obstruction. Unit twists beyond the two signs or other coherent global constructions are outside the first obstruction. These bounds identify the missing cancellation more precisely than the bare assertion that the coefficients change sign.

### The exact diagonal barrier for a quadratic comparison

[derived] There is a stronger obstruction for any attempt to make the positive second moment itself small. With $a(n)=\operatorname{Tr} F_n$ and $w_n=w(n/X)$ one has, **unconditionally** for the fixed extension,

\[
  \sum_n |a(n)|^2 w_n^2=C_{x,w}X+o(X),\qquad
  C_{x,w}=\operatorname*{Res}_{s=1}\left(\sum_n |a(n)|^2 n^{-s}\right)
                     \int_1^e w(u)^2\,du>0.
\]

[derived] To prove it factor the Dirichlet series as $L(s,V\otimes\bar V)H(s)$. At unramified $v$ the linear Euler terms match. The correction converges locally uniformly for $\Re s>1/2$ by $|a(v^j)|\le\binom{j+2}{2}$. At each ramified $v$ keep the local quotient $\det(1-tF_v\mid(V\otimes\bar V)^{I_v})\sum_j|a(v^j)|^2t^j$, $t=v^{-s}$, without interchanging fixed spaces and tensor products. All corrections are positive at $s=1$ and their infinite product there is nonzero. Now $V\otimes\bar V=1+x+z$, $L(s,x)=J/R$, and $z=\operatorname{Ind}_{A_4}^G\omega$ for a nontrivial cubic character of $A_4/V_4$ (by reciprocity). Hecke nonvanishing on $\Re s=1$ leaves precisely a simple pole at $1$, with positive residue from the real series on its right. Wiener–Ikehara and partial summation prove the claim. This uses no critical-line holomorphy.

[derived] [computed] For $c=x(F_v)$ the unramified correction is exactly $1-c^2t^2+2(c^2-1)t^3-c^2t^4+t^6$. To verify it, the companion of the cubic Euler recurrence represents $a(v^j)$ as a matrix coefficient. Its tensor square gives a dimension-nine recurrence for $a(v^j)^2$ with denominator $(1-t)^3(1-(c-1)t+t^2)^2(1-((c-1)^2-2)t+t^2)$. Its numerator has degree at most eight, so the nine exact coefficients checked on each class prove the identity.

[derived] Therefore, on the direct route the entire remaining inequality has the following version involving only distinct divisors:

\[
  \limsup_{X\to\infty}\frac1X\!
   \sum_{\substack{m,n\\m\ne n}} a(m)\overline{a(n)}w_m w_n\ \le -C_{x,w}.
                                                            \tag{D}
\]

[derived] The left side has $\liminf\ge-C_{x,w}$ by the nonnegativity of $|S_{x,w}|^2$. Thus (D) is necessary and sufficient. In particular the square root of the positive diagonal itself is asymptotic to $\sqrt{C_{x,w}X}$, and an $o(\sqrt X)$ diagonal estimate is false. The missing correlations must cancel the **whole** positive residue. The group projector and a local second moment determine the diagonal but give no such correlation bound. Under ERH, (D), the signed Gram estimate and (H) are three forms of the same outstanding assertion.

## 5. The prime-square term in Route 2

[derived] Write $K=\eta*\widetilde\eta$, $k_T(v)=e^{-i\gamma_0v}K(v/T)$. In the corrected explicit formula the local trace at prime-power order $r$ is $\operatorname{Tr}(F_v^r|V^{I_v})$. The archimedean and conductor terms are $O(1)$ for the fixed packet center and representation, the finitely many ramified primes contribute $O(1)$, and $r\ge3$ is absolutely summable. For squares, the class average of $x(g^2)$ is $\nu_x=(3+45+12(\phi+1-\phi))/60=1$. Equivalently $\nu_J-\nu_R=4-3=1$ for the two induced characters. Weighted Chebotarev and partial summation give

\[
 2\Re\sum_{p\ {\rm unr.}}\frac{\log p}{p}x(F_p^2)k_T(2\log p)
   =\tfrac12\nu_x c_\eta T\,{\bf1}_{\gamma_0=0}+o(T).
\]

[derived] At the center the main term is $2\nu_x\int_0^\infty K(2v/T)\,dv=\nu_xTc_\eta/2$ because $K$ is real even. At nonzero fixed center its oscillatory integral is $O(1)$ by integration by parts. The Chebotarev error $o(t)$ in the log-weighted count yields $o(T)$ in either case. Write $S_x^{(1)}=\sum_{p\ {\rm unr.}}(\log p)x(F_p)k_T(\log p)/\sqrt p$. Localization then gives

\[
 \lim_T\frac{2\Re S_x^{(1)}(T,\gamma_0)}{T c_\eta}
    =-\operatorname{ord}_{s_{\gamma_0}} L(s,x)-\tfrac12 {\bf1}_{\gamma_0=0}.
\]

[derived] In particular (H) requires the prime-only upper bound $-1/2$ at the center and $0$ elsewhere. This comparison concerns the logarithmic derivative in the explicit formula. Attack 3 uses the symmetric-power coefficients of $L$ itself, including $a(p^2)=2$ at an involution. *Packet and square normalization* *(private archive)*

[derived] There is an additional **central parity test**. Already $J$ is a quadratic Hecke function and its completion is a quotient of two completed Dedekind zetas, so $\operatorname{ord}_{1/2}J$ is even. This rules out $\Theta$ at the center independently of the desired sign. More generally the Fröhlich–Queyrut root-number theorem gives sign $+1$ for a finite-image representation realizable over $\mathbb R$. All the displayed $A_5$ representations are of this kind. Their completed germs at the center are even meromorphic functions of $s-1/2$, so $p,q,r,j$ and $j-r$ are even there. A central violation requires $r\ge4$, with $(p,q,r,j)=(0,0,4,2)$ the first possibility. The synthetic character $2\Theta$ passes these parity and proper-subgroup tests, but costs $2Tc_\eta$ in the reduced packet. Its hypothetical prime-only limit is $+3/2$. Thus the $-1/2$ drift and central parity are distinct constraints. Off center $\Theta$ itself remains the sharp one-pole test. [Fröhlich–Queyrut, Inventiones 20 (1973), 125–138](https://doi.org/10.1007/BF01404061)

## 6. A totally real arithmetic instance

[computed] Take $L$ the splitting field of

\[
 f(t)=t^5-t^4-18t^3-15t^2+13t+3,\qquad
 \operatorname{disc} f=q^2,\quad q=41959\ {\rm prime}.
\]

[derived] [computed] Sturm counting gives five real roots. Reduction at $2$ is irreducible, and the factor degrees at $3$ are $1,1,3$. The square discriminant puts $G$ in $A_5$ and the elements of orders $3$ and $5$ exclude all its proper transitive subgroups. The quintic order has index one by the discriminant formula and Minkowski's bound (index $q$ would give discriminant one). At the unique ramified prime the factorization is $(t+12190)(t+16862)(t+4302)^3\bmod q$. Inertia is tame cyclic of order three, and Hensel lifting the two simple roots puts the decomposition group inside the pointwise stabilizer of two letters. Hence $D_q=I_q=C_3$, the fixed line has Frobenius $+1$, and $L_q(s,x)=(1-q^{-s})^{-1}$. In the largest sample window $q$ and $2q$ both occur.

[derived] In this field (H) compares **unramified ideal class characters**. All conjugates of $K,U,D$ meet $I_q=C_3$ trivially, and all the extensions in question are totally real. Thus the order-two character defining $J$ and order-five character defining $R$ are unramified at every place, as are the auxiliary characters for $P,Q$. In $L^K$ the inertia action on 15 cosets consists of five free triples, in $L^U$ of four, and in $L^D$ of two. These base fields have discriminants $q^{10},q^8,q^4$, respectively. The rotation representation has conductor $q^2$ and infinity factor $\Gamma_{\mathbb R}(s)^3$. This gives the relay a specific pair of ordinary class-group Hecke functions, over real fields of degrees $15$ and $12$.

[derived] [computed] Order the five real roots by increasing value, so their Vandermonde is $+q$. At an inert prime the Vandermonde of the orbit $\alpha,\alpha^p,\ldots,\alpha^{p^4}$ detects which of the two even-conjugacy classes occurs. A cyclic shift of five roots is even. At $2$ the checker Hensel-lifts the five roots to the unramified ring modulo $4$ before comparing the two signs. Under this convention Frobenii at $2,3,5,7,11,17$ have labels $5B,3A,5B,5A,5B,2A$. The other unramified labels follow from the number of fixed roots.

[computed] The script checks all 60 elements, all 59 subgroups and 540 pairs of an inertia candidate and a normalizing Frobenius, including candidates more general than local Galois theory permits. It checks all powers of each Frobenius, all 31 projective residual maps at $5$, the three stacked incidence maps at $2$, 365 multiplicity triples, 19 symmetric-power degrees, and the five exact unramified second-moment corrections. The field samples below use SymPy 1.14.0 and floating-point evaluations of the actual weight. Run the checker from the repository root with a Python interpreter that has SymPy installed.

~~~sh
python3 -B attacks/checks/front3_astra_check.py
~~~

| $X$ | $S_{x,w}/\sqrt X$ | $bG_X/(4Q_X\sqrt X)$ | diagonal$/X$ | off-diagonal$/X$ |
|---:|---:|---:|---:|---:|
| 32 | 0.441684230 | 0.453175246 | 1.108054996 | −0.912970037 |
| 128 | 1.824450395 | 1.836453884 | 1.399952845 | 1.928666398 |
| 512 | 1.546464710 | 1.578447169 | 1.366283540 | 1.025269559 |
| 32768 | 1.017052256 | 1.086063521 | 1.391790674 | −0.357395382 |

[derived] [computed] The periodic density on $[0,1]$ has Fourier coefficients $(-1)^k\prod_{j\ge1}\operatorname{sinc}(\pi k/2^j)$ with $\operatorname{sinc}(t)=\sin(t)/t$. The checker retains $|k|\le127$ and 36 factors, with uniform analytic truncation error below $3.89\cdot10^{-9}$ before floating-point roundoff. The tail bound uses eight factors with $|\operatorname{sinc}t|\le1/|t|$ and $|1-\operatorname{sinc}t|\le t^2/6$ for the omitted small arguments. Gram values in the table round multiplicities using that numerical approximation. These finite data verify the normalization, inertia and scale of a computable comparison. The analytic zero orders of the example remain unmeasured. [Standalone checker](../checks/front3_astra_check.py)

## 7. A squarefree sufficient test and a correction to Carbon's central example

[derived] Keep the full divisor construction of §4. There is a shorter **auxiliary sufficient test** for this particular orthogonal three, independent of ERH. Let $L^\flat_{210}(s)=\sum_{(n,210)=1}\mu^2(n)a(n)n^{-s}$. At every prime use the original $c_v=\operatorname{Tr}(F_v|V^{I_v})$ and $P_{\rho,v}(t)=\det(1-tF_v|V_\rho^{I_v})$. The exact identity on $\Re s>1$ continues to a neighborhood of the closed right half-plane from $1/2$:

\[
 L^\flat_{210}(s)=\frac{L(s,x)\,U(s)}{\zeta(2s)L(2s,z)},\qquad
 U_v(s)=\frac{(1+{\bf1}_{v\nmid210}c_v t)P_{x,v}(t)}
                   {P_{\operatorname{Sym}^2 x,v}(t^2)},\quad t=v^{-s}.
\]

[derived] Indeed $\operatorname{Sym}^2 x=1+z$. At every unramified retained prime the linear term vanishes and the quadratic coefficient of $(1+c_v t)P_{x,v}(t)$ is $-(1+z(F_v))$. Therefore $U_v=1+O(|t|^3)$ there. The tail converges absolutely and locally uniformly for $\Re s>1/3$. The determinant factors at all finite primes are units for $\Re s>0$. All retained primes are at least $11$, so $1+c_v v^{-s}\ne0$ for $\Re s>\log 3/\log 11$. Thus $U$ is a holomorphic unit on a fixed neighborhood of $\Re s\ge1/2$. The finitely many omitted degree-one factors are accounted for explicitly in the displayed formula.

[derived] On $\Re s>1/2$ the pole orders of $L(s,x)$ and $L^\flat_{210}(s)$ agree. On the line they also agree off center by Hecke nonvanishing on $\Re(2s)=1$. At the center $\operatorname{ord}L^\flat_{210}=\operatorname{ord}L(s,x)+1$. By central parity, a pole of $L(s,x)$ there has order at least two and remains a pole. Applying B08's Mellin argument to $L^\flat_{210}$ proves

\[
  \sum_{(n,210)=1}\mu^2(n)a(n)w(n/X)=o(\sqrt X)
  \quad\Longrightarrow\quad L(s,x)\ {\rm entire}
  \quad\Longrightarrow\quad S_{x,w}(X)=O_{L,w,A}(X^{-A})\quad(A>0).
\]

[derived] With ERH localization even the untrimmed squarefree sum suffices. No finite local numerator can vanish **on** $\Re s=1/2$, since $|c_v|^2$ would have to equal the prime $v$, whereas the possible values are $0,1,9,\phi^2,(1-\phi)^2$. Removing $2,3,5,7$ makes the implication independent of localization. This establishes the implication for the auxiliary squarefree estimate. The required cancellation in that estimate remains open.

[derived] [computed] Carbon's quadratic Euler coefficient and the $+1$ central shift for $x$ are correct. Its proposed masked **simple** central pole is excluded for this $A_5$ representation by Fröhlich–Queyrut. The whole untrimmed correction also need not be zero-free on $\Re s>1/3$. In the verified field of §6 choose the conjugate labeling of the three so $c_2=\phi$. Its factor $1+\phi\,2^{-s}$ vanishes at $s=(\log\phi+i\pi)/\log2$ with real part $0.694241914\ldots>1/2$. The other correction factors have no pole there. This is an actual arithmetic counterexample to the half-plane unit claim. The finite deletion and the central parity argument repair the test. [Carbon's squarefree calculation, Wave 1 §2.2](front3_carbon.md#L134-L143)

## 8. Relay decision

[conjecture] For Fable, the concrete sign problem is to prove $R\mid J$ in holomorphic germs at **multiple zeros of $R$**. Both functions are specified before taking any Artin quotient. In the totally real example both are unramified ideal class characters. At an off-center double zero the only unresolved configuration is $P(s_0)Q(s_0)\ne0$, which would force $\operatorname{ord}J=1$. At the center the first possible obstruction has orders four against two. An independent length-preserving construction that excludes these configurations and proves $\operatorname{ord}J\ge\operatorname{ord}R$ at higher multiplicities closes both routes under ERH. On the direct route an equivalent arithmetic attack is (D), with the positive diagonal already determined.

[derived] T05 is tested by the full-group kernel, the two monomial characters, and all inertia stalks. T06 is tested at both embeddings of $E$ by the degree-one pencil and its $b\pm1$ norm bounds. T09 has a single nonzero untwisted Gram scalar and an exact coefficient-lattice inclusion with measured carrying indices. Its independent analytic volume comparison remains open. T01–T04, T07–T08 and T10 concern other candidate constructions (cyclotomic/height, motion, specialization and CM torsion). They assert no additional consequence for the two maps constructed here. The proved obstructions apply to additive absolute block costs, a diagonal-only estimate, and saturated injections between the indicated monomial lattices. They leave open a signed comparison coupling distinct divisors or Hecke zero jets.
