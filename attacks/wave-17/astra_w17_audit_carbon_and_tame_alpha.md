# Wave 17 · Carbon's four claims, the sharp Wall 3A threshold, and the tame elliptic slope

**Lane 1, 11 December 2026.** Research pin `42dec6058ed428e1b41e38bedc8f08fde49ebb5d`. Its direct child `b187548f87f52ae059fe5f1cb30c010c8abd6803` supplies the graded-lattice comparison. All 41 archive members match the pin and checkout. The proofs below concern the valuative elliptic mechanism and the oriented-prime mechanism in the archive research program. The common foundation of all 41 statements remains open.

## Executive verdict

| Carbon List B at `90bb9c0` | Verdict | Deciding result |
|---|---|---|
| 1. `A5` and Fable List A #5 | **VERIFIED** | Three odd defects \(3,5,1\) determine the upper breaks and Swans \(4,3,6\) directly. Passing to the maximal unramified base preserves all three defects. |
| 2. `T-4++` and the proposed growth gate | **QUALIFIED** | Under \(\mathrm{GRH}(\zeta_{L_h})\) the example really has half-plane order \(11/14\). Its kernel calculation alone leaves a gap for the discretized products. §3 supplies the missing estimate. §4 **REFUTES** the prescription that the gate must assume polynomial growth. |
| 3. Semistable Frey collapse | **VERIFIED** | The two stated witnesses suffice at every rank. The full pole lattice gives \(M_2(1,q)=0\) and \(M_2(m,q)=m\lambda_2(q)\) for \(m\ge2\). Levels \(24,30,42\) give optimal degrees \(1,2,4\). The auxiliary claim about local isomorphism modulo 256 is **REFUTED**. |
| 4. Pure-ring Frobenius on H2 | **VERIFIED** | A power basis recovers the derivation up to a constant unit and defines its divisor without choosing a preferred coordinate. The given numerator is \(t^4\). This proves a fixed-characteristic construction. |

**New local theorem.** Over every \(\mathbb Q_p\), good and multiplicative reduction give \(\alpha_p=0\). For \(p\ge5\) every potentially good additive fibre gives \(v_p(\Delta_{\min})/12\), and every \(I_n^*\) with \(n\ge1\) gives exactly \(1/2\). The upper witnesses belong to the original function field. The lower divisor works simultaneously for all rational functions and tensor degrees. Tame dyadic additive fibres satisfy the stable formula as well. Together with Wave 13 at 3, this confines actual failures of the stable-plus-Swan law to wild additive reduction at 2.

**New analytic theorem.** In the signed Euler-product class of §2, write \(a\) for the power in an upper bound on \(\log |L|\) on closed interior half-planes. For \(1/2<\beta<1\), the exact critical order for \(B_X=\Omega_+(X^{2\beta})\) is
\[
                      a_c(\beta)=\frac{\beta-1/2}{1-\beta}.
\]
The exclusion below \(a_c\) is unconditional given the analytic hypotheses. Attainment **at** \(a_c\) uses \(\mathrm{GRH}(\zeta_{L_h})\) for the fixed five-cycle prime sets. In particular every fixed power of \(\log(2+|t|)\) as a bound for \(\log|L|\) excludes these spikes.

The four primary sources are the [Carbon claims](../wave-16/carbon_redteam_w17_phase4_and_fable_audit.md#L73-L82), [Carbon checker](../checks/carbon_redteam_w17_fable_check.py#L21-L156), [Fable review](../wave-16/fable_review_w17_phase4_and_listb.md#L76-L105), and [Gate C register](../../STRENGTH_LEDGER.md#L12-L33). Their pinned hashes appear in §10.

## 1. A5 from the division fields

Put \(K=\mathbb Q_2^{\rm nr}\), \(s=1+2\zeta_3\), so \(s^2=-3\). Use discrete valuations with a uniformizer of each field of value one. \(K\) is henselian with algebraically closed residue field. A unit of residue one which is a square is \(1\bmod 4\), since its square root is \(1+2b\). Conversely \(1+4d\) has square root \(1+2b\) by solving \(b^2+b=d\) in the residue field and lifting its simple root. Teichmüller units themselves have square roots. In particular \(s\) is a nonsquare. The converse at depth 4 uses the residue field hypothesis. The odd-defect argument below works over every unramified enlargement, regardless of residue solvability at the boundary.

For \(y^2=x^3+A x\) the three-division polynomial is \(3x^4+6Ax^2-A^2\). Here are two roots in each case. Their negatives give the other two. All identities are in the displayed quartic algebras.

| \(A\) | Generator and square root of \(-1\) | \(x_1,x_2\) | A square root of \(y_1^2y_2^2\) |
|---:|---|---|---|
| \(-2\) | \(w^4=3,\ i=s/w^2\) | \((1+w^2)/w,\ i(w^2-1)/w\) | \(4(w-s/w)/3\) |
| \(1,-1\) | \(u^4=12,\ i=su^2/6\) | \(x_1=(6u-Au^3)/12,\ x_2=x_1(iu)\), with the last expression denoting substitution | \((u-2s/u)/3\) |

The field \(M=K(w)\) has Eisenstein generator \(Y=w-1\), with polynomial \((Y+1)^4-3\) and discriminant exponent 8. In \(K(u)\) use
\[
 T=(u^3-u^2+4u-2)/4,\qquad
 P(T)=T^4+2T^3-12T^2+8T-2,\qquad
 u=(-5T^3-11T^2+62T-22)/7 .
\]
Substitution gives \(P(T)=0\) and recovers \(u\). \(P\) is Eisenstein and \(\operatorname{disc}P=-84672\) has exponent 6. In both quartics the powers of the uniformizer have distinct values modulo 4. Thus they are an integral basis over the base DVR and the polynomial discriminants give field discriminants even over \(K\). The new fields contain all four conjugates of their generators. The map sending the generator \(v\) to \(iv\) sends \(i\) to \(-i\) and squares to the identity. Together with \(v\mapsto-v\) it gives \(V_4\). These automorphisms act transitively on the four displayed distinct roots (up to signs), hence the full \(x\)-field is the indicated quartic. For \(w\) the other quadratic generators satisfy \((w\pm s/w)^2=\pm2s\).

The Weil pairing puts the three-torsion image in \(\mathrm{SL}_2(\mathbb F_3)\). Its projectivization acts on the four lines, or equivalently the four \(x\)-coordinates, with image \(V_4\). The preimage of \(V_4\) is quaternion of order 8. Indeed the only involution in \(\mathrm{SL}_2(\mathbb F_3)\) is \(-I\), and the preimage has three noncentral pairs of order four. It admits no order-four subgroup surjecting onto \(V_4\). Consequently the full field is \(M(y_1)\) with group \(Q_8\). This also explains why the square product identity alone would be insufficient to identify the group.

**Odd defects.** Let \(v_M(2)=e\) and suppose \(v_M(U-a^2)=k<2e\) is odd with \(a,U\) units. For another candidate \(a+h\), the change of square is \(2ah+h^2\). If \(v(h)<e\) it has even value \(2v(h)\). If \(v(h)\ge e\) its value is at least \(2e\). This proves maximality of \(k\) over every unramified extension, including their union. Put \(m=(k-1)/2\). For a uniformizer \(\pi\), \(b=(\sqrt U-a)/\pi^m\) has monic polynomial with linear coefficient \(2a/\pi^m\) and constant term \((a^2-U)/\pi^{2m}\) of value one. It is Eisenstein. The nonidentity automorphism satisfies \(v_{M(\sqrt U)}(b'-b)=2e-2m\). The unique lower break of the last quadratic step is therefore \(2e-k\).

For \(w\), \(y_1^2=4(1+w^2)/w^3\). Divide by \((2Y/w^2)^2\) to get \((1+Y)(1+2/Y+2/Y^2)\equiv1+Y\bmod Y^2\). For \(u\), put \(U=(x_1^3+A x_1)/T^4\). The four entries below are the values of the four summands of \(U-a^2\) in the order \(1,T,T^2,T^3\). Their minimum is exact.

| \(A\) | approximation \(a\) | four values | \(k\) | central break |
|---:|---|---|---:|---:|
| \(1\) | \(1+T\) | \(4,13,6,3\) | 3 | 5 |
| \(-1\) | 1 | \(16,5,6,15\) | 5 | 3 |
| \(-2\) | 1 in the \(Y\)-chart | \(U-1\equiv Y\bmod Y^2\) | 1 | 7 |

For the \(V_4\) quotient, \(G_0=G_1=V_4\). The different sum \(\sum_{i\ge0}(|G_i|-1)\) starts at 6. Exponent 6 ends there. Exponent 8 forces order 2 at indices 2 and 3. Lower numbering restricts to the central subgroup, and upper numbering passes to the quotient. Until the last central break the image and the central subgroup therefore specify each group (equivalently use Herbrand in the tower). For \(-2\) the order-four segment ends at lower 3 because the quotient's second upper break is 2. One obtains

| \(A\) | lower groups in successive nontrivial ranges | lower jumps | upper jumps | \(\mathrm{Sw},f_2\) |
|---:|---|---|---|---|
| \(1\) | \(8\) on \(0,1\), \(2\) on \(2,\ldots,5\) | \(1,5\) | \(1,2\) | \(4,6\) |
| \(-1\) | \(8\) on \(0,1\), \(2\) on \(2,3\) | \(1,3\) | \(1,3/2\) | \(3,5\) |
| \(-2\) | \(8\) on \(0,1\), \(4\) on \(2,3\), \(2\) on \(4,\ldots,7\) | \(1,3,7\) | \(1,2,3\) | \(6,8\) |

All have potentially good reduction. The finite inertia action on the 3-adic Tate module injects upon reduction modulo 3 since its congruence kernel is torsion-free. The centre acts by \(-I\) throughout the positive filtration, so the Swan integral is twice the final upper break. The short-equation discriminant \(-64A^3\) has valuations \(6,6,9\). Ogg's formula gives component counts \(1,2,2\), hence additive types II, III, III respectively. The verified scalar slopes on these controls are respectively \(5/6,7/8,5/4\). Only the middle row exceeds its stable-plus-Swan value, by \(1/8\). An explanation using the group \(Q_8\) alone is refuted. [Fable's comparison](../wave-16/fable_review_w17_phase4_and_listb.md#L78-L91) · [Independent graded certificates](astra_w17_polewindow_graded_lattice.md#L87-L118)

## 2. Which Dirichlet series is being continued

Let \(\mathcal P_5\) be the unramified five-cycle primes of the fixed \(A_5\) splitting field \(L_h\). Choose a sign \(\sigma_p\in\{-1,1\}\) there. At these primes the two products \(L_+,L_-\) exchange the two conjugate three-dimensional Euler factors according to this sign. At the other primes keep the original factors. Put
\[
 W(x)=\sum_{\mathcal P_5,\ p\le x}\log p,\quad S(x)=\sum_{\mathcal P_5,\ p\le x}\sigma_p\log p,\quad
 D_X=\sum_{\mathcal P_5,\ p\le X}(\log p)^2,\quad B_X=|S(X)|^2-D_X .
\]
Use \(D(s)=\sum\sigma_p\log p\,p^{-s}\), \(P=L_+L_-\), and \(d=2/5\). On \(\Re s>1\) the trace difference at first powers is \(\sqrt5\,\sigma_p\). Hence
\[
 -(\log L_+-\log L_-)'=\sqrt5\,D(s)+R(s).
\]
The higher-power coefficients are bounded by \(6\log p\), and \(R\) is absolutely bounded on every \(\Re s\ge1/2+\delta\). Finite bad-prime terms are harmless. The product \(P\) is the fixed quadratic-character Hecke \(L\)-function over \(F_6=L_h^{D_5}\). Under GRH for \(\zeta_{L_h}\), it is zero-free in \(\Re s>1/2\). This follows from its factorization with \(\zeta_{F_6}\) and the cyclic Hecke factors over \(F_{12}=L_h^{C_5}\), whose values at 1 are nonzero. Once \(D\) continues, the two log derivatives continue there. Taking primitives on the simply connected half-plane and normalizing on the right gives precisely the two original Euler products, holomorphic and zero-free. Weighted prime sums represent log **derivatives** in this argument. [Euler factors and field-specific hypothesis](../wave-16/carbon_w16_attack2_t3_gl1_and_class2_dyadic.md#L84-L110)

Here and below \(T_0=2+|t|\). Growth of order at most \(a\) means
\[
  \log^+ |L_\pm(\sigma+it)|\ll_{\delta,\epsilon} T_0^{a+\epsilon}
       \quad(\sigma\ge1/2+\delta,\ \delta,\epsilon>0).
\]
The order is the infimum of such \(a\ge0\). Constants can depend on the strip. This definition gives no assertion of uniformity down to the actual critical line. The exclusion also applies if only the stated one-sided bounds for the two logs are given. A bound \(\exp(C(\log T_0)^B)\) on the modulus is equivalent to a log-power upper bound on its logarithm. Placing that exponential on the logarithm itself would allow positive orders when \(B>1\).

## 3. Carbon's power-phase example, including the vertical error

Take real \(\kappa\ne0,\ 1/2<\beta<1,\ 0<\theta<1-\beta\) and \(F(w)=\kappa w^\beta\cos(w^\theta)\) for large \(w\). Its derivative is \(O(w^{\beta+\theta-1})=o(1)\). Write \(b_n=\log p_n,\ W_n=\sum_{j\le n}b_j\). At every step choose the sign minimizing the distance to \(F(W_n)\). If the old error is \(\le b_{n-1}\) and \(F\) is 1-Lipschitz, the unsigned distance before taking the step is \(\le2b_n\). Its new error is \(\le b_n\). An arbitrary fixed prefix adds a fixed initial constant to this induction. Consequently \(S(x)=F(W(x))+O(\log x)\).

Write \(E(x)=W(x)-dx\). Effective Chebotarev under the stated GRH gives \(E=O(x^{1/2}\log^2(2x))\) and \(W(x)\asymp x\). The mean-value theorem, uniformly on the whole segment between \(dx\) and \(W(x)\), gives
\[
 F(W)-F(dx)=O(x^{r_1}\log^2(2x)),\qquad r_j=\beta+j(\theta-1/2),\qquad r_1<1/2.
\]
For each fixed \(j\), \(F^{(j)}(w)=O(w^{\beta+j(\theta-1)})\). The quadratic remainder is \(O(x^{r_2}\log^4(2x))\), and \(r_{j+1}<r_j\). All higher finite Taylor remainders have the corresponding bound. Thus the Chebotarev term in \(s\int E_F(x)x^{-s-1}dx\) continues holomorphically to \(\Re s>r_1\). The rounding term continues to \(\Re s>0\). At real \(x_n=(2\pi n)^{1/\theta}/d\) we have \(S(x_n)=\kappa(dx_n)^\beta+o(x_n^\beta)\). Since \(D_X\ll X\log X\), this proves the positive limsup \(B_X=\Omega_+(X^{2\beta})\) without averaging away the oscillation. Here \(\Omega_+\) denotes a positive limsup. At the intervening cosine zeros the normalized square tends to zero.

### 3.1 The entire kernel and its endpoint

For \(\mathcal M(s)=\int_1^\infty x^{\beta-s-1}\cos(x^\theta)\,dx\) put \(z=(\beta-s)/\theta\). In the overlap \(0<\Re z<1\) of conditional convergence and the cosine transform (reachable from \(\Re z<0\) by integration by parts),
\[
 \theta\mathcal M(s)=\Gamma(z)\cos(\pi z/2)
      -\sum_{k=0}^\infty\frac{(-1)^k}{(2k)!(z+2k)} .
\]
The series is the continuation of the integral from zero to one and converges normally off its displayed poles. At \(-2k\) both residues are \((-1)^k/(2k)!\), including \(k=0\). At negative odd integers the cosine kills the simple gamma pole. Thus \(\mathcal M\) is entire.

On \(\Re s=\sigma\), write \(b=(\beta-\sigma)/\theta\) and \(A(\sigma)=1/2+b\). The gamma-cosine product has modulus asymptotic to \(\sqrt{\pi/2}\,|\Im z|^{b-1/2}\) by Stirling. The subtracted series is \(\cos(1)/z+O(|\Im z|^{-2})\), by its factorially convergent expansion. Therefore when \(A(\sigma)>0\),
\[
 |s\mathcal M(\sigma+it)|\sim
     \sqrt{\pi/2}\,\theta^{-b-1/2}|t|^{A(\sigma)} .
\]
When \(A(\sigma)<0\) the sharp-cutoff endpoint instead gives limit \(\cos(1)\) for \(s\mathcal M\). At equality both terms matter. The growth claim applies in particular throughout \(1/2\le\sigma<\beta\). Rescaling \(x\) by \(d\) supplies the factor \(\kappa d^s\), and changing a fixed lower cutoff contributes \(O(1)\) on bounded vertical strips after Stieltjes integration by parts. The test parameters \((3/5,7/20)\) give \(r_1=9/20,\ A(1/2)=11/14\).

### 3.2 Passing the kernel bound to the actual products

Carbon's holomorphic error integral gives an immediate \(O(T_0)\) bound on interior strips. Recovering \(11/14\) requires control of its vertical oscillation. Here is a proof for every allowed \((\beta,\theta)\).

First, the rounding discrepancy \(J=S-F(W)=O(\log(2x))\) has total variation \(O(N)\) on \([N,2N]\), by the Lipschitz estimate and \(W(2N)\ll N\). Split \(\int x^{-s}dJ\) at \(N\asymp T_0\). Absolute variation below, and partial summation above, bound it by \(O_\delta(T_0^{1/2}\log^2 T_0)\) on \(1/2+\delta\le\sigma\le2\). Low endpoints contribute bounded terms.

For the Chebotarev part we use the following explicit Fourier estimate. Write \(D_W(s)=\sum_{\mathcal P_5}\log p\,p^{-s}\). The five-cycle indicator on \(A_5\) is \(\tfrac12\chi_{G/C_5}-\tfrac1{10}\chi_{G/1}\). The first permutation character takes values \(12,2,0\) respectively at the identity, a five-cycle and every other class. Thus, up to absolutely convergent prime powers, \(D_W\) is the same linear combination of the negative log derivatives of \(\zeta_{F_{12}},\zeta_{L_h}\). Both satisfy GRH under our hypothesis by the cyclic factorization. On each fixed line \(s=1/2+\eta+iv\), \(0<\eta<1/2\), those log derivatives are \(O_\eta(\log^2(2+|v|))\). For clarity, the completed-zeta Hadamard formula subtracted at \(2+iv\) leaves \(O(\log(2+|v|))\) from zeros outside \(|\gamma-v|\le1\), by the \(O(\log(2+|v|))\) count in successive unit intervals and the summable inverse-square kernel. The near zeros are at distance at least \(\eta\). Stirling and the pole term give the same bound. The identical argument applies to the fixed zero-free Hecke factors.

Extend \(h(u)=e^{-(1/2+\eta)u}E(e^u)\) by zero on \(u<0\). It belongs to \(L^1\cap L^2\cap L^\infty\). With Fourier convention \(e^{-ivu}\),
\[
 \widehat h(v)=D_W(s)/s-d/(s-1)
       \ll_\eta \log^2(2+|v|)/(1+|v|).
\]
The identity initially holds on the right and continues by the Chebotarev estimate. For every fixed \(j\ge1\), \(\widehat {h^j}\) satisfies the same estimate with a larger fixed log power. Convolving two bounds \(\log^m(2+|v|)/(1+|v|)\) adds at most one logarithm beyond the sum of exponents. Split at the neighborhoods of 0 and \(v\) of radii \(|v|/2\) and bound the far tails by the inverse-square integral. The product-convolution identity follows in \(L^2\) by approximation, with absolutely convergent convolutions for the products.

Expand \(F(dx+E)\) through degree \(J-1\) in \(E\), taking \(J\) so large that \(r_J<0\). On \([N,2N]\) the last remainder has total variation \(O_J(N^{r_J+1/2}\log^{2J+2}(2N))\). Indeed the partial derivative of the Taylor remainder in its increment is \(O(N^{r_J-1/2}\log^{2J}(2N))\), and the variation of \(E\) is \(O(N)\). Differentiating in \(x\) with increment held fixed costs \(O(N^{r_J+\theta-1}\log^{2J}(2N))\) per unit length. These bounds also apply along every jump segment. Since \(\theta<1/2\), the stated variation follows and its Stieltjes transform converges absolutely on our strips.

For \(1\le j<J\), choose \(\eta>0\) so small that \(\beta+j(\theta-1/2+\eta)<1/2\) for all these \(j\). In \(s\int F^{(j)}(dx)E(x)^j x^{-s-1}dx\), split into a smooth dyadic partition \(x\asymp N\). Each derivative term has the power \(x^{\beta-j+k\theta}\), \(0\le k\le j\), and phase \(\exp(\pm i(dx)^\theta)\). After taking out \(h(\log x)^j\), set \(q=\beta-j/2+k\theta+j\eta<1/2\). A block is bounded by a constant times
\[
 T_0 N^{q-\sigma}\int_{\mathbb R}|K_N(v)|\,|\widehat{h^j}(t-v)|\,dv .
\]
Here \(K_N\) is the Fourier transform of a smooth fixed-width log cutoff with bounded amplitude derivatives and phase \(\pm(dN)^\theta e^{\theta u}\). With \(U=N^\theta\), van der Corput's second-derivative bound gives \(|K_N|\ll U^{-1/2}\) everywhere. For \(|v|>C U\), integration by parts gives \(O_m((1+|v|)^{-m})\) for every fixed \(m\), since the phase derivative stays a fixed fraction of \(|v|\). In particular \(\|K_N\|_1\ll U^{1/2}\).

If \(CU\le |t|/2\), the block is \(O(N^{q-\sigma}U^{1/2}\log^C T_0)\) by the transform bound at distance \(\gg T_0\) from zero and the rapid tail. For \(U\gg T_0\) or \(U\asymp T_0\), it is \(O(T_0 N^{q-\sigma}U^{-1/2}\log^C(2+U+T_0))\), by integrating the transform bound over \(|v|\le CU\). Summing the geometric dyadic ranges at \(N\asymp T_0^{1/\theta}\) gives at most \(T_0^{\max(0,\,1/2+(q-\sigma)/\theta)}\log^{C'}T_0\). In particular all the errors are \(O_{\delta,\epsilon}(T_0^{1/2+\epsilon})\). This proves the needed bound for the actual discontinuous prime sum.

On \(1/2<\sigma<\beta\), \(A(\sigma)>1/2\), so the kernel asymptotic dominates every error for sufficiently small \(\epsilon\). The same holds in each individual log derivative by §2 and the bound for \(P'/P\). Horizontal integration from \(2+it\), where the Euler logs are bounded, gives order at most \(A(1/2)\) for both products. Conversely an order strictly smaller would bound their log derivatives at interior lines close to \(1/2\) by the same smaller power with arbitrarily small slack, by the disk argument in §4. This contradicts the kernel asymptotic. Both products therefore have **exact half-plane order** \(1/2+(\beta-1/2)/\theta\). This is a statement about the order on closed interior strips as they approach the boundary. [Carbon's analytic claim and its numerical test](../checks/carbon_redteam_w17_fable_check.py#L113-L126)

## 4. Sharp Wall 3A growth boundary

**Upper theorem.** Suppose the signed products of §2 are holomorphic and zero-free on \(\Re s>\sigma_*=1/2\) and have order at most \(a\ge0\) in the sense of §2. Then for every \(\epsilon>0\),
\[
                S(X)\ll_\epsilon X^{(a+\sigma_*)/(1+a)+\epsilon}.
\]
This requires only the first-prime trace difference, bounded prime-power coefficients, and the stated analytic hypotheses. In particular it applies even if the vertical growth assumption is only \(\log^+|L_\pm|=O_\delta((\log T_0)^B)\) with arbitrarily large fixed \(B\).

Choose the analytic logarithm normalized by the absolutely convergent Euler logarithm at \(2+it\). On a disk centered there with radius \(2-\sigma_*-\delta/4\), its real part is bounded above by the assumed power. Borel–Carathéodory on a slightly smaller disk bounds its modulus by that power plus the bounded value at the centre. Cauchy's estimate on a further smaller disk controls its derivative for \(\sigma_*+\delta\le\sigma\le2\). The radii may be chosen for each fixed small \(\delta>0\), and absolute convergence covers the rest. By the trace identity, \(D(s)\ll_{\delta,\eta} T_0^{a+\eta}\) there. The same argument preserves a fixed log power if that is the input.

Let \(\varphi\) be a smooth probability density supported inside \((0,1)\), and average \(S(Xe^{hu})\) against it, \(0<h\le1\). Its difference from \(S(X)\) is \(O((Xh+1)\log(2X))\) by counting integers in the short interval. The Perron kernel of the average is
\[
       X^s s^{-1}\int_0^1\varphi(u)e^{hsu}\,du .
\]
This follows by Mellin inversion on the absolutely convergent line. Repeated integration by parts bounds the integral by \(O_k((1+h|t|)^{-k})\) throughout the fixed strip. Move to \(\Re s=\sigma_*+\delta\), taking \(k>a+3\) and \(\eta\) small. The new integral is \(O_{\delta,\eta}(X^{\sigma_*+\delta}h^{-a-\eta})\), including \(a=0\) by using \(\eta>0\). There are no crossed poles. Set \(h=X^{-(1-\sigma_*)/(1+a)}\) and shrink \(\delta,\eta\) to obtain the claim. Thus order zero in the full subpower sense forces \(S(X)\ll_\epsilon X^{1/2+\epsilon}\). Changing the phase, including to an exponential of a fractional power of \(\log W\), cannot produce the requested order-zero example.

**Sharpness, including equality.** Fix \(1/2<\beta<1\), set \(a_c=(\beta-1/2)/(1-\beta)>0\) and assume \(\mathrm{GRH}(\zeta_{L_h})\). We construct actual signs on the same prime sets, extendible past any fixed prefix. Start with the true orientation \(\varepsilon_p\). Its signed prime series has \(O_\delta(\log^2 T_0)\) growth on interior strips because the ratio of the two cyclic Hecke factors over \(F_{12}\) has first-prime trace difference \(\sqrt5\,\varepsilon_p\), bounded higher prime powers, and the log-derivative estimate of §3.2. Effective Chebotarev gives, separately for either orientation and \(x\asymp X\),
\[
            \sum_{p\le x,\ \varepsilon_p=\pm1}\log p=x/5+O(\sqrt X\log^2(2X)).
\]
These are the only arithmetic distribution inputs to the construction.

Choose an integer \(m\ge0\) with \(m+1>a_c\). For each sufficiently large dyadic \(X=2^j\) put \(H=X^\beta,\ h=H/X\), and use \(m+2\) bins
\[
            I_i=[X+2iH,\ X+(2i+1)H),\qquad 0\le i\le m+1.
\]
The blocks at different scales are disjoint. In bin \(i\) use only primes with baseline sign \(-(-1)^i\), so a flip adds \(2(-1)^i\log p\) to the prime sum. Form the real moment matrix, with rows \(0\le k\le m\),
\[
       C_{ki}= H^{-1}\sum_{p\ {\rm eligible\ in}\ I_i}
                       (\log p)\big(\log(p/X)/h\big)^k .
\]
Each entry tends to \(\tfrac15\int_{2i}^{2i+1}u^kdu\). This follows by partial summation from the two Chebotarev estimates uniformly across each bin, since their error is \(o(H)\) and the rescaled weights have bounded variation. Expanding each maximal minor of the limit as an integral of the Vandermonde determinant over distinct ordered intervals proves strict positivity. The signed maximal minors of \(C\) therefore give a null vector \(((-1)^i q_i)_i\), where after common normalization \(c_m\le q_i\le1\) for all large \(X\), for some \(c_m>0\).

Flipping a fractional share \(q_i\) of every eligible local term would annihilate all moments through \(m\). To realize signs, enumerate eligible primes in each bin and flip the \(k\)-th when \(\lfloor kq_i\rfloor-\lfloor(k-1)q_i\rfloor=1\). Every prefix has counting error less than one relative to its fractional share. Partial summation then gives \(O(\log X)\) error in every weighted prefix. In the first bin the change in the signed sum is \(\gg H\), while the baseline increment is \(O(\sqrt X\log^2 X)\). Comparing the two endpoints proves \(|S(Y)|\gg Y^\beta\) along a sequence, regardless of the accumulated sum before the bin. This yields \(B_Y=\Omega_+(Y^{2\beta})\).

To verify the analytic gate for these signs, let \(D_X^{\rm blk}(s)\) denote the change of \(D(s)\) in this block. For \(\sigma_*+\delta\le\sigma\le2\), its absolute bound for any \(s\) is \(O(X^{\beta-\sigma})\), by the bin masses. When \(T_0h\le1\), expand \(\exp(-s\log(p/X))\) to order \(m\). Every fractional moment vanishes exactly, including its constant term. Discrete partial summation of the rounding error for \(p^{-s}\) supplies the second term in
\[
 |D_X^{\rm blk}(s)|\ll X^{\beta-\sigma}(T_0h)^{m+1}
                    +X^{-\sigma}\log X\, (1+T_0h).
\]
Thus the block sum converges normally on compact subsets of \(\Re s>1/2\), and agrees with the original prime series difference on the right. For \(X\le T_0^{1/(1-\beta)}\) sum the absolute block bounds. For larger \(X\) sum the improved bounds, using \(\beta-\sigma-(1-\beta)(m+1)<0\). The combined bound is
\[
       \ll_\delta (1+\log T_0)\big(1+T_0^{(\beta-\sigma)_+/(1-\beta)}\big).
\]
For fixed \(\delta>0\) it is \(O_\delta(T_0^{a_c})\), even with no extra power in this last bound. The same holds for the log derivatives of both modified products, using §2, and horizontal integration proves the order bound. Any finite initial change adds bounded first-power terms and absolutely bounded higher powers on each interior strip. The upper theorem excludes order \(<a_c\) for this pair. This proves equality for its joint order and gives a counterexample at the endpoint for every fixed \(\beta\). In particular \(a_c(3/5)=1/4\). Carbon's power-phase pair realizes the larger order \(11/14\) for its specified phase. There is no single positive order that protects against spikes for **every** \(\beta>1/2\).

## 5. The local invariant and semistable reduction in every characteristic

Work over \(k=\mathbb Q_p\), \(L=k(E)\), and define \(Df\) by \(df=(Df)\omega_{\min}\). For any valuation \(w\) extending the base valuation ring put \(\gamma=w(p)>0\). A scalar \(p^n\omega_{\min}^{\otimes m}\) passes the local test at \(w\) exactly when there is \(u\in L^\times\), \(Du\ne0\), with \(n\gamma\ge m\,w(Du/u)\). This is the archive's existential multiplier written in a differential frame. A uniform finite set with \(\min_u w(Du/u)\le \rho\gamma\) and a divisor \(w_*\) with \(w_*(p)=1,\ w_*(Df/f)\ge\rho\) for all \(f\) establish \(\alpha_p=\rho\), with least scalar exponent \(\lceil m\rho\rceil\) at every \(m\ge1\). Inequalities with rational multiples are taken in the divisible hull of the ordered group. This formulation works at arbitrary rank without treating the group as a subgroup of the real numbers. [Archive ring test](../../statements_only/statements_only/SharpMordellConjecture.lean#L91-L93) · [Intrinsic test](../../statements_only/statements_only/SharpMordellConjecture.lean#L407-L414) · [Scalar and pole conventions](astra_w17_polewindow_graded_lattice.md#L87-L93)

Write \(G=y^2+a_1xy+a_3y-x^3-a_2x^2-a_4x-a_6\) for any minimal integral Weierstrass equation and put
\[
 U=Dx=2y+a_1x+a_3,\quad V=Dy=3x^2+2a_2x+a_4-a_1y,\quad z=-x/y .
\]
The five rational functions \(\{x,y,U,V,z\}\) are a cover for every good or multiplicative curve. One can discard a constant member if it occurs. The following cases prove the assertion for all valuations.

* If \(w(x)<0\), the monic equation forces \(2w(y)=3w(x)\) because either strict inequality would give a unique smallest term in \(G\). Direct reduction modulo \(G\) gives
  \[
      Dz/z=(yU-xV)/(xy)=(-x^3+a_4x+2a_6-a_3y)/(xy).
  \]
  The cubic term strictly dominates, so \(w(Dz/z)=w(x)/2<0\).
* If \(w(x)\ge0\) then \(w(y)\ge0\) by integrality. At a smooth reduction of the affine point, \(U\) or \(V\) has value zero, and \(x\) or \(y\), respectively, has logarithmic rate \(\le0\). This includes reduction to a nonclosed point. It covers every affine centre for good reduction, including supersingular good reduction at 2 and 3.
* At an ordinary double point both derivatives vanish in the residue field. Their derivatives satisfy
  \[
   \binom{DU}{DV}=
     \begin{pmatrix}a_1&2\\6x+2a_2&-a_1\end{pmatrix}\binom{U}{V}.
  \]
  Its determinant \(-a_1^2-4a_2-12x\) is a unit there. In fact its negative is the discriminant of the tangent quadratic, including in characteristic 2. Both the matrix and its inverse are integral in the valuation ring. The minimum of the two component values is therefore preserved. If both log rates increased strictly above zero this minimum would increase, a contradiction. Thus \(U\) or \(V\) is the required witness, including at a nonsplit node. This avoids choosing lifts of the tangent directions.

For the opposite bound use the generic point of the integral special fibre of the minimal Weierstrass cubic. Its affine coordinate ring modulo \(p\) is geometrically integral in both cases. Localization at \((p)\) is a DVR with uniformizer \(p\), since it is a one-dimensional Noetherian local domain with principal maximal ideal. The displayed derivation preserves it and kills \(p\), so for \(f=p^h u\) with \(u\) a unit, \(w_*(Df/f)\ge0\). The finite cover applied to this same divisor attains equality. This proves \(\alpha_p=0\) for every semistable minimal model. The concurrent Lane 2 treatment uses the same pair of derivatives at ordinary dyadic centres. [Lane 2 semistable calculation at `02e4a64`](astra_w17_wild_mason_and_frey_rival3p.md#L141-L161)

The good condition is \(v_p(\Delta)=0\), and \(v_p(c_4)=0\) detects the multiplicative case when \(v_p(\Delta)>0\).

### 5.1 Carbon's original two Frey witnesses, the lattice and the examples

On \(Y^2+XY=X^3+a_2X^2+a_4X\) in the stated Frey family, \(a_2,a_4\) are integral and \(a_4\ne0\). If \(w(DX/X)=w(1+2Y/X)>0\), write \(a=w(X),\ b=w(Y)=a-\gamma,\ c=w(a_4)\ge0\). The left side of the curve equation then has value \(2a-2\gamma<2a\). On the right the \(a_2\)-term cannot supply it. A tie \(3a=c+a\) forces \(a=c/2\ge0\), when neither tied term can supply it either. Thus \(a=-2\gamma,\ b=-3\gamma\) or \(a=c+2\gamma,\ b=c+\gamma\). In \(DY=3X^2+2a_2X+a_4-Y\) the unique smallest term is respectively \(3X^2\) or \(a_4\). Both give \(w(DY/Y)=-\gamma\). This proves Carbon's exact two-function statement, with its possible cancellation checked explicitly.

The slope on the scalar line alone would not imply the asserted evaluation formula. In the pole space \(H^0(E,\mathcal O(mO))\omega^m\), the exact semistable lattice has basis
\[
                    X^iY^j\omega^m,\qquad j=0,1,\quad i\ge0,\quad 2i+3j\le m .
\]
These monomials have distinct pole orders and form a field basis by the monic equation and the pole orders at \(O\). At the generic vertical DVR their reductions are independent over the residue field because the reduced monic quadratic in \(Y\) still generates the defining ideal. Thus logarithmic integrality requires every coefficient to be integral. Conversely the monomials have nonnegative value on the integral affine chart, where the witnesses above suffice. At \(w(X)<0\) their values \((2i+3j)w(X)/2\) are at least \(m\,w(Dz/z)\). A common witness in each chart works for any integral sum. This also proves the lattice statement over the rational base for the Frey equations.

For \(q\ne O\) set \(\lambda_p(q)=\tfrac12\log\max(1,|X(q)|_p)\) and use \(\omega(q)^m\) as evaluation frame. At integral \(X(q)\) the constant monomial attains norm 1. At negative \(v_p(X(q))\) a monomial of exact pole order \(m\) exists for every \(m\ge2\) and attains \(\exp(m\lambda_p(q))\). Degree one has only the constant. Therefore \(M_p(1,q)=0\) even when \(\lambda_p(q)>0\), and \(M_p(m,q)=m\lambda_p(q)\) for \(m\ge2\). The same proof applies at every semistable prime. Replacing the frame by \(\omega_{\min}/2\) multiplies its dual derivation by 2, shifting the dyadic scalar slope by \(+1\). [Evaluation convention](../wave-16/astra_w16_audit_6p4_duality_and_z5.md#L100-L106)

| Curve, with the displayed orientation | \(c_4,\Delta_{\min}\) | at 2 | \(N,\ g(X_0(N)),\ m_f,\ v_2(m_f)\) |
|---|---|---|---|
| \(y^2=x(x+1)(x-8)\) | \(1168,82944\) | III*, \(d=10,\ f=3,\ \mathrm{Sw}=1\) | \(24,1,1,0\) |
| \((A,B,C)=(-5,32,27)\) | \(889,72900\) | \(I_2,\ \mathrm{Sw}=0,\ \alpha=0\) | \(30,3,2,1\) |
| \((A,B,C)=(-1,64,63)\) | \(4033,63504\) | \(I_4,\ \mathrm{Sw}=0,\ \alpha=0\) | \(42,5,4,2\) |

In the first row \(d<12\) gives minimality. At 2 the singular point is the origin. Set \(y=Y+x\) to get coefficients \((2,-8,0,-8,0)\). Tate's auxiliary cubic is \(T^3\bmod2\), its triple root is zero, the following quadratic has a double root at zero, and \(8\parallel a_4\) exits at III*. Ogg's formula gives \(10+1-8=3\). The odd part of the discriminant is \(3^4\) and \(c_4\) is a 3-adic unit. By modularity the first Frey curve supplies a level-24 newform. The genus-one modular curve has its own Jacobian as its optimal quotient, of modular degree one. For the last two rows the coefficients are \((1,(B-A-1)/4,0,-AB/16,0)\) and \(\Delta=(AB(A+B))^2/256\). Coprimality of \(c_4,\Delta\) gives their squarefree conductors. The verifier recomputes the last two optimal degrees from the saturated left and right integral Manin eigenspaces, whose pairing has elementary divisors \((2,2)\) and \((4,4)\) respectively. These degrees refer to the optimal newform quotient. [Exact modular-symbol computation](../checks/front2_fable_check.py#L1034-L1129)

The equal scalar slope with different modular-degree valuations refutes recovery of the coefficient-prime invariant from this base-place slope. Carbon's further assertion that congruence modulo \(2^8\) gives isomorphic local curves fails for \(A=-1,\ B=32\) or \(288\), \(C=B-1\). The oriented triples are congruent modulo 256, yet their \(j\)'s are \(979146657/3844\) and \(564727473247393/26687556\). In particular neither this congruence nor the discrete reduction label specifies the local isomorphism class.

## 6. Tame additive reduction and the all-prime classification

### 6.1 Upper cover and lower divisor for all eight families at \(p\ge5\)

Use a minimal short equation \(y^2=x^3+Ax+B\), \(d_p=v_p(\Delta_{\min})\), and \(v_p(0)=+\infty\). Set
\[
      \rho=\min\{v_p(A)/4,v_p(B)/6\},\qquad
      k'=k(\pi),\quad \pi^e=p,\quad c=\pi^{e\rho},
\]
where \(e\) is the denominator of \(\rho\) in lowest terms. The small integer \(e\) divides 12. For potentially good reduction, \(v_p(j)\ge0\) together with \(c_4=-48A,\ \Delta=-16(4A^3+27B^2)\) gives \(d_p=\min(3v_p(A),2v_p(B))=12\rho\). In a tie, extra cancellation would make \(v_p(j)<0\). After \(x=c^2X,\ y=c^3Y\), the integral equation
\[
       Y^2=X^3+(A/c^4)X+B/c^6
\]
has unit discriminant. If \(v_p(j)<0\) and reduction is additive, cancellation forces \(3v_p(A)=2v_p(B)\), and short minimality and additivity force the pair \((2,3)\). Thus \(\rho=1/2\). The integral cubic with coefficients \(A/p^2,B/p^3\) has unit \(c_4\) and discriminant exponent \(n=d_p-6=-v_p(j)>0\) over \(k\). It is the quadratic twist with multiplicative reduction \(I_n\). Its base change to \(k(\sqrt p)\) has type \(I_{2n}\) in that field's integral normalization.

Here are the actual cover and divisor in **each** row. Put
\[
       {\cal U}=\{x,\ y,\ -x/y,\ 2y,\ 3x^2+A\},\qquad
       w_\rho\!\left(\sum_{i\ge0,\ j=0,1}a_{ij}x^iy^j\right)
           =\min_{a_{ij}\ne0}\big(v_p(a_{ij})+(2i+3j)\rho\big).
\]
Repeating \(y\) up to a constant is harmless. The good rows need only \(x,y,-x/y\). The node uses \(2y,3x^2+A\) as available. The table's short-model conditions are the usual \(p\ge5\) Tate classification. In the two starred cancellation tests \(A_0=A/p^2,\ B_0=B/p^3,\ d_0=v_p(4A_0^3+27B_0^2)\).

| Kodaira type | \(v_p(A),v_p(B)\) and additional test | \(d_p\) | \(\rho=\alpha_p\) | lower weights \(w_\rho(x),w_\rho(y)\) |
|---|---|---:|---:|---|
| II | \(\ge1,1\) | 2 | \(1/6\) | \(1/3,1/2\) |
| III | \(1,\ge2\) | 3 | \(1/4\) | \(1/2,3/4\) |
| IV | \(\ge2,2\) | 4 | \(1/3\) | \(2/3,1\) |
| \(I_0^*\) | \(\ge2,\ge3,\ d_0=0\) | 6 | \(1/2\) | \(1,3/2\) |
| IV* | \(\ge3,4\) | 8 | \(2/3\) | \(4/3,2\) |
| III* | \(3,\ge5\) | 9 | \(3/4\) | \(3/2,9/4\) |
| II* | \(\ge4,5\) | 10 | \(5/6\) | \(5/3,5/2\) |
| \(I_n^*,\ n\ge1\) | \(2,3,\ d_0=n\) | \(6+n\) | \(1/2\) | \(1,3/2\) |

**Upper proof.** Extend the given valuation \(w\) of \(k(E)\) to the finite constant extension, retaining the ordered embedding of its value group. The relation of differential frames is \(\omega_{\min}=c^{-1}\omega'\), hence \(D=cD'\) on the enlarged field. The functions from §5 in scaled coordinates \(X,Y,-X/Y,2Y,3X^2+A/c^4\) are constant multiples of the five listed functions over \(k\). Logarithmic derivatives ignore those constants. The semistable cover on the new equation gives a rate \(\le w(c)=\rho\,w(p)\) for an original rational function. Restriction preserves the inequality. This proves the finite witness assertion, including potentially multiplicative nodes of arbitrarily large thickness.

**Lower proof.** Localize the scaled model at its generic special-fibre point, normalize its divisorial valuation by \(w(p)=1\), and restrict it to \(k(E)\). To compute this restriction, divide a polynomial in the displayed pole basis by a constant of its minimum weight in \(k'\). Its reduction is a nonempty linear combination of \(X^iY^j,\ j=0,1\). These are independent as in §5, also on the nodal cubic. This gives the formula for \(w_\rho\), extended to fractions by subtraction. The restriction is again divisorial since its group is discrete of finite index in the one upstairs and its residue field has transcendence degree one (the upstairs residue extension is finite). Equivalently this is the vertical divisor on a model obtained by normalizing the weighted chart. \(D'\) preserves the generic DVR and kills its constant uniformizer. Thus \(w_\rho(Df/f)\ge\rho\) for **every** base rational function \(f\ne0\) with \(Df\ne0\). Equality already holds for \(f=x\) since \(2Y/X\) is generically a unit. This completes both inequalities, and all scalar ceilings, for every row. Integral Weierstrass coordinate changes transport the witness functions, and a unit rescaling of a minimal differential has zero cost at every valuation.

The family \(A=-3p^2,\ B=p^3(2+p^n)\) realizes every \(n\ge1\) for every \(p\ge5\), since \(4(-3)^3+27(2+z)^2=27z(4+z)\). It explicitly refutes the extension of the value \((6+n)/12\) to the potentially multiplicative rows.

### 6.2 The residue-characteristic boundary

In general define the stable slope in the original frame by
\[
       \alpha_{\rm st}=\frac{d_p-\max(0,-v_p(j))}{12}
                 =\min(d_p/12,\ v_p(c_4)/4).
\]
The good and nodal proofs already cover all semistable primes. For clarity about the phrase “wild dyadic”, tame **additive** reduction at 2 must also be accounted for. The following tame descent proves the needed upper bound without relying on a Kodaira label.

Suppose \(E/k\) has potentially good reduction and wild inertia acts trivially. Let \(e\) be the finite inertia image order, prime to \(p\). Over \(k'=k(p^{1/e})\) the tame inertia generator restricts to its \(e\)-th power, giving good reduction by Néron–Ogg–Shafarevich. The field has degree \(e\), including if it is non-Galois. Write good coordinates over it as
\[
      X=(x-r)/u^2,\qquad Y=(y-sx-t)/u^3,\qquad v_p(u)=d_p/12.
\]
Over a common normal closure every conjugate gives another good equation. The isomorphism between two integral minimal good equations has integral translations and shear and unit scale (uniqueness of the minimal Weierstrass model, equivalently the integral change-of-variables theorem). Using the **same** denominators \(u^2,u^3\), each \((x-r^\tau)/u^2\) is \(X\) plus an integral constant, and each \((y-s^\tau x-t^\tau)/u^3\) is \(Y\) plus an integral multiple of \(X\) and an integral constant. Indeed multiplying the conjugate scaled coordinates by the appropriate powers of \(u^\tau/u\) preserves integrality and restores their leading coefficients to one. Average over the \(e\) embeddings. Division by \(e\) is integral. The averaged coordinates are an integral unipotent change of \((X,Y)\), with integral inverse, so still give good reduction and the same frame. Their numerators \(f=x-\operatorname{Tr}(r)/e,\ g=y-(\operatorname{Tr}(s)/e)x-\operatorname{Tr}(t)/e\) belong to \(k(E)\). The three functions \(f,g,-f/g\) descend the good cover. Restriction of the generic divisor gives the matching lower bound by the same DVR argument. Hence \(\alpha_p=d_p/12\) at every tame potentially good prime, including 2.

Potentially multiplicative additive reduction has ramified quadratic splitting character (a Tate curve up to this twist), which is wild at 2. Thus no tame additive dyadic case escapes the preceding paragraph. For instance \(y^2+2y=x^3\) scales to \(Y^2+Y=X^3\) with \(u^3=2\), giving \(1/3\) and Swan zero. The scaled equation itself has good supersingular reduction and slope zero. Both have \(c_4=0\). The condition \(v_2(c_4)>0\) alone does **not** characterize wild additive reduction.

Wave 13 N1 gives \(\alpha_3=\alpha_{\rm st}+\mathrm{Sw}_3/12\) on every additive fibre at 3. Its Tate normal forms, derivative inequalities and divisorial constructions apply to a 3-adic coefficient DVR with \(v(3)=1\), including coefficients in \(\mathbb Q_3\). For its \(I_n^*\) clause one can use §5 after the quadratic scaling of the translated long equation with \(v_3(a_2)=1,v_3(a_4)\ge3,v_3(a_6)\ge4\). Taking \(c=\sqrt3\) gives a node with \(a'_2\) a unit, so the finite derivative witnesses descend. Combining N1 with §§5–6.1 and tame descent proves that **a deviation anywhere over \(\mathbb Q_p\) implies \(p=2\), additive reduction, and nontrivial wild inertia**. Actual deviation occurs, for example on \(y^2=x^3-x\), with \(7/8-(6+3)/12=1/8\). Other wild curves in §1 satisfy the formula exactly. [Wave 13 proof and its two local cases](../wave-13/fable_audit_w13_p01_p06_swarm.md#L42-L69) · [Dyadic lower and upper certificate](astra_w17_polewindow_graded_lattice.md#L122-L151)

## 7. H2 in the pure ring and the three qualifications to Lemma R

**Fixed-characteristic ring theorem.** In \(R=\mathbb F_p[t]\), the subring \(B=R^p\) is defined by \(\exists z,\ b=z^p\), and is exactly \(\mathbb F_p[t^p]\). A power-basis generator is specified by unique \(B\)-coordinates \(r=\sum_{j=0}^{p-1}b_j u^j\) for every \(r\). The formula uses only ring operations at fixed \(p\), and the generator \(t\) proves existence. Relative to any such \(u\), define \(D_u r=\sum_{j=1}^{p-1}jb_j u^{j-1}\). This is a derivation since the sole relation in \(B[U]\) is generated by \(U^p-u^p\), which has derivative zero. To identify it externally, differentiate the expression \(t=\sum b_j u^j\) to obtain \(1=u'(t)\sum j b_j u^{j-1}\). Therefore \(u'\in R^\times=\mathbb F_p^\times\), and the chain rule gives \(D_u=(u')^{-1}d/dt\) on all of \(R\). The operator depends on \(u\) only through a constant unit, which gives all choices the same divisor. Equivalently quantify existentially over such \(u\) to define its numerator ideal. Principal prime divisors and the radical of a principal ideal are intrinsic ring data.

For \(p=3\), write \(h=(t^2+1)^3,\ u=2t+h,\ a=t^3(t^4+t^3+1),\ b=1,\ c=a+1\). The actual coordinates are
\[
      a=(t^6+t^3+t^6h)+(2t^6)u,\qquad D_u a=2t^6,\qquad u'=2 .
\]
Let \(g=t^4+t^3+1\). It is squarefree since \(g'=t^3,\ g(0)=1\). Also \(c'=t^6,\ c(0)=1\), so \(c\) is squarefree and prime to \(a\). Hence \(\operatorname{rad}(ac)=tgc\) in the monic convention. The monic associate of \(D_u a\,\operatorname{rad}(ac)/(ac)\) is \(t^4\). Its affine divisor is \(4[0]\) and its principal divisor on the complete line is \(4[0]-4[\infty]\). This establishes the claimed output in the fixed positive-characteristic signature. The existence of a simultaneous characteristic-blind algorithm is a separate question. [Fable's numerator convention](../wave-16/fable_review_w17_phase4_and_listb.md#L38-L46) · [Original ring verification](../checks/carbon_redteam_w17_fable_check.py#L147-L156)

**Lemma R.** Let \(r=G/D\in\mathbb Q(x,y)\) be reduced. Suppose that outside a proper closed set, at all coprime integral pairs with \(ab(a+b)\ne0\), \(\operatorname{rad}(ab(a+b))r(a,b)\) is integral. Then \(r\in\mathbb Q[x,y]\).

Clear rational contents and discard their finitely many primes. If a nonconstant irreducible factor \(\pi\) of \(D\) differs from \(x,y,x+y\), take a geometric irreducible component of \(\pi=0\) over a finite normal coefficient field. No such component divides \(Gxy(x+y)\), by conjugacy and coprimality. Outside finitely many primes, geometric integrality and this noncontainment persist under reduction (good reduction of the component and its proper intersections). At arbitrarily large completely split rational primes \(\ell\), Lang–Weil gives an \(\mathbb F_\ell\)-point on the component avoiding these intersections. To construct a coprime lift outside the prescribed exceptional set, choose a nonzero integer \(a\) in its residue class avoiding the finitely many exceptional vertical lines, then choose \(b\) in its class with \(b\equiv1\) at the prime divisors of \(a\) away from \(\ell\), avoiding the finitely many exceptional values on that line. The denominator is divisible by \(\ell\), the numerator and radical are units there, a contradiction. This lifting need not ask the residue point to avoid an exceptional set that contains the entire component.

If the denominator factor is one of the three lines, take a nonorigin residue point on it with \(G\) a unit. Lift modulo \(\ell^2\) so its linear equation vanishes modulo \(\ell^2\) while the other two are units. The same CRT choice gives coprime integer lifts off the exceptional set, since when \(\ell\mid a\) the prescribed \(b\) is already a unit there. The radical pays exactly one \(\ell\) versus a denominator of order at least two. This eliminates every nonconstant denominator.

1. **Rational content and zeros.** For \(r=(x-y)/6\), parity ensures \(2\mid ab(a+b)\). Modulo 3, if neither \(a,b,a+b\) vanishes then \(a=b\ne0\). Thus the radical times \(r\) is integral on the entire nondegenerate primitive locus. For nonzero \(r=P/M\) with integral \(P\), one has \(|r|\ge1/M\) exactly where \(P\ne0\). The nonvanishing qualification matters even for nonzero polynomials. For instance \(P=x-y^2-1\) vanishes at every \((m^2+1,m)\). Degenerate triples need a separate convention for \(\operatorname{rad}(0)\).
2. **Algebraic branches.** For a fixed irreducible algebraic function over \(\mathbb Q(x,y)\) of degree \(>1\), clear denominators and restrict to the open where the cover is finite separable. Rational-root specializations form a thin set. The quantitative integer-box form of Hilbert irreducibility says such a thin subset of \(\mathbb A^2(\mathbb Q)\) has density zero among integral pairs. Primitive pairs have density \(1/\zeta(2)\), preserved after removing a proper closed set. Requiring a rational value on all these pairs forces degree one, where Lemma R applies. This argument needs the rational-output and uniform-domain assumptions. An arbitrary selection among components of a reducible relation may switch rational branches.
3. **Arithmetic bypass.** \(1/\operatorname{rad}(ab(a+b))\) satisfies the integrality clause identically, and is not a rational-function expression on the primitive locus. For example the values on \((1,p)\) are positive and tend to zero, impossible for a nonzero polynomial on that line. The same argument works on a nonexceptional fixed line \(a=a_0\ne0\), taking primes \(p\nmid a_0\). The real-height and transfer hypotheses remain independent requirements of the proposed carrier. [Lemma R as stated by Fable](../wave-16/fable_review_w17_phase4_and_listb.md#L38-L46) · [Carbon's qualifications](../wave-16/carbon_redteam_w17_phase4_and_fable_audit.md#L22-L26)

## 8. Gate C strength ledger

In the table, **Z** means `ZFC =>` the stated theorem, counterexample or implication, using none of the five conjectures as input. **N** means a narrow class impossibility proved in ZFC. A dash in an anchor column means no dependence or reverse implication is asserted for that anchor. These are logical arrows for the stated results, without an assertion of metamathematical independence. **ERH** below is the archive's universal Dedekind-zeta statement. It implies the single-field GRH needed for the two constructions by specialization. The analytic obstruction with assumed product bounds is unconditional as an implication.

| Result in this report | Gate C | AbcInequalityRationals | Wave 1 Axiom D | ExtendedRiemannHypothesis | ArtinHolomorphy | DedekindConjecture |
|---|---|---|---|---|---|---|
| §1 division fields, odd-defect invariance, filtrations and Swans | Z | — | — | — | — | — |
| §1 control with \(Q_8\) and with/without excess | N, explanations depending only on that inertia group | — | — | — | — | — |
| §3 greedy lemma, cosine transform, residues, Stirling and Fourier estimates with their stated inputs | Z | — | — | — | — | — |
| §3 realized prime countermodel of order \(11/14\) | conditional countermodel | — | — | `<=` ERH, only \(\zeta_{L_h}\) needed | — | — |
| §4 Perron bound, order-zero exclusion and strict subcritical impossibility | Z, N for the signed Euler products with the given growth | — | — | — | — | — |
| §4 attainment at each \(a_c(\beta)\) by genuine sign choices | conditional countermodel | — | — | `<=` ERH, same specialization | — | — |
| §§5–6 every semistable slope, scalar ceiling, pole lattice and evaluation including \(m=1\) | Z | — | — | — | — | — |
| §5 Frey two-witness theorem, levels \(24,30,42\), congruence counterexample | Z, N for recovering \(v_2(m_f)\) from \(\alpha_2\) | — | finite instances only | — | — | — |
| §6 all seven potentially good tame rows, \(I_n^*\), tame descent and localization of failure using N1 | Z | — | — | — | — | — |
| §7 Frobenius basis derivation and divisor, rational-denominator example and arithmetic bypass | Z | — | — | — | — | — |
| §7 Lemma R and Hilbert extension with rational outputs | N for fixed rational or irreducible algebraic formulas on the primitive locus | — | — | — | — | — |

For the **true** representations, holomorphy of both members is the local pair instance of Artin holomorphy. The artificial signs preserve the prescribed local pair and its product. Their counterexamples are to sufficiency of analytic gates and give no counterexample to Artin, ERH, or Dedekind. Likewise the Frey degrees do not supply a uniform modular-degree bound. The global identification of the Frey Axiom D target with a familywise abc bound is the prior Wave 1 comparison, and the printed archive specifies a concrete abc constant. No new equivalence to any universal anchor is claimed here. [Gate C definitions](../../STRENGTH_LEDGER.md#L12-L33) · [Rational abc constant](../../statements_only/statements_only/AbcInequalityRationals.lean#L40-L49) · [ERH quantifiers](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) · [Artin quantifiers](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L53) · [Dedekind's two clauses](../../statements_only/statements_only/DedekindConjecture.lean#L10-L24)

## 9. Lists for independent review

**List A · Technical uncertainties and scope limits**

1. **True orientation and the critical line.** GRH for the fixed splitting field is an input to the two prime constructions. The estimates use closed interior strips. Uniform bounds on the boundary and an unconditional realization on these exact two Chebotarev classes remain separate questions.
2. **Wild dyadic law.** The restriction on where the formula may fail is exact. A general formula for the excess within the wild additive locus remains open, including any claimed characterization by filtered inertia.
3. **Global arithmetic and the archive.** Lemma R excludes a specified class and the Frey examples distinguish two invariants. The uniform Axiom D height bound, characteristic-blind H2 obstruction and a common theorem implying all 41 statements remain open.

**List B · High-impact load-bearing claims**

1. **Odd-defect rigidity.** The Eisenstein basis and the parity obstruction persist under unramified base change and independently give all three Swans.
2. **Actual Euler products.** The weighted Chebotarev Fourier estimate repairs the step from an entire model kernel to order \(11/14\) for the discontinuous prime products.
3. **Exact fixed-\(\beta\) threshold.** Smoothed Perron excludes every order below \(a_c\), and alternating moment cancellation with deterministic prime flips attains equality under the stated GRH.
4. **Finite local certificates.** The Hessian at a node and the scaled generic divisor give every semistable and \(p\ge5\) tame value. Tame trace descent also covers dyadic additive Swan zero.
5. **Frey and Frobenius.** Degree one, the modular-symbol examples, the modulo-256 counterexample and the \(t^4\) numerator determine the exact strength of Carbon's remaining two claims.

## 10. Custody and execution receipts

The tar is 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Its 41 regular Lean members contain 314,896 source bytes. The verifier checks exact member names and bytes against the checkout and the pinned Git blob identities and verifies the supplement's parent and archive-tree equality. The run used CPython 3.14.6 and SymPy 1.14.0 with bytecode writes disabled. The archive was read without extraction. The mathematical arguments for all valuations, oscillatory integrals, asymptotics and prime-block existence are on paper. The checker verifies the indicated exact identities, finite certificates and mutations.

| Pinned input | SHA-256 of exact input bytes |
|---|---|
| Carbon report, `90bb9c0` | `8ebca04eb53f86e8359d216c3dfb493edeee5d50d947158a062d11ab0c5df59f` |
| Carbon verifier, `90bb9c0` | `8e540b45524aae1d475226f03e8d868b8e4c039d0e092a15813fc23650660d4d` |
| Fable report, `1782802` | `e27c6e58d31acaf52d74d4dc81188d75702b010f12d7e6530f0fec7033ac8cb1` |
| Strength ledger, `208f74c` | `4d77c967777c4b4435472bf72cf820572a27d0d869e546bf6e5d44f29dc6a8ec` |
| Manin helper, `42dec60` | `77ed8e0e15705d0aaf24c0dc717d1aece63e998b9d30be521ea6d3f6ebd0ddee` |
| This audit's verifier | `d64a2d6a261ee85cfbaa98861549e40d5a9fb52549628f60c03f253d5748340c` |

Run `uv run --offline --with sympy python3 -B attacks/checks/astra_w17_audit_carbon_and_tame_alpha_check.py --selftest`. The optional `--checkpoint PATH` chooses a durable state file that can be reused with `--resume`. Each stage has a 15-second `SIGALRM`. Resume rechecks custody, input identity, software versions, and receipt integrity. Timings below are monotonic nanoseconds. The digests cover the canonical JSON **results** and exclude timings.

| Stage | Fresh ns | Result SHA-256 |
|---|---:|---|
| custody | 83,993,042 | `a367abee4bca63d97913a50a8f60b1cad3f103296645c6c7a626b1396c47b2e0` |
| ramification | 78,100,542 | `f4e4e0e7aee90338906dcf92313fae795366ff3f2119f819193fa547914e3fad` |
| analytic identities | 59,155,792 | `c9751c8109dd0e00d9b5d81673e4ca0fdfe81fc4413a4d9191f8c2f544e9e971` |
| local identities | 9,038,084 | `35c9e84ef7441eb502e4da5133fb63bf24303d2cbab912af67c937b44a88fc66` |
| Frey examples | 10,202,083 | `30ec5ab40329520821f9674b28e659e90bc6a76c7846b63a4f8e698a9c94d720` |
| tame rows | 4,294,708 | `dac8e04d796b170835002e5bac54631fd6a55c55fbfc05ec372753c644e19bab` |
| ring | 1,940,833 | `9573248c650c25c491de064db5390a61fed80897918f84e8db768cdf48c54008` |
| self-test, 10 rejected mutations | 46,958,250 | `025909dba69f5abad4cf30d7808624cef2b51dd07b92642e6264e3b4cbb44f1b` |

The fresh run including self-test took **296,173,000 ns** internally and 0.53 s process wall time. Resume took **101,105,000 ns** internally and 0.33 s process wall time, including fresh custody and six reused mathematical stages. Both exited 0. The negative controls change the archive digest, uniformizer, defect assignment, parity, residue sign, moment vector, infinity sign, modular degree, starred slope and Frobenius numerator. [Executable verifier](../checks/astra_w17_audit_carbon_and_tame_alpha_check.py)

A separate batched Git read compared all 314,896 bytes literally between tar members, pinned blobs and checkout files. The inbox submission has 21 lines and 2,465 bytes, SHA-256 `edfd4a1a468297191227458097a8b2b027d25deb267036d034e001009806da69`. The verifier has 414 lines and 18,203 bytes. The required `uv run --offline --with sympy python3 -B wiki/tools/validate_wiki.py --math` exited 0 in 15.46 s wall time, with 13 attack checks, the arithmetic framework and B13 certificate passing, 41 inventory rows and zero broken internal links. The operator-specified privacy scan reported zero matches across the three deliverables. *Published inbox entry* *(private archive)*
