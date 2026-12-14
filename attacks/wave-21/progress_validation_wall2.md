# Wall 2 validation: pole mass, local scope, and a single-scale sign test

13 December 2026. Source snapshot: `570b3e1cbc03c5ec64b7b668ba3af55c96e4e85a`.

**Result.** The two-shift Euler detector is valid under its stated analytic inputs. Its simple-pole mass is exactly pi; positive zero orders disappear; a pole of order d has the explicit leading constant in (3). Local inverse-Euler polynomiality is exactly cyclic genuineness at unramified primes. The word *unramified* is essential: the S3 example in section 1.4 fails at a ramified prime despite passing every cyclic test.

**New reduction relative to the reviewed reports.** Completing the L-function removes its regular real logarithmic-derivative background on the critical line. A negative-part integral then counts poles, with multiplicity, using one radial shift and a finite sum of rational local logarithmic derivatives. Under the same square-root prime-sum hypothesis, epsilon = 1/k and prime cutoff X = k^(5k) give an explicit uniform error tending to zero. This avoids expanding the finite Euler ratio into an enormous Dirichlet series. The remaining arithmetic sign inequality is open. No Artin or Dedekind closure, Lean certification, or counter increase follows.

Sources reviewed: [Track 1, section 1.4](../wave-20/astra63_w20_track1_atg_core_dissection_and_3wall_engine.md), [local-Euler theorem 2B](../wave-20/carbon_w20_atg_core_dissection_and_common_theory.md), [two-window signed mass, section 1.5](../wave-20/astra63_w20_hindsight_archaeology_persistent_dreamers.md), and [live guards](../wave-20/ACTIVE_ERRATA.md). The two-shift detector and triangular kernel are prior results being audited here; the completed single-scale reduction and ramified counterexample are additions to those sources.

## 1. LOAD-BEARING PROVED

### 1.1 Analytic hypotheses and the two-shift approximation

[implication | independent_audit | class] Work first over Q. For a genuine finite-image Artin representation with character chi, no trivial constituent, and dimension D, write

\[
 P_p(u)=\det(1-u A_p),\qquad
 L(s)=\prod_p P_p(p^{-s})^{-1}\quad(\Re s>1).
\]

Here A_p is Frobenius on inertia invariants. Its eigenvalues have modulus one and its degree is at most D. A fixed virtual character is also allowed if D is replaced by the sum of the dimensions of its positive and negative constituents, counted with absolute multiplicity. Assume meromorphic continuation and the explicit character bound

\[
 A(x):=\sum_{p\le x,\ p\text{ unramified}}
       \chi(\operatorname{Fr}_p)\log p,
 \qquad |A(x)|\le C\sqrt{x}(\log x)^2\quad(x\ge2).                 \tag{CB}
\]

The reviewed report invokes fixed-field effective Chebotarev under its imported ERH to obtain (CB). The implications below take (CB) as their precise analytic input; finite Python checks do not establish it. A trivial constituent would give a main term of order x and must be removed or treated separately.

For a fixed compact t-interval, put s_t = 1/2 + it, a = 1/k, b = 1/k^2, X = exp(k^3), and

\[
 J_k(t)=\prod_{p\le X}\frac{P_p(p^{-s_t-a})}{P_p(p^{-s_t-b})}.
\]

Then, uniformly on that interval,

\[
 J_k(t)=\frac{L(s_t+b)}{L(s_t+a)}(1+O(e^{-k/2})).                \tag{1}
\]

**Tail proof, including prime powers.** With epsilon > 0, H = log X, and s = 1/2 + epsilon + it, partial summation applied to A gives

\[
 \left|\sum_{p>X}\chi(\operatorname{Fr}_p)p^{-s}\right|
 \le C X^{-\epsilon}
 \left[H+|s|\left(\frac H\epsilon+\frac1{\epsilon^2}\right)
                 +\frac1\epsilon\right].                    \tag{2}
\]

All omitted powers of order at least two in log L have total absolute value at most a constant depending on D times X^(-2 epsilon)/epsilon. Indeed, sum the geometric tail at each p and then compare sum_{p>X} p^(-1-2 epsilon) with the integer integral. Every ramified prime is included for all sufficiently large k. At epsilon = b, (2) is O(e^(-k) k^5); the higher powers cost O(k^2 e^(-2k)). Apply this to the two logarithms and exponentiate. The equality with the meromorphic L-function follows first for real part above one and then by analytic continuation in the half-plane where these logarithmic series converge. In particular, (CB) is already strong enough to give nonvanishing and regularity to the right of the line; no pole-free assumption on the line is used.

For a number-field base, either use prime ideals with their norms and the corresponding bound or induce to Q and group at rational primes. The constants then depend on the fixed field and representation. The comparison does not justify replacing norm cutoffs by rational-prime cutoffs without this regrouping.

There is harmless slack in the original cutoff. With X = k^(6k^2), the same proof gives a relative error O(k^(-2) log k), which also suffices for the compact-window mass theorem. This is a truncation improvement, not an arithmetic cancellation estimate.

### 1.2 Exact mass and higher-order constant

[theorem | independent_audit | class] Let f be a nonzero meromorphic function in a neighborhood of the compact line segment under consideration. Suppose its nearby divisors lie on that line. For nonnegative continuous compactly supported W, define

\[
 R_k(t)=f(s_t+b)/f(s_t+a),\qquad
 I_k(W)=\int W(t)|R_k(t)-1|^2\,dt.
\]

If every pole in a neighborhood of the support is simple, then

\[
 \lim_{k\to\infty} I_k(W)
       =\pi\sum_{\gamma\text{ a pole}}W(\gamma).                \tag{3a}
\]

For a window containing one pole rho = 1/2 + i gamma of order d >= 1, and no other poles, the exact leading term is

\[
 k^{2-2d} I_k(W)\longrightarrow
 C_d W(\gamma),\qquad
 C_d=\int_{\mathbb R}\frac{dx}{(1+x^2)^d}
     =\pi\frac{\binom{2d-2}{d-1}}{4^{d-1}}.                  \tag{3b}
\]

In particular d > 1 and W(gamma) > 0 force divergence. If W vanishes at a higher pole, (3b) does not imply an unscaled zero limit: the rate at which W vanishes matters.

**Proof.** Near a divisor write f(s) = (s-rho)^z U(s), with z an integer and U holomorphic and nonzero. The unit ratio is 1 + O(a), uniformly. For z >= 0, the modulus of (b+iy)/(a+iy) is at most one. Its z-th power tends to one away from y = 0, so dominated convergence removes every positive zero order.

For z = -1, the principal ratio minus one is (a-b)/(b+iy), whose full-line squared integral is pi(a-b)^2/b = pi(1-1/k)^2. Its mass outside each fixed neighborhood tends to zero. For z = -d, set y = bx and divide the ratio minus one by k^d. The limit is (1+ix)^(-d). Expanding the numerator difference gives a uniform squared bound by a constant times (1+x^2)^(-1), so dominated convergence gives (3b). The beta integral gives C_d. The unit error is o(1) relative to the local L2 norm; for a simple pole it is o(1) absolutely. On the compact complement of the finitely many divisors, convergence is uniform. This proves (3a) and (3b).

The same conclusion holds for J_k in (1). If its relative error is eta_k -> 0, its weighted L2 difference from R_k is at most eta_k times the weighted L2 norm of R_k. That suffices both for bounded simple-pole mass and for the normalized higher-pole asymptotic. No lower bound on a Laurent residue is needed.

For plateau windows W_T equal to one on [-T,T], supported in [-T-1,T+1], the condition liminf I_k(W_T) < pi for every positive integer T is therefore equivalent to absence of poles on the line, once line support is known. This is a correct criterion; the arithmetic inequality itself remains unproved.

### 1.3 The finite quadratic kernel and the amount of cancellation

[theorem | independent_audit | class] For fixed k, expand the finite Euler ratio absolutely as J_k(t)-1 = sum_m c_m exp(-it log m). For any compactly supported W,

\[
 \int W|J_k-1|^2
 =\sum_{m,n}c_m\overline{c_n}\widehat W(\log(m/n)).             \tag{4}
\]

This is not a sum of independent prime-local tests: its off-diagonal terms compare distinct integer products. The reviewed diagonal asymptotic is consistent with the local expansion. If h = <chi,chi>_G, then

\[
 1+\sum_m|c_m|^2
   =\left(\frac{(a+b)^2}{4ab}\right)^h(1+O(k^{-2})).            \tag{5}
\]

The first local contribution is |chi(Fr_p)|^2(p^(-a)-p^(-b))^2/p. All higher local terms and the logarithm remainder cost O(a^2), using the convergent sum of (log p)^2/p^2. The prime sum for |chi|^2 is h log(1/z) plus a function with bounded second derivative near z = 0: subtract higher powers from log L(1+z, chi times conjugate chi), and use its order -h and nonzero holomorphic unit at one. This uses the standard meromorphic Artin/Hecke behavior at one, not Artin holomorphy in the strip. Taking its second difference at 2a, a+b, 2b yields (5).

For h = 1, the removed-constant diagonal is k/4 - 1/2 + O(1/k). A diagonal-sized bound or a relative power saving that still grows with k cannot establish the absolute threshold pi. Genuine signed off-diagonal cancellation is required.

For finitely many coefficients, put x_m = log m and

\[
 E_\Delta=\Delta^{-2}\int_{\mathbb R}
       \left|\sum_{x<x_m\le x+\Delta}c_m\right|^2dx
 =\Delta^{-2}\sum_{m,n}c_m\overline{c_n}
                    (\Delta-|x_m-x_n|)_+.                    \tag{6}
\]

This identity follows by measuring the overlap of two intervals. It is an exact, positive semidefinite, testable kernel. Equivalently it is (1/(2 pi)) times the integral of |sum c_m exp(-it x_m)|^2 sinc^2(t Delta/2). For Delta = 1/T, a simple pole with |gamma| <= T costs at least

\[
 \tfrac12\operatorname{sinc}^2(1/2)=1-\cos1
       =0.459697694\ldots>9/20.                               \tag{7}
\]

Thus the prior sufficient threshold 9/20 is valid. The prior enormous coefficient truncation also has a valid mechanism: weight the absolute Euler series by m^(b/2), bound its log norm by O_D(X), and choose log M = exp(2k^3). The discarded absolute tail is bounded by exp(O_D(X) - b log M/2), which tends to zero. This uniform tail transfers to the weighted L2 norm by the triangle inequality.

The unrestricted sinc-weighted condition has only been established as sufficient. Compact-window convergence does not by itself bound mass escaping to growing heights. It should not be promoted to an equivalence without a separate tail theorem.

The smallest cancellation control in the checker is x_1 = 0, x_2 = h, c_1 = 1, c_2 = -1, Delta = 1. It gives E_Delta = 2h, while replacing the signs gives 4-2h. At h = 1/100 these are 1/50 and 199/50. Absolute within-cell estimates erase the information that (6) needs.

### 1.4 Local polynomiality: exact equivalence and its ramified boundary

[equivalence | independent_audit | class] Let Psi be an integral virtual character of a finite Galois group G. For g of order n, write

\[
 \Psi|_{\langle g\rangle}=\sum_{j=0}^{n-1}m_j\lambda_j,
 \qquad \lambda_j(g)=\zeta_n^j,\quad m_j\in\mathbb Z.
\]

Its formal inverse Euler factor at g is

\[
 \exp\left(-\sum_{r\ge1}\Psi(g^r)\frac{X^r}{r}\right)
       =\prod_{j=0}^{n-1}(1-\zeta_n^jX)^{m_j}.                \tag{8}
\]

The linear factors are distinct. Unique factorization shows that (8) is a polynomial exactly when every m_j is nonnegative. Its degree is then sum m_j = Psi(1), and its inverse roots have modulus one. Qualitative Chebotarev realizes every conjugacy class at an unramified prime. Consequently, polynomiality at every unramified prime is equivalent to genuine restriction to every cyclic subgroup. This validates theorem 2B in its precise unramified formulation.

[counterexample | independent_audit | instance] The word *unramified* cannot be dropped. In S3 set Psi = -1 + sgn + std. Its values on identity, transpositions, and 3-cycles are (2,-2,-1). Its cyclic multiplicities are

| Subgroup | Multiplicities | Inverse polynomial |
|---|---|---|
| C1 | (2) | (1-X)^2 |
| C2 | (0,2) | (1+X)^2 |
| C3 | (0,1,1) | 1+X+X^2 |

Yet for decomposition group S3 and inertia C3, the virtual inertia invariants are -1 + sgn on the quotient C2. Residual Frobenius therefore gives

\[
                    P_{\rm ram}(X)=\frac{1+X}{1-X},          \tag{9}
\]

which does not terminate. This local configuration occurs at 2 in the splitting field of x^3-2: the cubic is Eisenstein, adjoining the third roots of unity is the unramified quadratic extension, and Frobenius acts by inversion on tame inertia C3. The group calculation already refutes the general implication, independently of that realization.

The reviewed A5 and 2.A5 packets have an additional claim of genuineness on every proper subgroup. That stronger property covers their ramified factors: finite local Galois groups are solvable, because wild inertia is a p-group, tame inertia modulo it is cyclic, and the unramified quotient is cyclic; their decomposition groups are therefore proper in these nonsolvable global groups. Cyclic positivity alone does not supply this argument.

The theorem also does not identify a uniquely necessary global technique. It rules out a separator using only the asserted local polynomiality constraints. Additive twists, global correlation, or another genuinely stronger input may escape that limitation. A fake signed order vector passing these constraints is not an analytically realized Artin counterexample.

### 1.5 A completed single-scale negative-part detector

[theorem | independent_audit | class] Let Lambda be nonzero and meromorphic near the line segment, and assume the conjugate-reflection functional equation

\[
 \Lambda(s)=\omega\,\overline{\Lambda(1-\overline s)},
                  \qquad |\omega|=1.                         \tag{FE}
\]

For finite-image Artin L-functions over Q, the completion has the form

\[
 \Lambda(s)=q^{s/2}\prod_{j=1}^{D}\Gamma_{\mathbb R}(s+\eta_j)L(s),
 \quad\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2),
 \quad\eta_j\in\{0,1\}.
\]

The ordinary functional equation pairs chi with its contragredient. Since a finite-group representation is unitary, the contragredient character is conjugate chi, and conjugating its coefficients gives exactly (FE). Self-duality is not required. Virtual characters allow signed gamma multiplicities and the same meromorphic argument.

For every nonnegative continuous compactly supported W,

\[
 \boxed{\lim_{\epsilon\downarrow0}\frac1\pi\int W(t)
       \left[-\Re\frac{\Lambda'}{\Lambda}
          (1/2+\epsilon+it)\right]_+dt
       =\sum_{\gamma}(-\operatorname{ord}_{1/2+i\gamma}\Lambda)_+
                     W(\gamma).}                             \tag{10}
\]

Here [u]_+ = max(u,0). The sum is over the finitely many line divisors meeting the support. A pole of any order d contributes d; positive zeros contribute zero. There is no divergent higher-pole case and no Laurent-residue sensitivity.

**Proof.** Put F = Lambda'/Lambda. Differentiating (FE) gives F(s) = -conjugate F(1-conjugate s), hence Re F(1/2+it) = 0 away from divisors. On a compact enlarged segment, remove its finitely many line principal parts z_j/(s-rho_j). The remainder is holomorphic on a sufficiently thin neighborhood and has zero real part on the line. Its real part at 1/2+epsilon+it is therefore O(epsilon), uniformly. Thus

\[
 \Re F(1/2+\epsilon+it)
   =\sum_j z_j\frac{\epsilon}{\epsilon^2+(t-\gamma_j)^2}
       +O(\epsilon).                                         \tag{11}
\]

Off disjoint fixed neighborhoods of the marks the sum is O(epsilon). On the neighborhood of gamma_j all other terms are O(epsilon); the map u -> [u]_+ is 1-Lipschitz. The Poisson approximate-identity integral is pi. Applying it to each remaining term proves (10). Off-line divisors cause no issue: discreteness lets the thin neighborhood exclude them. Therefore the abstract identity (10) itself does not need ERH; line support is needed only when converting absence of line poles into global holomorphy.

**Why completion matters.** Omitting q and gamma terms generally leaves a nonzero regular real background. The function exp(-z), z = s-1/2, has no poles but its negative logarithmic-derivative mass is the length of the window; it fails (FE). A reflected unit exp(-z^2) contributes only O(epsilon). Using the uncompleted logarithmic derivative without the explicit correction would fail even as a purely analytic detector.

### 1.6 An explicit finite prime test, with every higher power retained

[implication | independent_audit | class] Assume (CB) and use the actual completion above. Define

\[
 G(s)=\tfrac12\log q+\sum_j\frac{\Gamma_{\mathbb R}'}{\Gamma_{\mathbb R}}
                   (s+\eta_j),\qquad
 S_X(s)=-\sum_{p\le X}(\log p)\,
                    \frac{p^{-s}P_p'(p^{-s})}{P_p(p^{-s})}.
                                                                    \tag{12}
\]

The local rational expression includes **all** powers p^r for every retained p. For Re s > 1 it equals sum_{p<=X,r>=1} tr(A_p^r) log p p^(-rs). Under (CB), the infinite-prime limit equals -L'/L throughout Re s > 1/2 by continuation. No assumption of regularity on the boundary has entered.

Take epsilon = 1/k, X = k^(5k), H = log X = 5k log k, and k >= 2 large enough to include all ramified primes. On |t| <= T, put B = T+2. The first-power error is at most

\[
 R_1=C X^{-\epsilon}\left[
 H^2+B\left(\frac{H^2}\epsilon+
             \frac{2H}{\epsilon^2}+\frac2{\epsilon^3}\right)\right]
 =C k^{-2}\left[\frac{25(\log k)^2}{k}
       +B\big(25(\log k)^2+10\log k+2\big)\right].             \tag{13}
\]

This is partial summation with the log-p-weighted A(x), rather than the divided-by-log expression used in (2). For all omitted powers of order at least two,

\[
 R_{\ge2}\le\frac{D}{1-2^{-1/2}}X^{-2\epsilon}
                 \left(\frac H{2\epsilon}+\frac1{4\epsilon^2}\right)
 =\frac{D}{1-2^{-1/2}}k^{-8}
                 \left(\tfrac52\log k+\tfrac14\right).       \tag{14}
\]

Indeed sum_{r>=2} p^(-r sigma) <= p^(-2 sigma)/(1-p^(-sigma)), and the remaining sum is bounded by the integral of log x times x^(-1-2 epsilon) from X to infinity. X is an integer and this integrand is decreasing there. Thus (14) retains, rather than discards, the square-prime tail as epsilon tends to zero.

Let R_k(T) = R_1 + R_{>=2}. Equations (12)-(14) give the **uniform absolute error**

\[
 \sup_{|t|\le T}\left|G(s_t+1/k)-S_{k^{5k}}(s_t+1/k)
                   -\Lambda'/\Lambda(s_t+1/k)\right|
       \le R_k(T)\longrightarrow0.                            \tag{15}
\]

Consequently the entirely finite-prime quantity

\[
 N_k(W)=\frac1\pi\int W(t)
             [\Re(S_{k^{5k}}(s_t+1/k)-G(s_t+1/k))]_+dt        \tag{16}
\]

differs from the integral in (10) by at most ||W||_1 R_k(T)/pi. This follows immediately from the 1-Lipschitz property, with no L2 amplification near poles. Combining (10) and (15) gives

\[
 \lim_k N_k(W)=\sum_{\gamma}(-\operatorname{ord}_{1/2+i\gamma}L)_+
                                  W(\gamma).                 \tag{17}
\]

The gamma factors have no divisors in this neighborhood of the critical line, so Lambda and L have the same orders there.

This is a concrete reduction of the computational burden: one radial scale, known gamma/conductor correction, and a finite rational local sum at cutoff k^(5k), compared with the prior cutoff exp(k^3) followed by a much longer product expansion. The prime count is still enormous. Nothing here makes large k numerically inexpensive.

There is also a direct finite quadrature certificate. For a plateau W_T with Lipschitz constant one, set r_p = p^(-1/2-1/k). On its support,

\[
 \left|\frac d{dt}(S_X-G)\right|
 \le D\sum_{p\le X}(\log p)^2\frac{r_p}{(1-r_p)^2}+5D.       \tag{18}
\]

The 5D bound follows from Gamma_R'/Gamma_R = -(log pi)/2 + psi(s/2)/2 and |psi_1(z)| <= (Re z)^(-2)+(Re z)^(-1) <= 20 for Re z >= 1/4. With M_0 a bound for |S_X-G| and M_1 the right side of (18), the integrand in (16) has Lipschitz constant at most M_0+M_1. A midpoint mesh of width delta on an interval of length ell has integration error at most ell delta(M_0+M_1)/(4 pi), after normalization. Add the prime-tail error from (15). These bounds permit genuine finite certificates when their constants and size are affordable; they do not turn a finite run into a statement about all k.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Exact unresolved arithmetic target.** For each positive integer T, let W_T be one on [-T,T], decrease linearly to zero on the two adjoining unit intervals, and vanish elsewhere. Prove

\[
                         \liminf_{k\to\infty}N_k(W_T)<1.       \tag{19}
\]

Under (CB), (FE), and critical-line support, (19) excludes every pole. An infinite certified subsequence for each T would suffice; observing finitely many small values does not. Equation (19) is equivalent to the desired absence of line poles under these hypotheses. It is openly presented as the remaining sign problem, not inserted as an independently proved assumption or credited as an Artin solution.

The useful advance is the exact, stable prime expression (12)-(16), the explicit tail bounds, and removal of the two-scale product expansion. The new expression still combines different primes before applying a nonlinear function. It therefore does not evade the need for global arithmetic information. Its dual identity [u]_+ = sup_{0<=v<=1} vu involves a supremum of selectors depending on the full prime sum; a finite set of predetermined linear prime sweeps cannot replace it.

The existing 9/20 triangular-kernel condition is another sufficient target. It can be tested on sorted finite log-products by integrating over the interval endpoints x_m and x_m-Delta; the exact sweep identity is implemented in the checker. No general signed within-cell bound was established.

**Verification.** [progress_validation_wall2_check.py](../checks/progress_validation_wall2_check.py) passes **98 controls: 83 exact rational/algebraic checks and 15 explicitly numerical calibrations**. The exact checks cover simple-pole and simple-zero integrals, higher-pole beta constants, vanishing bounds for positive zero orders, the finite triangular Gram identity, signed cancellation, and the S3 restriction/inertia calculation. The numerical checks calibrate Poisson mass and the cutoff formulas. They do not prove (CB), (19), the arithmetic limit for a particular field, a zero census, or a Lean declaration. The self-contained proofs above, not the count of checks, carry the mathematical implications.

## 3. HUNCHES & UNEXPLORED BRIDGES

None. The single-scale expression is a proved analytic reduction with an explicitly unresolved arithmetic inequality; it is not evidence that the inequality is easier to prove from present arithmetic inputs.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

1. **Unqualified ramified extension of theorem 2B: refuted.** Cyclic genuineness implies polynomiality at unramified primes. The S3 character -1+sgn+std gives (1+X)/(1-X) at inertia C3, so it does not imply polynomiality at every ramified prime. The stronger proper-subgroup statements for the displayed nonsolvable packets must remain separate.
2. **A uniquely forced global method: not established.** The local theorem rules out deductions using only its local constraints. It does not prove that additive-twist reciprocity is the unique possible missing input, or that every conceivable use of arithmetic local data is powerless.
3. **Raw, uncompleted negative logarithmic derivative: refuted as a general pole detector.** The regular unit exp(-z) has a nonzero negative-part mass. Retain the gamma/conductor correction and (FE).
4. **Unsigned local endpoint replacement: refuted in the finite kernel already.** The coefficients (1,-1) and (1,1) at positions (0,h) have sharply different energy. The prior genuine quadratic-character endpoint obstruction remains in force; this report supplies no absolute-value repair.
5. **Numerical success implies closure: rejected.** A bounded finite cutoff neither establishes the limiting signed estimate nor earns archive credit.

The material scope correction in item 1 is to be entered in ACTIVE_ERRATA.md with the landing batch. This report does not alter shared status or errata files.

## 5. DO-NOT-REDO & KILL CRITERIA

- If a proposed Euler-polynomial argument omits the unramified qualifier, test S3 with inertia C3 before using it.
- If a sign detector omits completion, test a reflected regular unit and a nonreflected regular unit separately.
- If a prime truncation drops powers of order at least two without a uniform epsilon-dependent bound, stop; use (14) or an equally strong replacement.
- If a signed energy estimate replaces coefficients by absolute values before forming the local aggregate, test the two-point kernel in section 1.3.
- If the proposal treats (19), or the prior Gram inequality, as a proved input without an independent arithmetic argument, retain zero holomorphy credit.
- If only finitely many k or finitely many fixed observation kernels are controlled, do not claim the exhausting-window limit.

Gate C delta: 0/6. Gate D delta: 0/6. No whole-file closure is asserted. An independent reading checked (10)-(18), the functional-equation sign, all higher-power tail bounds, and the S3 inertia realization; no formal verification is claimed. The report self-digest below is computed after replacing only its own 64 hexadecimal digits by zeros.

```yaml
completion_record:
  proved: "[implication | independent_audit | class] Audited the two-shift mass theorem and all its analytic inputs; exact pole-order constant C_d = pi*binom(2d-2,d-1)/4^(d-1). [equivalence | independent_audit | class] Unramified inverse-Euler polynomiality iff cyclic genuineness. [theorem | independent_audit | class] Completed one-scale negative-part mass counts line poles with multiplicity; under the explicit character bound a finite rational prime sum at X=k^(5k) approximates it with uniform absolute error O(k^-2 log^2 k)."
  open_assumptions: "The signed arithmetic inequality (19) remains unproved. Critical-line support is needed to deduce global holomorphy. The finite prime approximation uses (CB); no field-specific Chebotarev constants or zero census are certified."
  hunches: "none"
  refuted: "Unramified polynomiality extended to every ramified factor from cyclic positivity alone: S3, Psi=-1+sgn+std, I=C3 gives (1+X)/(1-X). Raw uncompleted negative logarithmic-derivative mass without reflection is not a pole detector."
  do_not_redo: "Do not omit completion, higher prime powers, the unramified qualifier, or the infinite quantifier. Do not replace signed aggregate coefficients by absolute values."
  gate_c_delta: "0/6; Gate D delta 0/6; no whole-file closure"
  research_leverage: "MEDIUM — exact independent detector audit, a concrete ramified scope counterexample, and a simpler stable prime-expression target with explicit truncation constants"
  audit_needed: "Arithmetic proof of (19) remains outstanding; all displayed analytic reductions have an independent paper reading; no Lean verification"
  next_attack: "Seek an arithmetic upper bound for the completed negative-part integral (16) on a genuine obstructing representation, keeping all local powers and explicit prime-tail errors"
  deliverables_sha256:
    report: "attacks/wave-21/progress_validation_wall2.md 0180cc9f5ebca08585f6a1ac2421e3c4f17007fe0b343e59d9012d316e3002d1"
    verifier: "attacks/checks/progress_validation_wall2_check.py 16db355a9a87678df59613514c3d8635e155a87afddca1e4e9c809fc13dd63d5"
    inbox: "none; shared landing handled separately"
```
