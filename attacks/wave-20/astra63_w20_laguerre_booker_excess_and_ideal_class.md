# What survives a short signed filter, and what the second lift really costs

**Wave 20 · Stage B · Lane 1 · 12 December 2026.** All repository references at `41b88c04fa94d78b80866f3643e13563b2493dc4`. *Brief* *(private archive)* · *Audited notes* *(private archive)* · [Standalone verifier](../checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py) · [Gate C](../../STRENGTH_LEDGER.md#1-six-canonical-anchors-universal-archive-statements-vs-concrete-benchmarks).

## Decision and scope

* **Keep the two unmatched orders. Retire raw incidence.** In fact at each fixed twist either there are infinitely many poles of the chosen doublet or the entire zero set of the induced six in the strip lies in the proposed intersection. Finiteness of both excess supports suffices, but is not established.
* **The diagonal is exponentially too large even after projection.** Its norm has root rate exactly $5/3$ for every sequence of unit filters of fixed degree. Independent uniform prime phases, even fourth roots of unity, give this same rate almost surely for the **adaptive least singular value**. A successful signed proof needs near-total destructive interference. This is not just a variance heuristic.
* **No fixed tensor power stabilizes even the unrestricted surplus on all two-step lifts.** An eighth-root coordinate controls every direction, not just the proposed line. Nevertheless **the class term is always covered in magnitude by the refined correspondence slack**, with equality possible even for $R<c$. A coarser budget that passes the full small census fails on each of six larger positive-gap tests. The sign of the slack matters: this does not produce an absolutely short section.
* **Both finite criteria pass** as reductions, not as estimates. There is also a shorter-scale version of the sparse spike with explicit constants.

Theorems below are paper proofs using the stated classical inputs, not inferred from finite tests. Numerical results explicitly distinguish literal cutoff, exploratory prefixes, integer enclosures and floating-point regressions.

## B1. The exact zero question

Use [R4 B4](astra63_w20_spar4_41959_ideal_majorant_booker_and_eisenstein.md#L201-L215) and *notes §1* *(private archive)*. Write $a,b$ for the faithful determinant-one doublets of the binary cover over $\mathbf Q$, $c=\mathrm{Sym}^3a=\mathrm{Sym}^3b$, $d=\mathrm{Sym}^5a=6_s$. All $L$'s in this section mean completions, twisted **once, after forming the indicated representation**, by the same arbitrary fixed finite Dirichlet character, with its true local factors. Set

$$G=L(c+d),\quad H=L(d),\quad U_i=L(i+c+d),\quad W=L(a+b+c+2d).$$

**Induction audit.** The central-odd irreducibles have degrees $2,2,4,6$ (squares sum to 60). On a rotation of order ten their weights are $\pm1;\ \pm3;\ \pm1,\pm3;\ \pm1,\pm3,\pm5$. Thus weights 1 and 3 induce the two $U_i$. On a rotation of order six both doublets have weights $\pm1$; counting occurrences of 1 gives $(1,1,1,2)$ for $W$. In the order-12 and order-20 dicyclic subgroups use the line sending rotation to $-1$ and the reversing lift to $i$. The latter exchanges opposite weights and squares to $-1$; it halves the rotation $-1$ multiplicities $(0,0,2,2)$ and $(0,0,0,2)$, giving $G,H$. These counts exhaust the respective indices. Inflation and tensor induction commute in the needed sense (projection formula). A trivial twisted inducing line would give a 1-dimensional constituent before twisting, impossible. Thus these are nontrivial finite-order Hecke completions, entire of order at most one. The ordinary five is induced from either nontrivial cubic line of $A_4$: its character is $(5,1,-1,0,0)$ by the fixed-letter count and the opposite cubic phases at a 3-cycle.

**Boundary audit.** Brauer induction writes each completion meromorphically as a signed Hecke product. Absolute Euler convergence applies on the right. Every nontrivial finite-order Hecke factor is nonzero on the 1-line: use the abelian zeta factorization, simple poles at one and zero-freeness of field zetas there (off one by the $3+4\cos x+\cos 2x$ argument). At one the signed pole multiplicity is the trivial multiplicity by reciprocity, zero here. Reflect by the completed functional equation including the dual. Hence all completed poles are interior, and passing back to the finite function cannot introduce poles since reciprocal gamma is entire. In the open strip the gamma and conductor factors are units.

**Dichotomy.** The exact identities $G L(a)=U_a$ and $(U_bH)L(a)=W$ put every pole of $L(a)$ in the intersection, with at least its multiplicity on both sides. If there are only finitely many poles, apply [Booker, Annals 158 (2003), pp. 1089–90, Theorem and Corollary](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n3-p11.pdf): for an irreducible continuous complex 2-dimensional representation over $\mathbf Q$, a pole of any one twist forces infinitely many poles of the starting function; nonautomorphy likewise. Apply the **corollary to the fixed twist itself**. The conclusion is a cuspidal GL(2) representation, not just a pole-free strip. Untwist it. Equality of Euler polynomials at good primes follows by uniqueness of the Dirichlet coefficients. Its central character is trivial by the good determinants and character uniqueness.

[Kim–Shahidi, §6, pp. 870–71, Theorem 6.1 and preceding paragraph](https://arxiv.org/pdf/math/0409607) gives the symmetric cube and the precise exceptions: a nontrivial self-twist of the form or of its adjoint. By central characters the twisting character has order dividing 2 or 3 respectively. Via class field theory and Chebotarev the good-prime trace equality holds on the compositum of the finite images. On the kernel of the original representation (respectively adjoint), the trace is its nonzero dimension, so the character factors through $2.A_5$ (respectively $A_5$). Both groups are perfect. This excludes both exceptions, independently of infinity type. Restore the original twist **once**, not cubed. The cuspidal GL(4) standard function is entire. Delete its exceptional finite factors by multiplying by polynomials in $p^{-s}$; restore the finite-image Artin factors, whose inverse roots on the invariant spaces are roots of unity, so no poles are added for $\Re s>0$. Completion in the strip is harmless. The boundary uses Brauer, not this last argument.

It follows that $G=L(c)H$ vanishes at every strip zero of $H$. Such zeros are infinite: otherwise Hadamard gives an exponential of an affine function times a polynomial, but on large positive reals the six archimedean degrees contribute $3s\log s+O(s)$ to the log modulus, while the finite series tends to one. The boundary argument and reflection locate the zeros in the strip. In the other case infinitely many distinct poles already force infinitely many common zeros. Interchange $a,b$ freely. **No unconditional automorphy has been used.**

**Payoff.** $p_i=(\operatorname{ord}G-\operatorname{ord}U_i)_+=(-\operatorname{ord}L(i))_+$. Finite support for both gives both cuspidal forms by Booker, even if obtained via different fixed twists and then untwisted. Their adjoints are cuspidal by Gelbart–Jacquet as recalled immediately before Theorem 6.1. They match the two distinct ordinary triplets. The doublets cannot be twists of one another: a twist would be quadratic, and their absolute traces at a lift of a 5-cycle are $\varphi$ and $1/\varphi$, $\varphi=(1+\sqrt5)/2$. [Ramakrishnan, Annals 152 (2000), §3 Theorem M, p. 54, condition (C)](https://arxiv.org/pdf/math/0007203) then gives a cuspidal GL(4) tensor product. Its ordinary character is $(4,0,1,-1,-1)$, not $4_s$. The good-factor and restoration proof applies to all three. Together with the monomial five this covers every nontrivial ordinary constituent, and in fact the spin constituents as well. The trivial constituent still has its usual pole.

For any nested subfields in the fixed splitting field pull back permutation functions; the difference is a genuine complement with no constants. For subgroups $J,K$ pull both spaces to functions on $G_{\rm gal}/(J\cap K)$; their intersection is the space for $\langle J,K\rangle$ by right invariance. The complement of the sum realizes the compositum correction with **plus** the intersection-field character. Artin formalism gives the two required products, including ramification. This works for the ordinary splitting field and, using the spin conclusions, for the binary field too. It is not a base change of Booker to arbitrary fields.

Primary text check: PDF SHA-256 in the order Booker, Kim–Shahidi, Ramakrishnan: `227ab1a50d2e9246f6191c3e16b31bac8ffe99e4160d58c819673a15d668f937`, `38cf50ac101e1b1b195caf8444a4cf03c57161b3c563890425b385efa9ea7585`, `8dda2a356529503247d82f74e3ea5c39c5fe3a0d6451ce46b7b954f6c2390136`. I checked the statements and applicability, not independent proofs of these imported theorems.

## B2. Why the signed short block is exact

Use *notes §3.1* *(private archive)*, **finite**, not completed, Dirichlet series. Write $K_j(x)=[z^j]\exp(xz/(1-z))$; expansion gives the displayed binomial formula and multiplication gives the convolution. For $\sigma_0=0,1/2$, $\kappa=4-2\sigma_0$, $s=2+\kappa z/(1-z)$ maps the disk onto $\Re s>\sigma_0$. For finitely many channels, $n>r$, stack the $\ell_n=\lceil\log_2(n+1)\rceil$ by $r+1$ matrices with entries

$$\sum_{m\le64^n} d_m m^{-2}K_{n+i-j}(-\kappa\log m).$$

On $|z|=1/9$ one has $\Re s\ge 2-\kappa/10\ge8/5$. Absolute convergence at $21/20$ gives entry error at most $C9^{n+\ell_n}64^{-11n/20}$ on replacing the cutoff by infinity. The Frobenius norm still has upper root $9/2^{33/10}<1$ (integer test $9^{10}<2^{33}$). The small initial blocks may be rank deficient for dimensional reasons. The theorem only needs eventual width.

Let $\rho$ be the radius of the $(r+1)$st pole in **the union with maximum order**, taking $\rho=1$ if absent. No pole lies at zero in disk coordinates. Cancel the nearest $r$ directions (part of a multiple pole if necessary), or all available, by one fixed normalized polynomial. Cauchy on any smaller circle proves the upper root bound $1/\rho$. When $\rho<1$, retain **all** poles through that radius. Choose $\rho<R<1$ below the next radius. Compactness inside the disk permits this even for an infinite divisor. The joint principal-part map on degree-$\le r$ polynomials is injective: its kernel requires every maximum jet, of total length at least $r+1$. It therefore has a fixed positive least singular value. Removing these parts leaves coefficients $O(R^{-n})$ for the bounded number of initial rows needed, uniformly on the polynomial unit sphere.

In one channel write the retained coefficients as $\sum_w w^{-k}P_w(k)$. The conversion from a pole of order $b$ uses the basis $\binom{k+j-1}{j-1}$ for $1\le j\le b$, triangular with nonzero leading entries. Translation $k=n+i$ and inverse translation have norm at most a fixed polynomial in $n$. Multiplication by $w^{-n}$ expands each block by at least $\rho^{-n}$. On the first $M=\sum b$ values of $i$ the functions $i^a w^{-i}$ form an invertible confluent Vandermonde: replace powers by falling factorials, then transpose to get interpolation of jets at distinct nonzero $w^{-1}$. Empty channels impose no requirement. Eventually $\ell_n\ge\max M$. Combining the finitely many bounds gives $c(1+n)^{-C}\rho^{-n}$ before subtraction of the two exponentially smaller errors. Thus the root **limit** is $1/\rho$ in this case, even for block-dependent filters. Otherwise only the upper root claim is needed. This verifies (3), the liminf and any unbounded subsequence. A growing $r$ is not allowed. A constant invertible change of channel basis changes norms only by fixed factors.

## B3. A quantitative obstruction to replacing signs by randomness

Here and in the experiment take $\kappa=4$. Let $D_m=(d_m+d'_m,(d_m-d'_m)/\sqrt5)$ for the genuine untwisted doublets. Write $W_{mj}=m^{-2}K_j(-4\log m)$ and $v_m(q)=(\sum_{j=0}^r q_j W_{m,n+i-j})_{i<\ell_n}$. Use the usual Hermitian norm. Define

$$\mathcal D_n(q)=\sum_{m\le64^n}\|D_m\|^2\|v_m(q)\|^2.$$

**Diagonal theorem.** Uniformly for unit $q$ of any one fixed degree bound,
$$\mathcal D_n(q)^{1/(2n)}\longrightarrow 5/3.$$
**Random theorem.** Give each prime an independent uniform unit-circle phase or, alternatively, an independent uniform fourth root of unity. Extend completely multiplicatively to $\omega(m)$ and multiply both channels by it. Almost surely, simultaneously for all fixed $r$,
$$\lim_n\tau_{n,r}(\omega)^{1/n}=5/3.$$
No continuation hypothesis on that random series. In particular picking $q$ **after observing** the full block does not evade the obstruction.

### Proof: real saddle and diagonal

Cauchy at radius $u\in(0,1)$ bounds $|W_{m,n+i-j}|$ by $u^{-n-i+j}m^{-s_u}$ with $s_u=2-4u/(1+u)$. At $u_*=3/5$ this is exponent $1/2$. Write $d_2(m)$ for the divisor count; each scalar coefficient has modulus $\le d_2(m)$, including ramification. Since $d_2^2\le d_4$ (fourfold divisor function), the sum with weight $1/m$ is $O((1+\log X)^4)$. This gives the upper bound even in operator norm for the diagonal.

For $t>1$ let $t=(1+u)^2/(4u)$, $0<u<1$, $f(t)=1+u-\log u$ and $b(t)=(1-u)/(1+u)$. Uniformly on compact subintervals and for bounded integer $a$,

$$K_{n+a}(-4nt)=\frac{(-1)^n e^{nf(t)}}{\sqrt{2\pi n b(t)}}\big[(-u)^{-a}+O(1/n)\big]. \tag{S}$$

Indeed set $z=-ue^{i\theta}$ in Cauchy's formula. After extracting $(-u)^{-n}$ the phase $4tu e^{i\theta}/(1+u e^{i\theta})-i\theta$ has unique real-part maximum at zero, derivative zero and second derivative $-b$. Away from a small neighborhood there is a uniform exponential gap. In $|\theta|\le n^{-2/5}$ scale by $\sqrt n$; the order-$n^{-1/2}$ terms (cubic and linear) are odd, the remaining integrated error is $O(n^{-1})$ by the Gaussian times a fixed polynomial bound, and the intermediate tails are exponentially small in $n^{1/5}$. Also $f'(t)=4u/(1+u)$.

Use primes splitting completely in the binary field in each interval $[e^{tn},2e^{tn}]$. Chebotarev for this **fixed** field gives $\asymp e^{tn}/n$ primes there and $d_p=d'_p=2$. The first row of (S) gives the factor $q(-u)+O(1/n)$ up to the bounded change of $t$ over the interval. Take $r+1$ distinct fixed $t$ arbitrarily close to $t_*=16/15$; one evaluation is uniformly nonzero by interpolation. Thus the lower exponent of the square root is at least the smallest $f(t)-3t/2$ in the chosen list. Send the list toward $t_*$; $f(t_*)-3t_*/2=\log(5/3)=:\lambda$. This proves the diagonal theorem.

### Proof: adaptive random filters

It suffices for the lower bound to take one original scalar channel $d_m$, by the constant basis change. For either phase law, grouping $m=a b^4$ with $a$ fourth-power-free gives the bound

$$\mathbb E\left|\sum c_m\omega(m)\right|^2\le \sum_a\left(\sum_b |c_{ab^4}|\right)^2. \tag{P}$$

For circle phases one even has the exact diagonal. With $|c_m|\le d_2(m)m^{-s}$ the right side is bounded for $s>1/2$ by submultiplicativity and $\sum d_2(b^4)b^{-4s}<\infty$; at $1/2$ it is polylogarithmic with the cutoff. For $m>Y$, $s>1/2$, one gains a power of $Y$ by decreasing $s$ slightly. Thus the Cauchy bound above, Markov and Borel–Cantelli give almost surely $\|B_n\|\le e^{(\lambda+o(1))n}$ in the upper-limit sense. For each fixed $s>1/2$ the scalar sum $Z(s)=\sum d_m\omega(m)m^{-s}$ exists in $L^2$ and is a.s. nonzero: the finite prime products converge to it in $L^2$ by (P); their logarithms converge a.s. by independent mean-zero prime terms of summable variances and absolutely summable higher powers. This uses only polynomial Euler denominators with unit-bounded roots.

Here are details ensuring that a small singular value cannot hide in a random direction. Fix $d=2r+3$ initial rows. Choose $d+r$ distinct $t_l$ slightly **above** $t_*$, so $s_l=s_{u_l}>1/2$ and $f(t_l)-3t_l/2>\lambda-\epsilon/10$ for arbitrarily small fixed $\epsilon>0$. Use the split prime windows just described, union $\mathcal P_n$. Discard integers having at least two prime occurrences in this union, counting repeats. They exceed $e^{2t_* n}$; Cauchy at $u=1/3$, $s_u=1$, and (P) at $ s=3/5$ bound the discarded block's $L^2$ norm by $O(\exp[(\log 3-4t_*/5)n])$. This exponent is strictly below $\lambda$, so almost surely the discard is $o(e^{(\lambda-\epsilon)n})$ for small $\epsilon$.

Condition on all primes outside $\mathcal P_n$. The remaining block equals an arbitrary constant matrix plus $\sum_{p\in\mathcal P_n}\omega(p)C_p$. For $p$ in window $l$ set $t_p=\log p/n$ and

$$A_p=2p^{-2}(-1)^n e^{nf(t_p)}/\sqrt{2\pi n b(t_p)},\quad V_l=\big((-u_l)^{j-i}\big)_{0\le i<d,0\le j\le r}.$$

Uniformly in $p$, $\mathbb E\|C_p/A_p-Z(s_l)V_l\|^2=O(n^{-2})$. To see this, write $m=ph$, forbidding primes of the union in $h$. For $\log h\le n^{1/4}$ the restriction and cutoff are automatic. Apply (S) at $t_p+\log h/n$; Taylor's formula gives scalar weight $h^{-s_l}$ and error $O(h^{-s_l}(1+\log^2 h)/n)$ before multiplication by $d_h\omega(h)$. The squared sum is $O(n^{-2})$ by (P) with a slightly smaller exponent. For larger $h$ use Cauchy at $u(t_p)$, giving $O(\sqrt n\,h^{-s_{u(t_p)}})$; (P) again makes both tails negligible. Thus almost surely the **window average** of squared errors tends to zero by summability. For conditioning, use the outside-measurable reference $Z_n(s_l)$ truncated at $e^{n^{1/4}}$, which also tends to $Z(s_l)$ a.s. by (P). Discard from the random linear sum the primes whose normalized matrix differs from $Z_n(s_l)V_l$ by more than a small fixed tolerance, conditioning additionally on their phases, **not** dropping their contribution. Eventually at least half of each window remains. Localize to $1/K\le |Z_n(s_l)|\le K$ for a fixed integer $K$ and take a countable union in $K$ afterward.

For every unit $q$, at least $d$ of the evaluations $|q(-u_l)|$ are bounded below by a fixed constant (interpolate on any $r+1$). Every such set of $d$ column vectors $((-u_l)^{-i})_{i<d}$ is a basis. Therefore, for sufficiently small tolerance depending only on $K$ and these windows, the real covariance of $\sum\omega(p)C_p q$ in $\mathbb R^{2d}$ has least eigenvalue at least $e^{2(\lambda-\epsilon/5)n}$ eventually. Indeed its quadratic form is $\frac12\sum |\langle \xi,C_p q\rangle|^2$; in one of those windows the normalized inner product is uniformly bounded below for unit $\xi$. Count the retained primes and square $A_p$. Each retained summand has norm $\ll_K e^{(\lambda-1/2)n}$, since $f(t)-3t/2\le\lambda$ there and $t/2>1/2$.

For completeness the conditional probability of a ball of radius $R=3e^{(\lambda-\epsilon)n}$ about **any** center is $\ll_K(R e^{-(\lambda-\epsilon/5)n})^{2d}$. Majorize its indicator by a constant times a translated product of $\mathrm{sinc}^2(x_i/(2R))$. Its transform is bounded by $O_d(R^{2d})$ and supported on $|\xi|\ll_d1/R$. Here every phase argument is small, so the modulus of each characteristic function is at most $\exp(-c\operatorname{Var}(\xi\cdot X_p))$ by symmetrizing with an independent copy and using $1-\cos x\gg x^2$. Multiply and integrate the covariance Gaussian. No density of the phases is required.

A deterministic complex unit-sphere net of mesh $e^{-1.1\epsilon n}$ has size $O_r(e^{2.2(r+1)\epsilon n})$, dominated by the ball saving since $1.6d>2.2(r+1)$. The conditional union bound on the good outside data is summable; those data are eventually good almost surely for some $K$. The earlier norm bound transfers the net to all unit vectors, and the discarded tail is negligible. Hence eventually $\tau_{n,r}\ge e^{(\lambda-\epsilon)n}$ up to a fixed factor. Take countably many $\epsilon\downarrow0$ and $r$. This proves the random theorem.

### The precise missing arithmetic estimate

Index each $m>1$ by $m=p^e h$ with all prime factors of $h$ strictly smaller than $p$; $m=1$ gives zero since $n>r$. In the integral basis put $(A,B)=(d+d',(d-d')/\sqrt5)$ and
$$ (A,B)\star(C,D)=((AC+5BD)/2,(AD+BC)/2). $$
Then $D_m=D_{p^e}\star D_h$. For a good $p$, $d_{p^e}=\operatorname{tr}(a(\mathrm{Frob}_p))d_{p^{e-1}}-d_{p^{e-2}}$ with initial $1,\operatorname{tr}$; likewise for $b$. Convolve the two $K$ sequences at $-4e\log p,-4\log h$ **before** applying $q$, retaining both traces. With $\alpha=(p,e,h)$ and $m_\alpha=p^eh$, the needed scalar estimate, for one fixed $r$ and some unit $q_n$ along an unbounded subsequence, is

$$2\Re\sum_{\alpha<\beta}\langle D_{p^e}\star D_h,D_{p'^f}\star D_{h'}\rangle\langle v_{m_\alpha}(q_n),v_{m_\beta}(q_n)\rangle
\ \le -\mathcal D_n(q_n)+\exp(o(n)). \tag{C}$$

Here $\beta=(p',f,h')$, both products are at most $64^n$, and pairs with the **same** largest prime power but different cofactors must be included. This is an exact Gram expansion, not independence at primes. By B3 the relative tolerance is $(3/5)^{2n+o(n)}$; even square-root-sized unstructured output or saving a fixed proportion of the diagonal is not enough. The random theorem kills arguments invariant under independent scalar phase changes (e.g. using just coefficient magnitudes and multiplicative convolution). It does not kill arguments using determinant one, global reciprocity or genuine two-prime correlations. No claim that (C) holds for the field.

## B4. Getting actual spin coefficients, not just the quintic classes

The local input is [Wave 17 §§1–1.3](../wave-17/astra_w17_z2_a5_lifts_cone_and_offline_obstruction.md#L7-L86), with $P=41959$ and $h=x^5-x^4-18x^3-15x^2+13x+3$. Choose the lift unramified off $P$ with order-three inertia, not the other minimal-conductor twist. Its local pair is the unramified minus sign times the two cubic lines, complex conjugation $-I$, conductor $P^2$. In particular **both Euler denominators at $P$ are 1**, not $1+X^2$. In $\mathrm{Sym}^3,\mathrm{Sym}^5$ the invariant weights are precisely $\pm3$, giving $(1+X)^2$ for each, hence local factor 1 for $\theta=6_s-4_s$ as well.

**Independent field certificate.** A narrow class-field search over the sextic in that report suggested the even degree-24 polynomial $T$ printed [in the verifier](../checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py#L523-L548). No class-group or GRH assumption is needed to verify it. The exploratory full class-group certification was stopped; it is replaced by this splitting calculation:

1. $h$ is irreducible totally real with discriminant $P^2$, group $A_5$ by the 5- and 3-cycle tests and square discriminant. $T$ is irreducible without real roots. For $K=\mathbf Q[y]/T$, the field discriminant is $P^{16}$. Form $M=K[x]/h$ by `rnfequation`; it is a degree-120 field. `nfisincl` gives **24** images of the $T$ generator and **5** of the $h$ generator in it. Thus $M$ is Galois over $\mathbf Q$ with kernel of order two over the quintic splitting field, necessarily central. The degree-24 action on cosets of the order-five subgroup is faithful: its core would map to a normal subgroup of $A_5$ inside a group of order five.
2. At 17 the six residue degrees in $K$ are all four, excluding the split central extension. Equivalently lift the $(2,3,5)$ generators: the involution lifts square to the center by conjugacy, and signs can be chosen to make the cube and fifth power the same center, giving the binary presentation (quotient the usual triangle presentation). Off $P$ inertia acts trivially in the faithful action; at $P$ there are four primes of $(e,f)=(3,2)$, hence inertia order three and the nontrivial central residue action. Complex conjugation is nonidentity over a totally real projective field. This identifies the selected lift independently of the discovery calculation.
3. At good primes count fixed letters of the quintic. Projective order 2 gives trace zero. At order 1 or 3 distinguish order $1/2$ or $3/6$ upstairs by whether the corresponding first or third Frobenius power fixes the roots of $T$. At order 5 distinguish $5/10$ by whether $T$ has a linear factor. For speed write $T(Y)=S(Y^2)$ and work with $Y^p=Y (Y^2)^{(p-1)/2}$ in the degree-12 algebra. The sign over projective order 3 gives trace $-1$ for order 3 and $+1$ for order 6. At order 5 use the Vandermonde of the ordered orbit $x,x^p,\ldots,x^{p^4}$ modulo $h$: it is $\pm P$, invariant under cyclic rotation, switched by taking the square of the cycle. Choose $+P$ to mean trace $\varphi$ at order ten, $-P$ to mean $1-\varphi$; negate for order five. The opposite global convention just interchanges channels before the integral change. At 2 lift Frobenius modulo four by $x^2+2x+2$; the Vandermonde is $1=-P\bmod4$, and the order upstairs is ten.
4. The other index primes below the cutoff are $3,5,11,29,101,479,207709,7374659,73033019$. Use `idealprimedec`, not non-squarefree factorization of $T$, obtaining upstairs orders $3,10,5,5,2,5,2,10,5$. The code checks the index list by the polynomial discriminant. At each prime $d_{p^j}$ is the trace on a symmetric power of the invariant space; it is an algebraic integer, conjugate to the other coefficient by character conjugation (inertia averaging for the trace, or characteristic polynomials). Thus $d_m=A+B\varphi$ with integral $A,B$; store $(2A+B,B)$. For example the first prime pairs at $2,3,5,7,11,13,17$ are $(1,-1),(-2,0),(1,-1),(1,1),(-1,1),(2,0),(0,0)$.

**Controls.** Use $L(\chi_{-4}),L(\chi_5)$ as the Hecke pair. The virtual rows are $D=1,8$ of [R3](astra63_w20_spar3_tilted_41959_weil_converse_and_rj_crossing.md#L87-L96). For $V_1$ at good primes the factor is $(1-\epsilon X)^{-2}$ with $\epsilon=1$ only for both characters $+1$, otherwise $-1$; at 3 and 13 the surviving numerator line cancels the denominator. $V_8$ multiplies coefficients by $\chi_8$ including zero at even indices. For $\theta$ the virtual difference leaves eigenvalues $\lambda^{\pm5}$ at good primes; use it and its $\chi_8$ twist. The two phase controls multiply the actual pair by independent-prime fourth-root **simulations** (two disjoint bit pairs of the documented deterministic mixer seeded by `0x20261212`, extended multiplicatively). These are reproducible pseudorandom samples, not the probability proof. No assertion of a known polar count for either virtual packet.

### Measurements

All 54,400,028 primes through $2^{30}$ and **every integer** to that bound were used, in segments. The complete odd-prime code stream, zeros at composite odd slots, SHA-256 `f791234186ec82ca3aca188af796696f265ea5e0372c1d6a4dd24ead77d62d61`, also had 824 independent local comparisons including upper-end samples. The 64-bit modular convolution uses $p<2^{30}$ and, above $2^{29}$, a reduction after four high terms in degree 12, so at most 16 products below $2^{60}$ accumulate before reduction (the residual plus at most seven more after it). Degree five needs at most nine. Prime counts, exceptional indices and integer checksums are separate from the SVD.

Each cell below is $\tau^{1/n}$ **/** spectral condition number (condition 1 omitted for $r=0$). Dashes: $r\ge n$, not zeros. **Literal** $X_n=2^{6n}$ throughout this table.

| Input | $n$ | 0 | 1 | 2 | 4 |
|---|---:|---:|---:|---:|---:|
| spin |1|1.05859|—|—|—|
| spin |2|1.31618|1.09921 / 1.46|—|—|
| spin |3|1.97329|1.05577 / 6.62|0.90780 / 10.5|—|
| spin |4|2.25593|1.48129 / 6.36|1.05920 / 24.9|—|
| spin |5|2.00775|1.37461 / 8.43|1.20826 / 17.2|0.78839 / 146|
| Hecke |5|0.91976|0.83913 / 1.95|0.47497 / 35.6|0.35982 / 232|
| $V$ |5|1.73327|1.25038 / 5.81|1.11458 / 10.5|0.83241 / 45.3|
| $\theta$ |5|1.64682|1.36082 / 2.71|1.29681 / 3.45|0.85299 / 29.9|
| phases A |5|1.92029|1.42514 / 4.76|1.06331 / 21|0.85613 / 63.3|
| phases B |5|1.46370|1.33030 / 2.03|1.20953 / 3.87|0.87932 / 21|

At $n=5$ the spin matrices have six rows. The unfiltered energy is $1064.3996=1284.2221-219.8225$ (diagonal then cross); at $r=4$ it is $0.0927682=4.8623492-4.7695810$. These are floating diagnostics evaluated at the computed minimizer. At $n=4,r=0$ the cross term is **positive**, $168.6589$. The low $n=5$ root occurs even for both random controls. It does not distinguish continuation from finite-dimensional fitting.

**Independent spin enclosures.** In order $n=1,\ldots,5$, increasing legal $r$, the following integer pairs bracket the least and greatest singular values: for each integer $b$ use $[10^{-7}b-2\cdot10^{-6},10^{-7}(b+1)+2\cdot10^{-6}]$.

```text
1  (10585870,10585870)
2  (17323273,17323273) (12082637,17653389)
3  (76836963,76836963) (11768163,77850760) (7481125,78244138)
4  (259000316,259000316) (48145523,306144544) (12586809,313228256)
5  (326251377,326251377) (49078998,413660795) (25751667,441969028) (3045786,446112979)
```

The [fixed-point pass](../checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py#L916-L953) does not use library logarithms. The mantissa grid $1+j/2^{16}$ uses 25 terms of $2\operatorname{atanh}(j/(2^{17}+j))$ at 60 fractional bits. Scaled input error $\le1$, squared error $\le2$, successive odd-power errors $\le4$ by contraction at $1/9$; including floors, tail $2(1/3)^{51}/(51(1-1/9))$ and rescaling costs under 20 units of $2^{-56}$. With exponent $\le30$ and residual $0\le t<2^{-16}$ use $t-t^2/2+t^3/3$ (tail $\le t^4/4$; at most 8 more units including floors). Thus the error in $4\log m$ is at most $4(31\cdot20+8)2^{-56}$. Cauchy for the derivative at $1/6$ costs $6^7/5$ times $m^{4/7}$ and a factor at most two for perturbation. Sum with $2d_2(m)/m^2$, using $\zeta(10/7)\le10/3$. The row recurrence at 96 fractional bits has errors in last units $e_{-1}=0,e_0=1$, $e_{j+1}\le((84+2j)e_j+\max(j-1,0)e_{j-1})/(j+1)+2$. Multiply the last bound by $2\cdot22\cdot2^{30-96}$ since $\sum_{m\le X}d_2(m)\le X(1+\log X)$. Combined error $<9.26\cdot10^{-8}$ per entry. The split multiply avoids overflow: individual normalized kernels have modulus at most 1 before perturbation; for partial sums use Cauchy at $3/5$ and $\sum_{m\le X}d_2(m)/\sqrt m\le 2\sqrt X(1+\log X)$, well within signed 128 bits after scaling. Sylvester tests on the exact integer Gram bracket both extremal singular values of the centers; the matrix norm error is at most six entry errors. Other measurements are not certified intervals.

**Stress only, not further literal cutoffs.** The next rows hold the prefix at $2^{30}$: $n=6$ would already need $2^{36}$. The verifier gives all combinations at $n=6,8,12,16,24,32$ and varies prefixes too.

| Input | $n$ | 0 | 1 | 2 | 4 |
|---|---:|---:|---:|---:|---:|
| spin |6|1.75710|1.52463 / 3.35|1.20046 / 16.2|0.83292 / 152|
| spin |8|2.04452|1.61261 / 7.55|1.25212 / 57.6|1.01307 / 315|
| spin |16|1.72738|1.61160 / 4.15|1.32857 / 104|1.19289 / 621|
| spin |32|1.30705|1.30487 / 1.06|1.23886 / 7.47|1.16263 / 67.7|
| Hecke |32|0.96947|0.94677 / 3.13|0.93727 / 5.51|0.88635 / 40.3|
| $V$ |32|1.32679|1.31672 / 1.42|1.21929 / 20.7|1.12790 / 301|
| $\theta$ |32|1.38959|1.38579 / 1.10|1.27434 / 22.5|1.18618 / 264|
| phases A |32|1.31948|1.30932 / 1.19|1.22847 / 14.9|1.16774 / 99.8|
| phases B |32|1.33330|1.32659 / 1.30|1.23984 / 14.5|1.15939 / 149|

At $n=8,r=4$ changing $2^{24}$ to $2^{30}$ changes the spin root from 0.96939 to 1.01307. A fixed finite prefix is an entire Dirichlet polynomial; asymptotic root tests on it are meaningless for the field.

**Pole injections.** Add respectively $2^k$, $(2i)^k+(-2i)^k$, $(k+1)2^k$, $2^k-2^k$ to the first row sequence in disk coordinates. These plant a simple pole, a tied conjugate pair, a double pole, or none. They are not asserted to be Euler products. At $n=32$ over the Hecke prefix, 100-digit SVD of the perturbed floating centers gives:

| Injection | 0 | 1 | 2 | 4 |
|---|---:|---:|---:|---:|
| single |2.23881|0.96012 / 6.53e11|0.93758 / 1.43e12|0.92370 / 2.32e12|
| pair |2.23101|2.23101 / 1|0.97972 / 2.82e11|0.93428 / 1.29e12|
| double |2.50765|1.92432 / 5320|0.94179 / 4.63e13|0.93073 / 6.8e13|
| cancelled |0.96947|0.94677 / 3.13|0.93727 / 5.51|0.88635 / 40.3|

At literal $n=5$ plus these injections, the corresponding $r=1$ roots are 0.84007, 2.63822, 1.36732, 0.83913. Exact rational/Gaussian-integer ranks also test the pair alone, duplicated channels, a shared double pole and single opposite pole (joint degree three), and cancellation. A one-row test misses a tied direction; counting distinct points instead of jets misses the double. High-precision SVD does not recover input digits already lost to cancellation.

## B5. The integral price through two steps

### Audit of the first two powers

Use *notes §§2.1–2.3* *(private archive)*. For a coordinate $u$ over $L$ put $d_L=[L:\mathbf Q]$, $D_L=\log|\Delta_L|/d_L$, $B=(\mathcal O_L+u\mathcal O_L)^{-1}$, $I_m=(B\mathfrak D_L^{-1})^m$. Take the maximum of $|\sigma x|\max(1,|\sigma u|)^m$ over **all** embeddings, minimize over nonzero $x\in I_m$, and subtract $m(h(u)-D_L)$ from the logarithm of this minimum to define $E_m$. The two coordinate sections on the smooth plane quartic have no common zero and give $\mathcal O(1)=K$; the genus-two hyperelliptic pair likewise gives the canonical pencil. The lattice assertion is trace duality for the fractional ideal at $m=1$ and **powers** thereafter. For an individual candidate the surplus is

$$d_L^{-1}\log N((x)I_m^{-1}) + \max_\sigma l_\sigma - d_L^{-1}\sum_\sigma l_\sigma,$$

where $l_\sigma$ are the weighted logs. Both terms are nonnegative. The unweighted lattice covolume is $2^{-r_2}|\Delta_L|^{1/2}N I_m$; the weighted sup ball uses intervals and disks, giving $E_m\le D_L/2+(r_2/d_L)\log(4/\pi)$. This is not an absolute height bound.

* **Rational parameter.** For $u=a/b$, $b>0$, $A=b^4-a^4\ne0$, $\alpha^4=A$, at odd $p^k\parallel A$ the tame index is $4/g$, $g=(4,k)$, also under degree drop (after unramified extension the unit has a fourth root). Hence $b^2\alpha^2\prod_{p>2\mid A}p^{-(k+4-g)/2}$ has the exact required orders: $k/2-(k+4-g)/2=-2(1-g/4)$. At other odd places only $b^2$ matters. Conjugate moduli agree. At 2 round by one rational dyadic power; normalized differences are uniformly bounded by the local different bound $d_w\le e_w-1+v_w(e_w)$. Thus $E_2=O(1)$. With $b=1$ impose $a\equiv1+p\pmod{p^2}$ and $a\equiv1+q^3\pmod{q^4}$ for distinct large odd primes. Contact 1 forces full degree. Project onto $\alpha^j\mathbf Q$ by Fourier averaging over the four conjugates in a normal closure. At odd places the normalized lower bounds are branch independent, and at 2 dividing by four plus the bounded different costs only a fixed scalar. No archimedean loss. Equality needs $jk+3=0\pmod4$, forcing $j=1,3$ at the two primes. Each nonzero projection therefore costs at least $\log\min(p,q)/4-O(1)$.
* **One correspondence.** Write $z=(1-u)^2/(2(1+u^2))$, $t^4=1-u^4$, $\gamma=(t/u)^4(1-2z)^4$. Normalize locally by the extension index over the input field. At odd contacts of $0,1$ of order $k$, the quadratic index is $f=2/(2,k)$, the fourth-root input has order $fk/2$, hence total index $8/(8,k)$; the relative surplus of $\gamma$ for power four is $(k+8-(8,k))/2$. At infinity $1+u^2$ has order $k$, the index is $4/(4,k)$ and the answer is $-3k+4-(4,k)$. At a positive order $k$ of $1-2z$, $u$ has order $\pm k$; the two unramified branches give $v(\gamma)=0$ and $4k$, exactly the denominator costs. Elsewhere the charge is zero. This recovers the entire table, including integrality. At every place $u\mapsto1/u$ replaces $|t|$ by $|t|/|u|$, so the **weighted** $\gamma$ sizes agree. Over $\mathbf Q$ remove those integers by a rational scalar and round at 2 as above, giving $E_4=O(1)$.
* **Sharpness.** With $z=pq^3$ both primes are totally ramified of index eight. The first projection onto $t^j\mathbf Q(u)$ needs $jk+7m=0\pmod4$ at both. For $m=1,3$ impossible; for $m=2$ only $j=2$ survives. Factor out $(t/u)^2(1-2z)^2$; its weighted sizes agree, and the normalized different away from 2 is branch independent. Project the residual scalar to $1,\sqrt{z(1-z)}$ by half sum and half difference, inside a normal closure if necessary. Equality now needs $2k+14$ or $2k+4+14$ divisible by eight, respectively; they succeed at opposite primes. Every nonzero projection loses at least $\log\min(p,q)/8-O(1)$. These are uniform-family minima, not minima for every point.

### The line, and why other directions can also be expensive

For a positive primitive triple order $b$ odd, put $z=-a/b$, $F=\mathbf Q(\sqrt{-ac})$, $u=(b+2\sqrt{-ac})/(a+c)$, $y=1-u^4$. The same correspondence over $y$ gives $v,t$ and $L=F(v,t)$. Here $u\bar u=1$, $u$ is not a fourth root of unity and $y\ne1/2$ by absolute value. Use coordinate $v$. Write $N=a+c$, $Q=\prod_{p^k\parallel N}p^{\lfloor k/2\rfloor}$ (the square **root** of the maximal square divisor), and use $\Theta,\mathfrak A,\mu$ as in *§2.4* *(private archive)*.

At $p^k\parallel N$ the two roots of the quadratic for $u$ have orders $k,-k$ (Newton polygon, or simple splitting after clearing denominators). The prime $\mathfrak p_+$ is specified by $b+2\sqrt{-ac}=0\bmod\mathfrak p_+$, **not** by an arbitrary root; the numerator has order $2k$ there. Contacts of $y$ are $1,\infty$ of order $4k$. The table gives $2k+2[k\text{ odd}],-12k$. Squaring and multiplying by $u^{-16}$ gives $-12k+4[k\text{ odd}],-8k$. Removing the latter by a rational scalar leaves exactly $-8\lfloor k/2\rfloor$ at the plus prime. Elsewhere at odd places $u$ is a unit, $\bar y=y/(y-1)$ gives equal zero orders, and the common surplus $2S+8v_{\mathfrak p}(\mathfrak D_F)$ is even, hence removable also at ramified primes of $F$. Thus after rational normalization the residual multiplier must be in **$\mathfrak A$**, not its inverse.

At 2, $u$ is a unit ($N$ odd), $y$ integral, $1-y$ and $1-2y$ units. Both $v$ roots are units, $1+v^2=2v/(1-2y)$, and $|1-v^4|=|2|\,|y(1-y)|^{1/2}|1+v^2|^2$. Thus the normalized raw value is common above 2 even if $v_2(y)$ is large. Scale it into $[0,1)$ in valuations; normalized absolute differents are at most 5 since $[L:\mathbf Q]\le16$. Hence the allowed ideal lies between $\mathfrak A$ and $2^{-41}\mathfrak A$. Archimedean weighted norms agree by reciprocal symmetry and complex conjugation. For $\eta\in\mathfrak A$, the odd normalization leaves index norm $N_F((\eta)\mathfrak A^{-1})$ with exponent $1/2$, up to bounded dyadic error. Conversely every integral inverse-class ideal occurs since its product with $\mathfrak A$ is principal. Taking $\eta=N_F\mathfrak A=Q^8$ proves

$$0\le E_8\le E_8^{\rm line}=\tfrac12\log\mu([\mathfrak A]^{-1})+O(1)\le4\log Q+O(1).$$

**Counterfamily verified and strengthened.** For any fixed integer $A\ge16$ divisible by 16 and large odd prime $q$, choose squarefree $r\equiv3\pmod4$ in $(q^A,2q^A)$ coprime to $q$ with $q^2r-1$ squarefree. In the progression the excluded proportion is at most $1/q+2\sum_{j\ge3,\ j\text{ odd}}j^{-2}+O(q^{1-A/2})<1$: at most two classes per odd prime square, and the largest prime to consider is $O(q^{1+A/2})$. At 2 the second number is $2\bmod4$. Put $a=1,b=q^2r-2,c=q^2r-1$. Then $R\ge c$, $\mathcal O_F=\mathbf Z[\sqrt{-c}]$, $\mathfrak A=\mathfrak q_+^8$. For $A\ge16m$, any nonrational element has norm at least $c>q^{16m}$, and the least rational element in $\mathfrak A^m$ up to sign is $q^{8m}$. Hence $\mu([\mathfrak A]^{-m})=q^{8m}$, and the $\Theta^m F$ price at power $8m$ is $4m\log q+O_m(1)$. This includes the stated $A=16,m=1$ case.

**New unrestricted lower bound.** Introduce $w=t/(1+v)$. The two defining equations give
$$w^4=\frac{1-v}{1+v}\frac1{2(1-y)},\qquad w^8=\frac{y}{4(1-y)^3},\qquad L=F(w).$$
The first identity recovers $v$ and then $t$. At **every odd** $p\mid c$ the base $F$ has index two and $y$ has order one there (first contact above $z=1$). Hence $w$ has order $1/8$ relative to $F$, forcing degree eight over $F$, total ramification and the basis $1,w,\ldots,w^7$. For $x\in I_{8m}$ write $x/\Theta^m=\sum_{i=0}^7\eta_i w^i$. Project by the eight Fourier averages over the embeddings above $F$. The weighted modulus of $\Theta^m$ is constant over a base embedding, $|w|$ is constant there too, and the normalized odd different is independent of the branch by the table. Thus each $x_i=\Theta^m\eta_i w^i$ satisfies all odd bounds and its archimedean weighted maximum is no larger than that of $x$. The same averaging at 2 costs at most a fixed rational power of 2 depending on $m$ (division by eight and the bounded normalized different). No roots of unity in $L$ are required.

At $p\mid c$, $p$ odd, $v$ is a unit, $v_w(t)=1$ in the top integral normalization and $v_w(\Theta)=8$. The local index exponent of a nonzero $x_i$ is $i\pmod8$: the different term is multiplied by $8m$, and $F^\times$ has values in $8\mathbf Z$. It is nonnegative, hence at least $i$. Summing **the same projected direction** over all these primes gives at least $i\log(c/2)/16$ in the surplus, up to bounded dyadic cost. If only $i=0$ survives, use the line calculation. Consequently

$$ E_{8m}\ \ge\ \min\{4m\log q,\ \log(c/2)/16\}-O_m(1). \tag{U}$$

Already at $A=16$ this disproves uniform subpower **unrestricted** $E_8$ (meaning $E_8=o(\log c)$). At $A=64m$ the line upper bound matches: $E_{8m}=4m\log q+O_m(1)$. Since powers of a witness give $E_{8m}\le8E_m$, **for every fixed positive $m$** some two-step triples have $E_m\ge(m/2)\log q-O_m(1)$. Taking common multiples also defeats a fixed finite menu of powers. This is a no-go for uniform stabilization of this exact lattice and metric, not for a different arithmetic source, and not an unbounded counterexample inside $R<c$.

### The two correspondence budgets

There is no scalar called “slack” in §2.4. To avoid fitting one after the fact, compare the two local ledgers from *the transfer, A1a (1)–(2)* *(private archive)*. Let $J$ there use $0,1,\infty$ weights $1,1,2$ on $a,c,b$, omitting 2. At depth two its baseline lower bound is $\frac34\log c-\log(R/2)+J/16-O(1)$. Retain the loss from replacing $R_1$ by $h(u)$ in that proof: $R_1=\frac12\log\operatorname{rad} N$, $h(u)=\frac12\log N$. At power eight the **coarse** saved amount is $8(h(u)-R_1)/2=2\log(N/\operatorname{rad} N)$.

Instead compute the different directly. At $p^k\parallel N$ the $+$ branch has index $8/(8,4k)$ and the other index one. Their averaged different is **$[k\text{ odd}]/4$**, not $1/4$ at every prime. At odd contacts of $a,c$ of order $k$ the reciprocal total index is $(16,k)/16$, and at $b$ it is $(8,k)/8$, by composing the two tables. Define $J_*$ by replacing $(4,k)$ by $(16,k)$ on $a,c$ and by $(8,k)$ on $b$. Since $h(v)=h(y)/2+O(1)=\log N+O(1)$, we have the identity

$$h(v)-D_L=\tfrac34\log N-\log(R/2)+J_*/16+\tfrac12\log Q+O(1).$$

So the **refined** saving at power eight is $4\log Q$ just from the split primes. It dominates the class term for **every** admissible triple, including $R<c$. This uses neither $\mu$ nor fitted constants to define the saving. The coarse comparison misses $2\log p$ for each positive even $k$. Importantly this is **a gain in the lower bound on the height defect**. It does not cancel a positive $E_8$ in $\log\lambda_8=8(h(v)-D_L)+E_8$. It can pay a loss of that size in a separate transfer from an independent upper estimate. No such upper estimate follows from comparing the magnitudes.

## B6. Entire census, all Frey rows, and larger positive-gap tests

Regenerated [the all-height census](astra63_w20_radical_census_rf_and_e12_langsilverman_check.py#L205-L245) at 5000, not a height-truncated search: 1,350 unordered rows, SHA-256 `1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14` as in `284fe84`, expanded to 2,699 ordered. The verifier embeds that exact compressed input, checks all row identities, and recomputes the class tables; the all-height completeness proof remains the cited census's. Added [all 15 source triples](astra63_w20_spar2_sf_n53130_check.py#L21-L38) from `290a9ee`, six additional odd-odd orderings, six larger tests and five counterfamily rows.

**Method.** Write $-ac=s^2d$ with $d$ squarefree, $\Delta=g^2d$ fundamental, $g=1$ or 2. At a split prime start with $\rho=-b/(2s)\bmod p$, lift $\rho^2=d$ through the required modulus by Newton, then CRT. For the **inverse** ideal take $B\equiv-g\rho\bmod M$, $B\equiv\Delta\bmod2$, $M=Q^8$, and reduce $[M,B,(B^2-\Delta)/(4M)]$. The convention is $[A,B,C]\leftrightarrow(A,(-B+\sqrt\Delta)/2)$. For a reduced positive definite form the minimum is its first coefficient: use $|B|\le A\le C$ or complete the square. The normalized ideal norm form represents integral ideal norms in the opposite class, which has the same minimum by conjugation. Independent PARI composition of the prime forms to the specified powers gave identical **oriented** reduced triples on all 5,462 calls. Reversing every sign preserves the minimum; reversing only the prime 3 at $1+439=440$, $N=441$, changes $[1,0,110]$ to $[9,8,14]$.

**Row custody.** [Class replay](../checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py#L245-L371) writes `classes.csv`: original order, $c,R,\log(c/R)$, original fundamental discriminant and odd-only minimum, admissible $(a,b)$, three prime support counts, signed $\Delta_F$, normalized $D_F$, $Q$, all three reduced coefficients, class charge, coarse and refined savings, $J/2$, and the upper endpoint of an unrestricted interval. For $b_0$ even retain the original **odd-part diagnostic only**, and swap to the permitted order for the theorem. No dyadic split assumption on the original order. The interval is $[0,\frac12(\log(R/2)+\log\operatorname{rad}N+5\log2+\log(4/3))]$ by the support and Minkowski, not an asserted attained value. Exact integer-row fingerprint `c75438eaaca217b3ece4e362c832dc07f5540938052903ef709f9efee7d3985e`; run CSV SHA-256 `70048c31fefdcbf42ad2c98c929a5d3b3904c08e019630ba759ada28ae615ed7`. The CSV is regenerated, not a fourth submission.

| Census selection | rows | $Q>1$ | $\mu>1$ | max $\mu$ | fail coarse / refined |
|---|---:|---:|---:|---:|---:|
| all ordered, normalized |2699|330|106|71|0 / 0|
| originally admissible |1830|226|75|71|0 / 0|
| $R<c$, normalized |296|23|3|6|0 / 0|
| $R<c$, originally admissible |196|17|2|6|0 / 0|

The raw odd-only diagnostic has 110 nontrivial minima before reordering. Maximum example $2047+1=2048$, $\Delta=-16376$, $Q=3$, form $[71,66,73]$. The two distinct admissible positive-gap exceptions are $104+625=729$ ($R=390$, $Q=7$, $\Delta=-104$, $[3,-2,9]$, charge 0.54931) and $1+8575=8576$ ($R=4690$, $Q=3$, $\Delta=-536$, $[6,-4,23]$, charge 0.89588). The latter exceeds $\log(c/R)=0.60354$; the bare abc gap is not the correspondence saving.

For Frey IDs $3,9,10,11,15,16,17,18,19,20,21,22,23,24,25$, the admissible-source discriminants in that order are $-56,-40,-40,-1624,-91,-4,-420,-40,-88,-55,-184,-84,-136,-56,-5236$. **All minima are 1**, including the six alternatives. Only IDs 3 and 10 have $Q>1$ in the normalized source rows ($5,7$); reversed ID 3 has $Q=9$. No class explanation for those large modular degrees is supported.

The census hides the parity loss. Set $b=1$, $c=a+1$:

| $a$ | $\log(c/R)$ | $Q$ | $\mu$ | coarse | refined = charge |
|---|---:|---:|---:|---:|---:|
| $2^{69},2^{129}$ |0.40547 each|5|390625|$2\log5$|$4\log5$|
| $2^{189}$ |2.60269|5|390625|$2\log5$|$4\log5$|
| $2^{249}$ |0.40547|25|152587890625|$6\log5$|$8\log5$|
| $2^{339}$ |0.40547|17|6975757441|$2\log17$|$4\log17$|
| $10^{33}$ |0.09531|43|11688200277601|$2\log43$|$4\log43$|

These are exact failures of the **constant-free coarse comparison**, not a disproof with arbitrary additive constant. For the last row $\Delta_F=-330578512396694214876033057851240$ and the reduced form is $[11688200277601,4842210479734,7070774969462358099]$. The five $a=1$ counterfamily checks at $q=3,5,7,11,17$ all gave $q^8$. An exploratory search using only $t^2+1\equiv0\pmod{v^2}$ was insufficient: the radical can still contain $v$. The larger controls above use the actual radicals, not a square-divisibility proxy.

## B7. Rare triples, the actual constants and primitivity

Use *notes §3.2* *(private archive)*. For ordered positive primitive triples let $x=\log(c/R)$ and $A_n=\sum_{c\le64^n} c^{-4}K_n(x)$, including every allowed summand pair. If $x\le0$ then $x\ge-2\log c$ and $\Re(z/(1-z))>-1/2$ in the disk. Cauchy and passage of the radius to one give $|K_n(x)|\le e^{-x/2}\le c$. There are fewer than $c$ pairs at height $c$, so the total benign absolute contribution is below $\sum_{c\ge2}c^{-2}<1$. For $x>0$ all coefficients are positive. Qualitative rational abc is equivalent to $x^+=o(\log c)$ uniformly: take logs in the usual all-slacks bound using $R<c$, and conversely absorb the finitely many exceptions after rearranging $(1-\eta)\log c\le\log R$. For fixed $0<r<1$, eventually $e^{xr/(1-r)}\le c$ on the positive part. Its full generating series at $r$ converges by the same pair count; truncating only removes positive terms. This gives the forward root bound for all $n$.

Conversely suppose $x\ge\delta L$, $L=\log c\ge16+2\log(1/\delta)$, $0<\delta\le1$. A dyadic $512L/\delta\le n<1024L/\delta$ exists and includes the triple. At $j=\lfloor L\rfloor$, $\binom{n-1}{j-1}\ge(n/j)^{j-1}$ by the individual product ratios. With $j!\le j^j$ the one term after weighting is at least $e^{-4L}\delta\,512^{j-1}>e^L$: $(\log512-5)L>2\log512+\log(1/\delta)$ follows already from $0.69<\log 2<0.70$. Subtracting less than one leaves more than $e^{L/2}>e^{\delta n/2048}$. Infinitely many violations at a fixed margin force unbounded such indices. This proves precisely the **limsup** version (4), not a liminf test.

**Shorter scale, optional strengthening.** In fact take $12L/\delta\le n<24L/\delta$ dyadic, $j=\lfloor3L\rfloor$. Using $(n-j)^{j-1}/(j-1)!$ for the binomial lower bound and $\log j!\le j\log j-j+1+\log j$ (integrate the increasing log), the log contribution is at least

$$-4L+2j-2-2\log j+(j-1)\log\frac{(n-j)x}{j^2}+\log(x/j).$$

The ratio is at least one. The expression is at least $2L-4-2\log(3L)-\log3-\log(1/\delta)>L/2+1$ throughout the stated range (check at 16 after replacing $\log(1/\delta)$ by $(L-16)/2$, then differentiate). Thus $A_n>e^{\delta n/48}$. This trades an earlier starting scale for a larger allowable rate; it is not a proved upper bound.

**Printed threshold.** In [AbcInequalityRationals](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L49) take $k\ge0$, $T=\mathrm{tower}\ 3\ (12k+90)$, $\delta=1/(k+2)$. A violation gives $L>\log T$ and $x>\delta L+(1-\delta)\log T$. In particular $L>16+2\log(k+2)$ by the tower recursion. Hence an upper bound $A_n\le e^{\delta n/2048}$ on **all dyadic** $n\ge n_0(k)$ with $n_0(k)\le512\log T/\delta$ suffices. The shorter variant uses $12\log T/\delta$ and rate $\delta/48$ together. A qualitative root limit does not deliver either printed modulus.

**Exact Fourier statement.** With $w=z/(1-z)$ and $X=64^n$, define $F_d=\sum_{d\mid j,\ j\le X}\mathrm{rad}(j)^{-w}e(j\theta)$ and $H_d=\sum_{d\mid j,\ j\le X} j^{w-4}\mathrm{rad}(j)^{-w}e(-j\theta)$ over positive integers. Then

$$ A_n=[z^n]\sum_{d\le X}\mu(d)\int_0^1 F_d(\theta,w)^2H_d(\theta,w)\,d\theta . $$

One must **extract the coefficient**; the integral itself is not the number $A_n$. The constant Fourier mode enforces addition, and the divisor sum is $[\gcd(a,b)=1]$. Only then are all three legs pairwise coprime, so the product of individual radicals equals $R$. For $j=2^t$, $t\ge1$, the diagonal $(j,j,2j)$ has raw exponential base $2j/8=j/4$, not $2j/2$ before projection. Exactly $d=1,2$ contribute nonzero opposite Möbius weights. Using absolute values gives two instead of zero and retains a spurious linear-log excess. At $t=0$ the primitive diagonal must remain. The [exact group-algebra check](../checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py#L452-L499) compares rational bases and rational weights at $X=64,193,512$ (all coefficients simultaneously for each fixed cutoff), and checks the diagonal through $t=255$. It does not enumerate $A_n$ to large $n$.

## Reproduction and limits of certification

The assigned worker ran all arithmetic. The original *checker* *(private archive)* SHA-256 `ab7f193f6c36b1e8eef65c0c2cc0bd0a46bf5adf1474079933688e963ae94afe` ran **unchanged**, exit 0, after supplying the missing cypari2, cysignals and matching PARI library in the private work directory. It reported 189 quartic, 185 octic, 13 degree-16 fields (split order counts 9,5,3,1), five form controls, local tests through 10,000, zeta ratio $-3.0$, eta coefficient $-0.11626502$ and the tied/filter and spike tests. Replay output digest `f87336f69df6ad1bfec139080874d99aca112b5c8f19bfa6f6c9c19c56aca1b5`.

Standalone reproduction, Python 3.12, SymPy, NumPy, mpmath, GP 2.15.4 and GNU C++17/OpenMP on little-endian 64-bit Linux. Run in the authorized compute environment; choose a dedicated cache. Omit `--repo .` only for standalone operation without the checkout. `--classes-only` in place of `--selftest` runs just the class and local portion.

```sh
python3 -B attacks/checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py --selftest --repo . --work crucible-cache --jobs 5
```

The classification checkpoints are 256 segments, each two MiB. The final run reused the previously generated prime stream and fixed and floating sums **after digest checks**. The [driver](../checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py#L635-L722) regenerates missing computations, checks prime count and exact integer checksums, rebuilds the singular brackets and controls, and writes `blocks.csv` and `classes.csv`. Fixed-center digest `53490b775a480c6ac7bef48e00dc3726afd51014b7206c401c70f19365a46b01`; block CSV `480f11e2a1f549156daee0531fe8ba742e9b93218b9de73d2ec0c64e9af8a1a3`; final stdout `82d547edeb3178b977627ce78a50cae2c6ee81c0d5637969eeadad6a9a8784a5`. Floating output bytes can depend on compiler/BLAS. Final exit 0; 12 negative controls rejected, including local signs, ramification, a mixed ideal orientation, lost multiplicity, summing duplicate poles, absolute Möbius weights and census deletion. They test the stated finite predicates, not every implementation error or any universal estimate.

## Literal bindings, List B / List A and score

The archive SHA-256 is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (346,624 bytes); 41 regular members, 314,896 payload bytes, each matched its source copy. The printed specifications, not placeholder proofs or the title of an anchor, determine the following arrows.

| Binding | Exact scope of arrow |
|---|---|
| [ArtinHolomorphy:27–60](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L60) | Unconditional B1 diagnosis; fixed-$r$ signed estimate along an unbounded subsequence $\Rightarrow$ both finite excess supports $\Rightarrow$ ordinary pair, quartic and all nontrivial constituents here. At each prime a prime above exists and the decomposition group surjects onto the residue group. The archived congruence implies stabilization of that prime and fixes the Frobenius coset. Lifts differ by inertia acting trivially on the invariant space; conjugating the prime intertwines the determinant. Thus all allowed choices agree, and absolute convergence gives the unordered product for $\Re s>1$. Not the universal quantifier over base fields and Galois extensions. |
| [DedekindConjecture:10–24](../../statements_only/statements_only/DedekindConjecture.lean#L10-L24) | Same conditional input $\Rightarrow$ both clauses inside this splitting field by the genuine complements in B1. The all-fields quotient and all embedded-pair clauses remain open. |
| [ExtendedRiemannHypothesis:8–14](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L14) | (3) at $r=0,\kappa=3$ for each $1/\zeta_F$ would exclude right-half zeros; reflection then gives the zero clause for the entire $(s-1)\zeta_F$ (nonzero at 1). None of the spin tests proves this or any vertical growth estimate required for a contour shift. |
| [AbcInequalityRationals:15–49](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L49) | (4) $\Leftrightarrow$ qualitative abc; B7's uniform modulus $\Rightarrow$ the printed statement. The field and relative variants are not consequences of this calculation. The surplus in B5 uses a specified ideal power; it is not the archived log-wedge lattice or an absolute norm estimate. |

**List B — proved / computed.** B1–B2 and B7 verify the reductions; B3 proves the diagonal and independent-phase obstruction, including adaptive filters. B4 certifies a signed binary field realization, the literal spin blocks through five and distinguishes numerical controls. B5 proves the unrestricted all-fixed-powers obstruction on unrestricted triples and the refined magnitude comparison on every admissible triple. B6 computes both order conventions, all benchmark forms and six exact coarse failures. The shorter spike is a sufficient implication. These are paper arguments and finite computations with different evidence limits.

**List A — open.** Neither (C) nor finiteness of either genuine excess support is proved. Prefix behavior beyond five is not a full block calculation. There is no independent absolute section or unbounded positive-gap lower obstruction to unrestricted stabilization, no printed modulus, no universal Artin, Dedekind, ERH, abc, Axiom D or geometric closure. No common upper-bound theorem follows from convolution alone.

**Gate C: 0/6** (ABC, AXD, ERH, ARTIN, DED, GEOM unchanged). **Research Leverage: HIGH** under the [two-axis rubric](../../tools/LANE_COMPLETION_SCHEMA.md): the no-go extends from a line to every fixed power and every direction of a specified lattice; the signed target provably separates independent phases even after adaptive projection. **Foundational leverage:** the same marked-response calculation separates the cost of selecting a representative from the arithmetic sign, with an explicit obstruction in each setting, not a common conjectural solution. **Next attack:** test an actual reciprocity identity on the split-prime/cofactor pairs of (C) near $\log p=(16/15)n$, retaining the two traces and comparing against the $5/3$ barrier before claiming cancellation. Independent review should prioritize the conditional covariance/net step and the eight-direction projection in (U).
