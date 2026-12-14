# R10 · Signed Toeplitz index without a zero-spacing hypothesis · §§1.89–1.91

## K0 Pin
Report: attacks/persistent/astra63_phase2_unified_lab/ROUND10_REPORT.md
Commit: d871562a8679ee9e4a8a76c2b01aadfa886f9991
SHA-256: 454a9eb5394c45c628a1a6da8ec453d911efd987573def20351f6d5fbc60a8fb
Proof span: L 4936-5071

## K1 Centerpiece
L 4961-4973
> Let $i_B(\psi)$ count the eigenvalues below $-m^{-B}$. With the same logarithmic measures and restrictions as in (221),
> $$
>  \begin{array}{ll}
>  \text{matching form} &\Longrightarrow T_\psi\succeq0\quad\text{on every row},\\
>  \text{no matching form} &\Longrightarrow
>  \displaystyle\liminf_{Z,Y/Z\to\infty}
>   \frac1{\log(Y/Z)}
>   \sum_{\substack{Z\le m<Y\\(m,M)=1}}\frac1{m^2}
>   \sum_{\psi\bmod m}^{*}\mathbf1_{(185)}\mathbf1_{i_B(\psi)\ge q}
>        \ \ge c_a>0\qquad(q=1,2,\ldots).
>  \end{array}                                                               \tag{259}
> $$
> The constant is independent of q. In particular **one sequence with tight negative index suffices**, even if the indices do not vanish. The statement holds for every sufficiently large fixed B, with the lower threshold for B independent of q. Equivalently one may ask for this tightness for arbitrarily large fixed B, thus avoiding a numerical choice of the constant. Entry errors at most $m^{-B-1}$ are allowed if the matrix is kept Hermitian. The required upper estimate is open. This gives another class criterion for the same literal Artin and Dedekind targets as (252). Its primes lie in a fixed power of the conductor. It does not require the prime sum to have a bounded error independently of m after discarding higher powers.

L 5040-5044
> **PROVED-FULL [equivalence | unchecked | class].** In (259) one can count just the eigenvalues
> $$
>                   \lambda<-\exp\big(-B(\log\log m)^2\big)                     \tag{263}
> $$
> for all sufficiently large fixed B, with the same cutoff $m^{3B}$ in (258). For this assertion allow Hermitian entry errors at most $\exp(-2B(\log\log m)^2)$. The matching case gives no such negative eigenvalues even with those errors. The gain is from localizing the interpolating vector inside the **same** coefficient space. The earlier bound (262) applies to every twist, whereas this improvement uses a density-one set.

## K2 Dependency rows
| id | anchor | status | first use |
| --- | --- | --- | --- |
| Location | L 2684-2686 | ASSUMED | (250), reality of ordinates in (260) |
| Local phases | L 3800-3805 | IMPORTED@d871562 | (259) parity and open arcs |
| Log mass | L 4361-4369 | IMPORTED@d871562 | (259) primitive twists, fixed exclusions |
| Transport | L 4817-4832 | PROVED-HERE, unchecked | negative components, q=1 |
| Support | L 4304-4322 | PROVED-HERE, unchecked | q disjoint closures, no isolated support |
| Kernel | L 4938-4959 | PROVED-HERE, unchecked | (260) both Fourier signs and ramified powers |
| Signed form | L 4977-4982 | PROVED-HERE, unchecked | min-max on indicator polynomials |
| Grid | L 3346-3365 | PROVED-HERE, unchecked | density-one refinement of (261) in §1.91 |
| Min-max | L 5028-5032 | PROVED-HERE, unchecked | (259) integer negative mass and tails |
| Localization | L 5046-5064 | PROVED-HERE, unchecked | (263) via (264) in the same coefficient metric |
| Rank | L 5066-5071 | PROVED-HERE, unchecked | positive part of the shifted excess |
| Indicators | L 5034 | COMPUTED, K6 | finite control for (260) only |

## K3 Hypotheses & constants
Fix §1.23 input, all-twist top-field ERH including both input and dual inducing lines (`L 2684-2690`; satisfied unconditionally by compiled Gate C `ExtendedRiemannHypothesis.Statement`), real centre $a$, and (185) independently of $m$.
Restrict to primitive twists $\psi \bmod m$ coprime to $M$ on the `(221)` domain with $m$ sufficiently large (`L 4959`; onset in $m$ may depend on $q$ and fixed input, required for conductor $Nm^2$, `L 4982` support $2.5n<3Bl$, non-principality in `L 4994`, and matching error $ne^{-2BL}<e^{-BL}$ in `L 5040`).
L 4938-4959 uses $l=\log m$, fixed integer $B$, $n=\lceil Bl\rceil$, $T_{jk}=b_{k-j}$ and all powers through $m^{3B}$; upstream black-box dependencies are `§1.48 (155)`, `§1.74`, `(219)`, `(242)`, `§1.86`, and `(250)`.
Group at gaps $\le l^{-4}$, with no internal separation. Apply (261) on the entire oriented contour to get (262).
L 5026 requires $s\le n$, $B>2C_0+2$, $cB>2C_0+2$ for degree, norm and tail respectively.
L 5064 additionally takes $B>\max(C+A+2,2C_1+2)$ after choosing $A$ for decay in (264).
These are sufficient bounds independent of fixed $q$.
Only the refined test discards a vanishing logarithmic mass for the finer grid. Entry tolerances apply after summation.

## K4 Non-vacuity
Satisfier: In the finite indicator test take $r=8$, orders $(1,1,1,1,1,-2)$ and the last block. Total $3$, selected form $-2$.
Excluded: With six orders $+1$ the same form is $+1$ and every block is nonnegative. No negative direction survives.
Boundary: For $n=1$, $T=[-\epsilon]$, strict index and minimum correction rank are both zero. At $-2\epsilon$ both are one for $\epsilon>0$.

## K5 Kill list
1: Recheck the q-subinterval argument with touching endpoints. It needs disjoint closures and a q-independent mass.
2: Integrate the count in (261) from $l^{-5}$, including holes. A unit count alone costs an extra $\log l$.
3: Check degree after substituting $z^J$ and multiplying by the localizer. Test the Gram bound before changing basis.
Not claimed: The finite controls supply no arithmetic realization of nonmatching under ERH, growth proof, tightness estimate or open-case matching.

## K6 Replay
Command: cd attacks/persistent/astra63_phase2_unified_lab/scripts && python3 -B -c 'from transport_r10 import toeplitz; import hashlib,json; print(hashlib.sha256(json.dumps([toeplitz(2**i) for i in range(3,9)],separators=(",",":")).encode()).hexdigest())'
Expected SHA-256: 00b12f2bde53ce537ea13355d31b0e598ee3ef930946f504e90cc6dc714eac60
Threshold mutation: In transport_r10.py:178–235 change the selected-mass test from < 0 to <= 0 in memory. The zero-mass triples increase the per-scale count from 112 to 136 and break the digest.
