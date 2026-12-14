# Wall 1: exact transport price and a conic quotient extraction lemma

Date: 2026-12-13. Source snapshot: `570b3e1cbc03c5ec64b7b668ba3af55c96e4e85a`.

**Decision.** The four-log parameter barrier and the independent-copy variance identity survive. The latter does not supply an arithmetic packet construction or the literal archive cutoff. Two concrete additions sharpen the next attack:

1. The full product-cube translation has an exact variance–norm identity. If assembly pays its ordinary coefficient norm, the proposed variance improvement still misses the literal Row 02 budget for every `n >= 20`.
2. On the connected conic obstruction, a polynomial relation **outside the known conic ideal** gives a quantitatively bounded linear normal. This replaces the false inference from an arbitrary small polynomial by an explicit, testable quotient-ideal condition.

**Accounting.** Gate C delta: **0/6 anchors, 0/41 files**. Gate D delta: **0/6, 0/41**. No Lean compilation or new arithmetic product-jet theorem is claimed. The new paper lemmas below require independent review before downstream promotion.

## 1. LOAD-BEARING PROVED

### 1.1 Literal interfaces and the scope of the existing progress

[theorem | unchecked | instance] The immutable [Row 02 statement](../../statements_only/statements_only/AbcInequalityRationals.lean) asks, for every natural `n`, for the multiplier

\[
K_n=T_3(12n+90),\qquad T_0(x)=x,\quad T_{j+1}(x)=2^{T_j(x)},
\]

at exponent increment `1/(n+1)`. A bound `T_3(C n^2)` does not meet that statement merely because it has the same tower height.

The immutable [Row 18 statement](../../statements_only/statements_only/EffectiveSubspace.lean) includes **both** a product inequality and the strict height hypothesis

\[
B(r,R,d,n)\left(1+H_L+\log|\Delta_K|+
\sum_{v\in T}\log Nv\right)<h(x),                                      \tag{1}
\]

where `B=singleBound`. Its conclusion is a nonzero normal of height at most
`4^r(r+1)^2(1+H_L)`. Consequently, moderate-height examples satisfying only the product condition are not counterexamples to Row 18. The repeated “no lower threshold” assertion in the [earlier core proposal](../wave-20/carbon_w20_atg_core_dissection_and_common_theory.md), including `KILL-CT1-SMALL-H`, is incorrect.

The existing [all-rank descent](../wave-20/astra63_w20_effective_subspace_row18_allrank_descent.md), with its [subsequent audit](../wave-20/carbon_w20_ultrab_seat7_audit_row18_intake2_l2r13.md), already supplies an implication from effective bounded-degree truncated Vojta to a **computable** height cutoff with the printed normal bound. This report does not redo or close that implication. Its missing quantitative comparison with the printed `B` remains open, as does the arithmetic premise. The HN normal bound by itself is not the remaining obstacle in that conditional route.

### 1.2 Four logarithms: what parameter optimization actually proves

[theorem | unchecked | universal] This independently checks the parameter-system statement in [the prior four-log analysis, §1.2](../wave-20/astra63_w20_track1_atg_core_dissection_and_3wall_engine.md). It is an optimization theorem about the stated system, not a theorem asserting that integer triples attain its extremizers.

Let `N >= 2`. For `0 < beta <= 1`, allow an integer `s`, a dyadic integer `k`, and a positive real `H` subject to

\[
\log s\ge4000/\beta,\qquad k\ge e^{s^{300}},\qquad
H\ge\exp(1000k^{10000}).                                               \tag{2}
\]

The first condition is exactly the feasibility of `epsilon <= beta/100` and `epsilon log s >= 40`. Define

\[
K_*:=\sup\left\{\exp\!\left(H\frac{N\beta-1}{N-1}\right):
\text{no }s,k\text{ satisfy (2) for }H,\beta\right\}.
\]

Then

\[
\left|\log_2^{[4]}K_*
-\left(\frac{1200000N}{\log 2}+\log_2\frac{10000}{\log2}\right)\right|
<2e^{-1000N}.                                                         \tag{3}
\]

**Proof.** Only `beta > 1/N` can increase the supremum beyond one. Put
`Z=exp(1200000N)` and `A=10000Z/log 2`. Choose

\[
s_N=\lceil e^{4000N}\rceil,\qquad
j_N=\lceil s_N^{300}/\log2\rceil.
\]

For every such `beta`, these parameters are admissible once
`H >= exp(1000 * 2^(10000 j_N))`. Since `(N beta-1)/(N-1) <= 1`, three binary logarithms give

\[
\log_2^{[3]}K_*\le10000j_N+11
<A(1+e^{-1000N}).
\]

Here `s_N^300 <= Z(1+600e^(-4000N))`; the ceiling contributes at most `10000`, and both errors are less than `A e^(-1000N)` for `N >= 2`.

For the lower bound take `delta=e^(-2000N)`, `beta=1/N+delta`, and
`Z'=exp(1200000/beta)`. Every admissible `s,k` satisfies `k >= exp(Z')`. Therefore

\[
H=\tfrac12\exp(1000e^{10000Z'})
\]

is infeasible. Its logarithmic excess is greater than `H delta`. Taking three binary logarithms, and absorbing `2000N+log(2 log 2)` into the enormous positive leading term, gives

\[
\log_2^{[3]}K_*>10000Z'/\log2.
\]

Since

\[
Z'/Z\ge1-1200000N^2e^{-2000N}>1-e^{-1000N},
\]

one further logarithm proves (3), using
`|log_2(1+u)| < 2|u|` for these tiny positive or negative errors. All estimates are uniform for `N >= 2`. The auxiliary choices in the previous analysis do not repair this scale separation; using (3) arithmetically still requires the stated internal exclusion theorem. This audit neither infers that theorem from a comparator fixture nor treats its printed `sorry` body as a proof.

**Exact public-cutoff boundary.** For every positive integer `k` and natural `n`,

\[
3^{2^{k^3}}\le T_3(12n+90)
\quad\Longleftrightarrow\quad k\le2^{4n+30}-1.                        \tag{4}
\]

Indeed two binary logarithms reduce the inequality to
`k^3+log_2(log_2 3) <= 2^(12n+90)`, and the added constant lies strictly between zero and one. The right side is the cube of the integer `2^(4n+30)`. In particular, for the public dyadic count `k=2^(S^50)`, (4) is exactly `S^50 <= 4n+29`, not the weak endpoint `4n+30`. This agrees with the prior endpoint correction.

### 1.3 New exact transport theorem: dispersion has a measurable price

[theorem | unchecked | class] Fix integers `D >= 2`, `m >= 1`. Let

\[
V_{D,m}=\left\langle X_1^{\alpha_1}\cdots X_m^{\alpha_m}:
0\le\alpha_i<D\right\rangle_{\mathbb Z},\qquad
\|P\|_1=\sum_\alpha|c_\alpha|.
\]

For integer shifts `a=(a_1,...,a_m)`, let `T_a P(X)=P(X+a)`. This is an integral unimodular map of `V_(D,m)`, with inverse `T_(-a)`, and

\[
\boxed{\|T_a\|_{1\to1}=\|T_{-a}\|_{1\to1}
=\prod_{i=1}^m(1+|a_i|)^{D-1}.}                                    \tag{5}
\]

At every finite prime, both maps have integral matrices and operator norm one for the coefficient sup norm.

**Proof.** The coefficient of `X^beta` in `T_a X^alpha` is
`prod_i binom(alpha_i,beta_i) a_i^(alpha_i-beta_i)`. Thus each column sum of absolute values equals
`prod_i(1+|a_i|)^alpha_i`. Its maximum occurs at `alpha_i=D-1`, and that monomial realizes the norm, so (5) is an equality. The binomial composition law gives the inverse. In a degree-compatible ordering the matrix is triangular with diagonal entries one. Integrality and a unit diagonal give the finite-prime assertion.

Let the `U_i` be independent uniform variables on
`{0,1/(D-1),...,1}`, and put `Ubar=m^(-1) sum U_i`. The exact variance is the known identity

\[
\operatorname{Var}(\overline U)=\frac{D+1}{12(D-1)m}.                 \tag{6}
\]

For the simultaneous unit shift, write `C=||T_(1,...,1)||_(1->1)`. Combining (5) and (6) gives the new exact resource identity

\[
\boxed{\operatorname{Var}(\overline U)\,\log_2 C=\frac{D+1}{12}.}     \tag{7}
\]

The proof of (6) is elementary: a uniform integer in `0,...,D-1` has variance `(D^2-1)/12`; normalization and independence supply the two denominators. Independence is part of this probability model. It is not supplied for arithmetic packets by writing down the formula.

**Archive consequence with an explicit assembly hypothesis.** Suppose an attempted product-cube construction requires standard deviation at most `1/(n+1)` and its assembly step pays the coefficient norm through

\[
k\ge C.                                                            \tag{8}
\]

This is a named hypothesis about the proposed assembly, not a universal lower bound on every possible arithmetic transport. Put `L=m(D-1)`, so `C=2^L`. Equations (6)–(7) imply

\[
L\ge\frac{D+1}{12}(n+1)^2\ge\frac{(n+1)^2}{4}.                     \tag{9}
\]

Equation (4) requires `L <= 4n+29`. For every `n >= 20`,
`(n+1)^2/4 > 4n+29`. At `n=20` the binary cube requires `m >= 111`, while the literal cutoff allows `L <= 109`. Therefore (8), ordinary full-cube coefficient transport, and the variance target cannot jointly prove the literal Row 02 budget for any `n >= 20`.

This does **not** refute a genuine reduction from four exponentials to three. It distinguishes `T_3(poly(n))` from the specific `T_3(12n+90)` required by the archive. An improved arithmetic construction might amortize the operator charge, use a different norm with controlled comparison costs, or replace this dispersion criterion. Those possibilities remain open.

**A second exact accounting guard.** The cube has rank `D^m`. Under diagonal substitution `X_i=t`, its image has rank `m(D-1)+1`, and the kernel has rank

\[
D^m-m(D-1)-1.                                                       \tag{10}
\]

All total degrees from zero through `L=m(D-1)` occur, proving the rank statement. The pushforward distribution retains its multinomial multiplicities. If those multiplicities are discarded and distinct image monomials are given equal weight, the normalized degree variance becomes

\[
\frac{L+2}{12L},                                                    \tag{11}
\]

which tends to `1/12`, rather than zero. Thus diagonal compression is not a cost-free way to obtain both polynomial rank and the original concentration law. Formula (10) does not itself rule out a weighted quotient construction.

### 1.4 Connected Row 18 obstruction: exact normal and radical accounting

[theorem | unchecked | class] Let `a,b` be coprime positive integers, `c=a+b`, and

\[
z=(a^2,ab,bc),\qquad M=\max(a^2,ab,bc),\qquad
Q=XZ-XY-Y^2.
\]

The four rows `X,Y,Z,X+Y+Z` form a connected rank-three circuit; every three-row determinant is `+1` or `-1`. Their values are `a^2,ab,bc,c^2`, and `z` is primitive. Choose the coordinate frame at infinity. At each prime dividing `abc`, omit a unit among the four values. Then

\[
\mathrm{LHS}=\frac1{M^3c^2}\le M^{-4}.                             \tag{12}
\]

**Proof.** Primitivity provides a unit at every prime. The product of all four values is `a^3 b^2 c^3`, so the finite selected product is its reciprocal. The archimedean coordinate product is `a^3 b^2 c/M^3`. Since `M <= c^2`, (12) follows. Thus the product hypothesis holds already at precision `n=0`.

Every integral normal is uniquely of the form

\[
(u,v,w)=(bt,-at-cs,as),\qquad (t,s)\in\mathbb Z^2.                  \tag{13}
\]

Indeed reducing `ua^2+vab+wbc=0` modulo `b` and then modulo `a` gives `b|u` and `a|w`; division by `ab` gives (13). Its coefficient gcd is `gcd(t,s)`. Moreover

\[
\boxed{\min_{0\ne y\in\mathbb Z^3,\ y\cdot z=0}\|y\|_\infty
=\max(a,b).}                                                       \tag{14}
\]

If `a >= b`, a nonzero `s` already costs at least `a`, while `s=0` costs at least `a` in the middle coefficient. If `b >= a`, a nonzero `t` costs at least `b`, and `t=0` costs at least `c`. The normal `(b,-a,0)` attains the bound and is primitive. Its logarithmic projective height is therefore exactly `log max(a,b)`.

This sharpens the existing lower bound to an equality; it does not create a new obstruction family. It confirms that `Q(z)=0`, despite its three coefficients of absolute value one, cannot imply a normal of height at most `1024`.

For `max(a,b)>e^1024`, any use of Row 18 must also enforce (1). If Row 18 holds, contraposition therefore gives

\[
\log M\le B(3,4,1,0)(1+\log\operatorname{rad}(abc)),
\qquad
c\le2(e\operatorname{rad}(abc))^{B(3,4,1,0)/2}.                      \tag{15}
\]

This is the already identified polynomial-abc burden of this connected family. The radical condition cannot be omitted from a claimed linear extraction argument.

### 1.5 New constructive mitigation: novelty modulo the conic ideal suffices

[theorem | unchecked | class] Let `a,b` be as in §1.4 and let
`P in Z[X,Y,Z]` be homogeneous of degree `d >= 1`. Suppose

\[
P(a^2,ab,b(a+b))=0,\qquad P\notin(Q)\subset\mathbb Q[X,Y,Z].         \tag{16}
\]

Then

\[
\boxed{\max(a,b)\le2^d\|P\|_1,\qquad
h(b,-a,0)\le d\log2+\log\|P\|_1.}                                \tag{17}
\]

If instead the coefficient sup norm is at most `exp(A)`, a convenient sufficient bound is

\[
h(b,-a,0)\le A+d\log2+\log\binom{d+2}{2}.                          \tag{18}
\]

**Proof, including the ideal test.** Define the homogeneous binary polynomial

\[
F(A,B)=P(A^2,AB,AB+B^2),\qquad \deg F=2d.
\]

The kernel of this homogeneous substitution is exactly `(Q)`. To see this, `Q` is primitive and linear in `Z` over `Q[X,Y]`, with coprime leading and constant coefficients `X` and `-XY-Y^2`; it is irreducible. On `X != 0`, the conic is the graph
`Z/X=Y/X+(Y/X)^2`. A polynomial vanishing under the substitution vanishes on that graph, so some power of `X` times it is divisible by `Q`. Since `Q` is prime and does not divide `X`, the polynomial itself is divisible by `Q`. The reverse inclusion follows by direct substitution. Thus (16) guarantees `F != 0`.

Write

\[
F(A,B)=\sum_{j=j_0}^{j_1}c_j A^jB^{2d-j},\qquad c_{j_0}c_{j_1}\ne0.
\]

The condition `F(a,b)=0` with positive `a,b` implies `j_1>j_0`. Divide by the nonzero endpoint powers `a^j_0 b^(2d-j_1)`. Reducing the resulting integer equation modulo `a` and `b`, using coprimality, gives

\[
a\mid c_{j_0},\qquad b\mid c_{j_1}.
\]

Hence `max(a,b) <= ||F||_infinity <= ||F||_1`. A monomial
`X^iY^jZ^k` contributes a binary polynomial of coefficient norm `2^k <= 2^d`; the triangle inequality yields `||F||_1 <= 2^d||P||_1`. This proves (17). Counting degree-`d` monomials proves (18).

**Why this is useful.** On this family, an arithmetic construction producing a relation satisfying (16) and

\[
d\log2+\log\|P\|_1\le1024                                        \tag{19}
\]

would produce the required small normal immediately. A relation in `(Q)` has no such force. The next packet construction can therefore be tested in the graded quotient `Q[X,Y,Z]/(Q)`, with a precise coefficient-and-degree budget, instead of being credited for rediscovering the fixed conic. No such arithmetic production theorem is proved here. For a nonhomogeneous relation, homogenization must be specified first; (17) cannot be invoked without charging the resulting degree and coefficient changes.

### 1.6 Exact finite verification and its limits

[theorem | unchecked | finite_test] The [stdlib verifier](../checks/progress_validation_wall1_check.py) completed **71,013 exact finite checks** and rejected **7/7 explicitly scoped mutations**. It executed in approximately `0.12` seconds in the available environment. It used no floating-point arithmetic or external packages.

| Control | Instances and outcome |
|---|---|
| Product distribution | 25 fully enumerated grids; exact variance, resource identity, diagonal image, and unweighted collapsed variance agree. |
| Integral transport | 18 explicit translation matrices, with integer shifts `1,2`; norms and every entry of the product with the inverse agree. |
| Archive budget | 9,519 `(n,D)` pairs with `0 <= n <= 500`, `2 <= D <= 20`; binary full-cube failure starts exactly at `n=20`. Universal coverage follows from (9), not this finite scan. |
| Conic geometry | Kernel/image dimensions through degree `8`; all four circuit frames are unimodular. |
| Arithmetic controls | 255 coprime positive pairs with `a,b <= 20`; exact selected products and normal parametrization. 1,275 constructed novel relations verify endpoint divisibility and the height bound. |
| Mutations rejected | Missing `1/m`; underpriced transport; discarded diagonal multiplicity; allowed base-3 equality; omitted ideal-novelty hypothesis; wrong normal minimum; dropped one `c` factor. |

The script does not certify the manuscript premises, effectiveness of Vojta, arbitrary arithmetic product-jet compatibility, or an archive statement. The proofs above carry the universal assertions. No Lean executable was available for this lane.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Arithmetic product-jet assembly remains open.** Equations (5)–(7) solve an elementary integral translation problem. They do not prove Witt multiplication compatibility, local contact preservation, the simultaneous arithmetic height comparison, or an index-descent theorem. Those are the missing bridges between the cube probability model and abc. The known four-log bound is a barrier for its declared parameter system, not a lower bound on all future methods.

**Literal Row 02 target.** A construction retaining the final form `3^(2^(k^3))` must prove `k <= 2^(4n+30)-1`, including every transport and index cost. Under `m` of order `n^2`, a schematic sufficient goal would be an effective residual logarithmic assembly charge of order `sqrt(m)` with constants inside (4). Simply proving that the charge is polynomial in `m` does not meet this gate.

**Conic quotient target.** Produce a homogeneous relation satisfying (16) and (19) from the full Row 18 hypotheses, including (1). The previously known relation `Q` must be removed before counting rank or claiming novelty. Passing this benchmark would close only this rational connected-conic slice; arbitrary fields, configurations and the complete Row 18 theorem still require their own argument.

**Existing all-rank route.** Preserve its effective-Vojta premise and compare its complete exceptional-recursion cutoff with `B`. This lane makes no claim to have bounded that recursion.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

1. **REFUTED: “Row 18 has no lower height threshold.”** Its literal `hlt` hypothesis is (1). Retire `KILL-CT1-SMALL-H` as stated; a proposed counterexample must satisfy that strict hypothesis.
2. **REFUTED under the explicit assembly hypothesis (8): full-cube independent variance improvement plus ordinary coefficient transport closes the literal Row 02 cutoff.** The exact failure starts at `n=20`. A three-level bound with a polynomial top argument remains a potentially meaningful weaker result.
3. **REFUTED: arbitrary small nonlinear relation implies the printed linear normal.** The already known conic family has a fixed three-term quadratic and exact minimum normal house `max(a,b)`. The new surviving replacement is (16)–(19).
4. **CORRECTION: a short nonzero dual vector makes the lattice minimum small, not zero.** For the full lattice `Z z+t Z^3`, with integral `z` and positive integer `t`, the first dual minimum is positive. If `b dot z=0` and `b` is an integer vector, then `b/t` belongs to the dual. Every independent triple in the primal lattice contains a vector of norm at least `t/||b||_2`: otherwise all three integer pairings with `b/t` have absolute value less than one and vanish, putting three independent vectors in a plane. This is the precise obstruction used in the [later connected test, §1.3](../wave-20/astra63_w20_track1_atg_core_dissection_and_3wall_engine.md). The earlier literal assertion `lambda_1=0` should not be propagated.

The coordinator should add the first, second and fourth corrections to the live errata. The third is already recorded there; (17) supplies its sharper replacement interface.

## 5. DO-NOT-REDO & KILL CRITERIA

- Do not re-optimize (2) expecting a tower-level improvement; (3) prices that exact system.
- Do not equate `T_3(poly(n))` with `T_3(12n+90)`. Apply (4) before an archive-closure claim.
- If a full-cube construction uses the variance target and pays `k >= ||T_(1,...,1)||_(1->1)`, kill its literal Row 02 claim for `n >= 20`; reconsider its weaker quantitative output separately.
- If diagonal compression drops multiplicities, recompute the distribution: (11) kills the claimed `1/m` variance.
- If a conic-family certificate lies in `(Q)`, it contributes no new relation for (17). Demand a nonzero quotient class and its explicit price.
- If a Row 18 candidate omits (1), it has not tested the archive statement.

**Next attack.** Build the arithmetic contact/transport map on the conic quotient first. The success certificate is a nonzero homogeneous quotient class satisfying (19) under the full Row 18 hypotheses. At the same time record its integral transport norm and the actual assembly inequality, so a promising probabilistic improvement cannot hide the cost exposed by (7).

```yaml
completion_record:
  proved: "[theorem | unchecked | class] Exact integral product-cube translation norm and variance-times-log-norm identity; scoped literal Row 02 budget obstruction for n >= 20 under k >= C; exact normal minimum for the connected conic; a homogeneous integer relation outside (XZ-XY-Y^2) gives normal height <= d log 2 + log ||P||_1. Rechecked the prior four-log optimization theorem for its declared system. 71,013 exact finite controls and 7/7 scoped mutations rejected."
  open_assumptions: "Arithmetic product-jet compatibility and assembly remain unproved. The n >= 20 obstruction assumes the full cube, coefficient l1 norm, stated variance target, and k >= C. Novel conic relation production at the required price is open. Effective Vojta and comparison of the all-rank recursion cutoff with singleBound remain open."
  hunches: "none"
  refuted: "Row 18 no-height-cutoff claim; naive full-cube variance-to-literal-Row-02 inference under the explicit assembly hypothesis; zero dual-lattice minimum wording. Prior cheap-conic-to-small-normal refutation is revalidated and sharpened."
  do_not_redo: "Do not omit Row 18 hlt; do not equate tower 3 with polynomial top argument to tower 3 (12n+90); do not discard diagonal multiplicities; do not count relations in the known conic ideal as new quotient rank."
  gate_c_delta: "0/6 anchors; 0/41 files. Gate D delta also 0/6 and 0/41."
  research_leverage: "MEDIUM — replaces an unpriced variance proposal by an exact resource test and a false nonlinear-to-linear step by a constructive quotient-ideal interface."
  audit_needed: "Independent review of §§1.2–1.5; no kernel certification is claimed."
  next_attack: "Construct a nonzero homogeneous conic-quotient relation with d log 2 + log ||P||_1 <= 1024 from the complete Row 18 hypotheses, recording every arithmetic transport charge."
  deliverables_sha256:
    report: "attacks/wave-21/progress_validation_wall1.md f61d3086a5fd85d44234e82d82aa7f8052971c7c118c69ec6fafbe5adeec29dd"
    verifier: "attacks/checks/progress_validation_wall1_check.py a373db583a21ed548ac3a16f919deb8af39490e76f9a10f6f673d652ff6ad99d"
```

Seal convention: the report digest hashes its UTF-8 bytes with its own report digest replaced by 64 zeros; the verifier digest is literal.
