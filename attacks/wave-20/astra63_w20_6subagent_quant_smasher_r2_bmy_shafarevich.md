# Wave 20 · Quantitative thresholds, Round 2 · Weighted BMY and Shafarevich

**Disposition.** Row 05 now has a proposed paper derivation of all seven conjuncts from the frozen effective Vojta solver and the geometric steps in §§2.0–2.4. The assertion most in need of an independent proof is the relative Higgs inequality (4) on every exceptional stratum. Row 29 still needs a recursive exponent uniform in the format, along with the geometric and descent hypotheses in §2.7b for general type. **Zero new accepted closures.**

| [Ledger convention](../../STRENGTH_LEDGER.md#L5-L16) | Anchors | Whole archive files | Change in this report |
|---|---:|---:|---|
| Gate C, trusted-import-allowed paper results | 1/6 | 3/41, Rows 20, 31 and 27 | 0 anchors, 0 files |
| Gate D, strict unconditional | 0/6 | 0/41 | 0 anchors, 0 files |

The ledger at `17f07df` records Row 20 as kernel-compiled. This round performed no Lean builds and adds no kernel claims. Paper claims marked `unchecked` require independent review before downstream use. The `independent_audit` tag on a finite test records a check against an independent calculation or reference value. It gives no cross-family sign-off on the general theorem. No effectivity assertion about a routine with unbounded output is counted as a printed numerical bound. Sections use local symbols and equation numbers. Throughout $T_0(x)=x$, $T_{i+1}(x)=2^{T_i(x)}$ and logs are natural unless marked.

**STEER-EPOCH 4H-C1-BRIDGE-A-O1-O5-KILL | APPLIED** in §§1.3, 2.0–2.4 and 4.1–4.2. **STEER-EPOCH 4H-C1-SKOLEM-L132-KILL | APPLIED** in §1.2. The [Round 1 results](astra63_w20_6subagent_quant_threshold_smasher.md) at `2e36c68` are the starting point. Integration began at `e706a4ef6c246db05be358d6f58e0370cbcc4f5f` and incorporates the [subsequent errata](ACTIVE_ERRATA.md#L145-L157), including the five objections at `c7dc195` and the additional order-nine and cyclic evidence at `35ba8cc`.

All six parallel assignments used the following executed model and explicit `reasoningEffort`. The two mathematical columns separate work independent of the imports from applications or limits of the imports.

| Seat | Executed model | Effort | Unconditional result or paper proposal | Trusted-import-conditional conclusion and open comparison |
|---|---|---|---|---|
| Q1-R2 | gpt-6.3-astra | max | Proposed rational floor 36 and elliptic floor 21. Cyclic divisor degree 2892 and eight smooth full-level support points at the test prime | The full septic and printed height budgets remain open |
| Q2-R2 | gpt-6.3-astra | max | Checked the repaired order-nine argument. At ten only the unequal four-term square with small tail gap remains in this reduction | The quintic zero test needs only fixed cuts. The last sign test still has varying precision |
| Q3-R2 | gpt-6.3-astra | max | Local thickness optimization, finite correction fan, determinant upper comparison, genus-two obstruction | Proposed all-genus Row 05 via EV. Free intercept for Row 24, with the Ackermann comparison open |
| Q4-R2 | gpt-6.3-astra | max | Padé family in every degree at every supplied index. Sharp weight depending on image dimension | EV leaves scalar heights. Explicit abc leaves finite cubic windows at every fixed index |
| Q5-R2 | gpt-6.3-astra | max | Hodge and general Griffiths slopes, integral splitting and one extension-field decision | Szpiro and Count for split blocks of unbounded total size. Conditional Row 17 finite search. Uniform Row 29 remains open |
| Q6-R2 | gpt-6.3-astra | max | Proposed power saving for the bounded census, three-leg digit identity and CM criterion | Both smaller OA-08 cuts have forced roots. The last band and the full field comparison remain |

**Foundational leverage.** The same conormal inequalities on resolved subvarieties charge field discriminants in Rows 05 and 18. In Row 05 the proposed extra input is a local length $q^2/M$ at a stack node. It produces the reciprocal weight after minimizing a quadratic. In Row 18 the input is the weight of a jet determinant, leaving the heights of actual scalar images. In Row 29 even a fixed-format conductor estimate with this field dependence still needs one recursive bound across formats.

**Reading order.** For the Row 05 proposal start with §4.1 for the five objections and §4.2 for the genus-two equality example. Then check the common model after (8) in §2.1 and the use of normalized stack traits at (12) in §2.2. For Row 29 compare §1.5a with the quantifiers in §2.7 and the counterexample in §4.3. For the septic calculation the short argument in §1.1c′ can replace the deformation argument in §§1.1a–b after the equality case. Use §1.1e for the cyclic divisor and §2.9 for the noncollinear case.

**Inputs and logical arrows.** Work backwards from [the unmodified archive](../../statements_only/statements_only/) and *its tar* *(private archive)*. Apply *Rule 9* *(private archive)* to the *manifest* *(pinned Tier-1 external import)*. The pins are `openai/math@0a7d702b`, `formal-papers@6fbdced1` and `symmetric-q-stability-lean@d891d0d7`. Only the first supplies mathematical premises here. No upstream internal proof was audited. Each use of the following abbreviations carries **[trusted_external_import | openai/math@0a7d702b]**.

| Premise | Interface used |
|---|---|
| EV | *EffectiveVojta.Solvers.coverage, solve_correct, prescribed_correct* *(pinned Tier-1 external import)*. Termination requires a valid presentation. Prescribed intercepts are available in positive dimension and leave a proper cut |
| TV.thi, TV.open | *truncated_height_inequality* *(pinned Tier-1 external import)* and *height_bound_on_open* *(pinned Tier-1 external import)*. The latter tests every resolution in the slope definition, requires an ample line and uses strict slope slack |
| UV.rel | *Unbounded.relative_truncated_height_inequality* *(pinned Tier-1 external import)*, with quantifier order in §2.7 |
| Rational abc, sharp higher abc | *EffectiveABC threshold* *(pinned Tier-1 external import)* and *Unbounded.sharp_higher_abc* *(pinned Tier-1 external import)*. The triple case has exceptional polynomial one |

## 1. LOAD-BEARING PROVED

### 1.0 Resumable finite certificate

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** The [pure-Python verifier](../checks/astra63_w20_6subagent_quant_smasher_r2_bmy_shafarevich_check.py) ran remotely. It compared the 41 members byte for byte to the 346624-byte archive, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Eight declaration or documentation files matched the frozen manifest, SHA-256 `723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92`. This authenticates the declared inputs. It provides no audit of import proofs.

| Stage | Checks | Changed implementations rejected | Finite coverage |
|---|---:|---:|---|
| Q1 | 1103 | 22/22 | Degree-35 chart and two resultants with monic gcd one, endpoint budgets, all 32 anchor choices, bracket division, sign changes, exact 343- and 105-dimensional rank tests |
| Q2 | 1611 | 18/18 | Gaussian-integer evaluations, characteristic equations, reverse order, corank-one eliminant, equal-amplitude factorization and a contained quadric |
| Q3 | 46918 | 28/28 | Tame index, reciprocal function, ray refinement, node length, 1,600 normalized cost minima, rank-two and higher estimates, genus-two family |
| Q4 | 5398 | 22/22 | 399 Padé identities and adjacent determinants, literal exponents, normal height 6400, cubic Jacobian identity, monomial jet weights |
| Q5 | 2560 | 26/26 | 75 conjugated block systems, splitting-field charges, 623 weight-one and 240 higher-weight slope profiles, symmetric-power equality and the fourth-canonical Chow class |
| Q6 | 33029 | 15/15 | 3,150 signed-digit cases, 8,772 primitive sums, carry laws, last-bin endpoints, 120 pair and two triple profiles, OA-08 valuations |
| **Total** | **90619** | **131/131** | No survivors |

The first pass stopped after stage three with 49632 checks and 68 rejected mutations. The second validated and reused those exact three stage digests and computed stages four through six. Each mutation changes an operation or parameter on the same fixtures, and must produce a concrete expected and observed difference. The count of checks includes positive assertions on data and correct implementations. The mutation count is separate. The stage files record the first differing input and both values, together with a content digest bound to the script and pinned inputs. The final aggregate receipt is `3449eba4a744da6108ef5185edc3fc84209f9dea370938a21c3b637958e75d82`. Reproduce from the repository root with a persistent writable directory in place of CHECKPOINTS.

```sh
python3 -B attacks/checks/astra63_w20_6subagent_quant_smasher_r2_bmy_shafarevich_check.py --root . --work CHECKPOINTS --through 3 --export-level7 CHECKPOINTS/programs
python3 -B attacks/checks/astra63_w20_6subagent_quant_smasher_r2_bmy_shafarevich_check.py --root . --work CHECKPOINTS
```

The first elliptic implementation and checkpoint format adapt the [Round 1 certificate](../checks/astra63_w20_6subagent_quant_threshold_smasher_check.py#L439-L589). The translated ranks, the other new identities and the mutations certify only the listed finite cases. The script does not verify a global Higgs inequality, terminate the actual moduli search, solve a tower-sized enumeration or check a Lean theorem.

**Additional Q1 reproductions [theorem | unchecked | finite_test].** The verifier bundles five standard-library modules as literal source. The optional export checks their SHA-256 digests and writes them without overwriting conflicting files. The exported bytes matched the programs used for the separate remote calculations. These are outside the six-stage and mutation totals. Run from the same root after the export above.

```sh
python3 -B CHECKPOINTS/programs/q1orders.py
python3 -B CHECKPOINTS/programs/q1extra.py --work CHECKPOINTS/cyclic --workers 1
python3 -B CHECKPOINTS/programs/q1cusp.py 0
python3 -B CHECKPOINTS/programs/q1cusp.py 1
python3 -B CHECKPOINTS/programs/q1level.py --work CHECKPOINTS/level --workers 3
python3 -B CHECKPOINTS/programs/q1support.py --work CHECKPOINTS/level --workers 3
```

Use the same cyclic worker count to resume. The two parity blocks run separately. The last pair shares a directory. The 151,900 invariant evaluations are bound by seven normalized table digests. The final replay used the saved evaluation rows, with 63 regenerated entries checked separately by the seat. The supplementary degree-35 test counts 311 cases. The packed elimination uses slots of $3b$ bits for a Mersenne prime with $b$ bits. Ordinary starting entries use at most $15p^2$, signed block entries at most $35p^2$ after bias, and each pivot adds at most $3p^2$ per slot. Even $35+3\cdot343<131071$.

### 1.1 Q1 · What all four translated matrices detect

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** Use the [degree-14 odd bracket construction](astra63_w20_6subagent_quant_threshold_smasher.md#L228-L255) for [Row 21](../../statements_only/statements_only/FourTermEquation.lean#L22-L35). With $P=(2,58), Q=(4,62)$ on $y^2=x^3+x+189$ over $\mathbf F_{211}$ put $T=iP+jQ$. In each ordered four-set translate by the negative of each anchor in turn. For each non-anchor use the six odd coordinates of a degree-seven pencil. The determinant of three pairs of columns divided by their three binary brackets has a $7^3$ by $7^3$ coefficient matrix. At a genuine dependence of the three odd columns the Segre–Veronese vector annihilates this matrix, also for binary parameters at infinity.

| Ordered four-set | Fourth label | First rank | Second | Third | Fourth |
|---|---|---:|---:|---:|---:|
| $O,P,Q,T$ | $(0,2)$ | 343 | 343 | 252 | 343 |
| $O,P,Q,T$ | $(0,3),(1,1),(1,2),(2,2),(3,6)$ separately | 343 | 343 | 343 | 343 |
| $O,P,2P,T$ | $(3,0)$ | 343 | 252 | 252 | 343 |
| $O,P,2P,T$ | $(4,0)$ | 343 | 252 | 252 | 252 |

There are 27 triples after permuting and independently changing signs. Negating the torsion point reflects the corresponding two-section pencil and scales its odd projection. The certificate checks proportionality in the sample. A pair of opposite shifts repeats a pencil up to reflection, making the dependence test vacuous. In particular the last orbit has only one informative anchor here. A full matrix at one modulus excludes that fibre. It does not rule out common zeros away from the sample or at a chart failure.

#### 1.1a Q1 · A necessary singular quintic in the first nonzero determinant case

**PROVED-FULL [implication | unchecked | class].** Here is an additional characteristic-seven obstruction, restricted to the nonzero determinant case described below. Use the [single marked row calculation](astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md#L150-L198) with degree increased from four to five. For the rational quotient degree $35$ the equation is $A^7+B^7+C^7=t^aD^7$, $1\le a\le6$, with degrees at most $5,5,5,4$. A centred nonconstant reduction is still impossible. The five critical values would require at least $3d+2$ points against $2+(2d-2)/3$ by the cited differential and Riemann–Hurwitz argument, now for $1\le d\le5$.

On a first off-centre change of projective direction, suppose the reduced fourth form is nonzero, vanishes at infinity in the reduced map, and the three-column characteristic-seven determinant of the cited proof is **nonzero**. Then the resulting plane image of the three unmarked forms must be a rational quintic with exactly one singular point. Its two smooth branches meet to order **six**. One preimage is infinity in the disc parameter, the other a finite root of the fourth reduced form.

**Equality in the degree count.** Write $X,Y,Z,W$ for the reduced forms after common-factor removal. For the columns $(U^7,U^6U',(U^6U')')$ the determinant degree is $21d-6$. Zeros of the four forms cost $20d$ with at most one unit saved by the twisted fourth column at infinity. Thus $d=5$, the twist $\gamma$ in the reduced differential is nonzero, and there is no common factor. Each zero is simple. Sharing would cost extra because only one column can use the last row of the determinant at its lowest order. At infinity the fourth column has losses two and three in the two derivative rows, so sharing there also costs at least one extra unit. Thus $X,Y,Z$ have degree five, $W$ degree four, and all twenty homogeneous zeros are distinct. The original disc has relative radius $|7|$. Recenter at a lift of a simple root of $X$ and use $t=t_*(1+7T)$, absorbing $t_*^{a/7}$ into the fourth polynomial. Scale all four by a common unit so the leading coefficient of the first polynomial is a fixed unramified lift. In this coordinate
\[
 X+Y+Z=W,\qquad
 X^6X'+Y^6Y'+Z^6Z'-W^6W'=aW^7. \tag{F}
\]
The three plane coordinates are independent. Otherwise their ratios to $W$ are affine functions of one rational function $v$ of degree five with simple poles at all zeros of $W$. Equation (F) becomes $P(v)\,dv=a\,dT$ for a polynomial $P$. A nonzero such differential has a pole at each finite simple pole of $v$, a contradiction.

**The infinitesimal kernel.** In characteristic seven let $U_i=X,Y,Z,W$, $\sigma=(1,1,1,-1)$ and $\ell_i=U_i'/U_i$ with $a$ added for $i=4$. For variations $B_i$ of degrees at most $5,5,5,4$ assume $\sum\sigma_i U_i^6B_i$ is a seventh power. Put $v_i=B_i/U_i$. Differentiating shows that the row $(v_i')$ annihilates $(\sigma_i U_i^7)$, as do $1,\ell,\ell'$ by (F). The nonzero determinant gives
\[
                     v_i'=A_0+B_0\ell_i+C_0\ell_i'.
\]
All three coefficients are polynomials in $T$. Indeed the three-row minors, by the signed column relation, are a common rational factor times the omitted $U_i^7$. For the first three columns the determinant is a nonzero constant times $W^5/(XYZ)^2$ by equality in the degree count. At any finite simple zero choose three columns including the vanishing one and omitting a nonvanishing one. Their minor has order $-2$. Replacing a row by $v'$ has pole order at most two. Away from the zeros the minors are units.

Here are the infinity bounds explicitly. Write $z=1/T$. The first three $\ell_i$ are $5/T+O(T^{-2})$, the fourth is $a+4/T+O(T^{-2})$. Among the first three there is a pair whose difference has order two, since $W$ has a simple homogeneous zero at infinity. Subtract the first of this pair from the second and from column four. In the two resulting equations the coefficient rows for $B_0,C_0$ have orders $(2,3)$ and $(0,\ge2)$, and each right side has order at least two. The determinant has order three. Hence $C_0=O(T)$ and $B_0=O(1)$, so $A_0=O(T^{-1})$ and $A_0=0$. Write $C_0=cT+d$. The zero residue of each $v_i'$ at the simple zeros gives $B_0=c$. Consequently $v_i-(cT+d)\ell_i$ is a seventh power with at most simple poles, hence constant. The fourth column at infinity forces $ca=0$. The kernel consists precisely of column scalings and a common translation.

**Why a plane septic must recover the parameter.** Use valuation $v(7)=1$. Compare the four characteristic-zero polynomials with arbitrary unramified coefficient lifts of $U_i$ preserving the chosen first leading coefficient and first root at zero. If the minimum valuation $m$ of all differences is $\le1/7$, divide the differences by an element of valuation $m$ and reduce to $B_i$. The coefficients of degrees not divisible by seven in the equation for the unramified lifts are divisible by $7^2$. Indeed division of just those coefficients by seven and reduction depends only on $U_i$, and gives zero from the actual equation. At order $1+m$ the linear contribution is $\sum\sigma_i U_i^6B_i$ up to a common scalar. The pure seventh powers of differences at the nonmultiple degrees have valuation at least $1+7m$ by the multinomial coefficients, also for the twist. Thus the kernel calculation applies. The fixed root and fixed leading coefficient of the first form remove the translation and its scaling. If $m<1/7$, comparing pure powers at order $7m<1$ additionally gives $\sum\sigma_i B_i=0$. Independence of $X,Y,Z$ forces all remaining scalings to vanish, impossible. At $m=1/7$ the variations are still just scalings.

Let $H$ be the signed sum of the four lifted forms in the actual solution. We have proved $v(H)\ge1/7$ and the reduction of $H/7^{1/7}$ is a linear combination of $X,Y,Z$. Expand the integral polynomial
\[
 \frac{A^7+B^7+C^7-D^7-(A+B+C-D)^7}{7}.
\]
Its reduction depends only on $X,Y,Z,W$. The original equation, divided in this manner, therefore gives a homogeneous plane septic $\Psi$ satisfying
\[
                   \Psi(X,Y,Z)=aT W^7. \tag{P}
\]
It is the divided polynomial with $W=X+Y+Z$ substituted, plus a seventh power of a linear form. In particular the map is birational and has a regular inverse $T=\Psi/(aW^7)$ off the line $W=0$. The plane image is a quintic, smooth there.

**Singularities on the line.** All branches above it are smooth and transverse since the zeros are simple. In the chart $Z=1$ write $w=X+Y+1$ and $x=X$. On $w=0$ the derivative of $\Psi$ with respect to $x$ is $x^6-(-1-x)^6$. If zero, (P) with its vanishing through order at least six also forces the transverse derivative to vanish. But the latter is $(-1-x)^6\ne0$. Thus $(w,\Psi)$ are local parameters at every image point on the line. By (P) a finite preimage gives $\Psi=aT_i w^7+O(w^8)$, and the infinity branch has exact order six. Two different finite branches at one point would have intersection multiplicity seven. A finite and infinite branch at one point have intersection multiplicity six. The arithmetic genus of an irreducible plane quintic is six and its normalization has genus zero. The sum of all local delta invariants therefore forces exactly the asserted pair and excludes any other singularity.

The next two sections separately address this singularity and the zero-determinant case.

#### 1.1b Q1 · Excluding that singularity by two exact resultants

**PROVED-FULL [implication | unchecked | class] with EXACT-COMPUTED [theorem | independent_audit | finite_test] polynomial calculation.** Keep (F) and (P), but apply an affine reparametrization so that the two branches are over $t=0,\infty$. The constant on the right of (F) becomes some $\gamma\ne0$, with parameter $t$ in place of $T$. Work in the affine plane $W=1$ with coordinates $x=X/W,\ y=Y/W,\ u=Z/W$. Write the common direction at the double point as $(c,-1-c,1)$, and put
\[
 \alpha=c^7,\quad P=c-\alpha,\quad h=\frac{c(1+\alpha)}{P},\qquad
 s=x-cu-h.
\]
Here $c\ne0,-1$, and $P\ne0$ since the derivative of the binary restriction in §1.1a is nonzero. The choice of $h$ is its tangent intercept. Indeed in the chart $Z=1$ differentiating $\Psi=0$ to first order in $W/Z$ gives
$h=-(-1-c)^6/(c^6-(-1-c)^6)$. Thus $s$ vanishes at both branches.

**Local jet.** The tangent has contact exactly two with each branch. To see both this fact and the subsequent coefficients, write $x=cu+h+s$, $y=(-1-c)u+1-h-s$. In the characteristic-seven differential
\[
                        x^6\,dx+y^6\,dy+u^6\,du=\gamma\,dt,
\]
replace $x^7,y^7$ in the logarithmic expression by $\alpha u^7,(-1-\alpha)u^7$. The error has at most a simple pole at each branch, as the discarded coefficients are regular. The retained expression is exactly
\[
 \frac{u^6}{xy}\left[u(Pu+\alpha+h+s)\,ds+
             \{(h+s)(1-h-s)-Psu\}\,du\right].
\]
If $s$ vanished to order greater than one, in local parameter $1/u$ the term $h(1-h)\,du$ would give the bracket a pole of order two. Both $h,1-h$ are nonzero, and the prefactor has order $-4$. The right side has pole order at most two, a contradiction. Thus $s$ is itself a local parameter.

Write
\[
 u=A/s+B+C s+D s^2+E s^3+\cdots .
\]
The coefficients of $s^{-2},s^{-1},s^0,s^1$ in
\[
 P u(u-su')+(\alpha+h+s)u+(h+s)(1-h-s)u' \tag{J}
\]
must vanish on both branches, with $u'=du/ds$. The coefficient of $s^2$ also vanishes at $t=0$, since $dt$ is regular there. This determines $A=h(1-h)/(2P)\ne0$ and successively $B,C,D,E$ as rational functions of $c$. For an unknown $u_n s^n$ at $n=0,1,2,3$, the coefficient in the next equation is $(3+n)PA\ne0$. Only the finite branch is used for $E$.

**Global parametrization.** The tangent line accounts for four intersections, leaving one other point. It cannot lie on $W=0$. Scale $t$ to put it at 1. The function $s$ has simple zeros at $0,1,\infty$ and simple poles at the other three intersections with $W=0$. Thus $s=t(t-1)/Q(t)$ for a cubic with nonzero leading and constant coefficients. The function
\[
                  (u-A/s-B-Cs)/s
\]
has at most a double pole at 1, no other poles, and vanishes at $0,\infty$. It must equal $\lambda t/(t-1)^2$, where $\lambda\ne0$ because $A\ne0$. Put $l=t/(t-1)^2$. At 1 regularity of $u$ gives $\lambda=-A Q(1)^2$. At $0,\infty$ the coefficient $D$ gives the common value of $\lambda l/s$, so $D\ne0$ and the two leading pole parts of $1/s$ agree with those of $r/l$ for $r=D/\lambda$. Subtracting leaves only a simple pole at 1. Its value at zero is $m=E/D$, since $l=r s+r m s^2+O(s^3)$ there. Consequently with $v=Q(1)\ne0$,
\[
 r=-D/(Av^2),\qquad
 1/s=r/l+m+v t/(t-1),\qquad
 Q=r(t-1)^3+m t(t-1)+vt^2.
\]
A polynomial presentation is now forced, up to one common nonzero scalar,
\[
 \begin{aligned}
 W&=tQ,\qquad S=t^2(t-1),\\
 Z&=A(Q^2-v^2t^3)/(t-1)+BtQ+CS,\\
 X&=cZ+hW+S,\qquad Y=W-X-Z .
 \end{aligned} \tag{Q}
\]
The division is exact. No unknown modulus or independent coefficients remain besides $c,v$.

**Polynomial certificate.** Let $F_i$ be the coefficient of $t^i$ in $X^6 X'+Y^6Y'+Z^6Z'-W^6W'$ for these polynomial forms, now differentiating with respect to $t$. All $F_i$ with $7\nmid i$ must vanish by (F). The verifier uses ascending tuples for polynomials in $c$ over $\mathbf F_7$, computes (J), clears one common denominator of (Q) and uses ordinary polynomial products. Strip the lowest Laurent power of $v$ from each equation and remove from its content only factors supported on $P\,\mathrm{num}(A)\,\mathrm{num}(D)$. This set contains every cleared denominator, checked by repeated gcd. All three factors are known nonzero at an admissible point.

| Pair in $v$ | Degrees in $v$ | Degree in $c$ of the Sylvester determinant | After stripping excluded factors |
|---|---|---:|---:|
| $F_8,F_{26}$ | 2, 3 | 258 | 186 |
| $F_8,F_{25}$ | 2, 3 | 288 | 186 |

The two degree-186 outputs have **monic gcd one**. Both $5$ by $5$ determinants were computed by fraction-free elimination and independently by all signed permutations. The routines are named `quintparam`, `qforms`, `qeqs` and `quintic_obstruction`. A finite common root in $v$ would force both determinants to vanish even at a drop of leading degree. This rules out the singular quintic of §1.1a. The finite certificate verifies the polynomial obstruction. Its connection to a lift depends on the preceding proof, especially the infinitesimal kernel and two branch expansions.

#### 1.1c Q1 · The zero determinant and the last cluster

**PROVED-FULL [theorem | unchecked | class].** The preceding two sections dispose of a nonzero determinant. Here is the remaining argument, with the root counts restored before common-factor cancellation. It gives a proposed exclusion of the rational single-mark degree $35$ case.

The homogeneous Wronskian of three signed terms of degree 35 has degree 99. The nineteen ordinary seventh powers cost 95 and the two marks cost $(a-2)_++(5-a)_+$, leaving at most one. For each column of order $b$ the cost is at least $(b-2)_+$. Repeated ordinary roots cost at least two extra. Two ordinary roots in different columns at one nonmarked point also cost at least two extra, since their identical lowest orders let one subtract a scalar to raise one order before using the last two rows. In particular $C,D$ have no common off-end root. In the affine Wronskian factor out $(ABCD)^5$ and the obligatory mark factors, leaving a section of degree at most one. This divisibility still holds when a seventh block meets a mark, since $(7b+a-2)_+\ge5b+(a-2)_+$. On any proper noncentred disc write $S_0$ for the residual polynomial after norm scaling and reduction, of degree $s_0\le1$.

Use the first-disc construction of [the earlier proof](astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md#L158-L189) for a generic linear combination of $A,B,C$ nonzero on the persistent centred direction. It has exactly five roots with both end coefficients nonzero, by the basepoint-free endpoint condition and the degree-35 presentation. Distinct first-change discs are disjoint. Their top coefficient directions all equal that same centred direction. A strictly smaller fourth term was excluded by the five-fibre count in §1.1a, which also works on a noncentred disc. The fourth term has norm one, and differentiating the equation divided by seven forces the relative radius $|\beta|\le|7|$. If one unmarked reduction vanishes identically, the other two divided by the marked reduction satisfy $[v^6-(1-v)^6]dv=\gamma\,dT$. The five finite roots force a zero away from infinity, which is impossible for $\gamma\ne0$. For $\gamma=0$ separability in degrees at most five forces constancy.

If the determinant is zero, dividing the columns by seventh powers gives proportional log differences over seventh powers. An unmarked nonzero log difference exists, since otherwise the reduced triple is constant. Orders of nonzero logarithmic derivatives of ratios of degree at most five range from $-1$ to $4$ at finite points and $1$ to $6$ at infinity. Hence a nonzero twist constant is impossible by the order at infinity. Every nonzero difference is now a constant multiple of any other, since order differences are divisible by seven and have smaller absolute value. At a zero of one form some difference has nonzero residue, so two nonvanishing forms with zero difference of residues are proportional. A single vanishing form would force constancy. Two must vanish and both pairs must cancel identically by the reduced linear relation. This gives, before cancelling common factors, reductions $P,-P,Q,Q$ up to signs, with the last pair $C,D$ fixed across discs by the unique vanishing coordinate of the direction at infinity. In particular $|\beta|<|7|$.

Let $n=\deg P,\ \deg Q=n-l,\ l\ge1$. Subtract a best constant multiple of $A$ from $B$ and normalize the difference to reduction $E_0$. Set $u=E_0/P$, $v=(Q/P)'/(Q/P)$. As in the [logarithmic determinant calculation](astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md#L191-L201),
\[
      u'v'-u''v=c_0 S_0 Q^3/P^4,\quad c_0\ne0. \tag{L}
\]
The nonvanishing follows at infinity because $l$ and the absolute first varying exponent of $u$ are in $1,\ldots,5$. The signed first varying exponent there is $n+3l-3-s_0$ by (L), at most $n$. Thus $l=1$ and, up to an additive constant, $u=J/P$ with $\deg J=s_0$.

At a finite root of unequal multiplicities $a',b'$ for $P,Q$, the logarithmic derivative $v$ has a simple pole. If $u$ has a pole, comparison in (L) gives $3(a'-b'-1)=\operatorname{ord}S_0-\operatorname{ord}J$, so $a'=b'+1$. If $P$ is a unit there, the first variation of $u$ would have order $\ge3b'+3>5$. If a simple $P$ root is cancelled by $J$, the required order is $3b'-1+\operatorname{ord}S_0$, impossible for $b'=0$ or $b'\ge2$ since the reduced map has degree at most four. Therefore $P/Q$ is linear. Translate to $P=TQ$ up to scale. At a root away from zero of $Q$ with multiplicity $k$, $v$ is an ordinary unit. A pole of $u$ of order $k$ or $k-1>0$ would give a pole of order $k+2$ or $k+1$ on the left, too high. The only possible such root is simple and is shared by $J,S_0$. In particular $S_0$ constant forces $P=T^n,Q=T^{n-1}$ after scaling.

Consider the same global polynomial at all discs,
\[
 K=t(C'D-CD')-(a/7)CD,\qquad \deg K\le9,\quad K\ne0 .
\]
For its normalized local reduction $L_0$ put $V=L_0/Q^2$ up to a scalar. This is the normalized reduction of the log difference of $C$ and the twisted $D$, since $t$ is a unit up to scaling. Pairing with the log difference reducing to $1/T$ gives
\[
                  (TV)'=c_1 S_0 T^5/Q,\qquad c_1\ \text{possibly zero}.
\]
If $c_1\ne0$, comparison at infinity forces $\deg L_0\ge n+4+s_0$. If $c_1=0$, $TV$ is a seventh power. At nonzero roots of $Q$ it has no pole since those roots are simple. At zero a simple pole of $V$ is excluded by the equal counts of $C,D$ on the inner annulus, as in [the residue computation](astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md#L206-L219). The only other possibility is an order-eight pole when $n=5,Q=T^4$.

Here is the additional check for $n=5,Q=T^4$. In disc coordinates let $b=a\beta/7$, $0<|b|<1$. Normalize the coefficient of $T^4$ by writing
\[
                     C=\xi(1+bT)D+E_1
\]
with $[T^4]E_1=0$ and $|\xi|=1$. Put $e_1=\max(\|E_1\|,|b|^2)$. In the logarithmic derivative $C'/C-D'/D-b/(1+\beta T)$ the contribution of $1+bT$ minus the twist starts at $b(\beta-b)T$, of norm $|b|^2$. The remaining part is the derivative of the variation to first order. After division by a scalar of norm $e_1$ the reduction has the form
\[
                   \theta T+(E_2/T^4)',\qquad \deg E_2\le5,\quad [T^4]E_2=0.
\]
It cannot vanish. The derivative has constant or negative powers only, and is nonzero if $\|E_1\|=e_1$. When $e_1=|b|^2$ the linear term is nonzero. This rules out the order-eight pole. Consequently in the homogeneous case $TV$ is polynomial and divisible by $T$, so $\deg V\ge6$. This costs at least $2n+4$ roots of $K$.

The first discs account for five roots of the chosen combination, counted with multiplicity $n$ on each. Thus two or more discs exceed the budget nine. One disc forces $n=5,s_0=0,c_1\ne0$, so $P=T^5,Q=T^4$. Now $(TV)'$ is a nonzero multiple of $T$. The same residue and pole tests and $\deg L_0\le9$ force $V$ to be a nonzero multiple of $T$. The preceding expansion then gives $\|E_1\|<|b|^2$ and the logarithmic derivative has norm $|b|^2$.

**Final split.** The normalized difference $B-\xi' A$ has constant nonzero reduction after scaling, by $s_0=0$ in (L). Its norm is exactly $|b|^2$. Indeed compute the divided Wronskian using $A,B,C$ and then $C,D,A$. All four terms have unit Gauss norm. After the common two factors of seven, the first determinant has norm $\|B-\xi'A\|$ by (L), and the second has norm $|b|^2$ by $V$ proportional to $T$ paired with $1/T$. In both, the cubic log term has smaller norm. Hence on **every** smaller closed disc in this disc the difference $B-\xi'A$ has norm $|b|^2$, while $C-\xi(1+bT)D$ has smaller norm.

Shrink around a root of $D$ until $C/D$ has nonconstant reduction as a projective ratio. This must occur since $D$ has four roots here and none shared with $C$. Write $N$ for the common norm of $C,D$ on the new disc. Then $N<|b|^2$, since otherwise their reductions would still be proportional. At least one of $A,B$ has norm $\ge |b|^2$. The equation makes both have the same norm $M>N$. Divide by $B^7$. In a unit coordinate on the new disc the derivative divided by seven bounds $\|(A/B)'\|\le (N/M)^7$, since the twist derivative divided by seven has norm below one. Best constant subtraction attains the same variation norm, by degree at most five and separability. Its seventh power therefore varies by strictly less than $(N/M)^7$.

Normalize $C/B,D/B$ by a common scalar of norm $N/M$ to reduced rational functions $r,s$, absorbing a unit into $D$ as usual. The reduced seventh-power relation gives $r-s$ constant and nonzero because $C/D$ changes. After differentiating, dividing by seven and by the seventh power of this common scalar, the left is $(r^6-s^6)\,dr$. The other side is a scalar multiple of the differential of the normalized best variation of $A/B$, or zero. The twist disappears at this radius. A pole of $r$ of order $j$ gives a pole of order $6j+1\ge7$ on the left, whereas a differential of a rational function of degree at most five has poles of order at most six. This contradiction disposes of the last disc.

Combining with the [other degree-35 signatures](astra63_w20_polyval_conjugate_shift_fourterm_deg28_fueter.md#L316-L325) and the [Round 1 lower-degree exclusions](astra63_w20_6subagent_quant_threshold_smasher.md#L100-L228) gives the proposed floor **36** for the rational two-active quotient. This conclusion inherits the earlier paper arguments. The printed Row 21 arithmetic bound remains a separate problem.

#### 1.1c′ Q1 · Shorter independent paths for the two degree-35 endpoints

**PROVED-FULL [implication | unchecked | class].** Both variants below use the same Wronskian budgets. The first avoids the lift and the deformation kernel altogether. The second uses the minimum disc containing eighteen roots and avoids the comparison of the two characteristic-zero variation norms. The numerical order tests in `q1orders.py` concern these variants.

**Nonzero jet determinant.** In the equality case of §1.1a put
\[
 U=(Y/X)'/(Y/X),\qquad V=(Z/X)'/(Z/X),\qquad
 N=XYZ\,U,\qquad M=XYZ\,V .
\]
The determinant of the three normalized jet columns is $UV'-U'V$. The terms from differentiating seventh powers vanish. By the exact affine zero budget,
\[
 NM'-N'M=(XYZ)^2(UV'-U'V)=cW^5,\qquad c\ne0.
\]
Both $N=Z(XY'-X'Y)$ and $M=Y(XZ'-X'Z)$ are sections of $\mathcal O(13)$ since the log derivatives are differentials. At a common zero the homogeneous Wronskian must vanish, so $W=0$ including the possibility of infinity. But there $X,Y,Z$ are units in the local frame. If their two log differences vanish then their first jets are proportional to their values, contradicting the simple zero of $W=X+Y+Z$. Thus $N/M$ is a degree-13 function. Its derivative divisor has order five at each of the four finite roots of $W$ and four at infinity, since the displayed polynomial has degree 20 and the Wronskian has homogeneous degree 24. Use reciprocal target coordinates at poles. The indices are respectively six and five, below the characteristic.

Choose two index-six points with different images, possible since $24>13$. Put these values at zero and infinity, then multiply by the seventh power of a fractional linear function having a pole at the first point and a zero at the second. Orders $6,-6$ become $-1,1$. The degree drops from 13 to 8. The other specified indices are unchanged because the factor is a nonzero constant modulo the seventh power of a local uniformizer there. The two remaining index-six points have different images since $12>8$. Repeat, obtaining a degree-three function with an index-five point. This contradiction excludes the nonzero determinant directly.

**Last cluster, zero jet determinant.** Here are details of a second way to handle the pole of order eight in §1.1c and the final split. Whenever $C,D$ are separately normalized with the same quartic reduction $Q$ on the disc, divide
\[
 g=C/D=A_0+B_0 T+E_0/D,\qquad\deg E_0<4 .
\]
Here $A_0$ is a unit and $B_0,E_0$ are small. Put $h=a\beta/7$. Multiplying the matched logarithmic difference by $(1+\beta T)g$ gives
\[
 (B_0-h A_0)+(\beta-h)B_0 T+(1+\beta T)(E_0/D)'-h E_0/D .
\]
On normalizing the proper fraction separately its derivative is nonzero and has a pole if $E_0\ne0$. Its degree is below seven, and there is no cancellation against polynomial parts. The normalized reduction of the log difference has the form
\[
 z=c_0+c_1T+(E_2/Q)',\qquad\deg E_2<4 . \tag{L'}
\]
It has pole order at most one plus the multiplicity in $Q$, excluding eight. Thus the first-disc argument already given forces a single size-five disc with $P=T^5,\ Q=T^4$ and constant residual.

Pass to the smallest closed disc containing the five roots each of $A,B$ and four each of $C,D$ inside this disc. At least two residue classes are occupied there. Under this change of radius by a factor $\rho<1$, the norms of $A,B$ scale by $\rho^5$ and those of $C,D$ by $\rho^4$, by the root factorization. Any other root of $C$ is outside. The latter two have proportional quartic reductions, denoted $Q$ after rescaling. Let $X,Y$ be the quintic reductions of $A,B$ in their own scale. The normalized residual stays constant. If $X,Y$ are proportional, (L) and its finite-root argument still apply to this triple with independently normalized columns. The degree difference ensures the leading determinant is nonzero. All the roots would have the same residue.

Otherwise put $u=(Y/X)'/(Y/X)$ and $v=(Q/X)'/(Q/X)$. At infinity $u$ has order $j+1$, $1\le j\le5$, and $v$ starts at $-1/T$. Comparing with the Wronskian gives
\[
 u v'-u'v=cQ^3/(XY)^2,\qquad c\ne0.
\]
The right side has order eight at infinity, so $j=5$ and $Y$ is a scalar multiple of $X$ plus a nonzero constant. At a root of $Q$ disjoint from $X,Y$, $v$ has a simple pole, while $u$ is proportional to $X'/(XY)$ of order at most four. The left side has order at most two, without resonance, against at least three on the right.

At a common root of $Q,X$ of orders $b,a'$ use the triple $C,D,A$ with the twist. Its two scaled log differences are $z$ in (L′) and $w=(X/Q)'/(X/Q)$. At infinity $w$ starts at $1/T$ while $z$ has leading power $T^k$ with $k\in\{1,0,-2,-3,-4,-5\}$. The derivative determinant is nonzero since $k+1$ does not vanish in characteristic seven. Its order is at least $-b-3$ at the common root by (L′). But the Wronskian yields a nonzero multiple of $Y^5/(Q^4X^2)$ of order $-4b-2a'<-b-3$. Interchange $X,Y$ for the other case. No root of $Q$ remains possible.

#### 1.1d Q1 · Restoring an antipodal anchor by all six brackets

**PROVED-FULL [implication | unchecked | class].** For three shifts $R,-R,T$ where $R,T$ are nonzero and $T\ne\pm R$, choose compatible coordinates so the first two odd pencils are the same $a$. Denote the last by $b$. Each odd vector is nonzero at every pencil parameter. Otherwise its divisor would be invariant by sign, forcing the underlying root divisor of degree two to have the same class as its negative and hence $4R=0$ or $4T=0$.

Use four arguments of $a$ and two of $b$, and form
\[
 \frac{\det[a(u_1),a(u_2),a(v_1),a(v_2),b(w),b(z)]}
 {\prod_{i<j}[\xi_i,\xi_j]\ [w,z]},\qquad \xi=(u_1,u_2,v_1,v_2).
\]
Every indicated factor divides by alternation. The quotient has degrees $4,4,4,4,6,6$, symmetric in the four equal-pencil arguments. Group rows by the unordered pair $u_1,u_2$ and $w$, and columns by $v_1,v_2,z$. Each side has dimension $15\cdot7=105$. At a genuine dependence with $u_1\ne u_2$ the row evaluation is zero, as in §1.1. If $u_1=u_2$, the third vector must be proportional to $a(u_1)$ by the actual relation with nonzero coefficients. The divided column pair specializes to $a,a'$ and the determinant still vanishes. This proof uses the full relation in the repeated-parameter case. It applies in binary coordinates at infinity as well. Hence the smaller determinant gives a necessary equation even when the original determinant vanishes identically.

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** Use the same smooth level sample as in §1.1, five distinct values for the equal-pencil arguments and all fifteen unordered pairs with repetition. This evaluation is an isomorphism on symmetric bidegree $(4,4)$ forms. Repeated entries use Hasse derivatives in increasing order, and unequal entries give the product of the corresponding differences in the denominator. The last pair retains ordinary coefficient coordinates after division by its bracket.

| $R,T$ | Rank |
|---|---:|
| $Q,P-Q$ | 105 |
| $P,2P$ and $P,3P$ | 105 each |
| $2P,P$ and $2P,3P$ | 105 each |
| $3P,2P$ | 105 |
| $P,P$ outside the hypotheses | 50 |

In particular all six degenerate anchor positions in the table of §1.1 acquire a generically nonzero necessary equation. This tests a single good fibre and supplies no assertion that the resulting characteristic-zero divisors are disjoint.

#### 1.1e Q1 · The cyclic common divisor and the two missing equations

**PROVED-FULL [theorem | unchecked | class].** Work over an algebraically closed field of characteristic zero. There is no relation with four nonzero coefficients among four seventh powers of nonzero sections of four distinct degree-two bundles with seventh powers identified, if their differences generate a cyclic group. The original translated determinants have common interior zeros. The proposed common divisor has degree **2892** on $X_0(7)$ and **8676** on $X_1(7)$. The extra determinant below removes them. This excludes both cyclic four-distinct configurations. The argument uses no external archive import. It gives no height estimate.

[Seat 11, §1.5](carbon_w20_ultrab_seat11_audit_l4r11_batchcd_and_skolem_k6.md#L119-L151) at `35ba8cc` proposes exclusion of the cyclic $2+1+1$ and antisymmetric cases, and identifies two affine orbits for the general cyclic case. Its search over $\mathbf F_{29}$ alone cannot decide the latter. This calculation works with both entire orbits.

##### Opposite shifts

Translate the base bundle to $\mathcal O(2O)$ and write the four as $\mathcal O(2R)$ for four distinct R in a cyclic group of order seven. Halving is unambiguous in the group. Write $U_R(a,b)$ for the odd part of
\[
m_R(Z)^2(a+b\,x(Z-R))^7,\qquad (m_R)=7[R]-7[O],
\]
using $m_R$ with leading coefficient one in $x=z^{-2},\ Y=z^{-3}(1+O(z^2))$, in completed-square coordinates. Positions on the projective parameter line include infinity. $U_R$ never vanishes for R nonzero. Otherwise the zero divisor of the underlying degree-two section is invariant under inversion, so its sum 2R is 2-torsion. Also $U_{-R}=-U_R$ by inversion.

Up to multiplying a generator and translating, the four-sets are $\{0,1,2,3\}$ and $\{0,1,2,4\}$. This follows by taking complements and classifying three-sets by whether they are in arithmetic progression. At anchor zero both give exactly D, the original 343 by 343 bracket determinant for 1,2,3, up to a unit. Opposite shifts at any other anchor make its original determinant identically zero. Any anchor with three pairwise distinct unsigned shifts gives D again. Thus the original common divisor is exactly the interior divisor of D in either class. At anchor one the shifts are $-1,1,k$ with k=2 or 3 respectively.

Let $A=U_1$ and $B=U_k$. Divide
\[
\det[A(u),A(v),A(r),A(s),B(w),B(t)]
\]
by the six pairwise brackets on u,v,r,s and by $[w,t]$. The quotient is symmetric of degree four separately in the first four binary arguments and of degree six in each of the last two. Use the symmetric coefficients on u,v against those on r,s, and w against t. This gives a square matrix of size 15 times 7, with determinant $C_k$. For distinct $u,v$ substitution of the dependent triple $u,v,w$ leaves a nonzero denominator polynomial in $r,s,t$ in the denominator before division. For equality use the tangent argument of §1.1d. The third vector then belongs to the first line, even when the first two coefficients fail to cancel. In either case the quotient vanishes identically after substitution. Its evaluation vector is nonzero even at projective endpoints, so $C_k$ vanishes. No other divided-out factor is assumed nonzero everywhere.

##### Charts and degree

For a generator T use Tate normal form
\[
y^2+(1-c)xy-b y=x^3-bx^2,\quad c=u(u-1),\quad b=uc,\quad T=(0,0).
\]
Indeed moving T to the origin with horizontal tangent gives $a_4=a_6=0$, and $a_2,a_3$ nonzero by exact order seven. Scale them equal to -b. The x-coordinates of 2T and 3T are b and c. Then c nonzero and $x(4T)=b(b-c)/c^2=c$, giving the displayed form. Its discriminant is $u^7(u-1)^7 d,\ d=u^3-8u^2+5u+1$. At infinity scale x and y by $u^{-4},u^{-6}$ to the minimal chart. These are multiplicative fibres of widths 7,7,7 at 0,1,infinity and width one at the three roots of d. This also follows from the Weierstrass c4 and discriminant. No smooth fibre is lost. The completed square $Y=y+((1-c)x-b)/2$ gives $Y^2=x^3+a x^2+e x+f$.

For a determinant of size n=343 or 105 each entry uses six columns. In both cases the weight under Weierstrass scaling is 78n for the determinant. The odd basis $Y x^i$ for $i=0,\ldots,5$ costs 48 per entry in total. The six $m^2$ contribute 84. The sum of the input monomial exponents averages 21 per entry in a determinant term, contributing 42. Indeed the quotient bidegrees average 18 or 14 total, and the Vandermondes add 3 or 7. Translation of x induces unipotent basis changes. Thus the homogeneous u-degree is 156n. All smooth denominators are units, including $2Y(R)$ for all nonzero multiples of T. The following cusp calculation proves polynomiality as well as the needed orders.

Use the multiplicative uniformization with parameter q and coordinate z. Take $\theta(z)=(1-z)\prod_{n\ge1}(1-q^nz)(1-q^n/z)$. The degree-two frame is $z^{-1}\theta(z)^2$. In that frame the two series
\[
F_0=\sum_{j\in\mathbb Z}q^{j^2}z^{2j},\qquad F_1=\sum_{j\in\mathbb Z}q^{j(j+1)}z^{2j+1}
\]
are a basis over the valuation ring. At $q=0$ they are 1 and $z+1/z$, and in the same frame 1 and x have independent reductions since x is a unit multiple of $z/(1-z)^2$ plus a constant. The seventh power frame has odd coordinates given by Laurent coefficients 1 through 6. Indeed the degree-14 transformation law recovers the rest by period 14 and inversion. At $q=0$ odd polynomials in that frame have degrees at most six in either direction, with the degree-seven coefficients canceled by gluing at the node. Equivalently the nodal uniformization gives Y proportional to $z(1+z)/(1-z)^3$ and x a translate of a multiple of $z/(1-z)^2$. The six framed functions $Y x^j$ are independent odd Laurent polynomials with powers from -6 to 6. Hence both frame changes have unit determinant. At multiplicative reduction the Weierstrass comparison with the Tate curve uses unit scaling, by the c4 unit.

For R represented by $h=\xi q^{i/7},\ \xi^7=1,\ 0\le i<7$, the normalized $m_R$ is $z^{-i}$ times $(\theta(z/h)/\theta(z))^7$ divided by $\theta(1/h)^7$, up to a unit. This follows from its divisor, the transformation law $\theta(qz)=-\theta(z)/z$ and local normalization at z=1. Thus the framed column is
\[
{\rm unit}\ q^i z^{-2i}(a F_0(z/h)+b F_1(z/h))^7
\]
after a unit parameter change. Here $\theta(1/h)$ has order -i/7 for i>0 and order zero for i=0 and xi nontrivial. The coefficient of $z^j$ in an unshifted framed seventh power has order at least $j^2/28$ minus $l/4$ for a monomial with $F_1$-exponent l. This is Cauchy-Schwarz on the seven Fourier indices. Consequently the shifted coefficient of $z^r$, $r=1,\ldots,6$ has order at least
\[
i(7-i)/7 + r^2/28-l/4.
\]
The sign of the shift changes nothing in this bound. Summing rows and input exponents gives the width-seven cusp bound n times (sum i(7-i) over the six columns minus 14). In fact $\sum r^2/28=13/4$ and 21/4 is the average cost. The widths multiply q-orders by seven. At 0,1,infinity the unsigned component of T is respectively 2,1,3. To see this use $\operatorname{ord}Y(T)=2,1,3$ respectively in the three minimal charts and the Tate expansion of Y at $\xi q^{i/7}$, whose leading order in the uniformizer is $\min(i,7-i)$ for i nonzero. The point specializes to the node in each chart.

The resulting bounds divided by n are (42,42,42) for D, (50,30,46) for $C_2$ and (38,34,54) for $C_3$. At width one all points are in the roots of unity and the frames above are integral without the quadratic estimate. The three determinants are polynomials, and after stripping the lower bounds at zero and one their degree bounds are 10290,3150,3150 respectively.

##### Width-one orders and finite-field certificate

At a root of d, divide each odd row by its nonzero first-shift sine. In the second shift multiply row j by $r_j=\xi^j+\xi^{-j}$. In the third shift multiply by $r_j^2-1$. The common matrix before these row factors consists of coefficients of $z^j$ in $(F_0+t F_1)^7$. Computation takes place in the real cubic field with generator $x=\xi+\xi^{-1}$, $x^3+x^2-2x-1=0$. All choices of generator are covered by conjugacy.

For $C_2$ and $C_3$ the matrices split into parity blocks since the sum of row indices is 21 and the brackets remove degree 7. At each stage use constant row operations to make dependent constant rows vanish and divide each of them by q once. Keep the previous pivot rows when processing the following stage. The two sequences of numbers of divided rows are (31,18,14,6,5,1,1,1), (28,17,10,8,2,2,1) at k=2 and (30,18,14,6,5,1,1,1), (27,17,10,8,2,2,1) at k=3. Constant rank is full at the next step, so the exact orders are 145 and 143. The code uses integer triples, eliminating pivots by the adjugate in the cubic field, removing only nonzero constant factors and using precision through $q^8$.

For D put $t=d/(u(u-1))$. Changing generator by doubling or its inverse cycles u by $u\mapsto1/(1-u)$ and the inverse substitution. This can be checked in Tate normal form by taking 2T as the origin of the tangent coordinates. The x-coordinates of 2T and 3T give the transformed parameter $(x(4T)-x(2T))/(x(6T)-x(2T))=(b-c)/b$. The scaling unit follows from the discriminants. Since D permutes the unsigned shifts with each appearing twice, $D/(u(u-1))^{17836}$ is invariant under this order-three group. For example under $v=1/(1-u)$, $\Delta(v)/\Delta(u)=(u-1)^{-24}$, the weight $78\cdot343$ gives ratio $(u-1)^{-53508}$, and $v(v-1)/(u(u-1))=(u-1)^{-3}$. The only poles of the invariant are at the orbit zero, one, infinity with orders at most 3430. The invariant t generates the degree-three quotient and has simple poles exactly there. Thus
\[
D=(u(u-1))^{17836} H(t),\qquad \deg H\le3430.
\]
Only even weights occur. For the scaling claim one may also use the Weierstrass c4 ratio, giving the fourth power of the coordinate scale, and its sixth power from c6.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The finite check uses $p=131071$. The odd columns are computed by the formal coordinate $x=z^{-2},\ Y=z^{-3}S(z),\ S(0)=1$. Three successive tangent and vertical quotients give the Miller function for $8R=R$. The coefficient of $z^{1+2j}$ in $z^{14}m_R^2x(Z-R)^l/S$ gives the coefficient of $Y x^{5-j}$. No affine sample chart is needed. On the smooth locus the formulas are over the localization at 2 and the discriminant. Leading polynomial divisions for the cyclic invariant can also be done by the monic top term of t at infinity. Thus the interpolated polynomials reduce from $p$-integral polynomials of the given degrees.

Interpolation of H takes 3431 values and eleven further checks. The normalized smaller determinants use 3151 each plus fourteen further checks. In the reduction H is monic of degree 3430, of order 538 at zero. Put $G=(u(u-1))^{3430}H(t)$. It has full degree 10290 and is nonzero at zero, one and infinity. Divide the smaller normalized determinants by $d^{145}$ and $d^{143}$ respectively, retaining degrees 2052 and 2406 in the reduction. Both gcds with G are 1. The full degree of G prevents a common characteristic-zero factor from disappearing by degree drop in the reduction, even if the second polynomial loses degree. Equivalently the homogeneous resultants using the stated degree bounds are nonzero modulo p. No division by d in G is needed for this exclusion.

The fourfold Vandermonde quotient is computed by a triangular inversion on the 70 nondecreasing four-tuples in 0,...,4. The two-variable symmetric evaluation bases need no factors of two when using monomial symmetric polynomials.

The two gcds apply to the two cyclic unsigned configurations. Section 2.9 treats the independent configurations separately.

##### Direct order of the original common divisor

The companion `q1cusp.py` computes the width-one order of D itself by the same integral pivot method, through $q^{12}$. The parity blocks have sizes 172 and 171, with coranks (95,58,49,25,22,7,7,7,1,1) and (93,60,40,34,13,13,7,3,3), then zero. Their orders are 272 and 266. This proves the exact order 538 in characteristic zero independently of reduction. Thus the actual common interior divisor of the four original brackets is cut out by the polynomial $H(t)/t^{538}$ of degree 2892 on the cyclic subgroup line. It has degree 8676 on the generator line with ramification counted. The coefficient formula by determinant and the finite-field coefficient digest in `q1extra.py` specify the characteristic-zero polynomial and its tested reduction respectively. The computation of the latter does not assert lifting of individual factors or their modular multiplicities.

### 1.2 Q2 · The first nonlinear zero curve in simple positivity

**PROVED-FULL [implication | unchecked | class].** The [two weak sign endpoints](../../statements_only/statements_only/SkolemProblem.lean#L119-L130) through order nine survive this second paper check of [R1 §§1.5–1.6](astra63_w20_6subagent_quant_threshold_smasher.md#L256-L332). This check uses the classical Matveev and Yu estimates in the forms quoted there. Keep $B=H+1$ for signs or $M+1$ for zeros, $F=k!$ or $N!$, $b=F+H+490$, $P=((2F)^{F+1})!$, $W=2^{10^4(F+1)^4}(2B)^{10(F+1)}$, $\ell_j=\log_2(2j)$. We assume $B\ge2$ after trivial inputs. On each residue retain the original roots and combine torsion quotients. R1 (7) bounds a nonzero univariate polynomial of degree $\le2L_0$, binary affine height $\le L_0^2\ell_j$, evaluated at a nontorsion unit phase to exponent $j$, below in modulus by $\exp(-L_0^{200}\ell_j^2)$ from $j\ge L_0^{1000}$ for $L_0\ge W$ with the stated height, field and place limits.

Three checks matter. The exact-hit estimate is $j\le3(k+2)^6G_d\log B$, $G_d=2^{10(d+1)^2}$, using unraised coefficient ratios. The order-four example at *the discrete audit* *(private archive)* still rules out immediate domination at one period. In (7) the joint root degree is $\le L_0^3$. At a finite place a root outside the original completion has a distinct local conjugate, so Liouville suffices. Inside that completion adjoining it does not raise the residue degree, essential for the polynomial cost in $M$. A negative minimum has recurrent visits starting past $T_3(b)$ and a first such visit before $T_3(b)+P(T_4(b^{12})+2)<T_7(b)$ by [the return calculation](../wave-17/astra_w17_41file_deep_reduction_web.md#L48-L56). This gives a finite negative witness and defeats eventual positivity. All other treated residues are nonnegative from the inclusive cutoff.

**Order ten.** With a nonempty tail and nonnegative top function the only new case has one constant, four pairs of characters and one real smaller root. Haar averaging forces the constant $c>0$. In the notation $X_i=2\Re(c_i z_i),Y_i=-2\Im(c_i z_i),A_i=2|c_i|$, put $f=c+\sum X_i$, $S_0=c+\sum A_i$. A free coordinate gives $Y_i^2\le2A_i f$ by minimization and a quadratic test. Rank one uses (7). In rank three with full relation $m$, choose $|m_j|$ maximal and put $a_i=m_i/m_j$. Minimizing the quadratic Taylor majorant along $e_i-a_i e_j$ gives $|Y_i-a_iY_j|\le\sqrt{2S_0 f}$. Set
\[
 D_i(X)=A_i^2-a_i^2(A_j^2-X^2),\qquad
 R(X)=\prod_{\sigma\in\{\pm1\}^3}
 \left(c+X+\sum_{i\ne j}\sigma_i\sqrt{D_i(X)}\right).
\]
Sign invariance gives a polynomial of degree at most eight. At infinity each factor has constant term $c>0$ even if the leading term cancels. Replacing $D_i(X_j)$ by $X_i^2$ changes each normalized argument by $\le2\sqrt{2f/S_0}$. On expansion the normalized product has coefficient sum at most $5^8$ with exponents at most eight. One replaced factor is $f/S_0$. Hence $|R(X_j)|\le2^{28}S_0^8\sqrt{f/S_0}$. Clearing $Z^8$ after $X=c_jZ+\bar c_j/Z$ gives a nonzero polynomial of degree at most 16 and height below $W^2$ by the R1 relation and coefficient bounds. Apply (7). The identical argument with two square roots verifies the order-nine step, including cancellation of the top coefficient.

**Rank two.** On a residue use a basis of the free group of phases and clear the least Laurent powers of the nonnegative top function, obtaining $P_0$. Its nine terms consist of the centre and four opposite pairs. If a repeated irreducible factor has a two-dimensional Newton polygon, then necessarily
\[
 f=\frac{\kappa}{XY}(A XY+B' X+\overline{B'}Y+\bar A)^2,\qquad \kappa>0. \tag{S}
\]
Here is the argument.

1. Every edge of the repeated factor forces a repeated nonzero root of the corresponding edge polynomial by Minkowski addition. Such an edge needs at least three terms. Central symmetry supplies its opposite. At least four vertices and four edge-interior terms exhaust the eight noncentral terms, giving a parallelogram.
2. Pass to a finite monomial cover putting the vertices at the corners of $[0,m]\times[0,n]$. The other boundary points are $(r,0),(m-r,n),(0,s),(m,n-s)$. Use a horizontal edge of the factor, oriented at the bottom. A repeated nonzero root $x_0$ of the edge trinomial is exactly double by the Vandermonde determinant of the first three logarithmic jets. If $s\ne n/2$, the first positive $Y$-coefficient at $j=\min(s,n-s)$ is a single nonzero monomial. The unique local branch of $(P_0)_X=0$ is $X=x_0+O(Y^j)$ because $(P_0)_{XX}\ne0$. Along it the coefficient at $Y^j$ in $P_0$ is nonzero, impossible for a squared factor passing through that root. Exchange axes to obtain $r=m/2$ as well.
3. The two vectors to the edge midpoints generate the full character lattice since the support does. Thus the polynomial in this basis has bidegree $(2,2)$. A squared two-dimensional factor exhausts both degrees, with bidegree $(1,1)$. Reciprocal conjugation fixes that factor up to scalar. Scaling it and using nonnegativity gives (S).

When $|A|=|B'|$ the factor splits as $(AX+\overline{B'})(Y+B'/A)$, so two applications of (7) suffice. In particular with $X=z_1z_2,Y=z_1/z_2$, $4(\Re z_1-\Re z_2)^2=((X-1)(Y-1))^2/(XY)$. Both components must be retained at their intersections.

**Escape in the remaining nonsquare cases.** Choose two phase columns of maximum area. The packing argument of R1 bounds the index of their span by $(1+8G_{2F}\log_2 B)^2$. A triangular lattice basis of the intervening lattice has entries at most one in these columns and determinant the reciprocal index. Each old coordinate is at most twice the index by Cramer. This gives basis heights at most $4\log_2 B$ and individual polynomial degrees $\le U=W^2$. Let $D=X\partial_X+(U+1)Y\partial_Y$, $G=\gcd(P_0,DP_0)$. Distinct monomial weights exclude nonmonomial eigenfactors, since divisibility of a factor into its derivative would force a constant quotient by the Newton polygon. Thus $G$ consists of the repeated factors with multiplicities reduced by one. In the absence of (S) these are binomials over the algebraic closure. Group by primitive direction and normalize at an endpoint to obtain univariate polynomials over the coefficient field by Galois invariance.

The coprime quotients have nonzero $Y$-resultant $R_0(X)$ with $GR_0=B_0P_0+B_1DP_0$ by Sylvester minors. If both quotients are independent of $Y$, use the univariate bound directly. For $f\le1$ Taylor along $(1,U+1)$ bounds $|P_0|+|DP_0|\le\exp(W^4)\sqrt f$ on the torus, including the monomial shift. Gauss and Mahler factor bounds give binary heights $\le W^4$ after normalization. The Sylvester matrices have size at most $2U$, so their minors have degrees at most $2U^2$ and heights below $W^8$ by expansion. The cofactors evaluate below $\exp(W^9)$. Apply (7) with $L_0=W^{10}$ to the resultant and at most $2U$ directional polynomials. Their phase generators are nontorsion by independence, of height below $W^4$. It follows that
\[
 e^{-(2U+1)L_0^{200}\ell_j^2}\le e^{W^{10}}\sqrt{f(x^j,y^j)}.
\]
This beats the normalized tail from $j\ge W^{10000}<T_3(b)$.

**A further unconditional slice.** In (S) let $\rho$ be the dominant modulus, $\alpha_0=\pm\rho$ the real dominant root, $\gamma$ the smaller root. The four conjugate pair products equal $\alpha_0^2$. No Galois conjugation can introduce the unique smaller modulus into these equalities, so $\gamma$ is integral rational. The product of the nine dominant roots is $\alpha_0^9$. Distinct grouped characters exclude a different conjugate of $\alpha_0$ with torsion ratio. The midpoint-root ratios $x,y$ to $\alpha_0$ generate the rank-two group modulo torsion. Permutations of the grid preserve its integral relations modulo torsion and belong to its order-eight symmetry group. Hence the splitting degree $d$ divides eight and both phases are units at every infinite place. Put $S=h(x)+h(y)$, $\delta=\log(\rho/|\gamma|)$. The four integral corner roots give $2S\le\log\rho$ by taking the largest local corner at each finite place. Torsion factors have norm one.

After normalization write the square as $p_{00}(1+pX+qY+sXY)^2$. The coefficients belong to the splitting field by comparing the constant, adjacent and centre terms. Let $w=(1,px^j,qy^j,s(xy)^j)$, $L(w)=\sum w_i$, $D_0=2^{20}(1+\lceil\log_2 B\rceil)$. Vandermonde and replacement minors have height below $70(1+\lceil\log_2 B\rceil)$ for each original coefficient. Thus $|h(w)-jS|\le D_0$. At a negative term the **rational** normalized dominant sum has modulus at most its tail at every embedding, so the weighted infinite mean of $\log|L(w)|$ is at most $-\delta j/2+D_0$. For $L(w)\ne0$ the product formula bounds it below by $-h(w)$. If $\delta>2S$ the gap is at least $1/(d\rho^d)$ since $e^{dS}$ is integral and $d(\delta-2S)$ is the log of a rational with numerator $\rho^d$. Thus $j\le32D_0 B^8$. Exact hits are excluded at large $j$ by the finite-place argument in §2.5, which uses no import for that step. The unresolved square has unequal amplitudes and $\delta\le2S$.

### 1.3 Q3 · All contacts on a fixed monomial chart reduce to finitely many rays

**PROVED-FULL [theorem | unchecked | universal].** This is a local result about the [literal reciprocal function and four budgets](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L240-L290). Let $L=2g-2$, $g\ge2$, $c_g=(2g+1)/(g-1)$. For a nonempty vector $m$ of at most $3g-3$ positive integral lengths write $s(m)=\sum 1/m_j$ and
\[
 F(s)=L-\rho_g(s)=\max_{0\le x\le1}(Lx-3sx^2).
\]
When some entries are zero omit precisely those entries before taking reciprocals. Smooth contact with no positive length is handled outside the boundary. The maximizing $x$ is $\min(1,L/(6s))$. In particular $L/18\le F(s(m))\le L$ by testing $x=1/9$. The lower bound is attained on $3g-3$ unit edges.

Suppose an SNC boundary chart has $k$ parameters and stable smoothing parameters equal to units times monomials with nonnegative integral matrix $M$. Every column is nonzero. Contact order $v\in\mathbf N^k\setminus\{0\}$ gives $m=Mv$. At a tame extension of index $e$ over a **semistable** ground prime the vector is $e$ times the ground lengths, including all geometric edges. A different and one hit together cost $e$ upstairs. Thus to improve $L$ times their charge to the printed ground allowance, the correction required upstairs is $eF(e\,s(m))$. For an upper bound $E$ on $e$, put
\[
 D(v)=\max_{1\le e\le E,\ e\mid\gcd(Mv)}eF(e\,s(Mv)).
 \tag{1}
\]
This deliberately includes indices that the level structure might forbid. For a ground prime with no semistable model the inserted value of $\tau$ is $L$ and no correction is necessary. A ground good prime has zero budget and requires an unramified lift avoiding the boundary, outside fixed primes.

There is an effective projective simplicial refinement with a nonnegative rational piecewise linear function $\Phi$ such that **every** integral contact satisfies $\Phi(v)\ge D(v)$. Each ray has exactly its own price (1) on its primitive generator. It suffices to inspect primitive $v$ with
\[
                         0<\|v\|_1<18E. \tag{2}
\]
Start with the orthant and linear interpolation of the ray prices. This is at least $L\|v\|_1/18$, whereas $D(v)\le EL$. In the finite list (2), if the present interpolation is too small at $v$, star subdivide there, assigning $D(v)$ to the new ray. On each new cone the increase is nonnegative, by linearity on the old cone and comparison on the new generators. Thus a single traversal suffices. Star subdivisions are projective toric modifications. The same argument works face by face on a finite SNC cone complex with labelled branches and compatible charts, processing each shared ray once. Resolve further if needed, **pulling back** the price.

For a multiple $hv$ and any admissible $e$, put $a=(e,h), e'=e/a$, so $e'\mid\gcd(Mv)$. For $r=h/a\ge1$, $F(t/r)\le r F(t)$ follows by testing $x/r$ in the maximum for $F(t)$. Hence $eF(e\,s(Mv)/h)\le h e'F(e's(Mv))$. This proves the assertion on all integral vectors, including nonprimitive contacts on singular refinement cones. It does not require an integral expansion in the new rays. Multiplication by $c_g$ uses the identical fan for the fourth budget.

**Implication [implication | unchecked | class].** For a resolved parameter stratum suppose one has
\[
       L(K_X+D_{\rm red})-\kappa_{\rm geom}-\sum_\xi\Phi(\xi)D_\xi
                 \quad\text{pseudoeffective} \tag{3}
\]
on this refinement, plus a big error line with controlled height, and arithmetic upper comparison to the printed $\kappa$ up to arbitrarily small linear error. The truncated count with coefficient $L$, minus the correction, then pays clause (3) locally outside fixed primes. A divisor inequality $c_g\kappa_{\rm geom}-\partial$ and the boundary-height comparison similarly pay (4), since $c_g L=4g+2$. For a simplicial model it even suffices to prove (3) on a smooth toroidal resolution using its *own* prices on its exceptional rays, by pushing the pseudoeffective class down and then pulling back the resulting rational Cartier comparison. Log canonical classes pull back under toroidal subdivisions. This is a finite description of the weighted geometric obligation at each stratum. It does not prove its positivity.

#### 1.3a Q5 to Q3 · An algebraic inequality on all resolved Hodge strata

**PROVED-FULL [theorem | unchecked | class].** On a smooth complex projective $X$ with reduced SNC boundary $D$, suppose a polarized weight-one variation of rank $2g$ on the complement has unipotent boundary monodromy and generically immersive period map. Let $E$ be the extended Hodge subbundle and $\lambda=\det E$. Then
\[
                  K_X+D-\tfrac2g\lambda\quad\text{is pseudoeffective}.
 \tag{4}
\]
The following argument also controls the second moment of the slopes. It supplies a separate route to the coefficient of [the earlier metric proof](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L386-L410). The stronger higher-dimensional curvature coefficient proposed [at ba5db2d](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L741-L763) is unnecessary here.

Test on the map $f:C\to X$ from a general complete intersection on a smooth modification. Set $V=f^*E$, $W=f^*\Omega_X^1(\log D)$ and $M=\mu_{\max}(W)$. Use the degree-zero Higgs semistability theorem for a polarized variation on a punctured curve, with the unipotent canonical extension (zero parabolic weights). Pullback preserves this extension because sums of commuting nilpotent residues are nilpotent. The Higgs bundle is $V\oplus V^\vee$, with Higgs field zero on the dual. Hence every subbundle of $V^\vee$ has nonpositive degree and $V$ is nef. Dualizing the polarized period differential gives a generically onto map $\operatorname{Sym}^2 V\to W$. Every quotient bundle of $W$ is therefore nef on the curve by tensor semistability in characteristic zero and saturation. In particular $0\le M\le\deg W$.

Let $s_i\ge0$ be the HN slopes of $V$ repeated by rank. For $t\ge M/2$ take $A=V_{>t}$ and $B=(V^\vee)_{>t-M}$. The slope bound on $(V^\vee/B)\otimes W$ forces the Higgs map of $A$ into $B\otimes W$. Compose with $W\to\Omega_C^1(\log(f^{-1}D)_{\rm red})$. Semistability of the resulting Higgs subbundle $A\oplus B$ **is not needed**. Its degree is nonpositive by semistability of the ambient bundle. Thus
\[
 \sum_{s_i>t}s_i\le\sum_{s_i<M-t}s_i .
\]
At $t=M$ this gives $s_i\le M$. Integration from $M/2$ to infinity gives $\sum_i s_i^2\le(M/2)\sum_i s_i$. Cauchy yields $\deg V\le gM/2\le g\deg W/2$. BDPP duality on all strongly movable curves proves (4).

On a full level-three stratum, quasi-unipotence and the congruence modulo three give unipotence (a nontrivial root of unity cannot have $3$-adic distance $\le1/3$ from one). Generic separability and Torelli give generic immersivity for every curve-moduli subvariety on resolution, with divisors above interior singularities still interior. Use the extended Hodge line from stable Jacobians or Satake. The separate Cornalba–Harris–Xiao inequality on moving curves after stable base change gives $(8g+4)\lambda/g-\partial$ pseudoeffective. A node of thickness $m$ contributes $m$ on the crepant semistable resolution. The product of the two limiting slopes is $(g/2)(8g+4)/g=4g+2$. These are precisely the geometric comparisons needed for the unweighted node bound.

#### 1.3b Q3 · One-sided comparison on complex stable charts

**PROVED-FULL [theorem | unchecked | class].** On a relatively compact plumbing chart with holomorphic frames extending bases for $\pi_*\omega$ and $\pi_*\omega^2$, put $l_i=1+\log(1/|t_i|)$ for the small smoothing parameters. Shrink around a fixed stable fibre. In the [archive integral normalization](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L162-L190) the two determinant norms satisfy
\[
                  W_1\ll\prod_i l_i^{1/2},\qquad
                  W_2\gg\prod_i l_i.
 \tag{5}
\]
In particular the correction $\log W_1-\log W_2$ is bounded **above**. This suffices for the sign of the archimedean term in $\kappa$. It does not make either metric continuous.

On the collar $zw=t_i$ write a section as $f(z,w)(dz/z)^m$. The constant Laurent coefficient on the annulus defines a linear functional depending continuously on the smoothing and limiting to the nodal coefficient. Bounded holomorphic coefficients on a slightly larger bidisc give a uniform bound $O(|z|+|w|)$ on the remainder, in units of the frame coefficient norm. For one-forms the Gram matrix is bounded by a constant times identity plus a sum of rank-one matrices $l_i a_i^*a_i$ with bounded $a_i$. The remainder has bounded squared integral with measure $|dz/z|^2$ and the thick part is uniformly bounded. The determinant expansion uses each rank-one summand at most once. Hadamard with an orthogonal basis gives the first estimate for the infimum over determinant-one matrices.

For quadratic differentials the circle mean bounds the absolute constant coefficient from below in the integral, giving at least a constant times $l_i|a_i(s)|$ per collar. The limiting functionals are independent. On each normalized component the exact sequence from $K^2(P)$ to $K^2(2P)$ permits arbitrary double-pole coefficients at the preimages $P$ of the nodes, since $H^1(K^2(P))$ is dual to $H^0(T(-P))=0$ by stability. Match the two coefficients at each node. Complete these functionals to a basis by evaluations away from nodes, bounded by the integral by the mean-value inequality on fixed disks. The determinant of this system stays bounded away from zero. Multiplying the collar rows by $l_i$ and applying Hadamard to any determinant-one change of section basis gives the second estimate. The comparison is local and uniform after shrinking. Effectively bounding the finite cover and all frame constants in terms of genus is a separate arithmetic obligation.

### 1.4 Q4 · A direct Roth slice for every degree and every index

**PROVED-FULL [theorem | unchecked | class].** Take $e\ge2,\ u=n+1,\ 0<p<e,\ (p,e)=1$, $C=16e^2$, $a\ge C^{4u+1}$ an integer. For every real root of
\[
                     a^p X^e-(a+1)^p
\]
the [printed Roth conclusion](../../statements_only/statements_only/EffectiveRoth.lean#L12-L20) holds, with the actual coefficient mass, for all signed numerators and all positive denominators in its premise. The quantifier order is $\forall e,u\ \forall a\ge a_0(e,u)$. For example $p=1$ and $a+1$ prime give irreducible examples by Eisenstein in every degree. It does not fix a single small radicand and solve all indices there.

Set $\theta=p/e$, and for $m\ge0$ form
\[
 P_m^\pm(z)=e^{2m}\sum_{j=0}^m {2m-j\choose m}{m\pm\theta\choose j}z^j .
\]
Both are integral. Away from $e$ use integrality of binomial coefficients on the local integers by continuity. At primes $\ell\mid e$ charge $jv_\ell(e)+v_\ell(j!)\le2m v_\ell(e)$. The sum norm is at most $C^m$ since the two binomials are bounded by $4^m$ and $\binom{m+1}{j}$ for $m\ge1$.

The contact of $P_m^-(z)(1+z)^\theta-P_m^+(z)$ at zero is exactly $2m+1$. Before clearing denominators take the coefficient of $w^m$ in
\[
 (1+w)^{2m}(1+z/(1+w))^{m-\theta}(1+z)^\theta
 =(1+w)^{m+\theta}(1+w/(1+z))^{m-\theta}(1+z)^m .
\]
The right gives the plus polynomial by Vandermonde. On the left the indices $m<j\le2m$ vanish and the first omitted contribution has coefficient $(-1)^m{m-\theta\choose 2m+1}\ne0$. The determinant of adjacent approximants thus has exact order $2m+1$, its maximum degree. It is a nonzero monomial.

Evaluate at $1/a$, multiplying both values by $a^m$, to give integers $p_m,q_m$. Set $R=aC,\ E=a/C,\ \beta=(1+1/a)^\theta$. The binomial series has coefficients of modulus at most one, so
\[
 |q_m|\le R^m,\qquad |q_m\beta-p_m|\le 2E^{-m}/a .
\]
For $m=\lceil\log(4y)/\log E\rceil$ at least one of $j=m,m+1$ has $|q_j x-p_j y|\ge1$. Hence
\[
 |\beta-x/y|\ge(2y R^{m+1})^{-1}\ge (16R^2)^{-1}y^{-2-1/(2u)},
 \qquad R^{2u}\le E^{2u+1}.
\]
Negate $x$ for a negative root. Since $\log R\le2\log a$, the printed lower bound on $\log y$ strictly exceeds $2u\log(16R^2)$. No reduction of the denominator is needed.

#### 1.4a Q4 · A sharper determinant weight, sharp in every image dimension

**PROVED-FULL [implication | unchecked | universal].**

Use the geometric setup of [Row 18 R1 §§1.4–1.6](astra63_w20_effective_subspace_row18_allrank_descent.md#L78), with the common relaxation $t$ of [Q2 §§1.2](astra63_w20_6subagent_quant_threshold_smasher.md#L72).

Let $s=\dim Z>0$, $Z\subset\mathbb P^{q-1}$ linearly nondegenerate, and $c_j$ be its successive generic jet-rank increments. Define
\[
 M_s(j,c)=\sum_{a=1}^j
       \min\left(c,\binom{s+j-a-1}{s-1}\right),
 \qquad
 J(Z)=\sum_{j\ge1}M_s(j,c_j).
\]

Then the relaxed conormal inequalities imply
\[
 \boxed{\sum_i m_i(d_i-n_i)
 \le q\alpha(L)+J(Z)t}
 \tag{1}
\]
and
\[
 \boxed{J(Z)\le \binom{q-s+1}{2}.}
 \tag{2}
\]

The corresponding finite Farkas certificate has total arithmetic determinant weight at most $J(Z)$. The right side of (2) is optimal among universal bounds depending only on $q,s$.

**Proof.** The argument up to fractional cotangent slopes is the same as the relaxed Q2 calculation. On the fractional Galois cover let $\mathcal E$ be the modified rank-$s$ cotangent lattice. Write its Harder–Narasimhan slopes, repeated with ranks, as $\lambda_1\ge\cdots\ge\lambda_s$.

There is a stronger conclusion available before estimating the tensor powers.
\[
                 \sum_i\lambda_i^+\le t.
 \tag{3}
\]

Indeed, if any slope is positive, take the **whole positive HN prefix**. Its uniqueness gives Galois invariance and generic descent. Saturate downstairs in the ordinary cotangent. The DVR argument of R1 gives precisely the fractional normal contribution to its determinant upstairs. The relaxed integral determinant inequality bounds its entire degree by $t$. The case of no positive slopes is immediate.

The jet determinant belongs to
\[
 L^q\otimes\bigotimes_j
       \bigwedge^{c_j}\operatorname{Sym}^j\mathcal E.
\]
Filter these factors using the HN filtration. Every graded weight of the exterior power of a symmetric power is obtained by selecting $c_j$ **distinct** degree-$j$ monomials in $s$ letters, counted with the usual dimensions inside equal-slope blocks. Tensor slope additivity, symmetric-power characteristic-zero splitting and exterior-power splitting bound the maximum slope by the largest such weight.

For a fixed letter there are exactly
\[
                \binom{s+j-a-1}{s-1}
\]
degree-$j$ monomials having exponent at least $a$ in that letter. Thus its total exponent among $c_j$ distinct monomials is at most $M_s(j,c_j)$. By (3), every such weight is at most $M_s(j,c_j)t$.

The lower jet-determinant estimate is unchanged. Inserting this sharper upper estimate and taking the fractional weights to their endpoints proves (1).

For (2), $c_0=1,\ c_1=s$ and $M_s(1,s)=1$. There are $q-s-1$ further increments counted with multiplicities. Their indices start at 2 and have no gaps, since an unchanged jet span is derivative-stable and hence already the whole span. Using $M_s(j,c_j)\le jc_j$ above order one, the maximum is attained by putting one increment at each successive possible order, giving
\[
 J(Z)\le 1+2+\cdots+(q-s).
\]
The normalized compactness and rational conic-certificate argument of Q2 applies with $J(Z)$ in place of $q(q-1)/2$, including the $\alpha(L)=0$ boundary.

**Sharpness.** Put $a=q-s\ge1$ and take the projective bundle
\[
 X=\mathbb P_{\mathbb P^1}
       \bigl(\mathcal O(a)\oplus\mathcal O^{s-1}\bigr)
\]
in quotient convention. Its tautological map gives the join of the degree-$a$ rational normal curve with the complementary linear vertex. It is birational onto a nondegenerate $s$-dimensional image in $\mathbb P^{q-1}$.

Use all binary monomial bases from pairs of $N\ge3$ distinct marked points on the base, together with the $s-1$ singleton coordinate sections from the trivial summands. On the resolution the boundary consists of the marked fibres and the relative coordinate hyperplanes.

Let $\alpha$ be the movable class of general sections obtained from surjections to $\mathcal O(a)$ whose first component is the identity. Then
\[
 \alpha(L)=a,\quad d_{\mathrm{fibre}}=1,
 \quad d_{\mathrm{singleton}}=a,\quad d_{\mathrm{first\ coordinate}}=0.
\]
Take $n_i=0$. Each marked fibre has maximum basis order $a(a+1)/2$. Each singleton contributes one.

The relative logarithmic cotangent for the coordinate boundary is trivial of rank $s-1$, with the base logarithmic cotangent of degree $N-2$ on these sections. This follows directly from the local logarithmic coordinate ratios on the projective-bundle charts. Their changes of trivialization differ by base logarithmic differentials. Hence every determinant of a log cotangent subsheaf has degree at most $N-2$ against $\alpha$, by restriction to a general section and the resulting filtration. All eligible tests therefore hold with $t=N-2$.

The difference between the objective and $q\alpha(L)$ is exactly
\[
 N\frac{a(a+1)}2+(s-1)a-(a+s)a
                  =(N-2)\frac{a(a+1)}2.
\]
This proves sharpness of (2), including $s=1$ and $s=q-1$. Increasing $N$ also defeats any strictly smaller universal coefficient at fixed positive slope tolerance.

Some illustrative weights follow.

| $q$ | $s$ | Previous universal weight | New sharp weight |
|---:|---:|---:|---:|
| 5 | 1 | 10 | 10 |
| 5 | 2 | 10 | 6 |
| 5 | 3 | 10 | 3 |
| 5 | 4 | 10 | 1 |
| 100 | 99 | 4950 | 1 |

### 1.5 Q5 · Direct sums with unbounded arity and degree

**PROVED-FULL [theorem | unchecked | class].** Let $q\ge3$ and consider the finest geometric splitting of a smooth form into a sum in disjoint sets of variables. At a good prime of residue characteristic $>q$ the indecomposable blocks are defined over an unramified extension and have simultaneous smooth integral presentations there. This conclusion is invariant under the arbitrary local projectivity and scalar in [GoodReduction](../../statements_only/statements_only/ShafarevichVarieties.lean#L29-L36).

For the symmetric polar tensor $T$, use the algebra of endomorphisms transferable between any two slots of $T$. This is the linear system $H_FA=A^t H_F$ coefficientwise for the Hessian. A radical vector would be a singular projective point. Moving two endomorphisms to a third slot in both orders gives $T(Ax,By,z)=T(x,y,ABz)=T(x,y,BAz)$ with other slots fixed. Thus they commute and the system is closed under products. A nonzero nilpotent would yield a nonzero square-zero power $N$ and $v=Nx\ne0$ with $T(v,v,-,\ldots)=0$. This makes $v$ singular since $q\ge3$. The algebra is geometrically reduced. Orthogonal idempotents kill mixed terms, and every direct-sum projection is transferable. The primitive idempotents give precisely the finest blocks.

Over a good DVR take the integral linear kernel. It is a finite free saturated submodule of the matrix algebra, with reduction injecting into the transfer algebra of the special fibre. The latter is geometrically reduced by the same proof. Thus the kernel algebra is finite étale by flatness and the fibre criterion, including if its rank is smaller than that of the full special transfer algebra. After strict henselization its projectors give free summands. Vanishing of all partials of any block at a nonzero vector would make the whole form singular at that vector.

**PROVED-FULL [implication | unchecked | class] [trusted_external_import] sharp higher abc for triples.** The printed Szpiro and Count budgets hold with one computable exponent in $n+q$ for the class whose finest geometric blocks have dimension at most two, also allowing ternary cubic blocks. The deduction uses the [geometric-to-ground descent](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L261-L275).

* Split the block permutation action, of order at most $n!$. For binary blocks also split their simple projective roots. For a ternary cubic use the nonzero two-torsion of its Jacobian. These sets are unramified outside $S$ and primes above $q!$, by the integral splitting, smooth proper genus-one good reduction and invertibility of two. The composite degree $r$ is at most $n!(q!)^n$ since a ternary cubic contributes at most six. A chosen basis can have arbitrary height. Only projectively invariant cross ratios enter the next step.
* Normalize three binary roots to $0,1,\infty$. For the cubic take the four branch points on the quotient of the Jacobian by sign, including the origin's image. They have distinct reduction outside the enlarged set. The remaining coordinates $\lambda$ and $1-\lambda$ are units there. Over the algebraic closure the cubic with its degree-three line bundle is projectively equivalent to the projective Legendre cubic for this parameter, since a translation adjusts a degree-three line bundle via surjectivity of multiplication by three. Unary blocks are pure powers.
* Write $d=[K:\mathbf Q],\ \Delta=\log|\operatorname{disc}K|,\ \Sigma=\sum_S\log Nv,\ S'_*=\Sigma+d\log(q!)$. For the Galois composite $E$ the different gives $\delta_E\le(\Delta+S'_*)/d+\log r$, with $\delta$ normalized. Apply the *triple theorem* *(pinned Tier-1 external import)* to $(\lambda,1-\lambda,-1)$ with both fields $E$, $b=1,\epsilon=u=1$. Its exceptional polynomial is one. Thus
\[
        h(\lambda)\le 2S'_*/d+Crd(1+\delta_E).
\]
A single absolute integer larger than $C$ can be hard-coded existentially into an ordinary computable exponent. All remaining operations depend effectively on $n+q$. Multiplying linear factors and choosing all block scalars one gives a small geometric representative, since separate scalar changes are available over the algebraic closure. Coefficient heights are linear in $1+\Delta+\Sigma$ with computable powers of $2d$.
* For descent the projectivity stabilizer is finite by the partial-derivative Koszul argument. At two good integral models elementary divisors $0\le a_i\le a$ and scalar valuation $c$ satisfy $(q-1)a\le c\le a$ by smoothness at the extreme coordinate points. Hence the projectivity extends. The bounded splitting field, semilinear matrix algebra and shortest-vector construction in the linked descent give a small ground representative even if the original blocks were permuted by Galois. Multiply heights by $d$ for the literal scalar height. Counting by minimal polynomials of degree $\le d$ in the bounded number of coefficient positions costs one more computable power of $2d$ in the logarithm. This gives both [literal clauses](../../statements_only/statements_only/ShafarevichVarieties.lean#L42-L57) on this class. The ternary cubic extension and the block lemma go beyond the earlier binary argument.

#### 1.5a Q5 · The quantifiers, one extension-field decision and counting

Use $e=[K:\mathbb Q]$, $q$ for the homogeneous equation degree, $\Delta_K=\log|\mathrm{disc}(K)|$, $\Sigma_S=\sum_{v\in S}\log Nv$, and
\[
T=1+\Sigma_S+\Delta_K,\qquad
T_0=1+\frac{\Sigma_S+\Delta_K}{e}.
\]

The exact [Row 29 hypersurface clauses, lines 15–57](../../statements_only/statements_only/ShafarevichVarieties.lean#L15) require a computable $G:\mathbb N\to\mathbb N$ **before** all formats and fields. `Szpiro` bounds each raw ground-field coefficient height following one ground scalar and one ground GL transformation. `Count` requires an actual finite list of ground forms. Their exponents may differ.

The [general clauses, lines 218–228](../../statements_only/statements_only/ShafarevichVarieties.lean#L218) require one common exponent $G(N+q)$ for all three conclusions. There is no $n$ argument to $G$. For nonempty valid inputs $n\le N-1$, so maximizing over the possible dimensions is legitimate.

##### Exact finite test for one `General` extension-field conclusion

**PROVED-FULL [equivalence | unchecked | universal].** Fix a positive integer budget $\kappa$ and a valid general-type input $I$ over $K$ with support $S$. Whether its [lines 220–224](../../statements_only/statements_only/ShafarevichVarieties.lean#L220) conclusion holds can be decided by a finite algebraic search, despite the absence of any discriminant bound on $L$.

1. Enumerate the finite Northcott set of nonzero ground polynomials $\chi$ in $n+1$ variables of total degree at most $\kappa$ and raw coefficient heights at most $\kappa T$.
2. Factor each geometrically, normalizing each absolute irreducible factor $p$. Its normalized coefficients define a number field $K_p/K$. Discard factors with $[K_p:\mathbb Q]>\kappa$.
3. Resolve a projective closure of $p=0$. For the given smooth input $X$, find a complete birational pluricanonical system $|mK_X|$ by increasing $m$. The search terminates because this particular input is of general type.
4. Compute the corresponding complete system of the resolved factor. A dimension mismatch or nonbirational map excludes it. Otherwise compute the scheme of projectivities between the two pluricanonical images, using the appropriate bases over $K_p$. Its geometric points represent exactly the birational maps. It is finite, by finiteness of the birational automorphism group of a general-type variety.
5. Accept if any closed point of this scheme has absolute residue degree at most $\kappa$.

For necessity, the geometric relation ideal of the generating tuple is a height-one prime. Its normalized factor and the induced birational map are defined over $L$. The corresponding residue field therefore embeds in $L$. Conversely, any such residue field supplies the actual coordinate generators and the original nonzero $\chi$ over $K$.

This uses the literal absolute degree bound on $L$. Enumerating all extensions of bounded degree would not terminate. The finite isomorphism scheme supplies the required replacement.

##### Counting and rigidity

**PROVED-FULL [implication | unchecked | universal].**

- `Szpiro ⇒ Count` holds with $G_{\rm count}(a)=G_{\rm Szpiro}(a)+a+4$, $a=n+q$. Put $M=(2e)^{G_{\rm Szpiro}(a)}T$. A coefficient has absolute height at most $M/e$, so its primitive minimal polynomial has coefficients at most $2^e\exp M$. The logarithm of the number of choices per coefficient is at most $10e^2M$. There are at most $2^a$ monomials. This fits the claimed enlargement. See also [the existing quantitative calculation, line 217](astra63_w21_pro_fleet_replan_quantitative_specs.md#L217).
- The first `General` conclusion bounds the number of geometric birational classes. Each $\chi$ contributes at most $\deg\chi$ geometrically irreducible factors. Counting ground coefficients as above, with at most $(\kappa+1)^{n+1}$ positions, costs an admissible enlargement of the exponent.
- The second `General` conclusion still requires a ground twist count. If the order of the geometric birational automorphism group is bounded by a computable $M(a)$, the pluricanonical-lattice inertia argument of [lines 253–259](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L253) suffices. Over common smooth models a birational equivalence identifies the relative pluricanonical section lattices. The inertia ratio acts trivially after reduction. Away from characteristics at most $M(a)$ the congruence kernel has no such nontrivial torsion. The isomorphism permutation field has relative degree at most $M(a)!$. Its different and a Minkowski primitive-generator count give logarithmic field count polynomial in $e$ times $T$. The cocycle count per splitting field is at most $M(a)^{M(a)!}$.
- The third `General` conclusion follows from the second at unchanged list cardinality. In [lines 180–206](../../statements_only/statements_only/ShafarevichVarieties.lean#L180), `Local` is the local ring at the valuation centre. `Generate` supplies a basepoint-free pluricanonical system, by the differential-frame test at each centre. `SameModel` implies the resulting projective morphism has finite fibres, since equality of the centre rings precludes distinct centres over one point. Thus the first rigid case has ample canonical bundle. The second has nef canonical bundle and is a minimal surface of general type. Canonical-model uniqueness and uniqueness of smooth minimal surfaces of general type identify any two rigid members of the same ground birational class. Choosing one occupied rigid representative per class suffices even if the original birational list contained other representatives.

The tangent and saturation conditions are material. The contraction in `GoodOutside` gives a flat projective closure over the DVR. The tangent dimension $n+1$ on the punctured cone removes the radial dimension and gives relative smoothness using flatness and fibre dimension. Generic saturation by the degree-$q$ slice does not assert generation by that same slice on every special fibre.

#### 1.5b Q5 · A conductor slope for higher-weight variations

**PROVED-FULL [theorem | unchecked | class].** The weight-one second moment in §1.3a has the following extension. Let $X$ be smooth and projective over the complex numbers with reduced SNC boundary $D$. Let a polarized variation of weight $w$ with Hodge degrees $0,\ldots,w$ have unipotent boundary monodromy and generically injective period differential. For the extended Hodge filtration put $E_p=\mathrm{gr}^p_F$, $r_p=\mathrm{rk}\,E_p$, $\bar p=\sum p r_p/\sum r_p$, and
\[
 \mathcal G=\bigotimes_{p=1}^w\det F^p,\qquad
 C_{\rm Hdg}=\sum_{p=0}^w r_p(p-\bar p)^2.
\]
Then
\[
                   C_{\rm Hdg}(K_X+D)-c_1(\mathcal G)
                     \quad\text{is pseudoeffective}. \tag{G}
\]
For a real polarized variation $\bar p=w/2$, hence the constant is at most $w^2\operatorname{rk}E/4$. For weight one the precise constant is $g/2$. This avoids needing a highest-weight tensor embedding of the entire Griffiths line.

**Proof.** Pull back to a general smooth curve $f:C\to X$ cutting out a strongly movable test class as in §1.3a. Write $V_p=f^*E_p$, $V=\bigoplus V_p$, $W=f^*\Omega_X^1(\log D)$, and $M=\mu_{\max}(W)$. The logarithmic Higgs field before contraction on the curve maps $V_p$ to $V_{p-1}\otimes W$. Contracting it with $W^\vee$ gives a generically injective map to $\operatorname{End}V$. Its image is in the kernel of the induced Higgs field even after projection to logarithmic differentials of the curve, since integrability makes the contractions commute. Every subsheaf of $W^\vee$ therefore maps injectively as a sheaf into a degree-zero semistable Higgs bundle with image invariant under its Higgs field. Here the endomorphism variation is again polarized, and the unipotent extension commutes with pullback and duality. Thus $\mu_{\min}(W)\ge0$ and $0\le M\le\deg W$.

Write the HN slopes of $V_p$ with multiplicities as $\lambda_{p,j}$. For every real $t$ take the ordinary HN terms $A_p(t)=(V_p)_{>t+pM}$. The quotient $V_{p-1}/A_{p-1}(t)$ tensored with $W$ has maximum slope at most $t+pM$ by tensor semistability on a curve in characteristic zero. Thus the direct sum of these terms is Higgs-invariant. Semistability gives
\[
              \sum_{\lambda_{p,j}-pM>t}\lambda_{p,j}\le0 .
\]
Integrate from below the smallest breakpoint to above the largest one. Since $\sum\lambda_{p,j}=0$, the lower integration endpoint cancels exactly. The result is
\[
 \sum\lambda_{p,j}^2\le M\sum p\lambda_{p,j}
   =M\deg f^*\mathcal G.
\]
Also $\deg f^*\mathcal G=\sum(p-\bar p)\lambda_{p,j}$. Cauchy gives $(\deg f^*\mathcal G)^2\le C_{\rm Hdg}\sum\lambda_{p,j}^2$. A positive degree is at most $C_{\rm Hdg}M$, and a nonpositive degree already suffices. Apply movable duality to get (G). The symmetric powers of the uniformizing weight-one variation of a neat modular curve attain the constant, since each line has slope $(p-w/2)\deg W$.

For the suspended hypersurface of §2.7a the ranks are computable using the coefficients of $(1+z+\cdots+z^{q-2})^r$ at the residue degrees $(j+1)q-r$, with $w=r-2$ and $p=w-j$. Restricting the variation to a stratum preserves the ranks. This gives the same coefficient on every generically immersive stratum after unipotent base change. It controls the Griffiths determinant. Comparing that determinant effectively to the ground coefficient height, pricing the level lift, and bounding the exceptional intercept uniformly in the format are further steps.

### 1.6 Q6 · Primitive abc sums, signed digits and field contacts

**PROVED-FULL [theorem | unchecked | class].** The three arguments below are proposed paper results. The finite checks for the last exponent profiles and signed digits are reported separately in §1.0.

#### 1.6a A power saving using the third leg

The count strengthens the estimates in [Q1 L60–63](astra63_w20_6subagent_quant_threshold_smasher.md#L60) and [the earlier smooth-modulus restriction L257–269](astra63_w20_spar2_bmy_cluster1_collapse_vojta_iter_and_tail.md#L257).

For sufficiently large $X$, the number of ordered primitive positive sums satisfying
\[
\operatorname{rad}(abc)\le X,\qquad X\le c\le X^2
\]
is at most
\[
\boxed{X^{2/3-10^{-7}}.}
\]

No smoothness assumption on any leg is needed. This concerns a bounded-height interval. The uncut high-quality tail remains unresolved.

**Proof.** Work in $Y/2<c\le Y$, $X\le Y\le X^2$. Set $Z=X^{1/3}$, $B=\log_ZY\in[3,6]$, $\tau=10^{-6}$. Sort $a\le b$. Write $r_i=\log_Z\operatorname{rad}(x_i)$ for the three legs. Write $P_{i,e}$ for the squarefree product of primes occurring to exact exponent $e$ in leg $i$, and $m_i=\max_e\log_ZP_{i,e}$, $m=\max_i m_i$.

The target recording cost is $2-\tau$ in base $Z$, allowing $Z^{o(1)}$ ancillary choices. A pair with $r_j+r_k\le2-\tau$ immediately suffices. Otherwise
\[
1-2\tau<r_i<1+\tau,\qquad m_i>1/24.
\]
The second inequality follows because exponents above 12 contribute at most $6/13$ to each radical weight.

**One omitted block.** Retain a modulus $M\mid x_i$ consisting of full prime powers. Set $d=\log_Z\operatorname{rad}M,\ s=\log_ZM$. Record the two remaining legs except an exact-exponent block $P=P_{j,e}$ of weight $v$, recording only $\lfloor P/M\rfloor$ for this block. The signed equation determines $P^e\bmod M$. There are at most $(2e)^{\omega(M)}$ unit roots and one representative per root in the recorded interval. For a largest block, $e\le144$. Cost is at most
\[
r_j+r_k+d-\min(s,v)+o(1).
\]
Thus we are done whenever $\min(s,m_j)-d\ge4\tau$.

Suppose no such choice exists. A repeated prime of weight $w\ge4\tau$ on leg $i$ must have $w>m_j-4\tau$ for every other leg $j$. The repeated primes of weight below $4\tau$ have combined **height** below $16\tau$ per leg. Otherwise take the first product crossing height $16\tau$. Its radical weight is below $8\tau+4\tau$, giving the excluded saving.

Call the remaining repeated prime powers large. Both $b,c$ have one, because their heights approach $B\ge3$. Applying the preceding comparison twice shows every large prime has weight in
\[
[m-8\tau,m].
\]
Consequently its weight exceeds $1/25$, its exponent is at most 150, and two large primes on one leg cannot have the same exponent.

**Two omitted blocks.** Retain one large $p^g$ on leg $i$, omitting blocks $q^e,r^f$ on the other two legs. Put $h=\gcd(e,f)$. The congruence determines at most $2h$ residue classes for $q^{e/h}/r^{f/h}$ modulo $p^g$. For a fixed congruence, there are $O(1+UV/p^g)$ coprime pairs of numerator and denominator bounded by $U,V$. Indeed their determinants are nonzero multiples of $p^g$, and the normalized coordinates $u/U\big/(u/U+v/V)$ are separated by $p^g/(4UV)$.

In particular, if
\[
g\ge(e+f)/h,
\]
the decoding loss is at most $1200\tau+o(1)$ in exponent. Retaining the modulus and omitting both large primes saves at least $m-16\tau$, sufficient.

If $a$ has no large prime, $m\ge1-18\tau$. Then $b=B_0q^e,c=C_0r^e$, with identical exponents $3\le e\le6$, $B_0,C_0\le Z^{43\tau}$ and $a\le Z^{1+17\tau}$. Equality of exponents follows by comparing the two heights within $O(\tau)$. For fixed cofactors the reduced fractions $q/r$ lie within $Z^{-2+61\tau}$ of $(C_0/B_0)^{1/e}$, with spacing at least $Z^{-2-2\tau}$. This costs only $O(Z^{149\tau})$ including both cofactors.

Hence assume all three legs have large primes. Equal exponents on different legs are settled by the two-block test with any large modulus on the third. If any exponent-one block has weight at least $2000\tau$, choose a larger and smaller exponent $g>e$ from the other legs. Use $p^g$ and omit the $e$-block and this exponent-one block. Since $g\ge e+1$, the decoding loss is again at most $1200\tau$, leaving ample saving.

It remains that the large exponents are globally distinct and every exponent-one block has weight below $2000\tau$. If $k_i$ counts the large powers on leg $i$, then
\[
|k_i m-1|\le2300\tau.
\]
Thus all $k_i$ equal one integer $k$, and each large prime has weight at least $0.9975/k$. The $3k$ distinct exponents, all at least two, have sum at most $18k/0.9975$. This forces $k\le3$.

- $k=1$ forces equal exponents on $b,c$.
- $k=3$ forces exactly $2,\ldots,10$, with each leg's exponent sum 18. Use modulus exponent 10 and the smallest exponent on each other leg, both at most five.
- $k=2$ gives pair sums at most 12. Use the largest exponent $g$. If $g\ge9$, the other two minima are distinct and at most five. If $g=7$, the only troublesome pairing is $(7,2),(3,4),(5,6)$, handled by modulus 6 and omissions 2,3. If $g=8$, minima summing above eight force the other pairs to be $(4,6),(5,7)$ or $(4,7),(5,6)$. The first uses modulus 7 and omissions 4 and the partner of 8, which is at most three. The second uses modulus 8 with omissions 4,6 and $h=2$.

This exhausts the profiles.

For the recording overhead, all retained prime supports fit a single squarefree product, with labels and exponent lists costing $Z^{o(1)}$ uniformly since $\omega\ll\log Z/\log\log Z$ and the sum of exponents is $O(\log Z)$. A separately recorded quotient costs a divisor sum. Dyadic size labels cost polynomially in $\log Z$. Thus the shell count is at most $Z^{2-\tau/2}$ for sufficiently large $Z$. Summing the shells proves the displayed bound. ∎

**Application to the joint windows.** For $N=n+2,\rho=(N-1)/N$, put $A_n=\exp U_n$ as in [R12 L36–51](astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md#L36). In a height shell $Y/2<c\le Y$, failure implies $\operatorname{rad}(abc)<Y^\rho$. Apply the proof with $X=Y^\rho$, so $B=3/\rho\in[3,6]$. Geometric summation gives
\[
O\!\left(A_n^{\,\rho(2-\tau/2)/3}\right)
\]
possible failures, including the surviving last bin. The construction uses the additive relation during decoding. It improves the pair-count exponent for every $n$, including zero. It gives no zero-count theorem.

#### 1.6b Exact three-leg CF identity and deletion law

Use [R12 L194–230](astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md#L194). Write $a=Ax,b=By,c=Cz$ with $x=\operatorname{rad} a,y=\operatorname{rad} b,z=\operatorname{rad} c$ the canonical squarefree tails. Define
\[
d(P;u,v)=
\frac{P-v[Pv^{-1}]_u-u[Pu^{-1}]_v}{uv},
\]
where brackets denote least nonnegative residues, with residue zero modulo one.

When $P/(uv)>2$, this is exactly the next CF digit of the corresponding signed reconstruction. Indeed the preceding convergent denominator is $[Pv^{-1}]_u$, by the determinant-one identity, and the remainder of the next complete quotient gives the other residue. The formula extends integrally to all positive ratios, with $d\ge-1$.

Put $d_A=d(A;y,z),d_B=d(B;x,z),d_C=d(C;x,y)$. Then
\[
\boxed{d_C=d_A+d_B+1.}
\]
Reducing $Ax+By=Cz$ modulo $x,y$ identifies the matching remainders. Modulo $z$ the two remaining residues sum to $z$, since they are complementary nonzero units and $z>1$.

In particular, every archive failure forces the large digits on **both** $b$ and $c$, since $b/D\ge c/(2D)$ for $D=xyz$. The identity still works when the small leg does not meet Legendre's threshold.

For deletions $\alpha\mid A,\beta\mid B,\gamma\mid C$, put $w=\alpha\beta\gamma$. The new sum-leg digit satisfies
\[
\boxed{d'_C\in\{\lfloor d_C/w\rfloor,\ \lfloor d_C/w\rfloor-1\}.}
\]
In detail, if $r,s$ are the two original remainder coefficients and $r',s'$ the new ones, then
\[
\beta\gamma r'=r+kx,\qquad
\alpha\gamma s'=s+jy,\qquad
0\le k,j<w,
\]
and $wd'_C=d_C-k-j$. This proves the claim, including the single carry.

The carry is real. For $7+32761=32768$, the tails are $7,181,2$, and deleting one factor two from $C$ changes the digit from 12 to 5. For $3+125=128$ it changes from 3 to 1.

**Obstruction to the R12 hunch.** Once a parent signed residue and its actual tails are known, every eligible deleted reconstruction is forced by rescaling. Their large digits cannot be charged as independent events. Conversely, requiring the signed congruences at both large legs already forces exact addition for ordered candidate integers with $b\ge c/2$ and $c/D>2$. Indeed $BC\mid a+b-c$, $BC=bc/(yz)>c$, and $|a+b-c|<c$.

#### 1.6c A field separation inequality for (14)

This applies to the literal [Fields L17–47](../../statements_only/statements_only/AbcInequalityFields.lean#L17) and [Relative L25–68](../../statements_only/statements_only/AbcInequalityRelative.lean#L25) conventions.

For a fixed number field $L$ and $x\in L\setminus\{0,1\}$, define a vector $E(x)$ at the three marks $0,1,\infty$. At a finite place use the three contact orders with one level removed from every positive order, weighted by $\log Nv/[L:\mathbb Q]$. At infinity use the usual normalized weights times
\[
\left(\log\frac{T}{|x|},\log\frac{T}{|1-x|},\log T\right),
\qquad T=\max(1,|x|).
\]
Retain the signed middle coordinate. The coordinate sum is $3h(x)-R_L(x)$.

For distinct $x,y$,
\[
\boxed{\|E(x)-E(y)\|_1\ge
h(x)+h(y)-R_L(x)-R_L(y)-2\log2.}
\]

Proof uses the product formula on $x-y$. At finite places the chordal proximity dominates the sum of coordinatewise minima. At infinity the same holds with loss $\log2$. When both moduli are at most one use
\[
|x-y|\le |x||1-y|+|y||1-x|.
\]
When both exceed one invert them. In the remaining case use the triangle inequality around the mark 1. Sum and apply $2\min(s,t)=s+t-|s-t|$.

For a CM point field $L=\mathbb Q(x)$ with involution $\iota$, so $x\ne\iota x$, the archimedean coordinates agree for $x,\iota x$. Thus, defining
\[
A^-=\frac1{2[L:\mathbb Q]}
\sum_{v,i}|(e_{v,i}-1)_+-(e_{\iota v,i}-1)_+|\log Nv,
\]
one has
\[
h(x)\le R_L(x)+A^-+\log2.
\]
Consequently all six field inequalities at index $n$ hold whenever
\[
A^-+\log2\le
\delta_L+\frac{R_L+\delta_L}{n+1}+J_n.
\]
This uses the common sufficient intercept $J_n=2^{(4096(n+1))^{864}}$, $\delta_L=\log|\mathrm{disc}L|/[L:\mathbb Q]$ and $N=n+2$ from [R12 L23–34](astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md#L23) and its ascent. In particular all indices hold when the three finite excess ideals are invariant under conjugation. Arbitrarily large invariant contact orders are allowed.

More generally, for a fixed field, fixed three finite excess ideals and height shell $[H,2H]$, the number of failures of any of the six inequalities at a given $n$ is at most
\[
3^{s}(1+7N)^s,\qquad s=r_1+r_2.
\]
Partition by the largest archimedean coordinate at each place. The other two coordinates have absolute value at most $\log2$. The separation inequality and the minimum intercept $J_n$ give distance greater than $2H/N$ between the retained vectors, which lie in an $\ell^1$ ball of radius $7H$. Apply volume packing.

This leaves unrestricted variation of the finite excess ideals, along with conjugate-asymmetric contacts.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.0 Q3 · Literal BMY normalization and local infima

**CONDITIONAL [implication | unchecked | universal] [trusted_external_import] EV.** Equations (1)–(17) in §§2.0–2.4 form one proposed derivation. The premises newly requiring review are (4), the global chart and lattice realization of (14), and termination for the actual EV codes on every descendant. Numerical verification extends only to the finite checks in §1.0.

Use [BMY:238–288,313–327](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L238). Write
\[
D=[F:\mathbb Q],\quad L=2g-2,\quad c_g=\frac{2g+1}{g-1},
\quad \ell_v=\frac{\log Nv}{D},\quad d_F=\frac{\log|\Delta_F|}{D}.
\]
The arithmetic $\kappa,\delta$ of the statement are divided by $D$ in the absolute calculations below. This makes their stable-extension denominator $[E:\mathbb Q]$.

For all $s\ge0$,
\[
\rho_g(s)=\min_{0\le a\le1}\{L(1-a)+3sa^2\}.
\tag{1}
\]
For $s>0$ the minimizer is $\min(1,L/(6s))$. At zero it is 1. This proves both branches with equality at $3s=g-1$.

Every nodal model allowed by the local definition is semistable in the sense relevant to stabilization. Contract unstable rational tails and two-valent rational chains. A tail removes reciprocal contributions. A chain of lengths $m_1,\ldots,m_h$ gives length $\sum m_i$ by the product formula for its smoothing parameters. Hence
\[
 \frac1{\sum m_i}\le \sum \frac1{m_i}.
\]
This counts all geometric branches after strict henselization. Stabilization commutes with descent and is unique. Therefore the local infimum is attained on the stable model when one exists.
\[
\tau_v=
\begin{cases}
 \rho_g(\sum_q1/m_q),&\text{semistable over }\mathcal O_{F,v},\\
 L,&\text{otherwise}.
\end{cases}
\tag{2}
\]

This has five consequences.

- Good reduction gives $\nu_v=\tau_v=0$.
- A potentially good curve with **no** nodal model over the ground DVR has $\nu_v=\infty,\ \tau_v=L$. Its prime is charged.
- A prime with only separating nodes on the ground stable model is charged at its actual reciprocal thickness price, even if its Jacobian has good reduction.
- No alternative nodal model can drive the infimum to zero at a semistable bad prime.
- The $3g-3$ node ceiling applies to the stable model. Arbitrary semistable models admit additional components.

Writing $M_v=\min(L,3\nu_v)$, one has $\tau_v\le M_v$ and $c_g\tau_v\le4g+2$. At a bad prime $M_v\ge1$, so the two weighted inequalities imply both unweighted inequalities at the **same** tolerance and intercept. Finiteness of the bad support follows from spreading out.

The exact remaining numerical target is consequently
\[
 \frac{\kappa}{D}\le Ld_F+\sum_v\tau_v\ell_v+
 \epsilon\left(d_F+\sum_{\nu_v\ne0}\ell_v\right)+A/D,
\tag{3}
\]
and the analogous bound with $\delta/D,c_gL,c_g\tau_v$. Only the least tolerance $\epsilon=1/(n+1)$ needs proof. For $d=0$ the universal assertion is vacuous.

This agrees with the [previous reduction:337–347](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L337).

#### Ambient comparison. The proposed $(12-m)/13$ scalar inequality is valid

**[theorem | unchecked | universal].**

For $g\ge2,\ m\ge1$, whenever $3/m\le g-1$,
\[
\frac{12-m}{13}\le\frac3m
\quad\Longleftrightarrow\quad
m(12-m)\le39.
\]
The left side of the latter test has maximum 36. In the other branch the only possibilities are
\[
 (g,m)=(2,1),(2,2),(3,1),
\]
with $\rho=5/3,4/3,8/3$, respectively. All pass strictly.

With several positive thicknesses let $M=\sum m_j$. Picking any one node gives
\[
 (12-M)/13\le(12-m_j)/13\le\rho_g(1/m_j)
 \le\rho_g\left(\sum 1/m_j\right).
\]

This pays the local node coefficient wherever the full ambient log-canonical inequality applies with coefficient 1 to $\lambda_2$. It does not prove that the same canonical comparison survives all exceptional subvarieties.

#### The other six conjuncts

The [archive conjunction](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L313-L327) also quantifies over general presentations and frames. The following are paper reductions, including the five universal identities. The existence leaf cites prior formal work.

1. **SectionIdentities.** Flatness and the integral generic fibre give injection on each nonempty affine chart into the function field. The presentation has the correct codimension, so its relations form an lci presentation locally. Adjunction gives precisely the augmented-Jacobian generator. The derivation is nonzero on the generic fibre by separability. Uniqueness follows. Changes of generator are units. The coefficient ranges are already modules. The local criterion glues by uniqueness, and the finite-module and generic-span assertions follow from proper coherence and flat generic base change.
2. **DegreeIdentities.** A transcendental coordinate has nonzero differential and gives a rational basis of its tensor power. An integral independent full-rank frame exists by clearing denominators. Determinant index equals lattice index by the DVR elementary divisors and localization. The displayed integrals equal intrinsic $2/m$-masses off finitely many critical and polar values. On each finite-dimensional section space these masses are positive off zero, continuous, homogeneous and bounded above and below on a Euclidean unit sphere. This also works for $m>2$, where one need not invoke the triangle inequality for a norm. Hadamard bounds the determinant-one infimum away from zero. Product formula cancels a frame change. Scaling the measure by $a$ shifts the degree by $-[E:\mathbb Q]nm\log a/2$, with the sign in line 209. Empty frames give index and empty product 1.
3. **NodeIdentities.** At an ordinary double point, strict étale localization supplies $xy=u\pi^m$, $m>0$, and the unit can be absorbed into one coordinate. Length of the local relative singular scheme determines $m$, independently of uniformizer and étale branch order. Shrinking allows every allowed choice of uniformizer. Properness and generic smoothness leave finitely many singular fibres with finite geometric singular loci. When the Dedekind base is a field the thick locus is empty.
4. **RankEq.** Generic base change, genus invariance and Riemann–Roch for $m\ge2$ give precisely $g$ and $(2m-1)(g-1)$.
5. **FibreIdentities.** The complete-intersection Jacobian derivation cuts out the relative singular scheme. At a geometric singular point of a relative lci curve its unramified singular scheme is equivalent to an ordinary double point. One can eliminate the independent linear equations first. At the remaining plane singularity the partial derivatives span the cotangent space exactly when the quadratic tangent cone is nondegenerate, including characteristic two. Conversely a flat finite-presentation morphism with geometric nodal curve fibres is locally a relative complete intersection, giving Zariski-local presentations of the required shape.
6. **GlobalModel.** The exact existential is already supplied by [Wave11_BMY_GlobalModel_277a_Complete.lean:2821–2826](../../attacks/lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2821). Only the existing declaration is cited here.

The stability clause in line 158 also matters in the reverse direction. The specified global pluriform and its principal nonvanishing locus on every generator chart glue to an actual global section whose nonvanishing locus is the affine open $W$. The affine-open ampleness criterion therefore gives relative ampleness of $\omega$. Conversely powers of an ample dualizing line give the stated affine opens. This identifies the model used in (3) with the stable family.

### 2.1 A proposed relative Higgs theorem for every resolved moduli stratum

**SKETCH [theorem | unchecked | universal].**

This addresses the specific missing estimate in [the Round 1 half-proof:654](astra63_w20_6subagent_quant_threshold_smasher.md#L654).

Let $X$ be smooth projective over characteristic zero, mapping generically into the smooth-curve locus of $\overline M_g$. Work on the normalization of the dominant part of
\[
X\times_{\overline M_g}\overline{\mathcal M}_g .
\]
Its coarse space is $X$, since the induced normalized coarse morphism is finite birational to normal $X$. Allow a generic ineffective stabilizer. Resolve on the coarse space so that the boundary and branch support lie in an SNC divisor $\sum D_i$.

At a generic $D_i$, an étale stack chart has normal parameter $t$ with $z=t^{r_i}$ downstairs, up to a unit. Define $r_i$ using the effective ramification, and let $m_{ij}$ be the thicknesses of the stable family over this chart. Put
\[
s_i=\sum_j m_{ij}^{-1}.
\]
For smooth but stack-branched loci $s_i=0$.

Let $\alpha$ be a movable curve class in the dual-pseudoeffective sense. Put $d_i=\alpha(D_i)$. Write $K=\lambda_2-\lambda_1=\pi_*(c_1(\omega)^2)$, where the last notation denotes cycle pushforward to the base. Put $k=\alpha(K)$.

For rational $0<a_i\le1$, define $x_i=a_i/r_i$. On a generically finite Galois cover $p:Y\to X$ clearing the denominators and carrying the stable family, use the adapted base cotangent $B$ with local basis
\[
 w^{e x_i}d\log w,\quad dy_2,\ldots,dy_b
\]
at index $e$ over $D_i$, ignoring constant factors. At auxiliary branch primes away from the designated boundary use the ordinary pullback of $\Omega_X$. Evaluate degrees on $Y$ by $\alpha(p_*(-))/\deg p$.

Let $b$ be the sum of the positive Harder–Narasimhan degrees of $B$. Equivalently it is the maximum degree of a saturated subsheaf, including zero.

The proposed estimate is
\[
 \boxed{\quad k\le Lb+3\sum_i\frac{s_i a_i^2}{r_i}d_i.\quad}
 \tag{4}
\]

#### A. The local bundle and its exact Chern defect

Over $Y$, at a node write $xy=w^M$, where $M=e m_{ij}/r_i$. The smooth quotient chart is
\[
 x=u^M,\qquad y=v^M,\qquad w=uv,
\]
with stabilizer $\mu_M$.

Put $q=e a_i/r_i$. On the chart use the forms
\[
 u^q d\log u,\qquad v^q d\log v
\]
and the ordinary tangential base forms. They are regular because $q\ge1$. The base normal generator is
\[
 w^q d\log w
 =v^q(u^q d\log u)+u^q(v^q d\log v).
\]

The relative quotient is precisely $(u^q,v^q)\omega$. Its defect has length $q^2$ on the smooth chart, hence degree $q^2/M$ on the quotient. Dividing by the degree $e$ of base change gives
\[
 \frac{q^2}{eM}=\frac{a_i^2}{r_i m_{ij}}.
\]

On the relative smooth locus the construction is the adapted base cotangent plus lifts of relative differentials from the original stack chart. Coordinate changes are legitimate because $q\le e/r_i$. The variation of a chart coordinate pulled back through $t=w^{e/r_i}$ contributes a base derivative divisible by $w^{e/r_i-1}$. This is the reason the ramification index cannot simply be erased. The two displayed node generators agree with this lattice away from the codimension-two node, and the locally free continuation on the quotient chart is its reflexive extension.

Denote this bundle by $V$. Adjoin $\mathcal O$ to get $W=V\oplus\mathcal O$ with the tautological nilpotent Higgs field sending $V$ to the cotangent-valued $\mathcal O$ summand and killing $\mathcal O$. Write $J=c_1(\omega)$. All intersections in the following proof are pushed to the base, evaluated on the lifted movable class, and divided by the total covering degree. Thus
\[
 J^2=k,\qquad
 2\operatorname{ch}_2(W)=k-2P,\qquad
 P=\sum_i s_i a_i^2d_i/r_i.
 \tag{5}
\]
This follows immediately from the exact sequence with relative quotient $I_Z\omega$. The second Chern character pulled wholly from the base pushes to zero.

The following geometric implementation avoids assuming a Bogomolov inequality on a singular arithmetic surface. Over the complement of a base codimension-two set, use the smooth quotient stack just described. Take a projective generically finite scheme cover and a smooth resolution. The orbifold Chern calculation pulls back with the degree of the cover, by the projection formula. The map $V\to\Omega^1$ pulls back by differentiation and is generically injective. Extend its image coherently on a projective compactification and flatten it by modification into a vector bundle mapping to ordinary differentials. Changes over the omitted base codimension-two set make zero contribution to pushed divisor classes. The generic-fibre filtration below can likewise be extended as a flag of subbundles by resolving the graph into its flag bundle. Retain the pulled-back total bundle in doing this. The Chern character of the sum of the graded factors is then exactly (5).

#### B. The generic-fibre argument

Take the Higgs Harder–Narasimhan filtration on the geometric generic fibre, using the projection of the absolute Higgs field to fibre differentials. Denote the ranks, degrees and first Chern classes of the graded factors by $R_j,d'_j,C_j$. Use the original fibre degrees, equivalently divide by the degree of a covering of that fibre. Define
\[
 t_j=\frac{d'_j}{LR_j}.
\]
All $t_j\ge0$, they are decreasing, and $\sum_jR_jt_j=1$. Indeed the underlying bundle on the generic fibre is an extension of the canonical line by a trivial bundle, and is nef.

Every positive initial term maps nontrivially to $\omega$, hence contains the $\mathcal O$ summand by Higgs invariance. The same assertion holds for all larger filtration terms. Consequently the filtration is invariant for the full absolute Higgs field as well. In particular $R_1\ge2$.

There are three estimates needed on the extended bundles.

**First**, each graded term satisfies
\[
 2\operatorname{ch}_2(W_j)\le C_j^2/R_j.
 \tag{6}
\]
Here one can use the ordinary smooth-surface Higgs Bogomolov inequality. To justify its use for the present pairing, flatten the total family after a modification of the base and take moving complete-intersection curves on further modifications of that base. Pull the bundles to resolutions of the resulting surfaces. The generic fibre of each graded factor there is Higgs semistable by openness on the good locus. Semistability is preserved by the generically finite separable fibre covers, by Galois descent of the unique destabilizing term. For a surface with fibre $F_0$, take Higgs HN with respect to $H+mF_0$ for $H$ ample and $m$ large. All factors have equal fibre slope, by fibre semistability, discreteness of slopes and bounded maximal $H$-slope. Apply the surface inequality to these factors. The differences of their normalized first Chern classes are perpendicular to $F_0$, hence have nonpositive square by Hodge index. Summing proves (6). BDPP duality extends the resulting pushed divisor inequality to the movable class. Flattening before taking the curves is important when the curves meet an exceptional centre of an earlier model.

**Second**, Hodge index with the fibre gives
\[
 C_j^2/R_j\le 2t_j(C_jJ)-R_jt_j^2k.
 \tag{7}
\]
Indeed $C_j-R_jt_jJ$ has fibre degree zero.

**Third**, every filtration prefix satisfies
\[
 \left(\sum_{j\le h}C_j\right)J\le k+Lb.
 \tag{8}
\]
The prefix maps into $\omega$ with kernel generically in the pullback of $B\oplus\mathcal O$. Its determinant therefore maps to $\omega$ times an exterior power of that pullback. Losses from zeros are effective. Divisors contracted to nodes have zero intersection with $J$ in the pushed class. To check the kernel estimate, restrict to general multisections of class a multiple of $J+\eta H$, $H$ ample. The relative stable dualizing line is nef. On each generically finite multisection the lifted movable degree of a subsheaf of an exterior power is bounded by the positive HN sum of $B$. This follows by Galois closure and saturation of the pullback HN terms, using the numerical class defined by normalized pushforward. Divide by the multiple and let $\eta\downarrow0$, recovering $Lb$. This step uses no claim that a movable HN filtration coincides with the HN filtration of an arbitrary restriction.

#### C. The numerical elimination, including the rank-two case

For $R_1\ge3$, combine (5)–(8) and Abel summation to get
\[
 k-2P\le 2t_1(k+Lb)-k\sum_jR_jt_j^2.
\]
Since $0<t_1\le1/3$,
\[
 1-2t_1+\sum R_jt_j^2
 \ge1-2t_1+3t_1^2\ge\max(2/3,2t_1).
\]
This gives $k\le Lb+3P$.

The rank-two case is essential. The preceding scalar inequality alone does not suffice for it.

For $R_1=2$, write the first term as $\mathcal O\oplus M$. It contains the distinguished $\mathcal O$ summand and has a line projecting nontrivially to relative differentials. On each test surface $M$ consequently maps nontrivially into the ordinary cotangent bundle. Bogomolov–Sommese vanishing gives $M^2\le0$. In fact if $M^2>0$, positive fibre degree and Riemann–Roch put $M$ in the big cone, a contradiction. The same movable pushing argument applies.

Set $t=t_1,\ s=t_2$, with $s=0$ for an empty tail, and $u=MJ$. Hodge index gives the additional bound $M^2\le4tu-4t^2k$. The first graded term has $2\operatorname{ch}_2=M^2$ exactly. Applying (6)–(8) to the tail only gives
\[
 k-2P\le
 \min(0,4tu-4t^2k)+2s(k+Lb-u)
 -k\sum_{j\ge2}R_jt_j^2 .
\]
The expression on the right has its maximum over $u\in\mathbb R$ at $u=tk$, since $s\le t$. Therefore
\[
 k\left(1-2s(1-t)+\sum_{j\ge2}R_jt_j^2\right)
 \le2sLb+2P.
\]
Now $2t+s\le1$, $s\le t$, and the parentheses are at least
\[
 1-2s+3s^2\ge\max(2/3,2s).
\]
This proves (4) also in rank two. Taking limits permits $a_i=0$.

**Independent review priority 1.** Check the global extension and flattening of the adapted Higgs bundle in A–B. The local length calculation and the rank-two elimination are separate, directly testable pieces of the proposed proof.

#### What needs independent checking in (4)

There are two distinct restrictions in this argument. On the geometric generic fibre use the relative Higgs field. Its positive prefix maps onto a nonzero subsheaf of the dualizing line, so its intersection with the distinguished trivial line has generic rank one. Saturation then contains that entire summand. This makes the prefix invariant for the absolute field and preserves the quotient maps on the test surfaces. Semistability on a finite cover of a general fibre can be checked on its Galois closure. A destabilizing saturated subspace is unique at maximal slope and rank, descends at the generic point, and its saturation agrees with the pulled-back subbundle on the smooth curve. Separability preserves the Higgs inclusion generically.

For the second restriction, a common modification should carry both the flattened family and the flag closure. Test by moving complete intersections on further smooth base models. Use the class defined on any such model by normalized pushforward of divisors, which vanishes on divisors mapping into codimension two. The aim is to push the surface inequalities back as inequalities on divisors before pairing with that class. In (8) the restriction to a multisection is a separate step. One needs the bound on a saturated line in the exterior power after that generically finite base change. The same descent of the maximal HN prefix and the tensor slope theorem give the proposed bound outside exceptional centres. The independent check should verify that the pullbacks used for (5)–(8) are compatible on one model, including the effect of any exceptional loci dominating divisors on the original base. The finite tests of the length and ranks cannot verify those assertions.

#### A proposed common model for (6) and (8)

**SKETCH [implication | unchecked | universal].** The following refinements remove two potential sources of extra divisorial terms. They apply provided the smooth quotient presentation and adapted lattice of A extend over every generic base divisor as stated.

1. Write $B'=B\oplus\mathcal O$. For rank $h$ take the canonical quotient
\[
 \bigwedge^h W\longrightarrow
 \bigwedge^{h-1}\pi^* B'\otimes\omega .
\]
On the complement of the nodes it is the edge map for an extension by one line. The source and target are locally free on the smooth quotient chart, so the map itself extends over the nodes by reflexivity. In coordinates the map on a single relative generator has entries in $(u^q,v^q)$. Its vanishing there creates no pole. Pull this **map** back before resolving the prefix flag. A subbundle prefix projecting to a nonzero relative line now gives a nonzero determinant map to the right side, even on a model where taking a kernel after pullback would not be exact. Over an omitted base set of codimension at least two any pole divisor can be added to the target. Its intersection with $J$ pushes to zero as a divisor of the original base.

2. Resolve the flag on a projective generically finite scheme cover and flatten this resulting family by a projective base modification. Use the main component, strict transform under flattening, with pulled-back bundles, maps and flag. One may make the modified base smooth by further base change. Flatness persists and generic smoothness in characteristic zero gives reduced smooth geometric generic fibres after taking the constituent covers of the original generic curve. Keep the full generic degree if such a fibre splits. The pullback Chern products push back to the originals by the projection formula. Compute on this flat relative curve before pairing with a test class.

3. For example let $\zeta=C_j^2/R_j-2\operatorname{ch}_2(W_j)$. A strongly movable test on the modified base is the pushforward of a general complete-intersection curve on a further smooth model. Base change the flat family to that model and then to the curve. The degree of the pushed divisor against this test equals the integral of $\zeta$ on the resulting surface cycle by proper pushforward and the refined intersection formula for a flat square. Flatness excludes a vertical surface component. Resolution on each dominating component preserves the integral of the pulled-back Chern polynomial. On the general fibre the Higgs field restricts by differentiation. Generic semistability holds on an open containing its generic point, and each component has the same slope after dividing by the fibre covering degree. Apply the surface argument of B to each component. This proves nonnegativity on these tests even when the moving curve on the original base meets the old flattening centre. The same argument works for the square orthogonal to the fibre in (7) and for the rank-two line, whose cotangent map remains nonzero in the fibre direction. Pseudoeffectivity on the flattened base pushes forward under the base modification.

4. For (8) work on a smooth resolution of the same total space with the pulled-back class $J$. The divisor test is a general multiple of $J+\eta H$ as above. It is generically finite over the base. For an arbitrary generically finite map of degree $d'$ to the original base, measure divisors by $\alpha$ on their pushforward divided by $d'$. A dominant Galois closure gives the same value on pullbacks by the projection formula. The maximal destabilizing subspace of the pullback of a vector bundle descends by uniqueness, and away from codimension two a saturated inclusion with locally free quotient pulls back to such an inclusion. Thus any discrepancy of degrees on exceptional divisors over codimension two is invisible to this functional. Applying this to each HN quotient, and then the movable tensor-slope theorem to exterior powers, bounds the degree of a line in $\bigwedge^{h-1} B'$ by $b$. Here the same convention is used at every intermediate base change. Dividing out the multisection multiple and the total degree of the scheme cover gives $Lb$ in the limit, because $J$ has original fibre degree $L$.

This argument requires the flag to pull back as a flag of subbundles. Replacing the total bundle by a new saturation on each test surface would forfeit the equality of Chern products with (5). The remaining audit includes the scheme cover over the normalized stack and the compatibility of all these maps with the original smooth relative chart at a divisor carrying inertia.

### 2.2 Arithmetic extraction of exactly the printed reciprocal weights

**CONDITIONAL [implication | unchecked | universal] using (4) and EV.**

The needed input from the previous Row 18 work is its conormal argument, [§§1.4–1.6:94–183](astra63_w20_effective_subspace_row18_allrank_descent.md#L94). Its zero-discriminant normalized system is readily extended to a variable nonnegative normalized discriminant $d_*$.

For every dominant rational map $f$ with saturated cotangent image $A_f$, and each subset $J$ of the normal indices of that image, the constraint now reads
\[
 \alpha(\det A_f)+\sum_{i\in J}(d_i-n_i)\le d_*.
 \tag{9}
\]
Here $n_i$ is the individual truncated count normalized by the chosen big height. Formula (9) follows from EV on the flattened target diagram of that report. The discriminant is charged once in each constraint. Passing from the minimal field of the target point to the common working field is legitimate because the relative different pays the lost truncated contacts. Compositum with fixed coefficient fields adds a computable constant.

The positive HN prefix of an ordinary logarithmic cotangent in that argument has degree at most $d_*+\sum_{i\in J}n_i$. For $d_*\ge0$, a prefix exceeding the bound would have a strictly negative remaining quotient, whose dual gives a positive-slope algebraically integrable tangent subbundle. Applying (9) to the resulting rational quotient gives a contradiction. If the prefix is the whole bundle, use the identity map directly. Equivalently one uses the Greb–Kebekus–Peternell movable tensor-slope theorem and Campana–Păun's positive-slope foliation theorem as in the cited report.

Apply this assertion to the saturation of any ordinary cotangent subspace along all its normal indices, then subtract $x_i d_i$ there. Galois descent of the unique largest positive HN prefix of the adapted bundle gives
\[
 b\le d_*+\sum_i(n_i-a_i d_i/r_i)_+ .
 \tag{10}
\]
The discriminant occurs exactly once, independently of the dimension or the number of positive HN factors.

Combine (4) and (10), and minimize independently over $a_i\in[0,1]$. For $n_i>0$, write $u=d_i/(r_i n_i)$. The component cost divided by $n_i$ is
\[
 f_s(u)=\min_{0\le a\le1}
     \{L(1-au)_++3sa^2u\}
 =
 \begin{cases}
 L-(L-\rho_g(s))u,&0\le u\le1,\\
 \rho_g(s/u),&u\ge1.
 \end{cases}
 \tag{11}
\]
For $s=0$, take $f_0(u)=L(1-u)_+$. The minimizer for $s>0$ is $\min(1,L/(6s),1/u)$. In all cases $f_s$ is nonnegative, nonincreasing and convex. In the second branch the two pieces are an affine function and $3s/u$, tangent at their switch. At $u=1$ the right derivative is at least the left derivative, also when $3s<g-1$. To see the latter inequality put $z=3s/(g-1)\le1$, and use $1/z+z\ge2$.

Suppose first a prime meets only $D_i$, with order $h$. On the normalized stack chart, a semistable ground-model lift implies $r_i\mid h$, and the stable thicknesses are exactly $m_{ij}h/r_i$. Therefore (11) gives
\[
 f_{s_i}(h/r_i)=\tau_v.
\]
If no ground nodal model exists, then $f_{s_i}(h/r_i)\le L=\tau_v$. This includes potentially good reduction. If a ground smooth model exists, the chart has $s_i=0$ and $r_i\mid h$, hence the contribution is zero.

For many primes assigned to the same divisor, the full height $d_i$ dominates the sum of their orders times normalized log norms. Monotonicity followed by Jensen gives
\[
 n_i f_{s_i}(d_i/(r_i n_i))
 \le \sum_{v\ \mathrm{assigned\ to}\ i}
           f_{s_i}(h_v/r_i)\ell_v
 \le\sum_{v\ \mathrm{assigned\ to}\ i}\tau_v\ell_v .
 \tag{12}
\]
As usual, all quantities in the normalized system include the same height denominator.

**Two details prevent false local comparisons.**

**Stack specialization.** Use the normalization of the dominant pullback stack, retaining divisorial inertia in the smooth interior as well as at the boundary. One may compute this through a framed tricanonical Hilbert atlas and the normalization of its dominant inverse image. Away from intersections of marked divisors the local normalized finite charts are Kummer after étale localization, by tame Abhyankar and purity in characteristic zero. The smoothing equations there are units times powers of the one normal parameter. An additional node could not appear just over a proper subset of the open part of a single divisor, since its smoothing function on the smooth chart has a codimension-one zero locus and all its zeros lie over that divisor. Consequently the ramification and thickness data at its generic point suffice there. A stable ground-model trait whose generic point lies in the original dense open lifts to this normalization by the finite normalization map and the valuative criterion, and then to the étale chart over the strict henselization. This proves the required divisibility, including in the presence of generic automorphisms. Spreading these finite algebraic descriptions out excludes a computable finite set of residue characteristics.

**Crossings.** The inequality obtained by summing reciprocal lengths along the original divisors at a crossing is generally in the wrong direction. A finite subdivision repairs it. On the original SNC model take all primitive integral rays in every cone with coordinate sum at most $T$. Insert these rays by projective toroidal subdivisions and then regularize without removing them. Every contact vector of total order at most $T$ now meets only one boundary component, since its primitive ray was inserted. This statement is independent of the contact unit coefficients. Recompute $r_i,m_{ij}$ on the subdivided model.

At remaining contacts use the crude charge $L\dim X$ per prime for individual counts. Their total mass is at most
\[
 \frac{L\dim X}{T}
 \left(h_{\sum D_i^{\rm old}}+O(1)\right).
 \tag{13}
\]
The original divisor height here is bounded by $Bh_K+O(1)$ on a computable dense open for a fixed $B$ obtained before choosing $T$. The class $K$ is big on each nonconstant interior stratum, either by ampleness of the stable $\kappa$-class or by Torelli, bigness of $\lambda$ and the geometric slope inequality. Choose $T$ to make (13) smaller than any desired fraction of $h_K$. For the small-contact application of Jensen, removing the large contacts from $n_i$ costs at most $L$ per removed count by the positive-part function in (10). Their full divisor heights can remain in $d_i$, in the beneficial direction by monotonicity.

This subdivision is solely a modification of the parameter space. It introduces no arithmetic extension of the point field.

### 2.3 Arithmetic comparison with the actual determinant metrics

**SKETCH [theorem | unchecked | universal].**

Let $h_K,h_\partial$ be algebraic heights of the stable $\kappa$ and full stack boundary classes on the projective coarse compactification, using descending multiples. The proposed one-sided comparisons are
\[
 \boxed{\quad
 \kappa/D\le h_K(x)+C_g,\qquad
 \delta/D\le h_\partial(x)+C_g.
 \quad}
 \tag{14}
\]

The first estimate uses a bounded error, uniformly in the height.

**Finite places.** On the integral framed tricanonical Hilbert atlas, the pushforwards of $\omega,\omega^2$ are vector bundles commuting with base change, by duality and stability. Their determinant quotient is the exact algebraic line for $K$. Choose a descended multiple in characteristic zero. On the schematic closure of the graph of the coarse map, clear the denominators of this isomorphism and its inverse. This bounds the lattice discrepancy by $v(J_g)$ for a single computable integer, even for unbounded thickness above a fixed prime. The graph closure is essential here.

For $\partial$, the relative singular scheme is finite locally at the marked nodes, with module $R/(b)$ at a split local equation $xy=b$. The zeroth Fitting ideal of its pushforward has order the sum of the geometric thicknesses. The product rule for disjoint supports handles several nodes and unramified splitting handles nonsplit ones. Use the descending multiple of its section, include its products with all generators of a sufficiently positive auxiliary line in the presentation of the augmented line, and clear the divisibility identities on the graph. This is exactly the construction in [the earlier moduli report:413–421](astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L413). The finite contribution of the normalized denominator error is bounded by $\log|J_g|$. The archimedean contribution for the boundary presentation is nonnegative.

**Archimedean places.** Section 1.3b gives, in local frames on a stable chart,
\[
 w_1\le C_1\prod_j l_j^{1/2}, \tag{15}
\]
\[
 w_2\ge c_2\prod_j l_j. \tag{16}
\]
Equations (15)–(16) imply $w_1/w_2\le C''$, the exact direction needed because the arithmetic determinant degree subtracts the log norm. The printed measure parameter 2 applies in both degrees and affects only the fixed constants. Full-rank lattice frame changes cancel by the product formula.

These estimates can be made effective. Use finitely many étale algebraic plumbing charts, compact semialgebraic subcharts with interiors covering the compact complex stack modulo its atlas, local algebraic frames, bounded coordinate derivatives and fixed smooth evaluation disks. Enumerate rational radii, derivative bounds and positive lower singular-value bounds. The covering, nonintersection, chart Jacobian and matrix bounds can be certified by real closed field elimination in real and imaginary parts, using algebraic chart inverses on sufficiently small boxes. The collar integration constants are elementary. Compactness and the strict central evaluation inequalities give termination. In particular this is a search for algebraic coordinate estimates, with no need for a decision procedure for transcendental periods.

**Independent review priority 2.** Check uniform effective realization of the compact chart certificate and graph-lattice comparison. The local determinant gain in (16) is the substantive improvement.

### 2.4 Computability and assembly of the proposed whole-file Row 05 proof

The geometric slope inequality on every nonconstant resolved stratum gives
\[
 \partial\le c_gK
 \quad\text{in the pseudoeffective comparison sense}.
 \tag{17}
\]
Indeed on each strongly movable test curve, take stable base change. Resolve $xy=t^m$ crepantly. The Cornalba–Harris–Xiao slope inequality gives $K\ge(4-4/g)\lambda$, while $12\lambda=K+\partial$. Divide by the covering degree and apply BDPP. The resulting coefficient is exactly $(2g+1)/(g-1)$. The [Farkas–Popa correction in ACTIVE_ERRATA:146](ACTIVE_ERRATA.md#L146) is respected.

Here is a terminating search for the error margins required in (3), conditional on the preceding geometric proof.

1. Construct the framed stable Hilbert atlas using Hilbert polynomial $(6g-6)t+1-g$, the tricanonical complete-linear-system condition and the nodal and dualizing conditions. The graph description for the frame action and its relative section modules uses finite equations. Find a projective normal coarse presentation in characteristic zero by enumerating invariant morphisms surjective with geometric fibres the frame orbits. The true proper coarse space factors through it by a finite birational morphism, hence an isomorphism. Search simultaneously for the descended line powers and their equivariant identifications. The finite normalized stack charts can be presented through this atlas, with ordinary normalization, divisorial valuations, étale charts and elimination. Their existence is the usual characteristic-zero stable-moduli and tame quotient theorem.
2. On each positive-dimensional integral subvariety meeting the smooth locus resolve and subdivide as in §2.2. Normalize the geometric linear system by $\alpha(K)=1$. Include the scalar variables $d_*,d_i,n_i$, the finitely many small-order contact masses and a large-order error variable. Bound all divisor variables by effective witnesses to $B_AK\pm A$ having sections. For a hypothetical failure with normalized left side 1, $d_*$ is automatically bounded. Include the contact-volume constraint $\sum_h h n_{ih}\le d_i$ and the large-order mass bound from (13).
3. Enumerate all principal, effective and additive divisor constraints and the conormal constraints (9) over $\overline{\mathbb Q}$. The normalized boxes form a compact product. The scalar argument (4), (10)–(12) proves that the contrary closed inequality with any fixed positive margin is inconsistent, after choosing $T$ sufficiently large. Its coefficients for the finitely many small contacts are rational by (1). Thus a finite inconsistent subsystem exists. Dovetail rational linear feasibility tests or rational Farkas certificates. This avoids trying to compute a movable cone or the HN filtration.
4. For the extracted conormal maps find the finite flattened diagrams and support identities of [Row 18:94–115](astra63_w20_effective_subspace_row18_allrank_descent.md#L94). Compute actual EV presentations over one fixed coefficient field by affine equations, generator differences and homogeneous contact equations. Choose the EV errors sufficiently small after observing the Farkas coefficients. Sum the certified height errors. The constants from excluded characteristics, fixed coefficient extension, graph comparisons and charts are computable.
5. Apply the same section search to $(c_g+\eta)K-\partial$, big by (17), obtaining $h_\partial\le(c_g+\eta)h_K+O(1)$ away from a computable proper support. Remove the images of all exceptional equations, lower-dimensional supports and non-isomorphism loci. Repeat from their integral components meeting the interior. Dimension strictly decreases. At dimension zero bound all heights by finite algebraic coordinates, with (14). This handles all exceptional sets, including ones chosen by an EV solver with a prescribed intercept.
6. The dense-open output for arbitrarily small rational $\eta>0$ is
\[
 (1-\eta)h_K\le Ld_F+\sum_v\tau_v\ell_v+C,
 \qquad h_\partial\le(c_g+\eta)h_K+C'.
\]
Since $\tau_v\le L$, choose $\eta<1/2$ so that
\[
 L\frac{(c_g+1)\eta}{1-\eta}\le \frac1{n+1}.
\]
This pays the errors of **both** weighted inequalities. Use (14), multiply by $D\le d$, take the maximum over the finite induction and round upward. The resulting algorithm is a total recursive $A(g,d,n)$, with the trivial outputs for $g<2$ or $d=0$. The universal frame, field-extension and larger-$\epsilon$ quantifiers are already accounted for.

**Row 05 status.** The argument proposes all four inequalities for every genus at the literal computable intercept, followed by all six auxiliary conjuncts. Its main new assertion (4) differs from the invalid ambient shortcut. Pending independent review of (4)–(8), of the normalized stack trait argument at (12), and of the effective searches producing (14) and the EV codes, it stays in Bucket 2. No closure is entered. In particular the parameter-space covers in §2.1 cannot be substituted for the ground point field in §2.2.

### 2.4a Q3 · Row 24 with a free intercept

**CONDITIONAL [implication | unchecked | universal] [trusted_external_import] TV, EV.** Use a neat Satake component with ample descended multiple $m\lambda$. On resolutions of strata meeting its interior take only the reduced inverse boundary of the original pair. The extended Hodge determinant is the pullback from Satake. By §1.3a,
\[
 K_X+D_X-\tfrac2r\lambda\quad\text{is pseudoeffective}.\tag{18}
\]
The Hodge line is big on each such stratum by its generically finite image in Satake. Consequently all these subvarieties have log general type and the geometric exceptional locus is just the boundary. For $H=m\lambda$ the threshold is exactly $2/(rm)$. The upper test uses the diagonal modular curve $E\mapsto E^r$, with compatible level. On the modular curve
\[
 \lambda_A=r\lambda_E,\qquad
 K_C+D_C=2\lambda_E.
\]
Passing to its normalized image cannot increase this ratio, by logarithmic Riemann–Hurwitz. This gives equality with the lower bound (18) at every fixed neat level.

Thus `TV.open` yields the slope directly, with a free constant. `TV.thi` or EV yields it by a finite-dimensional descending induction with rational section comparisons after adding a small positive multiple of $\lambda$.

The literal target is [HeightConjecture.lean:217–236,279–308](../../statements_only/statements_only/HeightConjecture.lean#L217). Define
\[
 Q_K(S)=\frac{\log|\Delta_K|+\sum_{v\in S}\log Nv}{[K:\mathbb Q]} .
\]
The discriminant occurs once, including for $S=\varnothing$.

For dimension $g>0$ use the principally polarized Zarhin variety $B=(A\times A^\vee)^4$ of dimension $r=8g$. The stable height in the prescribed Euclidean normalization is additive and dual-invariant, so $h_{\rm SI}(B)=8h_{\rm SI}(A)$.

Choose a fixed level, for instance 12, and lift by adjoining the corresponding torsion and fixed coefficients. Its degree is bounded in these parameters. Outside $S$ and the finitely many fixed primes, the extension is unramified by the inertia condition. At a tame place a different exponent $e-1$ and one possible truncated contact cost at most $e$ together, so the normalized coefficient is at most one. The fixed wild primes cost a computable constant using $v(\mathfrak D)\le e-1+e v_{\rm base}(e)$. Transitivity of differents pays the passage from the minimal point field to this common field.

The upper comparison $h_{\rm SI}(B)\le h_\lambda+C_r$ can be made using the semiabelian extension on a projective toroidal compactification. For archimedean upper bounds one only needs a lower bound for the volume norm in a frame. A uniform small complex neighbourhood of the identity in the smooth group family gives it by compactness. For finite lattices use two auxiliary levels 3 and 4, so that every characteristic is invertible for at least one, and compare their determinant lines on a common graph by clearing denominators. The chosen level-12 point maps to both. The usual comparison with an $O_r(\log(2+h_\lambda))$ error would also suffice.

For effectivity, enumerate a fine moduli presentation using a symmetric theta divisor and its tricanonical-in-theta embedding, addition graph and full level structure. Alternatively use a fixed multiple of the canonical symmetric polarization line. These have computable Hilbert polynomials. Enumerate compatible projective compactifications with the semiabelian extensions and open identifications. The semiabelian condition can be certified by finite stratified presentations of torus extensions of abelian schemes, after étale or finite covers of the strata. Toroidal compactification with universal semiabelian family supplies existence. At any divisor, uniqueness of the semiabelian differential lattice identifies the determinant with the canonical Hodge extension used in (18). For the section searches only this identification and bigness are required. The rank and regularity tests, group laws, open identifications and the fixed-level maps admit polynomial certificates. An effective proof of a literal numerical complexity for this search would be a further obligation for the printed intercept.

Consequently the obtained bound is
\[
 h_{\rm SI}(A)\le
 \left(\frac g2+\frac1{2(n+1)}\right)Q_K(S)+C_*(g,n,d)
 \tag{20}
\]
with a computable free $C_*$ by EV. For example the coefficient obtained before dividing by eight is $1/(2/r-2\theta)$. Taking $\theta=1/[16g(g(n+1)+1)]$ leaves room within the displayed slope.

The auxiliary conjuncts can be checked independently of (20).

1. **AllVarietiesOccurInFamilies.** Spreading out gives finitely many bad primes. The archimedean integral in [lines 17–45](../../statements_only/statements_only/HeightConjecture.lean#L17) is the squared integral of the corresponding rational top form by change of variables on the common birational generically étale open. A divisorial pole gives infinite transverse integral. Regular top forms on an abelian variety are the invariant line. A transcendence basis and a finitely generated algebra containing the coefficient give a model of a nonzero invariant generator. Dimension zero uses the empty wedge and a point.
2. **DegreeIsStable.** At a smooth-place valuation ring the archive's `RegularOn` is the image of the exterior power of relative differentials. An essentially finite-type formally smooth test ring is a localization of a smooth neighbourhood, by splitting the localized conormal sequence and taking a Jacobian minor. Its generic-fibre map to the abelian variety extends by properness over the valuation ring's generic-base localization. Finite presentation descends this to the entire generic fibre of a sufficiently small smooth neighbourhood. Apply the Néron property there and restrict back. Conversely the generic DVRs of the vertical components test the Néron lattice, and horizontal regularity is already known. This proves equality with `smoothMultipliers`, including the essentially smooth tests. The semiabelian identity component has the canonical Néron invariant differential lattice, compatible with every subsequent extension. The compositum condition identifies the function field of base change by linear independence and generation. Birational abelian varieties related by this identification are isomorphic up to translation, preserving the forms.
3. **GLB.** For a semistabilizing extension $L$, with multiplier ideal $I$, the value is exactly
\[
 -\frac{\log N I}{[L:\mathbb Q]}-
 \frac1{2[K:\mathbb Q]}
  \sum_{\sigma:K\hookrightarrow\mathbb C}\log\operatorname{archSqNorm}_m(\sigma).
\]
Finite norm scales by extension degree. Changing the invariant form by a scalar cancels by the product formula. Every greater or equal value belongs to `bounds`. Conversely a purported lower eventual value can be tested over the compositum of its witness and the semistabilizing field. Thus `bounds` is the closed upper ray, and the GLB clause holds exactly.
4. **StableNeronHeightWith.** The same scalar inequality implies this conjunct. Choose a semistabilizing first extension and transport arbitrary abstract fields into an algebraic closure with their integer rings and composite function fields. For the smooth proper branch there is also a direct argument for equality of multiplier lattices. Every smooth-place valuation has a centre on the proper model by properness, so a regular model form passes every smooth-place test. Conversely test the vertical generic DVRs of the smooth proper model and use normality. This avoids needing a separate uniqueness proof for arbitrary smooth proper models.
5. **SlopeSharp.** For every fixed $K$, take $A=E_k^g$ with $E_k:y^2=x(x-1)(x-2^k)$. Use the primes above $2(2^k-1)$. Then $Q_K(S)\le(k+1)\log2+d_K$, and $h(j)=6k\log2+O(1)$. The usual elliptic comparison gives $h_{\rm SI}(A)\ge(g/2)k\log2-O_g(\log k)$. This proves every strict subendpoint. For $a<0$, enlarging the finite prime set also suffices. The stronger endpoint obstruction is already proved in [the BIG8 audit:59–74](astra63_w20_lane4_r5_hostile_audit_w20_big8.md#L59).

The subtle localization and field-transport steps are also documented at [BIG8:39–49](astra63_w20_lane4_r5_hostile_audit_w20_big8.md#L39) and [the earlier independent audit:156–164](../../attacks/wave-12/fable_audit_w12_p04_p16_lean_addendum.md#L156).

For $g=0$ the common height is zero and both numerical upper clauses follow.

#### The exact remaining Row 24 obstruction

Put $A_0=\operatorname{ack}(28,g+n+d+5)$. From (20), any violation of the printed assertion must satisfy
\[
 0\le Q_K(S)<2(n+1)(C_*-A_0).
 \tag{21}
\]
There are no violations when the right side is nonpositive. Otherwise (21) bounds the absolute field discriminant and the product of bad prime norms for each fixed tuple. Hermite finiteness and bounded-height searches on the fixed-level Zarhin presentations give a finite candidate reduction. In the EV implementation one must retain the effective moduli-height upper bounds on each descended stratum, also at dimension zero, to enumerate the algebraic points. A sufficient test can overinclude the principally polarized points of dimension $8g$.

There is **no proof here** that the cost or the actual relevant exception heights are bounded by the displayed Ackermann row. Even the finite reduction is a collection of real height comparisons, whose equality cases cannot be reported as algorithmically decided by interval evaluation alone.

### 2.5 Q2 · A single rank-four circuit for quintic zeros and order-ten signs

**CONDITIONAL [implication | unchecked | class] [trusted_external_import] EV.** Adopt §1.2 and write $D=2^{20}(1+\lceil\log_2 B\rceil)$ for the height allowance there denoted by $D_0$. Use $n$ below for the actual recurrence index on a residue and (7) for the local estimate of [Round 1](astra63_w20_6subagent_quant_threshold_smasher.md#L274-L286). Let $w=(1,px^n,qy^n,s(xy)^n)$ and $L=\sum X_i$. Use $S=h(x)+h(y)$. For an exact hit requiring a polynomial in a finite-place unit on a face, use the leading coefficient normalization at that place.

#### The quintic requires only one fixed circuit

For the reverse evaluator, shift five places to remove zero-primary roots and group torsion quotients using unraised roots. The argument in [§1.6, lines 313–332](astra63_w20_6subagent_quant_threshold_smasher.md#L313) leaves four distinct simple dominant roots and one smaller real root. The hard equation is
\[
 a\alpha^n+\bar a\bar\alpha^n+b\beta^n+\bar b\bar\beta^n+c\gamma^n=0 .
\]
The common pair product and $\gamma$ are rational integers. A different pairing would force a torsion quotient. Thus the Galois group embeds into the order-eight pair stabilizer, so again $d\in\{2,4,8\}$.

Set
\[
 x=\beta/\bar\alpha,\quad y=\bar\beta/\bar\alpha,\quad
 (p,q,s)=(b,\bar b,a)/\bar a .
\]
The same $w$ now satisfies $L(w)=-(c/\bar a)(\gamma/\bar\alpha)^n$. Rank at most one is already treated by (7), and equal amplitudes split. Otherwise $x,y$ are independent in the remaining case and $s\ne pq$.

Let $T$ contain the finite supports of the bases and displayed coefficients, including the right-hand side. The preceding determinant estimates, the successive-root discriminant estimate, and $\sum_{\mathfrak p\in\operatorname{supp}z}\log N\mathfrak p\le 2d h(z)$ give
\[
 1+\log|\Delta_K|+\Sigma_T\le D,\qquad
 S\ge 2\log2/d>1/8 .
\]
The lower bound uses that both independent phases have a finite denominator and are units at every infinite place.

**Use only the standard five rational forms $X_0,X_1,X_2,X_3,\sum X_i$.** Their literal list height is zero. At a quintic zero, all five values are $T$-units. Omitting a largest value at every selected place gives independent frames and
\[
 \mathrm{LHS}=\exp[-d(4h(w)+h(w_0:w_1:w_2:w_3:L(w)))]
 \le e^{-5dh(w)} .
\]
This is exactly the weak approximation premise of [EffectiveSubspace.lean:61–68](../../statements_only/statements_only/EffectiveSubspace.lean#L61) at $(r,R,t)=(4,5,0)$.

A returned normal has height at most **6400**. It gives a nonzero four-monomial polynomial in $x^n,y^n$. At any finite place detecting either phase, its maximum-modulus face has ratio rank at most one. More generally, for valuation vector $(a,b)\ne0$, all face differences are multiples of $(b,-a)/\gcd(a,b)$. Apply (7) on that face. All off-face terms decay by at least $e^{-n\log2/d}$. This excludes the normal for $n\ge W^{1000}$, also proving the exact-hit assertion in §1.4.

Accordingly, a cutoff multiplier $C$ for this **single standard circuit** yields
\[
 n<\max\{W^{1000},\,8(C+1)D\}. \tag{2}
\]
There is no recursive normal-height loss.

#### The identical circuit handles the difficult order-ten square

Choose
\[
 u=2\rho\lceil\log_2\rho\rceil,\qquad t=u-1.
\]
Then $S/u\le\delta/4$. Use coordinate frames at finite places and replace the constant coordinate by $L$ at every infinite place. The product is at most
\[
 \exp[-4dh(w)-d\delta n/2+dD]
 \le\exp[-d(4+1/u)h(w)]
\]
for $n\ge W^{1000}$. The same short-normal elimination proves (2) with this precision. A tighter uniform choice is $u=2\lceil(2H)^{1/10}\rceil\lceil\log_2 B\rceil$, since $\rho^9|\gamma|\le H$ and either $|\gamma|\ge\rho/2$ or $\delta\ge\log2$.

**Literal Row 18 comparison.** From [its exact singleBound formula](../../statements_only/statements_only/EffectiveSubspace.lean#L50),
\[
 C=2^{160^{82}(d+1)^7u^6\operatorname{bits}((d+1)u)^7}.
\]
At $u=1,d\le8$, this is below $T_2(640)$. For $u\le2B^2$, use $\operatorname{bits}(9u)\le4u$, giving $C<T_2(650+26\log_2B)<T_2(b^2)$.

Thus the literal restricted Row 18 premise proves both requested slices at the printed constants. In the quintic, $W^{1000}<B^{2^{52}}\ll B^P$, and [skolemExplicit:94–100](../../statements_only/statements_only/SkolemProblem.lean#L94) pays $T_6(570)B^P$, the shift and one full period. Empty classes recur identically. The first witness has weak bound, and periodicity holds for both indices strictly above the printed bound.

**Status.** The triple-certified Row 18 result supplies computable $C(4,5,d,t)$ with the required normal. Its [third-family audit, line 162](opus55_s3_w20_audit_row18_seat5_seat4_hodge.md#L162) does not supply the printed multiplier.

For the quintic take the maximum of just the three computable constants at $d=2,4,8,\ t=0$. A printed failure forces
\[
 B^{P-1}< 2^{26}(C+1)/T_6(570). \tag{3}
\]
Hence **a finite total test for $N=5$**, including the unbounded input-height quantifier. Even $C\le T_6(570)$ suffices immediately. The analogous order-ten test is finite at each fixed $u$. No uniform growth estimate for $C(u)$ is established.

#### Direct fixed EV reduction avoids the general Row 18 descent

**[trusted_external_import | openai/math@0a7d702b | OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct]**, using the *frozen interface:1013–1053* *(pinned Tier-1 external import)*.

Use $\mathbb P^3_{\mathbb Q}$ with its four coordinate planes and $L=0$. These five hyperplanes are SNC, $K+D=\mathcal O(1)$. Use standard projective heights, degree cap eight, intercept zero, and $\epsilon=1/2$ for the quintic or $1/u$ for signs. Choose the single affine patch $w_0=1$.

At a quintic zero the count and discriminant cost at most $D$, hence off the cut $h(w)\le2D$. At a sign violation, the truncated count off coordinate support is bounded by the full finite proximity to $L$. The product formula gives
\[
 N^{(1)}+\mathrm{disc}\le h(w)-\delta n/2+2D.
\]
Thus off the cut $n\le12D/\delta$. For points defined over a subfield, charge the full unnormalized support sum upstairs to cover all underlying primes. The normalized discriminant decreases on descent.

The resulting exceptional polynomial $G(U,V,Z)$ is fixed for each precision. Substitute $Z=\tau UV$, where $\tau=s/(pq)\ne0,1$.

* Generically $G(U,V,\tau UV)\ne0$ as a polynomial. Its identically vanishing specializations have a finite set of $\tau$'s, computable by the coefficient gcd in $\tau$.
* For each such $\tau$ of degree at most eight, call EV once on the **fixed** smooth quadric $w_0w_3=\tau w_1w_2$ over $\mathbb Q(\tau)$. Its toric boundary plus $L=0$ is SNC precisely in the retained unequal-amplitude case. The four lines have combined class $(2,2)$, so the log canonical bundle is $(1,1)$. Use the same height and precision. A homogeneous contact equation is $w_0w_3L$. The proper cut on this surface restricts to a nonzero torus polynomial.

Let $A\ge2$ bound degrees and normalized affine coefficient heights of these finitely many fixed cut polynomials. On substitution of the recurrence coefficients their binary heights are at most $8AD$ and their individual degrees at most $2A$. The finite-place face argument above, with $L_{\rm local}=WA$, excludes all hits for $n\ge(WA)^{1000}$. Indeed the primitive face generator has height $O(D^2)$, the residue norm is at most $B^8$, and the off-face decay costs only $e^{-n\log2/d}$ times $e^{O(AD)}$.

This gives two sufficient numerical tests.

* **Quintic.** one fixed finite family at precision $1/2$. $A\le T_5(570)$ suffices. Otherwise any printed failure requires
  \[
  B^{P-2^{52}}<A^{1000}/T_6(570).
  \]
  This independently gives finite total decision with a computable constant.
* **Order ten.** $A(u)\le T_6(b)$ suffices. More generally compare $(WA(u))^{1000}$ directly to $T_7(b)$. Bounded $u$ gives only finitely many candidate input heights for each fixed precision.

The improvement over [the previous moving quintic cut, §2.4](astra63_w20_6subagent_quant_threshold_smasher.md#L508) is that **the EV problems and their cuts for $N=5$ are independent of the recurrence**, including its coefficient heights.

**Discriminating examples.** Write $A=39+52i,\ B'=25+60i$. The integer sequence $(2\Re A^j-4\Re (B')^j)^2-4224^j$ has ten distinct nonzero roots and value $-3740$ at one. The reduced factor $1+XY-2(X+Y)$ is irreducible. Independently $2\Re((16+63i)^j)+4\Re((56+33i)^j)-256$ has a quintic reverse evaluator and vanishes at one. Its phases are $(-7+24i)/25,(119+120i)/169$ and its $\tau$ is $1/4$. Their unequal coefficients demonstrate why the ambient proper cut $4w_0w_3-w_1w_2$ can swallow the quadric. Neither example violates the printed bounds.

The finite total quintic test is unexecuted. To promote this result one must bound the degrees and heights of the actual finite cuts or their relevant hits. Order ten still needs a uniform comparison as $u$ grows for the unequal-amplitude square.

### 2.6 Q4 · Exact reduction of the Row 18 remainder to scalar-image costs

**CONDITIONAL [implication | unchecked | universal] [trusted_external_import].**

Use [R2 §§1.2–1.4](astra63_w20_effective_subspace_r2_formula15_and_4file_chain.md#L36) and the frozen *EffectiveVojta.lean:1013–1053* *(pinned Tier-1 external import)*.

Write
\[
 u=n+1,\quad \gamma=(ru)^{-1},\quad
 E=1+H+\Delta+\Sigma,\quad B=2^b
\]
with $H$ the list height, $\Delta=\log|\mathrm{disc}K|$, $\Sigma=\sum_T\log Nv$, $d=[K:\mathbb Q]$, $b=P^{3r+70}(d+1)^7u^6(1+\lfloor\log_2((d+1)u)\rfloor)^7$, $P=16(r+R+1)$. Use [the literal premise and normal](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L68). In the cited polynomial lift $k$ is the maximal-slope rank, $m$ the parameter count, $c$ the degree cost, $D,D'$ the dimensions of successive parameter spaces in degrees $N,N+c$, $q$ the dimension after projection and $Z$ its fixed projective image. Equations (1)–(3) for this section are those of §1.4a.

There are three improvements to the common calculation.

**First, the bounded kernel already gives**
\[
 \theta=\frac{k(D'-D)}q
 \le k\frac{mc}{N+1}<\frac{\gamma}{16}.
 \tag{4}
\]
Indeed $q\ge D'$, and R2's estimate
$D'/D\le(1-mc/(N+1))^{-1}$ gives this directly for $N=16mckru$.

The weighted kernel estimate (17) remains valid with the actual weights. Evaluation at $D'$ generic parameter points transports the preimage kernel to a subspace in the direct sum of the $M$'s. Grassmannian properness ensures each generic incidence pattern specializes to one at the actual tuple, with intersections only increasing. The upper slope there is $\mu$. Filtering a subspace of the direct sum by its summands bounds its weighted degree by $\mu$ times its dimension. Subtraction from the unprojected filtered degree gives the greedy lower bound $q(1-\theta)\mu$.

**Second, only one copy of the global projection cost is necessary.**

Let $B_v$ and $B_0$ have the meaning in R2. Put $h=h(x)$ and $h_z=h(z)$. On the selected places the greedy basis gives
\[
 P(z)\ge q(1-\theta)(1+\gamma)h
    +q\sum_{S}^{*}\log\frac{\|z\|_v}{\|x\|_v}
    -q\sum_{S}^{*}B_v.
\]
The middle sum is at least
\[
 h_z-h-\sum_{\bar S}^{*} B_v.
\]
These two errors are over disjoint place sets. Consequently
\[
 P(z)\ge q(1-\theta)(1+\gamma)h
                      +q(h_z-h)-qB_0(1+H).
 \tag{5}
\]
Also $h_z\le h+B_0(1+H)$. This improves the previous $2B_0$ loss without changing any exceptional equation.

**Third, every positive-dimensional fixed-image estimate may be made free of an additive constant, at the price of changing its proper cut.**

More precisely, for any rational $\tau>0,\ q>1$, one can arrange
\[
 P(z)\le(q+\tau)h_z+J(Z)(\Delta+\Sigma)/d.
 \tag{6}
\]
To see this, first construct the finite Farkas certificate with half the slope tolerance. Choose the finite arithmetic diagrams and $\epsilon$'s inside the remaining slack. All presentation, fixed-field discriminant, chart and normalization errors now have an effective common upper bound $A$ independent of the varying tuple.

If some arithmetic weight $\lambda_i>0$, prescribe the intercept on its positive-dimensional Vojta target to be an integer at most $-A/\lambda_i$, using zero for the other intercepts. The prescribed solver explicitly quantifies over every integer. Its proper exceptional set can be enlarged, and its inverse image under the dominant map is still proper. This absorbs the entire fixed additive error.

Alternatively, including the case where all arithmetic weights are zero, start with tolerance $\tau/2$ and remove the bounded-degree points of $Z$ with $h_z\le2A/\tau$. Their set is finite and effectively enumerable by Northcott here, since the lift coordinates are defined over the varying degree-$d$ field. On a positive-dimensional image this is a proper removal. This latter construction alone suffices for (6).

Combining (4)–(6) at $\tau=q\gamma/4$ gives
\[
 \boxed{
 \left(\frac{3\gamma}{4}-(1+\gamma)\theta\right)h
 \le (1+\gamma/4)B_0(1+H)
       +\frac{J(Z)}q\,\frac{\Delta+\Sigma}{d}.}
 \tag{7}
\]
The coefficient of $h$ is strictly greater than $21\gamma/32$ since $\gamma\le1/2$.

The earlier elementary majorants $B_0\le D_0$, $q\le Q$ from [Q2:477–485](astra63_w20_6subagent_quant_threshold_smasher.md#L477) already ensure that the right side of (7) is smaller than $(21\gamma/32)BE$. Thus every possible printed failure is on a descendant cut or has scalar image.

**The scalar case is particularly simple.** If $q=1$, then $D'=1$, the row parameters are constant on the geometric branch, and the $y_j=Y_jx$ have constant projective ratios. Choose a nonzero monomial lift coordinate $z$. The finitely many nonzero projected basis forms are $c_i z$ for algebraic constants $c_i\ne0$. Define
\[
 A_X=h\bigl(1,(c_i^{-1})_i\bigr).
\]
Use the best available nonzero choice of the monomial coordinate $z$.

At each selected place the scalar proximity is $-\log|c_i|_v$, so the sum is at most $A_X$. This simultaneous height is sufficient even when the selected basis varies at every place. Here $\theta=0$, $h_z=0$. Equation (5) becomes
\[
                    \boxed{\gamma h\le B_0(1+H)+A_X.}
 \tag{8}
\]
If the whole array vanishes on the point, the R1 contraction already supplies the required ground-field normal. Rank-drop and zero-coordinate loci are handled on their proper descendants as in R2. A zero-dimensional terminal tuple also has $D'=q=1$ for its nonzero image, so it fits (8).

Consequently, with $A_{\mathrm{sc}}$ the maximum of the finitely many resulting scalar costs and $D_0=P^{r+12}u,\ P=16(r+R+1)$, one sufficient test is
\[
 \boxed{A_{\mathrm{sc}}\le\gamma B-D_0.}
 \tag{9}
\]
Without (9), all printed failures obey the sharper exact residual
\[
 E<\frac{A_{\mathrm{sc}}}{\gamma B-D_0},
 \qquad
 h\le\frac{A_{\mathrm{sc}}}{\gamma-D_0/B}.
 \tag{10}
\]

The strict inequality in the first expression comes from $h>BE$. No discarding of the weak product equality is required.

This moves the uncontrolled arithmetic cost out of every positive-dimensional exit. It can still return through the scalar branches produced by the new exceptional cuts. No numerical bound independent of the actual descendants is supplied for those scalar constants. The remaining test concerns actual scalar heights. A bound on the degree of each positive-dimensional descendant by itself would not imply (9).

#### 2.6a Q4 · Explicit rational-abc reduction for every cubic

For [Row 16](../../statements_only/statements_only/EffectiveRoth.lean#L12-L20) use $e=\deg f,\ u=n+1,\ Y=\log y,\ L=\|f\|_1,\ W=1+\log L$, $\mu=2+1/u$, $M_R=2^{b_R}$, $b_R=2^{64}u^6(\lfloor\log_2(eu)\rfloor+2)^5$. These symbols are local to §§2.6a–d.

**CONDITIONAL [implication | unchecked | universal] [trusted_external_import].**

Use only the threshold assertion of *EffectiveABC.lean:18–28,57–64* *(pinned Tier-1 external import)*. Define
\[
                    U_j=2^{\,2^{\,3\cdot2^{50j}}}.
\]

For every irreducible integer cubic and every $u=n+1$, all printed failures satisfy
\[
 \boxed{
 M_R W\le Y<
 \frac{U_{384000u+1}}{2\mu-82/M_R}.}
 \tag{18}
\]

This makes the entire moving-cubic test primitive recursively bounded at each fixed index without constructing any Vojta exception.

**Proof.** Write
\[
 F(X,Z)=AX^3+BX^2Z+CXZ^2+DZ^3
\]
and let $\Delta_F$ denote its discriminant. Introduce the integral covariants
\[
 H=(B^2-3AC)X^2+(BC-9AD)XZ+(C^2-3BD)Z^2,
 \qquad
 G=F_X H_Z-F_Z H_X.
\]
Direct expansion gives
\[
                    4H^3=G^2+27\Delta_F F^2.
 \tag{19}
\]
Also
\[
 H(t,1)=f'(t)^2-3(3At+B)f(t),\qquad
               |\operatorname{Res}(F,H)|=|\Delta_F|^2.
\]

Reduce $x/y=a/c$ and set $h=\log\max(|a|,c)$, $L=\|f\|_1$, $W=1+\log L$. Under failure,
\[
 h\le Y+W,\quad |F(a,c)|\le12L e^{3h-\mu Y},
 \quad h\ge(\mu Y-\log(12L))/3\ge Y/2.
\]
The last assertion uses integrality and irreducibility.

At the approximated root, $H(\alpha,1)=f'(\alpha)^2$. Since $|\alpha_i|\le L$, $|f'(\alpha_i)|\le3L^3$ for all conjugates, and the discriminant is a nonzero integer, one has
\[
                    |H(\alpha,1)|\ge (81L^{14})^{-1}.
\]
The change in $H$ across the approximation interval is bounded by $40L^3e^{-\mu Y}$. Thus
\[
 |H(a,c)|\ge c^2/(162L^{14}).
\]
Equation (19) and the small $F$ bound also ensure $G(a,c)\ne0$.

For primitive $a,c$, the homogeneous resultant identity implies
$\gcd(F(a,c),H(a,c))\mid\Delta_F^2$. The common divisor of the three terms in (19) therefore is at most $108|\Delta_F|^7$. This uses
$\min(3v_H,2v_F)\le3\min(v_H,v_F)$ prime by prime.

Move signs in (19) to form a primitive positive ABC triple with logarithmic largest entry $\mathfrak H$ and radical logarithm $\mathfrak R$. The elementary bounds
\[
 |\Delta_F|\le54L^4,\quad
 |H(a,c)|\le18L^2e^{2h},\quad
 |G(a,c)|\le216L^3e^{3h}
\]
give
\[
 6h-76W\le\mathfrak H\le6h+11W,\qquad
 \mathfrak R\le8h-\mu Y+17W.
\]
In the radical estimate, charge only $6|\Delta_F FHG|$ before common cancellation.

For $j=384000u+1,\ \eta=64000/j$, these inequalities imply
\[
 \mathfrak H-\mathfrak R-\eta\mathfrak H
 \ge \frac{h}{uj}-98W>0.
\]
Here $Y-h\ge-W$ and the final inequality follows already from $h\ge M_R W/2$. Thus the trusted strict radical lower bound forces $\mathfrak H<U_j$. Finally $2\mu Y\le6h+2\log(12L)\le\mathfrak H+82W$, proving (18).

The enumeration is uniform in cubic coefficients since $W\le Y/M_R$. It covers nonprimitive rational inputs by retaining their original $Y$ throughout.

#### 2.6b The fixed cubic and arbitrary binomial degree

For a primitive binomial $A X^e-B_1$ with positive coefficients and positive real root, use the primitive triple obtained directly from
\[
                 A|a|^e-B_1c^e=F(a,c).
\]
The negative real root is reduced by sign. The common divisor of the two power terms is at most $AB_1$. With $h,Y,W,\mu$ as above, one gets
\[
 \begin{aligned}
 eh-2W&\le\mathfrak H\le eh+W,\\
 \mathfrak R&\le(e+2)h-\mu Y+(2e+3)W,\\
 h&\ge Y/e .
 \end{aligned}
\]
For the second inequality use
$|F(a,c)|\le e2^{e-1}\|f\|_1e^{eh-\mu Y}$. All constants are absorbed uniformly by $M_R$.

Taking $j=64000eu+1,\ \eta=64000/j$ yields
\[
 \mathfrak H-\mathfrak R-\eta\mathfrak H
       \ge h/(uj)-(2e+9)W>0.
\]
Therefore every printed binomial failure has
\[
                    Y<\frac{U_{64000eu+1}}
                             {\mu-(2e+2)/M_R}.
 \tag{20}
\]

For $\beta=\sqrt[3]2$ this can be sharpened again. The [published Voutier measure and its earlier source check](../../attacks/wave-04/webui_audit_w4_05_06_carbon.md#L107) give
\[
 |\beta-a/c|>10^{-102}c^{-v},
 \quad v=24321/10000.
\]
Since the primitive triple from $a^3-2c^3$ has largest entry at least $c^3$, all failures satisfy
\[
 \boxed{
 \frac{\mu Y-102\log10}{v}<\log c<
       \frac{U_{192000u+1}}3,\quad
 M_RW\le Y<
       \frac{vU_{192000u+1}/3+102\log10}{\mu}.}
 \tag{21}
\]

Equivalently, for every $n$ the unconditional large-common-divisor slice is
\[
 \log\gcd(x,y)\ge
           (1-\mu/v)Y+\frac{102}{v}\log10 .
 \tag{22}
\]
Equality is safe by the strict Voutier lower bound. At $n=2$ this recovers exactly the prior $2963/72963$ coefficient. At $n=0,1$ it covers the entire printed region.

There is a small refinement in the last ABC bin. Write $g=\gcd(a^3,2c^3)$ and
\[
 D_*=\frac{2|a|c\,|a^3-2c^3|}
                {\operatorname{rad}(\text{primitive triple})}.
\]
The quotient is an integer. Put $r_0=a/c$, $m_0=\max(r_0^3,2)/g$. Direct substitution shows that the stronger index $j=192000u$ already suffices whenever
\[
 (y/c)^\mu D_*\,m_0^{\,1-1/(3u)}
      \ge 2r_0(r_0^2+r_0\beta+\beta^2).
 \tag{23}
\]
For $u\ge3$, the right side is below 13 in the approximation interval. Thus the extra bin requires both $D_*<13$ and $y/c\le3$. In fact $y/c=3$ is excluded too. For odd $a$, $m_0\ge2$ and $9\cdot2^{8/9}>13$. For even $a$, $D_*\ge4$ by the dyadic valuations. The same dyadic argument excludes $y/c=2$ for even $a$, and odd $a$ with $y/c=2$ requires $D_*=1$.

This leaves a particularly small *arithmetic type* in the final bin, albeit a very large height interval.

#### 2.6c All-index joint test via continued fractions

**[equivalence | unchecked | universal].**

For every fixed polynomial and real root, put
\[
 T_u=M_R(e,u)W,\qquad \mu_u=2+1/u.
\]
For each reduced convergent $a/c$ to $\alpha$, write $t=\log c$. Let $u_0$ be the largest positive integer with $T_{u_0}\le t$, or zero if none exists.

It suffices to test at most two candidates per convergent.

1. If $u_0>0$, test $(a,c)$ at $u_0$.
2. Test the fraction at index $u_0+1$ with denominator
   \[
     y=c\,\left\lceil\frac{\exp T_{u_0+1}}c\right\rceil .
   \]
   If $u_0>0$, this second test can be omitted whenever
   \[
      t\le\left(1-\frac1{(u_0+1)(2u_0+1)}\right)T_{u_0+1}.
   \tag{24}
   \]

**Proof.** Every failing fraction must be a convergent because
\[
 |\alpha-a/c|\le y^{-2-1/u}<1/(2c^2)
\]
at the printed threshold. For each index the smallest admissible positive multiple of $c$ is the only one requiring a test. For $u\le u_0$ this is $c$, and $\mu_u$ decreases with $u$, so only $u_0$ remains.

The elementary polynomial-value estimate gives
\[
 -\log|\alpha-a/c|\le e\log c+3eW .
\]
The literal threshold ratio $T_{u+1}/T_u$ exceeds $10e$ for every $e\ge2,\ u\ge1$, directly from the sixth-power factor in $b_R$. Thus all indices at least $u_0+2$ are impossible, including the $u_0=0$ case.

Finally if
$\mu_{u_0+1}T_{u_0+1}\ge\mu_{u_0}t$, failure of the second test would force failure of the first. Simplifying the ratio of the two $\mu$'s gives (24).

The ceiling is effective because $\exp(T_u)=\exp(M_R)\|f\|_1^{M_R}$ is transcendental. The remaining approximation comparisons are algebraic after raising to integer powers.

Together with (21) this gives a precise finite continued-fraction test for each fixed index of the cubic, with the unreduced transition interval explicitly retained.

#### 2.6d Improved all-degree Roth transfer from the kernel calculation

**CONDITIONAL [implication | unchecked | class] [trusted_external_import].**

There is a smaller lift than the previous $Q_e=2(300eU)^{2e}$ in [Q2:490–494](astra63_w20_6subagent_quant_threshold_smasher.md#L490).

Use the $e$ labelled roots alone as parameters, the two coordinates of the reduced rational point, and rows $X-\beta_iY$. At each infinite place choose a row mapping to the approximated root and any other distinct row. The first positive proximity alone is at least $\mu Y$.

At the printed height, the maximum-slope subspace has dimension two. Indeed, the minimum of the two local scores is $O(e^2W)$ by conjugate separation from the discriminant. For a one-dimensional subspace, the additional first-level score occurs only when the corresponding root row spans that line. Its sum is bounded by $h+\log2+h(\beta_i)$ by the product formula. Thus every line has slope at most $Y+O(e^2W)$, whereas the whole space has slope at least $(1+1/(2u))Y$.

Here one may use $Y_1,Y_2$ equal to the coordinate rows, $m=e,\ k=2,\ c=1$. Put
\[
 \gamma=1/(2u),\quad N=64eu,\quad L_0=N+1.
\]
The greedy filtration bound and kernel proof apply with no precision-index shift. Joint root height satisfies
\[
 h(1,\beta_1,\ldots,\beta_e)\le\sum h(\beta_i)\le\log\|f\|_1
\]
by Mahler measure. The lift cost is at most $(L_0+1)W$. Its dimension satisfies
\[
 q\le2\binom{(64u+1)e+1}{e}\le2(180u)^e.
\]

On each positive-dimensional exit, (7) with $Y$ as the lower-score scale and $h\le Y+W$ yields
\[
 \frac{21\gamma}{32}Y<
       (1+\gamma/4)(64eu+3)W
         +\frac{J(Z)}q\,\widehat\Delta,
 \qquad
 \widehat\Delta\le4e^2W.
 \tag{25}
\]
The normalized splitting-field discriminant estimate follows from the integral root monomial lattice bound in R2, with $D\le e!$.

A uniform sufficient comparison for eliminating all positive-dimensional exits is
\[
 \boxed{9+2\log_2 e+2\log_2u+
                e\log_2(180u)< b_R.}
 \tag{26}
\]
This follows from $J(Z)/q\le(q-1)/2$ and the deliberately loose bound $2^9e^2u^2(180u)^e$ for the resulting coefficient.

When (26) holds, the only remaining images have $q=1$. In this use of the lift, $D'=1$ means that all labelled roots are constant, and $q=1$ means the reduced rational coordinate ratio is constant as well. Thus the descendants are genuinely finite lists of polynomial/root/rational-point tuples, up to the irrelevant integer content of $f$, which only increases its printed threshold.

For degrees outside (26), the sharper sufficient branchwise condition is
\[
 (1+\gamma/4)(64eu+3)+4e^2 J(Z)/q
              \le (21\gamma/32) M_R.
\]
A full-dimensional freely varying parameter image has small jet order and is much cheaper than the dimension-free estimate suggests. Arbitrarily complicated curve descendants remain the obstruction.

The new all-index results cover the family in §1.4 and give finite tests for each cubic index. The pending numerical work includes excluding (21) at $n\ge2$ and bounding the scalar costs in (9), or proving that none of the terminal points is an actual failure. For arbitrary degree outside (26) the branchwise estimate above remains to be shown as well.

### 2.7 Q5 · What the three Vojta interfaces give for Row 29

**CONDITIONAL [implication | unchecked | class] [trusted_external_import] UV.rel, EV.** The formats, fields and height conventions are in §1.5a.

UV's actual order is
\[
\forall(X,D,L,M,b,\eta)\ \exists Z\
\forall(h_{K+D},h_L)\ \forall u>0\ \exists C\
\forall(F,E,P,\sigma,x).
\]
Its exact charges are
\[
\operatorname{cost}(u,F)=[F:\mathbb Q]^u
 \left(1+\frac{\Delta_F}{[F:\mathbb Q]}\right),
\quad
\operatorname{charge}(F,E)=
\frac{\sum_w(e(w/F)-1)\log Nw}{[E:\mathbb Q]}.
\]

Take $F=E$ equal to the actual field of an integral level lift, $b=1,\ u=1$. The charge vanishes and the point-field hypothesis holds automatically. If $E/K$ has relative degree $r$ and ramifies only over $S$ and a fixed set of rational primes, the local different inequality gives
\[
\frac{\Delta_E}{[E:\mathbb Q]}
\le\frac{\Delta_K+\Sigma_S}{e}+\log(r!)+O(1).
\]
This includes wild ramification, by $d_w\le e_w-1+e_wv_v(e_w)$ and $e_w\mid r!$. The normalized truncated contact is at most $\Sigma_S/e+O(1)$ when the lift extends into the interior at the remaining places.

Consequently UV gives the correct polynomial *shape* in $e$ for fixed geometric data. Its $C$ need not have a computable majorant as the format varies. TV uses a bounded point degree, a geometric exception and a positive slope strictly below its threshold. EV computes an exception and intercept for valid finite encodings with a supplied degree ceiling. Neither TV nor EV supplies the missing uniform growth bound for UV.

#### 2.7a Row 29 hypersurfaces and all-subvariety induction

The raw discriminant-complement approach fails before any quantitative question arises. The repair through a level quotient is substantive.

For $n\ge2,\ q\ge3$ use a Fermat suspension to $r>n,\ r\ge\max(5,2q-1)$, $r\equiv-1\bmod q$. The degree-one residue piece of its primitive variation detects projective stabilizers, and multiplication by an added variable detects the original deformation directions. The level-three construction in [the earlier fixed-format argument, lines 1300–1318](astra63_w20_6subagent_closure_pusher_s1_s6.md#L1300) retains the scalar quotient, which is essential for the local `GoodReduction` quantifier.

An alternative integral suspension takes $F+c\sum U_i^q$. For the local scalars $a_v$ choose $I=\prod_{v\notin S}\mathfrak p_v^{v(a_v)}$, an integral ideal $J$ in its class with $NJ\le2^e|\mathrm{disc}K|^{1/2}$, and $(c)=JI^{-1}$. After local scaling the added coefficients are units outside $S,J$ and primes dividing $q$. The normalized extra support is at most $\log(2q)+\Delta_K/(2e)$.

On each level-moduli subvariety, resolve with reduced inverse boundary. The period map is generically immersive, so classical Brunebarbe–Cadorel log-general-type theory supplies bigness. Use UV with $L=K_X+D,\eta=1/2$. Compare to the ample target height by a Kodaira section. Project the arithmetic exception, section zeros and nonisomorphism locus and repeat on each smaller-dimensional component. Zero-dimensional components have fixed height. An interior lift must extend at good primes. Properness of the resolution supplies the needed lift at a DVR. Introducing a boundary over an interior singularity would invalidate this contact calculation.

This gives fixed-format constants. To obtain a small ground representative, use the finite projective stabilizer, integral extension of projectivities between smooth forms, and the split matrix algebra argument of [lines 261–269](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L261). Those steps have polynomial losses in the field degree and linear losses in $T$. Arity zero and one are immediate.

**Residual.** Obtain one recursively bounded height estimate for geometric representatives as $n+q$ varies with polynomial dependence on $e$. A fixed finite list of formats allows hardwiring the finitely many constants. The unbounded list does not.

#### 2.7b Exact residual for higher-dimensional `General`

There is a convenient equivalent formulation that avoids any implicit descent assumption. Require one computable exponent on $a=N+q$ bounding

1. An absolutely irreducible affine hypersurface relation in $n+1$ coordinates, its coefficient heights, and its degree, **together with a field of definition of the birational map** of admissible absolute degree.
2. The number of occupied ground birational forms within each geometric birational class by $\exp((2e)^{c(a)}T)$.

Necessity follows by factoring the printed $\chi$ geometrically, retaining the map over $L$, using polynomial factor-height bounds, and restricting the printed ground list to one geometric class. For sufficiency, multiply the conjugates of the normalized relation over $K$. The product is a nonzero ground polynomial with admissible degree and coefficient heights. The tuple still generates the actual function field over the specified extension. The counting and rigidity argument in §1.5a finishes.

Using a computable birational-group bound would eliminate the second item by the inertia argument and would pay the extension of the birational map from a geometric model. This is where the higher-dimensional geometric recognition step matters.

The earlier [R2 proposal, lines 397–425](astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md#L397) uses Wei–Wu's orbifold general-type result on the Stein fibration and a weighted contact construction. That is a promising way to include families without generically immersive ordinary period maps. Its higher-dimensional effectivity argument also invokes the paper-only `034 cor:smooth-good-model`, as explicitly identified in [the import register, line 142](astra63_w20_trusted_imports_16file_diophantine_bridge_closer.md#L142). The three frozen Vojta declarations do not include that extra theorem. The orbifold presentation and contact construction therefore remain explicit hypotheses here.

Even granting them, the recursive format exponent remains open.

#### 2.7c New Row 17 finite-failure reduction

The [exact Row 17 statement, lines 25–30 and 93–100](../../statements_only/statements_only/EffectiveShafarevich.lean#L25) requires two generators of the **original** curve function field with an irreducible ground relation of degree at most $8g-8$, and the **sum** of absolute coefficient heights at most
\[
A\,T_{17},\qquad
A=\operatorname{ack}(28,g+e+5),\qquad
T_{17}=1+\Sigma_S/e+\Delta_K.
\]

The following construction separates an explicitly small coefficient of $T_{17}$ from an unrestricted additive intercept. This distinction is useful because bounding the latter by the Ackermann amount is unnecessary for a finite failure test.

**Chow-height calculation.** Take the complete $4K_C$ embedding with
\[
N=7(g-1),\qquad D_0=8(g-1).
\]
Its Chow point is stable by the smooth high-degree Chow stability theorem. Use homogeneous $\mathrm{SL}_N$-invariants separating stable orbits, and replace their degrees by a common multiple $\ell$ through powers, with $\ell$ divisible by $N$. This gives a map $I$ with finite fibres on geometric curve classes.

The determinant-corrected Chow line on the stable family is
\[
\left(\langle\omega^4,\omega^4\rangle^{N}
      \otimes(\det\pi_*\omega^4)^{-2D_0}\right)^{\ell/N}.
\]
Using $12\lambda=\kappa_{\rm geom}+\delta$ and
$c_1(\det\pi_*\omega^4)=73\lambda-6\delta$, its class becomes
\[
\boxed{\qquad \frac{\ell}{7}(176\lambda-16\delta).\qquad}
\]
On a resolution of the graph of $I$, $H_I=I^*\mathcal O(1)$ is no larger numerically than this class, since eliminating base divisors subtracts effective divisors. This comparison can be made on moving curves after stable base change. On every positive-dimensional resolved subvariety, $H_I$ is big by finiteness of the invariant map on the interior. Section 1.3a therefore gives
\[
13g\ell(K_X+D)-H_I\ \ge_{\rm psef}0.
\]
Put $a=13g\ell$. Then $2a(K_X+D)-H_I$ is big. A nonzero section of a suitable multiple gives the effective height comparison off a proper locus.

Use EV with big error line $H_I$ and tolerance $1/(4a)$. On the level-three lift of degree bounded by $e\,3^{4g^2}$ over the fixed base, the discriminant and truncated count together are at most $2T_{17}+O_g(1)$. The contact loss in passing from the least field of definition to the lift is bounded by the relative different. Recursing on lower-dimensional exceptions with the **same $a$** gives
\[
\boxed{\quad h_I(C)\le 8a\,T_{17}+B(g,e).\quad}
\]
The geometric slope here is independent of the complexity of the computed exceptional equations.

**Size reserve for recovery.** One can avoid assuming a numerical degree bound for generators of the entire invariant ring. Let
\[
r=\binom{D_0+N-1}{N-1}^{2},\qquad
b_0=N(2D_0)^{N^2-1}.
\]
An affine stable orbit has degree at most $b_0$ by the parametrization from $\mathrm{SL}_N$. Separate two disjoint closed affine orbits by equations of degree at most $b_0$, effective Nullstellensatz and Reynolds projection. A deliberately loose degree ceiling $(2b_0)^{2r+2}$ suffices for the separating invariants. Comparing with zero also prevents a null point. A common factorial multiple for $\ell$ is enough. Taking powers leaves finite ambiguity.

Normalize one invariant coordinate. In the resulting affine fibre the stable locus is a finite union of orbits. Intersect with general affine linear equations of complementary codimension to isolate a point on each occupied orbit. The isolated-root determinant method then gives a small Chow representative with logarithmic height linear in $1+h_I$, and bounded relative degree. Three general disjoint transverse hyperplane sections recovered from the Chow form supply more than $2D_0$ points. Quadrics vanishing on them vanish on the curve by Bézout. Linear algebra recovers the full space of defining quadrics.

The subsequent differential-basis descent and projection of [R2 lines 431–447](astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md#L431) have explicit elementary size reserves. In particular the use of true fourth powers of differentials fixes the scalar for linear trace descent. A projection with independent degree-$(D_0-1)$ monomials gives a birational plane image of degree $D_0$. Normalizing its one relation gives a ground equation, and one must charge all $\binom{D_0+2}{2}$ coefficients.

**Conditional consequence.** Subject to independent checking of this uniform presentation and height accounting, write $T_j(x)$ for $j$ iterations of $x\mapsto2^x$, starting at $x$. The coarse size reserve
\[
A_0(g,e)=T_{15}((100(g+e))^{20})<A
\]
has room for the above operations. The ambient Chow dimension and orbit-degree bound fit the first exponential, the separating degree the second, and the common factorial multiple the fourth. Affine slicing, isolated-root degrees and heights, three hyperplane splitting fields and quadratic recovery fit through the seventh. The remaining descent reserve $2^{1000b^{10}}$ of the cited calculation, with $b$ the maximum of the geometric degree bound and $1000,N,D_0,e$, fits comfortably below the fifteenth.

This targets
\[
m_K(C)\le A_0(g,e)T_{17}+B_0(g,e),
\]
where $m_K(C)$ is the least admissible ground plane coefficient sum. The missing audit is specifically the effective construction of the level and graph presentations for the EV encodings, the Chow slicing bounds, and the explicit scalar descent reserve. No comparison of $B_0$ with Ackermann has been assumed.

Under this bound, any printed failure satisfies
\[
\boxed{\quad T_{17}<\frac{B_0(g,e)}{A-A_0(g,e)}.\quad}
\]
This gives a finite search for each fixed $(g,e)$ once $B_0$ is obtained. Hermite–Minkowski bounds fields, the inequality bounds the supports, and Northcott bounds candidate plane equations using the preliminary estimate. Test geometric integrality, genus, smooth normalization, reduction, and the finite ground isomorphism scheme. Equality of the height sum with the printed bound cannot cause an undecidable logarithmic comparison, since it would express a nonzero rational as a logarithm of an algebraic number.

The fixed-genus UV argument already gives eventual validity in $e$, with an unspecified starting degree. Combining it with the above would leave only finitely many potential counterexamples for each genus, with effective search at each supplied degree. A uniform resolution of all genera still requires new information.

### 2.8 Q6 · Residual sign test in the last band

**CONDITIONAL [implication | unchecked | class] [trusted_external_import] EV and the rational abc threshold.** For $u=n+1,\ N=u+1$ use the archive intercept $\ell_n=\log K_n$, where $K_n=T_3(12n+90)$ is the [literal rational multiplicative constant](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L47). Let $H=\log c, D=\mathrm{rad}(abc)$. For a fixed triple maximize $(1-1/N)(H-\ell_n)$ over indices. The next index overtakes the present one exactly above $U_n=\ell_n+N^2(\ell_{n+1}-\ell_n)$. Thus the selected band $U_{n-1}<H\le U_n$ requires $c^u\le K_n^uD^N$, with the earlier index winning a tie. The [printed constants and multiplier test](astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md#L10-L84) are retained. For $n\ge1$, set $\beta=1-R/H,\ R=\log D,\ M=64000N$. A last-bin failure with $\lceil64000/\beta\rceil=M$ has $1/N<\beta<64000/(M-1)$, hence
\[
 (M-1)u\ell_n<H\le U_n,\qquad
 u(64000u-1)\ell_n<R\le uN(\ell_{n+1}-\ell_n).
\]
The lower endpoints are strict because $H-(N/u)R>\ell_n$ and $H-(N/u)R<H/((M-1)u)$. The improvement in §1.6a counts candidates even in the last band, with no proof of an empty last band. For a solitary index the earlier D1 maximizer test remains distinct.

For fields the precise remaining sign is [R12 (14)](astra63_w20_lane4_r12_abc_relative_lastbin_and_marked_lift.md#L364-L382) on the intrinsic degree and index lists. The condition of §1.6c proves the field comparison for the indicated CM points. There is no control here on the number of asymmetric finite excess ideals across all heights and fields, or on the rational extra term in (14). Those issues prevent promotion.

#### Narrower OA-08 products

Write $t=r^4,\ U=(t^2-t+1)^3,\ V=t^2(t-1)^2,\ z=U/V$, with odd $r\ge5$, $C=t-1,\ F_0=2t-1,\ F_1=t-2$. Use $\Delta(a)=\log|a|-\log\operatorname{rad}|a|$ and $P_{11},P_{16}$ obtained by the indicated deletions in the next references. Their off-cut error at $\eta=1/384$ and prescribed intercept $-5$ is bounded by $C_i e^{-5}r^{17/16}$ after exponentiation.

Use [Q1 L446–457](astra63_w20_6subagent_quant_threshold_smasher.md#L446) and [R11 L31–89](astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md#L31).

**Actual narrow-objective exception.** Take $r=3^{68}, t=r^4,C=t-1$. LTE gives $v_2(C)=6$, $v_{17}(C)\ge2$. Hence
\[
e^{\Delta(r)+\Delta(C)}\ge r\,544/3>r^{17/16}.
\]
Even the actual allocation containing the input and common $C$ fails with unit constant at this point.

**Both reduced products.** At $r=3^{136}$, $v_2(C)=7,\ v_{17}(C)\ge2,\ 5\mid C$. Both $P_{11}$ and $P_{16}$ retain $C,t^2+4,t^4+16$. The overlaps at 5 and 17 give
\[
e^{\Delta(rP_i)}\ge r\,64\cdot5\cdot17^2/3>r^{17/16}.
\]

**Forced EV exception even farther out.** At $r=3^{160}$, $v_2(C)=9,v_5(C)=2,v_{17}(C)\ge1$, giving
\[
e^{\Delta(rP_i)}\ge r\,108800/3.
\]
The four downstairs factors removed for $P_{11}$ each exceed $0.99$ times their leading monomial, directly from $V/U<1/(625\cdot624)$. This improves Q1's $C_{11}<133$ to $C_{11}<85/(.99)^4<89$. Also $C_{16}<88$.

Off the prescribed $-5$ cut, EV `[trusted_external_import]` would imply
\[
e^{\Delta(rP_i)}<89e^{-5}r^{17/16}
<r\,108800/3,
\]
since $r^{1/16}=3^{10}$. Thus **both reduced quotient cuts must contain $z(3^{160})$**. Every corresponding affine integer cut polynomial with powers of its variable stripped has absolute constant coefficient at least $U(3^{160})$, by the rational-root theorem. This is a lower bound on necessary exceptions.

**A joint restriction on actual abc triples.** For the five retained factors
\[
C,\quad F_0,\quad F_1,\quad t^2+4,\quad t^4+16
\]
take the primitive sums $1+C=t,\ 1+F_0=2t,\ 2+F_1=t,\ 4+t^2=t^2+4,\ 16+t^4=t^4+16$. Let $Q_j=c_j/\operatorname{rad}(a_jb_jc_j)$. For every subset of size $s\ge2$, the 11-mark objective gives
\[
\boxed{\prod_{j\in S}Q_j<
r^{1/16}/\operatorname{rad}(r)^{s-1}.}
\]
Indeed each logarithm equals $\Delta(m_j)-\log\operatorname{rad}r$ plus a correction. Only $C$ has a positive correction, $\log(t/(t-1))$, smaller than the magnitude of any other correction. Apply superadditivity and charge $\Delta(r)$ once. In particular off the cut, if $\operatorname{rad}r\ge r^{1/16}$, at most one of these five triples has positive radical deficit.

This last deduction requires the off-cut objective. It is a restriction on five specified primitive sums, with no parametrization of general abc triples. The exceptions in this subsection are lower bounds on the retained search, including the necessary coefficient height of any valid cut in this coordinate.

### 2.9 Q1 · Four distinct root bundles on the full level-seven curve

**SKETCH [theorem | unchecked | class].** Proposed characteristic-zero exclusion. Together with the cyclic proof this excludes four distinct bundles at degree 14. This replaces a full computation of the characteristic-zero common divisors in the six noncollinear cases by a smaller necessary test at good reduction and a separate proof excluding multiplicative reduction. The modular gcds below are for the indicated auxiliary determinants. They are not a factorization of the original 343 by 343 determinants over characteristic zero. No archive import, Lean certification or height comparison is used.

Suppose a relation exists over the complex numbers. Existence with distinct torsion data and nonzero coefficients is constructible over the algebraic numbers, so one exists over a number field. Use the notation of the cyclic proof. Choose an affine basis for the four points, putting them at 0,P,Q,aP+bQ. Up to reordering they have the six types (2,0), (3,0), (1,1), (2,1), (2,2), (3,6). The first, second and fourth exchange basis elements relative to the representatives $(0,2),(0,3),(1,2)$ in §1.1. Exhaustion follows by trying the 24 orders with nonzero basis determinant. The origin changes the frame simultaneously on every column and translates all four shifts. Use $p=524287$. Choose the place above p so that the pairing of P,Q maps to the prescribed primitive root 255704, possible by the cyclotomic conjugates and extension of places. The Miller convention is $-m_P(Q)/m_Q(P)$ with normalized leading terms. Inverting the convention throughout also works. Pass to a finite extension giving good or split multiplicative reduction.

#### Split multiplicative reduction is impossible

Use the Tate curve with period q. The four nonzero columns $V_i$ have divisors $7D_i$ in a common degree-14 bundle, with $D_i$ of degree two and Abel sum $2R_i$. On the covering multiplicative group write each column in the same frame as a scalar times
\[
z^{d_i}\prod_{u\in D_i}\theta(z/u)^7 .
\]
Choose representatives with $|q|<|u|\le1$. The factor of automorphy shows that $d_i$ modulo seven is the component label of $2R_i$ up to a common translation and a common sign. Indeed the quotient for two columns is periodic, so q raised to their exponent difference times the seventh power of the ratio of the products of their zeros is one. The component homomorphism on full seven-torsion surjects onto the cyclic component labels with kernel the seventh roots of unity. In particular there is more than one label.

On the skeleton, the logarithms of the Gauss norms are continuous piecewise affine. At a radius scaled to $|T|=1$, an individually normalized column reduces, up to a scalar, to $T^s P(T)^7$ where P has nonzero constant term and one linear factor per root on this circle. This follows directly from the theta product. With increasing log radius the slope goes from s to $s+7\deg P$. Thus normalized maximal terms can cancel only within equal labels. At each radius a maximal column has a second maximal column with its label. Thus four different labels cannot occur.

For a pair A,B of that label, the ratio A/B has slopes divisible by seven, periodic, of mean zero and total positive variation at most fourteen. At any circle where both have the same norm their reductions can be written with common power of T as $P^7,Q^7$ for polynomials of maximum degree $r\le2$, without a joint zero at zero. For example if the incoming slope difference is $7k>0$ then the extra power $T^k$ in P uses at most the number of A roots on the earlier part of a period, starting at a nonpositive slope. This gives k plus the number of current A roots at most two. For negative differences interchange A,B. All these statements count roots with multiplicity.

There must be a circle with equal norms and nonconstant reduced ratio of this pair. If the norms separate, a boundary has unequal adjacent slopes. If they never separate and the reduction is constant throughout, the two degree-two divisors have exactly the same retractions and unit residues with multiplicity. Their product ratio is a principal unit, which cannot represent a nontrivial seventh root of unity. But $2(R_A-R_B)$ is precisely such a nontrivial kernel point.

For a 2+1+1 distribution of labels the repeated pair must cancel at every circle, impossible. For 3+1 both members of a tied pair in the triple must be maximal when tied, since neither other term can be maximal alone or with the other label alone. Any three-term reduction is a relation of pure seventh powers after removing a monomial and absorbing scalars. There is no nonconstant map from the projective line to the smooth Fermat septic, also in this residue characteristic. This contradicts the nonconstant ratio.

For 2+2 take the preceding circle with A,B tied and nonconstant reduced ratio. The other pair C,D strictly dominates there and cancels. Absorb signs to write $A-B=C-D$. The individually normalized reductions of C,D are the same monomial times R^7. Put $n=\deg R$. The function $U=(A-B)/D$ has norm strictly below one. After normalization its reduction is
\[
U_0=cT^h(P^7-Q^7)/R^7.
\]
The exponent h is the difference of incoming slopes for two columns with different labels. It is nonzero modulo seven and has absolute value at most fourteen, by the variation and mean-zero argument for their ratio. In particular all relevant exponents are small compared with p.

We claim $U_0$ has rational map degree at least five. At a nonzero root of R of order d the numerator vanishes to order at most 7e+2 where e is the common order of P,Q there (their minimum). This follows by cancelling the common factors, since at most one seventh-root factor of the difference can then vanish. If any e<d this gives a pole of order at least five. Otherwise R divides both P,Q. Cancel it, leaving maximum degree $l=r-n\ge1$. The numerator after cancellation has exponent width at least 5l. Indeed its losses at zero and infinity are the contact orders with seventh roots of unity. At either endpoint the two forms have no common zero in their degree-l frame. If both endpoints contribute, the two contact values might be different, so the safe bound in this argument is $7l-2l=5l$. This is sufficient. Multiplication by $T^h$ preserves width and a Laurent polynomial has pole degree at least its width.

Now take the invariant derivative $\delta=z\,d/dz$. The reduction of $\delta U$ divided by the same scalar is $\delta U_0$. It preserves every polar order at zero and infinity and raises every polar order away from them by one, since nonzero orders have absolute value below p. Thus it has degree at least five. The elliptic function
\[
\delta\log(C/D)=\delta U/(1+U)
\]
has at most four simple poles, at roots of $D_C$ and $D_D$. Its normalized reduction on this circle cannot have degree above four. For a direct justification, a generic finite residue value avoids the two ends, denominator holes and ramification. Each inverse image is a distinct simple point of the residual circle, hence lifts by Hensel to a point in the original fibre. Distinct points on one such circle remain distinct on the Tate quotient. This is the contradiction. Consequently any putative noncollinear relation has potentially good reduction at the chosen place.

#### Good reduction and two-torsion

Extend scalars and normalize each parameter and the relation projectively to integral primitive vectors. The seven-torsion remains distinct. The reduction cannot be supported on just one, two, or three columns. Two proportional columns would have the same degree-two bundle. For three columns, pull back by multiplication by seven, which makes the root bundles isomorphic. After scalar absorption a relation gives a morphism from an elliptic curve to the smooth Fermat septic, necessarily constant. Removing common zeros does not change this argument. In particular the four coefficients in the reduction are nonzero.

At each anchor let M be the 343 by 343 bracket from the three remaining odd columns. The complete degree-two pencil of the anchor carries a common projective action of the translations in $E[2]$. In the coordinates x(Z-R) this action is the same for every shift since the translations commute. Over an algebraic closure use a common parameter frame putting the Klein four group at $t\mapsto-t$ and $t\mapsto 1/t$. This chart exists on every smooth fibre in characteristic different from two. On binary degree six use the natural action twisted by determinant to the power -3. The tensor cube has an invariant subspace of dimension 85. It is spanned by
\[
e_I-e_{6-I},\qquad I\in\{0,\ldots,6\}^3,\quad \sum I\ \text{odd},\quad I<6-I
\]
in lexicographic order. Both generators act by signed permutations. The matrix commutes with them in this frame. To check this, translations commute projectively with inversion and the lifts commute linearly since otherwise they would exchange its unequal eigenspaces. A lift of either pencil generator with square one acts on odd coordinates with three eigenvalues of each sign. Indeed the entire degree-14 space splits into the two degree-seven eigenspaces of the unramified double quotient, each of dimension seven. The even space is the seventh symmetric power of the degree-two pencil with four of each sign, up to a common scalar. Equivalently, identify the common even anchor space and translate by the shifts of order seven. The chosen lifts of two- and seven-torsion commute, as the scalar commutator has order dividing both. The determinant of the six translated odd columns therefore acquires sign -1 for either generator and the product of the three brackets also acquires sign -1. This proves the claimed symmetry, with scalar choices for individual columns immaterial. The matrix on invariants is formed by subtracting the reversed column at each selected index.

If the triple of parameters has trivial stabilizer, the projection of its Segre-Veronese evaluation vector to these invariants is nonzero. Indeed four distinct points of the product have independent evaluations in multidegree (6,6,6), by multiplying at most three separating linear forms and padding degrees. The group average of this kernel vector is still in the kernel. Hence the restricted determinant vanishes.

If there is a common nonidentity stabilizer, all three columns are eigenvectors of one translation. All their odd parts are nonzero, as in the cyclic argument. Since the odd parts sum to zero with nonzero coefficients, they must belong to the same eigenspace. The anchor is in that space too. All ratios descend to the quotient by this two-torsion point. Each $D_i$ is a single orbit, so downstairs the four columns have zero divisors seven times four points in one degree-seven system. Differences of these points are seven-torsion and their pullbacks are the original bundle differences, preserving noncollinearity and the configuration up to basis choice.

The degree-seven test can be made entirely in the residue field. At the anchor the four columns are $1,m_P,m_Q,m_{aP+bQ}$. For each choice of three rows among $x,Y,x^2,xY,x^3,x^2Y$ compute the three-column determinant and take its product over $Q+jP,\ j=0,\ldots,6$, at fixed pairing. This is a polynomial of u-degree at most 14 times (21 minus the sum of the three row weights), with weights 2 through 7. For the bound, normalized $m_R$ has weight seven. It is integral at multiplicative fibres by the same theta formula as in the cyclic proof. For example at a generic unit z the order of $m_R$ is zero, and on the nodal normalization the indicated Weierstrass basis with 1 is independent by pole orders. At infinity use the homogeneous scaling by $u^{-2}$ on the invariant differential coordinate weights, without translating x. One can arrange this with the displayed Tate coordinates. The product over the seven points is single-valued because the other choices at fixed pairing are exactly this orbit. These arguments work over the residue field by the Tate series with p different from two and seven. Interpolation using 180 samples, with extras past the degree bound, and removal of the six cusps gives gcd one for all six configurations. The descent might change the primitive pairing. This poses no problem if the degree-seven test is made for all primitive pairings, as detailed below.

#### Normalization of the 85-dimensional determinant

Let L be the linear substitution on the two parameters to the common Klein four frame. Put $K_R=m_R(Z)m_{-R}(Z-R)$, constant and nonzero by divisors. Use the Tate normal form and discriminant Delta from the cyclic argument. For an unsigned triple R,S,T use
\[
G=\det M_{\rm inv}(L)\left(\frac{\Delta^2}
 {(\det L)^{21}(K_R K_S K_T)^2}\right)^{85}.
\]
The formula is invariant under choices of the adapted frame. To see the determinant law, use the following pairing. A transformation of two parameters acts on degree six by its sixth symmetric power with determinant twist -3, which preserves a nondegenerate symmetric apolar pairing. The induced tensor operator on invariants also preserves that pairing whenever the frame change normalizes the Klein four group. Its determinant squared is therefore one. The scalar contribution to each entry is $(\det L)^{21}$, since the three brackets contribute three and the six symmetric powers contribute eighteen. This also shows descent over a nonsplit two-torsion frame. More intrinsically one can compose the bracket with the inverse apolar pairing on the invariant subspace and normalize its determinant by the fixed frame constant. No determinant sign choice is needed. Shifting one input to its negative has no effect.

The weight is $(78+24-84)\cdot85=1530$, using weight fourteen for each $K_R$. Consequently G has u-degree at most 3060 if regular away from infinity. It is a section on the ordered level curve, rather than a single-valued polynomial on the u-line. To check regularity at any cusp, use the unit-frame Fourier series $F_0,F_1$ of the cyclic proof, replacing $F_1$ by $q^{1/4}F_1$. This is precisely a Klein four frame by the effects of $z\mapsto-z$ and $z\mapsto q^{1/2}z$. For a point of label i the coefficient in odd row r has order at least $i(7-i)/7+r^2/28$, independent of the parameter monomial. The order of $K_R$ is $i(7-i)/7$, by the leading coefficient of $m_R$ at R using the theta formula. The order 13/4 from the six rows, the cost 21/4 from det L, and the order two from $\Delta^2$ cancel. The restricted determinant is regular. At smooth fibres a local Klein four frame has unit determinant, since the three nonidentity involutions stay distinct and are étale. Auxiliary choices at the finite samples therefore do not omit nonsplit or ramified parameter charts.

The verifier repeats the degree-seven calculation with Q replaced by jQ for every $j=1,\ldots,6$. It checks 36 unit gcds, so it includes the changed pairing after the two-isogeny.

#### Two anchors, traces and elimination at good reduction

Write $F_{ab}(j)$ for G at $P,Q+jP,aP+b(Q+jP)$. Exchanging the last two shifts or replacing any with its negative preserves G, up to a nonzero constant which is irrelevant for a common zero. For the first two rows below the same starting family is reindexed along the orbit. The table gives the two tests per type.

| Type | First | Second | Second anchor |
|---|---|---|---|
| (1,1) | $F_{11}(0)$ | $F_{11}(1)$ | P, after reindexing both arguments by one |
| (2,0) | $F_{20}(0)$ | $F_{20}(2)$ | 2P, after reindexing both arguments by two |
| (2,1) | $F_{21}(0)$ | $F_{21}(-1)$ | P |
| (3,0) | $F_{30}(0)$ | $F_{20}(-1)$ | P |
| (3,6) | $F_{36}(0)$ | $F_{11}(-2)$ | P |
| (2,2) | $F_{22}(0)$ | $F_{32}(-1)$ | P |

For clarity, in the first two rows use the ordered pair of anchors in the reverse order. At the first row take the actual four-set $0,P,Q+P,Q+2P$ with variable Q. At the second use $0,P,2P,Q+2P$. In each the translated triple at the nonzero anchor gives the expression at zero in the table. At (3,6) the two shifts apart from -P at the second anchor are $Q-P,2P-Q$, hence $Q-P,Q-2P$ after a sign change.

For each u the seven choices of Q of prescribed pairing give distinct $x_j=x(Q+jP)$. Opposites would violate independence. For either expression F let
\[
s_i=\sum_{j=0}^6 x_j^i F(j),\qquad 0\le i\le12
\]
using the shift in the table in addition to j. These are polynomials in u of degree at most $3060+4i$. The sum descends under the seven choices and the weight bound above adds at most four per x factor, since x is integral at multiplicative fibres away from the origin. At width one an independent point cannot be the identity. At width seven its multiplicative coordinate may be a nontrivial root of unity or may approach the node, both of which give bounded x. In fact the code interpolates the first seven of these moments from 3090 points and checks ten others. It obtains the remaining six by the monic polynomial with roots $x_j$. Its coefficient of $X^k$ has degree at most $4(7-k)$, so 30 sample points suffice, and all additional moment identities at the ten test points are checked. The lower-degree and moment tests are checks on the formulas. The universal interpolation bound comes from regularity and weight.

Let A and B be the two expressions. Compute the determinants of the 7 by 7 Hankel matrices with entries
\[
s_{i+j}(A)+v s_{i+j}(B),\quad 0\le i,j\le6,\qquad v=0,17.
\]
They equal the square of the Vandermonde in the $x_j$ times the product of $A(j)+v B(j)$ over j. A common zero in a smooth fibre forces both determinants to vanish. A reindexing of the second expression alone would be invalid, so the two use the same seven $x_j$. The degree bound is 7 times 3060 plus 4 times 42, or 21588. The verifier uses geometric multipoint evaluation and interpolation at 21595 distinct points, checking the bound and all reconstructed values. It strips only the six known cusps, re-evaluating the stripped polynomial times the recorded factors at three more points. This removal is justified for actual relations by the separate multiplicative reduction proof.

**EXACT-COMPUTED [theorem | unchecked | finite_test].** The cusp order columns below are infinity, 0, 1, 234818, 365820, 447944. Both orders at infinity and all degrees count homogeneous multiplicity. The last column gives the degree after stripping, before the gcd.

| Type | v | Cusp orders | Degree |
|---|---|---|---|
| 11 | 0 | 4644 2539 3356 903 772 1400 | 7974 |
| 11 | 17 | 2962 1404 1691 903 772 1400 | 12456 |
| 20 | 0 | 3513 2458 2317 1421 1273 1708 | 8898 |
| 20 | 17 | 1724 1306 1433 1421 1273 1708 | 12723 |
| 21 | 0 | 4186 3571 2721 903 772 1400 | 8035 |
| 21 | 17 | 3048 2674 1970 903 772 1400 | 10821 |
| 30 | 0 | 2458 2317 3513 1421 1273 1708 | 8898 |
| 30 | 17 | 2049 1708 1839 1421 1273 1708 | 11590 |
| 36 | 0 | 4702 3155 4256 903 772 1400 | 6400 |
| 36 | 17 | 3416 1619 2052 903 772 1400 | 11426 |
| 22 | 0 | 4933 3828 4011 513 864 1039 | 6400 |
| 22 | 17 | 3863 2841 2721 513 864 1039 | 9747 |

Five gcds equal one. For type 11 the gcd is $(u^2-u+1)^{56}$. At both roots the seven $x_j$ split simply in the prime field. Lagrange evaluation of the first seven moments against the six-factor product omitting the chosen $x_j$ isolates its value times a unit. For the simultaneous zeros of the two expressions only $(u,Q)=(69493,(15628,347996))$ and $(454795,(224184,462347))$ remain, with Q in the completed-square model and orientation checked by the pairing. For the actual four-set in the first row the variable Q at this point is the shifted one, as recorded below.

#### Midpoint and indexing

At a surviving zero of $F_{11}(0)$,$F_{11}(1)$, the actual parallelogram is $0,P,Q+P,Q+2P$. Translate its midpoint to zero. The positions are now $\pm R,\pm S$ with $R=(2P+Q)/2$, $S=Q/2$. The equivalent formula for the unshifted parallelogram 0,P,Q,P+Q is $R=(P+Q)/2$, $S=(P-Q)/2$. The verifier uses the latter formula with Q replaced by Q+P, respectively (131921,58675) and (404097,354565).

In the eight even coordinates, each unsigned pair gives two points on a binary septic curve. For the two curves form the eight-column determinant with four arguments of each, divided by the four-argument Vandermondes as in the cyclic proof. The resulting 225 by 225 matrix acts on two symmetric pairs. At an equal pair of actual parameters the divided determinant uses its tangent as second column, by taking the diagonal value of the divided difference. Therefore a nontrivial relation remaining after merging equal variables forces singularity there too. If both merged coefficients vanish, the two pairs cancel separately in the even part. Their odd parts then give a dependent pair. This is tested with two arguments on each odd curve, dividing by the two brackets. Any alternating linear combination of the four-row minors gives a necessary 49 by 49 singularity test. The implementation contracts the complementary row pairs with weights 1,...,15. Both tests have full rank on each remaining fibre, using the correctly indexed shifts as indicated in the final receipt.

#### 2.9a Full odd-bracket support on the smooth component

**EXACT-COMPUTED [theorem | unchecked | finite_test] with [implication | unchecked | class] for the support interpretation.** The following argument computes the reduced common zero set of the original four translated 343 by 343 odd brackets on the smooth fixed-pairing component in characteristic 524287. It supplements the characteristic-zero exclusion of actual relations. A characteristic-zero common divisor of extraneous bracket zeros specializing to a cusp is not ruled out by the good-reduction argument for actual relations.

##### Why the original determinant detects dependence exactly

Allow arbitrary three maps to six-space with binary septic entries. The determinant of the bracket matrix vanishes on dependent triples by evaluation. This is a hypersurface of total degree 2058 in the coefficients. Indeed take the projective bundle of lines in the sum of the three pulled-back degree minus seven line bundles on the product of three projective lines. Its dual tautological system maps it birationally to the join of three rational normal septics in disjoint coordinate spaces, since all three nonzero components uniquely recover their parameters and relative scales. The image has dimension five and degree 343, by the fifth power of the tautological class, equivalently the coefficient of the product of the three hyperplane classes in the inverse total Chern class. The six equations are six hyperplanes meeting this join. The irreducible Chow hypersurface has degree 343 in each of the six hyperplanes. The bracket determinant has precisely that total degree and is nonzero, as seen by taking the three curves with entries the two pure seventh powers supported on separate pairs of rows. The elementary two-row bracket quotient then has invertible anti-diagonal coefficient matrix. This proves equality up to scalar, including after specialization to the odd maps.

##### The missing two-torsion factors

On the smooth locus the reduced zero set of the original determinant is the zero set of G times H. Here G is the invariant block from the main proof, and H is the product of three fixed-point tests described below. Singular invariant block implies singular full matrix. Conversely a dependent triple with trivial stabilizer is seen by the invariant block. If a column is unused, vary its parameter freely to arrange trivial stabilizer. Otherwise the three nonzero odd columns in a fixed triple have to be in the same eigenspace of a nonidentity two-torsion translation, since their dependence has nonzero coefficients.

Fix its point T and write phi for the two-isogeny with kernel generated by T. The fixed parameters on the pencil at R have zero divisors
\[
 [R+U]+[R+U+T],\qquad 2U=T.
\]
The two choices modulo T give the two different eigenlines. Order-seven translations commute with the lift of T, so a common eigenvalue means the same choice U for all three parameters. Divide the corresponding seventh powers by the similarly chosen section at the anchor. The ratios descend, with divisors seven times the difference of the points phi(R)+phi(U) and phi(U). After translating by phi(U), which is of order two, inversion is still inversion. The anchor section was even, so the odd rank test downstairs is exactly the determinant of the three odd rows $Y,xY,x^2Y$ of the normalized degree-seven Miller columns for the three shifted points on the quotient. Conversely dependence of these odd columns pulls back to dependence upstairs. Both choices of U give the same test up to units. Multiply the three tests over the three nonidentity T to obtain H.

For $Y^2=X^3+A X^2+B X$ after centering $X=x-r$ at a two-torsion abscissa r, use
\[
 x'=X+B/X,\quad Y'=Y(1-B/X^2),\qquad
 (Y')^2=(x'+A)((x')^2-4B).
\]
All three nonzero seven-torsion shifts avoid the kernel. Each determinant has weight 21-15=6. It is regular at multiplicative cusps by the degree-seven argument on the isogenous curve. The normalized differential pulls back to the original differential, so no scaling pole occurs. One can also see that the displayed quotient is minimal at a multiplicative cusp. In the limiting cubic with one double root, either B vanishes and A is a unit, or $A^2=4B$ with B a unit, and in both cases the displayed quotient has a node. Thus H has weight 18, adding 36 to the u-degree bound. This is an equality of supports and no multiplicity formula is required.

##### Finite result

Run `q1support.py` after the main level calculation with its checkpoints. The additional data consist of H at the original 3100 samples and GH at 35 further ones. The trace bounds become $3096+4i$ and the two Hankel degree bounds 21840. The same tests now yield unit residual gcd for (2,0), (3,0), (2,1), (2,2), (3,6). In the parallelogram type the residual gcd in the generator chart is exactly
\[
 (u^2-u+1)^{56}(u^6-5u^5+24u^4-33u^3+14u^2-u+1).
\]
The exponent is for the two univariate Hankel determinants. It is not assigned to the original geometric divisor. To recover common roots on the same sheet, let P(X) be the product over $X-x_j$ and let $m_i$ be the first seven moments of one expression. The polynomial with coefficient of X^t equal to
\[
 \sum_{i=0}^{6-t} [X^{i+t+1}]P\, m_i
\]
evaluates at $x_j$ to the expression there times $P'(x_j)$. Compute the gcd in X of P and both such polynomials separately modulo the quadratic and the sextic. Both give a monic linear polynomial $X+h(u)$, respectively with h listed in increasing order of exponent as
\[
 (475144,382761),\qquad
 (134615,521331,357904,308093,192449,326551).
\]
The coefficient rings can be products of fields. Every division in the verifier explicitly checks its inverse, so splitting irreducibility is unnecessary. The two factors are squarefree, avoid every cusp and give $j=0$ and $j=54000$ respectively by direct c4^3/Delta substitution. The x-coordinate specifies Q with prescribed pairing, and as in the main proof the actual parallelogram uses Q+P. Its four anchors give just the two distinct unsigned triples, each twice. This proves exactly eight geometric marked points of common odd-bracket support on this smooth component. The six extra points arise from allowing a fixed triple. They do not survive the degree-seven test for an actual four-term relation. No lifting of this support or of the exponent 56 is asserted.

#### 2.9b Exact scope of the proposed elliptic conclusion

**CONDITIONAL [implication | unchecked | class].** Assume the chart, cusp and descent arguments just given. At good reduction every relation specializes with all four coefficients active. Trivial stabilizers at the anchors require the common invariant zeros and hence the two midpoint tests. A nontrivial stabilizer would contradict the degree-seven gcd calculation. Potentially multiplicative reduction was treated independently by the Tate argument. Together with §1.1e this excludes four-distinct degree-14 elliptic relations in characteristic zero without any Vojta premise.

For $2+1+1$ move the repeated bundle to the anchor. Subtract the reflected relation under inversion. The two anchored columns cancel, leaving four nonzero terms with labels $R,S,-R,-S$. If $S\ne\pm R$ this is already the four-distinct case, with no need for a birationality test on the reflected tuple. If $S=-R$ the previous [opposite-bundle and conjugacy calculation](carbon_w20_ultrab_seat9_fourterm_m28_x7_and_polyval_ams.md#L58-L69) is still needed. The other patterns retain the [earlier two-pair reduction](astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md#L212-L222) and [Round 1 §1.4](astra63_w20_6subagent_quant_threshold_smasher.md#L228-L255). Conditional on those paper steps and the new proof, the elliptic nonpositive-defect degree is at least **21** since it is divisible by seven. These arguments leave higher degrees and the arithmetic height bound open.

**Limits.** The full noncollinear characteristic-zero common divisor with multiplicities is uncomputed. In particular the exponent 56 is a property of an auxiliary modular gcd. The Tate proof treats actual relations. It cannot rule out specialization to a cusp for every extraneous bracket zero. Independent review should first check the tied-circle pole count, descent of the normalized invariant through nonsplit frames, and preservation of shifted sheet indices in the midpoint equations.

## 3. HUNCHES & UNEXPLORED BRIDGES

**HUNCH [conjecture | unchecked | class].** The next direct test of (4) should start with a family whose positive prefix has rank two, a genuinely ramified stack divisor and a moving surface through an exceptional centre. Compare the degree of the saturated exterior line before and after flag flattening. Equality in the genus-two family of §4.2 leaves little room for a nonzero correction.

**HUNCH [conjecture | unchecked | class].** For order ten a sufficient refinement would control proximity of the independent phase orbit to the unequal bilinear graph simultaneously at all conjugate infinite places. With $|\gamma|\le\rho^{1-\eta}$ for fixed $\eta>0$, one can already take a fixed precision $u\ge2/\eta$ by $2S\le\log\rho$. The hard limit has $|\gamma|/\rho\to1$.

**HALF-PROOF [conjecture | unchecked | class].** Use (G) of §1.5b on the suspended hypersurface variation and look for finitely many effective sections of $s\mathcal G-H$, with $H$ the desired moduli height. A recursive preselection of these sections on strata would give a conductor coefficient independent of the arithmetic degree ceiling. The missing steps are to present the unipotent extensions and establish the required bigness and height comparisons effectively on all strata. The numerical intercept would still need its own bound.

**HUNCH [conjecture | unchecked | class].** Try applying the two-block rational reconstruction repeatedly with one retained modulus. The new information would have to involve a genuine change of the additive constraint, since the simple deletion operation is deterministic up to one carry. The analogous field problem asks for control of the distribution of asymmetric excess ideals.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### 4.1 Q3–Q5 · Independent audit of the five Bridge A obstructions

**BARRIER [implication | independent_audit | class].** Compare the [launch sheet](fable52_w21_pro_fleet_replan_alpha_lock_launch_sheet.md#L230-L233), [five objections](carbon_w20_paid3_common_theory_duality_and_bridge_a.md#L58-L82) and [earlier crossing check](astra63_w20_trusted_imports_closer2_r2_fueter_szpiro_torsion_lean.md#L338-L369). All five objections apply to the stated shortcuts. The replacement arguments in §2 have separate hypotheses.

| Test | Independent check | Consequence for the replacement |
|---|---|---|
| O1, exceptional curve | On a smooth level space the stack identities give $\lambda_2=13\lambda_1-\partial$ and $\kappa=(12\lambda_2-\partial)/13$. On a resolved curve the log canonical degree is intrinsic. At $c_V=\deg_V\kappa/\deg_V(K_V+D_V)\ge12/13$ even the first $m=4$ costs $c_V>3/4=\rho_g(1/4)$, and the right side only decreases. | Use all-stratum (4) and the support-by-support inequalities (9). The scalar calculation in §2.0 alone pays no such descendant. |
| O2, archimedean boundary | At a single plumbing node the independent double-pole functional forces a factor $\log(1/|t|)$ in the quadratic determinant. This violates direct replacement by a continuous Weil metric. | Section 1.3b bounds the quotient in the required direction. A uniform, effective search for the constants still requires review. |
| O3, stack and coarse | In genus three subtract the divisorial hyperelliptic ramification $9\lambda_1-\partial_0-3\partial_1$ from $13\lambda_1-\partial_0-\partial_1$ on pullback of the coarse log canonical class. The result is $4\lambda_1+2\partial_1$. Boundary ramification already cancels logarithmically. | Preserve $r_i$ even over smooth curves in the normalized stack pullback. The proposed estimate uses $q=e a_i/r_i$ and trait divisibility. |
| O4, Hodge positivity | For $g\ge2$ the toroidal to Satake map contracts the positive-dimensional rank-one extension fibres, finite quotients of $B^\vee$ on appropriate levels. Pullback of the Hodge class has degree zero on curves there, contradicting ampleness. | Use an ample descended multiple on Satake for TV.open. On a resolution a generically finite map to Satake suffices for bigness on every interior stratum for TV.thi and EV. |
| O5, uniformity | TV.open and TV.thi only promise an existential intercept. Prescribing an integer in EV moves its exceptional set. | Section 2.4 proposes an explicit terminating search for Row 05. Row 24 demands an actual numerical comparison with the indicated Ackermann function. The search gives no such estimate. |

At a potentially good prime without ground nodal reduction the actual insertion of $L$ into the infimum gives $\nu_v=\top,\tau_v=L$. The bad-prime charge therefore survives. At semistable crossings the unrestricted additive correction fails. For $g=2$ the columns $(1,5),(5,1)$ have $F=5/18$ each. At contact $(1,1)$ the sum vector $(6,6)$ has $F=1$, a deficit of $4/9$. For $(1,100),(100,1)$ the two prices sum to $200/303$ against $196/101$. Section 1.3 repairs the scalar interpolation with extra rays. Section 2.2 instead separates small contacts and charges large ones to the tolerance. Neither operation validates the original fan.

### 4.2 Q3 · Explicit counterexample to the universal $\lambda_2$ threshold

**REFUTED [counterexample | unchecked | class].**

The genus-two family
\[
 C_t:y^2=(x^3-1)(x^3-t^6)
\]
already breaks this shortcut. Its parameters with singular stable fibres are $0,\infty,\mu_6$. The two end fibres have one separating node each of thickness one. Each of the other six fibres has three nodes of thickness two.

Thus
\[
 \deg\partial_0=36,\quad\deg\partial_1=2,\quad
 \deg\lambda_1=4,\quad\deg K=10,\quad\deg\lambda_2=14.
\]
One obtains these either by $10\lambda_1=\partial_0+2\partial_1$ and $12\lambda_1=K+\partial$ or by the explicit frames in [the family audit:194–196](fable52_bedrock_audit_284fe84_bmy_all_eps_abc_and_census.md#L194).

The log canonical degree of the parameter line is $8-2=6$. Therefore on its normalized image the $\lambda_2$ slope is at most
\[
 \boxed{\frac6{14}=\frac37<\frac12=\frac1{2g-2}.}
\]
Pullback to any fixed neat Jacobian level ramifies only over the marked parameters. Both the logarithmic degree and $\lambda_2$ degree multiply by the covering degree. Any further quotient to the normalized image can only decrease the slope by logarithmic Riemann–Hurwitz.

The curve is outside the non-general-type exception on neat level by the Hodge argument. Thus it is a genuine tested subvariety of the proposed pair.

This refutes the $\lambda_2$ threshold shortcut at the precise kill criterion of [L-D01:88](fable52_w21_pro_fleet_replan_alpha_lock_launch_sheet.md#L88). The geometric $K$ slope of the same family is $6/10$, and its weighted geometric inequality is exact.
\[
 -4+2(5/3)+6(16/9)=10 .
\]
This is also an exact equality case for the intended replacement.

#### A level lift alone does not recover reciprocal prices

At genus two, one nonseparating semistable node of thickness 5 has $\tau=3/5$. At a tame prime away from 3, full Jacobian level 3 has inertia order 3 on the local Picard–Lefschetz transvection for this thickness. Even before counting the new truncated hit, the normalized $L$-weighted different is $2(1-1/3)=4/3>3/5$.

Changing level $N$ gives unipotent inertia order $N/\gcd(N,m)$ in this model. For every fixed nontrivial level, arbitrarily large coprime thicknesses give a nonvanishing different cost against $3/m\to0$. Choosing a level dividing the particular thickness cannot be justified by a simultaneous bounded set of moduli presentations with unchanged constants for every input.

The finite subdivision in §2.2 avoids this issue.

### 4.3 Q5 · Failure of a raw parameter space and of computability by combination

**BARRIER [counterexample | unchecked | class].**

1. **Raw discriminant complement.** For any $q\ge3$, the family
   \[
   (X+tY)^q+Y^q+\sum_{i\ge3}X_i^q
   \]
   lies in one smooth projective orbit. It has fixed discriminant under the shear and unbounded raw coefficient heights. Its projective orbit curve has normalization $\mathbb P^1$ with only the limiting point at infinity on the discriminant. The logarithmic canonical degree is $-1$. More generally every smooth form in at least two variables lies on such a nonconstant unipotent orbit, since its projective stabilizer is finite. The geometric exceptional union fills the interior. Direct TV on that parameter space cannot bound the required quotient height.

2. **Coarse moduli without stack or level control.** The plane-cubic coarse $j$-line already has only one boundary point at infinity. Its naive compactified pair has negative logarithmic canonical degree. Ramified stabilizer points carry essential arithmetic information.

3. **Recursive gluing.** The [active erratum at line 151](ACTIVE_ERRATA.md#L151) applies exactly. A computable $B(a,e)$ bounded in $e$ for every $a$ can encode halting time through $2^{t^2}$ once machine $a$ halts by step $e$. No ordinary computable exponent follows. Even observing no violations at the moving exponent $e$ is insufficient, since a spike below $e$ can still exceed every recursive format exponent.

4. **Row 29 does not supply the printed Row 17 price.** Factoring its ground relation can give a geometric plane curve after an extension. The coefficient degree, the tuple's field, the coefficient normalization and the Ackermann comparison all require additional arguments.

For precision, let $t_a$ be the first halting step of machine $a$ and define $B(a,e)=1$ if no halt occurs within $e$ steps, $B(a,e)=2^{t_a^2}$ otherwise. This is a total computable function bounded at each fixed $a$, hence it also admits a noneffective bound $C(a,u)e^u$ for every $u>0$. If a computable $G(a)$ satisfied $B(a,e)\le(2e)^{G(a)}$, taking $e=t_a$ would bound every finite $t_a$ by a recursive function of $a$, since $\log_2(2t)\le t$ for integral $t\ge1$. This decides halting. The example rules out this formal inference from the two growth assertions. It does not demonstrate such behaviour for actual moduli heights.

### 4.4 Q1, Q2, Q4 and Q6 · What the finite tests rule out

* **[counterexample | independent_audit | finite_test]** In the cyclic configuration with fourth point $4P$, only the first anchor yields full rank in the translated sample. Four independent full-rank tests cannot be assumed.
* **[counterexample | independent_audit | instance]** Section 2.5 gives an actual quintic hit on an entire quadric contained in a proper ambient cut. A second call on each swallowed quadric is necessary in that argument. Equal amplitudes also miss the unequal example. The earlier fixed-period cutoff remains refuted by [the exact order-four witness](astra63_w20_6subagent_quant_threshold_smasher.md#L709-L718).
* **[implication | unchecked | class]** Shrinking the additive constant on the positive-dimensional images in §2.6 removes no obligation at dimension zero. In particular the value $2.4321$ alone exceeds $7/3$ by $2963/30000$ at $n=2$. No unrestricted printed comparison follows from that measure.
* **[counterexample | independent_audit | instance]** The digit $12$ goes to $5$ after a deletion by two, whereas $3$ goes to $1$. This rules out rounding without a carry. The valuations at $3^{68},3^{136},3^{160}$ in §2.8 also rule out dropping the narrow cuts. They give no counterexample to abc itself.

## 5. DO-NOT-REDO & KILL CRITERIA

| Seat | Decision rule |
|---|---|
| Q1 | IF a chart determinant vanishes THEN retain the missing chart, test the Veronese kernel and restore the even equation. IF two shifts are antipodal THEN do not count that anchor as an independent exclusion. |
| Q2 | IF an ambient cut vanishes identically on a quadric THEN invoke the proper-cut theorem on that surface. IF a phase is powered by a period THEN retain the original heights before estimating exact hits. |
| Q3 | IF a geometric proof drops inertia, uses ordinary canonical degree on a proper stratum, or pays every contact by the old fan THEN test O1–O3 and the $4/9$ example. IF using (6) or (8) THEN track pushforwards through the same alteration. |
| Q4 | IF the EV intercept is prescribed THEN price the resulting terminal points. IF a rational fraction is reduced THEN keep the original denominator threshold and the first admissible multiple. |
| Q5 | IF the exponent is chosen after fixing the format THEN exhibit a single recursive choice before claiming Row 29. IF a geometric relation is found THEN price the field defining its birational map. |
| Q6 | IF deleting excess powers THEN use the carry identity. IF bounding a census THEN state the height ceiling. IF dropping an OA-08 cut THEN test the valuation examples. |

### Proposed ACTIVE_ERRATA rows

The [tracked register](ACTIVE_ERRATA.md#L145-L157) is unchanged. The following rows are for the coordinator, including qualifications to existing rows.

| Key | Affected inference | Correction and scope |
|---|---|---|
| `quant_r2_higgs` | Bridge A and the ambient threshold argument | The genus-two family in §4.2 forces a slope at most $3/7<1/2$ for $\lambda_2$ but has equality in the intended weighted bound. Use the all-stratum test (4). Its proof remains under review. |
| `quant_r2_contact` | Paid 3 O2–O5 and unrestricted crossing | The archimedean ratio has the favorable one-sided bound (§1.3b). Retain inertia and use Satake for ampleness. The $4/9$ obstruction survives on the unsubdivided fan. Computability and the printed Row 24 intercept are separate tests. |
| `quant_r2_shaf` | Direct TV on equations and combining EV with UV | Unipotent orbits fill the naive exception. The bounded halting-time construction in §4.3 rules out deriving a recursive format exponent from the two quantifier orders alone. |
| `quant_r2_sk` | Treating all order-ten squares as split or all ambient exceptions as proper after substitution | The unequal square and the quintic zero in §2.5 both meet the swallowed quadric at $\tau=1/4$. Keep the second EV cut. |
| `quant_r2_scalar` | Row 18 removal of an additive constant | Costs survive on scalar images. Check (9) of §2.6. A finite cubic window also does not settle every printed index. |
| `quant_r2_abc` | R12 deleted-digit heuristic and narrowed OA-08 objectives | The new digit is a floor or one less. Both reduced cuts must retain $z(3^{160})$ under the indicated prescribed estimate. |
| `quant_r2_odd` | Four translated odd determinants | The cyclic $4P$ sample has three antipodal degeneracies. Use the full divided determinant of §1.1d including equal parameters. A unit gcd of those tests with the normalized cyclic divisor excludes both cyclic types subject to the chart proof. |
| `quant_r2_level` | Reading the ordered level-seven computation as characteristic-zero support | Include all three fixed-point determinants. The eight smooth points and Hankel multiplicity 56 apply at the test prime only. The proposed characteristic-zero exclusion of actual relations also requires the Tate argument and the corrected $Q+P$ indexing in §2.9. |
| `quant_r2_floor` | Rational degree 35 and elliptic degree 14 | The proposed floors 36 and 21 retain the earlier signature and opposite-bundle reductions. The short degree-13 argument of §1.1c′ avoids the deformation kernel. Review the final quartic pole bounds independently. |

### EE Feedback

1. The focused instant query for BMY and Shafarevich completed in 42.4 seconds and located the earlier genus-two correction.
2. The full multi-row query hit the pack deadline. The focused index returned older row 113 ahead of the current corrections. Prefer live rows 145–157 and exact-name reports when the index reports staleness.

The two Markdown digests use UTF-8 with both Markdown digest slots set to 64 zeros, retaining the raw verifier digest.

```yaml
completion_record:
  proved: "[theorem | independent_audit | finite_test] 90619 finite checks, 131 of 131 changes rejected, 41 archive members equal. [theorem | unchecked | class] Proposed rational two-active floor 36, cyclic divisor degree 2892, all-contact scalar fan, higher-weight Griffiths slope, dimension-sensitive jet weight, all-degree Padé slice and bounded abc census saving. [implication | unchecked | class] Split-block Szpiro and Count with trusted_external_import sharp higher abc."
  open_assumptions: "[implication | unchecked | universal] Proposed Row 05 from trusted_external_import EV needs independent review of (4) through (8), stack specialization, effective lattice and chart comparisons and recursive EV codes. Elliptic floor 21 needs the Tate, determinant and inherited reductions. Row 29 needs recursive format dependence and effective general-type contact and descent. Other printed bounds remain open."
  hunches: "Test the rank-two moving surface at a ramified divisor. Extend the Hodge slope to higher period weights. Retain a common modulus in the two-block abc count."
  refuted: "Universal lambda-two shortcut on the genus-two family, zero-loss original fan, uniform exponent from EV and UV quantifiers alone, independence of deleted digits and dropping the two narrower cuts."
  do_not_redo: "IF pricing a level lift THEN account for the different. IF an ambient cut contains a quadric THEN recompute on the quadric. IF a descendant is scalar THEN price its actual point height."
  gate_c_delta: "0/6 new anchors and 0/41 new files. Accepted Gate C remains 1/6 and 3/41. Strict Gate D remains 0/6 and 0/41."
  research_leverage: "HIGH — an all-strata reciprocal inequality gives an explicit candidate route through all four weighted and unweighted bounds. The naive slope shortcut is excluded."
  audit_needed: "Review the degree-35 index descent and last disc, the Tate tie, the invariant block, adapted Higgs extension, surface restriction, multisection determinants, chart effectivity, quintic cuts, scalar-image costs, block descent and abc encoding."
  next_attack: "Check the common model for the pushed Bogomolov estimate (6) and the prefix inequality (8) in the presence of divisorial inertia."
  deliverables_sha256:
    report: "attacks/wave-20/astra63_w20_6subagent_quant_smasher_r2_bmy_shafarevich.md 8f14c6018e74c816342920267fc6687524242bc485189e407d22661d5f85ecfe"
    verifier: "attacks/checks/astra63_w20_6subagent_quant_smasher_r2_bmy_shafarevich_check.py 7f34109ac573e312315cfd86bee1b134767872e61e336013808d072ff9cbeeb0"
    inbox: "wiki/inbox/20261213-061500_astra63-w20_6subagent-quant-smasher-r2_a605.md 22ff3a88ed49931aa2995669c76c1898f3c333f5da71b3dc3c2c3546433ae8fd"
```
