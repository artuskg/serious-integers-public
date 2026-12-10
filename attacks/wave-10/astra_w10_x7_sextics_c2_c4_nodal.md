# Rational sextics on the Fermat septic

**Every integral nonplanar rational sextic on the Fermat septic, if one exists, has trivial monomial stabilizer.** The double-transposition exclusion settles all remaining nontrivial groups. With trivial stabilizer, all four arithmetic genera \(1,2,3,4\) remain open. A new nodal equation excludes an entire projective family and gives a necessary test for each of the six coordinate pencils of every candidate.

The base revision is `1799bf84789901a6f9e4a1bbb54ec3ccda32ffb2`. Work over \(\overline{\mathbf Q}\) on \(X=\{x_0^7+x_1^7+x_2^7+x_3^7=0\}\), except in the reduction argument. Write \(p_a\) for the arithmetic genus and \(f_i\) for the four sections on the normalization. The quintic geometric exclusion is unconditional. Its Lean realization reaches the incidence contradiction and leaves the geometric construction of the incidence data open.

## 1. Both lifts of the double transposition

The pinned Wronskian theorem gives 24 simple, pairwise disjoint coordinate zeros and a nonzero three-power Wronskian at every point where the sections are units. The universal ODE gives \(R_0=R_1=R_2=R_3\) after arbitrary constant rescalings of the individual sections. At degree \(n\) the coefficient of \(R_i/(-7)\) on four monomials of exponents \(a_j\), with \(\sum a_j=n+3\), is
\[
 w_i=a_i\bigl[(a_i-1)(a_i-2)-5s_i(a_i-1)+15s_i(s_i-1)-28\sum_{j\ne i}a_j(a_j-1)\bigr],\qquad s_i=\sum_{j\ne i}a_j.
\]
The three differences have 19 coefficients each. [ODE and necessity](webui_audit_w10_03_04_carbon.md#L92-L98) · [Coefficient implementation](../checks/astra_w10_x7_sextics_c2_c4_nodal_check.py#L29-L56)

The monomial stabilizer acts faithfully on the normalization. A projectivity fixing a nonplanar integral curve pointwise is scalar. A nontrivial diagonal kernel would have an element of order seven preserving a set of six distinct coordinate zeros, whereas a source transformation of order seven has only two fixed points. A compatible group therefore embeds in \(S_4\). Its diagonal seventh-root twists can be removed by averaging their cocycle in \((\mu_7)^4/\mu_7\), since its order divides 24. Every nonidentity Möbius involution is conjugate to \(t\mapsto-t\). At a fixed point the coordinates in each switched pair are units, because neither pair may vanish together.

Make the normalized quartet \(F(t),F(-t),H(t),H(-t)\), recording the original projective signs in the coefficients of the seventh-power relation. Set \(F(0)=H(0)=1\), \(a=F'(0)\), \(c=H'(0)\), \(b=[t^2]F\), and \(v=[t^2]H\). The Wronskian at zero of \(F^7,F(-t)^7,H^7\) is
\[
 196a\Delta,\qquad \Delta=b+3a^2-v-3c^2 .
\]
Exchanging the pairs also gives \(c\ne0\). In the positive lift the even parts of the two normalized seventh powers agree, since their constant terms agree. This forces \(\Delta=0\), a contradiction. The negative lift is treated below. Exchanging the source fixed points does not require another chart. [Kernel-checked Wronskian identity](../lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean#L265-L269)

Temporarily scale the source to \(F_1=1\), where subscripts denote coefficients. Reflection gives \(R_1,R_3\) coefficients equal to \((-1)^{n+3}\) times those of \(R_0,R_2\). At even \(n\) both absolute rows must vanish. At odd \(n\) their difference must vanish. Degrees \(0,0,1,2,2,3\) solve \(F_3,H_3,H_4,F_5,H_5,H_6\) with constant pivots \(6,6,-24,60,60,-120\).

Restore the first squared slope \(A=a^2\) by homogeneity and write \(B=c^2\). Now choose the source scaling so that \(\Delta=1\). The final variables are \(x=B,\ b,\ q=A-B,\ d=F_4\), giving \(A=x+q\) and \(H_2=b+3q-1\). In the even-degree rows first divide by the corresponding nonzero slope. A term \(u^{2m}b^iv^jd^\ell g^k\) of the unit-slope computation then acquires the factor \(A^{\lfloor(n+3)/2\rfloor-m-i-j-2\ell-3k}\), with \(u^{2m}\) replaced by \(B^m\) and \(g=F_6\). The first primitive degree-four row solves for \(g\) with constant pivot \(-1710\). This sequence uses no division by a variable pivot. [Jet elimination and weights](../checks/astra_w10_x7_sextics_c2_c4_nodal_check.py#L59-L102)

Assign weights \(1,1,1,2\) to \(x,b,q,d\). Take the remaining primitive integer rows and their monomial multiples through weight eight, additionally bounding the \(x,b,d\) weight by seven. The matrix of coefficients has **294 rows, 270 columns and rank 270 modulo 1009**. The constant monomial is a column. A nonzero maximal minor in this finite field is nonzero over the integers. A common zero in characteristic zero would give a kernel vector with constant entry one. A separate integral Bézout identity uses eleven rows and has a positive 485-digit constant. Lean verifies that identity over every characteristic-zero field. [Macaulay matrix](../checks/astra_w10_x7_sextics_c2_c4_nodal_check.py#L164-L203) · [Double-transposition certificate](../lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean#L1078-L1087)

## 2. Other group actions

A faithful \(C_4\) generator is conjugate to \(t\mapsto it\) or its inverse. Its square is a double transposition. Each nonidentity element of the transitive \(V_4\) is also a double transposition. Its source generators can be put in the form \(-t,\lambda/t\), with \(\lambda\ne0\) removable by scaling. Restriction to one involution treats every simultaneous projective character. It also covers fixed branches with distinct images.

For an independent \(C_4\) certificate, write the orbit as \(\eta^j F(i^j t)\), \(\eta^4=1\). The positive square lift excludes \(\eta=\pm1\). For \(\eta=\pm i\) the Fermat relation selects residue one or three of \(F^7\) modulo four. Residue one gives \(F_1=0\) and violates immersion. In the direct ODE calculation normalize \(F=1+t+bt^2+ct^3+dt^4+et^5+gt^6\). Rotation imposes \([t^n]R_0=0\) unless \(n+3\equiv0\bmod4\). Rows \(0,2,3\) solve \(c,e,g\) with pivots \(6,60,120\), starting with \(c=-6b-5\). Rows \(4,6,7\) give three polynomials in \(b,d\). Eliminating \(d\) between the first and each of the other two gives primitive positive-leading polynomials of degrees 6 and 7. Their larger-degree-first Sylvester determinant is **62 modulo 101**, with both degrees preserved. [Cyclic resultants](../checks/astra_w10_x7_sextics_c2_c4_nodal_check.py#L206-L250) · [Normalized ODE implications](../lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean#L1129-L1158)

For \(C_3\) the fixed coordinate has only exponents \(0,3,6\), since either other exponent class forces a multiple zero at a source fixed point. The checker recovers degrees 11 and 14 and determinant **55 modulo 101**. This also excludes \(S_3\). For a single transposition write the coordinates as \(F,F(-t),U,V\), with even fixed sections of constant term one. The half-difference \(r\) of their quadratic coefficients is nonzero by the fixed-point Wronskian. After the seven known jet pivots, restore the squared moving slope by weight, and scale to \(r=1\). Monomial multiples through weight nine give **628 rows, 418 occurring columns and rank 418 modulo 1009**, including the constant column. Eight primitive rows have a Bézout identity with a positive 596-digit constant. The intransitive \(V_4\) contains a single transposition. [Pinned reduction](carbon_audit_astra_w10_x7.md#L51-L58) · [New certificate](../checks/astra_w10_x7_sextics_c2_c4_nodal_check.py#L105-L143)

## 3. A necessary Plücker equation for every identified pair

Send two distinct parameters mapping to the same point to \(0,\infty\). All constant coefficients are proportional to their leading coefficients with the same nonzero scalar. A sixth root in the source scaling removes this scalar, even if one coordinate vanishes at the target point. All four sections belong to
\[
 V=\langle 1+t^6,t,t^2,t^3,t^4,t^5\rangle .
\]
For two coordinate sections \(F,G\), the 19 coefficients of \((R_1-R_0)/(-7)\) are alternating in \(F,G\) and symmetric in the two other arguments. They give a \(19\times21\) matrix \(D_W\) linear in the Plücker coordinates of \(W=\langle F,G\rangle\in\mathrm{Gr}(2,V)\). Its columns correspond to \(0\le i\le j\le5\), adding both ordered terms off the diagonal. The other sections \(v,w\) yield the nonzero symmetric tensor \((v\otimes w+w\otimes v)/2\) of rank at most two in its kernel.

The kernel always contains the rank-five tensor \(K\) represented in two variables by \(us(u-s)^4\). Its symmetric entries \(K_{15},K_{24},K_{33}\) are \(1,-4,6\). All differential evaluations of total order at most three vanish on \(u=s\). Delete column \((1,5)\), take the alternating maximal minors of the resulting \(19\times20\) matrix, and insert zero in the deleted position. This gives a symmetric matrix \(Y(W)\). If the original rank is below 19 every cofactor is zero. At rank 19 the kernel is \(\langle K,Y(W)\rangle\), since \(K_{15}=1\). Its genuine rank-at-most-two tensor must have a nonzero \(Y\) coefficient. On each index triple \(I=(0,1,2),(0,1,4)\), the entire \(K\) block vanishes. Hence
\[
                  D_I(W)=\det Y(W)_{I,I}=0 .
\]
These polynomials are homogeneous of degree 57 in Plücker coordinates. **Every surviving sextic must satisfy both for each of its six coordinate pencils at every identified pair.** Tangent branches or a triple point still supply such a pair. [Cofactor construction](../checks/astra_w10_x7_sextics_c2_c4_nodal_check.py#L253-L312) · [Kernel-checked rank obstruction](../lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean#L251-L262)

In ascending coefficient order, set
\[
 A=(1,1,-1,2,1,0,1),\quad B=(1,2,0,1,-1,3,1),\quad C=(2,-1,3,0,1,1,2).
\]
Take \(W_{[s:t]}=\langle A,sB+tC\rangle\) over the whole projective line. Allow any basis of \(W\) for the first two coordinates and any two sections of \(V\) for the other two. The obstruction values at \([1:0]\) are \(325,836\bmod1009\). At \([0:1]\) they are \(589,12\). Both restrictions to this Plücker line have degree 57. Interpolation at 58 residues gives their Sylvester resultant **42 modulo 1009**. The leading coefficients and resultant exclude this family over \(\overline{\mathbf Q}\), including its point at infinity. The common locus elsewhere on the Grassmannian remains open. [Projective family replay](../checks/astra_w10_x7_sextics_c2_c4_nodal_check.py#L313-L331)

## 4. Descent and irreducible reduction at 29, 71 and 113

Adjunction gives \(C^2=2p_a-20<0\). All 147 lines are defined over \(K=\mathbf Q(\zeta_7)\) and span the geometric rational Néron–Severi group. Every conjugate over \(K\) has the same numerical class. A distinct integral conjugate would have nonnegative intersection with \(C\), contradicting \(C^2<0\). Galois descent of the closed subscheme thus defines \(C\) over \(K\). Each of \(29,71,113\) splits completely in \(K\). [Line span and adjunction](carbon_audit_astra_w10_x7.md#L29-L36)

Take the flat closure on the smooth Fermat model at any place over one of these primes. After a finite extension the genus-zero normalization map has stable reduction, by properness of the space of stable maps to a projective target. Every noncontracted special component has rational image by Lüroth, including for inseparable morphisms. Proper pushforward commutes with specialization of the curve cycle, so the images with their mapping multiplicities give the special-fibre cycle of the closure. Their total degree is six.

Over the algebraic closure of any of these residue fields, take a rational component of degree \(e\le6\) off the Fermat lines. Its coordinate forms are nonzero and pairwise nonproportional. A proportional pair would cancel or give a map to a smooth ternary Fermat curve of genus 15, impossible by Lüroth. A coordinate identically zero is excluded in the same way. Shared zeros force one linear factor of a pair sum to vanish to order at least seven, exceeding \(e\). Any three seventh powers are linearly independent over constants, again by the ternary-curve argument. Choose the affine pole away from all roots.

At \(p=71,113\) the inequality \(7e<p\) ensures that the three-power Wronskian is nonzero, by row reduction to distinct degrees. For \(p=29\) suppose it vanishes. Write \(U,V\) for ratios of two members of a triple to its first member. Then \(U'\ne0\), since the underlying coordinate ratio has degree \(e<29\) and seven is invertible. The Wronskian equation gives \((V'/U')'=0\), hence a relation over \(k(t^{29})\). At a finite root \(r\), clear local poles of its coefficients and divide out their minimum common order in this constant field of the derivation. Specializing coefficients at \(r\) produces a nonzero section vanishing to order at least 29, since the coefficients differ from their values by terms of order at least 29. Nonvanishing of the section follows from independence over \(k\).

If \(f_i\) has root multiplicity \(m\), its power has order \(7m\). Two other unit coordinates give a linear combination of their powers with order between one and \(e\) by subtracting their value ratio and factoring the difference of seventh powers at a unit. Its contact is that of a nonzero degree-\(e\) linear combination of the original sections. The space of sections vanishing at \(r\) in the common three-dimensional power series has dimension two. It cannot contain sections of three distinct orders \(1\le k\le e<7m<29\le k'\). Thus every root would have multiplicity at least five. For \(e\le6\) this forces \(e=5\) or 6 and \(f_i=c_iL_i^e\) for distinct linear forms. Normalize the linear forms to constant term one. The first four coefficients of a putative relation among \(L_i^{7e}\) give a Vandermonde matrix times binomial and scaling factors. The binomial products are \(2,4\bmod29\), respectively. This contradiction proves that the Wronskian is nonzero at 29 too. [Binomial minor](../lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean#L239-L244)

By the four-term relation \((\prod f_i)^5\) divides this Wronskian. Its degree is at most \(21e-6\), excluding \(e<6\). For \(e=6\) equality of degrees gives \(7m-2\le5m\) at a root of multiplicity \(m\). Every root is simple. The Wronskian proves immersion at units, and a simple coordinate zero proves immersion there.

A stable limit made entirely of lines is impossible. All special lines lift because the first four binomial coefficients of exponent seven imply Vandermonde independence for up to four distinct linear factors, so every such line cancels in pairs and is a Fermat line. If the limiting cycle were \(\sum n_iL_i\), its characteristic-zero lift would meet \(C\) in \(\sum n_i(C\cdot L_i)\ge0\). Compatibility of intersection numbers under specialization identifies this with \(C^2<0\). Therefore the special cycle consists of **one geometrically integral rational sextic with multiplicity one**. The closure is Cartier on the regular model and its fibre is Cartier on the smooth surface, so the fibre is reduced without embedded points. Flatness preserves \(p_a\). A plane sextic has arithmetic genus ten, so the fibre remains nonplanar. Its normalization is smooth of genus zero over a finite field and hence is \(\mathbf P^1\).

| Prime | All projective points | Off the Fermat lines | Off-line with a coordinate zero |
|---:|---:|---:|---:|
| 29 | 3,129 | 0 | 0 |
| 71 | 9,303 | 0 | 0 |
| 113 | 23,709 | 8,232 | 0 |

At all three primes none of the four sections has a rational root. A point on a Fermat line with one zero coordinate would have two. Their only factor-degree partitions are \(6,\ 4+2,\ 3+3,\ 2+2+2\). At 29 and 71 every rational parameter gives paired cancellation. Thus the reduced divisor of all \(p+1\) rational parameters divides the zero divisor of \(\prod_{j=1}^3(f_0^7+f_j^7)\), leaving degrees 96 and 54. The product \(\prod_i f_i\) is a nonzero square in every rational fibre, since its seventh power is a square by cancellation. The smooth double cover \(y^2=\prod_i f_i\), interpreted in \(\mathcal O(12)\), has genus 11 and exactly 60 and 144 prime-field points, respectively. These counts fit the Weil bound. At \(p_a=1\) the unique node of the reduced sextic is a prime-field point on a Fermat line at 29 and 71. [Prime-field enumeration](../checks/astra_w10_x7_sextics_c2_c4_nodal_check.py#L362-L397)

## 5. Quintics and the formal boundary

For \(d=5\) the lifted pair projections give \(T\le3(16-p_a)\), where \(T=\sum_L\binom{C\cdot L}{2}\). The line-lattice bound gives \(T\ge57-7p_a\). For \(p_a=0,1,2\) the intervals are \([57,48],[50,45],[43,42]\). A general plane section has five points with no three collinear. Its Hilbert function \(1,3,5,5,\ldots\) gives \(p_a\le2\). This proves the exclusion for every integral nonplanar quintic, including any normalization genus and any containing quadric of rank three or four, or no quadric. The lower-degree exclusions are inherited. [Curve-to-incidence proof](astra_w10_x7_nodal_and_quintics.md#L17-L47) · [Singular curves and plane section](carbon_audit_astra_w10_x7.md#L27-L38)

Lean constructs quadratic interpolants for arbitrary values at five such points. It derives the line-lattice inequality by a sum of 147 squares, proves the empty intervals and evaluates the integer resultant
\[
 2\,\operatorname{Res}\Bigl(\prod_{i=43}^{45}(T-i),\prod_{j=0}^{42}(T-j)\Bigr)=43!44!45! .
\]
The Python verifier checks \(G^4+14G^3-49G^2-686G=1960J\) on all 147 columns, with \(J\) the all-ones matrix. The formal theorem `quintic_from_gram_and_sections` takes the Gram, adjunction, Hilbert and lifted-projection data as hypotheses. Constructing these for every integral projective curve, including identifying its class in the line lattice, remains unformalized. Thus the requested unconditional **Lean** all-integral-quintics upgrade is incomplete. [Interpolation](../lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean#L195-L224) · [Resultant and Gram argument](../lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean#L272-L318)

The formal symmetry theorems certify exact integer Bézout identities for the normalized rows over every characteristic-zero field. For \(C_3,C_4\) they also imply inconsistency of the explicit rows before the jet pivots. For the two involutions, deriving the reduced rows from an actual parametrized curve is a paper and Python step. The approved archive import is `FourTermEquation`. Its `Statement` includes a height bound over all number fields. The present geometric exclusions do not settle that bound. [Raw cyclic rows](../lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean#L1089-L1158) · [Archive statement](../../statements_only/statements_only/FourTermEquation.lean#L22-L38)

## 6. Rational-sextic status over the algebraic closure

| Stratum or condition | Status | Deciding evidence |
|---|---|---|
| Smooth rational image, \(p_a=0\) | Excluded | \(79\le T\le75\) |
| Repeated or common coordinate root or cuspidal branch | Excluded for every \(p_a\) | Wronskian, axis avoidance and immersion |
| \(A_4,S_4,D_4\) (dihedral order eight) | Excluded | Pinned equivariant equations |
| \(C_3,S_3\) | Excluded | Order-three eliminants and integral Bézout identity |
| Single-transposition \(C_2\) and intransitive \(V_4\) | Excluded | Single-transposition equations, rank 418 |
| Double-transposition \(C_2\) | **Excluded** | Both lifts covered, rank 270 |
| \(C_4\), every character | **Excluded** | Double-transposition square and independent resultant |
| Transitive \(V_4\), every source action | **Excluded** | Every involution is a double transposition |
| Four previously tested secant pencils and the new \(W_{[s:t]}\) family | Excluded | Four pinned resultants and \(42\bmod1009\) |
| Trivial stabilizer, \(p_a=1\) | **Open** | One ordinary node, \(T=72\) |
| Trivial stabilizer, \(p_a=2\) | **Open** | \(65\le T\le69\) |
| Trivial stabilizer, \(p_a=3\) | **Open** | \(58\le T\le66\) |
| Trivial stabilizer, \(p_a=4\) | **Open** | \(51\le T\le63\) |
| \(p_a>4\) | Excluded | Castelnuovo bound for a nondegenerate integral space sextic |

At higher genus immersion still allows smooth branches with tangential contact or multiple branches through one point. No characteristic-zero example was obtained. [Earlier genus and secant cases](astra_w10_x7_nodal_and_quintics.md#L54-L102) · [Earlier group exclusions](webui_audit_w10_03_04_carbon.md#L101-L111)

## 7. Reproduction and verification

The five standalone stages are `quintic`, `double`, `single`, `cyclic` and `nodal`. Each uses a 15-second signal alarm. Checkpoints bind the source digest, pinned revision, SymPy version and actual arithmetic backend. Both complete runs exited zero in the following wall times including the launcher. The three checkpoint runs started with `double`, resumed the four missing stages, then skipped all five.

| Backend | All stages | First stage | Resume four | Resume completed |
|---|---:|---:|---:|---:|
| Default FLINT | 1.604 s | 0.565 s | 1.086 s | 0.212 s |
| Forced Python | 1.816 s | 0.738 s | 1.239 s | 0.184 s |

```sh
uv run --offline --python 3.12 --with sympy --with python-flint python3 -B attacks/checks/astra_w10_x7_sextics_c2_c4_nodal_check.py --stage all
SYMPY_GROUND_TYPES=python uv run --offline --python 3.12 --with sympy --with python-flint python3 -B attacks/checks/astra_w10_x7_sextics_c2_c4_nodal_check.py --stage all
python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/Wave10_Wall2_FermatSeptic_AllQuintics_And_SexticSymmetries.lean --timeout 180
```

Lean 4.34.1 compiled with **zero errors and zero warnings**, with `maxHeartbeats 1600000`. Compilation took 72.229 s, `leanchecker -v` replay took 63.911 s and the stored-declaration audit took 5.588 s. All three exit codes were zero. The audit covered **168 declarations and 82 theorems**, finding zero `sorryAx` dependencies, zero custom axioms and zero archive placeholder dependencies. The one positive control found `sorryAx` on the unmodified `FourTermEquation.statement`.

| Verified object | SHA-256 |
|---|---|
| Standalone verifier | `c236076194ef2ef987c331d15c506325624940c920b225e48a4ee37c30579567` |
| Lean source | `8b400b5a02eecc871c067022b78c260b5666832c2b10d531167305c88ade03ae` |
| Replayed Lean object | `f95e6e11dbbb66467ca106d5c999989ffcb60371c1ac17ae7074676ed69a28b4` |
| Imported archive source | `d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e` |
