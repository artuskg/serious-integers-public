# No rational sextics on the Fermat septic

**Theorem (computer-assisted).** Every geometrically integral degree-six curve defined over \(\mathbb F_{29}\) on \(X_7 : \sum_{i=0}^3 X_i^7=0\) has geometric genus at least three. In particular the rational-sextic locus over the prime field is empty. The split-prime descent and specialization theorem then excludes every integral nonplanar rational sextic on \(X_{7,\overline{\mathbb Q}}\). Together with the planar case this excludes all integral rational sextics there. The obstruction is already visible modulo 29.

| Question | Verdict | Deciding evidence |
|---|---|---|
| \(p_a=4\), including a quadric cone | **PROVED excluded** over \(\overline{\mathbb Q}\) for geometric genus zero | A putative curve would give an integral rational sextic over \(\mathbb F_{29}\). Every surviving plane projection has at least 54 smooth rational points. |
| Quadric-contained \(p_a=3\) | **PROVED excluded** over \(\overline{\mathbb Q}\) for geometric genus zero | The same obstruction covers every orientation of the smooth quadric and both rulings. It also covers \(p_a=3\) off quadrics. |
| Unrestricted prime-field rational sextic | **PROVED excluded** at 29 | **COMPUTED** exhaustion of all 237,554,156 effective degree-six divisors supported on the torus of the branch curve. This includes repeated closed places. |
| First lifting step at 29 or 71 | **PROVED** for each basepoint-free immersed degree-six Fermat map | The derivative has rank 24, kernel dimension 4 and cokernel dimension 19. A specified residual class must vanish. |
| Unrestricted prime-field classification at 71 | **OPEN** | The point table, lifting theorem and controls cover 71. The exhaustive contact-divisor calculation uses 29. |

The input base is `e360ccdb6756355c499b9aa66c0fc4c43fc1e977` plus its immediate child `e7f84f7f8412d16360f1461750256842a43925d4`, which published the hindsight report. The descent audit is `a1f8204efc9bc85090e2a433366e53f8a6cf302a`. The finite-field theorem below has its own proof and does not require the arithmetic-genus classification. [Hindsight lifting theorem](astra_w11_full_hindsight_rereview.md#L27-L37) · [Quadric cases](astra_w11_full_hindsight_rereview.md#L158-L171) · [Descent audit](../wave-10/carbon_audit_astra_w10_x7_m72.md#L67-L74)

## 1. Projection gives a seventh-contact divisor

Write \(k=\mathbb F_{29}\). Let \(C\) be a geometrically integral sextic on \(X_7\) defined over \(k\). Projection from the fourth coordinate point gives a finite cyclic cover \(\pi:X_7\to\mathbb P^2\) of degree seven. Its smooth branch curve \(B\) is the plane Fermat septic. The ramification divisor is the coordinate-plane section of \(X_7\), canonically isomorphic to \(B\). It is an integral curve of degree seven, distinct from \(C\). Put \(D=\pi(C)\). Over the generic point of \(D\), adjoining the seventh root has degree one or seven since \(\mu_7\subset k\). As \(\deg(C\to D)\deg D=6\), the projection is birational and \(D\) is a geometrically integral plane sextic. Its normalization is the normalization of \(C\).

The seven deck translates of \(C\) are the seven components of \(\pi^*D\), each with generic multiplicity one. These are equalities of Cartier divisors on a smooth surface. The deck group fixes the branch curve pointwise. Restriction to it gives
\[
  D|_B=7E,\qquad E=C|_B,\qquad \deg E=6,\qquad 7E\sim6H_B .
\]
This argument controls intersection multiplicities at singularities of \(C\) as well. A nonzero sextic equation for \(D\) is unique up to scalar once \(E\) is fixed. Indeed \(6H_B-7E\) has degree zero, and a degree-six form vanishing identically on the irreducible septic is zero.

The support of \(E\) avoids the coordinate axes. If two coordinates vanished on a branch of \(C\), the sum of their seventh powers would vanish to order at least seven. Among the seven linear factors of the other pair of seventh powers, exactly one could vanish there. It would have order at least seven as a section of a line bundle of degree six on the normalization. Identical vanishing would put \(C\) in one of the cancelling planes, whose intersection with \(X_7\) consists of lines. This proves axis avoidance in every geometric genus.

Use coordinates \(x=-X/Z,\ y=-Y/Z\) on the branch plane. On the torus, \(B\) has equation \(x^7+y^7=1\). The four nonzero seventh powers in \(k\) are \(1,12,17,28\), and no two sum to one. Thus the possible closed-place degrees of \(E\), with multiplicity, have four possible partitions, \(2+2+2,3+3,4+2,6\). A closed point here is a whole Frobenius orbit. Its multiplicity in \(E\) can exceed one even when all six zeros on the normalization are simple.

## 2. Three Jacobian tests before plane interpolation

Consider the smooth projective genus-three curve
\[
 Y:\ v^2=1-4w^7
\]
with its unique point \(O\) at infinity. For each cyclic ordering \((X,Y_0,Z)\) of the three homogeneous coordinates of \(B\) use
\[
 w=XY_0/Z^2,\qquad v=(Y_0^7-X^7)/Z^7.
\]
The Fermat equation gives the claimed hyperelliptic relation. These rational functions define a morphism \(\phi_Z:B\to Y\). On the torus it is a cyclic quotient of degree seven, with kernel \((X,Y_0,Z)\mapsto(\eta X,\eta^{-1}Y_0,Z)\), \(\eta^7=1\). On the seven cusps cut out by \(Z=0\), the functions have poles and the image is \(O\). Hence \((\phi_Z)_*H_B\sim7O\). With both other cyclic choices, every required divisor satisfies
\[
 7[(\phi_i)_*E-6O]=0\quad\text{in }J_Y(k),\qquad i=1,2,3.
\]

**COMPUTED.** \(J_Y(k)\simeq (\mathbb Z/7)^3\times\mathbb Z/71\). The verifier forms reduced Mumford pairs \((u,v)\) with \(u\mid 1-4w^7-v^2\), using Cantor addition and reduction. From affine rational point classes it generates 343 distinct classes killed by seven and a verified element of order 71. All 24,353 reduced pairs in their cosets are distinct. Each table label in \(\mathbb Z/71\) records the coset of the seven-torsion subgroup. The three labels of a divisor must therefore sum place by place to \((0,0,0)\). [Cantor arithmetic](../checks/astra_w11_x7_pa4_and_p29_sieve_check.py#L186-L221) · [Group table](../checks/astra_w11_x7_pa4_and_p29_sieve_check.py#L252-L292)

An independent order calculation takes \(\chi(2)=\zeta_7\) and the quadratic character \(\chi_2\) of \(k\). A Frobenius eigenvalue is \(\alpha=-\sum_{a\ne0}\chi(a)\chi_2(1-4a)=3\zeta_7^5+2\zeta_7^3+6\zeta_7^2+2\zeta_7+2\). Counting the seventh roots in the affine equation gives the six conjugates as eigenvalues, by the Jacobi-sum lifting formula. The norm of \(1-\alpha\) is 24,353. For \(B\) the 30 eigenvalues are \(-J(\chi^a,\chi^b)\), \(1\le a,b\le6\), \(a+b\not\equiv0\pmod7\). Their power sums give the following independently checked counts. All 21 rational points are cusps. [Independent character-sum calculation](../checks/astra_w11_x7_pa4_and_p29_sieve_check.py#L909-L940)

| Closed degree | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Closed points on \(B\) | 21 | 490 | 8,330 | 171,402 | 4,094,832 | 99,140,181 |

For a place of degree \(d\le6\) on the torus, \(\lambda=x^7\) already generates its residue field. The fibres above \(\lambda\) adjoin seventh roots of \(\lambda\) and \(1-\lambda\). Frobenius on such an unramified fibre has order one or seven, and seven cannot divide \(d\). The individual \(x\)-coordinate and the pair \((w,v)\) likewise generate the residue field. To compute a label, interpolate \(v\) as a polynomial in \(w\) when \(w\) has degree \(d\), and reduce the corresponding Mumford pair. If \(w\) lies in a proper subfield, its closed fibre consists of an entire hyperelliptic conjugate pair over that subfield. The divisor of its minimal polynomial gives label zero. Thus conjugate branches and hyperelliptic fibres both enter the sieve. [Place labels](../checks/astra_w11_x7_pa4_and_p29_sieve_check.py#L464-L509)

## 3. Exhaustion over the prime field

For degrees two through four, enumerate the Frobenius-minimal \(x\) of full degree and all seven roots of \(y^7=1-x^7\) whenever they exist. The counts match the table independently. The mixed-divisor search joins places with opposite labels and joins pairs of degree-two places with the required third label. Weakly increasing indices in equal degrees include repeated places.

For one degree-six place write \(K=\mathbb F_{29^6}\), \(k_3=\mathbb F_{29^3}\) and \(N=N_{K/k_3}\). Set \(U=N(\lambda), V=N(1-\lambda)\). An element of \(K^*\) is a seventh power exactly when its norm is a seventh power in \(k_3^*\), by cyclicity of the multiplicative groups. There are 3,484 choices for each of \(U,V\). Writing \(A=(1+U-V)/2\), the relative minimal polynomial is \(t^2-2At+U\). Retain a nonsquare discriminant, and omit pairs entirely in \(k\), which give degree two. The two relative conjugates are exchanged by the cubic power of Frobenius. The 49 choices for \((x,y)\) above either root are diagonal translates.

Permuting the three plane coordinates permutes \([U:V:1]\) projectively. Signs have quadratic norm one. With exponents in the cyclic group of size 3,484, normalization subtracts the exponent of the last coordinate, and Frobenius multiplies both exponents by 29. Take the least pair under these 18 operations. Each norm-pair orbit of size \(h\) accounts for \(2\cdot49h/6\) closed places. The 337,593 retained representatives have total weight **99,140,181**, the independent total of all degree-six places. The three successive label tests on these representatives leave **4,677, 66, 10**. This orbit reduction preserves the geometric problem by coordinate permutation and seventh-root scaling. [Orbit weights and degree-six search](../checks/astra_w11_x7_pa4_and_p29_sieve_check.py#L786-L867)

| Degrees of \(E\) | Divisors before filtering | Three labels zero | Of those, noncollinear support | Sextic contact equations found | Of those, noncollinear |
|---|---:|---:|---:|---:|---:|
| \(2+2+2\) | 19,728,380 | 21,413 | 21,364 | 98 | 98 |
| \(3+3\) | 34,698,615 | 1,911 | 1,764 | 196 | 49 |
| \(4+2\) | 83,986,980 | 294 | 147 | 147 | 0 |
| \(6\) | 99,140,181 | 10 representatives | 9 representatives | 1 representative, weight 147 | 0 |

The mixed totals before filtering are \(\binom{492}{3},\binom{8331}{2},171402\cdot490\). After restoring orbit weights, exactly **588 effective divisors** pass full seventh contact, including **147 with noncollinear support**. Collinearity is recorded for comparison with the quadric problem. Every row proceeds through the contact test.

For each of the 23,628 label matches in the computational enumeration, form a \(42\times28\) matrix on all monomials \(x^iy^j\), \(i+j\le6\). At a degree-\(d\) place of multiplicity \(m\), impose the first \(7m\) local coefficients over \(\mathbb F_{29^d}\). This supplies \(7md\) scalar rows. Both coordinates are units and both coordinate projections are étale there. For \(x=x_0(1+h)\), put \(A=(1-x_0^7(1+h)^7)/y_0^7\); the expansion of \((y/y_0)^j\) follows from \(A U'=(j/7)A'U,\ U(0)=1\). Here \(m\le3\), so all divisions by jet indices are valid.

The verifier independently recomputes **every matrix rank** with \(y=y_0(1+h)\). The seventh root of a unit series \(1+V\), \(V(0)=0\), equals \((1+V)^{25}\) through these orders since \(7\cdot25=1+6\cdot29\). Ordinary binomial products yield the second matrix. Both ranks agree throughout. Rank 28 eliminates the divisor. At rank 27 the kernel yields the unique candidate plane equation. [Two local parameters and the rank checks](../checks/astra_w11_x7_pa4_and_p29_sieve_check.py#L522-L702)

**Terminal contradiction.** Normalize each plane equation up to scalar and the two independent diagonal seventh-root scalings. The 441 mixed equations fall into nine orbits of 49. The degree-six row contributes one further representative under the larger symmetry group already used. Evaluate each representative and its two affine partial derivatives at all 841 pairs in \(k^2\).

| Support | Number of terminal representatives | Smooth affine \(k\)-points per representative |
|---|---:|---:|
| Noncollinear, \(2+2+2\) or \(3+3\) | 3 | 54 |
| Collinear, \(3+3\) | 3 | 90 |
| Collinear, \(4+2\) | 3 | 94 |
| Collinear, one degree-six place | 1 | 94 |

Every smooth rational point of an integral plane curve lifts uniquely to a rational point of its normalization. Plane projectivities preserve the projective smooth-point count. A second evaluation on all 442 distinct emitted equations before terminal compression gave 147 with 54 smooth affine points, 147 with 90, and 148 with 94. Thus the normalization of any admissible \(D\) has at least 54 rational points. A smooth genus-zero curve over \(k\) has 30. In genus one or two the Weil upper bound is at most \(30+4\sqrt{29}<54\). This proves the finite-field theorem. A line parametrized six-to-one has image degree one and is outside the theorem's hypotheses. The field of definition in this argument is \(\mathbb F_{29}\); the conclusion about \(\overline{\mathbb Q}\) uses the descent input in Section 4.

## 4. Quadrics and the characteristic-zero conclusion

For an integral nonplanar rational sextic of arithmetic genus four, duality and Riemann–Roch give \(h^0(\mathcal O_C(2))=9\). Thus a quadric contains it. Two irreducible distinct quadrics cannot both contain a sextic, by Bézout. Reducible quadrics force planarity. On a smooth quadric, the degree and genus are \(a+b\) and \((a-1)(b-1)\). The genus-four class is \((3,3)\); a quadric-contained genus-three class is \((2,4)\) up to exchanging rulings. The residual degree-eight divisors in the septic section have types \((4,4)\) and \((5,3)\), respectively.

On a quadric cone the Weil class group is generated by a ruling and the hyperplane class is twice that generator. An integral sextic has class \(3H\), hence is a Cartier cubic section on the cone, with residual class \(4H\). Its arithmetic genus is four. The smooth-quadric genus-four case is also a \((2,3)\) complete intersection. Where a quadric contains \(C\), its restriction to the coordinate plane cuts out a conic through the contact divisor, with its scheme multiplicities. This is an additional necessary restriction. All 147 noncollinear seventh-contact survivors already have their support on a conic, and all have the smooth-point obstruction. This covers arbitrary quadric orientation, singular conics in plane slices, and a cone vertex on or off the sextic. [Quadric classification](astra_w11_full_hindsight_rereview.md#L158-L169)

For the transfer, the audited split-prime theorem gives descent of the image to \(\mathbb Q(\zeta_7)\) and a geometrically integral rational sextic as its Cartier special fibre at 29. Briefly, the 147 lines span the rational Néron–Severi group and are defined over that field. Negative self-intersection forces a Galois conjugate in the same numerical class to coincide with the curve. At the split prime, stable reduction, the lower-degree Wronskian exclusion and compatibility of intersections with the liftable lines rule out reducible or multiple limits. The finite-field theorem contradicts the remaining special fibre. For a planar integral sextic, \(p_a=10\) and \(C^2=0\), so negativity does not give that descent. The separate characteristic-zero plane-pencil theorem shows that each integral plane sextic leaves a residual Fermat line and has geometric genus 6, 8 or 10. [Nonplanar descent and specialization](../wave-10/carbon_audit_astra_w10_x7_m72.md#L67-L74) · [Planar pencil classification](../wave-08/webui_audit_w8_part1_carbon.md#L137-L146)

## 5. Linearized rigidity and the lifting criterion

Let \(p=29\) or \(71\). Fix **a basepoint-free immersion** \(f:\mathbb P^1_{\mathbb F_p}\to X_7\) given by four homogeneous sextics, and let \(S_n=H^0(\mathbb P^1,\mathcal O(n))\). The Jacobian of the coefficient equation is
\[
 J_f:S_6^4\longrightarrow S_{42},\qquad h\longmapsto 7\sum_{i=0}^3 f_i^6h_i .
\]
Adjunction gives \(K_X=3H\) and \(\deg f^*T_X=-18\). The everywhere nonzero differential is a subbundle \(\mathcal O(2)\); the quotient is \(\mathcal O(-20)\). This splits over the prime field since \(\operatorname{Ext}^1(\mathcal O(-20),\mathcal O(2))=H^1(\mathcal O(22))=0\). Hence \(h^0(f^*T_X)=3\) and \(h^1(f^*T_X)=19\). The pulled-back Euler sequence gives \(0\to k\to S_6^4\to H^0(f^*T_{\mathbb P^3})\to0\) and \(H^1(f^*T_{\mathbb P^3})=0\). The smooth hypersurface tangent sequence now gives **kernel 4, rank 24, cokernel 19**. The four kernel directions arise from common scalar and the three source projective directions.

For arbitrary coefficient lifts \(\tilde f_i\), define \(r=(\sum\tilde f_i^7)/p\bmod p\) coefficientwise. Taylor expansion modulo \(p^2\) shows that replacing the lifts by \(\tilde f_i+p h_i\) changes \(r\) to \(r+J_f h\). A lift exists **if and only if** \(\operatorname{rank}[J_f\mid -r]=24\). Rank 25 obstructs it. The class in the 19-dimensional cokernel is independent of lift representatives. A soluble step has \(p^4\) coefficient solutions, one up to scalar and source changes reducing to the identity. The same test with the residual divided by \(p^n\) applies at every subsequent digit. Basepoint-freeness persists across the nilpotent thickening. The 19 entries are linear obstructions to the *specified* residual; their number supplies no probabilistic rejection argument.

At both primes the verifier checks the 24/25 distinction on an actual immersed degree-six map into a comparison septic smooth along that map. Take \(f=[s^6:s^5t:st^5:t^6]\), \(Q=X_0X_3-X_1X_2\), and \(P=X_0^6X_2-X_0^2X_1^5+QX_3^5\). On \(Q\) its restriction in Segre coordinates is \(s^2u^6(s^5v-t^5u)\); at \(s=0\) the added term has nonzero normal derivative. The integral map lifts for \(P\). Translating the coefficient representatives gives a nonzero soluble residual and an explicitly verified corrected lift. Adding \(pX_0^4X_2^3\) gives residual \(t^{15}\) in the affine chart, outside the column support, and raises the augmented rank to 25. A genuine Fermat line gives the separate degree-one control ranks 4 and 5. The rank-24 conclusion for the Fermat septic is a tangent-bundle proof; at 29 the nonplanar degree-six input set is empty. [Control computations](../checks/astra_w11_x7_pa4_and_p29_sieve_check.py#L1067-L1098)

The verifier also recovers all 3,129 and 9,303 projective points at 29 and 71 respectively, with zero off the 147 lines at each. Thus for an admissible prime-field parametrization \(s^pt-st^p\) divides \(\prod_{j=1}^3(f_0^7+f_j^7)\), including the condition at infinity. The split-prime Wronskian result gives all 24 simple, disjoint coordinate roots and immersion. In the W10 third-order identity, the three differences \(R_i-R_0\) vanish: the nonzero three-power Wronskian is a constant times \((\prod f_i)^5\), and the degree-at-most-22 coefficient of the first derivative is determined at the 24 simple roots. These are necessary tests. The contact proof works directly on image divisors and also includes candidates with repeated projected places. The optional candidate input runs the actual Fermat equation, span, immersion, squarefreeness, projective line incidence, ODE and lifting tests. *ODE identity* *(private archive)* · [Candidate routine](../checks/astra_w11_x7_pa4_and_p29_sieve_check.py#L1101-L1127)

## 6. Reproduction and receipts

Run from the project root with a C11 compiler. Both commands include native compilation in a temporary directory. A single 15-second alarm covers the calculation. The binary arithmetic and its second jet evaluation are common to the two runs. The actual SymPy ground implementation is printed and the character-sum and polynomial controls exercise it.

```sh
SYMPY_GROUND_TYPES=flint uv run --offline --python 3.12 --with sympy --with python-flint python3 -B attacks/checks/astra_w11_x7_pa4_and_p29_sieve_check.py --stage all
SYMPY_GROUND_TYPES=python uv run --offline --python 3.12 --with sympy --with python-flint python3 -B attacks/checks/astra_w11_x7_pa4_and_p29_sieve_check.py --stage all
```

| Actual ground | Wall time including launcher and checkpoint | Counts | Mixed | Degree six | Lifting |
|---|---:|---:|---:|---:|---:|
| FLINT | 5.105 s | 0.193 s | 3.752 s | 0.669 s | 0.013 s |
| Python | 4.272 s | 0.193 s | 3.094 s | 0.659 s | 0.023 s |

Both clean runs used SymPy 1.14.0 and exited zero. The stages are `counts`, `mixed`, `single`, `lifting` and `all`. Supply `--checkpoint state.json` to start and add `--resume` to continue. A separate run computed just `single` in 2.094 s, resumed all missing stages in 4.011 s, and reused all four in 0.343 s. A tampered result was rejected. A sixfold line cover was rejected by the candidate interface. For a supplied map use `--candidate map.json --prime 71` with four rows of seven coefficients in ascending affine degree.

| SHA-256 receipt | Digest |
|---|---|
| Standalone verifier | `8e797eae6a67019921f98306f085f8472372d45906eb2111ef7d384be3d3e8e3` |
| Canonical four-stage results, both grounds | `60e9ee696db9b51bbcf0030f3cdef7887f584b1098455d086c75c2b63e6396f6` |
| Mixed contact records, in enumeration order | `278a3519f931882052ce6f4f348e2fac3af8d509992366d4ac451f733b43d94f` |
| Degree-six contact records, in enumeration order | `a104e1a9b1edecf35a9acbd7af700e709548aca17cc381921a94d549664ac5d9` |
| Coefficient rows of the ten terminal representatives | `e776857d7fd535718482643c769651673bc437271c91ce1a9958396f621ec969` |
| Lean source | `0c0a06ac94ea1cbdc903dd31093a5500c55cf7f628c1c8545a545960f1de6d05` |
| Replayed Lean object | `bcdac758f13ecf984fc24292e1074a3c0664f57106b3e76e9d868c50c0834780` |
| Input hindsight report | `54483ecf25ac85845a0a118770cdc8e9cba8656e38643765a1f33a43410d6fc0` |
| Input descent audit | `c9df3fa959b10c3a3db22de2853d980ff64ec3c211d022cdde4210554241f176` |

**Formal scope.** The Lean 4.34.1 helper checks 31 distinct smooth affine points for each of the ten explicit plane equations, and the arithmetic contradiction between 31 and 30. It also checks all eight seventh-power binomial coefficients and exact integer minors of the comparison Jacobian. A 24-square minor equals 24, four explicit kernel vectors have minor 6, and row 15 vanishes. Compilation took 5.88 s with zero warnings, named `leanchecker -v` replay took 7.74 s and the stored-declaration audit took 1.65 s. All 29 stored declarations, including four theorems, have zero axiom dependencies. The map from a hypothetical sextic to the finite search, the completeness of the C enumeration, the tangent-bundle calculation and the characteristic-zero specialization are paper/computational arguments. Higher-degree rational curves and the general arithmetic height statement remain open. [Lean certificate](../lean_direct/Wave11_Wall2_X7_QuadricSextics_And_Rigidity.lean#L29-L110)

The wiki math validation used the pinned wiki plus the new entry in an isolated copy. Six locally cited input files needed by its link and math checks had byte manifest SHA-256 `b70443da30270278e27d5670eb8282dd97cf4b080931d5e8d7984676275e4642`. This kept the concurrent Wave 11 research files outside the validation tree.
