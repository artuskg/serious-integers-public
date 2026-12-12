# Twin A — finite descent, wild jumps and arithmetic jet tests

**Disposition.** Partial mathematical results; no proof of the 41 statements. The strongest positive result is a decoding theorem: after one tame quadratic extension, the torsion in a stable pluriform multiplication map recovers the individual wild Artin jumps and thicknesses for a separated family of genus ≥2 curves. The strongest global reductions are a fixed-slope Frey test and a finite arithmetic obstruction to ordinary icosahedral Dedekind failure. Neither missing global estimate has been proved.

## List B — proved, computed, or proved as implications

### B0. Scope and exact replay receipt

Pinned input: `attacks/wave-15r/statements_only.tar`, 346624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. 41 Lean sources, read in memory. `Name:lines` means `statements_only/Name.lean` in that tar; `§` numbers refer to the append-only `LAB_NOTEBOOK.md`. **Proof** below means a mathematical argument using the named background facts, not Lean verification or external review. **Computation** means exact checks over the specified input or range, not numerical tests of conjectures at infinity. No historical research material, external lookup, Lean environment, or version-control operations were used. No claim of literature priority.

All 16 scripts ran separately from the workspace with `uv run --offline --with sympy python3 -B scripts/<name>.py`, exit 0, empty stderr. Digests below are over script bytes and raw stdout of this replay; stdout formatting can change with library versions. `source.py` and `referee.py` also verify the input hash. No executable estimate of a conjectural limit is implied.

| Script | SHA-256 source | SHA-256 stdout |
|:--|:--|:--|
| `anchors.py` | `d8b7d0d64fb3a43d794464c98d0cd8b05f2f937a370d586f39beb2d5a20247f3` | `729ec3ac0ce86bf27d70d93664ba6fe462c2a180b8ff4a654cbfb5badbd8ba2c` |
| `bolza.py` | `6d3a139cd92e67cea5db3d0de6e1036b8018a215cd2eec2198de3de3fc763c59` | `940fdf00992d96da98f5ef44dd4a1c35e2a5e3a6dad3b060d6ebd8bffad06749` |
| `boundary.py` | `44a8101345d104c3646f4a6bece4311783e736c70745babd1f94eacd113fb7c5` | `30f5c99fa244a83af241e684e66068edf41c24090e454d8d39f90a79dcc96638` |
| `chars.py` | `fbf777e8bc77f32ebc0728db9c53e939d16fb4a0c0cfa91d2048d1f69266e778` | `847f70cee804e9f8e4964156f334cc28ce941221a816fe516b9d22768cf91d50` |
| `collision.py` | `fa1be0de21ed8f95486e3c9dfead17550c6b80fa8b7ac705d5521c23eca98442` | `a5a8e7e1bf49859a4faff8225733c86d4b16cb9225b236372042fa8375afd40b` |
| `frey.py` | `d4952e3f7ebbd5f442e6674137af2ae944372ce26388889d5ef7cae07455fb5b` | `c267ce10ef5cda615f63db128a1d06f3b8a24595c1afc37e3d5a0d3afca56460` |
| `groups.py` | `76ab2a90ff1ce20376c5c4443c077978500b491dfdcb490b83ca12bf38234ba9` | `e541d56ba34d0a48e6550e4b30c5f7d386c43fc5f374e4c7e231fa67c843fe7d` |
| `jets.py` | `d3150c340488daa2d30b409c78de948198a5705ff6ae772d68f0693ae18c31e9` | `cd9a8eef9ecad0d00220041181d46ef157e554985755a75d3b3111634bce4d22` |
| `multitail.py` | `455d7f1766784b7255f0697285a73a644cf7162f16fb44f51e8046fc93a50219` | `8a07ee52c14c469007a39f708554eaea3d0e9729af31f31e6c646f87135c7e48` |
| `packets.py` | `24f24f75b71918d9c9854316b5199320717986dfe9f99e6dd01b1ff65606d550` | `325744c519021d22302b1c974199cb6aacc71172bbbb46cc6b99a70d76fb2ceb` |
| `referee.py` | `1975341714a682ada4431c533829a35c9dd5312dbc4fa8c4b69d66e762da8268` | `4f1af5836590b7bef8f260581b57c43b7bd50b40f1db94ce3ed8bdaf06f0006e` |
| `shells.py` | `8c19cba6711224a96edd2b75f5ed7021c81dc49c03b7705a998bfaf289b7c2a5` | `741117664942b92b64f76585a6376ff8dea660a74c613fa38256a96b5f126068` |
| `source.py` | `9406abfd5e8efb06bcb30dd9776a2c12300b0b4babeb3205c48b01247881879f` | `fce816f4534ad2f4eb73f8b02208da03552e65be03667b9bbf72bf449c21a3e9` |
| `spin.py` | `e1a7be8c1b41507a092cca24291cc2d76eb8d3fb1ca39c69597aef494251bf48` | `16a91f2f1e72362e5a3f74c631d72b3f830871553f779d908691cb821d638c7b` |
| `trace.py` | `16a503273398ae033e95907fc2d3d9988b8496008a1b53305267ed37b12137a0` | `d9e7a54e7b37047a9102929e206859c66a57f14bfc1cbf04e608c545a129cde6` |
| `wild.py` | `aea1ba6ad74bd8771489d26f0901124f870885104c832add064e72d5fede893c` | `be0bde205a14f3592df63c61f93ba9eb4e43a776c9d957fc6f9a857f0b7e42a2` |

### B1. Recovering an Artin ramification multiset from stable forms — proof, §§08,17

Let F be 3-adic, absolute ramification index e, with valuation v(3)=1. Take centres aᵢ distinct modulo the maximal ideal, integers kᵢ≥1, mᵢ=2kᵢ, units uᵢ,vᵢ, and integral B of unit leading coefficient with `B(x)∏(x−aᵢ)` squarefree in reduction of degree `2b+1` or `2b+2`, b≥1. Consider

`y² = B(x) ∏ [(x−aᵢ)³ + 3^{2mᵢ}uᵢ(x−aᵢ) + 3^{3mᵢ−1}vᵢ]`.

Take Lⱼ(F) to be the F-rational forms integral in the stable j-dualizing lattice after stable extension. Let T(F) be the **torsion** in `coker(Sym² L₁(F) → L₂(F))`. For each i let Vᵢ be the trace-free permutation representation of the roots of `t³+uᵢt+vᵢ/3=0`, and Jᵢ its Swan conductor divided by two. Then

* The nonzero elementary lengths of T(F) are `e kᵢ − ceil(Jᵢ/3)` with zeros omitted.
* For any totally ramified quadratic F′/F each elementary length l of T(F′) yields `k=ceil(l/(2e))`, `h=2ek−l`, `J=0` if h=0 and `J=floor((3h−1)/2)` otherwise. Every tail is visible. This recovers the **unordered pairs**, not merely their sum, including repeated or dependent splitting fields.

**Reason.** Write rᵢ=3^{mᵢ}tᵢ. The metric loss `wᵢ=mᵢ−max_s min(mᵢ,v(rᵢ−s))`, s∈F, equals `Jᵢ/(3e)`. Over the unramified quadratic resolvent the wild extension, if present, is cyclic of degree three. After best translation the pole order L of t is prime to 3 (or another leading digit can be removed). Root differences are units. Using a power of the translated t times a base uniformizer to get a uniformizer upstairs gives sole lower jump L, hence Swan 2L. If inertia is trivial all negative digits descend. The stable outer component and the elliptic tails give independent polynomial value constraints in degree one; in the degree-two product span one instead tests `p(aᵢ)+rᵢp′(aᵢ)` at order 2kᵢ. Integral Hermite interpolation identifies the extra derivative ideals exactly, giving the lengths. A tame quadratic cannot improve best approximation, by averaging. The decoder uses `0≤Jᵢ≤e` and `3∤Jᵢ` for positive Jᵢ. Full proof includes the inner reductions, annuli, and saturation in the generic image; it does not identify these intersections with an arbitrary unstable model.

**Sharpness.** Over `π³=3` take one tail, `k=u=1, a=0, B=1+x²`; v=1 or 1+π gives J=1 or 2. Both initial lengths are 2, but after tame quadratic they are **5 vs 4**. For the actual ternary benchmark over Q₃ the stable components both reduce geometrically to `Y²=X³+X`; the stable multiplication length is 1, the base intersection length 0. The form `(x+3)dx/(2y)` has stable order 0 and the explicitly defined stopped-disc weight 1/6. The fractional deficit in optimal inner linear correction is 1/3. These last two numbers measure different operations.

Checks: `wild.py` uniformizer discriminant −567, `referee.py` 12545 rational membership tests, `multitail.py` four exact Hermite/Smith models and 28000 decoder cases. Binds to BogomolovMiyaokaYau:108–112,155–172,222–251,280–288; ArtinHolomorphy:27–40 (the same inertia action, not a Swan definition there); HeightConjecture:279–292 and LangSilvermanConjecture:242–258,284–286 (integral multipliers after extension). No global determinant inequality follows.

### B2. Dyadic scale pinned by a trace — proof, §14

For Bolza put `t=x−1, s=√2, η=dx/(2y)`. On the good elliptic legs

`U=t+2/t, V±=y(t±s)/t², V±²=(U+2)(U+3)(U±2s)`

the pulled-back differential is `(t∓s)η`. Both legs have j=8000, discriminant order 6. The stable lattice over a sufficiently large extension is exactly `O·2η ⊕ O·s tη`. The two good elliptic generators span a sublattice of elementary valuations **(0,1)**. Indeed automorphisms on `(η,tη/s)` reduce to swap and a nontrivial shear, forcing homothety by residual irreducibility. The double-cover trace `1+σ*` remains nonzero in the residue module, forcing a primitive pullback and hence the scale. This uses integral functoriality of the Jacobian cotangent lattice. `bolza.py` verifies the maps, matrices, invariants and determinant. Separately E₁ has j=1728, Δ=64, so its potential-good scaling cost is 1/2, not Bolza's 1. This calculation is about stable differential lattices, not every log comparison. Same geometric bindings as B1; also SzpiroConjectureSharp:48–73.

### B3. Minimal constant-target transport — proof, §§04,07,07b,08b

Over the geometric generic parameter of `C_a:y²=x(x−1)(x−2)(x−3)(x−a)` every connected correspondence `C_a ← Y → D` with left projection étale and right projection nonconstant to a fixed genus ≥2 curve has left degree **at least four**. At equality it is the normalized pullback of a Klein-four cover branched at the five fixed labels. There are ten markings, not necessarily ten abstract curves. Conversely every such marking works. For fixed D the exclusions extend outside a finite, not explicitly bounded, set of special parameters.

The proof uses four independent vanishing cycles to rule out constant Jacobian quotients. The trace of Y then spans a pencil on D for the remaining small degrees; a branch of its map to the line must have all indices dividing every index of the corresponding C pencil. Riemann–Hurwitz excludes degrees ≤3 and narrows degree 4 to five doubles or four doubles plus two singles. The latter factors through a rational or elliptic intermediate: two prescribed paired fibres in the rational case, or fixed four-point branch ratio and a prescribed additional image in the elliptic case, force a constant configuration. See §07 for the argument, including the role of the fifth fixed label.

The unique pair omitting 0 and 3 in the two elliptic characters gives **two copies of E₁** with abscissae differing by one. A model is `v²=3(u²−1)(2u²+1)(u²+2)`. The other family in the question needs no such trick: `t=x²−a` projects directly to the fixed Bolza curve and `2h(x)≤h(t)+h(a)+log 2`. No bounded Belyi degree on the moving curve has been assumed. `anchors.py`, `trace.py` verify 60 labelled codes, genus budgets, and the five j-values 1728,21952/9,21952/9,1728,35152/9. Binds to EffectiveMordell:35–52,101–107; EffectiveMordellSharp:73–83,100–112; VojtaConjecture:322–359; EffectiveFaltings:95–105.

### B4. Counting, class groups and the cost of an individual point — proof with named input, §15

For integral a over K, outside primes over 6 let S₁ denote collisions with 0,3 and S₂ those with 1,2. Let T be the normalized log sum of the *odd* fixed hits of a nonbranch point. Then T is the odd support weight of `x−a` there. A degree ≤4 lift to any optimal cover has

`0 ≤ log rd L − log rd K − T/2 ≤ (11/4)log 2+(1/2)log 3`.

Every active prime transmits one bit to the **pair** of twist classes, not two. With `D₀=[K:Q]+#{v|6}+dim Cl(K)[2]`, at most `2^{2D₀}` pairs occur per mask, and the product group rank is at most `4D₀+2m₁+4m₂` for mᵢ active labels in Sᵢ. These are elementary descent results. **Using** the fixed-subvariety quantitative Mordell–Lang estimate `B^{1+rank}` for the one fixed noncoset image in E₁² further gives

`#C_a(K) ≤ 6+2·2^{2D₀} B^{1+4D₀}(1+B²)^{|S₁|}(1+B⁴)^{|S₂|}`.

This is subpower in the multiplicative parameter height for fixed K, not uniform in a. The fixed-subvariety theorem is background, not established here. `collision.py` checks 25 mask identities and 27 nonbranch abscissae covering all four labels. ClassGroupsAndFields:53–68,104–120; UniformMordellCount:62–63; UniformMordellCountSharp:90–111; LangSilvermanConjecture:355–372.

### B5. A one-slope Frey transfer, not a proof of the slope — §§05–06,15

For `x=u/v` take `b=v(u−v)(u−2v)`, `c=u(u−3v)(2u−3v)`, `q=u²−3uv+3v²`. The Eisenstein cube identity `U+V=W` for `U=27b²,V=c²,W=4q³` gives a degree-six map z=U/W. For the same odd cost T, normalized heights satisfy

`h(z)≥6h(x)−C₀`, `rad(z)≤(11/2)h(x)+T/2+C₁`,

with `C₀=6 log16+log108`, `C₁=log1050`. On `C_a`, `T≤4h(a)+log24`. Thus a **restricted** slope 13/12 for z against `rad(z)+log rd K` with constant C gives `h(x)≤13T+26 log rd K+24C+24C₀+26C₁` off the fixed exceptional inputs.

For the Frey curve `y²=X(X−U)(X+V)` choose the quotient by `(0,0)`: `Δ*=−256UVW⁴`, `c4*=16(U²−14UV+V²)`. The weight four is placed on the positive-definite cubic leg. For `4≤s<72/11`, with N the **logarithmic** tame conductor of the quotient,

`logMinDisc−sN ≥ (36−11s/2)h(x)−sT/2−O_s(1)`

over totally real fields. Over all fields substitute `h(j*)` on the left. The margin is 1/4 at 13/2. This works even near a real cusp; arbitrary complex approximations do not admit the same discriminant proof. `frey.py` verifies 15338 primitive samples, the resultant `2^232·3^216` before constant factors, maps and normalization. The four control transports have `v₂(ad)=40,14,28,4` on the **new primitive legs**, not on the supplied minimal models. `packets.py` checks original radicals `53130,53130,2534,210` and factors supplied indices. No modular degree or Selmer calculation is claimed. AbcInequalityRationals:15–18,40; AbcInequalityFields:45–47,57–58,68,76–78; AbcInequalityRelative:25–28,43–58; SzpiroConjecture:39–63,81–85; SzpiroConjectureSharp:112–128,176–201,242–247.

### B6. Non-solvable composita and finite arithmetic jets — proofs of reductions, §§03,09,11–13

For subgroups H,K the compositum factor is the actual orthogonal complement of the two pullback permutation spaces in `C[G/(H∩K)]`; their intersection is the space for the generated subgroup. This works at ramified factors too. For the supplied A5 extension label the nontrivial irreps A,B,C,D by dimensions 3,3′,4,5. U=A+B and U+C are dihedral sign inductions; D is induced from a cubic character. Thus C entire is necessary and sufficient for **all nested quotient and all compositum assertions among its subfields**. A pole forces a coincidence of ζ with `L_U=ζ_{F12}/ζ_{F6}`, the everywhere-unramified quadratic factor. If A has a pole of depth k, the monomial B+C+D has order ≥2k. No converse is asserted.

For entire order ≤1 f,g,h centred at s=2, f nonzero at the centre, put `R=ceil(√n)` and M the n-row horizontal concatenation of the lower triangular coefficient-convolution blocks of `f(2+Rz),g(2+Rz)`; b is the coefficient jet of `h(2+Rz)`. Then

`β²=b*(MM*)^{-1}b`, `lim β^{1/n}/R = 1/ρ`,

where ρ is distance from 2 to the nearest `ord h < min(ord f,ord g)`, or infinity. Interpolation on smaller discs gives one direction; applying a derivative to the residual vanishing to order n at the centre gives the other. The law tolerates absolute scaled entry errors `n^{-4n}`. For `f=s(s−1)Λζ, g=Λ_U, h=1`, a C pole at s₀ forces a limit at least `1/|s₀−2|`. A fixed positive saving below `(n log n)/2` in log β along an unbounded subsequence suffices for both ordinary Dedekind assertions **without ERH**.

This first array needs only splitting data of the quintic: prime-power trace `(2−13r+8r²−r³)/2` for r roots over the residue extension, and 2 on inertia invariants at P. Theta inversion truncates the coefficient requirement to `P² n⁴` asymptotically; §11 proves the error estimate, not a practical runtime. For a directed test `p→q` use `(p,p′;q)`. Two opposite tests on completed `A+C+D` and `B+C+D` suffice additionally for A,B: order imbalance ≤1 and nonnegative sum force both integer orders nonnegative. For spin `X,X′,Y,Z=2,2′,4s,6` write `u,v,g,h` for completed factors of `X+Y+Z,X′+Y+Z,Y+Z,Z`. The five further tests

`u→v, v→u, h²u→gv, h²v→gu, g³→huv`

suffice for all spin signs. The elementary argument and row-deletion witnesses are in §12. The oriented and binary rows require the appropriate additional Frobenius data. Their maximal coefficient horizon with fixed functional-equation data is `P⁴ n⁷`. No jet saving was established. A per-scale counterexample in §13 has identical scalar boundary symbols and norms bounded versus order `R^{n−1}`; even the Gram differences lie in two boundary entries.

`groups.py` verifies primality, h's discriminant 1760557681, five real roots and cycle witnesses at 2,3,17,101; f's **polynomial** discriminant is `P⁴·6151²`. The stipulated subfield and minimal lift identifications remain inputs. `chars.py` checks all 76 subgroup profiles, the induced character library, and C₃ conductor powers `(0,2,2,2,4;2,2,2,4)` with the stated inertia. `spin.py` checks 13992 formal tuples, 647 passing and five deletion witnesses. `jets.py` verifies the U coefficients through 128 and exact rational test matrices; `boundary.py` and `referee.py` check the phase obstruction. Bindings: ArtinHolomorphy:27–51, DedekindConjecture:10–22, ExtendedRiemannHypothesis:8–12 and ClassGroupsAndFields:53–68. Analytic proofs use classical Brauer–Hecke theory, the explicit formula and standard Mellin inversion, not the conjectures being tested.

### B7. Diagnostics and killed transfers — §§02,10,13,16

* Given line support, the `n^{3/2}` log-scale four-box prime sampler has exact excess mean square `Σ m(m−1)b_h²` over its conductor/gamma baseline. Each pole of depth k costs at least `k(k+1)` in the small-width limit. Coincidences of ζ and U give nonnegative mixed terms, a noncentral coincidence costs at least 2. The prior subexponential-energy gate is itself line-strength. `shells.py` verifies the finite trace and spline algebra, not the analytic upper bounds.
* For dual-number prime velocities the transverse image is exactly `(abc/rad(abc))K·Z` with the explicit minors and translation period in §02. Small projected velocities just repackage asymptotic abc. Small **individual** velocities fail for `1+p=2^j·m` along the least-prime progression construction of §16 (Linnik input). The six-edge scalar incidence word is exactly the order-three puncture permutation after rescaling. Four-step normalized products come in complementary pairs. No sum–product growth proved. `packets.py`, `referee.py`. EffectiveSubspace:33–40,61–68; ErdosSzemeredi:43–54; SkolemProblem:20–37,69–86,124–129; FourTermEquation:22–27 are nearby targets, not consequences.

## List A — open inputs, hostile audit, limits

### A1. Smallest live tests

1. **R-J (Dedekind first).** For the arithmetic ζ,U array of B6, prove that the distance of the first row from the span of the remaining rows is at least `n^{−(1/2−δ)n}` for some δ>0 on an unbounded subsequence. For target 1 it is `1/β`. Test the relative phase of the two coefficient columns, not just their boundary norm. This is stronger than the absence of a C pole. Even a true common zero would not disprove Dedekind. Two more imbalance bounds, then five spin bounds, are separate targets.
2. **R-F (height first).** On the sextic packets alone prove `h(j*)≤(13/2)(N+log rd K)+C` with a field-degree-controlled C, or its totally real minimal-discriminant version. For the weaker problem of bounding a point of `C_a`, only inputs with the given collision mask are needed. Alternative: the 13/12 inequality with explicit transfer in B5. This does not prove the full rational abc exponent or all-degree Mordell constants.
3. **R-W (wild interaction).** Take centres permuted as the three roots of `a³+3⁴a+3⁵=0`, B=1+x² and inner m=4, common unit pair u,v in B1. Compute the multiplication torsion after tame quadratic as u,v vary; does it determine the inner jumps over the centre splitting field? A counterexample with the same torsion and different jumps is equally decisive. A tempting two-centre example `0,9` instead rescales to a split Hermite calculation (§18). The problem is ramified descent, not just nonunit separation in a badly chosen coordinate.

### A2. Hostile anti-circularity matrix

| Target | What survives | What does not follow |
|---|---|---|
| ABC / modularity | Explicit radical budget, real-definite isogenous leg, exactly computable tangent index | No unconditional 13/12 input, no tower threshold, no bound on actual new congruence support. Supplied high/low/anti/wild indices were not derived from modular forms. A fixed-power diagnostic is not the asymptotic theorem. |
| Weil positivity | A sparse excess *identity* and finite group cost witnesses | Nonnegativity is automatic, whereas the useful bound is an **upper** gap. No universal positivity for the explicit formula was deduced. Formal critical-line vectors are not realizations. |
| ERH | Subexponential single-width energy detects off-line logarithmic poles via Laplace transform | This is a line-strength requirement. No closed upper estimate and no certified zero census. The jet route uses no such gate, but still has unsolved matrix bounds. |
| Artin | Actual abelian inductions, explicit stronger collision tests, exact sufficient five-row reduction | Nontrivial analytic estimates remain even for the supplied finite extension; the binary Frobenius orientations and the given lift's sign are not inferred from the quintic. No general entire extension of the Euler product. |
| Dedekind | Actual permutation complement, ordinary bottleneck and polynomial-length data obstruction | Failure of a sufficient jet test need not be a pole; absence of common zeros is not known. The theorem is not proved for arbitrary pairs of intermediate fields. |
| GEOM | Minimal generic étale transport, local integral lattices, tame costs, rank masks | No universal low-degree map on each moving curve, no global Arakelov estimate, no uniform count independent of support, no inferred equality between stable and unstable models. Q₈ inertia and Bolza's supplied 11/8 one-factor log cost were not independently established. |

The standard background used for the arguments includes Riemann–Hurwitz, Riemann–Roch, stable reduction, Picard–Lefschetz monodromy, the semistable Picard–Néron lattice identification, local differents and ramification groups, the elementary ideal-class/Kummer sequences, and the classical analytic facts identified above. The rank-dependent count and the individual-velocity counterfamily explicitly use quantitative Mordell–Lang for a fixed subvariety and Linnik respectively. Their inputs were not proved by the scripts. No bibliographic novelty search was undertaken.

### A3. Forty-one-file accountability

The table groups **all** `Statement` start lines, checked from member text by `referee.py`; it is a boundary on scope, not a claim to have checked all formal definitions or proved any `statement`. No file or body name match for the three prime-problem identifiers listed in the brief. There is no additional hidden prime-gap deliverable.

| Cluster | Members and `Statement` starts | Remaining gap |
|---|---|---|
| Radical and elliptic | AbcInequalityRationals:46; AbcInequalityFields:82; AbcInequalityRelative:67; SzpiroConjecture:188; SzpiroConjectureSharp:249 | B5 transfer only. |
| Geometry / heights | BogomolovMiyaokaYau:320; VojtaConjecture:384; HeightConjecture:303; LangSilvermanConjecture:376 | B1–B4 are local or family-specific. |
| Curves | EffectiveMordell:106; EffectiveMordellSharp:121; MordellPlaneCurves:67; SharpMordellConjecture:782; UniformMordellCount:70; UniformMordellCountSharp:113 | Neither arbitrary plane models nor degree-only counts. |
| Finite representation / analytic | ArtinHolomorphy:57; DedekindConjecture:22; ExtendedRiemannHypothesis:8; ClassGroupsAndFields:137 | B6–B7 and the B4 class-group cost do not supply their global estimates. |
| Varieties and special loci | BombieriLangConjecture:223; BombieriLangHeights:424; BombieriLangHypersurface:190; UniformBombieriLang:99; EffectiveFaltings:119; EffectiveFaltingsCosets:428; ZilberPinkConjecture:310; ZilberPinkHeights:392 | One fixed noncoset, no general excision or height bounds. |
| Arithmetic moduli | EffectiveShafarevich:99; ShafarevichVarieties:240; TorsionConjecture:85; SerreUniformityQuestion:105 | No uniform equations, torsion bound or large-image theorem. |
| Approximation / recurrences | EffectiveRidout:50; EffectiveRoth:24; EffectiveSubspace:72; SkolemProblem:172; SkolemPositivity:201 | Local periodic sequences and finite jets are not a general threshold or decision algorithm. |
| Additive and polynomial | ErdosSzemeredi:60; FourTermEquation:34; FueterPolyaConjecture:279; FueterPolyaExplicit:16; PolynomialValues:53 | Circuit identities do not establish density, height bounds or injectivity. |

**Overall:** no end-to-end proof. The reusable positive outcomes are the local decoding theorem with a sharp separation example, the generic étale rigidity theorem with a fixed CM realization, and the explicit Frey and arithmetic-jet implications. Their remaining hypotheses are genuinely separate.
