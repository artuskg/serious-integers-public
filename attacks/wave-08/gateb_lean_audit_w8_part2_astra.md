# Stage B · Gate B Lean audit 15 · Wave 8, part 2

**Mechanical Gate B passes for W8-02r, W8-03r and W8-04r at `5132527e65c85e5d52dc0b991eeb6a24890099c6`.** The pinned corpus contains **57/57 tracked modules, 45,879 physical lines and 6,897 stored declarations**. This batch adds **3,053 lines, 542 declarations and 423 kernel theorems**. All three kernel replays passed. The specification verdicts apply to individual theorems. [Prior 54-module receipt](gateb_lean_audit_w8_part1_astra.md#L1-L14) · [Promotion criteria](../../tools/spec_integrity_checklist.md#L20-L44)

| Slot | Public theorems using an archive definition | Specification verdict |
|---|---:|---|
| [W8-02r](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean) | 6 of 41 | Direct local Artin interfaces, including a one-dimensional positive witness. The finite certificates establish a Cartier matrix, counterfeit tests and a corrected group obstruction. A concrete incoming homomorphism refutes the original lock’s universal triviality claim. |
| [W8-03r](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean) | 2 of 31 | Two conditional consequences of extended RH for Dedekind zeta. The other 29 results cover the explicit curve, integer recurrence, inequalities and analytic controls. The normalized comparisons admit arbitrarily large `m` at `x = 1`. |
| [W8-04r](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean) | 16 of 32 | Direct Bochner integrability and height, sharp wild bounds and exact local orders on a rational `j = 0` family. The arithmetic Tamagawa estimate has a genuine counterexample at `k = 8` under the weaker premise. Applying the positive bound to the archive requires control of its actual subgroup indices. |

The Gate-A v3 classification covers all 104 public theorems. **24 are [lean-direct] and 80 are [lean-helper].** All three files use concrete Mathlib or archive objects. The open bridges concern what those objects represent. In particular, the integer recurrence, normalized budget and finite group tables each need an additional arithmetic identification to support the wider claims. [Gate-A v3 concrete-type rule](../../tools/spec_integrity_checklist.md#L20-L38)

## Custody, toolchain and complete census

The original TAR has 346,624 bytes and SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Before and after the audit each of its **41 unique regular members** was read from the TAR and compared byte for byte with the corresponding working source and the blob at the pin. The set of Lean files under the extraction matched the member set exactly. One pre-existing ignored cache file also occupied that directory tree outside the TAR member set. All three candidates matched the supplied hashes, Git blobs and actual inputs to the compiler. The four imported archive sources were rebuilt in a fresh cache. Its four source copies and four hash stamps matched the TAR. [Archive catalogue](../../wiki/pages/01-lean-forensics-catalog.md) · *Archive compiler* *(private archive)*

| Candidate | Lines | Bytes | Source SHA-256 before and after |
|---|---:|---:|---|
| W8-02r | 1,105 | 35,604 | `585441184509fdc7726c8e542c1c7f3851181aaae5b91b90a852e6d701583df5` |
| W8-03r | 322 | 13,089 | `9418b9e459f909d691a1db7c6b14aa0bf78173f8abb3fe7e971fe99cb8dd1eef` |
| W8-04r | 1,626 | 71,702 | `6ce92e0fbea785d8aae075747236738d30bbe15ad4a1b754530619d319ed4e98` |

| Slot | Archive source and positive control | Source SHA-256 |
|---|---|---|
| W8-02r | [ArtinHolomorphy.statement](../../statements_only/statements_only/ArtinHolomorphy.lean#L57-L60) | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` |
| W8-03r | [ExtendedRiemannHypothesis.statement](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L6-L14) | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` |
| W8-04r | [SzpiroConjectureSharp.statement](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L237-L253) | `b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9` |
| W8-04r | [AbcInequalityRationals.statement](../../statements_only/statements_only/AbcInequalityRationals.lean) | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |

The W8-03r header and TAR identify `ExtendedRiemannHypothesis`. The shorter `RiemannHypothesis` in the audit brief has no corresponding TAR member or archive placeholder. All **four actual endpoints** returned `sorryAx` in both checks. The rational abc import in W8-04r supplies a positive control. Its definitions occur in none of the candidate declaration dependency paths. [W8-03r imports](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L1-L6) · [W8-04r imports](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L1-L7)

The compiler identified Lean `4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib’s source checkout and its pinned dependency manifest identified `d13f23b723b8a846827a245b89c10fc7d3f11612`, the `v4.34.1` toolchain bump. The pinned toolkit SHA-256 is `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9`. Each unchanged module ran through `python3 tools/lean_4341_toolkit.py compile <file> --timeout 240` with a separate output directory. `leanchecker -v` replayed the named candidate object. Times below are per-phase elapsed seconds measured by the toolkit. *Build and replay implementation* *(private archive)*

| Slot | Public + private source theorems | Kernel theorems / all stored | Compile / replay / scan (s) | Replayed object SHA-256 |
|---|---:|---:|---|---|
| W8-02r | 41 + 33 | 189 / 277 | 57.407 / 51.327 / 6.353 | `42ce2d189155ee4b532523b0db19fae919ccea7c11c3e382db39369408c0f6dd` |
| W8-03r | 31 + 0 | 55 / 68 | 5.308 / 4.453 / 6.171 | `380e57a89e0bf8a20ea8f3d4052c35393935cc1975f122059ad7a2e124b3fa98` |
| W8-04r | 32 + 46 | 179 / 197 | 39.792 / 33.565 / 8.041 | `c79ae396db7a660a2fd33d03399b1711764540f590cc456db1cfc6adb8999617` |
| **Total** | **104 + 79** | **423 / 542** | **All nine phase exits 0** | **0 candidate errors and 0 warnings** |

`Lean.collectAxioms` covered every stored name, including private and generated declarations. The traversal followed references in types and bodies from every root. **Zero** roots used `sorryAx` or a custom axiom, and **zero** paths reached an archive `.statement`. The allowed set was `propext`, `Classical.choice` and `Quot.sound`. A separate Lean program enumerated the serialized constants anew, issued real `#print axioms` commands using their kernel names, and matched the axiom sets **542/542** by name. All **104/104** public source commands also matched. A two-theorem test imported a real archive placeholder through a private theorem. Kernel replay accepted that object, then the audit returned exit 1, reported `sorryAx` on both roots and named `ExtendedRiemannHypothesis.statement`. *Stored-declaration scanner* *(private archive)*

The serialized tables contain zero axiom declarations and zero constants with Lean’s `isUnsafe` flag. Five compiler-generated constants carry `isPartial`, the `_unsafe_rec` implementations of `Cartier.lmul`, `Cartier.lpow`, `Cartier.inflate`, `honda` and `scanOdd`. A separate reachability check from all **537** total declarations found no path to any of those five through proof terms or types. They were included in the 542 axiom checks. All three sources cap heartbeats at 1,600,000. W8-03r and W8-04r explicitly turn off both implicit-binder options. W8-02r sets the heartbeat cap alone. [Cartier recursions](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L71-L111) · [Honda recurrence](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L52-L59) · [Binary scan](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L728-L742)

At audit start, `git ls-files 'attacks/lean_direct/*.lean'` and the pinned tree agreed on all 57 paths. Each of the 54 old source blobs was byte-identical to its Audit #14 version at `a1a5122a899d4527745fd451af3eee9ba7e4c837`. Matching **all 57 paths and SHA-256s** to successful per-module stored-declaration receipts reproduced the totals independently of the previous subtotal. The earlier receipts contribute 6,355 declarations and 42,826 lines. The shared branch advanced into Wave 9 during inspection. The final inventory used a separate index loaded from the requested commit. [Audit #14 census](gateb_lean_audit_w8_part1_astra.md#L12-L19)

## W8-04r · Height, Tamagawa, wild reduction and exceptional j

**[lean-direct] The content of `Audit13.nonsingular_integrable` and its unconditional elementary height consequence are now in the tracked corpus.** `integrable_inv_norm_twoCubic` proves global Bochner integrability for every complex Weierstrass equation with `Δ ≠ 0`. The archive cubic factors as `4(x−a)(x−b)(x−c)`. Its two-torsion discriminant is `16Δ`, so partial fractions reduce local integrability at the three distinct roots to that of `1/‖z‖` in real dimension two. The tail is bounded by `16(1+‖z‖)⁻³`. Almost-everywhere positivity away from the finite root set then proves `curveArea_pos_of_disc_ne_zero` for the archive’s `2 * ∫ x, ‖twoCubic W x‖⁻¹`. [Analytic proof](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L24-L201) · [Archive definitions](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L89-L95) · [Audit #13 scratch result](../wave-07/gateb_lean_audit_w7_batch2_astra.md#L92-L100)

`faltingsHeightInt_le_elementary_unconditional` takes only `W : WeierstrassCurve ℤ` and `W.Δ ≠ 0`. Put $M=\max(1,|c_4|^3,|c_6|^2)$ and $B=M^{1/12}$. On the translated disc of radius $B^2/6$, the depressed cubic has norm at most $B^6/27$. Integrating gives `curveArea ≥ B⁻²`, hence the archive height is at most $(\log M)/12$. `overRationals_conj1_implies_conj2` takes the exact archive first maximum, including $1728|\Delta|$, bounded by $B^{12}$ with $B\ge1$, and returns `faltingsHeightInt W ≤ log B`. Supplying that bound at the archive’s prescribed `sizeRoot` is the remaining arithmetic input. [Disc estimate and height](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L203-L332) · [First-to-second conjunct](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L334-L359) · [Rational target](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L241-L247)

`cusp_nonintegrable` uses the all-zero complex model. Its cubic is `4x³`. The radial integral has a multiple of $r^{-2}$ near zero, so integrability genuinely fails. The pointwise convention `0⁻¹ = 0` cannot remove the divergence. The same audit proved that the cusp’s archived area equals zero. The bare height inequality has a larger formal domain. On every integral model it follows by cases on integrability. In the integrable case the tracked Wave 7 comparison applies. In the other case Mathlib’s Bochner integral defaults to zero, and `Real.log 0 = 0` gives a zero height and a nonnegative right side. That independently replayed strengthening relies on totalization. The nonsingular integral and positive area in W8-04r provide the analytic content. [Cusp proof](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L361-L385) · [Earlier conditional height export](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L219-L227)

**[lean-helper] The five Tamagawa theorems prove the locked arithmetic statements.** For $D>0$, $k\ge1$, and $c : \mathbb N\to\mathbb N$, `tamagawa_divisor_bound` assumes $c_p\le\max(1,v_p(D))$ and $c_p=1$ at every good prime. The second premise explicitly reduces the finprod to the prime divisors of $D$. Small primes $p<2^k$ are charged a bounded factor and large primes are absorbed by $p^{v_p(D)}$. The conclusion is $\prod c_p\le(2k)^{2^k}D^{1/k}$. `tamagawa_divisor_bound_of_B` substitutes $D\le B^{12}$ for $B>0$. With `max 4` in the local premise, `tamagawa_max4_bound_k1` gives $4D$ and `tamagawa_max4_bound_k2` gives $256\sqrt D$ for **every** permitted $D,c$. All nonnegative values, including zero at bad primes, are covered. The archive defines the required factors as indices of closures of subgroups of local points. Identifying `c` with those indices and proving the premises is a separate mathematical assertion. [Finprod and general bound](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L410-L552) · [Cases 1 and 2](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L554-L677) · [Actual localIndex and product](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L221-L232)

**The obstruction in `tamagawa_max4_failure_at_eight` fixes $k=8$ and gives a positive, squarefree witness.** For $0\le i<2^{14}$ the sieve tests $2i+1$. `isOddPrimeFast_prime` proves that every accepted integer in this range is prime. Up to 181 it checks a certified list. Beyond 181 an odd composite under 32,768 has an odd least prime factor below 182, and the complete small-prime list would reject it. The proof needs only this one-way implication on the stated domain. `scanOdd_spec` identifies both outputs with the exact cardinality and bit sum on a disjoint union of two half-open intervals at each recursion. `scanOdd_cert` uses kernel reduction. [Primality proof](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L679-L717) · [Scan specification and certificate](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L719-L781)

An independent sieve gives **3,511** odd primes from **3 to 32,749**. For $S$ this set, let $N=|S|$, $D=\prod_{p\in S}p$, and $E=\sum_{p\in S}(\lfloor\log_2(p^2)\rfloor+1)=95{,}479$. The certificate is **111,863 < 112,352**, a margin of **489**. Each $p^2\le2^{\mathrm{bitBound2}(p)}$, hence $D^2\le2^E$. `pow_lt_of_bit_ineq` squares both sides and gives $16^{8\cdot256}D<4^{8N}$. Setting $c_p=4$ on $S$ and $1$ elsewhere makes the archive-independent finprod exactly $4^N$. Taking the eighth root proves the strict failure $16^{256}D^{1/8}<\prod c_p$. The good-prime condition holds, and every selected exponent equals one. Here `D` is a product of 3,511 distinct primes and the factors greater than one have finite, nonempty support. [Bit inequality and injection](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L783-L846) · [Existential witness](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L848-L903)

**[computed] Eight is also the first failing positive integer for this arithmetic envelope.** The committed Lean file covers $k=1,2,8$. I independently resolved $3\le k\le7$ by exact integer comparisons, including nonsquarefree $D$. After raising to the $k$th power, the worst ratio is the product over primes of $\max(1,\max_{a\ge1}\max(4,a)^k/p^a)$. Primes $p\ge4^k$ contribute one because $\max(4,a)\le4^a$. For $a\ge A=\max(4,2k)$, successive ratios are at most $((A+1)/A)^k/p\le1$ for each tested $k$. The numbers of contributing primes for $k=1,\ldots,7$ are **2, 6, 18, 54, 172, 564, 1,900**. At $k=7$ the prime 2 attains its maximum at exponent ten. All seven products are strictly below $(2k)^{k2^k}$. The exact calculation appears below. [Scope of the committed cases](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L554-L600) · [Fixed obstruction](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L848-L857)

**[lean-direct] The wild exponents 21 and 16 are sharp for the archive’s global minimality predicate.** `SzpiroConjectureSharp.Corollaries.IsGloballyMinimal` quantifies over every rational variable change and every integral comparison model. Under this predicate, `Δ ≠ 0` and the two invariant-nonzero assumptions, `globallyMinimal_two_adic_gcd_bound` excludes `2^22 ∣ invariantGcd W` and `globallyMinimal_three_adic_gcd_bound` excludes `3^17 ∣ invariantGcd W`. `c4_two_adic_gap` proves that `2 ∣ c₄` forces `16 ∣ c₄`. `c4_c6_three_adic_implication` proves `3 ∣ c₄ → 27 ∣ c₆`. These two congruences are unconditional Mathlib-model helpers. If $2^{22}$ divides $g=\gcd(|c_4|^3,|c_6|^2)$, then `256 ∣ c₄` and `2048 ∣ c₆`. At 3 the analogous thresholds are `729 ∣ c₄` and `19683 ∣ c₆`. The reducers construct an integral model and a literal `VariableChange ℚ`, verify all five coefficients and obtain $\Delta=2^{12}\Delta'$ or $\Delta=3^{12}\Delta'$. For a nonsingular model this strictly decreases the absolute discriminant. The argument handles general $a_1,a_3$. The gcd also divides $1728\Delta=c_4^3-c_6^2$. [Congruences and 2-reducer](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L907-L1012) · [3-reducer and wild bounds](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L1014-L1147) · [Archive minimality](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L37-L41)

| Witness | $(c_4,c_6,\Delta)$ | Minimality test and attained exponent |
|---|---|---|
| `W₂ = ⟨0,0,0,8,64⟩` | $(−384,−55296,−1802240)$ | A discriminant-reducing inverse scale would be $v=\pm1/2$, giving $c'_4=-24$, which violates the 2-adic gap. The gcd has $v_2=21$. |
| `W₃ = ⟨0,0,0,729,243⟩` | $(−34992,−209952,−24820420464)$ | All four possible inverse scales $\pm1/3,\pm2/3$ give $3\mid c'_4$ but $27\nmid c'_6$. The gcd has $v_3=16$. |

`W₂_globallyMinimal` and `W₃_globallyMinimal` exclude every smaller integral isomorphic model. The denominator of $v$ raised to the sixth power must divide $|c_6|$, allowing the finite lists above and accounting for the fractional numerators at 3. The [lean-helper] results `W₂_invariants` and `W₃_invariants` give the two listed invariant triples, `W₂_disc_ne_zero` and `W₃_disc_ne_zero` certify nonsingularity, and `W₂_gcd_exact` and `W₃_gcd_exact` give the attained exponents. [Exact invariants and gcds](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L1149-L1165) · [Scale classification](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L1167-L1270) · [Global minimality](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L1272-L1339)

**Sharp hypotheses.** `W.Δ ≠ 0` is essential for both uniform wild bounds. The integral model `⟨0,0,0,−3888,93312⟩` has zero discriminant, both invariants nonzero, and $g=2^{24}3^{18}$. It satisfies archive minimality by $0\le|\Delta'|$. I replayed this counterexample against the new `invariantGcd`. The two premises `c₄ ≠ 0` and `c₆ ≠ 0` can **both be removed**. The committed proofs use them in the factorization of a nonzero integer. When an invariant equals zero, every requested prime power divides it. A separate kernel-replayed proof split this case before factorization and invoked the same two private reducing-model theorems. It proves both bounds for **every** nonsingular globally minimal integral model, including $j=0,1728$. The strengthened signatures are audit results outside the 57-module census. [Published hypotheses and proof](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L1079-L1147) · [Singular counterexample](../lean_direct/Wave8_E09_WildAndTamagawa_Obstructions.lean#L21-L70)

**[lean-direct] Exact local and global exceptional-$j$ results on one infinite family.** `primeModel p` is $y^2=x^3+p$ over $\mathbb Q$. Three [lean-helper] computations determine its invariants. `primeModel_disc` gives $-432p^2$, `primeModel_disc_ne_zero` proves nonvanishing for every prime, and `primeModel_c4` gives zero for every natural `p`. The [lean-direct] equality `primeModel_j` gives `jInv = 0` for every natural `p`, including zero by totalized division. The substantive local and global exports take `p : Nat.Primes` and `5 ≤ p.val`. `primeModel_minDiscOrd` attains the archive infimum with the displayed integral model. All the orders below are less than 12, and integral changes shift the order by a multiple of 12. `primeModel_condExp` uses the archive’s three-way definition. Vanishing $c_4$ is preserved under every admissible change and rules out its multiplicative branch. [Archive order, exponent and sums](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L47-L73) · [Invariants and attainment](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L1343-L1409) · [Valuations and local exports](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L1450-L1539)

| Rational prime `q` | 2 | 3 | `p` | Every other prime |
|---|---:|---:|---:|---:|
| `minDiscOrd` | 4 | 3 | 2 | 0 |
| Archive `condExp` | 2 | 2 | 2 | 0 |

`primeModel_local_bound` thus gives $D_q\le6f_q$ even at 2 and 3 for this archive exponent. `primeModel_tame_minDiscOrd` gives the exact `if q = p then 2 else 0` for $q\ge5$. At the unique bad tame prime, `primeModel_bad_tame_bound` gives $D_p=2\le10<12=6f_p$. A universal strict inequality would fail at good primes where both sides are zero. `primeModel_logMinDisc_le` uses the archive’s `finsum` and the equality of the two weighted supports. Its proof includes the generic branch where both infinite-support finsums default to zero. Independently, Lean confined both actual supports to $\{2,3,p\}$, evaluated the prime-ideal norms, and replayed the exact formulas
\[
\log\mathrm{MinDisc}=4\log2+3\log3+2\log p,\qquad
\log\mathrm{TameCond}=2(\log2+\log3+\log p).
\]
Both values are positive. This gives a nonvacuous global check for every prime `p ≥ 5`. Its scope is this rational `j = 0` family. Other exceptional curves, `j = 1728` and arbitrary number fields still require field estimates. [Global proof and both branches](../lean_direct/DirectArrow_W8_E09_Area_Tamagawa_WildBounds.lean#L1541-L1592) · [Full field targets](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L108-L128)

**E09-Joint remains open at 33 pinned generating SCCs.** The first rational conjunct still needs a positive coprime abc triple in the nondegenerate case, separate estimates when either invariant vanishes, and a bound tied to the actual conductor, including the `sInf (oggValues E)` comparison and the prescribed `sizeRoot`. The analytic implication to the second conjunct is now tracked. The third requires `localIndex = 1` at good primes and sufficiently strong bad-prime estimates, or another bound on the literal product. The `max 4` counterexample prevents a deduction from that envelope alone. Across number fields the corrected tame and wild radical sums, general exceptional cases, and the absolute $j$-height and naive-height estimates must yield all three clauses with the archive constant. A proof of `SzpiroConjectureSharp.Statement` from `AbcInequalityFields.Statement` and `AbcInequalityRationals.Statement` together would reduce the count to 32. The sharp-to-ordinary transfer was already available. [Pinned graph](../../wiki/pages/10-verified-building-blocks.md#L855) · [Prior obligations](../../wiki/pages/10-verified-building-blocks.md#L969-L971) · [Earlier conductor scope](gateb_lean_audit_w8_part1_astra.md#L90-L97) · [Literal target](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L221-L251)

## W8-02r · Cartier, golden factors, A₅ and the Artin interface

**[lean-helper] Cartier (nine public theorems).** `source_fifth_power` and `source_coefficient` reconstruct $G^5$ in $(\mathbb Z/11)[X]$ from actual polynomial arithmetic, where $F=X^{11}-X$, $H=X^{20}+3X^{15}+10X^{10}+8X^5+1$ and $G=H^3+2F^5$. List multiplication, powers, inflation by $X^5$ and coefficient lookup have polynomial correctness lemmas. `M_source` checks every coefficient of the $29\times29$ matrix at index $11(i+1)-(j+1)$, with an explicit zero when the index would be negative. `M_U` and `M_Up` give $MU=7U$ and $MU'=4U'$. `U_minor` and `Up_minor` exhibit nonzero three-row minors 8 and 4. `generator_actions` verifies all four intertwining identities for the two displayed generators. `projected_negative_control` gives $(MU)_{8,0}=10\ne0$. An independent polynomial expansion and matrix multiplication reproduced the minors, eigen-equations, actions and nonzero entry. The formal results exhibit invariant three-dimensional subspaces. Identifying these with cohomological isotypic components, proving their full multiplicities, or obtaining an Artin factor would require further theorems. [Source reconstruction](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L25-L205) · [Subspaces and minors](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L207-L263) · [Actions and control](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L265-L304)

**[lean-helper] Golden (seven public theorems).** `phi_relations` works in `QuadraticAlgebra ℤ 1 1` with $\phi^2=\phi+1$, $\phi+\phi'=1$, $\phi\phi'=-1$ and $(\phi-\phi')^2=5$. In the square-zero jet algebra, `original_jet_certificate` multiplies the conjugate factor by its inverse and computes the genuine and altered linear coefficients as $\sqrt5$ and 0. `mod11_separation` sends $\phi$ to 8 and 4 in the two reductions, giving genuine coefficients 4 and 7 and altered coefficients 0 and 0. `quartic_norm` proves $QQ'=1-11X^2+121X^4-1331X^6+14641X^8$, and `quartic_difference` gives $Q-Q'=-11\sqrt5X^2$. `quartic_mod11` sends both quartics to 1 for every ring homomorphism to `ZMod 11`. `mod121_control` uses the lift $\phi\mapsto85$, giving $\sqrt5\mapsto48$ and $11-11\sqrt5\mapsto88\ne11$. This last result compares explicit scalars. Identifying them with a geometric Frobenius-square trace is another step. [Jet and reductions](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L308-L358) · [Quartic identities and lift](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L374-L430)

**[lean-helper] RationalWitness.** `rational_pair_product` multiplies the two explicit elements of `RatFunc ℝ`. Their opposite quartic ratios cancel, preserving $L(\sqrt5)L(-\sqrt5)$. Both denominators are nonzero because each evaluates to 1 at zero. The equality of products alone would also hold for a trivial ratio. An independent gcd computation in $\mathbb Q(\sqrt5)[X]$ found gcd 1 between each numerator and its degree-four denominator, verifying that the two displayed alternatives really have uncancelled complex poles. The committed theorem establishes paired-product cancellation. The first-order jet and this even-quartic modification are different counterfeit tests. A Weil-circle realization, preservation of all subfield zetas or all-degree place counts, and a factor for a number-field representation do not follow from that equation alone. [Explicit functions and cancellation](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L434-L469)

**[lean-helper] GroupTheory (18 public theorems).** `doubleSwap_controls`, `unit3Hom_nontrivial` and `false_residue_target` give a genuine incoming homomorphism $(\mathbb Z/3)^\times\to A_5$ whose value at $-1$ is the nonidentity double transposition $(01)(23)$. This refutes the original universal requirement even for `N ≥ 1`. `A5_perfect` and `A5_to_abelian_trivial` prove the valid outgoing statement for every commutative group. `cycle5_controls` gives a nonidentity cycle of fifth power one. `no_even_conjugator` forces any conjugator from the shift $i\mapsto i+1$ to its square to be $i\mapsto2i+k$, which has odd sign. `five_classes_distinct` concludes `¬ IsConj cycle5 (cycle5^2)`, while `even_inverse_control` exhibits the even permutation $i\mapsto-i$ for the fourth power. The nonconjugacy theorem distinguishes the two named classes. [Incoming counterexample](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L475-L499) · [Conjugacy and perfectness](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L501-L592) · [Original lock](web_ui_prompts/prompt_w8_02_6pro_a5_cartier_manin_and_nonabelian_cm_place_obstruction.md#L55-L68)

`enumA5` enumerates $5\cdot3\cdot4=60$ elements in the actual `alternatingGroup (Fin 5)`. The image of 4 determines the first coordinate. The 12 stabilizer choices are injective. To prove surjectivity the proof removes the 5-cycle component, then an element of the Klein four-group, leaving an even permutation fixing 3 and 4 and hence a power of the 3-cycle. `signed5Fast` tests the parity of six inversions in the orbit of 0 for a nonidentity element of fifth power one. Its equality with `signed5Z`, defined by **existential conjugation in the actual group**, is kernel-decided over the whole finite parameter space and transported by the bijection. Reindexing `table_cross` uses that same bijection for the sum. An independent computation through all even permutations found two disjoint classes of size 12 and checked all 3,600 products in the correlation identity. [Bijection](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L638-L775) · [Fast classifier and certified transfer](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L778-L854)

`table_characters` verifies sum and difference of two **explicit class functions**, including $\chi_3-\chi'_3=\sqrt5\,s$ for `s = signed5Z`. It supplies no representation whose character is either function. `signed5_controls` gives $s(1)=0,s(c)=1,s(c^2)=-1$. `table_cross` checks $\sum_x t(x)s(gx)=20s(g)$. `delta_crossCorrelation` and `central_signed_cross` give two asymmetric realizations. `autocorrelation_at_one_nonnegative` and `no_autocorrelation_of_zero_identity` use the sum of real squares at the identity. Its vanishing forces every weight to vanish, contradicting $s(c)=1$ in `signed5_not_autocorrelation`. `scalar_semilinearity_forces_identity` cancels a **nonzero scalar** in a commutative field under the hypothesis $\pi a=\sigma(a)\pi$ for every $a$. At $\pi=0$ any automorphism satisfies the equation. A universal CM reciprocity or theta obstruction would need additional arithmetic structure. [Class functions](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L594-L617) · [Table identities and correlations](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L823-L891) · [Autocorrelation and scalar lemma](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L893-L944)

**[lean-direct] SourceInterface (six public theorems).** `identity_isFrobeniusAt` proves the archive residue-field condition at every height-one prime for the identity extension `L = K`. In `baseTrivialRep_inertiaInvariants` the full line is fixed. `baseTrivialRep_isEulerFactor` exhibits the prime above `v`, its comap, the identity Frobenius and the identity on that line. Its determinant gives exactly $1-z$. `source_nonvacuity_control` specializes to the rational prime 11 on the line ℂ. Its second conjunct is the scalar fact `(1 : ℂ) ≠ 0`. The Euler-factor conjunct carries the arithmetic content. In arbitrary extensions, `source_eulerFactor_at_zero` evaluates the archived determinant at zero to give `P 0 = 1`, and `source_zero_function_rejected` excludes the identically zero function. In scratch Lean I characterized every factor for this particular representation as `P = (fun z => 1 - z)`. At the rational prime 11 the constant-one function satisfies `P 0 = 1` and fails this factor test. The committed file supplies the zero-function control. The archive’s `ArtinConjecture` requires an element acting nontrivially. The positive control has trivial action at every element. There is no instantiated nonabelian Galois extension, degree-three representation, identification with the Cartier calculations, or holomorphy proof. The six local results pass on their exact types. [Archive predicates and full conjecture](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51) · [Frobenius, invariants and Euler factor](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L953-L1016) · [Positive and negative controls](../lean_direct/Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean#L1018-L1055)

## W8-03r · All 31 public theorems

Only `erh_completion_no_offline_zero` and `erh_shifted_line_negative_control` have a dependency on the archive. Their premise is the uppercase `ExtendedRiemannHypothesis.Statement`. A second Lean proof recovered that very statement from the first theorem’s conclusion universally quantified over number fields. The completion, differentiability and agreement with $(s-1)\zeta_F(s)$ for $\Re s>1$ all survive. Thus this is a genuine archive-typed reformulation of an assumption. The other 29 public theorems use concrete objects or numerical models, and none supplies that assumption. [Archive proposition](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L6-L14) · [Conditional proofs](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L234-L272) · [Original formal targets](web_ui_prompts/prompt_w8_03_6pro_11a1_ordinary_height1_blindness_and_sqrt_barrier.md#L54-L66)

| Public theorem | Tag | Exact content and scope |
|---|---|---|
| `e11_invariants` | lean-helper | For the displayed integral `11a1` model, `c₄ = 496` and `Δ = −161051 = −11⁵`. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L13-L18) |
| `mem_affinePoints` | lean-helper | For each nonzero modulus the filter is equivalent to the Mathlib affine equation of the reduced curve. Membership has positive and negative examples, $(0,0)$ and $(0,1)$ modulo 5. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L20-L30) |
| `e11_affine_count5` | lean-helper | Four affine points modulo 5. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L32-L35) |
| `e11_affine_count7` | lean-helper | Nine affine points modulo 7. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L36-L37) |
| `e11_affine_count13` | lean-helper | Nine affine points modulo 13. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L38-L39) |
| `e11_affine_count19` | lean-helper | Nineteen affine points modulo 19. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L40-L41) |
| `e11_trace_controls` | lean-helper | $p+1-(\#\mathrm{affine}+1)=1,-2,4,0$ in that order. One point at infinity is included arithmetically. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L42-L49) |
| `honda_mod` | lean-helper | $H_0=1,\ H_1=a,\ H_{n+2}=aH_{n+1}-pH_n$ gives $H_n=a^n$ in `ZMod p` for any natural `p`. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L52-L64) |
| `honda_not_dvd` | lean-helper | For prime `p` and `p ∤ a`, every $H_n$ is a unit modulo `p`. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L66-L74) |
| `honda_padicValInt_zero` | lean-helper | The preceding nondivisibility gives `padicValInt p (H n) = 0` and excludes the zero-integer convention as an explanation. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L76-L78) |
| `honda_supersingular_divisibility` | lean-helper | If `p ∣ a`, then $p^{\lfloor(n+1)/2\rfloor}\mid H_n$ for all `n`. This is divisibility, including when $H_n=0$. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L80-L95) |
| `honda_matched_residual` | lean-helper | $H_2-aH_1=-p$ for the recurrence. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L97-L99) |
| `honda_separation` | lean-helper | For prime `p`, `p ∤ a` and $a\ne b\bmod p$ imply `p ∤ H₂−bH₁`. The decisive residue is $a(a-b)$. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L101-L112) |
| `twist_separation_at_5` | lean-helper | The model residual for $(a,b)=(1,-1)$ is $-3$. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L114-L115) |
| `twist_separation_at_7` | lean-helper | The model residual for $(-2,2)$ is $1$. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L117-L118) |
| `twist_separation_at_13` | lean-helper | The model residual for $(4,-4)$ is $19$. The three specializations use numerical traces without constructing a twist. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L120-L121) |
| `defect_balance_exact` | lean-helper | Given the normalized budget, $a=xb$ and positive $f,b,m,k,L$, clearing denominators gives $Am^2+Emk/(fbL)\le xL^2$. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L124-L146) |
| `defect_balance_necessary` | lean-helper | Removing the remainder from this inequality requires $E\ge0$. A scratch example with $A=f=a=b=x=k=L=1,\ m=3,\ E=-3$ meets the budget and violates $m^2\le1$. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L148-L156) |
| `defect_balance_uniform` | lean-helper | $m^2\le Cx$ also assumes $A>0,\ x\ge0,\ L^2\le AC$. The last premise supplies uniform control of the logarithmic factor. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L158-L167) |
| `logarithmic_boundary_feasible` | lean-helper | With $m=L>0,\ b=a=\exp L,\ A=f=k=x=1,\ E=0$, the budget is attained and $\log b=L$. This is an unbounded family of real tuples. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L169-L178) |
| `normalized_constant_two_counterexample` | lean-helper | At $L=m=3,\ x=1$ the budget holds and $9>4$. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L180-L192) |
| `normalized_above_boundary_infeasible` | lean-helper | Holding $L=3$ and the other displayed parameters fixed, raising $m$ to 4 breaks the budget. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L194-L201) |
| `sqrt_scale_of_logarithmic_balance` | lean-helper | $A>0$ and $Am^2\le xL^2$ imply $m\le\sqrt{xL^2/A}$. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L203-L209) |
| `coupled_square_root_boundary_feasible` | lean-helper | The two displayed inequalities hold at $m=2,\ x=4,\ L=1$. This realizes $m=\sqrt x$. The proof gives one feasible tuple for the written formulas. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L211-L223) |
| `favorable_rank_cancellation` | lean-helper | With $n\le d$ and $M,L\ge0$, the supplied rank inequality gives $nmR\le4dL+2\delta$. It has no denominator-budget premise or relation fixing $m$ in terms of $x$. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L225-L232) |
| `erh_completion_no_offline_zero` | **lean-direct** | Given the archive statement and a number field, the same completion has no zero with $\Re s>0$ off the critical line. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L234-L243) |
| `critical_line_positive_control` | lean-helper | The displayed point has positive real part $1/2$ for every real ordinate. Existence of a zero there is a separate premise. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L245-L249) |
| `zero_crossing_scale` | lean-helper | For arbitrary `Z`, a supplied critical-line zero conflicts with a supplied zero-free half-plane shifted left by positive `η`. The two premises are inconsistent by evaluation at that point. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L251-L257) |
| `erh_shifted_line_negative_control` | **lean-direct** | Under the archive assumption the same completion is nonzero on $\Re s=1/2-\eta$ for $0<\eta<1/2$. The upper bound keeps that line inside the archive domain. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L259-L272) |
| `honda_supersingular_19` | lean-helper | In the recurrence with $p=19,\ a=0$ the first four positive-index terms are $0,-19,0,361$. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L274-L277) |
| `oneSidedExample_nonpos` | lean-helper | $-(2+\cos(\log x))/\sqrt x\le0$ for every real `x` using Mathlib’s total functions. This proves a sign inequality. A Mellin transform or Landau theorem needs separate analysis. [Source](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L280-L288) |

**Formal-group and ASD boundary.** The curve enters the literal point counts. `honda` takes independent integers $p,a$ and an index. Its definition has no elliptic formal group, invariant differential, exponential, unit root or twist parameter. The recurrence lock is satisfied at that level. The stronger identification with the standard parameter is false. An independent exact expansion at `T = −x/y` of the displayed equation gives $c_1=1,\ c_2=0,\ c_3=-1,\ c_5=-19,\ c_9=691,\ c_{10}=200$, where $\omega=\sum c_nT^{n-1}dT$. For example, $a_5=1$ but $c_5-a_5c_1=-20$. At $p=5,n=2,\beta=2$, the mismatched residual is $c_{10}-2c_2=200$, divisible by 25. A general wrong-root separation needs a unit coefficient $c_n$ as well as unequal residues. The examples respect the usual mod-$p$ congruence. The file proves neither the general ASD congruence nor a coefficientwise height-one valuation profile. The expansion used $w=-1/y$, $w=T^3-T^2w+(1-10T)w^2-20w^3$, and inverted $1+T^2-2(1-10T)w+60w^2$ modulo $T^{10}$. [Curve and exact recurrence](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L13-L59) · [Residual tests](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L97-L121) · [Requested distinction](web_ui_prompts/prompt_w8_03_6pro_11a1_ordinary_height1_blindness_and_sqrt_barrier.md#L17-L32)

**What the square-root tests can exclude.** The normalized definitions let $A,L,E$ vary. They impose $\log b=L$ only in the concrete witnesses. In a replayed Lean proof the positive family above also satisfies the displayed rank comparison for every $L>2$, by setting $d=n=R=1,\ M=3L,\ \delta=0$. Both comparisons then hold while $m=L>2\sqrt x$ at $x=1$. Thus even imposing these two displayed comparisons together cannot prove a universal constant-two bound. The tuple does not instantiate the original system’s ranks, levels, denominator estimates and nonzero error terms. The source bound uses the least dyadic choice of $m$ above $\sqrt x$. No theorem here links an elliptic trace or this real-variable budget to a zero of the archive completion. [Normalized tests and rank inequality](../lean_direct/Wave8_Wall3_11a1_Height1Blindness_And_SqrtBarrier.lean#L124-L232) · [Pinned source’s dyadic choice](november_grh_sqrt_barrier_and_compact_fable.md#L33-L72)

## Independent verification details

A separate file made **31** expected-type assignments from the literal archive definitions or the repaired arithmetic signatures. These cover the six Artin exports, both ERH exports, all five analytic and all five Tamagawa targets, both modular obstructions, both wild bounds, both global-minimality witnesses, `jInv` and all six named local/global family results. It compiled and replayed. Separate probes replayed the wild strengthening, the singular counterexample, the exact finite-support logarithms, the two-comparison counterfamily and the ERH equivalence. The census covers the committed modules. The final exact-log probe compiled in 27.898 s and replayed in 7.180 s. [W8-04r lock](web_ui_prompts/prompt_w8_04r_6pro_direct_e09_area_tamagawa_and_wild_bounds_lean.md) · [W8-02 formal requirements](web_ui_prompts/prompt_w8_02_6pro_a5_cartier_manin_and_nonabelian_cm_place_obstruction.md#L55-L68) · [W8-03 formal requirements](web_ui_prompts/prompt_w8_03_6pro_11a1_ordinary_height1_blindness_and_sqrt_barrier.md#L54-L66)

<details>
<summary>Independent exact arithmetic for the Tamagawa threshold</summary>

This Python calculation reconstructs the witness from a prime sieve and tests the maximal admissible product at smaller integers. All comparisons use integers or exact fractions.

```python
from fractions import Fraction
from math import isqrt, prod

def primes_below(n):
    keep = bytearray([1]) * n
    keep[:2] = bytes(2)
    for p in range(2, isqrt(n - 1) + 1):
        if keep[p]:
            keep[p*p:n:p] = bytes((n - 1 - p*p) // p + 1)
    return [p for p in range(2, n) if keep[p]]

S = primes_below(2**15)[1:]
N, D = len(S), prod(S)
E = sum((p*p).bit_length() for p in S)
assert (N, E, 32*N - 16384 - E) == (3511, 95479, 489)
assert 16**(8*256) * D < 4**(8*N)

for k in range(1, 8):
    A = max(4, 2*k)
    assert (A+1)**k <= 2 * A**k
    worst = Fraction(1)
    for p in primes_below(4**k):
        gains = (Fraction(max(4, a)**k, p**a) for a in range(1, A+1))
        worst *= max(Fraction(1), max(gains))
    assert worst < (2*k)**(k*2**k)
```

</details>

<details>
<summary>Replayable Lean proof removing both wild invariant-nonzero hypotheses</summary>

The two local abbreviations resolve the unique reducing-model proof constants from the candidate object. All arithmetic takes place in a separate module. The singular witness tests the remaining discriminant hypothesis in that same module.

```lean
import DirectArrow_W8_E09_Area_Tamagawa_WildBounds
import Lean
open SzpiroConjectureSharp.Corollaries
open Lean Elab Command
set_option maxHeartbeats 1600000
run_cmd do
  let env := (← getEnv).setExporting false
  let some i := env.getModuleIdx? `DirectArrow_W8_E09_Area_Tamagawa_WildBounds | throwError "missing"
  let ns := env.header.moduleData[i.toNat]!.constNames
  for (suffix, aliasName) in [("two_reducing_model",`reduceTwo15),("three_reducing_model",`reduceThree15)] do
    let hits := ns.filter (fun n => n.toString.endsWith ("." ++ suffix))
    unless hits.size == 1 do throwError "unexpected number of hits {hits}"
    elabCommand (← `(command| private abbrev $(mkIdent aliasName):ident := $(mkCIdent hits[0]!):ident))
namespace Audit15Wild
private theorem extractPower (p n m r : ℕ) (a : ℤ) (hp : p.Prime)
    (roundUp : ∀ v : ℕ, n ≤ m * v → r ≤ v) (h : p ^ n ∣ a.natAbs ^ m) :
    (p ^ r : ℕ) ∣ a.natAbs := by
  by_cases ha : a = 0
  · simp [ha]
  have h0 : a.natAbs ≠ 0 := by simpa using ha
  apply (hp.pow_dvd_iff_le_factorization h0).mpr
  apply roundUp
  simpa only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using
    (hp.pow_dvd_iff_le_factorization (pow_ne_zero m h0)).mp h
private theorem noReduction (W W' : WeierstrassCurve ℤ)
    (C : WeierstrassCurve.VariableChange ℚ) (k : ℤ) (hk : 1 < k)
    (hΔ : W.Δ ≠ 0) (hm : IsGloballyMinimal W)
    (hc : W'.baseChange ℚ = C • W.baseChange ℚ) (hd : W.Δ = k * W'.Δ) : False := by
  have hle := hm C W' hc
  have h0 : W'.Δ ≠ 0 := fun hz => hΔ (by simpa [hz] using hd)
  rw [hd, abs_mul, abs_of_pos (by omega : 0 < k)] at hle
  nlinarith [abs_pos.mpr h0, mul_pos (sub_pos.mpr hk) (abs_pos.mpr h0)]
theorem allTwo (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hm : IsGloballyMinimal W) :
    ¬ (2^22 ∣ invariantGcd W) := by
  intro h
  obtain ⟨hg4,hg6⟩ := Nat.dvd_gcd_iff.mp h
  have h4 := extractPower 2 22 3 8 W.c₄ Nat.prime_two (by omega) hg4
  have h6 := extractPower 2 22 2 11 W.c₆ Nat.prime_two (by omega) hg6
  have h4' : (256 : ℤ) ∣ W.c₄ := Int.natCast_dvd.mpr (by simpa using h4)
  have h6' : (2048 : ℤ) ∣ W.c₆ := Int.natCast_dvd.mpr (by simpa using h6)
  obtain ⟨C,W',hi,hd⟩ := reduceTwo15 W h4' h6'
  exact noReduction W W' C 4096 (by decide) hΔ hm hi hd
theorem allThree (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hm : IsGloballyMinimal W) :
    ¬ (3^17 ∣ invariantGcd W) := by
  intro h
  obtain ⟨hg4,hg6⟩ := Nat.dvd_gcd_iff.mp h
  have h4 := extractPower 3 17 3 6 W.c₄ Nat.prime_three (by omega) hg4
  have h6 := extractPower 3 17 2 9 W.c₆ Nat.prime_three (by omega) hg6
  have h4' : (729 : ℤ) ∣ W.c₄ := Int.natCast_dvd.mpr (by simpa using h4)
  have h6' : (19683 : ℤ) ∣ W.c₆ := Int.natCast_dvd.mpr (by simpa using h6)
  obtain ⟨C,W',hi,hd⟩ := reduceThree15 W h4' h6'
  exact noReduction W W' C 531441 (by decide) hΔ hm hi hd
def singular : WeierstrassCurve ℤ := ⟨0,0,0,-3888,93312⟩
theorem singularCounter : IsGloballyMinimal singular ∧ singular.Δ = 0 ∧
    singular.c₄ ≠ 0 ∧ singular.c₆ ≠ 0 ∧ 2^22 ∣ invariantGcd singular ∧ 3^17 ∣ invariantGcd singular := by
  constructor
  · intro C W' h
    rw [show singular.Δ = 0 by decide, abs_zero]
    exact abs_nonneg _
  · decide
#print axioms allTwo
#print axioms allThree
#print axioms singularCounter
end Audit15Wild
```

</details>

At the post-submission custody check the working branch pointed to `a1566f67e7fa4b81383f19171953dc9197ad5389` with 60 tracked Lean modules. Each of the 57 pinned sources still had its specified bytes. The receipt above uses the 57-module Wave 8 tree.

The offline command `uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited **0** after submission. It reported **0 broken internal links**, 19 pages, 41 Lean inventory rows, 75 valid ledger/archive pairs, five pending entries and an absent curator lock. All ten attack checks, the arithmetic framework and the B13 SymPy certificate passed. Both audit files passed separate checks for relative sources, link destinations and privacy. Inbox SHA-256 `c46e329ec4a6f7bab39d7a42c302ed184a3001dc512c8534b6069b5928f56012`. *Submitted finding* *(private archive)*
