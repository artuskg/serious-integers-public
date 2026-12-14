# Row 19 · Lean 4.34.1 finite core

**Result.** The archive’s exact `Statement ↔ ThreeSets` is kernel-proved. The other principal results are the all-arity energy inequality, exact independent deletion cost, reciprocal interval theorem, a qualitative simultaneous specialization, and the exact small-grid refutation. The remaining universal certificate is explicit in [the assembly](../lean_direct/Row19_Core_Kernel.lean#L31). **Row 19 remains open.** Gate C delta **0/6 anchors, 0/41 files** including paper credit. Gate D delta **0/6, 0/41**. One Astra lineage, `$0` Bedrock. No new independent certification, registration or publication.

**Sources.** Initial checkout `a45afa5c18fbda2a6166fb4d54cb6622db4e0285`. [W23-P4](astra63_w23_triage_p4.md#L25) matched `e0ec15f5`, [W22B-P1](../wave-22/astra63_w22b_triage_p1.md#L119) matched `1a3b3f29`. [Coach 06](../coach_reviews/review_06_gpt_20261214.md#L17) §§1.1–1.2 and 1.12–1.13 at `db8fcbbf` retain their existing paper status. The [original declarations](../../statements_only/statements_only/ErdosSzemeredi.lean#L43) matched the tar member and AWS input byte for byte. The archive proof at line 63 was excluded from the proof closure. [Active errata](../wave-20/ACTIVE_ERRATA.md#L397) already records both counterexamples.

## 1. LOAD-BEARING PROVED

The named theorems below have `exec: true` at their stated scope. Write $a=|A|$, $c=|C|$, $t=n+1$, $X=N^{1/t}$.

- **D · [equivalence | kernel_verified | universal].** [Descent](../lean_direct/row19_core/Descent.lean#L168) uses the archive’s ordered `Fin h` images, two independent adjacent steps, $q=h(h-1)t$ and $N=a^h$. Taking $a$ as the size of the zero-free part, the small branch costs $T_9(Z)$ where $Z=10^9h^4t^2+d$. The zero singleton is separate and $2^hT_9(Z)\le T_9(Z+1)$ pays restoration. This is P4-003 and P1-010.
- **B · [theorem | kernel_verified | universal].** [Energy](../lean_direct/row19_core/Energy.lean#L79) proves $E^p\le a^pc^{p+1}U$ for $p\ge1$, whenever every ordered $p$-fold fibre has load $\le U$. The abelian group corollary needs no nonzero premise. The field formulation uses cancellation on both sets. `reps_card` counts the actual ordered pairs, including the diagonal. Gram moments are log-convex by Cauchy–Schwarz. Labelled paths are bounded by choosing left labels and an endpoint, then counting the one permitted right product. [Cover](../lean_direct/row19_core/Cover.lean#L42) partitions overlaps before Cauchy–Schwarz, giving $E\le acJY$ when $cU_i\le Y^p$ for each piece. `energy_comm` exchanges the two inputs.
- **P · [theorem | kernel_verified | class].** In characteristic zero, for $A\subseteq\beta(\alpha+[1,L])$, $\beta\ne0$, any load exceeding $p!$ forces a nonzero $f\in\mathbb Z[T]$ with $f(\alpha)=0$, $1\le\deg f<p$ and $|f_j|\le2(L+1)^p$. Equal polynomials give a permutation via equality of root multisets. [Divisors](../lean_direct/row19_core/Divisors.lean#L41) bounds each signed norm-root set, then counts entire tuples. `ordered_products` gives $a^p\le U|A^{(p)}|$.
- **T · [equivalence | kernel_verified | universal].** [Trim](../lean_direct/row19_core/Trim.lean#L32) attains the exact minimum $\sum_y(r_y-k)_+$ for arbitrary finite fibres with any feasible reserved pairs, and proves monotonicity under refinement. For cells $(\mathrm{leaf}(z),xz)$, $k\ge1$ and nonempty zero-free $A$, the $ac/8$ test is equivalent even with every multiplier represented. A single leaf satisfies $4k\mathcal T_k\le E$.
- **R · [theorem | kernel_verified | class].** For $A=\alpha+[1,m]$, $m\ge1$, $0\notin A$, $C=A^{-1}$ in any characteristic-zero field, $(k-1)\mathcal T_k\le2(m-1)^2$ for $k\ge1$ and [both strict conclusions](../lean_direct/row19_core/Transport.lean#L87) hold, $8\mathcal T_{17}<m^2$ and $m^2<10|AC|$. A repeated ratio has a least integer direction of height $s$. The four signed forms give at most $4s$ possibilities. One coordinate dominates all differences, so bins of width $s$ pack the fibre. A difference of squares telescopes the tail. This bypasses the rational/irrational split.
- **S · [theorem | kernel_verified | class].** [Specialize](../lean_direct/row19_core/Specialize.lean#L41) specializes polynomial presentations, including the bounded integer forms, into $\overline{\mathbb Q}$. The kernel ideal and one product of all nonvanishing and pairwise difference tests give simultaneous avoidance by the Nullstellensatz. A common multiplier makes the images integral, and a finite extension of the rationals contains them. One injection preserves forward product equalities for **all** arities. The argument is qualitative and does not use the coefficient budget.

### Complete theorem map

Each named declaration below has prefix `Row19.`. The file link opens its first listed declaration. The IDs indicate the exact source obligation served, including auxiliary lemmas. Partial coverage of an ID is delimited in §§2 and 4. The logical counts include generated proof constants grouped by defining module.

| Claim IDs | Module | Named kernel theorems |
|---|---|---|
| CLM-W23-P4-003, CLM-W22B-P1-010 | [Descent](../lean_direct/row19_core/Descent.lean#L10) | `tower_mono`, `tower_ge`, `tower_grow`, `tower_pay`, `chain_growth`, `loss_id`, `one_best`, `best_mono`, `descent_large`, `exponent_le`, `cutoff_index`, `price_ge`, `descent_nonzero`, `manyTerms_of_threeSets`, `statement_iff_threeSets` |
| CLM-W23-P4-003, CLM-W22B-P1-010 | [Tuples](../lean_direct/row19_core/Tuples.lean#L37) | `sum_step`, `prod_step`, `sums_one`, `prods_one`, `sums_nonempty`, `prods_nonempty`, `prods_ne_zero`, `sums_mono`, `prods_mono`, `card_sums`, `card_prods` |
| CLM-W23-P4-003, CLM-W22B-P1-012 | [Row19_Core_Kernel](../lean_direct/Row19_Core_Kernel.lean#L38) | `threeSets_of_supply`, `statement_of_supply` |
| CLM-W23-P4-008 | [Tuples](../lean_direct/row19_core/Tuples.lean#L12) | `card_tuples`, `tuples_succ`, `sum_cons` |
| CLM-W23-P4-008 | [Gram](../lean_direct/row19_core/Gram.lean#L23) | `reps_card`, `sum_reps`, `energy_cs`, `gram_dot`, `gram_symm`, `dot_cs`, `moment_shift`, `moment_cs`, `logconvex_power`, `energy_moment` |
| CLM-W23-P4-008 | [Energy](../lean_direct/row19_core/Energy.lean#L19) | `paths_step`, `gram_paths`, `paths_bound`, `energy_pow`, `group_energy_pow`, `regular_field` |
| CLM-W23-P4-008 | [Growth](../lean_direct/row19_core/Growth.lean#L11) | `energy_le`, `growth`, `strict_growth`, `price_pow` |
| CLM-W23-P4-008 | [Growth](../lean_direct/row19_core/Growth.lean#L119) | `energy_comm` |
| CLM-W23-P4-008 | [Cover](../lean_direct/row19_core/Cover.lean#L11) | `fibre_mono`, `sum_ambient`, `partition_cs`, `cover_energy`, `priced_cover_energy` |
| CLM-W23-P4-001 | [Progression](../lean_direct/row19_core/Progression.lean#L13) | `index_monic`, `index_degree`, `index_coeff`, `index_perm`, `force_index`, `progression_collision` |
| CLM-W23-P4-001 | [Divisors](../lean_direct/row19_core/Divisors.lean#L13) | `signedRoots_card`, `signedRoots_mem`, `norm_fibre`, `ordered_products`, `priced_progression`, `progression_product` |
| CLM-W23-P4-001 | [Growth](../lean_direct/row19_core/Growth.lean#L53) | `progression_gain` |
| CLM-W23-P4-002 | [Growth](../lean_direct/row19_core/Growth.lean#L67) | `cover_gain` |
| CLM-W23-P4-001, CLM-W23-P4-002 | [Cover](../lean_direct/row19_core/Cover.lean#L90) | `factorial_price`, `progression_cover` |
| CLM-W23-P4-004 | [Trim](../lean_direct/row19_core/Trim.lean#L16) | `load_mono`, `sum_load`, `tail_minimal`, `tail_attained`, `tail_refine`, `trim_iff` |
| CLM-W23-P4-008, CLM-W23-P4-011 | [Trim](../lean_direct/row19_core/Trim.lean#L109) | `tail_energy` |
| CLM-W23-P4-005 | [Shells](../lean_direct/row19_core/Shells.lean#L17) | `Recip.shell_card`, `Recip.signed_ratio`, `Recip.in_shell`, `Recip.height_spec`, `Recip.height_le`, `Recip.slope`, `Recip.gap`, `Recip.dominant` |
| CLM-W23-P4-005 | [Reciprocal](../lean_direct/row19_core/Reciprocal.lean#L9) | `Recip.packed`, `Recip.triangle`, `Recip.shell_cost`, `Recip.reciprocal_tail`, `Recip.box_size`, `Recip.reciprocal_bounds` |
| CLM-W23-P4-005, CLM-W23-P4-013 | [Transport](../lean_direct/row19_core/Transport.lean#L10) | `tail_equiv` |
| CLM-W23-P4-005 | [Transport](../lean_direct/row19_core/Transport.lean#L63) | `Recip.interval_card`, `Recip.interval_pairs`, `Recip.interval_tail`, `Recip.interval_bounds` |
| CLM-W22B-P1-012 | [Decoder](../lean_direct/row19_core/Decoder.lean#L24) | `candidates_hits`, `sum_hits`, `swap_hits`, `hits_mono`, `hits_split`, `decode_product`, `decode_bad`, `decoder` |
| CLM-W22B-P1-012 | [Marks](../lean_direct/row19_core/Marks.lean#L11) | `popular_core`, `marks_decoder` |
| CLM-W23-P4-009 | [Specialize](../lean_direct/row19_core/Specialize.lean#L12) | `clear_model`, `model_field`, `specialize_polynomial`, `specialize` |
| CLM-W23-P4-010 | [Specialize](../lean_direct/row19_core/Specialize.lean#L102) | `transfer_fibres`, `factor_fibres` |
| CLM-W23-P4-011 | [Growth](../lean_direct/row19_core/Growth.lean#L110) | `rank_energy` |
| CLM-W23-P4-011 | [Growth](../lean_direct/row19_core/Growth.lean#L129) | `rank_consequences` |
| CLM-W23-P4-013 | [GridData](../lean_direct/row19_core/GridData.lean#L22) | `Grid.points_ok`, `Grid.grid_compute` |
| CLM-W23-P4-013 | [GridCount](../lean_direct/row19_core/GridCount.lean#L9) | `Grid.merge_perm`, `Grid.merge_sorted`, `Grid.sort_perm`, `Grid.sort_sorted`, `Grid.excess_cons`, `Grid.lookahead`, `Grid.tally_excess`, `Grid.exact_excess` |
| CLM-W23-P4-013 | [Grid](../lean_direct/row19_core/Grid.lean#L11) | `Grid.code_iff`, `Grid.mapped_tail`, `Grid.centers_ok`, `Grid.gaps`, `Grid.sum_size_general`, `Grid.sum_size`, `Grid.grid_tail`, `Grid.ratio_key`, `Grid.grid_refutation` |
| CLM-W23-P4-013 | [Transport](../lean_direct/row19_core/Transport.lean#L51) | `Grid.rational_excess` |
| CLM-W23-P4-014 | [Common](../lean_direct/row19_core/Common.lean#L11) | `common_trim`, `Recip.large_valid`, `Recip.only_diagonal`, `Recip.diagonal`, `Recip.large_tail` |

## 2. CONDITIONAL / PARTIAL / NUMERIC

**Remaining inputs for Carbon.** Each statement here is an implication. No premise was introduced as an axiom.

1. **P/P′, P4-001/002.** For a forced shift, [`NormFactors`](../lean_direct/row19_core/Divisors.lean#L32) needs a polynomial of degree $1$ through $p$ and one positive $D_x\le N^{6p^3}$ per product such that the absolute polynomial value of every candidate index divides $D_x$. Supply the primitive minimal polynomial, denominator, conjugate bounds and norm identity. `DivisorPrice` still needs $(2p\tau(D))^p\le N^{37/100}$ on this range from the paper cutoff. The factorial bound follows at $D=1$. With those inputs the $2t$ theorem gives strict product growth. At $4t$ the overlapping $J\le\sqrt X$ cover gives $E\le acX^{337/400}$ and the separate `cover_gain` gives strict growth for intersections. The progression-specific ManyTerms corollary and numerical cutoff transfer were not formalized separately.
2. **D decoder, P1-012.** For fixed $z$, [`compatibleBin`](../lean_direct/row19_core/Decoder.lean#L17) counts $w$ in one joint bin admitting $xz=yw$ for some $x,y\in A$. [`marks_decoder`](../lean_direct/row19_core/Marks.lean#L36) assumes at most $8sh^2M^2$ popular marks, $M$ relaxed marks, fewer than $a/(4s)$ avoiders per place, the shift $\nu(w)=\nu(z)+k-j$ coordinatewise, and compatible loads bounded by $r_z$. It derives a core $|V|>3a/4$, candidate count $P=(8sh^2M^3)^s$, and, with $M_0=P\sum_z r_z$, proves $3ac^2<4|AC|M_0$ and $2|\mathrm{bad}|<a$ at $8M_0\le cX$. Bad means off-diagonal degree strictly above $cX/4$. The degree proof swaps pairs across the complement. Supply the valuation and unit-word, digit-recovery, small-sum, popularity and price arguments. P1-013 gives scope tests in the source. The examples, Coach’s adaptive weighted marking and its arithmetic ranges were not formalized. `Supply` requests certificates only after the literal sum inequality fails. It is an open sufficient condition.
3. **P4-009–011.** Quantitative elimination, degree $\le K_0$, house $\le N^{K_0}$, the ideal-divisor and unit-bin costs and the $T_4$ rank budget remain open in Lean. [`factor_fibres`](../lean_direct/row19_core/Specialize.lean#L121) needs a bounded set of possible model factors for each product. [`rank_energy`](../lean_direct/row19_core/Growth.lean#L110) needs the preserving injection and an actual model fibre cap $U\le N^{1/4}$ at $p=4t$. It gives $E\le acX^{5/16}$, and `rank_consequences` gives the strict product alternative and $8\mathcal T_k\le ac$ at $k\ge\sqrt X$, $2\le X^{3/16}$. The qualitative injection alone does not imply the cap.

## 3. HUNCHES & UNEXPLORED BRIDGES

No conjecture enters the kernel results. The first open test is whether a direct norm construction can discharge `NormFactors` without recreating the full effective specialization. Arbitrary-start (39) at the tower and unrestricted `ThreeSets` stay open.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

- **P4-013 · [counterexample | kernel_verified | instance].** [Grid data](../lean_direct/row19_core/GridData.lean#L4) uses $m=2,t=7,N=128,D=133$, centres $133\cdot2^i3^j$ for $i<8,j<4$, offsets $0,1,2,3$ and $B=[1,128]$. The 32 centres have gaps $>132$, the 128 inputs are distinct and nonzero, and $|A+B|=4192<8192$. The kernel computes the full tally by `decide +kernel`. [Sorting correctness](../lean_direct/row19_core/GridCount.lean#L126), gcd normalization and [rational reindexing](../lean_direct/row19_core/Transport.lean#L51) identify it with the capacity-two tail on all 16,384 ordered pairs. **2,362 > 2,048** refutes the all-size reading only. The witness lies below the archive cutoff.
- **P4-014 · [obstruction | kernel_verified | class].** [Common](../lean_direct/row19_core/Common.lean#L11) proves any common retained $B\subseteq A$ against $A^{-1}$ has $|B|\le k$ by output one. For integer shifts $a>m^2$, the optimal capacity-one pair deletion costs $m-1$. The private-prime and every-depth separation arguments remain external.

## 5. DO-NOT-REDO & KILL CRITERIA

Reject a bridge that merges the two descent indices, includes zero in the product input, weakens either strict alternative, or spends a larger tower. Reject a specialization that loses an old collision or assumes that preserving it excludes new collisions. Keep the small grid separate from the large-size conjecture. Reject whole-file credit while `Supply` remains.

### Kernel and byte receipts

The release directory on the designated AWS worker is `local-replay`. Only Lean `4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`) ran, with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and eight manifest-matched package heads. The unchanged archive was compiled separately with its expected line 63 warning. Every new module used `lean -j1 -DautoImplicit=false -DwarningAsError=true -o` and passed `leanchecker -v`. A staging transfer added one LF. The final independent source tree matched all workspace hashes and rebuilt byte-identical objects. Only the release receipts are given here.

**20/20 modules.** `#print axioms` passed for all **142 named theorems**. `Replay.lean` gathered the full used-constant closure including inductive families and called `(← mkEmptyEnvironment).toKernelEnv.replay`. **363/363 logical roots** including 299 theorem constants with generated proofs, 34,316 reachable declarations, zero flags. The only skipped entries were the compiler’s three partial `_unsafe_rec` implementations of grid merge, sort and tally, all outside the logical closure. Only `propext`, `Classical.choice`, `Quot.sound` occurred. No archive proof, placeholder, custom axiom, native decision or compiler-trust dependency. The grid tally itself prints only `propext`.

**Kernel.isDefEq.** The archive statement type matched the conjunction, the two descent theorems matched `ThreeSets → ManyTerms` and `Statement ↔ ThreeSets`, and the assembly matched `Supply → ThreeSets` and `Supply → Statement`. All three comparisons after deleting a required premise returned false.

To reproduce in the release directory, source `env.sh`, enter `code/`, then run `python3 -Bu ../Release.py`. It checks the source manifest, reuses matching dependency-bound builds, and runs the axiom and fresh-kernel drivers on the assembly. To replay a module separately run `leanchecker -v row19_core.Energy` with its module name. Evidence paths below are relative to `code/`. Module names omit `row19_core/` except for the standalone assembly. Counts give logical roots and theorem constants.

| Module | Roots / proofs | SHA-256 source | SHA-256 object |
|---|---:|---|---|
| Common | 12 / 12 | `0fc28c3e2b06826254e7b2f5a6e0e9c6d8f5d04931bcf49db636f307d027dd0c` | `3833c00cdb682e9e64e4af2a4d7749fb7aa29d09e815275ad7732c7c06a21851` |
| Cover | 9 / 9 | `6bf0120bf3a6db7013fd3b13318ae5fff4607ce9dd6d25b73393ee2fd9aaaa50` | `1bea1aefb1f72f51cdc7565ac58c418162d9ae3ba6d054d4e5c6ea5bfdc546c2` |
| Decoder | 19 / 15 | `bd434035e54ecddbb94f633898d4210f375219c63e8690adab9e77c793cf1ae9` | `331eaf5a59a97c13a02e7eb81185a2d800327cf1fb10d82822ab824a2c5d654c` |
| Descent | 36 / 34 | `64a9d72715df014f4bda863978f92989764cc806bee1c41da2d98b7fb6f40991` | `9451c98463834ee9ffe22c696829202f02a7a807a63005fc501860a8d54878c4` |
| Divisors | 12 / 9 | `2d570c4647ee0e992c634676ba4e28556b7585f3509158d924d3f43a34cce9fc` | `57278da7025d37bf5d3eb8eee36ca1bfaa69f4ed494403cd289382d3cd838836` |
| Energy | 10 / 7 | `533f65e97fb1773884ec4c696d8dadb5535d2acb7d832b6b99310c0da2909104` | `ca7885860ef98652cafa104d7978ce9a78a76b171d441e3fef41805bdc29ec75` |
| Gram | 21 / 15 | `41f18cf250b084b568025c902dcdd590a7dbd266f8aafbf4643367fe8590af0b` | `3ad1f7fe1a36805f62f21cff1632ecf244f319f87b78e6584ff380c729a0c0e3` |
| Grid | 31 / 29 | `bd1c352f6efddab93f12c2c1d2f97ab706663140cf65e246e9ea8ef239eac962` | `aa452d7bb58211117b939cb0327d51c685ac5a31a2f606d75cb1383fce76111e` |
| GridCount | 47 / 42 | `4cf81ef37bb47a5391fe99a7c6710c26e7264c7a4bec17995299f7bce58e1deb` | `efbf4ac822ba2152f637823fff83f8b196a9a1627d94fa84b27a5cd9fb938d64` |
| GridData | 20 / 4 | `ce72280eb43d4330e899e2d608d8d04ad41586f9848b1d9290a7289c383def0b` | `35cb59ddfd9b99aa4eb8466df1347e4909f599955a4e71e7a1ac458fd9fe3aeb` |
| Growth | 9 / 9 | `4b3135a47057c1d8cf95559b4eb66d4c60eb21aa8e1105b0294c4042e2047b28` | `aa6012bba5423d5d13f768cba682a933ce37062609f8e1331dd1376b92895a11` |
| Marks | 3 / 3 | `d1f4f7f124cbdb24d2aa5ae227cca6dac38b461d143f4d1f60437abb9760dfc4` | `e10d10322572afbce7917ea3964edc0656877203b85bd41974d3ad8ca0632e8a` |
| Progression | 11 / 8 | `f1a08a85cea869879b43161f0ac4e5244d8777285e98ef2a63fd01d5d3397473` | `9c2a5875dad776f5a1cfece3b9058f009e7d19e4c29996491940ffffe2085b08` |
| Reciprocal | 19 / 19 | `d9ce2d986c96b476d00094bd44ad85374d0ce5bcf2121e9e424b424427ecf706` | `66d47876d8c3bbd2f36050427a06918a0c4ca66e3bade62521f6453eed378b4f` |
| Shells | 21 / 15 | `2fbd467dcc4ba79159a494e30c7f0d3833ec30f2dd7eccd3f533693f883d29d1` | `c84b493327fee4798cc7b2b94b93c106d97ff75d109624f154a11ad28cfddfce` |
| Specialize | 11 / 7 | `c56f20b3428925732b6f4a608ad203a74444028f3a53c98493d100cb9524059e` | `381efbd2f12822c5d35da12524f9395824683a8f834ca468809b00be609c435a` |
| Transport | 15 / 14 | `df486a9f453818e621d32b4464d6e46cda88eea0a1e571ad1a77751e9a5167f0` | `92c70a83f8781011b161708fdbfcca87f6e004d2b9b8f8ac26f805a85917bd61` |
| Trim | 23 / 19 | `62a5f3b3fb690a092943c711ee77951543aa80179f78f2c11e01609ac1ebfa11` | `a00d14f212b7453cfe06d687a6eec25e4dc20a15a9564025b7f2edeb7582e1f5` |
| Tuples | 29 / 26 | `86c9b02858c9d58c569e1bd4584261697f36cb9ab5bd1daea818ad0772ac89a1` | `b64f36c88aff1932559ffdf45886ec97b2d567c809c12fc4bed2ad6bee07b9d7` |
| Row19_Core_Kernel | 5 / 3 | `6aab9720a7a6cf50914dc7d4787e3df049061c5606deadc6243064dbffdb6148` | `172e55687ec847940dad64b7ade60daaed5417850065e9e293f72f10066eb59f` |

| Other evidence | SHA-256 |
|---|---|
| `../AllAxioms.lean` | `1057b84218ae60021841dfee03fa0b65c24627eb4d0fea17b56936997720da12` |
| `../Replay.lean` | `2b87a404b75c2529d032f1b0a5e0b2a5026c6f8f048a5b799b904d0471a1b900` |
| `../Release.py` | `039b84e140afe4800decd516e9ae6370864961071b2ca62c87112a9fde6601d2` |
| `../sources.sha256` | `99e9480183adcf8dd2d2346fcc8b28ba93caae21c94a59f037855920da741b15` |
| `../logs/final.log` | `677f17c165f9b3fa7b69ee83a7e007435184e7218fd846308d420898a36c6e96` |
| `../logs/all-axioms.log` | `4f775250b21bfbe86aa8bcb0dff7ffebed6498b3471e842ead12a1b4affd28ac` |
| `ErdosSzemeredi.lean` | `2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384` |
| `ErdosSzemeredi.olean` | `e2ce728b528981ba04fc905ef95ffad161f5957e4b2cb46e2965200fa972f4bb` |
| Lean binary | `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550` |
| leanchecker binary | `ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe` |

### Claim cards

Unregistered working-tree cards for the exact statements above. The kernel status covers each stated implication with its binders. The module paths are entry points for the theorem map.

```claim-json
{"id":"CLM-W23-R19K-001","rev":1,"rows":[19],"bin":1,"wall":"O","title":"Exact archive descent","three_axis":"[equivalence | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"The unmodified Row 19 definitions, with $h\\ge2$ and arbitrary nonempty input, including zero.","statement_tex":"$\\mathrm{Statement}\\leftrightarrow\\mathrm{ThreeSets}$ via $\\mathrm{ThreeSets}\\to\\mathrm{ManyTerms}$ with the printed $T_9$ and its exact $+1$.","open_gap_tex":"No unconditional ThreeSets proof.","constants_exact":[],"scope_counterexample":"The sum and product indices may differ. The zero singleton has no nonzero part.","next_target":"Discharge Supply or find another strict alternative.","requires":[],"source_claims":["CLM-W23-P4-003","CLM-W22B-P1-010"],"proof_path":"attacks/lean_direct/row19_core/Descent.lean","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-R19K-002","rev":1,"rows":[19],"bin":1,"wall":"O","title":"Gram moments and covers","three_axis":"[theorem | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Finite sets in an abelian group, $p\\ge1$, ordered product loads of $A$ bounded by $U$.","statement_tex":"$E(A,C)^p\\le a^p c^{p+1}U$. A cover of $J$ pieces with $cU_i\\le Y^p$ costs at most $acJY$ in energy in the nonzero field setting.","open_gap_tex":"Uniform product-load estimates still require structure.","constants_exact":[],"scope_counterexample":"The diagonal is counted. Whole finite groups can attain equality.","next_target":"Supply sharp fibre bounds on either input.","requires":[],"source_claims":["CLM-W23-P4-008"],"proof_path":"attacks/lean_direct/row19_core/Energy.lean","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-R19K-003","rev":1,"rows":[19],"bin":2,"wall":"O","title":"Progression collision and conditional prices","three_axis":"[implication | kernel_verified | class]","status":"verified_kernel","exec":true,"hypotheses_tex":"Nonzero scale, indices in $[1,L]$, characteristic zero. For the growth corollary use positive $t$, $1<N$, nonempty zero-free inputs, $c\\le N$ and the stated norm and divisor hypotheses.","statement_tex":"Either every load is at most $p!$ or an annihilator has degree in $[1,p-1]$ and coefficient size at most $2(L+1)^p$. The numerical inputs yield strict growth at $p=2t$ and the $337/400$ cover price at $p=4t$.","open_gap_tex":"The norm and divisor hypotheses remain open in Lean.","constants_exact":[],"scope_counterexample":"Annihilator degree alone gives no ideal or divisor count.","next_target":"Prove NormFactors and DivisorPrice from the printed hypotheses.","requires":[],"source_claims":["CLM-W23-P4-001","CLM-W23-P4-002"],"proof_path":"attacks/lean_direct/row19_core/Progression.lean","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-R19K-004","rev":1,"rows":[19],"bin":1,"wall":"O","title":"Exact deletion cost","three_axis":"[equivalence | kernel_verified | universal]","status":"verified_kernel","exec":true,"hypotheses_tex":"Independent retained pairs, fixed multiplier leaves and integer cap $k\\ge1$, nonempty zero-free $A$.","statement_tex":"Minimum deletion is the sum of positive excesses. The $ac/8$ test is equivalent even with a reserved pair per multiplier.","open_gap_tex":"Availability of affordable leaves remains open.","constants_exact":[],"scope_counterexample":"Common deletion can cost more.","next_target":"Apply tail_refine only in the refining direction.","requires":[],"source_claims":["CLM-W23-P4-004","CLM-W23-P4-008","CLM-W23-P4-011"],"proof_path":"attacks/lean_direct/row19_core/Trim.lean","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-R19K-005","rev":1,"rows":[19],"bin":1,"wall":"O","title":"All shifted reciprocal intervals","three_axis":"[theorem | kernel_verified | class]","status":"verified_kernel","exec":true,"hypotheses_tex":"Characteristic zero, $m\\ge1$, $A=\\alpha+[1,m]$, $0\\notin A$, $C=A^{-1}$.","statement_tex":"$(k-1)\\mathcal T_k\\le2(m-1)^2$ for $k\\ge1$. In particular $8\\mathcal T_{17}<m^2$ and $m^2<10|AC|$.","open_gap_tex":"The marking-price comparison at the tower is separate.","constants_exact":[],"scope_counterexample":"Zero makes the ratio map invalid.","next_target":"Check the four signed directions and coordinate packing against the source.","requires":[],"source_claims":["CLM-W23-P4-005"],"proof_path":"attacks/lean_direct/row19_core/Reciprocal.lean","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-R19K-006","rev":1,"rows":[19],"bin":2,"wall":"O","title":"Non-box compatible-bin decoder","three_axis":"[implication | kernel_verified | class]","status":"verified_kernel","exec":true,"hypotheses_tex":"Large popular core, bounded candidate lists, compatible populations $r_z$ and $8M_0\\le cX$, where $M_0=P\\sum_z r_z$ and $0\\notin C$.","statement_tex":"$3ac^2<4|AC|M_0$ and $2|\\mathrm{bad}|<a$ with the strict off-diagonal test. The marked version gives literal strict product growth.","open_gap_tex":"Existence of marks and prices under sum failure remains open.","constants_exact":[],"scope_counterexample":"Compatibility is tested relative to each fixed multiplier.","next_target":"Supply correctly shifted lists from the finite-place argument.","requires":[],"source_claims":["CLM-W22B-P1-012"],"proof_path":"attacks/lean_direct/row19_core/Marks.lean","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-R19K-007","rev":1,"rows":[19],"bin":2,"wall":"O","title":"Qualitative specialization and conditional energy","three_axis":"[implication | kernel_verified | class]","status":"verified_kernel","exec":true,"hypotheses_tex":"Finite nonzero set presented by bounded integer forms in characteristic zero. The price requires a preserving injection with model load $U\\le N^{1/4}$ at $p=4t$ and $c\\le N$.","statement_tex":"A common number field contains an injective algebraic-integer model preserving all product equalities. Given the priced input, $E\\le acX^{5/16}$.","open_gap_tex":"No effective degree, house, or model-load bound follows here.","constants_exact":[],"scope_counterexample":"New collisions may occur. Abstract field degree is not the required price.","next_target":"Audit simultaneous avoidance and quantitative ideal bins.","requires":[],"source_claims":["CLM-W23-P4-009","CLM-W23-P4-010","CLM-W23-P4-011"],"proof_path":"attacks/lean_direct/row19_core/Specialize.lean","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-R19K-008","rev":1,"rows":[19],"bin":4,"wall":"O","title":"All-size block conjecture","three_axis":"[counterexample | kernel_verified | instance]","status":"verified_kernel","exec":true,"hypotheses_tex":"Two-prime grid $8\\times4$, $m=2,t=7,N=128,D=133$, cap two.","statement_tex":"Sumset size $4192$ and exact rational tail $2362>2048$ refute the all-size reading of (39).","open_gap_tex":"Tower-scale arbitrary starts remain open.","constants_exact":[],"scope_counterexample":"This witness is below the cutoff and leaves the product alternative available.","next_target":"Preserve the printed cutoff in further tests.","requires":[],"source_claims":["CLM-W23-P4-013"],"proof_path":"attacks/lean_direct/row19_core/Grid.lean","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```
```claim-json
{"id":"CLM-W23-R19K-009","rev":1,"rows":[19],"bin":4,"wall":"O","title":"Reciprocal common trimming obstruction","three_axis":"[obstruction | kernel_verified | class]","status":"verified_kernel","exec":true,"hypotheses_tex":"Zero-free $A$, reciprocal multipliers, common retained $B\\subseteq A$ with cap $k$.","statement_tex":"$|B|\\le k$. For integer shifts $a>m^2$, pairwise capacity-one deletion on the reciprocal interval costs exactly $m-1$.","open_gap_tex":"The every-depth and valuation obstructions are separate.","constants_exact":[],"scope_counterexample":"Output one retains every reciprocal diagonal pair of a common subset.","next_target":"Use independent pair deletion in the tail criterion.","requires":[],"source_claims":["CLM-W23-P4-014"],"proof_path":"attacks/lean_direct/row19_core/Common.lean","proof_commit":"working tree, coordinator pin pending","proof_span":null,"audit_path":"","audit_families":["Astra"],"supersedes":[],"errata_ref":""}
```

### Completion record v2

For the normalized report digest replace just its own 64 hex digits with zeros. The handback gives the literal digest.

```yaml
completion_record:
  proved: >-
    [equivalence | kernel_verified | universal] Literal Statement iff ThreeSets at the printed cost.
    [theorem | kernel_verified | universal] Gram power bound and exact attainable deletion tail.
    [theorem | kernel_verified | class] Progression polynomial forcing, reciprocal interval tails and qualitative specialization.
    [implication | kernel_verified | class] Priced growth, non-box decoder and conditional archive assembly.
  open_assumptions: >-
    NormFactors, DivisorPrice, effective specialization and ideal-fibre price, marked-list existence and universal Supply.
    No proof of either unrestricted clause or of large-size arbitrary-start (39).
  hunches: "none"
  refuted: >-
    [counterexample | kernel_verified | instance] All-size (39) fails by 2362 > 2048.
    Common and independent deletions differ. Already recorded at ACTIVE_ERRATA.md line 397.
  do_not_redo: "Retain zero handling, strict alternatives and arity costs. No promotion past a live binder."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Kernel replay isolates the remaining number-field and mark-existence arguments."
  audit_needed: "Carbon should align the exact definitions and review the quantitative inputs listed in section 2."
  next_attack: "Construct the primitive norm polynomial and bound its per-output integer in NormFactors."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_lean4341_row19_core.md d6aa4ad866bedd09833c7f3fa0c3b47ee860dc168feab0051e0dd26a0b94bfc7"
    assembly: "attacks/lean_direct/Row19_Core_Kernel.lean 6aab9720a7a6cf50914dc7d4787e3df049061c5606deadc6243064dbffdb6148"
    verifier: "Replay.lean 2b87a404b75c2529d032f1b0a5e0b2a5026c6f8f048a5b799b904d0471a1b900"
    sources_manifest: "sources.sha256 99e9480183adcf8dd2d2346fcc8b28ba93caae21c94a59f037855920da741b15"
    replay: "logs/final.log 677f17c165f9b3fa7b69ee83a7e007435184e7218fd846308d420898a36c6e96"
    inbox: "none"
```

**EE Feedback** · The query surfaced the governing P4 and P1 errata plus Coach’s compatible-ratio and norm cards.
The errata excerpts were truncated. Direct retrieval of P4-003 and P1-010 together would make the descent easier to locate.
