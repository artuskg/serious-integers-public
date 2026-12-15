# Watchlist Stage 1 · 14 December 2026 · 14:29 UTC

WL0-20261214T142940Z-2efef0d18946 ADMITTED

**S0-C ADMITTED for custody.** Preserve Brox’s counterexample for evaluated Hodge lattices and its local tensor results, TwinGoldFqt’s revised hypotheses and three RH replay proof patches. **No S0-W or S0-X admission.** No change to the 41 targets or nine open obstructions. Gate C +0/6, Gate D +0/6. One lineage **[unchecked] throughout**, including the tests below. No downstream premise or compute authorization.

**Ack disposition.** The coordinator can safely run `watchlist_stage0.py ack` for the three Git targets once this report is reviewed and lands at HEAD, provided the dispatch remains current and all three base digests still agree. **Not ready on this untracked file.** No ack run. The failed HTML source is excluded. Object reads only, no checkout, fetch, external execution, build or olean use. Lean 4.34.1 remains the only eligible toolchain.

## 1. LOAD-BEARING PROVED

### 1.1 Frozen intake · EXACT-COMPUTED [theorem | unchecked | finite_test] · exec: true

Local HEAD `519e085614c0e728bd1a360860ed3ba0fe4126b1`. The 54,666 bytes of `out/poll-20261214T1429Z.json` equal the archived delta. SHA-256 `51602756014dccc4bc2dad80bf31df8b036b4569c04147d63fb80a476fff7fff` matches dispatch state. The tracked watchlist equals HEAD, SHA-256 `361c9d2acf69667f4379d043121259cd9b1ff9f51a858c53c2010a7e0fe23bad`.

The run log confirms 33/34 OK. The poll reports exit 30, three open sources and no baseline errors or pending retries. Brox `all_forks` is unsupported. The dispatch is unacknowledged and unsuperseded, with a 12-hour dispatch window ending 15 December 02:29:40Z. The overlapping 08:21 dispatch is already superseded.

| Source | Items, refs before → after | Canonical base → target SHA-256 prefixes | Latest issue UTC |
|---|---|---|---|
| `gh:josebrox/absolute-shtukas-reverse-engineering` | 25, 42 → 46 | `5edd35291586` → `d5c0e66995fd` | 14:26:38 |
| `gh:primitiveprime/twingoldfqt` | 2, 2 → 2 | `968d8077b90d` → `6f281bf281c0` | 11:09:13 |
| `gh:rohanarun/alpoge-rh-replay` | 6, 1051 → 1054 | `3db7d86ca078` → `22b1fbe62135` | 11:49:33 |

I rehashed all nine Git capture blobs and matched the HTTP probes to the issue pages. I reconstructed each target from the advertised refs (excluding synthetic PR merges) and the issue events, including their fingerprints. All 20 audited bodies matched their previous dispatch targets and receipt digests. Compact sorted JSON of the three source-to-digest pairs reproduces the delta suffix. See `tools/watchlist_stage0.py:1239–1335,1803–06,1974–89,2011–33,2181–2217`.

**Hexagon 2612.01634v1 HTML.** One `http_500` at 14:29:40Z. The 5,405-byte error body hashes to `1d85b0ea7fa95f4644d1080272e582f4b03f579bd38a2ae6d9947debd69a8c41`. The last successful observation at 08:49:06Z matches the 07:34 audit acknowledged at 08:20:32Z. Both record 28,714 normalized bytes and SHA-256 `5c6feddd365e6e8609b094f68a161a55d30243ef9957887622e6b3ddbfc78362`. Receipt digest `86ba112ac4d8157f59dec9e9f9bb65af2063c6fe72e413aeb6771a32d3661f8a`. The failure leaves `seen` intact and has no dispatch target (`watchlist_stage0.py:1866–76`, `EXTERNAL_WATCHLIST.json:2011–23`). Current page unknown.

### 1.2 Ref and parent ledger · EXACT-COMPUTED [theorem | unchecked | finite_test] · exec: true

Brox branch names below omit `refs/heads/research/` except main. Each # denotes `refs/pull/<number>/head`. Five Brox PR aliases match their branch’s entire delta. New refs use all audited tips as exclusions. The two new support refs share the M commit and diverge immediately after it. The three RH branches start at unchanged main `3c375647699e92bb3e6acb1ab90f45830f895843`. TwinGoldFqt main stays `67d6ad6bf08ec995e388916cc9f79ba55e717019`.

| Key and ref | Audited ref → captured tip | Commits | Edge path occurrences / union / net | Net A/M |
|---|---|---:|---:|---:|
| M `main` | `bc3ed8065ee2aae44a5e3664b91531a2868f2654` → `9603129d23deab9d32995ed745fe58d7094222dd` | 1 | 19 / 19 / 19 | 4/15 |
| C `F0-5c-C-additive-period-geometry` #9 | `f0fb16812127062be6dc3da25ae22654be44e1cb` → `eb3d2310e1c04dd82e24ff97e72ccfad67030d28` | 16 | 16 / 14 / 14 | 13/1 |
| E `F0-5c-E-relative-addition-geometry` | `c7d3def6f72ad8063e55ad51dcda2bdc1304550f` → `3c27f9d9a22d711433ffa152efd579efe1e1429a` | 16 | 16 / 14 / 14 | 12/2 |
| K `F0-5c-kummer-frobenius` | `17c2a51c01fa3f2ab8bf9f4400c3acf698f95136` → `fb032f0e9cfb983dcd5cfcd1bec4d399def50746` | 6 | 32 / 29 / 28 | 28/0 |
| H `F0-7a-H-arithmetic-hodge-extension` #19 | `daba25ea55c9b3ddc53587cd8bd8f6e0e92a3e4a` → `04d322a9050a29242a42fa4ef811bb0b4ca52664` | 2 | 19 / 17 / 17 | 15/2 |
| T `F0-7b-T-inner-arithmetic-tensor-geometry` #40 | `2787cedfbd2d64084089090267d4ad3db98dcf5a` → `4c75035a1efdb96cfb416befb430fb48fd3285bd` | 2 | 8 / 8 / 8 | 8/0 |
| S13 `support-S014-coherent-descent-audit` #42 | new → `5d48a7314a6845631a9491acefb3c0f938d2e829` | 7 | 25 / 25 / 25 | 10/15 |
| S14 `support-S014-cost-sensitive-tate-endpoint` #44 | new → `5ac51cf7193fd4bda8b17b775436c104f609f792` | 13 | 31 / 29 / 29 | 13/16 |
| F #1 | `b154913a88d0ddb3be7c74dc5aad592a6b0cf080` → `4677988eec687df402a3bf62c9a796212a1e1622` | 3 | 22 / 15 / 15 | 6/9 |
| R #35293 | new → `0ab39ecc4b1e4c686206c8bc88f835e0d9f1de8e` | 2 | 2 / 1 / 1 | 0/1 |
| S #35294 | new → `425811acc16d81628ae42362fbccc8010ee79e4f` | 1 | 1 / 1 / 1 | 0/1 |
| U #35295 | new → `5436b076c048d421532ce0182aee79daa19bee11` | 1 | 1 / 1 / 1 | 0/1 |

For new refs “net” is my diff from the parent of the oldest added commit. All moves are fast-forwards. Each child below has **exactly one parent**, the preceding child or the table base at the start. S13/S14 list only the suffix after M. Numerals after a slash count paths when greater than one.

- M `9603129d23/19`
- C `bdd173f1a4 4e5449a862 ad4564294c 11364c48a1 b950538337 2db1a5be35 85d6d0cd9e 3b27464151 9332f761a3 e3871be68f 8870557a9c 1cd395dda6 85c2467b08 cc6ef27023 9c412658d9 eb3d2310e1`
- E `298aff0ad9 7a906e9cf0 2ee4b23c0b bad0dbeaeb 743feea3c3 f00437d4ab 1590107ac8 574a3ba48e 47a5b4f027 f4cf6739a4 22a61a4b23 e54401a68d d09950e23f b2c4884470 fb171969b7 3c27f9d9a2`
- K `5dc49f8422/9 e115271890/13 906bcfad89/2 4fa07d2d3a/2 44b6b79072 fb032f0e9c/5`
- H `dedf690529/10 04d322a905/9`
- T `56a40e7d2a/4 4c75035a1e/4`
- S13 `3e859b1a23 fec71f5b38 a6c9da8301 6d0c52e204 3ecb931b79 5d48a7314a`
- S14 `2be9dfa022 708b085b1c ec5e360e7c 387b3d2314 4e4e614439 1b99fd4c06 4857aff686 1114f59d4f db369a2650 0aeab22302 df8ddb28d5 5ac51cf719`
- F `7d9d069104/15 b591023fa5/4 4677988eec/3`
- R `acc9a6016d 0ab39ecc4b`
- S `425811acc1`
- U `5436b076c0`

Reproduction from bare objects with Git 2.54.0. I compared keep refs, ordered `rev-list` ranges, `log` trees and raw parent headers, recomputed typed SHA-1 IDs of commits, root trees and changed blobs, and compared all 17 ordered ref deltas, touched unions and all supplied endpoint status/path pairs. No withdrawals or merges. Stage 0 prior coverage at the pinned HEAD returned no commit hits. Generic path hits do not establish coverage.

| Source | Distinct edges | Path occurrences / unique touched / unique net | SHA-256 of parent-edge evidence |
|---|---:|---:|---|
| Brox | 61 | 128 / 116 / 115 | `c8cc6e96bc897c96de3c24f345c987d9c7fb8010cf7cba566cd466e7d92d54f2` |
| TwinGoldFqt | 3 | 22 / 15 / 15 | `fde55691f7b8ccf1910a014513dd9ff72c4db5ed2e49f7d4edcf7dfa705f45a8` |
| RH replay | 4 | 4 / 3 / 3 | `295846dc120056298a5b5355dc0c829325b7a7e698eb1283a99a938ad6f00d23` |

For each source sort distinct full child IDs ascending. Concatenate for each child `child SPACE parent LF` in ASCII and the bytes of `git diff-tree --no-commit-id --no-ext-diff --no-textconv --raw --no-abbrev -z --no-renames -r parent child --`. This binds paths, modes, statuses and both blob IDs. Only transient path is K’s `.github/workflows/a59-odd.yml`, added at `906bcfad89`, modified at `4fa07d2d3a`, deleted at `fb032f0e9c`.

**File inventory.** The pinned JSON gives the complete ordered lists in `sources[slug].items[i].paths_touched`. For Brox, indices 0–7 follow the table and 8–12 repeat H, T, S13, S14 and C respectively (#19, #40, #42, #44, #9). F uses index 0 and R/S/U use 0–2. Every moved ref also records `tree_diff`.

**Discussion scope.** All nine PRs were open and unmerged. Brox #9/19/40 are updated drafts, #42/44 new non-drafts, all owner-associated. On #8/10/11/18/39 the counters moved 66→72, 134→141, 77→83, 42→47, 7→12. Titles and bodies of all eight existing Brox items match 07:34. New #41/43 each show one comment. The captures omit comment texts. TwinGoldFqt draft #1 changed its body. RH #35293–95 are new non-drafts. These four PRs show association `NONE`. Re-pin on merge.

### 1.3 Two-point price · [counterexample | unchecked | instance] · exec: false

T `CP-T05:151–62,183–223` takes $H=D\log r$, $P_v=w_v\log\sum_j\sigma_{v,j}^{\lambda/w_v}$ with $w_v=D$ at finite places and $D+\lambda/2$ at infinity. Consider rank three, $D=1,\lambda=2$. H `CP-H09:15` gives $[1,12058654,0,364773376,0]$. From $b_2=48234617$, $b_4=729546752$, $b_8=-364773376^2$ one gets
$\Delta=-b_2^2b_8-8b_4^3=2^{34}3^4 5^{12}7^6 11^4 23^2$, $\gcd(\Delta,b_2^2-24b_4)=1$. Hence multiplicative bad primes with product $53130$.

H `research/arithmetic-hodge-extension/37-adelic-hodge-multiplication-and-polarization.md:5–22` starts its product statement at **three** inputs. For two inputs the same calculation is direct. At a bad prime $p$ the charge for $i$ copies of $w$ is $\lceil i/2\rceil$. Evaluated degree-one bases $f,pw$ multiply into $f^2,pwf,pw^2$ with columns $e_1,e_2,e_2,p e_3$. The Smith norms are $1,1,p^{-1}$ at bad primes and all one at good primes. Orthogonal projection onto the symmetric square with the quotient metric has three singular values one at infinity. Consequently
$$
\exp\sum_v(P_v-H)=3\prod_{p\mid53130}\frac{2+p^{-2}}3=\frac{9235539}{28513100}<1.
$$
Grouping the native factors before taking invariants removes those carries and gives $3$ in this model. With primes 2, 3 and 5 the product including the initial 3 gives $323/300$. Adding 7 gives $3553/4900$. These controls vary the profile only. The computation proves the sign for the specified lattices without assuming any period estimate.

### 1.4 Reflected regular box · [theorem | unchecked | instance] · exec: false

One reflected class admits the finite decomposition required in `SplitExpansionInput`. Use $q=3^{16}>(600e\cdot3)^2$, $n=j=l=d=303$, $Q=1,B=-1,h=0,T=2X^{303}$. Then $(u,v)=(0,T)$. See F `TwinGoldFqt/LongReindex.lean:335–39,441–62,536–59`, `AveragedAssembly.lean:10–20,45–58`. Take $R=X^3-X-1$, $a=1$, $Y=X^{300}+X$. The cubic has no root over $\mathbf F_3$ and stays irreducible since $\gcd(3,16)=1$. Modulo $R$, $T=2X^2+2X$, so both new offsets are units. Here $D=300,t=100,s=1$.

For $\deg U<100$ put $C=1+R(Y+U^3)$, $Z=T-C$. Both are monic of degree 303. For $f=C,Z$ and respective slopes $A=R,-R$ the numerators $Af'-A'f$ are $N_1=R^2+1$ and $N_2=N_1-T$. Both have derivative $2RR'$ with $R'=-1$, are nonzero modulo $R$ and equal 2 at zero. Hence they are squarefree and prime to $RX$. Subtracting shows they are coprime to each other. Thus the first odd label outside $RT$ is $6>1$ and no positive-degree overlap exists (`AveragedExceptions:12–14`, `AveragedBound:88–89`).

Since $C(0)=1-U(0)^3$, the gate removes exactly $U(0)=1$. For each $f$, $\mathrm{Res}(f,N_i)=\mathrm{Res}(f,A)\mathrm{Res}(f,f')$ and the first factor is constant nonzero since $f\bmod R$ is fixed. Pellet’s formula and resultant reciprocity therefore express $\mu(C)\mu(Z)$ up to a fixed sign as the product of residue quadratic characters of $f$ at primes of $N_i$, including zeros. Substitute $U=J$ and subtract $U=1+XJ$. In each residue field inverse Frobenius makes each argument affine in $J$ without changing its character. Its slope is a cube root of $\pm R$ times $1$ or $X$, hence invertible.

This gives two `LocalSignPiece` terms, $b=0$, widths $100,99$, squarefree conductor degree $309\le612$, and witness polynomial $N_1N_2T$ of degree $612\le4n$ (`lean-audit/ExternalBridge.lean:195–207,494–506`). At $d=300$ one instead gets $s=0$ and $L=1$ always triggers the overlap exclusion. That vacuous case cannot test the decomposition.

### 1.5 Independent arithmetic controls · EXACT-COMPUTED [theorem | unchecked | finite_test] · exec: true

I used in-memory integer, rational and polynomial arithmetic only. No upstream checker ran.

- In §1.4, Euclidean gcds over $\mathbf F_3$ for $U=0,1,2$ give respectively $(\gcd(C,T),\gcd(C,C'),\gcd(Z,Z'))=(1,1,X-1),(X,1,1),(1,1,1)$. At $U=2$ the weight is $+1$ since both nonzero discriminants from $\mathbf F_3$ become squares. No sum over the whole box was enumerated.
- S14, $N=5$, depth 2, all top labels 1, site grades twice the digit sums with the output negated. Two paired words in each leg are $(01,10),(12,21),(13,31)$. Of the eight mixed triples only equal indices satisfy input sum = output modulo 5 coordinatewise. Grades are $(2,1,2)$. Appending $(4,2,1)$ cancels all grades with one common unit wrap $4+2=1+5$. Its inverse normalizes both entries. This tests a nontrivial diagonal, without testing the asymptotic theorem.
- H `research/arithmetic-hodge-extension/45-charged-pell-and-growing-rank-radical-gain.md:14–61`. Integer Sylvester determinants reproduce $\mathrm{disc}(P)=-2^{20}3^{17}$ and $\mathrm{Res}(P,C)=-2^{20}3^{29}$. For $\epsilon=3+2\sqrt2$ I checked primality by trial division and the displayed orders of $\epsilon^2$ by powering at each order and dividing it by each prime factor. All divide twice the seed $43009932947869241773965$. At $(i,p)=(7,13),(15,31),(773231,1546463)$ the pairs for $\epsilon^i\bmod p^2$ are $(-1,0),(1,0),(1,0)$. In each case $i-1$ fails even modulo $p$ in the second coordinate. The extra product $623224589$ exceeds $864\cdot32\cdot1000$.

## 2. CONDITIONAL / PARTIAL / NUMERIC

### 2.1 Brox · S0-C ADMITTED · [implication | unchecked | class] · exec: false

Line references use the indicated branch tips. Checkpoint IDs locate files under `checkpoints/`. Upstream proofs and run claims remain single-source evidence. M `BOTTLENECKS.md:291–93` and `manuscript/STATUS.md:37,277,317–18` retain independent positivity, marked realization and global degree as open. M `CP-093:7` reviewed A57, C47, E35, H14 and T04. It cannot stand in for their successors. S14 `CP-S14:16–27` covers T05 and part of H15, with E37/A59 still at working pins.

**Root lattices and prices.** M’s 19 paths include the two limit registers, CP-093, proof, computation and coordination. M `research/intrinsic-comparison/derived-tensor-descent-and-integral-paths.md:7–63` compares tensoring invariants to taking invariants after tensoring perfect graded complexes over $A[z]/(z^m-\pi)$. Complementary residues sum to $qm$ with $q\le s-\lceil s/m\rceil$. Multiplication by the complementary powers and $\pi^{s-\lceil s/m\rceil-q}$ supplies the charged inverse. S13 adds six paths. `CP-S13:7–17` extends to compensated orders with residual stabilizer $h$ and reports costs $t-\lceil t/h\rceil$ forward and $s-\lfloor s/h\rfloor$ reverse for $s$ inputs, $t$ outputs. Scalar clearing may kill the mark.

T’s eight paths pair T04/T05 with their replies, checks and outputs. `CP-T04:124–215,265–310` prices specified marked interpolation and rational Hodge routing. `CP-T05:42–95,97–135` transfers the rational modular order for **fixed free unmarked** data with divisible and real-small errors. That tolerance loses exact denominator data. T24–25 (240–356) require Cartesian marks or specified permutation symmetry.

For a single cut T23.5 (183–215) gives the weighted excess
$$
\sum_v n_v(P_v-H)=\tfrac{\lambda}{2}\log r-\tfrac{\lambda}{r}(\widehat{\deg}U+\widehat{\deg}V)+\sum_v n_v w_v J_v,\qquad J_v\ge0 .
$$
Here $U,V$ are saturated support spaces and $J_v$ is the log mean exponential of the centered log singular values scaled by $\lambda/w_v$. One determinant gives the degree term by the product formula. Standard based metrics force nonpositive support degrees by taking a nonzero wedge coordinate. §1.3 tests the extension beyond that domain. A simultaneous degree estimate on crossing cuts is missing (`CP-T05:366–70`).

**Tate diagonal.** S14 adds ten paths. `research/intrinsic-comparison/CP-S14-low-clearing-tate-rate.md:7–50,78–129` claims for fixed $N=p^n$, $E=\prod_{a<N} B[x_a]/(x_a^N-U^a)$ over $B=\mathbf Z_p[r]/(r^N-p)$, unit $U$, that the three-site multiplication tensor has sharp diagonal growth factor
$N\min_{0<x\le1}(\sum_{j<N}x^j)x^{-(N-1)/3}<N^2$
under subexponential copies and sublinear scalar valuation. Shifted top coefficients cost at least $\lceil u/\varphi(N)\rceil$ at excess $u$. Saturate low-weight images before cancelling the scalar. Conversely use the cited tight-support free-diagonal theorem, fix the three digit sums to preclude wraps, then fix grades and append one neutralizing factor. Verify that theorem’s support hypotheses and the saturation step before relying on sharpness. Growing levels, intermediate prices, marks and global degree remain open.

**Vertical comparisons.** C and E each change three checkpoints, three replies and eight research or reference files. On the surviving inverse row at 5 the absolute and relative classes behave differently.

- C `C47:7–13`, `C48:7–14`, `C49:9–13` pass from supported vertical classes to charged returns. For $M=5^n$, $v=1,2,5$, the strict exponent $D=v(2M-1)$ becomes $D+\min(0,n-2v+1)$ up to homotopy, still at least $n$. The relative exterior maps in weights $\ge2$ are claimed nullhomotopic while finite tensor powers retain a form line. This leaves the original two marks and primary trace separate.
- T `CP-T04:44–90` and M `CP-093:35–39` retain the prescribed precision path and its order-five integral boundary. E `CP-E35:29–48`, `CP-E36:19–45` and S13 `CP-S13:19–23` distinguish an absolute lift from a relative lift. Weight-one products hit the selected $Z$ coordinate but miss the simultaneous depth $v-1$ coordinate at $v=1,2$. This detector vanishes at 5.
- E `CP-E37:13–44` treats the absolute class in a restricted range. Frobenius contraction and low-weight derived de Rham comparison annihilate the vertical weight-two complex for $G=5^{n-N_2}$ by $5^{2(n-N_2)+4}$. If $N_2\ge2(n-N_2)+4$, the integral lift is killed by $L_2=5^{N_2}$. Its first-bottom **absolute** inclusion then vanishes while the canonical relative path survives. $(n,N_2,N_1)=(10,8,9)$ meets equality, $(9,7,8)$ fails. Check the animated comparison in `research/relative-addition-geometry/100-frobenius-contraction-and-integral-torsion.md:77–92` before using this chamber. No broad-schedule or other-sector implication.

**Kummer.** K’s 28 net files cover A57–59, three proofs, replies and 19 computation paths. `CP-A57:7–9` reports fine vanishing for $P/16L$ and its quotient by 2-torsion. `CP-A58:7–10` supplies a binary lift at 64 after the restricted failure at 32 and a central correction. `CP-A59:7–12` and `research/kummer-frobenius/A59/local-cups-and-octic-layer.md:113–169` reduce the strict714 trace modulo 32 to $-8S$ or $-8(S+3)$ for labels 7 or 15. Parity leaves two possible values, 0 and 16. Five readings of **one global primitive** remain missing. The reported order-eight obstruction excludes exponent-four extensions over the specified enlarged field. It gives no uniform class-kernel estimate.

**Pell.** H’s 17 files cover H14–15, AHE58–64, references, replies and checks. `CP-H14:7–31,75` gives a blockwise gap under shallow-power restrictions. `CP-H15:7–26` and AHE62:64–115 combine the seed in §1.5, a fixed field with claimed root discriminant bound $<864$, odd-prime lifting and Lucas primitive divisors. On the resulting sequence they claim $\bar n+\log\mathrm{rd}(K)<2h_F$ eventually and $(2h_F+s)/(\log h_F)^A\to\infty$ for every fixed $A>0$, where $s$ is the Hodge minimum. Verify the height normalization and uniform primitive-divisor estimate. Even $\exp\sqrt{\log h_F}$ beats all such powers while remaining $o(h_F)$. `CP-H15:42–65` distinguishes derived permutation invariance from coherent lifts and filtered from arbitrary returns.

### 2.2 TwinGoldFqt · S0-C ADMITTED · [implication | unchecked | class] · exec: false

At F, `TwinGoldFqt.lean:63–67` imports five new `Averaged*.lean` modules (`Split`, `Exceptions`, `Bound`, `Classes`, `Assembly`). The remaining nine paths are `.github/workflows/lean-audit.yml` and `lean-audit/` files `AVERAGED_PRIMITIVE.md`, `ExternalBridge.lean`, `PrimitiveImports.lean`, `README.md`, `TGFQ-ASTRA-01.md`, `chowla35.sha256`, `gate_check.py`, `replay_bridge.sh`. The draft reports successful CI 49271224647 on Lean 4.35.0 and a separate bridge using LeanEval-solutions `88fe48fb09ede5083add0877f1b2247f68c7a5dd`. Neither was replayed.

Compared with 08:49, `7d9d069104` implements the averaged partition, `b591023fa5` shares one primitive estimate, and `4677988eec` converts distinct local signs by CRT. For odd characteristic $p$, $q>(600ep)^2$, split $W=a+RY$ at prime degree $\lfloor d/100\rfloor$ coprime to $QBT$. Exclude at most two bad classes, large common divisors and small first labels. The default `AveragedAssembly:144–65` still takes `ExternalProgressionSaving K (1/50)` and `AveragedRegularInput K p`. The latter asks for uniform $Cq^{t-cn}$ on every surviving signed box, $c>0$, $t=\lceil(d-\deg R)/p\rceil$.

Optional `ExternalBridge:59–69,125–56,195–207,312–38,367–87,494–541` instead needs both of the following.

1. `IntervalBettiInput` for monic squarefree degree $m$, every translate and $t<m$ where $2(\sqrt q+1)\binom{m-1}{t}q^{t/2}<q^t$. The norm-polynomial character sum must be bounded in absolute value by $\sum_i\beta_i q^{i/2}$, supported in degrees $t,t+1$ with $0\le\beta_i\le2\binom{m-1}{t}$.
2. `SplitExpansionInput` for every surviving box. With $s=\lfloor t/100\rfloor$ exhibit $b\le s$, nonzero $F$ of degree $\le4n$ and at most $q^b 2^{3\omega(F)}$ pieces. Each has size $\le q^{t-b-s}$ or is a scalar of modulus at most one times a sum of products with one affine sign per distinct prime, invertible slopes, nonempty conductor of degree $\le2n+2\lfloor d/100\rfloor$, width $t-b-s$ to $t-b$.

§1.4 meets the second input in one reflected box only. The shared multiplier $R$ prevents direct reuse of coprime-pair lemmas. The averaged estimate bypasses the old fixed-fiber comparison (6). Even granting both asymptotics supplies no signed number-field lower margin.

### 2.3 RH replay · S0-C ADMITTED for provenance only · [theorem | unchecked | finite_test] · exec: true

The four parent diffs change only proof bodies under `grh/src/`. `grh/lean-toolchain:1` says 4.37.0-rc1. The unchanged `STATUS.md:3–5,21` records pending checks as of its own November date. No current build conclusion follows.

| PR | Only changed file at tip | Action |
|---|---|---|
| #35293 | `New/UpperBound/Objects/LiftChains.lean:102–03,146–50,263–97` | Compose individual lift identities by induction and use direct successor bounds. |
| #35294 | `New/OneLift/HeckeValues/CharacterLiftNorm.lean:347,398–99,555–73` | Reorder products and cancel the nonzero level index explicitly. |
| #35295 | `Lib/CM/FiniteLattices.lean:49–51` | Specify the summand for translated `HasSum`. |

No new theorem statement, period normalization, Smith bound or archive adapter. Drop timing claims as mathematical leads.

### 2.4 Archive screen · [implication | unchecked | class] · exec: false

Rows are the 41 unmodified `Statement` declarations in filename order, tree `8c3d5478ea29beb686fda26c93088e09b2f1e045`. I compared them with the changed mechanisms and the latest revisions in `tools/OBSTRUCTIONS.json` (SHA-256 `efcad10a6ac66d09a9ae73a948fc8e54472e237e753117f2994438639717a5ae`). No added endpoint line names an archive file stem.

| Rows | Closest result and missing implication |
|---|---|
| 01–03, 33–34 | H15 controls a sequence. `OBS-W1-PRICE` still requires a fixed polylog degree price, relative slopes and Row 02’s `tower 3 (12 * n + 90)` for every $n$ and coprime sum (`AbcInequalityRationals:17–18,40`). No uniform field or rational Szpiro inequalities, Faltings or Tamagawa bounds (`SzpiroConjectureSharp:237–51`). |
| 15–16, 18, 39 | T23 treats a single cut. `OBS-W1-TENSOR` also touches 02 and 25. It needs a simultaneous planar comparison over enlarged fields. §1.3 leaves the based crossing-price work intact (`astra63_w23_w1_crossingprice_3pins_lean4341.md:3–5`). No approximation threshold, small hyperplane or Vojta cutoff. |
| 04, 10, 20 | F gives absolute errors over finite fields. `OBS-W2-SIGN` rev 2 requires positive attainment for genuine $\kappa=1$, $A_5$, conductor $1762^2$, height $6/5$. K’s Artin reading supplies no entire Euler product. Neither it nor the RH patches give both Dedekind multipliers or the all-number-field zero clause (`ArtinHolomorphy:42–51`, `DedekindConjecture:10–22`, `ExtendedRiemannHypothesis:8–12`). |
| 09, 24–25, 28, 35 | `OBS-W3-CLASS` still needs a uniform bound outside the division and genus images. `OBS-W3-MODEL` needs arbitrary original-field inputs with bad reduction and both Below comparisons (`LangSilvermanConjecture:335–70`). No uniform large image, semiabelian height or torsion result. |
| 19, 27, 31–32 | `OBS-R19-SUPPLY`, `OBS-R27-PENCIL`, `OBS-R31-CHARTS` remain open. Special finite-field boxes and fixed-algebra diagonals give no universal ManyTerms decoder, PencilArithmetic or CoverArithmetic, datum-dependent ArithmeticCharts or effective zero decision. |
| 05–08, 11–14, 17, 26, 29–30, 36–38, 40–41 | No scheme bounds, exceptional sets, addition laws, coset equations, effective curve or variety models, uniform point counts or Shimura intersection and height bounds. |
| 21–23 | No four-term exceptional-line estimate or polynomial pairing injectivity, including the 421 threshold. |

`OBS-NS1-COMMON` remains open. No one Tier-1 object yields new deductions on two walls with a preregistered third-wall prediction.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**Material qualification [counterexample | unchecked | instance].** §1.3 defeats the uncorrected extension of a based inequality to separately evaluated Hodge lattices. Brox itself reports the failure. No refutation of an archive statement or of the based theorem. Proposed coordinator row only.

| Source | Claim | Verdict | Required guard | Audit |
|---|---|---|---|---|
| `local-replay` | Dropping support degrees in the two-point price for separately evaluated Hodge lattices | **REFUTED on that extension [unchecked]** | Brox T05:183–223, half jumps at conductor 53130, rank 3, distance 1, lambda 2. Smith exponents (0,0,1) give 9235539/28513100 < 1. Retain the determinant degree correction. Native grouping gives 3. This example leaves the theorem for standard based norms and the crossing-price argument intact. | `astra63_w23_watchlist_stage1_1429z.md` §1.3 |

## 5. DO-NOT-REDO & KILL CRITERIA

- **S0-C ADMITTED.** Preserve these pins and qualifications. Drop duplicate PR aliases, workflow churn, counts and timing as independent leads. If a head merges or is rewritten, re-pin before attribution.
- **Brox transfer DEFERRED.** If a common marked restriction controls the actual support degrees on crossing cuts or a uniform radical estimate meets the printed degree and intercept costs, reopen Wall 1. If a scalar kills the finite mark, stop that substitution. Reopen K’s bit only on linked global readings.
- **T1-FIBER DEFERRED.** If the two optional inputs hold uniformly for both signs, reassess the averaged asymptotics. Reopen (6) only on independent unscaled fixed-fiber comparison with gates and collisions. If the HTML fetch succeeds, compare with the retained digest before admitting any delta.
- **RH transfer DEFERRED.** Reopen on a new statement-level bridge to the all-field zero condition or a changed integral normalization. Require distinct-lineage review before scientific reliance on any survivor.

The report digest uses the earlier watchlist convention. Replace only its own 64 hex digits by ASCII zeros before hashing UTF-8 with final LF.

```yaml
completion_record:
  proved: "[theorem | unchecked | finite_test] Reconciled 68 one-parent commits, all 33 changed items and preserved HTML receipt. [counterexample | unchecked | instance] Evaluated half-jump ratio 9235539/28513100. [theorem | unchecked | instance] Two-term reflected expansion at degree 303."
  open_assumptions: "Upstream derived comparisons, uniform tensor and radical prices, global Artin reading, interval Betti estimate and full signed decomposition await proof or independent verification."
  hunches: "none"
  refuted: "The uncorrected extension to separately evaluated Hodge lattices fails for the rank-three profile in section 1.3. Based norms remain outside this counterexample."
  do_not_redo: "Stop when scalar clearing erases the mark. Do not infer a fixed-fiber bound from a changed partition or count proof patches as new statements."
  gate_c_delta: "+0/6. Gate D +0/6. No archive file closed."
  research_leverage: "MEDIUM — explicit distinction between two source lattices and a nonvacuous reflected test. No registered obstruction discharged."
  audit_needed: "One distinct lineage should check T23 against the precise lattice conventions, S14 saturation, E37 extension and both optional finite-field hypotheses before use."
  next_attack: "Check T23.5 on a pair of crossing cuts using the same global tensor, recording both support determinant degrees and each lattice change."
  deliverables_sha256:
    report: "astra63_w23_watchlist_stage1_1429z.md fc06b63a4e7ab83f5c400527149defae49f145a417e0c7646d823305465e7097"
```
