# One planar price for crossing cuts · OBS-W1-TENSOR · 14 December 2026

**Decision.** Stop trying to disprove existence over actual number fields. The pinned theorem uses only the three standard axioms, and the AWS proof supplies a single price with the mixed-place estimate for every finite planar layout. Keep the Tier-1 derivation open. The standalone task is to construct such a price and prove the integral obstruction below for that same price.

Local reference `ae5901b194fd504dc47bad10609824e8b5783ab1`. Compare `44d41a79`, *prior interface audit* *(private archive)* and [§1.2](astra63_w23_watchlist_stage1_0734z.md#L30). CP numbers below refer to [the Wall 1 series](../persistent/astra63_wall1_common_theory/).
The 106-file `trusted_imports/MANIFEST.json` (SHA-256 `723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92`) omits this theorem. External diagnostic only. **Gate C +0/6, +0/41. Gate D +0/6, +0/41.** No archive statement checked or changed. One lineage, paper extraction **[unchecked]**.

## 1. LOAD-BEARING PROVED

### Replayed statements · LEAN-CERTIFIED · exec: true

[theorem | kernel_verified | universal] `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_price` is a closed theorem with type definitionally equal to `Price.HeightInput` (kernel equality, no universe parameters). In the namespace `OAI.NumberTheory.ExtendedRiemannHypothesis`,
```lean
∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
  ∃ H : ColdPrice K, H.height ∧ H.tpUpper
```
`tpUpper` gives $H(T)\le p\ln 2$ from a `TP` bound of $p$ bits after inclusion into ℂ. Only `height` is needed below. The following abbreviations specify the Lean predicates.

* $K$ is a number field in `Type`. For every finite $X$ in `Type`, layout $L$ in the plane, $0\ne T:X\to K$, write $H(T)$ for `H.real L T`. Use `H.val` with bottom for zero in all price inequalities. Powers group corresponding sites.
* $n_v=\deg(v)/[K:\mathbb Q]$. A finite `FinPlace` has $\deg=ef$ and uses the Mathlib absolute value to power $1/(ef)$. At infinity `InfinitePlace.mult` is 1 or 2. $F_v$ is maximum entry norm at finite places and $\sqrt{\sum_x |T_x|_v^2}$ at infinity. See `Arith/Place/Defs:77–110,171–186` and `audit/types.log`.
* A successful power $m$ for fixed $\delta>0$ and real rates $r_v$ means **for each required place separately** there exists $Z_v:(\mathrm{Fin}\ m\to X)\to K$ with
  $H(Z_v)\le m(H(T)-\delta)$ and $F_v(T^{\otimes m}-Z_v)\le e^{mr_v}$. This includes zero residual without using Lean's real log at zero. Unbounded means `∃ᶠ m : ℕ in atTop` with a common $m$ across places.
* **F**, `H.height`, assumes every entry integral over ℤ. For any finite set $s$ of finite places, unbounded success on $s$ implies $\sum_{s}n_v r_v+\sum_{\infty}n_v\log F_v(T)\ge0$. See `Price/Height/Spec:25–44`.
* **M**, `W1.M`, allows arbitrary $T\ne0$ and finitely supported rates on all places. Unbounded success everywhere implies $\sum_v n_v r_v\ge0$.
* **Selected**, `W1.Selected`, allows arbitrary $T\ne0$ integral outside any finite $s$ of finite places. Unbounded success on $s\cup\infty$ implies $\sum_{s\cup\infty} n_v r_v\ge0$. The finite set may omit dyadic places when integral there.
* **ArchOnly** says that for each integral $T\ne0$ one cannot have **for every** $m\in\mathbb N$ a single $T^{\otimes m}=E+Z$ over $K$ with $F_v(E)\le e^{-m}$ for every infinite $v$ and $H(Z)\le m(H(T)-1)$. The two tensors may depend on $m$.

[equivalence | kernel_verified | universal] For **each** `H : ColdPrice K`, **M ↔ F ↔ Selected ↔ ArchOnly**. Roots `W1.mIff`, `heightIff`, `exactCore`, `barrier` in `CoreIff.lean:11–46` and `W1.F_to_M` in `Bridge.lean:298–364`. Selected ⇒ ArchOnly takes $s=\varnothing$, archimedean rates $-1$ and gap 1. ArchOnly ⇒ F uses `Price.Height.archOnly_height`. The four core roots reach 558 declarations from 29 OAI modules and **do not reach** `exists_price`. They still use external results.

[implication | kernel_verified | universal] `W1.pull` descends M along any field embedding $i:K\to E$ to `H.restrict i`. `W1.selected` uses rates zero and $Z_v=0$ outside $s$. See `Transfer.lean:12–33,49–79`.
[theorem | kernel_verified | universal] `W1.allFields` and `globalPrice` give existence with M and Selected respectively for **every** number field. For $f:K\hookrightarrow\mathbb C$ take $E=f(K)\vee\mathbb Q(i)$, use `exists_price` on `E.toSubfield`, apply F ⇒ M, then pull back. `Place.weighted_comap` preserves the mean, `FinPlace.abv_comap` and `InfinitePlace.comap_apply` preserve the error bounds. No claim about descending `tpUpper`. See `Transfer.lean:35–47,80–82`.

[theorem | kernel_verified | universal] `W1.crossingPrice` gives one `H` with Selected, monotonicity for every `Layout.Res`, folding on each nonempty finite site superset, change of `H.real` at most $d\log |Y|$ when moving a finite leg $Y$ by $d$ (Lean uses `Real.log 0 = 0` for the empty leg), and these exact formulas (`Quad.lean:13–77`).
* `W1.wires` prices $I_X^{ac}\otimes I_Y^{bd}$ at $d(a,c)\log |X|+d(b,d)\log |Y|$ for any finite nonempty alphabets, with no incidence condition.
* `W1.quad` gives $2\,\mathrm{Flat.width}\{a,b,c,d\}=d(a,b)+d(b,c)+d(c,d)+d(d,a)$ whenever segments $ac,bd$ meet, including degeneracies. For any direction, one of $b,d$ projects no higher than $\max(a,c)$ in that direction. Thus the two triangle supports sum to the quadrilateral support plus the shared diagonal support. Integrate and cancel.

### Audit and custody · EXACT-COMPUTED [theorem | unchecked | instance] · exec: true

Existing AWS worker only, `local-replay`, Bedrock spend USD 0. Source checkout `external-math` at [openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory), `lean` tree `3c4f656aec8dc5163e2d477d5c5267c50b92ab56`. Source citations use paths below that link, `Price` under `ExtendedRiemannHypothesis`, others under `Transcendence`, suffix `.lean`.
`extract.py` read pinned Git blobs from the sparse checkout, recomputed blob IDs and staged the closure. `build.py` built all 205 OAI modules including Close, plus `Price.Movement` for the probe, using `lean -j1 -DautoImplicit=false -DwarningAsError=true`. No cached OAI proof objects used. `Bridge.lean:21` credits price inequalities adapted from `Price/Height/Obstruction`. Strict scratch builds succeeded in `tries/{5,7,8,9}.log` for Bridge, Transfer, Quad, CoreIff respectively.
Lean 4.34.1 release `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib HEAD and manifest `d13f23b723b8a846827a245b89c10fc7d3f11612`, all eight other package pins matched. Reused dependency objects, hashed each loaded module's object parts. This binds the observed cache bytes. No independent rebuild of Mathlib or toolchain.

`#print axioms` on `exists_price` returned exactly `[propext, Classical.choice, Quot.sound]`. `leanchecker -v` succeeded on `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Close` and separately on Bridge, Transfer, Quad and CoreIff. All checker, type probe and replay exits 0.
`Audit.lean` loads private data, closes every named root under `getUsedConstantsAsSet` including proof values and mutual inductives, and fails on missing names. In each scan only those three axioms occur. Custom axioms, unsafe, partial, `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` and `Lean.trustCompiler` each had zero hits.
Each invocation ran `(← mkEmptyEnvironment).toKernelEnv.replay` on its own closure, recovered every name, checked all types and level parameters, and compared the proof values of the named roots. Counts are overlapping unions. They say nothing about unreachable declarations.

| Directory and roots | Imported modules | Origins used | Replayed declarations |
|---|---:|---:|---:|
| `audit` · `exists_price` alone | 5,705 | 2,748 | 92,002 |
| `probe` · `W1.` F_to_M, pull, allFields, selected, globalPrice, quad, wires, crossingPrice | 5,710 | 2,763 | 92,649 |
| `core` · `W1.` barrier, exactCore, heightIff, mIff | 5,709 | 2,241 | 71,023 |

The target had 92,002 names before mutual expansion too. Of 205 OAI imports, 193 supply 8,767 reachable declarations. `receipts/modules.txt` lists every import, `reachable-modules.txt` every contributing origin, `counts.tsv` includes zeros, `declarations.tsv` pairs origin with name. `imports.json` records the OAI edges. `run.sh` and `probe.sh` record the invocations from the stage root, `core/verify.sh` those from `core/`.

<details>
<summary>Exact target OAI module list, grouped by prefix</summary>

Prepend `OAI.NumberTheory.ExtendedRiemannHypothesis.` to Price rows and `OAI.NumberTheory.Transcendence.` to all others. Append each token after column one to that row's prefix with a dot. A dash means no intermediate prefix. Expansion sorted with LF reproduces `oai.txt`.

```text
Price   Arch Basic Defs HeightProfile ProductFormula Restrict Soft Sum TensorHeight
Price.Height   Amp ArchOnly Arithmetic Close Obstruction Spec
Arith.Adelic   Defs
Arith.Gauge   Basic Defs Det Exact Minkowski NF NFLaws Operations
Arith.Geometry   Count Lattice Mahler Minima MinimaBasic Transfer Transference
Arith.Place   Approx Budget Defs Infinity Padic Product Value
–   Basic
PeriodRelations.Score   Basic Sectors
Schanuel.CAT   Basic
Schanuel.Cube   Amplification Basic Displacement Geodesic Grid Plane Scaffold
Schanuel.TensorHeight   Amplification Boundary Comparison Defect Existence Expansion FiniteGeneration Local Obstruction Plane Powers Signs Span UniformBounds Weights
Schanuel.TensorPrice   Basic Composition Duality Extension Labels Mask Menu Square Tensor
Schanuel.ThermalPrice   Defs Height Move Operator
Shared   Batcher Compound GaussianAbsolute PowerSpan ZariskiCurve
Shared.SpectralBooks   Energy Extraction Fermion Kernel Rigidity Sector Wick
Tensor.Diagonal   Bound BoundCore Clip DSL DSLArithmetic DSLGrid DSLLift DSLLogic DSLRealize Disk DiskBasic DiskCable DiskEuler DiskPanel DiskRouting DiskSpec DiskWindow Final GrammarExpand GrammarKnit GrammarProject GrammarReplace GrammarReset GrammarSocket GrammarSpec GrammarStep GrammarZipper Host HostCargo HostCodec HostNetwork HostPacket HostSimulate HostVerify Jobs Map MesoSpec Near PatchCrossing PatchCut PatchDecoder PatchFinish PatchInitial PatchLocal PatchNetwork PatchPolygon PatchSpec PatchStraighten PatchUncross PhaseA PhaseABus PhaseALoom PhaseALoomHost PhaseASpeed PhaseAWeave PhaseBOutput PhaseBProfile PhaseBRows PhaseBSlabs Scale SeparatorBlock SeparatorConstruction SeparatorDecision SeparatorFast SeparatorGraded SeparatorMeso SeparatorNumeric SeparatorProgress SeparatorRound SeparatorSpec SeparatorTree SocketCharge Soup SoupCalculus SoupFast
Tensor.Dual   Separation Symmetric
Tensor.Flat   Defs Geometry Mask Profile Upgrade
Tensor   Layout Price
Tensor.Layout   Basic Restrictions
Tensor.Price   Basic Power Sums Width
Tensor.Robust   AmplifierSpec AmplifyPrice BlockSpec Final Grid Labels Routes Spec Table TablePush TargetPrice
Tensor.SensorTwo   FlatSpec Spec
Tensor.Tropical   Block Crossing Laws Object Separation Simulation Trajectory
Tensor.WireGeometry   Comparison Crossing Defs Kirsz LogPrice Realize
```
</details>

### SHA-256 receipts

`R` denotes `receipts/` in the AWS stage. `scratch.sha256` binds the other manifests, scratch proof sources and objects, drivers, exits, scans and logs. `audit.sha256` includes the exact verifier and target invocations. `target-imports.sha256` covers 17,115 object parts. The Close rows use the module path under `src` or `lib`.

```text
27e2ae3f08946c331244c33b8075d730e326c32e00b9487cb9aace64fca3f616  R/scratch.sha256
feee9c14b0db6fd7badcd0dda17727013697f900b64e6b73fb94952bbcebb0a9  R/pins
45d270ab46805e90551ff476bfb4626021dbfb805e93f8db918fdfef2778b1c7  R/packages.txt
e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550  bin/lean
ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe  bin/leanchecker
b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168  src/lake-manifest.json
4d7175d23419d2c636983314335aa2097bfc15b50c3c9e235c44387e6f14fe53  Close.lean
55b64d3d72cf34b45ceb7f144c1b65018e9244f310e4560e8d43ad48ab56d4c6  Close.olean
6572758e50b2052061f407fa8d630322ae92ee394ae5002e371cd6e6a595392b  Close.olean.private
6aa292db6e4d7fda0a64bd90cbafdac4e8f6bc58abe6afbb6104983191b26406  Close.olean.server
5ece4977a6bdc13d16d7d45be53cac4c12aa6d0195bb61e0cdb3adeaa7cd3322  R/sources.sha256
11a99db739fc56a9b6670d9475c6aa9cc213a7a02bfc0185c73791148aafda28  R/objects.sha256
19c35341e87a25c105e687a4856d352ea13369a83ce545073f1e9f10076239e4  R/compile.sha256
3794eed7b8c32a4973d07aa9662271a05cd99b5054a2ff8ecc521eb0ab819431  R/target-imports.sha256
92d5219deb7e79032a358d7b3032312de262072386ba071682ffbb1acc3fed4a  R/probe-imports.sha256
32a7f7e6fab58270e62434d8c4e88ef15cae4a6717eae493e44cc817c5b0e457  R/core-imports.sha256
1612fe9d96f93b34c03842750e1d1646ef2e8a65ef524ebf0dc313f039feadf3  R/modules.txt
7db99aec1da65073d8b850a505c5bf0c85a96f5f5f466ff49b169a11237d8179  R/reachable-modules.txt
dcb7b45262aa624ce7806ef5946a0b924582c1020b79fd8905c524f4b4919126  R/oai.txt
94f7c4af68492875ff73a8d09937ff334ff2f1a47a82b0bde794608dc3e42410  R/imports.json
4eb4b5c14dc6e88a8cb9f74baae3b7759a2e00fa31f6c87832c7e5880b7e069e  R/counts.tsv
3969d08d498b5a36b41052030070b99c42c469628b436b356582a3b076a19ea3  R/declarations.tsv
465a749e9065cebfe0d5ef0a4c6483b967f9d10a97caeeea91f69379fb78194b  R/audit.sha256
d8c1ac398ea485c9c7bfea17d6a5f25a9c0ae793eb0912c6f8614604aa70d704  Audit.lean
6d42294d4e6cea37bd619bdcca88e5d068ea45b62d5eadb125e7ea63ad0c1adc  Check.lean
005f342e0f1d228ff54f5478cd8bd626fd293729b2d9329a6754ec02a252a16f  audit/checker.log
e63e59c6574322c1c2a203cde93f00bb42bc27a6beddcb1c1ba05bce4358fbde  audit/types.log
f45ae9bc09a54608e4a2c480fab5fbd3ca617908753b972e7eb630c259a30bb3  audit/replay.log
4d2d3c08610886aeb7634ea0e3b392599276a10efb3657c9ae761349746f0bdd  Bridge.lean
f7d766fe438136c4f374440fa5585c216a4f69be29f014d284b5c2f8478fb08c  Transfer.lean
716bf094a46153aca626d7c916f108cbc5cebf423176ddec3820768b7e77e178  Quad.lean
a0a23c3eb09f3d4fd728c924823a9cf9ee084d5d6d7799cb4bbec35615d80c9c  CoreIff.lean
6621f489931c198955c4c078508a9645dfe702dc64f2deb9b2494024477e0eca  probe/replay.log
d39e6a1043e30462dc6f6986546dc4e2c35c2deebbfa4a7003e2071726fd911e  core/replay.log
```

## 2. CONDITIONAL / PARTIAL / NUMERIC

### Standalone mechanism · [implication | unchecked | class] · exec: false

This is a source-guided mathematical reconstruction. Promotion needs an independent specification check. A zero-external-import proof also needs independent proofs of the indicated results. `Price/TensorHeight:37–52` assembles the argument, `Price/Height/Close:18–21` closes it. `Schanuel` names a namespace. There is no Schanuel conjecture premise.

**Which crossing?** [CP-W1-154:78–97](../persistent/astra63_wall1_common_theory/CP-W1-154.md#L78-L97) orders the sites as packet input, $x$, $y$ with label, packet output. The cuts are $12|34$ and $14|23$. Horizontal coalescence costs at most $2\ell\log r_h$. At the other placement a packet wire and a vertical rank lift cost at most $2\ell n\log b+2t\log r_v$.

The two lifts may differ. One functional must price **both** placements and their products, auxiliary labels and lifts. CP-W1-184:58–79 replaces the second rank by decoding at an auxiliary point. Neither argument assumes simultaneous optimal bases. The crossed identity wires $13,24$ below are a test object used to construct the functional.

**1. A forbidden simulation.** In `Tensor/Diagonal/PatchCrossing:33–81`, `CrossingRule` asks, for every integer $A\ge0,D>0$, for some $C$ and every sufficiently large bit width $w$, to approximate
$1_{x_1=x_3}1_{x_2=x_4}$ pointwise modulo $2^{Aw}\mathbb Z$ within $2^{-Aw}$ by at most $2^{\lfloor w/D\rfloor}$ terms
$2^e\sum_{i,j,a,b}t_1(x_1,i,b)t_2(x_2,i,a)t_3(x_3,j,a)t_4(x_4,j,b)$.
Here $i,j$ have $u$ bits and $a,b$ have $v$ bits with $u+v\le w$ per term. Tables are integral, entries bounded by $2^{Cw}$ in magnitude and $|e|\le Cw$.
* Apply this inside finite patches. Clip powers of two, recover both discarded edge bands exactly with wider disks. The result is an exact expansion with at most $2^{2w}$ pieces, narrow in the interior exponent range (`PatchFinish:25–154`, `PatchSpec:51–81`).
* Rooted names and local Euler checks certify disks. Routing boundary flows controls sparse minors. Graded separator trees and intermediate-scale separators permit repeated replacement and gluing with a common cost gate (`DiskPanel`, `DiskRouting`, `SeparatorConstruction`, `SeparatorNumeric`, `SeparatorMeso`, `GrammarStep`).
* For total terminal count $\le M=NB_z$, the compressed expansion uses $\le MB_1$ records per accepted term and error $\le2^{-MB_1}$ modulo 2, uniformly in inputs (`GrammarSpec:78–122`). Compress a fast host to a sum over charge-balanced rows, then recut to a smaller locally describable sum $B$. Each stage loses at most $1/4$ modulo 2.
* The universal host can encode this very $B$ at an input $x$ with $F(x)=1+B(x)$. The two approximations give distance $\le1/2$ modulo 2, impossible for 1 (`Host:65–68`, `HostSimulate`, `Near:19,109`, `Final:22–52`, `SoupFast:111–114`, `PhaseBOutput:534–543`). This proves `NoCrossing`.

**2. How the prohibition supplies geometry.** If every modular price gave a tree metric, $d_{13}+d_{24}\le\max(d_{12}+d_{34},d_{14}+d_{23})$. Stable asymptotic comparison would simulate the diagonal pair by products of the two side pairs with $u+v\le w$. Round the complex tables to dyadics and expand real parts into eight paths, starting at precision $A+1$ and term exponent $1/(2D)$. This gives the forbidden rule. Thus some modular wire metric is non-tree (`Tensor/Tropical/Crossing:31–87,214–269`).

A separate **positive** identity uses fermionic Laurent coefficients and integer factors. At limiting input bit rates $t,u>0$, a product of two wires is a sum of two cut factorizations of intermediate rates $r_\pm=\sqrt{t^2+u^2\pm\delta}$ for $|\delta|<t^2+u^2$ (`Tensor/WireGeometry/Crossing:28–66,310–345`).
Define $C(x,y,z,w,p,q,r)=t(d_{xp}+d_{yq})+u(d_{zp}+d_{wq})+r d_{pq}$. Restrict along the routes, divide by power and let the bounded two-term penalty vanish. For arbitrary junctions,
$t d_{xy}+u d_{zw}\le\max\{C(x,y,z,w,p,q,r_+), C(x,y,w,z,p',q',r_-)\}$.
This has a different budget from `CrossingRule`. The unbalanced identity gives joint convexity. Tighten distances, use rigidity to identify Euclidean sectors and glue them. CAT(0) comparison gives constrained extension, and one non-tree member yields all finite planar distances (`WireGeometry/Defs:46–82,99–115`, `Comparison:179–335`, `Kirsz:122–209`).
A fixed positive block discount for wires from a fixed alphabet at every precision and arbitrarily low term entropy would then give $W.cost\le W.cost-\delta/2$ in the matching planar price (`Tropical/Block:290–319`).

**3. From modular geometry to arithmetic prices.** `TP(T,p)` means that for every $\epsilon>0$, all large powers $n$ are sums of $\le2^{\epsilon n}$ wire restrictions costing $\le(p+\epsilon)n$ each (`Tensor/Price:68–80`). Grid routing turns many shrunk triangle labels into long wires. Scaling suppresses the two error costs, while the starting power suppresses term entropy (`Tensor/Robust/AmplifyPrice`, `Tensor/Robust/Final:387–424`).
For a product $Y$ of wires and triple labels of nominal cost $w$, eventually no $Y^n=Z+D+E$ exists with
$\mathrm{TP}(Z,(w-g)n)$, $\mathrm{TP}(D,(w+h)n)$, $2^{un}Z$ integral, $D\in2^{vn}\mathbb Z^{X^n}$ and $\|E\|_1\le2^{-n}$ when $u,v\in\mathbb N$, $g>0$, $h\ge0$, $uh<vg$ (`Robust/Spec:23–66`).

A **second** non-tree argument concerns prices over ℚ with comparison by short integral dual tests (`Schanuel/TensorPrice/Square:36–76,245–364`). On the $3\times4$ rectangle the binary diagonals cost 10, side pairs 6 and 8. All tree metrics would force asymptotic spanning by sides.
Masking yields $\le2^{n/8}$ words with $4n$-bit entries and TP at most $8n$, whose complex span costs $\le9n$. Robustness with $(u,v,g,h)=(22,400,1,18)$ gives a mesh gap since $396<400$. Arithmetic transference gives an integral test of size $\le 2^{413n}$ killing those words but detecting the diagonal. Contradiction. Obtain a planar price over ℚ and extend the field.

**4. Why a single price has height.** Compactness gives a minimal planar price $P$. Zooming forces homogeneity and yields a matching tight conic complex profile (`Schanuel/Cube/Plane:17–49,99–145,178–230`). Repeated shared labels pin hidden sites near boundary points. Midpoint smoothing controls the prices of finite tests.

For any placed target $T$ and finite test menu, use $NJ$ tiles with $N$ arbitrarily large and a 0/1 scaffold supported on $\le2^{CJ}$ entries. Near a fixed boundary price, every extension pays at least $J(\beta+P(T)-1)$ for scaffold plus tiles. Some extension pays scaffold $\le J(\beta+1)$ with $Nq_i(W)\le P(W)+e_i$ on the tests, $\sum e_i\le NJ$. Away from that neighborhood a rough extension collapses tiles (`Cube/Basic:62–104`, `Amplification:168–228`).

Suppose an integral nonzero tensor admitted a positive price saving at **all sufficiently large** powers for each embedding and one dyadic error column. Assume the mean in bits $\sum_\sigma(a_\sigma+b)/(2[K:\mathbb Q])$ is negative. For the dyadic bound one may clear an odd denominator after extracting the specified power of two (`Schanuel/TensorHeight/Local:107–131`, `Plane:46–89`).
Choose a long block. Split each column into small error and cheaper complement with signed integer weights. Group products by histograms. The resulting `PriceDefect` bounds powers with mass $-1$ and per-copy cost $B_i=s_i(P(T)-20)+2e_i$ under finite-test control at scale $s_i$ with error $e_i$ (`Defect:20–33,87–161`, `Expansion:139–168`).
Precisely, a tensor restricting to the tile has power-$k$ expansions with polynomially many terms. Column base rates have mean $\le-k$. A term of integer weight $j$ adds $j$ to its local rate but satisfies $q_i(\mathrm{term})+s_i\lambda j\le kB_i$ when nonzero, with $\lambda\ge0$ (`Powers:176–195`, `Span:24–32`).

The grid makes mass $\le J(C-N)$, arbitrarily negative per $J$, retaining a saving of 18 after tile errors. Choose finite boundary menus $D,C',Y$ with $\mathrm{pay}(Y)<\mathrm{pay}(D)$ at the reference price and penalties controlling prices outside the neighborhood (`Amplification:99–116,173–236`, `Boundary:164–203`).
For mass bound $a$, at most $2^b$ terms and a $c$-bit integral test, $a+b+c+\log_2 |X|<0$ ensures a test killing nonnegative-weight terms kills the target. Remaining terms force its integral pairing to be too small by the product formula. The uniform comparison with auxiliary factors under every relabeling now implies asymptotic order, hence $\mathrm{pay}(D)\le\mathrm{pay}(Y)$, a contradiction (`Span:220–292`, `Comparison:102–115`). This passes from finite placements to the whole plane (`Existence:19–23`).

**5. Return to the CP normalization.** Grouping words gives the sharp block law. Tightness identifies overhead with Gaussian width (`Tensor/Flat/Profile`, `Upgrade:479–497`). Take log of the profile, use trivial scalar valuation and restrict to $K$. Choose all archimedean rates $-1$ in natural logs, dyadic rate 0 with error $T^n$, gap 1. Integrality gives the dyadic condition. This yields ArchOnly (`Price/HeightProfile:95–186`, `Schanuel/ThermalPrice/Height:21–38`).

To get F, patch finite-place perturbations, amplify first at finite places to control the price gap despite uncontrolled infinite sizes, rescale by the number-field lattice bound for integrality, then amplify at infinity to contradict ArchOnly (`Price/Height/Obstruction:18–35,105–279`).

**6. F ⇒ M in the scratch proof.** Suppose $\langle r\rangle<0$ with brackets denoting weighted mean. On one fixed nonempty site superset of width $w$ put $b=w\ln2$, $D_v=|\log F_v(T)|+|r_v|$. Choose $0<\theta<1$ keeping $\langle r+\theta D\rangle<0$. Take a successful $m$ large enough that $g=m\delta-w\log\#\infty$ satisfies $\theta g\ge2b+1$ and $s=m(r+\theta D)+(2+\theta)\ln2\,1_\infty$ has negative mean.

Weak approximation makes one $Z$ by a linear combination of the $Z_\infty$ approximating Kronecker coefficients at infinity. This at most doubles each error. Folding costs $w\log\#\infty$ (`Bridge:109–143,298–364`). Put $P=T^m,h=mH(T)$.
In $(P-Z+Z)^n$ retain words with fewer than $\theta n$ factors of $Z$ (`Price/Height/Amp:46–59`), giving $V$. Do this with $Z_v$ at finite $v$ to get $U_v$. For $n>b$, $H(V)\in[nh-b,nh+b]$, $H(U_v)\le nh+b$, and the two tails cost $\le nh-n$ each, so $H(V-U_v)\le nh+b-n$. The low parts obey the corresponding infinite or finite bounds $e^{ns_v}$ (`Bridge:205–225,247–286`).

Only now charge $D'_v=|\log\|P-Z\|_{\max,v}|+|\log\|Z\|_{\max,v}|+|s_v|$ with zero log convention for a zero array in this auxiliary bound. It has finite support. Pick $\eta\in(0,1)$ with $\langle s+\eta D'\rangle<0$, then $n>b$ with $\eta n>3b$.
Clear denominators of $V$ by one scalar, whose log has mean zero. Split $V=U_v+(V-U_v)$ at threshold $\eta$ in every further power. The high part saves at least $\eta n-3b>0$ per copy. Before the scalar shift the low part meets finite rates $n(s_v+\eta D'_v)$. Infinity already bounds $V$. F contradicts the negative mean (`Bridge:145–202,227–245`). No uniform bound on approximation denominators was assumed.

### Exact remaining gap · [equivalence | unchecked | class] · exec: false

[CP-W1-155:10–17](../persistent/astra63_wall1_common_theory/CP-W1-155.md#L10-L17) and 187, 193, 198 have identical hypothesis bytes (SHA-256 `3a5e2f5b12eee166af9a32e752c0d6d8064ffb8fc2f5deaa53eb91e033f15f15`). They use $F(i)$. The theorem covers even fields missing $i$. `Layout.Res` is a product of site-local kernels (`Tensor/Layout:167–181`). Their entries have trivial absolute value $\le1$. `IsBlock` requires disjoint supports at **each** named site. `ColdPrice` gives bottom exactly at zero, scalar invariance, product addition, and block price $w\log\sum_j e^{H_j/w}$ or maximum at width zero (`Price/Defs:22–76`). A singleton covers empty support. Separate block formats embed by zero padding and recover by sitewise projections.

For any nonempty finite $S$, write $h_S$ for its support function. Polar integration gives $\sqrt{2\pi}\,\mathbb E h_S(G)=\frac12\int_0^{2\pi} h_S(u_\phi)\,d\phi$ since $\mathbb E|G|=\sqrt{\pi/2}$. Cauchy's perimeter formula gives half the hull perimeter, counting a segment twice. This general identification and the CP prose translation remain paper steps. The intersecting-diagonals formula is separately replayed. No field, place, width or restriction mismatch found.

[CP-W1-199:8–85,102](../persistent/astra63_wall1_common_theory/CP-W1-199.md#L8) uses $\rho_Y(t)=\min_U(r-\dim U+t\dim YU)$ and $\Phi_\theta=\theta(1-\theta)\int_0^\infty \rho_Y(t)t^{\theta-2}dt$. For each $t$ a single lex-leading coefficient of a rank-$b$ minor works at all places. The rectangular test has $b\ge ef$, killing the dimension term. Averaged rank loss $\le4\Phi_\theta(B_v)/\Phi_\theta(Y)$ vanishes exponentially on powers, as does the entropy contribution after division. Its two nested cuts cannot give both four-way splits by grouping.

For a fixed `ColdPrice`, **it is necessary and sufficient** to rule out the common integral ArchOnly decomposition above for that price. The replayed equivalence quantifies over all layouts. For a fixed nonempty four-site support bound the reductions stay on it, since only powers, linear combinations and scalings occur, so the same reduction localizes on paper. This identifies the residual assertion, without asserting uniqueness or a required extension of the specific $\Phi_\theta$.

The construction needs a single spectral price with the exact soft block law across the two crossing placements, with that obstruction. A lone quadrilateral inequality cannot supply the entire CP hypothesis with auxiliary sites. A standalone route must reprove these facts without external imports. The long diagonal and amplification construction is one sufficient route. The equivalence does not imply that every intermediate lemma is necessary.

### Guardrail #2 · [theorem | unchecked | finite_test] · exec: false

* **Nontrivial satisfier.** Over $\mathbb Q(i)$ take two crossed binary identity wires on the $3\times4$ rectangle. $H(T)=10\ln2$, $w=7$. At every $m\ge1$ use a single supported unit entry as $Z_v$ at each place (a pure tensor, equivalent by restriction to a size-one wire of price 0). The remainder has finite norms $\le1$ and Euclidean norm $\sqrt{4^m-1}\le2^m$. Rates $0$ above 2 and $\ln2$ at infinity work with gap $10\ln2$.
* **Excluded instance.** Keeping that tensor and gap, rates 0 above 2 and $-\ln2$ at infinity have negative mean, so unbounded success is excluded. Dropping strict positivity of the gap would let $Z_v=T^m$ pass at arbitrary negative rates with zero error.
* **Small power.** For $T=\operatorname{diag}(2,3)$ take residuals $\operatorname{diag}(2,0)$ at 2, $\operatorname{diag}(0,3)$ at 3 and $T$ at infinity. A unit-length wire gives gap $\ln2$ at $m=1$ with mean $\ln(\sqrt{13}/6)<0$ (CP-W1-199:88). This works also after extension to $\mathbb Q(i)$ by normalized weights. A single power cannot witness failure of Selected.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

[counterexample | refuted | class] The rival in `tools/OBSTRUCTIONS.json:4–13`, read as **nonexistence** of a common height estimate over actual number fields with these rules, is excluded by `W1.crossingPrice` plus the CP identification above [unchecked]. This leaves open whether arbitrary prescribed local norms extend, whether every candidate spectral price works, and what follows from a weaker axiomatic model. The frozen Tier-1 derivation remains open. Registry and errata left read-only.

[counterexample | unchecked | instance] The same rectangle excludes any fixed weighted sum of log ranks of nontrivial flattenings, even with weights depending on the sites. A binary shared label is the block sum of two pure tensors and forces total cut weight 7. A binary diagonal wire forces separating weight 5. Block-sum that wire with a nonzero pure tensor at all four sites. Each separating rank becomes 3, every other nontrivial rank 2. The proposed value $5\ln3+2\ln2$ strictly exceeds $7\ln(1+2^{5/7})$ by strict convexity of $x\mapsto\ln(1+e^x)$. This excludes that formula only.

## 5. DO-NOT-REDO & KILL CRITERIA

* If a Breaker targets literal nonexistence in the CP class, stop. If it fixes an extra normalization or a different class, state that added condition first.
* If a proposed port prices cuts separately or only handles one power, reject it as a proof of the mixed estimate. Test the block sum above before investing in a rank formula.
* Prioritize a standalone construction with ArchOnly for the same price. Redirect independent falsification work to `OBS-W1-PRICE`, `OBS-W3-MODEL` and `OBS-W2-SIGN`. No manifest action inferred.

### Completion record v2

For the self-digest, replace only the report's 64 digest digits below with ASCII zeros and hash the full UTF-8 file including final LF. The handback supplies the literal SHA-256.

```yaml
completion_record:
  proved: "[theorem | kernel_verified | universal] exists_price has type Price.HeightInput. Every number field has one ColdPrice with Selected across all finite planar layouts. [equivalence | kernel_verified | universal] For each ColdPrice, M iff F iff Selected iff ArchOnly."
  open_assumptions: "Paper identification of the CP interface, mechanism and fixed-support reduction await independent review. Standalone existence with ArchOnly and the frozen Tier-1 derivation remain open."
  hunches: "none"
  refuted: "Literal nonexistence of any common CP price over number fields. Fixed sums of log cut ranks also fail the four-site block law. Paper interpretations are one lineage."
  do_not_redo: "If the target is literal nonexistence, stop. If a price fails the rectangle block law, discard that formula."
  gate_c_delta: "0/6 anchors and 0/41 files. Gate D also 0/6 and 0/41."
  research_leverage: "HIGH — A common witness and an equivalent integral obstruction isolate the standalone height problem."
  audit_needed: "Distinct-lineage specification check of Selected, layout and width translation, fixed-support argument and paper extraction."
  next_attack: "Reprove the common planar spectral construction with ArchOnly without external imports."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_w1_exists_price_axiom_and_mechanism.md 4d3d71a38d4b31e28e549b9bdab818b8835c28aaba368c932011396fc8ff5bb5"
```
