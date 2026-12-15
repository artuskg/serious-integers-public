# Wall 1 · Three interfaces for one crossing price · 14 December 2026

**Decision.** All three pins pass on the CP domain with a nonempty block site set. The general perimeter step is proved for every finite planar set. At coincident sites an arbitrary joint map cannot increase the price. Regrouping preserves it exactly.
**Scope.** Carbon §2 findings 1–4 and §4 test 2 at `eabd646d`, prior replay at `b0ebb4cb`, CP-W1-152, 154, 155 and 187 under `attacks/persistent/astra63_wall1_common_theory/`. Local reference `8ee8802abd52bc93c27dbadc8413ab72d7640cbe`.
**Limit.** Option 2 authorizes the import for Gate C. Staged only. **Gate C +0/6, +0/41. Gate D +0/6, +0/41.** Gate D permits zero external imports. This report closes no archive theorem or CP derivation.

## 1. LOAD-BEARING PROVED

### LEAN-CERTIFIED · exec: true

`[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_price]`
[theorem | kernel_verified | universal] `Price/Height/Close.lean:18–21` has type definitionally equal to `Price.HeightInput` in `Price/Height/Spec.lean:42–44`. For each number subfield of ℂ containing $i$ it gives a cold price satisfying `height` and `tpUpper`.
`Pins.unified` (`AllPins.lean:69–75`) takes **the same witness** from `W1.crossingPrice` (`Quad.lean:59–75`). For every `K : Type` with `Field K` and `NumberField K` it gives one `H : ColdPrice K` with `W1.Selected`, `W1.WirePair`, `Laws`, `CPDirect`, `CPJoint` and the leg movement bound. `Selected` retains common unbounded powers with place-specific approximants (`Transfer.lean:49–58`). The earlier bridge transfers this to general number fields. No general-field `tpUpper` is asserted.
Below, `Price/` abbreviates `OAI/NumberTheory/ExtendedRiemannHypothesis/Price/` and `Tensor/` abbreviates `OAI/NumberTheory/Transcendence/Tensor/`. New Lean declarations are in namespace `Pins`.

### Pin 1 · Finite convex hulls

[theorem | kernel_verified | universal] For `s t : Finset Plane` and `x : Plane` with `Plane = EuclideanSpace ℝ (Fin 2)`, the following use the literal Gaussian definition in `Tensor/Flat/Defs.lean:29–33`.

```lean
mono       : s ⊆ t → Flat.width s ≤ Flat.width t
hullInsert : x ∈ convexHull ℝ (↑s : Set Plane) → Flat.width (insert x s) = Flat.width s
cauchy     : 2 * Flat.width s = perimeter (convexHull ℝ (↑s : Set Plane))
```

* `Hull.lean:12–42` bounds every projection on the hull by its finite support maximum. Inserting a hull point preserves that maximum. For the empty subset use zero width and a singleton comparison, since a nonempty support maximum can be negative.
* `Edges.lean:10–22,47–99` defines perimeter independently of width. Sum $d(a,b)$ over ordered distinct endpoints in the hull with the hull on the left of the oriented line and every collinear hull point in $[a,b]$. This selects maximal supporting segments. Both endpoints belong to the generating set. The sum is finite, ignores subdivisions, gives zero for empty and singleton sets, and counts a segment twice (`Witness.lean:64–67`).
* `Lines.lean:12–122` and `Cross.lean:12–102`. In coordinates $X(z)=\langle z,g\rangle$, $Y(z)=\langle z,g^\perp\rangle$, split at $X<t$ versus $X\ge t$. Maximize over left points the minimum slope to a right point. This gives a common lower supporting line. Its extreme contacts give the unique directed edge with $X(a)<t\le X(b)$. Hence these half-open intervals partition the projected range, including ties.
* `Cauchy.lean:10–60` integrates that partition in $t$, then adds the result for $-g$. Total absolute projected edge length is $2(h_s(g)+h_s(-g))$. Gaussian symmetry and `Tensor/Flat/Geometry.lean:41–51,63–72,85–93` give $\sqrt{2\pi}\,\mathbb E|\langle b-a,g\rangle|=2d(a,b)$ and $\sqrt{2\pi}\,\mathbb E h_s(g)=\mathrm{width}(s)$. This proves `cauchy` and equality for equal hulls without any cardinality or general-position hypothesis.

[theorem | kernel_verified | class] For **all** $\ell,G,t>0$, put $a=(-1,0), b=(2\ell,2t), c=(2\ell+G,0), d=(2\ell,t)$ and $N=2(1+2\ell+G)$. Carbon's wrapper correction (line 7) is exact. The weights of $d$ in $(a,b,c)$ are $(G/N,1/2,(1+2\ell)/N)$. `Hull.lean:46–99` proves actual topological interior by exhibiting an open set of positive barycentric coordinates, and
$$2\,\mathrm{width}\{a,b,c,d\}=d(a,b)+d(b,c)+d(c,a).$$
`Witness.lean:10–62` proves the weights, failure of `W1.Meet` for all three pairings, and strict excess of the walk $a,b,c,d,a$. This includes CP-W1-154:17–19 and the specific $\ell=1/100,G=2,t=1$.

### Pin 2 · Exact direct sums

[theorem | kernel_verified | universal] For **every** field `K : Type` and `H : ColdPrice K`, use finite formats in `Type`. For `T : I → X → K` with `[Fintype I]`, `L : Layout Plane X`, nonempty `s : Finset Plane` containing `L.supp` and `IsBlock s L T`, set $w=\operatorname{perimeter}(\operatorname{conv}s)/2$. Then
$$H.\mathrm{val}\ L\Big(\sum_i T_i\Big)=\mathrm{soft}\ w\ (i\mapsto H.\mathrm{val}\ L\ T_i).$$
`Price/Defs.lean:23–31,53–60,70–76` requires disjoint nonzero supports at **each** site in the common format. `Laws.lean:12–48` proves both inequalities, exact `tmul` additivity even with zero factors, and invariance under every nonzero scalar. `AllPins.lean:25–57` also proves folding for arbitrary sums and the positive-width real formula $w\log\sum_i\exp(h_i/w)$ for nonempty real-valued families. At width zero `soft` is the finite supremum. Bottom entries contribute zero exponential mass and an all-bottom or empty family gives bottom (`Price/Soft.lean:154–171`).
[implication | kernel_verified | universal] `Pins.tagged` proves the exact $p+w\log |I|$ for a nonempty equal-price family when a site-local reader recovers the summand tag on its nonzero entries at every site. In CP-W1-152:62–66 the intended application is **after** copying to $L$, with $p=(m-1)H_0+H(C_{\rm id})$. A tag at just three of four sites does not justify the lower bound.
`H.val L 0 = ⊥`. Off zero `H.val L T ≠ ⊥` and `H.val L T = ↑(H.real L T)` with `H.val L T < ↑(H.real L T + 1)`. The native codomain `WithBot ℝ` has no top. `finiteOffZero` proves the requested top exclusion after embedding into `WithTop (WithBot ℝ)`. `H.real` defaults to zero on the zero tensor.

### Pin 3 · Site maps

[theorem | kernel_verified | universal] `Tensor/Layout.lean:159–182` puts only a pure-kernel and contraction condition on `Res`. The valuation enters `FlexPrice.mono_kernel`. `ColdPrice` fixes `trivAV K`, zero at zero and one elsewhere (`Price/Defs.lean:37–51,70–76`, `Price/Basic.lean:23–28,100–107`). `Price/Restrict.lean:45–53` preserves this under field restriction. `Maps.lean:12–20` proves `Res` and monotonicity for every finite product of arbitrary site-local coefficient functions.
[theorem | kernel_verified | universal] `Maps.lean:22–62` proves `(Layout.atom p A).prod (Layout.atom p B) = Layout.atom p (A × B)`. For any auxiliary layout on $X$ and **any** $K$-linear $F:K^{A\times B}\to K^Y$, it realizes $U(x,y)=F(T(x,\cdot))(y)$ by the kernel $\mathbf{1}_{x=x'}F(e_{ab})(y)$. The equality test is pure and the whole matrix factor lives at $p$ (`Tensor/Layout/Restrictions.lean:33–40,136–155`). Regrouping is equality and applying $F$ gives $\le$. This covers both $(2\ell,2t)$ in CP-W1-154:92 and $J_0$ in CP-W1-187:129–132. Motion from distinct sites still needs its own bound.
[theorem | kernel_verified | instance] `Maps.lean:64–97` and `AllPins.lean:14–23` give a selected price over $\mathbb Q(i)$ and actual `Res` witnesses scaling any one-site scalar tensor by $2^{100}$ and $1/3$. Lean proves complex norm greater than one for the former, nonintegrality over ℤ for the latter, and trivial absolute value one for both.

### Verification and custody · EXACT-COMPUTED · exec: true

Existing AWS worker only, Bedrock USD 0. `local-replay` contains the proof sources, logs and receipts. `env.sh` reuses `local-replay`. `integrity.sh` checked the prior source, object and scratch receipts, toolchain pins and all 17,124 prior probe object parts. Prior `receipts/scratch.sha256` has SHA-256 `27e2ae3f08946c331244c33b8075d730e326c32e00b9487cb9aace64fca3f616`, matching the earlier report. Lean 4.34.1 release `5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Reused dependencies, no independent toolchain rebuild.

* `builds.tsv` records the successful attempt for each module in order. After sourcing `env.sh` the compile command was `lean -j1 -DautoImplicit=false -DwarningAsError=true -o M.olean M.lean` with `M` successively Laws, Maps, Hull, Edges, Lines, Cross, Cauchy, Witness, AllPins. All nine compiles and nine separate `leanchecker -v M` checks exited 0. `tries/` retains exploratory failures. `verify.py` matched final source bytes to successful attempts.
* `roots.txt` and `axioms.tsv` cover every new theorem (50), `W1.crossingPrice` and `exists_price`. Each `#print axioms` gave exactly `[propext, Classical.choice, Quot.sound]`. `replay.sh` used the previous `Audit.lean:10–84`, taking the union of reachable constants from types, proofs and mutual inductives. 5,719 imports, 2,773 contributing modules, 92,771 declarations. The scan found zero custom axioms, unsafe or partial declarations, and zero occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` or `Lean.trustCompiler`.
* `(← mkEmptyEnvironment).toKernelEnv.replay` exited 0. All 92,771 names, types and universe parameters matched and all 52 root proof values matched. This certifies the reachable union only. `evidence.py` verified the imported module set equals the earlier probe plus precisely the nine modules above.

SHA-256 under the new scratch directory. The archive contains the evidence list and all 86 listed files.
```text
0a4cd8ee2e5fbc4ebf1539e88b0a7f11398ebe48183586266d5d3cff7a222adb  proofs.sha256
dfa7d68299317dbf2aa921380a3d2d04675bdf09d16afe25ed6c1a5cc82d4ae4  evidence.sha256
f9cbae3ea24504efd544874350f7eba9e2b0d71c23ac8f2b86982c7ff532cd52  replay/replay.log
168133704fe5f34dd37ee14debf792385a6c8a12a431a0576f0c9e4caef16222  Pins-evidence.tar.gz
```

### Verbatim import stage · EXACT-COMPUTED · exec: true

`git -C external-math rev-parse HEAD` returned `0a7d702ba75db81ba09de7600adeefcd637588c1`. Its `lean` tree is `3c4f656aec8dc5163e2d477d5c5267c50b92ab56`.
`Interface.lean` traced 93 OAI declarations from `exists_price` through types, definition bodies and inductive constructors, stopping at theorem proofs and outside OAI. These eight files are minimal by defining module for that interface. `ProductFormula` defines `arch` and `archEu`, `Tensor/Price` defines `Plane` and `TP`. `soft` lives in `Price/Defs`. `Soft`, `Basic`, `Movement` and `Restrict` supply additional API outside this closure.

Local `trusted_imports_exists_price_stage/` contains exactly eight regular files, 37,178 bytes. Each matched its pinned `lean/` Git blob ID, prior source bytes and local SHA-256 after transfer. Paths below are relative to the staging root and prospective `openai_math_0a7d702b/`. Columns give path, bytes and SHA-256.

```text
OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean 3394 c819e004d688de160f6afb5bd4e467566ee081adfcdf8bf09f7974544b30fbbf
OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Close.lean 778 4d7175d23419d2c636983314335aa2097bfc15b50c3c9e235c44387e6f14fe53
OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Spec.lean 1874 f848f778b7d73caa22e180222309423d53c75ca2e12ac1c2b2a0ddcdc274bca5
OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean 3254 ab5de6764bc5213b6a0f495219deba67cee823e216fa2a4ac0fa68cbbb5d3bb1
OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean 13586 b65ad7b0d0d2e70a3ca3b509b42be906c24a6bdd585edf8fa6ae6543a3d88466
OAI/NumberTheory/Transcendence/Tensor/Flat/Defs.lean 3067 5918e122121269be3ad83a75bda3e2c1acb7798f4c218aee3e49bdf410d16d0b
OAI/NumberTheory/Transcendence/Tensor/Layout.lean 8254 8499f180811603441190678bd2cb3c2ae12504a08bc096df07ed4b53f96e088c
OAI/NumberTheory/Transcendence/Tensor/Price.lean 2971 633dfe06fc9207a9b1aae00351a818086b5747fe445a4d70e99c6c9af4602e3f
```

Sorted `sha256sum` lines (digest, two spaces, relative path, LF) have SHA-256 `7a74c0a51faa3c806525b0787459d0825ee7d79c636355bc9073a15c0fc1bf42` both locally and in `interface.sha256`. None of these paths was in the 106-file manifest inspected (SHA-256 `723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92`).

## 2. CONDITIONAL / PARTIAL / NUMERIC

The eight files freeze the statement interface. Compiling `Close` still uses the full pinned import graph. Scope admission to the named theorem. The earlier field transfer and this verification use additional OAI lemmas. Their dependencies remain visible in `replay/reachable.tsv`. Manifest sealing and any downstream dependency decision remain with the coordinator.
CP-W1-155:10–17 should explicitly require a nonempty site set for block equality. CP-W1-152:62–66 uses four sites after tag copying. This audit supplies the interface there. The copying argument, joint convexity and residue lifts (CP-W1-147–150), and the subsequent CP constructions require their own proofs. No standalone construction was attempted.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

[counterexample | kernel_verified | class] `Laws.lean:50–62` refutes dropping `s.Nonempty` even with `L.supp ⊆ s`. On the unit format with the trivial layout, take `s = ∅` and two scalar blocks $1,-1$. `IsBlock` is vacuous. Their sum has bottom price while the width-zero maximum is strictly greater. This does not affect the nonempty-site rule.

## 5. DO-NOT-REDO & KILL CRITERIA

If a width proof requires intersecting diagonals, use `Pins.cauchy` for general hulls. If any required site lacks disjoint blocks, use only folding until disjointness is proved. If sites differ, account for motion before invoking `Pins.joint`.

### Completion record v2

For the report self-hash, replace just the 64 digits in the report field with zeros and hash the complete UTF-8 file including final LF.

```yaml
completion_record:
  proved: "[theorem | kernel_verified | universal] All finite planar hulls satisfy 2 width = perimeter. Every ColdPrice has exact nonempty-site block and product laws and permits arbitrary joint maps at coincident sites. Every number field in Type has one such price with Selected."
  open_assumptions: "[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_price] Coordinator sealing pending. Additional bridge dependencies and CP proofs remain separate. Gate D uses zero external imports."
  hunches: "none"
  refuted: "An empty site set cannot support the unrestricted IsBlock lower bound, by cancellation of opposite unit-format scalars."
  do_not_redo: "Do not use quad outside its intersection hypothesis or infer a lower bound from folding."
  gate_c_delta: "Gate C +0/6, +0/41. Gate D +0/6, +0/41."
  research_leverage: "HIGH — The general polygon identity and exact block law remove the three interface uncertainties for the nonempty-site applications."
  audit_needed: "Check the nonempty-site wording and distinguish the named import from the other dependencies of the field transfer."
  next_attack: "Bind the downstream CP-W1-155 application to the selected witness and verify the remaining CP proof obligations."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_w1_crossingprice_3pins_lean4341.md f7978119453615764021dca459e9c92113f126a90ab874f5f7691e8be913e7ab"
    verifier: "Pins-evidence.tar.gz 168133704fe5f34dd37ee14debf792385a6c8a12a431a0576f0c9e4caef16222"
    inbox: "interface.sha256 7a74c0a51faa3c806525b0787459d0825ee7d79c636355bc9073a15c0fc1bf42"
```
