# Wave 23 · Finite-place rigidity and the Row 19 cell decoder · 14 December 2026

**Result.** Lean 4.34.1 certifies R1 for every selected price and the exact decoder for every nonempty finite pair set. The decoder also reaches the strict product alternative from explicit supply hypotheses.
**Scope.** At `f6b038dc`, see `fable52_w23_track2_dreaming_e5r3.md:53–75`, `private-archive:15–24` and `private-archive:128–143`. The W1 inputs are the proofs recorded at `3fb7819e` and Option 2 at `8033e6cd`.
**Limit.** Gate C +0/6, +0/41. Gate D +0/6, +0/41. Only the Row 19 module is standalone. Neither module closes an archive file.

## 1. LOAD-BEARING PROVED

### Finite places · LEAN-CERTIFIED · exec: true

`[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_price]`

[implication | kernel_verified | class] In [ModulusRigid_W1_Filter.lean](../lean_direct/ModulusRigid_W1_Filter.lean#L68), fix a number field $K$, a cold price $H$ with `H.height`, a layout $L$ of finite format $X$, a nonzero integral tensor $T:X\to K$, a rational prime $p$ and $r\in\mathbb R$ with $\operatorname{arch}(T)<r\log p$. Here `arch` is the weighted sum of log Euclidean norms at infinity. Assume for every $m$ that $T^{\otimes m}-Z_m$ is entrywise $p^{\lceil rm\rceil}$ times a quotient integral at **all** places above $p$ (natural ceiling). For every $\delta>0$, eventually
$$H.\mathrm{val}(L^{\otimes m},Z_m)>m\big(H.\mathrm{real}(L,T)-\delta\big).$$
`lemmaR_val` and `lemmaR` (68–90) give the native `WithBot ℝ` and real versions. The first excludes zero approximants on that tail. `weight_above` and `CloseAt.bound` (21–64) prove total weight one and the error bound $\exp(-mr\log p)$ using $|p|_v=p^{-1}$. Infinitely many violations would witness `Price/Height/Spec.lean:25–33` with the same $Z_m$ at every selected place, forcing $0\le\operatorname{arch}(T)-r\log p$.

[theorem | kernel_verified | class] `CloseAt.prod` and `lowerSemicontinuity` (93–138) lift entrywise congruences to tensor powers and use `FlexPrice.val_tpow`, the iterated product law. `neighbourhood` (142–156) removes the rate from the conclusion. For every such $H,L,T,p$ and every $\delta>0$ there exists **one** $d\in\mathbb N$ such that every $S$ congruent to $T$ modulo $p^d$ locally above $p$ satisfies $H.\mathrm{real}(L,S)>H.\mathrm{real}(L,T)-\delta$. Otherwise choose a bad $S$ at each depth and take $r=(\operatorname{arch}(T)+1)/\log p$.

[theorem | kernel_verified | class] Lines 160–243 use $(a,b,c,d)=((0,0),(4,0),(4,3),(0,3))$ in that order and $T_s(i,j,k,l)=[i=k][j=l]s^{[i\ne j]}$ on four binary legs. `crossed` permutes them to $((i,k),(j,l))$. Both diagonals have length five. `price_one` uses `W1.wires` to get $10\log 2$ for **every** cold price. The four unit entries give `archEu_one` $=2$ at each infinite place. Thus $\operatorname{arch}(T_1)=\log 2<\log 3$. `rigid_sequence` works whenever $s_m\equiv1\bmod 3^m$ locally above 3. For $s_m=1+3^m$ the quotient of $1-s_m$ is $-1$.

[theorem | kernel_verified | instance] `Modulus.price` (248) chooses the `Pins.unified` witness on $\mathbb Q(i)$. `Modulus.wires` and `Modulus.rigid` (254–258) give the exact value at one and
$$\forall\delta>0,\quad\forall^{\rm eventually}m\in\mathbb N,\qquad H.\mathrm{real}(L,T_{1+3^m})>10\log 2-\delta.$$
`W1.crossingPrice` is existential. `price/Compatibility.lean` also compiled both conclusions for `(W1.crossingPrice Pins.Qi).choose` via `rigid_of_selected` and `W1.heightIff`. This requires no equality between choices. The replay includes `Pins.laws`, `FlexPrice.val_tmul`, `W1.wires`, `W1.crossingPrice` and `Pins.unified`.

### Row 19 · LEAN-CERTIFIED · exec: true

[theorem | kernel_verified | universal] [Row19_GM_CellDecoder.lean](../lean_direct/Row19_GM_CellDecoder.lean#L33) imports only `Mathlib.Algebra.Group.Pointwise.Finset.Basic` and `Mathlib.Analysis.MeanInequalities`. For any field $F$, label type $\iota$ with decidable equality on both types, map $\nu:F\to\iota$ and nonempty finite $K\subseteq F^2$, write $n=\#K$, $U=\#\{xz:(x,z)\in K\}$. For $p=(x,z)$, `D` counts distinct labels in its product fibre, and `c` counts pairs with key $(\nu(z),xz)$.

`Row19.GM.mass` (48–67) gives $\sum_{p\in K}1/(D_p c_p)=U$. Each occupied cell contributes $1/D_p$ and each product contributes one. `of_mass` applies AM–GM once to the reciprocals, clears positive denominators and casts back. `decoder` (85–87) proves in $\mathbb N$
$$U^n\prod_{p\in K}(D_p c_p)\ \ge\ n^n.$$
`shadow` (90–96) yields $U(Pk)\ge n$ from $D_p\le P,\ c_p\le k$ on $K$. Positivity of both budgets follows already. `decoder_real` (103–112) gives $n\le U\,\mathrm{GM}_K(D)\mathrm{GM}_K(c)$.

[theorem | kernel_verified | universal] `tail_real` and `tail` (122–154) prove $\mathrm{GM}_K(c)\le kN^\tau$ for $1\le k$ and $c_p\le N$ on $K$, with $\tau=\#\{p\in K:k<c_p\}/n$. The numerator counts **pairs**. Each heavy pair costs at most $N\le kN$, each other pair at most $k$. The proof allows real thresholds and caps before specializing to naturals.

[implication | kernel_verified | universal] `strict_product` (166–184) takes $K\subseteq A\times C$, $N,n\in\mathbb N$, $N>0$, $5\#A\#C<8\#K$ and $8\,\mathrm{GM}_K(D)\mathrm{GM}_K(c)\le5N^{1/(n+1)}$. It gives the literal product side of `ErdosSzemeredi.lean:46`, where $n$ now denotes the archive parameter.
$$\#A\#C\,N^{-1/(n+1)}<\#(A\cdot C).$$
`trimmed_product` (188–226) applies this to $S=K\cap(V\times C)$. It requires $C\ne\varnothing$, $N>0$, $K\subseteq A\times C$, $8(\#A\#C-\#K)\le\#A\#C$, $V\subseteq A$, $3\#A<4\#V$, `Fits K (cell ν) k` unfolded, at most $P$ candidate labels covering each surviving product fibre in $S$, and $8Pk\le5N^{1/(n+1)}$. Inclusion–exclusion gives $5\#A\#C<8\#S$. The proof even allows $0\in C$.

`row/Compatibility.lean` compiled with verbatim `load`, `Fits` and `cell` from `row19_core/Trim.lean:10,14,75` and the archive product conclusion. Under `open scoped Classical Pointwise` the following step transports `fits : Fits K (cell ν) k` to the explicit filter bound.

```lean
intro y
have hy := fits y
unfold load cell at hy
rw [filter_congr_decidable K (fun q => (ν q.2, q.1 * q.2) = y)
  (fun _ => Classical.propDecidable _)] at hy
exact hy
```

### Verification · EXACT-COMPUTED · exec: true

Existing AWS worker only, Bedrock USD 0. Working directory `local-replay`. Lean 4.34.1 release `5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The eight Option 2 interface files match `trusted_imports/MANIFEST.json:373–404,467–473` and the combined digest `7a74c0a51faa3c806525b0787459d0825ee7d79c636355bc9073a15c0fc1bf42`. The local ErdosSzemeredi source matches the archive member.

Source `env.sh` in that directory. The modulus module links `AllPins` from `local-replay` and `CoreIff` from `local-replay`. Row 19 uses `export LEAN_PATH="$ROWPATH"` in a separate shell, excluding both dependency trees. For each module name `M` the successful build was attempt 5, with earlier attempts in `tries/`.

```sh
lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$M.olean" "$M.lean"
leanchecker -v "$M"
# From the corresponding price/ or row/ subdirectory, in Bash
mapfile -t roots < roots.txt
lean -j1 --run "$W/Audit.lean" "$M" "${roots[@]}"
```

| Module | New theorem roots | Imported modules including target | OAI modules | Contributing modules | Declarations replayed |
|---|---:|---:|---:|---:|---:|
| `ModulusRigid_W1_Filter` | 18 | 5,721 | 206 | 2,773 | 92,757 |
| `Row19_GM_CellDecoder` | 13 | 3,558 | 0 | 667 | 17,027 |

Both compiles and both `leanchecker -v` runs exited 0. `Query.lean` in each subdirectory ran `#check` and `#print axioms` for every new theorem. Each returned exactly `[propext, Classical.choice, Quot.sound]`. Both separate `(← mkEmptyEnvironment).toKernelEnv.replay` runs exited 0. All reachable names, types, universe parameters and root proof values matched. Zero custom axioms, unsafe or partial declarations and zero `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` or `Lean.trustCompiler` in either closure.

`verify.py` matched final source and object bytes to successful attempts and checked dependency parts against prior receipts. `R1-GM-evidence.tar.gz` holds `evidence.sha256` and its 67 verified entries, including both modules, scratch proof sources, compatibility examples, queries, logs and reachability lists. The replays cover reachable declarations only. The two separate compatibility examples were elaboration checks outside the replay roots.

```text
e32e707de3062036cf92a4253789f4debb19f05e9e9484c57107d1c59c33911e  evidence.sha256
616bf4fbc545ee1c8d8060eafc1a018a0b1886cf3cabd3e160dc945e51f87519  price/replay.log
f4c090e2e5ecc088d2c45a76f61570d9bd6fa78cc14d6b2f44e665a917401222  row/replay.log
```

## 2. CONDITIONAL / PARTIAL / NUMERIC

The selected price depends on the named Gate C input and its upstream proof graph. A standalone price construction remains open. For Row 19 the missing input is a supply theorem producing the large pair set and mean budget, or the trimmed certificate, from the small-sum hypothesis. No `Supply_trimmed`, `ThreeSets` or full archive proof is claimed.

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

[counterexample | kernel_verified | instance] `Row19.GM.zero_threshold` (157–162) confirms Carbon’s counterexample. On $K=\{(1,1)\}\subset\mathbb Q^2$ with identity label, $k=0,N=1$, both $\tau$ and the mean equal one, while $kN^\tau=0$. The guard is sharp. At $k=1$ the same load meets the bound with equality. A direct `Fits` handoff also failed elaboration until the filter decision procedures were aligned as above.

Proposed coordinator row, supplementing `local-replay` if needed.

| `f6b038dc` | §1.4 Consequence 3 without $1\le k$ and a direct Lean handoff of `Fits K (cell ν) k` | **REFUTED / QUALIFIED** | `Row19.GM.zero_threshold` proves failure at $K=\{(1,1)\}$, $k=0,N=1,\tau=1$. Keep $1\le k$ and count heavy pairs. For the trimmed decoder, align classical and product equality with `Finset.filter_congr_decidable`. The strict product implication still needs the arithmetic supply. | `astra63_w23_lean4341_modulus_rigid_and_row19_gm.md` §1, §4 |

## 5. DO-NOT-REDO & KILL CRITERIA

If a proposed selected price violates R1 for any positive tolerance infinitely often, reject it. If a label budget forgets the product key or counts heavy cells instead of pairs, the decoder does not justify that step. Retain the positive threshold and strict surviving-mass inequality.

### Completion record v2

For the self-hash only, replace the report digest below with 64 zeros and hash the entire UTF-8 file including final LF.

```yaml
completion_record:
  proved: "[theorem | kernel_verified | universal] Lemma R and neighbourhood lower bounds for integral nonzero tensors with height. R1 for every selected cold price. Exact natural and real decoders, sup shadow and guarded tail for all nonempty finite pair sets. [implication | kernel_verified | universal] Strict product conclusion from the mean or trimmed budget."
  open_assumptions: "[trusted_external_import | openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1 | OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_price] W1 uses the full upstream graph. Row 19 is Mathlib-only. The supply theorem remains open."
  hunches: "none"
  refuted: "[counterexample | kernel_verified | instance] The unguarded GM tail bound fails on the rational singleton at k=0 and N=1. The Trim handoff requires alignment of filter decisions."
  do_not_redo: "Reject R1 violations. Preserve the product key, pair weights and k at least one."
  gate_c_delta: "Gate C +0/6, +0/41. Gate D +0/6, +0/41."
  research_leverage: "HIGH — A uniform congruence neighbourhood tests standalone prices. A mean budget now suffices for the strict product alternative."
  audit_needed: "Review the supply hypotheses separately before any archive promotion."
  next_attack: "Construct a pair set with the strict_product mass and mean budget under the small-sum hypothesis."
  deliverables_sha256:
    report: "attacks/wave-23/astra63_w23_lean4341_modulus_rigid_and_row19_gm.md 9c24eb19d176e68ec0684dee27ab589c67929e89f5a39d5c766db60a9ce4772d"
    modulus: "attacks/lean_direct/ModulusRigid_W1_Filter.lean 3843c6f267d722c8803685399e1e0c4c0d70786b1aed61d3bf3ece64d7f44de4"
    decoder: "attacks/lean_direct/Row19_GM_CellDecoder.lean 375f66c0bfe8acb0642490f75df0086ac1b7bd0f08c762500f12b43fa43a4080"
    verifier: "R1-GM-evidence.tar.gz 913097351a8159d9c1520d13c6c63b867311257e363a0c2e2244e32b4eaa91b6"
    inbox: "none"
```
