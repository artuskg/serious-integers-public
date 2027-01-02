# Two-cut crossings on the Euclidean plane

**The official cleanroom replay passed.** Lean checked `frozenCore : Frozen.Statement` and the adapter `Frozen.Statement → Frozen.Consumer` against the independently locked source. The proof covers §2.3(1–3) of an internal research report (lines 125–129 and 307–312). The finite swap-rank problem in part (4) is a separate result.

## What the theorem establishes

For positive real rates \(t,u,p,q\) and natural \(n\), the two input sizes are \(\lceil e^{nt}\rceil,\lceil e^{nu}\rceil\) and the two budgets are \(\lfloor e^{np}\rfloor,\lfloor e^{nq}\rfloor\). The arrays in `Crosses` have integer entries. `Hyp` requires crossings at arbitrarily large scales (`Frozen.lean:10-17,363-375`).

- Given `HasFlat Plane ℚ`, those crossings force \((t+u)^2\le p^2+q^2\). For \(t=u\), the adapter proves that \(4t^2\) is the greatest lower bound of the feasible squared budgets. Attainment on that circle remains open here.
- Direct packing gives feasible budgets arbitrarily close from above with no external hypothesis. Feasibility of **every** positive pair strictly above the symmetric threshold uses `QuadraticSupply`.
- For \(t\ne u\), either cut can carry the whole input eventually when \(\max(p,q)>t+u\) and \(\min(p,q)>0\). Some such pairs satisfy \((t+u)^2<p^2+q^2<2(t^2+u^2)\). The adapter certifies both orientations at \(t=2,u=1/10\) with budgets \(211/100,1/100\) in either order.
- At \(t=u=1\) and \(p=q=29/20\), both cut costs equal \(7989/20<400\) in the sup plane and \(7989/10<800\) in the taxicab plane. These configurations refute `CrossingIneq` in each metric.

The locked conjunction and consumer are at `Frozen.lean:434-452,640-694`.

## Proof and corrections to the paper

1. The trivial valuation permits every rational entry in a separable kernel. Matching indicators give pullbacks and contractions. Embeddings and products of finite alphabets give monotonicity and additivity of wire cost. Comparison with powers of a binary alphabet leaves a bounded rounding error, so the exact cost is distance times log cardinality (`Proof.lean:5-229`).
2. Four wires move the two summands to their hubs. Each summand there costs at most one rank wire. The additive error from summing the arrays depends only on the fixed endpoints, uniformly in all four sizes (`Proof.lean:233-377`).
3. Suppose \(r=\sqrt{p^2+q^2}<s=t+u\). Use the opposite pairs through \((p,q)\) and \((p,-q)\), with opposite hubs on the axes at radius \(\delta=\min(p,q)(s-r)/s\). For \(k=p,q\), the associated distance \(A\) satisfies \(A^2=r^2-2k\delta+\delta^2\). This gives \(A<r\) and \(k\delta<s(r-A)\). The input ceilings and budget floors preserve both savings, so a sufficiently large crossing contradicts the uniform bound (`Proof.lean:381-493`). This finite argument avoids the sign error in line 135 of the paper. Factoring \(1-s/r<0\) out of the maximum there gives a minimum of \(p,q\). The strict contradiction survives.
4. An injection of the product alphabet into the larger budget gives the coefficients. The slack factor eventually exceeds four and absorbs both ceilings. The unused cut has zero arrays at its original rank. When \(q\) is larger, it is the first cut that is zero. Taking \(p^2=(t+u)^2+\varepsilon/2\) and \(q^2=\varepsilon/4\) gives sharpness. For unequal inputs, taking \(\varepsilon=(t-u)^2\) gives the strict asymmetric improvement (`Proof.lean:497-561,593-609`).
5. The coordinate map in line 138 of the paper doubles the sup distance in the taxicab norm. Lean evaluates the two configurations separately, with the factor of two retained (`Frozen.lean:405-430`, `Proof.lean:564-591`).

## Suppliers and downstream use

The cleanroom proof keeps both suppliers as explicit hypotheses. The following pinned declarations give the intended source instantiations. Neither upstream theorem was imported or proved in this run.

- `final_hasFlat 2` supplies the Euclidean premise (`Frozen.lean:345-359`). The proof uses the functional's trivial valuation and distance realization. See `ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/DimFinal.lean:14-15`.
- `eventually_crosses` supplies the strict quadratic criterion (`Frozen.lean:387-393`). See `ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/CrossingAPI.lean:16-22`.

The integral predicate follows `ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/CrossingDefs.lean:12-19`. The adapter supplies the rounded `Crosses` input of `routed` and the field-valued identity used there. It also excludes this input eventually below the Euclidean bound. The subsequent functional cost estimate is separate. Compare `Frozen.lean:548-610` with `ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/CrossingImpl/Route.lean:155-170,203-208,238-248`.

For each metric example, `blocks_dual` negates the last premise of `dual` at the actual values of \(i,j\) in `flux`. Compare `Frozen.lean:617-638` with `ext:openai-math@0364b3e0:lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/CAT/Rigidity/Flux.lean:27-31,52-71`. These comparisons are source checks. The independent specification verdict is separate.

## Controls and replay

All three controls and their applying examples compiled (`Frozen.lean:456-543`). Rates in the first three tuples are in units of \(\log 2\).

| Control | Checked result |
| --- | --- |
| `satisfier` | \((5,1,7,1)\) crosses at every scale, with \(36<50<52\) after dividing by \((\log 2)^2\). |
| `excluded` | \((5,1,7,0)\) still crosses at every scale but violates strict positivity of \(q\). |
| `boundary` | \((5,1,6,1)\) exactly fills the first budget at every scale. Separately \(t=u=5,p=6,q=8\) gives \(100=6^2+8^2\) and excludes both strict tests. |

The archived lock and working `Frozen.lean` agree byte for byte. `Frozen.diff` records the sole change from the earlier specification, replacing the umbrella import with `Mathlib.Analysis.InnerProductSpace.PiL2` and `Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs`. These suffice for the earlier proof unchanged. `Proof.lean` imports only `Frozen` and ends with a single LF.

Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` were used locally. `GATE1.log` and `REPLAY.log` agree on the cleanroom lock. The official `--lock --local-safe` run under the 8000 MB guard took about 244 seconds end to end (17:53:35–17:57:39 UTC on 2026-12-31), including compilation, `leanchecker -v --fresh Proof`, the declaration audit and the negative control. The per-step limit was 300 seconds. The transcript records no peak RSS. The replay artifacts remain in `replay-r_qiff1e/` and the Gate 1 artifacts in `replay-8e2gdigy/`.

The checker replayed the entire dependency closure in one empty kernel. All six frozen roots and `frozenCore` reported exactly `[propext, Classical.choice, Quot.sound]`. The audit also covered private declarations and rejected the deliberately invalid helper. The official transcript parser accepted the final log against both source hashes.

```text
NEGATIVE CONTROL OK
Frozen 55de37314de22a0adbccafc4afc70987c2065e958ece7f34ba581c2e1e495671
Proof 448148093f396f81b5fe8f7b9b1142081efbe50830afed5288c7e45fb436f780
REPLAY OK
```
