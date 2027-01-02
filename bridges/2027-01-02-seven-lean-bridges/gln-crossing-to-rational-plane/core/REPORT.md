# From planar crossing to a rational modular Euclidean plane

## Result

The checked implication is

~~~lean
GaussianFoundations.Seed.Claim →
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.HasFlat (EuclideanSpace ℝ (Fin 2)) ℚ
~~~

`Frozen.lean:8–15` fixes the statement, consumer and adapter. `Proof.lean:736–746`
proves the implication as `frozenCore`. The closed term `Frozen.adapter frozenCore`
supplies a modular tensor functional over ℚ whose induced distance agrees
with the Euclidean distance on the entire plane. Here ℚ is the coefficient field of the
functional and the point space is real (`BSD/Flat/LiftDefs.lean:76–77`).

The closed application uses the existing theorem `GaussianFoundations.Seed.claim`.
The implication itself uses the proposition `GaussianFoundations.Seed.Claim`
as a hypothesis. The two roles are distinguished in `FINAL_CLOSURE.log`.
This supplies the return direction of the planar bridge. The converse
is a separate result. This proof makes no claim for higher dimensions,
other coefficient fields or the full five-way equivalence discussed in
the paper route.

## Proof

The starting point is the crossing-to-plane question in
an internal research report, sections 1 and 4, with the four-site
analysis of a second internal research report. The proof uses the
one-scalar and differentiability-point reductions of
an internal prior-art scan, section 5. The opposite-direction
construction in `bridges/2026-12-31-four-lean-bridges/oai-bsd-to-gln/core/Proof.lean` was consulted for
the finite matching sums. It is outside the imports.

### One dictionary for one menu approximation

Use the two binary side matchings `01·23` and `03·12` as the menu and
the binary opposite matching `02·13` as the demand. For a word of length
\(n=p+q\), split the positions by the Boolean menu choice and use the same
bijection from bit strings to labels at the two ends of each wire.
`wireIso`, `pairIso` and `splitWord` work also when \(p=0\) or \(q=0\).
The side alphabets have sizes \(2^p,2^q,2^p,2^q\). The demand on the four
external labels is exactly `Seed.crossing (2^n)` (`Proof.lean:4–106`).

The source isomorphism transfers each word term to a scalar times a digital
kernel. Factoring that kernel and checking equality of local coordinates
leaves the four ports with incident indices \((i,k),(i,l),(j,l),(j,k)\).
The wire sums eliminate duplicate endpoint indices (`Proof.lean:108–153`).
Writing each \(0,\pm1\) factor as the difference of two Boolean indicators
gives \(2^4=16\) sign patterns. For \(n>0\), each integer array is thin with
\(\theta=p/n\) and both diagonal sizes one. For a family indexed by \(J\),
the image of \(J\times(\mathrm{Fin}\,4\to\mathrm{Bool})\) is one dictionary
\(S\), independent of the input labels. Its size is at most \(16|J|\).
The sum \(U\) of the restricted terms lies in the **real** span of the
cast arrays from \(S\) (`Proof.lean:155–258`).

### Two integer generators at one scalar

Fix the quantified slack \(\delta>0\) and any real rate \(C\). Choose a
natural \(b>C\), put \(a=2^{\delta/2}\), \(\rho=2^{-b}\), and use
`Lift.MenuSupply` at rate \(a\), error base \(\rho^2\) and \(N=n\).
Two applications of `Lift.rate_gap` give, eventually,
\(16a^n\le 2^{\delta n}\) and \(2\rho^n\le 2^{-Cn}\).
At \(m=(2^b)^n\) take just the rational scalar \(1/m\). `Lift.whole_rat`
gives an integer vector \(Z\). Evaluating the small error at the rational
embedding into ℂ yields, coordinatewise for the crossing \(D\),

\[
 |D/m-U-Z|\le m^{-2}, \qquad
 |Z-(-U)|\le 2/m,\qquad |(D-mZ)-mU|\le 1/m .
\]

The middle estimate uses \(|D|\le 1\) and \(m\ge1\). Choosing \(b>C\) also
covers negative rates since the proof needs only \(m\ge1\) and the eventual
rate comparison. Both \(Z\) and
\(Y=D-mZ\) are integer generators at the same dictionary and tolerance.
`Seed.Near.mem` places both in the **rational** near-span, and
\(D=Y+mZ\) belongs to it. This obtains `Seed.CrossingBuilt` directly,
without a union over scales or a universal rounding premise
(`Proof.lean:260–345`).

The proof of `nonTree` now argues by contradiction. A binary pair has price equal to the sum of its two distances times
\(\log 2\). If no modular functional had both strict inequalities below,
each normalized modular functional would price the demand at most as
high as one of the two menu choices. A nonzero menu witness and
`Lift.menu_complete` would supply the approximations just used, contradicting
`Seed.Claim`. Thus `nonTree` obtains a modular functional on `Fin 4` with

\[
 d(a,b)+d(c,y)<d(a,c)+d(b,y),\qquad
 d(a,y)+d(b,c)<d(a,c)+d(b,y).
\]

This step (`Proof.lean:347–373`) only needs the modular witness and those
strict inequalities in the conclusion.

### A differentiability point with strict slope bounds

`Dim.allowed_iff` and `Dim.GeomImpl.realize` realize the four distances
in a complete CAT(0) space whose full distance is allowed. Parametrize
the diagonal from \(a\) to \(c\) by arclength as \(\sigma:[0,L]\to X\)
and clip outside the interval. Strictness forces \(L>0\). At

\[
 t=(L+d(a,b)-d(b,c))/2
\]

the two endpoint lower bounds for the distance to \(b\) coincide. If
the actual distance to \(b\) at \(t\) clears this common bound, take
\(z=b\). Otherwise the triangle inequality through \(\sigma(t)\) and
the two strict inequalities force the distance to \(y\) to clear both
of its own bounds, so take \(z=y\). With \(h(v)=d(\sigma(v),z)\), this
gives \(0<t<L\) and
\(h(0)-t<h(t)\), \(h(L)-(L-t)<h(t)\) (`Proof.lean:375–449`).

Both gaps persist on a nonempty open set. The clipped distance function
is 1-Lipschitz. Mathlib's `LipschitzWith.ae_differentiableAt_real` and
`MeasureTheory.Measure.dense_of_ae` provide a differentiability point
\(u\) there. Convexity on the segment bounds \(s=h'(u)\) between its
two endpoint secant slopes, so \(-1<s<1\). The gaps and
\(L\le h(0)+h(L)\) give \(r=h(u)>0\). This direct argument
(`Proof.lean:451–498`) avoids an integration argument and a general
classification of tripod triangles.

### The square and the full plane

For \(\varepsilon\downarrow0\) use the interpolation fraction
\(\varepsilon\) itself. Write \(B_a=\sigma(u+\varepsilon a)\) and
\(T_b=\mathrm{mix}(\varepsilon,B_b,z)\). For fixed real offsets,

\[
 \varepsilon^{-2}d(B_a,T_b)^2
 \longrightarrow P(a,b)=(a-b)^2+2rs(a-b)+r^2.
\]

The squared CAT(0) interpolation inequality bounds the left side above by

\[
 (1-\varepsilon)(a-b)^2+
 \frac{h(u+\varepsilon a)^2-h(u+\varepsilon b)^2}{\varepsilon}
 +h(u+\varepsilon b)^2.
\]

Differentiating the numerator at zero gives the stated limit. Reflect
\(a\) to \(2b-a\) and apply the midpoint inequality at \(B_b\).
Subtracting the reflected upper bound gives a lower bound with the
same limit (`Proof.lean:500–623`). For the remaining pair \(T_a,T_b\),
convexity gives an upper bound by the base separation. The quadrilateral
inequality gives a lower bound with limiting squared value
\(P(a,b)+P(b,a)-(a-b)^2-P(a,a)-P(b,b)=(a-b)^2\)
(`Proof.lean:625–663`).

Set \(v=rs\), \(\ell=\sqrt{r^2-v^2}>0\). The two bottom offsets are
\(0,\ell\) and the two top offsets are \(v,v+\ell\). Since
\(P(a,b+v)=(a-b)^2+\ell^2\), the limiting squared distance between
any two Boolean corners equals \(\ell^2\) times their Hamming distance.
The proof takes square roots, passes to pointwise convergence and applies
`GeomImpl.pull`, `scale` and `closed` to the rescaled four-point distances.
`GeomImpl.of_cube` at `k := 1` accepts the positive squared edge length
\(\ell^2\) directly. Pullback along `Dim.Plane.emb.symm` and
`Dim.Plane.symm_dist` identify the resulting metric with the distance on
`EuclideanSpace ℝ (Fin 2)` (`Proof.lean:665–746`).

## Controls on the locked interface

| Control | Compiled case |
| --- | --- |
| `Frozen.satisfier` | The actual crossing is nonconstant at one bit and satisfies `Hyp good` by `Seed.claim`. The equality of `Hyp good` with `Seed.Claim` holds by reflexivity (`Frozen.lean:19–44`). |
| `Frozen.excluded` | The distinct, nonconstant adjacent pairing has a singleton dictionary for every width, positive slack and real rate. This proves `¬ Hyp bad` (`Frozen.lean:43–83`). |
| `Frozen.boundary` | At slack one the actual crossing fits at every width and rate using singleton side alphabets and both full diagonals. The applying example takes one bit and rate one, with tolerance \(1/2\) (`Frozen.lean:85–111`). |

## Reproduction and evidence

| Input | Revision |
| --- | --- |
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| constantterm-gln | `9924a353b78b2920c20fdf585ae0e302d6206451` |
| openai-math | `0364b3e06d1c3b91010358658966a9ae79491f15` |

In addition to Mathlib the locked source imports exactly

~~~lean
import GaussianModel.Foundations.PlanarCrossing.Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.GeomImpl
~~~

`Proof.lean` imports only `Frozen`. The checker obtains the bridge modules
from the frozen header. This version has no `--bridge-import` option.
The mode, module order and lock lines agree across `GATE1.log` and
`REPLAY.log`. `TYPES.txt` records the elaborated declarations of the
locked module. The file digests are

~~~text
Frozen.lean f181f37e36f95d19c9974580c79e4a6f2caa198c812dec41014226e726bdd687
Proof.lean  12573ee938b128717fc8e83ce884bd65775267b829b75617edee60eb2ea089b2
~~~

The 78 GLN and 64 OAI sources matched their pinned Git blobs. Their
objects were built in a separate tree against the same clean Mathlib
cache. No upstream build script ran. The selected projects have no
shared declaration names and neither declares `MvPolynomial.coeff` here.
With the pinned compiler on `PATH`, absolute `LEAN_PATH` containing just
those two library roots, and a fresh directory holding the two sources,
the replay invocation was

~~~sh
nice -n 19 python3 -B "$root/tools/memcap.py" --limit-mb 36000 -- \
  python3 -B "$root/tools/check_frozen_lean_core.py" \
    --lock f181f37e36f95d19c9974580c79e4a6f2caa198c812dec41014226e726bdd687 \
    --local-safe --mode bridge
~~~

The checker held the exclusive local bridge slot and compiled both
modules with `-j5 -M32768`, `-DautoImplicit=false` and
`-DwarningAsError=true`. The proof used the default 1,000,000 heartbeat
limit. `leanchecker -v --fresh Proof` replayed the proof, the locked
module and all imports together in one empty kernel. The subsequent
audit included private helpers. The only axioms reported were
`propext`, `Classical.choice` and `Quot.sound`. The checker rejected its
deliberately unsound private helper (`NEGATIVE CONTROL OK`) and ended
with `REPLAY OK`. Its `transcript()` parser accepted the log against
both delivered source files.

The separate query imported only `Proof` from the replay tree.
It checked the exact application against the full `HasFlat` type and
inspected the stored terms of both the adapter and the application.
For each root it recursively followed kernel declarations by module
and name, including types, opaque values, inductive constructors and
recursor families. Counts include the root.

| Root | Constants | Modules | GLN modules | OAI modules |
| --- | ---: | ---: | ---: | ---: |
| `GaussianFoundations.Seed.claim` | 32,823 | 1,188 | 78 | 0 |
| `Frozen.adapter` | 32,961 | 1,199 | 78 | 5 |
| `frozenCore` | 44,577 | 1,603 | 2 | 62 |
| `FinalCheck.application` | 50,723 | 1,760 | 78 | 62 |

The application closure equals the union of the adapter and core
closures plus the local application itself. The core uses the definitions
`Frozen.Fits` and `Frozen.good` in the one-scale argument. No control
theorem enters the application. The core reaches neither `Seed.claim`
nor its owning module, whereas the application reaches that theorem
directly through the adapter. Each of these four roots uses exactly the
three permitted axioms.

The imported environment has 10,888 modules, exactly Gate 1 plus `Proof`.
An exact comparison against the pinned source inventory excludes all
project-12 modules, including ALP12. The only `BSD.Flat.Dim` modules
are `Accessor`, `Approx`, `BV`, `GeomImpl`, `Plane.Plane` and `Precision`.
Neither `BSD.Flat.Dim.Close` nor `BSD.Flat.Dim.DimFinal` is loaded.
`Dim.final_hasFlat` is absent from the environment and all four
closures. `Dim.GeomImpl.all_flats` is outside the application closure.
The query, raw trace, object hashes, direct references and checks are
identified in `FINAL_CLOSURE.log`.

This is a formalization and replay record. Independent specification
review, sealing and any change of ledger status are separate steps.

## Pinned declarations

Here `Flat` abbreviates `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat`.
The file references in the card cover the 19 distinct upstream
source files referenced directly from reachable local declarations.
`FINAL_CLOSURE.log` lists each exact kernel name under its owner.
The table groups the main declarations by source.

| Source | Declarations used |
| --- | --- |
| GLN `PlanarCrossing/Defs.lean`, `ApproximateSpans.lean`, `Main.lean` | `Seed.Claim`, `CrossingBuilt`, `crossing`, `IsSquare`, `IsThin`, `Near`, `nearSpan`, `Near.mem` and `Seed.claim` |
| `Flat/TensorDefs.lean`, `Iso.lean`, `Diagonal.lean`, `TF.lean` | `Ten.wire`, `Ten.Iso.piMul`, `piReindex`, `piSum`, `Ten.wire_nz`, `TF.wire` and `TF.mul` |
| `BSD/H/HFormat.lean`, `Flat/Gate.lean`, `Kernel.lean`, `Lift/Combo.lean` | `BSD.H.Format.agrees`, `Box.coord_eq`, `Ker.In.factor`, `Ker.ofFactors_val`, `Ker.act_apply` and `Lift.Term.src` |
| `Flat/LiftDefs.lean`, `Semiring.lean`, `Lift/Complete.lean` | `HasFlat`, `TF.Modular`, `Lift.whole_rat`, `Lift.rate_gap`, `Lift.MenuApprox.iso`, `Lift.MenuSupply` and `Lift.menu_complete` |
| `CATBasic.lean` | `BSD.CAT.mix`, `dist_mix_sq_le`, `dist_mid_sq_le`, `dist_mix_mix_le` and `quad_strong` |
| `Flat/Dim/Approx.lean`, `Accessor.lean`, `GeomImpl.lean`, `Plane/Plane.lean` | `Dim.Allowed`, `Dim.euclid`, `Dim.allowed_iff`, `Dim.GeomImpl.realize`, `pull`, `scale`, `closed`, `of_cube`, `Dim.Plane.emb` and `symm_dist` |
