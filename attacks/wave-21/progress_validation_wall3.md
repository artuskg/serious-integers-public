# Wall 3 validation: the local depth sum has only two invariants

Snapshot: commit `570b3e1cbc03c5ec64b7b668ba3af55c96e4e85a`.

**Result.** At every good prime above an unramified rational prime `p >= 5`, the proposed multilevel QM reduction mass can be calculated from the first reduction image and at most two Smith depths. Its infinite tail is bounded by `1/(p-1)` times the first-level reciprocal index. This replaces a moving family of annihilators at infinitely many depths by a finite local lattice calculation. It does **not** produce the missing global supply of small reduction images.

The ramified height estimate has a sound numerical implication and preserves the original point field. Its integral theta comparison is an explicit remaining verification gate in this audit. The all-CM result has a later paper audit discharging the dependency singled out in the older all-CM review; its domain still excludes non-CM simple factors. No Lean run, universal archive closure, or change to either closure counter is claimed.

## 1. LOAD-BEARING PROVED

### 1.1 Exact local growth of a quaternionic orbit

**PROVED-FULL [theorem | independent_audit | class].** Let `K_v/Q_p` be a finite **unramified** extension, with `p >= 5`, valuation ring `R`, and residue field `k_v`. Let `A/R` be an abelian scheme of relative dimension two. Suppose the discriminant-six maximal order `O` acts on `A/R`, so that `O tensor Z_p = M_2(Z_p)`. Let `P in A(R)` have infinite order. For every integer `k >= 1`, put

\[
D_k=\#\operatorname{im}\bigl(\mathcal O\longrightarrow A(R/p^kR),\quad
\alpha\longmapsto\alpha P\bigr),\qquad
I_1=\ker\bigl(\mathcal O\longrightarrow A(k_v)\bigr).
\]

There are integers `s in {1,2}` and `1 <= a_1 <= ... <= a_s` such that, for **every** `k >= 1`,

\[
\boxed{D_k=D_1 p^{\,2\sum_{i=1}^s(k-a_i)_+}.}                 \tag{W3.1}
\]

Here `(x)_+ = max(x,0)`. If the residue degree is one, necessarily `s=1`.

**Proof.** The formal logarithm gives an additive isomorphism, preserving every congruence level,

\[
\log:\ker(A(R)\to A(k_v))\ \simeq\ p\operatorname{Lie}(A/R).
\]

For completeness, integral invariant differentials give the degree-`n` terms of the logarithm denominators dividing `n`, by integration along the radial parameter. On `pR`, every term of degree at least two and its difference quotient gain a factor of `p`, since `n-1-v_p(n) >= 1` for `n >= 2`, `p >= 3`. Thus the logarithm is the identity plus a strict contraction. Successive approximation constructs its inverse, and the same estimate preserves congruences modulo `p^k`. This argument uses that `p` is a uniformizer. It is not being applied unchanged to a ramified local field. The logarithm commutes with endomorphisms through their tangent action.

Let `M` be the `Z_p`-span of `log(alpha P)` for `alpha in I_1`. The index of `I_1` in the free rank-four group `O` is `D_1`, so `M` is a finitely generated `Z_p`-module of rank at most four. It is stable under `O`, hence by continuity under `M_2(Z_p)`.

The tangent representation is integrally the standard representation: the two diagonal matrix idempotents split `Lie(A/R)` into two rank-one direct summands, and the off-diagonal matrix units identify them. Choose the resulting `R`-basis. Stability under the four matrix units then gives

\[
M=U\oplus U\subseteq pR\oplus pR
\]

for a finitely generated `Z_p`-submodule `U subseteq pR`. Its rank `s` is at most two. It is positive: `I_1` contains `D_1` times the identity, and the logarithm of `[D_1]P` cannot vanish for a point of infinite order. Since the unramified ring `R` is free over `Z_p`, Smith normal form of the inclusion `U -> R` supplies depths `a_i >= 1`. Consequently

\[
\#\bigl(U/(U\cap p^kR)\bigr)=p^{\sum_i(k-a_i)_+}.
\]

The kernel of the reduction from the orbit modulo `p^k` to the orbit modulo `p` is precisely the image of `I_1 P` at level `k`. Its logarithm has the same finite image as its `Z_p`-span `M`: integer coefficients are dense modulo each finite power of `p`. The two coordinates multiply the cardinalities, proving (W3.1). If `R=Z_p`, the rank of `U` is one. This proves every stated quantifier. The proof does not assume a common annihilating element at different primes or levels.

Independent paper review confirmed the logarithm, matrix-unit splitting, and finite quotient argument on the stated class. This is not a Lean certificate. The underlying matrix-unit and Smith-normal-form assertions have the exact finite controls in section 1.5.

### 1.2 Closed tail and the strictly smaller arithmetic interface

**PROVED-FULL [implication | independent_audit | class].** Under the preceding hypotheses define

\[
T_v=\sum_{k\ge1}D_k^{-1/2}.
\]

For `s=1`,

\[
\sqrt{D_1}\,T_v=a_1+\frac1{p-1}.                              \tag{W3.2}
\]

For `s=2`, write `a=a_1`, `b=a_2`, and `delta=b-a`. Then

\[
\sqrt{D_1}\,T_v
=a+\frac{1-p^{-\delta}}{p-1}
  +\frac{p^{-\delta}}{p^2-1}.                                \tag{W3.3}
\]

Both follow by summing (W3.1): the first `a` levels cost one, the next `delta` levels form a ratio-`1/p` progression, and the remaining levels form a ratio-`1/p^2` progression. In particular

\[
\boxed{\frac{a_1+1/(p^2-1)}{\sqrt{D_1}}
\le T_v\le\frac{a_1+1/(p-1)}{\sqrt{D_1}}.}                   \tag{W3.4}
\]

Thus the important local depth is the **first depth of the logarithm of the first-reduction kernel**, not a hypothetical globally chosen endomorphism. Concretely, choose an integral basis of the lattice `I_1`, take the four formal logarithms, and compute the first Smith depth of their common coordinate module `U`. The second depth affects only the displayed geometric tail.

Here is the interface needed by the existing determinant criterion. Fix `n` divisible by four and a finite set `V` of the primes covered by section 1.1. Put

\[
w_v=\frac{\log Nv}{[K:\mathbf Q]},\qquad
Z_0(n,V)=\sum_{\substack{v\in V\\D_{v,1}\le n^2/16}}
       w_v\frac{a_{v,1}}{\sqrt{D_{v,1}}}.                    \tag{W3.5}
\]

For each eligible prime choose just the first `a_{v,1}` levels. They all have `D_{v,k}=D_{v,1}`, so their depth-weighted mass is exactly `Z_0`. All deeper eligible levels add at most

\[
\sum_{\substack{v\in V\\D_{v,1}\le n^2/16}}
  \frac{w_v}{(p_v-1)\sqrt{D_{v,1}}}.                        \tag{W3.6}
\]

If `D_{v,1}>n^2/16`, no later level at that prime can become eligible. Therefore searching arbitrarily many depths cannot repair a large first-reduction image. Equations (W3.5)–(W3.6) reduce the original infinite local search to a first image size, one kernel depth, and an explicit bounded tail. They leave a genuine global task: prove that enough eligible primes and kernel depths exist for the point under consideration.

### 1.3 Audit of the multilevel determinant and varying annihilators

**PROVED-FULL [implication | independent_audit | class].** The local determinant lemma in the [multilevel source, section 1.1](../wave-20/astra63_w20_hindsight_archaeology_persistent_dreamers.md) survives the following scope audit. On a smooth integral model, Taylor expansion inside each congruence class chooses distinct monomials in every surviving determinant minor. At the first level this pays the sum `S_2(b)` of the first `b` two-variable monomial degrees. After the powers of the uniformizer are removed, the remaining columns are integral polynomials in the rescaled coordinates. Repeating at the children pays the same degree sum at the next level. Truncate modulo an arbitrary finite power before the expansion. This justifies summing the level contributions and then passing to every finite selection of place-depth pairs.

The use of varying annihilators is valid. If `alpha P=0` at one chosen level, the kernel contains the **left** ideal `O alpha`. Its index is `|Nrd(alpha)|^2`, because right multiplication by `alpha` on the four-dimensional order has determinant `Nrd(alpha)^2`. Hence `D <= |Nrd(alpha)|^2`. Substituting `|Nrd(alpha)|` for `sqrt(D)` weakens the lower bound in the correct direction. No common annihilator or common direction is required.

The global bound `(Q)` additionally assumes the integral arithmetic evaluation comparison stated in that source. It is not certified by the local Taylor argument. Keeping that assumption explicit, the criterion can now use (W3.5) instead of an unspecified multilevel mass. With

\[
F_0=5+h_{\rm st}(A)^++\log2,\quad
J=F_0+Z+\log(2+1/Z),\quad
n=4\lceil2^{12}J/Z\rceil,
\]

`Z_0(n,V) >= Z > 0` is sufficient for the source's conditional conclusions

\[
\mathcal R(P)^{1/4}\ge2^{-18}Z^2/J,
\qquad m(P)\ge2^{-19}Z^2/J.                                \tag{W3.7}
\]

The hypothesis in this statement is fully priced and point-specific. Neither properness of the base nor good reduction everywhere supplies it. The distinction between the archive pairing with diagonal `h` and the full pairing with diagonal `2h` remains `R=16 mathcal R` in rank four.

### 1.4 The ramified estimate: what is checked and what follows

The [ramified source, section 1.5](../wave-20/astra63_w20_track1_atg_core_dissection_and_3wall_engine.md) assumes a geometrically simple QM surface, the specified Rosati action defined over `k`, a nontorsion `Q`, `F=k(Q)`, `r=[F:k]>1`, and

\[
\frac{G}{r-1}-\log2\ge\eta H,\quad 0<\eta\le1,
\quad H=\max(1,h_D(A)),
\]

where `G` is the relative different mass restricted to primes of good reduction of the original surface. Its target is `m(Q) >= 2^-42 eta^4 H`.

**Checked implications [implication | independent_audit | class].** The replacement by a minimizing endomorphism preserves the point field: `R(bQ)=Nrd(b)^4 R(Q)` and `9m^4 <= R(Q)`, `R(bQ) <= 36m^4` force `|Nrd(b)| <= sqrt(2)`, hence the integral reduced norm is `+1` or `-1` and `b` is a unit. This reasoning uses the minimum, not a pointwise equality with `36h(Q)^4`.

The different-to-conjugate-collision argument has the correct direction: a local monogenic generator gives a lower bound for the sum of congruence depths through its derivative product. Averaging in a common normal field respects absolute normalization. A nonzero torsion difference has formal depth mass at most `log(2)`, so the stipulated excess supplies a nontorsion difference. Ground-field points, for which `r=1`, are outside this argument.

Conditional on the source's global evaluation inequality, its numerical absorption is valid. The chosen `q <= 2048/eta` gives

\[
m\ge\frac{\eta H}{400q^3}
\ge\frac{\eta^4H}{400\cdot2048^3}
\ge2^{-42}\eta^4H,
\]

since `400 * 2048^3 <= 2^42`. The reported exponent `43` follows. In fact the numerical consequence alone sharpens to

\[
\boxed{2^{-42}\eta^4H\ge
H\left(\frac{\eta}{2[F:\mathbf Q]}\right)^{21}},              \tag{W3.8}
\]

because `r>1` implies `[F:Q]>=2` and `eta<=1`. Exponent `21` is the least integer uniformly justified by this displayed lower bound alone: `eta=1`, `[F:Q]=2` defeats exponent `20`. This sharpening does not change the missing ramification or theta-comparison hypotheses.

### 1.5 Exact finite controls and existing all-CM scope

The [standalone checker](../checks/progress_validation_wall3_check.py) uses direct finite image enumeration, integer determinants, and rational geometric sums. Normal and `-I -O` runs both pass with identical output: **233 exact predicates, 25 direct local image models, and 5/5 mutations rejected**. It tests both possible local logarithm ranks, two active Smith depths, sharp first-level triangular grids, multilevel sample determinants, the factor sixteen between pairings, and the ramified constants. Its mutations reject the missing square in the Morita image, a rank-two tail used for a rank-one module, deletion of the first kernel depth, an overclaimed exponent twenty, and a nonunit minimum. These are finite controls supporting the proofs; they do not produce actual global QM points with the required mass.

**Source-status verification [theorem | independent_audit | instance].** The [older all-CM review, sections 1.3 and 2](../wave-20/opus55_w20_hostile_audit_ee7233d_all_cm_lang_silverman.md) states all three literal `LangSilvermanConjecture.lean` components for every abelian variety whose **geometric simple factors are all CM**, with

\[
B=(2D)^{2684354560g^{10}}.
\]

Its isolated input is `L(1,chi_-d) >= 1/(1000 log d)` from `3b65a17`, not an unstated ordinary theorem. The later [input audit, sections 1.1–1.8](../wave-20/astra63_w20_guo_3b65a17_no_siegel_zero_hostile_audit.md), present at the pinned snapshot, explicitly discharges that input **at paper level** and confirms the downstream interface. The older review's pending-input status is therefore not the current repository status.

The exact recorded domain allows arbitrary multiplicities, polarizations, orders, twists, mixed isogeny kernels, and nonabelian normal closures, while requiring every geometric simple factor to be CM. It covers the three named components `LangSilverman`, `OverGround`, and `HeightGap`, including the three assertions inside `OverGround` and the two inside `HeightGap`. It does not cover a variety with a non-CM geometric simple factor. This work verifies the domain and the dependency update; it does not claim a fresh reconstruction of the whole all-CM proof or a kernel certificate for it. The later audit remains an extraordinary mathematical source that must be retained in the dependency chain. The archive's concluding `statement` still has a `sorry` body at this snapshot.

## 2. CONDITIONAL / PARTIAL / NUMERIC

1. **Global integral evaluation comparison.** Neither the preceding local proof nor the Python controls establish the Moret–Bailly slope normalization, the chosen integral evaluation lattice, or its theta sup-norm comparison at all primes. Keep the bound `(Q)` and the ramified height conclusion conditional on that exact comparison until a dedicated integral-model audit verifies it. Enlarging the auxiliary model field must preserve absolute normalization and must not replace the original `[F:Q]` in the conclusion.
2. **Existence of arithmetic mass.** A proportional non-CM minimum still needs a lower bound for (W3.5), or equivalent excess in `(Q)`, for the prescribed point. The new theorem calculates the local cost; it supplies no density statement and no lower bound for the number of qualifying primes. It applies to a ground-field point and so isolates this issue without relying on conjugate ramification.
3. **Ramified local fields and primes two and three.** Equations (W3.1)–(W3.6) are proved only at good primes with `p>=5` unramified in the field. At a ramified prime the `p`-filtration and uniformizer filtration differ, and the logarithm may require a deeper starting neighborhood. The ramified quaternion algebra at two and three has no `M_2(Z_p)` identification. No unchanged extension is asserted.
4. **Boundary of independent review.** The new formal-logarithm/Smith-depth theorem and its corollaries passed independent paper review on the stated class. The local determinant audit is independent; the global theta comparison remains separate. Finite Python checks cannot certify that arithmetic comparison or provide a universal height theorem.

## 3. HUNCHES & UNEXPLORED BRIDGES

None. The proposed next step is the explicit unresolved mass inequality (W3.5), not an asserted new heuristic.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

**BARRIER [implication | independent_audit | class].** For the local class in section 1.1, deeper reductions cannot turn an ineligible first image `D_1>n^2/16` into an eligible one. Even when the first image is eligible, all levels after the first kernel plateau contribute at most the geometric tail in (W3.6). Thus an attempt to obtain unbounded mass at a fixed prime by varying annihilators through ever deeper levels fails on this class. This is an exact limitation of that attempted repair, not a counterexample to Lang–Silverman or to `(Q)`.

**QUALIFICATION.** A validated exponent calculation is not a validation of the global theta comparison. Likewise the older pending-input wording for all-CM is superseded by the later paper audit, without creating a universal or formalized result. No false all-CM theorem or counterexample to the stated ramified estimate is claimed here.

Coordinator erratum candidate: `W21-WALL3-DEPTH` | Infinite-depth QM annihilators as a source of unlimited extra mass | **BARRIER / QUALIFIED** | At good unramified `p>=5`, `D_k=D_1 p^(2 sum_i(k-a_i)_+)`, rank `s=1` or `2`; total depth tail after `a_1` is at most `1/((p-1)sqrt(D_1))`. Global mass existence and integral theta comparison remain separate gates. | This report, sections 1.1–1.4. Shared frontier and errata edits belong to the coordinator.

## 5. DO-NOT-REDO & KILL CRITERIA

- If the local field is ramified or `p` is two or three, do not use (W3.1) unchanged.
- If the first image exceeds the chosen cutoff, stop a search through deeper levels at that prime.
- If a rank-one local logarithm is assigned a ratio-`1/p^2` tail, reject it; the correct ratio is `1/p`.
- If a global height argument replaces the integral theta comparison by the local determinant lemma, reject that implication.
- If a ground-field point is fed into the `r>1` different argument, stop that application and test (W3.5) directly.
- Preserve the all-CM hypothesis and the later input-audit dependency when citing the existing class result. Do not award universal or Lean closure credit.

**Accounting.** `gate_c_delta = 0/6`; whole-file delta `0/41`; Gate D delta `0/6` and `0/41`. Research leverage is **MEDIUM**: the multilevel arithmetic interface becomes a finite first-reduction calculation, and the status audit prevents confusing the already-audited CM class with the open non-CM problem.

Digest convention: replace only the report's following 64-hex digest slot by 64 zeros before hashing its UTF-8 bytes; the verifier digest is literal. No inbox file is created by this lane.

```yaml
completion_record:
  proved: "[theorem|independent_audit|class] At every good unramified p>=5 with split QM action, D_k=D_1 p^(2 sum_i(k-a_i)_+), with one or two Smith depths; the infinite reciprocal-index sum has the exact tails (W3.2)-(W3.4). [implication|independent_audit|class] The local multilevel determinant and varying-left-ideal replacement are valid; the displayed ramified lower bound implies exponent 21, and preserves the original point field. [theorem|independent_audit|instance] The current all-CM source dependency is discharged by a later paper audit, on the all-geometric-factors-CM domain only. Exact controls pass 233 predicates, 25 local image models, and reject 5/5 mutations in normal and optimized mode."
  open_assumptions: "The global integral theta evaluation comparison; a lower bound for the first-image/kernel-depth mass (W3.5) for arbitrary nontorsion points; ramified local fields and primes two and three. No Lean certificate is claimed."
  hunches: "none"
  refuted: "Scoped barrier: arbitrarily many deeper levels at one good unramified prime cannot provide unlimited mass, and cannot cure an ineligible first reduction image. No counterexample to Lang-Silverman or the ramified theorem is claimed."
  do_not_redo: "Do not use split unramified logarithm formulas at ramified primes; do not replace a rank-one tail by a rank-two tail; do not substitute a local determinant argument for the global theta comparison; do not use r>1 ramification for a ground-field point; preserve all-CM scope and dependency history."
  gate_c_delta: "0/6; whole-file delta 0/41; Gate D delta 0/6 and 0/41"
  research_leverage: "MEDIUM — reduces the multilevel non-CM mass interface to first reduction indices and first kernel depths, with an explicit finite tail."
  audit_needed: "Dedicated global integral theta comparison audit; the new local theorem and its scalar consequences have passed independent paper review."
  next_attack: "Establish a lower bound for Z_0(n,V) in (W3.5) for one prescribed ground-field nontorsion point on a simple X6 fiber, with every prime and index cost charged."
  deliverables_sha256:
    report: "attacks/wave-21/progress_validation_wall3.md 479be93bd734a997da25efd79b03024e3a2f2d7740bf6f33af07aaacf56c6ee5"
    verifier: "attacks/checks/progress_validation_wall3_check.py 2010f4186eb51315c481927eecc958424d00520b01445b01268cfb6860e7fc8b"
    inbox: "none"
```
