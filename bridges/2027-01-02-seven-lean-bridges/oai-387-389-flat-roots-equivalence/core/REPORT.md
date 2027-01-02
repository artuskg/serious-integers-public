# Rational modular flats, OpenAI families 387 and 389

**Phase 2 · Goal B · O1**
**Proved both directions.** The [empty-kernel replay](REPLAY.log) passed on the locked bytes. The [environment audit](AUDIT.log) identifies the private converse and the public forward theorem by owner, declaration kind and exact stored type.

Write Eₙ for `EuclideanSpace ℝ (Fin n)`. The two propositions in [Frozen.lean](Frozen.lean#L18) are

- **A (387)**. For every natural n there is a rational tensor functional F on Eₙ with F.Modular and F.dist = dist.
- **B (389)**. For every natural n there is a rational price p on Eₙ satisfying the trivial-tariff metric law and respecting the modular comparison on every finite nonempty list of sites.

The private [converse](Proof.lean#L177) proves B → A. The public final declaration [frozenCore](Proof.lean#L623) proves A → B. Both use the hypothesis at the requested n, including n = 0. Both stored targets quantify over the two universal propositions. The private theorem is separately checked since the official entry point is the forward implication.

This is an **internal OpenAI 387 ↔ 389 substitution**. Each direction still needs its source root to obtain the other. [Frozen.adapter](Frozen.lean#L31) applies the forward implication to the 387 premise and feeds the resulting 389 premise to `euclideanHeight_of_rational`. All nine API instances remain hypotheses of `Frozen.Consumer`. The downstream module `HeightProofFinal` is present. The separate height bypass O2, which would exclude it, remains outside this result.

## Construction

The starting point was the proposed dictionary in an internal research report, §§3–5 and §7.1. The Lean proof specializes to ℚ and uses the following arguments.

### Converse first

1. [Lines 4–40](Proof.lean#L4) keep all rows of a full 387 box. The mixing axiom supplies fullness in 389. Factoring a kernel gives site gates with the source and target matrix indices exchanged.
2. [Lines 42–114](Proof.lean#L42) use the outer index N = n in `Supplies`. For cost d = −cn the chosen scalar is 2^⌊d⌋. Undoing this scaling gives the required dyadic denominator, and the small remainder has cost at most d by the floor inequality. Digital factors have bit cost zero. The upstream Boolean expansion consumes half the positive rate, leaving the other half for the number of terms. Clearing the supply denominator and rescaling the free coefficients gives `Modular` on full tests.
3. [Lines 116–209](Proof.lean#L116) evaluate each box with the given price. A single retraction onto the union of both supports and one fixed point reduces even empty supports to a finite nonempty site set. Ordinary restriction and modular supply each imply price monotonicity there. The two-summand price bound gives the functional addition bound. Padding the shared binary diagonal into the wire identifies the two distances. [The compilation checkpoint](work/converse.log) fixes the exact prefix through line 209 before the forward construction.

### Forward

1. [Lines 211–277](Proof.lean#L211) turn the product of local gates into a separable kernel. Boolean entries give a digital kernel. For a scalar s, choose a bounded dyadic approximation y using `Modular.exists_reduce`. If v approximates the demand t, then s·t − y·v = (s−y)·t + y·(t−v). Each error gets one bit of slack. Nonpositive denominator cost makes the lattice part integral, giving the required torus bound.
2. [Lines 278–391](Proof.lean#L278) rule out zero supply for nonzero demand by normalizing one entry to 1. A cost of −1 would put 1 within 1/2 of an even integer. For all n ≤ N, use exact Boolean rank when the full demand array fits the rate budget, including n = 0. Otherwise n is large enough for the soft rank estimate with precision proportional to N. The bounds work simultaneously for all n ≤ N. [Lines 393–403](Proof.lean#L393) clear the demand denominator and remove the scaling using triviality of the valuation.
3. [Lines 406–454](Proof.lean#L406) pad a sparse test to a rectangle of keys. Two representatives of one test restrict to each other, so either gives the same functional value. Pullback of the functional proves respect for comparisons along arbitrary finite site maps.
4. [Lines 455–601](Proof.lean#L455) establish the price laws. The soft maximum agrees with the functional's logarithmic sum by exponential coordinates at positive width and by the order characterization at nonpositive width. The block embedding accounts both for zeros within blocks and for all off-block zeros. The specified finite set of sites is retained when computing the direct-sum width.
5. [Lines 602–634](Proof.lean#L602) discard the shared tag to bound sums and use `WeakLaw.law_of_nonarch` at side zero. The wire identity gives the metric. Pulling the functional back to each finite nonempty subset and applying `Comparisons.realizes_of_finite` produces the required global price.

### Uniformity in the two power indices

The key quantifier in [uniformRank](Proof.lean#L324) is “eventually in N, for **every** n ≤ N”. Fix a desired term base c > 1 and radius base e > 0. Take ε = log₂ c, and choose nonnegative a, b and p so that 2⁻ᵃ ≤ e, each integral demand entry costs at most b bits and its index set has at most 2ᵖ elements. With the rounding constant M, set D = b + a + 1 and C = M + 2D.

For pn ≤ εN the entire demand index set at power n fits the budget. In the other case, apply the soft rate at precision C(p+1)/ε. Once N is large enough that εN covers p times the soft rate threshold, this case forces n above that threshold and gives precision at least CN. Rounding at DN costs gives the two bounds

- −DN + bn ≤ −aN − 1,
- M + DN − CN ≤ −aN − 1.

Their sum as errors costs at most −aN. Thus the term count is at most cᴺ and the torus radius at most eᴺ, independently of the rational scalar. The case split involves no division by p, so it also covers p = 0.

## Evidence and scope

The six staged files remain byte-identical to Gate 1 and read-only. The supplied `spec_aligned` verdict concerns the specification. Commit `449e01ddb9b68213ee55abce0642c8713f7b29b4` records the sealed specification check. The proof uses no result of that review as a premise.

| Input | Pin |
|---|---|
| Frozen SHA-256 | `54ead881ee978433dea07c79b5874175da663366310c273b59483d61f4db7218` |
| Proof SHA-256 | `bd630970bf3bb9e6be07a65b1992f83a9531477707ece8ec4805803d1fccdad4` |
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| openai-math | `a2bbc6fd79ca59f967fa6599169d1e688ca75185` |
| Official checker SHA-256 | `ed644ff7ebbf9c6dc2d4ab093051908e82512357822fb6785654487e2a7d59f7` |

The checker and card parser match project commit `9d4143254b96cfb797398f4b05eabd5c6cfb90ce`. The separate Gate 1 `lib2` cache was reused after comparing all 244 [source records](SOURCES.tsv) with the pinned Git blobs, checkout bytes, compilation input copies and build stamps. All 1,220 stamped outputs matched their hashes. The Mathlib revision agreed across the upstream manifest, cache pin and source checkout. No Lake build was run.

The most relevant upstream locations under `ext:openai-math@a2bbc6fd:lean/OAI/NumberTheory/` are

- `BirchSwinnertonDyer/BSD/Flat/` — `TF.lean:87–121`, `LiftDefs.lean:54–77`, `Gate.lean:170–173`, `Modular.lean:25–32`, `DirectSum.lean:192–211`.
- `Langlands/Tensor/` — `Flats.lean:14–16`, `Rules.lean:75–77`, `Modular/Boolean.lean:28–38,69–85,106–112`, `Modular/Round.lean:99–114`, `Modular/Rank.lean:81–113`, `Move.lean:44–63`, `Limit.lean:92–101,146–161`, `HeightProofFinal.lean:25–26,44–52`.

## Verification

[REPLAY.log](REPLAY.log#L1) is the unedited output of the official checker. Format 2 ran `leanchecker -v --fresh Proof` once, including Frozen and all transitive imports in the same empty kernel. The official negative control was rejected and the transcript ends in `REPLAY OK`. The checker’s own strict transcript reader also verified the lock and both source digests. The deliberate failed proof in `replay-mp77vonn/control/` is isolated from the successful replay.

The separate probe `work/env.lean.in` (kept in the private custody archive, not included in this package) read the official replay objects in two processes, importing exactly one root in each. [AUDIT.log lines 17–31](AUDIT.log#L17) record 14 Frozen constants and 52 Proof constants, including private and generated ones. No new axiom declarations, `sorry`, `admit` or dependencies outside the allowlist were found in the two checked modules. Each direction uses exactly `propext`, `Classical.choice` and `Quot.sound`. The proof environment also accepted `example : Frozen.Consumer := Frozen.adapter frozenCore`.

| Loaded root | Modules including root | OpenAI modules | EF.Closure | DimFinal | HeightProofFinal |
|---|---:|---:|---:|---:|---:|
| Frozen | 10,989 | 244 | 0 | 0 | 1 |
| Proof | 10,990 | 244 | 0 | 0 | 1 |

The sets of names differ only by `Proof`. Both OpenAI subsets equal the 244 names in the staged manifest. Neither endpoint declaration (`EF.rational` or `Dim.final_hasFlat`) was present. The [driver](work/audit.py) checks these inventories independently of the static [Gate 1 census](CONE.log).

### Converse controls

The named private theorem is `_private.Proof.0.converse`. Its checked expression for the type is the constant `Frozen.Converse` with no universe parameters and no outer binders. [The four negative tests](AUDIT.log#L32) each compiled a separate copy of the complete module with only that declaration changed. All retained the same final `frozenCore` and import inventory. Omitting the theorem failed the private-name count. Replacing the target by `True`, adding an unused `True` argument, and spelling out the definitionally equal implication each failed the stored-type check. Those expected diagnostics precede `AUDIT OK`.

### Reproduction

The original run was local. The [environment settings](work/bridge-env.sh) use the pinned Lean binaries, the separate OpenAI cache and the clean Mathlib cache. From a fresh copy of this folder with `ROOT` set to the project checkout, the commands are

```sh
. work/bridge-env.sh
python3 -B -u "$ROOT/tools/check_frozen_lean_core.py" --local-safe --mode bridge --lock "$LOCK" > REPLAY.log 2>&1
python3 -B -u work/local.py --local-safe audit > AUDIT.log 2>&1
python3 -B "$ROOT/tools/kg.py" check REPORT.md
```

The checker creates a fresh directory name on each run. Verify the original run's detached manifest (not included in this package; the package's own `SHA256SUMS` is at the bundle root) on the original folder with `shasum -a 256 -c SHA256SUMS` before reproducing the run elsewhere. The manifest covers every regular file except itself, including the checker directory, its deliberate negative control, the separate audit scripts and the compiled control copies. The card parser checks the report format. The Lean checks supply the mathematical evidence.
