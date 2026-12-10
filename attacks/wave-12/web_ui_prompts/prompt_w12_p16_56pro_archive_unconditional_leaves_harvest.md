# W12-P16 · Harvest unconditional leaves across the 31 generating components

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Audit all 41 archive endpoints and every one of the 31 generating components in the
specified working graph. Seek unconditional mathematical leaves, irredundant equivalent
clause sets and precisely formulated Lean 4.34.1 targets. Return mathematics and Python only.

## Reconstruct the denominator

`attacks/wave-11/astra_w11_full_hindsight_rereview.md:122–135` distinguishes four graphs.
The registered mathematical graph with R1–R9 and the two joint rules has 40 ordinary SCCs
and 32 generators. Adjoining W11-01, EffectiveSubspace → FueterPolyaExplicit, gives 31
generators and the same 40 ordinary SCCs. Omitting the geometric R8/R9 gives 41 ordinary
SCCs; R2 and R5 still reach their targets. Label the graph used for every count.
The W11-01 module exists at the pin; the independent review status cited in
`attacks/wave-11/fable_w11_full_hindsight_rereview.md:247–260` is a separate question.
Use the 31-generator working graph for coverage. Preserve the exact premises of both joint rules.

## Coverage roster, with archive endpoint lines

Each name below is a member basename; the number locates its Statement declaration.
- `AbcInequalityRationals.lean:46`, `AbcInequalityRelative.lean:67`, `ArtinHolomorphy.lean:57`.
- `BogomolovMiyaokaYau.lean:320`, `BombieriLangConjecture.lean:223`, `BombieriLangHeights.lean:424`.
- `ClassGroupsAndFields.lean:137`, `EffectiveFaltingsCosets.lean:428`, `EffectiveMordell.lean:106`.
- `EffectiveMordellSharp.lean:121`, `EffectiveRoth.lean:24`, `EffectiveShafarevich.lean:99`.
- `EffectiveSubspace.lean:72`, `ErdosSzemeredi.lean:60`, `ExtendedRiemannHypothesis.lean:8`.
- `FourTermEquation.lean:34`, `FueterPolyaConjecture.lean:279`, `HeightConjecture.lean:303`.
- `LangSilvermanConjecture.lean:376`, `PolynomialValues.lean:53`, `SerreUniformityQuestion.lean:105`.
- `ShafarevichVarieties.lean:240`, `SharpMordellConjecture.lean:782`, `SkolemPositivity.lean:201`.
- `SkolemProblem.lean:172`, `TorsionConjecture.lean:85`, `UniformBombieriLang.lean:99`.
- `UniformMordellCountSharp.lean:113`, `VojtaConjecture.lean:384`, `ZilberPinkConjecture.lean:310`.
- `ZilberPinkHeights.lean:392`. EffectiveMordell represents the cycle with `MordellPlaneCurves.lean:67`.
Read the ten further endpoint declarations reached by these representatives, including the
other member of the cycle. Check the leaf map against each actual outer conjunction.
A row with no unconditional leaf is informative if it names the remaining mathematical content.

## Reachability starter

```python
unary = [("AbcInequalityRelative","AbcInequalityFields"), ("EffectiveMordell","MordellPlaneCurves"),
         ("SzpiroConjectureSharp","SzpiroConjecture"), ("EffectiveFaltingsCosets","EffectiveFaltings"),
         ("UniformMordellCountSharp","UniformMordellCount"), ("ArtinHolomorphy","DedekindConjecture"),
         ("EffectiveSubspace","EffectiveRidout"), ("MordellPlaneCurves","EffectiveMordell"),
         ("UniformBombieriLang","UniformMordellCount"), ("EffectiveSubspace","FueterPolyaExplicit")]
joint = [(("BombieriLangHeights","BombieriLangConjecture"),"BombieriLangHypersurface"),
         (("AbcInequalityFields","AbcInequalityRationals"),"SzpiroConjectureSharp")]
def closure(seed):
    reached = set(seed)
    while True:
        new = {b for a,b in unary if a in reached}
        new.update(b for args,b in joint if set(args) <= reached)
        if new <= reached:
            return reached
        reached |= new
assert "SzpiroConjectureSharp" not in closure(["AbcInequalityRelative"])
assert "SzpiroConjecture" in closure(["AbcInequalityRelative","AbcInequalityRationals"])
assert closure(["EffectiveSubspace"]) == {"EffectiveSubspace","EffectiveRidout","FueterPolyaExplicit"}
seeds = set("""AbcInequalityRationals AbcInequalityRelative ArtinHolomorphy BogomolovMiyaokaYau
BombieriLangConjecture BombieriLangHeights ClassGroupsAndFields EffectiveFaltingsCosets
EffectiveMordell EffectiveMordellSharp EffectiveRoth EffectiveShafarevich EffectiveSubspace
ErdosSzemeredi ExtendedRiemannHypothesis FourTermEquation FueterPolyaConjecture HeightConjecture
LangSilvermanConjecture PolynomialValues SerreUniformityQuestion ShafarevichVarieties
SharpMordellConjecture SkolemPositivity SkolemProblem TorsionConjecture UniformBombieriLang
UniformMordellCountSharp VojtaConjecture ZilberPinkConjecture ZilberPinkHeights""".split())
all_files = closure(seeds)
assert len(seeds) == 31 and len(all_files) == 41
assert all(closure(seeds-{s}) != all_files for s in seeds)
```

Check all 41 stems, compute SCCs from unary edges, then close under **all** premises of
each joint edge. Drop each proposed generator in turn and find an actual lost endpoint.
Report separately unconditional leaf savings, internal implication savings and whole-file savings.

## Proof work with falsification controls

Start with the existing 10→3 example. `ClassGroupsAndFields.lean:53–80` and
`ClassGroupsAndFields.lean:104–138` use two different envelopes. Keep UnramifiedOutsideWith,
MalleUpperWith and ClassGroupTorsionWith under the five-exponential function; the torsion
input shifts its first size argument to (d+1)l. Prove the need for each comparison used.
The existing iff is in `attacks/lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean:196–207`.
Credit it as an existing reduction. Test at least one new equivalence with different constants.
In the sharp root examine SplittingProperties, FiniteBad and PsiFibre using their exact
scheme quantifiers; other lanes study their heights. In the BMY file distinguish a single
GlobalModel witness from universal SectionIdentities, DegreeIdentities and NodeIdentities.
For LogFormsAreDivisorial track unit-off-boundary witnesses and the nonzero determinant.
Scan the remaining components for monotonicity, duplicated thresholds, empty branches,
elementary witnesses, implicit finiteness and local-to-global assertions in disguise.
A conclusion derived from the archive's own placeholder does not establish an unconditional leaf.
For each suggested collapse try a witness with a zero coordinate, a smallest degree, a bad
prime, a changed constant or a one-premise-only hyperedge, whichever attacks its weakest step.
Give the shortest complete paper proof of every promoted leaf, with all nontrivial inputs.
For a formally clean target specify the exact archive proposition and necessary standard
lemmas in prose, a positive test and a near-miss; distinguish identified targets from compiled ones.
R8 and R9 remain paused for Riemann–Roch formalization; do not use that pause to reject mathematics.

Return the 31-row roster, a ten-endpoint destination crosswalk, proof or counterexample for
each proposed new reduction, and the generator count after admitting only the justified edges.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
