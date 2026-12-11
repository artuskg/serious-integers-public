# W15R-03 · Which induction steps can the Mordell constants identify?

**Lane D · P0 · 5.6 Pro**  
Research pin `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. Use the original *statements_only.tar* *(private archive)* attached to this session. SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 1. Rival hypotheses and predictions

Rival 1 proposes one three-pillar object for Diophantine size, arithmetic geometry and analytic cancellation. Rival 2 proposes a size-normalization or positivity theorem for Items 1–5 and separate mechanisms for Items 6–7 (absolute shtukas and the Stepanov proof). Record the following local predictions before computing. A verdict cuts only the realization whose mathematical prediction fails.

**Rival A — a common elimination induction.** The input size counts four coordinates per unit of complexity plus 21 fixed ones. A controlled Dickson bad sequence then adds three independent eliminations for positive genus. If the same genus surcharge governs both hierarchies, its signed increment must be positive in the fixed-level and iterated-jump outputs. A reversal of that sign cuts this one-counter implementation of Rival 1. Test a refined version on split versus irreducible degree-three marks in genus zero. It predicts that the extra depth pays for adjoining the roots and can be removed on split input. Rival B allows the same smaller bound in both cases. Require a typed simulation or an obstructing family in the nonsplit case to distinguish necessity from padding.

**Rival B — distinct upper envelopes for point counts, models and normalized heights.** The fixed Ackermann level rises from 16 to 19 in positive genus, but the divisor-forms jump depth falls from 24 to 23. The term $4s$ can be a uniform archimedean loss, independently of induction depth. This predicts witnesses with loss strictly below four per absolute degree and different advertised bounds for counting and model construction. A typed lower bound forcing the same steps and exact loss across these outputs cuts the slack explanation for that receiver.

## 2. Exact mathematical bottleneck

**Archive-imposed.** With $A_b=\operatorname{ack}(4b+21,b+5)$ and $J(G)(b)=G^{[G^{[99]}(b)]}(b)$, the archive uses $J^{[22]},J^{[23]},J^{[24]}$ on the seed $b\mapsto A_b$. The *other* levels 16 and 19 are first arguments of `ack` on $s+5$. The 16 in `UniformMordellCount.degreeBound` counts iterations of $J$. The sharp uniform count uses fixed level 11, and its conditional small-model witness uses level 18. Both effective Mordell files have explicit elementary coefficient-height bounds on their own domains. Keep levels, iterations, inputs, $\varepsilon$, genus cutoffs and affine losses in distinct columns.

**Self-imposed.** Specify two algorithms with named states, rank functions, starting sizes and a size-growth rule. In the first, use componentwise bad sequences on $\mathbb N^{4b+21}$ or comparable Noetherian ideals. In the second, separate elimination and analytic-transfer stages with slack. A strictly descending ideal chain needs the correct chain condition or an explicit ranking. Calculate how a single transition changes each bound. Prove or reject the proposed identification of one $J$ with one increase of Ackermann level in the normalization you use. Include the 99 and $b+5$. Explain what changing either does. Ordinal-class equivalence alone cannot recover a literal integer.

Use the positive-genus point/pair and genus-zero/positive-genus divisor-forms receivers as internal controls. For the loss test, a monic chart univalent on radius $1/16$ and normalized area at most one gives $|a\mu^m|^{2/m}\pi/256\le1$. Carry the logarithm and field degree into the receiver. Distinguish a sufficient loss from its minimum. Freeze any predicted fixed levels for count/model and the shape of both plane-height bounds before opening those member ranges. A retrospective fit is an identity check. Show whether two inequivalent derivations produce every printed *upper bound*, and specify an inequality or input family on which their stronger forecasts differ.

Run the starter with the original TAR as its first argument, or place the attachment in the current directory.

## 3. Pure-Mathematical Filter Rule

Cut a route only on a contradiction, an explicit counterexample, or a proved obstruction with stated hypotheses. Mathlib coverage, formalization time and unsuccessful searches carry no mathematical weight.

## 4. Executable Python 3.12 + SymPy starter

Author preflight ran this exact block in CPython 3.12.12 with SymPy 1.14.0 in 0.204 s including startup and imports (exit 0, 0 stderr bytes).

```python
import re
import sys
import tarfile
from pathlib import Path
from sympy import simplify, symbols

path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("statements_only.tar")
with tarfile.open(path) as tar:
    def source(name):
        return tar.extractfile("statements_only/" + name + ".lean").read().decode()
    sharp = source("SharpMordellConjecture")
    count, model = source("UniformMordellCount"), source("UniformMordellCountSharp")
    effective, effective_sharp = source("EffectiveMordell"), source("EffectiveMordellSharp")

assert "G^[G^[99] b] b" in sharp and "G^[G^[99] b] b" in count
seed = "ack (4 * b + 21) (b + 5)"
assert seed in sharp and "jump^[16] fun b => " + seed in count
depths = set(map(int, re.findall(r"nestedBound (\d+)", sharp)))
fixed = set(map(int, re.findall(r"ack (\d+) \(s \+ 5\)", sharp)))
assert depths == {22, 23, 24} and fixed == {16, 19}
branches = re.findall(r"DivisorFormsAt (0|g) n s .*?nestedBound (\d+) s \+ 4 \* s", sharp)
assert branches == [("0", "24"), ("g", "23")]
assert re.findall(r"ack (\d+) \([bg] \+ 5\)", model) == ["18", "11"]
assert "2 * 10 ^ 9 * d" in effective and "2 ^ 420" in effective_sharp
base, step = symbols("base step", positive=True, integer=True)
# Exact J for the toy growth map G(b)=b+step; exposes both iterates.
assert simplify(base + step*(base + 99*step) - ((1+step)*base + 99*step**2)) == 0
print("fixed levels", sorted(fixed), "jump depths", sorted(depths),
      "genus shifts", 19-16, int(branches[1][1])-int(branches[0][1]))
```

## 5. Exact archive line citations

`SharpMordellConjecture.lean:12-14`, `SharpMordellConjecture.lean:72-75` and `SharpMordellConjecture.lean:195-203` define the jump, point and marked receivers. `SharpMordellConjecture.lean:592-594` and `SharpMordellConjecture.lean:667-678` fix the two hierarchies and $4s$. `UniformMordellCount.lean:12-19` and `UniformMordellCount.lean:62-71` connect the iterated seed to point count. `UniformMordellCountSharp.lean:45-49` and `UniformMordellCountSharp.lean:101-114` distinguish count and conditional model. `EffectiveMordell.lean:47-52`, `EffectiveMordellSharp.lean:73-83` and `EffectiveMordellSharp.lean:100-111` give the elementary controls.

Citations are inclusive lines of the named TAR members under `statements_only/`. All 41/41 member payloads match Git at the research pin. Dispatch privacy scan returned 0 hits.

## 6. Decisive output contract

Return a five-file ledger, two executable or symbolic recurrence trees, their predictions and one proof, counterexample or independence argument per proposed shift. For each literal separate “occurs”, “sufficient”, “forced within this skeleton” and “historical origin identifiable”. A pair of inequivalent recurrences satisfying the same upper-bound ledger falsifies uniqueness from those inequalities. A failed one-counter model leaves multi-stage induction open.

Label each claim **PROVED** (quantified proof), **COMPUTED** (exact inputs and finite range), **REFUTED** (counterexample or obstruction) or **OPEN** (first missing implication). End with the surviving prediction, the cut, and the explicit falsifier.
