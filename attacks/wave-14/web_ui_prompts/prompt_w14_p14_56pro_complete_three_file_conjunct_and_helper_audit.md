# W14-P14 · Which individual height assertions have unconditional proofs?

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Audit every sub-conjunct and every helper proposition, including those never reached from the endpoint, in these three complete sources: `BombieriLangHeights.lean:1-428`, `HeightConjecture.lean:1-312` and `ZilberPinkHeights.lean:1-397`. The task is a line-indexed proof inventory at Lean/Mathlib 4.34.1. A representative sample does not establish coverage. The attached files include admitted lowercase `statement` declarations; exclude these as premises. Module 82 already proves the **literal** `LogFormsAreDivisorial` unconditionally by comparing local log Jacobians with a divisorial valuation and bounding sums in its ring. It is the positive control. `BombieriLangHeights.lean:91-105`, `BombieriLangHeights.lean:156-165` and `BombieriLangHeights.lean:412-424`.

1. Inventory every declaration and Prop-valued structure field by namespace and starting line, including anonymous instances, local predicates and definitions with multiline result types. Traverse nested `∧`, `↔`, `∀`, `∃`, implications and disjunctions. Number paths from the enclosing proposition and retain binders, polarity, and shared witnesses. Do not extract the conjunct under an existential with a different choice of witness for each property. For data-only definitions record their use or mark them data-only. The starter's 66/47/79 lexical declarations are a coverage checksum; they include data/types and do not count proof obligations. Supply the second pass that associates structure fields, nested propositions and aliases with that inventory.
2. At the top level there are ten named leaves in the Bombieri–Lang file after opening its three wrappers (two with forms, seven from equations, one algorithm), five in the abelian-height file and three in the Shimura-height file. Expand them further. In particular address `HeightConjecture.lean:217-236` and `HeightConjecture.lean:279-308` (GLB, uniform estimates, one model or all regular forms). In `ZilberPinkHeights.lean:278-294`, `ZilberPinkHeights.lean:304-323` and `ZilberPinkHeights.lean:360-393` distinguish model existence, orbit separation, field/equation complexity and optimal-subvariety counting. Give separate verdicts for tautological projections, unconditional identities, conditional implications between leaves and actual full leaves. An earlier paper reduction uses stable-height data to compare Néron bounds; test every quantifier before treating a consequence as unconditional.
3. Try three concrete extractions. Show scalar covariance of `smoothMultipliers` from `RegularOn` and the archimedean rescaling from the fibre sum; decide how much of `DegreeBelow` this yields without stable reduction. From a bound on natural cardinality try to recover finiteness and identify the infinite-set convention before claiming an equivalence. For the mixed projective cone, try monotonicity of `SizeAtMost` and propagation of a *fixed* algebraic parameter and the same witnesses through a larger budget. Cite `HeightConjecture.lean:30-35`, `HeightConjecture.lean:153-162`, `HeightConjecture.lean:189-205` and `ZilberPinkHeights.lean:350-381`. Include a nonvacuous example and a hypothesis-deletion control for each accepted extraction.
4. For each new unconditional result give the exact Lean declaration and a complete term if you claim formal closure, including transitive axiom status and replay evidence when available. Give algebraic proof outlines for the other credible new leaves, with precise missing mathematical lemmas. Use zero `sorry`, `admit` or new axioms in submitted proofs. Distinguish an exhaustive disposition of source predicates from a proof that no other theorem could ever be derived.

## Python 3.12 + SymPy starter

```python
import re, sys, tarfile
from hashlib import sha256
from sympy import Rational
inventory = {
    "BombieriLangHeights": (428,66,"4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d"),
    "HeightConjecture": (312,47,"0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1"),
    "ZilberPinkHeights": (397,79,"0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66")}
decl = re.compile(r"^(?:(?:noncomputable|protected|private)\s+)*(def|abbrev|structure|class|theorem|lemma|instance)\b")
if len(sys.argv)>1:
    with tarfile.open(sys.argv[1]) as archive:
        for name,(length,count,digest) in inventory.items():
            raw = archive.extractfile("statements_only/"+name+".lean").read()
            lines = raw.decode().splitlines()
            found = [(j,l.strip()) for j,l in enumerate(lines,1) if decl.match(l)]
            assert (len(lines),len(found),sha256(raw).hexdigest()) == (length,count,digest)
            print(name, [j for j,_ in found])
for a in (Rational(2,3),Rational(-5,7)):
    # Fractional-ideal norm and the archimedean factor in dimension one over Q.
    assert (1/abs(a))**2 * (a*a) == 1
print("lexical declarations",sum(v[1] for v in inventory.values()),"top-level leaves",10+5+3)
```

Return the complete line-indexed inventory, a proof table with nested paths, and the best new fully typed result. Cite a line range for every mathematical claim about a source and list any unclassified item explicitly.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
