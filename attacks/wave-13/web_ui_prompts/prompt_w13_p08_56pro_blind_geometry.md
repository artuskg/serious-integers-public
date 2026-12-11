Stable top forms, period domains and an integral modification

Let B be an abelian variety of dimension g over a number field L. A top-form presentation consists of a finitely generated L-algebra inside L(B) with that fraction field, a transcendence basis t₁,…,t_g in the algebra, and a nonzero coefficient b. It represents b dt₁∧…∧dt_g. Under each complex embedding the squared norm is the integral over ℂᵍ of the sum of |b|² over the points above the coordinate values. Require this integral to be positive and finite. Finite-place lattices consist of multipliers making the form regular on the chosen model. One seeks a stable degree compatible with passing to extensions with semiabelian reduction.

For a mixed Shimura datum take a rational Lie algebra with integral lattice, a distinguished unipotent subspace, an arithmetic group, and a period domain. Rational bracket-stable subspaces containing the unipotent subspace cut out subdomains. Saturate these under period equivalence to obtain special loci. The defect uses the dimension of a least special hull minus the dimension of the subvariety, whenever that hull exists. The unlikely-intersection problem concerns the optimal subvarieties for this defect, including finiteness and bounds relative to a presentation.

The only clue is “6. plausible candidate notion of absolute shtuki (Scholze & collaborators were there first)”.

Give the base, objects, arrows and fibres of one typed candidate, along with its section or modification maps at two distinct primes and their composition. Explain how the top-form lattice and period-equivalence data are recovered. Construct a numerical or line-valued invariant, derive its transformation under a change of frame or finite extension, and calculate it in a concrete example. Specify the comparison needed to make it independent of the chosen models. If the inputs admit inequivalent candidates, exhibit two with different outputs on the same test.

Freeze R=ℤ[2i]⊂S=ℤ[i], i²=−1. Compute both characteristic-p fibres, the map between them, its kernel and cokernel, and its effect on your invariant at p=2,3,5. Explain the calculation at the nonsmooth fibre. Show what still commutes for modifications supported at 3 and 5 when the base is the smaller order.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Python 3.12 + SymPy starter

BEGIN PYTHON
from sympy import Matrix, Poly, symbols

t = symbols("t")
inclusion = Matrix.diag(1,2)
gram_s = Matrix.diag(2,-2)
gram_r = inclusion.T*gram_s*inclusion
assert (gram_r.det(),gram_s.det()) == (-16,-4)
for p in (2,3,5):
    fibres = []
    for n in (4,1):
        factors = Poly(t*t+n,t,modulus=p).factor_list()[1]
        fibres.append([(f.degree(),e) for f,e in factors])
    rank = 1 + int(2%p != 0)
    print(p, fibres, rank, 2-rank, gram_r.det()%p, gram_s.det()%p)
END PYTHON

Before any further example or feedback, freeze a blind prediction table. Give independently testable predictions for a one-parameter degeneration, a marked fibre in a varying family, and a local coordinate expression in dimension greater than one. In each row supply the input, the formula or quantifier order your object predicts, evidence for it, and a falsifier. If a numerical coefficient or construction cannot be deduced, say what data would determine it.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
