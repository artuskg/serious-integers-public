Integral presentations of mixed period domains and optimal intersections

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Use only the mathematical data in this message. Start with a finite free integral Lie lattice, its rational bracket, a rational weight element w whose adjoint satisfies A(A−1)(A−2)=0, and a rational subspace u of weight two. Write L_j for the weight-j subspace and B for the Killing form. Every x in L₀ with B(x,w)=0 acts trivially on L₂. For a real J in L₀ put U=ad(J). On L₀ require U³=−U and B(x,(1+2U²)x)<0 for each nonzero x with B(x,w)=0. On L₁ require 4U²=−1 and a single real linear functional χ with χ([v,Uv])>0 for every nonzero real v in L₁. On L₂ require U=0.

The mixed periods are (1+ad(s))(1+ad(v)+ad(v)²/2)(−iJ−w/2) for v of real weight one and s of complex weight two. Fix a connected component X of this set and an arithmetic subgroup Γ preserving the data. The orbit relation also permits translations from the complex span of u. A bracket-closed rational subspace V containing u gives a special set when X meets the complex span of V. The special set is the orbit hull of that intersection.

Zero loci of families of forms define closed sets. For an irreducible closed W the defect is the least dimension of a containing special set minus dim W. A W contained in V is optimal when every strictly larger irreducible closed W′ inside V has strictly greater defect. For an atypical component W of V∩T inside a special S, the inequality is dim V + dim T < dim W + dim S. The finiteness claims concern optimal subvarieties and finite coverings of atypical components. A quantitative presentation supplies a subgroup inside a specified congruence condition and a projective coordinate map from forms. Its cone avoids zero, the coordinates separate orbits in the stated subgroup, and polynomial equations over one algebraic parameter bound the cone and the complexity of optimal subvarieties.

Give a typed construction with explicit objects, change-of-presentation maps and composition, and a model with a nontrivial mixed part or a proved obstruction to your proposed model. Produce one special hull and one comparison of defects. Explain exactly which parts of an integral presentation are recoverable from the rational bracket and which require more data. Use the strict inequalities above when testing equal defects. If replacing orbit information by coordinate values, prove the direction of the required separation.

Freeze R=ℤ[2i] ⊂ S=ℤ[i] with i²=−1. Work out the induced map and dimensions of its image, kernel and cokernel in the three fibres at p=2,3,5. Compute the p-th power maps and the action of your construction on this morphism at each prime. Explain which structures you have added to turn the orders into inputs for your construction. In particular, multiplication in an order alone does not specify a mixed period. Test whether a change of integral basis or forgetting the inclusion changes a prediction.

Freeze two further mathematical predictions before receiving other information. Choose their subjects yourself. For each give the domains of all variables, the order of the quantifiers, a formula or sharp inequality on a test case, what is invariant under change of presentation, and a rival prediction that your test would separate. If the supplied data do not select a unique extension, exhibit two extensions and state precisely what each predicts.

Python 3.12 + SymPy starter

BEGIN PYTHON
from itertools import product
from sympy import Poly, Symbol
z = Symbol("z")
for p in (2,3,5):
    data = []
    for d in (4,1):
        f = Poly(z*z+d,z,modulus=p)
        F = (Poly(z,z,modulus=p)**p).rem(f)
        fixed = sum((Poly(a+b*z,z,modulus=p)**p-Poly(a+b*z,z,modulus=p)).rem(f).is_zero
                    for a,b in product(range(p),repeat=2))
        data.append((F.as_expr(),fixed))
    sizes = { (a,2*b%p) for a,b in product(range(p), repeat=2) }
    assert len(sizes) == (2 if p == 2 else p*p)
    print(p, data, len(sizes))
END PYTHON

Return the example, the comparison over the three primes and a prediction table. State the evidence for each mathematical verdict independently of the extrapolations.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
