Finite arithmetic orders, Frobenius determinants and a zero estimate

For a finite Galois extension, let I be inertia at a prime and let A be the induced Frobenius on the inertia-fixed subspace of a complex representation. Its local polynomial is det(1−zA). In a residue extension of degree f the unramified operator becomes A^f. For each number field K, the analytic target is an entire Z_K agreeing with (s−1)ζ_K(s) for Re(s)>1, such that every zero in Re(s)>0 has Re(s)=1/2. Treat the zero condition as the target of a proposed proof.

The only clue is “it's also via stepanov, yes i love it, more weil-like ideas aren't quite there yet”.

Construct a mathematical object and a Stepanov-type auxiliary section from these inputs. Specify objects, arrows, scalar rings, local evaluation maps, restriction along field extensions and the integral condition on a section. Derive one invariant from the construction and calculate its behavior under composition. Write a dimension inequality ensuring a nonzero section, a multiplicity gain, and the global inequality that would produce a square-root error for the prime sum. State which of these you can prove without assuming the zero condition.

Freeze the following experiment before choosing any repair. Let R=ℤ[2i]⊂S=ℤ[i], i²=−1. For p=2,3,5 compute both special fibres, the induced map, its kernel and cokernel over the prime field, and the action of Frobenius. At each prime run your own invariant through both rings and through the map. Distinguish it from a bare index measurement and give one calculation that could falsify it. Fix the same convention for each arrow.

Present the experiment also in the integral basis (1,1+i) of S. Transport the operator and comparison map through the basis change. Give one mechanism by which your proposed invariant could lose the information needed for the zero estimate.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Python 3.12 + SymPy starter

BEGIN PYTHON
from sympy import Matrix, eye

def product(a,b,d,p):
    return ((a[0]*b[0]+d*a[1]*b[1])%p, (a[0]*b[1]+a[1]*b[0])%p)

def frob(d,p):
    v = (1,0)
    for _ in range(p):
        v = product(v,(0,1),d,p)
    return Matrix([[1,v[0]],[0,v[1]]])

incl = Matrix.diag(1,2)
for p in (2,3,5):
    r, s = frob(-4,p), frob(-1,p)
    assert (incl*r-s*incl).applyfunc(lambda n:n%p) == 0*eye(2)
    print(p, tuple(incl.applyfunc(lambda n:n%p)), tuple(r), tuple(s))
END PYTHON

Before any further example or feedback, freeze a blind prediction table. Give a formula for what your invariant will do on a square of finite field extensions, a second prediction about changing complex embeddings and a finite-order object, and a third prediction of your choice. State input, map, formula or quantifiers, what would contradict it, and what the given data leave underdetermined. The formulas should allow someone else to specialize to unseen fields and primes without choosing new parameters after the fact.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
