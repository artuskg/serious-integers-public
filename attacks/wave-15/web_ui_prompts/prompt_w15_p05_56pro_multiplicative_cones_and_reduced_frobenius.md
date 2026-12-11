# W15-P05 · One functor recording both an integral defect and the special-fibre Frobenius

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

On the category of finite free commutative ℤ-algebras and unital maps, start with two injective generically invertible arrows. The Gaussian arrow is R=ℤ[u]/(u²+4) → S=ℤ[v]/(v²+1), u↦2v. The split arrow is R′=ℤ[t]/(t²−2t) → S′=ℤ[w]/(w²−w), t↦2w. Both matrices in power bases are diag(1,2). At 2 the Gaussian arrow kills a source nilpotent and the target still has one. The split target is reduced with two geometric points. The audited reduced-point Frobenius determinant gives relative factors 1 and 1−z at 2 (target over source). The integral determinant cone has length 1 and contributes log 2 in both. The Gaussian trace discriminants are −16 and −4. These contrasting answers are inputs. A new result must recover and relate them by natural maps.

Construct one explicit functor and invariant of its arrows. Specify its objects, multiplication, maps, equivalences, traces, reduction and variance. A candidate is the map of finite locally free algebras as a filtered diagram with its derived special fibre and the map to reduced geometric points. Construct the integral determinant from a specified complex and the special-fibre invariant from that same diagram. Prove a nontrivial compatibility, e.g. exact base change, a composition triangle with inertia/Frobenius, and the index-square discriminant identity where the generic trace is nondegenerate. Explain the information that the bare two-term complex of ℤ-modules forgets about multiplication. Test invariance under change of integral bases and show which part survives if the generic fibre is not étale. Extend to finite ℤ-algebras with torsion or state the precise obstruction to determinant or perfectness for the chosen object.

Compute both maps at 2,3,5, including the nilradicals, maps on them, reduced Frobenius cycles, kernel/cokernel, the derived Tor term, trace lattices, and both determinant factors. Over O=ℤ[i] and O=ℤ×ℤ use the square of orders ℤ+6O ⊂ ℤ+2O, ℤ+3O ⊂ O. Compute the two compositions at 2 and 3, and distinguish commutation, transversality and cancellation. Test a repeated-prime step as a control.

Give an explicit Stepanov-style interpolation problem using your invariant, a degree or codimension bound and a signed prime sum with its main term. Show which length, sign, or Frobenius label survives in the evaluation map. A square-root assertion needs a proved O(√x) bound with its logarithmic factors, range and hypotheses, or a precise obstruction to deriving it from the local data alone. The archive analytic target regularizes each Dedekind zeta function and constrains its zeros. The Artin inputs require inertia-invariant local determinants and an entire product. Read ExtendedRiemannHypothesis.lean:8-12 and ArtinHolomorphy.lean:27-51.

## Python 3.12 + SymPy starter

```python
import sympy as s
v = s.symbols("v")
for b, c in [(0, 1), (-1, 0)]:
    # v^2 + b*v + c = 0; the basis of the suborder is (1,d*v).
    traces = []
    for d in [1, 2, 3, 6]:
        gram = s.Matrix([[2, -b*d], [-b*d, (b*b-2*c)*d*d]])
        traces.append(gram.det())
    assert traces == [(b*b-4*c)*d*d for d in [1,2,3,6]]
    for p in [2,3,5]:
        rows = []
        for d in [2,1]:
            f = s.Poly(v*v+d*b*v+d*d*c, v, modulus=p)
            rows.append([(h.degree(),e) for h,e in f.factor_list()[1]])
        print("generic discriminant, prime, fibre factors", traces[0], p, rows)
    assert s.diag(1,2)*s.diag(1,3) == s.diag(1,6)
    assert traces[1] == 4*traces[0] and traces[3] == 9*traces[1]
    print("trace determinants along the square", traces)
```

Give the formulas for both arrows and the commuting square in a common table. Include either a proved coupling between the outputs or an explicit pair showing why a proposed compression cannot retain both. Report the prime estimate independently of these finite identities.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
