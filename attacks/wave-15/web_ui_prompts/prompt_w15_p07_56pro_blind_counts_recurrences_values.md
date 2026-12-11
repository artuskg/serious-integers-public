Field counts, recurrence zeros and polynomial images

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Use only the mathematical data in this message. Work independently of other answers. Give a single construction linking as many of the data as you can. When more than one construction fits, exhibit two with different predictions.

The first signature counts embedded degree-d number fields. For d≤g, counts with primes confined to the divisors of m and counts at fixed absolute discriminant D are bounded by C(g) times m or D to the power 1/(g+1). For discriminant ≤X the exponent is 1+1/(g+1). A lower bound a for the nonzero permutation indices changes it to 1/a+1/(g+1). Index means the degree minus the number of cycles on embeddings. For a number field of degree ≤g and 0<l≤g the size of its ideal class group killed by l is at most C(g)|D|^(1/(g+1)). In this version C(g) is six iterated powers of two starting at (g+2)^27. A second version allows degree and precision to vary separately, with five powers starting at 2^(7(d+4)^4)(g+1)^6 and degree argument (d+1)l in the torsion estimate.

The second signature starts from integer coefficients and an initial window of length N, shifts the window and appends its scalar product with the coefficients. It asks for an algorithm deciding whether any entry is zero and for a computable decomposition of the zero indices into finitely many exceptions and arithmetic progressions. With coefficients and initial entries bounded by M it bounds the first zero if one exists. One admissible eventual period depends on N alone and equals the factorial of (2 N!)^(N!+1). A separate assertion concerns simple recurrences with bounded coefficients and initial terms. Beyond an explicit threshold eventual nonnegativity persists, and testing an explicit initial segment suffices for global nonnegativity.

The third signature concerns rational bivariate polynomials evaluated on the signed integer lattice. For a bounded-below image the number of distinct rational values of absolute value at most X≥2 is at most C_f X/sqrt(log X). On an angular sector in the signed lattice a real polynomial bijection onto the nonnegative integers has total degree two. On the nonnegative lattice below a positive slope the same conclusion also forces a rational slope.

Use the fixed inclusion R=ℤ[u]/(u²+4) into S=ℤ[v]/(v²+1), u↦2v. Compute the integral inclusion, both trace forms, and the special-fibre algebras, maps, kernel, cokernel and Frobenius at p=2,3,5. At a split prime specify an ordering of factors and its image. Identify one observable preserved under a replacement of your object by a poorer one and one that can change.

Before any outside comparison, write exactly two labelled forecasts of additional mathematical statements, freely choosing their subject and variables. For each give quantifier order, input and output types, a formula or cutoff, a falsifiable small test, and a confidence judgment. Mark what follows logically from these data, what is an extrapolation, and which alternative formula also fits. A forecast can be precise while its truth remains open.

Python 3.12 + SymPy starter

BEGIN PYTHON
import sympy as s
x = s.symbols("x")
for p in (2,3,5):
    for d in (2,1):
        h = s.Poly(x*x+d*d,x,modulus=p)
        print(p,d,"roots", [a for a in range(p) if h.eval(a)%p==0],
              "Frobenius of generator", (s.Poly(x,x,modulus=p)**p % h).as_expr())
step = s.Matrix([[0,1],[-1,0]])
assert step**4 == s.eye(2) and step**2 == -s.eye(2)
print("zero indices before 10", [i for i in range(10) if (step**i)[0,0]==0])
print("sample bounded-below image", sorted({a*a+b*b for a in range(-3,4) for b in range(-3,4)}))
END PYTHON

Present the two forecasts as a frozen table followed by the derivation and explicit computations. Use only the given signatures and inclusion as evidence for the predictions.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
