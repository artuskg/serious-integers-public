# W14-P05 · Transfer an oriented Frobenius test to two new icosahedral fields

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Use $X^4-X-1$ as the solvable $S_4$ quartic control. A transitive quintic cannot have group $S_4$ and $S_4$ itself is solvable. Use the following actual nonsolvable cases, in increasing coefficient order in the starter. The lightest listed mixed-signature $5T4$ field has polynomial $X^5-X^4+2X^2-2X+2$, signature $(1,2)$ and field discriminant $18496=136^2$. The lightest listed totally real case has polynomial $X^5-11X^3-5X^2+18X+9$, signature $(5,0)$ and field discriminant $3104644=1762^2$. The second polynomial discriminant has an extra index-square factor 36. These are the first records of the respective degree-five group-4 discriminant-ordered catalogue queries. Prove any stronger global minimality claim or state the coverage bound for the tables you cite. [Mixed field](https://www.lmfdb.org/NumberField/5.1.18496.1) · [Real field](https://www.lmfdb.org/NumberField/5.5.3104644.1)

1. Compute irreducibility, group, real signature, integral basis/index and ramification, separating ramification from index primes. At good primes through 101 give cycle type, inertia-invariant determinant and oriented class for every 5-cycle, with an ordered reference root tuple and a recorded square root of the polynomial discriminant. At a prime of each signature where a 5-cycle occurs, lift the Frobenius algebra to mod $p^2$, verify its order and the signed Vandermonde on its orbit. Changing the orientation must exchange both labels. At a ramified prime build the inertia-invariant factor separately. The archive asks for an actual lift acting by residue Frobenius and a determinant on invariants. See `ArtinHolomorphy.lean:27-40` and `ArtinHolomorphy.lean:42-54`.
2. On $S_4$ compare the standard and sign-twisted standard characters on the five classes; find which factorizations distinguish them. On $A_5$ compare the conjugate degree-three characters, their symmetric and exterior squares, and the effect of permuting $5A,5B$. Contrast the number-field Artin eigenvalues (roots of unity at unramified primes) with the function-field weight-one control at 11. There, the genuine polynomials are $1\pm\sqrt5\,T+11T^2$; twisting by $Q_m/Q'_m$ and its inverse with $Q_m=1-11^m\varphi T^{2m}+11^{2m}T^{4m}$, $\varphi=(1+\sqrt5)/2$, changes the self/mixed tensor multiplicity at eigenvalue 11 from $(2,0)$ to $(2+8m,-8m)$. This result and the mod-$p^2$ oriented control on the totally real quintic of discriminant $41959^2$ are inputs. Determine the correct tensor eigenvalue and multiplicities for **your** number fields, and which test sees virtual negative multiplicity or global label reversal.
3. Construct two explicitly different prime/class assignments agreeing on a stated set of invariants. If claiming a Stepanov separator, exhibit the auxiliary function, its Frobenius-compatible vanishing, independent jet constraints, dimension/degree bound and the resulting signed prime or prime-power estimate. Otherwise give a symmetry proof against a specified set of local tests and identify the extra cross-prime reciprocity datum needed. The literal Artin target is an entire continuation agreeing with the Euler product on $\Re(s)>1$; a finite orientation calculation can settle the local identification alone.

## Python 3.12 + SymPy starter

```python
from math import isqrt
from sympy import Poly, Symbol, ZZ, discriminant, invert, oo
x = Symbol("x")
cases = [(x**4-x-1,24,2,-283,1),
         (x**5-x**4+2*x**2-2*x+2,60,1,18496,1),
         (x**5-11*x**3-5*x**2+18*x+9,60,5,3104644,6)]
for f, order, reals, field_disc, index in cases:
    p = Poly(f,x)
    G, even = p.galois_group()
    assert p.is_irreducible and G.order() == order and even == (order==60)
    assert p.count_roots(-oo,oo) == reals and discriminant(f,x) == field_disc*index**2
    h = Poly(f,x,modulus=5)
    print(order, reals, field_disc, [v.degree() for v,k in h.factor_list()[1]])

# Lift the p=5 Frobenius in the unramified power basis; use orbit order for the sign.
def oriented_lift(f, p):
    h = Poly(f,x,domain=ZZ)
    def red(poly, modulus):
        v = poly.rem(h)
        return Poly.from_dict({m:int(c)%modulus for m,c in v.terms()},(x,),domain=ZZ)
    X = Poly(x,x,domain=ZZ)
    u = red(X**p,p)
    err = red(h.compose(u),p*p)
    assert all(c%p==0 for c in err.all_coeffs())
    err = err.exquo_ground(p).set_modulus(p)
    derivative = red(h.diff().compose(u),p).set_modulus(p)
    corr = (-err*invert(derivative,h.set_modulus(p))).rem(h.set_modulus(p)).set_domain(ZZ)
    w = red(u+p*corr,p*p)
    assert red(h.compose(w),p*p).is_zero
    orbit = [X]
    for _ in range(5):
        orbit.append(red(orbit[-1].compose(w),p*p))
    assert orbit[-1] == X and len({q.as_expr() for q in orbit[:5]})==5
    V = Poly(1,x,domain=ZZ)
    for j in range(5):
        for k in range(j):
            V = red(V*(orbit[j]-orbit[k]),p*p)
    assert V.degree()==0
    root = isqrt(int(h.discriminant()))
    signs = [z for z in (1,-1) if (int(V.TC())-z*root)%(p*p)==0]
    assert len(signs)==1
    return int(V.TC()),signs[0]

outcomes = [oriented_lift(f,5) for f, *_ in cases[1:]]
assert outcomes == [(14,-1),(22,1)]
print("V modulo 25, sign relative to positive polynomial square root",outcomes)
```

Return the two new oriented prime tables, the solvable negative control, a tensor comparison and a separate verdict on the proposed local-to-global argument. Distinguish effectivity, orientation and holomorphy.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
