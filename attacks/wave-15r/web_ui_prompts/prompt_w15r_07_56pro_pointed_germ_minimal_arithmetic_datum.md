# W15R-07 · What must a pointed germ remember to recover a lattice and a trace?

**Lane A · P0 · 5.6 Pro**  
Research pin `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. Use the original *statements_only.tar* *(private archive)* attached to this session. SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 1. Rival hypotheses and predictions

Rival 1 proposes one three-pillar object for Diophantine size, arithmetic geometry and analytic cancellation. Rival 2 proposes a size-normalization or positivity theorem for Items 1–5 and separate mechanisms for Items 6–7 (absolute shtukas and the Stepanov proof). Record the following local predictions before computing. A verdict cuts only the realization whose mathematical prediction fails.

**Rival A — the filtered multiplication already carries both readouts.** For a smooth elliptic curve with rational origin, retain the $\mathbb Q$-algebra of functions regular off the origin with pole filtration, multiplication and its natural rational base. The first Weierstrass relation has weight six. This predicts a reconstruction of the pointed curve, the fieldwise log lattices and the trace at 5, with zero additional prime-labelled primitive. An isomorphism of the proposed data preserving all declared structure but changing either readout cuts that candidate for Rival 1.

**Rival B — genuinely separate arithmetic enrichment.** A bare completion, pole dimensions, and the single mod-5 Hasse scalar cannot distinguish these two curves. Both traces give residue 1. This predicts that any recipe factoring through those truncated data has identical outputs. In its stronger form B predicts a collision even after retaining the weight-six multiplication table, until integral reduction data are adjoined. Test that claim by reconstructing the pointed cubic over the specified base field. A formal group with its integral differential, or global multiplication, may separate the prime-5 traces. A functorial construction from the weaker common datum that also recovers the wild base-field lattice cuts the claimed need for an independent coefficient-ring enrichment on the stated category.

## 2. Exact mathematical bottleneck

**Archive-imposed.** `IsPointedCurve` supplies an actual subalgebra of Laurent series. `IsExpansion` tests all functions against the local ring. `IsIntegralForm` tests valuations restricting to the base field, and `IsDisc` imposes a finite pole-order window with full coefficient bounds. These outputs live on different data from a bare smooth formal completion. Fix $O$ at infinity and $t=-x/y$ on $E:y^2=x^3-2x$ and $E':y^2+y=x^3-x^2-10x-20$ (11a1). Use the minimal invariant differential for scalar comparisons and explain the transformation under change of parameter or differential.

**Self-imposed notion of minimality.** Order candidate functors by natural forgetful factorization on pointed elliptic curves over $\mathbb Q$ with good reduction at 5. Specify whether the target lattice is intrinsic or its scalar coordinates in a chosen differential. Compare (i) $\mathbb Q[[t]]$, (ii) the gap sequence and the associated graded, (iii) $L(iO)L(jO)\to L((i+j)O)$ for $i+j\le N$ up to filtered isomorphism, (iv) the full filtered algebra, and (v) a local integral formal group/differential. An isolated pair cannot prove absolute minimality in all conceivable categories. Seek a minimal $N$ in (iii), or prove that two enrichments are incomparable. If the full algebra is already in the input, justify whether the answer is **zero** added datum.

Construct or refute a common isomorphism through weight five, then form the first relation between $1,x,y,x^2,xy,x^3,y^2$ at weight six. Recover the marked projective curve, a minimal local equation and the valuation-domain test from the proposed datum. Use the already calibrated dyadic $5/4$ for $E$ and good reduction of 11a1 at 2 as a separation in the **base** lattices. Show that the reconstruction works after field extension. At 5 derive the signed trace by reduction and counting, or via differential coefficients $\omega=\sum c_n t^{n-1}dt$ and the two congruences $c_5\equiv a_5\bmod5$, $c_{25}-a_5c_5+5c_1\equiv0\bmod25$. Justify their hypotheses and invariance. Inserting a Frobenius element, characteristic polynomial or point count into the input invalidates the minimality experiment.

For the distinct unmarked disc heights use the same `HeightLe` normalization on both origins. A control for $E$ is a chart with negative global height (the established bracket is $[-0.929913,-0.768210]$ with rounded endpoints). For every elliptic chart the comparison bounds to check are $\mu^4 c_4,\mu^{12}\Delta$ integral at finite places and $|\mu|^4|c_4|\le495$ at infinity in the normalized Weierstrass parameter. Apply them to $c_4(E')=496,\Delta(E')=-11^5$ under finite extension to obtain a separating bound. Justify these estimates or state precisely where you used the supplied controls. The two traces alone imply no inequality of real heights.

## 3. Pure-Mathematical Filter Rule

Cut a route only on a contradiction, an explicit counterexample, or a proved obstruction with stated hypotheses. Mathlib coverage, formalization time and unsuccessful searches carry no mathematical weight.

## 4. Executable Python 3.12 + SymPy starter

Author preflight ran this exact block in CPython 3.12.12 with SymPy 1.14.0 in 0.158 s including startup and imports (exit 0, 0 stderr bytes).

```python
from sympy import discriminant, symbols

def coeff_pair(a2, a3, a4, a6):
    # w=-1/y; w=t^3+a2*t^2*w+(a3+a4*t)*w^2+a6*w^3, a1=0.
    w, sq, den, inv = ([0]*25 for _ in range(4))
    den[0] = inv[0] = 1
    for n in range(1, 25):
        sq[n] = sum(w[i]*w[n-i] for i in range(1,n)) % 25
        cube = sum(w[i]*sq[n-i] for i in range(1,n))
        w[n] = ((n == 3) + (a2*w[n-2] if n >= 2 else 0)
                + a3*sq[n] + a4*sq[n-1] + a6*cube) % 25
        den[n] = (-a2*(n == 2) - 2*(a3*w[n]+a4*w[n-1])-3*a6*sq[n]) % 25
        inv[n] = -sum(den[i]*inv[n-i] for i in range(1,n+1)) % 25
    return inv[4], inv[24]

x = symbols("x")
for coeffs, expected in [((0,0,-2,0), -4), ((-1,1,-10,-20), 1)]:
    a2,a3,a4,a6 = coeffs
    affine = sum((v*v+a3*v-u**3-a2*u*u-a4*u-a6) % 5 == 0
                 for u in range(5) for v in range(5))
    c5,c25 = coeff_pair(*coeffs)
    candidates = [a for a in range(-4,5) if (c5-a)%5 == 0]
    assert candidates == [-4,1]
    assert [a for a in candidates if (c25-a*c5+5)%25 == 0] == [expected]
    assert 5-affine == expected
    poly = 4*x**3+4*a2*x*x+4*a4*x+4*a6+a3*a3
    delta = discriminant(poly,x)/16
    c4 = (4*a2)**2-48*a4
    assert (c4,delta) == ((96,512) if expected == -4 else (496,-11**5))
    print("trace, differential coefficients mod 25, invariants", expected,(c5,c25),(c4,delta))
```

## 5. Exact archive line citations

`SharpMordellConjecture.lean:44-60` supplies the gap algebra, coefficient window and global height. `SharpMordellConjecture.lean:88-93` fixes the fieldwise integral lattice and `SharpMordellConjecture.lean:294-295` the whole-function expansion test. `SzpiroConjecture.lean:39-52` distinguishes integral local equations and discriminant orders. `ArtinHolomorphy.lean:27-40` specifies the residue Frobenius and local determinant independently of this proposed decoder.

Citations are inclusive lines of the named TAR members under `statements_only/`. All 41/41 member payloads match Git at the research pin. Dispatch privacy scan returned 0 hits.

## 6. Decisive output contract

Give the forgetful diagram, an isomorphism for each asserted indistinguishability, and reconstruction maps for both outputs. Include exact prime-5 counts, the first separating datum, a wild/good scalar decision and a disc-height separation with its normalization. Each proper forgetting claimed to destroy reconstruction needs a counterexample with equal retained data. If minimality holds only among truncations, name the class and its threshold. A collision at the claimed sufficient level falsifies its sufficiency.

Label each claim **PROVED** (quantified proof), **COMPUTED** (exact inputs and finite range), **REFUTED** (counterexample or obstruction) or **OPEN** (first missing implication). End with the surviving prediction, the cut, and the explicit falsifier.
