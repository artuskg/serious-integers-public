# W15R-09 · Can a horizontal correspondence produce the Weil sign without base Frobenius?

**Lane C · P0 · 5.6 Pro**  
Research pin `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. Use the original *statements_only.tar* *(private archive)* attached to this session. SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 1. Rival hypotheses and predictions

Rival 1 proposes one three-pillar object for Diophantine size, arithmetic geometry and analytic cancellation. Rival 2 proposes a size-normalization or positivity theorem for Items 1–5 and separate mechanisms for Items 6–7 (absolute shtukas and the Stepanov proof). Record the following local predictions before computing. A verdict cuts only the realization whose mathematical prediction fails.

**Rival A — horizontal Stepanov positivity.** A correspondence or auxiliary section constructed independently of a base Frobenius endomorphism has an incidence number equal to the rational-point count. Its primitive part satisfies the Hodge-index sign and it predicts $|N_q-(q+1)|\le2\sqrt q$ for $q=5^r$ on the specified curve. Failure of the incidence identity cuts the particular horizontal carrier, even when its intersection form has the correct sign.

**Rival B — an independent global sign is needed.** Horizontal degrees or additive local counts alone cannot specify $N_q$. It predicts equal-bidegree correspondences with different diagonal intersections and a successful separate proof on the same curve from the positive character inner product $J\overline J=q$. A surviving horizontal output with both independently proved incidence and Hodge sign, using only the allowed input, cuts the claim that a different positivity mechanism is necessary for this example.

## 2. Exact mathematical bottleneck

**Archive-imposed.** The analytic file makes a zero-location assertion for number fields. The Artin file defines residue Frobenius at a number-field prime. It supplies neither a curve over a finite field nor a chosen endomorphism of such a curve. This probe calibrates a method against a classical theorem on one function field.

**Self-imposed.** Take $E/\mathbb F_5:y^2=x^3-x$, with $t=x$ giving the quadratic function field over $\mathbb F_5(t)$. Work over every constant extension $\mathbb F_q$, $q=5^r$. Ordinary finite-field arithmetic and character orthogonality are allowed. Do not assume the global $q$-power endomorphism, its graph, its characteristic polynomial, the Weil bound, or a trace theorem delivering the answer. Detect if a proposed equation $x^q-x=0$ together with its $y$ analogue or a lifted CM endomorphism reconstructs the prohibited graph. Such a step can be analyzed as a dependency, not counted as an independent construction.

On $E\times E$, subtract the two fibre components of a candidate correspondence $\Gamma$ to obtain $\Gamma_0$ orthogonal to the fibres. Form the orthogonal part of the diagonal as well. For bidegree $(1,q)$ and the correct self-intersection, seek $\Delta_0^2=-2$, $\Gamma_0^2=-2q$, $\Delta_0\cdot\Gamma_0=N_q-(q+1)$. Derive Cauchy–Schwarz on the negative subspace from Hodge index or Castelnuovo positivity and identify the exact source of each of the three equalities. Try an explicit correspondence from a tame cover/character projector, or a Stepanov section fixing multiplicity and pole degree. Check that zeros on actual points give a nonzero surviving section and quantify its contribution. As a negative control compare the graph of $[-1]$ and that of translation by $(0,0)$ in characteristic five. They have the same bidegree $(1,1)$ and self-intersection zero. Compute their fixed-point intersection numbers. This distinguishes the sign from the missing arithmetic incidence.

Independently derive the bound without base Frobenius by taking a quartic character $\eta$ and $\chi=\eta^2$, extended by zero. Substitute $u=x^2$ into $\sum_x\chi(x^3-x)$ and justify $N_q-q-1=J(\eta,\chi)+J(\bar\eta,\chi)$. Derive $J\bar J=q$ for each nontrivial product-character from additive orthogonality/Gauss sums, or exhibit a direct positive pairing on the character spaces. This is an all-$r$ benchmark. If it is the sole successful proof, give it full credit for Weil on this curve and identify the additional theorem needed to turn it into a horizontal Stepanov proof. Test a concrete horizontal map on the tame cover $v^4=u(1-u)^2$. Away from the branch set, put $x=v^2/(1-u)$ and $y=2v$ in characteristic five. Check the function-field inverse, extension to the smooth projective curves and the order-four character spaces. Determine whether this comparison supplies a Stepanov section or only the incidence and the Jacobi pairing.

## 3. Pure-Mathematical Filter Rule

Cut a route only on a contradiction, an explicit counterexample, or a proved obstruction with stated hypotheses. Mathlib coverage, formalization time and unsuccessful searches carry no mathematical weight.

## 4. Executable Python 3.12 + SymPy starter

Author preflight ran this exact block in CPython 3.12.12 with SymPy 1.14.0 in 0.157 s including startup and imports (exit 0, 0 stderr bytes).

```python
from sympy import I, conjugate, expand

def calibrate(q):
    # Integer encoding a+5b for a+b*z, z^2=2; b=0 on the prime field.
    def mul(x,y):
        a,b,c,d = x%5,x//5,y%5,y//5
        return (a*c+2*b*d)%5 + 5*((a*d+b*c)%5)
    def sub(x,y):
        return (x%5-y%5)%5 + 5*((x//5-y//5)%5)
    for g in range(1,q):
        logs, v = {}, 1
        while v not in logs:
            logs[v] = len(logs)
            v = mul(v,g)
        if len(logs) == q-1:
            break
    assert len(logs) == q-1
    eta = lambda u: I**logs[u] if u else 0
    chi = lambda u: (-1)**logs[u] if u else 0
    J = expand(sum(eta(u)*chi(sub(1,u)) for u in range(q)))
    N = 1 + sum(mul(y,y) == sub(mul(mul(x,x),x),x)
                for x in range(q) for y in range(q))
    assert expand(J*conjugate(J)) == q
    assert expand(J+conjugate(J)) == N-q-1
    assert (N-q-1)**2 <= 4*q
    return N,J

for q, expected in [(5,8),(25,32)]:
    N,J = calibrate(q)
    assert N == expected
    print(q, "points", N, "Jacobi sum", J, "squared error", (N-q-1)**2)
```

## 5. Exact archive line citations

`ExtendedRiemannHypothesis.lean:8-14` states the number-field endpoint of the calibration. `ArtinHolomorphy.lean:27-40` distinguishes the residue action, inertia invariants and the determinant at a prime. `ArtinHolomorphy.lean:42-51` specifies what analytic continuation requires there. The finite-field curve, ban on the base endomorphism and correspondence tests are experimental assumptions.

Citations are inclusive lines of the named TAR members under `statements_only/`. All 41/41 member payloads match Git at the research pin. Dispatch privacy scan returned 0 hits.

## 6. Decisive output contract

Return an exact $q=5,25$ check, an all-$r$ proof or explicit failed identity, and separate verdicts on Weil for $E$, the horizontal construction and any transfer to number fields. Identify the line where the sign enters and the line where rational points enter. The equal-bidegree control falsifies an incidence rule depending on degrees alone. A candidate with the wrong diagonal intersection or a construction equivalent to the forbidden graph fails this calibration.

Label each claim **PROVED** (quantified proof), **COMPUTED** (exact inputs and finite range), **REFUTED** (counterexample or obstruction) or **OPEN** (first missing implication). End with the surviving prediction, the cut, and the explicit falsifier.
