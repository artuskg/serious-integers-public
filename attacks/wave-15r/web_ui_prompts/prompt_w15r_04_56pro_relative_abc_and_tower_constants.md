# W15R-04 · What forces the factorial shift and the two exponential layers?

**Lane D · P0 · 5.6 Pro**  
Research pin `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. Use the original *statements_only.tar* *(private archive)* attached to this session. SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 1. Rival hypotheses and predictions

Rival 1 proposes one three-pillar object for Diophantine size, arithmetic geometry and analytic cancellation. Rival 2 proposes a size-normalization or positivity theorem for Items 1–5 and separate mechanisms for Items 6–7 (absolute shtukas and the Stepanov proof). Record the following local predictions before computing. A verdict cuts only the realization whose mathematical prediction fails.

**Rival A — one arithmetic elimination budget.** A symmetric closure on $r+3$ letters, an 80-power cost and a genuinely quadratic determinant or pair count give $Q=((r+3)!)^{80}(n+2)$ and $H=Q^2$. Two successive independent height/exponent conversions then give $E=2^H$ and $C=2^E$. This predicts a specific square-producing map, the same $Q$ after setting $k=\mathbb Q$, and failure of the corresponding claimed intermediate bound after one letter or one exponentiation is removed. An example where the alleged required permutation or quadratic operation never arises cuts that derivation of Rival 1.

**Rival B — shared normalization with independently padded upper bounds.** The relative statement exposes a copied budget and the separate coset/pairing files expose an actual composition. This predicts identical `comparisonConstant` chains, a six-level sandwich for `constantZero`, and incompatible proof histories producing identical relative coefficients. A proof deriving the missing shift, 80 and both conversions from one independently specified geometric construction, together with a discriminator ruling out the alternate cost accounting, cuts the claim of non-identifiability within that class.

## 2. Exact mathematical bottleneck

**Archive-imposed.** In `RelativeAt` the relative field degree is $r$ and $n$ fixes the slope. The normalized discriminant of the upper field occurs inside the slope term, while $C$ multiplies the base-field term carrying exponent $E$. Setting the base field to $\mathbb Q$ removes the effect of $E$ in that base term. Check another base of absolute degree $>1$ before claiming to detect $E$. Read the source order of $C,E$. The symbol $H$ in `comparisonConstant` is a different intermediate.

**Self-imposed.** Specify a symmetric-closure model and a model with $r$ moving letters and three distinguished slots, of index $r!(r+1)(r+2)(r+3)$. Give the actual action, orbit, quotient or elimination inequality behind each. Compare one square with two independent costs (for example exponents 40 and 120). Symbolically identical costs have indistinguishable output on *all* $r,n$. Seek a geometric invariant, saturation example, or independently derived all-degree forecast that distinguishes the mechanisms. Test the $k=\mathbb Q$ fixed-degree receiver and the separate all-degree $80(d+1)$ formula. Certify $r=1,n=0$ and a nontrivial $r,n$ without constructing $2^{2^H}$.

For the other two files, define $T_0(x)=x$, $T_{j+1}(x)=2^{T_j(x)}$. Isolate $D(x)=\mathrm{comparisonConstant}(x^2,x,x)$ and justify $2^x<D(x)<2^{4096x^9}$ for $x\ge1$. With $v=1000k^8$, $S=T_3(v+4)$, $M=T_2(100000(2S D(20S^4)+1))$, the outer expression is $[10v((M+1)S+1)]^2$. Recover the established strict sandwich $T_6(v+4)<\mathrm{constantZero}(k)<T_6(v+5)$ for $k\ge1$. Identify the $3+1+2$ layers and which perturbations leave the envelope intact. The sandwich is a calibration. The new target is whether this composition forces any of the relative-abc coefficients. Require an actual typed map or an underdetermination certificate.

The starter reads the original attachment from its first argument or the current directory.

## 3. Pure-Mathematical Filter Rule

Cut a route only on a contradiction, an explicit counterexample, or a proved obstruction with stated hypotheses. Mathlib coverage, formalization time and unsuccessful searches carry no mathematical weight.

## 4. Executable Python 3.12 + SymPy starter

Author preflight ran this exact block in CPython 3.12.12 with SymPy 1.14.0 in 0.161 s including startup and imports (exit 0, 0 stderr bytes).

```python
import re
import sys
import tarfile
from sympy import factorial, simplify, symbols

with tarfile.open(sys.argv[1] if len(sys.argv) > 1 else "statements_only.tar") as arc:
    def read(name):
        return arc.extractfile("statements_only/" + name + ".lean").read().decode()
    abc = read("AbcInequalityRelative")
    cousins = [read(name) for name in ("EffectiveFaltingsCosets", "FueterPolyaConjecture")]
literal = "((r + 3).factorial ^ 160 * (n + 2) ^ 2)"
assert "(2 ^ 2 ^ " + literal + ") (2 ^ " + literal + ")" in abc
for name in ("constantSizeC", "comparisonConstant", "comparisonConstantDiagonal",
             "auxiliaryConstant", "constantM", "constantC", "constantH",
             "derivativeConstant", "constantZero"):
    pattern = rf"^def {name}\b.*?(?=\n\n)"
    blocks = [re.search(pattern, source, re.M | re.S).group() for source in cousins]
    assert blocks[0] == blocks[1]
F, n = symbols("F n", positive=True, integer=True)
assert simplify((F**80*(n+2))**2 - (F**40*(n+2))*(F**120*(n+2))) == 0
for r, slope in ((1, 0), (4, 3)):
    H = factorial(r+3)**160*(slope+2)**2
    assert H == (factorial(r)*(r+1)*(r+2)*(r+3))**160*(slope+2)**2
    print("r,n,bit length of H", r, slope, int(H).bit_length())

def diagonal(x):
    b = x*x
    e = 100*(b+1)*x*(10**4*b*b*(2*b)**b*x+1)
    ab = 4*x*(5+(b+2)*e+2*b)
    h = (3**(25+b)*e**(b+2))**(8*x*x)
    y = 7*x*h*b*e**3*ab**2
    return 100*b*x*e**3*ab*y**(2*b)+100

for x in (1, 2):
    value = diagonal(x)
    assert 2**x < value and value.bit_length() <= 4096*x**9
    print("x,bit length of D", x, value.bit_length())
```

## 5. Exact archive line citations

`AbcInequalityRelative.lean:14-18`, `AbcInequalityRelative.lean:25-36` and `AbcInequalityRelative.lean:43-57` fix the radical, coefficients and separate slopes. `AbcInequalityFields.lean:45-47`, `AbcInequalityFields.lean:57-58` and `AbcInequalityFields.lean:64-68` give the specialization controls. `EffectiveFaltingsCosets.lean:322-335` and `EffectiveFaltingsCosets.lean:341-355` match `FueterPolyaConjecture.lean:48-61` and `FueterPolyaConjecture.lean:67-81` through the definition of `constantZero`.

Citations are inclusive lines of the named TAR members under `statements_only/`. All 41/41 member payloads match Git at the research pin. Dispatch privacy scan returned 0 hits.

## 6. Decisive output contract

Give a source-to-formula table, two rival cost recurrences, a stagewise six-level certificate and a verdict on the origin of each of $+3,80,160,(n+2)^2,E,C$. Name the first inequality needing independent proof. The two factorizations in the starter falsify uniqueness from symbolic values alone. A new discriminating theorem must impose and justify extra structure before it can cut either geometric account.

Label each claim **PROVED** (quantified proof), **COMPUTED** (exact inputs and finite range), **REFUTED** (counterexample or obstruction) or **OPEN** (first missing implication). End with the surviving prediction, the cut, and the explicit falsifier.
