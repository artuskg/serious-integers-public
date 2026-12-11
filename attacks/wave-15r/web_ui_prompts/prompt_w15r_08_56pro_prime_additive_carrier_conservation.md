# W15R-08 · Does prime additivity imply conservation on the surviving determinant?

**Lane C · P0 · 5.6 Pro**  
Research pin `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. Use the original *statements_only.tar* *(private archive)* attached to this session. SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 1. Rival hypotheses and predictions

Rival 1 proposes one three-pillar object for Diophantine size, arithmetic geometry and analytic cancellation. Rival 2 proposes a size-normalization or positivity theorem for Items 1–5 and separate mechanisms for Items 6–7 (absolute shtukas and the Stepanov proof). Record the following local predictions before computing. A verdict cuts only the realization whose mathematical prediction fails.

**Rival A — a global class on a common carrier gives extra gain.** After all local costs are charged on a common nonzero output, a cross-prime relation or independent archimedean inequality can force positive normalized margin. Predict a sequence, surviving rank and $\delta>0$ with margin at least $\delta a_m$ for a specified $a_m\to\infty$. First test the stronger claim that the *reported gains and costs themselves remain prime-additive* but a global relation invalidates local image domination. If the saving instead depends on a non-additive term, display that term and its independent estimate. If gain factors entirely through the measured image index and pays for it, the exact sequence below cuts this proposed source of gain for Rival 1.

**Rival B — prime-additive determinant data conserve the same index.** For a forced divisor of the supported determinant, every local image length is already paid, with an additional nonnegative kernel cost if the whole source is charged. It predicts margin zero on saturated identity examples and negative margin when a kernel index is charged. A positive fully costed example in this precise additive class cuts the class theorem. A non-additive escape supplies a separate global mechanism, as envisaged for Items 6–7.

## 2. Exact mathematical bottleneck

**Archive-imposed.** The number-field analytic target concerns zeros of $(s-1)\zeta_K(s)$. It supplies no prime-additive carrier axiom. The subspace statement uses actual independent frames and a product of normalized local evaluations. Neither statement identifies a local gain with an image index. Treat these as endpoint and normalization controls.

**Self-imposed candidate theorem.** For each $m$ choose a lattice $L$, full-index carrier $C$, integral $f:L\to V$, $K=\ker f$, and compare $f(C)$ to $f(L)$ inside their common rational support. At $p$ put $c_p=\ell_p(L/C)$, $i_p=\ell_p(f(L)/f(C))$, $k_p=\ell_p(K/(K\cap C))$. Define length in uniformizer units, weight by $\log p$, and require finite support per $m$. In this model a new forced determinant divisor after removing the baseline has exponent $0\le g_p\le i_p$. Derive this domination from a specified evaluation/determinant comparison, then the exact kernel-image sequence. Write the complete log margin $M_m$ in fixed frames with actual denominator clearings, supported archimedean covolumes and any independent archimedean savings at their true values. Prove a finite-$m$ bound and pass to $\limsup M_m/a_m$. Describe equality, zero map, saturation, rational denominators, varying rank and a tested exterior quotient.

Question the original word **any**. Additivity of $\sum c_p\log p$ and $\sum g_p\log p$ alone imposes no order on the summands. Give a countermodel to that logical implication and check whether it realizes genuine total-cost arithmetic data. For a diagnostic, the primitive section $T$ evaluated at $2^m$ has apparent gain $m\log 2$ at zero coefficient-height cost. Price the moving evaluation map. Do not use this example as a fully charged counterexample until its height is included.

Derive all three controls from the *same* theorem.

1. In Test C recover $[L:C]=[K:K\cap C][f(L):f(C)]$.
2. For the ordinary one-point jets of the characters $(1+T)^i$ under $(1+T)d/dT$, recover the Vandermonde determinant of size $\prod_{j=0}^{s-1}j!$, including the archimedean covolume in the same frame.
3. At $d$ distinct residues show that the full lift-tube ideals $(p,T-b_i)^m$ cost $d\binom{m+1}{2}$ on degree $<dm$. Prove the Hermite/CRT identification and the cost on $r=dh+j$ surviving directions. Look for a genuine non-additive escape by specifying the arithmetic section, global constraint, nonzero signed output and every local and infinite cost. Distinguish a counterexample *inside* the class from a positive construction *outside* it.

## 3. Pure-Mathematical Filter Rule

Cut a route only on a contradiction, an explicit counterexample, or a proved obstruction with stated hypotheses. Mathlib coverage, formalization time and unsuccessful searches carry no mathematical weight.

## 4. Executable Python 3.12 + SymPy starter

Author preflight ran this exact block in CPython 3.12.12 with SymPy 1.14.0 in 0.142 s including startup and imports (exit 0, 0 stderr bytes).

```python
from itertools import combinations
from math import factorial, gcd, prod
from sympy import Matrix, binomial, diag, factorint

f = Matrix([[1,0,1], [0,1,1]])
C = diag(5,7,35)
image = f*C
image_index = gcd(*(abs(int(image[:,cols].det())) for cols in combinations(range(3),2)))
source_index = int(C.det())
# Kernel generated by (-1,-1,1); a carrier multiple must lie in all three ideals.
from math import lcm
kernel_index = lcm(5,7,35)
assert (source_index, kernel_index, image_index) == (1225,35,35)
assert source_index == kernel_index*image_index

s = 7
jet = Matrix(s,s,lambda i,j: int(i)**int(j))
fact = prod(factorial(j) for j in range(s))
assert abs(jet.det()) == fact
d,m,p = 3,4,5
centres = (-1,0,1)
hermite = Matrix([[binomial(k,j)*b**(k-j) if k>=j else 0 for k in range(d*m)]
                  for b in centres for j in range(m)])
assert int(hermite.det()) % p != 0
weights = sorted([m-j for j in range(m) for _ in centres])
assert sum(weights) == d*m*(m+1)//2 and sum(weights[:4]) == 5
print("Test C indices", source_index, kernel_index, image_index,
      "factorial valuations", factorint(fact), "jet lengths", sum(weights), sum(weights[:4]))
```

## 5. Exact archive line citations

`EffectiveSubspace.lean:24-40` defines adelic normalization, the product of evaluations and independent frames. `EffectiveSubspace.lean:61-68` specifies the nonzero auxiliary conclusion and its costs. `ExtendedRiemannHypothesis.lean:8-14` specifies the analytic endpoint. The class theorem and its three specializations are the experimental targets.

Citations are inclusive lines of the named TAR members under `statements_only/`. All 41/41 member payloads match Git at the research pin. Dispatch privacy scan returned 0 hits.

## 6. Decisive output contract

Give a verdict on the assertion from bare additivity, the strongest proved class with mathematically testable membership, and its three specializations. State the first hypothesis broken by each candidate escape. A counterexample to the class must retain a nonzero output with $\limsup M_m/a_m>0$ after charging all costs on the same support. A relation in the kernel or a construction using an independent global sign does not falsify that class. It can settle the separate escape question if it yields a quantified positive margin.

Label each claim **PROVED** (quantified proof), **COMPUTED** (exact inputs and finite range), **REFUTED** (counterexample or obstruction) or **OPEN** (first missing implication). End with the surviving prediction, the cut, and the explicit falsifier.
