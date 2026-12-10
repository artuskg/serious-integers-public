# W11-P03 · Which parts of the factorial and tower bounds are forced?

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
Wiki v14 evidence at wiki/pages/10-verified-building-blocks.md:1275–1277 and 1394–1396.

Recover the exact dependency of the factorial exponent 160 and the pole window [2g,4g].
Construct a proof mechanism that produces the numbers, or distinguish the mechanisms that the
released inequalities can actually discriminate. A matching factorization alone leaves
provenance open.

## Four different source objects

AbcInequalityRelative.lean:25–28 has relative degree r=[F:k], precision 1/(n+1) and the same
factor 1+1/(n+1) on radical and normalized log discriminant of F.
AbcInequalityRelative.lean:35–36 sets H=((r+3)!)^160(n+2)², E=2^H, C=2^E. C multiplies
log|disc(k)|/[k:ℚ]+(1+log[k:ℚ])^E. The other two slopes are at
AbcInequalityRelative.lean:43–57.

AbcInequalityFields.lean:57–58 and AbcInequalityFields.lean:68 compare triple and double
exponentials. With Q_d=((d+3)!)^80(n+2) their innermost budgets are Q_d^(d+1) and Q_d²,
respectively. At d=1 the budgets coincide, but the actual tower heights still differ.
EffectiveSubspace.lean:50–51 defines singleBound. Its outer exponent is (16(n+R+1))^(3n+70)
(d+1)^7(t+1)^6(⌊log₂((d+1)(t+1))⌋+1)^7.

EffectiveSubspace.lean:61–68 assigns a small hyperplane to each eligible point under explicit
frames. The quantifier permits the normal to depend on that point. Read off its separate
height bound. FueterPolyaConjecture.lean:48–81 specifies the comparison and derivative ladder.

For comparisonConstant(b,n,k) the intermediate values are
E=100(b+1)k(10⁴b²(2b)^b k+1), A=4n(5+(b+2)E+2b),
H=(3^(25+b)E^(b+2))^(8n²), Y=7nHbE³A². The output is 100bnE³A Y^(2b)+100.
Test each parameter independently before specializing to (k²,k,k).

FueterPolyaConjecture.lean:87–99 and FueterPolyaConjecture.lean:242–280 feed it to the κ
chain, then subspaceConstant, termsConst and the rational injectivity budget 24+2·termsConst.
EffectiveFaltingsCosets.lean:328–355 has the parallel comparison and derivative ladder.

EffectiveFaltingsCosets.lean:373–384 builds vojtaConst with seven jumps on a summed base.
EffectiveFaltingsCosets.lean:412–429 uses jump powers 5,4,6 and explicit Ackermann rows 17 and
18. The jump J(G)(b) iterates G on b exactly `G^[99](b)` times. See
EffectiveFaltingsCosets.lean:65.

SharpMordellConjecture.lean:47–50 separately demands bounded monic witnesses at every integer
k∈[2g,4g].

## Identify where the algebra comes from

Draw the actual expression graph for the four files. Label a cross-file edge as a literal
match, a bound after a proved substitution, or a conjectural mathematical correspondence.
Identify the first unequal node in the two long ladders. Track precision, degree, rank and the
base field.

For a proposed symmetrization, construct the set permuted and justify its size r+3 and the
factorial loss. Compute the determinant, orbit or descent index before applying any coarse
estimate. For a proposed auxiliary-section argument exhibit rank, multiplicities and the exact
step that squares Q.

Compare the Schmidt subspace theorem, the Evertse–Ferretti filtration bound, the Vojta
inequality with its exceptional set, the Bost slope inequality, and a determinant or shtuka
construction. For each contender derive one parameter-sensitive signature, such as a power of
n+2 or a factor of [F:k].

Write one explicit inequality where the candidate wins or fails. Distinguish a sufficient
envelope from the smallest constant for that particular proof, and from a necessary bound for
the statement. If 160 could be replaced by a larger power by monotonicity, prove the
implication with all signs.

To force 160 against 159 one needs a lower estimate in the same normalization, or a tight
internal loss in a specified construction. Exhibit the first unpriced operation in any such
argument.

## Is the last pole order essential?

B233 observes that [2g,4g−1] additively generates every integer ≥2g, with 4g=2g+2g. The interval
ending at 4g−2 misses 4g−1. Prove this for all g≥1. The archive also bounds each Laurent
coefficient in absolute value. Convolution can increase archimedean coefficients. Does
squaring the order-2g witness still give an admissible witness?

Prove the implication for nonarchimedean places. Test its archimedean counterpart allowing
lower-order corrections. A product that fails does not yet exclude every order-4g witness.
Compare this obstruction with Riemann–Roch, projective normality and determinant estimates.

Identify whether any valid implication actually links the pole window to the factorial
exponent.

## A symbolic computation that fits in memory

```python
from math import factorial
def budgets(d,n):
    f = factorial(d+3)
    q = f**80*(n+2)
    return q*q, q**(d+1), f**159*(n+2)**2
for d in range(1,7):
    for n in range(4):
        fixed, varying, lowered = budgets(d,n)
        assert (fixed == varying) == (d == 1)
        assert fixed == factorial(d+3)*lowered
```

Represent tower nodes by expression trees with exact integer leaves and iteration counts.
Supply exact bit lengths or certified symbolic comparisons. Never materialize 2^(2^H). Perturb
160→159, the precision square→cube and [2g,4g]→[2g,4g−1] independently. Report which
DEFINITION changes, which proposed derivation fails, and what the statements leave open.

Return the smallest discriminating example, the expression graph and one fully priced
derivation. Any attribution to an unreleased proof needs evidence independent of the form of
its output.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
