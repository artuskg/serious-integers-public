# W11-04 · BREAK the adelic-germ and Frobenius-leg proposal

Work in pure mathematics and executable exact Python. Verify the attached 41-source `statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Return a mathematical prosecution, complete Python code and its actual output.

**Claim on trial.** Adelic discs with integral pluriforms provide a globally normalized set of sections. Frobenius legs in height at least two impose enough congruences on their evaluations to force rank loss. An unexpected global relation would then bound rational points or rule out an analytic zero. Prove the strongest obstruction to that chain for a precisely defined class of constructions. A counterexample to universality and a no-go theorem for every model in a specified class are different results. State all extra assumptions needed to reach each.

Use `SharpMordellConjecture.lean` 44–60, 88–105. `IsDisc` requires an order-preserving algebra map with leading multiplier $\mu^{\rm ord}$ and bounded coefficients at **all** orders for monic witnesses of pole orders $2g$ through $4g$. `FormsLe` is an upper bound for all families passing the finite valuation-subring and infinite unit-mass tests. A one-point finite jet, a single valuation or a determinant norm in an arbitrarily rescaled metric supplies strictly less information. Audit the following four linked cases.

## 1. How much gain can reach 11a1?

Take $E:y^2+y=x^3-x^2-10x-20$ and $E_0:y^2=x^3-2x$. For the one-dimensional origin jet the reference weight is $\gamma(p,h)=1/(p-1)-1/(p^h-1)$. It is zero at height one. On 11a1 the good supersingular primes through 1200 are $2,19,29,199,569,809$, with partial weighted gain $0.7797769981$. At $p=2$ use $p\mid a_p$ (here $a_2=-2$) and omit the bad prime 11. The CM curve has inert-prime gain of order $\frac12\log X$. Recompute these controls via exact traces or point counts. Give prime lists and rational coefficients of the logarithms as the exact data.

Prove convergence or divergence for the *infinite* non-CM weighted sum. Density zero alone leaves this undecided. For a fixed non-CM elliptic curve over ℚ an unconditional estimate $\pi_{E,0}(X)\ll_E X^{3/4}$ follows from the supersingular trace-zero bound of Elkies, Kaneko and Murty. For $p\ge5$ supersingularity is trace zero. Derive a tail bound by partial summation, with the implied constant retained. Distinguish the proposed square-root upper bound $\ll_E\sqrt X$, the Lang–Trotter asymptotic $C_E\sqrt X/\log X$, and what follows unconditionally. Check any attribution to Serre against the theorem actually used. Elkies's infinitude is compatible with a finite weighted sum. If helpful, exhibit a density-zero model set for which a weighted harmonic sum diverges. [Literature and theorem statements, §1.3](https://arxiv.org/abs/1508.07682)

Test $E^2$, $E\times E_0$ at $p=7$ (traces $-2,0$), and unramified restriction of scalars of an ordinary fibre. Over a splitting base isolate the formal directions/slopes and the projection to $E$. Show where an alleged higher-height gain becomes an auxiliary factor or a change of basis. For a family or mixed correspondence state what would make the obstruction fail. Test the disc bounds on both curves. On $E_0$, $1199/500\le\sup|\mu|^4\le529/96$, with the order-four equivariant complex ceiling $5/2$. On 11a1, $3/16\le\sup|\mu|\le(529/496)^{1/4}$, and the finite radii equal one. The lower control uses $t=3s/16$, $w=-1/y=t^3V$, $V=1-t^2V+(t^3-10t^4)V^2-20t^6V^3$. Contraction gives $|V-1|\le1/4$ on $|t|\le1/4$. Challenge any claimed universal extremizer by allowing complex asymmetric coordinates and the order-four witness. A sharp obstruction on a restricted chart should state its symmetry and tail assumptions. An upper bound at $5/2$ does not identify an extremizer. The dual dyadic exponent on $E_0$ is $\lceil5m/4\rceil$ on the rational base, while the finite-radius exponent is $3/4$. If the obstruction identifies the two quantities, test it against this example and against the rival slopes $3/4,7/8,1$ on $y^2=x^3-x$.

## 2. Can strict rank loss produce only expected equations?

For a finite-index $L_c\subset L$, $K=\ker f$, $I=f(L)$, prove the exact sequence giving
\[
[L:L_c]=[K:K\cap L_c]\,[I:f(L_c)].
\]
Give the primewise and metric consequences on the **surviving** exterior degree. For full-column rank with primitive saturated volume $V_{\rm sat}$, if the cleared Plücker vector has content $D$ and clearing multiplier $M$, then $M\,\mathrm{vol}_r=D\,V_{\rm sat}$. For multiple generators separate the image lattice from the kernel metric. An independent $D$ dividing every proposed $k$-minor and an independent absolute upper bound $B<D$ force rank $<k$. This is the valid use of $G+\log V_0>H+C$. Do not assume a minor vanishes when deriving its upper bound.

Use $Q=[1+i]P$ on $E_0$ and $2ixx_Q=x^2-2$. At $P=(-1,1),(2,2),(9/4,-21/8)$ the cleared matrix for $1,x^2,2ixx_Q$ is
\[
A=\begin{pmatrix}1&1&-1\\1&4&2\\16&81&49\end{pmatrix}.
\]
Reconstruct the modular relation $(2,-1,1)$ at 5, 13 and 17 by local elliptic addition or the local graph law. Show independently $|\det A|\le294<1105$, squared primitive covolume $4523$ and SNF $(1,1)$. Here $H=\log(294/16)$, $C=\log16$, $V_0=1$. Vary one row off the graph and contrast the kernel. Vary a lift by a multiple of 1105 to preserve the congruences while losing the size bound. Then **construct a family** with arbitrarily persuasive local congruences and genuine strict rank loss for which the quotient by expected relations has zero kernel. Show that the underlying graph has an infinite set of points over a specified fixed field, e.g. by proving a chosen point has infinite order. A rational rank drop on three evaluations alone says nothing about all sections. Specify a minimal extra condition (generic independence modulo the known ideal, uniform evaluation, height control, geometric rigidity or an analytic nondegeneracy statement) and exhibit a countermodel when it is removed.

## 3. What can an absolute Frobenius leg see on the quintic?

Use $F(T)=T^5-T^4-18T^3-15T^2+13T+3$. Its splitting group is $A_5$, its discriminant is $41959^2$ and its degree-five root field is fixed by $A_4$. At an unramified prime, a directed five-cycle $\sigma$ gives $\Delta_\sigma=\prod_{i<j}(\sigma^i r-\sigma^j r)=\pm41959$. The two generators $\sigma,\sigma^2$ have the same cyclic subgroup, splitting type and unoriented local algebra, with opposite signs. Test locally in $(\mathbb Z/p^2)[T]/F$ by Hensel lifting $T^p\bmod p$ and iterating composition. With the displayed Vandermonde ordering the signed residues at 5, 7 and 11 are $16\bmod25,\ 15\bmod49,\ 28\bmod121$. Label $\Delta_\sigma/41959=+1,-1$ by $5A,5B$ respectively. Through 5000 the counts in order $(1,2,3,5A,5B)$ are $(11,164,216,133,145)$. Distinguish exact recognition of a sign from positivity of a global virtual character.

First classify global endomorphisms of the integer ring lifting Frobenius at all primes over $p$. Next test constructions factoring only through the cyclic decomposition subgroup. Finally test oriented semilinear maps over distinct completions with gluing and realization data. For the first two test $N_{A_5}(A_4)/A_4$ and $Z(A_5)$, and compare the classes of $\sigma,\sigma^2$ in all permutation characters. Exhibit the oriented local leg that escapes the cyclic-subgroup obstruction. Determine what gluing and height hypotheses a global leg over $\operatorname{Spec}\mathbb Z$ would still have to satisfy. If targeting an analytic positivity claim, test $\Theta=-\chi_3+\chi_{3'}+\chi_4$ on $A_5$. With $K_{g,h}=\Theta(g^{-1}h)$ and $v_g=\chi_3(g)$, recompute $v^{\mathsf T}Kv=-1200$ using the class sizes and character inner products. Specify where the ramified prime and archimedean parity enter a proposed extension.

## 4. Can rank loss lower the November lift cost?

Use the pinned compact `IndexLe` definition at `72fead102f663d5c7a407964a13dc0cf9d977207`. There exists one log-loss vector $e$ bounded in sum by $\delta$ on every finite set. For each prime, place and twist of coprime level, a matrix $u$ over the valuation ring may depend on that twist and place. It recombines **all** rows into integral lifted rows with $|\det u|_\iota\ge e^{-e_\ell}$ in the place norm. The volume convention uses the absolute Gram determinant and pays $2\delta$. On $f(u,v)=(0,q(u+v))$ with coordinate carriers $\operatorname{diag}(q,1)$ and $\operatorname{diag}(1,q)$ and their intersection $qI$, reconstruct kernel and image indices separately at $q=7$. Do not charge an intersection when the logical quantifier allows a different matrix for each twist. Pooled metrics and gains on different minors require their own comparison law.

Let $R(x)=\sum_{n\le x}\Lambda(n)(1/n-1/x)-\log x+\gamma+1$, $\Lambda$ the von Mangoldt function and $\gamma$ Euler's constant. Use the established oscillation $\limsup\sqrt{x}R(x)\ge\kappa_1=1/(1/4+\gamma_1^2)$ with first zero ordinate $\gamma_1$. For $0<\kappa<\kappa_1$, $K>0$, choose arbitrarily large $x$ with $\sqrt{x}R(x)\ge\kappa$ and set $m=\lceil2K\sqrt{x}/\kappa\rceil$. Prove precisely which uniform estimate $R(x)\le K(1/m+c(m)/x)$ implies $c(m)\ge(\kappa/(2K))^2(m-1)$ and on which sequence. Test the integer ceiling in Python with scaled rational examples. Challenge a claimed saving by testing **both** the B1 finite and B4 infinite costs $C_i m^2\le x\log^2 b_{\rm lev}$, their dimension coverage and the original $m\in[\sqrt x,2\sqrt x]$. Try a genuine changed-hypothesis example (sparse admissible $m$, different observable or loss of uniformity) to determine the scope of the obstruction.

## Exact negative controls

```python
from fractions import Fraction as Q
from math import gcd

def det(a,b,c):
    return 17*a - 65*b + 3*c

D = 5*13*17
assert det(-1,2,49) == 0 and 294 < D
assert det(-1,-2,49) == 260
assert det(-1,2,49+D) == 3*D
assert gcd(17,65,3) == 1 and 17**2 + 65**2 + 3**2 == 4523

def parity_of_power(k):
    v = [(k*i) % 5 for i in range(5)]
    return (-1)**sum(a>b for i,a in enumerate(v) for b in v[i+1:])

assert [parity_of_power(k) for k in range(1,5)] == [1,-1,-1,1]
assert [(-41959)%25,41959%49,(-41959)%121] == [16,15,28]
assert Q(1,5) + Q(5,4) - 1 == Q(9,20)
for s in range(2, 32):
    K, kappa = Q(4,7), Q(1,3)
    t = 2*K*s/kappa
    m = -((-t.numerator)//t.denominator)
    required_cost = s*s*(kappa/(s*K)-Q(1,m))
    assert required_cost >= (kappa/(2*K))**2*(m-1)
print(D, det(-1,2,49+D), Q(1105,294))
```

Lead with the strongest quantified no-go theorem and its proof. Give a four-row verdict for $E_0$, 11a1, the quintic and `IndexLe`, marking the exact class ruled out, numerical evidence and any surviving construction. Supply a stand-alone deterministic Python script, exact input/output and at least one counterexample to an overbroad version of **your own** conclusion. Use proofs or certified enclosures for infinite tails and strict real inequalities. Finite computations may support a finding at their stated bounds.
