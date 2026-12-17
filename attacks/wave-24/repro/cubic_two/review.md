# Verification notes for the cubic-field estimate

**Disposition.** I find a complete paper argument for Theorem 1 of [the manuscript](manuscript.md), subject to the standard background results named there. The smallest numerical margin occurs in the final comparison after paying for all partitions. The most consequential structural question is whether the dyadic root really supplies $m_2$ digits without paying for them again. Lemma 5 uses the ideal in the maximal order to give precisely that congruence.

## Line map

Physical lines refer to the accompanying manuscript. Each row includes the intervening formulas. “Pass” means the mathematical implication was checked on paper. The scripts have the narrower coverage specified below.

| Lines | Status | Deciding check |
|---|---|---|
| 1–11 | Pass | The claim is pointwise over fields. The class and norm conventions do not involve signs at individual real places. |
| 13–26 | Pass | $I^{-1}$ covolume is divided by $NI$. Each complex pair enters the volume through a disk and the norm through a squared modulus. The half-body argument is strict. |
| 28 | Pass | Divide the ideal and element simultaneously. Prime exponents in the ideal drop by the ramification indices. Strict norm descent terminates. |
| 30–34 | Pass | Packing uses open balls. The factor 729 fits even at the stated join. Equality enters the large branch. |
| 36–44 | Pass | The complex coordinate rescaling cancels the factor $1/2$. The projection divides covolume by $\sqrt3$. The power-basis index is squared. |
| 46–51 | Pass | A primitive shortest vector has a reduced companion. Both the long-row and the sparse-row cases are bounded by the product in (9). |
| 53–68 | Pass | The kernel is exactly the rational integers. Trace centering fixes a lift. Discriminant differences are those of $\alpha$, giving $2B$ and preserving the index. Shell endpoints follow from the ceiling. |
| 70–79 | Pass | Separability gives the group law, irreducibility excludes rational 2-torsion. The line evaluation handles multiplicities and vertical inverses. |
| 81–86 | Pass | The rational square root in the field has norm with selectable sign. The repeated intersection doubles to $P$ even for $s_2=0$. |
| 88–90 | Pass | Negative abscissa valuations are even, and outside $S$ a positive valuation is unique and unramified. Every ordinary class killed by two has a principal square. Unit charges are three or two bits. |
| 92–107 | Pass | The five local types use completion degrees. They include $m=0$, both parities, tied labels, nonmaximal equations and wild primes. Integrality of the difference upgrades the fractional lower bound. |
| 109–116 | Pass | The ordinate sum has the prescribed valuation at odd primes. A unit slope at $m=0$ leaves no multiplicity for a singular intersection. |
| 118–128 | Pass | One exact pair suffices to imply derivative divisibility at a common center. If $A=0$ or nonsquare equality is impossible. Both square-root signs give opposite bits on a bad pair. |
| 130–134 | Pass | The $2^{t+2}$ choices lift a fixed residue. The additional odd-part bit forces numerator valuation $m_2+1$. The pole order is a lower bound, with no assumption of equality. |
| 136–138 | Pass | Use the real part of a nearest root to center the cell. The largest distance supplies $B/2$ and each remaining distance supplies $d/2$. The terms subtracted from the slope square cost at most $12B$. |
| 141–155 | Pass | Iteration is on one rational lift. Good primes have zero error. A bounded geometric sum compares the limit to naive height for each curve. |
| 157–167 | Pass | Chord product and sum, the diagonal and both cases involving infinity give a base-point-free triple in characteristic zero. The bounded height error vanishes on doubling. Polarization and bounded rational height give the torsion criterion. |
| 169–175 | Pass | At odd primes the smooth tangent argument iterates. At 2 only the pole is used for the lower bound. No minimal-model change or index correction is silently discarded. |
| 177–183 | Pass | The conjugated multiplier is $B^3$ per application before homogeneity. The exact resultant and a weaker denominator bound both suffice. Inverting uses eight cofactors and cubic monomials. |
| 185–189 | Pass | After twelve steps the guaranteed log ratio is still at least 77. The remaining weight is $1/(3\cdot4^{12})$. The finite contribution enters with a positive sign. |
| 191–195 | Pass | The angle inequality is affine after clearing its positive denominator. One coordinate is added, including at rank zero. |
| 197–204 | Pass | Packing works from dimension one. At $2^{44}$ the polynomial argument applies with a full window. |
| 206 | Pass | The pole kernel has diagonal and squared pole norm $h_i$. The positive sign is forced by the roots of the orthogonal polynomial. |
| 208–215 | Pass | Integration by parts has zero boundary term. The monic lower coefficient becomes the squared off-diagonal entry, starting with $b_0^2=1/n$. |
| 217–221 | Pass | The floor costs below one degree. The window uses $L_0-1$ edges and both endpoint coefficient bounds, with strict rational slack. |
| 223–231 | Pass | Center the tensor feature of $J^2$ to subtract one. The residual term has nonnegative coefficient and is itself a product of positive kernels. |
| 233–241 | Pass | The diagonal ratio costs less than 16 bits. The floor is used in the upper direction since $(1+a_0)/a_0>1$. Both entropy certificates agree. |
| 243–260 | Pass | The support uses the polynomial discriminant, the weighted list uses the integral ordinate, and zero large-prime slots give one list. The overheads hold from the least allowed $l$. |
| 262–277 | Pass | Include one rational case, all projections and shells, both logarithms and the fractional dyadic excess. The feedback coefficient is strictly less than one. |
| 279–298 | Pass for the specified preprint | The natural logarithm in the rank factor changes base once. The arbitrary positive epsilon and its implied constant survive solving for the field exponent. |
| 300 | Pass as a limit | The zero-investment test must relax the angle and redo the polynomial degree choice. Fixed overheads prevent literal finite equality with the comparison exponent. |
| 302–309 | Partial bibliographic check | The two versioned preprints were checked directly. The journal equation text was unavailable. Standard background references identify the forms used. |
| 311–end | Scope only | These records bind the evidence and its limits. They supply no proof premise. |

## Witnesses and failure modes

* **Nonprimitive ideals.** In $\mathbb Q(\sqrt[3]2)$ the norm of $3-\sqrt[3]2$ is 25. At 5 the defining polynomial is separable, and the only prime dividing this element is the degree-one prime for the root 3. Its ideal is therefore a square. Multiplication by 4 preserves that property but produces valuations $(2,2,2)$ at 2, so $m_2=3$ and (11) fails. Dividing by 4 removes the obstruction. In the same field the generator $2-\sqrt[3]4$ has norm 4 and valuations $(2/3,2/3,2/3)$ at 2. The order generated by $\sqrt[3]4$ has index two in $\mathbb Z[\sqrt[3]2]$. The ceiling matters.
* **Cyclic field and common index divisor.** For $z^3+z^2-10z-8=0$, reduction modulo 3 has no root, the polynomial discriminant is $4\cdot31^2$, and $w=(z^2+z)/2$ satisfies $zw=5z+4$, $w^2=5w+2z+2$. Thus the lattice on $1,z,w$ is an order of discriminant $31^2$. The field is totally real and cyclic by the positive square discriminant and irreducibility. A larger order would force field discriminant 1, impossible by Lemma 3 since then $u\ge1$ and $uv\ge\sqrt3/2>1/\sqrt3$. Modulo two every element of this order is idempotent. No single element generates the eight-element algebra since its powers span at most two dimensions. Thus every power basis has even index. Lemma 5 still uses the three unramified linear components.
* **Wild fields.** Translation of $X^3-2$ by $-1$ gives an Eisenstein polynomial at 3. The irreducible $X^3+X^2+2$ has a simple root 1 and double root 0 modulo two. Splitting off the lifted unit root leaves a quadratic with even linear coefficient and constant of valuation one, hence a ramified quadratic. These cover both possible wild component degrees.
* **Dropping the conic bit.** On $Y^2=X^3+X^2-12X+9$, take $(0,3),(3,3)$ at 3. Both scaled units are 1. The simple root modulo 3 is a unit, and the other two roots have valuation one and reduce after division by 3 to the double root 2 of $z^2-z+1$ modulo 3. Indeed substituting $X=3z$ and dividing by 9 gives $3z^3+z^2-4z+1$, and for the two small roots valuation one follows by comparing the valuations of the original terms. Thus the nearest labels tie identically. Here $s=-2$ gives $x(\Delta)=0$, a singular reduction. The bit separates the pair.
* **Dropping the mod-four condition.** On $Y^2=X^3-14X+1$ take $(0,1),(4,3)$ at 2. At $m=t=0$ the abscissae have the same residue modulo four and all root distances are units. The slope is $-1$ and there is no pole. These two chord tests isolate local hypotheses. They do not assert a collision of selected global representatives.
* **Complex distance.** For $X^3+3$ at $x=1$ the product is 4 and the distance to the real root exceeds two, so the conjugate pair is nearest. For $X^3+4$ at zero all three distances tie. Selecting a nearest label consistently suffices.
* **Price.** The slack after division is $12987137/1046642688000$. A second copy of the dyadic slope gives pre-division margin $-40947012863/1474560000000$. Keeping the original slope and demanding $0.27398759$ gives $-5308619/4608000000000000$. These failures concern the displayed accounting only.

## Reproduction and comparison limits

Run the commands in [environment.txt](environment.txt). [check.py](check.py) proves formal polynomial identities by sparse expansion, checks integer and rational endpoints, and enumerates bounded valuation tuples and scaled conics. It checks the resultant on examples. [check_edges.py](check_edges.py) tests small fields, odd singular fibers, dyadic iteration and the dimension join. On singular cubics over the field with three elements the specified distinct-abscissa same-color unit chord loop has zero pairs. It is exercised over the fields with five and seven elements. No finite enumeration proves a uniform local assertion. In particular, the specialization and smooth tangent arguments must be checked in Lemmas 6 and 10.

The journal metadata for [1] agrees with the preprint title, authors and subject. The comparison uses the preprint formulas. Selected later leads illustrate the scope differences. [Heath-Brown, Theorems 1 and 5](https://arxiv.org/abs/2412.07701v2) treats a pure cubic case and a cubic estimate with a zero-free-region hypothesis. [Widmer](https://arxiv.org/abs/2603.08121v1) treats pure fields. [Frei, Sofos and Widmer, Corollary 1.4](https://arxiv.org/abs/2610.18491v2) gives the power $3/8+\varepsilon$ for degree three and torsion order two on substituting in (1.3), even granting the stated application removing its analytic hypothesis. [Lemke Oliver, Thorner and Zaman, Theorem 2.4](https://arxiv.org/abs/2012.14422v3) permits exceptions. [Moment bounds](https://arxiv.org/abs/2309.07204) and [conditional bounds](https://arxiv.org/abs/2112.12949) have different quantifiers or assumptions. These observations do not establish priority.

<details>
<summary>Scope and verification record</summary>

### 1. LOAD-BEARING PROVED

The derivations in Lemmas 2–13 and the terminal price support Theorem 1 at paper level. The finite checks provide supplementary evidence. No formal certificate or priority claim is made.

### 2. CONDITIONAL / PARTIAL / NUMERIC

Independent human review remains open. The comparison uses the specified preprint versions. The journal text and exhaustive coverage of later results are unverified.

### 3. HUNCHES & UNEXPLORED BRIDGES

None.

### 4. FAILED / REFUTED / NEGATIVE REGISTER

The nearest-root conclusion fails for the imprimitive pattern (2,2,2). Charging twice for the dyadic digits or lowering the target to 0.27398759 makes this budget insufficient.

### 5. DO-NOT-REDO & KILL CRITERIA

Recompute the margin if the local price, angle, dimension or support estimate changes. Stop this proof if the pre-division margin is nonpositive. A narrow-class conclusion requires a separate comparison.

```yaml
completion_record:
  schema: v2
  exec: false
  proved: "Paper proof for every cubic field, ordinary 2-torsion at most 2^(2^700000) D^(137/500), D absolute maximal-order discriminant."
  open_assumptions: "Specialist review pending. Bibliographic comparison uses preprints, journal formula parity unverified."
  hunches: []
  refuted: "Imprimitive nearest-root assertion and sufficiency of the doubled or shaved budgets."
  do_not_redo: "Reject a nonpositive exponent margin. Keep ordinary classes throughout."
  gate_c_delta: "0/6"
  gate_d_delta: "0/6"
  research_leverage: "Cubic pointwise count from Lemmas 5 to 13, requiring primitive square ideals and excluding the imprimitive triple."
  audit_needed: "Independent review of local separation, height iteration and finite spherical estimate."
  next_attack: "Attempt to break the paid congruence on an index-divisible cubic."
  deliverables_sha256:
    arithmetic: "check.py aa3a14a188d486044e7bfa48738f090e836d3eb21dabec33178c6ee7747b0bc9"
    boundaries: "check_edges.py f17bcb73e1e87f90e3dc38faf4a523c7d33616a0eb80063002363993415d8f87"
    arithmetic_runs: "expected.txt ccc3b8ec890431f3302ecae121d4651e1c689a1568cbbe8428c87c12d058d6a5"
    boundary_run: "edges.expected.txt 4f5fdf163820cdd3cadda44c05912ea6f4013c856217a1b31cc4a82614dc063e"
```

</details>
