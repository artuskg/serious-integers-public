# Wave 22 · Non-Git sources and issue activity · 13 December 2026, 20:55 UTC

**One new S0-X candidate for a single review.** At 19:46:45 UTC [Goel 2612.01785v1](https://hexagonmath.org/2612.01785v1) supplied a proposed quantitative estimate for periods. Combined with his earlier [2612.01627v1, Question 6.1](https://hexagonmath.org/pdf/2612.01627v1#page=18), it gives a conditional separation bound on abelian fields. The new step here expresses each product $\zeta_F(2)\zeta_F(3)$ using one rational integral of controlled format. An exact example below separates a pair that agrees at 2. No signed order bound follows. Gate C and D deltas are both 0/6.

All times are UTC. I used 13 December 00:00 for the requested post-12 December sweep, then subtracted the [17:05 review](../wave-21/astra63_w21_intake_1705z_nonbrox.md#L44-L62) by identifier and PDF digest. Issue cutoff was 15:55. Sources were read after the scheduled cut, beginning at 21:15, and events were classified by upstream time. The *watchlist* *(private archive)* had SHA-256 `a84a625c657b93075bdf7fc54131a63598c8d14f1d883e399919b35e5aaeb244`. GitHub checks used issue, comment and PR metadata only. No Git tree refresh, proof rebuild, or Stage 2 work is attributed to this scan.

The scope check included [the calibration controls](../../calibration/ATLAS.md), [the strength ledger](../../STRENGTH_LEDGER.md), [live errata](../wave-20/ACTIVE_ERRATA.md) and searches in the intake history for these identifiers. Those searches found no prior entry covering the 01785–01627 application.

## 1. LOAD-BEARING PROVED

### Exact observation record

**EXACT-COMPUTED** `[theorem | unchecked | finite_test]` · `exec: true` for byte comparisons and API counts. These are reproducible observations of the named sources. No external theorem was certified. The companion `sources.tsv` lists every retained raw response, URL, byte count, path and SHA-256. Hashes here are of the fetched bodies after transport decompression. Dynamic HTML is compared using revision IDs, time, version and content as well as its digest.

| Source | Stage 0 and last substantive event | Stage 1 and boundary | SHA-256 of the specified response |
|---|---|---|---|
| [MathOverflow Q518553](https://mathoverflow.net/questions/518553) and [A519575](https://mathoverflow.net/a/519575) | NO-DELTA. Qsdd question r3. One answer, Scholze r2, 12 Dec 18:55:39. All 15 question and 12 answer comments, newest [1356755](https://mathoverflow.net/questions/518553/#comment1356755_519575) at 19:22:01 on 12 Dec. No further page in either API stream. | DROPPED as repeat. The Weil-type base and arithmetic Kodaira–Spencer class remain speculative. The question page shows only ten comments by default. | HTML `058a282afaf5545431639672ae432106412a923a60f3f8c98e4970f877f72df8`, [comments](https://api.stackexchange.com/2.3/posts/518553;519575/comments?site=mathoverflow&pagesize=100&filter=withbody&sort=creation&order=desc) `51f44d3b06b925655784798f61a672e441c4386462daebcef0deecf80c1e9f08` |
| [Waterloo companion](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf) | NO-DELTA. Draft 0.24, 9 Dec 20:31:13. [Guide](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/) last modified 10 Dec 21:53:51. | DROPPED. Reconstruction remains conjectural. | PDF `e7342a5b858f91490fa4a9871797439ac5ec0eebcdf26a5464ece1f55dbfb186` |
| [Sutherland, MIT](https://math.mit.edu/~drew/abc/) | NO-DELTA. Page stamp 12 Dec 21:39, `0a7d702ba75d`, family 383. ClassicalABC, EffectiveABC and SharpHigherABC pass the published suite. | DROPPED. Both comparator versions still reject MinimalFourTermException at `Curve.instIsPrimePolyIdeal`. The auxiliary proof terms differ. Kernel acceptance does not settle correspondence to the paper. | HTML `294bd8ed755f5d84ef3b04d505512404abe7199b8f83e2c6b815ffdc1433808c` |
| [Pasten 2612.02284](https://arxiv.org/abs/2612.02284) | NO-DELTA. v1 submitted 1 Dec 17:35:36, PDF dated 2 Dec. Only December item in [45 math author records](https://arxiv.org/search/math?searchtype=author&query=Pasten,+H). [1705.09251v4](https://arxiv.org/abs/1705.09251) 5 Jul 2018, [2609.17390v1](https://arxiv.org/abs/2609.17390) 15 Sep 2026. | DROPPED as duplicate. *Existing card* *(private archive)* has the same digest. Keep its off-ideal, cost ≤1024 strict-entry test or quadratic discriminant slope trigger. | v1 PDF `ec5807492d4dda87ca334b43d1b75928c4960b2c3d9e35bd3f0dc8c391ca14d1` |
| [Alpöge](https://alpo.ge/) | NO-DELTA. No dated follow-up on the homepage. No Dec release in the [math author search](https://arxiv.org/search/math?searchtype=author&query=Alp%C3%B6ge,+L). The [live archive](https://alpo.ge/statements_only.tar.gz) was read in memory on 13 Dec 21:17:07. | DROPPED. All 41 Lean basenames and contents match the unmodified tree, including the three analytic files. | HTML `a7ee08f4821ec5bfdebbc8860730b497b3e252a49fadc14d0d888c9e38a25276`, tar.gz `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796` |
| [Turchet](https://amosturchet.github.io/0812-consequences/) and [Goel Selmer](https://hexagonmath.org/2612.01114) | NO-DELTA. Catalogue of 26 conditional entries, 8 Dec 13:39:32. Selmer still v1 of 10 Dec, one version listed. | DROPPED. The Selmer estimate still uses ERH, Artin, Dedekind and class-group and field counts. A planned formalization supplies no new premise. | HTML `3f70cabfc32e3abb4dc3b8e85c4623975a6bccd373d1680c0f6a64f2479f04c0` and `c2390b230c6e968441d48b1f2999f926219b54c1ea4b1b07121bcdd813d7e1e4` |
| Goel author list (via [contributor link](https://hexagonmath.org/2612.01785v1), exact URL in `sources.tsv` under `goel.html`) and [math.NT feed](https://hexagonmath.org/rss/math.NT) | DELTA. All 170 distinct works over four pages. 31 published on 13 Dec through the cut. Among 22 number-theory or geometry PDFs, 12 match earlier pins and 3 postdate 17:05. | See the register below. Only 01785 with the earlier 01627 passes to a focused test. | Page 1 `c177d3ca69fb9537f18792dc11a2d0e3a0662f4b5673b7cf62fbd9aa2866ead1`, feed `7b5596dadddfaa7159b6d41e4997c20d708d977b0898aac9ddf629d1e0246602` |
| [Hochfilzer–Oliver](https://arxiv.org/pdf/1910.02821v5#page=12) and [Neururer–Oliver](https://arxiv.org/pdf/1809.06586v4) | NO-DELTA. 1910.02821v5, 17 Aug 2021 08:11:45. 1809.06586v4, 17 Jul 2020 16:35:17. | DROPPED as repeat. The first covers eigenvalue $1/4$ under the polynomial-clearing premise. The second excludes $\nu=0$. | PDFs `fe4215dd531cb5dac4c54afa0af2ed57dd37e7ee927eddf2557d0ed21352800b` and `b49eb43c5b28944c8db38b079e35b2141ed4981c6e5068bf3b4f0a1b92e728d5` |
| [December math.NT](https://arxiv.org/list/math.NT/2026-12?show=2000) | NO-DELTA through the last public [new and replacement listing](https://arxiv.org/list/math.NT/new), Fri 11 Dec. 322 monthly entries, [195 recent](https://arxiv.org/list/math.NT/recent?show=2000), 67 on the daily page, 349 unique IDs in union. | DROPPED for this window. Screened titles, authors, comments, daily abstracts and selected full records. Bulk Atom requests returned HTTP 429. No claim about unannounced submissions or an exhaustive full-text search. | Month HTML `b35b484426be10ca606b52cefefc7dbae2883545491884020b8075f6f34f9730`, daily `3510b9364821374a0c16089d86e1043db352053e72753e761d9e634a163c54ac` |

[Booker 2003](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n3-p11.pdf#page=2), SHA-256 `227ab1a50d2e9246f6191c3e16b31bac8ffe99e4160d58c819673a15d668f937`, applies to a genuine irreducible two-dimensional complex Galois representation over $\mathbb Q$. An arbitrary virtual ratio fails that input test. In Hochfilzer–Oliver 3.1, even the required meromorphic twists and functional equations still leave the nonzero polynomial making the completed function entire of finite order to be supplied. Negative orders in a bounded window cannot certify finite global support. This is consistent with the [existing support test](../wave-20/astra63_w20_laguerre_booker_excess_and_ideal_class.md#L24-L30).

The December screen included abc, Vojta, Artin holomorphy, Maass converses, Erdős–Szemerédi and Lang–Silverman. [Roulleau v1](https://arxiv.org/abs/2612.15853) on 9 Dec is *already covered* *(private archive)*. [Hu–Luan v2](https://arxiv.org/abs/2612.12300) on 10 Dec still prices a uniform sublinear error at abc. [Zhou v2](https://arxiv.org/abs/2503.14510) on 9 Dec imports IUT estimates. [Booker–Sutherland v2](https://arxiv.org/abs/2612.02193) on 8 Dec concerns conditional bounded-conductor enumeration. None records a post-cut change.

### Issue-only checks

| Object | Status and last update UTC | Stage 1 |
|---|---|---|
| [openai/math](https://api.github.com/repos/openai/math) | NO-DELTA. `has_issues=false`. [All-state feed](https://api.github.com/repos/openai/math/issues?state=all&per_page=100) holds eight closed PRs, latest activity [#8](https://github.com/openai/math/pull/8) 12 Dec 17:28:34. Zero [conversation](https://api.github.com/repos/openai/math/issues/comments?since=2026-12-13T15:55:00Z&per_page=100) or [review comments](https://api.github.com/repos/openai/math/pulls/comments?since=2026-12-13T15:55:00Z&per_page=100) since 13 Dec 15:55:00. Commit-comment feed empty too. | DROPPED. Covers 382–384 and ComparatorChallenges. Keep main pin `0a7d702ba75db81ba09de7600adeefcd637588c1`. |
| [#16](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/issues/16), [#34](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/issues/34), [#38](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/issues/38), [#43](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/issues/43) | NO-DELTA. Open. Full comment counts respectively 11, 1, 2, 1. Last updates 5 Dec 17:56:17, 4 Dec 04:17:11, 5 Dec 03:38:00, 9 Dec 04:44:34. | DROPPED as repeat. No new denominator, centered-slope, source-identification or theta-normalization input. |
| [#48](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/pull/48) | NO-DELTA. 13 Dec 01:40:40. Third-party, open, unmerged, `8d779125b14e12140e3b41c40854d9c06f654f06`. | DROPPED as repeat. Frame correction remains outside main. |
| [#49](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/pull/49) | NO-DELTA. 13 Dec 06:05:33. Third-party, open, unmerged, `595c0e820ea5303d109ba4723d1c2830ea7d63d8`. | DROPPED as repeat. Source pointers only. Both bases `4996191fc9c2e2e988efa2bd8fb6de4dca58b3eb`. |

### A finite boundary case for the new candidate

**EXACT-COMPUTED** `[theorem | unchecked | instance]` · `exec: true`. Take the equal-at-2 example of [01627, p. 18](https://hexagonmath.org/pdf/2612.01627v1#page=18),
$F=\mathbb Q(\sqrt 2,\sqrt{165})$ and $K=\mathbb Q(\sqrt 6,\sqrt{110})$.
Writing $Z(E)=\zeta_E(2)\zeta_E(3)$, the new interval test gives
$$\zeta_F(2)=\zeta_K(2),\qquad Z(K)-Z(F)>1/500.$$

The positive quadratic discriminants are $(8,165,1320)$ and $(24,165,440)$. In both triples the product is $1742400$. For a positive fundamental discriminant $f>1$ and its primitive quadratic character $\chi_f$, put
$B_f=\sum_{a=1}^f\chi_f(a)(a^2/f-a+f/6)$.
The Fourier series of $B_2(x)=x^2-x+1/6$ and the quadratic Gauss sum give $L(2,\chi_f)=\pi^2 B_f/f^{3/2}$. The corresponding lists $(2,176,4944)$ and $(12,176,824)$ have equal product. At 7 the splitting characters differ. For the third values, truncate each noncommon $L$-series at 32 with absolute tail bounded by $\int_{32}^\infty x^{-3}dx$. The following exact calculation bounds the difference of the two noncommon products from below by $23053225/10^{10}$. The common positive factors $\zeta_{\mathbb Q(\sqrt{165})}(3)$ and $\zeta_F(2)$ exceed 1. This calculation uses no conjectural period input.

```python
from fractions import Fraction as Q
from math import prod

def leg(a,p):
    x = pow(a,(p-1)//2,p)
    return -1 if x == p-1 else x

def chi(f,a):
    u,v,w = [leg(a,p) for p in (3,5,11)]
    plus = (0,1,0,-1,0,-1,0,1)[a%8]
    minus = (0,1,0,1,0,-1,0,-1)[a%8]
    return {8:plus, 165:u*v*w, 1320:plus*u*v*w, 24:minus*u, 440:minus*v*w}[f]

def b(f):
    return sum(chi(f,a)*(Q(a*a,f)-a+Q(f,6)) for a in range(1,f+1))

F,K = (8,165,1320),(24,165,440)
assert prod(F) == prod(K) == 1742400
assert tuple(map(b,F)) == (2,176,4944) and tuple(map(b,K)) == (12,176,824)
assert prod(map(b,F)) == prod(map(b,K)) == 1740288
assert [chi(f,7) for f in F+K] == [1,1,1,-1,1,-1]
for f,l,u in [(8,95788,95887),(1320,100198,100297),(24,100348,100447),(440,96068,96166)]:
    s = sum(Q(chi(f,a),a**3) for a in range(1,33))
    e = Q(1,2*32**2)
    assert l < 10**5*(s-e) < 10**5*(s+e) < u
assert 100348*96068 - 95887*100297 == 23053225 > 10**10//500
```

## 2. CONDITIONAL / PARTIAL / NUMERIC

### S0-X · ADMITTED for a single Stage 2 check of the abelian separation argument

`[implication | unchecked | class]` · `exec: false`. This proposed application connects a new release to a named open quantitative problem. It does not give Gate C credit or authorize a compute run. The specific check is the use of [01785, Thm 1.3, pp. 5–6](https://hexagonmath.org/pdf/2612.01785v1#page=5) on the real rational integrals below. Keep [01627, Thm 1.1(2a)](https://hexagonmath.org/pdf/2612.01627v1#page=4) as a separate premise only for recognizing nonzero values by the ideal of the functions.

Let $F_1,\ldots,F_r$ be abelian extensions of $\mathbb Q$ of degree at most $d$ and absolute discriminant at most $D$, with $r,d,D\ge1$ integers. For a nonzero $P\in\mathbb Z[T,Y_1,\ldots,Y_r]$ let $\delta$ be total degree **including** $T$ and $h$ the natural log of its largest absolute integer coefficient. Assuming 01785 Thm 1.3, for every **nonzero evaluation**,
$$
 |P(\pi,Z(F_1),\ldots,Z(F_r))|\ \ge\
 \exp\!\left(-\max(2,\delta,h,\log d)^{C(r,d,D)}\right).
$$
Here $C$ is the paper's proposed computable exponent for lex order and $r+1$ copies of the format $(5d,10d+2,5(D+d-1))$. Assuming also 01627 Thm 1.1(2a), nonvanishing follows if $P(\pi,Y)$ is outside the relation ideal of the zeta functions. In particular the difference polynomial works for arithmetically inequivalent fields. This answers a restricted version of Question 6.1 conditionally. The exponent may grow with the discriminant bound through the format. No numerical exponent, primitive-recursive rate or extension to all fields is claimed.

1. **Realization and convergence.** Use [abelian zeta factorization](https://www.math.ucla.edu/~sharifi/notes/iwasawa-ch04.html) into primitive Dirichlet factors, including the trivial character of conductor 1. For $s=2,3$, conductor $f$ and $u=x_1\cdots x_s$, integrate
   $$\frac{\sum_{a=1}^f\chi(a)u^{a-1}}{1-u^f}$$
   over $(0,1)^s$. Expanding the denominator gives $L(s,\chi)$ by $\int u^{j-1}dx=j^{-s}$ and absolute summability. Multiply over both weights and all characters on **disjoint** blocks to obtain one integral for $Z(F)$. Failure test — at $s=1$ the trivial character diverges. Inflating it to a larger modulus would also drop Euler factors.
2. **Rational coefficients.** Let $m$ be the exponent of $\operatorname{Gal}(F/\mathbb Q)$, so $m\le d$. Average the entire numerator over $\operatorname{Gal}(\mathbb Q(\mu_m)/\mathbb Q)$. Every automorphism permutes the characters with their conductors and hence only permutes blocks in the integral. Each monomial comes from a unique choice of the $a$'s. Its coefficient before averaging is zero or a root of unity, so the average is rational with numerator and denominator bounded by $\varphi(m)\le d$ in lowest terms. Failure test — for the cubic characters modulo 7 with $\chi(3)=\omega$ primitive, the joint average of $\chi(3)\overline{\chi(3)}$ is 1. Averaging separately gives $1/4$.
3. **Format.** By the [conductor–discriminant formula, Thm 16.1](https://www.math.iitb.ac.in/~dprasad/ant.pdf#page=38), $\prod f_\chi=|\Delta_F|$. Repeatedly using $a+b-1\le ab$ gives $\sum f_\chi\le D+d-1$. The denominator has degree $5\sum f_\chi$ and coefficients $\pm1$ on its support. The numerator costs no more. Pad to dimension $5d$ by unused unit intervals. The open cube takes $10d$ linear inequalities and the rational function two polynomials. Add $\pi=\int_0^1 4/(1+x^2)\,dx$ with the same padding. All inputs now use the **same** coefficient field $\mathbb Q$, and $\log 4<2$. Failure test — $F=\mathbb Q$ still requires the two denominators of combined degree 5 even at $D=d=1$.
4. **Separation.** Apply only the nonzero branch of 01785. The outside-ideal criterion is exactly where 01627 enters, via [01575, Cor 1.3](https://hexagonmath.org/pdf/2612.01575v1#page=4). Failure test — setting the same field twice and using $Y_1-Y_2$ gives zero. The finite example in §1 tests the opposite boundary.

**Limit and review target.** The critical dependency is the passage in [01785, Thm 5.4](https://hexagonmath.org/pdf/2612.01785v1#page=23) from fixed finite theory and marked charts to a format-wide exponent, including proof search from [Effective Zilber–Pink, Lemma 7.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex). Its §9 leaves primitive-recursive control open. The author describes a partial Lean formalization on p. 1. The global geometric realization, imported results and end-to-end algorithm remain outside that verification. [The prior dependency review](../wave-20/astra63_w20_hostile_audit_openai_math_382_384_0a7d702.md#L15-L26) also leaves the underlying preprints unaudited. The two special values do not compare individual critical-line orders in [Row 04](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L53) or supply the entire witnesses in [Row 10](../../statements_only/statements_only/DedekindConjecture.lean#L10-L21). In particular 01627 Q6.3 leaves the non-rational nonabelian block identification open.

### Earlier 13 Dec consequence · DEFERRED for Row 19

`[implication | unchecked | class]` · `exec: false`. [01634, Thm 1.1](https://hexagonmath.org/pdf/2612.01634v1#page=2) would let the [known large-coset argument](../../wiki/pages/10-verified-building-blocks.md#b65-untrimmed-moments-and-degree-sensitive-expansion) take **any fixed multiple** of $\log N$ in the rank, at an unpriced threshold. The positive-real hypothesis in its Thm 1.4 can be avoided for this weaker conclusion. This is earlier coverage within the requested calendar day, separate from the 19:46 release.

Use the nonempty sets and field of [Row 19](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L54). Write $t=n+1$, $k=2t$, and assume $A$ contains $A_0$ of size $a_0\ge |A|N^{-1/(8t)}$ in one coset of a subgroup of rank $R\le c\log N$, with fixed rational $c>0$. Take $\varepsilon=1/(8t(1+c))$. Let $M$ be the maximum of 1 and the proposed Thm 1.1 constants for 2 through $2k-1$ variables, degree bound $d$ and this $\varepsilon$.

Partition a signed additive energy tuple on $A_0$ into minimal zero sums. There are at most $k$ blocks because $0\notin A$. In each size-$j$ block choose a pivot in $A_0$. A pair then has at most one completion. For $j>2$ the remaining ratios solve a nondegenerate equation with coefficients $\pm1$ in rank at most $(j-1)R$. Thus
$E_k(A_0)\le {\rm Bell}(2k)(a_0M)^k e^{2k\varepsilon R}$.
Hölder on the dual of the generated additive group and Parseval give
$E(A_0,B)\le E_k(A_0)^{1/k}|B|^{1+1/k}$
by bounding the excess powers of the Fourier sum of $B$ by $|B|$. Cauchy–Schwarz now gives
$$|A+B|\ge\frac{|A||B|}{K N^{7/(8t)}},\qquad K={\rm Bell}(2k)^{1/k}M.$$
Hence the strict sum branch holds for $N>K^{8t}$. Pairings of opposite signs within a side show why a proof counting only cross-side pairings would fail. The all-block bound includes them.

**Wake condition.** For a rank-$c\log N$ slice of this size, exhibit constants with $K^{8t}<T_9(10^9t^2+d)$ from independently valid inputs. A general application also needs a proof that the product obstruction supplies such a slice or a substitute for it. The [verified geometric-coset argument](../wave-22/astra63_w22_triage_p6.md#L21-L46) treats a rank-one direction separately. No universal slice extraction is assumed.

### Goel publication and limit register

All IDs below are Hexagon **v1**, dated **13 December 2026** by publication time. The six number-theory manuscripts through 01609 have 12 Dec title pages. Their release times below come from Hexagon. Each link identifies the pinned bytes. The digest is the PDF SHA-256 for mathematical candidates and the landing HTML SHA-256 for excluded subjects. The records showed no new attached correction or withdrawal for the candidates. Author source and Lean links are metadata only. All mathematical imports in these tables have tag `[implication | unchecked | class]`. Each row tests only the specified mechanism. Shared premises and tests appear once.

#### New since 17:05 and earlier entries absent from the 17:05 digest table

| ID and time | Abstract and required input | Failure test and remaining step | Decision | PDF SHA-256 |
|---|---|---|---|---|
| [2612.01575v1](https://hexagonmath.org/pdf/2612.01575v1) 04:46:24 | Thm 1.1 and Cor 1.3. Mixed Tate period independence via motivic universality, orbit comparison and étale realization. | Independence of the extension classes is required. Repeating a class produces a linear relation. The qualitative result has no separation rate. | DROPPED alone. Dependency of 01627. | `b38b0a3b64872e0f5c6923d2023b84322e06a0f2600199f2a2efd81215a6bf2d` |
| [2612.01578v1](https://hexagonmath.org/pdf/2612.01578v1) 05:16:04 | Thm 1.3. For a principally polarized variety, compare the endomorphism discriminant to polarizations on its cube. Weak Bombieri–Lang enters the finiteness deduction. | An elliptic curve has one principal polarization class over the algebraic closure even as CM discriminants grow. The cube result cannot be applied to one copy. The square question is open in §7. No uniform Row 28 count. | DROPPED | `7ac83b341ac621980b7f43955d2809c9f12ec68a558d57501143cc9bc063b170` |
| [2612.01582v1](https://hexagonmath.org/pdf/2612.01582v1) 05:16:09 | Thm 1.1. A non-CM point and the period and Kummer inputs give transcendence degree at least five for the six modular quantities. | At a CM point the hypothesis fails. A single orbit supplies neither the multi-orbit derivative statement of Conj 6.1 nor a marked height. | DROPPED | `571fb74a4c5af3bee6e9c62b4384858cdcca75326ebdb7e5677f2b5d0991878e` |
| [2612.01604v1](https://hexagonmath.org/pdf/2612.01604v1) 07:16:17 | Thms 1.1–1.2. Bounded-degree truncated Vojta gives fixed-ramification counts. Cyclotomic ERH enters the self-duality density saving. | A fixed exceptional doublet can persist in a zero-density set. The theorem controls conductor counts and leaves individual orders open. | DROPPED | `9f68d4a38e6e2c6a7558052afd6a1ecbdf0816231a997eb3bb017be6a1eb9181` |
| [2612.01627v1](https://hexagonmath.org/pdf/2612.01627v1) 09:17:19 | Thm 1.1(2a). Opposite-parity values encode the zeta relation ideal, conditional here on 01575. Q6.1 requests quantitative separation. | Equal-at-2 fields in §1 test the parity restriction. The rate needs another input, and the individual nonabelian block step remains Q6.3. | Earlier premise of the one ADMITTED application. | `a35aff41c99082a9767d2ba881cd611d7fa5e5806ea4d5c5db0245f7cace9c98` |
| [2612.01636v1](https://hexagonmath.org/pdf/2612.01636v1) 09:17:32 | Lemma 2.4 and Thm 1.1. Linear detection compresses contact support. Truncated Vojta and locally minimal elliptic models enter the point count. | Allow a nonminimal model and good primes outside S can reappear in the charge. A count on minimal models gives no orbit height inequality. | DROPPED as separate work. Shared test below. | `0d268dc34009d190c85d59a76866083e6d345796d2e240785fbd476812f3d86b` |
| [2612.01634v1](https://hexagonmath.org/pdf/2612.01634v1) 09:17:38 | Lem 2.5, Thms 1.1, 1.4. Truncated Vojta on fixed pairs and a relative Wronskian give proposed subexponential nondegenerate counts at bounded field degree. | Dropping nondegeneracy allows x + (−x) + 1 = 1 with unboundedly many solutions. A large logarithmic-rank slice and a priced threshold remain necessary for the application above. | DEFERRED under the stated Row 19 trigger. | `75b77fd2062c0c96fd82a3c4b25f61c1dcd4d7765e1aeb70359b15c8936a2d24` |
| [2612.01765v1](https://hexagonmath.org/pdf/2612.01765v1) 19:00:29 | §§3–4 and 7. Connected orbit descent and Hodge–Tate weights classify effectiveness over the modular-and-Tate field under the period-monodromy input. Partial Lean companion v1.04. | For the Tate square, t is algebraic over k(t²) without belonging to it. Connected fibers matter. Raw critical values are restricted to nonzero values. No signed zero multiplicity or general period test. | DROPPED | `f31d7248f20c96ce4dd4e760206b6e7ba9f529afdda9dbd185d5c9adc2ea0fe7` |
| [2612.01785v1](https://hexagonmath.org/pdf/2612.01785v1) 19:46:45 | Thms 1.2–1.3 and 5.4. Presented absolutely convergent periods, common-field height, a fixed format and proof search give proposed ideal and nonzero-value bounds. Companion v1.18. | The zero polynomial evaluation, common-field and convergence boundaries are tested above. No elementary complexity bound. Review only the separation interface. | ADMITTED once with 01627. | `1702dc3c4d8cd2e57703b2b722e7ebedbdc251f5afaf698798d0095abbde5aff` |
| [2612.01795v1](https://hexagonmath.org/pdf/2612.01795v1) 20:30:38 | Thms 1–5, Cor 7.3. Genuine Siegel forms, Hilbert–Asai systems with twist restrictions, and a specified constant quotient give period independence and a relative transcendence-degree inequality. Paper label 1.23, Lean link v1.10. | A repeated twist cannot count as a fresh independent factor. A motive outside the generated constant category misses Cor 7.3. Even-degree all-prime Asai equality remains Conj 8.1. Neither critical-value effectiveness nor a period dimension controls signed orders. | DROPPED | `b95e617a16ff8dd8defe28a1506540f12746c84c427e1682f45298d90455e7fc` |

The two contact lemmas were checked against one another. With nonnegative costs bounded pointwise by $CH$, rank at most $R$ and support detected by nonzero linear maps, both retain at least $\delta(1-\delta)^R/2$ of the points with union cost at most $2C\min H/\delta$, $0<\delta<1/2$. Stack the maps into a block vector for 01634 Lemma 2.5. Conversely take coordinate projections in 01636 Lemma 2.4. On a subset the union shrinks and the minimum rises. The rank loss is essential to this screen — independent contacts of weight and height 1 permit only $2/\delta$ distinct indices in the retained set. No absolute compressibility is asserted.

#### Reobserved releases, unchanged against the [previous review](../wave-21/astra63_w21_intake_1705z_nonbrox.md#L44-L62) and its [01591 dependency](../wave-21/astra63_w21_intake_1705z_nonbrox.md#L115)

All twelve are NO-DELTA against those byte pins and DROPPED as fresh work. Preserve existing G25-PRICE, G28 and GH wake conditions.

| ID and time | Dependency, conclusion and failed transfer test | PDF SHA-256 |
|---|---|---|
| [2612.01591v1](https://hexagonmath.org/pdf/2612.01591v1) 06:30:39 | Truncated Vojta to generalized Szpiro, Cor 1.2(1). The base and bad-prime terms survive, with no orbit minimum by themselves. | `f04c2b7d61b6c870df25910219f3f4b913d6b150cfb9f67e1c7d971ea48f6e47` |
| [2612.01609v1](https://hexagonmath.org/pdf/2612.01609v1) 10:30:40 | Modular Schanuel under period and exponential inputs. Transcendence degree leaves the small normal unpriced. | `685ce875ed6ac62500cde993fb5cdaeec9711f9123212e9805527a005b035998` |
| [2612.01616v1](https://hexagonmath.org/pdf/2612.01616v1) 10:31:05 | Thms 1.1–1.2 consume Szpiro through dimension 8gd. The cover on a simple surface still needs the degree loss absorbed and the given ground-field mark in the archive metric. | `2814215db91cb82bdce27bb3b7d9ce1adfd622ab558126a37bd24976dd7ca9c8` |
| [2612.01622v1](https://hexagonmath.org/pdf/2612.01622v1) 10:31:28 | Subgroup transfer under period inputs on fixed abelian or moving Legendre sheets. No integral price for the selected point. | `e9f08bf1b244833eb984f40f5d1adc725b1e68d6026cf8bf4557f3cf8069c02c` |
| [2612.01638v1](https://hexagonmath.org/pdf/2612.01638v1) 10:45:31 | Mixed Tate and abelian period disjointness uses period comparison. A field intersection cannot certify an individual signed order. | `9b12fcf2a21f731e7919a22d35629a5f0f68d8a72e4c02852957af7123902df5` |
| [2612.01642v1](https://hexagonmath.org/pdf/2612.01642v1) 10:45:53 | The fixed algebraic case uses 01622. Independence of logarithms still lacks a uniform point-height estimate. | `03a9aa51624c998e21962e8efe1180a154440bbeb293c4f29e48374fd0db47c3` |
| [2612.01656v1](https://hexagonmath.org/pdf/2612.01656v1) 11:16:21 | Varying elliptic periods use period transfer. Varying a multiple of a mark keeps the curve fixed. | `e418a85009ec13a1848a12657e6af090b6a005f300b0776f9ac96eba648e3bc2` |
| [2612.01666v1](https://hexagonmath.org/pdf/2612.01666v1) 12:15:55 | Fixed tensor, family and frame. De Rham height still charges the Betti denominator and base height. A fixed projector misses a changing mark. | `13c96e8b13fc49856bcc36a46a243657a340d1935941a15b103778c530189e6d` |
| [2612.01670v1](https://hexagonmath.org/pdf/2612.01670v1) 12:16:51 | Truncated Vojta applied to rational maps includes a Lattès specialization. Degree dependence in §9 remains. | `86a75f7ae8a82267e424c36abb23f616c55ad144bbea550771f6c45f5857bcb4` |
| [2612.01683v1](https://hexagonmath.org/pdf/2612.01683v1) 14:45:35 | Thm 1.2(2) uses truncated Vojta. Fixing the dimension and degree leaves the bad support unbounded. | `651c89025e1269e7165f7fa5c604a24fe39af38e027f77ef1c7f861161a6f39f` |
| [2612.01686v1](https://hexagonmath.org/pdf/2612.01686v1) 14:45:51 | Uses 01666 and period inputs. A transcendence dimension does not price the archive slope. | `6c245192a53867ce16cd04982878ee603468d5b0dc551ec0836063fd41ac1153` |
| [2612.01690v1](https://hexagonmath.org/pdf/2612.01690v1) 14:45:55 | Bounded-degree Vojta yields dynamical results on projective space. No compact QM orbit inequality. | `e9b154a86a1e77d1a3cae2d9ef3c3e8444a88977aab0a7bc484ddcd135dc99f9` |

#### Other 13 December releases on the same author page

DROPPED at scope screen. Each record lies outside the stated consequence graph. The abstract and subject classification disclosed no archive premise, correction or dependent lemma for this intake.

| ID and time | Subject and exclusion | HTML SHA-256 |
|---|---|---|
| [2612.01576v1](https://hexagonmath.org/2612.01576v1) 05:15:38 | Geometric differentiation of integrals and halo functions | `b7ccdf34e3296e12848dd59ddb399cbbd5db5171f5f3728300f810714d47c1c3` |
| [2612.01598v1](https://hexagonmath.org/2612.01598v1) 07:15:45 | Fluid convection and heat loss | `6570c76efe146c0bca0376283f019e0a130de820170c40111cb2dc975ebb3385` |
| [2612.01629v1](https://hexagonmath.org/2612.01629v1) 09:16:39 | Equilateral sets in seven-dimensional Manhattan geometry | `06c6523ccd29aac4665b2222cce58a32c4713076f57fd5e19e87750505631dc4` |
| [2612.01675v1](https://hexagonmath.org/2612.01675v1) 13:30:42 | Quantum spin model | `86f41686021297271f453ac26223f121b9327d9cc09547ddf3294a22eb9b5d9f` |
| [2612.01696v1](https://hexagonmath.org/2612.01696v1) 15:30:24 | Smooth four-manifolds | `89acb50229bdbad3809b2c49115e6dce3d58274e5ff63d83608dad9cec73b3cd` |
| [2612.01720v1](https://hexagonmath.org/2612.01720v1) 16:30:47 | Quantum steering and Bell nonlocality | `0b5242f59b2eed44e1b2374d08085d48fe9b9cb5b6d67c9bed325313dab973ba` |
| [2612.01736v1](https://hexagonmath.org/2612.01736v1) 16:31:03 | Atomic Coulomb fluctuations | `d8bd662efc5b9bf8f367c187a5300b2b417f77ac49f1f66b20efb12d5502e6dc` |
| [2612.01781v1](https://hexagonmath.org/2612.01781v1) 19:45:41 | Quantum depolarization capacity | `88b7e19439620865356b4b2df803be6ce476852ea8fa4018a6fd9bffa83a735a` |
| [2612.01783v1](https://hexagonmath.org/2612.01783v1) 19:46:38 | Maxwell capacity in dimension three | `a794cebea88b705ce330fb16dcc13c30e761ede5a6a1fa206c2510f50317c8be` |

## 3. HUNCHES & UNEXPLORED BRIDGES

None.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

None newly refuted. The arithmetic example is a positive separation test on an existing collision. The unpriced exponent, critical-line gap and missing general coset cover are scope limits.

## 5. DO-NOT-REDO & KILL CRITERIA

- If a proposed separation argument averages factors individually, stop at the cubic test. If it applies a nonzero-value estimate before establishing nonvanishing, stop at the repeated-field test.
- If a proposed pole argument uses only positive integer values or a finite verified window, require control of all negative orders of the genuine twist before reconsidering it.
- If an unchanged source reappears with a different wrapper digest, compare its version, content and comment or revision IDs. Keep the existing Pasten card and JustRH pins until a substantive change.
- If a proposed sum-product transfer leaves $K$ unpriced or silently forces a large coset core, keep it off the printed row.

### Suggested changes to the watchlist

Keep all Git refs. Give Waterloo, Turchet and Goel explicit URLs from the source index. Track the Goel author list in addition to the rolling feed, with the last seen publication at 20:30:38 (01795v1), and retain the specific dependency 01785 Thm 1.3 → 01627 Q6.1 for restricted review. Record the 01634 wake condition above with no recurring work. Record MO question 518553, answer 519575 r2 and last comment 1356755 separately. Use the unversioned Pasten abstract for discovery and keep v1 for provenance. Distinguish the critical-parameter converse already in 1910.02821v5 from its unsupplied global pole hypothesis. Monitor both conversation and review-comment feeds on openai/math while Issues is disabled. No change was made to the watchlist.

### EE Feedback

- The instant pack surfaced the finite-window guard and kept conditional height implications separate from their premises.
- The compound query missed the Pasten card and the 17:05 review. Exact identifier and URL matching against staging and prior intakes would help.

The report digest below covers the UTF-8 body through the newline before the YAML fence. The handback contains the final file digest. The verifier digest covers the Python block in §1 including its final newline.

```yaml
completion_record:
  proved: "[theorem | unchecked | instance] Exact 32-term interval certificate for the stated biquadratic pair with equal zeta at 2 and Z(K) − Z(F) > 1/500. No archive promotion."
  open_assumptions: "[implication | unchecked | class] 01785 Thm 1.3 supplies the period estimate and 01627 Thm 1.1(2a) the separate nonvanishing implication. The 01634 rank bound uses truncated Vojta and lacks printed constants."
  hunches: "none"
  refuted: "none"
  do_not_redo: "Keep the existing Pasten card. Stop individual character averaging, zero-value separation and finite-window pole arguments at their scope tests."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — explicit rational format and a test pair for the abelian part of Question 6.1, with no signed-order conclusion."
  audit_needed: "Single check of the real format, joint character average and format-uniform exponent in 01785 Thm 5.4. Keep 01627 conditional."
  next_attack: "Test whether 01785 Thm 5.4 gives one exponent on the entire padded family, including denominator behavior at the cube boundary."
  deliverables_sha256:
    report: "attacks/wave-22/astra63_w22_intake_2055z_nongithub.md body dbab756f53dd80f77c0443b1b7a4932ec1505a2f54c181b43aefa7b59a67cd6e"
    verifier: "embedded Python in section 1 e8b9310635c5d617f172fa3fa2ae9de48c589ca15a03428d87356437c8eb6e09"
    sources: "sources.tsv e234069939718a5dd374fe37c1f824bdfe0296dd1decb9e0c3704ef6682cae98"
    inbox: "none"
```
