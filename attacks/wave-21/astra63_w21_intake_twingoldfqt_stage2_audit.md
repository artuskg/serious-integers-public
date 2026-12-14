# TwinGoldFqt · Wave 21 Stage B · Stage 2 mathematical intake

**Decision.** Retain the complementary trace argument, the prime-power Kummer comparison and the quadratic circuit bound in their stated domains. The unchanged characteristic-zero derivative transfer fails. Preserve the additive obstruction. **No wall is cleared.** At a fixed ordinate, even the entire order vector on every order-five subgroup can agree for two packets with opposite answers to triplet positivity. Section 4 gives the pair and the missing scalar inequality.

## Scope and evidence

- **Primary source L.** Jared Duker Lichtman, [A short proof of the twin prime and Goldbach conjectures over $\mathbb F_q[T]$](https://github.com/primitiveprime/TwinGoldFqt/blob/67d6ad6bf08ec995e388916cc9f79ba55e717019/TwinGoldFqt.pdf), 12 December 2026. Main at `67d6ad6bf08ec995e388916cc9f79ba55e717019`, parent `80c8638e62ef255e43f29955bab0b092549fde6e`. Two commits, README then PDF only. No separate limit register, supplement or correction in that tree. Zero PRs and issues per supplied Stage 0. No previous filename or pin hit under `history/` or the live errata at intake.
- Rechecked the checkout, extracted text against `pdftotext -layout`, and rendered all six pages. L numbers below count the 437 newline-delimited lines of that extraction, including page breaks. [README](https://github.com/primitiveprime/TwinGoldFqt/blob/67d6ad6bf08ec995e388916cc9f79ba55e717019/README.md) 425 B SHA-256 `19ae4d844c8ed9564192606c1cc17896b123c9b29b8a31243eb2cfe5deb6da55`. PDF 126,431 B `8e99933b5341608c118005f0a9f4b3bfb9abfd68be70320e2bec905c5ffee96c`. Layout text 34,162 B `ae8d62c8a95cf0382692fd41e614ea842448a3932d5ad0daa8726c595150895e`.
- **M** denotes Sol’s supplied extraction memo “TwinGoldFqt — relevance to Serious Integers”, §§1–8. Several inline symbols and the histogram in §2D are missing in the transmitted text. We reconstruct only what the formulas and replay support. No assertion of byte equality to a mirror, novelty, or priority. M §§2A, 2C, 4, 5 and 7 already warn about the missing signs, heights and depths. The negative tests below concern proposed extensions. Neither source announces an integer proof.
- **Limit register.** L4–29, 48–62, 110–121, 296–297, 410–419 prove or discuss a function-field problem. Theorem 1 states the weighted twin-prime asymptotic for odd $q=p^f>(600ep)^2$, monic degree $n$, uniformly for $0\ne h$ of degree $<n$. L19–21 describes Goldbach as an adaptation. The requested review covers Proposition 1, Lemmas 1–3, the derivative step and the transfer claims. It uses standard étale finiteness, trace, base change, weak Lefschetz and weight theorems as inputs. It does not independently prove every citation, the Goldbach adaptation or a number-field analogue.
- **Local pin.** Archive and wall references resolved at `15cd326f70a70e43882317b22deafe46ca3c40b6`, including [the current guards](../wave-20/ACTIVE_ERRATA.md#L181-L183) and [the cyclic test](../wave-20/ACTIVE_ERRATA.md#L192). The shared checkout advanced from `c26fa28` during review. The archive tree stayed `8c3d5478ea29beb686fda26c93088e09b2f1e045`. Two parallel reviewers inherited same-family AI, one on Wall 2, one on Walls 1 and 3. Same-lineage checks do not supply independent cross-family promotion. No builds, external imports or closure credit. Gate C and Gate D deltas each 0/6 anchors and 0/41 files.

### Funnel v4.1 disposition

Apply the *intake rules* *(private archive)* and [three current obstacles](../wave-20/FIVE_BIN_FRONTIER.md#L13-L17). ADMITTED means preservation or scoped mathematical reuse in quarantine. The wall decisions concern the specified implications only. Concrete `wake_condition` entries appear in §2 and Appendix A.

| Input | Scoped disposition | Wall test |
|---|---|---|
| I · M §2A, L Proposition 1 | **ADMITTED** for support and total multiplicity | **DEFERRED** for signed global control. **REFUTED** if just the two absolute bounds are supposed to force the sign. |
| II · M §§2B–D, L Lemma 3 | **ADMITTED** with the local character orders, descent and tail range in §1.3 | **DEFERRED** for an arithmetic comparison. **REFUTED** as a sign test from order-five restrictions alone. |
| III · M §4, L Lemma 2 | **ADMITTED** for smooth complete intersections with counted gates | **DEFERRED** for priced arithmetic transport. **REFUTED** as a height or marked-depth bound from topology alone. |
| IV · M §4, L316–337 | **ADMITTED** as a characteristic-$p$ identity | **REFUTED** for the same derivative fibres in characteristic zero. |
| V · M §3 | **ADMITTED** as a counterexample | Arbitrary trace-function comparison **REFUTED**, even with punctures and zero local means. |

**S0-C** admits custody, the numerical correction, character descent, the scheme guard and the counterexamples. No recurring compute follows. **S0-X** considered the common-observable principle in M §6. Its falsification test asks whether the two norm budgets fix the orientation. M §2A itself says the elementary pole argument cannot, and §4 below exhibits the loss. No separate wildcard slot. The **S0-W** comparisons follow with paired quotations. Mathematical typography is normalized from the PDF.

### S0-W paired interfaces

**I–II, Wall 2.** L26–28, “Namely, we compare two trace formulae for a common difference of progression sums. Then the root cover bounds the size of the remaining Frobenius eigenvalues, and the unit group bounds their total multiplicity.” L354–356, “The square root of the product of the linear factors in the characters gives a quadratic Kummer local system $\mathcal L$ on $X$ with the required traces, since $\eta_P=\eta_q\circ N_{k_P/\mathbb F_q}$.” The [Row 04 conclusion](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L51) for each nontrivial irreducible includes

```lean
    ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)
```

The [Row 10 clauses](../../statements_only/statements_only/DedekindConjecture.lean#L10-L22) require entire witnesses for both quotients.

```lean
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s
```
```lean
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s
```

**III, Wall 1.** L239–246, “Let $V\subset\mathbb A^N$ be smooth of pure dimension $d=N-r$, cut out scheme-theoretically by $r$ equations of degree at most two over an algebraically closed field of odd characteristic.” The [Row 18 hypothesis and conclusion](../../statements_only/statements_only/EffectiveSubspace.lean#L61-L68) include both inequalities.

```lean
    (hle : leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x))
    (hlt : singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x),
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)
```

**IV, Wall 1.** L316–317, “Since the kernel of differentiation consists of $p$th powers, $W=r+s^p$, $\deg s<t=\lceil d/p\rceil$, gives $q^{d-t}$ fibers of size $q^t$.” [Row 02](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L40) quantifies over natural numbers.

```lean
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)
```
```lean
def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)
```

**II–III, Wall 3.** L356–357, “For $t\ge\dim X$ the means agree by the Chinese remainder theorem.” L191–193, “For $\nu\ge2$, $d_\nu$ changes the row from $v$ to $v-\nu+1$ and commutes with $[L]$, so it vanishes.” M §5 asks whether these family tools recover a marked point. The [Row 25 clause](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L377) includes

```lean
def LangSilverman : Prop := ForAllData fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, Generates {P} → Below A (B * c.canon P)
```

The other conjuncts are `OverGround` and `HeightGap`. None of these number-field clauses is asserted by L.

## 1. LOAD-BEARING PROVED

### 1.1 Two realizations of one sequence

**PROVED-FULL [implication | independent_audit | class]** (L7–8, 24–29, 48, 114–221, M §2A). Take $q=p^f$ with $p$ odd, $q>(600ep)^2$, $J=\lfloor101n/200\rfloor$, $1\le m\le J$, $g$ monic squarefree of degree $m$, $a,b$ units modulo $g$, $D=n-m$ and $\delta=\frac12\log_q(\sqrt q/(600ep))$. For $s\ge1$, let $S_a(s)$ sum $\Lambda_{q^s}$ on the monic degree-$n$ members of that class over $\mathbb F_{q^s}$. Proposition 1 gives $S_a(1)=q^n/\phi(g)+O_q(q^{(1-\delta)D})$. The same extension-degree sequence occurs twice. The following checks explain the inputs needed for the estimate.

1. **Ordered roots, L123–135.** The coefficient base $B_a$ is $\mathbb A^D$ by $F=a+gH$ with $H$ monic. The ordered-root scheme records *all* tuples with product polynomial $F$, allowing coincidences. Its coordinates are integral over the coefficient ring, so the finite type cover is finite. Twist by an $n$-cycle $\sigma$. A fixed tuple is determined by a root and its successive $q^s$-powers, possibly in reverse order under the Frobenius convention. A point of orbit length $d\mid n$ gives $P^{n/d}$ and exactly $d$ choices. Other polynomials give zero. Trace on the permutation twist therefore gives $S_a(s)=\sum_i(-1)^i\operatorname{Tr}(\sigma\mathrm{Fr}^s\mid H_c^i(X_a,\mathbb Q_2))$ with geometric Frobenius. Étaleness of the root map on the discriminant is unnecessary. Count a repeated root once in a fixed tuple's starting slot.
2. **Boundary, L133–160.** Interpolate $a(t)=(1-t)a+tb$. Remove the zeros of the finitely many nonzero functions $a(t)(\alpha_j)$ for the distinct geometric roots of $g$. The resulting $C$ is geometrically connected and affine, contains both endpoints and works also for $a=b$. In $(\mathbb P^1)^n\times C$, the $m$ product equations impose exactly the congruence on the affine chart by squarefreeness. Their proper zero scheme suffices for the open/closed triangle. At infinity there must be at least one slot at each $\alpha_j$. Fix the *exact* disjoint sets $I_\infty,I_j$ of these slots. The stratum is $Z_0\times C$. In the indicated affine charts set $v_i=1/x_i$ and $y_i=\alpha_j-x_i$. The equations become
   $$
   \prod_{i\in I_j} y_i=e_j\prod_{i\in I_\infty}v_i,\qquad
   e_j=\frac{a(t)(\alpha_j)}
   {\prod_{i\in I_\infty}(\alpha_jv_i-1)\prod_{i\notin I_j\cup I_\infty}(\alpha_j-x_i)}.
   $$
   Each $e_j$ is a unit along the entire stratum. Dividing a selected $y_i$ per $j$ by $e_j$ fixes that stratum. All cross derivatives of the unit factors there are multiplied by zero. The ambient Jacobian determinant is $\prod e_j^{-1}$, giving an étale pullback of the constant model pair with open part $\prod v_i\ne0$. The chart and selected slots work along the whole stratum. This matters because pointwise trivializations alone need not identify the restriction globally.
3. **Lisse boundary and the cutoff, L154–170.** With $u$ open and $z$ boundary, étale base change and smooth base change along the product identify the restriction of $z^*Ru_*\mathbb Q_2$ with a pullback from $Z_0$. Compact pushforward of each stratum gives geometrically constant cohomology by Künneth. The boundary is proper over $C$. Localization and stability under kernels, cokernels and extensions give lisse cohomology of $K=R(\bar fz)_*z^*Ru_*\mathbb Q_2$ with a filtration by geometrically constant quotients. Extensions can have unipotent monodromy. For the affine root family $f$, affine étale charts of the geometric base have affine inverse images of dimension at most $D+1$. Artin vanishing, applied first with finite coefficients and then with finite-type adic cohomology, kills $R^if_*$ above $D+1$. Generic base change and the affine generic fibre of dimension at most $D$ make $R^{D+1}f_*$ punctual. Its map to the lisse $\mathcal H^{D+1}K$ is zero because a lisse sheaf on this smooth curve has no punctual subsheaf. Thus $R^if_!\simeq\mathcal H^{i-1}K$ for $i>D+1$, including $i=D+2$.
4. **Trace cancellation, L164–170.** The strata may be permuted. Instead take successive geometric monodromy invariants on the lisse sheaves, an exhaustive canonical filtration by the preceding unipotence. It is stable under both $\sigma$ and arithmetic descent. On the graded pieces the two rational endpoints give the same Frobenius and commuting permutation traces. The high degrees cancel. In low degrees Deligne's compact-support upper weights give
   $$
   |A_s|=|S_a(s)-S_b(s)|\le C_{n,g,a,b}\,q^{s(D+1)/2}.
   $$
   A fixed complex embedding is understood. The finite order of $\sigma$ changes no absolute values. The sum of the low Betti numbers at both endpoints is a finite constant independent of $s$, with no uniform price required.
5. **Units, L171–185.** The universal group $\pi:G_a\to B_a$ is the open invertibility locus in the rank-$n$ algebra bundle. A fibre with $r'$ distinct roots is, as a variety, $(\mathbb G_m)^{r'}\times\mathbb A^{n-r'}$ by residue units and nilpotent coefficients. Projection to the residue tori gives the ordinary cohomology, with the roots permuted. By duality $E_j=R^{2n-j}\pi_!\mathbb Q_2(n-j)$ has stalk $\bigwedge^j$ of the permutation representation, zero for $j>r'$. Indeed the degree-$j$ torus classes carry twist $(-j)$, canceled after duality and the displayed twist. Thus $\sum_j(-z)^j\operatorname{Tr}(\mathrm{Fr}^s\mid E_{j,F})=\prod_{P\mid F}(1-z^{\deg P})$ over the extension field. Minus its derivative at 1 is $\Lambda_{q^s}(F)$. Summing gives
   $S_a(s)=\sum_{u,j}(-1)^{u+j+1}j\,\operatorname{Tr}(\mathrm{Fr}^s\mid H_c^u(B_a,E_j))$.
6. **Power map, L187–194.** For integer $L>1$ prime to $p$, the derivative $Lu^{L-1}$ is a unit. Use the trace $R[L]_!\mathbb Q_2\to\mathbb Q_2$ and $\pi[L]=\pi$. Global finiteness of this map across changing root counts is unnecessary. On geometric fibres it is dual to pullback in ordinary degree $2n-v$ up to twist. Pullback multiplies torus $H^1$ by $L$, so the trace on $R^v\pi_!$ is the scalar $L^{2n-v}$ stalkwise and hence as a sheaf. Each compact Leray differential $d_\nu$ for $\nu\ge2$ changes $v$ to $v-\nu+1$ and commutes with the endomorphism. The scalars are distinct in $\mathbb Q_2$, so successively all differentials vanish. Dimensions at $E_\infty=E_2$ give $\sum_j b_c(B_a,E_j)=b_c(G_a)$. A splitting of the filtration is unnecessary.
7. **Cost, L195–205.** For a unit $P$ of degree $<n$ modulo $F$, the unique inverse representative $Q$ and quotient $W$ solve $PQ-FW=1$ with both degrees $<n$. This is functorial over base rings by the adjugate inverse on the determinant open and monic division. Coefficients through $2n-1$ give $2n$ equations of degree at most two in $D+3n$ variables. The top equation forces $W_{n-1}=0$. The graph is smooth of dimension $D+n$, including at repeated-root $F$. Section 1.2 yields $b_c(G_a)\le2^{2n}\binom{D+3n+1}{2n+1}\le2^{D+5n+1}$.
8. **Poles and averaging, L206–221.** Group *equal* eigenvalues across both traces, then omit zeros. Even Jordan blocks contribute only algebraic multiplicity to the traces of powers. Thus $A_s=\sum_\alpha c_\alpha\alpha^s$ with **sum** $\sum_\alpha|c_\alpha|\le n(b_c(G_a)+b_c(G_b))\le n2^{D+5n+2}$. The PDF's summation sign at L206 matters. The power series is holomorphic on $|z|<q^{-(D+1)/2}$. Its rational expression $\sum_\alpha c_\alpha\alpha z/(1-\alpha z)$ has distinct poles at $1/\alpha$ when $c_\alpha\ne0$. Therefore $|A_1|\le n2^{D+5n+2}q^{(D+1)/2}$. The logarithmic derivative of $(1-qz)^{-1}$ gives total mass $q^n$. Removing the prime powers supported on $g$ costs $E_g(n)=\sum_{P\mid g,\ \deg P\mid n}\deg P\le m$. Average over units. Since $D\ge0.49n$ and $2^{1+500/49}<1800e\le600ep=\sqrt q\,q^{-2\delta}$, the error is $O_q(nq^{(1-2\delta)D}+m/\phi(g))=O_q(q^{(1-\delta)D})$. The slack absorbs $n$.

No material gap found in this chain under the cited inputs. A nonsquarefree modulus would require jet conditions at the roots. For $g=T^2$, evaluating at zero alone loses the linear coefficient. A nonunit endpoint can make $e_j$ vanish.

### 1.2 Hyperplanes, quadrics and compilation

**PROVED-FULL [theorem | independent_audit | class]** (L226–237). Over an algebraically closed field of characteristic $p\ne\ell$, for the complement of at most $s$ affine hyperplanes, degree $i$ cohomology with $\mathbb F_\ell$ coefficients is spanned by products of degree-one Kummer classes and has dimension at most $\binom si$. Identify the geometric Tate twist by a choice of primitive root, with no arithmetic trivialization implied. Delete a distinct hyperplane $h=0$, obtaining $U'$ with $Z=U'\cap\{h=0\}$. The localization sequence has terms $H^i(U')\to H^i(U)\to H^{i-1}(Z)(-1)$. A product of defining classes on $Z$ lifts from $U'$ and is the residue of $[h]$ times its lift because the zero is simple. Induction and Pascal give both claims. Omit duplicates and empty restrictions. Characteristic $\ell$ would destroy the étale Kummer input.

**PROVED-FULL [theorem | independent_audit | class]** (L239–293). For smooth affine $V\subset\mathbb A^N$ of pure dimension $d=N-r$ cut out scheme-theoretically by $r$ equations of degree at most two over an algebraically closed field of odd characteristic,
$$
 b_c(V)=\sum_i\dim H_c^i(V,\mathbb Q_2)\le 2^r\binom{N+1}{r+1}.
$$

- **L248–258.** General smooth affine flag sections $V_j$ of dimension $j$ exist by Bertini. [Katz, Appendix A, Cor. A.5, pp. 219–220](https://web.math.princeton.edu/~nmk/old/ACT.pdf) applies to the separated quasi-finite locally closed immersion in projective space and the perverse shifted constant sheaf $\overline{\mathbb Q}_2[j]$. It gives isomorphisms below $j-1$ and injection at $j-1$. Iteration gives $H^k(V)\hookrightarrow H^k(V_k)$ for $k\le d$. Higher ordinary groups vanish by affineness. Duality reduces the cost to the middle compact cohomology of each $V_k$.
- **L259–266.** In $m=r+k$ affine variables join the degree-two homogenizations to $r$ diagonal quadrics in $\mathbb P^m$ with every $r$ columns independent, possible over the infinite geometric field. A solution has at least $r+1$ nonzero entries. The active columns times $2x_i$ give full rank also at $x_0=0$ on the boundary itself, empty if $k=0$. Rank-drop images for projective family and boundary are closed by properness and miss 1, thus finite. On the connected good open the two smooth proper cohomologies and their restriction maps are lisse with constant ranks. Localization identifies the **dimensions** of affine compact cohomology at the diagonal and geometric generic fibres.
- **L268–274.** Infinity at 0 may be bad. Euler's identity in $x_0=1$ puts the affine bad parameters inside the projective bad set. Delete *only* parameters with an affine rank drop, retaining 0 and 1. The curve $B$ and total space are affine, with smooth total dimension $k+1$ by the relative Jacobian. Fibre Artin vanishing and duality give $R^i\pi_!=0$ below $k$. Total-space duality gives $H_c^k(\mathcal V)=0$. The compact Leray edge then gives $H_c^0(B,\mathcal H)=0$ for $\mathcal H=R^k\pi_!$. The kernel of $\mathcal H\to j_*j^*\mathcal H$ off a dense lisse open has finite support. A nonzero kernel would contribute compact sections. Hence the special stalk injects into $(\mathcal H_{\bar\eta})^{I_0}$, bounded in dimension by the generic stalk. No equality or smooth proper specialization at 0 was assumed.
- **L275–290.** Coordinate squaring finite over the affine $k$-plane of the diagonal equations splits the pushforward over $\mathbb Q_2$ into constant and sign pieces per coordinate. At zero the sign stalk is zero. This splitting uses $1/2$ and precedes integral reduction. Proper base change yields summands $H_c^k(U_S,\mathcal L_S)$. Duality and the integral rank argument of §1.3 for the dual sign lattice bound these by $\dim H^k(U_S,\mathbb F_2)\le\binom{|S|}k$, also valid for an empty open. Thus $\sum_S\binom{|S|}k=2^{m-k}\binom mk$ by marking a $k$-subset. Summing $2^r\binom{r+k}k$ over $0\le k\le d$ proves the result. Characteristic two invalidates both the diagonal Jacobian and the étale sign argument.

**PROVED-FULL [implication | independent_audit | class]** (M §4). Let the original ideal have the stated $r$ generators, smooth quotient of pure codimension $r$. Use a division-free acyclic straight-line program with $s$ auxiliary nodes $g_j=Q_j(x,g_{<j})$ of total degree at most two, and $r$ outputs of degree at most two in the enlarged variables representing those generators. Count every needed node. Successive substitution induces an inverse on coordinate rings to projection, over any base algebra. The gate block of the Jacobian is unit lower triangular. Eliminating it gives the original Jacobian by the chain rule, of rank $r$ along $V$. Therefore the graph has rank $r+s$, dimension $N-r$, and is scheme-theoretically a complete intersection. Smoothness and dimension are unchanged. After geometric base change in odd characteristic,
$$
 b_c(V)\le 2^{r+s}\binom{N+s+1}{r+s+1}
          =2^{r+s}\binom{N+s+1}{N-r}.
$$
A graph for $y=x^4$ uses $z=x^2,\ y=z^2$ and a unit $(z,y)$ minor. A set-theoretic reading fails already at $x^2=0$ with reduced locus a smooth point but zero differential. Redundant equations, uncharged higher-degree outputs, or a division allowed at a zero denominator also fall outside this implication. The bound prices the graph, with no elimination-height conclusion.

### 1.3 Short versus complete means for one prime-power character group

**PROVED-FULL [theorem | independent_audit | class]** (L338–379, M §2B, with descent made explicit). Let $q=p^f$, $\ell\ne p$ prime, $a,t\ge1$ integers. For finitely many distinct monic irreducibles $P$ let $d_P=\deg P$, $k_P=\mathbb F_q[T]/P$, $C_P\subseteq k_P$. For each $c\in C_P$ choose a homomorphism $\chi_{P,c}:k_P^\times\to\mu_{\ell^a}$, allowing the trivial one. Put $u_P=0$ on $C_P$ and $u_P(x)=\prod_{c\in C_P}\chi_{P,c}(x-c)$ elsewhere. At all other primes put $u_P=1$. Set $b=\sum_{C_P\ne\varnothing}d_P$, $M=\sum_P d_P|C_P|$ and $\langle u_P\rangle=|k_P|^{-1}\sum_{x\in k_P}u_P(x)$. Then
$$
 E=\left|q^{-t}\sum_{\deg v<t}\prod_P u_P(v\bmod P)-\prod_P\langle u_P\rangle\right|
 \le 2\sum_{i\ge t-1}\binom Mi q^{-i/2}.
$$
Here $v$ runs through **all** coefficient vectors including zero. For $t\ge b$ the means agree exactly. If $1\le t<b$ and $M/t<\sqrt q/e$, the last bound is at most $2\sqrt q(eM/(t\sqrt q))^t$. Uniform exponential decay needs $M/t\le R<\sqrt q/e$ with fixed $R>0$. This lemma alone needs no large-$q$ twin-prime hypothesis. For the printed quadratic case take $\ell=2,a=1$ and odd $p$. One prime $\ell$ works throughout a product. This argument gives no simultaneous reduction of characters of unrelated prime orders.

**Descent, L352–357.** Write $X=\prod_{C_P\ne\varnothing}\operatorname{Res}_{k_P/\mathbb F_q}(\mathbb A^1-C_P)$. Its geometric factors are lines indexed by the roots $\alpha$ of the active primes, with each puncture transported by the corresponding embedding. Let $U\subset\mathbb A^t$ be the inverse image of $X$ under evaluation. Both are smooth, of dimensions $b,t$. Their rational points implement the complete and restricted sums since forbidden points contribute zero. The CRT map is onto with fibres of size $q^{t-b}$ for $t\ge b$, including $b=0$.

The condition $p\ne\ell$ is $\gcd(q,\ell)=1$. The actual order $m_{P,c}$ must divide $\gcd(\ell^a,q^{d_P}-1)$ by cyclicity, and that suffices. In particular exact order five is impossible in characteristic five or at a degree-one prime with $5\nmid q-1$. A smaller order or a pure indicator imposes only its own requirement. In L, $\eta_q(Nx)=x^{(q^{d_P}-1)/2}=\eta_P(x)$. For higher order a pullback of a base character by norm requires the order to divide $q-1$. Repeating the same exponent at every conjugate in the nonsplit case would generally fail.

Instead on $T_P=\operatorname{Res}_{k_P/\mathbb F_q}\mathbb G_m$ take the Lang torsor $F_q(y)y^{-1}=x$ with $F_q$ the $q$-power Frobenius endomorphism of the torus. Its finite étale kernel is $T_P(\mathbb F_q)=k_P^\times$. In geometric coordinates the equations $y_{i-1}^q/y_i=x_i$ with indices modulo $d=d_P$ give
$$
 y_0^{q^d-1}=x_0\prod_{i=1}^{d-1} x_i^{q^{d-i}}.
$$
Thus the conjugate exponents are $q^{-i}$ modulo the actual order, up to a common inverse convention. The equations also directly exhibit finiteness and étaleness. At a rational point arithmetic Frobenius translates a lift by $x$. Associate the one-dimensional character with the inverse convention for **geometric** Frobenius so the trace is $\chi_{P,c}(x)$. Pull back by $x\mapsto x-c$ on the restricted torus domain and tensor over all pairs. This defines a rank-one arithmetic local system, including when $q\not\equiv1\bmod\ell^a$. One associates a representation of the torsor group directly, with no integral projector dividing by its order. Equivalently tensor-induce around the Frobenius orbit, where one full cycle has local trace $\chi_{P,c}$ once. The image lies in $\mu_{\ell^a}$ and is pure of weight zero. The proof gives descent of the comparison, with no asserted descent of a chosen ordinary base-field Kummer character.

**Low-degree comparison, L358–366.** Work over the geometric field. A punctured line has degree-one basis given by its punctures and no higher ordinary cohomology. Künneth gives products from distinct factors as a basis on $X$. Lemma 1 from §1.2 makes restriction onto in every degree. Products using one factor twice vanish by pullback from the line. For $i<t$, choose $i$ distinct evaluation sites with one hyperplane at each. Vandermonde interpolation gives a transverse affine intersection of dimension $t-i$. No other hyperplane contains it, since another value at the same site is disjoint and an additional site gives $i+1\le t$ independent evaluations. At a geometric point avoiding all remaining hyperplanes, ordered iterated residues single out the chosen basis product with value one, up to the chosen order of the cup factors. This proves injectivity below $t$ and both geometric Betti bounds $\binom Mi$. At degree $t$ additional hyperplanes can pass through the unique solution.

**Integral lift, L365–371.** Use $O=\mathbb Z_\ell[\zeta_{\ell^a}]$, $E_\ell=\operatorname{Frac}(O)$ and $\varpi=1-\zeta_{\ell^a}$. The shifted cyclotomic polynomial is Eisenstein, $\ell$ is a unit times $\varpi^{\phi(\ell^a)}$, and $O/\varpi=\mathbb F_\ell$. For $\ell^a=2$ the uniformizer is 2. On the geometric space both the lattice $\mathcal L_O$ and its dual reduce to the constant system. The coefficient sequence in the adic sense, equivalently the derived reduction triangle, is
$$
 0\to\mathcal L_O\xrightarrow{\ \varpi\ }\mathcal L_O\to\mathbb F_\ell\to0 .
$$
It comes from a free rank-one lattice. Multiplication by $\varpi$ on each finite quotient separately need not be injective. Nor does reduction modulo $\ell$ generally yield the residue field.

For $Y=X,U$, standard constructible prime-to-$p$ étale finiteness on separated finite-type schemes gives finitely generated $O$-cohomology. One can also apply compact-support finiteness and smooth duality. The shifted restriction cone $R\Gamma(X,U)=\operatorname{Cone}(R\Gamma X\to R\Gamma U)[-1]$ inherits finiteness by its exact sequence. Reduction gives
$$
 0\to H^j_O/\varpi H^j_O\to H^j_{\mathbb F_\ell}\to H^{j+1}_O[\varpi]\to0
$$
on each space and the cone, for either lattice. Consequently $\dim_{E_\ell}H^j_{E_\ell}=\operatorname{rank}_O H^j_O\le\dim_{\mathbb F_\ell}H^j_{\mathbb F_\ell}$. Torsion can only add dimensions on the residue side. There is no ramification-degree multiplier. Relative mod-$\varpi$ cohomology vanishes for $j<t$, so Nakayama kills integral relative cohomology there. For the **dual** rational twist the restriction is Frobenius-equivariantly an isomorphism for $i<t-1$ and injective for $i=t-1$. One cannot automatically cancel that last degree.

**Weights and tail, L372–379.** For either space $Y$ of dimension $h$, the normalized trace is
$$
 q^{-h}\sum_{y\in Y(\mathbb F_q)}\operatorname{Tr}(\mathrm{Fr}_y\mid\mathcal L)
 =\sum_i(-1)^i\operatorname{Tr}(\mathrm{Fr}^{-1}\mid H^i(Y,\mathcal L^\vee)).
$$
Duality pairs the term with $q^{-h}H_c^{2h-i}(Y,\mathcal L)$ in the trace calculation. Its weights before normalization are at most $2h-i$, hence each normalized eigenvalue has modulus at most $q^{-i/2}$. Cancel below $t-1$ and charge each remaining dimension once per space. This gives exactly the asserted upper bound with factor two. It is not asserted optimal. Injection already allows a single charge at $t-1$, and affineness kills $H^i(U)$ above $t$.

For $1\le t<b\le M$, $x=q^{-1/2}$, $z=t/M\ge x$,
$$
 2\sum_{i\ge t-1}\binom Mi x^i
 \le 2(x/z)^{t-1}(1+z)^M
 \le 2\sqrt q\,\frac tM\left(\frac{eM}{t\sqrt q}\right)^t
 \le 2\sqrt q\left(\frac{eM}{t\sqrt q}\right)^t.
$$
The discarded factor $t/M$ helps. The comparison needs $z\ge x$, while decay requires $ez^{-1}x<1$ and uniform decay a fixed margin. At $t\ge b$ use CRT directly, especially if $M=0$. Outside the range one cannot chain the two bounds indiscriminately, e.g. $q=11,t=1,M=25$ gives $2(1+11^{-1/2})^{25}>50e$. For $M/t\le R<\sqrt q/e$ the decay exponent is $\log_q(\sqrt q/(eR))$. No algebraic error in L377–379 or the scoped M §2B budget was found.

**Additional deduction [implication | unchecked | class].** The same argument gives a sometimes smaller bound. Let $b_j^0(Y)=\dim H^j(Y,\mathbb F_\ell)$. Surjectivity in *all* degrees above means the dimension of the mod-$\varpi$ relative group is $b_j^0(X)-b_j^0(U)$. Apply the integral rank bound directly to this cone. The normalized difference up to sign is its alternating inverse-Frobenius trace with dual coefficients. Each degree $j$ is an extension of a subspace of $H^j(X)$ by a quotient of $H^{j-1}(U)$ with the dual twist, hence bounded per eigenvalue by $q^{-(j-1)/2}$. It follows that
$$
 E\le \sum_{j\ge t}(b_j^0(X)-b_j^0(U))q^{-(j-1)/2}
 \le \sqrt q\sum_{j\ge t}\binom Mj q^{-j/2}
 \le \sqrt q(eM/(t\sqrt q))^t
$$
where only the last inequality requires the tilt range. For three distinct lines through the origin in two variables, $U\simeq\mathbb G_m\times(\mathbb P^1-\{\text{three points}\})$ by trivializing the tautological bundle off one removed point. The two Poincaré polynomials are $(1+z)^3$ and $(1+z)(1+2z)$, giving $q^{-1/2}+q^{-1}$. This refinement is separate from the requested audited comparison and awaits a distinct-lineage check.

### 1.4 Exact order-five replay and the class statistic

**EXACT-COMPUTED [theorem | independent_audit | finite_test]** (M §2D). Normalize $\chi(2)=\zeta_5=\exp(2\pi i/5)$ and $\chi(0)=0$. For $v=A+BT$ the bins count the phase of $\chi(A)\chi(A+B)\chi^3(A+2B)$. The independent mean is zero. The three zero lines have just the origin in common, hence $3q-2$ zeros. The quoted 301 forces $q=101$ in this model.

| $q$ | bins for $\zeta_5^0,\ldots,\zeta_5^4$ | zeros | magnitude | L(6) | M exponential |
|---|---|---:|---:|---:|---:|
| 11 | 40, 0, 10, 20, 20 | 31 | 0.27410122 | 2.40934286 | 10.02547908 |
| 101 | 1800, 2600, 1900, 2200, 1400 | 301 | 0.09851853 | 0.65839863 | 3.30857353 |

The first line satisfies $t/M>1/\sqrt q$ but misses the decay criterion. The second line meets both. The value $0.65839863$ is the **binomial** bound. In each case $2$ generates the multiplicative group. With $y=v(1)\ne0$ and $v(0)=2yr$ the raw sum is $(q-1)\chi(2)^4 J(\chi,\chi^3)$. Both characters and their product are nontrivial, so its squared modulus is $q(q-1)^2$, also verified by exact cyclic autocorrelation modulo $\Phi_5$. The normalized modulus is $(q-1)/q^{3/2}$. At $101$ this is strictly bigger than $6/q+2/q^{3/2}$, disproving the uncompensated tail starting at $t$. These are arithmetic controls on the stated comparison, not tests under Theorem 1's large-$q$ threshold.

Further exact controls, bins followed by zero count, use the same convention.

| Base and data | $t$ | Counts |
|---|---:|---|
| $31$, $\chi(3)=\zeta_5$, sites $0,1,2,3$, powers $1,1,1,2$ | 2 | (150,120,180,180,210), 121 |
| same | 3 | (4620,5760,5400,5220,5130), 3661 |
| $19$, $u^2=-1$, $\chi(3+u)=\zeta_5$ | 2 | (144,72,36,36,72), 1 |
| same | 3 | (1638,1296,1296,1296,1296), 37 |
| same | 4 | (25920,25920,25920,25920,25920), 721 |
| $29$, $u^2=2$, $\chi(4+u)=\zeta_5$ | 2 | (168,224,112,112,224), 1 |
| same | 3 | (5516,4704,4704,4704,4704), 57 |

For both quadratic examples the distinct primes are $T^2-u^2,(T-1)^2-u^2$ with the indicated constant $u^2\in\mathbb F_q$. Evaluate $\chi(v(u))\chi(v(1+u))$. In both fields $q\equiv-1\bmod5$, the independent mean is zero, $\chi(x^q)=\chi(x)^q$ and the base multiplicative group carries no such character. The $19,t=4$ case is the exact CRT boundary. For $M/t=2$, $29<4e^2<31$ straddles the decay threshold. At $101$ the genuine order-25 version with powers $1,1,23$ again has squared raw norm $101\cdot100^2$. With an extra excluded value 1 at each of three sites over $11$ the main term becomes $(-1/11)^3$. The $t=3$ bins $(145,146,146,146,146)$ with 602 zeros recover it exactly.

**PROVED-FULL [theorem | independent_audit | class]** (M §2C). Fix $H=\langle h\rangle$ of order five, $\psi(h)=\zeta_5$, and label $h$ by $5A$, $h^2$ by $5B$, with $\chi_3(h)=1+u$, $u=(\sqrt5-1)/2$ and $v=(-1-\sqrt5)/2$. Each class meets $H$ in an inverse pair. Its centralizer has size five, so the induction formula counts each element of the pair with weight one. The index is 12. The identity and the sign follow without a factor of two.

| Character | 1 | 2A | 3A | 5A | 5B |
|---|---:|---:|---:|---:|---:|
| $\chi_3$ | 3 | −1 | 0 | $1+u$ | $1+v$ |
| $\chi_{3'}$ | 3 | −1 | 0 | $1+v$ | $1+u$ |
| $\rho_4$ | 4 | 0 | 1 | −1 | −1 |
| $\chi_5$ | 5 | 1 | −1 | 0 | 0 |
| $Q=\operatorname{Ind}_H^{A_5}\psi$ | 12 | 0 | 0 | $u$ | $v$ |
| $R=\operatorname{Ind}_H^{A_5}\psi^2$ | 12 | 0 | 0 | $v$ | $u$ |
| $\theta=Q-R=\chi_3-\chi_{3'}$ | 0 | 0 | 0 | $\sqrt5$ | $-\sqrt5$ |
| $\Psi_2=\mathbf1+\rho_4-\chi_{3'}$ | 2 | 2 | 2 | $u$ | $v$ |

Thus $Q=\chi_3+\rho_4+\chi_5$, $R=\chi_{3'}+\rho_4+\chi_5$. Inverting $\psi$ preserves the pair. Squaring it exchanges the labels. Also $P_*=\operatorname{Ind}_{D_{10}}^{A_5}\mathrm{sgn}=\chi_3+\chi_{3'}$ for $D_{10}=N(H)$ of order ten. The [permutation check](../checks/astra63_w21_intake_twingoldfqt_stage2_check.py#L295-L405) computes these sums over all 60 elements.

For an $A_5$-extension $L/K$, Artin formalism identifies the $Q,R$ functions with abelian Hecke functions over $L^H$, a non-Galois degree-12 extension of $K$. The $P_*$ function similarly comes from the sign over $L^{D_{10}}$. At any common argument write $(m,x,y,z,w)$ for the virtual orders on $(1,3,3',4,5)$, positive for zeros. Then
$$
 n_Q=x+z+w,\qquad n_R=y+z+w,\qquad n_{P_*}=x+y,\qquad
 \min(x,y)\ge0\iff |n_Q-n_R|\le n_{P_*}.
$$
The Hecke functions for these nontrivial lines are entire, giving three nonnegative orders. The quotient of the first two can have signed order at the level of this formal reasoning. An inequality tying them to the third is additional information. In particular fixing one fifth-order character on the base cannot realize a nontrivial linear representation of the perfect group $A_5$. The induced construction retains a class distinction, yet supplies no equality identifying the short-sum average with these orders.

### 1.5 Derivative fibres and integral depths

**PROVED-FULL [theorem | independent_audit | class]** (L299–337, 382–388, M §4). On monic degree $d=j-k>n/200$ polynomials differences have degree $<d$. In characteristic $p$, the kernel of differentiation is $\mathbb F_q[T^p]=\mathbb F_q[T]^p$ by perfection. Fix a monic representative $r$ per derivative. The $p$-multiples among the exponents $0,\ldots,d-1$ number $t=\lceil d/p\rceil$. Thus $W=r+s^p$, $\deg s<t$, uniquely, giving $q^{d-t}$ fibres each of size $q^t$, even when $p\mid d$. For $f=a+AW$ with $(a,A)=1$,
$$
 Af'-A'f=A^2r'+Aa'-A'a .
$$
If this vanishes, $f\mid f'$ and hence $f'=0$ for the positive-degree $f$ in L, so $\mu(f)=0$. Otherwise the discriminant resultant reduces to residue factors with $c_P^p=r+a/A\bmod P$ when $P\nmid A$. At primes dividing $A$, $f\equiv a$. Reversal of the resultant costs $(-1)^{\deg f\deg D}$ for $D=Af'-A'f$ and the usual discriminant sign is $(-1)^{\binom{\deg f}2}$. Because $p$ is odd, the quadratic character of a $p$th power is unchanged. Keep the excluded points even for even exponents. The two character lists cost at most $2(d+\deg Q+\deg B)=2n$ geometric punctures and the shift adds $<n$, whence $M/t<600p$. This explains the use of the comparison. An order-five analogue of the comparison alone does not replace Pellet's sign identity.

**PROVED-FULL [theorem | independent_audit | class]** (M §5, [local depth proof](progress_validation_wall3.md#L11-L51)). Assume $K_v/\mathbb Q_p$ finite unramified, valuation ring $R$, $p\ge5$, an abelian surface with good abelian scheme over $R$ carrying the discriminant-six maximal order $\mathcal O$ with $\mathcal O\otimes\mathbb Z_p=M_2(\mathbb Z_p)$, and $P\in A(R)$ of infinite order. For $k\ge1$ let $D_k$ be the size of $\mathcal O P\bmod p^k$ and $I_1$ the kernel in $\mathcal O$ at level one. The formal logarithm identifies the reduction kernel and $p\operatorname{Lie}(A/R)$ preserving each congruence level. Indeed homogeneous degree $n\ge2$ terms have denominators dividing $n$ by radial integration and gain $n-1-v_p(n)\ge1$ on differences at this radius. The resulting perturbation of the identity is contractive. The logarithm commutes with the tangent action. Matrix idempotents split the tangent module into two isomorphic rank-one $R$-summands. The $\mathbb Z_p$-span of $\log(I_1P)$ is stable under the matrix units, hence $U\oplus U$ with $U\subseteq pR$. Its total rank is at most four and positive since $D_1P$ is non-torsion. Write the Smith depths of $U$ in $R$ as $1\le a_1\le\cdots\le a_s$, $s=1$ or $2$. Density of integer coefficients gives the same finite images as the span. The kernel over the first image contributes two copies, so
$$
 D_k=D_1p^{2\sum_i(k-a_i)_+}.
$$
The unramified hypothesis makes $p$ a uniformizer. The one-coordinate example $p^a\mathrm{id}_{\mathbb Z_p}$ has image size $p^{(k-a)_+}$, without the QM square.

### 1.6 Reproducible checks and scope

**EXACT-COMPUTED [theorem | independent_audit | finite_test].** Run `python3 -B attacks/checks/astra63_w21_intake_twingoldfqt_stage2_check.py`. The [standalone verifier](../checks/astra63_w21_intake_twingoldfqt_stage2_check.py) uses stdlib integer arithmetic, exact fractions, polynomial reduction of cyclotomic autocorrelations, rational intervals enclosing square roots and an exponential-series remainder. Success means **50,158 predicates passed and 37/37 deliberate false variants rejected**. Runtime about 0.52 s locally. Each predicate is counted once, including those over a whole histogram. Mutations are separate, in memory.

| Suite | Checks | Witness and altered hypothesis |
|---|---:|---|
| custody | 44 | TAR size 346,624, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, 41 distinct names and 41 byte comparisons, reconstructed Git tree. A changed byte fails. |
| two_traces | 16,388 | $n=2,g=T$ over $3,5,7,11$, fixed tuples versus derivative, exhaustive inverse fibres and a cancelled eigenvalue. Reject raw support and max in place of sum. |
| tails | 28 | Tilt, precision and threshold checks. Reject truncated lower limit and field mix-up. |
| split_tests | 51 | Three- and four-site tests, order 25 and nonzero main term. Reject altered exponent, missing puncture and wrong uniformizer. |
| nonsplit | 1,236 | Two degree-two primes and conjugation over $19,29$. Reject unchanged exponents and base norm. |
| additive | 26,014 | Seven split grids, a closed point, punctured zero means and exact phase check over $729^2$ pairs. Both excessive trace bounds fail. |
| artin | 5,572 | Inductions, cyclic restrictions, signed kernel, binary class values and aggregate. Reject a label swap, dihedral promotion and sign inference. |
| geometry | 649 | Subset and flag sums, acyclic graph, derivative fibres, radical and height grids. Reject nonsmooth presentation and floor in place of ceiling. |
| depth | 176 | One and two Smith depths with integral coordinate changes. Reject dropping a coordinate, $D_1$ or the depth. |

The checks are finite algebra and custody evidence. In particular the binary checks evaluate the class formulas and aggregation, without re-enumerating every binary subgroup. The small fields do not verify the asymptotic estimates or any general étale theorem. No Lean execution or archive promotion.

## 2. CONDITIONAL / PARTIAL / NUMERIC

**[implication | unchecked | class]** The following are missing interfaces. No estimate below is derived for a number field by the two finite-field traces.

- **W2, I.** A useful second realization must be identified with the same *signed* arithmetic form, with its metric and error. For example, under the [Round 10 hypotheses](../persistent/astra63_phase2_unified_lab/ROUND10_AUDIT_KERNEL.md#L48-L56) for the scalar doublet problem, the [actual form](../persistent/astra63_phase2_unified_lab/ROUND10_REPORT.md#L4936-L4973) is $T_\psi=H-P$ in the original coefficient metric with both Fourier signs, the complete archimedean and conductor term, and all prime powers through $m^{3B}$ including inertia. A precise `wake_condition` is a realization proving
  $P\preceq H+Z_\psi+\epsilon I$, $Z_\psi\succeq0$, $\epsilon=\exp(-B(\log\log m)^2)$, with tight ranks on one sequence of the prescribed primitive-twist logarithmic blocks for sufficiently large fixed $B$. Tight means mass of rank $\ge j$ tending uniformly to zero as $j\to\infty$ on that sequence. The minimum such rank is the dimension of the $\lambda<-\epsilon$ spectral subspace of $T_\psi$ by intersection with the kernel and the positive part of $P-H-\epsilon I$ [R10, (263) and rank formula](../persistent/astra63_phase2_unified_lab/ROUND10_REPORT.md#L5040-L5071). A change of coordinates must pay the pullback norm squared on the error. This is a target criterion, without an independent reaudit of all R10 analytic dependencies here.
- **W2, II.** A smaller, distinct `wake_condition` is an arithmetic comparison at every common argument for the specified $A_5$ pair proving $|n_Q-n_R|\le n_{P_*}$, or a new estimate controlling the missing $n_{P_*}$ relative to the difference. It must distinguish the packets in §4.2. The Lang construction on evaluation spaces does not create such an identification. Even proving this pair criterion would leave other characters, binary doublets and the full Dedekind targets to check.
- **W1, III.** For fixed $N,r$ and $d=N-r$, the graph budget is asymptotic to $2^{r+s}s^d/d!$. If a separate argument charged it as a multiplicative count against a number $B$, it fits exactly when $r+s+\log_2\binom{N+s+1}d\le\log_2 B$. The sufficient test $N+r+2s+1\le\log_2 B$ and the failure test $r+s>\log_2 B$ illustrate the cost. There is no established conversion of this count into a height. [ArithmeticCharts](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2644-L2667) in the Row 31 reduction asks for computable seeds and partial recursive requests and responses, correct cuts and strictly decreasing child ranks with coverage of visits, including [SeedSpec](../lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean#L2526-L2531). It has no numerical gate allowance. The [Row 18 entrance multiplier](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L51) is a different quantity from the conclusion's $4^r(r+1)^2(1+\mathrm{listHeight}\,L)$, with $r$ there the ambient vector dimension. Wake on a nonsplit $X,Y,Z,X+Y+Z$ construction charging gates, coefficient heights, elimination and transport under both printed inequalities and producing that normal, or on an actual computable rank-decreasing chart construction.
- **W3, II–III.** A family count lacks the marked kernel depth. Wake on a bound for the specific ground-field point giving sufficient [eligible mass](progress_validation_wall3.md#L84-L123)
  $Z_0(n,V)=\sum_{v\in V,\ D_{v,1}\le n^2/16}(\log Nv/[K:\mathbb Q])\,a_{v,1}/\sqrt{D_{v,1}}\ge Z>0$
  at $n=4\lceil2^{12}J/Z\rceil$, $J=5+h_{\rm st}(A)^++\log2+Z+\log(2+1/Z)$, together with the integral evaluation comparison for the determinant method. An ineligible first image never becomes eligible. The power map's cohomological grading alone supplies neither input.

## 3. HUNCHES & UNEXPLORED BRIDGES

**[conjecture | unchecked | class]** M §§5–6 suggest finding different realizations of one fixed arithmetic observable, one grading support and another pricing multiplicities. The surviving question is whether one also carries a positive form with a controlled comparison on the original signed coefficients. No such form, height transport or marked integral comparison is given here.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### 4.1 Orientation and the scope of the cyclic test

**[counterexample | independent_audit | class]** For any nonzero exponential sum, $(c_j)$ and $(-c_j)$ give opposite traces with identical absolute bounds and identical grouped absolute multiplicities. Already $A_s=1$ and $A_s=-1$ work with $B=C=R=1$. The pole trick cannot determine orientation from those two bounds. An exact known sequence for every $s$ can determine the grouped coefficients by residues. The counterexample concerns the information kept by the estimates.

**[counterexample | independent_audit | instance]** The degree-zero $\theta$ itself fails cyclic genuineness. The stronger $\Psi_2$ in [erratum 192](../wave-20/ACTIVE_ERRATA.md#L192) passes. On $C_1,C_2,C_3$ it is $2\mathbf1$ and on $H$ it is $\psi+\psi^{-1}$, with powers relabelled when changing generator. Thus each unramified inverse Euler polynomial has degree two with unit-modulus roots. It still has coefficient $-1$ on $\chi_{3'}$. This refutes a deduction of global character positivity from such local tests. It does not exhibit an actual Artin pole.

The [unramified qualifier](progress_validation_wall2.md#L136-L172) is essential. On $D_{10}$ let $E_i=\operatorname{Ind}_{H}^{D_{10}}\psi^i$. Then $\Psi_2|_{D_{10}}=\mathbf1-\mathrm{sgn}+E_1$. The sign multiplicity is $-1$. With formal inertia $H$ and a reflecting Frobenius, the determinant on invariants is $(1-X)/(1+X)$. Thus this particular witness cannot by itself obstruct tests using arbitrary ramified decomposition data. It also shows why the $C_5$ term in M §2C, though capable of distinguishing two classes, has not escaped cyclic tests.

### 4.2 A matched order-five pair and the binary packet

**[counterexample | independent_audit | instance]** In the basis $(\mathbf1,\chi_3,\chi_{3'},\rho_4,\chi_5)$ consider the virtual order vectors
$$
 A=(3,-1,1,0,2),\qquad B=(3,0,2,1,0).
$$
Both have degree 13, trivial coefficient 3 and strictly positive class values, respectively $(13,5,1,3-\sqrt5,3+\sqrt5)$ and $(13,1,4,3-\sqrt5,3+\sqrt5)$. Their restrictions to **every** $C_5$ coincide, including the trivial line. In powers $0,\ldots,4$ at the chosen generator the multiplicities are $(5,1,3,3,1)$. Indeed the restriction map for $(m,x,y,z,w)$ records
$$
 (u_0,u_1,u_2)=(m+x+y+w,\ x+z+w,\ y+z+w)
$$
with the two nonzero pairs repeated. At fixed $m$ its integral difference kernel is exactly $\mathbb Z(0,-1,-1,-1,2)$ by elimination. The pair differs by that generator. Thus both have $n_Q=1,n_R=3$, but $n_{P_*}=0,2$ respectively and $x=-1,0$. Equivalently the missing comparison is $u_0-m-w\ge|u_1-u_2|$.

Both restrict genuinely to every proper subgroup. For $B$ this is immediate. For $A$, the two triplets agree on $A_4,S_3$, and on $D_{10}$ the restrictions are $\mathrm{sgn}+E_1,\mathrm{sgn}+E_2$ while $\chi_5$ gives $\mathbf1+E_1+E_2$. Hence $A|_{D_{10}}=5\mathbf1+E_1+3E_2$. These three subgroup types exhaust the maximal subgroups up to conjugacy. Removing three trivial copies from both preserves proper-subgroup genuineness and their common order-five data, though strict pointwise positivity is then lost. This is a collision of formal **orders**. Full simultaneous class values over all elements distinguish the two vectors. It excludes neither using such data jointly nor a global analytic argument.

**[counterexample | independent_audit | instance]** Separately the [binary benchmark](astra63_w21_d13_d23_10x6pro_hostile_triage.md#L126-L143) has
$(m,x,y,z,w,a,b,c,d)=(2,0,1,-1,1,1,-1,0,1)$ in the ordinary and spin ordering $(1,3,3',4,5,2_a,2_b,4_s,6_s)$. Directly,
$$
 R_{73}=x+y+4z+3w+2a+2b+4c+2d=(0+1-4+3)+(2-2+0+2)=+2,
 \quad b=z=-1.
$$
Its ordinary projection gives $(n_Q,n_R)=(0,1)$ and $n_{P_*}=1$. Thus even the triplet criterion passes. In our $5A,5B$ ordering the ordinary part has values $(6,2,0,4+v,4+u)$ and the absolute spin values are $(6,0,0,\sqrt5-1,1+\sqrt5)$, giving pointwise nonnegativity on both lifts and hence nonnegative pairings with $\xi\bar\xi$. The binary restrictions have stronger protection than $\Psi_2$. On binary $A_4,S_3$ the doublets agree and the spin restriction is the genuine sixth-dimensional character. On $\mathrm{Dic}_5$ the spin part is two copies of the positive doublet plus the two faithful-on-centre linear summands of the six. The ordinary restrictions are $\mathbf1+\mathbf1'+\mathbf1''+3$, $2\mathbf1+2\,\mathrm{std}$ and $3\mathbf1+\mathrm{sgn}$ plus a plane on $A_4,S_3,D_{10}$ respectively. See the [existing 76-subgroup calculation](../checks/astra63_w21_d13_d23_10x6pro_hostile_triage_check.py#L414-L547). This formal witness neither asserts an arithmetic divisor nor refutes the archive. Inflated $A_5$ measurements miss the faithful spin coefficients entirely.

### 4.3 Exact additive obstructions

**[counterexample | independent_audit | class]** (M §3). For $1\le t<q$ take distinct $\alpha_0,\ldots,\alpha_t\in\mathbb F_q$ and $c_i=\prod_{j\ne i}(\alpha_i-\alpha_j)^{-1}$. Comparing the degree-$t$ coefficient in Lagrange interpolation gives $\sum_i c_i v(\alpha_i)=0$ for $\deg v<t$ and 1 for $v=T^t$. Every $u_i(x)=\eta(c_ix)$ for a nontrivial additive character has mean zero by translation, while their product equals 1 on every restricted vector. Thus $E=1$, even though every choice of $t$ evaluation coordinates is independent and uniform. A nontrivial Artin–Schreier character has order $p$, remains nontrivial after reduction at any $\ell\ne p$ and is wild at infinity. The constant reduction used above fails. Nor is a nowhere-zero nonconstant function a product from an empty puncture set.

There are too few rational sites when $t\ge q$. For any $t\ge1$ choose one irreducible $P$ of degree $t+1$ with root $\alpha$. Then $x\mapsto\eta(\operatorname{Tr}_{k_P/\mathbb F_q}(x/P'(\alpha)))$ has mean zero by nondegenerate trace pairing and is identically 1 on the restricted family by the same interpolation over all conjugates. At $q=t=3$, $P=T^4+T+2$, multiplication by $\alpha$ cycles through all 80 nonzero residues and $1/P'(\alpha)=\alpha$. Each full phase occurs 27 times and all 27 restricted phases vanish.

**[counterexample | independent_audit | instance]** A punctured version violates the *numerical* bound without ambiguity about counting punctures. Take $q=3^f$, $t=2$, sites $0,1,2$ with $c_i=2$, each $C_i=\mathbb F_3$, so $M=9$. Fix an $\mathbb F_3$-linear coordinate $\lambda$ with $\lambda(1)=1$ and set $u_i(x)=\mathbf1_{x\notin\mathbb F_3}\zeta_3^{2\lambda(x)}$. Full and removed sums both vanish. For $v=A+BT$ the phases cancel. In the additive quotient by $\mathbb F_3$ of size $n=q/3$ the surviving pairs have $\bar A\ne0$, $\bar B\ne\pm\bar A$. Thus $E=(n-1)(n-2)/n^2$. At $q=729$ the count is 524,898 of 531,441, so
$$
 \frac{58322}{59049}>2((28/27)^9-1)=\frac{5905716936842}{7625597484987}.
$$
At $q=3^{12}$ even the looser exponential budget is $e^2/18<1/2$ while $E>1/2$. Only the character class changed. Neither example contradicts L.

### 4.4 Three separations and the field correction

- **[counterexample | independent_audit | class]** (M §4). For $A\in\mathbb Z_{>0}$ the projection $V_A=\{y=Ax\}\to\mathbb A^1$ is an isomorphism, including after good or bad reduction of the coefficient. Thus $b_c=1$. The primitive normal is $(A,-1)$ up to sign. Its [normalized height](../../statements_only/statements_only/EffectiveSubspace.lean#L20-L31) is $\log A$ since the finite norm factors are 1. Even with constants bounded by two, $s$ squarings from 2 give $A=2^{2^s}$ and an eliminated normal of height $2^s\log2$. Betti numbers alone cannot bound this height. This family has no claim to satisfy the Row 18 entrance and approximation hypotheses, and the input list height may itself carry $A$.
- **[counterexample | independent_audit | class]** In characteristic zero $(r+s^p)'=r'+ps^{p-1}s'$. Take $s=T$ and $r=T^{p+1}$ to preserve monicity and degree. The extra derivative is nonzero. Only constants remain in the kernel. In $\mathbb F_p(T)$ the family $T^{p^j}+(1-T)^{p^j}=1$ has height $p^j$ in degree units and fixed finite radical $T(T-1)$, adding only infinity for projective support. These are inseparable powers for $j\ge1$. This rules out a characteristic-blind derivative or separability-free radical argument, with no integer ABC counterexample.
- **[counterexample | independent_audit | class]** For every $a\ge1$ multiplication by $p^a$ is zero modulo $p$ but has $p^{(k-a)_+}$ images modulo $p^k$. At $k=2$, $a=1,2$ give $p,1$. In §1.5 take $P_0=[\#A(k_v)]P$ and $P_j=[p^j]P_0$ for $j\ge0$. All reduce to zero, $D_1=1$, $I_1=\mathcal O$. Logarithm scales the lattice of $P_0$ by $p^j$, shifting each depth by $j$. They stay in the same field if the starting point was global. This realizes depth loss on marked points, without any height constraint.
- **[counterexample | independent_audit | instance]** The relay's $q=11$ attribution of 301 zeros is impossible even by sample size. The values in M §2D are recovered exactly with $q=101$ to the quoted precision (§1.4). This corrects a field attribution in the brief. The lost field label in the memo precludes attributing that mistake to its author.

## 5. DO-NOT-REDO & KILL CRITERIA

1. If the proposed sign mechanism is invariant under $c\mapsto-c$, stop at the absolute-budget counterexample. If it reads only order-five restrictions, require separation of $A,B$ above before pursuing it.
2. If it uses only cyclic polynomiality, test $\Psi_2$. If it claims validity at ramified primes, demand actual decomposition-group invariants. If it infers binary signs from $R_{73}$, stop at the $+2$ packet.
3. If the required local order does not divide $q^{d_P}-1$, there is no such character. If it divides this but not $q-1$, use torus descent. If residual geometric monodromy survives, the constant reduction argument stops. Keep the $q=729$ test for arbitrary traces.
4. If the chart price omits the defining ideal, gates or height, stop at the nonreduced point or $V_A$. If it drops the characteristic-zero term, test $s=T$. If it sees only first reduction, test $P_0,[p]P_0$.

## Appendix A · Proposed registers only

**EXTERNAL_WATCHLIST.json.** This is a JSON fragment with *the current field names* *(private archive)*. Append the elements to the corresponding arrays if adopted. Preserve existing records and weights. The first entry is for source changes only. The mathematical bridges remain dormant.

```json
{
  "tier_2_watch": [
    {
      "repo": "primitiveprime/TwinGoldFqt",
      "scope": ["all_branches", "all_prs", "all_issues"],
      "pinned_refs": {"refs/heads/main": "67d6ad6bf08ec995e388916cc9f79ba55e717019"},
      "focus": "S0-C Stage 2. PDF SHA-256 8e99933b5341608c118005f0a9f4b3bfb9abfd68be70320e2bec905c5ffee96c. Preserve Proposition 1, Lemmas 1-3 and corrected q=101 replay. Check corrections and changed hypotheses. No automatic wall promotion."
    }
  ],
  "intake_funnel_v4": {
    "deferred_bridges": [
      {
        "id": "TGFQT-POLE",
        "ref": "primitiveprime/TwinGoldFqt@67d6ad6bf08ec995e388916cc9f79ba55e717019 Proposition 1",
        "summary": "Two realizations price support and total absolute multiplicity. Neither inequality orients orders.",
        "wake_condition": "An exact comparison to R10 (258) gives P <= H + Z + exp(-B(log log m)^2) I with Z PSD of tight rank in (259) on one allowed sequence, in the original metric including inertia."
      },
      {
        "id": "TGFQT-KUMMER",
        "ref": "primitiveprime/TwinGoldFqt@67d6ad6bf08ec995e388916cc9f79ba55e717019 Lemma 3 and memo 2B-C",
        "summary": "Order-five Kummer comparison descends via residue tori. Equal full C5 restrictions can hide opposite triplet positivity.",
        "wake_condition": "A global comparison bounds abs(ord Ind_C5 psi - ord Ind_C5 psi^2) by ord Ind_D10 sgn at every common argument for the A5 extension, distinguishing the matched packets."
      },
      {
        "id": "TGFQT-CHART",
        "ref": "primitiveprime/TwinGoldFqt@67d6ad6bf08ec995e388916cc9f79ba55e717019 Lemma 2 and memo 4",
        "summary": "Smooth graph Betti cost only. No bound on eliminated coefficient heights.",
        "wake_condition": "A nonsplit X,Y,Z,X+Y+Z construction prices graph, elimination and height under Row 18 hle and strict hlt and produces the printed small normal, or supplies computable rank-decreasing ArithmeticCharts with coverage."
      },
      {
        "id": "TGFQT-QM",
        "ref": "primitiveprime/TwinGoldFqt@67d6ad6bf08ec995e388916cc9f79ba55e717019 power map and memo 5",
        "summary": "Family traces do not determine the marked integral kernel depths.",
        "wake_condition": "For the given ground-field point recover W3.5 eligible first-image and Smith-depth mass Z0 >= Z at the W3.7 choice of n together with the integral evaluation comparison."
      }
    ]
  }
}
```

**Candidate ACTIVE_ERRATA.md rows.** These are proposals. The shared ledger and watchlist are unchanged by this review.

| Source Commit | Claim / Formula | Verdict | Verified Replacement / Required Guard | Audited In |
|---|---|---|---|---|
| `67d6ad6` / M §2D relay | 301 zeros at $q=11$ | REFUTED | $3q-2=31$. The three quoted figures match $101$. The numerical budget is the binomial tail. | `astra63_w21_intake_twingoldfqt_stage2_audit.md` §1.4 |
| `67d6ad6` / M §2B | Base norm always realizes the prime-power twist, or the tail may start at $t$ without cost | QUALIFIED / REFUTED | Local order divides $q^{\deg P}-1$, $\ell\ne p$. Use Lang descent and the uniformizer. Keep $t-1$ or pay the shift. | same §§1.3–1.4 |
| `67d6ad6` / M §§2A–C, 7 | Absolute pole budgets or complete order-five data force signed positivity | REFUTED | Opposite traces pass the budgets. Packets $(3,-1,1,0,2),(3,0,2,1,0)$ agree on every $C_5$. $\Psi_2$ itself fails on $D_{10}$. | same §§4.1–4.2 |
| `67d6ad6` / M §3 | Arbitrary trace functions with zero means suffice | REFUTED | Lagrange phases give discrepancy 1. Punctured $729$ test beats (6) with every mean zero. | same §4.3 |
| `67d6ad6` / M §§4–5 | Unqualified graph, height, characteristic-zero fibre or first-reduction transfer | QUALIFIED / REFUTED | Require exact smooth ideal and charged gates. $V_A$, $s=T$ and $p^a$ separate height, derivatives and depths. | same §§1.2, 4.4 |

## Appendix B · Dreaming Fable Pure-Math Fact Card — Verbatim Hypotheses, Zero Strategic Verdicts

Suppose $q$ is a power of an odd prime $p$ and $q>(600ep)^2$. Let $J=\lfloor101n/200\rfloor$, $\delta=\frac12\log_q(\sqrt q/(600ep))>0$.
Let $M_m$ be the monic degree-$m$ polynomials, $g\in M_m$ squarefree with $1\le m\le J$, $a,b\in(\mathbb F_q[T]/g)^\times$, $D=n-m$.
For $s\ge1$ let $S_a(s)$ sum $\Lambda_{q^s}$ over monic degree-$n$ $F\equiv a\bmod g$ over $\mathbb F_{q^s}$, where $\Lambda(P^e)=\deg P$ for irreducible $P$, $e\ge1$, and zero otherwise.
For $A_s=S_a(s)-S_b(s)$ the ordered-root $n$-cycle trace gives $|A_s|\le CR^s$, $C$ independent of $s$, $R=q^{(D+1)/2}$.
The polynomial-unit trace gives $A_s=\sum_j c_j\alpha_j^s$ with distinct nonzero $\alpha_j$ and $\sum_j|c_j|\le B=n2^{D+5n+2}$.
The series $\sum_{s\ge1}A_sz^s=\sum_j c_j\alpha_j z/(1-\alpha_jz)$ is holomorphic for $|z|<1/R$, so $c_j\ne0$ implies $|\alpha_j|\le R$ and $|A_1|\le BR$.
Both bounds hold unchanged for $(-c_j)$ in place of $(c_j)$. In the abstract bounds the constant sequences $1,-1$ have $B=C=R=1$.
Let $q=p^f$, $\ell\ne p$ prime, $a,t\ge1$ integers. For finitely many distinct monic irreducibles $P$ set $k_P=\mathbb F_q[T]/P$, $C_P\subseteq k_P$ and $M=\sum_P|C_P|\deg P$.
Let $u_P$ vanish on $C_P$ and elsewhere equal $\prod_{c\in C_P}\chi_{P,c}(x-c)$ for homomorphisms $\chi_{P,c}:k_P^\times\to\mu_{\ell^a}$, allowing trivial factors.
Then $E=\left|q^{-t}\sum_{\deg v<t}\prod_Pu_P(v\bmod P)-\prod_P\left(|k_P|^{-1}\sum_{x\in k_P}u_P(x)\right)\right|\le2\sum_{i\ge t-1}\binom Mi q^{-i/2}$.
For $t\ge\sum_{C_P\ne\varnothing}\deg P$ one has $E=0$. Otherwise $M/t<\sqrt q/e$ gives $E\le2\sqrt q(eM/(t\sqrt q))^t$.
For arbitrary local trace functions of zero mean, $E<1$ fails. Let $1\le t<q$, choose distinct $\alpha_0,\ldots,\alpha_t\in\mathbb F_q$ and a nontrivial additive character $\eta$.
Put $c_i=\prod_{j\ne i}(\alpha_i-\alpha_j)^{-1}$ and $u_i(x)=\eta(c_ix)$. Interpolation gives $\sum_i c_i v(\alpha_i)=0$ for $\deg v<t$, so $E=1$.
For $A\in\mathbb Z_{>0}$, $V_A=\{y=Ax\}\simeq\mathbb A^1$ has $b_c=1$ and primitive normal of logarithmic height $\log A$.
For $p$ prime, $a,k\ge1$, multiplication by $p^a$ on $\mathbb Z_p$ is zero modulo $p$ and has image size $p^{(k-a)_+}$ modulo $p^k$.
For a finite list of depths $a_i\ge1$, the image of $(\bigoplus_i p^{a_i}\mathbb Z_p)^2$ modulo $p^k$ in the ambient free lattice has size $p^{2\sum_i(k-a_i)_+}$.

## Operational note

**EE Feedback** — The live errata directed the audit to the unramified qualification at line 182 and the local depth guard at 183.
The query also returned older unrelated “Wall 2” septic results and missed the exact $\Psi_2$ row at 192. Rank current literal identifiers ahead of historical wall numbers.

The requested inbox suffix `t1a2` conflicts with [the four-hex-digit validator](../../wiki/tools/validate_wiki.py#L17-L19) applied to [every visible entry](../../wiki/tools/validate_wiki.py#L205-L211). The card uses `71a2`, a one-character correction, without changing validation. The digest convention follows the [preceding intake](astra63_w21_intake11am_stage1_dexter_justrh.md). For the embedded report hash only, replace its own 64 hexadecimal digits with 64 ASCII zeros. Verifier, inbox and external handback digests use raw bytes.

```yaml
completion_record:
  proved: "[implication | independent_audit | class] L Proposition 1 under the printed squarefree and large-q conditions, smooth quadratic graphs, and the short-to-complete bound for every t >= 1 and one common prime ell distinct from p with local character orders dividing ell^a. [counterexample | independent_audit | instance] Equal full C5 restrictions coexist with different triplet signs. [theorem | independent_audit | finite_test] 50158 predicates, 37/37 mutants rejected and 41/41 archive members byte-identical."
  open_assumptions: "The signed global comparison, priced nonsplit normal and chart response, eligible QM depth mass and integral determinant comparison remain open. The relative-cone sharpening is a separate new deduction."
  hunches: "A second realization of the same signed form might also carry a positive metric with controlled pullback."
  refuted: "The F11 attribution of 301 zeros, uncompensated t tail, sign from absolute budgets or C5 orders alone, arbitrary local trace comparison, topology-only normal height, unchanged characteristic-zero derivative fibres and first-level recovery of Smith depth. Candidate ledger rows only."
  do_not_redo: "If sign data factor through C5 orders, test the matched packets. If residual monodromy survives, stop the constant reduction proof. If height or depth is inferred from topology or first reduction, test the lines and scalar maps."
  gate_c_delta: "0/6 anchors and 0/41 files. No trusted import or preprint credit. Gate D also unchanged."
  research_leverage: "MEDIUM — explicit nonsplit descent, an exact class-restriction collision and a punctured additive counterexample."
  audit_needed: "Distinct-lineage check of the Lang descent, the separate cone refinement, the packet collision and the scope of the arithmetic interfaces before promotion."
  next_attack: "Require an arithmetic comparison of the difference of the two C5-induced orders with the D10-sign order at the same argument, tested on both matched packets."
  deliverables_sha256:
    report: "attacks/wave-21/astra63_w21_intake_twingoldfqt_stage2_audit.md 32820c36965a2c7f57984a1eb838914bc2b49e76cd4e91feb529068263d82f51"
    verifier: "attacks/checks/astra63_w21_intake_twingoldfqt_stage2_check.py 7e9e8194bb3d4dc5239c1b3b567eada8abc3ae5554d32042c95da4e56cd1dcdf"
    inbox: "wiki/inbox/20261213-142500_astra63-w21_intake-twingoldfqt_71a2.md 11b4beaedf1608c063aad77cb79bc75d5381ce4743bffd91e19c6dc6f1d6f9f1"
```
