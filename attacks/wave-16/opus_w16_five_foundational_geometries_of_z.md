# Opus W16 P0: five non-classical geometries of $\mathbb Z$ against the verified fingerprint (Z1, Z3, Z5, Z2) and the hardened 5-point gate

**Custody.** Statements TAR `attacks/wave-15r/statements_only.tar`: 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`, 41 regular members, all byte-identical to `statements_only/statements_only/` (read only). Pinned anchors (bytes, SHA-256 prefix): [Z5 anchor](opus_w16_hasunitmass_polarforms_disc_duality.md#L240-L258) (`0e1c084`; 39,779, `84af31b1c1d038b7`), [Z2 anchor](opus_audit_w16_6p2_and_carbon_crosscheck.md#L126-L128) (`9a206ef`; 44,082, `2954731b81e3ce76`), [Z1 anchor](opus_audit_w16_6p1_dyadic_e4.md#L171-L197) (`4f3dced`; 33,949, `d83d8768736db1f6`), [plan](w16_foundational_attack_plan.md#L31-L38) (14,137, `228715f2699d5fd9`), [atlas](../../calibration/ATLAS.md#L9-L27) (11,814, `03b6856288444486`), [atlas checker](../../tools/check_calibration_atlas.py#L806-L871) (51,120, `069afefe69fb98f2`). HEAD at start and at freeze: `2d0be5a`. No Lean was compiled; the only tools were local SymPy and mpmath under `uv run --offline --with sympy python3 -B`. Nothing was committed, pushed or deleted.

**Verifier.** [`opus_w16_five_foundational_geometries_of_z_check.py`](../checks/opus_w16_five_foundational_geometries_of_z_check.py#L1-L42): 11 stages, each under its own 15 s alarm, a checkpoint/resume option, 24 targeted `--selftest` controls, and 15 live atlas `--screen` calls (three per framework). Timings and digests are in §9.

**Labels.** **PROVED**: a complete proof is given here (List A flags any step resting on a cited standard fact). **COMPUTED**: exact (or, where stated, numerical) verifier output. **REFUTED**: counterexample exhibited. **OPEN**: not settled. "Gate" means the [hardened 5-point gate](w16_foundational_attack_plan.md#L31-L38), with Gate 2 calibrated on the arithmetic $5A/5B$ swap ($\chi_3\leftrightarrow\chi_{3'}$, $\xi_1\leftrightarrow\xi_2$).

---

## 0. Executive verdict

**No candidate passes.** Each of the five frameworks fails Gate 1, and each failure is pinned to an explicit theorem below. The tests did produce six new exact results that constrain any future theory of $\mathbb Z$:

1. **Buium supplies exactly the finite half of Z5, and nothing archimedean (PROVED).** $\mathbb Z$ has a unique $p$-derivation $\delta_p(n)=(n-n^p)/p$. Its Wronskian $W_p(a,b)=a\delta_pb-b\delta_pa=ab(a^{p-1}-b^{p-1})/p$ has, on `SI-10`, **exactly Mason's local Kodaira–Spencer orders** $v_p(W_p)=v_p(abc)-1$ at every odd $p\mid abc$, for all three pairs. This yields an exact formula for the archive's `naturalRadical`. The archimedean side fails: $|W_p|\asymp H^{p}$ on $(1,N-1,N)$, so the Mason inequality comes out vacuous. Cross-prime jets never commute, since $[\delta_p,\delta_q]$ is a polynomial of exact degree $pq$, and the Z1 root-stack ring $R_{7/8}$ carries **no** 2-derivation.
2. **At $p=2$ there is a wild anomaly (PROVED, COMPUTED).** Because $\delta_2(-x)=-\delta_2(x)-x^2$, the 2-adic Buium order depends on the presentation: $v_2(W_2(a,b))-(v_2(abc)-1)=v_2(a-b)-v_2(a+b)\neq0$ whenever $c$ is even, which happened on 89 of the 268 test triples. At the same prime, the Z2 label $\varepsilon_2=-1$ is invisible to the reduction mod 2 and is carried by the **first jet**, $\delta_2(T)\equiv1+T\pmod 2$. So Z1 (the 7/8 slope), the 2-adic part of Z5, and $\varepsilon_2$ all sit at $p=2$, the one prime where $\delta_p$ is not odd.
3. **Borger collapses on $\mathbb Z$ and is abelian-only (PROVED).**
   - The unique $\Lambda$-structure on $\mathbb Z$ has Witt coordinates $a_p(n)=\delta_p(n)$, so on $\mathbb Z$ it is Candidate 1 again.
   - The Witt carries of $[a]+[b]-[c]$ are $d_2=-ab$, $d_3=-abc$ and $d_p=C_p(a,b)$. All of them are valuation-linear in $abc$.
   - $O_{F_{12}}$, $O_{K_h}$ and $O_{L_h}$ admit **no** Frobenius lift at any five-cycle prime, which are exactly the primes carrying $5A/5B$.
   - A **relative** $\Lambda$-structure on $O_{L_h}$ over $O_{F_{12}}$ does exist. Its Frobenius lifts at the two degree-1 primes over a five-cycle $p$ are $\{c^{\pm1}\}$ (5A) or $\{c^{\pm2}\}$ (5B). That is precisely T-3's $\mathrm{GL}_1$ datum: it carries the labels but no zero-free strip.
4. **The liquid observation is true but inert, and the prismatic side is the only $\delta$-compatible home for Z1 (PROVED).**
   - `HasUnitMass` is an $r$-quasi-norm with $r=2/m\in(0,1)$ and its unit ball is not convex. But every archive Forms-side functional is a supremum of a *linear* evaluation, and such a supremum equals the supremum over the absolutely convex hull. The non-local-convexity is therefore invisible to `CanonicalLe`.
   - Conversely, the root stack that blocks Buium is the Hodge–Tate quotient of the Breuil–Kisin prism $(\mathbb Z_2[[u]],u^8-2)$, and $\delta(u^8-2)=2u^8-3$ is a unit.
   - Prismatic and $q$-de Rham structures reduce to Candidates 1 and 2 plus the Habiro collapse already in the record.
5. **The scaling site has a trivial base derivation and archimedean-blind positivity (PROVED).**
   - Every derivation of the tropical semifield $(\mathbb R\cup\{-\infty\},\max,+)$ is a translation $x\mapsto x+c$, i.e. the scaling flow itself, so its tropical KS map is constant.
   - For test functions supported in $(1/2,2)$, which contains the window $[2^{-1/2},2^{1/2}]$ where archimedean Weil positivity is known (List A), $W_{\xi_1}(g)=W_{\xi_2}(g)$ identically.
   - The 7/8 upper cover is tropical, but the lower bound needs residue-field data that no max-plus structure records.
6. **IUT, read purely mathematically, is a valuation-linear q-pilot plus a Z5-strength global step (PROVED / OPEN).**
   - The q-pilot is valuation-linear: on the Frey curve, $v_p(q)=2v_p(abc)$ at odd $p\mid abc$, so the product formula nets it to 0 (`SI-09`).
   - Under consistent identifications the $j^2$-scaled comparison is tautological (redundancy lemma).
   - The conductor enters only through the set of bad places, i.e. as an indicator carrier. The multiradial inequality is exactly the step that would realise Z5, and on `SI-10` it is equivalent to abc (anchor Thm 3.2(1)). It is not verified here.

**New cross-candidate theorem (S-blindness, PROVED).** For every finite set $S$ of primes and every precision $M=\prod_{p\in S}p^K$, there are `SI-10` pairs with three properties:
- they agree modulo $M$;
- their archimedean coordinates agree within $\log2$;
- their conductor gap tends to $\infty$.

So **any** Z5 mechanism must use infinitely many primes. This kills every single-prime framework: Buium at one $p$, a prism at one $p$, or a liquid structure at one place.

**What the 41 files force (answer to the immutable question).** No single framework among 1–5 is forced. What *is* forced is a shape, given by the necessary conditions F1–F6 of §8.2. Every proposed theory of $\mathbb Z$ must have:
- finite places carrying $\delta$/prismatic structure (the only source of exact Mason orders);
- an archimedean place given by the convex shadow of `HasUnitMass`;
- Z2 carried by a relative $\Lambda$-structure over $O_{F_{12}}$;
- an **infinitary, archimedean-coupled, non-polynomial** global coupling (H4).

H4 is the open core. On `SI-10` it is equivalent to [`AbcInequalityRationals`](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L18). On the Z2 test bed it is implied by [`ExtendedRiemannHypothesis`](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) applied to $F=L_h$. The smallest falsifiable acceptance test is the **Twin-Blind Gauge** (§8.4).

---

## 1. Candidate 1: Buium arithmetic differential geometry

Notation: $C_p(a,b)=(a^p+b^p-(a+b)^p)/p$, so $\delta_p(a+b)=\delta_pa+\delta_pb+C_p(a,b)$ and $\delta_p(ab)=a^p\delta_pb+b^p\delta_pa+p\,\delta_pa\,\delta_pb$. `SI-10` triples are coprime $a+b=c$ with $a,b>0$; the verifier uses 18 named triples (including Reyssat's $2+3^{10}\cdot109=23^5$) and 250 seeded random ones.

**Theorem 1.1 (rigidity; PROVED, COMPUTED).** Let $R$ be a domain in which $p$ is not a unit, and let $D$ be a $p$-derivation on $R$. Then $D|_{\mathbb Z}=\delta_p$.

*Proof.* $D(1)=D(1\cdot1)=2D(1)+pD(1)^2$, so $D(1)(1+pD(1))=0$. Now $1+pD(1)=0$ would make $p$ a unit, so $D(1)=0$. Then $D(n+1)=D(n)+C_p(n,1)$ determines $D$ on $\mathbb Z$, and $\delta_p$ satisfies the same recursion. ∎

The verifier checks the recursion on $[-60,120]$ for $p\le13$, together with both axioms symbolically.

**Theorem 1.2 (Buium Wronskian on `SI-10`; PROVED, COMPUTED).**
1. $p\,W_p(a,b)=ab\,(a^{p-1}-b^{p-1})$.
2. For odd $p\nmid abc$ and $a\neq b$: $W_p\neq0$ and $abc\mid W_p(a,b)$. *Proof.* Fermat gives $p\mid a^{p-1}-b^{p-1}$. Since $b\equiv-a\pmod c$ and $p-1$ is even, $c\mid a^{p-1}-b^{p-1}$. As $\gcd(p,c)=1$, we get $pc\mid a^{p-1}-b^{p-1}$. ∎ (1,459 instances.)
3. **Pair defect.** $W_p(a,c)-W_p(a,b)=a\,C_p(a,b)$. The non-linearity of $\delta_p$ shows up exactly as $a$ times the Witt carry of §2.

So for $p\nmid abc$ the Buium Wronskian is divisible by all of $abc$, not just by $abc/\mathrm{rad}$. At primes $\ell\ne p$, $\delta_p$ does not lower $v_\ell$, since $\delta_p(n)=n(1-n^{p-1})/p$. This is the conductor-blindness of `SI-09` type, transposed to Buium.

**Theorem 1.3 (Kodaira–Spencer orders; PROVED, COMPUTED).**
1. For odd $p\mid abc$, all three Wronskians satisfy $v_p(W_p(a,b))=v_p(W_p(a,c))=v_p(W_p(b,c))=v_p(abc)-1$.
   - *Case $p\mid a$.* $v_p(\delta_pa)=v_p(a)-1$ while $v_p(a\,\delta_pb)\ge v_p(a)$.
   - *Case $p\mid c$.* $a^{p-1}-b^{p-1}=(p-1)ca^{p-2}+O(c^2)$ has valuation exactly $v_p(c)$.
   - *Case $p\mid b$.* This is the same as $p\mid a$ after swapping the roles of $a$ and $b$; for the pair $(a,c)$ the quotient $(a^{p-1}-c^{p-1})/(a-c)\equiv(p-1)a^{p-2}$ is a unit. (677 prime–triple instances.)
2. For $p=2$: $W_2(a,c)=W_2(b,c)=-abc/2$ always, so $v_2=v_2(abc)-1$; the pair $(a,b)$ is discussed in Theorem 1.4.
3. **Exact conductor formula.** Put $W^*_p=W_p(a,b)$ for odd $p$ and $W^*_2=W_2(a,c)$. Then
$$\log\mathrm{rad}(abc)=\sum_{p\mid abc}\bigl(v_p(abc)-v_p(W^*_p)\bigr)\log p .$$
   This is checked as an integer identity on the 18 triples with $abc<10^{15}$, against `naturalRadical` ([L15](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L15)).

These are exactly the local orders of the function-field Wronskian, $\mathrm{ord}_vW\ge\mathrm{ord}_v(abc)-1$ at $v\mid abc$, which drive Mason–Stothers. **Buium therefore realises the finite half of Z5 exactly, but one prime at a time and with a different integer $W_p$ at each $p$.**

**Theorem 1.4 (2-adic presentation anomaly; PROVED, COMPUTED).** If $c$ is even and $a\neq b$, then
$$v_2(W_2(a,b))-\bigl(v_2(abc)-1\bigr)=v_2(a-b)-v_2(a+b)\neq0 .$$
- *Proof.* $W_2(a,b)=ab(a-b)/2$ with $a,b$ odd. For odd $a,b$, exactly one of $v_2(a\pm b)$ equals 1 and the other is $\ge2$. ∎
- The defect changes sign under $b\mapsto-b$.
- It is caused by $\delta_2(-x)=-\delta_2(x)-x^2$, whereas $\delta_p$ is odd for odd $p$.
- Instances: $(5,27,32)\mapsto-4$, $(1,63,64)\mapsto-5$, $(3,125,128)\mapsto-6$, $(7,9,16)\mapsto-3$, $(13,243,256)\mapsto-7$, $(11,21,32)\mapsto-4$ (89 instances).
- The degenerate triple $(1,1,2)$ has $W_2(1,1)=0$.

So a 2-adic KS order built from $\delta_2$ is **not canonical**: it depends on which two of the three points are paired. By Theorem 1.1 no $\delta$-ring containing $\mathbb Z_2$ can repair this on constant lifts of the point (List A, A-3).

**Theorem 1.5 (no archimedean contraction; PROVED, COMPUTED).**
- $|W_p(a,b)|\le 2H^{p+1}/p$, and on $(1,N-1,N)$ we have $\log|W_p|/\log N\to p$. The verifier gets 2.988, 4.983 and 6.979 at $N=10^{40}$ for $p=3,5,7$.
- Mason's second step, $\deg W\le\deg a+\deg b-1$, therefore has no Buium analogue. The bound $\log|abc|\le\log|W_p|$ implied by $abc\mid W_p$ is weaker than the trivial bound.
- *Precise localisation.* Z5 on `SI-10` amounts to an archimedean bound for **one** integer $\kappa$ with $v_p(\kappa)\ge v_p(abc)-1$ at every $p\mid abc$. The smallest positive such integer is $abc/\mathrm{rad}(abc)$, so the archimedean half is abc itself (anchor Thm 3.2(1)).
- A literal Mason transfer, $|\kappa|\le C|ab|$, would give $c\le C\,\mathrm{rad}(abc)$, which is false. It fails on $(1,2^{p(p-1)}-1,2^{p(p-1)})$, where $p^2\mid2^{p(p-1)}-1$ by Euler's theorem.

**Theorem 1.6 (cross-prime jets never commute; PROVED, COMPUTED).** For distinct primes $p,q$, the map $K_{p,q}=\delta_p\delta_q-\delta_q\delta_p$ is a polynomial of exact degree $pq$ with leading coefficient
$$-\frac{(-1)^p}{p\,q^p}+\frac{(-1)^q}{q\,p^q}\neq0,$$
because $pq^p=qp^q$ would force $q^{p-1}=p^{q-1}$.
- Values: $K_{2,3}(2)=-3$, $K_{2,5}(2)=-21$, $K_{3,5}(2)=64$, $K_{3,7}(2)=1920$, $K_{2,7}(2)=-171$. The leading coefficients are $-7/72$, $-21/800$, $56/30375$, $680/750141$ and $-71/6272$.
- By Theorem 1.1 this holds in **every** domain in which $p$ and $q$ are non-units.
- Borger's commuting Frobenius lifts ($\psi_p=\mathrm{id}$ on $\mathbb Z$) do not make the jets commute. A global "arithmetic jet line" assembled from the $\delta_p$ is not a product, and there is no $\delta_\infty$: Theorem 1.5 shows that no $p$-derivation has bounded archimedean shift.

**Theorem 1.7 (log-derivation = Fermat quotient; PROVED, COMPUTED).** For $p\nmid u$: $\delta_p(u)/u^p\equiv-q_p(u)=-(u^{p-1}-1)/p\pmod p$. It is additive modulo $p$ (checked for $p\le13$). This is a single-prime homomorphism $\mathbb Z_{(p)}^\times\to\mathbb F_p$ with no archimedean partner.

**Theorem 1.8 (Z1 obstruction: the root stack has no 2-derivation; PROVED, COMPUTED).** For $b\ge2$, the ring
$$R_{(b-1)/b}=\bigoplus_m2^{\lceil(b-1)m/b\rceil}\mathbb Z_2t^m=\mathbb Z_2[A,C]/(A^b-2C),\qquad A=2t,\ C=2^{b-1}t^b,$$
admits no 2-derivation. In particular this holds for the Z1 ring $R_{7/8}$ ([anchor](opus_audit_w16_6p1_dyadic_e4.md#L222-L222)).

*Proof.*
- Let $w$ be the monomial valuation on $\mathbb Q_2(t)$ with $w(2)=1$ and $w(t)=-(b-1)/b$. Then $w\ge0$ on $R$, $w(A)=1/b$ and $w(C)=0$.
- A Frobenius lift $\varphi$ satisfies $\varphi(A)=A^2+2y$ with $y\in R$, so $w(\varphi(A))\ge\min(2/b,1)$.
- From $\varphi(A)^b=2\varphi(C)$ we get $w(\varphi(C))\ge\min(2,b)-1\ge1$.
- But $w(C^2)=0$, so $w(\varphi(C)-C^2)=0$, while $\varphi(C)-C^2=2\delta(C)\in2R$ would need $w\ge1$. ∎

The same argument shows that no totally ramified $\mathbb Z_p[\pi]$ with $e\ge2$ admits a $p$-derivation, since $v(\pi^p+py)\ge\min(p/e,1)>1/e$. The verifier certifies $b=8,6,3$ on 10 random $y$ each, and the selftest rejects the claim "$\varphi(C)\equiv C^2\bmod 2R$". **Buium geometry cannot carry the rounded $\mathbb Q$-divisor structure of Z1.**

**Z2 test.** At five-cycle primes $p$, the ring $\mathbb Z_p[T]/(h)$ is unramified of degree 5. Its unique Frobenius lift $\varphi$ gives $\mathrm{Vand}(T,\varphi T,\dots,\varphi^4T)=\varepsilon_p\cdot41959$ (§6.2).
- For odd $p$ this needs only $\varphi\bmod p=(x\mapsto x^p)$, so $\delta_p$ adds nothing.
- **At $p=2$ the reduction is blind**, because $41959\equiv-41959\pmod2$. The label $\varepsilon_2=-1$ needs $\varphi\bmod4$, which is $\delta_2(T)\equiv1+T\pmod2$ (COMPUTED).
- So Buium sees $5A/5B$ over the base $\mathbb Z[T]/(h)$, one prime at a time, and only at $p=2$ does it need the first jet. Over the base $\mathbb Z$ it sees nothing.

**Gate.**
- G1 FAIL: single-prime $\delta$'s; the only cross-prime object, $K_{p,q}$, is an explicit polynomial with no positivity content.
- G2 partial: only over the base $\mathbb Z[T]/(h)$.
- G3 PASS: Theorems 1.2–1.8.
- G4 PASS: Buium is the characteristic-0 Wronskian without degree contraction (Theorem 1.5).
- G5 PASS: class impossibility via Theorem 2.3 and S-blindness (§6.1).

---

## 2. Candidate 2: Borger $\mathbb F_1$-geometry ($\Lambda$-rings, big Witt vectors)

**Theorem 2.1 (collapse on $\mathbb Z$; PROVED, COMPUTED).**
- The only ring endomorphism of $\mathbb Z$ is the identity, and $n^p\equiv n\pmod p$. So $\mathbb Z$ has the unique $\Lambda$-structure $\psi_p=\mathrm{id}$, and its $p$-derivations are the $\delta_p$ of §1.
- The canonical map $\mathbb Z\to W(\mathbb Z)$ sends $n$ to the Witt vector with constant ghost vector $(n,n,\dots)$, i.e. to $(1-t)^{-n}$. Its Witt coordinates are integers with $a_p(n)=\delta_p(n)$. For example, $n=7$ gives $(7,-21,-112,-819,-3360,\dots)$, and these hold for $n\in\{-3,2,5,7,12\}$ up to degree 12.
- So on $\mathbb Z$, Borger's $\mathbb F_1$-descent datum is exactly the family $\{\delta_p\}$ together with the trivial relation $\psi_p\psi_q=\psi_q\psi_p$. Theorems 1.2–1.8 transfer verbatim.

**Theorem 2.2 (Witt carries are valuation-linear; PROVED, COMPUTED).** The Witt vector $D=[a]+[b]-[c]$ has ghost components $a^n+b^n-c^n$ and coordinates
$$d_1=0,\quad d_2=-ab,\quad d_3=-abc,\quad d_p=C_p(a,b)\ (p\text{ prime}),$$
all integral up to degree 12 on 40 triples. For odd $p\nmid abc$ we have $abc\mid d_p$, because $a^p+b^p\equiv0\pmod{a+b}$. Every Witt or ghost invariant of an `SI-10` point is therefore divisible by full powers of $abc$ and never by $\mathrm{rad}$ alone, which is a valuation-linear carrier. The atlas kills the corresponding positivity spec (§7).

**Theorem 2.3 ($\Lambda$-terms are polynomial and cannot produce the conductor; PROVED).**
- Every function $\mathbb Z^3\to\mathbb Q$ obtained by composing ring operations, $\psi_p$ and $\delta_p$ is a polynomial with rational coefficients.
- No polynomial agrees with `naturalRadical` ([L15](../../statements_only/statements_only/AbcInequalityRationals.lean#L15-L15)) on $\{\text{primes}\}\cup\{4\}$: agreement on infinitely many primes forces $P(x)=x$, but $\mathrm{rad}(4)=2$.
- So $\mathrm{rad}(abc)$, the right-hand side of [`NaturalInequalityAt`](../../statements_only/statements_only/AbcInequalityRationals.lean#L17-L18), is **not** a finite $\Lambda$-expression. Any Z5 mechanism must be infinitary, i.e. a sum over all primes of indicator-type terms.

**Theorem 2.4 (no absolute Frobenius lifts at the oriented primes; PROVED, COMPUTED).** Let $p$ be a five-cycle prime (unramified, $h$ irreducible mod $p$). Then none of $O_{K_h}$, $O_{F_{12}}$, $O_{L_h}$, localised at $p$, admits an endomorphism $\psi$ with $\psi(x)\equiv x^p\pmod p$.
- *$F_{12}=L_h^{C_5}$.* A five-cycle acts on $A_5/C_5$ with cycle type $(1,1,5,5)$ (COMPUTED). Hence $pO_{F_{12}}=\mathfrak p_1\mathfrak p_2\mathfrak q_1\mathfrak q_2$ with residue degrees $1,1,5,5$.
  - $\psi$ extends to a field endomorphism, hence an automorphism, of $F_{12}$. So $\psi\in\mathrm{Aut}(F_{12})=N_{A_5}(C_5)/C_5\simeq C_2$ (COMPUTED: $|N(C_5)|=10$).
  - $\psi$ preserves $\mathfrak q_1$ and would induce the order-5 Frobenius on $O/\mathfrak q_1=\mathbb F_{p^5}$. An element of order $\le2$ cannot do that.
- *$K_h$.* $\mathrm{Aut}(K_h)=N(A_4)/A_4=1$ (COMPUTED), and the residue field is $\mathbb F_{p^5}$.
- *$L_h$.* $\psi$ would be an element of $A_5$ equal to $\mathrm{Frob}_{\mathfrak P}$ for every $\mathfrak P\mid p$. Such an element is central, hence trivial, which contradicts a nontrivial Frobenius. ∎

Borger's absolute $\mathbb F_1$-geometry thus excludes *exactly* the primes that carry the $5A/5B$ data.

**Theorem 2.5 (relative $\Lambda$ over $O_{F_{12}}$ carries the T-3 labels; PROVED, COMPUTED).**
- $L_h/F_{12}$ is cyclic of degree 5. At unramified $\mathfrak p$ the Frobenius $\psi_{\mathfrak p}\in\mathrm{Gal}(L_h/F_{12})=C_5$ is a relative Frobenius lift, and these lifts commute.
- At a five-cycle $p$, the Frobenius elements at the two degree-1 primes lie in $C_5$ and in the class of $\mathrm{Frob}_p$: $\{c,c^4\}$ for 5A and $\{c^2,c^3\}$ for 5B (COMPUTED).
- So $\xi_1(\psi_{\mathfrak p_1})+\xi_1(\psi_{\mathfrak p_2})=(-1+\sqrt5)/2$ or $(-1-\sqrt5)/2$, and $\xi_1-\xi_2$ summed over the two primes is $\pm\sqrt5$, the sign being the $5A/5B$ label of $\mathrm{Frob}_p$. This is T-3's datum $\sqrt5D(s)=-L'/L(s,\xi_1)+L'/L(s,\xi_2)$ ([anchor](opus_audit_w16_6p2_and_carbon_crosscheck.md#L126-L128)).
- Relative $\Lambda$ passes Gate 2 at the level of labels. It supplies no zero-free strip: by T-2 ([anchor](opus_audit_w16_6p2_and_carbon_crosscheck.md#L115-L122)), no algebraic or meromorphic datum gives a power saving.

**Gate.**
- G1 FAIL.
- G2 PASS relative / FAIL absolute.
- G3 PASS.
- G4 partial: the $\mathbb F_q(t)$ analogue has $\psi=$ Frobenius on constants.
- G5 PASS: Theorems 2.3 and 2.4.

---

## 3. Candidate 3: liquid / condensed analytic geometry, plus prismatic / $q$-de Rham

**Theorem 3.1 (the key observation is correct; PROVED, COMPUTED).**
- The archive exponent is $2/m$ in both [L97](../../statements_only/statements_only/SharpMordellConjecture.lean#L97-L97) and [L427](../../statements_only/statements_only/SharpMordellConjecture.lean#L427-L427). For $r=2/m\le1$ the pointwise inequality $|a+b|^r\le|a|^r+|b|^r$ makes $N_m(\eta)=\int|\eta|^{2/m}$ an $r$-norm (checked on 600 random complex pairs for each $m=2..12$; it fails at $r=3/2$, a selftest control).
- For $m\ge3$ the unit ball is not convex. On a two-point measure, $N(x)=N(y)=1$ but $N((x+y)/2)=2^{1-2/m}>1$.
- So `HasUnitMass` lives in the $p$-Banach range $0<p<1$ in which Clausen–Scholze's liquid formalism operates.
- **It is a graded family.** By Hölder, $B_{m_1}\cdot B_{m_2}\subseteq B_{m_1+m_2}$, the archimedean twin of $I_{m_1}I_{m_2}\subseteq I_{m_1+m_2}$.

**Theorem 3.2 (convex-shadow lemma: the liquid structure is invisible to the archive; PROVED).** Let $B$ be any balanced set in a complex vector space and $\ell$ any linear functional. Then $\sup_B|\ell|=\sup_{\Gamma(B)}|\ell|$, where $\Gamma$ is the absolutely convex hull.
- *Proof.* If $y=\sum\lambda_ix_i$ with $\sum|\lambda_i|\le1$, then $|\ell(y)|\le\sum|\lambda_i||\ell(x_i)|$. ∎
- The archimedean term of `CanonicalLe` ([L436–L441](../../statements_only/statements_only/SharpMordellConjecture.lean#L436-L441)) is $\sup\log|a|$ over sections of mass at most 1, and the value map $s\mapsto a=s(x)$ is linear. So $M_\infty(m)=\log\|\mathrm{ev}\|^*_{\Gamma(B_m)}$ depends only on the **convex** normed space $(V,\Gamma(B_m))$.
- The verifier checks that on $\ell^r_n$, $\sup_{B_r}|\ell|=\max|c_i|=\sup_{\ell^1\text{-ball}}|\ell|$ for $r=2/3,2/5,1/4$.

Hence **Z3 unifies with Z1 inside ordinary adelic normed vector bundles** (Bost–Gaudron type). The non-locally-convex structure, which is the specifically liquid feature, carries no archive information. This is a theorem about the archive's quantifiers, not about liquid geometry in general.

**Proposition 3.3 (Mahler limit; COMPUTED, classical).** For fixed $f$ and a probability measure $\mu$, $\|f\|_{L^{2/m}(\mu)}\downarrow\exp\int\log|f|\,d\mu$ as $m\to\infty$.
- On the unit circle with $f=z-a$ the verifier gets $2.0865,\ 2.0089,\ 2.0009,\ 2.00009\to2$ for $a=2$, and $1.0432\to1.00005$ for $a=1/2$ ($m=3,30,300,3000$).
- So the $r\to0$ end of the liquid scale is the Arakelov/Green (Mahler) integral.
- The ½ log log defect of the anchor (Thm 1.4) is therefore a supremum-over-witnesses effect, since pole orders up to $m-1$ grow with $m$. It is not a property of the limit norm.

**Proposition 3.4 (what normalisation erases; PROVED).**
- The defect $\lceil7m/8\rceil-7m/8$ lies in $[0,7/8]$, with maximum $7/8$. Every $1/m$-normalised functional sees only the slope $7/8$.
- The root-stack jump $I_1^{\otimes8}\subsetneq I_8$ is a lattice (solid $\mathbb Z_2$-module) phenomenon, visible only at finite $m$. The first degree separating $7/8$ from $3/4$ is $m=4$.
- The condensed/solid side holds Z1 exactly as ordinary $\mathbb Z_2$-lattices do, with no gain.
- The $\theta=ds+s\,dt$ non-seminorm obstruction is untouched, because it concerns the valuation-ring quantifier, not the norm (§4).

**Theorem 3.5 (prismatic home for Z1; PROVED, COMPUTED).** With $\varphi(u)=u^2$, the pair $(\mathbb Z_2[[u]],(u^8-2))$ is a prism:
$$\delta(u^8-2)=\frac{(u^{16}-2)-(u^8-2)^2}{2}=2u^8-3\in\mathbb Z_2[[u]]^\times .$$
Its Hodge–Tate quotient is $\mathbb Z_2[2^{1/8}]$, the $e=8$ root-stack ring that Theorem 1.8 shows carries **no** $\delta$-structure.
- More generally, $E=u^e-p$ is distinguished for $(p,e)=(2,8),(2,4),(2,6),(3,2),(3,4),(5,2)$, with $\delta(E)(0)=-3,-3,-3,8,8,624$.
- In graded form, $\delta(A^8-2C)=2A^8C-3C^2$, which is a unit exactly when $C$ is.
- Breuil–Kisin prisms are thus the only structure among the five candidates that is $\delta$-compatible (the Z5 direction) and realises the wild root stack (Z1). Distinguishedness, "$\delta(d)$ is a unit", is the $p$-adic form of $\frac{d}{dt}(t)=1$: it is a local KS non-vanishing.

**Theorem 3.6 (prismatic / $q$-de Rham reduce to Candidates 1 and 2; PROVED, COMPUTED).**
- Prisms are $\delta$-rings at a single $p$ (definition), so S-blindness (§6.1) applies.
- $\delta([p]_q)(1)=1-p^{p-1}$, a unit ($-1,-8,-624,-117648$ for $p=2,3,5,7$), and $[p]_q\equiv(q-1)^{p-1}\pmod p$.
- For $p\ne\ell$: $\delta_p([\ell]_q)\in\mathbb Z[q]$, and it specialises at $q=1$ to $\delta_p(\ell)$.
- $\psi_p\psi_\ell=\psi_\ell\psi_p$ on $\mathbb Z[q]$. The global $q$-de Rham base is therefore the Borger $\Lambda$-ring $\mathbb Z[q]$ with $\psi_n(q)=q^n$, and its specialisation $q=1$ is the Habiro collapse $F(\zeta_p)\equiv F(1)$ already PROVED in the record ([anchor](opus_audit_w16_6p2_and_carbon_crosscheck.md#L136-L147)).
- On Z2, prismatic F-crystals are local ($G_{\mathbb Q_p}$-representations). No finite set of local data controls the divisor of $L(s,\xi_1)/L(s,\xi_2)$ (T-2).

**Gate.**
- G1 FAIL.
- G2 FAIL.
- G3 PASS: Theorems 3.2, 3.5, 3.6.
- G4 partial.
- G5 PASS: the convex-shadow lemma is a class theorem for every non-locally-convex refinement of `HasUnitMass` read through sup-of-evaluation functionals.

---

## 4. Candidate 4: Connes–Consani arithmetic site, scaling site and adele class space

**Theorem 4.1 (tropical derivations are scalings; PROVED, COMPUTED).** Let $D$ be a derivation of $(\mathbb R\cup\{-\infty\},\max,+)$, i.e. $D(\max(x,y))=\max(Dx,Dy)$ and $D(x+y)=\max(Dx+y,\,x+Dy)$. Then either $D\equiv-\infty$ or $D(x)=x+c$ for a constant $c$.

*Proof.* Put $g=D-\mathrm{id}$. The Leibniz rule becomes $g(x+y)=\max(g(x),g(y))$.
- Taking $y=0$ gives $g\ge g(0)$.
- Taking $y=-x$ gives $g(0)\ge g(x)$.
- So $g$ is constant. If $g(x_0)=-\infty$ for some $x_0$, then $g(0)=-\infty$ and $D\equiv-\infty$. ∎

The verifier brute-forces all $4^7$ maps on a window, finds only the 4 constants, and confirms that $x+c$ is a derivation.

So the only base-direction derivation of the tropical semifield is the generator of the scaling flow $x\mapsto x+\log\lambda$, and its tropical logarithmic derivative is constant. On `SI-10` it sends $(\log|a|,\log|b|,\log|c|)$ to a translate and carries **no conductor**. Z5 FAILS.

**Proposition 4.2 (Z1: tropical upper cover, non-tropical lower bound; PROVED, COMPUTED).**
- The upper bound for $7/8$ on the (III, 6) stratum is a max-plus computation. The cover $\{t,h',w\}$ bound is piecewise linear in $c=\nu(t)$ with maximum exactly $7/8$, attained only at $c=17/8$ (210-point grid plus breakpoints; [anchor §3.4](opus_audit_w16_6p1_dyadic_e4.md#L140-L152)).
- The **lower** bound fails tropically. The orthogonal basis $\{1,t,z,tz\}$ has values $0,\tfrac12,\tfrac94,\tfrac{11}4$, all in the value group $\tfrac18\mathbb Z$ of $\mathbb Q_2(h)$ (generated by $\nu(h)=17/8$). So for every pair of basis elements there are scalars that tie their values, and tropical non-cancellation cannot certify $\nu(\sum c_ib_i)=\min$.
- The certificate needs the residue independence of $\bar Z^{0,2,1,3}$ over $\mathbb F_2(\bar Z^4)$: a purely inseparable residue tower ($\bar Z^2=\bar T$ in characteristic 2), which a max-plus structure does not record.
- The root-stack rounding $\lceil7m/8\rceil$ is a step function, not a convex piecewise-affine $\mathbb Z_{\max}$ function. Whether Connes–Consani's Riemann–Roch on periodic orbits reproduces it is OPEN (List A, A-9).

**Proposition 4.3 (the $\theta$-obstruction; PROVED, COMPUTED).** Take $\theta=ds+s\,dt$ and $D=\partial_t-s\partial_s$, so that $\theta(D)=0$.
1. $D(se^t)=0$, but $D$ has no nonconstant rational first integral on $\mathbb Q(s,t)$.
   - *Proof.* Suppose $D(P/Q)=0$ in lowest terms. Then $P\mid DP$, and $D$ does not raise the total degree, so $DP=\lambda P$ with $\lambda\in\mathbb Q$.
   - Comparing $t$-leading coefficients gives $P=cs^k$ with $\lambda=-k$, since the only polynomial kernel is the constants. The same holds for $Q$, and $D(s^{k-l})=0$ forces $k=l$. ∎
   - Verifier: the polynomial kernel up to degree 6 is the constants, and the Darboux polynomials with cofactors $\lambda=-4,\dots,1$ are exactly $cs^{-\lambda}$, with none for $\lambda>0$.
2. In the scaling coordinate $u=e^t$: $\theta=ds+(s/u)\,du=s\,\mathrm{dlog}(su)$, which is a rational dlog.

The scaling flow therefore removes the obstruction only after the **transcendental** change of variable $u=e^t$. That change is not an automorphism of the archive's function field. The Connes–Consani structure does not act on the archive's `IsLogarithmic` objects ([L413–L414](../../statements_only/statements_only/SharpMordellConjecture.lean#L413-L414)).

**Theorem 4.4 (Z2: small-support Weil functionals cannot separate $\xi_1$ from $\xi_2$; PROVED given the standard explicit formula, COMPUTED).** Let $g$ be a test function on $\mathbb R_{>0}$ with $\operatorname{supp}g\subset(1/2,2)$. Then $W_{\xi_1}(g)=W_{\xi_2}(g)$, for the following reasons.
- **Gamma factors agree.** $h$ has 5 real roots (COMPUTED), so $L_h$ is totally real, and both $\xi_i$ are trivial at the 12 real places of $F_{12}$.
- **Conductors agree.** $\xi_2\in\{\xi_1^2,\xi_1^3\}$ has the same kernel as $\xi_1$ because 5 is prime (this also follows from T-3).
- **No prime-power terms.** $N\mathfrak p^k\ge2$ for every prime ideal.

The window is sharp: $h$ is irreducible mod 2, so 2 is a five-cycle prime, $F_{12}$ has two degree-1 primes of norm 2, and $\sum_{\mathfrak p\mid2}(\xi_1-\xi_2)(\mathfrak p)=\pm\sqrt5\neq0$, the sign being the $5A/5B$ label of $\mathrm{Frob}_2$ (recorded as $\varepsilon_2=-1$).

Any positivity theorem proved on test functions supported in $(1/2,2)$ is blind to $5A/5B$. This includes the Connes–Consani archimedean positivity on $[2^{-1/2},2^{1/2}]$ and Yoshida-type small-support positivity (List A, A-10). This sharpens Carbon C-06 ($W_\infty\equiv0$ on the oriented functional, [anchor](opus_audit_w16_6p2_and_carbon_crosscheck.md#L155-L162)) from the archimedean term to the whole explicit formula in this window. Whether positivity on *large* supports separates them without assuming GRH on $F_{12}$ is the open T-3 wall itself.

**Gate.**
- G1 FAIL: Theorem 4.1.
- G2 FAIL: Theorem 4.4.
- G3 PASS.
- G4 partial: the $\mathbb F_q$ arithmetic site has a genuine Frobenius.
- G5 PASS: Theorems 4.1 and 4.4 are class impossibilities for tropical KS maps and for small-support positivity.

---

## 5. Candidate 5: IUT / Frobenioid / $\Theta$-link (pure mathematics only)

Only checkable algebra is used here. No claim is made about the truth or falsity of the IUT papers' final inequality.

**Proposition 5.1 (the q-pilot is valuation-linear; PROVED, COMPUTED).**
- The Frey curve $y^2=x(x-a)(x+b)$ has $\Delta=16a^2b^2c^2$ and $c_4=16(a^2+ab+b^2)$ (symbolic).
- At every odd $p\mid abc$, $p\nmid c_4$, so the reduction is multiplicative with $v_p(q_p)=v_p(\Delta)=2v_p(abc)$ (903 prime–triple checks).
- So the q-pilot degree $\sum_pv_p(q_p)\log p$ is valuation-linear in $abc$. The product formula nets it to the archimedean size (`SI-09`, [atlas L26](../../calibration/ATLAS.md#L26-L26)), and the atlas kills its positivity spec (§7).
- On the blindness pairs $(1,N-1,N)$ with $N=3^{2^k}$, against Bertrand primes, the q-pilot degrees differ by $-0.848,-0.098,-0.001,0,0$ ($k=1..5$) while the conductor gap is at least $0.29,0.98,1.67,2.37,3.06$. The q-pilot is conductor-blind, exactly like the archive profile ([anchor Thm 3.2(2)](opus_w16_hasunitmass_polarforms_disc_duality.md#L244-L245)).

**Lemma 5.2 (redundancy; PROVED).** Suppose the $\Theta$-link scales the value-group datum at label $j$ by $j^2$, and the two copies are identified compatibly with one real line ($\lambda_j=\mathrm{id}$, the Scholze–Stix reading). Then $j^2D=D$ for some $j\ge2$ forces $D=0$.

If instead $\lambda_j$ is scaling by $j^2$, the comparison is a tautology. The average of $j^2$ over $j=1..\ell^*$, with $\ell^*=(\ell-1)/2$, is exactly $\ell(\ell+1)/12$ (symbolic). So any non-tautological inequality must come from the indeterminacy (blurring) volumes.

**Proposition 5.3 (where the conductor enters; PROVED as a structural statement).**
- The indeterminacy volumes $\mathrm{vol}(\mathrm{Ind}_v)$ are attached to the bad places $v$. Each depends on the local field and not on $v(q_v)$, so their sum is an **indicator-type** carrier, $\sum_{v\ \mathrm{bad}}c_v$. That is how $\mathrm{rad}$ enters, through the bad set of the Frey curve, which is $\{p\mid abc\}$ up to 2.
- This channel is external to the archive's local Forms data, so it does not contradict anchor Thm 3.2(2).
- It is placewise. Its only non-placewise ingredient is the multiradial comparison "(avg $j^2$ − 1)·deg q ≤ Σ vol(Ind_v)". **That comparison is precisely the Z5 step**, and on `SI-10` it has abc strength (anchor Thm 3.2(1)). It is not verified here (List A, A-12).
- Under Lemma 5.2, the decoupled copy evaluates the same local profile unless this global bridge is inserted. This is the Scholze–Stix redundancy, recorded here as an algebraic dichotomy rather than adjudicated.

**Proposition 5.4 (Z1 and Z2; PROVED).**
- IUT works with semistable (q-parameter) data after base change. Normalised base-field values are monotone under base change, and the wild constant-witness excesses ($\lceil7m/8\rceil$ against $m/2$) are erased by stable reduction ([anchor §1.7](opus_w16_hasunitmass_polarforms_disc_duality.md#L163-L178)). So the IUT input carries none of the Z1 base-field excess.
- It carries no $A_5$ oriented datum, so Gate 2 FAILS.

**Gate.**
- G1 claimed, not verifiable here.
- G2 FAIL.
- G3 OPEN.
- G4 partial.
- G5 FAIL as a verifiable mechanism: the bridge is unproved within this filter.

---

## 6. Cross-candidate results

### 6.1 S-blindness theorem (PROVED; COMPUTED instance)

**Theorem 6.1.** Fix a finite set $S$ of primes and $K\ge1$, and put $M=\prod_{p\in S}p^K$. Fix an odd prime $\ell\notin S$ and a prime $r\notin S\cup\{\ell\}$, and let $d=\mathrm{ord}_\ell(r)$. Then there are infinitely many $k$ for which
- $N_k=r^{d\ell^kt}$ (with $t$ fixed and prime to $\ell$), and
- a prime $P_k\equiv N_k\pmod M$ with $P_k\in(N_k,2N_k]$

satisfy all of the following:
1. the residues of $(1,N_k-1,N_k)$ and $(1,P_k-1,P_k)$ agree mod $M$, so for $K$ large their $S$-adic valuation vectors agree;
2. their archimedean log-coordinates agree within $\log2$, so their `HasUnitMass` profiles agree within $O(1)$ (anchor Thm 1.4);
3. $\log\mathrm{rad}(P_k(P_k-1))-\log\mathrm{rad}(N_k(N_k-1))\ge(k+v_\ell(r^d-1)-1)\log\ell-\log r\to\infty$.

*Proof.*
- **Residues.** $r^e\bmod M$ depends on $e\bmod\mathrm{ord}_M(r)$, so along a subsequence $N_k\bmod M$ is constant.
- **Primes.** $P_k$ exists by the prime number theorem in arithmetic progressions with fixed modulus $M$; note $\gcd(N_k,M)=1$.
- **Bounded $S$-depth.** For $p\in S$, $v_p(N_k-1)$ is bounded along $k$ by lifting the exponent, since $v_p(d\ell^kt)$ is constant.
- **$\ell$-depth.** For odd $\ell$, lifting the exponent gives $v_\ell(N_k-1)=v_\ell(r^d-1)+k$.
- **Conductor gap.** $\mathrm{rad}(N_k(N_k-1))\le r(N_k-1)/\ell^{v_\ell(N_k-1)-1}$ while $\mathrm{rad}(P_k(P_k-1))\ge P_k>N_k$. ∎

**Corollary 6.2 (class impossibility).** No functional of the form
$$\Phi=\Phi_\infty(\log|a|,\log|b|,\log|c|)+\Phi_S\bigl((a,b,c)\bmod M\bigr),\qquad\Phi_\infty\ L\text{-Lipschitz},$$
satisfies $|\Phi-\log\mathrm{rad}(abc)|\le C$ on `SI-10`. This covers:
- the archive profile together with Buium, prismatic or Witt data at finitely many primes and bounded precision;
- one-place liquid data.

So **Z5 requires infinitely many primes.**

**Instance (COMPUTED).** $S=\{2,3,5\}$, $\ell=7$, $r=47$, $M=8640$, $N_k=47^{6\cdot7^k}$.
- $N_k\equiv3169\pmod{8640}$ for all $k\le8$, and $v_7(N_k-1)=k+1$ for $k\le8$.
- $k=0$: $N_0=10{,}779{,}215{,}329$ and $P_0=N_0+2\cdot8640=10{,}779{,}232{,}609$ (prime). Then $N_0-1=2^5\,3^2\,7\cdot23\cdot37\cdot61\cdot103$ and $P_0-1=2^5\,3^2\cdot19\cdot1969889$. The $S$-data are identical, the bound gives a gap $\ge1.813$, and the exact gap is $19.251$.
- $k=1$: $N_1$ has 71 digits, $P_1=N_1+8640$ is prime, and the gap is $\ge3.759$.

### 6.2 `SI-05` sign table (COMPUTED)

- $\mathrm{disc}\,h=41959^2$, with 41959 prime, and $h$ has 5 real roots.
- There are 16 five-cycle primes in $[3,200)$, with $\varepsilon_p$:

| 5 | 7 | 11 | 29 | 41 | 43 | 47 | 59 | 67 | 71 | 109 | 127 | 151 | 167 | 179 | 197 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| − | + | − | + | + | + | − | + | − | + | − | − | + | − | + | − |

- This reproduces the atlas labels −, +, − at 5, 7, 11 ([atlas L16](../../calibration/ATLAS.md#L16-L16)) and the record's 16-prime census.
- $\varepsilon_2=-1$, obtained from the unique Frobenius lift $T\mapsto T^2+2(1+T)$ in $\mathbb Z/4[T]/(h)$.
- The $(k/5)$ law holds for $k=2,3,4$ at the first 8 primes.
- $\chi_3-\chi_{3'}=\sqrt5(\mathbf 1_{5A}-\mathbf 1_{5B})$ exactly.

### 6.3 Why $p=2$ concentrates everything (PROVED observation)

$\delta_p$ is an odd function exactly when $p$ is odd. At $p=2$:
- (i) Z1's 7/8 arises from an $e=8$ root stack that has no $\delta$-structure (Theorem 1.8) but is a Breuil–Kisin quotient (Theorem 3.5);
- (ii) the Buium KS order is presentation-dependent (Theorem 1.4);
- (iii) the Z2 label $\varepsilon_2$ is a first-jet quantity (§1).

That the anchors' +1/8 excess also sits on the 2-adic $Q_8$ stratum is consistent with this, but no causal link is claimed (List A, A-4).

---

## 7. Live Calibration Atlas `--screen` runs (COMPUTED)

All 15 specs use the 13-key schema. They run in parallel in a `TemporaryDirectory` through `uv run --offline --with sympy python3 -B tools/check_calibration_atlas.py --screen`. `NOT_YET_REFUTED` means only that a spec survives the negative pre-filter.

| Spec (`w16-5g-…`) | Encodes | Verdict | Codes | Exit |
|---|---|---|---|---:|
| `c1-buium-wronskian-abc-divides` | Thm 1.2 carrier $abc\mid W_p$ as positivity | KILLED | CONSERVATION_COLLAPSE | 1 |
| `c1-buium-ks-orders` | nonlinear KS orders, certified slopes, zero trap gains | NOT_YET_REFUTED | — | 0 |
| `c1-delta-unramified-slope` | a $\delta$-compatible unramified structure forcing slope 1 on $x^3-x$ | KILLED | WILD_SLOPE_MISMATCH | 1 |
| `c2-witt-carry-positivity` | Witt carries as positivity | KILLED | CONSERVATION_COLLAPSE | 1 |
| `c2-relative-lambda-f12` | relative $\Lambda$ labels, nonlinear | NOT_YET_REFUTED | — | 0 |
| `c2-ghost-jet-gain` | ghost gain $mh$ against $d\binom{m+1}2$ | KILLED | CONSERVATION_COLLAPSE | 1 |
| `c3-liquid-linear-gain` | liquid gain $mh$ against jets | KILLED | CONSERVATION_COLLAPSE | 1 |
| `c3-bk-prism-root-stack` | BK prism, certified slopes | NOT_YET_REFUTED | — | 0 |
| `c3-convex-shadow-invariant` | readout $\mu^{12}\Delta$ | NOT_YET_REFUTED | — | 0 |
| `c4-archimedean-weil-positivity` | $m^2h_w$ gain, $h_w$ uncertified | CONDITIONAL_ON_LOWER_BOUND | UNPROVED_LOWER_BOUND_SMUGGLED | 0 |
| `c4-universal-arch-offset` | positive gain on `cm_E0xE0` | KILLED | FALSE_POSITIVE_ON_TRAP | 1 |
| `c4-tropical-slope` | tropical cover, certified slopes | NOT_YET_REFUTED | — | 0 |
| `c5-iut-q-pilot` | q-pilot as positivity | KILLED | CONSERVATION_COLLAPSE | 1 |
| `c5-iut-indeterminacy-volume` | $m^2h_{\rm ind}$, declared $h_{\rm ind}>d/2$ | NOT_YET_REFUTED | — | 0 |
| `c5-theta-readout-unnormalised` | readout $\mu^4c_4\Delta$ | KILLED | BASIS_DEPENDENT | 1 |

A sixteenth, flipped-expectation control (`mutation-delta-slope`) is rejected in `--selftest`.

---

## 8. Synthesis

### 8.1 Scoreboard (Candidate × {Z1, Z3, Z5, Z2, 5-Point Gate, Exact obstruction})

✓ = match or construction proved; ◐ = partial (scope stated); ✗ = obstruction proved; ? = unverified.

| Candidate | Z1 (7/8, $R_{7/8}$) | Z3 (`HasUnitMass`) | Z5 (base KS) | Z2 ($5A/5B$, $\xi_1/\xi_2$) | 5-Point Gate | Exact obstruction |
|---|---|---|---|---|---|---|
| 1 Buium $\delta_p$ | ✗ no 2-derivation on $R_{7/8}$ | ✗ no $\delta_\infty$; $\lvert W_p\rvert\asymp H^p$ | ◐ exact finite half: $v_p=v_p(abc)-1$ at odd $p$; 2-adic anomaly | ◐ only over $\mathbb Z[T]/(h)$; first jet at $p=2$ | G1✗ G2◐ G3✓ G4✓ G5✓ → FAIL | Thms 1.4, 1.5, 1.6, 1.8 |
| 2 Borger $\Lambda$/$W$ | ✗ (as C1) | ✗ | ✗ collapses to C1; Witt carries valuation-linear | ◐ absolute ✗ (Thm 2.4); relative over $O_{F_{12}}$ ✓ labels | G1✗ G2◐ G3✓ G4◐ G5✓ → FAIL | Thms 2.2, 2.3, 2.4 |
| 3 Liquid + prismatic | ✓ BK prism realises the root stack; liquid sees slope only | ◐ holds but inert (convex shadow) | ✗ single-prime $\delta$; $q$-dR → Habiro | ✗ local only | G1✗ G2✗ G3✓ G4◐ G5✓ → FAIL | Thms 3.2, 3.6, 6.1 |
| 4 Scaling site | ◐ upper cover tropical; lower bound not | ◐ $\theta$ cured only by $u=e^t$ | ✗ $\mathrm{Der}(\mathbb R_{\max})$ = translations | ✗ $W_{\xi_1}=W_{\xi_2}$ on $(1/2,2)$ | G1✗ G2✗ G3✓ G4◐ G5✓ → FAIL | Thms 4.1, 4.4, Prop 4.2 |
| 5 IUT (pure math) | ✗ semistable data erase the base-field excess | ◐ log-volumes, no $2/m$ | ? multiradial step = Z5 (abc strength), unverified | ✗ no oriented datum | G1? G2✗ G3 OPEN G4◐ G5✗ → FAIL | Prop 5.1, Lemma 5.2 |

### 8.2 What is forced (necessary conditions, each PROVED here or in the anchors)

- **F1 (infinitary).** Z5 must use infinitely many primes (Thm 6.1).
- **F2 (non-polynomial).** Z5 cannot be a finite composition of ring, $\psi$ and $\delta$ operations (Thm 2.3).
- **F3 (archimedean coupling).** Any archimedean-only datum is conductor-blind (anchor Thm 3.2(2)) and $5A/5B$-blind (C-06, Thm 4.4). The coupling must mix $\infty$ with finite data, which is Gate 1.
- **F4 (convexity suffices at $\infty$).** The archive reads `HasUnitMass` only through its convex shadow (Thm 3.2).
- **F5 (wild prime).** At $p=2$, Z1 requires ramified, root-stack integrality. That is incompatible with $\delta$-structures (Thm 1.8) but compatible with Breuil–Kisin prisms (Thm 3.5).
- **F6 (Z2 is abelian).** $5A/5B$ live in a relative $\Lambda$-structure over $O_{F_{12}}$ (Thm 2.5). The absolute $\mathbb F_1$-structure is excluded at exactly those primes (Thm 2.4). Since $\zeta_{L_h}=\zeta_{F_{12}}\prod_{i=1}^4L(s,\xi^i)$ with entire factors, the T-3 strip follows from the archive's [`ExtendedRiemannHypothesis`](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean#L8-L12) applied to $F=L_h$ (PROVED implication; the statement itself is OPEN).

### 8.3 The surviving shape (a hybrid not among 1–5)

**H (adelic $\delta$-prismatic Arakelov hybrid).**
- **H1.** At each prime $p$: a Breuil–Kisin prism whose Hodge–Tate quotient carries Z1's root-stack integrality, with $\delta_p$ supplying the Buium KS orders $v_p(abc)-1$ (Thms 1.3 and 3.5).
- **H2.** At $\infty$: the convex shadow $\Gamma(B_m)$ of `HasUnitMass`, i.e. an adelic normed graded ring.
- **H3.** For Z2: a relative $\Lambda$-structure on $O_{L_h}$ over $O_{F_{12}}$.
- **H4 (open core).** An infinitary, archimedean-coupled, non-polynomial functional that bounds the CRT-glued Buium section at $\infty$. On `SI-10`, H4 is equivalent to abc (Thm 1.5 with anchor Thm 3.2(1)). On the Z2 test bed it is implied by ERH for $L_h$.

H1–H3 are proved compatible with every certified datum tested here. H4 is not constructed. This report does **not** claim that H is forced by the 41 files. It claims that F1–F6 are, and that no candidate among 1–5 satisfies them.

### 8.4 Smallest concrete falsifiable test: the Twin-Blind Gauge (TBG)

Any proposed H4 mechanism must pass four finite, exact checks, all of which this verifier can already evaluate for a candidate:
1. **Conductor-blind pair.** Separate $(1,N_k-1,N_k)$ from $(1,P_k-1,P_k)$ of §6.1 ($S=\{2,3,5\}$, $N_k=47^{6\cdot7^k}$, gaps $\ge k\log7+1.81$) while reading identical $S$-adic and archimedean data. A finite-$S$ mechanism fails by Cor 6.2.
2. **Orientation-blind pair.** Separate $\varepsilon_2=-1$ from its swap using data on which $W_{\xi_1}=W_{\xi_2}$ holds identically, i.e. supports in $(1/2,2)$ together with all gamma and conductor data (Thm 4.4). This forces genuinely prime-indexed input at $\mathfrak p\mid2$.
3. **2-adic canonicity.** Produce a presentation-independent 2-adic KS order on `SI-10`. Constant lifts in any $\delta$-ring fail (Thm 1.4 with Thm 1.1), so the mechanism must specify a non-constant lift, e.g. over the Breuil–Kisin prism of F5.
4. **Convexity invariance.** Be unchanged when $B_m$ is replaced by $\Gamma(B_m)$ (Thm 3.2). Otherwise it reads data the archive does not contain.

**Smallest construction target.** A single functional that passes TBG 1–4. Item 3 is a finite local problem at $p=2$ and is the cheapest to attempt first: construct a non-constant lift of the `SI-10` point to $(\mathbb Z_2[[u]],u^8-2)$ for which the three Buium Wronskian orders coincide. If no such lift exists, H1 must be replaced at $p=2$, and the wild prime becomes the decisive obstruction for any $\delta$-based theory of $\mathbb Z$.

---

## 9. Verification record

Command: `uv run --offline --with sympy python3 -B attacks/checks/opus_w16_five_foundational_geometries_of_z_check.py [--stage S] [--checkpoint F] [--resume] [--selftest]`

| Stage | Seconds | Checks |
|---|---:|---|
| custody | 0.01 | 6 pins and the TAR; 41/41 members identical |
| archive | 0.01 | 12 archive literals (SMC L97, L413, L414, L427, L436, L441, L583; ARat L15, L18; ERH L11, L12; Dedekind L13) and 12 anchor literals |
| buium | 0.87 | uniqueness ($p\le13$); 268 triples × 9 primes; 1,459 divisibilities; 677 odd KS orders; 89 anomalies; conductor formula ×18; 5 commutators; Fermat quotient; root-stack certificate ($b=8,6,3$) |
| borger | 0.02 | Witt coordinates of 5 integers; carries on 40 triples; rad interpolation; $A_5$: $\lvert N(C_5)\rvert=10$, $N(A_4)=A_4$, cycle type $(1,1,5,5)$, Frobenius pairs |
| liquid | 0.26 | $r$-subadditivity ×6,600; non-convexity; convex shadow ×9,600; Mahler limits ×12; prismatic identities; 6 Breuil–Kisin constants |
| scaling | 0.19 | $4^7$-map derivation search; tropical cover; tie lemma; first-integral and Darboux systems (degree $\le6$); $\theta=s\,\mathrm{dlog}(su)$; Weil window data |
| iut | 0.11 | Frey invariants; 903 multiplicative checks; $j^2$ average; redundancy; blindness pairs $k\le5$ |
| signs | 0.14 | disc; 16 labels; $\varepsilon_2$ in $\mathbb Z/4[T]/(h)$ with $\delta_2(T)\equiv1+T$; $(k/5)$ ×24; $\chi_3-\chi_{3'}$ |
| sblind | 0.00 | LTE $k\le8$; residues mod 8640; pairs $k=0,1$; exact gap at $k=0$ |
| atlas | 0.40 | 15 screens: 8 KILLED, 6 NOT_YET_REFUTED, 1 CONDITIONAL |
| privacy | 0.01 | 0 hits on the three deliverables |

Full run: **PASS, 11/11 stages, 2.01 s**; facts digest `b8eda6a7108c6285`; inputs SHA-256 prefix `e83bb906560908fa`. `--selftest`: **24/24 controls, 0.80 s**. Every mutation must be rejected by the check that targets it, matched on the error text.
- Mutated claims rejected:
  - an anchor hash;
  - the `HasUnitMass` exponent;
  - the T-3 anchor;
  - a canonical 2-adic order;
  - pair-independent Wronskians;
  - a zero commutator;
  - a Frobenius lift on $R_{7/8}$;
  - $d_3=-ab$;
  - one fixed coset;
  - trivial $\mathrm{Aut}(F_{12})$;
  - subadditivity at $r=3/2$;
  - a non-unit Breuil–Kisin constant;
  - a tropical maximum of $3/4$;
  - a non-constant tropical derivation;
  - $v_p(\Delta)=v_p(abc)$;
  - $j^2$ average $\ell^2/12$;
  - a flipped $\varepsilon_7$;
  - an inflated S-blind gap;
  - a flipped atlas expectation.
- Tooling controls: two privacy injections, checkpoint/resume, and a corrupt checkpoint.

`--checkpoint F --resume` skips the 10 PASS stages and reruns privacy. Verifier file: 59,771 bytes, 1,148 lines, SHA-256 `4f4ede5732126241d64b45ab10db6d70f6db2d132bdcd217329287666b8963c2`. Wiki entry: `wiki/inbox/20261211-175427_opus-w16-5geom_five-foundational-geometries-of-z_7c4a.md`; `wiki/tools/validate_wiki.py --math` exits 0 with it in place.

---

## 10. Dual list (required by lead)

### List A: technical uncertainties

- **A-1 · Literature: Buium's theory beyond $\mathbb Z$.** We use only $p$-derivations on $\mathbb Z$, on unramified rings and on the explicit rings of Theorems 1.1 and 1.8. Whether Buium's "arithmetic PDE" frameworks with several primes (Buium–Dupuy and others) avoid Theorem 1.6 by changing the axioms, rather than the ring, has not been checked against the literature.
- **A-2 · Literature: no $\delta_\infty$.** Theorem 1.5 rules out *$p$-derivations* with bounded archimedean shift. Proposed archimedean analogues in the literature (Buium's or Borger's "at infinity" heuristics) were not surveyed. They are not $p$-derivations and are not covered.
- **A-3 · Non-constant lifts at $p=2$.** Theorem 1.4 is proved for the integers $a,b,c$ themselves. Whether a non-constant lift to a prism removes the anomaly (TBG item 3) is OPEN.
- **A-4 · The $p=2$ concentration.** §6.3 is an observation, and no causal link to the +1/8 excess on the $Q_8$ stratum is proved. Anchor A5 ([Z1 anchor](opus_audit_w16_6p1_dyadic_e4.md#L306-L310)) remains open.
- **A-5 · Theorem 2.4 inputs.** We use the standard correspondence between Frobenius cycle types on $G/H$ and residue degrees of primes of $L^H$ at unramified $p$, and that a field endomorphism of a number field is an automorphism. Only the group theory is computed.
- **A-6 · Borger relative $\Lambda$.** Theorem 2.5 uses the elementary existence of commuting relative Frobenius lifts for the abelian extension $L_h/F_{12}$ away from 41959. Its identification with Borger's $\Lambda_{O_F,E}$ formalism (choice of $E$, integrality at ramified primes) is cited, not checked.
- **A-7 · Convex-shadow scope.** Theorem 3.2 covers supremum-of-linear-evaluation functionals, which includes `CanonicalLe`, `PolarFormsLe` and `HasUnitMass` as used there. A future archive-external functional that integrates nonlinearly over $B_m$ is not covered.
- **A-8 · Prismatic literature.** That prisms are $\delta$-rings at one prime and that Breuil–Kisin prisms are distinguished are standard. The claim that prismatic F-crystals carry no global zero-free information is a scope statement backed by T-2, not a theorem about all prismatic constructions.
- **A-9 · Connes–Consani Riemann–Roch.** Whether their Riemann–Roch on periodic orbits $C_p$ produces $\lceil am/b\rceil$-type rounding (Prop 4.2) was not checked.
- **A-10 · Positivity windows.** That the unconditional Connes–Consani archimedean positivity window is $[2^{-1/2},2^{1/2}]$, and the exact support in Yoshida's small-support theorem, are recalled from the literature, not re-derived. Theorem 4.4 needs only that the window lies inside $(1/2,2)$.
- **A-11 · Explicit formula conventions.** Theorem 4.4 assumes the standard Weil explicit formula for Hecke $L$-functions over $F_{12}$, with archimedean terms depending only on the infinity type and conductor terms only on the conductor.
- **A-12 · IUT.** Prop 5.3 describes the role of the indeterminacy volumes structurally. Their exact form (log-shells, different, normalisation of $\ell^*$) is not reproduced from the IUT papers, and the multiradial inequality is neither verified nor refuted. The $\ell(\ell+1)/12$ identity is a combinatorial fact about the multiset $\{j^2\}$, not a quotation.
- **A-13 · Theorem 6.1.** The proof uses the prime number theorem in arithmetic progressions with fixed modulus, and lifting the exponent for odd $\ell$. The computed instance covers only $k=0,1$; the divergence is asymptotic.
- **A-14 · Numerics.** The Mahler limits and the archimedean exponents of Theorem 1.5 are floating-point, not interval arithmetic. All other verifier facts are exact.

### List B: high-impact load-bearing claims (second-family check: Carbon, or Fable 5.2 after 14:00Z)

- **B-1 · Buium–Mason finite half (Thms 1.2–1.3) with the conductor formula.** The claims are $abc\mid W_p(a,b)$ for odd $p\nmid abc$, and $v_p(W_p)=v_p(abc)-1$ for all three pairs at every odd $p\mid abc$.
  - These say that Buium reproduces Mason's local KS orders exactly, while the archimedean half (Thm 1.5) is abc.
  - *Check:* the case split $p\mid a,b,c$ by hand, and the claim that the minimal glued section is $abc/\mathrm{rad}$.
- **B-2 · 2-adic anomaly (Thm 1.4) and the first-jet sign $\delta_2(T)\equiv1+T$ (§1, §6.2).** These place the 2-adic parts of Z5 and Z2 at the prime where $\delta$ is not odd.
  - *Check:* $v_2(W_2(a,b))-(v_2(abc)-1)=v_2(a-b)-v_2(a+b)$, and the Frobenius lift $T\mapsto T^2+2(1+T)$ in $\mathbb Z/4[T]/(h)$.
- **B-3 · No 2-derivation on $R_{7/8}$, but a Breuil–Kisin prism (Thms 1.8, 3.5).** This is the structural reason Buium/Borger cannot carry Z1 and prismatic geometry can.
  - *Check:* the monomial-valuation proof, $\delta(u^8-2)=2u^8-3$, and that the graded presentation $\mathbb Z_2[A,C]/(A^8-2C)$ equals the anchor's ring.
- **B-4 · No absolute Frobenius lift at five-cycle primes; the relative $\Lambda$ over $O_{F_{12}}$ carries $\xi_1/\xi_2$ (Thms 2.4–2.5).**
  - *Check:* the cycle type $(1,1,5,5)$, $\mathrm{Aut}(F_{12})\simeq C_2$, and the Frobenius pairs $\{c^{\pm1}\}$ and $\{c^{\pm2}\}$.
- **B-5 · Convex-shadow lemma and its consequence for the archive (Thm 3.2).** The liquid structure of `HasUnitMass` is invisible to `CanonicalLe`.
  - *Check:* that every archive use of `mass` / `HasUnitMass` is a supremum of a linear value map ([L436–L441](../../statements_only/statements_only/SharpMordellConjecture.lean#L436-L441), [L95–L97](../../statements_only/statements_only/SharpMordellConjecture.lean#L95-L97)).
- **B-6 · S-blindness (Thm 6.1, Cor 6.2), $\mathrm{Der}(\mathbb R_{\max})$ (Thm 4.1) and the $(1/2,2)$ Weil window (Thm 4.4).** Together these force F1 and F3: Z5 is infinitary and archimedean-coupled, and small-support positivity is $5A/5B$-blind.
  - *Check:* the PNT-in-AP and LTE steps, and the identical gamma and conductor data for $\xi_1$ and $\xi_2\in\{\xi_1^2,\xi_1^3\}$.

---

## 11. Novelty ledger

- **New here:**
  - Theorems 1.2–1.8;
  - the conductor formula through Buium Wronskians;
  - the 2-adic anomaly;
  - the first-jet sign at $p=2$;
  - Theorems 2.2–2.5;
  - the convex-shadow lemma applied to the archive;
  - the Breuil–Kisin realisation of the Z1 root stack;
  - Theorem 4.1;
  - the $(1/2,2)$ window;
  - Theorem 6.1;
  - the Twin-Blind Gauge.
- **Classical inputs used:**
  - uniqueness of the $p$-derivation of $\mathbb Z$ (Buium);
  - $a_p(n)=\delta_p(n)$ for the $\Lambda$-structure of $\mathbb Z$ (Borger);
  - the Mahler limit of power means;
  - Breuil–Kisin prisms (Bhatt–Scholze);
  - the Frey curve.
- **From the record:**
  - anchor Thm 3.2 and Axiom Z5;
  - T-2 and T-3;
  - the (III, 6) theorem and $R_{7/8}$;
  - the Habiro collapse;
  - C-06;
  - the census of 16 five-cycle primes with $\varepsilon_2=-1$.
