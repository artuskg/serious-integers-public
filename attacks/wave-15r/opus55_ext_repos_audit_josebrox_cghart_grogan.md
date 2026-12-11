# Opus 5.5 audit of three external repositories: JoseBrox CP-071–CP-077, cghart, grogan

Date 11 December 2026 (UTC+7). This is an independent review by a sub-agent; all three repositories were read-only and nothing was compiled. Our workspace HEAD was `42e905a` at the start and `e656985` at hand-off. The commits in between (wiki curator pass v16, public timestamp proofs, an exporter fix, an unrelated Wave 14 audit) change none of the archive statements, `PLAN.md` or `attacks/lean_direct/` files cited here, and none covers CP-071–CP-077, cghart or grogan.

## 0. Custody and receipts

| Alias | Public pin | Material read | Static checks (verifier `custody` stage) |
|---|---|---|---|
| [JB] | `JoseBrox/Absolute-shtukas-reverse-engineering@92e672e1e732db10de6f344844d8217245a28688` | `checkpoints/CP-071` … `CP-077`; `research/grh-comparison/` notes 04, 23, 78, 85, 86, 88, 91, 93, 94, 95; `computations/CP077/check_original_moment_differential.js` | HEAD matches the pin; SHA-256 of 18 files; 16 quoted formulas located by line |
| [CG] | `cghart/alpoge-statements-audit@806f5356a815ddc7129f8642623032f2be81c4a2` | `Research/AbelianERH.lean`, `Research/StageBBridges.lean`, `Reductions/HigherDim/ZilberPinkWellDefined.lean`, `Reductions/Curves/TateAlgorithm.lean`, `Research/GATE_C1_NUMBER_FIELD_RESULTS.md` | 37 Lean files in `Audit/`, `Reductions/`, `Research/`: 0 `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]` after stripping comments. `StatementsOnly/` is byte-identical to our archive (41/41). Toolchain v4.36.0 |
| [GR] | `jconorgrogan/absolute-shtuka-backtest@19f067d25fa398df3290e448a37f4e74a9b82dd4` | `BLOCKERS.md`, `README.md`, `Zetacheck/AbsoluteShtuka.lean`, `Zetacheck/Statements/*.lean`, `Zetacheck/Tmp/Axioms.lean` | All 7 Lean files: the same six tokens give 0. The 5 statement bodies equal our archive once module wrappers are removed. Toolchain v4.36.0 |

**Verifier.** [`attacks/checks/opus55_ext_repos_audit_20261211_check.py`](../checks/opus55_ext_repos_audit_20261211_check.py)
- SHA-256 `1eb76be80269f82b8c416fda9e190e93db03058088ed4f596770fd4acf1817bf` (1,093 lines, 54,054 bytes).
- Each stage runs under `signal.alarm(15)`.
- It supports `--stage`, `--checkpoint` and `--resume`. Checkpoints are keyed by the script hash and by which directories were given.

**Runs.**

| Run | Result | Wall time | Results digest |
|---|---|---|---|
| Default (pure mathematics, reads no external file) | exit 0, 9 stages PASS | 0.29 s | `a1eedd5d5e7e4984487398e9eccad98f075ce85666b97edbf6b443aab2727513` |
| With `--josebrox-dir`, `--cghart-dir`, `--grogan-dir` | exit 0 | 0.40 s | `850d29da9ea32d12805f949a76e935431f9d67c5c85522c2390d76883c8f8210` |

- `--selftest` prints `CHECKPOINT_RESUME_ROUNDTRIP_OK`. It runs one stage, a partial resume and a full resume, and rejects a foreign checkpoint, all inside a `TemporaryDirectory`.
- Nine mutation tests are all rejected:
  - $r_4=-15/16$;
  - AKS32 length $Q$ at 2 set to 31;
  - CB101 factor $C_{32}\to C_{64}$;
  - $\alpha(y^2=x^3-2x)=3/4$;
  - channel 7 set to $\lambda$;
  - a wrong Legendre product;
  - a non-Belyi Szpiro case;
  - $\operatorname{rad}$ replaced by $abc$ in the slack;
  - dyadic $A_{2,k}$ lowered by one.
- One mutation was mathematically equivalent ($\lambda=\mu^2+1$, also a Belyi base change). It passes, as it should.

## 1. Verdicts in brief

- **P0 positivity.** No object in CP-071–CP-077 gives a positivity or sign inequality. The inequalities that do appear fall into three kinds:
  - lower bounds on comparison or lifting *costs*;
  - upper bounds on quantities on the $\operatorname{rad}$ side;
  - exact conservation identities.

  The missing piece is a global, rational, nonzero arithmetic Kodaira–Spencer section. Through CB41, the bound it would have to supply, $\widehat{\deg}D\ge-\varepsilon h-C$, says that $\log I$ never exceeds the abc slack $\log R_*-(1-\varepsilon)h+C$, up to $O(\log(2+h))$.
  - Since $\log I\ge0$, it implies abc.
  - Abc implies it whenever $\log I=o(h)$.
  - The $\varepsilon$ cannot be removed (§2.2).
- **P0 numerics.** Every CP-077 number we recomputed is correct: AKS31 orders, AKS32 bookkeeping, the CB101 trichotomy, and the CB98/CB100 identities. AKS32's uniform bound turns out to be the classical cyclotomic invariant $w_j(\mathbf Q_p)$, plus a squaring cost of one at 2.
- **P0 calibration.** The CP-077 objects live on a separate axis from our slopes $7/8$, $5/4$, $1/4$:
  - they are undefined on our controls;
  - their base-only readouts agree on the dyadic twins;
  - their one point of contact ($Q_8$, $e=8$) fits one candidate law on one curve and fails on its twin.
- **P1 cghart.**
  - AbelianERH: `DirichletGRH` ⇒ `ERHFor F` for subfields of cyclotomic fields and for quadratic fields. This is incomparable with our #79 and worth porting as a T-Anal positive control (P2).
  - Zilber–Pink: one pure clause and one mixed foundation are discharged. This would sharpen B170 and our five mixed foundations, so it should be ported.
  - TateAlgorithm is already covered by our modules.
  - Theorem 6.1 is an exact identity: our product-formula conservation barrier again.
- **P2 grogan.**
  - `ConjecturalBridges` is logically equivalent to `ZetaPackage ∧ DiophPackage`.
  - `BLOCKERS.md` adds no barrier beyond rank one and overstates one result (Dedekind from Artin).
  - Two Lean patterns are worth keeping and one should be avoided.

## 2. P0 — JoseBrox CP-071–CP-077

### 2.1 Positivity or conservation, object by object

| Object | Location in [JB] | What it is | Inequality type | Verdict |
|---|---|---|---|---|
| Local relation line (AKS15) | note 85 L83 | Fontaine's differential line, constant $v(\mathfrak d_K)+1/(p-1)$ | normalisation constant | depends only on the base field; no sign |
| Galois KS class (AKS16, CP-073) | note 85 L100; CP-073 L9 | $e_i$ times the Bockstein of $\operatorname{dlog}p$ | torsion class | killed by $p$ and zero rationally, so it cannot feed a real degree |
| AKS13 line with denominators (AKS17) | note 85 L118–L128 | sieve on $(1,b,b+1)$ | budget $\ge\frac18\log c-O(1)$ | refutes one construction; not a positivity |
| Kummer root stack (AKS18, CP-074) | note 86 L44–L62 | global pre-dlog base | $\deg\det=(1-1/N)\log R$; rationally acyclic | a quantity on the $\operatorname{rad}$ side with no map to the target |
| Relation jets (AKS24–27, CP-075) | note 88 L50, L53, L216 | nonabelian base, canonical determinant | upper bound $\log\operatorname{rad}(abc)+4\log2+2\log3$; FL23 $(\delta_2+1)/e_2\le22/8,\ 54/24$ | upper bounds only. L216 says no map "realizing the desired arithmetic KS operation" exists |
| Relative Kummer KS (AKS28–30, CB98, CP-076) | CP-076 L16; note 91 L131 | local relation differential, cofibre determinants | AKS29/30 signed Euler cancellation; $\widehat{\deg}D=\log\operatorname{covol}M-\log I$ | conservation identities |
| AKS31 | note 93 L32–L36, L92–L99 | relative differential of moving moments | orders $(5,11,6)$ and $(1,p+1,2)$; lifting cost $2n+O(1)$ | obstructs bounded integral lifts; gives no sign |
| AKS32 | note 94 L18–L31, L64–L83 | clearing of the full joint coefficient | finite group of exponent 8 | bookkeeping, classical (§2.3) |
| CB100 (the Deligne identity of CP-077) | note 95 L37–L50 | real metric on the Deligne dual | $\widehat{\deg}D_{\rm Deligne}=\log\operatorname{covol}M-\log I-\log\lVert\eta\rVert$ | an identity. [JB] L50 itself says "not a new independent inequality" |
| CB101 | note 95 L66–L90 | lifting of the second parity | stopping levels F6, F8 or integral | finite stopping criterion |

### 2.2 Where exactly the gap is

**CB98 and CB100 are definitions.** [derived] If $M=\mathbf Z m$ with $\lVert m\rVert=\operatorname{covol}M$, the dual generator has norm $1/\operatorname{covol}M$. Since $D$ has index $I$ in $M^\vee$, $\widehat{\deg}D=\log\operatorname{covol}M-\log I$, which is CB98. Rescaling by $\lVert\eta\rVert$ gives CB100. Stage `cp077_degree` checks both by `sympy`, and rejects a sign mutation.

**Substituting CB41.** [derived] CB41 is [JB] note 23 L175, with $h=\log c$ and $R/R_*\in\{1,2\}$ from note 04 L5. Note 95 L41 bounds the cost of $\lVert\eta\rVert$ by $O(\log(2+h))$ in both directions. Together these give

$$\widehat{\deg}D_{\rm Deligne}=\log R_*-h-\log I+O(\log(2+h)).$$

So $\widehat{\deg}D\ge-\varepsilon h-C$ is equivalent to $\log I\le\log R_*-(1-\varepsilon)h+C+O(\log(2+h))$: the index never exceeds the abc slack.
- Since $\log I\ge0$ and $R_*\le R$, this implies abc for the triple.
- If abc holds for every $\varepsilon$ and $\log I=o(h)$, the bound holds for every $\varepsilon$.

No CP-071–CP-077 object bounds $\deg D$ or $\log I$.

**The $\varepsilon$ is unavoidable.** [derived] Stewart and Tijdeman (Monatsh. Math. 102, 1986) give infinitely many triples with $\log c-\log\operatorname{rad}(abc)\ge(4-\delta)\sqrt{\log c}/\log\log c$. Along them $\widehat{\deg}D\le-(4-\delta)\sqrt h/\log h+O(\log(2+h))\to-\infty$.
- So no construction can give $\widehat{\deg}D\ge-C$ with a uniform constant.
- An arithmetic KS section must therefore lose $\varepsilon h$, which the function-field one does not.

[computed] On recorded triples, $\log R-\log c$ is $-0.386h$ (Reyssat), $-0.385h$, $-0.384h$, $-0.367h$, $-0.362h$ and $-0.354h$. AT-1's own triple $96+119=215$ has $+1.22h$ (quality $0.45$), so AT-1 is not a stress case for positivity.

**Function-field positive control.** [computed] Stage `ff_szpiro` pulls the Legendre family back along $\lambda=g(\mu)$ of even degree $n$. The minimal discriminant then has degree $6n$, and $s=\#g^{-1}\{0,1,\infty\}$.
- Szpiro's bound $6n\le6(s-2)$ holds with equality for $\mu^2,\mu^4,\mu^6$, where KS is an isomorphism.
- It holds strictly for $\mu^2+\mu$, $\mu^4+\mu$ and $\mu^2(\mu-3)^2+2$.

There the positivity comes from a nonzero *global* map $\omega^{\otimes2}\to\Omega^1_B(\log S)$. [JB] has only local nonvanishing (AKS28, AKS31) and a generic cotangent that is rationally acyclic (AKS18). The gap is precisely that global section, and in the arithmetic case it must also lose $\varepsilon h$.

### 2.3 Independent recomputation of the CP-077 numbers

| Claim | [JB] location | Recomputed by | Status |
|---|---|---|---|
| AT-1 is $E_{96/215}$ with bad primes $2,3,5,7,17,43$, and $v_p(j)=-2$ at each | `research/benchmarks/marked-comparison-atlas.md`; note 93 | `aks31_at1` | confirmed |
| Channel depths $(1,6,2)$ at 2 and $(1,p,2)$ at odd $p$ | JS L22–L25 | $\lambda=16t\,f(t)^8$, depth $=v_p(x_i)-v_p(16)$ | confirmed |
| Legendre expansion $16,-128,704,-3072,11488,-38400$; $\operatorname{dlog}\lambda/\operatorname{dlog}t\equiv1\pmod 8$, and not mod 16 | AKS28 | integer power series | confirmed |
| $v(c_*)=0$, $v(c_0)=1$, $v(c_1)=0$ | note 93 L92 | $c_1$ computed from the channel | confirmed |
| $u_4=-16$ from $b_4=-4/189$ and $r_4=-31/32$ | note 93 L92 | exact arithmetic; $b_4,r_4$ are inputs | confirmed |
| Orders $(5,11,6)$ at 2 and $(1,p+1,2)$ at odd $p$ | CP-077 L7; note 93 L94–L99 | $v_p(u_4)+v_p(t_i)+v_p(c_i)$ | confirmed. Their JS computes $v_p(-16S_4(t)c_i)$ $p$-adically to $p^{64}$ and asserts the same closed form (JS L33–L34) |
| Lifting exponent $h=\max\{0,\lceil n-\gamma\rceil,\lceil2n-\gamma-d_Z\rceil\}$ is $2n+O(1)$ | note 93 L32–L36 | least $h$ meeting both constraints, $n\le8$ | exactly $2n$. We checked the closed form, not its derivation |
| $\operatorname{Tr}Z/(1-Z)=Mw/(1-w)$ | note 93 L41–L46 | exact inversion of the companion matrix, $M=2..8$ | confirmed |
| $S_4=\sum_{n\ \rm odd}\sigma_5(n)t^n$ in Lambert form | note 93 L83 | to order 60 | confirmed |
| AKS32 lengths $Q-(J-U)$ and $Q-(W-A)$, at all six primes | note 94 L64–L73 | table identities | consistent. The groups themselves were not replayed |
| Global order between $2^{19}$ and $2^{21}$, exponent 8, $C_8\oplus C_4^3\oplus C_2^{10+s}$ | note 94 L79–L83 | sums of the local groups | confirmed |
| Sufficient bound at non-matching primes, $\sum_{j\le3}v_2(p^j-1)$ | note 94 L31 | gives $5,7,6,13,5\ge1,5,1,8,1$ | confirmed |
| CB101: $B[2]\cap8B=B[2]\cap16B$, $B[2]\cap32B=B[2]\cap64B$, $B[2]\cap128B=0$, stopping at F6, F8 or integral | note 95 L70–L90 | invariant factors of $B$ | confirmed |

**AKS32 is classical.** [computed]
- For odd $p\le43$ and $k\le60$, $A_{p,k}=\max_{j<k}v_p(w_j(\mathbf Q_p))$, where $w_j(\mathbf Q_p)=\#H^0(\mathbf Q_p,\mathbf Q_p/\mathbf Z_p(j))=p^{1+v_p(j)}$ when $(p-1)\mid j$, and 1 otherwise.
- For $p\le13$ and even $j\le60$, $v_p(w_j)$ equals the $p$-valuation of the denominator of $B_j/j$.
- At 2, $A_{2,k}=\max_{j<k}v_2(25^j-1)$, which is $\max_jv_2(w_j(\mathbf Q_2))+1$ for $k\ge3$ (and $+2$ at $k=2$). Character 25 is the square used in note 94 L16, so the offset is the cost of squaring.

So the "uniform matching-place bound" is the local cyclotomic invariant. What is genuinely new in AKS32 is the fixed-fibre group table.

### 2.4 Cross-calibration on our controls

[computed] Stage `wild_controls` runs the Tate early exits (calibrated on $y^2=x^3-x+256$ at 2 and $y^2=x^3+27x+18$ at 3), and computes Swan, stable slope and inertia order.

| Curve, $p$ | base $\alpha$ | $\alpha_{\rm st}=v(\Delta)/12$ | Kodaira, $f$, Sw | $j$ | $e$ | Tate half-nome ($v_p(j)<0$) | AKS15 constant | AKS16 bit ($v_p(\Delta)\bmod p$) | L1: $\alpha_{\rm st}+\mathrm{Sw}/12$ | L2: $\alpha_{\rm st}+\mathrm{Sw}/e$ |
|---|---|---|---|---|---|---|---|---|---|---|
| $y^2=x^3-x$, 2 | $7/8$ | $1/2$ | III, 5, 3 | 1728 | 8 ($Q_8$) | undefined | 1 | 0 | $3/4$ ✗ | $7/8$ ✓ |
| $y^2=x^3-2x$, 2 | $5/4$ | $3/4$ | III, 8, 6 | 1728 | 4 or 8 | undefined | 1 | 1 | $5/4$ ✓ | $9/4$ or $3/2$ ✗ |
| $y^2=x^3+1$, 3 | $1/4$ | $1/4$ | III, 2, 0 | 0 | 4 | undefined | $1/2$ | 0 | $1/4$ ✓ | $1/4$ ✓ |

How the inertia orders $e$ were obtained:
- Kraus at 2 gives $12\mid e\,v(\Delta)$, and $3\mid e$ if and only if $3\nmid v(\Delta)$.
- An odd $f$ rules out every abelian image, since $\psi\oplus\psi^{-1}$ has even conductor.
- So $y^2=x^3-x$ has $Q_8$, matching [JB] FL20 at depth $d=1$ (note 78 L28). The curve is the Legendre curve at $\lambda=2$ after $x\mapsto x+1$.
- L2 fails on $y^2=x^3-2x$ for every admissible $e\in\{2,3,4,6,8,24\}$: it would need $e=12$.

**Order fixture $\mathbf Z[2i]\to\mathbf Z[i]$** (stage `fixture_z2i`):

| $p$ | $\mathbf Q_p(i)$ | length of $\Omega$ for $\mathbf Z[i]$ / $\mathbf Z[2i]$ | $d(2i)\mapsto2\,di$ | ker − coker | $2v_p(2)$ | AKS15 | AKS16 bits (marks 2 / 4 / 1) |
|---|---|---|---|---|---|---|---|
| 2 | ramified | 2 / 4 | zero map | $4-2=2$ | 2 | 2 | 1 / 0 / 0 |
| 3 | inert | 0 / 0 | between zero modules | 0 | 0 | $1/2$ | 0 / 0 / 0 |
| 5 | split | 0 / 0 | between zero modules | 0 | 0 | $1/4$ | 0 / 0 / 0 |

The trace discriminants are $-16$ and $-4$, and the Arakelov degree drops by exactly $\log2$.

**Verdict: a separate axis.** [derived]
1. AKS31, AKS32 and CB100/CB101 need a Tate channel, $v_p(j)<0$. All three of our controls have potentially good reduction, so these objects are undefined on them.
2. The base-field-only readout (AKS15) and $j$ agree on the dyadic twins, but their $\alpha$ values do not: $7/8$ against $5/4$. So no function of $(p,K,j)$ predicts $\alpha$.
3. AKS16 is one bit that depends on the chosen mark and is zero rationally (on the fixture, mark 2 gives 1 and mark 4 gives 0). It cannot produce three slopes.
4. The single contact is FL20's $Q_8$ ($e=8$), where L2 reproduces $7/8$. The same law misses $5/4$, and the twist explains only the stable gap $1/4$, not the base gap $3/8$.
5. On the fixture the mechanisms only reproduce conductor-square conservation, $\operatorname{disc}(\mathbf Z[2i])=2^2\operatorname{disc}(\mathbf Z[i])$.

### 2.5 Escalation list

| # | Item | Why | Owner, priority |
|---|---|---|---|
| E1 | CB98/CB100 + CB41: prove or refute $\log I=o(h)$; record that an $\varepsilon$-free positivity is impossible (Stewart–Tijdeman) | §2.2 shows that positivity means the index stays below the abc slack; the size of $\log I$ is open | Fable 5.2 max, P0 (Lanes C and D) |
| E2 | Can AKS28/AKS31's local nonvanishing relation differential be glued into a rational global section on the AKS18 root stack, losing $\varepsilon h$? | This is the exact gap. The function-field control shows what such a section would buy | Fable 5.2 max, P0 (Lane D) |
| E3 | New Lane-D controls from FL20 at depths 2 and 3 ($\lambda=4u,8u$, $\mathrm{SL}_2(\mathbf F_3)$, $e=24$), e.g. $y^2=x(x-1)(x-4)$ and $y^2=x(x-1)(x-8)$ at 2 | Tests at $e=24$ whether L2's fit at $e=8$ was a coincidence | Fable or Carbon, P0 |
| E4 | Independent replay of the AKS32 local groups $C_p$ and $C_p^0$ from the Kummer action matrices | We checked only the lengths and the exponent bookkeeping. "Exact exponent 8" rests on $C_8\subseteq C_{17}^0$ | Astra 6.2 max, P1 |
| E5 | Port cghart's `orbit_subvariety_of_zilberPinkHeights`, `pureShimura_zilberPink_of_zilberPinkHeights_and_bailyBorel` and `mixedShimura_hull_eq_self_of_closed` to 4.34.1, against the unmodified archive | Would cut B170 from three clauses to two, and the five mixed foundations to four (§3.2) | Astra 6.2 max, P1 |
| E6 | AbelianERH as a T-Anal positive control in 4.34.1, with the non-vacuity witnesses that PROTOCOL §5 requires | Gives non-vacuous instances of `ERHFor` (§3.1) | Astra, P2 |

**Dead ends, not to be escalated:**
- CB98 and CB100: definitional identities;
- the AKS29/30 Euler cancellation;
- the AKS16 Bockstein;
- the AKS15 constant;
- AKS18 and AKS24: upper bounds on the $\operatorname{rad}$ side with no section;
- AKS17: a cost bound refuting the AKS13 line;
- CB97, CB99 and CB101: finite stopping and digit bookkeeping;
- the AKS31 order table and AKS32 as sources of a sign.

## 3. P1 — cghart

### 3.1 AbelianERH

[read] The exact theorems in `Research/AbelianERH.lean`:
- `erhFor_of_ringHom_cyclotomicField (h : DirichletGRH) (n : ℕ) [NeZero n] (F : Type) [Field F] [NumberField F] (ι : F →+* CyclotomicField n ℚ) : ERHFor F` (L862–L866);
- the variant from `DirichletLZerosOnLine` (L870);
- cyclotomic fields (L877, L883) and `IsCyclotomicExtension` (L889, L898);
- `erhFor_quadratic_of_dirichletGRH (h) (F) (hd : Module.finrank ℚ F = 2)` (L1181) and its `DirichletLZerosOnLine` form (L1188). Here the embedding is constructed (L1130).

The definitions, in `Research/StageBBridges.lean`:
- `DirichletLZerosOnLine` (L475): zeros of $L(s,\chi)$ with $0<\Re s<1$ lie on $\Re s=\tfrac12$.
- `DirichletGRH` (L482): entire continuations of $(s-1)\zeta(s)$ and of every nontrivial $L(s,\chi)$, with all zeros in $\Re s>0$ on the line.
- `ERHFor F` (L516): the archive's ERH for the single field $F$.
- `erh_statement_iff_forall_erhFor` (L522) holds by `Iff.rfl`.

The only additional hypotheses are the embedding $\iota$ or $\dim_{\mathbf Q}F=2$.
- The token scan is clean, but we did not compile it (v4.36.0).
- The docstring at L473 sends `DirichletLZerosOnLine` to an external `grh-lean` proof (`LFunction_eq_zero_re`), which we did not audit here.

**Comparison with our #79.** [derived] #79's `archive_box_reduction` states `DedekindConjecture.Statement → (ExtendedRiemannHypothesis.Statement ↔ CriticalBoxes)`, where `CriticalBoxes` ranges over splitting fields of `boxPoly m`. Those fields are nonabelian.
- AbelianERH is fieldwise and independent of Dedekind, but conditional on Dirichlet GRH.
- Neither result implies the other, and abelian fields discharge no instance of `CriticalBoxes`.

**Worth formalizing in 4.34.1?**
- Yes: port the fieldwise theorem as a positive control.
- The stronger forms are not short-term targets. One is every abelian $F$ without an explicit $\iota$, which needs Kronecker–Weber, absent from Mathlib. Another is Hecke $L$-functions for monomial Galois closures.

### 3.2 Zilber–Pink and Tate's algorithm

| cghart theorem | Hypotheses | Ours | Change |
|---|---|---|---|
| `exists_isFrame_of_mem_hermitianDomain` (L265) | none | — | unconditional helper |
| `leastSpecial_of_zilberPinkHeights` (L451) | `ZilberPinkHeights.Statement` | B170, from W8-06 `ModelHeights` | same content |
| `orbit_subvariety_of_zilberPinkHeights` (L753) | `ZilberPinkHeights.Statement` | B170 keeps "point orbits are subvarieties" as an open clause | **new**: this clause follows from heights |
| `pureShimura_zilberPink_of_zilberPinkHeights_and_bailyBorel` (L907) | heights; special sets are subvarieties; greatest chain length | B170: heights plus three clauses | **three clauses become two** |
| `mixedShimura_hull_eq_self_of_closed` (L1669) | none | one of our five mixed foundations | **discharged unconditionally** |
| `mixedShimura_zilberPink_of_effectiveBound_and_four_conjuncts` (L2081–L2108) | `EffectiveBound` plus four conjuncts | five mixed foundations plus `EffectiveBound` | **five become four** |
| `szpiroOverRationals_of_abcRationals` (TateAlgorithm L2036) and `szpiro_of_abcFields_and_abcRationals` (L2073) | abc | `abcRationals_implies_overRationals` (E09Joint_Complete L1261), the sharp chain (#70), an unconditional `ConstantComputable` | already covered |

These are [read] statically and not compiled. That is why E5 asks for a 4.34.1 port before any wiki promotion.

### 3.3 Theorem 6.1 (Norm-Descent and Slack Decomposition)

[read] `Research/GATE_C1_NUMBER_FIELD_RESULTS.md` L263–L276 decomposes the slack as $S(G)=\Delta_{\rm abc}+\Delta_{\rm bad}+\Delta_{\rm out}$:
- $\Delta_{\rm abc}=(1-\varepsilon)\log c-\log\operatorname{rad}(abc)$;
- $\Delta_{\rm bad}$ and $\Delta_{\rm out}$ are both nonnegative.

[computed] Stage `cghart_grogan` proves the identity exactly in 126 cases, using exponent vectors over primes for 7 triples, $\varepsilon\in\{1/10,1/4\}$, $dw\in\{1,2,6\}$ and three valuation patterns.

[derived] So `(C1-∞)` at constant $K$ forces $\Delta_{\rm abc}\le\log K$. In other words, the certificate exists only where abc already holds. On Reyssat's triple at $\varepsilon=1/10$, $K\ge e^{4.491}\approx89.2$.

This has the same shape as CB98 (target = abc slack minus a nonnegative index) and as our conservation results: B234 (product formula on a single germ), B237–B238 (determinant charge and the carrier-index identity) and Lane C in `PLAN.md`. It is **not a new obstruction**. It confirms Lane C's class conservation for single-element certificates.

## 4. P2 — grogan

**The bridges are vacuous.** [read] `ConjecturalBridges` (L1444–L1446) has two fields:
- `zeta : Nonempty (AbsoluteShtuka 1) → ZetaPackage`;
- `dioph : Nonempty (AbsoluteShtuka 1) → DiophPackage`.

`polyFlowShtuka : AbsoluteShtuka 1` (L1233) inhabits the antecedent. [computed] So `ConjecturalBridges ↔ ZetaPackage ∧ DiophPackage`, with:
- `ZetaPackage` = ERH ∧ ArtinHolomorphy ∧ Dedekind (L1435);
- `DiophPackage` = AbcInequalityRationals ∧ AbcInequalityRelative (L1439).

The bridges are hypotheses, not theorems, and the shtuka plays no role in them.

**`BLOCKERS.md`.** [read] It adds nothing beyond the rank-one barrier:
- The barrier itself: $2\log c=10\log23=31.35494$ on Reyssat's triple, which we recomputed.
- The Frey `IsDisc` witness of height $\tfrac12\log c$.
- A reading of the $\forall O\,\exists u$ quantifiers in `IsIntegralForm` (archive `SharpMordellConjecture.lean` L91–L93), where $u=1-T$ at 3 absorbs $v_3=10$ on Reyssat's triple. This is a local choice of normalisation, not a barrier.
- Its "missing bridge" (carrying colength $O(\log\operatorname{rad})$ while keeping $-NA\sim-Nh$) is the product-formula barrier in rank $N$.

**One overstatement.** `BLOCKERS.md` L26 says representation inequalities reduce Dedekind to Artin. The module proves only finrank inequalities: `quotient_exponent_nonneg` (L514) and `compositum_exponent_nonneg` (L519). No theorem links the two archive statements. Ours do: `DirectArrow_Artin_Dedekind.lean` L969 and L1168.

**Lean patterns worth keeping** (Lean 4.36, not compiled by us):
- Derived fields pinned by an iff inside the structure: `mem_legs_iff` (L109) ties `legs` to `legIndex ≠ 1`.
- An existential `den_bound` on derived denominators (L125), which rules out junk fields.
- A module-wide transitive axiom whitelist via `run_cmd` over `moduleData[idx].constNames` with `collectAxioms` (`Zetacheck/Tmp/Axioms.lean` L9–L17).

**Pattern to avoid:** `Nonempty X → P` with $X$ inhabited. It is just $P$.

## 5. Limits of this audit

- We compiled no external Lean; both external toolchains are v4.36.0, and the scans are lexical.
- We took these from [JB] as inputs: $b_4$ and $r_4$, the AKS32 groups, FL20/FL23, and CB41's $O$-term. We checked bookkeeping and closed forms, not derivations.
- The base slopes $7/8$, $5/4$, $1/4$ are our W15R-02 records and are not recomputed here.
- Stewart–Tijdeman is cited, not re-proved.

## 6. Reproduction

```sh
uv run --offline --with sympy python3 -I -B attacks/checks/opus55_ext_repos_audit_20261211_check.py
uv run --offline --with sympy python3 -I -B attacks/checks/opus55_ext_repos_audit_20261211_check.py --selftest
uv run --offline --with sympy python3 -I -B attacks/checks/opus55_ext_repos_audit_20261211_check.py \
  --josebrox-dir DIR_JB --cghart-dir DIR_CG --grogan-dir DIR_GR   # local clones at the pins above
```
