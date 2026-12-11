# Wave 17 Phase IV · Fable deliberation: anchor lemma, `Lambda_W`, `P_D`, `Z5` and the Wave 18 focus

Pinned HEAD `bf3364e`. Archive `statements_only.tar` SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` (re-hashed here; 41 regular `.lean` members, 314,896 bytes). Read set: exactly the four briefed files (digests in the receipts). `H1` was not touched, computed or evaluated. Notation: `K` a `p`-adic field with `v(p)=1`, `F=K(X)`, `W` a valuation ring of `F` with `W ∩ K = O_K`, `alpha_K` the fixed-field log-determinant slope, `alpha_st` the stable slope, `alpha_inf,K(X) = lim_d alpha_K(X^d)/d`.

## Executive verdict

| Point | Claim under audit | Verdict | Deciding argument |
|---|---|---|---|
| 1a | General anchor-point lemma | **PROVED**, after two repairs to the statement | Prune to `K`-linearly independent `f_r`. Every tested factor is then a ratio of consecutive alternants, nonzero by geometric integrality. `N-1` anchors per witness type. |
| 1b | 4-anchor theorem and `lim alpha_K(E^d)/d = alpha_st` for every `E/K`, including `I_n^*` | **PROVED** | Families are disjoint, so counts add: `1+2+0+1`. Lower bound at the generic point of the integral special fibre of the Weierstrass product. `alpha_K(E^4)` is finite. |
| 1c | Lift to genus `>= 2` and to varieties | **QUALIFIED** | `alpha_inf,K <= alpha_st` and base-change invariance of `alpha_inf` are proved in every dimension. Equality holds exactly under stable additivity. It holds for all curves (derived below). It is open for general `X`. |
| 2 | `Lambda_W = im(Omega^1_{W/O_K}) + W dlog pi_W`, `D_W = wedge^d Lambda_W` | **QUALIFIED** | Exact for DVRs. In general use `W dlog(F^x)`. The `dlog pi_W` term matters only at wild multiplicity. `wedge^d` is the wedge span by flatness. |
| 3 | `P_D = sum_Q min(1_{Q=P}, 1-b_Q)[Q]` | **PROVED** on the generic fibre, **REFUTED** on a fixed model | The coefficient is correct in every pole and zero case and is already Astra's formula (6). On the standard model of the line no vertical coefficient gives `R_log` for `D = x(x-a) d/dx`. A model separating the zeros of `D` is needed. |
| 4a | Retire `H2` | **REC: yes** as a lane once `W17-6P3` is audited | Keep the registry row frozen with its exact class. |
| 4b | `C_f = r_f/r_new` as the next `Z5` target | **REC: calibration only** | The third term vanishes on squarefree level. `C_f` is the level-lowering part, inferred to be of sub-polynomial size. The size in Axiom D then sits in `r_new`. |
| 5 | Wave 18 focus | **REC** | One genus-2 Néron-lattice calibration (see Point 5). |

## Gate C and Foundational Leverage

Every positive result here is an unconditional local theorem (`ZFC =>`). None reduces the gap of any of the five arithmetic anchors. On `ABC-QUAL-FREY` all primes are semistable, where every slope in this theory is zero, so Point 1 is vacuous on that benchmark. [Semistable collapse](astra_w17_audit_carbon_and_tame_alpha.md#L11-L11) · [Gate C rules](../../STRENGTH_LEDGER.md#L5-L8)

Zero credit is due for three renamings: `wedge^d Lambda_W` as a name for the wedge span, `P_D` as a name for Astra's generic coefficient divisor, and the identity `v_2(m_f) = v_2(r_new) + v_2(r_f/r_new) - v_2(r_f/m_f)`. Point 1 discharges the first clause of `OBL-GEOM` for all elliptic curves over all `p`-adic fields. [Obligation row](../../STRENGTH_LEDGER.md#L35-L35)

**Foundational Leverage.** One pair of lattices, the dlog-integral differentials `M_K(C) = {omega : omega in Lambda_W for all W}` inside the stable Néron lattice `M_st(C)`, explains the local wedge test of `InLogLattice` (the stalks `Lambda_W`), the extension-infimum of `finLogNorm` (the gauge of `M_st`) and the Cartesian-power limit (again the gauge of `M_st`). [Extension-infimum as read](astra_w17_p3_wild_and_basechange_towers.md#L323-L329)

## Point 1 · Anchor lemma, 4-anchor theorem, lifts

**Repaired lemma.** Let `X/K` be geometrically integral, `L/K` finite, `w` a valuation of `L(X^d)` of any rank with `w(p) > 0`, and `D_i` a derivation along factor `i`. Let `g = sum_{r<=N} a_r f_r` with `a_r in L` and `f_r in K(X)` **linearly independent over `K`**. Let `I` be a set of indices with `w(D_i g(P_i)/g(P_i)) <= s`. Put `A_k(Q_1..Q_k) = det(f_a(Q_b))` for `a,b <= k`, `A_0 = 1`. Then there are anchors `j_1..j_{N-1}` in `I`, chosen from `w`, such that every other `i` in `I` has some `0 <= k <= N-1` with

`w(D_i R_k / R_k) <= s`, where `R_k = A_{k+1}(P_{j_1}..P_{j_k}, P_i) / A_k(P_{j_1}..P_{j_{k-1}}, P_i)` lies in `K(X^d)`.

*Proof.* Write `g_i = f_1(P_i) q_i`. The logarithmic product rule gives `min(w(D_i f_1/f_1), w(D_i q_i/q_i)) <= s` in any ordered group. If `f_1 = R_0` fails, take `j_1` maximizing `w(q_j)` among the failing indices. Then `D_i(q_i - q_{j_1}) = D_i q_i` and `w(q_i - q_{j_1}) >= w(q_i)`, so `q_i - q_{j_1}` still has gain at most `s` and no longer contains `a_1`. Iterate. By Sylvester's identity the function reached after `k` steps is a factor independent of `P_i` times `sum_{r>k} a_r A_{k,r}(.., P_i) / A_k(.., P_i)`, where `A_{k,r}` replaces `f_{k+1}` by `f_r`. So the factor tested at step `k` is `R_k` up to a factor killed by `D_i`, and after `N-1` steps only `a_N R_{N-1}` remains, which must pass. An alternant of independent functions is nonzero on `X^m` because `K(X^{m-1}) ⊗_K K(X)` is a domain. Check C1 confirms the closed form for `N = 4`.

**The two repairs.** Sol's wording omits independence. If `f_2 = c f_1` the step dividing by `f_2/f_1(P_i) - f_2/f_1(P_j)` divides by zero, so prune first. The count is `N-1` per witness *type*, and the anchors receive their rows from a cover of the anchor block, not from the lemma.

**Checklist (i).** At a fixed `w` each index uses one witness type, so the types partition the indices and each type draws its anchors from its own indices. With `X = x-r` (`f = 1, x`), `Y` (`f = 1, x, y`), `U ∝ Dx`, `V ∝ Dy - s Dx` (`f = Dx, Dy`) and `-X/Y` reduced to `X` or `Y` by the product rule, the counts `1+2+0+1` add. The anchor sets are disjoint, so no anchor is forced twice, and an empty type needs none. Rows of the non-anchor indices depend on their own point and on anchors, so the Jacobian is block triangular and `alpha_d <= alpha_n + (d-n) alpha_st` for `4 <= n <= d` (`3 <= n` when potentially good). [Astra's three-point case](astra_w17_dimd_subadditivity_and_rlog_model.md#L140-L146) · [Five-function cover](astra_w17_audit_carbon_and_tame_alpha.md#L188-L205)

**(ii).** The dichotomy is the product rule, valid in every ordered group with `w(0)` infinite. Zero denominators are excluded by the alternant formula. A factor with `D_i R_k = 0` has infinite gain and simply fails the test.

**(iii).** The proof uses only the ultrametric inequality, a maximum over finitely many indices and an extension of `w` from `K(E^d)` to `L(E^d)`. It holds at arbitrary rank and for both reduction types. At a node the witnesses are `U` and `V`. The matrix expressing `(DU, DV)` through `(U, V)` has determinant `-(b_2 + 12x)`, a unit there exactly in the multiplicative case (check C2).

**(iv).** `D' = G_Y d/dX - G_X d/dY` is an `O_L`-derivation of the whole Weierstrass ring and kills `G`. The special fibre of the `d`-fold product of Weierstrass models is geometrically integral and reduced, also for nodal cubics. Its generic local ring is a DVR with uniformizer `pi_L`, preserved by every `D'_i`. All entries `D'_j f_i / f_i` are integral, so every determinant costs at least `d v(u)`, and `v(u) = min(v(Delta)/12, v(c_4)/4) = alpha_st` by `c_4 = u^4 c_4'`, `Delta = u^12 Delta'`. Normal crossings elsewhere in the product are irrelevant. Hence `alpha_L(E^d) = d alpha_L(E)` on a semistable model. Finiteness of `alpha_K(E^4)`: on an affine chart `A` of a proper model, `p^n` lies in `sum A Df_i` because `omega` generates the generic differentials, so `alpha_K(E) <= n`, and subadditivity bounds `alpha_K(E^4)`. [Lower bound as read](astra_w17_audit_carbon_and_tame_alpha.md#L207-L207) · [Stable slope](astra_w17_audit_carbon_and_tame_alpha.md#L275-L279)

**Lift, all dimensions (proved here).** Every element of `L(X) = L ⊗_K K(X)` has the form required by the lemma with `N <= [L:K]`. For an `n`-tuple the dlog wedge along factor `i` is multilinear, so the same dichotomy and subtraction work entry by entry. A finite `L`-cover with `M` tuples therefore descends with at most `M n ([L:K]-1)` anchors. Finite covers exist at every rational rate above `alpha_L` because each witness condition is open on the quasi-compact Zariski–Riemann space. Consequently, whenever `alpha_K(X)` is finite,

`alpha_inf,K(X) = alpha_inf,L(X) <= alpha_L(X)` for every finite `L/K`, so `alpha_inf,K(X) <= alpha_st(X) = inf_L alpha_L(X)`.

Equality holds if and only if `alpha_st(X^d) = d alpha_st(X)` for all `d` (stable additivity). The Cartesian limit is thus invariant under finite base change, while `alpha_K` itself is not. [Fixed-field table](astra_w17_p3_wild_and_basechange_towers.md#L16-L31)

**Lift, curves of every genus (derived, standard inputs).** Let `C/K` be smooth projective geometrically integral and `omega` a nonzero regular differential. Over `L` with a split regular semistable model, write `s_a = -ord_{V_a}(omega)` on the components. At a smooth point a unit local parameter, and at a node a local equation `x` of one branch (Cartier because the model is regular), has `dlog` generating the relative dualizing sheaf. At a valuation centred at a node the witness `x` therefore costs `s_a w(x) + s_b w(y)` minus a horizontal-zero bonus, a convex combination since `w(x) + w(y) = w(pi_L)`. So `alpha_L(C) = max_a s_a` in units of `w(pi_L)`, the gauge of `omega` in `H^0(model, dualizing sheaf)`. On the product the component `V_a^d` is reduced and geometrically integral, which gives stable additivity. Hence `alpha_inf,K(C, omega)` equals the Néron-lattice gauge of `omega`. **Multi-component nodal fibres are no obstruction.** They replace the discriminant formula by a maximum over components. Hypotheses: `omega` regular, or with at most simple poles along disjoint sections of a marked semistable model. A pole of order two or more makes `alpha` infinite by formula (6). For general `X` the obstruction is the absence of semistable reduction after constant extension alone. Alterations enlarge the function field, which the lemma cannot descend.

**Meaning.** For `HeightConjecture`, `LangSilvermanConjecture` and `SharpMordellConjecture` this identifies the finite-place quantity reached by Cartesian powers with the one reached by `finLogNorm`'s extension-infimum, as that definition is described in the read set. It does not touch global positivity, the archimedean place, `abc`, Axiom D, `ERH`, Artin or Dedekind. By base-change invariance the limit forgets all wild ramification data, including the Swan term that the fixed-field slope carries at odd primes.

## Point 2 · `Lambda_W` and `D_W`

1. **DVR identity (proved).** For `f = pi^k u`, `dlog f = k dlog pi + du/u`, and `df = f dlog f` for `f` in `W`. So `Lambda_W = im(Omega^1_{W/O_K}) + W dlog pi_W`. For an arbitrary valuation ring the statement with `pi_W` has no meaning, but `Lambda_W = W dlog(F^x)` does. It is the image of the logarithmic differentials of `(W, W minus 0)` over `O_K` with its own log structure, since `dlog pi_K = 0`. At the horizontal rank-two valuation at `Q` it equals `t^{-1} W dt` and returns the gain `b_Q - 1`. [Formula (6)](astra_w17_dimd_subadditivity_and_rlog_model.md#L219-L225)
2. **Imperfect residue field (proved).** A vertical divisorial `W` is essentially of finite type over the excellent ring `O_K`, so `Omega^1_{W/O_K}` is finitely generated and its image is free of rank `d`. The residue field is separably generated over the perfect field `k`. Imperfection is harmless. If `e` is the multiplicity of `W`, then `e dlog pi_W = -dlog(unit)`, so `dlog pi_W` is redundant when `p` does not divide `e`. When `p | e` it can be new: for `A = Z_p[x,T]/(x^p - pT)` and `W` its localization at `(p, x)`, a DVR with uniformizer `x` and `e = p`, the torsion-free relation `dT = x^{p-1} dx` gives `im Omega^1_W = W dx` while `Lambda_W = W dx/x` (check C4). It can also be redundant: on the `E_1` prime `V` with `e = 8` the unit `z H^2 d^{-11}` already has gain `7/8`. [Gains at `V`](astra_w17_p3_wild_and_basechange_towers.md#L149-L149)
3. **Wedge (proved).** `Lambda_W` is torsion-free, hence flat, so `wedge^d Lambda_W` injects into `Omega^d_F` with image the `W`-span of pure dlog wedges. That is `InLogLattice` as described in the read set. The literal Lean text was outside the bounded scope. Outside the divisorial case finite generation of `Lambda_W` was not established.
4. **Dimension-independent grammar.** `Lambda_W` is a genuine candidate: a rank-`d` module whose determinant is the wedge test and whose position relative to the pulled-back factor modules measures the mixed-witness gain. [Refuted additivity](../../STRENGTH_LEDGER.md#L54-L54)
5. **Obstruction to finite vertical determination.** Let `W` be a DVR. If the localization of `W ⊗ O_L` at the chosen prime is already `W_L`, its uniformizer is `pi_W` or `pi_L`, and `Lambda_{W_L} = W_L Lambda_W`, extending Astra's unramified identity (3). Such a divisor costs the same over `K` and `L`. A multiplicity-one divisor always qualifies, so it never carries a `K`-to-`L` defect. Over `L` the witness cost is linear along the edges of a semistable model. Over `K`, finite determination means that the inequalities at finitely many vertical divisors imply those at all valuations. `R_log` is integrally closed, so its finite generation gives such a model as the normalized `Proj` when the horizontal part has positive degree. The converse was not checked. Finite generation holds on the five marked models and is open in general. [Unramified identity](astra_w17_p3_wild_and_basechange_towers.md#L151-L155)

## Point 3 · `P_D`

The minimal horizontal gain at `Q` is `b_Q - 1`: for `f = t^k u` with `k` nonzero, `ord_Q(Df/f) = ord_Q(Dt/t)`, and units give at least `b_Q`. Intersecting `ord_Q f >= m(b_Q - 1)` with the pole budget gives coefficient `min(1_{Q=P}, 1 - b_Q)` in every case: a regular nonvanishing `D` gives `1` at `P` and `0` elsewhere, a pole of `D` of any order at `P` gives `1`, a simple zero at `P` gives `0`, a zero of order `b >= 2` anywhere gives `1 - b`, and a pole or simple zero off `P` gives `0`. Sol's `P_D` is therefore correct, and it is verbatim the coefficient divisor stated in `904c497`. As a coefficient formula it is a restatement and admits no counterexample. [Coefficient divisor](astra_w17_dimd_subadditivity_and_rlog_model.md#L229-L229) · [Counterexample](astra_w17_dimd_subadditivity_and_rlog_model.md#L231-L231)

**Refutation on a fixed model (proved example).** `P_D` fixes only the generic fibre. Take `C = P^1`, `P = infinity`, `D = x(x-a) d/dx`, `v(a) = k >= 1`. Both zeros are simple, so `P_D = [infinity]`. With `X = x/pi^k` one has `D = pi^k X(X-a') d/dX`, every gain at the Gauss point of `X` is at least `k`, and the witnesses `X`, `X-a'` attain `k` at every centre with `w(X) >= 0`, while `X` serves at `w(X) < 0`. Hence

`R_log = O_K[pi^k T, xT]`, the section ring of `P_D - kV` on the model with coordinate `X`.

On the standard model with coordinate `x` the calibrated vertical coefficient is `0` and the section ring `O_K[T, xT]` is strictly larger. No other coefficient `c` repairs it: degree one is `O_K pi^k + O_K x`, which would need `c = k` and `c = 0` at once. A correct finite-model statement must take `P_D - sum a_i V_i` on a model that separates the zeros of `D`. This matches the hypothesis of Astra's positive case. A uniform theorem for all `D` remains unproved. [Positive case](astra_w17_dimd_subadditivity_and_rlog_model.md#L233-L233)

## Point 4 · `Z5`

**Retire `H2`: yes, as a research lane, after the audit.** Its positive content is finished and its remaining question has only no-go value under Gate C rule 2. Keep the registry row with the exact excluded class. The audit must say whether order-one arithmetic jets, such as Fermat quotients, lie inside the fixed-finite-jet class. [`H2` rows](../../STRENGTH_LEDGER.md#L32-L32) · [Registry](../../STRENGTH_LEDGER.md#L63-L63)

**`C_f` is a calibration target, not the hard target.** The reasons, with their status:

1. *Cited theorem (Agashe, Ribet, Stein), not re-derived:* `m_f | r_f` and the ratio is divisible only by primes whose square divides `N`. On semistable Frey curves `N` is squarefree, so `v_2(r_f/m_f) = 0` identically, consistent with the reported `m_f = r_f = 128`. The third term of the identity is active only when `4 | N`.
2. *Inferred:* `C_f` measures congruences with oldforms. For an odd prime `l` with irreducible residual representation, a congruence modulo `l^j` with a form of level `N/q` forces the representation modulo `l^j` to be unramified at `q`, that is `l^j | v_q(Delta_min)`, and level lowering gives the converse modulo `l`. Level lowering and the Ribet–Takahashi comparison thus predict the odd part of `C_f` from component groups, up to the overlap between different `q`. Its size is then at most a divisor-function bound, `|Delta|^{o(1)}`.
3. *Inferred (classical degree formula):* `m_f` has size `N^{1+o(1)} exp(2 h_Fal(E))`, a fixed positive power of the height of the triple. The polynomial growth that Axiom D bounds therefore lies in `r_new`. The split is prime by prime, so the odd part of `m_f` has the same shape. Bounding `r_new` is the anchor again, with no credit unless `r_new` receives an independent formula. [Anchor note](../../STRENGTH_LEDGER.md#L17-L17)
4. *Computed plus read:* at `l = 2` the Frey curve has full rational 2-torsion, the residual representation is trivial and Ribet's theory does not apply. For `(A,B,C) = (-1, 2^k, 2^k-1)` the component orders are `2k-8` at 2 and `2 v_q(2^k-1)` at odd `q`. At `N = 42` their 2-adic valuations sum to `5` while the audited `v_2(m_f) = 2`. At `N = 510` they sum to `6` against the reported `v_2(C_f) = 5`. A naive component-product law fails at 2. Any dyadic prediction must be stated on the optimal curve. [Audited degrees](astra_w17_audit_carbon_and_tame_alpha.md#L223-L229)

Calibration design for the Opus audit: on the family `A = 2^k`, regress `v_2(C_f)` and `v_2(r_new)` separately against `v_2(2k-8)` and the number of prime factors of `N_k`, on the optimal curve. The two values available here (`k = 6, 8`) already exclude a pure component-sum law, so no closed dyadic formula is proposed.

## Point 5 · Synthesis and one recommendation

**Where the theory narrows the unknown.** At finite places the geometric files now have one grammar: the stalks `Lambda_W`, their determinant, and a stable limit that is the Néron lattice gauge. Point 1 shows that this limit is classical and invariant under base change. The stable finite-place quantity that the read set attaches to these files is therefore the Néron lattice term of the Faltings height, and what remains open locally is the fixed-field wild defect. Structurally Point 1 is a power trick: a subadditive cost, a linear lower bound and a defect bounded independently of `d`. The `Z2` counterpart would be positivity of tensor powers with bounded loss. The sharp `a_c` shows that zero-freeness with any positive growth order does not give square-root size (attainment conditional on GRH for one field). This is an analogy with no Gate C credit. [Sharp threshold](astra_w17_audit_carbon_and_tame_alpha.md#L16-L20)

**Sharpest blind spot.** `Lambda_W` is relative over `O_K`: `dlog p = 0`. At `I_n` the relation `dlog x + dlog y = n dlog pi` therefore becomes trivial, and every slope is `0` for every `n`. Szpiro and `abc` bound exactly this thickness `n`, and by Point 4 `C_f` reads it only modulo powers of `l`. The height anchors need this base direction, which in function fields is the Kodaira–Spencer class. Nothing in the present theory supplies it, and none of the five candidate geometries tested so far passed Gate 1. Three consequences are visible: all slope invariants vanish at semistable primes, where `abc` lives; no theorem links the lattice side to `Z2`; and numerical `Z1` invariants do not predict `v_2(m_f)`. [Killed predictors](../../STRENGTH_LEDGER.md#L48-L50)

**Single recommendation for Wave 18.** Run one genus-2 Néron-lattice calibration and pre-register its predictions. Choose a public genus-2 curve over `Q_2` or `Q_3` with wild potentially good reduction and one with a two-component stable fibre. Compute `M_K(C)` inside `M_st(C)`. The predictions from Point 1 are: the Cartesian limit of each `omega` is `max_a s_a`; the answer on the two-component curve is not a function of one discriminant; and the elementary divisors of `M_K` in `M_st` form a vector-valued wild defect. Genus two is where `SharpMordell` lives and where the theory can fail. `H1` stays sealed. Further elliptic local work serves `OBL-Z1-LATTICE` but adds no leverage on any arithmetic anchor. [Open genus lift](../../STRENGTH_LEDGER.md#L30-L30)

## List A · Technical uncertainties

1. The equality for curves rests on standard inputs not re-proved here: semistable reduction, Cartier branches on a regular model, the `dlog` generator of the dualizing sheaf, and convexity of orders along resolved chains. It needs an independent audit.
2. For general `X`, stable additivity and hence `alpha_inf = alpha_st` is open.
3. The Lean definitions were not re-read. Identifications with `InLogLattice`, `finLogNorm` and `TopFormModel` are relative to the three Astra reports.
4. Point 4 uses classical theorems quoted from memory and unaudited `W17-6P3` figures. No modular-symbol computation was run here.
5. **Drift.** HEAD moved from `bf3364e` to `5ba5c3c` during this work (seven commits when the report was frozen). Their titles announce a universal Cartesian theorem, exact zero total defect at finite `d`, a dim-`r` pooled descent, an adelic cover, a dyadic solver, an old/new factorization for Axiom D and Carbon's sibling deliberation. None was read, to respect the bounded scope and keep this review independent. The lifts in Point 1, the `Z5` reading in Point 4 and the recommendation in Point 5 may overlap with or be superseded by them, and claim no novelty against them.
6. Finite vertical determination over `K` is open beyond the five marked models.

## List B · High-impact load-bearing claims

1. The anchor recursion equals a ratio of consecutive alternants. Independence of the `f_r` is necessary and sufficient for its denominators.
2. The lower bound uses only the generic point of the product of Weierstrass models, so it covers `I_n` and `I_n^*`.
3. `alpha_inf,K = alpha_inf,L`, with at most `M n ([L:K]-1)` anchors in dimension `n`.
4. `dlog pi_W` is new only at wild multiplicity, with `x^p = pT` as the witness example.
5. A divisor whose base change to `L` stays normal costs the same over `K` and `L`.
6. `R_log = O_K[pi^k T, xT]` for `D = x(x-a) d/dx`: `P_D` alone does not give a finite model.
7. On squarefree level `r_f = m_f` (cited). `C_f` is sub-polynomial and the size in Axiom D is in `r_new` (both inferred).

## Inline SymPy checks

Two stdin runs of `uv run --offline --with sympy python3 -B -`, no files written, total 102.4 s (3.3 s and 99.1 s, the second dominated by the enumeration in C4).

| Check | Content | Result |
|---|---|---|
| C1 | Sol's recursion for `N = 4`, three anchors, symbolic values | equals `a_4 A_4 A_2 / (A_3 A_3')` exactly, free of `a_1..a_3` |
| C2 | `DG = 0`, `DU = a_1 U + 2V`, `DV = (6x+2a_2)U - a_1 V`, determinant `-(b_2+12x)`, `u^4 D'Y = Dy - s Dx`, `c_4 = u^4 c_4'`, `Delta = u^12 Delta'` | all identities hold |
| C3 | `min(v(Delta)/12, v(c_4)/4)` against `(v(Delta) - max(0,-v(j)))/12` on the five marked short equations and on `I_n^*` at 5, `n = 1,2,3` | equal: `1/2, 3/4, 1/2, 1, 1/2` and `1/2` |
| C4 | weight-`1/2` monomial valuation on `Q_2[x]`, 9,795 polynomials in `W` | `min w(f') = 0`, while `w(dx/x) = -1/2`; `w(z H^2 d^{-11}) = 0` with unique least term `7/8` |
| C5 | orders `b_Q` and coefficients for six vector fields on the line; gains for `D = x(x-4) d/dx` at seven weights | `x^2 d/dx` gives `[inf] - [0]`, `d/dx` gives `-[inf]`; sampled minimum equals `min(rho, 2)` |
| C6 | component orders for `(-1, 2^k, 2^k-1)`, `k = 6, 8` | `N = 42`: `4,4,2`; `N = 510`: `8,2,2,2` |

These are spot-checks of identities and examples. The proofs above are on paper.

## Custody and hygiene receipts

| Input | SHA-256 |
|---|---|
| `astra_w17_dimd_subadditivity_and_rlog_model.md` | `6b52a9977ce7d7830a9376c965cbf3339b5bf62d067fca0ece2be72cc22c77f3` |
| `astra_w17_audit_carbon_and_tame_alpha.md` | `37942bc6e93d8bf77bff36ec379328a84adbf78d3239308a21171eb7db8e9167` |
| `astra_w17_p3_wild_and_basechange_towers.md` | `a609d2de07eb0f5917469cd8fbfbec61454539ce4f81577745e3c81e491248bc` |
| `STRENGTH_LEDGER.md` | `8372b7a1576b517c37551d2f2f63213db348023d316ebf1f879ee668e6449b54` |

The four inputs are byte-identical at `bf3364e` and at the later HEAD. No tracked file was edited. Nothing was committed, pushed or deleted. Operational reads beyond the four inputs: the inbox README, one existing inbox entry for its header shape, and the wiki validator. A filename-only search of the wiki pages chose the entry's targets.
