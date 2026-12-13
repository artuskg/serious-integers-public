# Wave 20 · Independent third-family hostile audit (Opus 5.5, seat 3): Row 18 all-rank `EffectiveSubspace` (`4d3a2ee`), Carbon Seat #5 non-CM `LangSilverman` (`a931eae`), Carbon Seat #4 `O`-targets (`d8d3805`) and the Astra `Hodge H.1` deductions (`d8d3805`)

- **Seat and role:** Opus 5.5, independent third-family hostile mathematical audit, seat 3. Pure audit: no new theorem is claimed except where a counterexample or a repair is exhibited.
- **Bundle:** staged tarball SHA-256 `c1bb9048de00af93cf950b6a43b0bdb501f67fb4d14b60ff2324955baf86492b` (verified before unpacking). Nine members: the four target reports, two of their verifiers, [ACTIVE_ERRATA.md](ACTIVE_ERRATA.md) and `tools/LANE_COMPLETION_SCHEMA.md`.
- **Targets:** [Row 18 all-rank descent](astra63_w20_effective_subspace_row18_allrank_descent.md), [Carbon Seat #5](carbon_w20_ultrab_seat5_noncm_ls_diffuse_poles_and_surfaces.md), [Carbon Seat #4](carbon_w20_ultrab_seat4_o_targets_bmy_classgroups_es.md), [Astra Hodge H.1](astra63_w20_hodge_h1_and_3exports_audit.md) §§1.1, 1.5, 1.7, 1.9.
- **Scope limits:** The Lean archive members, the coach review containing `A4`, the `S04` triage, the `ee7233d` and `3b65a17` reports and the external manuscripts are **not** in the bundle. Every claim whose truth depends on their exact wording is marked QUALIFIED, not VERIFIED. No Lean build, no kernel claim, no heavy compute.
- **Verifier:** [opus55_s3_w20_audit_row18_seat5_seat4_hodge_check.py](../checks/opus55_s3_w20_audit_row18_seat5_seat4_hodge_check.py). Pure standard-library Python, exact `Fraction` arithmetic where it matters, **44/44 positive suites pass, 29/29 negative controls rejected, about 2.0 s**.
- **Gate C: 0/6.** No change to the accepted register.

## Verdict summary

| Target | Items | VERIFIED | QUALIFIED | REFUTED | Headline |
|---|---:|---:|---:|---:|---|
| 1 · Row 18 all-rank (`4d3a2ee`) | 16 | 12 | 4 | 0 | No break found in §§1.2–1.8. The printed normal `4^r(r+1)^2(1+H)` holds with `A_5 = 27`. The rank-five `P^1 x P^1` barrier is exact. |
| 2 · Seat #5 non-CM LS (`a931eae`) | 18 | 7 | 9 | 2 | Kodaira floors are correct but loose (true floor `v/48`). The B5 ceiling is printed as `H/(24p^2)` but the method itself reaches `H/(12p^2)`. The `B_0^{1/(3U)}` threshold is off by a factor of 3. Cor 1.3 has a derivation gap and a twist-scope gap. |
| 3 · Seat #4 `O`-targets (`d8d3805`) | 20 | 14 | 5 | 1 | Class-group, Sidon, Plünnecke and `-6571` data all check out. **The Farkas–Popa barrier (B1) is logically reversed.** |
| 4 · Hodge H.1 deductions (`d8d3805`) | 7 | 5 | 2 | 0 | `(1-beta_+)/256`, the receiver count and the CM-fixed torsion bound are correct, **including the 2-adic factor `2^{ag+g}` (sharp at `g = 1`)**. |
| **Total** | **61** | **38** | **20** | **3** | Three new errata rows (§4.4), seven guards. |

---

## 1. LOAD-BEARING PROVED

Everything in this bucket is an **audited implication or computation**. Nothing here asserts EV, Szpiro, `A4`, `(A5+)`, the `H.B–G` rules or `E1` as theorems.

### 1.1 Target 1 · Row 18 all-rank descent (`4d3a2ee`)

**T1-1 · §1.2 HN isolation and short normal. VERIFIED [theorem | independent_audit | universal].** I checked the following:
- `b(V) >= (r+delta)h` gives maximal slope `mu >= (1+gamma)h` with `gamma = delta/r`.
- Supermodularity gives a unique largest maximal-slope subspace `M`.
- The leading-graded-term argument for (2) is the standard radial-isotropic/Brascamp–Lieb metric fact: the infimum over metrics of `||sum_U w_U pi_U||_op` equals the maximal slope. The projection-counting inequality `k mu <= j(mu+xi) + (k-j)(nu+xi)` then forces `j = k`.
- Each forbidden Plücker coordinate in a `U`-adapted original frame equals, up to `det` and sign, the wedge of the complementary `r-k` original rows. The verifier checks this complementary-minor identity exactly on 60 random frames, together with the Hadamard bound `||wedge||_2^2 <= r^k prod ||row||_inf^2`.
- Wedging `binom(r,k)-1` independent equations and contracting gives `h(y) <= (r-k)(binom(r,k)-1)(H + (1/2)log r)`.

So (1) holds with `A_r = max_k (r-k)(binom(r,k)-1)`.

**T1-2 · Printed normal. VERIFIED [theorem | independent_audit | universal].** The table values `A_r = 1, 4, 10, 27, 57, 276` (r = 2, 3, 4, 5, 6, 8) and the budget column `144 … 5308416` match exactly. At `r = 5` the maximum is attained at `k = 2`. For all `2 <= r <= 40`, `A_r <= r 2^r` and `H + (1/2)log r <= r(1+H)`, hence `A_r(H + (1/2)log r) <= 4^r(r+1)^2(1+H)`. The verifier checks this on a grid in `H`. Also `(log 5)/2 < 1 < (log 8)/2`.

**T1-3 · §1.3 common field and different correction. VERIFIED [implication | independent_audit | class].** The relative different of `F = K k_0` divides `g'(theta) | f'(theta)`, which bounds `d(F) - d(K)` by `log|N f'(theta)|/[k_0:Q]`. The lost truncated fraction `sum (e_w-1) f_w / [F:F_0]` is dominated by the different exponent `>= e_w - 1`, so `d(F_0) + N^{(1)}_{F_0} <= d(F) + N^{(1)}_F`. The selected mass is bounded by `sum_{v in T} log Nv / d`.

**T1-4 · §1.4 flat normal graph (5) and horizontal primes. VERIFIED [implication | independent_audit | class].** Step by step:
- **Flatness and integrality.** A flat family over integral `Y` with integral generic fibre is integral, since its associated points lie over the generic point. Constant Hilbert polynomial plus finite normalization makes every vertical prime dominate a divisor of `Y`.
- **Horizontal prime.** If the multiplier `phi = w^{-k} u` had `k >= 1`, then `w omega` regular forces `k <= 1`. At `k = 1`, `w d omega = du ∧ g^*eta - u (dw/w) ∧ g^*eta`, and `dw ∧ g^*eta` does not vanish mod `w` because `g^*eta|_Gamma != 0` (generic smoothness of `Gamma -> Y`). So `phi` is regular.
- **Vertical prime over the boundary.** `g^*(dt/t ∧ dy_2 … dy_p)` has residue `e · g^*(dy_2 … dy_p)|_Gamma != 0`, so it is primitive in the free log module, and the pulled-back log form forces `phi` regular.
- **Support inclusion.** Where `omega_U` is ordinary, the nonzero residue forces `phi` to vanish. This is a support inclusion of Cartier divisors on normal `W`, taken before resolving.
- **Inequality (6).** It follows by cancelling `h_{V_0}`, with full (not truncated) individual counts `N_i` on both sides, which is the consistent direction.

**T1-5 · §1.5 integral slopes (8)–(9). QUALIFIED [implication | independent_audit | class].** The HN-prefix argument is correct: `H_+` has `mu_min >= 0`, so `deg H_+ >= deg G`, and the dual `F_0` has positive minimum slope. Its bracket tensor `wedge^2 F_0 -> H_+^vee` vanishes by slopes. Saturation is involutive, and CP19 gives a rational quotient whose `A_f` saturates to `H_+` in `P_{J'}`. Guard: the text identifies "nonnegative on effective divisors" with GKP/CP19 movable classes. That identification needs the BDPP duality (pseudoeffective cone dual to the closed movable cone), which is not cited, and CP19 must be applied to a class that may lie on the boundary of `Mov(X)`. Both are standard but are additional external inputs.

**T1-6 · fractional lattice (9) ⇒ upstairs semistability. VERIFIED [implication | independent_audit | class].** The deck-invariant maximal destabilizer descends. The gain per prime is at most `e t_i` (generator `w^{-e t_i} dz_i`), and exceptional primes have `alpha' = 0`. `t_i d_i <= d_i - n_i` contradicts positive slope.

**T1-7 · §1.6 jets and (10). VERIFIED [implication | independent_audit | class].** `sum c_j = q` holds by constancy of a derivative-stable span. The log-Wronskian order `v + a >= m_i` is the `z^u d^u/dz^u` ideal trick. For `t_i <= 1`, `v + t_i a >= t_i m_i`. Since the tensor power has `mu_max <= 0` (GKP additivity), `sum t_i m_i d_i <= q`, which at the endpoints gives (10).

**T1-8 · finite certificate (11). VERIFIED [implication | independent_audit | class].** Tychonoff compactness over countably many boxed variables with closed finitary constraints gives a finite infeasible subsystem. Rational Farkas then gives (11). The homogenization case `alpha(L) = 0` is handled by the boxes. Realizing the certificate by actual heights and counts loses only `epsilon a_f h_L + O(E)`.

**T1-9 · §1.7 moving frames (12)–(13). VERIFIED [theorem | independent_audit | class].** `b(M) - b(M_0) >= mu s` holds because `b(M_0) <= mu dim M_0`. The flag integral equals `sum_v^* sum_l u_l`. The key point is that `f g_l x = f sum_j P_lj(a) y_j` is a **constant-coefficient** linear form in the coordinates `z = (f y_j)` once `f P_lj` is expanded in standard monomials. Independence over `Q̄` follows from `F_a`-independence of the `y_j` and invertibility of `P`.

**T1-10 · window (14). VERIFIED [theorem | independent_audit | universal].** The standard-monomial fraction is nonincreasing in degree: removing a uniformly chosen factor from a uniform degree-`(j+1)` monomial gives a uniform degree-`j` monomial, because the predecessor weights sum to `j+m`. Cumulative ratios follow. `prod (N+c+i)/(N+i) <= (1+c/(N+1))^m <= 1 + gamma/4` at `N = 8mc r(n+1)`. The verifier checks this exactly on 270 parameter tuples and on a monomial ideal (all 16 degrees).

**T1-11 · (15) and recursion. VERIFIED [implication | independent_audit | universal].** `sD(1+gamma) - q - tau >= (3/4)sD gamma - (1/4)D gamma >= sD gamma/2` (checked exactly). The chain `D mu s <= P(z) + sD(h - h(z)) + sD(b_1+b_2)E` uses only the selected-place reverse norm, with no factor `|T|`. Total dimension drops at each discard, and zero-dimensional pieces have bounded height.

**T1-14 · §4.1 rank-five barrier. VERIFIED [counterexample | independent_audit | instance].** Exact enumeration gives:
- The seven rows have rank 5, with exactly **9** independent 5-subsets.
- The maximal frame weights are **(3, 2; 5, 5, 3)**.
- In the determinant difference `mK_X + 5A - sum (c_i - m)_+ E_i`, the second coordinate is `m - 3` on `[0,3]` and `0` on `[3,5]`, while the first is `5 - 2m < 0` for `m >= 3`. A scan over `m in [0,12]` in steps of `1/16` finds no feasible level, and beyond 12 the first coordinate is negative.
- Mixtures obey `u_i <= min(c_i, m)`, hence are dominated by the failed test.

**T1-15 · positive control. VERIFIED [implication | independent_audit | instance].** Separate projections pay `5h_s + (3·2 + 2·2)h_t = 5(h_s + 2h_t)`, as printed.

### 1.2 Target 2 · Carbon Seat #5 (`a931eae`)

**T2-1 · `I_m^*` local corrections. VERIFIED [theorem | independent_audit | class].** For the inverse `D_{m+4}` Cartan matrix, the vector node has diagonal 1 and the spinor nodes have diagonal `(m+4)/4`, so the half-corrections are `1/2` and `(m+4)/8`. Hence the near fork gets `+m/12` and the far fork `-m/24` (checked for `m = 1..8`). E6 end nodes give `4/3`, the E7 minuscule node `3/2`, and `A_{n-1}` gives `i(n-i)/n`.

**T2-2 · pair floor. VERIFIED, and stronger than printed [theorem | independent_audit | class].** The `I_m^*` pair expectation equals `(m/12)(p_+^2 - p_+p_- + p_-^2) + (1/2) sum p_c^2` for both `(Z/2)^2` (`m` even) and `Z/4` (`m` odd), checked symbolically on an exact simplex grid. Its minimum is **exactly `(m+6)/48 = v(Delta_min)/48`**. For III, IV, I0*, IV* and III*, every non-identity local value is exactly 0 (so the floor is `v/(12c) >= v/48`). Non-split `I_n` gives `>= n/48`. So the printed `1/192` holds with a factor-4 margin; wild Swan excess only adds.

**T2-5a · rational `(A5)` violation, minimal discriminant and witness. VERIFIED [theorem | independent_audit | instance].**
- `a = 1/K` with `K = 1728 B_0 - 1` gives `ord_p(Delta_min) = 12 - 3r` and `ord_p(c_4) = 4 - r > 0`, i.e. additive reduction. These are exact valuations at every prime of the witness.
- Twist invariant: `2v(c_6) - v(Delta) = v(j - 1728) = k`.
- Witness: `1728 · 385^3 - 1 = 98611127999 = 31 · 97^2 · 149 · 2269`, giving `D_ns = 172.93 = 9.68 H`, so the printed `> 2.9H` is conservative.
- The diffuse family `j = 1/B_0` violates `(A5)` (checked with `U = 8`, 24 primes, `n = 4`).

**T2-8a · B5 qualitative barrier. VERIFIED [theorem | independent_audit | class].** Using the B5 weights with `q_i ≈ 2^{p^2+i}` (`p = 5, 7, 11, 13`), `B(l) < 0` for `p ∤ l`, `sup_{l != 0} B(l)/l^2 = B(p)/p^2 = H/(12p^2)`, and the pair-sum chain `<= (H/(12p^2)) · (1/N^2) sum (l_r - l_s)^2 <= (H/(6p^2)) · mean(l^2)` hold exactly. Every bad-place-only certificate is `O(H/p^2) -> 0 · H`. See §4.1 for the constant.

**T2-9 · `6^s` box. VERIFIED [theorem | independent_audit | class].** `B_2(1/6) = 1/36`, and `B_2` decreases on `[0, 1/2]`. Under `1+J < (1+H)/10` and `1+H >= 400` the right side is `>= (1+H)/300`, so `172800 >= 300 · 144` is a safe constant. The archimedean floor `-J/24 - 2` is an external input.

**T2-10 · Proposition 1.5. VERIFIED [theorem | independent_audit | class].** Exact Legendre `j`-invariants at `t = 10^30` give `J/H = 1/9 ± 0.01` (`p = 3`) and `1/12 ± 0.01` (`p = 5`). The node identity `(2x + A^p)^2 - 4x(x + A^p) = A^{2p}` holds identically.

**T2-12 · Theorem 2.1 (1), (2), (4). VERIFIED [implication | independent_audit | universal].**
- `Hom(A_1, Â_2) = 0` splits `NS(A_1 x A_2)`, which gives the exact Pythagorean identity and `h_1(nu_1 P) + h_2(nu_2 P) = C_mu^2 h_A(P)`.
- Isogeny invariance gives `S_A = S_{A_1} ∪ S_{A_2}`. Faltings height moves by at most `(1/2)log deg`, so the printed `g log C_mu` is conservative.
- Any `phi_0` maps the CM part into `A_CM` and the non-CM part into `A_non`, so `phi_0 = mu ∘ (alpha_1 x alpha_2)` and `C_mu | deg phi_0`.

### 1.3 Target 3 · Carbon Seat #4 (`d8d3805`)

**T3-1a · imprimitive quartic count. VERIFIED [theorem | independent_audit | universal].** There are at most `4 · 2^s` quadratic subfields. `dim E(S_E, 2) <= (r_1 + r_2 + |S_E|) + dim Cl[2] <= (4 + 2s) + (s + 1)`; for quotients, `dim (G/H)[2] <= dim G[2]`. This gives `N_4^imprim <= 128 · 16^s`. Splitting primes at `16^{g+1}` gives `16^s <= 16^{16^{g+1}} m^{1/(g+1)}`, verified on prime sets.

**T3-2 · odd-degree partition lemma. VERIFIED [theorem | independent_audit | universal].** All partitions of 3, 5, 7, 9 contain an odd part. With `e(R_p)` odd and `F_p/Q_p` ramified, `R_p F_p / R_p` has even ramification index.

**T3-3 · primitive quartic ↔ cubic 2-torsion. VERIFIED [equivalence | independent_audit | class].**
- `F_2^3 = 1 ⊕ V_2` because 3 is odd.
- `L = M` is excluded by the lemma; the `C_6` and `S_3 x C_2` cases give `L = R F`.
- In `Dic_3` there are exactly three index-3 subgroups, all `C_4`, each with unique index-2 subgroup the centre (exhaustive enumeration).
- `H^2(S_3, V_2) = H^2(C_3, V_2) = 0` by explicit `F_2` cocycle/coboundary ranks, with the method validated by `H^2(C_2, F_2) = 1`.

This is consistent with Heilbronn's correspondence.

**T3-4 · quintic dichotomy. VERIFIED [theorem | independent_audit | class]** (structural; `A_5` is perfect).

**T3-5 · Gassmann pair and EV exponents. VERIFIED [counterexample | independent_audit | instance].** In `GL_3(F_2)` (168 elements), the point and line permutation characters agree elementwise. The stabilizers (order 24) are non-conjugate: their orbit structures on points are `{1,6}` and `{3,4}`. The EV exponents are `1/3` and `3/4`.

**T3-6 · `D = -4027`, `D = -6571` data. VERIFIED [counterexample | independent_audit | finite_test].**
- 4027 and 6571 are prime. There are 9 reduced forms of discriminant −4027, and the four cubics have discriminant −4027 with pairwise distinct root counts mod `{17, 29, 19, 13}`.
- `Q_1, Q_2, Q_3` all have discriminant **−6571**, are irreducible, and are pairwise non-isomorphic (distinct factorization patterns mod `{2, 3, 11}`).
- The translate identity holds in the resolvent convention with roots `(x_1+x_2)^2`: `R_{Q_2} = t^3 - 4t^2 - 4t - 9` (disc −6571, irreducible), `R_{Q_1}(y) = R_{Q_2}(y-4)`, `R_{Q_3}(y) = R_{Q_2}(y+4)`. Convention note: in the `x_1x_2 + x_3x_4` convention it is `Q_3` whose resolvent is literally `t^3 - 4t^2 - 4t - 9`.

**T3-8 · `rho(g,s)` envelope. VERIFIED [theorem | independent_audit | universal].** `min_alpha ((2g-2)(1-alpha) + 3s alpha^2)` equals `3s` for `3s <= g-1`, and `2(g-1) - (g-1)^2/(3s)` otherwise, with `alpha_* = min(1, (g-1)/(3s))`. Also `rho(g, 3g-3) = (17/9)(g-1)`, and `((2g+1)/(g-1)) tau <= 4g+2` for `tau <= 2g-2` (exact, `g <= 20`).

**T3-13 · (B2) `C_{p^{6k}}`. VERIFIED [counterexample | independent_audit | class].**
- Roots `zeta^i` and `p^{2k} zeta^i` form one odd cluster of relative depth `2k`.
- `Q_p(zeta_3)` is unramified and both `nu` values are even, so the curve is semistable over `Q_p`.
- No even cluster means toric rank 0, so `J` has good reduction. The odd-cluster link has thickness `k`, so `nodeSum_p = k log p`.
- For `M ≡ 11 (mod 72)`, `v_2(M^6-1) = 3` and `v_3(M^6-1) = 2`.

**T3-14 · (B3) scope of `Vojta 13.1`. VERIFIED [theorem | independent_audit | class]**, consistent with Target 4's `E1` scope.

**T3-15 · reverse Plünnecke. VERIFIED [theorem | independent_audit | universal].** `s_0(2n+2, 0) = 0` and `s_0(2n+3, 0) = 1/(n+1)`, so the minimal fold is `2n+3 < 3(n+1)`. Positive `s_0` forces `h >= n+2`, and the seed excess is `>= 15 · 10^9 + 1` (exhaustive for `n <= 24`, `m <= 59`).

**T3-16 · bipartite fibre linearity. VERIFIED [theorem | independent_audit | universal].** Additive components are parametrized by one affine `t`, multiplicative components by one torus `tau`. `a_i = t_{alpha(i)} + delta_i = mu_i tau_{beta(i)}` is affine-linear in `(t, tau)`, so the fibre is an open subset of a linear space.

**T3-17 · prime hypercube. VERIFIED [theorem | independent_audit | instance].** `|A·C| = 3^r` exactly (`r <= 8`). `|V ∩ {0,1}^6| <= 2^{dim V}` on 400 random subsets.

**T3-18 · Sidon sufficiency and expansion. VERIFIED [theorem | independent_audit | universal].**
- **Valuation case.** Steps `>= v_p(2) + 1` rule out `2a_s = a_k + a_j` and single-minimum collisions.
- **Archimedean case.** `2/rho + 1/rho^2 <= 1` iff `rho >= 1 + sqrt 2`.
- **Expansion.** `E_+ <= m|B| + |B|^2 - |B|`, and Cauchy–Schwarz gives the strict expansion. Checked on 900 random instances, exactly.

**T3-19 · sharpness. VERIFIED [counterexample | independent_audit | instance].** `{3, 2, 4}` (`4-3 = 3-2`), and `{-1, 1+sqrt 2, 3+2sqrt 2}` with both ratios exactly `1+sqrt 2` and the common difference `2+sqrt 2`, checked in exact `Z[sqrt 2]` arithmetic.

### 1.4 Target 4 · Hodge H.1 deductions (`d8d3805`)

**T4-1 · active length. VERIFIED as an implication [implication | independent_audit | class].** From `T sqrt L <= 8 d_k`, `L = ((1-beta)/2) r` and `d_k^2/(T^2 r) <= 2 eta`, we get `eta >= (T/8)^2 ((1-beta)/2)/(2T^2) = (1-beta)/256`, independently of `T` (exact for 40 pairs `(beta, T)`). The `H.B–G` rules remain the stated premise.

**T4-3 · ZP Veronese receiver. VERIFIED [theorem | independent_audit | class].** `D + s(D-1) + 1 = (s+1)(D-1) + 2 <= h(h-1) + 2 < 2h^2 + 1` for all `n <= 8`, `d <= 4`, `s <= n`, `D <= h`. The example `(3,3,1,4)` gives 14 versus 33. The relative-closure step uses set-theoretic cut-out in degree `d` and annihilator duality.

**T4-5 · prime-independent normalizer test. VERIFIED [theorem | independent_audit | class].**

**T4-6 · CM-fixed torsion bound. VERIFIED [implication | independent_audit | class]**, `#A(KM_c)_tors <= 16^g zeta(2g)^2 b^4 I^2`:
- **Commutation.** `c` commutes with `G_L` on `LM_c`: generators from `L` and from `M_c` agree.
- **Order halving.** The larger of `(1 ± c)P_p` has order `>= ord(P_p)/2` at 2 and `= ord(P_p)` at odd `p` (exhaustive mod 16, 27, 25).
- **2-adic factor.** For `cv ≡ ±v (mod 2^a)`, `(1 ± c)v ≡ 2v` is an integral eigenvector divisible by 2, so `v mod 2^{a-1}` lies in a rank-`g` saturated lattice and has at most `2^{2g}` lifts. That gives size `<= 2^{(a-1)g + 2g} = 2^{ag+g}`. The verifier checks every integral anti-symplectic involution of `GL_2` with entries in `[-3, 3]` (`a <= 5`, both signs) and three `GSp_4` anti-symplectic involutions (`a <= 3`). **The bound is sharp:** `diag(1, -1)` attains `2^{a+1}` at `g = 1`.
- **Orbit count.** Primitive vectors number `n^{2g} prod (1 - p^{-2g}) >= n^{2g}/zeta(2g)`, and `SL_2(Z/n)` is transitive (checked `n <= 12`). Hence `N^g <= 4^g zeta(2g) b^2 I` and `#T <= N^{2g}`.

**T4-7 · residual `SL_2(F_p)`, `p > b^2`. VERIFIED [theorem | independent_audit | class].** Index `< p` forces every order-`p` element to fix all cosets. The transvections then generate everything, and the full orbit cannot sit on a sign line.

## 2. CONDITIONAL / PARTIAL / NUMERIC

Each entry names the missing input and the smallest promotion gate.

- **T1-5 (QUALIFIED).** §1.5 requires BDPP (Eff-bar dual to Mov-bar) and CP19 for boundary movable classes. *Gate:* cite BDPP, and confirm CP19 Thm 1.1 is stated for arbitrary `alpha in Mov(X)` (it is formulated for movable classes in the closed cone).
- **T1-12 (QUALIFIED).** §1.9 bit count verified: `(5,6,1,0)` gives `b = 192^85 · 2^14`, 659 bits. The `threeFold` tower comparison depends on the archive definition, which is not in the bundle. *Gate:* bind the `VojtaConjecture.lean` lines 252–262 hash.
- **T1-13 (QUALIFIED).** The one-literal-slice contradiction holds arithmetically: `(r+delta)h > rh + (r+2R)H` once `h > (n+1)(r+2R)H`. Whether the Lean strict size test has this form cannot be checked here.
- **T1-16 overall (QUALIFIED → SURVIVES).** "EV ⇒ computable all-rank cutoff with the printed normal" survives this audit with no break. It stays conditional on EV (an effective Vojta for every SNC pair, including effective exceptional sets), on T1-5, and on the Lean binder interface. I recommend `[implication | independent_audit | universal]` for the paper implication only.
- **T2-3 (QUALIFIED).** "The remainder of `A4` applies unchanged" and `h(Delta) <= 100(1+H)` depend on `A4`, which is not in the bundle. `W_0 <= 101(1+H)` is asserted, not derived. I re-derived roughly `W_0 <= 14H + 40` from `Delta = -1728^2 j^2/(1728-j)^3` with pole scaling `ord <= 9 + v(1728)`, so it plausibly holds.
- **T2-4 (QUALIFIED).** In Thm 1.2(1), `n_v = 1` gives `(A5)` ratio **`<= 2`**, not `< 2`. Equality occurs when `1+J = H_fin` (verifier: `J = 3`, four unit poles). Items (i)–(iv) are VERIFIED, with 40 random instances per `R in {4, 9, 16}`.
- **T2-6 (QUALIFIED).** CS-Sharp `n < 25 sqrt((1+H) M^+)` holds (grid of 3,157 points), but the printed justification omits the regime `D_ns > 1+H`, where `M^+ = D_ns` can exceed `1+H` (for example the witness `9.68 H`). The repair: with `t = sqrt(D_ns/(1+H)) in [1, sqrt 101]` (by `D_ns <= W_0 <= 101(1+H)`), one needs `12/(1+H) + 2t^2 + 10.05 < 25t`. Its roots are about 0.955 and 11.55, so it holds. `625` stands; `8 log 2 + 5 log 3 = 11.04 < 12`.
- **T2-7 (QUALIFIED).** Corollary 1.3 has two gaps:
  - **Derivation gap.** "`1+H > 2(kappa d_L + C + 12 kappa)` ⇒ `n > (1+H)/(2 kappa)`" does not follow from Szpiro, because `W_0` is blind to the archimedean part `J`. **Elkies' Hall triple** `X = 5853886516781223`, `X^3 - Y^2 = 1641843` gives `E: y^2 = x^3 - 3Xx + 2Y` with `W_0/H < 0.193` and `J/H > 0.90` (exact). *Repair:* if `1+J >= (1+H)/4` then `Lambda^+ <= 4`. Otherwise `W_0 >= H_fin > (3/4)(1+H)`, so `n > (1+H)/(2 kappa)` once `1+H > 4(kappa d_L + C)`, and `2500 kappa^2` survives. The verifier checks this case split.
  - **Scope gap.** "every `E/Q` with `L = F = Q`" holds only for `E ≅_Q E_j` (the canonical short model). A quadratic twist has Hom-field `L = Q(sqrt d)` with unbounded `d_L`, so `kappa d_L + C <= U/2` is not automatic. *Gate:* rerun Thm 1.1 with `E_i := A` for `g = 1`, or prove twist independence of the pair-discrepancy.
- **T2-11 (QUALIFIED).** Lemma 2.0 inherits the exact hypotheses of `S04 §1.1`: is the index taken over `F_i` or over `L` (`I(E/L) <= I_i [L:F_i]`), and does it apply to varieties `L`-isogenous rather than equal to `E^m`? Neither file is in the bundle.
- **T2-13 (QUALIFIED).** Thm 2.1(3) transports `Generates`, `HeightGap`, `reg` and `B_A`. Packing and Minkowski arithmetic check out, but the literal clauses are not in the bundle.
- **T2-14 (QUALIFIED).** Thm 2.2's "unconditional" status inherits `ee7233d`, `3b65a17 §1.2` (an effective `L(1, chi) >> 1/log q`, which is a premise of Landau–Siegel strength audited elsewhere and not re-audited here), `A4` and Gaudron–Rémond. 2.2B additionally needs `I_i <= U` and T2-11.
- **T2-15 (QUALIFIED).** Thm 2.3: Albert classification VERIFIED; RM Minkowski un-skewing verified at `Delta = 5`, `alpha = epsilon^{2k}`, `k <= 8`; the QM volume argument is sound. **Guard on (3):** a single `R_sigma` need not reduce to 0 at *every* ramified place, because different places can have disjoint inertia (for example a Klein Hom-field). *Repair:* sum over `sigma in Gal(L/B_0) \ {1}`; the extra factor `[L:B_0]` is bounded.
- **T2-16 (QUALIFIED).** Thm 2.4 is a BARRIER, not a theorem. QM potential good reduction everywhere is classical. `(-1,3)_Q` is ramified exactly at `{2,3}` (Hilbert symbols verified), and it splits over `Q(i)`. The Pazuki/David–Philippon slope-sign statement is heuristic.
- **T3-1b (QUALIFIED).** That `128 · 16^s` closes `UnramifiedOutsideWith`, `DiscriminantMultiplicityWith`, `NearlyLinearWith` and `MalleUpperWith` at the printed constants needs the literal predicates. Malle and discriminant multiplicity require a separate summation over `m`.
- **T3-7 (QUALIFIED).** The house floor `max_sigma |sigma(alpha)| >= sqrt(q)/2` for `v != 0` is VERIFIED. The scale inference "`M > q`" is heuristic.
- **T3-9 (QUALIFIED).** `(3) ⇒ (1)` and `(4) ⇒ (2)` are pointwise inequalities requiring `tau_l <= min(2g-2, 3 nu_l)`, i.e. `s <= nu`. The literal `BoundsWith` is not in the bundle.
- **T3-10 (QUALIFIED).** `#Node <= 3g-3` holds on the **stable** model. On a regular semistable model a thickness-`m` node becomes `m` nodes and `s` changes, so the ceiling `17/9 (g-1)` needs the archive's model convention.
- **T3-11 (QUALIFIED).** The slope arithmetic `6g · (2g+1)/(3g) = 4g+2` is VERIFIED. The Hermitian Hadamard identification `detDegree = h_Fal - (g/2) log 2` depends on the archive's `wedgeNorm`.
- **T4-2 (QUALIFIED).** §1.5 `N ⇔ LangVojtaGenerated` given `E1`. Steps 1–4 hold:
  - Lifting through resolutions works.
  - Two distinct sections of degree `<= M` agree on a locus of degree `<= 2M`, and meeting `E` costs `<= aM`, so a closed point of degree `> max(aM, 2M)` exists via a finite map to `P^1`.
  - The composite valuation argument is sound.

  Step 2 needs `E` to be Lang's special set, so that components outside it are log general type. Steps 5–6 bind literal lines that are not in the bundle.
- **T4-4 (QUALIFIED).** §1.7 qualitative transfer to `ZilberPinkConjecture.lean` is conditional on the frame-to-quotient dictionary, as the source itself states.

## 3. HUNCHES & UNEXPLORED BRIDGES

none

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### 4.1 REFUTED (constant) · Seat #5 Theorem 1.4(1): the B5 bad-place ceiling `H/(24p^2)`

**[counterexample | independent_audit | instance].** The printed cap is obtained by comparing against the parallelogram bound `4 · mean(l^2) · ĥ(P)`. For multiples `P_r = l_r P`, however, the global pair sum is **exactly** `ĥ(P) · sum (l_r - l_s)^2`. With `{l_r} = {p, 2p}`, the bad-place certificate yields `ĥ(P) >= B(p)/p^2 - O(1/p^2) = H/(12p^2) - O(1/p^2)`, which is **larger** than `H/(24p^2)`. This is exact for `p = 5, 7, 11, 13`.
- **Corrected statement:** the method ceiling is `H/(12p^2)`, which equals `sup_l B(l)/l^2`.
- **Scope:** the qualitative barrier (every bad-place-only certificate is `O(H/p^2) -> 0`) is unaffected. The source kill criterion survives with its cap corrected to `H/(12p^2)`.

### 4.2 REFUTED (constant) · Seat #5 Theorem 1.2(2): `(A5+)` from "4th-power-free part of `1728 B_0 - 1` `>= B_0^{1/(3U)}`"

**[counterexample | independent_audit | class].** With `F` the 4th-power-free part, `D_ns = sum (12 - 3r) log p >= log F`, with **equality when every exponent is ≡ 3 (mod 4)**. The hypothesis then gives only `U · D_ns >= H/3 < 1 + H`, so `(A5+)` at constant `U` does not follow.
- **Correct threshold:** `log F >= (1+H)/U`, or keep `B_0^{1/(3U)}` and conclude `(A5+)` with `3U + 1`.
- **Scope:** the concrete witness `385^3` is unaffected (`D_ns = 9.68 H`), and so is the qualitative separation.

### 4.3 REFUTED (logic) · Seat #4 Theorem 1.4(2)(B1): "Farkas–Popa slope `7 < 78/11 < 84/10` ⇒ `(8g+4)lambda - g delta` is not globally effective on `M̄_10`"

**[counterexample | independent_audit | class].** The inference runs the wrong way. If `D ≡ a lambda - sum b_i delta_i` is effective with `a / min b_i = 7`, then

`8.4 · b_0 · lambda - b_0 · delta ≡ D + (8.4 b_0 - a) lambda + sum (b_i - b_0) delta_i`,

where `b_0 = min b_i`. The right side is effective, because `lambda` is semi-ample and big and all coefficients are `>= 0`. The verifier checks this decomposition with the `K_10` coefficients `(7; 1, 5, 9, 12, 14, 6)`. A **smaller**-slope effective divisor makes every **larger**-slope class `a lambda - b delta` effective. Likewise Brill–Noether divisors of slope `6 + 12/(g+1) < 8 + 4/g` (for every `g >= 3` with `g+1` composite) make `(8g+4)lambda - g delta` effective there. Over function fields, Moriwaki's sharp slope inequality gives the corresponding positivity for every non-isotrivial semistable fibration.
- **Correct reading:** effectivity of a slope-`s` class bounds `delta <= s lambda` only on curves **not contained in its support**, and Farkas–Popa makes that bound stronger (`s = 7`), not weaker. The genuine obstruction to a height bridge is base-locus control plus arithmetic metrics, not ineffectivity.
- **Scope:** (B2) `C_{p^{6k}}` and (B3) stand.

### 4.4 Proposed rows for `ACTIVE_ERRATA.md`

| Source | Claim or formula | Verdict | Guard and replacement | Evidence |
|---|---|---|---|---|
| `a931eae` Seat #5 Thm 1.4(1) | B5 bad-place cap `ĥ(P) >= H/(24p^2)` | **REFUTED (constant)** | The method ceiling is `H/(12p^2)`, attained by `{p, 2p}` with the exact multiple identity. The barrier `-> 0 · H` stands. | §4.1; checker T2.j, N11 |
| `a931eae` Seat #5 Thm 1.2(2) | `(A5+)` from 4th-power-free part `>= B_0^{1/(3U)}` | **REFUTED (constant)** | Need `log F >= (1+H)/U`, or `(A5+)` with `3U+1`. The witness `385^3` stands (`D_ns = 9.68H`). | §4.2; checker N09 |
| `d8d3805` Seat #4 Thm 1.4(2)(B1) | Farkas–Popa slope 7 blocks effectivity of `(8g+4)lambda - g delta` on `M̄_10` | **REFUTED (logic reversed)** | A slope-7 effective divisor implies the slope-8.4 class is effective. The obstruction is base locus and metrics. (B2), (B3) stand. | §4.3; checker T3.k, N18 |

Guards, not refutations: Seat #5 Cor 1.3 derivation and twist scope (T2-7); Seat #5 Thm 2.3(3) single-`R_sigma` (T2-15); Seat #5 Thm 1.2(1) `< 2 -> <= 2` (T2-4); CS-Sharp explicit `D_ns <= 101(1+H)` regime (T2-6); Row 18 §1.5 BDPP citation (T1-5); Seat #4 Thm 1.3(3) stable-model convention (T3-10); Seat #5 Thm 2.2 external premises (T2-14).

## 5. DO-NOT-REDO & KILL CRITERIA

- Do not re-audit Row 18 §§1.4, 1.6–1.8 for the same steps. The flat-graph support step, the constant-form expansion `f P_lj(a) y_j` and the window (14) are settled here.
- Do not use the parallelogram factor `4 · mean(l^2)` when the test points are multiples of one point. Use the exact identity.
- Do not cite Farkas–Popa or Brill–Noether slopes `< (8g+4)/g` as obstructions to effectivity. They are witnesses **for** it.
- IF a Szpiro-based step concludes `n >> (1+H)` THEN first split on `J/H`. Elkies' Hall triple has `W_0 < 0.2H`.
- IF a pair-discrepancy theorem is stated on the canonical model `E_j` THEN state the Hom-field `L` explicitly for twists before claiming "all `E/Q`".
- IF a torsion orbit argument is run at `p = 2` THEN use the `2^{ag+g}` sign-kernel bound. `2^{ag}` fails already at `g = 1` (checker N24).
- IF one inertia element is used to charge several ramified places THEN sum over `Gal(L/B_0) \ {1}`.

**Seal convention.** For both Markdown deliverables, replace only the 64-hex digests on the `report:` and `inbox:` lines below by 64 zeros before hashing the UTF-8 LF bytes. The `verifier:` digest is the literal file SHA-256.

```yaml
completion_record:
  proved: "[implication | independent_audit | universal] Row 18 paper implication EV => all-rank computable cutoff survives hostile audit with no break; the normal satisfies h(y) <= A_r(H+(1/2)log r) <= 4^r(r+1)^2(1+H), A_5 = 27, A_r <= r 2^r; the rank-five P1xP1 A=(1,2) barrier is exact (9 frames, weights (3,2;5,5,3), no level m). [theorem | independent_audit | class] Seat #5 Kodaira pair floor is exactly (m+6)/48 on I_m^* and >= v/48 on all 8 types (printed 1/192 holds); Theorem 2.1 Pythagorean splitting and C_mu | deg phi_0. [theorem | independent_audit | class] Seat #4 imprimitive quartic count 128*16^s, H^2(S3,V2)=H^2(C3,V2)=0, -6571 translate resolvents, Gassmann pair, h_min = 2n+3, Sidon thresholds v_p(2)+1 and 1+sqrt2 with exact sharpness, C_{p^{6k}} good Jacobian with thickness k. [implication | independent_audit | class] Hodge eta >= (1-beta_+)/256, receiver (s+1)(D-1)+2 < 2h^2+1, and #A(KM_c)_tors <= 16^g zeta(2g)^2 b^4 I^2 including the sharp 2-adic factor 2^(ag+g). [theorem | independent_audit | finite_test] Checker: 44/44 suites, 29/29 negative controls rejected."
  open_assumptions: "EV itself, BDPP plus CP19 for boundary movable classes in Row 18 section 1.5, and all Lean binder interfaces (archive members not in bundle). Seat #5: A4 remainder and W_0 <= 101(1+H); Cor 1.3 needs the J case split and an explicit twist Hom-field; Lemma 2.0 index convention; Thm 2.2 inherits ee7233d, 3b65a17 and Gaudron-Remond; Thm 2.3(3) needs summation over Gal(L/B_0). Seat #4: literal ClassGroups, BoundsWith and stable-model conventions. Hodge: H.B-G rules, Lang special set in N, ZP dictionary."
  hunches: "none"
  refuted: "(1) Seat #5 Thm 1.4(1) B5 cap H/(24p^2): the method reaches H/(12p^2) via exact multiples {p,2p}; barrier -> 0 stands. (2) Seat #5 Thm 1.2(2) threshold B_0^(1/(3U)) gives only (A5+) with 3U; need log F >= (1+H)/U. (3) Seat #4 Thm 1.4(2)(B1) Farkas-Popa barrier is logically reversed: a slope-7 effective divisor makes (8g+4)lambda - g delta effective on Mbar_10."
  do_not_redo: "Do not reaudit Row 18 flat graph, constant-form expansion or window (14). Do not use the parallelogram 4*mean(l^2) for multiples. Do not cite smaller effective slopes as ineffectivity. IF a Szpiro step claims n >> 1+H THEN split on J/H first (Elkies W_0 < 0.2H). IF a 2-adic orbit bound is used THEN use 2^(ag+g). IF one inertia element charges several places THEN sum over the Galois group."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM — substantive verified audit: upholds the Row 18 all-rank paper implication and the CM-fixed torsion bound, refutes the Farkas-Popa barrier logic and two Seat #5 constants, and repairs Cor 1.3."
  audit_needed: "Independent check of Row 18 section 1.5 with BDPP and CP19 hypotheses bound; Seat #5 A4 remainder and Lemma 2.0 against the S04 statement; Seat #4 Theorem 1.3 against the literal BoundsWith model convention; Hodge section 1.5 steps 5-6 against BombieriLangConjecture.lean."
  next_attack: "Rerun Seat #5 Theorem 1.1 with E_i := A (g = 1) to remove the twist Hom-field from Cor 1.3, then propagate the corrected J case split to all E/Q modulo Szpiro."
  deliverables_sha256:
    report: "attacks/wave-20/opus55_s3_w20_audit_row18_seat5_seat4_hodge.md d7078ede2d0fd8fe7cf0ce9a71ffd1221d516a0ca4b40606268cb3992fbdd111"
    verifier: "attacks/checks/opus55_s3_w20_audit_row18_seat5_seat4_hodge_check.py 97382f5a9e2191570a442ec264aba78cc9227d2fe8b6f941f454c625cc92c3f2"
    inbox: "wiki/inbox/20261213-050000_opus55-s3-w20_audit-row18-seat5-seat4-hodge_03c7.md 5693fb9b24181937f76a4696777b6e7b6b80e38d24f6b929559f1a9aae1cca03"
```
