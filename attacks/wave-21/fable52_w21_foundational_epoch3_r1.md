# Wave 21 permanent foundational discovery seat A — epoch 3, round 1 of 3

**Seat.** Fable 5.2 Bedrock, pure mathematics, fresh context. Date 2026-12-13. Repository HEAD when this report was frozen: `b310d6ff`.

**Inputs read.** The round brief with the epoch 3 baton and the pasted statement of `CP-W1-003`. From the repository: lines 8 to 22 of `attacks/persistent/astra63_wall1_common_theory/CP-W1-003.md` (its hypotheses, to quote them exactly) and its line 52 (the concrete test, to reproduce its offsets); one search of that file for hypothesis words also displayed the first 260 characters of five further lines, the validator in `tools/claims.py` (record format), and the format skeleton of my epoch 2 round 3 report (headings, bucket layout, completion record). No epoch 1 or 2 transcript, no strategic memo, no wiki page and no `private-archive` directory was opened; Section 9 lists what else was touched.

**Outputs.** This report, the verifier `attacks/checks/fable52_w21_foundational_epoch3_r1_check.py` (52 checks, of which 10 adversarial mutations, 0.5 s, stdlib only) and one inbox card. No tracked file was edited and nothing was committed.

**Conventions.** E_t: y^2 + (1-t)xy - ty = x^3 - t x^2 with t an integer, t not 0 or 3 modulo 5, and P = (0,0) of order 5. h_5 is the canonical 5-adic height in the normalisation of the baton, h_5(Q) = (1/5) log_5(sigma(t_Q)/d_Q) for Q in the formal group at 5 and non-singular at the bad primes, extended as a quadratic form; q(R) = 5 h_5(R) mod 5 when 5 h_5(R) is integral. q_5(n) = (n^4 - 1)/5 mod 5 is the Fermat quotient; log_5(l) = -5 q_5(l) mod 25. mu(R) = y^2 (y - tx)/(x - t)^2 is the Kummer coordinate. For the sextic f(x) = x^6 - 26x^4 - 30x^3 + 61x^2 + 90x + 29: C is y^2 = f, K the splitting field (group A_5, totally real), and for the subgroups D_5, C_5, A_4 the fixed fields are K_6, K_12, K_5. T satisfies T^2 + T - 1 = 0. All theorem tags are `unchecked`: nothing here has had an independent audit.

## 0. Verdict

1. **K1 is answered by a theorem, and its kill test cannot fire.** The first digit is a sum of local terms at the primes dividing t: q(R) = 3 sum_{l | t} q_5(l) (k_l(R) - k_5(R))^2 mod 5, where R = k_l(R) P in the component group at l and R = k_5(R) P in the 5-part of E_t(F_5) (Theorem L, for v_l(t) = 1). In Kummer terms k_l(R) = -v_l(mu(R)) and q_5(l) is minus the value of the first cyclotomic layer at Frobenius of l, so q is the ramification of the Kummer coordinate contracted with the local invariants of its cup product with that layer, after the 5-adic normalisation R -> R - k_5(R) P. The cup product itself is linear, so q is not equal to it; but q vanishes whenever all its invariants at l | t vanish. Checked on 25 points of 6 curves by three routes, on a family of 25 curves and on a sweep of 34 points.
2. **K2 is killed in the direction asked.** At t = -224 = -2^5 * 7 the point R = (16,16) has a component of exact order 25 at the prime 2 and v_5(h_5(R)) = -2. The sharp statement is v_5(h_5(R)) >= -1 - w with w = max_l v_5(v_l(t)) (Corollary S), with equality here.
3. **Cross-wall: the torsion law collapses to one 5-adic digit of the defect, and that digit is q.** For R on E_t and Q = 5m'R (m' = 1 or 2): U_j(Q) = 1 + 5^(2j+2) m'^2 q(R) mod 5^(2j+3) for every j (Theorem X). The calibrated offset does not enter at this precision, U_j = A_j^2 there. Since U_j = a^2 + ab + b^2 is a norm from the Eisenstein integers, the condition "prime factors 3 or 1 mod 3" carries no elliptic information; rational 5-torsion constrains only the sum of the 5-adic logarithms of the prime factors of U_j. It does not separate torsion curves from the others inside the triple: the curve of conductor 43 violates the congruence at 10P and satisfies it at 50P.
4. **A boundary for CP-W1-003.** Its second normalisation hypothesis fails for a point that is in the formal group at 5 but singular at a bad prime whose component group has order divisible by 5: on E_-3 with Q = 2(R - 2P), R = (-6,12), v_5(U_0 - 1) = 1 and v_5(U_1 - 1) = 2 (Proposition B). The certified instance Q = 10(-6,12) is unaffected.
5. **K3 is killed: p = 47.** Frobenius has order 3 and A_47 = 2 +- sqrt5 (a_1 = -4, a_2 = 93). What survives is A_p = 1 mod 2 at order 3.
6. **K4: an obstruction and one sufficient datum.** No congruence of Euler factors at any finite 2-adic level can transfer holomorphy: rho_4 + 2^j kappa has the Euler factors of rho_4 modulo 2^(j+2) and a pole of order 2^j at s = 1 (Proposition G). Data at integer points (p-adic L-values, Mazur-Tate elements, root numbers) sit where L(rho_4, s) is already holomorphic. The datum that would suffice is not arithmetic at integers: a pole of L(rho_4, s) at s_0 forces zeta(s_0) = 0 and L(s_0, chi_3) L(s_0, chi_3') = 0, where the product is the entire Hecke L-function zeta_{K_12}/zeta_{K_6} (Proposition Z). So Artin holomorphy for rho_4 follows from "zeta and zeta_{K_12}/zeta_{K_6} have no common zero", which can be certified zero by zero through non-vanishing but not through any congruence with weight 2.

## 1. Guardrails

- The verifier runs in 0.5 s. Every exploration script ran in under 1 s, with two exceptions that I report as breaches of the 2 s cap: the list of traces for the primes below 330 took 2.8 s (one run), and one symbolic computation of the discriminant of f was not timed. Scratch is outside the repository. No `.ee/` call, no file removal, no commit, no edit of a tracked file, nothing under `private-prompt-archive/` or `private-response-archive/`, and `land_result.py --preflight` was not run.
- The 41 Lean statements were not modified.
- Clean epoch: the mathematics starts from the baton and the pasted `CP-W1-003`. The phrase "Corollary W" of the brief is used only in the form the brief gives it (integrality of 5 h_5 on torsion curves against valuation -2 elsewhere).

## 2. Wall 3 and Wall 1

### 2.1 Theorem L: the first digit is a sum of local terms

**Setting.** t is an integer, t not 0 or 3 modulo 5. The model E_t is minimal with discriminant t^5 (t^2 - 11t - 1) and c_4 = t^4 - 12t^3 + 14t^2 + 12t + 1. Since c_4 = 1 mod t and c_4 = 5(11t + 1) mod (t^2 - 11t - 1) with 121(t^2 - 11t - 1) - (11t + 1)(11t - 122) = 1, the reduction is multiplicative at every bad prime. At l | t it is split of type I_N with N = 5 v_l(t) (the tangents at the node of y^2 + xy = x^3 are rational), and P meets the node. At 5 the reduction is good and ordinary with #E_t(F_5) equal to 5 or 10, and P reduces to a point of order 5.

**Local data.** For R in E_t(Q):

- k_5(R) in Z/5 is defined by: R - k_5(R) P reduces into the part of E_t(F_5) of order prime to 5. Let m' in {1, 2} be the order of that reduction and Q_0 = m'(R - k_5(R) P), a point of the formal group at 5.
- If v_l(t) = 1, the component group at l is Z/5 generated by P, and k_l(R) in Z/5 is defined by: R - k_l(R) P is non-singular at l.
- In general a singular point S at a prime of type I_N lies on the component k = min(v_l(2y + a_1 x + a_3), N/2), up to sign, and c_l(S) = k(N - k)/(2N); c_l(S) = 0 for S non-singular. P has k = v_l(t).

**Theorem L.** `[theorem | unchecked | class]` For every R in E_t(Q),

    5 h_5(R) = m'^(-2) [ log_5( sigma(t_{Q_0}) / d_{Q_0} ) + sum_{l bad} c_l(Q_0) log_5(l) ],

and the first term in the bracket lies in 5 Z_5. Consequently:

(a) 5 h_5(R) = m'^(-2) sum_l c_l(Q_0) log_5(l) modulo 5 Z_5.

(b) If v_l(t) = 1 for every l | t and no prime divides t^2 - 11t - 1 to a power divisible by 5, then 5 h_5(R) is integral and

    q(R) = 3 sum_{l | t} q_5(l) (k_l(R) - k_5(R))^2  mod 5.

(c) q factors through the map R -> (k_l(R) - k_5(R))_{l | t} from E_t(Q)/5E_t(Q) to (Z/5)^{omega(t)}, on which it is the diagonal form with coefficients 3 q_5(l). Its rank is at most the number of l | t with l^4 not 1 modulo 25.

**Proof.** Torsion is in the kernel of h_5, so h_5(R) = h_5(Q_0)/m'^2. Let n be a common multiple of the orders of the components of Q_0, so that nQ_0 is in the formal group and non-singular everywhere, and h_5(nQ_0) = (1/5) log_5(sigma(t)/d) there (Mazur-Stein-Tate, cited). With f_n the n-th division polynomial, sigma(t_{nQ_0}) = sigma(t_{Q_0})^{n^2} f_n(Q_0), and d_{nQ_0} = d_{Q_0}^{n^2} |f_n(Q_0)| / g, where g is the cancellation in x(nQ_0) = phi_n/f_n^2. Hence 5 h_5(Q_0) = log_5(sigma(t_{Q_0})/d_{Q_0}) + n^(-2) log_5(g). The cancellation is supported at the bad primes where Q_0 is singular, and v_l(g) = n^2 k(N - k)/(2N) by the formula for the Neron local height on a Tate curve (lambda = (1/2) B_2(k/N) N, cited). This gives the displayed identity. The first term is the 5-adic logarithm of a unit (v_5(sigma(t)) = v_5(t) = v_5(d)), so it lies in 5 Z_5; this gives (a). For (b): at l | t the point Q_0 lies on the component kappa = m'(k_l(R) - k_5(R)) of Z/5, so c_l log_5(l) = (kappa(5 - kappa)/10)(-5 q_5(l)) = kappa^2 q_5(l)/2 = 3 kappa^2 q_5(l) modulo 5, and division by m'^2 removes m'. At a prime of t^2 - 11t - 1 with exponent e prime to 5 the term c_l log_5(l) lies in 5 Z_5. (c) restates (b). QED

**Tests (stage L).** Three routes to the same digit agree on 25 points of the curves t = -3, 22, -31, -43, -601, 257: formula (b); formula (a); and the direct value from the jet sigma(T) = T + (a_1/2) T^2 + O(T^3) at 10R, which needs no further coefficient of sigma because v_5(T) >= 2. On the four curves with t(t^2 - 11t - 1) squarefree a fourth route, h_5(psi R) mod 5 on E_t/<P> by baton facts 1 and 2, agrees as well. The baton values at t = 22 are reproduced: q = 3 at x = -44 with (k_2, k_11, k_5) = (1, 4, 0), q = 0 at x = -20 with (1, 0, 4), polar form 3, and the two component vectors (1, 4), (2, 1) are independent, so the rank is 2 = omega(22), the maximum allowed by (c). At t = -3, R = (-6, 12): k_3 = 4, k_5 = 2, q = 2. A sweep over all t = 1, 2, 4 mod 5 with |t| <= 60 (squarefree or not) compares (a) with the direct value on 34 points. Mutations: the constant 2 in place of 3, and the formula without k_5, are rejected.

### 2.2 K1: what the cup product is and is not

**Lemma M.** `[theorem | unchecked | class]` For l exactly dividing t and R outside the zeros and poles of mu: v_l(mu(R)) = -k_l(R) mod 5. For l not dividing 5t: v_l(mu(R)) = 0 mod 5.

**Proof.** mu is the Kummer map of the isogeny dual to psi, a homomorphism E_t(Q_l) -> Q_l^*/5 that is unramified on the identity component; so v_l(mu) factors through the component group Z/5. The divisor of mu is 5(P) - 5(O) and mu(-P) = t by direct evaluation, so v_l(mu(P)) = -1. At a good prime other than 5 the Kummer map is unramified, and at a prime of t^2 - 11t - 1 the dual isogeny is surjective on local points (E_t has type I_e there and E_t/<P> type I_5e). QED (Checked on every point of stage L. At 5 the valuation of mu(R) was also 0 modulo 5 in every test; this is used only in the last remark below.)

Let chi_1 be the character of the first layer of the cyclotomic Z_5-extension, normalised by chi_1(Frob_l) = log_5(l)/5 = -q_5(l) mod 5. The cup product of mu(R) with chi_1 is a class in the 5-torsion of the Brauer group of Q; its invariant at l not 5 is v_l(mu(R)) chi_1(Frob_l). Put R_0 = R - k_5(R) P. Theorem L (b) and Lemma M give

    q(R) = 3 sum_{l | t} k_l(R_0) inv_l( mu(R_0) cup chi_1 ),      k_l(R_0) = -v_l(mu(R_0)).

**Answer to K1.**

- q is not the cup product: that class is linear in R and its invariants sum to zero, while q is quadratic. q is the quadratic contraction of the invariants at l | t with the ramification of the same class.
- The kill criterion of the baton cannot fire: if every invariant at l | t vanishes, then q(R) = 0. The sharpest instance is a curve where chi_1(Frob_l) = 0 for all l | t. On t = -43, -601, 257 (43^4, 601^4, 257^4 are 1 modulo 25) q = 0 on all six points found, although k_l differs from k_5 on each of them, and the direct sigma value confirms it.
- The converse fails, as it should for a quadratic form: at t = 22, x = -20 both invariants are non-zero and q = 0 (the vector (2, 1) is isotropic for x^2 + y^2 over F_5).
- The 5-adic input is the unramified coordinate k_5(R) of the Kummer class at 5, not the logarithm of mu. This explains baton fact 3: for t = -l with l prime, the product formula (with the observed unit property at 5) gives (1/5) log_5 mu(R_0) = +-(k_l - k_5) q_5(l), so q = 3 ((1/5) log_5 mu(R_0))^2 / q_5(l) is a function of mu(R_0); it is not a function of mu(R), because R_0 depends on k_5(R).

### 2.3 K2 killed: sharp integrality

**Corollary S.** `[theorem | unchecked | class]` Let w = max( 0, max_{l | t} v_5(v_l(t)), max_{l | t^2-11t-1} v_5(v_l(t^2 - 11t - 1)) - 1 ). Then v_5(h_5(R)) >= -1 - w for every R in E_t(Q).

**Proof.** In Theorem L (a) the term c_l log_5(l) = k(N - k) log_5(l)/(2N) has valuation at least 1 - v_5(N), and N = 5 v_l(t) or N = v_l(t^2 - 11t - 1). QED

**Kill.** `[counterexample | refuted | instance]` t = -224 = -2^5 * 7 (so t = 1 mod 5 and t^2 - 11t - 1 = 52639 is prime), R = (16, 16). The least m with mR non-singular at 2 is 25, so R generates the component group Z/25. The direct value at 50R gives v_5(5 h_5(R)) = -1, hence v_5(h_5(R)) = -2 = -1 - w with w = 1. Theorem L (a) predicts the same class modulo 5 Z_5 from the components (N, k) = (25, 11) at 2 and (5, 2) at 7 of Q_0 (stage K). So integrality of 5 h_5 can fail only when w >= 1, and it does fail here, on a curve that still has its rational point of order 5. The same happens at t = -288, -416, -608 (exploration). The points come from the family t = n(2 - n), R = (n, n).

### 2.4 A one-parameter law

**Corollary F.** `[theorem | unchecked | class]` Let n be an integer, n not 3 modulo 5, t = -(n^2 - n + 1), and assume no prime divides t^2 - 11t - 1 to a power divisible by 5. Then R_n = (-1, n) is a point of E_t and

    5 h_5(R_n) = 2 q_5(n^2 - n + 1)  mod 5.

**Proof.** x = -1 gives y^2 - y + 1 + t = 0. R_n is non-singular at every l | t, so the component of R_n - k_5 P at l is -k_5 times that of P, which is v_l(t) in Z/(5 v_l(t)). Theorem L (a) gives 3 k_5^2 sum_l v_l(t) q_5(l) = 3 k_5^2 q_5(n^2 - n + 1), the Fermat quotient being additive. The reduction of R_n modulo 5 depends only on n modulo 5, and k_5(R_n) = 2, 2, 3, 3 for n = 1, 2, 4, 0 modulo 5, so k_5^2 = 4. QED

Checked directly on 25 values of n between 2 and 33, among them non-squarefree t (stage L). So v_5(h_5(R_n)) = -1 exactly when (n^2 - n + 1)^4 is not 1 modulo 25. The parameter n^2 - n + 1 is the norm of n + omega in the Eisenstein integers; I do not know whether this is related to the norm form of Section 2.5 or is an accident of x = -1.

### 2.5 Theorem X: the torsion law for the fifth-power defect

Recall from `CP-W1-003`: for P_j = 5^j Q with x_j = A_j/d_j^2 and v_5(t_j) = v_5(d_j) >= j + 1, an offset u_j = -C - 1/2 mod 5^(j+1) and a = d_j^2, b = A_j + u_j a, c = a + b give U_j = (c^5 - a^5 - b^5)/(5abc) with log_5(U_j) = -20 * 25^j H_5 modulo 5^(3j+3) under its two normalisation hypotheses.

**Remark E.** U_j = a^2 + bc = a^2 + ab + b^2 is the norm of a - omega b from the Eisenstein integers. So for coprime a, b: U_j is odd, its prime factors are 3 (at most once) or 1 modulo 3, and it is prime to abc. These three properties of the checkpoint hold for every primitive pair and carry no information about the curve or the point.

**Theorem X.** `[theorem | unchecked | class]` Let v_l(t) = 1 for all l | t and t^2 - 11t - 1 be squarefree. For R in E_t(Q) of infinite order, with k_5(R) and m' as in Section 2.1, put Q = 5m'R; m' may be replaced by any positive integer m with m(R - k_5(R) P) in the formal group, for instance m = 2. Then for every j >= 0 and every integer offset u (calibrated or not):

    U_j(Q) = A_j^2 = 1 + 5^(2j+2) m'^2 q(R)   mod 5^(2j+3),        q(R) = 3 sum_{l | t} q_5(l) (k_l(R) - k_5(R))^2.

Equivalently, with k_l in {0,...,4} the residue of k_l(R) - k_5(R),

    U_j(Q) = prod_{l | t} l^( -10 * 25^j m'^2 k_l (5 - k_l) )   mod 5^(2j+3).

**Proof.** Q = 5 Q_0 since 5P = O, so P_j lies in the formal group with v_5(d_j) >= j + 2 and is non-singular at every bad prime. For such points the second normalisation hypothesis holds with H_5 = h_5(Q) (Proposition B below), and CP-W1-003 gives log_5 U_j = -20 * 25^j h_5(Q) mod 5^(3j+3). Now h_5(Q) = 25 m'^2 h_5(R) = 5 m'^2 (5 h_5(R)) and 5 h_5(R) = q(R) mod 5 by Theorem L, so log_5 U_j = -4 * 25^(j+1) m'^2 q(R) = 25^(j+1) m'^2 q(R) modulo 5^(2j+3). U_j = A_j^2 = (d_j/t_j)^4 = 1 modulo 5, so U_j = 1 + log_5 U_j modulo 5^(4j+4). The offset enters U_j - A_j^2 = (2u + 1) A_j d_j^2 + (u^2 + u + 1) d_j^4, which is divisible by 5^(2j+4). The product form is Theorem L (a) exponentiated. QED

**Tests (stage X).** The certified residues 15 mod 25 and 90 mod 125 of H_5 for E_-3, Q = 10(-6,12) are reproduced with the offsets 66 and 81 of the checkpoint; 15 = 20 q with q = 2. The law holds at j = 0 on all 25 points of stage L with Q = 10R (multiplier 2, and 2^2 = -1 mod 5, so the digit is -q), and with the digit +q on the 11 points with m' = 1 and Q = 5(R - k_5 P); at j = 1 on E_-3, E_22, E_-31 (U_1 has about 6000 to 19000 bits); the product form holds modulo 125 on 23 points. All five offset classes modulo 5 give the same residue modulo 625.

### 2.6 Proposition B: the boundary of the second normalisation

**Proposition B.** `[theorem | unchecked | class]` For the canonical sigma and any Q in the formal group at 5 of an integral model that is minimal and multiplicative at its bad primes,

    (1/5) log_5( sigma(t_j)/d_j ) = 25^j h_5(Q) - (1/5) sum_l c_l(5^j Q) log_5(l).

So the hypothesis "25^j H_5 = (1/5) log_5(sigma(t_j)/d_j) for all j" of CP-W1-003 holds with H_5 = h_5(Q) when Q is non-singular at every bad prime, and in general exactly when sum_l c_l(5^j Q) log_5(l) = 25^j sum_l c_l(Q) log_5(l) for all j.

**Proof.** The proof of the identity in Theorem L uses nothing about E_t beyond minimality and multiplicative reduction; apply it to 5^j Q with m' = 1. QED

**Failure.** `[counterexample | refuted | instance]` On E_-3 let R = (-6, 12) and Q = 2(R - 2P). Q is in the formal group at 5 and singular at 3 (component group Z/5). Then v_5(U_0 - 1) = 1 and v_5(U_1 - 1) = 2, for every offset, since U_j = A_j^2 modulo 5^(2 v_5(d_j)). A common H_5 would have valuation 0 from j = 0 and valuation -1 from j = 1. The reason is that 5Q is non-singular while Q is not, so the correction term is not quadratic in j. Any use of CP-W1-003 on a curve with a bad prime whose Tamagawa number is divisible by 5 has to start from a point that is non-singular there; the certified instance does.

### 2.7 Answer to the cross-wall question

- **What rational 5-torsion imposes.** Only this: for points of the form Q = 5m'R the defect satisfies U_j = 1 mod 5^(2j+2), and its next digit is m'^2 q(R), a quadratic form in R computed from the Fermat quotients of the primes dividing t. In terms of prime factors: sum over p | U_j of v_p(U_j) log_5(p) equals -10 * 25^j m'^2 sum_{l | t} k_l(5 - k_l) log_5(l) modulo 5^(2j+3). It is a statement about the product of the prime factors of U_j, not about any one of them; the condition "1 mod 3" is Remark E and is unrelated.
- **Does it separate torsion curves inside the triple?** No. On the curve y^2 + y = x^3 + x^2 of conductor 43 (no torsion, no isogeny, #E(F_5) = 10, the only bad prime of type I_1) the point Q = 10P has v_5(U_0 - 1) = 1, which no point 5m'R of a curve E_t can have; but 5Q on the same curve has v_5(U_0 - 1) = 3. In general U_j - 1 = 5^(2j+1) h_5(Q) modulo 5^(2j+2) on any curve under the hypotheses of the checkpoint, so "U_j = 1 mod 5^(2j+2)" means v_5(h_5(Q)) >= 1, a property of the point. Torsion enters through the statement that every rational point, not only every fifth multiple, has 5 h_5 integral: on the curve of conductor 43 the point P itself has v_5(h_5(P)) = -2.
- **So it collapses to a local condition**, modulo 5^(2j+3), and for j = 0 to a condition modulo 125 on A_0^2. What is global in it is the right-hand side: the digit is a sum over the bad primes l | t of the curve, each weighted by its Fermat quotient at 5.

## 3. Wall 2

### 3.1 K3 killed at p = 47

`[counterexample | refuted | instance]` For p = 47 the sextic has no root modulo p, so Frobenius has order 3; #C(F_47) and #C(F_2209) give (a_1, a_2) = (-4, 93), and the quadratic u^2 + a_1 u + (a_2 - 2p) has discriminant 20. So A_47 = 2 +- sqrt5, that is 3 + 2T and 1 - 2T: not rational. The same holds at p = 67 (A = 8 +- sqrt5), and in exploration at 97, 173, 199 and nine further primes below 330.

Among the 22 primes of Frobenius order 3 below 330 the trace is rational at 3, 11, 17, 23, 41, 79, 193, 233. The four primes of the baton were a small-prime effect: at order 3 one has A_p = 1 modulo 2 (trace of an element of order 3 in SL_2(F_4)), so A_p = (c + b sqrt5)/2 with b even, and for small p the Weil bound leaves few even values of b. The verifier checks A_p = 1 mod 2 at the eight primes of order 3 below 80 and the correspondence between the number of roots of f modulo p (6, 2, 0, 1) and (a_1, a_2) modulo 2 at 21 primes (stage C).

### 3.2 Proposition G: ghosts at every 2-adic level

Let kappa = 1 - chi_3 - chi_3' + chi_5. It vanishes on the classes of odd order and equals 4 on involutions; it generates the kernel of reduction modulo 2 on the character ring of A_5 (five characters, four classes of odd order).

**Proposition G.** `[obstruction | unchecked | class]`

(a) The Euler factor of kappa at an unramified prime is 1 unless Frobenius is an involution, where it is ((1 - X)/(1 + X))^2. L(kappa, s) = zeta_{K_6}(s)^2 / zeta_{K_12}(s) has a simple pole at s = 1.

(b) For every j >= 0, (1 - X)^(2^(j+1)) = (1 + X)^(2^(j+1)) modulo 2^(j+2) and not modulo 2^(j+3). Hence rho_4 + 2^j kappa has the same Euler factors as rho_4 modulo 2^(j+2) at every unramified prime, and its L-function has a pole of order 2^j at s = 1.

(c) Consequently no argument whose only inputs are congruences of Euler factors modulo a fixed power of 2 and the holomorphy of the other side can bound the poles of L(rho_4, s): it would apply to rho_4 + 2^j kappa. This extends barrier B3 of the baton from modulus 2 to every modulus 2^k.

(d) Parity. At complex conjugation rho_4 has characteristic polynomial (1 - X)^4, and any representation of the type of V_f tensor V_f^sigma has (1 - X)^2 (1 + X)^2. They agree modulo 4 and differ modulo 8. A congruence modulo an odd prime between rho_4 and such a system is impossible, since the traces at complex conjugation are 4 and 0; at the prime 2 the sign that separates them is invisible.

**Proof.** (a) log det(1 - Xg | kappa) = -sum_n kappa(g^n) X^n/n, which is 0 for g of odd order and -4 sum_{n odd} X^n/n for an involution. Ind_{D_5} 1 = 1 + chi_5 and Ind_{D_5} eps = chi_3 + chi_3' give L(kappa) = zeta_{K_6} / L(s, eps) and zeta_{K_12} = zeta_{K_6} L(s, eps). (b) Squaring a congruence modulo 2^m gives one modulo 2^(m+1); the base case is (1 - X)^2 - (1 + X)^2 = -4X; non-congruence is checked for j <= 5 (stage A). (c), (d) follow. QED

### 3.3 Proposition Z: poles of L(rho_4, s) are common zeros

For s_0 not 1 let n_chi be the order of L(s, chi) at s_0, for the five irreducible characters chi of A_5 = Gal(K/Q).

**Proposition Z.** `[theorem | unchecked | class]` Let K be any Galois extension of Q with group A_5. Suppose L(s, rho_4) has a pole of order m >= 1 at s_0. Then:

(a) n_1 >= m, n_{chi_3} + n_{chi_3'} >= m, n_{chi_3} + n_{chi_5} >= m, n_{chi_3'} + n_{chi_5} >= m, n_{chi_5} >= 0.

(b) zeta(s_0) = 0, and the entire function L(s, chi_3) L(s, chi_3') = zeta_{K_12}(s)/zeta_{K_6}(s), the Hecke L-function of the quadratic character of K_6 that cuts out K_12, vanishes at s_0 to order at least m.

(c) zeta_K vanishes at s_0 to order at least 3. If rho_4 is the only character with a pole and m = 1, the vector (n_chi) dominates one of 1 + chi_3 + chi_3' - rho_4, 1 + chi_3 + chi_5 - rho_4, 1 + chi_3' + chi_5 - rho_4.

(d) L(s, rho_4) = zeta_{K_5}(s)/zeta(s) is holomorphic outside the critical strip, on the real axis, and for |Im s| < 14.13 (no zero of zeta there, cited).

**Proof.** For a proper subgroup H and an irreducible character psi of H, L(s, Ind psi) = L(s, psi), and psi is monomial because A_4, D_5, S_3 and their subgroups are; so L(s, psi) is a Hecke L-function, entire away from s = 1, and sum_chi <chi|_H, psi> n_chi >= 0. The ten rows <chi|_H, psi> for H = A_4, D_5, S_3 are computed exactly (stage A). The rows of the trivial character of A_4, the sign of S_3, and the two-dimensional characters of D_5 are (1,0,0,1,0), (0,1,1,1,0), (0,1,0,1,1), (0,0,1,1,1) in the order 1, chi_3, chi_3', rho_4, chi_5, and the sum of the two non-trivial linear characters of A_4 has the row (0,0,0,0,2); with n_{rho_4} = -m they give (a). (b) restates the first two inequalities with Ind_{D_5} eps = chi_3 + chi_3'. For (c): the order of zeta_K is n_1 + 3(n_{chi_3} + n_{chi_3'}) - 4m + 5 n_{chi_5}, and (a) gives at least 3 (for m = 1 the minimum is attained only by 1 + chi_3 + chi_3' - rho_4; for m >= 2 the bound is at least 5m/2); the domination statement is checked on the box [-3, 3]^5 and follows from (a) since at least two of the three numbers n_{chi_3}, n_{chi_3'}, n_{chi_5} are positive. (d): the trivial zeros of zeta are cancelled by those of zeta_{K_5}. QED

**Remarks.** The baton's Theta = 2*1 + chi_3 - rho_4 + chi_5 is in this cone, and so is Theta - 1: the packet is not minimal, and a simple zero of zeta suffices for it. Part (c) is consistent with the known theorems that Artin L-functions are holomorphic where zeta_K has order at most 2 (Stark, Foote-Wales; cited from memory). The mutations "pattern without a zero of zeta" and "pattern without chi_3, chi_3'" are rejected.

### 3.4 K4: verdict

- **Obstructed:** every datum that is a congruence, at any finite 2-adic level, between Euler factors of rho_4 and of a weight 2 object (Proposition G). This includes the 5A against 5B labelling: A_p modulo 2 determines the class of Frobenius except for the distinction between the identity and the involutions, and that distinction is exactly the support of kappa.
- **Empty:** every datum located at integers or at s = 1/2: p-adic L-values, Mazur-Tate elements, root numbers, central values. By Proposition Z (d) L(rho_4, s) is holomorphic there without any hypothesis, and at the integers so are its twists by Dirichlet characters, so nothing is transferred. (For odd p the p-adic Artin conjecture for even characters is a consequence of the main conjecture, cited from memory, and it implies nothing about complex poles.)
- **Sufficient and not of congruence type:** "zeta(s) and zeta_{K_12}(s)/zeta_{K_6}(s) have no common zero" implies Artin holomorphy for rho_4. For a given zero s_0 of zeta this is a non-vanishing statement about one entire L-function of degree 6 at one point, which interval arithmetic can certify; an exact vanishing could not be certified, and Proposition Z converts the problem into the certifiable direction. The conductor here is about 33413^4 times a power of 2 (an estimate, assuming inertia at 33413 acts through an involution), far outside the thermal cap of this round, so no zero was tested.
- **Where weight 2 could still enter:** not through rho_4, but through chi_3 + chi_3'. That representation is induced from a quadratic character of K_6, so its L-function is a Hecke L-function over K_6 and entire for elementary reasons (automorphy over Q of the induced representation is not known, K_6 being neither normal nor solvable); a transfer would have to prove that this L-function of degree 6 over Q shares no zero with zeta. I know of no mechanism by which the mod 2 congruence with f contributes to that, and Proposition G says the Euler factors cannot.

## 4. What changed

- K1, K2, K3 of the baton are decided; K4 has an obstruction and a reformulation; K5 was not touched.
- Baton fact 1 (5 h_5 integral for squarefree t(t^2 - 11t - 1)) is now a corollary of a formula for the first digit, with the exact exceptional set.
- Baton fact 3 (the form q, rank 2 at t = 22, not a function of log mu) is explained by Theorem L.
- Barrier B3 holds at every 2-adic level. Theta is not the minimal packet.
- CP-W1-003 gains a torsion corollary (Theorem X), a remark (the Eisenstein norm) and a boundary (Proposition B).

## 5. Round 2 baton

```text
OBJECTS
 E_t: y^2+(1-t)xy-ty = x^3-t x^2, P=(0,0) of order 5, t integer not 0,3 mod 5; bad primes multiplicative; at l | t type I_N,
 N = 5 v_l(t), P on the component v_l(t).  k_5(R): R - k_5 P has order prime to 5 mod 5; m' in {1,2} that order;
 k_l(R) (v_l(t)=1): R - k_l P non-singular at l.  mu(R) = y^2(y-tx)/(x-t)^2;  q_5(n) = (n^4-1)/5 mod 5.
 Defect of a point (A/d^2, .) with offset u: a = d^2, b = A + u a, U = a^2+ab+b^2 = (c^5-a^5-b^5)/(5abc), c = a+b.
 A_5-field K of f = x^6-26x^4-30x^3+61x^2+90x+29 (totally real); K_5, K_6, K_12 fixed by A_4, D_5, C_5.
PROVED (single lineage, exact tests; cited: sigma-formula for h_5, Tate-curve local heights, Hecke L-functions)
 1. 5 h_5(R) = m'^-2 [log_5(sigma(t_Q0)/d_Q0) + sum_l c_l(Q0) log_5 l], Q0 = m'(R - k_5 P), c_l = k(N-k)/(2N).
 2. v_l(t)=1 for all l | t:  q(R) = 5h_5(R) mod 5 = 3 sum_{l | t} q_5(l)(k_l(R)-k_5(R))^2;  k_l(R) = -v_l(mu(R)) mod 5.
    q = 0 on t = -43, -601, 257 (all q_5(l) = 0);  rank q <= #{l | t : l^4 != 1 mod 25}.
 3. v_5(h_5(R)) >= -1 - max_l v_5(v_l(t)), sharp:  t = -224, R = (16,16), component of order 25 at 2, valuation -2.
 4. t = -(n^2-n+1), n != 3 mod 5, R = (-1,n):  5 h_5(R) = 2 q_5(n^2-n+1) mod 5.
 5. Q = 5m'R, P_j = 5^j Q = (A_j/d_j^2, .):  U_j = A_j^2 = 1 + 5^(2j+2) m'^2 q(R) mod 5^(2j+3) for every offset u.
 6. log_5(sigma(t_j)/d_j)/5 = 25^j h_5(Q) - (1/5) sum_l c_l(5^j Q) log_5 l: scaling in j fails for Q formal at 5 but
    singular at a bad prime with 5 | N (E_-3, Q = 2((-6,12) - 2P): v_5(U_0-1) = 1, v_5(U_1-1) = 2).
 7. Frobenius of order 3 on y^2 = f: A_p = 1 mod 2 only; A_47 = 2 +- sqrt5 (a1,a2 = -4,93); rational at 3,11,17,23,41,79.
 8. kappa = 1 - chi_3 - chi_3' + chi_5 is 4 on involutions, 0 elsewhere; rho_4 + 2^j kappa has the Euler factors of rho_4
    mod 2^(j+2) and a pole of order 2^j at s = 1.
 9. Pole of L(rho_4,s) of order m at s_0  =>  ord zeta >= m, ord L(chi_3)L(chi_3') >= m, ord zeta_K >= 3, where
    L(chi_3)L(chi_3') = zeta_K12/zeta_K6 is entire.  Minimal packets: 1+chi_3+chi_3'-rho_4, 1+chi_3+chi_5-rho_4, conjugate.
EXACT BARRIERS
 B6. Euler-factor congruences mod 2^k, any k, cannot bound poles (item 8).  B7. Data at integers or s = 1/2 are empty for
 rho_4: L(rho_4,s) is holomorphic for |Im s| < 14.13.  B8. U has prime factors 3 or 1 mod 3 for every primitive pair
 (Eisenstein norm): no elliptic content.  B9. "U_j = 1 mod 5^(2j+2)" means v_5(h_5(Q)) >= 1: a property of the point.
OPEN KILL QUESTIONS
 N1. Second digit: is 5h_5(R) mod 25 a function of (k_l, k_5) and t_Q0/d_Q0 mod 25 alone (item 1 says yes)?  Test through
     U_1 with the offset calibrated mod 25.  Kill: two points with equal data and different digits.
 N2. Does item 2 hold for a point of order 7 (Tate normal form), with 3 replaced by a constant depending only on 7?
 N3. Is n^2-n+1 = N(n+omega) in item 4 related to U = N(a - omega b)?  Kill: a section whose law has another argument.
 N4. On an A_5 quintic of small conductor: certify zeta_K12/zeta_K6 non-zero at the first zero of zeta (item 9).
```

## 6. Epistemic buckets

### 6.1 LOAD-BEARING PROVED

Each entry carries `[logical_type | verification_status | validity_scope]`. Nothing here has had an independent audit.

- **L1** `[theorem | unchecked | class]` Theorem L: the identity for 5 h_5(R), its first digit as a sum of local terms, the factorisation through the component map (Section 2.1). Rests on two cited formulas, see C1. Stage L: three routes on 25 points, a sweep of 34 points, two mutations rejected.
- **L2** `[theorem | unchecked | class]` Lemma M and the Kummer form of q (Section 2.2). Stage L checks the valuations of mu on every point.
- **L3** `[theorem | unchecked | class]` Corollary S, the sharp bound v_5(h_5) >= -1 - w (Section 2.3).
- **L4** `[theorem | unchecked | class]` Corollary F, the family law 5 h_5((-1, n)) = 2 q_5(n^2 - n + 1) mod 5 (Section 2.4). Stage L: 25 values of n.
- **L5** `[theorem | unchecked | class]` Theorem X and Remark E (Section 2.5). Uses CP-W1-003 (two-family certified) and Theorem L. Stage X: 25 + 11 points at j = 0, three at j = 1, product form, independence of the offset.
- **L6** `[theorem | unchecked | class]` Proposition B (Section 2.6), with its failing instance.
- **L7** `[obstruction | unchecked | class]` Proposition G (a), (b), (c): ghosts at every 2-adic level (Section 3.2). Elementary; stage A.
- **L8** `[theorem | unchecked | class]` Proposition Z (a), (b), (c): the pole cone and the common-zero criterion (Section 3.3). Uses Artin formalism and the holomorphy of Hecke L-functions. Stage A: exact restriction rows, enumeration of the cone, two mutations rejected.

### 6.2 CONDITIONAL / PARTIAL / NUMERIC

- **C1** `CONDITIONAL` Theorem L uses the Mazur-Stein-Tate formula h_5 = (1/5) log_5(sigma/d) on points of good position and the Tate-curve formula for the local height on a component, both cited from memory and not re-derived. The exact tests cover N = 5, 10, 25.
- **C2** `CONDITIONAL` Proposition Z (d) and the remarks after it cite the absence of zeros of zeta for |Im s| < 14.13, the theorems of Stark and Foote-Wales, and (Section 3.4) the p-adic Artin conjecture for odd p through the main conjecture; all from memory.
- **C3** `PARTIAL` Theorem X is stated for v_l(t) = 1 and t^2 - 11t - 1 squarefree. All six test curves satisfy this. The case of a point of 5m'R singular at a prime of t^2 - 11t - 1 is excluded, not treated.
- **C4** `PARTIAL` Corollary F assumes no prime divides t^2 - 11t - 1 to a power divisible by 5; this was not checked separately for the 25 values of n, the law was.
- **C5** `NUMERIC` The list of rational and irrational traces at order 3 between 80 and 330, and the curves t = -288, -416, -608 of Section 2.3, are exploration only. The verifier covers primes up to 79 and t = -224.
- **C6** `PARTIAL` "The certified instance of CP-W1-003 is unaffected" means: its point 10(-6,12) is non-singular at 3. I read only the hypotheses of the checkpoint, not its proof.
- **C7** `PARTIAL` The statement of K1 in the baton is not a single formal statement; Section 2.2 fixes one reading (the Brauer class of mu cup chi_1). A Bockstein formulation on a Selmer group with modified local conditions was not written down.

### 6.3 HUNCHES & UNEXPLORED BRIDGES

- **U1** `HUNCH` Theorem L is the level 5 shadow of the Mazur-Tate refined pairing: the monodromy pairing of the component groups tensored with Frobenius in the first cyclotomic layer, plus the anomalous term at 5. If so, the same formula holds for a point of order 7 and for every curve with split multiplicative primes of Tamagawa number divisible by p.
- **U2** `HUNCH` The second digit of 5 h_5(R) is the Fermat quotient of t_{Q_0}/d_{Q_0} plus the second digits of log_5(l); through Theorem X at j = 1 it is the first digit of the defect that depends on the calibration.
- **U3** `HUNCH` The mod 2 representation of C comes from a mod 2 form of weight 1 in the sense of Katz that does not lift to characteristic 0, since the field is totally real. Whether the Galois representation is unramified at 2 was not checked (the discriminant of f is 2^12 * 33413^2).
- **U4** `HUNCH` The excess of rational traces at small primes of order 3 is fully explained by the Weil bound and b even; no further congruence was found, none was searched beyond the list.
- **U5** `HALF-PROOF` Proposition Z for general m: the bound ord zeta_K >= 5m/2 for m >= 2 was derived by hand from (a) and checked only inside the box.

### 6.4 FAILED / REFUTED / NEGATIVE REGISTER

No row was added to `attacks/wave-20/ACTIVE_ERRATA.md`, because this seat may not edit tracked files.

- **R1** `REFUTED` "5 h_5(R) is a 5-adic integer on every E_t" (K2). t = -224, R = (16,16): valuation of h_5 is -2. Scope: can fail only through primes with l^5 | t (or l^25 | t^2 - 11t - 1) and a point of the larger component group.
- **R2** `REFUTED` "A_p is rational at every Frobenius of order 3 on C" (K3). p = 47: A = 2 +- sqrt5.
- **R3** `REFUTED` "q equals the cup product of the Kummer class with the first cyclotomic layer" in the literal sense: the cup product is linear. Scope: the quadratic contraction of Section 2.2 is the true statement.
- **R4** `REFUTED` "Rational 5-torsion is visible in the prime factors of U_j" (one reading of the cross-wall question). The factor condition is the Eisenstein norm; the torsion law is one digit of the product. The curve of conductor 43 at 10P and at 50P shows that the congruence is not a property of the curve.
- **R5** `REFUTED` The second normalisation of CP-W1-003 for an arbitrary point of the formal group: fails on E_-3 at Q = 2((-6,12) - 2P).
- **R6** `BARRIER` Transfer of holomorphy to rho_4 by Euler-factor congruences modulo 2^k, for every k (Proposition G); by data at integers (Proposition Z (d)).
- **R7** `REFUTED` My own first mutation "calibration s + 1 breaks the torsion law": it does not, because the offset does not enter at that precision. The check was replaced by a positive test of that independence.

### 6.5 DO-NOT-REDO & KILL CRITERIA

- Do not test q against a linear invariant of mu(R); use the pair (v_l(mu(R)), k_5(R)).
- Do not look for elliptic information in the residues modulo 3 of the prime factors of the defect.
- Do not use the torsion law to test the calibration of the offset: at Q = 5m'R it is independent of u.
- Do not apply CP-W1-003 to a point that is singular at a bad prime with Tamagawa number divisible by 5.
- Do not look for a transfer to rho_4 through Euler factors modulo powers of 2, p-adic L-values, Mazur-Tate elements or root numbers.
- IF a point R on a curve E_t with v_l(t) = 1 for all l | t and 5 not dividing the exponents of t^2 - 11t - 1 has 5 h_5(R) mod 5 different from 3 sum q_5(l)(k_l - k_5)^2, THEN Theorem L is false.
- IF a curve E_t with l^4 = 1 mod 25 for all l | t carries a point with q(R) not 0, THEN Theorem L is false.
- IF some R on E_t (hypotheses of Theorem X) has U_0(5m'R) different from 1 + 25 m'^2 q(R) modulo 125, THEN Theorem X or the use of CP-W1-003 in its proof is wrong.
- IF an Artin L-function of an A_5 field has a pole at a point where zeta_{K_12}/zeta_{K_6} does not vanish, THEN Proposition Z is false.
- IF the Mazur-Stein-Tate formula or the Tate-curve height formula was misquoted, THEN Theorem L falls back to its exact tests and Corollary S to the instance t = -224.

## 7. Claim block

One record per line, in the schema of `attacks/wave-20/claims.jsonl` with the three optional list fields `requires`, `kills`, `aliases`. The field `proof_commit` cannot be known before landing and is set to seven zeros; the spans are line ranges of this report with the SHA-256 of exactly those lines. Each record passes `validate_record` of `tools/claims.py` with deferred span check. The claim identifiers named in `requires` and `kills` exist in the register at the HEAD above.

```claim-json
{"id": "CLM-W21-E3R1-001", "rev": 1, "rows": [25], "bin": 1, "wall": "W3", "title": "Epoch 3 R1 · first digit of the 5-adic height on the X_1(5) family is a sum of local terms at the primes of t", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$E_t:y^2+(1-t)xy-ty=x^3-tx^2$ with $P=(0,0)$ of order five, $t\\in\\mathbb Z$, $t\\not\\equiv0,3\\pmod 5$, $v_\\ell(t)=1$ for every prime $\\ell\\mid t$, and no prime dividing $t^2-11t-1$ to a power divisible by $5$. $h_5$ is the canonical $5$-adic height with $h_5=\\tfrac15\\log_5(\\sigma(t_Q)/d_Q)$ on points of good position (Mazur--Stein--Tate, cited); the local height on a component of a Tate curve is cited. $k_5(R)\\in\\mathbb Z/5$: $R-k_5(R)P$ has order prime to $5$ modulo $5$; $k_\\ell(R)\\in\\mathbb Z/5$: $R-k_\\ell(R)P$ is non-singular at $\\ell$; $q_5(\\ell)=(\\ell^4-1)/5\\bmod 5$.", "statement_tex": "For every $R\\in E_t(\\mathbb Q)$, $5h_5(R)\\in\\mathbb Z_5$ and $q(R)=5h_5(R)\\bmod 5=3\\sum_{\\ell\\mid t}q_5(\\ell)\\,(k_\\ell(R)-k_5(R))^2$. Moreover $k_\\ell(R)=-v_\\ell(\\mu(R))\\bmod 5$ for the Kummer coordinate $\\mu(R)=y^2(y-tx)/(x-t)^2$, so $q$ is the contraction of the ramification of $\\mu(R-k_5(R)P)$ with the local invariants of its cup product with the first cyclotomic layer; $q\\equiv0$ when $\\ell^4\\equiv1\\pmod{25}$ for all $\\ell\\mid t$. For general $t$: $5h_5(R)\\equiv m'^{-2}\\sum_\\ell c_\\ell\\log_5\\ell\\pmod{5\\mathbb Z_5}$ with $c_\\ell=k(N-k)/(2N)$ on the components of $m'(R-k_5(R)P)$. On $t=-(n^2-n+1)$, $R=(-1,n)$: $5h_5(R)\\equiv2q_5(n^2-n+1)$.", "open_gap_tex": "The two cited formulas were not re-derived; exact tests cover $N=5,10,25$. A Bockstein formulation on a Selmer group with modified local conditions is not written down. The second digit of $5h_5(R)$ is untested.", "constants_exact": ["3\\sum_{\\ell\\mid t}q_5(\\ell)\\,(k_\\ell(R)-k_5(R))^2", "k_\\ell(R)=-v_\\ell(\\mu(R))\\bmod 5", "2q_5(n^2-n+1)"], "scope_counterexample": "The digit is not a function of $\\mu(R)$ alone: the $5$-adic input is $k_5(R)$. It vanishes on $t=-43,-601,257$ although $k_\\ell\\ne k_5$ there; at $t=22$, $x=-20$ it vanishes with both local invariants non-zero.", "next_target": "Second digit of $5h_5$ through the defect $U_1$ with calibrated offset; the analogue for a point of order $7$ (§5, N1, N2).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r1.md", "proof_commit": "0000000", "proof_span": {"start": 28, "end": 71, "sha256": "f0f80af575258cb820fd6ec2423641bbbe3752127136efa3a056b6c0ebd242c8"}, "audit_path": "fable52_w21_epoch3_r1", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E2R3-001", "Mazur-Stein-Tate formula for the p-adic height on points of good position (cited)", "Local height on a component of a Tate curve (cited)"], "kills": [{"target": "CLM-W21-E2R3-001", "instance": "t = 22, x = -20: both invariants of mu cup chi_1 are non-zero and q = 0", "keeps": "q is a quadratic form on E_t(Q)/5 determined by the Kummer class; q = 0 when all invariants at l | t vanish", "drops": "q as the cup product itself (a linear class)"}], "aliases": [["object", "E_t"], ["object", "Tate normal form with a point of order 5"], ["invariant", "q(R)"], ["invariant", "5 h_5(R) mod 5"], ["invariant", "first digit of the 5-adic height"]]}
{"id": "CLM-W21-E3R1-002", "rev": 1, "rows": [25], "bin": 4, "wall": "W3", "title": "Epoch 3 R1 · 5 h_5 is not integral on every curve with a rational point of order 5: valuation -2 at t = -224", "three_axis": "[counterexample | refuted | instance]", "status": "refuted", "exec": false, "hypotheses_tex": "$E_t:y^2+(1-t)xy-ty=x^3-tx^2$ with $P=(0,0)$ of order five, $t\\in\\mathbb Z$, $t\\not\\equiv0,3\\pmod 5$; $h_5$ as in CLM-W21-E3R1-001. $w=\\max\\bigl(0,\\max_{\\ell\\mid t}v_5(v_\\ell(t)),\\max_{\\ell\\mid t^2-11t-1}v_5(v_\\ell(t^2-11t-1))-1\\bigr)$.", "statement_tex": "The proposal that $5h_5(R)\\in\\mathbb Z_5$ for every $t$ is false: at $t=-224=-2^5\\cdot7$ the point $R=(16,16)$ has a component of exact order $25$ at the prime $2$ and $v_5(h_5(R))=-2$. In general $v_5(h_5(R))\\ge-1-w$, and this is attained.", "open_gap_tex": "The bound uses the cited formulas of CLM-W21-E3R1-001. The case of a prime dividing $t^2-11t-1$ to the $25$th power is covered by the bound but has no instance.", "constants_exact": ["t=-224=-2^5\\cdot7", "R=(16,16)", "v_5(h_5(R))=-2", "v_5(h_5(R))\\ge-1-w"], "scope_counterexample": "$t=-224$, $R=(16,16)$: components $(N,k)=(25,11)$ at $2$ and $(5,2)$ at $7$ of $2(R-2P)$; the same at $t=-288,-416,-608$ (family $t=n(2-n)$, $R=(n,n)$).", "next_target": "None; the exceptional set is described by $w$.", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r1.md", "proof_commit": "0000000", "proof_span": {"start": 73, "end": 79, "sha256": "c75e15c0ce2203a1dec84120e21d2866fd6fca2af4a86c1403b8937fe29a2648"}, "audit_path": "fable52_w21_epoch3_r1", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E3R1-001"], "kills": [{"target": "CLM-W21-E2R3-002", "instance": "t = -224, R = (16,16)", "keeps": "v_5(h_5(R)) >= -1 when no fifth power of a prime divides t; in general v_5(h_5(R)) >= -1 - w", "drops": "the open case p | c: integrality of 5 h_5 fails there, and the bound -1 - 2 v_5(c) is replaced by -1 - w"}], "aliases": [["object", "E_t"], ["invariant", "v_5(h_5(R))"], ["question", "K2 of the epoch 3 baton"]]}
{"id": "CLM-W21-E3R1-003", "rev": 1, "rows": [2, 25], "bin": 2, "wall": "cross-wall", "title": "Epoch 3 R1 · torsion law for the fifth-power defect of CP-W1-003 and the boundary of its second normalisation", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$E_t:y^2+(1-t)xy-ty=x^3-tx^2$ with $P=(0,0)$ of order five, $t\\in\\mathbb Z$, $t\\not\\equiv0,3\\pmod 5$, $v_\\ell(t)=1$ for $\\ell\\mid t$, $t^2-11t-1$ squarefree. $R\\in E_t(\\mathbb Q)$ of infinite order, $m$ a positive integer with $m(R-k_5(R)P)$ in the formal group at $5$, $Q=5mR$, $P_j=5^jQ=(A_j/d_j^2,\\cdot)$, $U_j=a^2+ab+b^2$ with $a=d_j^2$, $b=A_j+ua$ for any integer $u$. CP-W1-003 and CLM-W21-E3R1-001 are used.", "statement_tex": "$U_j\\equiv A_j^2\\equiv1+5^{2j+2}m^2q(R)\\pmod{5^{2j+3}}$ for every $j\\ge0$, with $q(R)=3\\sum_{\\ell\\mid t}q_5(\\ell)(k_\\ell(R)-k_5(R))^2$. $U_j$ is a norm from $\\mathbb Z[\\omega]$, so its prime factors are $3$ or $1$ modulo $3$ for every primitive pair. For the canonical $\\sigma$, $\\tfrac15\\log_5(\\sigma(t_j)/d_j)=25^jh_5(Q)-\\tfrac15\\sum_\\ell c_\\ell(5^jQ)\\log_5\\ell$; hence the second normalisation hypothesis of CP-W1-003 holds for points non-singular at every bad prime and fails on $E_{-3}$ at $Q=2((-6,12)-2P)$, where $v_5(U_0-1)=1$ and $v_5(U_1-1)=2$.", "open_gap_tex": "Only the hypotheses of CP-W1-003 were read, not its proof. Points singular at a prime of $t^2-11t-1$ are excluded. The calibrated offset first matters one digit deeper; that digit is untested.", "constants_exact": ["1+5^{2j+2}m^2q(R)\\pmod{5^{2j+3}}", "Q=2((-6,12)-2P)", "v_5(U_0-1)=1", "v_5(U_1-1)=2"], "scope_counterexample": "The congruence $U_j\\equiv1\\pmod{5^{2j+2}}$ is a property of the point, not of torsion: on $y^2+y=x^3+x^2$ (conductor $43$, no torsion) $v_5(U_0-1)=1$ at $10P$ and $3$ at $50P$.", "next_target": "The next digit of $U_1$ with the offset calibrated modulo $25$ (§5, N1).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r1.md", "proof_commit": "0000000", "proof_span": {"start": 91, "end": 125, "sha256": "2949dcd7c5ca82701f8af2111d909c9eaa62ff66af58868a816a325bebed2e74"}, "audit_path": "fable52_w21_epoch3_r1", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-CP-W1-003", "CLM-W21-E3R1-001"], "kills": [{"target": "CLM-CP-W1-003", "instance": "E_-3, Q = 2((-6,12) - 2P): formal at 5, singular at 3", "keeps": "the checkpoint for points non-singular at every bad prime, including its certified instance Q = 10(-6,12)", "drops": "the reading in which the second normalisation is automatic for every point of the formal group at 5"}], "aliases": [["object", "U_j"], ["object", "degree-5 Frobenius defect"], ["object", "a^2 + bc with c = a + b"], ["object", "Eisenstein norm a^2 + ab + b^2"]]}
{"id": "CLM-W21-E3R1-004", "rev": 1, "rows": [4, 10], "bin": 4, "wall": "W2", "title": "Epoch 3 R1 · the trace of Frobenius of order 3 on the even A_5 sextic is not always rational: p = 47", "three_axis": "[counterexample | refuted | instance]", "status": "refuted", "exec": false, "hypotheses_tex": "$C:y^2=x^6-26x^4-30x^3+61x^2+90x+29$ with real multiplication by $\\mathbb Z[\\varphi]$; $A_p\\in\\mathbb Z[\\varphi]$ with $a_1=-(A_p+A_p')$, $a_2=2p+A_pA_p'$; Frobenius has order $3$ when the sextic has no root modulo $p$.", "statement_tex": "The proposal that $A_p\\in\\mathbb Z$ at every Frobenius of order $3$ is false: at $p=47$ one has $(a_1,a_2)=(-4,93)$ and $A_{47}=2\\pm\\sqrt5$; also $A_{67}=8\\pm\\sqrt5$. What holds at order $3$ is $A_p\\equiv1\\pmod{2\\mathbb Z[\\varphi]}$. The trace is rational at $p=3,11,17,23,41,79$.", "open_gap_tex": "No congruence beyond the one modulo $2$ was searched for.", "constants_exact": ["p=47", "(a_1,a_2)=(-4,93)", "A_{47}=2\\pm\\sqrt5", "p=3,11,17,23,41,79"], "scope_counterexample": "$p=47$: no root of the sextic, $\\#C(\\mathbb F_{47})$ and $\\#C(\\mathbb F_{2209})$ give discriminant $20$ for $u^2+a_1u+(a_2-2p)$.", "next_target": "None.", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r1.md", "proof_commit": "0000000", "proof_span": {"start": 129, "end": 133, "sha256": "33fbd7f281605bad2d1fd8a1b927afe5c5e47359a8223a068144a06916f98c9b"}, "audit_path": "fable52_w21_epoch3_r1", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E2R3-004"], "kills": [{"target": "CLM-W21-E2R3-004", "instance": "p = 47, A = 2 +- sqrt5", "keeps": "A_p = 1 mod 2 at Frobenius of order 3; the labelled traces at order 5", "drops": "rationality of A_p at Frobenius of order 3 (observed at four primes)"}], "aliases": [["object", "C_even"], ["object", "even A_5 sextic"], ["question", "K3 of the epoch 3 baton"]]}
{"id": "CLM-W21-E3R1-005", "rev": 1, "rows": [4, 10], "bin": 2, "wall": "W2", "title": "Epoch 3 R1 · rho_4 of A_5: ghosts at every 2-adic level, and poles only at common zeros of zeta and zeta_K12/zeta_K6", "three_axis": "[obstruction | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$K/\\mathbb Q$ Galois with group $A_5$, characters $1,\\chi_3,\\chi_3',\\rho_4,\\chi_5$, $\\kappa=1-\\chi_3-\\chi_3'+\\chi_5$; $K_5,K_6,K_{12}$ the fixed fields of $A_4,D_5,C_5$. Artin formalism and holomorphy of Hecke $L$-functions are used; the zero-free region of $\\zeta$ near the real axis is cited.", "statement_tex": "(G) For every $j\\ge0$, $\\rho_4+2^j\\kappa$ has the Euler factors of $\\rho_4$ modulo $2^{j+2}$ at every unramified prime, and $L(\\rho_4+2^j\\kappa,s)$ has a pole of order $2^j$ at $s=1$; so no congruence of Euler factors modulo a power of $2$ bounds the poles of $L(\\rho_4,s)$. (Z) If $L(\\rho_4,s)$ has a pole of order $m$ at $s_0$, then $\\zeta$ vanishes there to order at least $m$, the entire function $L(\\chi_3,s)L(\\chi_3',s)=\\zeta_{K_{12}}(s)/\\zeta_{K_6}(s)$ vanishes there to order at least $m$, and $\\zeta_K$ to order at least $3$. $L(\\rho_4,s)=\\zeta_{K_5}(s)/\\zeta(s)$ is holomorphic at the integers, on the real axis and for $|\\operatorname{Im}s|<14.13$.", "open_gap_tex": "The sufficient criterion (no common zero of $\\zeta$ and $\\zeta_{K_{12}}/\\zeta_{K_6}$) is not tested at any zero. For $m\\ge2$ the bound on the order of $\\zeta_K$ was derived by hand only.", "constants_exact": ["\\kappa=1-\\chi_3-\\chi_3'+\\chi_5", "2^{j+2}", "\\zeta_{K_{12}}(s)/\\zeta_{K_6}(s)", "14.13"], "scope_counterexample": "$\\rho_4+2^j\\kappa$ for (G). The cone of (Z) is not empty: $1+\\chi_3+\\chi_3'-\\rho_4$, $1+\\chi_3+\\chi_5-\\rho_4$ and its conjugate are genuine on every proper subgroup, so subgroup arguments alone cannot finish.", "next_target": "Certify non-vanishing of $\\zeta_{K_{12}}/\\zeta_{K_6}$ at the first zero of $\\zeta$ for an $A_5$ quintic of small conductor (§5, N4).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r1.md", "proof_commit": "0000000", "proof_span": {"start": 135, "end": 174, "sha256": "ef7999a037b4d18a8214fa35d5939a79eeead074ba21f27660c2ac731dfbb02d"}, "audit_path": "fable52_w21_epoch3_r1", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E2R3-005", "Artin L-functions of monomial characters are Hecke L-functions (cited)"], "kills": [{"target": "K4 of the epoch 3 baton: transfer of holomorphy from weight 2 to rho_4 by a congruence datum", "instance": "rho_4 + 2^j kappa, Euler factors of rho_4 mod 2^(j+2), pole of order 2^j at s = 1", "keeps": "the sufficient criterion: zeta and zeta_K12/zeta_K6 have no common zero", "drops": "Euler-factor congruences modulo any power of 2; p-adic L-values, Mazur-Tate elements and root numbers as carriers"}], "aliases": [["object", "rho_4"], ["object", "Theta"], ["object", "kappa"], ["statement", "Artin holomorphy for the A_5 quintic"], ["statement", "Dedekind conjecture for K_5"]]}
```

## 8. Baton status

Of the five open questions of the epoch 3 baton: K1 answered (Sections 2.1, 2.2); K2 answered, killed at t = -224 (Section 2.3); K3 answered, killed at p = 47 (Section 3.1); K4 answered by an obstruction and a sufficient criterion (Sections 3.2 to 3.4), open as a problem; K5 not touched and, to stay within 30 lines, not repeated in the new baton; it remains open as stated in the epoch 3 baton. The round 2 baton is Section 5 (30 lines).

## 9. Validation and hygiene

- Verifier: `python3 -B attacks/checks/fable52_w21_foundational_epoch3_r1_check.py` prints 52 of 52 checks passed, 10 of 10 mutations rejected, in 0.5 s (stages L 11, K 3, X 14, C 4, A 9, Z 11). `--json` adds the tables quoted here. SHA-256 of the verifier: `9206b99efd4adb82b99ae485ca22811315073158b6fabd2585bcf6464ebb48e6`.
- Everything in the verifier is integer or rational arithmetic. The canonical sigma is used only through its jet T + (a_1/2) T^2 at points with v_5(T) >= 2 and, for the offsets, through s = -c_6/(12 c_4) mod 5; in exploration this value agreed with the 5-integrality scan of sigma on seven curves. For E_-3 the constant C of the checkpoint is used as given there.
- Not run: `tools/land_result.py --preflight` (as instructed). Its privacy pattern and the whitespace rules were applied to the three deliverables by the build script; the inbox card was dry-run through `validate_wiki.entry` and the canonical Markdown check; the claim records were passed through `validate_record`.
- Files opened besides the inputs named at the top: my own procedure notes; the identifiers, not the text, of the registered claims; the build script, templates, claim source and two arithmetic libraries of my epoch 2 scratch (elliptic curve arithmetic with the sigma function, point counts in genus 2), reused as code; the tail of my epoch 2 round 3 report from its Section 6 on, for the format, which shows its bucket entries and completion record. Nothing from it is used as a premise beyond the baton.
- HEAD moved eleven times during the round: the landing of my epoch 2 round 3, a rollout audit, and checkpoints `CP-W1-004` to `CP-W1-009` and `CP-W2-001` to `CP-W2-004` of other seats; a merge by another agent was in progress in the working tree at one point. I did not touch any of it and, under the clean-epoch rule, opened none of these files, so overlap with them is not assessed. For the same reason no novelty sweep of the wiki or of earlier waves was made: the results are stated as results of this round, not as new relative to the repository.
- Exploration scripts are kept outside the repository in the agent scratch volume. Nothing was deleted.
- The card links only tracked files: three Lean statements, the checkpoint `CP-W1-003`, and my epoch 2 round 3 report, which is tracked at this HEAD. It names the three files of this round without linking them.

```yaml
completion_record:
  proved: "Theorem L [theorem|unchecked|class]: 5 h_5(R) on E_t as a sigma term plus component terms; first digit q(R) = 3 sum_{l|t} q_5(l)(k_l(R)-k_5(R))^2 for v_l(t) = 1; k_l(R) = -v_l(mu(R)). Corollary S [theorem|unchecked|class]: v_5(h_5) >= -1 - max_l v_5(v_l(t)), sharp at t = -224. Corollary F [theorem|unchecked|class]: 5 h_5((-1,n)) = 2 q_5(n^2-n+1) mod 5 on t = -(n^2-n+1). Theorem X [theorem|unchecked|class]: U_j(5m'R) = 1 + 5^(2j+2) m'^2 q(R) mod 5^(2j+3), independent of the offset. Proposition B [theorem|unchecked|class]: exact range of the second normalisation of CP-W1-003. Proposition G [obstruction|unchecked|class]: rho_4 + 2^j kappa has the Euler factors of rho_4 mod 2^(j+2) and a pole of order 2^j. Proposition Z [theorem|unchecked|class]: a pole of L(rho_4) at s_0 forces zeros of zeta and of zeta_K12/zeta_K6 there and order at least 3 for zeta_K."
  open_assumptions: "Mazur-Stein-Tate formula and Tate-curve local heights cited from memory; CP-W1-003 used as certified, only its hypotheses read; zero-free region of zeta, Stark, Foote-Wales and the p-adic Artin conjecture cited from memory; Theorem X restricted to v_l(t) = 1 and squarefree t^2-11t-1; no independent audit of anything."
  hunches: "U1 Theorem L is the level 5 shadow of the Mazur-Tate refined pairing and holds for order 7; U2 the second digit is a Fermat quotient of t/d plus second digits of log_5 l; U3 the mod 2 representation of C is a non-liftable weight 1 Katz form; U4 no further congruence for traces at order 3; U5 ord zeta_K >= 5m/2 for a pole of order m >= 2."
  refuted: "R1 5 h_5 integral on every E_t (t = -224, valuation -2); R2 rational trace at every Frobenius of order 3 (p = 47); R3 q equal to the linear cup product; R4 torsion visible in the prime factors of U_j (conductor 43 at 10P and 50P); R5 second normalisation of CP-W1-003 on a singular point (E_-3, Q = 2(R - 2P)); R6 barrier: no transfer to rho_4 by Euler factors mod 2^k or by data at integers; R7 my mutation on the calibration."
  do_not_redo: "No linear invariant of mu for q; no mod 3 reading of the defect; no calibration test through the torsion law; no CP-W1-003 on singular points; no transfer through 2-adic Euler factors or integer-point data. IF a point violates the digit formula under its hypotheses THEN Theorem L is false. IF q is non-zero on a curve with all q_5(l) = 0 THEN Theorem L is false. IF L(rho_4) has a pole where zeta_K12/zeta_K6 does not vanish THEN Proposition Z is false."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM - decides K1, K2, K3 of the epoch 3 baton by a theorem and two explicit kills, gives CP-W1-003 a torsion corollary and a boundary, and converts K4 into an obstruction at all 2-adic levels plus one certifiable sufficient criterion; no anchor moved."
  audit_needed: "Theorem L (the two cited formulas and the sign conventions), Theorem X against the proof of CP-W1-003, Proposition B, Proposition Z (c) for m >= 2."
  next_attack: "Round 2: the second digit of 5 h_5 through U_1 with calibrated offset (N1), the order 7 analogue of Theorem L (N2), and one non-vanishing test of zeta_K12/zeta_K6 at the first zero of zeta on a small A_5 quintic (N4)."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_w21_foundational_epoch3_r1.md 1ec2ceeb9a63760dadea53b6825c5539d98409da9b303f9936186a1289c947ef"
    verifier: "attacks/checks/fable52_w21_foundational_epoch3_r1_check.py 9206b99efd4adb82b99ae485ca22811315073158b6fabd2585bcf6464ebb48e6"
    inbox: "wiki/inbox/20261213-201500_fable52-w21_foundational-epoch3-r1_e301.md 9d1e17d4c74267fbf6e7ca470e3ca41b26e624bc3ffc1aa08a7d673995587bd6"
```
