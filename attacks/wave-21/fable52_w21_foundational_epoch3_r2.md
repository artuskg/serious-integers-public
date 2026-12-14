# Wave 21 permanent foundational discovery seat A — epoch 3, round 2 of 3

**Seat.** Fable 5.2 Bedrock, pure mathematics, continuing the epoch 3 baton. Date 2026-12-13. Repository HEAD when this report was frozen: `6b9819b9`.

**Inputs read.** The round 2 brief; my round 1 report `attacks/wave-21/fable52_w21_foundational_epoch3_r1.md` (tracked since `cd983fe9`) and its verifier, as the source of the statements to discharge and of code; the validator in `tools/claims.py`. No other report, no wiki page, no checkpoint file and no `private-archive` directory was opened; Section 9 lists what else was touched.

**Outputs.** This report, the verifier `attacks/checks/fable52_w21_foundational_epoch3_r2_check.py` (36 exact checks, of which 11 are boundary instances, 0.05 s, stdlib only; one optional floating-point mode that is not part of the default run) and one inbox card. No tracked file was edited and nothing was committed.

**Conventions.** As in round 1. E_t: y^2 + (1-t)xy - ty = x^3 - t x^2, P = (0,0) of order 5, t an integer not 0 or 3 modulo 5. For a rational point Q != O: x(Q) = A/d^2 in lowest terms, d = d_Q > 0, tau_Q = -x/y. "Non-singular at l" means that the reduction of Q modulo l is a non-singular point of the reduced cubic (O included). k_5(R), m', Q_0 = m'(R - k_5(R)P), k_l(R) as in round 1; kappa_l = m'(k_l(R) - k_5(R)) in Z/5 is the component of Q_0 at l. q_p(n) = (n^(p-1) - 1)/p mod p; log_p(l) = -p q_p(l) mod p^2. mu(R) = y^2 (y - tx)/(x - t)^2 has divisor 5(P) - 5(O). psi_n are the division polynomials with psi_2 = 2y + a_1 x + a_3. All theorem tags are `unchecked`: nothing here has had an independent audit.

## 0. Verdict

1. **C1 of round 1 is discharged for the cases the theorems use.** The first-digit theorem and the torsion law no longer quote a formula from memory. The height is defined through a pencil of sigma functions sigma_s, s in Z_5, each of which gives a quadratic function (Lemma D, Proposition Q), and the first two digits of 5 h_5(R) do not depend on s; the only thing used about the canonical height is that its parameter s is a 5-adic integer. The component term k(5-k)/10 is derived from three exact identities on E_t (Lemma C), and for a general component group Z/N from Tate's uniformisation and one theta identity (Proposition E), with exact instances at N = 5 and N = 25. What remains cited are named theorems, listed in Section 2.5.
2. **N1 is answered yes, and its kill test cannot fire.** The second digit of 5 h_5(R) is a function of the components (k_l(R)), k_5(R), m' and of u = tau_{Q_0}/d_{Q_0} modulo 25 (Theorem N). The reason is a new linear law: tau_{Q_0} = 5 (2t-1)^(-1) sum_{l | t} kappa_l q_5(l) modulo 25 (Theorem T), so the formal coordinate of Q_0 is itself determined by the components. Consequences: a rational point of E_t in the formal group at 5 and non-singular at the primes of t always has v_5(tau) >= 2; and the defect of round 1 satisfies U_j(5mR) = A_j^2 = 1 - 4 * 25^(j+1) m^2 X modulo 5^(2j+4) with X = 5 h_5(R) mod 25, for every offset. The calibrated offset first enters at 5^(2j+4), one digit later than round 1 said.
3. **N2: the law holds at order 7, but the constant is not a function of the level.** It is (1/2) a_l^2, where a_l is the component of the torsion point at l. At level 5 it is 3 at the primes of the numerator of t and 2 at the primes of the denominator (81 points in exploration); at level 7 it is 2 at l | d and 4 at l | d - 1 (7 points on 3 curves). The constant 3 of round 1 is the case a_l = 1.
4. **N3 is killed.** On t = m^3 - 2m^2 + 3m - 1 the point (m, m-1) is non-singular at every prime of t and 5 h_5 = 3 k_5^2 q_5(t) modulo 5; t = 17 and t = 89 are not norms from the Eisenstein integers. The norm n^2 - n + 1 of round 1 is the fibre equation at x = -1 and has nothing to do with the norm form of the defect.
5. **N4: tested, non-zero, not certified.** For the A_5 field of x^5 - x^4 + 2x^2 - 2x + 2 (discriminant 2^6 17^2) the function zeta_{K_12}/zeta_{K_6} has conductor 18496^2, explicit Euler factors at every prime and gamma factor Gamma_R(s)^2 Gamma_R(s+1)^4 (Proposition A, exact). A floating-point evaluation gives |L| = 0.8471, 0.8701, 0.3057 at the first three zeros of zeta, stable to 10^-6 under changes of the method parameters. If these values are right, L(rho_4, s) of this field is holomorphic for |Im s| < 30.42. This is evidence, not a certificate; Section 4.2 states exactly what a certificate needs.
6. **K5 of the brief was not attempted** (Section 4.3).

## 1. Guardrails

- The verifier runs in 0.05 s; every test is an instance that satisfies a statement non-trivially or a boundary instance on which a weaker statement fails. There is no mutation quota and no padding.
- Exploration: the exact scripts ran in under 6 s each, except one sweep that was not timed (its 40 s guard did not trigger). The floating-point evaluations of Section 4.2 used numpy through `uv run --offline` and took 1.6 s, 5 s and 8 s per zero, about twenty-five runs in total; they are not exact arithmetic and are reported as such.
- No `.ee/` call, no file removal, no commit, no edit of a tracked file, nothing under `private-prompt-archive/` or `private-response-archive/`, and `land_result.py --preflight` was not run. Scratch is outside the repository.
- The 41 Lean statements were not modified.

## 2. The two cited formulas, derived

### 2.1 Lemma D: the parallelogram law for denominators

Let E be an integral Weierstrass model over Q with the usual b_2, b_4, b_6, b_8.

**Lemma D.** `[theorem | unchecked | universal]` Let P, Q be rational points, P, Q != O, P != +-Q, x(P) = A_1/d_1^2, x(Q) = A_2/d_2^2. Assume: for every prime l at which P and Q are finite with the same x-coordinate modulo l, the reduction of P is non-singular. Then

    d_{P+Q} d_{P-Q} = |A_1 d_2^2 - A_2 d_1^2|.

If P is non-singular at every prime and 2P != O, then d_{2P} = d_P^4 |psi_2(P)|.

**Proof.** x(P+Q) and x(P-Q) are the roots of W^2 X^2 - G^ X + F^ with W = A_1 d_2^2 - A_2 d_1^2, G^ = d_1^4 d_2^4 G, F^ = d_1^4 d_2^4 F, where G = 2 x_1 x_2 (x_1 + x_2) + b_2 x_1 x_2 + b_4 (x_1 + x_2) + b_6 and F = x_1^2 x_2^2 - b_4 x_1 x_2 - b_6 (x_1 + x_2) - b_8 (the classical formulas for the sum and the product; checked on 39 pairs in exploration). If the triple (W^2, G^, F^) is primitive, Gauss's lemma gives W^2 X^2 - G^ X + F^ = +-(d_+^2 X - A_+)(d_-^2 X - A_-), so W^2 = d_+^2 d_-^2. Primitivity at a prime l: if l divides exactly one of d_1, d_2, then W is a unit; if l divides both, F^ = A_1^2 A_2^2 is a unit; if l divides neither and x_1, x_2 differ modulo l, W is a unit; if x_1 = x_2 = xi modulo l, then G(xi, xi) = psi_2^2 and F(xi, xi) = phi_2 = x^4 - b_4 x^2 - 2 b_6 x - b_8 at the reduction of P, and the duplication identity phi_2 = F_x^2 + a_1 F_x psi_2 - (a_2 + 2x) psi_2^2 on the curve, with F_x = 3x^2 + 2 a_2 x + a_4 - a_1 y, shows that both vanish only if psi_2 = F_x = 0, that is at a singular point. The duplication statement is the same argument for x(2P) = phi_2/psi_2^2. QED

**Corollary D.** If P is non-singular at every prime (then so are its multiples: the non-singular points of the reduction form a group and reduction is a homomorphism on them, standard), then d_{nP} = d_P^(n^2) |psi_n(P)| for every n with nP != O. Proof: e_n = d_{nP}/(d_P^(n^2) |psi_n(P)|) satisfies e_{n+1} e_{n-1} = e_n^2 by Lemma D for the pair (nP, P) and x(nP) - x(P) = -psi_{n+1} psi_{n-1}/psi_n^2; e_1 = e_2 = 1. The same holds at a single prime l for a point that is non-singular at l, with valuations at l.

**Tests (stage D).** Satisfied: E_-3, A = 5R, B = 10R with R = (-6,12), both non-singular at 3 and 41. Boundary: R = (-6,12) and R' = (3,3) are both singular at 3 with the same reduction, and the quotient |W|/(d_+ d_-) is 3.

### 2.2 Proposition Q: a pencil of quadratic functions, and two digits that do not see it

Let p >= 5 be a prime of good reduction, T = -x/y the parameter at O, z = T + (a_1/2) T^2 + ... the formal logarithm, sigma_0(z) the Weierstrass sigma function as a formal series (so -(log sigma_0)'' = x + b_2/12), and for s in Z_p

    sigma_s = sigma_0 exp(s z^2/2) = T + (a_1/2) T^2 + ((a_1^2 + a_2)/3 + s/2) T^3 + O(T^4).

Let E^0 be the group of rational points that lie in the formal group at p and are non-singular at every prime, and H_s(Q) = log_p(sigma_s(tau_Q)/d_Q) for Q in E^0, Q != O.

**Proposition Q.** `[theorem | unchecked | class]`

(a) sigma_s(tau) converges for tau in p Z_p, log(sigma_s(tau)/tau) = (a_1/2) tau modulo p^(2 v_p(tau)) Z_p, and the coefficients of T^2 and T^3 of sigma_s/T are p-integral.

(b) For every s in Z_p: H_s(nQ) = n^2 H_s(Q), and H_s(P+Q) + H_s(P-Q) = 2 H_s(P) + 2 H_s(Q) for P != +-Q. So h^(s) = H_s/p extends uniquely to a quadratic function on E(Q), by h^(s)(R) = h^(s)(nR)/n^2 for any n with nR in E^0.

(c) H_s(Q) - H_s'(Q) = (s - s') z(Q)^2/2. Hence p h^(s)(R) modulo p^2 does not depend on s whenever some multiple nR lies in E^0 with v_p(z(nR)) >= 1 + v_p(n). On E_t this holds for every R (n = 5m' times a number prime to 5, z(nR) = (n/m') z(Q_0)), so the first two digits of 5 h^(s)(R) are the same for all s in Z_5.

(d) The canonical p-adic height of Mazur and Tate is h^(s) for s = E_2(E, omega)/12, and this s is a p-adic integer at an ordinary prime p >= 5 (cited). No other property of the canonical sigma function is used in this report or in round 1.

**Proof.** (a) x(z) - z^(-2) has coefficients with denominators dividing factorials (integrality of the formal exponential, standard), so the coefficient of z^(m+2) in log(sigma_s(z)/z) has valuation at least -(m+2)/(p-1) - v_p((m+1)(m+2)); the coefficient of z^2 is (s - b_2/12)/2, and z = T + (a_1/2) T^2 + ... has coefficients with denominators dividing the index. For v_p(tau) >= 1 and p >= 5 every term other than (a_1/2) tau has valuation at least 2 v_p(tau). (b) The identities sigma_0(u+v) sigma_0(u-v) = -sigma_0(u)^2 sigma_0(v)^2 (x(u) - x(v)) and sigma_0(nz) = +-sigma_0(z)^(n^2) psi_n(z) are the classical ones and hold formally; the factor exp(s z^2/2) respects both, because (u+v)^2 + (u-v)^2 = 2u^2 + 2v^2. Lemma D and Corollary D give the same two relations for the denominators, up to sign, and log_p kills signs. (c) is the definition. (d) is cited. QED

**Tests (stage D).** On E_-3 with Q = 10(-6,12), v_5(tau_Q) = 2: H_s(2Q) = 4 H_s(Q) modulo 5^6 for s = 0 and for s = 1, with sigma_s truncated after T^3; H_0(Q) and H_1(Q) agree modulo 5^4 and differ modulo 5^5. Boundary: with the coefficient a_1/2 of T^2 replaced by 0 the relation fails modulo 5^3. A change of the T^3 coefficient is a change of s and cannot be detected by quadraticity; that is the content of (b).

### 2.3 Lemma C: the component term at a prime of t, from three identities

On E_t let S be any point, S + P its translate.

**Identities.** `[theorem | unchecked | universal]`

    (A1)  S + P = ( t y/x^2 ,  t^2 (x^2 - y)/x^3 ),         x(S + 2P) = t x (x^2 - y)/y^2,
    (F2)  mu(S + P) x(S)^5 = -t^4 mu(S),
    (F3)  mu(S) mu(-S) = -x(S)^5,
    (F1)  psi_5(S + P) mu(-S)^5 = t^10 psi_5(S).

Proof. (A1) is the addition law with the line through (0,0). In (F2), (F3), (F1) both sides have the same divisor (mu: 5(P) - 5(O); x: (P) + (-P) - 2(O); psi_5: the points of order 5 minus 24(O)), so they agree up to a constant in Q(t); the constants -t^4 and -1 follow from mu = -T^(-5)(1 + (2t-1) T + O(T^2)) at O, and the constant of (F1) is -t psi_5'(0)/5, a polynomial in t of degree at most 23. Stage D verifies all four identities exactly at 195 points with 195 distinct values of t, which fixes that polynomial as t^10. QED

**Lemma C.** `[theorem | unchecked | class]` Let l be a prime with v_l(t) = 1, S a rational point of E_t that is non-singular at l, and delta = v_l(d_S). Then for k = 1, 2, 3, 4:

(a) S + kP is singular at l, with v_l(x(S + kP)) = 1 + delta, 1, 1, 1 + delta;

(b) v_l(mu(S + kP)) = 4 + 5 delta, 3, 2, 1, and v_l(mu(S)) = -5 delta; in particular v_l(mu(R)) = -k_l(R) modulo 5 (Lemma M of round 1 at the primes of t);

(c) v_l(d^25 psi_5)(S + kP) - v_l(d_{5S}) = 5k(5-k)/2 = 10, 15, 15, 10.

**Proof.** Modulo l the curve is y(y + x) = x^3 with its node at (0,0). A finite point with x = 0 has y = 0, so a finite non-singular point has x, y, x + y and x^2 - y units (x^2 = y would give x^4 = 0). (a) follows from (A1), applied to S and to -S, with x = A/d^2, y = B/d^3 when delta > 0. (b): v_l(mu(S)) = -5 delta from the definition; (F2) gives v_l(mu(S + (j+1)P)) = 4 + v_l(mu(S + jP)) - 5 v_l(x(S + jP)), and (F3) then gives v_l(mu(-(S + jP))) = -5 delta, 1, 2, 3 for j = 0, 1, 2, 3. (c): 5(S + kP) = 5S, and v_l(d_S^25 psi_5(S)) = v_l(d_{5S}) by Corollary D at l. By (F1), v_l(psi_5(S + (j+1)P)) = v_l(psi_5(S + jP)) + 10 - 5 v_l(mu(-(S + jP))), and d_{S+kP} is a unit at l; summing, the exponent is 10k - 5(0 + 1 + ... + (k-1)) = 5k(5-k)/2, the terms in delta cancelling. QED

The class k_l(R) is unique by (a). That every rational point is of the form S + kP is the statement that the component group of a split curve of type I_5 is Z/5 (Kodaira, Neron; cited as a theorem, not as a formula); in every test the class was found by search.

**Tests (stage D).** On E_22 the components 1, 2, 3 at the prime 2 and 4, 0 at the prime 11 give the exponents 10, 15, 15, 10, 0 and v(mu) = -k modulo 5; the exact valuations of (a) and (b) are checked for delta = 0 at the prime 11 and delta = 2 at the prime 2.

### 2.4 Proposition E: any component group, through the Tate curve

**Proposition E.** `[theorem | unchecked | class]` Let l be a prime of split multiplicative reduction of a minimal model, N = v_l(Delta), and for a point Q of E(Q_l) let r(Q) in Z/N be its component and c(Q) = r(N - r)/(2N) with 0 <= r < N. Then for every n >= 1 with nQ != O

    v_l( d_Q^(n^2) psi_n(Q) ) - v_l( d_{nQ} ) = n^2 c(Q) - c(nQ),

and min(v_l(psi_2(Q)), N/2) = min(r, N - r).

**Proof.** By Tate's theorem (cited) E(Q_l) = Q_l^*/q^Z with v(q) = N and x = X(u) up to an integral unimodular change of coordinates, the component being v(u) mod N. Put th(u) = (1 - u) prod_{n>=1} (1 - q^n u)(1 - q^n/u). Then th(qu) = -u^(-1) th(u), and

    X(u) - X(w) = -w th(uw) th(u/w) / (th(u)^2 th(w)^2) * prod_{n>=1} (1 - q^n)^4

(classical; verified exactly modulo q^4 in stage D). Define lam(u) = v(th(u)) + v(u)^2/(2N) - v(u)/2. It is invariant under u -> qu and u -> 1/u; on the identity component it equals v(1 - u) = v_l(d_Q), and on the component r != 0 it equals -r(N-r)/(2N), because for 0 < v(u) < N every factor of th(u) is a unit. So lam = v_l(d) - c. The identity gives lam(uw) + lam(u/w) = 2 lam(u) + 2 lam(w) + v(X(u) - X(w)), the terms in v(w) cancelling, and its limit w -> u gives psi_2 = u X'(u) = u th(u^2)/th(u)^4 times a unit, hence lam(u^2) = 4 lam(u) + v(psi_2) and the statement about psi_2. The induction of Corollary D now gives lam(nQ) = n^2 lam(Q) + v_l(psi_n(Q)). QED

For N = 5 and n = 5 this is Lemma C (c) again, by a different route. **Tests (stage D).** t = -224, R = (16,16), N = 25 at the prime 2: R lies on the component 4, the exponent for n = 25 is 625 c(4) = 1050 and 25R is non-singular; for n = 5 the point 5R is still singular, on the component 20, and the exponent is 25 c(4) - c(20) = 40. Boundary: the value 250 that the formula for N = 5 would give is not the exponent.

### 2.5 What the round 1 theorems rest on now

- **The identity of Theorem L** for v_l(t) = 1 and t^2 - 11t - 1 squarefree: 5Q_0 lies in E^0, sigma_s(5z) = +-sigma_s(z)^25 psi_5, and Lemma C (c) give 5 h^(s)(Q_0) = log_5(sigma_s(tau_{Q_0})/d_{Q_0}) + sum_l (kappa_l(5 - kappa_l)/10) log_5(l) for every s in Z_5. The first term is in 5 Z_5 by Proposition Q (a). So the first digit q(R) = 3 sum q_5(l)(k_l - k_5)^2 is proved for every member of the pencil, and for the canonical height by Proposition Q (d).
- **General exponents** (Corollary S of round 1, the instance t = -224, primes of t^2 - 11t - 1 with exponent above 1): the same with Proposition E in place of Lemma C.
- **Cited theorems that remain:** the p-integrality of E_2/12 at ordinary primes and the definition of the canonical height (Mazur, Tate; Katz); the two classical identities of the Weierstrass sigma function; the group structure of the non-singular locus and of its reduction map; the component group of type I_5 (Kodaira, Neron); for N > 5 or a torsion point not on the component 1, Tate's uniformisation. The constant 1/p in h = (1/p) log(sigma/d) is the normalisation fixed by the baton, not a claim.
- **Theorem X** of round 1 was proved through CP-W1-003. Section 3.3 below proves a sharper statement directly from the expansion of x in T, without the checkpoint.

## 3. Second digit, cusps, sections

### 3.1 Theorem T: the formal coordinate of Q_0 is determined by the components

**Theorem T.** `[theorem | unchecked | class]` Let v_l(t) = 1 for every prime l of t. For every rational point R of E_t,

    tau_{Q_0} = 5 (2t - 1)^(-1) sum_{l | t} kappa_l q_5(l)    modulo 25,        kappa_l = m'(k_l(R) - k_5(R)).

**Proof.** At O one has w = -1/y = T^3 (1 + a_1 T + ...), so mu = -(1 + tT)/(w (T - tw)^2) = -T^(-5) (1 + (2t - 1) T + O(T^2)) with coefficients in Z[t]. For the point Q_0 of the formal group this gives log_5 mu(Q_0) = (2t - 1) tau_{Q_0} modulo 25, since log_5(tau^(-5)) and the terms of order tau^2 lie in 25 Z_5. On the other hand mu(Q_0) is a rational number, so log_5 mu(Q_0) = sum over primes p != 5 of v_p(mu(Q_0)) log_5(p). At l | t, v_l(mu(Q_0)) = -kappa_l modulo 5 by Lemma C (b) and log_5(l) = -5 q_5(l) modulo 25. At a prime p not dividing 5t the valuation is divisible by 5: mu has divisor 5(P) - 5(O) and the reductions of P and O are non-singular (for a prime of t^2 - 11t - 1 with exponent above 1 this is Lemma M of round 1). QED

2t - 1 is a unit at 5 exactly because t is not 3 modulo 5.

**Corollaries.**

(i) v_5(tau_{Q_0}) = 1 if and only if sum_l kappa_l q_5(l) is not 0 modulo 5.

(ii) A rational point of E_t that lies in the formal group at 5 and is non-singular at every prime of t has v_5(tau) >= 2. In particular E^0 is contained in the second layer of the formal group, and every point that satisfies the hypotheses of CP-W1-003 on such a curve (in the formal group at 5 and, by Proposition B of round 1, non-singular at the primes of t) has v_5(d_0) >= 2.

(iii) If l^4 = 1 modulo 25 for every l | t (t = -43, -601, 257), then Q_0 lies in the second layer for every rational point R.

(iv) lin(R) = sum_l kappa_l q_5(l) is the linear companion of the quadratic digit m'^2 q(R) = 3 sum_l kappa_l^2 q_5(l): it is the sum of the local invariants at l | t of the cup product of mu(R - k_5(R)P) with the first cyclotomic layer, and Theorem T says that this sum is (2t - 1) tau_{Q_0}/5, so the invariant at 5 is its negative. For t = +-l prime with q_5(l) != 0: m'^2 q(R) = 3 (2t-1)^2 (tau_{Q_0}/5)^2 / q_5(l).

**Tests (stage N).** Six points on t = -31, 22, -3, 17, -14, -43; the value is non-zero on four of them. For all six, |mu(Q_0)| prod_l l^(kappa_l) is the fifth power of a rational number, which is the product formula step in exact form. Boundaries: on t = -43 the component is non-zero and v_5(tau_{Q_0}) = 2; the formula with k_l in place of k_l - k_5 fails on E_-31 at (-1, 6). Exploration: 57 points on all admissible squarefree |t| <= 70 and four further curves, no failure, 51 with non-zero value.

### 3.2 Theorem N: the second digit

**Theorem N.** `[theorem | unchecked | class]` Let v_l(t) = 1 for all l | t and t^2 - 11t - 1 be squarefree. For R in E_t(Q) put u = tau_{Q_0}/d_{Q_0}, a 5-adic unit. Then

    m'^2 * 5 h_5(R) = log_5(u) + ((1 - t)/2) tau_{Q_0} + sum_{l | t} (kappa_l (5 - kappa_l)/10) log_5(l)     modulo 25,

with kappa_l in {0,...,4} and tau_{Q_0} modulo 25 given by Theorem T. So 5 h_5(R) modulo 25 is a function of (k_l(R))_l, k_5(R), m' and u modulo 25; the curve enters through t modulo 5 and log_5(l) modulo 125.

**Proof.** Section 2.5 with log(sigma_s(tau)/tau) = (a_1/2) tau modulo 25 and a_1 = 1 - t. QED

**Answer to N1.** Yes. The datum that could have broken it is d_{Q_0} modulo 25 (equivalently tau_{Q_0} modulo 25), which enters through the term ((1-t)/2) tau and is not a function of u; Theorem T shows that it is a function of the components. So two points of one curve with equal (k_l), k_5, m' and u modulo 25 have equal second digits, and the kill test of the baton cannot fire. Searches before Theorem T was found gave no pair with equal data at all on rank 1 curves, for the same reason. If t = 1 modulo 5 the term vanishes.

**Tests (stage N).** The formula equals the value from the definition at 10R, modulo 25, on five points (digits 18, 3, 17, 17, 11). Boundaries: without the term ((1-t)/2) tau the digit is wrong on E_-31 (t = 4 mod 5) and still right on E_-14 (t = 1 mod 5); with -5 q_5(l) in place of log_5(l) modulo 125 it is wrong on E_-3. Exploration: 240 points on E_22 and 20 to 60 on four further curves, compared with the direct value on the first 40 each, no failure.

### 3.3 Two digits of the fifth-power defect

**Corollary X2.** `[theorem | unchecked | class]` In the setting of Theorem N let m be a positive integer with m(R - k_5(R)P) in the formal group (m = 2 always works), Q = 5mR, P_j = 5^j Q = (A_j/d_j^2, .), and U_j = a^2 + ab + b^2 with a = d_j^2, b = A_j + u a for an arbitrary integer offset u. Then for every j >= 0

    U_j = A_j^2 = 1 - 4 * 25^(j+1) m^2 X    modulo 5^(2j+4),        X = 5 h_5(R) mod 25.

**Proof.** v_5(d_j) >= j + 2, so U_j - A_j^2 = (2u+1) A_j d_j^2 + (u^2+u+1) d_j^4 is divisible by 5^(2j+4). From x = T^(-2) - a_1 T^(-1) - a_2 - ... one gets A_j^2 = (d_j/tau_j)^4 (1 - 2 a_1 tau_j + O(tau_j^2)), so log_5(A_j^2) = -4 (log_5(tau_j/d_j) + (a_1/2) tau_j) modulo 5^(2j+4), which is -4 H_s(P_j) = -4 * 25^(j+1) m^2 * 5 h_5(R) modulo 5^(2j+4) by Proposition Q. QED

This contains Theorem X of round 1 (reduce modulo 5^(2j+3); -4 = 1 modulo 5) and does not use CP-W1-003. **Correction to round 1.** Its record said that the calibrated offset first matters one digit deeper than 5^(2j+3). It does not: the digit at 5^(2j+3) is also free of the offset, and the offset enters at 5^(2j+4) when v_5(d_j) = j + 2. By Corollary (ii) of Theorem T no admissible point on these curves has smaller v_5(d_0), so on E_t the calibration of the checkpoint never acts earlier. **Tests (stage N).** E_-3, Q = 10(-6,12), X = 17: U_0 = 76 = 1 - 400 * 17 modulo 625 for the offsets 0, 1, 66; boundary: modulo 5^5 the offsets 0 and 1 give 1326 and 76.

### 3.4 Theorem W: the weight of a prime is the component of the torsion point

**Theorem W.** `[theorem | unchecked | class]`

(a) Level 5, rational parameter. Let t = a/b in lowest terms with 5 not dividing ab, a/b not 3 modulo 5, v_l(ab) = 1 for every prime l of ab, and a^2 - 11ab - b^2 squarefree. On the model y^2 + (b-a)xy - a b^2 y = x^3 - ab x^2 with P = (0,0) (discriminant a^5 b^5 (a^2 - 11ab - b^2)):

    5 h_5(R) = 3 sum_{l | a} q_5(l)(k_l(R) - k_5(R))^2 + 2 sum_{l | b} q_5(l)(k_l(R) - k_5(R))^2     modulo 5.

(b) Order 7. Let d be an integer, d = 2, 3, 4 or 6 modulo 7, v_l(d(d-1)) = 1 for every prime l of d(d-1), and d^3 - 8d^2 + 5d + 1 squarefree. On y^2 + (1+d-d^2)xy + (d^2-d^3)y = x^3 + (d^2-d^3)x^2 with P = (0,0) of order 7 (discriminant d^7 (d-1)^7 (d^3 - 8d^2 + 5d + 1), 7 points modulo 7), let k_7(R) be the class with R - k_7(R)P in the formal group at 7. Then 7 h_7(R) is a 7-adic integer and

    7 h_7(R) = 2 sum_{l | d} q_7(l)(k_l(R) - k_7(R))^2 + 4 sum_{l | d-1} q_7(l)(k_l(R) - k_7(R))^2     modulo 7.

(c) In both cases the weight of l is (1/2) a_l^2 modulo p, where a_l = min(v_l(a_3), (p-1)/2) is the component of P at l: a_l = 1, 2 at l | a, l | b, and a_l = 2, 1 at l | d, l | d - 1.

**Proof.** The proof of Section 2.5 works for any prime p >= 5 of good ordinary reduction and any torsion point of order p that generates the p-part of E(F_p) and the component groups: p h_p(R) = log_p(sigma(tau_{Q_0})/d_{Q_0}) + sum_l c(Q_0) log_p(l) with c from Proposition E. The component of Q_0 at l is a_l m'(k_l - k_p), and c log_p(l) = (kappa(p - kappa)/(2p))(-p q_p(l)) = kappa^2 q_p(l)/2 modulo p. The component of P is read off from psi_2(P) = a_3 by Proposition E: a_3 = -a b^2, respectively d^2 (1 - d). The models are minimal and split multiplicative at the primes in question (c_4 is a unit there and the reduction is y(y + x) = x^3 or y(y - ax) = x^3). QED

**Answer to N2.** The law of round 1 persists at order 7 and for both cusps of level 5, with the same proof. The number 3 is not a constant of the level: it is 1/2 modulo 5 times the square of the component of P, which is 1 for the primes of an integral t. The uniform statement is: the first digit of p h_p is one half of the self-pairing of the component class of Q_0 under r -> r^2/N on each component group, weighted by the Fermat quotient q_p(l), which is minus the value of the first cyclotomic layer at Frobenius of l. This has the shape of the tame local terms of a refined height pairing; I did not compare it with the text of Mazur and Tate, so the identification stays a hunch (Section 6.3). The third cusp of level 7 (primes of the denominator of d, a_l = 3, predicted weight 1) was not tested.

**Tests (stage L).** Order 7: d = -10, R = (-450, 2500) and d = -38, R = (-156, 4680): the direct values 5 and 4 equal the weighted sums; boundary: with a_l = 1 everywhere the sums are 1 and 6. Level 5: t = -29/3, R = (-231, 5808) and t = -23/6, R = (-112, 2548): direct 3 and 0; boundary: with the constant 3 at both cusps the sums are 2 and 3. Exploration: 7 points on 3 curves at order 7 (all |d| <= 160 with a point found), the unweighted sum fails on 6; 81 points at level 5 with 2 <= b <= 13, the constant 3 fails on 63.

### 3.5 N3 killed: the argument of the family law is t, not a norm

**Corollary F2.** `[theorem | unchecked | class]` If R in E_t(Q) is non-singular at every prime of t (any exponents, under the hypothesis of Corollary F of round 1 on t^2 - 11t - 1), then 5 h_5(R) = 3 k_5(R)^2 q_5(t) modulo 5. This is the proof of Corollary F of round 1, which used nothing else.

**Kill.** `[counterexample | refuted | instance]` Every pair (x, y) lies on E_t for exactly one t = (y^2 + xy - x^3)/(xy + y - x^2). The denominator is -1 for x = -1 (the family of round 1, t = -(y^2 - y + 1)) and for y = x - 1, which gives the section R_m = (m, m - 1) on t = m^3 - 2m^2 + 3m - 1. Since t = -1 modulo m, R_m is non-singular at every prime of t, and 5 h_5(R_m) = 3 k_5^2 q_5(m^3 - 2m^2 + 3m - 1) modulo 5. At m = 3 and m = 5: t = 17 and t = 89, both 2 modulo 3 and so not of the form a^2 - ab + b^2, with digits 2 and 4 (stage L; ten values of m in exploration). The Eisenstein norm in the family of round 1 is the equation of the fibre at x = -1. It is unrelated to the norm form U = a^2 + ab + b^2 of the defect, which is an identity for (c^5 - a^5 - b^5)/(5abc).

## 4. Wall 2

### 4.1 Proposition A: an explicit instance of the criterion

Let f = x^5 - x^4 + 2x^2 - 2x + 2, K_5 = Q[x]/f, K its Galois closure, and eps the quadratic character of K_6 that cuts out K_12, so that L(s, eps) = zeta_{K_12}(s)/zeta_{K_6}(s) = L(s, chi_3) L(s, chi_3').

**Proposition A.** `[theorem | unchecked | instance]`

(a) disc(f) = 18496 = 2^6 17^2 is a square and is the discriminant of K_5; the Galois group is A_5; f has one real root, so complex conjugation is an involution.

(b) At 17: f = (x - 15)^3 g modulo 17 with g an irreducible quadratic, and f(15) is not divisible by 289. Inertia is cyclic of order 3, the decomposition group is S_3, Frobenius acts by -1 on the line fixed by inertia in chi_3 and in chi_3'. Euler factor of L(s, eps): (1 + 17^(-s))^(-2); conductor exponent 2 + 2.

(c) At 2: f = x^4 (x + 1) modulo 2 and the Newton polygon at 0 is one segment of slope -1/4, so e = 4; inertia contains the Klein four-group, the decomposition group lies in A_4, chi_3 and chi_3' have no inertia invariants. Euler factor 1; conductor exponent 6 + 6, each equal to that of rho_4, which is v_2(disc K_5) = 6.

(d) At an unramified prime p the Euler factor is determined by the number of roots of f modulo p: 5 roots (1 - X)^(-6); 1 root ((1 - X)^2 (1 + X)^4)^(-1); 2 roots (1 - X^3)^(-2); no root ((1 - X)(1 - X^5))^(-1), with X = p^(-s).

(e) L(s, eps) is entire of degree 6, self-dual, with conductor 18496^2 = 342102016 and gamma factor Gamma_R(s)^2 Gamma_R(s+1)^4. By Proposition Z of round 1, L(s, rho_4) = zeta_{K_5}(s)/zeta(s) has no pole at a zero rho of zeta with L(rho, eps) != 0.

**Proof.** (a) The discriminant is computed exactly. The polynomial is Eisenstein-like at both ramified primes (see (b), (c)), so the index of Z[x]/f is prime to 2 and 17. Root counts 0 and 2 occur modulo primes; since the group is even, they are a 5-cycle and a 3-cycle, and a transitive subgroup of A_5 of order divisible by 15 is A_5. Sturm's chain gives one real root. (b) Tame inertia of order 3, generated by a 3-cycle; its normaliser in A_5 is S_3, and the remaining two roots form one prime of degree 2, so Frobenius is an involution of S_3. chi_3 restricted to S_3 is the sign plus the two-dimensional character, and the inertia invariants are the sign. (c) 4 divides e, and a subgroup of A_5 of order divisible by 4 with a normal Sylow 2-subgroup is the four-group or A_4; rho_4 restricted to A_4 is 1 plus the restriction of chi_3, so the conductor exponents agree. (d) The eigenvalues of chi_3 and chi_3' on the four classes. (e) follows; the gamma factor from the eigenvalues 1, -1, -1 of complex conjugation in chi_3. QED

**Tests (stage W).** The discriminant, the root counts for p < 200, the triple root at 17 and f(15) modulo 289, the Newton polygon at 2, the Sturm count, and the first Dirichlet coefficients 1, 1, 1, 1, 1, 0, 1, 1, -2, 1, 1, 1, 1 at n = 1, 3, ..., 25.

### 4.2 The value at the first three zeros of zeta: evidence, and what a certificate needs

`[conjecture | unchecked | finite_test]` Floating-point evaluation of L(1/2 + i gamma, eps) by a smoothed approximate functional equation: Lambda(s) = I(s) + W I(1 - s) with I(s) = (1/2 pi i) integral over Re w = c of Lambda(s + w) g(w) dw/w, g(w) = exp(-i theta w + (0.12 w)^2), the integral by the trapezoidal rule with step 0.25 and the Dirichlet series truncated at X.

| zero of zeta | X | L(1/2 + i gamma, eps) | modulus | change under theta -> theta - 0.4 |
|---|---|---|---|---|
| gamma_1 = 14.134725 | 3 * 10^6 | 0.8094886 + 0.2497544 i | 0.84714 | 1 * 10^-8 |
| gamma_2 = 21.022040 | 9 * 10^6 | -0.7523501 + 0.4371700 i | 0.87014 | 1 * 10^-8 |
| gamma_3 = 25.010858 | 14 * 10^6 | 0.0787027 + 0.2954232 i | 0.30573 | 4 * 10^-7 |

Consistency observed: the same values to 10^-7 for X = 8 * 10^6 at gamma_1 and for c = 1 and c = 1.5 (to 4 * 10^-6 at c = 1.5); with root number W = -1 the two values of theta differ by more than 500, so W = +1; the Dirichlet series and the Euler product over p < 20000 agree to 11 digits at s = 3. The nearest zero of L(s, eps) to gamma_1 is about 0.1 away (|L| = 0.019 at gamma_1 + 0.10). The numbers are reproduced by the optional mode of the verifier, `--l-value [X theta c height]`, which needs numpy.

**If these values are correct to within 0.3**, then L(s, rho_4) for this field has no pole at the first three zeros of zeta, and with round 1 it is holomorphic for |Im s| < 30.42 (the fourth zero of zeta, cited).

**What stands between this and a certificate.** Nothing arithmetic: Proposition A fixes every input except the root number. (1) The statement is an inequality at a transcendental point, so it needs ball arithmetic, not exact arithmetic; about 10^6 non-zero terms and 300 quadrature nodes at gamma_1, growing like gamma^3. (2) Three error terms need proved bounds: the tail n > X (with |a_n| at most the 6-fold divisor function), the aliasing of the trapezoidal rule, and the truncation of the integral. (3) The root number must be proved to be +1, or both signs must be enclosed. (4) The zero of zeta must be enclosed and L(s, eps) bounded on that enclosure. The margin is 0.3 or more against an observed instability of 10^-6, so the obstruction is bookkeeping, not precision. It cannot be done inside a 5 second exact verifier.

### 4.3 K5 of the brief

Not attempted. The brief's optional item speaks of a three-point subadditivity gap under a two-error or carry preorder; these objects are not defined in the baton I work from, and I did not open other seats' files to reconstruct them. The K5 of the epoch 3 baton (cyclic quintic fields and 5-torsion of class groups) is also untouched.

## 5. Round 3 baton

```text
OBJECTS
 E_t: y^2+(1-t)xy-ty = x^3-t x^2, P=(0,0) of order 5; t = a/b, 5 not | ab, t != 3 mod 5; model a1 = b-a, a2 = -ab, a3 = -ab^2.
 k_5(R): R - k_5 P has order m' prime to 5 mod 5; Q0 = m'(R - k_5 P); k_l(R): R - k_l P non-singular at l; kappa_l = m'(k_l - k_5).
 tau = -x/y, d = sqrt(denominator of x); mu = y^2(y-tx)/(x-t)^2 = -T^-5 (1 + (2t-1)T + ...); q_p(n) = (n^(p-1)-1)/p mod p.
 sigma_s = T + (a1/2)T^2 + ((a1^2+a2)/3 + s/2)T^3 + ..., s in Z_5; H_s = log_5(sigma_s(tau)/d) on points formal at 5, non-singular.
 E_d (order 7): y^2+(1+d-d^2)xy+(d^2-d^3)y = x^3+(d^2-d^3)x^2.   f = x^5-x^4+2x^2-2x+2 (A_5, disc 2^6 17^2), eps: K_12/K_6.
PROVED (single lineage, exact tests; cited: s_can in Z_p, classical sigma identities, Kodaira-Neron, Tate uniformisation)
 1. d(P+Q) d(P-Q) = |A1 d2^2 - A2 d1^2| if no prime has P = +-Q singular mod l; d(nP) = d^(n^2)|psi_n(P)| on non-singular P.
 2. Every H_s is quadratic; H_s - H_s' = (s-s') z^2/2; the first two digits of 5h_5(R) on E_t are the same for all s in Z_5.
 3. v_l(t)=1, S non-singular: v_l(mu(S+kP)) = -k mod 5; exponent v_l(d^25 psi_5)(S+kP) - v_l(d(5S)) = 5k(5-k)/2.
    Any N: exponent for n is n^2 c(Q) - c(nQ), c = r(N-r)/(2N).  (t=-224, (16,16), N=25, r=4: 1050 at n=25, 40 at n=5.)
 4. tau(Q0) = 5 (2t-1)^-1 sum_{l|t} kappa_l q_5(l) mod 25.  So formal + non-singular at l | t forces v_5(tau) >= 2.
 5. m'^2 5h_5(R) = log_5(tau/d) + ((1-t)/2) tau + sum_l (kappa_l(5-kappa_l)/10) log_5 l mod 25, tau, d at Q0, tau by item 4.
 6. Q = 5mR: U_j = A_j^2 = 1 - 4*25^(j+1) m^2 (5h_5(R) mod 25) mod 5^(2j+4), any offset; the offset enters at 5^(2j+4).
 7. First digit of p h_p = sum_l (1/2) a_l^2 q_p(l)(k_l-k_p)^2, a_l = component of P = min(v_l(a3), (p-1)/2):
    level 5: weight 3 at l | a, 2 at l | b;  order 7: 2 at l | d, 4 at l | d-1  (-10, (-450,2500); -38, (-156,4680)).
 8. R non-singular at all l | t: 5h_5(R) = 3 k_5^2 q_5(t) mod 5; (m, m-1) on t = m^3-2m^2+3m-1 (t = 17, 89: not norms).
 9. L(s,eps) = zeta_K12/zeta_K6 for f: conductor 18496^2, gamma Gamma_R(s)^2 Gamma_R(s+1)^4, Euler factor by the number
    of roots of f mod p: 5: (1-X)^-6; 1: ((1-X)^2(1+X)^4)^-1; 2: (1-X^3)^-2; 0: ((1-X)(1-X^5))^-1; at 2: 1; at 17: (1+X)^-2.
NUMERIC (floating point, uncertified)   |L(1/2+i g, eps)| = 0.84714, 0.87014, 0.30573 at g = 14.1347, 21.0220, 25.0109; W = +1.
EXACT BARRIERS
 B10. Quadraticity cannot detect s: every sigma_s works.  B11. No pair of points with equal (k_l, k_5, m', tau/d mod 25)
 and different second digit exists (item 4).  B12. The value of L(s,eps) at a zero of zeta is not an exact-arithmetic
 statement; a certificate needs ball arithmetic with proved tails.
OPEN KILL QUESTIONS
 M1. Third digit: 5h_5(R) mod 125 depends on s mod 5 and on tau(Q0) mod 125. Is tau(Q0) mod 125 still a function of the
     components and of log_5 l mod 125?  Kill: two points with equal kappa_l and different tau(Q0) mod 125.
 M2. Order 7: weight 1 at the third cusp (l | denominator of d, a_l = 3)?  A linear law (item 4) for divisor 7(P) - 7(O)?
 M3. Ball-arithmetic certificate of item 9 at g = 14.1347, including a proof of W = +1.
```

## 6. Epistemic buckets

### 6.1 LOAD-BEARING PROVED

Each entry carries `[logical_type | verification_status | validity_scope]`. Nothing here has had an independent audit.

- **L1** `[theorem | unchecked | universal]` Lemma D and Corollary D: the parallelogram law for denominators (Section 2.1). Elementary. Stage D: one satisfied instance, one boundary instance.
- **L2** `[theorem | unchecked | class]` Proposition Q: the pencil of quadratic functions and the independence of the first two digits from s (Section 2.2). Uses the two classical sigma identities and the integrality of the formal exponential. Stage D: quadraticity for two values of s, the difference at 5^4, one boundary.
- **L3** `[theorem | unchecked | class]` Identities (A1), (F1), (F2), (F3) and Lemma C (Section 2.3). The constants are fixed by exact evaluation above the degree bound. Stage D.
- **L4** `[theorem | unchecked | class]` Proposition E (Section 2.4), given Tate's uniformisation. Stage D: the theta identity modulo q^4, exponents 1050 and 40 at N = 25.
- **L5** `[theorem | unchecked | class]` Theorem T and its corollaries (Section 3.1). Stage N: six points, the fifth-power form of the product formula, two boundaries.
- **L6** `[theorem | unchecked | class]` Theorem N (Section 3.2). Stage N: five points against the definition, two boundaries.
- **L7** `[theorem | unchecked | class]` Corollary X2 (Section 3.3), independent of CP-W1-003. Stage N: one point, three offsets, one boundary.
- **L8** `[theorem | unchecked | class]` Theorem W (Section 3.4). Stage L: two points per case, two boundaries.
- **L9** `[theorem | unchecked | class]` Corollary F2 with the section (m, m-1) (Section 3.5). Stage L.
- **L10** `[theorem | unchecked | instance]` Proposition A (Section 4.1): the arithmetic of L(s, eps) for one A_5 field. Stage W.

### 6.2 CONDITIONAL / PARTIAL / NUMERIC

- **C1** `CONDITIONAL` Everything about the canonical height uses Proposition Q (d): its parameter s is a 5-adic integer (7-adic in Theorem W (b)). Cited, not derived. For every other member of the pencil the statements are proved without it.
- **C2** `CONDITIONAL` Existence of the class k_l(R) uses the component group of type I_5 or I_7; Proposition E, Theorem W and the cases with N > 5 use Tate's uniformisation; Proposition A (e) uses Proposition Z of round 1 and the holomorphy of Hecke L-functions. All cited as theorems.
- **C3** `NUMERIC` The three values of L(1/2 + i gamma, eps) in Section 4.2 are floating point. The conditional statement "holomorphic for |Im s| < 30.42" depends on them and on the cited heights of the zeros of zeta. The root number +1 is observed, not proved.
- **C4** `PARTIAL` Theorem T is proved for v_l(t) = 1. For primes of t^2 - 11t - 1 with exponent above 1 it relies on Lemma M of round 1, whose proof there is by Kummer theory and was not redone here; the six curves of the verifier have that factor squarefree, the exploration sweep did not filter on it.
- **C5** `PARTIAL` Theorem W (b) was tested on 7 points of 3 curves only, because few curves of the family with small d have a rational point of small height; both cusps occur on each.
- **C6** `PARTIAL` Proposition Q (a) is stated with the precision needed here (two digits). A uniform bound for all coefficients of sigma_s in T was not written out.
- **C7** `NUMERIC` The counts "57 points", "81 points", "240 points", "ten values of m" are exploration; the verifier holds two to six instances of each statement.

### 6.3 HUNCHES & UNEXPLORED BRIDGES

- **U1** `HUNCH` Theorem W is the tame part of the refined height pairing of Mazur and Tate: half the monodromy self-pairing of the component class, tensored with Frobenius in the first cyclotomic layer. Supported by the uniform weight (1/2) a_l^2 at p = 5 and 7; not compared with the source.
- **U2** `HUNCH` Theorem T is an explicit reciprocity law: the invariant at 5 of the cup product of the Kummer class with the first cyclotomic layer equals the first digit of the formal logarithm of Q_0 times 2t - 1. The factor 2t - 1 is the coefficient of T in T^5 mu; I expect it to be the differential of the Kummer map on the formal group, but did not check.
- **U3** `HUNCH` The third digit of 5 h_5 needs s modulo 5, that is c_6/c_4, and tau_{Q_0} modulo 125; the latter should be given by the second Fermat digits of the primes of t and one new unit.
- **U4** `HUNCH` The zeros of L(s, eps) and of zeta repel only statistically; a zero of L(s, eps) lies 0.1 from gamma_1. Nothing structural is visible at this level.

### 6.4 FAILED / REFUTED / NEGATIVE REGISTER

No row was added to `attacks/wave-20/ACTIVE_ERRATA.md`, because this seat may not edit tracked files.

- **R1** `REFUTED` My round 1 sentence "the calibrated offset first matters one digit deeper" (record CLM-W21-E3R1-003, open gap). The digit at 5^(2j+3) is free of the offset; the offset enters at 5^(2j+4). Instance: E_-3, Q = 10(-6,12), offsets 0, 1, 66.
- **R2** `REFUTED` "The constant 3 of the first-digit law depends only on the level" (one reading of N2). t = -29/3, R = (-231, 5808): direct digit 3, constant 3 at both cusps gives 2.
- **R3** `REFUTED` "The Eisenstein norm n^2 - n + 1 of the family law is related to the norm form of the defect" (N3). Section (m, m-1): t = 17, 89.
- **R4** `REFUTED` The kill test of N1 as a possibility: no pair with equal data and different second digit exists (Theorem T). My own first plan, to produce such a pair from a point that is formal with v_5(tau) = 1 and non-singular, failed because such points do not exist.
- **R5** `BARRIER` A wrong T^3 coefficient of sigma cannot be detected by testing quadraticity (Proposition Q (b)); a wrong T^2 coefficient can.
- **R6** `BARRIER` The non-vanishing of L(s, eps) at a zero of zeta is not accessible to exact arithmetic (Section 4.2).

### 6.5 DO-NOT-REDO & KILL CRITERIA

- Do not search for two points with equal components and equal tau/d modulo 25 and different second digits.
- Do not test the calibration of the offset below 5^(2j+4) on curves E_t; it does not act there.
- Do not look for a level constant in the first-digit law; use the component of the torsion point.
- Do not test the canonical sigma by quadraticity alone.
- Do not read arithmetic into the norm n^2 - n + 1.
- IF a point R of E_t (v_l(t) = 1) has tau_{Q_0} mod 25 different from 5 (2t-1)^(-1) sum kappa_l q_5(l), THEN Theorem T is false.
- IF two points of one curve E_t (hypotheses of Theorem N) have equal (k_l), k_5, m', tau_{Q_0}/d_{Q_0} mod 25 and different 5 h_5 mod 25, THEN Theorem N is false.
- IF some R has U_0(10R) different from 1 - 400 (5 h_5(R) mod 25) modulo 625 for some offset, THEN Corollary X2 is false.
- IF a point on a curve of Theorem W (b) has 7 h_7 mod 7 different from the weighted sum, THEN Theorem W is false.
- IF a rigorous evaluation finds |L(1/2 + i gamma_1, eps)| outside [0.84, 0.86], THEN the numerical method of Section 4.2 is wrong and the conditional statement falls.

## 7. Claim block

One record per line, in the schema of `attacks/wave-20/claims.jsonl` with the three optional list fields `requires`, `kills`, `aliases`. The field `proof_commit` cannot be known before landing and is set to seven zeros; the spans are line ranges of this report with the SHA-256 of exactly those lines. Each record passes `validate_record` of `tools/claims.py` with deferred span check. The claim identifiers named in `requires` and `kills` exist in the register at the HEAD above.

```claim-json
{"id": "CLM-W21-E3R2-001", "rev": 1, "rows": [25], "bin": 1, "wall": "W3", "title": "Epoch 3 R2 · the two formulas under the first-digit theorem derived: denominator parallelogram law, sigma pencil, cancellation exponents", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$E/\\mathbb Q$ an integral Weierstrass model, $x(Q)=A/d_Q^2$ in lowest terms, $\\psi_n$ the division polynomials. $p\\ge5$ a prime of good reduction, $\\sigma_s=\\sigma_0\\exp(sz^2/2)=T+\\tfrac{a_1}2T^2+(\\tfrac{a_1^2+a_2}3+\\tfrac s2)T^3+\\dots$ for $s\\in\\mathbb Z_p$, $H_s(Q)=\\log_p(\\sigma_s(\\tau_Q)/d_Q)$ on points of the formal group at $p$ that are non-singular at every prime. For Lemma C: $E_t:y^2+(1-t)xy-ty=x^3-tx^2$ with $P=(0,0)$ of order five, $t\\in\\mathbb Z$, $t\\not\\equiv0,3\\pmod 5$, $\\ell$ a prime with $v_\\ell(t)=1$, $\\mu=y^2(y-tx)/(x-t)^2$. For Proposition E: $\\ell$ split multiplicative, $N=v_\\ell(\\Delta)$, $c(Q)=r(N-r)/(2N)$ on the component $r$. Cited as theorems: classical identities of the Weierstrass $\\sigma$, $p$-integrality of the parameter of the canonical $\\sigma$, Kodaira--N\\'eron, Tate uniformisation.", "statement_tex": "(D) If for every prime where $P\\equiv\\pm Q$ the reduction is non-singular, then $d_{P+Q}d_{P-Q}=|A_1d_2^2-A_2d_1^2|$; on points non-singular everywhere $d_{nP}=d_P^{n^2}|\\psi_n(P)|$. (Q) Every $H_s$ is quadratic, $H_s-H_{s'}=(s-s')z^2/2$, and on $E_t$ the residue of $5h^{(s)}(R)$ modulo $25$ is the same for all $s\\in\\mathbb Z_5$; the canonical height is one member. (C) For $S$ non-singular at $\\ell$ and $k=1,\\dots,4$: $v_\\ell(\\mu(S+kP))\\equiv-k\\pmod5$ and $v_\\ell(d^{25}\\psi_5)(S+kP)-v_\\ell(d_{5S})=5k(5-k)/2$, from $\\psi_5(S+P)\\mu(-S)^5=t^{10}\\psi_5(S)$, $\\mu(S+P)x(S)^5=-t^4\\mu(S)$, $\\mu(S)\\mu(-S)=-x(S)^5$. (E) For any $N$: $v_\\ell(d_Q^{n^2}\\psi_n(Q))-v_\\ell(d_{nQ})=n^2c(Q)-c(nQ)$. Hence the identity $5h_5(Q_0)=\\log_5(\\sigma(\\tau_{Q_0})/d_{Q_0})+\\sum_\\ell c_\\ell\\log_5\\ell$ of CLM-W21-E3R1-001 holds without a formula quoted from memory.", "open_gap_tex": "The cited theorems are not re-proved. Existence of the class $k_\\ell(R)$ rests on the component group of type $I_5$. The uniform convergence statement for $\\sigma_s$ is written only to the precision used.", "constants_exact": ["d_{P+Q}d_{P-Q}=|A_1d_2^2-A_2d_1^2|", "5k(5-k)/2", "n^2c(Q)-c(nQ)", "H_s-H_{s'}=(s-s')z^2/2"], "scope_counterexample": "Lemma D fails without non-singularity: on $E_{-3}$, $R=(-6,12)$, $R'=(3,3)$ the quotient is $3$. At $N=25$ ($t=-224$, $R=(16,16)$, component $4$) the exponents are $1050$ for $n=25$ and $40$ for $n=5$, not the value $250$ of $N=5$. Quadraticity does not detect the $T^3$ coefficient of $\\sigma$; without the coefficient $a_1/2$ of $T^2$ it fails modulo $5^3$.", "next_target": "The third digit of $5h_5$, which depends on $s$ modulo $5$ (§5, M1).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r2.md", "proof_commit": "0000000", "proof_span": {"start": 29, "end": 115, "sha256": "d171fdf67363e9b64ce44abf731c668fbd7a84ddb58325aa9b0a6df3958ded00"}, "audit_path": "fable52_w21_epoch3_r2", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E3R1-001", "p-integrality of the parameter E_2/12 of the canonical sigma function at ordinary primes (cited)", "Tate uniformisation of split multiplicative curves (cited)", "Component group of type I_5 (Kodaira, Neron; cited)"], "kills": [], "aliases": [["object", "sigma_s"], ["object", "pencil of sigma functions"], ["statement", "C1 of epoch 3 round 1"], ["invariant", "cancellation exponent of the division polynomial"], ["invariant", "Neron local height on a component"]]}
{"id": "CLM-W21-E3R2-002", "rev": 1, "rows": [2, 25], "bin": 1, "wall": "W3", "title": "Epoch 3 R2 · the formal coordinate of Q_0 is determined by the components; second digit of the 5-adic height and of the fifth-power defect", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$E_t:y^2+(1-t)xy-ty=x^3-tx^2$ with $P=(0,0)$ of order five, $t\\in\\mathbb Z$, $t\\not\\equiv0,3\\pmod 5$, $v_\\ell(t)=1$ for every prime $\\ell\\mid t$; for (N) and (X2) also $t^2-11t-1$ squarefree. $k_5(R)\\in\\mathbb Z/5$: $R-k_5(R)P$ has order $m'$ prime to $5$ modulo $5$; $Q_0=m'(R-k_5(R)P)$; $k_\\ell(R)\\in\\mathbb Z/5$: $R-k_\\ell(R)P$ is non-singular at $\\ell$; $\\kappa_\\ell=m'(k_\\ell(R)-k_5(R))$; $q_5(\\ell)=(\\ell^4-1)/5\\bmod 5$; $\\tau=-x/y$ and $d$ taken at $Q_0$, $u=\\tau/d$. For (X2): $m$ a positive integer with $m(R-k_5(R)P)$ in the formal group at $5$, $Q=5mR$, $5^jQ=(A_j/d_j^2,\\cdot)$, $U_j=a^2+ab+b^2$ with $a=d_j^2$, $b=A_j+ua$ for any integer offset. CLM-W21-E3R2-001 is used.", "statement_tex": "(T) $\\tau_{Q_0}\\equiv5(2t-1)^{-1}\\sum_{\\ell\\mid t}\\kappa_\\ell q_5(\\ell)\\pmod{25}$; in particular a rational point in the formal group at $5$ and non-singular at the primes of $t$ has $v_5(\\tau)\\ge2$. (N) $m'^2\\cdot5h_5(R)\\equiv\\log_5(u)+\\tfrac{1-t}2\\tau_{Q_0}+\\sum_{\\ell\\mid t}\\tfrac{\\kappa_\\ell(5-\\kappa_\\ell)}{10}\\log_5\\ell\\pmod{25}$, so $5h_5(R)\\bmod25$ is a function of $(k_\\ell(R))_\\ell$, $k_5(R)$, $m'$ and $u\\bmod25$. (X2) $U_j\\equiv A_j^2\\equiv1-4\\cdot25^{j+1}m^2X\\pmod{5^{2j+4}}$ with $X=5h_5(R)\\bmod25$, for every offset; proved from the expansion of $x$ at $O$, without CP-W1-003.", "open_gap_tex": "At primes of $t^2-11t-1$ with exponent above $1$ (T) uses Lemma M of CLM-W21-E3R1-001. The third digit depends on the parameter of the canonical $\\sigma$ modulo $5$ and on $\\tau_{Q_0}$ modulo $125$; untested.", "constants_exact": ["5(2t-1)^{-1}\\sum_{\\ell\\mid t}\\kappa_\\ell q_5(\\ell)\\pmod{25}", "1-4\\cdot25^{j+1}m^2X\\pmod{5^{2j+4}}", "v_5(\\tau)\\ge2"], "scope_counterexample": "No pair of points of one curve with equal $(k_\\ell)$, $k_5$, $m'$, $u\\bmod25$ and different second digits exists, by (T). Without the term $\\tfrac{1-t}2\\tau$ the digit is wrong on $E_{-31}$, $R=(-1,6)$; with $-5q_5(\\ell)$ for $\\log_5\\ell$ it is wrong on $E_{-3}$. On $t=-43$ the component is non-zero and $v_5(\\tau_{Q_0})=2$.", "next_target": "$\\tau_{Q_0}$ modulo $125$ and the third digit (§5, M1).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r2.md", "proof_commit": "0000000", "proof_span": {"start": 119, "end": 163, "sha256": "0fa1950cbf0064412a0cc187d3f76d681967933f64cd7546d6c2d79bb58df5ac"}, "audit_path": "fable52_w21_epoch3_r2", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E3R1-001", "CLM-W21-E3R1-003", "CLM-W21-E3R2-001"], "kills": [{"target": "CLM-W21-E3R1-003", "instance": "E_-3, Q = 10(-6,12): U_0 = 76 mod 625 for the offsets 0, 1, 66; mod 3125 the offsets 0 and 1 give 1326 and 76", "keeps": "U_j = A_j^2 = 1 + 5^(2j+2) m^2 q(R) mod 5^(2j+3) for every offset, and the boundary of the second normalisation", "drops": "the open-gap sentence that the calibrated offset first matters one digit deeper: the digit at 5^(2j+3) is free of the offset, which enters at 5^(2j+4)"}], "aliases": [["invariant", "tau(Q_0)"], ["invariant", "second digit of the 5-adic height"], ["invariant", "5 h_5(R) mod 25"], ["object", "U_j"], ["object", "degree-5 Frobenius defect"], ["question", "N1 of the epoch 3 round 2 baton"]]}
{"id": "CLM-W21-E3R2-003", "rev": 1, "rows": [25], "bin": 1, "wall": "W3", "title": "Epoch 3 R2 · the first-digit law at both cusps of level 5 and at order 7: the weight of a prime is half the square of the component of the torsion point", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "(a) $t=a/b$ in lowest terms, $5\\nmid ab$, $a/b\\not\\equiv3\\pmod5$, $v_\\ell(ab)=1$ for $\\ell\\mid ab$, $a^2-11ab-b^2$ squarefree; model $y^2+(b-a)xy-ab^2y=x^3-abx^2$, $P=(0,0)$ of order $5$. (b) $d\\in\\mathbb Z$, $d\\equiv2,3,4,6\\pmod7$, $v_\\ell(d(d-1))=1$ for $\\ell\\mid d(d-1)$, $d^3-8d^2+5d+1$ squarefree; model $y^2+(1+d-d^2)xy+(d^2-d^3)y=x^3+(d^2-d^3)x^2$, $P=(0,0)$ of order $7$, $k_7(R)$ the class with $R-k_7(R)P$ in the formal group at $7$. $k_\\ell(R)$: $R-k_\\ell(R)P$ non-singular at $\\ell$; $q_p(\\ell)=(\\ell^{p-1}-1)/p\\bmod p$. CLM-W21-E3R2-001 is used, with Tate uniformisation.", "statement_tex": "(a) $5h_5(R)\\equiv3\\sum_{\\ell\\mid a}q_5(\\ell)(k_\\ell-k_5)^2+2\\sum_{\\ell\\mid b}q_5(\\ell)(k_\\ell-k_5)^2\\pmod5$. (b) $7h_7(R)\\in\\mathbb Z_7$ and $7h_7(R)\\equiv2\\sum_{\\ell\\mid d}q_7(\\ell)(k_\\ell-k_7)^2+4\\sum_{\\ell\\mid d-1}q_7(\\ell)(k_\\ell-k_7)^2\\pmod7$. (c) In both cases the weight of $\\ell$ is $\\tfrac12a_\\ell^2$ modulo $p$ with $a_\\ell=\\min(v_\\ell(a_3),(p-1)/2)$ the component of $P$ at $\\ell$. (F2) If $R\\in E_t(\\mathbb Q)$, $t\\in\\mathbb Z$, is non-singular at every prime of $t$, then $5h_5(R)\\equiv3k_5(R)^2q_5(t)\\pmod5$; this applies to $R_m=(m,m-1)$ on $t=m^3-2m^2+3m-1$.", "open_gap_tex": "The third cusp at order $7$ (primes of the denominator of $d$, $a_\\ell=3$, predicted weight $1$) is untested. (b) is tested on $7$ points of $3$ curves. The identification with the refined pairing of Mazur and Tate is not checked against the source.", "constants_exact": ["3\\sum_{\\ell\\mid a}q_5(\\ell)(k_\\ell-k_5)^2+2\\sum_{\\ell\\mid b}q_5(\\ell)(k_\\ell-k_5)^2", "2\\sum_{\\ell\\mid d}q_7(\\ell)(k_\\ell-k_7)^2+4\\sum_{\\ell\\mid d-1}q_7(\\ell)(k_\\ell-k_7)^2", "t=m^3-2m^2+3m-1"], "scope_counterexample": "With the weight $3$ at both cusps the law fails at $t=-29/3$, $R=(-231,5808)$ (digit $3$, unweighted sum $2$); with $a_\\ell=1$ everywhere it fails at order $7$ for $d=-10$, $R=(-450,2500)$ (digit $5$, unweighted sum $1$). On $R_m$ the argument of the law is $t=17,89$ at $m=3,5$, which are not norms from $\\mathbb Z[\\omega]$.", "next_target": "The third cusp at order $7$ and a linear law there (§5, M2).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r2.md", "proof_commit": "0000000", "proof_span": {"start": 165, "end": 189, "sha256": "865cc3cf290ebdd74a7df81f1e06583cb5d07be81a582c49550e94d02fa02ef7"}, "audit_path": "fable52_w21_epoch3_r2", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E3R1-001", "CLM-W21-E3R2-001"], "kills": [{"target": "N2 of the epoch 3 round 2 baton: the first-digit law at order 7 with 3 replaced by a constant depending only on 7", "instance": "d = -10, R = (-450, 2500): 7 h_7 = 5 mod 7; weights 2 at l | d and 4 at l | d-1 give 5, one constant 4 gives 1", "keeps": "the law itself, at order 7 and at both cusps of level 5, with the proof of round 1", "drops": "a constant of the level: the weight is (1/2) a_l^2 and depends on the cusp through the component of the torsion point"}, {"target": "N3 of the epoch 3 round 2 baton: a relation between n^2 - n + 1 and the norm form of the fifth-power defect", "instance": "the section (m, m-1) on t = m^3 - 2m^2 + 3m - 1 at m = 3, 5: t = 17, 89, digits 2 and 4", "keeps": "5 h_5(R) = 3 k_5^2 q_5(t) mod 5 for every point non-singular at the primes of t", "drops": "any arithmetic meaning of the Eisenstein norm in the family law: it is the fibre equation at x = -1"}], "aliases": [["object", "Tate normal form with a point of order 7"], ["object", "E_t with rational parameter"], ["invariant", "first digit of the p-adic height"], ["invariant", "component of the torsion point"], ["question", "N2 of the epoch 3 round 2 baton"], ["question", "N3 of the epoch 3 round 2 baton"]]}
{"id": "CLM-W21-E3R2-004", "rev": 1, "rows": [4, 10], "bin": 2, "wall": "W2", "title": "Epoch 3 R2 · the common-zero criterion for rho_4 on the A_5 field of discriminant 2^6 17^2: exact data of zeta_K12/zeta_K6 and numerical non-vanishing at three zeros of zeta", "three_axis": "[theorem | unchecked | instance]", "status": "qualified", "exec": false, "hypotheses_tex": "$f=x^5-x^4+2x^2-2x+2$, $K_5=\\mathbb Q[x]/f$, $K$ its Galois closure, $K_6,K_{12}$ the fixed fields of $D_5,C_5$, $\\varepsilon$ the quadratic character of $K_6$ cutting out $K_{12}$, $L(s,\\varepsilon)=\\zeta_{K_{12}}(s)/\\zeta_{K_6}(s)=L(s,\\chi_3)L(s,\\chi_3')$. CLM-W21-E3R1-005 is used.", "statement_tex": "$\\operatorname{disc}K_5=18496=2^6\\cdot17^2$, the group is $A_5$, the signature is $(1,2)$. $L(s,\\varepsilon)$ has conductor $18496^2$, gamma factor $\\Gamma_{\\mathbb R}(s)^2\\Gamma_{\\mathbb R}(s+1)^4$, Euler factor $1$ at $2$ (inertia contains the four-group), $(1+17^{-s})^{-2}$ at $17$ (inertia of order $3$, decomposition group $S_3$), and at $p\\nmid 34$ with $X=p^{-s}$: $(1-X)^{-6}$, $((1-X)^2(1+X)^4)^{-1}$, $(1-X^3)^{-2}$, $((1-X)(1-X^5))^{-1}$ according as $f$ has $5,1,2,0$ roots modulo $p$. $L(s,\\rho_4)=\\zeta_{K_5}(s)/\\zeta(s)$ has no pole at a zero $\\rho$ of $\\zeta$ with $L(\\rho,\\varepsilon)\\ne0$. Numerically (floating point, not certified): $|L(\\tfrac12+i\\gamma,\\varepsilon)|=0.84714,\\,0.87014,\\,0.30573$ at the first three zeros of $\\zeta$.", "open_gap_tex": "The three values are floating point with observed stability $10^{-6}$; the root number $+1$ is observed, not proved. A certificate needs ball arithmetic with proved bounds for the tail, the quadrature and the enclosure of the zero. If the values are right, $L(s,\\rho_4)$ is holomorphic for $|\\operatorname{Im}s|<30.42$ for this field.", "constants_exact": ["18496=2^6\\cdot17^2", "18496^2", "\\Gamma_{\\mathbb R}(s)^2\\Gamma_{\\mathbb R}(s+1)^4", "0.84714,\\,0.87014,\\,0.30573"], "scope_counterexample": "The criterion is not vacuous: a zero of $L(s,\\varepsilon)$ lies about $0.1$ above $\\gamma_1$ ($|L|=0.019$ at $\\gamma_1+0.10$).", "next_target": "A ball-arithmetic certificate at $\\gamma_1$ with a proof of the root number (§5, M3).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r2.md", "proof_commit": "0000000", "proof_span": {"start": 193, "end": 227, "sha256": "51b248d8fc52b3578b8075c8b771fa685793e27c6b9fa006cd9ad2a46ee80b1b"}, "audit_path": "fable52_w21_epoch3_r2", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E3R1-005", "Artin L-functions of monomial characters are Hecke L-functions (cited)"], "kills": [], "aliases": [["object", "rho_4"], ["object", "zeta_K12/zeta_K6"], ["object", "A_5 quintic of discriminant 18496"], ["statement", "Artin holomorphy for the A_5 quintic"], ["question", "N4 of the epoch 3 round 2 baton"]]}
```

## 8. Baton status

Of the open questions of the round 2 baton: N1 answered yes, by Theorems T and N (Sections 3.1 to 3.3); N2 answered, the law holds at order 7 with a weight that depends on the cusp (Section 3.4); N3 killed (Section 3.5); N4 tested numerically and reduced to a certificate with stated requirements (Section 4). The memory-cited formulas of round 1 are replaced by derivations (Section 2). K5 of the brief was not attempted. The round 3 baton is Section 5 (29 lines).

## 9. Validation and hygiene

- Verifier: `python3 -B attacks/checks/fable52_w21_foundational_epoch3_r2_check.py` prints 36 of 36 checks passed in 0.05 s (stages D 14, N 9, L 6, W 7; 11 of the checks are boundary instances). `--json` adds the tables quoted here. SHA-256 of the verifier: `1f883fb2f072f7b320051b1485d2464a8885972de2fdf2bc23b84164de5d5926`.
- The default run is integer and rational arithmetic only. The optional mode `--l-value` is floating point and needs numpy; it reproduces Section 4.2 and is not counted among the checks.
- Not run: `tools/land_result.py --preflight` (as instructed). Its privacy pattern and the whitespace rules were applied to the three deliverables by the build script; the inbox card was dry-run through `validate_wiki.entry` and the canonical Markdown check; the claim records were passed through `validate_record`.
- Files opened besides the inputs named at the top: my own procedure notes; the identifiers, not the text, of the registered claims; the build script, templates and arithmetic libraries of my round 1 scratch, reused as code.
- HEAD moved during the round through checkpoints of other seats; I opened none of them. No novelty sweep of the wiki or of earlier waves was made: the results are stated as results of this round, not as new relative to the repository. In particular I do not know whether another seat has stated Theorem T or the weight (1/2) a_l^2.
- Exploration scripts are kept outside the repository in the agent scratch volume. Nothing was deleted.
- The card links only tracked files: three Lean statements and the round 1 report, verifier and card, which are tracked at this HEAD. It names the three files of this round without linking them.

```yaml
completion_record:
  proved: "Lemma D [theorem|unchecked|universal]: d(P+Q) d(P-Q) = |A1 d2^2 - A2 d1^2| on points of non-singular reduction. Proposition Q [theorem|unchecked|class]: every sigma_s, s in Z_5, gives a quadratic function and the first two digits of 5 h_5(R) on E_t do not depend on s. Lemma C and Proposition E [theorem|unchecked|class]: the cancellation exponent 5k(5-k)/2 from three identities on E_t, and n^2 c(Q) - c(nQ) for any component group. Theorem T [theorem|unchecked|class]: tau(Q_0) = 5 (2t-1)^-1 sum kappa_l q_5(l) mod 25. Theorem N [theorem|unchecked|class]: the second digit of 5 h_5(R) as a function of the components and tau/d mod 25. Corollary X2 [theorem|unchecked|class]: U_j(5mR) = 1 - 4*25^(j+1) m^2 (5 h_5(R) mod 25) mod 5^(2j+4) for every offset. Theorem W [theorem|unchecked|class]: the first digit of p h_p with weights (1/2) a_l^2 at level 5 (both cusps) and at order 7. Proposition A [theorem|unchecked|instance]: conductor, gamma factor and all Euler factors of zeta_K12/zeta_K6 for the A_5 field of discriminant 2^6 17^2."
  open_assumptions: "The parameter of the canonical sigma function is a p-adic integer (cited); classical sigma identities, Kodaira-Neron component groups and Tate uniformisation cited as theorems; Lemma M of round 1 used at primes of t^2-11t-1 with exponent above 1; the values of L(1/2+i gamma, eps) are floating point with observed, not proved, error 10^-6 and observed root number +1; no independent audit of anything."
  hunches: "U1 Theorem W is the tame part of the Mazur-Tate refined pairing; U2 Theorem T is an explicit reciprocity law with 2t-1 the derivative of the dual Kummer map; U3 the third digit needs s mod 5 and tau(Q_0) mod 125; U4 zeros of zeta and of L(s,eps) show no structure at this level."
  refuted: "R1 my round 1 sentence that the offset first matters at 5^(2j+3) (it enters at 5^(2j+4)); R2 a level constant in the first-digit law (t = -29/3); R3 a link between n^2-n+1 and the norm form of the defect (section (m,m-1), t = 17, 89); R4 a pair of points with equal data and different second digit cannot exist; R5 barrier: quadraticity does not detect the T^3 coefficient of sigma; R6 barrier: non-vanishing at a zero of zeta is not an exact-arithmetic statement."
  do_not_redo: "No search for equal-data pairs with different second digits; no calibration test below 5^(2j+4) on E_t; no level constant; no test of the canonical sigma by quadraticity alone. IF tau(Q_0) mod 25 differs from 5 (2t-1)^-1 sum kappa_l q_5(l) THEN Theorem T is false. IF U_0(10R) differs from 1 - 400 (5 h_5(R) mod 25) mod 625 THEN Corollary X2 is false. IF a rigorous value of |L(1/2+i gamma_1, eps)| lies outside [0.84, 0.86] THEN Section 4.2 is wrong."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM - removes the memory-cited formulas under the round 1 theorems, decides N1, N2, N3 of the baton by theorems and one kill, gives the fifth-power defect a second digit without the checkpoint, and turns the common-zero criterion for rho_4 into one explicit degree 6 L-function with numerical non-vanishing at three zeros; no anchor moved."
  audit_needed: "Lemma C (valuations for delta > 0), Proposition E (the theta identity and the limit w -> u), Theorem T (valuations of mu at primes not dividing 5t), Proposition A (b), (c) (inertia and conductor at 17 and 2), and an independent rigorous evaluation of L(1/2+i gamma_1, eps)."
  next_attack: "Round 3: the third digit of 5 h_5 and tau(Q_0) mod 125 (M1); the third cusp at order 7 and a linear law there (M2); a ball-arithmetic certificate of the non-vanishing at gamma_1 with a proof of the root number (M3)."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_w21_foundational_epoch3_r2.md d8404c5cf69a485751e0a0344e4dad29863b0a348012b28df3730dae1fafd088"
    verifier: "attacks/checks/fable52_w21_foundational_epoch3_r2_check.py 1f883fb2f072f7b320051b1485d2464a8885972de2fdf2bc23b84164de5d5926"
    inbox: "wiki/inbox/20261213-221500_fable52-w21_foundational-epoch3-r2_e302.md da88db2c4c6818f1277d34063f63805533c36718246b89455b09468dddccca0f"
```
