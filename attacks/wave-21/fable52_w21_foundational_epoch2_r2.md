# Wave 21 permanent foundational arithmetic-geometry seat — epoch 2, round 2 of 3

**Seat.** Fable 5.2 Bedrock, pure mathematics, continuing from round 1. Date 2026-12-13. Repository HEAD when this report was frozen: `ec1a958`.

**Inputs read.** The round 2 brief, my round 1 report `attacks/wave-21/fable52_w21_foundational_epoch2_r1.md` and its verifier, and the 41 Lean statements in `statements_only/statements_only/*.lean` as in round 1. No strategic memo, ledger, wiki page or `private-archive` directory was opened. Section 8 lists every other file touched.

**Outputs.** This report, the verifier `attacks/checks/fable52_w21_foundational_epoch2_r2_check.py` (57 checks, of which 18 adversarial mutations, 1.3 s, stdlib only) and one inbox card. No tracked file was edited and nothing was committed.

**Conventions.** E_t: y^2 + (1-t)xy - ty = x^3 - t x^2 with P = (0,0) of order 5, as in the baton. phi = (1 + sqrt5)/2. Logarithms in Section 4 are to base 2 unless a prime is named. "Exact" means integer or rational arithmetic.

## 0. Verdict

1. **Objective 1 (5-adic height): computed, quadratic, and bounded above, not below.** For R = (-6,12) on E_{-3} the canonical 5-adic height in the Mazur-Stein-Tate normalisation is h_5(R) = (42 + O(5^3))/5 = 2/5 + 3 + 5 + O(5^2), and h_5(2R) = 4 h_5(R), h_5(3R) = 9 h_5(R) hold to seven 5-adic digits on directly computed multiples. The same was done on six further curves of positive rank (t = -11, -31, -21, -14, 37, 22). Two findings change the question. First, quadratic scaling holds for every member of a one-parameter family of heights, so it cannot certify that the height is the canonical one (Lemma Q). The test that does is the isogeny identity h_5 on E_t/<P> at psi(R) equals 5 h_5(R); it fails as soon as the constant E_2 is changed by 1. Second, this identity gives a uniform integrality theorem: 5 h_5(R) lies in Z_5 for every rational point R when t(t^2 - 11t - 1) is squarefree and prime to 5 (Theorem I). So the 5-adic height of these curves is bounded above in absolute value by 5; it equals 5 on six of the seven curves and 1 on the seventh. No lower bound exists or is suggested: the 5-adic size has no relation to the real height or to log|Delta_t| in the data, and it tends to 0 along 5^k R.
2. **Objective 2 (even sextic): real multiplication by Z[phi] is now proved, defined over Q, and equal to the whole endomorphism ring.** The proof is exact and does not use point counts for the existence of the multiplication: the Igusa-Clebsch invariants of every curve C_{t,a} of round 1 satisfy one explicit equation (a polynomial identity in (t,a), proved on a grid), the family fills a surface S, and the even sextic lies on S. Its invariants are (I2, I4, I6, I10) = (23816, 17859076, 120391960328, 4572891418624) with I10 = 2^12 * 33413^2. The invariant that separates the two packets is the trace of Frobenius on J[2] as a 2-dimensional vector space over F_4 = Z[phi]/2: the difference A - B is the Brauer character 1 - (1 - V)(1 - V') with V = J[2] over F_4 and V' its conjugate, equal to -3 on Frobenius elements of order 3 and 0 elsewhere, and it is read off point counts as the condition (a1, a2) = (even, odd). In cohomological terms A - B = H^1 - T modulo 2, with T the transcendental part of H^2 of the surface. This uses no modularity. It still does not decide whether A can be a vector of orders of vanishing.
3. **Objective 3 (characteristic 0): the invariant is the carry.** For coprime a + b = c the number kappa_p(a,b) of carries in base p satisfies sum over p of kappa_p(a,b) log p = log C(c,a), which lies between c h(a/c) - log(c+1) and c h(a/c). The lower endpoint constant h(1/3) = 0.918296 of round 1 is therefore the total carry density of n + 2n = 3n. The carries are the structure constants of the symmetric part of the tensor power of W_3; over Q that part has one generator, over F_p it splits into Frobenius copies, and in F_p[t] every carry vanishes, which is exactly the family (t^(p^k), 1). The invariant separates characteristic 0 from characteristic p. It does not narrow the interval of round 1 and does not see the radical (kill test 4.4).

## 1. Status of the round 1 questions

- Q6 (5-adic height of R, anomalous 5): answered in Section 2. The height is the quadratic object; its first digit is a Fermat quotient (Lemma F).
- Q10 (prove the multiplication on J(C_even)): answered in Section 3. The level was not computed; the only bad primes are 2 and 33413.
- Row C1 of round 1 (numeric) is upgraded to a theorem; row C7 of round 1 (formula for X_t at general t) is unchanged.

## 2. Objective 1: the 5-adic height on E_t

### 2.1 Definition and method

Let E be an elliptic curve over Q in a minimal Weierstrass model, with good ordinary reduction at 5. Write a point as Q = (a/d^2, b/d^3) in lowest terms and t_Q = -x/y. For Q in the formal group at 5 and non-singular modulo every bad prime, Mazur, Stein and Tate define

    h_5(Q) = (1/5) log_5( sigma(t_Q) / d(Q) ),

where sigma is the 5-adic sigma function of Mazur and Tate, and they extend h_5 to all rational points by h_5(R) = h_5(mR)/m^2. I use this normalisation throughout (other authors differ by a constant factor).

Let z(t) be the formal logarithm and wp(z) = z^-2 + sum c_k z^(2k-2) the Weierstrass function with g2 = c4/12, g3 = c6/216. For a constant s put

    sigma_s(t) = z exp( s z^2/2 - sum_{k>=2} c_k z^(2k) / (2k(2k-1)) ),   z = z(t).

Each sigma_s satisfies -(d/dz)^2 log sigma_s = wp - s. The Mazur-Tate function is the member with s = E_2(E, omega)/12, and it is the only member whose coefficients in t are 5-integral. I determine s in two independent ways.

- **Integrality.** s modulo 5, 25, 125 is the unique residue for which the coefficients of sigma_s(t) are 5-integral up to degree 7, 11, 31. (A wrong digit at 5^k first shows at degree 7, 11, 31: the term (s - s_0) z^2/2 meets the denominators of t^5/5 and t^25/25 in z.)
- **Eisenstein congruence.** Modulo 25 the 5-stabilised form E_2(q) - 5 E_2(q^5) is congruent to -24 G_22, which gives E_2 = (854513/253) E_22 / E_4^5 + 5 E_6^5/E_4^7 (mod 25) with E_4 = c4, E_6 = -c6 and E_22 = alpha E_4^4 E_6 + (1 - alpha) E_4 E_6^3, alpha = (1272 - 6072/854513)/1728.

The two agree modulo 25 on all 14 curves used (seven E_t and their quotients). For E_{-3}: s = 25 (mod 125); for its quotient: s = 80 (mod 125).

To evaluate, take the smallest m with mR in the formal group at 5 and non-singular at the bad primes (m = 10 for R = (-6,12): R meets the node modulo 3, 5R is non-singular at 3 and 41, and R has order 10 modulo 5), compute mR, 2mR, 3mR exactly, and reduce log_5(z/d) + s z^2/2 - c_2 z^4/12 - ... modulo 5^7.

### 2.2 Lemma Q: quadratic scaling cannot detect the canonical height

**Lemma Q.** For every s, the function h_s(Q) = (1/5) log_5(sigma_s(t_Q)/d(Q)) on the points of the formal group that are non-singular at the bad primes satisfies h_s(kQ) = k^2 h_s(Q). The functions differ by h_s - h_0 = (s/10) z(Q)^2.

*Proof.* z(kQ) = k z(Q), so the difference (s/10) z^2 is quadratic. For s = 0 the classical identity sigma_W(kz) = sigma_W(z)^(k^2) psi_k holds as an identity of power series, and d(kQ) = d(Q)^(k^2) |psi_k(Q)| for points that are non-singular at every bad prime; the series converge on 5 Z_5 because z lies in 5 Z_5. Hence h_0 is quadratic, and so is every h_s. QED.

So the test asked for in the brief (exact quadratic scaling) is passed by infinitely many non-canonical heights. The verifier confirms it: with s replaced by s + 1 the scaling h(2Q) = 4h(Q), h(3Q) = 9h(Q) still holds to all seven digits. What singles out the canonical height is integrality of sigma, or functoriality under isogeny (next section).

### 2.3 Theorem I: the isogeny identity and a uniform upper bound

Let psi: E_t -> E'' = E_t/<P> be the isogeny of round 1 (x-coordinate X_t), with E'': y^2 + (1-t)xy - ty = x^3 - t x^2 - 5(t^3 + 2t^2 - t) x - ((1-t)^2 - 4t)(t^3 + 2t^2 - t) - 7(2t^4 + t^3 + t^2), of discriminant t (t^2 - 11t - 1)^5.

**Theorem I.** Let t be an integer, not 0 or 3 modulo 5, with t(t^2 - 11t - 1) squarefree. Then for every R in E_t(Q):

(a) h_5 on E'' at psi(R) equals 5 h_5(R);
(b) 2 psi(R) lies in the formal group of E'' at 5 and is non-singular modulo every bad prime, so h_5(2 psi(R)) lies in Z_5;
(c) 20 h_5(R) lies in Z_5; that is, v_5(h_5(R)) >= -1.

Without the squarefree hypothesis the same holds with 2 replaced by the least common multiple c of 2 and the exponents of the primes in t(t^2 - 11t - 1), and v_5(h_5(R)) >= -1 - 2 v_5(c).

*Proof.* The discriminant of E_t is t^5 (t^2 - 11t - 1) and c4 is 1 modulo t and 5(11t + 1) modulo t^2 - 11t - 1, so every bad prime is multiplicative, the model is minimal, and 5 is good; a_5 is 1 modulo 5 because of the 5-torsion point, so 5 is ordinary. (a) is the functoriality of the canonical height pairing under isogeny, <psi x, psi x> = <x, psi^ psi x> = 5 <x, x> (Mazur-Tate; cited from memory, and tested below). (b) At 5: psi kills <P>, and reduction maps <P> isomorphically to a subgroup of order 5 of E_t(F_5), which has order 5 or 10; so psi(R) has order at most 2 modulo 5. At a prime l dividing t^2 - 11t - 1 the curve E_t is a Tate curve with v(q) = 1 (over the unramified quadratic extension if the reduction is non-split) and P corresponds to a 5th root of unity; psi is u -> u^5 onto the Tate curve with parameter q^5, and u^5 has valuation divisible by 5, so psi(R) is on the identity component. At a prime l dividing t the quotient has v(q'') = 1 and there is only one component. (c) follows: h_5(R) = h_5(2 psi(R))/20. QED.

So on these curves the 5-adic height has a denominator of at most 5, uniformly in t and R. Theorem I (a) is also the test that Lemma Q asked for: in the verifier the identity m^2 H''(n psi(R)) = 5 n^2 H(mR) holds to the full available precision on seven curves, and fails when s or s'' is changed by 1 (mutations in stage Z), while quadratic scaling does not notice.

### 2.4 Lemma F: the first digit is a Fermat quotient

**Lemma F.** For Q in the formal group at 5, non-singular at the bad primes, with u = t_Q/d(Q) (a 5-adic unit) and q_5(u) = (u^4 - 1)/5:

    h_5(Q) = -q_5(u) + (a_1/2)(t_Q/5)   (mod 5).

*Proof.* z = t + (a_1/2) t^2 + O(t^3) and all other terms of log sigma_s are divisible by 25, so 5 h_5(Q) = log_5(u) + a_1 t/2 = (u^4 - 1)/4 + a_1 t/2 modulo 25. QED.

The first digit does not depend on s. With Theorem I: the leading digit of 5 h_5(R) is the Fermat quotient of the unit -x/(y d) of the point 2 psi(R), corrected by a_1 t/10. Checked on the seven curves.

### 2.5 Data

Seven curves of positive rank with good ordinary reduction at 5. m, n: multipliers used on E_t and on E''. s, s'': E_2/12 modulo 125. The column 5 h_5(R) is modulo 125. The real height is log d(kR)/k^2 at k = 3m, which approximates the canonical height in the normalisation "log of the denominator" with error O(1/k^2).

| t | R | m | n | s | s'' | 5 h_5(R) mod 125 | v_5(h_5(R)) | real height | log abs(Delta_t) |
|---|---|---|---|---|---|---|---|---|---|
| -3 | (-6, 12) | 10 | 2 | 25 | 80 | 42 | -1 | 0.420 | 9.21 |
| -11 | (21/4, 45/8) | 5 | 1 | 36 | 56 | 26 | -1 | 2.019 | 17.47 |
| -31 | (-1, 6) | 5 | 1 | 96 | 76 | 43 | -1 | 1.277 | 24.34 |
| -21 | (-1, 5) | 5 | 1 | 91 | 16 | 22 | -1 | 1.125 | 21.73 |
| -14 | (-30, 400) | 5 | 1 | 96 | 81 | 11 | -1 | 1.395 | 19.05 |
| 37 | (21, 784) | 2 | 2 | 50 | 85 | 95 | 0 | 1.106 | 24.92 |
| 22 | (-44, -176) | 10 | 2 | 25 | 5 | 103 | -1 | 0.747 | 20.94 |

For E_{-3}: 5 h_5(R) = 42, 5 h_5(2R) = 168 = 43, 5 h_5(3R) = 378 = 3 (mod 125), from 10R, 20R, 30R computed separately. The product t(t^2 - 11t - 1) is squarefree in six rows. In the row t = 37 it is 37 * 31^2, so the constant c of Theorem I is still 2 and the bound v_5 >= -1 applies to all seven rows; t = 37 is also the one row where the bound is not attained.

### 2.6 Comparison with the real height

Both heights are the same expression at two places. On points that are non-singular at every bad prime the real canonical height is log d(Q) - log|sigma_inf(Q)| with the Neron-normalised real sigma function (up to the constant (1/12) log|Delta|), and the 5-adic height is (1/5)(log_5 sigma_5(Q) - log_5 d(Q)): the integer d(Q) (the elliptic divisibility sequence of R) is common, the sigma function is local. The real logarithm of d grows like k^2; the 5-adic logarithm of d is a 5-adic number of bounded size. Consequences, all checked on the table:

- |h_5(R)|_5 is at most 5 (Theorem I) and tends to 0 along 5^k R, while the real height tends to infinity. The product (real height) * |h_5|_5 is invariant under R -> 5R; it is the only scale-free combination, and it takes the values 2.10, 10.1, 6.4, 5.6, 7.0, 1.11, 3.7 on the seven rows: no constant pattern.
- v_5(h_5(R)) is -1 or 0 and shows no dependence on log|Delta_t| or on the real height. The curve has good reduction at 5, so there is no 5-adic Tate period to divide by; the ratio to log_5(Delta_t) has valuation at most -2 and no structure.
- A lower bound for the 5-adic height in the sense of the Lang-Silverman statement is therefore not available from this object. Non-vanishing of h_5 on points of infinite order is Schneider's conjecture and is open in general; it holds for the seven points here by computation.

## 3. Objective 2: the even sextic

### 3.1 Theorem S: an equation for the family of round 1

For a sextic f let A, B, C, D be the Clebsch invariants, defined by transvectants (A = (f,f)_6, i = (f,f)_4, Delta = (i,i)_2, B = (i,i)_4, C = (i,Delta)_4, D = ((i,(i,(f,i)_4)_2)_2, (f,i)_4)_2), and

    I2 = -120 A,  I4 = -720 A^2 + 6750 B,  I6 = 8640 A^3 - 108000 AB + 202500 C,
    I10 = -62208 A^5 + 972000 A^3 B + 1620000 A^2 C - 3037500 A B^2 - 6075000 BC - 4556250 D.

These agree exactly with the definitions by roots (checked on a sextic with six rational roots). Let S be the set of points (I2 : I4 : I6 : I10) of the weighted projective space for which there is w with

    w^2 = I4,   I10 L = 4 m^2,   L = (I2 - 8w)/6,   m = I6/36 - w^3/12 - w^2 L/18.

S is the image of the plane with coordinates (g, h) under (I2 : I4 : I6 : I10) = (6(4g+1) : 9g^2 : 9(4h + 9g^3 + 2g^2) : 4h^2), with g = w/(3L), h = m/L^3; so S is an irreducible surface. This parametrisation is the one I recalled from Elkies and Kumar for the Hilbert modular surface of discriminant 5. The theorem below does not rely on that recollection.

**Theorem S.** (a) For all (t, a) the invariants of the curve C_{t,a}: y^2 = x^2 (x-t)^2 (X_t(x) - a) of round 1 lie on S. (b) The map (t, a) -> (g, h) has non-zero Jacobian at (2, 1), so the curves C_{t,a} fill a dense subset of S. (c) Consequently every genus 2 curve whose invariants lie on S has an endomorphism T of its Jacobian with T^2 + T - 1 = 0 over the algebraic closure.

*Proof.* (a) The coefficients of the quintic of C_{t,a} are polynomials of degree at most 4 in t and 1 in a, so I_k has bidegree at most (4k, k). Define W(t,a) as the polynomial of bidegree at most (8, 2) that interpolates the 27 values -P/Q on the grid t = 1..9, a = 1..3, where P + Qw is the left side minus the right side of the surface equation reduced by w^2 = I4. Then W^2 = I4 holds on a 17 x 5 grid, hence identically (both sides have bidegree at most (16, 4)); and the surface equation with w = W holds on a 49 x 13 grid, hence identically (bidegree at most (48, 12)). (b) Exact derivatives of I2, I4, I6 in t and in a at (2,1) are obtained from 41 and 11 exact values by Newton's forward difference formula; the Jacobian determinant of (g, h) is 545824/1171875. (c) By Theorem P1 of round 1 every J(C_{t,a}) has such a T. The locus of curves whose Jacobian has an endomorphism with this minimal polynomial that is fixed by the Rosati involution is closed (it is the Humbert surface of discriminant 5), the generic member of a two-dimensional family cannot have a larger endomorphism algebra, so the family lies in that locus; by (a), (b) its closure is the closure of S. QED.

Stage G runs the three grids (27, 85 and 637 exact evaluations) in 0.3 s. Controls: x^6 + x + 1, x^5 - x + 1 and two one-coefficient perturbations of the even sextic are not on S.

### 3.2 Theorem E: the even sextic

Let C: y^2 = f(x) = x^6 - 26x^4 - 30x^3 + 61x^2 + 90x + 29 and J its Jacobian.

**Theorem E.** (a) (I2, I4, I6, I10) = (23816, 17859076, 120391960328, 4572891418624), I4 = (2 * 2113)^2, I10 = 2^12 * 33413^2, and the point lies on S with (g, h, L) = (-2113/14406, 33413/7^10, 9604). (b) End of J over the algebraic closure is Z[phi]. (c) Every endomorphism is defined over Q.

*Proof.* (a) is a computation. By Theorem S, End contains Z[phi]. (b) J has good reduction at 13 and 37, with Frobenius polynomials T^4 + a1 T^3 + a2 T^2 + p a1 T + p^2, (a1, a2) = (-2, 22) and (-6, 38). Both reductions are ordinary (a2 prime to p). Over Q(sqrt5) the polynomial is (T^2 + alpha T + p)(T^2 + alpha' T + p), and the quartic field K_p it defines has norm of discriminant (a2 + 2p)^2 - 4p a1^2 = 2^4 * 131 and 2^4 * 11 * 41. Neither is a square or 5 times a square, so both fields are non-Galois with Q(sqrt5) as only quadratic subfield; they contain no roots of unity except 1 and -1, so no power of Frobenius lies in a proper subfield and the reductions are absolutely simple with endomorphism algebra K_13 and K_37. The Galois closures contain Q(sqrt131) and Q(sqrt451), and 131 * 451 is not a square or 5 times a square, so K_13 and K_37 are not isomorphic. The endomorphism algebra of J embeds into both, contains Q(sqrt5), and is therefore Q(sqrt5); the order containing Z[phi] is Z[phi]. (c) Galois acts on End = Z[phi] through a character eps of order at most 2. First proof: the Galois group of f is A_5 (round 1, exact), it acts on J[2], and sigma -> eps(sigma) factors through it because phi and its conjugate differ on J[2] (their difference sqrt5 is invertible modulo 2); A_5 is perfect, so eps is trivial. Second proof: eps is unramified outside 2 and 33413, and at a prime inert in its field the trace a1 would vanish; each of the seven quadratic fields Q(sqrt d), d = -1, 2, -2, 33413, -33413, 66826, -66826 has an inert prime among 3, 5, 13, and a1 is non-zero there. QED.

Frobenius data (stage G; type = degrees of the factors of f modulo p):

| p | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| a1 | -2 | 4 | 1 | 10 | -2 | -2 | 7 | -6 | 11 | 9 | -6 |
| a2 | 7 | 14 | 13 | 47 | 22 | 35 | 39 | 55 | 87 | 71 | 38 |
| a1^2 - 4a2 + 8p | 0 | 0 | 5 | 0 | 20 | 0 | 45 | 0 | 5 | 45 | 180 |
| type | 3,3 | 2,2,1,1 | 5,1 | 3,3 | 2,2,1,1 | 3,3 | 5,1 | 3,3 | 5,1 | 5,1 | 2,2,1,1 |
| d(p) | . | . | 0 | -3 | 0 | -3 | 0 | -3 | 0 | 0 | 0 |

(d(p) is not computed at 3 and 5, where the resolvent quintic is not squarefree.)

### 3.3 The invariant that separates A from B

Z[phi]/2 is the field F_4. By Theorem E the module J[2] is a 2-dimensional F_4-vector space V on which Galois acts F_4-linearly through A_5 = SL_2(F_4). Let V' be its conjugate under the Frobenius of F_4, which is the reduction of the conjugation of Z[phi]. In the notation of round 1, [2] = V, [2*] = V' and [4] = V tensor V' (the Steinberg module).

**Proposition M.** (a) In the Grothendieck group of F_2[A_5]-modules, A - B = [2] + [2*] - [4] = 1 - (1 - V)(1 - V'). (b) Its Brauer character is -3 on elements of order 3 and 0 on elements of order 1 and 5. (c) For a good prime p let abar_p in F_4 be the trace of Frobenius on V. Then abar_p = 0, 1, or a primitive element according as Frobenius has order 1 or 2, order 3, order 5 on the six roots of f; in terms of point counts, (a1, a2) modulo 2 is (0,0), (0,1), (1,1). (d) Hence the value of A - B at Frobenius is d(p) = N_f(p) - N_g(p) - 1, with N_f, N_g the numbers of roots modulo p of f and of its resolvent quintic g; it equals -3 exactly when abar_p = 1. (e) H^1 of J modulo 2 is V + V' after extension to F_4, and H^2 = wedge^2 H^1 = 1 + 1 + V tensor V', where the two trivial classes are the reductions of the Neron-Severi group (rank 2 because End = Z[phi]) and V tensor V' is the transcendental part T. So A - B = H^1 - T.

*Proof.* (a) is round 1 together with the tensor product theorem for SL_2(F_4). (b) The Brauer character of V at an element of order 3 is -1, at order 5 it is 2cos(2 pi/5) or its conjugate, and 1 - (1 - x)(1 - x') is 1 - 4 = -3, respectively 1 - 1 = 0. (c) The determinant of Frobenius on V is 1 because A_5 is perfect; elements of SL_2(F_4) of order 1, 2 have trace 0, of order 3 trace 1 (eigenvalues the two primitive cube roots of unity), of order 5 trace outside F_2. Then a1 is the trace and a2 the norm of abar_p from F_4 to F_2. (d) The character 1 + chi_5 of the six roots minus 1 + rho_4 of the five roots minus 1 is chi_5 - rho_4 - 1, with values 0, 0, -3, 0, 0, and it has the same reduction modulo 2 as A - B. (e) is linear algebra: the extension of scalars of V from F_2 to F_4 is V + V'. QED.

Stage G checks (c) and (d) at the eleven primes of the table: Frobenius has order 3 at p = 3, 11, 17, 23, where (a1, a2) is (even, odd), and d(p) = -3 at 11, 17, 23.

**What the multiplication by sqrt5 adds.** Without it J[2] is a 4-dimensional F_2-space and the trace a1 modulo 2 cannot tell order 3 from order 1 or 2. The F_4-structure is what makes the trace abar_p see order 3. The difference A - B is symmetric under the conjugation of Z[phi], so point counts suffice for it. The packets A, B and Theta taken one at a time are not symmetric (they treat chi_3 and chi_3' differently); their values at a Frobenius of order 5 are 3 + phi or its conjugate for Theta, and deciding which requires abar_p as a labelled element of F_4, that is, the action of the endomorphism T itself on J[2] and not only the point counts. I did not construct T explicitly.

**What it does not do.** Proposition M separates A and B as virtual representations, prime by prime, without modularity. Whether A, B or Theta can occur as a vector of orders of vanishing at a point is still the holomorphy of L(chi_3), L(chi_3'), L(rho_4) for this totally real field (round 1, parity criterion), and nothing here touches it.

## 4. Objective 3: carries

### 4.1 Theorem K: entropy is the total carry mass

For a prime p and positive integers a, b let kappa_p(a,b) be the number of carries when a and b are added in base p.

**Theorem K.** For a + b = c:
(a) sum over p of kappa_p(a,b) log p = log C(c,a) (Kummer), and c h(a/c) - log(c+1) <= log C(c,a) <= c h(a/c), with h the binary entropy;
(b) kappa_p(a,b) + kappa_p(a+b,e) = kappa_p(b,e) + kappa_p(a,b+e) for all e (the 2-cocycle identity);
(c) kappa_p(1, c-1) = v_p(c), and kappa_p(a,b) >= v_p(c) when a is prime to c;
(d) to first order, for a, b, c prime to p: (a^p + b^p - c^p)/p = a q_p(a) + b q_p(b) - c q_p(c) = - sum_{k=1}^{p-1} (-1)^(k-1) a^k b^(p-k)/k (mod p), with q_p the Fermat quotient;
(e) in F_p[t] the p-th power map is additive, (t+1)^(p^k) = t^(p^k) + 1, and every quantity above is identically zero.

*Proof.* (a) Kummer's theorem, and the largest term of the binomial expansion of (a/c + b/c)^c among c + 1 terms. (b) Both sides are v_p of the trinomial coefficient (a+b+e)!/(a! b! e!). (c) C(c,1) = c; and C(c,a) = (c/a) C(c-1,a-1). (d) x^p = x (1 + p q_p(x)) modulo p^2 and C(p,k)/p = (-1)^(k-1)/k modulo p. (e) C(p^k, i) is divisible by p for 0 < i < p^k. QED.

All five parts are classical. The point is their assembly. With a = n, b = 2n:

    3n h(1/3) - log(3n+1) <= sum over p of kappa_p(n, 2n) log p <= 3n h(1/3).

The constant h(1/3) = 0.918296 that bounds the value of every admissible functional on W_3 from below (round 1, Theorem T2) is the density of carries of the addition n + 2n = 3n, summed over all primes with weight log p. This is a statement at finite level with an explicit error term; it has no analogue in F_p[t], where addition has no carries and the triples (t^(p^k), 1, t^(p^k) + 1) have degree p^k and radical of degree 2.

### 4.2 The symmetric part of the powers of W_3

W_3 is the structure tensor of the dual numbers D = k[eps]/(eps^2). In the n-th tensor power, the algebra D^(tensor n) = k[eps_1, ..., eps_n]/(eps_i^2), the elementary symmetric elements e_0, ..., e_n span a subalgebra Gamma_n with

    e_a e_b = C(a+b, a) e_(a+b),

and the structure tensor of Gamma_n is a restriction of the n-th power of W_3 over every field. So the binomial coefficients are structure constants of a restriction of the powers of W_3, and by Kummer's theorem a structure constant vanishes modulo p exactly when there is a carry.

- Over Q, Gamma_n = Q[s]/(s^(n+1)) with s = e_1 and s^k = k! e_k: one generator.
- Over F_p, s^p = 0, the generators are e_1, e_p, e_(p^2), ..., and for n = p^k - 1 the algebra is the k-th tensor power of F_p[x]/(x^p). For p = 2 this is again a power of W_3: the symmetric part of the (2^k - 1)-st power of W_3 over F_2 is the k-th power of W_3, with e_(2^i) in the role of the i-th Frobenius copy.

So the number of generators of the symmetric part (1 against about log_p n) and the nilpotency index of s (n + 1 against p) separate W_3 over Q from W_3 over F_p, and the invariant that measures the difference is the carry cocycle of Theorem K.

### 4.3 Link to Objective 1

The first-order carry of Theorem K (d) is built from Fermat quotients, and by Lemma F the leading digit of the 5-adic height of a point is a Fermat quotient of the unit t_Q/d(Q). Both are the first non-trivial digit of a 5-adic logarithm; the additive group Z_p with its carries and the formal group of E_t with its sigma function are two instances of the same construction. I record this as a hunch (U2), not a result.

### 4.4 Kill test

Does the carry mass bound c by the radical of abc? No. For 5 + 27 = 32, C(32,5) = 2^5 * 7 * 29 * 31: the carries sit at 2 (five of them) and at the primes 7, 29, 31, which do not divide abc; at 3 and 5 there are none. The only general relation is kappa_p(a,b) >= v_p(c) (Theorem K (c)), which bounds the radical part from the wrong side. The invariant therefore separates characteristic 0 from characteristic p but gives no inequality between c and the radical, and it does not move the interval [0.918296 y, y] of round 1: it identifies the lower endpoint, it does not exclude any value above it.

## 5. What changed

- The incumbent object E_t now carries a canonical quadratic function with a proved uniform integrality (Theorem I), and its two conjugate curves E_t and E_t/<P> are tied by an identity that detects the canonical normalisation.
- The even A_5 test curve of round 1 is no longer numeric: its multiplication by Z[phi] is proved, and the packets A and B are separated on it by an explicit trace.
- The spectral constant of round 1 has an arithmetic reading as a carry density.
- No statement of the archive is proved or disproved by this round.

## 6. Epistemic buckets

### 6.1 LOAD-BEARING PROVED

Each entry carries `[logical_type | verification_status | validity_scope]`. Nothing here has had an independent audit. Entries that use published theorems name them; I cite them from memory.

- **L1** `[theorem | unchecked | universal]` Lemma Q of Section 2.2: every member h_s of the one-parameter family of sigma-heights is quadratic on the points of the formal group that are non-singular at the bad primes; h_s - h_0 = (s/10) z^2. Uses the division-polynomial identity for the Weierstrass sigma function and d(kQ) = d(Q)^(k^2) |psi_k(Q)|. Confirmed on seven curves, and on E_{-3} also with s shifted by 1 (stage H, mutations in stage Z).
- **L2** `[theorem | unchecked | class]` Theorem I of Section 2.3: for integer t not 0 or 3 modulo 5, v_5(h_5(R)) >= -1 - 2 v_5(c) for every rational point R of E_t, with c = 2 when t(t^2 - 11t - 1) is squarefree. Uses the functoriality of the Mazur-Tate canonical 5-adic height under isogeny and the Mazur-Stein-Tate formula. Part (a) is tested to full precision on seven curves and is sensitive to the canonical constant (stage H, two mutations rejected).
- **L3** `[theorem | unchecked | universal]` Lemma F of Section 2.4: the first digit of h_5(Q) is -q_5(u) + (a_1/2)(t_Q/5), independent of s (stage H, seven curves).
- **L4** `[theorem | unchecked | instance]` The values of Section 2.5: for E_{-3} and R = (-6,12), s = 25 and s'' = 80 modulo 125, 5 h_5(R) = 42 modulo 125, h_5(kR) = k^2 h_5(R) for k = 2, 3 modulo 5^7 on separately computed multiples; the six further rows of the table. Rests on the two determinations of s (integrality to degree 31; Eisenstein congruence modulo 25) agreeing on 14 curves.
- **L5** `[theorem | unchecked | class]` Theorem S of Section 3.1: the invariants of every C_{t,a} lie on the surface S; the family is dense in S; every genus 2 curve with invariants on S has an endomorphism T with T^2 + T - 1 = 0. Parts (a), (b) are exact computations (stage G: grids of 27, 85, 637 points; Jacobian 545824/1171875). Part (c) uses Theorem P1 of round 1 (a hand proof, not audited) and the closedness and irreducibility of the Humbert surface of discriminant 5.
- **L6** `[theorem | unchecked | instance]` Theorem E of Section 3.2: the even sextic lies on S; the endomorphism ring of its Jacobian over the algebraic closure is Z[phi]; all endomorphisms are defined over Q. Uses L5, the Frobenius polynomials at 13 and 37 (exact point counts), Honda-Tate theory for ordinary simple surfaces, and for (c) either the Galois group A_5 from round 1 or the seven inert-prime witnesses (stage G).
- **L7** `[theorem | unchecked | instance]` Proposition M of Section 3.3: A - B = 1 - (1 - V)(1 - V') = H^1 - T modulo 2; its value at Frobenius is d(p) = N_f(p) - N_g(p) - 1, which is -3 exactly when the F_4-trace of Frobenius on J[2] equals 1, that is when (a1, a2) is (even, odd). Checked at eleven primes (stage G, two mutations rejected).
- **L8** `[theorem | unchecked | universal]` Theorem K of Section 4.1 and the structure constants e_a e_b = C(a+b,a) e_(a+b) of Section 4.2. All ingredients are classical (Kummer; entropy bound; Fermat quotients; divided powers). Checked exactly on ranges (stage K, five mutations rejected).

### 6.2 CONDITIONAL / PARTIAL / NUMERIC

- **C1** `CONDITIONAL` Theorem I (a) rests on the functoriality of the canonical 5-adic height under isogeny, which I cite from memory (Mazur-Tate). Gate: read the statement; the numerical confirmation is at precision 5^5 to 5^7 on seven curves.
- **C2** `CONDITIONAL` Theorem S (c) and hence Theorem E rest on Theorem P1 of round 1, whose proof (Mestre's construction applied to the isogeny coordinate X_t) has not been audited, and on row C7 of round 1 (the formula for X_t at general t is exact only at t = -3 and modulo 101). Gate: audit Section 4.1 of round 1, or verify the identification of S with the surface of Elkies and Kumar in their paper.
- **C3** `NUMERIC` The real canonical heights of Section 2.5 are log d(kR)/k^2 at k = 3m, with error of order 1/k^2; they are used only for comparison.
- **C4** `PARTIAL` The level and the newform of J(C_even) were not computed. Bad primes: 2 and 33413 only.
- **C5** `PARTIAL` The seven points R were not shown to be generators, and the ranks were not computed. Theorem I does not need it.
- **C6** `PARTIAL` The labelled trace of Frobenius in F_4 (which of the two primitive elements at a Frobenius of order 5) needs the endomorphism T on J[2] explicitly; not constructed. Only invariants symmetric under the conjugation of Z[phi] are computed.
- **C7** `PARTIAL` In Section 4.2 the description of the symmetric algebra over F_p for general n is the standard structure of divided powers; the verifier checks the structure constants for n = 6 and the vanishing of the relevant binomials, not the isomorphism.

### 6.3 HUNCHES & UNEXPLORED BRIDGES

- **U1** `HUNCH` Equality v_5(h_5(R)) = -1 is the generic case, and the exceptions (t = 37) are the points whose image 2 psi(R) has first digit 0 in Lemma F. Then the first digit of 5 h_5 is a function on E_t(Q)/5E_t(Q) twisted by a Fermat quotient, and can be compared with the Kummer class of round 1 (Lemma H1). Test: for t = -3 compute the first digit for R, 2R, R + P and for the points of the Frobenius table of round 1; it should be a quadratic function of the Kummer coordinates if the hunch is right.
- **U2** `HUNCH` The carry cocycle of Z_p and the sigma function of a formal group are the same construction (first non-trivial digit of a logarithm; Section 4.3). A precise form: the 5-adic height is the "carry" of the addition law of E_t against the denominators d. Test: express h_5(Q1 + Q2) - h_5(Q1) - h_5(Q2) modulo 5 through Fermat quotients of the three units u.
- **U3** `HUNCH` Theorem I has an analogue for every p with a rational p-isogeny whose kernel is not in the formal group (p = 3, 7 on X_1(3), X_1(7)): p h_p in Z_p. If so, the Mazur-Tate height on the universal curve over X_1(p) has a uniform denominator, and the quantity p h_p modulo p is a function on the modular curve.
- **U4** `HALF-PROOF` S is the surface of Elkies and Kumar for discriminant 5. Proved here: S contains the closure of the family of round 1 and both are irreducible surfaces, so they are equal; what is recalled and not checked is that their (g, h) are the same coordinates.
- **U5** `HUNCH` For the even sextic, a1^2 - 4a2 + 8p = 0 at every Frobenius of order 3 in the table (p = 3, 11, 17, 23): the trace in Z[phi] is rational there. If this holds for all such p it reflects an inner twist or a congruence between the two conjugate eigenvalue systems, and would give the newform a special shape. Test: more primes.

### 6.4 FAILED / REFUTED / NEGATIVE REGISTER

No row was added to `attacks/wave-20/ACTIVE_ERRATA.md`, because this seat may not edit tracked files. Row R1 qualifies a sentence of the round 2 brief and should be entered by the coordinator.

- **R1** `REFUTED` "Exact quadratic scaling verifies the canonical 5-adic height" (brief, Objective 1). Every h_s is quadratic (Lemma Q); the verifier passes the scaling test with s + 1. Scope: all elliptic curves with good ordinary reduction, all p. The correct tests are integrality of sigma and the isogeny identity.
- **R2** `BARRIER` "The 5-adic height gives a lower bound comparable with the real canonical height." No: v_5(h_5) >= -1 is an upper bound on the 5-adic size, the size tends to 0 along 5^k R, and the seven rows show no relation to the real height or to log|Delta_t|. Scope: no impossibility theorem; the statement is that this object supplies none.
- **R3** `REFUTED` "The carry mass bounds c by the radical of abc." Counterexample 5 + 27 = 32: the carries sit at 2, 7, 29, 31. Scope: this kills the direct use; kappa_p(a,b) >= v_p(c) is the only general relation found.
- **R4** `BARRIER` "The characteristic 0 invariant narrows the interval [0.918296 y, y]." It identifies the lower endpoint as a carry density and excludes nothing above it.
- **R5** `REFUTED` My first guess for Lemma F, h = -q_5(u) modulo 5 without the term (a_1/2)(t_Q/5), fails on four of the seven curves; it holds only when a_1 or t_Q/5 vanishes modulo 5.
- **R6** `REFUTED` Determining s digit by digit at one fixed degree: at degree 31 no residue modulo 5 passes, because integrality to degree 31 needs s modulo 125. The degrees must grow with the digit (7, 11, 31).
- **R7** `BARRIER` Proposition M does not decide whether A, B or Theta is a vector of orders of vanishing; that is Artin holomorphy for the totally real A_5 field of the even sextic, untouched.

### 6.5 DO-NOT-REDO & KILL CRITERIA

- Do not use quadratic scaling as a certificate of a p-adic height computation.
- Do not look for a lower bound of the Lang-Silverman type in the 5-adic height of E_t.
- Do not re-test the multiplication on J(C_even) at more primes: it is proved (subject to C2).
- Do not use carries to bound the radical.
- IF the isogeny identity of Theorem I fails on a new curve at full precision, THEN the Velu model, the constant s'' or the cited functoriality is wrong: stop and audit C1 before using L2.
- IF a point R with t(t^2 - 11t - 1) squarefree and v_5(h_5(R)) < -1 is found, THEN Theorem I is false.
- IF the invariants of some C_{t,a} are found off S, THEN the degree bounds of Theorem S (a) were misapplied: recheck the grid sizes 17 x 5 and 49 x 13.
- IF an audit finds an error in Theorem P1 of round 1, THEN Theorem E falls back to numeric status (the surface equation remains an exact fact about the family).
- IF a prime p with Frobenius of order 3 and (a1, a2) not (even, odd) is found for the even sextic, THEN Proposition M (c) is false.
- IF the first digit of 5 h_5 on E_{-3} is not a quadratic function of the Kummer coordinates of round 1, THEN drop U1.

## 7. Baton for round 3

```text
(a) OBJECTS.  As in round 1, plus:
    E'' = E_t/<P>: y^2 + (1-t)xy - ty = x^3 - t x^2 - 5(t^3+2t^2-t) x - ((1-t)^2-4t)(t^3+2t^2-t) - 7(2t^4+t^3+t^2),
    discriminant t (t^2-11t-1)^5, psi: E_t -> E'' with x-coordinate X_t.
    Surface S: w^2 = I4, I10 L = 4 m^2, L = (I2-8w)/6, m = I6/36 - w^3/12 - w^2 L/18  (Igusa-Clebsch invariants).
    C_even: (I2,I4,I6,I10) = (23816, 17859076, 120391960328, 4572891418624), I10 = 2^12 33413^2.
(b) PROVED.
 1. sigma_s = sigma_W(z) exp(s z^2/2): every h_s = (1/5) log_5(sigma_s/d) is quadratic.  Canonical: s = E_2/12,
    fixed by 5-integrality of sigma_s (degrees 7, 11, 31 for digits 1, 2, 3) or by
    E_2 = (854513/253) E_22/E_4^5 + 5 E_6^5/E_4^7 (mod 25).
 2. h_5 on E'' at psi(R) = 5 h_5(R); 2 psi(R) is in the formal group at 5 and non-singular at all bad primes
    (t(t^2-11t-1) squarefree); hence 5 h_5(R) in Z_5 for every R.
 3. First digit: h_5(Q) = -q_5(t_Q/d_Q) + (a_1/2)(t_Q/5) mod 5 for Q in the formal group.
 4. E_{-3}, R = (-6,12): 5 h_5(R) = 42 mod 125 (s = 25, s'' = 80 mod 125; m = 10, n = 2).
 5. All C_{t,a} lie on S and are dense in it; curves on S have T with T^2 + T - 1 = 0.
 6. C_even: End = Z[phi], defined over Q.  Frobenius order 1,2 / 3 / 5  <=>  (a1,a2) mod 2 = (0,0)/(0,1)/(1,1).
    A - B = 1 - (1-V)(1-V') = H^1 - T mod 2, value at Frobenius = N_f(p) - N_g(p) - 1 = -3 [order 3].
 7. sum_p kappa_p(a,b) log p = log C(c,a) in [c h(a/c) - log(c+1), c h(a/c)];  e_a e_b = C(a+b,a) e_(a+b) in
    the symmetric part of the powers of W_3; over F_p it splits into Frobenius copies.
(c) OPEN.
 Q1, Q2, Q5, Q7, Q8, Q9 of the earlier batons, unchanged.
 Q11. Is the first digit of 5 h_5 on E_t a quadratic function of the Kummer class of R in H^1(Q, E[5])?
 Q12. Does p h_p in Z_p hold on X_1(3) and X_1(7) by the same argument?
 Q13. Level and newform of J(C_even); is the trace rational at every Frobenius of order 3?
 Q14. Construct T on J(C_even)[2] and compute the labelled F_4-trace at primes of order 5.
```

## 8. Validation and hygiene

- Verifier: `python3 -B attacks/checks/fable52_w21_foundational_epoch2_r2_check.py` prints 57 of 57 checks passed, 18 of 18 mutations rejected, in 1.3 s (stages G 17, H 11, K 10, Z 19). `--json` adds the tables quoted here. SHA-256 of the verifier: `5e6793c800838faee7325daef73a911b40c358fea1a687cae340bcbfbe5d1083`.
- Exact arithmetic throughout stages G, H, K, except: the real heights (floating point logarithm of an exact integer) and the entropy bounds (floating point logarithms of exact integers, with a margin of 1e-9).
- 5-adic precision: s and s'' are known modulo 125; 5 h(mR) is computed modulo 5^7 on E_t and modulo 5^5 on E''; 5 h_5(R) is therefore known modulo 5^4 and quoted modulo 5^3.
- Not run: `tools/land_result.py --preflight` (the brief leaves it to the joint landing). Its privacy pattern and the whitespace rules were applied to the three deliverables by the build script, and the inbox card was dry-run through `validate_wiki.entry` and the canonical Markdown check.
- Files opened besides the inputs named at the top: my own procedure notes from earlier sessions; my round 1 report, verifier, inbox card template and build script; `tools/land_result.py` and `wiki/tools/validate_wiki.py` through the build script only. The repository HEAD moved twice during the round (my round 1 files were landed by the coordinator); I read no commit content.
- Exploration scripts are kept outside the repository in the agent scratch volume. Nothing was deleted. One exploration run took 4.4 s; every later script and the verifier stay below 1.5 s.
- Disagreement with the brief: quadratic scaling is not a test of canonicity (row R1); and E_t has good reduction at 5, so there is no 5-adic Tate period to compare with (Section 2.6).

```yaml
completion_record:
  proved: "Lemma Q [theorem|unchecked|universal]: every sigma-height h_s is quadratic, so scaling cannot certify the canonical 5-adic height. Theorem I [theorem|unchecked|class]: on E_t (t not 0, 3 mod 5, t(t^2-11t-1) squarefree) h_5 on E_t/<P> at psi(R) is 5 h_5(R) and 5 h_5(R) is in Z_5. Lemma F [theorem|unchecked|universal]: first digit of h_5 is a Fermat quotient. E_{-3}, R=(-6,12): 5 h_5(R) = 42 mod 125 [theorem|unchecked|instance]. Theorem S [theorem|unchecked|class]: all C_{t,a} lie on an explicit surface in Igusa-Clebsch invariants and fill it. Theorem E [theorem|unchecked|instance]: End J(C_even) = Z[phi], defined over Q. Proposition M [theorem|unchecked|instance]: A - B = 1 - (1-V)(1-V') = H^1 - T mod 2, detected by the F_4-trace of Frobenius. Theorem K [theorem|unchecked|universal]: entropy equals total carry mass, with explicit error."
  open_assumptions: "C1 functoriality of the Mazur-Tate height under isogeny cited from memory; C2 Theorems S(c) and E rest on Theorem P1 of round 1 (unaudited hand proof); C4 level of J(C_even) not computed; C6 labelled F_4-trace not computed."
  hunches: "U1 first digit of 5 h_5 as a quadratic function of the Kummer class of round 1; U2 carries and sigma functions as one construction; U3 p h_p integral on X_1(3), X_1(7); U4 S is the Elkies-Kumar surface in their coordinates; U5 rational traces at Frobenius of order 3 on C_even."
  refuted: "R1 quadratic scaling as a certificate of canonicity (passes with s + 1); R2 barrier: no lower bound from the 5-adic height; R3 carry mass does not bound the radical (5 + 27 = 32); R4 barrier: the carry invariant does not narrow the interval of round 1; R5 first-digit formula without the a_1 term; R6 fixed-degree digit search; R7 barrier: Proposition M does not decide vanishing orders."
  do_not_redo: "No quadratic-scaling certificates; no Lang-Silverman lower bound from h_5 on E_t; no further prime tests of RM on C_even; no radical bounds from carries. IF the isogeny identity fails at full precision THEN audit C1. IF v_5(h_5(R)) < -1 with squarefree t(t^2-11t-1) THEN Theorem I is false. IF Theorem P1 fails audit THEN Theorem E is numeric again."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM - one uniform integrality theorem for the 5-adic height on the incumbent family, one test curve upgraded from numeric to proved with an explicit separating invariant, one arithmetic reading of the spectral constant; no anchor moved."
  audit_needed: "Theorem I (a) citation and part (b) at non-split primes; Theorem S degree bounds and part (c); Theorem E (b) Honda-Tate step; Theorem P1 of round 1."
  next_attack: "Round 3: test U1 on E_{-3} (first digit of 5 h_5 against the Kummer coordinates of round 1), and construct T on J(C_even)[2] to label the F_4-trace."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_w21_foundational_epoch2_r2.md 0111867307ee30012e47ca72331916349e028f71b5846660ba398e13a401286e"
    verifier: "attacks/checks/fable52_w21_foundational_epoch2_r2_check.py 5e6793c800838faee7325daef73a911b40c358fea1a687cae340bcbfbe5d1083"
    inbox: "wiki/inbox/20261213-181500_fable52-w21_foundational-epoch2-r2_e202.md 6720c6080bcc9bb8ea7ae9742d0e0da7ee116c022adae5def492ec4b079b162c"
```
