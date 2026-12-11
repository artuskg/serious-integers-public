# High-quality abc triples, old/new congruences and the twelfth-power height

At \(1+4374=4375\), the radical is 210, the conductor is 3360 and the modular degree is \(107520=2^{10}\cdot3\cdot5\cdot7\). The Fourier congruence number is twice the degree. The 3 and 5 occur inside the newspace, while 7 comes from level 1120. At \(1+512=513\), both odd degree primes come from lower levels in the classical Fourier order. At \(1+2400=2401\) and \(49+576=625\), different Frey curves give the **same optimal quotient** and the same degree 128. Quality alone singles out no primary factor.

For squarefree Frey conductors the old/new branch index \(u\) in each of the three integral realizations below satisfies
\[
 u\ \mid\ 96^{|P|}\prod_{p\in P}v_p(\Delta_F),\qquad
 u^{\rm odd}\ \mid\ 3^{|P|}\prod_{p\in P}v_p(\Delta_F)^{\rm odd}.
\]
Here \(n^{\rm odd}=n/2^{v_2(n)}\) and \(P\) is the set of level primes at which oldforms are removed. The proof uses Galois traces on the *whole* lower space at each prime and works at the residue characteristic, including 2. Both bounds are \(c^{o(1)}\), and \(u\ll_\epsilon N^{8/3+\epsilon}\). Thus a fixed power-law abc failure forces the **new-to-new denominator** to grow at least as \(N^{2+\delta-o(1)}\). Which part of that denominator grows, dyadic or odd, remains open. The constant 2 proposed for the optimal geometric component order is false. The sharp multiplier over this family is 8.

The reference commit is `0d94629e85b393e7431e94fbc30f856ea9bf2246`. The independent archive digest is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. All 41 regular members match their pinned blobs and working copies. The new results are paper proofs and arithmetic computations. [Verifier](../checks/astra_w19_z5_high_quality_abc_congruence_anatomy_check.py) · [Integral conventions](../wave-17/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge.md) · [Twelfth-power theorem, equation (5)](astra_w19_global_e6_faltings_and_nonlinear_artin.md)

## 1. The family and its integral realizations

Write \(F\) for a Frey curve, \(O\) for its optimal quotient, \(R=\operatorname{rad}(abc)\), \(q=\log c/\log R\), and \(N\) for the conductor. The semistable census is exhaustive for \(0<a<b,\ c\le5000,\ 16\mid abc,\ N\le390,\ c^{20}>R^{21}\). Three separately selected additive controls give 18 triples in 16 distinct optimal classes. Additional comparisons in §3 are outside the census. These choices make no population-frequency assertion.

Start with \(y^2=x(x-A)(x+B)\), choosing a signed permutation with \(B\) even and \(A\equiv3\bmod4\). The verifier fixes the first such permutation in the displayed program order. For the two \(v_2=1\) controls it gives the original positive convention \(x(x-a)(x+b)\) up to translation. For \(1+8=9\) it gives the twist with \(N=24\). The positive, unnormalized equation for that triple has \(N=48\). A sign matters at 2. For \(k=v_2(abc)\ge4\), substituting \(x=4X,\ y=8Y+4X\) gives
\[
 [1,(B-A-1)/4,0,-AB/16,0],\qquad
 \Delta_F=(abc)^2/256,\qquad c_4=A^2+AB+B^2 .
\]
At any prime dividing \(\Delta_F\), \(c_4\) is a unit by primitivity. This proves minimality and multiplicative reduction there. At the other primes the discriminant is a unit. Consequently \(N=R\) if \(k\ge5\), and \(N=R/2\) if \(k=4\). Signed raw equations and integral minimal changes at the three additive controls are checked by Tate's algorithm. At 2 their Frey types are respectively III, III, and III* for \(b=4374,242,8\), with conductor exponents \(5,5,3\). PARI's Kodaira code \(-3\) means III*. The rational 2-torsion is a statement about \(F[2]\) over the ground field. It need not give four smooth rational points on each special fibre or full rational 2-torsion on \(O\).

**Homology.** On \(H=H_1(X_0(N),\mathbb Z)\), the canonical integral Frey cohomology lattice is primitive of rank two. Its alternating cup product has elementary block \(m_f J\), by optimality, principal polarizations and \(\pi\pi^\vee=[m_f]\). The dual evaluation \(Q:H\longrightarrow\mathbb Z^2\) is surjective. Let \(K\) be the saturated joint kernel of both degeneracy pushforwards at each \(p\mid N\). If \(QK\) has Smith factors \(s\mid t\), the projector denominator on \(K\) is \(m_f/s\). Thus \(m_f=1\cdot s\cdot(m_f/s)\) in this realization. The order of the old image quotient is \(st\) and its exponent is \(t\). These integers serve different purposes.

**Fourier order.** For the full integral Hecke algebra on cusp forms, including \(U_p\), let \(r_f\) be the denominator of the Frey idempotent. Let \(r_n\) be its denominator on the newspace. The old/new multiplier is \(u_F=r_f/r_n\). Agashe–Ribet–Stein, Theorem 2.2, gives \(m_f\mid r_f\) and equality of valuations at \(\ell^2\nmid N\). In particular \(m_f=r_f\) for squarefree \(N\). For the two higher-level additive controls, \(r_f=2m_f\). [Agashe–Ribet–Stein](https://wstein.org/papers/ars-congruence/current.pdf)

**Discriminant-two Brandt module.** This model applies when \(2\parallel N\) here. For the degree-zero supersingular vertex lattice \(X\) and its integral new lattice \(K_B\), let \(v\) be the primitive Frey line, \(U=b(v,v)\), \(g=\gcd b(v,X)\), \(h=\gcd b(v,K_B)\). The pairing weights are the projective stabilizer orders. The toric character comparison gives
\[
 m_f=(c_{2,O}^{\rm geom}/g)\,(h/g)\,(U/h).
\]
The first factor is the component correction. The last two are the old/new and new-to-new branch indices in this lattice. Its old primes are the odd divisors of \(N\). At good or additive 2 the homology factorization supplies a unit component multiplier and two integral factors. In particular, interpreting \(m_f/r_f=1/2\) as a geometric component correction would give a false integer identity. [Conrad–Stein, §8](https://wstein.org/papers/compgrp/compgrp.pdf) · [Pinned monodromy comparison](../wave-17/astra_w17_axiomd_oldnew_vs_newnew.md)

## 2. Exact census

| Triple | Quality | R | N | Frey orbit | m (primary split) | r | F old × new | H (s,t) × new | B comp × old × new |
|---|---|---|---|---|---|---|---|---|---|
| 1+4374=4375 | 1.567887 | 210 | 3360 | 3360/8 | 107520 (2^10 × 105) | 215040 | 448 × 480 | (896,896) × 120 | — |
| 1+2400=2401 | 1.455673 | 210 | 210 | 210/5 | 128 (2^7 × 1) | 128 | 64 × 2 | (64,64) × 2 | 16 × 4 × 2 |
| 3+125=128 | 1.426565 | 30 | 30 | 30/1 | 2 (2^1 × 1) | 2 | 2 × 1 | (2,2) × 1 | 2 × 1 × 1 |
| 625+2048=2673 | 1.360723 | 330 | 330 | 330/3 | 2240 (2^6 × 35) | 2240 | 1120 × 2 | (1120,1120) × 2 | 28 × 40 × 2 |
| 1+512=513 | 1.317571 | 114 | 114 | 114/2 | 60 (2^2 × 15) | 60 | 30 × 2 | (30,30) × 2 | 10 × 3 × 2 |
| 1+242=243 | 1.311101 | 66 | 1056 | 1056/10 | 1920 (2^7 × 15) | 3840 | 40 × 96 | (80,160) × 24 | — |
| 5+1024=1029 | 1.297214 | 210 | 210 | 210/2 | 96 (2^5 × 3) | 96 | 48 × 2 | (48,48) × 2 | 8 × 6 × 2 |
| 1+80=81 | 1.292030 | 30 | 15 | 15/1 | 1 (2^0 × 1) | 1 | 1 × 1 | (1,1) × 1 | — |
| 13+243=256 | 1.272790 | 78 | 78 | 78/1 | 40 (2^3 × 5) | 40 | 40 × 1 | (40,40) × 1 | 8 × 5 × 1 |
| 1+8=9 | 1.226294 | 6 | 24 | 24/1 | 1 (2^0 × 1) | 1 | 1 × 1 | (1,1) × 1 | — |
| 1+288=289 | 1.225181 | 102 | 102 | 102/3 | 16 (2^4 × 1) | 16 | 8 × 2 | (8,8) × 2 | 8 × 2 × 1 |
| 49+576=625 | 1.203969 | 210 | 210 | 210/5 | 128 (2^7 × 1) | 128 | 64 × 2 | (64,64) × 2 | 16 × 4 × 2 |
| 169+343=512 | 1.198754 | 182 | 182 | 182/3 | 180 (2^2 × 45) | 180 | 60 × 3 | (60,60) × 3 | 10 × 6 × 3 |
| 32+49=81 | 1.175719 | 42 | 42 | 42/1 | 4 (2^2 × 1) | 4 | 4 × 1 | (4,4) × 1 | 2 × 2 × 1 |
| 25+704=729 | 1.136673 | 330 | 330 | 330/4 | 192 (2^6 × 3) | 192 | 96 × 2 | (96,96) × 2 | 16 × 6 × 2 |
| 1+63=64 | 1.112694 | 42 | 42 | 42/1 | 4 (2^2 × 1) | 4 | 4 × 1 | (4,4) × 1 | 2 × 2 × 1 |
| 32+343=375 | 1.108436 | 210 | 210 | 210/4 | 48 (2^4 × 3) | 48 | 24 × 2 | (24,24) × 2 | 12 × 2 × 2 |
| 1+624=625 | 1.079047 | 390 | 195 | 195/1 | 24 (2^3 × 3) | 24 | 4 × 6 | (4,8) × 6 | — |

Here \(m=2^v d\) with \(d\) odd. The columns \(F,H,B\) use the three definitions above. The two numbers in parentheses under \(H\) give the Smith factors of \(QK\). The following number is the new denominator. A dash under \(B\) denotes good or additive reduction at 2. At 3360 the modular-degree factorization on homology is \(1\cdot896\cdot120=107520\), while Fourier gives \(448\cdot480=215040\). The following table gives the odd part of each Fourier and Brandt factor separately. Dividing each integer in the first table by its corresponding odd part gives its exact 2-primary part.

| Triple | Fourier odd (old, new) | Homology odd (old, new) | Brandt odd (comp, old, new) |
|---|---|---|---|
| 1+4374=4375 | 7 × 15 | 7 × 15 | — |
| 1+2400=2401 | 1 × 1 | 1 × 1 | 1 × 1 × 1 |
| 3+125=128 | 1 × 1 | 1 × 1 | 1 × 1 × 1 |
| 625+2048=2673 | 35 × 1 | 35 × 1 | 7 × 5 × 1 |
| 1+512=513 | 15 × 1 | 15 × 1 | 5 × 3 × 1 |
| 1+242=243 | 5 × 3 | 5 × 3 | — |
| 5+1024=1029 | 3 × 1 | 3 × 1 | 1 × 3 × 1 |
| 1+80=81 | 1 × 1 | 1 × 1 | — |
| 13+243=256 | 5 × 1 | 5 × 1 | 1 × 5 × 1 |
| 1+8=9 | 1 × 1 | 1 × 1 | — |
| 1+288=289 | 1 × 1 | 1 × 1 | 1 × 1 × 1 |
| 49+576=625 | 1 × 1 | 1 × 1 | 1 × 1 × 1 |
| 169+343=512 | 15 × 3 | 15 × 3 | 5 × 3 × 3 |
| 32+49=81 | 1 × 1 | 1 × 1 | 1 × 1 × 1 |
| 25+704=729 | 3 × 1 | 3 × 1 | 1 × 3 × 1 |
| 1+63=64 | 1 × 1 | 1 × 1 | 1 × 1 × 1 |
| 32+343=375 | 3 × 1 | 3 × 1 | 3 × 1 × 1 |
| 1+624=625 | 1 × 3 | 1 × 3 | — |

**Models and periods.** Five entries specify the standard integral Weierstrass coefficients \([a_1,a_2,a_3,a_4,a_6]\). The reduced models below identify classes without external labels. The isogeny column gives the minimal degree \(F\to O\) and the number of rational isomorphism classes in the isogeny class. The verifier's `--details` output gives every class representative, its degree from \(F\), its two period-lattice Smith invariants, the exact discriminants, all local Frey data, and the Brandt \(U,g,h,c_{2,O}^{\rm geom}\).

| Triple | Minimal Frey model | Minimal optimal model | degree / class size | g / new dimension |
|---|---|---|---|---|
| 1+4374=4375 | [0,-1,0,-6378750,6202979352] | [0,-1,0,-6378750,6202979352] | 1 / 4 | 737 / 48 |
| 1+2400=2401 | [1,0,0,-120050,-16020000] | [1,0,0,210,900] | 8 / 8 | 41 / 5 |
| 3+125=128 | [1,0,1,-334,-2368] | [1,0,1,1,2] | 6 / 8 | 3 / 1 |
| 625+2048=2673 | [1,1,1,-122186,-12872617] | [1,1,1,-40266,2921559] | 2 / 4 | 65 / 5 |
| 1+512=513 | [1,1,1,-5472,-158079] | [1,1,1,-352,-2431] | 2 / 4 | 17 / 3 |
| 1+242=243 | [0,1,0,-19602,1049760] | [0,1,0,-19602,1049760] | 1 / 4 | 177 / 20 |
| 5+1024=1029 | [1,0,1,-21953,-1253644] | [1,0,1,-498,4228] | 6 / 8 | 41 / 5 |
| 1+80=81 | [1,1,1,-135,-660] | [1,1,1,-10,-10] | 2 / 8 | 1 / 1 |
| 13+243=256 | [1,1,0,-1299,17325] | [1,1,0,-19,685] | 2 / 4 | 11 / 1 |
| 1+8=9 | [0,-1,0,-24,-36] | [0,-1,0,-4,4] | 2 / 6 | 1 / 1 |
| 1+288=289 | [1,0,0,-1734,-27936] | [1,0,0,-34,68] | 4 / 6 | 15 / 3 |
| 49+576=625 | [1,0,0,-7550,-247500] | [1,0,0,210,900] | 4 / 8 | 41 / 5 |
| 169+343=512 | [1,-1,1,-4254,59693] | [1,-1,1,866,6445] | 2 / 4 | 25 / 5 |
| 32+49=81 | [1,1,1,-104,101] | [1,1,1,-4,5] | 4 / 6 | 5 / 1 |
| 25+704=729 | [1,1,1,-10705,-429025] | [1,1,1,255,255] | 4 / 6 | 65 / 5 |
| 1+63=64 | [1,1,1,-84,261] | [1,1,1,-4,5] | 2 / 6 | 5 / 1 |
| 32+343=375 | [1,0,0,-2701,-52819] | [1,0,0,-41,-39] | 6 / 8 | 41 / 5 |
| 1+624=625 | [1,0,0,-8125,-282568] | [1,0,0,-110,435] | 8 / 8 | 25 / 7 |

Each height column is exactly \(\frac1{12}h_{\mathbb Q}^{\rm fix}(E^{12})=-\frac12\log A(E)-\frac1{12}\log J_E\), with \(J_E=\gcd(|\Delta_E|,|c_4(E)|^3)\). The integer \(J_O\) and the optimal minimal model give the exact formula, independently of displayed rounding. For \(F\), the two complete elliptic integrals in §6 give an exact closed expression for its area. Section 6 also gives the discriminant expression for the optimal area. \(L\) is the primitive unitary symmetric square at 1.

| Triple | A(O) | L(1, Sym² f) | J(O) | H(O)/12 | H(F)/12 |
|---|---|---|---|---|---|
| 1+4374=4375 | 0.008011895251498157 | 1.610887120860004 | 64 | 2.066840377327944 | 2.066840377327944 |
| 1+2400=2401 | 0.4420774829166794 | 1.693046701895323 | 1 | 0.4081350557756724 | 1.44785582661559 |
| 3+125=128 | 3.882870421038319 | 1.626452958610012 | 1 | -0.6782873396776485 | 0.217592394936379 |
| 625+2048=2673 | 0.04390030808660135 | 1.872326201457198 | 1 | 1.562916970503805 | 1.909490560783778 |
| 1+512=513 | 0.4419386506822891 | 1.461464440337753 | 1 | 0.4082921029496493 | 0.7548656932296219 |
| 1+242=243 | 0.1070551431301798 | 1.222995095224642 | 64 | 0.7706320201769726 | 0.7706320201769726 |
| 5+1024=1029 | 0.5947445086784822 | 1.708292552436289 | 1 | 0.2598116814164485 | 1.155691416030476 |
| 1+80=81 | 2.235701712617529 | 0.9364885434636465 | 1 | -0.4022775720828438 | -0.05570398180287113 |
| 13+243=256 | 0.5770300445714422 | 1.859275229667932 | 1 | 0.2749304717575957 | 0.6215040620375683 |
| 1+8=9 | 3.635347017931439 | 0.9517316237319142 | 256 | -1.107450406453154 | -0.8764013462665057 |
| 1+288=289 | 1.470033177695585 | 1.448861311868771 | 1 | -0.1926424851984457 | 0.5005046953614996 |
| 49+576=625 | 0.4420774829166794 | 1.693046701895323 | 1 | 0.4081350557756724 | 1.101282236335618 |
| 169+343=512 | 0.2200899014502508 | 1.36766930939092 | 1 | 0.7568595865729417 | 1.103433176852914 |
| 32+49=81 | 2.740367332264058 | 1.639831976986329 | 1 | -0.5040459871422248 | 0.1891011934177205 |
| 25+704=729 | 0.4299537193670135 | 1.571769537334711 | 1 | 0.4220388527330123 | 1.115186033292958 |
| 1+63=64 | 2.740367332264058 | 1.639831976986329 | 1 | -0.5040459871422248 | -0.1574723968622521 |
| 32+343=375 | 1.090738100740007 | 1.566470767668705 | 1 | -0.0434273118580754 | 0.8524524227559521 |
| 1+624=625 | 1.482536669736348 | 1.146468014848293 | 1 | -0.1968772933252567 | 0.8428434775146612 |

## 3. Congruence partners and matched controls

Partner identifiers \(D/i\) denote primitive Galois orbits of level \(D\), ordered first by coefficient-field degree, then lexicographically by the traces of \(a_1,\ldots,a_{\lfloor[\mathrm{SL}_2(\mathbb Z):\Gamma_0(D)]/6\rfloor}\). This distinguishes conjugate fields and rational forms alike. The list gives **all** other level-\(N\) orbits and **all** lower primitive orbits admitting a compatible stabilization at level \(N\) at the specified odd prime. It includes every census row with odd degree part greater than one. An empty same-level entry is meaningful even when that prime occurs in the modular degree.

| Triple | Prime | Other new orbits | Lower primitive orbits |
|---|---|---|---|
| 1+4374=4375 | 3 | 3360/9 | — |
| 1+4374=4375 | 5 | 3360/13 | — |
| 1+4374=4375 | 7 | — | 1120/16 |
| 625+2048=2673 | 5 | — | 110/3 |
| 625+2048=2673 | 7 | — | 165/1 |
| 1+512=513 | 3 | — | 38/2 |
| 1+512=513 | 5 | — | 57/1 |
| 1+242=243 | 3 | 1056/6 | — |
| 1+242=243 | 5 | — | 352/2 |
| 5+1024=1029 | 3 | — | 14/1 |
| 13+243=256 | 5 | — | 26/1 |
| 169+343=512 | 3 | 182/5 | 26/2 |
| 169+343=512 | 5 | — | 91/1 |
| 25+704=729 | 3 | — | 110/2 |
| 32+343=375 | 3 | — | 35/1 |
| 1+624=625 | 3 | 195/4 | — |

The shortest initial trace strings distinguishing the partners within their levels are listed below. All are rational except \(165/1\), whose coefficient field is \(\mathbb Q(\sqrt2)\).

| Partner | Degree | Traces beginning at a₁ |
|---|---|---|
| 14/1 | 1 | 1 |
| 26/1 | 1 | 1, -1 |
| 26/2 | 1 | 1, 1 |
| 35/1 | 1 | 1 |
| 38/2 | 1 | 1, 1 |
| 57/1 | 1 | 1, -2, -1 |
| 91/1 | 1 | 1, -2 |
| 110/2 | 1 | 1, 1, -1 |
| 110/3 | 1 | 1, 1, 1 |
| 165/1 | 2 | 2, -2 |
| 182/5 | 1 | 1, 1, 3 |
| 195/4 | 1 | 1, 2, 1, 2, 1 |
| 352/2 | 1 | 1, 0, -1, 0, -3 |
| 1056/6 | 1 | 1, 0, 1, 0, -4 |
| 1120/16 | 1 | 1, 0, 3, 0, 1 |
| 3360/9 | 1 | 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -4, 0, 6 |
| 3360/13 | 1 | 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 6 |

At \(N=114\) the classical old/new multiplier is 30. On the discriminant-two lattice the factor 5 is geometric and the factor 3 is old. At \(N=78\) the newspace has dimension one, so an odd same-level congruence is impossible. The prime 5 lowers to level 26. At \(N=182\) the level-182 and level-26 partners at 3 coexist. The powers in an integral order can accumulate across constituents. A partner modulo \(\ell\) alone does not measure the depth of a congruence.

| Additional triple | Quality | N | Orbit | m (primary split) | F old × new | A(O) | L(1, Sym² f) |
|---|---|---|---|---|---|---|---|
| 5+27=32 | 1.018975 | 30 | 30/1 | 2 (2^1 × 1) | 2 × 1 | 3.882870421038319 | 1.626452958610012 |
| 1+224=225 | 1.012903 | 210 | 210/3 | 32 (2^5 × 1) | 16 × 2 | 1.832949985213407 | 1.754935530040064 |
| 32+243=275 | 0.968560 | 330 | 330/1 | 160 (2^5 × 5) | 80 × 2 | 0.4725209753517264 | 1.43948453317049 |
| 9+16=25 | 0.946395 | 15 | 15/1 | 1 (2^0 × 1) | 1 × 1 | 2.235701712617529 | 0.9364885434636465 |
| 17+64=81 | 0.950157 | 102 | 102/3 | 16 (2^4 × 1) | 8 × 2 | 1.470033177695585 | 1.448861311868771 |
| 1+48=49 | 1.041242 | 21 | 21/1 | 1 (2^0 × 1) | 1 × 1 | 3.448307718548508 | 1.031731256753236 |
| 81+544=625 | 1.032616 | 510 | 510/5 | 128 (2^7 × 1) | 32 × 4 | 0.8180015630300838 | 1.289952728365317 |
| 81+175=256 | 1.037042 | 210 | 210/5 | 128 (2^7 × 1) | 64 × 2 | 0.4420774829166794 | 1.693046701895323 |

At \(N=30\), qualities 1.019 and 1.427 give the identical optimal curve, \(m=2\), area and \(L\)-value. At \(N=210\), qualities 1.037, 1.204 and 1.456 also give the identical quotient. Another class there has \(m=32\) at \(q=1.013\), while the \(q=1.297\) class has \(m=96\) with the same dyadic exponent 5 and an extra odd old factor 3. At \(N=330\) the high and low rows have degrees 2240 and 160. Their ratio 14 comprises one additional power of 2 and a factor 7. At fixed \(N=210\), \(v_2(m)\) ranges from 4 to 7 with \(\omega(N)=4\). Across these pairs the factors can change or agree exactly. Neither \(\omega(N)\) nor \(q\) alone identifies them, and \(\log c\) is not a monotone predictor. The period and \(L\)-value enter the degree as \(L/A\). Asymptotically \(L\) is bounded between powers of \(\log N\), whereas inverse area carries the \(c\)-scale.

## 4. Components, optimal isogenies and the odd prime classification

For \(I_n\) reduction the geometric component order is \(n=v_p(\Delta_F)\). Frobenius acts by \(+1\) in the split case and by \(-1\) in the nonsplit case. Thus the rational Tamagawa number is \(n\) or \(\gcd(2,n)\), respectively. For \(3+125=128\), their products are 8 rational and 72 geometric. With \(\tau\) the divisor-counting function one always has
\[
 \prod_{p\mid N} c_p(F)\le\prod_{p\mid N}n_p
 \le \tau((abc)^2).
\]
Indeed \(n_p=2v_p(abc)\) at odd bad primes and \(n_2=2v_2(abc)-8\) if 2 is bad. The literal \(\tau(a b c^2)\) can fail even for the rational product. At \(81+175=256\) all four bad fibres split, with orders \(8,8,4,2\). Their product is 512, whereas \(\tau(a b c^2)=5\cdot3\cdot2\cdot17=510\).

**Sharp uniform isogeny constant for this family.** A rational isogeny of minimum degree \(d\) has cyclic kernel, since any noncyclic kernel in characteristic zero contains \(E[n]\) for some \(n>1\). The rational cyclic isogeny degrees over \(\mathbb Q\) belong to \(1,\ldots,19,21,25,27,37,43,67,163\). If \(d\) is even, prepend the dual of a 2-isogeny out of \(F\) along a different rational line from the first line of the kernel. The resulting isogeny has cyclic degree \(2d\), divisible by 4. If \(d\) is odd, prepend one 2-isogeny and append another along the image of a different line of \(F[2]\). After commuting the coprime odd part, the 2-primary composite is cyclic of degree 4. Thus \(4d\) is allowed. The extension argument applies to every rational cyclic isogeny out of \(F\). The degrees in the list divisible by 4 are \(4,8,12,16\), so \(d\le8\), and an odd prime-power cyclic kernel out of \(F\) has order at most 3. [Mazur, *Rational isogenies of prime degree*](https://doi.org/10.1007/BF01390348) · [Kenku, *On the number of Q-isomorphism classes of elliptic curves in each Q-isogeny class*](https://doi.org/10.1016/0022-314X(82)90025-7) · [Pastén, Lemma 6.8](https://arxiv.org/abs/1705.09251)

Isogeny followed by dual is multiplication by \(d\) on the two cyclic geometric component groups. The reduced numerator and denominator of \(n_p(O)/n_p(F)\) each divide \(d\). Hence \(c_{2,O}^{\rm geom}\le8n_2\le16\log_2 c\) at multiplicative 2. At \(81+544=625\) the two split orders are 2 and 16 at \(N=510\), attaining the multiplier 8. The high-quality row \(32+49=81\) already gives 2 and 8. At good 2 the geometric group has order one, so an inequality using \(v_2(\Delta_F)=0\) needs a separate good case. For all bad primes together, \(\prod c_p(O)\le8^{\omega(N)}\prod n_p(F)\). For an optimal semistable quotient the Manin constant is 1. Mazur and Abbes–Ullmo established earlier local cases, including the odd-prime case under the cited semistability hypotheses. Česnavičius proves \(v_p(c_f)=0\) whenever \(p^2\nmid N\), including 2. Edixhoven's more general restrictions on possible Manin primes do not by themselves give this entire dyadic assertion. [Česnavičius, Theorem 1.2 and historical account](https://arxiv.org/abs/1703.02951)

For a fully explicit size estimate set \(x=(abc)^2\), \(L=\log x>1\). Splitting primes at \(\sqrt L\) gives
\[
 \log\tau(x)\le\sqrt L\,\log(1+L/\log2)+2\log2\,L/\log L .
\]
There are at most \(\sqrt L\) small primes, and the sum of exponents at the large primes is at most \(2L/\log L\). Also \(2^{\omega(N)}\le\tau(x)\) and \(L\le6\log c\). These inequalities yield \(\exp(O(\log c/\log\log c))\) for all the component products and for the old/new bound below.

### A collective lower-level annihilator

Let \(\ell\) be a coefficient prime, let \(p\parallel N\), and put \(n_p=v_p(\Delta_F)\). Write \(s_\ell=0\) for \(\ell\ge5\), \(s_3=1\), \(s_2=5\). We prove that an element of the integral \(\ell\)-adic Hecke algebra, generated using good primes away from \(N\ell\), kills the entire \(p\)-old space and has Frey eigenvalue of valuation at most \(s_\ell+v_\ell(n_p)\). This controls simultaneous weak congruences as well as pairwise ones.

1. **Image of the Galois group.** On \(T_\ell F\) let \(A\) be the \(\mathbb Z_\ell\)-span of the Galois image. It is a closed subalgebra. For odd \(\ell\), complex conjugation has integral complementary rank-one idempotents \(e_+,e_-\) in \(A\). Choose the corresponding basis. If all lower-left entries of the group are multiples of \(\ell^b\), the first basis line gives a rational cyclic subgroup of order \(\ell^b\). The other basis line gives the corresponding upper-right bound. The rational isogeny bound above forces each off-diagonal content to be a unit for \(\ell\ge5\), and to divide 3 at \(\ell=3\). Multiplying group elements on both sides by the idempotents isolates each matrix entry. Thus \(A\supseteq\ell^{s_\ell}M_2(\mathbb Z_\ell)\). For \(\ell=2\), full rational \(F[2]\) gives \(C\equiv I\bmod2\) for complex conjugation \(C\). The two integral projectors \((I\pm C)/2\) split the *ambient* lattice, and \(2e_\pm\in A\). Each off-diagonal content divides 8 by the same cyclic-line argument. The products \((2e_i)g(2e_j)\) put \(32M_2(\mathbb Z_2)\) inside \(A\). This proves the stated loss 5 without a residual irreducibility assumption. At a curve with irreducible mod-3 image one may take \(s_3=0\) by the same argument.
2. **Traces.** Use the joint away-prime order on the Frey representation and \(V=T_\ell J_0(N/p)\). When the lower dimension is zero, the identity suffices. Otherwise this joint order is the image of the completed level-\(N\) away-prime Hecke algebra. The lower degeneracies transport its action, with repetitions allowed. On the rational Tate module use the weight-two newform decomposition into two-dimensional representations with common determinant the cyclotomic character. Each tuple of characteristic-zero traces at \(\sigma\in G_{\mathbb Q}\) belongs to the joint order because Chebotarev approximates it simultaneously by good-prime Hecke traces in every constituent, and the finite \(\mathbb Z_\ell\)-order is closed. Let \(I_p\) be the kernel of the projection to the lower order and \(\ell^k\mathbb Z_\ell=f(I_p)\). The ideal is nonzero by characteristic-zero multiplicity one. If \(k>0\), the Frey trace modulo \(\ell^k\) consequently factors through that lower order. [Eichler–Shimura and the newform Tate modules](https://doi.org/10.1007/978-0-387-27226-9)
3. **From traces to torsion.** For \(x\in\mathbb Z_\ell[G_{\mathbb Q}]\) acting as zero on \(V\), the constituent traces of \(gx\) vanish downstairs for every \(g\). Linearity in \(x\) and step 2 give \(\operatorname{tr}(\rho_F(g)\rho_F(x))=0\bmod\ell^k\). Testing on \(\ell^{s_\ell}\) times the matrix units shows \(\rho_F(x)=0\bmod\ell^t\), \(t=\max(0,k-s_\ell)\). To see explicitly why \(F[\ell^t]\) is a subquotient, put \(B=\mathrm{im}(\mathbb Z_\ell[G]\to\mathrm{End}(V))\). This lattice acts on \(F[\ell^t]\). Two copies of its left regular module surject onto that group by evaluation on a basis. The map embedding \(B\) into copies of \(V\) by the images of a \(\mathbb Z_\ell\)-basis of \(V\) is left \(G\)-equivariant. For sufficiently large \(j\), \(B\cap\ell^j\mathrm{End}(V)\subseteq\ell^t B\), by Smith normal form. Thus \(F[\ell^t]\) is a subquotient of copies of \(J_0(N/p)[\ell^j]\). No uniform bound on \(j\) is used. In particular an unrestricted determinant of a lower Hecke operator is unnecessary.
4. **The removed place, including \(p=\ell\).** The lower Jacobian has good reduction at \(p\). If \(p\ne\ell\), its torsion is unramified there and so is the subquotient. After an unramified extension splitting the torus, the Tate uniformization forces \(\ell^t\mid v_p(q_F)=n_p\). Indeed the valuation part of the Kummer extension of the Tate parameter gives the tame unipotent entry modulo \(\ell^t\). If \(p=\ell\), subgroups of the generic fibre extend by schematic closure in finite flat torsion over the DVR. The closure and its quotient are finite flat. Hence the Tate extension \(0\to\mu_{\ell^t}\to F[\ell^t]\to\mathbb Z/\ell^t\to0\) has a finite flat model. Let \(H\) be the closure of the multiplicative kernel and \(Q\) its quotient. The generic generator of \(Q\) extends to an integral point by properness. The generic character \(H\to\mu_{\ell^t}\) extends because it is a point of the finite flat Cartier dual \(H^D\). Push the fibre torsor over the generator along this character. It is an integral \(\mu_{\ell^t}\)-torsor with generic Kummer class \(q_F\), up to a unit power or inversion. As the DVR has trivial Picard group, its fppf Kummer classes come from units. Therefore \(\ell^t\mid n_p\) also here. This argument includes residue characteristic 2 without uniqueness of finite flat models. In all cases \(k\le s_\ell+v_\ell(n_p)\).
5. **Multiply before projecting.** Lift an element attaining \(k\) at each \(p\in P\) to the full completed integral order, and form the product \(S\). Each proper old constituent is killed by at least one factor. In the Fourier order lift \(r_ne_f\) from the newspace. Its product with \(S\) is \(f(S)r_ne_f\) in the full algebra. Thus \(v_\ell(u_F)\le\sum_{p\in P}(s_\ell+v_\ell n_p)\). In either integral lattice \(S\) takes all integral vectors into the saturated new lattice, so applying its new projector with cleared denominator gives the identical bound for the scalar homology or Brandt old/new multiplier. For the Brandt module the lower spectrum is a subset of the classical lower spectrum by Jacquet–Langlands. The result uses the classical annihilator on this integral Hecke module. In particular the argument controls the *branch* without bounding the joint old/new group of the entire space.

Consequently odd primes \(\ell\ge5\) are possible only when \(\ell\mid n_p\) for a removed prime. The same holds at irreducible 3. The only possible odd reducible exception is 3, with at most one extra valuation per removed prime. Multiplication gives the divisibilities at the beginning of the report. Pastén's Theorem 1.10 gives \(\prod_{p\mid abc}v_p(abc)\ll_\epsilon R^{8/3+\epsilon}\). Since \(\prod_{p\in P}n_p\le2^{|P|}\prod_{p\mid abc}v_p(abc)\), \(R\le2N\), and \(192^{\omega(N)}=N^{o(1)}\), the promised polynomial conductor bound follows too. High local multiplicity and odd Eisenstein congruences therefore cannot absorb a fixed power of \(c\). [Pastén, Theorem 1.10](https://arxiv.org/abs/1705.09251)

**Exact membership versus Ribet support.** For an actual individual lower orbit the compatible residual eigensystem satisfies the away-prime congruences and the bad-prime refinement equations in §7. An irreducible residual representation coming from level with \(p\) removed is unramified at \(p\ne\ell\), or finite flat of weight two at \(p=\ell\). For a Tate curve the divisibility above is necessary. Ribet lowering and its weight-two refinements concern existence under their hypotheses. The valuation of the branch quotient requires integral saturation. An exact necessary-and-sufficient decision for *every* \(\ell\), including 3, is \(v_\ell(r_f)>v_\ell(r_n)\) with the two Sturm column lattices in §7, or \(v_\ell(h)>v_\ell(g)\) with the saturated Brandt traces. These are finite integer matrix tests for any input, independent of an assumed pairwise depth. In \(3+125=128\), 3 divides the local orders at 2 and 5, yet the Fourier old/new index is 2. At \(N=510\), every individual Brandt lower-level intersection test for the previously certified dyadic class gives 1, while their combined index is 4. A nontrivial combined index still requires some common residual Hecke character downstairs. Disjoint residual supports would give an integral idempotent separating the branch from every old factor in the localized finite Hecke algebra. This is distinct from demanding a nontrivial *individual index*. [Ribet, *On modular representations arising from modular forms*](https://doi.org/10.1007/BF01231195) · [Pinned single-divisor and union computations at 510](../wave-17/astra_w17_axiomd_oldnew_vs_newnew.md)

The reducible exception occurs on a genuine census curve. For \(32+343=375\), the Frey-to-optimal cyclic isogeny has degree 6, so \(F[3]\) has a rational line. The unique lower primitive partner at 3 has level \(35=5\cdot7\). It omits 2 and 3, even though \(n_2=n_3=2\). The Fourier old part is \(24\) and the new part is 2. This single orbit shows why an irreducibility hypothesis is necessary before inferring divisibility at a removed prime from congruent traces.

For an explicit determinant-only version, take the full Sturm matrix \(C\), its target column \(b\), and the restricted new pair \((C_n,b_n)\) of §7. Let \(d(A)\) be the gcd of its maximal row-rank minors. The matrices here have full row rank. Put \(j(A,b)=d(A)/d([A\mid b])\). The index-of-lattices formula gives the exact test
\[
 \ell\mid u_F\quad\Longleftrightarrow\quad
 v_\ell j(C,b)>v_\ell j(C_n,b_n).
\]
For Brandt traces take integral coordinates on \(X\), the stacked trace matrix \(D\) of rank \(t\), and the covector \(\beta=b(v,-)\). If \(d_i\) is the \(i\)-th determinantal divisor, with \(d_0=1\), the exact test is \(v_\ell d_{t+1}([D;\beta])>v_\ell d_t(D)+v_\ell g\). Integer Smith coordinates give \(d_{t+1}([D;\beta])/d_t(D)=\gcd\beta(\ker_{\mathbb Z}D)\). These tests are sufficient as well as necessary, including for reducible residual representations.

## 5. Where a fixed-power abc failure must appear

Let \(x=a/c\le1/2\), \(Y=1+\log(c/a)\). Write \(K(x)=\int_0^{\pi/2}(1-x\sin^2 t)^{-1/2}dt\) with the parameter convention. The three real roots of the original cubic have outer separation \(c\) and gaps \(a,b\), up to interchange. Its primitive rectangular periods for \(dx/(2y)\) have lengths \(2K(x)/\sqrt c\) and \(2K(1-x)/\sqrt c\). The semistable minimal differential is twice the raw one, giving
\[
 A_F=16K(x)K(1-x)/c,\qquad
 \frac{8\pi}{3}\frac{Y}{c}\le A_F
       \le\frac{48\pi}{\sqrt2}\frac{Y}{c}.
\]
For the estimates, \(\pi/2\le K(x)\le\pi/\sqrt2\). On \(0\le t\le\pi/4\) the complementary integrand lies between \(1/\sqrt{t^2+x}\) and \(1/\sqrt{4t^2/\pi^2+x/2}\). On the remaining interval it is at most \(\sqrt2\). Integration gives \(Y/3\le K(1-x)\le3Y\). In an isogeny of degree \(d\le8\) write \(\psi^*\omega_O=t\omega_F\). Integrality for the dual gives \(|t|\mid d\) and \(A_O/A_F=t^2/d\in[1/8,8]\). The shape penalty is constant for balanced triples. For \(a/c\to0\) it grows as \(\log(16c/a)\), with \(A_F\sim4\pi\log(16c/a)/c\) from the standard \(K(1-x)\sim\frac12\log(16/x)\).

**Explicit analytic inputs.** For squarefree \(N\), \(Q=N^2\) is the symmetric-square conductor. In unitary normalization Watkins' Lemma 3.4 gives \(L(1)\ge0.033/\log Q\) for \(Q\ge142\), using the Goldfeld–Hoffstein–Lieman zero-free estimate in the Hoffstein–Lockhart framework. An elementary upper constant sufficient here is \(L(1)\le10(1+\log(3Q))^3\) for \(Q\ge142\). To see the upper bound put \(\eta=1/\log(3Q)<1/4\). On the right edge \(1+\eta\), Ramanujan and the bad Euler factors bound \(L\) by \(\zeta(1+\eta)^3\). On the left edge \(-\eta+it\), the functional equation introduces \(Q^{1/2+\eta}\) and three real gamma ratios with shifts \(1,1,2\). For \(z=(a-\eta+it)/2,\ h=1/2+\eta\), the beta integral gives
\[
 |\Gamma(z+h)/\Gamma(z)|\le |z|\,\Gamma(\Re z+h)/\Gamma(\Re z+1)
 \le2e(1+|t|/2).
\]
The numerator gamma on \([1,2]\) is at most one by log-convexity. Integrating on \([0,1]\) bounds the denominator below by \(1/(2e)\). The powers of \(\pi\) in these ratios decrease the bound. Multiplication by \(\exp((s-1)^2)\) gives a left-edge constant below 1400 after the factor \(Q^{1/2+\eta}\zeta(1+\eta)^3\), and right-edge constant \(e^{\eta^2}\). Three-lines at 1 gives the exponent \(\eta/(1+2\eta)\le1/6\) on the left constant and \(Q^{\eta/2}\le\sqrt e\). Using \(\zeta(1+\eta)\le1+1/\eta\) proves the displayed upper constant. [Watkins, Lemma 3.4](https://arxiv.org/abs/math/0408126) · [Hoffstein–Lockhart and appendix](https://doi.org/10.2307/2118543)

**Localization theorem.** For \(Q\ge142\), the period identity of §6 gives the simultaneous bounds
\[
 \frac{0.033\sqrt2}{768\pi^2}\frac{Nc}{Y\log Q}\ \le\
 m_f=r_f=u_Fr_n\ \le\ \frac{15}{\pi^2}\frac{Nc}{Y}
 (1+\log(3Q))^3 .
\]
In particular a family with unbounded \(N\) and \(c\ge N^{1+\delta}\), fixed \(\delta>0\), has \(r_f\gg_\delta N^{2+\delta}/\log N\) if \(a/c\) is bounded below (constant also depends on that lower bound), and \(r_f\gg_\delta N^{2+\delta}/(\log N)^2\) uniformly. For the latter use the increasing function \(c/(1+\log c)\) at \(c=N^{1+\delta}\). Divide the pointwise lower bound by \(96^{|P|}\prod n_p\) to bound \(r_n\) below. Its logarithm is at least \(\log N+(1-o(1))\log c-O(\log\log N)\). This gives \(r_n\ge N^{2+\delta-o(1)}\) along such a family. Uniformly in the subset of triples this means a bound \(\gg_{\delta,\epsilon}N^{2+\delta-\epsilon}\) for every fixed \(\epsilon>0\). The same statement holds for the absolute-homology new denominator and for the Brandt new denominator where that lattice applies, since its extra component multiplier is at most \(8n_2\). This exponent is a necessary consequence of the stated hypothesis. Existence of such an infinite family is open.

In particular \(\max(2^{v_2(r_n)},r_n^{\rm odd})\ge N^{1+\delta/2-o(1)}\). The product has the full super-quadratic exponent. A particular primary part is not selected by this argument. Full rational 2-torsion gives a uniform bound on the *old* loss at 2 as above. For the *entire degree* one obtains, using \(A_F\ge4\pi^2/c\),
\[
 v_2(m_f)\le\left\lfloor\log_2\!\left(\frac{10}{\pi^3}Nc(1+\log(3N^2))^3\right)\right\rfloor .
\]
Section 4 and \(N\le abc\le c^3/4\) give a bound linear in \(\log c\). Stewart–Yu's bound \(\log c\ll R^{1/3}(\log R)^3\) also gives a conductor-only estimate. In the opposite direction the Atkin–Lehner sign character has kernel of rank at least \(\omega(N)-1\). On the quotient curve this subgroup acts by translations through rational 2-torsion of rank at most two. Its translation kernel thus has order at least \(2^{\max(0,\omega(N)-3)}\) and its order divides the degree of the map from \(X_0(N)\). The resulting lower and upper bounds have different variables. We have no upper bound on the new dyadic depth depending only on \(\omega(N)\), nor an optimal asymptotic rate for it. The dyadic control \(131070=2\cdot3\cdot5\cdot17\cdot257\) has **five** distinct prime divisors. Its previously certified degree is \(2^{21}\cdot3\). It refutes the particular bound \(v_2(m_f)\le4\omega(N)\). [Pinned dyadic factorization](../wave-17/astra_w17_axiomd_oldnew_vs_newnew.md) · [Stewart–Yu, *On the abc conjecture, II*](https://doi.org/10.1215/S0012-7094-01-10815-6)

## 6. An exact modular degree and twelfth-power height identity

For any optimal elliptic quotient of \(J_0(N)\) let \(c_f>0\) be the Manin constant, \(L=L(1,\operatorname{Sym}^2 f)\) the *primitive*, unitary finite value and \(\mathcal B=\prod_{p^2\mid N}L_p(1,\operatorname{Sym}^2 f)\). For \(E\) in a minimal Néron frame write \(J_E=\prod p^{v_p(\Delta_E)-\max(0,-v_p(j_E))}\). The number \(J_E=\gcd(|\Delta_E|,|c_4(E)|^3)\) includes the finite discriminant drop at additive places. Put \(H_E=h_{\mathbb Q}^{\rm fix}(E^{12})\), in the archive metric \(i\omega\wedge\bar\omega/2\). The fixed-ground identity in the pinned Wave 19 report gives \(H_E=-6\log A_E-\log J_E\). Combining the pullback of the Néron differential with Rankin unfolding gives
\[
 \boxed{\ m_f A_O=\frac{c_f^2 N}{2\pi}\frac{L}{\mathcal B},\qquad
 m_f=\frac{c_f^2 N L}{2\pi\mathcal B}\exp(H_O/6)\,J_O^{1/6}\ } .
\]
For the original Frey curve, replace \(\exp(H_O/6)J_O^{1/6}\) by \((d/t^2)\exp(H_F/6)J_F^{1/6}\). This keeps track of the optimal isogeny explicitly. In the semistable case \(c_f=\mathcal B=J_F=J_O=1\).

For the local correction write \(\lambda_n=a_n/\sqrt n\), \(X=p^{-s}\). At good primes the squared-coefficient series is \((1+X)L_p(s)\). At \(p\parallel N\) it is \(L_p(s)\). At \(p^2\mid N\), \(a_{p^j}=0\) for every \(j\ge1\), so the local series is 1. Globally the ratio of \(\sum\lambda_n^2 n^{-s}\) to \(\zeta(s)L(s)/\zeta(2s)\) is \(\prod_{p\mid N}(1+p^{-s})^{-1}\prod_{p^2\mid N}L_p(s)^{-1}\). In the residue at 1 the first product cancels the index factors in \([\mathrm{SL}_2(\mathbb Z):\Gamma_0(N)]\). The unfolding gamma factor \(\Gamma(s+1)/(4\pi)^{s+1}\) and the Eisenstein residue \(3/(\pi[\mathrm{SL}_2:\Gamma_0(N)])\) give \(4\pi^2\|f\|^2=NL/(2\pi\mathcal B)\). The geometric pullback gives \(m_f A_O=4\pi^2c_f^2\|f\|^2\). Each of the three additive census rows has \(L_2(1)=1\). As a separate nontrivial local control, the quadratic twist by 5 of \([0,-1,1,-10,-20]\) has \(N=275\), \(L_5(1)=25/28\), hence multiplier \(28/25\) in the area formula. [Pinned squarefree unfolding](../wave-17/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge.md) · [Fixed-field height, equation (5)](astra_w19_global_e6_faltings_and_nonlinear_artin.md) · [Archive ground-field metric](../../statements_only/statements_only/LangSilvermanConjecture.lean#L86-L91)

For a reduced full period ratio \(\tau\), put \(y=\Im\tau\), \(q_\tau=e^{2\pi i\tau}\), \(D(\tau)=q_\tau\prod_{n\ge1}(1-q_\tau^n)^{24}\), and \(C(\tau)=(2\pi)^2y|D(\tau)|^{1/6}\). The discriminant identity is \(A_O=C(\tau)/|\Delta_O|^{1/6}\), including the shape at infinity. Thus the requested Szpiro ratio is exactly
\[
 \frac{\log|\Delta_O|}{\log N}
 =\frac{H_O+\log J_O+6\log C(\tau)}{\log N}
 =\frac{6}{\log N}\log\!\left(\frac{2\pi\,m_f\mathcal B\,C(\tau)}
                                         {c_f^2 N L}\right).
\]
The same discriminant formula \(H_F+\log J_F+6\log C(\tau_F)=\log|\Delta_F|\) applies to \(F\). On \(1+2^k=2^k+1,\ k\ge5\), \(A_F^{-1}/|\Delta_F|^{1/6}\gg c^{1/3}/\log c\) so retaining the shape is necessary. [Archive elliptic integral](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L89-L95)

## 7. How the finite certificates work

* **Arithmetic and optimality.** Tate minimization and local reduction start from signed integral equations. The verifier checks the full coordinate change and the invariants independently in Python. PARI enumerates the rational isogeny classes by isogenies and constructs the saturated integral two-dimensional Frey symbol space. An independent interval calculation certifies its optimal equation and Manin constant. Take two independent evaluations of an integral symbol basis on closed paths from infinity to \(\gamma\infty\), with bottom row \((D,d)\), top-left \(a\) and \(N\mid D\). The normalized cusp integral is the difference of two primitives at \((a+i)/D\) and \((-d+i)/D\). With \(r=e^{-2\pi/D}\), truncating after \(B\) gives absolute error at most \(4r^{B+1}/(1-r)\), since \(|a_n|\le d(n)\sqrt n\le2n\). Invert the exact two-by-two path matrix. Primitivity of the cohomology basis, checked on integral closed cycles, makes the resulting two periods a basis of the entire modular period lattice. Interval evaluation of \((2\pi/w)^k E_k(\tau)\) for \(k=4,6\) isolates its two integral Weierstrass invariants. They are integral because an optimal modular parametrization exists and its Manin constant is an integer. Of *all* the rational isogeny representatives, a unique pair \((O,c_f)\) satisfies \(c_4(\Lambda_f)=c_f^4 c_4(O), c_6(\Lambda_f)=c_f^6 c_6(O)\). On every row \(c_f=1\). This second determination checks the period normalization used by the modular-symbol library. [PARI modular symbols](https://pari.math.u-bordeaux.fr/dochtml/html/Modular_symbols.html) · [PARI elliptic curves](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html)
* **Integral homology.** The Manin \(S\)- and order-three relations and a spanning tree on cusps produce a basis of the absolute homology of rank \(2g\). Pairing the primitive two symbols has absolute determinant \(m_f^2\). Their evaluation \(Q\) on the basis is integral with Smith factors \((1,1)\). Both maps to \(H_1(X_0(N/p))\) are constructed for each \(p\mid N\), including \(p^2\mid N\). Elimination of unit pivots preserves the exact integral solution lattice. For a remaining independent rational chart with integral columns \(B\), dualizing the lattice spanned by its coordinate rows gives a basis \(K\) of the saturated kernel. The verifier checks its rank \(2\dim S_2^{\rm new}\) and the two Smith factors of \(QK\). Division of a relation by its content preserves its zero set over the integers. At toric 2 the independent Brandt computation enumerates supersingular divisors with their stabilizers, both traces for each odd lower prime, their saturated joint kernel and a primitive simultaneous Frey eigenline. It checks its predicted geometric component order against the optimal minimal discriminant. [Pinned integral constructions](../checks/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge_check.py)
* **Exact Fourier order.** For each \(D\mid N\), compute all primitive eigenform orbits, take rational power-basis coordinates, and include \(g(tz)\) for every \(t\mid N/D\). This is a rational basis of cusp forms after restriction of scalars. Its dimension is checked against the genus. Form the matrix whose columns evaluate the coefficient functionals through the ordinary Sturm bound. The coordinate functional \(e_f\) takes value 1 on the normalized Frey form and zero on every other chosen basis vector. The least multiple in the integer column lattice is the order denominator by the integral Hecke–Fourier pairing. Clearing denominators rowwise transports both vectors and lattice. The target row is already integral and primitive. The newspace uses only the rows \(D=N\). Ordinary Sturm applies integrally by clearing a minimal common denominator, reducing modulo a prime dividing it and using the congruence Sturm theorem. For the large levels Agashe–Ribet–Stein bounds the support by the primes dividing the cup-product degree and the primes whose square divides the conductor. For **every** such prime \(\ell\), the checker adjoins \(\ell^k I\) to the Sturm matrix until two successive full HNFs agree. Smith form then gives the actual local order, independently of the predicted odd depth. The full new HNF is computed over the integers. This prevents a finite working modulus from discarding a deeper elementary divisor.
* **Partners.** For each other orbit and each prime ideal over \(\ell\), require the same residue character at every good prime through Sturm. At \(p\mid N\), \(e=v_p(N)\), \(j=v_p(D)\), test the wanted \(U_p\)-value against \(X-a_p(g)\) if \(j=e\), \(X^{e-j}(X-a_p(g))\) if \(0<j<e\), and \(X^{e-1}(X^2-a_p(g)X+p)\) if \(j=0\). These are exactly the characteristic polynomials on the degeneracy spans. The choices of root at distinct primes can be made together over a residue field extension. Prime-power recursion and Sturm give sufficiency. The same prime ideal must pass all coefficient tests. The trace fingerprints identify the characteristic-zero partners. Their residual depths may differ from the aggregate index.
* **Archimedean verification.** The symmetric square is evaluated separately by its completed functional equation at motivic \(s=2\). It is never defined by the modular degree in the computation. The Frey AGM, the exact isogeny area ratio, the reduced-period discriminant product, and the separate symmetric-square value agree in the bridge with relative logarithmic discrepancies below \(10^{-46}\) at every row. Interval isolation of the modular invariants supplies a separate proof of the optimal model. Decimal \(L\)-values and heights are numerical evaluations of the exact expressions above. [PARI symmetric powers](https://pari.math.u-bordeaux.fr/dochtml/html/L-functions.html) · [Verifier](../checks/astra_w19_z5_high_quality_abc_congruence_anatomy_check.py)

## Gate C strength ledger

| Canonical anchor | Logical strength and benchmark |
|---|---|
| ANCHOR-ABC | A fixed-power failure on the semistable family implies the lower bounds in §5. The converse all-epsilon qualitative comparison from the earlier work uses a height bound on all Frey classes. The archive tower intercept remains open. |
| ANCHOR-AXD | The collective annihilator bounds the old/new branch and localizes the unresolved sharp exponent in the integral newspace. The unrestricted \(m_f\ll_\epsilon N^{2+\epsilon}\) and its dyadic benchmark remain open. |
| ANCHOR-ERH | The bridge uses the unconditional symmetric-square value bound near 1. It supplies no zero-free half-plane or F12 Weil-positivity result. |
| ANCHOR-ARTIN | Two-dimensional modular Tate representations give integral traces in §4. The even icosahedral Artin pair benchmark remains open. |
| ANCHOR-DED | The Euler calculation concerns one automorphic symmetric square. The nonnormal Dedekind quotient benchmark remains open. |
| ANCHOR-GEOM | The pinned degree-one identity at twelve gives the exact archimedean and finite terms in §6. A bound for heights of general abelian varieties or mixed period domains remains open. |

[Six anchor definitions](../../STRENGTH_LEDGER.md#L13-L23) · [Archive rational abc quantifiers](../../statements_only/statements_only/AbcInequalityRationals.lean#L40-L49)

## Universal Dual-List A — open questions and scope

1. A uniform conductor upper bound of exponent \(2+\epsilon\) for the new-to-new denominator would require information beyond lower-level inertia. The sharp odd versus dyadic split inside this new factor is unresolved.
2. The finite partner lists determine residual orbits, not individual congruences modulo the entire higher prime powers of a Hecke order. The level-510 union rules out interpreting the exponent as a product of individually visible branch depths.
3. The selected 18 triples comprise a bounded complete semistable search and three prescribed additive controls. The relation of quality to the distribution of valuations over all rational triples is open. The integral \(2\)-toric comparison applies only at multiplicative 2.
4. These arguments do not establish the existence of an infinite fixed-power violating family, the best universal upper bound for \(v_2(m_f)\) at fixed \(\omega(N)\), or a common source for all archive conjectures.

## Universal Dual-List B — load-bearing results

1. Projection on whole lower spaces, trace separation with losses \(s_\ell\), and the finite-flat Kummer test give exact divisibility bounds on collective old/new gluing, including the Eisenstein and residue-characteristic cases.
2. Degree at most 8 in the full-2-torsion isogeny class gives the sharp uniform optimal-component multiplier 8. Rational Tamagawa numbers, geometric component orders, and toric corrections have separate formulas and explicit counterexamples to their proposed identification.
3. Shape and the primitive symmetric square give a super-quadratic newspace denominator under the hypothesized power-law failure. Balanced and unbalanced families have the respective logarithmic losses calculated in §5.
4. The two additive strata with \(r_f=2m_f\), the explicit partner orbits at the record curve, and the coincident optimal classes at different qualities distinguish the three integral filtrations at finite level.
5. The boxed identity of §6 includes the primitive local factors and the discriminant drop even without passing to a semistable field. Integral closed paths isolate the optimal model. The separate \(L\)-evaluation checks the numerical bridge.

## Reproduction

Run `uv run --offline --with sympy python3 -B attacks/checks/astra_w19_z5_high_quality_abc_congruence_anatomy_check.py --selftest`. The Python driver locates PARI/GP 2.17 or later on the executable path or in an existing micromamba environment. An explicit `--gp` path also works. The self-test checks the TAR, complete selection, all arithmetic rows, partner identities, interval isolation, normalization and mutation controls. The details option prints the full exact class and lattice certificates. The wiki math validator was run separately after inbox publication.
